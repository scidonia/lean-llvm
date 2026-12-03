// walk.zig -- the flat producer's stage-2 walk, in Zig.
//
// This is a transcription of `kernel/json/tape_flat_walk.c` at its shipped
// default settings: `FLAT_SEP=1`, `FLAT_SKIP_EXPANDER=1`, `FLAT_VALIDATE_ONLY=0`,
// `FLAT_DELIVER=0`, `FLAT_PADDED_BASE=0`, `FLAT_FAST_NUM=0`, and `FLAT_POLICY`
// per instance.  The grammar, the states, the record words, the sentinel checks
// and the refusal offsets are the C file's; nothing here is an improvement on
// it.  The staging pass is not here at all: `tape_flat.c` is compiled a second
// time as `leanllvm_json_tape_flat_zig` and calls the two instances below.
//
// The C helpers in `c_helpers.c` stand in for the primitives the C walk calls:
// the certified string-body expander, the gap recovery that reuses the number
// and literal checks, the decoded-body policy scans, and the source offset of a
// decoded noncharacter.  No C state crosses the boundary.
//
// The two instances differ only in the compile-time `policy` flag, which is C's
// `FLAT_POLICY`: the guarding instance scans a source-span body for a
// noncharacter when the document's prefilter flagged a 0xB7 or 0xBF byte.

const LOADS_OK: c_int = 0;
const LOADS_INVALID: c_int = 1;
const LOADS_LIMIT: c_int = 2;
const LOADS_ABORTED: c_int = 3;

const LOADS_REASON_NONE: c_int = 0;
const LOADS_REASON_UNEXPECTED_END: c_int = 1;
const LOADS_REASON_UNEXPECTED_BYTE: c_int = 2;
const LOADS_REASON_BAD_LITERAL: c_int = 3;
const LOADS_REASON_BAD_NUMBER: c_int = 4;
const LOADS_REASON_BAD_ESCAPE: c_int = 6;
const LOADS_REASON_UNPAIRED_SURROGATE: c_int = 8;
const LOADS_REASON_CONTROL_CHARACTER: c_int = 9;
const LOADS_REASON_EXPECTED_COLON: c_int = 10;
const LOADS_REASON_EXPECTED_COMMA: c_int = 11;
const LOADS_REASON_TRAILING_DATA: c_int = 14;
const LOADS_REASON_NONCHARACTER: c_int = 16;
const LOADS_REASON_DEPTH_EXCEEDED: c_int = 18;
const LOADS_REASON_SINK_ABORT: c_int = 20;

const TAPE_REJECT_NONCHARACTER: u64 = 9;

const TW_BODY_NONCHARACTER: c_uint = 1;
const TW_BODY_SURROGATE: c_uint = 2;

// `TapePacked.enc`'s kind, `tape_native.h`'s record.
const TAG_OPEN_ARRAY: u64 = 0;
const TAG_CLOSE_ARRAY: u64 = 1;
const TAG_OPEN_OBJECT: u64 = 2;
const TAG_CLOSE_OBJECT: u64 = 3;
const TAG_COMMA: u64 = 4;
const TAG_COLON: u64 = 5;
const TAG_NULL: u64 = 6;
const TAG_TRUE: u64 = 7;
const TAG_FALSE: u64 = 8;
const TAG_NUMBER: u64 = 9;
const TAG_STRING: u64 = 10;

const LIT_TRUE: u64 = 0x65757274; // "true"
const LIT_FALSE: u64 = 0x65736C6166; // "false"
const LIT_NULL: u64 = 0x6C6C756E; // "null"

// `stage2.c`'s `MAXD`; `c_helpers.c` asserts the C side is the same number.
const maxd: usize = 520;

const loads_limits = extern struct {
    max_input_bytes: u64,
    max_depth: u64,
    max_tokens: u64,
};

// C's `loads_error`: two `int` enums and the offset word.
const loads_error = extern struct {
    result: c_int,
    reason: c_int,
    offset: u64,
};

comptime {
    if (@sizeOf(loads_limits) != 24) @compileError("loads_limits layout");
    if (@sizeOf(loads_error) != 16) @compileError("loads_error layout");
    if (@offsetOf(loads_error, "offset") != 8) @compileError("loads_error offset");
    if (@sizeOf(u32) != 4 or @sizeOf(u64) != 8) @compileError("record width");
}

extern fn llzig_string_body(
    base: [*]const u8,
    n: u64,
    p: [*]const u8,
    len: u64,
    dst: [*]u8,
    outn: *u64,
    xp: [*]const u32,
    xj: *u64,
    nxp: u64,
    err_off: *u64,
) c_int;
extern fn llzig_gap_recover(
    b: [*]const u8,
    n: u64,
    ix: [*]const u32,
    nix: u64,
    k: u64,
    pos: u64,
    has_err: *c_int,
    err_off: *u64,
) void;
extern fn llzig_body_scan(p: [*]const u8, n: u64, nc: *u64, sur: *u64) c_uint;
extern fn llzig_source_offset(b: [*]const u8, quote: u64, close: u64, d: u64) u64;

const Writer = struct {
    rec: [*]u64,
    count: u64,
    any_hi: bool,
    refuse_reason: u64,
    refuse_offset: u64,

    // `TW_REC(tag, start, stop)`.
    fn push(t: *Writer, tag: u64, start: u64, stop: u64) void {
        t.rec[@intCast(t.count)] = tag | (start << 4) | (stop << 34);
        t.count += 1;
    }
};

fn isWs(c: u8) bool {
    return c == ' ' or c == '\n' or c == '\r' or c == '\t';
}

fn walkInvalid(err: *loads_error, reason: c_int, offset: u64) c_int {
    err.result = LOADS_INVALID;
    err.reason = reason;
    err.offset = offset;
    return LOADS_INVALID;
}

fn walkLimit(err: *loads_error, reason: c_int, offset: u64) c_int {
    err.result = LOADS_LIMIT;
    err.reason = reason;
    err.offset = offset;
    return LOADS_LIMIT;
}

// `num_grammar` at `FLAT_FAST_NUM=0`: the scalar number grammar and the first
// offending index inside the lexeme.
fn numGrammar(p: [*]const u8, n: u64, errp: *u64) bool {
    var i: u64 = 0;
    if (i < n and p[@intCast(i)] == '-') i += 1;
    if (i >= n) {
        errp.* = i;
        return false;
    }
    if (p[@intCast(i)] == '0') {
        i += 1;
    } else if (p[@intCast(i)] >= '1' and p[@intCast(i)] <= '9') {
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    } else {
        errp.* = i;
        return false;
    }
    if (i < n and p[@intCast(i)] == '.') {
        i += 1;
        if (i >= n or p[@intCast(i)] < '0' or p[@intCast(i)] > '9') {
            errp.* = i;
            return false;
        }
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    }
    if (i < n and (p[@intCast(i)] == 'e' or p[@intCast(i)] == 'E')) {
        i += 1;
        if (i < n and (p[@intCast(i)] == '+' or p[@intCast(i)] == '-')) i += 1;
        if (i >= n or p[@intCast(i)] < '0' or p[@intCast(i)] > '9') {
            errp.* = i;
            return false;
        }
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    }
    if (i != n) {
        errp.* = i;
        return false;
    }
    return true;
}

// `ne_lit` at `FLAT_PADDED_BASE=0`: the byte loop, which is also the refusal
// path that names the differing offset.
fn neLit(q: [*]const u8, n: u64, lit: u64, ln: u32, ei: *u64) bool {
    var i: u32 = 0;
    while (i < ln) : (i += 1) {
        if (@as(u64, i) >= n) {
            ei.* = i;
            return false;
        }
        if (q[@intCast(i)] != @as(u8, @truncate(lit >> @as(u6, @intCast(8 * i))))) {
            ei.* = i;
            return false;
        }
    }
    if (n != @as(u64, ln)) {
        ei.* = ln;
        return false;
    }
    return true;
}

// The escape list's cursor advanced to this body, then the certified expander
// or the source span.  Mirrors `walk_body` at the shipped settings.
inline fn walkBody(
    comptime policy: bool,
    tw: *Writer,
    win: [*]const u8,
    n: u64,
    scratch: [*]u8,
    xp: [*]const u32,
    xj: *u64,
    nxp: u64,
    quote: u32,
    close: u32,
    is_key: bool,
    refuse_reason: *u64,
    refuse_offset: *u64,
    err: *loads_error,
) c_int {
    const bodyp = win + @as(usize, quote) + 1;
    const len: u64 = @as(u64, close) - @as(u64, quote) - 1;
    var outn: u64 = 0;
    var err_off: u64 = 0;
    var form: c_int = 1;

    // The escape list's cursor advanced to this body, then the certified
    // expander, as `walk_body` does.  A body with no entry at or after its
    // first byte is its own source span, and the expander is not called.
    const pos0: u64 = @as(u64, quote) + 1;
    while (xj.* < nxp and @as(u64, xp[@intCast(xj.*)]) < pos0) xj.* += 1;
    if (xj.* < nxp and @as(u64, xp[@intCast(xj.*)]) < pos0 + len) {
        form = llzig_string_body(win, n, bodyp, len, scratch, &outn, xp, xj, nxp, &err_off);
    } else {
        outn = len;
    }

    if (form == 0) {
        const off = err_off;
        const reason: c_int = if (off < n and win[@intCast(off)] < 0x20)
            LOADS_REASON_CONTROL_CHARACTER
        else
            LOADS_REASON_BAD_ESCAPE;
        return walkInvalid(err, reason, off);
    }

    var p: [*]const u8 = undefined;
    var pn: u64 = 0;
    var span_input = false;
    var nonchar = false;
    var nonchar_at: u64 = 0;

    if (form == 1) {
        p = bodyp;
        pn = len;
        span_input = true;
    } else {
        var nc: u64 = 0;
        var sur: u64 = 0;
        const pol = llzig_body_scan(scratch, outn, &nc, &sur);
        if ((pol & TW_BODY_SURROGATE) != 0)
            return walkInvalid(err, LOADS_REASON_UNPAIRED_SURROGATE, @as(u64, quote) + 1 + sur);
        p = scratch;
        pn = outn;
        nonchar = (pol & TW_BODY_NONCHARACTER) != 0;
        nonchar_at = nc;
    }
    if (nonchar)
        return walkInvalid(err, LOADS_REASON_NONCHARACTER, llzig_source_offset(win, quote, close, nonchar_at));

    // `tw_body`'s source-body policy, on the guarding instance only.
    if (policy and span_input and tw.any_hi) {
        var at: u64 = 0;
        var sur: u64 = 0;
        const pol = llzig_body_scan(p, pn, &at, &sur);
        if ((pol & TW_BODY_NONCHARACTER) != 0) {
            tw.refuse_reason = TAPE_REJECT_NONCHARACTER;
            tw.refuse_offset = @as(u64, quote) + 1 + at;
            refuse_reason.* = tw.refuse_reason;
            refuse_offset.* = tw.refuse_offset;
            err.result = LOADS_ABORTED;
            err.reason = LOADS_REASON_SINK_ABORT;
            err.offset = @as(u64, quote) + 1;
            return LOADS_ABORTED;
        }
    }

    // Both a key and a string are tag 10; the span carries the quotes.
    tw.push(TAG_STRING, quote, @as(u64, close) + 1);
    _ = is_key;
    return LOADS_OK;
}

const State = enum {
    value,
    obj_first,
    obj_key,
    key_body,
    string_value,
    expect_colon,
    arr_first,
    close_obj,
    close_arr,
    after_value,
    scalar,
};

fn walk(
    comptime policy: bool,
    doc: [*]const u8,
    win: [*]const u8,
    n: u64,
    ep: [*]const u32,
    xp: [*]const u32,
    nxp: u64,
    any_hi: c_int,
    scratch: [*]u8,
    lim: *const loads_limits,
    rec: [*]u64,
    count: *u64,
    refuse_reason: *u64,
    refuse_offset: *u64,
    err: *loads_error,
) c_int {
    var tw = Writer{
        .rec = rec,
        .count = 0,
        .any_hi = any_hi != 0,
        .refuse_reason = 0,
        .refuse_offset = 0,
    };
    var stk: [maxd]u8 = undefined;
    var sp: u32 = 0;
    var frame: u8 = 0;
    var p: u32 = 0;
    var k: u64 = 0;
    var xj: u64 = 0;
    const b = doc;

    err.result = LOADS_OK;
    err.reason = LOADS_REASON_NONE;
    err.offset = 0;

    const depth_lim: u64 = if (lim.max_depth < 520) lim.max_depth else 520;

    var state: State = .value;
    while (true) {
        switch (state) {
            .value => {
                p = ep[@intCast(k)];
                k += 1;
                const pu = @as(u64, p);
                if (pu >= n) return walkInvalid(err, LOADS_REASON_UNEXPECTED_BYTE, pu);
                const c0 = b[@intCast(pu)];
                if (c0 == '{') {
                    if (@as(u64, sp) >= depth_lim)
                        return walkLimit(err, LOADS_REASON_DEPTH_EXCEEDED, pu);
                    if (sp != 0) stk[@intCast(sp - 1)] = frame;
                    frame = 0;
                    sp += 1;
                    tw.push(TAG_OPEN_OBJECT, pu, pu + 1);
                    state = .obj_first;
                } else if (c0 == '[') {
                    if (@as(u64, sp) >= depth_lim)
                        return walkLimit(err, LOADS_REASON_DEPTH_EXCEEDED, pu);
                    if (sp != 0) stk[@intCast(sp - 1)] = frame;
                    frame = 1;
                    sp += 1;
                    tw.push(TAG_OPEN_ARRAY, pu, pu + 1);
                    state = .arr_first;
                } else if (c0 == '"') {
                    state = .string_value;
                } else {
                    state = .scalar;
                }
            },
            .obj_first => {
                p = ep[@intCast(k)];
                const pu = @as(u64, p);
                if (pu >= n) return walkInvalid(err, LOADS_REASON_UNEXPECTED_BYTE, pu);
                if (b[@intCast(pu)] == '}') {
                    k += 1;
                    tw.push(TAG_CLOSE_OBJECT, pu, pu + 1);
                    state = .close_obj;
                } else if (b[@intCast(pu)] != '"') {
                    return walkInvalid(err, LOADS_REASON_UNEXPECTED_BYTE, pu);
                } else {
                    k += 1;
                    state = .key_body;
                }
            },
            .obj_key => {
                p = ep[@intCast(k)];
                const pu = @as(u64, p);
                if (pu >= n) return walkInvalid(err, LOADS_REASON_UNEXPECTED_BYTE, pu);
                if (b[@intCast(pu)] != '"') return walkInvalid(err, LOADS_REASON_UNEXPECTED_BYTE, pu);
                k += 1;
                state = .key_body;
            },
            .key_body => {
                const close: u32 = ep[@intCast(k)];
                k += 1;
                if (@as(u64, close) >= n)
                    return walkInvalid(err, LOADS_REASON_UNEXPECTED_END, @as(u64, p));
                const r = walkBody(policy, &tw, win, n, scratch, xp, &xj, nxp, p, close, true, refuse_reason, refuse_offset, err);
                if (r != LOADS_OK) return r;
                state = .expect_colon;
            },
            .string_value => {
                const close: u32 = ep[@intCast(k)];
                k += 1;
                if (@as(u64, close) >= n)
                    return walkInvalid(err, LOADS_REASON_UNEXPECTED_END, @as(u64, p));
                const r = walkBody(policy, &tw, win, n, scratch, xp, &xj, nxp, p, close, false, refuse_reason, refuse_offset, err);
                if (r != LOADS_OK) return r;
                state = .after_value;
            },
            .expect_colon => {
                p = ep[@intCast(k)];
                k += 1;
                const pu = @as(u64, p);
                if (pu >= n) return walkInvalid(err, LOADS_REASON_EXPECTED_COLON, pu);
                if (b[@intCast(pu)] != ':') return walkInvalid(err, LOADS_REASON_EXPECTED_COLON, pu);
                tw.push(TAG_COLON, pu, pu + 1);
                state = .value;
            },
            .arr_first => {
                p = ep[@intCast(k)];
                const pu = @as(u64, p);
                if (pu >= n) return walkInvalid(err, LOADS_REASON_UNEXPECTED_BYTE, pu);
                if (b[@intCast(pu)] == ']') {
                    k += 1;
                    tw.push(TAG_CLOSE_ARRAY, pu, pu + 1);
                    state = .close_arr;
                } else {
                    state = .value;
                }
            },
            .close_obj => {
                sp -= 1;
                if (sp != 0) frame = stk[@intCast(sp - 1)];
                state = .after_value;
            },
            .close_arr => {
                sp -= 1;
                if (sp != 0) frame = stk[@intCast(sp - 1)];
                state = .after_value;
            },
            .after_value => {
                if (sp == 0) {
                    const nxt: u64 = ep[@intCast(k)];
                    if (nxt < n) return walkInvalid(err, LOADS_REASON_TRAILING_DATA, nxt);
                    count.* = tw.count;
                    refuse_reason.* = tw.refuse_reason;
                    refuse_offset.* = tw.refuse_offset;
                    err.result = LOADS_OK;
                    err.reason = LOADS_REASON_NONE;
                    err.offset = 0;
                    return LOADS_OK;
                }
                p = ep[@intCast(k)];
                k += 1;
                const pu = @as(u64, p);
                if (pu >= n) return walkInvalid(err, LOADS_REASON_EXPECTED_COMMA, pu);
                const c0 = b[@intCast(pu)];
                if (frame == 0) {
                    if (c0 == '}') {
                        tw.push(TAG_CLOSE_OBJECT, pu, pu + 1);
                        state = .close_obj;
                    } else if (c0 != ',') {
                        return walkInvalid(err, LOADS_REASON_EXPECTED_COMMA, pu);
                    } else {
                        tw.push(TAG_COMMA, pu, pu + 1);
                        state = .obj_key;
                    }
                } else {
                    if (c0 == ']') {
                        tw.push(TAG_CLOSE_ARRAY, pu, pu + 1);
                        state = .close_arr;
                    } else if (c0 != ',') {
                        return walkInvalid(err, LOADS_REASON_EXPECTED_COMMA, pu);
                    } else {
                        tw.push(TAG_COMMA, pu, pu + 1);
                        state = .value;
                    }
                }
            },
            .scalar => {
                const ip: u64 = ep[@intCast(k)];
                const pu = @as(u64, p);
                var ee: u64 = pu;
                if (ip > pu and !isWs(b[@intCast(ip - 1)])) {
                    ee = ip;
                } else {
                    while (ee < ip and !isWs(b[@intCast(ee)])) ee += 1;
                }
                const c0 = b[@intCast(pu)];
                if (c0 == '-' or (c0 >= '0' and c0 <= '9')) {
                    var ei: u64 = 0;
                    if (!numGrammar(b + @as(usize, p), ee - pu, &ei)) {
                        var off = pu + ei;
                        var has_err: c_int = 0;
                        var gap_off: u64 = 0;
                        llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);
                        if (has_err != 0) off = gap_off;
                        return walkInvalid(err, LOADS_REASON_BAD_NUMBER, off);
                    }
                    tw.push(TAG_NUMBER, pu, ee);
                } else {
                    var lit: u64 = 0;
                    var ln: u32 = 0;
                    var is_bool = false;
                    var val = false;
                    if (c0 == 't') {
                        lit = LIT_TRUE;
                        ln = 4;
                        is_bool = true;
                        val = true;
                    } else if (c0 == 'f') {
                        lit = LIT_FALSE;
                        ln = 5;
                        is_bool = true;
                        val = false;
                    } else if (c0 == 'n') {
                        lit = LIT_NULL;
                        ln = 4;
                        is_bool = false;
                    } else {
                        var off = pu;
                        var has_err: c_int = 0;
                        var gap_off: u64 = 0;
                        llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);
                        if (has_err != 0) off = gap_off;
                        return walkInvalid(err, LOADS_REASON_UNEXPECTED_BYTE, off);
                    }
                    var ei: u64 = 0;
                    if (!neLit(b + @as(usize, p), ee - pu, lit, ln, &ei)) {
                        var off = pu + ei;
                        var has_err: c_int = 0;
                        var gap_off: u64 = 0;
                        llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);
                        if (has_err != 0) off = gap_off;
                        return walkInvalid(err, LOADS_REASON_BAD_LITERAL, off);
                    }
                    if (is_bool) {
                        if (val) {
                            tw.push(TAG_TRUE, pu, pu + 4);
                        } else {
                            tw.push(TAG_FALSE, pu, pu + 5);
                        }
                    } else {
                        tw.push(TAG_NULL, pu, pu + 4);
                    }
                }
                // A second token in the same gap is refused at that byte.
                if (ee < ip) {
                    var q = ee;
                    while (q < ip and isWs(b[@intCast(q)])) q += 1;
                    if (q < ip) return walkInvalid(err, LOADS_REASON_UNEXPECTED_BYTE, q);
                }
                state = .after_value;
            },
        }
    }
}

export fn leanllvm_json_zig_walk_nopol(
    doc: [*]const u8,
    win: [*]const u8,
    n: u64,
    ep: [*]const u32,
    xp: [*]const u32,
    nxp: u64,
    any_hi: c_int,
    scratch: [*]u8,
    lim: *const loads_limits,
    rec: [*]u64,
    count: *u64,
    refuse_reason: *u64,
    refuse_offset: *u64,
    err: *loads_error,
) c_int {
    return walk(false, doc, win, n, ep, xp, nxp, any_hi, scratch, lim, rec, count, refuse_reason, refuse_offset, err);
}

export fn leanllvm_json_zig_walk_pol(
    doc: [*]const u8,
    win: [*]const u8,
    n: u64,
    ep: [*]const u32,
    xp: [*]const u32,
    nxp: u64,
    any_hi: c_int,
    scratch: [*]u8,
    lim: *const loads_limits,
    rec: [*]u64,
    count: *u64,
    refuse_reason: *u64,
    refuse_offset: *u64,
    err: *loads_error,
) c_int {
    return walk(true, doc, win, n, ep, xp, nxp, any_hi, scratch, lim, rec, count, refuse_reason, refuse_offset, err);
}
