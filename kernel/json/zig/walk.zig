// walk.zig -- the flat producer's stage-2 walk, in Zig.
//
// This is a transcription of `kernel/json/tape_flat_walk.c` at each of the
// configurations the C lane can be built with.  The grammar, the record words,
// the sentinel checks and the refusal offsets are the C file's; nothing here is
// an improvement on it.  The staging pass is not here at all: `tape_flat.c` is
// compiled as `leanllvm_json_tape_flat_zig` and calls the instances its roots
// export.
//
// `Config` names the walk knobs the C file compiles in:
//
//   validate_only  `FLAT_VALIDATE_ONLY`: a body is validated from the escape
//                  list and never materialised.
//   empty          `FLAT_NO_ESCLIST`: the list is empty by construction, so the
//                  cursor and the validator are both dead.  Implies
//                  `validate_only`.
//   padded_base    `FLAT_PADDED_BASE`: read through the caller's padded window
//                  (`win`) instead of `doc`, and compare a literal as one word.
//   fast_num       `FLAT_FAST_NUM`: accept a leading-digit integer from one
//                  sixteen-byte digit-run test, falling back to the grammar.
//   policy         the guarding instance scans a source-span body for a
//                  noncharacter; the policy-free instance is `FLAT_POLICY=0`.
//
// `Instance(cfg)` exposes `walkNopol` (policy-free) and `walkPol` (the
// configuration's policy).  The roots export what their staging can call:
// `walk_parity.zig` the two general variants, `walk_matched.zig` the
// validate-only pair and the empty instance.  The general configuration
// remains the parity default; the two roots are separate translation units so
// an arm's object carries only the work that arm can perform.
//
// The traversal is recursive descent for objects: a value dispatches on its
// first byte, an object member is a loop, and an object value recurses.  An
// array does not recurse: its nested arrays are counted in `sp`, and the same
// loop parses their members and closes back through that count, so array depth
// costs no call.  There is no dispatch table, so no transition is an indirect
// branch.  The transition order, `k` movement and every refusal reason and
// offset are `tape_flat_walk.c`'s.
//
// The C helpers in `c_helpers.c` stand in for the primitives the C walk calls:
// the certified string-body expander, the validate-only body validator, the gap
// recovery that reuses the number and literal checks, the decoded-body policy
// scans, and the source offset of a decoded noncharacter.  No C state crosses
// the boundary.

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
const max_depth_bound: u64 = 520;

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
extern fn llzig_validate_body(
    win: [*]const u8,
    quote: u32,
    close: u32,
    xp: [*]const u32,
    xj: *u64,
    nxp: u64,
    reason: *c_int,
    off: *u64,
) c_int;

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

// The walk's mutable state.  Recursion replaces the C walk's frame stack: the
// parent call is the parent frame, and `depth` is the number of open
// containers.
const Ctx = struct {
    tw: Writer,
    win: [*]const u8,
    n: u64,
    b: [*]const u8,
    ep: [*]const u32,
    xp: [*]const u32,
    nxp: u64,
    scratch: [*]u8,
    depth_lim: u64,
    k: u64,
    xj: u64,
    refuse_reason: *u64,
    refuse_offset: *u64,
    err: *loads_error,
};

pub const Config = struct {
    validate_only: bool = false,
    empty: bool = false,
    policy: bool = false,
    padded_base: bool = false,
    fast_num: bool = false,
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

// `num_grammar`: the scalar number grammar and the first offending index
// inside the lexeme.  `FLAT_FAST_NUM` first accepts an integer whose leading
// digit starts a digit run that reaches the lexeme's end; anything else,
// including a leading zero or a sign, falls through to the grammar.
inline fn numGrammar(comptime fast_num: bool, p: [*]const u8, n: u64, errp: *u64) bool {
    var i: u64 = 0;
    if (fast_num) {
        if (n > 0 and p[0] == '-') i = 1;
        if (i < n and p[@intCast(i)] == '0' and i + 1 == n) return true;
        if (i < n and p[@intCast(i)] >= '1' and p[@intCast(i)] <= '9') {
            const at: [*]const u8 = p + @as(usize, @intCast(i));
            const v: @Vector(16, u8) = @as(*align(1) const @Vector(16, u8), @ptrCast(at)).*;
            const ge_bits: u16 = @bitCast(v >= @as(@Vector(16, u8), @splat('0')));
            const le_bits: u16 = @bitCast(v <= @as(@Vector(16, u8), @splat('9')));
            const m: u16 = ge_bits & le_bits;
            const run: u64 = if (m == 0xFFFF) 16 else @as(u64, @ctz(~m & 0xFFFF));
            if (i + run == n) return true;
        }
        i = 0;
    }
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

// `ne_lit`.  `FLAT_PADDED_BASE` compares the whole literal as one word first;
// the byte loop remains the refusal path that names the differing offset.
inline fn neLit(comptime padded_base: bool, q: [*]const u8, n: u64, lit: u64, ln: u32, ei: *u64) bool {
    if (padded_base) {
        if (n == ln) {
            const w: u64 = @as(*align(1) const u64, @ptrCast(q)).*;
            const mask: u64 = (@as(u64, 1) << @as(u6, @intCast(8 * ln))) - 1;
            if ((w & mask) == lit) return true;
        }
    }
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

// The escape list's cursor advanced to this body, then the body's verdict.
// Mirrors `walk_body` at the selected configuration.
inline fn walkBody(comptime cfg: Config, comptime policy: bool, c: *Ctx, quote: u32, close: u32, is_key: bool) c_int {
    _ = is_key;

    if (comptime cfg.validate_only) {
        // The tape carries the source span, so the body needs the expander's
        // verdict, not its bytes.  `empty` compiles the cursor and the
        // validator out entirely.
        if (comptime cfg.empty) {
            // No cursor and no validator: nothing to read the list with.
        } else {
            const len: u64 = @as(u64, close) - @as(u64, quote) - 1;
            const pos0: u64 = @as(u64, quote) + 1;
            while (c.xj < c.nxp and @as(u64, c.xp[@intCast(c.xj)]) < pos0) c.xj += 1;
            if (c.xj < c.nxp and @as(u64, c.xp[@intCast(c.xj)]) < pos0 + len) {
                var reason: c_int = LOADS_REASON_NONE;
                var off: u64 = 0;
                if (llzig_validate_body(c.win, quote, close, c.xp, &c.xj, c.nxp, &reason, &off) == 0)
                    return walkInvalid(c.err, reason, off);
            }
        }
        // `tw_body`'s source-body policy, on the guarding instance only.
        if (comptime policy) {
            const len: u64 = @as(u64, close) - @as(u64, quote) - 1;
            const bodyp = c.win + @as(usize, quote) + 1;
            if (c.tw.any_hi) {
                var at: u64 = 0;
                var sur: u64 = 0;
                const pol = llzig_body_scan(bodyp, len, &at, &sur);
                if ((pol & TW_BODY_NONCHARACTER) != 0) {
                    c.tw.refuse_reason = TAPE_REJECT_NONCHARACTER;
                    c.tw.refuse_offset = @as(u64, quote) + 1 + at;
                    c.refuse_reason.* = c.tw.refuse_reason;
                    c.refuse_offset.* = c.tw.refuse_offset;
                    c.err.result = LOADS_ABORTED;
                    c.err.reason = LOADS_REASON_SINK_ABORT;
                    c.err.offset = @as(u64, quote) + 1;
                    return LOADS_ABORTED;
                }
            }
        }
        c.tw.push(TAG_STRING, quote, @as(u64, close) + 1);
        return LOADS_OK;
    }

    // The escape list's cursor advanced to this body, then the certified
    // expander, as `walk_body` does.  A body with no entry at or after its
    // first byte is its own source span, and the expander is not called.
    const bodyp = c.win + @as(usize, quote) + 1;
    const len: u64 = @as(u64, close) - @as(u64, quote) - 1;
    var outn: u64 = 0;
    var err_off: u64 = 0;
    var form: c_int = 1;
    const pos0: u64 = @as(u64, quote) + 1;
    while (c.xj < c.nxp and @as(u64, c.xp[@intCast(c.xj)]) < pos0) c.xj += 1;
    if (c.xj < c.nxp and @as(u64, c.xp[@intCast(c.xj)]) < pos0 + len) {
        form = llzig_string_body(c.win, c.n, bodyp, len, c.scratch, &outn, c.xp, &c.xj, c.nxp, &err_off);
    } else {
        outn = len;
    }

    if (form == 0) {
        const off = err_off;
        const reason: c_int = if (off < c.n and c.win[@intCast(off)] < 0x20)
            LOADS_REASON_CONTROL_CHARACTER
        else
            LOADS_REASON_BAD_ESCAPE;
        return walkInvalid(c.err, reason, off);
    }

    var nonchar = false;
    var nonchar_at: u64 = 0;
    if (form == 2) {
        var nc: u64 = 0;
        var sur: u64 = 0;
        const pol = llzig_body_scan(c.scratch, outn, &nc, &sur);
        if ((pol & TW_BODY_SURROGATE) != 0)
            return walkInvalid(c.err, LOADS_REASON_UNPAIRED_SURROGATE, @as(u64, quote) + 1 + sur);
        nonchar = (pol & TW_BODY_NONCHARACTER) != 0;
        nonchar_at = nc;
    }
    if (nonchar)
        return walkInvalid(c.err, LOADS_REASON_NONCHARACTER, llzig_source_offset(c.win, quote, close, nonchar_at));

    // `tw_body`'s source-body policy, on the guarding instance only.
    if (comptime policy) {
        var p: [*]const u8 = undefined;
        var pn: u64 = 0;
        var span_input = false;
        if (form == 1) {
            p = bodyp;
            pn = len;
            span_input = true;
        } else {
            p = c.scratch;
            pn = outn;
        }
        if (span_input and c.tw.any_hi) {
            var at: u64 = 0;
            var sur: u64 = 0;
            const pol = llzig_body_scan(p, pn, &at, &sur);
            if ((pol & TW_BODY_NONCHARACTER) != 0) {
                c.tw.refuse_reason = TAPE_REJECT_NONCHARACTER;
                c.tw.refuse_offset = @as(u64, quote) + 1 + at;
                c.refuse_reason.* = c.tw.refuse_reason;
                c.refuse_offset.* = c.tw.refuse_offset;
                c.err.result = LOADS_ABORTED;
                c.err.reason = LOADS_REASON_SINK_ABORT;
                c.err.offset = @as(u64, quote) + 1;
                return LOADS_ABORTED;
            }
        }
    }

    // Both a key and a string are tag 10; the span carries the quotes.
    c.tw.push(TAG_STRING, quote, @as(u64, close) + 1);
    return LOADS_OK;
}

// `value`: consume `ep[k++]`, then dispatch on the first byte.  The root uses
// this and keeps the cursor in `Ctx`; an object member or array element reads
// the position from the loop's local cursor and calls `valueAtToken` directly.
fn parseValueAt(comptime cfg: Config, comptime policy: bool, c: *Ctx, depth: u64) c_int {
    const p: u32 = c.ep[@intCast(c.k)];
    c.k += 1;
    var k: u64 = c.k;
    var count: u64 = c.tw.count;
    const r = valueAtToken(cfg, policy, c, p, depth, &k, &count, c.tw.rec, c.b, c.n, c.ep);
    c.k = k;
    c.tw.count = count;
    return r;
}

// `TW_REC(tag, start, stop)` at the caller's local record cursor.
inline fn pushRec(rec: [*]u64, count: *u64, tag: u64, start: u64, stop: u64) void {
    rec[@intCast(count.*)] = tag | (start << 4) | (stop << 34);
    count.* += 1;
}

// The first-byte dispatch of `value`, after its position has been consumed.
// The container loops keep the cursor, the record count and the read surface in
// locals, so this expands into the loop and the hot path does not reload them
// from `Ctx`.  The recursive container branches stay out of line: the locals
// are written back only around those calls.
inline fn valueAtToken(
    comptime cfg: Config,
    comptime policy: bool,
    c: *Ctx,
    p: u32,
    depth: u64,
    k: *u64,
    count: *u64,
    rec: [*]u64,
    b: [*]const u8,
    n: u64,
    ep: [*]const u32,
) c_int {
    const pu: u64 = @as(u64, p);
    if (pu >= n) return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, pu);
    const c0 = b[@intCast(pu)];
    if (c0 == '{') {
        if (depth >= c.depth_lim) return walkLimit(c.err, LOADS_REASON_DEPTH_EXCEEDED, pu);
        pushRec(rec, count, TAG_OPEN_OBJECT, pu, pu + 1);
        c.k = k.*;
        c.tw.count = count.*;
        const r = objectLoop(cfg, policy, c, depth + 1);
        if (r != LOADS_OK) return r;
        k.* = c.k;
        count.* = c.tw.count;
        return LOADS_OK;
    }
    if (c0 == '[') {
        if (depth >= c.depth_lim) return walkLimit(c.err, LOADS_REASON_DEPTH_EXCEEDED, pu);
        pushRec(rec, count, TAG_OPEN_ARRAY, pu, pu + 1);
        c.k = k.*;
        c.tw.count = count.*;
        const r = arrayLoop(cfg, policy, c, depth + 1);
        if (r != LOADS_OK) return r;
        k.* = c.k;
        count.* = c.tw.count;
        return LOADS_OK;
    }
    if (c0 == '"') {
        const close: u32 = ep[@intCast(k.*)];
        k.* += 1;
        // The body's record is written through `Ctx`, so the count is synced
        // for the duration of this common case.
        c.tw.count = count.*;
        const r = stringValueAt(cfg, policy, c, p, close, n);
        count.* = c.tw.count;
        return r;
    }
    return scalarAt(cfg, c, p, ep[@intCast(k.*)], k.*, count, rec, b, n, ep);
}

// `string_value`: the closing quote, then the body.  The closing position comes
// from the caller's local cursor.
inline fn stringValueAt(comptime cfg: Config, comptime policy: bool, c: *Ctx, p: u32, close: u32, n: u64) c_int {
    if (@as(u64, close) >= n)
        return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_END, @as(u64, p));
    return walkBody(cfg, policy, c, p, close, false);
}

// `{` member* `}`: the opening record is already written and `depth` counts
// this container.  The cursor, record count and read surface stay in locals;
// they are written back before a nested container and on a successful exit.
fn objectLoop(comptime cfg: Config, comptime policy: bool, c: *Ctx, depth: u64) c_int {
    var k: u64 = c.k;
    var count: u64 = c.tw.count;
    const rec = c.tw.rec;
    const b = c.b;
    const n = c.n;
    const ep = c.ep;

    // obj_first / obj_key: peek the key's or close brace's position.
    var p_raw: u32 = ep[@intCast(k)];
    var pu: u64 = @as(u64, p_raw);
    if (pu >= n) return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, pu);
    if (b[@intCast(pu)] == '}') {
        k += 1;
        pushRec(rec, &count, TAG_CLOSE_OBJECT, pu, pu + 1);
        c.k = k;
        c.tw.count = count;
        return LOADS_OK;
    }
    if (b[@intCast(pu)] != '"') return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, pu);
    k += 1;
    var quote: u32 = p_raw;

    while (true) {
        // key_body
        const close: u32 = ep[@intCast(k)];
        k += 1;
        if (@as(u64, close) >= n)
            return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_END, @as(u64, quote));
        {
            c.tw.count = count;
            const r = walkBody(cfg, policy, c, quote, close, true);
            count = c.tw.count;
            if (r != LOADS_OK) return r;
        }
        // expect_colon
        p_raw = ep[@intCast(k)];
        k += 1;
        pu = @as(u64, p_raw);
        if (pu >= n) return walkInvalid(c.err, LOADS_REASON_EXPECTED_COLON, pu);
        if (b[@intCast(pu)] != ':') return walkInvalid(c.err, LOADS_REASON_EXPECTED_COLON, pu);
        pushRec(rec, &count, TAG_COLON, pu, pu + 1);
        // value
        {
            const vp: u32 = ep[@intCast(k)];
            k += 1;
            const r = valueAtToken(cfg, policy, c, vp, depth, &k, &count, rec, b, n, ep);
            if (r != LOADS_OK) return r;
        }
        // after_value, object frame
        p_raw = ep[@intCast(k)];
        k += 1;
        pu = @as(u64, p_raw);
        if (pu >= n) return walkInvalid(c.err, LOADS_REASON_EXPECTED_COMMA, pu);
        const c1 = b[@intCast(pu)];
        if (c1 == '}') {
            pushRec(rec, &count, TAG_CLOSE_OBJECT, pu, pu + 1);
            c.k = k;
            c.tw.count = count;
            return LOADS_OK;
        }
        if (c1 != ',') return walkInvalid(c.err, LOADS_REASON_EXPECTED_COMMA, pu);
        pushRec(rec, &count, TAG_COMMA, pu, pu + 1);
        // obj_key
        p_raw = ep[@intCast(k)];
        pu = @as(u64, p_raw);
        if (pu >= n) return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, pu);
        if (b[@intCast(pu)] != '"') return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, pu);
        k += 1;
        quote = p_raw;
    }
}

// `[` value* `]`: the opening record is already written and `depth` counts
// this container.  A nested array is not a call: it is counted in `sp`, and
// this loop carries its members and closes back through that count.
fn arrayLoop(comptime cfg: Config, comptime policy: bool, c: *Ctx, depth: u64) c_int {
    var k: u64 = c.k;
    var count: u64 = c.tw.count;
    const rec = c.tw.rec;
    const b = c.b;
    const n = c.n;
    const ep = c.ep;

    // The current array is at `depth + sp`: `sp` counts the nested arrays this
    // loop has opened and not yet closed.  `at_first` is the first-member peek
    // of the array just entered.  `go_after` is set only by an empty nested
    // array closing at its first member, to run the parent's `after_value`
    // without a member start or a value; every other close runs the parent's
    // `after_value` in the inner loop.
    var sp: u64 = 0;
    var at_first = true;
    var go_after = false;

    while (true) {
        if (go_after) {
            go_after = false;
        } else {
            if (at_first) {
                at_first = false;
                // arr_first: peek the close bracket's or the value's position.
                const p_raw: u32 = ep[@intCast(k)];
                const pu: u64 = @as(u64, p_raw);
                if (pu >= n) return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, pu);
                if (b[@intCast(pu)] == ']') {
                    k += 1;
                    pushRec(rec, &count, TAG_CLOSE_ARRAY, pu, pu + 1);
                    if (sp == 0) {
                        c.k = k;
                        c.tw.count = count;
                        return LOADS_OK;
                    }
                    sp -= 1;
                    go_after = true;
                    continue;
                }
            }

            // value
            const vp: u32 = ep[@intCast(k)];
            k += 1;
            const vu: u64 = @as(u64, vp);
            if (vu >= n) return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, vu);
            const c0 = b[@intCast(vu)];
            if (c0 == '{') {
                if (depth + sp >= c.depth_lim)
                    return walkLimit(c.err, LOADS_REASON_DEPTH_EXCEEDED, vu);
                pushRec(rec, &count, TAG_OPEN_OBJECT, vu, vu + 1);
                c.k = k;
                c.tw.count = count;
                const r = objectLoop(cfg, policy, c, depth + sp + 1);
                if (r != LOADS_OK) return r;
                k = c.k;
                count = c.tw.count;
            } else if (c0 == '[') {
                if (depth + sp >= c.depth_lim)
                    return walkLimit(c.err, LOADS_REASON_DEPTH_EXCEEDED, vu);
                pushRec(rec, &count, TAG_OPEN_ARRAY, vu, vu + 1);
                sp += 1;
                at_first = true;
                continue;
            } else if (c0 == '"') {
                // string_value: the closing quote, then the body.
                const close: u32 = ep[@intCast(k)];
                k += 1;
                c.tw.count = count;
                const r = stringValueAt(cfg, policy, c, vp, close, n);
                count = c.tw.count;
                if (r != LOADS_OK) return r;
            } else {
                // scalar
                const r = scalarAt(cfg, c, vp, ep[@intCast(k)], k, &count, rec, b, n, ep);
                if (r != LOADS_OK) return r;
            }
        }

        // after_value, array frame: a close stays in this loop for the parent,
        // a comma leaves it for the next value.
        while (true) {
            const np: u32 = ep[@intCast(k)];
            k += 1;
            const nu: u64 = @as(u64, np);
            if (nu >= n) return walkInvalid(c.err, LOADS_REASON_EXPECTED_COMMA, nu);
            const c1 = b[@intCast(nu)];
            if (c1 == ']') {
                pushRec(rec, &count, TAG_CLOSE_ARRAY, nu, nu + 1);
                if (sp == 0) {
                    c.k = k;
                    c.tw.count = count;
                    return LOADS_OK;
                }
                sp -= 1;
                continue;
            }
            if (c1 != ',') return walkInvalid(c.err, LOADS_REASON_EXPECTED_COMMA, nu);
            pushRec(rec, &count, TAG_COMMA, nu, nu + 1);
            break;
        }
    }
}

// `scalar`: the number or literal at `p`, then the second-token check in the
// same gap.  `ip` is the next entry position and `k` the loop's local cursor;
// the successful path reads neither `Ctx`'s cursor nor its cursor surface.
inline fn scalarAt(
    comptime cfg: Config,
    c: *Ctx,
    p: u32,
    ip: u64,
    k: u64,
    count: *u64,
    rec: [*]u64,
    b: [*]const u8,
    n: u64,
    ep: [*]const u32,
) c_int {
    const pu: u64 = @as(u64, p);
    var ee: u64 = pu;
    if (ip > pu and !isWs(b[@intCast(ip - 1)])) {
        ee = ip;
    } else {
        while (ee < ip and !isWs(b[@intCast(ee)])) ee += 1;
    }
    const c0 = b[@intCast(pu)];
    if (c0 == '-' or (c0 >= '0' and c0 <= '9')) {
        var ei: u64 = 0;
        if (!numGrammar(cfg.fast_num, b + @as(usize, p), ee - pu, &ei)) {
            var off = pu + ei;
            var has_err: c_int = 0;
            var gap_off: u64 = 0;
            llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);
            if (has_err != 0) off = gap_off;
            return walkInvalid(c.err, LOADS_REASON_BAD_NUMBER, off);
        }
        pushRec(rec, count, TAG_NUMBER, pu, ee);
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
            return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, off);
        }
        var ei: u64 = 0;
        if (!neLit(cfg.padded_base, b + @as(usize, p), ee - pu, lit, ln, &ei)) {
            var off = pu + ei;
            var has_err: c_int = 0;
            var gap_off: u64 = 0;
            llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);
            if (has_err != 0) off = gap_off;
            return walkInvalid(c.err, LOADS_REASON_BAD_LITERAL, off);
        }
        if (is_bool) {
            if (val) {
                pushRec(rec, count, TAG_TRUE, pu, pu + 4);
            } else {
                pushRec(rec, count, TAG_FALSE, pu, pu + 5);
            }
        } else {
            pushRec(rec, count, TAG_NULL, pu, pu + 4);
        }
    }
    // A second token in the same gap is refused at that byte.
    if (ee < ip) {
        var q = ee;
        while (q < ip and isWs(b[@intCast(q)])) q += 1;
        if (q < ip) return walkInvalid(c.err, LOADS_REASON_UNEXPECTED_BYTE, q);
    }
    return LOADS_OK;
}

fn walk(
    comptime cfg: Config,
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
    // `FLAT_PADDED_BASE` reads through the padded window; the general walk
    // reads the caller's document.  Both name the same bytes.
    const b: [*]const u8 = if (cfg.padded_base) win else doc;

    var c = Ctx{
        .tw = .{
            .rec = rec,
            .count = 0,
            .any_hi = any_hi != 0,
            .refuse_reason = 0,
            .refuse_offset = 0,
        },
        .win = win,
        .n = n,
        .b = b,
        .ep = ep,
        .xp = xp,
        .nxp = nxp,
        .scratch = scratch,
        .depth_lim = if (lim.max_depth < max_depth_bound) lim.max_depth else max_depth_bound,
        .k = 0,
        .xj = 0,
        .refuse_reason = refuse_reason,
        .refuse_offset = refuse_offset,
        .err = err,
    };

    err.result = LOADS_OK;
    err.reason = LOADS_REASON_NONE;
    err.offset = 0;

    const r = parseValueAt(cfg, policy, &c, 0);
    if (r != LOADS_OK) return r;

    // after_value at the root: the sentinel is `n`; any entry below it is
    // trailing data.
    const nxt: u64 = c.ep[@intCast(c.k)];
    if (nxt < n) return walkInvalid(err, LOADS_REASON_TRAILING_DATA, nxt);

    count.* = c.tw.count;
    refuse_reason.* = c.tw.refuse_reason;
    refuse_offset.* = c.tw.refuse_offset;
    err.result = LOADS_OK;
    err.reason = LOADS_REASON_NONE;
    err.offset = 0;
    return LOADS_OK;
}

// One walk configuration, with the policy-free and guarding exports the staging
// can call.  `empty` is policy-free by construction.
pub fn Instance(comptime cfg: Config) type {
    if (cfg.empty and cfg.policy)
        @compileError("the empty instance is policy-free");
    return struct {
        pub fn walkNopol(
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
        ) callconv(.c) c_int {
            return walk(cfg, false, doc, win, n, ep, xp, nxp, any_hi, scratch, lim, rec, count, refuse_reason, refuse_offset, err);
        }

        pub fn walkPol(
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
        ) callconv(.c) c_int {
            return walk(cfg, cfg.policy, doc, win, n, ep, xp, nxp, any_hi, scratch, lim, rec, count, refuse_reason, refuse_offset, err);
        }
    };
}
