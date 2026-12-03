// walk_matched.zig -- the scored lane's stage-2 walk, in its own object.
//
// Exports the validate-only pair and the empty-escape-list Instance with the
// settings the scored C lane compiles (`FLAT_VALIDATE_ONLY=1`,
// `FLAT_BODYVAL_TABLE=1`, `FLAT_PADDED_BASE=1`, `FLAT_FAST_NUM=1`; the empty
// instance also `FLAT_NO_ESCLIST=1` and `FLAT_POLICY=0`).  The core is
// `walk.zig`; the generic/general walk is not in this object.
const walk = @import("walk.zig");

const Val = walk.Instance(.{
    .validate_only = true,
    .padded_base = true,
    .fast_num = true,
    .policy = true,
});

const Empty = walk.Instance(.{
    .validate_only = true,
    .empty = true,
    .padded_base = true,
    .fast_num = true,
    .policy = false,
});

comptime {
    @export(&Val.walkNopol, .{ .name = "leanllvm_json_zig_walk_val_nopol" });
    @export(&Val.walkPol, .{ .name = "leanllvm_json_zig_walk_val_pol" });
    @export(&Empty.walkNopol, .{ .name = "leanllvm_json_zig_walk_empty" });
}
