// walk_parity.zig -- the general stage-2 walk, in its own object.
//
// Exports the two general variants with the shipped `tape_flat_walk.c` settings
// (`FLAT_VALIDATE_ONLY=0`, `FLAT_EMPTY_WALK=0`, `FLAT_PADDED_BASE=0`,
// `FLAT_FAST_NUM=0`), policy-free and guarding.  The core is `walk.zig`; this
// root only names the symbols the parity staging is compiled to call, so the
// object carries no validate-only or empty code.
const walk = @import("walk.zig");

const General = walk.Instance(.{ .policy = true });

comptime {
    @export(&General.walkNopol, .{ .name = "leanllvm_json_zig_walk_nopol" });
    @export(&General.walkPol, .{ .name = "leanllvm_json_zig_walk_pol" });
}
