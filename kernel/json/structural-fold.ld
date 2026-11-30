/* Pin the structural fold to a fixed page phase.

   Lean compiles its generated C with -ffunction-sections, so each definition
   is its own input section and the linker decides where it lands.  Without
   this script `StructuralSummary.foldWordLoop` and
   `StructuralSummary.summaryOfTapeFast` move whenever an object is added
   before them, and the hot loop's phase within a 64-byte fetch window moves
   with them: fold-only cost on escaped-32k measured 2.02 to 2.49 microseconds
   across placements for byte-identical code.

   The section is 4 KiB aligned and starts at a fixed phase, so neither a
   relink nor a source change elsewhere can move the fold.  0x20 is the phase
   the reference host measured fastest, and the phase the pre-pin baseline
   happened to occupy; a fixed phase is what removes the swing.  The page
   number is a second-order variable at most: across the sixteen 4 KiB pages
   measured at phase 0x20 the fold moved by under 0.5%, against 23% for the
   phase.  If the definitions or their mangled names change the KEEPs stop
   matching and the link fails on the assertion below;
   probes/bench/flat/endpoint-build.sh also checks the phase of the address it
   produced. */
SECTIONS
{
  .text.structural_fold : ALIGN(4096)
  {
    . = 0x20;
    KEEP(*(.text.lp_LeanLLVM_LeanLLVM_JSON_StructuralSummary_foldWordLoop___redArg))
    KEEP(*(.text.lp_LeanLLVM_LeanLLVM_JSON_StructuralSummary_summaryOfTapeFast))
  }
  ASSERT(SIZEOF(.text.structural_fold) > 0x700,
         "structural fold sections not found; update kernel/json/structural-fold.ld")
}
INSERT BEFORE .text;
