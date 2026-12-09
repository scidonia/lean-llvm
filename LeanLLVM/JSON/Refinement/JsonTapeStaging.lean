/-
The staging chain, from the real entry to the walk call.

This barrel is the one root import the chain needs: it collects the document
gate, the block loop and its window and refusal frames, the UTF-8 call and tail
rows, the success endpoint and its endpoint cells, the block-168 effect at both
of its entry edges, the 180 prefilter and the environment transport, and the
walk-call row that composes them at `pc = "202"`. The consumer module that
elaborates the twelve-slot adapter, `JsonTapeEntryStaging`, is deliberately not
imported here: it is the large consumer, built apart from the default target.

The walk-entry interface lives in `WalkSupply`; `WalkSuccess` imports only the
light modules and never the consumer, so a default build of this barrel does
not pull the consumer's cone.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapeStaging.GateRun
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopStep
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopRun
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopWalk
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopWindow
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopFrame
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopEmpty
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopEntry
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopExit
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Refusals
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm1
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm2
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm3
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Post
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8TailB
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Refusal
import LeanLLVM.JSON.Refinement.JsonTapeStaging.CallsBridge
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Dispatch
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Block168Mem
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Block168Empty
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Success
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8SuccessFinal
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Prefilter
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkEnv
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkSupply
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkSuccess
