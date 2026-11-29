/-
The token accumulators' correspondence to the reference forward stream.

The reference descent builds a value's tokens with `List.append` at every
container node.  A replacement may build the same tokens by another structure:
a reverse-order accumulator reversed once at the boundary, a difference list
applied to the empty suffix, or a growable array converted to a list.  Each has
a different obligation at that boundary, and this module states and proves them
over the same expression shape the descent builds: every container branch is an
`app`, every leaf a `single`.

Nothing here assumes the input; the theorems quantify over an arbitrary token
expression.  The runtime check that a concrete descent's stream equals the
reference's is `probes/bench/PublicProfile.lean`'s `out_fnv` comparison.
-/
import LeanLLVM.JSON.Tape

namespace LeanLLVM.JSON.TokenAssembly

open LeanLLVM.JSON

/-- A token sequence as the descent assembles it: empty, one token, or the
concatenation of two sequences.  Every container branch in `Parse.lean` is one
`app` and every leaf is one `single`. -/
inductive Tree where
  | empty
  | single (t : Token)
  | app (l r : Tree)
deriving Repr

/-- The forward token list a tree denotes. -/
def Tree.forward : Tree → List Token
  | .empty => []
  | .single t => [t]
  | .app l r => l.forward ++ r.forward

/-! ### Reversed accumulation

The reversed structure holds a sequence backwards.  Concatenating `l` then `r`
therefore prepends `r`'s tokens to `l`'s: the append is swapped.  One `reverse`
at the boundary recovers `forward`. -/

/-- The reversed accumulator's evaluation. -/
def Tree.evalRev : Tree → List Token
  | .empty => []
  | .single t => [t]
  | .app l r => r.evalRev ++ l.evalRev

/-- The boundary obligation: concatenating in reverse order is the reverse of
concatenating forward.  This is the lemma a returned reversed list needs at
every `app`. -/
theorem reverse_append_swap (a b : List Token) :
    (b ++ a).reverse = a.reverse ++ b.reverse := by
  simp [List.reverse_append]

/-- A reversed tree, reversed once, is the forward tree. -/
theorem evalRev_correct (e : Tree) : e.evalRev.reverse = e.forward := by
  induction e with
  | empty => rfl
  | single t => rfl
  | app l r ihl ihr =>
      simp [Tree.evalRev, Tree.forward, List.reverse_append, ihl, ihr]

/-- A left fold that conses each token as it is met produces the stream
backwards.  The threaded reversed accumulator ends in exactly this shape, so
its boundary is the same `reverse`. -/
theorem foldl_cons_eq (ts : List Token) :
    ∀ acc, ts.foldl (fun acc t => t :: acc) acc = ts.reverse ++ acc := by
  induction ts with
  | nil => intro acc; rfl
  | cons t ts ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp [List.reverse_cons, List.append_assoc]

/-- The threaded accumulator's boundary: reversing the cons fold recovers the
stream in the order it was met. -/
theorem reverse_cons_fold (ts : List Token) :
    (ts.foldl (fun acc t => t :: acc) []).reverse = ts := by
  rw [foldl_cons_eq ts []]
  simp

/-! ### Difference-list accumulation

The difference list is a suffix function.  Its obligation is that applying it
to the empty suffix yields the forward stream, which follows from the
append-homomorphism law below. -/

/-- The difference-list accumulator's evaluation. -/
def Tree.evalD : Tree → (List Token → List Token)
  | .empty => id
  | .single t => fun acc => t :: acc
  | .app l r => fun acc => l.evalD (r.evalD acc)

/-- A difference-list value prepends its own forward stream to any suffix. -/
theorem evalD_append (e : Tree) (acc : List Token) :
    e.evalD acc = e.forward ++ acc := by
  induction e generalizing acc with
  | empty => rfl
  | single t => rfl
  | app l r ihl ihr =>
      simp [Tree.evalD, Tree.forward, ihl, ihr, List.append_assoc]

/-- The difference-list accumulator's correspondence with the reference
stream. -/
theorem evalD_correct (e : Tree) : e.evalD [] = e.forward := by
  simpa using evalD_append e []

/-! ### Array accumulation

A growable array appends each token and is converted to a list at the
boundary.  Its obligation is the push/append correspondence and the fold law
over the same expression shape. -/

/-- The array accumulator's evaluation: append the tree's tokens to a caller's
array. -/
def Tree.evalArr : Tree → Array Token → Array Token
  | .empty => id
  | .single t => fun a => a.push t
  | .app l r => fun a => r.evalArr (l.evalArr a)

/-- Pushing one token corresponds to appending its singleton list. -/
theorem array_push_toList (a : Array Token) (t : Token) :
    (a.push t).toList = a.toList ++ [t] := by
  simp [Array.toList_push]

/-- An array accumulator appends its forward stream to the caller's array. -/
theorem evalArr_append (e : Tree) (a : Array Token) :
    (e.evalArr a).toList = a.toList ++ e.forward := by
  induction e generalizing a with
  | empty => simp [Tree.evalArr, Tree.forward]
  | single t => simp [Tree.evalArr, Tree.forward, array_push_toList]
  | app l r ihl ihr =>
      simp [Tree.evalArr, Tree.forward, ihl, ihr, List.append_assoc]

/-- The array accumulator's correspondence with the reference stream. -/
theorem evalArr_correct (e : Tree) : (e.evalArr #[]).toList = e.forward := by
  simpa using evalArr_append e #[]

end LeanLLVM.JSON.TokenAssembly
