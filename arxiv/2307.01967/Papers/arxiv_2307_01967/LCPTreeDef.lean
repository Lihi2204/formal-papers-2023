module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation

/-!
# Flat Array Representation and Monotone-Stack Definitions for LCP-Interval Trees

Provides the core data structures and single-pass monotone-stack transition functions for
`buildLCPTree`, separated from the structural correctness proofs in
`Papers.arxiv_2307_01967.LCPTree` so that both the pure proofs and the Word-RAM realization
`Papers.arxiv_2307_01967.WordRAM.LCPTreeProg` can unfold the transition functions directly.

## Main definitions

* `Papers.arxiv_2307_01967.LCPTree`: flat array representation of the LCP-interval tree.
* `Papers.arxiv_2307_01967.LCPTreeState`: monotone-stack intermediate state.
* `Papers.arxiv_2307_01967.lcpTreePop`, `lcpTreePopAndInternal`, `lcpTreePushLeaf`,
  `lcpTreeStep`, `lcpTreeInit`, `lcpTreePrefix`, `lcpTreeFlush`, `buildLCPTree`.
-/

namespace Papers.arxiv_2307_01967

public section

/-- Flat array representation of the LCP-interval tree (suffix tree topology) of a string `R`.
Node `0` is the root (`depth[0] = 0`, `parent[0] = 0`). Each non-root node `v` represents the
prefix of length `depth[v]` of `R.drop rep[v]`, occurring at suffix-array ranks `[lb[v], rb[v]]`. -/
structure LCPTree where
  /-- Number of nodes (including root `0`). -/
  numNodes : ℕ
  /-- String depth of each node (`depth[0] = 0`). -/
  depth : Array ℕ
  /-- Parent node in the LCP-interval tree (`parent[0] = 0`). -/
  parent : Array ℕ
  /-- Leftmost suffix-array rank in the node's interval. -/
  lb : Array ℕ
  /-- Rightmost suffix-array rank in the node's interval. -/
  rb : Array ℕ
  /-- Representative suffix starting position `sa[lb[v]]` in `R`. -/
  rep : Array ℕ
  /-- Leaf node id corresponding to each suffix-array rank `r < n`. -/
  leafOfRank : Array ℕ

/-- Intermediate monotone-stack state during linear-time LCP-interval tree construction. -/
structure LCPTreeState where
  /-- Node depth array. -/
  depth : Array ℕ
  /-- Node parent array. -/
  parent : Array ℕ
  /-- Node left-boundary rank array. -/
  lb : Array ℕ
  /-- Node right-boundary rank array. -/
  rb : Array ℕ
  /-- Node representative suffix starting position array. -/
  rep : Array ℕ
  /-- Leaf node id per suffix-array rank. -/
  leafOfRank : Array ℕ
  /-- Active open-node monotone stack (top is head). -/
  stack : List ℕ

/-- Pop all open nodes with depth strictly exceeding `h`, recording `rb[u] := r - 1` and tracking
the most recently popped node `lastPop`. -/
@[expose] def lcpTreePop (r h lastPop : ℕ) (st : LCPTreeState) : LCPTreeState × ℕ :=
  match _hstk : st.stack with
  | [] => (st, lastPop)
  | u :: rest =>
    if h < st.depth.getD u 0 then
      lcpTreePop r h u { st with rb := st.rb.setIfInBounds u (r - 1), stack := rest }
    else
      (st, lastPop)
termination_by st.stack.length
decreasing_by simp [_hstk]

/-- Pop nodes deeper than `h` and insert an internal branching node of depth `h` if needed. -/
@[expose] def lcpTreePopAndInternal (r h : ℕ) (st : LCPTreeState) : LCPTreeState :=
  let (st1, lastPop) := lcpTreePop r h 0 st
  let top1 := st1.stack.headD 0
  if st1.depth.getD top1 0 < h then
    let v := st1.depth.size
    { depth := st1.depth.push h
      parent := (st1.parent.push top1).setIfInBounds lastPop v
      lb := st1.lb.push (st1.lb.getD lastPop 0)
      rb := st1.rb.push 0
      rep := st1.rep.push (st1.rep.getD lastPop 0)
      leafOfRank := st1.leafOfRank
      stack := v :: st1.stack }
  else
    st1

/-- Push the leaf node for suffix-array rank `r` starting at position `pos` in a length-`n`
string. -/
@[expose] def lcpTreePushLeaf (n r pos : ℕ) (st2 : LCPTreeState) : LCPTreeState :=
  let top2 := st2.stack.headD 0
  let leaf := st2.depth.size
  { depth := st2.depth.push (n - pos)
    parent := st2.parent.push top2
    lb := st2.lb.push r
    rb := st2.rb.push 0
    rep := st2.rep.push pos
    leafOfRank := st2.leafOfRank.setIfInBounds r leaf
    stack := leaf :: st2.stack }

/-- Single rank step `r` of the monotone-stack LCP-interval tree builder. -/
@[expose] def lcpTreeStep (n : ℕ) (sa lcp : List ℕ) (r : ℕ) (st : LCPTreeState) : LCPTreeState :=
  lcpTreePushLeaf n r (sa.getD r 0) (lcpTreePopAndInternal r (lcp.getD r 0) st)

/-- Initial monotone-stack state containing only root `0`. -/
@[expose] def lcpTreeInit (n : ℕ) : LCPTreeState :=
  { depth := #[0], parent := #[0], lb := #[0], rb := #[0], rep := #[0],
    leafOfRank := Array.replicate n 0, stack := [0] }

/-- State after processing the first `k` suffix-array ranks. -/
@[expose] def lcpTreePrefix (n : ℕ) (sa lcp : List ℕ) : ℕ → LCPTreeState
  | 0 => lcpTreeInit n
  | r + 1 => lcpTreeStep n sa lcp r (lcpTreePrefix n sa lcp r)

/-- Flush all remaining open nodes on the stack, assigning `rb[u] := n - 1`. -/
@[expose] def lcpTreeFlush (n : ℕ) (st : LCPTreeState) : LCPTreeState :=
  match _hstk : st.stack with
  | [] => st
  | u :: rest =>
    lcpTreeFlush n { st with rb := st.rb.setIfInBounds u (n - 1), stack := rest }
termination_by st.stack.length
decreasing_by simp [_hstk]

/-- Construct the LCP-interval tree of a length-`n` string from its suffix array `sa` and
LCP array `lcp` in a single linear monotone-stack pass. -/
@[expose] def buildLCPTree (n : ℕ) (sa lcp : List ℕ) : LCPTree :=
  if n = 0 then
    { numNodes := 1, depth := #[0], parent := #[0], lb := #[0], rb := #[0], rep := #[0],
      leafOfRank := #[] }
  else
    let st := lcpTreeFlush n (lcpTreePrefix n sa lcp n)
    { numNodes := st.depth.size, depth := st.depth, parent := st.parent,
      lb := st.lb, rb := st.rb, rep := st.rep, leafOfRank := st.leafOfRank }

/-! ### Semantic step and projection API lemmas -/

/-- `lcpTreePop` on an empty stack returns `(st, lastPop)`. -/
theorem lcpTreePop_of_nil {r h lastPop : ℕ} {st : LCPTreeState} (hs : st.stack = []) :
    lcpTreePop r h lastPop st = (st, lastPop) := by
  rcases st with ⟨d, p, lb, rb, rep, lf, stk⟩; dsimp only at hs; subst hs
  rw [lcpTreePop]

/-- `lcpTreePop` step equation on a nonempty stack `u :: rest`. -/
theorem lcpTreePop_of_cons {r h lastPop u : ℕ} {rest : List ℕ} {st : LCPTreeState}
    (hs : st.stack = u :: rest) :
    lcpTreePop r h lastPop st =
      if h < st.depth.getD u 0 then
        lcpTreePop r h u { st with rb := st.rb.setIfInBounds u (r - 1), stack := rest }
      else (st, lastPop) := by
  rcases st with ⟨d, p, lb, rb, rep, lf, stk⟩; dsimp only at hs; subst hs
  rw [lcpTreePop]

/-- Step equation for `lcpTreePopAndInternal`. -/
theorem lcpTreePopAndInternal_eq (r h : ℕ) (st : LCPTreeState) :
    lcpTreePopAndInternal r h st =
      let (st1, lastPop) := lcpTreePop r h 0 st
      let top1 := st1.stack.headD 0
      if st1.depth.getD top1 0 < h then
        let v := st1.depth.size
        { depth := st1.depth.push h
          parent := (st1.parent.push top1).setIfInBounds lastPop v
          lb := st1.lb.push (st1.lb.getD lastPop 0)
          rb := st1.rb.push 0
          rep := st1.rep.push (st1.rep.getD lastPop 0)
          leafOfRank := st1.leafOfRank
          stack := v :: st1.stack }
      else st1 := rfl

/-- Depth array after `lcpTreePushLeaf`. -/
theorem lcpTreePushLeaf_depth (n r pos : ℕ) (st2 : LCPTreeState) :
    (lcpTreePushLeaf n r pos st2).depth = st2.depth.push (n - pos) := rfl

/-- Parent array after `lcpTreePushLeaf`. -/
theorem lcpTreePushLeaf_parent (n r pos : ℕ) (st2 : LCPTreeState) :
    (lcpTreePushLeaf n r pos st2).parent = st2.parent.push (st2.stack.headD 0) := rfl

/-- Left-bound array after `lcpTreePushLeaf`. -/
theorem lcpTreePushLeaf_lb (n r pos : ℕ) (st2 : LCPTreeState) :
    (lcpTreePushLeaf n r pos st2).lb = st2.lb.push r := rfl

/-- Right-bound array after `lcpTreePushLeaf`. -/
theorem lcpTreePushLeaf_rb (n r pos : ℕ) (st2 : LCPTreeState) :
    (lcpTreePushLeaf n r pos st2).rb = st2.rb.push 0 := rfl

/-- Representative-position array after `lcpTreePushLeaf`. -/
theorem lcpTreePushLeaf_rep (n r pos : ℕ) (st2 : LCPTreeState) :
    (lcpTreePushLeaf n r pos st2).rep = st2.rep.push pos := rfl

/-- Leaf-rank array after `lcpTreePushLeaf`. -/
theorem lcpTreePushLeaf_leafOfRank (n r pos : ℕ) (st2 : LCPTreeState) :
    (lcpTreePushLeaf n r pos st2).leafOfRank =
      st2.leafOfRank.setIfInBounds r st2.depth.size := rfl

/-- Stack after `lcpTreePushLeaf`. -/
theorem lcpTreePushLeaf_stack (n r pos : ℕ) (st2 : LCPTreeState) :
    (lcpTreePushLeaf n r pos st2).stack = st2.depth.size :: st2.stack := rfl

/-- Expansion of `lcpTreeStep`. -/
theorem lcpTreeStep_eq (n : ℕ) (sa lcp : List ℕ) (r : ℕ) (st : LCPTreeState) :
    lcpTreeStep n sa lcp r st =
      lcpTreePushLeaf n r (sa.getD r 0) (lcpTreePopAndInternal r (lcp.getD r 0) st) := rfl

/-- Initial depth array of `lcpTreeInit`. -/
theorem lcpTreeInit_depth (n : ℕ) : (lcpTreeInit n).depth = #[0] := rfl

/-- Initial parent array of `lcpTreeInit`. -/
theorem lcpTreeInit_parent (n : ℕ) : (lcpTreeInit n).parent = #[0] := rfl

/-- Initial left-bound array of `lcpTreeInit`. -/
theorem lcpTreeInit_lb (n : ℕ) : (lcpTreeInit n).lb = #[0] := rfl

/-- Initial right-bound array of `lcpTreeInit`. -/
theorem lcpTreeInit_rb (n : ℕ) : (lcpTreeInit n).rb = #[0] := rfl

/-- Initial representative array of `lcpTreeInit`. -/
theorem lcpTreeInit_rep (n : ℕ) : (lcpTreeInit n).rep = #[0] := rfl

/-- Initial leaf-rank array of `lcpTreeInit`. -/
theorem lcpTreeInit_leafOfRank (n : ℕ) :
    (lcpTreeInit n).leafOfRank = Array.replicate n 0 := rfl

/-- Initial stack of `lcpTreeInit`. -/
theorem lcpTreeInit_stack (n : ℕ) : (lcpTreeInit n).stack = [0] := rfl

/-- Base case of `lcpTreePrefix` at `0`. -/
theorem lcpTreePrefix_zero (n : ℕ) (sa lcp : List ℕ) :
    lcpTreePrefix n sa lcp 0 = lcpTreeInit n := rfl

/-- Recursive step of `lcpTreePrefix` at `r + 1`. -/
theorem lcpTreePrefix_succ (n : ℕ) (sa lcp : List ℕ) (r : ℕ) :
    lcpTreePrefix n sa lcp (r + 1) = lcpTreeStep n sa lcp r (lcpTreePrefix n sa lcp r) := rfl

/-- `lcpTreeFlush` on an empty stack returns `st`. -/
theorem lcpTreeFlush_of_nil {n : ℕ} {st : LCPTreeState} (hs : st.stack = []) :
    lcpTreeFlush n st = st := by
  rcases st with ⟨d, p, lb, rb, rep, lf, stk⟩; dsimp only at hs; subst hs
  rw [lcpTreeFlush]

/-- `lcpTreeFlush` step equation on a nonempty stack `u :: rest`. -/
theorem lcpTreeFlush_of_cons {n u : ℕ} {rest : List ℕ} {st : LCPTreeState}
    (hs : st.stack = u :: rest) :
    lcpTreeFlush n st =
      lcpTreeFlush n { st with rb := st.rb.setIfInBounds u (n - 1), stack := rest } := by
  rcases st with ⟨d, p, lb, rb, rep, lf, stk⟩; dsimp only at hs; subst hs
  rw [lcpTreeFlush]

/-- Unfolding equation for `buildLCPTree` when `n ≠ 0`. -/
theorem buildLCPTree_of_ne_zero {n : ℕ} (hn : n ≠ 0) (sa lcp : List ℕ) :
    buildLCPTree n sa lcp =
      let st := lcpTreeFlush n (lcpTreePrefix n sa lcp n)
      { numNodes := st.depth.size, depth := st.depth, parent := st.parent,
        lb := st.lb, rb := st.rb, rep := st.rep, leafOfRank := st.leafOfRank } := by
  unfold buildLCPTree; simp [hn]

end

end Papers.arxiv_2307_01967
