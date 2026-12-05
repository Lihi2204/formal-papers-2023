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

public import Papers.arxiv_2307_01967.SuffixTreeDAWG
public import Papers.arxiv_2307_01967.WordRAM.Primitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Explicit-Stack DFS Kernel for Linear-Time Primary Parent Computation (`primDFSLoopProg`)

Certified explicit-stack DFS `Memory.Prog` (`Realizes .exact`, zero local work) answering offline
level-ancestor queries `ancAtDepth t V u (depth[y] - 1)` for all non-root nodes `y` with
`depth[y] ≥ 2` in `O(V)` (`≤ 12 * (qCnt + 2 * V - 1)`) memory operations.

## Main definitions

* `Papers.arxiv_2307_01967.PrimDFSArgs`, `Papers.arxiv_2307_01967.PrimDFSState`,
  `Papers.arxiv_2307_01967.PrimDFSRun`: descriptors and loop state for the explicit-stack DFS.
* `Papers.arxiv_2307_01967.primDFSLoopProg`, `Papers.arxiv_2307_01967.PrimDFSLoopSafe`:
  `Memory.Prog` executing `steps` DFS transitions and maintaining `anc[depth[u]] = u`.
* `Papers.arxiv_2307_01967.DFSCSRProps`, `Papers.arxiv_2307_01967.PrimDFSMemDisjoint`,
  `Papers.arxiv_2307_01967.DFSInv`: CSR validity, buffer disjointness, and loop invariant.

## Main results

* `Papers.arxiv_2307_01967.primDFSLoopProg_realizes`: `Realizes .exact` with zero local work.
* `Papers.arxiv_2307_01967.primDFSLoopProg_spec`: correctness, `ValidHistory`, and
  `≤ 12 * steps` memory-cost certificate answering every query in `qList[0..qCnt)`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-- Nine-word descriptor of the read-only CSR tables and working arrays for explicit-stack DFS. -/
structure PrimDFSArgs where
  /-- LCP-tree `depth[0..V)` base address. -/
  depthBase : ℕ
  /-- Output primary-parent array `prim[0..V)` base address. -/
  primBase : ℕ
  /-- Children CSR offsets `cHead[0..V+1)` base address. -/
  cHead : ℕ
  /-- Children CSR entries `cList[0..V-1)` base address. -/
  cList : ℕ
  /-- Leaf-query CSR offsets `qHead[0..V+1)` base address. -/
  qHead : ℕ
  /-- Leaf-query CSR entries `qList[0..qCnt)` base address. -/
  qList : ℕ
  /-- Explicit DFS stack node array `stkNode[0..V)` base address. -/
  stkNode : ℕ
  /-- Explicit DFS stack child-cursor array `stkIdx[0..V)` base address. -/
  stkIdx : ℕ
  /-- Active root-to-node ancestor table `anc[0..n+1)` indexed by depth. -/
  anc : ℕ

/-- Faithful nine-word encoding of `PrimDFSArgs`. -/
word_enc_structure encPrimDFSArgs : PrimDFSArgs where
  depthBase : wordWords, primBase : wordWords, cHead : wordWords, cList : wordWords,
  qHead : wordWords, qList : wordWords, stkNode : wordWords, stkIdx : wordWords, anc : wordWords

/-- Registered `WordEncoding` for `PrimDFSArgs`. -/
instance : WordEncoding PrimDFSArgs := ⟨9, encPrimDFSArgs⟩

/-- Three-word mutable state of the explicit-stack DFS. -/
structure PrimDFSState where
  /-- Current stack height (`sp ≤ V`). -/
  sp : ℕ
  /-- Current query index in `qList` for the active top node. -/
  qIdx : ℕ
  /-- Exclusive end index in `qList` for the active top node. -/
  qEnd : ℕ

/-- Faithful three-word encoding of `PrimDFSState`. -/
word_enc_structure encPrimDFSState : PrimDFSState where
  sp : wordWords, qIdx : wordWords, qEnd : wordWords

/-- Registered `WordEncoding` for `PrimDFSState`. -/
instance : WordEncoding PrimDFSState := ⟨3, encPrimDFSState⟩

/-- Three-word runtime launch parameters `(steps, q0, q1)` for `primDFSLoopProg`. -/
structure PrimDFSRun where
  /-- Exact number of DFS transitions `qCnt + (V - 1) + V`. -/
  steps : ℕ
  /-- Initial query start index `qHead[0]` for the root. -/
  q0 : ℕ
  /-- Initial query end index `qHead[1]` for the root. -/
  q1 : ℕ

/-- Faithful three-word encoding of `PrimDFSRun`. -/
word_enc_structure encPrimDFSRun : PrimDFSRun where
  steps : wordWords, q0 : wordWords, q1 : wordWords

/-- Registered `WordEncoding` for `PrimDFSRun`. -/
instance : WordEncoding PrimDFSRun := ⟨3, encPrimDFSRun⟩

/-- Single `O(1)` transition of the explicit-stack DFS: answer one pending query at the top node,
push its next child while updating `anc[depth[c]] := c`, or pop the finished top node. -/
def primDFSStep (x : PrimDFSArgs × PrimDFSState) : Memory.Prog PrimDFSState := do
  let d := x.1
  let st := x.2
  if st.qIdx < st.qEnd then
    let y ← Memory.read (d.qList + st.qIdx)
    let dy ← Memory.read (d.depthBase + y)
    let ans ← Memory.read (d.anc + (dy - 1))
    Memory.write (d.primBase + y) ans
    pure ⟨st.sp, st.qIdx + 1, st.qEnd⟩
  else
    let u ← Memory.read (d.stkNode + (st.sp - 1))
    let idx ← Memory.read (d.stkIdx + (st.sp - 1))
    let cEnd ← Memory.read (d.cHead + (u + 1))
    if idx < cEnd then
      let c ← Memory.read (d.cList + idx)
      let dc ← Memory.read (d.depthBase + c)
      let cStart ← Memory.read (d.cHead + c)
      let qc0 ← Memory.read (d.qHead + c)
      let qc1 ← Memory.read (d.qHead + (c + 1))
      Memory.write (d.stkIdx + (st.sp - 1)) (idx + 1)
      Memory.write (d.stkNode + st.sp) c
      Memory.write (d.stkIdx + st.sp) cStart
      Memory.write (d.anc + dc) c
      pure ⟨st.sp + 1, qc0, qc1⟩
    else
      pure ⟨st.sp - 1, st.qIdx, st.qEnd⟩

/-- Safety precondition for a single `primDFSStep` transition. -/
abbrev PrimDFSStepSafe (w : ℕ) (x : PrimDFSArgs × PrimDFSState) (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  Fits w 1 ∧
    (st.qIdx < st.qEnd →
      let y := s.mem (d.qList + st.qIdx)
      let dy := s.mem (d.depthBase + y)
      1 ≤ dy ∧ Fits w (d.qList + st.qIdx) ∧ Fits w (d.depthBase + y) ∧
        Fits w (d.anc + (dy - 1)) ∧ Fits w (d.primBase + y) ∧ Fits w (st.qIdx + 1)) ∧
    (¬ st.qIdx < st.qEnd →
      let u := s.mem (d.stkNode + (st.sp - 1))
      let idx := s.mem (d.stkIdx + (st.sp - 1))
      let cEnd := s.mem (d.cHead + (u + 1))
      1 ≤ st.sp ∧ Fits w (d.stkNode + (st.sp - 1)) ∧ Fits w (d.stkIdx + (st.sp - 1)) ∧
        Fits w (u + 1) ∧ Fits w (d.cHead + (u + 1)) ∧
        (idx < cEnd →
          let c := s.mem (d.cList + idx)
          let dc := s.mem (d.depthBase + c)
          Fits w (d.cList + idx) ∧ Fits w (d.depthBase + c) ∧ Fits w (d.cHead + c) ∧
          Fits w (d.qHead + c) ∧ Fits w (c + 1) ∧ Fits w (d.qHead + (c + 1)) ∧
          Fits w (idx + 1) ∧ Fits w (d.stkNode + st.sp) ∧ Fits w (d.stkIdx + st.sp) ∧
          Fits w (d.anc + dc) ∧ Fits w (st.sp + 1)))

/-- `realize` certificate for `primDFSStep`. -/
theorem primDFSStep_realizes :
    Realizes .exact primDFSStep (appendWords encPrimDFSArgs encPrimDFSState) encPrimDFSState
      PrimDFSStepSafe (fun _ _ => 0) := by
  unfold primDFSStep
  realize
  all_goals
    rcases h with ⟨h1, hq, hnq⟩
    first
    | exact (hq (by assumption)).1
    | exact (hq (by assumption)).2.1
    | exact (hq (by assumption)).2.2.1
    | exact (hq (by assumption)).2.2.2.1
    | exact (hq (by assumption)).2.2.2.2.1
    | exact (hq (by assumption)).2.2.2.2.2
    | exact (hnq (by assumption)).1
    | exact (hnq (by assumption)).2.1
    | exact (hnq (by assumption)).2.2.1
    | exact (hnq (by assumption)).2.2.2.2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.2.2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.2.2.2.2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.2.2.2.2.2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.2.2.2.2.2.2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.2.2.2.2.2.2.2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.2.2.2.2.2.2.2.2.1
    | exact ((hnq (by assumption)).2.2.2.2.2 (by assumption)).2.2.2.2.2.2.2.2.2.2

/-- Fixed-count explicit-stack DFS loop executing `x.2.steps` transitions from root stack `[0]`. -/
def primDFSLoopProg (x : PrimDFSArgs × PrimDFSRun) : Memory.Prog PrimDFSState :=
  iterate primDFSStep x.1 x.2.steps ⟨1, x.2.q0, x.2.q1⟩

/-- Safety precondition for `primDFSLoopProg`. -/
def PrimDFSLoopSafe (w : ℕ) (x : PrimDFSArgs × PrimDFSRun) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe primDFSStep PrimDFSStepSafe w x.1 x.2.steps ⟨1, x.2.q0, x.2.q1⟩ s

end

private theorem one_le_memoryCost_primDFSStep (x : PrimDFSArgs × PrimDFSState)
    (s : Memory.State) : 1 ≤ memoryCost (primDFSStep x) s := by
  unfold primDFSStep; dsimp only
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega

private theorem iterationSafe_fst_prim {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (safe : ℕ → α × γ → Memory.State → Prop) (w : ℕ) (x : α × β) (m : ℕ) (st : γ)
    (s : Memory.State) (h : iterationSafe step safe w x.1 m st s) :
    iterationSafe (fun p : (α × β) × γ => step (p.1.1, p.2))
      (fun w p s => safe w (p.1.1, p.2) s) w x m st s := by
  induction m generalizing st s with
  | zero => exact trivial
  | succ m ih => exact ⟨h.1, ih _ _ h.2⟩

public section

/-- `realize` certificate for `primDFSLoopProg` (`Realizes .exact`, zero local work). -/
theorem primDFSLoopProg_realizes :
    Realizes .exact primDFSLoopProg (appendWords encPrimDFSArgs encPrimDFSRun) encPrimDFSState
      PrimDFSLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact primDFSLoopProg (appendWords encPrimDFSArgs encPrimDFSRun)
      encPrimDFSState PrimDFSLoopSafe
      (fun x s => iterationWork primDFSStep (fun _ _ => 0) x.1 x.2.steps
        ⟨1, x.2.q0, x.2.q1⟩ s) := by
    unfold primDFSLoopProg
    realize [primDFSStep_realizes]
    all_goals
      rcases h with ⟨h1, hit⟩
      first
      | exact h1
      | exact iterationSafe_fst_prim primDFSStep PrimDFSStepSafe _ _ _ _ _ hit
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le primDFSStep one_le_memoryCost_primDFSStep x.1 x.2.steps
    ⟨1, x.2.q0, x.2.q1⟩ s
  unfold primDFSLoopProg
  omega

/-- CSR specification for the children table `(cHead, cList)` and leaf-query table
`(qHead, qList)` read by `primDFSLoopProg`. -/
structure DFSCSRProps (d : PrimDFSArgs) (t : LCPTree) (rk : Array ℕ)
    (V n qCnt : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Children CSR offsets are non-decreasing. -/
  cHead_mono : ∀ b < V, m (d.cHead + b) ≤ m (d.cHead + (b + 1))
  /-- Total children CSR entries equal `V - 1`. -/
  cHead_end : m (d.cHead + V) = V - 1
  /-- Every entry in `u`'s child bucket is a valid non-root child of `u`. -/
  cList_child : ∀ u < V, ∀ p, m (d.cHead + u) ≤ p → p < m (d.cHead + (u + 1)) →
    0 < m (d.cList + p) ∧ m (d.cList + p) < V ∧ t.parent.getD (m (d.cList + p)) 0 = u
  /-- Every non-root node `c` appears in its parent's child bucket. -/
  cList_surj : ∀ c, 0 < c → c < V → ∃ p,
    m (d.cHead + t.parent.getD c 0) ≤ p ∧ p < m (d.cHead + (t.parent.getD c 0 + 1)) ∧
    m (d.cList + p) = c
  /-- Entries of `cList[0..V-1)` are pairwise distinct. -/
  cList_inj : ∀ p₁ p₂, p₁ < V - 1 → p₂ < V - 1 →
    m (d.cList + p₁) = m (d.cList + p₂) → p₁ = p₂
  /-- Query CSR starts at `0`. -/
  qHead_zero : m (d.qHead + 0) = 0
  /-- Query CSR offsets are non-decreasing. -/
  qHead_mono : ∀ b < V, m (d.qHead + b) ≤ m (d.qHead + (b + 1))
  /-- Total query CSR entries equal `qCnt`. -/
  qHead_end : m (d.qHead + V) = qCnt
  /-- Every query entry in `qList[0..qCnt)` is a valid node index `< V`. -/
  qList_lt : ∀ p < qCnt, m (d.qList + p) < V
  /-- Every entry in `u`'s query bucket asks for `ancAtDepth t V u (depth[y] - 1)`. -/
  qList_spec : ∀ u < V, ∀ p, m (d.qHead + u) ≤ p → p < m (d.qHead + (u + 1)) →
    let y := m (d.qList + p)
    0 < y ∧ y < V ∧ 2 ≤ t.depth.getD y 0 ∧
    primaryParentOf t rk y = ancAtDepth t V u (t.depth.getD y 0 - 1) ∧
    t.depth.getD (primaryParentOf t rk y) 0 = t.depth.getD y 0 - 1 ∧
    t.depth.getD y 0 - 1 ≤ n
  /-- Every non-root node `y` with `depth[y] ≥ 2` appears in some bucket of `qList`. -/
  qList_surj : ∀ y, 0 < y → y < V → 2 ≤ t.depth.getD y 0 →
    ∃ u < V, ∃ p, m (d.qHead + u) ≤ p ∧ p < m (d.qHead + (u + 1)) ∧ m (d.qList + p) = y

/-- Buffer disjointness between the writable DFS arrays `(prim, stkNode, stkIdx, anc)` and all
read-only tables `(depth, cHead, cList, qHead, qList)`. -/
structure PrimDFSMemDisjoint (d : PrimDFSArgs) (V n qCnt : ℕ) : Prop where
  /-- Read-only tables are disjoint from `prim`. -/
  ro_prim : ∀ a, (d.depthBase ≤ a ∧ a < d.depthBase + V) ∨
      (d.cHead ≤ a ∧ a < d.cHead + V + 1) ∨ (d.cList ≤ a ∧ a < d.cList + (V - 1)) ∨
      (d.qHead ≤ a ∧ a < d.qHead + V + 1) ∨ (d.qList ≤ a ∧ a < d.qList + qCnt) →
    ¬(d.primBase ≤ a ∧ a < d.primBase + V)
  /-- Read-only tables are disjoint from `stkNode`. -/
  ro_stkN : ∀ a, (d.depthBase ≤ a ∧ a < d.depthBase + V) ∨
      (d.cHead ≤ a ∧ a < d.cHead + V + 1) ∨ (d.cList ≤ a ∧ a < d.cList + (V - 1)) ∨
      (d.qHead ≤ a ∧ a < d.qHead + V + 1) ∨ (d.qList ≤ a ∧ a < d.qList + qCnt) →
    ¬(d.stkNode ≤ a ∧ a < d.stkNode + V)
  /-- Read-only tables are disjoint from `stkIdx`. -/
  ro_stkI : ∀ a, (d.depthBase ≤ a ∧ a < d.depthBase + V) ∨
      (d.cHead ≤ a ∧ a < d.cHead + V + 1) ∨ (d.cList ≤ a ∧ a < d.cList + (V - 1)) ∨
      (d.qHead ≤ a ∧ a < d.qHead + V + 1) ∨ (d.qList ≤ a ∧ a < d.qList + qCnt) →
    ¬(d.stkIdx ≤ a ∧ a < d.stkIdx + V)
  /-- Read-only tables are disjoint from `anc`. -/
  ro_anc : ∀ a, (d.depthBase ≤ a ∧ a < d.depthBase + V) ∨
      (d.cHead ≤ a ∧ a < d.cHead + V + 1) ∨ (d.cList ≤ a ∧ a < d.cList + (V - 1)) ∨
      (d.qHead ≤ a ∧ a < d.qHead + V + 1) ∨ (d.qList ≤ a ∧ a < d.qList + qCnt) →
    ¬(d.anc ≤ a ∧ a < d.anc + n + 1)
  /-- `prim` disjoint from `stkNode`. -/
  prim_stkN : d.primBase + V ≤ d.stkNode ∨ d.stkNode + V ≤ d.primBase
  /-- `prim` disjoint from `stkIdx`. -/
  prim_stkI : d.primBase + V ≤ d.stkIdx ∨ d.stkIdx + V ≤ d.primBase
  /-- `prim` disjoint from `anc`. -/
  prim_anc : d.primBase + V ≤ d.anc ∨ d.anc + n + 1 ≤ d.primBase
  /-- `stkNode` disjoint from `stkIdx`. -/
  stkN_stkI : d.stkNode + V ≤ d.stkIdx ∨ d.stkIdx + V ≤ d.stkNode
  /-- `stkNode` disjoint from `anc`. -/
  stkN_anc : d.stkNode + V ≤ d.anc ∨ d.anc + n + 1 ≤ d.stkNode
  /-- `stkIdx` disjoint from `anc`. -/
  stkI_anc : d.stkIdx + V ≤ d.anc ∨ d.anc + n + 1 ≤ d.stkIdx

/-- Step-indexed invariant for the explicit-stack DFS `primDFSLoopProg`. -/
@[expose] def DFSInv (d : PrimDFSArgs) (t : LCPTree) (rk : Array ℕ) (V n qCnt : ℕ)
    (s_base : Memory.State) (rem : ℕ) (st : PrimDFSState) (s : Memory.State) : Prop :=
  s.frontier = s_base.frontier ∧
  (∀ a, ¬(d.primBase ≤ a ∧ a < d.primBase + V) →
    ¬(d.stkNode ≤ a ∧ a < d.stkNode + V) →
    ¬(d.stkIdx ≤ a ∧ a < d.stkIdx + V) →
    ¬(d.anc ≤ a ∧ a < d.anc + n + 1) → s.mem a = s_base.mem a) ∧
  ∃ (path : List (ℕ × ℕ)) (pushed popped answered : Finset ℕ),
    path.length = st.sp ∧
    pushed ⊆ Finset.range V ∧ popped ⊆ pushed ∧ answered ⊆ Finset.range qCnt ∧ 0 ∈ pushed ∧
    (∀ w ∈ pushed, w = 0 ∨ t.parent.getD w 0 ∈ pushed) ∧
    rem = (qCnt - answered.card) + (V - pushed.card) + (V - popped.card) ∧
    (path.map Prod.fst).Nodup ∧
    (∀ u, u ∈ pushed ↔ u ∈ popped ∨ u ∈ path.map Prod.fst) ∧
    (∀ u, u ∈ popped → u ∉ path.map Prod.fst) ∧
    (∀ j (hj : j < path.length),
      s.mem (d.stkNode + j) = (path.reverse[j]'(by simpa using hj)).1 ∧
      s.mem (d.stkIdx + j) = (path.reverse[j]'(by simpa using hj)).2) ∧
    (∀ (hne : path ≠ []), (path.getLast hne).1 = 0) ∧
    (∀ j (hj : j + 1 < path.length),
      0 < (path[j]'(by omega)).1 ∧ t.parent.getD (path[j]'(by omega)).1 0 = path[j + 1].1) ∧
    (∀ e ∈ path, e.1 < V ∧ s.mem (d.anc + t.depth.getD e.1 0) = e.1 ∧
      s_base.mem (d.cHead + e.1) ≤ e.2 ∧ e.2 ≤ s_base.mem (d.cHead + (e.1 + 1))) ∧
    (∀ j (hj : j < path.length),
      let u := path[j].1; let idx := path[j].2
      (∀ p, idx ≤ p → p < s_base.mem (d.cHead + (u + 1)) →
        s_base.mem (d.cList + p) ∉ pushed) ∧
      (j = 0 → ∀ p, s_base.mem (d.cHead + u) ≤ p → p < idx →
        s_base.mem (d.cList + p) ∈ popped) ∧
      (∀ j' (_ : j = j' + 1), s_base.mem (d.cHead + u) < idx ∧
        s_base.mem (d.cList + (idx - 1)) = (path[j']'(by omega)).1 ∧
        ∀ p, s_base.mem (d.cHead + u) ≤ p → p < idx - 1 →
          s_base.mem (d.cList + p) ∈ popped)) ∧
    (∀ u ∈ popped,
      (∀ p, s_base.mem (d.cHead + u) ≤ p → p < s_base.mem (d.cHead + (u + 1)) →
        s_base.mem (d.cList + p) ∈ popped) ∧
      (∀ p, s_base.mem (d.qHead + u) ≤ p → p < s_base.mem (d.qHead + (u + 1)) → p ∈ answered)) ∧
    st.qIdx ≤ st.qEnd ∧
    (st.qIdx < st.qEnd → ∃ u, path.head?.map Prod.fst = some u ∧
      s_base.mem (d.qHead + u) ≤ st.qIdx ∧ st.qEnd = s_base.mem (d.qHead + (u + 1)) ∧
      (∀ p, s_base.mem (d.qHead + u) ≤ p → p < st.qIdx → p ∈ answered) ∧
      (∀ p, st.qIdx ≤ p → p < st.qEnd → p ∉ answered) ∧
      (∀ w ∈ pushed, w ≠ u → ∀ p, s_base.mem (d.qHead + w) ≤ p →
        p < s_base.mem (d.qHead + (w + 1)) → p ∈ answered)) ∧
    (st.qIdx = st.qEnd → ∀ w ∈ pushed, ∀ p, s_base.mem (d.qHead + w) ≤ p →
      p < s_base.mem (d.qHead + (w + 1)) → p ∈ answered) ∧
    (∀ w < V, w ∉ pushed → ∀ p, s_base.mem (d.qHead + w) ≤ p →
      p < s_base.mem (d.qHead + (w + 1)) → p ∉ answered) ∧
    (∀ p ∈ answered, s.mem (d.primBase + s_base.mem (d.qList + p)) =
      primaryParentOf t rk (s_base.mem (d.qList + p))) ∧
    (∀ y < V, (∀ p < qCnt, s_base.mem (d.qList + p) ≠ y) →
      s.mem (d.primBase + y) = s_base.mem (d.primBase + y))

/-- Componentwise characterization of `DFSInv`. -/
theorem dfsInv_iff (d : PrimDFSArgs) (t : LCPTree) (rk : Array ℕ) (V n qCnt : ℕ)
    (s_base : Memory.State) (rem : ℕ) (st : PrimDFSState) (s : Memory.State) :
    DFSInv d t rk V n qCnt s_base rem st s ↔
      s.frontier = s_base.frontier ∧
      (∀ a, ¬(d.primBase ≤ a ∧ a < d.primBase + V) →
        ¬(d.stkNode ≤ a ∧ a < d.stkNode + V) →
        ¬(d.stkIdx ≤ a ∧ a < d.stkIdx + V) →
        ¬(d.anc ≤ a ∧ a < d.anc + n + 1) → s.mem a = s_base.mem a) ∧
      ∃ (path : List (ℕ × ℕ)) (pushed popped answered : Finset ℕ),
        path.length = st.sp ∧
        pushed ⊆ Finset.range V ∧ popped ⊆ pushed ∧ answered ⊆ Finset.range qCnt ∧ 0 ∈ pushed ∧
        (∀ w ∈ pushed, w = 0 ∨ t.parent.getD w 0 ∈ pushed) ∧
        rem = (qCnt - answered.card) + (V - pushed.card) + (V - popped.card) ∧
        (path.map Prod.fst).Nodup ∧
        (∀ u, u ∈ pushed ↔ u ∈ popped ∨ u ∈ path.map Prod.fst) ∧
        (∀ u, u ∈ popped → u ∉ path.map Prod.fst) ∧
        (∀ j (hj : j < path.length),
          s.mem (d.stkNode + j) = (path.reverse[j]'(by simpa using hj)).1 ∧
          s.mem (d.stkIdx + j) = (path.reverse[j]'(by simpa using hj)).2) ∧
        (∀ (hne : path ≠ []), (path.getLast hne).1 = 0) ∧
        (∀ j (hj : j + 1 < path.length),
          0 < (path[j]'(by omega)).1 ∧ t.parent.getD (path[j]'(by omega)).1 0 = path[j + 1].1) ∧
        (∀ e ∈ path, e.1 < V ∧ s.mem (d.anc + t.depth.getD e.1 0) = e.1 ∧
          s_base.mem (d.cHead + e.1) ≤ e.2 ∧ e.2 ≤ s_base.mem (d.cHead + (e.1 + 1))) ∧
        (∀ j (hj : j < path.length),
          let u := path[j].1; let idx := path[j].2
          (∀ p, idx ≤ p → p < s_base.mem (d.cHead + (u + 1)) →
            s_base.mem (d.cList + p) ∉ pushed) ∧
          (j = 0 → ∀ p, s_base.mem (d.cHead + u) ≤ p → p < idx →
            s_base.mem (d.cList + p) ∈ popped) ∧
          (∀ j' (_ : j = j' + 1), s_base.mem (d.cHead + u) < idx ∧
            s_base.mem (d.cList + (idx - 1)) = (path[j']'(by omega)).1 ∧
            ∀ p, s_base.mem (d.cHead + u) ≤ p → p < idx - 1 →
              s_base.mem (d.cList + p) ∈ popped)) ∧
        (∀ u ∈ popped,
          (∀ p, s_base.mem (d.cHead + u) ≤ p → p < s_base.mem (d.cHead + (u + 1)) →
            s_base.mem (d.cList + p) ∈ popped) ∧
          (∀ p, s_base.mem (d.qHead + u) ≤ p → p < s_base.mem (d.qHead + (u + 1)) →
            p ∈ answered)) ∧
        st.qIdx ≤ st.qEnd ∧
        (st.qIdx < st.qEnd → ∃ u, path.head?.map Prod.fst = some u ∧
          s_base.mem (d.qHead + u) ≤ st.qIdx ∧ st.qEnd = s_base.mem (d.qHead + (u + 1)) ∧
          (∀ p, s_base.mem (d.qHead + u) ≤ p → p < st.qIdx → p ∈ answered) ∧
          (∀ p, st.qIdx ≤ p → p < st.qEnd → p ∉ answered) ∧
          (∀ w ∈ pushed, w ≠ u → ∀ p, s_base.mem (d.qHead + w) ≤ p →
            p < s_base.mem (d.qHead + (w + 1)) → p ∈ answered)) ∧
        (st.qIdx = st.qEnd → ∀ w ∈ pushed, ∀ p, s_base.mem (d.qHead + w) ≤ p →
          p < s_base.mem (d.qHead + (w + 1)) → p ∈ answered) ∧
        (∀ w < V, w ∉ pushed → ∀ p, s_base.mem (d.qHead + w) ≤ p →
          p < s_base.mem (d.qHead + (w + 1)) → p ∉ answered) ∧
        (∀ p ∈ answered, s.mem (d.primBase + s_base.mem (d.qList + p)) =
          primaryParentOf t rk (s_base.mem (d.qList + p))) ∧
        (∀ y < V, (∀ p < qCnt, s_base.mem (d.qList + p) ≠ y) →
          s.mem (d.primBase + y) = s_base.mem (d.primBase + y)) := Iff.rfl

end

private theorem nat_sub_eq_succ {a b : ℕ} (h : b < a) : a - b = a - (b + 1) + 1 := by omega

private theorem anc_eq_ancAtDepth {t : LCPTree} {anc : ℕ} {mem : ℕ → ℕ}
    (hd0 : t.depth.getD 0 0 = 0) :
    ∀ (fuel : ℕ) (path : List (ℕ × ℕ)) (targetD : ℕ),
      (hne : path ≠ []) →
      (path.getLast hne).1 = 0 →
      (∀ j (hj : j + 1 < path.length),
        t.parent.getD (path[j]'(by omega)).1 0 = path[j + 1].1) →
      (∀ e ∈ path, mem (anc + t.depth.getD e.1 0) = e.1) →
      t.depth.getD (ancAtDepth t fuel (path.head hne).1 targetD) 0 = targetD →
      mem (anc + targetD) = ancAtDepth t fuel (path.head hne).1 targetD := by
  intro fuel
  induction fuel with
  | zero =>
    intro path targetD hne _ _ hmem hdep
    rw [ancAtDepth_zero] at hdep ⊢
    rw [← hdep]
    exact hmem _ (List.head_mem hne)
  | succ fuel ih =>
    intro path targetD hne hlast hpar hmem hdep
    rw [ancAtDepth_succ] at hdep ⊢
    by_cases hgt : targetD < t.depth.getD (path.head hne).1 0
    · simp only [hgt, ↓reduceIte] at hdep ⊢
      cases path with
      | nil => exact absurd rfl hne
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.head_cons] at hgt
          simp only [List.getLast_singleton] at hlast
          rw [hlast, hd0] at hgt; omega
        | cons b bs =>
          have hpar0 : t.parent.getD a.1 0 = b.1 := hpar 0 (by simp)
          simp only [List.head_cons] at hdep ⊢
          rw [hpar0] at hdep ⊢
          exact ih (b :: bs) targetD (List.cons_ne_nil b bs)
            (by simpa [List.getLast_cons (List.cons_ne_nil b bs)] using hlast)
            (fun j hj => hpar (j + 1) (by simp at hj ⊢; omega))
            (fun e he => hmem e (List.mem_cons_of_mem a he))
            hdep
    · simp only [hgt, ↓reduceIte] at hdep ⊢
      rw [← hdep]
      exact hmem _ (List.head_mem hne)

private theorem all_popped_of_closed {t : LCPTree} {V : ℕ} {popped : Finset ℕ}
    (h0 : 0 ∈ popped)
    (hpar_lt : ∀ u, 0 < u → u < V → t.parent.getD u 0 < V)
    (hpar_dlt : ∀ u, 0 < u → u < V →
      t.depth.getD (t.parent.getD u 0) 0 < t.depth.getD u 0)
    (hclosed : ∀ u ∈ popped, ∀ c, 0 < c → c < V → t.parent.getD c 0 = u → c ∈ popped) :
    ∀ u < V, u ∈ popped := by
  suffices h : ∀ d u, u < V → t.depth.getD u 0 ≤ d → u ∈ popped from
    fun u hu => h (t.depth.getD u 0) u hu le_rfl
  intro d
  induction d with
  | zero =>
    intro u hu hd
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · exact h0
    · have := hpar_dlt u hpos hu; omega
  | succ d ih =>
    intro u hu hd
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · exact h0
    · have hp_lt := hpar_lt u hpos hu
      have hp_d := hpar_dlt u hpos hu
      exact hclosed _ (ih _ hp_lt (by omega)) u hpos hu rfl

private theorem primDFSStep_spec {w : ℕ} (d : PrimDFSArgs) (t : LCPTree) (rk : Array ℕ)
    {V n qCnt : ℕ} {s_base : Memory.State}
    (hV_pos : 1 ≤ V) (hq_le : qCnt ≤ V)
    (hd0 : t.depth.getD 0 0 = 0)
    (hpar_lt : ∀ u, 0 < u → u < V → t.parent.getD u 0 < V)
    (hpar_dlt : ∀ u, 0 < u → u < V →
      t.depth.getD (t.parent.getD u 0) 0 < t.depth.getD u 0)
    (hdep_le : ∀ u < V, t.depth.getD u 0 ≤ n)
    (hdepth_m : ∀ u < V, s_base.mem (d.depthBase + u) = t.depth.getD u 0)
    (hcsr : DFSCSRProps d t rk V n qCnt s_base.mem)
    (hdisj : PrimDFSMemDisjoint d V n qCnt)
    (hfr_d : d.depthBase + V ≤ s_base.frontier) (hfr_p : d.primBase + V ≤ s_base.frontier)
    (hfr_ch : d.cHead + V + 1 ≤ s_base.frontier) (hfr_cl : d.cList + (V - 1) ≤ s_base.frontier)
    (hfr_qh : d.qHead + V + 1 ≤ s_base.frontier) (hfr_ql : d.qList + qCnt ≤ s_base.frontier)
    (hfr_sn : d.stkNode + V ≤ s_base.frontier) (hfr_si : d.stkIdx + V ≤ s_base.frontier)
    (hfr_anc : d.anc + n + 1 ≤ s_base.frontier)
    (hfit_d : Fits w (d.depthBase + V)) (hfit_p : Fits w (d.primBase + V))
    (hfit_ch : Fits w (d.cHead + V + 1)) (hfit_cl : Fits w (d.cList + (V - 1)))
    (hfit_qh : Fits w (d.qHead + V + 1)) (hfit_ql : Fits w (d.qList + qCnt))
    (hfit_sn : Fits w (d.stkNode + V)) (hfit_si : Fits w (d.stkIdx + V))
    (hfit_anc : Fits w (d.anc + n + 1)) (hfit_V : Fits w (V + 1)) :
    ∀ rem st s, DFSInv d t rk V n qCnt s_base (rem + 1) st s →
      PrimDFSStepSafe w (d, st) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (primDFSStep (d, st))) ∧
        memoryCost (primDFSStep (d, st)) s ≤ 12 ∧
        DFSInv d t rk V n qCnt s_base rem
          ((Memory.spec 0).clientResult s (primDFSStep (d, st)))
          ((Memory.spec 0).clientState s (primDFSStep (d, st))) := by
  have hfit1 : Fits w 1 := hfit_V.of_le (by omega)
  have hcHead_le : ∀ b ≤ V, s_base.mem (d.cHead + b) ≤ V - 1 := by
    intro b hb
    rw [← hcsr.cHead_end]
    have aux : ∀ k, b + k ≤ V →
        s_base.mem (d.cHead + b) ≤ s_base.mem (d.cHead + (b + k)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        exact (ih (by omega)).trans
          (by rw [show d.cHead + (b + (k + 1)) = d.cHead + (b + k + 1) by omega]
              exact hcsr.cHead_mono (b + k) (by omega))
    have := aux (V - b) (by omega); rwa [Nat.add_sub_of_le hb] at this
  have hqHead_le : ∀ b ≤ V, s_base.mem (d.qHead + b) ≤ qCnt := by
    intro b hb
    rw [← hcsr.qHead_end]
    have aux : ∀ k, b + k ≤ V →
        s_base.mem (d.qHead + b) ≤ s_base.mem (d.qHead + (b + k)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        exact (ih (by omega)).trans
          (by rw [show d.qHead + (b + (k + 1)) = d.qHead + (b + k + 1) by omega]
              exact hcsr.qHead_mono (b + k) (by omega))
    have := aux (V - b) (by omega); rwa [Nat.add_sub_of_le hb] at this
  intro rem st s ⟨hsfr, hframe, path, pushed, popped, answered, hsp_len, hpush_sub, hpop_sub,
    hans_sub, h0_push, hpush_par, hrem_eq, hnd_path, hpush_iff, hpop_disj, hstk_mem, hlast0,
    hpar_chain, hpath_el, hpath_idx, hpop_closed, hq_le_end, hq_lt, hq_eq, hunpush_q, hans_prim,
    hnonq_prim⟩
  have hro : ∀ a, (d.depthBase ≤ a ∧ a < d.depthBase + V) ∨
      (d.cHead ≤ a ∧ a < d.cHead + V + 1) ∨ (d.cList ≤ a ∧ a < d.cList + (V - 1)) ∨
      (d.qHead ≤ a ∧ a < d.qHead + V + 1) ∨ (d.qList ≤ a ∧ a < d.qList + qCnt) →
      s.mem a = s_base.mem a := fun a ha =>
    hframe a (hdisj.ro_prim a ha) (hdisj.ro_stkN a ha) (hdisj.ro_stkI a ha) (hdisj.ro_anc a ha)
  have hpush_card : pushed.card ≤ V := (Finset.card_le_card hpush_sub).trans (by simp)
  have hpop_card : popped.card ≤ V :=
    (Finset.card_le_card (hpop_sub.trans hpush_sub)).trans (by simp)
  have hans_card : answered.card ≤ qCnt := (Finset.card_le_card hans_sub).trans (by simp)
  have hpath_le_V : path.length ≤ V := by
    have hsub : (path.map Prod.fst).toFinset ⊆ Finset.range V := fun x hx =>
      Finset.mem_range.mpr (by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact (hpath_el e he).1)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd_path, List.length_map, Finset.card_range] at hc
    exact hc
  by_cases hq : st.qIdx < st.qEnd
  · -- Branch 1: answer query `st.qIdx`
    obtain ⟨u, hhead_u, hqu_lo, hqu_hi, hqu_done, hqu_todo, hother_q⟩ := hq_lt hq
    have hpath_ne : path ≠ [] := fun hnil => by simp [hnil] at hhead_u
    have hu_head : (path.head hpath_ne).1 = u := by
      cases path with
      | nil => exact absurd rfl hpath_ne
      | cons a rest => simpa using hhead_u
    have hu_lt : u < V := by
      have := (hpath_el _ (List.head_mem hpath_ne)).1; rwa [hu_head] at this
    have hqIdx_lt : st.qIdx < qCnt := lt_of_lt_of_le hq (hqu_hi ▸ hqHead_le (u + 1) (by omega))
    have hq_not_ans : st.qIdx ∉ answered := hqu_todo st.qIdx le_rfl hq
    set y := s_base.mem (d.qList + st.qIdx)
    obtain ⟨hy0, hy_lt, hdy2, hprim_anc, hprim_d, hdy_le⟩ :=
      hcsr.qList_spec u hu_lt st.qIdx hqu_lo (hqu_hi ▸ hq)
    change 0 < y at hy0; change y < V at hy_lt; change 2 ≤ t.depth.getD y 0 at hdy2
    change primaryParentOf t rk y = ancAtDepth t V u (t.depth.getD y 0 - 1) at hprim_anc
    change t.depth.getD (primaryParentOf t rk y) 0 = t.depth.getD y 0 - 1 at hprim_d
    change t.depth.getD y 0 - 1 ≤ n at hdy_le
    have hy_m : s.mem (d.qList + st.qIdx) = y :=
      hro _ (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    have hdy_m : s.mem (d.depthBase + y) = t.depth.getD y 0 :=
      (hro _ (Or.inl (by omega))).trans (hdepth_m y hy_lt)
    have hans_eq : s.mem (d.anc + (t.depth.getD y 0 - 1)) = primaryParentOf t rk y := by
      rw [hprim_anc, ← hu_head]
      exact anc_eq_ancAtDepth hd0 V path (t.depth.getD y 0 - 1) hpath_ne (hlast0 hpath_ne)
        (fun j hj => (hpar_chain j hj).2) (fun e he => (hpath_el e he).2.1)
        (by rw [hu_head, ← hprim_anc]; exact hprim_d)
    have hprim_lt_V : primaryParentOf t rk y < V := by
      have hmem_anc : ∀ (f : ℕ) (p : List (ℕ × ℕ)) (td : ℕ) (hne : p ≠ []),
          (p.getLast hne).1 = 0 →
          (∀ j (hj : j + 1 < p.length),
            t.parent.getD (p[j]'(by omega)).1 0 = p[j + 1].1) →
          (∀ e ∈ p, e.1 < V) → ancAtDepth t f (p.head hne).1 td < V := by
        intro f; induction f with
        | zero => intro p _ hne _ _ hlt; exact hlt _ (List.head_mem hne)
        | succ f ihf =>
          intro p td hne hl hp hlt
          rw [ancAtDepth_succ]; split_ifs with hg
          · cases p with
            | nil => exact absurd rfl hne
            | cons a rest =>
              cases rest with
              | nil =>
                simp only [List.head_cons] at hg
                simp only [List.getLast_singleton] at hl
                rw [hl, hd0] at hg; omega
              | cons b bs =>
                have hp0 : t.parent.getD a.1 0 = b.1 := hp 0 (by simp)
                simp only [List.head_cons]; rw [hp0]
                exact ihf (b :: bs) td (List.cons_ne_nil b bs)
                  (by simpa [List.getLast_cons (List.cons_ne_nil b bs)] using hl)
                  (fun j hj => hp (j + 1) (by simp at hj ⊢; omega))
                  (fun e he => hlt e (List.mem_cons_of_mem a he))
          · exact hlt _ (List.head_mem hne)
      rw [hprim_anc, ← hu_head]
      exact hmem_anc V path (t.depth.getD y 0 - 1) hpath_ne (hlast0 hpath_ne)
        (fun j hj => (hpar_chain j hj).2) (fun e he => (hpath_el e he).1)
    let s' : Memory.State :=
      ⟨Function.update s.mem (d.primBase + y) (primaryParentOf t rk y), s.frontier⟩
    have hst_s : (Memory.spec 0).clientState s (primDFSStep (d, st)) = s' := by
      unfold primDFSStep; dsimp only
      rw [ite_eq_left hq, clientState_bind_read, hy_m, clientState_bind_read, hdy_m,
        clientState_bind_read, hans_eq, clientState_bind_write, clientState_pure]
    have hres_s : (Memory.spec 0).clientResult s (primDFSStep (d, st)) =
        ⟨st.sp, st.qIdx + 1, st.qEnd⟩ := by
      unfold primDFSStep; dsimp only
      rw [ite_eq_left hq, clientResult_bind_read, hy_m, clientResult_bind_read, hdy_m,
        clientResult_bind_read, hans_eq, clientResult_bind_write, clientResult_pure]
    have hsf_s : PrimDFSStepSafe w (d, st) s := by
      unfold PrimDFSStepSafe; dsimp only
      refine ⟨hfit1, fun _ => ?_, fun h => absurd hq h⟩
      rw [hy_m, hdy_m]
      exact ⟨by omega, hfit_ql.of_le (by omega), hfit_d.of_le (by omega),
        hfit_anc.of_le (by omega), hfit_p.of_le (by omega), hfit_V.of_le (by omega)⟩
    have hv_s : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (primDFSStep (d, st))) := by
      unfold primDFSStep; dsimp only; rw [ite_eq_left hq]
      refine validHistory_read_bind (by omega) ?_; rw [hy_m]
      refine validHistory_read_bind (by omega) ?_; rw [hdy_m]
      refine validHistory_read_bind (by omega) ?_; rw [hans_eq]
      exact validHistory_write_bind (by omega) (hfit_V.of_le (by omega))
        (validHistory_pure w _ _)
    have hmc_s : memoryCost (primDFSStep (d, st)) s ≤ 12 := by
      unfold primDFSStep; dsimp only; rw [ite_eq_left hq]
      refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => ?_
      simp [memoryCost_pure]
    have hprim_ne_stkN : ∀ j < path.length, d.stkNode + j ≠ d.primBase + y := fun j hj => by
      have := hdisj.prim_stkN; omega
    have hprim_ne_stkI : ∀ j < path.length, d.stkIdx + j ≠ d.primBase + y := fun j hj => by
      have := hdisj.prim_stkI; omega
    have hprim_ne_anc : ∀ e ∈ path, d.anc + t.depth.getD e.1 0 ≠ d.primBase + y := fun e he => by
      have := hdisj.prim_anc; have := hdep_le e.1 (hpath_el e he).1; omega
    have hans_lt_q : answered.card < qCnt := by
      have hss : answered ⊂ Finset.range qCnt :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨hans_sub, fun heq => hq_not_ans (heq ▸ Finset.mem_range.mpr hqIdx_lt)⟩
      have := Finset.card_lt_card hss; rwa [Finset.card_range] at this
    have hrem_b1 : rem = (qCnt - (insert st.qIdx answered).card) + (V - pushed.card) +
        (V - popped.card) := by
      rw [Finset.card_insert_of_notMem hq_not_ans]
      have hsub := nat_sub_eq_succ hans_lt_q
      rw [hsub] at hrem_eq
      exact Nat.succ.inj (by linarith)
    refine ⟨hsf_s, hv_s, hmc_s, ?_⟩
    rw [hst_s, hres_s]; dsimp only [DFSInv]
    refine ⟨hsfr, fun a h1 h2 h3 h4 => by
        dsimp only [s']; rw [Function.update_of_ne (by omega)]; exact hframe a h1 h2 h3 h4,
      path, pushed, popped, insert st.qIdx answered, hsp_len, hpush_sub, hpop_sub,
      Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hqIdx_lt, hans_sub⟩, h0_push,
      hpush_par, hrem_b1,
      hnd_path, hpush_iff, hpop_disj,
      fun j hj => by
        dsimp only [s']
        rw [Function.update_of_ne (hprim_ne_stkN j hj),
          Function.update_of_ne (hprim_ne_stkI j hj)]
        exact hstk_mem j hj,
      hlast0, hpar_chain,
      fun e he => by
        obtain ⟨h1, h2, h3, h4⟩ := hpath_el e he
        exact ⟨h1, by dsimp only [s']; rw [Function.update_of_ne (hprim_ne_anc e he)]; exact h2,
          h3, h4⟩,
      hpath_idx,
      fun v hv => ⟨(hpop_closed v hv).1, fun p hp1 hp2 =>
        Finset.mem_insert_of_mem ((hpop_closed v hv).2 p hp1 hp2)⟩,
      by omega,
      fun hlt' => ⟨u, hhead_u, by omega, hqu_hi,
        fun p hp1 hp2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hlt1 | rfl
          · exact Finset.mem_insert_of_mem (hqu_done p hp1 hlt1)
          · exact Finset.mem_insert_self _ _,
        fun p hp1 hp2 => by
          rw [Finset.mem_insert, not_or]; exact ⟨by omega, hqu_todo p (by omega) hp2⟩,
        fun w hw hwu p hp1 hp2 => Finset.mem_insert_of_mem (hother_q w hw hwu p hp1 hp2)⟩,
      fun heq' w hw p hp1 hp2 => by
        by_cases hwu : w = u
        · subst hwu
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : p < st.qIdx + 1) with hlt1 | rfl
          · exact Finset.mem_insert_of_mem (hqu_done p hp1 hlt1)
          · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hother_q w hw hwu p hp1 hp2),
      fun w hw hwnp p hp1 hp2 => by
        rw [Finset.mem_insert, not_or]
        refine ⟨?_, hunpush_q w hw hwnp p hp1 hp2⟩
        intro hpeq; subst hpeq
        have hu_push : u ∈ pushed := (hpush_iff u).mpr (Or.inr (by
          rw [← hu_head]; exact List.mem_map.mpr ⟨_, List.head_mem hpath_ne, rfl⟩))
        have hwu : w ≠ u := fun h => hwnp (h ▸ hu_push)
        rcases lt_or_gt_of_ne hwu with hltw | hgtw
        · have hm : s_base.mem (d.qHead + (w + 1)) ≤ s_base.mem (d.qHead + u) := by
            have aux : ∀ k, (w + 1) + k ≤ u →
                s_base.mem (d.qHead + (w + 1)) ≤ s_base.mem (d.qHead + ((w + 1) + k)) := by
              intro k hk; induction k with
              | zero => simp
              | succ k ih =>
                exact (ih (by omega)).trans
                  (by rw [show d.qHead + (w + 1 + (k + 1)) = d.qHead + (w + 1 + k + 1) by omega]
                      exact hcsr.qHead_mono (w + 1 + k) (by omega))
            have := aux (u - (w + 1)) (by omega); rwa [Nat.add_sub_of_le (by omega)] at this
          omega
        · have hm : s_base.mem (d.qHead + (u + 1)) ≤ s_base.mem (d.qHead + w) := by
            have aux : ∀ k, (u + 1) + k ≤ w →
                s_base.mem (d.qHead + (u + 1)) ≤ s_base.mem (d.qHead + ((u + 1) + k)) := by
              intro k hk; induction k with
              | zero => simp
              | succ k ih =>
                exact (ih (by omega)).trans
                  (by rw [show d.qHead + (u + 1 + (k + 1)) = d.qHead + (u + 1 + k + 1) by omega]
                      exact hcsr.qHead_mono (u + 1 + k) (by omega))
            have := aux (w - (u + 1)) (by omega); rwa [Nat.add_sub_of_le (by omega)] at this
          omega,
      fun p hp => by
        dsimp only [s']
        rcases Finset.mem_insert.mp hp with rfl | hp_old
        · exact Function.update_self _ _ _
        · by_cases hyeq : s_base.mem (d.qList + p) = y
          · rw [hyeq, Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hans_prim p hp_old,
      fun y' hy' hne_y' => by
        dsimp only [s']
        rw [Function.update_of_ne (by
          have := hne_y' st.qIdx hqIdx_lt; intro heq; exact this (by omega))]
        exact hnonq_prim y' hy' hne_y'⟩
  · -- Branch 2: `st.qIdx = st.qEnd`, advance or pop stack
    have hq_eq_end : st.qIdx = st.qEnd := by omega
    have hall_push_q := hq_eq hq_eq_end
    have hpath_ne : path ≠ [] := by
      intro hnil
      have hpop_eq_push : popped = pushed := by
        ext v; rw [hpush_iff v, hnil]; simp
      have h0_pop : 0 ∈ popped := hpop_eq_push ▸ h0_push
      have hall_pop : ∀ v < V, v ∈ popped :=
        all_popped_of_closed h0_pop hpar_lt hpar_dlt fun u hu c hc0 hc hpc => by
          obtain ⟨p, hp1, hp2, hcp⟩ := hcsr.cList_surj c hc0 hc
          rw [hpc] at hp1 hp2
          rw [← hcp]; exact (hpop_closed u hu).1 p hp1 hp2
      have hpop_full : popped = Finset.range V :=
        Finset.Subset.antisymm (hpop_sub.trans hpush_sub)
          (fun v hv => hall_pop v (Finset.mem_range.mp hv))
      have hpush_full : pushed = Finset.range V := hpop_eq_push.symm.trans hpop_full
      have hans_full : answered = Finset.range qCnt := by
        refine Finset.Subset.antisymm hans_sub fun p hp => ?_
        have hp_lt : p < qCnt := Finset.mem_range.mp hp
        have hex_u : ∃ u < V,
            s_base.mem (d.qHead + u) ≤ p ∧ p < s_base.mem (d.qHead + (u + 1)) := by
          have aux : ∀ b, b ≤ V → p < s_base.mem (d.qHead + b) →
              ∃ u < b, s_base.mem (d.qHead + u) ≤ p ∧ p < s_base.mem (d.qHead + (u + 1)) := by
            intro b; induction b with
            | zero =>
              intro _ hlt0
              have := hcsr.qHead_zero
              omega
            | succ b ihb =>
              intro hb hlt
              by_cases hle : s_base.mem (d.qHead + b) ≤ p
              · exact ⟨b, Nat.lt_succ_self b, hle, hlt⟩
              · obtain ⟨u, hu, h1, h2⟩ := ihb (by omega) (by omega)
                exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
          exact aux V le_rfl (hcsr.qHead_end.symm ▸ hp_lt)
        obtain ⟨u, hu, hp1, hp2⟩ := hex_u
        exact (hpop_closed u (hpop_full ▸ Finset.mem_range.mpr hu)).2 p hp1 hp2
      rw [hpush_full, hpop_full, hans_full, Finset.card_range, Finset.card_range] at hrem_eq
      omega
    cases hpeq : path with
    | nil => exact absurd hpeq hpath_ne
    | cons top rest =>
      rcases top with ⟨u, idx⟩
      have hsp_pos : 1 ≤ st.sp := by rw [← hsp_len, hpeq]; simp
      have hsp_eq : st.sp = rest.length + 1 := by rw [← hsp_len, hpeq, List.length_cons]
      have ⟨hu_lt, hu_anc, hidx_lo, hidx_hi⟩ :=
        hpath_el (u, idx) (by rw [hpeq]; exact List.mem_cons_self)
      dsimp only at hu_lt hu_anc hidx_lo hidx_hi
      have htop_rev : path.reverse[st.sp - 1]'(by rw [List.length_reverse, hsp_len]; omega) =
          (u, idx) := by
        simp [hpeq, hsp_eq]
      have hu_m : s.mem (d.stkNode + (st.sp - 1)) = u := by
        have h := (hstk_mem (st.sp - 1) (by omega)).1; rwa [htop_rev] at h
      have hidx_m : s.mem (d.stkIdx + (st.sp - 1)) = idx := by
        have h := (hstk_mem (st.sp - 1) (by omega)).2; rwa [htop_rev] at h
      have hcEnd_m : s.mem (d.cHead + (u + 1)) = s_base.mem (d.cHead + (u + 1)) :=
        hro _ (Or.inr (Or.inl (by omega)))
      set cEnd := s_base.mem (d.cHead + (u + 1))
      have hcEnd_le : cEnd ≤ V - 1 := hcHead_le (u + 1) (by omega)
      have hsp_le_V : st.sp ≤ V := by omega
      have hu_push : u ∈ pushed :=
        (hpush_iff u).mpr (Or.inr (by rw [hpeq]; exact List.mem_cons_self))
      by_cases hlt_c : idx < cEnd
      · -- Subbranch 2a: push child `c := cList[idx]`
        set c := s_base.mem (d.cList + idx)
        have hc_not_push : c ∉ pushed := (hpath_idx 0 (by rw [hpeq]; simp)).1 idx (by simp [hpeq])
          (by simpa [hpeq] using hlt_c)
        obtain ⟨hc0, hc_lt, hc_par⟩ := hcsr.cList_child u hu_lt idx hidx_lo hlt_c
        have hsp_lt_V : st.sp < V := by
          have hsub : (path.map Prod.fst).toFinset ⊆ pushed := fun x hx =>
            (hpush_iff x).mpr (Or.inr (List.mem_toFinset.mp hx))
          have hpush_lt : pushed.card < V := by
            have hss : pushed ⊂ Finset.range V := Finset.ssubset_iff_subset_ne.mpr
              ⟨hpush_sub, fun heq => hc_not_push (heq ▸ Finset.mem_range.mpr hc_lt)⟩
            have := Finset.card_lt_card hss; rwa [Finset.card_range] at this
          have hc := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hnd_path, List.length_map] at hc; omega
        have hc_m : s.mem (d.cList + idx) = c := hro _ (Or.inr (Or.inr (Or.inl (by omega))))
        have hdc_m : s.mem (d.depthBase + c) = t.depth.getD c 0 :=
          (hro _ (Or.inl (by omega))).trans (hdepth_m c hc_lt)
        have hdc_le : t.depth.getD c 0 ≤ n := hdep_le c hc_lt
        have hcStart_m : s.mem (d.cHead + c) = s_base.mem (d.cHead + c) :=
          hro _ (Or.inr (Or.inl (by omega)))
        have hqc0_m : s.mem (d.qHead + c) = s_base.mem (d.qHead + c) :=
          hro _ (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        have hqc1_m : s.mem (d.qHead + (c + 1)) = s_base.mem (d.qHead + (c + 1)) :=
          hro _ (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        set cStart := s_base.mem (d.cHead + c)
        set qc0 := s_base.mem (d.qHead + c)
        set qc1 := s_base.mem (d.qHead + (c + 1))
        have hcStart_le : cStart ≤ V - 1 := hcHead_le c (by omega)
        have hqc0_le_qc1 : qc0 ≤ qc1 := hcsr.qHead_mono c hc_lt
        let m' : ℕ → ℕ :=
          Function.update (Function.update (Function.update (Function.update s.mem
            (d.stkIdx + (st.sp - 1)) (idx + 1)) (d.stkNode + st.sp) c)
            (d.stkIdx + st.sp) cStart) (d.anc + t.depth.getD c 0) c
        have hst_s : (Memory.spec 0).clientState s (primDFSStep (d, st)) = ⟨m', s.frontier⟩ := by
          unfold primDFSStep; dsimp only
          rw [ite_eq_right hq, clientState_bind_read, hu_m, clientState_bind_read, hidx_m,
            clientState_bind_read, hcEnd_m, ite_eq_left hlt_c, clientState_bind_read, hc_m,
            clientState_bind_read, hdc_m, clientState_bind_read, hcStart_m,
            clientState_bind_read, hqc0_m, clientState_bind_read, hqc1_m,
            clientState_bind_write, clientState_bind_write, clientState_bind_write,
            clientState_bind_write, clientState_pure]
        have hres_s : (Memory.spec 0).clientResult s (primDFSStep (d, st)) =
            ⟨st.sp + 1, qc0, qc1⟩ := by
          unfold primDFSStep; dsimp only
          rw [ite_eq_right hq, clientResult_bind_read, hu_m, clientResult_bind_read, hidx_m,
            clientResult_bind_read, hcEnd_m, ite_eq_left hlt_c, clientResult_bind_read, hc_m,
            clientResult_bind_read, hdc_m, clientResult_bind_read, hcStart_m,
            clientResult_bind_read, hqc0_m, clientResult_bind_read, hqc1_m,
            clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_pure]
        have hsf_s : PrimDFSStepSafe w (d, st) s := by
          unfold PrimDFSStepSafe; dsimp only
          refine ⟨hfit1, fun h => absurd h hq, fun _ => ?_⟩
          rw [hu_m, hidx_m, hcEnd_m]
          refine ⟨hsp_pos, hfit_sn.of_le (by omega), hfit_si.of_le (by omega),
            hfit_V.of_le (by omega), hfit_ch.of_le (by omega), fun _ => ?_⟩
          rw [hc_m, hdc_m]
          exact ⟨hfit_cl.of_le (by omega), hfit_d.of_le (by omega), hfit_ch.of_le (by omega),
            hfit_qh.of_le (by omega), hfit_V.of_le (by omega), hfit_qh.of_le (by omega),
            hfit_V.of_le (by omega), hfit_sn.of_le (by omega), hfit_si.of_le (by omega),
            hfit_anc.of_le (by omega), hfit_V.of_le (by omega)⟩
        have hv_s : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (primDFSStep (d, st))) := by
          unfold primDFSStep; dsimp only; rw [ite_eq_right hq]
          refine validHistory_read_bind (by omega) ?_; rw [hu_m]
          refine validHistory_read_bind (by omega) ?_; rw [hidx_m]
          refine validHistory_read_bind (by omega) ?_; rw [hcEnd_m, ite_eq_left hlt_c]
          refine validHistory_read_bind (by omega) ?_; rw [hc_m]
          refine validHistory_read_bind (by omega) ?_; rw [hdc_m]
          refine validHistory_read_bind (by omega) ?_; rw [hcStart_m]
          refine validHistory_read_bind (by omega) ?_; rw [hqc0_m]
          refine validHistory_read_bind (by omega) ?_; rw [hqc1_m]
          have hidx1_le : idx + 1 ≤ V + 1 :=
            Nat.le_trans hlt_c (hcEnd_le.trans (Nat.le_trans (Nat.sub_le V 1) (Nat.le_succ V)))
          have hcStart_le1 : cStart ≤ V + 1 :=
            hcStart_le.trans (Nat.le_trans (Nat.sub_le V 1) (Nat.le_succ V))
          refine validHistory_write_bind (by omega) (hfit_V.of_le hidx1_le) ?_
          refine validHistory_write_bind (by dsimp only; omega) (hfit_V.of_le (by omega)) ?_
          refine validHistory_write_bind (by dsimp only; omega) (hfit_V.of_le hcStart_le1) ?_
          refine validHistory_write_bind (by dsimp only; omega) (hfit_V.of_le (by omega)) ?_
          exact validHistory_pure w _ _
        have hmc_s : memoryCost (primDFSStep (d, st)) s ≤ 12 := by
          unfold primDFSStep; dsimp only; rw [ite_eq_right hq]
          refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
              (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
                memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
                memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
                memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
                memoryCost_write_bind_le fun _ _ => le_rfl)
              (by simp [memoryCost_pure])
        have hm'_ne : ∀ a, a ≠ d.stkIdx + (st.sp - 1) → a ≠ d.stkNode + st.sp →
            a ≠ d.stkIdx + st.sp → a ≠ d.anc + t.depth.getD c 0 → m' a = s.mem a := by
          intro a h1 h2 h3 h4
          dsimp only [m']
          rw [Function.update_of_ne h4, Function.update_of_ne h3,
            Function.update_of_ne h2, Function.update_of_ne h1]
        have hm'_vals : m' (d.anc + t.depth.getD c 0) = c ∧ m' (d.stkIdx + st.sp) = cStart ∧
            m' (d.stkNode + st.sp) = c ∧ m' (d.stkIdx + (st.sp - 1)) = idx + 1 := by
          have h1 := hdisj.stkN_stkI; have h2 := hdisj.stkN_anc; have h3 := hdisj.stkI_anc
          dsimp only [m']
          refine ⟨Function.update_self _ _ _,
            by rw [Function.update_of_ne (by omega), Function.update_self],
            by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self],
            by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_self]⟩
        clear_value m'
        have hm'_prim : ∀ a, d.primBase ≤ a → a < d.primBase + V → m' a = s.mem a := by
          intro a h1 h2
          have := hdisj.prim_stkN; have := hdisj.prim_stkI; have := hdisj.prim_anc
          exact hm'_ne a (by omega) (by omega) (by omega) (by omega)
        have hdep_strict : ∀ e ∈ path, t.depth.getD e.1 0 < t.depth.getD c 0 := by
          have hchain_le : ∀ j (hj : j < path.length),
              t.depth.getD path[j].1 0 ≤ t.depth.getD u 0 := by
            intro j; induction j with
            | zero => intro _; simp [hpeq]
            | succ j ihj =>
              intro hj
              have hpj := hpar_chain j hj
              have hlt_j := hpar_dlt _ hpj.1 (hpath_el _ (List.getElem_mem (by omega))).1
              rw [hpj.2] at hlt_j
              have := ihj (by omega); omega
          intro e he
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
          have := hchain_le j hj
          have hcu := hpar_dlt c hc0 hc_lt
          rw [hc_par] at hcu; omega
        let path' : List (ℕ × ℕ) := (c, cStart) :: (u, idx + 1) :: rest
        have hmap_path' : path'.map Prod.fst = c :: path.map Prod.fst := by simp [path', hpeq]
        have hc_not_map : c ∉ path.map Prod.fst :=
          fun hm => hc_not_push ((hpush_iff c).mpr (Or.inr hm))
        have hc_not_pop : c ∉ popped := fun hm => hc_not_push (hpop_sub hm)
        have hpush_lt_V : pushed.card < V := by
          have hss : pushed ⊂ Finset.range V :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨hpush_sub, fun heq => hc_not_push (heq ▸ Finset.mem_range.mpr hc_lt)⟩
          have := Finset.card_lt_card hss; rwa [Finset.card_range] at this
        have hrem_b2a : rem = (qCnt - answered.card) + (V - (insert c pushed).card) +
            (V - popped.card) := by
          rw [Finset.card_insert_of_notMem hc_not_push]
          have hsub := nat_sub_eq_succ hpush_lt_V
          rw [hsub] at hrem_eq
          exact Nat.succ.inj (by linarith)
        refine ⟨hsf_s, hv_s, hmc_s, ?_⟩
        rw [hst_s, hres_s]; dsimp only [DFSInv]
        refine ⟨hsfr, fun a h1 h2 h3 h4 =>
            (hm'_ne a (by omega) (by omega) (by omega) (by omega)).trans (hframe a h1 h2 h3 h4),
          path', insert c pushed, popped, answered, by simp [path', hsp_eq],
          Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hc_lt, hpush_sub⟩,
          hpop_sub.trans (Finset.subset_insert _ _), hans_sub, Finset.mem_insert_of_mem h0_push,
          fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hw_old
            · exact Or.inr (by rw [hc_par]; exact Finset.mem_insert_of_mem hu_push)
            · exact (hpush_par w hw_old).imp id Finset.mem_insert_of_mem,
          hrem_b2a,
          by rw [hmap_path']; exact List.nodup_cons.mpr ⟨hc_not_map, hnd_path⟩,
          fun v => by
            rw [Finset.mem_insert, hmap_path', List.mem_cons, hpush_iff v]
            constructor
            · rintro (rfl | h | h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | rfl | h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h),
          fun v hv => by
            rw [hmap_path', List.mem_cons, not_or]
            exact ⟨fun hvc => hc_not_pop (hvc ▸ hv), hpop_disj v hv⟩,
          fun j hj => by
            have hj_le : j ≤ rest.length + 1 := by simp [path'] at hj; omega
            have h1 := hdisj.stkN_stkI; have h2 := hdisj.stkN_anc; have h3 := hdisj.stkI_anc
            rcases lt_or_eq_of_le hj_le with hltj | rfl
            · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hltj) with hltj2 | rfl
              · have hrev : path'.reverse[j]'(by simpa using hj) =
                    path.reverse[j]'(by
                      rw [List.length_reverse, hpeq, List.length_cons]; omega) := by
                  simp only [path', hpeq, List.reverse_cons]
                  rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp; omega)]
                rw [hrev]
                have hprev := hstk_mem j (by rw [hpeq, List.length_cons]; omega)
                exact ⟨(hm'_ne _ (by omega) (by omega) (by omega) (by omega)).trans hprev.1,
                  (hm'_ne _ (by omega) (by omega) (by omega) (by omega)).trans hprev.2⟩
              · have hrev : path'.reverse[rest.length]'(by simpa using hj) = (u, idx + 1) := by
                  simp only [path', List.reverse_cons]
                  rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
                  simp
                rw [hrev]
                have hst_eq : st.sp - 1 = rest.length := by omega
                rw [← hst_eq]
                exact ⟨(hm'_ne _ (by omega) (by omega) (by omega) (by omega)).trans hu_m,
                  hm'_vals.2.2.2⟩
            · have hrev : path'.reverse[rest.length + 1]'(by simpa using hj) = (c, cStart) := by
                simp only [path', List.reverse_cons]
                rw [List.getElem_append_right (by simp)]
                simp
              rw [hrev, ← hsp_eq]
              exact ⟨hm'_vals.2.2.1, hm'_vals.2.1⟩,
          fun _ => by
            cases rest with
            | nil =>
              have := hlast0 hpath_ne; simp [hpeq] at this; simp [path', this]
            | cons b bs =>
              have := hlast0 hpath_ne; simp [hpeq] at this; simp [path', this],
          fun j hj => by
            cases j with
            | zero => exact ⟨hc0, hc_par⟩
            | succ j' =>
              have hj' : j' + 1 < path.length := by simp [path', hpeq] at hj ⊢; omega
              have hpc := hpar_chain j' hj'
              cases j' with
              | zero => simpa [path', hpeq] using hpc
              | succ j'' => simpa [path', hpeq] using hpc,
          fun e he => by
            have hsn_a := hdisj.stkN_anc; have hsi_a := hdisj.stkI_anc
            rcases List.mem_cons.mp he with rfl | he1
            · exact ⟨hc_lt, hm'_vals.1, le_rfl, hcsr.cHead_mono c hc_lt⟩
            · rcases List.mem_cons.mp he1 with rfl | he2
              · dsimp only
                have hd_lt : t.depth.getD u 0 < t.depth.getD c 0 :=
                  hdep_strict (u, idx) (by rw [hpeq]; exact List.mem_cons_self)
                have hdu_le := hdep_le u hu_lt
                exact ⟨hu_lt,
                  (hm'_ne _ (by omega) (by omega) (by omega) (by omega)).trans hu_anc,
                  by omega, by omega⟩
              · have he_in : e ∈ path := by rw [hpeq]; exact List.mem_cons_of_mem _ he2
                obtain ⟨h1, h2, h3, h4⟩ := hpath_el e he_in
                have hd_lt := hdep_strict e he_in
                have := hdep_le e.1 h1
                exact ⟨h1,
                  (hm'_ne _ (by omega) (by omega) (by omega) (by omega)).trans h2, h3, h4⟩,
          fun j hj => by
            cases j with
            | zero =>
              dsimp only [path', List.getElem_cons_zero]
              refine ⟨fun p hp1 hp2 => ?_, fun _ p hp1 hp2 => by omega, fun _ h => by omega⟩
              have hc_p := hcsr.cList_child c hc_lt p hp1 hp2
              rw [Finset.mem_insert, not_or]
              refine ⟨fun hce => ?_, fun hmp => ?_⟩
              · have hcp := hc_p.2.2; rw [hce] at hcp
                have := hpar_dlt c hc0 hc_lt; rw [hcp] at this; omega
              · rcases hpush_par _ hmp with h0 | hpar_in
                · omega
                · rw [hc_p.2.2] at hpar_in; exact hc_not_push hpar_in
            | succ j' =>
              cases j' with
              | zero =>
                dsimp only [path', List.getElem_cons_succ, List.getElem_cons_zero]
                have h0 := hpath_idx 0 (by rw [hpeq]; simp)
                simp only [hpeq, List.getElem_cons_zero] at h0
                refine ⟨fun p hp1 hp2 => ?_, fun h => by omega, fun j'' hj'' => ?_⟩
                · rw [Finset.mem_insert, not_or]
                  exact ⟨fun heq => by
                    have hp_lt : p < V - 1 := lt_of_lt_of_le hp2 hcEnd_le
                    have := hcsr.cList_inj p idx hp_lt (by omega) heq; omega,
                    h0.1 p (by omega) hp2⟩
                · have hj0 : j'' = 0 := by omega
                  subst hj0
                  exact ⟨by omega, by simp [c],
                    fun p hp1 hp2 => h0.2.1 trivial p hp1 (by omega)⟩
              | succ j'' =>
                have hj_old : j'' + 1 < path.length := by simp [path', hpeq] at hj ⊢; omega
                have hprev := hpath_idx (j'' + 1) hj_old
                have hget : path'[j'' + 2]'hj = path[j'' + 1]'hj_old := by simp [path', hpeq]
                rw [hget]
                refine ⟨fun p hp1 hp2 => ?_, fun h => by omega, fun j3 hj3 => ?_⟩
                · rw [Finset.mem_insert, not_or]
                  refine ⟨fun heq => ?_, hprev.1 p hp1 hp2⟩
                  have hpu := (hcsr.cList_child _ (hpath_el _ (List.getElem_mem hj_old)).1 p
                    (le_trans (hpath_el _ (List.getElem_mem hj_old)).2.2.1 hp1) hp2).2.2
                  rw [heq, hc_par] at hpu
                  have hne_u : path[j'' + 1].1 ≠ u := by
                    have hnd := hnd_path
                    rw [hpeq, List.map_cons, List.nodup_cons] at hnd
                    intro heq'; apply hnd.1
                    exact List.mem_map.mpr
                      ⟨_, List.getElem_mem (by simp [hpeq] at hj_old; omega),
                        by simpa [hpeq] using heq'⟩
                  exact hne_u hpu.symm
                · have hj3_eq : j3 = j'' + 1 := by omega
                  subst hj3_eq
                  obtain ⟨a1, a2, a3⟩ := hprev.2.2 j'' rfl
                  refine ⟨a1, ?_, a3⟩
                  cases j'' with
                  | zero => simpa [path', hpeq] using a2
                  | succ k => simpa [path', hpeq] using a2,
          hpop_closed, hqc0_le_qc1,
          fun hltq => ⟨c, rfl, le_rfl, rfl, fun _ hp1 hp2 => by omega,
            fun p hp1 hp2 => hunpush_q c hc_lt hc_not_push p hp1 hp2,
            fun w hw hwc p hp1 hp2 =>
              hall_push_q w ((Finset.mem_insert.mp hw).resolve_left hwc) p hp1 hp2⟩,
          fun heqq w hw p hp1 hp2 => by
            rcases Finset.mem_insert.mp hw with rfl | hw_old
            · omega
            · exact hall_push_q w hw_old p hp1 hp2,
          fun w hw hwnp p hp1 hp2 =>
            hunpush_q w hw (fun hm => hwnp (Finset.mem_insert_of_mem hm)) p hp1 hp2,
          fun p hp => by
            have hp_lt : p < qCnt := Finset.mem_range.mp (hans_sub hp)
            have hq_lt_V := hcsr.qList_lt p hp_lt
            exact (hm'_prim _ (by omega) (by omega)).trans (hans_prim p hp),
          fun y' hy' hne_y' =>
            (hm'_prim _ (by omega) (by omega)).trans (hnonq_prim y' hy' hne_y')⟩
      · -- Subbranch 2b: pop top `(u, idx)` (`idx = cEnd`)
        have hidx_eq : idx = cEnd := by omega
        have hu_not_pop : u ∉ popped :=
          fun hmp => hpop_disj u hmp (by rw [hpeq]; exact List.mem_cons_self)
        have hst_s : (Memory.spec 0).clientState s (primDFSStep (d, st)) = s := by
          unfold primDFSStep; dsimp only
          rw [ite_eq_right hq, clientState_bind_read, hu_m, clientState_bind_read, hidx_m,
            clientState_bind_read, hcEnd_m, ite_eq_right hlt_c, clientState_pure]
        have hres_s : (Memory.spec 0).clientResult s (primDFSStep (d, st)) =
            ⟨st.sp - 1, st.qIdx, st.qEnd⟩ := by
          unfold primDFSStep; dsimp only
          rw [ite_eq_right hq, clientResult_bind_read, hu_m, clientResult_bind_read, hidx_m,
            clientResult_bind_read, hcEnd_m, ite_eq_right hlt_c, clientResult_pure]
        have hsf_s : PrimDFSStepSafe w (d, st) s := by
          unfold PrimDFSStepSafe; dsimp only
          refine ⟨hfit1, fun h => absurd h hq, fun _ => ?_⟩
          rw [hu_m, hidx_m, hcEnd_m]
          exact ⟨hsp_pos, hfit_sn.of_le (by omega), hfit_si.of_le (by omega),
            hfit_V.of_le (by omega), hfit_ch.of_le (by omega), fun h => absurd h hlt_c⟩
        have hv_s : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (primDFSStep (d, st))) := by
          unfold primDFSStep; dsimp only; rw [ite_eq_right hq]
          refine validHistory_read_bind (by omega) ?_; rw [hu_m]
          refine validHistory_read_bind (by omega) ?_; rw [hidx_m]
          refine validHistory_read_bind (by omega) ?_; rw [hcEnd_m, ite_eq_right hlt_c]
          exact validHistory_pure w _ _
        have hmc_s : memoryCost (primDFSStep (d, st)) s ≤ 12 := by
          unfold primDFSStep; dsimp only; rw [ite_eq_right hq]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hidx_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcEnd_m,
            ite_eq_right hlt_c, memoryCost_pure]
          omega
        have hpop_lt_V : popped.card < V := by
          have hss : popped ⊂ Finset.range V :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨hpop_sub.trans hpush_sub, fun heq => hu_not_pop (heq ▸ Finset.mem_range.mpr hu_lt)⟩
          have := Finset.card_lt_card hss; rwa [Finset.card_range] at this
        have hrem_b2 : rem = (qCnt - answered.card) + (V - pushed.card) +
            (V - (insert u popped).card) := by
          rw [Finset.card_insert_of_notMem hu_not_pop]
          have hsub := nat_sub_eq_succ hpop_lt_V
          rw [hsub] at hrem_eq
          exact Nat.succ.inj (by linarith)
        have hnd_cons := hnd_path
        rw [hpeq, List.map_cons, List.nodup_cons] at hnd_cons
        refine ⟨hsf_s, hv_s, hmc_s, ?_⟩
        rw [hst_s, hres_s]; dsimp only [DFSInv]
        refine ⟨hsfr, hframe, rest, pushed, insert u popped, answered, by rw [hsp_eq]; simp,
          hpush_sub, Finset.insert_subset_iff.mpr ⟨hu_push, hpop_sub⟩, hans_sub, h0_push,
          hpush_par, hrem_b2,
          hnd_cons.2,
          fun v => by
            rw [Finset.mem_insert, hpush_iff v, hpeq, List.map_cons, List.mem_cons]
            constructor
            · rintro (h | h | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl h)
              · exact Or.inr h
            · rintro ((rfl | h) | h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl h
              · exact Or.inr (Or.inr h),
          fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv_old
            · exact hnd_cons.1
            · exact fun hm =>
                hpop_disj v hv_old (by rw [hpeq]; exact List.mem_cons_of_mem _ hm),
          fun j hj => by
            have hrev : rest.reverse[j]'(by simpa using hj) =
                path.reverse[j]'(by rw [List.length_reverse, hpeq, List.length_cons]; omega) := by
              simp only [hpeq, List.reverse_cons]
              rw [List.getElem_append_left (by simp only [List.length_reverse]; exact hj)]
            rw [hrev]; exact hstk_mem j (by rw [hpeq, List.length_cons]; omega),
          fun hne_r => by
            simpa [hpeq, List.getLast_cons hne_r] using hlast0 hpath_ne,
          fun j hj => by
            simpa [hpeq] using hpar_chain (j + 1) (by rw [hpeq, List.length_cons]; omega),
          fun e he => hpath_el e (by rw [hpeq]; exact List.mem_cons_of_mem _ he),
          fun j hj => by
            have hprev := hpath_idx (j + 1) (by rw [hpeq, List.length_cons]; omega)
            simp only [hpeq, List.getElem_cons_succ] at hprev
            refine ⟨hprev.1, fun hj0 => ?_, fun j' hj' => ?_⟩
            · subst hj0
              obtain ⟨_, hlast_u, hbef⟩ := hprev.2.2 0 rfl
              intro p hp1 hp2
              rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : p < rest[0].2 - 1 + 1)
                  with hlt' | rfl
              · exact Finset.mem_insert_of_mem (hbef p hp1 hlt')
              · simp only [List.getElem_cons_zero] at hlast_u
                rw [hlast_u]; exact Finset.mem_insert_self _ _
            · obtain ⟨a1, a2, a3⟩ := hprev.2.2 (j' + 1) (by omega)
              exact ⟨a1, by simpa [hpeq] using a2, fun p hp1 hp2 =>
                Finset.mem_insert_of_mem (a3 p hp1 hp2)⟩,
          fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv_old
            · have h0 := hpath_idx 0 (by rw [hpeq]; simp)
              simp only [hpeq, List.getElem_cons_zero] at h0
              exact ⟨fun p hp1 hp2 =>
                  Finset.mem_insert_of_mem (h0.2.1 trivial p hp1 (hidx_eq ▸ hp2)),
                hall_push_q v hu_push⟩
            · exact ⟨fun p hp1 hp2 =>
                  Finset.mem_insert_of_mem ((hpop_closed v hv_old).1 p hp1 hp2),
                (hpop_closed v hv_old).2⟩,
          hq_le_end, fun h => absurd h hq, fun _ => hall_push_q, hunpush_q, hans_prim, hnonq_prim⟩

public section

/-- End-to-end correctness and `≤ 12 * steps` cost theorem for `primDFSLoopProg`: executing
`qCnt + (V - 1) + V` transitions from an initialized root state answers every query in
`qList[0..qCnt)` with `primaryParentOf t rk (qList[p])` and preserves all memory outside
`[primBase, primBase+V) ∪ [stkNode, stkNode+V) ∪ [stkIdx, stkIdx+V) ∪ [anc, anc+n+1)`. -/
theorem primDFSLoopProg_spec {w : ℕ} (d : PrimDFSArgs) (t : LCPTree) (rk : Array ℕ)
    {V n qCnt q0 q1 : ℕ} {s_base s_init : Memory.State}
    (hV_pos : 1 ≤ V) (hq_le : qCnt ≤ V)
    (hd0 : t.depth.getD 0 0 = 0)
    (hpar_lt : ∀ u, 0 < u → u < V → t.parent.getD u 0 < V)
    (hpar_dlt : ∀ u, 0 < u → u < V →
      t.depth.getD (t.parent.getD u 0) 0 < t.depth.getD u 0)
    (hdep_le : ∀ u < V, t.depth.getD u 0 ≤ n)
    (hdepth_m : ∀ u < V, s_base.mem (d.depthBase + u) = t.depth.getD u 0)
    (hcsr : DFSCSRProps d t rk V n qCnt s_base.mem)
    (hdisj : PrimDFSMemDisjoint d V n qCnt)
    (hfr_d : d.depthBase + V ≤ s_base.frontier) (hfr_p : d.primBase + V ≤ s_base.frontier)
    (hfr_ch : d.cHead + V + 1 ≤ s_base.frontier) (hfr_cl : d.cList + (V - 1) ≤ s_base.frontier)
    (hfr_qh : d.qHead + V + 1 ≤ s_base.frontier) (hfr_ql : d.qList + qCnt ≤ s_base.frontier)
    (hfr_sn : d.stkNode + V ≤ s_base.frontier) (hfr_si : d.stkIdx + V ≤ s_base.frontier)
    (hfr_anc : d.anc + n + 1 ≤ s_base.frontier)
    (hfit_d : Fits w (d.depthBase + V)) (hfit_p : Fits w (d.primBase + V))
    (hfit_ch : Fits w (d.cHead + V + 1)) (hfit_cl : Fits w (d.cList + (V - 1)))
    (hfit_qh : Fits w (d.qHead + V + 1)) (hfit_ql : Fits w (d.qList + qCnt))
    (hfit_sn : Fits w (d.stkNode + V)) (hfit_si : Fits w (d.stkIdx + V))
    (hfit_anc : Fits w (d.anc + n + 1)) (hfit_V : Fits w (V + 1))
    (hinit : DFSInv d t rk V n qCnt s_base (qCnt + (V - 1) + V) ⟨1, q0, q1⟩ s_init) :
    let run : PrimDFSRun := ⟨qCnt + (V - 1) + V, q0, q1⟩
    let s' := (Memory.spec 0).clientState s_init (primDFSLoopProg (d, run))
    PrimDFSLoopSafe w (d, run) s_init ∧
      (Memory.spec w).ValidHistory s_init
        ((Memory.spec w).clientHistory s_init (primDFSLoopProg (d, run))) ∧
      memoryCost (primDFSLoopProg (d, run)) s_init ≤ 12 * (qCnt + (V - 1) + V) ∧
      s'.frontier = s_base.frontier ∧
      (∀ a, ¬(d.primBase ≤ a ∧ a < d.primBase + V) →
        ¬(d.stkNode ≤ a ∧ a < d.stkNode + V) →
        ¬(d.stkIdx ≤ a ∧ a < d.stkIdx + V) →
        ¬(d.anc ≤ a ∧ a < d.anc + n + 1) → s'.mem a = s_base.mem a) ∧
      (∀ p < qCnt, s'.mem (d.primBase + s_base.mem (d.qList + p)) =
        primaryParentOf t rk (s_base.mem (d.qList + p))) ∧
      (∀ y < V, (∀ p < qCnt, s_base.mem (d.qList + p) ≠ y) →
        s'.mem (d.primBase + y) = s_base.mem (d.primBase + y)) := by
  have hstep := primDFSStep_spec d t rk hV_pos hq_le hd0 hpar_lt hpar_dlt hdep_le hdepth_m hcsr
    hdisj hfr_d hfr_p hfr_ch hfr_cl hfr_qh hfr_ql hfr_sn hfr_si hfr_anc hfit_d hfit_p hfit_ch
    hfit_cl hfit_qh hfit_ql hfit_sn hfit_si hfit_anc hfit_V
  have hloop : ∀ m st s, DFSInv d t rk V n qCnt s_base m st s →
      iterationSafe primDFSStep PrimDFSStepSafe w d m st s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate primDFSStep d m st)) ∧
      memoryCost (iterate primDFSStep d m st) s ≤ 12 * m ∧
      DFSInv d t rk V n qCnt s_base 0
        ((Memory.spec 0).clientResult s (iterate primDFSStep d m st))
        ((Memory.spec 0).clientState s (iterate primDFSStep d m st)) := by
    intro m
    induction m with
    | zero =>
      intro st s hinv
      exact ⟨trivial, validHistory_pure w _ _, by simp [iterate],
        by rw [iterate, clientResult_pure, clientState_pure]; exact hinv⟩
    | succ m ih =>
      intro st s hinv
      obtain ⟨hsf, hv, hmc, hinv'⟩ := hstep m st s hinv
      obtain ⟨hsf', hv', hmc', hinv0⟩ := ih _ _ hinv'
      have hunf : iterate primDFSStep d (m + 1) st =
          primDFSStep (d, st) >>= iterate primDFSStep d m := rfl
      refine ⟨⟨hsf, hsf'⟩,
        by rw [hunf]; exact validHistory_bind_step hv hv',
        by rw [hunf, memoryCost_bind']; omega,
        by rw [hunf, clientResult_bind, clientState_bind]; exact hinv0⟩
  obtain ⟨hsf, hv, hmc, hinv0⟩ := hloop (qCnt + (V - 1) + V) ⟨1, q0, q1⟩ s_init hinit
  obtain ⟨hfr0, hmod0, path, pushed, popped, answered, _, hpush_sub, hpop_sub, hans_sub, _, _,
    hrem0, _, _, _, _, _, _, _, _, _, _, _, _, _, hans_prim, hnonq_prim⟩ := hinv0
  have hsub0 : qCnt - answered.card = 0 :=
    (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hrem0.symm).1).1
  have hans_eq : answered = Finset.range qCnt :=
    Finset.eq_of_subset_of_card_le hans_sub
      (by rw [Finset.card_range]; exact Nat.le_of_sub_eq_zero hsub0)
  refine ⟨⟨hfit_V.of_le (by omega), hsf⟩, hv, hmc, hfr0, hmod0,
    fun p hp => hans_prim p (hans_eq ▸ Finset.mem_range.mpr hp), hnonq_prim⟩

end

end Papers.arxiv_2307_01967
