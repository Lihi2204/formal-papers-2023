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

public import Papers.arxiv_2307_01967.WordRAM.CSRProg
public import Papers.arxiv_2307_01967.WordRAM.PrimDFSProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Primary Parent Computation (`primaryParentsProg`)

Certified `Memory.Prog` implementation (`Realizes .exact`, zero local work) computing
`primaryParentOf t (invSA sa) y` for every non-root node `0 < y < t.numNodes` of the LCP-interval
tree in `O(V)` (`≤ 80 * V + 20`) memory operations via two `csrFromKeysProg` passes (children CSR
and leaf-query CSR) followed by `primDFSLoopProg`.

## Main definitions

* `Papers.arxiv_2307_01967.PrimParArgs`, `Papers.arxiv_2307_01967.PrimParDisjoint`:
  descriptor and buffer-disjointness predicate.
* `Papers.arxiv_2307_01967.primaryParentsProg`, `Papers.arxiv_2307_01967.PrimParSafe`:
  `Memory.Prog` computing `primBase[y] = primaryParentOf t rk y` for all `0 < y < V`.

## Main results

* `Papers.arxiv_2307_01967.primaryParentsProg_realizes`: `Realizes .exact` with zero local work.
* `Papers.arxiv_2307_01967.primaryParentsProg_spec`: exact 1-to-1 agreement with
  `primaryParentOf t rk` in at most `80 * d.V + 20` memory operations.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.CountingSort
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-- Nine-word descriptor for linear-time primary parent computation on the LCP-interval tree.
Requires scratch workspace `[scratchBase, scratchBase + 12 * V + n + 3)`. -/
structure PrimParArgs where
  /-- LCP-tree `depth[0..V)` base address. -/
  depthBase : ℕ
  /-- LCP-tree `parent[0..V)` base address. -/
  parentBase : ℕ
  /-- LCP-tree `rep[0..V)` base address. -/
  repBase : ℕ
  /-- LCP-tree `leafOfRank[0..n)` base address. -/
  leafBase : ℕ
  /-- Inverse suffix array `invSA[0..n)` base address. -/
  invBase : ℕ
  /-- Output primary-parent array `prim[0..V)` base address. -/
  primBase : ℕ
  /-- Contiguous scratch arena base address (size `12 * V + n + 3`). -/
  scratchBase : ℕ
  /-- Number of LCP-tree nodes `V = t.numNodes`. -/
  V : ℕ
  /-- String length `n`. -/
  n : ℕ

/-- Faithful nine-word encoding of `PrimParArgs`. -/
word_enc_structure encPrimParArgs : PrimParArgs where
  depthBase : wordWords, parentBase : wordWords, repBase : wordWords, leafBase : wordWords,
  invBase : wordWords, primBase : wordWords, scratchBase : wordWords, V : wordWords, n : wordWords

/-- Registered `WordEncoding` for `PrimParArgs`. -/
instance : WordEncoding PrimParArgs := ⟨9, encPrimParArgs⟩

/-- Disjointness of `primBase[0..V)` and `scratchBase[0..12*V+n+3)` from all read-only input
buffers and from each other. -/
structure PrimParDisjoint (d : PrimParArgs) : Prop where
  /-- `depth` disjoint from `prim`. -/
  dp : d.depthBase + d.V ≤ d.primBase ∨ d.primBase + d.V ≤ d.depthBase
  /-- `depth` disjoint from `scratch`. -/
  ds : d.depthBase + d.V ≤ d.scratchBase ∨ d.scratchBase + (12 * d.V + d.n + 3) ≤ d.depthBase
  /-- `parent` disjoint from `prim`. -/
  pp : d.parentBase + d.V ≤ d.primBase ∨ d.primBase + d.V ≤ d.parentBase
  /-- `parent` disjoint from `scratch`. -/
  ps : d.parentBase + d.V ≤ d.scratchBase ∨ d.scratchBase + (12 * d.V + d.n + 3) ≤ d.parentBase
  /-- `rep` disjoint from `prim`. -/
  rp : d.repBase + d.V ≤ d.primBase ∨ d.primBase + d.V ≤ d.repBase
  /-- `rep` disjoint from `scratch`. -/
  rs : d.repBase + d.V ≤ d.scratchBase ∨ d.scratchBase + (12 * d.V + d.n + 3) ≤ d.repBase
  /-- `leaf` disjoint from `prim`. -/
  lp : d.leafBase + d.n ≤ d.primBase ∨ d.primBase + d.V ≤ d.leafBase
  /-- `leaf` disjoint from `scratch`. -/
  ls : d.leafBase + d.n ≤ d.scratchBase ∨ d.scratchBase + (12 * d.V + d.n + 3) ≤ d.leafBase
  /-- `inv` disjoint from `prim`. -/
  ip : d.invBase + d.n ≤ d.primBase ∨ d.primBase + d.V ≤ d.invBase
  /-- `inv` disjoint from `scratch`. -/
  is : d.invBase + d.n ≤ d.scratchBase ∨ d.scratchBase + (12 * d.V + d.n + 3) ≤ d.invBase
  /-- `prim` disjoint from `scratch`. -/
  pscr : d.primBase + d.V ≤ d.scratchBase ∨ d.scratchBase + (12 * d.V + d.n + 3) ≤ d.primBase

end

/-! ### Stage 1: Fill child pairs `(parent[u], u)` for `u = 1..V-1` -/

private structure FillChildArgs where
  parentBase : ℕ
  cKey : ℕ
  cVal : ℕ
  m : ℕ

private word_enc_structure encFillChildArgs : FillChildArgs where
  parentBase : wordWords, cKey : wordWords, cVal : wordWords, m : wordWords

private instance : WordEncoding FillChildArgs := ⟨4, encFillChildArgs⟩

private def fillChildStep (x : FillChildArgs × ℕ) : Memory.Prog ℕ := do
  let u := x.2 + 1
  let p ← Memory.read (x.1.parentBase + u)
  Memory.write (x.1.cKey + x.2) p
  Memory.write (x.1.cVal + x.2) u
  pure u

private abbrev FillChildStepSafe (w : ℕ) (x : FillChildArgs × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.2 + 1) ∧ Fits w (x.1.parentBase + (x.2 + 1)) ∧
    Fits w (x.1.cKey + x.2) ∧ Fits w (x.1.cVal + x.2)

private theorem fillChildStep_realizes :
    Realizes .exact fillChildStep (appendWords encFillChildArgs wordWords) wordWords
      FillChildStepSafe (fun _ _ => 0) := by
  unfold fillChildStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _⟩
    assumption

private def fillChildProg (d : FillChildArgs) : Memory.Prog ℕ :=
  iterate fillChildStep d d.m 0

private def FillChildSafe (w : ℕ) (d : FillChildArgs) (s : Memory.State) : Prop :=
  iterationSafe fillChildStep FillChildStepSafe w d d.m 0 s

private theorem fillChildProg_realizes :
    Realizes .exact fillChildProg encFillChildArgs wordWords FillChildSafe (fun _ _ => 0) := by
  unfold fillChildProg
  realize [fillChildStep_realizes]
  exact h

/-! ### Stage 2: Collect leaf queries for `depth[y] ≥ 2` and initialize `prim[y] := 0` -/

private structure CollectQArgs where
  depthBase : ℕ
  repBase : ℕ
  invBase : ℕ
  leafBase : ℕ
  primBase : ℕ
  qKey : ℕ
  qVal : ℕ
  V : ℕ

private word_enc_structure encCollectQArgs : CollectQArgs where
  depthBase : wordWords, repBase : wordWords, invBase : wordWords, leafBase : wordWords,
  primBase : wordWords, qKey : wordWords, qVal : wordWords, V : wordWords

private instance : WordEncoding CollectQArgs := ⟨8, encCollectQArgs⟩

private structure CollectQState where
  y : ℕ
  qCnt : ℕ

private word_enc_structure encCollectQState : CollectQState where
  y : wordWords, qCnt : wordWords

private instance : WordEncoding CollectQState := ⟨2, encCollectQState⟩

private def collectQStep (x : CollectQArgs × CollectQState) : Memory.Prog CollectQState := do
  let d := x.1
  let st := x.2
  Memory.write (d.primBase + st.y) 0
  if st.y = 0 then
    pure ⟨1, st.qCnt⟩
  else
    let dy ← Memory.read (d.depthBase + st.y)
    if dy ≤ 1 then
      pure ⟨st.y + 1, st.qCnt⟩
    else
      let ry ← Memory.read (d.repBase + st.y)
      let rk ← Memory.read (d.invBase + (ry + 1))
      let lf ← Memory.read (d.leafBase + rk)
      Memory.write (d.qKey + st.qCnt) lf
      Memory.write (d.qVal + st.qCnt) st.y
      pure ⟨st.y + 1, st.qCnt + 1⟩

private abbrev CollectQStepSafe (w : ℕ) (x : CollectQArgs × CollectQState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let m1 := Function.update s.mem (d.primBase + st.y) 0
  let dy := m1 (d.depthBase + st.y)
  let ry := m1 (d.repBase + st.y)
  let rk := m1 (d.invBase + (ry + 1))
  Fits w 1 ∧ Fits w (d.primBase + st.y) ∧
    (st.y ≠ 0 →
      Fits w (d.depthBase + st.y) ∧ Fits w (st.y + 1) ∧
        (¬ dy ≤ 1 →
          Fits w (d.repBase + st.y) ∧ Fits w (ry + 1) ∧ Fits w (d.invBase + (ry + 1)) ∧
          Fits w (d.leafBase + rk) ∧ Fits w (d.qKey + st.qCnt) ∧
          Fits w (d.qVal + st.qCnt) ∧ Fits w (st.qCnt + 1)))

private theorem collectQStep_realizes :
    Realizes .exact collectQStep (appendWords encCollectQArgs encCollectQState) encCollectQState
      CollectQStepSafe (fun _ _ => 0) := by
  unfold collectQStep
  realize
  all_goals
    rcases h with ⟨h1, hp, hne⟩
    first
    | exact h1
    | exact hp
    | exact (hne (by omega)).1
    | exact (hne (by omega)).2.1
    | exact ((hne (by omega)).2.2 (by omega)).1
    | exact ((hne (by omega)).2.2 (by omega)).2.2.1
    | exact ((hne (by omega)).2.2 (by omega)).2.2.2.1
    | exact ((hne (by omega)).2.2 (by omega)).2.2.2.2.1
    | exact ((hne (by omega)).2.2 (by omega)).2.2.2.2.2.1
    | exact ((hne (by omega)).2.2 (by omega)).2.2.2.2.2.2

private def collectQProg (d : CollectQArgs) : Memory.Prog CollectQState :=
  iterate collectQStep d d.V ⟨0, 0⟩

private def CollectQSafe (w : ℕ) (d : CollectQArgs) (s : Memory.State) : Prop :=
  iterationSafe collectQStep CollectQStepSafe w d d.V ⟨0, 0⟩ s

private theorem collectQProg_realizes :
    Realizes .exact collectQProg encCollectQArgs encCollectQState CollectQSafe (fun _ _ => 0) := by
  unfold collectQProg
  realize [collectQStep_realizes]
  exact h

public section

/-- Linear-time `Memory.Prog` computing `primaryParentOf t rk y` for all `0 < y < d.V`
into `d.primBase[0..d.V)` in at most `80 * d.V + 20` memory operations. -/
def primaryParentsProg (d : PrimParArgs) : Memory.Prog ℕ := do
  if d.V ≤ 1 then
    Memory.write d.primBase 0
    pure 0
  else
    let cKey := d.scratchBase
    let cVal := cKey + d.V
    let cHead := cVal + d.V
    let cCur := cHead + d.V + 1
    let cList := cCur + d.V
    let qKey := cList + d.V
    let qVal := qKey + d.V
    let qHead := qVal + d.V
    let qCur := qHead + d.V + 1
    let qList := qCur + d.V
    let stkNode := qList + d.V
    let stkIdx := stkNode + d.V
    let anc := stkIdx + d.V
    let _ ← fillChildProg ⟨d.parentBase, cKey, cVal, d.V - 1⟩
    let _ ← csrFromKeysProg ⟨cKey, cVal, cHead, cCur, cList, d.V - 1, d.V⟩
    let qRes ← collectQProg ⟨d.depthBase, d.repBase, d.invBase, d.leafBase, d.primBase,
      qKey, qVal, d.V⟩
    let _ ← csrFromKeysProg ⟨qKey, qVal, qHead, qCur, qList, qRes.qCnt, d.V⟩
    Memory.write anc 0
    Memory.write stkNode 0
    let c0 ← Memory.read cHead
    Memory.write stkIdx c0
    let q0 ← Memory.read qHead
    let q1 ← Memory.read (qHead + 1)
    let totalSteps := qRes.qCnt + (d.V - 1) + d.V
    let _ ← primDFSLoopProg
      (⟨d.depthBase, d.primBase, cHead, cList, qHead, qList, stkNode, stkIdx, anc⟩,
        ⟨totalSteps, q0, q1⟩)
    pure qRes.qCnt

/-- Safety precondition for `primaryParentsProg`. -/
def PrimParSafe (w : ℕ) (d : PrimParArgs) (s : Memory.State) : Prop :=
  Fits w 1 ∧
    (¬ d.V ≤ 1 →
      let cKey := d.scratchBase
      let cVal := cKey + d.V
      let cHead := cVal + d.V
      let cCur := cHead + d.V + 1
      let cList := cCur + d.V
      let qKey := cList + d.V
      let qVal := qKey + d.V
      let qHead := qVal + d.V
      let qCur := qHead + d.V + 1
      let qList := qCur + d.V
      let stkNode := qList + d.V
      let stkIdx := stkNode + d.V
      let anc := stkIdx + d.V
      let s₁ := (Memory.spec 0).clientState s (fillChildProg ⟨d.parentBase, cKey, cVal, d.V - 1⟩)
      let s₂ := (Memory.spec 0).clientState s₁
        (csrFromKeysProg ⟨cKey, cVal, cHead, cCur, cList, d.V - 1, d.V⟩)
      let s₃ := (Memory.spec 0).clientState s₂
        (collectQProg ⟨d.depthBase, d.repBase, d.invBase, d.leafBase, d.primBase, qKey, qVal, d.V⟩)
      let qRes := (Memory.spec 0).clientResult s₂
        (collectQProg ⟨d.depthBase, d.repBase, d.invBase, d.leafBase, d.primBase, qKey, qVal, d.V⟩)
      let s₄ := (Memory.spec 0).clientState s₃
        (csrFromKeysProg ⟨qKey, qVal, qHead, qCur, qList, qRes.qCnt, d.V⟩)
      let c0 := Function.update (Function.update s₄.mem anc 0) stkNode 0 cHead
      let s₅ : Memory.State :=
        ⟨Function.update (Function.update (Function.update s₄.mem anc 0) stkNode 0) stkIdx c0,
          s₄.frontier⟩
      let q0 := s₅.mem qHead
      let q1 := s₅.mem (qHead + 1)
      let totalSteps := qRes.qCnt + (d.V - 1) + d.V
      1 ≤ d.V ∧ Fits w anc ∧ Fits w (qHead + 1) ∧ Fits w totalSteps ∧
        FillChildSafe w ⟨d.parentBase, cKey, cVal, d.V - 1⟩ s ∧
        CSRSafe w ⟨cKey, cVal, cHead, cCur, cList, d.V - 1, d.V⟩ s₁ ∧
        CollectQSafe w ⟨d.depthBase, d.repBase, d.invBase, d.leafBase, d.primBase, qKey, qVal, d.V⟩
          s₂ ∧
        CSRSafe w ⟨qKey, qVal, qHead, qCur, qList, qRes.qCnt, d.V⟩ s₃ ∧
        PrimDFSLoopSafe w
          (⟨d.depthBase, d.primBase, cHead, cList, qHead, qList, stkNode, stkIdx, anc⟩,
            ⟨totalSteps, q0, q1⟩) s₅)

/-- `realize` certificate for `primaryParentsProg` (`Realizes .exact`, zero local work). -/
theorem primaryParentsProg_realizes :
    Realizes .exact primaryParentsProg encPrimParArgs wordWords PrimParSafe (fun _ _ => 0) := by
  unfold primaryParentsProg
  realize [fillChildProg_realizes, csrFromKeysProg_realizes, collectQProg_realizes,
    primDFSLoopProg_realizes]
  all_goals
    rcases h with ⟨h1, hgt⟩
    first
    | exact h1
    | exact (hgt (by omega)).1
    | exact (hgt (by omega)).2.1
    | exact (hgt (by omega)).2.1.of_le (by omega)
    | exact (hgt (by omega)).2.2.2.1
    | exact (hgt (by omega)).2.2.2.2.1
    | exact (hgt (by omega)).2.2.2.2.2.1
    | exact (hgt (by omega)).2.2.2.2.2.2.1
    | exact (hgt (by omega)).2.2.2.2.2.2.2.1
    | exact (hgt (by omega)).2.2.2.2.2.2.2.2

end

/-! ### Stage specifications and `primaryParentsProg_spec` -/

private theorem fillChildProg_spec {w : ℕ} (d : FillChildArgs) {t : LCPTree} {V : ℕ}
    {s₀ : Memory.State} (hm_eq : d.m = V - 1) (hV_pos : 1 ≤ V)
    (hp_ck : d.parentBase + V ≤ d.cKey ∨ d.cKey + d.m ≤ d.parentBase)
    (hp_cv : d.parentBase + V ≤ d.cVal ∨ d.cVal + d.m ≤ d.parentBase)
    (hck_cv : d.cKey + d.m ≤ d.cVal ∨ d.cVal + d.m ≤ d.cKey)
    (hpar_lt : ∀ u, 0 < u → u < V → t.parent.getD u 0 < V)
    (hp_mem : ∀ u < V, s₀.mem (d.parentBase + u) = t.parent.getD u 0)
    (hfr_p : d.parentBase + V ≤ s₀.frontier)
    (hfr_ck : d.cKey + d.m ≤ s₀.frontier) (hfr_cv : d.cVal + d.m ≤ s₀.frontier)
    (hfit_p : Fits w (d.parentBase + V)) (hfit_ck : Fits w (d.cKey + d.m))
    (hfit_cv : Fits w (d.cVal + d.m)) (hfit_V : Fits w V) :
    let s' := (Memory.spec 0).clientState s₀ (fillChildProg d)
    FillChildSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillChildProg d)) ∧
      memoryCost (fillChildProg d) s₀ ≤ 3 * d.m ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.cKey ≤ a ∧ a < d.cKey + d.m) → ¬(d.cVal ≤ a ∧ a < d.cVal + d.m) →
        s'.mem a = s₀.mem a) ∧
      (∀ i < d.m, s'.mem (d.cKey + i) = t.parent.getD (i + 1) 0 ∧ s'.mem (d.cVal + i) = i + 1) := by
  obtain ⟨hsf, hv, hmc, hfr, hmod, _, _, hres⟩ :=
    iterate_spec fillChildStep FillChildStepSafe w d 3 d.m
      (fun r idx s => idx = r ∧ s.frontier = s₀.frontier ∧
        (∀ i < r, s.mem (d.cKey + i) = t.parent.getD (i + 1) 0 ∧ s.mem (d.cVal + i) = i + 1) ∧
        (∀ u < V, s.mem (d.parentBase + u) = t.parent.getD u 0))
      (fun a => (d.cKey ≤ a ∧ a < d.cKey + d.m) ∨ (d.cVal ≤ a ∧ a < d.cVal + d.m))
      (fun r hr idx s ⟨hidx, hsfr, hfill, hp_s⟩ => by
        subst idx
        have hpr : s.mem (d.parentBase + (r + 1)) = t.parent.getD (r + 1) 0 :=
          hp_s (r + 1) (by omega)
        have hpr_lt : t.parent.getD (r + 1) 0 < V := hpar_lt (r + 1) (by omega) (by omega)
        have hst : (Memory.spec 0).clientState s (fillChildStep (d, r)) =
            ⟨Function.update (Function.update s.mem (d.cKey + r) (t.parent.getD (r + 1) 0))
              (d.cVal + r) (r + 1), s.frontier⟩ := by
          unfold fillChildStep; dsimp only
          rw [clientState_bind_read, hpr, clientState_bind_write, clientState_bind_write,
            clientState_pure]
        have hres_s : (Memory.spec 0).clientResult s (fillChildStep (d, r)) = r + 1 := by
          unfold fillChildStep; dsimp only
          rw [clientResult_bind_read, hpr, clientResult_bind_write, clientResult_bind_write,
            clientResult_pure]
        refine ⟨by unfold FillChildStepSafe; dsimp only
                   exact ⟨hfit_V.of_le (by omega), hfit_p.of_le (by omega),
                     hfit_ck.of_le (by omega), hfit_cv.of_le (by omega)⟩,
          by unfold fillChildStep; dsimp only
             exact validHistory_read_bind (by omega)
               (validHistory_write_bind (by omega) (hfit_V.of_le (by rw [hpr]; omega))
                 (validHistory_write_bind (by dsimp only; omega) (hfit_V.of_le (by omega))
                   (validHistory_pure w _ _))),
          memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun a ha => by
            rw [hst]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
          ⟨hres_s, by rw [hst]; exact hsfr,
            fun i hi => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hfill i hlt
              · exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                  Function.update_self _ _ _⟩,
            fun u hu => by
              rw [hst]; dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hp_s u hu⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hp_mem⟩
  exact ⟨hsf, hv, hmc, hfr, fun a h1 h2 => hmod a (fun h => h.elim h1 h2), hres.1⟩

private theorem collectQProg_spec {w : ℕ} (d : CollectQArgs) {t : LCPTree} {rk : Array ℕ} {n : ℕ}
    {s₀ : Memory.State}
    (hdisj_ro : ∀ a, (d.depthBase ≤ a ∧ a < d.depthBase + d.V) ∨
        (d.repBase ≤ a ∧ a < d.repBase + d.V) ∨ (d.invBase ≤ a ∧ a < d.invBase + n) ∨
        (d.leafBase ≤ a ∧ a < d.leafBase + n) →
      ¬(d.primBase ≤ a ∧ a < d.primBase + d.V) ∧ ¬(d.qKey ≤ a ∧ a < d.qKey + d.V) ∧
        ¬(d.qVal ≤ a ∧ a < d.qVal + d.V))
    (hpr_qk : d.primBase + d.V ≤ d.qKey ∨ d.qKey + d.V ≤ d.primBase)
    (hpr_qv : d.primBase + d.V ≤ d.qVal ∨ d.qVal + d.V ≤ d.primBase)
    (hqk_qv : d.qKey + d.V ≤ d.qVal ∨ d.qVal + d.V ≤ d.qKey)
    (hrep_lt : ∀ y, 0 < y → y < d.V → 2 ≤ t.depth.getD y 0 → t.rep.getD y 0 + 1 < n)
    (hrk_lt : ∀ p < n, rk.getD p 0 < n)
    (hleaf_lt : ∀ r < n, t.leafOfRank.getD r 0 < d.V)
    (hd_mem : ∀ u < d.V, s₀.mem (d.depthBase + u) = t.depth.getD u 0)
    (hrep_mem : ∀ u < d.V, s₀.mem (d.repBase + u) = t.rep.getD u 0)
    (hinv_mem : ∀ p < n, s₀.mem (d.invBase + p) = rk.getD p 0)
    (hleaf_mem : ∀ r < n, s₀.mem (d.leafBase + r) = t.leafOfRank.getD r 0)
    (hfr_d : d.depthBase + d.V ≤ s₀.frontier) (hfr_rep : d.repBase + d.V ≤ s₀.frontier)
    (hfr_inv : d.invBase + n ≤ s₀.frontier) (hfr_lf : d.leafBase + n ≤ s₀.frontier)
    (hfr_pr : d.primBase + d.V ≤ s₀.frontier) (hfr_qk : d.qKey + d.V ≤ s₀.frontier)
    (hfr_qv : d.qVal + d.V ≤ s₀.frontier)
    (hfit_d : Fits w (d.depthBase + d.V)) (hfit_rep : Fits w (d.repBase + d.V))
    (hfit_inv : Fits w (d.invBase + n)) (hfit_lf : Fits w (d.leafBase + n))
    (hfit_pr : Fits w (d.primBase + d.V)) (hfit_qk : Fits w (d.qKey + d.V))
    (hfit_qv : Fits w (d.qVal + d.V)) (hfit_Vn : Fits w (d.V + n + 1)) :
    let s' := (Memory.spec 0).clientState s₀ (collectQProg d)
    let res := (Memory.spec 0).clientResult s₀ (collectQProg d)
    CollectQSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (collectQProg d)) ∧
      memoryCost (collectQProg d) s₀ ≤ 7 * d.V ∧
      s'.frontier = s₀.frontier ∧
      res.y = d.V ∧ res.qCnt ≤ d.V ∧
      (∀ a, ¬(d.primBase ≤ a ∧ a < d.primBase + d.V) → ¬(d.qKey ≤ a ∧ a < d.qKey + d.V) →
        ¬(d.qVal ≤ a ∧ a < d.qVal + d.V) → s'.mem a = s₀.mem a) ∧
      (∀ y < d.V, s'.mem (d.primBase + y) = 0) ∧
      (∀ i < res.qCnt,
        let y := s'.mem (d.qVal + i)
        0 < y ∧ y < d.V ∧ 2 ≤ t.depth.getD y 0 ∧
        s'.mem (d.qKey + i) = t.leafOfRank.getD (rk.getD (t.rep.getD y 0 + 1) 0) 0) ∧
      (∀ i j, i < j → j < res.qCnt → s'.mem (d.qVal + i) < s'.mem (d.qVal + j)) ∧
      (∀ y, 0 < y → y < d.V → 2 ≤ t.depth.getD y 0 →
        ∃ i < res.qCnt, s'.mem (d.qVal + i) = y) := by
  have hfit1 : Fits w 1 := hfit_Vn.of_le (by omega)
  let Inv : ℕ → CollectQState → Memory.State → Prop := fun r st s =>
    st.y = r ∧ st.qCnt ≤ r ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.primBase ≤ a ∧ a < d.primBase + d.V) → ¬(d.qKey ≤ a ∧ a < d.qKey + d.V) →
      ¬(d.qVal ≤ a ∧ a < d.qVal + d.V) → s.mem a = s₀.mem a) ∧
    (∀ y < r, s.mem (d.primBase + y) = 0) ∧
    (∀ i < st.qCnt,
      let y := s.mem (d.qVal + i)
      0 < y ∧ y < r ∧ 2 ≤ t.depth.getD y 0 ∧
      s.mem (d.qKey + i) = t.leafOfRank.getD (rk.getD (t.rep.getD y 0 + 1) 0) 0) ∧
    (∀ i j, i < j → j < st.qCnt → s.mem (d.qVal + i) < s.mem (d.qVal + j)) ∧
    (∀ y, 0 < y → y < r → 2 ≤ t.depth.getD y 0 → ∃ i < st.qCnt, s.mem (d.qVal + i) = y)
  obtain ⟨hsf, hv, hmc, hfr, hmod, hinv⟩ :=
    iterate_spec collectQStep CollectQStepSafe w d 7 d.V Inv
      (fun a => (d.primBase ≤ a ∧ a < d.primBase + d.V) ∨
        (d.qKey ≤ a ∧ a < d.qKey + d.V) ∨ (d.qVal ≤ a ∧ a < d.qVal + d.V))
      (fun r hr st s ⟨hy, hqc, hsfr, hfr_s, hpr0, hq_ok, hq_inc, hq_surj⟩ => by
        have hro : ∀ a, (d.depthBase ≤ a ∧ a < d.depthBase + d.V) ∨
            (d.repBase ≤ a ∧ a < d.repBase + d.V) ∨ (d.invBase ≤ a ∧ a < d.invBase + n) ∨
            (d.leafBase ≤ a ∧ a < d.leafBase + n) → s.mem a = s₀.mem a := fun a ha =>
          have h := hdisj_ro a ha; hfr_s a h.1 h.2.1 h.2.2
        have hpr_ne : ∀ a, (d.depthBase ≤ a ∧ a < d.depthBase + d.V) ∨
            (d.repBase ≤ a ∧ a < d.repBase + d.V) ∨ (d.invBase ≤ a ∧ a < d.invBase + n) ∨
            (d.leafBase ≤ a ∧ a < d.leafBase + n) → a ≠ d.primBase + r := fun a ha heq =>
          (hdisj_ro a ha).1 (by omega)
        by_cases hr0 : r = 0
        · subst hr0
          have hst_y0 : st.y = 0 := hy
          let m1 := Function.update s.mem (d.primBase + 0) 0
          have hst_s : (Memory.spec 0).clientState s (collectQStep (d, st)) = ⟨m1, s.frontier⟩ := by
            unfold collectQStep; dsimp only; rw [hst_y0, clientState_bind_write, ite_eq_left rfl,
              clientState_pure]
          have hres_s : (Memory.spec 0).clientResult s (collectQStep (d, st)) = ⟨1, st.qCnt⟩ := by
            unfold collectQStep; dsimp only; rw [hst_y0, clientResult_bind_write, ite_eq_left rfl,
              clientResult_pure]
          refine ⟨by unfold CollectQStepSafe; dsimp only; rw [hst_y0]
                     exact ⟨hfit1, hfit_pr.of_le (by omega), fun h => absurd rfl h⟩,
            by unfold collectQStep; dsimp only; rw [hst_y0]
               exact validHistory_write_bind (by omega) (fits_zero w)
                 (by rw [ite_eq_left rfl]; exact validHistory_pure w _ _),
            by unfold collectQStep; dsimp only; rw [hst_y0]
               refine memoryCost_write_bind_le fun _ _ => ?_
               rw [ite_eq_left rfl, memoryCost_pure]; omega,
            by rw [hst_s],
            fun a ha => by rw [hst_s]; dsimp only [m1]; rw [Function.update_of_ne (by omega)],
            by rw [hst_s, hres_s]; dsimp only [Inv]
               refine ⟨rfl, by omega, hsfr, fun a h1 h2 h3 => by
                   dsimp only [m1]; rw [Function.update_of_ne (by omega)]; exact hfr_s a h1 h2 h3,
                 fun y hy1 => by
                   have : y = 0 := by omega
                   subst this; exact Function.update_self _ _ _,
                 fun i hi => by omega, fun i j _ hj => by omega, fun y hy1 hy2 => by omega⟩⟩
        · have hdy_m : s.mem (d.depthBase + r) = t.depth.getD r 0 :=
            (hro _ (Or.inl (by omega))).trans (hd_mem r hr)
          have hdy_m1 : Function.update s.mem (d.primBase + r) 0 (d.depthBase + r) =
              t.depth.getD r 0 := by
            rw [Function.update_of_ne (hpr_ne _ (Or.inl (by omega)))]; exact hdy_m
          by_cases hdy1 : t.depth.getD r 0 ≤ 1
          · let m1 := Function.update s.mem (d.primBase + r) 0
            have hst_s : (Memory.spec 0).clientState s (collectQStep (d, st)) =
                ⟨m1, s.frontier⟩ := by
              unfold collectQStep; dsimp only [m1]; rw [hy]
              rw [clientState_bind_write, ite_eq_right hr0, clientState_bind_read]
              dsimp only; simp only [hdy_m1, ite_eq_left hdy1]; rw [clientState_pure]
            have hres_s : (Memory.spec 0).clientResult s (collectQStep (d, st)) =
                ⟨r + 1, st.qCnt⟩ := by
              unfold collectQStep; dsimp only; rw [hy]
              rw [clientResult_bind_write, ite_eq_right hr0, clientResult_bind_read]
              dsimp only; simp only [hdy_m1, ite_eq_left hdy1]; rw [clientResult_pure]
            refine ⟨by unfold CollectQStepSafe; dsimp only; rw [hy, hdy_m1]
                       exact ⟨hfit1, hfit_pr.of_le (by omega), fun _ =>
                         ⟨hfit_d.of_le (by omega), hfit_Vn.of_le (by omega),
                           fun h => absurd hdy1 h⟩⟩,
              by unfold collectQStep; dsimp only; rw [hy]
                 refine validHistory_write_bind (by omega) (fits_zero w) ?_
                 rw [ite_eq_right hr0]
                 refine validHistory_read_bind (by dsimp only; omega) ?_
                 simp only [hdy_m1, ite_eq_left hdy1]; exact validHistory_pure w _ _,
              by unfold collectQStep; dsimp only; rw [hy]
                 refine memoryCost_write_bind_le fun _ _ => ?_
                 rw [ite_eq_right hr0]
                 refine memoryCost_read_bind_le fun _ _ =>
                   memoryCost_ite_le (by simp [memoryCost_pure])
                     (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
                       memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
                         memoryCost_write_bind_le fun _ _ => le_rfl),
              by rw [hst_s],
              fun a ha => by rw [hst_s]; dsimp only [m1]; rw [Function.update_of_ne (by omega)],
              by rw [hst_s, hres_s]; dsimp only [Inv]
                 refine ⟨rfl, by omega, hsfr, fun a h1 h2 h3 => by
                     dsimp only [m1]; rw [Function.update_of_ne (by omega)]
                     exact hfr_s a h1 h2 h3,
                   fun y hy1 => by
                     dsimp only [m1]
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hy1 with hlt | rfl
                     · rw [Function.update_of_ne (by omega)]; exact hpr0 y hlt
                     · exact Function.update_self _ _ _,
                   fun i hi => by
                     dsimp only [m1]
                     rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                     obtain ⟨h1, h2, h3, h4⟩ := hq_ok i hi
                     exact ⟨h1, by omega, h3, h4⟩,
                   fun i j hij hj => by
                     dsimp only [m1]
                     rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                     exact hq_inc i j hij hj,
                   fun y hy0 hy1 hdy2 => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hy1 with hlt | rfl
                     · obtain ⟨i, hi, hyi⟩ := hq_surj y hy0 hlt hdy2
                       exact ⟨i, hi,
                         by dsimp only [m1]; rw [Function.update_of_ne (by omega)]; exact hyi⟩
                     · omega⟩⟩
          · have hdy2 : 2 ≤ t.depth.getD r 0 := by omega
            have hry_lt : t.rep.getD r 0 + 1 < n := hrep_lt r (by omega) hr hdy2
            have hrk_val_lt : rk.getD (t.rep.getD r 0 + 1) 0 < n := hrk_lt _ hry_lt
            have hlf_val_lt : t.leafOfRank.getD (rk.getD (t.rep.getD r 0 + 1) 0) 0 < d.V :=
              hleaf_lt _ hrk_val_lt
            have hry_m : s.mem (d.repBase + r) = t.rep.getD r 0 :=
              (hro _ (Or.inr (Or.inl (by omega)))).trans (hrep_mem r hr)
            have hry_m1 : Function.update s.mem (d.primBase + r) 0 (d.repBase + r) =
                t.rep.getD r 0 := by
              rw [Function.update_of_ne (hpr_ne _ (Or.inr (Or.inl (by omega))))]; exact hry_m
            have hrk_m : s.mem (d.invBase + (t.rep.getD r 0 + 1)) =
                rk.getD (t.rep.getD r 0 + 1) 0 :=
              (hro _ (Or.inr (Or.inr (Or.inl (by omega))))).trans (hinv_mem _ hry_lt)
            have hrk_m1 : Function.update s.mem (d.primBase + r) 0
                (d.invBase + (t.rep.getD r 0 + 1)) = rk.getD (t.rep.getD r 0 + 1) 0 := by
              rw [Function.update_of_ne (hpr_ne _ (Or.inr (Or.inr (Or.inl (by omega)))))]
              exact hrk_m
            have hlf_m1 : Function.update s.mem (d.primBase + r) 0
                (d.leafBase + rk.getD (t.rep.getD r 0 + 1) 0) =
                t.leafOfRank.getD (rk.getD (t.rep.getD r 0 + 1) 0) 0 := by
              rw [Function.update_of_ne (hpr_ne _ (Or.inr (Or.inr (Or.inr (by omega)))))]
              exact (hro _ (Or.inr (Or.inr (Or.inr (by omega))))).trans (hleaf_mem _ hrk_val_lt)
            set lf := t.leafOfRank.getD (rk.getD (t.rep.getD r 0 + 1) 0) 0
            let m3 := Function.update (Function.update (Function.update s.mem (d.primBase + r) 0)
              (d.qKey + st.qCnt) lf) (d.qVal + st.qCnt) r
            have hst_s : (Memory.spec 0).clientState s (collectQStep (d, st)) =
                ⟨m3, s.frontier⟩ := by
              unfold collectQStep; dsimp only [m3]; rw [hy]
              rw [clientState_bind_write, ite_eq_right hr0, clientState_bind_read]
              dsimp only; simp only [hdy_m1, ite_eq_right hdy1]
              rw [clientState_bind_read]; dsimp only; rw [hry_m1]
              rw [clientState_bind_read]; dsimp only; rw [hrk_m1]
              rw [clientState_bind_read]; dsimp only; rw [hlf_m1]
              rw [clientState_bind_write, clientState_bind_write, clientState_pure]
            have hres_s : (Memory.spec 0).clientResult s (collectQStep (d, st)) =
                ⟨r + 1, st.qCnt + 1⟩ := by
              unfold collectQStep; dsimp only; rw [hy]
              rw [clientResult_bind_write, ite_eq_right hr0, clientResult_bind_read]
              dsimp only; simp only [hdy_m1, ite_eq_right hdy1]
              rw [clientResult_bind_read]; dsimp only; rw [hry_m1]
              rw [clientResult_bind_read]; dsimp only; rw [hrk_m1]
              rw [clientResult_bind_read]; dsimp only; rw [hlf_m1]
              rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
            have hm3_ne : ∀ a, a ≠ d.primBase + r → a ≠ d.qKey + st.qCnt →
                a ≠ d.qVal + st.qCnt → m3 a = s.mem a := fun a h1 h2 h3 => by
              dsimp only [m3]
              rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
            have hm3_vals : m3 (d.primBase + r) = 0 ∧ m3 (d.qKey + st.qCnt) = lf ∧
                m3 (d.qVal + st.qCnt) = r := by
              dsimp only [m3]
              exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_self],
                by rw [Function.update_of_ne (by omega), Function.update_self],
                Function.update_self _ _ _⟩
            clear_value m3
            refine ⟨by unfold CollectQStepSafe; dsimp only; rw [hy, hdy_m1, hry_m1, hrk_m1]
                       exact ⟨hfit1, hfit_pr.of_le (by omega), fun _ =>
                         ⟨hfit_d.of_le (by omega), hfit_Vn.of_le (by omega), fun _ =>
                           ⟨hfit_rep.of_le (by omega), hfit_Vn.of_le (by omega),
                             hfit_inv.of_le (by omega), hfit_lf.of_le (by omega),
                             hfit_qk.of_le (by omega), hfit_qv.of_le (by omega),
                             hfit_Vn.of_le (by omega)⟩⟩⟩,
              by unfold collectQStep; dsimp only; rw [hy]
                 refine validHistory_write_bind (by omega) (fits_zero w) ?_
                 rw [ite_eq_right hr0]
                 refine validHistory_read_bind (by dsimp only; omega) ?_
                 dsimp only; simp only [hdy_m1, ite_eq_right hdy1]
                 refine validHistory_read_bind (by dsimp only; omega) ?_
                 dsimp only; rw [hry_m1]
                 refine validHistory_read_bind (by dsimp only; omega) ?_
                 dsimp only; rw [hrk_m1]
                 refine validHistory_read_bind (by dsimp only; omega) ?_
                 dsimp only; rw [hlf_m1]
                 refine validHistory_write_bind (by dsimp only; omega) (hfit_Vn.of_le (by omega)) ?_
                 refine validHistory_write_bind (by dsimp only; omega) (hfit_Vn.of_le (by omega)) ?_
                 exact validHistory_pure w _ _,
              by unfold collectQStep; dsimp only; rw [hy]
                 refine memoryCost_write_bind_le fun _ _ => ?_
                 rw [ite_eq_right hr0]
                 refine memoryCost_read_bind_le fun _ _ =>
                   memoryCost_ite_le (by simp [memoryCost_pure])
                     (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
                       memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
                         memoryCost_write_bind_le fun _ _ => le_rfl),
              by rw [hst_s],
              fun a ha => by rw [hst_s]; exact hm3_ne a (by omega) (by omega) (by omega),
              by rw [hst_s, hres_s]; dsimp only [Inv]
                 refine ⟨rfl, by omega, hsfr, fun a h1 h2 h3 =>
                     (hm3_ne a (by omega) (by omega) (by omega)).trans (hfr_s a h1 h2 h3),
                   fun y hy1 => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hy1 with hlt | rfl
                     · exact (hm3_ne _ (by omega) (by omega) (by omega)).trans (hpr0 y hlt)
                     · exact hm3_vals.1,
                   fun i hi => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                     · rw [hm3_ne _ (by omega) (by omega) (by omega),
                         hm3_ne _ (by omega) (by omega) (by omega)]
                       obtain ⟨h1, h2, h3, h4⟩ := hq_ok i hlt
                       exact ⟨h1, by omega, h3, h4⟩
                     · rw [hm3_vals.2.2, hm3_vals.2.1]
                       exact ⟨by omega, Nat.lt_succ_self _, hdy2, rfl⟩,
                   fun i j hij hj => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                     · rw [hm3_ne _ (by omega) (by omega) (by omega),
                         hm3_ne _ (by omega) (by omega) (by omega)]
                       exact hq_inc i j hij hlt
                     · rw [hm3_vals.2.2, hm3_ne _ (by omega) (by omega) (by omega)]
                       exact (hq_ok i hij).2.1,
                   fun y hy0 hy1 hdy2' => by
                     rcases Nat.lt_succ_iff_lt_or_eq.mp hy1 with hlt | rfl
                     · obtain ⟨i, hi, hyi⟩ := hq_surj y hy0 hlt hdy2'
                       exact ⟨i, by omega,
                         (hm3_ne _ (by omega) (by omega) (by omega)).trans hyi⟩
                     · exact ⟨st.qCnt, Nat.lt_succ_self _, hm3_vals.2.2⟩⟩⟩)
      ⟨0, 0⟩ s₀ ⟨rfl, le_rfl, rfl, fun _ _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hy, hqc, _, hfr_all, hpr0, hq_ok, hq_inc, hq_surj⟩ := hinv
  exact ⟨hsf, hv, hmc, hfr, hy, hqc, hfr_all, hpr0, hq_ok, hq_inc, hq_surj⟩

private theorem nat_count_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ {n : ℕ}, (∀ i < n, p i ↔ q i) → Nat.count p n = Nat.count q n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, nat_count_congr fun i hi => h i (Nat.lt_succ_of_lt hi)]
    by_cases hp : p n
    · have hq := (h n (Nat.lt_succ_self n)).mp hp; simp [hp, hq]
    · have hq : ¬q n := fun hq => hp ((h n (Nat.lt_succ_self n)).mpr hq); simp [hp, hq]

private theorem nat_count_le_of_imp {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ j, p j → q j) : ∀ n, Nat.count p n ≤ Nat.count q n
  | 0 => le_rfl
  | n + 1 => by
    rw [Nat.count_succ, Nat.count_succ]
    have ih := nat_count_le_of_imp h n
    by_cases hp : p n
    · have hq := h n hp; simp only [hp, hq, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]; split_ifs <;> omega

private theorem nat_count_eq_of_forall {p : ℕ → Prop} [DecidablePred p] :
    ∀ {n : ℕ}, (∀ i < n, p i) → Nat.count p n = n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.count_succ, nat_count_eq_of_forall fun i hi => h i (Nat.lt_succ_of_lt hi),
      ite_eq_left (h n (Nat.lt_succ_self n))]

public section

/-- **Complete Linear-Time Specification of `primaryParentsProg`**:
Computes `primaryParentOf t rk y` for all `0 < y < d.V` into `d.primBase[0..d.V)` in at most
`80 * d.V + 20` memory operations, preserving `s₀.frontier` and all memory outside
`[d.primBase, d.primBase + d.V) ∪ [d.scratchBase, d.scratchBase + 12 * d.V + d.n + 3)`. -/
theorem primaryParentsProg_spec {w : ℕ} (d : PrimParArgs) {t : LCPTree} {rk : Array ℕ}
    {s₀ : Memory.State}
    (hd : PrimParDisjoint d)
    (hV_eq : t.numNodes = d.V) (hV_pos : 1 ≤ d.V) (hn_pos : 0 < d.n)
    (hd0 : t.depth.getD 0 0 = 0)
    (hdep_le : ∀ u < d.V, t.depth.getD u 0 ≤ d.n)
    (hpar_lt : ∀ u, 0 < u → u < d.V → t.parent.getD u 0 < d.V)
    (hpar_dlt : ∀ u, 0 < u → u < d.V →
      t.depth.getD (t.parent.getD u 0) 0 < t.depth.getD u 0)
    (hrep_lt : ∀ y, 0 < y → y < d.V → 2 ≤ t.depth.getD y 0 → t.rep.getD y 0 + 1 < d.n)
    (hrk_lt : ∀ p < d.n, rk.getD p 0 < d.n)
    (hleaf_lt : ∀ r < d.n, t.leafOfRank.getD r 0 < d.V)
    (hprim_dep : ∀ y, 0 < y → y < d.V → 2 ≤ t.depth.getD y 0 →
      t.depth.getD (primaryParentOf t rk y) 0 = t.depth.getD y 0 - 1)
    (hd_mem : ∀ u < d.V, s₀.mem (d.depthBase + u) = t.depth.getD u 0)
    (hp_mem : ∀ u < d.V, s₀.mem (d.parentBase + u) = t.parent.getD u 0)
    (hrep_mem : ∀ u < d.V, s₀.mem (d.repBase + u) = t.rep.getD u 0)
    (hleaf_mem : ∀ r < d.n, s₀.mem (d.leafBase + r) = t.leafOfRank.getD r 0)
    (hinv_mem : ∀ p < d.n, s₀.mem (d.invBase + p) = rk.getD p 0)
    (hfr_d : d.depthBase + d.V ≤ s₀.frontier) (hfr_p : d.parentBase + d.V ≤ s₀.frontier)
    (hfr_rep : d.repBase + d.V ≤ s₀.frontier) (hfr_lf : d.leafBase + d.n ≤ s₀.frontier)
    (hfr_inv : d.invBase + d.n ≤ s₀.frontier) (hfr_pr : d.primBase + d.V ≤ s₀.frontier)
    (hfr_scr : d.scratchBase + (12 * d.V + d.n + 3) ≤ s₀.frontier)
    (hfit_d : Fits w (d.depthBase + d.V)) (hfit_p : Fits w (d.parentBase + d.V))
    (hfit_rep : Fits w (d.repBase + d.V)) (hfit_lf : Fits w (d.leafBase + d.n))
    (hfit_inv : Fits w (d.invBase + d.n)) (hfit_pr : Fits w (d.primBase + d.V))
    (hfit_scr : Fits w (d.scratchBase + (12 * d.V + d.n + 3)))
    (hfit_Vn : Fits w (3 * d.V + d.n + 1)) :
    let s' := (Memory.spec 0).clientState s₀ (primaryParentsProg d)
    PrimParSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (primaryParentsProg d)) ∧
      memoryCost (primaryParentsProg d) s₀ ≤ 80 * d.V + 20 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.primBase ≤ a ∧ a < d.primBase + d.V) →
        ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (12 * d.V + d.n + 3)) →
        s'.mem a = s₀.mem a) ∧
      (∀ y, 0 < y → y < d.V → s'.mem (d.primBase + y) = primaryParentOf t rk y) := by
  have hfit1 : Fits w 1 := hfit_Vn.of_le (by omega)
  by_cases hV1 : d.V ≤ 1
  · unfold primaryParentsProg PrimParSafe
    rw [ite_eq_left hV1]
    refine ⟨⟨hfit1, fun h => absurd hV1 h⟩,
      validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _),
      by rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]; omega,
      by rw [clientState_bind_write, clientState_pure],
      fun a h1 _ => by
        rw [clientState_bind_write, clientState_pure]; dsimp only
        rw [Function.update_of_ne (by omega)],
      fun y hy0 hy => by omega⟩
  · set cKey := d.scratchBase
    set cVal := cKey + d.V
    set cHead := cVal + d.V
    set cCur := cHead + d.V + 1
    set cList := cCur + d.V
    set qKey := cList + d.V
    set qVal := qKey + d.V
    set qHead := qVal + d.V
    set qCur := qHead + d.V + 1
    set qList := qCur + d.V
    set stkNode := qList + d.V
    set stkIdx := stkNode + d.V
    set anc := stkIdx + d.V
    have hscr_end : anc + d.n + 1 = d.scratchBase + (12 * d.V + d.n + 3) := by omega
    have hfs : ∀ m ≤ d.scratchBase + (12 * d.V + d.n + 3), Fits w m := fun _ h => hfit_scr.of_le h
    -- Stage 1: fillChildProg
    obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hfill1⟩ :=
      fillChildProg_spec ⟨d.parentBase, cKey, cVal, d.V - 1⟩ (t := t) (V := d.V) (s₀ := s₀)
        rfl hV_pos (by have := hd.ps; dsimp only; omega) (by have := hd.ps; dsimp only; omega)
        (by dsimp only; omega) hpar_lt hp_mem hfr_p (by dsimp only; omega) (by dsimp only; omega)
        hfit_p (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
        (hfit_Vn.of_le (by omega))
    set s₁ := (Memory.spec 0).clientState s₀ (fillChildProg ⟨d.parentBase, cKey, cVal, d.V - 1⟩)
      with hs₁_def
    dsimp only at hfr1 hmod1 hfill1
    change s₁.frontier = s₀.frontier at hfr1
    change ∀ a, ¬(cKey ≤ a ∧ a < cKey + (d.V - 1)) → ¬(cVal ≤ a ∧ a < cVal + (d.V - 1)) →
      s₁.mem a = s₀.mem a at hmod1
    change ∀ i < d.V - 1, s₁.mem (cKey + i) = t.parent.getD (i + 1) 0 ∧ s₁.mem (cVal + i) = i + 1
      at hfill1
    -- Stage 2: children CSR
    let cKeyFn : ℕ → ℕ := fun i => t.parent.getD (i + 1) 0
    obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hch2, hcl2⟩ :=
      csrFromKeysProg_spec (w := w) ⟨cKey, cVal, cHead, cCur, cList, d.V - 1, d.V⟩ (s₀ := s₁)
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
         by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
         by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega)
        (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
        (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
        (hfs _ (by dsimp only; omega))
        (fun i hi => by
          dsimp only at hi ⊢; rw [(hfill1 i hi).2]; exact hfit_Vn.of_le (by omega))
        (fun i hi => by
          dsimp only at hi ⊢; rw [(hfill1 i hi).1]; exact hpar_lt (i + 1) (by omega) (by omega))
    set s₂ := (Memory.spec 0).clientState s₁
      (csrFromKeysProg ⟨cKey, cVal, cHead, cCur, cList, d.V - 1, d.V⟩) with hs₂_def
    dsimp only at hfr2 hmod2 hch2 hcl2
    change s₂.frontier = s₁.frontier at hfr2
    change ∀ a, ¬(cHead ≤ a ∧ a < cHead + (d.V + 1)) → ¬(cCur ≤ a ∧ a < cCur + d.V) →
      ¬(cList ≤ a ∧ a < cList + (d.V - 1)) → s₂.mem a = s₁.mem a at hmod2
    change ∀ b ≤ d.V, s₂.mem (cHead + b) = Nat.count (fun j => s₁.mem (cKey + j) < b) (d.V - 1)
      at hch2
    change ∀ i < d.V - 1,
      s₂.mem (cList + position (fun j => s₁.mem (cKey + j)) (d.V - 1) i) = s₁.mem (cVal + i) at hcl2
    have hch2' : ∀ b ≤ d.V, s₂.mem (cHead + b) = Nat.count (fun j => cKeyFn j < b) (d.V - 1) := by
      intro b hb
      rw [hch2 b hb]
      exact nat_count_congr fun i hi => by simp only [(hfill1 i hi).1, cKeyFn]
    have hcl2' : ∀ i < d.V - 1, s₂.mem (cList + position cKeyFn (d.V - 1) i) = i + 1 := by
      intro i hi
      have hpos_eq : position (fun j => s₁.mem (cKey + j)) (d.V - 1) i =
          position cKeyFn (d.V - 1) i := by
        unfold position; dsimp only
        congr 1
        · exact nat_count_congr fun j hj => by
            simp only [(hfill1 j hj).1, (hfill1 i hi).1, cKeyFn]
        · exact nat_count_congr fun j hj => by
            simp only [(hfill1 j (lt_trans hj hi)).1, (hfill1 i hi).1, cKeyFn]
      have h1 := hcl2 i hi
      rw [hpos_eq, (hfill1 i hi).2] at h1
      exact h1
    have hfr2_0 : s₂.frontier = s₀.frontier := hfr2.trans hfr1
    have hs2_out : ∀ a, ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (12 * d.V + d.n + 3)) →
        s₂.mem a = s₀.mem a := fun a ha =>
      (hmod2 a (by omega) (by omega) (by omega)).trans (hmod1 a (by omega) (by omega))
    -- Stage 3: collectQProg
    obtain ⟨hsf3, hv3, hmc3, hfr3, _, hqCnt_le, hmod3, hpr0_3, hq_ok3, hq_inc3, hq_surj3⟩ :=
      collectQProg_spec (w := w)
        ⟨d.depthBase, d.repBase, d.invBase, d.leafBase, d.primBase, qKey, qVal, d.V⟩
        (t := t) (rk := rk) (n := d.n) (s₀ := s₂)
        (fun a ha => by
          dsimp only at ha ⊢
          rcases ha with h | h | h | h
          · exact ⟨by have := hd.dp; omega, by have := hd.ds; omega, by have := hd.ds; omega⟩
          · exact ⟨by have := hd.rp; omega, by have := hd.rs; omega, by have := hd.rs; omega⟩
          · exact ⟨by have := hd.ip; omega, by have := hd.is; omega, by have := hd.is; omega⟩
          · exact ⟨by have := hd.lp; omega, by have := hd.ls; omega, by have := hd.ls; omega⟩)
        (by have := hd.pscr; dsimp only; omega) (by have := hd.pscr; dsimp only; omega)
        (by dsimp only; omega)
        hrep_lt hrk_lt hleaf_lt
        (fun u hu => (hs2_out _ (by have := hd.ds; dsimp only at hu ⊢; omega)).trans (hd_mem u hu))
        (fun u hu =>
          (hs2_out _ (by have := hd.rs; dsimp only at hu ⊢; omega)).trans (hrep_mem u hu))
        (fun p hp =>
          (hs2_out _ (by have := hd.is; dsimp only at hp ⊢; omega)).trans (hinv_mem p hp))
        (fun r hr =>
          (hs2_out _ (by have := hd.ls; dsimp only at hr ⊢; omega)).trans (hleaf_mem r hr))
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
        hfit_d hfit_rep hfit_inv hfit_lf hfit_pr (hfs _ (by dsimp only; omega))
        (hfs _ (by dsimp only; omega)) (hfit_Vn.of_le (by dsimp only; omega))
    set s₃ := (Memory.spec 0).clientState s₂
      (collectQProg ⟨d.depthBase, d.repBase, d.invBase, d.leafBase, d.primBase, qKey, qVal, d.V⟩)
      with hs₃_def
    set qRes := (Memory.spec 0).clientResult s₂
      (collectQProg ⟨d.depthBase, d.repBase, d.invBase, d.leafBase, d.primBase, qKey, qVal, d.V⟩)
      with hqRes_def
    dsimp only at hfr3 hqCnt_le hmod3 hpr0_3 hq_ok3 hq_inc3 hq_surj3
    change s₃.frontier = s₂.frontier at hfr3
    change qRes.qCnt ≤ d.V at hqCnt_le
    change ∀ a, ¬(d.primBase ≤ a ∧ a < d.primBase + d.V) → ¬(qKey ≤ a ∧ a < qKey + d.V) →
      ¬(qVal ≤ a ∧ a < qVal + d.V) → s₃.mem a = s₂.mem a at hmod3
    change ∀ y < d.V, s₃.mem (d.primBase + y) = 0 at hpr0_3
    change ∀ i < qRes.qCnt,
      let y := s₃.mem (qVal + i)
      0 < y ∧ y < d.V ∧ 2 ≤ t.depth.getD y 0 ∧
      s₃.mem (qKey + i) = t.leafOfRank.getD (rk.getD (t.rep.getD y 0 + 1) 0) 0 at hq_ok3
    change ∀ y, 0 < y → y < d.V → 2 ≤ t.depth.getD y 0 →
      ∃ i < qRes.qCnt, s₃.mem (qVal + i) = y at hq_surj3
    have hfr3_0 : s₃.frontier = s₀.frontier := hfr3.trans hfr2_0
    -- Stage 4: queries CSR
    let qKeyFn : ℕ → ℕ := fun i => s₃.mem (qKey + i)
    obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hqh4, hql4⟩ :=
      csrFromKeysProg_spec (w := w) ⟨qKey, qVal, qHead, qCur, qList, qRes.qCnt, d.V⟩ (s₀ := s₃)
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
         by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
         by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega)
        (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
        (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
        (hfs _ (by dsimp only; omega))
        (fun i hi => hfit_Vn.of_le (by dsimp only at hi ⊢; have := (hq_ok3 i hi).2.1; omega))
        (fun i hi => by
          dsimp only at hi ⊢
          obtain ⟨h1, h2, h3, h4⟩ := hq_ok3 i hi
          rw [h4]; exact hleaf_lt _ (hrk_lt _ (hrep_lt _ h1 h2 h3)))
    set s₄ := (Memory.spec 0).clientState s₃
      (csrFromKeysProg ⟨qKey, qVal, qHead, qCur, qList, qRes.qCnt, d.V⟩) with hs₄_def
    dsimp only at hfr4 hmod4 hqh4 hql4
    change s₄.frontier = s₃.frontier at hfr4
    change ∀ a, ¬(qHead ≤ a ∧ a < qHead + (d.V + 1)) → ¬(qCur ≤ a ∧ a < qCur + d.V) →
      ¬(qList ≤ a ∧ a < qList + qRes.qCnt) → s₄.mem a = s₃.mem a at hmod4
    change ∀ b ≤ d.V, s₄.mem (qHead + b) = Nat.count (fun j => qKeyFn j < b) qRes.qCnt at hqh4
    change ∀ i < qRes.qCnt, s₄.mem (qList + position qKeyFn qRes.qCnt i) = s₃.mem (qVal + i) at hql4
    have hfr4_0 : s₄.frontier = s₀.frontier := hfr4.trans hfr3_0
    have hs4_ch : ∀ b ≤ d.V, s₄.mem (cHead + b) = Nat.count (fun j => cKeyFn j < b) (d.V - 1) :=
      fun b hb => (hmod4 _ (by omega) (by omega) (by omega)).trans
        ((hmod3 _ (by have := hd.pscr; omega) (by omega) (by omega)).trans (hch2' b hb))
    have hs4_cl : ∀ i < d.V - 1, s₄.mem (cList + position cKeyFn (d.V - 1) i) = i + 1 :=
      fun i hi => by
        have hpi := position_lt cKeyFn hi
        rw [hmod4 _ (by omega) (by omega) (by omega),
          hmod3 _ (by have := hd.pscr; omega) (by omega) (by omega), hcl2' i hi]
    have hs4_pr0 : ∀ y < d.V, s₄.mem (d.primBase + y) = 0 := fun y hy =>
      (hmod4 _ (by have := hd.pscr; omega) (by have := hd.pscr; omega)
        (by have := hd.pscr; omega)).trans (hpr0_3 y hy)
    have hs4_d : ∀ u < d.V, s₄.mem (d.depthBase + u) = t.depth.getD u 0 := fun u hu =>
      (hmod4 _ (by have := hd.ds; omega) (by have := hd.ds; omega)
          (by have := hd.ds; omega)).trans
        ((hmod3 _ (by have := hd.dp; omega) (by have := hd.ds; omega)
          (by have := hd.ds; omega)).trans
          ((hs2_out _ (by have := hd.ds; omega)).trans (hd_mem u hu)))
    have hs4_out : ∀ a, ¬(d.primBase ≤ a ∧ a < d.primBase + d.V) →
        ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (12 * d.V + d.n + 3)) →
        s₄.mem a = s₀.mem a := fun a h1 h2 =>
      (hmod4 a (by omega) (by omega) (by omega)).trans
        ((hmod3 a h1 (by omega) (by omega)).trans (hs2_out a h2))
    -- Stage 5: Root initialization + explicit-stack DFS
    let c0 := Function.update (Function.update s₄.mem anc 0) stkNode 0 cHead
    have hc0_r : c0 = s₄.mem cHead := by
      dsimp only [c0]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    let s₅ : Memory.State :=
      ⟨Function.update (Function.update (Function.update s₄.mem anc 0) stkNode 0) stkIdx c0,
        s₄.frontier⟩
    have hc0_eq : c0 = 0 := by
      rw [hc0_r]; simpa [Nat.add_zero] using hs4_ch 0 (Nat.zero_le _)
    have hq0_eq : s₅.mem qHead = 0 := by
      dsimp only [s₅]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      simpa [Nat.add_zero] using hqh4 0 (Nat.zero_le _)
    have hq1_eq : s₅.mem (qHead + 1) = s₄.mem (qHead + 1) := by
      dsimp only [s₅]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    let dfsD : PrimDFSArgs :=
      ⟨d.depthBase, d.primBase, cHead, cList, qHead, qList, stkNode, stkIdx, anc⟩
    have hqKey_lt : ∀ i < qRes.qCnt, qKeyFn i < d.V := fun i hi => by
      obtain ⟨h1, h2, h3, h4⟩ := hq_ok3 i hi
      change s₃.mem (qKey + i) < d.V; rw [h4]
      exact hleaf_lt _ (hrk_lt _ (hrep_lt _ h1 h2 h3))
    have hq_surj_pos : ∀ p < qRes.qCnt, ∃ i < qRes.qCnt, position qKeyFn qRes.qCnt i = p := by
      intro p hp
      have hlt_end : p < Nat.count (fun j => qKeyFn j < d.V) qRes.qCnt := by
        rw [nat_count_eq_of_forall hqKey_lt]; exact hp
      have aux : ∀ b ≤ d.V, p < Nat.count (fun j => qKeyFn j < b) qRes.qCnt →
          ∃ u < b, Nat.count (fun j => qKeyFn j < u) qRes.qCnt ≤ p ∧
            p < Nat.count (fun j => qKeyFn j < u + 1) qRes.qCnt := by
        intro b; induction b with
        | zero => intro _ h; simp at h
        | succ b ihb =>
          intro hb hlt
          by_cases hle : Nat.count (fun j => qKeyFn j < b) qRes.qCnt ≤ p
          · exact ⟨b, Nat.lt_succ_self b, hle, hlt⟩
          · obtain ⟨u, hu, h1, h2⟩ := ihb (by omega) (by omega)
            exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
      obtain ⟨u, _, h1, h2⟩ := aux d.V le_rfl hlt_end
      obtain ⟨i, hi, _, hpi⟩ := exists_index_of_mem_csr_bucket qKeyFn h1 h2
      exact ⟨i, hi, hpi⟩
    have hcsr : DFSCSRProps dfsD t rk d.V d.n qRes.qCnt s₄.mem := by
      refine ⟨fun b hb => by
          dsimp only [dfsD]; rw [hs4_ch b (by omega), hs4_ch (b + 1) (by omega)]
          exact nat_count_le_of_imp (fun _ h => Nat.lt_succ_of_lt h) _,
        by dsimp only [dfsD]; rw [hs4_ch d.V le_rfl, nat_count_eq_of_forall]
           intro i hi; exact hpar_lt (i + 1) (by omega) (by omega),
        fun u hu p hp1 hp2 => by
          dsimp only [dfsD] at hp1 hp2 ⊢
          rw [hs4_ch u (by omega)] at hp1; rw [hs4_ch (u + 1) (by omega)] at hp2
          obtain ⟨i, hi, hki, hpi⟩ := exists_index_of_mem_csr_bucket cKeyFn hp1 hp2
          rw [← hpi, hs4_cl i hi]
          exact ⟨by omega, by omega, hki⟩,
        fun c hc0 hc => by
          dsimp only [dfsD]
          have hi : c - 1 < d.V - 1 := by omega
          have hsub : c - 1 + 1 = c := by omega
          have hmem := position_mem_csr_bucket cKeyFn hi
          refine ⟨position cKeyFn (d.V - 1) (c - 1), ?_, ?_, ?_⟩
          · rw [hs4_ch _ (by have := hpar_lt c hc0 hc; omega)]
            simpa [cKeyFn, hsub] using hmem.1
          · rw [hs4_ch _ (by have := hpar_lt c hc0 hc; omega)]
            simpa [cKeyFn, hsub] using hmem.2
          · simpa [hsub] using hs4_cl (c - 1) hi,
        fun p₁ p₂ hp1 hp2 heq => by
          dsimp only [dfsD] at heq
          have hsurj : ∀ p < d.V - 1, ∃ i < d.V - 1, position cKeyFn (d.V - 1) i = p := by
            intro p hp
            have hlt_end : p < Nat.count (fun j => cKeyFn j < d.V) (d.V - 1) := by
              rw [nat_count_eq_of_forall fun i hi => hpar_lt (i + 1) (by omega) (by omega)]
              exact hp
            have aux : ∀ b ≤ d.V, p < Nat.count (fun j => cKeyFn j < b) (d.V - 1) →
                ∃ u < b, Nat.count (fun j => cKeyFn j < u) (d.V - 1) ≤ p ∧
                  p < Nat.count (fun j => cKeyFn j < u + 1) (d.V - 1) := by
              intro b; induction b with
              | zero => intro _ h; simp at h
              | succ b ihb =>
                intro hb hlt
                by_cases hle : Nat.count (fun j => cKeyFn j < b) (d.V - 1) ≤ p
                · exact ⟨b, Nat.lt_succ_self b, hle, hlt⟩
                · obtain ⟨u, hu, h1, h2⟩ := ihb (by omega) (by omega)
                  exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
            obtain ⟨u, _, h1, h2⟩ := aux d.V le_rfl hlt_end
            obtain ⟨i, hi, _, hpi⟩ := exists_index_of_mem_csr_bucket cKeyFn h1 h2
            exact ⟨i, hi, hpi⟩
          obtain ⟨i₁, hi₁, rfl⟩ := hsurj p₁ hp1
          obtain ⟨i₂, hi₂, rfl⟩ := hsurj p₂ hp2
          rw [hs4_cl i₁ hi₁, hs4_cl i₂ hi₂] at heq
          have : i₁ = i₂ := by omega
          subst this; rfl,
        by dsimp only [dfsD]; simpa [Nat.add_zero] using hqh4 0 (Nat.zero_le _),
        fun b hb => by
          dsimp only [dfsD]; rw [hqh4 b (by omega), hqh4 (b + 1) (by omega)]
          exact nat_count_le_of_imp (fun _ h => Nat.lt_succ_of_lt h) _,
        by dsimp only [dfsD]; rw [hqh4 d.V le_rfl, nat_count_eq_of_forall hqKey_lt],
        fun p hp => by
          dsimp only [dfsD]
          obtain ⟨i, hi, rfl⟩ := hq_surj_pos p hp
          rw [hql4 i hi]; exact (hq_ok3 i hi).2.1,
        fun u hu p hp1 hp2 => by
          dsimp only [dfsD] at hp1 hp2 ⊢
          rw [hqh4 u (by omega)] at hp1; rw [hqh4 (u + 1) (by omega)] at hp2
          obtain ⟨i, hi, hki, hpi⟩ := exists_index_of_mem_csr_bucket qKeyFn hp1 hp2
          rw [← hpi, hql4 i hi]
          obtain ⟨h1, h2, h3, h4⟩ := hq_ok3 i hi
          have hu_eq : t.leafOfRank.getD (rk.getD (t.rep.getD (s₃.mem (qVal + i)) 0 + 1) 0) 0 = u :=
            h4.symm.trans hki
          refine ⟨h1, h2, h3, ?_, hprim_dep _ h1 h2 h3, ?_⟩
          · rw [primaryParentOf_val, ite_eq_right (by omega), hV_eq, hu_eq]
          · have := hdep_le _ h2; omega,
        fun y hy0 hy hdy2 => by
          dsimp only [dfsD]
          obtain ⟨i, hi, hyi⟩ := hq_surj3 y hy0 hy hdy2
          have hu_lt := hqKey_lt i hi
          have hmem := position_mem_csr_bucket qKeyFn hi
          exact ⟨qKeyFn i, hu_lt, position qKeyFn qRes.qCnt i,
            by rw [hqh4 _ (by omega)]; exact hmem.1,
            by rw [hqh4 _ (by omega)]; exact hmem.2,
            by rw [hql4 i hi, hyi]⟩⟩
    have hdisj_dfs : PrimDFSMemDisjoint dfsD d.V d.n qRes.qCnt := by
      refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
        by have := hd.pscr; dsimp only [dfsD]; omega,
        by have := hd.pscr; dsimp only [dfsD]; omega,
        by have := hd.pscr; dsimp only [dfsD]; omega,
        by dsimp only [dfsD]; omega, by dsimp only [dfsD]; omega, by dsimp only [dfsD]; omega⟩
      all_goals
        dsimp only [dfsD] at ha ⊢
        rcases ha with h | h | h | h | h
        · first | (have := hd.dp; omega) | (have := hd.ds; omega)
        · have := hd.pscr; omega
        · have := hd.pscr; omega
        · have := hd.pscr; omega
        · have := hd.pscr; omega
    have hinit_dfs : DFSInv dfsD t rk d.V d.n qRes.qCnt s₄
        (qRes.qCnt + (d.V - 1) + d.V) ⟨1, s₅.mem qHead, s₅.mem (qHead + 1)⟩ s₅ := by
      rw [dfsInv_iff]
      refine ⟨rfl, fun a _ h2 h3 h4 => by
          dsimp only [dfsD, s₅] at h2 h3 h4 ⊢
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)],
        [(0, c0)], {0}, ∅, ∅, rfl,
        by intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (by omega),
        Finset.empty_subset _, Finset.empty_subset _, Finset.mem_singleton_self 0,
        fun w hw => Or.inl (Finset.mem_singleton.mp hw),
        by simp, by simp, fun u => by simp, fun _ h => absurd h (Finset.notMem_empty _),
        fun j hj => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0; dsimp only [dfsD, s₅]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.getElem_cons_zero,
            Nat.add_zero]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
            Function.update_self _ _ _⟩,
        fun _ => rfl, fun j hj => by simp at hj,
        fun e he => by
          rw [List.mem_singleton.mp he]
          refine ⟨by omega, ?_, by dsimp only [dfsD]; rw [hc0_r, Nat.add_zero],
            by dsimp only [dfsD]; rw [hc0_r]
               simpa [Nat.add_zero] using hcsr.cHead_mono 0 (by omega)⟩
          dsimp only [dfsD, s₅]; rw [hd0, Nat.add_zero, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self],
        fun j hj => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          refine ⟨fun p hp1 hp2 => ?_,
            fun _ p hp1 hp2 => by
              dsimp only [dfsD] at hp1 hp2
              simp only [List.getElem_cons_zero, hc0_r, Nat.add_zero] at hp1 hp2; omega,
            fun _ h => by omega⟩
          dsimp only [dfsD] at hp1 hp2
          rw [hc0_r, ← Nat.add_zero cHead] at hp1
          have hc := hcsr.cList_child 0 (by omega) p hp1 hp2
          rw [Finset.mem_singleton]; omega,
        fun _ h => absurd h (Finset.notMem_empty _),
        by dsimp only; rw [hq0_eq]; exact Nat.zero_le _,
        fun _ => ⟨0, rfl, by dsimp only [dfsD]; rw [hq0_eq, hcsr.qHead_zero],
          by dsimp only [dfsD]; rw [hq1_eq, Nat.zero_add],
          fun _ hp1 hp2 => by dsimp only [dfsD] at hp1 hp2; rw [hq0_eq] at hp2; omega,
          fun _ _ _ => Finset.notMem_empty _,
          fun w hw hne => absurd (Finset.mem_singleton.mp hw) hne⟩,
        fun heq w hw p hp1 hp2 => by
          rw [Finset.mem_singleton.mp hw] at hp1 hp2
          dsimp only [dfsD] at heq hp1 hp2
          rw [hq0_eq, hq1_eq] at heq; rw [Nat.zero_add] at hp2; omega,
        fun _ _ _ _ _ _ => Finset.notMem_empty _,
        fun _ h => absurd h (Finset.notMem_empty _),
        fun y hy _ => by
          dsimp only [dfsD, s₅]
          have := hd.pscr
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]⟩
    obtain ⟨hsf5, hv5, hmc5, hfr5, hmod5, hans5, hnonq5⟩ :=
      primDFSLoopProg_spec dfsD t rk hV_pos hqCnt_le hd0 hpar_lt hpar_dlt hdep_le hs4_d hcsr
        hdisj_dfs (by dsimp only [dfsD]; omega) (by dsimp only [dfsD]; omega)
        (by dsimp only [dfsD]; omega) (by dsimp only [dfsD]; omega) (by dsimp only [dfsD]; omega)
        (by dsimp only [dfsD]; omega) (by dsimp only [dfsD]; omega) (by dsimp only [dfsD]; omega)
        (by dsimp only [dfsD]; omega) hfit_d hfit_pr (hfs _ (by dsimp only [dfsD]; omega))
        (hfs _ (by dsimp only [dfsD]; omega)) (hfs _ (by dsimp only [dfsD]; omega))
        (hfs _ (by dsimp only [dfsD]; omega)) (hfs _ (by dsimp only [dfsD]; omega))
        (hfs _ (by dsimp only [dfsD]; omega)) (hfs _ (by dsimp only [dfsD]; omega))
        (hfit_Vn.of_le (by omega)) hinit_dfs
    let totalSteps := qRes.qCnt + (d.V - 1) + d.V
    let run5 : PrimDFSRun := ⟨totalSteps, s₅.mem qHead, s₅.mem (qHead + 1)⟩
    set s₆ := (Memory.spec 0).clientState s₅ (primDFSLoopProg (dfsD, run5)) with hs₆_def
    have hst_all : (Memory.spec 0).clientState s₀ (primaryParentsProg d) = s₆ := by
      unfold primaryParentsProg; rw [ite_eq_right hV1]
      dsimp only
      rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def, clientState_bind, ← hs₃_def,
        ← hqRes_def, clientState_bind, ← hs₄_def, clientState_bind_write, clientState_bind_write,
        clientState_bind_read, clientState_bind_write, clientState_bind_read,
        clientState_bind_read, clientState_bind, ← hs₆_def, clientState_pure]
    have hsf_all : PrimParSafe w d s₀ := by
      unfold PrimParSafe; refine ⟨hfit1, fun _ => ?_⟩
      dsimp only
      rw [← hs₁_def, ← hs₂_def, ← hs₃_def, ← hqRes_def, ← hs₄_def]
      exact ⟨hV_pos, hfs _ (by omega), hfs _ (by omega), hfit_Vn.of_le (by omega),
        hsf1, hsf2, hsf3, hsf4, hsf5⟩
    have hv_all : (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (primaryParentsProg d)) := by
      unfold primaryParentsProg; rw [ite_eq_right hV1]; dsimp only
      refine validHistory_bind_step hv1 ?_; rw [← hs₁_def]
      refine validHistory_bind_step hv2 ?_; rw [← hs₂_def]
      refine validHistory_bind_step hv3 ?_; rw [← hs₃_def, ← hqRes_def]
      refine validHistory_bind_step hv4 ?_; rw [← hs₄_def]
      refine validHistory_write_bind (by omega) (fits_zero w) ?_
      refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
      refine validHistory_read_bind (by dsimp only; omega) ?_
      refine validHistory_write_bind (by dsimp only; omega)
        (by dsimp only; change Fits w c0; rw [hc0_eq]; exact fits_zero w) ?_
      refine validHistory_read_bind (by dsimp only; omega) ?_
      refine validHistory_read_bind (by dsimp only; omega) ?_
      exact validHistory_bind_step hv5 (validHistory_pure w _ _)
    have hmc_all : memoryCost (primaryParentsProg d) s₀ ≤ 80 * d.V + 20 := by
      unfold primaryParentsProg; rw [ite_eq_right hV1]; dsimp only
      rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind', ← hs₃_def,
        ← hqRes_def, memoryCost_bind', ← hs₄_def, memoryCost_bind', memoryCost_write,
        clientState_write, memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_pure]
      change memoryCost (fillChildProg ⟨d.parentBase, cKey, cVal, d.V - 1⟩) s₀ +
        (memoryCost (csrFromKeysProg ⟨cKey, cVal, cHead, cCur, cList, d.V - 1, d.V⟩) s₁ +
        (memoryCost (collectQProg ⟨d.depthBase, d.repBase, d.invBase, d.leafBase, d.primBase,
          qKey, qVal, d.V⟩) s₂ +
        (memoryCost (csrFromKeysProg ⟨qKey, qVal, qHead, qCur, qList, qRes.qCnt, d.V⟩) s₃ +
        (1 + (1 + (1 + (1 + (1 + (1 + (memoryCost (primDFSLoopProg (dfsD, run5)) s₅ + 0))))))))))
        ≤ 80 * d.V + 20
      dsimp only at hmc1 hmc2 hmc3 hmc4 hmc5
      change memoryCost (primDFSLoopProg (dfsD, run5)) s₅ ≤ 12 * (qRes.qCnt + (d.V - 1) + d.V)
        at hmc5
      omega
    refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all]; exact hfr5.trans hfr4_0,
      fun a h1 h2 => by
        rw [hst_all]
        exact (hmod5 a h1 (by dsimp only [dfsD]; omega) (by dsimp only [dfsD]; omega)
          (by dsimp only [dfsD]; omega)).trans (hs4_out a h1 h2),
      fun y hy0 hy => by
        rw [hst_all]
        by_cases hdy1 : t.depth.getD y 0 ≤ 1
        · have hpp0 : primaryParentOf t rk y = 0 := by rw [primaryParentOf_val, ite_eq_left hdy1]
          rw [hpp0]
          have hno_q : ∀ p < qRes.qCnt, s₄.mem (qList + p) ≠ y := fun p hp heq => by
            obtain ⟨i, hi, rfl⟩ := hq_surj_pos p hp
            rw [hql4 i hi] at heq
            have hge2 := (hq_ok3 i hi).2.2.1; rw [heq] at hge2; omega
          exact (hnonq5 y hy hno_q).trans (hs4_pr0 y hy)
        · obtain ⟨u, hu, p, hp1, hp2, hpy⟩ := hcsr.qList_surj y hy0 hy (by omega)
          have hp_lt : p < qRes.qCnt := by
            have hmono : ∀ b ≤ d.V, s₄.mem (qHead + b) ≤ qRes.qCnt := fun b hb => by
              rw [hqh4 b hb]; exact Nat.count_le _
            exact lt_of_lt_of_le hp2 (hmono (u + 1) (by omega))
          have := hans5 p hp_lt
          dsimp only [dfsD] at hpy this
          rwa [hpy] at this⟩

end

end Papers.arxiv_2307_01967
