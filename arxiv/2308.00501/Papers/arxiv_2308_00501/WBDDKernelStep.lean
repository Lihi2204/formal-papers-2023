module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.WBDDKernelCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: Concrete WBDD Reduction Step and Invariants (`WBDDKernelStep`)

Implements the concrete encoded state `WBDDState`, initialization `wbddInit`, and single reduction
step `wbddReduceStep` executing Rules 2–6 (`rr:wbdd_low_weight_rule`, `rr:wbdd_high_weight_rule`,
`rr:wbdd_deg_0`, `rr:wbdd_deg_1`, `rr:wbdd_path`) from Section 6 of `arXiv:2308.00501`, together
with full loop-invariant preservation, strict progress, and quadratic encoded state-size bounds.
Polynomial-time certificates live in `WBDDKernelStepPoly.lean`.

## Main definitions

* `Papers.«arxiv-2308.00501».WBDDState`, `encWBDDState`: reduction state and binary encoding.
* `Papers.«arxiv-2308.00501».WBDDStateInv`, `WBDDReduced`: loop invariant and reducedness.
* `Papers.«arxiv-2308.00501».wbddInit`, `wbddBatchRule2`, `wbddApplyRule3`, `wbddApplyRule4`,
  `wbddApplyRule5`, `wbddApplyRule6`, `wbddReduceStepAfter2`, `wbddReduceStep`.

## Main results

* `Papers.«arxiv-2308.00501».wbddInit_inv`, `wbddReduceStep_inv`: preservation of `WBDDStateInv`.
* `Papers.«arxiv-2308.00501».wbddReduceStep_progress`, `wbddReduceStep_preserves_reduced`:
  strict potential decrease or exhaustion.
* `Papers.«arxiv-2308.00501».length_encWBDDState_le`: quadratic state encoding bound.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM

/-! ### Reduction state and invariants -/

/-- State maintained during exhaustive application of Rules 2–6 to a \textsc{WBDD} instance. -/
@[ext]
structure WBDDState where
  /-- Current graph (always keeping `graph.vertices.Nodup`). -/
  graph : Graph
  /-- Current deletion budget `k`. -/
  k : ℕ
  /-- Degree-plus-weight threshold `r`. -/
  r : ℕ
  /-- Vertex weights parallel to `graph.vertices`. -/
  weights : List ℕ
  /-- Feasibility flag (`false` indicates a certified no-instance). -/
  ok : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `WBDDState`. -/
enc_structure encWBDDState : WBDDState where
  graph : encGraph,
  k : encNat,
  r : encNat,
  weights : (encList encNat),
  ok : encBool

/-- Loop invariant preserved by `wbddInit` and every iteration of `wbddReduceStep`. -/
def WBDDStateInv (x : WBDDInstance) (st : WBDDState) : Prop :=
  st.r = x.r ∧
  st.graph.vertices.Nodup ∧
  st.weights.length = st.graph.vertices.length ∧
  (∀ v ∈ st.graph.vertices, v ∈ x.graph.vertices) ∧
  st.graph.edges.length ≤ x.graph.edges.length ∧
  (∀ e ∈ st.graph.edges,
    e ∈ x.graph.edges ∨ (e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices)) ∧
  (∀ w ∈ st.weights, w = 0 ∨ w ∈ x.weights ∨ w ≤ x.r + 1) ∧
  st.k ≤ x.k ∧
  graphFEN st.graph ≤ graphFEN x.graph ∧
  ((st.ok = true ∧
      HasWBDDSolution st.graph.induced st.r st.k (fun v => colorOf st.graph st.weights v.1)) ↔
    HasWBDDSolution x.graph.induced x.r x.k (fun v => colorOf x.graph x.weights v.1))

/-- Characterization of `WBDDStateInv`. -/
theorem wbddStateInv_iff {x : WBDDInstance} {st : WBDDState} :
    WBDDStateInv x st ↔
      st.r = x.r ∧
      st.graph.vertices.Nodup ∧
      st.weights.length = st.graph.vertices.length ∧
      (∀ v ∈ st.graph.vertices, v ∈ x.graph.vertices) ∧
      st.graph.edges.length ≤ x.graph.edges.length ∧
      (∀ e ∈ st.graph.edges,
        e ∈ x.graph.edges ∨ (e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices)) ∧
      (∀ w ∈ st.weights, w = 0 ∨ w ∈ x.weights ∨ w ≤ x.r + 1) ∧
      st.k ≤ x.k ∧
      graphFEN st.graph ≤ graphFEN x.graph ∧
      ((st.ok = true ∧
          HasWBDDSolution st.graph.induced st.r st.k (fun v => colorOf st.graph st.weights v.1)) ↔
        HasWBDDSolution x.graph.induced x.r x.k (fun v => colorOf x.graph x.weights v.1)) :=
  Iff.rfl

/-- A `WBDDState` is reduced when either `ok = false` or none of Rules 2–6 applies. -/
def WBDDReduced (st : WBDDState) : Prop :=
  st.ok = false ∨
  ((∀ v ∈ st.graph.vertices,
      st.r ≤ vertDeg st.graph v + colorOf st.graph st.weights v ∧
      colorOf st.graph st.weights v ≤ st.r ∧
      2 ≤ vertDeg st.graph v) ∧
    ∀ p : Fin 11 ↪ { v // v ∈ st.graph.vertices }, ¬ IsInnerDegTwoPath st.graph.induced 11 p)

/-- Characterization of `WBDDReduced`. -/
theorem wbddReduced_iff {st : WBDDState} :
    WBDDReduced st ↔
      st.ok = false ∨
      ((∀ v ∈ st.graph.vertices,
          st.r ≤ vertDeg st.graph v + colorOf st.graph st.weights v ∧
          colorOf st.graph st.weights v ≤ st.r ∧
          2 ≤ vertDeg st.graph v) ∧
        ∀ p : Fin 11 ↪ { v // v ∈ st.graph.vertices },
          ¬ IsInnerDegTwoPath st.graph.induced 11 p) :=
  Iff.rfl

/-- Potential measuring strict progress of `wbddReduceStep`: `|V| + 1` when `ok = true`, `0`
otherwise. -/
def wbddPotential (st : WBDDState) : ℕ :=
  if st.ok then st.graph.vertices.length + 1 else 0

theorem wbddPotential_eq (st : WBDDState) :
    wbddPotential st = if st.ok then st.graph.vertices.length + 1 else 0 := by rfl

/-! ### Executable initialization and Rules 2–6 -/

/-- Initialize the WBDD reduction state by deduplicating declared vertices and aligning weights. -/
def wbddInit (x : WBDDInstance) : WBDDState :=
  let vs := x.graph.distinctVertices
  let ws := vs.map (colorOf x.graph x.weights)
  ⟨⟨vs, x.graph.edges⟩, x.k, x.r, ws, true⟩

/-- Batch Rule 2 (`rr:wbdd_low_weight_rule`): simultaneously raise every weight with
`deg(v) + w v < r` to `r - deg(v)`. -/
def wbddBatchRule2 (st : WBDDState) : WBDDState :=
  let ws := st.graph.vertices.map fun v =>
    let d := vertDeg st.graph v
    let w := colorOf st.graph st.weights v
    if d + w < st.r then st.r - d else w
  { st with weights := ws }

/-- Apply Rule 3 (`rr:wbdd_high_weight_rule`) to a vertex `v` with `r < w v`. -/
def wbddApplyRule3 (st : WBDDState) (v : ℕ) : WBDDState :=
  if st.k = 0 then
    { st with ok := false }
  else
    let vs' := st.graph.vertices.filter (fun u => decide (u ≠ v))
    let ws' := vs'.map (colorOf st.graph st.weights)
    ⟨⟨vs', st.graph.edges⟩, st.k - 1, st.r, ws', true⟩

/-- Apply Rule 4 (`rr:wbdd_deg_0`) to an isolated vertex `v`. -/
def wbddApplyRule4 (st : WBDDState) (v : ℕ) : WBDDState :=
  let vs' := st.graph.vertices.filter (fun u => decide (u ≠ v))
  let ws' := vs'.map (colorOf st.graph st.weights)
  ⟨⟨vs', st.graph.edges⟩, st.k, st.r, ws', true⟩

/-- Apply Rule 5 (`rr:wbdd_deg_1`) to a degree-1 vertex `v`. -/
def wbddApplyRule5 (st : WBDDState) (v : ℕ) : WBDDState :=
  let u := (st.graph.vertices.filter (st.graph.adjBool v)).getD 0 0
  if colorOf st.graph st.weights v = st.r then
    if st.k = 0 then
      { st with ok := false }
    else
      let vs' := st.graph.vertices.filter (fun x => decide (x ≠ v) && decide (x ≠ u))
      let ws' := vs'.map (colorOf st.graph st.weights)
      ⟨⟨vs', st.graph.edges⟩, st.k - 1, st.r, ws', true⟩
  else
    let vs' := st.graph.vertices.filter (fun x => decide (x ≠ v))
    let ws' := vs'.map fun x =>
      if x = u then colorOf st.graph st.weights x + 1 else colorOf st.graph st.weights x
    ⟨⟨vs', st.graph.edges⟩, st.k, st.r, ws', true⟩

/-- Apply Rule 6 (`rr:wbdd_path`) to a valid 11-vertex inner-degree-2 path `P`, reusing vertex
identifiers `P[1..m]` (`3 ≤ m ≤ 8`) so vertex count and edge count strictly decrease. -/
def wbddApplyRule6 (st : WBDDState) (P : List ℕ) : WBDDState :=
  let inner9 : List ℕ :=
    [P.getD 1 0, P.getD 2 0, P.getD 3 0, P.getD 4 0, P.getD 5 0,
     P.getD 6 0, P.getD 7 0, P.getD 8 0, P.getD 9 0]
  let cs : List ℕ := inner9.map (fun v => st.r - colorOf st.graph st.weights v)
  let res := shortenPath9 st.r cs
  let rep := res.1
  let Δ := res.2
  if st.k < Δ then
    { st with ok := false }
  else
    let m := rep.length
    let keptInner := inner9.take m
    let dropped := inner9.drop m
    let vs' := st.graph.vertices.filter (fun x => !dropped.any (fun d => decide (d = x)))
    let keptEdges := st.graph.edges.filter fun e =>
      !inner9.any (fun d => decide (d = e.1)) && !inner9.any (fun d => decide (d = e.2))
    let newEdges :=
      ((List.range (m - 1)).map fun t => (P.getD (t + 1) 0, P.getD (t + 2) 0)) ++
      [(P.getD 0 0, P.getD 1 0), (P.getD m 0, P.getD 10 0)]
    let ws' := vs'.map fun x =>
      let idx := keptInner.idxOf x
      if idx < m then st.r - rep.getD idx 0 else colorOf st.graph st.weights x
    ⟨⟨vs', keptEdges ++ newEdges⟩, st.k - Δ, st.r, ws', true⟩

/-- Apply the highest-priority applicable rule among Rules 3–6 after Batch Rule 2. -/
def wbddReduceStepAfter2 (st : WBDDState) : WBDDState :=
  (st.graph.vertices.find? (fun v => decide (st.r < colorOf st.graph st.weights v))).elim
    ((st.graph.vertices.find? (fun v => decide (vertDeg st.graph v = 0))).elim
      ((st.graph.vertices.find? (fun v => decide (vertDeg st.graph v = 1))).elim
        ((findDeg2Path11 st.graph).elim
          st
          (fun P => wbddApplyRule6 st P))
        (fun v => wbddApplyRule5 st v))
      (fun v => wbddApplyRule4 st v))
    (fun v => wbddApplyRule3 st v)

/-- Single WBDD kernelization step: apply Batch Rule 2 followed by the first applicable rule among
Rules 3–6 (or leave the state unchanged when `ok = false`). -/
def wbddReduceStep (st : WBDDState) : WBDDState :=
  if st.ok then wbddReduceStepAfter2 (wbddBatchRule2 st) else st

theorem wbddInit_eq (x : WBDDInstance) :
    wbddInit x = ⟨⟨x.graph.distinctVertices, x.graph.edges⟩, x.k, x.r,
      x.graph.distinctVertices.map (colorOf x.graph x.weights), true⟩ := by rfl

theorem wbddBatchRule2_eq (st : WBDDState) :
    wbddBatchRule2 st =
      { st with weights := st.graph.vertices.map fun v =>
          let d := vertDeg st.graph v
          let w := colorOf st.graph st.weights v
          if d + w < st.r then st.r - d else w } := by rfl

theorem wbddApplyRule3_eq (st : WBDDState) (v : ℕ) :
    wbddApplyRule3 st v =
      if st.k = 0 then { st with ok := false }
      else
        let vs' := st.graph.vertices.filter (fun u => decide (u ≠ v))
        ⟨⟨vs', st.graph.edges⟩, st.k - 1, st.r, vs'.map (colorOf st.graph st.weights), true⟩ := by
  rfl

theorem wbddApplyRule4_eq (st : WBDDState) (v : ℕ) :
    wbddApplyRule4 st v =
      let vs' := st.graph.vertices.filter (fun u => decide (u ≠ v))
      ⟨⟨vs', st.graph.edges⟩, st.k, st.r, vs'.map (colorOf st.graph st.weights), true⟩ := by
  rfl

theorem wbddApplyRule5_eq (st : WBDDState) (v : ℕ) :
    wbddApplyRule5 st v =
      let u := (st.graph.vertices.filter (st.graph.adjBool v)).getD 0 0
      if colorOf st.graph st.weights v = st.r then
        if st.k = 0 then { st with ok := false }
        else
          let vs' := st.graph.vertices.filter (fun x => decide (x ≠ v) && decide (x ≠ u))
          ⟨⟨vs', st.graph.edges⟩, st.k - 1, st.r, vs'.map (colorOf st.graph st.weights), true⟩
      else
        let vs' := st.graph.vertices.filter (fun x => decide (x ≠ v))
        let ws' := vs'.map fun x =>
          if x = u then colorOf st.graph st.weights x + 1 else colorOf st.graph st.weights x
        ⟨⟨vs', st.graph.edges⟩, st.k, st.r, ws', true⟩ := by rfl

theorem wbddApplyRule6_eq (st : WBDDState) (P : List ℕ) :
    wbddApplyRule6 st P =
      let inner9 : List ℕ :=
        [P.getD 1 0, P.getD 2 0, P.getD 3 0, P.getD 4 0, P.getD 5 0,
         P.getD 6 0, P.getD 7 0, P.getD 8 0, P.getD 9 0]
      let cs : List ℕ := inner9.map (fun v => st.r - colorOf st.graph st.weights v)
      let res := shortenPath9 st.r cs
      let rep := res.1
      let Δ := res.2
      if st.k < Δ then { st with ok := false }
      else
        let m := rep.length
        let keptInner := inner9.take m
        let dropped := inner9.drop m
        let vs' := st.graph.vertices.filter (fun x => !dropped.any (fun d => decide (d = x)))
        let keptEdges := st.graph.edges.filter fun e =>
          !inner9.any (fun d => decide (d = e.1)) && !inner9.any (fun d => decide (d = e.2))
        let newEdges :=
          ((List.range (m - 1)).map fun t => (P.getD (t + 1) 0, P.getD (t + 2) 0)) ++
          [(P.getD 0 0, P.getD 1 0), (P.getD m 0, P.getD 10 0)]
        let ws' := vs'.map fun x =>
          let idx := keptInner.idxOf x
          if idx < m then st.r - rep.getD idx 0 else colorOf st.graph st.weights x
        ⟨⟨vs', keptEdges ++ newEdges⟩, st.k - Δ, st.r, ws', true⟩ := by rfl

theorem wbddReduceStepAfter2_eq (st : WBDDState) :
    wbddReduceStepAfter2 st =
      (st.graph.vertices.find? (fun v => decide (st.r < colorOf st.graph st.weights v))).elim
        ((st.graph.vertices.find? (fun v => decide (vertDeg st.graph v = 0))).elim
          ((st.graph.vertices.find? (fun v => decide (vertDeg st.graph v = 1))).elim
            ((findDeg2Path11 st.graph).elim st (fun P => wbddApplyRule6 st P))
            (fun v => wbddApplyRule5 st v))
          (fun v => wbddApplyRule4 st v))
        (fun v => wbddApplyRule3 st v) := by rfl

theorem wbddReduceStep_eq (st : WBDDState) :
    wbddReduceStep st = if st.ok then wbddReduceStepAfter2 (wbddBatchRule2 st) else st := by rfl

/-! ### Helper lemmas for filtered vertex deletion and list operations -/

private lemma filter_ne_length_lt {L : List ℕ} {v : ℕ} (hv : v ∈ L) :
    (L.filter (fun u => decide (u ≠ v))).length < L.length := by
  have hperm := List.length_eq_length_filter_add (fun u => decide (u ≠ v)) (l := L)
  have hmem : v ∈ L.filter (fun u => !decide (u ≠ v)) :=
    List.mem_filter.mpr ⟨hv, by simp⟩
  have hpos : 0 < (L.filter (fun u => !decide (u ≠ v))).length :=
    List.length_pos_of_mem hmem
  omega

private lemma filter_not_mem_length_lt {L D : List ℕ} {v : ℕ} (hv : v ∈ L) (hvD : v ∈ D) :
    (L.filter (fun x => !D.any (fun d => decide (d = x)))).length < L.length := by
  have hperm := List.length_eq_length_filter_add
    (fun x => !D.any (fun d => decide (d = x))) (l := L)
  have hmem : v ∈ L.filter (fun x => !(!D.any (fun d => decide (d = x)))) := by
    refine List.mem_filter.mpr ⟨hv, ?_⟩
    simp only [Bool.not_not, List.any_eq_true, decide_eq_true_eq]
    exact ⟨v, hvD, rfl⟩
  have hpos : 0 < (L.filter (fun x => !(!D.any (fun d => decide (d = x))))).length :=
    List.length_pos_of_mem hmem
  omega

private def filterVertsIso (G : Graph) (p : ℕ → Bool) :
    (⟨G.vertices.filter p, G.edges⟩ : Graph).induced ≃g
      G.induced.induce { u : { v // v ∈ G.vertices } | p u.1 = true } where
  toFun x := ⟨⟨x.1, (List.mem_filter.mp x.2).1⟩, (List.mem_filter.mp x.2).2⟩
  invFun y := ⟨y.1.1, List.mem_filter.mpr ⟨y.1.2, y.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma graphFEN_filter_le (G : Graph) (p : ℕ → Bool) :
    graphFEN ⟨G.vertices.filter p, G.edges⟩ ≤ graphFEN G := by
  rw [graphFEN_eq, graphFEN_eq, SimpleGraph.Iso.fesNum_eq (filterVertsIso G p)]
  exact fesNum_induce_le G.induced _

private lemma colorOf_mem_or_zero (G : Graph) (ws : List ℕ) (v : ℕ) :
    colorOf G ws v = 0 ∨ colorOf G ws v ∈ ws := by
  unfold colorOf
  by_cases hlt : G.vertices.idxOf v < ws.length
  · right; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  · left; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]

private lemma pathOpt_and_charMatrix_of_caps_eq {r ℓ : ℕ} {cs : List ℕ} {w : Fin ℓ → ℕ}
    (hw : IsValidPathWeight r ℓ w) (hcs : cs = weightToCaps r ℓ w) :
    pathOpt r (cs.length + 2) (capsToWeight r cs) = pathOpt r ℓ w ∧
    ∀ a b : Fin 3,
      charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) a b =
        charMatrix r ℓ (by have ⟨h5, _⟩ := isValidPathWeight_iff.mp hw; omega) w a b := by
  subst hcs
  have ⟨h5, _⟩ := isValidPathWeight_iff.mp hw
  have hlen : (weightToCaps r ℓ w).length + 2 = ℓ := by rw [weightToCaps_length]; omega
  let e : Fin ((weightToCaps r ℓ w).length + 2) ≃ Fin ℓ := finCongr hlen
  have hcw : ∀ i, capsToWeight r (weightToCaps r ℓ w) i = w (e i) := fun i =>
    capsToWeight_weightToCaps hw i
  have hvalid_iff : ∀ S : Finset (Fin ((weightToCaps r ℓ w).length + 2)),
      IsPathWBDDValid r ((weightToCaps r ℓ w).length + 2) (capsToWeight r (weightToCaps r ℓ w)) S ↔
        IsPathWBDDValid r ℓ w (S.map e.toEmbedding) := fun S => by
    rw [isPathWBDDValid_iff, isPathWBDDValid_iff]
    constructor
    · intro h v hv
      have hv' : e.symm v ∉ S := fun hm => hv (Finset.mem_map.mpr ⟨e.symm v, hm, by simp⟩)
      have hcard : (Finset.univ.filter fun u : Fin ℓ =>
            (pathGraph ℓ).Adj v u ∧ u ∉ S.map e.toEmbedding).card =
          (Finset.univ.filter fun u =>
            (pathGraph _).Adj (e.symm v) u ∧ u ∉ S).card := by
        refine Finset.card_bij (fun u _ => e.symm u) (fun u hu => ?_)
          (fun _ _ _ _ heq => e.symm.injective heq) (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj_iff] at hu ⊢
          exact ⟨by simpa [e] using hu.1,
            fun hm => hu.2 (Finset.mem_map.mpr ⟨e.symm u, hm, by simp⟩)⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj_iff] at hu ⊢
          refine ⟨e u, ⟨by simpa [e] using hu.1, fun hm => ?_⟩, by simp⟩
          obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp hm
          exact hu.2 ((e.injective hze) ▸ hz)
      rw [hcard]; have h1 := h (e.symm v) hv'; rw [hcw, e.apply_symm_apply] at h1; exact h1
    · intro h v hv
      have hv' : e v ∉ S.map e.toEmbedding := fun hm => by
        obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp hm
        exact hv ((e.injective hze) ▸ hz)
      have hcard : (Finset.univ.filter fun u => (pathGraph _).Adj v u ∧ u ∉ S).card =
          (Finset.univ.filter fun u : Fin ℓ =>
            (pathGraph ℓ).Adj (e v) u ∧ u ∉ S.map e.toEmbedding).card := by
        refine Finset.card_bij (fun u _ => e u) (fun u hu => ?_)
          (fun _ _ _ _ heq => e.injective heq) (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj_iff] at hu ⊢
          refine ⟨by simpa [e] using hu.1, fun hm => ?_⟩
          obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp hm
          exact hu.2 ((e.injective hze) ▸ hz)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj_iff] at hu ⊢
          exact ⟨e.symm u, ⟨by simpa [e] using hu.1,
            fun hm => hu.2 (Finset.mem_map.mpr ⟨e.symm u, hm, by simp⟩)⟩, by simp⟩
      rw [hcard, hcw]; exact h (e v) hv'
  have hleft_iff : ∀ S x, MatchesLeftBoundary _ (by omega) S x ↔
      MatchesLeftBoundary ℓ (by omega) (S.map e.toEmbedding) x := fun S x => by
    rw [matchesLeftBoundary_iff, matchesLeftBoundary_iff]
    have h0 : (⟨0, by omega⟩ : Fin ℓ) = e ⟨0, by omega⟩ := Fin.ext rfl
    have h1 : (⟨1, by omega⟩ : Fin ℓ) = e ⟨1, by omega⟩ := Fin.ext rfl
    simp [h0, h1]
  have hright_iff : ∀ S y, MatchesRightBoundary _ (by omega) S y ↔
      MatchesRightBoundary ℓ (by omega) (S.map e.toEmbedding) y := fun S y => by
    rw [matchesRightBoundary_iff, matchesRightBoundary_iff]
    have h0 : (⟨ℓ - 1, by omega⟩ : Fin ℓ) = e ⟨(weightToCaps r ℓ w).length + 2 - 1, by omega⟩ :=
      Fin.ext (by simp [e, hlen])
    have h1 : (⟨ℓ - 2, by omega⟩ : Fin ℓ) = e ⟨(weightToCaps r ℓ w).length + 2 - 2, by omega⟩ :=
      Fin.ext (by simp [e, hlen])
    simp [h0, h1]
  have hopt : pathOpt r ((weightToCaps r ℓ w).length + 2) (capsToWeight r (weightToCaps r ℓ w)) =
      pathOpt r ℓ w := by
    rw [pathOpt_eq, pathOpt_eq]
    congr 1; ext k; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, rfl⟩; exact ⟨S.map e.toEmbedding, (hvalid_iff S).mp hS, by simp⟩
    · rintro ⟨T, hT, rfl⟩
      refine ⟨T.map e.symm.toEmbedding, (hvalid_iff _).mpr ?_, by simp⟩
      simpa [Finset.map_map] using hT
  refine ⟨hopt, fun a b => ?_⟩
  rw [charMatrix_eq, charMatrix_eq, hopt, pathBoundaryMin_eq, pathBoundaryMin_eq]
  congr 2; ext m; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, h1, h2, h3, rfl⟩
    exact ⟨S.map e.toEmbedding, (hvalid_iff S).mp h1, (hleft_iff S a).mp h2,
      (hright_iff S b).mp h3, by simp⟩
  · rintro ⟨T, h1, h2, h3, rfl⟩
    have hmap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
      ext z; simp
    refine ⟨T.map e.symm.toEmbedding, (hvalid_iff _).mpr (by rwa [hmap]),
      (hleft_iff _ a).mpr (by rwa [hmap]), (hright_iff _ b).mpr (by rwa [hmap]), by simp⟩

/-! ### Invariant proofs for `wbddInit` and Rules 2–6 -/

/-- `wbddInit x` satisfies `WBDDStateInv x`. -/
theorem wbddInit_inv (x : WBDDInstance) : WBDDStateInv x (wbddInit x) := by
  unfold wbddInit
  rw [wbddStateInv_iff]
  dsimp only
  let G0 : Graph := ⟨x.graph.distinctVertices, x.graph.edges⟩
  let hiso : G0.induced ≃g x.graph.induced :=
    { toFun := fun v => ⟨v.1, Graph.mem_distinctVertices.mp v.2⟩
      invFun := fun v => ⟨v.1, Graph.mem_distinctVertices.mpr v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨rfl, Graph.nodup_distinctVertices x.graph, by simp,
    fun v hv => Graph.mem_distinctVertices.mp hv, le_rfl, fun e he => Or.inl he, ?_, le_rfl,
    ?_, ?_⟩
  · intro w hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    rcases colorOf_mem_or_zero x.graph x.weights v with h0 | hm
    · exact Or.inl h0
    · exact Or.inr (Or.inl hm)
  · rw [graphFEN_eq, graphFEN_eq]
    exact (SimpleGraph.Iso.fesNum_eq hiso).le
  · simp only [true_and]
    exact hasWBDDSolution_iso_iff hiso fun v => by
      dsimp only [hiso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      exact (colorOf_map (G := G0) v.2).symm

/-- Rule 2 batch update preserves `WBDDStateInv x` and guarantees `r ≤ deg(v) + w(v)`. -/
theorem wbddBatchRule2_inv {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) :
    WBDDStateInv x (wbddBatchRule2 st) ∧
    (wbddBatchRule2 st).ok = st.ok ∧
    (wbddBatchRule2 st).graph = st.graph ∧
    ∀ v ∈ (wbddBatchRule2 st).graph.vertices,
      (wbddBatchRule2 st).r ≤
        vertDeg (wbddBatchRule2 st).graph v +
          colorOf (wbddBatchRule2 st).graph (wbddBatchRule2 st).weights v := by
  obtain ⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, hk, hfen, hsol⟩ := hinv
  unfold wbddBatchRule2
  dsimp only
  refine ⟨⟨hr, hnd, by simp, hvsub, helen, hemem, ?_, hk, hfen, ?_⟩, rfl, rfl, ?_⟩
  · intro w hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    split_ifs with hlt
    · right; right; omega
    · rcases colorOf_mem_or_zero st.graph st.weights v with h0 | hm
      · exact Or.inl h0
      · exact hwmem _ hm
  · rw [← hsol]
    refine and_congr_right fun _ => ?_
    rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
    refine exists_congr fun S => ?_
    have hbatch := rule2_wbdd_low_weight_all (G := st.graph.induced) (r := st.r) (k := st.k)
      (w := fun v => colorOf st.graph st.weights v.1) S
    have hw_eq : (fun v : { u // u ∈ st.graph.vertices } =>
        colorOf st.graph
          (st.graph.vertices.map fun v =>
            if vertDeg st.graph v + colorOf st.graph st.weights v < st.r then
              st.r - vertDeg st.graph v
            else colorOf st.graph st.weights v) v.1) =
        (fun v : { u // u ∈ st.graph.vertices } =>
          if st.graph.induced.degree v + colorOf st.graph st.weights v.1 < st.r then
            st.r - st.graph.induced.degree v
          else colorOf st.graph st.weights v.1) := by
      funext v
      rw [colorOf_map (G := st.graph) v.2, vertDeg_eq_degree hnd v.2]
    rw [hw_eq]
    exact hbatch.symm
  · intro v hv
    rw [colorOf_map (G := st.graph) hv]
    split_ifs <;> omega

/-- Rule 3 preserves `WBDDStateInv x` and strictly decreases `wbddPotential`. -/
theorem wbddApplyRule3_inv {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) (hok : st.ok = true) {v : ℕ} (hv : v ∈ st.graph.vertices)
    (hwv : st.r < colorOf st.graph st.weights v) :
    WBDDStateInv x (wbddApplyRule3 st v) ∧
    wbddPotential (wbddApplyRule3 st v) < wbddPotential st := by
  obtain ⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, hk, hfen, hsol⟩ := hinv
  unfold wbddApplyRule3
  by_cases hk0 : st.k = 0
  · simp only [hk0, ↓reduceIte]
    refine ⟨⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, by dsimp only; omega, hfen, ?_⟩, ?_⟩
    · rw [← hsol, hk0]
      simp only [hok, true_and, Bool.false_eq_true, false_and, false_iff]
      exact rule3_wbdd_high_weight_zero (v := ⟨v, hv⟩) hwv
    · simp [wbddPotential, hok]
  · simp only [hk0, ↓reduceIte]
    have hk1 : 1 ≤ st.k := by omega
    set vs' := st.graph.vertices.filter (fun u => decide (u ≠ v))
    set G' : Graph := ⟨vs', st.graph.edges⟩
    refine ⟨⟨hr, hnd.filter _, by simp [G', vs'],
      fun u hu => hvsub u (List.mem_filter.mp hu).1, helen, hemem, ?_, by dsimp only; omega,
      (graphFEN_filter_le st.graph _).trans hfen, ?_⟩, ?_⟩
    · intro w hw
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
      rcases colorOf_mem_or_zero st.graph st.weights u with h0 | hm
      · exact Or.inl h0
      · exact hwmem _ hm
    · rw [← hsol]
      simp only [hok, true_and]
      have hrule := rule3_wbdd_high_weight (G := st.graph.induced) (r := st.r) (k := st.k)
        (w := fun u => colorOf st.graph st.weights u.1) (v := ⟨v, hv⟩) hwv hk1
      rw [hrule]
      let iso : G'.induced ≃g st.graph.induced.induce
          ({(⟨v, hv⟩ : { u // u ∈ st.graph.vertices })}ᶜ : Set _) :=
        { toFun := fun u => ⟨⟨u.1, (List.mem_filter.mp u.2).1⟩, by
            have hne : u.1 ≠ v := by simpa using (List.mem_filter.mp u.2).2
            intro heq; exact hne (congrArg Subtype.val heq)⟩
          invFun := fun u => ⟨u.1.1, List.mem_filter.mpr ⟨u.1.2, by
            simp only [decide_eq_true_eq]
            intro heq; exact u.2 (Subtype.ext heq)⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact hasWBDDSolution_iso_iff iso fun u => by
        change colorOf st.graph st.weights u.1 =
          colorOf G' (vs'.map (colorOf st.graph st.weights)) u.1
        rw [colorOf_map (G := G') u.2]
    · simp only [wbddPotential, hok, ↓reduceIte]
      dsimp only [G', vs']
      have := filter_ne_length_lt hv
      omega

/-- Rule 4 preserves `WBDDStateInv x` and strictly decreases `wbddPotential`. -/
theorem wbddApplyRule4_inv {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) (hok : st.ok = true) {v : ℕ} (hv : v ∈ st.graph.vertices)
    (hwle : colorOf st.graph st.weights v ≤ st.r) (hdeg0 : vertDeg st.graph v = 0) :
    WBDDStateInv x (wbddApplyRule4 st v) ∧
    wbddPotential (wbddApplyRule4 st v) < wbddPotential st := by
  obtain ⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, hk, hfen, hsol⟩ := hinv
  unfold wbddApplyRule4
  set vs' := st.graph.vertices.filter (fun u => decide (u ≠ v))
  set G' : Graph := ⟨vs', st.graph.edges⟩
  have hiso : st.graph.induced.neighborSet ⟨v, hv⟩ = ∅ := by
    classical
    have hd : st.graph.induced.degree ⟨v, hv⟩ = 0 := by rw [← vertDeg_eq_degree hnd hv]; exact hdeg0
    rw [← st.graph.induced.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hd
    ext u; simp only [Set.mem_empty_iff_false, iff_false]
    intro hadj
    have hm : u ∈ st.graph.induced.neighborFinset ⟨v, hv⟩ := by rwa [mem_neighborFinset]
    rw [hd] at hm; exact Finset.notMem_empty u hm
  refine ⟨⟨hr, hnd.filter _, by simp [vs'],
    fun u hu => hvsub u (List.mem_filter.mp hu).1, helen, hemem, ?_, hk,
    (graphFEN_filter_le st.graph _).trans hfen, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    rcases colorOf_mem_or_zero st.graph st.weights u with h0 | hm
    · exact Or.inl h0
    · exact hwmem _ hm
  · rw [← hsol]
    simp only [hok, true_and]
    rw [rule4_wbdd_deg_0 (G := st.graph.induced) (v := ⟨v, hv⟩) hiso hwle]
    let iso : G'.induced ≃g st.graph.induced.induce
        ({(⟨v, hv⟩ : { u // u ∈ st.graph.vertices })}ᶜ : Set _) :=
      { toFun := fun u => ⟨⟨u.1, (List.mem_filter.mp u.2).1⟩, by
          have hne : u.1 ≠ v := by simpa using (List.mem_filter.mp u.2).2
          intro heq; exact hne (congrArg Subtype.val heq)⟩
        invFun := fun u => ⟨u.1.1, List.mem_filter.mpr ⟨u.1.2, by
          simp only [decide_eq_true_eq]
          intro heq; exact u.2 (Subtype.ext heq)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact hasWBDDSolution_iso_iff iso fun u => by
      change colorOf st.graph st.weights u.1 =
        colorOf G' (vs'.map (colorOf st.graph st.weights)) u.1
      rw [colorOf_map (G := G') u.2]
  · simp only [wbddPotential, hok, ↓reduceIte]
    dsimp only [G', vs']
    have := filter_ne_length_lt hv
    omega

/-- Rule 5 preserves `WBDDStateInv x` and strictly decreases `wbddPotential`. -/
theorem wbddApplyRule5_inv {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) (hok : st.ok = true)
    (hlow : ∀ z ∈ st.graph.vertices, st.r ≤ vertDeg st.graph z + colorOf st.graph st.weights z)
    (hhigh : ∀ z ∈ st.graph.vertices, colorOf st.graph st.weights z ≤ st.r)
    {v : ℕ} (hv : v ∈ st.graph.vertices) (hdeg1 : vertDeg st.graph v = 1) :
    WBDDStateInv x (wbddApplyRule5 st v) ∧
    wbddPotential (wbddApplyRule5 st v) < wbddPotential st := by
  obtain ⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, hk, hfen, hsol⟩ := hinv
  have hflen : (st.graph.vertices.filter (st.graph.adjBool v)).length = 1 := by
    rw [← List.countP_eq_length_filter, ← vertDeg_eq]; exact hdeg1
  set u := (st.graph.vertices.filter (st.graph.adjBool v)).getD 0 0
  have hu_mem_f : u ∈ st.graph.vertices.filter (st.graph.adjBool v) := by
    dsimp only [u]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega)
  have hu_mem : u ∈ st.graph.vertices := (List.mem_filter.mp hu_mem_f).1
  have hadj_vu : st.graph.induced.Adj ⟨v, hv⟩ ⟨u, hu_mem⟩ :=
    (Graph.adjBool_eq_true_iff st.graph v u).mp (List.mem_filter.mp hu_mem_f).2
  have hnbr : st.graph.induced.neighborSet ⟨v, hv⟩ = {⟨u, hu_mem⟩} := by
    classical
    have hdeg_eq : st.graph.induced.degree ⟨v, hv⟩ = 1 := by
      rw [← vertDeg_eq_degree hnd hv]; exact hdeg1
    have hsub : ({⟨u, hu_mem⟩} : Finset _) ⊆ st.graph.induced.neighborFinset ⟨v, hv⟩ := by
      intro z hz; rw [Finset.mem_singleton.mp hz, mem_neighborFinset]; exact hadj_vu
    have hfeq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_singleton, st.graph.induced.card_neighborFinset_eq_degree, hdeg_eq])
    ext z
    change st.graph.induced.Adj ⟨v, hv⟩ z ↔ _
    rw [← mem_neighborFinset, ← hfeq]
    simp
  unfold wbddApplyRule5
  change WBDDStateInv x (if colorOf st.graph st.weights v = st.r then _ else _) ∧
    wbddPotential (if colorOf st.graph st.weights v = st.r then _ else _) < wbddPotential st
  by_cases hwr : colorOf st.graph st.weights v = st.r
  · simp only [hwr, ↓reduceIte]
    by_cases hk0 : st.k = 0
    · simp only [hk0, ↓reduceIte]
      refine ⟨⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, by dsimp only; omega, hfen, ?_⟩, ?_⟩
      · rw [← hsol, hk0]
        simp only [hok, true_and, Bool.false_eq_true, false_and, false_iff]
        exact rule5_wbdd_deg_1_eq_zero hnbr hwr
      · simp [wbddPotential, hok]
    · simp only [hk0, ↓reduceIte]
      have hk1 : 1 ≤ st.k := by omega
      set vs' := st.graph.vertices.filter (fun z => decide (z ≠ v) && decide (z ≠ u))
      set G' : Graph := ⟨vs', st.graph.edges⟩
      refine ⟨⟨hr, hnd.filter _, by simp [G', vs'],
        fun z hz => hvsub z (List.mem_filter.mp hz).1, helen, hemem, ?_, by dsimp only; omega,
        (graphFEN_filter_le st.graph _).trans hfen, ?_⟩, ?_⟩
      · intro w hw
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
        rcases colorOf_mem_or_zero st.graph st.weights z with h0 | hm
        · exact Or.inl h0
        · exact hwmem _ hm
      · rw [← hsol]
        simp only [hok, true_and]
        rw [rule5_wbdd_deg_1_eq hnbr hwr hk1]
        let iso : G'.induced ≃g st.graph.induced.induce
            ({(⟨v, hv⟩ : { z // z ∈ st.graph.vertices }), ⟨u, hu_mem⟩}ᶜ : Set _) :=
          { toFun := fun z => ⟨⟨z.1, (List.mem_filter.mp z.2).1⟩, by
              have hne : z.1 ≠ v ∧ z.1 ≠ u := by simpa using (List.mem_filter.mp z.2).2
              rintro (heq | heq)
              · exact hne.1 (congrArg Subtype.val heq)
              · exact hne.2 (congrArg Subtype.val heq)⟩
            invFun := fun z => ⟨z.1.1, List.mem_filter.mpr ⟨z.1.2, by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨fun heq => z.2 (Or.inl (Subtype.ext heq)),
                fun heq => z.2 (Or.inr (Subtype.ext heq))⟩⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact hasWBDDSolution_iso_iff iso fun z => by
          change colorOf st.graph st.weights z.1 =
            colorOf G' (vs'.map (colorOf st.graph st.weights)) z.1
          rw [colorOf_map (G := G') z.2]
      · simp only [wbddPotential, hok, ↓reduceIte]
        have hlen_le :
            vs'.length ≤ (st.graph.vertices.filter (fun z => decide (z ≠ v))).length := by
          have heq : vs' = (st.graph.vertices.filter (fun z => decide (z ≠ v))).filter
              (fun z => decide (z ≠ u)) := by
            rw [List.filter_filter]; dsimp only [vs']
            congr 1; funext z; simp [Bool.and_comm]
          rw [heq]; exact List.filter_sublist.length_le
        dsimp only [G']
        have := filter_ne_length_lt hv
        omega
  · simp only [hwr, ↓reduceIte]
    have hpred : colorOf st.graph st.weights v + 1 = st.r := by
      have h1 := hlow v hv
      have h2 := hhigh v hv
      omega
    set vs' := st.graph.vertices.filter (fun z => decide (z ≠ v))
    set G' : Graph := ⟨vs', st.graph.edges⟩
    set wFn : ℕ → ℕ := fun z =>
      if z = u then colorOf st.graph st.weights z + 1 else colorOf st.graph st.weights z
    refine ⟨⟨hr, hnd.filter _, by simp [G', vs'],
      fun z hz => hvsub z (List.mem_filter.mp hz).1, helen, hemem, ?_, hk,
      (graphFEN_filter_le st.graph _).trans hfen, ?_⟩, ?_⟩
    · intro w hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      dsimp only [wFn]
      split_ifs with hzu
      · subst hzu
        have hwu := hhigh u hu_mem
        right; right; omega
      · rcases colorOf_mem_or_zero st.graph st.weights z with h0 | hm
        · exact Or.inl h0
        · exact hwmem _ hm
    · rw [← hsol]
      simp only [hok, true_and]
      rw [rule5_wbdd_deg_1_pred hnbr hpred]
      let iso : G'.induced ≃g st.graph.induced.induce
          ({(⟨v, hv⟩ : { z // z ∈ st.graph.vertices })}ᶜ : Set _) :=
        { toFun := fun z => ⟨⟨z.1, (List.mem_filter.mp z.2).1⟩, by
            have hne : z.1 ≠ v := by simpa using (List.mem_filter.mp z.2).2
            intro heq; exact hne (congrArg Subtype.val heq)⟩
          invFun := fun z => ⟨z.1.1, List.mem_filter.mpr ⟨z.1.2, by
            simp only [decide_eq_true_eq]
            intro heq; exact z.2 (Subtype.ext heq)⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact hasWBDDSolution_iso_iff iso fun z => by
        change (if (⟨z.1, (List.mem_filter.mp z.2).1⟩ : { a // a ∈ st.graph.vertices }) =
            ⟨u, hu_mem⟩ then colorOf st.graph st.weights u + 1
            else colorOf st.graph st.weights z.1) =
          colorOf G' (vs'.map wFn) z.1
        rw [colorOf_map (G := G') z.2]
        dsimp only [wFn]
        by_cases hzu : z.1 = u
        · simp [hzu]
        · have hne : (⟨z.1, (List.mem_filter.mp z.2).1⟩ : { a // a ∈ st.graph.vertices }) ≠
              ⟨u, hu_mem⟩ := fun h => hzu (congrArg Subtype.val h)
          simp [hzu, hne]
    · simp only [wbddPotential, hok, ↓reduceIte]
      dsimp only [G', vs']
      have := filter_ne_length_lt hv
      omega

private lemma wbddApplyRule6_inv {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) (hok : st.ok = true)
    (hlow : ∀ z ∈ st.graph.vertices, st.r ≤ vertDeg st.graph z + colorOf st.graph st.weights z)
    (hhigh : ∀ z ∈ st.graph.vertices, colorOf st.graph st.weights z ≤ st.r)
    {P : List ℕ} (hvalid : isValidDeg2Path st.graph P 11 = true) :
    WBDDStateInv x (wbddApplyRule6 st P) ∧
    wbddPotential (wbddApplyRule6 st P) < wbddPotential st := by
  classical
  obtain ⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, hk, hfen, hsol⟩ := hinv
  obtain ⟨p, hp_get, hp_path⟩ := isValidDeg2Path_sound hnd (by omega) hvalid
  obtain ⟨_, hp_adj, hp_nbr⟩ := isInnerDegTwoPath_iff.mp hp_path
  set inner9 : List ℕ :=
    [P.getD 1 0, P.getD 2 0, P.getD 3 0, P.getD 4 0, P.getD 5 0,
     P.getD 6 0, P.getD 7 0, P.getD 8 0, P.getD 9 0]
  have hinner9_len : inner9.length = 9 := rfl
  have hinner9_get : ∀ t (ht : t < 9), inner9[t]'(by omega) = (p ⟨t + 1, by omega⟩).1 :=
    fun t ht => by
      rw [hp_get ⟨t + 1, by omega⟩]
      interval_cases t <;> rfl
  have hinner9_mem : ∀ v, v ∈ inner9 ↔ ∃ t : Fin 9, (p ⟨t.1 + 1, by omega⟩).1 = v := fun v => by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, by omega⟩, (hinner9_get t (by omega)).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, by omega, hinner9_get t.1 t.2⟩
  have hinner9_nd : inner9.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    have h1 := hinner9_get a.1 (by omega)
    have h2 := hinner9_get b.1 (by omega)
    rw [h1, h2] at hab
    have hinj := congrArg Fin.val (p.injective (Subtype.ext hab))
    dsimp only at hinj
    exact Fin.ext (by omega)
  set wG : { u // u ∈ st.graph.vertices } → ℕ := fun u => colorOf st.graph st.weights u.1
  set wStar : Fin 11 → ℕ := pathEndpointWeights st.r 11 wG p
  have hwStar_valid : IsValidPathWeight st.r 11 wStar := by
    refine isValidPathWeight_iff.mpr ⟨by omega, ?_, ?_, fun i h0 h1 => ?_⟩
    · simp [wStar, pathEndpointWeights_eq]
    · simp [wStar, pathEndpointWeights_eq]
    · have h0' : i.1 ≠ 0 := by omega
      have h1' : i.1 + 1 ≠ 11 := by omega
      simp only [wStar, pathEndpointWeights_eq, h0', h1', or_self, ↓reduceIte]
      have hdeg2 : vertDeg st.graph (p i).1 = 2 := by
        rw [vertDeg_eq_degree hnd (p i).2, ← st.graph.induced.card_neighborFinset_eq_degree]
        have hns := hp_nbr i h0 h1
        have hne : p ⟨i.1 - 1, by omega⟩ ≠ p ⟨i.1 + 1, h1⟩ := fun h => by
          have := congrArg Fin.val (p.injective h); dsimp only at this; omega
        have hfeq : st.graph.induced.neighborFinset (p i) =
            {p ⟨i.1 - 1, by omega⟩, p ⟨i.1 + 1, h1⟩} := by
          ext z; rw [mem_neighborFinset]; change z ∈ st.graph.induced.neighborSet (p i) ↔ _
          rw [hns]; simp
        rw [hfeq, Finset.card_pair hne]
      have hl := hlow (p i).1 (p i).2
      have hh := hhigh (p i).1 (p i).2
      dsimp only [wG]
      omega
  set cs : List ℕ := inner9.map (fun v => st.r - colorOf st.graph st.weights v)
  have hcs_eq : cs = weightToCaps st.r 11 wStar := by
    apply List.ext_getElem (by simp [cs, weightToCaps_length, hinner9_len])
    intro t ht _
    simp only [cs, List.getElem_map]
    have ht9 : t < 9 := by simp [cs, hinner9_len] at ht; omega
    rw [hinner9_get t ht9]
    have hwt : (weightToCaps st.r 11 wStar)[t]'(by rw [weightToCaps_length]; omega) =
        st.r - wStar ⟨t + 1, by omega⟩ := by
      have hlen_w : (weightToCaps st.r 11 wStar).length = 9 := weightToCaps_length st.r 11 wStar
      have hget := capsToWeight_weightToCaps hwStar_valid ⟨t + 1, by omega⟩
      have hci := capsToWeight_inner st.r (weightToCaps st.r 11 wStar) t (by omega)
      rw [hci] at hget
      have hle := weightToCaps_le hwStar_valid _
        (List.getElem_mem (show t < (weightToCaps st.r 11 wStar).length by omega))
      have ⟨_, _, _, hinner⟩ := isValidPathWeight_iff.mp hwStar_valid
      have hw_le := (hinner ⟨t + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
      dsimp only at hget
      omega
    rw [hwt]
    simp [wStar, pathEndpointWeights_eq, wG, show t + 1 + 1 ≠ 11 by omega]
  have hcs_len : cs.length = 9 := by simp [cs, hinner9_len]
  have hcs_cap : ∀ c ∈ cs, c ≤ min 2 st.r := by
    rw [hcs_eq]; exact weightToCaps_le hwStar_valid
  obtain ⟨hrep3, hrep8, hrep_cap, hopt_eq, hmat_eq⟩ := shortenPath9_spec hcs_len hcs_cap
  set res := shortenPath9 st.r cs
  set rep := res.1
  set Δ := res.2
  have hw'_valid : IsValidPathWeight st.r (rep.length + 2) (capsToWeight st.r rep) :=
    capsToWeight_isValid hrep3 hrep_cap
  obtain ⟨hopt_cs_eq, hmat_cs_eq⟩ := pathOpt_and_charMatrix_of_caps_eq hwStar_valid hcs_eq
  have hopt_le : pathOpt st.r (rep.length + 2) (capsToWeight st.r rep) ≤ pathOpt st.r 11 wStar := by
    omega
  have hΔ_eq :
      Δ = pathOpt st.r 11 wStar - pathOpt st.r (rep.length + 2) (capsToWeight st.r rep) := by omega
  have hM_eq : charMatrix st.r (rep.length + 2) (by omega) (capsToWeight st.r rep) =
      charMatrix st.r 11 (by omega) wStar := by
    funext a b; exact (hmat_eq a b).trans (hmat_cs_eq a b)
  have hlemma20 := lemma_wbdd_path (G := st.graph.induced) (r := st.r) (k := st.k)
    (ℓ := 11) (ℓ' := rep.length + 2) (w := wG) (p := p) hp_path (by omega) hw'_valid hopt_le hM_eq
  dsimp only at hlemma20
  rw [← hΔ_eq] at hlemma20
  unfold wbddApplyRule6
  change WBDDStateInv x (if st.k < Δ then { st with ok := false } else _) ∧
    wbddPotential (if st.k < Δ then { st with ok := false } else _) < wbddPotential st
  by_cases hlt : st.k < Δ
  · simp only [hlt, ↓reduceIte]
    refine ⟨⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, hk, hfen, ?_⟩, ?_⟩
    · rw [← hsol]
      simp only [hok, true_and, Bool.false_eq_true, false_and, false_iff]
      exact hlemma20.1 hlt
    · simp [wbddPotential, hok]
  · simp only [hlt, ↓reduceIte]
    have hΔle : Δ ≤ st.k := by omega
    set m := rep.length
    set keptInner := inner9.take m
    set dropped := inner9.drop m
    set vs' := st.graph.vertices.filter (fun z => !dropped.any (fun d => decide (d = z)))
    set keptEdges := st.graph.edges.filter fun e =>
      !inner9.any (fun d => decide (d = e.1)) && !inner9.any (fun d => decide (d = e.2))
    set newEdges :=
      ((List.range (m - 1)).map fun t => (P.getD (t + 1) 0, P.getD (t + 2) 0)) ++
      [(P.getD 0 0, P.getD 1 0), (P.getD m 0, P.getD 10 0)]
    set G' : Graph := ⟨vs', keptEdges ++ newEdges⟩
    set wFn : ℕ → ℕ := fun z =>
      let idx := keptInner.idxOf z
      if idx < m then st.r - rep.getD idx 0 else colorOf st.graph st.weights z
    have hkeptInner_len : keptInner.length = m := by simp [keptInner, hinner9_len]; omega
    have hkeptInner_nd : keptInner.Nodup := hinner9_nd.take
    have hkeptInner_mem : ∀ v, v ∈ keptInner ↔ ∃ t : Fin m, (p ⟨t.1 + 1, by omega⟩).1 = v := by
      intro v; rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have htm : t < m := by omega
        refine ⟨⟨t, htm⟩, ?_⟩
        simp only [keptInner, List.getElem_take]
        exact (hinner9_get t (by omega)).symm
      · rintro ⟨t, rfl⟩
        refine ⟨t.1, by omega, ?_⟩
        simp only [keptInner, List.getElem_take]
        exact hinner9_get t.1 (by omega)
    have hdropped_mem : ∀ v, v ∈ dropped ↔
        ∃ t : Fin 9, m ≤ t.1 ∧ (p ⟨t.1 + 1, by omega⟩).1 = v := fun v => by
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hlen_d : dropped.length = 9 - m := by simp [dropped, hinner9_len]
        have hjm : m + j < 9 := by omega
        refine ⟨⟨m + j, hjm⟩, by dsimp only; omega, ?_⟩
        simp only [dropped, List.getElem_drop]
        exact (hinner9_get (m + j) hjm).symm
      · rintro ⟨t, htm, rfl⟩
        have hlen_d : dropped.length = 9 - m := by simp [dropped, hinner9_len]
        refine ⟨t.1 - m, by omega, ?_⟩
        simp only [dropped, List.getElem_drop]
        have hidx : m + (t.1 - m) = t.1 := by omega
        simp only [hidx]
        exact hinner9_get t.1 t.2
    have hvs'_mem : ∀ v, v ∈ vs' ↔ v ∈ st.graph.vertices ∧ v ∉ dropped := fun v => by
      simp only [vs', List.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact and_congr_right fun _ =>
        ⟨fun h hm => h v hm rfl, fun h d hd hdv => h (hdv ▸ hd)⟩
    have hv9_in_drop : (p ⟨9, by omega⟩).1 ∈ dropped :=
      (hdropped_mem _).mpr ⟨⟨8, by omega⟩, by dsimp only; omega, rfl⟩
    -- Edge length bound: at least 10 edges dropped, `m + 1 ≤ 9` edges added.
    have hedges_le : (keptEdges ++ newEdges).length ≤ st.graph.edges.length := by
      set pred : ℕ × ℕ → Bool := fun e =>
        !inner9.any (fun d => decide (d = e.1)) && !inner9.any (fun d => decide (d = e.2))
      have hsplit := List.length_eq_length_filter_add pred (l := st.graph.edges)
      have hdrop_ge : 10 ≤ (st.graph.edges.filter (fun e => !pred e)).length := by
        have hex_edge : ∀ t : Fin 10, ∃ e ∈ st.graph.edges,
            (e = ((p ⟨t.1, by omega⟩).1, (p ⟨t.1 + 1, by omega⟩).1) ∨
             e = ((p ⟨t.1 + 1, by omega⟩).1, (p ⟨t.1, by omega⟩).1)) := fun t => by
          have hadj := hp_adj ⟨t.1, by omega⟩ (by dsimp only; omega)
          rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
          rcases hadj.2 with h1 | h2
          · exact ⟨_, h1, Or.inl rfl⟩
          · exact ⟨_, h2, Or.inr rfl⟩
        let chosen : Fin 10 → ℕ × ℕ := fun t => Classical.choose (hex_edge t)
        have hchosen_spec : ∀ t, chosen t ∈ st.graph.edges ∧
            (chosen t = ((p ⟨t.1, by omega⟩).1, (p ⟨t.1 + 1, by omega⟩).1) ∨
             chosen t = ((p ⟨t.1 + 1, by omega⟩).1, (p ⟨t.1, by omega⟩).1)) := fun t =>
          Classical.choose_spec (hex_edge t)
        have hinj : Function.Injective chosen := fun a b hab => by
          have hsym : ∀ t : Fin 10,
              s((chosen t).1, (chosen t).2) =
                s((p ⟨t.1, by omega⟩).1, (p ⟨t.1 + 1, by omega⟩).1) := fun t => by
            rcases (hchosen_spec t).2 with h | h <;> rw [h]
            exact Sym2.eq_swap
          have heq :=
            (hsym a).symm.trans ((congrArg (fun e : ℕ × ℕ => s(e.1, e.2)) hab).trans (hsym b))
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hv := congrArg Fin.val (p.injective (Subtype.ext h1)); dsimp only at hv
            exact Fin.ext hv
          · have hv1 := congrArg Fin.val (p.injective (Subtype.ext h1)); dsimp only at hv1
            have hv2 := congrArg Fin.val (p.injective (Subtype.ext h2)); dsimp only at hv2
            omega
        have hsub :
            (Finset.univ.image chosen) ⊆ (st.graph.edges.filter (fun e => !pred e)).toFinset := by
          intro e he
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨(hchosen_spec t).1, ?_⟩
          have htouch : (chosen t).1 ∈ inner9 ∨ (chosen t).2 ∈ inner9 := by
            by_cases ht0 : t.1 = 0
            · have hp1 : (p ⟨t.1 + 1, by omega⟩).1 ∈ inner9 :=
                (hinner9_mem _).mpr ⟨⟨0, by omega⟩,
                  congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))⟩
              rcases (hchosen_spec t).2 with h | h <;> rw [h]
              · exact Or.inr hp1
              · exact Or.inl hp1
            · have hpt : (p ⟨t.1, by omega⟩).1 ∈ inner9 :=
                (hinner9_mem _).mpr ⟨⟨t.1 - 1, by omega⟩,
                  congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))⟩
              rcases (hchosen_spec t).2 with h | h <;> rw [h]
              · exact Or.inl hpt
              · exact Or.inr hpt
          simp only [pred, Bool.not_and, Bool.not_not, Bool.or_eq_true, List.any_eq_true,
            decide_eq_true_eq]
          rcases htouch with h1 | h2
          · left; exact ⟨_, h1, rfl⟩
          · right; exact ⟨_, h2, rfl⟩
        calc 10 = (Finset.univ : Finset (Fin 10)).card := by simp
          _ = (Finset.univ.image chosen).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (st.graph.edges.filter (fun e => !pred e)).toFinset.card := Finset.card_le_card hsub
          _ ≤ (st.graph.edges.filter (fun e => !pred e)).length := List.toFinset_card_le _
      have hnew_len : newEdges.length = m + 1 := by simp [newEdges]; omega
      have hkept_eq : keptEdges = st.graph.edges.filter pred := rfl
      rw [List.length_append, hkept_eq]
      omega
    -- Every edge in `G'.edges` satisfies the edge-origin invariant.
    have hemem' : ∀ e ∈ G'.edges,
        e ∈ x.graph.edges ∨ (e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices) := by
      intro e he
      rw [List.mem_append] at he
      rcases he with hk_e | hn_e
      · exact hemem e (List.mem_filter.mp hk_e).1
      · right
        have hPmem : ∀ i (hi : i < 11), P.getD i 0 ∈ x.graph.vertices := fun i hi => by
          rw [← hp_get ⟨i, hi⟩]; exact hvsub _ (p ⟨i, hi⟩).2
        simp only [newEdges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hn_e
        rcases hn_e with ⟨t, ht, rfl⟩ | rfl | rfl
        · exact ⟨hPmem (t + 1) (by omega), hPmem (t + 2) (by omega)⟩
        · exact ⟨hPmem 0 (by omega), hPmem 1 (by omega)⟩
        · exact ⟨hPmem m (by omega), hPmem 10 (by omega)⟩
    -- Build graph isomorphism `G'.induced ≃g pathReplaceGraph st.graph.induced 11 (m + 2) _ _ p`.
    have hnot_inner_iff : ∀ u : { v // v ∈ st.graph.vertices },
        u ∉ pathInnerSet 11 p ↔ u.1 ∉ inner9 := fun u => by
      rw [mem_pathInnerSet_iff, hinner9_mem]
      constructor
      · rintro h ⟨t, ht⟩
        exact h ⟨⟨t.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, Subtype.ext ht⟩
      · rintro h ⟨i, hi0, hi1, rfl⟩
        exact h ⟨⟨i.1 - 1, by omega⟩, congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))⟩
    have hkept_adj_iff : ∀ a b : ℕ, a ∉ inner9 → b ∉ inner9 →
        ((a, b) ∈ keptEdges ↔ (a, b) ∈ st.graph.edges) := fun a b ha hb => by
      simp only [keptEdges, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false, decide_eq_true_eq, and_iff_left_iff_imp]
      intro _
      exact ⟨fun d hd hda => ha (hda ▸ hd), fun d hd hdb => hb (hdb ▸ hd)⟩
    have hnew_mem_iff : ∀ a b : ℕ, (a, b) ∈ newEdges ↔
        (∃ t : Fin (m - 1), a = (p ⟨t.1 + 1, by omega⟩).1 ∧ b = (p ⟨t.1 + 2, by omega⟩).1) ∨
        (a = (p ⟨0, by omega⟩).1 ∧ b = (p ⟨1, by omega⟩).1) ∨
        (a = (p ⟨m, by omega⟩).1 ∧ b = (p ⟨10, by omega⟩).1) := fun a b => by
      simp only [newEdges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · rintro (⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨⟨t, ht⟩, by rw [← h1, hp_get ⟨t + 1, by omega⟩],
            by rw [← h2, hp_get ⟨t + 2, by omega⟩]⟩
        · right; left; exact ⟨by rw [h1, hp_get ⟨0, by omega⟩], by rw [h2, hp_get ⟨1, by omega⟩]⟩
        · right; right; exact ⟨by rw [h1, hp_get ⟨m, by omega⟩], by rw [h2, hp_get ⟨10, by omega⟩]⟩
      · rintro (⟨t, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; exact ⟨t.1, t.2, (hp_get ⟨t.1 + 1, by omega⟩).symm,
            (hp_get ⟨t.1 + 2, by omega⟩).symm⟩
        · right; left; exact ⟨hp_get ⟨0, by omega⟩, hp_get ⟨1, by omega⟩⟩
        · right; right; exact ⟨hp_get ⟨m, by omega⟩, hp_get ⟨10, by omega⟩⟩
    have hdisj_in_out : ∀ (a b : ℕ), a ∉ inner9 → b ∉ inner9 → (a, b) ∉ newEdges := by
      intro a b ha hb h
      rcases (hnew_mem_iff a b).mp h with ⟨t, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha ((hinner9_mem _).mpr ⟨⟨t.1, by omega⟩, rfl⟩)
      · exact hb ((hinner9_mem _).mpr ⟨⟨0, by omega⟩, rfl⟩)
      · exact ha ((hinner9_mem _).mpr ⟨⟨m - 1, by omega⟩,
          congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))⟩)
    let toF : { v // v ∈ G'.vertices } →
        { v : { u // u ∈ st.graph.vertices } // v ∉ pathInnerSet 11 p } ⊕ Fin (m + 2 - 2) :=
      fun u =>
      if hki : u.1 ∈ keptInner then
        Sum.inr ⟨keptInner.idxOf u.1, by have := List.idxOf_lt_length_iff.mpr hki; omega⟩
      else
        Sum.inl ⟨⟨u.1, (hvs'_mem u.1).mp u.2 |>.1⟩, (hnot_inner_iff _).mpr fun hin => by
          obtain ⟨t, ht⟩ := (hinner9_mem _).mp hin
          by_cases htm : t.1 < m
          · exact hki ((hkeptInner_mem _).mpr ⟨⟨t.1, htm⟩, ht⟩)
          · exact ((hvs'_mem u.1).mp u.2).2 ((hdropped_mem _).mpr ⟨t, by omega, ht⟩)⟩
    let invF : ({ v : { u // u ∈ st.graph.vertices } // v ∉ pathInnerSet 11 p } ⊕ Fin (m + 2 - 2)) →
        { v // v ∈ G'.vertices } := fun z =>
      match z with
      | Sum.inl u => ⟨u.1.1, (hvs'_mem _).mpr ⟨u.1.2, fun hdrop => by
          obtain ⟨t, _, ht⟩ := (hdropped_mem _).mp hdrop
          exact ((hnot_inner_iff u.1).mp u.2) ((hinner9_mem _).mpr ⟨t, ht⟩)⟩⟩
      | Sum.inr i => ⟨(p ⟨i.1 + 1, by omega⟩).1, (hvs'_mem _).mpr
          ⟨(p ⟨i.1 + 1, by omega⟩).2, fun hdrop => by
            obtain ⟨t, htm, ht⟩ := (hdropped_mem _).mp hdrop
            have hv := congrArg Fin.val (p.injective (Subtype.ext ht)); dsimp only at hv; omega⟩⟩
    have hleft : ∀ u, invF (toF u) = u := fun u => by
      dsimp only [toF, invF]
      by_cases hki : u.1 ∈ keptInner
      · simp only [hki, ↓reduceDIte]
        apply Subtype.ext; dsimp only
        have hlt : keptInner.idxOf u.1 < m := by
          have := List.idxOf_lt_length_iff.mpr hki; omega
        have h1 := hinner9_get (keptInner.idxOf u.1) (by omega)
        rw [← h1]
        have h2 : keptInner[keptInner.idxOf u.1]'(by omega) =
            inner9[keptInner.idxOf u.1]'(by omega) := List.getElem_take
        rw [← h2, List.getElem_idxOf]
      · simp [hki]
    have hright : ∀ z, toF (invF z) = z := fun z => by
      cases z with
      | inl u =>
        dsimp only [toF, invF]
        have hnotki : u.1.1 ∉ keptInner := fun hki => by
          obtain ⟨t, ht⟩ := (hkeptInner_mem _).mp hki
          exact ((hnot_inner_iff u.1).mp u.2) ((hinner9_mem _).mpr ⟨⟨t.1, by omega⟩, ht⟩)
        simp [hnotki]
      | inr i =>
        dsimp only [toF, invF]
        have hki : (p ⟨i.1 + 1, by omega⟩).1 ∈ keptInner :=
          (hkeptInner_mem _).mpr ⟨⟨i.1, by omega⟩, rfl⟩
        simp only [hki, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only
        have hi_lt : i.1 < keptInner.length := by omega
        have hget : keptInner[i.1]'hi_lt = (p ⟨i.1 + 1, by omega⟩).1 := by
          simp only [keptInner, List.getElem_take]
          exact hinner9_get i.1 (by omega)
        rw [← hget]
        exact hkeptInner_nd.idxOf_getElem i.1 hi_lt
    have hinv_adj : ∀ z₁ z₂,
        G'.induced.Adj (invF z₁) (invF z₂) ↔
        (pathReplaceGraph st.graph.induced 11 (m + 2) hp_path.five_le (by omega) p).Adj z₁ z₂ := by
      intro z₁ z₂
      cases z₁ with
      | inl u =>
        cases z₂ with
        | inl v =>
          rw [pathReplaceGraph_adj_inl_inl, Graph.induced_adj, Graph.induced_adj,
            Graph.toSimpleGraph_adj, Graph.toSimpleGraph_adj]
          have hu_out := (hnot_inner_iff u.1).mp u.2
          have hv_out := (hnot_inner_iff v.1).mp v.2
          simp only [invF, G', List.mem_append, hkept_adj_iff _ _ hu_out hv_out,
            hkept_adj_iff _ _ hv_out hu_out, hdisj_in_out _ _ hu_out hv_out,
            hdisj_in_out _ _ hv_out hu_out, or_false]
        | inr j =>
          rw [pathReplaceGraph_adj_inl_inr, Graph.induced_adj, Graph.toSimpleGraph_adj]
          have hu_out := (hnot_inner_iff u.1).mp u.2
          have hj_in : (p ⟨j.1 + 1, by omega⟩).1 ∈ inner9 :=
            (hinner9_mem _).mpr ⟨⟨j.1, by omega⟩, rfl⟩
          have hnk1 : (u.1.1, (p ⟨j.1 + 1, by omega⟩).1) ∉ keptEdges := fun h => by
            have h2 := (List.mem_filter.mp h).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
              decide_eq_true_eq] at h2
            exact h2.2 _ hj_in rfl
          have hnk2 : ((p ⟨j.1 + 1, by omega⟩).1, u.1.1) ∉ keptEdges := fun h => by
            have h2 := (List.mem_filter.mp h).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
              decide_eq_true_eq] at h2
            exact h2.1 _ hj_in rfl
          simp only [invF, G', List.mem_append, hnk1, hnk2, false_or, hnew_mem_iff]
          constructor
          · rintro ⟨_, (⟨t, ht1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩) | (⟨t, _, ht2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩)⟩
            · exact (hu_out (ht1 ▸ (hinner9_mem _).mpr ⟨⟨t.1, by omega⟩, rfl⟩)).elim
            · left; refine ⟨Subtype.ext h1, ?_⟩
              have hv := congrArg Fin.val (p.injective (Subtype.ext h2)); dsimp only at hv; omega
            · exact (hu_out (h1 ▸ (hinner9_mem _).mpr ⟨⟨m - 1, by omega⟩,
                congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))⟩)).elim
            · exact (hu_out (ht2 ▸ (hinner9_mem _).mpr ⟨⟨t.1 + 1, by omega⟩, rfl⟩)).elim
            · exact (hu_out (h2 ▸ (hinner9_mem _).mpr ⟨⟨0, by omega⟩, rfl⟩)).elim
            · right; refine ⟨Subtype.ext h2, ?_⟩
              have hv := congrArg Fin.val (p.injective (Subtype.ext h1)); dsimp only at hv; omega
          · rintro (⟨hu0, hj0⟩ | ⟨hu10, hjm⟩)
            · refine ⟨fun h => hu_out (h ▸ hj_in),
                Or.inl (Or.inr (Or.inl ⟨congrArg Subtype.val hu0, ?_⟩))⟩
              exact congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))
            · refine ⟨fun h => hu_out (h ▸ hj_in),
                Or.inr (Or.inr (Or.inr ⟨?_, congrArg Subtype.val hu10⟩))⟩
              exact congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))
      | inr i =>
        cases z₂ with
        | inl v =>
          rw [pathReplaceGraph_adj_inr_inl, Graph.induced_adj, Graph.toSimpleGraph_adj]
          have hv_out := (hnot_inner_iff v.1).mp v.2
          have hi_in : (p ⟨i.1 + 1, by omega⟩).1 ∈ inner9 :=
            (hinner9_mem _).mpr ⟨⟨i.1, by omega⟩, rfl⟩
          have hnk1 : ((p ⟨i.1 + 1, by omega⟩).1, v.1.1) ∉ keptEdges := fun h => by
            have h2 := (List.mem_filter.mp h).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
              decide_eq_true_eq] at h2
            exact h2.1 _ hi_in rfl
          have hnk2 : (v.1.1, (p ⟨i.1 + 1, by omega⟩).1) ∉ keptEdges := fun h => by
            have h2 := (List.mem_filter.mp h).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
              decide_eq_true_eq] at h2
            exact h2.2 _ hi_in rfl
          simp only [invF, G', List.mem_append, hnk1, hnk2, false_or, hnew_mem_iff]
          constructor
          · rintro ⟨_, (⟨t, _, ht2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩) | (⟨t, ht1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩)⟩
            · exact (hv_out (ht2 ▸ (hinner9_mem _).mpr ⟨⟨t.1 + 1, by omega⟩, rfl⟩)).elim
            · exact (hv_out (h2 ▸ (hinner9_mem _).mpr ⟨⟨0, by omega⟩, rfl⟩)).elim
            · right; refine ⟨Subtype.ext h2, ?_⟩
              have hv := congrArg Fin.val (p.injective (Subtype.ext h1)); dsimp only at hv; omega
            · exact (hv_out (ht1 ▸ (hinner9_mem _).mpr ⟨⟨t.1, by omega⟩, rfl⟩)).elim
            · left; refine ⟨Subtype.ext h1, ?_⟩
              have hv := congrArg Fin.val (p.injective (Subtype.ext h2)); dsimp only at hv; omega
            · exact (hv_out (h1 ▸ (hinner9_mem _).mpr ⟨⟨m - 1, by omega⟩,
                congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))⟩)).elim
          · rintro (⟨hv0, hi0⟩ | ⟨hv10, him⟩)
            · refine ⟨fun h => hv_out (h.symm ▸ hi_in),
                Or.inr (Or.inr (Or.inl ⟨congrArg Subtype.val hv0, ?_⟩))⟩
              exact congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))
            · refine ⟨fun h => hv_out (h.symm ▸ hi_in),
                Or.inl (Or.inr (Or.inr ⟨?_, congrArg Subtype.val hv10⟩))⟩
              exact congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))
        | inr j =>
          rw [pathReplaceGraph_adj_inr_inr, Graph.induced_adj, Graph.toSimpleGraph_adj]
          have hi_in : (p ⟨i.1 + 1, by omega⟩).1 ∈ inner9 :=
            (hinner9_mem _).mpr ⟨⟨i.1, by omega⟩, rfl⟩
          have hnk1 : ((p ⟨i.1 + 1, by omega⟩).1, (p ⟨j.1 + 1, by omega⟩).1) ∉ keptEdges :=
            fun h => by
              have h2 := (List.mem_filter.mp h).2
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                decide_eq_true_eq] at h2
              exact h2.1 _ hi_in rfl
          have hnk2 : ((p ⟨j.1 + 1, by omega⟩).1, (p ⟨i.1 + 1, by omega⟩).1) ∉ keptEdges :=
            fun h => by
              have h2 := (List.mem_filter.mp h).2
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                decide_eq_true_eq] at h2
              exact h2.2 _ hi_in rfl
          simp only [invF, G', List.mem_append, hnk1, hnk2, false_or, hnew_mem_iff]
          constructor
          · rintro ⟨_, (⟨t, h1, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) | (⟨t, h1, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)⟩
            · have hv1 := congrArg Fin.val (p.injective (Subtype.ext h1)); dsimp only at hv1
              have hv2 := congrArg Fin.val (p.injective (Subtype.ext h2)); dsimp only at hv2
              left; omega
            · have hv := congrArg Fin.val (p.injective (Subtype.ext h1)); dsimp only at hv; omega
            · have hv := congrArg Fin.val (p.injective (Subtype.ext h2)); dsimp only at hv; omega
            · have hv1 := congrArg Fin.val (p.injective (Subtype.ext h1)); dsimp only at hv1
              have hv2 := congrArg Fin.val (p.injective (Subtype.ext h2)); dsimp only at hv2
              right; omega
            · have hv := congrArg Fin.val (p.injective (Subtype.ext h1)); dsimp only at hv; omega
            · have hv := congrArg Fin.val (p.injective (Subtype.ext h2)); dsimp only at hv; omega
          · rintro (hij | hji)
            · refine ⟨fun h => by
                  have hv := congrArg Fin.val (p.injective (Subtype.ext h))
                  dsimp only at hv; omega,
                Or.inl (Or.inl ⟨⟨i.1, by omega⟩, rfl,
                  congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))⟩)⟩
            · refine ⟨fun h => by
                  have hv := congrArg Fin.val (p.injective (Subtype.ext h))
                  dsimp only at hv; omega,
                Or.inr (Or.inl ⟨⟨j.1, by omega⟩, rfl,
                  congrArg (fun k => (p k).1) (Fin.ext (by dsimp only; omega))⟩)⟩
    let iso : G'.induced ≃g
        pathReplaceGraph st.graph.induced 11 (m + 2) hp_path.five_le (by omega) p :=
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := hright
        map_rel_iff' := fun {a b} => by
          have h := hinv_adj (toF a) (toF b)
          rw [hleft a, hleft b] at h
          exact h.symm }
    refine ⟨⟨hr, hnd.filter _, by simp [G', vs'],
      fun z hz => hvsub z (List.mem_filter.mp hz).1, hedges_le.trans helen, hemem', ?_,
      by dsimp only; omega, ?_, ?_⟩, ?_⟩
    · intro w hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      dsimp only [wFn]
      split_ifs
      · right; right; omega
      · rcases colorOf_mem_or_zero st.graph st.weights z with h0 | hm
        · exact Or.inl h0
        · exact hwmem _ hm
    · rw [graphFEN_eq, SimpleGraph.Iso.fesNum_eq iso,
        fesNum_pathReplaceGraph_eq hp_path (by omega), ← graphFEN_eq]
      exact hfen
    · rw [← hsol]
      simp only [hok, true_and]
      rw [hlemma20.2 hΔle]
      exact hasWBDDSolution_iso_iff iso fun u => by
        change pathReplaceWeight wG 11 (m + 2) p (capsToWeight st.r rep) (iso u) =
          colorOf G' (vs'.map wFn) u.1
        rw [colorOf_map (G := G') u.2]
        dsimp only [iso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, toF, wFn]
        by_cases hki : u.1 ∈ keptInner
        · have hlt : keptInner.idxOf u.1 < m := by
            have := List.idxOf_lt_length_iff.mpr hki; omega
          simp only [hki, ↓reduceDIte, pathReplaceWeight_inr, hlt, ↓reduceIte]
          rw [capsToWeight_inner st.r rep (keptInner.idxOf u.1) hlt,
            List.getD_eq_getElem rep 0 hlt]
        · have hge : ¬ (keptInner.idxOf u.1 < m) := fun hlt =>
            hki (List.idxOf_lt_length_iff.mp (by omega))
          simp only [hki, ↓reduceDIte, pathReplaceWeight_inl, hge, ↓reduceIte, wG]
    · simp only [wbddPotential, hok, ↓reduceIte]
      dsimp only [G']
      have hdrop_lt : vs'.length < st.graph.vertices.length :=
        filter_not_mem_length_lt (p ⟨9, by omega⟩).2 hv9_in_drop
      omega

/-- `wbddReduceStep` preserves `WBDDStateInv x`. -/
theorem wbddReduceStep_inv {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) : WBDDStateInv x (wbddReduceStep st) := by
  unfold wbddReduceStep
  by_cases hok : st.ok = true
  · simp only [hok, ↓reduceIte]
    obtain ⟨hinv2, hok2, _, hlow2⟩ := wbddBatchRule2_inv hinv
    set st2 := wbddBatchRule2 st
    have hok2' : st2.ok = true := hok2.trans hok
    unfold wbddReduceStepAfter2
    cases hf3 : st2.graph.vertices.find? (fun v => decide (st2.r < colorOf st2.graph st2.weights v))
    with
    | some v =>
      dsimp only [Option.elim]
      have hmv := List.mem_of_find?_eq_some hf3
      have hgv : st2.r < colorOf st2.graph st2.weights v := by
        simpa using List.find?_some hf3
      exact (wbddApplyRule3_inv hinv2 hok2' hmv hgv).1
    | none =>
      dsimp only [Option.elim]
      have hhigh2 : ∀ z ∈ st2.graph.vertices,
          colorOf st2.graph st2.weights z ≤ st2.r := fun z hz => by
        have := List.find?_eq_none.mp hf3 z hz
        simp only [decide_eq_true_eq, not_lt] at this; exact this
      cases hf4 : st2.graph.vertices.find? (fun v => decide (vertDeg st2.graph v = 0)) with
      | some v =>
        dsimp only [Option.elim]
        have hmv := List.mem_of_find?_eq_some hf4
        have hd0 : vertDeg st2.graph v = 0 := by simpa using List.find?_some hf4
        exact (wbddApplyRule4_inv hinv2 hok2' hmv (hhigh2 v hmv) hd0).1
      | none =>
        dsimp only [Option.elim]
        cases hf5 : st2.graph.vertices.find? (fun v => decide (vertDeg st2.graph v = 1)) with
        | some v =>
          dsimp only [Option.elim]
          have hmv := List.mem_of_find?_eq_some hf5
          have hd1 : vertDeg st2.graph v = 1 := by simpa using List.find?_some hf5
          exact (wbddApplyRule5_inv hinv2 hok2' hlow2 hhigh2 hmv hd1).1
        | none =>
          dsimp only [Option.elim]
          cases hf6 : findDeg2Path11 st2.graph with
          | some P =>
            dsimp only [Option.elim]
            exact (wbddApplyRule6_inv hinv2 hok2' hlow2 hhigh2 (findDeg2Path11_some_valid hf6)).1
          | none =>
            dsimp only [Option.elim]
            exact hinv2
  · simp only [hok]; exact hinv

/-- Every step of `wbddReduceStep` either produces a `WBDDReduced` state or strictly decreases
`wbddPotential`. -/
theorem wbddReduceStep_progress {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) :
    WBDDReduced (wbddReduceStep st) ∨ wbddPotential (wbddReduceStep st) < wbddPotential st := by
  unfold wbddReduceStep
  by_cases hok : st.ok = true
  · simp only [hok, ↓reduceIte]
    obtain ⟨hinv2, hok2, hg2, hlow2⟩ := wbddBatchRule2_inv hinv
    set st2 := wbddBatchRule2 st
    have hok2' : st2.ok = true := hok2.trans hok
    have hpot2 : wbddPotential st2 = wbddPotential st := by simp [wbddPotential, hok2, hg2]
    unfold wbddReduceStepAfter2
    cases hf3 : st2.graph.vertices.find? (fun v => decide (st2.r < colorOf st2.graph st2.weights v))
    with
    | some v =>
      dsimp only [Option.elim]
      right; rw [← hpot2]
      exact (wbddApplyRule3_inv hinv2 hok2' (List.mem_of_find?_eq_some hf3)
        (by simpa using List.find?_some hf3)).2
    | none =>
      dsimp only [Option.elim]
      have hhigh2 : ∀ z ∈ st2.graph.vertices,
          colorOf st2.graph st2.weights z ≤ st2.r := fun z hz => by
        have := List.find?_eq_none.mp hf3 z hz
        simp only [decide_eq_true_eq, not_lt] at this; exact this
      cases hf4 : st2.graph.vertices.find? (fun v => decide (vertDeg st2.graph v = 0)) with
      | some v =>
        dsimp only [Option.elim]
        right; rw [← hpot2]
        have hmv := List.mem_of_find?_eq_some hf4
        exact (wbddApplyRule4_inv hinv2 hok2' hmv (hhigh2 v hmv)
          (by simpa using List.find?_some hf4)).2
      | none =>
        dsimp only [Option.elim]
        have hne0 : ∀ z ∈ st2.graph.vertices, vertDeg st2.graph z ≠ 0 := fun z hz => by
          have := List.find?_eq_none.mp hf4 z hz
          simpa using this
        cases hf5 : st2.graph.vertices.find? (fun v => decide (vertDeg st2.graph v = 1)) with
        | some v =>
          dsimp only [Option.elim]
          right; rw [← hpot2]
          exact (wbddApplyRule5_inv hinv2 hok2' hlow2 hhigh2 (List.mem_of_find?_eq_some hf5)
            (by simpa using List.find?_some hf5)).2
        | none =>
          dsimp only [Option.elim]
          have hne1 : ∀ z ∈ st2.graph.vertices, vertDeg st2.graph z ≠ 1 := fun z hz => by
            have := List.find?_eq_none.mp hf5 z hz
            simpa using this
          cases hf6 : findDeg2Path11 st2.graph with
          | some P =>
            dsimp only [Option.elim]
            right; rw [← hpot2]
            exact (wbddApplyRule6_inv hinv2 hok2' hlow2 hhigh2 (findDeg2Path11_some_valid hf6)).2
          | none =>
            dsimp only [Option.elim]
            left; right
            refine ⟨fun v hv => ⟨hlow2 v hv, hhigh2 v hv, ?_⟩,
              findDeg2Path11_none_no_path hinv2.2.1 hf6⟩
            have h0 := hne0 v hv; have h1 := hne1 v hv; omega
  · simp only [hok]
    left; left; exact Bool.eq_false_iff.mpr hok

/-- Once a state satisfies `WBDDReduced`, `wbddReduceStep` preserves `WBDDReduced`. -/
theorem wbddReduceStep_preserves_reduced {st : WBDDState}
    (hnd : st.graph.vertices.Nodup) (hred : WBDDReduced st) :
    WBDDReduced (wbddReduceStep st) := by
  unfold wbddReduceStep
  rcases hred with hf | ⟨hall, hno11⟩
  · simp [hf, WBDDReduced]
  · by_cases hok : st.ok = true
    · simp only [hok, ↓reduceIte]
      set st2 := wbddBatchRule2 st
      have hw_eq : ∀ v ∈ st.graph.vertices,
          colorOf st2.graph st2.weights v = colorOf st.graph st.weights v := fun v hv => by
        dsimp only [st2, wbddBatchRule2]
        rw [colorOf_map (G := st.graph) hv]
        have h1 := (hall v hv).1
        rw [ite_eq_right_iff.mpr (fun h => by omega)]
      have hf3 : st2.graph.vertices.find?
          (fun v => decide (st2.r < colorOf st2.graph st2.weights v)) = none := by
        rw [List.find?_eq_none]
        intro v hv
        have hv' : v ∈ st.graph.vertices := hv
        rw [hw_eq v hv']
        have h2 := (hall v hv').2.1
        change ¬ decide (st.r < colorOf st.graph st.weights v) = true
        simp only [decide_eq_true_eq, not_lt]; exact h2
      have hf4 : st2.graph.vertices.find? (fun v => decide (vertDeg st2.graph v = 0)) = none := by
        rw [List.find?_eq_none]
        intro v hv
        have h3 := (hall v hv).2.2
        change ¬ decide (vertDeg st.graph v = 0) = true
        simp only [decide_eq_true_eq]; omega
      have hf5 : st2.graph.vertices.find? (fun v => decide (vertDeg st2.graph v = 1)) = none := by
        rw [List.find?_eq_none]
        intro v hv
        have h3 := (hall v hv).2.2
        change ¬ decide (vertDeg st.graph v = 1) = true
        simp only [decide_eq_true_eq]; omega
      have hf6 : findDeg2Path11 st2.graph = none := by
        cases h : findDeg2Path11 st2.graph with
        | none => rfl
        | some P =>
          obtain ⟨p, _, hp⟩ := isValidDeg2Path_sound hnd (by omega) (findDeg2Path11_some_valid h)
          exact (hno11 p hp).elim
      unfold wbddReduceStepAfter2
      rw [hf3, hf4, hf5, hf6]
      dsimp only [Option.elim]
      right
      refine ⟨fun v hv => ?_, hno11⟩
      have hv' : v ∈ st.graph.vertices := hv
      rw [hw_eq v hv']
      exact hall v hv'
    · simp only [hok]
      left; exact Bool.eq_false_iff.mpr hok

/-! ### Quadratic encoded state-size bound -/

/-- Any state satisfying `WBDDStateInv x st` has encoded length bounded quadratically in
`(encWBDD x).length`. -/
theorem length_encWBDDState_le {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) :
    (encWBDDState st).length ≤ 60 * ((encWBDD x).length + 1) ^ 2 := by
  obtain ⟨hr, hnd, hwl, hvsub, helen, hemem, hwmem, hk, _, _⟩ := hinv
  have hG_le : (encGraph x.graph).length ≤ (encWBDD x).length := by enc_len [encWBDD_apply]
  have hk_le : (encNat x.k).length ≤ (encWBDD x).length := by enc_len [encWBDD_apply]
  have hr_le : (encNat x.r).length ≤ (encWBDD x).length := by enc_len [encWBDD_apply]
  have hws_le : (encList encNat x.weights).length ≤ (encWBDD x).length := by enc_len [encWBDD_apply]
  set L := (encWBDD x).length
  have hv_enc : (encList encNat st.graph.vertices).length ≤ L :=
    (length_encList_nodup_subset_vertices_le hnd hvsub).trans hG_le
  have hv_len : st.graph.vertices.length ≤ L :=
    (length_le_length_encList encNat st.graph.vertices).trans hv_enc
  have he_len : st.graph.edges.length ≤ L := by
    have h1 := x.graph.length_vertices_add_length_edges_le_encGraph
    omega
  have he_enc : (encList (encPair encNat encNat) st.graph.edges).length ≤ L * (6 * L + 5) := by
    have h1 := length_encList_bound (encPair encNat encNat) (l := st.graph.edges) (M := 3 * L + 2)
      fun e he => by
        rcases hemem e he with hxe | ⟨h1, h2⟩
        · have hle : (encPair encNat encNat e).length ≤
              (encList (encPair encNat encNat) x.graph.edges).length :=
            length_encList_mem_le (encPair encNat encNat) hxe
          have hle2 : (encList (encPair encNat encNat) x.graph.edges).length ≤
              (encGraph x.graph).length := by enc_len [encGraph_apply]
          omega
        · have hvx : (encList encNat x.graph.vertices).length ≤ (encGraph x.graph).length := by
            enc_len [encGraph_apply]
          have ha : (encNat e.1).length ≤ L :=
            (length_encList_mem_le encNat h1).trans (hvx.trans hG_le)
          have hb : (encNat e.2).length ≤ L :=
            (length_encList_mem_le encNat h2).trans (hvx.trans hG_le)
          rw [length_encPair]; omega
    have hmul : 2 * (3 * L + 2) + 1 = 6 * L + 5 := by ring
    rw [hmul] at h1
    exact h1.trans (Nat.mul_le_mul_right _ he_len)
  have hG'_enc : (encGraph st.graph).length ≤ 2 * L + L * (6 * L + 5) + 4 := by
    rw [encGraph_apply, length_encPair]; dsimp only; omega
  have hk'_enc : (encNat st.k).length ≤ L := (length_encNat_mono hk).trans hk_le
  have hr'_enc : (encNat st.r).length ≤ L := hr ▸ hr_le
  have hw'_enc : (encList encNat st.weights).length ≤ L * (2 * L + 3) := by
    have h1 := length_encList_bound encNat (l := st.weights) (M := L + 1) fun w hw => by
      rcases hwmem w hw with rfl | hxm | hle
      · simp [encNat_apply]
      · exact ((length_encList_mem_le encNat hxm).trans hws_le).trans (by omega)
      · exact ((length_encNat_mono hle).trans (length_encNat_succ_le x.r)).trans (by omega)
    rw [hwl] at h1
    have hmul : 2 * (L + 1) + 1 = 2 * L + 3 := by ring
    rw [hmul] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hv_len)
  have hok_enc : (encBool st.ok).length ≤ 2 := by cases st.ok <;> simp
  have hst : (encWBDDState st).length =
      2 * (encGraph st.graph).length + 1 +
      (2 * (encNat st.k).length + 1 +
      (2 * (encNat st.r).length + 1 +
      (2 * (encList encNat st.weights).length + 1 + (encBool st.ok).length))) := by
    rw [encWBDDState_apply, length_encPair, length_encPair, length_encPair, length_encPair]
  nlinarith

end Papers.arxiv_2308_00501
