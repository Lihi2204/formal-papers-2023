module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Marius Deaconu, Javad Tayyebi,
   Mihai-Lucian Rîtan, "Maximum capacity path problem with loss factors", arXiv:2312.05881,
   https://arxiv.org/abs/2312.05881. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05881.Defs
public import Papers.arxiv_2312_05881.Formulation
public import Papers.arxiv_2312_05881.Optimality
public import Papers.arxiv_2312_05881.Algorithm2
public import Papers.arxiv_2312_05881.Algorithm1
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Verification for `arXiv:2312.05881`

Constructs a concrete 4-vertex, 5-arc GMCP network `sampleGMCPNetwork` with strictly interior
loss factors `p_{ij} ∈ (0, 1)` and multiple competing paths with distinct bottlenecks, and
simultaneously verifies:

* exact optimal GMCP flow `N.optFlow N.sink = 3` (nonzero and finite),
* exact LP Formulation (1) attainment (`exists_optimal_feasibleFlow_eq_optFlow`),
* optimality conditions (`optFlow_satisfiesOptCond`),
* Algorithm 1 correctness and iteration bound with `ShortestPathOracle.canonical`,
* Algorithm 2 correctness, tight simple path extraction, and `≤ 3 n^2` operation bound, and
* Remark 1 on an explicit flow-increasing arc `p = 2 > 1`.
-/

public section

namespace Papers.arxiv_2312_05881

open TauCeti
open scoped NNReal ENNReal

/-- Concrete 4-vertex, 5-arc GMCP network (`0 = s`, `1 = a`, `2 = b`, `3 = t`) with strictly
interior loss factors `p_{ij} ∈ (0, 1)`:
- `(0, 1)`: capacity `10`, loss `4 / 5` (delivers `8` to vertex `1`),
- `(1, 3)`: capacity `5`, loss `1 / 2` (path `0 → 1 → 3` delivers `5 / 2`),
- `(0, 2)`: capacity `8`, loss `3 / 4` (delivers `6` to vertex `2`),
- `(2, 3)`: capacity `10`, loss `1 / 2` (path `0 → 2 → 3` delivers `3`),
- `(1, 2)`: capacity `4`, loss `1 / 2` (cross-arc; path `0 → 1 → 2 → 3` delivers `1`). -/
noncomputable def sampleGMCPNetwork : GMCPNetwork (Fin 4) where
  graph :=
    { Adj := fun i j ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨
        (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 2) }
  cap := fun i j ↦
    if i = 0 ∧ j = 1 then 10
    else if i = 1 ∧ j = 3 then 5
    else if i = 0 ∧ j = 2 then 8
    else if i = 2 ∧ j = 3 then 10
    else if i = 1 ∧ j = 2 then 4
    else 0
  loss := fun i j ↦
    if i = 0 ∧ j = 1 then (4 / 5 : ℝ≥0)
    else if i = 0 ∧ j = 2 then (3 / 4 : ℝ≥0)
    else (1 / 2 : ℝ≥0)
  loss_pos := fun {i j} _ ↦ by
    split_ifs <;> norm_num
  loss_le_one := fun {i j} _ ↦ by
    rw [← NNReal.coe_le_coe]
    split_ifs <;> (push_cast; norm_num)
  source := 0
  sink := 3

/-- Every arc of `sampleGMCPNetwork` has a strictly interior loss factor `0 < p_{ij} < 1`. -/
theorem sampleGMCPNetwork_loss_interior {i j : Fin 4}
    (hij : sampleGMCPNetwork.graph.Adj i j) :
    0 < sampleGMCPNetwork.loss i j ∧ sampleGMCPNetwork.loss i j < 1 := by
  refine ⟨sampleGMCPNetwork.loss_pos hij, ?_⟩
  rw [← NNReal.coe_lt_coe]
  simp only [sampleGMCPNetwork]
  split_ifs <;> (push_cast; norm_num)

/-- `sampleGMCPNetwork` has exact optimal GMCP flow `3` from `0` to `3`, attained along the
simple path `0 → 2 → 3`. -/
theorem sampleGMCPNetwork_optFlow_sink :
    sampleGMCPNetwork.optFlow sampleGMCPNetwork.sink = 3 := by
  let N := sampleGMCPNetwork
  have h02 : N.graph.Adj N.source 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : N.graph.Adj 2 N.sink := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  let p023 : ArrowWalk N.graph.AdjHom N.source N.sink :=
    ((ArrowWalk.nil (Q := N.graph.AdjHom) N.source).cons ⟨h02⟩).cons ⟨h23⟩
  have hp023 : N.walkFlow p023 = 3 := by
    dsimp only [p023]
    rw [N.walkFlow_cons, N.walkFlow_cons, N.walkFlow_nil, min_top_right]
    have h1 : (N.loss N.source 2 : ℝ≥0∞) * (N.cap N.source 2 : ℝ≥0∞) = 6 := by
      have : N.loss N.source 2 * N.cap N.source 2 = (6 : ℝ≥0) := by
        simp only [N, sampleGMCPNetwork]
        norm_num
      rw [← ENNReal.coe_mul, this]
      norm_num
    rw [h1]
    have hmin : min (N.cap 2 N.sink : ℝ≥0∞) (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) := by
      have hcap23 : (N.cap 2 N.sink : ℝ≥0∞) = 10 := by
        simp [N, sampleGMCPNetwork]
      rw [hcap23]
      exact min_eq_right (by norm_num)
    rw [hmin, ← ENNReal.coe_mul]
    have hloss23 : N.loss 2 N.sink * (6 : ℝ≥0) = (3 : ℝ≥0) := by
      simp only [N, sampleGMCPNetwork]
      norm_num
    rw [hloss23]
    norm_num
  let d : Fin 4 → ℝ≥0∞ := fun v ↦
    match v with
    | ⟨0, _⟩ => ⊤
    | ⟨1, _⟩ => 8
    | ⟨2, _⟩ => 6
    | ⟨3, _⟩ => 3
  have hcond : N.SatisfiesOptCond d := N.satisfiesOptCond_iff.mpr fun {i j} hij ↦ by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- (0, 1): (4/5) * min 10 ⊤ = 8 ≤ 8
      change (N.loss 0 1 : ℝ≥0∞) * min (N.cap 0 1 : ℝ≥0∞) ⊤ ≤ 8
      rw [min_top_right, ← ENNReal.coe_mul]
      have hle : N.loss 0 1 * N.cap 0 1 ≤ (8 : ℝ≥0) := by
        simp only [N, sampleGMCPNetwork]
        norm_num
      exact_mod_cast hle
    · -- (1, 3): (1/2) * min 5 8 = 5/2 ≤ 3
      have hmin : min (N.cap 1 3 : ℝ≥0∞) (8 : ℝ≥0∞) = ((5 : ℝ≥0) : ℝ≥0∞) := by
        have hcap : (N.cap 1 3 : ℝ≥0∞) = ((5 : ℝ≥0) : ℝ≥0∞) := by
          simp [N, sampleGMCPNetwork]
        rw [hcap]
        exact min_eq_left (by norm_num)
      change (N.loss 1 3 : ℝ≥0∞) * min (N.cap 1 3 : ℝ≥0∞) 8 ≤ 3
      rw [hmin, ← ENNReal.coe_mul]
      have hle : N.loss 1 3 * (5 : ℝ≥0) ≤ (3 : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        simp only [N, sampleGMCPNetwork]
        push_cast
        norm_num
      exact_mod_cast hle
    · -- (0, 2): (3/4) * min 8 ⊤ = 6 ≤ 6
      change (N.loss 0 2 : ℝ≥0∞) * min (N.cap 0 2 : ℝ≥0∞) ⊤ ≤ 6
      rw [min_top_right, ← ENNReal.coe_mul]
      have hle : N.loss 0 2 * N.cap 0 2 ≤ (6 : ℝ≥0) := by
        simp only [N, sampleGMCPNetwork]
        norm_num
      exact_mod_cast hle
    · -- (2, 3): (1/2) * min 10 6 = 3 ≤ 3
      have hmin : min (N.cap 2 3 : ℝ≥0∞) (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) := by
        have hcap : (N.cap 2 3 : ℝ≥0∞) = ((10 : ℝ≥0) : ℝ≥0∞) := by
          simp [N, sampleGMCPNetwork]
        rw [hcap]
        exact min_eq_right (by norm_num)
      change (N.loss 2 3 : ℝ≥0∞) * min (N.cap 2 3 : ℝ≥0∞) 6 ≤ 3
      rw [hmin, ← ENNReal.coe_mul]
      have hle : N.loss 2 3 * (6 : ℝ≥0) ≤ (3 : ℝ≥0) := by
        simp only [N, sampleGMCPNetwork]
        norm_num
      exact_mod_cast hle
    · -- (1, 2): (1/2) * min 4 8 = 2 ≤ 6
      have hmin : min (N.cap 1 2 : ℝ≥0∞) (8 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := by
        have hcap : (N.cap 1 2 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := by
          simp [N, sampleGMCPNetwork]
        rw [hcap]
        exact min_eq_left (by norm_num)
      change (N.loss 1 2 : ℝ≥0∞) * min (N.cap 1 2 : ℝ≥0∞) 8 ≤ 6
      rw [hmin, ← ENNReal.coe_mul]
      have hle : N.loss 1 2 * (4 : ℝ≥0) ≤ (6 : ℝ≥0) := by
        simp only [N, sampleGMCPNetwork]
        norm_num
      exact_mod_cast hle
  exact le_antisymm (N.optFlow_le_of_satisfiesOptCond rfl hcond N.sink)
    (hp023 ▸ N.walkFlow_le_optFlow p023)

/-- Exact arc count of `sampleGMCPNetwork` is `5`. -/
theorem sampleGMCPNetwork_arcCount : sampleGMCPNetwork.arcCount = 5 := by
  classical
  rw [sampleGMCPNetwork.arcCount_eq_card_filter]
  have hset :
      Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ sampleGMCPNetwork.graph.Adj p.1 p.2) =
        {(0, 1), (1, 3), (0, 2), (2, 3), (1, 2)} := by
    ext ⟨i, j⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, sampleGMCPNetwork]
  rw [hset]
  decide

/-- **Joint intended-domain non-vacuity theorem**: simultaneously exercises Formulation (1),
optimality conditions, Algorithm 1 (`ShortestPathOracle.canonical`), Algorithm 2, and Remark 1
on the non-degenerate 4-vertex, 5-arc network `sampleGMCPNetwork` with strictly interior loss
factors `p_{ij} ∈ (0, 1)` and optimal flow `3`. -/
theorem sampleGMCPNetwork_joint_verification :
    let N := sampleGMCPNetwork
    have hst : N.source ≠ N.sink := by decide
    let oracle := GMCPNetwork.ShortestPathOracle.canonical N
    Fintype.card (Fin 4) = 4 ∧
    N.arcCount = 5 ∧
    (∀ {i j : Fin 4}, N.graph.Adj i j → 0 < N.loss i j ∧ N.loss i j < 1) ∧
    N.optFlow N.sink = 3 ∧
    (∃ f : GMCPNetwork.FeasibleFlow N, f.vt = 3) ∧
    (∀ f : GMCPNetwork.FeasibleFlow N, f.vt ≤ 3) ∧
    N.SatisfiesOptCond N.optFlow ∧
    (∃ P₁, (N.runAlg1 hst oracle).1 = some P₁ ∧ P₁.IsPath ∧ N.walkFlow P₁ = 3) ∧
    (N.runAlg1 hst oracle).2 ≤ N.arcCount + 1 ∧
    N.runAlg2.dist N.sink = 3 ∧
    (∃ P₂ : ArrowWalk N.graph.AdjHom N.source N.sink,
      P₂.IsPath ∧ N.walkFlow P₂ = 3 ∧ N.IsTightWalk N.optFlow P₂) ∧
    N.alg2TotalOps ≤ 3 * (Fintype.card (Fin 4)) ^ 2 ∧
    (max (5 : ℝ) (2 * 5) ≤ 10 * 1 ↔ (5 : ℝ) ≤ min 10 (10 / 2) * 1) := by
  intro N hst oracle
  have hopt : N.optFlow N.sink = 3 := sampleGMCPNetwork_optFlow_sink
  have hopt_pos : 0 < N.optFlow N.sink := by rw [hopt]; norm_num
  have hopt_toReal : (N.optFlow N.sink).toReal = 3 := by rw [hopt]; norm_num
  obtain ⟨hLP_ex, hLP_ub⟩ := N.exists_optimal_feasibleFlow_eq_optFlow hst
  obtain ⟨f, hf⟩ := hLP_ex
  obtain ⟨P₁, hP₁_eq, hP₁_path, hP₁_flow⟩ := (N.alg1_correct hst oracle).2.2 hopt_pos
  obtain ⟨P₂, hP₂_path, hP₂_flow, hP₂_tight⟩ :=
    GMCPNetwork.exists_alg2_optimal_tight_isPath_of_finite N hopt_pos
  refine ⟨by decide, sampleGMCPNetwork_arcCount, fun hij ↦ sampleGMCPNetwork_loss_interior hij,
    hopt, ⟨f, hopt_toReal ▸ hf⟩, fun g ↦ hopt_toReal ▸ hLP_ub g, N.optFlow_satisfiesOptCond,
    ⟨P₁, hP₁_eq, hP₁_path, hopt ▸ hP₁_flow⟩, (N.alg1_spCalls_le hst oracle).2,
    hopt ▸ N.alg2_dist_eq_optFlow N.sink, ⟨P₂, hP₂_path, hopt ▸ hP₂_flow, hP₂_tight⟩,
    N.theorem2_alg2_totalOps_le,
    remark1_cap_bound_iff (u := 10) (p := 2) (y := 1) (x := 5) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2312_05881
