/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Szlendak, Elnur Gasanov, Peter
   Richtárik, "Understanding Progressive Training Through the Framework of Randomized Coordinate
   Descent", arXiv:2306.03626 (v1), https://arxiv.org/abs/2306.03626. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03626.RPT

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Complexity Analysis and Optimal PT-Sketch Schedules for RPT

Formalizes Section 4 of Szlendak, Gasanov, and Richtárik (2023),
`arXiv:2306.03626v1`:

* Computation cost model (`rptExpectedStepCost`, `expected_rpt_step_cost_eq`,
  `rptComplexity`) and Problem (1) feasibility and optimality
  predicates (`IsFeasiblePTSchedule`, `IsOptimalPTSchedule`).
* Lemma 4 (`\label{lem:twoBounds}`, `example_paper.tex:414–420`; Nesterov 2012, Lemma 1):
  `lem_twoBounds` (`max_i M_i ≤ λ_max(M) ≤ ∑_i M_i`).
* Complexity upper bound (`example_paper.tex:424–426`): `rptComplexity_le_upperBound`.
* Lemma 5 (`\label{lem:upperBound}`, `example_paper.tex:428–441`): Cauchy–Schwarz lower bound
  `lem_upperBound_le` and explicit closed-form attainment `lem_upperBound_attained`.
* Existence of an optimal solution to Problem (1): `exists_isOptimalPTSchedule`.
* Corollary 1 (`example_paper.tex:446–451`): `cor_optimal_complexity` for any optimal solution
  of Problem (1), together with `exists_feasible_ptSchedule_complexity_le` and a non-degenerate
  3-dimensional unequal-block witness `rpt_optimal_complexity_witness`.

## Source correspondence

From `example_paper.tex` (`arXiv:2306.03626v1`):

* Section 4.1 (L384–409): `Papers.arxiv_2306_03626.rptExpectedStepCost`,
  `Papers.arxiv_2306_03626.expected_rpt_step_cost_eq`,
  `Papers.arxiv_2306_03626.rptComplexity`,
  `Papers.arxiv_2306_03626.IsFeasiblePTSchedule`,
  `Papers.arxiv_2306_03626.IsOptimalPTSchedule`.
* Lemma `\label{lem:twoBounds}` (L414–420): `Papers.arxiv_2306_03626.lem_twoBounds`.
* Upper bound (L424–426): `Papers.arxiv_2306_03626.rptComplexity_le_upperBound`.
* Lemma `\label{lem:upperBound}` (L428–441): `Papers.arxiv_2306_03626.lem_upperBound_le`,
  `Papers.arxiv_2306_03626.lem_upperBound_attained`.
* Problem (1) existence & Corollary 1 (L405–408, L446–451):
  `Papers.arxiv_2306_03626.exists_isOptimalPTSchedule`,
  `Papers.arxiv_2306_03626.cor_optimal_complexity`,
  `Papers.arxiv_2306_03626.exists_feasible_ptSchedule_complexity_le`.

## Formalization Notes

None for the results formalized in this file.
-/

public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_03626

/-! ### Computation cost model and Problem (1) predicates -/

section CostModel

/-- Expected single-iteration cost `∑_{i=0}^{B-1} (p_i - p_{i+1}) ∑_{j ≤ i} c_{σ⁻¹(j)}` of RPT
when updating block `b` incurs cost `c b` (`example_paper.tex:395`). -/
def rptExpectedStepCost {B : ℕ} (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B))
    (c : Fin B → ℝ) : ℝ :=
  ∑ i : Fin B, ptStageProb p i *
    ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j ≤ i), c (σ.symm j)

/-- Defining formula for `rptExpectedStepCost`. -/
theorem rptExpectedStepCost_def {B : ℕ} (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B))
    (c : Fin B → ℝ) :
    rptExpectedStepCost p σ c =
      ∑ i : Fin B, ptStageProb p i *
        ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j ≤ i), c (σ.symm j) := by
  unfold rptExpectedStepCost; rfl

/-- Evaluation lemma for `rptExpectedStepCost`. -/
@[simp, grind =]
theorem rptExpectedStepCost_apply {B : ℕ} (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B))
    (c : Fin B → ℝ) :
    rptExpectedStepCost p σ c =
      ∑ i : Fin B, ptStageProb p i *
        ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j ≤ i), c (σ.symm j) := by
  unfold rptExpectedStepCost; rfl

/-- **Expected RPT iteration cost identity (`example_paper.tex:395–396`)**: swapping the order of
summation and telescoping `∑_{i ≥ j} (p_i - p_{i+1}) = p_j` gives
`∑_{i=0}^{B-1} (p_i - p_{i+1}) ∑_{j ≤ i} c_{σ⁻¹(j)} = ∑_{i=0}^{B-1} p_i c_{σ⁻¹(i)}`. -/
theorem expected_rpt_step_cost_eq {B : ℕ} (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B))
    (c : Fin B → ℝ) :
    rptExpectedStepCost p σ c = ∑ i : Fin B, p i * c (σ.symm i) := by
  rw [rptExpectedStepCost_def]
  have h1 : ∀ i : Fin B,
      ptStageProb p i * ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j ≤ i), c (σ.symm j) =
        ∑ j : Fin B, if j ≤ i then ptStageProb p i * c (σ.symm j) else 0 := by
    intro i
    rw [Finset.mul_sum, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (∑ i : Fin B, if j ≤ i then ptStageProb p i * c (σ.symm j) else 0) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin B ↦ j ≤ i), ptStageProb p i) * c (σ.symm j) := by
    rw [Finset.sum_filter, Finset.sum_mul]
    simp_rw [ite_mul, zero_mul]
  rw [h2, sum_ptStageProb_ge]

/-- Total computation complexity proxy `c(P) := L_P ∑_{i=0}^{B-1} p_i c_{σ⁻¹(i)}` of RPT
(`example_paper.tex:402`). -/
def rptComplexity {B : ℕ} {d : Fin B → ℕ} [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (σ : Equiv.Perm (Fin B)) (p : Fin B → ℝ) (c : Fin B → ℝ) : ℝ :=
  ptKeySmoothnessConst L hL p σ * ∑ i : Fin B, p i * c (σ.symm i)

/-- Defining formula for `rptComplexity`. -/
theorem rptComplexity_def {B : ℕ} {d : Fin B → ℕ} [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (σ : Equiv.Perm (Fin B)) (p : Fin B → ℝ) (c : Fin B → ℝ) :
    rptComplexity hL σ p c =
      ptKeySmoothnessConst L hL p σ * ∑ i : Fin B, p i * c (σ.symm i) := by
  unfold rptComplexity; rfl

/-- Evaluation lemma for `rptComplexity`. -/
@[simp, grind =]
theorem rptComplexity_apply {B : ℕ} {d : Fin B → ℕ} [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (σ : Equiv.Perm (Fin B)) (p : Fin B → ℝ) (c : Fin B → ℝ) :
    rptComplexity hL σ p c =
      ptKeySmoothnessConst L hL p σ * ∑ i : Fin B, p i * c (σ.symm i) := by
  unfold rptComplexity; rfl

/-- Feasibility predicate for a PT-sketch probability schedule `p : Fin B → ℝ` in Problem (1)
(`\label{eq:complexity}`, `example_paper.tex:407`): `p_0 = 1`, `p` is antitone, and `p_i > 0`
for all `i`. -/
def IsFeasiblePTSchedule (B : ℕ) (p : Fin B → ℝ) : Prop :=
  (∀ h : 0 < B, p ⟨0, h⟩ = 1) ∧ Antitone p ∧ ∀ i : Fin B, 0 < p i

/-- Defining condition for `IsFeasiblePTSchedule`. -/
theorem isFeasiblePTSchedule_def (B : ℕ) (p : Fin B → ℝ) :
    IsFeasiblePTSchedule B p =
      ((∀ h : 0 < B, p ⟨0, h⟩ = 1) ∧ Antitone p ∧ ∀ i : Fin B, 0 < p i) := by
  unfold IsFeasiblePTSchedule; rfl

/-- Equivalence characterization of `IsFeasiblePTSchedule`. -/
@[simp, grind =]
theorem isFeasiblePTSchedule_iff {B : ℕ} {p : Fin B → ℝ} :
    IsFeasiblePTSchedule B p ↔
      (∀ h : 0 < B, p ⟨0, h⟩ = 1) ∧ Antitone p ∧ ∀ i : Fin B, 0 < p i := by
  unfold IsFeasiblePTSchedule; rfl

/-- Global optimality predicate for `(σStar, pStar)` in Problem (1)
(`\label{eq:complexity}`, `example_paper.tex:405–408`): `pStar` is feasible and minimizes
`rptComplexity hL σ p c` over all permutations `σ` and feasible schedules `p`. -/
def IsOptimalPTSchedule {B : ℕ} {d : Fin B → ℕ} [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (c : Fin B → ℝ) (σStar : Equiv.Perm (Fin B)) (pStar : Fin B → ℝ) : Prop :=
  IsFeasiblePTSchedule B pStar ∧
    ∀ (σ : Equiv.Perm (Fin B)) (p : Fin B → ℝ),
      IsFeasiblePTSchedule B p → rptComplexity hL σStar pStar c ≤ rptComplexity hL σ p c

/-- Defining condition for `IsOptimalPTSchedule`. -/
theorem isOptimalPTSchedule_def {B : ℕ} {d : Fin B → ℕ} [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (c : Fin B → ℝ) (σStar : Equiv.Perm (Fin B)) (pStar : Fin B → ℝ) :
    IsOptimalPTSchedule hL c σStar pStar =
      (IsFeasiblePTSchedule B pStar ∧
        ∀ (σ : Equiv.Perm (Fin B)) (p : Fin B → ℝ),
          IsFeasiblePTSchedule B p → rptComplexity hL σStar pStar c ≤ rptComplexity hL σ p c) := by
  unfold IsOptimalPTSchedule; rfl

/-- Equivalence characterization of `IsOptimalPTSchedule`. -/
@[simp, grind =]
theorem isOptimalPTSchedule_iff {B : ℕ} {d : Fin B → ℕ} [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} {hL : L.PosSemidef}
    {c : Fin B → ℝ} {σStar : Equiv.Perm (Fin B)} {pStar : Fin B → ℝ} :
    IsOptimalPTSchedule hL c σStar pStar ↔
      IsFeasiblePTSchedule B pStar ∧
        ∀ (σ : Equiv.Perm (Fin B)) (p : Fin B → ℝ),
          IsFeasiblePTSchedule B p → rptComplexity hL σStar pStar c ≤ rptComplexity hL σ p c := by
  unfold IsOptimalPTSchedule; rfl

end CostModel

/-! ### Lemma 4, complexity upper bound, and Lemma 5 -/

section SpectralAndCauchySchwarzBounds

/-- **Lemma 4 (`\label{lem:twoBounds}`, `example_paper.tex:414–420`; Nesterov 2012, Lemma 1)**:
for any positive semidefinite block matrix `M`, the block-diagonal maximum eigenvalues satisfy
`max_i λ_max(M_i) ≤ λ_max(M) ≤ ∑_i λ_max(M_i)`. -/
theorem lem_twoBounds {B : ℕ} {d : Fin B → ℕ}
    [∀ i, Nonempty (Fin (d i))] [Nonempty (BlockIndex B d)]
    {M : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hM : M.PosSemidef) :
    (∀ i : Fin B, blockSmoothnessConst hM i ≤ hM.isHermitian.maxEigenvalue) ∧
      hM.isHermitian.maxEigenvalue ≤ ∑ i : Fin B, blockSmoothnessConst hM i := by
  simp_rw [blockSmoothnessConst_def]
  exact ⟨fun i ↦ hM.maxEigenvalue_submatrix_le i, hM.maxEigenvalue_le_sum_submatrix⟩

private lemma maxEigenvalue_smul_of_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {α : ℝ} (hα : 0 ≤ α) :
    ((hA.smul hα).isHermitian).maxEigenvalue = α * hA.isHermitian.maxEigenvalue := by
  have hle : ((hA.smul hα).isHermitian).maxEigenvalue ≤ α * hA.isHermitian.maxEigenvalue := by
    obtain ⟨r, hr⟩ := ((hA.smul hα).isHermitian).isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hr]
    set u : n → ℝ := ⇑((hA.smul hα).isHermitian.eigenvectorBasis r)
    have hu_eig : (α • A) *ᵥ u = ((hA.smul hα).isHermitian.eigenvalues r) • u :=
      (hA.smul hα).isHermitian.mulVec_eigenvectorBasis r
    have hu_norm : dotProduct u u = 1 := by
      have h1 := (hA.smul hα).isHermitian.eigenvectorBasis.norm_eq_one r
      have h2 : dotProduct u u = ‖(hA.smul hα).isHermitian.eigenvectorBasis r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [u, dotProduct, Real.norm_eq_abs, sq]
      rw [h2, h1, one_pow]
    have heval : ((hA.smul hα).isHermitian.eigenvalues r) = α * dotProduct u (A *ᵥ u) := by
      calc ((hA.smul hα).isHermitian.eigenvalues r)
          = dotProduct u (((hA.smul hα).isHermitian.eigenvalues r) • u) := by
              rw [dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
        _ = dotProduct u ((α • A) *ᵥ u) := by rw [hu_eig]
        _ = α * dotProduct u (A *ᵥ u) := by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [heval]
    have hq := hA.isHermitian.dotProduct_le_maxEigenvalue_mul u
    rw [hu_norm, mul_one] at hq
    exact mul_le_mul_of_nonneg_left hq hα
  have hge : α * hA.isHermitian.maxEigenvalue ≤ ((hA.smul hα).isHermitian).maxEigenvalue := by
    obtain ⟨r, hr⟩ := hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    set v : n → ℝ := ⇑(hA.isHermitian.eigenvectorBasis r)
    have hv_eig : A *ᵥ v = hA.isHermitian.maxEigenvalue • v := by
      rw [← hr]
      exact hA.isHermitian.mulVec_eigenvectorBasis r
    have hv_norm : dotProduct v v = 1 := by
      have h1 := hA.isHermitian.eigenvectorBasis.norm_eq_one r
      have h2 : dotProduct v v = ‖hA.isHermitian.eigenvectorBasis r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, dotProduct, Real.norm_eq_abs, sq]
      rw [h2, h1, one_pow]
    have heval : α * hA.isHermitian.maxEigenvalue = dotProduct v ((α • A) *ᵥ v) := by
      rw [smul_mulVec, hv_eig, smul_smul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    rw [heval]
    have hq := (hA.smul hα).isHermitian.dotProduct_le_maxEigenvalue_mul v
    rwa [hv_norm, mul_one] at hq
  exact le_antisymm hle hge

private lemma blockSmoothnessConst_ptInvSqrtProbMatrix {B : ℕ} {d : Fin B → ℕ}
    [∀ i, Nonempty (Fin (d i))]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (σ : Equiv.Perm (Fin B)) (p : Fin B → ℝ) (b : Fin B) (hpb : 0 < p (σ b)) :
    blockSmoothnessConst (ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ) b =
      blockSmoothnessConst hL b / p (σ b) := by
  set PinvSqrt := ptInvSqrtProbMatrix (d := d) p σ
  set M := PinvSqrt * L * PinvSqrt
  set hM := ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ
  have hsub : M.submatrix (fun j : Fin (d b) ↦ ⟨b, j⟩) (fun j : Fin (d b) ↦ ⟨b, j⟩) =
      (p (σ b))⁻¹ • L.submatrix (fun j : Fin (d b) ↦ ⟨b, j⟩) (fun j : Fin (d b) ↦ ⟨b, j⟩) := by
    ext j k
    simp only [M, PinvSqrt, submatrix_apply, ptInvSqrtProbMatrix_def, mul_diagonal, diagonal_mul,
      Matrix.smul_apply, smul_eq_mul]
    have hsq : (Real.sqrt (p (σ b)))⁻¹ * (Real.sqrt (p (σ b)))⁻¹ = (p (σ b))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpb.le]
    calc (Real.sqrt (p (σ b)))⁻¹ * L ⟨b, j⟩ ⟨b, k⟩ * (Real.sqrt (p (σ b)))⁻¹
        = ((Real.sqrt (p (σ b)))⁻¹ * (Real.sqrt (p (σ b)))⁻¹) * L ⟨b, j⟩ ⟨b, k⟩ := by ring
      _ = (p (σ b))⁻¹ * L ⟨b, j⟩ ⟨b, k⟩ := by rw [hsq]
  have hLsub := hL.submatrix (fun j : Fin (d b) ↦ ⟨b, j⟩)
  have hsm := maxEigenvalue_smul_of_nonneg hLsub (inv_nonneg.2 hpb.le)
  have hcong : ((hM.submatrix (fun j : Fin (d b) ↦ ⟨b, j⟩)).isHermitian).maxEigenvalue =
      ((hLsub.smul (inv_nonneg.2 hpb.le)).isHermitian).maxEigenvalue := by
    congr 1
  rw [blockSmoothnessConst_def, hcong, hsm, ← blockSmoothnessConst_def, div_eq_inv_mul]

private lemma ptKeySmoothnessConst_le_sum {B : ℕ} {d : Fin B → ℕ}
    [∀ i, Nonempty (Fin (d i))] [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (σ : Equiv.Perm (Fin B)) {p : Fin B → ℝ} (hp_pos : ∀ i, 0 < p i) :
    ptKeySmoothnessConst L hL p σ ≤
      ∑ i : Fin B, blockSmoothnessConst hL (σ.symm i) / p i := by
  have hbound := (lem_twoBounds (ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ)).2
  have hblk : ∀ b : Fin B,
      blockSmoothnessConst (ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ) b =
        blockSmoothnessConst hL b / p (σ b) :=
    fun b ↦ blockSmoothnessConst_ptInvSqrtProbMatrix hL σ p b (hp_pos (σ b))
  simp_rw [hblk] at hbound
  have hperm : (∑ b : Fin B, blockSmoothnessConst hL b / p (σ b)) =
      ∑ i : Fin B, blockSmoothnessConst hL (σ.symm i) / p i := by
    simpa [Equiv.apply_symm_apply] using
      (Equiv.sum_comp σ.symm (fun b : Fin B ↦ blockSmoothnessConst hL b / p (σ b))).symm
  rw [ptKeySmoothnessConst_def]
  exact hbound.trans_eq hperm

/-- **Complexity upper bound (`example_paper.tex:424–426`)**:
`c(P) ≤ (∑_{i=0}^{B-1} L_{σ⁻¹(i)} / p_i) (∑_{i=0}^{B-1} p_i c_{σ⁻¹(i)})`. -/
theorem rptComplexity_le_upperBound {B : ℕ} {d : Fin B → ℕ}
    [∀ i, Nonempty (Fin (d i))] [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (σ : Equiv.Perm (Fin B)) {p : Fin B → ℝ} (hp_pos : ∀ i, 0 < p i)
    {c : Fin B → ℝ} (hc : ∀ i, 0 ≤ c i) :
    rptComplexity hL σ p c ≤
      (∑ i : Fin B, blockSmoothnessConst hL (σ.symm i) / p i) *
        (∑ i : Fin B, p i * c (σ.symm i)) := by
  rw [rptComplexity_def]
  have hcost_nn : 0 ≤ ∑ i : Fin B, p i * c (σ.symm i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_pos i).le (hc (σ.symm i))
  exact mul_le_mul_of_nonneg_right (ptKeySmoothnessConst_le_sum hL σ hp_pos) hcost_nn

/-- **Lemma 5 (lower bound, `example_paper.tex:428–431`)**:
by Cauchy–Schwarz, `(∑_b √(L_b c_b))^2 ≤ (∑_i L_{σ⁻¹(i)} / p_i) (∑_i p_i c_{σ⁻¹(i)})`. -/
theorem lem_upperBound_le {B : ℕ} (L_b c p : Fin B → ℝ)
    (hL : ∀ b, 0 ≤ L_b b) (hc : ∀ b, 0 ≤ c b) (hp : ∀ i, 0 < p i)
    (σ : Equiv.Perm (Fin B)) :
    (∑ b : Fin B, Real.sqrt (L_b b * c b)) ^ 2 ≤
      (∑ i : Fin B, L_b (σ.symm i) / p i) * (∑ i : Fin B, p i * c (σ.symm i)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin B))
    (fun i ↦ Real.sqrt (L_b (σ.symm i) / p i))
    (fun i ↦ Real.sqrt (p i * c (σ.symm i)))
  have hlhs : ∑ i : Fin B,
      Real.sqrt (L_b (σ.symm i) / p i) * Real.sqrt (p i * c (σ.symm i)) =
      ∑ b : Fin B, Real.sqrt (L_b b * c b) := by
    have hterm : ∀ i : Fin B,
        Real.sqrt (L_b (σ.symm i) / p i) * Real.sqrt (p i * c (σ.symm i)) =
          Real.sqrt (L_b (σ.symm i) * c (σ.symm i)) := by
      intro i
      rw [← Real.sqrt_mul (div_nonneg (hL (σ.symm i)) (hp i).le)]
      congr 1
      field_simp [(hp i).ne']
    simp_rw [hterm]
    exact Equiv.sum_comp σ.symm (fun b : Fin B ↦ Real.sqrt (L_b b * c b))
  have hrhs1 : ∑ i : Fin B, (Real.sqrt (L_b (σ.symm i) / p i)) ^ 2 =
      ∑ i : Fin B, L_b (σ.symm i) / p i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (div_nonneg (hL (σ.symm i)) (hp i).le)
  have hrhs2 : ∑ i : Fin B, (Real.sqrt (p i * c (σ.symm i))) ^ 2 =
      ∑ i : Fin B, p i * c (σ.symm i) :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (hp i).le (hc (σ.symm i)))
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- **Lemma 5 (attainability, `example_paper.tex:432–441`)**:
sorting blocks in nonincreasing order of `√(L_b / c_b)` (`σ* = (Tuple.sortDesc r).symm`) and setting
`p*_i = √(L_{σ*⁻¹(i)} / c_{σ*⁻¹(i)}) / max_j √(L_j / c_j)` produces a feasible schedule
`IsFeasiblePTSchedule B p*` attaining equality `(∑_b √(L_b c_b))^2` in the upper bound. -/
theorem lem_upperBound_attained {B : ℕ} [Nonempty (Fin B)] (L_b c : Fin B → ℝ)
    (hL_pos : ∀ b, 0 < L_b b) (hc : ∀ b, 0 < c b) :
    ∃ (σStar : Equiv.Perm (Fin B)) (pStar : Fin B → ℝ),
      IsFeasiblePTSchedule B pStar ∧
      Antitone (fun i : Fin B ↦ Real.sqrt (L_b (σStar.symm i) / c (σStar.symm i))) ∧
      (∀ i : Fin B, pStar i =
        Real.sqrt (L_b (σStar.symm i) / c (σStar.symm i)) /
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin B ↦ Real.sqrt (L_b j / c j))) ∧
      (∑ i : Fin B, L_b (σStar.symm i) / pStar i) * (∑ i : Fin B, pStar i * c (σStar.symm i)) =
        (∑ b : Fin B, Real.sqrt (L_b b * c b)) ^ 2 := by
  have hB : 0 < B := Fin.pos (Classical.arbitrary (Fin B))
  let r : Fin B → ℝ := fun b ↦ Real.sqrt (L_b b / c b)
  have hr_pos : ∀ b, 0 < r b := fun b ↦ Real.sqrt_pos.2 (div_pos (hL_pos b) (hc b))
  let σStar : Equiv.Perm (Fin B) := (Tuple.sortDesc r).symm
  have hr_anti : Antitone (fun i : Fin B ↦ r (σStar.symm i)) := by
    simpa [σStar, Function.comp_def] using Tuple.antitone_sortDesc r
  let i₀ : Fin B := ⟨0, hB⟩
  let M₀ : ℝ := r (σStar.symm i₀)
  have hM₀_pos : 0 < M₀ := hr_pos (σStar.symm i₀)
  have hM₀_eq_sup : M₀ = Finset.univ.sup' Finset.univ_nonempty r := by
    refine le_antisymm (Finset.le_sup' r (Finset.mem_univ _))
      (Finset.sup'_le Finset.univ_nonempty r fun j _ ↦ ?_)
    have hj_eq : r j = r (σStar.symm (σStar j)) := by simp
    rw [hj_eq]
    exact hr_anti (Fin.le_def.mpr (Nat.zero_le (σStar j).1))
  let pStar : Fin B → ℝ := fun i ↦ r (σStar.symm i) / M₀
  have hp₁ : ∀ h : 0 < B, pStar ⟨0, h⟩ = 1 := by
    intro h
    have hi : (⟨0, h⟩ : Fin B) = i₀ := Fin.ext rfl
    simp only [pStar, M₀, hi, div_self hM₀_pos.ne']
  have hp_anti : Antitone pStar := fun i j hij ↦
    div_le_div_of_nonneg_right (hr_anti hij) hM₀_pos.le
  have hp_pos : ∀ i, 0 < pStar i := fun i ↦ div_pos (hr_pos (σStar.symm i)) hM₀_pos
  have hp_formula : ∀ i : Fin B, pStar i =
      r (σStar.symm i) / Finset.univ.sup' Finset.univ_nonempty r :=
    fun i ↦ by simp only [pStar, hM₀_eq_sup]
  refine ⟨σStar, pStar, ⟨hp₁, hp_anti, hp_pos⟩, hr_anti, hp_formula, ?_⟩
  have hrc : ∀ b, r b * c b = Real.sqrt (L_b b * c b) := by
    intro b
    have hcsq : c b = Real.sqrt (c b ^ 2) := (Real.sqrt_sq (hc b).le).symm
    calc r b * c b
        = Real.sqrt (L_b b / c b) * Real.sqrt (c b ^ 2) := by rw [← hcsq]
      _ = Real.sqrt ((L_b b / c b) * c b ^ 2) :=
          (Real.sqrt_mul (div_nonneg (hL_pos b).le (hc b).le) _).symm
      _ = Real.sqrt (L_b b * c b) := by
          congr 1
          field_simp [(hc b).ne']
  have hL_eq : ∀ b, L_b b = r b ^ 2 * c b := by
    intro b
    have hsq : r b ^ 2 = L_b b / c b := Real.sq_sqrt (div_nonneg (hL_pos b).le (hc b).le)
    rw [hsq, div_mul_cancel₀ _ (hc b).ne']
  have hsum1 : ∑ i : Fin B, L_b (σStar.symm i) / pStar i =
      M₀ * ∑ b : Fin B, Real.sqrt (L_b b * c b) := by
    have hterm : ∀ i : Fin B,
        L_b (σStar.symm i) / pStar i = M₀ * Real.sqrt (L_b (σStar.symm i) * c (σStar.symm i)) := by
      intro i
      rw [← hrc (σStar.symm i)]
      conv_lhs => rw [hL_eq (σStar.symm i)]
      simp only [pStar]
      have hri : r (σStar.symm i) ≠ 0 := (hr_pos _).ne'
      field_simp [hri, hM₀_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Equiv.sum_comp σStar.symm (fun b : Fin B ↦ Real.sqrt (L_b b * c b))]
  have hsum2 : ∑ i : Fin B, pStar i * c (σStar.symm i) =
      M₀⁻¹ * ∑ b : Fin B, Real.sqrt (L_b b * c b) := by
    have hterm : ∀ i : Fin B,
        pStar i * c (σStar.symm i) = M₀⁻¹ * Real.sqrt (L_b (σStar.symm i) * c (σStar.symm i)) := by
      intro i
      rw [← hrc (σStar.symm i)]
      simp only [pStar]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Equiv.sum_comp σStar.symm (fun b : Fin B ↦ Real.sqrt (L_b b * c b))]
  rw [hsum1, hsum2]
  calc (M₀ * ∑ b : Fin B, Real.sqrt (L_b b * c b)) *
        (M₀⁻¹ * ∑ b : Fin B, Real.sqrt (L_b b * c b))
      = (M₀ * M₀⁻¹) * (∑ b : Fin B, Real.sqrt (L_b b * c b)) ^ 2 := by ring
    _ = (∑ b : Fin B, Real.sqrt (L_b b * c b)) ^ 2 := by
        rw [mul_inv_cancel₀ hM₀_pos.ne', one_mul]

end SpectralAndCauchySchwarzBounds

/-! ### Existence of an optimal solution to Problem (1) and Corollary 1 -/

section OptimalScheduleAndCorollary

/-- Uniform full-gradient PT-sketch (`p_i = 1`, `σ = id`) has `ptKeySmoothnessConst = λ_max(L)`. -/
theorem ptSketch_uniform_keySmoothnessConst {B : ℕ} {d : Fin B → ℕ} [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef) :
    ptKeySmoothnessConst L hL (fun _ : Fin B ↦ (1 : ℝ)) (Equiv.refl (Fin B)) =
      hL.isHermitian.maxEigenvalue := by
  rw [ptKeySmoothnessConst_def]
  have hinv : ptInvSqrtProbMatrix (d := d) (fun _ : Fin B ↦ (1 : ℝ)) (Equiv.refl (Fin B)) = 1 := by
    rw [ptInvSqrtProbMatrix_def]
    ext idx₁ idx₂
    by_cases h : idx₁ = idx₂
    · subst h
      simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    · simp [h, Matrix.diagonal_apply_ne, Matrix.one_apply_ne]
  have hmul : ptInvSqrtProbMatrix (d := d) (fun _ : Fin B ↦ (1 : ℝ)) (Equiv.refl (Fin B)) * L *
      ptInvSqrtProbMatrix (d := d) (fun _ : Fin B ↦ (1 : ℝ)) (Equiv.refl (Fin B)) = L := by
    rw [hinv, Matrix.one_mul, Matrix.mul_one]
  congr 1

private lemma continuousOn_ptKeySmoothnessConst {B : ℕ} {d : Fin B → ℕ}
    [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (σ : Equiv.Perm (Fin B)) {δ : ℝ} (hδ : 0 < δ)
    {K : Set (Fin B → ℝ)} (hK : ∀ p ∈ K, ∀ i : Fin B, δ ≤ p i) :
    ContinuousOn (fun p : Fin B → ℝ ↦ ptKeySmoothnessConst L hL p σ) K := by
  let entryFn : BlockIndex B d → BlockIndex B d → (Fin B → ℝ) → ℝ :=
    fun idx₁ idx₂ p ↦ (Real.sqrt (p (σ idx₁.1)))⁻¹ * L idx₁ idx₂ * (Real.sqrt (p (σ idx₂.1)))⁻¹
  have hentry_eq : ∀ (p : Fin B → ℝ) (idx₁ idx₂ : BlockIndex B d),
      (ptInvSqrtProbMatrix (d := d) p σ * L * ptInvSqrtProbMatrix (d := d) p σ) idx₁ idx₂ =
        entryFn idx₁ idx₂ p := by
    intro p idx₁ idx₂
    rw [ptInvSqrtProbMatrix_def, mul_diagonal, diagonal_mul]
  have hinv_cont : ∀ i : Fin B, ContinuousOn (fun p : Fin B → ℝ ↦ (Real.sqrt (p i))⁻¹) K := by
    intro i
    exact ((continuous_apply i).continuousOn.sqrt).inv₀ fun p hp ↦
      (Real.sqrt_pos.2 (hδ.trans_le (hK p hp i))).ne'
  have hentry_cont : ∀ idx₁ idx₂ : BlockIndex B d, ContinuousOn (entryFn idx₁ idx₂) K :=
    fun idx₁ idx₂ ↦ ((hinv_cont (σ idx₁.1)).mul continuousOn_const).mul (hinv_cont (σ idx₂.1))
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  let N : ℝ := (Fintype.card (BlockIndex B d) : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hpair : ∀ pair : BlockIndex B d × BlockIndex B d,
      ∃ δp > 0, ∀ q ∈ K, dist q p < δp →
        dist (entryFn pair.1 pair.2 q) (entryFn pair.1 pair.2 p) < ε / N := by
    intro pair
    exact Metric.continuousWithinAt_iff.1 ((hentry_cont pair.1 pair.2) p hp) (ε / N)
      (div_pos hε hN_pos)
  let δfn : BlockIndex B d × BlockIndex B d → ℝ := fun pair ↦ Classical.choose (hpair pair)
  have hδfn_pos : ∀ pair, 0 < δfn pair := fun pair ↦ (Classical.choose_spec (hpair pair)).1
  have hδfn_spec : ∀ pair q, q ∈ K → dist q p < δfn pair →
      dist (entryFn pair.1 pair.2 q) (entryFn pair.1 pair.2 p) < ε / N :=
    fun pair ↦ (Classical.choose_spec (hpair pair)).2
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δfn
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun pair _ ↦ hδfn_pos pair
  refine ⟨δ₀, hδ₀_pos, fun q hq hdist ↦ ?_⟩
  have hentry_bound : ∀ idx₁ idx₂ : BlockIndex B d,
      ‖(ptInvSqrtProbMatrix (d := d) q σ * L * ptInvSqrtProbMatrix (d := d) q σ) idx₁ idx₂ -
        (ptInvSqrtProbMatrix (d := d) p σ * L * ptInvSqrtProbMatrix (d := d) p σ) idx₁ idx₂‖ ≤
        ε / N := by
    intro idx₁ idx₂
    rw [hentry_eq q idx₁ idx₂, hentry_eq p idx₁ idx₂, Real.norm_eq_abs, ← Real.dist_eq]
    exact (hδfn_spec (idx₁, idx₂) q hq
      (hdist.trans_le (Finset.inf'_le δfn (Finset.mem_univ (idx₁, idx₂))))).le
  have hweyl :=
    (ptInvSqrtProbMatrix_mul_posSemidef (d :=
      d) hL q σ).isHermitian.abs_maxEigenvalue_sub_le_of_entry_le
      (ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ).isHermitian hentry_bound
  rw [Real.dist_eq, ptKeySmoothnessConst_def, ptKeySmoothnessConst_def]
  have hcard_lt : (Fintype.card (BlockIndex B d) : ℝ) < N := lt_add_one _
  calc |(ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL q σ).isHermitian.maxEigenvalue -
        (ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ).isHermitian.maxEigenvalue|
      ≤ (Fintype.card (BlockIndex B d) : ℝ) * (ε / N) := hweyl
    _ < N * (ε / N) := mul_lt_mul_of_pos_right hcard_lt (div_pos hε hN_pos)
    _ = ε := mul_div_cancel₀ ε hN_pos.ne'

/-- **Existence of an optimal PT-sketch schedule for Problem (1)** (`\label{eq:complexity}`,
`example_paper.tex:405–408`): for any positive semidefinite matrix `L` with strictly positive
block smoothness constants `L_b > 0` and positive block costs `c_b > 0`, there exist a permutation
`σStar` and a feasible probability schedule `pStar` attaining the global minimum of
`rptComplexity hL σ p c`. -/
theorem exists_isOptimalPTSchedule {B : ℕ} {d : Fin B → ℕ}
    [Nonempty (Fin B)] [∀ i, Nonempty (Fin (d i))] [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (hL_pos : ∀ b : Fin B, 0 < blockSmoothnessConst hL b)
    {c : Fin B → ℝ} (hc_pos : ∀ b : Fin B, 0 < c b) :
    ∃ (σStar : Equiv.Perm (Fin B)) (pStar : Fin B → ℝ),
      IsOptimalPTSchedule hL c σStar pStar := by
  have hB : 0 < B := Fin.pos (Classical.arbitrary (Fin B))
  let i₀ : Fin B := ⟨0, hB⟩
  let p₁ : Fin B → ℝ := fun _ ↦ 1
  let σ₁ : Equiv.Perm (Fin B) := Equiv.refl (Fin B)
  let C₀ : ℝ := rptComplexity hL σ₁ p₁ c
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀]
    rw [rptComplexity_def]
    exact mul_nonneg (ptKeySmoothnessConst_nonneg L hL p₁ σ₁)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_one (hc_pos (σ₁.symm i)).le)
  have hC₀_add_pos : 0 < C₀ + 1 := by linarith
  let L_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun b : Fin B ↦ blockSmoothnessConst hL b)
  have hL_min_pos : 0 < L_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun b _ ↦ hL_pos b
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hc_min_pos : 0 < c_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun b _ ↦ hc_pos b
  let δ : ℝ := min (1 / 2 : ℝ) (L_min * c_min / (2 * (C₀ + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (div_pos (mul_pos hL_min_pos hc_min_pos) (by positivity))
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ_le_bound : δ ≤ L_min * c_min / (2 * (C₀ + 1)) := min_le_right _ _
  let K : Set (Fin B → ℝ) :=
    {p | (∀ h : 0 < B, p ⟨0, h⟩ = 1) ∧ Antitone p ∧ ∀ i : Fin B, p i ∈ Set.Icc δ 1}
  have hK_eq : K = {p : Fin B → ℝ | p i₀ = 1} ∩
      ((⋂ i : Fin B, ⋂ j : Fin B, ⋂ (_ : i ≤ j), {p : Fin B → ℝ | p j ≤ p i}) ∩
        (⋂ i : Fin B, {p : Fin B → ℝ | δ ≤ p i ∧ p i ≤ 1})) := by
    ext p
    simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Icc]
    constructor
    · rintro ⟨h1, hanti, hIcc⟩
      exact ⟨h1 hB, fun i j hij ↦ hanti hij, hIcc⟩
    · rintro ⟨h1, hanti, hIcc⟩
      exact ⟨fun h ↦ by convert h1 using 2, fun i j hij ↦ hanti i j hij, hIcc⟩
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    refine (isClosed_eq (continuous_apply i₀) continuous_const).inter ?_
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) (continuous_apply i)).inter ?_
    exact isClosed_iInter fun i ↦
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  have hK_sub : K ⊆ Set.univ.pi (fun _ : Fin B ↦ Set.Icc δ 1) :=
    fun p hp i _ ↦ hp.2.2 i
  have hK_compact : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin B ↦ isCompact_Icc) hK_closed hK_sub
  have hp₁_mem : p₁ ∈ K := ⟨fun _ ↦ rfl, antitone_const, fun _ ↦ ⟨hδ_le_one, le_rfl⟩⟩
  have hK_ne : K.Nonempty := ⟨p₁, hp₁_mem⟩
  have hsum_cont : ∀ σ : Equiv.Perm (Fin B),
      ContinuousOn (fun p : Fin B → ℝ ↦ ∑ i : Fin B, p i * c (σ.symm i)) K := by
    intro σ
    generalize hs : (Finset.univ : Finset (Fin B)) = s
    clear hs
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact ((continuous_apply i).continuousOn.mul continuousOn_const).add ih
  have hcont : ∀ σ : Equiv.Perm (Fin B), ContinuousOn (fun p : Fin B →
      ℝ ↦ rptComplexity hL σ p c) K :=
    fun σ ↦ (continuousOn_ptKeySmoothnessConst hL σ hδ_pos fun p hp i ↦ (hp.2.2 i).1).mul
      (hsum_cont σ)
  have hex_p : ∀ σ : Equiv.Perm (Fin B),
      ∃ p ∈ K, IsMinOn (fun q ↦ rptComplexity hL σ q c) K p :=
    fun σ ↦ hK_compact.exists_isMinOn hK_ne (hcont σ)
  let p_opt : Equiv.Perm (Fin B) → (Fin B → ℝ) := fun σ ↦ Classical.choose (hex_p σ)
  have hp_opt_mem : ∀ σ, p_opt σ ∈ K := fun σ ↦ (Classical.choose_spec (hex_p σ)).1
  have hp_opt_min : ∀ σ, IsMinOn (fun q ↦ rptComplexity hL σ q c) K (p_opt σ) :=
    fun σ ↦ (Classical.choose_spec (hex_p σ)).2
  obtain ⟨σStar, _, hσStar_min⟩ := Finset.univ.exists_min_image
    (fun σ : Equiv.Perm (Fin B) ↦ rptComplexity hL σ (p_opt σ) c) Finset.univ_nonempty
  let pStar : Fin B → ℝ := p_opt σStar
  have hpStar_feas : IsFeasiblePTSchedule B pStar :=
    ⟨(hp_opt_mem σStar).1, (hp_opt_mem σStar).2.1,
      fun i ↦ hδ_pos.trans_le ((hp_opt_mem σStar).2.2 i).1⟩
  refine ⟨σStar, pStar, hpStar_feas, fun σ p hp_feas ↦ ?_⟩
  have hp_le_one : ∀ i : Fin B, p i ≤ 1 := by
    intro i
    calc p i ≤ p i₀ := hp_feas.2.1 (Fin.le_def.mpr (Nat.zero_le i.1))
      _ = 1 := hp_feas.1 hB
  by_cases hδ_all : ∀ i : Fin B, δ ≤ p i
  · have hp_mem : p ∈ K := ⟨hp_feas.1, hp_feas.2.1, fun i ↦ ⟨hδ_all i, hp_le_one i⟩⟩
    exact (hσStar_min σ (Finset.mem_univ σ)).trans ((hp_opt_min σ) hp_mem)
  · push Not at hδ_all
    obtain ⟨i₀', hi₀'_lt⟩ := hδ_all
    let b₀ : Fin B := σ.symm i₀'
    have hM_bound := (lem_twoBounds (ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ)).1 b₀
    have hblk := blockSmoothnessConst_ptInvSqrtProbMatrix hL σ p b₀
      (by simpa [b₀] using hp_feas.2.2 i₀')
    simp only [b₀, Equiv.apply_symm_apply] at hblk
    have hLmin_le : L_min / δ ≤ ptKeySmoothnessConst L hL p σ := by
      have h1 : L_min / δ ≤ blockSmoothnessConst hL b₀ / p i₀' := by
        have hL_le : L_min ≤ blockSmoothnessConst hL b₀ :=
          Finset.inf'_le (fun b : Fin B ↦ blockSmoothnessConst hL b) (Finset.mem_univ b₀)
        exact div_le_div₀ (blockSmoothnessConst_nonneg hL b₀) hL_le (hp_feas.2.2 i₀') hi₀'_lt.le
      rw [ptKeySmoothnessConst_def]
      linarith
    have hcost_ge : c_min ≤ ∑ i : Fin B, p i * c (σ.symm i) := by
      have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin B)), 0 ≤ p i * c (σ.symm i) :=
        fun i _ ↦ mul_nonneg (hp_feas.2.2 i).le (hc_pos (σ.symm i)).le
      have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_univ i₀)
      have hc_le : c_min ≤ c (σ.symm i₀) := Finset.inf'_le c (Finset.mem_univ (σ.symm i₀))
      rw [hp_feas.1 hB, one_mul] at hsingle
      exact hc_le.trans hsingle
    have hcomp_ge : (L_min / δ) * c_min ≤ rptComplexity hL σ p c := by
      rw [rptComplexity_def]
      exact mul_le_mul hLmin_le hcost_ge hc_min_pos.le (ptKeySmoothnessConst_nonneg L hL p σ)
    have hdiv_ge : 2 * (C₀ + 1) ≤ (L_min / δ) * c_min := by
      have hLc_pos : 0 < L_min * c_min := mul_pos hL_min_pos hc_min_pos
      have h1 : 2 * (C₀ + 1) ≤ (L_min * c_min) / δ := by
        rw [le_div_iff₀ hδ_pos]
        calc 2 * (C₀ + 1) * δ
            ≤ 2 * (C₀ + 1) * (L_min * c_min / (2 * (C₀ + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le_bound (by positivity)
          _ = L_min * c_min := mul_div_cancel₀ _ (by positivity)
      calc 2 * (C₀ + 1) ≤ (L_min * c_min) / δ := h1
        _ = (L_min / δ) * c_min := by ring
    have hC₀_ge : rptComplexity hL σStar pStar c ≤ C₀ :=
      (hσStar_min σ₁ (Finset.mem_univ σ₁)).trans ((hp_opt_min σ₁) hp₁_mem)
    linarith

/-- **Corollary 1 (`example_paper.tex:446–451`)**: under normalized block costs `∑_b c_b = 1`
(`c_b > 0`) and positive block smoothness constants `L_b > 0` (`example_paper.tex:325`), any
optimal solution `(σStar, pStar)` of Problem (1) (`IsOptimalPTSchedule hL c σStar pStar`)
satisfies `c(P*) ≤ min { λ_max(L), (∑_b √(L_b c_b))^2 }`. -/
theorem cor_optimal_complexity {B : ℕ} {d : Fin B → ℕ}
    [Nonempty (Fin B)] [∀ i, Nonempty (Fin (d i))] [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (hL_pos : ∀ b : Fin B, 0 < blockSmoothnessConst hL b)
    {c : Fin B → ℝ} (hc_pos : ∀ b : Fin B, 0 < c b) (hc_sum : ∑ b : Fin B, c b = 1)
    {σStar : Equiv.Perm (Fin B)} {pStar : Fin B → ℝ}
    (hopt : IsOptimalPTSchedule hL c σStar pStar) :
    rptComplexity hL σStar pStar c ≤
      min hL.isHermitian.maxEigenvalue
        ((∑ b : Fin B, Real.sqrt (blockSmoothnessConst hL b * c b)) ^ 2) := by
  refine le_min ?_ ?_
  · have hunif_feas : IsFeasiblePTSchedule B (fun _ : Fin B ↦ (1 : ℝ)) :=
      ⟨fun _ ↦ rfl, antitone_const, fun _ ↦ zero_lt_one⟩
    have hle := hopt.2 (Equiv.refl (Fin B)) (fun _ ↦ 1) hunif_feas
    have hsum1 : ∑ i : Fin B, (1 : ℝ) * c ((Equiv.refl (Fin B)).symm i) = 1 := by
      simpa using hc_sum
    rw [rptComplexity_def, rptComplexity_def, ptSketch_uniform_keySmoothnessConst, hsum1, mul_one]
      at hle
    exact hle
  · obtain ⟨σ', p', hp'_feas, _, _, hatt⟩ :=
      lem_upperBound_attained (fun b ↦ blockSmoothnessConst hL b) c hL_pos hc_pos
    have hle := hopt.2 σ' p' hp'_feas
    have hupp := (rptComplexity_le_upperBound hL σ' hp'_feas.2.2
      (fun b ↦ (hc_pos b).le)).trans_eq hatt
    exact hle.trans hupp

/-- Existence of a feasible PT-sketch schedule attaining the Corollary 1 complexity bound
`c(P) ≤ min { λ_max(L), (∑_b √(L_b c_b))^2 }`. -/
theorem exists_feasible_ptSchedule_complexity_le {B : ℕ} {d : Fin B → ℕ}
    [Nonempty (Fin B)] [∀ i, Nonempty (Fin (d i))] [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (hL_pos : ∀ b : Fin B, 0 < blockSmoothnessConst hL b)
    {c : Fin B → ℝ} (hc_pos : ∀ b : Fin B, 0 < c b) (hc_sum : ∑ b : Fin B, c b = 1) :
    ∃ (σ : Equiv.Perm (Fin B)) (p : Fin B → ℝ),
      IsFeasiblePTSchedule B p ∧
      rptComplexity hL σ p c ≤
        min hL.isHermitian.maxEigenvalue
          ((∑ b : Fin B, Real.sqrt (blockSmoothnessConst hL b * c b)) ^ 2) := by
  obtain ⟨σStar, pStar, hopt⟩ := exists_isOptimalPTSchedule hL hL_pos hc_pos
  exact ⟨σStar, pStar, hopt.1, cor_optimal_complexity hL hL_pos hc_pos hc_sum hopt⟩

private lemma maxEigenvalue_diagonal_const {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {α : ℝ} (hα : 0 ≤ α) :
    ((PosSemidef.diagonal (d := fun _ : n ↦ α) fun _ ↦ hα).isHermitian).maxEigenvalue = α := by
  let A : Matrix n n ℝ := diagonal fun _ : n ↦ α
  have hA : A.IsHermitian := (PosSemidef.diagonal (d := fun _ : n ↦ α) fun _ ↦ hα).isHermitian
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hr]
    set u : n → ℝ := ⇑(hA.eigenvectorBasis r)
    have hu_eig : A *ᵥ u = (hA.eigenvalues r) • u := hA.mulVec_eigenvectorBasis r
    have hu_norm : dotProduct u u = 1 := by
      have h1 := hA.eigenvectorBasis.norm_eq_one r
      have h2 : dotProduct u u = ‖hA.eigenvectorBasis r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [u, dotProduct, Real.norm_eq_abs, sq]
      rw [h2, h1, one_pow]
    have hAu : A *ᵥ u = α • u := by
      ext i
      simp [A, mulVec_diagonal, smul_eq_mul]
    have heval : hA.eigenvalues r = α := by
      calc hA.eigenvalues r
          = dotProduct u ((hA.eigenvalues r) • u) := by
              rw [dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
        _ = dotProduct u (A *ᵥ u) := by rw [hu_eig]
        _ = dotProduct u (α • u) := by rw [hAu]
        _ = α * dotProduct u u := by rw [dotProduct_smul, smul_eq_mul]
        _ = α := by rw [hu_norm, mul_one]
    exact heval.le
  · obtain ⟨i⟩ := ‹Nonempty n›
    set v : n → ℝ := Pi.single i 1
    have hv_norm : dotProduct v v = 1 := by simp [v, dotProduct, Pi.single_apply]
    have hAv : A *ᵥ v = α • v := by
      ext j
      simp [A, mulVec_diagonal, smul_eq_mul]
    have hq := hA.dotProduct_le_maxEigenvalue_mul v
    rw [hAv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, mul_one] at hq
    exact hq

/-- Non-degenerate witness on `B = 2` with unequal block dimensions `d = ![1, 2]` (3D total
space), `L = diag(16, 1, 1)`, and `c = ![1/5, 4/5]`, verifying `exists_isOptimalPTSchedule`,
`cor_optimal_complexity`, and strict improvement `36 / 5 < 16 = λ_max(L)` over vanilla GD. -/
theorem rpt_optimal_complexity_witness :
    let d : Fin 2 → ℕ := fun i ↦ (if i.1 = 0 then 0 else 1) + 1
    let L : Matrix (BlockIndex 2 d) (BlockIndex 2 d) ℝ :=
      diagonal fun idx ↦ if idx.1 = 0 then 16 else 1
    let c : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    d = ![1, 2] ∧
    ∃ (hL : L.PosSemidef) (σStar : Equiv.Perm (Fin 2)) (pStar : Fin 2 → ℝ),
      IsOptimalPTSchedule hL c σStar pStar ∧
      rptComplexity hL σStar pStar c ≤ 36 / 5 ∧
      (36 / 5 : ℝ) < hL.isHermitian.maxEigenvalue := by
  intro d L c
  refine ⟨by ext i; fin_cases i <;> rfl, ?_⟩
  have hL : L.PosSemidef := PosSemidef.diagonal fun idx ↦ by
    fin_cases idx <;> norm_num [L]
  have hL_blk0 : blockSmoothnessConst hL 0 = 16 := by
    rw [blockSmoothnessConst_def]
    have hdiag : L.submatrix (fun j : Fin (d 0) ↦ ⟨0, j⟩) (fun j : Fin (d 0) ↦ ⟨0, j⟩) =
        diagonal fun _ : Fin (d 0) ↦ (16 : ℝ) := by
      ext j k
      fin_cases j; fin_cases k
      simp [L, d]
    have hcong : (hL.submatrix (fun j : Fin (d 0) ↦ ⟨0, j⟩)).isHermitian.maxEigenvalue =
        ((PosSemidef.diagonal (d := fun _ : Fin (d 0) ↦ (16 : ℝ))
          fun _ ↦ by norm_num).isHermitian).maxEigenvalue := by
      congr 1
    rw [hcong, maxEigenvalue_diagonal_const (by norm_num)]
  have hL_blk1 : blockSmoothnessConst hL 1 = 1 := by
    rw [blockSmoothnessConst_def]
    have hdiag : L.submatrix (fun j : Fin (d 1) ↦ ⟨1, j⟩) (fun j : Fin (d 1) ↦ ⟨1, j⟩) =
        diagonal fun _ : Fin (d 1) ↦ (1 : ℝ) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [L, d]
    have hcong : (hL.submatrix (fun j : Fin (d 1) ↦ ⟨1, j⟩)).isHermitian.maxEigenvalue =
        ((PosSemidef.diagonal (d := fun _ : Fin (d 1) ↦ (1 : ℝ))
          fun _ ↦ by norm_num).isHermitian).maxEigenvalue := by
      congr 1
    rw [hcong, maxEigenvalue_diagonal_const (by norm_num)]
  have hL_pos : ∀ b : Fin 2, 0 < blockSmoothnessConst hL b := by
    intro b
    fin_cases b
    · simp [hL_blk0]
    · simp [hL_blk1]
  have hc_pos : ∀ b : Fin 2, 0 < c b := by
    intro b
    fin_cases b <;> norm_num [c]
  have hc_sum : ∑ b : Fin 2, c b = 1 := by
    simp [c, Fin.sum_univ_two]
    norm_num
  obtain ⟨σStar, pStar, hopt⟩ := exists_isOptimalPTSchedule hL hL_pos hc_pos
  have hcor := cor_optimal_complexity hL hL_pos hc_pos hc_sum hopt
  have hsum_sq : (∑ b : Fin 2, Real.sqrt (blockSmoothnessConst hL b * c b)) ^ 2 = 36 / 5 := by
    rw [Fin.sum_univ_two, hL_blk0, hL_blk1]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs16 : Real.sqrt (16 * (1 / 5 : ℝ)) = 4 / Real.sqrt 5 := by
      rw [show (16 * (1 / 5 : ℝ)) = 4 ^ 2 / 5 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hs4 : Real.sqrt (1 * (4 / 5 : ℝ)) = 2 / Real.sqrt 5 := by
      rw [show (1 * (4 / 5 : ℝ)) = 2 ^ 2 / 5 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hs16, hs4]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (4 / Real.sqrt 5 + 2 / Real.sqrt 5) ^ 2
        = 36 / Real.sqrt 5 ^ 2 := by ring
      _ = 36 / 5 := by rw [hsq5]
  have hL_max_ge : (16 : ℝ) ≤ hL.isHermitian.maxEigenvalue := by
    let idx0 : BlockIndex 2 d := ⟨0, ⟨0, by simp [d]⟩⟩
    set v : BlockIndex 2 d → ℝ := Pi.single idx0 1
    have hv_norm : dotProduct v v = 1 := by simp [v, dotProduct, Pi.single_apply]
    have hv_quad : dotProduct v (L *ᵥ v) = 16 := by
      simp [v, L, idx0, dotProduct, mulVec_diagonal, Pi.single_apply]
    have hq := hL.isHermitian.dotProduct_le_maxEigenvalue_mul v
    rw [hv_quad, hv_norm, mul_one] at hq
    exact hq
  refine ⟨hL, σStar, pStar, hopt, ?_, by linarith⟩
  rw [hsum_sq] at hcor
  exact hcor.trans (min_le_right _ _)

end OptimalScheduleAndCorollary

end Papers.arxiv_2306_03626

end
