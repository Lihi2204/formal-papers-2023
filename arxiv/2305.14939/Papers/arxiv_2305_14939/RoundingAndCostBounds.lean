module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianzhou Luo, Dingchuan Yang, Ke Wei,
   "Improved Complexity Analysis of the Sinkhorn and Greenkhorn Algorithms for Optimal
   Transport", arXiv:2305.14939, https://arxiv.org/abs/2305.14939. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14939.Defs
public import Papers.arxiv_2305_14939.KantorovichAndPinsker

/-!
# Matrix Rounding Feasibility, Perturbation Bounds, and Kantorovich Cost Error

This module formalizes feasibility and the `ℓ₁` perturbation bound for the Altschuler–Weed–Rigollet
rounding scheme, together with the Kantorovich transport cost error bounds
and `ε`-accuracy parameter choices for Sinkhorn and Greenkhorn, including rectangular
variants supporting positive-support reductions under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_14939.roundMatrix_isTransportPlan`,
  `Papers.arxiv_2305_14939.roundMatrix_l1_error`: transport-plan feasibility and `ℓ₁` error
  bound.
* `Papers.arxiv_2305_14939.diagScaling_rounding_cost_bound_rect`: rectangular suboptimality
  bound for any positive diagonal scaling of `gibbsKernel C γ`.
* `Papers.arxiv_2305_14939.sinkhorn_rounding_cost_bound`,
  `sinkhorn_eps_accuracy_params`: Sinkhorn suboptimality bound and `ε`-accuracy parameter choice.
* `Papers.arxiv_2305_14939.greenkhorn_rounding_cost_bound`,
  `greenkhorn_eps_accuracy_params`: Greenkhorn suboptimality bound and `ε`-accuracy parameter
  choice.

## Source correspondence

* Section 2, Section 3, and Appendices A–B: all results in this
  module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section RoundingBounds

variable {ι κ : Type*}

private theorem roundRowScale_bounds [Fintype κ] (P : Matrix ι κ ℝ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ι) :
    0 ≤ roundRowScale P a i ∧ roundRowScale P a i ≤ 1 := by
  rw [roundRowScale_def]
  split_ifs with h
  · have hrow : 0 < rowSums P i := lt_of_le_of_lt (ha i) h
    exact ⟨div_nonneg (ha i) hrow.le, (div_le_one hrow).mpr h.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem roundStepOne_bounds [Fintype κ] {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ι) (j : κ) :
    0 ≤ roundStepOne P a i j ∧ roundStepOne P a i j ≤ P i j := by
  rw [roundStepOne_apply]
  obtain ⟨hx0, hx1⟩ := roundRowScale_bounds P ha i
  exact ⟨mul_nonneg hx0 (hP i j), mul_le_of_le_one_left (hP i j) hx1⟩

private theorem rowSums_roundStepOne [Fintype κ] {P : Matrix ι κ ℝ}
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ι) :
    rowSums (roundStepOne P a) i = min (rowSums P i) (a i) := by
  rw [rowSums_apply]
  simp only [roundStepOne_apply]
  rw [← Finset.mul_sum, ← rowSums_apply, roundRowScale_def]
  split_ifs with h
  · have hrow : 0 < rowSums P i := lt_of_le_of_lt (ha i) h
    rw [div_mul_cancel₀ _ hrow.ne', min_eq_right h.le]
  · rw [one_mul, min_eq_left (not_lt.mp h)]

private theorem roundColScale_bounds [Fintype ι] (P' : Matrix ι κ ℝ)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (j : κ) :
    0 ≤ roundColScale P' b j ∧ roundColScale P' b j ≤ 1 := by
  rw [roundColScale_def]
  split_ifs with h
  · have hcol : 0 < colSums P' j := lt_of_le_of_lt (hb j) h
    exact ⟨div_nonneg (hb j) hcol.le, (div_le_one hcol).mpr h.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem roundStepTwo_bounds [Fintype ι] [Fintype κ] {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (i : ι) (j : κ) :
    0 ≤ roundStepTwo P a b i j ∧ roundStepTwo P a b i j ≤ roundStepOne P a i j := by
  rw [roundStepTwo_apply]
  have hP' : ∀ i' j', 0 ≤ roundStepOne P a i' j' := fun i' j' ↦ (roundStepOne_bounds hP ha i' j').1
  obtain ⟨hy0, hy1⟩ := roundColScale_bounds (roundStepOne P a) hb j
  exact ⟨mul_nonneg (hP' i j) hy0, mul_le_of_le_one_right (hP' i j) hy1⟩

private theorem colSums_roundStepTwo [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ)
    (a : ι → ℝ) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (j : κ) :
    colSums (roundStepTwo P a b) j = min (colSums (roundStepOne P a) j) (b j) := by
  rw [colSums_apply]
  simp only [roundStepTwo_apply]
  rw [← Finset.sum_mul, ← colSums_apply, roundColScale_def]
  split_ifs with h
  · have hcol : 0 < colSums (roundStepOne P a) j := lt_of_le_of_lt (hb j) h
    rw [mul_div_cancel₀ _ hcol.ne', min_eq_right h.le]
  · rw [mul_one, min_eq_left (not_lt.mp h)]

private theorem rowSums_roundStepTwo_le [Fintype ι] [Fintype κ] {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (i : ι) :
    rowSums (roundStepTwo P a b) i ≤ a i := by
  calc rowSums (roundStepTwo P a b) i
      ≤ rowSums (roundStepOne P a) i := by
        rw [rowSums_apply, rowSums_apply]
        exact Finset.sum_le_sum fun j _ ↦ (roundStepTwo_bounds hP ha hb i j).2
    _ = min (rowSums P i) (a i) := rowSums_roundStepOne ha i
    _ ≤ a i := min_le_right _ _

private theorem deltaA_deltaB_l1Norm [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hmass : ∑ i, a i = ∑ j, b j)
    {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    l1NormVec (fun i ↦ a i - rowSums (roundStepTwo P a b) i) =
      (∑ i, a i) - ∑ i, ∑ j, roundStepTwo P a b i j ∧
    l1NormVec (fun j ↦ b j - colSums (roundStepTwo P a b) j) =
      (∑ i, a i) - ∑ i, ∑ j, roundStepTwo P a b i j := by
  have hda : ∀ i, 0 ≤ a i - rowSums (roundStepTwo P a b) i := fun i ↦
    sub_nonneg.mpr (rowSums_roundStepTwo_le hP ha hb i)
  have hdb : ∀ j, 0 ≤ b j - colSums (roundStepTwo P a b) j := fun j ↦ by
    rw [colSums_roundStepTwo P a hb j]
    exact sub_nonneg.mpr (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · rw [l1NormVec_eq_sum_of_nonneg hda, Finset.sum_sub_distrib]
    simp only [rowSums_apply]
  · rw [l1NormVec_eq_sum_of_nonneg hdb, Finset.sum_sub_distrib, ← hmass]
    simp only [colSums_apply]
    rw [Finset.sum_comm]

/-- For nonnegative vectors `a` and `b` of equal total mass and any entrywise nonnegative
matrix `P`, the rounded matrix `roundMatrix P a b` is a transport plan with marginals `a` and
`b`. -/
theorem roundMatrix_isTransportPlan [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hmass : ∑ i, a i = ∑ j, b j)
    {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    IsTransportPlan a b (roundMatrix P a b) := by
  let P'' := roundStepTwo P a b
  let dA : ι → ℝ := fun i ↦ a i - rowSums P'' i
  let dB : κ → ℝ := fun j ↦ b j - colSums P'' j
  let L : ℝ := l1NormVec dA
  have hda : ∀ i, 0 ≤ dA i := fun i ↦ sub_nonneg.mpr (rowSums_roundStepTwo_le hP ha hb i)
  have hdb : ∀ j, 0 ≤ dB j := fun j ↦ by
    dsimp [dB, P'']
    rw [colSums_roundStepTwo P a hb j]
    exact sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨hLA, hLB⟩ := deltaA_deltaB_l1Norm ha hb hmass hP
  have hsumA : ∑ i, dA i = L := (l1NormVec_eq_sum_of_nonneg hda).symm
  have hsumB : ∑ j, dB j = L := (l1NormVec_eq_sum_of_nonneg hdb).symm.trans (hLB.trans hLA.symm)
  rw [isTransportPlan_iff, Matrix.hasMarginals_def]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [roundMatrix_apply]
    exact add_nonneg (roundStepTwo_bounds hP ha hb i j).1
      (div_nonneg (mul_nonneg (hda i) (hdb j)) (l1NormVec_nonneg dA))
  · simp only [roundMatrix_apply, Finset.sum_add_distrib, ← rowSums_apply]
    change rowSums P'' i + ∑ j, dA i * dB j / L = a i
    have hmul : ∑ j, dA i * dB j / L = dA i * (∑ j, dB j) / L := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmul, hsumB]
    by_cases hL0 : L = 0
    · have hda0 : dA i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hda i').mp (hsumA.trans hL0) i
          (Finset.mem_univ i)
      simp only [hL0, div_zero, add_zero]
      exact (sub_eq_zero.mp hda0).symm
    · rw [mul_div_cancel_right₀ _ hL0]
      dsimp [dA]
      ring
  · simp only [roundMatrix_apply, Finset.sum_add_distrib, ← colSums_apply]
    change colSums P'' j + ∑ i, dA i * dB j / L = b j
    have hmul : ∑ i, dA i * dB j / L = (∑ i, dA i) * dB j / L := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [hmul, hsumA]
    by_cases hL0 : L = 0
    · have hdb0 : dB j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hdb j').mp (hsumB.trans hL0) j
          (Finset.mem_univ j)
      simp only [hL0, div_zero, add_zero]
      exact (sub_eq_zero.mp hdb0).symm
    · rw [mul_div_cancel_left₀ _ hL0]
      dsimp [dB]
      ring

/-- Rounding `ℓ₁` error bound: for nonnegative vectors `a` and `b` of equal total mass and any
entrywise nonnegative matrix `P`, `‖P - roundMatrix P a b‖₁ ≤ 2 * (‖P 1 - a‖₁ + ‖Pᵀ 1 - b‖₁)`. -/
theorem roundMatrix_l1_error [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hmass : ∑ i, a i = ∑ j, b j)
    {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    l1NormMat (P - roundMatrix P a b) ≤ 2 * marginalError P a b := by
  let P' := roundStepOne P a
  let P'' := roundStepTwo P a b
  let dA : ι → ℝ := fun i ↦ a i - rowSums P'' i
  let dB : κ → ℝ := fun j ↦ b j - colSums P'' j
  let L : ℝ := l1NormVec dA
  have hda : ∀ i, 0 ≤ dA i := fun i ↦ sub_nonneg.mpr (rowSums_roundStepTwo_le hP ha hb i)
  have hdb : ∀ j, 0 ≤ dB j := fun j ↦ by
    dsimp [dB, P'']
    rw [colSums_roundStepTwo P a hb j]
    exact sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨hLA, hLB⟩ := deltaA_deltaB_l1Norm ha hb hmass hP
  have hsumA : ∑ i, dA i = L := (l1NormVec_eq_sum_of_nonneg hda).symm
  have hsumB : ∑ j, dB j = L := (l1NormVec_eq_sum_of_nonneg hdb).symm.trans (hLB.trans hLA.symm)
  have hdiff_hat : l1NormMat (roundMatrix P a b - P'') = L := by
    rw [l1NormMat_def]
    have hnonneg : ∀ i j, 0 ≤ (roundMatrix P a b - P'') i j := fun i j ↦ by
      rw [Matrix.sub_apply, roundMatrix_apply]
      change 0 ≤ P'' i j + dA i * dB j / L - P'' i j
      rw [add_sub_cancel_left]
      exact div_nonneg (mul_nonneg (hda i) (hdb j)) (l1NormVec_nonneg dA)
    simp_rw [fun i j ↦ abs_of_nonneg (hnonneg i j), Matrix.sub_apply, roundMatrix_apply]
    change ∑ i, ∑ j, (P'' i j + dA i * dB j / L - P'' i j) = L
    simp only [add_sub_cancel_left, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hsumB,
      hsumA]
    by_cases hL0 : L = 0
    · simp [hL0]
    · exact mul_inv_cancel_right₀ hL0 L
  have hP_ge_P' : ∀ i j, P' i j ≤ P i j := fun i j ↦ (roundStepOne_bounds hP ha i j).2
  have hP'_ge_P'' : ∀ i j, P'' i j ≤ P' i j := fun i j ↦ (roundStepTwo_bounds hP ha hb i j).2
  have hP_ge_P'' : ∀ i j, P'' i j ≤ P i j := fun i j ↦ (hP'_ge_P'' i j).trans (hP_ge_P' i j)
  have hdiff_PP'' : l1NormMat (P - P'') = l1NormMat (P - P') + l1NormMat (P' - P'') := by
    rw [l1NormMat_def, l1NormMat_def, l1NormMat_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hP_ge_P'' i j)),
      abs_of_nonneg (sub_nonneg.mpr (hP_ge_P' i j)),
      abs_of_nonneg (sub_nonneg.mpr (hP'_ge_P'' i j))]
    ring
  have hdiff_PP''_sum : l1NormMat (P - P'') =
      (∑ i, ∑ j, P i j) - ∑ i, ∑ j, P'' i j := by
    rw [l1NormMat_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.sub_apply]; exact abs_of_nonneg (sub_nonneg.mpr (hP_ge_P'' i j))
  have htri : l1NormMat (P - roundMatrix P a b) ≤
      l1NormMat (P - P'') + l1NormMat (roundMatrix P a b - P'') := by
    rw [l1NormMat_def, l1NormMat_def, l1NormMat_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.sub_apply]
    simpa only [abs_sub_comm (roundMatrix P a b i j) (P'' i j)] using
      abs_sub_le (P i j) (P'' i j) (roundMatrix P a b i j)
  have hPP' : 2 * l1NormMat (P - P') + (∑ i, a i) - ∑ i, ∑ j, P i j =
      l1NormVec (fun i ↦ rowSums P i - a i) := by
    have h1 : l1NormMat (P - P') = ∑ i, (rowSums P i - rowSums P' i) := by
      rw [l1NormMat_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rowSums_apply, rowSums_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.sub_apply]; exact abs_of_nonneg (sub_nonneg.mpr (hP_ge_P' i j))
    have hsumP : ∑ i, ∑ j, P i j = ∑ i, rowSums P i :=
      Finset.sum_congr rfl fun i _ ↦ (rowSums_apply P i).symm
    rw [h1, hsumP, l1NormVec_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowSums_roundStepOne ha i]
    rcases le_total (rowSums P i) (a i) with hle | hge
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; ring
  have hP'P'' : l1NormMat (P' - P'') ≤ l1NormVec (fun j ↦ colSums P j - b j) := by
    have h1 : l1NormMat (P' - P'') = ∑ j, (colSums P' j - colSums P'' j) := by
      rw [l1NormMat_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [colSums_apply, colSums_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Matrix.sub_apply]; exact abs_of_nonneg (sub_nonneg.mpr (hP'_ge_P'' i j))
    rw [h1, l1NormVec_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcol_le : colSums P' j ≤ colSums P j := by
      rw [colSums_apply, colSums_apply]; exact Finset.sum_le_sum fun i _ ↦ hP_ge_P' i j
    rw [colSums_roundStepTwo P a hb j]
    rcases le_total (colSums P' j) (b j) with hle | hge
    · rw [min_eq_left hle, sub_self]; exact abs_nonneg _
    · rw [min_eq_right hge]; exact (sub_le_sub_right hcol_le (b j)).trans (le_abs_self _)
  rw [marginalError_def]
  have hl1_nonneg : 0 ≤ l1NormVec (fun i ↦ rowSums P i - a i) := l1NormVec_nonneg _
  linarith [htri, hdiff_hat, hLA, hdiff_PP'', hdiff_PP''_sum, hPP', hP'P'']

end RoundingBounds

section ComplexityCostBounds

variable {ι κ : Type*}

private theorem matInner_roundMatrix_sub_le [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hmass : ∑ i, a i = ∑ j, b j)
    {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    matInner C (roundMatrix P a b) - matInner C P ≤ 2 * marginalError P a b * linftyNormMat C := by
  have hsub : matInner C (roundMatrix P a b) - matInner C P =
      matInner C (roundMatrix P a b - P) := by
    simp only [matInner_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hholder : matInner C (roundMatrix P a b - P) ≤
      linftyNormMat C * l1NormMat (P - roundMatrix P a b) := by
    rw [matInner_def, l1NormMat_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.sub_apply]
    calc C i j * (roundMatrix P a b i j - P i j)
        ≤ |C i j * (roundMatrix P a b i j - P i j)| := le_abs_self _
      _ = |C i j| * |P i j - roundMatrix P a b i j| := by rw [abs_mul, abs_sub_comm]
      _ ≤ linftyNormMat C * |P i j - roundMatrix P a b i j| :=
          mul_le_mul_of_nonneg_right (abs_le_linftyNormMat C i j) (abs_nonneg _)
  rw [hsub]
  calc matInner C (roundMatrix P a b - P)
      ≤ linftyNormMat C * l1NormMat (P - roundMatrix P a b) := hholder
    _ ≤ linftyNormMat C * (2 * marginalError P a b) :=
        mul_le_mul_of_nonneg_left (roundMatrix_l1_error ha hb hmass hP) (linftyNormMat_nonneg C)
    _ = 2 * marginalError P a b * linftyNormMat C := by ring

/-- Any positive diagonal scaling `B = diag(u) K diag(v)` of the Gibbs kernel `K = exp(-C / γ)`
minimizes the entropic primal objective `entropicPrimalObj C γ` over all transport plans sharing
its marginals `(rowSums B, colSums B)` (Appendix A, `\eqref{eq:tmp_ke02}`). -/
theorem diagScaling_isMin_entropicPrimalObj [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) {u : ι → ℝ} {v : κ → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    let B := diagScalingMat (gibbsKernel C γ) u v
    ∀ Q : Matrix ι κ ℝ, IsTransportPlan (rowSums B) (colSums B) Q →
      entropicPrimalObj C γ B ≤ entropicPrimalObj C γ Q := by
  intro B Q hQ
  obtain ⟨hQ0, hQ_marg⟩ := (isTransportPlan_iff _ _ _).1 hQ
  have hB_marg : Matrix.HasMarginals B (rowSums B) (colSums B) :=
    (Matrix.hasMarginals_def _ _ _).2
      ⟨fun i ↦ (rowSums_apply B i).symm, fun j ↦ (colSums_apply B j).symm⟩
  have hB_scal : Matrix.IsDiagonalScaling B (gibbsKernel C γ) u v :=
    (Matrix.isDiagonalScaling_def _ _ _ _).2 fun i j ↦ diagScalingMat_apply _ u v i j
  have hrel := hB_scal.relEntropy_le (gibbsKernel_pos C γ) hu hv hB_marg hQ0 hQ_marg
  rw [entropicPrimalObj_eq_relEntropy C hγ B, entropicPrimalObj_eq_relEntropy C hγ Q,
    hB_marg.sum_sum_eq, hQ_marg.sum_sum_eq]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hrel hγ.le) _

/-- Rectangular Kantorovich rounding cost bound for any positive diagonal scaling
`B = diag(u) K diag(v)` with `K = exp(-C / γ)`. -/
theorem diagScaling_rounding_cost_bound_rect [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {Pstar : Matrix ι κ ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {u : ι → ℝ} {v : κ → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    let B := diagScalingMat (gibbsKernel C γ) u v
    matInner C (roundMatrix B a b) ≤
      matInner C Pstar +
        l1NormMat B * γ * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) +
        4 * marginalError B a b * linftyNormMat C := by
  intro B
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  have hB_pos : ∀ i j, 0 < B i j := fun i j ↦ by
    dsimp [B]; rw [diagScalingMat_apply]
    exact mul_pos (mul_pos (hu i) (gibbsKernel_pos C γ i j)) (hv j)
  have hB_nonneg : ∀ i j, 0 ≤ B i j := fun i j ↦ (hB_pos i j).le
  let S : ℝ := l1NormMat B
  have hS_eq : S = ∑ i, ∑ j, B i j := l1NormMat_eq_sum_of_nonneg hB_nonneg
  have hS_pos : 0 < S := hS_eq ▸ Finset.sum_pos
    (fun i _ ↦ Finset.sum_pos (fun j _ ↦ hB_pos i j) Finset.univ_nonempty) Finset.univ_nonempty
  obtain ⟨hPstar_plan, _⟩ := (isKantorovichOptimal_iff C a b Pstar).1 hPstar
  obtain ⟨hPstar_nonneg, hPstar_marg⟩ := (isTransportPlan_iff a b Pstar).1 hPstar_plan
  have hB_marg : Matrix.HasMarginals B (rowSums B) (colSums B) :=
    (Matrix.hasMarginals_def _ _ _).2
      ⟨fun i ↦ (rowSums_apply B i).symm, fun j ↦ (colSums_apply B j).symm⟩
  have hrowB_nonneg : ∀ i, 0 ≤ rowSums B i := fun i ↦ by
    rw [rowSums_apply]; exact Finset.sum_nonneg fun j _ ↦ hB_nonneg i j
  have hcolB_nonneg : ∀ j, 0 ≤ colSums B j := fun j ↦ by
    rw [colSums_apply]; exact Finset.sum_nonneg fun i _ ↦ hB_nonneg i j
  let Bhat := roundMatrix B a b
  let Phat := roundMatrix Pstar (rowSums B) (colSums B)
  have hPhat_plan := roundMatrix_isTransportPlan (a := rowSums B) (b := colSums B)
    hrowB_nonneg hcolB_nonneg hB_marg.sum_eq hPstar_nonneg
  obtain ⟨hPhat_nonneg, hPhat_marg⟩ := (isTransportPlan_iff _ _ _).1 hPhat_plan
  have hB_diff := matInner_roundMatrix_sub_le C (fun i ↦ (ha_pos i).le) (fun j ↦ (hb_pos j).le)
    (ha_sum.trans hb_sum.symm) hB_nonneg
  have hP_err_eq : marginalError Pstar (rowSums B) (colSums B) = marginalError B a b := by
    rw [marginalError_def, marginalError_def, l1NormVec_def, l1NormVec_def, l1NormVec_def,
      l1NormVec_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rowSums_apply, (Matrix.hasMarginals_def _ _ _).1 hPstar_marg |>.1 i, abs_sub_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [colSums_apply, (Matrix.hasMarginals_def _ _ _).1 hPstar_marg |>.2 j, abs_sub_comm]
  have hP_diff := matInner_roundMatrix_sub_le C (a := rowSums B) (b := colSums B)
    hrowB_nonneg hcolB_nonneg hB_marg.sum_eq hPstar_nonneg
  rw [hP_err_eq] at hP_diff
  have hsum_Phat : ∑ i, ∑ j, Phat i j = S := by
    rw [hPhat_marg.sum_sum_eq, hS_eq]; exact Finset.sum_congr rfl fun i _ ↦ rowSums_apply B i
  have hprimal_le : matInner C B - γ * discreteEntropy B ≤
      matInner C Phat - γ * discreteEntropy Phat := by
    rw [← entropicPrimalObj_def, ← entropicPrimalObj_def]
    exact diagScaling_isMin_entropicPrimalObj C hγ hu hv Phat hPhat_plan
  have hPhat_log_le : ∑ i, ∑ j, Phat i j * Real.log (Phat i j) ≤ S * Real.log S := by
    have hcell : ∀ i j, Phat i j * Real.log (Phat i j) ≤ Phat i j * Real.log S := fun i j ↦ by
      rcases eq_or_lt_of_le (hPhat_nonneg i j) with h0 | hpos
      · have h0' : Phat i j = 0 := h0.symm
        rw [h0']; simp
      · have hle : Phat i j ≤ S := by
          rw [← hsum_Phat]
          exact (Finset.single_le_sum (fun j' _ ↦ hPhat_nonneg i j') (Finset.mem_univ j)).trans
            (Finset.single_le_sum
              (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hPhat_nonneg i' j') (Finset.mem_univ i))
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) hpos.le
    calc ∑ i, ∑ j, Phat i j * Real.log (Phat i j)
        ≤ ∑ i, ∑ j, Phat i j * Real.log S :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell i j
      _ = (∑ i, ∑ j, Phat i j) * Real.log S := by simp_rw [← Finset.sum_mul]
      _ = S * Real.log S := by rw [hsum_Phat]
  have hB_log_ge :
      S * (Real.log S - Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) ≤
        ∑ i, ∑ j, B i j * Real.log (B i j) := by
    have hcard_i : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_k : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    let N : ℝ := (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)
    have hN_pos : 0 < N := mul_pos hcard_i hcard_k
    let U : Matrix ι κ ℝ := Matrix.of fun _ _ ↦ S / N
    have hU_mass : ∑ i, ∑ j, B i j = ∑ i, ∑ j, U i j := by
      rw [← hS_eq]
      simp only [U, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [N]; field_simp
    have hgibbs := Matrix.relEntropy_nonneg hB_nonneg
      (fun i j ↦ show 0 < U i j by simp only [U, Matrix.of_apply]; exact div_pos hS_pos hN_pos)
      hU_mass
    rw [Matrix.relEntropy_def] at hgibbs
    have hU_sum : ∑ i, ∑ j, B i j * Real.log (U i j) = S * (Real.log S - Real.log N) := by
      simp only [U, Matrix.of_apply, ← Finset.sum_mul, ← hS_eq]
      congr 1; rw [Real.log_div hS_pos.ne' hN_pos.ne']
    simp only [Finset.sum_sub_distrib, hU_sum] at hgibbs
    linarith
  have hent_diff :
      discreteEntropy B - discreteEntropy Phat ≤
        S * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
    rw [discreteEntropy_def, discreteEntropy_def]
    have hB_ent : ∑ i, ∑ j, B i j * (Real.log (B i j) - 1) =
        (∑ i, ∑ j, B i j * Real.log (B i j)) - S := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← hS_eq]
    have hPhat_ent : ∑ i, ∑ j, Phat i j * (Real.log (Phat i j) - 1) =
        (∑ i, ∑ j, Phat i j * Real.log (Phat i j)) - S := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← hsum_Phat]
    rw [hB_ent, hPhat_ent]; linarith
  have hγ_ent : γ * (discreteEntropy B - discreteEntropy Phat) ≤
      S * γ * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
    calc γ * (discreteEntropy B - discreteEntropy Phat)
        ≤ γ * (S * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) :=
          mul_le_mul_of_nonneg_left hent_diff hγ.le
      _ = S * γ * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by ring
  change matInner C Bhat ≤
    matInner C Pstar + S * γ * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) +
      4 * marginalError B a b * linftyNormMat C
  linarith

private theorem diagScaling_rounding_cost_bound [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    (C : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ)
    {Pstar : Matrix ι ι ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    let B := diagScalingMat (gibbsKernel C γ) u v
    matInner C (roundMatrix B a b) ≤
      matInner C Pstar + 2 * l1NormMat B * γ * Real.log (Fintype.card ι) +
        4 * marginalError B a b * linftyNormMat C := by
  have h := diagScaling_rounding_cost_bound_rect ha hb C hγ hPstar hu hv
  have hcard : (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) ^ 2 := by ring
  dsimp only at h ⊢
  rw [hcard, Real.log_pow] at h
  push_cast at h
  linarith

/-- Kantorovich cost suboptimality bound for a rounded probability matrix `B = diag(u) K diag(v)`
with `‖B‖₁ = 1` and Gibbs kernel `K = exp(-C / γ)` (Lemma 2.2). -/
theorem sinkhorn_rounding_cost_bound [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    (C : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ)
    {Pstar : Matrix ι ι ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hB1 : l1NormMat (diagScalingMat (gibbsKernel C γ) u v) = 1) :
    let B := diagScalingMat (gibbsKernel C γ) u v
    matInner C (roundMatrix B a b) ≤
      matInner C Pstar + 2 * γ * Real.log (Fintype.card ι) +
        4 * marginalError B a b * linftyNormMat C := by
  have h := diagScaling_rounding_cost_bound ha hb C hγ hPstar hu hv
  dsimp only at h ⊢
  rw [hB1, mul_one] at h
  exact h

/-- Parameter choice `γ = ε / (4 log n)` and `δ = ε / (8 ‖C‖_∞)` guaranteeing `ε`-accurate
Kantorovich transport cost for a rounded normalized Gibbs scaling `B` with marginal error at most
`δ` (Remark 2.3). -/
theorem sinkhorn_eps_accuracy_params [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    (C : Matrix ι ι ℝ) {Pstar : Matrix ι ι ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    {ε γ δ : ℝ} (hn : 2 ≤ Fintype.card ι) (hε : 0 < ε) (hC : 0 < linftyNormMat C)
    (hγ_eq : γ = ε / (4 * Real.log (Fintype.card ι)))
    (hδ_eq : δ = ε / (8 * linftyNormMat C))
    (hB1 : l1NormMat (diagScalingMat (gibbsKernel C γ) u v) = 1)
    (hB_err : marginalError (diagScalingMat (gibbsKernel C γ) u v) a b ≤ δ) :
    matInner C (roundMatrix (diagScalingMat (gibbsKernel C γ) u v) a b) ≤
      matInner C Pstar + ε := by
  have hn1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlog_pos : 0 < Real.log (Fintype.card ι) := Real.log_pos hn1
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hbound := sinkhorn_rounding_cost_bound ha hb C hγ_pos hPstar hu hv hB1
  dsimp only at hbound
  have hterm1 : 2 * γ * Real.log (Fintype.card ι) = ε / 2 := by rw [hγ_eq]; field_simp; ring
  have hterm2 : 4 * marginalError (diagScalingMat (gibbsKernel C γ) u v) a b * linftyNormMat C ≤
      ε / 2 := by
    calc 4 * marginalError (diagScalingMat (gibbsKernel C γ) u v) a b * linftyNormMat C
        ≤ 4 * δ * linftyNormMat C := by gcongr
      _ = ε / 2 := by rw [hδ_eq]; field_simp; ring
  linarith

/-- Kantorovich cost suboptimality bound for a rounded unnormalized Gibbs scaling
`B = diag(u) K diag(v)` with `K = exp(-C / γ)` (Lemma 3.1). -/
theorem greenkhorn_rounding_cost_bound [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    (C : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ)
    {Pstar : Matrix ι ι ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    let B := diagScalingMat (gibbsKernel C γ) u v
    matInner C (roundMatrix B a b) ≤
      matInner C Pstar + (2 + marginalError B a b) * γ * Real.log (Fintype.card ι) +
        4 * marginalError B a b * linftyNormMat C := by
  intro B
  obtain ⟨_, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨_, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  have hB_sum : l1NormMat B = ∑ i, ∑ j, B i j := l1NormMat_eq_sum_of_nonneg fun i j ↦ by
    dsimp [B]; rw [diagScalingMat_apply]
    exact (mul_pos (mul_pos (hu i) (gibbsKernel_pos C γ i j)) (hv j)).le
  have hB_row : l1NormMat B ≤ 1 + l1NormVec (fun i ↦ rowSums B i - a i) := by
    have hsum : l1NormMat B = (∑ i, a i) + ∑ i, (rowSums B i - a i) := by
      rw [hB_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [rowSums_apply]; ring
    have hle : ∑ i, (rowSums B i - a i) ≤ l1NormVec (fun i ↦ rowSums B i - a i) := by
      rw [l1NormVec_def]; exact Finset.sum_le_sum fun i _ ↦ le_abs_self _
    linarith [hsum, ha_sum, hle]
  have hB_col : l1NormMat B ≤ 1 + l1NormVec (fun j ↦ colSums B j - b j) := by
    have hsum : l1NormMat B = (∑ j, b j) + ∑ j, (colSums B j - b j) := by
      rw [hB_sum, Finset.sum_comm (f := fun i j ↦ B i j), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [colSums_apply]; ring
    have hle : ∑ j, (colSums B j - b j) ≤ l1NormVec (fun j ↦ colSums B j - b j) := by
      rw [l1NormVec_def]; exact Finset.sum_le_sum fun j _ ↦ le_abs_self _
    linarith [hsum, hb_sum, hle]
  have h2B : 2 * l1NormMat B ≤ 2 + marginalError B a b := by rw [marginalError_def]; linarith
  have hγlog : 0 ≤ γ * Real.log (Fintype.card ι) :=
    mul_nonneg hγ.le (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
  have hbase := diagScaling_rounding_cost_bound ha hb C hγ hPstar hu hv
  dsimp only at hbase
  have hmul := mul_le_mul_of_nonneg_right h2B hγlog
  linarith

/-- Parameter choice `γ = ε / (6 log n)` and `δ = min 1 (ε / (8 ‖C‖_∞))` guaranteeing
`ε`-accurate Kantorovich transport cost for a rounded unnormalized Gibbs scaling `B` with
marginal error at most `δ` (Remark 3.2). -/
theorem greenkhorn_eps_accuracy_params [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    (C : Matrix ι ι ℝ) {Pstar : Matrix ι ι ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    {ε γ δ : ℝ} (hn : 2 ≤ Fintype.card ι) (hε : 0 < ε) (hC : 0 < linftyNormMat C)
    (hγ_eq : γ = ε / (6 * Real.log (Fintype.card ι)))
    (hδ_eq : δ = min 1 (ε / (8 * linftyNormMat C)))
    (hB_err : marginalError (diagScalingMat (gibbsKernel C γ) u v) a b ≤ δ) :
    matInner C (roundMatrix (diagScalingMat (gibbsKernel C γ) u v) a b) ≤
      matInner C Pstar + ε := by
  have hn1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlog_pos : 0 < Real.log (Fintype.card ι) := Real.log_pos hn1
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hbound := greenkhorn_rounding_cost_bound ha hb C hγ_pos hPstar hu hv
  dsimp only at hbound
  have herr_le_one : marginalError (diagScalingMat (gibbsKernel C γ) u v) a b ≤ 1 :=
    hB_err.trans (hδ_eq ▸ min_le_left _ _)
  have herr_le_eps : marginalError (diagScalingMat (gibbsKernel C γ) u v) a b ≤
      ε / (8 * linftyNormMat C) := hB_err.trans (hδ_eq ▸ min_le_right _ _)
  have hterm1 : (2 + marginalError (diagScalingMat (gibbsKernel C γ) u v) a b) * γ *
      Real.log (Fintype.card ι) ≤ ε / 2 := by
    calc (2 + marginalError (diagScalingMat (gibbsKernel C γ) u v) a b) * γ *
          Real.log (Fintype.card ι)
        ≤ (2 + 1) * γ * Real.log (Fintype.card ι) := by gcongr
      _ = ε / 2 := by rw [hγ_eq]; field_simp; ring
  have hterm2 : 4 * marginalError (diagScalingMat (gibbsKernel C γ) u v) a b * linftyNormMat C ≤
      ε / 2 := by
    calc 4 * marginalError (diagScalingMat (gibbsKernel C γ) u v) a b * linftyNormMat C
        ≤ 4 * (ε / (8 * linftyNormMat C)) * linftyNormMat C := by gcongr
      _ = ε / 2 := by field_simp; ring
  linarith

end ComplexityCostBounds

end Papers.arxiv_2305_14939
