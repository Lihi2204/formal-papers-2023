/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Papers.arxiv_2306_01946.RandomDescent.Algorithm
public import Papers.arxiv_2306_01946.Sampling.DiscreteLaws
public import Papers.arxiv_2306_01946.Spectral.SVDTools
public import Papers.arxiv_2306_01946.SpectralEstimates.Coordinate
public import Papers.arxiv_2306_01946.SpectralEstimates.IsotropicAndDiag

/-!
# Formalization Notes Disproofs: Preconditioner Sandwich and Singular-Vector Convergence

Formal counterexamples refuting the un-repaired source claims in Erratum 1 and Erratum 2 of
`ip_article.tex` (`arXiv:2306.01946v2`) while satisfying all
remaining un-repaired hypotheses of each claim, together with shared helper lemmas for the
errata disproofs.

## Main declarations

- **Erratum 1 (`\label{prop:expectation-M-AMA}`, lines 774–784)**:
  `erratum_prop_expectation_M_AMA_non_unit_isotropic`,
  `erratum_prop_expectation_M_AMA_rank_deficient`.
- **Erratum 2 (`\label{thm:conv-singvec-rd}`, lines 995–1002)**:
  `erratum_thm_conv_singvec_rd_single_step_vs_full`,
  `erratum_thm_conv_singvec_rd_alignment`.

## Source correspondence (`ip_article.tex`, `arXiv:2306.01946v2`)

- Proposition `\label{prop:expectation-M-AMA}` (lines 774–784): missing unit-direction isotropy
  and full-column-rank (`injective A.toEuclideanLin`) hypotheses.
- Theorem `\label{thm:conv-singvec-rd}` (lines 995–1002): transposed matrix dimensions, single-step
  vs. full-trajectory expectation, and missing eigenvector alignment `M u_i = μ_i u_i`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2306_01946

section Helpers

private lemma not_le_of_diag_lt {n : Type*} {L M : Matrix n n ℝ} {i : n}
    (h : M i i < L i i) : ¬ (L ≤ M) := fun hle ↦ by
  have h0 : 0 ≤ (M - L) i i := (Matrix.le_iff.mp hle).diag_nonneg
  simp only [Matrix.sub_apply] at h0; linarith

private lemma l2_opNorm_one_fin {d : ℕ} [NeZero d] :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
  rw [Matrix.PosSemidef.one.l2_opNorm_eq_maxEigenvalue, Matrix.IsHermitian.maxEigenvalue_one]

/-- Minimum eigenvalue of `c • 1` equals `c`. -/
lemma minEigenvalue_eq_of_eq_smul_one {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hMc : M = c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    hM.minEigenvalue = c := le_antisymm
  (hM.minEigenvalue_le_maxEigenvalue.trans <|
    (le_smul_one_iff_maxEigenvalue_le hM c).mp (by rw [hMc]))
  ((smul_one_le_iff_le_minEigenvalue hM c).mp (by rw [hMc]))

/-- Scalar multiplication form of `integral_coordVecMeasure`. -/
lemma integral_coordVecMeasure_real {d : ℕ} [NeZero d]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂coordVecMeasure d =
      ∑ k : Fin d, (d : ℝ)⁻¹ * f (Real.sqrt d • EuclideanSpace.single k (1 : ℝ)) := by
  simpa only [smul_eq_mul] using integral_coordVecMeasure f

/-- Closed-form diagonal `rdPrecondMatrix A (coordVecMeasure 2)` from column norms squared. -/
lemma rdPrecond_coord2_diagonal {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ) {d₀ d₁ : ℝ}
    (h0 : ‖A.toEuclideanLin (Real.sqrt 2 • EuclideanSpace.single (0 : Fin 2) 1)‖ ^ 2 = d₀)
    (h1 : ‖A.toEuclideanLin (Real.sqrt 2 • EuclideanSpace.single (1 : Fin 2) 1)‖ ^ 2 = d₁) :
    rdPrecondMatrix A (coordVecMeasure 2) = Matrix.diagonal ![d₀⁻¹, d₁⁻¹] := by
  have hc (x : ℝ) : (2 : ℝ)⁻¹ * (2 / x) = x⁻¹ := by ring
  ext i j
  rw [rdPrecondMatrix_apply, integral_coordVecMeasure_real]
  simp only [Nat.cast_ofNat]
  rw [Fin.sum_univ_two, h0, h1]
  fin_cases i <;> fin_cases j <;> simp [hc]

/-- Spectral properties of `Matrix.of ![![1, 0], ![0, 0]]`. -/
lemma diag_one_zero_ata_and_norms :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    Aᵀ * A = Matrix.diagonal ![1, 0] ∧ ‖A‖ = 1 ∧ A.minSingularValue = 0 ∧
      A.minPosSingularValue = 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  have hAdiag : A = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hATA : Aᵀ * A = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm : ‖A‖ = 1 := by
    rw [hAdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> simp) ?_
    simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
  have hnotinj : ¬ Function.Injective A.toEuclideanLin := by
    intro hinj
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hAe1 : A.toEuclideanLin e1 = 0 := by
      ext i; fin_cases i <;> simp [A, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (hinj (hAe1.trans (map_zero _).symm))
    simp [e1] at h1
  have hmin0 : A.minSingularValue = 0 :=
    le_antisymm (not_lt.mp fun hp ↦ hnotinj (A.minSingularValue_pos_iff.mp hp).2)
      A.minSingularValue_nonneg
  have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0
  have hminpos : A.minPosSingularValue = 1 := by
    let e2 := EuclideanSpace.basisFun (Fin 2) ℝ
    have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e2 (μ := ![(1 : ℝ), 0])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by
        have hA_adj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        have hcomp : (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (e2 i) =
            (Aᵀ * A).toEuclideanLin (e2 i) := by
          rw [LinearMap.comp_apply, hA_adj]
          ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hcomp, hATA]; ext j; fin_cases i <;> fin_cases j <;> simp [e2])
    obtain ⟨⟨k, hk_eq⟩, hk_pos⟩ := (Matrix.isLeast_minPosSingularValue hA_ne).1
    have hk_lt : k < 2 := by
      by_contra hge
      push Not at hge
      have h0 := A.toEuclideanLin.singularValues_of_finrank_le (by simpa using hge)
      rw [← hk_eq, h0] at hk_pos
      exact lt_irrefl 0 hk_pos
    have hsq_k := hsq ⟨k, hk_lt⟩
    dsimp only at hsq_k
    rw [hk_eq] at hsq_k
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have hsq1 : A.minPosSingularValue = 1 ∨ A.minPosSingularValue = -1 := by simpa using hsq_k
      exact hsq1.resolve_right (by linarith)
    · have hsq0 : A.minPosSingularValue = 0 := by simpa using hsq_k
      exact absurd hsq0 hk_pos.ne'
  exact ⟨hATA, hnorm, hmin0, hminpos⟩

end Helpers

section Erratum1

/-- Counterexample showing that second- and fourth-order isotropy (`IsIsotropicSampling μ 3`)
without unit-direction isotropy fails the preconditioner lower Loewner bound on `A = 1`, where
`rdPrecondMatrix A μ 0 0 = 1 / 3 < 1 / 2`. -/
theorem erratum_prop_expectation_M_AMA_non_unit_isotropic :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := nonUnitIsotropicMeasure
    IsIsotropicSampling μ 3 ∧
      Function.Injective A.toEuclideanLin ∧
      (∀ i j : Fin 2,
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      ‖A‖ = 1 ∧ rdPrecondMatrix A μ 0 0 = 1 / 3 ∧
      ¬ (((2 : ℝ) * ‖A‖ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ rdPrecondMatrix A μ) ∧
      ¬ (((2 : ℝ) * ‖A‖ ^ 2)⁻¹ • (A * Aᵀ) ≤ A * rdPrecondMatrix A μ * Aᵀ) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := nonUnitIsotropicMeasure
  have hinj : Function.Injective A.toEuclideanLin := fun x y hxy ↦ by
    simpa [A, Matrix.toEuclideanLin] using hxy
  have hint : ∀ i j : Fin 2,
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ :=
    fun i j ↦ by simpa [A, Matrix.toEuclideanLin] using integrable_div_norm_sq μ i j
  have hnorm : ‖A‖ = 1 := l2_opNorm_one_fin
  have h00 : rdPrecondMatrix A μ 0 0 = 1 / 3 := by
    have hM : rdPrecondMatrix A μ = unitDirSecondMomentMatrix μ := by
      ext i j; rw [rdPrecondMatrix_apply, unitDirSecondMomentMatrix_apply]
      simp [A, Matrix.toEuclideanLin]
    rw [hM]; exact unitDirSecondMomentMatrix_nonUnitIsotropicMeasure_zero_zero
  have hnot : ¬ (((2 : ℝ) * ‖A‖ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      rdPrecondMatrix A μ) := by
    refine not_le_of_diag_lt (i := 0) ?_
    rw [h00, hnorm]; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    norm_num
  exact ⟨isIsotropicSampling_nonUnitIsotropicMeasure, hinj, hint, hnorm, h00, hnot, by
    simpa [A, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using hnot⟩

/-- Counterexample showing that without full column rank (`Function.Injective A.toEuclideanLin`),
for `μ = rademacherVecMeasure 2` and `A = Matrix.of ![![1, 0], ![0, 0]]`, `‖A x‖ ^ 2 = 1 > 0`
almost surely so `rdPrecondMatrix A μ = 1` exists without division by zero and
`A.minPosSingularValue = 1 > 0`, yet
`¬ (rdPrecondMatrix A μ ≤ (2 * A.minPosSingularValue ^ 2)⁻¹ • 1)`.
-/
theorem erratum_prop_expectation_M_AMA_rank_deficient :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := rademacherVecMeasure 2
    IsIsotropicSampling μ 2 ∧ IsUnitDirectionIsotropic μ ∧
      (∀ᵐ x ∂μ, A.toEuclideanLin x ≠ 0) ∧
      (∀ i j : Fin 2,
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      ‖A‖ = 1 ∧ A.minPosSingularValue = 1 ∧
      rdPrecondMatrix A μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ (rdPrecondMatrix A μ ≤ ((2 : ℝ) * A.minPosSingularValue ^ 2)⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := rademacherVecMeasure 2
  obtain ⟨_, hnorm, _, hminpos⟩ := diag_one_zero_ata_and_norms
  have hiso : IsIsotropicSampling μ 2 := isIsotropicSampling_rademacherVecMeasure 2
  have hAx_sq (x : EuclideanSpace ℝ (Fin 2)) (hx : ∀ i : Fin 2, x i = -1 ∨ x i = 1) :
      ‖A.toEuclideanLin x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hx0 : x 0 ^ 2 = 1 := by rcases hx 0 with h | h <;> simp [h]
    simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linarith [show (x 0 * 1 + x 1 * 0) ^ 2 = 1 by linear_combination hx0]
  have hae_ne : ∀ᵐ x ∂μ, A.toEuclideanLin x ≠ 0 := by
    filter_upwards [ae_coord_eq_neg_one_or_one_rademacherVecMeasure 2] with x hx h0
    have hsq := hAx_sq x hx
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    norm_num at hsq
  have hM : rdPrecondMatrix A μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [rdPrecondMatrix_apply]
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) =ᵐ[μ]
        fun x ↦ x i * x j := by
      filter_upwards [ae_coord_eq_neg_one_or_one_rademacherVecMeasure 2] with x hx
      rw [hAx_sq x hx, div_one]
    rw [integral_congr_ae hcongr]
    simpa only [secondMomentMatrix_apply, id_eq] using
      congrFun (congrFun (@IsIsotropicSampling.secondMomentMatrix_id _ μ 2 hiso) i) j
  have hnot_hi : ¬ (rdPrecondMatrix A μ ≤ ((2 : ℝ) * A.minPosSingularValue ^ 2)⁻¹ •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine not_le_of_diag_lt (i := 0) ?_
    rw [hM, hminpos]; simp; norm_num
  exact ⟨hiso, isUnitDirectionIsotropic_rademacherVecMeasure 2, hae_ne,
    integrable_rdPrecondMatrix_rademacherVecMeasure A, hnorm, hminpos, hM, hnot_hi⟩

end Erratum1

section Erratum2

/-- One-step expected inner product formula in terms of `rdPrecondMatrix A μ`. -/
lemma integral_inner_rdStep_eq_inner_precond {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (v v_hat u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪rdStep A b v x - v_hat, u⟫_ℝ ∂μ =
      ⟪v - (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)) -
        v_hat, u⟫_ℝ := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪rdStep A b v x - v_hat, u⟫_ℝ =
        ⟪v - v_hat, u⟫_ℝ -
          ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin v - b), x⟫_ℝ * ⟪u, x⟫_ℝ /
            ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [rdStep_def, add_sub_right_comm, inner_add_left, rdStepsize_def, real_inner_smul_left,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      real_inner_comm x u]
    ring
  have hint := integrable_inner_mul_inner_div_toEuclideanLin_norm_sq A μ hM_int
    (Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)) u
  simp_rw [hpt]
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    ← inner_rdPrecondMatrix_eq A μ hM_int]
  have hsym : (rdPrecondMatrix A μ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_rdPrecondMatrix A μ)
  rw [← hsym (Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)) u, ← inner_sub_left, sub_right_comm]

/-- Counterexample showing that taking expectation over the `k`-th step alone rather than the
full joint trajectory `(X₀, …, X_{k-1})` fails the singular-vector closed form: for
`A = Matrix.of ![![1, 0], ![0, 2]]` and `μ = rademacherVecMeasure 2`, conditioning only on `X 1`
gives `-8 / 25` or `-24 / 25` for every support vector `x₀`, refuting `-16 / 25`. -/
theorem erratum_thm_conv_singvec_rd_single_step_vs_full :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := rademacherVecMeasure 2
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let v₀ : EuclideanSpace ℝ (Fin 2) := 0
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let σ : ℝ := 1
    let μ_eig : ℝ := 1 / 5
    IsIsotropicSampling μ 2 ∧ IsUnitDirectionIsotropic μ ∧
      A.toEuclideanLin v_hat = b ∧ ‖u‖ = 1 ∧
      (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u ∧
      σ ∈ Set.range A.toEuclideanLin.singularValues ∧
      rdPrecondMatrix A μ = μ_eig • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (rdPrecondMatrix A μ).toEuclideanLin u = μ_eig • u ∧
      (1 - μ_eig * σ ^ 2) ^ 2 * ⟪v₀ - v_hat, u⟫_ℝ = -16 / 25 ∧
      ∫ x, ⟪rdStep A b (rdStep A b v₀ (WithLp.toLp 2 ![1, 1])) x - v_hat, u⟫_ℝ ∂μ = -8 / 25 ∧
      ∫ x, ⟪rdStep A b (rdStep A b v₀ (WithLp.toLp 2 ![1, -1])) x - v_hat, u⟫_ℝ ∂μ = -24 / 25 ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2), (∀ i : Fin 2, x₀ i = -1 ∨ x₀ i = 1) →
        ∫ x, ⟪rdStep A b (rdStep A b v₀ x₀) x - v_hat, u⟫_ℝ ∂μ ≠
          (1 - μ_eig * σ ^ 2) ^ 2 * ⟪v₀ - v_hat, u⟫_ℝ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := rademacherVecMeasure 2
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  let v₀ : EuclideanSpace ℝ (Fin 2) := 0
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let σ : ℝ := 1
  let μ_eig : ℝ := 1 / 5
  have hAb : A.toEuclideanLin v_hat = b := by
    ext i; fin_cases i <;> simp [A, v_hat, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hu_norm : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hATA : Aᵀ * A = Matrix.diagonal ![1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hATA_u : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u := by
    ext i; fin_cases i <;> simp [hATA, u, σ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hσ_mem : σ ∈ Set.range A.toEuclideanLin.singularValues := by
    let e2 := EuclideanSpace.basisFun (Fin 2) ℝ
    have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (e2.reindex Fin.revPerm) (μ := ![(4 : ℝ), 1])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by
        have hA_adj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        have hcomp : (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
            (e2 (Fin.revPerm.symm i)) = (Aᵀ * A).toEuclideanLin (e2 (Fin.revPerm.symm i)) := by
          rw [LinearMap.comp_apply, hA_adj]
          ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [OrthonormalBasis.reindex_apply, hcomp, hATA]
        ext j; fin_cases i <;> fin_cases j <;> simp [e2]) 1
    have hnn := A.toEuclideanLin.singularValues_nonneg 1
    exact ⟨1, by nlinarith [show A.toEuclideanLin.singularValues 1 ^ 2 = 1 from by simpa using hsq]⟩
  have hAx_sq (x : EuclideanSpace ℝ (Fin 2)) (hx : ∀ i : Fin 2, x i = -1 ∨ x i = 1) :
      ‖A.toEuclideanLin x‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hx0 : x 0 ^ 2 = 1 := by rcases hx 0 with h | h <;> simp [h]
    have hx1 : x 1 ^ 2 = 1 := by rcases hx 1 with h | h <;> simp [h]
    simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linarith [show (x 0 * 1 + x 1 * 0) ^ 2 = 1 by linear_combination hx0,
      show (x 0 * 0 + x 1 * 2) ^ 2 = 4 by linear_combination 4 * hx1]
  have hiso : IsIsotropicSampling μ 2 := isIsotropicSampling_rademacherVecMeasure 2
  have hM : rdPrecondMatrix A μ = μ_eig • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [rdPrecondMatrix_apply]
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) =ᵐ[μ]
        fun x ↦ μ_eig * (x i * x j) := by
      filter_upwards [ae_coord_eq_neg_one_or_one_rademacherVecMeasure 2] with x hx
      rw [hAx_sq x hx, div_eq_inv_mul]; simp [μ_eig]
    rw [integral_congr_ae hcongr, integral_const_mul]
    have h2m : ∫ x : EuclideanSpace ℝ (Fin 2), x i * x j ∂μ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      simpa only [secondMomentMatrix_apply, id_eq] using
        congrFun (congrFun (@IsIsotropicSampling.secondMomentMatrix_id _ μ 2 hiso) i) j
    rw [h2m, Matrix.smul_apply, smul_eq_mul]
  have hMu : (rdPrecondMatrix A μ).toEuclideanLin u = μ_eig • u := by
    rw [hM]; ext i; fin_cases i <;> simp [u, Matrix.toEuclideanLin]
  have hRHS : (1 - μ_eig * σ ^ 2) ^ 2 * ⟪v₀ - v_hat, u⟫_ℝ = -16 / 25 := by
    rw [show ⟪v₀ - v_hat, u⟫_ℝ = -1 from by simp [v₀, v_hat, u, EuclideanSpace.inner_single_right]]
    norm_num [μ_eig, σ]
  have hAu : A.toEuclideanLin u = σ • u := by
    ext i; fin_cases i <;> simp [A, u, σ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hstep_gen (v : EuclideanSpace ℝ (Fin 2)) :
      ∫ x, ⟪rdStep A b v x - v_hat, u⟫_ℝ ∂μ = (4 / 5 : ℝ) * ⟪v - v_hat, u⟫_ℝ := by
    rw [integral_inner_rdStep_eq_inner_precond A b μ
      (integrable_rdPrecondMatrix_rademacherVecMeasure A) v v_hat u]
    have hrec := inner_svd_step_recurrence A (isSymm_rdPrecondMatrix A μ) hAu hATA_u hMu
      (v := v) (r := 0) hAb
    rw [add_zero] at hrec; rw [hrec, inner_zero_left, mul_zero, add_zero]; norm_num [μ_eig, σ]
  have hv1 (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : ∀ i : Fin 2, x₀ i = -1 ∨ x₀ i = 1) :
      ∫ x, ⟪rdStep A b (rdStep A b v₀ x₀) x - v_hat, u⟫_ℝ ∂μ =
        if x₀ 0 * x₀ 1 = 1 then (-8 / 25 : ℝ) else (-24 / 25 : ℝ) := by
    rw [hstep_gen]
    have htau : rdStepsize A b v₀ x₀ = (x₀ 0 + 2 * x₀ 1) / 5 := by
      rw [rdStepsize_def, hAx_sq x₀ hx₀]
      have hin : ⟪A.toEuclideanLin v₀ - b, A.toEuclideanLin x₀⟫_ℝ = -(x₀ 0 + 2 * x₀ 1) := by
        simp [A, v₀, b, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          dotProduct]
      rw [hin, neg_div, neg_neg]
    have hin2 : ⟪rdStep A b v₀ x₀ - v_hat, u⟫_ℝ = (1 + 2 * (x₀ 0 * x₀ 1)) / 5 - 1 := by
      rw [rdStep_def, htau, show v₀ = 0 from rfl, zero_add, inner_sub_left, real_inner_smul_left,
        show ⟪x₀, u⟫_ℝ = x₀ 0 from by simp [u, EuclideanSpace.inner_single_right],
        show ⟪v_hat, u⟫_ℝ = 1 from by simp [v_hat, u, EuclideanSpace.inner_single_right]]
      have hx00 : x₀ 0 ^ 2 = 1 := by rcases hx₀ 0 with h | h <;> simp [h]
      have hcalc : (x₀ 0 + 2 * x₀ 1) / 5 * x₀ 0 = (x₀ 0 ^ 2 + 2 * (x₀ 0 * x₀ 1)) / 5 := by ring
      rw [hcalc, hx00]
    rw [hin2]
    rcases hx₀ 0 with h0 | h0 <;> rcases hx₀ 1 with h1 | h1 <;> simp [h0, h1] <;> norm_num
  refine ⟨hiso, isUnitDirectionIsotropic_rademacherVecMeasure 2, hAb, hu_norm, hATA_u, hσ_mem,
    hM, hMu, hRHS,
    by have h := hv1 (WithLp.toLp 2 ![1, 1]) (fun i ↦ by fin_cases i <;> simp)
       norm_num at h; linarith,
    by have h := hv1 (WithLp.toLp 2 ![1, -1]) (fun i ↦ by fin_cases i <;> simp)
       norm_num at h; linarith,
    fun x₀ hx₀ ↦ ?_⟩
  rw [hv1 x₀ hx₀, hRHS]; split_ifs <;> norm_num

/-- Counterexample showing that without eigenvector alignment `M u_i = μ_i u_i`, for
`A = Matrix.of ![![1, 1], ![0, 2]]` and `μ = coordVecMeasure 2`, taking `v₀ = 0`, `r = 0`,
and `v_hat = u 1` makes the singular-vector formula's RHS vanish for every `μ₀ : ℝ` while the
`k = 1` LHS is nonzero. -/
theorem erratum_thm_conv_singvec_rd_alignment :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 2]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
    let σ := A.toEuclideanLin.singularValues
    ∃ (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (w : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i : Fin 2, (Aᵀ * A).toEuclideanLin (u i) = (σ i ^ 2) • u i) ∧
      (∀ i : Fin 2, A.toEuclideanLin (u i) = σ i • w i ∧ Aᵀ.toEuclideanLin (w i) = σ i • u i) ∧
      0 < σ 0 ∧ 0 < σ 1 ∧ IsIsotropicSampling μ 2 ∧ IsUnitDirectionIsotropic μ ∧
      (∀ i j : Fin 2,
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      rdPrecondMatrix A μ = Matrix.diagonal ![1 / 2, 1 / 10] ∧
      let v₀ : EuclideanSpace ℝ (Fin 2) := 0
      let v_hat : EuclideanSpace ℝ (Fin 2) := u 1
      let b := A.toEuclideanLin v_hat
      let r : EuclideanSpace ℝ (Fin 2) := 0
      ⟪v₀ - v_hat, u 0⟫_ℝ = 0 ∧
      (∀ μ₀ : ℝ, ∫ x, ⟪rdStep A (b + r) v₀ x - v_hat, u 0⟫_ℝ ∂μ ≠
        (1 - μ₀ * σ 0 ^ 2) ^ 1 * ⟪v₀ - v_hat, u 0⟫_ℝ +
          ((1 - (1 - μ₀ * σ 0 ^ 2) ^ 1) / σ 0) * ⟪r, w 0⟫_ℝ) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 2]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
  let σ := A.toEuclideanLin.singularValues
  obtain ⟨u, w, _, _, _, hATA_u, _, hpair, _, _⟩ := exists_svd_fin A
  have hinj : Function.Injective A.toEuclideanLin := by
    intro x y hxy
    have hsub : A.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsub
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsub
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hσ1_pos : 0 < σ 1 := by
    simpa [Matrix.minSingularValue_def] using A.minSingularValue_pos_iff.mpr ⟨inferInstance, hinj⟩
  have hσ0_pos : 0 < σ 0 := hσ1_pos.trans_le (A.toEuclideanLin.singularValues_antitone (by decide))
  have hM : rdPrecondMatrix A μ = Matrix.diagonal ![1 / 2, 1 / 10] := by
    have hsq (k : Fin 2) :
        ‖A.toEuclideanLin (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))‖ ^ 2 =
          if k = 0 then 2 else 10 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
        Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases k <;> simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; norm_num
    rw [rdPrecond_coord2_diagonal A (hsq 0) (by simpa using hsq 1)]
    norm_num
  let v₀ : EuclideanSpace ℝ (Fin 2) := 0
  let v_hat : EuclideanSpace ℝ (Fin 2) := u 1
  let b := A.toEuclideanLin v_hat
  let r : EuclideanSpace ℝ (Fin 2) := 0
  have hv_inner : ⟪v₀ - v_hat, u 0⟫_ℝ = 0 := by
    rw [show v₀ - v_hat = -u 1 from by simp [v₀, v_hat], inner_neg_left,
      (orthonormal_iff_ite.mp u.orthonormal 1 0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), neg_zero]
  have hM_ne : ⟪u 1, (rdPrecondMatrix A μ).toEuclideanLin (u 0)⟫_ℝ ≠ 0 := by
    intro hzero
    have hMu0 : (rdPrecondMatrix A μ).toEuclideanLin (u 0) =
        ⟪u 0, (rdPrecondMatrix A μ).toEuclideanLin (u 0)⟫_ℝ • u 0 := by
      have hrep := u.sum_repr' ((rdPrecondMatrix A μ).toEuclideanLin (u 0))
      rw [Fin.sum_univ_two, hzero, zero_smul, add_zero] at hrep; exact hrep.symm
    set α := ⟪u 0, (rdPrecondMatrix A μ).toEuclideanLin (u 0)⟫_ℝ
    have hc0 : (1 / 2 : ℝ) * (u 0) 0 = α * (u 0) 0 := by
      simpa [hM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hMu0
    have hc1 : (1 / 10 : ℝ) * (u 0) 1 = α * (u 0) 1 := by
      simpa [hM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hMu0
    have hcoord0_or_1 : u 0 0 = 0 ∨ u 0 1 = 0 := by
      by_contra hboth; push Not at hboth
      linarith [mul_right_cancel₀ hboth.1 hc0.symm, mul_right_cancel₀ hboth.2 hc1.symm]
    have hATA_eq : Aᵀ * A = Matrix.of ![![1, 1], ![1, 5]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have heig0 : u 0 0 + u 0 1 = σ 0 ^ 2 * u 0 0 := by
      simpa [hATA_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hATA_u 0)
    have heig1 : u 0 0 + 5 * u 0 1 = σ 0 ^ 2 * u 0 1 := by
      simpa [hATA_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hATA_u 0)
    have hu0_zero : u 0 = 0 := by
      ext i
      rcases hcoord0_or_1 with h0 | h1
      · rw [h0, zero_add, mul_zero] at heig0
        fin_cases i <;> simp [h0, heig0]
      · rw [h1, mul_zero, add_zero, mul_zero] at heig1
        fin_cases i <;> simp [heig1, h1]
    have hnorm := u.norm_eq_one 0
    rw [hu0_zero, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hLHS : ∫ x, ⟪rdStep A (b + r) v₀ x - v_hat, u 0⟫_ℝ ∂μ =
      σ 1 ^ 2 * ⟪u 1, (rdPrecondMatrix A μ).toEuclideanLin (u 0)⟫_ℝ := by
    rw [integral_inner_rdStep_eq_inner_precond A (b + r) μ
      (integrable_rdPrecondMatrix_coordVecMeasure A) v₀ v_hat (u 0)]
    have hres : A.toEuclideanLin v₀ - (b + r) = -(A.toEuclideanLin (u 1)) := by
      simp [v₀, b, r, v_hat]
    rw [show v₀ = 0 from rfl, hres, map_neg, map_neg, zero_sub, neg_neg, inner_sub_left,
      show ⟪v_hat, u 0⟫_ℝ = 0 from by simpa [v₀] using hv_inner, sub_zero]
    have hmul : Aᵀ.toEuclideanLin (A.toEuclideanLin (u 1)) = (Aᵀ * A).toEuclideanLin (u 1) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hsym : (rdPrecondMatrix A μ).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_rdPrecondMatrix A μ)
    rw [hmul, hATA_u 1, map_smul, real_inner_smul_left, hsym (u 1) (u 0)]
    simp [σ]
  refine ⟨u, w, hATA_u, fun i ↦ hpair i i rfl, hσ0_pos, hσ1_pos,
    isIsotropicSampling_coordVecMeasure 2, isUnitDirectionIsotropic_coordVecMeasure 2,
    integrable_rdPrecondMatrix_coordVecMeasure A, hM, hv_inner, fun μ₀ ↦ ?_⟩
  rw [hLHS, hv_inner, show ⟪r, w 0⟫_ℝ = 0 from by simp [r], mul_zero, mul_zero, add_zero]
  exact mul_ne_zero (pow_ne_zero 2 hσ1_pos.ne') hM_ne

end Erratum2

end Papers.arxiv_2306_01946

end
