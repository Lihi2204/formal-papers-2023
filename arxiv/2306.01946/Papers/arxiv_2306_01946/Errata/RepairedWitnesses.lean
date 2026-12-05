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

public import Mathlib.Probability.HasLawExists
public import Papers.arxiv_2306_01946.Errata.PrecondAndSingularVec
public import Papers.arxiv_2306_01946.RandomDescent.CoreConvergence
public import Papers.arxiv_2306_01946.RandomDescent.RefinedConvergence
public import Papers.arxiv_2306_01946.SGDAS.IterateConvergence
public import Papers.arxiv_2306_01946.SGDAS.ResidualConvergence
public import Papers.arxiv_2306_01946.Sampling.ContinuousLaws

/-!
# Joint Intended-Domain Consistency Witnesses for Repaired Source Theorems

Concrete non-trivial intended-domain witnesses demonstrating that the repaired hypotheses in
`README.md#formalization-notes` are jointly satisfiable on non-diagonal matrices and standard
sampling distributions
(`coordVecMeasure`, `stdGaussian`):

1. `witness_repaired_sgdas_and_rd_overdetermined`: overdetermined `3 × 2` system with nonzero
   `b = A v_hat`, `v₀ ≠ v_hat`, and noisy `r = r' + r''` (`r', r'' ≠ 0`), jointly satisfying
   the repaired SGDAS and Random Descent convergence and preconditioner sandwich statements.
2. `witness_repaired_conv_singvec_rd`: non-diagonal `2 × 2` symmetric positive definite matrix
   with `coordVecMeasure 2`, jointly satisfying all hypotheses and conclusions of the repaired
   singular-vector convergence theorem.
3. `witness_repaired_normal_ev_nondeg`: rank-3 `4 × 3` matrix with `stdGaussian` directions,
   jointly satisfying all hypotheses and conclusions of the normal-distribution preconditioner
   eigenvalue lower bound.

## Source correspondence (`ip_article.tex`, `arXiv:2306.01946v2`)

- Joint consistency witnesses for the repaired statements corresponding to
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2306_01946

section Witnesses

private lemma gram_five_four_bounds {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ)
    (hATA : Aᵀ * A = Matrix.of ![![5, 4], ![4, 5]]) :
    ‖A‖ = 3 ∧ A.minSingularValue = 1 ∧ A.minPosSingularValue = 1 ∧
      Function.Injective A.toEuclideanLin := by
  have hG := isHermitian_transpose_mul_self_real A
  have hGs : (Aᵀ * A).IsSymm := Matrix.isHermitian_iff_isSymm.mp hG
  have hlo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Aᵀ * A := by
    rw [smul_one_le_iff_le_dotProduct hGs]; intro x
    rw [hATA, show x ⬝ᵥ Matrix.of ![![5, 4], ![4, 5]] *ᵥ x =
        x 0 ^ 2 + x 1 ^ 2 + (2 * x 0 + 2 * x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
    simp [dotProduct, Fin.sum_univ_two, sq]; linarith [sq_nonneg (2 * x 0 + 2 * x 1)]
  have hhi : Aᵀ * A ≤ (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [le_smul_one_iff_dotProduct_le hGs]; intro x
    rw [hATA, show x ⬝ᵥ Matrix.of ![![5, 4], ![4, 5]] *ᵥ x =
        9 * (x 0 ^ 2 + x 1 ^ 2) - (2 * x 0 - 2 * x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
    simp [dotProduct, Fin.sum_univ_two, sq]; linarith [sq_nonneg (2 * x 0 - 2 * x 1)]
  have hv1 : (Aᵀ * A) *ᵥ ![1, -1] = ![1, -1] := by
    rw [hATA]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hv2 : (Aᵀ * A) *ᵥ ![1, 1] = ![9, 9] := by
    rw [hATA]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hmin_eq : hG.minEigenvalue = 1 := le_antisymm (by
    have h := hG.minEigenvalue_mul_dotProduct_le ![1, -1]
    rw [hv1] at h; simp [dotProduct, Fin.sum_univ_two] at h; linarith)
    ((smul_one_le_iff_le_minEigenvalue hG 1).mp hlo)
  have hmax_eq : hG.maxEigenvalue = 9 := le_antisymm
    ((le_smul_one_iff_maxEigenvalue_le hG 9).mp hhi) (by
    have h := hG.dotProduct_le_maxEigenvalue_mul ![1, 1]
    rw [hv2] at h; simp [dotProduct, Fin.sum_univ_two] at h; linarith)
  have hnorm : ‖A‖ = 3 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [← maxEigenvalue_transpose_mul_self_eq_l2_opNorm_sq A, hmax_eq]; norm_num
  have hmin : A.minSingularValue = 1 := (sq_eq_sq₀ A.minSingularValue_nonneg zero_le_one).mp <| by
    rw [← minEigenvalue_transpose_mul_self_eq_sq_minSingularValue A, hmin_eq]; norm_num
  have hinj : Function.Injective A.toEuclideanLin :=
    (A.minSingularValue_pos_iff.mp (by rw [hmin]; exact zero_lt_one)).2
  exact ⟨hnorm, hmin, (Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinj).trans hmin,
    hinj⟩

private lemma rdPrecond_two_one_fin_three :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 0]]
    rdPrecondMatrix A (coordVecMeasure 2) = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  dsimp only; let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 0]]
  have hsq (k : Fin 2) :
      ‖A.toEuclideanLin (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))‖ ^ 2 = 10 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases k <;> simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> norm_num
  rw [rdPrecond_coord2_diagonal A (hsq 0) (hsq 1)]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma rdPrecond_two_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    rdPrecondMatrix A (coordVecMeasure 2) = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  dsimp only; let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hsq (k : Fin 2) :
      ‖A.toEuclideanLin (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))‖ ^ 2 = 10 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases k <;> simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> norm_num
  rw [rdPrecond_coord2_diagonal A (hsq 0) (hsq 1)]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Joint consistency witness (overdetermined SGDAS + RD)**:
for `A = Matrix.of ![![2, 1], ![1, 2], ![0, 0]]`, `μ = coordVecMeasure 2`, nonzero `b = A v_hat`,
nonzero `v₀ ≠ v_hat`, nonzero noise `r = r' + r''`, and `τ = sgdasOptStepsize A 2 = 1 / 10`,
all repaired SGDAS and Random Descent convergence and preconditioner sandwich bounds hold jointly
on `(Ω, P, X)`. -/
theorem witness_repaired_sgdas_and_rd_overdetermined :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
    let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin v_hat
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let r' : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin (WithLp.toLp 2 ![0, 1])
    let r'' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 5]
    let r := r' + r''
    let τ := sgdasOptStepsize A 2
    let lam := (isHermitian_sgdasStepMatrix A τ 2).spectralRadius
    let β_sgdas := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2)
    let β_rd := 1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2
    IsIsotropicSampling μ 2 ∧ IsUnitDirectionIsotropic μ ∧
      Function.Injective A.toEuclideanLin ∧ (∀ j : Fin 2, A.col j ≠ 0) ∧
      b ≠ 0 ∧ v₀ ≠ 0 ∧ r' ≠ 0 ∧ r'' ≠ 0 ∧
      b ∈ LinearMap.range A.toEuclideanLin ∧ r' ∈ LinearMap.range A.toEuclideanLin ∧
      r'' ∈ (LinearMap.range A.toEuclideanLin)ᗮ ∧
      rdPrecondMatrix A μ = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (isHermitian_rdPrecondMatrix A μ).minEigenvalue = 1 / 10 ∧
      ((2 : ℝ) * ‖A‖ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ rdPrecondMatrix A μ ∧
      rdPrecondMatrix A μ ≤ ((2 : ℝ) * A.minSingularValue ^ 2)⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      rdPrecondMatrix A μ = (2 : ℝ)⁻¹ • Matrix.diagonal
        (fun j ↦ (‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹) ∧
      lam = 41 / 50 ∧ lam < 1 ∧ 0 ≤ β_sgdas ∧ β_sgdas < 1 ∧ 0 ≤ β_rd ∧ β_rd < 1 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X P ∧ (∀ k : ℕ, HasLaw (X k) μ P) ∧
        Antitone (fun k ↦ ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X k ω - v_hat‖ ^ 2 ∂P) ∧
        Antitone (fun k ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X k ω) - b‖ ^ 2 ∂P) ∧
        (∀ k : ℕ, ∫ ω, ‖sgdasIter A (b + r) (fun _ ↦ τ) v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P ≤
          ((1 + lam) / 2) ^ (k + 1) * ‖v₀ - v_hat‖ ^ 2 +
            τ ^ 2 * (2 * ((1 - lam) * 2 + 2 * ‖1 - (τ * 2) • (Aᵀ * A)‖ ^ 2) / (1 - lam) ^ 2) *
              ‖Aᵀ.toEuclideanLin r'‖ ^ 2) ∧
        (∀ k : ℕ, ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X (k + 1) ω) - b‖ ^ 2 ∂P ≤
          β_sgdas ^ (k + 1) * ‖A.toEuclideanLin v₀ - b‖ ^ 2) ∧
        (∀ k : ℕ, ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P ≤
          β_rd ^ k * ‖A.toEuclideanLin v₀ - b‖ ^ 2) ∧
        ((Finset.range 3).inf' (Finset.nonempty_range_iff.mpr (by decide))
          (fun k ↦ ∫ ω, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 ∂P) ≤
            ‖b‖ ^ 2 / ((isHermitian_rdPrecondMatrix A μ).minEigenvalue * 3)) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 0]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
  let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin v_hat
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let r' : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin (WithLp.toLp 2 ![0, 1])
  let r'' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 5]
  let r := r' + r''
  let τ := sgdasOptStepsize A 2
  let lam := (isHermitian_sgdasStepMatrix A τ 2).spectralRadius
  let β_sgdas := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2)
  let β_rd := 1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2
  have hATA : Aᵀ * A = Matrix.of ![![5, 4], ![4, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  obtain ⟨hnorm, hmin, hminpos, hinj⟩ := gram_five_four_bounds A hATA
  have hcol_ne : ∀ j : Fin 2, A.col j ≠ 0 := fun j h0 ↦ by
    have hjj := congrFun h0 (0 : Fin 3); fin_cases j <;> simp [A] at hjj
  have hcol_sq (j : Fin 2) : ‖WithLp.toLp 2 (A.col j)‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; fin_cases j <;> simp [A] <;> norm_num
  have hb_ne : b ≠ 0 := fun h0 ↦ by simpa [b, A, v_hat] using congrArg (fun v ↦ v 0) h0
  have hv0_ne : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congrArg (fun v ↦ v 1) h0
  have hr'_ne : r' ≠ 0 := fun h0 ↦ by simpa [r', A] using congrArg (fun v ↦ v 0) h0
  have hr''_ne : r'' ≠ 0 := fun h0 ↦ by simpa [r''] using congrArg (fun v ↦ v 2) h0
  have hr''_mem : r'' ∈ (LinearMap.range A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    simp [r'', A, PiLp.inner_apply, Fin.sum_univ_three, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
  have hM := rdPrecond_two_one_fin_three
  have hM_min := minEigenvalue_eq_of_eq_smul_one (isHermitian_rdPrecondMatrix A μ) hM
  have hτ_eq : τ = 1 / 10 := by
    rw [show τ = sgdasOptStepsize A 2 from rfl, sgdasOptStepsize_def, hnorm, hmin]; norm_num
  have hlam_eq : lam = 41 / 50 := by
    simp only [lam, τ]
    rw [spectralRadius_sgdasStepMatrix_optStepsize A
        (norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)) (by norm_num),
      hnorm, hmin]; norm_num
  have hlam_lt : lam < 1 := by rw [hlam_eq]; norm_num
  have hτ0 : 0 < τ := by rw [hτ_eq]; norm_num
  have hτ1 : τ < 2 / (2 * ‖A‖ ^ 2) := by rw [hτ_eq, hnorm]; norm_num
  obtain ⟨Ω, _, P, X, _, hX_law, hX_ind, _⟩ := exists_iid ℕ μ
  have instIso : IsIsotropicSampling μ 2 := isIsotropicSampling_coordVecMeasure 2
  have hM_int := integrable_rdPrecondMatrix_coordVecMeasure A
  have hβ_eq : β_sgdas = 49 / 50 := by
    rw [show β_sgdas = 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2) from rfl,
      hτ_eq, hminpos, hnorm]; norm_num
  have hM_diag : rdPrecondMatrix A μ =
      (2 : ℝ)⁻¹ • Matrix.diagonal (fun j ↦ (‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹) := by
    simp_rw [hcol_sq]; rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨instIso, isUnitDirectionIsotropic_coordVecMeasure 2,
    hinj, hcol_ne, hb_ne, hv0_ne, hr'_ne, hr''_ne, LinearMap.mem_range_self _ v_hat,
    LinearMap.mem_range_self _ _, hr''_mem, hM, hM_min,
    by rw [hM, hnorm, Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by norm_num),
    by rw [hM, hmin, Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by norm_num),
    hM_diag, hlam_eq, hlam_lt, by change 0 ≤ β_sgdas; rw [hβ_eq]; norm_num,
    by change β_sgdas < 1; rw [hβ_eq]; norm_num,
    by rw [hM_min, hminpos]; norm_num, by rw [hM_min, hminpos]; norm_num,
    Ω, inferInstance, P, X, hX_ind, hX_law,
    (antitone_and_tendsto_integral_sq_sub_sgdasIter (c := 2) hX_ind hX_law (v_hat := v_hat)
      rfl (fun _ ↦ ⟨hτ0, hτ1⟩) v₀).1,
    (antitone_and_tendsto_integral_sq_residual_sgdasIter (c := 2) hX_ind hX_law A b
      (fun _ ↦ ⟨hτ0, hτ1⟩) v₀).1,
    fun k ↦ integral_sq_sub_sgdasIter_add_le (c := 2) hX_ind hX_law (v_hat := v_hat)
      rfl rfl hr''_mem hlam_lt v₀ k,
    fun k ↦ (integral_sq_residual_sgdasIter_const_le_of_mem_range (c := 2) hX_ind hX_law
      (LinearMap.mem_range_self _ v_hat) hτ0 hτ1 v₀ k).2.2,
    fun k ↦ integral_sq_residual_rdIter_le_of_mem_range A b v₀ μ hX_ind hX_law hM_int
      (LinearMap.mem_range_self _ v_hat) k,
    (inf'_range_integral_sq_normal_residual_rdIter_le_of_minEigenvalue_pos A b μ hX_ind
      hX_law hM_int (by rw [hM_min]; norm_num) (by decide : 1 ≤ 3)).1⟩

private lemma witness_conv_singvec_rd_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) μ P)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b r v₀ v_hat u w : EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    (hσ : σ ≠ 0) (hmin : A.minSingularValue = 1) (hu_norm : ‖u‖ = 1)
    (hM_int : ∀ i j : Fin 2,
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (hstep_rec : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v - (rdPrecondMatrix A μ).toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin v - (b + r))) -
          v_hat, u⟫_ℝ =
        (1 - (1 / 10 : ℝ) * σ ^ 2) * ⟪v - v_hat, u⟫_ℝ + (1 / 10 : ℝ) * σ * ⟪r, w⟫_ℝ)
    (k : ℕ) :
    ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u⟫_ℝ ∂P =
      (1 - (1 / 10 : ℝ) * σ ^ 2) ^ k * ⟪v₀ - v_hat, u⟫_ℝ +
        ((1 - (1 - (1 / 10 : ℝ) * σ ^ 2) ^ k) / σ) * ⟪r, w⟫_ℝ := by
  have instP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let seq : ℕ → ℝ := fun j ↦ ∫ ω, ⟪rdIter A (b + r) v₀ X j ω - v_hat, u⟫_ℝ ∂P
  have hstep (j : ℕ) : seq (j + 1) =
      (1 - (1 / 10 : ℝ) * σ ^ 2) * seq j + (1 / 10 : ℝ) * σ * ⟪r, w⟫_ℝ := by
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun v x ↦ ⟪rdStep A (b + r) v x - v_hat, u⟫_ℝ
    have hV_sq : Integrable (fun ω ↦ ‖rdIter A (b + r) v₀ X j ω‖ ^ 2) P :=
      integrable_sq_rdIter_of_integrable A (b + r) v₀ hind hX hM_int j
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun v ↦ (1 + ‖A‖) * (‖v‖ ^ 2 + 1) + (‖b + r‖ + ‖v_hat‖)
    have hf_int : Integrable (fun ω ↦ f (rdIter A (b + r) v₀ X j ω)) P :=
      ((hV_sq.add (integrable_const 1)).const_mul (1 + ‖A‖)).add (integrable_const _)
    have hbound (v x : EuclideanSpace ℝ (Fin 2)) : ‖φ v x‖ ≤ f v * 1 := by
      rw [mul_one, Real.norm_eq_abs]
      have hcs : |⟪rdStep A (b + r) v x - v_hat, u⟫_ℝ| ≤ ‖rdStep A (b + r) v x - v_hat‖ := by
        simpa [hu_norm] using abs_real_inner_le_norm (rdStep A (b + r) v x - v_hat) u
      have hstep_bd : ‖rdStepsize A (b + r) v x • x‖ ≤ ‖A‖ * ‖v‖ + ‖b + r‖ := by
        by_cases hx : x = 0
        · simp only [hx, rdStepsize_zero_right, zero_smul, norm_zero]; positivity
        · have hnx : ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
            simpa [hmin] using A.minSingularValue_mul_norm_le x
          have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := (norm_pos_iff.mpr hx).trans_le hnx
          have hτ : |rdStepsize A (b + r) v x| ≤
              ‖A.toEuclideanLin v - (b + r)‖ / ‖A.toEuclideanLin x‖ := by
            rw [rdStepsize_def, abs_neg, abs_div, abs_of_nonneg (sq_nonneg ‖A.toEuclideanLin x‖)]
            exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)).trans_eq
              (by field_simp [hAx_pos.ne'])
          rw [norm_smul, Real.norm_eq_abs]
          calc |rdStepsize A (b + r) v x| * ‖x‖
              ≤ (‖A.toEuclideanLin v - (b + r)‖ / ‖A.toEuclideanLin x‖) * ‖A.toEuclideanLin x‖ :=
                mul_le_mul hτ hnx (norm_nonneg _) (div_nonneg (norm_nonneg _) hAx_pos.le)
            _ ≤ ‖A‖ * ‖v‖ + ‖b + r‖ := by
                rw [div_mul_cancel₀ _ hAx_pos.ne']
                exact (norm_sub_le _ _).trans (add_le_add (A.l2_opNorm_mulVec v) le_rfl)
      have hv_le : ‖v‖ ≤ ‖v‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖v‖ - 1)]
      nlinarith [mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ 1 + ‖A‖),
        (show ‖rdStep A (b + r) v x - v_hat‖ ≤ ‖v‖ + ‖rdStepsize A (b + r) v x • x‖ + ‖v_hat‖
          from by
          rw [rdStep_def]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))]
    have hφ_meas : Measurable (Function.uncurry φ) :=
      ((continuous_id.sub continuous_const).inner continuous_const).measurable.comp
        (measurable_rdStep A (b + r))
    have hprod_int : Integrable (Function.uncurry φ)
        ((P.map (seqIter (fun _ v x ↦ rdStep A (b + r) v x) v₀ X j)).prod μ) := by
      simp_rw [rdIter_def] at hf_int
      exact integrable_prod_seqIter_of_mul_bound hX (fun _ ↦ measurable_rdStep A (b + r)) v₀ j
        hφ_meas.aestronglyMeasurable
        (by fun_prop : Continuous f).aestronglyMeasurable hf_int (integrable_const (1 : ℝ)) hbound
    have hdis : seq (j + 1) =
        ∫ ω, ∫ x, ⟪rdStep A (b + r) (rdIter A (b + r) v₀ X j ω) x - v_hat, u⟫_ℝ ∂μ ∂P := by
      simpa only [seq, rdIter_def, seqIter_succ, φ] using
        integral_seqIter_step_eq hind hX (fun _ ↦ measurable_rdStep A (b + r)) v₀ j hprod_int
    rw [hdis]
    simp_rw [integral_inner_rdStep_eq_inner_precond A (b + r) μ hM_int _ v_hat u, hstep_rec]
    have hV_int : Integrable (fun ω ↦ ⟪rdIter A (b + r) v₀ X j ω - v_hat, u⟫_ℝ) P :=
      (((innerSL ℝ u).comp_memLp' (((memLp_two_iff_integrable_sq_norm
        (aemeasurable_rdIter A (b + r) v₀ hX j).aestronglyMeasurable).mpr hV_sq).sub
          (memLp_const v_hat))).integrable one_le_two).congr (Eventually.of_forall fun ω ↦ by
        simp [real_inner_comm])
    rw [integral_add (hV_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hclosed := svd_affine_recurrence_closed_form seq (1 / 10) σ ⟪r, w⟫_ℝ hσ
    (fun j ↦ by simpa [mul_assoc] using hstep j) k
  rw [show seq 0 = ⟪v₀ - v_hat, u⟫_ℝ from by simp [seq, rdIter_zero]] at hclosed
  exact hclosed

/-- **Joint consistency witness (repaired singular-vector RD convergence)**:
for `A = Matrix.of ![![2, 1], ![1, 2]]`, `μ = coordVecMeasure 2` (`M = (1 / 10) • 1`),
`b = A v_hat`, `r = (1, -1)`, and `v₀ = (0, 2)`, every `σ i > 0`, `M (u i) = (1 / 10) • u i`,
and the full-trajectory singular-vector expectation formula holds for all `i : Fin 2`, `k : ℕ`. -/
theorem witness_repaired_conv_singvec_rd :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
    let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin v_hat
    let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    let σ := A.toEuclideanLin.singularValues
    ∃ (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (w : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i : Fin 2, 0 < σ i) ∧
      rdPrecondMatrix A μ = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ i : Fin 2, (rdPrecondMatrix A μ).toEuclideanLin (u i) = (1 / 10 : ℝ) • u i) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X P ∧ (∀ k : ℕ, HasLaw (X k) μ P) ∧
        ∀ (i : Fin 2) (k : ℕ),
          ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u i⟫_ℝ ∂P =
            (1 - (1 / 10 : ℝ) * σ i ^ 2) ^ k * ⟪v₀ - v_hat, u i⟫_ℝ +
              ((1 - (1 - (1 / 10 : ℝ) * σ i ^ 2) ^ k) / σ i) * ⟪r, w i⟫_ℝ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
  let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin v_hat
  let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let σ := A.toEuclideanLin.singularValues
  obtain ⟨u, w, _, _, _, hATA_u, _, hpair, _, _⟩ := exists_svd_fin A
  have hATA : Aᵀ * A = Matrix.of ![![5, 4], ![4, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  obtain ⟨_, hmin, _, _⟩ := gram_five_four_bounds A hATA
  have hσ1_pos : 0 < σ 1 := by
    have hmin1 := hmin; rw [Matrix.minSingularValue_def] at hmin1
    simp only [Fintype.card_fin] at hmin1; change σ 1 = 1 at hmin1; linarith
  have hσ_pos (i : Fin 2) : 0 < σ i := by
    fin_cases i
    · exact hσ1_pos.trans_le (A.toEuclideanLin.singularValues_antitone (by decide))
    · exact hσ1_pos
  have hM := rdPrecond_two_one_fin_two
  have hMu : ∀ i : Fin 2, (rdPrecondMatrix A μ).toEuclideanLin (u i) = (1 / 10 : ℝ) • u i :=
    fun i ↦ by rw [hM]; ext j; simp [Matrix.toEuclideanLin]
  obtain ⟨Ω, _, P, X, _, hX_law, hX_ind, _⟩ := exists_iid ℕ μ
  refine ⟨u, w, hσ_pos, hM, hMu, Ω, inferInstance, P, X, hX_ind, hX_law, fun i k ↦
    witness_conv_singvec_rd_closed hX_ind hX_law A b r v₀ v_hat (u i) (w i) (σ i)
      (hσ_pos i).ne' hmin (u.norm_eq_one i) (integrable_rdPrecondMatrix_coordVecMeasure A)
      (fun v ↦ inner_svd_step_recurrence A (isSymm_rdPrecondMatrix A μ) (hpair i i rfl).1
        (hATA_u i) (hMu i) (r := r) (v_hat := v_hat) rfl) k⟩

/-- **Joint consistency witness (normal-distribution preconditioner eigenvalue bounds)**:
for `m = 4, d = 3`, `A = Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 3], ![0, 0, 0]]`, and
`μ = stdGaussian (EuclideanSpace ℝ (Fin 3))`, every entry of `rdPrecondMatrix A μ` is integrable,
diagonal with entries `≥ 1 / 27`, `(rdPrecondMatrix A μ).PosDef`, and
`0 < (isHermitian_rdPrecondMatrix A μ).minEigenvalue`. -/
theorem witness_repaired_normal_ev_nondeg :
    let A : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 3], ![0, 0, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := stdGaussian (EuclideanSpace ℝ (Fin 3))
    let lam : Fin 3 → ℝ := ![1, 4, 9]
    2 < (3 : ℕ) ∧ (3 : ℕ) < 4 ∧ IsIsotropicSampling μ ((3 : ℝ) + 2) ∧
      Aᵀ * A = (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal lam *
        (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ ∧
      (∀ j : Fin 3, 0 < lam j) ∧
      (∀ i j : Fin 3,
        Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      (∀ i j : Fin 3, i ≠ j → rdPrecondMatrix A μ i j = 0) ∧
      (∀ i : Fin 3, 1 / 27 ≤ rdPrecondMatrix A μ i i) ∧
      (rdPrecondMatrix A μ).PosDef ∧
      0 < (isHermitian_rdPrecondMatrix A μ).minEigenvalue := by
  dsimp only
  let A : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 3], ![0, 0, 0]]
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := stdGaussian (EuclideanSpace ℝ (Fin 3))
  let lam : Fin 3 → ℝ := ![1, 4, 9]
  have hATA : Aᵀ * A = (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal lam *
      (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, lam, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;> norm_num
  have hnorm_sq (x : EuclideanSpace ℝ (Fin 3)) :
      ‖A.toEuclideanLin x‖ ^ 2 = x 0 ^ 2 + 4 * x 1 ^ 2 + 9 * x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hnorm_ge (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [hnorm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hnorm_le (x : EuclideanSpace ℝ (Fin 3)) : ‖A.toEuclideanLin x‖ ^ 2 ≤ 9 * ‖x‖ ^ 2 := by
    rw [hnorm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hM_int (i j : Fin 3) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        x i * x j / ‖A.toEuclideanLin x‖ ^ 2) := by
      have hlin := A.toEuclideanLin.continuous_of_finiteDimensional; fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖A.toEuclideanLin x‖)]
    by_cases hx : x = 0
    · simp [hx]
    · rw [div_le_one ((sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (hnorm_ge x))]
      calc |x i| * |x j| ≤ ‖x‖ * ‖x‖ := mul_le_mul
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
            (abs_nonneg _) (norm_nonneg x)
        _ ≤ ‖A.toEuclideanLin x‖ ^ 2 := by simpa only [sq] using hnorm_ge x
  have hoff (i j : Fin 3) (hij : i ≠ j) : rdPrecondMatrix A μ i j = 0 := by
    let s : Fin 3 → ℝ := fun k ↦ if k = i then -1 else 1
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (Matrix.diagonal s).toEuclideanLin
    have hL_apply (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : L x k = s k * x k := by
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hLL (x : EuclideanSpace ℝ (Fin 3)) : L (L x) = x := by
      ext k; change L (L x) k = x k; rw [hL_apply, hL_apply]; by_cases hk : k = i <;> simp [s, hk]
    have hL_norm (x : EuclideanSpace ℝ (Fin 3)) : ‖L x‖ = ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp_rw [EuclideanSpace.norm_sq_eq, hL_apply, Real.norm_eq_abs, sq_abs, mul_pow]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [s, hk]
    let f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toLinearMap := L, invFun := L, left_inv := hLL, right_inv := hLL, norm_map' := hL_norm }
    have hf_apply (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : f x k = s k * x k := hL_apply x k
    have hf_map : μ.map f = μ := stdGaussian_map f
    have hAx_inv (x : EuclideanSpace ℝ (Fin 3)) :
        ‖A.toEuclideanLin (f x)‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
      have hs2 (k : Fin 3) : s k ^ 2 = 1 := by by_cases hk : k = i <;> simp [s, hk]
      rw [hnorm_sq, hnorm_sq, hf_apply x 0, hf_apply x 1, hf_apply x 2]
      simp_rw [mul_pow, hs2, one_mul]
    have hneg : rdPrecondMatrix A μ i j = -rdPrecondMatrix A μ i j := by
      conv_lhs =>
        rw [rdPrecondMatrix_apply, ← hf_map,
          integral_map f.continuous.aemeasurable (hf_map.symm ▸ (hM_int i j).aestronglyMeasurable)]
      simp_rw [show ∀ x, (f x) i * (f x) j / ‖A.toEuclideanLin (f x)‖ ^ 2 =
          -(x i * x j / ‖A.toEuclideanLin x‖ ^ 2) from fun x ↦ by
        rw [hf_apply x i, hf_apply x j, hAx_inv]; simp only [s, ↓reduceIte, hij.symm]; ring,
        integral_neg, ← rdPrecondMatrix_apply]
    linarith
  have hdiag_ge (i : Fin 3) : 1 / 27 ≤ rdPrecondMatrix A μ i i := by
    have h13 : (1 / 3 : ℝ) = ∫ x : EuclideanSpace ℝ (Fin 3), x i * x i / ‖x‖ ^ 2 ∂μ := by
      have hu := congrFun
        (congrFun (isUnitDirectionIsotropic_stdGaussian 3).unitDirSecondMomentMatrix_eq i) i
      simpa [unitDirSecondMomentMatrix_apply] using hu.symm
    rw [show (1 / 27 : ℝ) = (1 / 9 : ℝ) * (1 / 3 : ℝ) by norm_num, h13, ← integral_const_mul,
      rdPrecondMatrix_apply]
    refine integral_mono ((integrable_div_norm_sq μ i i).const_mul _) (hM_int i i) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hAx_pos : 0 < ‖A.toEuclideanLin x‖ ^ 2 :=
        (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (hnorm_ge x)
      rw [show (1 / 9 : ℝ) * (x i * x i / ‖x‖ ^ 2) = (x i * x i) / (9 * ‖x‖ ^ 2) by ring,
        div_le_div_iff₀ (by positivity : 0 < 9 * ‖x‖ ^ 2) hAx_pos]
      linarith [mul_le_mul_of_nonneg_left (hnorm_le x) (mul_self_nonneg (x i))]
  have hM_pd : (rdPrecondMatrix A μ).PosDef := by
    have hdiag_mat : rdPrecondMatrix A μ = Matrix.diagonal fun i ↦ rdPrecondMatrix A μ i i := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij]; exact hoff i j hij
    rw [hdiag_mat, Matrix.posDef_diagonal_iff]; intro i; linarith [hdiag_ge i]
  exact ⟨by omega, by omega, isIsotropicSampling_stdGaussian 3, hATA,
    fun j ↦ by fin_cases j <;> norm_num [lam], hM_int, hoff, hdiag_ge, hM_pd,
    (isHermitian_rdPrecondMatrix A μ).posDef_iff_minEigenvalue_pos.mp hM_pd⟩

end Witnesses

end Papers.arxiv_2306_01946

end
