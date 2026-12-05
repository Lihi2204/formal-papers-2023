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
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2306_01946.Errata.PrecondAndSingularVec
public import Papers.arxiv_2306_01946.SGDAS.Algorithm
public import Papers.arxiv_2306_01946.Sampling.ContinuousLaws

/-!
# Formalization Notes Disproofs: Convergence Rates and Frobenius-Weighted Coordinate Sampling

Formal counterexamples refuting the un-repaired source claims in Errata 3–6 of
`ip_article.tex` (`arXiv:2306.01946v2`) while satisfying all
remaining un-repaired hypotheses of each claim (including Algorithm 1.1's `v₀ = 0` initialization
and classical existence of `rdPrecondMatrix`):

- **Erratum 3 (`\label{thm:convergence-random-descent-refined}` Part 2, line 730)**:
  `erratum_thm_conv_rd_refined_pointwise_missing_expectation`.
- **Erratum 4 (`\label{thm:linearconvergenceresidual}`,
  `\label{thm:convergence-random-descent-refined}` Part 3a, lines 587, 636, 734, 909)**:
  `erratum_inconsistent_residual_linear_conv`,
  `erratum_linearconvergenceresidual_beta_zero`.
- **Erratum 5 (`\label{thm:taubound}`, lines 328, 523)**:
  `erratum_thm_taubound_not_strictly_decreasing`,
  `erratum_thm_rangeconvergence_not_strictly_decreasing`.
- **Erratum 6 (Frobenius-weighted coordinate sampling example, line 905)**:
  `erratum_frobenius_weighted_zero_col`.

## Source correspondence (`ip_article.tex`, `arXiv:2306.01946v2`)

- Theorems/Examples `\label{thm:convergence-random-descent-refined}`, and the Frobenius-weighted
  coordinate
  sampling identity at line 905.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2306_01946

private lemma l2_opNorm_one_fin {d : ℕ} [NeZero d] :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
  rw [Matrix.PosSemidef.one.l2_opNorm_eq_maxEigenvalue, Matrix.IsHermitian.maxEigenvalue_one]

section Erratum3

/-- Counterexample showing that the refined sublinear normal-residual bound fails pointwise
without expectations: for `A = (2 : ℝ) • 1` on `ℝ²`, `μ = coordVecMeasure 2` (`M = (1 / 8) • 1`,
`λ_min(M) = 1 / 8 > 0`), `b = (1, 0)`, `v₀ = 0`, and `N = 3`, the event
`{ω | ∀ k < 3, X k ω = √2 • e₁}` has measure `1 / 8 > 0` and satisfies
`‖Aᵀ (A v^k ω - b)‖² = 4 > 8 / 3` for all `k < 3`. -/
theorem erratum_thm_conv_rd_refined_pointwise_missing_expectation :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := Real.sqrt 2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
    let E : Set Ω := {ω | ∀ k < 3, X k ω = x₁}
    IsIsotropicSampling μ 2 ∧
      (∀ i j : Fin 2,
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      rdPrecondMatrix A μ = (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (isHermitian_rdPrecondMatrix A μ).minEigenvalue = 1 / 8 ∧
      0 < (isHermitian_rdPrecondMatrix A μ).minEigenvalue ∧
      iIndepFun X P ∧ (∀ k : ℕ, HasLaw (X k) μ P) ∧
      P E = 1 / 8 ∧ 0 < P E ∧ E.Nonempty ∧
      ∀ ω ∈ E,
        (∀ k < 3, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 = 4) ∧
        ‖b‖ ^ 2 / ((isHermitian_rdPrecondMatrix A μ).minEigenvalue * 3) <
          (Finset.range 3).inf' (Finset.nonempty_range_iff.mpr (by decide))
            (fun k ↦ ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := Real.sqrt 2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
  let E : Set Ω := {ω | ∀ k < 3, X k ω = x₁}
  have hM : rdPrecondMatrix A μ = (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hsq (k : Fin 2) :
        ‖A.toEuclideanLin (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))‖ ^ 2 = 8 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
        Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases k <;> simp [A, Matrix.toEuclideanLin] <;> norm_num
    rw [rdPrecond_coord2_diagonal A (hsq 0) (hsq 1)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmin : (isHermitian_rdPrecondMatrix A μ).minEigenvalue = 1 / 8 :=
    minEigenvalue_eq_of_eq_smul_one (isHermitian_rdPrecondMatrix A μ) hM
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hX (k : ℕ) : HasLaw (X k) μ P :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) k⟩
  have hμ_x1 : μ {x₁} = (2 : ℝ≥0∞)⁻¹ := by
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)
    let p := PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
    have hμ_map : μ = p.toMeasure.map φ := by
      rw [show μ = coordVecMeasure 2 from rfl, coordVecMeasure_def, weightedCoordVecMeasure_def]
      rfl
    have hpre : φ ⁻¹' {x₁} = {1} := by
      ext k; fin_cases k
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.zero_eta, Fin.isValue]
        refine ⟨fun h0 ↦ absurd ?_ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne,
          fun h0 ↦ absurd h0 (by decide)⟩
        have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
        simpa [φ, x₁] using hc
      · simp [φ, x₁]
    rw [hμ_map, Measure.map_apply Measurable.of_discrete (measurableSet_singleton x₁), hpre,
      PMF.toMeasure_apply_singleton p 1 (measurableSet_singleton 1)]
    simp [p]
  have hPE : P E = 1 / 8 := by
    have hE_eq : E = Set.pi (Finset.range 3) (fun _ ↦ ({x₁} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      ext ω
      exact ⟨fun h k hk ↦ h k (Finset.mem_range.mp hk), fun h k hk ↦ h k (Finset.mem_range.mpr hk)⟩
    rw [hE_eq, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton x₁),
      Finset.prod_const, Finset.card_range, hμ_x1, ← ENNReal.inv_pow,
      show (2 : ℝ≥0∞) ^ 3 = 8 by norm_num, one_div]
  have hstep0 : rdStep A b 0 x₁ = 0 := by
    have hin : ⟪A.toEuclideanLin 0 - b, A.toEuclideanLin x₁⟫_ℝ = 0 := by
      simp [A, b, x₁, PiLp.inner_apply, Matrix.toEuclideanLin]
    rw [rdStep_def, rdStepsize_def, hin, zero_div, neg_zero, zero_smul, zero_add]
  have hgrad0 : ‖Aᵀ.toEuclideanLin (A.toEuclideanLin 0 - b)‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [A, b, Matrix.toEuclideanLin]; norm_num
  have hb_norm : ‖b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [b]
  refine ⟨isIsotropicSampling_coordVecMeasure 2, integrable_rdPrecondMatrix_coordVecMeasure A, hM,
    hmin, by rw [hmin]; norm_num, hind, hX, hPE,
    by rw [hPE]; exact ENNReal.div_pos one_ne_zero (by norm_num),
    ⟨fun _ ↦ x₁, fun _ _ ↦ rfl⟩, fun ω hω ↦ ?_⟩
  have hrd0 : ∀ k ≤ 3, rdIter A b 0 X k ω = 0 := fun k hk ↦ by
    induction k with
    | zero => rw [rdIter_zero]
    | succ k ih =>
        have hxk : X k ω = x₁ := hω k (by omega)
        rw [rdIter_succ, ih (by omega), hxk, hstep0]
  have hk4 : ∀ k < 3, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 =
      4 := fun k hk ↦ by rw [hrd0 k (by omega), hgrad0]
  refine ⟨hk4, ?_⟩
  change ‖b‖ ^ 2 / ((isHermitian_rdPrecondMatrix A μ).minEigenvalue * 3) <
    (Finset.range 3).inf' (Finset.nonempty_range_iff.mpr (by decide))
      (fun k ↦ ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2)
  rw [hmin, hb_norm]
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range 3) (Finset.nonempty_range_iff.mpr (by decide))
    (fun k ↦ ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2)
  rw [hk₀_eq, hk4 k₀ (Finset.mem_range.mp hk₀_mem)]; norm_num

end Erratum3

section Erratum4

/-- Counterexample showing that linear residual convergence fails on inconsistent systems
(`b ∉ LinearMap.range A.toEuclideanLin`): for `A = Matrix.of ![![1, 0], ![0, 1], ![0, 0]]`,
`μ = coordVecMeasure 2 = weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)`,
`b = (0, 0, 1) ∉ rg A`, `v₀ = 0`, and `τ = 1 / 2`, SGDAS, general RD, and Frobenius-weighted
RD all satisfy `E[‖A v¹ - b‖²] = 1 > 1 / 2`. -/
theorem erratum_inconsistent_residual_linear_conv :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := 0
    let τ : ℝ := (2 * ‖A‖ ^ 2)⁻¹
    let β_sgdas := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2)
    let β_opt := 1 - A.minPosSingularValue ^ 2 / (2 * ‖A‖ ^ 2)
    let β_rd := 1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2
    let β_frob := 1 - A.minPosSingularValue ^ 2 / ∑ j : Fin 2, ‖WithLp.toLp 2 (A.col j)‖ ^ 2
    IsIsotropicSampling μ 2 ∧ Function.Injective A.toEuclideanLin ∧ ‖A‖ = 1 ∧
      A.minPosSingularValue = 1 ∧ 0 < A.minPosSingularValue ∧
      τ = 1 / 2 ∧ 0 < τ ∧ τ < 2 / (2 * ‖A‖ ^ 2) ∧
      weightedCoordVecMeasure (frobeniusWeightedCoordPMF A) = μ ∧
      (∀ i j : Fin 2,
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      rdPrecondMatrix A μ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (isHermitian_rdPrecondMatrix A μ).minEigenvalue = 1 / 2 ∧
      0 < (isHermitian_rdPrecondMatrix A μ).minEigenvalue ∧
      b ∉ LinearMap.range A.toEuclideanLin ∧
      β_sgdas = 1 / 2 ∧ β_opt = 1 / 2 ∧ β_rd = 1 / 2 ∧ β_frob = 1 / 2 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X P ∧ (∀ k : ℕ, HasLaw (X k) μ P) ∧
        ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X 1 ω) - b‖ ^ 2 ∂P = 1 ∧
        ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X 1 ω) - b‖ ^ 2 ∂P = 1 ∧
        ¬ (∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X 1 ω) - b‖ ^ 2 ∂P ≤
          β_sgdas ^ 1 * ‖A.toEuclideanLin v₀ - b‖ ^ 2) ∧
        ¬ (∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X 1 ω) - b‖ ^ 2 ∂P ≤
          β_opt ^ 1 * ‖A.toEuclideanLin v₀ - b‖ ^ 2) ∧
        ¬ (∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X 1 ω) - b‖ ^ 2 ∂P ≤
          β_rd ^ 1 * ‖A.toEuclideanLin v₀ - b‖ ^ 2) ∧
        ¬ (∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X 1 ω) - b‖ ^ 2 ∂P ≤
          β_frob ^ 1 * ‖A.toEuclideanLin v₀ - b‖ ^ 2) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let v₀ : EuclideanSpace ℝ (Fin 2) := 0
  let τ : ℝ := (2 * ‖A‖ ^ 2)⁻¹
  have hATA : Aᵀ * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hnorm : ‖A‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [← maxEigenvalue_transpose_mul_self_eq_l2_opNorm_sq A]
    simp [hATA, Matrix.IsHermitian.maxEigenvalue_one]
  have hmin : A.minSingularValue = 1 := (sq_eq_sq₀ A.minSingularValue_nonneg zero_le_one).mp <| by
    rw [← minEigenvalue_transpose_mul_self_eq_sq_minSingularValue A]
    simp [hATA, Matrix.IsHermitian.minEigenvalue_one]
  have hinj : Function.Injective A.toEuclideanLin :=
    (A.minSingularValue_pos_iff.mp (by rw [hmin]; exact zero_lt_one)).2
  have hminpos : A.minPosSingularValue = 1 :=
    (Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinj).trans hmin
  have hτ_eq : τ = 1 / 2 := by simp [τ, hnorm]
  have hτ0 : 0 < τ := by rw [hτ_eq]; norm_num
  have hτ1 : τ < 2 / (2 * ‖A‖ ^ 2) := by rw [hτ_eq, hnorm]; norm_num
  have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0
  have hcol_sq (j : Fin 2) : ‖WithLp.toLp 2 (A.col j)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; fin_cases j <;> simp [A]
  have hcol_sum : ∑ j : Fin 2, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 = 2 := by
    simp_rw [hcol_sq, Fin.sum_univ_two]; norm_num
  have hfrob_eq : weightedCoordVecMeasure (frobeniusWeightedCoordPMF A) = μ := by
    rw [show μ = coordVecMeasure 2 from rfl, coordVecMeasure_def]
    congr 1; ext j
    rw [frobeniusWeightedCoordPMF_apply_of_ne_zero hA_ne, PMF.ofFintype_apply, hcol_sq, hcol_sum,
      one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hM : rdPrecondMatrix A μ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have heq : rdPrecondMatrix A μ = unitDirSecondMomentMatrix μ := by
      ext i j; rw [rdPrecondMatrix_apply, unitDirSecondMomentMatrix_apply]
      congr 1; ext x
      have hAx : ‖A.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial,
          show Aᵀ.toEuclideanLin (A.toEuclideanLin x) = (Aᵀ * A).toEuclideanLin x from by
            ext k; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec],
          hATA]
        simp [Matrix.toEuclideanLin]
      rw [hAx]
    rw [heq, IsUnitDirectionIsotropic.unitDirSecondMomentMatrix_eq]; norm_num
  have hM_min : (isHermitian_rdPrecondMatrix A μ).minEigenvalue = 1 / 2 :=
    minEigenvalue_eq_of_eq_smul_one (isHermitian_rdPrecondMatrix A μ) hM
  have hb_nmem : b ∉ LinearMap.range A.toEuclideanLin := by
    rintro ⟨v, hv⟩
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hv
    simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply] at h2
  have hβ1 : 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2) = 1 / 2 := by
    rw [hτ_eq, hminpos, hnorm]; norm_num
  have hβ2 : 1 - A.minPosSingularValue ^ 2 / (2 * ‖A‖ ^ 2) = 1 / 2 := by
    rw [hminpos, hnorm]; norm_num
  have hβ3 : 1 - (isHermitian_rdPrecondMatrix A μ).minEigenvalue * A.minPosSingularValue ^ 2 =
      1 / 2 := by rw [hM_min, hminpos]; norm_num
  have hβ4 : 1 - A.minPosSingularValue ^ 2 / ∑ j : Fin 2, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 =
      1 / 2 := by rw [hminpos, hcol_sum]; norm_num
  obtain ⟨Ω, _, P, X, _, hX_law, hX_ind, _⟩ := exists_iid ℕ μ
  have instP : IsProbabilityMeasure P := hX_ind.isProbabilityMeasure
  have hinner0 (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪A.toEuclideanLin v₀ - b, A.toEuclideanLin x⟫_ℝ = 0 := by
    simp [A, v₀, b, PiLp.inner_apply, Fin.sum_univ_three, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
  have hsgd1 (ω : Ω) : sgdasIter A b (fun _ ↦ τ) v₀ X 1 ω = 0 := by
    rw [sgdasIter_succ, sgdasIter_zero, sgdasStep_apply, hinner0, mul_zero, zero_smul, sub_zero]
  have hrd1 (ω : Ω) : rdIter A b v₀ X 1 ω = 0 := by
    rw [rdIter_succ, rdIter_zero, rdStep_def, rdStepsize_def, hinner0, zero_div, neg_zero,
      zero_smul, zero_add]
  have hb_norm : ‖A.toEuclideanLin v₀ - b‖ ^ 2 = 1 := by
    rw [show v₀ = 0 from rfl, map_zero, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]; simp [b]
  have hint_sgd : ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X 1 ω) - b‖ ^ 2 ∂P = 1 := by
    simp_rw [hsgd1]; simpa [v₀] using hb_norm
  have hint_rd : ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X 1 ω) - b‖ ^ 2 ∂P = 1 := by
    simp_rw [hrd1]; simpa [v₀] using hb_norm
  exact ⟨isIsotropicSampling_coordVecMeasure 2, hinj, hnorm, hminpos,
    by rw [hminpos]; exact zero_lt_one, hτ_eq, hτ0, hτ1, hfrob_eq,
    integrable_rdPrecondMatrix_coordVecMeasure A, hM, hM_min,
    by rw [hM_min]; norm_num, hb_nmem, hβ1, hβ2, hβ3, hβ4, Ω, inferInstance, P, X, hX_ind,
    hX_law, hint_sgd, hint_rd, by rw [hint_sgd, hβ1, hb_norm]; norm_num,
    by rw [hint_sgd, hβ2, hb_norm]; norm_num, by rw [hint_rd, hβ3, hb_norm]; norm_num,
    by rw [hint_rd, hβ4, hb_norm]; norm_num⟩

/-- Counterexample showing that the residual contraction factor `β` can equal `0` even when
`0 < A.minPosSingularValue`: for `d = 1, m = 1`, `A = (1 : Matrix (Fin 1) (Fin 1) ℝ)`,
`μ = coordVecMeasure 1` (`c = 1`), and `τ = (1 * ‖A‖²)⁻¹ = 1 ∈ (0, 2)`, we have `β = 0`. -/
theorem erratum_linearconvergenceresidual_beta_zero :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := coordVecMeasure 1
    let τ : ℝ := (1 * ‖A‖ ^ 2)⁻¹
    let β := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 1 * ‖A‖ ^ 2)
    IsIsotropicSampling μ 1 ∧ Function.Injective A.toEuclideanLin ∧
      Function.Surjective A.toEuclideanLin ∧ ‖A‖ = 1 ∧ A.minPosSingularValue = 1 ∧
      0 < A.minPosSingularValue ∧ τ = 1 ∧ 0 < τ ∧ τ < 2 / (1 * ‖A‖ ^ 2) ∧
      β = 0 ∧ ¬ (0 < β) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := coordVecMeasure 1
  let τ : ℝ := (1 * ‖A‖ ^ 2)⁻¹
  have hnorm : ‖A‖ = 1 := l2_opNorm_one_fin
  have hinj : Function.Injective A.toEuclideanLin := fun x y hxy ↦ by
    simpa [A, Matrix.toEuclideanLin] using hxy
  have hsurj : Function.Surjective A.toEuclideanLin :=
    fun y ↦ ⟨y, by simp [A, Matrix.toEuclideanLin]⟩
  have hmin : A.minSingularValue = 1 := (sq_eq_sq₀ A.minSingularValue_nonneg zero_le_one).mp <| by
    rw [← minEigenvalue_transpose_mul_self_eq_sq_minSingularValue A]
    have hATA : Aᵀ * A = 1 := by simp [A]
    simp [hATA, Matrix.IsHermitian.minEigenvalue_one]
  have hminpos : A.minPosSingularValue = 1 :=
    (Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinj).trans hmin
  have hτ_eq : τ = 1 := by simp [τ, hnorm]
  have hτ0 : 0 < τ := by rw [hτ_eq]; exact zero_lt_one
  have hτ1 : τ < 2 / (1 * ‖A‖ ^ 2) := by rw [hτ_eq, hnorm]; norm_num
  have hβ : 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 1 * ‖A‖ ^ 2) = 0 := by
    rw [hτ_eq, hminpos, hnorm]; norm_num
  exact ⟨by simpa using isIsotropicSampling_coordVecMeasure 1, hinj, hsurj, hnorm, hminpos,
    by rw [hminpos]; exact zero_lt_one, hτ_eq, hτ0, hτ1, hβ, by rw [hβ]; exact lt_irrefl 0⟩

end Erratum4

section Erratum5

/-- Counterexample showing that expected squared error in SGDAS is `Antitone` rather than
`StrictAnti` even when initialized at `v₀ = 0` with nonzero initial error: for `d = 1, m = 1`,
`A = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `μ = coordVecMeasure 1` (`c = 1`),
`b = v_hat = WithLp.toLp 2 ![1]`, `v₀ = 0` (`‖v₀ - v_hat‖ ^ 2 = 1 > 0`), and `τ = fun _ ↦ 1`,
the iterates hit `v_hat` at `k = 1` and stay at `v_hat` for all `k ≥ 1`. -/
theorem erratum_thm_taubound_not_strictly_decreasing :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := coordVecMeasure 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let v_hat : EuclideanSpace ℝ (Fin 1) := b
    let v₀ : EuclideanSpace ℝ (Fin 1) := 0
    let τ : ℕ → ℝ := fun _ ↦ 1
    IsIsotropicSampling μ 1 ∧ A.toEuclideanLin v_hat = b ∧
      ‖v₀ - v_hat‖ ^ 2 = 1 ∧ (∀ k : ℕ, 0 < τ k ∧ τ k < 2 / (1 * ‖A‖ ^ 2)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun X P ∧ (∀ k : ℕ, HasLaw (X k) μ P) ∧
        ∫ ω, ‖sgdasIter A b τ v₀ X 0 ω - v_hat‖ ^ 2 ∂P = 1 ∧
        (∀ k : ℕ, ∫ ω, ‖sgdasIter A b τ v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P = 0) ∧
        ¬ StrictAnti (fun k ↦ ∫ ω, ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2 ∂P) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := coordVecMeasure 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let v_hat : EuclideanSpace ℝ (Fin 1) := b
  let v₀ : EuclideanSpace ℝ (Fin 1) := 0
  let τ : ℕ → ℝ := fun _ ↦ 1
  have hAb : A.toEuclideanLin v_hat = b := by simp [A, Matrix.toEuclideanLin, v_hat]
  have hnorm : ‖A‖ = 1 := l2_opNorm_one_fin
  have hv0_gap : ‖v₀ - v_hat‖ ^ 2 = 1 := by
    rw [show v₀ = 0 from rfl, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [v_hat, b]
  obtain ⟨Ω, _, P, X, hX_meas, hX_law, hX_ind, _⟩ := exists_iid ℕ μ
  have instP : IsProbabilityMeasure P := hX_ind.isProbabilityMeasure
  have hsupp : ∀ᵐ x ∂μ, x = WithLp.toLp 2 ![-1] ∨ x = WithLp.toLp 2 ![1] := by
    rw [ae_iff]
    let φ : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ Real.sqrt 1 • EuclideanSpace.single k (1 : ℝ)
    let p := PMF.ofFintype (fun _ : Fin 1 ↦ (1 : ℝ≥0∞)⁻¹) (by simp)
    have hμ_map : μ = p.toMeasure.map φ := by
      rw [show μ = coordVecMeasure 1 from rfl, coordVecMeasure_def, weightedCoordVecMeasure_def]
      congr 1
      · ext k i; simp [φ]
      · congr 1; ext k; simp [p]
    have hsub : {x : EuclideanSpace ℝ (Fin 1) |
        ¬ (x = WithLp.toLp 2 ![-1] ∨ x = WithLp.toLp 2 ![1])} ⊆
        ({WithLp.toLp 2 ![1]} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ := by
      intro x hx h1; exact hx (Or.inr h1)
    refine measure_mono_null hsub ?_
    rw [hμ_map, Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton _).compl]
    have hpre : φ ⁻¹' ({WithLp.toLp 2 ![1]} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ = ∅ := by
      ext k; fin_cases k
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false,
        iff_false, not_not, φ, Real.sqrt_one, one_smul]
      ext i; fin_cases i; simp
    rw [hpre, measure_empty]
  have hstep1 (x : EuclideanSpace ℝ (Fin 1))
      (hx : x = WithLp.toLp 2 ![-1] ∨ x = WithLp.toLp 2 ![1]) :
      sgdasStep A b 1 v₀ x = b := by
    rcases hx with hx | hx <;> rw [hx] <;> ext i <;> fin_cases i <;>
      simp [A, b, v₀, sgdasStep_apply, PiLp.inner_apply, Matrix.toEuclideanLin,
        EuclideanSpace.norm_eq]
  have hfix : ∀ᵐ ω ∂P, ∀ k : ℕ, sgdasIter A b τ v₀ X (k + 1) ω = b := by
    have h0 : ∀ᵐ ω ∂P, X 0 ω = WithLp.toLp 2 ![-1] ∨ X 0 ω = WithLp.toLp 2 ![1] := by
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) |
          x = WithLp.toLp 2 ![-1] ∨ x = WithLp.toLp 2 ![1]} :=
        (measurableSet_singleton _).union (measurableSet_singleton _)
      rw [ae_iff]
      change P (X 0 ⁻¹' {x | x = WithLp.toLp 2 ![-1] ∨ x = WithLp.toLp 2 ![1]}ᶜ) = 0
      rw [← Measure.map_apply (hX_meas 0) hm.compl, (hX_law 0).map_eq]
      rw [ae_iff] at hsupp
      simpa [Set.compl_def] using hsupp
    filter_upwards [h0] with ω hω0 k
    induction k with
    | zero =>
        rw [sgdasIter_succ, sgdasIter_zero]
        exact hstep1 (X 0 ω) hω0
    | succ k ih =>
        have hb0 : A.toEuclideanLin b - b = 0 := by rw [show b = v_hat from rfl, hAb, sub_self]
        rw [sgdasIter_succ, ih, sgdasStep_apply, hb0, inner_zero_left, mul_zero, zero_smul,
          sub_zero]
  have hdist0 : ∫ ω, ‖sgdasIter A b τ v₀ X 0 ω - v_hat‖ ^ 2 ∂P = 1 := by
    simp_rw [sgdasIter_zero]; simpa using hv0_gap
  have hdist_succ (k : ℕ) : ∫ ω, ‖sgdasIter A b τ v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P = 0 := by
    have hae : (fun ω ↦ ‖sgdasIter A b τ v₀ X (k + 1) ω - v_hat‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hfix] with ω hω
      rw [hω k]
      simp [v_hat]
    rw [integral_congr_ae hae, integral_zero]
  have hnot : ¬ StrictAnti (fun k ↦ ∫ ω, ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2 ∂P) := fun hs ↦ by
    have h12 : (fun k ↦ ∫ ω, ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2 ∂P) 2 <
        (fun k ↦ ∫ ω, ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2 ∂P) 1 := hs (by omega)
    dsimp only at h12; rw [hdist_succ 1, hdist_succ 0] at h12; exact lt_irrefl 0 h12
  exact ⟨by simpa using isIsotropicSampling_coordVecMeasure 1, hAb, hv0_gap,
    fun _ ↦ by rw [hnorm]; norm_num [τ], Ω, inferInstance, P, X, hX_ind, hX_law,
    hdist0, hdist_succ, hnot⟩

/-- Counterexample showing that expected squared residual in SGDAS is `Antitone` rather than
`StrictAnti` even when initialized at `v₀ = 0` with nonzero initial residual: for
`A = Matrix.of ![![1, 0], ![0, 0]]`, `μ = coordVecMeasure 2` (`c = 2`), `b = WithLp.toLp 2 ![0, 1]`,
`v₀ = 0` (`‖A v₀ - b‖ ^ 2 = 1 > 0`), and `τ = fun _ ↦ 1 / 4`, `Aᵀ (A v₀ - b) = 0` freezes every
iterate at `0` so the expected squared residual equals `1` for all `k`. -/
theorem erratum_thm_rangeconvergence_not_strictly_decreasing :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := 0
    let τ : ℕ → ℝ := fun _ ↦ 1 / 4
    IsIsotropicSampling μ 2 ∧ ‖A.toEuclideanLin v₀ - b‖ ^ 2 = 1 ∧
      (∀ k : ℕ, 0 < τ k ∧ τ k < 2 / (2 * ‖A‖ ^ 2)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X P ∧ (∀ k : ℕ, HasLaw (X k) μ P) ∧
        (∀ k : ℕ, ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P = 1) ∧
        ¬ StrictAnti (fun k ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := coordVecMeasure 2
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let v₀ : EuclideanSpace ℝ (Fin 2) := 0
  let τ : ℕ → ℝ := fun _ ↦ 1 / 4
  obtain ⟨_, hnorm, _, _⟩ := diag_one_zero_ata_and_norms
  have hb_norm : ‖A.toEuclideanLin v₀ - b‖ ^ 2 = 1 := by
    rw [show v₀ = 0 from rfl, map_zero, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; simp [b]
  obtain ⟨Ω, _, P, X, _, hX_law, hX_ind, _⟩ := exists_iid ℕ μ
  have instP : IsProbabilityMeasure P := hX_ind.isProbabilityMeasure
  have hinner0 (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪A.toEuclideanLin v₀ - b, A.toEuclideanLin x⟫_ℝ = 0 := by
    simp [A, v₀, b, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hfix (k : ℕ) (ω : Ω) : sgdasIter A b τ v₀ X k ω = 0 := by
    induction k with
    | zero => rw [sgdasIter_zero]
    | succ k ih =>
        rw [sgdasIter_succ, ih, sgdasStep_apply, hinner0, mul_zero, zero_smul, sub_zero]
  have hres1 (k : ℕ) : ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P = 1 := by
    simp_rw [hfix]; simpa [v₀] using hb_norm
  have hnot : ¬ StrictAnti
      (fun k ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P) := fun hs ↦ by
    have h01 : (fun k ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P) 1 <
        (fun k ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P) 0 := hs (by omega)
    dsimp only at h01; rw [hres1 0, hres1 1] at h01; exact lt_irrefl (1 : ℝ) h01
  exact ⟨isIsotropicSampling_coordVecMeasure 2, hb_norm, fun _ ↦ by rw [hnorm]; norm_num [τ],
    Ω, inferInstance, P, X, hX_ind, hX_law, hres1, hnot⟩

end Erratum5

section Erratum6

/-- Counterexample showing that for Frobenius-weighted coordinate sampling
(`p_k = ‖a_k‖² / ‖A‖_F²`),
a nonzero matrix `A = Matrix.of ![![1, 0], ![0, 0]]` with a zero column (`A.col 1 = 0`) assigns
probability `0` to `e₁` (so `M` exists without division by zero) and yields
`rdPrecondMatrix A μ = Matrix.diagonal ![1, 0] ≠ (∑ j, ‖a_j‖²)⁻¹ • 1`. -/
theorem erratum_frobenius_weighted_zero_col :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let μ := weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)
    A ≠ 0 ∧
      (∀ i j : Fin 2,
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      rdPrecondMatrix A μ = Matrix.diagonal ![1, 0] ∧
      rdPrecondMatrix A μ ≠
        (∑ j : Fin 2, ‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0
  have hcol0 : ‖WithLp.toLp 2 (A.col 0)‖ ^ 2 = 1 := by simp [A, EuclideanSpace.norm_sq_eq]
  have hcol1 : ‖WithLp.toLp 2 (A.col 1)‖ ^ 2 = 0 := by simp [A, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ j : Fin 2, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 = 1 := by
    simp [Fin.sum_univ_two, hcol0, hcol1]
  have hsupp (j : Fin 2) (hp : frobeniusWeightedCoordPMF A j ≠ 0) :
      WithLp.toLp 2 (A.col j) ≠ 0 := fun h0 ↦ hp (by
    rw [frobeniusWeightedCoordPMF_apply_of_ne_zero hA_ne j, h0, norm_zero, zero_pow two_ne_zero,
      zero_div, ENNReal.ofReal_zero])
  have hp0 : frobeniusWeightedCoordPMF A 0 ≠ 0 := fun h0 ↦ by
    have h := frobeniusWeightedCoordPMF_apply_of_ne_zero hA_ne 0
    rw [h0, hcol0, hsum, div_one, ENNReal.ofReal_one] at h; exact one_ne_zero h.symm
  have hp1 : frobeniusWeightedCoordPMF A 1 = 0 := by
    rw [frobeniusWeightedCoordPMF_apply_of_ne_zero hA_ne 1, hcol1, zero_div, ENNReal.ofReal_zero]
  have hM : rdPrecondMatrix A (weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)) =
      Matrix.diagonal ![1, 0] := by
    rw [rdPrecondMatrix_weightedCoordVecMeasure_eq_ite A _ hsupp]
    ext i j; fin_cases i <;> fin_cases j
    · simp [hp0, toReal_frobeniusWeightedCoordPMF_of_ne_zero hA_ne, hcol0, hsum]
    · simp
    · simp
    · simp [hp1]
  refine ⟨hA_ne, integrable_rdPrecondMatrix_weightedCoordVecMeasure A _, hM, fun hbad ↦ ?_⟩
  have h11 : rdPrecondMatrix A (weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)) 1 1 =
      (∑ j : Fin 2, ‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹ * 1 := by
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] using
      congrFun (congrFun hbad 1) 1
  rw [hM, hsum] at h11; norm_num at h11

end Erratum6

end Papers.arxiv_2306_01946

end
