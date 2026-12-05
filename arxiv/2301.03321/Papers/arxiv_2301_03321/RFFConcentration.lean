module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Kunal Dutta,
   "Dimensionality Reduction for Persistent Homology with Gaussian Kernels", arXiv:2301.03321
   (v1), https://arxiv.org/abs/2301.03321. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03321.PowerBalls
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Random Fourier Features: Unbiasedness and Finite-Sample Concentration

Formalization of Section 4.1 (Equation (9) and Theorem 9 Case (i)) of Boissonnat and Dutta
(`arXiv:2301.03321v1`) under standard Lean axioms:

1. **RFF probability space and feature map**: `rffFreqLaw` (`N(0, σ⁻² I_D)`), its characteristic
   function `charFun_rffFreqLaw` and cosine expectation `integral_cos_inner_rffFreqLaw`, product
   measure `rffMeasure`, and embeddings `rffRawMap` and `rffMap`.
2. **Exact trigonometric identity and unbiasedness**: `norm_sq_rffRawMap_sub`,
   `norm_sq_rffMap_sub`, range bounds `[0, 4]`, and `integral_norm_sq_rffMap_sub`.
3. **Sub-Gaussian / sub-exponential concentration and Theorem 9 Case (i)**:
   `measureReal_abs_norm_sq_rffMap_sub_ge_le`, `measureReal_abs_norm_sq_rffMap_sub_ge_mul_le`,
   `measureReal_not_rffMap_pair_distortion_le`, `measureReal_not_rffQuad_distortion_le`,
   `measureReal_exists_pair_abs_rffMap_sub_ge_le`, `rffMap_additive_approx_finite`,
   `measureReal_not_rffMap_distortion_le`, `chenPhillips_dimred_finite`,
   `chenPhillips_dimred_dist_finite`, and `exists_rffMap_distortion_finite`.

## Main declarations

* `Papers.arxiv_2301_03321.rffFreqLaw`, `Papers.arxiv_2301_03321.rffMeasure`,
  `Papers.arxiv_2301_03321.rffRawMap`, `Papers.arxiv_2301_03321.rffMap`.
* `Papers.arxiv_2301_03321.charFun_rffFreqLaw`,
  `Papers.arxiv_2301_03321.re_charFun_rffFreqLaw`,
  `Papers.arxiv_2301_03321.integral_cos_inner_rffFreqLaw`,
  `Papers.arxiv_2301_03321.norm_sq_rffRawMap_sub`,
  `Papers.arxiv_2301_03321.norm_sq_rffMap_sub`,
  `Papers.arxiv_2301_03321.integral_norm_sq_rffMap_sub`.
* `Papers.arxiv_2301_03321.measureReal_abs_norm_sq_rffMap_sub_ge_le`,
  `Papers.arxiv_2301_03321.measureReal_abs_norm_sq_rffMap_sub_ge_mul_le`,
  `Papers.arxiv_2301_03321.measureReal_not_rffMap_pair_distortion_le`,
  `Papers.arxiv_2301_03321.measureReal_not_rffQuad_distortion_le`,
  `Papers.arxiv_2301_03321.measureReal_exists_pair_abs_rffMap_sub_ge_le`,
  `Papers.arxiv_2301_03321.rffMap_additive_approx_finite`,
  `Papers.arxiv_2301_03321.measureReal_not_rffMap_distortion_le`,
  `Papers.arxiv_2301_03321.chenPhillips_dimred_finite`,
  `Papers.arxiv_2301_03321.chenPhillips_dimred_dist_finite`,
  `Papers.arxiv_2301_03321.exists_rffMap_distortion_finite`.

## Source correspondence

* `KernelsSocg23Arxiv.tex` (`arXiv:2301.03321v1`), Section 4.1:
  - Equation (9) — `rffFreqLaw`, `rffMeasure`, `rffRawMap`, `rffMap`,
    `norm_sq_rffMap_sub`, `integral_norm_sq_rffMap_sub`.
  - Theorem 9, Case (i) —
    `measureReal_abs_norm_sq_rffMap_sub_ge_le`, `measureReal_not_rffMap_pair_distortion_le`,
    `measureReal_exists_pair_abs_rffMap_sub_ge_le`, `rffMap_additive_approx_finite`,
    `measureReal_not_rffMap_distortion_le`, `chenPhillips_dimred_finite`,
    `chenPhillips_dimred_dist_finite`, `exists_rffMap_distortion_finite`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2301_03321

/-! ### Frequency Distribution and Product Measure -/

section FrequencyMeasure

/-- Frequency sampling distribution `N(0, σ⁻² I_D)` on `EuclideanSpace ℝ (Fin D)` obtained by
scaling a standard Gaussian vector by `σ⁻¹`. -/
noncomputable def rffFreqLaw (D : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin D)) :=
  Measure.map (fun z : EuclideanSpace ℝ (Fin D) ↦ σ⁻¹ • z)
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin D)))

/-- Unfolding formula for `rffFreqLaw`. -/
theorem rffFreqLaw_def (D : ℕ) (σ : ℝ) :
    rffFreqLaw D σ = Measure.map (fun z : EuclideanSpace ℝ (Fin D) ↦ σ⁻¹ • z)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin D))) := by
  unfold rffFreqLaw; rfl

/-- `rffFreqLaw D σ` is a probability measure for all `D` and `σ`. -/
instance instIsProbabilityMeasureRffFreqLaw (D : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (rffFreqLaw D σ) := by
  rw [rffFreqLaw]
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin D) ↦ σ⁻¹ • z)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin D))) := by
    fun_prop
  infer_instance

/-- Characteristic function of `rffFreqLaw D σ`: for `σ ≠ 0` and `u : EuclideanSpace ℝ (Fin D)`,
`charFun (rffFreqLaw D σ) u = Complex.exp (-‖u‖ ^ 2 / (2 * σ ^ 2))`. -/
theorem charFun_rffFreqLaw (D : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (u : EuclideanSpace ℝ (Fin D)) :
    charFun (rffFreqLaw D σ) u = Complex.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [rffFreqLaw, charFun_map_smul, ProbabilityTheory.charFun_stdGaussian]
  congr 1
  have hnorm : ‖σ⁻¹ • u‖ ^ 2 = (σ⁻¹) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hreal : -‖σ⁻¹ • u‖ ^ 2 / 2 = -‖u‖ ^ 2 / (2 * σ ^ 2) := by
    rw [hnorm]
    field_simp
  exact_mod_cast hreal

/-- The real part of the characteristic function of `rffFreqLaw D σ` at `x - y` equals
`gaussianKernel σ x y` whenever `σ ≠ 0`. -/
theorem re_charFun_rffFreqLaw (D : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (x y : EuclideanSpace ℝ (Fin D)) :
    (charFun (rffFreqLaw D σ) (x - y)).re = gaussianKernel σ x y := by
  rw [charFun_rffFreqLaw D hσ (x - y)]
  have hexp : Complex.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) =
      Complex.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hexp, Complex.ofReal_re, gaussianKernel_def]

/-- The real part of the characteristic function of `rffFreqLaw D σ` at `u` equals
`gaussianKernel σ u 0` whenever `σ ≠ 0`. -/
theorem re_charFun_rffFreqLaw_zero (D : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (u : EuclideanSpace ℝ (Fin D)) :
    (charFun (rffFreqLaw D σ) u).re = gaussianKernel σ u 0 := by
  simpa using re_charFun_rffFreqLaw D hσ u 0

/-- Expectation of `Real.cos ⟪v, x - y⟫_ℝ` under `rffFreqLaw D σ` equals `gaussianKernel σ x y`
whenever `σ ≠ 0`. -/
theorem integral_cos_inner_rffFreqLaw (D : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ∫ v, Real.cos ⟪v, x - y⟫_ℝ ∂(rffFreqLaw D σ) = gaussianKernel σ x y := by
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦
      Complex.exp (⟪v, x - y⟫_ℝ * Complex.I)) (rffFreqLaw D σ) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun v ↦ ?_)
    exact (Complex.norm_exp_ofReal_mul_I ⟪v, x - y⟫_ℝ).le
  have hre : (∫ v : EuclideanSpace ℝ (Fin D),
      Complex.exp (⟪v, x - y⟫_ℝ * Complex.I) ∂(rffFreqLaw D σ)).re =
      ∫ v : EuclideanSpace ℝ (Fin D), Real.cos ⟪v, x - y⟫_ℝ ∂(rffFreqLaw D σ) := by
    have hcomm := integral_re hint
    refine hcomm.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_))
    exact Complex.exp_ofReal_mul_I_re ⟪v, x - y⟫_ℝ
  rw [← hre, ← charFun_apply, re_charFun_rffFreqLaw D hσ x y]

/-- Single-frequency expectation `∫ v, 2 * (1 - Real.cos ⟪v, x - y⟫_ℝ) ∂(rffFreqLaw D σ)` equals
`gaussianKernelDistSq σ x y` whenever `σ ≠ 0`. -/
theorem integral_two_sub_two_cos_rffFreqLaw (D : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ∫ v, 2 * (1 - Real.cos ⟪v, x - y⟫_ℝ) ∂(rffFreqLaw D σ) = gaussianKernelDistSq σ x y := by
  have hcos_int : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ Real.cos ⟪v, x - y⟫_ℝ)
      (rffFreqLaw D σ) :=
    Integrable.of_bound (by fun_prop) 1
      (Filter.Eventually.of_forall fun v ↦ Real.abs_cos_le_one _)
  rw [integral_const_mul, integral_sub (integrable_const 1) hcos_int, integral_const,
    integral_cos_inner_rffFreqLaw D hσ x y, gaussianKernelDistSq_def]
  simp [Measure.real]

/-- Product probability measure of `m` independent frequency vectors drawn from
`rffFreqLaw D σ`. -/
noncomputable def rffMeasure (D m : ℕ) (σ : ℝ) : Measure (Fin m → EuclideanSpace ℝ (Fin D)) :=
  Measure.pi fun _ : Fin m ↦ rffFreqLaw D σ

/-- Unfolding formula for `rffMeasure`. -/
theorem rffMeasure_def (D m : ℕ) (σ : ℝ) :
    rffMeasure D m σ = Measure.pi fun _ : Fin m ↦ rffFreqLaw D σ := by
  unfold rffMeasure; rfl

/-- `rffMeasure D m σ` is a probability measure for all `D`, `m`, and `σ`. -/
instance instIsProbabilityMeasureRffMeasure (D m : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (rffMeasure D m σ) := by
  rw [rffMeasure]
  infer_instance

end FrequencyMeasure

/-! ### Random Fourier Features Map and Trigonometric Identities -/

section RFFMap

/-- Unnormalized Random Fourier Features embedding `x ↦ (cos ⟪ω i, x⟫, sin ⟪ω i, x⟫)_{i : Fin m}`
into `EuclideanSpace ℝ (Fin m × Fin 2)`. -/
noncomputable def rffRawMap {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin m × Fin 2) :=
  WithLp.toLp 2 fun p : Fin m × Fin 2 ↦
    if p.2 = 0 then Real.cos ⟪ω p.1, x⟫_ℝ else Real.sin ⟪ω p.1, x⟫_ℝ

/-- Unfolding formula for `rffRawMap`. -/
theorem rffRawMap_def {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    rffRawMap m ω x = WithLp.toLp 2 fun p : Fin m × Fin 2 ↦
      if p.2 = 0 then Real.cos ⟪ω p.1, x⟫_ℝ else Real.sin ⟪ω p.1, x⟫_ℝ := by
  unfold rffRawMap; rfl

/-- Coordinate evaluation of `rffRawMap`. -/
@[simp]
theorem rffRawMap_apply {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (p : Fin m × Fin 2) :
    rffRawMap m ω x p = if p.2 = 0 then Real.cos ⟪ω p.1, x⟫_ℝ else Real.sin ⟪ω p.1, x⟫_ℝ := by
  rw [rffRawMap_def]

/-- Normalized Random Fourier Features embedding
`x ↦ (1 / Real.sqrt m) • (cos ⟪ω i, x⟫, sin ⟪ω i, x⟫)_{i : Fin m}` into
`EuclideanSpace ℝ (Fin m × Fin 2)`. -/
noncomputable def rffMap {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin m × Fin 2) :=
  WithLp.toLp 2 fun p : Fin m × Fin 2 ↦
    (1 / Real.sqrt (m : ℝ)) * if p.2 = 0 then Real.cos ⟪ω p.1, x⟫_ℝ else Real.sin ⟪ω p.1, x⟫_ℝ

/-- Unfolding formula for `rffMap`. -/
theorem rffMap_def {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    rffMap m ω x = WithLp.toLp 2 fun p : Fin m × Fin 2 ↦
      (1 / Real.sqrt (m : ℝ)) *
        if p.2 = 0 then Real.cos ⟪ω p.1, x⟫_ℝ else Real.sin ⟪ω p.1, x⟫_ℝ := by
  unfold rffMap; rfl

/-- Coordinate evaluation of `rffMap`. -/
@[simp]
theorem rffMap_apply {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (p : Fin m × Fin 2) :
    rffMap m ω x p = (1 / Real.sqrt (m : ℝ)) *
      if p.2 = 0 then Real.cos ⟪ω p.1, x⟫_ℝ else Real.sin ⟪ω p.1, x⟫_ℝ := by
  rw [rffMap_def]

/-- `rffMap` is the `(1 / Real.sqrt m)`-rescaling of `rffRawMap`. -/
theorem rffMap_eq_smul_rffRawMap {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    rffMap m ω x = (1 / Real.sqrt (m : ℝ)) • rffRawMap m ω x := by
  ext p
  simp

/-- Exact trigonometric expansion of the squared Euclidean distance under `rffRawMap`. -/
theorem norm_sq_rffRawMap_sub {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x y : EuclideanSpace ℝ (Fin D)) :
    ‖rffRawMap m ω x - rffRawMap m ω y‖ ^ 2 =
      ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, rffRawMap_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sub_right, Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq ⟪ω i, x⟫_ℝ + Real.sin_sq_add_cos_sq ⟪ω i, y⟫_ℝ

/-- Exact trigonometric expansion of the squared Euclidean distance under `rffMap`. -/
theorem norm_sq_rffMap_sub {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x y : EuclideanSpace ℝ (Fin D)) :
    ‖rffMap m ω x - rffMap m ω y‖ ^ 2 =
      (1 / (m : ℝ)) * ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ) := by
  rw [rffMap_eq_smul_rffRawMap, rffMap_eq_smul_rffRawMap, ← smul_sub, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m),
    norm_sq_rffRawMap_sub, one_div]

/-- Nonnegativity of `‖rffMap m ω x - rffMap m ω y‖ ^ 2`. -/
theorem norm_sq_rffMap_sub_nonneg {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x y : EuclideanSpace ℝ (Fin D)) :
    0 ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 :=
  sq_nonneg _

/-- Uniform upper bound `‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ 4`. -/
theorem norm_sq_rffMap_sub_le_four {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x y : EuclideanSpace ℝ (Fin D)) :
    ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ 4 := by
  rw [norm_sq_rffMap_sub]
  have hsum : ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ) ≤ (m : ℝ) * 4 := by
    calc ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ)
        ≤ ∑ _ : Fin m, (4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          linarith [Real.neg_one_le_cos ⟪ω i, x - y⟫_ℝ]
      _ = (m : ℝ) * 4 := by simp
  have hinv_nonneg : 0 ≤ (1 / (m : ℝ)) := by positivity
  calc (1 / (m : ℝ)) * ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ)
      ≤ (1 / (m : ℝ)) * ((m : ℝ) * 4) := mul_le_mul_of_nonneg_left hsum hinv_nonneg
    _ = ((1 / (m : ℝ)) * (m : ℝ)) * 4 := by ring
    _ ≤ 1 * 4 := by
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        by_cases hm : m = 0
        · simp [hm]
        · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
          simp [one_div, inv_mul_cancel₀ hm']
    _ = 4 := one_mul 4

/-- **Unbiasedness of RFF squared Euclidean distances**: for `m > 0` and `σ ≠ 0`,
`𝔼[‖rffMap m ω x - rffMap m ω y‖ ^ 2] = gaussianKernelDistSq σ x y`. -/
theorem integral_norm_sq_rffMap_sub {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ∫ ω, ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∂(rffMeasure D m σ) = gaussianKernelDistSq σ x y := by
  have hcont (i : Fin m) :
      Continuous fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦
        2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ) := by
    fun_prop
  simp_rw [norm_sq_rffMap_sub]
  rw [integral_const_mul, integral_finsetSum]
  · have hcoord (i : Fin m) :
        (∫ ω : Fin m → EuclideanSpace ℝ (Fin D),
          2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ) ∂(rffMeasure D m σ)) =
          gaussianKernelDistSq σ x y := by
      have hmp : MeasurePreserving (Function.eval i) (rffMeasure D m σ) (rffFreqLaw D σ) :=
        measurePreserving_eval (fun _ : Fin m ↦ rffFreqLaw D σ) i
      have hcont_v : Continuous fun v : EuclideanSpace ℝ (Fin D) ↦
          2 * (1 - Real.cos ⟪v, x - y⟫_ℝ) := by
        fun_prop
      have h0 := integral_two_sub_two_cos_rffFreqLaw D hσ x y
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        hcont_v.aestronglyMeasurable] at h0
      exact h0
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  · intro i _
    refine Integrable.of_bound (hcont i).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.cos_le_one ⟪ω i, x - y⟫_ℝ])]
    linarith [Real.neg_one_le_cos ⟪ω i, x - y⟫_ℝ]

end RFFMap

/-! ### Sub-Gaussian / Hoeffding Concentration for a Single Pair -/

section SinglePairConcentration

private lemma hasSubgaussianMGF_measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} {c : ℝ≥0} (hZ : HasSubgaussianMGF Z c μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hsub : {ω | t ≤ |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} := by
    intro ω hω
    rcases le_abs.mp (show t ≤ |Z ω| from hω) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have h1 : μ.real {ω | t ≤ Z ω} ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) := hZ.measure_ge_le ht
  have h2 : μ.real {ω | t ≤ -Z ω} ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) := hZ.neg.measure_ge_le ht
  calc μ.real {ω | t ≤ |Z ω|}
      ≤ μ.real ({ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real {ω | t ≤ Z ω} + μ.real {ω | t ≤ -Z ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by linarith

private lemma hasSubgaussianMGF_norm_sq_rffMap_sub {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin D)) :
    HasSubgaussianMGF
      (fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y)
      ⟨4 / (m : ℝ), by positivity⟩ (rffMeasure D m σ) := by
  let g : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ 2 * (1 - Real.cos ⟪v, x - y⟫_ℝ)
  have hg_meas : Measurable g := by dsimp [g]; fun_prop
  let X : Fin m → (Fin m → EuclideanSpace ℝ (Fin D)) → ℝ := fun i ω ↦ g (ω i)
  have hX_exp (i : Fin m) : (rffMeasure D m σ)[X i] = gaussianKernelDistSq σ x y := by
    have hmp : MeasurePreserving (Function.eval i) (rffMeasure D m σ) (rffFreqLaw D σ) :=
      measurePreserving_eval (fun _ : Fin m ↦ rffFreqLaw D σ) i
    have h0 := integral_two_sub_two_cos_rffFreqLaw D hσ x y
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      hg_meas.aestronglyMeasurable] at h0
    exact h0
  have hX_subG (i : Fin m) :
      HasSubgaussianMGF (fun ω ↦ X i ω - gaussianKernelDistSq σ x y) 4 (rffMeasure D m σ) := by
    have hbound : ∀ᵐ ω ∂(rffMeasure D m σ), X i ω ∈ Set.Icc (0 : ℝ) 4 :=
      Filter.Eventually.of_forall fun ω ↦
        ⟨by dsimp [X, g]; linarith [Real.cos_le_one ⟪ω i, x - y⟫_ℝ],
         by dsimp [X, g]; linarith [Real.neg_one_le_cos ⟪ω i, x - y⟫_ℝ]⟩
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (hg_meas.comp (measurable_pi_apply i)).aemeasurable hbound
    have hc : ((‖(4 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 4 := by
      ext
      simp
      norm_num
    change HasSubgaussianMGF (fun ω ↦ X i ω - (rffMeasure D m σ)[X i])
      ((‖(4 : ℝ) - 0‖₊ / 2) ^ 2) (rffMeasure D m σ) at hsg
    rw [hX_exp i, hc] at hsg
    exact hsg
  have hindep_raw : iIndepFun X (rffMeasure D m σ) :=
    ProbabilityTheory.iIndepFun_pi (fun _ : Fin m ↦ hg_meas.aemeasurable)
  have hindep :
      iIndepFun (fun i ω ↦ X i ω - gaussianKernelDistSq σ x y) (rffMeasure D m σ) :=
    hindep_raw.comp (fun _ z ↦ z - gaussianKernelDistSq σ x y) (fun _ ↦ by fun_prop)
  have hsum_sg :
      HasSubgaussianMGF
        (fun ω ↦ ∑ i : Fin m, (X i ω - gaussianKernelDistSq σ x y))
        (∑ _ : Fin m, (4 : ℝ≥0)) (rffMeasure D m σ) :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep fun i _ ↦ hX_subG i
  have hscaled := hsum_sg.const_mul (1 / (m : ℝ))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfun_eq :
      (fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦
        (1 / (m : ℝ)) * ∑ i : Fin m, (X i ω - gaussianKernelDistSq σ x y)) =
      fun ω ↦ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y := by
    ext ω
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_sq_rffMap_sub]
    dsimp [X, g]
    field_simp
  have hc_eq :
      (⟨(1 / (m : ℝ)) ^ 2, sq_nonneg _⟩ * ∑ _ : Fin m, (4 : ℝ≥0)) =
      (⟨4 / (m : ℝ), by positivity⟩ : ℝ≥0) := by
    ext
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * 4) = 4 / (m : ℝ)
    field_simp
  rw [hfun_eq, hc_eq] at hscaled
  exact hscaled

/-- **Single-pair additive Hoeffding tail bound**: for any `m > 0`, `σ ≠ 0`, `x, y ∈ ℝ^D`, and
`t ≥ 0`, the deviation `|‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y|` exceeds
`t` with probability at most `2 * Real.exp (-(m : ℝ) * t ^ 2 / 8)`. -/
theorem measureReal_abs_norm_sq_rffMap_sub_ge_le {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin D)) {t : ℝ} (ht : 0 ≤ t) :
    (rffMeasure D m σ).real
        {ω | t ≤ |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y|} ≤
      2 * Real.exp (-(m : ℝ) * t ^ 2 / 8) := by
  have h := hasSubgaussianMGF_measureReal_abs_ge_le
    (hasSubgaussianMGF_norm_sq_rffMap_sub hm hσ x y) ht
  convert h using 2
  congr 1
  change -(m : ℝ) * t ^ 2 / 8 = -t ^ 2 / (2 * (4 / (m : ℝ)))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  ring

/-- **Single-pair multiplicative relative-error tail bound**: for any `m > 0`, `σ ≠ 0`,
`x, y ∈ ℝ^D`, and `ε ≥ 0`, the relative deviation exceeds `ε * gaussianKernelDistSq σ x y` with
probability at most `2 * Real.exp (-(m : ℝ) * ε ^ 2 * gaussianKernelDistSq σ x y ^ 2 / 8)`. -/
theorem measureReal_abs_norm_sq_rffMap_sub_ge_mul_le {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin D)) {ε : ℝ} (hε : 0 ≤ ε) :
    (rffMeasure D m σ).real
        {ω | ε * gaussianKernelDistSq σ x y ≤
          |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y|} ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 * gaussianKernelDistSq σ x y ^ 2 / 8) := by
  have ht : 0 ≤ ε * gaussianKernelDistSq σ x y :=
    mul_nonneg hε (gaussianKernelDistSq_nonneg σ x y)
  have h := measureReal_abs_norm_sq_rffMap_sub_ge_le hm hσ x y ht
  convert h using 3
  ring

end SinglePairConcentration

/-! ### Theorem 9 Case (i): Uniform Concentration over Finite Point Sets -/

section FinitePointSetConcentration

private lemma measurable_norm_sq_rffMap_sub {D : ℕ} (m : ℕ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    Measurable fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦
      ‖rffMap m ω x - rffMap m ω y‖ ^ 2 := by
  have heq : (fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦
      ‖rffMap m ω x - rffMap m ω y‖ ^ 2) =
      fun ω ↦ (1 / (m : ℝ)) * ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ) :=
    funext fun ω ↦ norm_sq_rffMap_sub m ω x y
  rw [heq]
  fun_prop

private lemma two_mul_card_lt_pairs_le_sq (n : ℕ) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card ≤ n ^ 2 := by
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hdisj : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1
    rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
    rw [Finset.mem_filter] at hq
    exact lt_asymm hp1.2 hq.2
  have hcard_swap : (S.image Prod.swap).card = S.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hunion_le : (S ∪ S.image Prod.swap).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, hcard_swap, ← two_mul, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin] at hunion_le
  rw [sq]
  exact hunion_le

/-- Every finite point set `P` in `EuclideanSpace ℝ (Fin D)` admits a strictly positive lower
bound `d_min > 0` on the pairwise Gaussian kernel distance `gaussianKernelDist σ x y` for distinct
points `x ≠ y` in `P` whenever `σ ≠ 0`. -/
theorem exists_pos_lowerBound_gaussianKernelDist {D : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) :
    ∃ d_min : ℝ, 0 < d_min ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d_min ≤ gaussianKernelDist σ x y := by
  by_cases hoff : P.offDiag.Nonempty
  · refine ⟨P.offDiag.inf' hoff fun p ↦ gaussianKernelDist σ p.1 p.2, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hnorm_pos : 0 < ‖p.1 - p.2‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have harg_neg : -‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnorm_pos) (by positivity)
      have hk_lt_one : gaussianKernel σ p.1 p.2 < 1 := by
        rw [gaussianKernel_def]
        exact Real.exp_lt_one_iff.mpr harg_neg
      have hd_sq_pos : 0 < gaussianKernelDistSq σ p.1 p.2 := by
        rw [gaussianKernelDistSq_def]
        linarith
      rw [gaussianKernelDist_def]
      exact Real.sqrt_pos.mpr hd_sq_pos
    · intro x hx y hy hxy
      exact Finset.inf'_le (fun p ↦ gaussianKernelDist σ p.1 p.2)
        ((Finset.mem_offDiag (x := (x, y))).mpr ⟨hx, hy, hxy⟩)
  · refine ⟨1, zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
    exfalso
    exact hoff ⟨(x, y), (Finset.mem_offDiag (x := (x, y))).mpr ⟨hx, hy, hxy⟩⟩

/-- **Uniform-over-pairs additive tail bound**: for any finite set `P ⊂ ℝ^D`, `m > 0`, `σ ≠ 0`,
and `t ≥ 0`, the probability that some pair `(x, y) ∈ P × P` violates
`|‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t` is at most
`(P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 8)`. -/
theorem measureReal_exists_pair_abs_rffMap_sub_ge_le {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) {t : ℝ} (ht : 0 ≤ t) :
    (rffMeasure D m σ).real
        {ω | ¬ ∀ x ∈ P, ∀ y ∈ P,
          |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} ≤
      (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 8) := by
  let e := P.equivFin
  let pairs := Finset.univ.filter fun p : Fin P.card × Fin P.card ↦ p.1 < p.2
  let badPair : Fin P.card × Fin P.card → Set (Fin m → EuclideanSpace ℝ (Fin D)) := fun p ↦
    {ω | t ≤ |‖rffMap m ω (e.symm p.1).1 - rffMap m ω (e.symm p.2).1‖ ^ 2 -
      gaussianKernelDistSq σ (e.symm p.1).1 (e.symm p.2).1|}
  have hsub :
      {ω | ¬ ∀ x ∈ P, ∀ y ∈ P,
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} ⊆
        ⋃ p ∈ pairs, badPair p := by
    intro ω hω
    push Not at hω
    obtain ⟨x, hx, y, hy, hgt⟩ := hω
    let i := e ⟨x, hx⟩
    let j := e ⟨y, hy⟩
    have hxi : (e.symm i).1 = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    have hyj : (e.symm j).1 = y := congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
    rcases lt_trichotomy i j with hij | hij | hji
    · refine Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      change t ≤ |‖rffMap m ω (e.symm i).1 - rffMap m ω (e.symm j).1‖ ^ 2 -
        gaussianKernelDistSq σ (e.symm i).1 (e.symm j).1|
      rw [hxi, hyj]
      exact hgt.le
    · exfalso
      have hxy : x = y := by
        have hval := congrArg (fun k ↦ (e.symm k).1) hij
        simpa [hxi, hyj] using hval
      subst hxy
      simp at hgt
      linarith
    · refine Set.mem_iUnion₂.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, ?_⟩
      change t ≤ |‖rffMap m ω (e.symm j).1 - rffMap m ω (e.symm i).1‖ ^ 2 -
        gaussianKernelDistSq σ (e.symm j).1 (e.symm i).1|
      rw [hxi, hyj, norm_sub_rev, gaussianKernelDistSq_comm]
      exact hgt.le
  have hcard : (2 : ℝ) * (pairs.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    exact_mod_cast two_mul_card_lt_pairs_le_sq P.card
  calc (rffMeasure D m σ).real
        {ω | ¬ ∀ x ∈ P, ∀ y ∈ P,
          |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t}
      ≤ (rffMeasure D m σ).real (⋃ p ∈ pairs, badPair p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ pairs, (rffMeasure D m σ).real (badPair p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ pairs, (2 * Real.exp (-(m : ℝ) * t ^ 2 / 8)) :=
        Finset.sum_le_sum fun p _ ↦
          measureReal_abs_norm_sq_rffMap_sub_ge_le hm hσ (e.symm p.1).1 (e.symm p.2).1 ht
    _ = ((2 : ℝ) * (pairs.card : ℝ)) * Real.exp (-(m : ℝ) * t ^ 2 / 8) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)

/-- **Finite-set additive RFF concentration**: for any finite set `P ⊂ ℝ^D`, `σ ≠ 0`, `t > 0`,
`δ > 0`, and `m ≥ ⌈8 * Real.log ((P.card : ℝ) ^ 2 / δ) / t ^ 2⌉₊` with `0 < m`, the pairwise
squared RFF distances approximate `gaussianKernelDistSq σ` within additive error `t` across all
`x, y ∈ P` with probability at least `1 - δ`. -/
theorem rffMap_additive_approx_finite {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) {t δ : ℝ} (ht : 0 < t) (hδ0 : 0 < δ)
    (hm_bound : ⌈8 * Real.log ((P.card : ℝ) ^ 2 / δ) / t ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | ∀ x ∈ P, ∀ y ∈ P,
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} := by
  let G : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ x ∈ P, ∀ y ∈ P,
      |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t}
  have hG_meas : MeasurableSet G := by
    have heq : G = ⋂ x ∈ P, ⋂ y ∈ P,
        {ω | |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} := by
      ext ω
      simp [G]
    rw [heq]
    refine MeasurableSet.biInter P.countable_toSet fun x _ ↦
      MeasurableSet.biInter P.countable_toSet fun y _ ↦ ?_
    exact measurableSet_le
      (Measurable.norm ((measurable_norm_sq_rffMap_sub m x y).sub measurable_const))
      measurable_const
  have hcompl : (rffMeasure D m σ).real Gᶜ ≤ δ := by
    have htail : (rffMeasure D m σ).real Gᶜ ≤
        (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 8) :=
      measureReal_exists_pair_abs_rffMap_sub_ge_le hm hσ P ht.le
    by_cases hcard0 : P.card = 0
    · have hzero : (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 8) = 0 := by simp [hcard0]
      linarith
    · have hn_pos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
      have hn2_pos : 0 < (P.card : ℝ) ^ 2 := sq_pos_of_pos hn_pos
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
      have hceil : 8 * Real.log ((P.card : ℝ) ^ 2 / δ) / t ^ 2 ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_bound)
      have hlog_le : Real.log ((P.card : ℝ) ^ 2 / δ) ≤ (m : ℝ) * t ^ 2 / 8 := by
        have hmul := mul_le_mul_of_nonneg_right hceil ht2_pos.le
        have hcancel : 8 * Real.log ((P.card : ℝ) ^ 2 / δ) / t ^ 2 * t ^ 2 =
            8 * Real.log ((P.card : ℝ) ^ 2 / δ) := div_mul_cancel₀ _ ht2_pos.ne'
        rw [hcancel] at hmul
        linarith
      have hexp_le : Real.exp (-(m : ℝ) * t ^ 2 / 8) ≤ δ / (P.card : ℝ) ^ 2 := by
        have hneg : -(m : ℝ) * t ^ 2 / 8 ≤ -Real.log ((P.card : ℝ) ^ 2 / δ) := by linarith
        calc Real.exp (-(m : ℝ) * t ^ 2 / 8)
            ≤ Real.exp (-Real.log ((P.card : ℝ) ^ 2 / δ)) := Real.exp_le_exp.mpr hneg
          _ = (Real.exp (Real.log ((P.card : ℝ) ^ 2 / δ)))⁻¹ := Real.exp_neg _
          _ = ((P.card : ℝ) ^ 2 / δ)⁻¹ := by
              rw [Real.exp_log (div_pos hn2_pos hδ0)]
          _ = δ / (P.card : ℝ) ^ 2 := inv_div _ _
      have hbound : (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 8) ≤ δ := by
        calc (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 8)
            ≤ (P.card : ℝ) ^ 2 * (δ / (P.card : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hexp_le hn2_pos.le
          _ = δ := mul_div_cancel₀ _ hn2_pos.ne'
      exact htail.trans hbound
  have hsum := probReal_add_probReal_compl (μ := rffMeasure D m σ) hG_meas
  linarith

private lemma two_mul_one_sub_cos_le_sq_aux (θ : ℝ) : 2 * (1 - Real.cos θ) ≤ θ ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hid := Real.sin_sq_add_cos_sq (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h2
    linarith
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma exp_le_one_add_add_sq_mul_exp_max (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp (max u 0) := by
  by_cases hu0 : 0 ≤ u
  · rw [max_eq_left hu0]
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
    have hsum : (∑ m ∈ Finset.range 2, (u : ℂ) ^ m / (m.factorial : ℂ)) = (1 + u : ℝ) := by
      simp [Finset.sum_range_succ]
    have hnorm : ‖(u : ℂ)‖ = u := by simp [Complex.norm_real, abs_of_nonneg hu0]
    rw [← Complex.ofReal_exp, hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      hnorm] at h
    linarith [(abs_le.mp h).2]
  · push Not at hu0
    rw [max_eq_right hu0.le, Real.exp_zero, mul_one]
    by_cases hu1 : -1 ≤ u
    · have habs : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith
      have h := Real.abs_exp_sub_one_sub_id_le habs
      linarith [(abs_le.mp h).2]
    · push Not at hu1
      have hexp : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0.le
      nlinarith

private lemma integrable_exp_mul_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun g : ℝ ↦ Real.exp (c * g ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
  have hb : 0 < 1 / 2 - c := by linarith
  have heq : (fun g : ℝ ↦ Real.exp (c * g ^ 2) * (gaussianPDF 0 1 g).toReal) =
      fun g : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * g ^ 2) := by
    ext g
    rw [toReal_gaussianPDF, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm (Real.exp (c * g ^ 2)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

private lemma integral_exp_five_twelfths_sq_gaussianReal_le :
    ∫ g : ℝ, Real.exp ((5 / 12 : ℝ) * g ^ 2) ∂(gaussianReal 0 1) ≤ 5 / 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun g : ℝ ↦ gaussianPDFReal 0 1 g • Real.exp ((5 / 12 : ℝ) * g ^ 2)) =
      fun g : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 12 : ℝ) * g ^ 2) := by
    ext g
    rw [gaussianPDFReal_def, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian (1 / 12 : ℝ)]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrad : Real.pi / (1 / 12 : ℝ) = 12 * Real.pi := by ring
  have hprod : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (12 * Real.pi) = Real.sqrt 6 := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [hrad, hprod]
  have hsq : Real.sqrt 6 ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 6]

private lemma integral_sq_gaussianReal :
    ∫ g : ℝ, g ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 1] = 1 := by
    simp
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

private lemma mgf_quad_dominated_gaussianReal {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ g : ℝ, 0 ≤ f g) (hf2 : ∀ g : ℝ, f g ≤ g ^ 2) {t : ℝ} (ht : |t| ≤ 1 / 12) :
    let μf := ∫ g : ℝ, f g ∂(gaussianReal 0 1)
    Integrable (fun g : ℝ ↦ Real.exp (t * (f g - μf))) (gaussianReal 0 1) ∧
    mgf (fun g : ℝ ↦ f g - μf) (gaussianReal 0 1) t ≤ Real.exp (108 * t ^ 2) := by
  intro μf
  have hg2_int : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hf_int : Integrable f (gaussianReal 0 1) :=
    Integrable.mono' hg2_int hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 g)]; exact hf2 g)
  have hμ0 : 0 ≤ μf := integral_nonneg hf0
  have hμ1 : μf ≤ 1 := by
    calc μf ≤ ∫ g : ℝ, g ^ 2 ∂(gaussianReal 0 1) :=
          integral_mono hf_int hg2_int hf2
      _ = 1 := integral_sq_gaussianReal
  have habs_diff (g : ℝ) : |f g - μf| ≤ g ^ 2 + 1 := by
    rw [abs_le]
    exact ⟨by linarith [hf0 g, sq_nonneg g], by linarith [hf2 g]⟩
  have hmax_le (g : ℝ) : max (t * (f g - μf)) 0 ≤ 1 / 12 + g ^ 2 / 12 := by
    refine max_le ?_ (by positivity)
    have hmul : t * (f g - μf) ≤ |t| * |f g - μf| := by
      rw [← abs_mul]; exact le_abs_self _
    have hprod : |t| * |f g - μf| ≤ (1 / 12 : ℝ) * (g ^ 2 + 1) :=
      mul_le_mul ht (habs_diff g) (abs_nonneg _) (by norm_num)
    linarith
  have hexp_int : Integrable (fun g : ℝ ↦ Real.exp (t * (f g - μf))) (gaussianReal 0 1) := by
    have hdom : Integrable (fun g : ℝ ↦ Real.exp (1 / 12 : ℝ) * Real.exp ((1 / 12 : ℝ) * g ^ 2))
        (gaussianReal 0 1) :=
      (integrable_exp_mul_sq_gaussianReal (by norm_num : (1 / 12 : ℝ) < 1 / 2)).const_mul _
    refine Integrable.mono' hdom (by fun_prop) (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [le_max_left (t * (f g - μf)) 0, hmax_le g])
  refine ⟨hexp_int, ?_⟩
  have hpt (g : ℝ) : Real.exp (t * (f g - μf)) ≤
      1 + t * (f g - μf) +
        36 * Real.exp (1 / 12 : ℝ) * t ^ 2 * Real.exp ((5 / 12 : ℝ) * g ^ 2) := by
    have h1 := exp_le_one_add_add_sq_mul_exp_max (t * (f g - μf))
    have h6 : g ^ 2 + 1 ≤ 6 * Real.exp (g ^ 2 / 6) := by
      have hlin := Real.add_one_le_exp (g ^ 2 / 6)
      linarith
    have h36 : (f g - μf) ^ 2 ≤ 36 * Real.exp (g ^ 2 / 3) := by
      calc (f g - μf) ^ 2 = |f g - μf| ^ 2 := (sq_abs _).symm
        _ ≤ (g ^ 2 + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (habs_diff g) 2
        _ ≤ (6 * Real.exp (g ^ 2 / 6)) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
        _ = 36 * Real.exp (g ^ 2 / 3) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            ring_nf
    have hexp_max : Real.exp (max (t * (f g - μf)) 0) ≤ Real.exp (1 / 12 + g ^ 2 / 12) :=
      Real.exp_le_exp.mpr (hmax_le g)
    have hquad : (t * (f g - μf)) ^ 2 * Real.exp (max (t * (f g - μf)) 0) ≤
        36 * Real.exp (1 / 12 : ℝ) * t ^ 2 * Real.exp ((5 / 12 : ℝ) * g ^ 2) := by
      calc (t * (f g - μf)) ^ 2 * Real.exp (max (t * (f g - μf)) 0)
          = t ^ 2 * ((f g - μf) ^ 2 * Real.exp (max (t * (f g - μf)) 0)) := by ring
        _ ≤ t ^ 2 * ((36 * Real.exp (g ^ 2 / 3)) * Real.exp (1 / 12 + g ^ 2 / 12)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
            exact mul_le_mul h36 hexp_max (Real.exp_nonneg _) (by positivity)
        _ = 36 * Real.exp (1 / 12 : ℝ) * t ^ 2 * Real.exp ((5 / 12 : ℝ) * g ^ 2) := by
            have hexp_sum : g ^ 2 / 3 + (1 / 12 + g ^ 2 / 12) =
                (1 / 12 : ℝ) + (5 / 12 : ℝ) * g ^ 2 := by ring
            rw [mul_assoc 36, ← Real.exp_add, hexp_sum, Real.exp_add]
            ring
    linarith
  have h5_int : Integrable (fun g : ℝ ↦ Real.exp ((5 / 12 : ℝ) * g ^ 2)) (gaussianReal 0 1) :=
    integrable_exp_mul_sq_gaussianReal (by norm_num)
  have hlin_int : Integrable (fun g : ℝ ↦ t * (f g - μf)) (gaussianReal 0 1) :=
    (hf_int.sub (integrable_const μf)).const_mul t
  have h12_int : Integrable (fun g : ℝ ↦ 1 + t * (f g - μf)) (gaussianReal 0 1) :=
    (integrable_const 1).add hlin_int
  have h3_int : Integrable
      (fun g : ℝ ↦ 36 * Real.exp (1 / 12 : ℝ) * t ^ 2 * Real.exp ((5 / 12 : ℝ) * g ^ 2))
      (gaussianReal 0 1) :=
    h5_int.const_mul _
  have hrhs_int : Integrable
      (fun g : ℝ ↦ 1 + t * (f g - μf) +
        36 * Real.exp (1 / 12 : ℝ) * t ^ 2 * Real.exp ((5 / 12 : ℝ) * g ^ 2))
      (gaussianReal 0 1) :=
    h12_int.add h3_int
  have hint_le : mgf (fun g : ℝ ↦ f g - μf) (gaussianReal 0 1) t ≤
      1 + 36 * Real.exp (1 / 12 : ℝ) * t ^ 2 *
        (∫ g : ℝ, Real.exp ((5 / 12 : ℝ) * g ^ 2) ∂(gaussianReal 0 1)) := by
    have hsplit1 := integral_add h12_int h3_int
    have hsplit2 := integral_add (integrable_const (1 : ℝ) (μ := gaussianReal 0 1)) hlin_int
    have hle1 : mgf (fun g : ℝ ↦ f g - μf) (gaussianReal 0 1) t ≤
        ∫ g : ℝ, (1 + t * (f g - μf) +
          36 * Real.exp (1 / 12 : ℝ) * t ^ 2 * Real.exp ((5 / 12 : ℝ) * g ^ 2))
          ∂(gaussianReal 0 1) :=
      integral_mono hexp_int hrhs_int hpt
    have hmean0 : ∫ g : ℝ, t * (f g - μf) ∂(gaussianReal 0 1) = 0 := by
      rw [integral_const_mul, integral_sub hf_int (integrable_const μf), integral_const]
      simp [Measure.real, μf]
    have hone : ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) = 1 := by
      rw [integral_const]; simp [Measure.real]
    have h3_eq : ∫ g : ℝ,
        36 * Real.exp (1 / 12 : ℝ) * t ^ 2 * Real.exp ((5 / 12 : ℝ) * g ^ 2)
          ∂(gaussianReal 0 1) =
        36 * Real.exp (1 / 12 : ℝ) * t ^ 2 *
          (∫ g : ℝ, Real.exp ((5 / 12 : ℝ) * g ^ 2) ∂(gaussianReal 0 1)) :=
      integral_const_mul _ _
    linarith
  have hexp12 : Real.exp (1 / 12 : ℝ) ≤ 6 / 5 := by
    have h11 : (11 / 12 : ℝ) ≤ Real.exp (-1 / 12 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 12 : ℝ)]
    have hinv : Real.exp (1 / 12 : ℝ) = (Real.exp (-1 / 12 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hinv]
    have hle : (Real.exp (-1 / 12 : ℝ))⁻¹ ≤ (11 / 12 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h11
    linarith [show (11 / 12 : ℝ)⁻¹ ≤ 6 / 5 by norm_num]
  have h108 : 36 * Real.exp (1 / 12 : ℝ) * t ^ 2 *
      (∫ g : ℝ, Real.exp ((5 / 12 : ℝ) * g ^ 2) ∂(gaussianReal 0 1)) ≤ 108 * t ^ 2 := by
    have hprod : Real.exp (1 / 12 : ℝ) *
        (∫ g : ℝ, Real.exp ((5 / 12 : ℝ) * g ^ 2) ∂(gaussianReal 0 1)) ≤ (6 / 5) * (5 / 2) :=
      mul_le_mul hexp12 integral_exp_five_twelfths_sq_gaussianReal_le
        (integral_nonneg fun _ ↦ Real.exp_nonneg _) (by norm_num)
    nlinarith [sq_nonneg t]
  have hexp_ge : 1 + 108 * t ^ 2 ≤ Real.exp (108 * t ^ 2) := by
    linarith [Real.add_one_le_exp (108 * t ^ 2)]
  linarith

private lemma map_inner_stdGaussian_unit {D : ℕ} {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).map (fun z ↦ ⟪u, z⟫_ℝ) = gaussianReal 0 1 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin D)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D)) u
  have hfun : (fun z : EuclideanSpace ℝ (Fin D) ↦ ⟪u, z⟫_ℝ) = L := by
    ext z; simp [L]
  have hnorm : ‖L‖ = 1 := by
    simpa [L] using (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).norm_map u |>.trans hu
  rw [hfun, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hnorm]
  simp

private lemma map_inner_rffFreqLaw_unit {D : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1) :
    (rffFreqLaw D σ).map (fun v ↦ ⟪v, σ • u⟫_ℝ) = gaussianReal 0 1 := by
  rw [rffFreqLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun v : EuclideanSpace ℝ (Fin D) ↦ ⟪v, σ • u⟫_ℝ) ∘
      fun z : EuclideanSpace ℝ (Fin D) ↦ σ⁻¹ • z) = fun z ↦ ⟪u, z⟫_ℝ := by
    ext z
    rw [Function.comp_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    field_simp
  rw [hcomp]
  exact map_inner_stdGaussian_unit hu

private lemma iid_quad_dominated_tail_le {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ g : ℝ, 0 ≤ f g) (hf2 : ∀ g : ℝ, f g ≤ g ^ 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let μf := ∫ g : ℝ, f g ∂(gaussianReal 0 1)
    (rffMeasure D m σ).real
        {ω | s ≤ |(1 / (m : ℝ)) * ∑ i : Fin m, f ⟪ω i, σ • u⟫_ℝ - μf|} ≤
      2 * Real.exp (-(m : ℝ) * s ^ 2 / 432) := by
  intro μf
  let proj : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ ⟪v, σ • u⟫_ℝ
  have hproj_meas : Measurable proj := by dsimp [proj]; fun_prop
  let Y : Fin m → (Fin m → EuclideanSpace ℝ (Fin D)) → ℝ :=
    fun i ω ↦ f ⟪ω i, σ • u⟫_ℝ - μf
  have hY_meas (i : Fin m) : Measurable (Y i) :=
    (hf_meas.comp (hproj_meas.comp (measurable_pi_apply i))).sub measurable_const
  have hlaw (i : Fin m) : Measure.map (proj ∘ Function.eval i) (rffMeasure D m σ) =
      gaussianReal 0 1 := by
    have hmp : MeasurePreserving (Function.eval i) (rffMeasure D m σ) (rffFreqLaw D σ) := by
      rw [rffMeasure_def]
      exact measurePreserving_eval (fun _ : Fin m ↦ rffFreqLaw D σ) i
    rw [← Measure.map_map hproj_meas (measurable_pi_apply i), hmp.map_eq]
    exact map_inner_rffFreqLaw_unit hσ hu
  have hident (i : Fin m) : IdentDistrib (Y i) (fun g : ℝ ↦ f g - μf)
      (rffMeasure D m σ) (gaussianReal 0 1) := by
    let subμ : ℝ → ℝ := fun g ↦ f g - μf
    have hsubμ_meas : Measurable subμ := hf_meas.sub measurable_const
    let evalProj : (Fin m → EuclideanSpace ℝ (Fin D)) → ℝ := proj ∘ Function.eval i
    have heval_meas : Measurable evalProj := hproj_meas.comp (measurable_pi_apply i)
    refine { aemeasurable_fst := (hY_meas i).aemeasurable
             aemeasurable_snd := hsubμ_meas.aemeasurable
             map_eq := ?_ }
    rw [show Y i = subμ ∘ evalProj from rfl, ← Measure.map_map hsubμ_meas heval_meas]
    exact congrArg (Measure.map subμ) (hlaw i)
  have hindep : iIndepFun Y (rffMeasure D m σ) := by
    let g1 : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ f (proj v) - μf
    have hg1_meas : Measurable g1 := (hf_meas.comp hproj_meas).sub measurable_const
    have hraw : iIndepFun (fun (i : Fin m) (ω : Fin m → EuclideanSpace ℝ (Fin D)) ↦ g1 (ω i))
        (Measure.pi fun _ : Fin m ↦ rffFreqLaw D σ) :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ hg1_meas.aemeasurable
    simpa [rffMeasure_def, Y, g1, proj] using hraw
  let lam : ℝ := s / 216
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam_abs : |lam| ≤ 1 / 12 := by
    rw [abs_of_nonneg hlam0]; dsimp [lam]; linarith
  have hlam_neg_abs : |-lam| ≤ 1 / 12 := by rwa [abs_neg]
  obtain ⟨hint_pos_1d, hmgf_pos_1d⟩ := mgf_quad_dominated_gaussianReal hf_meas hf0 hf2 hlam_abs
  obtain ⟨hint_neg_1d, hmgf_neg_1d⟩ := mgf_quad_dominated_gaussianReal hf_meas hf0 hf2 hlam_neg_abs
  have hint_pos (i : Fin m) :
      Integrable (fun ω ↦ Real.exp (lam * Y i ω)) (rffMeasure D m σ) :=
    ((hident i).comp (measurable_const_mul lam).exp).integrable_iff.mpr hint_pos_1d
  have hint_neg (i : Fin m) :
      Integrable (fun ω ↦ Real.exp (lam * (-Y i ω))) (rffMeasure D m σ) := by
    have h1 : Integrable (fun ω ↦ Real.exp ((-lam) * Y i ω)) (rffMeasure D m σ) :=
      ((hident i).comp (measurable_const_mul (-lam)).exp).integrable_iff.mpr hint_neg_1d
    simpa [mul_neg, neg_mul] using h1
  let S : (Fin m → EuclideanSpace ℝ (Fin D)) → ℝ := ∑ i : Fin m, Y i
  have hS_int_pos : Integrable (fun ω ↦ Real.exp (lam * S ω)) (rffMeasure D m σ) :=
    hindep.integrable_exp_mul_sum hY_meas fun i _ ↦ hint_pos i
  have hS_int_neg : Integrable (fun ω ↦ Real.exp (lam * (-S) ω)) (rffMeasure D m σ) := by
    have heq : -S = ∑ i : Fin m, -Y i := by ext ω; simp [S]
    have hindep_neg : iIndepFun (fun i ↦ -Y i) (rffMeasure D m σ) :=
      hindep.comp (fun _ z ↦ -z) fun _ ↦ measurable_neg
    rw [heq]
    exact hindep_neg.integrable_exp_mul_sum (fun i ↦ (hY_meas i).neg) fun i _ ↦ hint_neg i
  have hmgf_S_pos : mgf S (rffMeasure D m σ) lam ≤ Real.exp (108 * (m : ℝ) * lam ^ 2) := by
    rw [hindep.mgf_sum hY_meas Finset.univ]
    calc ∏ i : Fin m, mgf (Y i) (rffMeasure D m σ) lam
        = ∏ _ : Fin m, mgf (fun g : ℝ ↦ f g - μf) (gaussianReal 0 1) lam :=
          Finset.prod_congr rfl fun i _ ↦ mgf_congr_of_identDistrib _ _ (hident i) lam
      _ = (mgf (fun g : ℝ ↦ f g - μf) (gaussianReal 0 1) lam) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Real.exp (108 * lam ^ 2)) ^ m := pow_le_pow_left₀ mgf_nonneg hmgf_pos_1d m
      _ = Real.exp (108 * (m : ℝ) * lam ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
  have hmgf_S_neg : mgf (-S) (rffMeasure D m σ) lam ≤ Real.exp (108 * (m : ℝ) * lam ^ 2) := by
    have hneg_eq : mgf (-S) (rffMeasure D m σ) lam = mgf S (rffMeasure D m σ) (-lam) := by
      simp [mgf, mul_neg, neg_mul]
    rw [hneg_eq, hindep.mgf_sum hY_meas Finset.univ]
    calc ∏ i : Fin m, mgf (Y i) (rffMeasure D m σ) (-lam)
        = ∏ _ : Fin m, mgf (fun g : ℝ ↦ f g - μf) (gaussianReal 0 1) (-lam) :=
          Finset.prod_congr rfl fun i _ ↦ mgf_congr_of_identDistrib _ _ (hident i) (-lam)
      _ = (mgf (fun g : ℝ ↦ f g - μf) (gaussianReal 0 1) (-lam)) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Real.exp (108 * (-lam) ^ 2)) ^ m := pow_le_pow_left₀ mgf_nonneg hmgf_neg_1d m
      _ = Real.exp (108 * (m : ℝ) * lam ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp_alg : -lam * ((m : ℝ) * s) + 108 * (m : ℝ) * lam ^ 2 = -(m : ℝ) * s ^ 2 / 432 := by
    dsimp [lam]; ring
  have hup : (rffMeasure D m σ).real {ω | (m : ℝ) * s ≤ S ω} ≤
      Real.exp (-(m : ℝ) * s ^ 2 / 432) := by
    calc (rffMeasure D m σ).real {ω | (m : ℝ) * s ≤ S ω}
        ≤ Real.exp (-lam * ((m : ℝ) * s)) * mgf S (rffMeasure D m σ) lam :=
          measure_ge_le_exp_mul_mgf ((m : ℝ) * s) hlam0 hS_int_pos
      _ ≤ Real.exp (-lam * ((m : ℝ) * s)) * Real.exp (108 * (m : ℝ) * lam ^ 2) :=
          mul_le_mul_of_nonneg_left hmgf_S_pos (Real.exp_nonneg _)
      _ = Real.exp (-(m : ℝ) * s ^ 2 / 432) := by rw [← Real.exp_add, hexp_alg]
  have hlo : (rffMeasure D m σ).real {ω | (m : ℝ) * s ≤ (-S) ω} ≤
      Real.exp (-(m : ℝ) * s ^ 2 / 432) := by
    calc (rffMeasure D m σ).real {ω | (m : ℝ) * s ≤ (-S) ω}
        ≤ Real.exp (-lam * ((m : ℝ) * s)) * mgf (-S) (rffMeasure D m σ) lam :=
          measure_ge_le_exp_mul_mgf ((m : ℝ) * s) hlam0 hS_int_neg
      _ ≤ Real.exp (-lam * ((m : ℝ) * s)) * Real.exp (108 * (m : ℝ) * lam ^ 2) :=
          mul_le_mul_of_nonneg_left hmgf_S_neg (Real.exp_nonneg _)
      _ = Real.exp (-(m : ℝ) * s ^ 2 / 432) := by rw [← Real.exp_add, hexp_alg]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsub : {ω | s ≤ |(1 / (m : ℝ)) * ∑ i : Fin m, f ⟪ω i, σ • u⟫_ℝ - μf|} ⊆
      {ω | (m : ℝ) * s ≤ S ω} ∪ {ω | (m : ℝ) * s ≤ (-S) ω} := by
    intro ω hω
    have hS_ω : S ω = (m : ℝ) * ((1 / (m : ℝ)) * ∑ i : Fin m, f ⟪ω i, σ • u⟫_ℝ - μf) := by
      simp only [S, Finset.sum_apply, Y, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rcases le_abs.mp (show s ≤ _ from hω) with h1 | h2
    · refine Or.inl ?_
      change (m : ℝ) * s ≤ S ω
      rw [hS_ω]
      exact mul_le_mul_of_nonneg_left h1 hm_pos.le
    · exact Or.inr (by change (m : ℝ) * s ≤ -S ω; rw [hS_ω]; nlinarith)
  calc (rffMeasure D m σ).real
        {ω | s ≤ |(1 / (m : ℝ)) * ∑ i : Fin m, f ⟪ω i, σ • u⟫_ℝ - μf|}
      ≤ (rffMeasure D m σ).real ({ω | (m : ℝ) * s ≤ S ω} ∪ {ω | (m : ℝ) * s ≤ (-S) ω}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (rffMeasure D m σ).real {ω | (m : ℝ) * s ≤ S ω} +
          (rffMeasure D m σ).real {ω | (m : ℝ) * s ≤ (-S) ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(m : ℝ) * s ^ 2 / 432) := by linarith

/-- **Single-vector quadratic projection concentration under `rffMeasure`**: for any `m > 0`,
`σ ≠ 0`, `u : EuclideanSpace ℝ (Fin D)`, and `ε ∈ [0, 1]`, the event where the empirical average
`(1 / m) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2` fails to lie in
`[(1 - ε) * ‖u‖ ^ 2, (1 + ε) * ‖u‖ ^ 2]` has `rffMeasure D m σ`-probability at most
`2 * Real.exp (-(m : ℝ) * ε ^ 2 / 432)`. -/
theorem measureReal_not_rffQuad_distortion_le {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (u : EuclideanSpace ℝ (Fin D)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (rffMeasure D m σ).real
        {ω | ¬ ((1 - ε) * ‖u‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 ∧
          (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2)} ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 / 432) := by
  by_cases hu0 : u = 0
  · subst hu0
    have hempty : {ω : Fin m → EuclideanSpace ℝ (Fin D) |
        ¬ ((1 - ε) * ‖(0 : EuclideanSpace ℝ (Fin D))‖ ^ 2 ≤
            (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • (0 : EuclideanSpace ℝ (Fin D))⟫_ℝ ^ 2 ∧
          (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • (0 : EuclideanSpace ℝ (Fin D))⟫_ℝ ^ 2 ≤
            (1 + ε) * ‖(0 : EuclideanSpace ℝ (Fin D))‖ ^ 2)} = ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]
    positivity
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let v : EuclideanSpace ℝ (Fin D) := ‖u‖⁻¹ • u
    have hv : ‖v‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hnorm_pos.ne']
    have htail := iid_quad_dominated_tail_le hm hσ hv (f := fun g : ℝ ↦ g ^ 2)
      (by fun_prop) (fun g ↦ sq_nonneg g) (fun _ ↦ le_rfl) hε0 hε1
    dsimp only at htail
    rw [integral_sq_gaussianReal] at htail
    have hsub : {ω : Fin m → EuclideanSpace ℝ (Fin D) |
        ¬ ((1 - ε) * ‖u‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 ∧
          (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2)} ⊆
        {ω | ε ≤ |(1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 - 1|} := by
      intro ω hω
      by_contra hgood
      rcases abs_lt.mp (lt_of_not_ge (show ¬ ε ≤ _ from hgood)) with ⟨h1, h2⟩
      have hscale : (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 =
          ‖u‖ ^ 2 * ((1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2) := by
        have hv_u : u = ‖u‖ • v := by
          dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        conv_lhs => rw [hv_u]
        have hterm (i : Fin m) : ⟪ω i, σ • (‖u‖ • v)⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ⟪ω i, σ • v⟫_ℝ ^ 2 := by
          rw [smul_comm σ ‖u‖ v, real_inner_smul_right, mul_pow]
        simp_rw [hterm, ← Finset.mul_sum]
        ring
      have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
      exact hω ⟨by rw [hscale]; nlinarith, by rw [hscale]; nlinarith⟩
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans htail

/-- **Scale-free single-pair relative RFF tail bound**: for any `m > 0`, `σ ≠ 0`,
`x, y ∈ ℝ^D`, and `ε ∈ [0, 1]`, the event where `‖rffMap m ω x - rffMap m ω y‖ ^ 2` fails to lie
in `[(1 - ε) * gaussianKernelDistSq σ x y, (1 + ε) * gaussianKernelDistSq σ x y]` has
`rffMeasure D m σ`-probability at most `2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152)`. -/
theorem measureReal_not_rffMap_pair_distortion_le {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin D)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (rffMeasure D m σ).real
        {ω | ¬ ((1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
          ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y)} ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) := by
  by_cases hxy : x = y
  · subst hxy
    have hempty : {ω : Fin m → EuclideanSpace ℝ (Fin D) |
        ¬ ((1 - ε) * gaussianKernelDistSq σ x x ≤ ‖rffMap m ω x - rffMap m ω x‖ ^ 2 ∧
          ‖rffMap m ω x - rffMap m ω x‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x x)} = ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]
    positivity
  · let w : EuclideanSpace ℝ (Fin D) := σ⁻¹ • (x - y)
    let α : ℝ := ‖w‖
    have hw_ne : w ≠ 0 := smul_ne_zero (inv_ne_zero hσ) (sub_ne_zero.mpr hxy)
    have hα_pos : 0 < α := norm_pos_iff.mpr hw_ne
    have hα_sq : α ^ 2 = ‖x - y‖ ^ 2 / σ ^ 2 := by
      dsimp [α, w]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, inv_mul_eq_div]
    have hdk_eq : gaussianKernelDistSq σ x y = 2 * (1 - Real.exp (-α ^ 2 / 2)) := by
      rw [gaussianKernelDistSq_def, gaussianKernel_def, hα_sq]
      congr 3
      ring
    by_cases hα1 : 1 ≤ α
    · have hdk_ge : 2 / 3 ≤ gaussianKernelDistSq σ x y := by
        have hexp_le : Real.exp (-α ^ 2 / 2) ≤ 2 / 3 := by
          have h1 : -α ^ 2 / 2 ≤ -1 / 2 := by nlinarith
          have h2 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
            linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
          have h3 : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
            have heq : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
              rw [← Real.exp_neg]; ring_nf
            rw [heq]
            exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
          exact (Real.exp_le_exp.mpr h1).trans h3
        rw [hdk_eq]
        linarith
      have hsub : {ω | ¬ ((1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
            ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y)} ⊆
          {ω | ε * gaussianKernelDistSq σ x y ≤
            |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y|} := by
        intro ω hω
        by_contra hlt
        rcases abs_lt.mp (lt_of_not_ge (show ¬ ε * gaussianKernelDistSq σ x y ≤ _ from hlt))
          with ⟨h1, h2⟩
        exact hω ⟨by linarith, by linarith⟩
      calc (rffMeasure D m σ).real
            {ω | ¬ ((1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
              ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y)}
          ≤ (rffMeasure D m σ).real
              {ω | ε * gaussianKernelDistSq σ x y ≤
                |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y|} :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 * gaussianKernelDistSq σ x y ^ 2 / 8) :=
            measureReal_abs_norm_sq_rffMap_sub_ge_mul_le hm hσ x y hε0
        _ ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hsq : (4 / 9 : ℝ) ≤ gaussianKernelDistSq σ x y ^ 2 := by nlinarith
            have hm_nonneg : 0 ≤ (m : ℝ) * ε ^ 2 := by positivity
            nlinarith
    · push Not at hα1
      let u : EuclideanSpace ℝ (Fin D) := α⁻¹ • w
      have hu : ‖u‖ = 1 := by
        dsimp [u, α]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos),
          inv_mul_cancel₀ hα_pos.ne']
      let f : ℝ → ℝ := fun g ↦ 2 * (1 - Real.cos (α * g)) / α ^ 2
      have hf_meas : Measurable f := by dsimp [f]; fun_prop
      have hf0 (g : ℝ) : 0 ≤ f g := by
        dsimp [f]; exact div_nonneg (by linarith [Real.cos_le_one (α * g)]) (sq_nonneg α)
      have hf2 (g : ℝ) : f g ≤ g ^ 2 := by
        dsimp [f]
        rw [div_le_iff₀ (sq_pos_of_pos hα_pos)]
        simpa [mul_pow, mul_comm] using two_mul_one_sub_cos_le_sq_aux (α * g)
      have hμf_eq : (∫ g : ℝ, f g ∂(gaussianReal 0 1)) = gaussianKernelDistSq σ x y / α ^ 2 := by
        have hlaw := map_inner_rffFreqLaw_unit hσ hu
        rw [← hlaw, integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
        have hinner (v : EuclideanSpace ℝ (Fin D)) : α * ⟪v, σ • u⟫_ℝ = ⟪v, x - y⟫_ℝ := by
          dsimp [u, w]
          rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
          have hα_ne : α ≠ 0 := hα_pos.ne'
          field_simp
        have hcongr : (fun v : EuclideanSpace ℝ (Fin D) ↦ f ⟪v, σ • u⟫_ℝ) =
            fun v ↦ (2 * (1 - Real.cos ⟪v, x - y⟫_ℝ)) / α ^ 2 := by
          ext v; dsimp [f]; rw [hinner]
        rw [hcongr, integral_div, integral_two_sub_two_cos_rffFreqLaw D hσ x y]
      let μf : ℝ := gaussianKernelDistSq σ x y / α ^ 2
      have hμf_le1 : μf ≤ 1 := by
        dsimp [μf]; rw [hdk_eq, div_le_one (sq_pos_of_pos hα_pos)]
        linarith [Real.add_one_le_exp (-α ^ 2 / 2)]
      have hμf_ge : 5 / 8 ≤ μf := by
        have habs : |-α ^ 2 / 2| ≤ 1 := by
          rw [abs_of_neg (by nlinarith [sq_pos_of_pos hα_pos])]; nlinarith
        have hbd := Real.exp_bound habs (n := 2) (by norm_num)
        have hsum : (∑ k ∈ Finset.range 2, (-α ^ 2 / 2) ^ k / (k.factorial : ℝ)) =
            1 - α ^ 2 / 2 := by
          simp [Finset.sum_range_succ]
          ring
        have hrhs : |-α ^ 2 / 2| ^ 2 * ((2 + 1 : ℕ) / ((Nat.factorial 2 : ℝ) * (2 : ℕ))) =
            (3 / 16 : ℝ) * α ^ 4 := by
          rw [sq_abs]
          norm_num
          ring
        rw [hsum, hrhs] at hbd
        have hexp_hi : Real.exp (-α ^ 2 / 2) ≤ 1 - α ^ 2 / 2 + (3 / 16 : ℝ) * α ^ 4 := by
          linarith [(abs_le.mp hbd).2]
        dsimp [μf]
        rw [hdk_eq, le_div_iff₀ (sq_pos_of_pos hα_pos)]
        have hα_sq_lt1 : α ^ 2 < 1 := by nlinarith [hα_pos, hα1]
        have hα4_le : α ^ 4 ≤ α ^ 2 := by nlinarith [sq_pos_of_pos hα_pos, hα_sq_lt1]
        linarith
      have hs0 : 0 ≤ ε * μf := by positivity
      have hs1 : ε * μf ≤ 1 := by nlinarith
      have htail := iid_quad_dominated_tail_le hm hσ hu hf_meas hf0 hf2 hs0 hs1
      dsimp only at htail
      rw [hμf_eq] at htail
      have hsub : {ω | ¬ ((1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
            ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y)} ⊆
          {ω | ε * μf ≤ |(1 / (m : ℝ)) * ∑ i : Fin m, f ⟪ω i, σ • u⟫_ℝ - μf|} := by
        intro ω hω
        by_contra hlt
        have hlt' : |(1 / (m : ℝ)) * ∑ i : Fin m, f ⟪ω i, σ • u⟫_ℝ - μf| < ε * μf :=
          lt_of_not_ge hlt
        have hinner (i : Fin m) : α * ⟪ω i, σ • u⟫_ℝ = ⟪ω i, x - y⟫_ℝ := by
          dsimp [u, w]
          rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
          have hα_ne : α ≠ 0 := hα_pos.ne'
          field_simp
        have havg : (1 / (m : ℝ)) * ∑ i : Fin m, f ⟪ω i, σ • u⟫_ℝ =
            ‖rffMap m ω x - rffMap m ω y‖ ^ 2 / α ^ 2 := by
          rw [norm_sq_rffMap_sub, mul_div_assoc, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [f]
          rw [hinner]
        rw [havg] at hlt'
        rcases abs_lt.mp hlt' with ⟨h1, h2⟩
        have hpos2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
        have hlo := mul_lt_mul_of_pos_right h1 hpos2
        have hhi := mul_lt_mul_of_pos_right h2 hpos2
        have hcancel1 : (‖rffMap m ω x - rffMap m ω y‖ ^ 2 / α ^ 2 - μf) * α ^ 2 =
            ‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y := by
          dsimp [μf]; field_simp
        have hcancel2 : ε * μf * α ^ 2 = ε * gaussianKernelDistSq σ x y := by
          dsimp [μf]; field_simp
        rw [hcancel1, neg_mul, hcancel2] at hlo
        rw [hcancel1, hcancel2] at hhi
        exact hω ⟨by linarith, by linarith⟩
      calc (rffMeasure D m σ).real
            {ω | ¬ ((1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
              ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y)}
          ≤ 2 * Real.exp (-(m : ℝ) * (ε * μf) ^ 2 / 432) :=
            (measureReal_mono hsub (measure_ne_top _ _)).trans htail
        _ ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hsq : (25 / 64 : ℝ) ≤ μf ^ 2 := by nlinarith
            have hm_nonneg : 0 ≤ (m : ℝ) * ε ^ 2 := by positivity
            have hmul : (25 / 64 : ℝ) * ((m : ℝ) * ε ^ 2) ≤ μf ^ 2 * ((m : ℝ) * ε ^ 2) :=
              mul_le_mul_of_nonneg_right hsq hm_nonneg
            linarith [show (m : ℝ) * (ε * μf) ^ 2 = μf ^ 2 * ((m : ℝ) * ε ^ 2) by ring]

private lemma rffMap_dist_distortion_of_sq {D m : ℕ} {σ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)} {x y : EuclideanSpace ℝ (Fin D)}
    (hlo : (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2)
    (hhi : ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y) :
    (1 - ε) * gaussianKernelDist σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ∧
    ‖rffMap m ω x - rffMap m ω y‖ ≤ (1 + ε) * gaussianKernelDist σ x y := by
  have h1e_nonneg : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hd_nonneg : 0 ≤ gaussianKernelDist σ x y := gaussianKernelDist_nonneg σ x y
  have hnorm_nonneg : 0 ≤ ‖rffMap m ω x - rffMap m ω y‖ := norm_nonneg _
  refine ⟨?_, ?_⟩
  · have hsq_lo : ((1 - ε) * gaussianKernelDist σ x y) ^ 2 ≤
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 := by
      calc ((1 - ε) * gaussianKernelDist σ x y) ^ 2
          = (1 - ε) ^ 2 * gaussianKernelDistSq σ x y := by
            rw [mul_pow, gaussianKernelDist_sq]
        _ ≤ (1 - ε) * gaussianKernelDistSq σ x y := by
            refine mul_le_mul_of_nonneg_right ?_ (gaussianKernelDistSq_nonneg σ x y)
            nlinarith
        _ ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 := hlo
    nlinarith [mul_nonneg h1e_nonneg hd_nonneg]
  · have hsq_hi : ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤
        ((1 + ε) * gaussianKernelDist σ x y) ^ 2 := by
      calc ‖rffMap m ω x - rffMap m ω y‖ ^ 2
          ≤ (1 + ε) * gaussianKernelDistSq σ x y := hhi
        _ ≤ (1 + ε) ^ 2 * gaussianKernelDistSq σ x y := by
            refine mul_le_mul_of_nonneg_right ?_ (gaussianKernelDistSq_nonneg σ x y)
            nlinarith
        _ = ((1 + ε) * gaussianKernelDist σ x y) ^ 2 := by
            rw [mul_pow, gaussianKernelDist_sq]
    nlinarith [mul_nonneg (show 0 ≤ 1 + ε by linarith) hd_nonneg]

/-- **Uniform-over-pairs relative-error tail bound**: for any finite set `P ⊂ ℝ^D`, `m > 0`,
`σ ≠ 0`, and `ε ∈ [0, 1]`, the failure probability of the `(1 ± ε)` relative squared-distance
guarantee on `P` is at most `(P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152)`. -/
theorem measureReal_not_rffMap_distortion_le {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (rffMeasure D m σ).real
        {ω | ¬ ∀ x ∈ P, ∀ y ∈ P,
          (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
          ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y} ≤
      (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) := by
  let e := P.equivFin
  let pairs := Finset.univ.filter fun p : Fin P.card × Fin P.card ↦ p.1 < p.2
  let badPair : Fin P.card × Fin P.card → Set (Fin m → EuclideanSpace ℝ (Fin D)) := fun p ↦
    {ω | ¬ ((1 - ε) * gaussianKernelDistSq σ (e.symm p.1).1 (e.symm p.2).1 ≤
        ‖rffMap m ω (e.symm p.1).1 - rffMap m ω (e.symm p.2).1‖ ^ 2 ∧
      ‖rffMap m ω (e.symm p.1).1 - rffMap m ω (e.symm p.2).1‖ ^ 2 ≤
        (1 + ε) * gaussianKernelDistSq σ (e.symm p.1).1 (e.symm p.2).1)}
  have hsub :
      {ω | ¬ ∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y} ⊆
        ⋃ p ∈ pairs, badPair p := by
    intro ω hω
    push Not at hω
    obtain ⟨x, hx, y, hy, hbad⟩ := hω
    let i := e ⟨x, hx⟩
    let j := e ⟨y, hy⟩
    have hxi : (e.symm i).1 = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    have hyj : (e.symm j).1 = y := congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
    rcases lt_trichotomy i j with hij | hij | hji
    · refine Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      intro hok
      rw [hxi, hyj] at hok
      exact not_le_of_gt (hbad hok.1) hok.2
    · exfalso
      have hxy : x = y := by
        have hval := congrArg (fun k ↦ (e.symm k).1) hij
        simpa [hxi, hyj] using hval
      subst hxy
      simp at hbad
    · refine Set.mem_iUnion₂.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, ?_⟩
      intro hok
      rw [hxi, hyj, norm_sub_rev, gaussianKernelDistSq_comm] at hok
      exact not_le_of_gt (hbad hok.1) hok.2
  have hcard : (2 : ℝ) * (pairs.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    exact_mod_cast two_mul_card_lt_pairs_le_sq P.card
  calc (rffMeasure D m σ).real
        {ω | ¬ ∀ x ∈ P, ∀ y ∈ P,
          (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
          ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y}
      ≤ (rffMeasure D m σ).real (⋃ p ∈ pairs, badPair p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ pairs, (rffMeasure D m σ).real (badPair p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ pairs, (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152)) :=
        Finset.sum_le_sum fun p _ ↦
          measureReal_not_rffMap_pair_distortion_le hm hσ (e.symm p.1).1 (e.symm p.2).1 hε0 hε1
    _ = ((2 : ℝ) * (pairs.card : ℝ)) * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)

/-- **Theorem 9, Case (i) (squared-distance form)**: for any
finite point set `P ⊂ ℝ^D`, `σ ≠ 0`, `ε ∈ (0, 1)`, and `δ > 0`, choosing `m > 0` with
`m ≥ ⌈1152 * Real.log ((P.card : ℝ) ^ 2 / δ) / ε ^ 2⌉₊` guarantees that `rffMap m ω` preserves
all pairwise squared Gaussian kernel distances on `P` up to `(1 ± ε)` with probability at least
`1 - δ`. -/
theorem chenPhillips_dimred_finite {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hm_bound : ⌈1152 * Real.log ((P.card : ℝ) ^ 2 / δ) / ε ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | ∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y} := by
  let G : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ x ∈ P, ∀ y ∈ P,
      (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
      ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y}
  have hG_meas : MeasurableSet G := by
    have heq : G = ⋂ x ∈ P, ⋂ y ∈ P,
        ({ω | (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2} ∩
         {ω | ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y}) := by
      ext ω
      simp [G]
    rw [heq]
    refine MeasurableSet.biInter P.countable_toSet fun x _ ↦
      MeasurableSet.biInter P.countable_toSet fun y _ ↦ ?_
    exact (measurableSet_le measurable_const (measurable_norm_sq_rffMap_sub m x y)).inter
      (measurableSet_le (measurable_norm_sq_rffMap_sub m x y) measurable_const)
  have hcompl : (rffMeasure D m σ).real Gᶜ ≤ δ := by
    have htail : (rffMeasure D m σ).real Gᶜ ≤
        (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) :=
      measureReal_not_rffMap_distortion_le hm hσ P hε0.le hε1.le
    by_cases hcard0 : P.card = 0
    · have hzero : (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) = 0 := by simp [hcard0]
      linarith
    · have hn_pos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
      have hn2_pos : 0 < (P.card : ℝ) ^ 2 := sq_pos_of_pos hn_pos
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
      have hceil : 1152 * Real.log ((P.card : ℝ) ^ 2 / δ) / ε ^ 2 ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_bound)
      have hlog_le : Real.log ((P.card : ℝ) ^ 2 / δ) ≤ (m : ℝ) * ε ^ 2 / 1152 := by
        have hmul := mul_le_mul_of_nonneg_right hceil hε2_pos.le
        have hcancel : 1152 * Real.log ((P.card : ℝ) ^ 2 / δ) / ε ^ 2 * ε ^ 2 =
            1152 * Real.log ((P.card : ℝ) ^ 2 / δ) := div_mul_cancel₀ _ hε2_pos.ne'
        rw [hcancel] at hmul
        linarith
      have hexp_le : Real.exp (-(m : ℝ) * ε ^ 2 / 1152) ≤ δ / (P.card : ℝ) ^ 2 := by
        have hneg : -(m : ℝ) * ε ^ 2 / 1152 ≤ -Real.log ((P.card : ℝ) ^ 2 / δ) := by linarith
        calc Real.exp (-(m : ℝ) * ε ^ 2 / 1152)
            ≤ Real.exp (-Real.log ((P.card : ℝ) ^ 2 / δ)) := Real.exp_le_exp.mpr hneg
          _ = (Real.exp (Real.log ((P.card : ℝ) ^ 2 / δ)))⁻¹ := Real.exp_neg _
          _ = ((P.card : ℝ) ^ 2 / δ)⁻¹ := by rw [Real.exp_log (div_pos hn2_pos hδ0)]
          _ = δ / (P.card : ℝ) ^ 2 := inv_div _ _
      have hbound : (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152) ≤ δ := by
        calc (P.card : ℝ) ^ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 1152)
            ≤ (P.card : ℝ) ^ 2 * (δ / (P.card : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hexp_le hn2_pos.le
          _ = δ := mul_div_cancel₀ _ hn2_pos.ne'
      exact htail.trans hbound
  have hsum := probReal_add_probReal_compl (μ := rffMeasure D m σ) hG_meas
  linarith

/-- **Theorem 9, Case (i) (metric-distance form)**: for `ε ∈ (0, 1)` and `δ > 0`, under the
dimension bound of `chenPhillips_dimred_finite`, `rffMap m ω` is a `(1 ± ε)`-distortion map for
the unsquared Gaussian kernel distance `gaussianKernelDist σ` on `P` with probability at least
`1 - δ`. -/
theorem chenPhillips_dimred_dist_finite {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hm_bound : ⌈1152 * Real.log ((P.card : ℝ) ^ 2 / δ) / ε ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | ∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDist σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ∧
        ‖rffMap m ω x - rffMap m ω y‖ ≤ (1 + ε) * gaussianKernelDist σ x y} := by
  have hsq := chenPhillips_dimred_finite hm hσ P hε0 hε1 hδ0 hm_bound
  refine hsq.trans (measureReal_mono ?_ (measure_ne_top _ _))
  exact fun _ hω x hx y hy ↦
    rffMap_dist_distortion_of_sq hε0.le hε1.le (hω x hx y hy).1 (hω x hx y hy).2

/-- **Deterministic existence of an `ε`-distortion RFF map for finite point sets**: under the
hypotheses of `chenPhillips_dimred_dist_finite`, there exists a frequency tuple
`ω : Fin m → EuclideanSpace ℝ (Fin D)` such that `rffMap m ω` satisfies both the squared and
metric `(1 ± ε)` distortion bounds across all `x, y ∈ P`. -/
theorem exists_rffMap_distortion_finite {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_bound : ⌈1152 * Real.log ((P.card : ℝ) ^ 2 / δ) / ε ^ 2⌉₊ ≤ m) :
    ∃ ω : Fin m → EuclideanSpace ℝ (Fin D),
      (∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y) ∧
      (∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDist σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ∧
        ‖rffMap m ω x - rffMap m ω y‖ ≤ (1 + ε) * gaussianKernelDist σ x y) := by
  let G : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ x ∈ P, ∀ y ∈ P,
      (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
      ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y}
  have hprob : 1 - δ ≤ (rffMeasure D m σ).real G :=
    chenPhillips_dimred_finite hm hσ P hε0 hε1 hδ0 hm_bound
  have hpos : 0 < (rffMeasure D m σ).real G := by linarith
  have hne : G.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω, hω⟩ := hne
  exact ⟨ω, hω, fun x hx y hy ↦
    rffMap_dist_distortion_of_sq hε0.le hε1.le (hω x hx y hy).1 (hω x hx y hy).2⟩

end FinitePointSetConcentration

end Papers.arxiv_2301_03321
