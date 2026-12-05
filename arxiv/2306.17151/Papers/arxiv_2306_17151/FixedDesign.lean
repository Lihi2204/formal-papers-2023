module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2306_17151.QAggregation

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fixed-Design Aggregation, Stein's Unbiased Risk Estimator, and Localized Risk Bounds

This module formalizes the fixed-design regression model, Stein's Unbiased Risk Estimator (SURE),
and the localized fixed-design risk bounds for exponential weights and $Q$-aggregation from
*"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) under standard Lean axioms,
without boundedness or prior-moment assumptions on the base dictionary $f$:

1. **Fixed-design model and risk**: `fixedDesignResponse`, `fixedDesignRisk`, expectation identities
   (`integral_empiricalRisk_fixedDesign_heteroscedastic`, `integral_empiricalRisk_fixedDesign_eq`),
   and shift invariance (`tilted_neg_mul_fixedDesignRisk_eq`,
   `localEntropicComplexity_fixedDesignRisk_eq`).
2. **Stein's Unbiased Risk Estimator**: `sure`, Gaussian unbiasedness (`sure_is_unbiased_pi`,
   `sure_is_unbiased`), exponential-weights partial derivatives
   (`hasDerivAt_expWeightsEstimator_coord`), and closed-form SURE (`sure_expWeightsEstimator`,
   `sure_expWeightsEstimator_le`).
3. **Localized exponential-weights risk bound under Gaussian noise**:
   `localized_expWeights_gaussian_oracle`, `localized_expWeights_gaussian_model`,
   `localized_expWeights_gaussian_model_normSq`, and
   `localized_expWeights_gaussian_model_localEntropicComplexity` at $\beta = n / (8 \sigma^2)$.
4. **Localized $Q$-aggregation tail bound under sub-Gaussian noise**:
   `exp_qAggEstimator_sub_le_integral_exp`, `localized_fixedDesign_qAggregation_oracle`,
   `localized_fixedDesign_qAggregation`, `localized_fixedDesign_qAggregation_fixedDesignRisk`, and
   `localized_fixedDesign_qAggregation_measureReal` at $\beta = n / (12 \sigma^2)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 2.1.
- Appendix A.3.
- Appendix A.4.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Fixed-Design Regression Model, Risk Expectation, and Tilt Invariance -/

section FixedDesignModel

variable {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- The **fixed-design response vector** $Y_i = f^\star(X_i) + z_i$. -/
noncomputable def fixedDesignResponse {n : ℕ} (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳)
    (z : Fin n → ℝ) (i : Fin n) : ℝ := fStar (X i) + z i

/-- Defining formula for `fixedDesignResponse`. -/
theorem fixedDesignResponse_def {n : ℕ} (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳) (z : Fin n → ℝ) :
    fixedDesignResponse fStar X z = fun i ↦ fStar (X i) + z i := by rfl

@[simp, grind =]
theorem fixedDesignResponse_apply {n : ℕ} (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳) (z : Fin n → ℝ)
    (i : Fin n) : fixedDesignResponse fStar X z i = fStar (X i) + z i := by rfl

/-- The homoscedastic **fixed-design population risk**
$R(g) = \lVert g - f^\star \rVert_n^2 + \sigma^2$. -/
noncomputable def fixedDesignRisk {n : ℕ} (fStar : 𝒳 → ℝ) (σ : ℝ) (X : Fin n → 𝒳) (g : 𝒳 → ℝ) :
    ℝ := empiricalNormSq X (fun x ↦ g x - fStar x) + σ ^ 2

/-- Defining formula for `fixedDesignRisk`. -/
theorem fixedDesignRisk_def {n : ℕ} (fStar : 𝒳 → ℝ) (σ : ℝ) (X : Fin n → 𝒳) (g : 𝒳 → ℝ) :
    fixedDesignRisk fStar σ X g = empiricalNormSq X (fun x ↦ g x - fStar x) + σ ^ 2 := by rfl

/-- Nonnegativity of `fixedDesignRisk`. -/
theorem fixedDesignRisk_nonneg {n : ℕ} (fStar : 𝒳 → ℝ) (σ : ℝ) (X : Fin n → 𝒳) (g : 𝒳 → ℝ) :
    0 ≤ fixedDesignRisk fStar σ X g := add_nonneg (empiricalNormSq_nonneg X _) (sq_nonneg σ)

/-- Measurability of $\theta \mapsto R(f_\theta)$ from coordinatewise measurability. -/
theorem measurable_fixedDesignRisk {n : ℕ} {X : Fin n → 𝒳} {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) (fStar : 𝒳 → ℝ) (σ : ℝ) :
    Measurable (fun θ ↦ fixedDesignRisk fStar σ X (f θ)) := by
  simp_rw [fixedDesignRisk_def]
  exact (measurable_empiricalNormSq_sub hf fStar).add measurable_const

/-- Heteroscedastic fixed-design expectation identity for centered $L^2(\mu)$ noise variables. -/
theorem integral_empiricalRisk_fixedDesign_heteroscedastic {n : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳) {Z : Fin n → Ω → ℝ}
    (hZ_mem : ∀ i, MemLp (Z i) 2 μ) (hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0) (g : 𝒳 → ℝ) :
    ∫ ω, empiricalRisk X (fun i ↦ fStar (X i) + Z i ω) g ∂μ =
      empiricalNormSq X (fun x ↦ g x - fStar x) + (∑ i : Fin n, variance (Z i) μ) / (n : ℝ) := by
  have h_coord (i : Fin n) :
      Integrable (fun ω ↦ (g (X i) - (fStar (X i) + Z i ω)) ^ 2) μ ∧
        ∫ ω, (g (X i) - (fStar (X i) + Z i ω)) ^ 2 ∂μ =
          (g (X i) - fStar (X i)) ^ 2 + variance (Z i) μ := by
    set d := g (X i) - fStar (X i)
    have hZ1 : Integrable (Z i) μ := (hZ_mem i).integrable one_le_two
    have hZ2 : Integrable (fun ω ↦ (Z i ω) ^ 2) μ := (hZ_mem i).integrable_sq
    have h_pt (ω : Ω) : (g (X i) - (fStar (X i) + Z i ω)) ^ 2 =
        (d ^ 2 - 2 * d * Z i ω) + (Z i ω) ^ 2 := by dsimp [d]; ring
    have h_lin : Integrable (fun ω ↦ d ^ 2 - 2 * d * Z i ω) μ :=
      (integrable_const (d ^ 2)).sub (hZ1.const_mul (2 * d))
    refine ⟨by simp_rw [h_pt]; exact h_lin.add hZ2, ?_⟩
    simp_rw [h_pt]
    rw [integral_add h_lin hZ2, integral_sub (integrable_const _) (hZ1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hZ_mean i, mul_zero, sub_zero]
    have hvar := variance_eq_sub (hZ_mem i)
    simp only [Pi.pow_apply, hZ_mean i, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hvar
    rw [hvar]
  simp_rw [empiricalRisk_def, empiricalNormSq_def, integral_div]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (h_coord i).1, ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ ↦ (h_coord i).2)

/-- Homoscedastic fixed-design expectation identity: for $n \ge 1$ and centered $L^2(\mu)$ noise
with second moment $\sigma^2$, $\mathbb{E}[R_n(X, f^\star(X) + Z, g)] = R(g)$. -/
theorem integral_empiricalRisk_fixedDesign_eq {n : ℕ} (hn : 0 < n) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (fStar : 𝒳 → ℝ) (σ : ℝ) (X : Fin n → 𝒳) {Z : Fin n → Ω → ℝ}
    (hZ_mem : ∀ i, MemLp (Z i) 2 μ) (hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hZ_sq : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = σ ^ 2) (g : 𝒳 → ℝ) :
    ∫ ω, empiricalRisk X (fun i ↦ fStar (X i) + Z i ω) g ∂μ = fixedDesignRisk fStar σ X g := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [integral_empiricalRisk_fixedDesign_heteroscedastic fStar X hZ_mem hZ_mean g,
    fixedDesignRisk_def]
  congr 1
  have hvar (i : Fin n) : variance (Z i) μ = σ ^ 2 := by
    rw [variance_eq_sub (hZ_mem i)]; simp [Pi.pow_apply, hZ_mean i, hZ_sq i]
  simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn_ne]

private lemma tilted_add_const (π : Measure Θ) (h : Θ → ℝ) (c : ℝ) :
    π.tilted (fun θ ↦ h θ + c) = π.tilted h := by
  simp_rw [tilted_eq_withDensity_nnreal, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_ne_zero c)]

/-- Exponentially tilting $\pi$ by $-c \cdot R(f_\theta)$ coincides with tilting by
$-c \cdot \lVert f_\theta - f^\star \rVert_n^2$. -/
theorem tilted_neg_mul_fixedDesignRisk_eq {n : ℕ} (c : ℝ) (π : Measure Θ) (fStar : 𝒳 → ℝ)
    (σ : ℝ) (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) :
    π.tilted (fun θ ↦ -c * fixedDesignRisk fStar σ X (f θ)) =
      π.tilted (fun θ ↦ -c * empiricalNormSq X (fun x ↦ f θ x - fStar x)) := by
  have h_eq : (fun θ ↦ -c * fixedDesignRisk fStar σ X (f θ)) =
      fun θ ↦ -c * empiricalNormSq X (fun x ↦ f θ x - fStar x) + (-c * σ ^ 2) := by
    ext θ; rw [fixedDesignRisk_def]; ring
  rw [h_eq, tilted_add_const]

/-- `tiltedPrior` form of `tilted_neg_mul_fixedDesignRisk_eq`. -/
theorem tiltedPrior_neg_mul_fixedDesignRisk_eq {n : ℕ} (c : ℝ) (π : Measure Θ) (fStar : 𝒳 → ℝ)
    (σ : ℝ) (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) :
    tiltedPrior π (fun θ ↦ -c * fixedDesignRisk fStar σ X (f θ)) =
      tiltedPrior π (fun θ ↦ -c * empiricalNormSq X (fun x ↦ f θ x - fStar x)) := by
  rw [tiltedPrior_def, tiltedPrior_def, tilted_neg_mul_fixedDesignRisk_eq]

private lemma tilted_normSq_props {n : ℕ} {c : ℝ} (hc : 0 < c) (π : Measure Θ)
    [IsProbabilityMeasure π] (fStar : 𝒳 → ℝ) {X : Fin n → 𝒳} {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    IsProbabilityMeasure (π.tilted (fun θ ↦ -c * empiricalNormSq X (fun x ↦ f θ x - fStar x))) ∧
      Integrable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x))
        (π.tilted (fun θ ↦ -c * empiricalNormSq X (fun x ↦ f θ x - fStar x))) ∧
      klDiv (π.tilted (fun θ ↦ -c * empiricalNormSq X (fun x ↦ f θ x - fStar x))) π ≠ ⊤ := by
  let L : Θ → ℝ := fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)
  have hL_meas : AEMeasurable L π := (measurable_empiricalNormSq_sub hf fStar).aemeasurable
  have hL_nn : ∀ θ, 0 ≤ L θ := fun _ ↦ empiricalNormSq_nonneg X _
  have hZ := integrable_exp_neg_mul_of_nonneg hc.le hL_meas hL_nn
  have hZ' : Integrable (fun θ ↦ Real.exp (-(c * L θ))) π := by simpa [neg_mul] using hZ
  have hL_int := integrable_tilted_neg_mul_of_nonneg hc hL_meas hL_nn
  refine ⟨isProbabilityMeasure_tilted hZ, hL_int, ?_⟩
  rw [tilted_neg_mul_eq_gibbsMeasure]
  exact MeasureTheory.klDiv_gibbsMeasure_self_ne_top hZ' (by rwa [← tilted_neg_mul_eq_gibbsMeasure])

/-- Additive shift identity $L_c(\pi, R) = L_c(\pi, \lVert f - f^\star \rVert_n^2) + \sigma^2$. -/
theorem localEntropicComplexity_fixedDesignRisk_eq {n : ℕ} {c : ℝ} (hc : 0 < c)
    (π : Measure Θ) [IsProbabilityMeasure π] (fStar : 𝒳 → ℝ) (σ : ℝ) (X : Fin n → 𝒳)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    localEntropicComplexity c π (fun θ ↦ fixedDesignRisk fStar σ X (f θ)) =
      localEntropicComplexity c π
        (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)) + σ ^ 2 := by
  obtain ⟨_, hL_int, _⟩ := tilted_normSq_props hc π fStar hf
  rw [localEntropicComplexity_def, tilted_neg_mul_fixedDesignRisk_eq, localEntropicComplexity_def]
  simp_rw [fixedDesignRisk_def]
  rw [integral_add hL_int (integrable_const (σ ^ 2)), integral_const, probReal_univ, one_smul]

end FixedDesignModel

/-! ### 2. Stein's Unbiased Risk Estimator (SURE) and Exponential-Weights Derivatives -/

section SURE

variable {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- **Stein's Unbiased Risk Estimator (SURE)** on $\mathbb{R}^n$. -/
noncomputable def sure {n : ℕ} (σ : ℝ) (fHat : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (fHat y i - y i) ^ 2) +
    2 * σ ^ 2 * (∑ i : Fin n, deriv (fun t ↦ fHat (Function.update y i t) i) (y i)) -
    (n : ℝ) * σ ^ 2

/-- Defining formula for `sure`. -/
theorem sure_def {n : ℕ} (σ : ℝ) (fHat : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ) :
    sure σ fHat y = (∑ i : Fin n, (fHat y i - y i) ^ 2) +
      2 * σ ^ 2 * (∑ i : Fin n, deriv (fun t ↦ fHat (Function.update y i t) i) (y i)) -
      (n : ℝ) * σ ^ 2 := by rfl

private lemma measurable_deriv_update {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (i : Fin n) (hg_diff : ∀ y, Differentiable ℝ (fun t ↦ g (Function.update y i t))) :
    Measurable (fun y : Fin n → ℝ ↦ deriv (fun t ↦ g (Function.update y i t)) (y i)) := by
  let D : ℕ → (Fin n → ℝ) → ℝ := fun k y ↦
    ((k : ℝ) + 1) * (g (Function.update y i (y i + 1 / ((k : ℝ) + 1))) - g y)
  have hD_meas : ∀ k : ℕ, Measurable (D k) := fun k ↦ by
    have h_upd : Measurable (fun y : Fin n → ℝ ↦
        Function.update y i (y i + 1 / ((k : ℝ) + 1))) := by
      rw [measurable_pi_iff]; intro j
      by_cases hji : j = i
      · subst hji; simp_rw [Function.update_self]
        exact (measurable_pi_apply j).add measurable_const
      · simp_rw [Function.update_of_ne hji]; exact measurable_pi_apply j
    exact measurable_const.mul ((hg.comp h_upd).sub hg)
  refine measurable_of_tendsto_metrizable hD_meas (tendsto_pi_nhds.mpr fun y ↦ ?_)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hg_diff y (y i)).hasDerivAt
  have hu : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun k ↦ Set.mem_compl_singleton_iff.mpr (by positivity)⟩
  refine (hslope.comp hu).congr fun k ↦ ?_
  dsimp only [Function.comp_apply, D]; rw [Function.update_eq_self, smul_eq_mul, one_div, inv_inv]

/-- **Unbiasedness of SURE on the product Gaussian measure**
$\bigotimes_{i=1}^n \mathcal{N}(m_i, \sigma^2)$. -/
theorem sure_is_unbiased_pi {n : ℕ} (m : Fin n → ℝ) (σ : ℝ) (fHat : (Fin n → ℝ) → (Fin n → ℝ))
    (hf_lp : ∀ i, MemLp (fun y ↦ fHat y i) 2
      (Measure.pi fun j ↦ gaussianReal (m j) ⟨σ ^ 2, sq_nonneg σ⟩))
    (hf_diff : ∀ i y, Differentiable ℝ (fun t ↦ fHat (Function.update y i t) i))
    (hdf_int : ∀ i, Integrable (fun y ↦ deriv (fun t ↦ fHat (Function.update y i t) i) (y i))
      (Measure.pi fun j ↦ gaussianReal (m j) ⟨σ ^ 2, sq_nonneg σ⟩)) :
    (∫ y, (∑ i : Fin n, (fHat y i - m i) ^ 2)
        ∂(Measure.pi fun j ↦ gaussianReal (m j) ⟨σ ^ 2, sq_nonneg σ⟩)) =
      ∫ y, sure σ fHat y ∂(Measure.pi fun j ↦ gaussianReal (m j) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μc : Fin n → Measure ℝ := fun j ↦ gaussianReal (m j) v
  have hμc_prob : ∀ j, IsProbabilityMeasure (μc j) :=
    fun j ↦ instIsProbabilityMeasureGaussianReal (m j) v
  let ν : Measure (Fin n → ℝ) := Measure.pi μc
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hy_lp (i : Fin n) : MemLp (fun y : Fin n → ℝ ↦ y i) 2 ν :=
    (memLp_id_gaussianReal' (μ := m i) (v := v) 2 ENNReal.ofNat_ne_top).comp_measurePreserving
      (measurePreserving_eval μc i)
  have h_const_lp (i : Fin n) : MemLp (fun _ : Fin n → ℝ ↦ m i) 2 ν := memLp_const (m i)
  have h_sub_m_int (i : Fin n) : Integrable (fun y ↦ (fHat y i - m i) ^ 2) ν :=
    ((hf_lp i).sub (h_const_lp i)).integrable_sq
  have h_sub_y_int (i : Fin n) : Integrable (fun y ↦ (fHat y i - y i) ^ 2) ν :=
    ((hf_lp i).sub (hy_lp i)).integrable_sq
  have h_noise_int (i : Fin n) : Integrable (fun y ↦ (y i - m i) ^ 2) ν :=
    ((hy_lp i).sub (h_const_lp i)).integrable_sq
  have h_cross_int (i : Fin n) : Integrable (fun y ↦ (y i - m i) * (fHat y i - m i)) ν :=
    ((hy_lp i).sub (h_const_lp i)).integrable_mul ((hf_lp i).sub (h_const_lp i))
  have h_ibp_coord (i : Fin n) : ∫ y, (y i - m i) * (fHat y i - m i) ∂ν =
      σ ^ 2 * ∫ y, deriv (fun t ↦ fHat (Function.update y i t) i) (y i) ∂ν := by
    let h₁ : (Fin n → ℝ) → ℝ := fun z ↦ (z i - m i) * (fHat z i - m i)
    let h₂ : (Fin n → ℝ) → ℝ := fun z ↦ deriv (fun t ↦ fHat (Function.update z i t) i) (z i)
    have hmp := TauCeti.measurePreserving_update_prod_pi μc i
    have hint₁ := hmp.integrable_comp_of_integrable (h_cross_int i)
    have hint₂ := hmp.integrable_comp_of_integrable (hdf_int i)
    have h_ae : ∀ᵐ y ∂ν, ∫ t, h₁ (Function.update y i t) ∂(μc i) =
        σ ^ 2 * ∫ t, h₂ (Function.update y i t) ∂(μc i) := by
      filter_upwards [hint₁.prod_right_ae, hint₂.prod_right_ae] with y hy₁ hy₂
      have hy₁' : Integrable (fun t : ℝ ↦ (t - m i) * (fHat (Function.update y i t) i - m i))
          (gaussianReal (m i) v) := hy₁.congr (.of_forall fun t ↦ by
            dsimp; rw [Function.update_self])
      have hy₂' : Integrable (deriv (fun t : ℝ ↦ fHat (Function.update y i t) i - m i))
          (gaussianReal (m i) v) := hy₂.congr (.of_forall fun t ↦ by
            dsimp; simp_rw [Function.update_self, Function.update_idem, deriv_sub_const])
      have hdiff_y : Differentiable ℝ (fun t : ℝ ↦ fHat (Function.update y i t) i - m i) :=
        fun t ↦ (hf_diff i y t).sub (differentiableAt_const (m i))
      have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
        (m i) v (fun t ↦ fHat (Function.update y i t) i - m i) hdiff_y hy₁' hy₂'
      have h_lhs : ∫ t, h₁ (Function.update y i t) ∂(μc i) =
          ∫ t, (t - m i) * (fHat (Function.update y i t) i - m i) ∂(gaussianReal (m i) v) :=
        integral_congr_ae (.of_forall fun t ↦ by dsimp only [h₁]; rw [Function.update_self])
      have h_rhs : ∫ t, h₂ (Function.update y i t) ∂(μc i) =
          ∫ t, deriv (fun s ↦ fHat (Function.update y i s) i - m i) t ∂(gaussianReal (m i) v) :=
        integral_congr_ae (.of_forall fun t ↦ by
          dsimp only [h₂]; simp_rw [Function.update_self, Function.update_idem, deriv_sub_const])
      rw [h_lhs, h_rhs, hibp]; rfl
    calc ∫ y, h₁ y ∂ν = ∫ y, ∫ t, h₁ (Function.update y i t) ∂(μc i) ∂ν :=
            (TauCeti.integral_integral_update_pi μc i (h_cross_int i)).symm
      _ = ∫ y, σ ^ 2 * ∫ t, h₂ (Function.update y i t) ∂(μc i) ∂ν := integral_congr_ae h_ae
      _ = σ ^ 2 * ∫ y, ∫ t, h₂ (Function.update y i t) ∂(μc i) ∂ν := integral_const_mul _ _
      _ = σ ^ 2 * ∫ y, h₂ y ∂ν := by rw [TauCeti.integral_integral_update_pi μc i (hdf_int i)]
  have h_var_coord (i : Fin n) : ∫ y, (y i - m i) ^ 2 ∂ν = σ ^ 2 := by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ (x - m i) ^ 2) (μc i) :=
      ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
    dsimp only [ν]; rw [integral_comp_eval (μ := μc) (i := i) hm]
    exact (TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (m i) v 1).trans
      (by simp [Nat.doubleFactorial]; rfl)
  have h_sum_res : Integrable (fun y ↦ ∑ i : Fin n, (fHat y i - y i) ^ 2) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦ h_sub_y_int i
  have h_sum_der : Integrable (fun y ↦
      ∑ i : Fin n, deriv (fun t ↦ fHat (Function.update y i t) i) (y i)) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦ hdf_int i
  have h_sum_both : Integrable (fun y ↦ (∑ i : Fin n, (fHat y i - y i) ^ 2) +
      2 * σ ^ 2 * (∑ i : Fin n, deriv (fun t ↦ fHat (Function.update y i t) i) (y i))) ν :=
    h_sum_res.add (h_sum_der.const_mul (2 * σ ^ 2))
  simp_rw [sure_def]
  change (∫ y, (∑ i : Fin n, (fHat y i - m i) ^ 2) ∂ν) = ∫ y, ((∑ i : Fin n, (fHat y i - y i) ^ 2) +
    2 * σ ^ 2 * (∑ i : Fin n, deriv (fun t ↦ fHat (Function.update y i t) i) (y i)) -
    (n : ℝ) * σ ^ 2) ∂ν
  rw [integral_finsetSum Finset.univ fun i _ ↦ h_sub_m_int i,
    integral_sub h_sum_both (integrable_const ((n : ℝ) * σ ^ 2)),
    integral_add h_sum_res (h_sum_der.const_mul (2 * σ ^ 2)),
    integral_finsetSum Finset.univ fun i _ ↦ h_sub_y_int i, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hdf_int i, integral_const, probReal_univ, one_smul]
  have h_coord_eq (i : Fin n) : ∫ y, (fHat y i - m i) ^ 2 ∂ν = (∫ y, (fHat y i - y i) ^ 2 ∂ν) +
      2 * σ ^ 2 * (∫ y, deriv (fun t ↦ fHat (Function.update y i t) i) (y i) ∂ν) - σ ^ 2 := by
    have h_pt (y : Fin n → ℝ) : (fHat y i - m i) ^ 2 =
        ((fHat y i - y i) ^ 2 + 2 * ((y i - m i) * (fHat y i - m i))) - (y i - m i) ^ 2 := by ring
    have h12 : Integrable (fun y ↦
        (fHat y i - y i) ^ 2 + 2 * ((y i - m i) * (fHat y i - m i))) ν :=
      (h_sub_y_int i).add ((h_cross_int i).const_mul 2)
    simp_rw [h_pt]
    rw [integral_sub h12 (h_noise_int i), integral_add (h_sub_y_int i)
      ((h_cross_int i).const_mul 2), integral_const_mul, h_ibp_coord i, h_var_coord i]
    ring
  simp_rw [h_coord_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Unbiasedness of SURE** for independent Gaussian observations
$Y_i \sim \mathcal{N}(m_i, \sigma^2)$ on $(\Omega, \mu)$. -/
theorem sure_is_unbiased {n : ℕ} {μ : Measure Ω}
    (m : Fin n → ℝ) (σ : ℝ) {Y : Fin n → Ω → ℝ} (hY_indep : iIndepFun Y μ)
    (hY_law : ∀ i, HasLaw (Y i) (gaussianReal (m i) ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    (fHat : (Fin n → ℝ) → (Fin n → ℝ)) (hf_meas : ∀ i, Measurable (fun y ↦ fHat y i))
    (hf_lp : ∀ i, MemLp (fun ω ↦ fHat (fun j ↦ Y j ω) i) 2 μ)
    (hf_diff : ∀ i y, Differentiable ℝ (fun t ↦ fHat (Function.update y i t) i))
    (hdf_int : ∀ i, Integrable (fun ω ↦
      deriv (fun t ↦ fHat (Function.update (fun j ↦ Y j ω) i t) i) (Y i ω)) μ) :
    (∫ ω, (∑ i : Fin n, (fHat (fun j ↦ Y j ω) i - m i) ^ 2) ∂μ) =
      ∫ ω, sure σ fHat (fun j ↦ Y j ω) ∂μ := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun j ↦ gaussianReal (m j) ⟨σ ^ 2, sq_nonneg σ⟩
  let Yvec : Ω → Fin n → ℝ := fun ω j ↦ Y j ω
  have hYvec_ae : AEMeasurable Yvec μ := aemeasurable_pi_iff.mpr fun i ↦ (hY_law i).aemeasurable
  have hYvec_map : μ.map Yvec = ν := by
    rw [hY_indep.map_fun_eq_pi_map fun i ↦ (hY_law i).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (hY_law i).map_eq)
  have hYvec_law : HasLaw Yvec ν μ := ⟨hYvec_ae, hYvec_map⟩
  have hf_lp_ν (i : Fin n) : MemLp (fun y ↦ fHat y i) 2 ν := by
    rw [← hYvec_map, memLp_map_measure_iff (hf_meas i).aestronglyMeasurable hYvec_ae]; exact hf_lp i
  have hdf_meas (i : Fin n) := measurable_deriv_update (hf_meas i) i (hf_diff i)
  have hdf_int_ν (i : Fin n) :
      Integrable (fun y ↦ deriv (fun t ↦ fHat (Function.update y i t) i) (y i)) ν := by
    rw [← hYvec_map, integrable_map_measure (hdf_meas i).aestronglyMeasurable hYvec_ae]
    exact hdf_int i
  have h_lhs_meas : Measurable (fun y : Fin n → ℝ ↦ ∑ i : Fin n, (fHat y i - m i) ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ ((hf_meas i).sub measurable_const).pow_const 2
  have h_rhs_meas : Measurable (sure σ fHat) := by
    rw [show sure σ fHat = fun y ↦ (∑ i : Fin n, (fHat y i - y i) ^ 2) +
      2 * σ ^ 2 * (∑ i : Fin n, deriv (fun t ↦ fHat (Function.update y i t) i) (y i)) -
      (n : ℝ) * σ ^ 2 from funext (sure_def σ fHat)]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦
      ((hf_meas i).sub (measurable_pi_apply i)).pow_const 2).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hdf_meas i))).sub
      measurable_const
  rw [show (fun ω ↦ ∑ i : Fin n, (fHat (Yvec ω) i - m i) ^ 2) =
      (fun y : Fin n → ℝ ↦ ∑ i : Fin n, (fHat y i - m i) ^ 2) ∘ Yvec from rfl,
    hYvec_law.integral_comp h_lhs_meas.aestronglyMeasurable,
    show (fun ω ↦ sure σ fHat (Yvec ω)) = sure σ fHat ∘ Yvec from rfl,
    hYvec_law.integral_comp h_rhs_meas.aestronglyMeasurable]
  exact sure_is_unbiased_pi m σ fHat hf_lp_ν hf_diff hdf_int_ν

private lemma memLp_two_expWeightsPosterior {n : ℕ} {β : ℝ} (hβ : 0 < β) (π : Measure Θ)
    [IsProbabilityMeasure π] {X : Fin n → 𝒳} (y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) (i : Fin n) :
    MemLp (fun θ ↦ f θ (X i)) 2 (expWeightsPosterior β π X y f) := by
  simpa only [qAggPosteriorAlpha_one] using
    memLp_two_qAggPosteriorAlpha zero_lt_one le_rfl hβ π y hf i

private lemma integrable_sq_sub_expWeights {n : ℕ} {β : ℝ} (hβ : 0 < β) (π : Measure Θ)
    [IsProbabilityMeasure π] {X : Fin n → 𝒳} (y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) (c : ℝ) (i : Fin n) :
    Integrable (fun θ ↦ (f θ (X i) - c) ^ 2) (expWeightsPosterior β π X y f) := by
  have : IsProbabilityMeasure (expWeightsPosterior β π X y f) :=
    isProbabilityMeasure_expWeightsPosterior hβ.le y hf
  exact ((memLp_two_expWeightsPosterior hβ π y hf i).sub (memLp_const c)).integrable_sq

private lemma measurable_expWeightsEstimator_eval {n : ℕ} (β : ℝ) (π : Measure Θ)
    [IsProbabilityMeasure π] {X : Fin n → 𝒳} {f : Θ → 𝒳 → ℝ}
    (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) {x : 𝒳} (hfx : Measurable (fun θ ↦ f θ x)) :
    Measurable (fun y : Fin n → ℝ ↦ expWeightsEstimator β π X y f x) := by
  have h_w : Measurable (fun p : (Fin n → ℝ) × Θ ↦
      Real.exp (-β * empiricalRisk X p.1 (f p.2))) := by
    simp_rw [empiricalRisk_def]
    exact (((Finset.measurable_sum Finset.univ fun j _ ↦
      (((hf j).comp measurable_snd).sub
        ((measurable_pi_apply j).comp measurable_fst)).pow_const 2).div measurable_const).const_mul
      (-β)).exp
  have h_num : Measurable (fun y : Fin n → ℝ ↦
      ∫ θ, Real.exp (-β * empiricalRisk X y (f θ)) * f θ x ∂π) :=
    ((h_w.mul (hfx.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  have h_den : Measurable (fun y : Fin n → ℝ ↦ ∫ θ, Real.exp (-β * empiricalRisk X y (f θ)) ∂π) :=
    (h_w.stronglyMeasurable.integral_prod_right').measurable
  have h_eq : (fun y : Fin n → ℝ ↦ expWeightsEstimator β π X y f x) =
      fun y ↦ (∫ θ, Real.exp (-β * empiricalRisk X y (f θ)) * f θ x ∂π) /
        ∫ θ, Real.exp (-β * empiricalRisk X y (f θ)) ∂π := by
    ext y; rw [expWeightsEstimator_apply, expWeightsPosterior_def, integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  rw [h_eq]; exact h_num.div h_den

private lemma hasDerivAt_weighted_expWeights_integral {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) (i : Fin n)
    {g : Θ → ℝ} (hg_meas : Measurable g) {A B : ℝ} (hAB0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hg_le : ∀ θ, |g θ| ≤ A + B * |f θ (X i)|) :
    HasDerivAt
      (fun s ↦ ∫ θ, g θ * Real.exp (-β * empiricalRisk X (Function.update y i s) (f θ)) ∂π)
      ((2 * β / (n : ℝ)) * ∫ θ, g θ * (f θ (X i) - y i) *
        Real.exp (-β * empiricalRisk X y (f θ)) ∂π) (y i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  let W : ℝ → Θ → ℝ := fun s θ ↦ Real.exp (-β * empiricalRisk X (Function.update y i s) (f θ))
  let F : ℝ → Θ → ℝ := fun s θ ↦ g θ * W s θ
  let F' : ℝ → Θ → ℝ := fun s θ ↦ (2 * β / (n : ℝ)) * g θ * (f θ (X i) - s) * W s θ
  have hF_deriv : ∀ θ, ∀ s ∈ Metric.ball (y i) 1, HasDerivAt (fun t ↦ F t θ) (F' s θ) s := by
    intro θ s _
    have h_er_eq : (fun t ↦ empiricalRisk X (Function.update y i t) (f θ)) =
        fun t ↦ ((∑ j ∈ Finset.univ.erase i, (f θ (X j) - y j) ^ 2) +
          (f θ (X i) - t) ^ 2) / (n : ℝ) := by
      ext t; rw [empiricalRisk_def]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hlin : HasDerivAt (fun t ↦ f θ (X i) - t) (-1) s :=
      ((hasDerivAt_const s (f θ (X i))).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun t ↦ (f θ (X i) - t) ^ 2) (-2 * (f θ (X i) - s)) s :=
      ((hlin.mul hlin).congr_of_eventuallyEq (.of_forall fun t ↦ by dsimp; ring)).congr_deriv
        (by ring)
    have hd_er : HasDerivAt (fun t ↦ empiricalRisk X (Function.update y i t) (f θ))
        ((-2 * (f θ (X i) - s)) / (n : ℝ)) s := by
      rw [h_er_eq]
      exact (((hasDerivAt_const s _).add hd_sq).div_const (n : ℝ)).congr_deriv (by ring)
    exact ((hd_er.const_mul (-β)).exp.const_mul (g θ)).congr_deriv (by dsimp [F', W]; ring)
  let r : Θ → ℝ := fun θ ↦ empiricalRisk X y (f θ)
  have hr_meas : Measurable r := measurable_empiricalRisk y hf
  have hr_nn : ∀ θ, 0 ≤ r θ := fun _ ↦ empiricalRisk_nonneg X y _
  let C_exp : ℝ := (2 * β / (n : ℝ)) * Real.exp (β / (n : ℝ))
  let C₀ : ℝ := A + B * (|y i| + 1)
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let bound : Θ → ℝ := fun θ ↦ C_exp * ((2 * C₀ + ((2 * B + C₀) * (n : ℝ)) * r θ +
    (B * (n : ℝ) ^ 2) * (r θ) ^ 2) * Real.exp (-(β / 2) * r θ))
  have h_bound_int : Integrable bound π := by
    have hp (k : ℕ) := integrable_pow_mul_exp_neg_of_nonneg (π := π)
      (show 0 < β / 2 by positivity) hr_meas.aemeasurable hr_nn k
    refine ((((hp 0).const_mul (2 * C₀)).add
      ((hp 1).const_mul ((2 * B + C₀) * (n : ℝ)))).add
      ((hp 2).const_mul (B * (n : ℝ) ^ 2))).const_mul C_exp |>.congr (.of_forall fun θ ↦ ?_)
    dsimp only [bound, Pi.add_apply]; simp only [pow_zero, pow_one]; ring
  have h_fi_r : ∀ θ, |f θ (X i) - y i| ≤ 1 + (n : ℝ) * r θ ∧
      |g θ| ≤ C₀ + B * (n : ℝ) * r θ := fun θ ↦ by
    have hsq : (f θ (X i) - y i) ^ 2 ≤ (n : ℝ) * r θ := by
      dsimp only [r]; rw [empiricalRisk_def, mul_div_cancel₀ _ hn_pos.ne']
      exact Finset.single_le_sum (f := fun j ↦ (f θ (X j) - y j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hd : |f θ (X i) - y i| ≤ 1 + (n : ℝ) * r θ := by
      nlinarith [sq_nonneg (|f θ (X i) - y i| - 1), sq_abs (f θ (X i) - y i)]
    have hfi : |f θ (X i)| ≤ |y i| + 1 + (n : ℝ) * r θ := by
      have htri := abs_sub_le (f θ (X i)) (y i) 0; simp only [sub_zero] at htri; linarith
    exact ⟨hd, by dsimp [C₀]; nlinarith [hg_le θ, mul_le_mul_of_nonneg_left hfi hB0]⟩
  have h_W_le : ∀ θ, ∀ s ∈ Metric.ball (y i) 1,
      W s θ ≤ Real.exp (β / (n : ℝ)) * Real.exp (-(β / 2) * r θ) := by
    intro θ s hs
    have hs_lt : |s - y i| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
    have h_sum : (∑ j : Fin n, (f θ (X j) - y j) ^ 2) - 2 ≤
        2 * ∑ j : Fin n, (f θ (X j) - Function.update y i s j) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ (f θ (X j) - Function.update y i s j) ^ 2)
          (Finset.mem_univ i), Function.update_self]
      have h_rest : ∑ j ∈ Finset.univ.erase i, (f θ (X j) - y j) ^ 2 ≤
          2 * ∑ j ∈ Finset.univ.erase i, (f θ (X j) - Function.update y i s j) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        nlinarith [sq_nonneg (f θ (X j) - y j)]
      have hsy : (s - y i) ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hs_lt.le 2
      nlinarith [sq_nonneg ((f θ (X i) - s) - (s - y i))]
    have h_er_ge : (1 / 2 : ℝ) * r θ - 1 / (n : ℝ) ≤
        empiricalRisk X (Function.update y i s) (f θ) := by
      dsimp only [r]; rw [empiricalRisk_def, empiricalRisk_def]
      have hdiv := div_le_div_of_nonneg_right h_sum hn_pos.le
      linarith [show ((∑ j : Fin n, (f θ (X j) - y j) ^ 2) - 2) / (n : ℝ) =
        (∑ j : Fin n, (f θ (X j) - y j) ^ 2) / (n : ℝ) - 2 * (1 / (n : ℝ)) by ring,
        show (2 * ∑ j : Fin n, (f θ (X j) - Function.update y i s j) ^ 2) / (n : ℝ) =
          2 * ((∑ j : Fin n, (f θ (X j) - Function.update y i s j) ^ 2) / (n : ℝ)) by ring]
    dsimp only [W]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left h_er_ge hβ.le,
        show β * ((1 / 2 : ℝ) * r θ - 1 / (n : ℝ)) = (β / 2) * r θ - β / (n : ℝ) by ring])
  have h_deriv_le : ∀ θ, ∀ s ∈ Metric.ball (y i) 1, ‖F' s θ‖ ≤ bound θ := by
    intro θ s hs
    have hs_lt : |s - y i| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
    obtain ⟨h_diff_le, h_g_le⟩ := h_fi_r θ
    have h_fs_le : |f θ (X i) - s| ≤ 2 + (n : ℝ) * r θ := by
      have htri := abs_sub_le (f θ (X i)) (y i) s; rw [abs_sub_comm (y i) s] at htri; linarith
    have h_prod_le : |g θ| * |f θ (X i) - s| ≤
        2 * C₀ + ((2 * B + C₀) * (n : ℝ)) * r θ + (B * (n : ℝ) ^ 2) * (r θ) ^ 2 := by
      have hm := mul_le_mul h_g_le h_fs_le (abs_nonneg _)
        (add_nonneg hC₀_nn (mul_nonneg (mul_nonneg hB0 hn_pos.le) (hr_nn θ)))
      linarith [show (C₀ + B * (n : ℝ) * r θ) * (2 + (n : ℝ) * r θ) =
        2 * C₀ + ((2 * B + C₀) * (n : ℝ)) * r θ + (B * (n : ℝ) ^ 2) * (r θ) ^ 2 by ring]
    dsimp only [F', bound, C_exp]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) hn_pos.le), abs_of_pos (Real.exp_pos _)]
    have h_poly_nn := le_trans (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h_prod_le
    have h1 := mul_le_mul_of_nonneg_left h_prod_le (show 0 ≤ 2 * β / (n : ℝ) by positivity)
    have h2 := mul_le_mul h1 (h_W_le θ s hs) (Real.exp_pos _).le
      (mul_nonneg (by positivity) h_poly_nn)
    linarith [show (2 * β / (n : ℝ)) * (2 * C₀ + ((2 * B + C₀) * (n : ℝ)) * r θ +
        (B * (n : ℝ) ^ 2) * (r θ) ^ 2) * (Real.exp (β / (n : ℝ)) * Real.exp (-(β / 2) * r θ)) =
      (2 * β / (n : ℝ)) * Real.exp (β / (n : ℝ)) *
        ((2 * C₀ + ((2 * B + C₀) * (n : ℝ)) * r θ + (B * (n : ℝ) ^ 2) * (r θ) ^ 2) *
          Real.exp (-(β / 2) * r θ)) by ring]
  have hF_meas : ∀ s, AEStronglyMeasurable (F s) π := fun s ↦
    (hg_meas.mul (((measurable_empiricalRisk (Function.update y i s) hf).const_mul
      (-β)).exp)).aestronglyMeasurable
  have hF_int_y : Integrable (F (y i)) π := by
    have h0 := integrable_pow_mul_exp_neg_of_nonneg (π := π) hβ hr_meas.aemeasurable hr_nn 0
    have h1 := integrable_pow_mul_exp_neg_of_nonneg (π := π) hβ hr_meas.aemeasurable hr_nn 1
    refine ((h0.const_mul C₀).add (h1.const_mul (B * (n : ℝ)))).mono' (hF_meas (y i))
      (.of_forall fun θ ↦ ?_)
    dsimp only [F, W, Pi.add_apply]
    rw [Function.update_eq_self, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp only [pow_zero, pow_one, one_mul]
    nlinarith [(h_fi_r θ).2, mul_le_mul_of_nonneg_right (h_fi_r θ).2 (Real.exp_pos (-β * r θ)).le]
  have hF'_meas : AEStronglyMeasurable (F' (y i)) π :=
    ((((hg_meas.const_mul (2 * β / (n : ℝ))).mul ((hf i).sub measurable_const)).mul
      (((measurable_empiricalRisk (Function.update y i (y i)) hf).const_mul
        (-β)).exp))).aestronglyMeasurable
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (y i) zero_lt_one) (.of_forall hF_meas) hF_int_y hF'_meas
    (.of_forall h_deriv_le) h_bound_int (.of_forall hF_deriv)
  exact hd.congr_deriv (by
    dsimp only [F', W]; simp_rw [Function.update_eq_self, mul_assoc, integral_const_mul])

/-- **Coordinate partial derivative of the exponential-weights estimator**. -/
theorem hasDerivAt_expWeightsEstimator_coord {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) (i : Fin n) :
    HasDerivAt (fun t ↦ expWeightsEstimator β π X (Function.update y i t) f (X i))
      ((2 * β / (n : ℝ)) * ∫ θ, (f θ (X i) - expWeightsEstimator β π X y f (X i)) ^ 2
        ∂(expWeightsPosterior β π X y f)) (y i) := by
  let Zf : ℝ → ℝ := fun t ↦
    ∫ θ, (1 : ℝ) * Real.exp (-β * empiricalRisk X (Function.update y i t) (f θ)) ∂π
  let Nf : ℝ → ℝ := fun t ↦
    ∫ θ, f θ (X i) * Real.exp (-β * empiricalRisk X (Function.update y i t) (f θ)) ∂π
  have hdZ : HasDerivAt Zf ((2 * β / (n : ℝ)) * ∫ θ, (1 : ℝ) * (f θ (X i) - y i) *
      Real.exp (-β * empiricalRisk X y (f θ)) ∂π) (y i) :=
    hasDerivAt_weighted_expWeights_integral hβ π y hf i measurable_const zero_le_one le_rfl
      fun _ ↦ by norm_num
  have hdN : HasDerivAt Nf ((2 * β / (n : ℝ)) * ∫ θ, f θ (X i) * (f θ (X i) - y i) *
      Real.exp (-β * empiricalRisk X y (f θ)) ∂π) (y i) :=
    hasDerivAt_weighted_expWeights_integral hβ π y hf i (hf i) le_rfl zero_le_one
      fun _ ↦ by norm_num
  have hZ_pos : 0 < Zf (y i) := by
    dsimp only [Zf]; simp_rw [one_mul, Function.update_eq_self]
    exact integral_exp_pos (integrable_exp_neg_mul_of_nonneg hβ.le
      (measurable_empiricalRisk y hf).aemeasurable fun _ ↦ empiricalRisk_nonneg X y _)
  refine ((hdN.div hdZ hZ_pos.ne').congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.div_apply, Nf, Zf]
    rw [expWeightsEstimator_apply, expWeightsPosterior_def, integral_tilted]
    simp_rw [one_mul, smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _) (f _ _), integral_div]
  · set ρ := expWeightsPosterior β π X y f
    have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_expWeightsPosterior hβ.le y hf
    have hf_lp : MemLp (fun θ ↦ f θ (X i)) 2 ρ := memLp_two_expWeightsPosterior hβ π y hf i
    have hf1 : Integrable (fun θ ↦ f θ (X i)) ρ := hf_lp.integrable one_le_two
    have hf2 : Integrable (fun θ ↦ (f θ (X i)) ^ 2) ρ := hf_lp.integrable_sq
    set Z := ∫ θ, Real.exp (-β * empiricalRisk X y (f θ)) ∂π
    have hZy : Zf (y i) = Z := by dsimp only [Zf, Z]; simp [Function.update_eq_self]
    have hZ_ne : Z ≠ 0 := hZy ▸ hZ_pos.ne'
    have h_tilt_eq (h : Θ → ℝ) :
        (∫ θ, h θ * Real.exp (-β * empiricalRisk X y (f θ)) ∂π) / Z = ∫ θ, h θ ∂ρ := by
      rw [show ρ = π.tilted (fun θ ↦ -β * empiricalRisk X y (f θ)) from
        expWeightsPosterior_def β π X y f, integral_tilted]
      simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _) (h _), integral_div, Z]
    have hNy : Nf (y i) / Z = ∫ θ, f θ (X i) ∂ρ := by
      rw [← h_tilt_eq]; dsimp only [Nf]; simp [Function.update_eq_self]
    set m := expWeightsEstimator β π X y f (X i)
    have hm_eq : ∫ θ, f θ (X i) ∂ρ = m := (expWeightsEstimator_apply β π X y f (X i)).symm
    have h_n' : (∫ θ, f θ (X i) * (f θ (X i) - y i) *
        Real.exp (-β * empiricalRisk X y (f θ)) ∂π) / Z =
        (∫ θ, (f θ (X i)) ^ 2 ∂ρ) - y i * m := by
      rw [h_tilt_eq]
      simp_rw [show ∀ θ, f θ (X i) * (f θ (X i) - y i) = (f θ (X i)) ^ 2 - y i * f θ (X i)
        from fun _ ↦ by ring]
      rw [integral_sub hf2 (hf1.const_mul (y i)), integral_const_mul, hm_eq]
    have h_z' : (∫ θ, (1 : ℝ) * (f θ (X i) - y i) *
        Real.exp (-β * empiricalRisk X y (f θ)) ∂π) / Z = m - y i := by
      rw [h_tilt_eq]; simp_rw [one_mul]
      rw [integral_sub hf1 (integrable_const (y i)), hm_eq, integral_const, probReal_univ, one_smul]
    have h_var : ∫ θ, (f θ (X i) - m) ^ 2 ∂ρ = (∫ θ, (f θ (X i)) ^ 2 ∂ρ) - m ^ 2 := by
      have h0 := integral_sub_sq_eq_add_sq hf_lp 0
      simp only [sub_zero, hm_eq] at h0; linarith
    rw [hZy]
    set I₁ := ∫ θ, f θ (X i) * (f θ (X i) - y i) * Real.exp (-β * empiricalRisk X y (f θ)) ∂π
    set I₂ := ∫ θ, (1 : ℝ) * (f θ (X i) - y i) * Real.exp (-β * empiricalRisk X y (f θ)) ∂π
    calc ((2 * β / (n : ℝ)) * I₁ * Z - Nf (y i) * ((2 * β / (n : ℝ)) * I₂)) / Z ^ 2
        = (2 * β / (n : ℝ)) * ((I₁ / Z) - (Nf (y i) / Z) * (I₂ / Z)) := by field_simp [hZ_ne]
      _ = (2 * β / (n : ℝ)) * (((∫ θ, (f θ (X i)) ^ 2 ∂ρ) - y i * m) - m * (m - y i)) := by
            rw [h_n', hNy, hm_eq, h_z']
      _ = (2 * β / (n : ℝ)) * ((∫ θ, (f θ (X i)) ^ 2 ∂ρ) - m ^ 2) := by ring
      _ = (2 * β / (n : ℝ)) * ∫ θ, (f θ (X i) - m) ^ 2 ∂ρ := by rw [h_var]

/-- Coordinatewise `deriv` formula for `expWeightsEstimator`. -/
theorem deriv_expWeightsEstimator_coord {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) (i : Fin n) :
    deriv (fun t ↦ expWeightsEstimator β π X (Function.update y i t) f (X i)) (y i) =
      (2 * β / (n : ℝ)) * ∫ θ, (f θ (X i) - expWeightsEstimator β π X y f (X i)) ^ 2
        ∂(expWeightsPosterior β π X y f) :=
  (hasDerivAt_expWeightsEstimator_coord hβ π y hf i).deriv

/-- **Closed-form SURE expression for the exponential-weights estimator**. -/
theorem sure_expWeightsEstimator {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (σ : ℝ)
    (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) :
    sure σ (fun z i ↦ expWeightsEstimator β π X z f (X i)) y / (n : ℝ) =
      (∫ θ, empiricalRisk X y (f θ) ∂(expWeightsPosterior β π X y f)) +
        (4 * β * σ ^ 2 / (n : ℝ) - 1) * empiricalVariance X f (expWeightsPosterior β π X y f) -
        σ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let ρ := expWeightsPosterior β π X y f
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_expWeightsPosterior hβ.le y hf
  have hf_lp : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 ρ := memLp_two_expWeightsPosterior hβ π y hf
  have h_sum_der : (∑ i : Fin n,
      deriv (fun t ↦ expWeightsEstimator β π X (Function.update y i t) f (X i)) (y i)) =
      2 * β * empiricalVariance X f ρ := by
    simp_rw [deriv_expWeightsEstimator_coord hβ π y hf, ← Finset.mul_sum]
    dsimp only [ρ]
    rw [empiricalVariance_def]
    simp_rw [empiricalNormSq_def, ← expWeightsEstimator_def]
    rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦
      integrable_sq_sub_expWeights hβ π y hf (expWeightsEstimator β π X y f (X i)) i]
    ring
  have h_decomp := empiricalVariance_eq_sub X y f ρ hf_lp
  rw [← expWeightsEstimator_def] at h_decomp
  have h_res : (∑ i : Fin n, (expWeightsEstimator β π X y f (X i) - y i) ^ 2) / (n : ℝ) =
      empiricalRisk X y (expWeightsEstimator β π X y f) :=
    (empiricalRisk_def X y (expWeightsEstimator β π X y f)).symm
  rw [sure_def, h_sum_der]
  calc ((∑ i : Fin n, (expWeightsEstimator β π X y f (X i) - y i) ^ 2) +
        2 * σ ^ 2 * (2 * β * empiricalVariance X f ρ) - (n : ℝ) * σ ^ 2) / (n : ℝ)
      = empiricalRisk X y (expWeightsEstimator β π X y f) +
          (4 * β * σ ^ 2 / (n : ℝ)) * empiricalVariance X f ρ - σ ^ 2 := by
            rw [← h_res]; field_simp [hn_ne]; ring
    _ = (∫ θ, empiricalRisk X y (f θ) ∂ρ) +
          (4 * β * σ ^ 2 / (n : ℝ) - 1) * empiricalVariance X f ρ - σ ^ 2 := by linarith

/-- **Negative-variance SURE upper bound** for $\beta \le n / (8 \sigma^2)$. -/
theorem sure_expWeightsEstimator_le {n : ℕ} (hn : 0 < n) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hβ_le : β ≤ (n : ℝ) / (8 * σ ^ 2)) (π : Measure Θ) [IsProbabilityMeasure π]
    {X : Fin n → 𝒳} (y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ} (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) :
    sure σ (fun z i ↦ expWeightsEstimator β π X z f (X i)) y / (n : ℝ) ≤
      (∫ θ, empiricalRisk X y (f θ) ∂(expWeightsPosterior β π X y f)) -
        (1 / 2) * empiricalVariance X f (expWeightsPosterior β π X y f) - σ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sure_expWeightsEstimator hn hβ σ π y hf]
  have hmul : 4 * β * σ ^ 2 ≤ (n : ℝ) / 2 := by
    linarith [mul_le_mul_of_nonneg_right hβ_le (show 0 ≤ 4 * σ ^ 2 by positivity),
      show ((n : ℝ) / (8 * σ ^ 2)) * (4 * σ ^ 2) = (n : ℝ) / 2 by field_simp [hσ.ne']; ring]
  have hcoef : 4 * β * σ ^ 2 / (n : ℝ) - 1 ≤ -(1 / 2 : ℝ) := by
    linarith [div_le_div_of_nonneg_right hmul hn_pos.le,
      show ((n : ℝ) / 2) / (n : ℝ) = (1 / 2 : ℝ) by field_simp [hn_pos.ne']]
  nlinarith [empiricalVariance_nonneg X f (expWeightsPosterior β π X y f)]

end SURE

/-! ### 3. Localized Fixed-Design Bound for Exponential Weights under Gaussian Noise -/

section ExpWeightsGaussian

variable {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

private lemma expWeights_posterior_risk_quadratic_bound {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (π : Measure Θ) [IsProbabilityMeasure π] (fStar : 𝒳 → ℝ) {X : Fin n → 𝒳}
    {f : Θ → 𝒳 → ℝ} (hf : ∀ j, Measurable (fun θ ↦ f θ (X j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin n → ℝ,
      empiricalRisk X y (expWeightsEstimator β π X y f) +
        empiricalVariance X f (expWeightsPosterior β π X y f) ≤
        C + (2 / (n : ℝ)) * ∑ j : Fin n, (y j - fStar (X j)) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, le_rfl, fun _ ↦ by
      simp [empiricalRisk_def, empiricalVariance_def, empiricalNormSq_def]⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let L : Θ → ℝ := fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)
  obtain ⟨hγ₀_prob, hL_γ₀, hkl_γ₀⟩ := tilted_normSq_props hβ π fStar hf
  set γ₀ := π.tilted (fun θ ↦ -β * L θ)
  have hf_γ₀ : ∀ j, MemLp (fun θ ↦ f θ (X j)) 2 γ₀ :=
    fun j ↦ memLp_two_of_integrable_empiricalRisk hL_γ₀ (fun k ↦ (hf k).aestronglyMeasurable) j
  let C : ℝ := 2 * (∫ θ, L θ ∂γ₀) + (1 / β) * (klDiv γ₀ π).toReal
  have hC_nn : 0 ≤ C :=
    add_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ empiricalNormSq_nonneg X _))
      (by positivity)
  refine ⟨C, hC_nn, fun y ↦ ?_⟩
  let ρ := expWeightsPosterior β π X y f
  have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_expWeightsPosterior hβ.le y hf
  have hf_ρ : ∀ j, MemLp (fun θ ↦ f θ (X j)) 2 ρ := memLp_two_expWeightsPosterior hβ π y hf
  have h_decomp := empiricalVariance_eq_sub X y f ρ hf_ρ
  rw [← expWeightsEstimator_def] at h_decomp
  have h1 := (qAggObjectiveAlpha_qAggPosteriorAlpha_le (α := 1) zero_lt_one le_rfl hβ
    (π := π) (γ := γ₀) y hf hf_γ₀ hkl_γ₀).1
  rw [qAggPosteriorAlpha_one] at h1
  simp only [qAggObjectiveAlpha_def, sub_self, zero_mul, zero_add, one_mul] at h1
  have h_le_γ₀ : ∫ θ, empiricalRisk X y (f θ) ∂ρ ≤
      (∫ θ, empiricalRisk X y (f θ) ∂γ₀) + (1 / β) * (klDiv γ₀ π).toReal := by
    linarith [show 0 ≤ (1 / β) * (klDiv ρ π).toReal by positivity]
  let c_y : ℝ := (2 / (n : ℝ)) * ∑ j : Fin n, (y j - fStar (X j)) ^ 2
  have h_er_le : ∀ θ, empiricalRisk X y (f θ) ≤ 2 * L θ + c_y := fun θ ↦ by
    dsimp only [L, c_y]; rw [empiricalRisk_def, empiricalNormSq_def]
    have hsum : ∑ j : Fin n, (f θ (X j) - y j) ^ 2 ≤
        ∑ j : Fin n, (2 * (f θ (X j) - fStar (X j)) ^ 2 + 2 * (y j - fStar (X j)) ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_nonneg ((f θ (X j) - fStar (X j)) + (y j - fStar (X j)))]
    refine (div_le_div_of_nonneg_right hsum hn_pos.le).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have h_mono : ∫ θ, empiricalRisk X y (f θ) ∂γ₀ ≤ ∫ θ, (2 * L θ + c_y) ∂γ₀ :=
    integral_mono (integrable_empiricalRisk_of_memLp_two y hf_γ₀)
      ((hL_γ₀.const_mul 2).add (integrable_const c_y)) h_er_le
  rw [integral_add (hL_γ₀.const_mul 2) (integrable_const c_y), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h_mono
  linarith

private lemma gaussian_noise_moments {n : ℕ} (hn : 0 < n) (σ : ℝ) {μ : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    IsProbabilityMeasure μ ∧ (∀ i, MemLp (Z i) 2 μ) ∧
      (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧ (∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hμ : IsProbabilityMeasure μ :=
    (hZ_law ⟨0, hn⟩).isProbabilityMeasure_iff.mpr (instIsProbabilityMeasureGaussianReal 0 v)
  have hZ_lp : ∀ i, MemLp (Z i) 2 μ := fun i ↦ by
    have hid : MemLp (id : ℝ → ℝ) 2 (μ.map (Z i)) := by
      rw [(hZ_law i).map_eq]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hZ_law i).aemeasurable).mp hid
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0 := fun i ↦
    ((hZ_law i).integral_comp (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable).trans
      (integral_id_gaussianReal (μ := 0) (v := v))
  have hZ_sq : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = σ ^ 2 := fun i ↦ by
    have h := ((hZ_law i).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable).trans
      (TauCeti.Probability.integral_sq_gaussianReal 0 v)
    exact h.trans (by change σ ^ 2 + 0 ^ 2 = σ ^ 2; ring)
  exact ⟨hμ, hZ_lp, hZ_mean, hZ_sq⟩

private lemma memLp_two_expWeights_gaussian {n : ℕ} (hn : 0 < n) {β σ : ℝ} (hβ : 0 < β)
    {μ : Measure Ω} (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳) {Z : Fin n → Ω → ℝ}
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    (π : Measure Θ) [IsProbabilityMeasure π] {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    (∀ i, MemLp (fun ω ↦
        expWeightsEstimator β π X (fun j ↦ fStar (X j) + Z j ω) f (X i)) 2 μ) ∧
      Integrable (fun ω ↦ empiricalNormSq X (fun x ↦
        expWeightsEstimator β π X (fun j ↦ fStar (X j) + Z j ω) f x - fStar x)) μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hμ, hZ_lp, _, _⟩ := gaussian_noise_moments hn σ hZ_law
  let Y : Fin n → Ω → ℝ := fun j ω ↦ fStar (X j) + Z j ω
  have hY_ae : AEMeasurable (fun ω j ↦ Y j ω) μ :=
    aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_const.add (hZ_law j).aemeasurable
  obtain ⟨C, _, hC_bound⟩ := expWeights_posterior_risk_quadratic_bound hβ π fStar hf
  have h_noise_sum_int : Integrable (fun ω ↦ ∑ j : Fin n, (Z j ω) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hZ_lp j).integrable_sq
  have hfHat_lp : ∀ i, MemLp (fun ω ↦ expWeightsEstimator β π X (fun j ↦ Y j ω) f (X i)) 2 μ :=
    fun i ↦ by
      have hm_i := ((measurable_expWeightsEstimator_eval β π hf (hf i)).comp_aemeasurable
        hY_ae).aestronglyMeasurable
      have hY_lp : MemLp (Y i) 2 μ := (memLp_const (fStar (X i))).add (hZ_lp i)
      refine (memLp_two_iff_integrable_sq hm_i).mpr ?_
      have h_dom : Integrable (fun ω ↦
          2 * ((n : ℝ) * C + 2 * ∑ j : Fin n, (Z j ω) ^ 2) + 2 * (Y i ω) ^ 2) μ :=
        (((integrable_const ((n : ℝ) * C)).add (h_noise_sum_int.const_mul 2)).const_mul 2).add
          (hY_lp.integrable_sq.const_mul 2)
      refine h_dom.mono' (hm_i.pow 2) (.of_forall fun ω ↦ ?_)
      set yω : Fin n → ℝ := fun j ↦ Y j ω
      have hb := hC_bound yω
      have hV_nn := empiricalVariance_nonneg X f (expWeightsPosterior β π X yω f)
      have h_ri : (expWeightsEstimator β π X yω f (X i) - yω i) ^ 2 ≤
          (n : ℝ) * empiricalRisk X yω (expWeightsEstimator β π X yω f) := by
        rw [empiricalRisk_def, mul_div_cancel₀ _ hn_pos.ne']
        exact Finset.single_le_sum
          (f := fun j ↦ (expWeightsEstimator β π X yω f (X j) - yω j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hy_diff : ∑ j : Fin n, (yω j - fStar (X j)) ^ 2 = ∑ j : Fin n, (Z j ω) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [yω, Y]; ring
      have h_mul_n : (n : ℝ) * empiricalRisk X yω (expWeightsEstimator β π X yω f) ≤
          (n : ℝ) * C + 2 * ∑ j : Fin n, (Z j ω) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (by linarith :
          empiricalRisk X yω (expWeightsEstimator β π X yω f) ≤
            C + (2 / (n : ℝ)) * ∑ j : Fin n, (yω j - fStar (X j)) ^ 2) hn_pos.le
        rw [hy_diff] at h1
        linarith [show (n : ℝ) * (C + (2 / (n : ℝ)) * ∑ j : Fin n, (Z j ω) ^ 2) =
          (n : ℝ) * C + 2 * ∑ j : Fin n, (Z j ω) ^ 2 by field_simp [hn_pos.ne']]
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Function.comp_apply]
      nlinarith [sq_nonneg ((expWeightsEstimator β π X yω f (X i) - yω i) - yω i),
        show yω i = Y i ω from rfl]
  refine ⟨hfHat_lp, ?_⟩
  simp_rw [empiricalNormSq_def]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    ((hfHat_lp i).sub (memLp_const (fStar (X i)))).integrable_sq).div_const (n : ℝ)

/-- **PAC-Bayesian localized oracle inequality for exponential weights under Gaussian noise** at
$\beta = n / (8\sigma^2)$. -/
theorem localized_expWeights_gaussian_oracle {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {μ : Measure Ω} (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳) {Z : Fin n → Ω → ℝ}
    (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hfγ : Integrable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)) γ)
    (hkl : klDiv γ π ≠ ⊤) :
    (∫ ω, empiricalNormSq X (fun x ↦
        expWeightsEstimator ((n : ℝ) / (8 * σ ^ 2)) π X (fun i ↦ fStar (X i) + Z i ω) f x -
          fStar x) ∂μ) ≤
      (∫ θ, empiricalNormSq X (fun x ↦ f θ x - fStar x) ∂γ) +
        (2 / ((n : ℝ) / (8 * σ ^ 2))) *
          (klDiv γ (π.tilted (fun θ ↦ -(((n : ℝ) / (8 * σ ^ 2)) / 2) *
            fixedDesignRisk fStar σ X (f θ)))).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hμ, hZ_lp, hZ_mean, hZ_sq⟩ := gaussian_noise_moments hn σ hZ_law
  set β : ℝ := (n : ℝ) / (8 * σ ^ 2)
  have hβ : 0 < β := by positivity
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let m : Fin n → ℝ := fun i ↦ fStar (X i)
  let Y : Fin n → Ω → ℝ := fun i ω ↦ fStar (X i) + Z i ω
  have hY_indep : iIndepFun Y μ :=
    hZ_indep.comp (fun i z ↦ fStar (X i) + z) fun _ ↦ measurable_const.add measurable_id
  have hY_law : ∀ i, HasLaw (Y i) (gaussianReal (m i) v) μ := fun i ↦ by
    simpa [Y, m, zero_add] using gaussianReal_const_add (hZ_law i) (fStar (X i))
  let fHatEW : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ expWeightsEstimator β π X y f (X i)
  have hfHat_meas : ∀ i, Measurable (fun y ↦ fHatEW y i) :=
    fun i ↦ measurable_expWeightsEstimator_eval β π hf (hf i)
  have hfHat_diff : ∀ i y, Differentiable ℝ (fun t ↦ fHatEW (Function.update y i t) i) := by
    intro i y t
    have hd := hasDerivAt_expWeightsEstimator_coord hβ π (Function.update y i t) hf i
    simp only [Function.update_self, Function.update_idem] at hd
    exact hd.differentiableAt
  obtain ⟨hfHat_lp, h_err_int⟩ := memLp_two_expWeights_gaussian hn hβ fStar X hZ_law π hf
  obtain ⟨C, _, hC_bound⟩ := expWeights_posterior_risk_quadratic_bound hβ π fStar hf
  have h_noise_sum_int : Integrable (fun ω ↦ ∑ j : Fin n, (Z j ω) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hZ_lp j).integrable_sq
  have hdfHat_int : ∀ i, Integrable (fun ω ↦
      deriv (fun t ↦ fHatEW (Function.update (fun j ↦ Y j ω) i t) i) (Y i ω)) μ := fun i ↦ by
    have hm_d := ((measurable_deriv_update (hfHat_meas i) i (hfHat_diff i)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hY_law j).aemeasurable)).aestronglyMeasurable
    have h_dom : Integrable (fun ω ↦
        2 * β * (C + (2 / (n : ℝ)) * ∑ j : Fin n, (Z j ω) ^ 2)) μ :=
      ((integrable_const C).add (h_noise_sum_int.const_mul (2 / (n : ℝ)))).const_mul (2 * β)
    refine h_dom.mono' hm_d (.of_forall fun ω ↦ ?_)
    set yω : Fin n → ℝ := fun j ↦ Y j ω
    change ‖deriv (fun t ↦ expWeightsEstimator β π X (Function.update yω i t) f (X i)) (yω i)‖ ≤ _
    rw [deriv_expWeightsEstimator_coord hβ π yω hf i]
    let ρ := expWeightsPosterior β π X yω f
    have : IsProbabilityMeasure ρ := isProbabilityMeasure_expWeightsPosterior hβ.le yω hf
    have h_coord_le_V : (2 * β / (n : ℝ)) *
        (∫ θ, (f θ (X i) - expWeightsEstimator β π X yω f (X i)) ^ 2 ∂ρ) ≤
        2 * β * empiricalVariance X f ρ := by
      dsimp only [ρ]; rw [empiricalVariance_def]
      simp_rw [empiricalNormSq_def, ← expWeightsEstimator_def]
      rw [integral_div, integral_finsetSum Finset.univ fun j _ ↦
        integrable_sq_sub_expWeights hβ π yω hf (expWeightsEstimator β π X yω f (X j)) j]
      have h_le_sum : ∫ θ, (f θ (X i) - expWeightsEstimator β π X yω f (X i)) ^ 2
            ∂(expWeightsPosterior β π X yω f) ≤
          ∑ j : Fin n, ∫ θ, (f θ (X j) - expWeightsEstimator β π X yω f (X j)) ^ 2
            ∂(expWeightsPosterior β π X yω f) :=
        Finset.single_le_sum (f := fun j ↦ ∫ θ,
          (f θ (X j) - expWeightsEstimator β π X yω f (X j)) ^ 2 ∂(expWeightsPosterior β π X yω f))
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith [mul_le_mul_of_nonneg_left h_le_sum (show 0 ≤ 2 * β / (n : ℝ) by positivity),
        show (2 * β / (n : ℝ)) * ∑ j : Fin n, ∫ θ,
            (f θ (X j) - expWeightsEstimator β π X yω f (X j)) ^ 2
            ∂(expWeightsPosterior β π X yω f) =
          2 * β * ((∑ j : Fin n, ∫ θ, (f θ (X j) - expWeightsEstimator β π X yω f (X j)) ^ 2
            ∂(expWeightsPosterior β π X yω f)) / (n : ℝ)) by ring]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))]
    have hb := hC_bound yω
    have hR_nn := empiricalRisk_nonneg X yω (expWeightsEstimator β π X yω f)
    have hy_diff : ∑ j : Fin n, (yω j - fStar (X j)) ^ 2 = ∑ j : Fin n, (Z j ω) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [yω, Y]; ring
    rw [hy_diff] at hb
    nlinarith [mul_le_mul_of_nonneg_left (by linarith :
      empiricalVariance X f ρ ≤ C + (2 / (n : ℝ)) * ∑ j : Fin n, (Z j ω) ^ 2) hβ.le]
  have h_sure_unb := sure_is_unbiased m σ hY_indep hY_law fHatEW hfHat_meas hfHat_lp
    hfHat_diff hdfHat_int
  let R : Θ → ℝ := fun θ ↦ fixedDesignRisk fStar σ X (f θ)
  let L : Θ → ℝ := fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)
  have hR_meas : AEMeasurable R π := (measurable_fixedDesignRisk hf fStar σ).aemeasurable
  have hR_nn : ∀ θ, 0 ≤ R θ := fun _ ↦ fixedDesignRisk_nonneg fStar σ X _
  have hfγ_lp : ∀ j, MemLp (fun θ ↦ f θ (X j)) 2 γ :=
    fun j ↦ memLp_two_of_integrable_empiricalRisk hfγ (fun k ↦ (hf k).aestronglyMeasurable) j
  have hR_γ : Integrable R γ := by
    simp_rw [R, fixedDesignRisk_def]; exact hfγ.add (integrable_const (σ ^ 2))
  set π_loc := π.tilted (fun θ ↦ -(β / 2) * R θ)
  have h_pt_bound : ∀ ω : Ω,
      sure σ fHatEW (fun j ↦ Y j ω) / (n : ℝ) -
          (1 / 2) * empiricalNormSq X
            (fun x ↦ expWeightsEstimator β π X (fun j ↦ Y j ω) f x - fStar x) ≤
        (∫ θ, empiricalRisk X (fun j ↦ Y j ω) (f θ) ∂γ) -
          (1 / 2) * (∫ θ, R θ ∂γ) + (1 / β) * (klDiv γ π_loc).toReal - (1 / 2) * σ ^ 2 := by
    intro ω
    set yω : Fin n → ℝ := fun j ↦ Y j ω
    let ρ := expWeightsPosterior β π X yω f
    have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_expWeightsPosterior hβ.le yω hf
    have hf_ρ : ∀ j, MemLp (fun θ ↦ f θ (X j)) 2 ρ := memLp_two_expWeightsPosterior hβ π yω hf
    have hkl_ρ : klDiv ρ π ≠ ⊤ := by
      simpa only [qAggPosteriorAlpha_one] using
        klDiv_qAggPosteriorAlpha_ne_top zero_lt_one le_rfl hβ π yω hf
    have hL_ρ : Integrable L ρ :=
      (integrable_empiricalRisk_iff_forall_memLp_two
        (Y := fun j ↦ fStar (X j)) (fun k ↦ (hf k).aestronglyMeasurable)).mpr hf_ρ
    have hR_ρ : Integrable R ρ := by
      simp_rw [R, fixedDesignRisk_def]; exact hL_ρ.add (integrable_const (σ ^ 2))
    have h_sure_le := sure_expWeightsEstimator_le hn hβ hσ le_rfl π yω hf
    have h_opt := (qAggObjectiveAlpha_qAggPosteriorAlpha_le (α := 1) zero_lt_one le_rfl hβ
      (π := π) (γ := γ) yω hf hfγ_lp hkl).1
    rw [qAggPosteriorAlpha_one] at h_opt
    simp only [qAggObjectiveAlpha_def, sub_self, zero_mul, zero_add, one_mul] at h_opt
    have h_loc := toReal_klDiv_tilted_neg_sub_of_nonneg (π := π) (ρ := ρ) (γ := γ)
      (f := fun θ ↦ (β / 2) * R θ) (hR_meas.const_mul (β / 2))
      (fun θ ↦ mul_nonneg (by positivity) (hR_nn θ))
      (hR_ρ.const_mul (β / 2)) (hR_γ.const_mul (β / 2)) hkl_ρ hkl
    have h_loc_eq : π.tilted (fun θ ↦ -((β / 2) * R θ)) = π_loc :=
      congrArg π.tilted (funext fun θ ↦ by ring)
    rw [h_loc_eq, integral_const_mul, integral_const_mul] at h_loc
    have h_kl_diff : (1 / β) * ((klDiv γ π).toReal - (klDiv ρ π).toReal) ≤
        (1 / β) * (klDiv γ π_loc).toReal + (1 / 2) * ((∫ θ, R θ ∂ρ) - ∫ θ, R θ ∂γ) := by
      have h_mul := congrArg ((1 / β) * ·) h_loc
      rw [show (1 / β) * ((klDiv ρ π).toReal - (klDiv γ π).toReal +
          ((β / 2) * (∫ θ, R θ ∂ρ) - (β / 2) * ∫ θ, R θ ∂γ)) =
        (1 / β) * ((klDiv ρ π).toReal - (klDiv γ π).toReal) +
          (1 / 2) * ((∫ θ, R θ ∂ρ) - ∫ θ, R θ ∂γ) by field_simp [hβ.ne']] at h_mul
      linarith [show 0 ≤ (1 / β) * (klDiv ρ π_loc).toReal by positivity]
    have h_bv := empiricalVariance_add_empiricalNormSq_eq X f ρ hf_ρ fStar
    rw [← expWeightsEstimator_def] at h_bv
    have h_R_ρ_eq : ∫ θ, R θ ∂ρ =
        empiricalNormSq X (fun x ↦ expWeightsEstimator β π X yω f x - fStar x) +
          empiricalVariance X f ρ + σ ^ 2 := by
      simp_rw [R, fixedDesignRisk_def]
      rw [integral_add hL_ρ (integrable_const (σ ^ 2)), integral_const, probReal_univ, one_smul,
        ← h_bv]
      ring
    linarith
  have h_sure_int : Integrable (fun ω ↦ sure σ fHatEW (fun j ↦ Y j ω) / (n : ℝ)) μ := by
    simp_rw [sure_def]
    have h1 := integrable_finsetSum Finset.univ fun i _ ↦
      ((hfHat_lp i).sub ((memLp_const (fStar (X i))).add (hZ_lp i))).integrable_sq
    have h2 := (integrable_finsetSum Finset.univ fun i _ ↦ hdfHat_int i).const_mul (2 * σ ^ 2)
    exact ((h1.add h2).sub (integrable_const _)).div_const (n : ℝ)
  have h_prod_int : Integrable (fun p : Ω × Θ ↦
      empiricalRisk X (fun j ↦ Y j p.1) (f p.2)) (μ.prod γ) := by
    have h_er_pair : Measurable (fun q : (Fin n → ℝ) × Θ ↦ empiricalRisk X q.1 (f q.2)) := by
      simp_rw [empiricalRisk_def]
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        (((hf j).comp measurable_snd).sub
          ((measurable_pi_apply j).comp measurable_fst)).pow_const 2).div measurable_const
    have hY_fst : AEMeasurable (fun p : Ω × Θ ↦ fun j ↦ Y j p.1) (μ.prod γ) :=
      aemeasurable_pi_iff.mpr fun j ↦ (hY_law j).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hm := (h_er_pair.comp_aemeasurable (hY_fst.prodMk measurable_snd.aemeasurable))
      |>.aestronglyMeasurable
    have h_dom : Integrable (fun p : Ω × Θ ↦
        2 * L p.2 + (2 / (n : ℝ)) * ∑ j : Fin n, (Z j p.1) ^ 2) (μ.prod γ) :=
      ((hfγ.const_mul 2).comp_snd μ).add ((h_noise_sum_int.const_mul (2 / (n : ℝ))).comp_fst γ)
    refine h_dom.mono' hm (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (empiricalRisk_nonneg X _ _), empiricalRisk_def]
    dsimp only [L, Y, Pi.add_apply]; rw [empiricalNormSq_def]
    have hsum : ∑ j : Fin n, (f p.2 (X j) - (fStar (X j) + Z j p.1)) ^ 2 ≤
        ∑ j : Fin n, (2 * (f p.2 (X j) - fStar (X j)) ^ 2 + 2 * (Z j p.1) ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_nonneg ((f p.2 (X j) - fStar (X j)) + Z j p.1)]
    refine (div_le_div_of_nonneg_right hsum hn_pos.le).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have h_er_γ_int : Integrable (fun ω ↦ ∫ θ, empiricalRisk X (fun j ↦ Y j ω) (f θ) ∂γ) μ :=
    h_prod_int.integral_prod_left
  have h_fubini : ∫ ω, (∫ θ, empiricalRisk X (fun j ↦ Y j ω) (f θ) ∂γ) ∂μ = ∫ θ, R θ ∂γ := by
    rw [← integral_prod _ h_prod_int, integral_prod_symm _ h_prod_int]
    exact integral_congr_ae (.of_forall fun θ ↦
      integral_empiricalRisk_fixedDesign_eq hn fStar σ X hZ_lp hZ_mean hZ_sq (f θ))
  let const_rhs : ℝ := -(1 / 2) * (∫ θ, R θ ∂γ) + (1 / β) * (klDiv γ π_loc).toReal -
    (1 / 2) * σ ^ 2
  have h_int_mono : ∫ ω, (sure σ fHatEW (fun j ↦ Y j ω) / (n : ℝ) -
        (1 / 2) * empiricalNormSq X
          (fun x ↦ expWeightsEstimator β π X (fun j ↦ Y j ω) f x - fStar x)) ∂μ ≤
      ∫ ω, ((∫ θ, empiricalRisk X (fun j ↦ Y j ω) (f θ) ∂γ) + const_rhs) ∂μ :=
    integral_mono (h_sure_int.sub (h_err_int.const_mul (1 / 2)))
      (h_er_γ_int.add (integrable_const const_rhs)) fun ω ↦ by
        dsimp only [const_rhs]; linarith [h_pt_bound ω]
  rw [integral_sub h_sure_int (h_err_int.const_mul (1 / 2)), integral_const_mul,
    integral_div, ← h_sure_unb, integral_add h_er_γ_int (integrable_const const_rhs), h_fubini,
    integral_const, probReal_univ, one_smul] at h_int_mono
  have h_lhs_eq : (∫ ω, ∑ i : Fin n, (fHatEW (fun j ↦ Y j ω) i - m i) ^ 2 ∂μ) / (n : ℝ) =
      ∫ ω, empiricalNormSq X
        (fun x ↦ expWeightsEstimator β π X (fun j ↦ Y j ω) f x - fStar x) ∂μ := by
    simp_rw [empiricalNormSq_def, integral_div]; rfl
  have h_R_γ_eq : ∫ θ, R θ ∂γ = (∫ θ, L θ ∂γ) + σ ^ 2 := by
    simp_rw [R, fixedDesignRisk_def]
    rw [integral_add hfγ (integrable_const (σ ^ 2)), integral_const, probReal_univ, one_smul]
  rw [h_lhs_eq] at h_int_mono; dsimp only [const_rhs, Y, L] at h_int_mono
  rw [h_R_γ_eq] at h_int_mono
  linarith [show 2 / β * (klDiv γ π_loc).toReal = 2 * ((1 / β) * (klDiv γ π_loc).toReal) by ring]

/-- **Localized in-expectation fixed-design risk bound for exponential weights under Gaussian
noise** at $\beta = n / (8 \sigma^2)$. -/
theorem localized_expWeights_gaussian_model {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {μ : Measure Ω} (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳) {Z : Fin n → Ω → ℝ}
    (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    (π : Measure Θ) [IsProbabilityMeasure π] {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    (∫ ω, empiricalNormSq X (fun x ↦
        expWeightsEstimator ((n : ℝ) / (8 * σ ^ 2)) π X (fun i ↦ fStar (X i) + Z i ω) f x -
          fStar x) ∂μ) ≤
      ∫ θ, empiricalNormSq X (fun x ↦ f θ x - fStar x)
        ∂(π.tilted (fun θ ↦ -((n : ℝ) / (16 * σ ^ 2)) * fixedDesignRisk fStar σ X (f θ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c : ℝ := (n : ℝ) / (16 * σ ^ 2)
  obtain ⟨hγ_prob, hL_γ, hkl_γ⟩ := tilted_normSq_props (show 0 < c by positivity) π fStar hf
  have horacle := localized_expWeights_gaussian_oracle hn hσ fStar X hZ_indep hZ_law hf hL_γ hkl_γ
  have h_tilt_eq : π.tilted (fun θ ↦ -(((n : ℝ) / (8 * σ ^ 2)) / 2) *
      fixedDesignRisk fStar σ X (f θ)) =
      π.tilted (fun θ ↦ -c * empiricalNormSq X (fun x ↦ f θ x - fStar x)) := by
    rw [show ((n : ℝ) / (8 * σ ^ 2)) / 2 = c by dsimp [c]; ring, tilted_neg_mul_fixedDesignRisk_eq]
  rw [h_tilt_eq, klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] at horacle
  rwa [tilted_neg_mul_fixedDesignRisk_eq c π fStar σ X f]

/-- Equivalent form of `localized_expWeights_gaussian_model` written directly against
$\pi_{-n \lVert f - f^\star \rVert_n^2 / (16\sigma^2)}$. -/
theorem localized_expWeights_gaussian_model_normSq {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {μ : Measure Ω} (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳) {Z : Fin n → Ω → ℝ}
    (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    (π : Measure Θ) [IsProbabilityMeasure π] {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    (∫ ω, empiricalNormSq X (fun x ↦
        expWeightsEstimator ((n : ℝ) / (8 * σ ^ 2)) π X (fun i ↦ fStar (X i) + Z i ω) f x -
          fStar x) ∂μ) ≤
      ∫ θ, empiricalNormSq X (fun x ↦ f θ x - fStar x)
        ∂(π.tilted (fun θ ↦ -((n : ℝ) / (16 * σ ^ 2)) *
          empiricalNormSq X (fun x ↦ f θ x - fStar x))) := by
  rw [← tilted_neg_mul_fixedDesignRisk_eq ((n : ℝ) / (16 * σ ^ 2)) π fStar σ X f]
  exact localized_expWeights_gaussian_model hn hσ fStar X hZ_indep hZ_law π hf

/-- `localEntropicComplexity` form of `localized_expWeights_gaussian_model`. -/
theorem localized_expWeights_gaussian_model_localEntropicComplexity {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) {μ : Measure Ω} (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    (π : Measure Θ) [IsProbabilityMeasure π] {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    (∫ ω, fixedDesignRisk fStar σ X
        (expWeightsEstimator ((n : ℝ) / (8 * σ ^ 2)) π X (fun i ↦ fStar (X i) + Z i ω) f) ∂μ) ≤
      localEntropicComplexity ((n : ℝ) / (16 * σ ^ 2)) π
        (fun θ ↦ fixedDesignRisk fStar σ X (f θ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hμ, _, _, _⟩ := gaussian_noise_moments hn σ hZ_law
  obtain ⟨_, h_err_int⟩ := memLp_two_expWeights_gaussian hn
    (show 0 < (n : ℝ) / (8 * σ ^ 2) by positivity) fStar X hZ_law π hf
  rw [localEntropicComplexity_fixedDesignRisk_eq (by positivity) π fStar σ X hf,
    localEntropicComplexity_def]
  simp_rw [fixedDesignRisk_def]
  rw [integral_add h_err_int (integrable_const (σ ^ 2)), integral_const, probReal_univ, one_smul]
  linarith [localized_expWeights_gaussian_model_normSq hn hσ fStar X hZ_indep hZ_law π hf]

end ExpWeightsGaussian

/-! ### 4. Localized Fixed-Design Bound for $Q$-Aggregation under Sub-Gaussian Noise -/

section QAggFixedDesign

variable {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

private lemma integrable_exp_qAgg_tilt {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (ν : Measure Θ) [IsFiniteMeasure ν] {X : Fin n → 𝒳} (g : 𝒳 → ℝ) (z : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    Integrable (fun θ ↦ Real.exp (-(β / 6) * empiricalNormSq X (fun x ↦ f θ x - g x) +
      (2 * β / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) - g (X i)) * z i)) ν := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm : Measurable (fun θ ↦ -(β / 6) * empiricalNormSq X (fun x ↦ f θ x - g x) +
      (2 * β / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) - g (X i)) * z i) :=
    ((measurable_empiricalNormSq_sub hf g).const_mul (-(β / 6))).add
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        (((hf i).sub measurable_const).mul measurable_const)).const_mul (2 * β / (n : ℝ)))
  refine Integrable.of_bound hm.exp.aestronglyMeasurable
    (Real.exp ((6 * β / (n : ℝ)) * ∑ i : Fin n, (z i) ^ 2)) (.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  rw [empiricalNormSq_def]
  have hsum : ∑ i : Fin n, (-(β / 6) * (f θ (X i) - g (X i)) ^ 2 +
      2 * β * ((f θ (X i) - g (X i)) * z i)) ≤ ∑ i : Fin n, 6 * β * (z i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      nlinarith [show 0 ≤ (β / 6) * ((f θ (X i) - g (X i)) - 6 * z i) ^ 2 by positivity]
  have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
  linarith [show (∑ i : Fin n, (-(β / 6) * (f θ (X i) - g (X i)) ^ 2 +
      2 * β * ((f θ (X i) - g (X i)) * z i))) / (n : ℝ) =
    -(β / 6) * ((∑ i : Fin n, (f θ (X i) - g (X i)) ^ 2) / (n : ℝ)) +
      (2 * β / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) - g (X i)) * z i by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring,
    show (∑ i : Fin n, 6 * β * (z i) ^ 2) / (n : ℝ) =
      (6 * β / (n : ℝ)) * ∑ i : Fin n, (z i) ^ 2 by rw [← Finset.mul_sum]; ring]

/-- **Deterministic exponential Donsker–Varadhan inequality for fixed-design $Q$-aggregation**. -/
theorem exp_qAggEstimator_sub_le_integral_exp {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳) (z : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hfγ : Integrable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)) γ)
    (hkl : klDiv γ π ≠ ⊤) :
    Real.exp ((2 * β / 3) * empiricalNormSq X
        (fun x ↦ qAggEstimator β π X (fun i ↦ fStar (X i) + z i) f x - fStar x) -
      (2 * β / 3) * ((∫ θ, empiricalNormSq X (fun x ↦ f θ x - fStar x) ∂γ) +
        (3 / (2 * β)) * (klDiv γ (π.tilted (fun θ ↦ -(β / 3) *
          empiricalNormSq X (fun x ↦ f θ x - fStar x)))).toReal)) ≤
      ∫ θ, Real.exp (-(β / 6) * empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) +
        (2 * β / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) - mixturePredictor f γ (X i)) * z i)
        ∂(π.tilted (fun θ ↦ -(β / 3) * empiricalNormSq X (fun x ↦ f θ x - fStar x))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let y : Fin n → ℝ := fun i ↦ fStar (X i) + z i
  let L : Θ → ℝ := fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)
  have hL_meas : AEMeasurable L π := (measurable_empiricalNormSq_sub hf fStar).aemeasurable
  have hL_nn : ∀ θ, 0 ≤ L θ := fun _ ↦ empiricalNormSq_nonneg X _
  set π_loc := π.tilted (fun θ ↦ -(β / 3) * L θ)
  have hπ_loc_prob : IsProbabilityMeasure π_loc :=
    isProbabilityMeasure_tilted (integrable_exp_neg_mul_of_nonneg (by positivity) hL_meas hL_nn)
  set ρHat := qAggPosterior β π X y f
  have hρ_prob : IsProbabilityMeasure ρHat := isProbabilityMeasure_qAggPosterior hβ π y hf
  have hf_hat : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 ρHat := memLp_two_qAggPosterior hβ π y hf
  have hkl_hat : klDiv ρHat π ≠ ⊤ := klDiv_qAggPosterior_ne_top hβ π y hf
  have hL_hat : Integrable L ρHat :=
    integrable_empiricalRisk_of_memLp_two (fun i ↦ fStar (X i)) hf_hat
  have hf_γ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ :=
    fun i ↦ memLp_two_of_integrable_empiricalRisk hfγ (fun k ↦ (hf k).aestronglyMeasurable) i
  have h_loc_eq : π.tilted (fun θ ↦ -((β / 3) * L θ)) = π_loc :=
    congrArg π.tilted (funext fun θ ↦ by ring)
  have hkl_hat_loc : klDiv ρHat π_loc ≠ ⊤ := by
    rw [← h_loc_eq]
    exact klDiv_tilted_neg_ne_top_of_nonneg (hL_meas.const_mul (β / 3))
      (fun θ ↦ mul_nonneg (by positivity) (hL_nn θ)) (hL_hat.const_mul (β / 3)) hkl_hat
  have h_loc := toReal_klDiv_tilted_neg_sub_of_nonneg (π := π) (ρ := ρHat) (γ := γ)
    (f := fun θ ↦ (β / 3) * L θ) (hL_meas.const_mul (β / 3))
    (fun θ ↦ mul_nonneg (by positivity) (hL_nn θ))
    (hL_hat.const_mul (β / 3)) (hfγ.const_mul (β / 3)) hkl_hat hkl
  rw [h_loc_eq, integral_const_mul, integral_const_mul] at h_loc
  set fHat := qAggEstimator β π X y f
  set g_γ := mixturePredictor f γ
  have hfHat_eq : mixturePredictor f ρHat = fHat := (qAggEstimator_def β π X y f).symm
  have h_bv_hat : empiricalVariance X f ρHat + empiricalNormSq X (fun x ↦ fHat x - fStar x) =
      ∫ θ, L θ ∂ρHat := by
    rw [← hfHat_eq]; exact empiricalVariance_add_empiricalNormSq_eq X f ρHat hf_hat fStar
  have h_bv_γ : empiricalVariance X f γ + empiricalNormSq X (fun x ↦ g_γ x - fStar x) =
      ∫ θ, L θ ∂γ := empiricalVariance_add_empiricalNormSq_eq X f γ hf_γ fStar
  have h_bv_rel : empiricalVariance X f ρHat + empiricalNormSq X (fun x ↦ fHat x - g_γ x) =
      ∫ θ, empiricalNormSq X (fun x ↦ f θ x - g_γ x) ∂ρHat := by
    rw [← hfHat_eq]
    exact empiricalVariance_add_empiricalNormSq_mixturePredictor_eq X f ρHat hf_hat γ
  have h_er_diff : empiricalNormSq X (fun x ↦ fHat x - fStar x) -
      empiricalNormSq X (fun x ↦ g_γ x - fStar x) =
      empiricalRisk X y fHat - empiricalRisk X y g_γ +
        (2 / (n : ℝ)) * ∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i := by
    simp_rw [empiricalNormSq_def, empiricalRisk_def, y]
    have h_sum_eq : (∑ i : Fin n, (fHat (X i) - fStar (X i)) ^ 2) -
        (∑ i : Fin n, (g_γ (X i) - fStar (X i)) ^ 2) =
        (∑ i : Fin n, (fHat (X i) - (fStar (X i) + z i)) ^ 2) -
          (∑ i : Fin n, (g_γ (X i) - (fStar (X i) + z i)) ^ 2) +
          2 * ∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h_div := congrArg (· / (n : ℝ)) h_sum_eq
    linarith [show ((∑ i : Fin n, (fHat (X i) - fStar (X i)) ^ 2) -
        ∑ i : Fin n, (g_γ (X i) - fStar (X i)) ^ 2) / (n : ℝ) =
      (∑ i : Fin n, (fHat (X i) - fStar (X i)) ^ 2) / (n : ℝ) -
        (∑ i : Fin n, (g_γ (X i) - fStar (X i)) ^ 2) / (n : ℝ) by ring,
      show ((∑ i : Fin n, (fHat (X i) - (fStar (X i) + z i)) ^ 2) -
          (∑ i : Fin n, (g_γ (X i) - (fStar (X i) + z i)) ^ 2) +
          2 * ∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i) / (n : ℝ) =
        (∑ i : Fin n, (fHat (X i) - (fStar (X i) + z i)) ^ 2) / (n : ℝ) -
          (∑ i : Fin n, (g_γ (X i) - (fStar (X i) + z i)) ^ 2) / (n : ℝ) +
          (2 / (n : ℝ)) * ∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i by ring]
  have h_curv : empiricalRisk X y fHat - empiricalRisk X y g_γ -
      (1 / β) * (klDiv γ π).toReal + (1 / β) * (klDiv ρHat π).toReal ≤
      -(1 / 2) * (∫ θ, empiricalNormSq X (fun x ↦ f θ x - g_γ x) ∂ρHat) +
        (1 / 2) * empiricalVariance X f γ := by
    have hc := empiricalRisk_qAggPosterior_sub_le hβ y hf hf_γ hkl
    rwa [show qAggEstimator β π X y f = fHat from rfl] at hc
  have hV_γ_nn := empiricalVariance_nonneg X f γ
  have hD_hat_nn := empiricalNormSq_nonneg X (fun x ↦ fHat x - g_γ x)
  have h_kl_scale :
      (3 / (2 * β)) * ((klDiv ρHat π_loc).toReal - (klDiv γ π_loc).toReal) =
        (3 / (2 * β)) * ((klDiv ρHat π).toReal - (klDiv γ π).toReal) +
          (1 / 2) * ((∫ θ, L θ ∂ρHat) - ∫ θ, L θ ∂γ) := by
    have h_mul := congrArg ((3 / (2 * β)) * ·) h_loc
    rwa [show (3 / (2 * β)) * ((klDiv ρHat π).toReal - (klDiv γ π).toReal +
        ((β / 3) * (∫ θ, L θ ∂ρHat) - (β / 3) * ∫ θ, L θ ∂γ)) =
      (3 / (2 * β)) * ((klDiv ρHat π).toReal - (klDiv γ π).toReal) +
        (1 / 2) * ((∫ θ, L θ ∂ρHat) - ∫ θ, L θ ∂γ) by field_simp [hβ.ne']] at h_mul
  have h_unscaled :
      empiricalNormSq X (fun x ↦ fHat x - fStar x) -
          ((∫ θ, L θ ∂γ) + (3 / (2 * β)) * (klDiv γ π_loc).toReal) ≤
        -(1 / 4) * (∫ θ, empiricalNormSq X (fun x ↦ f θ x - g_γ x) ∂ρHat) +
          (3 / (n : ℝ)) * (∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i) -
          (3 / (2 * β)) * (klDiv ρHat π_loc).toReal := by
    linarith [mul_le_mul_of_nonneg_left h_curv (show (0 : ℝ) ≤ 3 / 2 by norm_num),
      show (3 / (2 * β)) * ((klDiv ρHat π).toReal - (klDiv γ π).toReal) =
        (3 / 2) * (-(1 / β) * (klDiv γ π).toReal + (1 / β) * (klDiv ρHat π).toReal) by ring,
      show (3 / (n : ℝ)) * (∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i) =
        (3 / 2) * ((2 / (n : ℝ)) * ∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i) by ring]
  have h_scaled :
      (2 * β / 3) * empiricalNormSq X (fun x ↦ fHat x - fStar x) -
          (2 * β / 3) * ((∫ θ, L θ ∂γ) + (3 / (2 * β)) * (klDiv γ π_loc).toReal) ≤
        -(β / 6) * (∫ θ, empiricalNormSq X (fun x ↦ f θ x - g_γ x) ∂ρHat) +
          (2 * β / (n : ℝ)) * (∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i) -
          (klDiv ρHat π_loc).toReal := by
    linarith [mul_le_mul_of_nonneg_left h_unscaled (show 0 ≤ 2 * β / 3 by positivity),
      show (2 * β / 3) *
        (-(1 / 4) * (∫ θ, empiricalNormSq X (fun x ↦ f θ x - g_γ x) ∂ρHat) +
          (3 / (n : ℝ)) * (∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i) -
          (3 / (2 * β)) * (klDiv ρHat π_loc).toReal) =
        -(β / 6) * (∫ θ, empiricalNormSq X (fun x ↦ f θ x - g_γ x) ∂ρHat) +
          (2 * β / (n : ℝ)) * (∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i) -
          (klDiv ρHat π_loc).toReal by field_simp [hβ.ne', hn_pos.ne']; ring]
  let h_z : Θ → ℝ := fun θ ↦ -(β / 6) * empiricalNormSq X (fun x ↦ f θ x - g_γ x) +
    (2 * β / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) - g_γ (X i)) * z i
  have h_quad_int : Integrable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - g_γ x)) ρHat := by
    simp_rw [empiricalNormSq_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      ((hf_hat i).sub (memLp_const (g_γ (X i)))).integrable_sq).div_const (n : ℝ)
  have h_lin_term_int (i : Fin n) : Integrable (fun θ ↦ (f θ (X i) - g_γ (X i)) * z i) ρHat :=
    (((hf_hat i).integrable one_le_two).sub (integrable_const (g_γ (X i)))).mul_const (z i)
  have h_lin_int : Integrable (fun θ ↦ ∑ i : Fin n, (f θ (X i) - g_γ (X i)) * z i) ρHat :=
    integrable_finsetSum Finset.univ fun i _ ↦ h_lin_term_int i
  have hh_z_ρHat : Integrable h_z ρHat :=
    (h_quad_int.const_mul (-(β / 6))).add (h_lin_int.const_mul (2 * β / (n : ℝ)))
  have h_int_hz : ∫ θ, h_z θ ∂ρHat =
      -(β / 6) * (∫ θ, empiricalNormSq X (fun x ↦ f θ x - g_γ x) ∂ρHat) +
        (2 * β / (n : ℝ)) * ∑ i : Fin n, (fHat (X i) - g_γ (X i)) * z i := by
    dsimp only [h_z]
    rw [integral_add (h_quad_int.const_mul (-(β / 6))) (h_lin_int.const_mul (2 * β / (n : ℝ))),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ (f := fun i θ ↦ (f θ (X i) - g_γ (X i)) * z i)
        (fun i _ ↦ h_lin_term_int i)]
    refine congrArg (_ + (2 * β / (n : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_mul_const,
      integral_sub ((hf_hat i).integrable one_le_two) (integrable_const (g_γ (X i))),
      integral_const, probReal_univ, one_smul, ← qAggEstimator_apply β π X y f (X i)]
  have hh_z_exp_int : Integrable (fun θ ↦ Real.exp (h_z θ)) π_loc :=
    integrable_exp_qAgg_tilt hn hβ π_loc g_γ z hf
  have h_dv := integral_sub_toReal_klDiv_le_log_integral_exp hh_z_ρHat hh_z_exp_int hkl_hat_loc
  rw [h_int_hz] at h_dv
  exact (Real.exp_le_exp.mpr (h_scaled.trans h_dv)).trans_eq
    (Real.exp_log (integral_exp_pos hh_z_exp_int))

/-- **PAC-Bayesian localized high-probability oracle bound for fixed-design $Q$-aggregation**
under independent $\sigma^2$-sub-Gaussian noise at $\beta = n / (12\sigma^2)$. -/
theorem localized_fixedDesign_qAggregation_oracle {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_subG : ∀ i, HasSubgaussianMGF (Z i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hfγ : Integrable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)) γ)
    (hkl : klDiv γ π ≠ ⊤) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤
      μ {ω | empiricalNormSq X (fun x ↦
          qAggEstimator ((n : ℝ) / (12 * σ ^ 2)) π X (fun i ↦ fStar (X i) + Z i ω) f x -
            fStar x) ≤
        (∫ θ, empiricalNormSq X (fun x ↦ f θ x - fStar x) ∂γ) +
          (18 * σ ^ 2 / (n : ℝ)) *
            (klDiv γ (π.tilted (fun θ ↦ -((n : ℝ) / (36 * σ ^ 2)) *
              fixedDesignRisk fStar σ X (f θ)))).toReal +
          (18 * σ ^ 2 * Real.log (1 / δ)) / (n : ℝ)} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β : ℝ := (n : ℝ) / (12 * σ ^ 2)
  have hβ : 0 < β := by positivity
  let L : Θ → ℝ := fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - fStar x)
  have hL_meas : AEMeasurable L π := (measurable_empiricalNormSq_sub hf fStar).aemeasurable
  have hL_nn : ∀ θ, 0 ≤ L θ := fun _ ↦ empiricalNormSq_nonneg X _
  set π_loc := π.tilted (fun θ ↦ -(β / 3) * L θ)
  have hπ_loc_prob : IsProbabilityMeasure π_loc :=
    isProbabilityMeasure_tilted (integrable_exp_neg_mul_of_nonneg (by positivity) hL_meas hL_nn)
  set g_γ := mixturePredictor f γ
  let Z' : Fin n → Ω → ℝ := fun i ↦ ((hZ_subG i).aemeasurable).mk (Z i)
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦ ((hZ_subG i).aemeasurable).measurable_mk
  have hZ'_ae : ∀ i, Z i =ᵐ[μ] Z' i := fun i ↦ ((hZ_subG i).aemeasurable).ae_eq_mk
  have hZ'_all_ae : ∀ᵐ ω ∂μ, ∀ i : Fin n, Z i ω = Z' i ω := ae_all_iff.mpr hZ'_ae
  have hZ'_indep : iIndepFun Z' μ := hZ_indep.congr hZ'_ae
  have hZ'_subG : ∀ i, HasSubgaussianMGF (Z' i) ⟨σ ^ 2, sq_nonneg σ⟩ μ :=
    fun i ↦ (hZ_subG i).congr (hZ'_ae i)
  let H : Ω → Θ → ℝ := fun ω θ ↦
    -(β / 6) * empiricalNormSq X (fun x ↦ f θ x - g_γ x) +
      (2 * β / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) - g_γ (X i)) * Z' i ω
  have hH_meas : Measurable (Function.uncurry H) :=
    (((measurable_empiricalNormSq_sub hf g_γ).comp measurable_snd).const_mul (-(β / 6))).add
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        ((((hf i).comp measurable_snd).sub measurable_const).mul
          ((hZ'_meas i).comp measurable_fst))).const_mul (2 * β / (n : ℝ)))
  let F_enn : Ω → Θ → ℝ≥0∞ := fun ω θ ↦ ENNReal.ofReal (Real.exp (H ω θ))
  have hF_enn_meas : Measurable (Function.uncurry F_enn) :=
    ENNReal.measurable_ofReal.comp hH_meas.exp
  let V_enn : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ θ, F_enn ω θ ∂π_loc
  have hV_meas : Measurable V_enn := hF_enn_meas.lintegral_prod_right'
  have h_mgf_θ : ∀ θ : Θ, ∫⁻ ω, F_enn ω θ ∂μ ≤ 1 := fun θ ↦ by
    let r : Fin n → ℝ := fun i ↦ (2 * β / (n : ℝ)) * (f θ (X i) - g_γ (X i))
    let W : Fin n → Ω → ℝ := fun i ω ↦ r i * Z' i ω
    let c_sum : ℝ≥0 := ∑ i : Fin n, ⟨(r i) ^ 2, sq_nonneg (r i)⟩ * ⟨σ ^ 2, sq_nonneg σ⟩
    have hW_indep : iIndepFun W μ :=
      hZ'_indep.comp (fun i z ↦ r i * z) fun _ ↦ measurable_const.mul measurable_id
    have hW_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (W i) (⟨(r i) ^ 2, sq_nonneg (r i)⟩ * ⟨σ ^ 2, sq_nonneg σ⟩) μ :=
      fun i _ ↦ (hZ'_subG i).const_mul (r i)
    have hS_subG := HasSubgaussianMGF.sum_of_iIndepFun hW_indep hW_subG
    have hS_int : Integrable (fun ω ↦ Real.exp (∑ i : Fin n, W i ω)) μ := by
      simpa [one_mul] using hS_subG.integrable_exp_mul 1
    have hS_mgf : ∫ ω, Real.exp (∑ i : Fin n, W i ω) ∂μ ≤ Real.exp ((c_sum : ℝ) / 2) := by
      simpa [ProbabilityTheory.mgf, one_mul, one_pow, c_sum] using hS_subG.mgf_le 1
    let c_θ : ℝ := -(β / 6) * empiricalNormSq X (fun x ↦ f θ x - g_γ x)
    have h_H_eq : (fun ω ↦ Real.exp (H ω θ)) =
        fun ω ↦ Real.exp c_θ * Real.exp (∑ i : Fin n, W i ω) := by
      ext ω; rw [← Real.exp_add]; congr 1
      dsimp only [H, W, r, c_θ]; rw [Finset.mul_sum]
      exact congrArg (c_θ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    have hH_int : Integrable (fun ω ↦ Real.exp (H ω θ)) μ := by
      rw [h_H_eq]; exact hS_int.const_mul _
    have hH_int_le : ∫ ω, Real.exp (H ω θ) ∂μ ≤ 1 := by
      rw [h_H_eq, integral_const_mul]
      have h_prod := mul_le_mul_of_nonneg_left hS_mgf (Real.exp_pos c_θ).le
      rw [← Real.exp_add] at h_prod; refine h_prod.trans (Real.exp_le_one_iff.mpr ?_)
      have h_c_sum : (c_sum : ℝ) = ∑ i : Fin n, (r i) ^ 2 * σ ^ 2 := by
        dsimp only [c_sum]; push_cast; rfl
      have h_coe : (c_sum : ℝ) / 2 =
          (2 * β ^ 2 * σ ^ 2 / (n : ℝ)) * empiricalNormSq X (fun x ↦ f θ x - g_γ x) := by
        rw [h_c_sum, empiricalNormSq_def]; dsimp only [r]
        rw [show ∑ x : Fin n, (2 * β / (n : ℝ) * (f θ (X x) - g_γ (X x))) ^ 2 * σ ^ 2 =
          (4 * β ^ 2 * σ ^ 2 / (n : ℝ) ^ 2) * ∑ x : Fin n, (f θ (X x) - g_γ (X x)) ^ 2 by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        field_simp [hn_pos.ne']; ring
      rw [h_coe]; dsimp only [c_θ]
      have h_coef_zero : -(β / 6) + (2 * β ^ 2 * σ ^ 2 / (n : ℝ)) = 0 := by
        dsimp only [β]; field_simp [hn_pos.ne', hσ.ne']; ring
      rw [show -(β / 6) * empiricalNormSq X (fun x ↦ f θ x - g_γ x) +
          (2 * β ^ 2 * σ ^ 2 / (n : ℝ)) * empiricalNormSq X (fun x ↦ f θ x - g_γ x) =
        (-(β / 6) + (2 * β ^ 2 * σ ^ 2 / (n : ℝ))) *
          empiricalNormSq X (fun x ↦ f θ x - g_γ x) by ring, h_coef_zero, zero_mul]
    dsimp only [F_enn]
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_one.mpr hH_int_le
  have hV_lint_le : ∫⁻ ω, V_enn ω ∂μ ≤ 1 := by
    dsimp only [V_enn]; rw [lintegral_lintegral_swap hF_enn_meas.aemeasurable]
    exact (lintegral_mono h_mgf_θ).trans_eq ((lintegral_const 1).trans (by simp))
  have h_markov : μ {ω | ENNReal.ofReal δ⁻¹ ≤ V_enn ω} ≤ ENNReal.ofReal δ := by
    have hm1 := (mul_meas_ge_le_lintegral hV_meas (ENNReal.ofReal δ⁻¹) (μ := μ)).trans hV_lint_le
    have hm2 : ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ * μ {ω | ENNReal.ofReal δ⁻¹ ≤ V_enn ω}) ≤
        ENNReal.ofReal δ * 1 := mul_le_mul_of_nonneg_left hm1 zero_le
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hδ0.le, mul_inv_cancel₀ hδ0.ne', ENNReal.ofReal_one,
      one_mul, mul_one] at hm2
  have h_tilt_same : π.tilted (fun θ ↦ -((n : ℝ) / (36 * σ ^ 2)) *
      fixedDesignRisk fStar σ X (f θ)) = π_loc := by
    rw [tilted_neg_mul_fixedDesignRisk_eq,
      show (n : ℝ) / (36 * σ ^ 2) = β / 3 by dsimp [β]; ring]
  let B : ℝ := (∫ θ, L θ ∂γ) + (18 * σ ^ 2 / (n : ℝ)) *
    (klDiv γ (π.tilted (fun θ ↦ -((n : ℝ) / (36 * σ ^ 2)) *
      fixedDesignRisk fStar σ X (f θ)))).toReal + (18 * σ ^ 2 * Real.log (1 / δ)) / (n : ℝ)
  let G : Set Ω := {ω | empiricalNormSq X (fun x ↦
    qAggEstimator β π X (fun i ↦ fStar (X i) + Z i ω) f x - fStar x) ≤ B}
  have hGc_sub : Gᶜ ⊆ {ω | ENNReal.ofReal δ⁻¹ ≤ V_enn ω} ∪ {ω | ¬ ∀ i : Fin n, Z i ω = Z' i ω} := by
    intro ω hω; rw [Set.mem_compl_iff] at hω; dsimp only [G] at hω
    rw [Set.mem_ofPred, not_le] at hω
    by_cases h_eq : ∀ i : Fin n, Z i ω = Z' i ω
    · left; rw [Set.mem_ofPred]
      rw [show (fun i ↦ fStar (X i) + Z i ω) = fun i ↦ fStar (X i) + Z' i ω from
        funext fun i ↦ by rw [h_eq i]] at hω
      have h_det := exp_qAggEstimator_sub_le_integral_exp hn hβ fStar X (fun i ↦ Z' i ω) hf hfγ hkl
      have h_gt_log : Real.log (1 / δ) <
          (2 * β / 3) * empiricalNormSq X
            (fun x ↦ qAggEstimator β π X (fun i ↦ fStar (X i) + Z' i ω) f x - fStar x) -
          (2 * β / 3) * ((∫ θ, L θ ∂γ) + (3 / (2 * β)) * (klDiv γ π_loc).toReal) := by
        have hm := mul_lt_mul_of_pos_left hω (show 0 < 2 * β / 3 by positivity)
        dsimp only [B] at hm; rw [h_tilt_same] at hm
        linarith [show (2 * β / 3) * ((18 * σ ^ 2 / (n : ℝ)) * (klDiv γ π_loc).toReal) =
            (2 * β / 3) * ((3 / (2 * β)) * (klDiv γ π_loc).toReal) by
              dsimp only [β]; field_simp [hn_pos.ne', hσ.ne']; ring,
          show (2 * β / 3) * ((18 * σ ^ 2 * Real.log (1 / δ)) / (n : ℝ)) =
            Real.log (1 / δ) by dsimp only [β]; field_simp [hn_pos.ne', hσ.ne']; ring]
      have h_exp_lt := Real.exp_lt_exp.mpr h_gt_log
      rw [one_div, Real.exp_log (inv_pos.mpr hδ0)] at h_exp_lt
      dsimp only [V_enn, F_enn]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_qAgg_tilt hn hβ π_loc g_γ (fun i ↦ Z' i ω) hf)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (h_exp_lt.le.trans h_det)
    · exact Or.inr h_eq
  have hGc_le : μ Gᶜ ≤ ENNReal.ofReal δ := (measure_mono hGc_sub).trans
    ((measure_union_le _ _).trans (by rw [ae_iff.mp hZ'_all_ae, add_zero]; exact h_markov))
  have h_univ : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ ≤ μ G + ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ1.le) hδ0.le, sub_add_cancel, ENNReal.ofReal_one]
    calc (1 : ℝ≥0∞) = μ (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ G + μ Gᶜ := measure_union_le G Gᶜ
      _ ≤ μ G + ENNReal.ofReal δ := add_le_add le_rfl hGc_le
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_univ

/-- **Localized high-probability fixed-design risk bound for $Q$-aggregation under sub-Gaussian
noise** (written against $\pi_{-n \lVert f - f^\star \rVert_n^2 / (36\sigma^2)}$). -/
theorem localized_fixedDesign_qAggregation {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_subG : ∀ i, HasSubgaussianMGF (Z i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (π : Measure Θ) [IsProbabilityMeasure π] {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω | empiricalNormSq X (fun x ↦
        qAggEstimator ((n : ℝ) / (12 * σ ^ 2)) π X (fun i ↦ fStar (X i) + Z i ω) f x - fStar x) ≤
      (∫ θ, empiricalNormSq X (fun x ↦ f θ x - fStar x) ∂(π.tilted
        (fun θ ↦ -((n : ℝ) / (36 * σ ^ 2)) * empiricalNormSq X (fun x ↦ f θ x - fStar x)))) +
        (18 * σ ^ 2 * Real.log (1 / δ)) / (n : ℝ)} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c : ℝ := (n : ℝ) / (36 * σ ^ 2)
  obtain ⟨hγ_prob, hL_γ, hkl_γ⟩ := tilted_normSq_props (show 0 < c by positivity) π fStar hf
  have horacle := localized_fixedDesign_qAggregation_oracle hn hσ fStar X hZ_indep hZ_subG hf
    hL_γ hkl_γ hδ0 hδ1
  rwa [tilted_neg_mul_fixedDesignRisk_eq c π fStar σ X f, klDiv_self, ENNReal.toReal_zero,
    mul_zero, add_zero] at horacle

/-- Equivalent form of `localized_fixedDesign_qAggregation` written against
$\pi_{-n R / (36\sigma^2)}$ tilted by `fixedDesignRisk`. -/
theorem localized_fixedDesign_qAggregation_fixedDesignRisk {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_subG : ∀ i, HasSubgaussianMGF (Z i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (π : Measure Θ) [IsProbabilityMeasure π] {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω | empiricalNormSq X (fun x ↦
        qAggEstimator ((n : ℝ) / (12 * σ ^ 2)) π X (fun i ↦ fStar (X i) + Z i ω) f x - fStar x) ≤
      (∫ θ, empiricalNormSq X (fun x ↦ f θ x - fStar x) ∂(π.tilted
        (fun θ ↦ -((n : ℝ) / (36 * σ ^ 2)) * fixedDesignRisk fStar σ X (f θ)))) +
        (18 * σ ^ 2 * Real.log (1 / δ)) / (n : ℝ)} := by
  rw [tilted_neg_mul_fixedDesignRisk_eq]
  exact localized_fixedDesign_qAggregation hn hσ fStar X hZ_indep hZ_subG π hf hδ0 hδ1

/-- Real-valued probability (`μ.real`) form of `localized_fixedDesign_qAggregation_fixedDesignRisk`.
-/
theorem localized_fixedDesign_qAggregation_measureReal {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (fStar : 𝒳 → ℝ) (X : Fin n → 𝒳)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_subG : ∀ i, HasSubgaussianMGF (Z i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (π : Measure Θ) [IsProbabilityMeasure π] {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | empiricalNormSq X (fun x ↦
        qAggEstimator ((n : ℝ) / (12 * σ ^ 2)) π X (fun i ↦ fStar (X i) + Z i ω) f x - fStar x) ≤
      (∫ θ, empiricalNormSq X (fun x ↦ f θ x - fStar x) ∂(π.tilted
        (fun θ ↦ -((n : ℝ) / (36 * σ ^ 2)) * fixedDesignRisk fStar σ X (f θ)))) +
        (18 * σ ^ 2 * Real.log (1 / δ)) / (n : ℝ)} :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
    (localized_fixedDesign_qAggregation_fixedDesignRisk hn hσ fStar X hZ_indep hZ_subG π hf hδ0 hδ1)

end QAggFixedDesign

end Papers.arxiv_2306_17151
