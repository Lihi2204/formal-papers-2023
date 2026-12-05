module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.ComplexLaplace

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Cumulative Distribution Function to Density Identity (`Eq. (3)`)

Formalizes Equation `(3)` (`eqn:pdf:cdf`) of `arXiv:2305.07434v1`
(`Univariate_integral_reduced.tex:346-351`, `1653-1691`), expressing the CDF
`P(X ≤ x)` for any `x > 0` and auxiliary rate `θ₀ > 0` in terms of the augmented density on
`Fin 1 ⊕ ι`.

## Main declarations

* `Papers.«arxiv-2305.07434».cdfAugTheta`, `Papers.«arxiv-2305.07434».cdfAugDeg`,
  `Papers.«arxiv-2305.07434».cdfAugGamma`
* `Papers.«arxiv-2305.07434».chiSquaredLinCombPDFReal_shift_theta`
* `Papers.«arxiv-2305.07434».chiSquaredLinCombMeasure_Iic_eq_pdf`

## Source correspondence

* `Univariate_integral_reduced.tex:346-351`, `Univariate_integral_reduced.tex:1653-1691`
  (`eqn:pdf:cdf`, `eqn:dist`).

## Formalization notes

The missing `n_i` exponent in the Theorem 1 restatement (`Univariate_integral_reduced.tex:586, 589`)
is documented in `BranchCutTheoremOne.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2305_07434

private lemma diag_add_smul_one_cdf {α : Type*} [DecidableEq α] (f : α → ℝ) (c : ℝ) :
    Matrix.diagonal (fun p ↦ f p + c) = Matrix.diagonal f + c • (1 : Matrix α α ℝ) := by
  ext p q; by_cases h : p = q <;> simp [h]

/-- Augmented precision weights `(θ₀, θ₁ + θ₀, ..., θ_p + θ₀)` on `Fin 1 ⊕ ι` for Equation (3)
(`eqn:pdf:cdf`, `Univariate_integral_reduced.tex:350-351`). -/
def cdfAugTheta {ι : Type*} (θ₀ : ℝ) (θ : ι → ℝ) : Fin 1 ⊕ ι → ℝ :=
  Sum.elim (fun _ ↦ θ₀) (fun i ↦ θ i + θ₀)

/-- Unfolding lemma for `cdfAugTheta`. -/
theorem cdfAugTheta_def {ι : Type*} (θ₀ : ℝ) (θ : ι → ℝ) :
    cdfAugTheta θ₀ θ = Sum.elim (fun _ ↦ θ₀) (fun i ↦ θ i + θ₀) := by
  rw [cdfAugTheta]

/-- Augmented integer degrees of freedom `(2, n₁, ..., n_p)` on `Fin 1 ⊕ ι` for Equation (3)
(`eqn:pdf:cdf`, `Univariate_integral_reduced.tex:350-351`). -/
def cdfAugDeg {ι : Type*} (n : ι → ℕ) : Fin 1 ⊕ ι → ℕ :=
  Sum.elim (fun _ ↦ 2) n

/-- Unfolding lemma for `cdfAugDeg`. -/
theorem cdfAugDeg_def {ι : Type*} (n : ι → ℕ) :
    cdfAugDeg n = Sum.elim (fun _ ↦ 2) n := by
  rw [cdfAugDeg]

/-- Augmented noncentrality coefficients `(0, γ₁, ..., γ_p)` on `Fin 1 ⊕ ι` for Equation (3)
(`eqn:pdf:cdf`, `Univariate_integral_reduced.tex:350-351`). -/
def cdfAugGamma {ι : Type*} (γ : ι → ℝ) : Fin 1 ⊕ ι → ℝ :=
  Sum.elim (fun _ ↦ 0) γ

/-- Unfolding lemma for `cdfAugGamma`. -/
theorem cdfAugGamma_def {ι : Type*} (γ : ι → ℝ) :
    cdfAugGamma γ = Sum.elim (fun _ ↦ 0) γ := by
  rw [cdfAugGamma]

/-- Exponential tilt identity for `chiSquaredLinCombPDFReal` under uniform positive translation
`θ ↦ θ + θ₀` (useful for both `eqn:pdf:cdf` and Theorem 3). -/
theorem chiSquaredLinCombPDFReal_shift_theta {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {θ₀ s : ℝ} (hθ₀ : 0 < θ₀) (hs : 0 < s) :
    Real.exp (θ₀ * s) * chiSquaredLinCombPDFReal (fun i ↦ θ i + θ₀) n γ s =
      (∏ i : ι, ((θ i + θ₀) / θ i) ^ ((n i : ℝ) / 2)) *
        Real.exp (∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) *
        chiSquaredLinCombPDFReal θ n γ s := by
  classical
  have hθs : ∀ i : ι, 0 < θ i + θ₀ := fun i ↦ add_pos (hθ i) hθ₀
  rw [chiSquaredLinCombPDFReal_eq_fisherBinghamConst hθs hn γ hs,
    chiSquaredLinCombPDFReal_eq_fisherBinghamConst hθ hn γ hs]
  let κ := Σ i : ι, Fin (n i)
  have hmat : (Matrix.diagonal fun p : κ ↦ s * (θ p.1 + θ₀)) =
      (Matrix.diagonal fun p : κ ↦ s * θ p.1) + (s * θ₀) • (1 : Matrix κ κ ℝ) := by
    rw [← diag_add_smul_one_cdf]; congr 1; funext p; ring
  have hprod : (∏ i : ι, (θ i + θ₀) ^ ((n i : ℝ) / 2)) =
      (∏ i : ι, ((θ i + θ₀) / θ i) ^ ((n i : ℝ) / 2)) * ∏ i : ι, θ i ^ ((n i : ℝ) / 2) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.div_rpow (hθs i).le (hθ i).le]; field_simp [(Real.rpow_pos_of_pos (hθ i) _).ne']
  have hexp2 : Real.exp (-∑ i : ι, γ i ^ 2 / (4 * (θ i + θ₀))) =
      Real.exp (∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) *
        Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) := by
    rw [← Real.exp_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by
      field_simp [(hθ i).ne', (hθs i).ne']; ring)
  rw [hmat, fisherBinghamConst_add_smul_one, hprod, hexp2]
  have hexp_c : Real.exp (θ₀ * s) * Real.exp (-(s * θ₀)) = 1 := by
    rw [← Real.exp_add, show θ₀ * s + -(s * θ₀) = 0 by ring, Real.exp_zero]
  set p : ℝ := (∑ i : ι, (n i : ℝ)) / 2 - 1
  set FB := fisherBinghamConst (Matrix.diagonal fun q : κ ↦ s * θ q.1)
    (WithLp.toLp 2 fun q : κ ↦ Real.sqrt s * γ q.1 / Real.sqrt (n q.1))
  rw [show Real.exp (θ₀ * s) * (Real.pi ^ (-((∑ i : ι, (n i : ℝ)) / 2)) / 2 *
      ((∏ i : ι, ((θ i + θ₀) / θ i) ^ ((n i : ℝ) / 2)) * ∏ i : ι, θ i ^ ((n i : ℝ) / 2)) *
      (Real.exp (∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) *
        Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i))) * s ^ p * (Real.exp (-(s * θ₀)) * FB)) =
      (Real.exp (θ₀ * s) * Real.exp (-(s * θ₀))) *
        ((∏ i : ι, ((θ i + θ₀) / θ i) ^ ((n i : ℝ) / 2)) *
          Real.exp (∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) *
          (Real.pi ^ (-((∑ i : ι, (n i : ℝ)) / 2)) / 2 * (∏ i : ι, θ i ^ ((n i : ℝ) / 2)) *
            Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) * s ^ p * FB)) by ring, hexp_c, one_mul]

private lemma integrableOn_exp_mul_of_integrable {θ₀ R : ℝ} (hθ₀ : 0 < θ₀)
    {g : ℝ → ℝ} (hg : Integrable g) (hg_nn : ∀ s, 0 ≤ g s) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (θ₀ * s) * g s) (Icc 0 R) := by
  refine (hg.const_mul (Real.exp (θ₀ * R))).integrableOn.mono'
    (((Real.continuous_exp.comp (continuous_const_mul θ₀)).aestronglyMeasurable.restrict).mul
      hg.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn s))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hθ₀.le))
    (hg_nn s)

private lemma conv_expMeasure_withDensity_eq {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g) (hg_nn : ∀ s, 0 ≤ g s)
    (hg_zero : ∀ s ≤ 0, g s = 0) :
    expMeasure θ₀ ∗ (volume.withDensity fun s ↦ ENNReal.ofReal (g s)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (if 0 < z then
        θ₀ * Real.exp (-θ₀ * z) * ∫ s in Ioc (0 : ℝ) z, Real.exp (θ₀ * s) * g s else 0) := by
  let μ : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (g s)
  have : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have : IsProbabilityMeasure (expMeasure θ₀) := isProbabilityMeasure_expMeasure hθ₀
  ext B hB
  rw [Measure.conv, Measure.map_apply (by fun_prop) hB, withDensity_apply _ hB,
    ← lintegral_indicator hB, ← lintegral_indicator_one (hB.preimage measurable_add)]
  have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦
      ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' B).indicator (1 : ℝ × ℝ → ℝ≥0∞) p)
      ((expMeasure θ₀).prod μ) :=
    (measurable_const.indicator (hB.preimage measurable_add)).aemeasurable
  change (∫⁻ p : ℝ × ℝ, ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' B).indicator 1 p
      ∂((expMeasure θ₀).prod μ)) = _
  rw [lintegral_prod _ hm1, lintegral_lintegral_swap hm1]
  have hμ_eq : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      (∫⁻ s : ℝ, φ s ∂μ) = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s) * φ s := fun φ hφ ↦ by
    change ∫⁻ s : ℝ, φ s ∂(volume.withDensity fun s ↦ ENNReal.ofReal (g s)) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hg_meas.ennreal_ofReal.aemeasurable
        hφ.aemeasurable, ← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (by simp),
      (setLIntegral_eq_zero_iff' measurableSet_Iic
        (hg_meas.ennreal_ofReal.mul hφ).aemeasurable.restrict).mpr
        (Filter.Eventually.of_forall fun s hs ↦ by simp [hg_zero s hs]), zero_add]; rfl
  have hexp_eq : ∀ s : ℝ, (∫⁻ t : ℝ, B.indicator (fun _ ↦ 1) (t + s) ∂(expMeasure θ₀)) =
      ∫⁻ z in Ioi s, ENNReal.ofReal (θ₀ * Real.exp (-θ₀ * (z - s))) *
        B.indicator (fun _ ↦ 1) z := fun s ↦ by
    have hm_exp : AEMeasurable (exponentialPDF θ₀) volume := by
      rw [show exponentialPDF θ₀ = fun t : ℝ ↦
          if 0 ≤ t then ENNReal.ofReal (θ₀ * Real.exp (-(θ₀ * t))) else 0 from
        funext fun t ↦ by rw [ProbabilityTheory.exponentialPDF_eq]; split_ifs <;> simp]
      exact (Measurable.ite measurableSet_Ici (Measurable.ennreal_ofReal (by fun_prop))
        measurable_const).aemeasurable
    change (∫⁻ t : ℝ, (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ∘ (· + s)) t ∂(expMeasure θ₀)) = _
    rw [TauCeti.Probability.expMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul₀
      hm_exp ((measurable_const.indicator hB).comp (measurable_add_const s)).aemeasurable]
    let ψ : ℝ → ℝ≥0∞ := (Ioi s).indicator fun z : ℝ ↦
      ENNReal.ofReal (θ₀ * Real.exp (-θ₀ * (z - s))) * B.indicator (fun _ ↦ 1) z
    have hψ : Measurable ψ := ((Measurable.ennreal_ofReal (by fun_prop)).mul
      (measurable_const.indicator hB)).indicator measurableSet_Ioi
    have hrew : (fun t : ℝ ↦ exponentialPDF θ₀ t * B.indicator (fun _ ↦ 1) (t + s)) =ᵐ[volume]
        fun t : ℝ ↦ ψ (t + s) := by
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ 0)] with t ht0
      rw [ProbabilityTheory.exponentialPDF_eq]
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · simp [ψ, not_le.mpr ht, show t + s ∉ Ioi s by simpa [mem_Ioi] using ht.le]
      · simp [ψ, ht.le, show t + s ∈ Ioi s by simpa [mem_Ioi] using ht]
    change ∫⁻ t : ℝ, exponentialPDF θ₀ t * B.indicator (fun _ ↦ 1) (t + s) = _
    rw [lintegral_congr_ae hrew,
      (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) s).lintegral_comp hψ,
      lintegral_indicator measurableSet_Ioi]
  have hmeas_in : Measurable fun s : ℝ ↦
      ∫⁻ t : ℝ, B.indicator (fun _ ↦ 1) (t + s) ∂(expMeasure θ₀) :=
    Measurable.lintegral_prod_right
      ((measurable_const.indicator hB).comp (measurable_snd.add measurable_fst))
  change (∫⁻ s : ℝ, ∫⁻ t : ℝ, B.indicator (fun _ ↦ 1) (t + s) ∂(expMeasure θ₀) ∂μ) = _
  rw [hμ_eq _ hmeas_in]; simp_rw [hexp_eq]
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun s z ↦ if 0 < s ∧ s < z then
    ENNReal.ofReal (g s) * ENNReal.ofReal (θ₀ * Real.exp (-θ₀ * (z - s))) *
      B.indicator (fun _ ↦ 1) z else 0
  have hm_Φ : Measurable (Function.uncurry Φ) := Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd))
    (((hg_meas.comp measurable_fst).ennreal_ofReal.mul
      (Measurable.ennreal_ofReal (by fun_prop))).mul
      ((measurable_one.indicator hB).comp measurable_snd)) measurable_const
  have hL : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s) * ∫⁻ z in Ioi s,
      ENNReal.ofReal (θ₀ * Real.exp (-θ₀ * (z - s))) * B.indicator (fun _ ↦ 1) z) =
      ∫⁻ s : ℝ, ∫⁻ z : ℝ, Φ s z := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hs), ← lintegral_const_mul _ (by fun_prop),
        ← lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        by_cases hsz : s < z <;> simp [Φ, hs, hsz, mul_assoc])
    · simp [Φ, hs]
  rw [hL, lintegral_lintegral_swap hm_Φ.aemeasurable]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
  by_cases hz : 0 < z
  · have hz_eq : (∫⁻ s : ℝ, Φ s z) = B.indicator (fun _ ↦ 1) z *
        (ENNReal.ofReal (θ₀ * Real.exp (-θ₀ * z)) *
          ∫⁻ s in Ioo (0 : ℝ) z, ENNReal.ofReal (Real.exp (θ₀ * s) * g s)) := by
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      by_cases hsz : 0 < s ∧ s < z
      · simp only [Φ, hsz, and_self, ↓reduceIte, Set.indicator_of_mem (mem_Ioo.mpr hsz)]
        rw [← ENNReal.ofReal_mul (hg_nn s), show g s * (θ₀ * Real.exp (-θ₀ * (z - s))) =
            θ₀ * Real.exp (-θ₀ * z) * (Real.exp (θ₀ * s) * g s) from by
            rw [show -θ₀ * (z - s) = -θ₀ * z + θ₀ * s by ring, Real.exp_add]; ring,
          ENNReal.ofReal_mul (by positivity)]; ring
      · simp [Φ, hsz]
    rw [hz_eq, MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_mul_of_integrable hθ₀ hg_int hg_nn).mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (hg_nn s)),
      ← ENNReal.ofReal_mul (by positivity)]
    by_cases hzB : z ∈ B <;> simp [hz, hzB]
  · by_cases hzB : z ∈ B <;>
      simp [Φ, show ∀ s, ¬(0 < s ∧ s < z) from fun s h ↦ hz (lt_trans h.1 h.2), hz, hzB]

/-- **Equation (3) (`eqn:pdf:cdf`)**: exact identity expressing the cumulative distribution
function `P(X ≤ x)` for any `x > 0` and arbitrary auxiliary parameter `θ₀ > 0` in terms of the
augmented PDF on `Fin 1 ⊕ ι` (`Univariate_integral_reduced.tex:346-351, 1653-1691`). -/
theorem chiSquaredLinCombMeasure_Iic_eq_pdf {ι : Type*} [Fintype ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {θ₀ x : ℝ} (hθ₀ : 0 < θ₀) (hx : 0 < x) :
    (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩)
        (Iic x)).toReal =
      chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ) (cdfAugDeg n) (cdfAugGamma γ) x *
        (Real.exp (x * θ₀) / θ₀) *
        (∏ i : ι, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2)) *
        Real.exp (-∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) := by
  classical
  let lι : ι → ℝ≥0 :=
    fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩
  have hθs : ∀ i : ι, 0 < θ i + θ₀ := fun i ↦ add_pos (hθ i) hθ₀
  have hθ' : ∀ k : Fin 1 ⊕ ι, 0 < cdfAugTheta θ₀ θ k := Sum.rec (fun _ ↦ hθ₀) hθs
  have hn' : ∀ k : Fin 1 ⊕ ι, 0 < cdfAugDeg n k :=
    Sum.rec (fun _ ↦ by simp [cdfAugDeg_def]) hn
  let l₂ : ι → ℝ≥0 := fun i ↦
    ⟨γ i ^ 2 / (2 * (θ i + θ₀)), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθs i)).le⟩
  let l' : Fin 1 ⊕ ι → ℝ≥0 := fun k ↦ ⟨(cdfAugGamma γ k) ^ 2 / (2 * cdfAugTheta θ₀ θ k),
    div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ' k)).le⟩
  have hconv_meas : chiSquaredLinCombMeasure (cdfAugTheta θ₀ θ) (fun k ↦ (cdfAugDeg n k : ℝ)) l' =
      expMeasure θ₀ ∗ chiSquaredLinCombMeasure (fun i ↦ θ i + θ₀) (fun i ↦ (n i : ℝ)) l₂ := by
    have hcd : (fun k : Fin 1 ⊕ ι ↦ (cdfAugDeg n k : ℝ)) = Sum.elim ![2] (fun i ↦ (n i : ℝ)) :=
      funext fun k ↦ match k with
        | Sum.inl a => by fin_cases a; simp [cdfAugDeg_def]
        | Sum.inr i => by simp [cdfAugDeg_def]
    have hl' : l' = Sum.elim (0 : Fin 1 → ℝ≥0) l₂ := funext fun k ↦ match k with
      | Sum.inl _ => Subtype.ext (by simp [l', cdfAugGamma_def])
      | Sum.inr i => Subtype.ext (by dsimp [l', l₂]; rw [cdfAugGamma_def, cdfAugTheta_def]; rfl)
    rw [cdfAugTheta_def, hcd, hl', chiSquaredLinCombMeasure_sum_elim (fun _ : Fin 1 ↦ hθ₀)
      (fun i ↦ by fin_cases i; norm_num) (0 : Fin 1 → ℝ≥0) hθs
      (fun i ↦ Nat.cast_nonneg _) l₂, chiSquaredLinCombMeasure_fin_one_two_zero hθ₀]
  change (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ)) lι (Iic x)).toReal = _
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hdirac : ∀ (θ' : ι → ℝ) (l' : ι → ℝ≥0),
        chiSquaredLinCombMeasure θ' (fun i ↦ (n i : ℝ)) l' = Measure.dirac 0 := fun θ' l' ↦ by
      have : ∀ i : ι,
          IsProbabilityMeasure (scaledNoncentralChiSqMeasure (2 * θ' i)⁻¹ (n i : ℝ) (l' i)) :=
        fun i ↦ isProbabilityMeasure_scaledNoncentralChiSqMeasure _ (Nat.cast_nonneg _) _
      rw [chiSquaredLinCombMeasure_def,
        show (fun x : ι → ℝ ↦ ∑ i : ι, x i) = fun _ ↦ (0 : ℝ) from
          funext fun _ ↦ Finset.sum_eq_zero fun i _ ↦ (IsEmpty.false i).elim,
        Measure.map_const, measure_univ, one_smul]
    rw [hdirac θ lι, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (mem_Iic.mpr hx.le)]
    simp only [Pi.one_apply, ENNReal.toReal_one, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.sum_empty, neg_zero, Real.exp_zero, mul_one]
    rw [hdirac _ l₂, chiSquaredLinCombMeasure_eq_withDensity hθ' hn' (cdfAugGamma γ)] at hconv_meas
    have hconv0 : expMeasure θ₀ ∗ Measure.dirac (0 : ℝ) = volume.withDensity fun z ↦
        ENNReal.ofReal (if 0 < z then θ₀ * Real.exp (-θ₀ * z) else 0) := by
      have h1 : expMeasure θ₀ ∗ Measure.dirac (0 : ℝ) = expMeasure θ₀ := by
        ext B hB
        rw [Measure.conv, Measure.map_apply (by fun_prop) hB, ← lintegral_indicator_one
          (hB.preimage measurable_add), lintegral_prod _
            (measurable_one.indicator (hB.preimage measurable_add)).aemeasurable]
        simp [Set.indicator, ← lintegral_indicator_one hB]
      rw [h1, TauCeti.Probability.expMeasure_eq_withDensity]; refine withDensity_congr_ae ?_
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ z : ℝ ∂volume, z ≠ 0)] with z hz0
      rw [ProbabilityTheory.exponentialPDF_eq]
      rcases lt_or_gt_of_ne hz0 with hz | hz <;> simp [hz, hz.le, mul_comm, hz.not_gt, not_le.mpr]
    rw [hconv0] at hconv_meas
    have hpdf_eq := eqOn_Ioi_zero_of_withDensity_eq
      (continuousOn_chiSquaredLinCombPDFReal_Ioi _ _ _)
      (ContinuousOn.congr (f := fun z : ℝ ↦ θ₀ * Real.exp (-θ₀ * z)) (by fun_prop)
        fun z hz ↦ by simp only [mem_Ioi.mp hz, ↓reduceIte])
      (fun z _ ↦ chiSquaredLinCombPDFReal_nonneg _ _ _ z)
      (fun z hz ↦ by simp only [mem_Ioi.mp hz, ↓reduceIte]; positivity) hconv_meas x hx
    simp only [hx, ↓reduceIte] at hpdf_eq
    rw [hpdf_eq]; field_simp [hθ₀.ne']
    rw [← Real.exp_add, show -(θ₀ * x) + θ₀ * x = 0 by ring, Real.exp_zero]
  · let g : ℝ → ℝ := chiSquaredLinCombPDFReal (fun i ↦ θ i + θ₀) n γ
    let h_kern : ℝ → ℝ := fun z ↦
      if 0 < z then θ₀ * Real.exp (-θ₀ * z) * ∫ s in Ioc (0 : ℝ) z, Real.exp (θ₀ * s) * g s else 0
    have hg_meas : Measurable g := measurable_chiSquaredLinCombPDFReal _ _ _
    have hg_nn : ∀ s, 0 ≤ g s := chiSquaredLinCombPDFReal_nonneg _ _ _
    have hg_int : Integrable g :=
      have : IsProbabilityMeasure
          (chiSquaredLinCombMeasure (fun i ↦ θ i + θ₀) (fun i ↦ (n i : ℝ)) l₂) :=
        isProbabilityMeasure_chiSquaredLinCombMeasure _ (fun i ↦ Nat.cast_nonneg _) _
      TauCeti.Probability.integrable_of_eq_withDensity
        (chiSquaredLinCombMeasure_eq_withDensity hθs hn γ) hg_meas.aemeasurable
        (Filter.Eventually.of_forall hg_nn)
    rw [chiSquaredLinCombMeasure_eq_withDensity hθ' hn' (cdfAugGamma γ),
      chiSquaredLinCombMeasure_eq_withDensity hθs hn γ,
      conv_expMeasure_withDensity_eq hθ₀ hg_meas hg_int hg_nn
        (fun s hs ↦ chiSquaredLinCombPDFReal_of_nonpos _ _ _ hs)] at hconv_meas
    have hcont_kern : ContinuousOn h_kern (Ioi 0) := ContinuousOn.congr (f := fun z : ℝ ↦
        θ₀ * Real.exp (-θ₀ * z) * ∫ s in Ioc (0 : ℝ) z, Real.exp (θ₀ * s) * g s)
      (fun z₀ hz₀ ↦ ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const_mul (-θ₀)))).continuousWithinAt).mul
        ((intervalIntegral.continuousOn_primitive (integrableOn_exp_mul_of_integrable hθ₀ hg_int
          hg_nn (R := z₀ + 1))).continuousAt (mem_nhds_iff.mpr ⟨Ioo 0 (z₀ + 1),
            Ioo_subset_Icc_self, isOpen_Ioo, mem_Ioi.mp hz₀, by linarith⟩)).continuousWithinAt)
      fun z hz ↦ by simp only [h_kern, mem_Ioi.mp hz, ↓reduceIte]
    have hpdf_eq := eqOn_Ioi_zero_of_withDensity_eq
      (continuousOn_chiSquaredLinCombPDFReal_Ioi _ _ _) hcont_kern
      (fun z _ ↦ chiSquaredLinCombPDFReal_nonneg _ _ _ z) (fun z hz ↦ by
        simp only [h_kern, mem_Ioi.mp hz, ↓reduceIte]
        exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (hg_nn s))) hconv_meas x hx
    simp only [h_kern, hx, ↓reduceIte] at hpdf_eq
    have hcongr_shift : ∫ s in Ioc (0 : ℝ) x, Real.exp (θ₀ * s) * g s =
        ((∏ i : ι, ((θ i + θ₀) / θ i) ^ ((n i : ℝ) / 2)) *
          Real.exp (∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀)))) *
          ∫ s in Ioc (0 : ℝ) x, chiSquaredLinCombPDFReal θ n γ s := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc
        fun s hs ↦ chiSquaredLinCombPDFReal_shift_theta hθ hn γ hθ₀ hs.1
    have hcdf_int : (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ)) lι (Iic x)).toReal =
        ∫ s in Ioc (0 : ℝ) x, chiSquaredLinCombPDFReal θ n γ s := by
      have : IsProbabilityMeasure (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ)) lι) :=
        isProbabilityMeasure_chiSquaredLinCombMeasure _ (fun i ↦ Nat.cast_nonneg _) _
      have hint_f := TauCeti.Probability.integrable_of_eq_withDensity
        (chiSquaredLinCombMeasure_eq_withDensity hθ hn γ)
        (measurable_chiSquaredLinCombPDFReal θ n γ).aemeasurable
        (Filter.Eventually.of_forall (chiSquaredLinCombPDFReal_nonneg θ n γ))
      rw [chiSquaredLinCombMeasure_eq_withDensity hθ hn γ, withDensity_apply _ measurableSet_Iic,
        ← Iic_union_Ioc_eq_Iic hx.le,
        lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl),
        (setLIntegral_eq_zero_iff' measurableSet_Iic
          (measurable_chiSquaredLinCombPDFReal θ n γ).ennreal_ofReal.aemeasurable.restrict).mpr
          (Filter.Eventually.of_forall fun s hs ↦ by
            simp [chiSquaredLinCombPDFReal_of_nonpos _ _ _ hs]),
        zero_add, ← ofReal_integral_eq_lintegral_ofReal hint_f.integrableOn
          (Filter.Eventually.of_forall (chiSquaredLinCombPDFReal_nonneg _ _ _)),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
          chiSquaredLinCombPDFReal_nonneg _ _ _ s)]
    have hprod_inv : (∏ i : ι, ((θ i + θ₀) / θ i) ^ ((n i : ℝ) / 2)) *
        (∏ i : ι, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2)) = 1 := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← Real.mul_rpow (div_pos (hθs i) (hθ i)).le (div_pos (hθ i) (hθs i)).le,
        div_mul_div_cancel₀ (hθ i).ne', div_self (hθs i).ne', Real.one_rpow]
    rw [hpdf_eq, hcongr_shift, hcdf_int]
    have h_exp : Real.exp (-θ₀ * x) * Real.exp (x * θ₀) = 1 := by
      rw [← Real.exp_add, show -θ₀ * x + x * θ₀ = 0 by ring, Real.exp_zero]
    have h_exp2 : Real.exp (∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) *
        Real.exp (-∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    set I_x := ∫ s in Ioc (0 : ℝ) x, chiSquaredLinCombPDFReal θ n γ s
    rw [show θ₀ * Real.exp (-θ₀ * x) * ((∏ i : ι, ((θ i + θ₀) / θ i) ^ ((n i : ℝ) / 2)) *
          Real.exp (∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) * I_x) *
        (Real.exp (x * θ₀) / θ₀) * (∏ i : ι, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2)) *
        Real.exp (-∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) =
        (θ₀ * θ₀⁻¹) * (Real.exp (-θ₀ * x) * Real.exp (x * θ₀)) *
          ((∏ i : ι, ((θ i + θ₀) / θ i) ^ ((n i : ℝ) / 2)) *
            ∏ i : ι, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2)) *
          (Real.exp (∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) *
            Real.exp (-∑ i : ι, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀)))) * I_x by ring,
      mul_inv_cancel₀ hθ₀.ne', h_exp, hprod_inv, h_exp2]; ring

end Papers.arxiv_2305_07434
