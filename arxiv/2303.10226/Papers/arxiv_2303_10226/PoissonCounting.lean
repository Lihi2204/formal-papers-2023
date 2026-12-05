module

/- Source paper attribution (adapted work):
   Adapted from: Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, and Milan Stehlík,
   "Mixed Poisson process with Stacy mixing variable - Working version",
   arXiv:2303.10226 (v1), https://arxiv.org/abs/2303.10226.
   Copyright (c) 2023 Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, Milan Stehlík,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0, Sec. 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Measurability
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Exponential Rate Kernels and Homogeneous Poisson Counting Processes

Measure-theoretic Markov kernels and homogeneous Poisson counting-process infrastructure underlying
Jordanova, Savov, Tchorbadjieff, and Stehlík (`arXiv:2303.10226v1`, Sections 2 and 3):

1. **Exponential and multivariate i.i.d. exponential rate kernels**: `expRateKernel`,
   `iidExpRateKernel`, joint and marginal Lebesgue mixture densities, quotient `HasCondDistrib`
   representations, conditional real-power moments and divergence, `condExp`, coordinate marginals,
   and coordinate sum pushforwards to Gamma laws.
2. **Deterministic time-changes and homogeneous Poisson processes**: `IsTimeChangeFunction`,
   `IsHomogeneousPoissonProcess`, path-law uniqueness, and `renewalCountNat` instantiation.
3. **Counting-process arrival and inter-arrival times**: `countingArrival`, `countingInterArrival`,
   pathwise Galois inversion and telescoping sums, measurability via nonnegative rationals, and
   conditional `iidExpRateKernel` inter-arrival law under random rate scaling.
4. **Conditional Poisson process path and sequence kernels**: `poissonProcessPathKernel`,
   `iidPoissonProcessSeqKernel`, and finite superposition.

## Main declarations

* `Papers.arxiv_2303_10226.expRateKernel`, `Papers.arxiv_2303_10226.iidExpRateKernel`
* `Papers.arxiv_2303_10226.map_swap_compProd_expRateKernel`,
  `Papers.arxiv_2303_10226.snd_compProd_expRateKernel`,
  `Papers.arxiv_2303_10226.snd_compProd_iidExpRateKernel`
* `Papers.arxiv_2303_10226.hasCondDistrib_div_expRateKernel`,
  `Papers.arxiv_2303_10226.hasCondDistrib_div_iidExpRateKernel`
* `Papers.arxiv_2303_10226.integral_rpow_expRateKernel`,
  `Papers.arxiv_2303_10226.lintegral_rpow_expRateKernel_eq_top`,
  `Papers.arxiv_2303_10226.condExp_expRateKernel`
* `Papers.arxiv_2303_10226.IsTimeChangeFunction`,
  `Papers.arxiv_2303_10226.IsHomogeneousPoissonProcess`,
  `Papers.arxiv_2303_10226.isHomogeneousPoissonProcess_renewalCountNat`
* `Papers.arxiv_2303_10226.countingArrival`, `Papers.arxiv_2303_10226.countingInterArrival`,
  `Papers.arxiv_2303_10226.hasCondDistrib_countingInterArrival_iidExpRateKernel`
* `Papers.arxiv_2303_10226.poissonProcessPathKernel`,
  `Papers.arxiv_2303_10226.iidPoissonProcessSeqKernel`,
  `Papers.arxiv_2303_10226.map_sum_iidPoissonProcessSeqKernel`

## Source correspondence

* `arXiv_2023.tex`, Section 2 (Theorems 1–2) and Section 3
  (`\label{Def:6}`, Theorems 3–4).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_10226

open ProbabilityTheory

/-! ### 1. Exponential and Multivariate i.i.d. Exponential Rate Kernels -/

/-- Markov kernel on `ℝ` sending `x > 0` to `expMeasure x` and `x ≤ 0` to `Measure.dirac 0`. -/
def expRateKernel : Kernel ℝ ℝ where
  toFun x := if 0 < x then expMeasure x else Measure.dirac 0
  measurable' := Measurable.ite measurableSet_Ioi
    TauCeti.Probability.measurable_expMeasure measurable_const

theorem expRateKernel_def (x : ℝ) :
    expRateKernel x = if 0 < x then expMeasure x else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem expRateKernel_of_pos {x : ℝ} (hx : 0 < x) : expRateKernel x = expMeasure x := by
  rw [expRateKernel_def, ite_eq_left hx]

@[simp, grind =]
theorem expRateKernel_of_nonpos {x : ℝ} (hx : x ≤ 0) : expRateKernel x = Measure.dirac 0 := by
  rw [expRateKernel_def, ite_eq_right (not_lt.mpr hx)]

/-- `expRateKernel` is a Markov kernel. -/
instance instIsMarkovKernelExpRateKernel : IsMarkovKernel expRateKernel :=
  ⟨fun x ↦ by
    by_cases hx : 0 < x
    · rw [expRateKernel_of_pos hx]; exact isProbabilityMeasure_expMeasure hx
    · rw [expRateKernel_of_nonpos (not_lt.mp hx)]; infer_instance⟩

private lemma pow_mul_exp_neg_mul_le (k : ℕ) {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    x ^ k * Real.exp (-(x * s)) ≤ ((k : ℝ) / s) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul, Real.exp_le_one_iff, Right.neg_nonpos_iff]
    exact mul_nonneg hx.le hs.le
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hpow : (x * s / k) ^ k ≤ Real.exp (x * s) :=
      (pow_le_pow_left₀ (by positivity)
        ((lt_add_one _).le.trans (Real.add_one_le_exp _)) k).trans_eq
        ((Real.exp_nat_mul (x * s / k) k).symm.trans (by rw [mul_div_cancel₀ _ hk_pos.ne']))
    have hmul : (x * s / k) ^ k * Real.exp (-(x * s)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    rw [show x ^ k * Real.exp (-(x * s)) =
        ((k : ℝ) / s) ^ k * ((x * s / k) ^ k * Real.exp (-(x * s))) by
      rw [← mul_assoc, ← mul_pow]; congr 1; field_simp [hs.ne', hk_pos.ne']]
    exact mul_le_of_le_one_right (by positivity) hmul

/-- Weighted exponential integrability on `(0, ∞)` for an integrable nonnegative mixing density. -/
theorem integrableOn_pow_mul_exp_neg_mul {f : ℝ → ℝ} (hf : Integrable f volume)
    (hf_nonneg : 0 ≤ f) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x ↦ x ^ k * Real.exp (-(x * s)) * f x) (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ x ^ k * Real.exp (-(x * s)) * f x)
      (volume.restrict (Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable (fun _ _ ↦ ((continuous_pow k).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)).continuousWithinAt)
      measurableSet_Ioi).mul hf.aestronglyMeasurable.restrict
  refine (hf.integrableOn.const_mul (((k : ℝ) / s) ^ k)).mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ fun x (hx : 0 < x) ↦ by
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hx.le k) (Real.exp_pos _).le) (hf_nonneg x))]
    exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_mul_le k hs hx) (hf_nonneg x)

private abbrev jointExpMixDensity (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then p.2 * Real.exp (-(p.1 * p.2)) * f p.2 else 0)

private lemma measurable_jointExpMixDensity {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (jointExpMixDensity f) :=
  ENNReal.measurable_ofReal.comp (Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))
    ((measurable_snd.mul (measurable_fst.mul measurable_snd).neg.exp).mul (hf.comp measurable_snd))
    measurable_const)

/-- Joint Lebesgue density of `(μ ⊗ₘ expRateKernel).map Prod.swap` on `ℝ × ℝ` when `μ` has
nonnegative Lebesgue density `f` vanishing on `(-∞, 0]`. -/
theorem map_swap_compProd_expRateKernel {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity (ENNReal.ofReal ∘ f)) (hf : Measurable f)
    (hf_nonneg : 0 ≤ f) (hf_nonpos : ∀ x ≤ 0, f x = 0) :
    (μ ⊗ₘ expRateKernel).map Prod.swap = volume.withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then p.2 * Real.exp (-(p.1 * p.2)) * f p.2 else 0)) := by
  subst hμ
  have hg := measurable_jointExpMixDensity hf
  ext S hS
  rw [Measure.map_apply measurable_swap hS, Measure.compProd_apply (measurable_swap hS),
    lintegral_withDensity_eq_lintegral_mul₀ (ENNReal.measurable_ofReal.comp hf).aemeasurable
      (Kernel.measurable_kernel_prodMk_left (measurable_swap hS)).aemeasurable,
    withDensity_apply _ hS, ← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hg.indicator hS).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply]
  by_cases hx : 0 < x
  · rw [expRateKernel_of_pos hx, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ (measurable_prodMk_left (measurable_swap hS)),
      ← lintegral_indicator (measurable_prodMk_left (measurable_swap hS)),
      ← lintegral_const_mul _ ((show Measurable (exponentialPDF x) from
        (measurable_exponentialPDFReal x).ennreal_ofReal).indicator
        (measurable_prodMk_left (measurable_swap hS)))]
    have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]; simp_rw [Classical.not_not]; exact measure_singleton 0
    refine lintegral_congr_ae (h0.mono fun t ht0 ↦ ?_)
    by_cases htS : (t, x) ∈ S
    · simp only [indicator_of_mem (show t ∈ Prod.mk x ⁻¹' (Prod.swap ⁻¹' S) from htS),
        indicator_of_mem htS, Function.comp_apply, jointExpMixDensity, exponentialPDF_eq]
      by_cases ht : 0 < t
      · rw [ite_eq_left ht.le, ite_eq_left ⟨ht, hx⟩, ← ENNReal.ofReal_mul (hf_nonneg x),
          mul_comm x t]
        ring_nf
      · simp [ht, show ¬ 0 ≤ t from fun hle ↦ ht (lt_of_le_of_ne hle ht0.symm)]
    · simp [indicator_of_notMem (show t ∉ Prod.mk x ⁻¹' (Prod.swap ⁻¹' S) from htS),
        indicator_of_notMem htS]
  · simp only [Function.comp_apply, hf_nonpos x (not_lt.mp hx), ENNReal.ofReal_zero, zero_mul]
    symm
    refine (lintegral_eq_zero_iff (hg.indicator hS |>.comp measurable_prodMk_right)).mpr
      (ae_of_all _ fun t ↦ ?_)
    by_cases htS : (t, x) ∈ S <;> simp [htS, jointExpMixDensity, hx]

/-- Marginal Lebesgue density of `(μ ⊗ₘ expRateKernel).snd` on `ℝ` for a finite mixing measure
with nonnegative Lebesgue density `f` vanishing on `(-∞, 0]`. -/
theorem snd_compProd_expRateKernel {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity (ENNReal.ofReal ∘ f)) (hf : Measurable f)
    (hf_nonneg : 0 ≤ f) (hf_nonpos : ∀ x ≤ 0, f x = 0) :
    (μ ⊗ₘ expRateKernel).snd = volume.withDensity (fun t : ℝ ↦
      ENNReal.ofReal (if 0 < t then ∫ x in Ioi 0, x * Real.exp (-(t * x)) * f x else 0)) := by
  have hf_int : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμ hf.aemeasurable (ae_of_all _ hf_nonneg)
  rw [show (μ ⊗ₘ expRateKernel).snd = ((μ ⊗ₘ expRateKernel).map Prod.swap).fst by
      rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl,
    map_swap_compProd_expRateKernel hμ hf hf_nonneg hf_nonpos]
  ext A hA
  rw [Measure.fst_apply hA, withDensity_apply _ (measurable_fst hA), withDensity_apply _ hA,
    ← lintegral_indicator (measurable_fst hA), Measure.volume_eq_prod,
    lintegral_prod _
      ((measurable_jointExpMixDensity hf).indicator (measurable_fst hA)).aemeasurable,
    ← lintegral_indicator hA]
  refine lintegral_congr fun t ↦ ?_
  by_cases htA : t ∈ A
  · simp only [indicator_of_mem htA]
    simp_rw [fun x : ℝ ↦
      indicator_of_mem (show (t, x) ∈ Prod.fst ⁻¹' A from htA) (jointExpMixDensity f)]
    by_cases ht : 0 < t
    · rw [ite_eq_left ht, show (∫⁻ x : ℝ, jointExpMixDensity f (t, x)) =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-(t * x)) * f x) by
        rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun x ↦ ?_
        by_cases hx : 0 < x <;> simp [jointExpMixDensity, ht, hx],
        ← ofReal_integral_eq_lintegral_ofReal]
      · exact (integrableOn_pow_mul_exp_neg_mul hf_int hf_nonneg 1 ht).congr_fun
          (fun x _ ↦ by simp [mul_comm]) measurableSet_Ioi
      · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
        exact ae_of_all _ fun x (hx : 0 < x) ↦
          mul_nonneg (mul_nonneg hx.le (Real.exp_pos _).le) (hf_nonneg x)
    · simp [jointExpMixDensity, ht]
  · simp [indicator_of_notMem htA, fun x : ℝ ↦
      indicator_of_notMem (show (t, x) ∉ Prod.fst ⁻¹' A from htA) (jointExpMixDensity f)]

/-- Integrability of `t ↦ t ^ z` under `expRateKernel x` for `0 < x`. -/
theorem integrable_rpow_expRateKernel_iff {x : ℝ} (hx : 0 < x) (z : ℝ) :
    Integrable (fun t : ℝ ↦ t ^ z) (expRateKernel x) ↔ -1 < z := by
  rw [expRateKernel_of_pos hx]; exact TauCeti.Probability.integrable_rpow_expMeasure_iff hx z

/-- Real-power moment of `expRateKernel x` for `0 < x` and `-1 < z`. -/
theorem integral_rpow_expRateKernel {x z : ℝ} (hx : 0 < x) (hz : -1 < z) :
    ∫ t, t ^ z ∂(expRateKernel x) = Real.Gamma (z + 1) * x ^ (-z) := by
  rw [expRateKernel_of_pos hx, TauCeti.Probability.integral_rpow_expMeasure hx hz,
    add_comm 1 z, div_eq_mul_inv, Real.rpow_neg hx.le]

/-- Divergence of `∫⁻ t, ENNReal.ofReal (t ^ z) ∂(expRateKernel x)` when `0 < x` and `z ≤ -1`. -/
theorem lintegral_rpow_expRateKernel_eq_top {x z : ℝ} (hx : 0 < x) (hz : z ≤ -1) :
    ∫⁻ t, ENNReal.ofReal (t ^ z) ∂(expRateKernel x) = ⊤ := by
  rw [expRateKernel_of_pos hx]
  have hnot : ¬ Integrable (fun t : ℝ ↦ t ^ z) (expMeasure x) := by
    rw [TauCeti.Probability.integrable_rpow_expMeasure_iff hx]; exact not_lt.mpr hz
  have hnn : 0 ≤ᵐ[expMeasure x] fun t : ℝ ↦ t ^ z :=
    (TauCeti.Probability.ae_pos_expMeasure x).mono fun _ ht ↦ Real.rpow_nonneg ht.le z
  by_contra hlt
  exact hnot ⟨(measurable_id.pow_const z).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr hlt)⟩

/-- Mean of `expRateKernel x` for `0 < x`. -/
theorem integral_id_expRateKernel {x : ℝ} (hx : 0 < x) : ∫ t, t ∂(expRateKernel x) = 1 / x := by
  rw [expRateKernel_of_pos hx, TauCeti.Probability.integral_id_expMeasure hx, one_div]

/-- Conditional expectation `𝔼[τ | ξ] = 1 / ξ` a.s. under `expRateKernel` when `0 < ξ` a.s. -/
theorem condExp_expRateKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {τ ξ : Ω → ℝ} (hξ : Measurable ξ) (hcond : HasCondDistrib τ ξ expRateKernel P)
    (hξ_pos : ∀ᵐ ω ∂P, 0 < ξ ω) (hτ_int : Integrable τ P) :
    P[τ | MeasurableSpace.comap ξ inferInstance] =ᵐ[P] fun ω ↦ 1 / ξ ω := by
  have hcd := ae_of_ae_map hξ.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd hξ.aemeasurable hcond.aemeasurable_snd hcond.map_eq)
  filter_upwards [condExp_ae_eq_integral_condDistrib' hξ hτ_int, hcd, hξ_pos] with ω h1 h2 hpos
  rw [h1, h2, integral_id_expRateKernel hpos]

/-- Multivariate Markov kernel sending `x > 0` to `Measure.pi (fun _ : Fin k ↦ expMeasure x)` and
`x ≤ 0` to `Measure.dirac 0`. -/
def iidExpRateKernel (k : ℕ) : Kernel ℝ (Fin k → ℝ) where
  toFun x := if 0 < x then Measure.pi (fun _ : Fin k ↦ expMeasure x) else Measure.dirac 0
  measurable' := by
    let p : ℝ → ProbabilityMeasure ℝ := fun x ↦ ⟨expRateKernel x, inferInstance⟩
    have hp : Measurable p := expRateKernel.measurable.subtype_mk
    rw [show (fun x : ℝ ↦
          if 0 < x then Measure.pi (fun _ : Fin k ↦ expMeasure x) else Measure.dirac 0) =
        fun x : ℝ ↦ if 0 < x then (ProbabilityMeasure.pi fun _ : Fin k ↦ p x).toMeasure
          else Measure.dirac 0 by
      funext x
      by_cases hx : 0 < x
      · rw [ite_eq_left hx, ite_eq_left hx, ProbabilityMeasure.toMeasure_pi]
        exact congrArg Measure.pi (funext fun _ ↦ (expRateKernel_of_pos hx).symm)
      · simp [hx]]
    exact Measurable.ite measurableSet_Ioi
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure (m := k) p hp)
      measurable_const

theorem iidExpRateKernel_def (k : ℕ) (x : ℝ) :
    iidExpRateKernel k x =
      if 0 < x then Measure.pi (fun _ : Fin k ↦ expMeasure x) else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem iidExpRateKernel_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iidExpRateKernel k x = Measure.pi (fun _ : Fin k ↦ expMeasure x) := by
  rw [iidExpRateKernel_def, ite_eq_left hx]

@[simp, grind =]
theorem iidExpRateKernel_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    iidExpRateKernel k x = Measure.dirac 0 := by
  rw [iidExpRateKernel_def, ite_eq_right (not_lt.mpr hx)]

/-- `iidExpRateKernel k` is a Markov kernel for every `k : ℕ`. -/
instance instIsMarkovKernelIidExpRateKernel (k : ℕ) : IsMarkovKernel (iidExpRateKernel k) :=
  ⟨fun x ↦ by
    by_cases hx : 0 < x
    · rw [iidExpRateKernel_of_pos k hx]; have := isProbabilityMeasure_expMeasure hx; infer_instance
    · rw [iidExpRateKernel_of_nonpos k (not_lt.mp hx)]; infer_instance⟩

private lemma pi_expMeasure_eq_withDensity (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Measure.pi (fun _ : Fin k ↦ expMeasure x) =
      (volume : Measure (Fin k → ℝ)).withDensity (fun t ↦
        ENNReal.ofReal (if ∀ i, 0 < t i then x ^ k * Real.exp (-(x * ∑ i, t i)) else 0)) := by
  rw [show Measure.pi (fun _ : Fin k ↦ expMeasure x) =
    (volume : Measure (Fin k → ℝ)).withDensity (fun t ↦ ∏ i : Fin k, exponentialPDF x (t i)) from
      TauCeti.Probability.pi_gammaMeasure_eq_withDensity (fun _ : Fin k ↦ 1) (fun _ : Fin k ↦ x)]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ t : Fin k → ℝ ∂volume, ∀ i : Fin k, t i ≠ 0 := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    rw [show {t : Fin k → ℝ | ¬ t i ≠ 0} =
        Set.pi Set.univ (fun j : Fin k ↦ if j = i then {(0 : ℝ)} else Set.univ) by
      ext t; simp only [mem_ofPred_eq, Classical.not_not, mem_univ_pi]
      exact ⟨fun h j ↦ by split_ifs with hji <;> simp [hji, h], fun h ↦ by simpa using h i⟩,
      volume_pi, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  filter_upwards [hne0] with t ht0
  by_cases ht : ∀ i, 0 < t i
  · rw [ite_eq_left ht, show (∏ i : Fin k, exponentialPDF x (t i)) =
        ∏ i : Fin k, ENNReal.ofReal (x * Real.exp (-(x * t i))) from
        Finset.prod_congr rfl fun i _ ↦ exponentialPDF_of_nonneg (ht i).le,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg hx.le (Real.exp_pos _).le)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2; rw [← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    simp_rw [neg_neg, ← Finset.mul_sum]
  · rw [ite_eq_right ht, ENNReal.ofReal_zero]; push Not at ht; obtain ⟨i, hi⟩ := ht
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (exponentialPDF_of_neg (lt_of_le_of_ne hi (ht0 i)))

/-- Joint Lebesgue density of `(μ ⊗ₘ iidExpRateKernel k).snd` on `Fin k → ℝ` (`0 < k`) when `μ` is
a finite measure with nonnegative Lebesgue density `f` vanishing on `(-∞, 0]`. -/
theorem snd_compProd_iidExpRateKernel {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    {k : ℕ} (hk : 0 < k) (hμ : μ = volume.withDensity (ENNReal.ofReal ∘ f))
    (hf : Measurable f) (hf_nonneg : 0 ≤ f) (hf_nonpos : ∀ x ≤ 0, f x = 0) :
    (μ ⊗ₘ iidExpRateKernel k).snd = volume.withDensity (fun t : Fin k → ℝ ↦
      ENNReal.ofReal (if ∀ i, 0 < t i then
        ∫ x in Ioi 0, x ^ k * Real.exp (-(x * ∑ i, t i)) * f x else 0)) := by
  have hf_int : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμ hf.aemeasurable (ae_of_all _ hf_nonneg)
  subst hμ
  have hp : MeasurableSet {t : Fin k → ℝ | ∀ i, 0 < t i} := by
    rw [show {t : Fin k → ℝ | ∀ i, 0 < t i} = ⋂ i : Fin k, {t | 0 < t i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  let G : ℝ → (Fin k → ℝ) → ℝ≥0∞ := fun x t ↦
    ENNReal.ofReal (if 0 < x ∧ ∀ i, 0 < t i then x ^ k * Real.exp (-(x * ∑ i, t i)) * f x else 0)
  have hG : Measurable (Function.uncurry G) := ENNReal.measurable_ofReal.comp (Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter (hp.preimage measurable_snd))
    (((measurable_fst.pow_const k).mul (measurable_fst.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).comp measurable_snd)).neg.exp).mul (hf.comp measurable_fst))
    measurable_const)
  ext A hA
  rw [Measure.snd_apply hA, Measure.compProd_apply (measurable_snd hA),
    lintegral_withDensity_eq_lintegral_mul₀ (ENNReal.measurable_ofReal.comp hf).aemeasurable
      (Kernel.measurable_kernel_prodMk_left (measurable_snd hA)).aemeasurable,
    withDensity_apply _ hA]
  have hlhs : (∫⁻ x : ℝ, (ENNReal.ofReal ∘ f * fun a ↦
        iidExpRateKernel k a (Prod.mk a ⁻¹' (Prod.snd ⁻¹' A))) x) =
      ∫⁻ x : ℝ, ∫⁻ t in A, G x t ∂volume ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    by_cases hx : 0 < x
    · have hm_in : Measurable (fun t : Fin k → ℝ ↦
          ENNReal.ofReal (if ∀ i, 0 < t i then x ^ k * Real.exp (-(x * ∑ i, t i)) else 0)) :=
        ENNReal.measurable_ofReal.comp (Measurable.ite hp
          (measurable_const.mul (measurable_const.mul
            (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).neg.exp) measurable_const)
      rw [show Prod.mk x ⁻¹' (Prod.snd ⁻¹' A) = A from rfl, iidExpRateKernel_of_pos k hx,
        pi_expMeasure_eq_withDensity k hx, withDensity_apply _ hA, ← lintegral_const_mul _ hm_in]
      refine setLIntegral_congr_fun hA fun t _ ↦ ?_
      simp only [Function.comp_apply, G, hx, true_and]
      split_ifs with ht
      · rw [← ENNReal.ofReal_mul (hf_nonneg x), mul_comm (f x)]
      · simp
    · simp [Function.comp_apply, hf_nonpos x (not_lt.mp hx), G, hx]
  rw [hlhs, lintegral_lintegral_swap hG.aemeasurable]
  refine setLIntegral_congr_fun hA fun t _ ↦ ?_
  by_cases ht : ∀ i, 0 < t i
  · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    have hsum_pos : 0 < ∑ i : Fin k, t i := Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty
    rw [ite_eq_left ht, show (∫⁻ x : ℝ, G x t) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ k * Real.exp (-(x * ∑ i, t i)) * f x) by
      rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun x ↦ ?_
      by_cases hx : 0 < x <;> simp [G, ht, hx],
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_pow_mul_exp_neg_mul hf_int hf_nonneg k hsum_pos)]
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x (hx : 0 < x) ↦
      mul_nonneg (mul_nonneg (pow_nonneg hx.le k) (Real.exp_pos _).le) (hf_nonneg x)
  · simp [G, ht]

/-- Each coordinate marginal of `iidExpRateKernel k` is `expRateKernel`. -/
@[simp]
theorem map_eval_iidExpRateKernel {k : ℕ} (i : Fin k) :
    (iidExpRateKernel k).map (fun v ↦ v i) = expRateKernel := by
  ext x : 1; rw [Kernel.map_apply _ (measurable_pi_apply i)]
  by_cases hx : 0 < x
  · rw [iidExpRateKernel_of_pos k hx, expRateKernel_of_pos hx]
    have := isProbabilityMeasure_expMeasure hx
    exact (measurePreserving_eval (fun _ : Fin k ↦ expMeasure x) i).map_eq
  · rw [iidExpRateKernel_of_nonpos k (not_lt.mp hx), expRateKernel_of_nonpos (not_lt.mp hx)]
    simp [measurable_pi_apply i]

/-- Sum pushforward of `iidExpRateKernel n x` (`0 < n`, `0 < x`) is `gammaMeasure n x`. -/
theorem map_sum_iidExpRateKernel {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    (iidExpRateKernel n x).map (fun v ↦ ∑ i : Fin n, v i) = gammaMeasure n x := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [iidExpRateKernel_of_pos n hx]
  simpa [expMeasure] using
    TauCeti.Probability.map_sum_pi_gammaMeasure (ι := Fin n) (a := fun _ ↦ 1) (fun _ ↦ one_pos) hx

/-- Multivariate quotient representation: if `η : Fin k → Ω → ℝ` consists of independent
`expMeasure 1` variables and `ω ↦ (fun i ↦ η i ω)` is independent of an almost-surely positive
variable `ξ`, then `ω ↦ (fun i ↦ η i ω / ξ ω)` given `ξ` has law `iidExpRateKernel k`. -/
theorem hasCondDistrib_div_iidExpRateKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {η : Fin k → Ω → ℝ} {ξ : Ω → ℝ} (hindep : iIndepFun η P)
    (hlaw : ∀ i, HasLaw (η i) (expMeasure 1) P)
    (hind_ξ : IndepFun (fun ω i ↦ η i ω) ξ P)
    (hξ_pos : ∀ᵐ ω ∂P, 0 < ξ ω) (hξ : AEMeasurable ξ P) :
    HasCondDistrib (fun ω i ↦ η i ω / ξ ω) ξ (iidExpRateKernel k) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hη_ae : AEMeasurable (fun ω i ↦ η i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hprod : P.map (fun ω ↦ (ξ ω, fun i ↦ η i ω)) =
      (P.map ξ).prod (Measure.pi (fun _ : Fin k ↦ expMeasure 1)) := by
    rw [hind_ξ.symm.map_prod_eq_prod_map_map hξ hη_ae,
      (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hlaw i).aemeasurable)).mp hindep]
    exact congrArg ((P.map ξ).prod ∘ Measure.pi) (funext fun i ↦ (hlaw i).map_eq)
  let Φ : ℝ × (Fin k → ℝ) → ℝ × (Fin k → ℝ) := fun p ↦ (p.1, fun i ↦ p.2 i / p.1)
  have hΦ : Measurable Φ := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_snd).div measurable_fst)
  refine ⟨hξ.prodMk (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable.div hξ), ?_⟩
  rw [show P.map (fun ω ↦ (ξ ω, fun i ↦ η i ω / ξ ω)) =
      ((P.map ξ).prod (Measure.pi (fun _ : Fin k ↦ expMeasure 1))).map Φ by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hξ.prodMk hη_ae)]; rfl]
  ext s hs
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ).mpr ‹_›
  rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs), Measure.compProd_apply hs]
  refine lintegral_congr_ae (((ae_map_iff hξ measurableSet_Ioi).mpr hξ_pos).mono fun x hx ↦ ?_)
  dsimp only; rw [iidExpRateKernel_of_pos k hx]
  have hscale_coord : (expMeasure 1).map (fun y ↦ y / x) = expMeasure x := by
    rw [show (fun y : ℝ ↦ y / x) = (x⁻¹ * ·) by ext y; ring,
      TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hx), div_inv_eq_mul, one_mul]
  have : IsProbabilityMeasure ((expMeasure 1).map (fun y ↦ y / x)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_div_const x).aemeasurable).mpr inferInstance
  have hscale_pi : (Measure.pi (fun _ : Fin k ↦ expMeasure 1)).map (fun v i ↦ v i / x) =
      Measure.pi (fun _ : Fin k ↦ expMeasure x) := by
    rw [Measure.pi_map_pi (f := fun _ y ↦ y / x) (fun _ ↦ (measurable_div_const x).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦ hscale_coord)
  have hm_div : Measurable (fun (v : Fin k → ℝ) (i : Fin k) ↦ v i / x) := by fun_prop
  rw [← hscale_pi, Measure.map_apply hm_div (measurable_prodMk_left hs)]; rfl

/-- Conditional exponential representation of a scalar quotient `η / ξ` given `ξ`. -/
theorem hasCondDistrib_div_expRateKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η ξ : Ω → ℝ} (hη : HasLaw η (expMeasure 1) P) (hind : IndepFun ξ η P)
    (hξ_pos : ∀ᵐ ω ∂P, 0 < ξ ω) (hξ : AEMeasurable ξ P) :
    HasCondDistrib (fun ω ↦ η ω / ξ ω) ξ expRateKernel P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure P := hη.isProbabilityMeasure
  have hind₁ : IndepFun (fun ω (_ : Fin 1) ↦ η ω) ξ P :=
    hind.symm.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id) measurable_id
  simpa [Function.comp_def] using (hasCondDistrib_div_iidExpRateKernel (k := 1) (η := fun _ ↦ η)
    iIndepFun.of_subsingleton (fun _ ↦ hη) hind₁ hξ_pos hξ).comp_left (measurable_pi_apply 0)

/-! ### 2. Deterministic Time-Changes and Homogeneous Poisson Counting Processes -/

/-- Deterministic time-change function `lam : ℝ → ℝ` on `[0, ∞)`: nonnegative, strictly increasing,
and continuous on `[0, ∞)`, with `lam 0 = 0`. -/
def IsTimeChangeFunction (lam : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ lam t) ∧ StrictMonoOn lam (Ici 0) ∧ ContinuousOn lam (Ici 0) ∧ lam 0 = 0

@[grind =]
theorem isTimeChangeFunction_iff {lam : ℝ → ℝ} :
    IsTimeChangeFunction lam ↔
      (∀ t ≥ 0, 0 ≤ lam t) ∧ StrictMonoOn lam (Ici 0) ∧ ContinuousOn lam (Ici 0) ∧ lam 0 = 0 := by
  rfl

/-- Nonnegativity of a time-change function on `[0, ∞)`. -/
theorem IsTimeChangeFunction.nonneg {lam : ℝ → ℝ} (h : IsTimeChangeFunction lam) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ lam t := (isTimeChangeFunction_iff.mp h).1 t ht

/-- Strict monotonicity of a time-change function on `[0, ∞)`. -/
theorem IsTimeChangeFunction.strictMonoOn {lam : ℝ → ℝ} (h : IsTimeChangeFunction lam) :
    StrictMonoOn lam (Ici 0) := (isTimeChangeFunction_iff.mp h).2.1

/-- Continuity of a time-change function on `[0, ∞)`. -/
theorem IsTimeChangeFunction.continuousOn {lam : ℝ → ℝ} (h : IsTimeChangeFunction lam) :
    ContinuousOn lam (Ici 0) := (isTimeChangeFunction_iff.mp h).2.2.1

/-- A time-change function vanishes at `0`. -/
theorem IsTimeChangeFunction.map_zero {lam : ℝ → ℝ} (h : IsTimeChangeFunction lam) :
    lam 0 = 0 := (isTimeChangeFunction_iff.mp h).2.2.2

/-- A time-change function is strictly positive at every positive time `t > 0`. -/
theorem lam_pos_of_pos {lam : ℝ → ℝ} (h : IsTimeChangeFunction lam) {t : ℝ} (ht : 0 < t) :
    0 < lam t := by
  rw [← h.map_zero]; exact h.strictMonoOn (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht

/-- The identity function on `ℝ` is a valid time-change function. -/
theorem isTimeChangeFunction_id : IsTimeChangeFunction id :=
  isTimeChangeFunction_iff.mpr ⟨fun _ ht ↦ ht, strictMonoOn_id, continuousOn_id, rfl⟩

/-- The quadratic function `t ↦ t ^ 2` is a valid time-change function on `[0, ∞)`. -/
theorem isTimeChangeFunction_sq : IsTimeChangeFunction (fun t : ℝ ↦ t ^ 2) :=
  isTimeChangeFunction_iff.mpr ⟨fun t _ ↦ sq_nonneg t,
    fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha two_ne_zero,
    (continuous_pow 2).continuousOn, by norm_num⟩

/-- Homogeneous Poisson counting process `N₁ : ℝ≥0 → Ω → ℕ` of intensity `r : ℝ≥0` under `P`. -/
def IsHomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (N₁ : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) (P : Measure Ω) : Prop :=
  Measurable (Function.uncurry N₁) ∧ (∀ᵐ ω ∂P, N₁ 0 ω = 0) ∧
    (∀ᵐ ω ∂P, Monotone (fun t ↦ N₁ t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s ↦ N₁ s ω) (Ici t) t) ∧
    HasIndepIncrements N₁ P ∧
    (∀ s u, s ≤ u → HasLaw (fun ω ↦ N₁ u ω - N₁ s ω) (poissonMeasure (r * (u - s))) P)

section HomogeneousPoissonAPI

variable {Ω : Type*} [MeasurableSpace Ω] {N₁ : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω}

@[grind =]
theorem isHomogeneousPoissonProcess_iff :
    IsHomogeneousPoissonProcess N₁ r P ↔
      Measurable (Function.uncurry N₁) ∧ (∀ᵐ ω ∂P, N₁ 0 ω = 0) ∧
        (∀ᵐ ω ∂P, Monotone (fun t ↦ N₁ t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s ↦ N₁ s ω) (Ici t) t) ∧
        HasIndepIncrements N₁ P ∧
        (∀ s u, s ≤ u → HasLaw (fun ω ↦ N₁ u ω - N₁ s ω) (poissonMeasure (r * (u - s))) P) := by
  rfl

/-- Joint measurability of `(t, ω) ↦ N₁ t ω`. -/
theorem IsHomogeneousPoissonProcess.measurable_uncurry (h : IsHomogeneousPoissonProcess N₁ r P) :
    Measurable (Function.uncurry N₁) := (isHomogeneousPoissonProcess_iff.mp h).1

/-- Coordinate measurability of `N₁ t` at each deterministic time `t : ℝ≥0`. -/
theorem IsHomogeneousPoissonProcess.measurable (h : IsHomogeneousPoissonProcess N₁ r P) (t : ℝ≥0) :
    Measurable (N₁ t) := h.measurable_uncurry.of_uncurry_left

/-- Almost-sure vanishing at time zero. -/
theorem IsHomogeneousPoissonProcess.ae_zero (h : IsHomogeneousPoissonProcess N₁ r P) :
    ∀ᵐ ω ∂P, N₁ 0 ω = 0 := (isHomogeneousPoissonProcess_iff.mp h).2.1

/-- Almost-sure sample-path monotonicity. -/
theorem IsHomogeneousPoissonProcess.ae_monotone (h : IsHomogeneousPoissonProcess N₁ r P) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ N₁ t ω) := (isHomogeneousPoissonProcess_iff.mp h).2.2.1

/-- Almost-sure sample-path right-continuity. -/
theorem IsHomogeneousPoissonProcess.ae_continuousWithinAt (h : IsHomogeneousPoissonProcess N₁ r P) :
    ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s ↦ N₁ s ω) (Ici t) t :=
  (isHomogeneousPoissonProcess_iff.mp h).2.2.2.1

/-- Independent increments of a homogeneous Poisson counting process. -/
theorem IsHomogeneousPoissonProcess.hasIndepIncrements (h : IsHomogeneousPoissonProcess N₁ r P) :
    HasIndepIncrements N₁ P := (isHomogeneousPoissonProcess_iff.mp h).2.2.2.2.1

/-- Poisson increment law of a homogeneous Poisson counting process. -/
theorem IsHomogeneousPoissonProcess.hasLaw_sub (h : IsHomogeneousPoissonProcess N₁ r P)
    {s u : ℝ≥0} (hsu : s ≤ u) :
    HasLaw (fun ω ↦ N₁ u ω - N₁ s ω) (poissonMeasure (r * (u - s))) P :=
  (isHomogeneousPoissonProcess_iff.mp h).2.2.2.2.2 s u hsu

/-- The underlying measure of a homogeneous Poisson counting process is a probability measure. -/
theorem IsHomogeneousPoissonProcess.isProbabilityMeasure (h : IsHomogeneousPoissonProcess N₁ r P) :
    IsProbabilityMeasure P := h.hasIndepIncrements.isProbabilityMeasure

/-- Marginal Poisson law `N₁ t ∼ Poisson(r * t)` at time `t`. -/
theorem IsHomogeneousPoissonProcess.hasLaw (h : IsHomogeneousPoissonProcess N₁ r P) (t : ℝ≥0) :
    HasLaw (N₁ t) (poissonMeasure (r * t)) P := by
  have hsub := h.hasLaw_sub (s := 0) (u := t) zero_le; rw [tsub_zero] at hsub
  exact hsub.congr (h.ae_zero.mono fun ω h0 ↦ by simp [h0])

/-- Joint product-Poisson law of adjacent increments along any monotone grid. -/
theorem IsHomogeneousPoissonProcess.hasLaw_increments (h : IsHomogeneousPoissonProcess N₁ r P)
    {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hu : Monotone u) :
    HasLaw (fun ω (i : Fin n) ↦ N₁ (u i.succ) ω - N₁ (u i.castSucc) ω)
      (Measure.pi (fun i : Fin n ↦ poissonMeasure (r * (u i.succ - u i.castSucc)))) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hm (i : Fin n) : Measurable (fun ω ↦ N₁ (u i.succ) ω - N₁ (u i.castSucc) ω) :=
    (h.measurable _).sub (h.measurable _)
  refine ⟨(measurable_pi_iff.mpr hm).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)).mp
    (h.hasIndepIncrements n u hu)]
  exact congrArg Measure.pi (funext fun i ↦ (h.hasLaw_sub (hu i.castSucc_le_succ)).map_eq)

end HomogeneousPoissonAPI

private lemma hasIndepIncrements_of_grid_laws
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmW : ∀ t, Measurable (W t))
    (hleW : ∀ a b, a ≤ b → ∀ᵐ ω ∂μ, W a ω ≤ W b ω)
    (hgW : ∀ (n : ℕ) {u : Fin (n + 1) → ℝ≥0}, Monotone u →
      HasLaw (fun ω (i : Fin n) ↦ W (u i.succ) ω - W (u i.castSucc) ω)
        (Measure.pi fun i : Fin n ↦ poissonMeasure (r * (u i.succ - u i.castSucc))) μ) :
    HasIndepIncrements (fun t ω ↦ (W t ω : ℤ)) μ := by
  intro n u hu
  have hg := hgW n hu
  have hm_inc (i : Fin n) : Measurable (fun ω ↦ W (u i.succ) ω - W (u i.castSucc) ω) :=
    (hmW _).sub (hmW _)
  have hind_nat : iIndepFun (fun (i : Fin n) ω ↦ W (u i.succ) ω - W (u i.castSucc) ω) μ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm_inc i).aemeasurable)).mpr ?_
    rw [hg.map_eq]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    calc poissonMeasure (r * (u i.succ - u i.castSucc))
        = (Measure.pi fun j : Fin n ↦
            poissonMeasure (r * (u j.succ - u j.castSucc))).map (fun v ↦ v i) :=
          ((measurePreserving_eval
            (fun j : Fin n ↦ poissonMeasure (r * (u j.succ - u j.castSucc))) i).map_eq).symm
      _ = (μ.map (fun ω j ↦ W (u j.succ) ω - W (u j.castSucc) ω)).map (fun v ↦ v i) := by
          rw [hg.map_eq]
      _ = μ.map (fun ω ↦ W (u i.succ) ω - W (u i.castSucc) ω) := by
          rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hm_inc)]; rfl
  exact (hind_nat.comp (fun _ (k : ℕ) ↦ (k : ℤ)) (fun _ ↦ measurable_of_countable _)).congr
    fun i ↦ (hleW _ _ (hu i.castSucc_le_succ)).mono fun _ hle ↦ Int.ofNat_sub hle

private lemma hasLaw_single_of_grid_laws
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {μ : Measure Ω}
    (hmW : ∀ t, Measurable (W t))
    (hgW : ∀ (n : ℕ) {u : Fin (n + 1) → ℝ≥0}, Monotone u →
      HasLaw (fun ω (i : Fin n) ↦ W (u i.succ) ω - W (u i.castSucc) ω)
        (Measure.pi fun i : Fin n ↦ poissonMeasure (r * (u i.succ - u i.castSucc))) μ)
    {a b : ℝ≥0} (hab : a ≤ b) :
    HasLaw (fun ω ↦ W b ω - W a ω) (poissonMeasure (r * (b - a))) μ := by
  have hu₂ : Monotone (![a, b] : Fin 2 → ℝ≥0) :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exact hab
  refine ⟨((hmW b).sub (hmW a)).aemeasurable, ?_⟩
  have h0 := congrArg (Measure.map (fun v : Fin 1 → ℕ ↦ v 0)) (hgW 1 hu₂).map_eq
  have hm₁ : Measurable (fun ω (i : Fin 1) ↦ W (![a, b] i.succ) ω - W (![a, b] i.castSucc) ω) :=
    measurable_pi_iff.mpr fun i ↦ (hmW (![a, b] i.succ)).sub (hmW (![a, b] i.castSucc))
  rw [Measure.map_map (measurable_pi_apply 0) hm₁,
    (measurePreserving_eval
      (fun i : Fin 1 ↦ poissonMeasure (r * (![a, b] i.succ - ![a, b] i.castSucc))) 0).map_eq] at h0
  simpa [Function.comp_def] using h0

private lemma identDistrib_nat_process_of_grid_laws
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : ℝ≥0 → Ω → ℕ} {Y : ℝ≥0 → Ω' → ℕ} {r : ℝ≥0} {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hmX : ∀ t, Measurable (X t)) (hmY : ∀ t, Measurable (Y t))
    (h0X : ∀ᵐ ω ∂P, X 0 ω = 0) (h0Y : ∀ᵐ ω ∂Q, Y 0 ω = 0)
    (hleX : ∀ a b, a ≤ b → ∀ᵐ ω ∂P, X a ω ≤ X b ω)
    (hleY : ∀ a b, a ≤ b → ∀ᵐ ω ∂Q, Y a ω ≤ Y b ω)
    (hgridX : ∀ (n : ℕ) {u : Fin (n + 1) → ℝ≥0}, Monotone u →
      HasLaw (fun ω (i : Fin n) ↦ X (u i.succ) ω - X (u i.castSucc) ω)
        (Measure.pi fun i : Fin n ↦ poissonMeasure (r * (u i.succ - u i.castSucc))) P)
    (hgridY : ∀ (n : ℕ) {u : Fin (n + 1) → ℝ≥0}, Monotone u →
      HasLaw (fun ω (i : Fin n) ↦ Y (u i.succ) ω - Y (u i.castSucc) ω)
        (Measure.pi fun i : Fin n ↦ poissonMeasure (r * (u i.succ - u i.castSucc))) Q) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P Q := by
  let ZX : ℝ≥0 → Ω → ℤ := fun t ω ↦ (X t ω : ℤ)
  let ZY : ℝ≥0 → Ω' → ℤ := fun t ω ↦ (Y t ω : ℤ)
  have hmZX (t : ℝ≥0) : Measurable (ZX t) := (measurable_of_countable _).comp (hmX t)
  have hmZY (t : ℝ≥0) : Measurable (ZY t) := (measurable_of_countable _).comp (hmY t)
  have hZ := (hasIndepIncrements_of_grid_laws hmX hleX hgridX).identDistrib
    (hasIndepIncrements_of_grid_laws hmY hleY hgridY) hmZX hmZY
    (h0X.mono fun _ h ↦ by change (X 0 _ : ℤ) = 0; rw [h]; rfl)
    (h0Y.mono fun _ h ↦ by change (Y 0 _ : ℤ) = 0; rw [h]; rfl) fun a b hab ↦ ?_
  · have htoNat : Measurable (fun (z : ℝ≥0 → ℤ) (t : ℝ≥0) ↦ (z t).toNat) :=
      measurable_pi_iff.mpr fun t ↦ (measurable_of_countable Int.toNat).comp (measurable_pi_apply t)
    convert hZ.comp htoNat using 1 <;> ext ω t <;> simp
  · have hint := ((hasLaw_single_of_grid_laws hmX hgridX hab).identDistrib
      (hasLaw_single_of_grid_laws hmY hgridY hab)).comp (measurable_of_countable (Nat.cast : ℕ → ℤ))
    exact (IdentDistrib.of_ae_eq ((hmZX b).sub (hmZX a)).aemeasurable
      ((hleX a b hab).mono fun _ hle ↦ (Int.ofNat_sub hle).symm)).trans
      (hint.trans (IdentDistrib.of_ae_eq ((hmZY b).sub (hmZY a)).aemeasurable
        ((hleY a b hab).mono fun _ hle ↦ (Int.ofNat_sub hle).symm)).symm)

/-- Any two homogeneous Poisson counting processes of the same intensity `r` have the same full
path law on `ℝ≥0 → ℕ`. -/
theorem IsHomogeneousPoissonProcess.identDistrib_path
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {N₁ : ℝ≥0 → Ω → ℕ} {N₂ : ℝ≥0 → Ω' → ℕ} {r : ℝ≥0} {P : Measure Ω} {Q : Measure Ω'}
    (h₁ : IsHomogeneousPoissonProcess N₁ r P) (h₂ : IsHomogeneousPoissonProcess N₂ r Q) :
    IdentDistrib (fun ω t ↦ N₁ t ω) (fun ω t ↦ N₂ t ω) P Q := by
  have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
  exact identDistrib_nat_process_of_grid_laws h₁.measurable h₂.measurable h₁.ae_zero h₂.ae_zero
    (fun _ _ hab ↦ h₁.ae_monotone.mono fun _ hm ↦ hm hab)
    (fun _ _ hab ↦ h₂.ae_monotone.mono fun _ hm ↦ hm hab)
    (fun _ _ hu ↦ h₁.hasLaw_increments hu) (fun _ _ hu ↦ h₂.hasLaw_increments hu)

private lemma measurable_uncurry_of_rightContinuous_nat {Ω : Type*} [MeasurableSpace Ω]
    {M : ℝ≥0 → Ω → ℕ} (hm : ∀ t, Measurable (M t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ M s ω) (Ici t) t) :
    Measurable (Function.uncurry M) := by
  let q (m k : ℕ) : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / (m + 1 : ℝ≥0)
  let idx (m : ℕ) (p : ℝ≥0 × Ω) : ℕ := ⌊(p.1 : ℝ) * ((m : ℝ) + 1)⌋₊
  let approx (m : ℕ) (p : ℝ≥0 × Ω) : ℕ := M (q m (idx m p)) p.2
  have hidx (m : ℕ) : Measurable (idx m) :=
    ((measurable_coe_nnreal_real.comp measurable_fst).mul_const ((m : ℝ) + 1)).nat_floor
  have happrox (m : ℕ) : Measurable (approx m) := fun S _ ↦ by
    rw [show approx m ⁻¹' S = ⋃ k : ℕ, (idx m ⁻¹' {k}) ∩ (Prod.snd ⁻¹' (M (q m k) ⁻¹' S)) by
      ext ⟨t, ω⟩; simp [approx]]
    exact MeasurableSet.iUnion fun k ↦
      (hidx m (measurableSet_singleton k)).inter (measurable_snd (hm (q m k) (.of_discrete)))
  refine measurable_of_tendsto_metrizable happrox (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦ ?_)
  have hle_q (m : ℕ) : (t : ℝ) ≤ (q m (idx m (t, ω)) : ℝ) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr
      (by simpa [q] using (Nat.lt_floor_add_one ((t : ℝ) * ((m : ℝ) + 1))).le)
  refine (hrc ω t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_,
    Eventually.of_forall fun m ↦ NNReal.coe_le_coe.mp (hle_q m)⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    hle_q fun m ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfl : (idx m (t, ω) : ℝ) ≤ (t : ℝ) * ((m : ℝ) + 1) := Nat.floor_le (by positivity)
  rw [show ((q m (idx m (t, ω)) : ℝ≥0) : ℝ) = ((idx m (t, ω) : ℝ) + 1) / ((m : ℝ) + 1) by simp [q],
    add_div]
  exact (add_le_add_left (div_le_div_of_nonneg_right hfl hm_pos.le) _).trans_eq
    (by rw [mul_div_cancel_right₀ _ hm_pos.ne', one_div])

private lemma hasIndepIncrements_renewalCountNat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hE : ∀ n, Measurable (E n)) (hindep : iIndepFun E P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    HasIndepIncrements (TauCeti.Probability.renewalCountNat E) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  intro n; induction n with
  | zero => intro _ _; exact iIndepFun.of_subsingleton
  | succ n ih =>
    intro t ht
    let N := TauCeti.Probability.renewalCountNat E
    let D : Fin (n + 1) → Ω → ℕ := fun i ω ↦ N (t i.succ) ω - N (t i.castSucc) ω
    let D₀ : Fin n → Ω → ℕ := fun i ↦ D i.castSucc
    have hD_meas (i : Fin (n + 1)) : Measurable (D i) :=
      (TauCeti.Probability.measurable_renewalCountNat hE _).sub
        (TauCeti.Probability.measurable_renewalCountNat hE _)
    have hD₀_meas (i : Fin n) : Measurable (D₀ i) := hD_meas i.castSucc
    have hD₀_indep : iIndepFun D₀ P :=
      ih (fun i ↦ t i.castSucc) (fun _ _ hab ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hab))
    let u : ℝ≥0 := t (Fin.castSucc (Fin.last n))
    let v : ℝ≥0 := t (Fin.last (n + 1))
    have huv : u ≤ v := ht (Fin.castSucc_le_succ (Fin.last n))
    have hfut := (TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      hE hindep hlaw u).comp (measurable_pi_apply (v - u))
      (measurable_pi_iff.mpr fun i : Fin n ↦
        (measurable_pi_apply (⟨t i.castSucc.succ, ht (Fin.le_def.mpr (by simp))⟩ : Iic u)).sub
          (measurable_pi_apply ⟨t i.castSucc.castSucc, ht (Fin.le_def.mpr (by simp))⟩))
    have hind_split : IndepFun (D (Fin.last n)) (fun ω i ↦ D₀ i ω) P := by
      rwa [show (fun f : ℝ≥0 → ℕ ↦ f (v - u)) ∘ (fun ω s ↦ N (u + s) ω - N u ω) = D (Fin.last n) by
        ext ω; simp only [Function.comp_apply, add_tsub_cancel_of_le huv]; rfl] at hfut
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hD_meas i).aemeasurable)).mpr ?_
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℕ) (Fin.last n)
    have (i : Fin (n + 1)) : IsProbabilityMeasure (P.map (D i)) :=
      (Measure.isProbabilityMeasure_map_iff (hD_meas i).aemeasurable).mpr inferInstance
    have hmap_eq : (P.map (fun ω i ↦ D i ω)).map e = (Measure.pi (fun i ↦ P.map (D i))).map e := by
      have hlhs : (P.map (fun ω i ↦ D i ω)).map e =
          P.map (fun ω ↦ (D (Fin.last n) ω, fun i : Fin n ↦ D₀ i ω)) := by
        rw [Measure.map_map e.measurable (measurable_pi_iff.mpr hD_meas)]
        congr 1; ext ω : 1
        exact Prod.ext rfl (funext fun _ ↦ by
          simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init_def, D₀, D])
      have hrhs : (Measure.pi (fun i ↦ P.map (D i))).map e =
          (P.map (D (Fin.last n))).prod (Measure.pi (fun i : Fin n ↦ P.map (D₀ i))) := by
        rw [(measurePreserving_piFinSuccAbove (fun i ↦ P.map (D i)) (Fin.last n)).map_eq]
        congr 2; funext i; simp [D₀]
      rw [hlhs, hrhs, hind_split.map_prod_eq_prod_map_map (hD_meas (Fin.last n)).aemeasurable
        (measurable_pi_iff.mpr hD₀_meas).aemeasurable,
        (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hD₀_meas i).aemeasurable)).mp hD₀_indep]
    calc P.map (fun ω i ↦ D i ω)
        = ((P.map (fun ω i ↦ D i ω)).map e).map e.symm := by
            rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      _ = ((Measure.pi (fun i ↦ P.map (D i))).map e).map e.symm := by rw [hmap_eq]
      _ = Measure.pi (fun i ↦ P.map (D i)) := by
            rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]

/-- Canonical renewal instantiation: for i.i.d. exponential increments `E` of rate `r`,
`TauCeti.Probability.renewalCountNat E` is a homogeneous Poisson counting process of rate `r`
(note `hlaw 0` and `hindep` force `0 < r`). -/
theorem isHomogeneousPoissonProcess_renewalCountNat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hE : ∀ n, Measurable (E n)) (hindep : iIndepFun E P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    IsHomogeneousPoissonProcess (TauCeti.Probability.renewalCountNat E) r P := by
  rw [isHomogeneousPoissonProcess_iff]
  refine ⟨measurable_uncurry_of_rightContinuous_nat
      (TauCeti.Probability.measurable_renewalCountNat hE)
      (fun ω t ↦ TauCeti.Probability.continuousWithinAt_renewalCountNat_Ici E t ω),
    ?_, ae_of_all _ (TauCeti.Probability.monotone_renewalCountNat E),
    ae_of_all _ (fun ω t ↦ TauCeti.Probability.continuousWithinAt_renewalCountNat_Ici E t ω),
    hasIndepIncrements_renewalCountNat hE hindep hlaw, fun s u hsu ↦ ?_⟩
  · filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw 0)] with ω hlim hpos
    refine (TauCeti.Probability.renewalCountNat_eq_iff hlim).mpr ⟨by simp, ?_⟩
    rw [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero, zero_add]
    exact NNReal.coe_pos.mp hpos
  · have hsub := TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure
      hE hindep hlaw s (u - s)
    rwa [add_tsub_cancel_of_le hsu] at hsub

/-! ### 3. Counting-Process Arrival and Inter-Arrival Times -/

/-- Guarded `n`-th arrival time of a real-indexed counting process `M : ℝ → Ω → ℕ`: zero at
`n = 0`, `sInf {t : ℝ | 0 ≤ t ∧ n ≤ M t ω}` when `{t ≥ 0 | n ≤ M t ω}` is nonempty, and `0`
otherwise. -/
def countingArrival {Ω : Type*} (M : ℝ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if n = 0 then 0
    else if ∃ t ≥ 0, n ≤ M t ω then sInf {t : ℝ | 0 ≤ t ∧ n ≤ M t ω} else 0

theorem countingArrival_def {Ω : Type*} (M : ℝ → Ω → ℕ) (n : ℕ) (ω : Ω)
    [Decidable (∃ t ≥ 0, n ≤ M t ω)] :
    countingArrival M n ω =
      if n = 0 then 0
      else if ∃ t ≥ 0, n ≤ M t ω then sInf {t : ℝ | 0 ≤ t ∧ n ≤ M t ω} else 0 := by
  unfold countingArrival; congr 1; exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =]
theorem countingArrival_zero {Ω : Type*} (M : ℝ → Ω → ℕ) (ω : Ω) :
    countingArrival M 0 ω = 0 := by
  classical rw [countingArrival_def, ite_eq_left rfl]

@[simp, grind =]
theorem countingArrival_of_exists {Ω : Type*} {M : ℝ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hn : n ≠ 0) (hex : ∃ t ≥ 0, n ≤ M t ω) :
    countingArrival M n ω = sInf {t : ℝ | 0 ≤ t ∧ n ≤ M t ω} := by
  classical rw [countingArrival_def, ite_eq_right hn, ite_eq_left hex]

@[simp, grind =]
theorem countingArrival_of_not_exists {Ω : Type*} {M : ℝ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hex : ¬ ∃ t ≥ 0, n ≤ M t ω) :
    countingArrival M n ω = 0 := by
  classical rw [countingArrival_def, ite_eq_right hex, ite_self]

/-- Guarded `(k + 1)`-st inter-arrival gap `countingArrival M (k + 1) ω - countingArrival M k ω`
(indexed from `k = 0` for the first waiting time). -/
def countingInterArrival {Ω : Type*} (M : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  countingArrival M (k + 1) ω - countingArrival M k ω

theorem countingInterArrival_def {Ω : Type*} (M : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    countingInterArrival M k ω = countingArrival M (k + 1) ω - countingArrival M k ω := by rfl

/-- Every guarded arrival time is nonnegative. -/
theorem countingArrival_nonneg {Ω : Type*} (M : ℝ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ countingArrival M n ω := by
  classical
  rw [countingArrival_def]; split_ifs with h0 hex
  · exact le_rfl
  · obtain ⟨t, ht0, htn⟩ := hex; exact le_csInf ⟨t, ht0, htn⟩ fun _ hu ↦ hu.1
  · exact le_rfl

/-- Telescoping recovery of `countingArrival M n ω` from `countingInterArrival`. -/
theorem countingArrival_eq_sum_countingInterArrival {Ω : Type*} (M : ℝ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    countingArrival M n ω = ∑ k ∈ Finset.range n, countingInterArrival M k ω := by
  simp_rw [countingInterArrival_def]
  rw [Finset.sum_range_sub (fun k ↦ countingArrival M k ω) n, countingArrival_zero, sub_zero]

/-- `countingArrival` depends only on the values of `M` on `[0, ∞)`. -/
theorem countingArrival_congr_nonneg {Ω : Type*} {M M' : ℝ → Ω → ℕ} {ω : Ω}
    (h : ∀ t ≥ 0, M t ω = M' t ω) (n : ℕ) :
    countingArrival M n ω = countingArrival M' n ω := by
  classical
  rw [countingArrival_def, countingArrival_def]
  have hset : {t : ℝ | 0 ≤ t ∧ n ≤ M t ω} = {t : ℝ | 0 ≤ t ∧ n ≤ M' t ω} :=
    Set.ext fun t ↦ and_congr_right fun ht ↦ by rw [h t ht]
  have hex : (∃ t ≥ 0, n ≤ M t ω) ↔ (∃ t ≥ 0, n ≤ M' t ω) :=
    exists_congr fun t ↦ and_congr_right fun ht ↦ by rw [h t ht]
  simp only [hset, hex]

/-- `countingInterArrival` depends only on the values of `M` on `[0, ∞)`. -/
theorem countingInterArrival_congr_nonneg {Ω : Type*} {M M' : ℝ → Ω → ℕ} {ω : Ω}
    (h : ∀ t ≥ 0, M t ω = M' t ω) (k : ℕ) :
    countingInterArrival M k ω = countingInterArrival M' k ω := by
  rw [countingInterArrival_def, countingInterArrival_def,
    countingArrival_congr_nonneg h (k + 1), countingArrival_congr_nonneg h k]

/-- Pathwise Galois inversion on any monotone, right-continuous, unbounded counting path on
`[0, ∞)`: for `t ≥ 0`, `countingArrival M n ω ≤ t ↔ n ≤ M t ω`. -/
theorem countingArrival_le_iff {Ω : Type*} {M : ℝ → Ω → ℕ} {ω : Ω}
    (hmono : MonotoneOn (fun s ↦ M s ω) (Ici 0))
    (hrc : ∀ s ≥ 0, ContinuousWithinAt (fun u ↦ M u ω) (Ici s) s)
    (hunb : ∀ m : ℕ, ∃ u ≥ 0, m ≤ M u ω) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    countingArrival M n ω ≤ t ↔ n ≤ M t ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [ht]
  · obtain ⟨u₁, hu₁0, hu₁⟩ := hunb n
    let S : Set ℝ := {u : ℝ | 0 ≤ u ∧ n ≤ M u ω}
    have hSne : S.Nonempty := ⟨u₁, hu₁0, hu₁⟩
    have hbdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1⟩
    rw [countingArrival_of_exists hn_pos.ne' ⟨u₁, hu₁0, hu₁⟩]
    refine ⟨fun hle ↦ ?_, fun hnt ↦ csInf_le hbdd ⟨ht, hnt⟩⟩
    let τ : ℝ := sInf S
    have hτ0 : 0 ≤ τ := le_csInf hSne fun _ hu ↦ hu.1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hrc τ hτ0 ((isOpen_discrete {M τ ω}).mem_nhds rfl))
    obtain ⟨u₀, hu₀S, hu₀_lt⟩ := (csInf_lt_iff hbdd hSne).mp (lt_add_of_pos_right τ hδ)
    have hτ_le_u₀ : τ ≤ u₀ := csInf_le hbdd hu₀S
    have hu₀_eq : M u₀ ω = M τ ω := hball ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_le_u₀)]; linarith), hτ_le_u₀⟩
    exact (hu₀S.2.trans_eq hu₀_eq).trans (hmono hτ0 ht hle)

private def ratArrival (n : ℕ) (w : {q : ℚ // 0 ≤ q} → ℕ) : ℝ := by
  classical
  exact if n = 0 then 0
    else if ∃ q : {q : ℚ // 0 ≤ q}, n ≤ w q then
      sInf ((fun q : {q : ℚ // 0 ≤ q} ↦ (q.1 : ℝ)) '' {q | n ≤ w q}) else 0

private lemma ratArrival_of_exists {n : ℕ} {w : {q : ℚ // 0 ≤ q} → ℕ}
    (hn : n ≠ 0) (hex : ∃ q, n ≤ w q) :
    ratArrival n w = sInf ((fun q : {q : ℚ // 0 ≤ q} ↦ (q.1 : ℝ)) '' {q | n ≤ w q}) := by
  unfold ratArrival; rw [ite_eq_right hn, ite_eq_left hex]

private lemma ratArrival_of_not_exists {n : ℕ} {w : {q : ℚ // 0 ≤ q} → ℕ}
    (hn : n ≠ 0) (hex : ¬ ∃ q, n ≤ w q) : ratArrival n w = 0 := by
  unfold ratArrival; rw [ite_eq_right hn, ite_eq_right hex]

private lemma measurable_ratArrival (n : ℕ) : Measurable (ratArrival n) := by
  refine measurable_of_Iio fun a ↦ ?_
  change MeasurableSet {w | ratArrival n w < a}
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [show {w : {q : ℚ // 0 ≤ q} → ℕ | ratArrival 0 w < a} =
        if (0 : ℝ) < a then Set.univ else ∅ by ext; simp [ratArrival]]
    split_ifs <;> simp
  · let E : Set ({q : ℚ // 0 ≤ q} → ℕ) := ⋃ q : {q : ℚ // 0 ≤ q}, (fun w ↦ w q) ⁻¹' Ici n
    let F : Set ({q : ℚ // 0 ≤ q} → ℕ) :=
      ⋃ q : {q : ℚ // 0 ≤ q}, if (q.1 : ℝ) < a then (fun w ↦ w q) ⁻¹' Ici n else ∅
    have hE : MeasurableSet E :=
      MeasurableSet.iUnion fun q ↦ measurable_pi_apply q measurableSet_Ici
    have hF : MeasurableSet F := MeasurableSet.iUnion fun q ↦ by
      split_ifs
      · exact measurable_pi_apply q measurableSet_Ici
      · exact MeasurableSet.empty
    rw [show {w : {q : ℚ // 0 ≤ q} → ℕ | ratArrival n w < a} =
        (E ∩ F) ∪ (Eᶜ ∩ if (0 : ℝ) < a then Set.univ else ∅) by
      ext w
      by_cases hex : ∃ q : {q : ℚ // 0 ≤ q}, n ≤ w q
      · have hwE : w ∈ E := mem_iUnion.mpr hex
        have hne : ((fun q : {q : ℚ // 0 ≤ q} ↦ (q.1 : ℝ)) '' {q | n ≤ w q}).Nonempty := by
          rcases hex with ⟨q₀, hq₀⟩; exact ⟨(q₀.1 : ℝ), q₀, hq₀, rfl⟩
        have hbdd : BddBelow ((fun q : {q : ℚ // 0 ≤ q} ↦ (q.1 : ℝ)) '' {q | n ≤ w q}) :=
          ⟨0, by rintro _ ⟨q, -, rfl⟩; exact Rat.cast_nonneg.mpr q.2⟩
        rw [mem_ofPred_eq, ratArrival_of_exists hn_pos.ne' hex, csInf_lt_iff hbdd hne,
          show (w ∈ (E ∩ F) ∪ (Eᶜ ∩ if (0 : ℝ) < a then Set.univ else ∅)) ↔ w ∈ F by simp [hwE]]
        refine ⟨fun ⟨_, ⟨q, hqw, rfl⟩, hqa⟩ ↦ mem_iUnion.mpr ⟨q, by rwa [ite_eq_left hqa]⟩,
          fun hwF ↦ ?_⟩
        obtain ⟨q, hq⟩ := mem_iUnion.mp hwF
        by_cases hqa : (q.1 : ℝ) < a
        · rw [ite_eq_left hqa] at hq; exact ⟨(q.1 : ℝ), ⟨q, hq, rfl⟩, hqa⟩
        · rw [ite_eq_right hqa] at hq; exact False.elim hq
      · have hwE : w ∉ E := fun h ↦ hex (mem_iUnion.mp h)
        rw [mem_ofPred_eq, ratArrival_of_not_exists hn_pos.ne' hex]; simp [hwE]]
    refine (hE.inter hF).union (hE.compl.inter ?_)
    split_ifs <;> simp

private lemma countingArrival_eq_ratArrival {Ω : Type*} {M : ℝ → Ω → ℕ} {ω : Ω}
    (hmono : MonotoneOn (fun t ↦ M t ω) (Ici 0)) (n : ℕ) :
    countingArrival M n ω = ratArrival n (fun q ↦ M (q.1 : ℝ) ω) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [ratArrival]
  · have hex_iff : (∃ t ≥ 0, n ≤ M t ω) ↔ (∃ q : {q : ℚ // 0 ≤ q}, n ≤ M (q.1 : ℝ) ω) := by
      refine ⟨fun ⟨t, ht0, htn⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2, hq⟩⟩
      obtain ⟨q, hq⟩ := exists_rat_gt t
      exact ⟨⟨q, Rat.cast_nonneg.mp (ht0.trans hq.le)⟩,
        htn.trans (hmono ht0 (ht0.trans hq.le) hq.le)⟩
    by_cases hex : ∃ t ≥ 0, n ≤ M t ω
    · have hex_q := hex_iff.mp hex
      rw [countingArrival_of_exists hn_pos.ne' hex, ratArrival_of_exists hn_pos.ne' hex_q]
      let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ n ≤ M t ω}
      let R : Set ℝ := (fun q : {q : ℚ // 0 ≤ q} ↦ (q.1 : ℝ)) '' {q | n ≤ M (q.1 : ℝ) ω}
      have hSne : S.Nonempty := by rcases hex with ⟨t₁, ht₁0, ht₁⟩; exact ⟨t₁, ht₁0, ht₁⟩
      have hRne : R.Nonempty := by rcases hex_q with ⟨q₁, hq₁⟩; exact ⟨(q₁.1 : ℝ), q₁, hq₁, rfl⟩
      have hbddS : BddBelow S := ⟨0, fun _ hu ↦ hu.1⟩
      have hbddR : BddBelow R := ⟨0, by rintro _ ⟨q, -, rfl⟩; exact Rat.cast_nonneg.mpr q.2⟩
      refine le_antisymm (csInf_le_csInf hbddS hRne fun _ ⟨q, hq, hqr⟩ ↦
        hqr ▸ ⟨Rat.cast_nonneg.mpr q.2, hq⟩) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      obtain ⟨t, htS, ht_lt⟩ := (csInf_lt_iff hbddS hSne).mp (lt_add_of_pos_right _ hε)
      obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn ht_lt
      have hq0 : 0 ≤ (q : ℝ) := htS.1.trans hqt.le
      exact (csInf_le hbddR ⟨⟨q, Rat.cast_nonneg.mp hq0⟩,
        htS.2.trans (hmono htS.1 hq0 hqt.le), rfl⟩).trans_lt hq_lt
    · rw [countingArrival_of_not_exists hex,
        ratArrival_of_not_exists hn_pos.ne' (mt hex_iff.mpr hex)]

/-- Measurability of `countingArrival M n` when `M t` is measurable and monotone on `[0, ∞)`. -/
theorem measurable_countingArrival {Ω : Type*} [MeasurableSpace Ω] {M : ℝ → Ω → ℕ}
    (hM : ∀ t ≥ 0, Measurable (M t))
    (hmono : ∀ ω, MonotoneOn (fun t ↦ M t ω) (Ici 0)) (n : ℕ) :
    Measurable (countingArrival M n) := by
  rw [show countingArrival M n = ratArrival n ∘ (fun ω (q : {q : ℚ // 0 ≤ q}) ↦ M (q.1 : ℝ) ω) from
    funext fun ω ↦ countingArrival_eq_ratArrival (hmono ω) n]
  exact (measurable_ratArrival n).comp
    (measurable_pi_iff.mpr fun q ↦ hM (q.1 : ℝ) (Rat.cast_nonneg.mpr q.2))

/-- Measurability of `countingInterArrival M k` when `M t` is measurable and nondecreasing. -/
theorem measurable_countingInterArrival {Ω : Type*} [MeasurableSpace Ω] {M : ℝ → Ω → ℕ}
    (hM : ∀ t ≥ 0, Measurable (M t))
    (hmono : ∀ ω, MonotoneOn (fun t ↦ M t ω) (Ici 0)) (k : ℕ) :
    Measurable (countingInterArrival M k) :=
  (measurable_countingArrival hM hmono (k + 1)).sub (measurable_countingArrival hM hmono k)

/-- Almost-everywhere measurability of `countingArrival M n` on almost-everywhere monotone paths. -/
theorem aemeasurable_countingArrival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ → Ω → ℕ} (hM : ∀ t ≥ 0, AEMeasurable (M t) P)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ M t ω) (Ici 0)) (n : ℕ) :
    AEMeasurable (countingArrival M n) P :=
  ((measurable_ratArrival n).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun q ↦ hM (q.1 : ℝ) (Rat.cast_nonneg.mpr q.2))).congr
    (hmono.mono fun _ hω ↦ (countingArrival_eq_ratArrival hω n).symm)

/-- Almost-everywhere measurability of `countingInterArrival M k` on a.e. monotone paths. -/
theorem aemeasurable_countingInterArrival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ → Ω → ℕ} (hM : ∀ t ≥ 0, AEMeasurable (M t) P)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ M t ω) (Ici 0)) (k : ℕ) :
    AEMeasurable (countingInterArrival M k) P :=
  (aemeasurable_countingArrival hM hmono (k + 1)).sub (aemeasurable_countingArrival hM hmono k)

/-- Positive rate scaling divides `countingArrival` by the rate. -/
theorem countingArrival_scale_pos {Ω : Type*} {M M₁ : ℝ → Ω → ℕ} {ω : Ω} {x : ℝ}
    (hx : 0 < x) (hscale : ∀ t ≥ 0, M t ω = M₁ (x * t) ω) (n : ℕ) :
    countingArrival M n ω = countingArrival M₁ n ω / x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hex_iff : (∃ t ≥ 0, n ≤ M t ω) ↔ (∃ u ≥ 0, n ≤ M₁ u ω) := by
      refine ⟨fun ⟨t, ht0, htn⟩ ↦ ⟨x * t, mul_nonneg hx.le ht0, by rwa [← hscale t ht0]⟩,
        fun ⟨u, hu0, hun⟩ ↦ ⟨u / x, div_nonneg hu0 hx.le, ?_⟩⟩
      rwa [hscale (u / x) (div_nonneg hu0 hx.le), mul_div_cancel₀ _ hx.ne']
    by_cases hex : ∃ t ≥ 0, n ≤ M t ω
    · have hex₁ := hex_iff.mp hex
      rw [countingArrival_of_exists hn_pos.ne' hex, countingArrival_of_exists hn_pos.ne' hex₁]
      let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ n ≤ M t ω}
      let U : Set ℝ := {u : ℝ | 0 ≤ u ∧ n ≤ M₁ u ω}
      have hTne : T.Nonempty := by rcases hex with ⟨t₀, ht₀0, ht₀⟩; exact ⟨t₀, ht₀0, ht₀⟩
      have hUne : U.Nonempty := by rcases hex₁ with ⟨u₀, hu₀0, hu₀⟩; exact ⟨u₀, hu₀0, hu₀⟩
      have hbddT : BddBelow T := ⟨0, fun _ ht ↦ ht.1⟩
      have hbddU : BddBelow U := ⟨0, fun _ hu ↦ hu.1⟩
      refine le_antisymm ((le_div_iff₀ hx).mpr (le_csInf hUne fun u ⟨hu0, hun⟩ ↦ ?_))
        (le_csInf hTne fun t ⟨ht0, htn⟩ ↦ ?_)
      · refine (le_div_iff₀ hx).mp (csInf_le hbddT ⟨div_nonneg hu0 hx.le, ?_⟩)
        rwa [hscale (u / x) (div_nonneg hu0 hx.le), mul_div_cancel₀ _ hx.ne']
      · exact (div_le_iff₀ hx).mpr
          (by simpa [mul_comm] using csInf_le hbddU ⟨mul_nonneg hx.le ht0, by rwa [← hscale t ht0]⟩)
    · rw [countingArrival_of_not_exists hex,
        countingArrival_of_not_exists (mt hex_iff.mpr hex), zero_div]

/-- Positive rate scaling divides `countingInterArrival` by the rate. -/
theorem countingInterArrival_scale_pos {Ω : Type*} {M M₁ : ℝ → Ω → ℕ} {ω : Ω} {x : ℝ}
    (hx : 0 < x) (hscale : ∀ t ≥ 0, M t ω = M₁ (x * t) ω) (k : ℕ) :
    countingInterArrival M k ω = countingInterArrival M₁ k ω / x := by
  rw [countingInterArrival_def, countingInterArrival_def,
    countingArrival_scale_pos hx hscale (k + 1), countingArrival_scale_pos hx hscale k, sub_div]

private abbrev canExpInc (n : ℕ) (e : ℕ → ℝ) : ℝ≥0 := (e n).toNNReal

private lemma hindep_canExpInc :
    iIndepFun canExpInc (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1)
    (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)).comp
    (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)

private lemma hasLaw_canExpInc (n : ℕ) :
    HasLaw (fun e ↦ (canExpInc n e : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ))
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [NNReal.coe_one]
  have heval := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) n).hasLaw
  exact heval.congr ((TauCeti.Probability.ae_pos_of_hasLaw_expMeasure heval).mono fun e he ↦
    Real.coe_toNNReal (e n) he.le)

private lemma isHomogeneousPoissonProcess_canonical :
    IsHomogeneousPoissonProcess (TauCeti.Probability.renewalCountNat canExpInc) 1
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) :=
  isHomogeneousPoissonProcess_renewalCountNat (r := 1)
    (fun n ↦ measurable_real_toNNReal.comp (measurable_pi_apply n))
    hindep_canExpInc hasLaw_canExpInc

private lemma ae_countingInterArrival_canonical (k : ℕ) :
    ∀ᵐ e ∂(Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)),
      countingInterArrival
        (fun u d ↦ TauCeti.Probability.renewalCountNat canExpInc u.toNNReal d) k e = e k := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hpos_k := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).hasLaw
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
      hindep_canExpInc hasLaw_canExpInc, hpos_k] with e hlim hek
  let M_can : ℝ → (ℕ → ℝ) → ℕ :=
    fun u d ↦ TauCeti.Probability.renewalCountNat canExpInc u.toNNReal d
  have hmono : MonotoneOn (fun s ↦ M_can s e) (Ici 0) := fun _ _ _ _ hab ↦
    TauCeti.Probability.monotone_renewalCountNat canExpInc e (Real.toNNReal_mono hab)
  have hrc : ∀ s ≥ 0, ContinuousWithinAt (fun u ↦ M_can u e) (Ici s) s := fun s _ ↦
    (TauCeti.Probability.continuousWithinAt_renewalCountNat_Ici canExpInc s.toNNReal e).comp
      continuous_real_toNNReal.continuousWithinAt fun _ hu ↦ Real.toNNReal_mono hu
  have hunb : ∀ m : ℕ, ∃ u ≥ 0, m ≤ M_can u e := fun m ↦
    ⟨(TauCeti.Probability.arrival canExpInc m e : ℝ), NNReal.coe_nonneg _,
      by simpa [M_can] using (TauCeti.Probability.le_renewalCountNat_iff hlim).mpr le_rfl⟩
  have harr (n : ℕ) :
      countingArrival M_can n e = (TauCeti.Probability.arrival canExpInc n e : ℝ) := by
    have hc0 := countingArrival_nonneg M_can n e
    refine le_antisymm
      ((countingArrival_le_iff hmono hrc hunb (NNReal.coe_nonneg _) n).mpr
        (by simpa [M_can] using (TauCeti.Probability.le_renewalCountNat_iff hlim).mpr le_rfl)) ?_
    exact (NNReal.coe_le_coe.mpr ((TauCeti.Probability.le_renewalCountNat_iff hlim).mp
      ((countingArrival_le_iff hmono hrc hunb hc0 n).mp le_rfl))).trans_eq (Real.coe_toNNReal _ hc0)
  rw [countingInterArrival_def, harr (k + 1), harr k, TauCeti.Probability.arrival_succ,
    NNReal.coe_add, add_sub_cancel_left]
  exact Real.coe_toNNReal (e k) hek.le

/-- For a unit-rate homogeneous Poisson process `N₁` independent of an almost-surely positive
random variable `ξ`, the first `k` inter-arrival times of the randomly rate-scaled process
`N t ω := N₁ (ξ ω * max t 0).toNNReal ω` have conditional distribution `iidExpRateKernel k`
given `ξ`. -/
theorem hasCondDistrib_countingInterArrival_iidExpRateKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ}
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hind : IndepFun (fun ω (t : ℝ≥0) ↦ N₁ t ω) ξ P)
    (hξ : AEMeasurable ξ P) (hξ_pos : ∀ᵐ ω ∂P, 0 < ξ ω) (k : ℕ) :
    HasCondDistrib
      (fun ω (i : Fin k) ↦ countingInterArrival (fun t ω' ↦ N₁ (ξ ω' * max t 0).toNNReal ω') i ω)
      ξ (iidExpRateKernel k) P := by
  have : IsProbabilityMeasure P := hN₁.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ₀ := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  let gapFn (m : ℕ) (path : ℝ≥0 → ℕ) : ℝ :=
    ratArrival (m + 1) (fun q ↦ path (q.1 : ℝ).toNNReal) -
      ratArrival m (fun q ↦ path (q.1 : ℝ).toNNReal)
  have hgapFn (m : ℕ) : Measurable (gapFn m) := by
    have hproj :
        Measurable (fun (path : ℝ≥0 → ℕ) (q : {q : ℚ // 0 ≤ q}) ↦ path (q.1 : ℝ).toNNReal) :=
      measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (q.1 : ℝ).toNNReal
    exact ((measurable_ratArrival (m + 1)).comp hproj).sub ((measurable_ratArrival m).comp hproj)
  let η : Fin k → Ω → ℝ := fun i ω ↦ gapFn i (fun t ↦ N₁ t ω)
  have hη_meas (i : Fin k) : Measurable (η i) :=
    (hgapFn i).comp (measurable_pi_iff.mpr hN₁.measurable)
  have hvec_meas : Measurable (fun (path : ℝ≥0 → ℕ) (i : Fin k) ↦ gapFn i path) :=
    measurable_pi_iff.mpr fun i ↦ hgapFn i
  have hη_id := (hN₁.identDistrib_path isHomogeneousPoissonProcess_canonical).comp hvec_meas
  have hcan_ae : (fun e (i : Fin k) ↦ gapFn i (fun t ↦
        TauCeti.Probability.renewalCountNat canExpInc t e)) =ᵐ[μ₀] fun e (i : Fin k) ↦ e i := by
    refine (ae_all_iff.mpr fun i : Fin k ↦ ?_).mono fun _ he ↦ funext he
    filter_upwards [ae_countingInterArrival_canonical i] with e he
    have hmono : MonotoneOn
        (fun u : ℝ ↦ TauCeti.Probability.renewalCountNat canExpInc u.toNNReal e) (Ici 0) :=
      fun _ _ _ _ hab ↦ TauCeti.Probability.monotone_renewalCountNat canExpInc e
        (Real.toNNReal_mono hab)
    simpa only [gapFn, countingInterArrival_def, countingArrival_eq_ratArrival hmono] using he
  have hη_map : P.map (fun ω (i : Fin k) ↦ η i ω) = Measure.pi (fun _ : Fin k ↦ expMeasure 1) :=
    hη_id.map_eq.trans ((Measure.map_congr hcan_ae).trans
      (TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨expMeasure 1, inferInstance⟩ k))
  have hη_law (i : Fin k) : HasLaw (η i) (expMeasure 1) P := by
    refine ⟨(hη_meas i).aemeasurable, ?_⟩
    rw [show P.map (η i) = (P.map (fun ω (j : Fin k) ↦ η j ω)).map (fun v ↦ v i) by
        rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hη_meas)]; rfl,
      hη_map, (measurePreserving_eval (fun _ : Fin k ↦ expMeasure 1) i).map_eq]
  have hη_indep : iIndepFun η P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hη_meas i).aemeasurable)).mpr ?_
    rw [hη_map]; exact congrArg Measure.pi (funext fun i ↦ (hη_law i).map_eq.symm)
  have hind_η_ξ : IndepFun (fun ω (i : Fin k) ↦ η i ω) ξ P := hind.comp hvec_meas measurable_id
  have hdiv := hasCondDistrib_div_iidExpRateKernel hη_indep hη_law hind_η_ξ hξ_pos hξ
  have hae_eq : (fun ω (i : Fin k) ↦
      countingInterArrival (fun t ω' ↦ N₁ (ξ ω' * max t 0).toNNReal ω') i ω) =ᵐ[P]
        fun ω (i : Fin k) ↦ η i ω / ξ ω := by
    filter_upwards [hN₁.ae_monotone, hξ_pos] with ω hmono hpos
    funext i
    let N_sc : ℝ → Ω → ℕ := fun t ω' ↦ N₁ (ξ ω' * max t 0).toNNReal ω'
    let M₁ : ℝ → Ω → ℕ := fun u ω' ↦ N₁ u.toNNReal ω'
    have hscale : ∀ t ≥ 0, N_sc t ω = M₁ (ξ ω * t) ω :=
      fun t ht ↦ by simp [N_sc, M₁, max_eq_left ht]
    have hmono₁ : MonotoneOn (fun u ↦ M₁ u ω) (Ici 0) :=
      fun _ _ _ _ hab ↦ hmono (Real.toNNReal_mono hab)
    change countingInterArrival N_sc i ω = η i ω / ξ ω
    rw [countingInterArrival_scale_pos hpos hscale i, countingInterArrival_def,
      countingArrival_eq_ratArrival hmono₁, countingArrival_eq_ratArrival hmono₁]
  exact HasLaw.congr hdiv (hae_eq.mono fun _ hω ↦ Prod.ext rfl hω)

/-! ### 4. Conditional Poisson Process Path and Sequence Kernels -/

/-- Markov kernel sending `x > 0` to the path law on `ℝ≥0 → ℕ` of a rate-`x` homogeneous Poisson
counting process realized via canonical unit-rate exponential renewals, and `x ≤ 0` to
`Measure.dirac 0`. -/
def poissonProcessPathKernel : Kernel ℝ (ℝ≥0 → ℕ) where
  toFun x :=
    if 0 < x then
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map
        (fun (e : ℕ → ℝ) (t : ℝ≥0) ↦
          TauCeti.Probability.renewalCountNat (fun n d ↦ (d n).toNNReal) (x.toNNReal * t) e)
    else Measure.dirac 0
  measurable' := by
    let μ₀ := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let Ψ : ℝ × (ℕ → ℝ) → (ℝ≥0 → ℕ) :=
      fun p t ↦ TauCeti.Probability.renewalCountNat canExpInc (p.1.toNNReal * t) p.2
    have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun t ↦
      isHomogeneousPoissonProcess_canonical.measurable_uncurry.comp
        (((measurable_real_toNNReal.comp measurable_fst).mul_const t).prodMk measurable_snd)
    let κ_raw : Kernel ℝ (ℝ≥0 → ℕ) := (Kernel.id ×ₖ Kernel.const ℝ μ₀).map Ψ
    rw [show (fun x : ℝ ↦
        if 0 < x then μ₀.map (fun (e : ℕ → ℝ) (t : ℝ≥0) ↦
          TauCeti.Probability.renewalCountNat (fun n d ↦ (d n).toNNReal) (x.toNNReal * t) e)
        else Measure.dirac 0) = fun x : ℝ ↦ if 0 < x then κ_raw x else Measure.dirac 0 by
      funext x; by_cases hx : 0 < x
      · rw [ite_eq_left hx, ite_eq_left hx]
        simp only [κ_raw, Kernel.map_apply _ hΨ, Kernel.prod_apply, Kernel.id_apply,
          Kernel.const_apply, Measure.dirac_prod, Measure.map_map hΨ measurable_prodMk_left]; rfl
      · simp [hx]]
    exact Measurable.ite measurableSet_Ioi κ_raw.measurable measurable_const

theorem poissonProcessPathKernel_def (x : ℝ) :
    poissonProcessPathKernel x =
      if 0 < x then
        (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map
          (fun (e : ℕ → ℝ) (t : ℝ≥0) ↦
            TauCeti.Probability.renewalCountNat (fun n d ↦ (d n).toNNReal) (x.toNNReal * t) e)
      else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem poissonProcessPathKernel_of_pos {x : ℝ} (hx : 0 < x) :
    poissonProcessPathKernel x =
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map
        (fun (e : ℕ → ℝ) (t : ℝ≥0) ↦
          TauCeti.Probability.renewalCountNat (fun n d ↦ (d n).toNNReal) (x.toNNReal * t) e) := by
  rw [poissonProcessPathKernel_def, ite_eq_left hx]

@[simp, grind =]
theorem poissonProcessPathKernel_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    poissonProcessPathKernel x = Measure.dirac 0 := by
  rw [poissonProcessPathKernel_def, ite_eq_right (not_lt.mpr hx)]

/-- `poissonProcessPathKernel` is a Markov kernel. -/
instance instIsMarkovKernelPoissonProcessPathKernel : IsMarkovKernel poissonProcessPathKernel :=
  ⟨fun x ↦ by
    by_cases hx : 0 < x
    · rw [poissonProcessPathKernel_of_pos hx]
      have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.mpr fun t ↦
        isHomogeneousPoissonProcess_canonical.measurable (x.toNNReal * t)).aemeasurable).mpr
          inferInstance
    · rw [poissonProcessPathKernel_of_nonpos (not_lt.mp hx)]; infer_instance⟩

/-- Markov kernel sending `x > 0` to `Measure.infinitePi (fun _ : ℕ ↦ poissonProcessPathKernel x)`
and `x ≤ 0` to `Measure.dirac 0`. -/
def iidPoissonProcessSeqKernel : Kernel ℝ (ℕ → ℝ≥0 → ℕ) where
  toFun x :=
    if 0 < x then Measure.infinitePi (fun _ : ℕ ↦ poissonProcessPathKernel x) else Measure.dirac 0
  measurable' := by
    let p : ℝ → ProbabilityMeasure (ℝ≥0 → ℕ) := fun x ↦ ⟨poissonProcessPathKernel x, inferInstance⟩
    have hp : Measurable p := poissonProcessPathKernel.measurable.subtype_mk
    exact Measurable.ite measurableSet_Ioi
      (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hp) measurable_const

theorem iidPoissonProcessSeqKernel_def (x : ℝ) :
    iidPoissonProcessSeqKernel x =
      if 0 < x then Measure.infinitePi (fun _ : ℕ ↦ poissonProcessPathKernel x)
      else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem iidPoissonProcessSeqKernel_of_pos {x : ℝ} (hx : 0 < x) :
    iidPoissonProcessSeqKernel x = Measure.infinitePi (fun _ : ℕ ↦ poissonProcessPathKernel x) := by
  rw [iidPoissonProcessSeqKernel_def, ite_eq_left hx]

@[simp, grind =]
theorem iidPoissonProcessSeqKernel_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    iidPoissonProcessSeqKernel x = Measure.dirac 0 := by
  rw [iidPoissonProcessSeqKernel_def, ite_eq_right (not_lt.mpr hx)]

/-- `iidPoissonProcessSeqKernel` is a Markov kernel. -/
instance instIsMarkovKernelIidPoissonProcessSeqKernel : IsMarkovKernel iidPoissonProcessSeqKernel :=
  ⟨fun x ↦ by
    by_cases hx : 0 < x
    · rw [iidPoissonProcessSeqKernel_of_pos hx]; infer_instance
    · rw [iidPoissonProcessSeqKernel_of_nonpos (not_lt.mp hx)]; infer_instance⟩

private lemma finset_sum_tsub_distrib {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (h : ∀ i ∈ s, g i ≤ f i) : (∑ i ∈ s, f i) - (∑ i ∈ s, g i) = ∑ i ∈ s, (f i - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      ← ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))]
    have := h a (Finset.mem_insert_self a s)
    have := Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    omega

private lemma poissonProcessPathKernel_coord_props {r : ℝ} (hr : 0 < r) :
    (∀ᵐ path ∂poissonProcessPathKernel r, path 0 = 0) ∧
    (∀ a b : ℝ≥0, a ≤ b → ∀ᵐ path ∂poissonProcessPathKernel r, path a ≤ path b) ∧
    (∀ (n : ℕ) {u : Fin (n + 1) → ℝ≥0}, Monotone u →
      HasLaw (fun (path : ℝ≥0 → ℕ) (i : Fin n) ↦ path (u i.succ) - path (u i.castSucc))
        (Measure.pi fun i : Fin n ↦ poissonMeasure (r.toNNReal * (u i.succ - u i.castSucc)))
        (poissonProcessPathKernel r)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcan := isHomogeneousPoissonProcess_canonical
  let Φ : (ℕ → ℝ) → (ℝ≥0 → ℕ) :=
    fun e t ↦ TauCeti.Probability.renewalCountNat canExpInc (r.toNNReal * t) e
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun t ↦ hcan.measurable (r.toNNReal * t)
  have hker : poissonProcessPathKernel r = (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map Φ :=
    poissonProcessPathKernel_of_pos hr
  refine ⟨?_, fun a b hab ↦ ?_, fun n u hu ↦ ?_⟩
  · rw [hker, ae_map_iff hΦ.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    simpa [Φ] using hcan.ae_zero
  · rw [hker, ae_map_iff hΦ.aemeasurable
      (measurableSet_le (measurable_pi_apply a) (measurable_pi_apply b))]
    exact ae_of_all _ fun e ↦
      TauCeti.Probability.monotone_renewalCountNat canExpInc e (mul_le_mul_right hab r.toNNReal)
  · have hm_inc : Measurable (fun (path : ℝ≥0 → ℕ) (i : Fin n) ↦
        path (u i.succ) - path (u i.castSucc)) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (u i.succ)).sub (measurable_pi_apply (u i.castSucc))
    refine ⟨hm_inc.aemeasurable, ?_⟩
    rw [hker, Measure.map_map hm_inc hΦ]
    have hu' : Monotone (fun i : Fin (n + 1) ↦ r.toNNReal * u i) :=
      fun _ _ hab ↦ mul_le_mul_right (hu hab) r.toNNReal
    change (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map
      (fun e (i : Fin n) ↦ TauCeti.Probability.renewalCountNat canExpInc (r.toNNReal * u i.succ) e -
        TauCeti.Probability.renewalCountNat canExpInc (r.toNNReal * u i.castSucc) e) = _
    rw [(hcan.hasLaw_increments hu').map_eq]; congr 1; funext i; rw [one_mul, mul_tsub]

/-- Finite superposition of conditionally independent homogeneous Poisson processes: for `0 < s`
and `0 < x`, summing the first `s` paths of `iidPoissonProcessSeqKernel x` produces
`poissonProcessPathKernel (s * x)`. -/
theorem map_sum_iidPoissonProcessSeqKernel {s : ℕ} {x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    (iidPoissonProcessSeqKernel x).map (fun seq t ↦ ∑ j ∈ Finset.range s, seq j t) =
      poissonProcessPathKernel (s * x) := by
  have hsx : 0 < (s : ℝ) * x := mul_pos (Nat.cast_pos.mpr hs) hx
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Q := Measure.infinitePi (fun _ : ℕ ↦ poissonProcessPathKernel x)
  have hcan := isHomogeneousPoissonProcess_canonical
  obtain ⟨h0_single, hle_single, hinc_single⟩ := poissonProcessPathKernel_coord_props hx
  let S : ℝ≥0 → (ℕ → ℝ≥0 → ℕ) → ℕ := fun t seq ↦ ∑ j ∈ Finset.range s, seq j t
  let N_rhs : ℝ≥0 → (ℕ → ℝ) → ℕ :=
    fun t e ↦ TauCeti.Probability.renewalCountNat canExpInc (((s : ℝ) * x).toNNReal * t) e
  have heval_law (j : ℕ) : HasLaw (fun seq : ℕ → ℝ≥0 → ℕ ↦ seq j) (poissonProcessPathKernel x) Q :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonProcessPathKernel x) j).hasLaw
  have hS_zero : ∀ᵐ seq ∂Q, S 0 seq = 0 := by
    have hall : ∀ᵐ seq ∂Q, ∀ j ∈ Finset.range s, seq j 0 = 0 := by
      simp_rw [← Finset.mem_coe]; rw [ae_ball_iff (Finset.countable_toSet _)]
      exact fun j _ ↦ (ae_map_iff (measurable_pi_apply j).aemeasurable
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mp
          ((heval_law j).map_eq.symm ▸ h0_single)
    exact hall.mono fun _ hseq ↦ Finset.sum_eq_zero hseq
  have hS_mono_pair (a b : ℝ≥0) (hab : a ≤ b) :
      ∀ᵐ seq ∂Q, ∀ j ∈ Finset.range s, seq j a ≤ seq j b := by
    simp_rw [← Finset.mem_coe]; rw [ae_ball_iff (Finset.countable_toSet _)]
    exact fun j _ ↦ (ae_map_iff (measurable_pi_apply j).aemeasurable
      (measurableSet_le (measurable_pi_apply a) (measurable_pi_apply b))).mp
        ((heval_law j).map_eq.symm ▸ hle_single a b hab)
  have hS_grid (n : ℕ) {u : Fin (n + 1) → ℝ≥0} (hu : Monotone u) :
      HasLaw (fun seq (i : Fin n) ↦ S (u i.succ) seq - S (u i.castSucc) seq)
        (Measure.pi fun i : Fin n ↦
          poissonMeasure (((s : ℝ) * x).toNNReal * (u i.succ - u i.castSucc))) Q := by
    let Δ : ℕ → (ℕ → ℝ≥0 → ℕ) → (Fin n → ℕ) :=
      fun j seq i ↦ seq j (u i.succ) - seq j (u i.castSucc)
    have hproj_meas : Measurable (fun (path : ℝ≥0 → ℕ) (i : Fin n) ↦
        path (u i.succ) - path (u i.castSucc)) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (u i.succ)).sub (measurable_pi_apply (u i.castSucc))
    have hΔ_meas (j : ℕ) : Measurable (Δ j) := hproj_meas.comp (measurable_pi_apply j)
    have hΔ_indep : iIndepFun Δ Q :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ poissonProcessPathKernel x)
        (X := fun _ (path : ℝ≥0 → ℕ) (i : Fin n) ↦ path (u i.succ) - path (u i.castSucc))
        (fun _ ↦ hproj_meas)
    have hΔ_law (j : ℕ) : HasLaw (Δ j)
        (Measure.pi fun i : Fin n ↦ poissonMeasure (x.toNNReal * (u i.succ - u i.castSucc))) Q :=
      (hinc_single n (u := u) hu).comp (heval_law j)
    have hsum_law (m : ℕ) : HasLaw (∑ j ∈ Finset.range (m + 1), Δ j)
        (Measure.pi fun i : Fin n ↦
          poissonMeasure (((m + 1 : ℕ) : ℝ≥0) * (x.toNNReal * (u i.succ - u i.castSucc)))) Q := by
      induction m with
      | zero => simpa [Finset.range_one] using hΔ_law 0
      | succ m ih =>
        have hadd := (hΔ_indep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hΔ_meas j).aemeasurable)
          (s := Finset.range (m + 1)) Finset.notMem_range_self).hasLaw_add ih (hΔ_law (m + 1))
        rw [TauCeti.Probability.pi_poissonMeasure_conv_pi_poissonMeasure,
          show (fun i : Fin n ↦
              poissonMeasure (((m + 1 : ℕ) : ℝ≥0) * (x.toNNReal * (u i.succ - u i.castSucc)) +
                x.toNNReal * (u i.succ - u i.castSucc))) =
              fun i : Fin n ↦ poissonMeasure
                (((m + 1 + 1 : ℕ) : ℝ≥0) * (x.toNNReal * (u i.succ - u i.castSucc))) by
            funext i; congr 1; push_cast; ring,
          ← Finset.sum_range_succ] at hadd
        exact hadd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    have hsm := hsum_law m
    simp_rw [show ∀ d : ℝ≥0,
        ((m + 1 : ℕ) : ℝ≥0) * (x.toNNReal * d) = (((m + 1 : ℕ) : ℝ) * x).toNNReal * d from
      fun d ↦ by rw [← mul_assoc, Real.toNNReal_mul (Nat.cast_nonneg (m + 1)),
        Real.toNNReal_natCast]] at hsm
    refine hsm.congr ((ae_all_iff.mpr fun i : Fin n ↦
      hS_mono_pair (u i.castSucc) (u i.succ) (hu i.castSucc_le_succ)).mono fun seq hseq ↦ ?_)
    funext i; simp only [Finset.sum_apply]
    exact finset_sum_tsub_distrib (Finset.range (m + 1)) (hseq i)
  have hid := identDistrib_nat_process_of_grid_laws
    (fun t ↦ Finset.measurable_sum (Finset.range s) fun j _ ↦
      (measurable_pi_apply t).comp (measurable_pi_apply j))
    (fun t ↦ hcan.measurable (((s : ℝ) * x).toNNReal * t))
    hS_zero (hcan.ae_zero.mono fun _ h ↦ by simpa [N_rhs] using h)
    (fun a b hab ↦ (hS_mono_pair a b hab).mono fun _ hseq ↦ Finset.sum_le_sum hseq)
    (fun a b hab ↦ ae_of_all _ fun e ↦
      TauCeti.Probability.monotone_renewalCountNat canExpInc e (mul_le_mul_right hab _))
    (fun n u hu ↦ hS_grid n hu) (fun n u hu ↦ by
      have hsub := hcan.hasLaw_increments
        (u := fun i : Fin (n + 1) ↦ ((s : ℝ) * x).toNNReal * u i)
        (fun _ _ hab ↦ mul_le_mul_right (hu hab) _)
      rwa [show (fun i : Fin n ↦
          poissonMeasure (1 * (((s : ℝ) * x).toNNReal * u i.succ -
            ((s : ℝ) * x).toNNReal * u i.castSucc))) =
          fun i : Fin n ↦
            poissonMeasure (((s : ℝ) * x).toNNReal * (u i.succ - u i.castSucc)) by
        funext i; rw [one_mul, mul_tsub]] at hsub)
  rw [iidPoissonProcessSeqKernel_of_pos hx, poissonProcessPathKernel_of_pos hsx]
  exact hid.map_eq

end Papers.arxiv_2303_10226
