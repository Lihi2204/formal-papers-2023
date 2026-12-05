module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ahmadi Almasi, Hamid Jafarkhani,
   "Reconfigurable Intelligent Surface-Aided NOMA with Limited Feedback", arXiv:2301.13243 (v1),
   https://arxiv.org/abs/2301.13243. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13243.ChannelModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Exponential.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Independence.ConvolutionPower
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Exact Distributional Laws for RIS-Aided NOMA Channels

This module derives the exact probability laws of the direct Rayleigh channel gain $H_1 = |h_1|^2$,
the $N$-fold double-Rayleigh amplitude sum $z = \sum_{i=1}^N |h_{2,i}| |g_i|$, and the optimal
coherent RIS-aided channel gain $H_2 = z^2$ from proper complex Gaussian channel vectors
$h_1 \sim \mathcal{CN}(0, L_1)$, $\mathbf{h}_2 \sim \mathcal{CN}(\mathbf{0}, L_2 \mathbf{I}_N)$,
and $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, L_g \mathbf{I}_N)$ in Section II.A of Almasi and
Jafarkhani (`arXiv:2301.13243v1`).

## Main declarations

* `Papers.arxiv_2301_13243.hasLaw_scaled_properComplexGaussian`: scaling a standard proper
  complex Gaussian vector $\mathbf{z}' \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ by $\sqrt{L}$.
* `Papers.arxiv_2301_13243.hasLaw_directGain`,
  `Papers.arxiv_2301_13243.hasLaw_directGain_of_std`: exponential law $\mathrm{Exp}(1/L_1)$ of
  $H_1 = |h_1|^2$.
* `Papers.arxiv_2301_13243.hasLaw_doubleRayleighSum`: law of $z = \sum_{i=1}^N |h_{2,i}| |g_i|$
  with density `doubleRayleighSumPDF N L2 Lg`.
* `Papers.arxiv_2301_13243.hasLaw_risMaxGain`: law of $H_2 = z^2$ with density
  `risMaxGainPDF N L2 Lg`.

## Source correspondence

* `main.tex` (Section II.A, lines 132–145):
  - $H_1 = |h_1|^2$ and $f_{H_1}(H_1) = \frac{1}{L_1} e^{-H_1 / L_1}$: `hasLaw_directGain`,
    `hasLaw_directGain_of_std`.
  - $z = \sum_{i=1}^N |h_{2,i}| |g_i|$: `hasLaw_doubleRayleighSum`.
  - $H_2 = z^2$ and $f_{H_2}(H_2) = \frac{1}{2\sqrt{H_2}} f_z(\sqrt{H_2})$: `hasLaw_risMaxGain`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_13243

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Real
open scoped ENNReal NNReal Topology Matrix ComplexOrder

private lemma map_sqrt_mul_expMeasure_prod_expMeasure {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    ((expMeasure (1 / L2)).prod (expMeasure (1 / Lg))).map (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 * p.2)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (doubleRayleighPDF L2 Lg x)) := by
  set r2 : ℝ := 1 / L2
  set rg : ℝ := 1 / Lg
  have hr2 : 0 < r2 := by positivity
  have hrg : 0 < rg := by positivity
  have : IsProbabilityMeasure (expMeasure r2) := isProbabilityMeasure_expMeasure hr2
  have : IsProbabilityMeasure (expMeasure rg) := isProbabilityMeasure_expMeasure hrg
  let φ : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (p.1 * p.2)
  have hφ : Measurable φ := by fun_prop
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hφ hs, Measure.prod_apply (hs.preimage hφ),
    withDensity_apply _ hs]
  have hinner_meas : Measurable (fun u : ℝ ↦ (expMeasure rg) (Prod.mk u ⁻¹' (φ ⁻¹' s))) := by
    have hker : Measurable (fun p : ℝ × ℝ ↦ (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
      measurable_const.indicator (hs.preimage hφ)
    have h_eq : (fun u : ℝ ↦ (expMeasure rg) (Prod.mk u ⁻¹' (φ ⁻¹' s))) =
        fun u : ℝ ↦ ∫⁻ v : ℝ, (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v) ∂(expMeasure rg) := by
      funext u
      change (expMeasure rg) (Prod.mk u ⁻¹' (φ ⁻¹' s)) =
        ∫⁻ v : ℝ, (Prod.mk u ⁻¹' (φ ⁻¹' s)).indicator (fun _ ↦ (1 : ℝ≥0∞)) v ∂(expMeasure rg)
      rw [lintegral_indicator_const (measurable_prodMk_left (hs.preimage hφ)) 1, one_mul]
    rw [h_eq]
    exact hker.lintegral_prod_right'
  have hexp_r2 : exponentialPDF r2 = fun x ↦ ENNReal.ofReal (exponentialPDFReal r2 x) := rfl
  rw [expMeasure_eq_withDensity_restrict_Ioi r2, hexp_r2,
    lintegral_withDensity_eq_lintegral_mul₀
      (measurable_exponentialPDFReal r2).ennreal_ofReal.aemeasurable hinner_meas.aemeasurable]
  change ∫⁻ u in Ioi (0 : ℝ),
      exponentialPDF r2 u * (expMeasure rg) (Prod.mk u ⁻¹' (φ ⁻¹' s)) = _
  have hstep1 : ∀ u ∈ Ioi (0 : ℝ),
      (expMeasure rg) (Prod.mk u ⁻¹' (φ ⁻¹' s)) =
        ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * x / u) *
            ((s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) * exponentialPDF rg (x ^ 2 / u)) := by
    intro u (hu : 0 < u)
    rw [expMeasure_eq_withDensity_restrict_Ioi rg,
      withDensity_apply _ (measurable_prodMk_left (hs.preimage hφ)),
      ← lintegral_indicator (measurable_prodMk_left (hs.preimage hφ))]
    let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / u
    have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi 0 := by
      ext v
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨x, hx, rfl⟩
        dsimp [ψ]
        positivity
      · intro hv
        refine ⟨Real.sqrt (u * v), by positivity, ?_⟩
        dsimp [ψ]
        rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ hu.ne']
    have hψ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (2 * x / u) (Ioi 0) x := fun x _ ↦ by
      have hd : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / u) ((2 : ℝ) * x ^ (2 - 1) / u) (Ioi 0) x :=
        ((hasDerivAt_pow 2 x).div_const u).hasDerivWithinAt
      simpa [ψ] using hd
    have hψ_inj : InjOn ψ (Ioi 0) := by
      intro x (hx : 0 < x) y (hy : 0 < y) hxy
      dsimp [ψ] at hxy
      have hsq : x ^ 2 = y ^ 2 := mul_right_cancel₀ hu.ne' ((div_eq_div_iff hu.ne' hu.ne').1 hxy)
      exact (sq_eq_sq₀ hx.le hy.le).1 hsq
    have hpre_eq : ∫⁻ v in Ioi (0 : ℝ),
        (Prod.mk u ⁻¹' (φ ⁻¹' s)).indicator (exponentialPDF rg) v =
        ∫⁻ v in ψ '' Ioi (0 : ℝ),
          (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.sqrt (u * v))) * exponentialPDF rg v := by
      rw [hψ_img]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      by_cases hv : v ∈ Prod.mk u ⁻¹' (φ ⁻¹' s)
      · have hsv : Real.sqrt (u * v) ∈ s := hv
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hsv, one_mul]
      · have hsv : Real.sqrt (u * v) ∉ s := hv
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hsv, zero_mul]
    rw [hpre_eq, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hψ_deriv hψ_inj]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [abs_of_pos (by positivity)]
    have hsqrt_x : Real.sqrt (u * ψ x) = x := by
      dsimp [ψ]
      rw [mul_div_cancel₀ _ hu.ne', Real.sqrt_sq hx.le]
    rw [hsqrt_x]
  have hcongr1 : ∫⁻ u in Ioi (0 : ℝ),
      exponentialPDF r2 u * (expMeasure rg) (Prod.mk u ⁻¹' (φ ⁻¹' s)) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
        (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) *
          ENNReal.ofReal ((2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hexp_meas : Measurable fun x : ℝ ↦
        ENNReal.ofReal (2 * x / u) *
          ((s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) * exponentialPDF rg (x ^ 2 / u)) := by
      change Measurable fun x : ℝ ↦
        ENNReal.ofReal (2 * x / u) *
          ((s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) *
            ENNReal.ofReal (exponentialPDFReal rg (x ^ 2 / u)))
      exact (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (2 * x / u)).mul
        ((measurable_const.indicator hs).mul
          ((measurable_exponentialPDFReal rg).comp (by fun_prop)).ennreal_ofReal)
    rw [hstep1 u hu, ← lintegral_const_mul _ hexp_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [exponentialPDF_eq, exponentialPDF_eq, ite_eq_left hu.le,
      ite_eq_left (by positivity : 0 ≤ x ^ 2 / u)]
    have hprod_ofReal :
        ENNReal.ofReal (r2 * Real.exp (-(r2 * u))) *
          (ENNReal.ofReal (2 * x / u) * ENNReal.ofReal (rg * Real.exp (-(rg * (x ^ 2 / u))))) =
        ENNReal.ofReal ((2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : Real.exp (-(r2 * u)) * Real.exp (-(rg * (x ^ 2 / u))) =
          Real.exp (-(u / L2 + x ^ 2 / (Lg * u))) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [r2, rg]
        ring
      calc
        r2 * Real.exp (-(r2 * u)) * (2 * x / u * (rg * Real.exp (-(rg * (x ^ 2 / u)))))
          = (r2 * rg * (2 * x / u)) * (Real.exp (-(r2 * u)) * Real.exp (-(rg * (x ^ 2 / u)))) := by
              ring
        _ = (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u))) := by
              rw [hexp]
              dsimp [r2, rg]
              field_simp [hL2.ne', hLg.ne', hu.ne']
    calc
      ENNReal.ofReal (r2 * Real.exp (-(r2 * u))) *
          (ENNReal.ofReal (2 * x / u) *
            ((s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) *
              ENNReal.ofReal (rg * Real.exp (-(rg * (x ^ 2 / u))))))
        = (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) *
            (ENNReal.ofReal (r2 * Real.exp (-(r2 * u))) *
              (ENNReal.ofReal (2 * x / u) *
                ENNReal.ofReal (rg * Real.exp (-(rg * (x ^ 2 / u)))))) := by ring
      _ = (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) *
            ENNReal.ofReal ((2 * x / (L2 * Lg * u)) *
              Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))) := by rw [hprod_ofReal]
  rw [hcongr1, lintegral_lintegral_swap
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) *
        ENNReal.ofReal ((2 * p.2 / (L2 * Lg * p.1)) *
          Real.exp (-(p.1 / L2 + p.2 ^ 2 / (Lg * p.1))))).aemeasurable]
  have hcongr2 : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
      (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) *
        ENNReal.ofReal ((2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))) =
      ∫⁻ x in Ioi (0 : ℝ), s.indicator (fun y ↦ ENNReal.ofReal (doubleRayleighPDF L2 Lg y)) x := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop : Measurable fun u : ℝ ↦
      ENNReal.ofReal ((2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))))]
    have hint_u := integrableOn_doubleRayleighKernel hL2 hLg hx
    have hnn_u : 0 ≤ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))]
        fun u : ℝ ↦ (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, one_mul,
        doubleRayleighPDF_def, ite_eq_left hx]
    · simp [hxs]
  rw [hcongr2]
  have hfull : ∫⁻ x in Ioi (0 : ℝ),
      s.indicator (fun y ↦ ENNReal.ofReal (doubleRayleighPDF L2 Lg y)) x =
      ∫⁻ x : ℝ, s.indicator (fun y ↦ ENNReal.ofReal (doubleRayleighPDF L2 Lg y)) x := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < x
    · simp [hx]
    · have hxle : x ≤ 0 := not_lt.1 hx
      rw [Set.indicator_of_notMem (by simp [hx])]
      by_cases hxs : x ∈ s
      · simp [Set.indicator_of_mem hxs, doubleRayleighPDF_of_nonpos L2 Lg hxle]
      · simp [Set.indicator_of_notMem hxs]
  exact hfull.trans (lintegral_indicator hs _)

private lemma withDensity_conv_withDensity {f g : ℝ → ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_zero : ∀ x ≤ 0, f x = 0) (hg_zero : ∀ x ≤ 0, g x = 0)
    (hf_int : Integrable f) (hg_int : Integrable g)
    (hconv_int : ∀ z > 0, IntervalIntegrable (fun t ↦ f t * g (z - t)) volume 0 z) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∗
      (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      volume.withDensity (fun z ↦ ENNReal.ofReal
        (if 0 < z then ∫ t in (0 : ℝ)..z, f t * g (z - t) else 0)) := by
  have hfin_f : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
    rw [isFiniteMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_lt_top
  have hfin_g : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    rw [isFiniteMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    exact ENNReal.ofReal_lt_top
  have : SFinite (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := inferInstance
  have : SFinite (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := inferInstance
  refine Measure.ext fun s hs ↦ ?_
  let ind : ℝ → ℝ≥0∞ := s.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hind_meas : Measurable ind := measurable_const.indicator hs
  have hind : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∗
      volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) s =
      ∫⁻ x : ℝ, ind x ∂
        (volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∗
          volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    dsimp [ind]
    rw [lintegral_indicator_const hs 1, one_mul]
  rw [hind, Measure.lintegral_conv hind_meas, withDensity_apply _ hs]
  have hind_shift : ∀ t : ℝ, Measurable (fun y : ℝ ↦ ind (t + y)) := fun t ↦
    hind_meas.comp (measurable_const.add measurable_id)
  have houter_meas : Measurable (fun t : ℝ ↦
      ∫⁻ y : ℝ, ind (t + y) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    have h1 : Measurable (fun t : ℝ ↦ ∫⁻ y : ℝ, ind (t + y) * ENNReal.ofReal (g y)) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        ind (p.1 + p.2) * ENNReal.ofReal (g p.2)).lintegral_prod_right'
    have h2 : (fun t : ℝ ↦
        ∫⁻ y : ℝ, ind (t + y) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
        fun t : ℝ ↦ ∫⁻ y : ℝ, ind (t + y) * ENNReal.ofReal (g y) := by
      funext t
      rw [lintegral_withDensity_eq_lintegral_mul₀ hg_meas.ennreal_ofReal.aemeasurable
        (hind_shift t).aemeasurable]
      refine lintegral_congr fun y ↦ mul_comm _ _
    rw [h2]
    exact h1
  rw [lintegral_withDensity_eq_lintegral_mul₀ hf_meas.ennreal_ofReal.aemeasurable
    houter_meas.aemeasurable]
  simp only [Pi.mul_apply]
  have hstep1 : ∫⁻ t : ℝ, ENNReal.ofReal (f t) *
      (∫⁻ y : ℝ, ind (t + y) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) *
        ∫⁻ y in Ioi (0 : ℝ), ind (t + y) * ENNReal.ofReal (g y) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]
      congr 1
      rw [lintegral_withDensity_eq_lintegral_mul₀ hg_meas.ennreal_ofReal.aemeasurable
        (hind_shift t).aemeasurable,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : 0 < y
      · simp [hy, Pi.mul_apply, mul_comm]
      · rw [Set.indicator_of_notMem (by simp [hy]), Pi.mul_apply, hg_zero y (not_lt.1 hy)]
        simp
    · rw [Set.indicator_of_notMem (by simp [ht]), hf_zero t (not_lt.1 ht)]
      simp
  rw [hstep1]
  have hstep2 : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ y in Ioi (0 : ℝ), ind (t + y) * ENNReal.ofReal (g y) =
        ∫⁻ z in Ioi (0 : ℝ),
          (Ioo 0 z).indicator (fun w ↦ ind z * ENNReal.ofReal (g (z - w))) t := by
    intro t (ht : 0 < t)
    have himg : (fun y : ℝ ↦ t + y) '' Ioi (0 : ℝ) = Ioi t := by
      ext z
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨y, hy, rfl⟩
        linarith
      · intro htz
        exact ⟨z - t, sub_pos.2 htz, add_sub_cancel t z⟩
    have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ ↦ t + y) 1 (Ioi 0) y :=
      fun y _ ↦ ((hasDerivAt_id y).const_add t).hasDerivWithinAt
    have hinj : InjOn (fun y : ℝ ↦ t + y) (Ioi 0) := fun a _ b _ h ↦ add_left_cancel h
    have hshift : ∫⁻ y in Ioi (0 : ℝ), ind (t + y) * ENNReal.ofReal (g y) =
        ∫⁻ z in Ioi t, ind z * ENNReal.ofReal (g (z - t)) := by
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp [add_sub_cancel_left]
    rw [hshift, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun z ↦ ?_
    by_cases htz : t < z
    · have hz0 : 0 < z := ht.trans htz
      simp [htz, hz0, ht]
    · rw [Set.indicator_of_notMem (by simp [htz])]
      by_cases hz0 : 0 < z
      · simp [hz0, htz]
      · simp [hz0]
  have hcongr1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) *
      ∫⁻ y in Ioi (0 : ℝ), ind (t + y) * ENNReal.ofReal (g y) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ),
        (Ioo 0 z).indicator (fun w ↦ ind z * ENNReal.ofReal (f w * g (z - w))) t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hmeas_z : Measurable (fun z : ℝ ↦
        (Ioo 0 z).indicator (fun w ↦ ind z * ENNReal.ofReal (g (z - w))) t) := by
      have heq : (fun z : ℝ ↦
          (Ioo 0 z).indicator (fun w ↦ ind z * ENNReal.ofReal (g (z - w))) t) =
          (Ioi t).indicator (fun z ↦ ind z * ENNReal.ofReal (g (z - t))) := by
        funext z
        by_cases htz : t < z
        · have hmem : t ∈ Ioo (0 : ℝ) z := ⟨ht, htz⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem htz]
        · have hnmem : t ∉ Ioo (0 : ℝ) z := fun h ↦ htz h.2
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem htz]
      rw [heq]
      exact (hind_meas.mul
        (hg_meas.comp (measurable_id.sub measurable_const)).ennreal_ofReal).indicator
        measurableSet_Ioi
    rw [hstep2 t ht, ← lintegral_const_mul _ hmeas_z]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    by_cases htz : t ∈ Ioo (0 : ℝ) z
    · rw [Set.indicator_of_mem htz, Set.indicator_of_mem htz]
      have hmul : ENNReal.ofReal (f t) * ENNReal.ofReal (g (z - t)) =
          ENNReal.ofReal (f t * g (z - t)) :=
        (ENNReal.ofReal_mul (hf_nn t)).symm
      calc
        ENNReal.ofReal (f t) * (ind z * ENNReal.ofReal (g (z - t)))
          = ind z * (ENNReal.ofReal (f t) * ENNReal.ofReal (g (z - t))) := by ring
        _ = ind z * ENNReal.ofReal (f t * g (z - t)) := by rw [hmul]
    · simp [htz]
  have hker_meas : Measurable (fun p : ℝ × ℝ ↦
      (Ioo 0 p.2).indicator (fun w ↦ ind p.2 * ENNReal.ofReal (f w * g (p.2 - w))) p.1) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) p.2} := by
      simp only [mem_Ioo]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    refine Measurable.ite hset ?_ measurable_const
    exact (hind_meas.comp measurable_snd).mul
      ((hf_meas.comp measurable_fst).mul
        (hg_meas.comp (measurable_snd.sub measurable_fst))).ennreal_ofReal
  rw [hcongr1, lintegral_lintegral_swap hker_meas.aemeasurable]
  have hcongr2 : ∫⁻ z in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      (Ioo 0 z).indicator (fun w ↦ ind z * ENNReal.ofReal (f w * g (z - w))) t =
      ∫⁻ z in Ioi (0 : ℝ),
        s.indicator (fun w ↦ ENNReal.ofReal
          (if 0 < w then ∫ t in (0 : ℝ)..w, f t * g (w - t) else 0)) z := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have hsub_eq : ∫⁻ t in Ioi (0 : ℝ),
        (Ioo 0 z).indicator (fun w ↦ ind z * ENNReal.ofReal (f w * g (z - w))) t =
        ind z * ∫⁻ t in Ioc (0 : ℝ) z, ENNReal.ofReal (f t * g (z - t)) := by
      have hfg_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t * g (z - t))) :=
        (hf_meas.mul (hg_meas.comp (measurable_const.sub measurable_id))).ennreal_ofReal
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_const_mul _ hfg_meas,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) z
      · simp [ht, ht.1]
      · by_cases ht0 : 0 < t
        · simp [ht0, ht]
        · simp [ht0, ht]
    rw [hsub_eq]
    dsimp [ind]
    by_cases hzs : z ∈ s
    · rw [Set.indicator_of_mem hzs, Set.indicator_of_mem hzs, one_mul, ite_eq_left hz]
      have hint_z := (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).1 (hconv_int z hz)
      have hnn_z : 0 ≤ᶠ[ae (volume.restrict (Ioc (0 : ℝ) z))] fun t : ℝ ↦ f t * g (z - t) :=
        ae_of_all _ fun t ↦ mul_nonneg (hf_nn t) (hg_nn (z - t))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z hnn_z,
        ← intervalIntegral.integral_of_le hz.le]
    · simp [hzs]
  rw [hcongr2, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hs]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : 0 < z
  · simp [hz]
  · rw [Set.indicator_of_notMem (by simp [hz])]
    by_cases hzs : z ∈ s
    · simp [Set.indicator_of_mem hzs, hz]
    · simp [Set.indicator_of_notMem hzs]

private lemma convolutionPower_withDensity_doubleRayleighPDF {N : ℕ} (hN : 1 ≤ N)
    {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (doubleRayleighPDF L2 Lg x))).convolutionPower N =
      volume.withDensity (fun z ↦ ENNReal.ofReal (doubleRayleighSumPDF N L2 Lg z)) := by
  have h1_int := integrable_doubleRayleighPDF hL2 hLg
  have h1_fin : IsFiniteMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (doubleRayleighPDF L2 Lg x))) := by
    rw [isFiniteMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h1_int
        (ae_of_all _ (doubleRayleighPDF_nonneg hL2 hLg))]
    exact ENNReal.ofReal_lt_top
  have : SFinite (volume.withDensity (fun x ↦ ENNReal.ofReal (doubleRayleighPDF L2 Lg x))) :=
    inferInstance
  obtain ⟨M1, hM1_nn, hM1⟩ := doubleRayleighPDF_le_const hL2 hLg
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero =>
    rw [zero_add, Measure.convolutionPower_one]
    rfl
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [Nat.add_succ, Measure.convolutionPower_succ, ih hm1]
    obtain ⟨Mm, hMm_nn, hMm⟩ := doubleRayleighSumPDF_le_const (m + 1) hL2 hLg
    have hm_int : Integrable (doubleRayleighSumPDF (m + 1) L2 Lg) :=
      integrable_doubleRayleighSumPDF hm1 hL2 hLg
    have hconv_int : ∀ z > 0, IntervalIntegrable
        (fun t ↦ doubleRayleighSumPDF (m + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t))
        volume 0 z := by
      intro z hz
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]
      refine (integrableOn_const (C := Mm * M1) (hs := measure_Ioc_lt_top.ne)).mono'
        ((measurable_doubleRayleighSumPDF (m + 1) L2 Lg).mul
          ((measurable_doubleRayleighPDF L2 Lg).comp
            (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      rw [Real.norm_of_nonneg (mul_nonneg (doubleRayleighSumPDF_nonneg (m + 1) hL2 hLg t)
        (doubleRayleighPDF_nonneg hL2 hLg (z - t)))]
      exact mul_le_mul (hMm t) (hM1 (z - t)) (doubleRayleighPDF_nonneg hL2 hLg (z - t)) hMm_nn
    rw [withDensity_conv_withDensity
      (measurable_doubleRayleighSumPDF (m + 1) L2 Lg) (measurable_doubleRayleighPDF L2 Lg)
      (doubleRayleighSumPDF_nonneg (m + 1) hL2 hLg) (doubleRayleighPDF_nonneg hL2 hLg)
      (fun x hx ↦ doubleRayleighSumPDF_of_nonpos (m + 1) L2 Lg hx)
      (fun x hx ↦ doubleRayleighPDF_of_nonpos L2 Lg hx)
      hm_int h1_int hconv_int]
    rfl

private lemma map_sq_withDensity_doubleRayleighSumPDF (N : ℕ) (L2 Lg : ℝ) :
    (volume.withDensity (fun z ↦ ENNReal.ofReal (doubleRayleighSumPDF N L2 Lg z))).map
        (fun z : ℝ ↦ z ^ 2) =
      volume.withDensity (fun h ↦ ENNReal.ofReal (risMaxGainPDF N L2 Lg h)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ (hs.preimage (by fun_prop)),
    withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage (by fun_prop)),
    ← lintegral_indicator hs]
  have hrestrict : ∫⁻ z : ℝ,
      ((fun z : ℝ ↦ z ^ 2) ⁻¹' s).indicator
        (fun z ↦ ENNReal.ofReal (doubleRayleighSumPDF N L2 Lg z)) z =
      ∫⁻ z in Ioi (0 : ℝ),
        (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z ^ 2)) *
          ENNReal.ofReal (doubleRayleighSumPDF N L2 Lg z) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzs : z ^ 2 ∈ s
    · have hpre : z ∈ (fun z : ℝ ↦ z ^ 2) ⁻¹' s := hzs
      rw [Set.indicator_of_mem hpre]
      by_cases hz : 0 < z
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzs, one_mul]
      · rw [Set.indicator_of_notMem (by simp [hz]),
          doubleRayleighSumPDF_of_nonpos N L2 Lg (not_lt.1 hz), ENNReal.ofReal_zero]
    · have hpre : z ∉ (fun z : ℝ ↦ z ^ 2) ⁻¹' s := hzs
      rw [Set.indicator_of_notMem hpre]
      by_cases hz : 0 < z
      · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem hzs, zero_mul]
      · rw [Set.indicator_of_notMem (by simp [hz])]
  rw [hrestrict]
  have himg : Real.sqrt '' Ioi (0 : ℝ) = Ioi 0 := by
    ext z
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact Real.sqrt_pos.2 hh
    · intro hz
      exact ⟨z ^ 2, sq_pos_of_pos hz, Real.sqrt_sq hz.le⟩
  have hderiv : ∀ h ∈ Ioi (0 : ℝ),
      HasDerivWithinAt Real.sqrt (1 / (2 * Real.sqrt h)) (Ioi 0) h := fun h (hh : 0 < h) ↦
    (Real.hasDerivAt_sqrt hh.ne').hasDerivWithinAt
  have hinj : InjOn Real.sqrt (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦ by
    have h := congrArg (· ^ 2) hxy
    rwa [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at h
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun h ↦ ?_
  by_cases hh : 0 < h
  · rw [Set.indicator_of_mem hh, abs_of_pos (by positivity), Real.sq_sqrt hh.le]
    have hmul : ENNReal.ofReal (1 / (2 * Real.sqrt h)) *
        ENNReal.ofReal (doubleRayleighSumPDF N L2 Lg (Real.sqrt h)) =
        ENNReal.ofReal (doubleRayleighSumPDF N L2 Lg (Real.sqrt h) / (2 * Real.sqrt h)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    by_cases hhs : h ∈ s
    · rw [Set.indicator_of_mem hhs, Set.indicator_of_mem hhs,
        risMaxGainPDF_of_pos N L2 Lg hh, one_mul, hmul]
    · rw [Set.indicator_of_notMem hhs, Set.indicator_of_notMem hhs, zero_mul, mul_zero]
  · rw [Set.indicator_of_notMem (by simp [hh])]
    by_cases hhs : h ∈ s
    · rw [Set.indicator_of_mem hhs, risMaxGainPDF_of_nonpos N L2 Lg (not_lt.1 hh),
        ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hhs]

private lemma cov_re_im_eq_zero_of_ne {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Fin N → ℂ} {L : ℝ} (hL : 0 < L)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (Matrix.diagonal (fun _ : Fin N ↦ (L : ℂ)))) P)
    {i j : Fin N} (hij : i ≠ j) (a b : Fin 2) :
    cov[fun ω ↦ if a = 0 then (Z ω i).re else (Z ω i).im,
        fun ω ↦ if b = 0 then (Z ω j).re else (Z ω j).im; P] = 0 := by
  let C : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun _ : Fin N ↦ (L : ℂ))
  have hC : C.PosSemidef :=
    (Matrix.PosDef.diagonal (fun _ ↦ by simpa [Complex.pos_iff] using hL)).posSemidef
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hreal := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  let idx : Fin N → Fin 2 → Fin N ⊕ Fin N := fun k c ↦ if c = 0 then Sum.inl k else Sum.inr k
  have hcoord : ∀ k c, (fun ω ↦ if c = 0 then (Z ω k).re else (Z ω k).im) =
      (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ x (idx k c)) ∘
        (fun ω ↦ complexToRealEuclidean (Fin N) (Z ω)) := by
    intro k c
    funext ω
    fin_cases c <;> simp [idx]
  rw [hcoord i a, hcoord j b, hreal.covariance_comp (by fun_prop) (by fun_prop)]
  change cov[fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ x (idx i a),
      fun x ↦ x (idx j b);
      multivariateGaussian (complexToRealEuclidean (Fin N) 0)
        (complexGaussianRealCovariance C)] = 0
  rw [covariance_eval_multivariateGaussian hS (idx i a) (idx j b)]
  fin_cases a <;> fin_cases b <;> simp [idx, C, hij]

/-- Scaling a standard proper complex Gaussian vector
$\mathbf{z}' \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$
by $\sqrt{L}$ ($L \ge 0$) yields $\mathcal{CN}(\mathbf{0}, L \mathbf{I}_N)$. -/
theorem hasLaw_scaled_properComplexGaussian {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin N → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) :
    HasLaw (fun ω i ↦ (Real.sqrt L : ℂ) * Z ω i)
      (properComplexGaussianMeasure 0 (Matrix.diagonal (fun _ : Fin N ↦ (L : ℂ)))) P := by
  let M : Matrix (Fin N) (Fin N) ℂ := (Real.sqrt L : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).PosSemidef := Matrix.PosDef.one.posSemidef
  have haff := hZ.affine_properComplexGaussianMeasure h1 M 0
  have hmap : (fun ω ↦ M *ᵥ Z ω + 0) = (fun ω i ↦ (Real.sqrt L : ℂ) * Z ω i) := by
    funext ω i
    simp [M, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hcov : M * (1 : Matrix (Fin N) (Fin N) ℂ) * Mᴴ =
      Matrix.diagonal (fun _ : Fin N ↦ (L : ℂ)) := by
    ext i j
    simp only [M, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Complex.star_def, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, smul_eq_mul, mul_one]
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hL]
    · simp [hij]
  rw [hmap, hcov, Matrix.mulVec_zero, add_zero] at haff
  exact haff

/-- The direct BS-to-User 1 channel gain $H_1 = |h_1|^2$ for $h_1 \sim \mathcal{CN}(0, L_1)$
follows the exponential distribution $\mathrm{Exp}(1/L_1)$. -/
theorem hasLaw_directGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h1 : Ω → ℂ} {L1 : ℝ} (hL1 : 0 < L1)
    (hh1 : HasLaw h1
      ((properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal (fun _ : Unit ↦ (L1 : ℂ)))).map (fun f ↦ f ())) P) :
    HasLaw (fun ω ↦ ‖h1 ω‖ ^ 2) (expMeasure (1 / L1)) P := by
  let C : Matrix Unit Unit ℂ := Matrix.diagonal (fun _ : Unit ↦ (L1 : ℂ))
  have hC : C.PosSemidef :=
    (Matrix.PosDef.diagonal (fun _ ↦ by simpa [Complex.pos_iff] using hL1)).posSemidef
  have hmap : ((properComplexGaussianMeasure (0 : Unit → ℂ) C).map (fun f ↦ f ())).map
      (fun w : ℂ ↦ ‖w‖ ^ 2) = expMeasure (1 / L1) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun w : ℂ ↦ ‖w‖ ^ 2) ∘ fun f : Unit → ℂ ↦ f ()) =
        fun z : Unit → ℂ ↦ ‖z () - (0 : Unit → ℂ) ()‖ ^ 2 := by
      funext z
      simp
    rw [hcomp, map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC ()]
    simpa [C] using expMeasure_map_const_mul (r := 1) hL1
  exact (HasLaw.mk (by fun_prop : Measurable fun w : ℂ ↦ ‖w‖ ^ 2).aemeasurable hmap).comp hh1

/-- The direct channel gain $H_1 = |\sqrt{L_1} h_1'|^2$ for $h_1' \sim \mathcal{CN}(0, 1)$
follows $\mathrm{Exp}(1/L_1)$. -/
theorem hasLaw_directGain_of_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h1' : Ω → ℂ} {L1 : ℝ} (hL1 : 0 < L1)
    (hh1' : HasLaw h1'
      ((properComplexGaussianMeasure (0 : Unit → ℂ) 1).map (fun f ↦ f ())) P) :
    HasLaw (fun ω ↦ ‖(Real.sqrt L1 : ℂ) * h1' ω‖ ^ 2) (expMeasure (1 / L1)) P := by
  have hh1 : HasLaw (fun ω ↦ (Real.sqrt L1 : ℂ) * h1' ω)
      ((properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal (fun _ : Unit ↦ (L1 : ℂ)))).map (fun f ↦ f ())) P := by
    have h1 : (1 : Matrix Unit Unit ℂ).PosSemidef := Matrix.PosDef.one.posSemidef
    let M : Matrix Unit Unit ℂ := (Real.sqrt L1 : ℂ) • (1 : Matrix Unit Unit ℂ)
    have haff := map_affine_properComplexGaussianMeasure (0 : Unit → ℂ) h1 M 0
    have hcov : M * (1 : Matrix Unit Unit ℂ) * Mᴴ =
        Matrix.diagonal (fun _ : Unit ↦ (L1 : ℂ)) := by
      ext i j
      simp only [M, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Complex.star_def, Complex.conj_ofReal, ite_true, smul_eq_mul, mul_one]
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hL1.le]
    rw [Matrix.mulVec_zero, add_zero, hcov] at haff
    have hmap_eq : ((properComplexGaussianMeasure (0 : Unit → ℂ) 1).map (fun f ↦ f ())).map
        (fun w : ℂ ↦ (Real.sqrt L1 : ℂ) * w) =
        (properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.diagonal (fun _ : Unit ↦ (L1 : ℂ)))).map (fun f ↦ f ()) := by
      rw [← haff, Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext f
      simp [M, Matrix.mulVec, dotProduct]
    exact (HasLaw.mk (by fun_prop : Measurable fun w : ℂ ↦ (Real.sqrt L1 : ℂ) * w).aemeasurable
      hmap_eq).comp hh1'
  exact hasLaw_directGain hL1 hh1

/-- The $N$-fold double-Rayleigh amplitude sum $z = \sum_{i=1}^N |h_{2,i}| |g_i|$ for
independent proper complex Gaussian vectors
$\mathbf{h}_2 \sim \mathcal{CN}(\mathbf{0}, L_2 \mathbf{I}_N)$
and $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, L_g \mathbf{I}_N)$ has probability density
`doubleRayleighSumPDF N L2 Lg`. -/
theorem hasLaw_doubleRayleighSum {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h2 g : Ω → Fin N → ℂ} {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hh2 : HasLaw h2
      (properComplexGaussianMeasure 0 (Matrix.diagonal (fun _ : Fin N ↦ (L2 : ℂ)))) P)
    (hg : HasLaw g
      (properComplexGaussianMeasure 0 (Matrix.diagonal (fun _ : Fin N ↦ (Lg : ℂ)))) P)
    (hindep : IndepFun h2 g P) :
    HasLaw (fun ω ↦ doubleRayleighSum (h2 ω) (g ω))
      (volume.withDensity (fun z ↦ ENNReal.ofReal (doubleRayleighSumPDF N L2 Lg z))) P := by
  let C2 : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun _ : Fin N ↦ (L2 : ℂ))
  let Cg : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun _ : Fin N ↦ (Lg : ℂ))
  have hC2 : C2.PosSemidef :=
    (Matrix.PosDef.diagonal (fun _ ↦ by simpa [Complex.pos_iff] using hL2)).posSemidef
  have hCg : Cg.PosSemidef :=
    (Matrix.PosDef.diagonal (fun _ ↦ by simpa [Complex.pos_iff] using hLg)).posSemidef
  have hpair_gauss : HasGaussianLaw (fun ω ↦ (h2 ω, g ω)) P :=
    IndepFun.hasGaussianLaw hh2.hasGaussianLaw hg.hasGaussianLaw hindep
  let T : ((Fin N → ℂ) × (Fin N → ℂ)) →ₗ[ℝ] (Fin N → Fin 4 → ℝ) :=
    { toFun := fun p i k ↦
        match k with
        | ⟨0, _⟩ => (p.1 i).re
        | ⟨1, _⟩ => (p.1 i).im
        | ⟨2, _⟩ => (p.2 i).re
        | ⟨3, _⟩ => (p.2 i).im
      map_add' := fun p q ↦ by
        funext i k
        fin_cases k <;> simp
      map_smul' := fun r p ↦ by
        funext i k
        fin_cases k <;> simp }
  have hX_gauss : HasGaussianLaw (fun ω i (k : Fin 4) ↦ T (h2 ω, g ω) i k) P :=
    hpair_gauss.map_fun T.toContinuousLinearMap
  have hcov_zero : ∀ i j : Fin N, i ≠ j → ∀ k l : Fin 4,
      cov[fun ω ↦ T (h2 ω, g ω) i k, fun ω ↦ T (h2 ω, g ω) j l; P] = 0 := by
    intro i j hij k l
    have hmem_h2_re : ∀ m : Fin N, MemLp (fun ω ↦ (h2 ω m).re) 2 P := fun m ↦ by
      have hg_re := (hh2.hasGaussianLaw.eval m).map_fun Complex.reCLM
      exact hg_re.memLp_two
    have hmem_h2_im : ∀ m : Fin N, MemLp (fun ω ↦ (h2 ω m).im) 2 P := fun m ↦ by
      have hg_im := (hh2.hasGaussianLaw.eval m).map_fun Complex.imCLM
      exact hg_im.memLp_two
    have hmem_g_re : ∀ m : Fin N, MemLp (fun ω ↦ (g ω m).re) 2 P := fun m ↦ by
      have hg_re := (hg.hasGaussianLaw.eval m).map_fun Complex.reCLM
      exact hg_re.memLp_two
    have hmem_g_im : ∀ m : Fin N, MemLp (fun ω ↦ (g ω m).im) 2 P := fun m ↦ by
      have hg_im := (hg.hasGaussianLaw.eval m).map_fun Complex.imCLM
      exact hg_im.memLp_two
    fin_cases k <;> fin_cases l
    · exact cov_re_im_eq_zero_of_ne hL2 hh2 hij 0 0
    · exact cov_re_im_eq_zero_of_ne hL2 hh2 hij 0 1
    · exact (hindep.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z i).re)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z j).re)).covariance_eq_zero
        (hmem_h2_re i) (hmem_g_re j)
    · exact (hindep.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z i).re)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z j).im)).covariance_eq_zero
        (hmem_h2_re i) (hmem_g_im j)
    · exact cov_re_im_eq_zero_of_ne hL2 hh2 hij 1 0
    · exact cov_re_im_eq_zero_of_ne hL2 hh2 hij 1 1
    · exact (hindep.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z i).im)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z j).re)).covariance_eq_zero
        (hmem_h2_im i) (hmem_g_re j)
    · exact (hindep.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z i).im)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z j).im)).covariance_eq_zero
        (hmem_h2_im i) (hmem_g_im j)
    · exact (hindep.symm.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z i).re)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z j).re)).covariance_eq_zero
        (hmem_g_re i) (hmem_h2_re j)
    · exact (hindep.symm.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z i).re)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z j).im)).covariance_eq_zero
        (hmem_g_re i) (hmem_h2_im j)
    · exact cov_re_im_eq_zero_of_ne hLg hg hij 0 0
    · exact cov_re_im_eq_zero_of_ne hLg hg hij 0 1
    · exact (hindep.symm.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z i).im)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z j).re)).covariance_eq_zero
        (hmem_g_im i) (hmem_h2_re j)
    · exact (hindep.symm.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z i).im)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ (z j).im)).covariance_eq_zero
        (hmem_g_im i) (hmem_h2_im j)
    · exact cov_re_im_eq_zero_of_ne hLg hg hij 1 0
    · exact cov_re_im_eq_zero_of_ne hLg hg hij 1 1
  have hind_blocks : iIndepFun (fun i ω (k : Fin 4) ↦ T (h2 ω, g ω) i k) P :=
    HasGaussianLaw.iIndepFun_of_covariance_eval (X := fun i k ω ↦ T (h2 ω, g ω) i k)
      hX_gauss hcov_zero
  let ψ : (Fin 4 → ℝ) → ℝ := fun v ↦ Real.sqrt ((v 0 ^ 2 + v 1 ^ 2) * (v 2 ^ 2 + v 3 ^ 2))
  have hψ_meas : Measurable ψ := by fun_prop
  have hind_terms : iIndepFun (fun i ω ↦ ‖h2 ω i‖ * ‖g ω i‖) P := by
    have hcomp := hind_blocks.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)
    convert hcomp using 1
    funext i ω
    dsimp [ψ, T]
    have hnorm2 : (h2 ω i).re ^ 2 + (h2 ω i).im ^ 2 = ‖h2 ω i‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hnormg : (g ω i).re ^ 2 + (g ω i).im ^ 2 = ‖g ω i‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hnorm2, hnormg, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hterm_law : ∀ i : Fin N, HasLaw (fun ω ↦ ‖h2 ω i‖ * ‖g ω i‖)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (doubleRayleighPDF L2 Lg x))) P := by
    intro i
    have hU : HasLaw (fun ω ↦ ‖h2 ω i‖ ^ 2) (expMeasure (1 / L2)) P := by
      have h0 := hh2.norm_sq_sub_eval_properComplexGaussianMeasure hC2 i
      simpa [C2, expMeasure_map_const_mul (r := 1) hL2] using h0
    have hV : HasLaw (fun ω ↦ ‖g ω i‖ ^ 2) (expMeasure (1 / Lg)) P := by
      have h0 := hg.norm_sq_sub_eval_properComplexGaussianMeasure hCg i
      simpa [Cg, expMeasure_map_const_mul (r := 1) hLg] using h0
    have : IsProbabilityMeasure (expMeasure (1 / L2)) :=
      isProbabilityMeasure_expMeasure (by positivity)
    have : IsProbabilityMeasure P := hU.isProbabilityMeasure
    have hUV : IndepFun (fun ω ↦ ‖h2 ω i‖ ^ 2) (fun ω ↦ ‖g ω i‖ ^ 2) P :=
      hindep.comp (by fun_prop : Measurable fun z : Fin N → ℂ ↦ ‖z i‖ ^ 2)
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ ‖z i‖ ^ 2)
    have hprod := hUV.hasLaw_prod hU hV
    have hsqrt_law := (HasLaw.mk
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.sqrt (p.1 * p.2)).aemeasurable
      (map_sqrt_mul_expMeasure_prod_expMeasure hL2 hLg)).comp hprod
    convert hsqrt_law using 1
    funext ω
    dsimp only [Function.comp_def]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsum_law := hind_terms.hasLaw_sum_convolutionPower hterm_law
  rw [Fintype.card_fin, convolutionPower_withDensity_doubleRayleighPDF hN hL2 hLg] at hsum_law
  convert hsum_law using 1
  funext ω
  simp [doubleRayleighSum_def]

/-- The optimal coherent RIS-aided channel gain $H_2 = \left(\sum_{i=1}^N |h_{2,i}| |g_i|\right)^2$
has probability density `risMaxGainPDF N L2 Lg`. -/
theorem hasLaw_risMaxGain {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h2 g : Ω → Fin N → ℂ} {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hh2 : HasLaw h2
      (properComplexGaussianMeasure 0 (Matrix.diagonal (fun _ : Fin N ↦ (L2 : ℂ)))) P)
    (hg : HasLaw g
      (properComplexGaussianMeasure 0 (Matrix.diagonal (fun _ : Fin N ↦ (Lg : ℂ)))) P)
    (hindep : IndepFun h2 g P) :
    HasLaw (fun ω ↦ risMaxGain (h2 ω) (g ω))
      (volume.withDensity (fun h ↦ ENNReal.ofReal (risMaxGainPDF N L2 Lg h))) P := by
  have hz := hasLaw_doubleRayleighSum hN hL2 hLg hh2 hg hindep
  have hsq := (HasLaw.mk (by fun_prop : Measurable fun z : ℝ ↦ z ^ 2).aemeasurable
    (map_sq_withDensity_doubleRayleighSumPDF N L2 Lg)).comp hz
  convert hsq using 1
  funext ω
  simp [risMaxGain_def]

end Papers.arxiv_2301_13243
