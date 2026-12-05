module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Louis Krivine, "A note about
   Grothendieck's constant", arXiv:2306.00995, https://arxiv.org/abs/2306.00995v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00995.Defs

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Analytic Continuation and Integral Reduction for Krivine's Construction

Integral representations, complex analyticity on `unitStrip`, parity, evaluation at `t = i`,
and reduction of Krivine's three-dimensional sign correlation to `krivineReducedIntegral (2 * ε)`
for *"A note about Grothendieck's constant"* (`arXiv:2306.00995v1`) under standard Lean axioms.

## Main declarations

* `phiReal_eq_phiComplex`: agreement of `phiReal` and `phiComplex` on `(-1, 1)`.
* `analyticOnNhd_phiComplex`: complex analyticity of `phiComplex` on `unitStrip`.
* `phiComplex_neg`: oddness of `phiComplex n F G` on `unitStrip` for odd measurable `F, G`.
* `phiComplex_I_div_I_eq_phiIDivI`: real integral formula for `phiComplex n F G I / I`.
* `phiReal_krivine_eq_expectation`, `phiReal_krivine_eq_integral`: two-variable Gaussian
  expectation and Lebesgue integral formulas for `t ∈ (-1, 1)`.
* `phiIDivI_krivine_eq_krivineReducedIntegral`: analytic continuation and polar reduction to
  `krivineReducedIntegral (2 * ε)`.

## Source correspondence

* `main.tex:63-69`: `phiReal_eq_phiComplex`.
* `main.tex:70`: `analyticOnNhd_phiComplex`, `phiComplex_neg`.
* `main.tex:71-76`:
  `phiComplex_I_div_I_eq_phiIDivI`.
* `main.tex:87-97`:
  `phiReal_krivine_eq_expectation`, `phiReal_krivine_eq_integral`.
* `main.tex:98-107`:
  `phiIDivI_krivine_eq_krivineReducedIntegral`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Filter Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2306_00995

private abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev EProd (n : ℕ) := ESpace n × ESpace n

/-! ### Bivariate Gaussian density and `phiReal = phiComplex` on `(-1, 1)` -/

private lemma phiKernel_apply (n : ℕ) (F G : ESpace n → ℝ) (z : ℂ) (p : EProd n) :
    phiKernel n F G z p = ((Real.sign (F p.1) * Real.sign (G p.2) : ℝ) : ℂ) *
      Complex.exp (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) - 2 * z * (⟪p.1, p.2⟫_ℝ : ℂ)) /
        (2 * (1 - z ^ 2))) := rfl

private def bivPDFReal (t : ℝ) (q : ℝ × ℝ) : ℝ := (2 * Real.pi * Real.sqrt (1 - t ^ 2))⁻¹ *
  Real.exp (-(q.1 ^ 2 + q.2 ^ 2 - 2 * t * q.1 * q.2) / (2 * (1 - t ^ 2)))

private lemma bivPDFReal_nonneg (t : ℝ) (q : ℝ × ℝ) : 0 ≤ bivPDFReal t q := by
  unfold bivPDFReal; positivity

private lemma measurable_bivPDFReal (t : ℝ) : Measurable (bivPDFReal t) := by
  unfold bivPDFReal; fun_prop

private lemma gaussianPDFReal_mul_cond_eq_bivPDFReal {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1)
    (x y : ℝ) : gaussianPDFReal 0 1 x * gaussianPDFReal (t * x) ⟨1 - t ^ 2, by nlinarith⟩ y =
      bivPDFReal t (x, y) := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  simp only [gaussianPDFReal, bivPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * (1 - t ^ 2)))⁻¹ =
      (2 * Real.pi * Real.sqrt (1 - t ^ 2))⁻¹ := by
    rw [Real.sqrt_mul hpi, mul_inv_rev]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.sqrt (1 - t ^ 2))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.sqrt (1 - t ^ 2))⁻¹ := by ring
      _ = (2 * Real.pi * Real.sqrt (1 - t ^ 2))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hpi, ← mul_inv]
  have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (-(y - t * x) ^ 2 / (2 * (1 - t ^ 2))) =
      Real.exp (-(x ^ 2 + y ^ 2 - 2 * t * x * y) / (2 * (1 - t ^ 2))) := by
    rw [← Real.exp_add]; congr 1; have hne : 2 * (1 - t ^ 2) ≠ 0 := by positivity
    field_simp [hne]; ring
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
      ((Real.sqrt (2 * Real.pi * (1 - t ^ 2)))⁻¹ * Real.exp (-(y - t * x) ^ 2 / (2 * (1 - t ^ 2))))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * (1 - t ^ 2)))⁻¹) *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-(y - t * x) ^ 2 / (2 * (1 - t ^ 2)))) := by ring
    _ = _ := by rw [hsqrt, hexp]

private lemma bivariateStdGaussian_eq_withDensity {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    bivariateStdGaussian t =
      (volume : Measure (ℝ × ℝ)).withDensity (fun q ↦ ENNReal.ofReal (bivPDFReal t q)) := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - t ^ 2); set v : ℝ≥0 := ⟨1 - t ^ 2, hpos.le⟩
  have hv_ne : v ≠ 0 := fun hv0 ↦ hpos.ne' (congrArg NNReal.toReal hv0)
  have hs_sq : NNReal.mk (s ^ 2) (sq_nonneg s) * (1 : ℝ≥0) = v := by
    ext; change s ^ 2 * 1 = 1 - t ^ 2; rw [mul_one, Real.sq_sqrt hpos.le]
  apply Measure.ext_prod; intro S₁ S₂ hS₁ hS₂
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, t * p.1 + s * p.2)
  have hT_meas : Measurable T := by fun_prop
  rw [bivariateStdGaussian_def, Measure.map_apply hT_meas (hS₁.prod hS₂),
    Measure.prod_apply (hT_meas (hS₁.prod hS₂)), withDensity_apply _ (hS₁.prod hS₂)]
  have hslice : ∀ x : ℝ, (gaussianReal 0 1) (Prod.mk x ⁻¹' (T ⁻¹' (S₁ ×ˢ S₂))) =
      S₁.indicator (fun u ↦ ∫⁻ y in S₂, ENNReal.ofReal (gaussianPDFReal (t * u) v y)) x := by
    intro x; by_cases hx : x ∈ S₁
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' (T ⁻¹' (S₁ ×ˢ S₂)) = (fun u ↦ t * x + s * u) ⁻¹' S₂ := by
        ext u; simp [T, hx]
      have hmap : (gaussianReal 0 1).map (fun u ↦ t * x + s * u) = gaussianReal (t * x) v := by
        rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, hs_sq]
      rw [hpre, ← Measure.map_apply (by fun_prop) hS₂, hmap, gaussianReal_apply _ hv_ne S₂]; rfl
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' (T ⁻¹' (S₁ ×ˢ S₂)) = ∅ := by ext u; simp [T, hx]
      simp [hpre]
  simp_rw [hslice]
  have hg_meas :
      Measurable (fun u : ℝ ↦ ∫⁻ y in S₂, ENNReal.ofReal (gaussianPDFReal (t * u) v y)) :=
    (by fun_prop : Measurable (Function.uncurry fun u y : ℝ ↦
      ENNReal.ofReal (gaussianPDFReal (t * u) v y))).lintegral_prod_right'
  have hres : ((volume : Measure (ℝ × ℝ)).restrict (S₁ ×ˢ S₂)) =
      (volume.restrict S₁).prod (volume.restrict S₂) := (Measure.prod_restrict S₁ S₂).symm
  rw [lintegral_indicator hS₁, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 1) hg_meas hS₁,
    hres, lintegral_prod _ (measurable_bivPDFReal t).ennreal_ofReal.aemeasurable]
  refine setLIntegral_congr_fun hS₁ fun x _ ↦ ?_
  dsimp only [Pi.mul_apply, gaussianPDF_def]; rw [← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun hS₂ fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
    gaussianPDFReal_mul_cond_eq_bivPDFReal ht1 ht2 x y]

private lemma cexp_neg_div_two_mul_clog_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Complex.exp (-((n : ℂ) / 2) * Complex.log (x : ℂ)) =
      (((Real.sqrt x) ^ (-(n : ℤ)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_log hx.le, show -((n : ℂ) / 2) * (Real.log x : ℂ) =
      ((-(n : ℝ) * ((1 / 2 : ℝ) * Real.log x) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, zpow_neg, zpow_natCast,
    ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma measurable_sign_prod {n : ℕ} {F G : ESpace n → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun p : EProd n ↦ Real.sign (F p.1) * Real.sign (G p.2)) :=
  (TauCeti.measurable_real_sign.comp (hF.comp measurable_fst)).mul
    (TauCeti.measurable_real_sign.comp (hG.comp measurable_snd))

/-- For real correlations `t ∈ (-1, 1)`, the Gaussian expectation `(phiReal n F G t : ℂ)` agrees
with the complex Gaussian integral `phiComplex n F G t`. -/
theorem phiReal_eq_phiComplex {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    (phiReal n F G t : ℂ) = phiComplex n F G t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  let e : (Fin n → ℝ × ℝ) ≃ᵐ EProd n := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).trans
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
  have he_vol : MeasurePreserving e volume volume :=
    ((PiLp.volume_preserving_toLp (Fin n)).prod (PiLp.volume_preserving_toLp (Fin n))).comp
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n))
  let f : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (bivPDFReal t q)
  have hf_meas : Measurable f := (measurable_bivPDFReal t).ennreal_ofReal
  have hbiv : bivariateStdGaussian t = (volume : Measure (ℝ × ℝ)).withDensity f :=
    bivariateStdGaussian_eq_withDensity ht1 ht2
  let _ : SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity f) := by rw [← hbiv]; infer_instance
  have hpi : (Measure.pi fun _ : Fin n ↦ bivariateStdGaussian t) =
      (volume : Measure (Fin n → ℝ × ℝ)).withDensity (fun w ↦ ∏ i : Fin n, f (w i)) := by
    simp_rw [hbiv]; exact TauCeti.pi_withDensity (fun _ ↦ volume) (fun _ ↦ hf_meas)
  have hprod_meas : Measurable (fun w : Fin n → ℝ × ℝ ↦ ∏ i : Fin n, f (w i)) := by fun_prop
  rw [phiReal_def, jointBivariateStdGaussian_def]
  change (↑(∫ p, Real.sign (F p.1) * Real.sign (G p.2)
      ∂(Measure.pi fun _ : Fin n ↦ bivariateStdGaussian t).map e) : ℂ) = phiComplex n F G t
  rw [integral_map e.measurable.aemeasurable (measurable_sign_prod hF hG).aestronglyMeasurable,
    hpi, integral_withDensity_eq_integral_toReal_smul hprod_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top),
    ← he_vol.symm.integral_comp e.symm.measurableEmbedding
      (fun w : Fin n → ℝ × ℝ ↦ (∏ i : Fin n, f (w i)).toReal •
        (Real.sign (F (e w).1) * Real.sign (G (e w).2)))]
  have hker_real : (fun p : EProd n ↦ (∏ i : Fin n, f (e.symm p i)).toReal •
        (Real.sign (F (e (e.symm p)).1) * Real.sign (G (e (e.symm p)).2))) =
      fun p ↦ (2 * Real.pi * Real.sqrt (1 - t ^ 2)) ^ (-(n : ℤ)) * (Real.sign (F p.1) *
        Real.sign (G p.2) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 2 * t * ⟪p.1, p.2⟫_ℝ) /
          (2 * (1 - t ^ 2)))) := by
    funext p; rw [e.apply_symm_apply]
    have hsymm : ∀ i : Fin n, e.symm p i = (p.1 i, p.2 i) := fun _ ↦ rfl
    simp_rw [hsymm, f]; rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ bivPDFReal_nonneg t _),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ bivPDFReal_nonneg t _), smul_eq_mul]
    simp only [bivPDFReal]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum]
    have hzpow : ((2 * Real.pi * Real.sqrt (1 - t ^ 2))⁻¹) ^ n =
        (2 * Real.pi * Real.sqrt (1 - t ^ 2)) ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    have hnorm1 : ‖p.1‖ ^ 2 = ∑ i : Fin n, (p.1 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hnorm2 : ‖p.2‖ ^ 2 = ∑ i : Fin n, (p.2 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hinner : ⟪p.1, p.2⟫_ℝ = ∑ i : Fin n, p.1 i * p.2 i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hexp_sum : (∑ i : Fin n, -((p.1 i) ^ 2 + (p.2 i) ^ 2 - 2 * t * p.1 i * p.2 i) /
          (2 * (1 - t ^ 2))) =
        -(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 2 * t * ⟪p.1, p.2⟫_ℝ) / (2 * (1 - t ^ 2)) := by
      rw [hnorm1, hnorm2, hinner, ← Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib, neg_div, ← neg_div, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hzpow, hexp_sum]; ring
  rw [hker_real, integral_const_mul, Complex.ofReal_mul, ← integral_complex_ofReal]
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hpre : (((2 * Real.pi * Real.sqrt (1 - t ^ 2)) ^ (-(n : ℤ)) : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ (-(n : ℤ))) *
        Complex.exp (-((n : ℂ) / 2) * Complex.log ((1 : ℂ) - (t : ℂ) ^ 2)) := by
    rw [h1, cexp_neg_div_two_mul_clog_ofReal n hpos]; push_cast; rw [mul_zpow, mul_zpow]
  rw [phiComplex_def, hpre]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro p; dsimp only; rw [phiKernel_apply, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2; push_cast; ring

/-! ### Complex analyticity of Gaussian-type parametric integrals on `unitStrip` -/

private def quadExp (n : ℕ) (z : ℂ) (p : EProd n) : ℂ :=
  -(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) - 2 * z * (⟪p.1, p.2⟫_ℝ : ℂ)) / (2 * (1 - z ^ 2))

private def quadExpDeriv (n : ℕ) (z : ℂ) (p : EProd n) : ℂ :=
  ((‖p.1 + p.2‖ ^ 2 : ℝ) : ℂ) / 4 * ((1 + z) ^ 2)⁻¹ -
    ((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ) / 4 * ((1 - z) ^ 2)⁻¹

private lemma one_add_ne_zero_of_mem_unitStrip {z : ℂ} (hz : z ∈ unitStrip) : 1 + z ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; rw [mem_unitStrip_iff, abs_lt] at hz
  simp only [add_re, one_re, zero_re] at hre; linarith

private lemma one_sub_ne_zero_of_mem_unitStrip {z : ℂ} (hz : z ∈ unitStrip) : 1 - z ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; rw [mem_unitStrip_iff, abs_lt] at hz
  simp only [sub_re, one_re, zero_re] at hre; linarith

private lemma quadExp_eq_add_sub_form {n : ℕ} {z : ℂ} (hz : z ∈ unitStrip) (p : EProd n) :
    quadExp n z p = -(((‖p.1 + p.2‖ ^ 2 : ℝ) : ℂ) / 4 * (1 + z)⁻¹ +
      ((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ) / 4 * (1 - z)⁻¹) := by
  have h1 := one_add_ne_zero_of_mem_unitStrip hz; have h2 := one_sub_ne_zero_of_mem_unitStrip hz
  have h12 : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]; exact mul_ne_zero h2 h1
  have hsum : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = (‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2) / 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hdiff : ⟪p.1, p.2⟫_ℝ = (‖p.1 + p.2‖ ^ 2 - ‖p.1 - p.2‖ ^ 2) / 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  dsimp only [quadExp]; rw [hsum, hdiff]
  push_cast; field_simp [h1, h2, h12, mul_ne_zero two_ne_zero h12]; ring

private lemma quadExp_re_le {n : ℕ} {z : ℂ} {ρ R : ℝ}
    (hρ1 : |z.re| ≤ ρ) (hρ2 : ρ < 1) (hR : ‖z‖ ≤ R) (p : EProd n) :
    (quadExp n z p).re ≤ -((1 - ρ) / (2 * (1 + R) ^ 2)) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  have hz : z ∈ unitStrip := mem_unitStrip_iff.mpr (lt_of_le_of_lt hρ1 hρ2)
  have h1R_pos : 0 < 1 + R := by linarith [norm_nonneg z]
  have hz_abs := abs_le.mp hρ1
  have hre_add : 1 - ρ ≤ (1 + z).re := by simp only [add_re, one_re]; linarith
  have hre_sub : 1 - ρ ≤ (1 - z).re := by simp only [sub_re, one_re]; linarith
  have hnorm_add : ‖1 + z‖ ≤ 1 + R := (norm_add_le 1 z).trans (by simp only [norm_one]; linarith)
  have hnorm_sub : ‖1 - z‖ ≤ 1 + R := (norm_sub_le 1 z).trans (by simp only [norm_one]; linarith)
  have hinv_add : (1 - ρ) / (1 + R) ^ 2 ≤ ((1 + z)⁻¹).re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_le_div₀ (by linarith) hre_add
      (sq_pos_of_pos (norm_pos_iff.mpr (one_add_ne_zero_of_mem_unitStrip hz)))
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_add 2)
  have hinv_sub : (1 - ρ) / (1 + R) ^ 2 ≤ ((1 - z)⁻¹).re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_le_div₀ (by linarith) hre_sub
      (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_unitStrip hz)))
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2)
  rw [quadExp_eq_add_sub_form hz]
  have hc1 : (((‖p.1 + p.2‖ ^ 2 : ℝ) : ℂ) / 4) = (((‖p.1 + p.2‖ ^ 2 / 4 : ℝ)) : ℂ) := by
    push_cast; rfl
  have hc2 : (((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ) / 4) = (((‖p.1 - p.2‖ ^ 2 / 4 : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hc1, hc2, neg_re, add_re, re_ofReal_mul, re_ofReal_mul]
  have hpar : ‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 = 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have heq : ((1 - ρ) / (2 * (1 + R) ^ 2)) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) =
      (‖p.1 + p.2‖ ^ 2 / 4) * ((1 - ρ) / (1 + R) ^ 2) +
        (‖p.1 - p.2‖ ^ 2 / 4) * ((1 - ρ) / (1 + R) ^ 2) := by field_simp [h1R_pos.ne']; linarith
  linarith [mul_le_mul_of_nonneg_left hinv_add (by positivity : 0 ≤ ‖p.1 + p.2‖ ^ 2 / 4),
    mul_le_mul_of_nonneg_left hinv_sub (by positivity : 0 ≤ ‖p.1 - p.2‖ ^ 2 / 4)]

private lemma hasDerivAt_quadExp {n : ℕ} {z : ℂ} (hz : z ∈ unitStrip) (p : EProd n) :
    HasDerivAt (fun w ↦ quadExp n w p) (quadExpDeriv n z p) z := by
  have h1 := one_add_ne_zero_of_mem_unitStrip hz; have h2 := one_sub_ne_zero_of_mem_unitStrip hz
  have hd1 := (hasDerivAt_const z (1 : ℂ)).fun_add (hasDerivAt_id' z)
  have hd2 := (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id' z)
  have hcomb := (((hd1.fun_inv h1).const_mul (((‖p.1 + p.2‖ ^ 2 : ℝ) : ℂ) / 4)).fun_add
    ((hd2.fun_inv h2).const_mul (((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ) / 4))).fun_neg
  have heq : (fun w ↦ quadExp n w p) =ᶠ[𝓝 z] fun w ↦
      -(((‖p.1 + p.2‖ ^ 2 : ℝ) : ℂ) / 4 * (1 + w)⁻¹ +
        ((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ) / 4 * (1 - w)⁻¹) := by
    filter_upwards [isOpen_unitStrip.mem_nhds hz] with w hw using quadExp_eq_add_sub_form hw p
  refine (hcomb.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [quadExpDeriv]; field_simp [h1, h2]; ring

private lemma norm_quadExpDeriv_le {n : ℕ} {z : ℂ} {ρ : ℝ}
    (hρ1 : |z.re| ≤ ρ) (hρ2 : ρ < 1) (p : EProd n) :
    ‖quadExpDeriv n z p‖ ≤ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / (2 * (1 - ρ) ^ 2) := by
  have hρ_pos : 0 < 1 - ρ := by linarith
  have hz_abs := abs_le.mp hρ1
  have hn1 : 1 - ρ ≤ ‖1 + z‖ :=
    (by simp only [add_re, one_re]; linarith : 1 - ρ ≤ (1 + z).re).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm (1 + z)))
  have hn2 : 1 - ρ ≤ ‖1 - z‖ :=
    (by simp only [sub_re, one_re]; linarith : 1 - ρ ≤ (1 - z).re).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm (1 - z)))
  have hinv1 : ‖((1 + z) ^ 2)⁻¹‖ ≤ ((1 - ρ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (sq_pos_of_pos hρ_pos) (pow_le_pow_left₀ hρ_pos.le hn1 2)
  have hinv2 : ‖((1 - z) ^ 2)⁻¹‖ ≤ ((1 - ρ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (sq_pos_of_pos hρ_pos) (pow_le_pow_left₀ hρ_pos.le hn2 2)
  have hc1 : ‖(((‖p.1 + p.2‖ ^ 2 : ℝ) : ℂ) / 4)‖ = ‖p.1 + p.2‖ ^ 2 / 4 := by
    have h : (((‖p.1 + p.2‖ ^ 2 : ℝ) : ℂ) / 4) = (((‖p.1 + p.2‖ ^ 2 / 4 : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc2 : ‖(((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ) / 4)‖ = ‖p.1 - p.2‖ ^ 2 / 4 := by
    have h : (((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ) / 4) = (((‖p.1 - p.2‖ ^ 2 / 4 : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpar : ‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 = 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  dsimp only [quadExpDeriv]
  refine (norm_sub_le (((‖p.1 + p.2‖ ^ 2 : ℝ) : ℂ) / 4 * ((1 + z) ^ 2)⁻¹) _).trans ?_
  rw [norm_mul, norm_mul, hc1, hc2]
  refine (add_le_add (mul_le_mul_of_nonneg_left hinv1 (by positivity))
    (mul_le_mul_of_nonneg_left hinv2 (by positivity))).trans_eq ?_
  field_simp [hρ_pos.ne']; linarith [hpar]

private lemma integrable_exp_neg_mul_norm_sq_prod (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : EProd n ↦ Real.exp (-c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) := by
  have hpi : Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-c * (x i) ^ 2)) :=
    Integrable.fintype_prod (fun _ : Fin n ↦ integrable_exp_neg_mul_sq hc)
  have h1 : Integrable (fun x : ESpace n ↦ Real.exp (-c * ‖x‖ ^ 2)) := by
    refine (((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding).mpr hpi).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]; rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  refine (Integrable.mul_prod h1 h1).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

private lemma mul_exp_neg_le (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    u * Real.exp (-δ * u) ≤ (2 / δ) * Real.exp (-(δ / 2) * u) := by
  have h1 : (δ / 2) * u ≤ Real.exp ((δ / 2) * u) :=
    (add_one_le_exp ((δ / 2) * u)).trans' (by linarith)
  have h2 : u ≤ (2 / δ) * Real.exp ((δ / 2) * u) :=
    (by field_simp : u = (2 / δ) * ((δ / 2) * u)).trans_le
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma exists_closedBall_in_unitStrip {z₀ : ℂ} (hz₀ : z₀ ∈ unitStrip) :
    ∃ r ρ R : ℝ, 0 < r ∧ ρ < 1 ∧ 0 ≤ R ∧
      (∀ z ∈ Metric.closedBall z₀ r, |z.re| ≤ ρ ∧ ‖z‖ ≤ R ∧ z ∈ unitStrip) := by
  have hz₀' : |z₀.re| < 1 := mem_unitStrip_iff.mp hz₀
  let r : ℝ := (1 - |z₀.re|) / 2; let ρ : ℝ := (1 + |z₀.re|) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hρ : ρ < 1 := by dsimp only [ρ]; linarith
  refine ⟨r, ρ, ‖z₀‖ + r, hr, hρ, by positivity, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hdiff : |(z - z₀).re| ≤ r := (Complex.abs_re_le_norm (z - z₀)).trans hz
  simp only [sub_re] at hdiff
  have hre : |z.re| ≤ ρ := by
    have := abs_sub_abs_le_abs_sub z.re z₀.re
    dsimp only [r, ρ] at hdiff ⊢; linarith [abs_le.mp hdiff]
  have hnorm : ‖z‖ ≤ ‖z₀‖ + r :=
    (by ring_nf : ‖z‖ = ‖(z - z₀) + z₀‖).trans_le ((norm_add_le _ _).trans (by linarith))
  exact ⟨hre, hnorm, mem_unitStrip_iff.mpr (lt_of_le_of_lt hre hρ)⟩

private lemma integrable_and_analyticOnNhd_mul_exp_quadExp {α : Type*} [MeasureSpace α]
    {n : ℕ} {N : α → EProd n} (hN_int : ∀ {c : ℝ}, 0 < c →
      Integrable (fun a : α ↦ Real.exp (-c * (‖(N a).1‖ ^ 2 + ‖(N a).2‖ ^ 2))))
    {A A' : ℂ → α → ℂ} (hA_meas : ∀ z ∈ unitStrip,
      AEStronglyMeasurable (fun a ↦ A z a * Complex.exp (quadExp n z (N a))) volume)
    (hA'_meas : ∀ z₀ ∈ unitStrip, AEStronglyMeasurable
      (fun a ↦ A' z₀ a * Complex.exp (quadExp n z₀ (N a)) +
        A z₀ a * (Complex.exp (quadExp n z₀ (N a)) * quadExpDeriv n z₀ (N a))) volume)
    (hA_deriv : ∀ z ∈ unitStrip, ∀ a, HasDerivAt (fun w ↦ A w a) (A' z a) z)
    (hA_bound : ∀ {ρ R : ℝ}, ρ < 1 → ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      ∀ z, |z.re| ≤ ρ → ‖z‖ ≤ R → ∀ a, ‖A z a‖ ≤ M₀ ∧ ‖A' z a‖ ≤ M₁) :
    (∀ z ∈ unitStrip, Integrable (fun a ↦ A z a * Complex.exp (quadExp n z (N a)))) ∧
      AnalyticOnNhd ℂ (fun z ↦ ∫ a, A z a * Complex.exp (quadExp n z (N a))) unitStrip := by
  have hint : ∀ z ∈ unitStrip, Integrable (fun a ↦ A z a * Complex.exp (quadExp n z (N a))) := by
    intro z hz; have hz' : |z.re| < 1 := mem_unitStrip_iff.mp hz
    obtain ⟨M₀, _, hM₀, _, hM⟩ := hA_bound (R := ‖z‖) hz'
    have hδ : 0 < (1 - |z.re|) / (2 * (1 + ‖z‖) ^ 2) := by
      have : 0 < 1 - |z.re| := by linarith
      have : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
      positivity
    refine ((hN_int hδ).const_mul M₀).mono' (hA_meas z hz) (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [norm_mul, Complex.norm_exp]; exact mul_le_mul (hM z le_rfl le_rfl a).1
      (Real.exp_le_exp.mpr (quadExp_re_le le_rfl hz' le_rfl (N a))) (Real.exp_pos _).le hM₀
  refine ⟨hint, DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) isOpen_unitStrip⟩
  obtain ⟨r, ρ, R, hr, hρ, hR0, hball⟩ := exists_closedBall_in_unitStrip hz₀
  obtain ⟨M₀, M₁, hM₀, hM₁, hM⟩ := hA_bound (R := R) hρ
  let δ : ℝ := (1 - ρ) / (2 * (1 + R) ^ 2)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  let K' : ℂ → α → ℂ := fun z a ↦ A' z a * Complex.exp (quadExp n z (N a)) +
    A z a * (Complex.exp (quadExp n z (N a)) * quadExpDeriv n z (N a))
  let B : α → ℝ := fun a ↦ M₁ * Real.exp (-δ * (‖(N a).1‖ ^ 2 + ‖(N a).2‖ ^ 2)) +
    (M₀ * ((2 / δ) / (2 * (1 - ρ) ^ 2))) * Real.exp (-(δ / 2) * (‖(N a).1‖ ^ 2 + ‖(N a).2‖ ^ 2))
  have hB_int : Integrable B volume :=
    ((hN_int hδ).const_mul M₁).add ((hN_int (half_pos hδ)).const_mul _)
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun a ↦ A z a * Complex.exp (quadExp n z (N a))) volume := by
    filter_upwards [isOpen_unitStrip.mem_nhds hz₀] with z hz using hA_meas z hz
  have hderiv_pt : ∀ a, ∀ z ∈ Metric.closedBall z₀ r,
      HasDerivAt (fun w ↦ A w a * Complex.exp (quadExp n w (N a))) (K' z a) z := fun a z hz ↦
    (hA_deriv z (hball z hz).2.2 a).mul ((hasDerivAt_quadExp (hball z hz).2.2 (N a)).cexp)
  have hbound : ∀ a, ∀ z ∈ Metric.closedBall z₀ r, ‖K' z a‖ ≤ B a := by
    intro a z hz; obtain ⟨hz_re, hz_norm, _⟩ := hball z hz
    obtain ⟨hA0, hA1⟩ := hM z hz_re hz_norm a; set u : ℝ := ‖(N a).1‖ ^ 2 + ‖(N a).2‖ ^ 2
    have hexp_le : Real.exp (quadExp n z (N a)).re ≤ Real.exp (-δ * u) :=
      Real.exp_le_exp.mpr (quadExp_re_le hz_re hρ hz_norm (N a))
    have ht1 : ‖A' z a * Complex.exp (quadExp n z (N a))‖ ≤ M₁ * Real.exp (-δ * u) := by
      rw [norm_mul, Complex.norm_exp]; exact mul_le_mul hA1 hexp_le (Real.exp_pos _).le hM₁
    have ht2 : ‖A z a * (Complex.exp (quadExp n z (N a)) * quadExpDeriv n z (N a))‖ ≤
        (M₀ * ((2 / δ) / (2 * (1 - ρ) ^ 2))) * Real.exp (-(δ / 2) * u) := by
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hprod_le : Real.exp (quadExp n z (N a)).re * ‖quadExpDeriv n z (N a)‖ ≤
          ((2 / δ) / (2 * (1 - ρ) ^ 2)) * Real.exp (-(δ / 2) * u) := by
        refine (mul_le_mul hexp_le (norm_quadExpDeriv_le hz_re hρ (N a))
          (norm_nonneg _) (by positivity)).trans ?_
        rw [show Real.exp (-δ * u) * (u / (2 * (1 - ρ) ^ 2)) =
          (u * Real.exp (-δ * u)) / (2 * (1 - ρ) ^ 2) by ring]
        exact (div_le_div_of_nonneg_right (mul_exp_neg_le u hδ) (by positivity)).trans_eq (by ring)
      exact (mul_le_mul hA0 hprod_le (by positivity) hM₀).trans_eq (by ring)
    dsimp only [K', B]; exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.closedBall_mem_nhds z₀ hr)
    hF_meas (hint z₀ hz₀) (hA'_meas z₀ hz₀) (Filter.Eventually.of_forall hbound) hB_int
    (Filter.Eventually.of_forall hderiv_pt)).2).differentiableAt.differentiableWithinAt

private lemma integrable_and_analytic_phiKernel {n : ℕ} {F G : ESpace n → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    (∀ z ∈ unitStrip, Integrable (phiKernel n F G z)) ∧
      AnalyticOnNhd ℂ (fun z ↦ ∫ p, phiKernel n F G z p) unitStrip := by
  have hsign := measurable_sign_prod hF hG
  have hm1 : Measurable (fun p : EProd n ↦ ‖p.1‖) := continuous_norm.measurable.comp measurable_fst
  have hm2 : Measurable (fun p : EProd n ↦ ‖p.2‖) := continuous_norm.measurable.comp measurable_snd
  have hm3 : Measurable (fun p : EProd n ↦ ⟪p.1, p.2⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable
  have hm4 : Measurable (fun p : EProd n ↦ ‖p.1 + p.2‖) :=
    continuous_norm.measurable.comp (measurable_fst.add measurable_snd)
  have hm5 : Measurable (fun p : EProd n ↦ ‖p.1 - p.2‖) :=
    continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)
  exact integrable_and_analyticOnNhd_mul_exp_quadExp (N := id)
    (fun hc ↦ integrable_exp_neg_mul_norm_sq_prod n hc)
    (fun z _ ↦ (by dsimp only [quadExp, id_eq]; fun_prop : Measurable _).aestronglyMeasurable)
    (fun z₀ _ ↦ (by
      dsimp only [quadExp, quadExpDeriv, id_eq]; fun_prop : Measurable _).aestronglyMeasurable)
    (fun z _ _ ↦ hasDerivAt_const z _)
    (fun _ ↦ ⟨1, 0, zero_le_one, le_rfl, fun _ _ _ p ↦ ⟨by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_sign_le_one (F p.1), abs_sign_le_one (G p.2),
        abs_nonneg (Real.sign (F p.1)), abs_nonneg (Real.sign (G p.2))], by simp⟩⟩)

/-- On the open strip `unitStrip = {z : ℂ | |z.re| < 1}`, `phiComplex n F G` is complex-analytic
(`AnalyticOnNhd ℂ`). -/
theorem analyticOnNhd_phiComplex {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) : AnalyticOnNhd ℂ (phiComplex n F G) unitStrip := by
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 - z ^ 2) unitStrip :=
    analyticOnNhd_const.sub (analyticOnNhd_id.pow 2)
  have hlog : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.log (1 - z ^ 2)) unitStrip :=
    fun z hz ↦ (h1 z hz).clog (one_sub_sq_mem_slitPlane_of_mem_unitStrip hz)
  have hpre : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((2 * Real.pi : ℂ) ^ (-(n : ℤ))) *
        Complex.exp (-((n : ℂ) / 2) * Complex.log (1 - z ^ 2))) unitStrip :=
    analyticOnNhd_const.mul (fun z hz ↦ (analyticOnNhd_const.mul hlog z hz).cexp)
  exact hpre.mul (integrable_and_analytic_phiKernel hF hG).2

/-! ### Parity (`phiComplex_neg`) and evaluation at `t = i` (`phiComplex_I_div_I_eq_phiIDivI`) -/

private lemma integral_phiKernel_eq_integral_sinh {n : ℕ} {F G : ESpace n → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_odd : ∀ x, F (-x) = -F x) (hG_odd : ∀ y, G (-y) = -G y) {z : ℂ} (hz : z ∈ unitStrip) :
    ∫ p, phiKernel n F G z p = ∫ p : EProd n, ((Real.sign (F p.1) * Real.sign (G p.2) : ℝ) : ℂ) *
      Complex.exp (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) / (2 * (1 - z ^ 2)))) *
      Complex.sinh (z * (⟪p.1, p.2⟫_ℝ : ℂ) / (1 - z ^ 2)) := by
  let e₁ : EProd n ≃ᵐ EProd n :=
    (MeasurableEquiv.neg (ESpace n)).prodCongr (MeasurableEquiv.refl (ESpace n))
  let e₂ : EProd n ≃ᵐ EProd n :=
    (MeasurableEquiv.refl (ESpace n)).prodCongr (MeasurableEquiv.neg (ESpace n))
  let e₃ : EProd n ≃ᵐ EProd n :=
    (MeasurableEquiv.neg (ESpace n)).prodCongr (MeasurableEquiv.neg (ESpace n))
  have mp_neg : MeasurePreserving (MeasurableEquiv.neg (ESpace n)) volume volume :=
    Measure.measurePreserving_neg volume
  have mp₁ : MeasurePreserving e₁ volume volume := mp_neg.prod (MeasurePreserving.id volume)
  have mp₂ : MeasurePreserving e₂ volume volume := (MeasurePreserving.id volume).prod mp_neg
  have mp₃ : MeasurePreserving e₃ volume volume := mp_neg.prod mp_neg
  have hint := (integrable_and_analytic_phiKernel hF hG).1 z hz
  have hint₁ := (mp₁.integrable_comp_emb e₁.measurableEmbedding).mpr hint
  have hint₂ := (mp₂.integrable_comp_emb e₂.measurableEmbedding).mpr hint
  have hint₃ := (mp₃.integrable_comp_emb e₃.measurableEmbedding).mpr hint
  have hsplit : (∫ p, ((phiKernel n F G z p + phiKernel n F G z (e₁ p)) +
        (phiKernel n F G z (e₂ p) + phiKernel n F G z (e₃ p)))) =
      4 * ∫ p, phiKernel n F G z p := by
    have h1 := integral_add (hint.add hint₁) (hint₂.add hint₃)
    have h2 := integral_add hint hint₁; have h3 := integral_add hint₂ hint₃
    dsimp only [Pi.add_apply, Function.comp_def] at h1 h2 h3
    rw [h1, h2, h3, mp₁.integral_comp e₁.measurableEmbedding _,
      mp₂.integral_comp e₂.measurableEmbedding _, mp₃.integral_comp e₃.measurableEmbedding _]; ring
  rw [show ∫ p, phiKernel n F G z p = (1 / 4 : ℂ) * ∫ p,
        ((phiKernel n F G z p + phiKernel n F G z (e₁ p)) +
          (phiKernel n F G z (e₂ p) + phiKernel n F G z (e₃ p))) by rw [hsplit]; ring,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  change (1 / 4 : ℂ) * ((phiKernel n F G z p + phiKernel n F G z (-p.1, p.2)) +
      (phiKernel n F G z (p.1, -p.2) + phiKernel n F G z (-p.1, -p.2))) = _
  simp_rw [phiKernel_apply]
  have hsF : Real.sign (F (-p.1)) = -Real.sign (F p.1) := by rw [hF_odd, Real.sign_neg]
  have hsG : Real.sign (G (-p.2)) = -Real.sign (G p.2) := by rw [hG_odd, Real.sign_neg]
  simp_rw [hsF, hsG, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  have h12 : 1 - z ^ 2 ≠ 0 := fun h0 ↦ (one_sub_sq_re_pos_of_mem_unitStrip hz).ne' (by simp [h0])
  set A : ℂ := -(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) / (2 * (1 - z ^ 2)))
  set B : ℂ := z * (⟪p.1, p.2⟫_ℝ : ℂ) / (1 - z ^ 2)
  have hexp1 : -(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) - 2 * z * (⟪p.1, p.2⟫_ℝ : ℂ)) /
      (2 * (1 - z ^ 2)) = A + B := by dsimp only [A, B]; field_simp [h12]; ring
  have hexp2 : -(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) - 2 * z * ((-⟪p.1, p.2⟫_ℝ : ℝ) : ℂ)) /
      (2 * (1 - z ^ 2)) = A + -B := by dsimp only [A, B]; push_cast; field_simp [h12]; ring
  have hsinhB : Complex.exp B - Complex.exp (-B) = 2 * Complex.sinh B := by
    calc Complex.exp B - Complex.exp (-B)
        = (Complex.sinh B + Complex.cosh B) + (Complex.sinh B - Complex.cosh B) := by
          rw [Complex.sinh_add_cosh, Complex.sinh_sub_cosh]; ring
      _ = 2 * Complex.sinh B := by ring
  rw [hexp1, hexp2, Complex.exp_add, Complex.exp_add]; push_cast
  calc (1 / 4 : ℂ) * (((F p.1).sign * (G p.2).sign * (Complex.exp A * Complex.exp B) +
        -(F p.1).sign * (G p.2).sign * (Complex.exp A * Complex.exp (-B))) +
        ((F p.1).sign * -(G p.2).sign * (Complex.exp A * Complex.exp (-B)) +
          -(F p.1).sign * -(G p.2).sign * (Complex.exp A * Complex.exp B)))
      = (F p.1).sign * (G p.2).sign * Complex.exp A *
          ((Complex.exp B - Complex.exp (-B)) / 2) := by ring
    _ = (F p.1).sign * (G p.2).sign * Complex.exp A * Complex.sinh B := by rw [hsinhB]; ring

/-- For odd measurable functions `F` and `G`, `phiComplex n F G` is odd on `unitStrip`. -/
theorem phiComplex_neg {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_odd : ∀ x, F (-x) = -F x) (hG_odd : ∀ y, G (-y) = -G y)
    {z : ℂ} (hz : z ∈ unitStrip) : phiComplex n F G (-z) = -phiComplex n F G z := by
  have hz_neg : -z ∈ unitStrip := by rw [mem_unitStrip_iff] at hz ⊢; simpa using hz
  rw [phiComplex_def, phiComplex_def,
    integral_phiKernel_eq_integral_sinh hF hG hF_odd hG_odd hz_neg,
    integral_phiKernel_eq_integral_sinh hF hG hF_odd hG_odd hz]; simp only [neg_sq]
  have hcongr : (∫ p : EProd n, ((Real.sign (F p.1) * Real.sign (G p.2) : ℝ) : ℂ) *
        Complex.exp (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) / (2 * (1 - z ^ 2)))) *
        Complex.sinh (-z * (⟪p.1, p.2⟫_ℝ : ℂ) / (1 - z ^ 2))) =
      -(∫ p : EProd n, ((Real.sign (F p.1) * Real.sign (G p.2) : ℝ) : ℂ) *
        Complex.exp (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) / (2 * (1 - z ^ 2)))) *
        Complex.sinh (z * (⟪p.1, p.2⟫_ℝ : ℂ) / (1 - z ^ 2))) := by
    rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [show -z * (⟪p.1, p.2⟫_ℝ : ℂ) / (1 - z ^ 2) =
      -(z * (⟪p.1, p.2⟫_ℝ : ℂ) / (1 - z ^ 2)) by ring, Complex.sinh_neg]; ring
  rw [hcongr]; ring

/-- At `z = i`, `phiComplex n F G I / I` equals `(phiIDivI n F G : ℂ)`. -/
theorem phiComplex_I_div_I_eq_phiIDivI {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_odd : ∀ x, F (-x) = -F x) (hG_odd : ∀ y, G (-y) = -G y) :
    phiComplex n F G Complex.I / Complex.I = (phiIDivI n F G : ℂ) := by
  have hI : Complex.I ∈ unitStrip := by rw [mem_unitStrip_iff]; simp
  rw [phiComplex_def, integral_phiKernel_eq_integral_sinh hF hG hF_odd hG_odd hI]
  have h1I : (1 : ℂ) - Complex.I ^ 2 = ((2 : ℝ) : ℂ) := by simp [Complex.I_sq]; norm_num
  have hpre : ((2 * Real.pi : ℂ) ^ (-(n : ℤ))) *
      Complex.exp (-((n : ℂ) / 2) * Complex.log ((1 : ℂ) - Complex.I ^ 2)) =
      (((2 * Real.pi * Real.sqrt 2) ^ (-(n : ℤ)) : ℝ) : ℂ) := by
    rw [h1I, cexp_neg_div_two_mul_clog_ofReal n two_pos]; push_cast; rw [← mul_zpow]
  let gR : EProd n → ℝ := fun p ↦ Real.sign (F p.1) * Real.sign (G p.2) *
    Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4) * Real.sin (⟪p.1, p.2⟫_ℝ / 2)
  have hint_congr : (∫ p : EProd n, ((Real.sign (F p.1) * Real.sign (G p.2) : ℝ) : ℂ) *
        Complex.exp (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) / (2 * (1 - Complex.I ^ 2)))) *
        Complex.sinh (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) / (1 - Complex.I ^ 2))) =
      Complex.I * Complex.ofReal (∫ p, gR p) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only [gR]; rw [h1I]
    have hexp : Complex.exp (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) / (2 * ((2 : ℝ) : ℂ)))) =
        (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4) : ℂ) := by
      symm; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hsinh : Complex.sinh (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) / ((2 : ℝ) : ℂ)) =
        (Real.sin (⟪p.1, p.2⟫_ℝ / 2) : ℂ) * Complex.I := by
      rw [show Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) / ((2 : ℝ) : ℂ) =
        ((⟪p.1, p.2⟫_ℝ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.sinh_mul_I, Complex.ofReal_sin]
    rw [hexp, hsinh]; push_cast; ring
  rw [hpre, hint_congr, phiIDivI_def]
  change (((2 * Real.pi * Real.sqrt 2) ^ (-(n : ℤ)) : ℝ) : ℂ) *
      (Complex.I * Complex.ofReal (∫ p, gR p)) / Complex.I =
    Complex.ofReal ((2 * Real.pi * Real.sqrt 2) ^ (-(n : ℤ)) * ∫ p, gR p)
  rw [Complex.ofReal_mul]; field_simp [Complex.I_ne_zero]

/-! ### Krivine's `n = 3` Gaussian sign correlation for `t ∈ (-1, 1)` -/

private lemma integral_sign_krivine_slice {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) (α β : ℝ) :
    ∫ r : (ℝ × ℝ) × (ℝ × ℝ), Real.sign (r.1.1 * Real.cos α + r.2.1 * Real.sin α) *
        Real.sign (r.1.2 * Real.cos β - r.2.2 * Real.sin β)
        ∂((bivariateStdGaussian t).prod (bivariateStdGaussian t)) =
      (2 / Real.pi) * Real.arcsin (t * Real.cos (α + β)) := by
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hts : t ^ 2 + s ^ 2 = 1 := by dsimp only [s]; rw [Real.sq_sqrt (by nlinarith)]; ring
  let b : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.1, t * u.1 + s * u.2)
  have hb_mp : MeasurePreserving b
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (bivariateStdGaussian t) := ⟨by fun_prop, rfl⟩
  let Φ : ESpace 4 → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun g ↦ Prod.map b b (TauCeti.finFourArrowPairPair (WithLp.ofLp g))
  have hmp_ofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin 4 → ℝ)) (stdGaussian (ESpace 4))
      (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1) :=
    ⟨(PiLp.continuous_ofLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable, by
      rw [← map_pi_eq_stdGaussian, Measure.map_map
        (PiLp.continuous_ofLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable
        (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable]; exact Measure.map_id⟩
  have hmp_Φ : MeasurePreserving Φ (stdGaussian (ESpace 4))
      ((bivariateStdGaussian t).prod (bivariateStdGaussian t)) :=
    ((hb_mp.prod hb_mp).comp
      (TauCeti.measurePreserving_finFourArrowPairPair (gaussianReal 0 1))).comp hmp_ofLp
  let h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r ↦ Real.sign (r.1.1 * Real.cos α + r.2.1 * Real.sin α) *
    Real.sign (r.1.2 * Real.cos β - r.2.2 * Real.sin β)
  have hh_meas : Measurable h := (TauCeti.measurable_real_sign.comp (by fun_prop)).mul
    (TauCeti.measurable_real_sign.comp (by fun_prop))
  rw [← hmp_Φ.map_eq, integral_map hmp_Φ.measurable.aemeasurable hh_meas.aestronglyMeasurable]
  let v : ESpace 4 := WithLp.toLp 2 ![Real.cos α, Real.sin α, 0, 0]
  let v' : ESpace 4 :=
    WithLp.toLp 2 ![t * Real.cos β, -t * Real.sin β, s * Real.cos β, -s * Real.sin β]
  have hv_norm : ‖v‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [v, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg v]
  have hv'_norm : ‖v'‖ = 1 := by
    have hv'_sq : ‖v'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [v', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Real.norm_eq_abs, sq_abs]
      calc (t * Real.cos β) ^ 2 + (-t * Real.sin β) ^ 2 +
            (s * Real.cos β) ^ 2 + (-s * Real.sin β) ^ 2
          = (t ^ 2 + s ^ 2) * (Real.cos β ^ 2 + Real.sin β ^ 2) := by ring
        _ = 1 := by rw [hts, Real.cos_sq_add_sin_sq, mul_one]
    nlinarith [norm_nonneg v']
  have hinner_vv' : ⟪v, v'⟫_ℝ = t * Real.cos (α + β) := by
    rw [PiLp.inner_apply, Fin.sum_univ_four, Real.cos_add]; simp [v, v']; ring
  have hfun : (fun g : ESpace 4 ↦ h (Φ g)) =
      fun g ↦ Real.sign ⟪v, g⟫_ℝ * Real.sign ⟪v', g⟫_ℝ := by
    funext g
    have hg1 : ⟪v, g⟫_ℝ = g 0 * Real.cos α + g 1 * Real.sin α := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [v]
    have hg2 : ⟪v', g⟫_ℝ =
        (t * g 0 + s * g 2) * Real.cos β - (t * g 1 + s * g 3) * Real.sin β := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [v']; ring
    dsimp only [h, Φ]; rw [TauCeti.finFourArrowPairPair_apply, hg1, hg2]; rfl
  rw [hfun, integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one hv_norm hv'_norm,
    hinner_vv']

/-- For `t ∈ (-1, 1)`, Krivine's three-variable Gaussian sign correlation equals the expectation of
`(2 / π) arcsin(t cos(ε (X₀² + Y₀² - 2)))` under `bivariateStdGaussian t`. -/
theorem phiReal_krivine_eq_expectation (ε : ℝ) {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    phiReal 3 (krivineF ε) (krivineG ε) t =
      (2 / Real.pi) *
        ∫ p : ℝ × ℝ,
          Real.arcsin (t * Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2)))
            ∂(bivariateStdGaussian t) := by
  let L : (Fin 3 → ℝ × ℝ) → EProd 3 :=
    fun w ↦ (WithLp.toLp 2 (fun i ↦ (w i).1), WithLp.toLp 2 (fun i ↦ (w i).2))
  have hL_meas : Measurable L :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))).prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)))
  have hsign_meas := measurable_sign_prod (measurable_krivineF ε) (measurable_krivineG ε)
  rw [phiReal_def, jointBivariateStdGaussian_def,
    integral_map hL_meas.aemeasurable hsign_meas.aestronglyMeasurable]
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    Real.sign (q.2.1.1 * Real.cos (ε * (q.1.1 ^ 2 - 1)) +
      q.2.2.1 * Real.sin (ε * (q.1.1 ^ 2 - 1))) *
      Real.sign (q.2.1.2 * Real.cos (ε * (q.1.2 ^ 2 - 1)) -
        q.2.2.2 * Real.sin (ε * (q.1.2 ^ 2 - 1)))
  have hΨ_meas : Measurable Ψ := (TauCeti.measurable_real_sign.comp (by fun_prop)).mul
    (TauCeti.measurable_real_sign.comp (by fun_prop))
  let μB := bivariateStdGaussian t
  have hΨ_int : Integrable Ψ (μB.prod (μB.prod μB)) := by
    refine Integrable.of_bound hΨ_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Ψ]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_sign_le_one (q.2.1.1 * Real.cos (ε * (q.1.1 ^ 2 - 1)) +
        q.2.2.1 * Real.sin (ε * (q.1.1 ^ 2 - 1))),
      abs_sign_le_one (q.2.1.2 * Real.cos (ε * (q.1.2 ^ 2 - 1)) -
        q.2.2.2 * Real.sin (ε * (q.1.2 ^ 2 - 1))),
      abs_nonneg (Real.sign (q.2.1.1 * Real.cos (ε * (q.1.1 ^ 2 - 1)) +
        q.2.2.1 * Real.sin (ε * (q.1.1 ^ 2 - 1)))),
      abs_nonneg (Real.sign (q.2.1.2 * Real.cos (ε * (q.1.2 ^ 2 - 1)) -
        q.2.2.2 * Real.sin (ε * (q.1.2 ^ 2 - 1))))]
  have hcomp_eq : (fun w : Fin 3 → ℝ × ℝ ↦
      Real.sign (krivineF ε (L w).1) * Real.sign (krivineG ε (L w).2)) =
      fun w ↦ Ψ (TauCeti.finThreeArrow w) := by funext w; simp [L, Ψ]
  rw [hcomp_eq, (TauCeti.measurePreserving_finThreeArrow μB).integral_comp
    TauCeti.finThreeArrow.measurableEmbedding Ψ, integral_prod Ψ hΨ_int]
  have hslice_eq : ∀ p : ℝ × ℝ, (∫ r : (ℝ × ℝ) × (ℝ × ℝ), Ψ (p, r) ∂(μB.prod μB)) =
      (2 / Real.pi) * Real.arcsin (t * Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2))) := by
    intro p; dsimp only [Ψ, μB]; rw [integral_sign_krivine_slice ht1 ht2]
    rw [show ε * (p.1 ^ 2 - 1) + ε * (p.2 ^ 2 - 1) = ε * (p.1 ^ 2 + p.2 ^ 2 - 2) by ring]
  simp_rw [hslice_eq]; dsimp only [μB]
  rw [integral_const_mul]

/-- For `t ∈ (-1, 1)`, Krivine's three-variable Gaussian sign correlation reduces to a
two-dimensional Gaussian integral involving `Real.arcsin (t * Real.cos (ε * (x² + y² - 2)))`. -/
theorem phiReal_krivine_eq_integral (ε : ℝ) {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    phiReal 3 (krivineF ε) (krivineG ε) t = (2 / Real.pi) * ∫ p : ℝ × ℝ,
      Real.arcsin (t * Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2))) *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2 - 2 * t * p.1 * p.2) / (2 * (1 - t ^ 2))) /
        (2 * Real.pi * Real.sqrt (1 - t ^ 2)) := by
  rw [phiReal_krivine_eq_expectation ε ht1 ht2, bivariateStdGaussian_eq_withDensity ht1 ht2,
    integral_withDensity_eq_integral_toReal_smul (measurable_bivPDFReal t).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (bivPDFReal_nonneg t p), smul_eq_mul]
  dsimp only [bivPDFReal]; ring

/-! ### Analytic continuation to `t = i` and polar / radial reduction -/

private def planeToLp1 (p : ℝ × ℝ) : EProd 1 :=
  (WithLp.toLp 2 fun _ : Fin 1 ↦ p.1, WithLp.toLp 2 fun _ : Fin 1 ↦ p.2)

private lemma planeToLp1_norm_sq_add (p : ℝ × ℝ) :
    ‖(planeToLp1 p).1‖ ^ 2 + ‖(planeToLp1 p).2‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp [planeToLp1, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private lemma quadExp_planeToLp1 (z : ℂ) (p : ℝ × ℝ) : quadExp 1 z (planeToLp1 p) =
    -(((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) - 2 * z * ((p.1 * p.2 : ℝ) : ℂ)) / (2 * (1 - z ^ 2)) := by
  dsimp only [quadExp]; rw [planeToLp1_norm_sq_add]; simp [planeToLp1, PiLp.inner_apply, mul_comm]

private lemma integrable_exp_neg_mul_plane_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2))) := by
  have h1 := integrable_exp_neg_mul_sq hc
  refine (Integrable.mul_prod h1 h1).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

private def krivinePsiKernel (ε : ℝ) (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  arcsinStrip (z * (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2)) : ℂ)) *
    Complex.exp (quadExp 1 z (planeToLp1 p))

private def krivinePsiComplex (ε : ℝ) (z : ℂ) : ℂ := ((2 / Real.pi : ℝ) : ℂ) *
  ((2 * Real.pi : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - z ^ 2))) *
  ∫ p : ℝ × ℝ, krivinePsiKernel ε z p

private lemma mul_cos_mem_unitStrip {z : ℂ} (hz : z ∈ unitStrip) (c : ℝ) :
    z * (Real.cos c : ℂ) ∈ unitStrip := by
  rw [mem_unitStrip_iff] at hz ⊢; rw [mul_comm, Complex.re_ofReal_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one c) (abs_nonneg _)).trans_lt
    (by simpa only [one_mul] using hz)

private lemma integrable_and_analytic_krivinePsiKernel (ε : ℝ) :
    (∀ z ∈ unitStrip, Integrable (krivinePsiKernel ε z)) ∧
      AnalyticOnNhd ℂ (fun z ↦ ∫ p : ℝ × ℝ, krivinePsiKernel ε z p) unitStrip := by
  let A : ℂ → ℝ × ℝ → ℂ :=
    fun z p ↦ arcsinStrip (z * (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2)) : ℂ))
  let A' : ℂ → ℝ × ℝ → ℂ := fun z p ↦
    let c : ℂ := (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2)) : ℂ); deriv arcsinStrip (z * c) * c
  have hN_int : ∀ {c : ℝ}, 0 < c → Integrable
      (fun p : ℝ × ℝ ↦ Real.exp (-c * (‖(planeToLp1 p).1‖ ^ 2 + ‖(planeToLp1 p).2‖ ^ 2))) := by
    intro c hc; simp_rw [planeToLp1_norm_sq_add]; exact integrable_exp_neg_mul_plane_sq hc
  have hA_meas : ∀ z ∈ unitStrip,
      AEStronglyMeasurable (fun p ↦ A z p * Complex.exp (quadExp 1 z (planeToLp1 p))) volume := by
    intro z hz; refine Continuous.aestronglyMeasurable (Continuous.mul ?_ ?_)
    · exact analyticOnNhd_arcsinStrip.continuousOn.comp_continuous (by fun_prop)
        fun _ ↦ mul_cos_mem_unitStrip hz _
    · simp_rw [quadExp_planeToLp1]; fun_prop
  have hA'_meas : ∀ z₀ ∈ unitStrip, AEStronglyMeasurable
      (fun p ↦ A' z₀ p * Complex.exp (quadExp 1 z₀ (planeToLp1 p)) +
        A z₀ p * (Complex.exp (quadExp 1 z₀ (planeToLp1 p)) *
          quadExpDeriv 1 z₀ (planeToLp1 p))) volume := by
    intro z₀ hz₀
    have harc : Continuous (A z₀) := analyticOnNhd_arcsinStrip.continuousOn.comp_continuous
      (by fun_prop) fun _ ↦ mul_cos_mem_unitStrip hz₀ _
    have hd_arc : Continuous (A' z₀) :=
      ((analyticOnNhd_arcsinStrip.deriv).continuousOn.comp_continuous (by fun_prop)
        fun _ ↦ mul_cos_mem_unitStrip hz₀ _).mul (by fun_prop)
    have hexp : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (quadExp 1 z₀ (planeToLp1 p))) := by
      simp_rw [quadExp_planeToLp1]; fun_prop
    have hqd : Continuous (fun p : ℝ × ℝ ↦ quadExpDeriv 1 z₀ (planeToLp1 p)) := by
      have hsum : ∀ p : ℝ × ℝ, ‖(planeToLp1 p).1 + (planeToLp1 p).2‖ ^ 2 = (p.1 + p.2) ^ 2 :=
        fun p ↦ by simp [planeToLp1, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hdiff : ∀ p : ℝ × ℝ, ‖(planeToLp1 p).1 - (planeToLp1 p).2‖ ^ 2 = (p.1 - p.2) ^ 2 :=
        fun p ↦ by simp [planeToLp1, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      dsimp only [quadExpDeriv]; simp_rw [hsum, hdiff]; fun_prop
    exact ((hd_arc.mul hexp).add (harc.mul (hexp.mul hqd))).aestronglyMeasurable
  have hA_deriv : ∀ z ∈ unitStrip, ∀ p, HasDerivAt (fun w ↦ A w p) (A' z p) z := by
    intro z hz p; let r : ℝ := ε * (p.1 ^ 2 + p.2 ^ 2 - 2)
    have hmul : HasDerivAt (fun w : ℂ ↦ w * (Real.cos r : ℂ)) (Real.cos r : ℂ) z := by
      simpa using (hasDerivAt_id' z).mul_const (Real.cos r : ℂ)
    have harc : HasDerivAt arcsinStrip (deriv arcsinStrip (z * (Real.cos r : ℂ)))
        (z * (Real.cos r : ℂ)) :=
      (analyticOnNhd_arcsinStrip _ (mul_cos_mem_unitStrip hz r)).differentiableAt.hasDerivAt
    have hcomp := harc.comp z hmul; exact hcomp
  have hA_bound : ∀ {ρ R : ℝ}, ρ < 1 → ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      ∀ z, |z.re| ≤ ρ → ‖z‖ ≤ R → ∀ p, ‖A z p‖ ≤ M₀ ∧ ‖A' z p‖ ≤ M₁ := by
    intro ρ R hρ; let K : Set ℂ := Metric.closedBall 0 R ∩ {w : ℂ | |w.re| ≤ ρ}
    have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const)
    have hK_sub : K ⊆ unitStrip := fun w hw ↦ mem_unitStrip_iff.mpr (lt_of_le_of_lt hw.2 hρ)
    obtain ⟨C₀, hC₀⟩ := hK_cpt.exists_bound_of_continuousOn
      (analyticOnNhd_arcsinStrip.continuousOn.mono hK_sub)
    obtain ⟨C₁, hC₁⟩ := hK_cpt.exists_bound_of_continuousOn
      ((analyticOnNhd_arcsinStrip.deriv).continuousOn.mono hK_sub)
    refine ⟨max C₀ 0, max C₁ 0, le_max_right _ _, le_max_right _ _, fun z hz_re hz_norm p ↦ ?_⟩
    set c : ℝ := Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2))
    have hc_le : |c| ≤ 1 := Real.abs_cos_le_one _
    have hwK : z * (c : ℂ) ∈ K := ⟨by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hc_le (norm_nonneg _)).trans (by linarith), by
      change |(z * (c : ℂ)).re| ≤ ρ; rw [mul_comm, Complex.re_ofReal_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)).trans (by linarith)⟩
    refine ⟨(hC₀ _ hwK).trans (le_max_left _ _), ?_⟩
    dsimp only [A']; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul ((hC₁ _ hwK).trans (le_max_left _ _)) hc_le
      (abs_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
  exact integrable_and_analyticOnNhd_mul_exp_quadExp hN_int hA_meas hA'_meas hA_deriv hA_bound

private lemma analyticOnNhd_krivinePsiComplex (ε : ℝ) :
    AnalyticOnNhd ℂ (krivinePsiComplex ε) unitStrip := by
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 - z ^ 2) unitStrip :=
    analyticOnNhd_const.sub (analyticOnNhd_id.pow 2)
  have hlog : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.log (1 - z ^ 2)) unitStrip :=
    fun z hz ↦ (h1 z hz).clog (one_sub_sq_mem_slitPlane_of_mem_unitStrip hz)
  have hpre : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((2 / Real.pi : ℝ) : ℂ) *
      ((2 * Real.pi : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - z ^ 2)))) unitStrip :=
    analyticOnNhd_const.mul (analyticOnNhd_const.mul
      (fun z hz ↦ (analyticOnNhd_const.mul hlog z hz).cexp))
  exact hpre.mul (integrable_and_analytic_krivinePsiKernel ε).2

private lemma phiComplex_krivine_eq_krivinePsiComplex_ofReal (ε : ℝ) {t : ℝ}
    (ht1 : -1 < t) (ht2 : t < 1) :
    phiComplex 3 (krivineF ε) (krivineG ε) (t : ℂ) = krivinePsiComplex ε (t : ℂ) := by
  rw [← phiReal_eq_phiComplex (measurable_krivineF ε) (measurable_krivineG ε) ht1 ht2,
    phiReal_krivine_eq_integral ε ht1 ht2]
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨ht1, ht2⟩
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hexp_pre : Complex.exp (-(1 / 2 : ℂ) * Complex.log ((1 : ℂ) - (t : ℂ) ^ 2)) =
      (((Real.sqrt (1 - t ^ 2))⁻¹ : ℝ) : ℂ) := by
    rw [h1]; simpa using cexp_neg_div_two_mul_clog_ofReal 1 hpos
  dsimp only [krivinePsiComplex]; rw [hexp_pre, Complex.ofReal_mul, ← integral_complex_ofReal]
  have hpre : ((2 / Real.pi : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * (((Real.sqrt (1 - t ^ 2))⁻¹ : ℝ) : ℂ)) *
        ∫ p : ℝ × ℝ, krivinePsiKernel ε (t : ℂ) p =
      ((2 / Real.pi : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
        ((2 * Real.pi * Real.sqrt (1 - t ^ 2))⁻¹ : ℝ) * krivinePsiKernel ε (t : ℂ) p := by
    rw [integral_const_mul]; push_cast; ring
  rw [hpre]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [krivinePsiKernel]; set c : ℝ := Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2))
  have htc : |t * c| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_lt (by linarith)
  have harc : arcsinStrip ((t : ℂ) * (c : ℂ)) = (Real.arcsin (t * c) : ℂ) := by
    rw [← Complex.ofReal_mul]; exact arcsinStrip_ofReal (abs_lt.mp htc).1 (abs_lt.mp htc).2
  rw [harc, quadExp_planeToLp1, h1]
  have hexp :
      Complex.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) - 2 * (t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ)) /
          (2 * ((1 - t ^ 2 : ℝ) : ℂ))) =
        (Real.exp (-(p.1 ^ 2 + p.2 ^ 2 - 2 * t * p.1 * p.2) / (2 * (1 - t ^ 2))) : ℂ) := by
    symm; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp]; push_cast; ring

private lemma phiIDivI_krivine_eq_plane_integral (ε : ℝ) :
    phiIDivI 3 (krivineF ε) (krivineG ε) = (2 / Real.pi) * ∫ p : ℝ × ℝ,
      Real.arsinh (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2))) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) *
        Real.cos (p.1 * p.2 / 2) / (2 * Real.pi * Real.sqrt 2) := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      phiComplex 3 (krivineF ε) (krivineG ε) z = krivinePsiComplex ε z := by
    let u : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)
    have hu_real : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_c : Tendsto u atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp hu_real; rwa [Complex.ofReal_zero] at h
    have hu_nhdsWithin : Tendsto u atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_c, Filter.Eventually.of_forall fun k ↦ by
        simp only [u, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]; positivity⟩
    refine hu_nhdsWithin.frequently ((Filter.Eventually.of_forall fun k ↦ ?_).frequently)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact phiComplex_krivine_eq_krivinePsiComplex_ofReal ε (by linarith [div_pos one_pos hk_pos])
      ((div_lt_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have h0_mem : (0 : ℂ) ∈ unitStrip := by rw [mem_unitStrip_iff]; simp
  have hI_mem : Complex.I ∈ unitStrip := by rw [mem_unitStrip_iff]; simp
  have heq_on := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_phiComplex (measurable_krivineF ε) (measurable_krivineG ε))
    (analyticOnNhd_krivinePsiComplex ε) isPreconnected_unitStrip h0_mem hfreq
  have hI_eq : (phiIDivI 3 (krivineF ε) (krivineG ε) : ℂ) =
      krivinePsiComplex ε Complex.I / Complex.I := by
    rw [← phiComplex_I_div_I_eq_phiIDivI (measurable_krivineF ε) (measurable_krivineG ε)
      (krivineF_neg ε) (krivineG_neg ε), heq_on hI_mem]
  have h1I : (1 : ℂ) - Complex.I ^ 2 = ((2 : ℝ) : ℂ) := by simp [Complex.I_sq]; norm_num
  have hexp_pre : Complex.exp (-(1 / 2 : ℂ) * Complex.log ((1 : ℂ) - Complex.I ^ 2)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [h1I]; simpa using cexp_neg_div_two_mul_clog_ofReal 1 two_pos
  let gC : ℝ × ℝ → ℂ := fun p ↦ (Real.arsinh (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2))) : ℂ) *
    Complex.exp (quadExp 1 Complex.I (planeToLp1 p))
  have hgC_eq : ∀ p : ℝ × ℝ, krivinePsiKernel ε Complex.I p = Complex.I * gC p := fun p ↦ by
    dsimp only [krivinePsiKernel, gC]; rw [arcsinStrip_I_mul_ofReal, mul_assoc]
  have hgC_int : Integrable gC volume := by
    refine (((integrable_and_analytic_krivinePsiKernel ε).1 Complex.I hI_mem).const_mul
      (-Complex.I)).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [hgC_eq p, ← mul_assoc]; simp
  have hpsi_I : krivinePsiComplex ε Complex.I / Complex.I =
      (((2 / Real.pi) * (2 * Real.pi * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, gC p := by
    dsimp only [krivinePsiComplex]; simp_rw [hexp_pre, hgC_eq]; rw [integral_const_mul]
    push_cast; field_simp [Complex.I_ne_zero]
  have hre_eq := congrArg Complex.re (hI_eq.trans hpsi_I)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre_eq
  have hre_int : (∫ p : ℝ × ℝ, gC p).re = ∫ p : ℝ × ℝ,
      Real.arsinh (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2))) *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) * Real.cos (p.1 * p.2 / 2) := by
    change Complex.reCLM (∫ p : ℝ × ℝ, gC p) = _; rw [← Complex.reCLM.integral_comp_comm hgC_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, gC]
    rw [Complex.reCLM_apply, Complex.re_ofReal_mul, quadExp_planeToLp1, h1I]
    set θ : ℝ := p.1 * p.2 / 2
    have hq_split : -(((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) - 2 * Complex.I * ((p.1 * p.2 : ℝ) : ℂ)) /
        (2 * ((2 : ℝ) : ℂ)) = ((-(p.1 ^ 2 + p.2 ^ 2) / 4 : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [hq_split, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; dsimp only [θ]; ring
  rw [hre_eq, hre_int, mul_assoc, ← integral_const_mul]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)

private lemma integral_cos_sin_two_mul_Ioo (a : ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.cos (a * Real.sin (2 * θ))) =
      2 * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos (a * Real.sin θ) := by
  let g : ℝ → ℝ := fun φ ↦ Real.cos (a * Real.sin φ)
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    (by dsimp only [g]; fun_prop : Continuous g).intervalIntegrable u v
  have hg_per : ∀ φ : ℝ, g (φ + Real.pi) = g φ := fun φ ↦ by
    dsimp only [g]; rw [Real.sin_add_pi, mul_neg, Real.cos_neg]
  have hstep : ∀ x : ℝ, (∫ φ in x..(x + Real.pi), g φ) =
      ∫ φ in (x + Real.pi)..(x + 2 * Real.pi), g φ := fun x ↦ by
    have ht := intervalIntegral.integral_comp_add_right g Real.pi (a := x) (b := x + Real.pi)
    simp_rw [hg_per, show x + Real.pi + Real.pi = x + 2 * Real.pi by ring] at ht; exact ht
  have hp1 : (∫ φ in Real.pi..(2 * Real.pi), g φ) = ∫ φ in (0 : ℝ)..Real.pi, g φ := by
    simpa [two_mul] using (hstep 0).symm
  have hm1 : (∫ φ in (-Real.pi)..(0 : ℝ), g φ) = ∫ φ in (0 : ℝ)..Real.pi, g φ := by
    simpa [show -Real.pi + Real.pi = 0 by ring, show -Real.pi + 2 * Real.pi = Real.pi by ring]
      using hstep (-Real.pi)
  have hm2 : (∫ φ in (-2 * Real.pi)..(-Real.pi), g φ) = ∫ φ in (0 : ℝ)..Real.pi, g φ := by
    have h := hstep (-2 * Real.pi)
    rw [show -2 * Real.pi + Real.pi = -Real.pi by ring,
      show -2 * Real.pi + 2 * Real.pi = 0 by ring, hm1] at h; exact h
  have hfour : (∫ φ in (-2 * Real.pi)..(2 * Real.pi), g φ) = 4 * ∫ φ in (0 : ℝ)..Real.pi, g φ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_int (-2 * Real.pi) (-Real.pi)) (hg_int (-Real.pi) (2 * Real.pi)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg_int (-Real.pi) 0) (hg_int 0 (2 * Real.pi)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg_int 0 Real.pi) (hg_int Real.pi (2 * Real.pi)), hm2, hm1, hp1]; ring
  have htwo_mul : 2 * (∫ θ in (-Real.pi)..Real.pi, g (2 * θ)) =
      ∫ φ in (-2 * Real.pi)..(2 * Real.pi), g φ := by
    have h := intervalIntegral.mul_integral_comp_mul_left (f := g) (a := -Real.pi) (b := Real.pi)
      (c := 2)
    rwa [show (2 : ℝ) * -Real.pi = -2 * Real.pi by ring] at h
  have hlhs_ioo : (∫ θ in Set.Ioo (-Real.pi) Real.pi, g (2 * θ)) =
      ∫ θ in (-Real.pi)..Real.pi, g (2 * θ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hrhs_ioo : (∫ θ in Set.Ioo (0 : ℝ) Real.pi, g θ) = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, setIntegral_congr_set Ioo_ae_eq_Ioc]
  dsimp only [g] at hlhs_ioo hrhs_ioo htwo_mul hfour; linarith

private lemma polar_eval_congr (ε : ℝ) (q : ℝ × ℝ) :
    q.1 • (Real.arsinh (Real.cos (ε * ((polarCoord.symm q).1 ^ 2 +
        (polarCoord.symm q).2 ^ 2 - 2))) *
      Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) / 4) *
      Real.cos ((polarCoord.symm q).1 * (polarCoord.symm q).2 / 2) /
      (2 * Real.pi * Real.sqrt 2)) =
    q.1 * Real.arsinh (Real.cos (ε * (q.1 ^ 2 - 2))) * Real.exp (-q.1 ^ 2 / 4) *
      Real.cos (q.1 ^ 2 * Real.sin (2 * q.2) / 4) / (2 * Real.pi * Real.sqrt 2) := by
  rw [smul_eq_mul, polarCoord_symm_apply]
  have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
    calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
        = q.1 ^ 2 * (Real.sin q.2 ^ 2 + Real.cos q.2 ^ 2) := by ring
      _ = q.1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hprod : (q.1 * Real.cos q.2) * (q.1 * Real.sin q.2) / 2 =
      q.1 ^ 2 * Real.sin (2 * q.2) / 4 := by rw [Real.sin_two_mul]; ring
  rw [hsq, hprod]; ring

/-- Krivine's three-variable Gaussian sign correlation evaluated at `t = i` equals
`krivineReducedIntegral (2 * ε)`. -/
theorem phiIDivI_krivine_eq_krivineReducedIntegral (ε : ℝ) :
    phiIDivI 3 (krivineF ε) (krivineG ε) = krivineReducedIntegral (2 * ε) := by
  rw [phiIDivI_krivine_eq_plane_integral ε]
  let f : ℝ × ℝ → ℝ := fun p ↦ Real.arsinh (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2))) *
    Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) * Real.cos (p.1 * p.2 / 2) / (2 * Real.pi * Real.sqrt 2)
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (((Real.continuous_arsinh.comp (by fun_prop)).mul (by fun_prop)).mul
      (by fun_prop)).div_const _
  change (2 / Real.pi) * (∫ p : ℝ × ℝ, f p) = krivineReducedIntegral (2 * ε)
  rw [← integral_comp_polarCoord_symm f]
  let gPol : ℝ × ℝ → ℝ := fun q ↦ q.1 * Real.arsinh (Real.cos (ε * (q.1 ^ 2 - 2))) *
    Real.exp (-q.1 ^ 2 / 4) * Real.cos (q.1 ^ 2 * Real.sin (2 * q.2) / 4) /
    (2 * Real.pi * Real.sqrt 2)
  have hpol_congr : (∫ q in polarCoord.target, q.1 • f (polarCoord.symm q)) =
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, gPol q := by
    rw [polarCoord_target]
    exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ ↦
      polar_eval_congr ε q
  have hpol_int : IntegrableOn gPol
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hf_int : Integrable f volume := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (Real.arsinh 1 / (2 * Real.pi * Real.sqrt 2)) *
          Real.exp (-(1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2))) volume :=
        (integrable_exp_neg_mul_plane_sq (by norm_num)).const_mul _
      refine hdom.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [f]; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul]
      have hc_abs := abs_le.mp (Real.abs_cos_le_one (ε * (p.1 ^ 2 + p.2 ^ 2 - 2)))
      have harc : |Real.arsinh (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2)))| ≤ Real.arsinh 1 :=
        abs_le.mpr ⟨by rw [← Real.arsinh_neg]; exact Real.arsinh_le_arsinh.mpr hc_abs.1,
          Real.arsinh_le_arsinh.mpr hc_abs.2⟩
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 * Real.pi * Real.sqrt 2),
        show Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) =
          Real.exp (-(1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) by congr 1; ring]
      have hnum : |Real.arsinh (Real.cos (ε * (p.1 ^ 2 + p.2 ^ 2 - 2)))| *
          Real.exp (-(1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) * |Real.cos (p.1 * p.2 / 2)| ≤
          Real.arsinh 1 * Real.exp (-(1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) := by
        simpa only [mul_one] using mul_le_mul
          (mul_le_mul_of_nonneg_right harc (Real.exp_pos _).le) (Real.abs_cos_le_one _)
          (abs_nonneg _) (mul_nonneg (Real.arsinh_nonneg_iff.mpr zero_le_one) (Real.exp_pos _).le)
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
    have hl : ∫⁻ q in polarCoord.target,
        (‖q.1 • f (polarCoord.symm q)‖₊ : ℝ≥0∞) = ∫⁻ p, (‖f p‖₊ : ℝ≥0∞) := by
      rw [← lintegral_comp_polarCoord_symm (fun p ↦ (‖f p‖₊ : ℝ≥0∞))]
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
      rw [nnNorm_smul, ENNReal.coe_mul, smul_eq_mul]; congr 1
      rw [Real.nnNorm_of_nonneg (le_of_lt hq.1), ENNReal.ofReal_eq_coe_nnreal (le_of_lt hq.1)]
    have hint_pol :
        IntegrableOn (fun q ↦ q.1 • f (polarCoord.symm q)) polarCoord.target volume := by
      refine ⟨(continuous_fst.smul (hf_cont.comp
        continuous_polarCoord_symm)).aestronglyMeasurable.restrict, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      change (∫⁻ q in polarCoord.target, (‖q.1 • f (polarCoord.symm q)‖₊ : ℝ≥0∞)) < ⊤
      rw [hl]; exact hf_int.2
    rw [polarCoord_target] at hint_pol
    exact hint_pol.congr_fun (fun q _ ↦ polar_eval_congr ε q)
      (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [hpol_congr]
  change (2 / Real.pi) *
      (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, gPol q ∂volume.prod volume) =
    krivineReducedIntegral (2 * ε)
  rw [setIntegral_prod _ hpol_int]
  let H : ℝ → ℝ := fun ρ ↦ ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
    Real.arsinh (Real.cos (2 * ε * (2 * ρ - 1))) * Real.exp (-ρ) *
      Real.cos (ρ * Real.sin θ) * (Real.sqrt 2 / Real.pi)
  have hinner_r : ∀ r : ℝ,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, gPol (r, θ)) = (r / 2) * H (r ^ 2 / 4) := by
    intro r
    have hpull1 : (∫ θ in Set.Ioo (-Real.pi) Real.pi, gPol (r, θ)) =
        (r * Real.arsinh (Real.cos (ε * (r ^ 2 - 2))) * Real.exp (-r ^ 2 / 4) /
          (2 * Real.pi * Real.sqrt 2)) *
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.cos ((r ^ 2 / 4) * Real.sin (2 * θ)) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      dsimp only [gPol]
      rw [show r ^ 2 * Real.sin (2 * θ) / 4 = (r ^ 2 / 4) * Real.sin (2 * θ) by ring]; ring
    have hpull2 : H (r ^ 2 / 4) =
        (Real.arsinh (Real.cos (ε * (r ^ 2 - 2))) * Real.exp (-r ^ 2 / 4) *
          (Real.sqrt 2 / Real.pi)) *
          ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos ((r ^ 2 / 4) * Real.sin θ) := by
      dsimp only [H]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [show 2 * ε * (2 * (r ^ 2 / 4) - 1) = ε * (r ^ 2 - 2) by ring, neg_div]; ring
    rw [hpull1, integral_cos_sin_two_mul_Ioo (r ^ 2 / 4), hpull2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hpi, hs2]; rw [Real.sq_sqrt two_pos.le]; ring
  simp_rw [hinner_r]
  have hmul2 := integral_comp_mul_left_Ioi (fun r : ℝ ↦ (r / 2) * H (r ^ 2 / 4)) 0 two_pos
  simp only [mul_zero, smul_eq_mul] at hmul2
  have hmul2' : (∫ r in Set.Ioi (0 : ℝ), (r / 2) * H (r ^ 2 / 4)) =
      ∫ s in Set.Ioi (0 : ℝ), (2 * s ^ (2 - 1 : ℝ)) • H (s ^ (2 : ℝ)) := by
    calc (∫ r in Set.Ioi (0 : ℝ), (r / 2) * H (r ^ 2 / 4))
        = 2 * ∫ s in Set.Ioi (0 : ℝ), (2 * s / 2) * H ((2 * s) ^ 2 / 4) := by linarith [hmul2]
      _ = ∫ s in Set.Ioi (0 : ℝ), 2 * ((2 * s / 2) * H ((2 * s) ^ 2 / 4)) := by
          rw [← integral_const_mul]
      _ = ∫ s in Set.Ioi (0 : ℝ), (2 * s ^ (2 - 1 : ℝ)) • H (s ^ (2 : ℝ)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          rw [smul_eq_mul, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_two,
            show (2 * s) ^ 2 / 4 = s ^ 2 by ring]; ring
  rw [hmul2', integral_comp_rpow_Ioi_of_pos two_pos, krivineReducedIntegral_def]

end Papers.arxiv_2306_00995

end
