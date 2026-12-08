module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Statistics.HighDimensional.MEstimator.SystemExistence

import PaperLib.Probability.CentralLimitTheorem.ProductWeakLaw
import PaperLib.Probability.GaussianComparison.MatrixSmallBall
import PaperLib.Statistics.HighDimensional.MEstimator.EmpiricalCoercivity
import Papers.arxiv_2312_13257.Prerequisites.Statistics.HighDimensional.MEstimator.GordonConcentration
import PaperLib.Statistics.HighDimensional.MEstimator.MoreauGordonBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Nonlinear M-Estimation Systems and Convex Gaussian Min-Max Asymptotics

Base-case/sharpness witnesses and unconditional proof under standard Lean axioms of the Convex
Gaussian Min-Max Theorem (CGMT) for high-dimensional proportional-asymptotic M-estimation,
re-exporting `NonlinearSystem.Defs` and `SystemExistence`:

1. **Base-case and hypothesis-sharpness witnesses**:
   `exists_isMEstimatorSystemSol_abs_gaussian_quarter`,
   `not_exists_isMEstimatorSystemSol_abs_dirac_zero`, and
   `not_exists_isMEstimatorSystemSol_abs_gaussian_one`.
2. **CGMT M-estimator asymptotics (Thrampoulidis–Abbasi–Hassibi 2018, Theorem 3.1 & Section 5.1)**:
   `cgmtNoiseMeasure`, `cgmt_mEstimator_norm_sq_tendstoInProbability` (proved unconditionally
   under standard Lean axioms via Moreau--Gordon minimax concentration and empirical coercivity),
   and `cgmt_mEstimator_norm_sq_of_differentiable`.

## Main declarations

* `ProbabilityTheory.exists_isMEstimatorSystemSol_abs_gaussian_quarter`,
  `ProbabilityTheory.not_exists_isMEstimatorSystemSol_abs_dirac_zero`,
  `ProbabilityTheory.not_exists_isMEstimatorSystemSol_abs_gaussian_one`.
* `ProbabilityTheory.cgmtNoiseMeasure`, `ProbabilityTheory.cgmtNoiseMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_cgmtNoiseMeasure`,
  `ProbabilityTheory.cgmtNoiseMeasure_zero`,
  `ProbabilityTheory.cgmt_mEstimator_norm_sq_tendstoInProbability`,
  `ProbabilityTheory.cgmt_mEstimator_norm_sq_of_differentiable`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Unmarked base-case and hypothesis-sharpness witnesses (Lean with standard axioms) -/

section BaseCaseAndSharpness

private lemma convexOn_univ_abs : ConvexOn ℝ univ (abs : ℝ → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)⟩

private lemma integrable_clip_sq {t : ℝ} :
    Integrable (fun z : ℝ ↦ (max (-t) (min t z)) ^ 2) (gaussianReal 0 1) := by
  rcases le_total 0 t with ht | ht
  · refine (integrable_const (t ^ 2)).mono'
      (((continuous_const.max (continuous_const.min continuous_id)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (max _ _), ← sq_abs t]
    have hbd : |max (-t) (min t z)| ≤ t := by
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd.trans (le_abs_self _)) 2
  · refine (integrable_const ((-t) ^ 2)).mono'
      (((continuous_const.max (continuous_const.min continuous_id)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hconst : max (-t) (min t z) = -t := max_eq_left ((min_le_left _ _).trans (by linarith))
    simp [hconst]

private lemma integrable_clip_mul_id {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : ℝ ↦ max (-t) (min t z) * z) (gaussianReal 0 1) := by
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul t).mono'
    (((continuous_const.max (continuous_const.min continuous_id)).mul
      continuous_id).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hbd : |max (-t) (min t z)| ≤ t := by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg z)

private lemma gaussian_clip_ibp {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : ℝ, max (-t) (min t z) * z ∂(gaussianReal 0 1) =
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} := by
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hint_pdf : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (max (-t) (min t z) * z)) :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul h1ne).1
      (integrable_clip_mul_id ht)
  rw [integral_gaussianReal_eq_integral_smul h1ne]; simp only [smul_eq_mul]
  have hcompl : {z : ℝ | |z| ≤ t}ᶜ = Iio (-t) ∪ Ioi t := by
    ext z; simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le, lt_abs, mem_union, mem_Iio,
      mem_Ioi]
    exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  have hsplit := integral_add_compl (s := {z : ℝ | |z| ≤ t})
    (isClosed_le continuous_abs continuous_const).measurableSet hint_pdf
  have hset : {z : ℝ | |z| ≤ t} = Icc (-t) t := by ext z; simp [abs_le]
  have hon_mid : ∫ z in {z : ℝ | |z| ≤ t}, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
      ∫ z in Icc (-t) t, gaussianPDFReal 0 1 z * z ^ 2 := by
    rw [hset]; refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
    rw [min_eq_right hz.2, max_eq_right hz.1]; ring
  have hright : ∫ z in Ioi t, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
      t * gaussianPDFReal 0 1 t := by
    have hcongr : ∫ z in Ioi t, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
        ∫ z in Ioi t, t * (z * gaussianPDFReal 0 1 z) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [min_eq_left (le_of_lt hz), max_eq_right (by linarith)]; ring
    rw [hcongr]
    have hderiv : ∀ x ∈ Ici t, HasDerivAt (fun x ↦ -t * gaussianPDFReal 0 1 x)
        (t * (x * gaussianPDFReal 0 1 x)) x := fun x _ ↦ by
      simpa [sub_zero, NNReal.coe_one, div_one, show -t * (-x * gaussianPDFReal 0 1 x) =
        t * (x * gaussianPDFReal 0 1 x) by ring] using
        (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).const_mul (-t)
    have hint_on : IntegrableOn (fun x ↦ t * (x * gaussianPDFReal 0 1 x)) (Ioi t) := by
      refine hint_pdf.integrableOn.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
      dsimp only; rw [min_eq_left (le_of_lt hz), max_eq_right (by linarith)]; ring
    have htend : Tendsto (fun x ↦ -t * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
      have h0 : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
        refine tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
          (fun x _ ↦ TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x) ?_
          (integrable_gaussianPDFReal 0 1).integrableOn
        have hneg_pdf : Integrable (fun x : ℝ ↦ -(x - 0) / (1 : ℝ) * gaussianPDFReal 0 1 x) := by
          refine ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
            h1ne (g := fun x ↦ -x)).1 ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
            continuous_neg.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp))).congr
            (ae_of_all _ fun x ↦ ?_)
          dsimp only; simp only [smul_eq_mul, sub_zero, div_one]; ring
        exact hneg_pdf.integrableOn
      simpa using h0.const_mul (-t)
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_on htend]
  have hon_compl : ∫ z in {z : ℝ | |z| ≤ t}ᶜ,
        gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
      2 * t * gaussianPDFReal 0 1 t := by
    rw [hcompl, setIntegral_union (disjoint_left.2 fun z h1 h2 ↦ by
      simp only [mem_Iio, mem_Ioi] at h1 h2; linarith) measurableSet_Ioi
      hint_pdf.integrableOn hint_pdf.integrableOn]
    have hpre : Neg.neg ⁻¹' Iio (-t) = Ioi t := by
      ext z; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
    have hleft : ∫ z in Iio (-t), gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
        t * gaussianPDFReal 0 1 t := by
      rw [← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding _ (Iio (-t)), hpre, ← hright]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hpdf : gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by simp [gaussianPDFReal_def]
      rw [hpdf, min_eq_right (by linarith [mem_Ioi.1 hz]), max_eq_left (by linarith [mem_Ioi.1 hz]),
        min_eq_left (le_of_lt hz), max_eq_right (by linarith)]; ring
    linarith
  have hmid_ibp : ∫ z in Icc (-t) t, gaussianPDFReal 0 1 z * z ^ 2 =
      (∫ z in Icc (-t) t, gaussianPDFReal 0 1 z) - 2 * t * gaussianPDFReal 0 1 t := by
    have hprim : ∀ x ∈ Set.uIcc (-t) t,
        HasDerivAt (fun x ↦ -x * gaussianPDFReal 0 1 x)
          (gaussianPDFReal 0 1 x * x ^ 2 - gaussianPDFReal 0 1 x) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) x := (hasDerivAt_id x).neg
      exact (hd1.mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x)).congr_deriv
        (by simp only [sub_zero, NNReal.coe_one, div_one]; ring)
    have hint1 : IntervalIntegrable (fun x ↦ gaussianPDFReal 0 1 x * x ^ 2) volume (-t) t :=
      (Continuous.mul (by rw [gaussianPDFReal_def]; fun_prop)
        (continuous_pow 2)).intervalIntegrable (-t) t
    have hint2 : IntervalIntegrable (gaussianPDFReal 0 1) volume (-t) t :=
      (by rw [gaussianPDFReal_def]; fun_prop : Continuous _).intervalIntegrable (-t) t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hint1.sub hint2)
    have hpdf_even : gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := by
      simp [gaussianPDFReal_def]
    rw [intervalIntegral.integral_sub hint1 hint2, hpdf_even,
      intervalIntegral.integral_of_le (by linarith : -t ≤ t),
      intervalIntegral.integral_of_le (by linarith : -t ≤ t),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hftc
    linarith
  have hprob : (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} =
      ∫ z in Icc (-t) t, gaussianPDFReal 0 1 z := by
    rw [hset, Measure.real, gaussianReal_apply_eq_integral 0 h1ne,
      ENNReal.toReal_ofReal (integral_nonneg fun z ↦ gaussianPDFReal_nonneg 0 1 z)]
  linarith [hsplit]

private lemma gaussian_clip_sq_lt_prob {t : ℝ} (ht : 0 < t) :
    ∫ z : ℝ, (max (-t) (min t z)) ^ 2 ∂(gaussianReal 0 1) <
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} := by
  have hint1 : Integrable (fun z : ℝ ↦ (max (-t) (min t z)) ^ 2) (gaussianReal 0 1) :=
    integrable_clip_sq
  have hint2 := integrable_clip_mul_id ht.le
  have hdiff_nonneg : ∀ z : ℝ, 0 ≤ max (-t) (min t z) * z - (max (-t) (min t z)) ^ 2 := fun z ↦ by
    rcases lt_or_ge z (-t) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1.le]; nlinarith
    · rcases le_or_gt z t with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]; ring_nf; exact le_rfl
      · rw [min_eq_left h2.le, max_eq_right (by linarith)]; nlinarith
  have hset_sub : Ioo (t + 1) (t + 2) ⊆
      Function.support (fun z : ℝ ↦ max (-t) (min t z) * z - (max (-t) (min t z)) ^ 2) :=
    fun z hz ↦ by
      rw [Function.mem_support, min_eq_left (by linarith [hz.1]),
        max_eq_right (by linarith [hz.1])]
      nlinarith [hz.1]
  have hmeas_pos : 0 < gaussianReal 0 1 (Ioo (t + 1) (t + 2)) :=
    (ENNReal.toReal_pos_iff.1 (TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := ((t + 1 : ℝ) : EReal)) (r := ((t + 2 : ℝ) : EReal))
      (EReal.coe_lt_coe_iff.2 (by linarith)) (by rw [EReal.preimage_coe_Ioo]))).1
  have hsupp_pos : 0 < gaussianReal 0 1
      (Function.support fun z : ℝ ↦ max (-t) (min t z) * z - (max (-t) (min t z)) ^ 2) :=
    hmeas_pos.trans_le (measure_mono hset_sub)
  have hpos : 0 < ∫ z : ℝ, (max (-t) (min t z) * z - (max (-t) (min t z)) ^ 2)
      ∂(gaussianReal 0 1) := by
    simpa using (setIntegral_pos_iff_support_of_nonneg_ae (s := univ)
      (ae_of_all _ hdiff_nonneg) (hint2.sub hint1).integrableOn).2 (by rwa [inter_univ])
  rw [integral_sub hint2 hint1, gaussian_clip_ibp ht.le] at hpos; linarith

/-- **Sharpness witness 1 (dropping `P(W ≠ 0) > 0`).**
In the noiseless case `F = Measure.dirac 0` (`W = 0` almost surely), the nonlinear system
`IsMEstimatorSystemSol abs (Measure.dirac 0) γ α κ` has **no** positive solution `(α, κ)` for any
`γ : ℝ` (in particular for `γ = 1 / 4 ∈ (0, 1)`). -/
theorem not_exists_isMEstimatorSystemSol_abs_dirac_zero (γ : ℝ) :
    ¬ ∃ α κ : ℝ, IsMEstimatorSystemSol abs (Measure.dirac 0) γ α κ := by
  rintro ⟨α, κ, hsol⟩
  obtain ⟨hα, hκ, h1, h2⟩ := isMEstimatorSystemSol_iff.1 hsol
  have hid_g := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hcont_res : Continuous (fun p : ℝ × ℝ ↦
      (α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)) :=
    (continuous_const.mul continuous_fst |>.add continuous_snd).sub
      ((lipschitzWith_scalarProx
        (by simpa [smul_eq_mul] using convexOn_univ_abs.smul hκ.le)).continuous.comp
        (continuous_const.mul continuous_fst |>.add continuous_snd))
  have hbd_res (p : ℝ × ℝ) :
      |(α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)| ≤ κ := by
    rw [sub_scalarProx_mul_abs hκ.le, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hprod1 : Integrable (fun p : ℝ × ℝ ↦
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)) ^ 2)
      ((gaussianReal 0 1).prod (Measure.dirac 0)) :=
    (integrable_const (κ ^ 2)).mono' (hcont_res.pow 2).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (_ - _), ← sq_abs κ]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hbd_res p).trans (le_abs_self _)) 2)
  have hprod2 : Integrable (fun p : ℝ × ℝ ↦
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)) * p.1)
      ((gaussianReal 0 1).prod (Measure.dirac 0)) :=
    ((hid_g.comp_fst (Measure.dirac 0)).const_mul κ).mono'
      (hcont_res.mul continuous_fst).aestronglyMeasurable (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hbd_res p) (abs_nonneg _))
  rw [MeasureTheory.integral_prod_symm _ hprod1, integral_dirac] at h1
  rw [MeasureTheory.integral_prod_symm _ hprod2, integral_dirac] at h2
  set t := κ / α; have ht : 0 < t := div_pos hκ hα
  have hscale (z : ℝ) :
      (α * z + 0) - scalarProx (fun u ↦ κ * |u|) (α * z + 0) = α * max (-t) (min t z) := by
    rw [add_zero, sub_scalarProx_mul_abs hκ.le]
    have hκeq : κ = α * t := by simp only [t]; field_simp [hα.ne']
    rw [hκeq, show -(α * t) = α * (-t) by ring,
      ← mul_min_of_nonneg t z hα.le, ← mul_max_of_nonneg (-t) _ hα.le]
  have h1' : α ^ 2 * γ = α ^ 2 * ∫ z : ℝ, (max (-t) (min t z)) ^ 2 ∂(gaussianReal 0 1) := by
    rw [h1, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hscale z]; ring)
  have h2' : α * γ = α * ∫ z : ℝ, max (-t) (min t z) * z ∂(gaussianReal 0 1) := by
    rw [h2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hscale z]; ring)
  have eq1 : γ = ∫ z : ℝ, (max (-t) (min t z)) ^ 2 ∂(gaussianReal 0 1) :=
    mul_left_cancel₀ (pow_ne_zero 2 hα.ne') h1'
  have eq2 : γ = (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} :=
    (mul_left_cancel₀ hα.ne' h2').trans (gaussian_clip_ibp ht.le)
  linarith [gaussian_clip_sq_lt_prob ht]

private lemma abs_gaussian_system_eval {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    let s := √(α ^ 2 + 1)
    let t := κ / s
    (∫ p : ℝ × ℝ,
        ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)) ^ 2
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (α ^ 2 + 1) * ∫ z : ℝ, (max (-t) (min t z)) ^ 2 ∂(gaussianReal 0 1)) ∧
    (∫ p : ℝ × ℝ,
        ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)) * p.1
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      α * (gaussianReal 0 1).real {z : ℝ | |z| ≤ t}) := by
  intro s t
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have ht_pos : 0 < t := div_pos hκ hs_pos
  set a := α / s; set b := 1 / s
  have ha0 : 0 ≤ a := div_nonneg hα.le hs_pos.le
  have hb0 : 0 ≤ b := div_nonneg zero_le_one hs_pos.le
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b, div_pow, one_pow, ← add_div]
    rw [Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + 1)]
    exact div_self (by positivity : (0 : ℝ) < α ^ 2 + 1).ne'
  set θ := Real.arccos a
  have hcos : Real.cos θ = a := Real.cos_arccos (by linarith) (by nlinarith [sq_nonneg b])
  have hsin : Real.sin θ = b := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb0]
  let refl : ℝ × ℝ → ℝ × ℝ := fun q ↦ (a * q.1 + b * q.2, b * q.1 - a * q.2)
  have hrefl_mp : MeasurePreserving refl
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa [refl, hcos, hsin] using TauCeti.Probability.measurePreserving_reflection_gaussianReal θ
  have hcomb (q : ℝ × ℝ) : α * (refl q).1 + (refl q).2 = s * q.1 := by
    have hs2 : α ^ 2 + 1 = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
    simp only [refl, a, b]
    calc α * (α / s * q.1 + 1 / s * q.2) + (1 / s * q.1 - α / s * q.2)
        = (α ^ 2 + 1) * q.1 / s := by field_simp [hs_pos.ne']; ring
      _ = s ^ 2 * q.1 / s := by rw [hs2]
      _ = s * q.1 := by field_simp [hs_pos.ne']
  have hscale (u : ℝ) :
      s * u - scalarProx (fun w ↦ κ * |w|) (s * u) = s * max (-t) (min t u) := by
    rw [sub_scalarProx_mul_abs hκ.le]
    have hκeq : κ = s * t := by simp only [t]; field_simp [hs_pos.ne']
    rw [hκeq, show -(s * t) = s * (-t) by ring,
      ← mul_min_of_nonneg t u hs_pos.le, ← mul_max_of_nonneg (-t) _ hs_pos.le]
  have hcont_res : Continuous (fun p : ℝ × ℝ ↦
      (α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)) :=
    (continuous_const.mul continuous_fst |>.add continuous_snd).sub
      ((lipschitzWith_scalarProx
        (by simpa [smul_eq_mul] using convexOn_univ_abs.smul hκ.le)).continuous.comp
        (continuous_const.mul continuous_fst |>.add continuous_snd))
  constructor
  · have hcont1 : Continuous (fun p : ℝ × ℝ ↦
        ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)) ^ 2) := hcont_res.pow 2
    rw [← hrefl_mp.map_eq,
      integral_map hrefl_mp.measurable.aemeasurable hcont1.aestronglyMeasurable]
    have heq : (fun q : ℝ × ℝ ↦ ((α * (refl q).1 + (refl q).2) -
        scalarProx (fun u ↦ κ * |u|) (α * (refl q).1 + (refl q).2)) ^ 2) =
        fun q : ℝ × ℝ ↦ (α ^ 2 + 1) * (max (-t) (min t q.1)) ^ 2 := by
      funext q; rw [hcomb q, hscale q.1, mul_pow, Real.sq_sqrt (by positivity)]
    rw [heq, integral_prod _ (integrable_clip_sq.comp_fst _ |>.const_mul (α ^ 2 + 1))]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  · have hcont2 : Continuous (fun p : ℝ × ℝ ↦
        ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * |u|) (α * p.1 + p.2)) * p.1) :=
      hcont_res.mul continuous_fst
    rw [← hrefl_mp.map_eq,
      integral_map hrefl_mp.measurable.aemeasurable hcont2.aestronglyMeasurable]
    have heq : (fun q : ℝ × ℝ ↦ ((α * (refl q).1 + (refl q).2) -
        scalarProx (fun u ↦ κ * |u|) (α * (refl q).1 + (refl q).2)) * (refl q).1) =
        fun q : ℝ × ℝ ↦ α * (max (-t) (min t q.1) * q.1) + max (-t) (min t q.1) * q.2 := by
      funext q; rw [hcomb q, hscale q.1]; simp only [refl, a, b]; field_simp [hs_pos.ne']
    rw [heq]
    have hbd_clip (u : ℝ) : |max (-t) (min t u)| ≤ t := by
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hint_u0 : Integrable (fun z : ℝ ↦ max (-t) (min t z)) (gaussianReal 0 1) :=
      (integrable_const t).mono'
        (continuous_const.max (continuous_const.min continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hbd_clip z)
    have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' measurable_id.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simp)
    have hp1 : Integrable (fun q : ℝ × ℝ ↦ α * (max (-t) (min t q.1) * q.1))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      ((integrable_clip_mul_id ht_pos.le).comp_fst _).const_mul α
    have hp2 := hint_u0.mul_prod hint_id
    rw [integral_add hp1 hp2, integral_prod _ hp1,
      integral_prod_mul (f := fun z ↦ max (-t) (min t z)) (g := fun z ↦ z),
      integral_id_gaussianReal, mul_zero, add_zero]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
      gaussian_clip_ibp ht_pos.le]

/-- **Sharpness witness 2 (dropping `γ < 1` while keeping `P(W ≠ 0) > 0`).**
At the phase-transition boundary `γ = 1`, even with nondegenerate Gaussian noise
`F = gaussianReal 0 1` (`P(W ≠ 0) = 1`), the nonlinear system
`IsMEstimatorSystemSol abs (gaussianReal 0 1) 1 α κ` has **no** positive solution `(α, κ)`. -/
theorem not_exists_isMEstimatorSystemSol_abs_gaussian_one :
    ¬ ∃ α κ : ℝ, IsMEstimatorSystemSol abs (gaussianReal 0 1) 1 α κ := by
  rintro ⟨α, κ, hsol⟩
  obtain ⟨hα, hκ, -, h2⟩ := isMEstimatorSystemSol_iff.1 hsol
  rw [(abs_gaussian_system_eval hα hκ).2] at h2
  set t := κ / √(α ^ 2 + 1)
  have hprob_eq : (1 : ℝ) = (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} :=
    mul_left_cancel₀ hα.ne' h2
  have hcompl_pos : 0 < (gaussianReal 0 1).real {z : ℝ | |z| ≤ t}ᶜ := by
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := ((t + 1 : ℝ) : EReal)) (r := ((t + 2 : ℝ) : EReal))
      (EReal.coe_lt_coe_iff.2 (by linarith)) ?_
    rw [EReal.preimage_coe_Ioo]; intro z hz
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have ht_nonneg : 0 ≤ t := div_nonneg hκ.le (Real.sqrt_nonneg _)
    rw [abs_of_pos (by linarith [hz.1])]; linarith [hz.1]
  linarith [probReal_add_probReal_compl (μ := gaussianReal 0 1)
    (s := {z : ℝ | |z| ≤ t}) (isClosed_le continuous_abs continuous_const).measurableSet]

/-- **Unconditional positive base case (Lean with standard axioms).**
For `ρ = abs`, `F = gaussianReal 0 1`, and `γ = 1 / 4`, the nonlinear M-estimator system
`IsMEstimatorSystemSol abs (gaussianReal 0 1) (1 / 4) α κ` admits a positive solution `(α, κ)`
proved directly in Lean with standard axioms. -/
theorem exists_isMEstimatorSystemSol_abs_gaussian_quarter :
    ∃ α κ : ℝ, IsMEstimatorSystemSol abs (gaussianReal 0 1) (1 / 4) α κ := by
  let P : ℝ → ℝ := fun t ↦ cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) (-t)
  have hP_cont : Continuous P := by
    have hc : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.2
      fun x ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    exact hc.sub (hc.comp continuous_neg)
  have hP0 : P 0 = 0 := by simp [P]
  have hP1 : (1 / 4 : ℝ) ≤ P 1 := by
    have heq : (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) = P 1 := by
      simpa [P] using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
        (by norm_num : (-1 : ℝ) ≤ 1) Ioo_subset_Icc_self Subset.rfl
    rw [← heq, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun z ↦ gaussianPDFReal_nonneg 0 1 z)]
    have hconst : ∫ _ in Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 1 ≤
        ∫ z in Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 z := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc fun z hz ↦ ?_
      rw [gaussianPDFReal_def]; dsimp only; simp only [sub_zero, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith [hz.1, hz.2]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      smul_eq_mul, show (1 : ℝ) - -1 = 2 by ring] at hconst
    have hpdf : (1 / 4 : ℝ) ≤ 2 * gaussianPDFReal 0 1 1 := by
      rw [gaussianPDFReal_def]; dsimp only; simp only [sub_zero, NNReal.coe_one, mul_one, one_pow]
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
      have hsqrt : √(2 * π) < 4 :=
        (Real.sqrt_lt' (by norm_num)).2 (by linarith [Real.pi_le_four])
      have hinv : (1 / 4 : ℝ) < (√(2 * π))⁻¹ := by
        rw [one_div]; exact inv_strictAnti₀ (Real.sqrt_pos.2 (by positivity)) hsqrt
      nlinarith [Real.exp_pos (-1 / 2)]
    linarith
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one hP_cont.continuousOn
    ⟨by rw [hP0]; norm_num, hP1⟩
  have ht_pos : 0 < t := (ht_mem.1.eq_or_lt).resolve_left fun h0 ↦ by
    rw [← h0, hP0] at ht_eq; norm_num at ht_eq
  have hprob_t : (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} = 1 / 4 := by
    have hset : {z : ℝ | |z| ≤ t} = Icc (-t) t := by ext z; simp [abs_le]
    rw [hset]
    simpa [P, ht_eq] using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0
      one_ne_zero (by linarith : -t ≤ t) Ioo_subset_Icc_self Subset.rfl
  set m₂ := ∫ z : ℝ, (max (-t) (min t z)) ^ 2 ∂(gaussianReal 0 1)
  have hm₂_lt : m₂ < 1 / 4 := hprob_t ▸ gaussian_clip_sq_lt_prob ht_pos
  have hm₂_pos : 0 < m₂ := by
    have hsub : Ioo (t + 1) (t + 2) ⊆
        Function.support (fun z : ℝ ↦ (max (-t) (min t z)) ^ 2) := fun z hz ↦ by
      rw [Function.mem_support, min_eq_left (by linarith [hz.1]),
        max_eq_right (by linarith [hz.1])]; positivity
    have hmeas_pos : 0 < gaussianReal 0 1 (Ioo (t + 1) (t + 2)) :=
      (ENNReal.toReal_pos_iff.1 (TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (l := ((t + 1 : ℝ) : EReal)) (r := ((t + 2 : ℝ) : EReal))
        (EReal.coe_lt_coe_iff.2 (by linarith)) (by rw [EReal.preimage_coe_Ioo]))).1
    have hsupp : 0 < gaussianReal 0 1 (Function.support fun z : ℝ ↦ (max (-t) (min t z)) ^ 2) :=
      hmeas_pos.trans_le (measure_mono hsub)
    simpa [m₂] using (setIntegral_pos_iff_support_of_nonneg_ae (s := univ)
      (ae_of_all _ fun z ↦ sq_nonneg _) integrable_clip_sq.integrableOn).2 (by rwa [inter_univ])
  set α := √(m₂ / (1 / 4 - m₂))
  have hα_pos : 0 < α := Real.sqrt_pos.2 (div_pos hm₂_pos (by linarith))
  have hα_sq : α ^ 2 = m₂ / (1 / 4 - m₂) := Real.sq_sqrt (div_nonneg hm₂_pos.le (by linarith))
  set κ := t * √(α ^ 2 + 1)
  have hκ_pos : 0 < κ := mul_pos ht_pos (Real.sqrt_pos.2 (by positivity))
  have ht_rec : κ / √(α ^ 2 + 1) = t :=
    mul_div_cancel_right₀ t (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨he1, he2⟩ := abs_gaussian_system_eval hα_pos hκ_pos
  refine ⟨α, κ, isMEstimatorSystemSol_iff.2 ⟨hα_pos, hκ_pos, ?_, ?_⟩⟩
  · rw [he1, ht_rec, show ∫ z : ℝ, (max (-t) (min t z)) ^ 2 ∂(gaussianReal 0 1) = m₂ from rfl,
      hα_sq]
    have h1 : m₂ / (1 / 4 - m₂) + 1 = (1 / 4) / (1 / 4 - m₂) := by
      have hd2 : (1 / 4 : ℝ) - m₂ ≠ 0 := by linarith
      rw [div_add_one hd2]; ring
    rw [h1]; ring
  · rw [he2, ht_rec, hprob_t]

end BaseCaseAndSharpness

/-! ### 2. Convex Gaussian Min-Max Theorem for M-estimators -/

section CGMTPillar

/-- Law on `EuclideanSpace ℝ (Fin n)` of i.i.d. noise coordinates `ε_i = δ_i + σ z_i` where
`δ_i ~ F_tilde` and `z_i ~ F_smooth` are independent. -/
def cgmtNoiseMeasure (F_tilde F_smooth : Measure ℝ) (σ : ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦
    (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)).map
    (WithLp.equiv 2 (Fin n → ℝ)).symm

/-- Definitional unfolding of `cgmtNoiseMeasure`. -/
theorem cgmtNoiseMeasure_def (F_tilde F_smooth : Measure ℝ) (σ : ℝ) (n : ℕ) :
    cgmtNoiseMeasure F_tilde F_smooth σ n =
      (Measure.pi fun _ : Fin n ↦
        (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)).map
        (WithLp.equiv 2 (Fin n → ℝ)).symm := by rfl

/-- `cgmtNoiseMeasure` is a probability measure whenever `F_tilde` and `F_smooth` are probability
measures. -/
instance isProbabilityMeasure_cgmtNoiseMeasure (F_tilde F_smooth : Measure ℝ)
    [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth] (σ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (cgmtNoiseMeasure F_tilde F_smooth σ n) := by
  rw [cgmtNoiseMeasure_def]
  have h1 : ∀ _ : Fin n,
      IsProbabilityMeasure ((F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff
      (continuous_fst.add (continuous_const.mul continuous_snd)).measurable.aemeasurable).mpr
      inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable).mpr inferInstance

/-- At `σ = 0`, `cgmtNoiseMeasure F_tilde F_smooth 0 n` reduces to the i.i.d. product law of
`F_tilde` on `EuclideanSpace ℝ (Fin n)` whenever `F_smooth` is a probability measure. -/
theorem cgmtNoiseMeasure_zero (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_smooth]
    (n : ℕ) :
    cgmtNoiseMeasure F_tilde F_smooth 0 n =
      (Measure.pi fun _ : Fin n ↦ F_tilde).map (WithLp.equiv 2 (Fin n → ℝ)).symm := by
  rw [cgmtNoiseMeasure_def]
  have hmarg : (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + (0 : ℝ) * q.2) = F_tilde := by
    rw [show (fun q : ℝ × ℝ ↦ q.1 + (0 : ℝ) * q.2) = Prod.fst by funext q; simp,
      Measure.map_fst_prod, measure_univ, one_smul]
  simp_rw [hmarg]

private lemma subdiffDistSq_normLoss_ns {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (g w lam : ℝ) :
    subdiffDistSq ρ g w lam = subdiffDistSq (normLoss ρ L) g w (lam * L) := by
  simp only [subdiffDistSq_def]
  congr 1; ext y; simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / L, fun u ↦ ?_, by field_simp [hL.ne']⟩
    have h1 := div_le_div_of_nonneg_right (hs u) hL.le
    simp only [normLoss_def]
    linarith [show (ρ w + s * (u - w)) / L - ρ 0 / L =
      (ρ w - ρ 0) / L + s / L * (u - w) by ring,
      show (ρ u - ρ 0) / L = ρ u / L - ρ 0 / L by ring]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨L * s, fun u ↦ ?_, by ring⟩
    have h1 := mul_le_mul_of_nonneg_left (hs u) hL.le
    simp only [normLoss_def] at h1
    have ha : L * ((ρ u - ρ 0) / L) = ρ u - ρ 0 := mul_div_cancel₀ _ hL.ne'
    have hb : L * ((ρ w - ρ 0) / L + s * (u - w)) = ρ w - ρ 0 + (L * s) * (u - w) := by
      field_simp [hL.ne']
    linarith

private lemma continuous_toLp_fin_ns (n : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  rw [continuous_iff_continuousAt]; intro x; refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hcont : Continuous (fun y : Fin n → ℝ ↦ √(∑ i : Fin n, (y i - x i) ^ 2)) := by fun_prop
  refine ((hcont.tendsto x).eventually (by simpa using gt_mem_nhds hε)).mono fun y hy ↦ ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq]; simpa [Real.norm_eq_abs, sq_abs] using hy

private lemma continuous_opNorm_toEuclideanLin_ns (n p : ℕ) :
    Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖) := by
  rw [continuous_iff_continuousAt]; intro G₀; refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  refine (((by fun_prop : Continuous fun G : Matrix (Fin n) (Fin p) ℝ ↦
      √(∑ i : Fin n, ∑ j : Fin p, (G i j - G₀ i j) ^ 2)).tendsto G₀).eventually
    (by simpa using gt_mem_nhds hε)).mono fun G hG ↦ ?_
  let S := ∑ i : Fin n, ∑ j : Fin p, (G i j - G₀ i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiff : ‖(G - G₀).toEuclideanLin.toContinuousLinearMap‖ ≤ √S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq : ‖(G - G₀).toEuclideanLin v‖ ^ 2 ≤ S * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (G - G₀) i j) (fun j ↦ v j)
    change ‖(G - G₀).toEuclideanLin v‖ ≤ √S * ‖v‖
    nlinarith [norm_nonneg ((G - G₀).toEuclideanLin v),
      mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v), mul_pow (√S) ‖v‖ 2, Real.sq_sqrt hS_nn]
  rw [Real.dist_eq]
  exact ((abs_norm_sub_norm_le _ _).trans_eq (congrArg norm (by
    ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] :
    G.toEuclideanLin.toContinuousLinearMap - G₀.toEuclideanLin.toContinuousLinearMap =
      (G - G₀).toEuclideanLin.toContinuousLinearMap))).trans_lt (hdiff.trans_lt hG)

private lemma measurableSet_count_mul_abs_gt_ns (n : ℕ) (σ η c : ℝ) :
    MeasurableSet {z : Fin n → ℝ |
      c ≤ ((Finset.univ.filter fun i : Fin n ↦ η < |σ * z i|).card : ℝ)} := by
  have hm : Measurable (fun z : Fin n → ℝ ↦
      ((Finset.univ.filter fun i : Fin n ↦ η < |σ * z i|).card : ℝ)) := by
    rw [show (fun z : Fin n → ℝ ↦
        ((Finset.univ.filter fun i : Fin n ↦ η < |σ * z i|).card : ℝ)) =
        fun z ↦ ∑ i : Fin n, if η < |σ * z i| then (1 : ℝ) else 0 by
      ext z; simp [Finset.sum_boole]]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_const.mul (measurable_pi_apply i))))
      measurable_const measurable_const
  exact measurableSet_le measurable_const hm

private lemma measureReal_le_inter_of_ae_ns {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A E : Set Ω) (hE : ∀ᵐ x ∂μ, x ∈ E) :
    μ.real A ≤ μ.real (A ∩ E) := by
  have hcompl : μ Eᶜ = 0 := ae_iff.1 hE
  have hsub : A ⊆ (A ∩ E) ∪ Eᶜ := fun x hx ↦
    (em (x ∈ E)).elim (fun hxE ↦ Or.inl ⟨hx, hxE⟩) Or.inr
  calc μ.real A ≤ μ.real ((A ∩ E) ∪ Eᶜ) := measureReal_mono hsub
    _ ≤ μ.real (A ∩ E) + μ.real Eᶜ := measureReal_union_le _ _
    _ = μ.real (A ∩ E) := by simp [Measure.real_def, hcompl]

private lemma tendsto_p_atTop_ns {p : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ)) : Tendsto p atTop atTop := by
  rw [tendsto_atTop_atTop]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hp.eventually (le_mem_nhds (by linarith : γ / 2 < γ))).and (eventually_ge_atTop 1))
  intro b; refine ⟨max N₀ (Nat.ceil (2 * (b : ℝ) / γ) + 1), fun n hn ↦ ?_⟩
  obtain ⟨hdiv, hn1⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  exact_mod_cast le_trans ((show (b : ℝ) = (γ / 2) * (2 * (b : ℝ) / γ) by field_simp).trans_le
    (mul_le_mul_of_nonneg_left (le_trans (Nat.le_ceil _) (by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn))) (by positivity)))
    ((mul_le_mul_of_nonneg_right hdiv hn_pos.le).trans_eq (div_mul_cancel₀ _ hn_pos.ne'))

private lemma tendsto_sum_fin_ns {m : ℕ} (f : Fin m → ℕ → ℝ)
    (hf : ∀ k : Fin m, Tendsto (f k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k : Fin m, f k n) atTop (𝓝 0) := by
  induction m with
  | zero => simp
  | succ m ih => simp_rw [Fin.sum_univ_succ]; simpa using (hf 0).add (ih _ fun j ↦ hf j.succ)

private lemma measureReal_iUnion_fin_le_ns {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (S : Fin m → Set Ω) :
    P.real (⋃ k : Fin m, S k) ≤ ∑ k : Fin m, P.real (S k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (⋃ k : Fin (m + 1), S k) = S 0 ∪ ⋃ j : Fin m, S j.succ by
      ext x; simp [Fin.exists_fin_succ], Fin.sum_univ_succ]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (ih fun j ↦ S j.succ))

private lemma measurableSet_gordonPrimalVal_lt_ns
    {ρ₀ : ℝ → ℝ} (hLip : LipschitzWith 1 ρ₀) {n p : ℕ} (hn : 1 ≤ n)
    {S_x : Set (EuclideanSpace ℝ (Fin p))} (hSx_c : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    {S_y : Set (EuclideanSpace ℝ (Fin n))} (hSy_c : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {R_w : ℝ} (hRw : 0 ≤ R_w) (P : ℝ → Prop) (hP : MeasurableSet {x : ℝ | P x}) :
    MeasurableSet {q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) |
      P (gordonPrimalVal S_x S_y
        (moreauGordonPsi ρ₀ (R_w * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1)} := by
  have harg : Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦
      (q.1, WithLp.toLp 2 q.2)) :=
    continuous_fst.prodMk ((continuous_toLp_fin_ns n).comp continuous_snd)
  have hcont := (continuous_gordonPrimalVal_moreauGordonPsi hSx_c hSx_ne hSy_c hSy_ne hn
    (mul_nonneg hRw (Real.sqrt_nonneg (n : ℝ))) hLip).comp harg
  exact hP.preimage hcont.measurable

private lemma cgmt_nonDirac_pointwise {ρ₀ : ℝ → ℝ} {n p : ℕ} (hn : 1 ≤ n)
    (hLip₀ : LipschitzWith 1 ρ₀)
    {α δ δ' ε₀ R μ₀ σ_n M_α η_prof η : ℝ} (hα0 : 0 < α) (hδ0 : 0 < δ) (hδ'0 : 0 < δ')
    (hδ'_half : δ' ≤ α / 2) (hδ'_delta : δ' ≤ δ / (3 * α))
    (hlo : ε₀ ≤ α - δ') (hhi : α + δ' ≤ R) (hR0 : 0 < R) (hμ₀ : 0 ≤ μ₀)
    (hM_neg : M_α < 0) (hη_prof : 0 < η_prof) (hη0 : 0 < η)
    (hη_M : η ≤ (-M_α) / 8) (hη_prof_bd : η ≤ η_prof / 16)
    (h3ε₀ : 3 * ε₀ ≤ (-M_α) / 4) (hμ_R : (μ₀ / 2) * R ^ 2 ≤ η)
    {G : Matrix (Fin n) (Fin p) ℝ} {δ_vec z_vec : Fin n → ℝ}
    {hHat : EuclideanSpace ℝ (Fin p)}
    (hopt : IsMinOn (fun h : EuclideanSpace ℝ (Fin p) ↦
      shiftedEmpiricalLoss ρ₀ (WithLp.toLp 2 fun i ↦ δ_vec i + σ_n * z_vec i)
        (G.toEuclideanLin h) + (μ₀ / 2) * ‖h‖ ^ 2) univ hHat)
    (hnorm_le : ‖hHat‖ ≤ R)
    (hG_op : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * √(n : ℝ))
    (hz_good : ((Finset.univ.filter fun i : Fin n ↦ η / 4 < |σ_n * z_vec i|).card : ℝ) <
      (η / (12 * R)) ^ 2 * (n : ℝ))
    (h_upper : ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R,
      shiftedEmpiricalLoss ρ₀ (WithLp.toLp 2 δ_vec) (G.toEuclideanLin x) ≤ M_α + η)
    (h_lower : ∀ h : EuclideanSpace ℝ (Fin p),
      ‖h‖ ∈ Icc ε₀ (α - δ') ∪ Icc (α + δ') R →
      M_α + η_prof / 2 ≤ shiftedEmpiricalLoss ρ₀ (WithLp.toLp 2 δ_vec) (G.toEuclideanLin h)) :
    |‖hHat‖ ^ 2 - α ^ 2| < δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  let δ_lp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 δ_vec
  let ε_lp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ δ_vec i + σ_n * z_vec i
  have hpert : ∀ h : EuclideanSpace ℝ (Fin p), ‖h‖ ≤ R →
      |shiftedEmpiricalLoss ρ₀ ε_lp (G.toEuclideanLin h) -
        shiftedEmpiricalLoss ρ₀ δ_lp (G.toEuclideanLin h)| ≤ η := fun h hh ↦ by
    have hp0 := shiftedEmpiricalLoss_perturbation_le hn hLip₀ (by positivity : 0 < η / 4)
      G h ε_lp δ_lp
    have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ η / 4 < |ε_lp i - δ_lp i|) =
        Finset.univ.filter fun i : Fin n ↦ η / 4 < |σ_n * z_vec i| := by
      ext i; simp [ε_lp, δ_lp]
    rw [hcard_eq] at hp0
    have hsqrt_card : √(((Finset.univ.filter fun i : Fin n ↦
        η / 4 < |σ_n * z_vec i|).card : ℝ) / (n : ℝ)) ≤ η / (12 * R) :=
      (Real.sqrt_le_sqrt ((div_le_iff₀ hn_pos).2 hz_good.le)).trans_eq
        (Real.sqrt_sq (by positivity))
    have hop_div : ‖G.toEuclideanLin.toContinuousLinearMap‖ / √(n : ℝ) ≤ 3 :=
      (div_le_iff₀ hsqrt_pos).2 hG_op
    have hmul : 2 * √(((Finset.univ.filter fun i : Fin n ↦
          η / 4 < |σ_n * z_vec i|).card : ℝ) / (n : ℝ)) *
        (‖G.toEuclideanLin.toContinuousLinearMap‖ / √(n : ℝ)) * ‖h‖ ≤ η / 2 := by
      calc 2 * √(((Finset.univ.filter fun i : Fin n ↦
              η / 4 < |σ_n * z_vec i|).card : ℝ) / (n : ℝ)) *
            (‖G.toEuclideanLin.toContinuousLinearMap‖ / √(n : ℝ)) * ‖h‖
          ≤ 2 * (η / (12 * R)) * 3 * R := by gcongr
        _ = η / 2 := by field_simp [hR0.ne']; ring
    linarith only [hp0, hmul]
  obtain ⟨x, hx_mem, hx_le⟩ := h_upper
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_mem
  have hobj_hat_le : shiftedEmpiricalLoss ρ₀ ε_lp (G.toEuclideanLin hHat) +
      (μ₀ / 2) * ‖hHat‖ ^ 2 ≤ M_α + 3 * η := by
    have h1 : shiftedEmpiricalLoss ρ₀ ε_lp (G.toEuclideanLin x) ≤ M_α + 2 * η := by
      linarith only [(abs_le.1 (hpert x hx_norm)).2, hx_le]
    have h2 : (μ₀ / 2) * ‖x‖ ^ 2 ≤ η :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_norm 2)
        (div_nonneg hμ₀ zero_le_two)).trans hμ_R
    exact (hopt (mem_univ x)).trans (by linarith only [h1, h2])
  have hge_eps0 : ε₀ ≤ ‖hHat‖ := by
    by_contra! hlt
    have hhat_R : ‖hHat‖ ≤ R := hlt.le.trans (hlo.trans (by linarith only [hδ'0, hhi]))
    have hloss_zero : |shiftedEmpiricalLoss ρ₀ δ_lp (G.toEuclideanLin hHat)| ≤ 3 * ε₀ := by
      have hlip := abs_shiftedEmpiricalLoss_sub_le hn hLip₀ δ_lp (G.toEuclideanLin hHat) 0
      rw [shiftedEmpiricalLoss_zero, sub_zero, sub_zero] at hlip
      have hop := (G.toEuclideanLin.toContinuousLinearMap.le_opNorm hHat).trans
        (mul_le_mul_of_nonneg_right hG_op (norm_nonneg hHat))
      have hmul : (√(n : ℝ))⁻¹ * ‖G.toEuclideanLin hHat‖ ≤ 3 * ‖hHat‖ := by
        calc (√(n : ℝ))⁻¹ * ‖G.toEuclideanLin hHat‖
            ≤ (√(n : ℝ))⁻¹ * (3 * √(n : ℝ) * ‖hHat‖) :=
              mul_le_mul_of_nonneg_left hop (inv_nonneg.2 hsqrt_pos.le)
          _ = 3 * ‖hHat‖ := by field_simp [hsqrt_pos.ne']
      linarith only [hlip, hmul, hlt]
    have hobj_ge : M_α / 4 - η ≤
        shiftedEmpiricalLoss ρ₀ ε_lp (G.toEuclideanLin hHat) + (μ₀ / 2) * ‖hHat‖ ^ 2 := by
      have h1 : M_α / 4 ≤ shiftedEmpiricalLoss ρ₀ δ_lp (G.toEuclideanLin hHat) := by
        linarith only [(abs_le.1 hloss_zero).1, h3ε₀]
      have h2 : shiftedEmpiricalLoss ρ₀ δ_lp (G.toEuclideanLin hHat) - η ≤
          shiftedEmpiricalLoss ρ₀ ε_lp (G.toEuclideanLin hHat) := by
        linarith only [(abs_le.1 (hpert hHat hhat_R)).1]
      have h3 : 0 ≤ (μ₀ / 2) * ‖hHat‖ ^ 2 :=
        mul_nonneg (div_nonneg hμ₀ zero_le_two) (sq_nonneg _)
      linarith only [h1, h2, h3]
    linarith only [hobj_hat_le, hobj_ge, hη_M, hM_neg]
  have hnot_shell : ‖hHat‖ ∉ Icc ε₀ (α - δ') ∪ Icc (α + δ') R := by
    intro hmem
    have hlow := h_lower hHat hmem
    have h1 : shiftedEmpiricalLoss ρ₀ δ_lp (G.toEuclideanLin hHat) - η ≤
        shiftedEmpiricalLoss ρ₀ ε_lp (G.toEuclideanLin hHat) := by
      linarith only [(abs_le.1 (hpert hHat hnorm_le)).1]
    have h2 : 0 ≤ (μ₀ / 2) * ‖hHat‖ ^ 2 :=
      mul_nonneg (div_nonneg hμ₀ zero_le_two) (sq_nonneg _)
    linarith only [hobj_hat_le, hlow, h1, h2, hη_prof_bd, hη_prof]
  have hlo_lt : α - δ' < ‖hHat‖ := by
    by_contra! hle
    exact hnot_shell (Or.inl ⟨hge_eps0, hle⟩)
  have hhi_lt : ‖hHat‖ < α + δ' := by
    by_contra! hge
    exact hnot_shell (Or.inr ⟨hge, hnorm_le⟩)
  have hdiff_lt : |‖hHat‖ - α| < δ' := abs_lt.2 ⟨by linarith, by linarith⟩
  calc |‖hHat‖ ^ 2 - α ^ 2|
      = |‖hHat‖ - α| * (‖hHat‖ + α) := by
        rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith only [norm_nonneg hHat, hα0]), mul_comm]
    _ ≤ δ' * (5 / 2 * α) :=
        mul_le_mul hdiff_lt.le (by linarith only [hhi_lt, hδ'_half])
          (by linarith only [norm_nonneg hHat, hα0]) hδ'0.le
    _ ≤ (δ / (3 * α)) * (5 / 2 * α) :=
        mul_le_mul_of_nonneg_right hδ'_delta (by positivity)
    _ = 5 / 6 * δ := by field_simp [hα0.ne']; ring
    _ < δ := by linarith only [hδ0]

/-- **Convex Gaussian Min-Max Theorem (CGMT) for M-estimators (Thrampoulidis–Abbasi–Hassibi 2018,
Theorem 3.1 & Section 5.1).**
Let `p n / n → γ ∈ (0, 1)`, `0 ≤ μ n → 0`, and `σ n → 0` as `n → ∞`. Let `ρ : ℝ → ℝ` be convex,
`L`-Lipschitz (`0 < L`), and uniquely minimized at `0`, and let `F_tilde, F_smooth : Measure ℝ`
be probability measures. Suppose either `(F_tilde = Measure.dirac 0 ∧ α = 0)` or `F_tilde`
satisfies the nondegeneracy and subdifferential-distance conditions with `(α, κ)` uniquely solving
`IsMEstimatorSystemSol ρ F_tilde γ α κ`. Then for any measurable sequence of (unregularized or
vanishing-ridge-regularized) M-estimators `hHat n` minimizing
`h ↦ (1 / n) * ∑ i, ρ (ε_i - (G h)_i) + (μ n / 2) * ‖h‖ ^ 2` eventually almost surely under
`G ~ stdGaussianMatrix n (p n)` independent of `ε ~ cgmtNoiseMeasure F_tilde F_smooth (σ n) n`,
we have `‖hHat n (G, ε)‖ ^ 2 →^p α ^ 2`. -/
theorem cgmt_mEstimator_norm_sq_tendstoInProbability
    {γ L α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {μ σ : ℕ → ℝ} (hμ0 : ∀ n : ℕ, 0 ≤ μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (hσ : Tendsto σ atTop (𝓝 0))
    {ρ : ℝ → ℝ} (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ ρ)
    (hconv : ConvexOn ℝ univ ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    (hsol : (F_tilde = Measure.dirac 0 ∧ α = 0) ∨
      (0 < (F_tilde {w : ℝ | w ≠ 0}).toReal ∧
        (∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
          1 - γ + δ ≤ ∫ q : ℝ × ℝ, subdiffDistSq ρ q.1 q.2 lam
            ∂((gaussianReal 0 1).prod F_tilde)) ∧
        ∃ κ : ℝ, IsMEstimatorSystemSol ρ F_tilde γ α κ ∧
          ∀ α' κ' : ℝ, IsMEstimatorSystemSol ρ F_tilde γ α' κ' → α' = α ∧ κ' = κ))
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n : ℕ in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)),
      IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, ρ (q.2 i - (q.1.toEuclideanLin h) i) +
          (μ n / 2) * ‖h‖ ^ 2) univ (hHat n q))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)).real
        {q | δ < |‖hHat n q‖ ^ 2 - α ^ 2|}) atTop (𝓝 0) := by
  let ρ₀ := normLoss ρ L
  have hρ0 : ρ₀ 0 = 0 := normLoss_zero ρ L
  have hLip₀ : LipschitzWith 1 ρ₀ := lipschitzWith_normLoss hL hLip
  have hconv₀ : ConvexOn ℝ univ ρ₀ := convexOn_normLoss hL hconv
  have hmin₀ : ∀ x : ℝ, x ≠ 0 → 0 < ρ₀ x := min_normLoss hL hmin
  have hmin₀' : ∀ x : ℝ, x ≠ 0 → ρ₀ 0 < ρ₀ x := fun x hx ↦ by rw [hρ0]; exact hmin₀ x hx
  let μ₀ : ℕ → ℝ := fun n ↦ μ n / L
  have hμ₀0 : ∀ n : ℕ, 0 ≤ μ₀ n := fun n ↦ div_nonneg (hμ0 n) hL.le
  have hμ₀_tend : Tendsto μ₀ atTop (𝓝 0) := by simpa [μ₀] using hμ.div_const L
  have hopt₀ : ∀ᶠ n : ℕ in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)),
      IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ₀ n / 2) * ‖h‖ ^ 2)
        univ (hHat n q) := by
    filter_upwards [hopt] with n hq_ae
    filter_upwards [hq_ae] with q hq
    have h1 := (isMinOn_normLoss_iff hL q.2 q.1 (hHat n q)).1 (by simpa only [one_div] using hq)
    simpa only [shiftedEmpiricalLoss_def, ρ₀, μ₀, div_div, mul_comm 2 L] using h1
  rcases hsol with ⟨rfl, rfl⟩ | ⟨hW, hdom, κ, hsol_ρ, huniq_ρ⟩
  · have hdirac := dirac_mEstimator_norm_tendsto_zero hγ0 hγ1 hp hμ₀0 hσ hρ0 hLip₀ hconv₀ hmin₀
      F_smooth hmeas (by simpa only [cgmtNoiseMeasure_def] using hopt₀) (Real.sqrt_pos.2 hδ)
    refine hdirac.congr fun n ↦ ?_
    congr 2; ext q
    rw [zero_pow two_ne_zero, sub_zero, abs_of_nonneg (sq_nonneg ‖hHat n q‖)]
    constructor
    · intro h
      have h1 := pow_lt_pow_left₀ h (Real.sqrt_nonneg δ) two_ne_zero
      rwa [Real.sq_sqrt hδ.le] at h1
    · intro h
      have h1 : (√δ) ^ 2 < ‖hHat n q‖ ^ 2 := by rwa [Real.sq_sqrt hδ.le]
      rwa [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg δ),
        abs_of_nonneg (norm_nonneg (hHat n q))] at h1
  · let κ₀ := κ * L
    have hsol₀ : IsMEstimatorSystemSol ρ₀ F_tilde γ α κ₀ :=
      (isMEstimatorSystemSol_normLoss_iff hL hconv F_tilde).1 hsol_ρ
    have huniq₀ : ∀ α' κ' : ℝ, IsMEstimatorSystemSol ρ₀ F_tilde γ α' κ' →
        α' = α ∧ κ' = κ₀ := fun α' κ' h' ↦ by
      have h'' : IsMEstimatorSystemSol ρ₀ F_tilde γ α' ((κ' / L) * L) := by
        rwa [div_mul_cancel₀ _ hL.ne']
      obtain ⟨hα_eq, hκ_eq⟩ := huniq_ρ α' (κ' / L)
        ((isMEstimatorSystemSol_normLoss_iff hL hconv F_tilde).2 h'')
      exact ⟨hα_eq, by dsimp only [κ₀]; rw [← hκ_eq, div_mul_cancel₀ _ hL.ne']⟩
    have hdom₀ : ∃ δ₀ > (0 : ℝ), ∀ lam > (0 : ℝ),
        1 - γ + δ₀ ≤ ∫ q : ℝ × ℝ, subdiffDistSq ρ₀ q.1 q.2 lam
          ∂((gaussianReal 0 1).prod F_tilde) := by
      obtain ⟨δ₀, hδ₀, h⟩ := hdom
      refine ⟨δ₀, hδ₀, fun lam hlam ↦ ?_⟩
      have h1 := h (lam / L) (div_pos hlam hL)
      have hcongr : (fun q : ℝ × ℝ ↦ subdiffDistSq ρ q.1 q.2 (lam / L)) =
          fun q : ℝ × ℝ ↦ subdiffDistSq ρ₀ q.1 q.2 lam := by
        funext q; rw [subdiffDistSq_normLoss_ns hL, div_mul_cancel₀ _ hL.ne']
      rwa [hcongr] at h1
    obtain ⟨hα0, hκ₀0, hprof_neg⟩ :=
      mEstimatorProfile_sol_neg hγ0 hγ1 hconv₀ hLip₀ hmin₀' F_tilde hW hdom₀ hsol₀
    obtain ⟨R₀, hR₀, hbdd_tend⟩ := cgmt_mEstimator_norm_bounded hγ0 hγ1 hp hμ₀0 hσ hρ0 hLip₀
      hconv₀ hmin₀ F_tilde F_smooth hmeas (by simpa only [cgmtNoiseMeasure_def] using hopt₀)
    let δ' := min (α / 2) (δ / (3 * α))
    have hδ'0 : 0 < δ' := lt_min (half_pos hα0) (div_pos hδ (by positivity))
    have hδ'_half : δ' ≤ α / 2 := min_le_left _ _
    have hδ'_delta : δ' ≤ δ / (3 * α) := min_le_right _ _
    let R := max R₀ (α + δ')
    have hR0 : 0 < R := lt_of_lt_of_le hR₀ (le_max_left _ _)
    have hαR : α ≤ R := (by linarith only [hδ'0] : α ≤ α + δ').trans (le_max_right _ _)
    have hhi : α + δ' ≤ R := le_max_right _ _
    have hbdd_R : Tendsto (fun n : ℕ ↦
        ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)).real {q | R < ‖hHat n q‖})
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbdd_tend
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
      exact measureReal_mono fun q hq ↦ (le_max_left R₀ (α + δ')).trans_lt hq
    let M_α := mEstimatorProfile ρ₀ F_tilde γ α
    let ε₀ := min (α / 2) ((-M_α) / 12)
    have hε₀ : 0 < ε₀ := lt_min (half_pos hα0) (div_pos (neg_pos.2 hprof_neg) (by norm_num))
    have hlo : ε₀ ≤ α - δ' := by linarith only [min_le_left (α / 2) ((-M_α) / 12), hδ'_half]
    have h3ε₀ : 3 * ε₀ ≤ (-M_α) / 4 := by
      linarith only [min_le_right (α / 2) ((-M_α) / 12)]
    obtain ⟨η_prof, hη_prof, hgap⟩ := exists_gap_mEstimatorProfile_off_sol hγ0 hγ1 hconv₀ hLip₀
      hmin₀' F_tilde hsol₀ huniq₀ hε₀ hδ'0 hlo (R := R)
    let η := min ((-M_α) / 8) (η_prof / 16)
    have hη0 : 0 < η := lt_min (div_pos (neg_pos.2 hprof_neg) (by norm_num)) (by positivity)
    have hη_M : η ≤ (-M_α) / 8 := min_le_left _ _
    have hη_prof_bd : η ≤ η_prof / 16 := min_le_right _ _
    let R_w_c := max (3 * R) (κ₀ + 4 * α + 1)
    have hRw : max (3 * R) (κ₀ + 4 * α + 1) ≤ R_w_c := le_rfl
    have hRw_c_nn : 0 ≤ R_w_c := le_trans (by positivity) (le_max_left _ _)
    have hup_tend := moreauGordon_point_upper_tendsto hγ0 hγ1 hp hconv₀ hLip₀ hρ0 hmin₀ hsol₀
      hαR hRw hη0
    obtain ⟨m, r_lo, r_hi, hr_pos, _, hdet, hlo_tend⟩ := moreauGordon_compact_union_lower_tendsto
      hγ0 hγ1 hp hconv₀ hLip₀ hρ0 hmin₀ hε₀ hlo hδ'0 hhi (le_max_left _ _) hη_prof hgap
    have hop_tend := opNorm_stdGaussianMatrix_gt_three_tendsto hγ1 hp
    have hz_tend := measureReal_pi_count_mul_abs_gt_ge_tendsto F_smooth hσ
      (by positivity : 0 < η / 4) (by positivity : 0 < (η / (12 * R)) ^ 2)
    have hμ_ev : ∀ᶠ n : ℕ in atTop, (μ₀ n / 2) * R ^ 2 ≤ η := by
      have hμ_scaled : Tendsto (fun n ↦ (μ₀ n / 2) * R ^ 2) atTop (𝓝 0) := by
        simpa using (hμ₀_tend.div_const 2).mul_const (R ^ 2)
      exact hμ_scaled.eventually (ge_mem_nhds hη0)
    have hp_top := tendsto_p_atTop_ns hγ0 hp
    let P_n := fun n : ℕ ↦
      (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)
    let B_op : ∀ n : ℕ, Set (Matrix (Fin n) (Fin (p n)) ℝ) := fun n ↦
      {G | 3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖}
    let B_z : ∀ n : ℕ, Set (Fin n → ℝ) := fun n ↦
      {z | (η / (12 * R)) ^ 2 * (n : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n ↦ η / 4 < |σ n * z i|).card : ℝ)}
    let B_up : ∀ n : ℕ, Set (Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ)) := fun n ↦
      {q | M_α + η < gordonPrimalVal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p n))) R)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
        (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1}
    let Bk : Fin m → ∀ n : ℕ, Set (Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ)) := fun k n ↦
      {q | gordonPrimalVal {h : EuclideanSpace ℝ (Fin (p n)) | r_lo k ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi k}
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
        (moreauGordonPsi ρ₀ (R_w_c * √(n : ℝ)) (WithLp.toLp 2 q.2)) q.1 < M_α + η_prof / 2}
    let rhs : ℕ → ℝ := fun n ↦
      (P_n n).real {q | R < ‖hHat n q‖} +
        (TauCeti.Probability.stdGaussianMatrix n (p n)).real (B_op n) +
        (Measure.pi fun _ : Fin n ↦ F_smooth).real (B_z n) +
        ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          (Measure.pi fun _ : Fin n ↦ F_tilde)).real (B_up n) +
        ∑ k : Fin m, ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          (Measure.pi fun _ : Fin n ↦ F_tilde)).real (Bk k n)
    have hrhs_tend : Tendsto rhs atTop (𝓝 0) := by
      dsimp only [rhs, P_n, B_op, B_z, B_up, Bk, M_α, R_w_c]
      simpa only [add_zero] using (((hbdd_R.add hop_tend).add hz_tend).add hup_tend).add
        (tendsto_sum_fin_ns (fun k n ↦ ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          (Measure.pi fun _ : Fin n ↦ F_tilde)).real
            {q | gordonPrimalVal
              {h : EuclideanSpace ℝ (Fin (p n)) | r_lo k ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi k}
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
              (moreauGordonPsi ρ₀ (max (3 * R) (κ₀ + 4 * α + 1) * √(n : ℝ))
                (WithLp.toLp 2 q.2)) q.1 <
              mEstimatorProfile ρ₀ F_tilde γ α + η_prof / 2}) hlo_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, hp_top.eventually (eventually_ge_atTop 1), hopt₀,
      hμ_ev] with n (hn1 : 1 ≤ n) (hpn1 : 1 ≤ p n) hopt_n hμ_R_n
    let μG := TauCeti.Probability.stdGaussianMatrix n (p n)
    let μδ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F_tilde
    let μz : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F_smooth
    let με := cgmtNoiseMeasure F_tilde F_smooth (σ n) n
    let A : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
      {q | δ < |‖hHat n q‖ ^ 2 - α ^ 2|}
    let A_bd : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
      A ∩ {q | ‖hHat n q‖ ≤ R}
    have hA_bd_meas : MeasurableSet A_bd :=
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (((continuous_norm.measurable.comp (hmeas n)).pow_const 2).sub measurable_const))).inter
        (measurableSet_le (continuous_norm.measurable.comp (hmeas n)) measurable_const)
    have hsplit_bd : (P_n n).real A ≤ (P_n n).real {q | R < ‖hHat n q‖} + (P_n n).real A_bd := by
      have hsub : A ⊆ {q | R < ‖hHat n q‖} ∪ A_bd := fun q hq ↦
        if hR_lt : R < ‖hHat n q‖ then Or.inl hR_lt else Or.inr ⟨hq, not_lt.1 hR_lt⟩
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    let Φ : (Fin n → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ x.1 i + σ n * x.2 i
    let T := Prod.map (id : Matrix (Fin n) (Fin (p n)) ℝ → _) Φ
    have hmp_Φ : MeasurePreserving Φ (μδ.prod μz) με := by
      simpa only [Φ, με, cgmtNoiseMeasure_def] using
        measurePreserving_cgmtNoiseProd F_tilde F_smooth (σ n) n
    have hmp_T : MeasurePreserving T (μG.prod (μδ.prod μz)) (P_n n) :=
      (MeasurePreserving.id μG).prod hmp_Φ
    have hpre_Abd : (P_n n).real A_bd = (μG.prod (μδ.prod μz)).real (T ⁻¹' A_bd) :=
      (hmp_T.measureReal_preimage hA_bd_meas.nullMeasurableSet).symm
    let E_opt : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
      {q | IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ₀ n / 2) * ‖h‖ ^ 2) univ (hHat n q)}
    have hAE_T : ∀ᵐ x ∂(μG.prod (μδ.prod μz)), T x ∈ E_opt :=
      hmp_T.quasiMeasurePreserving.ae hopt_n
    have hinter_ae := measureReal_le_inter_of_ae_ns (μG.prod (μδ.prod μz)) (T ⁻¹' A_bd)
      (T ⁻¹' E_opt) hAE_T
    let projG : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) →
        Matrix (Fin n) (Fin (p n)) ℝ := Prod.fst
    let projZ : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → Fin n → ℝ :=
      fun x ↦ x.2.2
    let projGδ : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) →
        Matrix (Fin n) (Fin (p n)) ℝ × (Fin n → ℝ) := fun x ↦ (x.1, x.2.1)
    have hmp_G : MeasurePreserving projG (μG.prod (μδ.prod μz)) μG := measurePreserving_fst
    have hmp_Z : MeasurePreserving projZ (μG.prod (μδ.prod μz)) μz :=
      measurePreserving_snd.comp measurePreserving_snd
    have hmp_Gδ : MeasurePreserving projGδ (μG.prod (μδ.prod μz)) (μG.prod μδ) :=
      (MeasurePreserving.id μG).prod measurePreserving_fst
    have hBop_meas : MeasurableSet (B_op n) :=
      measurableSet_lt measurable_const (continuous_opNorm_toEuclideanLin_ns n (p n)).measurable
    have hBz_meas : MeasurableSet (B_z n) :=
      measurableSet_count_mul_abs_gt_ns n (σ n) (η / 4) ((η / (12 * R)) ^ 2 * (n : ℝ))
    have hBup_meas : MeasurableSet (B_up n) := by
      dsimp only [B_up]
      exact measurableSet_gordonPrimalVal_lt_ns hLip₀ hn1
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (p n))) R)
        ⟨0, Metric.mem_closedBall_self hR0.le⟩
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
        ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hRw_c_nn
        (fun x ↦ M_α + η < x) measurableSet_Ioi
    have hBk_meas : ∀ k : Fin m, MeasurableSet (Bk k n) := fun k ↦ by
      have hSx_c : IsCompact {h : EuclideanSpace ℝ (Fin (p n)) | r_lo k ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi k} :=
        IsCompact.of_isClosed_subset (isCompact_closedBall 0 (r_hi k))
          (isClosed_Icc.preimage continuous_norm)
          fun h hh ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hh.2
      have hSx_ne : {h : EuclideanSpace ℝ (Fin (p n)) | r_lo k ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi k}.Nonempty :=
        ⟨WithLp.toLp 2 (Pi.single ⟨0, hpn1⟩ (r_lo k) : Fin (p n) → ℝ),
          by simp [abs_of_pos (hr_pos k).1],
          by simpa [abs_of_pos (hr_pos k).1] using (hr_pos k).2⟩
      dsimp only [Bk]
      exact measurableSet_gordonPrimalVal_lt_ns hLip₀ hn1 hSx_c hSx_ne
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹)
        ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hRw_c_nn
        (fun x ↦ x < M_α + η_prof / 2) measurableSet_Iio
    have hsub_bad : (T ⁻¹' A_bd) ∩ (T ⁻¹' E_opt) ⊆
        (projG ⁻¹' B_op n) ∪ (projZ ⁻¹' B_z n) ∪ (projGδ ⁻¹' B_up n) ∪
          ⋃ k : Fin m, projGδ ⁻¹' Bk k n := by
      rintro ⟨G, δ_vec, z_vec⟩ ⟨⟨hA_mem, hbd_mem⟩, hopt_mem⟩
      by_contra hnot
      simp only [mem_union, mem_preimage, mem_iUnion, not_or, not_exists, B_op, B_z, B_up, Bk,
        mem_ofPred_eq, not_lt, not_le] at hnot
      rcases hnot with ⟨⟨⟨hG_op, hz_good⟩, hup⟩, hlo_shells⟩
      have h_upper := exists_norm_le_shiftedEmpiricalLoss_le_of_gordonPrimalVal_le hn1 hR0.le hLip₀
        hconv₀ (WithLp.toLp 2 δ_vec) G hG_op (le_max_left _ _) hup
      have h_lower := hdet n hn1 G δ_vec hG_op hlo_shells
      have hlt_δ := cgmt_nonDirac_pointwise hn1 hLip₀ hα0 hδ hδ'0 hδ'_half hδ'_delta hlo hhi
        hR0 (hμ₀0 n) hprof_neg hη_prof hη0 hη_M hη_prof_bd h3ε₀ hμ_R_n hopt_mem hbd_mem hG_op
        hz_good h_upper h_lower
      exact absurd (hA_mem : δ < |‖hHat n (T (G, δ_vec, z_vec))‖ ^ 2 - α ^ 2|) (not_lt.2 hlt_δ.le)
    have hU := (hinter_ae.trans (measureReal_mono hsub_bad)).trans
      ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
        (measureReal_iUnion_fin_le_ns (μG.prod (μδ.prod μz)) fun k ↦ projGδ ⁻¹' Bk k n)))
    rw [hmp_G.measureReal_preimage hBop_meas.nullMeasurableSet,
      hmp_Z.measureReal_preimage hBz_meas.nullMeasurableSet,
      hmp_Gδ.measureReal_preimage hBup_meas.nullMeasurableSet] at hU
    have hpre_Bk : ∀ k : Fin m,
        (μG.prod (μδ.prod μz)).real (projGδ ⁻¹' Bk k n) = (μG.prod μδ).real (Bk k n) :=
      fun k ↦ hmp_Gδ.measureReal_preimage (hBk_meas k).nullMeasurableSet
    simp_rw [hpre_Bk] at hU
    linarith only [hsplit_bd, hpre_Abd, hU]

/-- **Combined existence + CGMT convergence corollary for differentiable bounded-score losses.**
When `ρ` is convex, differentiable, uniquely minimized at `0`, with bounded derivative
`|deriv ρ x| ≤ M`, and `(F_tilde {0}).toReal = 0`, the nonlinear system
`IsMEstimatorSystemSol ρ F_tilde γ` has a unique solution `(α, κ)` (proved unconditionally by
`mEstimatorSystem_existsUnique_and_bound`) and every measurable sequence of vanishing-ridge
M-estimators under `cgmtNoiseMeasure F_tilde F_smooth (σ n) n` (`σ n → 0`) satisfies
`‖hHat n‖ ^ 2 →^p α ^ 2`. -/
theorem cgmt_mEstimator_norm_sq_of_differentiable
    {γ M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {μ σ : ℕ → ℝ} (hμ0 : ∀ n : ℕ, 0 ≤ μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (hσ : Tendsto σ atTop (𝓝 0))
    {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) (hbdd : ∀ x : ℝ, |deriv ρ x| ≤ M)
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    (hF0 : (F_tilde {0}).toReal = 0)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n : ℕ in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)),
      IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, ρ (q.2 i - (q.1.toEuclideanLin h) i) +
          (μ n / 2) * ‖h‖ ^ 2) univ (hHat n q)) :
    ∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F_tilde γ sol.1 sol.2 ∧
      ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ ↦
        ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
          (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)).real
          {q | δ < |‖hHat n q‖ ^ 2 - sol.1 ^ 2|}) atTop (𝓝 0) := by
  obtain ⟨hM_pos, hLip, hW, -, hdom⟩ :=
    system_conditions_of_differentiable_bounded_deriv hconv hdiff hmin hbdd hγ0 F_tilde hF0
  obtain ⟨c, -, -, hsys_apply⟩ := mEstimatorSystem_existsUnique_and_bound hγ0 hγ1
  obtain ⟨⟨sol, hsol, huniq⟩, -⟩ := hsys_apply ρ F_tilde M hM_pos hLip hconv hmin hW hdom
  refine ⟨sol, ⟨hsol, fun δ hδ ↦ ?_⟩, fun sol' hsol' ↦ huniq sol' hsol'.1⟩
  have huniq_pair : ∀ α' κ' : ℝ, IsMEstimatorSystemSol ρ F_tilde γ α' κ' →
      α' = sol.1 ∧ κ' = sol.2 := fun α' κ' h' ↦ by
    have heq := huniq (α', κ') h'
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  exact cgmt_mEstimator_norm_sq_tendstoInProbability hγ0 hγ1 hp hμ0 hμ hσ hM_pos hLip hconv hmin
    F_tilde F_smooth (Or.inr ⟨hW, hdom, sol.2, hsol, huniq_pair⟩) hmeas hopt hδ

end CGMTPillar

end ProbabilityTheory

end

end
