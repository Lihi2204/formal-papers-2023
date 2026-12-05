module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18634.Defs

import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Moments and Admissibility of Background Driving Lévy Measures $M_\alpha$

Formalization of Lemma 1 (`\label{lemma: moments}`) and Lévy / finite-variation admissibility of
$M_\alpha$ from Section 2 (`\label{sec: alpha times SD}`) of Grabchak and Zhang
(`arXiv:2305.18634`).

## Main declarations

- `Papers.«arxiv-2305.18634».bdlmMeasure_eq_lintegral_exp`,
  `Papers.«arxiv-2305.18634».bdlmMeasure_eq_lintegral_scaled_exp`,
  `Papers.«arxiv-2305.18634».bdlmMeasure_univ_eq_top`,
  `Papers.«arxiv-2305.18634».lintegral_rpow_norm_restrict_le_one_bdlmMeasure_lt_top_iff`,
  `Papers.«arxiv-2305.18634».lintegral_rpow_norm_restrict_gt_one_bdlmMeasure_lt_top_iff`: Lemma 1.
- `Papers.«arxiv-2305.18634».isLevyMeasure_bdlmMeasure`,
  `Papers.«arxiv-2305.18634».hasFiniteVarLevyMeasure_bdlmMeasure`: admissibility of $M_\alpha$.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 103–145 (`\label{lemma: moments}`) and 373–404 (proof of
  Lemma 1).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Lemma 1: Exponential Representations and Moment Equivalences for $M_\alpha$ -/

private lemma image_neg_exp_Ioi : (fun r : ℝ ↦ Real.exp (-r)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext u
  simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)⟩,
    fun ⟨hu0, hu1⟩ ↦ ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by
      rw [neg_neg, Real.exp_log hu0]⟩⟩

private lemma injOn_neg_exp_Ioi : InjOn (fun r : ℝ ↦ Real.exp (-r)) (Ioi (0 : ℝ)) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

private lemma hasDerivWithinAt_neg_exp (r : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-r)) (Ioi (0 : ℝ)) r := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-r) * (-1)) r :=
    (Real.hasDerivAt_exp (-r)).comp_of_eq r (hasDerivAt_neg r) rfl
  exact h.hasDerivWithinAt.congr_deriv (by ring)

/-- Exponential representation of $M_\alpha$ (`GrabchakZhangArXiv.tex` Lemma 1, `eq: M alpha 2`). -/
theorem bdlmMeasure_eq_lintegral_exp {d : ℕ} (α : ℝ) (ν : Measure (Vec d))
    {B : Set (Vec d)} (hB : MeasurableSet B) :
    bdlmMeasure α ν B =
      ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
        B.indicator (fun _ ↦ ENNReal.ofReal (r ^ (α - 1))) (Real.exp (-r) • y) ∂volume ∂ν := by
  rw [bdlmMeasure_apply α ν hB]
  refine lintegral_congr fun y ↦ ?_
  rw [← image_neg_exp_Ioi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ ↦ hasDerivWithinAt_neg_exp r) injOn_neg_exp_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hexp : 0 < Real.exp (-r) := Real.exp_pos (-r)
  rw [abs_of_neg (neg_lt_zero.mpr hexp), neg_neg]
  by_cases hmem : Real.exp (-r) • y ∈ B
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul hexp.le,
      Real.log_exp, neg_neg]
    congr 1
    rw [mul_left_comm, mul_inv_cancel₀ hexp.ne', mul_one]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

/-- Weibull-scaled exponential representation of $M_\alpha$ (`GrabchakZhangArXiv.tex` Lemma 1,
`eq: M alpha 2`). -/
theorem bdlmMeasure_eq_lintegral_scaled_exp {d : ℕ} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (ν : Measure (Vec d)) {B : Set (Vec d)} (hB : MeasurableSet B) :
    bdlmMeasure α ν B =
      ENNReal.ofReal θ⁻¹ * ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
        B.indicator 1 (Real.exp (-((α * r / θ) ^ α⁻¹)) • y) ∂volume ∂ν := by
  rw [bdlmMeasure_eq_lintegral_exp α ν hB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let f : ℝ → ℝ := fun r ↦ (α * r / θ) ^ α⁻¹
  have himg : f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, f]
    refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ Real.rpow_pos_of_pos (div_pos (mul_pos hα hr) hθ) _,
      fun hu ↦ ⟨θ * u ^ α / α, div_pos (mul_pos hθ (Real.rpow_pos_of_pos hu _)) hα, ?_⟩⟩
    have harg : α * (θ * u ^ α / α) / θ = u ^ α := by field_simp [hα.ne', hθ.ne']
    rw [harg, ← Real.rpow_mul hu.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  have hinj : InjOn f (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    have hpow := congrArg (fun x : ℝ ↦ x ^ α) h
    dsimp only [f] at hpow
    rw [← Real.rpow_mul (div_pos (mul_pos hα hr₁) hθ).le,
      ← Real.rpow_mul (div_pos (mul_pos hα hr₂) hθ).le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one, Real.rpow_one] at hpow
    have hmul := congrArg (fun x : ℝ ↦ θ * x / α) hpow
    field_simp [hα.ne', hθ.ne'] at hmul
    linarith
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (θ⁻¹ * (α * r / θ) ^ (α⁻¹ - 1)) (Ioi (0 : ℝ)) r := by
    intro r hr
    have hp : 0 < α * r / θ := div_pos (mul_pos hα hr) hθ
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ α⁻¹) (α⁻¹ * (α * r / θ) ^ (α⁻¹ - 1)) (α * r / θ) :=
      Real.hasDerivAt_rpow_const (Or.inl hp.ne')
    have hlin : HasDerivAt (fun t : ℝ ↦ α * t / θ) (α / θ) r := by
      simpa using ((hasDerivAt_id r).const_mul α).div_const θ
    have hcomp := hpow.comp r hlin
    have hval : α⁻¹ * (α * r / θ) ^ (α⁻¹ - 1) * (α / θ) =
        θ⁻¹ * (α * r / θ) ^ (α⁻¹ - 1) := by
      have : α⁻¹ * (α / θ) = θ⁻¹ := by field_simp [hα.ne', hθ.ne']
      calc α⁻¹ * (α * r / θ) ^ (α⁻¹ - 1) * (α / θ)
          = (α⁻¹ * (α / θ)) * (α * r / θ) ^ (α⁻¹ - 1) := by ring
        _ = θ⁻¹ * (α * r / θ) ^ (α⁻¹ - 1) := by rw [this]
    exact hcomp.hasDerivWithinAt.congr_deriv hval
  conv_lhs =>
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hp : 0 < α * r / θ := div_pos (mul_pos hα hr) hθ
  have hder_pos : 0 < θ⁻¹ * (α * r / θ) ^ (α⁻¹ - 1) :=
    mul_pos (inv_pos.mpr hθ) (Real.rpow_pos_of_pos hp _)
  rw [abs_of_pos hder_pos]
  by_cases hmem : Real.exp (-f r) • y ∈ B
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_mul hder_pos.le]
    congr 1
    dsimp only [f]
    rw [← Real.rpow_mul hp.le, mul_assoc, ← Real.rpow_add hp,
      show α⁻¹ - 1 + α⁻¹ * (α - 1) = 0 by field_simp [hα.ne']; ring, Real.rpow_zero, mul_one]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero, mul_zero]

/-- Infinite total mass of $M_\alpha$ (`GrabchakZhangArXiv.tex` Lemma 1):
$M_\alpha(\mathbb{R}^d) = \infty$ for any $\alpha > 0$ and $\nu \ne 0$. -/
theorem bdlmMeasure_univ_eq_top {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : ν ≠ 0) : bdlmMeasure α ν Set.univ = ⊤ := by
  rw [bdlmMeasure_eq_lintegral_scaled_exp hα zero_lt_one ν MeasurableSet.univ]
  simp only [inv_one, ENNReal.ofReal_one, one_mul, Set.indicator_univ, Pi.one_apply,
    lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi]
  exact ENNReal.top_mul (Measure.measure_univ_eq_zero.not.mpr hν)

private lemma measurable_lintegral_exp_rpow {d : ℕ} (α : ℝ) {f : Vec d → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (fun y : Vec d ↦ ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume) :=
  ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (α - 1))).mul
    (hf.comp ((Real.measurable_exp.comp measurable_snd.neg).smul
      measurable_fst))).lintegral_prod_right'

private lemma lintegral_bdlmMeasure_eq {d : ℕ} (α : ℝ) (ν : Measure (Vec d))
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂bdlmMeasure α ν =
      ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume ∂ν := by
  have hsimple : ∀ s : SimpleFunc (Vec d) ℝ≥0∞,
      ∫⁻ x, s x ∂bdlmMeasure α ν =
        ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (α - 1)) * s (Real.exp (-r) • y) ∂volume ∂ν := by
    intro s
    refine SimpleFunc.induction (fun c B hB ↦ ?_) (fun s₁ s₂ _ ih₁ ih₂ ↦ ?_) s
    · have hpw : ⇑(SimpleFunc.piecewise B hB (SimpleFunc.const (Vec d) c)
          (SimpleFunc.const (Vec d) 0)) = B.indicator fun _ ↦ c := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [hpw, lintegral_indicator_const hB, bdlmMeasure_eq_lintegral_exp α ν hB]
      have hm_ind : Measurable (fun y : Vec d ↦ ∫⁻ r in Ioi (0 : ℝ),
          B.indicator (fun _ ↦ ENNReal.ofReal (r ^ (α - 1))) (Real.exp (-r) • y) ∂volume) :=
        ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (α - 1))).indicator
          (((Real.measurable_exp.comp measurable_snd.neg).smul
            measurable_fst) hB)).lintegral_prod_right'
      rw [← lintegral_const_mul c hm_ind]
      refine lintegral_congr fun y ↦ ?_
      have hm : Measurable (fun r : ℝ ↦
          B.indicator (fun _ ↦ ENNReal.ofReal (r ^ (α - 1))) (Real.exp (-r) • y)) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (α - 1))).indicator
          (((Real.measurable_exp.comp measurable_neg).smul_const y) hB)
      rw [← lintegral_const_mul c hm]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      by_cases hmem : Real.exp (-r) • y ∈ B <;> simp [hmem, mul_comm]
    · simp only [FunLike.coe_add, Pi.add_apply, mul_add]
      rw [lintegral_add_left s₁.measurable, ih₁, ih₂,
        ← lintegral_add_left (measurable_lintegral_exp_rpow α s₁.measurable)]
      refine lintegral_congr fun y ↦ ?_
      have hm1 : Measurable (fun r : ℝ ↦
          ENNReal.ofReal (r ^ (α - 1)) * s₁ (Real.exp (-r) • y)) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (α - 1))).mul
          (s₁.measurable.comp ((Real.measurable_exp.comp measurable_neg).smul_const y))
      rw [lintegral_add_left hm1]
  let seq := SimpleFunc.eapprox f
  have hmono : Monotone seq := SimpleFunc.monotone_eapprox f
  have hsup : ∀ x, ⨆ n, (seq n x : ℝ≥0∞) = f x := SimpleFunc.iSup_eapprox_apply hf
  calc ∫⁻ x, f x ∂bdlmMeasure α ν
      = ⨆ n, ∫⁻ x, seq n x ∂bdlmMeasure α ν := by
        simp_rw [← hsup]
        exact lintegral_iSup (fun n ↦ (seq n).measurable) (fun _ _ h x ↦ hmono h x)
    _ = ⨆ n, ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (α - 1)) * seq n (Real.exp (-r) • y) ∂volume ∂ν := by
        simp_rw [hsimple]
    _ = ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume ∂ν := by
        rw [← lintegral_iSup (fun n ↦ measurable_lintegral_exp_rpow α (seq n).measurable)
          (fun _ _ h _ ↦ lintegral_mono fun _ ↦ mul_le_mul_of_nonneg_left (hmono h _) bot_le)]
        refine lintegral_congr fun y ↦ ?_
        have hm : ∀ n, Measurable (fun r : ℝ ↦
            ENNReal.ofReal (r ^ (α - 1)) * seq n (Real.exp (-r) • y)) := fun n ↦
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (α - 1))).mul
            ((seq n).measurable.comp ((Real.measurable_exp.comp measurable_neg).smul_const y))
        rw [← lintegral_iSup hm (fun _ _ h _ ↦ mul_le_mul_of_nonneg_left (hmono h _) bot_le)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [← ENNReal.mul_iSup, hsup]

private lemma norm_neg_exp_smul_le_one_iff {d : ℕ} {y : Vec d} (hy : y ≠ 0) {r : ℝ} (hr : 0 < r) :
    ‖Real.exp (-r) • y‖ ≤ 1 ↔ max 0 (Real.log ‖y‖) ≤ r := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), max_le_iff,
    and_iff_right hr.le, ← le_div_iff₀ hy_pos, one_div, Real.exp_neg,
    inv_le_inv₀ (Real.exp_pos _) hy_pos, ← Real.log_le_iff_le_exp hy_pos]

private lemma one_lt_norm_neg_exp_smul_iff {d : ℕ} (y : Vec d) {r : ℝ} (hr : 0 < r) :
    1 < ‖Real.exp (-r) • y‖ ↔ 1 < ‖y‖ ∧ r < Real.log ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  constructor
  · intro h
    have hexp1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
    have hy1 : 1 < ‖y‖ := by nlinarith [norm_nonneg y, Real.exp_pos (-r)]
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
    refine ⟨hy1, ?_⟩
    rw [← div_lt_iff₀ hy_pos, one_div, Real.exp_neg,
      inv_lt_inv₀ hy_pos (Real.exp_pos _), ← Real.lt_log_iff_exp_lt hy_pos] at h
    exact h
  · rintro ⟨hy1, hr_log⟩
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
    rw [← div_lt_iff₀ hy_pos, one_div, Real.exp_neg,
      inv_lt_inv₀ hy_pos (Real.exp_pos _), ← Real.lt_log_iff_exp_lt hy_pos]
    exact hr_log

private noncomputable def rpowExpIooInt (α p L : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo (0 : ℝ) L, ENNReal.ofReal (r ^ (α - 1) * Real.exp (-p * r))

private noncomputable def rpowExpIoiInt (α p a : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi a, ENNReal.ofReal (r ^ (α - 1) * Real.exp (-p * r))

private lemma rpowExpIoiInt_zero_eq {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    rpowExpIoiInt α p 0 = ENNReal.ofReal (Real.Gamma α / p ^ α) := by
  unfold rpowExpIoiInt
  have himg : (fun r : ℝ ↦ p * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ mul_pos hp hr,
      fun hu ↦ ⟨u / p, div_pos hu hp, mul_div_cancel₀ u hp.ne'⟩⟩
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ p * t) p (Ioi (0 : ℝ)) r :=
    fun r _ ↦ ((hasDerivAt_id r).const_mul p).hasDerivWithinAt.congr_deriv (mul_one p)
  have hscale :
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ (α - 1)) =
        ENNReal.ofReal (p ^ α) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (α - 1) * Real.exp (-p * r)) := by
    have hch :
        ∫⁻ u in (fun r : ℝ ↦ p * r) '' Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ (α - 1)) =
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal |p| * ENNReal.ofReal (Real.exp (-(p * r)) * (p * r) ^ (α - 1)) :=
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv
        (fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne' h) _
    rw [himg] at hch
    rw [hch, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [abs_of_pos hp, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hp.le hr.le,
      show p ^ α = p * p ^ (α - 1) by
        conv_lhs => rw [show α = 1 + (α - 1) by ring]; rw [Real.rpow_add hp, Real.rpow_one]]
    ring_nf
  have hgamma :
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ (α - 1)) =
        ENNReal.ofReal (Real.Gamma α) := by
    rw [Real.Gamma_eq_integral hα,
      ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hα)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))]
  rw [hgamma] at hscale
  have hpα : (0 : ℝ) < p ^ α := Real.rpow_pos_of_pos hp α
  have hdiv := congrArg (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (p ^ α)⁻¹ * x) hscale
  conv_lhs at hdiv =>
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpα.le), inv_mul_eq_div]
  conv_rhs at hdiv =>
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpα.le), inv_mul_cancel₀ hpα.ne',
      ENNReal.ofReal_one, one_mul]
  exact hdiv.symm

private lemma rpowExpIooInt_le_gamma {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (L : ℝ) :
    rpowExpIooInt α p L ≤ ENNReal.ofReal (Real.Gamma α / p ^ α) := by
  rw [← rpowExpIoiInt_zero_eq hα hp]
  exact lintegral_mono_set Ioo_subset_Ioi_self

private lemma rpowExpIooInt_one_pos {α p : ℝ} : 0 < rpowExpIooInt α p 1 := by
  refine (setLIntegral_pos_iff (ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const (α - 1)).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))))).mpr ?_
  have hsub : Ioo (0 : ℝ) 1 ⊆
      Function.support (fun r : ℝ ↦ ENNReal.ofReal (r ^ (α - 1) * Real.exp (-p * r))) ∩
        Ioo (0 : ℝ) 1 := fun r hr ↦ by
    refine ⟨Function.mem_support.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr ?_)), hr⟩
    exact mul_pos (Real.rpow_pos_of_pos hr.1 _) (Real.exp_pos _)
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma rpowExpIoiInt_pos {α p a : ℝ} (ha : 0 ≤ a) : 0 < rpowExpIoiInt α p a := by
  refine (setLIntegral_pos_iff (ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const (α - 1)).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))))).mpr ?_
  have hsub : Ioi a ⊆
      Function.support (fun r : ℝ ↦ ENNReal.ofReal (r ^ (α - 1) * Real.exp (-p * r))) ∩
        Ioi a := fun r hr ↦ by
    refine ⟨Function.mem_support.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr ?_)), hr⟩
    exact mul_pos (Real.rpow_pos_of_pos (ha.trans_lt hr) _) (Real.exp_pos _)
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma rpowExpIoiInt_upper {α p : ℝ} (_hα : 0 < α) (hp : 0 < p) :
    ∃ a₀ : ℝ, max (Real.log 2) 1 ≤ a₀ ∧
      ∀ a : ℝ, a₀ ≤ a →
        rpowExpIoiInt α p a ≤ ENNReal.ofReal ((2 / p) * a ^ (α - 1) * Real.exp (-p * a)) := by
  let a₀ : ℝ := max (Real.log 2) (2 * |α - 1| / p + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha₀_pos : 0 < a₀ := hlog2.trans_le (le_max_left _ _)
  have ha₀_one : (1 : ℝ) ≤ 2 * |α - 1| / p + 1 :=
    le_add_of_nonneg_left (div_nonneg (mul_nonneg two_pos.le (abs_nonneg _)) hp.le)
  have ha₀_ge : max (Real.log 2) 1 ≤ a₀ :=
    max_le (le_max_left _ _) (ha₀_one.trans (le_max_right _ _))
  refine ⟨a₀, ha₀_ge, fun a ha ↦ ?_⟩
  have ha_pos : 0 < a := ha₀_pos.trans_le ha
  have himg : (fun t : ℝ ↦ a * (1 + t)) '' Ioi (0 : ℝ) = Ioi a := by
    ext r
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by nlinarith, fun hr ↦ ⟨r / a - 1, ?_, ?_⟩⟩
    · rw [sub_pos, one_lt_div ha_pos]; exact hr
    · field_simp [ha_pos.ne']; ring
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ a * (1 + s)) a (Ioi (0 : ℝ)) t := fun t _ ↦ by
    simpa using (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul a).hasDerivWithinAt
  have hpa_bound : |α - 1| ≤ p * a / 2 := by
    have h1 : 2 * |α - 1| / p ≤ a :=
      le_trans (by linarith [le_max_right (Real.log 2) (2 * |α - 1| / p + 1)]) ha
    rw [div_le_iff₀ hp] at h1
    linarith
  have hgamma1 :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(p * a / 2) * t)) =
        ENNReal.ofReal (2 / (p * a)) := by
    have h1 := rpowExpIoiInt_zero_eq zero_lt_one (show 0 < p * a / 2 by positivity)
    unfold rpowExpIoiInt at h1
    simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, Real.rpow_one] at h1
    rw [h1]
    congr 1
    field_simp [hp.ne', ha_pos.ne']
  have hdom : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal |a| *
        ENNReal.ofReal ((a * (1 + t)) ^ (α - 1) * Real.exp (-p * (a * (1 + t)))) ≤
      ENNReal.ofReal (a ^ α * Real.exp (-p * a)) *
        ENNReal.ofReal (Real.exp (-(p * a / 2) * t)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have h1t : 0 < 1 + t := by linarith
    rw [abs_of_pos ha_pos, ← ENNReal.ofReal_mul ha_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow ha_pos.le h1t.le]
    have hexp_split :
        Real.exp (-p * (a * (1 + t))) = Real.exp (-p * a) * Real.exp (-p * a * t) := by
      rw [← Real.exp_add]; ring_nf
    have ha_pow : a * a ^ (α - 1) = a ^ α := by
      conv_rhs => rw [show α = 1 + (α - 1) by ring]
      rw [Real.rpow_add ha_pos, Real.rpow_one]
    have hpow_exp :
        (1 + t) ^ (α - 1) * Real.exp (-p * a * t) ≤ Real.exp (-(p * a / 2) * t) := by
      rcases le_total 1 α with hα1 | hα1
      · have h1t_pow : (1 + t) ^ (α - 1) ≤ Real.exp ((α - 1) * t) := by
          calc (1 + t) ^ (α - 1)
              ≤ (Real.exp t) ^ (α - 1) :=
                Real.rpow_le_rpow h1t.le (by linarith [Real.add_one_le_exp t])
                  (sub_nonneg.mpr hα1)
            _ = Real.exp ((α - 1) * t) := by rw [← Real.exp_mul]; ring_nf
        calc (1 + t) ^ (α - 1) * Real.exp (-p * a * t)
            ≤ Real.exp ((α - 1) * t) * Real.exp (-p * a * t) :=
              mul_le_mul_of_nonneg_right h1t_pow (Real.exp_pos _).le
          _ = Real.exp ((α - 1) * t + -p * a * t) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(p * a / 2) * t) :=
              Real.exp_le_exp.mpr (by nlinarith [(le_abs_self _).trans hpa_bound])
      · have hle1 : (1 + t) ^ (α - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (sub_nonpos.mpr hα1)
        calc (1 + t) ^ (α - 1) * Real.exp (-p * a * t)
            ≤ 1 * Real.exp (-p * a * t) :=
              mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
          _ = Real.exp (-p * a * t) := one_mul _
          _ ≤ Real.exp (-(p * a / 2) * t) :=
              Real.exp_le_exp.mpr (by nlinarith [mul_pos hp ha_pos])
    calc a * (a ^ (α - 1) * (1 + t) ^ (α - 1) * Real.exp (-p * (a * (1 + t))))
        = a ^ α * Real.exp (-p * a) * ((1 + t) ^ (α - 1) * Real.exp (-p * a * t)) := by
          rw [hexp_split, ← ha_pow]; ring
      _ ≤ a ^ α * Real.exp (-p * a) * Real.exp (-(p * a / 2) * t) := by gcongr
  calc rpowExpIoiInt α p a
      = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |a| *
          ENNReal.ofReal ((a * (1 + t)) ^ (α - 1) * Real.exp (-p * (a * (1 + t)))) := by
        unfold rpowExpIoiInt
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv
          (fun _ _ _ _ h ↦ add_left_cancel (mul_left_cancel₀ ha_pos.ne' h))]
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (a ^ α * Real.exp (-p * a)) *
            ENNReal.ofReal (Real.exp (-(p * a / 2) * t)) :=
        setLIntegral_mono' measurableSet_Ioi hdom
    _ = ENNReal.ofReal (a ^ α * Real.exp (-p * a)) * ENNReal.ofReal (2 / (p * a)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hgamma1]
    _ = ENNReal.ofReal ((2 / p) * a ^ (α - 1) * Real.exp (-p * a)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.exp_pos _).le)]
        congr 1
        have ha_pow : a ^ α = a * a ^ (α - 1) := by
          conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [Real.rpow_add ha_pos, Real.rpow_one]
        rw [ha_pow]; field_simp [hp.ne', ha_pos.ne']

private lemma lintegral_nu_annulus_lt_top {d : ℕ} {α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    {ν : Measure (Vec d)} (hν : IsBDLM α ν) {A B : ℝ} (hA : 0 < A) (_hB : A ≤ B) :
    (∫⁻ y in {y : Vec d | A < ‖y‖ ∧ ‖y‖ ≤ B}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) < ∞ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_ann : ∀ a b : ℝ, MeasurableSet {y : Vec d | a < ‖y‖ ∧ ‖y‖ ≤ b} := fun _ _ ↦
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hsmall : ∀ b : ℝ, b ≤ 2 →
      (∫⁻ y in {y : Vec d | A < ‖y‖ ∧ ‖y‖ ≤ b}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) < ∞ := by
    intro b hb2
    have hc : ENNReal.ofReal (b ^ p / A ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ∫⁻ y in {y : Vec d | A < ‖y‖ ∧ ‖y‖ ≤ b}, ENNReal.ofReal (‖y‖ ^ p) ∂ν
        ≤ ∫⁻ y in {y : Vec d | A < ‖y‖ ∧ ‖y‖ ≤ b},
            ENNReal.ofReal (b ^ p / A ^ 2) * ENNReal.ofReal (‖y‖ ^ 2) ∂ν := by
          refine setLIntegral_mono' (hm_ann A b) fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul
            (div_nonneg (Real.rpow_nonneg (hA.trans_le (hy.1.le.trans hy.2)).le p) (sq_nonneg A))]
          apply ENNReal.ofReal_le_ofReal
          have hp1 : ‖y‖ ^ p ≤ b ^ p := Real.rpow_le_rpow (norm_nonneg y) hy.2 hp.le
          have hp2 : A ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [hy.1]
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hA)]
          exact mul_le_mul hp1 hp2 (sq_nonneg A)
            (Real.rpow_nonneg (hA.trans_le (hy.1.le.trans hy.2)).le p)
      _ = ENNReal.ofReal (b ^ p / A ^ 2) *
            ∫⁻ y in {y : Vec d | A < ‖y‖ ∧ ‖y‖ ≤ b}, ENNReal.ofReal (‖y‖ ^ 2) ∂ν :=
          lintegral_const_mul' _ _ hc
      _ ≤ ENNReal.ofReal (b ^ p / A ^ 2) *
            ∫⁻ y in {y : Vec d | ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ 2) ∂ν :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set fun _ hy ↦ hy.2.trans hb2) bot_le
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc)
          (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).1
  rcases le_total B 2 with hB2 | h2B
  · exact hsmall B hB2
  · have hlarge :
        (∫⁻ y in {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ B}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) < ∞ := by
      have hc : ENNReal.ofReal (B ^ p / (Real.log 2) ^ α) ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ∫⁻ y in {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ B}, ENNReal.ofReal (‖y‖ ^ p) ∂ν
          ≤ ∫⁻ y in {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ B},
              ENNReal.ofReal (B ^ p / (Real.log 2) ^ α) *
                ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν := by
            refine setLIntegral_mono' (hm_ann 2 B) fun y hy ↦ ?_
            rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by linarith) p)
              (Real.rpow_nonneg hlog2.le α))]
            apply ENNReal.ofReal_le_ofReal
            have hp1 : ‖y‖ ^ p ≤ B ^ p := Real.rpow_le_rpow (norm_nonneg y) hy.2 hp.le
            have hlog : (Real.log 2) ^ α ≤ (Real.log ‖y‖) ^ α :=
              Real.rpow_le_rpow hlog2.le (Real.log_le_log (by norm_num) hy.1.le) hα.le
            rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hlog2 α)]
            exact mul_le_mul hp1 hlog (Real.rpow_nonneg hlog2.le α)
              (Real.rpow_nonneg (by linarith) p)
        _ = ENNReal.ofReal (B ^ p / (Real.log 2) ^ α) *
              ∫⁻ y in {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ B}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν :=
            lintegral_const_mul' _ _ hc
        _ ≤ ENNReal.ofReal (B ^ p / (Real.log 2) ^ α) *
              ∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set fun _ hy ↦ hy.1) bot_le
        _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc)
            (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).2
    have hunion : {y : Vec d | A < ‖y‖ ∧ ‖y‖ ≤ B} ⊆
        {y : Vec d | A < ‖y‖ ∧ ‖y‖ ≤ 2} ∪ {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ B} := by
      intro y hy
      rcases le_or_gt ‖y‖ 2 with h2 | h2
      · exact Or.inl ⟨hy.1, h2⟩
      · exact Or.inr ⟨h2, hy.2⟩
    exact (lintegral_mono_set hunion).trans_lt
      ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hsmall 2 le_rfl, hlarge⟩))

/-- Equivalence of $p$-th moment finiteness on $\{\|x\| \le 1\}$ between $M_\alpha$ and $\nu$
(`GrabchakZhangArXiv.tex` Lemma 1). -/
theorem lintegral_rpow_norm_restrict_le_one_bdlmMeasure_lt_top_iff {d : ℕ} {α p : ℝ}
    (hα : 0 < α) (hp : 0 < p) {ν : Measure (Vec d)} (hν : IsBDLM α ν) :
    (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ p) ∂bdlmMeasure α ν) < ∞ ↔
      (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ p) ∂ν) < ∞ := by
  have hs1 : MeasurableSet {x : Vec d | ‖x‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  let f : Vec d → ℝ≥0∞ := {x : Vec d | ‖x‖ ≤ 1}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ p))
  rw [← lintegral_indicator hs1]
  have hbdlm :
      (∫⁻ x, {x : Vec d | ‖x‖ ≤ 1}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ p)) x
        ∂bdlmMeasure α ν) =
      ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume ∂ν :=
    lintegral_bdlmMeasure_eq α ν
      ((ENNReal.measurable_ofReal.comp (measurable_norm.pow_const p)).indicator hs1)
  rw [hbdlm]
  have hinner_eq : ∀ y : Vec d, y ≠ 0 →
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume) =
        ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) := by
    intro y hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hset : Ioi (max 0 (Real.log ‖y‖)) =ᵐ[volume]
        {r : ℝ | 0 < r ∧ ‖Real.exp (-r) • y‖ ≤ 1} := by
      have hdiff : {r : ℝ | 0 < r ∧ ‖Real.exp (-r) • y‖ ≤ 1} \
          Ioi (max 0 (Real.log ‖y‖)) ⊆ {Real.log ‖y‖} := by
        intro r hr
        rcases hr with ⟨⟨hr0, hle⟩, hnot⟩
        have h1 := (norm_neg_exp_smul_le_one_iff hy hr0).mp hle
        rw [mem_Ioi, not_lt, le_max_iff] at hnot
        rcases hnot with h0 | hlog
        · linarith
        · simp only [mem_singleton_iff]
          linarith [hlog, (le_max_right 0 (Real.log ‖y‖)).trans h1]
      have hsub : Ioi (max 0 (Real.log ‖y‖)) ⊆ {r : ℝ | 0 < r ∧ ‖Real.exp (-r) • y‖ ≤ 1} := by
        intro r hr
        simp only [mem_Ioi, max_lt_iff, mem_ofPred_eq] at hr ⊢
        exact ⟨hr.1, (norm_neg_exp_smul_le_one_iff hy hr.1).mpr (max_le hr.1.le hr.2.le)⟩
      exact ae_eq_set.mpr
        ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp),
          measure_mono_null hdiff (measure_singleton _)⟩
    have hm_set : MeasurableSet {r : ℝ | 0 < r ∧ ‖Real.exp (-r) • y‖ ≤ 1} :=
      measurableSet_Ioi.inter (((Real.measurable_exp.comp measurable_neg).smul_const y) hs1)
    have hrew :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume) =
          ∫⁻ r in {r : ℝ | 0 < r ∧ ‖Real.exp (-r) • y‖ ≤ 1},
            ENNReal.ofReal (r ^ (α - 1)) * ENNReal.ofReal (‖Real.exp (-r) • y‖ ^ p) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hm_set]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : 0 < r <;> by_cases hmem : ‖Real.exp (-r) • y‖ ≤ 1 <;> simp [f, hr, hmem]
    rw [hrew, ← setLIntegral_congr hset, rpowExpIoiInt,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := (le_max_left _ _).trans_lt hr
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (Real.exp_pos _).le hy_pos.le, ← Real.exp_mul]
    ring_nf
  have h0_ae : ∀ᵐ y ∂ν, y ≠ 0 := by rw [ae_iff]; simpa using (isBDLM_iff.mp hν).1
  have hm02 : MeasurableSet {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hm2 : MeasurableSet {y : Vec d | 2 < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hsplit_nu :
      (∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume ∂ν) =
        (∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2},
          ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν) +
        (∫⁻ y in {y : Vec d | 2 < ‖y‖},
          ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν) := by
    rw [← lintegral_union (A := {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2}) hm2
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)]
    have hunion_ae :
        ({y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2} ∪ {y : Vec d | 2 < ‖y‖} : Set (Vec d)) =ᵐ[ν]
          Set.univ := by
      filter_upwards [h0_ae] with y hy
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      exact (le_or_gt ‖y‖ 2).imp (fun h ↦ ⟨norm_pos_iff.mpr hy, h⟩) id
    rw [setLIntegral_congr hunion_ae, setLIntegral_univ]
    exact lintegral_congr_ae (h0_ae.mono fun y hy ↦ hinner_eq y hy)
  obtain ⟨a₀, ha₀_ge, hup⟩ := rpowExpIoiInt_upper hα hp
  have ha₀_log2 : Real.log 2 ≤ a₀ := (le_max_left _ _).trans ha₀_ge
  have ha₀_one : 1 ≤ a₀ := (le_max_right _ _).trans ha₀_ge
  have htail_lt_top :
      (∫⁻ y in {y : Vec d | 2 < ‖y‖},
        ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν) < ∞ := by
    let K : ℝ := Real.exp a₀
    have h2_le_K : 2 ≤ K := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp a₀ := Real.exp_le_exp.mpr ha₀_log2
    have hmid_fin :
        (∫⁻ y in {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ K},
          ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν) < ∞ := by
      have h0_ne : rpowExpIoiInt α p 0 ≠ ⊤ := by
        rw [rpowExpIoiInt_zero_eq hα hp]; exact ENNReal.ofReal_ne_top
      calc ∫⁻ y in {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ K},
            ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν
          ≤ ∫⁻ y in {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ K},
              rpowExpIoiInt α p 0 * ENNReal.ofReal (‖y‖ ^ p) ∂ν := by
            refine setLIntegral_mono'
              (hm2.inter (measurableSet_le measurable_norm measurable_const)) fun _ _ ↦ ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right
              (lintegral_mono_set (Ioi_subset_Ioi (le_max_left _ _))) bot_le
        _ = rpowExpIoiInt α p 0 *
              ∫⁻ y in {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ K}, ENNReal.ofReal (‖y‖ ^ p) ∂ν :=
            lintegral_const_mul' _ _ h0_ne
        _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr h0_ne)
            (lintegral_nu_annulus_lt_top hα hp hν (by norm_num) h2_le_K)
    have hfar_fin :
        (∫⁻ y in {y : Vec d | K < ‖y‖},
          ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν) < ∞ := by
      have hc2_ne : ENNReal.ofReal (2 / p) ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ∫⁻ y in {y : Vec d | K < ‖y‖},
            ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν
          ≤ ∫⁻ y in {y : Vec d | K < ‖y‖},
              ENNReal.ofReal (2 / p) * ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν := by
            refine setLIntegral_mono'
              (measurableSet_lt measurable_const measurable_norm) fun y hy ↦ ?_
            have hy2 : 2 < ‖y‖ := h2_le_K.trans_lt hy
            have hy_pos : 0 < ‖y‖ := by linarith
            have hlog_pos : 0 < Real.log ‖y‖ := Real.log_pos (by linarith)
            have ha_ge : a₀ ≤ Real.log ‖y‖ := by
              rw [← Real.exp_le_exp, Real.exp_log hy_pos]; exact hy.le
            rw [max_eq_right hlog_pos.le]
            calc ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (Real.log ‖y‖)
                ≤ ENNReal.ofReal (‖y‖ ^ p) *
                    ENNReal.ofReal ((2 / p) * (Real.log ‖y‖) ^ (α - 1) *
                      Real.exp (-p * Real.log ‖y‖)) :=
                  mul_le_mul_of_nonneg_left (hup _ ha_ge) bot_le
              _ ≤ ENNReal.ofReal (2 / p) * ENNReal.ofReal ((Real.log ‖y‖) ^ α) := by
                  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _),
                    ← ENNReal.ofReal_mul (div_nonneg (by norm_num) hp.le)]
                  apply ENNReal.ofReal_le_ofReal
                  have hexp_p : Real.exp (-p * Real.log ‖y‖) = (‖y‖ ^ p)⁻¹ := by
                    rw [show -p * Real.log ‖y‖ = -(Real.log ‖y‖ * p) by ring,
                      Real.exp_neg, Real.exp_mul, Real.exp_log hy_pos, Real.rpow_def_of_pos hy_pos]
                  have hlog_pow :
                      (Real.log ‖y‖) ^ α = Real.log ‖y‖ * (Real.log ‖y‖) ^ (α - 1) := by
                    conv_lhs => rw [show α = 1 + (α - 1) by ring]
                    rw [Real.rpow_add hlog_pos, Real.rpow_one]
                  have h1_le_log : 1 ≤ Real.log ‖y‖ := ha₀_one.trans ha_ge
                  rw [hexp_p, hlog_pow,
                    show ‖y‖ ^ p * ((2 / p) * (Real.log ‖y‖) ^ (α - 1) * (‖y‖ ^ p)⁻¹) =
                      (2 / p) * (Real.log ‖y‖) ^ (α - 1) by
                        have hyp_ne : (‖y‖ ^ p) ≠ 0 := (Real.rpow_pos_of_pos hy_pos p).ne'
                        calc ‖y‖ ^ p * ((2 / p) * (Real.log ‖y‖) ^ (α - 1) * (‖y‖ ^ p)⁻¹)
                            = (‖y‖ ^ p * (‖y‖ ^ p)⁻¹) * ((2 / p) * (Real.log ‖y‖) ^ (α - 1)) := by
                              ring
                          _ = (2 / p) * (Real.log ‖y‖) ^ (α - 1) := by
                              rw [mul_inv_cancel₀ hyp_ne, one_mul]]
                  exact mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_left (Real.rpow_nonneg hlog_pos.le _) h1_le_log)
                    (div_nonneg (by norm_num) hp.le)
        _ = ENNReal.ofReal (2 / p) *
              ∫⁻ y in {y : Vec d | K < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν :=
            lintegral_const_mul' _ _ hc2_ne
        _ ≤ ENNReal.ofReal (2 / p) *
              ∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν :=
            mul_le_mul_of_nonneg_left
              (lintegral_mono_set fun _ hy ↦ h2_le_K.trans_lt hy) bot_le
        _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc2_ne)
            (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).2
    have hunion : {y : Vec d | 2 < ‖y‖} ⊆
        {y : Vec d | 2 < ‖y‖ ∧ ‖y‖ ≤ K} ∪ {y : Vec d | K < ‖y‖} := by
      intro y hy
      rcases le_or_gt ‖y‖ K with hK | hK
      · exact Or.inl ⟨hy, hK⟩
      · exact Or.inr hK
    exact (lintegral_mono_set hunion).trans_lt
      ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hmid_fin, hfar_fin⟩))
  rw [hsplit_nu, ENNReal.add_lt_top, and_iff_left htail_lt_top]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhigh_ne : rpowExpIoiInt α p 0 ≠ ⊤ := by
    rw [rpowExpIoiInt_zero_eq hα hp]; exact ENNReal.ofReal_ne_top
  have hlow_ne : rpowExpIoiInt α p (Real.log 2) ≠ ⊤ :=
    ne_of_lt ((lintegral_mono_set (Ioi_subset_Ioi hlog2_pos.le)).trans_lt
      (lt_top_iff_ne_top.mpr hhigh_ne))
  have hmid_iff :
      (∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2},
        ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν) < ∞ ↔
      (∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) < ∞ := by
    constructor
    · intro hfin
      have hle :
          rpowExpIoiInt α p (Real.log 2) *
            ∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ p) ∂ν ≤
          ∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2},
            ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν := by
        rw [← lintegral_const_mul' _ _ hlow_ne]
        refine setLIntegral_mono' hm02 fun y hy ↦ ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (lintegral_mono_set (Ioi_subset_Ioi
            (max_le hlog2_pos.le (Real.log_le_log hy.1 hy.2)))) bot_le
      rcases eq_or_ne
        (∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) ⊤ with htop | hne
      · rw [htop, ENNReal.mul_top (rpowExpIoiInt_pos hlog2_pos.le).ne'] at hle
        exact absurd (hle.trans_lt hfin) (lt_irrefl ⊤)
      · exact lt_top_iff_ne_top.mpr hne
    · intro hfin
      calc ∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2},
            ENNReal.ofReal (‖y‖ ^ p) * rpowExpIoiInt α p (max 0 (Real.log ‖y‖)) ∂ν
          ≤ ∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2},
              rpowExpIoiInt α p 0 * ENNReal.ofReal (‖y‖ ^ p) ∂ν := by
            refine setLIntegral_mono' hm02 fun _ _ ↦ ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right
              (lintegral_mono_set (Ioi_subset_Ioi (le_max_left _ _))) bot_le
        _ = rpowExpIoiInt α p 0 *
              ∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ p) ∂ν :=
            lintegral_const_mul' _ _ hhigh_ne
        _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hhigh_ne) hfin
  rw [hmid_iff]
  have hs02_eq :
      (∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) =
        (∫⁻ y in {y : Vec d | ‖y‖ ≤ 1}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) +
        (∫⁻ y in {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) := by
    have hs01_eq :
        (∫⁻ y in {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 1}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) =
          ∫⁻ y in {y : Vec d | ‖y‖ ≤ 1}, ENNReal.ofReal (‖y‖ ^ p) ∂ν := by
      refine setLIntegral_congr ?_
      filter_upwards [h0_ae] with y hy
      simp [norm_pos_iff, hy]
    have hunion : {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 2} =
        {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 1} ∪ {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2} := by
      ext y; simp only [mem_ofPred_eq, mem_union]
      refine ⟨fun ⟨h0, h2⟩ ↦ (le_or_gt ‖y‖ 1).imp (fun h1 ↦ ⟨h0, h1⟩) (fun h1 ↦ ⟨h1, h2⟩), ?_⟩
      rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
      · exact ⟨h0, h1.trans (by norm_num)⟩
      · exact ⟨zero_lt_one.trans h1, h2⟩
    have hm12 : MeasurableSet {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    rw [hunion, lintegral_union (A := {y : Vec d | 0 < ‖y‖ ∧ ‖y‖ ≤ 1}) hm12
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1), hs01_eq]
  rw [hs02_eq, ENNReal.add_lt_top,
    and_iff_left (lintegral_nu_annulus_lt_top hα hp hν zero_lt_one (by norm_num))]

/-- Equivalence of $p$-th moment finiteness on $\{\|x\| > 1\}$ between $M_\alpha$ and $\nu$
(`GrabchakZhangArXiv.tex` Lemma 1). -/
theorem lintegral_rpow_norm_restrict_gt_one_bdlmMeasure_lt_top_iff {d : ℕ} {α p : ℝ}
    (hα : 0 < α) (hp : 0 < p) {ν : Measure (Vec d)} (hν : IsBDLM α ν) :
    (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂bdlmMeasure α ν) < ∞ ↔
      (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂ν) < ∞ := by
  have hs1 : MeasurableSet {x : Vec d | 1 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  let f : Vec d → ℝ≥0∞ := {x : Vec d | 1 < ‖x‖}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ p))
  rw [← lintegral_indicator hs1]
  have hbdlm :
      (∫⁻ x, {x : Vec d | 1 < ‖x‖}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ p)) x
        ∂bdlmMeasure α ν) =
      ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume ∂ν :=
    lintegral_bdlmMeasure_eq α ν
      ((ENNReal.measurable_ofReal.comp (measurable_norm.pow_const p)).indicator hs1)
  rw [hbdlm]
  have hinner_eq : ∀ y : Vec d,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume) =
        {y : Vec d | 1 < ‖y‖}.indicator
          (fun y ↦ ENNReal.ofReal (‖y‖ ^ p) * rpowExpIooInt α p (Real.log ‖y‖)) y := by
    intro y
    by_cases hy : 1 < ‖y‖
    · have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy
      rw [Set.indicator_of_mem hy]
      have hset : Ioo (0 : ℝ) (Real.log ‖y‖) = {r : ℝ | 0 < r ∧ 1 < ‖Real.exp (-r) • y‖} := by
        ext r; simp only [mem_Ioo, mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (one_lt_norm_neg_exp_smul_iff y h1).mpr ⟨hy, h2⟩⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, ((one_lt_norm_neg_exp_smul_iff y h1).mp h2).2⟩⟩
      have hm_set : MeasurableSet {r : ℝ | 0 < r ∧ 1 < ‖Real.exp (-r) • y‖} :=
        measurableSet_Ioi.inter (((Real.measurable_exp.comp measurable_neg).smul_const y) hs1)
      have hrew :
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (α - 1)) * f (Real.exp (-r) • y) ∂volume) =
            ∫⁻ r in {r : ℝ | 0 < r ∧ 1 < ‖Real.exp (-r) • y‖},
              ENNReal.ofReal (r ^ (α - 1)) * ENNReal.ofReal (‖Real.exp (-r) • y‖ ^ p) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hm_set]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr : 0 < r <;> by_cases hmem : 1 < ‖Real.exp (-r) • y‖ <;> simp [f, hr, hmem]
      rw [hrew, ← hset, rpowExpIooInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
      congr 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (Real.exp_pos _).le hy_pos.le, ← Real.exp_mul]
      ring_nf
    · rw [Set.indicator_of_notMem hy]
      refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
      have hnot : ¬ (1 < ‖Real.exp (-r) • y‖) :=
        fun h ↦ hy ((one_lt_norm_neg_exp_smul_iff y hr.out).mp h).1
      simp [f, hnot]
  simp_rw [hinner_eq]
  rw [lintegral_indicator hs1]
  constructor
  · intro hfin
    let e1 : ℝ := Real.exp 1
    have h1_lt_e1 : 1 < e1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hunion : {y : Vec d | 1 < ‖y‖} ⊆
        {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ e1} ∪ {y : Vec d | e1 < ‖y‖} := by
      intro y hy
      rcases le_or_gt ‖y‖ e1 with he | he
      · exact Or.inl ⟨hy, he⟩
      · exact Or.inr he
    have hfar_fin : (∫⁻ y in {y : Vec d | e1 < ‖y‖}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) < ∞ := by
      have hm_far : MeasurableSet {y : Vec d | e1 < ‖y‖} :=
        measurableSet_lt measurable_const measurable_norm
      have hc_ne : rpowExpIooInt α p 1 ≠ ⊤ :=
        ne_of_lt ((rpowExpIooInt_le_gamma hα hp 1).trans_lt ENNReal.ofReal_lt_top)
      have hle :
          rpowExpIooInt α p 1 * ∫⁻ y in {y : Vec d | e1 < ‖y‖}, ENNReal.ofReal (‖y‖ ^ p) ∂ν ≤
            ∫⁻ y in {y : Vec d | 1 < ‖y‖},
              ENNReal.ofReal (‖y‖ ^ p) * rpowExpIooInt α p (Real.log ‖y‖) ∂ν := by
        rw [← lintegral_const_mul' _ _ hc_ne]
        calc ∫⁻ y in {y : Vec d | e1 < ‖y‖},
              rpowExpIooInt α p 1 * ENNReal.ofReal (‖y‖ ^ p) ∂ν
            ≤ ∫⁻ y in {y : Vec d | e1 < ‖y‖},
                ENNReal.ofReal (‖y‖ ^ p) * rpowExpIooInt α p (Real.log ‖y‖) ∂ν := by
              refine setLIntegral_mono' hm_far fun y hy ↦ ?_
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_left
                (lintegral_mono_set (Ioo_subset_Ioo_right ?_)) bot_le
              rw [← Real.exp_le_exp, Real.exp_log (zero_lt_one.trans (h1_lt_e1.trans hy))]
              exact hy.le
          _ ≤ ∫⁻ y in {y : Vec d | 1 < ‖y‖},
                ENNReal.ofReal (‖y‖ ^ p) * rpowExpIooInt α p (Real.log ‖y‖) ∂ν :=
              lintegral_mono_set fun _ hy ↦ h1_lt_e1.trans hy
      rcases eq_or_ne (∫⁻ y in {y : Vec d | e1 < ‖y‖}, ENNReal.ofReal (‖y‖ ^ p) ∂ν) ⊤ with
          htop | hne
      · rw [htop, ENNReal.mul_top rpowExpIooInt_one_pos.ne'] at hle
        exact absurd (hle.trans_lt hfin) (lt_irrefl ⊤)
      · exact lt_top_iff_ne_top.mpr hne
    exact (lintegral_mono_set hunion).trans_lt ((lintegral_union_le _ _ _).trans_lt
      (ENNReal.add_lt_top.mpr
        ⟨lintegral_nu_annulus_lt_top hα hp hν zero_lt_one h1_lt_e1.le, hfar_fin⟩))
  · intro hfin
    have hgamma_ne : ENNReal.ofReal (Real.Gamma α / p ^ α) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ∫⁻ y in {y : Vec d | 1 < ‖y‖},
          ENNReal.ofReal (‖y‖ ^ p) * rpowExpIooInt α p (Real.log ‖y‖) ∂ν
        ≤ ∫⁻ y in {y : Vec d | 1 < ‖y‖},
            ENNReal.ofReal (Real.Gamma α / p ^ α) * ENNReal.ofReal (‖y‖ ^ p) ∂ν := by
          refine setLIntegral_mono' hs1 fun _ _ ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (rpowExpIooInt_le_gamma hα hp _) bot_le
      _ = ENNReal.ofReal (Real.Gamma α / p ^ α) *
            ∫⁻ y in {y : Vec d | 1 < ‖y‖}, ENNReal.ofReal (‖y‖ ^ p) ∂ν :=
          lintegral_const_mul' _ _ hgamma_ne
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hgamma_ne) hfin

/-! ### 2. Admissibility of $M_\alpha$ as a Lévy and Finite-Variation Measure -/

private lemma lintegral_rpow_Ioo_eq {α L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    (∫⁻ r in Ioo (0 : ℝ) L, ENNReal.ofReal (r ^ (α - 1))) = ENNReal.ofReal (L ^ α / α) := by
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ (α - 1)) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_on : IntegrableOn (fun r : ℝ ↦ r ^ (α - 1)) (Ioo (0 : ℝ) L) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp hint)
  have heq : (∫ r in Ioo (0 : ℝ) L, r ^ (α - 1)) = L ^ α / α := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hr ↦ Real.rpow_nonneg hr.1.le _)]

private lemma bdlmMeasure_norm_gt_one_lt_top {d : ℕ} {α : ℝ} (hα : 0 < α)
    {ν : Measure (Vec d)} (hν : IsBDLM α ν) :
    bdlmMeasure α ν {x : Vec d | 1 < ‖x‖} < ∞ := by
  have hs1 : MeasurableSet {x : Vec d | 1 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [bdlmMeasure_eq_lintegral_exp α ν hs1]
  have hinner : ∀ y : Vec d,
      (∫⁻ r in Ioi (0 : ℝ),
          {x : Vec d | 1 < ‖x‖}.indicator (fun _ ↦ ENNReal.ofReal (r ^ (α - 1)))
            (Real.exp (-r) • y) ∂volume) =
        {y : Vec d | 1 < ‖y‖}.indicator
          (fun y ↦ ENNReal.ofReal ((Real.log ‖y‖) ^ α / α)) y := by
    intro y
    by_cases hy : 1 < ‖y‖
    · rw [Set.indicator_of_mem hy]
      have hset : Ioo (0 : ℝ) (Real.log ‖y‖) = {r : ℝ | 0 < r ∧ 1 < ‖Real.exp (-r) • y‖} := by
        ext r; simp only [mem_Ioo, mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (one_lt_norm_neg_exp_smul_iff y h1).mpr ⟨hy, h2⟩⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, ((one_lt_norm_neg_exp_smul_iff y h1).mp h2).2⟩⟩
      have hm_set : MeasurableSet {r : ℝ | 0 < r ∧ 1 < ‖Real.exp (-r) • y‖} :=
        measurableSet_Ioi.inter (((Real.measurable_exp.comp measurable_neg).smul_const y) hs1)
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_rpow_Ioo_eq hα (Real.log_pos hy),
        hset, ← lintegral_indicator hm_set]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : 0 < r <;> by_cases hmem : 1 < ‖Real.exp (-r) • y‖ <;> simp [hr, hmem]
    · rw [Set.indicator_of_notMem hy]
      refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
      have hnot : ¬ (1 < ‖Real.exp (-r) • y‖) :=
        fun h ↦ hy ((one_lt_norm_neg_exp_smul_iff y hr.out).mp h).1
      simp [hnot]
  simp_rw [hinner]
  rw [lintegral_indicator hs1]
  have hm1 : MeasurableSet {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hm2 : MeasurableSet {y : Vec d | 2 < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1 : ENNReal.ofReal ((Real.log 2) ^ α / α) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc2 : ENNReal.ofReal α⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpart1 :
      (∫⁻ y in {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2},
        ENNReal.ofReal ((Real.log ‖y‖) ^ α / α) ∂ν) < ∞ := by
    calc ∫⁻ y in {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2},
          ENNReal.ofReal ((Real.log ‖y‖) ^ α / α) ∂ν
        ≤ ∫⁻ y in {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2},
            ENNReal.ofReal ((Real.log 2) ^ α / α) * ENNReal.ofReal (‖y‖ ^ 2) ∂ν := by
          refine setLIntegral_mono' hm1 fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hlog2.le α) hα.le)]
          apply ENNReal.ofReal_le_ofReal
          have hlog_le : (Real.log ‖y‖) ^ α ≤ (Real.log 2) ^ α :=
            Real.rpow_le_rpow (Real.log_nonneg hy.1.le)
              (Real.log_le_log (zero_lt_one.trans hy.1) hy.2) hα.le
          have hsq : 1 ≤ ‖y‖ ^ 2 := by nlinarith [hy.1]
          have hnonneg : 0 ≤ (Real.log 2) ^ α / α :=
            div_nonneg (Real.rpow_nonneg hlog2.le α) hα.le
          calc (Real.log ‖y‖) ^ α / α
              ≤ (Real.log 2) ^ α / α := div_le_div_of_nonneg_right hlog_le hα.le
            _ ≤ ((Real.log 2) ^ α / α) * ‖y‖ ^ 2 := le_mul_of_one_le_right hnonneg hsq
      _ = ENNReal.ofReal ((Real.log 2) ^ α / α) *
            ∫⁻ y in {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ 2) ∂ν :=
          lintegral_const_mul' _ _ hc1
      _ ≤ ENNReal.ofReal ((Real.log 2) ^ α / α) *
            ∫⁻ y in {y : Vec d | ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ 2) ∂ν :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set fun _ hy ↦ hy.2) bot_le
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc1)
          (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).1
  have hpart2 :
      (∫⁻ y in {y : Vec d | 2 < ‖y‖},
        ENNReal.ofReal ((Real.log ‖y‖) ^ α / α) ∂ν) < ∞ := by
    calc ∫⁻ y in {y : Vec d | 2 < ‖y‖},
          ENNReal.ofReal ((Real.log ‖y‖) ^ α / α) ∂ν
        = ∫⁻ y in {y : Vec d | 2 < ‖y‖},
            ENNReal.ofReal α⁻¹ * ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν := by
          refine setLIntegral_congr_fun hm2 fun _ _ ↦ ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), inv_mul_eq_div]
      _ = ENNReal.ofReal α⁻¹ *
            ∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν :=
          lintegral_const_mul' _ _ hc2
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc2)
          (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).2
  have hunion : {y : Vec d | 1 < ‖y‖} ⊆
      {y : Vec d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2} ∪ {y : Vec d | 2 < ‖y‖} := by
    intro y hy
    rcases le_or_gt ‖y‖ 2 with h2 | h2
    · exact Or.inl ⟨hy, h2⟩
    · exact Or.inr h2
  exact (lintegral_mono_set hunion).trans_lt
    ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩))

/-- $M_\alpha$ is a Lévy measure whenever $\alpha > 0$ and $\nu$ satisfies the BDLM condition
(`GrabchakZhangArXiv.tex` line 111). -/
theorem isLevyMeasure_bdlmMeasure {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsBDLM α ν) : ProbabilityTheory.IsLevyMeasure (bdlmMeasure α ν) := by
  rw [ProbabilityTheory.isLevyMeasure_iff]
  refine ⟨?_, ?_⟩
  · rw [bdlmMeasure_apply α ν (measurableSet_singleton 0)]
    have hm_zero : Measurable (fun y : Vec d ↦ ∫⁻ r in Ioo (0 : ℝ) 1,
        ({0} : Set (Vec d)).indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹))
          (r • y) ∂volume) :=
      ((ENNReal.measurable_ofReal.comp
        (((Real.measurable_log.comp measurable_snd).neg.pow_const (α - 1)).mul
          measurable_snd.inv)).indicator
        ((measurable_snd.smul measurable_fst) (measurableSet_singleton 0))).lintegral_prod_right'
    rw [lintegral_eq_zero_iff hm_zero]
    have h0 : ∀ᵐ y ∂ν, y ≠ 0 := by rw [ae_iff]; simpa using (isBDLM_iff.mp hν).1
    filter_upwards [h0] with y hy
    refine setLIntegral_eq_zero measurableSet_Ioo fun r hr ↦ ?_
    simp [smul_ne_zero hr.out.1.ne' hy]
  · have huniv : (Set.univ : Set (Vec d)) = {x : Vec d | ‖x‖ ≤ 1} ∪ {x : Vec d | 1 < ‖x‖} := by
      ext x; simp [le_or_gt]
    have hm1 : MeasurableSet {x : Vec d | ‖x‖ ≤ 1} :=
      measurableSet_le measurable_norm measurable_const
    have hm2 : MeasurableSet {x : Vec d | 1 < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    rw [← setLIntegral_univ, huniv]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have hle2 :
          (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂bdlmMeasure α ν) ≤
            ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂bdlmMeasure α ν :=
        setLIntegral_mono' hm1 fun _ _ ↦ ENNReal.ofReal_le_ofReal (by simp)
      refine hle2.trans_lt
        ((lintegral_rpow_norm_restrict_le_one_bdlmMeasure_lt_top_iff hα (by norm_num) hν).mpr ?_)
      have hnu1 :
          (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂ν) ≤
            ∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ 2) ∂ν := by
        calc ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂ν
            ≤ ∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂ν :=
              lintegral_mono_set fun _ (hx : ‖_‖ ≤ 1) ↦ show ‖_‖ ≤ 2 from hx.trans (by norm_num)
          _ = ∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ 2) ∂ν := by
              refine setLIntegral_congr_fun (measurableSet_le measurable_norm measurable_const)
                fun _ _ ↦ by simp
      exact hnu1.trans_lt (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).1
    · have hle1 :
          (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂bdlmMeasure α ν) ≤
            bdlmMeasure α ν {x : Vec d | 1 < ‖x‖} := by
        calc ∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂bdlmMeasure α ν
            ≤ ∫⁻ _ in {x : Vec d | 1 < ‖x‖}, (1 : ℝ≥0∞) ∂bdlmMeasure α ν :=
              setLIntegral_mono' hm2 fun _ _ ↦ ENNReal.ofReal_le_one.mpr (min_le_right _ _)
          _ = bdlmMeasure α ν {x : Vec d | 1 < ‖x‖} := setLIntegral_one _
      exact hle1.trans_lt (bdlmMeasure_norm_gt_one_lt_top hα hν)

/-- $M_\alpha$ is a finite-variation Lévy measure whenever $\alpha > 0$ and $\nu$ is a finite BDLM
(`GrabchakZhangArXiv.tex` line 144). -/
theorem hasFiniteVarLevyMeasure_bdlmMeasure {d : ℕ} {α : ℝ} (hα : 0 < α)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν) :
    HasFiniteVarLevyMeasure (bdlmMeasure α ν) := by
  obtain ⟨hfin, hbdlm⟩ := isFiniteBDLM_iff.mp hν
  rw [hasFiniteVarLevyMeasure_iff]
  refine ⟨isLevyMeasure_bdlmMeasure hα hbdlm, ?_⟩
  have huniv : (Set.univ : Set (Vec d)) = {x : Vec d | ‖x‖ ≤ 1} ∪ {x : Vec d | 1 < ‖x‖} := by
    ext x; simp [le_or_gt]
  have hm1 : MeasurableSet {x : Vec d | ‖x‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  have hm2 : MeasurableSet {x : Vec d | 1 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [← setLIntegral_univ, huniv]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hle :
        (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (min ‖x‖ 1) ∂bdlmMeasure α ν) ≤
          ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (1 : ℝ)) ∂bdlmMeasure α ν :=
      setLIntegral_mono' hm1 fun _ _ ↦ ENNReal.ofReal_le_ofReal (by simp)
    refine hle.trans_lt
      ((lintegral_rpow_norm_restrict_le_one_bdlmMeasure_lt_top_iff hα zero_lt_one hbdlm).mpr ?_)
    have hnu1 :
        (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (1 : ℝ)) ∂ν) ≤ ν Set.univ := by
      calc ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (1 : ℝ)) ∂ν
          ≤ ∫⁻ _ in {x : Vec d | ‖x‖ ≤ 1}, (1 : ℝ≥0∞) ∂ν :=
            setLIntegral_mono' hm1 fun _ hx ↦ ENNReal.ofReal_le_one.mpr (by simpa using hx)
        _ = ν {x : Vec d | ‖x‖ ≤ 1} := setLIntegral_one _
        _ ≤ ν Set.univ := measure_mono (subset_univ _)
    exact hnu1.trans_lt (measure_lt_top ν Set.univ)
  · have hle :
        (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (min ‖x‖ 1) ∂bdlmMeasure α ν) ≤
          bdlmMeasure α ν {x : Vec d | 1 < ‖x‖} := by
      calc ∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (min ‖x‖ 1) ∂bdlmMeasure α ν
          ≤ ∫⁻ _ in {x : Vec d | 1 < ‖x‖}, (1 : ℝ≥0∞) ∂bdlmMeasure α ν :=
            setLIntegral_mono' hm2 fun _ _ ↦ ENNReal.ofReal_le_one.mpr (min_le_right _ _)
        _ = bdlmMeasure α ν {x : Vec d | 1 < ‖x‖} := setLIntegral_one _
    exact hle.trans_lt (bdlmMeasure_norm_gt_one_lt_top hα hbdlm)

end

end Papers.arxiv_2305_18634
