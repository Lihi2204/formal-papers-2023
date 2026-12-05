module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis,
   "Sharp upper bounds for integral quantities related to the Bellman function of
   three variables of the dyadic maximal operator", arXiv:2312.05498 (v1),
   https://arxiv.org/abs/2312.05498. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Real.MelasRoot
public import PaperLib.MeasureTheory.Integral.HardyAveraging
public import PaperLib.MeasureTheory.Integral.TreeMaximal

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Preliminaries for Three-Variable Dyadic Maximal Bellman Bounds

This module formalizes Section 2 (`\label{Section 2}`) of Eleftherios N. Nikolidakis,
"Sharp upper bounds for integral quantities related to the Bellman function of three variables of
the dyadic maximal operator" (`arXiv:2312.05498v1`):

1. The denominator parameter `bellmanG p q β = q * (p - 1) * (β + 1) - p * (q - 1)` together with
   its boundary evaluations, additive decomposition, and positivity for `1 < q < p` and `0 ≤ β`.
2. The one-parameter three-exponent maximal inequality (`\label{thm:1p1}`) for the tree maximal
   operator on a probability space, proved under standard Lean axioms by integrating the
   superlevel Melas inequality against `p * (p - q) * t ^ (p - q - 1)` above the global mean `f`.
3. The corresponding one-dimensional Hardy averaging inequalities on `(0, 1]` (`\label{eq:1p1}`)
   and on `(0, κ]` for `0 < κ` (`\label{eq:1p2}`), together with the linear change-of-variables
   scaling identities between `(0, 1]` and `(0, κ]`.
4. The power-law extremizer `prelimPowerExtremizer` (`\label{eq:1p3}`–`\label{eq:1p5}`), its
   positivity, antitonicity, `L^p`-integrability, exact `L^1`/`L^q`/`L^p` integrals on `(0, κ₀]`,
   subinterval ratio invariance on `(0, κ]` for `κ ∈ (0, κ₀]`, the eigenfunction relation
   `hardyAvg g t = ε₀ * g t`, and exact equality attainment in the Hardy averaging inequality at
   `β = ε₀ - 1`.

## Main declarations

- `Papers.«arxiv-2312.05498».bellmanG`,
  `Papers.«arxiv-2312.05498».bellmanG_def`,
  `Papers.«arxiv-2312.05498».bellmanG_zero`,
  `Papers.«arxiv-2312.05498».bellmanG_conj`,
  `Papers.«arxiv-2312.05498».bellmanG_eq_add`,
  `Papers.«arxiv-2312.05498».bellmanG_pos`
- `Papers.«arxiv-2312.05498».delis_nikolidakis_treeMaximal_ineq`,
  `Papers.«arxiv-2312.05498».delis_nikolidakis_treeMaximal_abs_ineq`
- `Papers.«arxiv-2312.05498».hardyAvg_comp_mul_left`,
  `Papers.«arxiv-2312.05498».integral_rpow_hardyAvg_scale`,
  `Papers.«arxiv-2312.05498».hardyAvg_prelim_ineq`,
  `Papers.«arxiv-2312.05498».hardyAvg_prelim_ineq_unit`
- `Papers.«arxiv-2312.05498».prelimPowerExtremizer`,
  `Papers.«arxiv-2312.05498».prelimPowerExtremizer_def`,
  `Papers.«arxiv-2312.05498».prelimPowerExtremizer_pos`,
  `Papers.«arxiv-2312.05498».antitoneOn_prelimPowerExtremizer`,
  `Papers.«arxiv-2312.05498».integrableOn_rpow_prelimPowerExtremizer`,
  `Papers.«arxiv-2312.05498».integral_hardyPowerProfile_eq_iff`,
  `Papers.«arxiv-2312.05498».integral_prelimPowerExtremizer`,
  `Papers.«arxiv-2312.05498».integral_rpow_q_prelimPowerExtremizer`,
  `Papers.«arxiv-2312.05498».integral_rpow_p_prelimPowerExtremizer`,
  `Papers.«arxiv-2312.05498».ratio_prelimPowerExtremizer_eq`,
  `Papers.«arxiv-2312.05498».hardyAvg_prelimPowerExtremizer`,
  `Papers.«arxiv-2312.05498».hardyAvg_prelim_ineq_eq_powerExtremizer`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{Section 2}`):
- `\label{thm:1p1}`: `bellmanG`, `delis_nikolidakis_treeMaximal_ineq`,
  `delis_nikolidakis_treeMaximal_abs_ineq`.
- `\label{eq:1p1}`: `hardyAvg_prelim_ineq_unit`.
- `\label{eq:1p2}`: `hardyAvg_prelim_ineq`, `hardyAvg_comp_mul_left`,
  `integral_rpow_hardyAvg_scale`.
- `\label{eq:1p3}`, `\label{eq:1p4}`, and Comment A: `prelimPowerExtremizer`,
  `integral_hardyPowerProfile_eq_iff`, `integral_prelimPowerExtremizer`,
  `integral_rpow_q_prelimPowerExtremizer`, `integral_rpow_p_prelimPowerExtremizer`,
  `ratio_prelimPowerExtremizer_eq`.
- `\label{eq:1p5}` and Comment B: `hardyAvg_prelimPowerExtremizer`,
  `hardyAvg_prelim_ineq_eq_powerExtremizer`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal

namespace Papers.arxiv_2312_05498

open MeasureTheory

/-! ### Section 1: The denominator parameter `bellmanG` -/

section BellmanG

/-- The denominator parameter `G(p, q, β) = q * (p - 1) * (β + 1) - p * (q - 1)` governing the
three-exponent maximal and Hardy averaging inequalities. -/
def bellmanG (p q β : ℝ) : ℝ :=
  q * (p - 1) * (β + 1) - p * (q - 1)

/-- Definitional expansion of `bellmanG`. -/
theorem bellmanG_def (p q β : ℝ) :
    bellmanG p q β = q * (p - 1) * (β + 1) - p * (q - 1) := rfl

/-- Evaluation at `β = 0`: `bellmanG p q 0 = p - q`. -/
@[simp, grind =]
theorem bellmanG_zero (p q : ℝ) : bellmanG p q 0 = p - q := by
  rw [bellmanG_def]
  ring

/-- Evaluation at the conjugate parameter `β = 1 / (p - 1)`: `bellmanG p q (1 / (p - 1)) = p` for
`1 < p`. -/
theorem bellmanG_conj {p q : ℝ} (hp : 1 < p) : bellmanG p q (1 / (p - 1)) = p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [bellmanG_def]
  field_simp [hp1]
  ring

/-- Additive decomposition `bellmanG p q β = (p - q) * (β + 1) + p * (q - 1) * β`. -/
theorem bellmanG_eq_add (p q β : ℝ) :
    bellmanG p q β = (p - q) * (β + 1) + p * (q - 1) * β := by
  rw [bellmanG_def]
  ring

/-- Strict positivity `0 < bellmanG p q β` for `1 < q < p` and `0 ≤ β`. -/
theorem bellmanG_pos {p q β : ℝ} (hq : 1 < q) (hqp : q < p) (hβ : 0 ≤ β) :
    0 < bellmanG p q β := by
  rw [bellmanG_eq_add]
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp0 : 0 < p := (zero_lt_one.trans hq).trans hqp
  have hβ1 : 0 < β + 1 := by linarith
  have h1 : 0 < (p - q) * (β + 1) := mul_pos hpq hβ1
  have h2 : 0 ≤ p * (q - 1) * β := by positivity
  linarith

end BellmanG

/-! ### Section 2: Superlevel Tonelli integration and the tree maximal inequality -/

section TreeMaximalPrelim

private lemma setLIntegral_Ioo_rpow_sub_one {r a b : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (r - 1)) =
      ENNReal.ofReal ((b ^ r - a ^ r) / r) := by
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1)) (Ioo a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun t : ℝ ↦ t ^ (r - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg (ha0.trans ht.1.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, _root_.integral_rpow (Or.inl (by linarith)),
    sub_add_cancel]

private lemma lintegral_Ioi_ofReal_rpow_inter_lt {r a b : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a)
    (hab : a ≤ b) :
    ∫⁻ t in Ioi a, {t : ℝ | t < b}.indicator (fun t ↦ ENNReal.ofReal (t ^ (r - 1))) t =
      ENNReal.ofReal ((b ^ r - a ^ r) / r) := by
  have hmeas : MeasurableSet {t : ℝ | t < b} := measurableSet_Iio
  have hinter : {t : ℝ | t < b} ∩ Ioi a = Ioo a b := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨htb, hat⟩ ↦ ⟨hat, htb⟩, fun ⟨hat, htb⟩ ↦ ⟨htb, hat⟩⟩
  rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas, hinter]
  exact setLIntegral_Ioo_rpow_sub_one hr ha0 hab

private lemma tonelli_superlevel_mul_rpow {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SigmaFinite ν] {u w : α → ℝ} (hu : AEMeasurable u ν) (hw : AEMeasurable w ν)
    (hw_nn : ∀ᵐ x ∂ν, 0 ≤ w x) {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a)
    (hau : ∀ᵐ x ∂ν, a ≤ u x) :
    ∫⁻ t in Ioi a, (∫⁻ x in {x | t < u x}, ENNReal.ofReal (w x) ∂ν) *
        ENNReal.ofReal (t ^ (r - 1)) =
      ENNReal.ofReal (1 / r) *
        ∫⁻ x, ENNReal.ofReal (w x * (u x ^ r - a ^ r)) ∂ν := by
  classical
  let u' : α → ℝ := hu.mk u
  let w' : α → ℝ := hw.mk w
  have hu_ae : u =ᵐ[ν] u' := hu.ae_eq_mk
  have hw_ae : w =ᵐ[ν] w' := hw.ae_eq_mk
  have hu'_m : Measurable u' := hu.measurable_mk
  have hw'_m : Measurable w' := hw.measurable_mk
  let K : ℝ × α → ℝ≥0∞ :=
    fun z ↦ if z.1 < u' z.2 then ENNReal.ofReal (w' z.2) * ENNReal.ofReal (z.1 ^ (r - 1)) else 0
  have hK_m : Measurable K := by
    have hm_set : MeasurableSet {z : ℝ × α | z.1 < u' z.2} :=
      measurableSet_lt measurable_fst (hu'_m.comp measurable_snd)
    have hm_val : Measurable (fun z : ℝ × α ↦
        ENNReal.ofReal (w' z.2) * ENNReal.ofReal (z.1 ^ (r - 1))) :=
      (ENNReal.measurable_ofReal.comp (hw'_m.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
    have hK_eq : K = {z : ℝ × α | z.1 < u' z.2}.indicator
        (fun z ↦ ENNReal.ofReal (w' z.2) * ENNReal.ofReal (z.1 ^ (r - 1))) := by
      ext z; simp [K, indicator_apply]
    exact hK_eq ▸ hm_val.indicator hm_set
  have hLHS : ∫⁻ t in Ioi a, (∫⁻ x in {x | t < u x}, ENNReal.ofReal (w x) ∂ν) *
        ENNReal.ofReal (t ^ (r - 1)) =
      ∫⁻ t in Ioi a, ∫⁻ x, K (t, x) ∂ν := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hset_ae : ({x | t < u x} : Set α) =ᵐ[ν] {x | t < u' x} :=
      hu_ae.mono fun x hx ↦ by simp only [Set.mem_ofPred_eq, hx]
    have hw_eq : ∫⁻ x in {x | t < u x}, ENNReal.ofReal (w x) ∂ν =
        ∫⁻ x in {x | t < u' x}, ENNReal.ofReal (w' x) ∂ν := by
      rw [setLIntegral_congr hset_ae]
      exact lintegral_congr_ae
        (ae_restrict_of_ae (hw_ae.mono fun _ hx ↦ congrArg ENNReal.ofReal hx))
    rw [hw_eq, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurableSet_lt measurable_const hu'_m)]
    exact lintegral_congr fun x ↦ by simp [K, indicator_apply]
  have hRHS : ∫⁻ x, (∫⁻ t in Ioi a, K (t, x)) ∂ν =
      ENNReal.ofReal (1 / r) * ∫⁻ x, ENNReal.ofReal (w x * (u x ^ r - a ^ r)) ∂ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hu_ae, hw_ae, hw_nn, hau] with x hux hwx hwx_nn hax
    have hK_x : (fun t ↦ K (t, x)) =
        fun t ↦ ENNReal.ofReal (w' x) *
          {t : ℝ | t < u' x}.indicator (fun t ↦ ENNReal.ofReal (t ^ (r - 1))) t := by
      ext t
      simp [K, indicator_apply]
    rw [hK_x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hux, ← hwx,
      lintegral_Ioi_ofReal_rpow_inter_lt hr ha0 hax]
    have hdiff_nn : 0 ≤ u x ^ r - a ^ r :=
      sub_nonneg.mpr (Real.rpow_le_rpow ha0 hax hr.le)
    rw [← ENNReal.ofReal_mul hwx_nn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hLHS, lintegral_lintegral_swap hK_m.aemeasurable, hRHS]

private lemma integrable_rpow_sub_mul_rpow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u w : α → ℝ} {p q : ℝ} (hq : 1 < q) (hqp : q < p)
    (hu_meas : AEMeasurable u ν) (hw_meas : AEMeasurable w ν)
    (hu_nn : ∀ᵐ x ∂ν, 0 ≤ u x) (hw_nn : ∀ᵐ x ∂ν, 0 ≤ w x)
    (hup : Integrable (fun x ↦ u x ^ p) ν) (hwp : Integrable (fun x ↦ w x ^ p) ν) :
    Integrable (fun x ↦ u x ^ (p - q) * w x ^ q) ν := by
  have hp0 : 0 < p := (zero_lt_one.trans hq).trans hqp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hconj : (p / (p - q)).HolderConjugate (p / q) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hpq).mpr (by linarith), by
      field_simp [hp0.ne', hpq.ne', hq0.ne']; ring⟩
  refine integrable_mul_of_integrable_rpow hconj (hu_meas.pow_const (p - q)).aestronglyMeasurable
    (hw_meas.pow_const q).aestronglyMeasurable ?_ ?_
  · refine hup.congr (hu_nn.mono fun x hx ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (Real.rpow_nonneg hx (p - q)), ← Real.rpow_mul hx, mul_div_cancel₀ _ hpq.ne']
  · refine hwp.congr (hw_nn.mono fun x hx ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (Real.rpow_nonneg hx q), ← Real.rpow_mul hx, mul_div_cancel₀ _ hq0.ne']

/-- Core Tonelli superlevel-integration step shared by the tree maximal inequality and the
one-dimensional Hardy averaging inequality. -/
private lemma bellmanG_ineq_of_superlevel_melas {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {p q β a : ℝ} {u w : α → ℝ}
    (hq : 1 < q) (hqp : q < p) (hβ : 0 < β) (ha0 : 0 ≤ a)
    (hu_meas : AEMeasurable u ν) (hw_meas : AEMeasurable w ν)
    (hu_nn : ∀ᵐ x ∂ν, 0 ≤ u x) (hw_nn : ∀ᵐ x ∂ν, 0 ≤ w x)
    (hau : ∀ᵐ x ∂ν, a ≤ u x)
    (hup : Integrable (fun x ↦ u x ^ p) ν) (huq : Integrable (fun x ↦ u x ^ q) ν)
    (hwq : Integrable (fun x ↦ w x ^ q) ν)
    (hcross : Integrable (fun x ↦ u x ^ (p - q) * w x ^ q) ν)
    (hsuper : ∀ t : ℝ, a < t →
      (β + 1) * t ^ q * ν.real {x | t < u x} +
          (q - 1) * β * ∫ x in {x | t < u x}, u x ^ q ∂ν ≤
        (β + 1) ^ q * ∫ x in {x | t < u x}, w x ^ q ∂ν) :
    ∫ x, u x ^ p ∂ν ≤
      (p * (β + 1) ^ q / bellmanG p q β) * (∫ x, u x ^ (p - q) * w x ^ q ∂ν) +
        ((p - q) * (β + 1) / bellmanG p q β) * (ν.real univ * a ^ p) +
        (p * (q - 1) * β / bellmanG p q β) * a ^ (p - q) * (∫ x, u x ^ q ∂ν) -
        (p * (β + 1) ^ q / bellmanG p q β) * a ^ (p - q) * (∫ x, w x ^ q ∂ν) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hβ1 : 0 < β + 1 := by linarith
  have hG : 0 < bellmanG p q β := bellmanG_pos hq hqp hβ.le
  have hsuper_lint : ∀ t : ℝ, a < t →
      ENNReal.ofReal (β + 1) * (ν {x | t < u x} * ENNReal.ofReal (t ^ (p - 1))) +
        ENNReal.ofReal ((q - 1) * β) *
          ((∫⁻ x in {x | t < u x}, ENNReal.ofReal (u x ^ q) ∂ν) *
            ENNReal.ofReal (t ^ (p - q - 1))) ≤
      ENNReal.ofReal ((β + 1) ^ q) *
        ((∫⁻ x in {x | t < u x}, ENNReal.ofReal (w x ^ q) ∂ν) *
          ENNReal.ofReal (t ^ (p - q - 1))) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_lt ht
    have hmul := mul_le_mul_of_nonneg_right (hsuper t ht) (Real.rpow_nonneg ht0.le (p - q - 1))
    have htpow : t ^ q * t ^ (p - q - 1) = t ^ (p - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hνS : ENNReal.ofReal (ν.real {x | t < u x}) = ν {x | t < u x} := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    have huq_ae_nn : 0 ≤ᵐ[ν.restrict {x | t < u x}] fun x ↦ u x ^ q :=
      ae_restrict_of_ae (hu_nn.mono fun x hx ↦ Real.rpow_nonneg hx q)
    have hwq_ae_nn : 0 ≤ᵐ[ν.restrict {x | t < u x}] fun x ↦ w x ^ q :=
      ae_restrict_of_ae (hw_nn.mono fun x hx ↦ Real.rpow_nonneg hx q)
    have huq_S : ENNReal.ofReal (∫ x in {x | t < u x}, u x ^ q ∂ν) =
        ∫⁻ x in {x | t < u x}, ENNReal.ofReal (u x ^ q) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal huq.integrableOn huq_ae_nn
    have hwq_S : ENNReal.ofReal (∫ x in {x | t < u x}, w x ^ q ∂ν) =
        ∫⁻ x in {x | t < u x}, ENNReal.ofReal (w x ^ q) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal hwq.integrableOn hwq_ae_nn
    have huq_nn : 0 ≤ ∫ x in {x | t < u x}, u x ^ q ∂ν := integral_nonneg_of_ae huq_ae_nn
    have hwq_nn : 0 ≤ ∫ x in {x | t < u x}, w x ^ q ∂ν := integral_nonneg_of_ae hwq_ae_nn
    have h1 : ENNReal.ofReal (((β + 1) * t ^ q * ν.real {x | t < u x} +
          (q - 1) * β * ∫ x in {x | t < u x}, u x ^ q ∂ν) * t ^ (p - q - 1)) =
        ENNReal.ofReal (β + 1) * (ν {x | t < u x} * ENNReal.ofReal (t ^ (p - 1))) +
          ENNReal.ofReal ((q - 1) * β) *
            ((∫⁻ x in {x | t < u x}, ENNReal.ofReal (u x ^ q) ∂ν) *
              ENNReal.ofReal (t ^ (p - q - 1))) := by
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      · have heq1 : (β + 1) * t ^ q * ν.real {x | t < u x} * t ^ (p - q - 1) =
            (β + 1) * (ν.real {x | t < u x} * t ^ (p - 1)) := by rw [← htpow]; ring
        rw [heq1, ENNReal.ofReal_mul hβ1.le, ENNReal.ofReal_mul measureReal_nonneg, hνS]
      · rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul huq_nn, huq_S]
    have h2 : ENNReal.ofReal (((β + 1) ^ q * ∫ x in {x | t < u x}, w x ^ q ∂ν) *
          t ^ (p - q - 1)) =
        ENNReal.ofReal ((β + 1) ^ q) *
          ((∫⁻ x in {x | t < u x}, ENNReal.ofReal (w x ^ q) ∂ν) *
            ENNReal.ofReal (t ^ (p - q - 1))) := by
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hwq_nn, hwq_S]
    rw [← h1, ← h2]
    exact ENNReal.ofReal_le_ofReal hmul
  have hI1 : ∫⁻ t in Ioi a, ν {x | t < u x} * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (1 / p) * ∫⁻ x, ENNReal.ofReal (u x ^ p - a ^ p) ∂ν := by
    have hton := tonelli_superlevel_mul_rpow ν hu_meas aemeasurable_const
      (ae_of_all _ fun _ ↦ zero_le_one) hp0 ha0 hau
    simpa only [ENNReal.ofReal_one, setLIntegral_one, one_mul] using hton
  have hI2 : ∫⁻ t in Ioi a,
        (∫⁻ x in {x | t < u x}, ENNReal.ofReal (u x ^ q) ∂ν) *
          ENNReal.ofReal (t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (p - q)) *
        ∫⁻ x, ENNReal.ofReal (u x ^ q * (u x ^ (p - q) - a ^ (p - q))) ∂ν :=
    tonelli_superlevel_mul_rpow ν hu_meas (hu_meas.pow_const q)
      (hu_nn.mono fun x hx ↦ Real.rpow_nonneg hx q) hpq ha0 hau
  have hI3 : ∫⁻ t in Ioi a,
        (∫⁻ x in {x | t < u x}, ENNReal.ofReal (w x ^ q) ∂ν) *
          ENNReal.ofReal (t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (p - q)) *
        ∫⁻ x, ENNReal.ofReal (w x ^ q * (u x ^ (p - q) - a ^ (p - q))) ∂ν :=
    tonelli_superlevel_mul_rpow ν hu_meas (hw_meas.pow_const q)
      (hw_nn.mono fun x hx ↦ Real.rpow_nonneg hx q) hpq ha0 hau
  have hmeas_I1 : AEMeasurable (fun t : ℝ ↦
      ENNReal.ofReal (β + 1) * (ν {x | t < u x} * ENNReal.ofReal (t ^ (p - 1))))
      (volume.restrict (Ioi a)) := by
    have hanti : Antitone fun t : ℝ ↦ ν {x | t < u x} := fun s₁ s₂ hle ↦
      measure_mono fun _ hx ↦ lt_of_le_of_lt hle hx
    exact aemeasurable_const.mul (hanti.measurable.aemeasurable.mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable)
  have hint_ineq := setLIntegral_mono' (μ := volume) measurableSet_Ioi hsuper_lint
  rw [lintegral_add_left' hmeas_I1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hI1, hI2, hI3] at hint_ineq
  have hterm1 : ∫⁻ x, ENNReal.ofReal (u x ^ p - a ^ p) ∂ν =
      ENNReal.ofReal ((∫ x, u x ^ p ∂ν) - ν.real univ * a ^ p) ∧
      0 ≤ (∫ x, u x ^ p ∂ν) - ν.real univ * a ^ p := by
    have hnn : 0 ≤ᵐ[ν] fun x ↦ u x ^ p - a ^ p :=
      hau.mono fun x hx ↦ sub_nonneg.mpr (Real.rpow_le_rpow ha0 hx hp0.le)
    have hint1 : Integrable (fun x ↦ u x ^ p - a ^ p) ν := hup.sub (integrable_const _)
    have heq : ∫ x, (u x ^ p - a ^ p) ∂ν = (∫ x, u x ^ p ∂ν) - ν.real univ * a ^ p := by
      rw [integral_sub hup (integrable_const _), integral_const, smul_eq_mul]
    exact ⟨by rw [← heq, ofReal_integral_eq_lintegral_ofReal hint1 hnn],
      heq ▸ integral_nonneg_of_ae hnn⟩
  have hterm2_ae : (fun x ↦ u x ^ q * (u x ^ (p - q) - a ^ (p - q))) =ᵐ[ν]
      fun x ↦ u x ^ p - a ^ (p - q) * u x ^ q := by
    filter_upwards [hu_nn] with x hx
    rw [mul_sub, mul_comm (u x ^ q) (a ^ (p - q))]
    congr 1
    rcases hx.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hq0.ne', zero_mul, Real.zero_rpow hp0.ne']
    · rw [← Real.rpow_add hpos, add_sub_cancel]
  have hterm2 : ∫⁻ x, ENNReal.ofReal (u x ^ q * (u x ^ (p - q) - a ^ (p - q))) ∂ν =
      ENNReal.ofReal ((∫ x, u x ^ p ∂ν) - a ^ (p - q) * ∫ x, u x ^ q ∂ν) ∧
      0 ≤ (∫ x, u x ^ p ∂ν) - a ^ (p - q) * ∫ x, u x ^ q ∂ν := by
    have hnn : 0 ≤ᵐ[ν] fun x ↦ u x ^ q * (u x ^ (p - q) - a ^ (p - q)) := by
      filter_upwards [hu_nn, hau] with x hx hle
      exact mul_nonneg (Real.rpow_nonneg hx q) (sub_nonneg.mpr (Real.rpow_le_rpow ha0 hle hpq.le))
    have hint2 : Integrable (fun x ↦ u x ^ q * (u x ^ (p - q) - a ^ (p - q))) ν :=
      (hup.sub (huq.const_mul _)).congr hterm2_ae.symm
    have heq : ∫ x, u x ^ q * (u x ^ (p - q) - a ^ (p - q)) ∂ν =
        (∫ x, u x ^ p ∂ν) - a ^ (p - q) * ∫ x, u x ^ q ∂ν := by
      rw [integral_congr_ae hterm2_ae, integral_sub hup (huq.const_mul _), integral_const_mul]
    exact ⟨by rw [← heq, ofReal_integral_eq_lintegral_ofReal hint2 hnn],
      heq ▸ integral_nonneg_of_ae hnn⟩
  have hterm3 : ∫⁻ x, ENNReal.ofReal (w x ^ q * (u x ^ (p - q) - a ^ (p - q))) ∂ν =
      ENNReal.ofReal ((∫ x, u x ^ (p - q) * w x ^ q ∂ν) - a ^ (p - q) * ∫ x, w x ^ q ∂ν) ∧
      0 ≤ (∫ x, u x ^ (p - q) * w x ^ q ∂ν) - a ^ (p - q) * ∫ x, w x ^ q ∂ν := by
    have hfn : (fun x ↦ w x ^ q * (u x ^ (p - q) - a ^ (p - q))) =
        fun x ↦ u x ^ (p - q) * w x ^ q - a ^ (p - q) * w x ^ q := funext fun _ ↦ by ring
    have hnn : 0 ≤ᵐ[ν] fun x ↦ w x ^ q * (u x ^ (p - q) - a ^ (p - q)) := by
      filter_upwards [hw_nn, hau] with x hx hle
      exact mul_nonneg (Real.rpow_nonneg hx q) (sub_nonneg.mpr (Real.rpow_le_rpow ha0 hle hpq.le))
    have hint3 : Integrable (fun x ↦ w x ^ q * (u x ^ (p - q) - a ^ (p - q))) ν :=
      hfn ▸ hcross.sub (hwq.const_mul _)
    have heq : ∫ x, w x ^ q * (u x ^ (p - q) - a ^ (p - q)) ∂ν =
        (∫ x, u x ^ (p - q) * w x ^ q ∂ν) - a ^ (p - q) * ∫ x, w x ^ q ∂ν := by
      rw [hfn, integral_sub hcross (hwq.const_mul _), integral_const_mul]
    exact ⟨by rw [← heq, ofReal_integral_eq_lintegral_ofReal hint3 hnn],
      heq ▸ integral_nonneg_of_ae hnn⟩
  have h1_nn := hterm1.2
  have h2_nn := hterm2.2
  have h3_nn := hterm3.2
  rw [hterm1.1, hterm2.1, hterm3.1, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hβ1.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hint_ineq
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint_ineq
  have hscaled := mul_le_mul_of_nonneg_left hreal (mul_pos hp0 hpq).le
  have hkey : bellmanG p q β * (∫ x, u x ^ p ∂ν) ≤
      p * (β + 1) ^ q * (∫ x, u x ^ (p - q) * w x ^ q ∂ν) +
        (p - q) * (β + 1) * (ν.real univ * a ^ p) +
        p * (q - 1) * β * a ^ (p - q) * (∫ x, u x ^ q ∂ν) -
        p * (β + 1) ^ q * a ^ (p - q) * (∫ x, w x ^ q ∂ν) := by
    have hL : p * (p - q) *
        ((β + 1) * (1 / p) * ((∫ x, u x ^ p ∂ν) - ν.real univ * a ^ p) +
          (q - 1) * β * (1 / (p - q)) * ((∫ x, u x ^ p ∂ν) - a ^ (p - q) * ∫ x, u x ^ q ∂ν)) =
        bellmanG p q β * (∫ x, u x ^ p ∂ν) -
          (p - q) * (β + 1) * (ν.real univ * a ^ p) -
          p * (q - 1) * β * a ^ (p - q) * (∫ x, u x ^ q ∂ν) := by
      rw [bellmanG_eq_add]; field_simp [hp0.ne', hpq.ne']; ring
    have hR : p * (p - q) *
        ((β + 1) ^ q * (1 / (p - q)) *
          ((∫ x, u x ^ (p - q) * w x ^ q ∂ν) - a ^ (p - q) * ∫ x, w x ^ q ∂ν)) =
        p * (β + 1) ^ q * (∫ x, u x ^ (p - q) * w x ^ q ∂ν) -
          p * (β + 1) ^ q * a ^ (p - q) * (∫ x, w x ^ q ∂ν) := by
      field_simp [hpq.ne']
    linarith
  refine ((le_div_iff₀' hG).mpr hkey).trans_eq ?_
  field_simp [hG.ne']

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Three-exponent tree maximal inequality** (Delis–Nikolidakis): for a tree-like family `𝒯` on
a probability space `(X, μ)`, exponents `1 < q < p`, `0 < f`, `0 < β`, and a nonnegative function
`φ` with `φ ^ p ∈ L^1(μ)` and `∫ x, φ x ∂μ = f`, the `L^p` integral of `treeMaximal 𝒯 φ` satisfies
the sharp one-parameter inequality with denominator `bellmanG p q β`. -/
theorem delis_nikolidakis_treeMaximal_ineq (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {p q f β : ℝ} {φ : X → ℝ} (hq : 1 < q) (hqp : q < p) (hf : 0 < f) (hβ : 0 < β)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφp : Integrable (fun x ↦ φ x ^ p) μ)
    (hφ_int : ∫ x, φ x ∂μ = f) :
    ∫ x, treeMaximal 𝒯 φ x ^ p ∂μ ≤
      (p * (β + 1) ^ q / bellmanG p q β) *
          (∫ x, treeMaximal 𝒯 φ x ^ (p - q) * φ x ^ q ∂μ) +
        ((p - q) * (β + 1) / bellmanG p q β) * f ^ p +
        (p * (q - 1) * β / bellmanG p q β) * f ^ (p - q) *
          (∫ x, treeMaximal 𝒯 φ x ^ q ∂μ) -
        (p * (β + 1) ^ q / bellmanG p q β) * f ^ (p - q) *
          (∫ x, φ x ^ q ∂μ) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hφ_meas : AEStronglyMeasurable φ μ := by
    have hid : (fun x ↦ (φ x ^ p) ^ p⁻¹) = φ :=
      funext fun x ↦ Real.rpow_rpow_inv (hφ_nn x) hp0.ne'
    rw [← hid]
    exact (hφp.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).aestronglyMeasurable
  have hφ_memLp_p : MemLp φ (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hφ_meas (by simp [hp0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    simpa only [Real.norm_of_nonneg (hφ_nn _)] using hφp
  have hφ_memLp_q : MemLp φ (ENNReal.ofReal q) μ :=
    hφ_memLp_p.mono_exponent (ENNReal.ofReal_le_ofReal hqp.le)
  have hφ1 : Integrable φ μ := hφ_memLp_p.integrable (ENNReal.one_le_ofReal.mpr hp.le)
  have hφq : Integrable (fun x ↦ φ x ^ q) μ := by
    have h := hφ_memLp_q.integrable_norm_rpow (by simp [hq0]) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hφ_nn _)] using h
  have hMp : Integrable (fun x ↦ treeMaximal 𝒯 φ x ^ p) μ :=
    integrable_rpow_treeMaximal 𝒯 hp hφ_memLp_p
  have hMq : Integrable (fun x ↦ treeMaximal 𝒯 φ x ^ q) μ :=
    integrable_rpow_treeMaximal 𝒯 hq hφ_memLp_q
  have hM_meas : AEMeasurable (treeMaximal 𝒯 φ) μ := (measurable_treeMaximal 𝒯 φ).aemeasurable
  have hM_nn : ∀ x, 0 ≤ treeMaximal 𝒯 φ x := treeMaximal_nonneg 𝒯 φ
  have hcross : Integrable (fun x ↦ treeMaximal 𝒯 φ x ^ (p - q) * φ x ^ q) μ :=
    integrable_rpow_sub_mul_rpow hq hqp hM_meas hφ_meas.aemeasurable
      (ae_of_all _ hM_nn) (ae_of_all _ hφ_nn) hMp hφp
  have hf_ae_le : ∀ᵐ x ∂μ, f ≤ treeMaximal 𝒯 φ x := by
    have hf_fin : ∫⁻ x, ENNReal.ofReal |φ x| ∂μ ≠ ⊤ := by
      have hfin := hφ1.hasFiniteIntegral.ne
      simpa only [Real.eNorm_eq_ofReal_abs] using hfin
    have hlint_eq : ∫⁻ x, ENNReal.ofReal |φ x| ∂μ = ENNReal.ofReal f := by
      have heq : (fun x ↦ ENNReal.ofReal |φ x|) = fun x ↦ ENNReal.ofReal (φ x) :=
        funext fun x ↦ by simp [abs_of_nonneg (hφ_nn x)]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hφ1 (ae_of_all _ hφ_nn), hφ_int]
    filter_upwards [ae_eTreeMaximal_lt_top 𝒯 hf_fin] with x hx
    have hle := lintegral_le_eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x
    rw [hlint_eq] at hle
    rw [treeMaximal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp hle
  have hmain := bellmanG_ineq_of_superlevel_melas μ hq hqp hβ hf.le hM_meas hφ_meas.aemeasurable
    (ae_of_all _ hM_nn) (ae_of_all _ hφ_nn) hf_ae_le hMp hMq hφq hcross
    fun t ht ↦ melas_treeMaximal_superlevel_ineq 𝒯 hq hβ hφ_nn hφq (hf.trans ht).le
  simpa only [probReal_univ, one_mul] using hmain

/-- Signed (`|φ|`) variant of `delis_nikolidakis_treeMaximal_ineq` for any `φ` with
`|φ| ^ p ∈ L^1(μ)` and `∫ x, |φ x| ∂μ = f`. -/
theorem delis_nikolidakis_treeMaximal_abs_ineq (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {p q f β : ℝ} {φ : X → ℝ} (hq : 1 < q) (hqp : q < p) (hf : 0 < f) (hβ : 0 < β)
    (hφp : Integrable (fun x ↦ |φ x| ^ p) μ) (hφ_int : ∫ x, |φ x| ∂μ = f) :
    ∫ x, treeMaximal 𝒯 φ x ^ p ∂μ ≤
      (p * (β + 1) ^ q / bellmanG p q β) *
          (∫ x, treeMaximal 𝒯 φ x ^ (p - q) * |φ x| ^ q ∂μ) +
        ((p - q) * (β + 1) / bellmanG p q β) * f ^ p +
        (p * (q - 1) * β / bellmanG p q β) * f ^ (p - q) *
          (∫ x, treeMaximal 𝒯 φ x ^ q ∂μ) -
        (p * (β + 1) ^ q / bellmanG p q β) * f ^ (p - q) *
          (∫ x, |φ x| ^ q ∂μ) := by
  have hM_abs : treeMaximal 𝒯 (fun x ↦ |φ x|) = treeMaximal 𝒯 φ := by
    ext x
    simp only [treeMaximal_def, abs_abs]
  simpa only [hM_abs] using
    delis_nikolidakis_treeMaximal_ineq 𝒯 hq hqp hf hβ (fun x ↦ abs_nonneg (φ x)) hφp hφ_int

end TreeMaximalPrelim

/-! ### Section 3: One-dimensional Hardy averaging inequalities and scaling -/

section HardyAvgPrelim

/-- Scaling equivariance of `hardyAvg` under positive dilations: for `0 < κ` and `0 < s`,
`hardyAvg (fun u ↦ h (κ * u)) s = hardyAvg h (κ * s)`. -/
theorem hardyAvg_comp_mul_left (h : ℝ → ℝ) {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    hardyAvg (fun u ↦ h (κ * u)) s = hardyAvg h (κ * s) := by
  rw [hardyAvg_eq_div _ hs.le, hardyAvg_eq_div _ (mul_pos hκ hs).le,
    intervalIntegral.integral_comp_mul_left h (a := 0) (b := s) hκ.ne', mul_zero, smul_eq_mul,
    ← mul_assoc, mul_inv, mul_comm s⁻¹ κ⁻¹]

/-- Linear change-of-variables scaling for the `L^p` integral of `hardyAvg`: for any `h : ℝ → ℝ`,
`0 < κ`, and `p : ℝ`,
`∫ t in Ioc 0 κ, hardyAvg h t ^ p = κ * ∫ u in Ioc 0 1, hardyAvg (fun s ↦ h (κ * s)) u ^ p`. -/
theorem integral_rpow_hardyAvg_scale (h : ℝ → ℝ) {κ p : ℝ} (hκ : 0 < κ) :
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p =
      κ * ∫ u in Ioc 0 1, hardyAvg (fun s ↦ h (κ * s)) u ^ p := by
  have hcongr : ∫ u in Ioc 0 1, hardyAvg (fun s ↦ h (κ * s)) u ^ p =
      ∫ u in Ioc 0 1, hardyAvg h (κ * u) ^ p :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [hardyAvg_comp_mul_left h hκ hu.1]
  rw [hcongr, ← intervalIntegral.integral_of_le hκ.le,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun t ↦ hardyAvg h t ^ p) (a := 0) (b := 1) hκ.ne',
    mul_zero, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]

private lemma melas_hardyAvg_superlevel_ineq {κ q β : ℝ} {h : ℝ → ℝ} (hκ : 0 < κ) (hq : 1 < q)
    (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hq_int : IntegrableOn (fun t ↦ h t ^ q) (Ioc 0 κ)) {lam : ℝ} (hlam : hardyAvg h κ < lam) :
    (β + 1) * lam ^ q * volume.real {t ∈ Ioc 0 κ | lam < hardyAvg h t} +
        (q - 1) * β * ∫ t in {t ∈ Ioc 0 κ | lam < hardyAvg h t}, hardyAvg h t ^ q ≤
      (β + 1) ^ q * ∫ t in {t ∈ Ioc 0 κ | lam < hardyAvg h t}, h t ^ q := by
  have hh_int : IntegrableOn h (Ioc 0 κ) :=
    integrableOn_of_integrableOn_rpow hq hh_nn hh_anti hq_int
  have hβ1 : 0 < β + 1 := by linarith
  rcases hardyAvg_superlevel_eq_empty_or_Ioo hκ hh_anti hh_int hlam with hE_emp | ⟨a, ha, _⟩
  · rw [hE_emp]
    simp
  · obtain ⟨⟨ha0, haκ⟩, ha_eq, hE_eq⟩ := ha
    rw [hE_eq, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hvol : volume.real (Ioo 0 a) = a := by
      rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha0.le]
    have hint_a : ∫ t in Ioc 0 a, h t = a * lam := by
      have hca := congrArg (a * ·) ha_eq
      rw [hardyAvg_eq_div h ha0.le, intervalIntegral.integral_of_le ha0.le,
        ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul] at hca
      exact hca
    have hmel := melas_hardyAvg_ineq ha0 hq hβ
      (fun t ht ↦ hh_nn t ⟨ht.1, ht.2.trans haκ.le⟩)
      (hh_anti.mono (Ioc_subset_Ioc_right haκ.le))
      (hq_int.mono_set (Ioc_subset_Ioc_right haκ.le))
    have hmul := mul_le_mul_of_nonneg_left hmel (Real.rpow_pos_of_pos hβ1 q).le
    have hlam_nn : 0 ≤ lam := (hardyAvg_nonneg hκ.le hh_nn).trans hlam.le
    have hβq_pos : (β + 1) ^ q ≠ 0 := (Real.rpow_pos_of_pos hβ1 q).ne'
    have hβ_comb : (β + 1) ^ q * (β + 1) ^ (-(q - 1)) = β + 1 := by
      rw [← Real.rpow_add hβ1, show q + -(q - 1) = (1 : ℝ) by ring, Real.rpow_one]
    have ha_comb : a ^ (-(q - 1)) * (a * lam) ^ q = lam ^ q * a := by
      rw [Real.mul_rpow ha0.le hlam_nn, ← mul_assoc, ← Real.rpow_add ha0,
        show -(q - 1) + q = (1 : ℝ) by ring, Real.rpow_one, mul_comm]
    rw [hint_a] at hmul
    rw [hvol]
    have hL : (β + 1) ^ q * ((β + 1) ^ (-(q - 1)) * a ^ (-(q - 1)) * (a * lam) ^ q +
          (q - 1) * β / (β + 1) ^ q * ∫ t in Ioc 0 a, hardyAvg h t ^ q) =
        (β + 1) * lam ^ q * a + (q - 1) * β * ∫ t in Ioc 0 a, hardyAvg h t ^ q := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hβ_comb, mul_assoc (β + 1), ha_comb,
        ← mul_assoc ((β + 1) ^ q), mul_div_cancel₀ _ hβq_pos]
      ring
    linarith

/-- **One-dimensional three-exponent Hardy averaging inequality on `(0, κ]`**: for `1 < q < p`,
`0 < κ`, `0 < β`, and a nonnegative antitone function `h ∈ L^p((0, κ])`, the `L^p` integral of
`hardyAvg h` satisfies the sharp one-parameter inequality with denominator `bellmanG p q β`. -/
theorem hardyAvg_prelim_ineq {κ p q β : ℝ} {h : ℝ → ℝ} (hκ : 0 < κ) (hq : 1 < q) (hqp : q < p)
    (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
      (p * (β + 1) ^ q / bellmanG p q β) *
          (∫ t in Ioc 0 κ, hardyAvg h t ^ (p - q) * h t ^ q) +
        ((p - q) * (β + 1) / bellmanG p q β) * (1 / κ ^ (p - 1)) *
          (∫ t in Ioc 0 κ, h t) ^ p +
        (p * (q - 1) * β / bellmanG p q β) * ((1 / κ) * ∫ t in Ioc 0 κ, h t) ^ (p - q) *
          (∫ t in Ioc 0 κ, hardyAvg h t ^ q) -
        (p * (β + 1) ^ q / bellmanG p q β) * ((1 / κ) * ∫ t in Ioc 0 κ, h t) ^ (p - q) *
          (∫ t in Ioc 0 κ, h t ^ q) := by
  have hp : 1 < p := hq.trans hqp
  let ν : Measure ℝ := volume.restrict (Ioc 0 κ)
  have hh_meas : AEStronglyMeasurable h ν :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hh_anti).aestronglyMeasurable
  have hh_int : IntegrableOn h (Ioc 0 κ) :=
    integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hq_int : IntegrableOn (fun t ↦ h t ^ q) (Ioc 0 κ) :=
    integrableOn_rpow_of_integrableOn_rpow hq.le hqp.le hh_nn hh_meas hp_int
  have hHp_int : IntegrableOn (fun t ↦ hardyAvg h t ^ p) (Ioc 0 κ) :=
    hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int
  have hHq_int : IntegrableOn (fun t ↦ hardyAvg h t ^ q) (Ioc 0 κ) :=
    hardyAvg_integrableOn_rpow hκ hq hh_nn hh_anti hq_int
  have hH_meas : AEMeasurable (hardyAvg h) ν :=
    (aestronglyMeasurable_hardyAvg hκ hh_int).aemeasurable
  have hH_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ hardyAvg h t := fun t ht ↦
    hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hH_anti : AntitoneOn (hardyAvg h) (Ioc 0 κ) := antitoneOn_hardyAvg hh_anti hh_int
  have hcross : IntegrableOn (fun t ↦ hardyAvg h t ^ (p - q) * h t ^ q) (Ioc 0 κ) :=
    integrable_rpow_sub_mul_rpow hq hqp hH_meas hh_meas.aemeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono hH_nn)
      ((ae_restrict_mem measurableSet_Ioc).mono hh_nn) hHp_int hp_int
  set fκ : ℝ := hardyAvg h κ
  have hfκ_eq : fκ = (1 / κ) * ∫ t in Ioc 0 κ, h t := by
    simp only [fκ]
    rw [hardyAvg_eq_div h hκ.le, intervalIntegral.integral_of_le hκ.le, one_div]
  have hfκ_nn : 0 ≤ fκ := hH_nn κ ⟨hκ, le_rfl⟩
  have hfκ_ae_le : ∀ᵐ t ∂ν, fκ ≤ hardyAvg h t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hH_anti ht ⟨hκ, le_rfl⟩ ht.2
  have hI_nn : 0 ≤ ∫ t in Ioc 0 κ, h t := setIntegral_nonneg measurableSet_Ioc hh_nn
  have hκ_fκ_pow : κ * fκ ^ p = (1 / κ ^ (p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p := by
    rw [hfκ_eq, Real.mul_rpow (by positivity) hI_nn, ← mul_assoc, one_div, Real.inv_rpow hκ.le]
    congr 1
    have hpow : κ ^ p = κ * κ ^ (p - 1) := by
      rw [← Real.rpow_one_add' hκ.le (by linarith)]; congr 1; ring
    have hκp1 : κ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (p - 1)).ne'
    rw [hpow]
    field_simp [hκ.ne', hκp1]
  have hν_real : ν.real univ = κ := by
    simp only [ν, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hκ.le]
  have hsuper : ∀ lam : ℝ, fκ < lam →
      (β + 1) * lam ^ q * ν.real {t | lam < hardyAvg h t} +
          (q - 1) * β * ∫ t in {t | lam < hardyAvg h t}, hardyAvg h t ^ q ∂ν ≤
        (β + 1) ^ q * ∫ t in {t | lam < hardyAvg h t}, h t ^ q ∂ν := by
    intro lam hlam
    have hE_eq : {t | lam < hardyAvg h t} ∩ Ioc 0 κ = {t ∈ Ioc 0 κ | lam < hardyAvg h t} := by
      ext t; simp [and_comm]
    have hν_apply : ν.real {t | lam < hardyAvg h t} =
        volume.real {t ∈ Ioc 0 κ | lam < hardyAvg h t} := by
      rw [Measure.real_def, Measure.real_def, Measure.restrict_apply' measurableSet_Ioc, hE_eq]
    have hν_restrict : ν.restrict {t | lam < hardyAvg h t} =
        volume.restrict {t ∈ Ioc 0 κ | lam < hardyAvg h t} := by
      rw [Measure.restrict_restrict' measurableSet_Ioc, hE_eq]
    rw [hν_apply, hν_restrict]
    exact melas_hardyAvg_superlevel_ineq hκ hq hβ hh_nn hh_anti hq_int hlam
  have hmain := bellmanG_ineq_of_superlevel_melas ν hq hqp hβ hfκ_nn hH_meas hh_meas.aemeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono hH_nn)
    ((ae_restrict_mem measurableSet_Ioc).mono hh_nn)
    hfκ_ae_le hHp_int hHq_int hq_int hcross hsuper
  rw [hν_real, hκ_fκ_pow, hfκ_eq] at hmain
  simpa only [← mul_assoc] using hmain

/-- Unit-interval `(0, 1]` specialization of `hardyAvg_prelim_ineq` with prescribed `L^1` and
`L^q` moments `f = ∫ t in Ioc 0 1, h t` and `A = ∫ t in Ioc 0 1, h t ^ q`. -/
theorem hardyAvg_prelim_ineq_unit {p q f A β : ℝ} {h : ℝ → ℝ} (hq : 1 < q) (hqp : q < p)
    (hβ : 0 < β) (hh_nn : ∀ t ∈ Ioc 0 1, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 1))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 1))
    (hf : ∫ t in Ioc 0 1, h t = f) (hA : ∫ t in Ioc 0 1, h t ^ q = A) :
    ∫ t in Ioc 0 1, hardyAvg h t ^ p ≤
      (p * (β + 1) ^ q / bellmanG p q β) *
          (∫ t in Ioc 0 1, hardyAvg h t ^ (p - q) * h t ^ q) +
        ((p - q) * (β + 1) / bellmanG p q β) * f ^ p +
        (p * (q - 1) * β / bellmanG p q β) * f ^ (p - q) *
          (∫ t in Ioc 0 1, hardyAvg h t ^ q) -
        (p * (β + 1) ^ q / bellmanG p q β) * f ^ (p - q) * A := by
  have h := hardyAvg_prelim_ineq zero_lt_one hq hqp hβ hh_nn hh_anti hp_int
  simpa only [Real.one_rpow, div_one, one_mul, mul_one, hf, hA] using h

end HardyAvgPrelim

/-! ### Section 4: Power-law extremizer construction and exact equality -/

section PowerExtremizer

/-- The power-law extremizer `g(t) = (f / (κ₀ ^ (1 / ε₀) * ε₀)) * t ^ (-1 + 1 / ε₀)` normalized
to have `L^1` integral `f` on `(0, κ₀]`. -/
noncomputable def prelimPowerExtremizer (f κ₀ ε₀ t : ℝ) : ℝ :=
  hardyPowerProfile (f / (κ₀ ^ (1 / ε₀) * ε₀)) ε₀ t

/-- Definitional expansion of `prelimPowerExtremizer`. -/
theorem prelimPowerExtremizer_def (f κ₀ ε₀ t : ℝ) :
    prelimPowerExtremizer f κ₀ ε₀ t =
      hardyPowerProfile (f / (κ₀ ^ (1 / ε₀) * ε₀)) ε₀ t := rfl

/-- Positivity of `prelimPowerExtremizer f κ₀ ε₀ t` for `0 < f`, `0 < κ₀`, `0 < ε₀`, and `0 < t`. -/
theorem prelimPowerExtremizer_pos {f κ₀ ε₀ t : ℝ} (hf : 0 < f) (hκ₀ : 0 < κ₀) (hε₀ : 0 < ε₀)
    (ht : 0 < t) : 0 < prelimPowerExtremizer f κ₀ ε₀ t :=
  hardyPowerProfile_pos (div_pos hf (mul_pos (Real.rpow_pos_of_pos hκ₀ _) hε₀)) ht

/-- Antitonicity of `prelimPowerExtremizer f κ₀ ε₀` on `(0, κ₀]` for `0 < f`, `0 < κ₀`, and
`1 ≤ ε₀`. -/
theorem antitoneOn_prelimPowerExtremizer {f κ₀ ε₀ : ℝ} (hf : 0 < f) (hκ₀ : 0 < κ₀)
    (hε₀ : 1 ≤ ε₀) : AntitoneOn (prelimPowerExtremizer f κ₀ ε₀) (Ioc 0 κ₀) :=
  antitoneOn_hardyPowerProfile
    (div_pos hf (mul_pos (Real.rpow_pos_of_pos hκ₀ _) (zero_lt_one.trans_le hε₀))) hε₀

/-- `L^p`-integrability of `prelimPowerExtremizer f κ₀ ε₀` on `(0, κ₀]` for `0 < f`, `0 < κ₀`,
`1 < p`, and `0 < ε₀ < p / (p - 1)`. -/
theorem integrableOn_rpow_prelimPowerExtremizer {f κ₀ ε₀ p : ℝ} (hf : 0 < f) (hκ₀ : 0 < κ₀)
    (hp : 1 < p) (hε₀ : 0 < ε₀) (hεp : ε₀ < p / (p - 1)) :
    IntegrableOn (fun t ↦ prelimPowerExtremizer f κ₀ ε₀ t ^ p) (Ioc 0 κ₀) :=
  integrableOn_rpow_hardyPowerProfile
    (div_pos hf (mul_pos (Real.rpow_pos_of_pos hκ₀ _) hε₀)) hκ₀.le hp hε₀ hεp

/-- Normalization equivalence on `(0, κ₀]`: for `0 < κ₀` and `0 < ε₀`,
`∫ t in Ioc 0 κ₀, hardyPowerProfile θ ε₀ t = f ↔ θ = f / (κ₀ ^ (1 / ε₀) * ε₀)`. -/
theorem integral_hardyPowerProfile_eq_iff {f κ₀ ε₀ θ : ℝ} (hκ₀ : 0 < κ₀) (hε₀ : 0 < ε₀) :
    ∫ t in Ioc 0 κ₀, hardyPowerProfile θ ε₀ t = f ↔ θ = f / (κ₀ ^ (1 / ε₀) * ε₀) := by
  rw [integral_hardyPowerProfile hε₀ hκ₀.le]
  have hden : κ₀ ^ (1 / ε₀) * ε₀ ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hκ₀ _) hε₀).ne'
  constructor
  · intro h
    rw [eq_div_iff hden]
    linarith
  · intro h
    rw [h]
    field_simp [hden]

/-- Exact `L^1` integral of `prelimPowerExtremizer` on `(0, κ₀]`:
`∫ t in Ioc 0 κ₀, prelimPowerExtremizer f κ₀ ε₀ t = f`. -/
theorem integral_prelimPowerExtremizer {f κ₀ ε₀ : ℝ} (hκ₀ : 0 < κ₀) (hε₀ : 0 < ε₀) :
    ∫ t in Ioc 0 κ₀, prelimPowerExtremizer f κ₀ ε₀ t = f :=
  (integral_hardyPowerProfile_eq_iff hκ₀ hε₀).mpr rfl

private lemma melasOmega_rpow_denom {r s : ℝ} (hr : 1 < r) (hs : s ∈ Ioc 0 1) :
    r - (r - 1) * Real.melasOmega r s = s / Real.melasOmega r s ^ (r - 1) := by
  have hs_Icc : s ∈ Icc 0 1 := Ioc_subset_Icc_self hs
  have hω_pos : 0 < Real.melasOmega r s :=
    zero_lt_one.trans_le (Real.one_le_melasOmega hr hs_Icc)
  have hpow_pos : 0 < Real.melasOmega r s ^ (r - 1) := Real.rpow_pos_of_pos hω_pos _
  have hH : r * Real.melasOmega r s ^ (r - 1) - (r - 1) * Real.melasOmega r s ^ r = s := by
    simpa only [Real.melasFunc_def] using Real.melasFunc_melasOmega hr hs_Icc
  have hsplit : Real.melasOmega r s ^ r = Real.melasOmega r s ^ (r - 1) * Real.melasOmega r s := by
    rw [← Real.rpow_add_one hω_pos.ne', sub_add_cancel]
  rw [hsplit] at hH
  rw [eq_div_iff hpow_pos.ne']
  linarith

private lemma integral_rpow_prelimPowerExtremizer_of_melasOmega {r f M κ₀ : ℝ}
    (hr : 1 < r) (hf : 0 < f) (hM : 0 < M) (hκ₀ : 0 < κ₀)
    (hs : f ^ r / (κ₀ ^ (r - 1) * M) ∈ Ioc 0 1) :
    ∫ t in Ioc 0 κ₀,
        prelimPowerExtremizer f κ₀ (Real.melasOmega r (f ^ r / (κ₀ ^ (r - 1) * M))) t ^ r = M := by
  set s : ℝ := f ^ r / (κ₀ ^ (r - 1) * M)
  set ε₀ : ℝ := Real.melasOmega r s
  have hε₀_mem : ε₀ ∈ Ico 1 (r / (r - 1)) := Real.melasOmega_mem_Ico hr hs
  have hε₀_pos : 0 < ε₀ := zero_lt_one.trans_le hε₀_mem.1
  have hθ_pos : 0 < f / (κ₀ ^ (1 / ε₀) * ε₀) :=
    div_pos hf (mul_pos (Real.rpow_pos_of_pos hκ₀ _) hε₀_pos)
  simp_rw [prelimPowerExtremizer_def]
  rw [integral_rpow_hardyPowerProfile hθ_pos hκ₀.le hr hε₀_pos hε₀_mem.2]
  have hκ_comb : κ₀ ^ (r / ε₀ - (r - 1)) / κ₀ ^ (r / ε₀) = 1 / κ₀ ^ (r - 1) := by
    rw [Real.rpow_sub hκ₀]
    field_simp [(Real.rpow_pos_of_pos hκ₀ _).ne']
  have hε_pow : ε₀ ^ r = ε₀ * ε₀ ^ (r - 1) := by
    rw [← Real.rpow_one_add' hε₀_pos.le (by linarith)]; congr 1; ring
  rw [Real.div_rpow hf.le (mul_nonneg (Real.rpow_nonneg hκ₀.le _) hε₀_pos.le),
    Real.mul_rpow (Real.rpow_nonneg hκ₀.le _) hε₀_pos.le,
    ← Real.rpow_mul hκ₀.le, show 1 / ε₀ * r = r / ε₀ by ring, melasOmega_rpow_denom hr hs]
  have hεr_ne : ε₀ ^ r ≠ 0 := (Real.rpow_pos_of_pos hε₀_pos r).ne'
  calc
    f ^ r / (κ₀ ^ (r / ε₀) * ε₀ ^ r) * (ε₀ / (s / ε₀ ^ (r - 1))) * κ₀ ^ (r / ε₀ - (r - 1))
        = (f ^ r / s) * (ε₀ * ε₀ ^ (r - 1) / ε₀ ^ r) *
            (κ₀ ^ (r / ε₀ - (r - 1)) / κ₀ ^ (r / ε₀)) := by
          field_simp [(Real.rpow_pos_of_pos hκ₀ _).ne', (Real.rpow_pos_of_pos hε₀_pos _).ne',
            hs.1.ne', hεr_ne]
    _ = (f ^ r / s) * 1 * (1 / κ₀ ^ (r - 1)) := by rw [← hε_pow, div_self hεr_ne, hκ_comb]
    _ = M := by
          simp only [s]
          field_simp [(Real.rpow_pos_of_pos hκ₀ _).ne', hM.ne', (Real.rpow_pos_of_pos hf r).ne']

/-- Exact `L^q` moment of `prelimPowerExtremizer`: when
`ε₀ = Real.melasOmega q (f ^ q / (κ₀ ^ (q - 1) * A))`,
`∫ t in Ioc 0 κ₀, prelimPowerExtremizer f κ₀ ε₀ t ^ q = A`. -/
theorem integral_rpow_q_prelimPowerExtremizer {q f A κ₀ : ℝ} (hq : 1 < q) (hf : 0 < f)
    (hA : 0 < A) (hκ₀ : 0 < κ₀) (hsA : f ^ q / (κ₀ ^ (q - 1) * A) ∈ Ioc 0 1) :
    ∫ t in Ioc 0 κ₀,
        prelimPowerExtremizer f κ₀ (Real.melasOmega q (f ^ q / (κ₀ ^ (q - 1) * A))) t ^ q = A :=
  integral_rpow_prelimPowerExtremizer_of_melasOmega hq hf hA hκ₀ hsA

/-- Exact `L^p` moment of `prelimPowerExtremizer`: when
`ε₀ = Real.melasOmega p (f ^ p / (κ₀ ^ (p - 1) * F))`,
`∫ t in Ioc 0 κ₀, prelimPowerExtremizer f κ₀ ε₀ t ^ p = F`. -/
theorem integral_rpow_p_prelimPowerExtremizer {p f F κ₀ : ℝ} (hp : 1 < p) (hf : 0 < f)
    (hF : 0 < F) (hκ₀ : 0 < κ₀) (hsF : f ^ p / (κ₀ ^ (p - 1) * F) ∈ Ioc 0 1) :
    ∫ t in Ioc 0 κ₀,
        prelimPowerExtremizer f κ₀ (Real.melasOmega p (f ^ p / (κ₀ ^ (p - 1) * F))) t ^ p = F :=
  integral_rpow_prelimPowerExtremizer_of_melasOmega hp hf hF hκ₀ hsF

/-- Subinterval scale invariance of the dimensionless `L^1`/`L^p` moment ratio of
`prelimPowerExtremizer`: for every `κ ∈ (0, κ₀]`,
`(∫_{Ioc 0 κ} g) ^ p / (κ ^ (p - 1) * ∫_{Ioc 0 κ} g ^ p)` is independent of `κ` and equals
`f ^ p / (κ₀ ^ (p - 1) * F)`. -/
theorem ratio_prelimPowerExtremizer_eq {p f F κ₀ κ : ℝ} (hp : 1 < p) (hf : 0 < f) (hF : 0 < F)
    (hκ₀ : 0 < κ₀) (hκ : κ ∈ Ioc 0 κ₀) (hsF : f ^ p / (κ₀ ^ (p - 1) * F) ∈ Ioc 0 1) :
    let ε₀ : ℝ := Real.melasOmega p (f ^ p / (κ₀ ^ (p - 1) * F))
    let g : ℝ → ℝ := prelimPowerExtremizer f κ₀ ε₀
    (∫ t in Ioc 0 κ, g t) ^ p / (κ ^ (p - 1) * ∫ t in Ioc 0 κ, g t ^ p) =
        f ^ p / (κ₀ ^ (p - 1) * F) ∧
      f ^ p / (κ₀ ^ (p - 1) * F) =
        (∫ t in Ioc 0 κ₀, g t) ^ p / (κ₀ ^ (p - 1) * ∫ t in Ioc 0 κ₀, g t ^ p) := by
  intro ε₀ g
  have hε₀_mem : ε₀ ∈ Ico 1 (p / (p - 1)) := Real.melasOmega_mem_Ico hp hsF
  have hε₀_pos : 0 < ε₀ := zero_lt_one.trans_le hε₀_mem.1
  have hθ_pos : 0 < f / (κ₀ ^ (1 / ε₀) * ε₀) :=
    div_pos hf (mul_pos (Real.rpow_pos_of_pos hκ₀ _) hε₀_pos)
  have hright : f ^ p / (κ₀ ^ (p - 1) * F) =
      (∫ t in Ioc 0 κ₀, g t) ^ p / (κ₀ ^ (p - 1) * ∫ t in Ioc 0 κ₀, g t ^ p) := by
    rw [integral_prelimPowerExtremizer hκ₀ hε₀_pos,
      integral_rpow_p_prelimPowerExtremizer hp hf hF hκ₀ hsF]
  refine ⟨?_, hright⟩
  have hκ_pos : 0 < κ := hκ.1
  set θ : ℝ := f / (κ₀ ^ (1 / ε₀) * ε₀)
  rw [show g = hardyPowerProfile θ ε₀ from rfl,
    integral_hardyPowerProfile hε₀_pos hκ_pos.le,
    integral_rpow_hardyPowerProfile hθ_pos hκ_pos.le hp hε₀_pos hε₀_mem.2]
  have hκ_prod : κ ^ (p - 1) * κ ^ (p / ε₀ - (p - 1)) = κ ^ (p / ε₀) := by
    rw [← Real.rpow_add hκ_pos]; congr 1; ring
  have hε_pow : ε₀ ^ p = ε₀ * ε₀ ^ (p - 1) := by
    rw [← Real.rpow_one_add' hε₀_pos.le (by linarith)]; congr 1; ring
  rw [Real.mul_rpow (mul_nonneg hθ_pos.le hε₀_pos.le) (Real.rpow_nonneg hκ_pos.le _),
    Real.mul_rpow hθ_pos.le hε₀_pos.le,
    ← Real.rpow_mul hκ_pos.le, show 1 / ε₀ * p = p / ε₀ by ring, melasOmega_rpow_denom hp hsF]
  calc
    θ ^ p * ε₀ ^ p * κ ^ (p / ε₀) /
        (κ ^ (p - 1) *
          (θ ^ p * (ε₀ / (f ^ p / (κ₀ ^ (p - 1) * F) / ε₀ ^ (p - 1))) *
            κ ^ (p / ε₀ - (p - 1))))
        = θ ^ p * (ε₀ * ε₀ ^ (p - 1)) * κ ^ (p / ε₀) /
            (θ ^ p * (ε₀ / (f ^ p / (κ₀ ^ (p - 1) * F) / ε₀ ^ (p - 1))) *
              (κ ^ (p - 1) * κ ^ (p / ε₀ - (p - 1)))) := by rw [← hε_pow]; ring
    _ = f ^ p / (κ₀ ^ (p - 1) * F) := by
          rw [hκ_prod]
          field_simp [(Real.rpow_pos_of_pos hθ_pos p).ne', hε₀_pos.ne',
            (Real.rpow_pos_of_pos hε₀_pos _).ne', (Real.rpow_pos_of_pos hκ_pos _).ne', hsF.1.ne']

/-- Eigenfunction relation for `prelimPowerExtremizer`: for `0 < ε₀` and `0 < t`,
`hardyAvg (prelimPowerExtremizer f κ₀ ε₀) t = ε₀ * prelimPowerExtremizer f κ₀ ε₀ t`. -/
theorem hardyAvg_prelimPowerExtremizer {f κ₀ ε₀ t : ℝ} (hε₀ : 0 < ε₀) (ht : 0 < t) :
    hardyAvg (prelimPowerExtremizer f κ₀ ε₀) t = ε₀ * prelimPowerExtremizer f κ₀ ε₀ t :=
  hardyAvg_hardyPowerProfile hε₀ ht

/-- Exact equality attainment in `hardyAvg_prelim_ineq`: for `1 < q < p`, `0 < f`, `0 < A`,
`0 < F`, `0 < κ₀`, `f ^ q / (κ₀ ^ (q - 1) * A) ∈ (0, 1)`, `f ^ p / (κ₀ ^ (p - 1) * F) ∈ (0, 1)`,
and `melasOmega q (f ^ q / (κ₀ ^ (q - 1) * A)) = melasOmega p (f ^ p / (κ₀ ^ (p - 1) * F)) =: ε₀`,
the power-law extremizer `g = prelimPowerExtremizer f κ₀ ε₀` attains exact equality in
`hardyAvg_prelim_ineq` on `(0, κ₀]` at `β = ε₀ - 1`. -/
theorem hardyAvg_prelim_ineq_eq_powerExtremizer {p q f A F κ₀ : ℝ}
    (hq : 1 < q) (hqp : q < p) (hf : 0 < f) (hA : 0 < A) (hF : 0 < F) (hκ₀ : 0 < κ₀)
    (hsA : f ^ q / (κ₀ ^ (q - 1) * A) ∈ Ioo 0 1)
    (hsF : f ^ p / (κ₀ ^ (p - 1) * F) ∈ Ioo 0 1)
    (hω_eq : Real.melasOmega q (f ^ q / (κ₀ ^ (q - 1) * A)) =
      Real.melasOmega p (f ^ p / (κ₀ ^ (p - 1) * F))) :
    let ε₀ : ℝ := Real.melasOmega p (f ^ p / (κ₀ ^ (p - 1) * F))
    let β : ℝ := ε₀ - 1
    let g : ℝ → ℝ := prelimPowerExtremizer f κ₀ ε₀
    ∫ t in Ioc 0 κ₀, hardyAvg g t ^ p =
      (p * (β + 1) ^ q / bellmanG p q β) *
          (∫ t in Ioc 0 κ₀, hardyAvg g t ^ (p - q) * g t ^ q) +
        ((p - q) * (β + 1) / bellmanG p q β) * (1 / κ₀ ^ (p - 1)) *
          (∫ t in Ioc 0 κ₀, g t) ^ p +
        (p * (q - 1) * β / bellmanG p q β) * ((1 / κ₀) * ∫ t in Ioc 0 κ₀, g t) ^ (p - q) *
          (∫ t in Ioc 0 κ₀, hardyAvg g t ^ q) -
        (p * (β + 1) ^ q / bellmanG p q β) * ((1 / κ₀) * ∫ t in Ioc 0 κ₀, g t) ^ (p - q) *
          (∫ t in Ioc 0 κ₀, g t ^ q) := by
  intro ε₀ β g
  have hp : 1 < p := hq.trans hqp
  have hε₀_mem : ε₀ ∈ Ioo 1 (p / (p - 1)) := Real.melasOmega_mem_Ioo hp hsF
  have hε₀_gt1 : 1 < ε₀ := hε₀_mem.1
  have hε₀_pos : 0 < ε₀ := zero_lt_one.trans hε₀_gt1
  have hβ_pos : 0 < β := sub_pos.mpr hε₀_gt1
  have hβ1 : β + 1 = ε₀ := sub_add_cancel ε₀ 1
  have hG_pos : 0 < bellmanG p q β := bellmanG_pos hq hqp hβ_pos.le
  have hg_pos : ∀ t ∈ Ioc 0 κ₀, 0 < g t := fun t ht ↦
    prelimPowerExtremizer_pos hf hκ₀ hε₀_pos ht.1
  have hg_1 : ∫ t in Ioc 0 κ₀, g t = f := integral_prelimPowerExtremizer hκ₀ hε₀_pos
  have hg_q : ∫ t in Ioc 0 κ₀, g t ^ q = A := by
    have h := integral_rpow_q_prelimPowerExtremizer hq hf hA hκ₀ (Ioo_subset_Ioc_self hsA)
    rwa [hω_eq] at h
  have hg_p : ∫ t in Ioc 0 κ₀, g t ^ p = F :=
    integral_rpow_p_prelimPowerExtremizer hp hf hF hκ₀ (Ioo_subset_Ioc_self hsF)
  have hHg_p : ∫ t in Ioc 0 κ₀, hardyAvg g t ^ p = ε₀ ^ p * F := by
    rw [← hg_p, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hardyAvg_prelimPowerExtremizer hε₀_pos ht.1,
      Real.mul_rpow hε₀_pos.le (hg_pos t ht).le]
  have hHg_q : ∫ t in Ioc 0 κ₀, hardyAvg g t ^ q = ε₀ ^ q * A := by
    rw [← hg_q, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hardyAvg_prelimPowerExtremizer hε₀_pos ht.1,
      Real.mul_rpow hε₀_pos.le (hg_pos t ht).le]
  have hHg_cross : ∫ t in Ioc 0 κ₀, hardyAvg g t ^ (p - q) * g t ^ q = ε₀ ^ (p - q) * F := by
    rw [← hg_p, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hardyAvg_prelimPowerExtremizer hε₀_pos ht.1,
      Real.mul_rpow hε₀_pos.le (hg_pos t ht).le, mul_assoc,
      ← Real.rpow_add (hg_pos t ht), sub_add_cancel]
  have hF_rel : (1 / κ₀ ^ (p - 1)) * f ^ p = F * (p * ε₀ ^ (p - 1) - (p - 1) * ε₀ ^ p) := by
    have hHp : p * ε₀ ^ (p - 1) - (p - 1) * ε₀ ^ p = f ^ p / (κ₀ ^ (p - 1) * F) := by
      simpa only [Real.melasFunc_def] using Real.melasFunc_melasOmega hp (Ioo_subset_Icc_self hsF)
    rw [hHp]; field_simp [(Real.rpow_pos_of_pos hκ₀ _).ne', hF.ne']
  have hA_rel : (1 / κ₀ ^ (q - 1)) * f ^ q = A * (q * ε₀ ^ (q - 1) - (q - 1) * ε₀ ^ q) := by
    have hHq : q * ε₀ ^ (q - 1) - (q - 1) * ε₀ ^ q = f ^ q / (κ₀ ^ (q - 1) * A) := by
      have h := Real.melasFunc_melasOmega hq (Ioo_subset_Icc_self hsA)
      rwa [hω_eq, Real.melasFunc_def] at h
    rw [hHq]; field_simp [(Real.rpow_pos_of_pos hκ₀ _).ne', hA.ne']
  have hmix : ((1 / κ₀) * f) ^ (p - q) * ((1 / κ₀ ^ (q - 1)) * f ^ q) =
      (1 / κ₀ ^ (p - 1)) * f ^ p := by
    rw [Real.mul_rpow (by positivity) hf.le, one_div, Real.inv_rpow hκ₀.le]
    have hf_comb : f ^ (p - q) * f ^ q = f ^ p := by rw [← Real.rpow_add hf, sub_add_cancel]
    have hκ_comb : κ₀ ^ (p - q) * κ₀ ^ (q - 1) = κ₀ ^ (p - 1) := by
      rw [← Real.rpow_add hκ₀]; congr 1; ring
    calc
      (κ₀ ^ (p - q))⁻¹ * f ^ (p - q) * (1 / κ₀ ^ (q - 1) * f ^ q)
          = (f ^ (p - q) * f ^ q) / (κ₀ ^ (p - q) * κ₀ ^ (q - 1)) := by
            field_simp [(Real.rpow_pos_of_pos hκ₀ _).ne']
      _ = 1 / κ₀ ^ (p - 1) * f ^ p := by rw [hf_comb, hκ_comb]; ring
  have hεq_split : ε₀ ^ q = ε₀ * ε₀ ^ (q - 1) := by
    rw [← Real.rpow_one_add' hε₀_pos.le (by linarith)]; congr 1; ring
  have hεp_split : ε₀ ^ p = ε₀ * ε₀ ^ (p - 1) := by
    rw [← Real.rpow_one_add' hε₀_pos.le (by linarith)]; congr 1; ring
  have hεpq_split : ε₀ ^ q * ε₀ ^ (p - q) = ε₀ ^ p := by
    rw [← Real.rpow_add hε₀_pos, add_sub_cancel]
  have hA_term : (p * (q - 1) * β) * ((1 / κ₀) * f) ^ (p - q) * (ε₀ ^ q * A) -
      (p * ε₀ ^ q) * ((1 / κ₀) * f) ^ (p - q) * A =
      -p * ε₀ * ((1 / κ₀ ^ (p - 1)) * f ^ p) := by
    have hA_coeff : (q - 1) * β * ε₀ ^ q - ε₀ ^ q =
        -(ε₀ * (q * ε₀ ^ (q - 1) - (q - 1) * ε₀ ^ q)) := by
      rw [show β = ε₀ - 1 from rfl, hεq_split]; ring
    calc
      p * (q - 1) * β * ((1 / κ₀) * f) ^ (p - q) * (ε₀ ^ q * A) -
          p * ε₀ ^ q * ((1 / κ₀) * f) ^ (p - q) * A
          = p * ((1 / κ₀) * f) ^ (p - q) * A * ((q - 1) * β * ε₀ ^ q - ε₀ ^ q) := by ring
      _ = -p * ε₀ * (((1 / κ₀) * f) ^ (p - q) *
            (A * (q * ε₀ ^ (q - 1) - (q - 1) * ε₀ ^ q))) := by rw [hA_coeff]; ring
      _ = -p * ε₀ * ((1 / κ₀ ^ (p - 1)) * f ^ p) := by rw [← hA_rel, hmix]
  rw [hHg_p, hHg_cross, hg_1, hHg_q, hg_q, hβ1]
  have hnum : bellmanG p q β * (ε₀ ^ p * F) =
      p * ε₀ ^ q * (ε₀ ^ (p - q) * F) +
        (p - q) * ε₀ * (1 / κ₀ ^ (p - 1)) * f ^ p +
        p * (q - 1) * β * ((1 / κ₀) * f) ^ (p - q) * (ε₀ ^ q * A) -
        p * ε₀ ^ q * ((1 / κ₀) * f) ^ (p - q) * A := by
    have h1 : p * ε₀ ^ q * (ε₀ ^ (p - q) * F) = p * (ε₀ ^ p * F) := by
      rw [← mul_assoc, mul_assoc p, hεpq_split]; ring
    have h2 : (p - q) * ε₀ * (1 / κ₀ ^ (p - 1)) * f ^ p +
        (p * (q - 1) * β * ((1 / κ₀) * f) ^ (p - q) * (ε₀ ^ q * A) -
          p * ε₀ ^ q * ((1 / κ₀) * f) ^ (p - q) * A) =
        -q * ε₀ * (F * (p * ε₀ ^ (p - 1) - (p - 1) * ε₀ ^ p)) := by
      have hrw : (p - q) * ε₀ * (1 / κ₀ ^ (p - 1)) * f ^ p =
          (p - q) * ε₀ * ((1 / κ₀ ^ (p - 1)) * f ^ p) := by ring
      rw [hrw, hA_term, hF_rel]; ring
    have h3 : p * (ε₀ ^ p * F) + (-q * ε₀ * (F * (p * ε₀ ^ (p - 1) - (p - 1) * ε₀ ^ p))) =
        bellmanG p q β * (ε₀ ^ p * F) := by
      rw [bellmanG_def, hβ1]
      have hsub : ε₀ * (p * ε₀ ^ (p - 1) - (p - 1) * ε₀ ^ p) =
          p * ε₀ ^ p - (p - 1) * ε₀ ^ p * ε₀ := by
        rw [mul_sub, ← mul_assoc, mul_comm ε₀ p, mul_assoc p, ← hεp_split]; ring
      have hfactor : -q * ε₀ * (F * (p * ε₀ ^ (p - 1) - (p - 1) * ε₀ ^ p)) =
          -q * F * (ε₀ * (p * ε₀ ^ (p - 1) - (p - 1) * ε₀ ^ p)) := by ring
      rw [hfactor, hsub]; ring
    linarith
  have hdiv : ε₀ ^ p * F =
      (p * ε₀ ^ q * (ε₀ ^ (p - q) * F) +
        (p - q) * ε₀ * (1 / κ₀ ^ (p - 1)) * f ^ p +
        p * (q - 1) * β * ((1 / κ₀) * f) ^ (p - q) * (ε₀ ^ q * A) -
        p * ε₀ ^ q * ((1 / κ₀) * f) ^ (p - q) * A) / bellmanG p q β := by
    rw [eq_div_iff hG_pos.ne', mul_comm]; exact hnum
  rw [hdiv]
  field_simp [hG_pos.ne']

end PowerExtremizer

end Papers.arxiv_2312_05498
