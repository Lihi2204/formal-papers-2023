module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2301_08180.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Excess Rate Function and Attempt-Rate Curvature Comparison

Analytic properties of the real-valued excess large-deviation rate function comparing global and
local slotted ALOHA (continuity, positivity, derivative, strict convexity, convexity) together with
Remark 1.4 (`J_G - J_L`, first and second derivatives of `J_L` and `J_G`, and strict curvature
ordering at `a = b * p`), from Wolfgang König and Charles Kwofie, *The throughput in multi-channel
(slotted) ALOHA: large deviations and analysis of bad events* (`arXiv:2301.08180v1`,
`main.tex`). All results are proved under standard Lean axioms.

## Main declarations

- **Excess rate function (`§1.2`, `§1.3`, `§2.5`)**: `alohaGlobalExcessReal`,
  `alohaGlobalExcessReal_def`, `alohaGlobalExcess_eq_ofReal`, `continuous_alohaGlobalExcessReal`,
  `alohaGlobalExcessReal_pos`, `hasDerivAt_alohaGlobalExcessReal`,
  `strictConvexOn_alohaGlobalExcessReal`, `convexOn_alohaGlobalExcessReal`.
- **Rate function comparison & derivatives (`Remark 1.4`)**:
  `alohaAttemptRateGlobal_sub_alohaAttemptRateLocal`, `hasDerivAt_alohaAttemptRateLocal`,
  `deriv_alohaAttemptRateLocal`, `hasDerivAt_deriv_alohaAttemptRateLocal`,
  `deriv_deriv_alohaAttemptRateLocal`, `deriv_deriv_alohaAttemptRateLocal_mul`,
  `not_deriv_deriv_alohaAttemptRateLocal_eq`, `hasDerivAt_alohaAttemptRateGlobal`,
  `deriv_alohaAttemptRateGlobal`, `hasDerivAt_deriv_alohaAttemptRateGlobal`,
  `deriv_deriv_alohaAttemptRateGlobal`, `deriv_deriv_alohaAttemptRateGlobal_mul`,
  `deriv_deriv_alohaAttemptRateLocal_lt_global`, `alohaAttemptRateLocal_lt_alohaAttemptRateGlobal`.

## Source correspondence

- `main.tex`, `§1.2`–`§1.3` & `§2.5`: real excess rate function
  `alohaGlobalExcessReal` and its convexity/positivity properties.
- `main.tex`, Remark 1.4 (`\label{rem-diffratefcts}`, lines 373–384):
  difference, first derivatives, and second derivatives of `J_G` and `J_L`.

## Formalization Notes

- At `main.tex:382` (`Remark 1.4`), the source states `J_L''(a) = 1 / (b p)` for arbitrary `a`.
  In fact `J_L''(a) = 1 / a`, which equals `1 / (b p)` only at `a = b p`
  (`not_deriv_deriv_alohaAttemptRateLocal_eq`). -/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace Papers.arxiv_2301_08180

/-! ### Excess rate function `alohaGlobalExcessReal` and rate-function derivatives -/

section ExcessAndRemark

/-- Real-valued excess large-deviation rate `(b - a) log((1 - a / b) / (1 - p)) + a - b p`. -/
def alohaGlobalExcessReal (b p a : ℝ) : ℝ :=
  (b - a) * Real.log ((1 - a / b) / (1 - p)) + a - b * p

theorem alohaGlobalExcessReal_def {b p a : ℝ} :
    alohaGlobalExcessReal b p a =
      (b - a) * Real.log ((1 - a / b) / (1 - p)) + a - b * p := (rfl)

/-- On `[0, b]` with `p ≠ 1`,
`alohaGlobalExcess b p a = ENNReal.ofReal (alohaGlobalExcessReal b p a)`. -/
theorem alohaGlobalExcess_eq_ofReal {b p a : ℝ} (ha₀ : 0 ≤ a) (hab : a ≤ b) (hp₁ : p ≠ 1) :
    alohaGlobalExcess b p a = ENNReal.ofReal (alohaGlobalExcessReal b p a) :=
  alohaGlobalExcess_of_mem ha₀ hab hp₁

/-- `alohaGlobalExcessReal b p` is continuous everywhere on `ℝ`. -/
theorem continuous_alohaGlobalExcessReal (b p : ℝ) : Continuous (alohaGlobalExcessReal b p) := by
  by_cases hb : b = 0
  · refine ((continuous_const (y := -Real.log (1 / (1 - p)) + 1)).mul continuous_id).congr
      fun a ↦ ?_
    rw [alohaGlobalExcessReal_def, hb, div_zero, sub_zero, zero_sub, zero_mul, sub_zero]
    simp only [Pi.mul_apply, id_eq]; ring
  by_cases hp : p = 1
  · exact (continuous_id.sub (continuous_const (y := b))).congr fun a ↦ by
      simp [alohaGlobalExcessReal_def, hp]
  have hp1 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hfun : alohaGlobalExcessReal b p = fun a : ℝ ↦
      b * (1 - p) * (((1 - a / b) / (1 - p)) * Real.log ((1 - a / b) / (1 - p))) + a - b * p := by
    funext a; rw [alohaGlobalExcessReal_def]
    have hba : b * (1 - p) * ((1 - a / b) / (1 - p)) = b - a := by field_simp
    have hassoc : b * (1 - p) * (((1 - a / b) / (1 - p)) * Real.log ((1 - a / b) / (1 - p))) =
        (b * (1 - p) * ((1 - a / b) / (1 - p))) * Real.log ((1 - a / b) / (1 - p)) := by ring
    rw [hassoc, hba]
  rw [hfun]
  have haff : Continuous (fun a : ℝ ↦ (1 - a / b) / (1 - p)) :=
    (continuous_const.sub (continuous_id.div_const b)).div_const (1 - p)
  exact ((continuous_const.mul (Real.continuous_mul_log.comp haff)).add continuous_id).sub
    continuous_const

/-- Positivity of `alohaGlobalExcessReal b p a` on `[0, b] \ {b * p}` for `0 < b`, `0 < p < 1`. -/
theorem alohaGlobalExcessReal_pos {b p a : ℝ} (hb : 0 < b) (_hp₀ : 0 < p) (hp₁ : p < 1)
    (_ha₀ : 0 ≤ a) (hab : a ≤ b) (hane : a ≠ b * p) :
    0 < alohaGlobalExcessReal b p a := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp₁
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [alohaGlobalExcessReal_def, div_self hb.ne']; norm_num; nlinarith
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    let u : ℝ := b * (1 - p) / (b - a)
    have hu_pos : 0 < u := by positivity
    have hu_ne1 : u ≠ 1 := fun hu1 ↦
      hane (by have := (div_eq_one_iff_eq hba_pos.ne').mp hu1; linarith)
    have hlog_lt : Real.log u < u - 1 := by
      rw [Real.log_lt_iff_lt_exp hu_pos]; linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hu_ne1)]
    have hinv : (1 - a / b) / (1 - p) = u⁻¹ := by dsimp [u]; field_simp
    rw [alohaGlobalExcessReal_def, hinv, Real.log_inv]
    have hmul := mul_lt_mul_of_pos_left hlog_lt hba_pos
    have hmul_rhs : (b - a) * (u - 1) = a - b * p := by dsimp [u]; field_simp; ring
    linarith

private lemma hasDerivAt_congr_fun {f : ℝ → ℝ} (g : ℝ → ℝ) {d a : ℝ} (h : HasDerivAt f d a)
    (hfg : ∀ x, g x = f x) : HasDerivAt g d a :=
  h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext hfg))

private lemma hasDerivAt_const_sub_id (c a : ℝ) : HasDerivAt (fun x : ℝ ↦ c - x) (-1) a :=
  (hasDerivAt_congr_fun (fun x : ℝ ↦ c - x) ((hasDerivAt_const a c).sub (hasDerivAt_id a))
    fun _ ↦ by simp only [Pi.sub_apply, id_eq]).congr_deriv (by ring)

/-- Derivative of `alohaGlobalExcessReal b p` on `(0, b)` for `0 < b` and `p < 1`. -/
theorem hasDerivAt_alohaGlobalExcessReal {b p a : ℝ} (hb : 0 < b) (hp₁ : p < 1)
    (_ha₀ : 0 < a) (hab : a < b) :
    HasDerivAt (alohaGlobalExcessReal b p) (-Real.log ((1 - a / b) / (1 - p))) a := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hu_pos : 0 < (1 - a / b) / (1 - p) := div_pos (sub_pos.mpr ((div_lt_one hb).mpr hab)) hp1_pos
  have hbne : b ≠ 0 := hb.ne'; have hp1ne : 1 - p ≠ 0 := hp1_pos.ne'
  have hbane : b - a ≠ 0 := hba_pos.ne'
  have h1 := hasDerivAt_const_sub_id b a
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x / b) / (1 - p)) (-(b * (1 - p))⁻¹) a := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x / b) (-b⁻¹) a :=
      (hasDerivAt_congr_fun (fun x : ℝ ↦ 1 - x / b)
        ((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).div_const b))
        fun _ ↦ by simp only [Pi.sub_apply, id_eq]).congr_deriv (by simp [one_div])
    exact (hsub.div_const (1 - p)).congr_deriv (by field_simp)
  have h3 := (Real.hasDerivAt_log hu_pos.ne').comp a h2
  have h4 := h1.mul h3
  have h5 := hasDerivAt_congr_fun (alohaGlobalExcessReal b p)
    ((h4.add (hasDerivAt_id a)).sub (hasDerivAt_const a (b * p)))
    fun x ↦ by simp [alohaGlobalExcessReal_def, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  refine h5.congr_deriv ?_
  simp only [Function.comp_apply]; field_simp; ring

/-- Strict convexity of `alohaGlobalExcessReal b p` on `[0, b]` for `0 < b` and `p < 1`. -/
theorem strictConvexOn_alohaGlobalExcessReal {b p : ℝ} (hb : 0 < b) (hp₁ : p < 1) :
    StrictConvexOn ℝ (Set.Icc 0 b) (alohaGlobalExcessReal b p) := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp₁
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 b)
    (continuous_alohaGlobalExcessReal b p).continuousOn ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hasDerivAt_alohaGlobalExcessReal hb hp₁ hx.1 hx.2).deriv,
    (hasDerivAt_alohaGlobalExcessReal hb hp₁ hy.1 hy.2).deriv, neg_lt_neg_iff]
  have hy_pos : 0 < (1 - y / b) / (1 - p) :=
    div_pos (sub_pos.mpr ((div_lt_one hb).mpr hy.2)) hp1_pos
  have hlt : (1 - y / b) / (1 - p) < (1 - x / b) / (1 - p) :=
    div_lt_div_of_pos_right (sub_lt_sub_left (div_lt_div_of_pos_right hxy hb) 1) hp1_pos
  exact Real.log_lt_log hy_pos hlt

/-- Convexity of `alohaGlobalExcessReal b p` on `[0, b]` for `0 < b` and `p < 1`. -/
theorem convexOn_alohaGlobalExcessReal {b p : ℝ} (hb : 0 < b) (hp₁ : p < 1) :
    ConvexOn ℝ (Set.Icc 0 b) (alohaGlobalExcessReal b p) :=
  (strictConvexOn_alohaGlobalExcessReal hb hp₁).convexOn

/-- Difference `J_G(a) - J_L(a) = alohaGlobalExcessReal b p a` on `(0, b)`. -/
theorem alohaAttemptRateGlobal_sub_alohaAttemptRateLocal {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) (ha₀ : 0 < a) (hab : a < b) :
    alohaAttemptRateGlobal b p a - alohaAttemptRateLocal b p a = alohaGlobalExcessReal b p a := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [alohaAttemptRateGlobal_def, alohaAttemptRateLocal_def, alohaGlobalExcessReal_def]
  have h1ab : 1 - a / b = (b - a) / b := by field_simp
  rw [h1ab, Real.log_div ha₀.ne' hp₀.ne', Real.log_div hba_pos.ne' hp1_pos.ne',
    Real.log_div ha₀.ne' (mul_pos hp₀ hb).ne', Real.log_mul hp₀.ne' hb.ne',
    Real.log_div (div_pos hba_pos hb).ne' hp1_pos.ne', Real.log_div hba_pos.ne' hb.ne']
  ring

/-- Derivative of `J_L(a)` on `(0, ∞)`: `J_L'(a) = log(a / (p b))`. -/
theorem hasDerivAt_alohaAttemptRateLocal {b p a : ℝ} (hb : 0 < b) (hp : 0 < p) (ha : 0 < a) :
    HasDerivAt (alohaAttemptRateLocal b p) (Real.log (a / (p * b))) a := by
  have hpb : 0 < p * b := mul_pos hp hb
  have h1 := hasDerivAt_const_sub_id (p * b) a
  have h2 : HasDerivAt (fun x : ℝ ↦ x / (p * b)) ((p * b)⁻¹) a :=
    ((hasDerivAt_id a).div_const (p * b)).congr_deriv (by simp [one_div])
  have h3 := (Real.hasDerivAt_log (div_pos ha hpb).ne').comp a h2
  have h4 := (hasDerivAt_id a).mul h3
  have h5 := hasDerivAt_congr_fun (alohaAttemptRateLocal b p) (h1.add h4) fun x ↦ by
    simp [alohaAttemptRateLocal_def, Pi.add_apply, Pi.mul_apply, sub_eq_add_neg]
  refine h5.congr_deriv ?_
  have hane : a ≠ 0 := ha.ne'; have hpbne : p * b ≠ 0 := hpb.ne'
  simp only [Function.comp_apply, id_eq]; field_simp; ring

/-- Derivative value `deriv (alohaAttemptRateLocal b p) a = Real.log (a / (p * b))`. -/
theorem deriv_alohaAttemptRateLocal {b p a : ℝ} (hb : 0 < b) (hp : 0 < p) (ha : 0 < a) :
    deriv (alohaAttemptRateLocal b p) a = Real.log (a / (p * b)) :=
  (hasDerivAt_alohaAttemptRateLocal hb hp ha).deriv

/-- Second derivative of `J_L(a)` on `(0, ∞)`: `J_L''(a) = 1 / a`. -/
theorem hasDerivAt_deriv_alohaAttemptRateLocal {b p a : ℝ} (hb : 0 < b) (hp : 0 < p)
    (ha : 0 < a) :
    HasDerivAt (deriv (alohaAttemptRateLocal b p)) (1 / a) a := by
  have hpb : 0 < p * b := mul_pos hp hb
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (x / (p * b))) (1 / a) a := by
    refine ((Real.hasDerivAt_log (div_pos ha hpb).ne').comp a
      ((hasDerivAt_id a).div_const (p * b))).congr_deriv ?_
    have hane : a ≠ 0 := ha.ne'; have hpbne : p * b ≠ 0 := hpb.ne'
    field_simp
  exact hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ha) fun x hx ↦
      deriv_alohaAttemptRateLocal hb hp hx)

/-- Second derivative value `deriv (deriv (alohaAttemptRateLocal b p)) a = 1 / a`. -/
theorem deriv_deriv_alohaAttemptRateLocal {b p a : ℝ} (hb : 0 < b) (hp : 0 < p) (ha : 0 < a) :
    deriv (deriv (alohaAttemptRateLocal b p)) a = 1 / a :=
  (hasDerivAt_deriv_alohaAttemptRateLocal hb hp ha).deriv

/-- Second derivative of `J_L` at the stationary point `a = b * p` equals `1 / (b * p)`. -/
theorem deriv_deriv_alohaAttemptRateLocal_mul {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    deriv (deriv (alohaAttemptRateLocal b p)) (b * p) = 1 / (b * p) :=
  deriv_deriv_alohaAttemptRateLocal hb hp (mul_pos hb hp)

/-- Counterexample to `main.tex:382` (`Remark 1.4`), which claims `J_L''(a) = 1 / (b * p)` for all
`a`: whenever `0 < b, p, a` and `a ≠ b * p`, `J_L''(a) = 1 / a ≠ 1 / (b * p)`. -/
theorem not_deriv_deriv_alohaAttemptRateLocal_eq {b p a : ℝ} (hb : 0 < b) (hp : 0 < p)
    (ha : 0 < a) (hne : a ≠ b * p) :
    deriv (deriv (alohaAttemptRateLocal b p)) a ≠ 1 / (b * p) := by
  rw [deriv_deriv_alohaAttemptRateLocal hb hp ha, one_div, one_div, ne_eq, inv_inj]
  exact hne

/-- Derivative of `J_G(a)` on `(0, b)`: `J_G'(a) = log(a / (b - a)) + log((1 - p) / p)`. -/
theorem hasDerivAt_alohaAttemptRateGlobal {b p a : ℝ} (_hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ha₀ : 0 < a) (hab : a < b) :
    HasDerivAt (alohaAttemptRateGlobal b p)
      (Real.log (a / (b - a)) + Real.log ((1 - p) / p)) a := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h1 := (hasDerivAt_id a).mul
    ((Real.hasDerivAt_log (div_pos ha₀ hp₀).ne').comp a ((hasDerivAt_id a).div_const p))
  have hbx := hasDerivAt_const_sub_id b a
  have h2 := hbx.mul
    ((Real.hasDerivAt_log (div_pos hba_pos hp1_pos).ne').comp a (hbx.div_const (1 - p)))
  have h3 := hasDerivAt_congr_fun (alohaAttemptRateGlobal b p)
    ((h1.add h2).sub (hasDerivAt_const a (b * Real.log b)))
    fun x ↦ by simp [alohaAttemptRateGlobal_def, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  refine h3.congr_deriv ?_
  have hane : a ≠ 0 := ha₀.ne'; have hpne : p ≠ 0 := hp₀.ne'
  have hbane : b - a ≠ 0 := hba_pos.ne'; have hp1ne : 1 - p ≠ 0 := hp1_pos.ne'
  simp only [Function.comp_apply, id_eq]
  rw [Real.log_div ha₀.ne' hp₀.ne', Real.log_div hba_pos.ne' hp1_pos.ne',
    Real.log_div ha₀.ne' hba_pos.ne', Real.log_div hp1_pos.ne' hp₀.ne']
  field_simp; ring

/-- Derivative value `deriv (alohaAttemptRateGlobal b p) a`. -/
theorem deriv_alohaAttemptRateGlobal {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ha₀ : 0 < a) (hab : a < b) :
    deriv (alohaAttemptRateGlobal b p) a = Real.log (a / (b - a)) + Real.log ((1 - p) / p) :=
  (hasDerivAt_alohaAttemptRateGlobal hb hp₀ hp₁ ha₀ hab).deriv

/-- Second derivative of `J_G(a)` on `(0, b)`: `J_G''(a) = b / (a * (b - a))`. -/
theorem hasDerivAt_deriv_alohaAttemptRateGlobal {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) (ha₀ : 0 < a) (hab : a < b) :
    HasDerivAt (deriv (alohaAttemptRateGlobal b p)) (b / (a * (b - a))) a := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hbx := hasDerivAt_const_sub_id b a
  have hd1 := Real.hasDerivAt_log ha₀.ne'
  have hd2 := (Real.hasDerivAt_log hba_pos.ne').comp a hbx
  have hd0 := hasDerivAt_congr_fun
    (fun x : ℝ ↦ Real.log x - Real.log (b - x) + Real.log ((1 - p) / p))
    ((hd1.sub hd2).add (hasDerivAt_const a (Real.log ((1 - p) / p))))
    fun x ↦ by simp [Pi.sub_apply, Pi.add_apply]
  have hd : HasDerivAt
      (fun x : ℝ ↦ Real.log x - Real.log (b - x) + Real.log ((1 - p) / p))
      (b / (a * (b - a))) a := by
    refine hd0.congr_deriv ?_
    have hane : a ≠ 0 := ha₀.ne'; have hbane : b - a ≠ 0 := hba_pos.ne'
    field_simp; ring
  refine hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨ha₀, hab⟩) fun x hx ↦ ?_)
  rw [deriv_alohaAttemptRateGlobal hb hp₀ hp₁ hx.1 hx.2,
    Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne']

/-- Second derivative value `deriv (deriv (alohaAttemptRateGlobal b p)) a = b / (a * (b - a))`. -/
theorem deriv_deriv_alohaAttemptRateGlobal {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ha₀ : 0 < a) (hab : a < b) :
    deriv (deriv (alohaAttemptRateGlobal b p)) a = b / (a * (b - a)) :=
  (hasDerivAt_deriv_alohaAttemptRateGlobal hb hp₀ hp₁ ha₀ hab).deriv

/-- Second derivative of `J_G` at `a = b * p` equals `1 / (b * p * (1 - p))`. -/
theorem deriv_deriv_alohaAttemptRateGlobal_mul {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1) :
    deriv (deriv (alohaAttemptRateGlobal b p)) (b * p) = 1 / (b * p * (1 - p)) := by
  have hbp_lt : b * p < b := by nlinarith
  rw [deriv_deriv_alohaAttemptRateGlobal hb hp₀ hp₁ (mul_pos hb hp₀) hbp_lt]
  have hbne : b ≠ 0 := hb.ne'; have hpne : p ≠ 0 := hp₀.ne'
  have hp1ne : 1 - p ≠ 0 := (sub_pos.mpr hp₁).ne'
  field_simp

/-- Strict curvature ordering `J_L''(b * p) < J_G''(b * p)` for `0 < b` and `0 < p < 1`. -/
theorem deriv_deriv_alohaAttemptRateLocal_lt_global {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    deriv (deriv (alohaAttemptRateLocal b p)) (b * p) <
      deriv (deriv (alohaAttemptRateGlobal b p)) (b * p) := by
  rw [deriv_deriv_alohaAttemptRateLocal_mul hb hp₀,
    deriv_deriv_alohaAttemptRateGlobal_mul hb hp₀ hp₁]
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hlt : b * p * (1 - p) < b * p := by nlinarith [mul_pos hb hp₀]
  exact div_lt_div_of_pos_left zero_lt_one (by positivity) hlt

/-- Strict inequality `J_L(a) < J_G(a)` for `0 < a < b`, `0 < p < 1`, `a ≠ b * p`. -/
theorem alohaAttemptRateLocal_lt_alohaAttemptRateGlobal {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) (ha₀ : 0 < a) (hab : a < b) (hane : a ≠ b * p) :
    alohaAttemptRateLocal b p a < alohaAttemptRateGlobal b p a := by
  linarith [alohaAttemptRateGlobal_sub_alohaAttemptRateLocal hb hp₀ hp₁ ha₀ hab,
    alohaGlobalExcessReal_pos hb hp₀ hp₁ ha₀.le hab.le hane]

end ExcessAndRemark

end Papers.arxiv_2301_08180
