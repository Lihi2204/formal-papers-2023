module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2304_02345.JensenTrig
public import Papers.arxiv_2304_02345.TaylorWeight

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Estimate of Term `II` (`arxiv-2304.02345`)

Rigorous measure-theoretic formalization of the off-diagonal / fiberwise bilinear estimate for
Term `II_{ij}` from Section 4 of Lars Becker, *Sharp Fourier extension for functions with
localized support on the circle* (`arXiv:2304.02345`), without heuristic Dirac delta manipulations.

## Main declarations

- **Radial derivative and monotonicity of `weightC4SubOne`**:
  - `Papers.arxiv_2304_02345.hasDerivAt_weightC4SubOne_s`
  - `Papers.arxiv_2304_02345.deriv_weightC4SubOne_eq`
  - `Papers.arxiv_2304_02345.abs_deriv_weightC4SubOne_eq`
  - `Papers.arxiv_2304_02345.strictMonoOn_weightC4SubOne`,
    `Papers.arxiv_2304_02345.strictAntiOn_weightC4SubOne`
- **Fiber intervals and explicit measurable radial inverse**:
  - `Papers.arxiv_2304_02345.fiberInterval`, `Papers.arxiv_2304_02345.radialInv`
  - `Papers.arxiv_2304_02345.measurable_radialInv`
- **Pushforward fiber density and coarea identity**:
  - `Papers.arxiv_2304_02345.ballFiberIntegrand`, `Papers.arxiv_2304_02345.ballFiberDensity`
  - `Papers.arxiv_2304_02345.lintegral_polar_comp_weightC4SubOne`
- **Term `II_{ij}` estimates**:
  - `Papers.arxiv_2304_02345.lintegral_abs_mul_sq_ballFiberDensity_le`
  - `Papers.arxiv_2304_02345.lintegral_abs_mul_ballFiberDensity_mul_le`
  - `Papers.arxiv_2304_02345.lintegral_abs_mul_ballFiberDensity_shift_le`
  - `Papers.arxiv_2304_02345.integral_abs_mul_ballFiberDensity_shift_le`

## Source correspondence

In `main.tex` (Section 4, lines 399–468):
- `\label{lem II est}` (`II_{44}` diagonal estimate, equations `\eqref{eq I44 rewritten}`,
  `\eqref{hdef}`, `\eqref{eq g}`, `\eqref{eq GM integrals}`):
  `Papers.arxiv_2304_02345.ballFiberDensity`,
  `Papers.arxiv_2304_02345.lintegral_polar_comp_weightC4SubOne`,
  `Papers.arxiv_2304_02345.lintegral_abs_mul_sq_ballFiberDensity_le`.
- `\label{lem II est}` (general `II_{ij}` cross terms via angular translation and Cauchy–Schwarz):
  `Papers.arxiv_2304_02345.lintegral_abs_mul_ballFiberDensity_mul_le`,
  `Papers.arxiv_2304_02345.lintegral_abs_mul_ballFiberDensity_shift_le`,
  `Papers.arxiv_2304_02345.integral_abs_mul_ballFiberDensity_shift_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_02345

/-! ### 1. Radial Derivative and Monotonicity of `weightC4SubOne` -/

/-- Radial derivative of `t ↦ weightC4SubOne t α` at `s`, expressed using the Taylor remainder
`psiTaylor` and its radial derivative. -/
theorem hasDerivAt_weightC4SubOne_s (s α : ℝ) :
    HasDerivAt (fun t ↦ weightC4SubOne t α)
      (s * angularTrig α * (2 * (1 + psiTaylor s α) + s * deriv (fun t ↦ psiTaylor t α) s)) s := by
  have hfun : (fun t ↦ weightC4SubOne t α) =
      fun t ↦ t ^ 2 * angularTrig α * (1 + psiTaylor t α) := by
    ext t; rw [weightC4SubOne_eq, angularTrig_def]
  rw [hfun]
  have hp : HasDerivAt (fun t ↦ t ^ 2 * angularTrig α) (2 * s * angularTrig α) s := by
    simpa using (hasDerivAt_pow 2 s).mul_const (angularTrig α)
  have hpsi : HasDerivAt (fun t ↦ 1 + psiTaylor t α) (deriv (fun t ↦ psiTaylor t α) s) s := by
    have hd := hasDerivAt_psiTaylor s α
    simpa [hd.deriv] using hd.const_add (1 : ℝ)
  refine (hp.mul hpsi).congr_deriv ?_
  ring

/-- Multiplicative factorization of `deriv (fun t ↦ weightC4SubOne t α) s` for `0 < s ≤ 1 / 20`. -/
theorem deriv_weightC4SubOne_eq {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 20) (α : ℝ) :
    deriv (fun t ↦ weightC4SubOne t α) s =
      (weightC4SubOne s α / s) *
        (2 + s * deriv (fun t ↦ psiTaylor t α) s / (1 + psiTaylor s α)) := by
  have hden_pos : 0 < 1 + psiTaylor s α := by
    linarith [(abs_lt.mp (abs_psiTaylor_lt_of_le hs0.le hs α)).1]
  have hden_ne : 1 + psiTaylor s α ≠ 0 := hden_pos.ne'
  have hs_ne : s ≠ 0 := hs0.ne'
  rw [(hasDerivAt_weightC4SubOne_s s α).deriv, weightC4SubOne_eq, angularTrig_def]
  field_simp

/-- Absolute value of `deriv (fun t ↦ weightC4SubOne t α) s` for `0 < s ≤ 1 / 20`. -/
theorem abs_deriv_weightC4SubOne_eq {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 20) (α : ℝ) :
    |deriv (fun t ↦ weightC4SubOne t α) s| =
      (|weightC4SubOne s α| / s) *
        (2 + s * deriv (fun t ↦ psiTaylor t α) s / (1 + psiTaylor s α)) := by
  rw [deriv_weightC4SubOne_eq hs0 hs α, abs_mul, abs_div, abs_of_pos hs0,
    abs_of_pos (two_add_pos hs0.le hs α)]

/-- Positivity of `1 + psiTaylor s α` for `0 ≤ s ≤ 1 / 20`. -/
private lemma one_add_psiTaylor_pos {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    0 < 1 + psiTaylor s α := by
  linarith [(abs_lt.mp (abs_psiTaylor_lt_of_le hs0 hs α)).1]

/-- Sign-preserving identity for `weightC4SubOne s α` on `[0, 1 / 20]`. -/
private lemma weightC4SubOne_nonneg_of_pos {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20)
    {α : ℝ} (hα : 0 ≤ angularTrig α) : 0 ≤ weightC4SubOne s α := by
  rw [weightC4SubOne_eq, ← angularTrig_def]
  have h1 := one_add_psiTaylor_pos hs0 hs α
  exact mul_nonneg (mul_nonneg (sq_nonneg s) hα) h1.le

private lemma weightC4SubOne_nonpos_of_neg {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20)
    {α : ℝ} (hα : angularTrig α ≤ 0) : weightC4SubOne s α ≤ 0 := by
  rw [weightC4SubOne_eq, ← angularTrig_def]
  have h1 := one_add_psiTaylor_pos hs0 hs α
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hα) h1.le

/-- Positivity of the radial derivative `deriv (fun t ↦ weightC4SubOne t α) s` on `(0, 1 / 20]`
when `0 < angularTrig α`. -/
theorem deriv_weightC4SubOne_pos {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 20)
    {α : ℝ} (hα : 0 < angularTrig α) :
    0 < deriv (fun t ↦ weightC4SubOne t α) s := by
  rw [deriv_weightC4SubOne_eq hs0 hs α, weightC4SubOne_eq, ← angularTrig_def]
  have h1 := one_add_psiTaylor_pos hs0.le hs α
  have h2 := two_add_pos hs0.le hs α
  have hnum : 0 < s ^ 2 * angularTrig α * (1 + psiTaylor s α) / s := by positivity
  exact mul_pos hnum h2

/-- Negativity of the radial derivative `deriv (fun t ↦ weightC4SubOne t α) s` on `(0, 1 / 20]`
when `angularTrig α < 0`. -/
theorem deriv_weightC4SubOne_neg {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 20)
    {α : ℝ} (hα : angularTrig α < 0) :
    deriv (fun t ↦ weightC4SubOne t α) s < 0 := by
  rw [deriv_weightC4SubOne_eq hs0 hs α, weightC4SubOne_eq, ← angularTrig_def]
  have h1 := one_add_psiTaylor_pos hs0.le hs α
  have h2 := two_add_pos hs0.le hs α
  have hnum : s ^ 2 * angularTrig α * (1 + psiTaylor s α) / s < 0 := by
    rw [div_lt_iff₀ hs0, zero_mul]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hs0) hα) h1
  exact mul_neg_of_neg_of_pos hnum h2

/-- Continuity of `t ↦ weightC4SubOne t α`. -/
@[fun_prop]
theorem continuous_weightC4SubOne_s (α : ℝ) : Continuous (fun t ↦ weightC4SubOne t α) := by
  have hfun : (fun t ↦ weightC4SubOne t α) =
      fun t ↦ t ^ 2 * angularTrig α * (1 + psiTaylor t α) := by
    ext t; rw [weightC4SubOne_eq, angularTrig_def]
  rw [hfun]
  exact ((continuous_pow 2).mul continuous_const).mul
    (continuous_const.add (contDiff_psiTaylor_s α).continuous)

/-- Joint continuity of `Function.uncurry weightC4SubOne`. -/
@[fun_prop]
theorem continuous_weightC4SubOne : Continuous (Function.uncurry weightC4SubOne) := by
  have hfun : Function.uncurry weightC4SubOne =
      fun p : ℝ × ℝ ↦
        2 + 2 * Real.cos (Real.sqrt 2 * p.1 * Real.cos p.2) -
          2 * Real.cos (Real.sqrt 2 * p.1 * Real.cos (p.2 + 2 * Real.pi / 3)) -
          2 * Real.cos (Real.sqrt 2 * p.1 * Real.cos (p.2 - 2 * Real.pi / 3)) := by
    ext ⟨s, α⟩; rw [Function.uncurry_apply_pair, weightC4SubOne_def]
  rw [hfun]
  fun_prop

/-- Continuity of `angularTrig`. -/
@[fun_prop]
theorem continuous_angularTrig : Continuous angularTrig := by
  have hfun : angularTrig = fun α ↦ 3 * Real.sin α ^ 2 - Real.cos α ^ 2 := by
    ext α; rw [angularTrig_def]
  rw [hfun]
  fun_prop

/-- When `0 < angularTrig α` and `0 ≤ ε ≤ 1 / 20`, `s ↦ weightC4SubOne s α` is strictly increasing
on `Icc 0 ε`. -/
theorem strictMonoOn_weightC4SubOne {ε : ℝ} (hε : ε ≤ 1 / 20)
    {α : ℝ} (hα : 0 < angularTrig α) :
    StrictMonoOn (fun s ↦ weightC4SubOne s α) (Icc 0 ε) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε) (continuous_weightC4SubOne_s α).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_weightC4SubOne_pos hx.1 (hx.2.le.trans hε) hα

/-- When `angularTrig α < 0` and `0 ≤ ε ≤ 1 / 20`, `s ↦ weightC4SubOne s α` is strictly decreasing
on `Icc 0 ε`. -/
theorem strictAntiOn_weightC4SubOne {ε : ℝ} (hε : ε ≤ 1 / 20)
    {α : ℝ} (hα : angularTrig α < 0) :
    StrictAntiOn (fun s ↦ weightC4SubOne s α) (Icc 0 ε) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε) (continuous_weightC4SubOne_s α).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_weightC4SubOne_neg hx.1 (hx.2.le.trans hε) hα

/-! ### 2. Fiber Intervals and Explicit Measurable Radial Inverse -/

/-- Canonical range `weightC4SubOne (·, α) '' Ioo 0 ε` for fixed `ε` and `α`. -/
noncomputable def fiberInterval (ε α : ℝ) : Set ℝ :=
  if 0 < angularTrig α then Ioo 0 (weightC4SubOne ε α)
  else if angularTrig α < 0 then Ioo (weightC4SubOne ε α) 0
  else ∅

/-- Unfolding lemma for `fiberInterval`. -/
theorem fiberInterval_def (ε α : ℝ) :
    fiberInterval ε α =
      if 0 < angularTrig α then Ioo 0 (weightC4SubOne ε α)
      else if angularTrig α < 0 then Ioo (weightC4SubOne ε α) 0
      else ∅ := rfl

@[simp]
theorem fiberInterval_of_pos {ε α : ℝ} (hα : 0 < angularTrig α) :
    fiberInterval ε α = Ioo 0 (weightC4SubOne ε α) := by
  simp [fiberInterval, hα]

@[simp]
theorem fiberInterval_of_neg {ε α : ℝ} (hα : angularTrig α < 0) :
    fiberInterval ε α = Ioo (weightC4SubOne ε α) 0 := by
  simp [fiberInterval, hα, not_lt.mpr hα.le]

@[simp]
theorem fiberInterval_of_zero {ε α : ℝ} (hα : angularTrig α = 0) :
    fiberInterval ε α = ∅ := by
  simp [fiberInterval, hα]

/-- Image of `Ioo 0 ε` under `s ↦ weightC4SubOne s α` equals `fiberInterval ε α` when
`0 < ε ≤ 1 / 20` and `angularTrig α ≠ 0`. -/
theorem image_Ioo_weightC4SubOne {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {α : ℝ} (hα : angularTrig α ≠ 0) :
    (fun s ↦ weightC4SubOne s α) '' Ioo 0 ε = fiberInterval ε α := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · rw [fiberInterval_of_neg hneg]
    have himg := (continuous_weightC4SubOne_s α).continuousOn.image_Ioo_of_strictAntiOn hε0.le
      (strictAntiOn_weightC4SubOne hε hneg)
    simpa [weightC4SubOne_zero] using himg
  · rw [fiberInterval_of_pos hpos]
    have himg := (continuous_weightC4SubOne_s α).continuousOn.image_Ioo_of_strictMonoOn hε0.le
      (strictMonoOn_weightC4SubOne hε hpos)
    simpa [weightC4SubOne_zero] using himg

/-- Explicit radial inverse of `s ↦ weightC4SubOne s α` on `[0, ε]`. -/
noncomputable def radialInv (ε α v : ℝ) : ℝ :=
  if 0 < angularTrig α then sSup {s ∈ Icc 0 ε | weightC4SubOne s α ≤ v}
  else if angularTrig α < 0 then sSup {s ∈ Icc 0 ε | v ≤ weightC4SubOne s α}
  else 0

/-- Unfolding lemma for `radialInv`. -/
theorem radialInv_def (ε α v : ℝ) :
    radialInv ε α v =
      if 0 < angularTrig α then sSup {s ∈ Icc 0 ε | weightC4SubOne s α ≤ v}
      else if angularTrig α < 0 then sSup {s ∈ Icc 0 ε | v ≤ weightC4SubOne s α}
      else 0 := rfl

/-- Left inverse identity `radialInv ε α (weightC4SubOne s α) = s` on `Icc 0 ε` when
`0 < ε ≤ 1 / 20` and `angularTrig α ≠ 0`. -/
theorem radialInv_weightC4SubOne {ε : ℝ} (hε : ε ≤ 1 / 20)
    {α : ℝ} (hα : angularTrig α ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 ε) :
    radialInv ε α (weightC4SubOne s α) = s := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hanti := strictAntiOn_weightC4SubOne hε hneg
    have hset : {t ∈ Icc 0 ε | weightC4SubOne s α ≤ weightC4SubOne t α} = Icc 0 s := by
      ext t; simp only [mem_ofPred_eq, mem_Icc]
      refine ⟨fun ⟨ht, hle⟩ ↦ ⟨ht.1, ?_⟩, fun ⟨ht0, hts⟩ ↦ ⟨⟨ht0, hts.trans hs.2⟩, ?_⟩⟩
      · by_contra! hgt
        exact (hanti hs ht hgt).not_ge hle
      · exact hanti.antitoneOn ⟨ht0, hts.trans hs.2⟩ hs hts
    rw [radialInv_def, ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg, hset, csSup_Icc hs.1]
  · have hmono := strictMonoOn_weightC4SubOne hε hpos
    have hset : {t ∈ Icc 0 ε | weightC4SubOne t α ≤ weightC4SubOne s α} = Icc 0 s := by
      ext t; simp only [mem_ofPred_eq, mem_Icc]
      refine ⟨fun ⟨ht, hle⟩ ↦ ⟨ht.1, ?_⟩, fun ⟨ht0, hts⟩ ↦ ⟨⟨ht0, hts.trans hs.2⟩, ?_⟩⟩
      · by_contra! hgt
        exact (hmono hs ht hgt).not_ge hle
      · exact hmono.monotoneOn ⟨ht0, hts.trans hs.2⟩ hs hts
    rw [radialInv_def, ite_eq_left hpos, hset, csSup_Icc hs.1]

/-- Right inverse and range membership for `radialInv ε α v` when `v ∈ fiberInterval ε α`. -/
theorem radialInv_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {α v : ℝ} (hv : v ∈ fiberInterval ε α) :
    radialInv ε α v ∈ Ioo 0 ε ∧ weightC4SubOne (radialInv ε α v) α = v := by
  have hα : angularTrig α ≠ 0 := by
    intro h0; simp [h0] at hv
  have himg : v ∈ (fun s ↦ weightC4SubOne s α) '' Ioo 0 ε := by
    rwa [image_Ioo_weightC4SubOne hε0 hε hα]
  rcases himg with ⟨s, hs, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [radialInv_weightC4SubOne hε hα (Ioo_subset_Icc_self hs)]
    exact hs
  · rw [radialInv_weightC4SubOne hε hα (Ioo_subset_Icc_self hs)]

/-- Threshold equivalence `x ≤ radialInv ε α v ↔ weightC4SubOne x α ≤ v` for `0 < angularTrig α`. -/
private lemma radialInv_pos_le_iff {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {α v : ℝ} (hα : 0 < angularTrig α) (hv : 0 ≤ v) {x : ℝ} (hx : x ∈ Icc 0 ε) :
    x ≤ radialInv ε α v ↔ weightC4SubOne x α ≤ v := by
  let S : Set ℝ := {s ∈ Icc 0 ε | weightC4SubOne s α ≤ v}
  have hS_ne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr hε0.le, by simpa using hv⟩⟩
  have hS_bdd : BddAbove S := ⟨ε, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter ((isClosed_Iic).preimage (continuous_weightC4SubOne_s α))
  have hs_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hmono := strictMonoOn_weightC4SubOne hε hα
  rw [radialInv_def, ite_eq_left hα]
  change x ≤ sSup S ↔ weightC4SubOne x α ≤ v
  constructor
  · intro hle
    exact (hmono.monotoneOn hx hs_mem.1 hle).trans hs_mem.2
  · intro hwx
    exact le_csSup hS_bdd ⟨hx, hwx⟩

/-- Threshold equivalence `x ≤ radialInv ε α v ↔ v ≤ weightC4SubOne x α` for `angularTrig α < 0`. -/
private lemma radialInv_neg_le_iff {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {α v : ℝ} (hα : angularTrig α < 0) (hv : v ≤ 0) {x : ℝ} (hx : x ∈ Icc 0 ε) :
    x ≤ radialInv ε α v ↔ v ≤ weightC4SubOne x α := by
  let S : Set ℝ := {s ∈ Icc 0 ε | v ≤ weightC4SubOne s α}
  have hS_ne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr hε0.le, by simpa using hv⟩⟩
  have hS_bdd : BddAbove S := ⟨ε, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Ici.preimage (continuous_weightC4SubOne_s α))
  have hs_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hanti := strictAntiOn_weightC4SubOne hε hα
  rw [radialInv_def, ite_eq_right (not_lt.mpr hα.le), ite_eq_left hα]
  change x ≤ sSup S ↔ v ≤ weightC4SubOne x α
  constructor
  · intro hle
    exact hs_mem.2.trans (hanti.antitoneOn hx hs_mem.1 hle)
  · intro hvw
    exact le_csSup hS_bdd ⟨hx, hvw⟩

private lemma radialInv_of_pos {ε : ℝ} {α v : ℝ} (hα : 0 < angularTrig α) :
    radialInv ε α v = sSup {s ∈ Icc 0 ε | weightC4SubOne s α ≤ v} :=
  ite_eq_left hα

private lemma radialInv_of_neg {ε : ℝ} {α v : ℝ} (hα : angularTrig α < 0) :
    radialInv ε α v = sSup {s ∈ Icc 0 ε | v ≤ weightC4SubOne s α} := by
  rw [radialInv_def, ite_eq_right (not_lt.mpr hα.le), ite_eq_left hα]

private lemma radialInv_of_zero {ε : ℝ} {α v : ℝ} (hα : angularTrig α = 0) :
    radialInv ε α v = 0 := by
  rw [radialInv_def, ite_eq_right (by rw [hα]; exact lt_irrefl 0),
    ite_eq_right (by rw [hα]; exact lt_irrefl 0)]

/-- Nonnegativity of `radialInv ε α v`. -/
theorem radialInv_nonneg (ε α v : ℝ) : 0 ≤ radialInv ε α v := by
  rcases lt_trichotomy (angularTrig α) 0 with hneg | hzero | hpos
  · rw [radialInv_of_neg hneg]; exact Real.sSup_nonneg fun _ hs ↦ hs.1.1
  · rw [radialInv_of_zero hzero]
  · rw [radialInv_of_pos hpos]; exact Real.sSup_nonneg fun _ hs ↦ hs.1.1

/-- Upper bound `radialInv ε α v ≤ ε` for `0 ≤ ε`. -/
theorem radialInv_le {ε : ℝ} (hε0 : 0 ≤ ε) (α v : ℝ) : radialInv ε α v ≤ ε := by
  rcases lt_trichotomy (angularTrig α) 0 with hneg | hzero | hpos
  · rw [radialInv_of_neg hneg]; exact Real.sSup_le (fun _ hs ↦ hs.1.2) hε0
  · rw [radialInv_of_zero hzero]; exact hε0
  · rw [radialInv_of_pos hpos]; exact Real.sSup_le (fun _ hs ↦ hs.1.2) hε0

/-- Evaluation of `radialInv` at `ε = 0`. -/
private lemma radialInv_zero_eq (α v : ℝ) : radialInv 0 α v = 0 :=
  le_antisymm (radialInv_le le_rfl α v) (radialInv_nonneg 0 α v)

/-- Joint measurability of `(α, v) ↦ radialInv ε α v` on `ℝ × ℝ` for `0 ≤ ε ≤ 1 / 20`. -/
theorem measurable_radialInv {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20) :
    Measurable (Function.uncurry (radialInv ε)) := by
  rcases hε0.eq_or_lt with rfl | hε_pos
  · rw [show Function.uncurry (radialInv 0) = fun _ ↦ (0 : ℝ) from
      funext fun ⟨α, v⟩ ↦ radialInv_zero_eq α v]
    exact measurable_const
  refine measurable_of_Ici fun x ↦ ?_
  let A : Set (ℝ × ℝ) := {p | 0 < angularTrig p.1}
  let B : Set (ℝ × ℝ) := {p | angularTrig p.1 < 0}
  let C : Set (ℝ × ℝ) := {p | angularTrig p.1 = 0}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_angularTrig.measurable.comp measurable_fst)
  have hB : MeasurableSet B :=
    measurableSet_lt (continuous_angularTrig.measurable.comp measurable_fst) measurable_const
  have hC : MeasurableSet C :=
    (continuous_angularTrig.measurable.comp measurable_fst) (measurableSet_singleton 0)
  have hw : Measurable (fun p : ℝ × ℝ ↦ weightC4SubOne x p.1) :=
    (continuous_weightC4SubOne.comp (continuous_const.prodMk continuous_fst)).measurable
  have hsubA : (Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ A =
      if x ≤ 0 then A else if x ≤ ε then A ∩ {p | weightC4SubOne x p.1 ≤ p.2} else ∅ := by
    ext ⟨α, v⟩
    simp only [mem_inter_iff, mem_preimage, mem_Ici, Function.uncurry_apply_pair, A, mem_ofPred_eq]
    split_ifs with hx0 hxε
    · exact ⟨fun ⟨_, hα⟩ ↦ hα, fun hα ↦ ⟨hx0.trans (radialInv_nonneg ε α v), hα⟩⟩
    · refine ⟨fun ⟨hxle, hα⟩ ↦ ?_, fun ⟨hα, hwx⟩ ↦ ?_⟩
      · have hv0 : 0 ≤ v := by
          by_contra! hvneg
          have hE : {s ∈ Icc 0 ε | weightC4SubOne s α ≤ v} = ∅ := by
            ext s; simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and]
            exact fun hs hle ↦
              by linarith [weightC4SubOne_nonneg_of_pos hs.1 (hs.2.trans hε) hα.le]
          rw [radialInv_of_pos hα, hE, Real.sSup_empty] at hxle; linarith
        exact ⟨hα, (radialInv_pos_le_iff hε_pos hε hα hv0 ⟨(not_le.mp hx0).le, hxε⟩).mp hxle⟩
      · have hwx0 := weightC4SubOne_nonneg_of_pos (not_le.mp hx0).le (hxε.trans hε) hα.le
        exact ⟨(radialInv_pos_le_iff hε_pos hε hα (hwx0.trans hwx)
          ⟨(not_le.mp hx0).le, hxε⟩).mpr hwx, hα⟩
    · exact ⟨fun ⟨hxle, _⟩ ↦ False.elim (hxε (hxle.trans (radialInv_le hε0 α v))),
        fun h ↦ by simp at h⟩
  have hsubB : (Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ B =
      if x ≤ 0 then B else if x ≤ ε then B ∩ {p | p.2 ≤ weightC4SubOne x p.1} else ∅ := by
    ext ⟨α, v⟩
    simp only [mem_inter_iff, mem_preimage, mem_Ici, Function.uncurry_apply_pair, B, mem_ofPred_eq]
    split_ifs with hx0 hxε
    · exact ⟨fun ⟨_, hα⟩ ↦ hα, fun hα ↦ ⟨hx0.trans (radialInv_nonneg ε α v), hα⟩⟩
    · refine ⟨fun ⟨hxle, hα⟩ ↦ ?_, fun ⟨hα, hvw⟩ ↦ ?_⟩
      · have hv0 : v ≤ 0 := by
          by_contra! hvpos
          have hE : {s ∈ Icc 0 ε | v ≤ weightC4SubOne s α} = ∅ := by
            ext s; simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and]
            exact fun hs hle ↦
              by linarith [weightC4SubOne_nonpos_of_neg hs.1 (hs.2.trans hε) hα.le]
          rw [radialInv_of_neg hα, hE, Real.sSup_empty] at hxle; linarith
        exact ⟨hα, (radialInv_neg_le_iff hε_pos hε hα hv0 ⟨(not_le.mp hx0).le, hxε⟩).mp hxle⟩
      · have hwx0 := weightC4SubOne_nonpos_of_neg (not_le.mp hx0).le (hxε.trans hε) hα.le
        exact ⟨(radialInv_neg_le_iff hε_pos hε hα (hvw.trans hwx0)
          ⟨(not_le.mp hx0).le, hxε⟩).mpr hvw, hα⟩
    · exact ⟨fun ⟨hxle, _⟩ ↦ False.elim (hxε (hxle.trans (radialInv_le hε0 α v))),
        fun h ↦ by simp at h⟩
  have hsubC : (Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ C = if x ≤ 0 then C else ∅ := by
    ext ⟨α, v⟩
    simp only [mem_inter_iff, mem_preimage, mem_Ici, Function.uncurry_apply_pair, C, mem_ofPred_eq]
    split_ifs with hx0
    · exact ⟨fun ⟨_, hα⟩ ↦ hα, fun hα ↦ ⟨by rw [radialInv_of_zero hα]; exact hx0, hα⟩⟩
    · exact ⟨fun ⟨hxle, hα⟩ ↦ by rw [radialInv_of_zero hα] at hxle; exact hx0 hxle,
        fun h ↦ by simp at h⟩
  have huniv : (Function.uncurry (radialInv ε)) ⁻¹' Ici x =
      ((Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ A) ∪
        ((Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ B) ∪
        ((Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ C) := by
    ext ⟨α, v⟩
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_Ici, Function.uncurry_apply_pair,
      A, B, C, mem_ofPred_eq]
    rcases lt_trichotomy (angularTrig α) 0 with h | h | h
    · exact ⟨fun hx ↦ Or.inl (Or.inr ⟨hx, h⟩),
        fun | Or.inl (Or.inl h') => h'.1 | Or.inl (Or.inr h') => h'.1 | Or.inr h' => h'.1⟩
    · exact ⟨fun hx ↦ Or.inr ⟨hx, h⟩,
        fun | Or.inl (Or.inl h') => h'.1 | Or.inl (Or.inr h') => h'.1 | Or.inr h' => h'.1⟩
    · exact ⟨fun hx ↦ Or.inl (Or.inl ⟨hx, h⟩),
        fun | Or.inl (Or.inl h') => h'.1 | Or.inl (Or.inr h') => h'.1 | Or.inr h' => h'.1⟩
  have hmA : MeasurableSet ((Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ A) := by
    rw [hsubA]; split_ifs
    · exact hA
    · exact hA.inter (measurableSet_le hw measurable_snd)
    · exact MeasurableSet.empty
  have hmB : MeasurableSet ((Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ B) := by
    rw [hsubB]; split_ifs
    · exact hB
    · exact hB.inter (measurableSet_le measurable_snd hw)
    · exact MeasurableSet.empty
  have hmC : MeasurableSet ((Function.uncurry (radialInv ε)) ⁻¹' Ici x ∩ C) := by
    rw [hsubC]; split_ifs
    · exact hC
    · exact MeasurableSet.empty
  rw [huniv]
  exact (hmA.union hmB).union hmC

/-! ### 3. Pushforward Fiber Density and Coarea Identity -/

/-- Fiber integrand `v, α ↦ F (s(α, v), α) * (s(α, v) / |∂_s w(s(α, v), α)|)` supported on
`v ∈ fiberInterval ε α`. -/
noncomputable def ballFiberIntegrand (ε : ℝ) (F : ℝ × ℝ → ℝ≥0∞) (v α : ℝ) : ℝ≥0∞ :=
  (fiberInterval ε α).indicator
    (fun v ↦ F (radialInv ε α v, α) *
      ENNReal.ofReal (radialInv ε α v / |deriv (fun t ↦ weightC4SubOne t α) (radialInv ε α v)|)) v

/-- Unfolding lemma for `ballFiberIntegrand`. -/
theorem ballFiberIntegrand_def (ε : ℝ) (F : ℝ × ℝ → ℝ≥0∞) (v α : ℝ) :
    ballFiberIntegrand ε F v α =
      (fiberInterval ε α).indicator
        (fun v ↦ F (radialInv ε α v, α) *
          ENNReal.ofReal
            (radialInv ε α v / |deriv (fun t ↦ weightC4SubOne t α) (radialInv ε α v)|)) v :=
  rfl

/-- Pushforward fiber density `μ_{1+v, B₄}(F) = ∫_{0}^{2π} ballFiberIntegrand ε F v α dα`. -/
noncomputable def ballFiberDensity (ε : ℝ) (F : ℝ × ℝ → ℝ≥0∞) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ α in Ioo 0 (2 * Real.pi), ballFiberIntegrand ε F v α

/-- Unfolding lemma for `ballFiberDensity`. -/
theorem ballFiberDensity_def (ε : ℝ) (F : ℝ × ℝ → ℝ≥0∞) (v : ℝ) :
    ballFiberDensity ε F v = ∫⁻ α in Ioo 0 (2 * Real.pi), ballFiberIntegrand ε F v α := rfl

/-- Formula for `deriv (fun t ↦ weightC4SubOne t α) s`. -/
private lemma deriv_weightC4SubOne_formula (α s : ℝ) :
    deriv (fun t ↦ weightC4SubOne t α) s =
      s * angularTrig α * (2 * (1 + psiTaylor s α) + s * deriv (fun t ↦ psiTaylor t α) s) :=
  (hasDerivAt_weightC4SubOne_s s α).deriv

/-- Joint continuity and measurability of `(α, s) ↦ deriv (fun t ↦ weightC4SubOne t α) s`. -/
private lemma measurable_deriv_weightC4SubOne :
    Measurable (fun q : ℝ × ℝ ↦ deriv (fun t ↦ weightC4SubOne t q.1) q.2) := by
  let swap : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2, q.1)
  have hswap : Continuous swap := continuous_snd.prodMk continuous_fst
  have h1 : Continuous (fun q : ℝ × ℝ ↦ q.2 * angularTrig q.1) :=
    continuous_snd.mul (continuous_angularTrig.comp continuous_fst)
  have h2 : Continuous (Function.uncurry psiTaylor ∘ swap) :=
    continuous_psiTaylor.comp hswap
  have h3 : Continuous ((fun p : ℝ × ℝ ↦ deriv (fun t ↦ psiTaylor t p.2) p.1) ∘ swap) :=
    continuous_deriv_psiTaylor.comp hswap
  have hcont : Continuous (fun q : ℝ × ℝ ↦
      q.2 * angularTrig q.1 * (2 * (1 + (Function.uncurry psiTaylor ∘ swap) q) +
        q.2 * ((fun p : ℝ × ℝ ↦ deriv (fun t ↦ psiTaylor t p.2) p.1) ∘ swap) q)) :=
    h1.mul ((continuous_const.mul (continuous_const.add h2)).add (continuous_snd.mul h3))
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun t ↦ weightC4SubOne t q.1) q.2) =
      fun q : ℝ × ℝ ↦
        q.2 * angularTrig q.1 * (2 * (1 + (Function.uncurry psiTaylor ∘ swap) q) +
          q.2 * ((fun p : ℝ × ℝ ↦ deriv (fun t ↦ psiTaylor t p.2) p.1) ∘ swap) q) := by
    ext ⟨α, s⟩
    exact deriv_weightC4SubOne_formula α s
  rw [heq]
  exact hcont.measurable

/-- Measurability of the fiber support set `{(v, α) | v ∈ fiberInterval ε α}`. -/
private lemma measurableSet_fiberInterval (ε : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ fiberInterval ε p.2} := by
  have hm_w_eps : Measurable (fun p : ℝ × ℝ ↦ weightC4SubOne ε p.2) :=
    (continuous_weightC4SubOne.comp (continuous_const.prodMk continuous_snd)).measurable
  have hm_ang : Measurable (fun p : ℝ × ℝ ↦ angularTrig p.2) :=
    continuous_angularTrig.measurable.comp measurable_snd
  let S1 : Set (ℝ × ℝ) :=
    {p | 0 < angularTrig p.2} ∩ ({p | 0 < p.1} ∩ {p | p.1 < weightC4SubOne ε p.2})
  let S2 : Set (ℝ × ℝ) :=
    {p | angularTrig p.2 < 0} ∩ ({p | weightC4SubOne ε p.2 < p.1} ∩ {p | p.1 < 0})
  have hS1 : MeasurableSet S1 :=
    (measurableSet_lt measurable_const hm_ang).inter
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst hm_w_eps))
  have hS2 : MeasurableSet S2 :=
    (measurableSet_lt hm_ang measurable_const).inter
      ((measurableSet_lt hm_w_eps measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
  have heq : {p : ℝ × ℝ | p.1 ∈ fiberInterval ε p.2} = S1 ∪ S2 := by
    ext ⟨v, α⟩
    simp only [mem_ofPred_eq, fiberInterval_def, mem_union, mem_inter_iff, S1, S2]
    rcases lt_trichotomy (angularTrig α) 0 with hneg | hzero | hpos
    · have hn : ¬(0 < angularTrig α) := not_lt.mpr hneg.le
      rw [ite_eq_right hn, ite_eq_left hneg, mem_Ioo]
      exact ⟨fun hv ↦ Or.inr ⟨hneg, hv⟩,
        fun | Or.inl ⟨hp, _⟩ => absurd hp hn | Or.inr ⟨_, hv⟩ => hv⟩
    · have hn : ¬(0 < angularTrig α) := by rw [hzero]; exact lt_irrefl 0
      have hl : ¬(angularTrig α < 0) := by rw [hzero]; exact lt_irrefl 0
      rw [ite_eq_right hn, ite_eq_right hl]
      exact ⟨fun hv ↦ False.elim hv,
        fun | Or.inl ⟨hp, _⟩ => absurd hp hn | Or.inr ⟨hg, _⟩ => absurd hg hl⟩
    · rw [ite_eq_left hpos, mem_Ioo]
      exact ⟨fun hv ↦ Or.inl ⟨hpos, hv⟩,
        fun | Or.inl ⟨_, hv⟩ => hv | Or.inr ⟨hn, _⟩ => absurd hn (not_lt.mpr hpos.le)⟩
  rw [heq]
  exact hS1.union hS2

/-- Joint measurability of `(v, α) ↦ ballFiberIntegrand ε F v α` when `F` is measurable and
`0 ≤ ε ≤ 1 / 20`. -/
theorem measurable_ballFiberIntegrand {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (Function.uncurry (ballFiberIntegrand ε F)) := by
  have hm_fib : MeasurableSet {p : ℝ × ℝ | p.1 ∈ fiberInterval ε p.2} :=
    measurableSet_fiberInterval ε
  have hm_rad : Measurable (Function.uncurry (radialInv ε) ∘ Prod.swap) :=
    (measurable_radialInv hε0 hε).comp measurable_swap
  have hm_deriv : Measurable ((fun q : ℝ × ℝ ↦ deriv (fun t ↦ weightC4SubOne t q.1) q.2) ∘
      (fun p : ℝ × ℝ ↦ (p.2, (Function.uncurry (radialInv ε) ∘ Prod.swap) p))) :=
    measurable_deriv_weightC4SubOne.comp (measurable_snd.prodMk hm_rad)
  have hm_body : Measurable (fun p : ℝ × ℝ ↦
      F ((Function.uncurry (radialInv ε) ∘ Prod.swap) p, p.2) *
        ENNReal.ofReal ((Function.uncurry (radialInv ε) ∘ Prod.swap) p /
          |((fun q : ℝ × ℝ ↦ deriv (fun t ↦ weightC4SubOne t q.1) q.2) ∘
            (fun p : ℝ × ℝ ↦ (p.2, (Function.uncurry (radialInv ε) ∘ Prod.swap) p))) p|)) :=
    (hF.comp (hm_rad.prodMk measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (hm_rad.div (continuous_abs.measurable.comp hm_deriv)))
  exact hm_body.indicator hm_fib

/-- Measurability of `ballFiberDensity ε F` when `F` is measurable and `0 ≤ ε ≤ 1 / 20`. -/
theorem measurable_ballFiberDensity {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (ballFiberDensity ε F) := by
  have hm := measurable_ballFiberIntegrand hε0 hε hF
  exact hm.lintegral_prod_right

/-- Measure of the zero set `{α ∈ Ioo 0 (2 * Real.pi) | angularTrig α = 0}` is zero. -/
private lemma volume_angularTrig_zero_eq_zero :
    volume (Ioo 0 (2 * Real.pi) ∩ {α | angularTrig α = 0}) = 0 := by
  have hsub : Ioo 0 (2 * Real.pi) ∩ {α | angularTrig α = 0} ⊆
      ({Real.pi / 6, 5 * Real.pi / 6, 7 * Real.pi / 6, 11 * Real.pi / 6} : Set ℝ) := by
    rintro α ⟨⟨h0, h2pi⟩, hzero⟩
    rw [mem_ofPred_eq] at hzero
    have hcos : Real.cos (Real.pi / 3) = Real.cos (2 * α) := by
      rw [Real.cos_pi_div_three]
      rw [angularTrig_eq_sub_two_cos] at hzero
      linarith
    rw [Real.cos_eq_cos_iff] at hcos
    rcases hcos with ⟨k, hk | hk⟩
    · have hk_gt : (-1 : ℝ) < (k : ℝ) := by
        have hpos : 0 < 2 * (k : ℝ) * Real.pi + Real.pi / 3 := by linarith
        nlinarith [Real.pi_pos]
      have hk_lt : (k : ℝ) < 2 := by
        have hhi : 2 * (k : ℝ) * Real.pi + Real.pi / 3 < 4 * Real.pi := by linarith
        nlinarith [Real.pi_pos]
      have hlo : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hhi : k < 2 := by exact_mod_cast hk_lt
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · left; linarith
      · right; right; left; linarith
    · have hk_gt : (0 : ℝ) < (k : ℝ) := by
        have hpos : 0 < 2 * (k : ℝ) * Real.pi - Real.pi / 3 := by linarith
        nlinarith [Real.pi_pos]
      have hk_lt : (k : ℝ) < 3 := by
        have hhi : 2 * (k : ℝ) * Real.pi - Real.pi / 3 < 4 * Real.pi := by linarith
        nlinarith [Real.pi_pos]
      have hlo : (0 : ℤ) < k := by exact_mod_cast hk_gt
      have hhi : k < 3 := by exact_mod_cast hk_lt
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · right; left; linarith
      · right; right; right; simp; linarith
  have hfin : ({Real.pi / 6, 5 * Real.pi / 6, 7 * Real.pi / 6, 11 * Real.pi / 6} : Set ℝ).Finite :=
    by simp
  exact measure_mono_null hsub (hfin.measure_zero volume)

/-- Almost every `α` in `Ioo 0 (2 * Real.pi)` satisfies `angularTrig α ≠ 0`. -/
private lemma ae_angularTrig_ne_zero :
    ∀ᵐ α ∂(volume.restrict (Ioo 0 (2 * Real.pi))), angularTrig α ≠ 0 := by
  rw [ae_iff, Measure.restrict_apply']
  · simpa [Set.inter_comm] using volume_angularTrig_zero_eq_zero
  · exact measurableSet_Ioo

/-- Exact one-dimensional change-of-variables identity along `s ↦ weightC4SubOne s α` for fixed
`α` with `angularTrig α ≠ 0`. -/
private lemma lintegral_fiberInterval_eq {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {α : ℝ} (hα : angularTrig α ≠ 0) (H : ℝ → ℝ≥0∞) :
    ∫⁻ v in fiberInterval ε α, H v =
      ∫⁻ s in Ioo 0 ε, ENNReal.ofReal |deriv (fun t ↦ weightC4SubOne t α) s| *
        H (weightC4SubOne s α) := by
  rw [← image_Ioo_weightC4SubOne hε0 hε hα]
  have hinj : InjOn (fun s ↦ weightC4SubOne s α) (Ioo 0 ε) := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact (strictAntiOn_weightC4SubOne hε hneg).injOn.mono Ioo_subset_Icc_self
    · exact (strictMonoOn_weightC4SubOne hε hpos).injOn.mono Ioo_subset_Icc_self
  refine lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo ?_ hinj H
  intro s _
  exact ((hasDerivAt_weightC4SubOne_s s α).congr_deriv
    (hasDerivAt_weightC4SubOne_s s α).deriv.symm).hasDerivWithinAt

/-- Exact pushforward / coarea identity for polar integration against the fiber density
`ballFiberDensity`. -/
theorem lintegral_polar_comp_weightC4SubOne {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ α in Ioo 0 (2 * Real.pi),
      ∫⁻ s in Ioo 0 ε, φ (weightC4SubOne s α) * F (s, α) * ENNReal.ofReal s =
      ∫⁻ v, φ v * ballFiberDensity ε F v := by
  classical
  have hm_fib := measurable_ballFiberIntegrand hε0.le hε hF
  have hm_prod : Measurable (Function.uncurry fun v α ↦ φ v * ballFiberIntegrand ε F v α) :=
    (hφ.comp measurable_fst).mul hm_fib
  have hrhs : ∫⁻ v, φ v * ballFiberDensity ε F v =
      ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ v, φ v * ballFiberIntegrand ε F v α := by
    have hmul : (fun v ↦ φ v * ballFiberDensity ε F v) =
        fun v ↦ ∫⁻ α in Ioo 0 (2 * Real.pi), φ v * ballFiberIntegrand ε F v α := by
      ext v
      rw [ballFiberDensity_def]
      exact (lintegral_const_mul (φ v) (hm_fib.comp
        (measurable_const.prodMk measurable_id))).symm
    rw [hmul]
    exact lintegral_lintegral_swap hm_prod.aemeasurable
  rw [hrhs]
  refine (setLIntegral_congr_fun_ae measurableSet_Ioo ?_).symm
  have hae : ∀ᵐ α ∂volume, α ∈ Ioo 0 (2 * Real.pi) → angularTrig α ≠ 0 := by
    have h1 := ae_angularTrig_ne_zero
    rwa [ae_restrict_iff' measurableSet_Ioo] at h1
  filter_upwards [hae] with α hα_mem hmem
  have hα : angularTrig α ≠ 0 := hα_mem hmem
  have hsplit : ∫⁻ v, φ v * ballFiberIntegrand ε F v α =
      ∫⁻ v in fiberInterval ε α,
        φ v * F (radialInv ε α v, α) *
          ENNReal.ofReal (radialInv ε α v /
            |deriv (fun t ↦ weightC4SubOne t α) (radialInv ε α v)|) := by
    have hfib_meas : MeasurableSet (fiberInterval ε α) := by
      rcases lt_or_gt_of_ne hα with hneg | hpos
      · rw [fiberInterval_of_neg hneg]; exact measurableSet_Ioo
      · rw [fiberInterval_of_pos hpos]; exact measurableSet_Ioo
    have hind : (fun v ↦ φ v * ballFiberIntegrand ε F v α) =
        (fiberInterval ε α).indicator fun v ↦
          φ v * F (radialInv ε α v, α) *
            ENNReal.ofReal (radialInv ε α v /
              |deriv (fun t ↦ weightC4SubOne t α) (radialInv ε α v)|) := by
      ext v
      by_cases hv : v ∈ fiberInterval ε α
      · simp [hv, ballFiberIntegrand_def, mul_assoc]
      · simp [hv, ballFiberIntegrand_def]
    rw [hind, lintegral_indicator hfib_meas]
  rw [hsplit, lintegral_fiberInterval_eq hε0 hε hα]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hinv := radialInv_weightC4SubOne hε hα (Ioo_subset_Icc_self hs)
  have hd_pos : 0 < |deriv (fun t ↦ weightC4SubOne t α) s| := by
    rw [abs_pos]
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact (deriv_weightC4SubOne_neg hs.1 (hs.2.le.trans hε) hneg).ne
    · exact (deriv_weightC4SubOne_pos hs.1 (hs.2.le.trans hε) hpos).ne'
  rw [hinv]
  have hden : ENNReal.ofReal |deriv (fun t ↦ weightC4SubOne t α) s| *
      ENNReal.ofReal (s / |deriv (fun t ↦ weightC4SubOne t α) s|) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hd_pos.ne']
  calc ENNReal.ofReal |deriv (fun t ↦ weightC4SubOne t α) s| *
        (φ (weightC4SubOne s α) * F (s, α) *
          ENNReal.ofReal (s / |deriv (fun t ↦ weightC4SubOne t α) s|))
      = φ (weightC4SubOne s α) * F (s, α) *
          (ENNReal.ofReal |deriv (fun t ↦ weightC4SubOne t α) s| *
            ENNReal.ofReal (s / |deriv (fun t ↦ weightC4SubOne t α) s|)) := by ring
    _ = φ (weightC4SubOne s α) * F (s, α) * ENNReal.ofReal s := by rw [hden]

/-! ### 4. Term `II` Estimates -/

/-- Cauchy–Schwarz inequality on `Ioo 0 (2 * Real.pi)` in `ℝ≥0∞`. -/
private lemma sq_setLIntegral_Ioo_two_pi_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ α in Ioo 0 (2 * Real.pi), g α) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ α in Ioo 0 (2 * Real.pi), (g α) ^ 2 := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 (2 * Real.pi)))
    Real.HolderConjugate.two_two hg.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have h2 : ∫⁻ _ in Ioo 0 (2 * Real.pi), (1 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (2 * Real.pi) := by
    simp [Real.volume_Ioo]
  have h3 : (∫⁻ α in Ioo 0 (2 * Real.pi), g α ^ (2 : ℝ)) =
      ∫⁻ α in Ioo 0 (2 * Real.pi), g α ^ 2 := by
    congr 1; ext α; simp
  rw [show (g * fun _ ↦ (1 : ℝ≥0∞)) = g by ext α; simp, h2, h3] at hcs
  have hpow : (∫⁻ α in Ioo 0 (2 * Real.pi), g α) ^ (2 : ℝ) ≤
      ((∫⁻ α in Ioo 0 (2 * Real.pi), g α ^ 2) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 * Real.pi) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow hcs (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  simpa [ENNReal.rpow_two, mul_comm] using hpow

/-- Fiberwise `L²` change-of-variables bound along a single ray `α` with `angularTrig α ≠ 0`. -/
private lemma lintegral_abs_mul_sq_ballFiberIntegrand_ray_le {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 20) (F : ℝ × ℝ → ℝ≥0∞) {α : ℝ} (hα : angularTrig α ≠ 0) :
    ∫⁻ v, ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2 ≤
      ENNReal.ofReal (101 / 200) *
        ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
  have hfib_meas : MeasurableSet (fiberInterval ε α) := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · rw [fiberInterval_of_neg hneg]; exact measurableSet_Ioo
    · rw [fiberInterval_of_pos hpos]; exact measurableSet_Ioo
  have hsplit : ∫⁻ v, ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2 =
      ∫⁻ v in fiberInterval ε α,
        ENNReal.ofReal |v| *
          (F (radialInv ε α v, α) *
            ENNReal.ofReal (radialInv ε α v /
              |deriv (fun t ↦ weightC4SubOne t α) (radialInv ε α v)|)) ^ 2 := by
    have hind : (fun v ↦ ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2) =
        (fiberInterval ε α).indicator fun v ↦
          ENNReal.ofReal |v| *
            (F (radialInv ε α v, α) *
              ENNReal.ofReal (radialInv ε α v /
                |deriv (fun t ↦ weightC4SubOne t α) (radialInv ε α v)|)) ^ 2 := by
      ext v
      classical
      by_cases hv : v ∈ fiberInterval ε α
      · simp [hv, ballFiberIntegrand_def]
      · simp [hv, ballFiberIntegrand_def]
    rw [hind, lintegral_indicator hfib_meas]
  rw [hsplit, lintegral_fiberInterval_eq hε0 hε hα]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  have hinv := radialInv_weightC4SubOne hε hα (Ioo_subset_Icc_self hs)
  have hd_pos : 0 < |deriv (fun t ↦ weightC4SubOne t α) s| := by
    rw [abs_pos]
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact (deriv_weightC4SubOne_neg hs.1 (hs.2.le.trans hε) hneg).ne
    · exact (deriv_weightC4SubOne_pos hs.1 (hs.2.le.trans hε) hpos).ne'
  have hinv_den := abs_deriv_weightC4SubOne_eq hs.1 (hs.2.le.trans hε) α
  have hw_ne : weightC4SubOne s α ≠ 0 := by
    rw [weightC4SubOne_eq, ← angularTrig_def]
    have h1 := one_add_psiTaylor_pos hs.1.le (hs.2.le.trans hε) α
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs.1.ne') hα) h1.ne'
  have h2pos := two_add_pos hs.1.le (hs.2.le.trans hε) α
  have h2le := inv_two_add_le hs.1.le (hs.2.le.trans hε) α
  have hfac_eq :
      |deriv (fun t ↦ weightC4SubOne t α) s| *
        (|weightC4SubOne s α| * (s / |deriv (fun t ↦ weightC4SubOne t α) s|) ^ 2) =
      s ^ 3 * (2 + s * deriv (fun t ↦ psiTaylor t α) s / (1 + psiTaylor s α))⁻¹ := by
    rw [div_pow, hinv_den]
    field_simp [hd_pos.ne', h2pos.ne', abs_ne_zero.mpr hw_ne, hs.1.ne']
  have hle_real :
      |deriv (fun t ↦ weightC4SubOne t α) s| *
        (|weightC4SubOne s α| * (s / |deriv (fun t ↦ weightC4SubOne t α) s|) ^ 2) ≤
      (101 / 200) * s ^ 3 := by
    rw [hfac_eq, mul_comm (101 / 200 : ℝ)]
    exact mul_le_mul_of_nonneg_left h2le (pow_nonneg hs.1.le 3)
  have hr_nonneg : 0 ≤ s / |deriv (fun t ↦ weightC4SubOne t α) s| :=
    div_nonneg hs.1.le hd_pos.le
  rw [hinv, mul_pow, ← ENNReal.ofReal_pow hr_nonneg 2]
  have h1 :
      ENNReal.ofReal |deriv (fun t ↦ weightC4SubOne t α) s| *
        (ENNReal.ofReal |weightC4SubOne s α| *
          (F (s, α) ^ 2 * ENNReal.ofReal ((s / |deriv (fun t ↦ weightC4SubOne t α) s|) ^ 2))) =
      F (s, α) ^ 2 * ENNReal.ofReal (|deriv (fun t ↦ weightC4SubOne t α) s| *
        (|weightC4SubOne s α| * (s / |deriv (fun t ↦ weightC4SubOne t α) s|) ^ 2)) := by
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (by positivity)]
    rw [mul_left_comm (F (s, α) ^ 2), mul_left_comm (ENNReal.ofReal |weightC4SubOne s α|),
      mul_left_comm (F (s, α) ^ 2)]
  rw [h1]
  calc F (s, α) ^ 2 * ENNReal.ofReal (|deriv (fun t ↦ weightC4SubOne t α) s| *
          (|weightC4SubOne s α| * (s / |deriv (fun t ↦ weightC4SubOne t α) s|) ^ 2))
      ≤ F (s, α) ^ 2 * ENNReal.ofReal ((101 / 200) * s ^ 3) := by
        gcongr
    _ = ENNReal.ofReal (101 / 200) * (F (s, α) ^ 2 * ENNReal.ofReal (s ^ 3)) := by
        rw [ENNReal.ofReal_mul (by norm_num), mul_left_comm (F (s, α) ^ 2)]

/-- Tonelli step in `lintegral_abs_mul_sq_ballFiberDensity_le`: integrates the Cauchy–Schwarz bound
over `v` and swaps `∫⁻ v` with `∫⁻ α`. -/
private lemma lintegral_abs_mul_sq_ballFiberDensity_swap {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, ENNReal.ofReal |v| * (ballFiberDensity ε F v) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ v,
          ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2 := by
  have hm_fib := measurable_ballFiberIntegrand hε0 hε hF
  have hm_ray (v : ℝ) :
      Measurable (Function.uncurry (ballFiberIntegrand ε F) ∘ (fun α ↦ (v, α))) :=
    hm_fib.comp (measurable_const.prodMk measurable_id)
  have hcs_v : ∀ v, (ballFiberDensity ε F v) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in Ioo 0 (2 * Real.pi), (ballFiberIntegrand ε F v α) ^ 2 := fun v ↦
    sq_setLIntegral_Ioo_two_pi_le (hm_ray v)
  have h1 : ∫⁻ v, ENNReal.ofReal |v| * (ballFiberDensity ε F v) ^ 2 ≤
      ∫⁻ v, ENNReal.ofReal |v| * (ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in Ioo 0 (2 * Real.pi), (ballFiberIntegrand ε F v α) ^ 2) :=
    lintegral_mono fun v ↦ mul_le_mul' le_rfl (hcs_v v)
  have h2 : ∀ v, ENNReal.ofReal |v| * (ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in Ioo 0 (2 * Real.pi), (ballFiberIntegrand ε F v α) ^ 2) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2 := fun v ↦ by
    have hm_v : Measurable (fun α ↦ (ballFiberIntegrand ε F v α) ^ 2) := (hm_ray v).pow_const 2
    rw [lintegral_const_mul (ENNReal.ofReal |v|) hm_v, mul_left_comm]
  have h3 : ∫⁻ v, ENNReal.ofReal |v| * (ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in Ioo 0 (2 * Real.pi), (ballFiberIntegrand ε F v α) ^ 2) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ v, ∫⁻ α in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2 := by
    have h2' : (fun v ↦ ENNReal.ofReal |v| * (ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ α in Ioo 0 (2 * Real.pi), (ballFiberIntegrand ε F v α) ^ 2)) =
        fun v ↦ ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ α in Ioo 0 (2 * Real.pi),
            ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2 := funext h2
    rw [h2']
    exact lintegral_const_mul' (ENNReal.ofReal (2 * Real.pi)) _ ENNReal.ofReal_ne_top
  have hm_sq_prod : Measurable (Function.uncurry fun v α ↦
      ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_fst)).mul
      (hm_fib.pow_const 2)
  have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioo 0 (2 * Real.pi)))
    hm_sq_prod.aemeasurable
  exact h1.trans_eq (h3.trans (congrArg (ENNReal.ofReal (2 * Real.pi) * ·) hswap))

/-- Core `II_{44}` estimate (`\label{lem II est}` in `ℝ≥0∞`): for any measurable `F`,
`∫ |v| (μ_{1+v}(F))² dv ≤ (101 / 100) π ∫_{0}^{2π} ∫_{0}^{ε} F(s, α)² s³ ds dα`. -/
theorem lintegral_abs_mul_sq_ballFiberDensity_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, ENNReal.ofReal |v| * (ballFiberDensity ε F v) ^ 2 ≤
      ENNReal.ofReal ((101 / 100) * Real.pi) *
        ∫⁻ α in Ioo 0 (2 * Real.pi),
          ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
  have hstep1 := lintegral_abs_mul_sq_ballFiberDensity_swap hε0.le hε hF
  have hstep2 : ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ v,
        ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2 ≤
      ENNReal.ofReal (101 / 200) *
        ∫⁻ α in Ioo 0 (2 * Real.pi),
          ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
    have hconst_mul : ENNReal.ofReal (101 / 200) *
        ∫⁻ α in Ioo 0 (2 * Real.pi),
          ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) =
        ∫⁻ α in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (101 / 200) *
            ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    rw [hconst_mul]
    refine setLIntegral_mono_ae' measurableSet_Ioo ?_
    have hae : ∀ᵐ α ∂volume, α ∈ Ioo 0 (2 * Real.pi) → angularTrig α ≠ 0 := by
      have h1 := ae_angularTrig_ne_zero
      rwa [ae_restrict_iff' measurableSet_Ioo] at h1
    filter_upwards [hae] with α hα_mem hmem
    exact lintegral_abs_mul_sq_ballFiberIntegrand_ray_le hε0 hε F (hα_mem hmem)
  calc ∫⁻ v, ENNReal.ofReal |v| * (ballFiberDensity ε F v) ^ 2
      ≤ ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ v,
            ENNReal.ofReal |v| * (ballFiberIntegrand ε F v α) ^ 2 := hstep1
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal (101 / 200) *
            ∫⁻ α in Ioo 0 (2 * Real.pi),
              ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) :=
        mul_le_mul' le_rfl hstep2
    _ = ENNReal.ofReal ((101 / 100) * Real.pi) *
          ∫⁻ α in Ioo 0 (2 * Real.pi),
            ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- Cross-term `II_{ij}` estimate in `ℝ≥0∞` for arbitrary measurable
`F₁, F₂ : ℝ × ℝ → ℝ≥0∞`. -/
theorem lintegral_abs_mul_ballFiberDensity_mul_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {F₁ F₂ : ℝ × ℝ → ℝ≥0∞} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    ∫⁻ v, ENNReal.ofReal |v| * ballFiberDensity ε F₁ v * ballFiberDensity ε F₂ v ≤
      ENNReal.ofReal ((101 / 100) * Real.pi) *
        ((∫⁻ α in Ioo 0 (2 * Real.pi),
            ∫⁻ s in Ioo 0 ε, (F₁ (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) ^ (1 / 2 : ℝ) *
         (∫⁻ α in Ioo 0 (2 * Real.pi),
            ∫⁻ s in Ioo 0 ε, (F₂ (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) ^ (1 / 2 : ℝ)) := by
  let w : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (Real.sqrt |v|)
  have hm_w : Measurable w :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp continuous_abs.measurable)
  have hm_d₁ : Measurable (ballFiberDensity ε F₁) := measurable_ballFiberDensity hε0.le hε hF₁
  have hm_d₂ : Measurable (ballFiberDensity ε F₂) := measurable_ballFiberDensity hε0.le hε hF₂
  have hm_g₁ : Measurable (fun v ↦ w v * ballFiberDensity ε F₁ v) := hm_w.mul hm_d₁
  have hm_g₂ : Measurable (fun v ↦ w v * ballFiberDensity ε F₂ v) := hm_w.mul hm_d₂
  have hprod : (fun v ↦ ENNReal.ofReal |v| * ballFiberDensity ε F₁ v * ballFiberDensity ε F₂ v) =
      (fun v ↦ (w v * ballFiberDensity ε F₁ v) * (w v * ballFiberDensity ε F₂ v)) := by
    ext v
    have hww : w v * w v = ENNReal.ofReal |v| := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (abs_nonneg _)]
    calc ENNReal.ofReal |v| * ballFiberDensity ε F₁ v * ballFiberDensity ε F₂ v
        = (w v * w v) * ballFiberDensity ε F₁ v * ballFiberDensity ε F₂ v := by rw [hww]
      _ = _ := by ring
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hm_g₁.aemeasurable hm_g₂.aemeasurable
  rw [show ((fun v ↦ w v * ballFiberDensity ε F₁ v) *
        (fun v ↦ w v * ballFiberDensity ε F₂ v)) =
      fun v ↦ ENNReal.ofReal |v| * ballFiberDensity ε F₁ v * ballFiberDensity ε F₂ v by
    exact hprod.symm] at hcs
  have hsq_eq (F : ℝ × ℝ → ℝ≥0∞) :
      ∫⁻ v, (w v * ballFiberDensity ε F v) ^ (2 : ℝ) =
        ∫⁻ v, ENNReal.ofReal |v| * (ballFiberDensity ε F v) ^ 2 := by
    congr 1; ext v
    rw [ENNReal.rpow_two, mul_pow,
      show w v ^ 2 = ENNReal.ofReal |v| by
        rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (abs_nonneg _)]]
  rw [hsq_eq F₁, hsq_eq F₂] at hcs
  let C : ℝ≥0∞ := ENNReal.ofReal ((101 / 100) * Real.pi)
  have hpow : ∀ F : ℝ × ℝ → ℝ≥0∞, Measurable F →
      (∫⁻ v, ENNReal.ofReal |v| * (ballFiberDensity ε F v) ^ 2) ^ (1 / 2 : ℝ) ≤
        C ^ (1 / 2 : ℝ) *
          (∫⁻ α in Ioo 0 (2 * Real.pi),
            ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) ^ (1 / 2 : ℝ) := by
    intro F hF
    calc _ ≤ (C * ∫⁻ α in Ioo 0 (2 * Real.pi),
              ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (lintegral_abs_mul_sq_ballFiberDensity_le hε0 hε hF) (by norm_num)
      _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hCC : C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) = C := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  let I₁ : ℝ≥0∞ :=
    (∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε, (F₁ (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) ^
      (1 / 2 : ℝ)
  let I₂ : ℝ≥0∞ :=
    (∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε, (F₂ (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) ^
      (1 / 2 : ℝ)
  calc ∫⁻ v, ENNReal.ofReal |v| * ballFiberDensity ε F₁ v * ballFiberDensity ε F₂ v
      ≤ (∫⁻ v, ENNReal.ofReal |v| * (ballFiberDensity ε F₁ v) ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ v, ENNReal.ofReal |v| * (ballFiberDensity ε F₂ v) ^ 2) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (C ^ (1 / 2 : ℝ) * I₁) * (C ^ (1 / 2 : ℝ) * I₂) :=
        mul_le_mul' (hpow F₁ hF₁) (hpow F₂ hF₂)
    _ = C * (I₁ * I₂) := by rw [mul_mul_mul_comm, hCC]

/-- Lebesgue integral over `Ioo 0 T` of a `T`-periodic function `g : ℝ → ℝ≥0∞` is invariant
under translating the argument by any `δ`. -/
private lemma setLIntegral_Ioo_add_eq_of_periodic {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ≥0∞} (hper : ∀ x, g (x + T) = g x) (δ : ℝ) :
    ∫⁻ α in Ioo 0 T, g (α + δ) = ∫⁻ α in Ioo 0 T, g α := by
  have : Fact (0 < T) := ⟨hT⟩
  have hper' : Function.Periodic g T := hper
  let G : AddCircle T → ℝ≥0∞ := hper'.lift
  have hG : ∀ x : ℝ, G (x : AddCircle T) = g x := hper'.lift_coe
  have h1 : (fun α : ℝ ↦ g (α + δ)) =
      fun α : ℝ ↦ G ((α : AddCircle T) + (δ : AddCircle T)) := by
    ext α; rw [← QuotientAddGroup.mk_add, hG]
  rw [h1, restrict_Ioo_eq_restrict_Ioc]
  have hA := AddCircle.lintegral_preimage T 0 (fun b : AddCircle T ↦ G (b + (δ : AddCircle T)))
  have hB := AddCircle.lintegral_preimage T 0 G
  simp only [zero_add, hG] at hA hB
  rw [hA, lintegral_add_right_eq_self G (δ : AddCircle T), ← hB]

/-- Translation invariance of the polar `L²(s³ ds dα)` norm for `2π`-periodic `F`. -/
theorem lintegral_polar_sq_shift {ε : ℝ} {F : ℝ × ℝ → ℝ≥0∞}
    (hper : ∀ s α, F (s, α + 2 * Real.pi) = F (s, α)) (δ : ℝ) :
    ∫⁻ α in Ioo 0 (2 * Real.pi),
      ∫⁻ s in Ioo 0 ε, (F (s, α + δ)) ^ 2 * ENNReal.ofReal (s ^ 3) =
    ∫⁻ α in Ioo 0 (2 * Real.pi),
      ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
  let g : ℝ → ℝ≥0∞ := fun α ↦ ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)
  have hg_per : ∀ α, g (α + 2 * Real.pi) = g α := fun α ↦ by
    dsimp [g]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [hper]
  exact setLIntegral_Ioo_add_eq_of_periodic Real.two_pi_pos hg_per δ

/-- General `II_{ij}` estimate for `2π`-periodic angular shifts `F (s, α + δ₁)` and
`F (s, α + δ₂)`. -/
theorem lintegral_abs_mul_ballFiberDensity_shift_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hper : ∀ s α, F (s, α + 2 * Real.pi) = F (s, α)) (δ₁ δ₂ : ℝ) :
    ∫⁻ v, ENNReal.ofReal |v| *
        ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₁)) v *
        ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₂)) v ≤
      ENNReal.ofReal ((101 / 100) * Real.pi) *
        ∫⁻ α in Ioo 0 (2 * Real.pi),
          ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
  have hm₁ : Measurable (fun p : ℝ × ℝ ↦ F (p.1, p.2 + δ₁)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add_const δ₁))
  have hm₂ : Measurable (fun p : ℝ × ℝ ↦ F (p.1, p.2 + δ₂)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add_const δ₂))
  have hmain := lintegral_abs_mul_ballFiberDensity_mul_le hε0 hε hm₁ hm₂
  rw [lintegral_polar_sq_shift hper δ₁, lintegral_polar_sq_shift hper δ₂] at hmain
  have hhalf :
      (∫⁻ α in Ioo 0 (2 * Real.pi),
          ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) ^ (1 / 2 : ℝ) *
        (∫⁻ α in Ioo 0 (2 * Real.pi),
          ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) ^ (1 / 2 : ℝ) =
      ∫⁻ α in Ioo 0 (2 * Real.pi),
        ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  rwa [hhalf] at hmain

/-- Real-valued Bochner integral formulation of the `II_{ij}` estimate when the polar `L²(s³)`
integral is finite. -/
theorem integral_abs_mul_ballFiberDensity_shift_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hper : ∀ s α, F (s, α + 2 * Real.pi) = F (s, α)) (δ₁ δ₂ : ℝ)
    (hfin : ∫⁻ α in Ioo 0 (2 * Real.pi),
      ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) < ⊤) :
    ∫ v, |v| *
        (ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₁)) v).toReal *
        (ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₂)) v).toReal ≤
      (101 / 100) * Real.pi *
        (∫⁻ α in Ioo 0 (2 * Real.pi),
          ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)).toReal := by
  have hm₁ : Measurable (fun p : ℝ × ℝ ↦ F (p.1, p.2 + δ₁)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add_const δ₁))
  have hm₂ : Measurable (fun p : ℝ × ℝ ↦ F (p.1, p.2 + δ₂)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add_const δ₂))
  have hle := lintegral_abs_mul_ballFiberDensity_shift_le hε0 hε hF hper δ₁ δ₂
  have hrhs_lt : ENNReal.ofReal ((101 / 100) * Real.pi) *
      ∫⁻ α in Ioo 0 (2 * Real.pi),
        ∫⁻ s in Ioo 0 ε, (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hlhs_lt : ∫⁻ v, ENNReal.ofReal |v| *
      ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₁)) v *
      ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₂)) v < ⊤ :=
    hle.trans_lt hrhs_lt
  let G : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal |v| *
    ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₁)) v *
    ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₂)) v
  have hG_meas : Measurable G :=
    ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).mul
      (measurable_ballFiberDensity hε0.le hε hm₁)).mul
      (measurable_ballFiberDensity hε0.le hε hm₂)
  have hG_ae_lt : ∀ᵐ v ∂volume, G v < ⊤ := ae_lt_top hG_meas hlhs_lt.ne
  have hG_toReal_eq : (fun v ↦ (G v).toReal) =
      fun v ↦ |v| *
        (ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₁)) v).toReal *
        (ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₂)) v).toReal := by
    ext v
    simp [G, ENNReal.toReal_mul, abs_nonneg]
  have hint_eq : ∫ v, |v| *
        (ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₁)) v).toReal *
        (ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₂)) v).toReal =
      (∫⁻ v, G v).toReal := by
    rw [← hG_toReal_eq]
    exact integral_toReal hG_meas.aemeasurable hG_ae_lt
  rw [hint_eq]
  have htoReal := ENNReal.toReal_mono hrhs_lt.ne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

end Papers.arxiv_2304_02345
