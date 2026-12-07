module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Notes on Finite Element Discretization for a Model Convection-Diffusion Problem",
   arXiv:2302.07809, https://arxiv.org/abs/2302.07809. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07809.Defs

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Appendix 7.1: Green's Function Representation and Stability Estimates (`arXiv:2302.07809v1`)

Explicit Green's function `G(x, s)` for the 1D convection-diffusion problem `-ε u'' + u' = f` on
`(0, 1)` with `u(0) = u(1) = 0`, unit-forcing solution `u_1`, uniform bound `G_∞ < 1`, exact
equivalence with both the classical formulation (`IsClassicalSolution1D`) and the weak
`H_0^1(0, 1)` variational formulation (`IsVariational1D`), and the sharp stability bounds of
Theorem 7.1, Theorem 7.2, and Corollary 7.3.

## Main declarations (`namespace Papers.«arxiv-2302.07809»`)

* Green's function & bounds (`\eqref{eq:GreensFnc}`, `\eqref{eq:bounds4G}`):
  `greensFun`, `greenSolution`, `greenUnitSolution`, `gInf`,
  `greenSolution_one_eq_greenUnitSolution`, `monotoneOn_greensFun_left`,
  `antitoneOn_greensFun_right`, `greensFun_nonneg`, `greensFun_le_diag`,
  `greensFun_diag_le_gInf`, `gInf_lt_one`, `zero_le_greenUnitSolution`
* Exact differentiation & PDE equivalence:
  `greenSolution_eq_factored`, `greenSolutionDeriv`, `hasDerivAt_greenSolution`,
  `hasDerivAt_greenSolutionDeriv`, `isClassicalSolution1D_greenSolution`,
  `eqOn_Icc_of_isClassicalSolution1D`, `h01Rep_eq_greenSolution_of_isVariational1D`,
  `isVariational1D_of_isClassicalSolution1D`
* Stability bounds (`Theorem 7.1`, `Theorem 7.2`, `Corollary 7.3`):
  `fSupNorm`, `abs_le_fSupNorm_mul_greenUnitSolution_of_isClassicalSolution1D`,
  `between_mul_greenUnitSolution_of_isClassicalSolution1D`,
  `supNorm_le_gInf_mul_l1_le_l2_of_isClassicalSolution1D`,
  `h01Rep_abs_le_eLpNorm_top_mul_greenUnitSolution`,
  `h01Rep_supNorm_le_gInf_mul_l1_le_l2`,
  `upBound_greenSolution`, `upBound_classical`,
  `secondDerivBound_greenSolution`, `secondDerivBound_classical`

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809v1`):
* Appendix Subsection 7.1 (`\eqref{eq:GreensFnc}`–`\eqref{eq:upp}`, lines 1295–1399)
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

local instance instIsFiniteMeasureIoo01Green :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

local instance instIsFiniteMeasureOpensIoo01Green :
    IsFiniteMeasure (volume.restrict
      ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma intervalIntegral_eq_of_ae_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegral_mono_ae_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ s ∂volume.restrict (Ioo a b), f s ≤ g s) :
    ∫ s in a..b, f s ≤ ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hg) h

private lemma hasDerivAt_div_eps (ε x : ℝ) :
    HasDerivAt (fun t ↦ t / ε) (1 / ε) x := by simpa using (hasDerivAt_id x).div_const ε

private lemma hasDerivAt_neg_div_eps (ε x : ℝ) :
    HasDerivAt (fun t ↦ -t / ε) (-1 / ε) x := by
  simpa using (hasDerivAt_id x).neg.div_const ε

private lemma hasDerivAt_one_sub_div_eps (ε x : ℝ) :
    HasDerivAt (fun t ↦ (1 - t) / ε) (-1 / ε) x := by
  simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).div_const ε

private lemma unitIntervalL2_intervalIntegrable (f : UnitIntervalL2) :
    IntervalIntegrable (f : ℝ → ℝ) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    ((Lp.memLp f).integrable one_le_two)

/-! ### 1. Green's Function, `u_1`, `G_∞`, and Bounds -/

/-- Green's function `G(x, s)` (`\eqref{eq:GreensFnc}`) for `-ε u'' + u' = f` on `(0, 1)` with
homogeneous Dirichlet boundary conditions `u(0) = u(1) = 0`. -/
def greensFun (ε x s : ℝ) : ℝ :=
  (Real.exp (1 / ε) - 1)⁻¹ *
    if s < x then (Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-s / ε))
    else (Real.exp (x / ε) - 1) * (Real.exp ((1 - s) / ε) - 1)

/-- Unfolding identity for `greensFun`. -/
theorem greensFun_def (ε x s : ℝ) :
    greensFun ε x s =
      (Real.exp (1 / ε) - 1)⁻¹ *
        if s < x then (Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-s / ε))
        else (Real.exp (x / ε) - 1) * (Real.exp ((1 - s) / ε) - 1) := by rfl

/-- Left branch `s < x` of `greensFun`. -/
theorem greensFun_of_lt {ε x s : ℝ} (h : s < x) :
    greensFun ε x s =
      (Real.exp (1 / ε) - 1)⁻¹ *
        ((Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-s / ε))) := by
  rw [greensFun_def, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]

/-- Right branch `x ≤ s` of `greensFun`. -/
theorem greensFun_of_le {ε x s : ℝ} (h : x ≤ s) :
    greensFun ε x s =
      (Real.exp (1 / ε) - 1)⁻¹ *
        ((Real.exp (x / ε) - 1) * (Real.exp ((1 - s) / ε) - 1)) := by
  rw [greensFun_def, ite_eq_right_iff.mpr (fun hl ↦ (not_lt_of_ge h hl).elim)]

private lemma exp_neg_div_eq (ε x : ℝ) : Real.exp (-x / ε) = (Real.exp (x / ε))⁻¹ := by
  rw [show -x / ε = -(x / ε) by ring, Real.exp_neg]

private lemma exp_one_sub_div_eq (ε x : ℝ) :
    Real.exp ((1 - x) / ε) = Real.exp (1 / ε) * (Real.exp (x / ε))⁻¹ := by
  rw [show (1 - x) / ε = 1 / ε - x / ε by ring, Real.exp_sub, div_eq_mul_inv]

private lemma greensFun_branch_eq_at_diag (ε x : ℝ) :
    (Real.exp (1 / ε) - 1)⁻¹ *
      ((Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-x / ε))) =
    (Real.exp (1 / ε) - 1)⁻¹ *
      ((Real.exp (x / ε) - 1) * (Real.exp ((1 - x) / ε) - 1)) := by
  congr 1
  rw [exp_neg_div_eq, exp_one_sub_div_eq]
  field_simp [Real.exp_ne_zero (x / ε)]

/-- Extended left-branch formula `s ≤ x` for `greensFun` (the branches coincide at `s = x`). -/
theorem greensFun_of_le_left {ε x s : ℝ} (h : s ≤ x) :
    greensFun ε x s =
      (Real.exp (1 / ε) - 1)⁻¹ *
        ((Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-s / ε))) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [greensFun_of_le le_rfl, greensFun_branch_eq_at_diag]
  · exact greensFun_of_lt hlt

/-- Diagonal evaluation `G(x, x)` matching the middle expression of `\eqref{eq:bounds4G}`. -/
theorem greensFun_self (ε x : ℝ) :
    greensFun ε x x =
      (Real.exp (1 / ε) - 1)⁻¹ *
        ((Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-x / ε))) :=
  greensFun_of_le_left le_rfl

/-- Continuity of `s ↦ greensFun ε x s` on `ℝ`. -/
theorem continuous_greensFun (ε x : ℝ) : Continuous (greensFun ε x) := by
  have h1 : Continuous (fun s ↦ (Real.exp (1 / ε) - 1)⁻¹ *
      ((Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-s / ε)))) := by fun_prop
  have h2 : Continuous (fun s ↦ (Real.exp (1 / ε) - 1)⁻¹ *
      ((Real.exp (x / ε) - 1) * (Real.exp ((1 - s) / ε) - 1))) := by fun_prop
  have hcont := Continuous.if_le h1 h2 continuous_id continuous_const fun s hs ↦ by
    change s = x at hs; rw [hs]; exact greensFun_branch_eq_at_diag ε x
  refine hcont.congr fun s ↦ ?_
  dsimp only [id]
  by_cases hs : s ≤ x
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hs).elim), greensFun_of_le_left hs]
  · rw [ite_eq_right_iff.mpr (fun hl ↦ (hs hl).elim), greensFun_of_le (le_of_not_ge hs)]

/-- Boundary vanishing `G(0, s) = 0` for `0 ≤ s`. -/
@[simp]
theorem greensFun_zero_left {ε s : ℝ} (hs : 0 ≤ s) : greensFun ε 0 s = 0 := by
  rw [greensFun_of_le hs, zero_div, Real.exp_zero, sub_self, zero_mul, mul_zero]

/-- Boundary vanishing `G(1, s) = 0` for `s ≤ 1`. -/
@[simp]
theorem greensFun_one_left {ε s : ℝ} (hs : s ≤ 1) : greensFun ε 1 s = 0 := by
  rw [greensFun_of_le_left hs, sub_self, zero_mul, mul_zero]

/-- Boundary vanishing `G(x, 0) = 0` for `0 ≤ x`. -/
@[simp]
theorem greensFun_right_zero {ε x : ℝ} (hx : 0 ≤ x) : greensFun ε x 0 = 0 := by
  rw [greensFun_of_le_left hx, neg_zero, zero_div, Real.exp_zero, sub_self, mul_zero, mul_zero]

/-- Boundary vanishing `G(x, 1) = 0` for `x ≤ 1`. -/
@[simp]
theorem greensFun_right_one {ε x : ℝ} (hx : x ≤ 1) : greensFun ε x 1 = 0 := by
  rw [greensFun_of_le hx, sub_self, zero_div, Real.exp_zero, sub_self, mul_zero, mul_zero]

/-- Green's function integral representation `u(x) = ∫_0^1 G(x, s) f(s) ds`
(`\eqref{eq:GreensFnc}`). -/
def greenSolution (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, greensFun ε x s * f s

/-- Unfolding identity for `greenSolution`. -/
theorem greenSolution_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    greenSolution ε f x = ∫ s in (0 : ℝ)..1, greensFun ε x s * f s := by rfl

/-- Left boundary value `greenSolution ε f 0 = 0`. -/
@[simp]
theorem greenSolution_zero (ε : ℝ) (f : ℝ → ℝ) : greenSolution ε f 0 = 0 := by
  rw [greenSolution_def]
  trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; rw [greensFun_zero_left hs.1, zero_mul]
  · exact intervalIntegral.integral_zero

/-- Right boundary value `greenSolution ε f 1 = 0`. -/
@[simp]
theorem greenSolution_one (ε : ℝ) (f : ℝ → ℝ) : greenSolution ε f 1 = 0 := by
  rw [greenSolution_def]
  trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; rw [greensFun_one_left hs.2, zero_mul]
  · exact intervalIntegral.integral_zero

/-- Solution `u_1(x) = x - (e^{x/ε} - 1) / (e^{1/ε} - 1)` corresponding to `f = 1`. -/
def greenUnitSolution (ε x : ℝ) : ℝ :=
  x - (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1)

/-- Unfolding identity for `greenUnitSolution`. -/
theorem greenUnitSolution_def (ε x : ℝ) :
    greenUnitSolution ε x = x - (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) := by rfl

/-- Uniform upper bound `G_∞(ε) = (e^{1/(2ε)} - 1) / (e^{1/(2ε)} + 1)`
(`\eqref{eq:bounds4G}`). -/
def gInf (ε : ℝ) : ℝ :=
  (Real.exp (1 / (2 * ε)) - 1) / (Real.exp (1 / (2 * ε)) + 1)

/-- Unfolding identity for `gInf`. -/
theorem gInf_def (ε : ℝ) :
    gInf ε = (Real.exp (1 / (2 * ε)) - 1) / (Real.exp (1 / (2 * ε)) + 1) := by rfl

private lemma exp_one_div_sub_one_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.exp (1 / ε) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos one_pos hε))

/-- Exact integration of the Green's function: `∫_0^1 G(x, s) ds = u_1(x)` for `x ∈ [0, 1]`. -/
theorem greenSolution_one_eq_greenUnitSolution {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, greensFun ε x s) = greenUnitSolution ε x := by
  have hden : Real.exp (1 / ε) - 1 ≠ 0 := (exp_one_div_sub_one_pos hε).ne'
  have hcont := continuous_greensFun ε x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)]
  have hleft : EqOn (greensFun ε x) (fun s ↦ (Real.exp (1 / ε) - 1)⁻¹ *
      ((Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-s / ε)))) (uIcc (0 : ℝ) x) :=
    fun s hs ↦ greensFun_of_le_left ((uIcc_of_le hx.1 ▸ hs).2)
  have hright : EqOn (greensFun ε x) (fun s ↦ (Real.exp (1 / ε) - 1)⁻¹ *
      ((Real.exp (x / ε) - 1) * (Real.exp ((1 - s) / ε) - 1))) (uIcc x (1 : ℝ)) :=
    fun s hs ↦ greensFun_of_le ((uIcc_of_le hx.2 ▸ hs).1)
  rw [intervalIntegral.integral_congr hleft, intervalIntegral.integral_congr hright,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hI1 : ∫ s in (0 : ℝ)..x, (1 - Real.exp (-s / ε)) = x + ε * Real.exp (-x / ε) - ε := by
    have hprim : ∀ s ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t ↦ t + ε * Real.exp (-t / ε)) (1 - Real.exp (-s / ε)) s := fun s _ ↦ by
      refine ((hasDerivAt_id s).add
        ((hasDerivAt_neg_div_eps ε s).exp.const_mul ε)).congr_deriv ?_
      field_simp [hε.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun s ↦ 1 - Real.exp (-s / ε)).intervalIntegrable 0 x)]
    simp [neg_zero, zero_div, Real.exp_zero]
  have hI2 : ∫ s in x..(1 : ℝ), (Real.exp ((1 - s) / ε) - 1) =
      x - 1 + ε * Real.exp ((1 - x) / ε) - ε := by
    have hprim : ∀ s ∈ uIcc x (1 : ℝ),
        HasDerivAt (fun t ↦ -ε * Real.exp ((1 - t) / ε) - t)
          (Real.exp ((1 - s) / ε) - 1) s := fun s _ ↦ by
      refine (((hasDerivAt_one_sub_div_eps ε s).exp.const_mul (-ε)).sub
        (hasDerivAt_id s)).congr_deriv ?_
      field_simp [hε.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun s ↦ Real.exp ((1 - s) / ε) - 1).intervalIntegrable x 1)]
    simp [sub_self, zero_div, Real.exp_zero]; ring
  rw [hI1, hI2, greenUnitSolution_def, exp_neg_div_eq, exp_one_sub_div_eq]
  field_simp [hden, Real.exp_ne_zero (x / ε)]
  ring

/-- Constant forcing `f = 1` produces `greenUnitSolution ε x` on `[0, 1]`. -/
theorem greenSolution_const_one {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    greenSolution ε (fun _ ↦ 1) x = greenUnitSolution ε x := by
  simpa [greenSolution_def, mul_one] using greenSolution_one_eq_greenUnitSolution hε hx

/-- Monotonicity of `s ↦ G(x, s)` on `(-∞, x]` (and hence `[0, x]`) for `x ≤ 1`. -/
theorem monotoneOn_greensFun_left {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ≤ 1) :
    MonotoneOn (greensFun ε x) (Iic x) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [greensFun_of_le_left hs₁, greensFun_of_le_left hs₂]
  have hden : 0 ≤ (Real.exp (1 / ε) - 1)⁻¹ :=
    inv_nonneg.mpr (exp_one_div_sub_one_pos hε).le
  have hfac : 0 ≤ Real.exp (1 / ε) - Real.exp (x / ε) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx hε.le))
  have hexp : Real.exp (-s₂ / ε) ≤ Real.exp (-s₁ / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hle) hε.le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1) hfac) hden

/-- Antitonicity of `s ↦ G(x, s)` on `[x, ∞)` (and hence `[x, 1]`) for `0 ≤ x`. -/
theorem antitoneOn_greensFun_right {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 0 ≤ x) :
    AntitoneOn (greensFun ε x) (Ici x) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [greensFun_of_le hs₁, greensFun_of_le hs₂]
  have hden : 0 ≤ (Real.exp (1 / ε) - 1)⁻¹ :=
    inv_nonneg.mpr (exp_one_div_sub_one_pos hε).le
  have hfac : 0 ≤ Real.exp (x / ε) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (div_nonneg hx hε.le))
  have hexp : Real.exp ((1 - s₂) / ε) ≤ Real.exp ((1 - s₁) / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub_left hle 1) hε.le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) hfac) hden

/-- Nonnegativity `0 ≤ G(x, s)` for `x, s ∈ [0, 1]` (`\eqref{eq:bounds4G}`). -/
theorem greensFun_nonneg {ε : ℝ} (hε : 0 < ε) {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ greensFun ε x s := by
  have hden : 0 ≤ (Real.exp (1 / ε) - 1)⁻¹ :=
    inv_nonneg.mpr (exp_one_div_sub_one_pos hε).le
  by_cases hsx : s ≤ x
  · rw [greensFun_of_le_left hsx]
    have h1 : 0 ≤ Real.exp (1 / ε) - Real.exp (x / ε) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx.2 hε.le))
    have h2 : 0 ≤ 1 - Real.exp (-s / ε) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) hε.le))
    exact mul_nonneg hden (mul_nonneg h1 h2)
  · rw [greensFun_of_le (le_of_not_ge hsx)]
    have h1 : 0 ≤ Real.exp (x / ε) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg hx.1 hε.le))
    have h2 : 0 ≤ Real.exp ((1 - s) / ε) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hs.2) hε.le))
    exact mul_nonneg hden (mul_nonneg h1 h2)

/-- Diagonal upper bound `G(x, s) ≤ G(x, x)` for `x, s ∈ [0, 1]` (`\eqref{eq:bounds4G}`). -/
theorem greensFun_le_diag {ε : ℝ} (hε : 0 < ε) {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (_hs : s ∈ Icc (0 : ℝ) 1) : greensFun ε x s ≤ greensFun ε x x := by
  rcases le_total s x with hsx | hxs
  · exact monotoneOn_greensFun_left hε hx.2 hsx le_rfl hsx
  · exact antitoneOn_greensFun_right hε hx.1 le_rfl hxs hxs

private lemma greenDiag_alg {a t : ℝ} (ha1 : 1 < a) (ht0 : 0 < t) :
    (a - 1) / (a + 1) - (a * a - 1)⁻¹ * ((a * a - a * t) * (1 - (a * t)⁻¹)) =
      a * (t - 1) ^ 2 / (t * (a - 1) * (a + 1)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have h1 : a - 1 ≠ 0 := (sub_pos.mpr ha1).ne'
  have h2 : a + 1 ≠ 0 := by linarith
  rw [show a * a - 1 = (a - 1) * (a + 1) by ring]
  field_simp [h1, h2, ha0.ne', ht0.ne']
  ring

/-- Uniform diagonal bound `G(x, x) ≤ G_∞(ε)` (`\eqref{eq:bounds4G}`). -/
theorem greensFun_diag_le_gInf {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    greensFun ε x x ≤ gInf ε := by
  let a : ℝ := Real.exp (1 / (2 * ε))
  let t : ℝ := Real.exp ((x - 1 / 2) / ε)
  have ha1 : 1 < a := Real.one_lt_exp_iff.mpr (by positivity)
  have ht0 : 0 < t := Real.exp_pos _
  have ha_sq : Real.exp (1 / ε) = a * a := by
    dsimp only [a]; rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
  have hxt : Real.exp (x / ε) = a * t := by
    dsimp only [a, t]; rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
  have hx_neg : Real.exp (-x / ε) = (a * t)⁻¹ := by
    rw [exp_neg_div_eq, hxt]
  have hdiff : gInf ε - greensFun ε x x = a * (t - 1) ^ 2 / (t * (a - 1) * (a + 1)) := by
    rw [gInf_def, greensFun_self, ha_sq, hxt, hx_neg]
    exact greenDiag_alg ha1 ht0
  have h_a1 : 0 < a - 1 := sub_pos.mpr ha1
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hnn : 0 ≤ gInf ε - greensFun ε x x := by rw [hdiff]; positivity
  linarith

/-- Uniform pointwise bound `G(x, s) ≤ G_∞(ε)` for `x, s ∈ [0, 1]` (`\eqref{eq:bounds4G}`). -/
theorem greensFun_le_gInf {ε : ℝ} (hε : 0 < ε) {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : greensFun ε x s ≤ gInf ε :=
  (greensFun_le_diag hε hx hs).trans (greensFun_diag_le_gInf hε x)

/-- Positivity `0 < G_∞(ε)` for `0 < ε`. -/
theorem gInf_pos {ε : ℝ} (hε : 0 < ε) : 0 < gInf ε := by
  rw [gInf_def]
  have ha : 1 < Real.exp (1 / (2 * ε)) := Real.one_lt_exp_iff.mpr (by positivity)
  exact div_pos (sub_pos.mpr ha) (by linarith)

/-- Strict upper bound `G_∞(ε) < 1` (`\eqref{eq:bounds4G}`). -/
theorem gInf_lt_one (ε : ℝ) : gInf ε < 1 := by
  rw [gInf_def]
  have ha : 0 < Real.exp (1 / (2 * ε)) := Real.exp_pos _
  rw [div_lt_one (by linarith)]
  linarith

/-- Nonnegativity `0 ≤ u_1(x)` on `[0, 1]`. -/
theorem zero_le_greenUnitSolution {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ greenUnitSolution ε x := by
  rw [← greenSolution_one_eq_greenUnitSolution hε hx]
  exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ greensFun_nonneg hε hx hs

/-- Uniform upper bound `u_1(x) ≤ G_∞(ε)` on `[0, 1]`. -/
theorem greenUnitSolution_le_gInf {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    greenUnitSolution ε x ≤ gInf ε := by
  rw [← greenSolution_one_eq_greenUnitSolution hε hx]
  have hle := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_greensFun ε x).intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume))
    fun s hs ↦ greensFun_le_gInf hε hx hs
  simpa using hle

/-! ### 2. Factored Representation, Exact Derivatives, and PDE Equivalence -/

/-- Factoring the `x`-dependence out of the integrals in `greenSolution ε f x` for `x ∈ [0, 1]`.
-/
theorem greenSolution_eq_factored {ε : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    greenSolution ε f x =
      (Real.exp (1 / ε) - 1)⁻¹ *
        ((Real.exp (1 / ε) - Real.exp (x / ε)) *
            (∫ s in (0 : ℝ)..x, (1 - Real.exp (-s / ε)) * f s) +
          (Real.exp (x / ε) - 1) *
            (∫ s in x..(1 : ℝ), (Real.exp ((1 - s) / ε) - 1) * f s)) := by
  rw [greenSolution_def]
  have hfg : IntervalIntegrable (fun s ↦ greensFun ε x s * f s) volume 0 1 :=
    hf.continuousOn_mul (continuous_greensFun ε x).continuousOn
  have hx_uIcc : x ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hfg.mono_set (uIcc_subset_uIcc left_mem_uIcc hx_uIcc))
    (hfg.mono_set (uIcc_subset_uIcc hx_uIcc right_mem_uIcc))]
  have hc1 : EqOn (fun s ↦ greensFun ε x s * f s) (fun s ↦ (Real.exp (1 / ε) - 1)⁻¹ *
      (Real.exp (1 / ε) - Real.exp (x / ε)) * ((1 - Real.exp (-s / ε)) * f s)) (uIcc (0 : ℝ) x) :=
    fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs; dsimp only; rw [greensFun_of_le_left hs.2]; ring
  have hc2 : EqOn (fun s ↦ greensFun ε x s * f s) (fun s ↦ (Real.exp (1 / ε) - 1)⁻¹ *
      (Real.exp (x / ε) - 1) * ((Real.exp ((1 - s) / ε) - 1) * f s)) (uIcc x (1 : ℝ)) :=
    fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs; dsimp only; rw [greensFun_of_le hs.1]; ring
  rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Continuity of `greenSolution ε f` on `[0, 1]` for any `IntervalIntegrable f volume 0 1`. -/
theorem continuousOn_greenSolution {ε : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ContinuousOn (greenSolution ε f) (Icc (0 : ℝ) 1) := by
  let g₁ : ℝ → ℝ := fun s ↦ (1 - Real.exp (-s / ε)) * f s
  let g₂ : ℝ → ℝ := fun s ↦ (Real.exp ((1 - s) / ε) - 1) * f s
  have hg₁ : IntervalIntegrable g₁ volume 0 1 :=
    hf.continuousOn_mul (by fun_prop : Continuous fun s ↦ 1 - Real.exp (-s / ε)).continuousOn
  have hg₂ : IntervalIntegrable g₂ volume 0 1 :=
    hf.continuousOn_mul (by fun_prop : Continuous fun s ↦ Real.exp ((1 - s) / ε) - 1).continuousOn
  have hA : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, g₁ s) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hg₁ left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  have hB : ContinuousOn (fun x ↦ ∫ s in x..(1 : ℝ), g₂ s) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (a := (1 : ℝ)) hg₂ right_mem_uIcc
    rw [uIcc_of_le zero_le_one] at h
    exact h.neg.congr fun x _ ↦ intervalIntegral.integral_symm 1 x
  have hfact : ContinuousOn (fun x ↦ (Real.exp (1 / ε) - 1)⁻¹ *
      ((Real.exp (1 / ε) - Real.exp (x / ε)) * (∫ s in (0 : ℝ)..x, g₁ s) +
        (Real.exp (x / ε) - 1) * (∫ s in x..(1 : ℝ), g₂ s))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      ((((by fun_prop : Continuous fun x ↦ Real.exp (1 / ε) - Real.exp (x / ε)).continuousOn).mul
        hA).add
      (((by fun_prop : Continuous fun x ↦ Real.exp (x / ε) - 1).continuousOn).mul hB))
  exact hfact.congr fun x hx ↦ greenSolution_eq_factored hf hx

/-- Explicit first derivative formula for `greenSolution ε f`. -/
def greenSolutionDeriv (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp (x / ε) / (ε * (Real.exp (1 / ε) - 1))) *
    ((∫ s in (0 : ℝ)..x, Real.exp (-s / ε) * f s) +
      (∫ s in x..(1 : ℝ), Real.exp ((1 - s) / ε) * f s) -
      (∫ s in (0 : ℝ)..1, f s))

/-- Unfolding identity for `greenSolutionDeriv`. -/
theorem greenSolutionDeriv_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    greenSolutionDeriv ε f x =
      (Real.exp (x / ε) / (ε * (Real.exp (1 / ε) - 1))) *
        ((∫ s in (0 : ℝ)..x, Real.exp (-s / ε) * f s) +
          (∫ s in x..(1 : ℝ), Real.exp ((1 - s) / ε) * f s) -
          (∫ s in (0 : ℝ)..1, f s)) := by rfl

/-- Exact simplification of `greenSolutionDeriv` under compatibility `∫_0^1 f = 0`, matching the
identity in the proof of Theorem 7.2 (`\ref{th:upBound}`). -/
theorem greenSolutionDeriv_of_integral_eq_zero {ε : ℝ} {f : ℝ → ℝ}
    (hf0 : ∫ s in (0 : ℝ)..1, f s = 0) (x : ℝ) :
    greenSolutionDeriv ε f x =
      (Real.exp (x / ε) / (Real.exp (1 / ε) - 1)) *
        ((∫ s in (0 : ℝ)..x, (1 / ε) * Real.exp (-s / ε) * f s) +
          (∫ s in x..(1 : ℝ), (1 / ε) * Real.exp ((1 - s) / ε) * f s)) := by
  rw [greenSolutionDeriv_def, hf0, sub_zero]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, div_eq_mul_inv, mul_inv]
  ring

private def unitExt (f : ℝ → ℝ) (s : ℝ) : ℝ := f (max 0 (min 1 s))

private lemma continuous_unitExt {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Continuous (unitExt f) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma unitExt_eqOn (f : ℝ → ℝ) : EqOn (unitExt f) f (Icc (0 : ℝ) 1) :=
  fun s hs ↦ by dsimp only [unitExt]; rw [min_eq_right hs.2, max_eq_right hs.1]

private lemma integral_mul_unitExt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (w f : ℝ → ℝ) :
    ∫ s in a..b, w s * unitExt f s = ∫ s in a..b, w s * f s :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hab] at hs; rw [unitExt_eqOn f ⟨ha.trans hs.1, hs.2.trans hb⟩]

private def greenFactoredExt (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp (1 / ε) - 1)⁻¹ *
    ((Real.exp (1 / ε) - Real.exp (x / ε)) *
        (∫ s in (0 : ℝ)..x, (1 - Real.exp (-s / ε)) * unitExt f s) +
      (Real.exp (x / ε) - 1) *
        (∫ s in x..(1 : ℝ), (Real.exp ((1 - s) / ε) - 1) * unitExt f s))

private def greenDerivExt (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp (x / ε) / (ε * (Real.exp (1 / ε) - 1))) *
    ((∫ s in (0 : ℝ)..x, Real.exp (-s / ε) * unitExt f s) +
      (∫ s in x..(1 : ℝ), Real.exp ((1 - s) / ε) * unitExt f s) -
      (∫ s in (0 : ℝ)..1, unitExt f s))

private lemma greenFactoredExt_eq_greenSolution {ε : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    greenFactoredExt ε f x = greenSolution ε f x := by
  rw [greenSolution_eq_factored (hf.intervalIntegrable_of_Icc zero_le_one) hx, greenFactoredExt,
    integral_mul_unitExt le_rfl hx.2 hx.1, integral_mul_unitExt hx.1 le_rfl hx.2]

private lemma greenDerivExt_eq_greenSolutionDeriv {ε : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : greenDerivExt ε f x = greenSolutionDeriv ε f x := by
  rw [greenDerivExt, greenSolutionDeriv_def, integral_mul_unitExt le_rfl hx.2 hx.1,
    integral_mul_unitExt hx.1 le_rfl hx.2]
  have h3 : ∫ s in (0 : ℝ)..1, unitExt f s = ∫ s in (0 : ℝ)..1, f s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; rw [unitExt_eqOn f hs]
  rw [h3]

private lemma greenFactored_deriv_alg {ε e1 ex I1 I2 I0x Ix1 fx : ℝ}
    (hε : ε ≠ 0) (hden : e1 - 1 ≠ 0) (hex : ex ≠ 0) :
    (e1 - 1)⁻¹ * (-(ex * (1 / ε)) * (I0x - I1) + (e1 - ex) * ((1 - ex⁻¹) * fx) +
        (ex * (1 / ε) * (I2 - Ix1) + (ex - 1) * -((e1 * ex⁻¹ - 1) * fx))) =
      (ex / (ε * (e1 - 1))) * (I1 + I2 - (I0x + Ix1)) := by
  field_simp [hε, hden, hex]; ring

private lemma greenDeriv_deriv_alg {ε e1 ex S fx : ℝ}
    (hε : ε ≠ 0) (hden : e1 - 1 ≠ 0) (hex : ex ≠ 0) :
    (ex / (ε * (e1 - 1))) / ε * S +
        (ex / (ε * (e1 - 1))) * (ex⁻¹ * fx + -(e1 * ex⁻¹ * fx) - 0) =
      ((ex / (ε * (e1 - 1))) * S - fx) / ε := by
  field_simp [hε, hden, hex]; ring

private lemma hasDerivAt_greenFactoredExt {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (x : ℝ) :
    HasDerivAt (greenFactoredExt ε f) (greenDerivExt ε f x) x := by
  have hf_ext := continuous_unitExt hf
  let g₁ : ℝ → ℝ := fun s ↦ (1 - Real.exp (-s / ε)) * unitExt f s
  let g₂ : ℝ → ℝ := fun s ↦ (Real.exp ((1 - s) / ε) - 1) * unitExt f s
  have hg₁ : Continuous g₁ := (by fun_prop : Continuous fun s ↦ 1 - Real.exp (-s / ε)).mul hf_ext
  have hg₂ : Continuous g₂ :=
    (by fun_prop : Continuous fun s ↦ Real.exp ((1 - s) / ε) - 1).mul hf_ext
  have hA := intervalIntegral.integral_hasDerivAt_right (hg₁.intervalIntegrable 0 x)
    hg₁.aestronglyMeasurable.stronglyMeasurableAtFilter hg₁.continuousAt
  have hB := intervalIntegral.integral_hasDerivAt_left (hg₂.intervalIntegrable x 1)
    hg₂.aestronglyMeasurable.stronglyMeasurableAtFilter hg₂.continuousAt
  have hexp := (hasDerivAt_div_eps ε x).exp
  refine (((((hexp.const_sub (Real.exp (1 / ε))).mul hA).add
    ((hexp.sub_const 1).mul hB)).const_mul (Real.exp (1 / ε) - 1)⁻¹)).congr_deriv ?_
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_ext.intervalIntegrable 0 x (μ := volume)) (hf_ext.intervalIntegrable x 1)
  have hA_eq : ∫ s in (0 : ℝ)..x, g₁ s =
      (∫ s in (0 : ℝ)..x, unitExt f s) - ∫ s in (0 : ℝ)..x, Real.exp (-s / ε) * unitExt f s := by
    dsimp [g₁]; simp_rw [sub_mul, one_mul]
    exact intervalIntegral.integral_sub (hf_ext.intervalIntegrable 0 x)
      (((by fun_prop : Continuous fun s ↦ Real.exp (-s / ε)).mul hf_ext).intervalIntegrable 0 x)
  have hB_eq : ∫ s in x..(1 : ℝ), g₂ s =
      (∫ s in x..(1 : ℝ), Real.exp ((1 - s) / ε) * unitExt f s) -
        ∫ s in x..(1 : ℝ), unitExt f s := by
    dsimp [g₂]; simp_rw [sub_mul, one_mul]
    exact intervalIntegral.integral_sub
      (((by fun_prop : Continuous fun s ↦ Real.exp ((1 - s) / ε)).mul hf_ext).intervalIntegrable
        x 1) (hf_ext.intervalIntegrable x 1)
  dsimp only [greenDerivExt, g₁, g₂]
  rw [hA_eq, hB_eq, ← hsplit, exp_neg_div_eq, exp_one_sub_div_eq]
  exact greenFactored_deriv_alg hε.ne' (exp_one_div_sub_one_pos hε).ne' (Real.exp_ne_zero _)

private lemma hasDerivAt_greenDerivExt {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (x : ℝ) :
    HasDerivAt (greenDerivExt ε f) ((greenDerivExt ε f x - unitExt f x) / ε) x := by
  have hf_ext := continuous_unitExt hf
  let h₁ : ℝ → ℝ := fun s ↦ Real.exp (-s / ε) * unitExt f s
  let h₂ : ℝ → ℝ := fun s ↦ Real.exp ((1 - s) / ε) * unitExt f s
  have hh₁ : Continuous h₁ := (by fun_prop : Continuous fun s ↦ Real.exp (-s / ε)).mul hf_ext
  have hh₂ : Continuous h₂ :=
    (by fun_prop : Continuous fun s ↦ Real.exp ((1 - s) / ε)).mul hf_ext
  have hI₁ := intervalIntegral.integral_hasDerivAt_right (hh₁.intervalIntegrable 0 x)
    hh₁.aestronglyMeasurable.stronglyMeasurableAtFilter hh₁.continuousAt
  have hI₂ := intervalIntegral.integral_hasDerivAt_left (hh₂.intervalIntegrable x 1)
    hh₂.aestronglyMeasurable.stronglyMeasurableAtFilter hh₂.continuousAt
  have hexp : HasDerivAt (fun t ↦ Real.exp (t / ε) / (ε * (Real.exp (1 / ε) - 1)))
      ((Real.exp (x / ε) / (ε * (Real.exp (1 / ε) - 1))) / ε) x :=
    ((hasDerivAt_div_eps ε x).exp.div_const (ε * (Real.exp (1 / ε) - 1))).congr_deriv (by ring)
  refine (hexp.mul ((hI₁.add hI₂).sub (hasDerivAt_const x _))).congr_deriv ?_
  dsimp only [greenDerivExt, h₁, h₂]
  rw [exp_neg_div_eq, exp_one_sub_div_eq]
  exact greenDeriv_deriv_alg hε.ne' (exp_one_div_sub_one_pos hε).ne' (Real.exp_ne_zero _)

/-- Exact `HasDerivWithinAt` formula for `greenSolution ε f` on `[0, 1]`. -/
theorem hasDerivWithinAt_greenSolution {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (greenSolution ε f) (greenSolutionDeriv ε f x) (Icc (0 : ℝ) 1) x := by
  have hder := (hasDerivAt_greenFactoredExt hε hf x).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  rw [greenDerivExt_eq_greenSolutionDeriv hx] at hder
  exact hder.congr (fun y hy ↦ (greenFactoredExt_eq_greenSolution hf hy).symm)
    (greenFactoredExt_eq_greenSolution hf hx).symm

/-- Exact `HasDerivAt` formula for `greenSolution ε f` at every point `x ∈ [0, 1]` (including
both endpoints `x = 0` and `x = 1`). -/
theorem hasDerivAt_greenSolution {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (greenSolution ε f) (greenSolutionDeriv ε f x) x := by
  have hden : Real.exp (1 / ε) - 1 ≠ 0 := (exp_one_div_sub_one_pos hε).ne'
  have hf_int : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hright : HasDerivWithinAt (greenSolution ε f) (greenSolutionDeriv ε f 0) (Ici 0) 0 :=
      (hasDerivWithinAt_greenSolution hε hf hx).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE zero_lt_one)
    let C : ℝ := (Real.exp (1 / ε) - 1)⁻¹ *
      ∫ s in (0 : ℝ)..1, (Real.exp ((1 - s) / ε) - 1) * f s
    have hleft_eq : EqOn (greenSolution ε f) (fun t ↦ (Real.exp (t / ε) - 1) * C) (Iic 0) :=
      fun t ht ↦ by
        rw [greenSolution_def]
        have hc : EqOn (fun s ↦ greensFun ε t s * f s) (fun s ↦ (Real.exp (t / ε) - 1) *
            ((Real.exp (1 / ε) - 1)⁻¹ * ((Real.exp ((1 - s) / ε) - 1) * f s))) (uIcc 0 1) :=
          fun s hs ↦ by
            rw [uIcc_of_le zero_le_one] at hs
            dsimp only; rw [greensFun_of_le (ht.trans hs.1)]; ring
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    have hC_der : HasDerivAt (fun t ↦ (Real.exp (t / ε) - 1) * C)
        (greenSolutionDeriv ε f 0) 0 := by
      refine ((((hasDerivAt_div_eps ε 0).exp.sub_const 1).mul_const C).congr_deriv ?_)
      have hsub : (∫ s in (0 : ℝ)..1, Real.exp ((1 - s) / ε) * f s) - ∫ s in (0 : ℝ)..1, f s =
          ∫ s in (0 : ℝ)..1, (Real.exp ((1 - s) / ε) - 1) * f s := by
        rw [← intervalIntegral.integral_sub (hf_int.continuousOn_mul
            (by fun_prop : Continuous fun s ↦ Real.exp ((1 - s) / ε)).continuousOn) hf_int]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      dsimp only [C]
      rw [greenSolutionDeriv_def, intervalIntegral.integral_same, zero_add, hsub, zero_div,
        Real.exp_zero]
      field_simp [hε.ne', hden]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact (hC_der.hasDerivWithinAt.congr hleft_eq (hleft_eq le_rfl)).union hright
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hleft : HasDerivWithinAt (greenSolution ε f) (greenSolutionDeriv ε f 1) (Iic 1) 1 :=
        (hasDerivWithinAt_greenSolution hε hf hx).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE zero_lt_one)
      let C : ℝ := (Real.exp (1 / ε) - 1)⁻¹ * ∫ s in (0 : ℝ)..1, (1 - Real.exp (-s / ε)) * f s
      have hright_eq : EqOn (greenSolution ε f)
          (fun t ↦ (Real.exp (1 / ε) - Real.exp (t / ε)) * C) (Ici 1) := fun t ht ↦ by
        rw [greenSolution_def]
        have hc : EqOn (fun s ↦ greensFun ε t s * f s) (fun s ↦ (Real.exp (1 / ε) -
            Real.exp (t / ε)) * ((Real.exp (1 / ε) - 1)⁻¹ * ((1 - Real.exp (-s / ε)) * f s)))
            (uIcc 0 1) := fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs
          dsimp only; rw [greensFun_of_le_left (hs.2.trans ht)]; ring
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      have hC_der : HasDerivAt (fun t ↦ (Real.exp (1 / ε) - Real.exp (t / ε)) * C)
          (greenSolutionDeriv ε f 1) 1 := by
        refine ((((hasDerivAt_div_eps ε 1).exp.const_sub (Real.exp (1 / ε))).mul_const
          C).congr_deriv ?_)
        have hsub : (∫ s in (0 : ℝ)..1, Real.exp (-s / ε) * f s) - ∫ s in (0 : ℝ)..1, f s =
            -(∫ s in (0 : ℝ)..1, (1 - Real.exp (-s / ε)) * f s) := by
          rw [← intervalIntegral.integral_sub (hf_int.continuousOn_mul
              (by fun_prop : Continuous fun s ↦ Real.exp (-s / ε)).continuousOn) hf_int,
            ← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        dsimp only [C]
        rw [greenSolutionDeriv_def, intervalIntegral.integral_same, add_zero, hsub]
        field_simp [hε.ne', hden]
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
      exact hleft.union (hC_der.hasDerivWithinAt.congr hright_eq (hright_eq le_rfl))
    · exact (hasDerivWithinAt_greenSolution hε hf hx).hasDerivAt (Icc_mem_nhds hx0 hx1)

/-- Second derivative identity `(greenSolutionDeriv ε f)' = (greenSolutionDeriv ε f - f) / ε`
on `(0, 1)`. -/
theorem hasDerivAt_greenSolutionDeriv {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (greenSolutionDeriv ε f) ((greenSolutionDeriv ε f x - f x) / ε) x := by
  have hder := hasDerivAt_greenDerivExt hε hf x
  rw [greenDerivExt_eq_greenSolutionDeriv (Ioo_subset_Icc_self hx),
    unitExt_eqOn f (Ioo_subset_Icc_self hx)] at hder
  have hev : greenDerivExt ε f =ᶠ[𝓝 x] greenSolutionDeriv ε f :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
      greenDerivExt_eq_greenSolutionDeriv (Ioo_subset_Icc_self hy)
  exact hder.congr_of_eventuallyEq hev.symm

/-- `greenSolution ε f` is a classical solution (`IsClassicalSolution1D ε f`) for `0 < ε` and
continuous `f` on `[0, 1]`. -/
theorem isClassicalSolution1D_greenSolution {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    IsClassicalSolution1D ε f (greenSolution ε f) := by
  rw [isClassicalSolution1D_def]
  refine ⟨continuousOn_greenSolution (hf.intervalIntegrable_of_Icc zero_le_one),
    greenSolution_zero ε f, greenSolution_one ε f, ?_, ?_⟩
  · exact fun x hx ↦ (hasDerivAt_greenSolution hε hf
      (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hev : deriv (greenSolution ε f) =ᶠ[𝓝 x] greenSolutionDeriv ε f :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
        (hasDerivAt_greenSolution hε hf (Ioo_subset_Icc_self hy)).deriv
    rw [(hasDerivAt_greenSolution hε hf (Ioo_subset_Icc_self hx)).deriv]
    exact (hasDerivAt_greenSolutionDeriv hε hf hx).congr_of_eventuallyEq hev

/-- Classical uniqueness on `[0, 1]`: any two solutions of `IsClassicalSolution1D ε f` agree on
`[0, 1]`. -/
theorem eqOn_Icc_of_isClassicalSolution1D {ε : ℝ} (hε : 0 < ε) {f u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsClassicalSolution1D ε f u₁) (hu₂ : IsClassicalSolution1D ε f u₂) :
    EqOn u₁ u₂ (Icc (0 : ℝ) 1) := by
  rw [isClassicalSolution1D_def] at hu₁ hu₂
  rcases hu₁ with ⟨hc₁, h0₁, h1₁, hd₁, hdd₁⟩
  rcases hu₂ with ⟨hc₂, h0₂, h1₂, hd₂, hdd₂⟩
  let d : ℝ → ℝ := fun x ↦ u₁ x - u₂ x
  have hdd_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.exp (-t / ε) * (deriv u₁ t - deriv u₂ t)) 0 x := fun x hx ↦ by
    refine ((hasDerivAt_neg_div_eps ε x).exp.mul ((hdd₁ x hx).sub (hdd₂ x hx))).congr_deriv ?_
    dsimp only [Pi.sub_apply]; field_simp [hε.ne']; ring
  have h_slope : ∀ a b, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a < b →
      Real.exp (-a / ε) * (deriv u₁ a - deriv u₂ a) =
      Real.exp (-b / ε) * (deriv u₁ b - deriv u₂ b) := by
    intro a b ha hb hab
    have hcont : ContinuousOn (fun t ↦ Real.exp (-t / ε) * (deriv u₁ t - deriv u₂ t))
        (Icc a b) := fun t ht ↦
      (hdd_eq t ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt
    obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont
      (fun t ht ↦ hdd_eq t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
    rcases div_eq_zero_iff.mp hc_eq.symm with h0 | h0 <;> linarith
  let c : ℝ := Real.exp (-(1 / 2 : ℝ) / ε) * (deriv u₁ (1 / 2) - deriv u₂ (1 / 2))
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun x ↦ d x - c * ε * (Real.exp (x / ε) - 1)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := (hc₁.sub hc₂).sub
    ((by fun_prop : Continuous fun x ↦ c * ε * (Real.exp (x / ε) - 1)).continuousOn)
  have hg_der : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 x := fun x hx ↦ by
    have hd_x : HasDerivAt d (deriv u₁ x - deriv u₂ x) x :=
      ((hd₁ x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt.sub
        ((hd₂ x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    have hce : HasDerivAt (fun t ↦ c * ε * (Real.exp (t / ε) - 1)) (c * Real.exp (x / ε)) x :=
      (((hasDerivAt_div_eps ε x).exp.sub_const 1).const_mul (c * ε)).congr_deriv
        (by field_simp [hε.ne'])
    have heq : Real.exp (-x / ε) * (deriv u₁ x - deriv u₂ x) = c := by
      rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
      · exact h_slope x (1 / 2) hx hm hlt
      · rfl
      · exact (h_slope (1 / 2) x hm hx hgt).symm
    have hcx : deriv u₁ x - deriv u₂ x = c * Real.exp (x / ε) := by
      rw [← heq, mul_right_comm, ← Real.exp_add, show -x / ε + x / ε = 0 by ring, Real.exp_zero,
        one_mul]
    exact (hd_x.sub hce).congr_deriv (by rw [hcx, sub_self])
  have hg_zero : ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [g, d, h0₁, h0₂]
    · obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hx0
        (hg_cont.mono (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ hg_der t ⟨ht.1, ht.2.trans_le hx.2⟩)
      rcases div_eq_zero_iff.mp hξ.symm with h0 | h0
      · simp only [g, d, h0₁, h0₂, sub_zero, zero_div, Real.exp_zero, sub_self, mul_zero] at h0
        linarith
      · linarith
  have hc0 : c = 0 := by
    have hg1 := hg_zero 1 (right_mem_Icc.mpr zero_le_one)
    simp only [g, d, h1₁, h1₂, sub_self, zero_sub, neg_eq_zero, mul_eq_zero] at hg1
    rcases hg1 with (h | h) | h
    exacts [h, (hε.ne' h).elim, ((exp_one_div_sub_one_pos hε).ne' h).elim]
  exact fun x hx ↦ sub_eq_zero.mp (by simpa [g, hc0] using hg_zero x hx)

/-- Any classical solution `IsClassicalSolution1D ε f u` agrees with `greenSolution ε f` on
`[0, 1]`. -/
theorem eqOn_Icc_greenSolution_of_isClassicalSolution1D {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hu : IsClassicalSolution1D ε f u) :
    EqOn u (greenSolution ε f) (Icc (0 : ℝ) 1) :=
  eqOn_Icc_of_isClassicalSolution1D hε hu (isClassicalSolution1D_greenSolution hε hf)

private def greensDerivL1 (ε x s : ℝ) : ℝ :=
  (Real.exp (1 / ε) - 1)⁻¹ *
    ((Real.exp (1 / ε) - Real.exp (x / ε)) * ((1 / ε) * Real.exp (-s / ε)))

private def greensDerivL2 (ε x s : ℝ) : ℝ :=
  (Real.exp (1 / ε) - 1)⁻¹ *
    ((Real.exp (x / ε) - 1) * (-(1 / ε) * Real.exp ((1 - s) / ε)))

private def greensDerivFun (ε x s : ℝ) : ℝ :=
  if s < x then greensDerivL1 ε x s else greensDerivL2 ε x s

private lemma memLp_greensDerivFun (ε x : ℝ) :
    MemLp (greensDerivFun ε x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hL₁ : Continuous (greensDerivL1 ε x) := by unfold greensDerivL1; fun_prop
  have hL₂ : Continuous (greensDerivL2 ε x) := by unfold greensDerivL2; fun_prop
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hL₁.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hL₂.continuousOn
  have hm : Measurable (greensDerivFun ε x) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) hL₁.measurable hL₂.measurable
  refine MemLp.of_bound hm.aestronglyMeasurable (max C₁ C₂) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  by_cases hlt : s < x
  · rw [greensDerivFun, ite_eq_left_iff.mpr (fun hn ↦ (hn hlt).elim)]
    exact (hC₁ s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  · rw [greensDerivFun, ite_eq_right_iff.mpr (fun hl ↦ (hlt hl).elim)]
    exact (hC₂ s (Ioo_subset_Icc_self hs)).trans (le_max_right _ _)

private lemma exists_greenTestH01 {x : ℝ} (ε : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ v : H01,
      (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] greensDerivFun ε x ∧
      ∀ s ∈ Icc (0 : ℝ) 1, h01Rep v s = greensFun ε x s := by
  have hg_mem := memLp_greensDerivFun ε x
  let gLp : UnitIntervalL2 := hg_mem.toLp (greensDerivFun ε x)
  have hL₁_int : ∀ t ∈ Icc (0 : ℝ) x,
      ∫ s in (0 : ℝ)..t, greensDerivL1 ε x s = greensFun ε x t := fun t ht ↦ by
    have hprim : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun τ ↦ (Real.exp (1 / ε) - 1)⁻¹ *
        ((Real.exp (1 / ε) - Real.exp (x / ε)) * (1 - Real.exp (-τ / ε))))
        (greensDerivL1 ε x s) s := fun s _ ↦ by
      refine ((((hasDerivAt_neg_div_eps ε s).exp.const_sub 1).const_mul _).const_mul _
        ).congr_deriv ?_
      dsimp only [greensDerivL1]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by unfold greensDerivL1; fun_prop :
        Continuous (greensDerivL1 ε x)).intervalIntegrable 0 t),
      greensFun_of_le_left ht.2]
    simp [zero_div, Real.exp_zero, sub_self]
  have hL₂_int : ∀ t ∈ Icc x (1 : ℝ),
      ∫ s in x..t, greensDerivL2 ε x s = greensFun ε x t - greensFun ε x x := fun t ht ↦ by
    have hprim : ∀ s ∈ uIcc x t, HasDerivAt (fun τ ↦ (Real.exp (1 / ε) - 1)⁻¹ *
        ((Real.exp (x / ε) - 1) * (Real.exp ((1 - τ) / ε) - 1)))
        (greensDerivL2 ε x s) s := fun s _ ↦ by
      refine ((((hasDerivAt_one_sub_div_eps ε s).exp.sub_const 1).const_mul _).const_mul _
        ).congr_deriv ?_
      dsimp only [greensDerivL2]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by unfold greensDerivL2; fun_prop :
        Continuous (greensDerivL2 ε x)).intervalIntegrable x t),
      greensFun_of_le ht.1, greensFun_of_le le_rfl]
  have hftc : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, (gLp : ℝ → ℝ) s = greensFun ε x t := by
    intro t ht
    rw [intervalIntegral_eq_of_ae_Ioo ht.1
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hg_mem.coeFn_toLp)]
    rcases le_or_gt t x with htx | hxt
    · rw [intervalIntegral_eq_of_ae_Ioo ht.1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [greensDerivFun, ite_eq_left_iff.mpr (fun hn ↦ (hn (hs.2.trans_le htx)).elim)])]
      exact hL₁_int t ⟨ht.1, htx⟩
    · have hgd : IntervalIntegrable (greensDerivFun ε x) volume 0 t :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
          (hg_mem.integrable one_le_two)).mono_set
            (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le zero_le_one]))
      have hx_u : x ∈ uIcc (0 : ℝ) t := by rw [uIcc_of_le ht.1]; exact ⟨hx.1, hxt.le⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hgd.mono_set (uIcc_subset_uIcc left_mem_uIcc hx_u))
        (hgd.mono_set (uIcc_subset_uIcc hx_u right_mem_uIcc)),
        intervalIntegral_eq_of_ae_Ioo hx.1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [greensDerivFun, ite_eq_left_iff.mpr (fun hn ↦ (hn hs.2).elim)]),
        intervalIntegral_eq_of_ae_Ioo hxt.le (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [greensDerivFun, ite_eq_right_iff.mpr (fun hl ↦ (not_lt_of_ge hs.1.le hl).elim)]),
        hL₁_int x ⟨hx.1, le_rfl⟩, hL₂_int t ⟨hxt.le, ht.2⟩]
      ring
  have hg_d1p0 : gLp ∈ TauCeti.d1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) zero_lt_one,
      hftc 1 (right_mem_Icc.mpr zero_le_one), greensFun_right_one hx.2]
  exact ⟨⟨gLp, hg_d1p0⟩, hg_mem.coeFn_toLp, fun s hs ↦ by
    rw [h01Rep_eq_intervalIntegral hs]; exact hftc s hs⟩

/-- Exact agreement `h01Rep u x = greenSolution ε (f : ℝ → ℝ) x` on `[0, 1]` for every weak
solution `IsVariational1D ε f u` with `0 < ε` and arbitrary `f : UnitIntervalL2`. -/
theorem h01Rep_eq_greenSolution_of_isVariational1D {ε : ℝ} (hε : 0 < ε) {f : UnitIntervalL2}
    {u : H01} (hu : IsVariational1D ε f u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    h01Rep u x = greenSolution ε (f : ℝ → ℝ) x := by
  obtain ⟨v, hv_ae, hv_rep⟩ := exists_greenTestH01 ε hx
  rw [isVariational1D_def] at hu
  have hvar := hu v
  rw [convDiffForm_apply, TauCeti.D1p0.inner_eq_intervalIntegral zero_le_one u v,
    convectionForm_eq_intervalIntegral, l2Forcing_eq_intervalIntegral] at hvar
  have hrhs : ∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s * h01Rep v s = greenSolution ε (f : ℝ → ℝ) x := by
    rw [greenSolution_def]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; rw [hv_rep s hs, mul_comm]
  have hu_int := unitIntervalL2_intervalIntegrable (u : UnitIntervalL2)
  have h1_int : IntervalIntegrable (fun s ↦ (u : ℝ → ℝ) s * greensDerivFun ε x s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((Lp.memLp (u : UnitIntervalL2)).integrable_mul (memLp_greensDerivFun ε x))
  have h2_int : IntervalIntegrable (fun s ↦ (u : ℝ → ℝ) s * greensFun ε x s) volume 0 1 :=
    hu_int.mul_continuousOn (continuous_greensFun ε x).continuousOn
  have hc1 : ∫ s in (0 : ℝ)..1, (u : ℝ → ℝ) s * (v : ℝ → ℝ) s =
      ∫ s in (0 : ℝ)..1, (u : ℝ → ℝ) s * greensDerivFun ε x s :=
    intervalIntegral_eq_of_ae_Ioo zero_le_one (hv_ae.mono fun s hs ↦ by dsimp only; rw [hs])
  have hc2 : ∫ s in (0 : ℝ)..1, (u : ℝ → ℝ) s * h01Rep v s =
      ∫ s in (0 : ℝ)..1, (u : ℝ → ℝ) s * greensFun ε x s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; rw [hv_rep s hs]
  let Φ : ℝ → ℝ := fun s ↦ ε * greensDerivFun ε x s + greensFun ε x s
  have hΦ_eq : (fun s ↦ ε * ((u : ℝ → ℝ) s * greensDerivFun ε x s) +
      (u : ℝ → ℝ) s * greensFun ε x s) = fun s ↦ (u : ℝ → ℝ) s * Φ s := by
    ext s; dsimp only [Φ]; ring
  have hΦ_int : IntervalIntegrable (fun s ↦ (u : ℝ → ℝ) s * Φ s) volume 0 1 := by
    have hsum := (h1_int.const_mul ε).add h2_int; rwa [hΦ_eq] at hsum
  have hlhs_eq : ε * (∫ s in (0 : ℝ)..1, (u : ℝ → ℝ) s * (v : ℝ → ℝ) s) +
      (∫ s in (0 : ℝ)..1, (u : ℝ → ℝ) s * h01Rep v s) =
      ∫ s in (0 : ℝ)..1, (u : ℝ → ℝ) s * Φ s := by
    rw [hc1, hc2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h1_int.const_mul ε) h2_int, hΦ_eq]
  let c₁ : ℝ := (Real.exp (1 / ε) - 1)⁻¹ * (Real.exp (1 / ε) - Real.exp (x / ε))
  let c₂ : ℝ := (Real.exp (1 / ε) - 1)⁻¹ * (Real.exp (x / ε) - 1)
  have hΦ_left : ∀ s < x, Φ s = c₁ := fun s hs ↦ by
    dsimp only [Φ, greensDerivFun, greensDerivL1, c₁]
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hs).elim), greensFun_of_lt hs]
    field_simp [hε.ne']; ring
  have hΦ_right : ∀ s, x ≤ s → Φ s = -c₂ := fun s hs ↦ by
    dsimp only [Φ, greensDerivFun, greensDerivL2, c₂]
    rw [ite_eq_right_iff.mpr (fun hl ↦ (not_lt_of_ge hs hl).elim), greensFun_of_le hs]
    field_simp [hε.ne']; ring
  have hx_uIcc : x ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hΦ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hx_uIcc))
    (hΦ_int.mono_set (uIcc_subset_uIcc hx_uIcc right_mem_uIcc))
  have hL : ∫ s in (0 : ℝ)..x, (u : ℝ → ℝ) s * Φ s = c₁ * h01Rep u x := by
    rw [intervalIntegral_eq_of_ae_Ioo hx.1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [hΦ_left s hs.2, mul_comm]),
      intervalIntegral.integral_const_mul, ← h01Rep_eq_intervalIntegral hx]
  have hR : ∫ s in x..(1 : ℝ), (u : ℝ → ℝ) s * Φ s = c₂ * h01Rep u x := by
    rw [intervalIntegral_eq_of_ae_Ioo hx.2 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [hΦ_right s hs.1.le, mul_comm]),
      intervalIntegral.integral_const_mul]
    have hsum_u := intervalIntegral.integral_add_adjacent_intervals
      (hu_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hx_uIcc))
      (hu_int.mono_set (uIcc_subset_uIcc hx_uIcc right_mem_uIcc))
    rw [TauCeti.D1p0.intervalIntegral_eq_zero zero_le_one u, ← h01Rep_eq_intervalIntegral hx]
      at hsum_u
    rw [show ∫ s in x..(1 : ℝ), (u : ℝ → ℝ) s = -h01Rep u x by linarith]; ring
  have hsum_c : c₁ + c₂ = 1 := by
    dsimp only [c₁, c₂]
    rw [← mul_add, sub_add_sub_cancel, inv_mul_cancel₀ (exp_one_div_sub_one_pos hε).ne']
  rw [hlhs_eq, ← hsplit, hL, hR, ← add_mul, hsum_c, one_mul, hrhs] at hvar
  exact hvar

/-- Uniqueness of weak solutions `IsVariational1D ε f u` for `0 < ε`. -/
theorem isVariational1D_unique {ε : ℝ} (hε : 0 < ε) {f : UnitIntervalL2} {u₁ u₂ : H01}
    (hu₁ : IsVariational1D ε f u₁) (hu₂ : IsVariational1D ε f u₂) : u₁ = u₂ := by
  refine h01Rep_injective (funext fun x ↦ ?_)
  let p := Set.projIcc (0 : ℝ) 1 zero_le_one x
  have hp : ∀ v : H01, h01Rep v x = h01Rep v p.1 := fun v ↦ by
    rw [h01Rep_def, h01Rep_def, Set.projIcc_of_mem zero_le_one p.2]
  rw [hp u₁, hp u₂, h01Rep_eq_greenSolution_of_isVariational1D hε hu₁ p.2,
    h01Rep_eq_greenSolution_of_isVariational1D hε hu₂ p.2]

/-- Existence of a weak `H_0^1(0, 1)` solution (`IsVariational1D`) for continuous forcing `f` on
`[0, 1]`, agreeing on `[0, 1]` with `greenSolution ε f`. -/
theorem exists_isVariational1D_of_continuousOn {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∃ u : H01,
      IsVariational1D ε ((memLp_unitInterval_of_continuousOn hf).toLp f) u ∧
      ∀ x ∈ Icc (0 : ℝ) 1, h01Rep u x = greenSolution ε f x := by
  let g : ℝ → ℝ := greenSolutionDeriv ε f
  have hf_ext := continuous_unitExt hf
  have hg_contExt : Continuous (greenDerivExt ε f) := by
    have hcA : Continuous fun s ↦ Real.exp (-s / ε) * unitExt f s :=
      (by fun_prop : Continuous fun s ↦ Real.exp (-s / ε)).mul hf_ext
    have hcB : Continuous fun s ↦ Real.exp ((1 - s) / ε) * unitExt f s :=
      (by fun_prop : Continuous fun s ↦ Real.exp ((1 - s) / ε)).mul hf_ext
    have h1 := intervalIntegral.continuous_primitive
      (fun a b ↦ hcA.intervalIntegrable (μ := volume) a b) (0 : ℝ)
    have h2 : Continuous (fun t ↦ ∫ s in t..(1 : ℝ), Real.exp ((1 - s) / ε) * unitExt f s) :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ hcB.intervalIntegrable (μ := volume) a b) (1 : ℝ)).neg.congr
        fun t ↦ (intervalIntegral.integral_symm 1 t).symm
    exact (by fun_prop : Continuous fun x ↦ Real.exp (x / ε) / (ε * (Real.exp (1 / ε) - 1))).mul
      ((h1.add h2).sub continuous_const)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    hg_contExt.continuousOn.congr fun t ht ↦ (greenDerivExt_eq_greenSolutionDeriv ht).symm
  have hg_mem := memLp_unitInterval_of_continuousOn hg_cont
  let gLp : UnitIntervalL2 := hg_mem.toLp g
  have hftc : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, (gLp : ℝ → ℝ) s = greenSolution ε f t := by
    intro t ht
    rw [intervalIntegral_eq_of_ae_Ioo ht.1
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hg_mem.coeFn_toLp)]
    have hprim : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (greenSolution ε f) (g s) s := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      exact hasDerivAt_greenSolution hε hf ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1),
      greenSolution_zero, sub_zero]
  have hg_d1p0 : gLp ∈ TauCeti.d1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) zero_lt_one,
      hftc 1 (right_mem_Icc.mpr zero_le_one), greenSolution_one]
  let uH : H01 := ⟨gLp, hg_d1p0⟩
  have hu_rep : ∀ x ∈ Icc (0 : ℝ) 1, h01Rep uH x = greenSolution ε f x := fun x hx ↦ by
    rw [h01Rep_eq_intervalIntegral hx]; exact hftc x hx
  have hgExt_c1 : ContDiff ℝ 1 (greenDerivExt ε f) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_greenDerivExt hε hf x).differentiableAt, ?_⟩
    rw [show deriv (greenDerivExt ε f) = fun x ↦ (greenDerivExt ε f x - unitExt f x) / ε from
      funext fun x ↦ (hasDerivAt_greenDerivExt hε hf x).deriv]
    exact (hg_contExt.sub hf_ext).div_const ε
  obtain ⟨w, hw_val, hw_grad⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc zero_lt_one
    (hgExt_c1.contDiffOn.congr fun t ht ↦ (greenDerivExt_eq_greenSolutionDeriv ht).symm)
  refine ⟨uH, ?_, hu_rep⟩
  rw [isVariational1D_def]
  intro v
  rw [convDiffForm_apply, TauCeti.D1p0.inner_eq_intervalIntegral zero_le_one uH v,
    convectionForm_eq_intervalIntegral, l2Forcing_eq_intervalIntegral]
  let V : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (TauCeti.W1p0.intervalGradientCLE (by norm_num) zero_lt_one).symm v
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one w
    (V : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
  rw [TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one V.2] at hibp
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hw_rep : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨t, ht⟩ = g t := fun t ht ↦
    TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one w hg_cont hw_val ht
  have hV_rep : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (V : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) ⟨t, ht⟩ = h01Rep v t :=
    fun t ht ↦ by
      rw [h01Rep_def, projIcc_of_mem zero_le_one ht, TauCeti.D1p0.intervalRepresentativeL_def]
      rfl
  have hI_lhs : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one t) *
        TauCeti.W1p.gradient (V : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) t =
      ∫ t in (0 : ℝ)..1, (uH : ℝ → ℝ) t * (v : ℝ → ℝ) t :=
    intervalIntegral_eq_of_ae_Ioo zero_le_one (by
      filter_upwards [hg_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t htu ht
      rw [htu, TauCeti.W1p0.gradient_intervalGradientCLE_symm,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), hw_rep t (Ioo_subset_Icc_self ht)])
  have hI_rhs : ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (V : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (projIcc 0 1 zero_le_one t) *
        TauCeti.W1p.gradient w t =
      ∫ t in (0 : ℝ)..1, h01Rep v t * ((g t - f t) / ε) :=
    intervalIntegral_eq_of_ae_Ioo zero_le_one (by
      filter_upwards [hw_grad, ae_restrict_mem measurableSet_Ioo] with t htg ht
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht),
        hV_rep t (Ioo_subset_Icc_self ht), htg, (hasDerivAt_greenSolutionDeriv hε hf ht).deriv])
  have hc2 : ∫ t in (0 : ℝ)..1, (uH : ℝ → ℝ) t * h01Rep v t =
      ∫ t in (0 : ℝ)..1, h01Rep v t * g t :=
    intervalIntegral_eq_of_ae_Ioo zero_le_one
      (hg_mem.coeFn_toLp.mono fun _ ht ↦ by dsimp only; rw [ht, mul_comm])
  have hf_L2 : ∫ t in (0 : ℝ)..1,
      (((memLp_unitInterval_of_continuousOn hf).toLp f : UnitIntervalL2) : ℝ → ℝ) t *
        h01Rep v t = ∫ t in (0 : ℝ)..1, h01Rep v t * f t :=
    intervalIntegral_eq_of_ae_Ioo zero_le_one
      ((memLp_unitInterval_of_continuousOn hf).coeFn_toLp.mono fun _ ht ↦ by
        dsimp only; rw [ht, mul_comm])
  have hi1 : IntervalIntegrable (fun t ↦ h01Rep v t * g t) volume 0 1 :=
    ((continuous_h01Rep v).continuousOn.mul hg_cont).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t ↦ h01Rep v t * f t) volume 0 1 :=
    ((continuous_h01Rep v).continuousOn.mul hf).intervalIntegrable_of_Icc zero_le_one
  have hsplit : ∫ t in (0 : ℝ)..1, h01Rep v t * ((g t - f t) / ε) =
      ε⁻¹ * ((∫ t in (0 : ℝ)..1, h01Rep v t * g t) - (∫ t in (0 : ℝ)..1, h01Rep v t * f t)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  simp_rw [mul_comm (TauCeti.W1p.gradient w _)] at hibp
  rw [hI_lhs, hI_rhs] at hibp
  rw [hibp, hc2, hf_L2, hsplit]
  field_simp [hε.ne']; ring

/-- Equivalence between classical solutions (`IsClassicalSolution1D`) and weak variational
solutions (`IsVariational1D`) for continuous forcing `f` on `[0, 1]`. -/
theorem isVariational1D_of_isClassicalSolution1D {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hu : IsClassicalSolution1D ε f u) :
    ∃ uH : H01,
      IsVariational1D ε ((memLp_unitInterval_of_continuousOn hf).toLp f) uH ∧
      EqOn (h01Rep uH) u (Icc (0 : ℝ) 1) := by
  obtain ⟨uH, huH, hrep⟩ := exists_isVariational1D_of_continuousOn hε hf
  exact ⟨uH, huH, fun x hx ↦
    (hrep x hx).trans (eqOn_Icc_greenSolution_of_isClassicalSolution1D hε hf hu hx).symm⟩

/-- Converse equivalence: for continuous forcing `f` on `[0, 1]`, the continuous representative
`h01Rep uH` of a variational solution `IsVariational1D` is a classical solution
`IsClassicalSolution1D`. -/
theorem isClassicalSolution1D_h01Rep_of_isVariational1D {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {uH : H01}
    (huH : IsVariational1D ε ((memLp_unitInterval_of_continuousOn hf).toLp f) uH) :
    IsClassicalSolution1D ε f (h01Rep uH) := by
  have heq : EqOn (h01Rep uH) (greenSolution ε f) (Icc (0 : ℝ) 1) := fun x hx ↦ by
    rw [h01Rep_eq_greenSolution_of_isVariational1D hε huH hx]
    simp only [greenSolution_def]
    exact intervalIntegral_eq_of_ae_Ioo zero_le_one
      ((memLp_unitInterval_of_continuousOn hf).coeFn_toLp.mono fun _ hs ↦ by dsimp only; rw [hs])
  have hc := isClassicalSolution1D_greenSolution hε hf
  rw [isClassicalSolution1D_def] at hc ⊢
  refine ⟨(continuous_h01Rep uH).continuousOn, h01Rep_zero uH, h01Rep_one uH, ?_, ?_⟩
  · intro x hx
    have hev : h01Rep uH =ᶠ[𝓝 x] greenSolution ε f :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦ heq (Ioo_subset_Icc_self hy)
    exact ((hasDerivAt_greenSolution hε hf (Ioo_subset_Icc_self hx)).congr_of_eventuallyEq
      hev).differentiableAt.differentiableWithinAt
  · intro x hx
    have hderiv_ev : deriv (h01Rep uH) =ᶠ[𝓝 x] deriv (greenSolution ε f) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ hz ↦
          heq (Ioo_subset_Icc_self hz)).deriv_eq
    rw [hderiv_ev.eq_of_nhds]
    exact (hc.2.2.2.2 x hx).congr_of_eventuallyEq hderiv_ev

/-! ### 3. Theorem 7.1: Pointwise and `L^∞` Stability Bounds -/

/-- Supremum norm `‖f‖_∞ = sup_{x ∈ [0, 1]} |f(x)|` on `[0, 1]`. -/
def fSupNorm (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1)

/-- Unfolding identity for `fSupNorm`. -/
theorem fSupNorm_def (f : ℝ → ℝ) :
    fSupNorm f = sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1) := by rfl

/-- Nonnegativity `0 ≤ fSupNorm f`. -/
theorem fSupNorm_nonneg (f : ℝ → ℝ) : 0 ≤ fSupNorm f := by
  rw [fSupNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- Pointwise bound `|f x| ≤ fSupNorm f` for continuous `f` on `[0, 1]`. -/
theorem abs_le_fSupNorm {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |f x| ≤ fSupNorm f := by
  rw [fSupNorm_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

/-- Upper bound criterion `fSupNorm f ≤ M` when `∀ x ∈ [0, 1], |f x| ≤ M`. -/
theorem fSupNorm_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    fSupNorm f ≤ M := by
  rw [fSupNorm_def]
  exact csSup_le ⟨|f 0|, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hM x hx

/-- `L^1(0, 1) ≤ L^2(0, 1)` bound `∫_0^1 |f(s)| ds ≤ ‖f‖_{L^2(0, 1)}` for `f ∈ UnitIntervalL2`. -/
theorem integral_abs_le_norm_unitIntervalL2 (f : UnitIntervalL2) :
    ∫ s in (0 : ℝ)..1, |(f : ℝ → ℝ) s| ≤ ‖f‖ := by
  have hcs := MeasureTheory.Lp.integral_norm_le_mul_norm f
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at hcs
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simpa only [Real.norm_eq_abs] using hcs

private lemma abs_greenSolution_le_integral_abs {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |greenSolution ε f x| ≤ ∫ s in (0 : ℝ)..1, greensFun ε x s * |f s| := by
  rw [greenSolution_def, ← Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    (f := fun s ↦ greensFun ε x s * f s) (μ := volume)
  have h2 : ∫ s in (0 : ℝ)..1, ‖greensFun ε x s * f s‖ =
      ∫ s in (0 : ℝ)..1, greensFun ε x s * |f s| :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greensFun_nonneg hε hx hs)]
  exact h1.trans_eq h2

private lemma integral_greensFun_mul_le_of_ae {ε M x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun s ↦ greensFun ε x s * g s) volume 0 1)
    (hbd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), g s ≤ M) :
    ∫ s in (0 : ℝ)..1, greensFun ε x s * g s ≤ M * greenUnitSolution ε x := by
  have h := intervalIntegral_mono_ae_Ioo zero_le_one hg
    (((continuous_greensFun ε x).intervalIntegrable 0 1).const_mul M) (by
      filter_upwards [hbd, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hs
        (greensFun_nonneg hε hx (Ioo_subset_Icc_self hs_mem)))
  rwa [intervalIntegral.integral_const_mul, greenSolution_one_eq_greenUnitSolution hε hx] at h

private lemma abs_greenSolution_le_mul_greenUnitSolution_of_ae {ε M : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume 0 1)
    (hf_bd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), |f s| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |greenSolution ε f x| ≤ M * greenUnitSolution ε x := by
  have hi : IntervalIntegrable (fun s ↦ greensFun ε x s * |f s|) volume 0 1 := by
    have h := hf_int.norm.continuousOn_mul (continuous_greensFun ε x).continuousOn
    simp_rw [Real.norm_eq_abs] at h; exact h
  exact (abs_greenSolution_le_integral_abs hε f hx).trans
    (integral_greensFun_mul_le_of_ae hε hx hi hf_bd)

private lemma greenSolution_between_of_ae {ε fMin fMax : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1)
    (hf_bd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), fMin ≤ f s ∧ f s ≤ fMax)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fMin * greenUnitSolution ε x ≤ greenSolution ε f x ∧
      greenSolution ε f x ≤ fMax * greenUnitSolution ε x := by
  have hi := hf_int.continuousOn_mul (continuous_greensFun ε x).continuousOn
  have hi_neg := hf_int.neg.continuousOn_mul (continuous_greensFun ε x).continuousOn
  have hlo := integral_greensFun_mul_le_of_ae hε hx hi_neg
    (hf_bd.mono fun _ hs ↦ neg_le_neg hs.1)
  simp_rw [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg, neg_mul, neg_le_neg_iff] at hlo
  exact ⟨hlo, integral_greensFun_mul_le_of_ae hε hx hi (hf_bd.mono fun _ hs ↦ hs.2)⟩

private lemma abs_greenSolution_le_diag_mul_l1 {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |greenSolution ε f x| ≤ greensFun ε x x * ∫ s in (0 : ℝ)..1, |f s| := by
  have hi_left : IntervalIntegrable (fun s ↦ greensFun ε x s * |f s|) volume 0 1 := by
    have h := hf_int.norm.continuousOn_mul (continuous_greensFun ε x).continuousOn
    simp_rw [Real.norm_eq_abs] at h; exact h
  have hi_right : IntervalIntegrable (fun s ↦ greensFun ε x x * |f s|) volume 0 1 := by
    have h := hf_int.norm.const_mul (greensFun ε x x)
    simp_rw [Real.norm_eq_abs] at h; exact h
  have h3 := intervalIntegral.integral_mono_on zero_le_one hi_left hi_right fun s hs ↦
    mul_le_mul_of_nonneg_right (greensFun_le_diag hε hx hs) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul] at h3
  exact (abs_greenSolution_le_integral_abs hε f hx).trans h3

/-- **Theorem 7.1 (i)** for classical solutions: `|u(x)| ≤ ‖f‖_∞ u_1(x)` on `[0, 1]`. -/
theorem abs_le_fSupNorm_mul_greenUnitSolution_of_isClassicalSolution1D {ε : ℝ} (hε : 0 < ε)
    {f u : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hu : IsClassicalSolution1D ε f u)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |u x| ≤ fSupNorm f * greenUnitSolution ε x := by
  rw [eqOn_Icc_greenSolution_of_isClassicalSolution1D hε hf hu hx]
  refine abs_greenSolution_le_mul_greenUnitSolution_of_ae hε
    (hf.intervalIntegrable_of_Icc zero_le_one) ?_ hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact abs_le_fSupNorm hf (Ioo_subset_Icc_self hs)

/-- **Theorem 7.1 (ii)** for classical solutions: `f_min u_1(x) ≤ u(x) ≤ f_max u_1(x)` on
`[0, 1]`. -/
theorem between_mul_greenUnitSolution_of_isClassicalSolution1D {ε fMin fMax : ℝ} (hε : 0 < ε)
    {f u : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf_bd : ∀ s ∈ Icc (0 : ℝ) 1, fMin ≤ f s ∧ f s ≤ fMax)
    (hu : IsClassicalSolution1D ε f u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fMin * greenUnitSolution ε x ≤ u x ∧ u x ≤ fMax * greenUnitSolution ε x := by
  rw [eqOn_Icc_greenSolution_of_isClassicalSolution1D hε hf hu hx]
  refine greenSolution_between_of_ae hε (hf.intervalIntegrable_of_Icc zero_le_one) ?_ hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hf_bd s (Ioo_subset_Icc_self hs)

/-- **Theorem 7.1 (iii), pointwise** for classical solutions: `|u(x)| ≤ G(x, x) ‖f‖_{L^1(0, 1)}`
on `[0, 1]`. -/
theorem abs_le_greensFun_diag_mul_l1_of_isClassicalSolution1D {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hu : IsClassicalSolution1D ε f u) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |u x| ≤ greensFun ε x x * ∫ s in (0 : ℝ)..1, |f s| := by
  rw [eqOn_Icc_greenSolution_of_isClassicalSolution1D hε hf hu hx]
  exact abs_greenSolution_le_diag_mul_l1 hε (hf.intervalIntegrable_of_Icc zero_le_one) hx

/-- **Theorem 7.1 (iii), uniform** for classical solutions:
`‖u‖_∞ ≤ G_∞ ‖f‖_{L^1(0, 1)} ≤ G_∞ ‖f‖_{L^2(0, 1)}`. -/
theorem supNorm_le_gInf_mul_l1_le_l2_of_isClassicalSolution1D {ε : ℝ} (hε : 0 < ε)
    {f u : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hu : IsClassicalSolution1D ε f u) :
    fSupNorm u ≤ gInf ε * (∫ s in (0 : ℝ)..1, |f s|) ∧
      gInf ε * (∫ s in (0 : ℝ)..1, |f s|) ≤
        gInf ε * ‖(memLp_unitInterval_of_continuousOn hf).toLp f‖ := by
  have hl1_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |f s| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hcongr : ∫ s in (0 : ℝ)..1, |f s| =
      ∫ s in (0 : ℝ)..1, |((memLp_unitInterval_of_continuousOn hf).toLp f : ℝ → ℝ) s| :=
    intervalIntegral_eq_of_ae_Ioo zero_le_one
      ((memLp_unitInterval_of_continuousOn hf).coeFn_toLp.mono fun _ hs ↦ by dsimp only; rw [hs])
  refine ⟨fSupNorm_le fun x hx ↦
      (abs_le_greensFun_diag_mul_l1_of_isClassicalSolution1D hε hf hu hx).trans
        (mul_le_mul_of_nonneg_right (greensFun_diag_le_gInf hε x) hl1_nn), ?_⟩
  rw [hcongr]
  exact mul_le_mul_of_nonneg_left (integral_abs_le_norm_unitIntervalL2 _) (gInf_pos hε).le

/-- **Theorem 7.1 (i)** for `f ∈ L^∞(0, 1) ∩ L^2(0, 1)` and weak solutions `IsVariational1D`,
with explicit a.e. bound `M`. -/
theorem h01Rep_abs_le_mul_greenUnitSolution_of_ae {ε M : ℝ} (hε : 0 < ε) {f : UnitIntervalL2}
    {u : H01} (hu : IsVariational1D ε f u)
    (hf_bd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), |(f : ℝ → ℝ) s| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |h01Rep u x| ≤ M * greenUnitSolution ε x := by
  rw [h01Rep_eq_greenSolution_of_isVariational1D hε hu hx]
  exact abs_greenSolution_le_mul_greenUnitSolution_of_ae hε
    (unitIntervalL2_intervalIntegrable f) hf_bd hx

/-- **Theorem 7.1 (i)** for `f ∈ L^∞(0, 1)` (`MemLp (f : ℝ → ℝ) ⊤ (volume.restrict (Ioo 0 1))`)
and weak solutions `IsVariational1D`: `|u(x)| ≤ ‖f‖_{L^∞(0, 1)} u_1(x)` on `[0, 1]`. -/
theorem h01Rep_abs_le_eLpNorm_top_mul_greenUnitSolution {ε : ℝ} (hε : 0 < ε)
    {f : UnitIntervalL2} (hf_linf : MemLp (f : ℝ → ℝ) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    {u : H01} (hu : IsVariational1D ε f u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |h01Rep u x| ≤ (eLpNorm (f : ℝ → ℝ) ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal *
      greenUnitSolution ε x := by
  refine h01Rep_abs_le_mul_greenUnitSolution_of_ae hε hu ?_ hx
  have htop : eLpNorm (f : ℝ → ℝ) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) =
      eLpNormEssSup (f : ℝ → ℝ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
  have hne : eLpNormEssSup (f : ℝ → ℝ) (volume.restrict (Ioo (0 : ℝ) 1)) ≠ ⊤ :=
    htop ▸ hf_linf.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := (f : ℝ → ℝ))
    (μ := volume.restrict (Ioo (0 : ℝ) 1))] with s hs
  rwa [htop, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne,
    ← Real.eNorm_eq_ofReal_abs]

/-- **Theorem 7.1 (ii)** for weak solutions `IsVariational1D` and `f ∈ L^∞(0, 1)`:
`f_min u_1(x) ≤ u(x) ≤ f_max u_1(x)` on `[0, 1]`. -/
theorem h01Rep_between_mul_greenUnitSolution_of_ae {ε fMin fMax : ℝ} (hε : 0 < ε)
    {f : UnitIntervalL2} {u : H01} (hu : IsVariational1D ε f u)
    (hf_bd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), fMin ≤ (f : ℝ → ℝ) s ∧ (f : ℝ → ℝ) s ≤ fMax)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fMin * greenUnitSolution ε x ≤ h01Rep u x ∧
      h01Rep u x ≤ fMax * greenUnitSolution ε x := by
  rw [h01Rep_eq_greenSolution_of_isVariational1D hε hu hx]
  exact greenSolution_between_of_ae hε (unitIntervalL2_intervalIntegrable f) hf_bd hx

/-- **Theorem 7.1 (iii), pointwise** for weak solutions `IsVariational1D`:
`|u(x)| ≤ G(x, x) ‖f‖_{L^1(0, 1)}` on `[0, 1]`. -/
theorem h01Rep_abs_le_greensFun_diag_mul_l1 {ε : ℝ} (hε : 0 < ε) {f : UnitIntervalL2}
    {u : H01} (hu : IsVariational1D ε f u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |h01Rep u x| ≤ greensFun ε x x * ∫ s in (0 : ℝ)..1, |(f : ℝ → ℝ) s| := by
  rw [h01Rep_eq_greenSolution_of_isVariational1D hε hu hx]
  exact abs_greenSolution_le_diag_mul_l1 hε (unitIntervalL2_intervalIntegrable f) hx

/-- **Theorem 7.1 (iii), uniform** for weak solutions `IsVariational1D`:
`‖u‖_∞ ≤ G_∞ ‖f‖_{L^1(0, 1)} ≤ G_∞ ‖f‖_{L^2(0, 1)}`. -/
theorem h01Rep_supNorm_le_gInf_mul_l1_le_l2 {ε : ℝ} (hε : 0 < ε) {f : UnitIntervalL2}
    {u : H01} (hu : IsVariational1D ε f u) :
    fSupNorm (h01Rep u) ≤ gInf ε * (∫ s in (0 : ℝ)..1, |(f : ℝ → ℝ) s|) ∧
      gInf ε * (∫ s in (0 : ℝ)..1, |(f : ℝ → ℝ) s|) ≤ gInf ε * ‖f‖ := by
  have hl1_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |(f : ℝ → ℝ) s| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  refine ⟨fSupNorm_le fun x hx ↦ (h01Rep_abs_le_greensFun_diag_mul_l1 hε hu hx).trans
      (mul_le_mul_of_nonneg_right (greensFun_diag_le_gInf hε x) hl1_nn),
    mul_le_mul_of_nonneg_left (integral_abs_le_norm_unitIntervalL2 f) (gInf_pos hε).le⟩

/-! ### 4. Theorem 7.2 (`\ref{th:upBound}`) and Corollary 7.3 (`\eqref{eq:upp}`) -/

private lemma abs_integral_mul_le_fSupNorm {a b : ℝ} (hab : a ≤ b) {w f : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ s, 0 ≤ w s)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hwf_int : IntervalIntegrable (fun s ↦ w s * f s) volume a b) :
    |∫ s in a..b, w s * f s| ≤ fSupNorm f * ∫ s in a..b, w s := by
  rw [← Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_integral_norm hab
    (f := fun s ↦ w s * f s) (μ := volume)
  have h2 := intervalIntegral.integral_mono_on hab hwf_int.norm
    ((hw_cont.const_mul (fSupNorm f)).intervalIntegrable a b) fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s)]
      exact (mul_le_mul_of_nonneg_left
        (abs_le_fSupNorm hf ⟨ha.trans hs.1, hs.2.trans hb⟩) (hw_nn s)).trans_eq (mul_comm _ _)
  rw [intervalIntegral.integral_const_mul] at h2
  exact h1.trans h2

/-- Core bound for **Theorem 7.2** (`\ref{th:upBound}`): when `∫_0^1 f(s) ds = 0` and
`f ∈ C([0, 1])`, `|greenSolutionDeriv ε f x| ≤ ‖f‖_∞` for all `x ∈ [0, 1]`. -/
theorem abs_greenSolutionDeriv_le_fSupNorm {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |greenSolutionDeriv ε f x| ≤ fSupNorm f := by
  rw [greenSolutionDeriv_of_integral_eq_zero hf0 x]
  have hden : Real.exp (1 / ε) - 1 ≠ 0 := (exp_one_div_sub_one_pos hε).ne'
  have hpref_nn : 0 ≤ Real.exp (x / ε) / (Real.exp (1 / ε) - 1) :=
    div_nonneg (Real.exp_pos _).le (exp_one_div_sub_one_pos hε).le
  have hc1 : Continuous fun s ↦ (1 / ε) * Real.exp (-s / ε) := by fun_prop
  have hc2 : Continuous fun s ↦ (1 / ε) * Real.exp ((1 - s) / ε) := by fun_prop
  have hI1_eq : ∫ s in (0 : ℝ)..x, (1 / ε) * Real.exp (-s / ε) = 1 - Real.exp (-x / ε) := by
    have hprim : ∀ s ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t ↦ -Real.exp (-t / ε)) ((1 / ε) * Real.exp (-s / ε)) s := fun s _ ↦
      (hasDerivAt_neg_div_eps ε s).exp.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hc1.intervalIntegrable 0 x)]
    simp [neg_zero, zero_div, Real.exp_zero]; ring
  have hI2_eq : ∫ s in x..(1 : ℝ), (1 / ε) * Real.exp ((1 - s) / ε) =
      Real.exp ((1 - x) / ε) - 1 := by
    have hprim : ∀ s ∈ uIcc x (1 : ℝ), HasDerivAt (fun t ↦ -Real.exp ((1 - t) / ε))
        ((1 / ε) * Real.exp ((1 - s) / ε)) s := fun s _ ↦
      (hasDerivAt_one_sub_div_eps ε s).exp.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hc2.intervalIntegrable x 1)]
    simp [sub_self, zero_div, Real.exp_zero]; ring
  have hI1_le : |∫ s in (0 : ℝ)..x, (1 / ε) * Real.exp (-s / ε) * f s| ≤
      fSupNorm f * (1 - Real.exp (-x / ε)) :=
    (abs_integral_mul_le_fSupNorm hx.1 hc1 (fun _ ↦ by positivity) hf le_rfl hx.2
      (((hf.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1).continuousOn_mul
        hc1.continuousOn)).trans_eq (by rw [hI1_eq])
  have hI2_le : |∫ s in x..(1 : ℝ), (1 / ε) * Real.exp ((1 - s) / ε) * f s| ≤
      fSupNorm f * (Real.exp ((1 - x) / ε) - 1) :=
    (abs_integral_mul_le_fSupNorm hx.2 hc2 (fun _ ↦ by positivity) hf hx.1 le_rfl
      (((hf.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2).continuousOn_mul
        hc2.continuousOn)).trans_eq (by rw [hI2_eq])
  have htri : |((∫ s in (0 : ℝ)..x, (1 / ε) * Real.exp (-s / ε) * f s) +
        (∫ s in x..(1 : ℝ), (1 / ε) * Real.exp ((1 - s) / ε) * f s))| ≤
      fSupNorm f * ((1 - Real.exp (-x / ε)) + (Real.exp ((1 - x) / ε) - 1)) := by
    simpa only [← mul_add] using (abs_add_le _ _).trans (add_le_add hI1_le hI2_le)
  have hid : (Real.exp (x / ε) / (Real.exp (1 / ε) - 1)) *
      ((1 - Real.exp (-x / ε)) + (Real.exp ((1 - x) / ε) - 1)) = 1 := by
    rw [exp_neg_div_eq, exp_one_sub_div_eq]; field_simp [hden, Real.exp_ne_zero (x / ε)]; ring
  rw [abs_mul, abs_of_nonneg hpref_nn]
  exact (mul_le_mul_of_nonneg_left htri hpref_nn).trans_eq
    (by rw [← mul_assoc, mul_comm _ (fSupNorm f), mul_assoc, hid, mul_one])

/-- **Theorem 7.2** (`\ref{th:upBound}`) for `greenSolution ε f`: if `f ∈ C([0, 1])` has zero
average `∫_0^1 f(s) ds = 0`, then `|(greenSolution ε f)'(x)| ≤ ‖f‖_∞` for all `x ∈ [0, 1]`. -/
theorem upBound_greenSolution {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv (greenSolution ε f) x| ≤ fSupNorm f := by
  rw [(hasDerivAt_greenSolution hε hf hx).deriv]
  exact abs_greenSolutionDeriv_le_fSupNorm hε hf hf0 hx

/-- **Theorem 7.2** (`\ref{th:upBound}`) for any classical solution `IsClassicalSolution1D ε f u`:
`u` admits derivative `greenSolutionDeriv ε f x` within `[0, 1]` satisfying
`|derivWithin u (Icc 0 1) x| ≤ ‖f‖_∞` on `[0, 1]` and `|deriv u x| ≤ ‖f‖_∞` on `(0, 1)`. -/
theorem upBound_classical {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0)
    (hu : IsClassicalSolution1D ε f u) :
    (∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (greenSolutionDeriv ε f x) (Icc (0 : ℝ) 1) x ∧
        |derivWithin u (Icc (0 : ℝ) 1) x| ≤ fSupNorm f) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, |deriv u x| ≤ fSupNorm f) := by
  have heq := eqOn_Icc_greenSolution_of_isClassicalSolution1D hε hf hu
  have hwithin : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (greenSolutionDeriv ε f x) (Icc (0 : ℝ) 1) x ∧
        |derivWithin u (Icc (0 : ℝ) 1) x| ≤ fSupNorm f := fun x hx ↦ by
    have hdw := (hasDerivWithinAt_greenSolution hε hf hx).congr heq (heq hx)
    exact ⟨hdw, by
      rw [hdw.derivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx)]
      exact abs_greenSolutionDeriv_le_fSupNorm hε hf hf0 hx⟩
  refine ⟨hwithin, fun x hx ↦ ?_⟩
  rw [((hwithin x (Ioo_subset_Icc_self hx)).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
  exact abs_greenSolutionDeriv_le_fSupNorm hε hf hf0 (Ioo_subset_Icc_self hx)

/-- **Theorem 7.2** (`\ref{th:upBound}`) for the continuous representative `h01Rep u` of a weak
variational solution `IsVariational1D`. -/
theorem upBound_variational {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0)
    {u : H01} (hu : IsVariational1D ε ((memLp_unitInterval_of_continuousOn hf).toLp f) u) :
    (∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (h01Rep u) (greenSolutionDeriv ε f x) (Icc (0 : ℝ) 1) x ∧
        |derivWithin (h01Rep u) (Icc (0 : ℝ) 1) x| ≤ fSupNorm f) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, |deriv (h01Rep u) x| ≤ fSupNorm f) :=
  upBound_classical hε hf hf0 (isClassicalSolution1D_h01Rep_of_isVariational1D hε hf hu)

/-- **Corollary 7.3** (`\eqref{eq:upp}`) for any classical solution `IsClassicalSolution1D ε f u`:
under `∫_0^1 f(s) ds = 0`, `|u''(x)| ≤ (2 / ε) ‖f‖_∞` for all `x ∈ (0, 1)`. -/
theorem secondDerivBound_classical {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0)
    (hu : IsClassicalSolution1D ε f u) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |deriv (deriv u) x| ≤ (2 / ε) * fSupNorm f := by
  have hu' := (upBound_classical hε hf hf0 hu).2 x hx
  have hf' := abs_le_fSupNorm hf (Ioo_subset_Icc_self hx)
  rw [isClassicalSolution1D_def] at hu
  rw [(hu.2.2.2.2 x hx).deriv, abs_div, abs_of_pos hε]
  exact ((div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hu' hf')) hε.le).trans_eq
    (by ring))

/-- **Corollary 7.3** (`\eqref{eq:upp}`) for `greenSolution ε f`:
under `∫_0^1 f(s) ds = 0`, `|(greenSolution ε f)''(x)| ≤ (2 / ε) ‖f‖_∞` on `(0, 1)`. -/
theorem secondDerivBound_greenSolution {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |deriv (deriv (greenSolution ε f)) x| ≤ (2 / ε) * fSupNorm f :=
  secondDerivBound_classical hε hf hf0 (isClassicalSolution1D_greenSolution hε hf) hx

end Papers.arxiv_2302_07809

end
