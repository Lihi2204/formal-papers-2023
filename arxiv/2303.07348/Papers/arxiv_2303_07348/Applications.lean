module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07348.AnalyticFn
public import Papers.arxiv_2303_07348.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Section 3 Applications and Formalization Notes

This module formalizes the concrete nonlinearity verifications, multiplicative-noise reduction,
and source-divergence formalization notes in Section 3 (`Applications`) of Levajković, Pilipović,
Seleši, and Žigić, *Stochastic evolution equations with Wick-analytic nonlinearities*
(`arXiv:2303.07348`):

1. **Subsection 3.1 (Fujita–Gelfand exponential reaction-diffusion equation)**: entire Taylor
   coefficients for `a + b * Real.exp u`, derivative formula `b * Real.exp u`, exact PDE
   verification and spatial unboundedness of `u₀(t, x) = -2 * Real.log (1 + Real.exp (-x - t))`,
   plus formalization notes for `exp_series_drop_zero_ne`, `exp_series_drop_zero_at_zero_ne`
   (`main.tex:878`), and the stated propagator formula `fujitaPaperPropOne` (`main.tex:892-898`).
2. **Subsection 3.2 (Polynomial nonlinearities)**: entire Taylor coefficients and evaluation
   `a * u + b * u ^ n`, specialized to the Fisher–KPP, Allen–Cahn, and Newell–Whitehead–Segel
   reaction terms.
3. **Subsection 3.3 (Logarithmic nonlinearities)**: formalization notes showing that the Taylor
   series coefficients `(-1) ^ (n + 1) / n` of `log (1 + u)` fail `IsEntireCoeffSeq` by harmonic
   series divergence, and that `u ↦ u * Real.log |u|` (`main.tex:964`) is not differentiable at
   `0`.
4. **Subsection 3.4 (`cos u + cosh u` nonlinearity)**: repaired entire series
   `∑_{n ≥ 0} (2 / (4n)!) u^(4n)` evaluating to `Real.cos u + Real.cosh u`, and formalization
   note disproving the paper's unscaled series `∑_{n ≥ 0} (1 / (4n)!) u^(4n)` at `u = 0`.
5. **Subsection 3.5 (Reaction-diffusion with multiplicative noise `u ◇ W_t`)**: zero-mode
   vanishing (`wickConv_zero_eq_zero_of_right_zero`), strict lower-triangular reduction
   (`wickConv_eq_sum_strict_lt_of_right_zero`,
   `miLen_fst_lt_of_mem_antidiagonal_filter_snd_ne_zero`), and explicit unit-index white-noise
   expansion (`wickConv_eq_sum_miUnit_of_support_miLen_eq_one`).

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_07348

open scoped Topology
open Filter Set

private theorem real_hasSum_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x

section FujitaGelfand

/-- Taylor coefficient sequence of the affine-exponential nonlinearity `u ↦ a + b * Real.exp u`:
`0 ↦ a + b` and `n + 1 ↦ b / (n + 1)!`. -/
noncomputable def expLinearCoeff (a b : ℝ) : ℕ → ℝ
  | 0 => a + b
  | n + 1 => b / ((n + 1).factorial : ℝ)

theorem expLinearCoeff_def : expLinearCoeff = fun a b n ↦ match n with
    | 0 => a + b
    | n + 1 => b / ((n + 1).factorial : ℝ) := (rfl)

/-- Pointwise formula for `expLinearCoeff`. -/
theorem expLinearCoeff_apply (a b : ℝ) (n : ℕ) :
    expLinearCoeff a b n = match n with
      | 0 => a + b
      | n + 1 => b / ((n + 1).factorial : ℝ) := by
  cases n <;> rfl

@[simp]
theorem expLinearCoeff_zero (a b : ℝ) : expLinearCoeff a b 0 = a + b := (rfl)

@[simp]
theorem expLinearCoeff_succ (a b : ℝ) (n : ℕ) :
    expLinearCoeff a b (n + 1) = b / ((n + 1).factorial : ℝ) := (rfl)

/-- The affine-exponential coefficient sequence `expLinearCoeff a b` is entire on `ℝ`. -/
theorem isEntireCoeffSeq_expLinearCoeff (a b : ℝ) : IsEntireCoeffSeq (expLinearCoeff a b) := by
  rw [isEntireCoeffSeq_iff_forall_summable]; intro R hR
  rw [← summable_nat_add_iff 1]
  have hexp : Summable (fun n : ℕ ↦ |b| * (R ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
    ((summable_nat_add_iff 1).mpr (real_hasSum_exp R).summable).mul_left |b|
  refine hexp.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [expLinearCoeff_succ, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_mul_eq_mul_div,
    mul_div_assoc]

/-- Evaluation of `entireEval (expLinearCoeff a b)` at `u : ℝ` equals `a + b * Real.exp u`. -/
theorem entireEval_expLinearCoeff (a b u : ℝ) :
    entireEval (expLinearCoeff a b) u = a + b * Real.exp u := by
  rw [entireEval_apply]
  have hexp := real_hasSum_exp u
  have hsum_b : Summable (fun n : ℕ ↦ b * (u ^ n / (n.factorial : ℝ))) := hexp.summable.mul_left b
  have hsum_a : Summable (fun n : ℕ ↦ expLinearCoeff a b n * u ^ n) :=
    (isEntireCoeffSeq_expLinearCoeff a b).summable_mul_pow u
  have htail : (∑' n : ℕ, expLinearCoeff a b (n + 1) * u ^ (n + 1)) =
      ∑' n : ℕ, b * (u ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    congr 1; ext n; rw [expLinearCoeff_succ, div_mul_eq_mul_div, mul_div_assoc]
  have hb_eq : b * Real.exp u = b + ∑' n : ℕ, b * (u ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    have h0 := (hexp.mul_left b).tsum_eq.symm.trans hsum_b.tsum_eq_zero_add
    simpa using h0
  rw [hsum_a.tsum_eq_zero_add, htail, expLinearCoeff_zero, pow_zero, mul_one]
  linarith

private theorem derivCoeff_one_expLinearCoeff (a b : ℝ) :
    derivCoeff (expLinearCoeff a b) 1 = expLinearCoeff 0 b := by
  ext n; rw [derivCoeff_one, expLinearCoeff_succ, smul_eq_mul]
  cases n with
  | zero => simp [expLinearCoeff_zero]
  | succ m =>
    rw [expLinearCoeff_succ, Nat.factorial_succ]
    have hm : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm]

/-- First Lorch derivative of `entireEval (expLinearCoeff a b)` equals `b * Real.exp u`. -/
theorem entireDeriv_one_expLinearCoeff (a b u : ℝ) :
    entireDeriv (expLinearCoeff a b) 1 u = b * Real.exp u := by
  rw [entireDeriv_apply, derivCoeff_one_expLinearCoeff, entireEval_expLinearCoeff, zero_add]

/-- Zero-mode travelling-wave profile `u₀(t, x) = -2 * log (1 + exp (-x - t))` for the
1D Fujita–Gelfand reaction-diffusion equation with `a = 2, b = -2`. -/
noncomputable def fujitaZeroMode (t x : ℝ) : ℝ :=
  -2 * Real.log (1 + Real.exp (-x - t))

theorem fujitaZeroMode_def :
    fujitaZeroMode = fun t x ↦ -2 * Real.log (1 + Real.exp (-x - t)) := (rfl)

/-- Pointwise formula for `fujitaZeroMode`. -/
theorem fujitaZeroMode_apply (t x : ℝ) :
    fujitaZeroMode t x = -2 * Real.log (1 + Real.exp (-x - t)) := (rfl)

/-- Initial profile `fujitaZeroMode 0 x = -2 * log (1 + exp (-x))`. -/
theorem fujitaZeroMode_zero (x : ℝ) :
    fujitaZeroMode 0 x = -2 * Real.log (1 + Real.exp (-x)) := by
  simp [fujitaZeroMode_apply]

/-- Time derivative `∂_t u₀(t, x) = 2 * exp (-x - t) / (1 + exp (-x - t))`. -/
theorem hasDerivAt_fujitaZeroMode_t (t x : ℝ) :
    HasDerivAt (fun τ ↦ fujitaZeroMode τ x)
      (2 * Real.exp (-x - t) / (1 + Real.exp (-x - t))) t := by
  have h1 : HasDerivAt (fun τ ↦ -x - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (-x)
  have h2 : HasDerivAt (fun τ ↦ 1 + Real.exp (-x - τ)) (Real.exp (-x - t) * (-1)) t :=
    h1.exp.const_add 1
  have hpos : 1 + Real.exp (-x - t) ≠ 0 := by positivity
  have h3 := (h2.log hpos).const_mul (-2 : ℝ)
  have hfn : (fun τ ↦ (-2 : ℝ) * Real.log (1 + Real.exp (-x - τ))) =
      fun τ ↦ fujitaZeroMode τ x := by
    ext τ; simp [fujitaZeroMode_apply]
  rw [hfn] at h3
  convert h3 using 1; ring

/-- First spatial derivative `∂_x u₀(t, x) = 2 * exp (-x - t) / (1 + exp (-x - t))`. -/
theorem hasDerivAt_fujitaZeroMode_x (t x : ℝ) :
    HasDerivAt (fujitaZeroMode t)
      (2 * Real.exp (-x - t) / (1 + Real.exp (-x - t))) x := by
  have h1 : HasDerivAt (fun y ↦ -y - t) (-1) x := by
    simpa using (hasDerivAt_id x).neg.sub_const t
  have h2 : HasDerivAt (fun y ↦ 1 + Real.exp (-y - t)) (Real.exp (-x - t) * (-1)) x :=
    h1.exp.const_add 1
  have hpos : 1 + Real.exp (-x - t) ≠ 0 := by positivity
  have h3 := (h2.log hpos).const_mul (-2 : ℝ)
  have hfn : (fun y ↦ (-2 : ℝ) * Real.log (1 + Real.exp (-y - t))) = fujitaZeroMode t := by
    ext y; simp [fujitaZeroMode_apply]
  rw [hfn] at h3
  convert h3 using 1; ring

/-- Second spatial derivative `∂_xx u₀(t, x) = -2 * exp (-x - t) / (1 + exp (-x - t)) ^ 2`. -/
theorem hasDerivAt_deriv_fujitaZeroMode_x (t x : ℝ) :
    HasDerivAt (deriv (fujitaZeroMode t))
      (-2 * Real.exp (-x - t) / (1 + Real.exp (-x - t)) ^ 2) x := by
  have hfn : deriv (fujitaZeroMode t) =
      fun y ↦ 2 * Real.exp (-y - t) / (1 + Real.exp (-y - t)) := by
    ext y; exact (hasDerivAt_fujitaZeroMode_x t y).deriv
  rw [hfn]
  have h1 : HasDerivAt (fun y ↦ -y - t) (-1) x := by
    simpa using (hasDerivAt_id x).neg.sub_const t
  have hexp : HasDerivAt (fun y ↦ Real.exp (-y - t)) (Real.exp (-x - t) * (-1)) x := h1.exp
  have hnum : HasDerivAt (fun y ↦ 2 * Real.exp (-y - t)) (2 * (Real.exp (-x - t) * (-1))) x :=
    hexp.const_mul 2
  have hden : HasDerivAt (fun y ↦ 1 + Real.exp (-y - t)) (Real.exp (-x - t) * (-1)) x :=
    hexp.const_add 1
  have hpos : 1 + Real.exp (-x - t) ≠ 0 := by positivity
  convert hnum.div hden hpos using 1; field_simp [hpos]; ring

/-- `fujitaZeroMode` satisfies `∂_t u₀ = ∂_xx u₀ + 2 - 2 * exp u₀` identically on `ℝ × ℝ`. -/
theorem fujitaZeroMode_satisfies_pde (t x : ℝ) :
    deriv (fun τ ↦ fujitaZeroMode τ x) t =
      deriv (deriv (fujitaZeroMode t)) x + 2 - 2 * Real.exp (fujitaZeroMode t x) := by
  rw [(hasDerivAt_fujitaZeroMode_t t x).deriv, (hasDerivAt_deriv_fujitaZeroMode_x t x).deriv,
    fujitaZeroMode_apply]
  have hpos : 0 < 1 + Real.exp (-x - t) := by positivity
  have hexp_log : Real.exp (-2 * Real.log (1 + Real.exp (-x - t))) =
      ((1 + Real.exp (-x - t)) ^ 2)⁻¹ := by
    rw [show -2 * Real.log (1 + Real.exp (-x - t)) =
      -(Real.log (1 + Real.exp (-x - t)) + Real.log (1 + Real.exp (-x - t))) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log hpos]
    ring
  rw [hexp_log]
  have hne : 1 + Real.exp (-x - t) ≠ 0 := hpos.ne'
  field_simp [hne]; ring

/-- The initial zero-mode profile `x ↦ fujitaZeroMode 0 x` is unbounded on `ℝ`. -/
theorem fujitaZeroMode_unbounded :
    ¬ BddAbove (Set.range fun x ↦ |fujitaZeroMode 0 x|) := by
  rintro ⟨M, hM⟩
  let x : ℝ := -(|M| + 2)
  have hx : -x = |M| + 2 := by dsimp [x]; ring
  have hlt1 : Real.exp (-x) < 1 + Real.exp (-x) :=
    lt_add_of_pos_left (Real.exp (-x)) zero_lt_one
  have hlog : |M| + 2 < Real.log (1 + Real.exp (-x)) := by
    calc |M| + 2 = -x := hx.symm
      _ = Real.log (Real.exp (-x)) := (Real.log_exp (-x)).symm
      _ < Real.log (1 + Real.exp (-x)) := Real.log_lt_log (Real.exp_pos _) hlt1
  have habs : 2 * Real.log (1 + Real.exp (-x)) ≤ |fujitaZeroMode 0 x| := by
    rw [fujitaZeroMode_zero, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_abs_self (Real.log (1 + Real.exp (-x)))) zero_le_two
  have hle : |fujitaZeroMode 0 x| ≤ M := hM ⟨x, rfl⟩
  have hMle : M ≤ |M| := le_abs_self M
  have hMnonneg : 0 ≤ |M| := abs_nonneg M
  linarith

/-- Dropping the `n = 0` term from the exponential power series yields `Real.exp u - 1`. -/
theorem exp_series_drop_zero_eq (u : ℝ) :
    (∑' n : ℕ, (1 / ((n + 1).factorial : ℝ)) * u ^ (n + 1)) = Real.exp u - 1 := by
  have hexp := real_hasSum_exp u
  have h0 := hexp.summable.tsum_eq_zero_add
  rw [hexp.tsum_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
  have htail : (∑' n : ℕ, u ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      ∑' n : ℕ, (1 / ((n + 1).factorial : ℝ)) * u ^ (n + 1) := by
    congr 1; ext n; ring
  linarith

/-- Formalization note (source divergence) for Subsection 3.1 (`main.tex:878`): the paper writes
`e^{◊ u} = ∑_{n=1}^∞ (1 / n!) u^{◊ n}`, omitting the `n = 0` constant term `1`; at `u = 1`, the
truncated series equals `Real.exp 1 - 1 ≠ Real.exp 1`. -/
theorem exp_series_drop_zero_ne :
    (∑' n : ℕ, (1 / ((n + 1).factorial : ℝ)) * (1 : ℝ) ^ (n + 1)) ≠ Real.exp 1 := by
  rw [exp_series_drop_zero_eq]; linarith

/-- Formalization note (source divergence) for Subsection 3.1 (`main.tex:878`): at `u = 0`, the
truncated series `∑_{n=1}^∞ (1 / n!) 0^n` evaluates to `0 ≠ 1 = Real.exp 0`. -/
theorem exp_series_drop_zero_at_zero_ne :
    (∑' n : ℕ, (1 / ((n + 1).factorial : ℝ)) * (0 : ℝ) ^ (n + 1)) ≠ Real.exp 0 := by
  rw [exp_series_drop_zero_eq, Real.exp_zero]; norm_num

/-- Paper's stated propagator formula (`main.tex:892-898`) applied to `g ≡ 1`, since the
Gaussian heat integral of `1` is `1`: `exp (-2 * t * (1 + exp (-x - s)) ^ (-2 : ℝ))`. -/
noncomputable def fujitaPaperPropOne (t s x : ℝ) : ℝ :=
  Real.exp (-2 * t * (1 + Real.exp (-x - s)) ^ (-2 : ℝ))

theorem fujitaPaperPropOne_def :
    fujitaPaperPropOne = fun t s x ↦ Real.exp (-2 * t * (1 + Real.exp (-x - s)) ^ (-2 : ℝ)) :=
  (rfl)

/-- Pointwise formula for `fujitaPaperPropOne`. -/
theorem fujitaPaperPropOne_apply (t s x : ℝ) :
    fujitaPaperPropOne t s x = Real.exp (-2 * t * (1 + Real.exp (-x - s)) ^ (-2 : ℝ)) := (rfl)

/-- Formalization note (source divergence) for Subsection 3.1 (`main.tex:892-898`): the paper's
propagator formula violates `S(s, s) = I` at `s = 1, x = 0`, giving
`exp (-2 * (1 + exp (-1)) ^ (-2 : ℝ)) ≠ 1`. -/
theorem fujitaPaperPropOne_self_ne_one : fujitaPaperPropOne 1 1 0 ≠ 1 := by
  rw [fujitaPaperPropOne_apply]
  have hpos : 0 < (1 + Real.exp (-0 - 1)) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hneg : -2 * 1 * (1 + Real.exp (-0 - 1)) ^ (-2 : ℝ) < 0 := by linarith
  exact (Real.exp_lt_one_iff.mpr hneg).ne

private theorem fujitaPaperPropOne_s_zero_eq (t y : ℝ) :
    fujitaPaperPropOne t 0 y = Real.exp (-2 * t / (1 + Real.exp (-y)) ^ 2) := by
  rw [fujitaPaperPropOne_apply, sub_zero,
    Real.rpow_neg (by positivity : 0 ≤ 1 + Real.exp (-y)), Real.rpow_two, div_eq_mul_inv]

private theorem hasDerivAt_fujitaPaperPropOne_x (y : ℝ) :
    HasDerivAt (fujitaPaperPropOne 1 0)
      (-4 * Real.exp (-y) / (1 + Real.exp (-y)) ^ 3 * fujitaPaperPropOne 1 0 y) y := by
  have heq : fujitaPaperPropOne 1 0 = fun z : ℝ ↦ Real.exp (-2 / (1 + Real.exp (-z)) ^ 2) := by
    ext z; rw [fujitaPaperPropOne_s_zero_eq, mul_one]
  rw [heq]
  have hq : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp (-z)) (Real.exp (-y) * (-1)) y :=
    ((hasDerivAt_id y).neg.exp).const_add 1
  have hq2 : HasDerivAt (fun z : ℝ ↦ (1 + Real.exp (-z)) ^ 2)
      (2 * (1 + Real.exp (-y)) ^ 1 * (Real.exp (-y) * (-1))) y := hq.pow 2
  have hpos : 0 < 1 + Real.exp (-y) := by positivity
  have hdiv : HasDerivAt (fun z : ℝ ↦ (-2 : ℝ) / (1 + Real.exp (-z)) ^ 2)
      (-4 * Real.exp (-y) / (1 + Real.exp (-y)) ^ 3) y := by
    convert ((hasDerivAt_const y (-2 : ℝ)).div hq2 (pow_ne_zero 2 hpos.ne')) using 1
    field_simp [hpos.ne']; ring
  convert hdiv.exp using 1; rw [mul_comm]

/-- Formalization note (source divergence) for Subsection 3.1 (`main.tex:892-898`): the paper's
propagator formula violates `∂_t S(t,0)1 = (∂_{xx} - 2(1 + e^{-x-t})^{-2}) S(t,0)1` at
`(t, x) = (1, 0)`, where `∂_{xx}` vanishes and the coefficient `-2 * (1 + exp (-1)) ^ (-2)`
strictly differs from `-1 / 2`. -/
theorem fujitaPaperPropOne_ne_pde :
    deriv (fun τ ↦ fujitaPaperPropOne τ 0 0) 1 ≠
      deriv (deriv (fujitaPaperPropOne 1 0)) 0 -
        2 * (1 + Real.exp (-0 - 1)) ^ (-2 : ℝ) * fujitaPaperPropOne 1 0 0 := by
  have ht_fn : (fun τ : ℝ ↦ fujitaPaperPropOne τ 0 0) = fun τ ↦ Real.exp (-(1 / 2 : ℝ) * τ) := by
    ext τ; rw [fujitaPaperPropOne_s_zero_eq]; norm_num; ring_nf
  have hdt :
      deriv (fun τ ↦ fujitaPaperPropOne τ 0 0) 1 = -(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [ht_fn]
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * τ))
        (Real.exp (-(1 / 2 : ℝ) * 1) * (-(1 / 2 : ℝ))) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).const_mul (-(1 / 2 : ℝ))).exp)
    rw [hd.deriv]; ring
  have hdx_fn : deriv (fujitaPaperPropOne 1 0) =
      fun y : ℝ ↦ (-4 * Real.exp (-y) / (1 + Real.exp (-y)) ^ 3) * fujitaPaperPropOne 1 0 y := by
    ext y; exact (hasDerivAt_fujitaPaperPropOne_x y).deriv
  have hdxx : deriv (deriv (fujitaPaperPropOne 1 0)) 0 = 0 := by
    rw [hdx_fn]
    have hnum : HasDerivAt (fun y : ℝ ↦ -4 * Real.exp (-y)) (4 : ℝ) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).neg.exp).const_mul (-4 : ℝ)) using 1
      · simp
      · simp
    have hden : HasDerivAt (fun y : ℝ ↦ (1 + Real.exp (-y)) ^ 3) (-12 : ℝ) 0 := by
      have hq : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-y)) (-1 : ℝ) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).neg.exp).const_add 1) using 1
        · simp
        · simp
      convert hq.pow 3 using 1; norm_num
    have hquot : HasDerivAt (fun y : ℝ ↦ (-4 * Real.exp (-y)) / (1 + Real.exp (-y)) ^ 3)
        (-(1 / 4 : ℝ)) 0 := by
      convert hnum.div hden (by norm_num) using 1; norm_num
    have hf0 : HasDerivAt (fujitaPaperPropOne 1 0)
        (-(1 / 2 : ℝ) * fujitaPaperPropOne 1 0 0) 0 := by
      convert hasDerivAt_fujitaPaperPropOne_x 0 using 1; norm_num
    have hmul := hquot.mul hf0
    have hzero_eq : (-(1 / 4 : ℝ)) * fujitaPaperPropOne 1 0 0 +
        ((-4 * Real.exp (-0)) / (1 + Real.exp (-0)) ^ 3) *
          (-(1 / 2 : ℝ) * fujitaPaperPropOne 1 0 0) = 0 := by
      norm_num; ring
    rw [hzero_eq] at hmul
    exact hmul.deriv
  have hf100 : fujitaPaperPropOne 1 0 0 = Real.exp (-(1 / 2 : ℝ)) := by
    rw [fujitaPaperPropOne_s_zero_eq]; norm_num
  have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have hrpow_gt : (1 / 4 : ℝ) < (1 + Real.exp (-0 - 1)) ^ (-2 : ℝ) := by
    have hpos : 0 < 1 + Real.exp (-0 - 1) := by positivity
    rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div,
      inv_lt_inv₀ (by norm_num) (sq_pos_of_pos hpos)]
    have hexp_lt1 : Real.exp (-0 - 1) < 1 := by
      simp
    have hlt2 : 1 + Real.exp (-0 - 1) < 2 := by linarith
    nlinarith
  rw [hdt, hdxx, hf100]
  nlinarith

end FujitaGelfand

section PolynomialNonlinearities

/-- Taylor coefficient sequence for the binomial nonlinearity `u ↦ a * u + b * u ^ n`:
`1 ↦ a`, `n ↦ b` (summing to `a + b` if `n = 1`), and `0` elsewhere. -/
def polyNonlinCoeff (a b : ℝ) (n k : ℕ) : ℝ :=
  (if k = 1 then a else 0) + (if k = n then b else 0)

theorem polyNonlinCoeff_def :
    polyNonlinCoeff = fun a b n k ↦ (if k = 1 then a else 0) + (if k = n then b else 0) := (rfl)

/-- Pointwise formula for `polyNonlinCoeff`. -/
theorem polyNonlinCoeff_apply (a b : ℝ) (n k : ℕ) :
    polyNonlinCoeff a b n k = (if k = 1 then a else 0) + (if k = n then b else 0) := (rfl)

@[simp]
theorem polyNonlinCoeff_one (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    polyNonlinCoeff a b n 1 = a := by
  simp only [polyNonlinCoeff_apply, ↓reduceIte, add_eq_left, ite_eq_right_iff]
  omega

@[simp]
theorem polyNonlinCoeff_self (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    polyNonlinCoeff a b n n = b := by
  simp only [polyNonlinCoeff_apply, ↓reduceIte, add_eq_right, ite_eq_right_iff]
  omega

theorem polyNonlinCoeff_of_ne (a b : ℝ) {n k : ℕ} (hk1 : k ≠ 1) (hkn : k ≠ n) :
    polyNonlinCoeff a b n k = 0 := by
  simp [polyNonlinCoeff_apply, hk1, hkn]

/-- Every finite-support polynomial coefficient sequence `polyNonlinCoeff a b n` is entire. -/
theorem isEntireCoeffSeq_polyNonlinCoeff (a b : ℝ) (n : ℕ) :
    IsEntireCoeffSeq (polyNonlinCoeff a b n) := by
  rw [isEntireCoeffSeq_iff_forall_summable]; intro R _
  refine summable_of_ne_finset_zero (s := {1, n}) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [polyNonlinCoeff_of_ne a b hk.1 hk.2, norm_zero, zero_mul]

/-- Evaluation of `entireEval (polyNonlinCoeff a b n)` at `u : ℝ` equals `a * u + b * u ^ n`. -/
theorem entireEval_polyNonlinCoeff (a b : ℝ) (n : ℕ) (u : ℝ) :
    entireEval (polyNonlinCoeff a b n) u = a * u + b * u ^ n := by
  rw [entireEval_apply]
  have h1 : Summable (fun k : ℕ ↦ if k = 1 then a * u ^ k else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
      exfalso; exact hk (Finset.mem_singleton.mpr h)
  have h2 : Summable (fun k : ℕ ↦ if k = n then b * u ^ k else 0) :=
    summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
      exfalso; exact hk (Finset.mem_singleton.mpr h)
  have hsplit : (fun k : ℕ ↦ polyNonlinCoeff a b n k * u ^ k) =
      fun k : ℕ ↦ (if k = 1 then a * u ^ k else 0) + (if k = n then b * u ^ k else 0) := by
    ext k; simp only [polyNonlinCoeff_apply, add_mul, ite_mul, zero_mul]
  rw [hsplit, h1.tsum_add h2, tsum_ite_eq 1 (fun k ↦ a * u ^ k),
    tsum_ite_eq n (fun k ↦ b * u ^ k), pow_one]

/-- The Fisher–KPP nonlinearity `u - u ^ 2` (`a = 1, b = -1, n = 2`) has entire coefficients. -/
theorem isEntireCoeffSeq_fisherKPP : IsEntireCoeffSeq (polyNonlinCoeff 1 (-1) 2) :=
  isEntireCoeffSeq_polyNonlinCoeff 1 (-1) 2

/-- Evaluation of the Fisher–KPP power series equals `u - u ^ 2`. -/
theorem entireEval_fisherKPP (u : ℝ) :
    entireEval (polyNonlinCoeff 1 (-1) 2) u = u - u ^ 2 := by
  rw [entireEval_polyNonlinCoeff]; ring

/-- The Allen–Cahn nonlinearity `u - u ^ 3` (`a = 1, b = -1, n = 3`) has entire coefficients. -/
theorem isEntireCoeffSeq_allenCahn : IsEntireCoeffSeq (polyNonlinCoeff 1 (-1) 3) :=
  isEntireCoeffSeq_polyNonlinCoeff 1 (-1) 3

/-- Evaluation of the Allen–Cahn power series equals `u - u ^ 3`. -/
theorem entireEval_allenCahn (u : ℝ) :
    entireEval (polyNonlinCoeff 1 (-1) 3) u = u - u ^ 3 := by
  rw [entireEval_polyNonlinCoeff]; ring

/-- The Newell–Whitehead–Segel nonlinearity `a * u - b * u ^ n` (`a, b > 0, n ≥ 2`) has entire
coefficients. -/
theorem isEntireCoeffSeq_newellWhiteheadSegel (a b : ℝ) (n : ℕ) :
    IsEntireCoeffSeq (polyNonlinCoeff a (-b) n) :=
  isEntireCoeffSeq_polyNonlinCoeff a (-b) n

/-- Evaluation of the Newell–Whitehead–Segel power series equals `a * u - b * u ^ n`. -/
theorem entireEval_newellWhiteheadSegel (a b : ℝ) (n : ℕ) (u : ℝ) :
    entireEval (polyNonlinCoeff a (-b) n) u = a * u - b * u ^ n := by
  rw [entireEval_polyNonlinCoeff]; ring

end PolynomialNonlinearities

section LogarithmicNonlinearity

/-- Taylor coefficient sequence `0 ↦ 0`, `n + 1 ↦ (-1) ^ n / (n + 1)` of `log (1 + u)` from
Subsection 3.3. -/
noncomputable def logOneAddCoeff : ℕ → ℝ
  | 0 => 0
  | n + 1 => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)

theorem logOneAddCoeff_def : logOneAddCoeff = fun n ↦ match n with
    | 0 => 0
    | k + 1 => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) := (rfl)

/-- Pointwise formula for `logOneAddCoeff`. -/
theorem logOneAddCoeff_apply (n : ℕ) :
    logOneAddCoeff n = match n with
      | 0 => 0
      | k + 1 => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) := by
  cases n <;> rfl

@[simp]
theorem logOneAddCoeff_zero : logOneAddCoeff 0 = 0 := (rfl)

@[simp]
theorem logOneAddCoeff_succ (n : ℕ) :
    logOneAddCoeff (n + 1) = (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) := (rfl)

/-- Formalization note (source divergence) for Subsection 3.3: the Taylor series of `log (1 + u)`
has convergence radius `1` and does NOT satisfy `IsEntireCoeffSeq`, since
`‖a_{n+1}‖ * 1^{n+1} = 1 / (n + 1)` diverges by the harmonic series. -/
theorem not_isEntireCoeffSeq_logOneAddCoeff : ¬ IsEntireCoeffSeq logOneAddCoeff := by
  intro hent
  have hsum : Summable (fun n : ℕ ↦ ‖logOneAddCoeff (n + 1)‖ * (1 : ℝ) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (hent.summable_norm_mul_pow zero_le_one)
  have hharm : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
    convert hsum using 1; ext n
    rw [logOneAddCoeff_succ, one_pow, mul_one, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_one, one_pow, Nat.abs_cast]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm)

/-- Formalization note (source divergence) for Subsection 3.3 (`main.tex:964`): the function
`u ↦ u * Real.log |u|` is not differentiable at `0` (the difference quotient at `Real.exp (-M)`
is `-M → -∞`), so it cannot satisfy the entire-function hypothesis of Theorem 2.1. -/
theorem not_differentiableAt_mul_log_abs_zero :
    ¬ DifferentiableAt ℝ (fun u : ℝ ↦ u * Real.log |u|) 0 := by
  intro hdiff
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (t * Real.log |t| - 0)) (𝓝[≠] 0)
      (𝓝 (deriv (fun u : ℝ ↦ u * Real.log |u|) 0)) := by
    simpa [smul_eq_mul, zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope 1 one_pos
  let d : ℝ := deriv (fun u : ℝ ↦ u * Real.log |u|) 0
  let M : ℝ := max (|d| + 2) (-Real.log δ + 1)
  let t : ℝ := Real.exp (-M)
  have ht_pos : 0 < t := Real.exp_pos (-M)
  have ht_lt : t < δ := by
    have hlog : -M < Real.log δ := by linarith [le_max_right (|d| + 2) (-Real.log δ + 1)]
    calc t = Real.exp (-M) := rfl
      _ < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr hlog
      _ = δ := Real.exp_log hδ_pos
  have hdist : dist (t⁻¹ * (t * Real.log |t| - 0)) d < 1 :=
    hδ ht_pos.ne' (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt)
  have hval : t⁻¹ * (t * Real.log |t| - 0) = -M := by
    rw [sub_zero, abs_of_pos ht_pos, Real.log_exp, inv_mul_cancel_left₀ ht_pos.ne']
  rw [hval, Real.dist_eq] at hdist
  linarith [neg_le_abs d, (abs_lt.mp hdist).1, le_max_left (|d| + 2) (-Real.log δ + 1)]

end LogarithmicNonlinearity

section CosAddCoshNonlinearity

/-- Repaired Taylor coefficient sequence for `cos u + cosh u`: `2 / n!` when `4 ∣ n` and `0`
otherwise. -/
noncomputable def cosAddCoshCoeff (n : ℕ) : ℝ :=
  if 4 ∣ n then 2 / (n.factorial : ℝ) else 0

theorem cosAddCoshCoeff_def :
    cosAddCoshCoeff = fun n ↦ if 4 ∣ n then 2 / (n.factorial : ℝ) else 0 := (rfl)

/-- Pointwise formula for `cosAddCoshCoeff`. -/
theorem cosAddCoshCoeff_apply (n : ℕ) :
    cosAddCoshCoeff n = if 4 ∣ n then 2 / (n.factorial : ℝ) else 0 := (rfl)

@[simp]
theorem cosAddCoshCoeff_four_mul (m : ℕ) :
    cosAddCoshCoeff (4 * m) = 2 / ((4 * m).factorial : ℝ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right 4 m) h

theorem cosAddCoshCoeff_of_not_dvd {n : ℕ} (hn : ¬ 4 ∣ n) : cosAddCoshCoeff n = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- The repaired `cos u + cosh u` coefficient sequence `cosAddCoshCoeff` is entire on `ℝ`. -/
theorem isEntireCoeffSeq_cosAddCoshCoeff : IsEntireCoeffSeq cosAddCoshCoeff := by
  rw [isEntireCoeffSeq_iff_forall_summable]; intro R hR
  refine ((real_hasSum_exp R).summable.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) ?_
  intro n
  by_cases hn : 4 ∣ n
  · rw [cosAddCoshCoeff_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn h), Real.norm_eq_abs,
      abs_div, Nat.abs_ofNat, Nat.abs_cast, div_mul_eq_mul_div, mul_div_assoc]
  · rw [cosAddCoshCoeff_of_not_dvd hn, norm_zero, zero_mul]; positivity

/-- Evaluation of `entireEval cosAddCoshCoeff` at `u : ℝ` equals `Real.cos u + Real.cosh u`. -/
theorem entireEval_cosAddCoshCoeff (u : ℝ) :
    entireEval cosAddCoshCoeff u = Real.cos u + Real.cosh u := by
  rw [entireEval_apply]
  have hsum2 : HasSum
      (fun m : ℕ ↦ ((-1 : ℝ) ^ m + 1) * u ^ (2 * m) / ((2 * m).factorial : ℝ))
      (Real.cos u + Real.cosh u) := by
    convert (Real.hasSum_cos u).add (Real.hasSum_cosh u) using 1; ext m; ring
  have h4 : HasSum (fun k : ℕ ↦ cosAddCoshCoeff (4 * k) * u ^ (4 * k))
      (Real.cos u + Real.cosh u) := by
    have hinj := (Function.Injective.hasSum_iff (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
      (f := fun m : ℕ ↦ ((-1 : ℝ) ^ m + 1) * u ^ (2 * m) / ((2 * m).factorial : ℝ))
      fun m hm ↦ ?_).mpr hsum2
    · convert hinj using 1; ext k; dsimp only [Function.comp_apply]
      rw [cosAddCoshCoeff_four_mul]
      have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hmul : 2 * (2 * k) = 4 * k := by ring
      rw [hpow, hmul]; ring
    · obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd m
      · exfalso; exact hm ⟨k, (hk.trans (two_mul k).symm).symm⟩
      · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
  have hall : HasSum (fun n : ℕ ↦ cosAddCoshCoeff n * u ^ n) (Real.cos u + Real.cosh u) := by
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ (by norm_num : (4 : ℕ) ≠ 0))
      fun n hn ↦ ?_).mp h4
    rw [cosAddCoshCoeff_of_not_dvd (fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩), zero_mul]
  exact hall.tsum_eq

/-- Formalization note (source divergence) for Subsection 3.4: the paper's series
`∑_{n ≥ 0} (1 / (4n)!) u^(4n)` drops the factor of `2` and evaluates at `u = 0` to
`1 ≠ 2 = cos 0 + cosh 0`. -/
theorem cos_add_cosh_ne_paper_series :
    Real.cos 0 + Real.cosh 0 ≠ ∑' n : ℕ, (1 / ((4 * n).factorial : ℝ)) * (0 : ℝ) ^ (4 * n) := by
  have htsum : (∑' n : ℕ, (1 / ((4 * n).factorial : ℝ)) * (0 : ℝ) ^ (4 * n)) = 1 := by
    refine (tsum_eq_single 0 fun n hn ↦ ?_).trans (by simp)
    rw [zero_pow (Nat.mul_ne_zero (by norm_num) hn), mul_zero]
  rw [htsum]; norm_num

end CosAddCoshNonlinearity

section MultiplicativeNoise

/-- For any zero-mean chaos expansion `W` (`W 0 = 0`, such as white noise `W_t` in Subsection
3.5, `main.tex:993-997`), the zero-mode of the Wick product `u ◇ W` vanishes: `(u ◇ W)_0 = 0`. -/
theorem wickConv_zero_eq_zero_of_right_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    (u W : (ℕ →₀ ℕ) → R) (hW0 : W 0 = 0) :
    wickConv u W 0 = 0 := by
  rw [wickConv_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have h2 : p.2 = 0 :=
    ((Finsupp.add_eq_zero_iff p.1 p.2).mp (Finset.mem_antidiagonal.mp hp)).2
  rw [h2, hW0, mul_zero]

/-- When `W 0 = 0` (zero-mean multiplicative noise in Subsection 3.5), every nonzero contribution
to `(u ◇ W)_α` has `p.2 ≠ 0`, so `(u ◇ W)_α` reduces to the strictly filtered antidiagonal sum. -/
theorem wickConv_eq_sum_strict_lt_of_right_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    (u W : (ℕ →₀ ℕ) → R) (hW0 : W 0 = 0) (α : ℕ →₀ ℕ) :
    wickConv u W α =
      ∑ p ∈ (Finset.antidiagonal α).filter (fun p ↦ p.2 ≠ 0), u p.1 * W p.2 := by
  classical
  rw [wickConv_apply,
    ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal α) (fun p ↦ p.2 ≠ 0)]
  have hzero : ∑ p ∈ (Finset.antidiagonal α).filter (fun p ↦ ¬ p.2 ≠ 0), u p.1 * W p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have h2 : p.2 = 0 := not_not.mp (Finset.mem_filter.mp hp).2
    rw [h2, hW0, mul_zero]
  rw [hzero, add_zero]

/-- Every term `u p.1` appearing in the filtered sum of `wickConv_eq_sum_strict_lt_of_right_zero`
satisfies `miLen p.1 < miLen α` (keeping the propagator system lower-triangular). -/
theorem miLen_fst_lt_of_mem_antidiagonal_filter_snd_ne_zero {α : ℕ →₀ ℕ}
    {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)}
    (hp : p ∈ (Finset.antidiagonal α).filter (fun q ↦ q.2 ≠ 0)) :
    miLen p.1 < miLen α := by
  rcases Finset.mem_filter.mp hp with ⟨hadd, hne⟩
  rw [← Finset.mem_antidiagonal.mp hadd, miLen_add]
  exact Nat.lt_add_of_pos_right (miLen_pos_iff.mpr hne)

/-- For white noise `W` supported on unit multi-indices (`|β| = 1`, `main.tex:994`), `(u ◇ W)_α`
expands explicitly as `∑ k ∈ α.support, u (α - miUnit k) * W (miUnit k)`. -/
theorem wickConv_eq_sum_miUnit_of_support_miLen_eq_one {R : Type*} [NonUnitalNonAssocSemiring R]
    (u W : (ℕ →₀ ℕ) → R) (hW : ∀ β : ℕ →₀ ℕ, miLen β ≠ 1 → W β = 0) (α : ℕ →₀ ℕ) :
    wickConv u W α = ∑ k ∈ α.support, u (α - miUnit k) * W (miUnit k) := by
  classical
  have hW0 : W 0 = 0 := hW 0 (by simp)
  rw [wickConv_eq_sum_strict_lt_of_right_zero u W hW0 α]
  have hsub :
      ∑ p ∈ (Finset.antidiagonal α).filter (fun p ↦ p.2 ≠ 0), u p.1 * W p.2 =
        ∑ p ∈ (Finset.antidiagonal α).filter (fun p ↦ miLen p.2 = 1), u p.1 * W p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.antidiagonal α).filter (fun p ↦ p.2 ≠ 0)) (fun p ↦ miLen p.2 = 1)]
    have hzero :
        ∑ p ∈ ((Finset.antidiagonal α).filter (fun p ↦ p.2 ≠ 0)).filter
          (fun p ↦ ¬ miLen p.2 = 1), u p.1 * W p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [hW p.2 (Finset.mem_filter.mp hp).2, mul_zero]
    rw [hzero, add_zero, Finset.filter_filter]
    refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨fun ⟨hadd, _, h1⟩ ↦ ⟨hadd, h1⟩,
      fun ⟨hadd, h1⟩ ↦ ⟨hadd, miLen_pos_iff.mp (h1 ▸ Nat.one_pos), h1⟩⟩
  rw [hsub]
  symm
  refine Finset.sum_bij (fun k _ ↦ (α - miUnit k, miUnit k)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk
    have hk_le : miUnit k ≤ α := fun j ↦ by
      rw [miUnit_apply]
      split_ifs with h
      · subst h; exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
      · exact Nat.zero_le _
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, tsub_add_cancel_of_le hk_le,
      miLen_miUnit, and_self]
  · intro k₁ _ k₂ _ heq
    have h1 := congrArg (fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦ p.2 k₁) heq
    by_contra hne
    simp [miUnit_apply, Ne.symm hne] at h1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    obtain ⟨k, hk⟩ := miLen_eq_one_iff.mp hp.2
    refine ⟨k, Finsupp.mem_support_iff.mpr ?_, ?_⟩
    · have hle := congrArg (fun f : ℕ →₀ ℕ ↦ f k) hp.1
      simp only [Finsupp.coe_add, Pi.add_apply, hk, miUnit_apply, ↓reduceIte] at hle
      omega
    · have hfst : α - miUnit k = p.1 := by
        rw [← hp.1, hk]; ext j; simp
      exact Prod.ext hfst hk.symm

end MultiplicativeNoise

end Papers.arxiv_2303_07348
