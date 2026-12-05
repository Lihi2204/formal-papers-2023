module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Yaofeng Su,
   "Estimates of constants in the limit theorems for chaotic dynamical systems",
   arXiv:2306.15057 (v1), https://arxiv.org/abs/2306.15057. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2306_15057.MartingaleCoboundary

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Taylor Bounds, Martingale Moments, and Conditional Variance Decay

Formalizes under standard Lean axioms the complex and real exponential Taylor remainder bounds,
finite martingale $L^2$ and $L^3$ moment estimates, and conditional variance oscillation decay for
reverse martingale differences from Leonid A. Bunimovich and Yaofeng Su, *Estimates of constants in
the limit theorems for chaotic dynamical systems*, `arXiv:2306.15057v1`.

## Main declarations

- `norm_cexp_I_mul_sub_one_le`, `norm_cexp_I_mul_sub_linear_le`,
  `norm_cexp_I_mul_sub_quadratic_le`, `abs_exp_neg_sub_one_le`, `abs_exp_neg_sub_linear_le`:
  elementary complex and real exponential Taylor remainder bounds.
- `integral_cexp_I_mul_sub_one_le`, `integral_cexp_I_mul_add_sub_le`:
  characteristic function perturbation bounds for zero-mean perturbations.
- `integral_finset_sum_revMartingaleDiff_sq`, `integral_finset_sum_revMartingaleDiff_sq_le`,
  `integral_Ico_revMartingaleDiff_abs_pow_three_le`: finite martingale $L^2$ and $L^3$ moment
  estimates.
- `integral_abs_condExp_revMartingaleDiff_sq_le`, `condExp_block_sq_sub_ae_eq`:
  conditional variance oscillation decay for $\psi_k^2 \circ \sigma^k$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2306.15057v1`), Section 3
Proof of Theorem `\label{clt}` (lines 346–391).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2306_15057

/-! ### 1. Complex and real exponential Taylor remainder bounds -/

section ExponentialBounds

private lemma cexp_I_mul_ofReal (t x : ℝ) :
    Complex.I * (t : ℂ) * (x : ℂ) = Complex.I * ((t * x : ℝ) : ℂ) := by push_cast; ring

private lemma integral_ofReal_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : Integrable f ν) : ∫ x, (f x : ℂ) ∂ν = ((∫ x, f x ∂ν : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

private lemma hasDerivAt_cexp_I_mul (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * x))
      (Complex.I * Complex.exp (Complex.I * s)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
  exact ((Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).comp s h1).congr_deriv (by ring)

private lemma norm_cexp_I_mul (s : ℝ) : ‖Complex.exp (Complex.I * s)‖ = 1 := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

/-- First-order complex exponential Taylor bound $\|e^{i u} - 1\| \le |u|$ for
$u \in \mathbb{R}$. -/
theorem norm_cexp_I_mul_sub_one_le (u : ℝ) :
    ‖Complex.exp (Complex.I * u) - 1‖ ≤ |u| := by
  have hint : ∫ s in (0 : ℝ)..u, Complex.I * Complex.exp (Complex.I * s) =
      Complex.exp (Complex.I * u) - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_cexp_I_mul s)
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).const_mul
        Complex.I).intervalIntegrable 0 u)
  rw [← hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, norm_cexp_I_mul]).trans_eq ?_
  simp only [sub_zero, one_mul]

/-- Second-order complex exponential Taylor bound
$\|e^{i u} - (1 + i u)\| \le u^2 / 2$ for $u \in \mathbb{R}$. -/
theorem norm_cexp_I_mul_sub_linear_le (u : ℝ) :
    ‖Complex.exp (Complex.I * u) - (1 + Complex.I * u)‖ ≤ u ^ 2 / 2 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * s) - (1 + Complex.I * s)
  let g' : ℝ → ℂ := fun s ↦ Complex.I * (Complex.exp (Complex.I * s) - 1)
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) + Complex.I * (x : ℂ)) Complex.I s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).const_add (1 : ℂ)
    exact ((hasDerivAt_cexp_I_mul s).fun_sub hlin).congr_deriv (by dsimp only [g']; ring)
  have hint : ∫ s in (0 : ℝ)..u, g' s = g u := by
    simpa [g] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      ((((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const).const_mul Complex.I).intervalIntegrable 0 u)
  change ‖g u‖ ≤ u ^ 2 / 2; rw [← hint]; have hpt : ∀ s, ‖g' s‖ ≤ |s| := fun s ↦ by
    dsimp only [g']; rw [norm_mul, Complex.norm_I, one_mul]; exact norm_cexp_I_mul_sub_one_le s
  rcases le_or_gt 0 u with hu | hu
  · refine (intervalIntegral.norm_integral_le_of_norm_le hu (Eventually.of_forall fun s _ ↦ hpt s)
      (continuous_abs.intervalIntegrable 0 u)).trans_eq ?_
    rw [intervalIntegral.integral_congr fun s hs ↦ abs_of_nonneg (uIcc_of_le hu ▸ hs).1,
      integral_id]; simp
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le hu.le
      (Eventually.of_forall fun s _ ↦ hpt s) (continuous_abs.intervalIntegrable u 0)).trans_eq ?_
    rw [intervalIntegral.integral_congr fun s hs ↦ abs_of_nonpos (uIcc_of_le hu.le ▸ hs).2,
      intervalIntegral.integral_neg, integral_id]; simp; ring

/-- Third-order complex exponential Taylor bound
$\|e^{i u} - (1 + i u - u^2 / 2)\| \le |u|^3 / 6$ for $u \in \mathbb{R}$. -/
theorem norm_cexp_I_mul_sub_quadratic_le (u : ℝ) :
    ‖Complex.exp (Complex.I * u) - (1 + Complex.I * u - (u ^ 2 : ℝ) / 2)‖ ≤ |u| ^ 3 / 6 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * s) - (1 + Complex.I * s - (s ^ 2 : ℝ) / 2)
  let g' : ℝ → ℂ := fun s ↦ Complex.I * (Complex.exp (Complex.I * s) - (1 + Complex.I * s))
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) + Complex.I * (x : ℂ)) Complex.I s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).const_add (1 : ℂ)
    have h2 : HasDerivAt (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) / 2) (s : ℂ) s :=
      ((HasDerivAt.ofReal_comp (hasDerivAt_pow 2 s)).div_const 2).congr_deriv (by simp)
    exact ((hasDerivAt_cexp_I_mul s).fun_sub (h1.fun_sub h2)).congr_deriv
      (by dsimp only [g']; linear_combination (s : ℂ) * Complex.I_sq)
  have hint : ∫ s in (0 : ℝ)..u, g' s = g u := by
    simpa [g] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      ((((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).const_mul
        Complex.I).intervalIntegrable 0 u)
  change ‖g u‖ ≤ |u| ^ 3 / 6; rw [← hint]
  have hint_sq : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 / 2) volume 0 u :=
    ((continuous_id.pow 2).div_const 2).intervalIntegrable 0 u
  have hpt : ∀ s, ‖g' s‖ ≤ s ^ 2 / 2 := fun s ↦ by
    dsimp only [g']; rw [norm_mul, Complex.norm_I, one_mul]; exact norm_cexp_I_mul_sub_linear_le s
  rcases le_or_gt 0 u with hu | hu
  · refine (intervalIntegral.norm_integral_le_of_norm_le hu (Eventually.of_forall fun s _ ↦ hpt s)
      hint_sq).trans_eq ?_
    rw [intervalIntegral.integral_div, integral_pow, abs_of_nonneg hu]; norm_num; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le hu.le
      (Eventually.of_forall fun s _ ↦ hpt s) hint_sq.symm).trans_eq ?_
    rw [intervalIntegral.integral_div, integral_pow, abs_of_neg hu]; norm_num; ring

/-- First-order real exponential bound $|e^{-v} - 1| \le v$ for $v \ge 0$. -/
theorem abs_exp_neg_sub_one_le {v : ℝ} (hv : 0 ≤ v) :
    |Real.exp (-v) - 1| ≤ v := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)))]
  linarith [Real.add_one_le_exp (-v)]

/-- Second-order real exponential bound $|e^{-v} - (1 - v)| \le v^2 / 2$ for $v \ge 0$. -/
theorem abs_exp_neg_sub_linear_le {v : ℝ} (hv : 0 ≤ v) :
    |Real.exp (-v) - (1 - v)| ≤ v ^ 2 / 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (-v)])]
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s); let g' : ℝ → ℝ := fun s ↦ 1 - Real.exp (-s)
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
    exact (h1.fun_sub h2).congr_deriv (by dsimp only [g']; ring)
  have hg'_cont : Continuous g' := continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  have hint : ∫ s in (0 : ℝ)..v, g' s = g v := by
    simpa [g] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hg'_cont.intervalIntegrable 0 v)
  change g v ≤ v ^ 2 / 2; rw [← hint]
  refine (intervalIntegral.integral_mono_on hv (hg'_cont.intervalIntegrable 0 v)
    (continuous_id.intervalIntegrable 0 v) fun s _ ↦ ?_).trans_eq (by simp [integral_id])
  dsimp only [g']; simp only [id_eq]; linarith [Real.add_one_le_exp (-s)]

lemma integrable_cexp_I_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {X : α → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ))) μ :=
  Integrable.of_bound (((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).measurable.comp hX).aestronglyMeasurable) 1
    (Eventually.of_forall fun x ↦ by rw [cexp_I_mul_ofReal, norm_cexp_I_mul])

lemma integral_cexp_I_mul_sub_one_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ}
    (hX_meas : Measurable X) (hX_int : Integrable X μ) (hX2_int : Integrable (fun x ↦ X x ^ 2) μ)
    (hX_mean : ∫ x, X x ∂μ = 0) (t : ℝ) :
    ‖(∫ x, Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)) ∂μ) - 1‖ ≤
      t ^ 2 * (∫ x, X x ^ 2 ∂μ) / 2 := by
  have hint_exp := integrable_cexp_I_mul μ hX_meas t
  have hint_c : Integrable (fun x ↦ Complex.I * (t : ℂ) * (X x : ℂ)) μ :=
    (Complex.ofRealCLM.integrable_comp hX_int).const_mul _
  have hlin_val : ∫ x, ((1 : ℂ) + Complex.I * (t : ℂ) * (X x : ℂ)) ∂μ = 1 := by
    rw [integral_add (integrable_const (1 : ℂ)) hint_c, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_ofReal_eq hX_int, hX_mean]; simp
  rw [← hlin_val, ← integral_sub (f := fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)))
    (g := fun x ↦ (1 : ℂ) + Complex.I * (t : ℂ) * (X x : ℂ)) hint_exp
    ((integrable_const (1 : ℂ)).add hint_c)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hint_exp.sub ((integrable_const (1 : ℂ)).add hint_c)).norm
    (hX2_int.const_mul (t ^ 2 / 2)) fun x ↦ ?_).trans_eq (by rw [integral_const_mul]; ring)
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [cexp_I_mul_ofReal]
  exact (norm_cexp_I_mul_sub_linear_le (t * X x)).trans_eq (by ring)

lemma integral_cexp_I_mul_add_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X Y : α → ℝ}
    (hX_meas : Measurable X) (hY_meas : Measurable Y) (hY_int : Integrable Y μ)
    (hX2_int : Integrable (fun x ↦ X x ^ 2) μ) (hY2_int : Integrable (fun x ↦ Y x ^ 2) μ)
    (hXY_int : Integrable (fun x ↦ |X x| * |Y x|) μ) (hY_mean : ∫ x, Y x ∂μ = 0) (t : ℝ) :
    ‖(∫ x, Complex.exp (Complex.I * (t : ℂ) * ((X x + Y x : ℝ) : ℂ)) ∂μ) -
        (∫ x, Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)) ∂μ)‖ ≤
      t ^ 2 * Real.sqrt (∫ x, X x ^ 2 ∂μ) * Real.sqrt (∫ x, Y x ^ 2 ∂μ) +
        t ^ 2 * (∫ x, Y x ^ 2 ∂μ) / 2 := by
  have hint_XY := integrable_cexp_I_mul μ (hX_meas.add hY_meas) t
  have hint_X := integrable_cexp_I_mul μ hX_meas t
  have h1lin : Integrable (fun x ↦ Complex.I * (t : ℂ) * (Y x : ℂ)) μ :=
    (Complex.ofRealCLM.integrable_comp hY_int).const_mul _
  have hint_lin := Integrable.bdd_mul h1lin hint_X.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [cexp_I_mul_ofReal, norm_cexp_I_mul])
  let F₁ : α → ℂ := fun x ↦ Complex.exp (Complex.I * (t : ℂ) * ((X x + Y x : ℝ) : ℂ)) -
    Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)) * (1 + Complex.I * (t : ℂ) * (Y x : ℂ))
  let F₂ : α → ℂ := fun x ↦
    (Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)) - 1) * (Complex.I * (t : ℂ) * (Y x : ℂ))
  have hF₁_int : Integrable F₁ μ := by
    convert hint_XY.sub (hint_X.add hint_lin) using 1
    ext x; dsimp only [F₁, Pi.add_apply, Pi.sub_apply]; ring
  have hF₂_int : Integrable F₂ μ := by
    convert hint_lin.sub h1lin using 1; ext x; dsimp only [F₂, Pi.sub_apply]; ring
  have hdiff_eq : (∫ x, Complex.exp (Complex.I * (t : ℂ) * ((X x + Y x : ℝ) : ℂ)) ∂μ) -
      (∫ x, Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)) ∂μ) =
      (∫ x, F₁ x ∂μ) + (∫ x, F₂ x ∂μ) := by
    have hm : ∫ x, Complex.I * (t : ℂ) * (Y x : ℂ) ∂μ = 0 := by
      rw [integral_const_mul, integral_ofReal_eq hY_int, hY_mean]; simp
    have hXY' : Integrable (fun x ↦ Complex.exp (Complex.I * (t : ℂ) * ((X x + Y x : ℝ) : ℂ))) μ :=
      by simpa [Pi.add_apply] using hint_XY
    rw [← integral_add hF₁_int hF₂_int, ← integral_sub hXY' hint_X, ← sub_zero (∫ x, _ ∂μ),
      ← hm, ← integral_sub (f := fun x ↦ Complex.exp (Complex.I * (t : ℂ) * ((X x + Y x : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)))
        (g := fun x ↦ Complex.I * (t : ℂ) * (Y x : ℂ)) (hXY'.sub hint_X) h1lin]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [F₁, F₂]; ring)
  rw [hdiff_eq]; have hquad_bound : ‖∫ x, F₁ x ∂μ‖ ≤ t ^ 2 * (∫ x, Y x ^ 2 ∂μ) / 2 := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hF₁_int.norm
      (hY2_int.const_mul (t ^ 2 / 2)) fun x ↦ ?_).trans_eq (by rw [integral_const_mul]; ring))
    have hfac : F₁ x = Complex.exp (Complex.I * ((t * X x : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((t * Y x : ℝ) : ℂ)) -
          (1 + Complex.I * ((t * Y x : ℝ) : ℂ))) := by
      have he1 : Complex.I * (t : ℂ) * ((X x + Y x : ℝ) : ℂ) =
          Complex.I * ((t * X x : ℝ) : ℂ) + Complex.I * ((t * Y x : ℝ) : ℂ) := by push_cast; ring
      dsimp only [F₁]; rw [he1, Complex.exp_add, cexp_I_mul_ofReal, cexp_I_mul_ofReal]; ring
    rw [hfac, norm_mul, norm_cexp_I_mul, one_mul]
    exact (norm_cexp_I_mul_sub_linear_le (t * Y x)).trans_eq (by ring)
  have hcs : ∫ x, |X x| * |Y x| ∂μ ≤
      Real.sqrt (∫ x, X x ^ 2 ∂μ) * Real.sqrt (∫ x, Y x ^ 2 ∂μ) := by
    have hX2_nn : 0 ≤ ∫ x, X x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hY2_nn : 0 ≤ ∫ x, Y x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    set a := Real.sqrt (∫ x, Y x ^ 2 ∂μ); set b := Real.sqrt (∫ x, X x ^ 2 ∂μ)
    have h0 : 0 ≤ ∫ x, (a * |X x| - b * |Y x|) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have haX : Integrable (fun x ↦ a ^ 2 * X x ^ 2) μ := by
      simpa [Pi.smul_apply, smul_eq_mul] using hX2_int.const_mul (a ^ 2)
    have hbY : Integrable (fun x ↦ b ^ 2 * Y x ^ 2) μ := by
      simpa [Pi.smul_apply, smul_eq_mul] using hY2_int.const_mul (b ^ 2)
    have habXY : Integrable (fun x ↦ 2 * a * b * (|X x| * |Y x|)) μ := by
      simpa [Pi.smul_apply, smul_eq_mul] using hXY_int.const_mul (2 * a * b)
    simp_rw [show ∀ x, (a * |X x| - b * |Y x|) ^ 2 =
        (a ^ 2 * X x ^ 2 + b ^ 2 * Y x ^ 2) - 2 * a * b * (|X x| * |Y x|) from fun x ↦ by
      rw [← sq_abs (X x), ← sq_abs (Y x)]; ring] at h0
    rw [integral_sub (f := fun x ↦ a ^ 2 * X x ^ 2 + b ^ 2 * Y x ^ 2)
        (g := fun x ↦ 2 * a * b * (|X x| * |Y x|)) (haX.add hbY) habXY,
      integral_add (f := fun x ↦ a ^ 2 * X x ^ 2) (g := fun x ↦ b ^ 2 * Y x ^ 2) haX hbY,
      integral_const_mul, integral_const_mul, integral_const_mul,
      Real.sq_sqrt hY2_nn, Real.sq_sqrt hX2_nn] at h0
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ x, Y x ^ 2 ∂μ)) with ha0 | ha_pos
    · have hY0 : ∫ x, Y x ^ 2 ∂μ = 0 := by
        have hsq : a ^ 2 = 0 := by dsimp [a]; rw [← ha0]; norm_num
        rwa [Real.sq_sqrt hY2_nn] at hsq
      rw [integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        hY2_int).mp hY0).mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx])]; positivity
    · rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ x, X x ^ 2 ∂μ)) with hb0 | hb_pos
      · have hX0 : ∫ x, X x ^ 2 ∂μ = 0 := by
          have hsq : b ^ 2 = 0 := by dsimp [b]; rw [← hb0]; norm_num
          rwa [Real.sq_sqrt hX2_nn] at hsq
        rw [integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          hX2_int).mp hX0).mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx])]; positivity
      · have : 0 < 2 * a * b := by positivity
        rw [← Real.sq_sqrt hY2_nn, ← Real.sq_sqrt hX2_nn] at h0
        nlinarith
  have hcross_bound : ‖∫ x, F₂ x ∂μ‖ ≤
      t ^ 2 * Real.sqrt (∫ x, X x ^ 2 ∂μ) * Real.sqrt (∫ x, Y x ^ 2 ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hF₂_int.norm
      (hXY_int.const_mul (t ^ 2)) fun x ↦ ?_).trans ?_)
    · dsimp only [F₂]; rw [norm_mul, cexp_I_mul_ofReal, norm_mul, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (norm_cexp_I_mul_sub_one_le (t * X x))
        (by positivity)).trans_eq ?_
      rw [abs_mul, ← sq_abs t]; ring
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg t)).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add hquad_bound hcross_bound)).trans_eq (by ring)

end ExponentialBounds

/-! ### 2. Finite martingale $L^2$ orthogonality and $L^3$ moment bounds -/

section MartingaleMoments

private lemma integral_const_prob {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] (c : ℝ) : ∫ _ : α, c ∂ν = c := by
  rw [integral_const, probReal_univ, one_smul]

lemma integrable_shift_cont {S : Type*} [Finite S] (μ : Measure (ShiftSpace S))
    [IsProbabilityMeasure μ] {f : ShiftSpace S → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_sq_le_of_abs_le {S : Type*} [Finite S] {μ : Measure (ShiftSpace S)}
    [IsProbabilityMeasure μ] {f : ShiftSpace S → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ x, |f x| ≤ B) : ∫ x, f x ^ 2 ∂μ ≤ B ^ 2 := by
  refine (integral_mono (integrable_shift_cont μ (hf.pow 2)) (integrable_const (B ^ 2))
    fun x ↦ ?_).trans_eq (integral_const_prob _)
  change f x ^ 2 ≤ B ^ 2
  rw [← sq_abs (f x)]; exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hB]; exact hbd x)

lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, ∑ i ∈ s, f i x ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma norm_integral_real_mul_complex_le {α : Type*} {m m₀ : MeasurableSpace α}
    {ν : Measure α} [IsProbabilityMeasure ν] (hm : m ≤ m₀) {Δ : α → ℝ} {Z : α → ℂ}
    (hΔ_int : Integrable Δ ν) (hZ_meas : StronglyMeasurable[m] Z) (hZ_bd : ∀ x, ‖Z x‖ ≤ 1) :
    ‖∫ x, (Δ x : ℂ) * Z x ∂ν‖ ≤ 2 * ∫ x, |ν[Δ | m] x| ∂ν := by
  have hmul_c : ∀ (W : α → ℝ), StronglyMeasurable[m] W → (∀ x, |W x| ≤ 1) →
      Integrable (fun x ↦ Δ x * W x) ν := fun W hW hWbd ↦ by
    have hcomm : (fun x ↦ Δ x * W x) = fun x ↦ W x * Δ x := funext fun _ ↦ mul_comm _ _
    rw [hcomm]; exact Integrable.bdd_mul hΔ_int (hW.mono hm).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hWbd x))
  have hreal_bd : ∀ (W : α → ℝ), StronglyMeasurable[m] W → (∀ x, |W x| ≤ 1) →
      |∫ x, Δ x * W x ∂ν| ≤ ∫ x, |ν[Δ | m] x| ∂ν := fun W hW hWbd ↦ by
    rw [← integral_condExp hm]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae integrable_condExp.abs
      integrable_condExp.abs ?_)
    have hpull := condExp_mul_of_stronglyMeasurable_right hW
      (by simpa [Pi.mul_def] using hmul_c W hW hWbd) hΔ_int
    refine hpull.mono fun x hx ↦ ?_
    change |ν[Δ * W | m] x| ≤ |ν[Δ | m] x|
    rw [hx, Pi.mul_apply, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hWbd x)
  have hre_meas := Complex.continuous_re.comp_stronglyMeasurable hZ_meas
  have him_meas := Complex.continuous_im.comp_stronglyMeasurable hZ_meas
  have hre_bd : ∀ x, |(Z x).re| ≤ 1 := fun x ↦ (Complex.abs_re_le_norm (Z x)).trans (hZ_bd x)
  have him_bd : ∀ x, |(Z x).im| ≤ 1 := fun x ↦ (Complex.abs_im_le_norm (Z x)).trans (hZ_bd x)
  have hsplit : ∀ x, (Δ x : ℂ) * Z x =
      ((Δ x * (Z x).re : ℝ) : ℂ) + Complex.I * ((Δ x * (Z x).im : ℝ) : ℂ) := fun x ↦ by
    conv_lhs => rw [← Complex.re_add_im (Z x)]
    simp only [Complex.ofReal_mul]; ring
  simp_rw [hsplit]
  rw [integral_add (f := fun x ↦ ((Δ x * (Z x).re : ℝ) : ℂ))
      (g := fun x ↦ Complex.I * ((Δ x * (Z x).im : ℝ) : ℂ))
      (Complex.ofRealCLM.integrable_comp (hmul_c _ hre_meas hre_bd))
      ((Complex.ofRealCLM.integrable_comp (hmul_c _ him_meas him_bd)).const_mul Complex.I),
    integral_const_mul, integral_ofReal_eq (hmul_c _ hre_meas hre_bd),
    integral_ofReal_eq (hmul_c _ him_meas him_bd)]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [hreal_bd _ hre_meas hre_bd, hreal_bd _ him_meas him_bd]

lemma integral_real_mul_complex_zero_of_condExp_eq_zero {α : Type*}
    {m m₀ : MeasurableSpace α} {ν : Measure α} [IsProbabilityMeasure ν] (hm : m ≤ m₀)
    {X : α → ℝ} {Z : α → ℂ} (hX_int : Integrable X ν) (hZ_meas : StronglyMeasurable[m] Z)
    (hZ_bd : ∀ x, ‖Z x‖ ≤ 1) (hce : ν[X | m] =ᵐ[ν] 0) :
    ∫ x, (X x : ℂ) * Z x ∂ν = 0 := by
  have hbd := norm_integral_real_mul_complex_le hm hX_int hZ_meas hZ_bd
  have hz : ∫ x, |ν[X | m] x| ∂ν = 0 := by
    have h0 : (fun x ↦ |ν[X | m] x|) =ᵐ[ν] fun _ ↦ (0 : ℝ) :=
      hce.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; simp
    rw [integral_congr_ae h0, integral_const, smul_eq_mul, mul_zero]
  rw [hz, mul_zero] at hbd; exact norm_le_zero_iff.mp hbd

variable {S : Type*} [Fintype S]

lemma stronglyMeasurable_revMartingaleDiff_comp {ϕ_p ϕ : ShiftSpace S → ℝ}
    (hcont : Continuous ϕ_p) (hϕ : Continuous ϕ) {m k : ℕ} (hmk : m ≤ k) :
    StronglyMeasurable[revFiltration S m]
      (fun x ↦ revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) :=
  (Measurable.mono ((measurable_revMartingaleDiff hcont hϕ k).comp
    (comap_measurable (leftShift^[k]))) (antitone_revFiltration S hmk) le_rfl).stronglyMeasurable

private lemma condExp_revMartingaleDiff_mul_eq_zero {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) {j k m : ℕ} (hjk : j < k)
    (hjm : j + 1 ≤ m) :
    μ[fun x ↦ revMartingaleDiff ϕ_p ϕ j (leftShift^[j] x) *
      revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) | revFiltration S m] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hμ.1
  have hψj : Continuous fun x ↦ revMartingaleDiff ϕ_p ϕ j (leftShift^[j] x) :=
    (continuous_revMartingaleDiff hcont hϕ j).comp (continuous_leftShift.iterate j)
  have hψk : Continuous fun x ↦ revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) :=
    (continuous_revMartingaleDiff hcont hϕ k).comp (continuous_leftShift.iterate k)
  have hpull := condExp_mul_of_stronglyMeasurable_right
    (stronglyMeasurable_revMartingaleDiff_comp hcont hϕ (by omega : j + 1 ≤ k))
    (integrable_shift_cont μ (hψj.mul hψk)) (integrable_shift_cont μ hψj)
  have hbase : μ[fun x ↦ revMartingaleDiff ϕ_p ϕ j (leftShift^[j] x) *
      revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) | revFiltration S (j + 1)] =ᵐ[μ] 0 := by
    filter_upwards [hpull, condExp_revMartingaleDiff_comp_eq_zero hcont hnorm hμ hϕ j] with x h1 h2
    change μ[(fun x ↦ revMartingaleDiff ϕ_p ϕ j (leftShift^[j] x)) *
      (fun x ↦ revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) | revFiltration S (j + 1)] x = 0
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, zero_mul]
  exact ((condExp_condExp_of_le (antitone_revFiltration S hjm)
    (revFiltration_le S (j + 1))).symm.trans (condExp_congr_ae hbase)).trans
    (EventuallyEq.of_eq condExp_zero)

private lemma integral_revMartingaleDiff_comp_mul_eq_zero {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) {j k : ℕ} (hjk : j < k) :
    ∫ x, revMartingaleDiff ϕ_p ϕ j (leftShift^[j] x) *
      revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hμ.1; rw [← integral_condExp (revFiltration_le S (j + 1)),
    integral_congr_ae (condExp_revMartingaleDiff_mul_eq_zero hcont hnorm hμ hϕ hjk le_rfl)]; simp

lemma integral_finset_sum_revMartingaleDiff_sq {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (I : Finset ℕ) :
    ∫ x, (∑ k ∈ I, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 2 ∂μ =
      ∑ k ∈ I, ∫ x, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) ^ 2 ∂μ := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hψa : Continuous fun x ↦ revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) :=
      (continuous_revMartingaleDiff hcont hϕ a).comp (continuous_leftShift.iterate a)
    have hS : Continuous fun x ↦ ∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) :=
      continuous_finset_sum' s _ fun k _ ↦
        (continuous_revMartingaleDiff hcont hϕ k).comp (continuous_leftShift.iterate k)
    have hi1 : Integrable (fun x ↦ revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) ^ 2) μ :=
      integrable_shift_cont μ (hψa.pow 2)
    have hi2 : Integrable (fun x ↦ (∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 2) μ :=
      integrable_shift_cont μ (hS.pow 2)
    have hi3 : Integrable (fun x ↦ 2 * (revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) *
        ∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x))) μ :=
      (integrable_shift_cont μ (hψa.mul hS)).const_mul 2
    have hsq_eq : ∀ x, (revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) +
        ∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 2 =
        (revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) ^ 2 +
          (∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 2) +
          2 * (revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) *
            ∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) := fun _ ↦ by ring
    simp_rw [Finset.sum_insert ha, hsq_eq]
    rw [integral_add (f := fun x ↦ revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) ^ 2 +
          (∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 2)
        (g := fun x ↦ 2 * (revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) *
          ∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x))) (hi1.add hi2) hi3,
      integral_add (f := fun x ↦ revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) ^ 2)
        (g := fun x ↦ (∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 2) hi1 hi2,
      integral_const_mul, ih]
    have horth : ∫ x, revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) *
        ∑ k ∈ s, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) ∂μ = 0 := by
      simp_rw [Finset.mul_sum]
      rw [integral_finset_sum_real s
        (fun k x ↦ revMartingaleDiff ϕ_p ϕ a (leftShift^[a] x) *
          revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x))
        fun k _ ↦ integrable_shift_cont μ
          (hψa.mul ((continuous_revMartingaleDiff hcont hϕ k).comp
            (continuous_leftShift.iterate k)))]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases lt_or_gt_of_ne (fun h : a = k ↦ ha (h ▸ hk)) with hlt | hgt
      · exact integral_revMartingaleDiff_comp_mul_eq_zero hcont hnorm hμ hϕ hlt
      · simpa only [mul_comm] using
          integral_revMartingaleDiff_comp_mul_eq_zero hcont hnorm hμ hϕ hgt
    rw [horth, mul_zero, add_zero]

lemma integral_finset_sum_revMartingaleDiff_sq_le {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (I : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ k ∈ I, ∀ x, |revMartingaleDiff ϕ_p ϕ k x| ≤ B) :
    ∫ x, (∑ k ∈ I, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 2 ∂μ ≤
      (I.card : ℝ) * B ^ 2 := by
  have : IsProbabilityMeasure μ := hμ.1
  rw [integral_finset_sum_revMartingaleDiff_sq hcont hnorm hμ hϕ I]
  exact (Finset.sum_le_sum fun k hk ↦ integral_sq_le_of_abs_le
    ((continuous_revMartingaleDiff hcont hϕ k).comp (continuous_leftShift.iterate k)) hB
    fun x ↦ hbd k hk _).trans_eq (by simp)

private lemma integral_Ico_revMartingaleDiff_pow_four_le {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (a r : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ k ∈ Finset.Ico a (a + r), ∀ x, |revMartingaleDiff ϕ_p ϕ k x| ≤ B) :
    ∫ x, (∑ k ∈ Finset.Ico a (a + r), revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 4 ∂μ ≤
      4 * (r : ℝ) ^ 2 * B ^ 4 := by
  have : IsProbabilityMeasure μ := hμ.1
  suffices h : ∀ j ≤ r, ∫ x, (∑ k ∈ Finset.Ico (a + (r - j)) (a + r),
      revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 4 ∂μ ≤ 4 * (j : ℝ) ^ 2 * B ^ 4 by
    simpa using h r le_rfl
  intro j hj; induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ r := Nat.le_of_succ_le hj; set idx : ℕ := a + (r - (j + 1))
    have hidx_mem : idx ∈ Finset.Ico a (a + r) := by simp only [idx, Finset.mem_Ico]; omega
    have hIco_eq : Finset.Ico (a + (r - (j + 1))) (a + r) =
        insert idx (Finset.Ico (a + (r - j)) (a + r)) := by
      ext k; simp only [idx, Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_mem : idx ∉ Finset.Ico (a + (r - j)) (a + r) := by
      simp only [idx, Finset.mem_Ico]; omega
    let Y : ShiftSpace S → ℝ := fun x ↦ revMartingaleDiff ϕ_p ϕ idx (leftShift^[idx] x)
    let U : ShiftSpace S → ℝ := fun x ↦
      ∑ k ∈ Finset.Ico (a + (r - j)) (a + r), revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)
    have hY_cont : Continuous Y :=
      (continuous_revMartingaleDiff hcont hϕ idx).comp (continuous_leftShift.iterate idx)
    have hU_cont : Continuous U := continuous_finset_sum' _ _ fun k _ ↦
      (continuous_revMartingaleDiff hcont hϕ k).comp (continuous_leftShift.iterate k)
    have hU_meas : StronglyMeasurable[revFiltration S (idx + 1)] U :=
      Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ stronglyMeasurable_revMartingaleDiff_comp
        hcont hϕ (by simp only [Finset.mem_Ico] at hk; omega)
    have hU3Y_zero : ∫ x, U x ^ 3 * Y x ∂μ = 0 := by
      rw [← integral_condExp (revFiltration_le S (idx + 1))]
      have hpull := condExp_mul_of_stronglyMeasurable_left (hU_meas.pow 3)
        (integrable_shift_cont μ ((hU_cont.pow 3).mul hY_cont)) (integrable_shift_cont μ hY_cont)
      have hzero : μ[fun x ↦ U x ^ 3 * Y x | revFiltration S (idx + 1)] =ᵐ[μ] 0 := by
        filter_upwards [hpull, condExp_revMartingaleDiff_comp_eq_zero hcont hnorm hμ hϕ idx]
          with x hx1 hx2
        dsimp only [Y] at hx1 hx2 ⊢
        change μ[U ^ 3 * Y | revFiltration S (idx + 1)] x = 0
        rw [hx1, Pi.mul_apply, hx2, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hzero]; simp
    have hpt_alg : ∀ x, (Y x + U x) ^ 4 ≤
        (U x ^ 4 + 4 * (U x ^ 3 * Y x) + 8 * B ^ 2 * U x ^ 2) + 3 * B ^ 4 := fun x ↦ by
      have hY_le : Y x ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (Y x)]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hB]; exact hbd idx hidx_mem _)
      have hY4_le : Y x ^ 4 ≤ B ^ 4 :=
        (show Y x ^ 4 = Y x ^ 2 * Y x ^ 2 by ring).trans_le
          ((mul_self_le_mul_self (sq_nonneg _) hY_le).trans_eq (by ring : B ^ 2 * B ^ 2 = B ^ 4))
      have : 0 ≤ 2 * Y x ^ 2 * (U x - Y x) ^ 2 := by positivity
      have : U x ^ 2 * Y x ^ 2 ≤ B ^ 2 * U x ^ 2 := by nlinarith [sq_nonneg (U x)]
      have : (Y x + U x) ^ 4 = U x ^ 4 + 4 * (U x ^ 3 * Y x) + 6 * (U x ^ 2 * Y x ^ 2) +
          4 * (U x * Y x ^ 3) + Y x ^ 4 := by ring
      linarith
    have hU2_le : ∫ x, U x ^ 2 ∂μ ≤ (j : ℝ) * B ^ 2 := by
      have hcard : (Finset.Ico (a + (r - j)) (a + r)).card = j := by rw [Nat.card_Ico]; omega
      simpa [U, hcard] using integral_finset_sum_revMartingaleDiff_sq_le hcont hnorm hμ hϕ
        (Finset.Ico (a + (r - j)) (a + r)) hB fun k hk x ↦
          hbd k (by simp only [Finset.mem_Ico] at hk ⊢; omega) x
    have hi1 : Integrable (fun x ↦ U x ^ 4) μ := integrable_shift_cont μ (hU_cont.pow 4)
    have hi2 : Integrable (fun x ↦ 4 * (U x ^ 3 * Y x)) μ :=
      (integrable_shift_cont μ ((hU_cont.pow 3).mul hY_cont)).const_mul 4
    have hi3 : Integrable (fun x ↦ 8 * B ^ 2 * U x ^ 2) μ :=
      (integrable_shift_cont μ (hU_cont.pow 2)).const_mul (8 * B ^ 2)
    have hsum_int : Integrable (fun x ↦
        (U x ^ 4 + 4 * (U x ^ 3 * Y x) + 8 * B ^ 2 * U x ^ 2) + 3 * B ^ 4) μ :=
      ((hi1.add hi2).add hi3).add (integrable_const (3 * B ^ 4))
    have hsum_eq : (fun x ↦ (∑ k ∈ Finset.Ico (a + (r - (j + 1))) (a + r),
        revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)) ^ 4) = fun x ↦ (Y x + U x) ^ 4 := by
      ext x; dsimp only [Y, U]; rw [hIco_eq, Finset.sum_insert hnot_mem]
    rw [hsum_eq]; refine (integral_mono (integrable_shift_cont μ ((hY_cont.add hU_cont).pow 4))
      hsum_int hpt_alg).trans ?_
    rw [integral_add (f := fun x ↦ (U x ^ 4 + 4 * (U x ^ 3 * Y x)) + 8 * B ^ 2 * U x ^ 2)
        (g := fun _ ↦ 3 * B ^ 4) ((hi1.add hi2).add hi3) (integrable_const _),
      integral_add (f := fun x ↦ U x ^ 4 + 4 * (U x ^ 3 * Y x))
        (g := fun x ↦ 8 * B ^ 2 * U x ^ 2) (hi1.add hi2) hi3,
      integral_add (f := fun x ↦ U x ^ 4) (g := fun x ↦ 4 * (U x ^ 3 * Y x)) hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_prob, hU3Y_zero, mul_zero, add_zero]
    have h1 := ih hj'; have h2 : 8 * B ^ 2 * ∫ x, U x ^ 2 ∂μ ≤ 8 * (j : ℝ) * B ^ 4 :=
      (mul_le_mul_of_nonneg_left hU2_le (by positivity)).trans_eq (by ring)
    have : 0 ≤ B ^ 4 := by positivity
    push_cast; linarith

lemma integral_Ico_revMartingaleDiff_abs_pow_three_le {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (a r : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ k ∈ Finset.Ico a (a + r), ∀ x, |revMartingaleDiff ϕ_p ϕ k x| ≤ B) :
    ∫ x, |∑ k ∈ Finset.Ico a (a + r), revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)| ^ 3 ∂μ ≤
      2 * (r : ℝ) ^ (3 / 2 : ℝ) * B ^ 3 := by
  have : IsProbabilityMeasure μ := hμ.1
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hzero : ∀ x, |∑ k ∈ Finset.Ico a (a + r),
        revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)| ^ 3 = 0 := fun x ↦ by
      simp [Finset.sum_eq_zero fun k hk ↦ abs_nonpos_iff.mp (hbd k hk _)]
    simp [hzero]
  let W : ShiftSpace S → ℝ := fun x ↦
    ∑ k ∈ Finset.Ico a (a + r), revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x)
  have hW_cont : Continuous W := continuous_finset_sum' _ _ fun k _ ↦
    (continuous_revMartingaleDiff hcont hϕ k).comp (continuous_leftShift.iterate k)
  have hW2_le : ∫ x, W x ^ 2 ∂μ ≤ (r : ℝ) * B ^ 2 := by
    simpa [W] using integral_finset_sum_revMartingaleDiff_sq_le hcont hnorm hμ hϕ
      (Finset.Ico a (a + r)) hB hbd
  have hW4_le := integral_Ico_revMartingaleDiff_pow_four_le hcont hnorm hμ hϕ a r hB hbd
  have hr_pos' : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  let α : ℝ := 2 * (r : ℝ) * B ^ 2; let β : ℝ := Real.sqrt (r : ℝ) * B
  have h0 : 0 ≤ ∫ x, (α * |W x| - β * W x ^ 2) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hW_sq : ∀ x, W x ^ 2 = |W x| ^ 2 := fun x ↦ (sq_abs (W x)).symm
  have hW_fourth : ∀ x, W x ^ 4 = |W x| ^ 4 := fun x ↦ by
    rw [show W x ^ 4 = (W x ^ 2) ^ 2 by ring, hW_sq]; ring
  simp_rw [show ∀ x, (α * |W x| - β * W x ^ 2) ^ 2 =
      (α ^ 2 * W x ^ 2 + β ^ 2 * W x ^ 4) - 2 * α * β * |W x| ^ 3 from fun x ↦ by
    rw [hW_sq, hW_fourth]; ring] at h0
  have hiW2 : Integrable (fun x ↦ α ^ 2 * W x ^ 2) μ :=
    (integrable_shift_cont μ (hW_cont.pow 2)).const_mul (α ^ 2)
  have hiW4 : Integrable (fun x ↦ β ^ 2 * W x ^ 4) μ :=
    (integrable_shift_cont μ (hW_cont.pow 4)).const_mul (β ^ 2)
  have hiW3 : Integrable (fun x ↦ 2 * α * β * |W x| ^ 3) μ :=
    (integrable_shift_cont μ (hW_cont.abs.pow 3)).const_mul (2 * α * β)
  rw [integral_sub (f := fun x ↦ α ^ 2 * W x ^ 2 + β ^ 2 * W x ^ 4)
      (g := fun x ↦ 2 * α * β * |W x| ^ 3) (hiW2.add hiW4) hiW3,
    integral_add (f := fun x ↦ α ^ 2 * W x ^ 2) (g := fun x ↦ β ^ 2 * W x ^ 4) hiW2 hiW4,
    integral_const_mul, integral_const_mul, integral_const_mul] at h0
  have hα2 : α ^ 2 * (∫ x, W x ^ 2 ∂μ) ≤ 4 * (r : ℝ) ^ 3 * B ^ 6 :=
    (mul_le_mul_of_nonneg_left hW2_le (sq_nonneg _)).trans_eq (by dsimp [α]; ring)
  have hβ2 : β ^ 2 * (∫ x, W x ^ 4 ∂μ) ≤ 4 * (r : ℝ) ^ 3 * B ^ 6 :=
    (mul_le_mul_of_nonneg_left hW4_le (sq_nonneg _)).trans_eq
      (by dsimp [β]; rw [mul_pow, Real.sq_sqrt hr_pos'.le]; ring)
  have hr32 : (r : ℝ) ^ (3 / 2 : ℝ) = (r : ℝ) * Real.sqrt (r : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr_pos', Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h2αβ : 2 * α * β = 4 * (r : ℝ) ^ (3 / 2 : ℝ) * B ^ 3 := by dsimp [α, β]; rw [hr32]; ring
  have h4pos : 0 < 4 * (r : ℝ) ^ (3 / 2 : ℝ) * B ^ 3 := by positivity
  have h8eq : 8 * (r : ℝ) ^ 3 * B ^ 6 =
      (4 * (r : ℝ) ^ (3 / 2 : ℝ) * B ^ 3) * (2 * (r : ℝ) ^ (3 / 2 : ℝ) * B ^ 3) := by
    have hr3 : ((r : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (r : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos'.le]; norm_num
    rw [← hr3]; ring
  rw [h2αβ] at h0; change ∫ x, |W x| ^ 3 ∂μ ≤ 2 * (r : ℝ) ^ (3 / 2 : ℝ) * B ^ 3; nlinarith

end MartingaleMoments

/-! ### 3. Conditional variance decay for $\psi_k^2 \circ \sigma^k$ -/

section ConditionalVarianceDecay

variable {S : Type*} [Fintype S]

private lemma correlation_decay_of_lipschitz {θ C_p L ε z₀ : ℝ}
    {ϕ_p f : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hL : 0 ≤ L) (hf_lip : ∀ x y, |f x - f y| ≤ L * shiftDist θ x y)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (d : ℕ) :
    supNorm (fun x ↦ (transferOp ϕ_p)^[d] (fun y ↦ f y - ∫ z, f z ∂μ) x) ≤
      (Real.sqrt z₀) ^ (-(d : ℝ)) /
        (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) * max L 1 := by
  have : IsProbabilityMeasure μ := hμ.1; have : Nonempty S := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (ShiftSpace S))
  let g : ShiftSpace S → ℝ := fun y ↦ f y - f x₀
  have hg_lip : IsShiftLipschitzWith θ g (max L 1) := by
    refine ⟨le_max_right L 1, fun x ↦ ?_, fun x y ↦ ?_⟩
    · exact (hf_lip x x₀).trans (((mul_le_mul_of_nonneg_left (shiftDist_le_one hθ x x₀) hL).trans_eq
        (mul_one L)).trans (le_max_left L 1))
    · rw [show g x - g y = f x - f y by dsimp only [g]; ring]
      exact (hf_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 1)
        (shiftDist_nonneg hθ.1.le x y))
  have hf_int := integrable_shift_cont μ (continuous_of_shiftDist_lipschitz hθ hf_lip)
  rw [show (fun y ↦ f y - ∫ z, f z ∂μ) = (fun y ↦ g y - ∫ z, g z ∂μ) by
    ext y; dsimp only [g]
    rw [integral_sub hf_int (integrable_const (f x₀)), integral_const_prob]; ring]
  exact correlation_decay_error_le hθ hnorm hϕ_p hμ hg_lip hε hz₀ d

private lemma revMartingaleDiff_sq_sub_le_lipschitz {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (k : ℕ) (x₁ x₂ : ShiftSpace S) :
    |revMartingaleDiff ϕ_p ϕ k x₁ ^ 2 - revMartingaleDiff ϕ_p ϕ k x₂ ^ 2| ≤
      6 * (4 * (k : ℝ) + 3) * C_ϕ ^ 2 * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p /
        ((1 - θ) * mixingScaleD θ C_p ε z₀) * shiftDist θ x₁ x₂ := by
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2; have hD_pos := mixingScaleD_pos hε hz₀
  have hCϕ_nn : 0 ≤ C_ϕ := zero_le_one.trans hϕ.1; have hCp_nn : 0 ≤ C_p := zero_le_one.trans hϕ_p.1
  have hsum_le : |revMartingaleDiff ϕ_p ϕ k x₁ + revMartingaleDiff ϕ_p ϕ k x₂| ≤
      6 * C_ϕ / mixingScaleD θ C_p ε z₀ := (abs_add_le _ _).trans ((add_le_add
    (abs_revMartingaleDiff_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ k x₁)
    (abs_revMartingaleDiff_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ k x₂)).trans_eq (by ring))
  rw [show revMartingaleDiff ϕ_p ϕ k x₁ ^ 2 - revMartingaleDiff ϕ_p ϕ k x₂ ^ 2 =
      (revMartingaleDiff ϕ_p ϕ k x₁ + revMartingaleDiff ϕ_p ϕ k x₂) *
        (revMartingaleDiff ϕ_p ϕ k x₁ - revMartingaleDiff ϕ_p ϕ k x₂) by ring, abs_mul]
  refine (mul_le_mul hsum_le (revMartingaleDiff_sub_le_lipschitz hθ hnorm hϕ_p hϕ k x₁ x₂)
    (abs_nonneg _) (div_nonneg (by positivity) hD_pos.le)).trans_eq ?_
  rw [div_eq_mul_inv (6 * C_ϕ), inv_eq_one_div]; field_simp [h1θ_pos.ne', hD_pos.ne']

lemma integral_abs_condExp_revMartingaleDiff_sq_le {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) {k m₁ : ℕ} (hkm : k ≤ m₁) :
    ∫ x, |μ[fun y ↦ revMartingaleDiff ϕ_p ϕ k (leftShift^[k] y) ^ 2 -
        ∫ z, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] z) ^ 2 ∂μ |
      revFiltration S m₁] x| ∂μ ≤
      6 * (4 * (k : ℝ) + 3) * C_ϕ ^ 2 * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p *
        (Real.sqrt z₀) ^ (-((m₁ - k : ℕ) : ℝ)) / ((1 - θ) * mixingScaleD θ C_p ε z₀ ^ 2) := by
  have : IsProbabilityMeasure μ := hμ.1
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2; have hD_pos := mixingScaleD_pos hε hz₀
  have hcont_p := hϕ_p.continuous hθ; have hcont_ϕ := hϕ.continuous hθ
  let g : ShiftSpace S → ℝ := fun y ↦ revMartingaleDiff ϕ_p ϕ k y ^ 2
  have hg_cont : Continuous g := (continuous_revMartingaleDiff hcont_p hcont_ϕ k).pow 2
  have hmp_k := hμ.2.1.iterate k; have hmp_m := hμ.2.1.iterate m₁
  have hmean_eq : ∫ z, g (leftShift^[k] z) ∂μ = ∫ z, g z ∂μ := by
    rw [← integral_map hmp_k.aemeasurable
      (by rw [hmp_k.map_eq]; exact (integrable_shift_cont μ hg_cont).aestronglyMeasurable),
      hmp_k.map_eq]
  let f : ShiftSpace S → ℝ := fun y ↦ g y - ∫ z, g z ∂μ
  have hf_cont : Continuous f := hg_cont.sub continuous_const
  have hf_int := integrable_shift_cont μ hf_cont; have hP := hμ.isTransferOperator hcont_p hnorm
  have hce_ae : μ[fun y ↦ g (leftShift^[k] y) - ∫ z, g (leftShift^[k] z) ∂μ |
      revFiltration S m₁] =ᵐ[μ] fun x ↦ (transferOp ϕ_p)^[m₁ - k] f (leftShift^[m₁] x) := by
    have hcomp : (fun y ↦ g (leftShift^[k] y) - ∫ z, g (leftShift^[k] z) ∂μ) =
        fun y ↦ f (leftShift^[k] y) := by
      ext y; dsimp only [f]; rw [hmean_eq]
    rw [hcomp]
    exact (hP.iterate_comp_ae_eq_condExp hμ.2.1
      (hmp_k.integrable_comp_of_integrable hf_int) m₁).symm.trans
      (hmp_m.quasiMeasurePreserving.ae_eq_comp (hP.iterate_comp_ae_eq hμ.2.1 hf_int hkm))
  let L : ℝ := 6 * (4 * (k : ℝ) + 3) * C_ϕ ^ 2 * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p /
    ((1 - θ) * mixingScaleD θ C_p ε z₀)
  have hL_ge_one : 1 ≤ L := by
    have hD_lt1 := mixingScaleD_lt_one hθ hϕ_p.1 hε hz₀
    have h1θ_lt1 : 1 - θ < 1 := by linarith [hθ.1]
    have hexp_ge1 : 1 ≤ Real.exp (C_p * θ * (1 - θ)⁻¹) :=
      Real.one_le_exp (by have := hϕ_p.1; have := hθ.1; positivity)
    have hk_ge3 : 3 ≤ 4 * (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hCϕ2_ge1 : 1 ≤ C_ϕ ^ 2 := one_le_pow₀ hϕ.1
    have hCp_ge1 : 1 ≤ C_p := hϕ_p.1
    have hden_le1 : (1 - θ) * mixingScaleD θ C_p ε z₀ ≤ 1 := by nlinarith
    have hnum_ge1 : 1 ≤ 6 * (4 * (k : ℝ) + 3) * C_ϕ ^ 2 *
        Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p := by
      have h1 : 1 ≤ (4 * (k : ℝ) + 3) * C_ϕ ^ 2 := by nlinarith
      have h2 : 1 ≤ (4 * (k : ℝ) + 3) * C_ϕ ^ 2 * Real.exp (C_p * θ * (1 - θ)⁻¹) := by nlinarith
      have h3 : 1 ≤ (4 * (k : ℝ) + 3) * C_ϕ ^ 2 * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p := by
        nlinarith
      linarith
    exact (one_le_div (mul_pos h1θ_pos hD_pos)).mpr (hden_le1.trans hnum_ge1)
  have hdec := correlation_decay_of_lipschitz hθ hnorm hϕ_p hμ (zero_le_one.trans hL_ge_one)
    (revMartingaleDiff_sq_sub_le_lipschitz hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ k) hε hz₀ (m₁ - k)
  rw [max_eq_left hL_ge_one] at hdec
  set d := m₁ - k; have hPd_cont := continuous_transferOp_iterate hcont_p hf_cont d
  dsimp only [g, f, d]
  rw [integral_congr_ae (hce_ae.mono fun x hx ↦ by
    dsimp only [g, f, d] at hx; exact congrArg abs hx)]
  have hmap_eq : ∫ x, |(transferOp ϕ_p)^[m₁ - k]
      (fun y ↦ revMartingaleDiff ϕ_p ϕ k y ^ 2 -
        ∫ z, revMartingaleDiff ϕ_p ϕ k z ^ 2 ∂μ) (leftShift^[m₁] x)| ∂μ =
      ∫ y, |(transferOp ϕ_p)^[d] f y| ∂μ := by
    change ∫ x, |(transferOp ϕ_p)^[d] f (leftShift^[m₁] x)| ∂μ = _
    rw [← integral_map (f := fun y ↦ |(transferOp ϕ_p)^[d] f y|) hmp_m.aemeasurable
      (by rw [hmp_m.map_eq]; exact (integrable_shift_cont μ hPd_cont.abs).aestronglyMeasurable),
      hmp_m.map_eq]
  rw [hmap_eq]
  set B := (Real.sqrt z₀) ^ (-(d : ℝ)) /
    (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) * L
  refine ((integral_mono (integrable_shift_cont μ hPd_cont.abs) (integrable_const B) fun x ↦
    (abs_le_supNorm hPd_cont x).trans hdec).trans_eq (integral_const_prob B)).trans ?_
  have hlog_pos : 0 < Real.log (Real.sqrt z₀) :=
    Real.log_pos (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1)
  have h1aε_pos : 0 < 1 - mixingParamA θ C_p - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
  have hden_le :
      mixingScaleD θ C_p ε z₀ ≤ Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε) := by
    have : 1 - z₀ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      linarith [Real.rpow_nonneg (zero_lt_one.trans hz₀.1).le (-(1 / 2 : ℝ))]
    calc mixingScaleD θ C_p ε z₀
        = (1 - z₀ ^ (-(1 / 2 : ℝ))) * (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) := by
            rw [mixingScaleD_def]; ring
      _ ≤ _ := mul_le_of_le_one_left (mul_pos hlog_pos h1aε_pos).le this
  have : 0 ≤ (Real.sqrt z₀) ^ (-(d : ℝ)) := Real.rpow_nonneg (Real.sqrt_nonneg z₀) _
  have : 0 ≤ L := zero_le_one.trans hL_ge_one
  calc B = (Real.sqrt z₀) ^ (-(d : ℝ)) *
        (1 / (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε))) * L := by dsimp [B]; ring
    _ ≤ (Real.sqrt z₀) ^ (-(d : ℝ)) * (1 / mixingScaleD θ C_p ε z₀) * L := by gcongr
    _ = 6 * (4 * (k : ℝ) + 3) * C_ϕ ^ 2 * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p *
          (Real.sqrt z₀) ^ (-(d : ℝ)) / ((1 - θ) * mixingScaleD θ C_p ε z₀ ^ 2) := by
        simp only [L]; field_simp [h1θ_pos.ne', hD_pos.ne']

lemma ae_finset_sum_eq_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, f i =ᵐ[ν] 0) :
    (fun x ↦ ∑ i ∈ s, f i x) =ᵐ[ν] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact EventuallyEq.rfl
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; filter_upwards [hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with x hx1 hx2; simp [hx1, hx2]

private lemma condExp_finset_sum_real {α : Type*} {m m₀ : MeasurableSpace α} {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ν[fun x ↦ ∑ i ∈ s, f i x | m] =ᵐ[ν] ∑ i ∈ s, ν[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact EventuallyEq.of_eq condExp_zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hadd := condExp_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m
    filter_upwards [hadd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with x hx1 hx2
    change ν[f a + fun x ↦ ∑ i ∈ s, f i x | m] x = (ν[f a | m] + ∑ c ∈ s, ν[f c | m]) x
    rw [hx1, Pi.add_apply, Pi.add_apply, hx2]

lemma condExp_block_sq_sub_ae_eq {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (I : Finset ℕ) {m₁ : ℕ}
    (hI : ∀ k ∈ I, k + 1 ≤ m₁) :
    μ[fun y ↦ (∑ k ∈ I, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] y)) ^ 2 -
        ∫ z, (∑ k ∈ I, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] z)) ^ 2 ∂μ |
      revFiltration S m₁] =ᵐ[μ]
      ∑ k ∈ I, μ[fun y ↦ revMartingaleDiff ϕ_p ϕ k (leftShift^[k] y) ^ 2 -
        ∫ z, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] z) ^ 2 ∂μ | revFiltration S m₁] := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  let ψc : ℕ → ShiftSpace S → ℝ := fun k y ↦ revMartingaleDiff ϕ_p ϕ k (leftShift^[k] y)
  have hψc_cont : ∀ k, Continuous (ψc k) := fun k ↦
    (continuous_revMartingaleDiff hcont hϕ k).comp (continuous_leftShift.iterate k)
  have hcross_ce : ∀ s : Finset ℕ, (∀ k ∈ s, k + 1 ≤ m₁) →
      μ[fun y ↦ (∑ k ∈ s, ψc k y) ^ 2 - ∑ k ∈ s, ψc k y ^ 2 | revFiltration S m₁] =ᵐ[μ] 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_self]; exact EventuallyEq.of_eq condExp_zero
    | insert a s ha ih =>
      intro hs
      have h1_int : Integrable (fun y ↦ (∑ k ∈ s, ψc k y) ^ 2 - ∑ k ∈ s, ψc k y ^ 2) μ :=
        (integrable_shift_cont μ ((continuous_finset_sum' s _ fun k _ ↦ hψc_cont k).pow 2)).sub
          (integrable_shift_cont μ (continuous_finset_sum' s _ fun k _ ↦ (hψc_cont k).pow 2))
      have h2_int : Integrable (fun y ↦ 2 * ∑ k ∈ s, ψc a y * ψc k y) μ :=
        (integrable_shift_cont μ (continuous_finset_sum' s _ fun k _ ↦
          (hψc_cont a).mul (hψc_cont k))).const_mul 2
      have hterm_ce : ∀ k ∈ s, μ[fun y ↦ ψc a y * ψc k y | revFiltration S m₁] =ᵐ[μ] 0 :=
        fun k hk ↦ by
          rcases lt_or_gt_of_ne (fun h : a = k ↦ ha (h ▸ hk)) with hlt | hgt
          · exact condExp_revMartingaleDiff_mul_eq_zero hcont hnorm hμ hϕ hlt
              (hs a (Finset.mem_insert_self a s))
          · simpa only [mul_comm] using condExp_revMartingaleDiff_mul_eq_zero hcont hnorm hμ hϕ
              hgt (hs k (Finset.mem_insert_of_mem hk))
      rw [show (fun y ↦ (∑ k ∈ insert a s, ψc k y) ^ 2 - ∑ k ∈ insert a s, ψc k y ^ 2) =
          (fun y ↦ (∑ k ∈ s, ψc k y) ^ 2 - ∑ k ∈ s, ψc k y ^ 2) +
            fun y ↦ 2 * ∑ k ∈ s, ψc a y * ψc k y by
        ext y; simp only [Pi.add_apply, Finset.sum_insert ha]
        rw [show (ψc a y + ∑ k ∈ s, ψc k y) ^ 2 =
          ψc a y ^ 2 + (∑ k ∈ s, ψc k y) ^ 2 + 2 * (ψc a y * ∑ k ∈ s, ψc k y) by ring,
          Finset.mul_sum]; ring]
      refine (condExp_add h1_int h2_int (revFiltration S m₁)).trans ?_
      filter_upwards [ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk),
        condExp_smul (2 : ℝ) (fun y ↦ ∑ k ∈ s, ψc a y * ψc k y) (revFiltration S m₁),
        condExp_finset_sum_real s (fun k y ↦ ψc a y * ψc k y) (fun k _ ↦ integrable_shift_cont μ
          ((hψc_cont a).mul (hψc_cont k))),
        ae_finset_sum_eq_zero s _ hterm_ce] with x hx1 hx2 hx3 hx4
      change μ[(fun y ↦ (∑ k ∈ s, ψc k y) ^ 2 - ∑ k ∈ s, ψc k y ^ 2) | revFiltration S m₁] x +
        μ[(2 : ℝ) • (fun y ↦ ∑ k ∈ s, ψc a y * ψc k y) | revFiltration S m₁] x = 0
      rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, Finset.sum_apply, hx4]
      simp
  rw [show (fun y ↦ (∑ k ∈ I, ψc k y) ^ 2 - ∫ z, (∑ k ∈ I, ψc k z) ^ 2 ∂μ) =
      (fun y ↦ (∑ k ∈ I, ψc k y) ^ 2 - ∑ k ∈ I, ψc k y ^ 2) +
        fun y ↦ ∑ k ∈ I, (ψc k y ^ 2 - ∫ z, ψc k z ^ 2 ∂μ) by
    ext y; simp only [Pi.add_apply]
    rw [integral_finset_sum_revMartingaleDiff_sq hcont hnorm hμ hϕ I, Finset.sum_sub_distrib]; ring]
  refine (condExp_add
    ((integrable_shift_cont μ ((continuous_finset_sum' I _ fun k _ ↦ hψc_cont k).pow 2)).sub
      (integrable_shift_cont μ (continuous_finset_sum' I _ fun k _ ↦ (hψc_cont k).pow 2)))
    (integrable_shift_cont μ (continuous_finset_sum' I _ fun k _ ↦
      ((hψc_cont k).pow 2).sub continuous_const)) (revFiltration S m₁)).trans ?_
  filter_upwards [hcross_ce I hI, condExp_finset_sum_real I
    (fun k y ↦ ψc k y ^ 2 - ∫ z, ψc k z ^ 2 ∂μ) (fun k _ ↦
      (integrable_shift_cont μ ((hψc_cont k).pow 2)).sub (integrable_const _))] with x hx1 hx2
  change μ[(fun y ↦ (∑ k ∈ I, ψc k y) ^ 2 - ∑ k ∈ I, ψc k y ^ 2) | revFiltration S m₁] x +
    μ[(fun y ↦ ∑ k ∈ I, (ψc k y ^ 2 - ∫ z, ψc k z ^ 2 ∂μ)) | revFiltration S m₁] x =
    (∑ k ∈ I, μ[fun y ↦ ψc k y ^ 2 - ∫ z, ψc k z ^ 2 ∂μ | revFiltration S m₁]) x
  rw [hx1, hx2, Pi.zero_apply, zero_add]

end ConditionalVarianceDecay

end Papers.arxiv_2306_15057
