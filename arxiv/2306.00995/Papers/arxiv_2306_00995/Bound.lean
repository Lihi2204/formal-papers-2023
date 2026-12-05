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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rigorous Numerical Lower Bound for Krivine's Reduced Integral

Analytic proof under standard Lean axioms for Jean-Louis Krivine's note
*"A note about Grothendieck's constant"* (`arXiv:2306.00995v1`) that at `η = 57 / 250 = 0.228`,
Krivine's reduced two-dimensional integral strictly exceeds `(2 / π) ln(1 + √2)`.

We factor out `(2 / π) * √2`, bound the `(9, ∞)` tail, approximate `arsinh` on `[-1, 1]` by a
Bernstein-certified Chebyshev polynomial expanded into odd cosine harmonics, bound `J₀(ρ)` on
`[0, 9]` via alternating Taylor bounds and Wallis's integral, and integrate on `[0, 9]` via
certified polynomial antiderivatives.

## Main declarations

* `krivineReducedIntegral_gt_two_div_pi_mul_log`:
  `(2 / Real.pi) * Real.log (1 + Real.sqrt 2) < krivineReducedIntegral (57 / 250)`.

## Source correspondence

* `main.tex:108-111`:
  `krivineReducedIntegral_gt_two_div_pi_mul_log`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_2306_00995

/-! ### Elementary Numerical Bounds -/

private lemma sqrt_two_bounds :
    (14142135 : ℝ) / 10000000 < Real.sqrt 2 ∧ Real.sqrt 2 < (14142136 : ℝ) / 10000000 :=
  ⟨by rw [Real.lt_sqrt (by positivity)]; norm_num,
   by rw [Real.sqrt_lt' (by positivity)]; norm_num⟩
private lemma arsinh_one_eq_log : Real.arsinh 1 = Real.log (1 + Real.sqrt 2) := by
  rw [Real.arsinh]; norm_num [add_comm]

private lemma log_one_add_sqrt_two_lt : Real.log (1 + Real.sqrt 2) < 881374 / 1000000 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have hexp := Real.sum_le_exp_of_nonneg (x := (881374 : ℝ) / 1000000) (by positivity) 10
  have hnum : (24142136 : ℝ) / 10000000 <
      ∑ i ∈ Finset.range 10, ((881374 : ℝ) / 1000000) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith [sqrt_two_bounds.2]

private lemma exp_neg_nine_bounds :
    (617 : ℝ) / 5000000 < Real.exp (-9) ∧ Real.exp (-9) < (6171 : ℝ) / 50000000 := by
  rw [show Real.exp (-9) = Real.exp (-1) ^ 9 by rw [← Real.exp_nat_mul]; norm_num]
  exact ⟨by linarith [pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by positivity) (by decide : 9 ≠ 0),
      show (617 : ℝ) / 5000000 < (0.36787944116 : ℝ) ^ 9 by norm_num],
    by linarith [pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos _).le (by decide : 9 ≠ 0),
      show (0.3678794412 : ℝ) ^ 9 < (6171 : ℝ) / 50000000 by norm_num]⟩

/-! ### Monotonicity Helper and Alternating Trigonometric Taylor Bounds -/

private lemma le_of_hasDerivAt_le_on_Icc {f g f' g' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h0 : f 0 ≤ g 0) (hf : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc 0 b, HasDerivAt g (g' x) x) (hle : ∀ x ∈ Icc 0 b, f' x ≤ g' x) :
    f b ≤ g b := by
  set h : ℝ → ℝ := fun x ↦ g x - f x
  have hcont : ContinuousOn h (Icc 0 b) := fun x hx ↦
    ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Icc 0 b),
      HasDerivWithinAt h (g' x - f' x) (interior (Icc 0 b)) x := fun x hx ↦
    ((hg x (interior_subset hx)).sub (hf x (interior_subset hx))).hasDerivWithinAt
  have hstep := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hcont hderiv
    (fun x hx ↦ sub_nonneg.mpr (hle x (interior_subset hx))) ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  dsimp only [h] at hstep; linarith

private def cosTaylor (N : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * u ^ (2 * m) / ((2 * m).factorial : ℝ)
private def sinTaylor (N : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * u ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)

private lemma continuous_cosTaylor (N : ℕ) : Continuous (cosTaylor N) := by
  unfold cosTaylor; fun_prop
private lemma cosTaylor_zero_arg (N : ℕ) : cosTaylor (N + 1) 0 = 1 := by
  induction N with | zero => simp [cosTaylor] | succ n ih =>
    rw [cosTaylor, Finset.sum_range_succ]; change cosTaylor (n + 1) 0 + _ = 1; rw [ih]; simp
private lemma sinTaylor_zero_arg (N : ℕ) : sinTaylor N 0 = 0 := by simp [sinTaylor]
private lemma cosTaylor_neg (N : ℕ) (u : ℝ) : cosTaylor N (-u) = cosTaylor N u :=
  Finset.sum_congr rfl fun m _ ↦ by
    rw [show (-u) ^ (2 * m) = u ^ (2 * m) by rw [pow_mul, pow_mul, neg_sq]]

private lemma hasDerivAt_taylorTerm (k : ℕ) (c x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ (k + 1) / ((k + 1).factorial : ℝ))
      (c * x ^ k / (k.factorial : ℝ)) x := by
  have hp : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
    simpa using hasDerivAt_pow (k + 1) x
  refine ((hp.const_mul c).div_const (((k + 1).factorial : ℝ))).congr_deriv ?_
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac]; field_simp

private lemma hasDerivAt_sinTaylor (N : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor N) (cosTaylor N x) x := by
  induction N with
  | zero =>
    rw [show sinTaylor 0 = fun _ : ℝ ↦ (0 : ℝ) by ext u; simp [sinTaylor]]
    simpa [cosTaylor] using hasDerivAt_const x (0 : ℝ)
  | succ m ih =>
    rw [show sinTaylor (m + 1) = fun u ↦ sinTaylor m u +
        (-1 : ℝ) ^ m * u ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) by
      ext u; simp [sinTaylor, Finset.sum_range_succ], cosTaylor, Finset.sum_range_succ]
    exact ih.add (hasDerivAt_taylorTerm (2 * m) ((-1 : ℝ) ^ m) x)
private lemma hasDerivAt_cosTaylor_succ (N : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (N + 1)) (-sinTaylor N x) x := by
  induction N with
  | zero =>
    rw [show cosTaylor 1 = fun _ : ℝ ↦ (1 : ℝ) by ext u; simp [cosTaylor]]
    simpa [sinTaylor] using hasDerivAt_const x (1 : ℝ)
  | succ m ih =>
    rw [show cosTaylor (m + 2) = fun u ↦ cosTaylor (m + 1) u +
        (-1 : ℝ) ^ (m + 1) * u ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) by
      ext u; simp [cosTaylor, Finset.sum_range_succ], sinTaylor, Finset.sum_range_succ, neg_add]
    refine ih.add ((hasDerivAt_taylorTerm (2 * m + 1) ((-1 : ℝ) ^ (m + 1)) x).congr_deriv ?_)
    rw [pow_succ (-1 : ℝ)]; ring

private lemma trig_taylor_chain (m : ℕ) (h1 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosTaylor (m + 1) x) :
    ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ cosTaylor (m + 1) u ∧ Real.sin u ≤ sinTaylor (m + 1) u ∧
      cosTaylor (m + 2) u ≤ Real.cos u ∧ sinTaylor (m + 2) u ≤ Real.sin u := by
  have h2 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinTaylor (m + 1) x := fun x hx ↦
    le_of_hasDerivAt_le_on_Icc hx (by simp [sinTaylor_zero_arg]) (fun y _ ↦ Real.hasDerivAt_sin y)
      (fun y _ ↦ hasDerivAt_sinTaylor (m + 1) y) (fun y hy ↦ h1 y hy.1)
  have h3 : ∀ x : ℝ, 0 ≤ x → cosTaylor (m + 2) x ≤ Real.cos x := fun x hx ↦
    le_of_hasDerivAt_le_on_Icc hx (by simp [cosTaylor_zero_arg])
      (fun y _ ↦ hasDerivAt_cosTaylor_succ (m + 1) y) (fun y _ ↦ Real.hasDerivAt_cos y)
      (fun y hy ↦ neg_le_neg (h2 y hy.1))
  have h4 : ∀ x : ℝ, 0 ≤ x → sinTaylor (m + 2) x ≤ Real.sin x := fun x hx ↦
    le_of_hasDerivAt_le_on_Icc hx (by simp [sinTaylor_zero_arg])
      (fun y _ ↦ hasDerivAt_sinTaylor (m + 2) y) (fun y _ ↦ Real.hasDerivAt_sin y)
      (fun y hy ↦ h3 y hy.1)
  exact fun u hu ↦ ⟨h1 u hu, h2 u hu, h3 u hu, h4 u hu⟩

private lemma trig_taylor_bounds_nonneg (n : ℕ) :
    ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ cosTaylor (2 * n + 1) u ∧
      Real.sin u ≤ sinTaylor (2 * n + 1) u ∧
      cosTaylor (2 * n + 2) u ≤ Real.cos u ∧ sinTaylor (2 * n + 2) u ≤ Real.sin u := by
  induction n with
  | zero => exact trig_taylor_chain 0 fun x _ ↦ by simpa [cosTaylor] using Real.cos_le_one x
  | succ k ih =>
    exact trig_taylor_chain (2 * k + 2) fun x hx ↦
      le_of_hasDerivAt_le_on_Icc hx (by simp [cosTaylor_zero_arg])
        (fun y _ ↦ Real.hasDerivAt_cos y) (fun y _ ↦ hasDerivAt_cosTaylor_succ (2 * k + 2) y)
        (fun y hy ↦ neg_le_neg (ih y hy.1).2.2.2)

private lemma cos_taylor_bounds_all (n : ℕ) (u : ℝ) :
    cosTaylor (2 * n + 2) u ≤ Real.cos u ∧ Real.cos u ≤ cosTaylor (2 * n + 1) u := by
  rcases le_total 0 u with hu | hu
  · exact ⟨(trig_taylor_bounds_nonneg n u hu).2.2.1, (trig_taylor_bounds_nonneg n u hu).1⟩
  · have hb := trig_taylor_bounds_nonneg n (-u) (neg_nonneg.mpr hu)
    rw [Real.cos_neg, cosTaylor_neg, cosTaylor_neg] at hb; exact ⟨hb.2.2.1, hb.1⟩

/-! ### Bessel `J₀` Integral Representation and Polynomial Bounds on `[0, 9]` -/

private lemma cInt {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private def besselJ0Integral (ρ : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in Ioo (0 : ℝ) Real.pi, Real.cos (ρ * Real.sin θ)

private lemma besselJ0Integral_eq_intervalIntegral (ρ : ℝ) :
    besselJ0Integral ρ = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (ρ * Real.sin θ) := by
  rw [besselJ0Integral, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo]

private lemma continuous_besselJ0Integral : Continuous besselJ0Integral := by
  rw [funext besselJ0Integral_eq_intervalIntegral]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ ↦ Real.cos (ρ * Real.sin θ)) (by fun_prop) 0 Real.pi)

private lemma abs_besselJ0Integral_le_one (ρ : ℝ) : |besselJ0Integral ρ| ≤ 1 := by
  rw [besselJ0Integral_eq_intervalIntegral, abs_mul, abs_of_pos (div_pos one_pos Real.pi_pos)]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun θ ↦ Real.cos (ρ * Real.sin θ)) Real.pi_pos.le
  have hc := cInt (a := 0) (b := Real.pi) (f := fun θ ↦ ‖Real.cos (ρ * Real.sin θ)‖) (by fun_prop)
  have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hc intervalIntegrable_const
    fun θ _ ↦ by simpa using Real.abs_cos_le_one (ρ * Real.sin θ)
  have hle : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (ρ * Real.sin θ)| ≤ Real.pi := by
    simpa using hnorm.trans hmono
  exact (mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one Real.pi_pos.le)).trans
    (one_div_mul_cancel Real.pi_ne_zero).le

private def besselPoly (M : ℕ) (ρ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), (-1 : ℝ) ^ m * (ρ / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)

private lemma continuous_besselPoly (M : ℕ) : Continuous (besselPoly M) := by
  unfold besselPoly; fun_prop

private lemma wallis_prod_div_factorial (m : ℕ) :
    (∏ i ∈ Finset.range m, (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)) / ((2 * m).factorial : ℝ) =
      1 / ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hfac1 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [Finset.prod_range_succ, hfac1, hfac2, pow_succ (4 : ℝ)]
    have hk1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hk2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hk3 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hk4 : (k.factorial : ℝ) ≠ 0 ∧ ((k : ℝ) + 1) ≠ 0 := ⟨by positivity, by positivity⟩
    rcases hk4 with ⟨hk4, hk5⟩
    rw [show (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)) *
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) /
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ)) =
      ((∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)) / ((2 * k).factorial : ℝ)) *
        (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) / ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))) by
      field_simp, ih]
    field_simp; ring

private lemma integral_cosTaylor_sin (N : ℕ) (ρ : ℝ) :
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, cosTaylor (N + 1) (ρ * Real.sin θ)) =
      besselPoly N ρ := by
  induction N with
  | zero =>
    rw [show (fun θ : ℝ ↦ cosTaylor 1 (ρ * Real.sin θ)) = fun _ ↦ (1 : ℝ) by
      ext θ; simp [cosTaylor], show (∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ)) = Real.pi by simp,
      one_div_mul_cancel Real.pi_ne_zero]
    simp [besselPoly]
  | succ m ih =>
    have hsplit : (fun θ : ℝ ↦ cosTaylor (m + 2) (ρ * Real.sin θ)) = fun θ ↦
        cosTaylor (m + 1) (ρ * Real.sin θ) +
          ((-1 : ℝ) ^ (m + 1) * ρ ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) *
            Real.sin θ ^ (2 * (m + 1)) := by
      ext θ; simp only [cosTaylor, Finset.sum_range_succ, mul_pow]; ring
    have hint1 := cInt (a := 0) (b := Real.pi)
      (f := fun θ ↦ cosTaylor (m + 1) (ρ * Real.sin θ))
      ((continuous_cosTaylor (m + 1)).comp (by fun_prop))
    have hint2 := cInt (a := 0) (b := Real.pi) (f := fun θ ↦
      ((-1 : ℝ) ^ (m + 1) * ρ ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) *
        Real.sin θ ^ (2 * (m + 1))) (by fun_prop)
    have hb : besselPoly (m + 1) ρ = besselPoly m ρ +
        (-1 : ℝ) ^ (m + 1) * (ρ / 2) ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) ^ 2) := by
      rw [besselPoly, Finset.sum_range_succ]; rfl
    rw [hsplit, intervalIntegral.integral_add hint1 hint2, mul_add, ih,
      intervalIntegral.integral_const_mul, integral_sin_pow_even, hb]
    congr 1
    have hpi := Real.pi_ne_zero
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * (m + 1)) := by rw [pow_mul]; norm_num
    calc
      (1 / Real.pi) * (((-1 : ℝ) ^ (m + 1) * ρ ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) *
          (Real.pi * ∏ i ∈ Finset.range (m + 1), (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)))
          = (-1 : ℝ) ^ (m + 1) * ρ ^ (2 * (m + 1)) *
              ((∏ i ∈ Finset.range (m + 1), (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)) /
                ((2 * (m + 1)).factorial : ℝ)) := by field_simp
      _ = (-1 : ℝ) ^ (m + 1) * ρ ^ (2 * (m + 1)) *
            (1 / ((4 : ℝ) ^ (m + 1) * (((m + 1).factorial : ℝ) ^ 2))) := by
            rw [wallis_prod_div_factorial]
      _ = (-1 : ℝ) ^ (m + 1) * (ρ / 2) ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) ^ 2) := by
            rw [div_pow, h4]; field_simp

private lemma abs_besselJ0Integral_sub_besselPoly14 {ρ : ℝ} (h0 : 0 ≤ ρ) (h9 : ρ ≤ 9) :
    |besselJ0Integral ρ - besselPoly 14 ρ| ≤
      (9 / 2 : ℝ) ^ 30 / ((Nat.factorial 15 : ℝ) ^ 2) := by
  have hcont_cos := cInt (a := 0) (b := Real.pi) (f := fun θ ↦ Real.cos (ρ * Real.sin θ))
    (by fun_prop)
  have hcont_t (k : ℕ) := cInt (a := 0) (b := Real.pi)
    (f := fun θ ↦ cosTaylor k (ρ * Real.sin θ)) ((continuous_cosTaylor k).comp (by fun_prop))
  have hub : besselJ0Integral ρ ≤ besselPoly 14 ρ := by
    rw [besselJ0Integral_eq_intervalIntegral, ← integral_cosTaylor_sin 14 ρ]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on Real.pi_pos.le hcont_cos (hcont_t 15) fun θ _ ↦
        (cos_taylor_bounds_all 7 (ρ * Real.sin θ)).2) (div_nonneg zero_le_one Real.pi_pos.le)
  have hlb : besselPoly 15 ρ ≤ besselJ0Integral ρ := by
    rw [besselJ0Integral_eq_intervalIntegral, ← integral_cosTaylor_sin 15 ρ]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on Real.pi_pos.le (hcont_t 16) hcont_cos fun θ _ ↦
        (cos_taylor_bounds_all 7 (ρ * Real.sin θ)).1) (div_nonneg zero_le_one Real.pi_pos.le)
  have hdiff : besselPoly 15 ρ =
      besselPoly 14 ρ - (ρ / 2) ^ 30 / ((Nat.factorial 15 : ℝ) ^ 2) := by
    rw [besselPoly, Finset.sum_range_succ]
    change besselPoly 14 ρ + _ = _; rw [show (-1 : ℝ) ^ 15 = -1 by norm_num]; ring
  have hrem : (ρ / 2) ^ 30 / ((Nat.factorial 15 : ℝ) ^ 2) ≤
      (9 / 2 : ℝ) ^ 30 / ((Nat.factorial 15 : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 30) (by positivity)
  rw [abs_le]; constructor <;> linarith

/-! ### Chebyshev Polynomial Approximation to `Real.arsinh` on `[-1, 1]` -/

private def arsinhPoly (u : ℝ) : ℝ :=
  (12499 / 12500) * u + (-16523 / 100000) * u ^ 3 + (6747 / 100000) * u ^ 5 +
    (-263 / 10000) * u ^ 7 + (69 / 12500) * u ^ 9
private def arsinhDerivPoly (t : ℝ) : ℝ :=
  (12499 / 12500) + 3 * (-16523 / 100000) * t + 5 * (6747 / 100000) * t ^ 2 +
    7 * (-263 / 10000) * t ^ 3 + 9 * (69 / 12500) * t ^ 4

private lemma hasDerivAt_arsinhPoly (u : ℝ) :
    HasDerivAt arsinhPoly (arsinhDerivPoly (u ^ 2)) u := by
  unfold arsinhPoly arsinhDerivPoly
  refine (((((hasDerivAt_id u).const_mul _).add ((hasDerivAt_pow 3 u).const_mul _)).add
    ((hasDerivAt_pow 5 u).const_mul _)).add ((hasDerivAt_pow 7 u).const_mul _)).add
    ((hasDerivAt_pow 9 u).const_mul _) |>.congr_deriv (by push_cast; ring)

private lemma arsinhDerivPoly_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 / 10000 < arsinhDerivPoly t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hid : arsinhDerivPoly t - 2 / 10000 =
      (24993 / 25000) * (1 - t) ^ 4 + (350319 / 100000) * t * (1 - t) ^ 3 +
        (24243 / 5000) * t ^ 2 * (1 - t) ^ 2 + (300241 / 100000) * t ^ 3 * (1 - t) +
        (8837 / 12500) * t ^ 4 := by unfold arsinhDerivPoly; ring
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith [hid, show (0 : ℝ) < (24993 / 25000) * (1 - 0) ^ 4 by norm_num]
  · have hlast : 0 < (8837 / 12500) * t ^ 4 := by positivity
    have hrest : 0 ≤ (24993 / 25000) * (1 - t) ^ 4 + (350319 / 100000) * t * (1 - t) ^ 3 +
        (24243 / 5000) * t ^ 2 * (1 - t) ^ 2 + (300241 / 100000) * t ^ 3 * (1 - t) := by
      positivity
    linarith

private lemma abs_inv_sqrt_sub_arsinhDerivPoly_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(Real.sqrt (1 + t))⁻¹ - arsinhDerivPoly t| ≤ 2 / 10000 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have ht_pos : 0 < 1 + t := by linarith
  have hs_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr ht_pos
  have hrm_pos : 0 < arsinhDerivPoly t - 2 / 10000 := sub_pos.mpr (arsinhDerivPoly_pos ht0 ht1)
  have hrp_pos : 0 < arsinhDerivPoly t + 2 / 10000 := by linarith
  let bp (n : ℝ) (j k : ℕ) : ℝ := (n / 10000000000) * t ^ j * (1 - t) ^ k
  have hbern_low : 0 ≤ 1 - (1 + t) * (arsinhDerivPoly t - 2 / 10000) ^ 2 := by
    have hid : 1 - (1 + t) * (arsinhDerivPoly t - 2 / 10000) ^ 2 =
        bp 5599216 0 15 + bp 611592 1 14 + bp 129472143 2 13 + bp 1998319136 3 12 +
        bp 9529578999 4 11 + bp 23945718654 5 10 + bp 36648821598 6 9 + bp 35828412392 7 8 +
        bp 22715718262 8 7 + bp 10270175292 9 6 + bp 5334213331 10 5 + bp 4026718856 11 4 +
        bp 2390045379 12 3 + bp 802973486 13 2 + bp 123631648 14 1 + bp 4151168 15 0 := by
      dsimp only [bp]; unfold arsinhDerivPoly; ring
    rw [hid]; dsimp only [bp]; positivity
  have hbern_high : 0 ≤ (1 + t) * (arsinhDerivPoly t + 2 / 10000) ^ 2 - 1 := by
    have hid : (1 + t) * (arsinhDerivPoly t + 2 / 10000) ^ 2 - 1 =
        bp 2400144 0 15 + bp 123412648 1 14 + bp 765667697 2 13 + bp 1993227744 3 12 +
        bp 2772697641 4 11 + bp 3821435826 5 10 + bp 10772567682 6 9 + bp 26578142488 7 8 +
        bp 41094426698 8 7 + bp 40426021588 9 6 + bp 25707674349 10 5 + bp 10360040184 11 4 +
        bp 2495677661 12 3 + bp 344890594 13 2 + bp 43222592 14 1 + bp 7163392 15 0 := by
      dsimp only [bp]; unfold arsinhDerivPoly; ring
    rw [hid]; dsimp only [bp]; positivity
  have hsq_eq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt ht_pos.le
  have hle1 : arsinhDerivPoly t - 2 / 10000 ≤ (Real.sqrt (1 + t))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hs_pos]
    have hsq : ((arsinhDerivPoly t - 2 / 10000) * Real.sqrt (1 + t)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, hsq_eq]; linarith
    nlinarith [mul_pos hrm_pos hs_pos]
  have hle2 : (Real.sqrt (1 + t))⁻¹ ≤ arsinhDerivPoly t + 2 / 10000 := by
    rw [inv_eq_one_div, div_le_iff₀ hs_pos]
    have hsq : 1 ^ 2 ≤ ((arsinhDerivPoly t + 2 / 10000) * Real.sqrt (1 + t)) ^ 2 := by
      rw [mul_pow, hsq_eq]; linarith
    nlinarith [mul_pos hrp_pos hs_pos]
  rw [abs_le]; constructor <;> linarith

private lemma abs_arsinh_sub_arsinhPoly_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.arsinh u - arsinhPoly u| ≤ 2 / 10000 := by
  have nonneg_case : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |Real.arsinh x - arsinhPoly x| ≤ 2 / 10000 := by
    intro x hx0 hx1
    have hupp : Real.arsinh x - arsinhPoly x ≤ (2 / 10000) * x :=
      le_of_hasDerivAt_le_on_Icc hx0 (by simp [arsinhPoly])
        (fun y _ ↦ (Real.hasDerivAt_arsinh y).sub (hasDerivAt_arsinhPoly y))
        (fun y _ ↦ (hasDerivAt_id y).const_mul (2 / 10000))
        (fun y hy ↦ by linarith [(abs_le.mp (abs_inv_sqrt_sub_arsinhDerivPoly_le
          (sq_nonneg y) (by nlinarith [hy.1, hy.2]))).2])
    have hlow : -(2 / 10000) * x ≤ Real.arsinh x - arsinhPoly x :=
      le_of_hasDerivAt_le_on_Icc hx0 (by simp [arsinhPoly])
        (fun y _ ↦ (hasDerivAt_id y).const_mul (-(2 / 10000)))
        (fun y _ ↦ (Real.hasDerivAt_arsinh y).sub (hasDerivAt_arsinhPoly y))
        (fun y hy ↦ by linarith [(abs_le.mp (abs_inv_sqrt_sub_arsinhDerivPoly_le
          (sq_nonneg y) (by nlinarith [hy.1, hy.2]))).1])
    rw [abs_le]; constructor <;> linarith
  rcases le_total 0 u with hu0 | hu0
  · exact nonneg_case u hu0 (abs_le.mp hu).2
  · have hb := nonneg_case (-u) (neg_nonneg.mpr hu0) (by linarith [(abs_le.mp hu).1])
    rwa [Real.arsinh_neg, show arsinhPoly (-u) = -arsinhPoly u by unfold arsinhPoly; ring,
      show |-Real.arsinh u - -arsinhPoly u| = |Real.arsinh u - arsinhPoly u| by
        rw [← abs_neg]; ring_nf] at hb

private lemma cos_mul_step (a b : ℝ) :
    Real.cos (a + b) + Real.cos (a - b) = 2 * Real.cos a * Real.cos b := by
  rw [Real.cos_add, Real.cos_sub]; ring

private lemma arsinhPoly_cos_eq (φ : ℝ) :
    arsinhPoly (Real.cos φ) =
      (2900801 / 3200000) * Real.cos φ + (-86533 / 3200000) * Real.cos (3 * φ) +
      (6773 / 3200000) * Real.cos (5 * φ) + (-347 / 1600000) * Real.cos (7 * φ) +
      (69 / 3200000) * Real.cos (9 * φ) := by
  have step (m n p d : ℝ) (hp : m + n = p) (hd : m - n = d) :
      Real.cos p = 2 * Real.cos m * Real.cos n - Real.cos d := by
    have h := cos_mul_step m n; rw [hp, hd] at h; linarith
  have h2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
  have h3 := step (2 * φ) φ (3 * φ) φ (by ring) (by ring)
  have h4 : Real.cos (4 * φ) = 2 * Real.cos (2 * φ) ^ 2 - 1 := by
    rw [show 4 * φ = 2 * (2 * φ) by ring, Real.cos_two_mul]
  have h5 := step (3 * φ) (2 * φ) (5 * φ) φ (by ring) (by ring)
  have h7 := step (4 * φ) (3 * φ) (7 * φ) φ (by ring) (by ring)
  have h9 := step (5 * φ) (4 * φ) (9 * φ) φ (by ring) (by ring)
  unfold arsinhPoly; rw [h9, h7, h5, h4, h3, h2]; ring

/-! ### Certified Polynomial Antiderivatives on `[0, 9]` -/

private def evalPoly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, s => c + s * evalPoly cs s

private lemma continuous_evalPoly (cs : List ℝ) : Continuous (evalPoly cs) := by
  induction cs with
  | nil => simpa [evalPoly] using continuous_const
  | cons _ _ ih => exact continuous_const.add (continuous_id.mul ih)

private def polyAdd : List ℝ → List ℝ → List ℝ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys
private def polyScale (α : ℝ) : List ℝ → List ℝ
  | [] => []
  | x :: xs => (α * x) :: polyScale α xs
private def polyDerivAux : ℕ → List ℝ → List ℝ
  | _, [] => []
  | k, c :: cs => ((k : ℝ) * c) :: polyDerivAux (k + 1) cs
private def polyDeriv : List ℝ → List ℝ
  | [] => []
  | _ :: tl => polyDerivAux 1 tl
private def polyL1 : List ℝ → ℝ
  | [] => 0
  | c :: cs => |c| + polyL1 cs

private lemma evalPoly_scale_cons_zero (α c : ℝ) (cs : List ℝ) :
    evalPoly (polyScale α (c :: cs)) 0 = α * c := by simp [evalPoly, polyScale]
private lemma evalPoly_polyAdd (xs ys : List ℝ) (s : ℝ) :
    evalPoly (polyAdd xs ys) s = evalPoly xs s + evalPoly ys s := by
  induction xs generalizing ys with
  | nil => simp [polyAdd, evalPoly]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAdd, evalPoly]
    | cons _ _ => simp only [polyAdd, evalPoly, ih]; ring
private lemma evalPoly_polyScale (α : ℝ) (xs : List ℝ) (s : ℝ) :
    evalPoly (polyScale α xs) s = α * evalPoly xs s := by
  induction xs with | nil => simp [polyScale, evalPoly] | cons _ _ ih =>
    simp only [polyScale, evalPoly, ih]; ring
private lemma evalPoly_polyDerivAux (cs : List ℝ) (k : ℕ) (s : ℝ) :
    evalPoly (polyDerivAux (k + 1) cs) s =
      (k : ℝ) * evalPoly cs s + evalPoly (polyDerivAux 1 cs) s := by
  induction cs generalizing k with | nil => simp [polyDerivAux, evalPoly] | cons _ _ ih =>
    simp only [polyDerivAux, evalPoly]; rw [ih (k + 1), ih 1]; push_cast; ring

private lemma hasDerivAt_evalPoly (cs : List ℝ) (s : ℝ) :
    HasDerivAt (evalPoly cs) (evalPoly (polyDeriv cs) s) s := by
  induction cs with
  | nil =>
    rw [show evalPoly [] = fun _ : ℝ ↦ (0 : ℝ) from rfl]
    simpa [evalPoly, polyDeriv] using hasDerivAt_const s (0 : ℝ)
  | cons c cs ih =>
    rw [show evalPoly (c :: cs) = fun x ↦ c + x * evalPoly cs x from rfl, polyDeriv]
    refine ((hasDerivAt_const s c).add ((hasDerivAt_id s).mul ih)).congr_deriv ?_
    cases cs with
    | nil => simp [polyDeriv, polyDerivAux, evalPoly, id_eq]
    | cons _ cs1 =>
      simp only [polyDerivAux, evalPoly, polyDeriv, id_eq]
      rw [evalPoly_polyDerivAux cs1 1 s]; push_cast; ring

private lemma abs_evalPoly_le_polyL1 (cs : List ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |evalPoly cs s| ≤ polyL1 cs := by
  induction cs with
  | nil => simp [evalPoly, polyL1]
  | cons c cs ih =>
    simp only [evalPoly, polyL1]
    calc
      |c + s * evalPoly cs s| ≤ |c| + |s * evalPoly cs s| := abs_add_le _ _
      _ = |c| + s * |evalPoly cs s| := by rw [abs_mul, abs_of_nonneg hs0]
      _ ≤ |c| + 1 * polyL1 cs := by gcongr
      _ = |c| + polyL1 cs := by ring

private def bessel9Coeffs : List ℝ :=
  let b (k : ℕ) : ℝ := (-1 : ℝ) ^ k * (9 / 2 : ℝ) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)
  [b 0, 0, b 1, 0, b 2, 0, b 3, 0, b 4, 0, b 5, 0, b 6, 0, b 7, 0,
   b 8, 0, b 9, 0, b 10, 0, b 11, 0, b 12, 0, b 13, 0, b 14]

private lemma evalPoly_bessel9Coeffs (s : ℝ) :
    evalPoly bessel9Coeffs s = besselPoly 14 (9 * s) := by
  unfold bessel9Coeffs besselPoly
  simp only [evalPoly, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private def gCoeffs0 : List ℝ := polyScale (1 / 10000000) [-6256984, 19098841, 110857426,
  -197001786, -551318978, 651760180, 1244245209, -1007191925, -1415730350, 1183580265, 1287839276,
  -699199248, -688037330, 320611017, 245481698, -153774398, -104900944, 27711696, 19519470,
  -8106417, -3919943, 1949216, 1025604, -96957, -58498, 41316, 14001, -3927, -1925]
private def hCoeffs0 : List ℝ := polyScale (1 / 10000000) [1504222, -12140663, -15442162,
  105326473, 34860731, -389773301, -138855989, 550954063, 103133863, -542439177, -2453919,
  478473375, 119728888, -134318862, 7636990, 71745986, 913984, -24840448, -6101957, 1325805,
  -1066825, -1223279, -136815, 129467, 31970, 1906, 7181, 4522, 878]
private def gCoeffs1 : List ℝ := polyScale (1 / 10000000) [118217, 18911, -2625762, -59885,
  13660905, -23614, -31132783, 270325, 39692629, -430222, -32303320, 366861, 18231191, -204738,
  -7553868, 80725, 2394594, -23490, -598623, 5814, 121000, -1548, -20437, 310, 2996, 20, -360,
  -23, 24]
private def hCoeffs1 : List ℝ := polyScale (1 / 10000000) [-112792, 440361, 2098038, -4482016,
  -10268862, 15154660, 22683534, -25593575, -28376742, 25922774, 22800807, -17501019, -12749365,
  8439856, 5245569, -3052873, -1655123, 858008, 412937, -192306, -82959, 35387, 13610, -5614,
  -1946, 775, 278, -72, -33]
private def gCoeffs2 : List ℝ := polyScale (1 / 10000000) [-4138, -10020, 91368, 100873, -475763,
  -339374, 1085619, 571540, -1385638, -577874, 1128715, 389662, -637470, -187724, 264244, 67840,
  -83806, -19070, 20992, 4289, -4258, -790, 714, 122, -100, -16, 12, 2, -1]
private def hCoeffs2 : List ℝ := polyScale (1 / 10000000) [7957, -13300, -162658, 136984, 825695,
  -466280, -1860078, 790885, 2355746, -803510, -1908956, 543694, 1074093, -262618, -443976, 95100,
  140498, -26778, -35128, 6031, 7114, -1112, -1191, 171, 168, -22, -20, 2, 2]
private def gCoeffs3 : List ℝ := polyScale (1 / 10000000) [219, 735, -4690, -7466, 24196, 25232,
  -54956, -42613, 69949, 43169, -56874, -29150, 32079, 14058, -13284, -5085, 4210, 1430, -1054,
  -322, 214, 59, -36, -9, 5, 1, -1, 0, 0]
private def hCoeffs3 : List ℝ := polyScale (1 / 10000000) [-636, 557, 13069, -5708, -66464, 19383,
  149885, -32829, -189956, 33322, 154004, -22532, -86683, 10878, 35841, -3938, -11344, 1108, 2837,
  -250, -575, 46, 96, -7, -14, 1, 2, 0, 0]

private def harmonicPrimitive (a b : ℝ) (gL hL : List ℝ) (ρ : ℝ) : ℝ :=
  Real.exp (-ρ) *
    (evalPoly gL (ρ / 9) * Real.cos (a * ρ - b) + evalPoly hL (ρ / 9) * Real.sin (a * ρ - b))

private def harmonicDerivExpr (a b : ℝ) (gL hL : List ℝ) (ρ : ℝ) : ℝ :=
  Real.exp (-ρ) *
    (((1 / 9 : ℝ) * evalPoly (polyDeriv gL) (ρ / 9) - evalPoly gL (ρ / 9) +
        a * evalPoly hL (ρ / 9)) * Real.cos (a * ρ - b) +
      ((1 / 9 : ℝ) * evalPoly (polyDeriv hL) (ρ / 9) - evalPoly hL (ρ / 9) -
        a * evalPoly gL (ρ / 9)) * Real.sin (a * ρ - b))

private lemma continuous_harmonicDerivExpr (a b : ℝ) (gL hL : List ℝ) :
    Continuous (harmonicDerivExpr a b gL hL) := by
  unfold harmonicDerivExpr
  have cp (cs : List ℝ) : Continuous fun ρ : ℝ ↦ evalPoly cs (ρ / 9) :=
    (continuous_evalPoly cs).comp (by fun_prop)
  have hg := cp gL; have hh := cp hL; have hdg := cp (polyDeriv gL); have hdh := cp (polyDeriv hL)
  fun_prop

private lemma hasDerivAt_harmonicPrimitive (a b : ℝ) (gL hL : List ℝ) (ρ : ℝ) :
    HasDerivAt (harmonicPrimitive a b gL hL) (harmonicDerivExpr a b gL hL ρ) ρ := by
  unfold harmonicPrimitive harmonicDerivExpr
  have hexp := (hasDerivAt_id ρ).neg.exp
  have hlin9 : HasDerivAt (fun x : ℝ ↦ x / 9) (1 / 9) ρ := by
    simpa [one_div] using (hasDerivAt_id ρ).div_const (9 : ℝ)
  have hg := (hasDerivAt_evalPoly gL (ρ / 9)).comp ρ hlin9
  have hh := (hasDerivAt_evalPoly hL (ρ / 9)).comp ρ hlin9
  have harg : HasDerivAt (fun x : ℝ ↦ a * x - b) a ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul a).sub_const b
  exact (hexp.mul ((hg.mul harg.cos).add (hh.mul harg.sin))).congr_deriv (by dsimp; ring)

private def resGList (a d : ℝ) (gL hL : List ℝ) : List ℝ :=
  polyAdd (polyAdd (polyScale (1 / 9) (polyDeriv gL))
    (polyAdd (polyScale (-1) gL) (polyScale a hL))) (polyScale (-d) bessel9Coeffs)
private def resHList (a : ℝ) (gL hL : List ℝ) : List ℝ :=
  polyAdd (polyScale (1 / 9) (polyDeriv hL)) (polyAdd (polyScale (-1) hL) (polyScale (-a) gL))
private lemma harmonicDerivExpr_sub_target_le (a b d : ℝ) (gL hL : List ℝ) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h9 : ρ ≤ 9) :
    d * Real.exp (-ρ) * besselPoly 14 ρ * Real.cos (a * ρ - b) ≥
      harmonicDerivExpr a b gL hL ρ -
        (polyL1 (resGList a d gL hL) + polyL1 (resHList a gL hL)) * Real.exp (-ρ) := by
  have hs0 : 0 ≤ ρ / 9 := div_nonneg h0 (by positivity)
  have hs1 : ρ / 9 ≤ 1 := (div_le_one (by positivity)).mpr h9
  have hg_eq : (1 / 9 : ℝ) * evalPoly (polyDeriv gL) (ρ / 9) - evalPoly gL (ρ / 9) +
      a * evalPoly hL (ρ / 9) - d * besselPoly 14 ρ = evalPoly (resGList a d gL hL) (ρ / 9) := by
    rw [resGList, evalPoly_polyAdd, evalPoly_polyAdd, evalPoly_polyAdd, evalPoly_polyScale,
      evalPoly_polyScale, evalPoly_polyScale, evalPoly_polyScale, evalPoly_bessel9Coeffs,
      show 9 * (ρ / 9) = ρ by ring]; ring
  have hh_eq : (1 / 9 : ℝ) * evalPoly (polyDeriv hL) (ρ / 9) - evalPoly hL (ρ / 9) -
      a * evalPoly gL (ρ / 9) = evalPoly (resHList a gL hL) (ρ / 9) := by
    rw [resHList, evalPoly_polyAdd, evalPoly_polyAdd, evalPoly_polyScale, evalPoly_polyScale,
      evalPoly_polyScale]; ring
  have hdiff : harmonicDerivExpr a b gL hL ρ -
      d * Real.exp (-ρ) * besselPoly 14 ρ * Real.cos (a * ρ - b) =
      Real.exp (-ρ) * (evalPoly (resGList a d gL hL) (ρ / 9) * Real.cos (a * ρ - b) +
        evalPoly (resHList a gL hL) (ρ / 9) * Real.sin (a * ρ - b)) := by
    unfold harmonicDerivExpr; rw [← hg_eq, ← hh_eq]; ring
  have habs_g : |evalPoly (resGList a d gL hL) (ρ / 9) * Real.cos (a * ρ - b)| ≤
      polyL1 (resGList a d gL hL) := by
    rw [abs_mul]
    exact (mul_le_mul (abs_evalPoly_le_polyL1 _ hs0 hs1) (Real.abs_cos_le_one _) (abs_nonneg _)
      (le_trans (abs_nonneg _) (abs_evalPoly_le_polyL1 _ hs0 hs1))).trans (mul_one _).le
  have habs_h : |evalPoly (resHList a gL hL) (ρ / 9) * Real.sin (a * ρ - b)| ≤
      polyL1 (resHList a gL hL) := by
    rw [abs_mul]
    exact (mul_le_mul (abs_evalPoly_le_polyL1 _ hs0 hs1) (Real.abs_sin_le_one _) (abs_nonneg _)
      (le_trans (abs_nonneg _) (abs_evalPoly_le_polyL1 _ hs0 hs1))).trans (mul_one _).le
  have hsum_le : evalPoly (resGList a d gL hL) (ρ / 9) * Real.cos (a * ρ - b) +
      evalPoly (resHList a gL hL) (ρ / 9) * Real.sin (a * ρ - b) ≤
      polyL1 (resGList a d gL hL) + polyL1 (resHList a gL hL) := by
    linarith [le_abs_self (evalPoly (resGList a d gL hL) (ρ / 9) * Real.cos (a * ρ - b)),
      le_abs_self (evalPoly (resHList a gL hL) (ρ / 9) * Real.sin (a * ρ - b))]
  linarith [mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-ρ)).le]

private lemma residual_bounds_all :
    polyL1 (resGList (114 / 250) (2900801 / 3200000) gCoeffs0 hCoeffs0) +
        polyL1 (resHList (114 / 250) gCoeffs0 hCoeffs0) ≤ 3 / 1000000 ∧
      polyL1 (resGList (342 / 250) (-86533 / 3200000) gCoeffs1 hCoeffs1) +
        polyL1 (resHList (342 / 250) gCoeffs1 hCoeffs1) ≤ 4 / 1000000 ∧
      polyL1 (resGList (570 / 250) (6773 / 3200000) gCoeffs2 hCoeffs2) +
        polyL1 (resHList (570 / 250) gCoeffs2 hCoeffs2) ≤ 5 / 1000000 ∧
      polyL1 (resGList (798 / 250) (-347 / 1600000) gCoeffs3 hCoeffs3) +
        polyL1 (resHList (798 / 250) gCoeffs3 hCoeffs3) ≤ 6 / 1000000 := by
  norm_num [resGList, resHList, gCoeffs0, hCoeffs0, gCoeffs1, hCoeffs1, gCoeffs2, hCoeffs2,
    gCoeffs3, hCoeffs3, bessel9Coeffs, polyAdd, polyScale, polyDeriv, polyDerivAux, polyL1]

private lemma integral_exp_neg_zero_to_nine :
    (∫ ρ in (0 : ℝ)..9, Real.exp (-ρ)) = 1 - Real.exp (-9) := by
  have hd : ∀ ρ ∈ uIcc (0 : ℝ) 9, HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-ρ)) ρ :=
    fun ρ _ ↦ (hasDerivAt_id ρ).neg.exp.neg.congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cInt (by fun_prop))]
  norm_num [Real.exp_zero]; ring

private def harmonicBound (a b err : ℝ) (gL hL : List ℝ) : ℝ :=
  harmonicPrimitive a b gL hL 9 - harmonicPrimitive a b gL hL 0 - err

private lemma integral_harmonic_term_ge (a b d err : ℝ) (gL hL : List ℝ)
    (herr : polyL1 (resGList a d gL hL) + polyL1 (resHList a gL hL) ≤ err) :
    harmonicBound a b err gL hL ≤
      ∫ ρ in (0 : ℝ)..9, d * Real.exp (-ρ) * besselPoly 14 ρ * Real.cos (a * ρ - b) := by
  set cRes : ℝ := polyL1 (resGList a d gL hL) + polyL1 (resHList a gL hL)
  have hint_hd := cInt (a := 0) (b := 9) (continuous_harmonicDerivExpr a b gL hL)
  have hint_err := cInt (a := 0) (b := 9) (f := fun ρ ↦ cRes * Real.exp (-ρ)) (by fun_prop)
  have hb := continuous_besselPoly 14
  have hint_tgt := cInt (a := 0) (b := 9)
    (f := fun ρ ↦ d * Real.exp (-ρ) * besselPoly 14 ρ * Real.cos (a * ρ - b)) (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ρ _ ↦ hasDerivAt_harmonicPrimitive a b gL hL ρ) hint_hd
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 9)
    (hint_hd.sub hint_err) hint_tgt fun ρ hρ ↦
    harmonicDerivExpr_sub_target_le a b d gL hL hρ.1 hρ.2
  rw [intervalIntegral.integral_sub hint_hd hint_err, intervalIntegral.integral_const_mul,
    hftc, integral_exp_neg_zero_to_nine] at hmono
  have herr_nonneg : 0 ≤ cRes := by
    dsimp [cRes]
    linarith [abs_nonneg (evalPoly (resGList a d gL hL) 0),
      abs_evalPoly_le_polyL1 (resGList a d gL hL) le_rfl zero_le_one,
      abs_nonneg (evalPoly (resHList a gL hL) 0),
      abs_evalPoly_le_polyL1 (resHList a gL hL) le_rfl zero_le_one]
  have hprod : cRes * (1 - Real.exp (-9)) ≤ err * 1 :=
    mul_le_mul herr (by linarith [Real.exp_pos (-9)])
      (by linarith [exp_neg_nine_bounds.2]) (herr_nonneg.trans herr)
  unfold harmonicBound; linarith

private lemma endpoint_tail_harmonic_ge {g1 h1 bg bh θ : ℝ}
    (hg : |g1| ≤ bg) (hh : |h1| ≤ bh) :
    -(bg + bh) * Real.exp (-9) ≤ Real.exp (-9) * (g1 * Real.cos θ + h1 * Real.sin θ) := by
  have hc_le : |g1 * Real.cos θ| ≤ bg := by
    rw [abs_mul]
    exact (mul_le_mul hg (Real.abs_cos_le_one θ) (abs_nonneg _)
      ((abs_nonneg g1).trans hg)).trans (mul_one bg).le
  have hs_le : |h1 * Real.sin θ| ≤ bh := by
    rw [abs_mul]
    exact (mul_le_mul hh (Real.abs_sin_le_one θ) (abs_nonneg _)
      ((abs_nonneg h1).trans hh)).trans (mul_one bh).le
  have hsum : -(bg + bh) ≤ g1 * Real.cos θ + h1 * Real.sin θ := by
    linarith [neg_abs_le (g1 * Real.cos θ), neg_abs_le (h1 * Real.sin θ)]
  linarith [mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-9)).le]

private lemma endpoint_sum_lower_bound :
    623768 / 1000000 <
      harmonicBound (114 / 250) (57 / 250) (3 / 1000000) gCoeffs0 hCoeffs0 +
      harmonicBound (342 / 250) (171 / 250) (4 / 1000000) gCoeffs1 hCoeffs1 +
      harmonicBound (570 / 250) (285 / 250) (5 / 1000000) gCoeffs2 hCoeffs2 +
      harmonicBound (798 / 250) (399 / 250) (6 / 1000000) gCoeffs3 hCoeffs3 := by
  have h0_vals : evalPoly gCoeffs0 0 = -6256984 / 10000000 ∧
      evalPoly hCoeffs0 0 = 1504222 / 10000000 ∧ evalPoly gCoeffs1 0 = 118217 / 10000000 ∧
      evalPoly hCoeffs1 0 = -112792 / 10000000 ∧ evalPoly gCoeffs2 0 = -4138 / 10000000 ∧
      evalPoly hCoeffs2 0 = 7957 / 10000000 ∧ evalPoly gCoeffs3 0 = 219 / 10000000 ∧
      evalPoly hCoeffs3 0 = -636 / 10000000 := by
    simp only [gCoeffs0, hCoeffs0, gCoeffs1, hCoeffs1, gCoeffs2, hCoeffs2, gCoeffs3, hCoeffs3,
      evalPoly_scale_cons_zero]
    norm_num
  rcases h0_vals with ⟨hg0_0, hh0_0, hg1_0, hh1_0, hg2_0, hh2_0, hg3_0, hh3_0⟩
  have h1_vals : evalPoly gCoeffs0 1 = 278135605 / 10000000 ∧
      evalPoly hCoeffs0 1 = 206986907 / 10000000 ∧ |evalPoly gCoeffs1 1| ≤ 15 / 10000 ∧
      |evalPoly hCoeffs1 1| ≤ 32 / 10000 ∧ |evalPoly gCoeffs2 1| ≤ 1 / 10000 ∧
      |evalPoly hCoeffs2 1| ≤ 2 / 10000 ∧ |evalPoly gCoeffs3 1| ≤ 1 / 10000 ∧
      |evalPoly hCoeffs3 1| ≤ 1 / 10000 := by
    norm_num [gCoeffs0, hCoeffs0, gCoeffs1, hCoeffs1, gCoeffs2, hCoeffs2, gCoeffs3, hCoeffs3,
      polyScale, evalPoly]
  rcases h1_vals with ⟨hg0_1, hh0_1, hg1_1, hh1_1, hg2_1, hh2_1, hg3_1, hh3_1⟩
  have hc9 := trig_taylor_bounds_nonneg 3 (969 / 250) (by positivity)
  have hb0 := trig_taylor_bounds_nonneg 2 (57 / 250) (by positivity)
  have hb1 := trig_taylor_bounds_nonneg 2 (171 / 250) (by positivity)
  have hb2 := trig_taylor_bounds_nonneg 2 (57 / 50) (by positivity)
  have hb3 := trig_taylor_bounds_nonneg 2 (399 / 250) (by positivity)
  have htrig :
      -742347 / 1000000 ≤ Real.cos (969 / 250) ∧ -26807 / 40000 ≤ Real.sin (969 / 250) ∧
      2435301 / 2500000 ≤ Real.cos (57 / 250) ∧ 2260297 / 10000000 ≤ Real.sin (57 / 250) ∧
      Real.cos (171 / 250) ≤ 3875257 / 5000000 ∧ Real.sin (171 / 250) ≤ 6318983 / 10000000 ∧
      521993 / 1250000 ≤ Real.cos (57 / 50) ∧ 4543167 / 5000000 ≤ Real.sin (57 / 50) ∧
      Real.cos (399 / 250) ≤ -6293 / 250000 ∧ Real.sin (399 / 250) ≤ 9996867 / 10000000 :=
    ⟨le_trans (by norm_num [cosTaylor, Finset.sum_range_succ]) hc9.2.2.1,
     le_trans (by norm_num [sinTaylor, Finset.sum_range_succ]) hc9.2.2.2,
     le_trans (by norm_num [cosTaylor, Finset.sum_range_succ]) hb0.2.2.1,
     le_trans (by norm_num [sinTaylor, Finset.sum_range_succ]) hb0.2.2.2,
     le_trans hb1.1 (by norm_num [cosTaylor, Finset.sum_range_succ]),
     le_trans hb1.2.1 (by norm_num [sinTaylor, Finset.sum_range_succ]),
     le_trans (by norm_num [cosTaylor, Finset.sum_range_succ]) hb2.2.2.1,
     le_trans (by norm_num [sinTaylor, Finset.sum_range_succ]) hb2.2.2.2,
     le_trans hb3.1 (by norm_num [cosTaylor, Finset.sum_range_succ]),
     le_trans hb3.2.1 (by norm_num [sinTaylor, Finset.sum_range_succ])⟩
  rcases htrig with
    ⟨hc9_lo, hs9_lo, hcb0_lo, hsb0_lo, hcb1_hi, hsb1_hi, hcb2_lo, hsb2_lo, hcb3_hi, hsb3_hi⟩
  have hf1_9 := endpoint_tail_harmonic_ge (θ := 2907 / 250) hg1_1 hh1_1
  have hf2_9 := endpoint_tail_harmonic_ge (θ := 969 / 50) hg2_1 hh2_1
  have hf3_9 := endpoint_tail_harmonic_ge (θ := 6783 / 250) hg3_1 hh3_1
  have hf0_9 : (6171 / 50000000) * (-17259529118183 / 500000000000) ≤
      Real.exp (-9) * ((278135605 / 10000000) * Real.cos (969 / 250) +
        (206986907 / 10000000) * Real.sin (969 / 250)) := by
    have hin : -17259529118183 / 500000000000 ≤ (278135605 / 10000000) * Real.cos (969 / 250) +
        (206986907 / 10000000) * Real.sin (969 / 250) := by linarith
    exact (mul_le_mul_of_nonpos_right exp_neg_nine_bounds.2.le (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hin (Real.exp_pos (-9)).le)
  unfold harmonicBound harmonicPrimitive
  norm_num [Real.cos_neg, Real.sin_neg]
  rw [hg0_0, hh0_0, hg1_0, hh1_0, hg2_0, hh2_0, hg3_0, hh3_0, hg0_1, hh0_1]
  linarith [exp_neg_nine_bounds.2]

/-! ### Assembling the Full Integral Inequality -/

private def krivineOuterIntegrand (ρ : ℝ) : ℝ :=
  Real.arsinh (Real.cos ((57 / 250) * (2 * ρ - 1))) * Real.exp (-ρ) * besselJ0Integral ρ

private lemma continuous_krivineOuterIntegrand : Continuous krivineOuterIntegrand := by
  unfold krivineOuterIntegrand
  exact ((Continuous.arsinh (Real.continuous_cos.comp (by fun_prop))).mul
    (Real.continuous_exp.comp continuous_neg)).mul continuous_besselJ0Integral

private lemma norm_krivineOuterIntegrand_le (ρ : ℝ) :
    ‖krivineOuterIntegrand ρ‖ ≤ Real.arsinh 1 * Real.exp (-ρ) := by
  rw [Real.norm_eq_abs, krivineOuterIntegrand, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-ρ))]
  have harsinh : |Real.arsinh (Real.cos ((57 / 250) * (2 * ρ - 1)))| ≤ Real.arsinh 1 := by
    rw [abs_le, ← Real.arsinh_neg, Real.arsinh_le_arsinh, Real.arsinh_le_arsinh]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hb := abs_besselJ0Integral_le_one ρ
  have h1 : 0 ≤ Real.arsinh 1 := by rw [← Real.arsinh_zero, Real.arsinh_le_arsinh]; norm_num
  exact (by gcongr : _ ≤ (Real.arsinh 1 * Real.exp (-ρ)) * 1).trans (mul_one _).le

private lemma integrableOn_krivineOuterIntegrand_Ioi (c : ℝ) :
    IntegrableOn krivineOuterIntegrand (Ioi c) :=
  (integrableOn_exp_neg_Ioi c |>.const_mul (Real.arsinh 1)).mono'
    continuous_krivineOuterIntegrand.aestronglyMeasurable
    (Filter.Eventually.of_forall norm_krivineOuterIntegrand_le)

private lemma krivineOuterIntegrand_Icc_lower_bound :
    623524 / 1000000 < ∫ ρ in (0 : ℝ)..9, krivineOuterIntegrand ρ := by
  let hTerm (a b d ρ : ℝ) : ℝ := d * Real.exp (-ρ) * besselPoly 14 ρ * Real.cos (a * ρ - b)
  set mainFour : ℝ → ℝ := fun ρ ↦
    hTerm (114 / 250) (57 / 250) (2900801 / 3200000) ρ +
      hTerm (342 / 250) (171 / 250) (-86533 / 3200000) ρ +
      hTerm (570 / 250) (285 / 250) (6773 / 3200000) ρ +
      hTerm (798 / 250) (399 / 250) (-347 / 1600000) ρ
  have hcont_bp := continuous_besselPoly 14
  have hcont_mf : Continuous mainFour := by dsimp [mainFour, hTerm]; fun_prop
  have hres := residual_bounds_all
  have hi0 := integral_harmonic_term_ge (114 / 250) (57 / 250) (2900801 / 3200000)
    (3 / 1000000) gCoeffs0 hCoeffs0 hres.1
  have hi1 := integral_harmonic_term_ge (342 / 250) (171 / 250) (-86533 / 3200000)
    (4 / 1000000) gCoeffs1 hCoeffs1 hres.2.1
  have hi2 := integral_harmonic_term_ge (570 / 250) (285 / 250) (6773 / 3200000)
    (5 / 1000000) gCoeffs2 hCoeffs2 hres.2.2.1
  have hi3 := integral_harmonic_term_ge (798 / 250) (399 / 250) (-347 / 1600000)
    (6 / 1000000) gCoeffs3 hCoeffs3 hres.2.2.2
  have intT (a b d : ℝ) := cInt (a := 0) (b := 9) (f := hTerm a b d) (by dsimp [hTerm]; fun_prop)
  have hmain_sum : (∫ ρ in (0 : ℝ)..9, mainFour ρ) =
      (∫ ρ in (0 : ℝ)..9, hTerm (114 / 250) (57 / 250) (2900801 / 3200000) ρ) +
      (∫ ρ in (0 : ℝ)..9, hTerm (342 / 250) (171 / 250) (-86533 / 3200000) ρ) +
      (∫ ρ in (0 : ℝ)..9, hTerm (570 / 250) (285 / 250) (6773 / 3200000) ρ) +
      (∫ ρ in (0 : ℝ)..9, hTerm (798 / 250) (399 / 250) (-347 / 1600000) ρ) := by
    have i0 := intT (114 / 250) (57 / 250) (2900801 / 3200000)
    have i1 := intT (342 / 250) (171 / 250) (-86533 / 3200000)
    have i2 := intT (570 / 250) (285 / 250) (6773 / 3200000)
    have i3 := intT (798 / 250) (399 / 250) (-347 / 1600000)
    rw [← intervalIntegral.integral_add i0 i1, ← intervalIntegral.integral_add (i0.add i1) i2,
      ← intervalIntegral.integral_add ((i0.add i1).add i2) i3]
  have hmain_lb : 623768 / 1000000 < ∫ ρ in (0 : ℝ)..9, mainFour ρ := by
    dsimp [hTerm] at hmain_sum; linarith [endpoint_sum_lower_bound]
  set errConst : ℝ := 2 / 10000 + 69 / 3200000 +
    (2994801 / 3200000) * ((9 / 2 : ℝ) ^ 30 / ((Nat.factorial 15 : ℝ) ^ 2))
  have hpt : ∀ ρ ∈ Icc (0 : ℝ) 9,
      mainFour ρ - errConst * Real.exp (-ρ) ≤ krivineOuterIntegrand ρ := by
    intro ρ hρ
    set φ : ℝ := (57 / 250) * (2 * ρ - 1)
    have hq_err := abs_arsinh_sub_arsinhPoly_le (Real.abs_cos_le_one φ)
    have hjb_err := abs_besselJ0Integral_sub_besselPoly14 hρ.1 hρ.2
    set S4 : ℝ := (2900801 / 3200000) * Real.cos ((114 / 250) * ρ - 57 / 250) +
      (-86533 / 3200000) * Real.cos ((342 / 250) * ρ - 171 / 250) +
      (6773 / 3200000) * Real.cos ((570 / 250) * ρ - 285 / 250) +
      (-347 / 1600000) * Real.cos ((798 / 250) * ρ - 399 / 250)
    have hpoly_eq : arsinhPoly (Real.cos φ) = S4 + (69 / 3200000) * Real.cos (9 * φ) := by
      rw [arsinhPoly_cos_eq φ, show 3 * φ = (342 / 250) * ρ - 171 / 250 by dsimp [φ]; ring,
        show 5 * φ = (570 / 250) * ρ - 285 / 250 by dsimp [φ]; ring,
        show 7 * φ = (798 / 250) * ρ - 399 / 250 by dsimp [φ]; ring,
        show φ = (114 / 250) * ρ - 57 / 250 by dsimp [φ]; ring]
    have habs_S4 : |S4| ≤ 2994801 / 3200000 := by
      dsimp [S4]
      have c1 := Real.abs_cos_le_one ((114 / 250) * ρ - 57 / 250)
      have c3 := Real.abs_cos_le_one ((342 / 250) * ρ - 171 / 250)
      have c5 := Real.abs_cos_le_one ((570 / 250) * ρ - 285 / 250)
      have c7 := Real.abs_cos_le_one ((798 / 250) * ρ - 399 / 250)
      rw [abs_le] at c1 c3 c5 c7 ⊢; constructor <;> linarith
    have hd1 : |(Real.arsinh (Real.cos φ) - arsinhPoly (Real.cos φ)) * besselJ0Integral ρ| ≤
        2 / 10000 := by
      rw [abs_mul]; exact (mul_le_mul hq_err (abs_besselJ0Integral_le_one ρ)
        (abs_nonneg _) (by positivity)).trans (by norm_num)
    have hd2 : |(69 / 3200000) * Real.cos (9 * φ) * besselJ0Integral ρ| ≤ 69 / 3200000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
      have hc9 := Real.abs_cos_le_one (9 * φ); have hb1 := abs_besselJ0Integral_le_one ρ
      exact (by gcongr : _ ≤ (69 : ℝ) / 3200000 * 1 * 1).trans (by norm_num)
    have hd3 : |S4 * (besselJ0Integral ρ - besselPoly 14 ρ)| ≤
        (2994801 / 3200000) * ((9 / 2 : ℝ) ^ 30 / ((Nat.factorial 15 : ℝ) ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul habs_S4 hjb_err (abs_nonneg _) (by positivity)
    have hsplit : Real.arsinh (Real.cos φ) * besselJ0Integral ρ - S4 * besselPoly 14 ρ =
        (Real.arsinh (Real.cos φ) - arsinhPoly (Real.cos φ)) * besselJ0Integral ρ +
        (69 / 3200000) * Real.cos (9 * φ) * besselJ0Integral ρ +
        S4 * (besselJ0Integral ρ - besselPoly 14 ρ) := by rw [hpoly_eq]; ring
    have hcomb : -errConst ≤
        Real.arsinh (Real.cos φ) * besselJ0Integral ρ - S4 * besselPoly 14 ρ := by
      rw [hsplit]; dsimp [errConst]
      linarith [neg_abs_le ((Real.arsinh (Real.cos φ) - arsinhPoly (Real.cos φ)) *
          besselJ0Integral ρ),
        neg_abs_le ((69 / 3200000) * Real.cos (9 * φ) * besselJ0Integral ρ),
        neg_abs_le (S4 * (besselJ0Integral ρ - besselPoly 14 ρ))]
    have hexp_mul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-ρ)).le
    have hmf_eq : mainFour ρ = S4 * Real.exp (-ρ) * besselPoly 14 ρ := by
      dsimp [mainFour, hTerm, S4]; ring
    rw [hmf_eq]; dsimp [krivineOuterIntegrand, φ] at hexp_mul ⊢; linarith
  have hint_mf := cInt (a := 0) (b := 9) hcont_mf
  have hint_err := cInt (a := 0) (b := 9) (f := fun ρ ↦ errConst * Real.exp (-ρ)) (by fun_prop)
  have hint_mono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 9)
    (hint_mf.sub hint_err) (cInt continuous_krivineOuterIntegrand) hpt
  rw [intervalIntegral.integral_sub hint_mf hint_err, intervalIntegral.integral_const_mul,
    integral_exp_neg_zero_to_nine] at hint_mono
  have herr_pos : 0 ≤ errConst := by dsimp [errConst]; positivity
  have herr_ub : errConst < 244 / 1000000 := by
    dsimp [errConst]; rw [show Nat.factorial 15 = 1307674368000 from rfl]; norm_num
  have hprod : errConst * (1 - Real.exp (-9)) ≤ errConst := by
    have h1 : 1 - Real.exp (-9) ≤ 1 := by linarith [Real.exp_pos (-9)]
    simpa using mul_le_mul_of_nonneg_left h1 herr_pos
  exact (by norm_num : (623524 : ℝ) / 1000000 = 623768 / 1000000 - 244 / 1000000).trans_lt
    ((sub_lt_sub hmain_lb (hprod.trans_lt herr_ub)).trans_le hint_mono)

/-- At `η = 57 / 250 = 0.228`, Krivine's reduced integral exceeds `(2 / π) ln(1 + √2)`. -/
theorem krivineReducedIntegral_gt_two_div_pi_mul_log :
    (2 / Real.pi) * Real.log (1 + Real.sqrt 2) < krivineReducedIntegral (57 / 250) := by
  rw [krivineReducedIntegral_def]
  refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_two Real.pi_pos)
  have hinner : ∀ ρ : ℝ,
      (∫ θ in Ioo (0 : ℝ) Real.pi,
        Real.arsinh (Real.cos ((57 / 250) * (2 * ρ - 1))) * Real.exp (-ρ) *
          Real.cos (ρ * Real.sin θ) * (Real.sqrt 2 / Real.pi)) =
        Real.sqrt 2 * krivineOuterIntegrand ρ := fun ρ ↦ by
    have hrew : (fun θ : ℝ ↦
        Real.arsinh (Real.cos ((57 / 250) * (2 * ρ - 1))) * Real.exp (-ρ) *
          Real.cos (ρ * Real.sin θ) * (Real.sqrt 2 / Real.pi)) =
        fun θ ↦ (Real.sqrt 2 * Real.arsinh (Real.cos ((57 / 250) * (2 * ρ - 1))) *
          Real.exp (-ρ) * (1 / Real.pi)) * Real.cos (ρ * Real.sin θ) := by ext θ; ring
    rw [hrew, integral_const_mul, krivineOuterIntegrand, besselJ0Integral]; ring
  simp_rw [hinner]; rw [integral_const_mul]
  have hunion : Ioc (0 : ℝ) 9 ∪ Ioi 9 = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have hint0 : IntegrableOn krivineOuterIntegrand (Ioc 0 9) :=
    (integrableOn_krivineOuterIntegrand_Ioi 0).mono_set Ioc_subset_Ioi_self
  have hint9 : IntegrableOn krivineOuterIntegrand (Ioi 9) :=
    integrableOn_krivineOuterIntegrand_Ioi 9
  rw [← hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint0 hint9,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have htail_norm : ‖∫ ρ in Ioi (9 : ℝ), krivineOuterIntegrand ρ‖ ≤
      Real.arsinh 1 * Real.exp (-9) := by
    calc
      ‖∫ ρ in Ioi (9 : ℝ), krivineOuterIntegrand ρ‖
          ≤ ∫ ρ in Ioi (9 : ℝ), ‖krivineOuterIntegrand ρ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ρ in Ioi (9 : ℝ), Real.arsinh 1 * Real.exp (-ρ) :=
            setIntegral_mono_on hint9.norm ((integrableOn_exp_neg_Ioi 9).const_mul _)
              measurableSet_Ioi fun ρ _ ↦ norm_krivineOuterIntegrand_le ρ
      _ = Real.arsinh 1 * ∫ ρ in Ioi (9 : ℝ), Real.exp (-ρ) := integral_const_mul _ _
      _ = Real.arsinh 1 * Real.exp (-9) := by rw [integral_exp_neg_Ioi]
  have htail_lb : -(Real.arsinh 1 * Real.exp (-9)) ≤
      ∫ ρ in Ioi (9 : ℝ), krivineOuterIntegrand ρ := by
    rw [Real.norm_eq_abs] at htail_norm; exact (abs_le.mp htail_norm).1
  have htail_num : Real.arsinh 1 * Real.exp (-9) < 109 / 1000000 := by
    rw [arsinh_one_eq_log]
    nlinarith [log_one_add_sqrt_two_lt, exp_neg_nine_bounds.2, Real.exp_pos (-9),
      Real.log_pos (by linarith [sqrt_two_bounds.1] : 1 < 1 + Real.sqrt 2)]
  have htotal : 623415 / 1000000 < (∫ ρ in (0 : ℝ)..9, krivineOuterIntegrand ρ) +
      ∫ ρ in Ioi (9 : ℝ), krivineOuterIntegrand ρ :=
    by linarith [krivineOuterIntegrand_Icc_lower_bound]
  nlinarith [sqrt_two_bounds.1, log_one_add_sqrt_two_lt, Real.sqrt_pos.mpr zero_lt_two]

end Papers.arxiv_2306_00995

end
