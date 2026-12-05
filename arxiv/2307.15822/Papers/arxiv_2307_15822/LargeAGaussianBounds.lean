module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.ThetaDerivatives

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Large-Parameter 1D Gaussian-Sum Value and First-Derivative Estimates

Formalizes the 1D Gaussian-sum theta factors `f1Large` and `f2Large`, error constants `epsLarge`
and `eps2Large`, preliminary exponential decay bounds, and the value, interior first-derivative,
and endpoint first-derivative estimates for `a ≥ 9.6` and `a ≥ 21` from Appendix D.1 of Hardin and
Tenpas, *Universally Optimal Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.f1Large`, `Papers.arxiv_2307_15822.f2Large`,
  `Papers.arxiv_2307_15822.epsLarge`, `Papers.arxiv_2307_15822.eps2Large`.
* `Papers.arxiv_2307_15822.basicvalues`,
  `Papers.arxiv_2307_15822.basicvalues_raw_jacobiTheta3_counterexample`,
  `Papers.arxiv_2307_15822.f2Large_bounds_of_mem_Icc`,
  `Papers.arxiv_2307_15822.f1Large_one_bounds`, `Papers.arxiv_2307_15822.f2Large_one_bounds`,
  `Papers.arxiv_2307_15822.f1Large_neg_one_bounds`,
  `Papers.arxiv_2307_15822.f2Large_neg_one_bounds`,
  `Papers.arxiv_2307_15822.f2Large_half_bounds`,
  `Papers.arxiv_2307_15822.f2Large_neg_half_bounds`.
* `Papers.arxiv_2307_15822.basicderivs`,
  `Papers.arxiv_2307_15822.deriv_f1Large_le_three_term`,
  `Papers.arxiv_2307_15822.basicderivs_lower_num_nonneg`,
  `Papers.arxiv_2307_15822.deriv_f2Large_gt_on_Icc`,
  `Papers.arxiv_2307_15822.deriv_f2Large_half_bounds`,
  `Papers.arxiv_2307_15822.deriv_f2Large_neg_half_bounds`,
  `Papers.arxiv_2307_15822.deriv_f1Large_neg_one_bounds`,
  `Papers.arxiv_2307_15822.deriv_f1Large_one_bounds`,
  `Papers.arxiv_2307_15822.deriv_f1Large_one_bounds_ge_21`.

## Source correspondence

Corresponds to Appendix D.1 of `main.tex` (`arXiv:2307.15822v4`,
`\eqref{basicvaluesapplication}`, `\eqref{thetaderivin[-1/2,1/2]}`, `\eqref{thetaderivpm1}`,
`\eqref{thetaderivpm1>21}`, lines 2431–2646 and 3398).

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Lines 2448–2449 write `\sqrt{a/\pi}` and `\sqrt{3a/\pi}`, and Lemma `\ref{basicvalues}` (lines
  2471–2477) and Lemma `\ref{basicderivs}` / `\eqref{thetaderivpm1}` write `\theta(\pi/a; x)` and
  `\tilde{\theta}'(\pi/a; t_1)` for the Gaussian-sum factors `f1Large a` (`\sqrt{\pi/a}
  \tilde{\theta}(\pi/a; t_1)`) and `f2Large a`; `basicvalues_raw_jacobiTheta3_counterexample`
  shows that unscaled `jacobiTheta3 (\pi / 16) 0` exceeds `2(1 + \epsilon)`.
* Line 2560 prints `\sqrt{3\pi}` in the denominator of `\tilde{f}_2'(\pm 1/2)` where `\sqrt{3}\pi`
  holds (matching lines 2770 and 3064).
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

open Filter Real Set Topology
open scoped ContDiff

/-! ### 1. 1D Gaussian-Sum Theta Factors and Basic Properties -/

/-- Large-`a` first-coordinate Gaussian-sum theta factor:
`f̃₁(t₁) = √(π / a) θ̃(π / a; t₁)`. -/
noncomputable def f1Large (a t₁ : ℝ) : ℝ :=
  Real.sqrt (Real.pi / a) * thetaTilde (Real.pi / a) t₁

/-- Definitional unfolding of `f1Large`. -/
theorem f1Large_def (a t₁ : ℝ) :
    f1Large a t₁ = Real.sqrt (Real.pi / a) * thetaTilde (Real.pi / a) t₁ := rfl

/-- Large-`a` second-coordinate Gaussian-sum theta factor:
`f̃₂(t₂) = √(π / (3a)) θ̃(π / (3a); t₂)`. -/
noncomputable def f2Large (a t₂ : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (3 * a)) * thetaTilde (Real.pi / (3 * a)) t₂

/-- Definitional unfolding of `f2Large`. -/
theorem f2Large_def (a t₂ : ℝ) :
    f2Large a t₂ = Real.sqrt (Real.pi / (3 * a)) * thetaTilde (Real.pi / (3 * a)) t₂ := rfl

/-- `f2Large a` is identically `f1Large (3 * a)`. -/
theorem f2Large_eq_f1Large (a t₂ : ℝ) : f2Large a t₂ = f1Large (3 * a) t₂ := rfl

/-- Functional form of `f2Large a = f1Large (3 * a)`. -/
theorem f2Large_eq_f1Large_fun (a : ℝ) : f2Large a = f1Large (3 * a) := rfl

/-- Small error parameter `ε = 1 / 1000` for `a ≥ 9.6`. -/
noncomputable def epsLarge : ℝ := 1 / 1000

/-- Definitional value `epsLarge = 1 / 1000`. -/
theorem epsLarge_def : epsLarge = 1 / 1000 := rfl

/-- Secondary error parameter `ε₂ = 1 / 100` for `a ≥ 9.6`. -/
noncomputable def eps2Large : ℝ := 1 / 100

/-- Definitional value `eps2Large = 1 / 100`. -/
theorem eps2Large_def : eps2Large = 1 / 100 := rfl

/-- Smoothness (`C^⊤`) of `f1Large a` for `0 < a`. -/
theorem contDiff_f1Large {a : ℝ} (ha : 0 < a) : ContDiff ℝ ⊤ (f1Large a) :=
  contDiff_const.mul (contDiff_thetaTilde (div_pos Real.pi_pos ha))

/-- Smoothness (`C^⊤`) of `f2Large a` for `0 < a`. -/
theorem contDiff_f2Large {a : ℝ} (ha : 0 < a) : ContDiff ℝ ⊤ (f2Large a) :=
  contDiff_f1Large (by positivity)

/-- Derivative of `f1Large a` in terms of `thetaTilde`. -/
theorem deriv_f1Large (a t₁ : ℝ) :
    deriv (f1Large a) t₁ = Real.sqrt (Real.pi / a) * deriv (thetaTilde (Real.pi / a)) t₁ := by
  change deriv (fun s ↦ Real.sqrt (Real.pi / a) * thetaTilde (Real.pi / a) s) t₁ = _
  exact deriv_const_mul_field _

/-- Iterated derivative of `f1Large a` in terms of `thetaTilde`. -/
theorem iteratedDeriv_f1Large (k : ℕ) (a t₁ : ℝ) :
    iteratedDeriv k (f1Large a) t₁ =
      Real.sqrt (Real.pi / a) * iteratedDeriv k (thetaTilde (Real.pi / a)) t₁ := by
  induction k generalizing t₁ with
  | zero => simp [f1Large]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih, deriv_const_mul_field]

/-- Strict positivity of `f1Large a` on `[-1, ∞)` for `0 < a`. -/
theorem f1Large_pos {a : ℝ} (ha : 0 < a) {t₁ : ℝ} (ht₁ : -1 ≤ t₁) : 0 < f1Large a t₁ :=
  mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha))
    (thetaTilde_pos (div_pos Real.pi_pos ha) ht₁)

/-- Strict positivity of `f2Large a` on `[-1, ∞)` for `0 < a`. -/
theorem f2Large_pos {a : ℝ} (ha : 0 < a) {t₂ : ℝ} (ht₂ : -1 ≤ t₂) : 0 < f2Large a t₂ :=
  f1Large_pos (by positivity) ht₂

/-- Strict positivity of every iterated derivative of `f1Large a` on `[-1, 1]` for `0 < a`. -/
theorem iteratedDeriv_f1Large_pos {a : ℝ} (ha : 0 < a) (n : ℕ) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) : 0 < iteratedDeriv n (f1Large a) t₁ := by
  rw [iteratedDeriv_f1Large]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha))
    (iteratedDeriv_thetaTilde_pos (div_pos Real.pi_pos ha) n ht₁)

/-- Strict positivity of `deriv (f1Large a)` on `[-1, 1]` for `0 < a`. -/
theorem deriv_f1Large_pos {a : ℝ} (ha : 0 < a) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < deriv (f1Large a) t₁ := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_f1Large_pos ha 1 ht₁

/-- Product normalization identity `f1Large a t₁ * f2Large a t₂ = (π / (√3 a)) θ̃₁ θ̃₂` for
`0 < a`. -/
theorem f1Large_mul_f2Large_eq {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    f1Large a t₁ * f2Large a t₂ =
      (Real.pi / (Real.sqrt 3 * a)) *
        thetaTilde (Real.pi / a) t₁ * thetaTilde (Real.pi / (3 * a)) t₂ := by
  have hpre : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a)) =
      Real.pi / (Real.sqrt 3 * a) := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / a * (Real.pi / (3 * a)) = (Real.pi / (Real.sqrt 3 * a)) ^ 2 by
        rw [div_pow, mul_pow, hsq3]; ring,
      Real.sqrt_sq (by positivity)]
  calc f1Large a t₁ * f2Large a t₂
      = (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a))) *
          thetaTilde (Real.pi / a) t₁ * thetaTilde (Real.pi / (3 * a)) t₂ := by
        simp only [f1Large, f2Large]; ring
    _ = _ := by rw [hpre]

/-! ### 2. Preliminary Exponential and Geometric Series Bounds -/

private lemma one_add_add_half_sq_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  linarith

private lemma exp_one_gt_27_div_10 : (27 / 10 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

private lemma exp_neg_96_div_10_lt : Real.exp (-(96 / 10 : ℝ)) < 1 / 13500 := by
  have hpos : (13500 : ℝ) < Real.exp (96 / 10) := by
    rw [show (96 / 10 : ℝ) = (9 : ℕ) * (1 : ℝ) + 3 / 5 by norm_num, Real.exp_add,
      Real.exp_nat_mul]
    have h1 : (27 / 10 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
      pow_lt_pow_left₀ exp_one_gt_27_div_10 (by norm_num) (by norm_num)
    have h2 : (89 / 50 : ℝ) ≤ Real.exp (3 / 5) :=
      le_trans (by norm_num) (one_add_add_half_sq_le_exp (x := 3 / 5) (by norm_num))
    calc (13500 : ℝ) < (27 / 10 : ℝ) ^ 9 * (89 / 50) := by norm_num
      _ ≤ (27 / 10 : ℝ) ^ 9 * Real.exp (3 / 5) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ < Real.exp 1 ^ 9 * Real.exp (3 / 5) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  exact hpos

private lemma exp_neg_32_div_5_lt : Real.exp (-(32 / 5 : ℝ)) < 1 / 542 := by
  have hpos : (542 : ℝ) < Real.exp (32 / 5) := by
    rw [show (32 / 5 : ℝ) = (6 : ℕ) * (1 : ℝ) + 2 / 5 by norm_num, Real.exp_add,
      Real.exp_nat_mul]
    have h1 : (27 / 10 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
      pow_lt_pow_left₀ exp_one_gt_27_div_10 (by norm_num) (by norm_num)
    have h2 : (7 / 5 : ℝ) ≤ Real.exp (2 / 5) :=
      le_trans (by norm_num) (Real.add_one_le_exp (2 / 5))
    calc (542 : ℝ) < (27 / 10 : ℝ) ^ 6 * (7 / 5) := by norm_num
      _ ≤ (27 / 10 : ℝ) ^ 6 * Real.exp (2 / 5) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ < Real.exp 1 ^ 6 * Real.exp (2 / 5) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  exact hpos

private lemma summable_exp_neg_mul_succ {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℕ ↦ Real.exp (-r * (n + 1 : ℝ)) := by
  have hlt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-r))).congr
    fun n ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

private lemma tsum_exp_neg_mul_succ {r : ℝ} (hr : 0 < r) :
    (∑' n : ℕ, Real.exp (-r * (n + 1 : ℝ))) = Real.exp (-r) / (1 - Real.exp (-r)) := by
  have hlt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcongr : (fun n : ℕ ↦ Real.exp (-r * (n + 1 : ℝ))) =
      fun n : ℕ ↦ Real.exp (-r) * Real.exp (-r) ^ n := funext fun n ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt, ← div_eq_mul_inv]

/-- Geometric tail bound `2 ∑_{n ≥ 0} e^{-a(n+1)} < ε` for `a ≥ 9.6`. -/
theorem two_mul_tsum_exp_neg_lt_epsLarge {a : ℝ} (ha : 96 / 10 ≤ a) :
    2 * ∑' n : ℕ, Real.exp (-a * (n + 1 : ℝ)) < epsLarge := by
  have ha0 : 0 < a := by linarith
  rw [tsum_exp_neg_mul_succ ha0, epsLarge]
  have hexp : Real.exp (-a) < 1 / 13500 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_96_div_10_lt
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  linarith

/-- Single exponential bound `5 e^{-a} < ε` for `a ≥ 9.6`. -/
theorem five_mul_exp_neg_lt_epsLarge {a : ℝ} (ha : 96 / 10 ≤ a) :
    5 * Real.exp (-a) < epsLarge := by
  have hexp : Real.exp (-a) < 1 / 13500 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_96_div_10_lt
  rw [epsLarge]; linarith

/-- Secondary geometric series bound `4 (1 + ε)² ∑_{n ≥ 0} e^{-2(9.6)(n+1)/3} < ε₂`. -/
theorem four_mul_one_add_epsLarge_sq_mul_tsum_lt_eps2Large :
    4 * (1 + epsLarge) ^ 2 *
      ∑' n : ℕ, Real.exp (-2 * (96 / 10 : ℝ) * (n + 1 : ℝ) / 3) < eps2Large := by
  have hrew : (fun n : ℕ ↦ Real.exp (-2 * (96 / 10 : ℝ) * (n + 1 : ℝ) / 3)) =
      fun n : ℕ ↦ Real.exp (-(32 / 5 : ℝ) * (n + 1 : ℝ)) := funext fun n ↦ by
    congr 1; ring
  rw [hrew, tsum_exp_neg_mul_succ (by norm_num), epsLarge, eps2Large, mul_div_assoc',
    div_lt_iff₀ (by linarith [exp_neg_32_div_5_lt])]
  linarith [exp_neg_32_div_5_lt]

/-- Monotonicity-based bound `b e^{-b} ≤ 1 / 1000` for `b ≥ 9.6`. -/
theorem mul_exp_neg_le_inv_thousand {b : ℝ} (hb : 96 / 10 ≤ b) :
    b * Real.exp (-b) ≤ 1 / 1000 := by
  have h1 : b * Real.exp (-(b - 96 / 10)) ≤ 96 / 10 := by
    have hexp := Real.add_one_le_exp (b - 96 / 10)
    have hpos : 0 < Real.exp (b - 96 / 10) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    nlinarith
  have hsplit : b * Real.exp (-b) =
      (b * Real.exp (-(b - 96 / 10))) * Real.exp (-(96 / 10 : ℝ)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hsplit]
  have hexp96 := exp_neg_96_div_10_lt
  have hpos96 : 0 < Real.exp (-(96 / 10 : ℝ)) := Real.exp_pos _
  nlinarith

/-- Decay bound `b e^{-b} ≤ e^{-2b / 3}` for `b ≥ 9.6`. -/
theorem mul_exp_neg_le_exp_neg_two_thirds {b : ℝ} (hb : 96 / 10 ≤ b) :
    b * Real.exp (-b) ≤ Real.exp (-2 * b / 3) := by
  have hc : b ≤ Real.exp (b / 3) := by
    have h3 : 1 + b / 3 + (b / 3) ^ 2 / 2 + (b / 3) ^ 3 / 6 ≤ Real.exp (b / 3) := by
      have h := Real.sum_le_exp_of_nonneg (x := b / 3) (by linarith) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      linarith
    nlinarith
  calc b * Real.exp (-b) ≤ Real.exp (b / 3) * Real.exp (-b) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = Real.exp (-2 * b / 3) := by rw [← Real.exp_add]; congr 1; ring

/-- Decay bound `b e^{-b} ≤ e^{-b / 2}` for `b ≥ 9.6`. -/
theorem mul_exp_neg_le_exp_neg_half {b : ℝ} (hb : 96 / 10 ≤ b) :
    b * Real.exp (-b) ≤ Real.exp (-b / 2) :=
  le_trans (mul_exp_neg_le_exp_neg_two_thirds hb) (Real.exp_le_exp.mpr (by linarith))

private lemma four_mul_tsum_exp_neg_fourteen_lt_epsLarge :
    4 * ∑' n : ℕ, Real.exp (-14 * (n + 1 : ℝ)) < epsLarge := by
  rw [tsum_exp_neg_mul_succ (by norm_num), epsLarge]
  have h14 : Real.exp (-14 : ℝ) < 1 / 16384 := by
    have hpos : (16384 : ℝ) < Real.exp 14 := by
      rw [show (14 : ℝ) = (14 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      calc (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
        _ < Real.exp 1 ^ 14 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
    exact hpos
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  linarith

/-! ### 3. Gaussian-Sum Series, `basicvalues`, Corollaries, and Counterexample -/

/-- Gaussian-sum series representation of `f1Large a t` on `[-1, 1]` for `0 < a`. -/
theorem f1Large_eq_gaussian_tsum {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    f1Large a t = ∑' n : ℤ, Real.exp (-a * ((n : ℝ) + Real.arccos t / (2 * Real.pi)) ^ 2) := by
  rw [f1Large, thetaTilde_eq_jacobiTheta3_arccos (div_pos Real.pi_pos ha) ht,
    ← tsum_exp_neg_mul_sq_eq_jacobiTheta3 ha]
  exact tsum_congr fun n ↦ by congr 1; ring

private lemma arccos_half_eq : Real.arccos (1 / 2) = Real.pi / 3 := by
  rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three],
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma arccos_neg_half_eq : Real.arccos (-1 / 2) = 2 * Real.pi / 3 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.arccos_neg, arccos_half_eq]; ring

private lemma arccos_div_two_pi_mem_Icc (t : ℝ) :
    Real.arccos t / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  refine ⟨div_nonneg (Real.arccos_nonneg t) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.arccos_le_pi t]

/-- **Workhorse value bounds for `f1Large`** (`a ≥ 9.6`, `t ∈ [-1, 1]`): two-term and one-term
Gaussian-sum lower and upper bounds on `f1Large a t` in terms of `x = arccos t / (2π)`. -/
theorem basicvalues {a : ℝ} (ha : 96 / 10 ≤ a) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    let x := Real.arccos t / (2 * Real.pi)
    Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2) < f1Large a t ∧
      f1Large a t < (1 + epsLarge) * Real.exp (-a * x ^ 2) * (1 + Real.exp (-a * (1 - 2 * x))) ∧
      (1 + epsLarge) * Real.exp (-a * x ^ 2) * (1 + Real.exp (-a * (1 - 2 * x))) ≤
        2 * (1 + epsLarge) * Real.exp (-a * x ^ 2) ∧
      Real.exp (-a * x ^ 2) < f1Large a t ∧
      f1Large a t ≤ Real.exp (-a * x ^ 2) *
        (1 + 2 * ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * x))) := by
  dsimp only
  set x : ℝ := Real.arccos t / (2 * Real.pi)
  have hx : x ∈ Set.Icc (0 : ℝ) (1 / 2) := arccos_div_two_pi_mem_Icc t
  have ha0 : 0 < a := by linarith
  let g : ℤ → ℝ := fun n ↦ Real.exp (-a * ((n : ℝ) + x) ^ 2)
  have hg_sum : Summable g := (summable_exp_neg_mul_sq ha0 x).congr fun n ↦ by
    dsimp only [g]; congr 1; ring
  have hg_pair := hg_sum.nat_add_neg_add_one
  have hf_eq : f1Large a t =
      (g 0 + g (-1)) + ∑' k : ℕ, (g ((k + 1 : ℕ) : ℤ) + g (-(((k + 1 : ℕ) : ℤ) + 1))) := by
    rw [f1Large_eq_gaussian_tsum ha0 ht, ← tsum_nat_add_neg_add_one hg_sum,
      hg_pair.tsum_eq_zero_add]
    simp
  have hg0 : g 0 = Real.exp (-a * x ^ 2) := by simp [g]
  have hg_neg1 : g (-1) = Real.exp (-a * (x - 1) ^ 2) := by
    dsimp only [g]; congr 1; push_cast; ring
  have h1 : Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2) < f1Large a t := by
    rw [hf_eq, hg0, hg_neg1]
    have htail_pos : 0 < ∑' k : ℕ, (g ((k + 1 : ℕ) : ℤ) + g (-(((k + 1 : ℕ) : ℤ) + 1))) := by
      have hshift : Summable fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ) + g (-(((k + 1 : ℕ) : ℤ) + 1)) :=
        (summable_nat_add_iff 1).mpr hg_pair
      exact hshift.tsum_pos (fun _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) 0
        (add_pos (Real.exp_pos _) (Real.exp_pos _))
    linarith
  have h2 : f1Large a t <
      (1 + epsLarge) * Real.exp (-a * x ^ 2) * (1 + Real.exp (-a * (1 - 2 * x))) := by
    have hsum_nat : Summable fun n : ℕ ↦ g n := hg_sum.comp_injective Nat.cast_injective
    have hsum_neg : Summable fun n : ℕ ↦ g (-(n + 1)) :=
      (hg_sum.comp_injective (@Int.negSucc.inj)).congr fun _ ↦ rfl
    have hgeom : Summable fun n : ℕ ↦ Real.exp (-a * (n : ℝ)) := by
      have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).congr fun n ↦ by
        rw [← Real.exp_nat_mul]; congr 1; ring
    have hgeom_eq : (∑' n : ℕ, Real.exp (-a * (n : ℝ))) =
        1 + ∑' n : ℕ, Real.exp (-a * (n + 1 : ℝ)) := by
      rw [hgeom.tsum_eq_zero_add]; simp
    have hpos_le : (∑' n : ℕ, g n) ≤
        Real.exp (-a * x ^ 2) * ∑' n : ℕ, Real.exp (-a * (n : ℝ)) := by
      rw [← tsum_mul_left]
      refine hsum_nat.tsum_le_tsum (fun n ↦ ?_) (hgeom.mul_left _)
      dsimp only [g]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases n with _ | k
        · simp
        · push_cast; nlinarith
      push_cast
      have hq : x ^ 2 + (n : ℝ) ≤ ((n : ℝ) + x) ^ 2 := by
        nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hneg_le : (∑' n : ℕ, g (-(n + 1))) ≤
        Real.exp (-a * (x - 1) ^ 2) * ∑' n : ℕ, Real.exp (-a * (n : ℝ)) := by
      rw [← tsum_mul_left]
      refine hsum_neg.tsum_le_tsum (fun n ↦ ?_) (hgeom.mul_left _)
      dsimp only [g]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases n with _ | k
        · simp
        · push_cast; nlinarith
      push_cast
      have hq : (x - 1) ^ 2 + (n : ℝ) ≤ (-((n : ℝ) + 1) + x) ^ 2 := by
        nlinarith [hx.2, Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hfactor : Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2) =
        Real.exp (-a * x ^ 2) * (1 + Real.exp (-a * (1 - 2 * x))) := by
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    have htsum_lt : (∑' n : ℕ, Real.exp (-a * (n : ℝ))) < 1 + epsLarge := by
      rw [hgeom_eq]
      have h2t := two_mul_tsum_exp_neg_lt_epsLarge ha
      have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-a * (n + 1 : ℝ)) :=
        tsum_nonneg fun _ ↦ (Real.exp_pos _).le
      linarith
    rw [f1Large_eq_gaussian_tsum ha0 ht, show (∑' n : ℤ, Real.exp (-a * ((n : ℝ) + x) ^ 2)) =
      ∑' n : ℤ, g n from rfl, tsum_of_nat_of_neg_add_one hsum_nat hsum_neg]
    calc (∑' n : ℕ, g n) + ∑' n : ℕ, g (-(n + 1))
        ≤ (Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2)) *
            ∑' n : ℕ, Real.exp (-a * (n : ℝ)) := by linarith
      _ < (Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2)) * (1 + epsLarge) :=
          mul_lt_mul_of_pos_left htsum_lt (add_pos (Real.exp_pos _) (Real.exp_pos _))
      _ = (1 + epsLarge) * Real.exp (-a * x ^ 2) * (1 + Real.exp (-a * (1 - 2 * x))) := by
          rw [hfactor]; ring
  have h3 : (1 + epsLarge) * Real.exp (-a * x ^ 2) * (1 + Real.exp (-a * (1 - 2 * x))) ≤
      2 * (1 + epsLarge) * Real.exp (-a * x ^ 2) := by
    have hexp1 : Real.exp (-a * (1 - 2 * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hx.2])
    have hpos : 0 < (1 + epsLarge) * Real.exp (-a * x ^ 2) := by
      rw [epsLarge]; positivity
    nlinarith
  have h4 : Real.exp (-a * x ^ 2) < f1Large a t :=
    lt_trans (lt_add_of_pos_right _ (Real.exp_pos _)) h1
  have h5 : f1Large a t ≤ Real.exp (-a * x ^ 2) *
      (1 + 2 * ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * x))) := by
    have hsum_neg_only : Summable fun n : ℕ ↦ g (-(n : ℤ)) :=
      hg_sum.comp_injective (neg_injective.comp Nat.cast_injective)
    have hsum_neg_succ : Summable fun n : ℕ ↦ g (-(((n + 1 : ℕ) : ℤ))) :=
      (summable_nat_add_iff 1 (f := fun n : ℕ ↦ g (-(n : ℤ)))).mpr hsum_neg_only
    have hsum_bound : Summable fun n : ℕ ↦
        Real.exp (-a * x ^ 2) * Real.exp (-a * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * x)) := by
      refine hsum_neg_succ.congr fun n ↦ ?_
      dsimp only [g]; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hsum_rhs : Summable fun n : ℕ ↦
        Real.exp (-a * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * x)) := by
      refine (hsum_bound.mul_left (Real.exp (a * x ^ 2))).congr fun n ↦ ?_
      rw [← mul_assoc, ← Real.exp_add, show a * x ^ 2 + -a * x ^ 2 = 0 by ring,
        Real.exp_zero, one_mul]
    have hg_split : f1Large a t =
        g 0 + ∑' k : ℕ, (g ((k + 1 : ℕ) : ℤ) + g (-((k + 1 : ℕ) : ℤ))) := by
      have hpair_sym := hg_sum.nat_add_neg
      have heq_sym := tsum_nat_add_neg hg_sum
      rw [hpair_sym.tsum_eq_zero_add] at heq_sym
      simp only [Nat.cast_zero, neg_zero] at heq_sym
      rw [f1Large_eq_gaussian_tsum ha0 ht]
      change (∑' n : ℤ, g n) = _
      linarith
    have hpair_le : (∑' k : ℕ, (g ((k + 1 : ℕ) : ℤ) + g (-((k + 1 : ℕ) : ℤ)))) ≤
        ∑' k : ℕ, 2 * Real.exp (-a * x ^ 2) *
          Real.exp (-a * ((k + 1 : ℝ) ^ 2 - 2 * (k + 1 : ℝ) * x)) := by
      refine ((summable_nat_add_iff 1).mpr hg_sum.nat_add_neg).tsum_le_tsum (fun k ↦ ?_)
        ((hsum_rhs.mul_left (2 * Real.exp (-a * x ^ 2))).congr fun _ ↦ by ring)
      have hk1 : g ((k + 1 : ℕ) : ℤ) ≤
          Real.exp (-a * x ^ 2) * Real.exp (-a * ((k + 1 : ℝ) ^ 2 - 2 * (k + 1 : ℝ) * x)) := by
        dsimp only [g]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        push_cast
        have hq : x ^ 2 + ((k : ℝ) + 1) ^ 2 - 2 * ((k : ℝ) + 1) * x ≤
            ((k : ℝ) + 1 + x) ^ 2 := by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hk2 : g (-((k + 1 : ℕ) : ℤ)) =
          Real.exp (-a * x ^ 2) * Real.exp (-a * ((k + 1 : ℝ) ^ 2 - 2 * (k + 1 : ℝ) * x)) := by
        dsimp only [g]; rw [← Real.exp_add]; congr 1; push_cast; ring
      linarith
    rw [tsum_mul_left] at hpair_le
    rw [hg_split, hg0]
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Value bounds on `f2Large a t₂` for `a ≥ 9.6` and `t₂ ∈ [-1/2, 1]`:
`e^{-3a u²} < f2Large a t₂ < (1 + ε) e^{-3a u²}` where `u = arccos t₂ / (2π)`. -/
theorem f2Large_bounds_of_mem_Icc {a : ℝ} (ha : 96 / 10 ≤ a) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 / 2 : ℝ) 1) :
    let u := Real.arccos t₂ / (2 * Real.pi)
    Real.exp (-3 * a * u ^ 2) < f2Large a t₂ ∧
      f2Large a t₂ < (1 + epsLarge) * Real.exp (-3 * a * u ^ 2) := by
  dsimp only
  have ht₂' : t₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₂.1], ht₂.2⟩
  have h3a : 96 / 10 ≤ 3 * a := by linarith
  have hbv := basicvalues h3a ht₂'
  dsimp only at hbv
  set u : ℝ := Real.arccos t₂ / (2 * Real.pi)
  have hu_le : u ≤ 1 / 3 := by
    have harc : Real.arccos t₂ ≤ 2 * Real.pi / 3 := by
      calc Real.arccos t₂ ≤ Real.arccos (-1 / 2) :=
            Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩ ht₂' ht₂.1
        _ = 2 * Real.pi / 3 := arccos_neg_half_eq
    dsimp only [u]; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨by rw [show -3 * a * u ^ 2 = -(3 * a) * u ^ 2 by ring]; exact hbv.2.2.2.1, ?_⟩
  have hexp_le : ∀ n : ℕ,
      -(3 * a) * (((n : ℝ) + 1) ^ 2 - 2 * ((n : ℝ) + 1) * u) ≤ -a * ((n : ℝ) + 1) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hq : (n : ℝ) + 1 ≤ 3 * (((n : ℝ) + 1) ^ 2 - 2 * ((n : ℝ) + 1) * u) := by
      nlinarith
    nlinarith
  have htail_le : 2 * (∑' n : ℕ, Real.exp (-(3 * a) * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * u))) ≤
      2 * ∑' n : ℕ, Real.exp (-a * (n + 1 : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hs1 : Summable fun n : ℕ ↦
        Real.exp (-(3 * a) * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * u)) :=
      (summable_exp_neg_mul_succ (by linarith : 0 < a)).of_nonneg_of_le
        (fun _ ↦ (Real.exp_pos _).le) fun n ↦ Real.exp_le_exp.mpr (hexp_le n)
    exact hs1.tsum_le_tsum (fun n ↦ Real.exp_le_exp.mpr (hexp_le n))
      (summable_exp_neg_mul_succ (by linarith))
  have hlt := lt_of_le_of_lt htail_le (two_mul_tsum_exp_neg_lt_epsLarge ha)
  calc f2Large a t₂ = f1Large (3 * a) t₂ := rfl
    _ ≤ Real.exp (-(3 * a) * u ^ 2) *
          (1 + 2 * ∑' n : ℕ, Real.exp (-(3 * a) * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * u))) :=
        hbv.2.2.2.2
    _ < Real.exp (-(3 * a) * u ^ 2) * (1 + epsLarge) :=
        mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
    _ = (1 + epsLarge) * Real.exp (-3 * a * u ^ 2) := by
        rw [show -(3 * a) * u ^ 2 = -3 * a * u ^ 2 by ring]; ring

/-- Value bounds `1 < f1Large a 1 < 1 + ε` for `a ≥ 9.6`. -/
theorem f1Large_one_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    1 < f1Large a 1 ∧ f1Large a 1 < 1 + epsLarge := by
  have hbv := basicvalues ha (t := 1) ⟨by norm_num, le_rfl⟩
  dsimp only at hbv
  rw [Real.arccos_one, zero_div, zero_pow two_ne_zero, mul_zero, Real.exp_zero] at hbv
  refine ⟨hbv.2.2.2.1, ?_⟩
  have hexp_le : ∀ n : ℕ,
      -a * (((n : ℝ) + 1) ^ 2 - 2 * ((n : ℝ) + 1) * 0) ≤ -a * ((n : ℝ) + 1) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have htail_le : 2 * (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * 0))) ≤
      2 * ∑' n : ℕ, Real.exp (-a * (n + 1 : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hs1 : Summable fun n : ℕ ↦
        Real.exp (-a * ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ) * 0)) :=
      (summable_exp_neg_mul_succ (by linarith)).of_nonneg_of_le
        (fun _ ↦ (Real.exp_pos _).le) fun n ↦ Real.exp_le_exp.mpr (hexp_le n)
    exact hs1.tsum_le_tsum (fun n ↦ Real.exp_le_exp.mpr (hexp_le n))
      (summable_exp_neg_mul_succ (by linarith))
  linarith [hbv.2.2.2.2, two_mul_tsum_exp_neg_lt_epsLarge ha]

/-- Value bounds `1 < f2Large a 1 < 1 + ε` for `a ≥ 9.6`. -/
theorem f2Large_one_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    1 < f2Large a 1 ∧ f2Large a 1 < 1 + epsLarge :=
  f1Large_one_bounds (by linarith)

/-- Value bounds `2 e^{-a/4} < f1Large a (-1) < 2 (1 + ε) e^{-a/4}` for `a ≥ 9.6`. -/
theorem f1Large_neg_one_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    2 * Real.exp (-a / 4) < f1Large a (-1) ∧
      f1Large a (-1) < 2 * (1 + epsLarge) * Real.exp (-a / 4) := by
  have hbv := basicvalues ha (t := -1) ⟨le_rfl, by norm_num⟩
  dsimp only at hbv
  have hx : Real.arccos (-1) / (2 * Real.pi) = 1 / 2 := by
    rw [Real.arccos_neg_one]; field_simp [Real.pi_ne_zero]
  rw [hx, show -a * (1 / 2 : ℝ) ^ 2 = -a / 4 by ring,
    show -a * ((1 / 2 : ℝ) - 1) ^ 2 = -a / 4 by ring] at hbv
  exact ⟨by linarith [hbv.1], lt_of_lt_of_le hbv.2.1 hbv.2.2.1⟩

/-- Value bounds `2 e^{-3a/4} < f2Large a (-1) < 2 (1 + ε) e^{-3a/4}` for `a ≥ 9.6`. -/
theorem f2Large_neg_one_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    2 * Real.exp (-3 * a / 4) < f2Large a (-1) ∧
      f2Large a (-1) < 2 * (1 + epsLarge) * Real.exp (-3 * a / 4) := by
  simpa only [f2Large_eq_f1Large, neg_mul] using f1Large_neg_one_bounds (a := 3 * a) (by linarith)

/-- Specialization of `f2Large_bounds_of_mem_Icc` at `t₂ = 1 / 2`:
`e^{-a/12} < f2Large a (1/2) < (1 + ε) e^{-a/12}` for `a ≥ 9.6`. -/
theorem f2Large_half_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    Real.exp (-a / 12) < f2Large a (1 / 2) ∧
      f2Large a (1 / 2) < (1 + epsLarge) * Real.exp (-a / 12) := by
  have h := f2Large_bounds_of_mem_Icc ha (t₂ := 1 / 2) ⟨by norm_num, by norm_num⟩
  dsimp only at h
  have hu : Real.arccos (1 / 2) / (2 * Real.pi) = 1 / 6 := by
    rw [arccos_half_eq]; field_simp [Real.pi_ne_zero]; ring
  rwa [hu, show -3 * a * (1 / 6 : ℝ) ^ 2 = -a / 12 by ring] at h

/-- Specialization of `f2Large_bounds_of_mem_Icc` at `t₂ = -1 / 2`:
`e^{-a/3} < f2Large a (-1/2) < (1 + ε) e^{-a/3}` for `a ≥ 9.6`. -/
theorem f2Large_neg_half_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    Real.exp (-a / 3) < f2Large a (-1 / 2) ∧
      f2Large a (-1 / 2) < (1 + epsLarge) * Real.exp (-a / 3) := by
  have h := f2Large_bounds_of_mem_Icc ha (t₂ := -1 / 2) ⟨le_rfl, by norm_num⟩
  dsimp only at h
  have hu : Real.arccos (-1 / 2) / (2 * Real.pi) = 1 / 3 := by
    rw [arccos_neg_half_eq]; field_simp [Real.pi_ne_zero]
  rwa [hu, show -3 * a * (1 / 3 : ℝ) ^ 2 = -a / 3 by ring] at h

/-- **Errata counterexample on unscaled `jacobiTheta3`**: at `a = 16 ≥ 9.6` and `x = 0 ∈ [0, 1/2]`,
unscaled `jacobiTheta3 (π / 16) 0` strictly exceeds `2 (1 + ε) e^{-16 · 0²}`, confirming that the
Gaussian-sum upper bound applies to `f1Large a t = √(π / a) θ(π / a; x)` rather than raw `θ`. -/
theorem basicvalues_raw_jacobiTheta3_counterexample :
    (96 / 10 : ℝ) ≤ 16 ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      2 * (1 + epsLarge) * Real.exp (-16 * (0 : ℝ) ^ 2) < jacobiTheta3 (Real.pi / 16) 0 := by
  refine ⟨by norm_num, ⟨le_rfl, by norm_num⟩, ?_⟩
  have hc : 0 < Real.pi / 16 := div_pos Real.pi_pos (by norm_num)
  rw [jacobiTheta3_eq_gaussian_sum hc 0]
  have hsum : Summable fun k : ℤ ↦ Real.exp (-Real.pi * ((k : ℝ) + 0) ^ 2 / (Real.pi / 16)) :=
    (summable_exp_neg_mul_sq (a := 16) (by norm_num) 0).congr fun k ↦ by
      congr 1; field_simp [Real.pi_ne_zero]; ring
  have htsum_ge : 1 ≤ ∑' k : ℤ, Real.exp (-Real.pi * ((k : ℝ) + 0) ^ 2 / (Real.pi / 16)) := by
    have h0 : (1 : ℝ) =
        (fun k : ℤ ↦ Real.exp (-Real.pi * ((k : ℝ) + 0) ^ 2 / (Real.pi / 16))) 0 := by simp
    rw [h0]
    exact hsum.le_tsum 0 fun k _ ↦ (Real.exp_pos _).le
  have hsqrt_lt : Real.sqrt (Real.pi / 16) < 9 / 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 20)]
    refine Real.sqrt_lt_sqrt hc.le ?_
    linarith [Real.pi_lt_d2]
  have hinv_gt : (20 / 9 : ℝ) < (Real.sqrt (Real.pi / 16))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr hc)]
    exact lt_of_lt_of_eq hsqrt_lt (by norm_num)
  rw [epsLarge, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
  nlinarith [Real.sqrt_pos.mpr hc]

/-! ### 4. First-Derivative Gaussian-Sum Estimates (`basicderivs` & Endpoints) -/

private lemma summable_gauss_moment_int {a : ℝ} (ha : 0 < a) (x : ℝ) (k : ℕ) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-a * ((n : ℝ) + x) ^ 2) := by
  have hs : Real.sqrt (1 / (2 * a)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine (Real.summable_pow_mul_exp_neg_sub_sq k (-x) hs).congr fun n ↦ ?_
  rw [sub_neg_eq_add, Real.sq_sqrt (by positivity)]
  congr 2; field_simp [ha.ne']

private lemma summable_gauss_shifted_moments {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (Summable fun n : ℤ ↦ ((n : ℝ) + x) * Real.exp (-a * ((n : ℝ) + x) ^ 2)) ∧
      Summable fun n : ℤ ↦ ((n : ℝ) + x) ^ 2 * Real.exp (-a * ((n : ℝ) + x) ^ 2) := by
  have h0 := summable_gauss_moment_int ha x 0
  have h1 := summable_gauss_moment_int ha x 1
  have h2 := summable_gauss_moment_int ha x 2
  refine ⟨(h1.add (h0.mul_left x)).congr fun n ↦ by rw [pow_one, pow_zero, one_mul]; ring, ?_⟩
  exact ((h2.add (h1.mul_left (2 * x))).add (h0.mul_left (x ^ 2))).congr fun n ↦ by
    rw [pow_one, pow_zero, one_mul]; ring

/-- Gaussian-sum series representation of `deriv (f1Large a) t₁` on `(-1, 1)` for `0 < a`. -/
theorem deriv_f1Large_eq_gaussian_tsum {a : ℝ} (ha : 0 < a) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    let x := Real.arccos t₁ / (2 * Real.pi)
    deriv (f1Large a) t₁ =
      a * (∑' n : ℤ, ((n : ℝ) + x) * Real.exp (-a * ((n : ℝ) + x) ^ 2)) /
        (Real.pi * Real.sin (2 * Real.pi * x)) := by
  dsimp only
  set x : ℝ := Real.arccos t₁ / (2 * Real.pi)
  have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have h2pix : 2 * Real.pi * x = Real.arccos t₁ := by
    dsimp only [x]; field_simp [Real.pi_ne_zero]
  rw [deriv_f1Large, deriv_thetaTilde_eq_gaussian_sum hc ht₁, h2pix]
  have hexp :
      (∑' n : ℤ, ((n : ℝ) + x) * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / (Real.pi / a))) =
        ∑' n : ℤ, ((n : ℝ) + x) * Real.exp (-a * ((n : ℝ) + x) ^ 2) :=
    tsum_congr fun n ↦ by congr 2; field_simp [Real.pi_ne_zero, ha.ne']
  rw [hexp]
  have hsqrt_ne : Real.sqrt (Real.pi / a) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp [Real.pi_ne_zero, ha.ne', hsqrt_ne]

private lemma arccos_div_two_pi_mem_Ioo {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.arccos t₁ / (2 * Real.pi) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨div_pos ?_ (by positivity), ?_⟩
  · rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨ht₁.1.le, ht₁.2.le⟩ ⟨by norm_num, le_rfl⟩ ht₁.2
  · rw [div_lt_iff₀ (by positivity)]
    have hlt : Real.arccos t₁ < Real.arccos (-1) :=
      Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨ht₁.1.le, ht₁.2.le⟩ ht₁.1
    rw [Real.arccos_neg_one] at hlt
    linarith

private lemma sin_two_pi_arccos_pos {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < Real.sin (2 * Real.pi * (Real.arccos t₁ / (2 * Real.pi))) := by
  rw [mul_div_cancel₀ _ (by positivity), Real.sin_arccos]
  exact Real.sqrt_pos.mpr (by nlinarith [ht₁.1, ht₁.2])

private lemma gauss_deriv_pair_lower_real {a x m : ℝ} (ha : 96 / 10 ≤ a)
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hm : 1 ≤ m) :
    0 ≤ (m + x) * Real.exp (-a * (m + x) ^ 2) +
      (-(m + 1) + x) * Real.exp (-a * (-(m + 1) + x) ^ 2) := by
  have hexp : 1 + a * (1 - 2 * x) * (2 * m + 1) ≤ Real.exp (a * (1 - 2 * x) * (2 * m + 1)) := by
    linarith [Real.add_one_le_exp (a * (1 - 2 * x) * (2 * m + 1))]
  have hlin : m + 1 - x ≤ (m + x) * (1 + a * (1 - 2 * x) * (2 * m + 1)) := by
    have hamx : 96 / 10 ≤ a * (m + x) := by
      have hmx : 1 ≤ m + x := by linarith [hx.1]
      nlinarith
    have h2m : 3 ≤ 2 * m + 1 := by linarith
    have h1 : 1 ≤ a * (m + x) * (2 * m + 1) := by nlinarith
    have h2 : 0 ≤ (1 - 2 * x) * (a * (m + x) * (2 * m + 1) - 1) :=
      mul_nonneg (by linarith [hx.2]) (by linarith)
    linarith
  have hmul : m + 1 - x ≤ (m + x) * Real.exp (a * (1 - 2 * x) * (2 * m + 1)) :=
    le_trans hlin (mul_le_mul_of_nonneg_left hexp (by linarith [hx.1]))
  have hle : (m + 1 - x) * Real.exp (-a * (m + 1 - x) ^ 2) ≤
      (m + x) * Real.exp (-a * (m + x) ^ 2) :=
    calc (m + 1 - x) * Real.exp (-a * (m + 1 - x) ^ 2)
        ≤ (m + x) * Real.exp (a * (1 - 2 * x) * (2 * m + 1)) *
            Real.exp (-a * (m + 1 - x) ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (m + x) * Real.exp (-a * (m + x) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrew : (-(m + 1) + x) * Real.exp (-a * (-(m + 1) + x) ^ 2) =
      -(m + 1 - x) * Real.exp (-a * (m + 1 - x) ^ 2) := by
    have he : Real.exp (-a * (-(m + 1) + x) ^ 2) = Real.exp (-a * (m + 1 - x) ^ 2) := by
      congr 1; ring
    rw [he]; ring
  linarith

private lemma gauss_deriv_pair_upper_real {a x m : ℝ} (ha : 96 / 10 ≤ a)
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hm : 1 ≤ m) :
    (m + x) * Real.exp (-a * (m + x) ^ 2) +
      (-m + x) * Real.exp (-a * (-m + x) ^ 2) ≤ 0 := by
  have hexp : 1 + 4 * a * m * x ≤ Real.exp (4 * a * m * x) := by
    linarith [Real.add_one_le_exp (4 * a * m * x)]
  have hlin : m + x ≤ (m - x) * (1 + 4 * a * m * x) := by
    have ham : 96 / 10 ≤ a * m := by nlinarith
    have hmx : 1 / 2 ≤ m - x := by linarith [hx.2]
    have h1 : 1 ≤ 2 * a * m * (m - x) := by nlinarith
    have h2 : 0 ≤ 2 * x * (2 * a * m * (m - x) - 1) :=
      mul_nonneg (by linarith [hx.1]) (by linarith)
    linarith
  have hmul : m + x ≤ (m - x) * Real.exp (4 * a * m * x) :=
    le_trans hlin (mul_le_mul_of_nonneg_left hexp (by linarith [hx.2]))
  have hle : (m + x) * Real.exp (-a * (m + x) ^ 2) ≤
      (m - x) * Real.exp (-a * (m - x) ^ 2) :=
    calc (m + x) * Real.exp (-a * (m + x) ^ 2)
        ≤ (m - x) * Real.exp (4 * a * m * x) * Real.exp (-a * (m + x) ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (m - x) * Real.exp (-a * (m - x) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrew : (-m + x) * Real.exp (-a * (-m + x) ^ 2) =
      -(m - x) * Real.exp (-a * (m - x) ^ 2) := by
    have he : Real.exp (-a * (-m + x) ^ 2) = Real.exp (-a * (m - x) ^ 2) := by
      congr 1; ring
    rw [he]; ring
  linarith

/-- **Workhorse first-derivative bounds for `f1Large`** (`a ≥ 9.6`, `t₁ ∈ (-1, 1)`): two-term
Gaussian-sum lower bound and one-term Gaussian-sum upper bound on `deriv (f1Large a) t₁`. -/
theorem basicderivs {a : ℝ} (ha : 96 / 10 ≤ a) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    let x := Real.arccos t₁ / (2 * Real.pi)
    a * Real.exp (-a * x ^ 2) * (x - (1 - x) * Real.exp (-a * (1 - 2 * x))) /
        (Real.pi * Real.sin (2 * Real.pi * x)) ≤ deriv (f1Large a) t₁ ∧
      deriv (f1Large a) t₁ ≤
        a * x * Real.exp (-a * x ^ 2) / (Real.pi * Real.sin (2 * Real.pi * x)) := by
  dsimp only
  set x : ℝ := Real.arccos t₁ / (2 * Real.pi)
  have hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := arccos_div_two_pi_mem_Ioo ht₁
  have ha0 : 0 < a := by linarith
  have hden_pos : 0 < Real.pi * Real.sin (2 * Real.pi * x) :=
    mul_pos Real.pi_pos (sin_two_pi_arccos_pos ht₁)
  let s : ℤ → ℝ := fun n ↦ ((n : ℝ) + x) * Real.exp (-a * ((n : ℝ) + x) ^ 2)
  have hs_sum : Summable s := (summable_gauss_shifted_moments ha0 x).1
  rw [deriv_f1Large_eq_gaussian_tsum ha0 ht₁]
  change _ ≤ a * (∑' n : ℤ, s n) / (Real.pi * Real.sin (2 * Real.pi * x)) ∧
    a * (∑' n : ℤ, s n) / (Real.pi * Real.sin (2 * Real.pi * x)) ≤ _
  refine ⟨?_, ?_⟩
  · have hpair := hs_sum.nat_add_neg_add_one
    have hsplit : (∑' n : ℤ, s n) =
        (s 0 + s (-1)) + ∑' k : ℕ, (s ((k + 1 : ℕ) : ℤ) + s (-(((k + 1 : ℕ) : ℤ) + 1))) := by
      rw [← tsum_nat_add_neg_add_one hs_sum, hpair.tsum_eq_zero_add]; simp
    have htail_nn : 0 ≤ ∑' k : ℕ, (s ((k + 1 : ℕ) : ℤ) + s (-(((k + 1 : ℕ) : ℤ) + 1))) :=
      tsum_nonneg fun k ↦ by
        dsimp only [s]; push_cast
        exact gauss_deriv_pair_lower_real ha hx (m := (k : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hs0 : s 0 = x * Real.exp (-a * x ^ 2) := by simp [s]
    have hs_neg1 : s (-1) = -(1 - x) * Real.exp (-a * x ^ 2) * Real.exp (-a * (1 - 2 * x)) := by
      dsimp only [s]; push_cast
      rw [mul_assoc, ← Real.exp_add]
      have he : Real.exp (-a * (-1 + x) ^ 2) = Real.exp (-a * x ^ 2 + -a * (1 - 2 * x)) := by
        congr 1; ring
      rw [he]; ring
    have hs01 : s 0 + s (-1) =
        Real.exp (-a * x ^ 2) * (x - (1 - x) * Real.exp (-a * (1 - 2 * x))) := by
      rw [hs0, hs_neg1]; ring
    exact div_le_div_of_nonneg_right
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le) hden_pos.le
  · have hpair := hs_sum.nat_add_neg
    have hsplit : (∑' n : ℤ, s n) =
        s 0 + ∑' k : ℕ, (s ((k + 1 : ℕ) : ℤ) + s (-((k + 1 : ℕ) : ℤ))) := by
      have heq := tsum_nat_add_neg hs_sum
      rw [hpair.tsum_eq_zero_add] at heq
      simp only [Nat.cast_zero, neg_zero] at heq
      linarith
    have htail_np : (∑' k : ℕ, (s ((k + 1 : ℕ) : ℤ) + s (-((k + 1 : ℕ) : ℤ)))) ≤ 0 :=
      tsum_nonpos fun k ↦ by
        dsimp only [s]; push_cast
        exact gauss_deriv_pair_upper_real ha hx (m := (k : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hs0 : s 0 = x * Real.exp (-a * x ^ 2) := by simp [s]
    exact div_le_div_of_nonneg_right
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le) hden_pos.le

/-- **Refined three-term upper bound on `deriv (f1Large a) t₁`** (`a ≥ 9.6`, `t₁ ∈ (-1, 1)`),
retaining the `n = 0, -1, 1` Gaussian summands. -/
theorem deriv_f1Large_le_three_term {a : ℝ} (ha : 96 / 10 ≤ a) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    let x := Real.arccos t₁ / (2 * Real.pi)
    deriv (f1Large a) t₁ ≤
      a * Real.exp (-a * x ^ 2) *
        (x - (1 - x) * Real.exp (-a * (1 - 2 * x)) + (x + 1) * Real.exp (-a * (1 + 2 * x))) /
          (Real.pi * Real.sin (2 * Real.pi * x)) := by
  dsimp only
  set x : ℝ := Real.arccos t₁ / (2 * Real.pi)
  have hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := arccos_div_two_pi_mem_Ioo ht₁
  have ha0 : 0 < a := by linarith
  have hden_pos : 0 < Real.pi * Real.sin (2 * Real.pi * x) :=
    mul_pos Real.pi_pos (sin_two_pi_arccos_pos ht₁)
  let s : ℤ → ℝ := fun n ↦ ((n : ℝ) + x) * Real.exp (-a * ((n : ℝ) + x) ^ 2)
  have hs_sum : Summable s := (summable_gauss_shifted_moments ha0 x).1
  have hpair := hs_sum.nat_add_neg
  have hpair1 : Summable fun k : ℕ ↦ s ((k + 1 : ℕ) : ℤ) + s (-((k + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr hpair
  have hsplit : (∑' n : ℤ, s n) =
      s 0 + (s 1 + s (-1)) +
        ∑' k : ℕ, (s ((k + 2 : ℕ) : ℤ) + s (-((k + 2 : ℕ) : ℤ))) := by
    have heq := tsum_nat_add_neg hs_sum
    rw [hpair.tsum_eq_zero_add] at heq
    simp only [Nat.cast_zero, neg_zero] at heq
    have hpeel := hpair1.tsum_eq_zero_add
    simp only [zero_add, Nat.cast_one] at hpeel
    linarith
  have htail_np : (∑' k : ℕ, (s ((k + 2 : ℕ) : ℤ) + s (-((k + 2 : ℕ) : ℤ)))) ≤ 0 :=
    tsum_nonpos fun k ↦ by
      dsimp only [s]; push_cast
      exact gauss_deriv_pair_upper_real ha hx (m := (k : ℝ) + 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hs0 : s 0 = x * Real.exp (-a * x ^ 2) := by simp [s]
  have hs1 : s 1 = (x + 1) * Real.exp (-a * x ^ 2) * Real.exp (-a * (1 + 2 * x)) := by
    dsimp only [s]; push_cast
    rw [mul_assoc, ← Real.exp_add]
    have he : Real.exp (-a * (1 + x) ^ 2) = Real.exp (-a * x ^ 2 + -a * (1 + 2 * x)) := by
      congr 1; ring
    rw [he]; ring
  have hs_neg1 : s (-1) = -(1 - x) * Real.exp (-a * x ^ 2) * Real.exp (-a * (1 - 2 * x)) := by
    dsimp only [s]; push_cast
    rw [mul_assoc, ← Real.exp_add]
    have he : Real.exp (-a * (-1 + x) ^ 2) = Real.exp (-a * x ^ 2 + -a * (1 - 2 * x)) := by
      congr 1; ring
    rw [he]; ring
  have h3term : s 0 + (s 1 + s (-1)) = Real.exp (-a * x ^ 2) *
      (x - (1 - x) * Real.exp (-a * (1 - 2 * x)) + (x + 1) * Real.exp (-a * (1 + 2 * x))) := by
    rw [hs0, hs1, hs_neg1]; ring
  rw [deriv_f1Large_eq_gaussian_tsum ha0 ht₁]
  change a * (∑' n : ℤ, s n) / (Real.pi * Real.sin (2 * Real.pi * x)) ≤ _
  exact div_le_div_of_nonneg_right
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le) hden_pos.le

/-- Nonnegativity of `x - (1 - x) e^{-a(1 - 2x)}` for `a ≥ 9.6` and `x ∈ [1/4, 1/2]`. -/
theorem basicderivs_lower_num_nonneg {a : ℝ} (ha : 96 / 10 ≤ a) {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    0 ≤ x - (1 - x) * Real.exp (-a * (1 - 2 * x)) := by
  have hexp : 1 + a * (1 - 2 * x) ≤ Real.exp (a * (1 - 2 * x)) := by
    linarith [Real.add_one_le_exp (a * (1 - 2 * x))]
  have hlin : 1 - x ≤ x * (1 + a * (1 - 2 * x)) := by
    have hprod : 0 ≤ (1 - 2 * x) * (a * x - 1) :=
      mul_nonneg (by linarith [hx.2]) (by nlinarith [hx.1])
    linarith
  have hmul : 1 - x ≤ x * Real.exp (a * (1 - 2 * x)) :=
    le_trans hlin (mul_le_mul_of_nonneg_left hexp (by linarith [hx.1]))
  have hle : (1 - x) * Real.exp (-a * (1 - 2 * x)) ≤ x :=
    calc (1 - x) * Real.exp (-a * (1 - 2 * x))
        ≤ x * Real.exp (a * (1 - 2 * x)) * Real.exp (-a * (1 - 2 * x)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = x := by
          rw [mul_assoc, ← Real.exp_add, show a * (1 - 2 * x) + -a * (1 - 2 * x) = 0 by ring,
            Real.exp_zero, mul_one]
  linarith

/-- Lower and upper bounds on `deriv (f2Large a) t₂` for `a ≥ 9.6` and `t₂ ∈ [-1/2, 1/2]` in terms
of `u = arccos t₂ / (2π)`. -/
theorem deriv_f2Large_gt_on_Icc {a : ℝ} (ha : 96 / 10 ≤ a) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    let u := Real.arccos t₂ / (2 * Real.pi)
    3 * a * u * Real.exp (-3 * a * u ^ 2) * (1 - epsLarge) /
        (Real.pi * Real.sin (2 * Real.pi * u)) < deriv (f2Large a) t₂ ∧
      deriv (f2Large a) t₂ ≤
        3 * a * u * Real.exp (-3 * a * u ^ 2) / (Real.pi * Real.sin (2 * Real.pi * u)) := by
  dsimp only
  have ht₂_oo : t₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have h3a : 96 / 10 ≤ 3 * a := by linarith
  have hbd := basicderivs h3a ht₂_oo
  dsimp only at hbd
  set u : ℝ := Real.arccos t₂ / (2 * Real.pi)
  have hu_ge : 1 / 6 ≤ u := by
    have harc : Real.pi / 3 ≤ Real.arccos t₂ := by
      calc Real.pi / 3 = Real.arccos (1 / 2) := arccos_half_eq.symm
        _ ≤ Real.arccos t₂ :=
          Real.strictAntiOn_arccos.antitoneOn ⟨ht₂_oo.1.le, ht₂_oo.2.le⟩
            ⟨by norm_num, by norm_num⟩ ht₂.2
    dsimp only [u]; rw [le_div_iff₀ (by positivity)]; linarith
  have hu_le : u ≤ 1 / 3 := by
    have harc : Real.arccos t₂ ≤ 2 * Real.pi / 3 := by
      calc Real.arccos t₂ ≤ Real.arccos (-1 / 2) :=
            Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩
              ⟨ht₂_oo.1.le, ht₂_oo.2.le⟩ ht₂.1
        _ = 2 * Real.pi / 3 := arccos_neg_half_eq
    dsimp only [u]; rw [div_le_iff₀ (by positivity)]; linarith
  have hden_pos : 0 < Real.pi * Real.sin (2 * Real.pi * u) :=
    mul_pos Real.pi_pos (sin_two_pi_arccos_pos ht₂_oo)
  refine ⟨?_, ?_⟩
  · have hexp_le : Real.exp (-(3 * a) * (1 - 2 * u)) ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (by
        have h12u : 1 / 3 ≤ 1 - 2 * u := by linarith
        nlinarith)
    have hsub : u * (1 - epsLarge) < u - (1 - u) * Real.exp (-(3 * a) * (1 - 2 * u)) := by
      have h1u : 1 - u ≤ 5 * u := by linarith
      have h5 := five_mul_exp_neg_lt_epsLarge ha
      have hprod : (1 - u) * Real.exp (-(3 * a) * (1 - 2 * u)) ≤ 5 * u * Real.exp (-a) :=
        calc (1 - u) * Real.exp (-(3 * a) * (1 - 2 * u))
            ≤ (5 * u) * Real.exp (-(3 * a) * (1 - 2 * u)) :=
              mul_le_mul_of_nonneg_right h1u (Real.exp_pos _).le
          _ ≤ (5 * u) * Real.exp (-a) := mul_le_mul_of_nonneg_left hexp_le (by linarith)
      have hlt : 5 * u * Real.exp (-a) < u * epsLarge := by
        calc 5 * u * Real.exp (-a) = u * (5 * Real.exp (-a)) := by ring
          _ < u * epsLarge := mul_lt_mul_of_pos_left h5 (by linarith)
      linarith
    have hnum_lt : 3 * a * u * Real.exp (-3 * a * u ^ 2) * (1 - epsLarge) <
        3 * a * Real.exp (-(3 * a) * u ^ 2) *
          (u - (1 - u) * Real.exp (-(3 * a) * (1 - 2 * u))) := by
      rw [show -3 * a * u ^ 2 = -(3 * a) * u ^ 2 by ring,
        show 3 * a * u * Real.exp (-(3 * a) * u ^ 2) * (1 - epsLarge) =
          3 * a * Real.exp (-(3 * a) * u ^ 2) * (u * (1 - epsLarge)) by ring]
      exact mul_lt_mul_of_pos_left hsub (by positivity)
    rw [f2Large_eq_f1Large_fun]
    exact lt_of_lt_of_le (div_lt_div_of_pos_right hnum_lt hden_pos) hbd.1
  · rw [f2Large_eq_f1Large_fun, show -3 * a * u ^ 2 = -(3 * a) * u ^ 2 by ring]
    exact hbd.2

/-- Bounds on `deriv (f2Large a) (1 / 2)` for `a ≥ 9.6`:
`(1 - ε) a e^{-a/12} / (√3 π) < deriv (f2Large a) (1/2) ≤ a e^{-a/12} / (√3 π)`. -/
theorem deriv_f2Large_half_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    (1 - epsLarge) * a * Real.exp (-a / 12) / (Real.sqrt 3 * Real.pi) <
        deriv (f2Large a) (1 / 2) ∧
      deriv (f2Large a) (1 / 2) ≤ a * Real.exp (-a / 12) / (Real.sqrt 3 * Real.pi) := by
  have h := deriv_f2Large_gt_on_Icc ha (t₂ := 1 / 2) ⟨by norm_num, le_rfl⟩
  dsimp only at h
  have hu : Real.arccos (1 / 2) / (2 * Real.pi) = 1 / 6 := by
    rw [arccos_half_eq]; field_simp [Real.pi_ne_zero]; ring
  have hsin : Real.sin (2 * Real.pi * (1 / 6 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  rw [hu, hsin, show -3 * a * (1 / 6 : ℝ) ^ 2 = -a / 12 by ring] at h
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨lt_of_eq_of_lt (by field_simp [Real.pi_ne_zero, hsqrt3_ne]; ring) h.1,
    le_trans h.2 (le_of_eq (by field_simp [Real.pi_ne_zero, hsqrt3_ne]; ring))⟩

/-- Bounds on `deriv (f2Large a) (-1 / 2)` for `a ≥ 9.6`:
`2 (1 - ε) a e^{-a/3} / (√3 π) < deriv (f2Large a) (-1/2) ≤ 2 a e^{-a/3} / (√3 π)`. -/
theorem deriv_f2Large_neg_half_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    2 * (1 - epsLarge) * a * Real.exp (-a / 3) / (Real.sqrt 3 * Real.pi) <
        deriv (f2Large a) (-1 / 2) ∧
      deriv (f2Large a) (-1 / 2) ≤ 2 * a * Real.exp (-a / 3) / (Real.sqrt 3 * Real.pi) := by
  have h := deriv_f2Large_gt_on_Icc ha (t₂ := -1 / 2) ⟨le_rfl, by norm_num⟩
  dsimp only at h
  have hu : Real.arccos (-1 / 2) / (2 * Real.pi) = 1 / 3 := by
    rw [arccos_neg_half_eq]; field_simp [Real.pi_ne_zero]
  have hsin : Real.sin (2 * Real.pi * (1 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hu, hsin, show -3 * a * (1 / 3 : ℝ) ^ 2 = -a / 3 by ring] at h
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨lt_of_eq_of_lt (by field_simp [Real.pi_ne_zero, hsqrt3_ne]) h.1,
    le_trans h.2 (le_of_eq (by field_simp [Real.pi_ne_zero, hsqrt3_ne]))⟩

/-- Gaussian-sum series representation of `deriv (f1Large a) (-1)` for `0 < a`. -/
theorem deriv_f1Large_neg_one_eq_gaussian_tsum {a : ℝ} (ha : 0 < a) :
    deriv (f1Large a) (-1) =
      (a / (2 * Real.pi ^ 2)) *
        ∑' n : ℤ, (2 * a * ((n : ℝ) + 1 / 2) ^ 2 - 1) *
          Real.exp (-a * ((n : ℝ) + 1 / 2) ^ 2) := by
  have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha
  rw [deriv_f1Large, deriv_thetaTilde_neg_one_eq_gaussian_sum hc, ← mul_assoc]
  congr 1
  · have hsqrt_ne : Real.sqrt (Real.pi / a) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp [Real.pi_ne_zero, ha.ne', hsqrt_ne]
  · exact tsum_congr fun n ↦ by congr 1 <;> [skip; congr 1] <;> field_simp [Real.pi_ne_zero, ha.ne']

/-- Endpoint derivative bounds on `deriv (f1Large a) (-1)` for `a ≥ 9.6`:
`(a / (2π²)) (a - 2) e^{-a/4} < deriv (f1Large a) (-1) < (a / (2π²)) (a - 2 + ε) e^{-a/4}`. -/
theorem deriv_f1Large_neg_one_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4) < deriv (f1Large a) (-1) ∧
      deriv (f1Large a) (-1) <
        a / (2 * Real.pi ^ 2) * (a - 2 + epsLarge) * Real.exp (-a / 4) := by
  have ha0 : 0 < a := by linarith
  let h : ℤ → ℝ := fun n ↦
    (2 * a * ((n : ℝ) + 1 / 2) ^ 2 - 1) * Real.exp (-a * ((n : ℝ) + 1 / 2) ^ 2)
  have hh_sum : Summable h := by
    have hs2 := (summable_gauss_shifted_moments ha0 (1 / 2)).2.mul_left (2 * a)
    have hs0 : Summable fun n : ℤ ↦ Real.exp (-a * ((n : ℝ) + 1 / 2) ^ 2) :=
      (summable_exp_neg_mul_sq ha0 (1 / 2)).congr fun n ↦ by congr 1; ring
    exact (hs2.sub hs0).congr fun n ↦ by dsimp only [h]; ring
  have hpair := hh_sum.nat_add_neg_add_one
  have hsplit : (∑' n : ℤ, h n) =
      (h 0 + h (-1)) + ∑' k : ℕ, (h ((k + 1 : ℕ) : ℤ) + h (-(((k + 1 : ℕ) : ℤ) + 1))) := by
    rw [← tsum_nat_add_neg_add_one hh_sum, hpair.tsum_eq_zero_add]; simp
  have hh01 : h 0 + h (-1) = (a - 2) * Real.exp (-a / 4) := by
    dsimp only [h]; push_cast
    rw [show -a * ((0 : ℝ) + 1 / 2) ^ 2 = -a / 4 by ring,
      show -a * ((-1 : ℝ) + 1 / 2) ^ 2 = -a / 4 by ring]
    ring
  have hshift : Summable fun k : ℕ ↦ h ((k + 1 : ℕ) : ℤ) + h (-(((k + 1 : ℕ) : ℤ) + 1)) :=
    (summable_nat_add_iff 1).mpr hpair
  have hsym : ∀ k : ℕ, h (-(((k + 1 : ℕ) : ℤ) + 1)) = h ((k + 1 : ℕ) : ℤ) := fun k ↦ by
    dsimp only [h]; push_cast
    rw [show -((k : ℝ) + 1 + 1) + 1 / 2 = -((k : ℝ) + 1 + 1 / 2) by ring, neg_sq]
  have hterm_pos : ∀ k : ℕ, 0 < h ((k + 1 : ℕ) : ℤ) + h (-(((k + 1 : ℕ) : ℤ) + 1)) := fun k ↦ by
    rw [hsym k]
    have hk1 : 0 < h ((k + 1 : ℕ) : ℤ) := by
      dsimp only [h]; push_cast
      have hsq : (9 / 4 : ℝ) ≤ ((k : ℝ) + 1 + 1 / 2) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_pos (by nlinarith) (Real.exp_pos _)
    linarith
  have htail_pos : 0 < ∑' k : ℕ, (h ((k + 1 : ℕ) : ℤ) + h (-(((k + 1 : ℕ) : ℤ) + 1))) :=
    hshift.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)
  have htail_lt : (∑' k : ℕ, (h ((k + 1 : ℕ) : ℤ) + h (-(((k + 1 : ℕ) : ℤ) + 1)))) <
      epsLarge * Real.exp (-a / 4) := by
    have hterm_le : ∀ k : ℕ,
        h ((k + 1 : ℕ) : ℤ) + h (-(((k + 1 : ℕ) : ℤ) + 1)) ≤
          (16 / 1000 : ℝ) * Real.exp (-a / 4) * Real.exp (-a * (k + 1 : ℝ)) := fun k ↦ by
      set m : ℝ := (k : ℝ) + 1
      have hm1 : 1 ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmsq : 1 ≤ m ^ 2 := by nlinarith
      have hcoef : 2 * a * (m + 1 / 2) ^ 2 - 1 ≤ 8 * a * m ^ 2 := by
        have hq : (m + 1 / 2) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
        nlinarith
      have hexp_split : Real.exp (-a * (m + 1 / 2) ^ 2) =
          Real.exp (-a / 4) * Real.exp (-(a * m ^ 2)) * Real.exp (-a * m) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hb : (a * m ^ 2) * Real.exp (-(a * m ^ 2)) ≤ 1 / 1000 :=
        mul_exp_neg_le_inv_thousand (by nlinarith)
      rw [hsym k]
      have hh_eq : h ((k + 1 : ℕ) : ℤ) =
          (2 * a * (m + 1 / 2) ^ 2 - 1) * Real.exp (-a * (m + 1 / 2) ^ 2) := by
        dsimp only [h, m]; push_cast; rfl
      rw [hh_eq, hexp_split, show -a * (k + 1 : ℝ) = -a * m by dsimp only [m]]
      calc (2 * a * (m + 1 / 2) ^ 2 - 1) *
              (Real.exp (-a / 4) * Real.exp (-(a * m ^ 2)) * Real.exp (-a * m)) +
            (2 * a * (m + 1 / 2) ^ 2 - 1) *
              (Real.exp (-a / 4) * Real.exp (-(a * m ^ 2)) * Real.exp (-a * m))
          ≤ 2 * (8 * a * m ^ 2) *
              (Real.exp (-a / 4) * Real.exp (-(a * m ^ 2)) * Real.exp (-a * m)) := by
            have hnn : 0 ≤ Real.exp (-a / 4) * Real.exp (-(a * m ^ 2)) * Real.exp (-a * m) := by
              positivity
            nlinarith
        _ = 16 * Real.exp (-a / 4) * ((a * m ^ 2) * Real.exp (-(a * m ^ 2))) *
              Real.exp (-a * m) := by ring
        _ ≤ 16 * Real.exp (-a / 4) * (1 / 1000) * Real.exp (-a * m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.exp_pos _).le
        _ = (16 / 1000 : ℝ) * Real.exp (-a / 4) * Real.exp (-a * m) := by ring
    have hsum_le := hshift.tsum_le_tsum hterm_le
      ((summable_exp_neg_mul_succ ha0).mul_left ((16 / 1000 : ℝ) * Real.exp (-a / 4)))
    rw [tsum_mul_left] at hsum_le
    have h2t := two_mul_tsum_exp_neg_lt_epsLarge ha
    rw [epsLarge] at h2t ⊢
    have htsum_lt : (16 / 1000 : ℝ) * (∑' k : ℕ, Real.exp (-a * (k + 1 : ℝ))) < 1 / 1000 := by
      linarith
    calc (∑' k : ℕ, (h ((k + 1 : ℕ) : ℤ) + h (-(((k + 1 : ℕ) : ℤ) + 1))))
        ≤ Real.exp (-a / 4) * ((16 / 1000 : ℝ) * ∑' k : ℕ, Real.exp (-a * (k + 1 : ℝ))) := by
          linarith
      _ < Real.exp (-a / 4) * (1 / 1000) := mul_lt_mul_of_pos_left htsum_lt (Real.exp_pos _)
      _ = 1 / 1000 * Real.exp (-a / 4) := by ring
  rw [deriv_f1Large_neg_one_eq_gaussian_tsum ha0]
  change _ < a / (2 * Real.pi ^ 2) * ∑' n : ℤ, h n ∧
    a / (2 * Real.pi ^ 2) * (∑' n : ℤ, h n) < _
  have hpre_pos : 0 < a / (2 * Real.pi ^ 2) := by positivity
  rw [hsplit, hh01]
  refine ⟨by rw [mul_assoc]; exact mul_lt_mul_of_pos_left (by linarith) hpre_pos, ?_⟩
  rw [mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hpre_pos
  calc (a - 2) * Real.exp (-a / 4) +
          ∑' k : ℕ, (h ((k + 1 : ℕ) : ℤ) + h (-(((k + 1 : ℕ) : ℤ) + 1)))
      < (a - 2) * Real.exp (-a / 4) + epsLarge * Real.exp (-a / 4) := by linarith
    _ = (a - 2 + epsLarge) * Real.exp (-a / 4) := by ring

/-- Gaussian-sum series representation of `deriv (f1Large a) 1` for `0 < a`. -/
theorem deriv_f1Large_one_eq_gaussian_tsum {a : ℝ} (ha : 0 < a) :
    deriv (f1Large a) 1 =
      (a / (2 * Real.pi ^ 2)) *
        ∑' n : ℤ, (1 - 2 * a * (n : ℝ) ^ 2) * Real.exp (-a * (n : ℝ) ^ 2) := by
  have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha
  rw [deriv_f1Large, deriv_thetaTilde_one_eq_gaussian_sum hc, ← mul_assoc]
  congr 1
  · have hsqrt_ne : Real.sqrt (Real.pi / a) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp [Real.pi_ne_zero, ha.ne', hsqrt_ne]
  · exact tsum_congr fun n ↦ by congr 1 <;> [skip; congr 1] <;> field_simp [Real.pi_ne_zero, ha.ne']

private lemma deriv_f1Large_one_tail_decomp {a : ℝ} (ha : 96 / 10 ≤ a) :
    deriv (f1Large a) 1 =
      (a / (2 * Real.pi ^ 2)) *
        (1 - 2 * ∑' k : ℕ, (2 * a * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) *
          Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2)) ∧
      0 < (∑' k : ℕ, (2 * a * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) *
        Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2)) ∧
      2 * (∑' k : ℕ, (2 * a * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) *
          Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        4 * ∑' k : ℕ, Real.exp (-2 * a * (k + 1 : ℝ) / 3) := by
  have ha0 : 0 < a := by linarith
  let q : ℤ → ℝ := fun n ↦ (1 - 2 * a * (n : ℝ) ^ 2) * Real.exp (-a * (n : ℝ) ^ 2)
  have hq_sum : Summable q := by
    have hs0 : Summable fun n : ℤ ↦ Real.exp (-a * (n : ℝ) ^ 2) :=
      (summable_gauss_moment_int ha0 0 0).congr fun n ↦ by
        rw [pow_zero, one_mul]; congr 1; ring
    have hs2 : Summable fun n : ℤ ↦ 2 * a * ((n : ℝ) ^ 2 * Real.exp (-a * (n : ℝ) ^ 2)) :=
      ((summable_gauss_moment_int ha0 0 2).congr fun n ↦ by
        congr 2; congr 1; ring).mul_left (2 * a)
    exact (hs0.sub hs2).congr fun n ↦ by dsimp only [q]; ring
  have hpair := hq_sum.nat_add_neg
  have hsplit : (∑' n : ℤ, q n) =
      1 + ∑' k : ℕ, (q ((k + 1 : ℕ) : ℤ) + q (-((k + 1 : ℕ) : ℤ))) := by
    have heq := tsum_nat_add_neg hq_sum
    rw [hpair.tsum_eq_zero_add] at heq
    simp only [Nat.cast_zero, neg_zero] at heq
    have hq0 : q 0 = 1 := by simp [q]
    linarith
  let r : ℕ → ℝ := fun k ↦
    (2 * a * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) * Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hpair_eq : (fun k : ℕ ↦ q ((k + 1 : ℕ) : ℤ) + q (-((k + 1 : ℕ) : ℤ))) =
      fun k : ℕ ↦ -2 * r k := funext fun k ↦ by
    dsimp only [q, r]; push_cast; rw [neg_sq]; ring
  have hr_sum : Summable r := by
    have h1 : Summable fun k : ℕ ↦ -2 * r k :=
      ((summable_nat_add_iff 1).mpr hpair).congr fun k ↦ congrFun hpair_eq k
    exact (h1.mul_left (-1 / 2)).congr fun k ↦ by ring
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    dsimp only [r]; push_cast
    have hsq : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_pos (by nlinarith) (Real.exp_pos _)
  have htsum_pos : 0 < ∑' k : ℕ, r k := hr_sum.tsum_pos (fun k ↦ (hr_pos k).le) 0 (hr_pos 0)
  have hr_le : ∀ k : ℕ, 2 * r k ≤ 4 * Real.exp (-2 * a * (k + 1 : ℝ) / 3) := fun k ↦ by
    set m : ℝ := (k : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hm_sq : m ≤ m ^ 2 := by nlinarith
    have hb : (a * m ^ 2) * Real.exp (-(a * m ^ 2)) ≤ Real.exp (-2 * (a * m ^ 2) / 3) :=
      mul_exp_neg_le_exp_neg_two_thirds (by nlinarith)
    have hexp_m : Real.exp (-2 * (a * m ^ 2) / 3) ≤ Real.exp (-2 * a * m / 3) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hr_eq : r k = (2 * a * m ^ 2 - 1) * Real.exp (-a * m ^ 2) := by
      dsimp only [r, m]; push_cast; rfl
    rw [hr_eq]
    change 2 * ((2 * a * m ^ 2 - 1) * Real.exp (-a * m ^ 2)) ≤ 4 * Real.exp (-2 * a * m / 3)
    calc 2 * ((2 * a * m ^ 2 - 1) * Real.exp (-a * m ^ 2))
        ≤ 4 * ((a * m ^ 2) * Real.exp (-(a * m ^ 2))) := by
          rw [show -a * m ^ 2 = -(a * m ^ 2) by ring]
          nlinarith [Real.exp_pos (-(a * m ^ 2))]
      _ ≤ 4 * Real.exp (-2 * (a * m ^ 2) / 3) := by linarith
      _ ≤ 4 * Real.exp (-2 * a * m / 3) := by linarith
  have hsum_rhs : Summable fun k : ℕ ↦ 4 * Real.exp (-2 * a * (k + 1 : ℝ) / 3) :=
    ((summable_exp_neg_mul_succ (r := 2 * a / 3) (by linarith)).mul_left 4).congr fun k ↦ by
      congr 2; ring
  have hle_tsum := (hr_sum.mul_left 2).tsum_le_tsum hr_le hsum_rhs
  rw [tsum_mul_left, tsum_mul_left] at hle_tsum
  refine ⟨?_, htsum_pos, hle_tsum⟩
  rw [deriv_f1Large_one_eq_gaussian_tsum ha0]
  congr 1
  change (∑' n : ℤ, q n) = _
  rw [hsplit, hpair_eq, tsum_mul_left]; ring

/-- Endpoint derivative bounds on `deriv (f1Large a) 1` for `a ≥ 9.6`:
`(1 - ε₂) a / (2π²) < deriv (f1Large a) 1 < a / (2π²)`. -/
theorem deriv_f1Large_one_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    (1 - eps2Large) * a / (2 * Real.pi ^ 2) < deriv (f1Large a) 1 ∧
      deriv (f1Large a) 1 < a / (2 * Real.pi ^ 2) := by
  obtain ⟨heq, hpos, hle⟩ := deriv_f1Large_one_tail_decomp ha
  have hpre_pos : 0 < a / (2 * Real.pi ^ 2) := by positivity
  rw [heq]
  refine ⟨?_, lt_of_lt_of_eq (mul_lt_mul_of_pos_left (by linarith) hpre_pos) (mul_one _)⟩
  have hmono : 4 * (∑' k : ℕ, Real.exp (-2 * a * (k + 1 : ℝ) / 3)) ≤
      4 * (1 + epsLarge) ^ 2 *
        ∑' k : ℕ, Real.exp (-2 * (96 / 10 : ℝ) * (k + 1 : ℝ) / 3) := by
    have hs1 : Summable fun k : ℕ ↦ Real.exp (-2 * a * (k + 1 : ℝ) / 3) :=
      (summable_exp_neg_mul_succ (r := 2 * a / 3) (by linarith)).congr fun k ↦ by congr 1; ring
    have hs2 : Summable fun k : ℕ ↦ Real.exp (-2 * (96 / 10 : ℝ) * (k + 1 : ℝ) / 3) :=
      (summable_exp_neg_mul_succ (r := 32 / 5) (by norm_num)).congr fun k ↦ by congr 1; ring
    have htsum_le : (∑' k : ℕ, Real.exp (-2 * a * (k + 1 : ℝ) / 3)) ≤
        ∑' k : ℕ, Real.exp (-2 * (96 / 10 : ℝ) * (k + 1 : ℝ) / 3) :=
      hs1.tsum_le_tsum (fun k ↦ Real.exp_le_exp.mpr (by
        have hk : 0 ≤ (k : ℝ) + 1 := by positivity
        nlinarith)) hs2
    have h1eps : 1 ≤ (1 + epsLarge) ^ 2 := by rw [epsLarge]; norm_num
    have hnn : 0 ≤ ∑' k : ℕ, Real.exp (-2 * (96 / 10 : ℝ) * (k + 1 : ℝ) / 3) :=
      tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    nlinarith
  have hlt := lt_of_le_of_lt (le_trans hle hmono)
    four_mul_one_add_epsLarge_sq_mul_tsum_lt_eps2Large
  rw [show (1 - eps2Large) * a / (2 * Real.pi ^ 2) =
    (a / (2 * Real.pi ^ 2)) * (1 - eps2Large) by ring]
  exact mul_lt_mul_of_pos_left (by linarith) hpre_pos

/-- Tightened endpoint derivative bounds on `deriv (f1Large a) 1` for `a ≥ 21`:
`(1 - ε) a / (2π²) < deriv (f1Large a) 1 < a / (2π²)`. -/
theorem deriv_f1Large_one_bounds_ge_21 {a : ℝ} (ha : 21 ≤ a) :
    (1 - epsLarge) * a / (2 * Real.pi ^ 2) < deriv (f1Large a) 1 ∧
      deriv (f1Large a) 1 < a / (2 * Real.pi ^ 2) := by
  have ha96 : 96 / 10 ≤ a := by linarith
  obtain ⟨heq, hpos, hle⟩ := deriv_f1Large_one_tail_decomp ha96
  have hpre_pos : 0 < a / (2 * Real.pi ^ 2) := by positivity
  rw [heq]
  refine ⟨?_, lt_of_lt_of_eq (mul_lt_mul_of_pos_left (by linarith) hpre_pos) (mul_one _)⟩
  have hmono : 4 * (∑' k : ℕ, Real.exp (-2 * a * (k + 1 : ℝ) / 3)) ≤
      4 * ∑' k : ℕ, Real.exp (-14 * (k + 1 : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hs1 : Summable fun k : ℕ ↦ Real.exp (-2 * a * (k + 1 : ℝ) / 3) :=
      (summable_exp_neg_mul_succ (r := 2 * a / 3) (by linarith)).congr fun k ↦ by congr 1; ring
    exact hs1.tsum_le_tsum (fun k ↦ Real.exp_le_exp.mpr (by
      have hk : 0 ≤ (k : ℝ) + 1 := by positivity
      nlinarith)) (summable_exp_neg_mul_succ (by norm_num))
  have hlt := lt_of_le_of_lt (le_trans hle hmono) four_mul_tsum_exp_neg_fourteen_lt_epsLarge
  rw [show (1 - epsLarge) * a / (2 * Real.pi ^ 2) =
    (a / (2 * Real.pi ^ 2)) * (1 - epsLarge) by ring]
  exact mul_lt_mul_of_pos_left (by linarith) hpre_pos

end Papers.arxiv_2307_15822
