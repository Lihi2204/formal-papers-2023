module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Derivative Quotient and Envelope Estimates for the Two-Variable Jacobi Theta Function

This module formalizes the Section 2 derivative-quotient, Poisson-moment, trigonometric, and
signed-envelope estimates for the real two-variable Jacobi theta function
$\vartheta(X; Y) = \sum_{n \in \mathbb{Z}} e^{-\pi n^2 X} \cos(2 \pi n Y)$ from `arXiv:2302.05042`
under standard Lean axioms.

## Main declarations

- `lemma23_large`, `lemma23_small`: large-$X$ ($X > 1 / 5$) and small-$X$
  ($0 < X < \pi / (\pi + 2)$) bounds on $|\vartheta_Y(X; k Y) / \vartheta_Y(X; Y)|$.
- `lemma24_mixed_quotient`, `lemma24_mixed_div_snd`, `lemma24_mixed_div_snd_one`:
  large-$X$ bounds on $|\vartheta_{XY}(X; k Y) / \vartheta_{XY}(X; Y)|$,
  $|\vartheta_{XY}(X; k Y) / \vartheta_Y(X; Y)|$, and the sharpened $k = 1$ bound
  $|\vartheta_{XY}(X; Y) / \vartheta_Y(X; Y)| \le \pi (1 + \nu(X)) / (1 + \mu(X))$.
- `lemma26`: uniform Poisson cubic-to-linear moment bound
  $\left|\frac{\sum_{n \in \mathbb{Z}} (n - Y)^3 e^{-\pi (n - Y)^2 / X}}
  {\sum_{n \in \mathbb{Z}} (n - Y) e^{-\pi (n - Y)^2 / X}}\right| \le \frac{1}{4}$ for
  $X \in (0, 1 / 2]$ and $Y \in \mathbb{R}$.
- `lemma25_one`, `lemma25`: small-$X$ ($0 < X \le 1 / 2$) mixed-derivative quotient bounds
  $|\vartheta_{XY}(X; Y) / \vartheta_Y(X; Y)|$ and $|\vartheta_{XY}(X; k Y) / \vartheta_Y(X; Y)|$.
- `lemma27`, `lemma27_sharp_tendsto`: uniform bound
  $\left|\frac{1}{\sin(2\pi Y)} \left(\frac{\sin(2 n \pi Y)}{\sin(2 \pi Y)}\right)'\right|
  \le \frac{2 \pi}{3} (n - 1) n (n + 1)$ and its sharpness as $Y \to k / 2$ ($k \in \mathbb{Z}$).
- `lemmaT1`, `lemmaT2`: large-$X$ and small-$X$ signed sinusoidal envelopes for $\vartheta_Y(X; Y)$.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042`):
  - Section 2: `\label{Lemma23}` (`lemma23_large`, `lemma23_small`),
    `\label{Lemma24}` (`lemma24_mixed_quotient`, `lemma24_mixed_div_snd`,
    `lemma24_mixed_div_snd_one`),
    `\label{Lemma25}` (`lemma25_one`, `lemma25`),
    `\label{Lemma26}` (`lemma26`),
    `\label{Lemma27}` (`lemma27`, `lemma27_sharp_tendsto`),
    `\label{LemmaT1}` (`lemmaT1`),
    `\label{LemmaT2}` (`lemmaT2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Filter Set Topology
open scoped Real

/-! ### 1. Signed Envelopes and First-Derivative Quotient Bounds -/

/-- Large-$X$ two-sided sinusoidal envelope for $\partial_Y \vartheta(X; Y)$ when $X > 1 / 5$. -/
theorem lemmaT1 {X : ℝ} (hX : 1 / 5 < X) (Y : ℝ) :
    (0 < Real.sin (2 * Real.pi * Y) →
      -Real.jacobiThetaDerivUpperLarge X * Real.sin (2 * Real.pi * Y) ≤
          deriv (Real.jacobiTheta₂Cos X) Y ∧
        deriv (Real.jacobiTheta₂Cos X) Y ≤
          -Real.jacobiThetaDerivLowerLarge X * Real.sin (2 * Real.pi * Y)) ∧
    (Real.sin (2 * Real.pi * Y) < 0 →
      -Real.jacobiThetaDerivLowerLarge X * Real.sin (2 * Real.pi * Y) ≤
          deriv (Real.jacobiTheta₂Cos X) Y ∧
        deriv (Real.jacobiTheta₂Cos X) Y ≤
          -Real.jacobiThetaDerivUpperLarge X * Real.sin (2 * Real.pi * Y)) := by
  have h := Real.deriv_jacobiTheta₂Cos_right_bounds_of_one_fifth_lt hX Y
  exact ⟨fun hpos ↦ h.1 hpos.le, fun hneg ↦ h.2 hneg.le⟩

/-- Small-$X$ two-sided sinusoidal envelope for $\partial_Y \vartheta(X; Y)$ when
$0 < X < \pi / (\pi + 2)$. -/
theorem lemmaT2 {X : ℝ} (hX : 0 < X) (hXub : X < Real.pi / (Real.pi + 2)) (Y : ℝ) :
    (0 < Real.sin (2 * Real.pi * Y) →
      -Real.jacobiThetaDerivUpperSmall X * Real.sin (2 * Real.pi * Y) ≤
          deriv (Real.jacobiTheta₂Cos X) Y ∧
        deriv (Real.jacobiTheta₂Cos X) Y ≤
          -Real.jacobiThetaDerivLowerSmall X * Real.sin (2 * Real.pi * Y)) ∧
    (Real.sin (2 * Real.pi * Y) < 0 →
      -Real.jacobiThetaDerivLowerSmall X * Real.sin (2 * Real.pi * Y) ≤
          deriv (Real.jacobiTheta₂Cos X) Y ∧
        deriv (Real.jacobiTheta₂Cos X) Y ≤
          -Real.jacobiThetaDerivUpperSmall X * Real.sin (2 * Real.pi * Y)) := by
  have h := Real.deriv_jacobiTheta₂Cos_right_bounds_of_lt_pi_div hX hXub Y
  exact ⟨fun hpos ↦ h.1 hpos.le, fun hneg ↦ h.2 hneg.le⟩

/-- Large-$X$ first-derivative quotient bound
$|\vartheta_Y(X; k Y) / \vartheta_Y(X; Y)| \le k (1 + \mu(X)) / (1 - \mu(X))$
for $X > 1 / 5$, $Y \in \mathbb{R}$, and $k \ge 1$. -/
theorem lemma23_large {X Y : ℝ} (hX : 1 / 5 < X) {k : ℕ} (_hk : 1 ≤ k) :
    |deriv (Real.jacobiTheta₂Cos X) ((k : ℝ) * Y) / deriv (Real.jacobiTheta₂Cos X) Y| ≤
      (k : ℝ) * ((1 + Real.jacobiThetaMu X) / (1 - Real.jacobiThetaMu X)) := by
  simpa only [mul_div_assoc] using
    Real.abs_deriv_jacobiTheta₂Cos_right_div_le_of_one_fifth_lt k hX Y

/-- Small-$X$ first-derivative quotient bound
$|\vartheta_Y(X; k Y) / \vartheta_Y(X; Y)| \le \frac{k}{\pi} e^{\pi / (4 X)}$
for $0 < X < \pi / (\pi + 2)$, $Y \in \mathbb{R}$, and $k \ge 1$. -/
theorem lemma23_small {X Y : ℝ} (hX : 0 < X) (hXub : X < Real.pi / (Real.pi + 2)) {k : ℕ}
    (_hk : 1 ≤ k) :
    |deriv (Real.jacobiTheta₂Cos X) ((k : ℝ) * Y) / deriv (Real.jacobiTheta₂Cos X) Y| ≤
      (k : ℝ) * (1 / Real.pi) * Real.exp (Real.pi / (4 * X)) := by
  simpa only [mul_one_div] using
    Real.abs_deriv_jacobiTheta₂Cos_right_div_le_of_lt_pi_div k hX hXub Y

/-! ### 2. Mixed-Derivative Series Factorizations and Large-$X$ Quotients -/

private lemma exp_neg_pi_three_fifths_lt : Real.exp (-Real.pi * (3 / 5 : ℝ)) < 19 / 125 :=
  Real.exp_neg_pi_mul_lt_of_bound (3 / 5) (19 / 125) 8 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_eight_fifths_lt : Real.exp (-Real.pi * (8 / 5 : ℝ)) < 33 / 5000 :=
  Real.exp_neg_pi_mul_lt_of_bound (8 / 5) (33 / 5000) 8 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_one_lt : Real.exp (-Real.pi * (1 : ℝ)) < 1 / 20 :=
  Real.exp_neg_pi_mul_lt_of_bound 1 (1 / 20) 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_three_lt :
    Real.exp (-Real.pi * (3 : ℝ)) < 1 / 10000 :=
  Real.exp_neg_pi_mul_lt_of_bound 3 (1 / 10000) 8 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma abs_tsum_le_tsum_bound {ι : Type*} {f g : ι → ℝ} (hg : Summable g)
    (hfg : ∀ i, |f i| ≤ g i) : |∑' i, f i| ≤ ∑' i, g i := by
  have hnorm : ∀ i, ‖f i‖ ≤ g i := fun i ↦ by simpa only [Real.norm_eq_abs] using hfg i
  have hf : Summable f := hg.of_norm_bounded hnorm
  calc |∑' i, f i|
    _ = ‖∑' i, f i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' i, g i := hf.norm.tsum_le_tsum hnorm hg

private lemma deriv_fst_deriv_jacobiTheta₂Cos_right_eq_factor {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X =
      4 * Real.pi ^ 2 * Real.exp (-Real.pi * X) *
        (Real.sin (2 * Real.pi * Y) +
          ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
            Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
            Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)) := by
  rw [Real.deriv_left_deriv_jacobiTheta₂Cos_right_eq_tsum_nat hX Y,
    (Real.summable_pow_mul_exp_neg_pi_mul_sq_sin_nat 3 hX Y).tsum_eq_zero_add]
  have h0 : (((0 + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.sin (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * Y)) =
      Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) := by
    simp only [Nat.cast_one, zero_add, one_pow, mul_one, one_mul]
  have htail : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ 3 *
        Real.exp (-Real.pi * ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 + 1 : ℕ) : ℝ) * Y)) =
      Real.exp (-Real.pi * X) *
        ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
          Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hexp : Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2 * X) =
        Real.exp (-Real.pi * X) * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnat : n + 1 + 1 = n + 2 := by omega
    rw [hnat, hexp]; ring
  rw [h0, htail]; ring

private lemma abs_tsum_mixed_tail_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
        Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)| ≤
      Real.jacobiThetaNu X * |Real.sin (2 * Real.pi * Y)| := by
  have hle := abs_tsum_le_tsum_bound ((Real.summable_jacobiThetaNu hX).mul_right
      |Real.sin (2 * Real.pi * Y)|) (f := fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
        Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)) fun n ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)| ≤
        ((n + 2 : ℕ) : ℝ) * |Real.sin (2 * Real.pi * Y)| := by
      rw [show 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y = ((n + 2 : ℕ) : ℝ) * (2 * Real.pi * Y) by ring]
      exact Real.abs_sin_nat_mul_le (n + 2) (2 * Real.pi * Y)
    exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq (by ring)
  simpa only [tsum_mul_right, ← Real.jacobiThetaNu_def] using hle

private lemma abs_deriv_fst_deriv_snd_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X| ≤
      4 * Real.pi ^ 2 * Real.exp (-Real.pi * X) * (1 + Real.jacobiThetaNu X) *
        |Real.sin (2 * Real.pi * Y)| := by
  rw [deriv_fst_deriv_jacobiTheta₂Cos_right_eq_factor hX Y, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2 * Real.exp (-Real.pi * X))]
  have htri : |Real.sin (2 * Real.pi * Y) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
      Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
      Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)| ≤
      |Real.sin (2 * Real.pi * Y)| + Real.jacobiThetaNu X * |Real.sin (2 * Real.pi * Y)| :=
    (abs_add_le _ _).trans (add_le_add_right (abs_tsum_mixed_tail_le hX Y) _)
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)

private lemma lower_abs_deriv_fst_deriv_snd {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    4 * Real.pi ^ 2 * Real.exp (-Real.pi * X) * (1 - Real.jacobiThetaNu X) *
        |Real.sin (2 * Real.pi * Y)| ≤
      |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X| := by
  rw [deriv_fst_deriv_jacobiTheta₂Cos_right_eq_factor hX Y, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2 * Real.exp (-Real.pi * X))]
  have hrev : |Real.sin (2 * Real.pi * Y)| - Real.jacobiThetaNu X * |Real.sin (2 * Real.pi * Y)| ≤
      |Real.sin (2 * Real.pi * Y) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
        Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)| := by
    have h1 := abs_sub_abs_le_abs_add (Real.sin (2 * Real.pi * Y))
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
        Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y))
    linarith [abs_tsum_mixed_tail_le hX Y]
  exact (mul_le_mul_of_nonneg_left hrev (by positivity)).trans_eq' (by ring)

/-- Mixed-derivative quotient bound
$|\vartheta_{XY}(X; k Y) / \vartheta_{XY}(X; Y)| \le k (1 + \nu(X)) / (1 - \nu(X))$
for $X \ge 3 / 10$, $Y \in \mathbb{R}$, and $k \ge 1$. -/
theorem lemma24_mixed_quotient {X Y : ℝ} (hX : 3 / 10 ≤ X) {k : ℕ} (_hk : 1 ≤ k) :
    |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) ((k : ℝ) * Y)) X /
        deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X| ≤
      (k : ℝ) * ((1 + Real.jacobiThetaNu X) / (1 - Real.jacobiThetaNu X)) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hnu_pos : 0 < 1 - Real.jacobiThetaNu X := Real.one_sub_jacobiThetaNu_pos hX
  have hnu_nn : 0 ≤ 1 + Real.jacobiThetaNu X := by linarith [Real.jacobiThetaNu_nonneg X]
  by_cases hsin : Real.sin (2 * Real.pi * Y) = 0
  · have h0 := abs_deriv_fst_deriv_snd_le hX0 Y
    rw [hsin, abs_zero, mul_zero] at h0
    rw [abs_nonpos_iff.mp h0, div_zero, abs_zero]; positivity
  · have hsin_pos : 0 < |Real.sin (2 * Real.pi * Y)| := abs_pos.mpr hsin
    have hpre : 0 < 4 * Real.pi ^ 2 * Real.exp (-Real.pi * X) := by positivity
    have hsin_k : |Real.sin (2 * Real.pi * ((k : ℝ) * Y))| ≤
        (k : ℝ) * |Real.sin (2 * Real.pi * Y)| := by
      rw [show 2 * Real.pi * ((k : ℝ) * Y) = (k : ℝ) * (2 * Real.pi * Y) by ring]
      exact Real.abs_sin_nat_mul_le k (2 * Real.pi * Y)
    have hnum := (abs_deriv_fst_deriv_snd_le hX0 ((k : ℝ) * Y)).trans
      (mul_le_mul_of_nonneg_left hsin_k (by positivity))
    rw [abs_div]
    refine (div_le_div₀ (by positivity) hnum (by positivity)
      (lower_abs_deriv_fst_deriv_snd hX0 Y)).trans_eq ?_
    generalize |Real.sin (2 * Real.pi * Y)| = s at hsin_pos ⊢
    field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne', hsin_pos.ne', hnu_pos.ne']

/-- Mixed-to-first-derivative quotient bound
$|\vartheta_{XY}(X; k Y) / \vartheta_Y(X; Y)| \le k \pi (1 + \nu(X)) / (1 - \mu(X))$
for $X \ge 1 / 5$, $Y \in \mathbb{R}$, and $k \ge 1$. -/
theorem lemma24_mixed_div_snd {X Y : ℝ} (hX : 1 / 5 ≤ X) {k : ℕ} (_hk : 1 ≤ k) :
    |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) ((k : ℝ) * Y)) X /
        deriv (Real.jacobiTheta₂Cos X) Y| ≤
      (k : ℝ) * Real.pi * ((1 + Real.jacobiThetaNu X) / (1 - Real.jacobiThetaMu X)) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hmu_pos : 0 < 1 - Real.jacobiThetaMu X := Real.one_sub_jacobiThetaMu_pos hX
  have hnu_nn : 0 ≤ 1 + Real.jacobiThetaNu X := by linarith [Real.jacobiThetaNu_nonneg X]
  by_cases hsin : Real.sin (2 * Real.pi * Y) = 0
  · have h0 := Real.abs_deriv_jacobiTheta₂Cos_right_le_upperLarge hX0 Y
    rw [hsin, abs_zero, mul_zero] at h0
    rw [abs_nonpos_iff.mp h0, div_zero, abs_zero]; positivity
  · have hsin_pos : 0 < |Real.sin (2 * Real.pi * Y)| := abs_pos.mpr hsin
    have hsin_k : |Real.sin (2 * Real.pi * ((k : ℝ) * Y))| ≤
        (k : ℝ) * |Real.sin (2 * Real.pi * Y)| := by
      rw [show 2 * Real.pi * ((k : ℝ) * Y) = (k : ℝ) * (2 * Real.pi * Y) by ring]
      exact Real.abs_sin_nat_mul_le k (2 * Real.pi * Y)
    have hnum := (abs_deriv_fst_deriv_snd_le hX0 ((k : ℝ) * Y)).trans
      (mul_le_mul_of_nonneg_left hsin_k (by positivity))
    have hden := Real.lowerLarge_mul_abs_sin_le_abs_deriv_jacobiTheta₂Cos_right hX0 Y
    rw [Real.jacobiThetaDerivLowerLarge_def] at hden
    have hden_pos : 0 < 4 * Real.pi * Real.exp (-Real.pi * X) * (1 - Real.jacobiThetaMu X) *
        |Real.sin (2 * Real.pi * Y)| := by positivity
    rw [abs_div]
    refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq ?_
    generalize |Real.sin (2 * Real.pi * Y)| = s at hsin_pos ⊢
    field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne', hsin_pos.ne', hmu_pos.ne']

/-! ### 3. Sharpened $k = 1$ Mixed-to-First-Derivative Bound -/

private lemma theta_pow_peel2 {X : ℝ} (hX : 0 < X) (p : ℕ) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ p *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X)) =
      (2 : ℝ) ^ p * Real.exp (-Real.pi * 3 * X) + (3 : ℝ) ^ p * Real.exp (-Real.pi * 8 * X) +
        ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ p *
          Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * X) := by
  have hs := Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one p hX
  have hs1 : Summable fun n : ℕ ↦ ((n + 1 + 2 : ℕ) : ℝ) ^ p *
      Real.exp (-Real.pi * (((n + 1 + 2 : ℕ) : ℝ) ^ 2 - 1) * X) :=
    hs.comp_injective Nat.succ_injective
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  have htail : (∑' n : ℕ, ((n + 1 + 1 + 2 : ℕ) : ℝ) ^ p *
        Real.exp (-Real.pi * (((n + 1 + 1 + 2 : ℕ) : ℝ) ^ 2 - 1) * X)) =
      ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ p *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * X) := tsum_congr fun _ ↦ rfl
  rw [htail]; norm_num; ring

private lemma tail4_pow_anti {X : ℝ} (hX : 1 / 5 ≤ X) (p : ℕ) :
    (∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ p *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * X)) ≤
      ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ p *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hinj : Function.Injective (fun n : ℕ ↦ n + 2) := fun _ _ h ↦ Nat.add_right_cancel h
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one p hX0).comp_injective hinj)
    ((Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one p (by norm_num)).comp_injective hinj)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 : (0 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) ^ 2 - 1 := by
    have : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 4)
    nlinarith
  have h2 : 0 ≤ Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) := mul_nonneg Real.pi_pos.le h1
  nlinarith

private lemma tail4_mu_lt {X : ℝ} (hX : 1 / 5 ≤ X) :
    (∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * X)) < 0.002 :=
  lt_of_le_of_lt (tail4_pow_anti hX 2) Real.jacobiThetaMu_jacobiThetaNu_tail4_one_fifth_lt.1

private lemma tail4_nu_lt {X : ℝ} (hX : 1 / 5 ≤ X) :
    (∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * X)) < 0.025 :=
  lt_of_le_of_lt (tail4_pow_anti hX 4) Real.jacobiThetaMu_jacobiThetaNu_tail4_one_fifth_lt.2

private lemma abs_sin_add_two_div_sin_le (Y : ℝ) (n : ℕ) :
    |Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y)| ≤
      ((n + 2 : ℕ) : ℝ) := by
  rw [show 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y = ((n + 2 : ℕ) : ℝ) * (2 * Real.pi * Y) by ring]
  exact Real.abs_sin_nat_mul_div_sin_le (n + 2) (2 * Real.pi * Y)

private lemma summable_sin_ratio_term {X : ℝ} (hX : 0 < X) (Y : ℝ) (p : ℕ) :
    Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ p *
      Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
      (Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y)) :=
  (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one (p + 1) hX).of_norm_bounded fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (abs_sin_add_two_div_sin_le Y n) (by positivity)).trans_eq
      (by rw [pow_succ]; ring)

private lemma lemma24_one_upper_coeff_pos {X : ℝ} (hX : 1 / 5 ≤ X) (n : ℕ) :
    0 ≤ (1 + Real.jacobiThetaMu X) * ((n + 2 : ℕ) : ℝ) ^ 2 - (1 + Real.jacobiThetaNu X) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hn4 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    nlinarith
  have hbase : 0 ≤ 4 * (1 + Real.jacobiThetaMu X) - (1 + Real.jacobiThetaNu X) := by
    rw [Real.jacobiThetaMu_def, Real.jacobiThetaNu_def, theta_pow_peel2 hX0 2,
      theta_pow_peel2 hX0 4, show (2 : ℝ) ^ 2 = 4 by norm_num, show (3 : ℝ) ^ 2 = 9 by norm_num,
      show (2 : ℝ) ^ 4 = 16 by norm_num, show (3 : ℝ) ^ 4 = 81 by norm_num]
    have hexp8 : Real.exp (-Real.pi * 8 * X) < 33 / 5000 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_pi_eight_fifths_lt
    have htail4_mu_nn : 0 ≤ ∑' k : ℕ, ((k + 4 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * (((k + 4 : ℕ) : ℝ) ^ 2 - 1) * X) :=
      tsum_nonneg fun _ ↦ by positivity
    linarith [tail4_nu_lt hX]
  nlinarith [Real.jacobiThetaMu_nonneg X]

private lemma lemma24_one_upper_aux {X Y : ℝ} (hX : 1 / 5 ≤ X) :
    (1 + Real.jacobiThetaMu X) *
        (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
          (Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y))) ≤
      (1 + Real.jacobiThetaNu X) *
        (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
          (Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y))) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  let a : ℕ → ℝ := fun n ↦ Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X)
  let s : ℕ → ℝ := fun n ↦
    Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y)
  have hsum1 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * a n * s n := by
    simpa only [pow_one] using summable_sin_ratio_term hX0 Y 1
  have hsum3 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 3 * a n * s n :=
    summable_sin_ratio_term hX0 Y 3
  have hdiff : (1 + Real.jacobiThetaNu X) * (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * a n * s n) -
      (1 + Real.jacobiThetaMu X) * (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 * a n * s n) =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        ((1 + Real.jacobiThetaMu X) * ((n + 2 : ℕ) : ℝ) ^ 2 - (1 + Real.jacobiThetaNu X)) *
        a n * (((n + 2 : ℕ) : ℝ) - s n) := by
    have h1 := (((Real.summable_jacobiThetaNu hX0).mul_left (1 + Real.jacobiThetaMu X)).sub
      ((Real.summable_jacobiThetaMu hX0).mul_left (1 + Real.jacobiThetaNu X))).tsum_sub
      ((hsum3.mul_left (1 + Real.jacobiThetaMu X)).sub (hsum1.mul_left (1 + Real.jacobiThetaNu X)))
    rw [((Real.summable_jacobiThetaNu hX0).mul_left _).tsum_sub
        ((Real.summable_jacobiThetaMu hX0).mul_left _),
      (hsum3.mul_left _).tsum_sub (hsum1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      ← Real.jacobiThetaMu_def X, ← Real.jacobiThetaNu_def X] at h1
    calc (1 + Real.jacobiThetaNu X) * (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * a n * s n) -
          (1 + Real.jacobiThetaMu X) * (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 * a n * s n)
      _ = ((1 + Real.jacobiThetaMu X) * Real.jacobiThetaNu X -
              (1 + Real.jacobiThetaNu X) * Real.jacobiThetaMu X) -
            ((1 + Real.jacobiThetaMu X) * (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 * a n * s n) -
              (1 + Real.jacobiThetaNu X) * (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * a n * s n)) := by ring
      _ = _ := h1.symm.trans (tsum_congr fun n ↦ by ring)
  have hnn : 0 ≤ ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
      ((1 + Real.jacobiThetaMu X) * ((n + 2 : ℕ) : ℝ) ^ 2 - (1 + Real.jacobiThetaNu X)) *
      a n * (((n + 2 : ℕ) : ℝ) - s n) :=
    tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (lemma24_one_upper_coeff_pos hX n)) (Real.exp_pos _).le)
      (sub_nonneg.mpr ((le_abs_self _).trans (abs_sin_add_two_div_sin_le Y n)))
  linarith

private lemma lemma24_one_lower_poly {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 19 / 125)
    (hu0 : 91 / 50 * t ^ 3 ≤ u) :
    0 ≤ (1 + 16 * t + 81 * u) * (1 - 4 * t + 9 * u - 0.002) +
      (1 + 4 * t + 9 * u + 0.002) * (1 - 16 * t + 81 * u - 0.025) := by
  have hexact :
      (1 + 16 * t + 81 * u) * (1 - 4 * t + 9 * u - 0.002) +
        (1 + 4 * t + 9 * u + 0.002) * (1 - 16 * t + 81 * u - 0.025) =
      39499 / 20000 - 41 / 250 * t - 128 * t ^ 2 + 7191 / 40 * u + 1458 * u ^ 2 := by ring
  rw [hexact]
  have h1 : 327 * t ^ 3 ≤ 7191 / 40 * u := by
    have : (327 : ℝ) ≤ 7191 / 40 * (91 / 50) := by norm_num
    nlinarith [pow_nonneg ht0 3]
  have h2 : 0 ≤ 327 * t * (t - 13 / 100) ^ 2 := by positivity
  have h3 : 39499 / 20000 - 41 / 250 * t - 128 * t ^ 2 + 327 * t ^ 3 -
      327 * t * (t - 13 / 100) ^ 2 =
      39499 / 20000 - 56903 / 10000 * t - 4298 / 100 * t ^ 2 := by ring
  have hsq : t ^ 2 ≤ (19 / 125 : ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg u]

private lemma lemma24_one_lower_aux {X Y : ℝ} (hX : 1 / 5 ≤ X)
    (hsin : Real.sin (2 * Real.pi * Y) ≠ 0) :
    0 ≤ (1 + Real.jacobiThetaNu X) *
        (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
          (Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y))) +
      (1 + Real.jacobiThetaMu X) *
        (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
          Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
          (Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y))) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  let a : ℕ → ℝ := fun n ↦ Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X)
  let s : ℕ → ℝ := fun n ↦
    Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y)
  have hsum1 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * a n * s n := by
    simpa only [pow_one] using summable_sin_ratio_term hX0 Y 1
  have hsum3 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 3 * a n * s n :=
    summable_sin_ratio_term hX0 Y 3
  let c : ℝ := Real.cos (2 * Real.pi * Y)
  have hs0 : s 0 = 2 * c := by
    dsimp only [s, c]
    rw [show 2 * Real.pi * ((0 + 2 : ℕ) : ℝ) * Y = 2 * (2 * Real.pi * Y) by norm_num; ring,
      Real.sin_two_mul]; field_simp [hsin]
  have hs1 : s 1 = 4 * c ^ 2 - 1 := by
    dsimp only [s, c]
    rw [show 2 * Real.pi * ((1 + 2 : ℕ) : ℝ) * Y = 3 * (2 * Real.pi * Y) by norm_num; ring,
      Real.sin_three_mul]
    have hsq : Real.sin (2 * Real.pi * Y) ^ 2 = 1 - Real.cos (2 * Real.pi * Y) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * Y)]
    have hpoly : 3 * Real.sin (2 * Real.pi * Y) - 4 * Real.sin (2 * Real.pi * Y) ^ 3 =
        Real.sin (2 * Real.pi * Y) * (4 * Real.cos (2 * Real.pi * Y) ^ 2 - 1) := by
      calc 3 * Real.sin (2 * Real.pi * Y) - 4 * Real.sin (2 * Real.pi * Y) ^ 3
        _ = Real.sin (2 * Real.pi * Y) * (3 - 4 * Real.sin (2 * Real.pi * Y) ^ 2) := by ring
        _ = Real.sin (2 * Real.pi * Y) * (4 * Real.cos (2 * Real.pi * Y) ^ 2 - 1) := by
            rw [hsq]; ring
    rw [hpoly]; field_simp [hsin]
  have hpeel1 : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * a n * s n) =
      4 * a 0 * c + 3 * a 1 * (4 * c ^ 2 - 1) +
        ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) * a (n + 2) * s (n + 2) := by
    have hs1' : Summable fun n : ℕ ↦ ((n + 1 + 2 : ℕ) : ℝ) * a (n + 1) * s (n + 1) :=
      hsum1.comp_injective Nat.succ_injective
    rw [hsum1.tsum_eq_zero_add, hs1'.tsum_eq_zero_add, hs0, hs1]
    have htail : (∑' n : ℕ, ((n + 1 + 1 + 2 : ℕ) : ℝ) * a (n + 1 + 1) * s (n + 1 + 1)) =
        ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) * a (n + 2) * s (n + 2) := tsum_congr fun _ ↦ rfl
    rw [htail]; norm_num; ring
  have hpeel3 : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 * a n * s n) =
      16 * a 0 * c + 27 * a 1 * (4 * c ^ 2 - 1) +
        ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 3 * a (n + 2) * s (n + 2) := by
    have hs3' : Summable fun n : ℕ ↦ ((n + 1 + 2 : ℕ) : ℝ) ^ 3 * a (n + 1) * s (n + 1) :=
      hsum3.comp_injective Nat.succ_injective
    rw [hsum3.tsum_eq_zero_add, hs3'.tsum_eq_zero_add, hs0, hs1]
    have htail : (∑' n : ℕ, ((n + 1 + 1 + 2 : ℕ) : ℝ) ^ 3 * a (n + 1 + 1) * s (n + 1 + 1)) =
        ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 3 * a (n + 2) * s (n + 2) := tsum_congr fun _ ↦ rfl
    rw [htail]; norm_num; ring
  have hinj2 : Function.Injective (fun n : ℕ ↦ n + 2) := fun _ _ h ↦ Nat.add_right_cancel h
  have htail1_bd : -(0.002 : ℝ) ≤ ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) * a (n + 2) * s (n + 2) := by
    have habs := abs_tsum_le_tsum_bound ((Real.summable_jacobiThetaMu hX0).comp_injective hinj2)
      (f := fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ) * a (n + 2) * s (n + 2)) fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (abs_sin_add_two_div_sin_le Y (n + 2))
        (by positivity)).trans_eq (by dsimp only [Function.comp_apply, a]; ring)
    linarith [(abs_le.mp (habs.trans (tail4_mu_lt hX).le)).1]
  have htail3_bd : -(0.025 : ℝ) ≤ ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 3 * a (n + 2) * s (n + 2) := by
    have habs := abs_tsum_le_tsum_bound ((Real.summable_jacobiThetaNu hX0).comp_injective hinj2)
      (f := fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ) ^ 3 * a (n + 2) * s (n + 2)) fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (abs_sin_add_two_div_sin_le Y (n + 2))
        (by positivity)).trans_eq (by dsimp only [Function.comp_apply, a]; ring)
    linarith [(abs_le.mp (habs.trans (tail4_nu_lt hX).le)).1]
  have hmu_nn : 0 ≤ 1 + Real.jacobiThetaMu X := by linarith [Real.jacobiThetaMu_nonneg X]
  have hnu_nn : 0 ≤ 1 + Real.jacobiThetaNu X := by linarith [Real.jacobiThetaNu_nonneg X]
  let P2 : ℝ := 12 * a 1 * ((1 + Real.jacobiThetaNu X) + 9 * (1 + Real.jacobiThetaMu X))
  let P1 : ℝ := 4 * a 0 * ((1 + Real.jacobiThetaNu X) + 4 * (1 + Real.jacobiThetaMu X))
  have ha1_le : a 1 ≤ (1 / 20 : ℝ) * a 0 := by
    have hmul : a 1 = a 0 * Real.exp (-Real.pi * (5 * X)) := by
      dsimp only [a]; rw [← Real.exp_add]; congr 1; norm_num; ring
    rw [hmul]
    have hexp : Real.exp (-Real.pi * (5 * X)) ≤ 1 / 20 :=
      le_trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_pi_one_lt.le
    nlinarith [Real.exp_pos (-Real.pi * (((0 + 2 : ℕ) : ℝ) ^ 2 - 1) * X)]
  have hP1_ge : 2 * P2 ≤ P1 := by
    dsimp only [P1, P2]
    nlinarith [Real.exp_pos (-Real.pi * (((0 + 2 : ℕ) : ℝ) ^ 2 - 1) * X),
      Real.jacobiThetaMu_le_jacobiThetaNu hX0, Real.jacobiThetaMu_nonneg X,
      Real.jacobiThetaNu_nonneg X]
  have hquad_ge : 0 ≤ (c + 1) * (P1 + P2 * (c - 1)) := by
    have hP2_nn : 0 ≤ P2 := by dsimp only [P2]; positivity
    have hc_ge : -1 ≤ c := Real.neg_one_le_cos (2 * Real.pi * Y)
    exact mul_nonneg (by linarith) (by nlinarith)
  have hquad_id :
      (1 + Real.jacobiThetaNu X) * (1 + 4 * a 0 * c + 3 * a 1 * (4 * c ^ 2 - 1) - 0.002) +
        (1 + Real.jacobiThetaMu X) * (1 + 16 * a 0 * c + 27 * a 1 * (4 * c ^ 2 - 1) - 0.025) =
      (1 + Real.jacobiThetaNu X) * (1 - 4 * a 0 + 9 * a 1 - 0.002) +
        (1 + Real.jacobiThetaMu X) * (1 - 16 * a 0 + 81 * a 1 - 0.025) +
        (c + 1) * (P1 + P2 * (c - 1)) := by dsimp only [P1, P2]; ring
  have ha0_eq : a 0 = Real.exp (-Real.pi * 3 * X) := by dsimp only [a]; norm_num
  have ha1_eq : a 1 = Real.exp (-Real.pi * 8 * X) := by dsimp only [a]; norm_num
  have ht0 : 0 ≤ a 0 := (Real.exp_pos _).le
  have ht1 : a 0 ≤ 19 / 125 := by
    rw [ha0_eq]
    exact le_trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_pi_three_fifths_lt.le
  have hu0 : 91 / 50 * a 0 ^ 3 ≤ a 1 := by
    have hexp_prod : a 1 = Real.exp (Real.pi * X) * a 0 ^ 3 := by
      rw [ha0_eq, ha1_eq, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp_prod]
    have hpx : (6283 / 10000 : ℝ) ≤ Real.pi * X := by nlinarith [Real.pi_gt_d4]
    have hquad_exp : (91 / 50 : ℝ) ≤ Real.exp (Real.pi * X) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi * X) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; nlinarith
    exact mul_le_mul_of_nonneg_right hquad_exp (by positivity)
  have hnu_lb : 16 * a 0 + 81 * a 1 ≤ Real.jacobiThetaNu X := by
    rw [Real.jacobiThetaNu_def, theta_pow_peel2 hX0 4, ← ha0_eq, ← ha1_eq,
      show (2 : ℝ) ^ 4 = 16 by norm_num, show (3 : ℝ) ^ 4 = 81 by norm_num]
    have htail_nn : 0 ≤ ∑' k : ℕ, ((k + 4 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (((k + 4 : ℕ) : ℝ) ^ 2 - 1) * X) :=
      tsum_nonneg fun _ ↦ by positivity
    linarith
  have hmu_ub : Real.jacobiThetaMu X ≤ 4 * a 0 + 9 * a 1 + 0.002 := by
    rw [Real.jacobiThetaMu_def, theta_pow_peel2 hX0 2, ← ha0_eq, ← ha1_eq,
      show (2 : ℝ) ^ 2 = 4 by norm_num, show (3 : ℝ) ^ 2 = 9 by norm_num]
    linarith [tail4_mu_lt hX]
  have hs1_pos : 0 ≤ 1 - 4 * a 0 + 9 * a 1 - 0.002 := by linarith [Real.exp_pos (-Real.pi * 8 * X)]
  have hval_cneg1 : 0 ≤ (1 + Real.jacobiThetaNu X) * (1 - 4 * a 0 + 9 * a 1 - 0.002) +
      (1 + Real.jacobiThetaMu X) * (1 - 16 * a 0 + 81 * a 1 - 0.025) := by
    by_cases hs3 : 0 ≤ 1 - 16 * a 0 + 81 * a 1 - 0.025
    · exact add_nonneg (mul_nonneg hnu_nn hs1_pos) (mul_nonneg hmu_nn hs3)
    · have hstep1 := mul_le_mul_of_nonneg_right (by linarith : 1 + 16 * a 0 + 81 * a 1 ≤
        1 + Real.jacobiThetaNu X) hs1_pos
      have hstep2 := mul_le_mul_of_nonpos_right (by linarith : 1 + Real.jacobiThetaMu X ≤
        1 + 4 * a 0 + 9 * a 1 + 0.002) (le_of_not_ge hs3)
      linarith [lemma24_one_lower_poly ht0 ht1 hu0]
  have hpeeled :
      (1 + Real.jacobiThetaNu X) * (1 + 4 * a 0 * c + 3 * a 1 * (4 * c ^ 2 - 1) - 0.002) +
        (1 + Real.jacobiThetaMu X) * (1 + 16 * a 0 * c + 27 * a 1 * (4 * c ^ 2 - 1) - 0.025) ≤
      (1 + Real.jacobiThetaNu X) * (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * a n * s n) +
        (1 + Real.jacobiThetaMu X) * (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 * a n * s n) := by
    rw [hpeel1, hpeel3]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hnu_nn)
      (mul_le_mul_of_nonneg_left (by linarith) hmu_nn)
  linarith

/-- Sharpened $k = 1$ mixed-to-first-derivative quotient bound
$|\vartheta_{XY}(X; Y) / \vartheta_Y(X; Y)| \le \pi (1 + \nu(X)) / (1 + \mu(X))$
for $X \ge 1 / 5$ and $Y \in \mathbb{R}$. -/
theorem lemma24_mixed_div_snd_one {X Y : ℝ} (hX : 1 / 5 ≤ X) :
    |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X /
        deriv (Real.jacobiTheta₂Cos X) Y| ≤
      Real.pi * ((1 + Real.jacobiThetaNu X) / (1 + Real.jacobiThetaMu X)) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hmu_pos : 0 < 1 + Real.jacobiThetaMu X := by linarith [Real.jacobiThetaMu_nonneg X]
  have hnu_nn : 0 ≤ 1 + Real.jacobiThetaNu X := by linarith [Real.jacobiThetaNu_nonneg X]
  by_cases hsin : Real.sin (2 * Real.pi * Y) = 0
  · have h0 := Real.abs_deriv_jacobiTheta₂Cos_right_le_upperLarge hX0 Y
    rw [hsin, abs_zero, mul_zero] at h0
    rw [abs_nonpos_iff.mp h0, div_zero, abs_zero]; positivity
  · let S1 : ℝ := 1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
      Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
      (Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y))
    let S3 : ℝ := 1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
      Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
      (Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) / Real.sin (2 * Real.pi * Y))
    have hS1_eq : deriv (Real.jacobiTheta₂Cos X) Y =
        -4 * Real.pi * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) * S1 := by
      rw [Real.deriv_jacobiTheta₂Cos_right_eq_factor hX0 Y]
      have hfac : Real.sin (2 * Real.pi * Y) * S1 =
          Real.sin (2 * Real.pi * Y) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
            Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
            Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) := by
        dsimp only [S1]; rw [mul_add, mul_one, ← tsum_mul_left]
        congr 1; exact tsum_congr fun n ↦ by field_simp [hsin]
      rw [← hfac]; ring
    have hS3_eq : deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X =
        4 * Real.pi ^ 2 * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) * S3 := by
      rw [deriv_fst_deriv_jacobiTheta₂Cos_right_eq_factor hX0 Y]
      have hfac : Real.sin (2 * Real.pi * Y) * S3 =
          Real.sin (2 * Real.pi * Y) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 *
            Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
            Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) := by
        dsimp only [S3]; rw [mul_add, mul_one, ← tsum_mul_left]
        congr 1; exact tsum_congr fun n ↦ by field_simp [hsin]
      rw [← hfac]; ring
    have hS1_pos : 0 < S1 := by
      have hpre : 0 < 4 * Real.pi * Real.exp (-Real.pi * X) := by positivity
      have hsign := Real.deriv_jacobiTheta₂Cos_right_bounds_of_one_fifth_le hX Y
      have hpos_mu := Real.one_sub_jacobiThetaMu_pos hX
      rcases lt_or_gt_of_ne hsin with hneg | hpos
      · have hb := (hsign.2 hneg.le).1; rw [Real.jacobiThetaDerivLowerLarge_def, hS1_eq] at hb
        nlinarith [mul_neg_of_pos_of_neg hpre hneg]
      · have hb := (hsign.1 hpos.le).2; rw [Real.jacobiThetaDerivLowerLarge_def, hS1_eq] at hb
        nlinarith [mul_pos hpre hpos]
    have hquot : |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X /
        deriv (Real.jacobiTheta₂Cos X) Y| = Real.pi * (|S3| / S1) := by
      rw [hS3_eq, hS1_eq]
      have hfrac : (4 * Real.pi ^ 2 * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) * S3) /
          (-4 * Real.pi * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) * S1) =
          -(Real.pi * (S3 / S1)) := by
        generalize Real.sin (2 * Real.pi * Y) = s at hsin ⊢
        field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne', hsin, hS1_pos.ne']
      rw [hfrac, abs_neg, abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hS1_pos]
    rw [hquot]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rw [div_le_div_iff₀ hS1_pos hmu_pos]
    have hup := lemma24_one_upper_aux (Y := Y) hX
    have hlo := lemma24_one_lower_aux hX hsin
    rw [mul_comm |S3|, ← abs_of_pos hmu_pos, ← abs_mul, abs_le]
    exact ⟨by linarith, by linarith⟩

/-! ### 4. Poisson Cubic-to-Linear Moment Bound and Small-$X$ Mixed Quotients -/

private lemma tsum_int_eq_neg_nat_add_succ {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑' k : ℕ, (f (-(k : ℤ)) + f ((k : ℤ) + 1)) := by
  have hinl : Summable fun k : ℕ ↦ f (-(k : ℤ)) := hf.comp_injective fun _ _ h ↦ by omega
  have hinr : Summable fun k : ℕ ↦ f ((k : ℤ) + 1) := hf.comp_injective fun _ _ h ↦ by omega
  have hg := tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ f (-m))
    hinl (by simpa only [neg_neg] using hinr)
  have heq : (∑' n : ℤ, f (-n)) = ∑' n : ℤ, f n := (Equiv.neg ℤ).tsum_eq f
  rw [heq] at hg
  rw [hg]; simp only [neg_neg]; exact (hinl.tsum_add hinr).symm

private lemma tsum_int_eq_zero_add_pos_neg {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' k : ℕ, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
  have hinl : Summable fun k : ℕ ↦ f ((k : ℤ) + 1) := hf.comp_injective fun _ _ h ↦ by omega
  have hinr : Summable fun k : ℕ ↦ f (-((k : ℤ) + 1)) := hf.comp_injective fun _ _ h ↦ by omega
  rw [tsum_of_add_one_of_neg_add_one hinl hinr, add_comm _ (f 0), add_assoc, hinl.tsum_add hinr]

private lemma mul_exp_neg_le_two_mul_exp {a C : ℝ} (ha : 2 ≤ a) (hC : 1 / 2 ≤ C) :
    a * Real.exp (-C * a) ≤ 2 * Real.exp (-2 * C) := by
  have hexp_ge : 1 + C * (a - 2) ≤ Real.exp (C * (a - 2)) := by
    linarith [Real.add_one_le_exp (C * (a - 2))]
  have hle : a ≤ 2 * Real.exp (C * (a - 2)) := by nlinarith
  refine (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma poisson_moment_poly_anti {a c u v : ℝ}
    (hc : ∀ x : ℝ, u < x → 3 * x ^ 2 + c ≤ 2 * Real.pi * a * x ^ 2 * (x ^ 2 + c))
    (huv : u ≤ v) :
    (v ^ 3 + c * v) * Real.exp (-Real.pi * a * v ^ 2) ≤
      (u ^ 3 + c * u) * Real.exp (-Real.pi * a * u ^ 2) := by
  have hanti : AntitoneOn (fun x : ℝ ↦ (x ^ 3 + c * x) * Real.exp (-Real.pi * a * x ^ 2))
      (Ici u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici u) ?_ ?_ ?_
    · exact ((continuous_pow 3 |>.add (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).continuousOn
    · exact (((differentiable_pow 3).add (differentiable_id.const_mul c)).mul
        (((differentiable_pow 2).const_mul (-Real.pi * a)).exp)).differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 + c * t) (3 * x ^ 2 + c) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul c
        exact (hasDerivAt_pow 3 x).add h1
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * a * t ^ 2))
          ((-2 * Real.pi * a * x) * Real.exp (-Real.pi * a * x ^ 2)) x := by
        have harg : HasDerivAt (fun t : ℝ ↦ -Real.pi * a * t ^ 2) (-2 * Real.pi * a * x) x := by
          convert ((hasDerivAt_pow 2 x).const_mul (-Real.pi * a)) using 1; ring
        convert harg.exp using 1; ring
      have hd : HasDerivAt (fun t : ℝ ↦ (t ^ 3 + c * t) * Real.exp (-Real.pi * a * t ^ 2))
          ((3 * x ^ 2 + c) * Real.exp (-Real.pi * a * x ^ 2) +
            (x ^ 3 + c * x) * ((-2 * Real.pi * a * x) * Real.exp (-Real.pi * a * x ^ 2))) x :=
        hd1.mul hd2
      rw [hd.deriv]
      have hfac : (3 * x ^ 2 + c) * Real.exp (-Real.pi * a * x ^ 2) +
          (x ^ 3 + c * x) * ((-2 * Real.pi * a * x) * Real.exp (-Real.pi * a * x ^ 2)) =
          ((3 * x ^ 2 + c) - 2 * Real.pi * a * x ^ 2 * (x ^ 2 + c)) *
            Real.exp (-Real.pi * a * x ^ 2) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hc x hx]) (Real.exp_pos _).le
  exact hanti le_rfl huv huv

private lemma poisson_moment_g_anti {a u v : ℝ} (ha : 2 ≤ a) (hu : 3 / 4 ≤ u) (huv : u ≤ v) :
    (v ^ 3 - v / 4) * Real.exp (-Real.pi * a * v ^ 2) ≤
      (u ^ 3 - u / 4) * Real.exp (-Real.pi * a * u ^ 2) := by
  have h := poisson_moment_poly_anti (a := a) (c := -(1 / 4 : ℝ)) (fun x hx ↦ by
    have hpa : (12 : ℝ) ≤ 2 * Real.pi * a := by nlinarith [Real.pi_gt_three]
    have hx2 : (9 / 16 : ℝ) ≤ x ^ 2 := by nlinarith
    have hprod : 12 * (x ^ 2 * (x ^ 2 + -(1 / 4 : ℝ))) ≤
        (2 * Real.pi * a) * (x ^ 2 * (x ^ 2 + -(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right hpa (mul_nonneg (by linarith) (by linarith))
    nlinarith) huv
  have hv : v ^ 3 + -(1 / 4 : ℝ) * v = v ^ 3 - v / 4 := by ring
  have hu' : u ^ 3 + -(1 / 4 : ℝ) * u = u ^ 3 - u / 4 := by ring
  rwa [hv, hu'] at h

private lemma poisson_moment_h_anti {a u v : ℝ} (ha : 2 ≤ a) (hu : 1 / 2 ≤ u) (huv : u ≤ v) :
    (v ^ 3 + v / 4) * Real.exp (-Real.pi * a * v ^ 2) ≤
      (u ^ 3 + u / 4) * Real.exp (-Real.pi * a * u ^ 2) := by
  have h := poisson_moment_poly_anti (a := a) (c := (1 / 4 : ℝ)) (fun x hx ↦ by
    have hpa : (12 : ℝ) ≤ 2 * Real.pi * a := by nlinarith [Real.pi_gt_three]
    have hx2 : (1 / 4 : ℝ) ≤ x ^ 2 := by nlinarith
    have hprod : 12 * (x ^ 2 * (x ^ 2 + (1 / 4 : ℝ))) ≤
        (2 * Real.pi * a) * (x ^ 2 * (x ^ 2 + (1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right hpa (mul_nonneg (by linarith) (by linarith))
    nlinarith) huv
  have hv : v ^ 3 + (1 / 4 : ℝ) * v = v ^ 3 + v / 4 := by ring
  have hu' : u ^ 3 + (1 / 4 : ℝ) * u = u ^ 3 + u / 4 := by ring
  rwa [hv, hu'] at h

private lemma mul_exp_neg_pi_mul_le {a C D : ℝ} (ha : 2 ≤ a) (hC : 1 / 2 ≤ Real.pi * C)
    (hCD : C ≤ D) :
    a * Real.exp (-Real.pi * a * D) ≤ 2 * Real.exp (-2 * Real.pi * C) := by
  have hmono : Real.exp (-Real.pi * a * D) ≤ Real.exp (-(Real.pi * C) * a) := by
    rw [show -(Real.pi * C) * a = -(Real.pi * a * C) by ring,
      show -Real.pi * a * D = -(Real.pi * a * D) by ring]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hCD (by positivity)))
  exact (mul_le_mul_of_nonneg_left hmono (by linarith)).trans
    ((mul_exp_neg_le_two_mul_exp ha hC).trans_eq (by congr 2; ring))

private lemma poisson_moment_part_i {X Y : ℝ} (hX : 0 < X) (hXub : X ≤ 1 / 2)
    (hY0 : 0 < Y) (hY1 : Y < 1 / 2) :
    0 ≤ ∑' n : ℤ, ((1 / 4 : ℝ) * (Y - (n : ℝ)) - (Y - (n : ℝ)) ^ 3) *
      Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X) := by
  let a : ℝ := X⁻¹
  have ha : 2 ≤ a := by dsimp only [a]; rw [le_inv_comm₀ (by norm_num) hX]; linarith
  let g : ℝ → ℝ := fun u ↦ (u ^ 3 - u / 4) * Real.exp (-Real.pi * a * u ^ 2)
  let f : ℤ → ℝ := fun n ↦
    ((1 / 4 : ℝ) * (Y - (n : ℝ)) - (Y - (n : ℝ)) ^ 3) *
      Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X)
  have hf_eq : ∀ n : ℤ, f n = -g (Y - (n : ℝ)) := fun n ↦ by
    dsimp only [f, g, a]
    rw [show -Real.pi * (Y - (n : ℝ)) ^ 2 / X = -Real.pi * X⁻¹ * (Y - (n : ℝ)) ^ 2 by ring]; ring
  have hf_sum : Summable f := by
    have h1 := Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div 1 hX Y
    have h3 := Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div 3 hX Y
    refine (h3.sub (h1.mul_left (1 / 4 : ℝ))).congr fun n ↦ ?_
    dsimp only [f]; rw [show ((n : ℝ) - Y) ^ 2 = (Y - (n : ℝ)) ^ 2 by ring]; ring
  rcases le_or_gt Y (1 / 4 : ℝ) with hY_lo | hY_hi
  · rw [tsum_int_eq_zero_add_pos_neg hf_sum]
    have h0 : 0 ≤ f 0 := by
      dsimp only [f]; rw [Int.cast_zero, sub_zero,
        show 1 / 4 * Y - Y ^ 3 = Y * (1 / 4 - Y ^ 2) by ring]
      exact mul_nonneg (mul_nonneg hY0.le (by nlinarith only [hY0, hY_lo])) (Real.exp_pos _).le
    refine add_nonneg h0 (tsum_nonneg fun k ↦ ?_)
    rw [hf_eq, hf_eq]
    have hneg1 : -g (Y - (((k : ℤ) + 1 : ℤ) : ℝ)) = g (((k : ℝ) + 1) - Y) := by
      dsimp only [g]; push_cast; ring_nf
    have hneg2 : -g (Y - ((-((k : ℤ) + 1) : ℤ) : ℝ)) = -g (((k : ℝ) + 1) + Y) := by
      dsimp only [g]; push_cast; ring_nf
    rw [hneg1, hneg2]
    have hu : (3 / 4 : ℝ) ≤ ((k : ℝ) + 1) - Y := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle := poisson_moment_g_anti ha hu
      (by linarith : ((k : ℝ) + 1) - Y ≤ ((k : ℝ) + 1) + Y)
    dsimp only [g]; linarith
  · rw [tsum_int_eq_neg_nat_add_succ hf_sum]
    have hs_pair : Summable fun k : ℕ ↦ f (-(k : ℤ)) + f ((k : ℤ) + 1) :=
      (hf_sum.comp_injective fun _ _ h ↦ by omega).add
        (hf_sum.comp_injective fun _ _ h ↦ by omega)
    rw [hs_pair.tsum_eq_zero_add]
    let δ : ℝ := 1 / 2 - Y
    have hδ0 : 0 < δ := by dsimp only [δ]; linarith
    have hk0 : (3 / 16 : ℝ) * δ * Real.exp (-Real.pi * a * Y ^ 2) ≤ f 0 + f 1 := by
      have hf0 : f 0 = (1 / 4 * Y - Y ^ 3) * Real.exp (-Real.pi * a * Y ^ 2) := by
        dsimp only [f, a]; rw [Int.cast_zero, sub_zero,
          show -Real.pi * Y ^ 2 / X = -Real.pi * X⁻¹ * Y ^ 2 by ring]
      have hf1 : 0 ≤ f 1 := by
        rw [hf_eq, Int.cast_one, show -g (Y - 1) = g (1 - Y) by dsimp only [g]; ring_nf]
        dsimp only [g]
        rw [show (1 - Y) ^ 3 - (1 - Y) / 4 = (1 - Y) * ((1 - Y) ^ 2 - 1 / 4) by ring]
        exact mul_nonneg (mul_nonneg (by linarith) (by nlinarith only [hY1])) (Real.exp_pos _).le
      rw [hf0]
      have hpoly : (3 / 16 : ℝ) * δ ≤ 1 / 4 * Y - Y ^ 3 := by
        rw [show 1 / 4 * Y - Y ^ 3 = Y * (1 / 2 + Y) * δ by dsimp only [δ]; ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hY_hi]) hδ0.le
      linarith [mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-Real.pi * a * Y ^ 2)).le]
    let b : ℕ → ℝ := fun k ↦
      4 * Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 3 * (2 * ((k + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-2 * Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) / 2))
    have hb_step : ∀ k : ℕ, b (k + 1) ≤ (1 / 100 : ℝ) * b k := by
      intro k
      let m : ℝ := ((k + 1 : ℕ) : ℝ)
      have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_pos k
      have hm_eq : ((k + 1 + 1 : ℕ) : ℝ) = m + 1 := by dsimp only [m]; push_cast; ring
      have hpoly_rat : ((m + 1) + 1 / 2) ^ 3 * (2 * (m + 1) + 1) ≤
          (5 / 3 : ℝ) ^ 4 * ((m + 1 / 2) ^ 3 * (2 * m + 1)) := by
        have h1p : (m + 1 + 1 / 2) ^ 3 ≤ ((5 / 3 : ℝ) * (m + 1 / 2)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        exact (mul_le_mul h1p (by linarith : 2 * (m + 1) + 1 ≤ (5 / 3 : ℝ) * (2 * m + 1))
          (by linarith) (by positivity)).trans_eq (by ring)
      have hexp_rat : Real.exp (-2 * Real.pi * ((m + 1) ^ 2 + (m + 1) / 2)) ≤
          Real.exp (-2 * Real.pi * (m ^ 2 + m / 2)) * Real.exp (-Real.pi * 3) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith only [Real.pi_pos, hm1]
      have hprod : b (k + 1) ≤ ((5 / 3 : ℝ) ^ 4 * Real.exp (-Real.pi * 3)) * b k := by
        dsimp only [b]; rw [hm_eq,
          show 4 * Real.pi * (m + 1 + 1 / 2) ^ 3 * (2 * (m + 1) + 1) =
            4 * Real.pi * ((m + 1 + 1 / 2) ^ 3 * (2 * (m + 1) + 1)) by ring]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hpoly_rat (by positivity))
          hexp_rat (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      exact hprod.trans (mul_le_mul_of_nonneg_right
        (by linarith [exp_neg_pi_three_lt] : (5 / 3 : ℝ) ^ 4 * Real.exp (-Real.pi * 3) ≤ 1 / 100)
        (by dsimp only [b]; positivity))
    have hgeom := Real.summable_and_tsum_le_geom (a := b) (fun _ ↦ by dsimp only [b]; positivity)
      (by norm_num) (by norm_num) hb_step
    have hterm_bd : ∀ k : ℕ,
        -(δ * Real.exp (-Real.pi * a * Y ^ 2) * b k) ≤
          f (-((k + 1 : ℕ) : ℤ)) + f (((k + 1 : ℕ) : ℤ) + 1) := by
      intro k
      let m : ℝ := ((k + 1 : ℕ) : ℝ)
      have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_pos k
      let um : ℝ := m + Y
      let up : ℝ := m + 1 - Y
      have hum_pos : 0 < um := by dsimp only [um]; linarith
      have hum_lt_up : um < up := by dsimp only [um, up]; linarith
      have hterm_eq : f (-((k + 1 : ℕ) : ℤ)) + f (((k + 1 : ℕ) : ℤ) + 1) = -(g um - g up) := by
        rw [hf_eq, hf_eq]
        have h1 : Y - ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = um := by
          dsimp only [um, m]; push_cast; ring
        have h2 : -g (Y - ((((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) = g up := by
          dsimp only [g, up, m]; push_cast; ring_nf
        rw [h1, h2]; ring
      rw [hterm_eq, neg_le_neg_iff]
      have hpoly_le : um ^ 3 - um / 4 ≤ up ^ 3 - up / 4 := by
        have hfac : (up ^ 3 - up / 4) - (um ^ 3 - um / 4) =
            (up - um) * (up ^ 2 + up * um + um ^ 2 - 1 / 4) := by ring
        have hum1 : (1 : ℝ) ≤ um := by dsimp only [um]; linarith
        have hpos2 : 0 ≤ up ^ 2 + up * um + um ^ 2 - 1 / 4 := by
          nlinarith only [hum1, hum_lt_up]
        nlinarith only [hfac, hpos2, hum_lt_up]
      have hdiff_exp : g um - g up ≤
          um ^ 3 * Real.exp (-Real.pi * a * um ^ 2) *
            (1 - Real.exp (-Real.pi * a * (up ^ 2 - um ^ 2))) := by
        dsimp only [g]
        have hexp_fac : Real.exp (-Real.pi * a * up ^ 2) =
            Real.exp (-Real.pi * a * um ^ 2) * Real.exp (-Real.pi * a * (up ^ 2 - um ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_mono : Real.exp (-Real.pi * a * up ^ 2) ≤
            Real.exp (-Real.pi * a * um ^ 2) := by
          rw [show -Real.pi * a * up ^ 2 = -(Real.pi * a * up ^ 2) by ring,
            show -Real.pi * a * um ^ 2 = -(Real.pi * a * um ^ 2) by ring]
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith) hum_lt_up.le) (by positivity)))
        have h1 : (um ^ 3 - um / 4) * Real.exp (-Real.pi * a * um ^ 2) -
            (up ^ 3 - up / 4) * Real.exp (-Real.pi * a * up ^ 2) ≤
            (um ^ 3 - um / 4) * (Real.exp (-Real.pi * a * um ^ 2) -
              Real.exp (-Real.pi * a * up ^ 2)) := by
          linarith [mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos (-Real.pi * a * up ^ 2)).le]
        have h2 := mul_le_mul_of_nonneg_right (by linarith : um ^ 3 - um / 4 ≤ um ^ 3)
          (sub_nonneg.mpr hexp_mono)
        exact (h1.trans h2).trans_eq (by rw [hexp_fac]; ring)
      have h1sub : 1 - Real.exp (-Real.pi * a * (up ^ 2 - um ^ 2)) ≤
          Real.pi * a * (2 * δ * (2 * m + 1)) := by
        rw [show up ^ 2 - um ^ 2 = 2 * δ * (2 * m + 1) by dsimp only [um, up, δ]; ring]
        linarith [Real.add_one_le_exp (-Real.pi * a * (2 * δ * (2 * m + 1)))]
      have ha_exp : a * Real.exp (-Real.pi * a * (um ^ 2 - Y ^ 2)) ≤
          2 * Real.exp (-2 * Real.pi * (m ^ 2 + m / 2)) := by
        refine mul_exp_neg_pi_mul_le ha ?_ ?_
        · have hm2 : (3 / 2 : ℝ) ≤ m ^ 2 + m / 2 := by nlinarith only [hm1]
          linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le
            (by linarith : 0 ≤ m ^ 2 + m / 2)]
        · rw [show um ^ 2 - Y ^ 2 = m ^ 2 + 2 * m * Y by dsimp only [um]; ring]
          nlinarith only [hm1, hY_hi]
      have hum_ub : um ^ 3 ≤ (m + 1 / 2) ^ 3 :=
        pow_le_pow_left₀ hum_pos.le (by dsimp only [um]; linarith) 3
      have hexp_split : Real.exp (-Real.pi * a * um ^ 2) =
          Real.exp (-Real.pi * a * Y ^ 2) * Real.exp (-Real.pi * a * (um ^ 2 - Y ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc g um - g up
        _ ≤ um ^ 3 * Real.exp (-Real.pi * a * um ^ 2) *
              (Real.pi * a * (2 * δ * (2 * m + 1))) :=
            hdiff_exp.trans (mul_le_mul_of_nonneg_left h1sub (by positivity))
        _ = δ * Real.exp (-Real.pi * a * Y ^ 2) *
              (2 * Real.pi * um ^ 3 * (2 * m + 1) *
                (a * Real.exp (-Real.pi * a * (um ^ 2 - Y ^ 2)))) := by rw [hexp_split]; ring
        _ ≤ δ * Real.exp (-Real.pi * a * Y ^ 2) *
              (2 * Real.pi * (m + 1 / 2) ^ 3 * (2 * m + 1) *
                (2 * Real.exp (-2 * Real.pi * (m ^ 2 + m / 2)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hum_ub (by positivity)) (by linarith))
              ha_exp (by positivity) (by positivity)
        _ = δ * Real.exp (-Real.pi * a * Y ^ 2) * b k := by dsimp only [b, m]; ring
    have htail_sum : -(δ * Real.exp (-Real.pi * a * Y ^ 2) * (∑' k : ℕ, b k)) ≤
        ∑' k : ℕ, (f (-((k + 1 : ℕ) : ℤ)) + f (((k + 1 : ℕ) : ℤ) + 1)) := by
      have hle := Summable.tsum_le_tsum hterm_bd ((hgeom.1.mul_left _).neg)
        (hs_pair.comp_injective Nat.succ_injective)
      rwa [tsum_neg, tsum_mul_left] at hle
    have hb0_ub : b 0 ≤ 13 / 1000 := by
      have hexp : Real.exp (-2 * Real.pi * (((0 + 1 : ℕ) : ℝ) ^ 2 + ((0 + 1 : ℕ) : ℝ) / 2)) <
          1 / 10000 := by
        convert exp_neg_pi_three_lt using 2; norm_num; ring
      have hb0 : b 0 = (81 / 2 : ℝ) * Real.pi *
          Real.exp (-2 * Real.pi * (((0 + 1 : ℕ) : ℝ) ^ 2 + ((0 + 1 : ℕ) : ℝ) / 2)) := by
        dsimp only [b]; norm_num; ring
      rw [hb0]
      nlinarith only [Real.pi_pos, Real.pi_lt_d4, hexp, Real.exp_pos
        (-2 * Real.pi * (((0 + 1 : ℕ) : ℝ) ^ 2 + ((0 + 1 : ℕ) : ℝ) / 2))]
    have hsum_b_le : (∑' k : ℕ, b k) ≤ 3 / 16 := by
      have h1 := hgeom.2; norm_num at h1; linarith
    have hpos : 0 ≤ δ * Real.exp (-Real.pi * a * Y ^ 2) := by positivity
    have h0eq : f (-(0 : ℕ) : ℤ) + f ((0 : ℕ) + 1 : ℤ) = f 0 + f 1 := by norm_num
    rw [h0eq]; nlinarith only [hk0, htail_sum, hsum_b_le, hpos]

private lemma poisson_moment_part_ii_large_k0 {a Y : ℝ} (ha : 2 ≤ a)
    (hYlo : 1 / 10 ≤ Y) (hYhi : Y < 1 / 2) :
    ((1 - Y) ^ 3 + (1 - Y) / 4) * Real.exp (-Real.pi * a * (1 - Y) ^ 2) ≤
      (Y ^ 3 + Y / 4) * Real.exp (-Real.pi * a * Y ^ 2) := by
  let s : ℝ := 1 - 2 * Y
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s ≤ 4 / 5 := by dsimp only [s]; linarith
  have hexp_ge : (1 + 3 * s + (3 * s) ^ 2 / 2) ^ 2 ≤
      Real.exp (Real.pi * a * ((1 - Y) ^ 2 - Y ^ 2)) := by
    rw [show (1 - Y) ^ 2 - Y ^ 2 = s by dsimp only [s]; ring]
    have h1 : 1 + 3 * s + (3 * s) ^ 2 / 2 ≤ Real.exp (3 * s) := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * s) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have hpa : (6 : ℝ) ≤ Real.pi * a := by nlinarith [Real.pi_gt_three]
    calc (1 + 3 * s + (3 * s) ^ 2 / 2) ^ 2
      _ ≤ Real.exp (3 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (6 * s) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (Real.pi * a * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpa hs0.le)
  have hpoly : (1 - Y) ^ 3 + (1 - Y) / 4 ≤
      (Y ^ 3 + Y / 4) * (1 + 3 * s + (3 * s) ^ 2 / 2) ^ 2 := by
    let p : ℝ := s
    let q : ℝ := 4 / 5 - s
    have hp : 0 ≤ p := hs0.le
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have hbern :
        (Y ^ 3 + Y / 4) * (1 + 3 * s + (3 * s) ^ 2 / 2) ^ 2 - ((1 - Y) ^ 3 + (1 - Y) / 4) =
        p * (2789 / 8192 * p ^ 6 + 64925 / 4096 * p ^ 5 * q + 433575 / 8192 * p ^ 4 * q ^ 2 +
          157125 / 2048 * p ^ 3 * q ^ 3 + 416875 / 8192 * p ^ 2 * q ^ 4 +
          65625 / 4096 * p * q ^ 5 + 15625 / 8192 * q ^ 6) := by
      dsimp only [p, q, s]; ring
    have hnn : 0 ≤ p * (2789 / 8192 * p ^ 6 + 64925 / 4096 * p ^ 5 * q +
        433575 / 8192 * p ^ 4 * q ^ 2 + 157125 / 2048 * p ^ 3 * q ^ 3 +
        416875 / 8192 * p ^ 2 * q ^ 4 + 65625 / 4096 * p * q ^ 5 +
        15625 / 8192 * q ^ 6) := by positivity
    linarith
  have hmul := hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
  have hfac : Real.exp (Real.pi * a * ((1 - Y) ^ 2 - Y ^ 2)) *
      Real.exp (-Real.pi * a * (1 - Y) ^ 2) = Real.exp (-Real.pi * a * Y ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((1 - Y) ^ 3 + (1 - Y) / 4) * Real.exp (-Real.pi * a * (1 - Y) ^ 2)
    _ ≤ (Y ^ 3 + Y / 4) * Real.exp (Real.pi * a * ((1 - Y) ^ 2 - Y ^ 2)) *
          Real.exp (-Real.pi * a * (1 - Y) ^ 2) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (Y ^ 3 + Y / 4) * Real.exp (-Real.pi * a * Y ^ 2) := by rw [mul_assoc, hfac]

private lemma poisson_moment_part_ii {X Y : ℝ} (hX : 0 < X) (hXub : X ≤ 1 / 2)
    (hY0 : 0 < Y) (hY1 : Y < 1 / 2) :
    0 ≤ ∑' n : ℤ, ((1 / 4 : ℝ) * (Y - (n : ℝ)) + (Y - (n : ℝ)) ^ 3) *
      Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X) := by
  let a : ℝ := X⁻¹
  have ha : 2 ≤ a := by dsimp only [a]; rw [le_inv_comm₀ (by norm_num) hX]; linarith
  let h : ℝ → ℝ := fun u ↦ (u ^ 3 + u / 4) * Real.exp (-Real.pi * a * u ^ 2)
  let f : ℤ → ℝ := fun n ↦
    ((1 / 4 : ℝ) * (Y - (n : ℝ)) + (Y - (n : ℝ)) ^ 3) *
      Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X)
  have hf_eq : ∀ n : ℤ, f n = h (Y - (n : ℝ)) := fun n ↦ by
    dsimp only [f, h, a]
    rw [show -Real.pi * (Y - (n : ℝ)) ^ 2 / X = -Real.pi * X⁻¹ * (Y - (n : ℝ)) ^ 2 by ring]; ring
  have hf_sum : Summable f := by
    have h1 := Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div 1 hX Y
    have h3 := Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div 3 hX Y
    refine ((h3.add (h1.mul_left (1 / 4 : ℝ))).neg).congr fun n ↦ ?_
    dsimp only [f]; rw [show ((n : ℝ) - Y) ^ 2 = (Y - (n : ℝ)) ^ 2 by ring]; ring
  rcases le_or_gt (1 / 10 : ℝ) Y with hY_ge | hY_lt
  · rw [tsum_int_eq_neg_nat_add_succ hf_sum]
    refine tsum_nonneg fun k ↦ ?_
    rw [hf_eq, hf_eq]
    have h1 : Y - ((-(k : ℤ) : ℤ) : ℝ) = (k : ℝ) + Y := by push_cast; ring
    have h2 : h (Y - (((k : ℤ) + 1 : ℤ) : ℝ)) = -h ((k : ℝ) + 1 - Y) := by
      dsimp only [h]; push_cast; ring_nf
    rw [h1, h2]
    rcases k with _ | k
    · simp only [Nat.cast_zero, zero_add]
      have h0 := poisson_moment_part_ii_large_k0 ha hY_ge hY1
      dsimp only [h]; linarith
    · have hu : (1 / 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + Y := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith
      have hle := poisson_moment_h_anti ha hu
        (by linarith : ((k + 1 : ℕ) : ℝ) + Y ≤ ((k + 1 : ℕ) : ℝ) + 1 - Y)
      dsimp only [h]; linarith
  · rw [tsum_int_eq_zero_add_pos_neg hf_sum]
    have h0 : (1 / 4 : ℝ) * Y * Real.exp (-Real.pi * a * Y ^ 2) ≤ f 0 := by
      rw [hf_eq]; dsimp only [h]; rw [Int.cast_zero, sub_zero]
      have hY3 : 0 ≤ Y ^ 3 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    let b : ℕ → ℝ := fun k ↦
      8 * Real.pi * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 3 + ((k + 1 : ℕ) : ℝ) / 4) *
        Real.exp (-2 * Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) / 5))
    have hb_step : ∀ k : ℕ, b (k + 1) ≤ (1 / 100 : ℝ) * b k := by
      intro k
      let m : ℝ := ((k + 1 : ℕ) : ℝ)
      have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_pos k
      have hm_eq : ((k + 1 + 1 : ℕ) : ℝ) = m + 1 := by dsimp only [m]; push_cast; ring
      have hpoly_rat : (m + 1) * ((m + 1) ^ 3 + (m + 1) / 4) ≤ 16 * (m * (m ^ 3 + m / 4)) := by
        have hm3 : (m + 1) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        nlinarith only [hm1, hm3]
      have hexp_rat : Real.exp (-2 * Real.pi * ((m + 1) ^ 2 - (m + 1) / 5)) ≤
          Real.exp (-2 * Real.pi * (m ^ 2 - m / 5)) * Real.exp (-Real.pi * 3) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith only [Real.pi_pos, hm1]
      have hprod : b (k + 1) ≤ (16 * Real.exp (-Real.pi * 3)) * b k := by
        dsimp only [b]; rw [hm_eq,
          show 8 * Real.pi * (m + 1) * ((m + 1) ^ 3 + (m + 1) / 4) =
            8 * Real.pi * ((m + 1) * ((m + 1) ^ 3 + (m + 1) / 4)) by ring]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hpoly_rat (by positivity))
          hexp_rat (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      exact hprod.trans (mul_le_mul_of_nonneg_right
        (by linarith [exp_neg_pi_three_lt] : 16 * Real.exp (-Real.pi * 3) ≤ 1 / 100)
        (by dsimp only [b]; positivity))
    have hgeom := Real.summable_and_tsum_le_geom (a := b) (fun _ ↦ by dsimp only [b]; positivity)
      (by norm_num) (by norm_num) hb_step
    have hterm_bd : ∀ k : ℕ,
        -(Y * Real.exp (-Real.pi * a * Y ^ 2) * b k) ≤
          f ((k : ℤ) + 1) + f (-((k : ℤ) + 1)) := by
      intro k
      let m : ℝ := ((k + 1 : ℕ) : ℝ)
      have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_pos k
      let um : ℝ := m - Y
      let up : ℝ := m + Y
      have hum_pos : 0 < um := by dsimp only [um]; linarith
      have hum_lt_up : um < up := by dsimp only [um, up]; linarith
      have hterm_eq : f ((k : ℤ) + 1) + f (-((k : ℤ) + 1)) = -(h um - h up) := by
        rw [hf_eq, hf_eq]
        have h1 : h (Y - (((k : ℤ) + 1 : ℤ) : ℝ)) = -h um := by
          dsimp only [h, um, m]; push_cast; ring_nf
        have h2 : Y - ((-((k : ℤ) + 1) : ℤ) : ℝ) = up := by dsimp only [up, m]; push_cast; ring
        rw [h1, h2]; ring
      rw [hterm_eq, neg_le_neg_iff]
      have hpoly_le : um ^ 3 + um / 4 ≤ up ^ 3 + up / 4 := by
        have hfac : (up ^ 3 + up / 4) - (um ^ 3 + um / 4) =
            (up - um) * (up ^ 2 + up * um + um ^ 2 + 1 / 4) := by ring
        have hup0 : 0 ≤ up := by linarith
        have hpos2 : 0 ≤ up ^ 2 + up * um + um ^ 2 + 1 / 4 := by positivity
        nlinarith only [hfac, hum_lt_up, hpos2]
      have hdiff_exp : h um - h up ≤
          (um ^ 3 + um / 4) * Real.exp (-Real.pi * a * um ^ 2) *
            (1 - Real.exp (-Real.pi * a * (up ^ 2 - um ^ 2))) := by
        dsimp only [h]
        have hexp_fac : Real.exp (-Real.pi * a * up ^ 2) =
            Real.exp (-Real.pi * a * um ^ 2) * Real.exp (-Real.pi * a * (up ^ 2 - um ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : (um ^ 3 + um / 4) * Real.exp (-Real.pi * a * um ^ 2) -
            (up ^ 3 + up / 4) * Real.exp (-Real.pi * a * up ^ 2) ≤
            (um ^ 3 + um / 4) * (Real.exp (-Real.pi * a * um ^ 2) -
              Real.exp (-Real.pi * a * up ^ 2)) := by
          linarith [mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos (-Real.pi * a * up ^ 2)).le]
        exact h1.trans_eq (by rw [hexp_fac]; ring)
      have h1sub : 1 - Real.exp (-Real.pi * a * (up ^ 2 - um ^ 2)) ≤
          Real.pi * a * (4 * m * Y) := by
        rw [show up ^ 2 - um ^ 2 = 4 * m * Y by dsimp only [um, up]; ring]
        linarith [Real.add_one_le_exp (-Real.pi * a * (4 * m * Y))]
      have ha_exp : a * Real.exp (-Real.pi * a * (um ^ 2 - Y ^ 2)) ≤
          2 * Real.exp (-2 * Real.pi * (m ^ 2 - m / 5)) := by
        refine mul_exp_neg_pi_mul_le ha ?_ ?_
        · have hm2 : (4 / 5 : ℝ) ≤ m ^ 2 - m / 5 := by nlinarith only [hm1]
          linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le
            (by linarith : 0 ≤ m ^ 2 - m / 5)]
        · rw [show um ^ 2 - Y ^ 2 = m ^ 2 - 2 * m * Y by dsimp only [um]; ring]
          nlinarith only [hm1, hY_lt]
      have hum_poly : um ^ 3 + um / 4 ≤ m ^ 3 + m / 4 := by
        have h3 : um ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hum_pos.le (by dsimp only [um]; linarith) 3
        dsimp only [um]; linarith
      have hexp_split : Real.exp (-Real.pi * a * um ^ 2) =
          Real.exp (-Real.pi * a * Y ^ 2) * Real.exp (-Real.pi * a * (um ^ 2 - Y ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc h um - h up
        _ ≤ (um ^ 3 + um / 4) * Real.exp (-Real.pi * a * um ^ 2) *
              (Real.pi * a * (4 * m * Y)) :=
            hdiff_exp.trans (mul_le_mul_of_nonneg_left h1sub (by positivity))
        _ = Y * Real.exp (-Real.pi * a * Y ^ 2) *
              (4 * Real.pi * m * (um ^ 3 + um / 4) *
                (a * Real.exp (-Real.pi * a * (um ^ 2 - Y ^ 2)))) := by rw [hexp_split]; ring
        _ ≤ Y * Real.exp (-Real.pi * a * Y ^ 2) *
              (4 * Real.pi * m * (m ^ 3 + m / 4) *
                (2 * Real.exp (-2 * Real.pi * (m ^ 2 - m / 5)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hum_poly (by positivity))
              ha_exp (by positivity) (by positivity)
        _ = Y * Real.exp (-Real.pi * a * Y ^ 2) * b k := by dsimp only [b, m]; ring
    have htail_sum : -(Y * Real.exp (-Real.pi * a * Y ^ 2) * (∑' k : ℕ, b k)) ≤
        ∑' k : ℕ, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
      have hle := Summable.tsum_le_tsum hterm_bd ((hgeom.1.mul_left _).neg)
        ((hf_sum.comp_injective fun _ _ h ↦ by omega).add
          (hf_sum.comp_injective fun _ _ h ↦ by omega))
      rwa [tsum_neg, tsum_mul_left] at hle
    have hb0_ub : b 0 ≤ 21 / 100 := by
      have hexp : Real.exp (-2 * Real.pi * (((0 + 1 : ℕ) : ℝ) ^ 2 - ((0 + 1 : ℕ) : ℝ) / 5)) <
          33 / 5000 := by
        convert exp_neg_pi_eight_fifths_lt using 2; norm_num; ring
      have hb0 : b 0 = 10 * Real.pi *
          Real.exp (-2 * Real.pi * (((0 + 1 : ℕ) : ℝ) ^ 2 - ((0 + 1 : ℕ) : ℝ) / 5)) := by
        dsimp only [b]; norm_num; ring
      rw [hb0]
      nlinarith only [Real.pi_pos, Real.pi_lt_d4, hexp, Real.exp_pos
        (-2 * Real.pi * (((0 + 1 : ℕ) : ℝ) ^ 2 - ((0 + 1 : ℕ) : ℝ) / 5))]
    have hsum_b_le : (∑' k : ℕ, b k) ≤ 1 / 4 := by
      have h1 := hgeom.2; norm_num at h1; linarith
    have hpos : 0 ≤ Y * Real.exp (-Real.pi * a * Y ^ 2) := by positivity
    nlinarith only [h0, htail_sum, hsum_b_le, hpos]

/-- Uniform Poisson cubic-to-linear moment quotient bound
$\left|\frac{\sum_{n \in \mathbb{Z}} (n - Y)^3 e^{-\pi (n - Y)^2 / X}}
{\sum_{n \in \mathbb{Z}} (n - Y) e^{-\pi (n - Y)^2 / X}}\right| \le \frac{1}{4}$
for all $0 < X \le 1 / 2$ and $Y \in \mathbb{R}$. -/
theorem lemma26 {X : ℝ} (hX : 0 < X) (hXub : X ≤ 1 / 2) (Y : ℝ) :
    |(∑' n : ℤ, ((n : ℝ) - Y) ^ 3 * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) /
        (∑' n : ℤ, ((n : ℝ) - Y) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X))| ≤
      1 / 4 := by
  let S : ℕ → ℝ → ℝ := fun p y ↦
    ∑' n : ℤ, ((n : ℝ) - y) ^ p * Real.exp (-Real.pi * ((n : ℝ) - y) ^ 2 / X)
  have hS_shift : ∀ (p : ℕ) (y : ℝ) (m : ℤ), S p (y + (m : ℝ)) = S p y := fun p y m ↦ by
    dsimp only [S]; rw [← (Equiv.addRight m).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change (((n + m : ℤ) : ℝ) - (y + (m : ℝ))) ^ p *
        Real.exp (-Real.pi * (((n + m : ℤ) : ℝ) - (y + (m : ℝ))) ^ 2 / X) = _
    rw [Int.cast_add, add_sub_add_right_eq_sub]
  have hS_neg : ∀ (p : ℕ) (y : ℝ), S p (-y) = (-1 : ℝ) ^ p * S p y := fun p y ↦ by
    dsimp only [S]; rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, sub_neg_eq_add]
    have h1 : (-(n : ℝ) + y) ^ p = (-1 : ℝ) ^ p * ((n : ℝ) - y) ^ p := by
      rw [← mul_pow]; congr 1; ring
    rw [h1, show (-(n : ℝ) + y) ^ 2 = ((n : ℝ) - y) ^ 2 by ring]; ring
  have hIoo : ∀ y ∈ Ioo (0 : ℝ) (1 / 2), |S 3 y / S 1 y| ≤ 1 / 4 := by
    intro y hy
    have hsin : 0 < Real.sin (2 * Real.pi * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hy.1])
        (by nlinarith [Real.pi_pos, hy.2])
    have hderiv_neg := Real.deriv_jacobiTheta₂Cos_right_neg_of_pos_of_sin_pos hX hsin
    rw [Real.deriv_jacobiTheta₂Cos_right_eq_poisson_sub hX y] at hderiv_neg
    have hS1_neg : S 1 y < 0 := by
      have hpre : 0 < 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) := by positivity
      have : 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) * S 1 y < 0 := by
        simpa only [S, pow_one] using hderiv_neg
      nlinarith
    have hF1 : ∑' n : ℤ, (y - (n : ℝ)) * Real.exp (-Real.pi * (y - (n : ℝ)) ^ 2 / X) = -S 1 y := by
      dsimp only [S]; rw [← tsum_neg]
      exact tsum_congr fun n ↦ by
        rw [show (y - (n : ℝ)) ^ 2 = ((n : ℝ) - y) ^ 2 by ring, pow_one]; ring
    have hF3 : ∑' n : ℤ, (y - (n : ℝ)) ^ 3 * Real.exp (-Real.pi * (y - (n : ℝ)) ^ 2 / X) =
        -S 3 y := by
      dsimp only [S]; rw [← tsum_neg]
      exact tsum_congr fun n ↦ by rw [show (y - (n : ℝ)) ^ 2 = ((n : ℝ) - y) ^ 2 by ring]; ring
    have hs1 : Summable fun n : ℤ ↦
        (y - (n : ℝ)) * Real.exp (-Real.pi * (y - (n : ℝ)) ^ 2 / X) :=
      (Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div 1 hX y).neg.congr fun n ↦ by
        rw [show ((n : ℝ) - y) ^ 2 = (y - (n : ℝ)) ^ 2 by ring, pow_one]; ring
    have hs3 : Summable fun n : ℤ ↦
        (y - (n : ℝ)) ^ 3 * Real.exp (-Real.pi * (y - (n : ℝ)) ^ 2 / X) :=
      (Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div 3 hX y).neg.congr fun n ↦ by
        rw [show ((n : ℝ) - y) ^ 2 = (y - (n : ℝ)) ^ 2 by ring]; ring
    have hi' : 0 ≤ (1 / 4 : ℝ) * (-S 1 y) - (-S 3 y) := by
      rw [← hF1, ← hF3, ← tsum_mul_left, ← (hs1.mul_left (1 / 4 : ℝ)).tsum_sub hs3]
      exact (poisson_moment_part_i hX hXub hy.1 hy.2).trans_eq (tsum_congr fun n ↦ by ring)
    have hii' : 0 ≤ (1 / 4 : ℝ) * (-S 1 y) + (-S 3 y) := by
      rw [← hF1, ← hF3, ← tsum_mul_left, ← (hs1.mul_left (1 / 4 : ℝ)).tsum_add hs3]
      exact (poisson_moment_part_ii hX hXub hy.1 hy.2).trans_eq (tsum_congr fun n ↦ by ring)
    rw [abs_div, abs_of_neg hS1_neg, div_le_iff₀ (neg_pos.mpr hS1_neg), abs_le]
    exact ⟨by linarith, by linarith⟩
  have hgoal_eq : (∑' n : ℤ, ((n : ℝ) - Y) ^ 3 * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) /
      (∑' n : ℤ, ((n : ℝ) - Y) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) =
      S 3 Y / S 1 Y := by
    simp only [S, pow_one]
  rw [hgoal_eq]
  let y : ℝ := Int.fract Y
  have hy0 : 0 ≤ y := Int.fract_nonneg Y
  have hy1 : y < 1 := Int.fract_lt_one Y
  rw [(Int.fract_add_floor Y).symm, hS_shift 3 y ⌊Y⌋, hS_shift 1 y ⌊Y⌋]
  rcases lt_trichotomy y (1 / 2 : ℝ) with hlt | heq | hgt
  · rcases eq_or_lt_of_le hy0 with h0 | hy_pos
    · rw [← h0]
      have hS1_0 : S 1 0 = 0 := by have h := hS_neg 1 0; rw [neg_zero] at h; linarith
      rw [hS1_0, div_zero, abs_zero]; norm_num
    · exact hIoo y ⟨hy_pos, hlt⟩
  · rw [heq]
    have hS1_half : S 1 (1 / 2) = 0 := by
      have hd := Real.deriv_jacobiTheta₂Cos_right_half hX
      rw [Real.deriv_jacobiTheta₂Cos_right_eq_poisson_sub hX (1 / 2)] at hd
      have hpre : 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) ≠ 0 := by positivity
      have hmul : 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) * S 1 (1 / 2) = 0 := by
        simpa only [S, pow_one] using hd
      exact (mul_eq_zero.mp hmul).resolve_left hpre
    rw [hS1_half, div_zero, abs_zero]; norm_num
  · let y' : ℝ := 1 - y
    have hy' : y' ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hsym : ∀ p : ℕ, S p y = (-1 : ℝ) ^ p * S p y' := fun p ↦ by
      rw [show y = -y' + ((1 : ℤ) : ℝ) by dsimp only [y']; push_cast; ring,
        hS_shift p (-y') 1, hS_neg p y']
    rw [hsym 3, hsym 1, show ((-1 : ℝ) ^ 3 * S 3 y') / ((-1 : ℝ) ^ 1 * S 1 y') =
      S 3 y' / S 1 y' by norm_num]
    exact hIoo y' hy'

/-- Small-$X$ ($0 < X \le 1 / 2$) mixed-to-first-derivative quotient bound at $k = 1$:
$|\vartheta_{XY}(X; Y) / \vartheta_Y(X; Y)| \le \frac{3}{2} X^{-1} (1 + \frac{\pi}{6} X^{-1})$. -/
theorem lemma25_one {X : ℝ} (hX : 0 < X) (hXub : X ≤ 1 / 2) (Y : ℝ) :
    |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X /
        deriv (Real.jacobiTheta₂Cos X) Y| ≤
      (3 / 2 : ℝ) * X⁻¹ * (1 + (Real.pi / 6) * X⁻¹) := by
  let S1 : ℝ := ∑' n : ℤ, ((n : ℝ) - Y) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)
  let S3 : ℝ := ∑' n : ℤ, ((n : ℝ) - Y) ^ 3 * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)
  by_cases hS1 : S1 = 0
  · have hd : deriv (Real.jacobiTheta₂Cos X) Y = 0 := by
      rw [Real.deriv_jacobiTheta₂Cos_right_eq_poisson_sub hX Y]
      change 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) * S1 = 0; rw [hS1, mul_zero]
    rw [hd, div_zero, abs_zero]; positivity
  · have hq : deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) Y) X /
        deriv (Real.jacobiTheta₂Cos X) Y =
        -(3 / 2 : ℝ) * X⁻¹ * (1 - (2 * Real.pi / (3 * X)) * (S3 / S1)) := by
      rw [Real.deriv_left_deriv_jacobiTheta₂Cos_right_eq_poisson hX Y,
        Real.deriv_jacobiTheta₂Cos_right_eq_poisson_sub hX Y]
      change (Real.pi * X ^ (-(7 / 2 : ℝ)) * (-3 * X * S1 + 2 * Real.pi * S3)) /
          (2 * Real.pi * X ^ (-(3 / 2 : ℝ)) * S1) = _
      have hr : X ^ (-(3 / 2 : ℝ)) = X ^ (-(7 / 2 : ℝ)) * X ^ 2 := by
        calc X ^ (-(3 / 2 : ℝ)) = X ^ (-(7 / 2 : ℝ) + 2) := by norm_num
          _ = X ^ (-(7 / 2 : ℝ)) * X ^ (2 : ℝ) := Real.rpow_add hX _ _
          _ = X ^ (-(7 / 2 : ℝ)) * X ^ 2 := by rw [Real.rpow_two]
      rw [hr]
      have hr_ne : X ^ (-(7 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hX _).ne'
      field_simp [Real.pi_ne_zero, hr_ne, hX.ne', hS1]; ring
    rw [hq, show -(3 / 2 : ℝ) * X⁻¹ * (1 - (2 * Real.pi / (3 * X)) * (S3 / S1)) =
        -((3 / 2 : ℝ) * X⁻¹) * (1 - (2 * Real.pi / (3 * X)) * (S3 / S1)) by ring,
      abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * X⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h26 : |S3 / S1| ≤ 1 / 4 := lemma26 hX hXub Y
    have hcoef_pos : 0 < 2 * Real.pi / (3 * X) := by positivity
    calc |1 - (2 * Real.pi / (3 * X)) * (S3 / S1)|
      _ ≤ |1| + |(2 * Real.pi / (3 * X)) * (S3 / S1)| := abs_sub _ _
      _ = 1 + (2 * Real.pi / (3 * X)) * |S3 / S1| := by
          rw [abs_one, abs_mul, abs_of_pos hcoef_pos]
      _ ≤ 1 + (2 * Real.pi / (3 * X)) * (1 / 4) := by
          gcongr
      _ = 1 + (Real.pi / 6) * X⁻¹ := by field_simp [hX.ne']; ring

/-- Small-$X$ ($0 < X \le 1 / 2$) mixed-to-first-derivative quotient bound for any $k \ge 1$:
$|\vartheta_{XY}(X; k Y) / \vartheta_Y(X; Y)| \le
\frac{3 k}{2 \pi} X^{-1} (1 + \frac{\pi}{6} X^{-1}) e^{\pi / (4 X)}$. -/
theorem lemma25 {X Y : ℝ} (hX : 0 < X) (hXub : X ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    |deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) ((k : ℝ) * Y)) X /
        deriv (Real.jacobiTheta₂Cos X) Y| ≤
      (3 * (k : ℝ) / (2 * Real.pi)) * X⁻¹ * (1 + (Real.pi / 6) * X⁻¹) *
        Real.exp (Real.pi / (4 * X)) := by
  have hXpi : X < Real.pi / (Real.pi + 2) :=
    lt_of_le_of_lt hXub (by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith [Real.pi_pos])]; linarith [Real.pi_gt_three])
  by_cases hdy : deriv (Real.jacobiTheta₂Cos X) ((k : ℝ) * Y) = 0
  · have hsin_k : Real.sin (2 * Real.pi * ((k : ℝ) * Y)) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact hdy.not_gt (Real.deriv_jacobiTheta₂Cos_right_pos_of_pos_of_sin_neg hX hneg)
      · exact hdy.not_lt (Real.deriv_jacobiTheta₂Cos_right_neg_of_pos_of_sin_pos hX hpos)
    have h0 := abs_deriv_fst_deriv_snd_le hX ((k : ℝ) * Y)
    rw [hsin_k, abs_zero, mul_zero] at h0
    rw [abs_nonpos_iff.mp h0, zero_div, abs_zero]; positivity
  · have hsplit : deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) ((k : ℝ) * Y)) X /
        deriv (Real.jacobiTheta₂Cos X) Y =
        (deriv (fun t : ℝ ↦ deriv (Real.jacobiTheta₂Cos t) ((k : ℝ) * Y)) X /
          deriv (Real.jacobiTheta₂Cos X) ((k : ℝ) * Y)) *
        (deriv (Real.jacobiTheta₂Cos X) ((k : ℝ) * Y) / deriv (Real.jacobiTheta₂Cos X) Y) := by
      field_simp [hdy]
    rw [hsplit, abs_mul]
    exact (mul_le_mul (lemma25_one hX hXub ((k : ℝ) * Y)) (lemma23_small hX hXpi hk (Y := Y))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-! ### 5. Trigonometric Quotient Derivative Bound and Sharpness -/

/-- Uniform trigonometric derivative quotient bound
$\left|\frac{1}{\sin(2\pi Y)} \left(\frac{\sin(2 n \pi Y)}{\sin(2 \pi Y)}\right)'\right|
\le \frac{2 \pi}{3} (n - 1) n (n + 1)$ for every $n \ge 1$ and $Y \in \mathbb{R}$. -/
theorem lemma27 {n : ℕ} (hn : 1 ≤ n) (Y : ℝ) :
    |deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y)) Y /
        Real.sin (2 * Real.pi * Y)| ≤
      (2 * Real.pi / 3) * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) :=
  Real.abs_deriv_sin_nat_mul_div_sin_div_sin_le hn Y

private lemma deriv_sin_nat_mul_div_sin_div_sin_succ (n : ℕ) {Y : ℝ}
    (hY : Real.sin (2 * Real.pi * Y) ≠ 0) :
    deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) /
        Real.sin (2 * Real.pi * y)) Y / Real.sin (2 * Real.pi * Y) =
      Real.cos (2 * Real.pi * Y) *
          (deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) /
              Real.sin (2 * Real.pi * y)) Y / Real.sin (2 * Real.pi * Y)) -
        2 * Real.pi * ((n : ℝ) + 1) *
          (Real.sin (2 * Real.pi * (n : ℝ) * Y) / Real.sin (2 * Real.pi * Y)) := by
  have hsin_nz : ∀ᶠ y in 𝓝 Y, Real.sin (2 * Real.pi * y) ≠ 0 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt).eventually_ne hY
  have heq : (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) /
        Real.sin (2 * Real.pi * y)) =ᶠ[𝓝 Y]
      fun y : ℝ ↦ Real.cos (2 * Real.pi * y) *
          (Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y)) +
        Real.cos (2 * Real.pi * (n : ℝ) * y) := by
    filter_upwards [hsin_nz] with y hy
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y =
      2 * Real.pi * (n : ℝ) * y + 2 * Real.pi * y by push_cast; ring, Real.sin_add]
    field_simp [hy]
  rw [heq.deriv_eq]
  have hdcos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))
      (-2 * Real.pi * Real.sin (2 * Real.pi * Y)) Y := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) Y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id Y).const_mul (2 * Real.pi)
    convert h1.cos using 1; ring
  have hdcosn : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * (n : ℝ) * y))
      (-2 * Real.pi * (n : ℝ) * Real.sin (2 * Real.pi * (n : ℝ) * Y)) Y := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (n : ℝ) * y) (2 * Real.pi * (n : ℝ)) Y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id Y).const_mul (2 * Real.pi * (n : ℝ))
    convert h1.cos using 1; ring
  have hdn : HasDerivAt
      (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y))
      (deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) /
        Real.sin (2 * Real.pi * y)) Y) Y :=
    (Real.differentiableAt_sin_nat_mul_div_sin n hY).hasDerivAt
  have htot : HasDerivAt
      (fun y : ℝ ↦ Real.cos (2 * Real.pi * y) *
          (Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y)) +
        Real.cos (2 * Real.pi * (n : ℝ) * y))
      ((-2 * Real.pi * Real.sin (2 * Real.pi * Y)) *
          (Real.sin (2 * Real.pi * (n : ℝ) * Y) / Real.sin (2 * Real.pi * Y)) +
        Real.cos (2 * Real.pi * Y) *
          deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) /
            Real.sin (2 * Real.pi * y)) Y +
        (-2 * Real.pi * (n : ℝ) * Real.sin (2 * Real.pi * (n : ℝ) * Y))) Y :=
    (hdcos.mul hdn).add hdcosn
  rw [htot.deriv]
  field_simp [hY]; ring

private lemma tendsto_sin_nat_mul_div_sin_half_int (n : ℕ) (k : ℤ) :
    Tendsto (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y))
      (𝓝[≠] ((k : ℝ) / 2)) (𝓝 ((-1 : ℝ) ^ (k * (n - 1 : ℤ)) * (n : ℝ))) := by
  let y₀ : ℝ := (k : ℝ) / 2
  have hsin_y0 : Real.sin (2 * Real.pi * y₀) = 0 := by
    rw [show 2 * Real.pi * y₀ = (k : ℝ) * Real.pi by dsimp only [y₀]; ring, Real.sin_int_mul_pi]
  have hsin_ny0 : Real.sin (2 * Real.pi * (n : ℝ) * y₀) = 0 := by
    rw [show 2 * Real.pi * (n : ℝ) * y₀ = (((k * n : ℤ) : ℝ) * Real.pi) by
      dsimp only [y₀]; push_cast; ring, Real.sin_int_mul_pi]
  have hcos_y0 : Real.cos (2 * Real.pi * y₀) = (-1 : ℝ) ^ k := by
    rw [show 2 * Real.pi * y₀ = (k : ℝ) * Real.pi by dsimp only [y₀]; ring, Real.cos_int_mul_pi]
  have hcos_ny0 : Real.cos (2 * Real.pi * (n : ℝ) * y₀) = (-1 : ℝ) ^ (k * (n : ℤ)) := by
    rw [show 2 * Real.pi * (n : ℝ) * y₀ = (((k * (n : ℤ) : ℤ) : ℝ) * Real.pi) by
      dsimp only [y₀]; push_cast; ring, Real.cos_int_mul_pi]
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y))
      (2 * Real.pi * (n : ℝ) * (-1 : ℝ) ^ (k * (n : ℤ))) y₀ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (n : ℝ) * y) (2 * Real.pi * (n : ℝ)) y₀ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y₀).const_mul (2 * Real.pi * (n : ℝ))
    convert h1.sin using 1; rw [hcos_ny0]; ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * y))
      (2 * Real.pi * (-1 : ℝ) ^ k) y₀ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) y₀ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y₀).const_mul (2 * Real.pi)
    convert h1.sin using 1; rw [hcos_y0]; ring
  have hne : 2 * Real.pi * (-1 : ℝ) ^ k ≠ 0 :=
    mul_ne_zero (by positivity) (zpow_ne_zero k (by norm_num))
  have hdiv := (hasDerivAt_iff_tendsto_slope.mp hd1).div
    (hasDerivAt_iff_tendsto_slope.mp hd2) hne
  have hlim_eq : (2 * Real.pi * (n : ℝ) * (-1 : ℝ) ^ (k * (n : ℤ))) /
      (2 * Real.pi * (-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k * ((n : ℤ) - 1)) * (n : ℝ) := by
    have hpow : (-1 : ℝ) ^ (k * (n : ℤ)) / (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k * ((n : ℤ) - 1)) := by
      rw [← zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)]; congr 1; ring
    calc (2 * Real.pi * (n : ℝ) * (-1 : ℝ) ^ (k * (n : ℤ))) / (2 * Real.pi * (-1 : ℝ) ^ k)
      _ = ((-1 : ℝ) ^ (k * (n : ℤ)) / (-1 : ℝ) ^ k) * (n : ℝ) := by
          field_simp [Real.pi_ne_zero, zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]
      _ = (-1 : ℝ) ^ (k * ((n : ℤ) - 1)) * (n : ℝ) := by rw [hpow]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  dsimp only [Pi.div_apply]
  rw [slope_def_field, slope_def_field, hsin_ny0, hsin_y0, sub_zero, sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hy)]

private lemma eventually_sin_two_pi_ne_zero_nhdsWithin_half_int (k : ℤ) :
    ∀ᶠ y in 𝓝[≠] ((k : ℝ) / 2), Real.sin (2 * Real.pi * y) ≠ 0 := by
  let y₀ : ℝ := (k : ℝ) / 2
  have hmem : Ioo (y₀ - 1 / 4) (y₀ + 1 / 4) ∈ 𝓝 y₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy hne
  have hshift : Real.sin (2 * Real.pi * y) =
      (-1 : ℝ) ^ k * Real.sin (2 * Real.pi * (y - y₀)) := by
    rw [show 2 * Real.pi * y = 2 * Real.pi * (y - y₀) + (k : ℝ) * Real.pi by dsimp only [y₀]; ring,
      Real.sin_add_int_mul_pi, mul_comm]
  rw [hshift]
  refine mul_ne_zero (zpow_ne_zero k (by norm_num)) ?_
  have hne' : y - y₀ ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hpos : 0 < Real.sin (2 * Real.pi * (y₀ - y)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hy.1])
    have : Real.sin (2 * Real.pi * (y - y₀)) = -Real.sin (2 * Real.pi * (y₀ - y)) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, hy.2])).ne'

private lemma tendsto_deriv_sin_nat_mul_div_sin_div_sin_half_int {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    Tendsto
      (fun y : ℝ ↦
        deriv (fun t : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * t) / Real.sin (2 * Real.pi * t)) y /
          Real.sin (2 * Real.pi * y))
      (𝓝[≠] ((k : ℝ) / 2))
      (𝓝 (-((-1 : ℝ) ^ (k * ((n : ℤ) - 2))) *
        ((2 * Real.pi / 3) * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)))) := by
  induction n, hn using Nat.le_induction with
  | base =>
      have hev : (fun y : ℝ ↦
          deriv (fun t : ℝ ↦ Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) * t) /
            Real.sin (2 * Real.pi * t)) y / Real.sin (2 * Real.pi * y)) =ᶠ[𝓝[≠] ((k : ℝ) / 2)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_sin_two_pi_ne_zero_nhdsWithin_half_int k] with y hy
        have hsin_nz : ∀ᶠ t in 𝓝 y, Real.sin (2 * Real.pi * t) ≠ 0 :=
          ((Real.continuous_sin.comp
            (continuous_const.mul continuous_id)).continuousAt).eventually_ne hy
        have h1 : (fun t : ℝ ↦ Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) * t) /
            Real.sin (2 * Real.pi * t)) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
          filter_upwards [hsin_nz] with t ht; simp [ht]
        rw [h1.deriv_eq, deriv_const', zero_div]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with y hy; rw [hy]; push_cast; ring
  | succ m hm ih =>
      have hcos : Tendsto (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))
          (𝓝[≠] ((k : ℝ) / 2)) (𝓝 ((-1 : ℝ) ^ k)) := by
        have hc : ContinuousAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) ((k : ℝ) / 2) :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
        have hval : Real.cos (2 * Real.pi * ((k : ℝ) / 2)) = (-1 : ℝ) ^ k := by
          rw [show 2 * Real.pi * ((k : ℝ) / 2) = (k : ℝ) * Real.pi by ring, Real.cos_int_mul_pi]
        rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hcomb := (hcos.mul ih).sub
        ((tendsto_sin_nat_mul_div_sin_half_int m k).const_mul (2 * Real.pi * ((m : ℝ) + 1)))
      have hlim : (-1 : ℝ) ^ k * (-((-1 : ℝ) ^ (k * ((m : ℤ) - 2))) *
            ((2 * Real.pi / 3) * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1))) -
          2 * Real.pi * ((m : ℝ) + 1) * ((-1 : ℝ) ^ (k * ((m : ℤ) - 1)) * (m : ℝ)) =
          -((-1 : ℝ) ^ (k * (((m + 1 : ℕ) : ℤ) - 2))) *
            ((2 * Real.pi / 3) * (((m + 1 : ℕ) : ℝ) - 1) * ((m + 1 : ℕ) : ℝ) *
              (((m + 1 : ℕ) : ℝ) + 1)) := by
        have hpow1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k * ((m : ℤ) - 2)) =
            (-1 : ℝ) ^ (k * ((m : ℤ) - 1)) := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; congr 1; ring
        have hpow2 : (-1 : ℝ) ^ (k * (((m + 1 : ℕ) : ℤ) - 2)) =
            (-1 : ℝ) ^ (k * ((m : ℤ) - 1)) := by congr 1; push_cast; ring
        rw [hpow2, show (-1 : ℝ) ^ k * (-((-1 : ℝ) ^ (k * ((m : ℤ) - 2))) *
              ((2 * Real.pi / 3) * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1))) =
            -(((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k * ((m : ℤ) - 2))) *
              ((2 * Real.pi / 3) * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1))) by ring, hpow1]
        push_cast; ring
      rw [hlim] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_sin_two_pi_ne_zero_nhdsWithin_half_int k] with y hy
      exact (deriv_sin_nat_mul_div_sin_div_sin_succ m hy).symm

/-- Sharpness of the trigonometric derivative quotient bound: as $Y \to k / 2$ ($Y \neq k / 2$,
$k \in \mathbb{Z}$), $\left|\frac{1}{\sin(2\pi Y)} \left(\frac{\sin(2 n \pi Y)}{\sin(2 \pi Y)}
\right)'\right| \to \frac{2 \pi}{3} (n - 1) n (n + 1)$. -/
theorem lemma27_sharp_tendsto {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    Tendsto
      (fun y : ℝ ↦
        |deriv (fun t : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * t) / Real.sin (2 * Real.pi * t)) y /
          Real.sin (2 * Real.pi * y)|)
      (𝓝[≠] ((k : ℝ) / 2))
      (𝓝 ((2 * Real.pi / 3) * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1))) := by
  have h := (tendsto_deriv_sin_nat_mul_div_sin_div_sin_half_int hn k).abs
  have habs : |-((-1 : ℝ) ^ (k * ((n : ℤ) - 2))) *
      ((2 * Real.pi / 3) * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1))| =
      (2 * Real.pi / 3) * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_mul, abs_neg, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_nonneg (by positivity)]
  rwa [habs] at h

end Papers.arxiv_2302_05042

end
