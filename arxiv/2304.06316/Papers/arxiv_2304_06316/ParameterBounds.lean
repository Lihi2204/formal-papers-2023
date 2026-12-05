module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.AnalyticSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Circle-Method Parameter Bounds, Sine Sums, and Error Constants

This module proves the elementary parameter inequalities, Ciolan's inverse-sine harmonic bound,
the logarithmic growth bound, and the explicit $k = 3$ error-series bounds from Sections 4--5 of
`main.tex` (`arXiv:2304.06316v1`) under standard Lean axioms:

1. **Exponent Bounds (`\eqref{delta+}`, `\eqref{delta-}`, Section 4)**:
   - `Papers.«arxiv-2304.06316».reducedC1_pos_and_le`,
     `Papers.«arxiv-2304.06316».deltaPlus_le_k_div`,
     `Papers.«arxiv-2304.06316».deltaMinus_lt_k_div`,
     `Papers.«arxiv-2304.06316».deltaMinus_lt_deltaPlus_zero`,
     `Papers.«arxiv-2304.06316».deltaPlus_le_deltaZero_reduced`,
     `Papers.«arxiv-2304.06316».deltaPlus_le_deltaZero`,
     `Papers.«arxiv-2304.06316».deltaMinus_lt_deltaZero`,
     `Papers.«arxiv-2304.06316».deltaPlus_antitone_r`,
     `Papers.«arxiv-2304.06316».deltaMinus_antitone_r`,
     `Papers.«arxiv-2304.06316».lt_kc_div_of_deltaPlus_pos`,
     `Papers.«arxiv-2304.06316».lt_kc_div_of_deltaMinus_pos`,
     `Papers.«arxiv-2304.06316».finite_deltaPlus_pos`,
     `Papers.«arxiv-2304.06316».finite_deltaMinus_pos`,
     `Papers.«arxiv-2304.06316».card_filter_deltaPlus_pos_le`,
     `Papers.«arxiv-2304.06316».card_filter_deltaMinus_pos_le`,
     `Papers.«arxiv-2304.06316».deltaZero_pos`,
     `Papers.«arxiv-2304.06316».deltaZero_three_le`, and
     `Papers.«arxiv-2304.06316».sqrt_two_mul_deltaZero_div_three_gt`.
2. **Ciolan's Inverse-Sine Sum (`\eqref{sin}`) and Logarithmic Bound (`\eqref{b-log}`)**:
   - `Papers.«arxiv-2304.06316».mul_one_sub_pi_sq_div_le_sin`,
     `Papers.«arxiv-2304.06316».sum_inv_abs_sin_le`, and
     `Papers.«arxiv-2304.06316».one_add_log_div_pi_lt`.
3. **Explicit Error Constants $c_1, c_2, c_3$ and `errFunc3` (`L950`, `L1293--1300`)**:
   - `Papers.«arxiv-2304.06316».constC1`, `Papers.«arxiv-2304.06316».constC2`,
     `Papers.«arxiv-2304.06316».constC3`, `Papers.«arxiv-2304.06316».errFunc3`,
     `Papers.«arxiv-2304.06316».norm_qPochhammerInf_inv_pow_sub_one_le_constC1`,
     `Papers.«arxiv-2304.06316».constC1_three_lt`, `Papers.«arxiv-2304.06316».constC2_lt`,
     `Papers.«arxiv-2304.06316».constC3_lt`, and
     `Papers.«arxiv-2304.06316».errFunc3_lt`.

## Main declarations

- `Papers.«arxiv-2304.06316».deltaPlus_le_k_div`, `Papers.«arxiv-2304.06316».deltaMinus_lt_k_div`
- `Papers.«arxiv-2304.06316».deltaPlus_le_deltaZero`,
  `Papers.«arxiv-2304.06316».deltaMinus_lt_deltaZero`
- `Papers.«arxiv-2304.06316».finite_deltaPlus_pos`,
  `Papers.«arxiv-2304.06316».finite_deltaMinus_pos`
- `Papers.«arxiv-2304.06316».card_filter_deltaPlus_pos_le`,
  `Papers.«arxiv-2304.06316».card_filter_deltaMinus_pos_le`
- `Papers.«arxiv-2304.06316».deltaZero_pos`,
  `Papers.«arxiv-2304.06316».sqrt_two_mul_deltaZero_div_three_gt`
- `Papers.«arxiv-2304.06316».sum_inv_abs_sin_le`, `Papers.«arxiv-2304.06316».one_add_log_div_pi_lt`
- `Papers.«arxiv-2304.06316».constC1`, `Papers.«arxiv-2304.06316».constC2`,
  `Papers.«arxiv-2304.06316».constC3`, `Papers.«arxiv-2304.06316».errFunc3`
- `Papers.«arxiv-2304.06316».norm_qPochhammerInf_inv_pow_sub_one_le_constC1`
- `Papers.«arxiv-2304.06316».constC1_three_lt`, `Papers.«arxiv-2304.06316».constC2_lt`,
  `Papers.«arxiv-2304.06316».constC3_lt`, `Papers.«arxiv-2304.06316».errFunc3_lt`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - `L802`, `L841--858`: `deltaPlus_le_k_div`, `deltaMinus_lt_k_div`, `deltaPlus_le_deltaZero`,
    `deltaMinus_lt_deltaZero`, `sqrt_two_mul_deltaZero_div_three_gt`.
  - `\eqref{sin}` (`L897`), `L916`: `sum_inv_abs_sin_le`, `card_filter_deltaPlus_pos_le`,
    `card_filter_deltaMinus_pos_le`.
  - `\eqref{b-log}` (`L1267`): `one_add_log_div_pi_lt`.
  - Lemma `\ref{b-error-1}` (`L950--962`) & Lemma `\ref{lem-bound-error}` (`L1293--1300`):
    `constC1`, `constC2`, `constC3`, `errFunc3`, `constC1_three_lt`, `constC2_lt`,
    `constC3_lt`, `errFunc3_lt`.

## Formalization notes

In `main.tex` (`L916`, `L1275`), the count of $r \ge 0$ with $\delta_{\beta, c, p, r, k}^j > 0$
is bounded by $k c / 24$; this fails by $< 1$ (e.g., $k = 3, c = 3, l = 1, r = 0$ gives
count $1 > 3 / 8$). The sharp bound is `Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24)` (`< k c /
24 + 1`). In `main.tex` (`L1293`), the printed numerical bounds $c_2 < 0.0085$ and $c_3 < 0.00002$
underestimate the true sums $c_2 \approx 0.04525 < 0.046$ and $c_3 \approx 8.435 \times 10^{-5} <
10^{-4}$; the true bounds proved here (`constC1_three_lt`, `constC2_lt`, `constC3_lt`) still imply
`errFunc3 c < 23.56 * c + 0.035` (`errFunc3_lt`).
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Filter Finset
open scoped BigOperators Real

/-! ### 1. Parameter Bounds on $\delta_{a, c, p, r, k}^\pm$ and $\delta_0(c, k)$ -/

/-- Basic bounds `1 ≤ reducedC1 p c ≤ c` when `0 < c`, and `1 < reducedC1 p c` when `¬ c ∣ p`. -/
theorem reducedC1_pos_and_le {p c : ℕ} (hc : 0 < c) :
    1 ≤ reducedC1 p c ∧ reducedC1 p c ≤ c := by
  rw [reducedC1_def]
  have hg : 0 < Nat.gcd p c := Nat.gcd_pos_of_pos_right p hc
  have hc1_pos : 0 < c / Nat.gcd p c :=
    Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_right p c)) hg
  exact ⟨hc1_pos, Nat.div_le_self c _⟩

/-- Strict lower bound `1 < reducedC1 p c` when `0 < c` and `¬ c ∣ p`. -/
theorem one_lt_reducedC1 {p c : ℕ} (hc : 0 < c) (hndvd : ¬ c ∣ p) :
    1 < reducedC1 p c := by
  rw [reducedC1_def]
  set g : ℕ := Nat.gcd p c
  have hg : 0 < g := Nat.gcd_pos_of_pos_right p hc
  have hle : g ≤ c := Nat.le_of_dvd hc (Nat.gcd_dvd_right p c)
  have hne : g ≠ c := fun h ↦ hndvd (h ▸ Nat.gcd_dvd_left p c)
  rcases Nat.gcd_dvd_right p c with ⟨m, hm⟩
  have hlt : g < g * m := hm ▸ lt_of_le_of_ne hle hne
  rw [hm, Nat.mul_div_right _ hg]
  nlinarith

/-- Upper bound $\delta_{a, c, p, r, k}^+ \le k / 24$ whenever $0 < l < c_1$ (`L802`). -/
theorem deltaPlus_le_k_div {a : ℤ} {c p r k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    deltaPlus a c p r k ≤ (k : ℝ) / 24 := by
  have hc1_pos : (0 : ℝ) < (reducedC1 p c : ℝ) := by
    exact_mod_cast (by omega : 0 < (reducedC1 p c : ℤ))
  set x : ℝ := (paramL a p c : ℝ) / (reducedC1 p c : ℝ)
  have hx0 : 0 < x := div_pos (by exact_mod_cast hl_pos) hc1_pos
  have hx1 : x < 1 := (div_lt_one hc1_pos).mpr (by exact_mod_cast hl_lt)
  rw [deltaPlus_def]
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hpoly : x ^ 2 / 2 - ((r : ℝ) + 1 / 2) * x ≤ 0 := by nlinarith
  have hrew : (paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 -
      ((r : ℝ) + 1 / 2) * ((paramL a p c : ℝ) / (reducedC1 p c : ℝ)) =
      (k : ℝ) / 24 + (x ^ 2 / 2 - ((r : ℝ) + 1 / 2) * x) := by
    dsimp only [x]; ring
  linarith

/-- Strict upper bound $\delta_{a, c, p, r, k}^- < k / 24$ whenever $0 < l < c_1$ (`L802`). -/
theorem deltaMinus_lt_k_div {a : ℤ} {c p r k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    deltaMinus a c p r k < (k : ℝ) / 24 := by
  have hc1_pos : (0 : ℝ) < (reducedC1 p c : ℝ) := by
    exact_mod_cast (by omega : 0 < (reducedC1 p c : ℤ))
  set x : ℝ := (paramL a p c : ℝ) / (reducedC1 p c : ℝ)
  have hx0 : 0 < x := div_pos (by exact_mod_cast hl_pos) hc1_pos
  have hx1 : x < 1 := (div_lt_one hc1_pos).mpr (by exact_mod_cast hl_lt)
  rw [deltaMinus_def]
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hpoly : x ^ 2 / 2 - 1 - (r : ℝ) * (1 - x) + x / 2 < 0 := by nlinarith
  have hrew : (paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 - 1 -
      (r : ℝ) * (1 - (paramL a p c : ℝ) / (reducedC1 p c : ℝ)) +
      (paramL a p c : ℝ) / (2 * (reducedC1 p c : ℝ)) =
      (k : ℝ) / 24 + (x ^ 2 / 2 - 1 - (r : ℝ) * (1 - x) + x / 2) := by
    dsimp only [x]; ring
  linarith

/-- At $r = 0$, $\delta_{a, c, p, 0, k}^- < \delta_{a, c, p, 0, k}^+$ whenever $0 < l < c_1$
(`L843`). -/
theorem deltaMinus_lt_deltaPlus_zero {a : ℤ} {c p k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    deltaMinus a c p 0 k < deltaPlus a c p 0 k := by
  have hc1_pos : (0 : ℝ) < (reducedC1 p c : ℝ) := by
    exact_mod_cast (by omega : 0 < (reducedC1 p c : ℤ))
  set x : ℝ := (paramL a p c : ℝ) / (reducedC1 p c : ℝ)
  have hx1 : x < 1 := (div_lt_one hc1_pos).mpr (by exact_mod_cast hl_lt)
  rw [deltaMinus_def, deltaPlus_def]
  have hdiff : deltaPlus a c p 0 k - deltaMinus a c p 0 k = 1 - x := by
    rw [deltaPlus_def, deltaMinus_def]; dsimp only [x]; simp only [Nat.cast_zero]; ring
  have h1 : 0 < 1 - x := by linarith
  linarith [deltaPlus_def a c p 0 k, deltaMinus_def a c p 0 k]

/-- Monotonicity of $\delta_{a, c, p, r, k}^+$ as a decreasing function of $r$ (`L842`). -/
theorem deltaPlus_antitone_r {a : ℤ} {c p k : ℕ}
    (hl_pos : 0 < paramL a p c) (hc1_pos : 0 < reducedC1 p c) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    deltaPlus a c p r₂ k ≤ deltaPlus a c p r₁ k := by
  rw [deltaPlus_def, deltaPlus_def]
  have hlR : (0 : ℝ) < (paramL a p c : ℝ) := by exact_mod_cast hl_pos
  have hc1R : (0 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast hc1_pos
  have hx : 0 < (paramL a p c : ℝ) / (reducedC1 p c : ℝ) := div_pos hlR hc1R
  have hrR : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr
  nlinarith

/-- Monotonicity of $\delta_{a, c, p, r, k}^-$ as a decreasing function of $r$ (`L842`). -/
theorem deltaMinus_antitone_r {a : ℤ} {c p k : ℕ}
    (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) (hc1_pos : 0 < reducedC1 p c) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : deltaMinus a c p r₂ k ≤ deltaMinus a c p r₁ k := by
  rw [deltaMinus_def, deltaMinus_def]
  have hc1R : (0 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast hc1_pos
  have hx : (paramL a p c : ℝ) / (reducedC1 p c : ℝ) < 1 :=
    (div_lt_one hc1R).mpr (by exact_mod_cast hl_lt)
  have hrR : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr
  nlinarith

private lemma reducedC1_paramL_bounds {a : ℤ} {c p : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    (0 : ℝ) < (reducedC1 p c : ℝ) ∧ (1 : ℝ) ≤ (paramL a p c : ℝ) ∧
      (paramL a p c : ℝ) ≤ (reducedC1 p c : ℝ) - 1 := by
  refine ⟨by exact_mod_cast (by omega : 0 < (reducedC1 p c : ℤ)),
    by exact_mod_cast (by omega : 1 ≤ paramL a p c),
    by exact_mod_cast (by omega : paramL a p c ≤ (reducedC1 p c : ℤ) - 1)⟩

/-- Upper bound $\delta_{a, c, p, r, k}^+ \le \delta_0(c_1, k)$ for $0 < l < c_1$, with strict
inequality whenever $r \ne 0 \vee l \ne 1 \land l \ne c_1 - 1$ (`L844--845`). -/
theorem deltaPlus_le_deltaZero_reduced {a : ℤ} {c p r k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    deltaPlus a c p r k ≤ deltaZero (reducedC1 p c) k := by
  obtain ⟨hc1_pos, hl1, hlc1⟩ := reducedC1_paramL_bounds hl_pos hl_lt
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hdiff : deltaZero (reducedC1 p c) k - deltaPlus a c p r k =
      ((paramL a p c : ℝ) - 1) * ((reducedC1 p c : ℝ) - 1 - (paramL a p c : ℝ)) /
        (2 * (reducedC1 p c : ℝ) ^ 2) +
        (r : ℝ) * ((paramL a p c : ℝ) / (reducedC1 p c : ℝ)) := by
    rw [deltaZero_def, deltaPlus_def]; field_simp [hc1_pos.ne']; ring
  have hnum : 0 ≤ ((paramL a p c : ℝ) - 1) * ((reducedC1 p c : ℝ) - 1 - (paramL a p c : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have ht1 : 0 ≤ ((paramL a p c : ℝ) - 1) * ((reducedC1 p c : ℝ) - 1 - (paramL a p c : ℝ)) /
      (2 * (reducedC1 p c : ℝ) ^ 2) := div_nonneg hnum (by positivity)
  have ht2 : 0 ≤ (r : ℝ) * ((paramL a p c : ℝ) / (reducedC1 p c : ℝ)) :=
    mul_nonneg hr0 (div_nonneg (by exact_mod_cast hl_pos.le) hc1_pos.le)
  linarith

/-- Global upper bound $\delta_{a, c, p, r, k}^+ \le \delta_0(c, k)$ whenever $0 < l < c_1 \le c$
(`L845`). -/
theorem deltaPlus_le_deltaZero {a : ℤ} {c p r k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_le : reducedC1 p c ≤ c) :
    deltaPlus a c p r k ≤ deltaZero c k := by
  have hc1_gt1 : 1 < reducedC1 p c := by
    have : (1 : ℤ) < (reducedC1 p c : ℤ) := by omega
    exact_mod_cast this
  have hc1_pos : (0 : ℝ) < (reducedC1 p c : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    have : 0 < c := by omega
    exact_mod_cast this
  have hc_ge : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
  have hred : deltaZero (reducedC1 p c) k ≤ deltaZero c k := by
    have hdiff : deltaZero c k - deltaZero (reducedC1 p c) k =
        ((c : ℝ) - (reducedC1 p c : ℝ)) * ((c : ℝ) * (reducedC1 p c : ℝ) - (c : ℝ) -
          (reducedC1 p c : ℝ)) / (2 * (c : ℝ) ^ 2 * (reducedC1 p c : ℝ) ^ 2) := by
      rw [deltaZero_def, deltaZero_def]; field_simp [hc_pos.ne', hc1_pos.ne']; ring
    have h2 : (2 : ℝ) ≤ (reducedC1 p c : ℝ) := by exact_mod_cast hc1_gt1
    have hquad : 0 ≤ (c : ℝ) * (reducedC1 p c : ℝ) - (c : ℝ) - (reducedC1 p c : ℝ) := by
      nlinarith
    have hnn : 0 ≤ deltaZero c k - deltaZero (reducedC1 p c) k := by
      rw [hdiff]; exact div_nonneg (mul_nonneg (by linarith) hquad) (by positivity)
    linarith
  exact (deltaPlus_le_deltaZero_reduced hl_pos hl_lt).trans hred

/-- Strict upper bound $\delta_{a, c, p, r, k}^- < \delta_0(c, k)$ whenever $0 < l < c_1 \le c$
(`L843--845`). -/
theorem deltaMinus_lt_deltaZero {a : ℤ} {c p r k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_le : reducedC1 p c ≤ c) :
    deltaMinus a c p r k < deltaZero c k := by
  have hc1_pos : 0 < reducedC1 p c := by
    have : (0 : ℤ) < (reducedC1 p c : ℤ) := by omega
    exact_mod_cast this
  calc deltaMinus a c p r k
      ≤ deltaMinus a c p 0 k := deltaMinus_antitone_r hl_lt hc1_pos (Nat.zero_le r)
    _ < deltaPlus a c p 0 k := deltaMinus_lt_deltaPlus_zero hl_pos hl_lt
    _ ≤ deltaZero c k := deltaPlus_le_deltaZero hl_pos hl_lt hc1_le

/-- Necessary upper bound on $r$ for $\delta_{a, c, p, r, k}^+ > 0$: every such $r$ satisfies
$r < k c_1 / 24$ (`L916` repaired). -/
theorem lt_kc_div_of_deltaPlus_pos {a : ℤ} {c p r k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hpos : 0 < deltaPlus a c p r k) :
    (r : ℝ) < (k : ℝ) * (reducedC1 p c : ℝ) / 24 := by
  obtain ⟨hc1_pos, hl1, _⟩ := reducedC1_paramL_bounds hl_pos hl_lt
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [deltaPlus_def] at hpos
  have hl_posR : (0 : ℝ) < (paramL a p c : ℝ) := by linarith
  have hmul : 0 < 24 * (reducedC1 p c : ℝ) ^ 2 *
      ((paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 -
        ((r : ℝ) + 1 / 2) * ((paramL a p c : ℝ) / (reducedC1 p c : ℝ))) :=
    mul_pos (by positivity) hpos
  have hsimp : 24 * (reducedC1 p c : ℝ) ^ 2 *
      ((paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 -
        ((r : ℝ) + 1 / 2) * ((paramL a p c : ℝ) / (reducedC1 p c : ℝ))) =
      12 * (paramL a p c : ℝ) ^ 2 + (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 -
        12 * (2 * (r : ℝ) + 1) * (paramL a p c : ℝ) * (reducedC1 p c : ℝ) := by
    field_simp [hc1_pos.ne']; ring
  rw [hsimp] at hmul
  have hkey : 24 * (r : ℝ) * (paramL a p c : ℝ) * (reducedC1 p c : ℝ) <
      (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 +
        12 * (paramL a p c : ℝ) * ((paramL a p c : ℝ) - (reducedC1 p c : ℝ)) := by linarith
  have hneg : 12 * (paramL a p c : ℝ) * ((paramL a p c : ℝ) - (reducedC1 p c : ℝ)) < 0 := by
    nlinarith
  have hlt1 : 24 * (r : ℝ) * (paramL a p c : ℝ) * (reducedC1 p c : ℝ) <
      (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 * (paramL a p c : ℝ) := by
    have hge : (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 ≤
        (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 * (paramL a p c : ℝ) :=
      le_mul_of_one_le_right (by positivity) hl1
    linarith
  have hlt2 : 24 * (r : ℝ) < (k : ℝ) * (reducedC1 p c : ℝ) := by nlinarith
  linarith

/-- Necessary upper bound on $r$ for $\delta_{a, c, p, r, k}^- > 0$: every such $r$ satisfies
$r < k c_1 / 24$ (`L916` repaired). -/
theorem lt_kc_div_of_deltaMinus_pos {a : ℤ} {c p r k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hpos : 0 < deltaMinus a c p r k) :
    (r : ℝ) < (k : ℝ) * (reducedC1 p c : ℝ) / 24 := by
  obtain ⟨hc1_pos, _, hlc1⟩ := reducedC1_paramL_bounds hl_pos hl_lt
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set d : ℝ := (reducedC1 p c : ℝ) - (paramL a p c : ℝ)
  have hd1 : 1 ≤ d := by dsimp only [d]; linarith
  have hd_pos : 0 < d := by linarith
  rw [deltaMinus_def] at hpos
  have hmul : 0 < 24 * (reducedC1 p c : ℝ) ^ 2 *
      ((paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 - 1 -
        (r : ℝ) * (1 - (paramL a p c : ℝ) / (reducedC1 p c : ℝ)) +
        (paramL a p c : ℝ) / (2 * (reducedC1 p c : ℝ))) :=
    mul_pos (by positivity) hpos
  have hsimp : 24 * (reducedC1 p c : ℝ) ^ 2 *
      ((paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 - 1 -
        (r : ℝ) * (1 - (paramL a p c : ℝ) / (reducedC1 p c : ℝ)) +
        (paramL a p c : ℝ) / (2 * (reducedC1 p c : ℝ))) =
      12 * ((paramL a p c : ℝ) ^ 2 + (paramL a p c : ℝ) * (reducedC1 p c : ℝ) -
        2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 -
        24 * (r : ℝ) * (reducedC1 p c : ℝ) * d := by
    dsimp only [d]; field_simp [hc1_pos.ne']; ring
  rw [hsimp] at hmul
  have hneg : (paramL a p c : ℝ) ^ 2 + (paramL a p c : ℝ) * (reducedC1 p c : ℝ) -
      2 * (reducedC1 p c : ℝ) ^ 2 < 0 := by nlinarith
  have hlt1 : 24 * (r : ℝ) * (reducedC1 p c : ℝ) * d <
      (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 * d := by
    have hge : (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 ≤ (k : ℝ) * (reducedC1 p c : ℝ) ^ 2 * d :=
      le_mul_of_one_le_right (by positivity) hd1
    linarith
  have hlt2 : 24 * (r : ℝ) < (k : ℝ) * (reducedC1 p c : ℝ) := by
    have hfac : (24 * (r : ℝ)) * ((reducedC1 p c : ℝ) * d) <
        ((k : ℝ) * (reducedC1 p c : ℝ)) * ((reducedC1 p c : ℝ) * d) := by linarith
    exact lt_of_mul_lt_mul_right hfac (by positivity)
  linarith

/-- Finiteness of $\{r : \mathbb{N} \mid \delta_{a, c, p, r, k}^+ > 0\}$ when $0 < l < c_1$. -/
theorem finite_deltaPlus_pos {a : ℤ} {c p k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    {r : ℕ | 0 < deltaPlus a c p r k}.Finite := by
  refine (Set.finite_lt_nat (Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24))).subset ?_
  intro r hr
  exact Nat.lt_ceil.mpr (lt_kc_div_of_deltaPlus_pos hl_pos hl_lt hr)

/-- Finiteness of $\{r : \mathbb{N} \mid \delta_{a, c, p, r, k}^- > 0\}$ when $0 < l < c_1$. -/
theorem finite_deltaMinus_pos {a : ℤ} {c p k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    {r : ℕ | 0 < deltaMinus a c p r k}.Finite := by
  refine (Set.finite_lt_nat (Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24))).subset ?_
  intro r hr
  exact Nat.lt_ceil.mpr (lt_kc_div_of_deltaMinus_pos hl_pos hl_lt hr)

/-- Sharp cardinality bound on $\{r \in \mathrm{range}\, M \mid \delta_{a, c, p, r, k}^+ > 0\}$
(`L916` repaired): at most $\lceil k c_1 / 24 \rceil < k c / 24 + 1$. -/
theorem card_filter_deltaPlus_pos_le {a : ℤ} {c p k : ℕ} (M : ℕ)
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    ((Finset.range M).filter (fun r ↦ 0 < deltaPlus a c p r k)).card ≤
      Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24) := by
  calc ((Finset.range M).filter (fun r ↦ 0 < deltaPlus a c p r k)).card
      ≤ (Finset.range (Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24))).card := by
        refine Finset.card_le_card fun r hr ↦ ?_
        rw [Finset.mem_range, Nat.lt_ceil]
        exact lt_kc_div_of_deltaPlus_pos hl_pos hl_lt (Finset.mem_filter.mp hr).2
    _ = Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24) := Finset.card_range _

/-- Sharp cardinality bound on $\{r \in \mathrm{range}\, M \mid \delta_{a, c, p, r, k}^- > 0\}$
(`L916` repaired): at most $\lceil k c_1 / 24 \rceil < k c / 24 + 1$. -/
theorem card_filter_deltaMinus_pos_le {a : ℤ} {c p k : ℕ} (M : ℕ)
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) :
    ((Finset.range M).filter (fun r ↦ 0 < deltaMinus a c p r k)).card ≤
      Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24) := by
  calc ((Finset.range M).filter (fun r ↦ 0 < deltaMinus a c p r k)).card
      ≤ (Finset.range (Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24))).card := by
        refine Finset.card_le_card fun r hr ↦ ?_
        rw [Finset.mem_range, Nat.lt_ceil]
        exact lt_kc_div_of_deltaMinus_pos hl_pos hl_lt (Finset.mem_filter.mp hr).2
    _ = Nat.ceil ((k : ℝ) * (reducedC1 p c : ℝ) / 24) := Finset.card_range _

/-- Strict positivity $0 < \delta_0(c, k)$ for $(c \ge 2 \land k \ge 4) \lor (c \ge 4 \land
k \ge 3)$. -/
theorem deltaZero_pos {c k : ℕ} (hck : (2 ≤ c ∧ 4 ≤ k) ∨ (4 ≤ c ∧ 3 ≤ k)) :
    0 < deltaZero c k := by
  rw [deltaZero_def]
  rcases hck with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (c : ℝ) := by linarith
    have hnum : 0 < 12 - 12 * (c : ℝ) + (k : ℝ) * (c : ℝ) ^ 2 := by nlinarith
    have heq : 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + (k : ℝ) / 24 =
        (12 - 12 * (c : ℝ) + (k : ℝ) * (c : ℝ) ^ 2) / (24 * (c : ℝ) ^ 2) := by
      field_simp [hpos.ne']; ring
    rw [heq]; exact div_pos hnum (by positivity)
  · have hcR : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (c : ℝ) := by linarith
    have hnum : 0 < 12 - 12 * (c : ℝ) + (k : ℝ) * (c : ℝ) ^ 2 := by nlinarith
    have heq : 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + (k : ℝ) / 24 =
        (12 - 12 * (c : ℝ) + (k : ℝ) * (c : ℝ) ^ 2) / (24 * (c : ℝ) ^ 2) := by
      field_simp [hpos.ne']; ring
    rw [heq]; exact div_pos hnum (by positivity)

/-- Upper bound $\delta_0(c, 3) \le 1 / 8$ for all $c \ge 1$ (`L1269`). -/
theorem deltaZero_three_le {c : ℕ} (hc : 1 ≤ c) : deltaZero c 3 ≤ 1 / 8 := by
  rw [deltaZero_def]
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hdiff : (1 : ℝ) / 8 - (1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + ((3 : ℕ) : ℝ) / 24) =
      ((c : ℝ) - 1) / (2 * (c : ℝ) ^ 2) := by
    field_simp [(by linarith : (c : ℝ) ≠ 0)]; ring
  have hnn : 0 ≤ ((c : ℝ) - 1) / (2 * (c : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
  linarith

/-- Key main-term dominance inequality (`L851`):
$\sqrt{2 \delta_0(c, k) / 3} > \sqrt{k} / (6 c)$ for $(c \ge 2 \land k \ge 5) \lor (c \ge 4 \land
k = 3)$. -/
theorem sqrt_two_mul_deltaZero_div_three_gt {c k : ℕ}
    (hck : (2 ≤ c ∧ 5 ≤ k) ∨ (4 ≤ c ∧ k = 3)) :
    Real.sqrt (k : ℝ) / (6 * (c : ℝ)) < Real.sqrt (2 * deltaZero c k / 3) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    rcases hck with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact_mod_cast (by omega : 0 < c)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * (c : ℝ)),
    ← Real.sqrt_div (Nat.cast_nonneg k)]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [deltaZero_def]
  rcases hck with ⟨hc, hk⟩ | ⟨hc, rfl⟩
  · have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hfac : ((c : ℝ) - 1) * ((k : ℝ) * ((c : ℝ) + 1) - 12) > 0 :=
      mul_pos (by linarith) (by nlinarith)
    have hnum : 0 < (k : ℝ) * (c : ℝ) ^ 2 - 12 * (c : ℝ) + 12 - (k : ℝ) := by linarith
    have hdiff : 2 * (1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + (k : ℝ) / 24) / 3 -
        (k : ℝ) / (6 * (c : ℝ)) ^ 2 =
        ((k : ℝ) * (c : ℝ) ^ 2 - 12 * (c : ℝ) + 12 - (k : ℝ)) / (36 * (c : ℝ) ^ 2) := by
      field_simp [hc_pos.ne']; ring
    have hpos : 0 < ((k : ℝ) * (c : ℝ) ^ 2 - 12 * (c : ℝ) + 12 - (k : ℝ)) / (36 * (c : ℝ) ^ 2) :=
      div_pos hnum (by positivity)
    linarith
  · have hcR : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hnum : 0 < 3 * (c : ℝ) ^ 2 - 12 * (c : ℝ) + 9 := by nlinarith
    have hdiff : 2 * (1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + ((3 : ℕ) : ℝ) / 24) / 3 -
        ((3 : ℕ) : ℝ) / (6 * (c : ℝ)) ^ 2 =
        (3 * (c : ℝ) ^ 2 - 12 * (c : ℝ) + 9) / (36 * (c : ℝ) ^ 2) := by
      field_simp [hc_pos.ne']; ring
    have hpos : 0 < (3 * (c : ℝ) ^ 2 - 12 * (c : ℝ) + 9) / (36 * (c : ℝ) ^ 2) :=
      div_pos hnum (by positivity)
    linarith

/-! ### 2. Ciolan's Inverse-Sine Sum (`\eqref{sin}`) and Logarithmic Bound (`\eqref{b-log}`) -/

private lemma one_sub_pi_sq_div_24_pos : 0 < 1 - Real.pi ^ 2 / 24 := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  nlinarith

/-- Elementary sine lower bound $\sin t \ge t (1 - \pi^2 / 24)$ on $[0, \pi / 2]$. -/
theorem mul_one_sub_pi_sq_div_le_sin {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2) :
    t * (1 - Real.pi ^ 2 / 24) ≤ Real.sin t := by
  have hcube := Real.sin_ge_sub_cube ht0
  have hsq : t ^ 2 ≤ (Real.pi / 2) ^ 2 :=
    sq_le_sq' (by linarith [Real.pi_pos]) htpi
  have hle : t * (1 - Real.pi ^ 2 / 24) ≤ t - t ^ 3 / 6 := by
    have h1 : t ^ 2 / 6 ≤ Real.pi ^ 2 / 24 := by linarith
    have h2 : t * (t ^ 2 / 6) ≤ t * (Real.pi ^ 2 / 24) :=
      mul_le_mul_of_nonneg_left h1 ht0
    linarith
  linarith

/-- Ciolan's inverse-sine harmonic bound (`\eqref{sin}`, `L897`): for $p > 0$, odd $c \ge 3$
dividing $p$,
$\sum_{h \in (\mathbb{Z}/p\mathbb{Z})^\times} |\sin(\pi h / c)|^{-1} \le
\frac{2 p (1 + \log((c - 1)/2))}{\pi (1 - \pi^2 / 24)}$. -/
theorem sum_inv_abs_sin_le {p c : ℕ} (_hp : 0 < p) (hodd : Odd c) (hc : 3 ≤ c) (hcp : c ∣ p) :
    ∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / (c : ℝ))|)⁻¹ ≤
      2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
        (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hc_pos : 0 < 2 * m + 1 := by omega
  have hcR : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hc_pos
  have hsub_cop : coprimeResidues p ⊆ (Finset.range p).filter (fun h ↦ ¬ (2 * m + 1) ∣ h) := by
    intro h hh
    rw [coprimeResidues_def, Finset.mem_filter, Finset.mem_range] at hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh.1, fun hdvd ↦ ?_⟩
    have hdiv : (2 * m + 1) ∣ Nat.gcd h p := Nat.dvd_gcd hdvd hcp
    rw [hh.2] at hdiv
    have := Nat.le_of_dvd zero_lt_one hdiv
    omega
  have hnonneg : ∀ h : ℕ, 0 ≤ (|Real.sin (Real.pi * (h : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ :=
    fun _ ↦ inv_nonneg.mpr (abs_nonneg _)
  have hle1 : ∑ h ∈ coprimeResidues p,
        (|Real.sin (Real.pi * (h : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ ≤
      ∑ h ∈ (Finset.range p).filter (fun h ↦ ¬ (2 * m + 1) ∣ h),
        (|Real.sin (Real.pi * (h : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_cop fun _ _ _ ↦ hnonneg _
  have hmaps : ∀ h ∈ (Finset.range p).filter (fun h ↦ ¬ (2 * m + 1) ∣ h),
      h % (2 * m + 1) ∈ Finset.Ico 1 (2 * m + 1) := by
    intro h hh
    rw [Finset.mem_filter] at hh
    rw [Finset.mem_Ico]
    have hmod_lt : h % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt h hc_pos
    have hmod_ne : h % (2 * m + 1) ≠ 0 := fun h0 ↦ hh.2 (Nat.dvd_of_mod_eq_zero h0)
    exact ⟨Nat.pos_of_ne_zero hmod_ne, hmod_lt⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun h ↦ (|Real.sin (Real.pi * (h : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹)
  have hconst_fib : ∀ r ∈ Finset.Ico 1 (2 * m + 1),
      (∑ h ∈ ((Finset.range p).filter (fun h ↦ ¬ (2 * m + 1) ∣ h)).filter
          (fun h ↦ h % (2 * m + 1) = r),
        (|Real.sin (Real.pi * (h : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹) =
        ((p / (2 * m + 1) : ℕ) : ℝ) *
          (|Real.sin (Real.pi * (r : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hval : ∀ h ∈ ((Finset.range p).filter (fun h ↦ ¬ (2 * m + 1) ∣ h)).filter
          (fun h ↦ h % (2 * m + 1) = r),
        (|Real.sin (Real.pi * (h : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ =
          (|Real.sin (Real.pi * (r : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ := by
      intro h hh
      have hmod := (Finset.mem_filter.mp hh).2
      have hdiv_eq : (h : ℝ) = ((h / (2 * m + 1) : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) + (r : ℝ) := by
        have := Nat.div_add_mod h (2 * m + 1)
        rw [hmod] at this
        exact_mod_cast (by linarith : h = (h / (2 * m + 1)) * (2 * m + 1) + r)
      have harg : Real.pi * (h : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
          Real.pi * (r : ℝ) / ((2 * m + 1 : ℕ) : ℝ) +
            ((h / (2 * m + 1) : ℕ) : ℝ) * Real.pi := by
        rw [hdiv_eq]; field_simp [hcR.ne']; ring
      rw [harg, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (((Finset.range p).filter (fun h ↦ ¬ (2 * m + 1) ∣ h)).filter
        (fun h ↦ h % (2 * m + 1) = r)).card = p / (2 * m + 1) := by
      rw [← Finset.card_range (p / (2 * m + 1))]
      refine Finset.card_bij (fun h _ ↦ h / (2 * m + 1)) ?_ ?_ ?_
      · intro h hh
        have hmem := Finset.mem_filter.mp hh
        have hrp := (Finset.mem_filter.mp hmem.1).1
        rw [Finset.mem_range] at hrp ⊢
        rcases hcp with ⟨q, hq⟩
        have hdiv : p / (2 * m + 1) = q := by rw [hq, Nat.mul_div_cancel_left _ hc_pos]
        rw [hdiv]
        rw [hq] at hrp
        exact Nat.div_lt_of_lt_mul hrp
      · intro h₁ hh₁ h₂ hh₂ heq
        have hm1' := (Finset.mem_filter.mp hh₁).2
        have hm2' := (Finset.mem_filter.mp hh₂).2
        have h1 := Nat.div_add_mod h₁ (2 * m + 1)
        have h2 := Nat.div_add_mod h₂ (2 * m + 1)
        rw [hm1'] at h1
        rw [hm2'] at h2
        rw [heq] at h1
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(2 * m + 1) * j + r, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
          · have hpq : p = (2 * m + 1) * (p / (2 * m + 1)) := (Nat.mul_div_cancel' hcp).symm
            nlinarith
          · intro hdvd
            have hm0 : ((2 * m + 1) * j + r) % (2 * m + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr.2] at hm0
            omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr.2]
        · rw [Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hr.2, add_zero]
    rw [hcard]
  rw [Finset.sum_congr rfl hconst_fib, ← Finset.mul_sum] at hfib
  have hpart : Finset.Ico 1 (2 * m + 1) =
      Finset.Icc 1 m ∪ (Finset.Icc 1 m).image (fun j ↦ 2 * m + 1 - j) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hx
      by_cases hle : x ≤ m
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨2 * m + 1 - x, ⟨by omega, by omega⟩, by omega⟩
    · rintro (hx | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.Icc 1 m)
      ((Finset.Icc 1 m).image (fun j ↦ 2 * m + 1 - j)) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hx hj; omega
  have hinj : Set.InjOn (fun j : ℕ ↦ 2 * m + 1 - j) (Finset.Icc 1 m) := fun x hx y hy hxy ↦ by
    dsimp only at hxy; rw [Finset.mem_coe, Finset.mem_Icc] at hx hy; omega
  have hsym_sin : ∀ j ∈ Finset.Icc 1 m,
      (|Real.sin (Real.pi * ((2 * m + 1 - j : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ =
        (|Real.sin (Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have harg : Real.pi * ((2 * m + 1 - j : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
        Real.pi - Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      field_simp [hcR.ne']
    rw [harg, Real.sin_pi_sub]
  have hIco_eq : (∑ r ∈ Finset.Ico 1 (2 * m + 1),
        (|Real.sin (Real.pi * (r : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹) =
      2 * ∑ j ∈ Finset.Icc 1 m, (|Real.sin (Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ := by
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.sum_congr rfl hsym_sin, ← two_mul]
  have hterm_le : ∀ j ∈ Finset.Icc 1 m,
      (|Real.sin (Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹ ≤
        ((2 * m + 1 : ℕ) : ℝ) / (Real.pi * (1 - Real.pi ^ 2 / 24)) * (j : ℝ)⁻¹ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have ht0 : 0 ≤ Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have ht_pos : 0 < Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have htpi : Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hcR (by norm_num : (0 : ℝ) < 2)]
      have hjm : 2 * (j : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * j ≤ 2 * m + 1)
      nlinarith [Real.pi_pos]
    have hsin_lb := mul_one_sub_pi_sq_div_le_sin ht0 htpi
    have hlb_pos : 0 < Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) * (1 - Real.pi ^ 2 / 24) :=
      mul_pos ht_pos one_sub_pi_sq_div_24_pos
    have hsin_pos : 0 < Real.sin (Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) :=
      lt_of_lt_of_le hlb_pos hsin_lb
    rw [abs_of_pos hsin_pos]
    calc (Real.sin (Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))⁻¹
        ≤ (Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) * (1 - Real.pi ^ 2 / 24))⁻¹ :=
          (inv_anti₀ hlb_pos hsin_lb)
      _ = ((2 * m + 1 : ℕ) : ℝ) / (Real.pi * (1 - Real.pi ^ 2 / 24)) * (j : ℝ)⁻¹ := by
          field_simp [Real.pi_pos.ne', one_sub_pi_sq_div_24_pos.ne', hcR.ne', hj_pos.ne']
  have hharm : ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ ≤ 1 + Real.log (m : ℝ) := by
    have h1 : (∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹) = (harmonic m : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
    rw [h1]
    exact harmonic_le_one_add_log m
  have hp_div : ((p / (2 * m + 1) : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) = (p : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hcp
  have hm_eq : (((((2 * m + 1 : ℕ) : ℝ) - 1) / 2)) = (m : ℝ) := by push_cast; ring
  rw [hm_eq]
  have hlog_pos : 0 < ((2 * m + 1 : ℕ) : ℝ) / (Real.pi * (1 - Real.pi ^ 2 / 24)) :=
    div_pos hcR (mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos)
  calc ∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹
      ≤ ((p / (2 * m + 1) : ℕ) : ℝ) *
          (2 * ∑ j ∈ Finset.Icc 1 m,
            (|Real.sin (Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ))|)⁻¹) := by
        rw [← hIco_eq, hfib]; exact hle1
    _ ≤ ((p / (2 * m + 1) : ℕ) : ℝ) *
          (2 * (((2 * m + 1 : ℕ) : ℝ) / (Real.pi * (1 - Real.pi ^ 2 / 24)) *
            ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹)) := by
        gcongr
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_le
    _ ≤ ((p / (2 * m + 1) : ℕ) : ℝ) *
          (2 * (((2 * m + 1 : ℕ) : ℝ) / (Real.pi * (1 - Real.pi ^ 2 / 24)) *
            (1 + Real.log (m : ℝ)))) := by
        gcongr
    _ = 2 * (p : ℝ) * (1 + Real.log (m : ℝ)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
        rw [← hp_div]; ring

/-- Logarithmic upper bound (`\eqref{b-log}`, `L1267`):
$\frac{1 + \log((c - 1)/2)}{\pi (1 - \pi^2 / 24)} < 0.2704 \, c$ for all real $c \ge 3$. -/
theorem one_add_log_div_pi_lt {c : ℝ} (hc : 3 ≤ c) :
    (1 + Real.log ((c - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) < 0.2704 * c := by
  have hx_pos : 0 < (c - 1) / 2 := by linarith
  have hlog : 1 + Real.log ((c - 1) / 2) ≤ (c - 1) / 2 := by
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hpi_lb := Real.pi_gt_d4
  have hpi_ub := Real.pi_lt_d4
  have hden : 1.8495 < Real.pi * (1 - Real.pi ^ 2 / 24) := by nlinarith
  have hden_pos : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) := by linarith
  have hnum_lt : (c - 1) / 2 < c / 2 := by linarith
  have hc_pos : 0 < c := by linarith
  have hnum_c : (c / 2) / 1.8495 < 0.2704 * c := by
    have h1 : (c / 2) / 1.8495 = (1 / (2 * 1.8495)) * c := by ring
    rw [h1]
    have hcoeff : (1 : ℝ) / (2 * 1.8495) < 0.2704 := by norm_num
    exact mul_lt_mul_of_pos_right hcoeff hc_pos
  calc (1 + Real.log ((c - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24))
      ≤ ((c - 1) / 2) / (Real.pi * (1 - Real.pi ^ 2 / 24)) :=
        div_le_div_of_nonneg_right hlog hden_pos.le
    _ < (c / 2) / (Real.pi * (1 - Real.pi ^ 2 / 24)) :=
        div_lt_div_of_pos_right hnum_lt hden_pos
    _ ≤ (c / 2) / 1.8495 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden.le
    _ < 0.2704 * c := hnum_c

/-! ### 3. Explicit Error Constants $c_1, c_2, c_3$ and `errFunc3` -/

/-- Constant $c_1(k) := \sum_{n = 1}^\infty p_k(n) e^{-\pi n}$ (`L950`). -/
noncomputable def constC1 (k : ℕ) : ℝ :=
  ∑' n : ℕ, (coloredPartitionCount k (n + 1) : ℝ) * Real.exp (-Real.pi * ((n : ℝ) + 1))

/-- Definitional unfolding of `constC1`. -/
theorem constC1_def (k : ℕ) :
    constC1 k =
      ∑' n : ℕ, (coloredPartitionCount k (n + 1) : ℝ) * Real.exp (-Real.pi * ((n : ℝ) + 1)) := by
  rfl

/-- Constant $c_2 := \sum_{m = 1}^\infty \frac{e^{-\pi m(m+1)/2}}{1 - e^{-\pi m}}$ (`L950`). -/
noncomputable def constC2 : ℝ :=
  ∑' m : ℕ,
    Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
      (1 - Real.exp (-Real.pi * ((m : ℝ) + 1)))

/-- Definitional unfolding of `constC2`. -/
theorem constC2_def :
    constC2 =
      ∑' m : ℕ,
        Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
          (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) := by rfl

/-- Constant $c_3 := \sum_{m = 2}^\infty \frac{e^{-\pi m(m+1)/2}}{1 - e^{-\pi (m - 1)}}$ (`L950`).
-/
noncomputable def constC3 : ℝ :=
  ∑' m : ℕ,
    Real.exp (-Real.pi * (((m : ℝ) + 2) * ((m : ℝ) + 3) / 2)) /
      (1 - Real.exp (-Real.pi * ((m : ℝ) + 1)))

/-- Definitional unfolding of `constC3`. -/
theorem constC3_def :
    constC3 =
      ∑' m : ℕ,
        Real.exp (-Real.pi * (((m : ℝ) + 2) * ((m : ℝ) + 3) / 2)) /
          (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) := by rfl

/-- Error function $f(c)$ from Lemma `\ref{b-error-1}` (`L961`) specialized to $k = 3$. -/
noncomputable def errFunc3 (c : ℕ) : ℝ :=
  Real.exp (3 * Real.pi / 24) * (1 + constC1 3 * Real.exp (Real.pi * deltaZero c 3)) /
      (1 - Real.exp (-Real.pi / (c : ℝ))) +
    (1 / 2) * Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) * (1 + constC1 3) * constC2 +
    (1 / 2) * Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) * (1 + constC1 3) * constC3

/-- Definitional unfolding of `errFunc3`. -/
theorem errFunc3_def (c : ℕ) :
    errFunc3 c =
      Real.exp (3 * Real.pi / 24) * (1 + constC1 3 * Real.exp (Real.pi * deltaZero c 3)) /
          (1 - Real.exp (-Real.pi / (c : ℝ))) +
        (1 / 2) * Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) * (1 + constC1 3) *
          constC2 +
        (1 / 2) * Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) * (1 + constC1 3) *
          constC3 := by rfl

private lemma exp_neg_pi_lt : Real.exp (-Real.pi) < 0.044 := by
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have he1 : Real.exp (-1) < 0.36788 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have he3 : Real.exp (-3) < 0.04979 := by
    have hpow : Real.exp (-3) = (Real.exp (-1)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have := pow_lt_pow_left₀ he1 h0 (by decide : 3 ≠ 0)
    linarith [this]
  have he01415 : Real.exp (-0.1415) < 0.8685 := by
    have h1 : (1 : ℝ) + 0.1415 + 0.1415 ^ 2 / 2 ≤ Real.exp 0.1415 := by
      have h := Real.sum_le_exp_of_nonneg (x := (0.1415 : ℝ)) (by norm_num) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using h
    rw [Real.exp_neg]
    have : (Real.exp 0.1415)⁻¹ ≤ (1 + 0.1415 + 0.1415 ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    linarith
  have hsplit : Real.exp (-Real.pi) ≤ Real.exp (-3) * Real.exp (-0.1415) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  nlinarith [Real.exp_pos (-3 : ℝ), Real.exp_pos (-0.1415 : ℝ)]

/-- Summability of the defining series of `constC1 k`. -/
theorem summable_constC1 (k : ℕ) :
    Summable (fun n : ℕ ↦
      (coloredPartitionCount k (n + 1) : ℝ) * Real.exp (-Real.pi * ((n : ℝ) + 1))) := by
  have hlt : |Real.exp (-Real.pi)| < 1 := by
    rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hs : Summable (fun n : ℕ ↦ (coloredPartitionCount k n : ℝ) * Real.exp (-Real.pi) ^ n) := by
    simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
    exact summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const k) hlt
  have hshift := (summable_nat_add_iff 1).mpr hs
  refine hshift.congr fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- Comparison of `(q; q)_∞^{-k} - 1` on `‖q‖ ≤ exp(-π)` against `constC1 k` (`L982`, `L1021`). -/
theorem norm_qPochhammerInf_inv_pow_sub_one_le_constC1 (k : ℕ) {q : ℂ}
    (hq : ‖q‖ ≤ Real.exp (-Real.pi)) :
    ‖(TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1‖ ≤ constC1 k := by
  have hq_lt : ‖q‖ < 1 :=
    lt_of_le_of_lt hq (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  refine (norm_qPochhammerInf_inv_pow_sub_one_le k hq_lt).trans ?_
  have hs1 : Summable (fun n : ℕ ↦ (coloredPartitionCount k (n + 1) : ℝ) * ‖q‖ ^ (n + 1)) := by
    have hlt : |‖q‖| < 1 := by rwa [abs_of_nonneg (norm_nonneg q)]
    have hbase : Summable (fun n : ℕ ↦ (coloredPartitionCount k n : ℝ) * ‖q‖ ^ n) := by
      simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
      exact summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const k) hlt
    exact (summable_nat_add_iff 1).mpr hbase
  rw [constC1_def]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hs1 (summable_constC1 k)
  have harg : -Real.pi * ((n : ℝ) + 1) = ↑(n + 1) * (-Real.pi) := by push_cast; ring
  rw [harg, Real.exp_nat_mul]
  gcongr

/-- Summability of `constC2`. -/
theorem summable_constC2 :
    Summable (fun m : ℕ ↦
      Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
        (1 - Real.exp (-Real.pi * ((m : ℝ) + 1)))) := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hden : 0 < 1 - q := by linarith
  have hgeom : Summable (fun m : ℕ ↦ q ^ (m + 1) / (1 - q)) :=
    ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective).div_const (1 - q)
  refine hgeom.of_nonneg_of_le (fun m ↦ div_nonneg (Real.exp_pos _).le ?_) (fun m ↦ ?_)
  · have : Real.exp (-Real.pi * ((m : ℝ) + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity))
    linarith
  · have htri_ge : ((m : ℝ) + 1) ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hnum : Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) ≤ q ^ (m + 1) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by
        have : ↑(m + 1) * (-Real.pi) = -Real.pi * ((m : ℝ) + 1) := by push_cast; ring
        rw [this]
        nlinarith [Real.pi_pos])
    have hden_ge : 1 - q ≤ 1 - Real.exp (-Real.pi * ((m : ℝ) + 1)) := by
      have harg : Real.exp (-Real.pi * ((m : ℝ) + 1)) ≤ q :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      linarith
    exact div_le_div₀ (by positivity) hnum hden hden_ge

/-- Summability of `constC3`. -/
theorem summable_constC3 :
    Summable (fun m : ℕ ↦
      Real.exp (-Real.pi * (((m : ℝ) + 2) * ((m : ℝ) + 3) / 2)) /
        (1 - Real.exp (-Real.pi * ((m : ℝ) + 1)))) := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hden : 0 < 1 - q := by linarith
  have hgeom : Summable (fun m : ℕ ↦ q ^ (m + 1) / (1 - q)) :=
    ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective).div_const (1 - q)
  refine hgeom.of_nonneg_of_le (fun m ↦ div_nonneg (Real.exp_pos _).le ?_) (fun m ↦ ?_)
  · have : Real.exp (-Real.pi * ((m : ℝ) + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity))
    linarith
  · have htri_ge : ((m : ℝ) + 1) ≤ (((m : ℝ) + 2) * ((m : ℝ) + 3) / 2) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hnum : Real.exp (-Real.pi * (((m : ℝ) + 2) * ((m : ℝ) + 3) / 2)) ≤ q ^ (m + 1) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by
        have : ↑(m + 1) * (-Real.pi) = -Real.pi * ((m : ℝ) + 1) := by push_cast; ring
        rw [this]
        nlinarith [Real.pi_pos])
    have hden_ge : 1 - q ≤ 1 - Real.exp (-Real.pi * ((m : ℝ) + 1)) := by
      have harg : Real.exp (-Real.pi * ((m : ℝ) + 1)) ≤ q :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      linarith
    exact div_le_div₀ (by positivity) hnum hden hden_ge

private lemma finset_prod_one_sub_ge_one_sub_sum {n : ℕ} (a : ℕ → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.range n, (1 - a i) :=
      Finset.prod_nonneg fun i _ ↦ by linarith [ha1 i]
    have h1n : 0 ≤ 1 - a n := by linarith [ha1 n]
    have hmul : (1 - ∑ i ∈ Finset.range n, a i) * (1 - a n) ≤
        (∏ i ∈ Finset.range n, (1 - a i)) * (1 - a n) :=
      mul_le_mul_of_nonneg_right ih h1n
    have hlin : 1 - (∑ i ∈ Finset.range n, a i + a n) ≤
        (1 - ∑ i ∈ Finset.range n, a i) * (1 - a n) := by
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg fun i _ ↦ ha0 i
      nlinarith [ha0 n]
    linarith

/-- Quantitative upper bound `constC1 3 < 0.2` (and hence `< 2.7439` as cited at `L1298`). -/
theorem constC1_three_lt : constC1 3 < 0.2 := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq_ub : q < 0.044 := exp_neg_pi_lt
  have hq1 : q < 1 := by linarith
  have hq_abs : |q| < 1 := by rwa [abs_of_pos hq0]
  have hs := tsum_real_weightedPartitionCount_eq_tprod (α := fun _ ↦ 3)
    (hasPolyWeightGrowth_const 3) hq_abs
  have hs_eq : (∑' n : ℕ, (weightedPartitionCount (fun _ ↦ 3) n : ℝ) * q ^ n) = 1 + constC1 3 := by
    have hsumm : Summable (fun n : ℕ ↦ (weightedPartitionCount (fun _ ↦ 3) n : ℝ) * q ^ n) :=
      summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const 3) hq_abs
    rw [hsumm.tsum_eq_zero_add]
    simp only [← coloredPartitionCount_eq_weightedPartitionCount,
      coloredPartitionCount_zero_right, Nat.cast_one, pow_zero, mul_one, constC1_def]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hprod_lb : ∀ N : ℕ,
      1 - q / (1 - q) ≤ ∏ k ∈ Finset.range N, (1 - q ^ (k + 1)) := fun N ↦ by
    have hge := finset_prod_one_sub_ge_one_sub_sum (n := N) (fun k ↦ q ^ (k + 1))
      (fun k ↦ pow_nonneg hq0.le _)
      (fun k ↦ pow_le_one₀ hq0.le hq1.le)
    have hsum_le : (∑ k ∈ Finset.range N, q ^ (k + 1)) ≤ q / (1 - q) := by
      have hg : ∑' k : ℕ, q ^ (k + 1) = q / (1 - q) := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
      rw [← hg]
      exact Summable.sum_le_tsum (Finset.range N) (fun k _ ↦ pow_nonneg hq0.le _)
        ((summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective)
    linarith
  have hm_prod := multipliable_real_inv_one_sub_pow (hasPolyWeightGrowth_const 3) hq_abs
  have hterm_pos : ∀ k : ℕ, 0 < ((1 - q ^ (k + 1)) ^ 3)⁻¹ := fun k ↦ by
    have h1 : q ^ (k + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
    positivity
  have hfin_le : ∀ N : ℕ,
      (∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) ^ 3)⁻¹) ≤ (1 - q / (1 - q))⁻¹ ^ 3 := fun N ↦ by
    have hprod_pos : 0 < ∏ k ∈ Finset.range N, (1 - q ^ (k + 1)) :=
      Finset.prod_pos fun k _ ↦ by
        have : q ^ (k + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
        linarith
    have hrew : (∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) ^ 3)⁻¹) =
        ((∏ k ∈ Finset.range N, (1 - q ^ (k + 1)))⁻¹) ^ 3 := by
      calc ∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) ^ 3)⁻¹
          = ∏ k ∈ Finset.range N, ((1 - q ^ (k + 1))⁻¹) ^ 3 :=
            Finset.prod_congr rfl fun _ _ ↦ (inv_pow _ 3).symm
        _ = (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))⁻¹) ^ 3 := Finset.prod_pow _ _ _
        _ = ((∏ k ∈ Finset.range N, (1 - q ^ (k + 1)))⁻¹) ^ 3 := by rw [Finset.prod_inv_distrib]
    rw [hrew]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hprod_pos.le) ?_ 3
    exact inv_anti₀ (by
      have : q / (1 - q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith) (hprod_lb N)
  have htprod_le : (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ 3)⁻¹) ≤ (1 - q / (1 - q))⁻¹ ^ 3 :=
    le_of_tendsto hm_prod.hasProd.tendsto_prod_nat (Eventually.of_forall hfin_le)
  have hnum_lt : (1 - q / (1 - q))⁻¹ ^ 3 < 1.2 := by
    have hq_lb : 1 - q / (1 - q) > 1 - 0.044 / (1 - 0.044) := by
      have h1 : q / (1 - q) < 0.044 / (1 - 0.044) := by
        have : q * (1 - 0.044) < 0.044 * (1 - q) := by nlinarith
        exact (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr this
      linarith
    have hinv_lt : (1 - q / (1 - q))⁻¹ < 1.05 := by
      have : (1 - q / (1 - q))⁻¹ < (1 - 0.044 / (1 - 0.044))⁻¹ :=
        inv_strictAnti₀ (by norm_num) hq_lb
      linarith
    have : ((1 - q / (1 - q))⁻¹) ^ 3 < 1.05 ^ 3 :=
      pow_lt_pow_left₀ hinv_lt (inv_nonneg.mpr (by linarith)) (by decide : 3 ≠ 0)
    linarith
  linarith [hs, hs_eq, htprod_le, hnum_lt]

/-- Quantitative upper bound `constC2 < 0.05` (`constC2 ≈ 0.04525`). -/
theorem constC2_lt : constC2 < 0.05 := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq_ub : q < 0.044 := exp_neg_pi_lt
  have hq1 : q < 1 := by linarith
  have hden : 0 < 1 - q := by linarith
  let g : ℕ → ℝ := fun m ↦ (q * (q ^ 2) ^ m) / (1 - q)
  have hg_sum : HasSum g ((q / (1 - q ^ 2)) / (1 - q)) := by
    have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
    have h0 := ((hasSum_geometric_of_lt_one (sq_nonneg q) hq2).mul_left q).div_const (1 - q)
    simpa [g, div_eq_mul_inv] using h0
  have hle : ∀ m : ℕ,
      Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
          (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) ≤ g m := fun m ↦ by
    have hexp_ge : 1 + 2 * (m : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsq : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        rcases m with _ | m <;> [simp; exact mul_nonneg (by positivity) (by push_cast; linarith)]
      nlinarith
    have hnum : Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) ≤ q * (q ^ 2) ^ m := by
      dsimp only [q]
      rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have : -Real.pi + ↑(2 * m) * (-Real.pi) = -Real.pi * (1 + 2 * (m : ℝ)) := by
          push_cast; ring
        rw [this]
        nlinarith [Real.pi_pos])
    have hden_ge : 1 - q ≤ 1 - Real.exp (-Real.pi * ((m : ℝ) + 1)) := by
      have : Real.exp (-Real.pi * ((m : ℝ) + 1)) ≤ q :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      linarith
    exact div_le_div₀ (by positivity) hnum hden hden_ge
  have htsum_le : constC2 ≤ (q / (1 - q ^ 2)) / (1 - q) := by
    rw [constC2_def, ← hg_sum.tsum_eq]
    exact Summable.tsum_le_tsum hle summable_constC2 hg_sum.summable
  have hbound : (q / (1 - q ^ 2)) / (1 - q) < 0.05 := by
    have h1 : 1 - 0.044 ^ 2 < 1 - q ^ 2 := by nlinarith
    have h2 : 1 - 0.044 < 1 - q := by linarith
    have hq2_pos : 0 < 1 - q ^ 2 := by nlinarith
    have hnum : q / (1 - q ^ 2) < 0.044 / (1 - 0.044 ^ 2) :=
      calc q / (1 - q ^ 2)
          < 0.044 / (1 - q ^ 2) := div_lt_div_of_pos_right hq_ub hq2_pos
        _ ≤ 0.044 / (1 - 0.044 ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1.le
    have htot : (q / (1 - q ^ 2)) / (1 - q) < (0.044 / (1 - 0.044 ^ 2)) / (1 - 0.044) :=
      calc (q / (1 - q ^ 2)) / (1 - q)
          < (0.044 / (1 - 0.044 ^ 2)) / (1 - q) := div_lt_div_of_pos_right hnum hden
        _ ≤ (0.044 / (1 - 0.044 ^ 2)) / (1 - 0.044) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2.le
    linarith
  linarith

/-- Quantitative upper bound `constC3 < 0.0001` (`constC3 ≈ 8.435e-5`). -/
theorem constC3_lt : constC3 < 0.0001 := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq_ub : q < 0.044 := exp_neg_pi_lt
  have hq1 : q < 1 := by linarith
  have hden : 0 < 1 - q := by linarith
  let g : ℕ → ℝ := fun m ↦ (q ^ 3 * (q ^ 3) ^ m) / (1 - q)
  have hg_sum : HasSum g ((q ^ 3 / (1 - q ^ 3)) / (1 - q)) := by
    have hq3 : q ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
    have h0 := ((hasSum_geometric_of_lt_one (by positivity : 0 ≤ q ^ 3) hq3).mul_left
      (q ^ 3)).div_const (1 - q)
    simpa [g, div_eq_mul_inv] using h0
  have hle : ∀ m : ℕ,
      Real.exp (-Real.pi * (((m : ℝ) + 2) * ((m : ℝ) + 3) / 2)) /
          (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) ≤ g m := fun m ↦ by
    have hexp_ge : 3 + 3 * (m : ℝ) ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) / 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsq : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        rcases m with _ | m <;> [simp; exact mul_nonneg (by positivity) (by push_cast; linarith)]
      nlinarith
    have hnum : Real.exp (-Real.pi * (((m : ℝ) + 2) * ((m : ℝ) + 3) / 2)) ≤
        q ^ 3 * (q ^ 3) ^ m := by
      dsimp only [q]
      rw [← pow_mul, ← pow_add, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by
        have : ↑(3 + 3 * m) * (-Real.pi) = -Real.pi * (3 + 3 * (m : ℝ)) := by push_cast; ring
        rw [this]
        nlinarith [Real.pi_pos])
    have hden_ge : 1 - q ≤ 1 - Real.exp (-Real.pi * ((m : ℝ) + 1)) := by
      have : Real.exp (-Real.pi * ((m : ℝ) + 1)) ≤ q :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      linarith
    exact div_le_div₀ (by positivity) hnum hden hden_ge
  have htsum_le : constC3 ≤ (q ^ 3 / (1 - q ^ 3)) / (1 - q) := by
    rw [constC3_def, ← hg_sum.tsum_eq]
    exact Summable.tsum_le_tsum hle summable_constC3 hg_sum.summable
  have hbound : (q ^ 3 / (1 - q ^ 3)) / (1 - q) < 0.0001 := by
    have hq3_ub : q ^ 3 < 0.044 ^ 3 := pow_lt_pow_left₀ hq_ub hq0.le (by decide : 3 ≠ 0)
    have h1 : 1 - 0.044 ^ 3 < 1 - q ^ 3 := by linarith
    have h2 : 1 - 0.044 < 1 - q := by linarith
    have hq3_pos : 0 < 1 - q ^ 3 := by
      have : q ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
      linarith
    have hnum : q ^ 3 / (1 - q ^ 3) < 0.044 ^ 3 / (1 - 0.044 ^ 3) :=
      calc q ^ 3 / (1 - q ^ 3)
          < 0.044 ^ 3 / (1 - q ^ 3) := div_lt_div_of_pos_right hq3_ub hq3_pos
        _ ≤ 0.044 ^ 3 / (1 - 0.044 ^ 3) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1.le
    have htot : (q ^ 3 / (1 - q ^ 3)) / (1 - q) < (0.044 ^ 3 / (1 - 0.044 ^ 3)) / (1 - 0.044) :=
      calc (q ^ 3 / (1 - q ^ 3)) / (1 - q)
          < (0.044 ^ 3 / (1 - 0.044 ^ 3)) / (1 - q) := div_lt_div_of_pos_right hnum hden
        _ ≤ (0.044 ^ 3 / (1 - 0.044 ^ 3)) / (1 - 0.044) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2.le
    linarith
  linarith

/-- Nonnegativity of `constC1`, `constC2`, and `constC3`. -/
theorem constC1_nonneg (k : ℕ) : 0 ≤ constC1 k := by
  rw [constC1_def]
  exact tsum_nonneg fun _ ↦ by positivity

/-- Nonnegativity of `constC2`. -/
theorem constC2_nonneg : 0 ≤ constC2 := by
  rw [constC2_def]
  refine tsum_nonneg fun m ↦ div_nonneg (Real.exp_pos _).le ?_
  have : Real.exp (-Real.pi * ((m : ℝ) + 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity))
  linarith

/-- Nonnegativity of `constC3`. -/
theorem constC3_nonneg : 0 ≤ constC3 := by
  rw [constC3_def]
  refine tsum_nonneg fun m ↦ div_nonneg (Real.exp_pos _).le ?_
  have : Real.exp (-Real.pi * ((m : ℝ) + 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity))
  linarith

private lemma one_div_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have he : 1 - Real.exp (-x) = (Real.exp x - 1) / Real.exp x := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos x).ne']
  have hex_pos : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx]
  have hinv : (1 - Real.exp (-x))⁻¹ = 1 + 1 / (Real.exp x - 1) := by
    rw [he]; field_simp [(Real.exp_pos x).ne', hex_pos.ne']; ring
  rw [hinv]
  have hdiv : 1 / (Real.exp x - 1) ≤ 1 / x := one_div_le_one_div_of_le hx (by linarith)
  linarith

/-- Lemma `\ref{lem-bound-error}` error bound `errFunc3 c < 23.56 * c + 0.035` (`L1300`) for
$c \ge 3$. -/
theorem errFunc3_lt {c : ℕ} (hc : 3 ≤ c) : errFunc3 c < 23.56 * (c : ℝ) + 0.035 := by
  have hcR : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_lb : 3.1415 < Real.pi := Real.pi_gt_d4
  have hdelta : deltaZero c 3 ≤ 1 / 8 := deltaZero_three_le (by omega)
  have hc1_nn : 0 ≤ constC1 3 := constC1_nonneg 3
  have hc1_ub : constC1 3 < 0.2 := constC1_three_lt
  have hc2_nn : 0 ≤ constC2 := constC2_nonneg
  have hc2_ub : constC2 < 0.05 := constC2_lt
  have hc3_nn : 0 ≤ constC3 := constC3_nonneg
  have hc3_ub : constC3 < 0.0001 := constC3_lt
  have hexp1 : Real.exp (3 * Real.pi / 24) < 1.5 := by
    have hlt : 3 * Real.pi / 24 < 0.4 := by linarith
    have habs : |3 * Real.pi / 24| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have h_ub := Real.exp_bound (x := 3 * Real.pi / 24) habs (n := 4) (by decide)
    have hsum : (∑ m ∈ Finset.range 4, (3 * Real.pi / 24) ^ m / (Nat.factorial m : ℝ)) < 1.49 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      nlinarith [Real.pi_pos]
    have herr : |3 * Real.pi / 24| ^ 4 *
        ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℝ))) < 0.005 := by
      rw [abs_of_nonneg (by positivity)]
      norm_num [Nat.factorial]
      have hpow : (3 * Real.pi / 24) ^ 4 < 0.4 ^ 4 := by gcongr
      linarith
    have hle := (abs_sub_le_iff.mp h_ub).1
    linarith
  have hexp2 : Real.exp (Real.pi * deltaZero c 3) < 1.5 := by
    have hle : Real.exp (Real.pi * deltaZero c 3) ≤ Real.exp (Real.pi / 8) := by
      refine Real.exp_le_exp.mpr ?_
      calc Real.pi * deltaZero c 3 ≤ Real.pi * (1 / 8) :=
            mul_le_mul_of_nonneg_left hdelta Real.pi_pos.le
        _ = Real.pi / 8 := by ring
    have hle2 : Real.exp (Real.pi / 8) ≤ Real.exp (3 * Real.pi / 24) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hexp3 : Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) < 2.25 := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos (Real.pi * deltaZero c 3), Real.exp_pos (3 * Real.pi / 24)]
  have hden_lb : (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹ ≤ 1 + (c : ℝ) / Real.pi := by
    have h0 := one_div_one_sub_exp_neg_le (div_pos Real.pi_pos hc_pos)
    rw [one_div_div] at h0
    simpa [neg_div] using h0
  have hden_pi : 1 + (c : ℝ) / Real.pi < 0.7 * (c : ℝ) := by
    have h1 : (c : ℝ) / Real.pi < 0.319 * (c : ℝ) := by
      rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
    linarith
  have ht1 : Real.exp (3 * Real.pi / 24) * (1 + constC1 3 * Real.exp (Real.pi * deltaZero c 3)) /
      (1 - Real.exp (-Real.pi / (c : ℝ))) < 2 * (0.7 * (c : ℝ)) := by
    have hnum : Real.exp (3 * Real.pi / 24) *
        (1 + constC1 3 * Real.exp (Real.pi * deltaZero c 3)) < 2 := by
      have h1 : 1 + constC1 3 * Real.exp (Real.pi * deltaZero c 3) < 1.3 := by
        nlinarith [Real.exp_pos (Real.pi * deltaZero c 3)]
      nlinarith [Real.exp_pos (3 * Real.pi / 24)]
    have hden_pos : 0 < 1 - Real.exp (-Real.pi / (c : ℝ)) := by
      have : Real.exp (-Real.pi / (c : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hc_pos)
      linarith
    rw [div_eq_mul_inv]
    calc Real.exp (3 * Real.pi / 24) *
            (1 + constC1 3 * Real.exp (Real.pi * deltaZero c 3)) *
            (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹
        ≤ 2 * (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_right hnum.le (inv_nonneg.mpr hden_pos.le)
      _ ≤ 2 * (1 + (c : ℝ) / Real.pi) := by nlinarith
      _ < 2 * (0.7 * (c : ℝ)) := by linarith
  have ht2 : (1 / 2) * Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) *
      (1 + constC1 3) * constC2 < 0.08 := by
    have h1 : Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) * (1 + constC1 3) < 2.7 := by
      nlinarith [Real.exp_pos (Real.pi * deltaZero c 3 + 3 * Real.pi / 24)]
    nlinarith
  have ht3 : (1 / 2) * Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) *
      (1 + constC1 3) * constC3 < 0.001 := by
    have h1 : Real.exp (Real.pi * deltaZero c 3 + 3 * Real.pi / 24) * (1 + constC1 3) < 2.7 := by
      nlinarith [Real.exp_pos (Real.pi * deltaZero c 3 + 3 * Real.pi / 24)]
    nlinarith
  rw [errFunc3_def]
  linarith

end Papers.arxiv_2304_06316
