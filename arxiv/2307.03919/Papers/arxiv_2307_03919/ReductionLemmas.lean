module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diophantine Reduction and Analytic Inequality Lemmas (`arXiv:2307.03919`)

Formalization under standard Lean axioms of the reduction and analytic inequality lemmas in
Sections 2.4 and 2.5 of Bibhu Prasad Tripathy and Bijan Kumar Patel, *"Common terms of generalized
Pell and Narayana's cows sequences"* (`arXiv:2307.03919v1`):

- **Dujella–Pethő reduction**: the general triangle inequality `dujella_petho_lower_bound` for
  nearest-integer distance `Real.distInt`, the rational-pair and real-exponent reduction bounds
  `dujella_petho_of_rat` and `dujella_petho_lt_of_abs_lt`, convergent denominator bounds
  `distInt_mul_den_convergent_le` and `mul_distInt_convergent_lt_one_div_six`, and the continued
  fraction reduction statement `lemma_2_5`.
- **de Weger logarithmic and exponential inequalities**: strict and non-strict forms
  `lemma_2_6_log`, `lemma_2_6_log_le`, `lemma_2_6_exp`, and `lemma_2_6_exp_le`, together with
  Diophantine wrappers `abs_lt_of_abs_exp_sub_one_lt`,
  `abs_log_add_one_le_of_exp_sub_one_lt`,
  `abs_lt_neg_log_one_sub_div_mul_of_abs_exp_sub_one_lt`, and
  `abs_le_neg_log_one_sub_div_mul_of_abs_exp_sub_one_le`.
- **Sanchez–Luca inequality**: strict monotonicity `strictMonoOn_div_log_pow` of
  $t \mapsto t / (\log t)^m$ on $[\exp m, \infty)$, the logarithmic bound
  `log_two_pow_mul_mul_log_pow_le`, and the upper bound `lemma_2_7`.

## Main declarations

- `Papers.arxiv_2307_03919.dujella_petho_lower_bound`,
  `Papers.arxiv_2307_03919.dujella_petho_of_rat`,
  `Papers.arxiv_2307_03919.dujella_petho_lt_of_abs_lt`,
  `Papers.arxiv_2307_03919.distInt_mul_den_convergent_le`,
  `Papers.arxiv_2307_03919.mul_distInt_convergent_lt_one_div_six`,
  `Papers.arxiv_2307_03919.lemma_2_5`.
- `Papers.arxiv_2307_03919.lemma_2_6_log`, `Papers.arxiv_2307_03919.lemma_2_6_log_le`,
  `Papers.arxiv_2307_03919.lemma_2_6_exp`, `Papers.arxiv_2307_03919.lemma_2_6_exp_le`,
  `Papers.arxiv_2307_03919.abs_lt_of_abs_exp_sub_one_lt`,
  `Papers.arxiv_2307_03919.abs_log_add_one_le_of_exp_sub_one_lt`,
  `Papers.arxiv_2307_03919.abs_lt_neg_log_one_sub_div_mul_of_abs_exp_sub_one_lt`,
  `Papers.arxiv_2307_03919.abs_le_neg_log_one_sub_div_mul_of_abs_exp_sub_one_le`.
- `Papers.arxiv_2307_03919.strictMonoOn_div_log_pow`,
  `Papers.arxiv_2307_03919.log_two_pow_mul_mul_log_pow_le`,
  `Papers.arxiv_2307_03919.lemma_2_7`.

## Source correspondence

- `main.tex` (Section 2.4, , lines 205–216):
  `dujella_petho_lower_bound`, `dujella_petho_of_rat`, `dujella_petho_lt_of_abs_lt`,
  `distInt_mul_den_convergent_le`, `mul_distInt_convergent_lt_one_div_six`, `lemma_2_5`.
- `main.tex` (Section 2.5, , lines 220–229):
  `lemma_2_6_log`, `lemma_2_6_log_le`, `lemma_2_6_exp`, `lemma_2_6_exp_le`,
  `abs_lt_of_abs_exp_sub_one_lt`, `abs_log_add_one_le_of_exp_sub_one_lt`,
  `abs_lt_neg_log_one_sub_div_mul_of_abs_exp_sub_one_lt`,
  `abs_le_neg_log_one_sub_div_mul_of_abs_exp_sub_one_le`.
- `main.tex` (Section 2.5, , lines 230–232):
  `strictMonoOn_div_log_pow`, `log_two_pow_mul_mul_log_pow_le`, `lemma_2_7`.

## Formalization Notes

* Section 2.5, Lemma 2.6 (, lines 220–229): the source states both inequalities
  strictly (`<`) for `|x| < a`, which fails at `x = 0` (`lemma_2_6_strict_counterexample_zero` in
  `Main.lean`). Here `lemma_2_6_log_le` and `lemma_2_6_exp_le` hold non-strictly for all `|x| < a`,
  while `lemma_2_6_log` and `lemma_2_6_exp` hold strictly for `x ≠ 0`.
-/

public section

namespace Papers.arxiv_2307_03919

/-! ### Dujella–Pethő Diophantine reduction -/

/-- Unconditional triangle inequality for nearest-integer distance in the Dujella–Pethő reduction:
for any integer `q > 0`, reals `τ, μ, M`, and integers `0 ≤ r ≤ M` and `s`, we have
`‖μ q‖ - M ‖τ q‖ ≤ q |r τ - s + μ|`. -/
theorem dujella_petho_lower_bound {q : ℕ} (hq : 0 < q) (τ μ M : ℝ)
    {r : ℤ} (hr0 : 0 ≤ r) (hrM : (r : ℝ) ≤ M) (s : ℤ) :
    Real.distInt (μ * q) - M * Real.distInt (τ * q) ≤ (q : ℝ) * |r * τ - s + μ| := by
  obtain ⟨p, hp⟩ := Real.exists_int_distInt_eq (τ * q)
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (μ * q)
  have hmhalf : |μ * q - m| ≤ 1 / 2 := hm ▸ Real.distInt_le_half (μ * q)
  have hq0 : (0 : ℝ) ≤ q := (Nat.cast_pos.mpr hq).le
  have hr0R : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hid : (q : ℝ) * (r * τ - s + μ) =
      ((r * p - (q : ℤ) * s + m : ℤ) : ℝ) + ((μ * q - m) + r * (τ * q - p)) := by
    push_cast
    ring
  have hprod : (q : ℝ) * |r * τ - s + μ| = |(q : ℝ) * (r * τ - s + μ)| := by
    rw [abs_mul, abs_of_nonneg hq0]
  have hrM_mul : (r : ℝ) * |τ * q - p| ≤ M * |τ * q - p| :=
    mul_le_mul_of_nonneg_right hrM (abs_nonneg _)
  rw [hprod, hid, hp, hm]
  rcases eq_or_ne (r * p - (q : ℤ) * s + m) 0 with hk | hk
  · rw [hk, Int.cast_zero, zero_add]
    have htri : |μ * q - m| ≤ |(μ * q - m) + (r : ℝ) * (τ * q - p)| + |(r : ℝ) * (τ * q - p)| := by
      simpa using abs_add_le ((μ * q - m) + (r : ℝ) * (τ * q - p)) (-((r : ℝ) * (τ * q - p)))
    rw [abs_mul, abs_of_nonneg hr0R] at htri
    linarith
  · have hk1 : (1 : ℝ) ≤ |((r * p - (q : ℤ) * s + m : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hk
    have htri : |((r * p - (q : ℤ) * s + m : ℤ) : ℝ)| ≤
        |((r * p - (q : ℤ) * s + m : ℤ) : ℝ) + ((μ * q - m) + (r : ℝ) * (τ * q - p))| +
          |(μ * q - m) + (r : ℝ) * (τ * q - p)| := by
      have := abs_add_le
        (((r * p - (q : ℤ) * s + m : ℤ) : ℝ) + ((μ * q - m) + (r : ℝ) * (τ * q - p)))
        (-((μ * q - m) + (r : ℝ) * (τ * q - p)))
      rw [abs_neg] at this
      convert this using 2
      ring
    have htri2 : |(μ * q - m) + (r : ℝ) * (τ * q - p)| ≤
        |μ * q - m| + (r : ℝ) * |τ * q - p| := by
      calc |(μ * q - m) + (r : ℝ) * (τ * q - p)|
          ≤ |μ * q - m| + |(r : ℝ) * (τ * q - p)| := abs_add_le _ _
        _ = |μ * q - m| + (r : ℝ) * |τ * q - p| := by rw [abs_mul, abs_of_nonneg hr0R]
    linarith

/-- Rational-pair Dujella–Pethő reduction: if `0 < A`, `1 < C`, `q > 0`, and
`0 < ε ≤ ‖μ q‖ - M ‖τ q‖`, then no integers `0 ≤ r ≤ M` and `s` satisfy
`|r τ - s + μ| < A C ^ (-t)` for any real `t ≥ log (A q / ε) / log C`. -/
theorem dujella_petho_of_rat {A C τ μ M ε t : ℝ} (hA : 0 < A) (hC : 1 < C)
    {q : ℕ} (hq : 0 < q) (hε : 0 < ε)
    (hεle : ε ≤ Real.distInt (μ * q) - M * Real.distInt (τ * q))
    {r s : ℤ} (hr0 : 0 ≤ r) (hrM : (r : ℝ) ≤ M)
    (ht : Real.log (A * q / ε) / Real.log C ≤ t) :
    ¬ (|r * τ - s + μ| < A * C ^ (-t)) := by
  intro hlt
  have hC0 : 0 < C := zero_lt_one.trans hC
  have hlogC : 0 < Real.log C := Real.log_pos hC
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog_le : Real.log (A * q / ε) ≤ t * Real.log C := (div_le_iff₀ hlogC).mp ht
  have hexp_le : A * q / ε ≤ C ^ t := by
    have hpos : 0 < A * q / ε := by positivity
    rw [Real.rpow_def_of_pos hC0, mul_comm (Real.log C) t, ← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_le
  have hCt0 : 0 < C ^ t := Real.rpow_pos_of_pos hC0 t
  have hqA_le : (q : ℝ) * (A * C ^ (-t)) ≤ ε := by
    rw [Real.rpow_neg hC0.le]
    have h1 : A * q ≤ C ^ t * ε := (div_le_iff₀ hε).mp hexp_le
    calc (q : ℝ) * (A * (C ^ t)⁻¹) = (A * q) / C ^ t := by ring
      _ ≤ (C ^ t * ε) / C ^ t := div_le_div_of_nonneg_right h1 hCt0.le
      _ = ε := mul_div_cancel_left₀ ε hCt0.ne'
  have hlow := dujella_petho_lower_bound hq τ μ M hr0 hrM s
  have hq_lt : (q : ℝ) * |r * τ - s + μ| < (q : ℝ) * (A * C ^ (-t)) :=
    mul_lt_mul_of_pos_left hlt hqR
  linarith

/-- Upper bound form of the Dujella–Pethő reduction: if `0 < A`, `1 < C`, `q > 0`,
`0 < ε ≤ ‖μ q‖ - M ‖τ q‖`, `0 ≤ r ≤ M`, and `|r τ - s + μ| < A C ^ (-t)`, then
`t < log (A q / ε) / log C`. -/
theorem dujella_petho_lt_of_abs_lt {A C τ μ M ε t : ℝ} (hA : 0 < A) (hC : 1 < C)
    {q : ℕ} (hq : 0 < q) (hε : 0 < ε)
    (hεle : ε ≤ Real.distInt (μ * q) - M * Real.distInt (τ * q))
    {r s : ℤ} (hr0 : 0 ≤ r) (hrM : (r : ℝ) ≤ M)
    (hlt : |r * τ - s + μ| < A * C ^ (-t)) :
    t < Real.log (A * q / ε) / Real.log C :=
  lt_of_not_ge fun ht ↦ dujella_petho_of_rat hA hC hq hε hεle hr0 hrM ht hlt

/-- For the `k`-th convergent `p / q` of `τ`, the nearest-integer distance of `τ * q` is at most
`1 / q_{k+1}`. -/
theorem distInt_mul_den_convergent_le (τ : ℝ) (k : ℕ) :
    Real.distInt (τ * (τ.convergent k).den) ≤ 1 / (τ.convergent (k + 1)).den := by
  set q : ℕ := (τ.convergent k).den
  set p : ℤ := (τ.convergent k).num
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (τ.convergent k).pos
  have hconv : τ * q - p = q * (τ - (τ.convergent k : ℝ)) := by
    rw [Rat.cast_def]
    field_simp
    ring
  calc Real.distInt (τ * q)
      ≤ |τ * q - p| := Real.distInt_le_abs_sub_int (τ * q) p
    _ = (q : ℝ) * |τ - (τ.convergent k : ℝ)| := by rw [hconv, abs_mul, abs_of_nonneg hq0.le]
    _ ≤ (q : ℝ) * (1 / (q * (τ.convergent (k + 1)).den)) :=
        mul_le_mul_of_nonneg_left (Real.abs_sub_convergent_le τ k) hq0.le
    _ = 1 / (τ.convergent (k + 1)).den := by
        have hq'0 : (0 : ℝ) < (τ.convergent (k + 1)).den :=
          Nat.cast_pos.mpr (τ.convergent (k + 1)).pos
        field_simp

/-- When `M > 0` and the convergent denominator `q` of `τ` satisfies `q > 6 M`, we have
`M ‖τ q‖ < 1 / 6`. -/
theorem mul_distInt_convergent_lt_one_div_six {τ : ℝ} {M k : ℕ} (hM : 0 < M)
    (hq : 6 * M < (τ.convergent k).den) :
    (M : ℝ) * Real.distInt (τ * (τ.convergent k).den) < 1 / 6 := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hqR : (0 : ℝ) < (τ.convergent k).den := Nat.cast_pos.mpr (τ.convergent k).pos
  have hmono : ((τ.convergent k).den : ℝ) ≤ (τ.convergent (k + 1)).den := by
    exact_mod_cast Real.monotone_den_convergent τ k.le_succ
  have h1 : Real.distInt (τ * (τ.convergent k).den) ≤ 1 / (τ.convergent k).den :=
    (distInt_mul_den_convergent_le τ k).trans (one_div_le_one_div_of_le hqR hmono)
  have h2 : (M : ℝ) * Real.distInt (τ * (τ.convergent k).den) ≤ M / (τ.convergent k).den := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1 hMR.le
  have h6M : 6 * (M : ℝ) < (τ.convergent k).den := by exact_mod_cast hq
  have h3 : (M : ℝ) / (τ.convergent k).den < 1 / 6 := by
    rw [div_lt_div_iff₀ hqR (by norm_num)]
    linarith
  exact h2.trans_lt h3

/-- Continued-fraction Dujella–Pethő reduction lemma: for real `τ`, `A > 0`, `C > 1`, a
positive integer `M`, a convergent denominator `q > 6 M` of `τ` with
`ε = ‖μ q‖ - M ‖τ q‖ > 0`, there are no natural numbers `r, s, t` with `r ≤ M`,
`t ≥ log (A q / ε) / log C`, and `0 < |r τ - s + μ| < A C ^ (-t)`. -/
theorem lemma_2_5 {τ A C μ : ℝ} (hA : 0 < A) (hC : 1 < C)
    {M k : ℕ} (hM : 0 < M) (hq : 6 * M < (τ.convergent k).den)
    (hε : 0 < Real.distInt (μ * (τ.convergent k).den) -
      (M : ℝ) * Real.distInt (τ * (τ.convergent k).den))
    {r s t : ℕ} (hrM : r ≤ M)
    (ht : Real.log (A * (τ.convergent k).den /
      (Real.distInt (μ * (τ.convergent k).den) -
        (M : ℝ) * Real.distInt (τ * (τ.convergent k).den))) / Real.log C ≤ t) :
    ¬ (0 < |(r : ℝ) * τ - s + μ| ∧ |(r : ℝ) * τ - s + μ| < A * C ^ (-(t : ℝ))) := by
  rintro ⟨_, hlt⟩
  have h6M_pos : 0 < 6 * M := Nat.mul_pos (by norm_num) hM
  have hq_pos : 0 < (τ.convergent k).den := h6M_pos.trans hq
  have hr0Z : (0 : ℤ) ≤ r := by omega
  have hlt' : |((r : ℤ) : ℝ) * τ - ((s : ℤ) : ℝ) + μ| < A * C ^ (-(t : ℝ)) := by
    simpa only [Int.cast_natCast] using hlt
  exact dujella_petho_of_rat hA hC hq_pos hε le_rfl hr0Z (by exact_mod_cast hrM) ht hlt'

/-! ### de Weger's logarithmic and exponential inequalities -/

/-- Strict logarithmic inequality of de Weger: for `0 < a < 1` and `0 < |x| < a`,
`|log (1 + x)| < (-log (1 - a) / a) * |x|`. -/
theorem lemma_2_6_log {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hxa : |x| < a)
    (hx0 : x ≠ 0) :
    |Real.log (1 + x)| < (-Real.log (1 - a) / a) * |x| := by
  have ha_log : a < -Real.log (1 - a) := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - a) (by linarith : 1 - a ≠ 1)
    linarith
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · set y : ℝ := -x
    have hxy : x = -y := by ring
    have hy0 : 0 < y := neg_pos.mpr hx_neg
    have hya : y < a := by
      rw [abs_of_neg hx_neg] at hxa
      exact hxa
    have hy1 : y < 1 := hya.trans ha1
    have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
    have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
    have hlog_neg : Real.log (1 + x) < 0 := by
      rw [show 1 + x = 1 - y by ring]
      exact Real.log_neg h1y_pos (by linarith)
    rw [abs_of_neg hlog_neg, abs_of_neg hx_neg, hxy]
    have h_inv_gt : 1 < (1 - y)⁻¹ := (one_lt_inv₀ h1y_pos).mpr (by linarith)
    have h1 : -Real.log (1 - y) < y * (1 - y)⁻¹ := by
      have hlt := Real.log_lt_sub_one_of_pos (zero_lt_one.trans h_inv_gt) h_inv_gt.ne'
      rw [Real.log_inv] at hlt
      have hid : (1 - y)⁻¹ - 1 = y * (1 - y)⁻¹ := by
        field_simp
        ring
      linarith
    have h_quot_pos : 0 < (1 - a) / (1 - y) := div_pos h1a_pos h1y_pos
    have h_quot_lt : (1 - a) / (1 - y) < 1 := (div_lt_one h1y_pos).mpr (by linarith)
    have h2 : (a - y) * (1 - y)⁻¹ < -Real.log (1 - a) - (-Real.log (1 - y)) := by
      have hlt := Real.log_lt_sub_one_of_pos h_quot_pos h_quot_lt.ne
      rw [Real.log_div h1a_pos.ne' h1y_pos.ne'] at hlt
      have hid : (1 - a) / (1 - y) - 1 = -((a - y) * (1 - y)⁻¹) := by
        field_simp
        ring
      linarith
    have h3 : (a - y) * (-Real.log (1 - y)) < y * ((a - y) * (1 - y)⁻¹) := by
      have hmul := mul_lt_mul_of_pos_left h1 (sub_pos.mpr hya)
      linarith
    have h4 : y * ((a - y) * (1 - y)⁻¹) < y * (-Real.log (1 - a) - (-Real.log (1 - y))) :=
      mul_lt_mul_of_pos_left h2 hy0
    have h5 : a * (-Real.log (1 - y)) < y * (-Real.log (1 - a)) := by linarith
    rw [show 1 + -y = 1 - y by ring, neg_neg, div_mul_eq_mul_div, lt_div_iff₀ ha0]
    linarith
  · have hx_lt : x < a := (abs_of_pos hx_pos) ▸ hxa
    have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    rw [abs_of_pos hlog_pos, abs_of_pos hx_pos]
    have h1 : Real.log (1 + x) < x := by
      have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + x) (by linarith : 1 + x ≠ 1)
      linarith
    have h2 : 1 < -Real.log (1 - a) / a := (one_lt_div ha0).mpr ha_log
    have h3 : x < (-Real.log (1 - a) / a) * x := (lt_mul_iff_one_lt_left hx_pos).mpr h2
    exact h1.trans h3

/-- Non-strict logarithmic inequality of de Weger: for `0 < a < 1` and `|x| < a`,
`|log (1 + x)| ≤ (-log (1 - a) / a) * |x|`. -/
theorem lemma_2_6_log_le {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hxa : |x| < a) :
    |Real.log (1 + x)| ≤ (-Real.log (1 - a) / a) * |x| := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact (lemma_2_6_log ha0 ha1 hxa hx).le

/-- Strict exponential inequality of de Weger: for `0 < a` and `0 < |x| < a`,
`|x| < (a / (1 - exp (-a))) * |exp x - 1|`. -/
theorem lemma_2_6_exp {a x : ℝ} (ha0 : 0 < a) (hxa : |x| < a)
    (hx0 : x ≠ 0) :
    |x| < (a / (1 - Real.exp (-a))) * |Real.exp x - 1| := by
  have hexp_a_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha0)
  have hden_pos : 0 < 1 - Real.exp (-a) := sub_pos.mpr hexp_a_lt
  have ha_gt : 1 - Real.exp (-a) < a := by
    have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr ha0.ne')
    linarith
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · set y : ℝ := -x
    have hxy : x = -y := by ring
    have hy0 : 0 < y := neg_pos.mpr hx_neg
    have hya : y < a := by
      rw [abs_of_neg hx_neg] at hxa
      exact hxa
    have hexp_x_lt : Real.exp x < 1 := by
      rw [hxy]
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy0)
    rw [abs_of_neg hx_neg, abs_of_neg (sub_neg.mpr hexp_x_lt), hxy, neg_neg, neg_sub]
    have hexp_y_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
    have h1 : y * Real.exp (-y) < 1 - Real.exp (-y) := by
      have hlt := Real.add_one_lt_exp hy0.ne'
      have hmul := mul_lt_mul_of_pos_right hlt hexp_y_pos
      have hid : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have h2 : Real.exp (-y) - Real.exp (-a) < (a - y) * Real.exp (-y) := by
      have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hya.ne)
      have hmul := mul_lt_mul_of_pos_right hlt hexp_y_pos
      have hid : Real.exp (y - a) * Real.exp (-y) = Real.exp (-a) := by
        rw [← Real.exp_add]
        ring_nf
      linarith
    have h3 : y * (Real.exp (-y) - Real.exp (-a)) < (a - y) * (y * Real.exp (-y)) := by
      have hmul := mul_lt_mul_of_pos_left h2 hy0
      linarith
    have h4 : (a - y) * (y * Real.exp (-y)) < (a - y) * (1 - Real.exp (-y)) :=
      mul_lt_mul_of_pos_left h1 (sub_pos.mpr hya)
    have h5 : y * (1 - Real.exp (-a)) < a * (1 - Real.exp (-y)) := by linarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
    exact h5
  · have hx_lt : x < a := (abs_of_pos hx_pos) ▸ hxa
    have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx_pos
    rw [abs_of_pos hx_pos, abs_of_pos (sub_pos.mpr hexp_gt)]
    have h1 : x < Real.exp x - 1 := by
      have hlt := Real.add_one_lt_exp hx_pos.ne'
      linarith
    have h2 : (1 - Real.exp (-a)) * x < a * x := mul_lt_mul_of_pos_right ha_gt hx_pos
    have h3 : a * x < a * (Real.exp x - 1) := mul_lt_mul_of_pos_left h1 ha0
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
    linarith

/-- Non-strict exponential inequality of de Weger: for `0 < a` and `|x| < a`,
`|x| ≤ (a / (1 - exp (-a))) * |exp x - 1|`. -/
theorem lemma_2_6_exp_le {a x : ℝ} (ha0 : 0 < a) (hxa : |x| < a) :
    |x| ≤ (a / (1 - Real.exp (-a))) * |Real.exp x - 1| := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact (lemma_2_6_exp ha0 hxa hx).le

/-- Monotonicity bound for `|exp x - 1|`: if `a > 0` and `|exp x - 1| < 1 - exp (-a)`, then
`|x| < a`. -/
theorem abs_lt_of_abs_exp_sub_one_lt {a x : ℝ} (ha0 : 0 < a)
    (hx : |Real.exp x - 1| < 1 - Real.exp (-a)) :
    |x| < a := by
  by_contra hle
  rw [not_lt] at hle
  rcases le_or_gt 0 x with hx0 | hx0
  · have hax : a ≤ x := (abs_of_nonneg hx0) ▸ hle
    have hexp_a : Real.exp a ≤ Real.exp x := Real.exp_le_exp.mpr hax
    have hexp_a_gt : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha0
    have hsum : 2 < Real.exp a + Real.exp (-a) := by
      have hsq : 0 < (Real.exp a - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp_a_gt)
      have hinv : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
      rw [hinv]
      have hpos : 0 < Real.exp a := Real.exp_pos a
      have hmul : 2 * Real.exp a < (Real.exp a + (Real.exp a)⁻¹) * Real.exp a := by
        calc 2 * Real.exp a < (Real.exp a - 1) ^ 2 + 2 * Real.exp a := by linarith
          _ = Real.exp a * Real.exp a + 1 := by ring
          _ = (Real.exp a + (Real.exp a)⁻¹) * Real.exp a := by field_simp
      exact lt_of_mul_lt_mul_right hmul hpos.le
    have hge : 1 - Real.exp (-a) ≤ |Real.exp x - 1| := by
      have hpos : 0 ≤ Real.exp x - 1 := by linarith
      rw [abs_of_nonneg hpos]
      linarith
    linarith
  · have hxa : x ≤ -a := by
      rw [abs_of_neg hx0] at hle
      linarith
    have hexp_x : Real.exp x ≤ Real.exp (-a) := Real.exp_le_exp.mpr hxa
    have hexp_a_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha0)
    have hge : 1 - Real.exp (-a) ≤ |Real.exp x - 1| := by
      rw [abs_of_neg (by linarith : Real.exp x - 1 < 0)]
      linarith
    linarith

/-- Convenient Diophantine wrapper for de Weger's exponential inequality: if `0 < a` and
`|exp x - 1| ≤ b < 1 - exp (-a)`, then `|x| ≤ (a / (1 - exp (-a))) * b`. -/
theorem abs_log_add_one_le_of_exp_sub_one_lt {a x b : ℝ} (ha0 : 0 < a)
    (hxb : |Real.exp x - 1| ≤ b) (hb : b < 1 - Real.exp (-a)) :
    |x| ≤ (a / (1 - Real.exp (-a))) * b := by
  have hxa : |x| < a := abs_lt_of_abs_exp_sub_one_lt ha0 (hxb.trans_lt hb)
  have hle := lemma_2_6_exp_le ha0 hxa
  have hcoeff : 0 ≤ a / (1 - Real.exp (-a)) := by
    have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha0))
    positivity
  exact hle.trans (mul_le_mul_of_nonneg_left hxb hcoeff)

/-- Strict logarithmic Diophantine wrapper for de Weger's inequality: if `0 < a < 1` and
`|exp x - 1| < b ≤ a`, then `|x| < (-log (1 - a) / a) * b`. -/
theorem abs_lt_neg_log_one_sub_div_mul_of_abs_exp_sub_one_lt {a x b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hxb : |Real.exp x - 1| < b) (hb : b ≤ a) :
    |x| < (-Real.log (1 - a) / a) * b := by
  have hxa : |Real.exp x - 1| < a := hxb.trans_le hb
  have hle := lemma_2_6_log_le ha0 ha1 hxa
  have hid : 1 + (Real.exp x - 1) = Real.exp x := by ring
  rw [hid, Real.log_exp] at hle
  have hlog_neg : Real.log (1 - a) < 0 := Real.log_neg (sub_pos.mpr ha1) (by linarith)
  have hcoeff : 0 < -Real.log (1 - a) / a := div_pos (neg_pos.mpr hlog_neg) ha0
  exact hle.trans_lt (mul_lt_mul_of_pos_left hxb hcoeff)

/-- Non-strict logarithmic Diophantine wrapper for de Weger's inequality: if `0 < a < 1` and
`|exp x - 1| ≤ b < a`, then `|x| ≤ (-log (1 - a) / a) * b`. -/
theorem abs_le_neg_log_one_sub_div_mul_of_abs_exp_sub_one_le {a x b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hxb : |Real.exp x - 1| ≤ b) (hb : b < a) :
    |x| ≤ (-Real.log (1 - a) / a) * b := by
  have hxa : |Real.exp x - 1| < a := hxb.trans_lt hb
  have hle := lemma_2_6_log_le ha0 ha1 hxa
  have hid : 1 + (Real.exp x - 1) = Real.exp x := by ring
  rw [hid, Real.log_exp] at hle
  have hlog_neg : Real.log (1 - a) < 0 := Real.log_neg (sub_pos.mpr ha1) (by linarith)
  have hcoeff : 0 ≤ -Real.log (1 - a) / a := div_nonneg (neg_nonneg.mpr hlog_neg.le) ha0.le
  exact hle.trans (mul_le_mul_of_nonneg_left hxb hcoeff)

/-! ### Sanchez–Luca inequality -/

/-- For every integer `m ≥ 1`, the function `t ↦ t / (log t) ^ m` is strictly increasing on
`[exp m, ∞)`. -/
theorem strictMonoOn_div_log_pow {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun t : ℝ ↦ t / (Real.log t) ^ m) (Set.Ici (Real.exp m)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_gt : 1 < Real.exp m := Real.one_lt_exp_iff.mpr hm_pos
  have h_cont : ContinuousOn (fun t : ℝ ↦ t / (Real.log t) ^ m) (Set.Icc a b) := by
    refine ContinuousOn.div continuousOn_id ((Real.continuousOn_log.mono ?_).pow m) ?_
    · intro t ht
      simp only [Set.mem_Icc] at ht
      have ht1 : 1 < t := hexp_gt.trans_le (ha.trans ht.1)
      exact (zero_lt_one.trans ht1).ne'
    · intro t ht
      simp only [Set.mem_Icc] at ht
      have ht1 : 1 < t := hexp_gt.trans_le (ha.trans ht.1)
      exact pow_ne_zero m (Real.log_pos ht1).ne'
  let f' : ℝ → ℝ := fun t ↦
    (Real.log t - m) * (Real.log t) ^ (m - 1) / ((Real.log t) ^ m) ^ 2
  have h_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s : ℝ ↦ s / (Real.log s) ^ m) (f' t) t := by
    intro t ht
    simp only [Set.mem_Ioo] at ht
    have ht1 : 1 < t := hexp_gt.trans_le (ha.trans ht.1.le)
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hden_ne : (Real.log t) ^ m ≠ 0 := pow_ne_zero m hlog_pos.ne'
    have hd := (hasDerivAt_id t).div ((Real.hasDerivAt_log ht0).pow m) hden_ne
    refine hd.congr_deriv ?_
    change (1 * (Real.log t) ^ m - t * ((m : ℝ) * (Real.log t) ^ (m - 1) * t⁻¹)) /
        ((Real.log t) ^ m) ^ 2 =
      (Real.log t - m) * (Real.log t) ^ (m - 1) / ((Real.log t) ^ m) ^ 2
    have hpow : (Real.log t) ^ m = Real.log t * (Real.log t) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    rw [hpow]
    field_simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ t / (Real.log t) ^ m) f' hab h_cont h_deriv
  simp only [Set.mem_Ioo] at hc
  have hac : Real.exp m < c := ha.trans_lt hc.1
  have hc1 : 1 < c := hexp_gt.trans hac
  have hlog_c_pos : 0 < Real.log c := Real.log_pos hc1
  have hm_lt_log : (m : ℝ) < Real.log c := by
    rw [← Real.log_exp m]
    exact Real.log_lt_log (Real.exp_pos m) hac
  have hf'_pos : 0 < f' c := by
    change 0 < (Real.log c - m) * (Real.log c) ^ (m - 1) / ((Real.log c) ^ m) ^ 2
    have hnum : 0 < (Real.log c - m) * (Real.log c) ^ (m - 1) :=
      mul_pos (sub_pos.mpr hm_lt_log) (pow_pos hlog_c_pos (m - 1))
    have hden : 0 < ((Real.log c) ^ m) ^ 2 := sq_pos_of_pos (pow_pos hlog_c_pos m)
    exact div_pos hnum hden
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hdiff_pos : 0 < b / (Real.log b) ^ m - a / (Real.log a) ^ m := by
    rw [hslope] at hf'_pos
    exact (div_pos_iff_of_pos_right hsub_pos).mp hf'_pos
  linarith

/-- Logarithmic bound for the Sanchez–Luca inequality: for `m ≥ 1` and `S ≥ (4 m^2)^m`,
`log (2 ^ m * S * (log S) ^ m) ≤ 2 * log S`. -/
theorem log_two_pow_mul_mul_log_pow_le {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    (hS : ((4 * m ^ 2 : ℝ) ^ m) ≤ S) :
    Real.log (2 ^ m * S * (Real.log S) ^ m) ≤ 2 * Real.log S := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbase_ge : (4 : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
    have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    nlinarith
  have hpow_ge : (4 : ℝ) ^ m ≤ (4 * (m : ℝ) ^ 2) ^ m :=
    pow_le_pow_left₀ (by norm_num) hbase_ge m
  have h4_le_pow : (4 : ℝ) ≤ (4 : ℝ) ^ m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hm
  have hS_pos : 0 < S := by linarith
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h4m2_eq : (4 * (m : ℝ) ^ 2) ^ m = (2 * (m : ℝ)) ^ (2 * m) := by
    rw [pow_mul, show (2 * (m : ℝ)) ^ 2 = 4 * (m : ℝ) ^ 2 by ring]
  have hlogS_ge : 2 * (m : ℝ) * (Real.log 2 + Real.log m) ≤ Real.log S := by
    have h1 : Real.log ((2 * (m : ℝ)) ^ (2 * m)) ≤ Real.log S :=
      Real.log_le_log (pow_pos h2m_pos (2 * m)) (h4m2_eq ▸ hS)
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hm_pos.ne'] at h1
    linarith
  set u : ℝ := Real.log S / m
  have hu_ge : 2 * (Real.log 2 + Real.log m) ≤ u := by
    rw [le_div_iff₀ hm_pos]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hu_pos : 0 < u := by linarith
  have hlog_u_le : Real.log u ≤ u / 2 := by
    have hsqrt_pos : 0 < √u := Real.sqrt_pos.mpr hu_pos
    have h1 : Real.log √u ≤ √u - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log u = 2 * Real.log √u := by
      rw [Real.log_sqrt hu_pos.le]
      ring
    have h3 : 2 * (√u - 1) ≤ u / 2 := by
      nlinarith [Real.sq_sqrt hu_pos.le, sq_nonneg (√u - 2)]
    linarith
  have hlogS_eq : Real.log S = (m : ℝ) * u := (mul_div_cancel₀ (Real.log S) hm_pos.ne').symm
  have hlogS_pos : 0 < Real.log S := by
    rw [hlogS_eq]
    exact mul_pos hm_pos hu_pos
  have hlog_logS : Real.log (Real.log S) ≤ u - Real.log 2 := by
    rw [hlogS_eq, Real.log_mul hm_pos.ne' hu_pos.ne']
    linarith
  have hlogB : Real.log (2 ^ m * S * (Real.log S) ^ m) =
      (m : ℝ) * Real.log 2 + Real.log S + (m : ℝ) * Real.log (Real.log S) := by
    rw [Real.log_mul (by positivity) (pow_ne_zero m hlogS_pos.ne'),
      Real.log_mul (pow_ne_zero m two_ne_zero) hS_pos.ne',
      Real.log_pow, Real.log_pow]
  have hm_mul : (m : ℝ) * Real.log 2 + (m : ℝ) * Real.log (Real.log S) ≤ Real.log S := by
    have hmul := mul_le_mul_of_nonneg_left hlog_logS hm_pos.le
    linarith
  linarith

/-- Sanchez–Luca inequality: if `m ≥ 1`, `S ≥ (4 m^2)^m`, `x > 1`, and `x / (log x)^m < S`,
then `x < 2 ^ m * S * (log S)^m`. -/
theorem lemma_2_7 {m : ℕ} (hm : 1 ≤ m) {S x : ℝ} (hS : ((4 * m ^ 2 : ℝ) ^ m) ≤ S)
    (hx1 : 1 < x) (hxS : x / (Real.log x) ^ m < S) :
    x < 2 ^ m * S * (Real.log S) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hbase_ge : (4 : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
  have hexp_lt_4 : Real.exp 1 < 4 := Real.exp_one_lt_three.trans (by norm_num)
  have hexp_m_lt_S : Real.exp m < S := by
    have h1 : Real.exp m = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    have h2 : (Real.exp 1) ^ m < (4 : ℝ) ^ m :=
      pow_lt_pow_left₀ hexp_lt_4 (Real.exp_pos 1).le (by omega : m ≠ 0)
    have h3 : (4 : ℝ) ^ m ≤ (4 * (m : ℝ) ^ 2) ^ m :=
      pow_le_pow_left₀ (by norm_num) hbase_ge m
    exact (h1.trans_lt h2).trans_le (h3.trans hS)
  have hexp_gt_1 : 1 < Real.exp m := Real.one_lt_exp_iff.mpr hm_pos
  have hS_gt_1 : 1 < S := hexp_gt_1.trans hexp_m_lt_S
  have hlogS_gt_m : (m : ℝ) < Real.log S := by
    rw [← Real.log_exp m]
    exact Real.log_lt_log (Real.exp_pos m) hexp_m_lt_S
  have hlogS_gt_1 : 1 < Real.log S := hm_ge.trans_lt hlogS_gt_m
  have h2m_ge_1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hlogSm_ge_1 : (1 : ℝ) ≤ (Real.log S) ^ m := one_le_pow₀ hlogS_gt_1.le
  set B : ℝ := 2 ^ m * S * (Real.log S) ^ m
  have hS_le_B : S ≤ B := by
    have hS_pos : 0 < S := zero_lt_one.trans hS_gt_1
    calc S = 1 * S * 1 := by ring
      _ ≤ 2 ^ m * S * 1 := by gcongr
      _ ≤ 2 ^ m * S * (Real.log S) ^ m := by gcongr
  have hexp_m_lt_B : Real.exp m < B := hexp_m_lt_S.trans_le hS_le_B
  rcases le_or_gt x (Real.exp m) with hx_le | hx_gt
  · have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
    have hlogx_le : Real.log x ≤ m := by
      rw [← Real.log_exp m]
      exact Real.log_le_log (zero_lt_one.trans hx1) hx_le
    have hx_lt_mul : x < S * (Real.log x) ^ m :=
      (div_lt_iff₀ (pow_pos hlogx_pos m)).mp hxS
    have hS_pos : 0 < S := zero_lt_one.trans hS_gt_1
    calc x < S * (Real.log x) ^ m := hx_lt_mul
      _ ≤ S * (m : ℝ) ^ m := by gcongr
      _ ≤ 1 * S * (Real.log S) ^ m := by
          rw [one_mul]
          gcongr
      _ ≤ 2 ^ m * S * (Real.log S) ^ m := by gcongr
  · have hlogB_pos : 0 < Real.log B := Real.log_pos (hexp_gt_1.trans hexp_m_lt_B)
    have hlogB_le : Real.log B ≤ 2 * Real.log S := log_two_pow_mul_mul_log_pow_le hm hS
    have hlogB_pow : (Real.log B) ^ m ≤ 2 ^ m * (Real.log S) ^ m := by
      have h1 : (Real.log B) ^ m ≤ (2 * Real.log S) ^ m :=
        pow_le_pow_left₀ hlogB_pos.le hlogB_le m
      rwa [mul_pow] at h1
    have hS_le_fB : S ≤ B / (Real.log B) ^ m := by
      have hden_pos : 0 < (Real.log B) ^ m := pow_pos hlogB_pos m
      rw [le_div_iff₀ hden_pos]
      have hS_pos : 0 < S := zero_lt_one.trans hS_gt_1
      calc S * (Real.log B) ^ m
          ≤ S * (2 ^ m * (Real.log S) ^ m) := mul_le_mul_of_nonneg_left hlogB_pow hS_pos.le
        _ = B := by simp only [B]; ring
    have hf_lt : x / (Real.log x) ^ m < B / (Real.log B) ^ m := hxS.trans_le hS_le_fB
    have hmono := strictMonoOn_div_log_pow hm
    by_contra hle
    rw [not_lt] at hle
    have hle' : B / (Real.log B) ^ m ≤ x / (Real.log x) ^ m :=
      hmono.monotoneOn hexp_m_lt_B.le hx_gt.le hle
    linarith

end Papers.arxiv_2307_03919
