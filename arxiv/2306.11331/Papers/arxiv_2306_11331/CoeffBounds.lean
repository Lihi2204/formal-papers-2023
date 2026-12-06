module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On a
   conjecture of Levesque and Waldschmidt", arXiv:2306.11331, https://arxiv.org/abs/2306.11331v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11331.Separation

import Papers.arxiv_2306_11331.SmallN
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Root Size, Linear-Form Estimates, and Unit-Exponent Bounds

Formalization of Lemma 4, the linear-form estimates `\eqref{eq: betakl-lb}`,
`\eqref{eq: betaj-ub}`, and `\eqref{eq: alphaj-y}`, Lemma 5, Lemma 6, and the Siegel linear-form
estimates `\eqref{eq: LF}` and `\eqref{eq: lambdaprime}` for Tobias Hilgart and Volker Ziegler,
*On a conjecture of Levesque and Waldschmidt* (`arXiv:2306.11331`).

## Main declarations

* `Papers.arxiv_2306_11331.rpow_neg_le_of_large`: effective `n ≥ N` threshold making
  `n ^ (-c₁ * τ) ≤ δ` under `MainCondition ε s t`.
* `Papers.arxiv_2306_11331.abs_alpha_sub_gt_half_max`,
  `Papers.arxiv_2306_11331.abs_alpha_sub_le_two_max`: two-sided comparison of
  `|α_p - α_q|` against `max |α_p| |α_q|`.
* `Papers.arxiv_2306_11331.abs_log_one_add_le`,
  `Papers.arxiv_2306_11331.abs_log_one_sub_le`: elementary logarithm bounds
  `|log (1 ± x)| ≤ 2 |x|` for `|x| ≤ 1 / 2`.
* `Papers.arxiv_2306_11331.lem_alphamax_uncond`,
  `Papers.arxiv_2306_11331.lem_alphamax_of_sep`,
  `Papers.arxiv_2306_11331.lem_alphamax_of_lt_eps`: Lemma 4,
  giving both the unconditional `n ^ (0.19 τ)` lower bound for all `n ≥ 3` and the sharp
  `n ^ (c₁ τ)` lower bound under `MainCondition ε s t`, together with the `n ^ (3 τ)` upper bound.
* `Papers.arxiv_2306_11331.betakl_lb`, `Papers.arxiv_2306_11331.betaj_ub`,
  `Papers.arxiv_2306_11331.x_ne_zero_of_abs_y_ge_two`, `Papers.arxiv_2306_11331.eq_alphaj_y`,
  `Papers.arxiv_2306_11331.lem_alphasalad`,
  `Papers.arxiv_2306_11331.lem_alphasalad_large_n`: equations `\eqref{eq: betakl-lb}`,
  `\eqref{eq: betaj-ub}`, `\eqref{eq: alphaj-y}`, and Lemma 5 in both
  explicit-`β_j` and large-`n` forms.
* `Papers.arxiv_2306_11331.log_abs_beta_approx`,
  `Papers.arxiv_2306_11331.max_ab_le_of_log_beta`, `Papers.arxiv_2306_11331.lem_coeff_ub`,
  `Papers.arxiv_2306_11331.lem_coeff_ub_large_n`,
  `Papers.arxiv_2306_11331.lem_coeff_ub_of_mainCondition`: logarithmic approximation of `|β_m|`
  (`\eqref{eq: logy-by-logbetak}`), Cramer's-rule exponent bound, and Lemma 6 establishing two-sided
  bounds for `max |a| |b|` of order `log |y| / log n + τ` in explicit, large-`n`, and full `n ≥ 3`
  forms.
* `Papers.arxiv_2306_11331.eq_LF`, `Papers.arxiv_2306_11331.eq_LF_large_n`,
  `Papers.arxiv_2306_11331.maxIdx`, `Papers.arxiv_2306_11331.maxIdx_def`,
  `Papers.arxiv_2306_11331.abs_alpha_maxIdx`,
  `Papers.arxiv_2306_11331.maxIdx_eq_left_or_right`,
  `Papers.arxiv_2306_11331.eq_lambdaprime_explicit`,
  `Papers.arxiv_2306_11331.eq_lambdaprime`: Siegel linear-form upper bounds `\eqref{eq: LF}`
  and `\eqref{eq: lambdaprime}` with explicit constants and effective large-`n` thresholds.

## Source correspondence

* Section 2: `betakl_lb`, `betaj_ub`, `eq_LF`, `eq_LF_large_n`, `maxIdx`,
  `eq_lambdaprime_explicit`, `eq_lambdaprime`.
* Section 3, Lemma 4: `lem_alphamax_uncond`, `lem_alphamax_of_sep`,
  `lem_alphamax_of_lt_eps`.
* Section 3, Lemma 5 and `\eqref{eq: alphaj-y}`:
  `x_ne_zero_of_abs_y_ge_two`, `eq_alphaj_y`, `lem_alphasalad`, `lem_alphasalad_large_n`.
* Section 3, Lemma 6 and `\eqref{eq: logy-by-logbetak}`:
  `log_abs_beta_approx`, `max_ab_le_of_log_beta`, `lem_coeff_ub`, `lem_coeff_ub_large_n`,
  `lem_coeff_ub_of_mainCondition`.

## Formalization notes

Two proof-step adjustments relative to `arXiv:2306.11331` are incorporated in the proofs below while
preserving all theorem statements:
1. The proof of Lemma 4 asserts `log |α| ≥ τ log λ₀ - 2 τ log |λ₂|`,
   which fails without `MainCondition` when `(s, t) = (2m, m)`. The unconditional proof here uses
   the sharp lower bound `(1 / 2) τ (log λ₀ - log |λ₂|) ≥ (19 / 100) τ log n`, while the
   `n ^ (c₁ τ)` bound under `MainCondition ε s t` uses
   `min (|2s - t|, |2t - s|, |s + t|) ≤ max (s - t, -s, t)`.
2. In Lemma 6, the second displayed matrix `M` prints `λ₁, λ₁, λ₀` in
   place of `λ₂, λ₂, λ₁`; the proof here works directly in the `(log λ₀, log |λ₂|)` basis from
   `beta_unit_zpow`, giving uniform determinant `log² λ₀ + log λ₀ log |λ₂| + log² |λ₂|` in all
   three index cases. The full `n ≥ 3` bound `lem_coeff_ub_of_mainCondition` combines the
   large-`n` estimate with finiteness for `3 ≤ n < N₀` (`exists_bound_of_lt_threshold`).
-/

public section

namespace Papers.arxiv_2306_11331

/-! ### 1. Private Elementary Helpers -/

private lemma one_lt_log_of_three_le {n : ℤ} (hn : 3 ≤ n) :
    (1 : ℝ) < Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.lt_log_iff_exp_lt hn_pos).mpr (by linarith [Real.exp_one_lt_d9])

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])

private lemma log_abs_root₂_pos {n : ℤ} (hn : 2 ≤ n) : 0 < Real.log |root₂ n| := by
  have hlt2 : root₂ n < -1 := root₂_lt_neg_one hn
  exact Real.log_pos (by rw [abs_of_neg (by linarith)]; linarith)

private lemma inv_bounds_of_three_le {n : ℤ} (hn : 3 ≤ n) :
    1 / (n : ℝ) ≤ 1 / 3 ∧ 1 / (n : ℝ) ^ 2 ≤ 1 / 9 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨one_div_le_one_div_of_le (by norm_num) hn3,
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private lemma ne_zero_of_two_le_abs {y : ℤ} (hy : 2 ≤ |y|) : y ≠ 0 := by
  rintro rfl
  norm_num at hy

private lemma prod_perm_fin3 {α : Type*} [CommMonoid α] (f : Fin 3 → α)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f j * f k * f l = f 0 * f 1 * f 2 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;> first | contradiction | ac_rfl

private lemma max_perm_fin3 (f : Fin 3 → ℝ)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    max (f j) (max (f k) (f l)) = max (f 0) (max (f 1) (f 2)) := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;> first | contradiction | ac_rfl

private lemma min_abs_sub_le_max_of_sum_zero {A B C : ℝ} (hsum : A + B + C = 0) :
    min |A - B| (min |B - C| |C - A|) ≤ max A (max B C) := by
  set M : ℝ := max A (max B C)
  have hA : A ≤ M := le_max_left _ _
  have hB : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [min_le_iff, min_le_iff]
  rcases le_or_gt 0 A with hA0 | hA0 <;> rcases le_or_gt 0 B with hB0 | hB0
  · exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rcases le_or_gt 0 C with hC0 | hC0
    · exact Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))
  · rcases le_or_gt 0 C with hC0 | hC0
    · exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩))
  · exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)

/-! ### 2. Smallness of `n ^ (-c₁ * τ)`, Separation Consequences, and Logarithm Bounds -/

/-- For any `ε > 0`, `c₁ > 0`, and target `δ > 0`, there exists an explicit integer threshold
`N ≥ 3` such that `(n : ℝ) ^ (-c₁ * tau s t) ≤ δ` whenever `N ≤ n` and `MainCondition ε s t`
holds. -/
theorem rpow_neg_le_of_large {ε c₁ δ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hδ : 0 < δ) :
    ∃ N : ℤ, 3 ≤ N ∧ ∀ {n s t : ℤ}, N ≤ n → MainCondition ε s t →
      (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ δ := by
  set N : ℤ := max 3 (Int.ceil (Real.exp (-Real.log δ / (3 * c₁))) + 1)
  refine ⟨N, le_max_left _ _, fun {n s t} hn hcond ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hn3)
  have hexp_lt : Real.exp (-Real.log δ / (3 * c₁)) < (n : ℝ) := by
    have hceil : Real.exp (-Real.log δ / (3 * c₁)) ≤
        Int.ceil (Real.exp (-Real.log δ / (3 * c₁))) := Int.le_ceil _
    have hn_ge : ((Int.ceil (Real.exp (-Real.log δ / (3 * c₁))) + 1 : ℤ) : ℝ) ≤ n := by
      exact_mod_cast (le_max_right _ _).trans hn
    push_cast at hn_ge
    linarith
  have hneg_lt : -Real.log δ < 3 * c₁ * Real.log (n : ℝ) :=
    (div_lt_iff₀' (by positivity)).mp ((Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt)
  have hτ3 : (3 : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast three_le_tau_of_mainCondition hε hcond
  have hmul : 3 * (c₁ * Real.log (n : ℝ)) ≤ (tau s t : ℝ) * (c₁ * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hτ3 (by positivity)
  rw [Real.rpow_def_of_pos hn_pos]
  calc Real.exp (Real.log (n : ℝ) * (-c₁ * (tau s t : ℝ)))
      ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

/-- Symmetric lower bound `(1 / 2) * max |α_p| |α_q| < |α_p - α_q|` for distinct indices `p ≠ q`
from ordered root separation. -/
theorem abs_alpha_sub_gt_half_max {n : ℤ} (hn : 2 ≤ n) {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0)
    (hsep : ∀ {u v : Fin 3}, u ≠ v → |alpha n s t u| < |alpha n s t v| →
      (1 / 2 : ℝ) * |alpha n s t v| < |alpha n s t u - alpha n s t v|)
    {p q : Fin 3} (hpq : p ≠ q) :
    (1 / 2 : ℝ) * max |alpha n s t p| |alpha n s t q| < |alpha n s t p - alpha n s t q| := by
  rcases lt_or_gt_of_ne (alpha_abs_ne hn hst hpq) with hlt | hgt
  · rw [max_eq_right hlt.le]
    exact hsep hpq hlt
  · rw [max_eq_left hgt.le, abs_sub_comm]
    exact hsep hpq.symm hgt

/-- Triangle-inequality upper bound `|α_p - α_q| ≤ 2 * max |α_p| |α_q|`. -/
theorem abs_alpha_sub_le_two_max (n s t : ℤ) (p q : Fin 3) :
    |alpha n s t p - alpha n s t q| ≤ 2 * max |alpha n s t p| |alpha n s t q| := by
  calc |alpha n s t p - alpha n s t q|
      ≤ |alpha n s t p| + |alpha n s t q| := abs_sub _ _
    _ ≤ max |alpha n s t p| |alpha n s t q| + max |alpha n s t p| |alpha n s t q| :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 * max |alpha n s t p| |alpha n s t q| := by ring

/-- Elementary logarithm bound `|log (1 + x)| ≤ 2 * |x|` for `|x| ≤ 1 / 2`. -/
theorem abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have h1x_ge : (1 / 2 : ℝ) ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have h1x_pos : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ 2 * |x| := by
    linarith [Real.log_le_sub_one_of_pos h1x_pos, le_abs_self x, abs_nonneg x]
  have hlo : -Real.log (1 + x) ≤ 2 * |x| := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    rw [Real.log_inv, show (1 + x)⁻¹ - 1 = -x / (1 + x) by field_simp; ring] at hinv
    have hdiv : -x / (1 + x) ≤ |x| / (1 / 2) :=
      (div_le_div_of_nonneg_right (neg_le_abs x) h1x_pos.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg x) (by norm_num) h1x_ge)
    linarith
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- Elementary logarithm bound `|log (1 - x)| ≤ 2 * |x|` for `|x| ≤ 1 / 2`. -/
theorem abs_log_one_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 - x)| ≤ 2 * |x| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_log_one_add_le (x := -x) (by rwa [abs_neg])

/-! ### 3. Lemma 4 (`lem: alphamax`): Maximum Conjugate Bounds -/

private lemma abs_alpha_le_rpow_three_tau {n : ℤ} (hn : 3 ≤ n) (s t : ℤ) (i : Fin 3) :
    |alpha n s t i| ≤ (n : ℝ) ^ (3 * (tau s t : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  obtain ⟨⟨hlog0_gt, hlog0_lt⟩, _, ⟨_, hlog2_lt⟩⟩ := cor_root_logs_repaired hn
  have hlog0_pos : 0 < Real.log (root₀ n) := by linarith
  have hlog2_pos : 0 < Real.log |root₂ n| := log_abs_root₂_pos hn2
  obtain ⟨hinv1, hinv2⟩ := inv_bounds_of_three_le hn
  have h2n2 : 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
  have h201 : 2 * Real.log (root₀ n) + Real.log |root₂ n| ≤ 3 * Real.log (n : ℝ) := by linarith
  have h102 : Real.log (root₀ n) + 2 * Real.log |root₂ n| ≤ 3 * Real.log (n : ℝ) := by linarith
  have hτ_eq : (tau s t : ℝ) = max |(s : ℝ)| |(t : ℝ)| := cast_tau_eq_max s t
  have hs_bounds := abs_le.mp (show |(s : ℝ)| ≤ (tau s t : ℝ) from hτ_eq ▸ le_max_left _ _)
  have ht_bounds := abs_le.mp (show |(t : ℝ)| ≤ (tau s t : ℝ) from hτ_eq ▸ le_max_right _ _)
  have hτ_nn : (0 : ℝ) ≤ (tau s t : ℝ) := Nat.cast_nonneg _
  have hlin : ∀ {a b : ℝ} {p q : ℝ}, a ≤ p * (tau s t : ℝ) → b ≤ q * (tau s t : ℝ) →
      p * Real.log (root₀ n) + q * Real.log |root₂ n| ≤ 3 * Real.log (n : ℝ) →
      a * Real.log (root₀ n) + b * Real.log |root₂ n| ≤
        3 * (tau s t : ℝ) * Real.log (n : ℝ) := fun ha hb hpq ↦ by
    have h1 := mul_le_mul_of_nonneg_right ha hlog0_pos.le
    have h2 := mul_le_mul_of_nonneg_right hb hlog2_pos.le
    have h3 := mul_le_mul_of_nonneg_left hpq hτ_nn
    linarith
  have hlog_le : Real.log |alpha n s t i| ≤ 3 * (tau s t : ℝ) * Real.log (n : ℝ) := by
    fin_cases i
    · change Real.log |alpha n s t 0| ≤ _
      rw [log_abs_alpha_zero hn2 s t, sub_eq_add_neg, ← neg_mul]
      exact hlin (p := 2) (q := 1) (by linarith) (by linarith) (by linarith)
    · change Real.log |alpha n s t 1| ≤ _
      rw [log_abs_alpha_one hn2 s t]
      exact hlin (p := 1) (q := 2) (by linarith) (by linarith) (by linarith)
    · change Real.log |alpha n s t 2| ≤ _
      rw [log_abs_alpha_two hn2 s t]
      exact hlin (p := 1) (q := 1) (by linarith) (by linarith) (by linarith)
  rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log (abs_pos.mpr (alpha_ne_zero hn2 s t i))]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma max_abs_alpha_le_rpow_three_tau {n : ℤ} (hn : 3 ≤ n) (s t : ℤ) :
    max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) ≤
      (n : ℝ) ^ (3 * (tau s t : ℝ)) :=
  max_le (abs_alpha_le_rpow_three_tau hn s t 0)
    (max_le (abs_alpha_le_rpow_three_tau hn s t 1) (abs_alpha_le_rpow_three_tau hn s t 2))

private lemma rpow_le_max_abs_alpha_of_log_le {n : ℤ} (hn : 3 ≤ n) {s t : ℤ} {c : ℝ}
    (hlog : c * (tau s t : ℝ) * Real.log (n : ℝ) ≤
      max (Real.log |alpha n s t 0|) (max (Real.log |alpha n s t 1|) (Real.log |alpha n s t 2|))) :
    (n : ℝ) ^ (c * (tau s t : ℝ)) ≤
      max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_def_of_pos hn_pos]
  have hstep : ∀ i : Fin 3, Real.log (n : ℝ) * (c * (tau s t : ℝ)) ≤ Real.log |alpha n s t i| →
      Real.exp (Real.log (n : ℝ) * (c * (tau s t : ℝ))) ≤ |alpha n s t i| := fun i hi ↦ by
    rw [← Real.exp_log (abs_pos.mpr (alpha_ne_zero hn2 s t i))]
    exact Real.exp_le_exp.mpr hi
  rcases le_max_iff.mp hlog with h0 | h12
  · exact (hstep 0 (by linarith)).trans (le_max_left _ _)
  · rcases le_max_iff.mp h12 with h1 | h2
    · exact (hstep 1 (by linarith)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hstep 2 (by linarith)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Unconditional form of Lemma 4 (`lem: alphamax`): for all `n ≥ 3` and all `(s, t) : ℤ × ℤ`,
`n ^ ((19 / 100) * τ) ≤ max (|α₀|, |α₁|, |α₂|) ≤ n ^ (3 * τ)`. -/
theorem lem_alphamax_uncond {n : ℤ} (hn : 3 ≤ n) (s t : ℤ) :
    (n : ℝ) ^ ((19 / 100 : ℝ) * (tau s t : ℝ)) ≤
        max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) ∧
      max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) ≤
        (n : ℝ) ^ (3 * (tau s t : ℝ)) := by
  refine ⟨?_, max_abs_alpha_le_rpow_three_tau hn s t⟩
  have hn2 : 2 ≤ n := by omega
  have hlogn_gt : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  obtain ⟨⟨hlog0_gt, _⟩, _, ⟨_, hlog2_lt⟩⟩ := cor_root_logs_repaired hn
  have hlog2_pos : 0 < Real.log |root₂ n| := log_abs_root₂_pos hn2
  obtain ⟨hinv1, hinv2⟩ := inv_bounds_of_three_le hn
  have hdiff_gt : (38 / 100 : ℝ) * Real.log (n : ℝ) ≤
      Real.log (root₀ n) - Real.log |root₂ n| := by linarith
  have hτ_eq : (tau s t : ℝ) = max |(s : ℝ)| |(t : ℝ)| := cast_tau_eq_max s t
  have hτ_nn : (0 : ℝ) ≤ (tau s t : ℝ) := Nat.cast_nonneg _
  have h0 := log_abs_alpha_zero hn2 s t
  have h1 := log_abs_alpha_one hn2 s t
  have h2 := log_abs_alpha_two hn2 s t
  set M := max (Real.log |alpha n s t 0|)
    (max (Real.log |alpha n s t 1|) (Real.log |alpha n s t 2|))
  have hM0 : Real.log |alpha n s t 0| ≤ M := le_max_left _ _
  have hM1 : Real.log |alpha n s t 1| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : Real.log |alpha n s t 2| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_ge : (1 / 2 : ℝ) * (tau s t : ℝ) * (Real.log (root₀ n) - Real.log |root₂ n|) ≤ M := by
    rcases le_total |(t : ℝ)| |(s : ℝ)| with hts | hst
    · have hτs : (tau s t : ℝ) = |(s : ℝ)| := by rw [hτ_eq, max_eq_left hts]
      have ht_bounds := abs_le.mp (hts.trans_eq hτs.symm)
      rcases le_total 0 (s : ℝ) with hs0 | hs0
      · have hs_eq : (s : ℝ) = (tau s t : ℝ) := by rw [hτs, abs_of_nonneg hs0]
        have hsum : Real.log |alpha n s t 0| + Real.log |alpha n s t 2| =
            (tau s t : ℝ) * Real.log (root₀ n) +
              ((tau s t : ℝ) - (t : ℝ)) * Real.log |root₂ n| := by rw [h0, h2, hs_eq]; ring
        have hpos2 : 0 ≤ ((tau s t : ℝ) - (t : ℝ)) * Real.log |root₂ n| :=
          mul_nonneg (by linarith) hlog2_pos.le
        have hdrop : (tau s t : ℝ) * (Real.log (root₀ n) - Real.log |root₂ n|) ≤
            (tau s t : ℝ) * Real.log (root₀ n) :=
          mul_le_mul_of_nonneg_left (by linarith) hτ_nn
        linarith
      · have hs_eq : (s : ℝ) = -(tau s t : ℝ) := by linarith [abs_of_nonpos hs0]
        have h1_eq : Real.log |alpha n s t 1| =
            (tau s t : ℝ) * Real.log (root₀ n) +
              ((t : ℝ) + (tau s t : ℝ)) * Real.log |root₂ n| := by rw [h1, hs_eq]; ring
        have hpos2 : 0 ≤ ((t : ℝ) + (tau s t : ℝ)) * Real.log |root₂ n| :=
          mul_nonneg (by linarith) hlog2_pos.le
        have hhalf : (1 / 2 : ℝ) * (tau s t : ℝ) * (Real.log (root₀ n) - Real.log |root₂ n|) ≤
            (tau s t : ℝ) * Real.log (root₀ n) := by nlinarith
        linarith
    · have hτt : (tau s t : ℝ) = |(t : ℝ)| := by rw [hτ_eq, max_eq_right hst]
      have hs_bounds := abs_le.mp (hst.trans_eq hτt.symm)
      rcases le_total 0 (t : ℝ) with ht0 | ht0
      · have ht_eq : (t : ℝ) = (tau s t : ℝ) := by rw [hτt, abs_of_nonneg ht0]
        have h2_ge : (tau s t : ℝ) * (Real.log (root₀ n) - Real.log |root₂ n|) ≤
            Real.log |alpha n s t 2| := by
          rw [h2, ht_eq]
          have := mul_le_mul_of_nonneg_right (show -(tau s t : ℝ) ≤ (s : ℝ) by linarith)
            hlog2_pos.le
          linarith
        have hnonneg : 0 ≤ (tau s t : ℝ) * (Real.log (root₀ n) - Real.log |root₂ n|) :=
          mul_nonneg hτ_nn (by linarith)
        linarith
      · have ht_eq : (t : ℝ) = -(tau s t : ℝ) := by linarith [abs_of_nonpos ht0]
        have hsum : Real.log |alpha n s t 0| + Real.log |alpha n s t 1| =
            (tau s t : ℝ) * Real.log (root₀ n) - (s : ℝ) * Real.log |root₂ n| := by
          rw [h0, h1, ht_eq]; ring
        have hsub : -(tau s t : ℝ) * Real.log |root₂ n| ≤ -(s : ℝ) * Real.log |root₂ n| :=
          mul_le_mul_of_nonneg_right (by linarith) hlog2_pos.le
        linarith
  refine rpow_le_max_abs_alpha_of_log_le hn ?_
  have hmul := mul_le_mul_of_nonneg_left hdiff_gt
    (show 0 ≤ (1 / 2 : ℝ) * (tau s t : ℝ) by positivity)
  linarith

private lemma lem_alphamax_lower_core {ε c₁ : ℝ} {n s t : ℤ} (hn : 3 ≤ n)
    (hcond : MainCondition ε s t) (hτ_pos : (0 : ℝ) < (tau s t : ℝ))
    (hετ_pos : 0 < ε * (tau s t : ℝ))
    (hlog : 3 * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) < (ε - c₁) * Real.log (n : ℝ)) :
    (n : ℝ) ^ (c₁ * (tau s t : ℝ)) ≤
      max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hn)
  obtain ⟨⟨hlog0_gt, _⟩, _, ⟨_, hlog2_lt⟩⟩ := cor_root_logs_repaired hn
  have hlog2_pos : 0 < Real.log |root₂ n| := log_abs_root₂_pos hn2
  have hτ_eq : (tau s t : ℝ) = max |(s : ℝ)| |(t : ℝ)| := cast_tau_eq_max s t
  have hs_le : |(s : ℝ)| ≤ (tau s t : ℝ) := hτ_eq ▸ le_max_left _ _
  have ht_le : |(t : ℝ)| ≤ (tau s t : ℝ) := hτ_eq ▸ le_max_right _ _
  have hmin := (mainCondition_def ε s t).mp hcond |>.2
  rw [← hτ_eq] at hmin
  have hmin_le : min |(2 * (s : ℝ) - (t : ℝ))|
        (min |(2 * (t : ℝ) - (s : ℝ))| |((s : ℝ) + (t : ℝ))|) ≤
      max ((s : ℝ) - (t : ℝ)) (max (-(s : ℝ)) (t : ℝ)) := by
    have h := min_abs_sub_le_max_of_sum_zero (A := (s : ℝ) - (t : ℝ)) (B := -(s : ℝ))
      (C := (t : ℝ)) (by ring)
    have h1 : |((s : ℝ) - (t : ℝ)) - -(s : ℝ)| = |2 * (s : ℝ) - (t : ℝ)| := by ring_nf
    have h2 : |-(s : ℝ) - (t : ℝ)| = |(s : ℝ) + (t : ℝ)| := by
      rw [show -(s : ℝ) - (t : ℝ) = -((s : ℝ) + (t : ℝ)) by ring, abs_neg]
    have h3 : |(t : ℝ) - ((s : ℝ) - (t : ℝ))| = |2 * (t : ℝ) - (s : ℝ)| := by ring_nf
    rw [h1, h2, h3, min_comm |(s : ℝ) + (t : ℝ)|] at h
    exact h
  have hmax_gt : ε * (tau s t : ℝ) < max ((s : ℝ) - (t : ℝ)) (max (-(s : ℝ)) (t : ℝ)) :=
    hmin.trans_le hmin_le
  have hinv_pos : 0 < 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by positivity
  have hgap : 2 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) <
      (ε - c₁) * (tau s t : ℝ) * Real.log (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left (show 2 * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) <
      (ε - c₁) * Real.log (n : ℝ) by linarith) hτ_pos
    linarith
  have hcore : ∀ (K D : ℝ), ε * (tau s t : ℝ) < K → |D| ≤ 2 * (tau s t : ℝ) →
      c₁ * (tau s t : ℝ) * Real.log (n : ℝ) ≤ K * Real.log (root₀ n) + D * Real.log |root₂ n| := by
    intro K D hK hD
    have hKL0 : ε * (tau s t : ℝ) * Real.log (n : ℝ) < K * Real.log (root₀ n) :=
      mul_lt_mul' hK.le hlog0_gt hlogn_pos.le (hετ_pos.trans hK)
    have hDL2 : -(2 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2)) ≤
        D * Real.log |root₂ n| := by
      have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hD).1 hlog2_pos.le
      have h2 := mul_le_mul_of_nonneg_left hlog2_lt.le (show 0 ≤ 2 * (tau s t : ℝ) by positivity)
      linarith
    linarith
  refine rpow_le_max_abs_alpha_of_log_le hn ?_
  rcases lt_max_iff.mp hmax_gt with h0 | h12
  · refine le_trans ?_ (le_max_left _ _)
    rw [log_abs_alpha_zero hn2 s t, sub_eq_add_neg, ← neg_mul]
    exact hcore _ _ h0 (by rw [abs_neg]; linarith)
  · rcases lt_max_iff.mp h12 with h1 | h2
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      rw [log_abs_alpha_one hn2 s t]
      exact hcore _ _ h1 ((abs_sub _ _).trans (by linarith))
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      rw [log_abs_alpha_two hn2 s t]
      exact hcore _ _ h2 (by linarith)

/-- Direct separation-threshold form of Lemma 4 (`lem: alphamax`): if `n ≥ 3`, `MainCondition ε s t`
holds, and `3 * (1 / n + 1 / n ^ 2) < (ε - c₁) * log n`, then
`n ^ (c₁ * τ) ≤ max (|α₀|, |α₁|, |α₂|) ≤ n ^ (3 * τ)`. -/
theorem lem_alphamax_of_sep {ε c₁ : ℝ} {n s t : ℤ} (hn : 3 ≤ n)
    (hcond : MainCondition ε s t)
    (hlog : 3 * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) < (ε - c₁) * Real.log (n : ℝ)) :
    (n : ℝ) ^ (c₁ * (tau s t : ℝ)) ≤
        max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) ∧
      max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) ≤
        (n : ℝ) ^ (3 * (tau s t : ℝ)) := by
  have h1 := (mainCondition_def ε s t).mp hcond |>.1
  rw [← cast_tau_eq_max] at h1
  have hτ_pos : (0 : ℝ) < (tau s t : ℝ) := by
    by_contra hle
    push Not at hle
    have hτ0 : (tau s t : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hτ0, mul_zero] at h1
    linarith
  exact ⟨lem_alphamax_lower_core hn hcond hτ_pos (by linarith) hlog,
    max_abs_alpha_le_rpow_three_tau hn s t⟩

/-- Effective threshold form of Lemma 4 (`lem: alphamax`): for any `ε > 0` and `0 < c₁ < ε`,
there exists an explicit `N₀ ≥ 3` such that `n ^ (c₁ * τ) ≤ max (|α₀|, |α₁|, |α₂|) ≤ n ^ (3 * τ)`
for all `n ≥ N₀` and `(s, t)` satisfying `MainCondition ε s t`. -/
theorem lem_alphamax_of_lt_eps {ε c₁ : ℝ} (hε : 0 < ε) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < ε) :
    ∃ N₀ : ℤ, 3 ≤ N₀ ∧ ∀ {n s t : ℤ}, N₀ ≤ n → MainCondition ε s t →
      (n : ℝ) ^ (c₁ * (tau s t : ℝ)) ≤
          max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) ∧
        max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) ≤
          (n : ℝ) ^ (3 * (tau s t : ℝ)) := by
  have hgap : 0 < ε - c₁ := sub_pos.mpr hc₁_lt
  set N₀ : ℤ := max 3 (Int.ceil (Real.exp (6 / (ε - c₁))) + 1)
  refine ⟨N₀, le_max_left _ _, fun {n s t} hn hcond ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hexp_lt : Real.exp (6 / (ε - c₁)) < (n : ℝ) := by
    have hceil : Real.exp (6 / (ε - c₁)) ≤ Int.ceil (Real.exp (6 / (ε - c₁))) := Int.le_ceil _
    have hn_ge : ((Int.ceil (Real.exp (6 / (ε - c₁))) + 1 : ℤ) : ℝ) ≤ n := by
      exact_mod_cast (le_max_right _ _).trans hn
    push_cast at hn_ge
    linarith
  have hdiff_gt : 6 < (ε - c₁) * Real.log (n : ℝ) :=
    (div_lt_iff₀' hgap).mp ((Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt)
  obtain ⟨hinv1, hinv2⟩ := inv_bounds_of_three_le hn3
  have hτ_pos : (0 : ℝ) < (tau s t : ℝ) := by
    have hτ3 := three_le_tau_of_mainCondition hε hcond
    exact_mod_cast (by omega : 0 < tau s t)
  exact ⟨lem_alphamax_lower_core hn3 hcond hτ_pos (mul_pos (hc₁_pos.trans hc₁_lt) hτ_pos)
    (by linarith), max_abs_alpha_le_rpow_three_tau hn3 s t⟩

/-! ### 4. Linear-Form Bounds (`eq: betakl-lb`, `eq: betaj-ub`, `eq: alphaj-y`) and Lemma 5 -/

/-- Equation (`eq: betakl-lb`): when `|β_j| ≤ |β_k|`, we have `|y| * |α_j - α_k| ≤ 2 * |β_k|`. -/
theorem betakl_lb (n s t x y : ℤ) {j k : Fin 3}
    (hmink : |beta n s t x y j| ≤ |beta n s t x y k|) :
    |(y : ℝ)| * |alpha n s t j - alpha n s t k| ≤ 2 * |beta n s t x y k| := by
  have hdiff : beta n s t x y k - beta n s t x y j = (y : ℝ) * (alpha n s t j - alpha n s t k) := by
    simp only [beta_def]
    ring
  calc |(y : ℝ)| * |alpha n s t j - alpha n s t k|
      = |(y : ℝ) * (alpha n s t j - alpha n s t k)| := (abs_mul _ _).symm
    _ = |beta n s t x y k - beta n s t x y j| := by rw [← hdiff]
    _ ≤ |beta n s t x y k| + |beta n s t x y j| := abs_sub _ _
    _ ≤ |beta n s t x y k| + |beta n s t x y k| := add_le_add le_rfl hmink
    _ = 2 * |beta n s t x y k| := by ring

/-- Equation (`eq: betaj-ub`): upper bounds on the smallest linear form `|β_j|` in terms of the
pairwise maxima of `|α_i|` and `n ^ ((c₁ / 2) * τ)`. -/
theorem betaj_ub {n s t x y : ℤ} {c₁ : ℝ} (hn : 3 ≤ n)
    (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hmink : |beta n s t x y j| ≤ |beta n s t x y k|)
    (hminl : |beta n s t x y j| ≤ |beta n s t x y l|)
    (hsepk : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t k| <
      |alpha n s t j - alpha n s t k|)
    (hsepl : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t l| <
      |alpha n s t j - alpha n s t l|)
    (hmax : (n : ℝ) ^ (c₁ * (tau s t : ℝ)) ≤
      max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|)) :
    |beta n s t x y j| ≤
        16 / ((y : ℝ) ^ 2 * max |alpha n s t j| |alpha n s t k| *
          max |alpha n s t j| |alpha n s t l|) ∧
      |beta n s t x y j| ≤
        16 / ((y : ℝ) ^ 2 * (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ))) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := by linarith
  have hy2 : 0 < (y : ℝ) ^ 2 := by nlinarith [sq_abs (y : ℝ)]
  have ha_pos : ∀ i : Fin 3, 0 < |alpha n s t i| := fun i ↦ abs_pos.mpr (alpha_ne_zero hn2 s t i)
  have hbm_ge : ∀ {m : Fin 3}, |beta n s t x y j| ≤ |beta n s t x y m| →
      (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t m| < |alpha n s t j - alpha n s t m| →
      |(y : ℝ)| * max |alpha n s t j| |alpha n s t m| ≤ 4 * |beta n s t x y m| := fun hm hs ↦ by
    have h1 := betakl_lb n s t x y hm
    have h2 := mul_le_mul_of_nonneg_left hs.le hy_pos.le
    linarith
  have hprod_β : |beta n s t x y j| * |beta n s t x y k| * |beta n s t x y l| = 1 := by
    rw [← abs_mul, ← abs_mul, prod_perm_fin3 (beta n s t x y) hjk hjl hkl,
      ← twistedThueForm_eq_mul_beta, hF]
  have hmul_kl : (y : ℝ) ^ 2 * max |alpha n s t j| |alpha n s t k| *
      max |alpha n s t j| |alpha n s t l| ≤ 16 * (|beta n s t x y k| * |beta n s t x y l|) := by
    have hmul := mul_le_mul (hbm_ge hmink hsepk) (hbm_ge hminl hsepl) (by positivity)
      (by positivity)
    rw [show (y : ℝ) ^ 2 * max |alpha n s t j| |alpha n s t k| *
        max |alpha n s t j| |alpha n s t l| =
      (|(y : ℝ)| * max |alpha n s t j| |alpha n s t k|) *
        (|(y : ℝ)| * max |alpha n s t j| |alpha n s t l|) by rw [← sq_abs (y : ℝ)]; ring]
    linarith
  have hfirst : |beta n s t x y j| ≤
      16 / ((y : ℝ) ^ 2 * max |alpha n s t j| |alpha n s t k| *
        max |alpha n s t j| |alpha n s t l|) := by
    rw [le_div_iff₀ (by have := ha_pos j; positivity)]
    have h := mul_le_mul_of_nonneg_left hmul_kl (abs_nonneg (beta n s t x y j))
    rw [show |beta n s t x y j| * (16 * (|beta n s t x y k| * |beta n s t x y l|)) =
        16 * (|beta n s t x y j| * |beta n s t x y k| * |beta n s t x y l|) by ring,
      hprod_β, mul_one] at h
    exact h
  have hprod_α : |alpha n s t j| * |alpha n s t k| * |alpha n s t l| = 1 := by
    rw [← abs_mul, ← abs_mul, prod_perm_fin3 (alpha n s t) hjk hjl hkl,
      ← Fin.prod_univ_three, alpha_prod_eq_one hn2 s t, abs_one]
  have hprodbymax : Real.sqrt (max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|)) ≤
      max |alpha n s t j| |alpha n s t k| * max |alpha n s t j| |alpha n s t l| := by
    rw [← max_perm_fin3 (fun i ↦ |alpha n s t i|) hjk hjl hkl]
    exact lem_prodbymax (ha_pos j) (ha_pos k) (ha_pos l) hprod_α
  have hsqrt_rpow : (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) =
      Real.sqrt ((n : ℝ) ^ (c₁ * (tau s t : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hden_le : (y : ℝ) ^ 2 * (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) ≤
      (y : ℝ) ^ 2 * max |alpha n s t j| |alpha n s t k| * max |alpha n s t j| |alpha n s t l| := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsqrt_rpow ▸ (Real.sqrt_le_sqrt hmax).trans hprodbymax) hy2.le
  exact ⟨hfirst, hfirst.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le)⟩

/-- Any integer solution of `|twistedThueForm n s t x y| = 1` with `n ≥ 2` and `|y| ≥ 2`
satisfies `x ≠ 0`. -/
theorem x_ne_zero_of_abs_y_ge_two {n : ℤ} (hn : 2 ≤ n) {s t x y : ℤ}
    (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|) :
    x ≠ 0 := by
  rintro rfl
  have hprod : alpha n s t 0 * alpha n s t 1 * alpha n s t 2 = 1 := by
    rw [← Fin.prod_univ_three]
    exact alpha_prod_eq_one hn s t
  have hval : twistedThueForm n s t 0 y = -(y : ℝ) ^ 3 := by
    rw [twistedThueForm_eq_mul_beta]
    simp only [beta_def, Int.cast_zero, zero_sub]
    calc (-(alpha n s t 0 * (y : ℝ))) * (-(alpha n s t 1 * (y : ℝ))) *
          (-(alpha n s t 2 * (y : ℝ)))
        = -(alpha n s t 0 * alpha n s t 1 * alpha n s t 2) * (y : ℝ) ^ 3 := by ring
      _ = -(y : ℝ) ^ 3 := by rw [hprod]; ring
  rw [hval, abs_neg, abs_pow] at hF
  have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
  have h8 : (8 : ℝ) ≤ |(y : ℝ)| ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ |(y : ℝ)| ^ 3 := pow_le_pow_left₀ (by norm_num) hy_abs 3
  linarith

/-- Equation (`eq: alphaj-y`): if `|β_j| < 1 / 2`, `x ≠ 0`, and `y ≠ 0`, then
`1 / (2 * |y|) < |α_j|`. -/
theorem eq_alphaj_y {n s t x y : ℤ} {j : Fin 3}
    (hβj : |beta n s t x y j| < 1 / 2) (hx : x ≠ 0) (hy : y ≠ 0) :
    1 / (2 * |(y : ℝ)|) < |alpha n s t j| := by
  have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy)
  have hrev : |(x : ℝ)| - |alpha n s t j| * |(y : ℝ)| ≤ |beta n s t x y j| := by
    rw [beta_def, ← abs_mul]
    exact abs_sub_abs_le_abs_sub _ _
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Lemma 5 (`lem: alphasalad`): for `n ≥ 2`, a solution of `|twistedThueForm n s t x y| = 1`
with `|y| ≥ 2`, and `|β_j| < 1 / 2`,
`max |α_k| |α_l| / (max |α_j| |α_k| * max |α_j| |α_l|) < 2 * |y|`. -/
theorem lem_alphasalad {n : ℤ} (hn : 2 ≤ n) {s t x y : ℤ}
    (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|)
    (j k l : Fin 3) (hβj : |beta n s t x y j| < 1 / 2) :
    max |alpha n s t k| |alpha n s t l| /
        (max |alpha n s t j| |alpha n s t k| * max |alpha n s t j| |alpha n s t l|) <
      2 * |(y : ℝ)| := by
  have ha_pos : ∀ i : Fin 3, 0 < |alpha n s t i| := fun i ↦ abs_pos.mpr (alpha_ne_zero hn s t i)
  have hx : x ≠ 0 := x_ne_zero_of_abs_y_ge_two hn hF hy
  have hy_ne : y ≠ 0 := ne_zero_of_two_le_abs hy
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy_ne)
  have hαj_gt : 1 / (2 * |(y : ℝ)|) < |alpha n s t j| := eq_alphaj_y hβj hx hy_ne
  have hquot_le : max |alpha n s t k| |alpha n s t l| /
      (max |alpha n s t j| |alpha n s t k| * max |alpha n s t j| |alpha n s t l|) ≤
      1 / |alpha n s t j| := by
    have hmk_pos : 0 < max |alpha n s t j| |alpha n s t k| :=
      lt_of_lt_of_le (ha_pos j) (le_max_left _ _)
    have hml_pos : 0 < max |alpha n s t j| |alpha n s t l| :=
      lt_of_lt_of_le (ha_pos j) (le_max_left _ _)
    rw [div_le_div_iff₀ (mul_pos hmk_pos hml_pos) (ha_pos j), one_mul]
    rcases le_total |alpha n s t k| |alpha n s t l| with hkl | hlk
    · rw [max_eq_right hkl, mul_comm]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (ha_pos l).le hmk_pos.le
    · rw [max_eq_left hlk]
      exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (ha_pos j).le hmk_pos.le
  have hinv_lt : 1 / |alpha n s t j| < 2 * |(y : ℝ)| := by
    rw [div_lt_iff₀ (ha_pos j)]
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * |(y : ℝ)|)).mp hαj_gt
    linarith
  exact hquot_le.trans_lt hinv_lt

/-! ### 5. Lemma 6 (`lem: coeff-ub`): Logarithmic Approximation and Unit-Exponent Bounds -/

/-- Logarithmic approximation `\eqref{eq: logy-by-logbetak}`: when `|β_j| ≤ 1 / 16` and
`α_j, α_m` are separated, `|log |β_m| - (log |y| + log |α_j - α_m|)| ≤ 8 * |β_j|`. -/
theorem log_abs_beta_approx {n : ℤ} (hn : 2 ≤ n) {s t x y : ℤ}
    (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|)
    {j m : Fin 3}
    (hsep : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t m| <
      |alpha n s t j - alpha n s t m|)
    (hβj : |beta n s t x y j| ≤ 1 / 16) :
    |Real.log |beta n s t x y m| -
        (Real.log |(y : ℝ)| + Real.log |alpha n s t j - alpha n s t m|)| ≤
      8 * |beta n s t x y j| := by
  have hx : x ≠ 0 := x_ne_zero_of_abs_y_ge_two hn hF hy
  have hy_ne : y ≠ 0 := ne_zero_of_two_le_abs hy
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy_ne)
  have hαj_gt : 1 / (2 * |(y : ℝ)|) < |alpha n s t j| := eq_alphaj_y (by linarith) hx hy_ne
  have hdiff_gt : 1 / (4 * |(y : ℝ)|) < |alpha n s t j - alpha n s t m| := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left |alpha n s t j| |alpha n s t m|)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : 1 / (4 * |(y : ℝ)|) = (1 / 2 : ℝ) * (1 / (2 * |(y : ℝ)|)) := by ring
    linarith
  have hdiff_pos : 0 < |alpha n s t j - alpha n s t m| := lt_trans (by positivity) hdiff_gt
  have hden_gt : (1 / 4 : ℝ) < |(y : ℝ)| * |alpha n s t j - alpha n s t m| := by
    have hmul := mul_lt_mul_of_pos_left hdiff_gt hy_pos
    have heq : |(y : ℝ)| * (1 / (4 * |(y : ℝ)|)) = 1 / 4 := by field_simp
    linarith
  have hden_ne : (y : ℝ) * (alpha n s t j - alpha n s t m) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hy_ne) (abs_pos.mp hdiff_pos)
  set r : ℝ := beta n s t x y j / ((y : ℝ) * (alpha n s t j - alpha n s t m))
  have hr_le : |r| ≤ 4 * |beta n s t x y j| := by
    rw [abs_div, abs_mul]
    calc |beta n s t x y j| / (|(y : ℝ)| * |alpha n s t j - alpha n s t m|)
        ≤ |beta n s t x y j| / (1 / 4) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_gt.le
      _ = 4 * |beta n s t x y j| := by ring
  have hr_half : |r| ≤ 1 / 2 := by linarith
  have h1r_pos : 0 < 1 + r := by linarith [(abs_le.mp hr_half).1]
  have hβm_eq : beta n s t x y m = (y : ℝ) * (alpha n s t j - alpha n s t m) * (1 + r) := by
    have h1 : beta n s t x y m =
        beta n s t x y j + (y : ℝ) * (alpha n s t j - alpha n s t m) := by
      simp only [beta_def]; ring
    rw [h1, mul_add, mul_one]
    dsimp only [r]
    rw [mul_div_cancel₀ _ hden_ne, add_comm]
  have hlog_eq : Real.log |beta n s t x y m| =
      Real.log |(y : ℝ)| + Real.log |alpha n s t j - alpha n s t m| + Real.log (1 + r) := by
    rw [hβm_eq, abs_mul, abs_mul, abs_of_pos h1r_pos,
      Real.log_mul (mul_ne_zero hy_pos.ne' hdiff_pos.ne') h1r_pos.ne',
      Real.log_mul hy_pos.ne' hdiff_pos.ne']
  rw [hlog_eq, add_sub_cancel_left]
  exact (abs_log_one_add_le hr_half).trans (by linarith)

private lemma cramer_ab_le_of_pair {L₀ L₂ a b L_k L_l : ℝ}
    (hL₀ : 0 < L₀) (hL₂_pos : 0 < L₂)
    {c₁ c₂ d₁ d₂ : ℝ} (hc : |c₁| + |c₂| ≤ 3 * L₀) (hd : |d₁| + |d₂| ≤ 3 * L₀)
    (ha : a * (L₀ ^ 2 + L₀ * L₂ + L₂ ^ 2) = c₁ * L_k + c₂ * L_l)
    (hb : b * (L₀ ^ 2 + L₀ * L₂ + L₂ ^ 2) = d₁ * L_k + d₂ * L_l) :
    max |a| |b| ≤ (3 / L₀) * max |L_k| |L_l| := by
  set Δ : ℝ := L₀ ^ 2 + L₀ * L₂ + L₂ ^ 2
  have hΔ_ge : L₀ ^ 2 ≤ Δ := by nlinarith
  have hΔ_pos : 0 < Δ := by positivity
  have hM_nn : 0 ≤ max |L_k| |L_l| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hstep : ∀ (x u v : ℝ), |u| + |v| ≤ 3 * L₀ → x * Δ = u * L_k + v * L_l →
      |x| ≤ (3 / L₀) * max |L_k| |L_l| := fun x u v huv hx ↦ by
    have h1 : |x| * Δ ≤ (|u| + |v|) * max |L_k| |L_l| := by
      calc |x| * Δ = |x * Δ| := by rw [abs_mul, abs_of_pos hΔ_pos]
        _ = |u * L_k + v * L_l| := by rw [hx]
        _ ≤ |u * L_k| + |v * L_l| := abs_add_le _ _
        _ = |u| * |L_k| + |v| * |L_l| := by rw [abs_mul, abs_mul]
        _ ≤ |u| * max |L_k| |L_l| + |v| * max |L_k| |L_l| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
        _ = (|u| + |v|) * max |L_k| |L_l| := by ring
    have h2 : |x| * L₀ ^ 2 ≤ 3 * L₀ * max |L_k| |L_l| := by
      have h3 := mul_le_mul_of_nonneg_left hΔ_ge (abs_nonneg x)
      have h4 := mul_le_mul_of_nonneg_right huv hM_nn
      linarith
    have h5 : |x| * L₀ ≤ 3 * max |L_k| |L_l| := by nlinarith
    calc |x| = (|x| * L₀) / L₀ := by field_simp
      _ ≤ (3 * max |L_k| |L_l|) / L₀ := div_le_div_of_nonneg_right h5 hL₀.le
      _ = (3 / L₀) * max |L_k| |L_l| := by ring
  exact max_le (hstep a c₁ c₂ hc ha) (hstep b d₁ d₂ hd hb)

private lemma log_beta_linear_system {n : ℤ} (hn : 3 ≤ n) {s t x y : ℤ}
    {ε₀ a b : ℤ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b)
    (hβ₁ : beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a))
    (hβ₂ : beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b)) :
    Real.log |beta n s t x y 0| =
        (a : ℝ) * Real.log (root₀ n) + (b : ℝ) * Real.log |root₂ n| ∧
      Real.log |beta n s t x y 1| =
        ((-(a : ℝ) + (b : ℝ)) * Real.log (root₀ n) + (-(a : ℝ)) * Real.log |root₂ n|) ∧
      Real.log |beta n s t x y 2| =
        ((-(b : ℝ)) * Real.log (root₀ n) + ((a : ℝ) - (b : ℝ)) * Real.log |root₂ n|) := by
  have hn2 : 2 ≤ n := by omega
  have hr0_pos : 0 < root₀ n := root₀_pos hn2
  have hr2_ne : root₂ n ≠ 0 := ((root₂_lt_neg_one hn2).trans (by norm_num)).ne
  have hε_abs : |(ε₀ : ℝ)| = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
  have hcalc : ∀ (p q : ℤ),
      Real.log |(ε₀ : ℝ) * root₀ n ^ p * root₂ n ^ q| =
        (p : ℝ) * Real.log (root₀ n) + (q : ℝ) * Real.log |root₂ n| := fun p q ↦ by
    rw [abs_mul, abs_mul, hε_abs, one_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos,
      Real.log_mul (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ (abs_ne_zero.mpr hr2_ne)),
      Real.log_zpow, Real.log_zpow]
  refine ⟨?_, ?_, ?_⟩
  · rw [hβ₀, hcalc]
  · rw [hβ₁, hcalc]; push_cast; ring
  · rw [hβ₂, hcalc]; push_cast; ring

/-- Cramer's-rule upper bound on the fundamental-unit exponents `(a, b)` in terms of any two
distinct conjugates `|log |β_k||` and `|log |β_l||` for `n ≥ 3`. -/
theorem max_ab_le_of_log_beta {n : ℤ} (hn : 3 ≤ n) {s t x y : ℤ}
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {ε₀ a b : ℤ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b)
    (hβ₁ : beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a))
    (hβ₂ : beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b)) :
    max |(a : ℝ)| |(b : ℝ)| ≤
      (3 / Real.log (n : ℝ)) *
        max |(Real.log |beta n s t x y k|)| |(Real.log |beta n s t x y l|)| := by
  have hn2 : 2 ≤ n := by omega
  have hlogn_gt : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  obtain ⟨⟨hlog0_gt, _⟩, _, ⟨_, hlog2_lt⟩⟩ := cor_root_logs_repaired hn
  have hL₀_pos : 0 < Real.log (root₀ n) := by linarith
  have hL₂_pos : 0 < Real.log |root₂ n| := log_abs_root₂_pos hn2
  obtain ⟨hinv1, hinv2⟩ := inv_bounds_of_three_le hn
  have hL₂_lt : Real.log |root₂ n| < Real.log (root₀ n) := by linarith
  obtain ⟨h0, h1, h2⟩ := log_beta_linear_system hn hε₀ hβ₀ hβ₁ hβ₂
  set L₀ := Real.log (root₀ n)
  set L₂ := Real.log |root₂ n|
  have hstep : ∀ {L_k L_l : ℝ},
      max |(a : ℝ)| |(b : ℝ)| ≤ (3 / L₀) * max |L_k| |L_l| →
      max |(a : ℝ)| |(b : ℝ)| ≤ (3 / Real.log (n : ℝ)) * max |L_k| |L_l| := fun h ↦
    h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog0_gt.le)
      (le_trans (abs_nonneg _) (le_max_left _ _)))
  have hpair01 : max |(a : ℝ)| |(b : ℝ)| ≤
      (3 / L₀) * max |(Real.log |beta n s t x y 0|)| |(Real.log |beta n s t x y 1|)| :=
    cramer_ab_le_of_pair hL₀_pos hL₂_pos (c₁ := L₀) (c₂ := -L₂) (d₁ := L₀ + L₂) (d₂ := L₀)
      (by rw [abs_of_pos hL₀_pos, abs_neg, abs_of_pos hL₂_pos]; linarith)
      (by rw [abs_of_pos (by linarith), abs_of_pos hL₀_pos]; linarith)
      (by rw [h0, h1]; ring) (by rw [h0, h1]; ring)
  have hpair02 : max |(a : ℝ)| |(b : ℝ)| ≤
      (3 / L₀) * max |(Real.log |beta n s t x y 0|)| |(Real.log |beta n s t x y 2|)| :=
    cramer_ab_le_of_pair hL₀_pos hL₂_pos (c₁ := L₀ + L₂) (c₂ := L₂) (d₁ := L₂) (d₂ := -L₀)
      (by rw [abs_of_pos (by linarith), abs_of_pos hL₂_pos]; linarith)
      (by rw [abs_of_pos hL₂_pos, abs_neg, abs_of_pos hL₀_pos]; linarith)
      (by rw [h0, h2]; ring) (by rw [h0, h2]; ring)
  have hpair12 : max |(a : ℝ)| |(b : ℝ)| ≤
      (3 / L₀) * max |(Real.log |beta n s t x y 1|)| |(Real.log |beta n s t x y 2|)| :=
    cramer_ab_le_of_pair hL₀_pos hL₂_pos
      (c₁ := -(L₀ + L₂)) (c₂ := -L₀) (d₁ := -L₂) (d₂ := -(L₀ + L₂))
      (by rw [abs_neg, abs_neg, abs_of_pos (by linarith), abs_of_pos hL₀_pos]; linarith)
      (by rw [abs_neg, abs_neg, abs_of_pos hL₂_pos, abs_of_pos (by linarith)]; linarith)
      (by rw [h1, h2]; ring) (by rw [h1, h2]; ring)
  refine hstep ?_
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hjk hjl hkl ⊢
  all_goals first
    | exact (hjk rfl).elim
    | exact (hjl rfl).elim
    | exact (hkl rfl).elim
    | exact hpair01
    | exact hpair02
    | exact hpair12
    | exact hpair01.trans_eq (congrArg _ (max_comm _ _))
    | exact hpair02.trans_eq (congrArg _ (max_comm _ _))
    | exact hpair12.trans_eq (congrArg _ (max_comm _ _))

private lemma abs_log_beta_le_three_ab_log {n : ℤ} (hn : 3 ≤ n) {s t x y : ℤ}
    {ε₀ a b : ℤ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b)
    (hβ₁ : beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a))
    (hβ₂ : beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b)) (i : Fin 3) :
    |(Real.log |beta n s t x y i|)| ≤ 3 * max |(a : ℝ)| |(b : ℝ)| * Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hlogn_gt : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  obtain ⟨⟨hlog0_gt, hlog0_lt⟩, _, ⟨_, hlog2_lt⟩⟩ := cor_root_logs_repaired hn
  have hlog0_pos : 0 < Real.log (root₀ n) := by linarith
  have hlog2_pos : 0 < Real.log |root₂ n| := log_abs_root₂_pos hn2
  obtain ⟨hinv1, hinv2⟩ := inv_bounds_of_three_le hn
  have h2n2 : 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
  have h201 : 2 * Real.log (root₀ n) + Real.log |root₂ n| ≤ 3 * Real.log (n : ℝ) := by linarith
  have h102 : Real.log (root₀ n) + 2 * Real.log |root₂ n| ≤ 3 * Real.log (n : ℝ) := by linarith
  obtain ⟨hL0, hL1, hL2⟩ := log_beta_linear_system hn hε₀ hβ₀ hβ₁ hβ₂
  set Mab := max |(a : ℝ)| |(b : ℝ)|
  have ha_le : |(a : ℝ)| ≤ Mab := le_max_left _ _
  have hb_le : |(b : ℝ)| ≤ Mab := le_max_right _ _
  have hMab_nn : 0 ≤ Mab := le_trans (abs_nonneg _) ha_le
  have hcore : ∀ {u v p q : ℝ}, |u| ≤ p * Mab → |v| ≤ q * Mab →
      p * Real.log (root₀ n) + q * Real.log |root₂ n| ≤ 3 * Real.log (n : ℝ) →
      |(u * Real.log (root₀ n) + v * Real.log |root₂ n|)| ≤ 3 * Mab * Real.log (n : ℝ) :=
    fun {u v p q} hu hv hpq ↦ by
      calc |(u * Real.log (root₀ n) + v * Real.log |root₂ n|)|
          ≤ |u * Real.log (root₀ n)| + |(v * Real.log |root₂ n|)| := abs_add_le _ _
        _ = |u| * Real.log (root₀ n) + |v| * Real.log |root₂ n| := by
            rw [abs_mul, abs_mul, abs_of_pos hlog0_pos, abs_of_pos hlog2_pos]
        _ ≤ Mab * (p * Real.log (root₀ n) + q * Real.log |root₂ n|) := by nlinarith
        _ ≤ Mab * (3 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hpq hMab_nn
        _ = 3 * Mab * Real.log (n : ℝ) := by ring
  fin_cases i
  · change |(Real.log |beta n s t x y 0|)| ≤ _
    rw [hL0]
    exact hcore (p := 1) (q := 1) (by linarith) (by linarith) (by linarith)
  · change |(Real.log |beta n s t x y 1|)| ≤ _
    rw [hL1]
    have hab : |-(a : ℝ) + (b : ℝ)| ≤ 2 * Mab :=
      (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    exact hcore (p := 2) (q := 1) hab (by rw [abs_neg]; linarith) (by linarith)
  · change |(Real.log |beta n s t x y 2|)| ≤ _
    rw [hL2]
    have hab : |(a : ℝ) - (b : ℝ)| ≤ 2 * Mab := (abs_sub _ _).trans (by linarith)
    exact hcore (p := 1) (q := 2) (by rw [abs_neg]; linarith) hab (by linarith)

/-- Lemma 6 (`lem: coeff-ub`): explicit two-sided bounds on the fundamental-unit exponents `(a, b)`
of `β₀ = ε₀ * λ₀^a * λ₂^b`, matching `max(|a|, |b|) = Θ(log |y| / log n + τ)`. -/
theorem lem_coeff_ub {n : ℤ} (hn : 3 ≤ n) {s t x y : ℤ}
    (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|) (hτ : 3 ≤ tau s t)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hsepk : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t k| <
      |alpha n s t j - alpha n s t k|)
    (hsepl : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t l| <
      |alpha n s t j - alpha n s t l|)
    (hβj : |beta n s t x y j| ≤ 1 / 32)
    {ε₀ a b : ℤ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b)
    (hβ₁ : beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a))
    (hβ₂ : beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b)) :
    (1 / 160 : ℝ) * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) ≤
        max |(a : ℝ)| |(b : ℝ)| ∧
      max |(a : ℝ)| |(b : ℝ)| ≤
        12 * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := by linarith
  have hlogy_ge : Real.log 2 ≤ Real.log |(y : ℝ)| := Real.log_le_log zero_lt_two hy_abs
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hτ3 : (3 : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast hτ
  have hnn : 0 ≤ Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ) := by
    have : 0 ≤ Real.log |(y : ℝ)| := by linarith
    positivity
  have hαj_gt : 1 / (2 * |(y : ℝ)|) < |alpha n s t j| :=
    eq_alphaj_y (by linarith) (x_ne_zero_of_abs_y_ge_two hn2 hF hy) (ne_zero_of_two_le_abs hy)
  obtain ⟨hmax_lo, _⟩ := lem_alphamax_uncond hn s t
  have hLm_ub : ∀ m : Fin 3,
      (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t m| < |alpha n s t j - alpha n s t m| →
      |(Real.log |beta n s t x y m|)| ≤
        3 * (Real.log |(y : ℝ)| + (tau s t : ℝ) * Real.log (n : ℝ)) := by
    intro m hsepm
    have happ := abs_le.mp (log_abs_beta_approx hn2 hF hy hsepm (by linarith))
    have hdiff_gt : 1 / (4 * |(y : ℝ)|) < |alpha n s t j - alpha n s t m| := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left |alpha n s t j| |alpha n s t m|)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [show 1 / (4 * |(y : ℝ)|) = (1 / 2 : ℝ) * (1 / (2 * |(y : ℝ)|)) by ring]
    have hdiff_pos : 0 < |alpha n s t j - alpha n s t m| := lt_trans (by positivity) hdiff_gt
    have hdiff_le : |alpha n s t j - alpha n s t m| ≤ 2 * (n : ℝ) ^ (3 * (tau s t : ℝ)) := by
      have h2 := max_le (abs_alpha_le_rpow_three_tau hn s t j)
        (abs_alpha_le_rpow_three_tau hn s t m)
      linarith [abs_alpha_sub_le_two_max n s t j m]
    have hlog_le : Real.log |alpha n s t j - alpha n s t m| ≤
        Real.log 2 + 3 * (tau s t : ℝ) * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log hdiff_pos hdiff_le
      rwa [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos] at h1
    have hlog_ge : -(2 * Real.log 2) <
        Real.log |(y : ℝ)| + Real.log |alpha n s t j - alpha n s t m| := by
      have hmul : (1 / 4 : ℝ) < |(y : ℝ)| * |alpha n s t j - alpha n s t m| := by
        have h := mul_lt_mul_of_pos_left hdiff_gt hy_pos
        linarith [show |(y : ℝ)| * (1 / (4 * |(y : ℝ)|)) = 1 / 4 by field_simp]
      have h1 := Real.log_lt_log (by norm_num) hmul
      rw [Real.log_mul hy_pos.ne' hdiff_pos.ne', show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
        Real.log_inv, Real.log_pow] at h1
      push_cast at h1; linarith
    have hτ_nn : (0 : ℝ) ≤ (tau s t : ℝ) * Real.log (n : ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hupper : max |(a : ℝ)| |(b : ℝ)| ≤
      12 * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) := by
    have h1 := max_ab_le_of_log_beta hn hjk hjl hkl hε₀ hβ₀ hβ₁ hβ₂
    have h2 := mul_le_mul_of_nonneg_left (max_le (hLm_ub k hsepk) (hLm_ub l hsepl))
      (show 0 ≤ 3 / Real.log (n : ℝ) by positivity)
    have h3 : (3 / Real.log (n : ℝ)) *
          (3 * (Real.log |(y : ℝ)| + (tau s t : ℝ) * Real.log (n : ℝ))) =
        9 * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) := by field_simp; ring
    linarith
  have hMβ_lb : (1 / 20 : ℝ) * (Real.log |(y : ℝ)| + (tau s t : ℝ) * Real.log (n : ℝ)) ≤
      max |(Real.log |beta n s t x y k|)| |(Real.log |beta n s t x y l|)| := by
    have hmax_perm : max (max |alpha n s t j| |alpha n s t k|)
          (max |alpha n s t j| |alpha n s t l|) =
        max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) := by
      rw [← max_perm_fin3 (fun i ↦ |alpha n s t i|) hjk hjl hkl, max_assoc,
        max_left_comm |alpha n s t k|, ← max_assoc, max_self]
    have hlb_at : ∀ m : Fin 3,
        (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t m| < |alpha n s t j - alpha n s t m| →
        (n : ℝ) ^ ((19 / 100 : ℝ) * (tau s t : ℝ)) ≤ max |alpha n s t j| |alpha n s t m| →
        (1 / 20 : ℝ) * (Real.log |(y : ℝ)| + (tau s t : ℝ) * Real.log (n : ℝ)) ≤
          |(Real.log |beta n s t x y m|)| := fun m hsepm hge ↦ by
      have happ := (abs_le.mp (log_abs_beta_approx hn2 hF hy hsepm (by linarith))).1
      have hlog_diff : -Real.log 2 + (19 / 100 : ℝ) * (tau s t : ℝ) * Real.log (n : ℝ) <
          Real.log |alpha n s t j - alpha n s t m| := by
        have h1 := Real.log_lt_log (by positivity)
          (show (1 / 2 : ℝ) * (n : ℝ) ^ ((19 / 100 : ℝ) * (tau s t : ℝ)) <
            |alpha n s t j - alpha n s t m| by linarith)
        rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
          one_div, Real.log_inv, Real.log_rpow hn_pos] at h1
      have hτlogn : (3 : ℝ) < (tau s t : ℝ) * Real.log (n : ℝ) := by nlinarith
      exact (show (1 / 20 : ℝ) * (Real.log |(y : ℝ)| + (tau s t : ℝ) * Real.log (n : ℝ)) ≤
        Real.log |beta n s t x y m| by linarith).trans (le_abs_self _)
    rcases le_max_iff.mp (hmax_lo.trans_eq hmax_perm.symm) with hk_ge | hl_ge
    · exact (hlb_at k hsepk hk_ge).trans (le_max_left _ _)
    · exact (hlb_at l hsepl hl_ge).trans (le_max_right _ _)
  have hlower : (1 / 160 : ℝ) * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) ≤
      max |(a : ℝ)| |(b : ℝ)| := by
    have hMβ_le := max_le (abs_log_beta_le_three_ab_log hn hε₀ hβ₀ hβ₁ hβ₂ k)
      (abs_log_beta_le_three_ab_log hn hε₀ hβ₀ hβ₁ hβ₂ l)
    have hdiv := div_le_div_of_nonneg_right (hMβ_lb.trans hMβ_le)
      (show 0 ≤ 3 * Real.log (n : ℝ) by positivity)
    rw [show (1 / 20 : ℝ) * (Real.log |(y : ℝ)| + (tau s t : ℝ) * Real.log (n : ℝ)) /
        (3 * Real.log (n : ℝ)) =
      (1 / 60 : ℝ) * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) by field_simp; ring,
      show 3 * max |(a : ℝ)| |(b : ℝ)| * Real.log (n : ℝ) / (3 * Real.log (n : ℝ)) =
        max |(a : ℝ)| |(b : ℝ)| by field_simp] at hdiv
    linarith
  exact ⟨hlower, hupper⟩

/-! ### 6. Siegel Linear Forms (`eq: LF`) and (`eq: lambdaprime`) -/

/-- Equation (`eq: LF`): nonvanishing and explicit upper bound for the Siegel linear form
`Λ = log |β_l / β_k| + log |(α_j - α_k) / (α_j - α_l)|`. -/
theorem eq_LF {n : ℤ} (hn : 3 ≤ n) {s t x y : ℤ} {c₁ : ℝ}
    (hst : s ≠ 0 ∨ t ≠ 0) (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hmink : |beta n s t x y j| ≤ |beta n s t x y k|)
    (hminl : |beta n s t x y j| ≤ |beta n s t x y l|)
    (hsepk : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t k| <
      |alpha n s t j - alpha n s t k|)
    (hsepl : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t l| <
      |alpha n s t j - alpha n s t l|)
    (hmax : (n : ℝ) ^ (c₁ * (tau s t : ℝ)) ≤
      max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|))
    (hlarge : 256 < (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ))) :
    0 < |(Real.log |beta n s t x y l / beta n s t x y k| +
        Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| ∧
      |(Real.log |beta n s t x y l / beta n s t x y k| +
        Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| <
        1024 / ((y : ℝ) ^ 2 * (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ))) := by
  have hn2 : 2 ≤ n := by omega
  have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := by linarith
  have hy2 : (4 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith [sq_abs (y : ℝ)]
  have hβj_ne := beta_ne_zero n s t x y hF j
  have hβk_ne := beta_ne_zero n s t x y hF k
  have hβl_ne := beta_ne_zero n s t x y hF l
  have hα_inj := alpha_injective hn2 hst
  have hjk_ne : alpha n s t j - alpha n s t k ≠ 0 := sub_ne_zero.mpr (fun h ↦ hjk (hα_inj h))
  have hjl_ne : alpha n s t j - alpha n s t l ≠ 0 := sub_ne_zero.mpr (fun h ↦ hjl (hα_inj h))
  have hkl_ne : alpha n s t k - alpha n s t l ≠ 0 := sub_ne_zero.mpr (fun h ↦ hkl (hα_inj h))
  have hβj_ub := (betaj_ub hn hF hy hjk hjl hkl hmink hminl hsepk hsepl hmax).2
  set E : ℝ := (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ))
  have hE_pos : 0 < E := by linarith
  have hβj_half : |beta n s t x y j| < 1 / 2 :=
    hβj_ub.trans_lt (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  set v : ℝ := (beta n s t x y j / beta n s t x y k) *
    ((alpha n s t k - alpha n s t l) / (alpha n s t j - alpha n s t l))
  have hv_ne : v ≠ 0 :=
    mul_ne_zero (div_ne_zero hβj_ne hβk_ne) (div_ne_zero hkl_ne hjl_ne)
  have hsiegel : (beta n s t x y l / beta n s t x y k) *
      ((alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)) = 1 - v := by
    have hs := eq_siegel n s t x y j k l; dsimp only [v]; field_simp; linarith
  have ha_pos : ∀ i : Fin 3, 0 < |alpha n s t i| := fun i ↦ abs_pos.mpr (alpha_ne_zero hn2 s t i)
  have hβk_gt : (1 / 4 : ℝ) * |(y : ℝ)| * max |alpha n s t j| |alpha n s t k| <
      |beta n s t x y k| := by
    have h1 := betakl_lb n s t x y hmink
    have h2 := mul_lt_mul_of_pos_left hsepk hy_pos
    linarith
  have hinv_βk : (|beta n s t x y k|)⁻¹ <
      4 / (|(y : ℝ)| * max |alpha n s t j| |alpha n s t k|) := by
    have h := (inv_lt_inv₀ (abs_pos.mpr hβk_ne) (by have := ha_pos j; positivity)).mpr hβk_gt
    rwa [show ((1 / 4 : ℝ) * |(y : ℝ)| * max |alpha n s t j| |alpha n s t k|)⁻¹ =
      4 / (|(y : ℝ)| * max |alpha n s t j| |alpha n s t k|) by field_simp] at h
  have hinv_jl : (|alpha n s t j - alpha n s t l|)⁻¹ <
      2 / max |alpha n s t j| |alpha n s t l| := by
    have h := (inv_lt_inv₀ (abs_pos.mpr hjl_ne) (by have := ha_pos j; positivity)).mpr hsepl
    rwa [show ((1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t l|)⁻¹ =
      2 / max |alpha n s t j| |alpha n s t l| by field_simp] at h
  have hv_lt : |v| < 512 / ((y : ℝ) ^ 2 * E) := by
    have hv_abs : |v| = |beta n s t x y j| * (|beta n s t x y k|)⁻¹ *
        (|alpha n s t k - alpha n s t l| * (|alpha n s t j - alpha n s t l|)⁻¹) := by
      dsimp only [v]; rw [abs_mul, abs_div, abs_div, div_eq_mul_inv, div_eq_mul_inv]
    have h1 : |beta n s t x y j| * (|beta n s t x y k|)⁻¹ <
        (16 / ((y : ℝ) ^ 2 * E)) * (4 / (|(y : ℝ)| * max |alpha n s t j| |alpha n s t k|)) :=
      (mul_le_mul_of_nonneg_right hβj_ub (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left hinv_βk (by positivity))
    have h2 : |alpha n s t k - alpha n s t l| * (|alpha n s t j - alpha n s t l|)⁻¹ <
        (2 * max |alpha n s t k| |alpha n s t l|) * (2 / max |alpha n s t j| |alpha n s t l|) :=
      (mul_le_mul_of_nonneg_right (abs_alpha_sub_le_two_max n s t k l) (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left hinv_jl (by have := ha_pos k; positivity))
    have h3 := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    rw [show ((16 / ((y : ℝ) ^ 2 * E)) * (4 / (|(y : ℝ)| * max |alpha n s t j| |alpha n s t k|))) *
          ((2 * max |alpha n s t k| |alpha n s t l|) *
            (2 / max |alpha n s t j| |alpha n s t l|)) =
        (256 / ((y : ℝ) ^ 2 * |(y : ℝ)| * E)) *
          (max |alpha n s t k| |alpha n s t l| /
            (max |alpha n s t j| |alpha n s t k| * max |alpha n s t j| |alpha n s t l|)) by
          field_simp; ring] at h3
    have h5 := mul_lt_mul_of_pos_left (lem_alphasalad hn2 hF hy j k l hβj_half)
      (show 0 < 256 / ((y : ℝ) ^ 2 * |(y : ℝ)| * E) by positivity)
    rw [show (256 / ((y : ℝ) ^ 2 * |(y : ℝ)| * E)) * (2 * |(y : ℝ)|) =
      512 / ((y : ℝ) ^ 2 * E) by field_simp; ring] at h5
    linarith [hv_abs]
  have hv_half : |v| < 1 / 2 := hv_lt.trans (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  have h1v_pos : 0 < 1 - v := by linarith [(abs_le.mp hv_half.le).2]
  have hΛ_eq : Real.log |beta n s t x y l / beta n s t x y k| +
      Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)| =
      Real.log (1 - v) := by
    rw [← Real.log_mul (abs_ne_zero.mpr (div_ne_zero hβl_ne hβk_ne))
        (abs_ne_zero.mpr (div_ne_zero hjk_ne hjl_ne)),
      ← abs_mul, hsiegel, abs_of_pos h1v_pos]
  rw [hΛ_eq]
  have h1024 : 2 * (512 / ((y : ℝ) ^ 2 * E)) = 1024 / ((y : ℝ) ^ 2 * E) := by ring
  refine ⟨abs_pos.mpr fun h0 ↦ hv_ne ?_, (abs_log_one_sub_le hv_half.le).trans_lt (by linarith)⟩
  have h1 : 1 - v = 1 := by rw [← Real.exp_log h1v_pos, h0, Real.exp_zero]
  linarith

/-- Index in `{j, m}` achieving the larger absolute value of `alpha n s t`. -/
noncomputable def maxIdx (n s t : ℤ) (j m : Fin 3) : Fin 3 :=
  if |alpha n s t j| < |alpha n s t m| then m else j

/-- Defining formula for `maxIdx`. -/
theorem maxIdx_def (n s t : ℤ) (j m : Fin 3) :
    maxIdx n s t j m = if |alpha n s t j| < |alpha n s t m| then m else j := by
  rfl

/-- The absolute value of `alpha` at `maxIdx n s t j m` equals `max |α_j| |α_m|`. -/
@[simp]
theorem abs_alpha_maxIdx (n s t : ℤ) (j m : Fin 3) :
    |alpha n s t (maxIdx n s t j m)| = max |alpha n s t j| |alpha n s t m| := by
  rw [maxIdx_def]
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

/-- `maxIdx n s t j m` is either `j` or `m`. -/
theorem maxIdx_eq_left_or_right (n s t : ℤ) (j m : Fin 3) :
    maxIdx n s t j m = j ∨ maxIdx n s t j m = m := by
  rw [maxIdx_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma abs_log_alpha_sub_sub_log_maxIdx {n : ℤ} (hn : 2 ≤ n) {s t : ℤ} {c₁ : ℝ}
    (hst : s ≠ 0 ∨ t ≠ 0) {j m : Fin 3} (hjm : j ≠ m)
    (hsep : ∀ {p q : Fin 3}, p ≠ q → |alpha n s t p| < |alpha n s t q| →
      |alpha n s t p / alpha n s t q| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ∧
        (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ 1 / 2) :
    |(Real.log |alpha n s t j - alpha n s t m| - Real.log |alpha n s t (maxIdx n s t j m)|)| <
      2 * (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) := by
  have ha_ne : ∀ i : Fin 3, alpha n s t i ≠ 0 := alpha_ne_zero hn s t
  have hcore : ∀ {p q : Fin 3}, p ≠ q → |alpha n s t p| < |alpha n s t q| →
      |(Real.log |alpha n s t p - alpha n s t q| - Real.log |alpha n s t q|)| <
        2 * (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) := fun {p q} hpq hlt ↦ by
    obtain ⟨hq_lt, hhalf⟩ := hsep hpq hlt
    set w : ℝ := alpha n s t p / alpha n s t q
    have hw_half : |w| ≤ 1 / 2 := hq_lt.le.trans hhalf
    have h1w_pos : 0 < 1 - w := by linarith [(abs_le.mp hw_half).2]
    have hsub : |alpha n s t p - alpha n s t q| = |alpha n s t q| * (1 - w) := by
      have h1 : alpha n s t p - alpha n s t q = -(alpha n s t q * (1 - w)) := by
        dsimp only [w]; field_simp [ha_ne q]; ring
      rw [h1, abs_neg, abs_mul, abs_of_pos h1w_pos]
    rw [hsub, Real.log_mul (abs_ne_zero.mpr (ha_ne q)) h1w_pos.ne', add_sub_cancel_left]
    exact (abs_log_one_sub_le hw_half).trans_lt (by linarith)
  rw [maxIdx_def]
  rcases lt_or_gt_of_ne (alpha_abs_ne hn hst hjm) with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    exact hcore hjm hlt
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    rw [abs_sub_comm (alpha n s t j) (alpha n s t m)]
    exact hcore hjm.symm hgt

/-- Explicit constant form of `\eqref{eq: lambdaprime}`: replacing `α_j - α_k` and `α_j - α_l`
by their dominant terms `α_u` and `α_v` yields
`|log |β_l / β_k| + log |α_u / α_v|| < 260 / n ^ ((c₁ / 2) * τ)`. -/
theorem eq_lambdaprime_explicit {n : ℤ} (hn : 3 ≤ n) {s t x y : ℤ} {c₁ : ℝ}
    (hst : s ≠ 0 ∨ t ≠ 0) (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hmink : |beta n s t x y j| ≤ |beta n s t x y k|)
    (hminl : |beta n s t x y j| ≤ |beta n s t x y l|)
    (hsep : ∀ {p q : Fin 3}, p ≠ q → |alpha n s t p| < |alpha n s t q| →
      |alpha n s t p / alpha n s t q| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ∧
        (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ 1 / 2)
    (hmax : (n : ℝ) ^ (c₁ * (tau s t : ℝ)) ≤
      max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|))
    (hlarge : 256 < (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ))) :
    |(Real.log |beta n s t x y l / beta n s t x y k| +
        Real.log |alpha n s t (maxIdx n s t j k) / alpha n s t (maxIdx n s t j l)|)| <
      260 / (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha_ne : ∀ i : Fin 3, alpha n s t i ≠ 0 := alpha_ne_zero hn2 s t
  have hsep_half : ∀ {u v : Fin 3}, u ≠ v → |alpha n s t u| < |alpha n s t v| →
      (1 / 2 : ℝ) * |alpha n s t v| < |alpha n s t u - alpha n s t v| := fun {u v} huv hlt ↦ by
    obtain ⟨hq, hh⟩ := hsep huv hlt
    have hmul : |alpha n s t u| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) * |alpha n s t v| := by
      rwa [abs_div, div_lt_iff₀ (abs_pos.mpr (ha_ne v))] at hq
    have hrev : |alpha n s t v| - |alpha n s t u| ≤ |alpha n s t u - alpha n s t v| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have hle := mul_le_mul_of_nonneg_right hh (abs_nonneg (alpha n s t v))
    linarith
  have hLF := (eq_LF hn hst hF hy hjk hjl hkl hmink hminl
    (abs_alpha_sub_gt_half_max hn2 hst hsep_half hjk)
    (abs_alpha_sub_gt_half_max hn2 hst hsep_half hjl) hmax hlarge).2
  set E : ℝ := (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ))
  have hE_pos : 0 < E := by linarith
  have hy2 : (4 : ℝ) ≤ (y : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    nlinarith [sq_abs (y : ℝ)]
  have hLF_256 : |(Real.log |beta n s t x y l / beta n s t x y k| +
        Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| <
      256 / E :=
    hLF.trans_le (by rw [div_le_div_iff₀ (by positivity) hE_pos]; nlinarith)
  have herr_k := abs_log_alpha_sub_sub_log_maxIdx hn2 hst hjk hsep
  have herr_l := abs_log_alpha_sub_sub_log_maxIdx hn2 hst hjl hsep
  have hrpow_le : (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ 1 / E := by
    have heq : (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) = (E * E)⁻¹ := by
      dsimp only [E]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; ring
    rw [heq, one_div]
    exact inv_anti₀ hE_pos (by nlinarith)
  have hα_inj := alpha_injective hn2 hst
  have hjk_ne : alpha n s t j - alpha n s t k ≠ 0 := sub_ne_zero.mpr (fun h ↦ hjk (hα_inj h))
  have hjl_ne : alpha n s t j - alpha n s t l ≠ 0 := sub_ne_zero.mpr (fun h ↦ hjl (hα_inj h))
  set A := Real.log |beta n s t x y l / beta n s t x y k| +
    Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|
  set Bk := Real.log |alpha n s t j - alpha n s t k| -
    Real.log |alpha n s t (maxIdx n s t j k)|
  set Bl := Real.log |alpha n s t j - alpha n s t l| -
    Real.log |alpha n s t (maxIdx n s t j l)|
  have hsplit : Real.log |beta n s t x y l / beta n s t x y k| +
      Real.log |alpha n s t (maxIdx n s t j k) / alpha n s t (maxIdx n s t j l)| =
      A - Bk + Bl := by
    dsimp only [A, Bk, Bl]
    rw [abs_div (alpha n s t (maxIdx n s t j k)), abs_div (alpha n s t j - alpha n s t k),
      Real.log_div (abs_ne_zero.mpr (ha_ne _)) (abs_ne_zero.mpr (ha_ne _)),
      Real.log_div (abs_ne_zero.mpr hjk_ne) (abs_ne_zero.mpr hjl_ne)]
    ring
  rw [hsplit]
  have htri : |A - Bk + Bl| ≤ |A| + |Bk| + |Bl| := by
    linarith [abs_add_le (A - Bk) Bl, abs_sub A Bk]
  have hsum_eq : 256 / E + 2 * (1 / E) + 2 * (1 / E) = 260 / E := by ring
  linarith

private lemma rpow_ge_of_large {ε c B : ℝ} (hε : 0 < ε) (hc : 0 < c) (hB : 0 < B) :
    ∃ N : ℤ, 3 ≤ N ∧ ∀ {n s t : ℤ}, N ≤ n → MainCondition ε s t →
      B ≤ (n : ℝ) ^ (c * (tau s t : ℝ)) := by
  obtain ⟨N, hN, hle⟩ := rpow_neg_le_of_large hε hc (one_div_pos.mpr hB)
  refine ⟨N, hN, fun {n s t} hn hcond ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := hle hn hcond
  rw [show -c * (tau s t : ℝ) = -(c * (tau s t : ℝ)) by ring,
    Real.rpow_neg hn_pos.le, one_div] at h1
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) hB).mp h1

private lemma large_n_sep_setup {ε c₁ B : ℝ} (hε : 0 < ε) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < ε)
    (hB : 0 < B) :
    ∃ N₀ : ℤ, 3 ≤ N₀ ∧ ∀ {n s t : ℤ}, N₀ ≤ n → MainCondition ε s t →
      (s ≠ 0 ∨ t ≠ 0) ∧
        (n : ℝ) ^ (c₁ * (tau s t : ℝ)) ≤
          max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) ∧
        B ≤ (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) ∧
        (∀ {p q : Fin 3}, p ≠ q → |alpha n s t p| < |alpha n s t q| →
          |alpha n s t p / alpha n s t q| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ∧
            (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ 1 / 2) ∧
        ∀ {p q : Fin 3}, p ≠ q →
          (1 / 2 : ℝ) * max |alpha n s t p| |alpha n s t q| < |alpha n s t p - alpha n s t q| := by
  obtain ⟨Na, hNa, hdiff⟩ := lem_alphadiff_of_lt_eps hε hc₁_pos hc₁_lt
  obtain ⟨Nb, _, hmax⟩ := lem_alphamax_of_lt_eps hε hc₁_pos hc₁_lt
  obtain ⟨Nc, _, hpow⟩ := rpow_ge_of_large hε (half_pos hc₁_pos) hB
  refine ⟨max Na (max Nb Nc), hNa.trans (le_max_left _ _), fun {n s t} hn hcond ↦ ?_⟩
  have hnNa : Na ≤ n := (le_max_left _ _).trans hn
  have hnNb : Nb ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnNc : Nc ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn2 : 2 ≤ n := by omega
  have hτ3 := three_le_tau_of_mainCondition hε hcond
  have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ3; omega
  exact ⟨hst, (hmax hnNb hcond).1, hpow hnNc hcond,
    fun hpq hlt ↦ ⟨(hdiff hnNa hcond hpq hlt).1, (hdiff hnNa hcond hpq hlt).2.1⟩,
    fun hpq ↦ abs_alpha_sub_gt_half_max hn2 hst
      (fun hpq' hlt ↦ (hdiff hnNa hcond hpq' hlt).2.2.2) hpq⟩

/-- Equation (`eq: lambdaprime`): for any `ε > 0` and `0 < c₁ < ε`, there exists an explicit
threshold `N₂ ≥ 3` such that the simplified Siegel linear form `Λ'` satisfies
`|log |β_l / β_k| + log |α_u / α_v|| < 1 / n ^ ((c₁ / 2) * τ)` for all `n ≥ N₂`. -/
theorem eq_lambdaprime {ε c₁ : ℝ} (hε : 0 < ε) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < ε) :
    ∃ N₂ : ℤ, 3 ≤ N₂ ∧ ∀ {n s t x y : ℤ}, N₂ ≤ n → MainCondition ε s t →
      |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {j k l : Fin 3}, j ≠ k → j ≠ l → k ≠ l →
        |beta n s t x y j| ≤ |beta n s t x y k| →
        |beta n s t x y j| ≤ |beta n s t x y l| →
        |(Real.log |beta n s t x y l / beta n s t x y k| +
            Real.log |alpha n s t (maxIdx n s t j k) / alpha n s t (maxIdx n s t j l)|)| <
          1 / (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) := by
  set c₁' : ℝ := (c₁ + ε) / 2
  set d : ℝ := (c₁' - c₁) / 2
  obtain ⟨N₀, hN₀, hsetup⟩ := large_n_sep_setup (c₁ := c₁') hε (by dsimp only [c₁']; linarith)
    (by dsimp only [c₁']; linarith) (by norm_num : (0 : ℝ) < 257)
  obtain ⟨Nb, _, hgap⟩ := rpow_ge_of_large (c := d) hε (by dsimp only [d, c₁']; linarith)
    (by norm_num : (0 : ℝ) < 260)
  refine ⟨max N₀ Nb, hN₀.trans (le_max_left _ _),
    fun {n s t x y} hn hcond hF hy {j k l} hjk hjl hkl hmink hminl ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hst, hmax, h257, hsep, _⟩ := hsetup hnN₀ hcond
  have hexp := eq_lambdaprime_explicit (hN₀.trans hnN₀) hst hF hy hjk hjl hkl hmink hminl
    hsep hmax (by linarith)
  have hsplit : (n : ℝ) ^ ((c₁' / 2) * (tau s t : ℝ)) =
      (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) * (n : ℝ) ^ (d * (tau s t : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [d]; ring
  have hle : 260 / (n : ℝ) ^ ((c₁' / 2) * (tau s t : ℝ)) ≤
      1 / (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) := by
    rw [hsplit, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hn_pos _), one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hgap ((le_max_right _ _).trans hn) hcond)
      (Real.rpow_pos_of_pos hn_pos _).le
  exact hexp.trans_le hle

/-! ### 7. Unconditional Large-`n` and All-`n` Forms of Lemma 5, Lemma 6, and `\eqref{eq: LF}` -/

private lemma exists_min_fin3 (f : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ f j ≤ f k ∧ f j ≤ f l := by
  rcases le_total (f 0) (f 1) with h01 | h10
  · rcases le_total (f 0) (f 2) with h02 | h20
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h02⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h20.trans h01⟩
  · rcases le_total (f 1) (f 2) with h12 | h21
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h12⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h21.trans h10, h21⟩

private lemma large_n_sep_and_betaj_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℤ, 3 ≤ N₀ ∧ ∀ {n s t x y : ℤ}, N₀ ≤ n → MainCondition ε s t →
      |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {j k l : Fin 3}, j ≠ k → j ≠ l → k ≠ l →
        |beta n s t x y j| ≤ |beta n s t x y k| →
        |beta n s t x y j| ≤ |beta n s t x y l| →
        (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t k| <
            |alpha n s t j - alpha n s t k| ∧
          (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t l| <
            |alpha n s t j - alpha n s t l| ∧
          |beta n s t x y j| ≤ 1 / 32 := by
  obtain ⟨N₀, hN₀, hsetup⟩ :=
    large_n_sep_setup hε (half_pos hε) (half_lt_self hε) (by norm_num : (0 : ℝ) < 128)
  refine ⟨N₀, hN₀, fun {n s t x y} hn hcond hF hy {j k l} hjk hjl hkl hmink hminl ↦ ?_⟩
  obtain ⟨_, hmax, h128, _, hsep⟩ := hsetup hn hcond
  have hβj_ub := (betaj_ub (hN₀.trans hn) hF hy hjk hjl hkl hmink hminl
    (hsep hjk) (hsep hjl) hmax).2
  have hy2 : (4 : ℝ) ≤ (y : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    nlinarith [sq_abs (y : ℝ)]
  have hden : (512 : ℝ) ≤ (y : ℝ) ^ 2 * (n : ℝ) ^ (((ε / 2) / 2) * (tau s t : ℝ)) := by nlinarith
  have hdiv : 16 / ((y : ℝ) ^ 2 * (n : ℝ) ^ (((ε / 2) / 2) * (tau s t : ℝ))) ≤ 16 / 512 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  exact ⟨hsep hjk, hsep hjl, by linarith⟩

/-- Large-`n` form of Lemma 5 (`lem: alphasalad`): for any `ε > 0`, there exists `N₀ ≥ 3` such
that for all `n ≥ N₀` and solutions of `|twistedThueForm n s t x y| = 1` under
`MainCondition ε s t` with `|y| ≥ 2` and `|β_j| ≤ min(|β_k|, |β_l|)`,
`max |α_k| |α_l| / (max |α_j| |α_k| * max |α_j| |α_l|) < 2 * |y|`. -/
theorem lem_alphasalad_large_n {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℤ, 3 ≤ N₀ ∧ ∀ {n s t x y : ℤ}, N₀ ≤ n → MainCondition ε s t →
      |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {j k l : Fin 3}, j ≠ k → j ≠ l → k ≠ l →
        |beta n s t x y j| ≤ |beta n s t x y k| →
        |beta n s t x y j| ≤ |beta n s t x y l| →
        max |alpha n s t k| |alpha n s t l| /
            (max |alpha n s t j| |alpha n s t k| * max |alpha n s t j| |alpha n s t l|) <
          2 * |(y : ℝ)| := by
  obtain ⟨N₀, hN₀, hstep⟩ := large_n_sep_and_betaj_le hε
  refine ⟨N₀, hN₀, fun {n s t x y} hn hcond hF hy {j k l} hjk hjl hkl hmink hminl ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hβj : |beta n s t x y j| < 1 / 2 :=
    (hstep hn hcond hF hy hjk hjl hkl hmink hminl).2.2.trans_lt (by norm_num)
  exact lem_alphasalad hn2 hF hy j k l hβj

/-- Large-`n` form of Lemma 6 (`lem: coeff-ub`): for any `ε > 0`, there exists `N₀ ≥ 3` such that
for all `n ≥ N₀` and solutions of `|twistedThueForm n s t x y| = 1` under `MainCondition ε s t`
with `|y| ≥ 2`, the fundamental-unit exponents `(a, b)` satisfy
`(1 / 160) * (log |y| / log n + τ) ≤ max |a| |b| ≤ 12 * (log |y| / log n + τ)`. -/
theorem lem_coeff_ub_large_n {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℤ, 3 ≤ N₀ ∧ ∀ {n s t x y : ℤ}, N₀ ≤ n → MainCondition ε s t →
      |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {ε₀ a b : ℤ}, (ε₀ = 1 ∨ ε₀ = -1) →
        beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b →
        (1 / 160 : ℝ) * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) ≤
            max |(a : ℝ)| |(b : ℝ)| ∧
          max |(a : ℝ)| |(b : ℝ)| ≤
            12 * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) := by
  obtain ⟨N₀, hN₀, hstep⟩ := large_n_sep_and_betaj_le hε
  refine ⟨N₀, hN₀, fun {n s t x y} hn hcond hF hy {ε₀ a b} hε₀ hβ₀ ↦ ?_⟩
  have hn3 : 3 ≤ n := hN₀.trans hn
  have hτ : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
  obtain ⟨hβ₁, hβ₂⟩ := beta_conj_of_beta_zero (by omega : 2 ≤ n) hF hε₀ hβ₀
  obtain ⟨j, k, l, hjk, hjl, hkl, hmink, hminl⟩ :=
    exists_min_fin3 (fun i ↦ |beta n s t x y i|)
  obtain ⟨hsepk, hsepl, hβj⟩ := hstep hn hcond hF hy hjk hjl hkl hmink hminl
  exact lem_coeff_ub hn3 hF hy hτ hjk hjl hkl hsepk hsepl hβj hε₀ hβ₀ hβ₁ hβ₂

/-- Full `n ≥ 3` form of Lemma 6 (`lem: coeff-ub`): for any `ε > 0`, there exist positive
constants `c_lo, c_hi > 0` such that for all `n ≥ 3` and all solutions of
`|twistedThueForm n s t x y| = 1` under `MainCondition ε s t` with `|y| ≥ 2`, the
fundamental-unit exponents `(a, b)` in `β₀ = ε₀ * λ₀^a * λ₂^b` satisfy
`c_lo * (log |y| / log n + τ) ≤ max |a| |b| ≤ c_hi * (log |y| / log n + τ)`. -/
theorem lem_coeff_ub_of_mainCondition {ε : ℝ} (hε : 0 < ε) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧ ∀ {n s t x y : ℤ},
      3 ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {ε₀ a b : ℤ}, (ε₀ = 1 ∨ ε₀ = -1) →
        beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b →
        c_lo * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) ≤
            max |(a : ℝ)| |(b : ℝ)| ∧
          max |(a : ℝ)| |(b : ℝ)| ≤
            c_hi * (Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)) := by
  obtain ⟨N₀, _, hlarge⟩ := lem_coeff_ub_large_n hε
  obtain ⟨K, _, hK⟩ := exists_bound_of_lt_threshold N₀
  set K' : ℝ := max K 3
  have hK'_3 : (3 : ℝ) ≤ K' := le_max_right _ _
  set M_β : ℝ := K' + K' ^ (3 * Nat.ceil K') * K'
  have hM_3 : (3 : ℝ) ≤ M_β := by
    have : 0 ≤ K' ^ (3 * Nat.ceil K') * K' := by positivity
    dsimp only [M_β]; linarith
  have hlogM_pos : 0 < Real.log M_β := Real.log_pos (by linarith)
  set c_lo : ℝ := min (1 / 160 : ℝ) (1 / (2 * K'))
  set c_hi : ℝ := max (12 : ℝ) (2 * Real.log M_β)
  refine ⟨c_lo, c_hi, lt_min (by norm_num) (by positivity), lt_of_lt_of_le (by norm_num)
    (le_max_left _ _), fun {n s t x y} hn3 hcond hF hy {ε₀ a b} hε₀ hβ₀ ↦ ?_⟩
  have hlogn_gt : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
  have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
  have hlogy_nn : 0 ≤ Real.log |(y : ℝ)| := (Real.log_pos (by linarith)).le
  have hτ3 : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
  set Q : ℝ := Real.log |(y : ℝ)| / Real.log (n : ℝ) + (tau s t : ℝ)
  have hQ_ge3 : (3 : ℝ) ≤ Q := by
    have : (3 : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast hτ3
    have : 0 ≤ Real.log |(y : ℝ)| / Real.log (n : ℝ) := by positivity
    dsimp only [Q]; linarith
  rcases le_or_gt N₀ n with hn_ge | hn_lt
  · obtain ⟨hlo, hhi⟩ := hlarge hn_ge hcond hF hy hε₀ hβ₀
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))⟩
  · have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ3; omega
    have ⟨hx_le, hy_le, hn_le, hs_le, ht_le⟩ :
        |(x : ℝ)| ≤ K' ∧ |(y : ℝ)| ≤ K' ∧ (n : ℝ) ≤ K' ∧ |(s : ℝ)| ≤ K' ∧ |(t : ℝ)| ≤ K' := by
      simpa only [max_le_iff] using (hK hn3 hn_lt hF hy hst).le.trans (le_max_left K 3)
    have hτ_le : (tau s t : ℝ) ≤ K' := (cast_tau_eq_max s t).symm ▸ max_le hs_le ht_le
    obtain ⟨hβ₁, hβ₂⟩ := beta_conj_of_beta_zero (by omega : 2 ≤ n) hF hε₀ hβ₀
    have hab_ge_one : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩
        simp only [neg_zero, add_zero, zpow_zero, mul_one] at hβ₀ hβ₁
        have heq : beta n s t x y 0 = beta n s t x y 1 := hβ₀.trans hβ₁.symm
        rw [beta_def, beta_def] at heq
        have hmul : (alpha n s t 0 - alpha n s t 1) * (y : ℝ) = 0 := by linarith
        have hαeq : alpha n s t 0 = alpha n s t 1 := sub_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right (Int.cast_ne_zero.mpr (ne_zero_of_two_le_abs hy)))
        exact absurd (alpha_injective (by omega : 2 ≤ n) hst hαeq) (by decide)
      · rcases not_and_or.mp hab with ha | hb
        · exact (show (1 : ℝ) ≤ |(a : ℝ)| by exact_mod_cast Int.one_le_abs ha).trans
            (le_max_left _ _)
        · exact (show (1 : ℝ) ≤ |(b : ℝ)| by exact_mod_cast Int.one_le_abs hb).trans
            (le_max_right _ _)
    have hQ_le : Q ≤ 2 * K' := by
      have h1 := (Real.log_le_log (by linarith) hy_le).trans
        (Real.log_le_sub_one_of_pos (by linarith))
      have hdiv := div_le_self hlogy_nn hlogn_gt.le
      dsimp only [Q]; linarith
    have hlower : c_lo * Q ≤ max |(a : ℝ)| |(b : ℝ)| := by
      have h1 : c_lo * Q ≤ (1 / (2 * K')) * Q :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hQ_le (show (0 : ℝ) ≤ 1 / (2 * K') by positivity)
      rw [one_div_mul_cancel (by positivity)] at h2
      linarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hβ_ub : ∀ i : Fin 3, |beta n s t x y i| ≤ M_β := fun i ↦ by
      have hα_pow : |alpha n s t i| ≤ K' ^ (3 * Nat.ceil K') := by
        have h3 : (n : ℝ) ^ (3 * (tau s t : ℝ)) ≤ K' ^ ((3 * Nat.ceil K' : ℕ) : ℝ) :=
          (Real.rpow_le_rpow hn_pos.le hn_le (by positivity)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by push_cast; linarith [hτ_le.trans (Nat.le_ceil K')]))
        rw [Real.rpow_natCast] at h3
        exact (abs_alpha_le_rpow_three_tau hn3 s t i).trans h3
      rw [beta_def]
      exact (abs_sub _ _).trans (by
        rw [abs_mul]
        exact add_le_add hx_le (mul_le_mul hα_pow hy_le (abs_nonneg _) (by positivity)))
    have hprod_β : |beta n s t x y 0| * |beta n s t x y 1| * |beta n s t x y 2| = 1 := by
      rw [← abs_mul, ← abs_mul, ← twistedThueForm_eq_mul_beta, hF]
    have hβ_pos : ∀ i : Fin 3, 0 < |beta n s t x y i| :=
      fun i ↦ abs_pos.mpr (beta_ne_zero n s t x y hF i)
    have hstep : ∀ i u v : Fin 3,
        |beta n s t x y i| * (|beta n s t x y u| * |beta n s t x y v|) = 1 →
        |(Real.log |beta n s t x y i|)| ≤ 2 * Real.log M_β := fun i u v huv ↦ by
      have hlow : (M_β ^ 2)⁻¹ ≤ |beta n s t x y i| := by
        rw [eq_inv_of_mul_eq_one_left huv]
        exact inv_anti₀ (mul_pos (hβ_pos u) (hβ_pos v))
          (by rw [sq]; exact mul_le_mul (hβ_ub u) (hβ_ub v) (hβ_pos v).le (by linarith))
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 := Real.log_le_log (inv_pos.mpr (by positivity)) hlow
        rw [Real.log_inv, Real.log_pow] at h1; push_cast at h1; linarith
      · have hhi : |beta n s t x y i| ≤ M_β ^ 2 := (hβ_ub i).trans (by nlinarith)
        have h1 := Real.log_le_log (hβ_pos i) hhi
        rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hm := max_le (hstep 0 1 2 (by rw [← hprod_β]; ring))
      (hstep 1 0 2 (by rw [← hprod_β]; ring))
    have hmax_ab : max |(a : ℝ)| |(b : ℝ)| ≤ 6 * Real.log M_β := by
      have hcr := max_ab_le_of_log_beta hn3 (j := 2) (k := 0) (l := 1)
        (by decide) (by decide) (by decide) hε₀ hβ₀ hβ₁ hβ₂
      have hcoef : (3 / Real.log (n : ℝ)) ≤ 3 := div_le_self (by norm_num) hlogn_gt.le
      have hmul := mul_le_mul hcoef hm
        (le_trans (abs_nonneg _) (le_max_left _ _)) (by norm_num)
      linarith
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (12 : ℝ) (2 * Real.log M_β))
      (show 0 ≤ Q by linarith)
    exact ⟨hlower, by nlinarith⟩

/-- Large-`n` form of `\eqref{eq: LF}`: for any `ε > 0` and `0 < c₁ < ε`, there exists `N₀ ≥ 3`
such that for all `n ≥ N₀` and solutions of `|twistedThueForm n s t x y| = 1` under
`MainCondition ε s t` with `|y| ≥ 2` and `|β_j| ≤ min(|β_k|, |β_l|)`,
`0 < |log |β_l / β_k| + log |(α_j - α_k) / (α_j - α_l)|| < 1024 / (y ^ 2 * n ^ ((c₁ / 2) * τ))`.
-/
theorem eq_LF_large_n {ε c₁ : ℝ} (hε : 0 < ε) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < ε) :
    ∃ N₀ : ℤ, 3 ≤ N₀ ∧ ∀ {n s t x y : ℤ}, N₀ ≤ n → MainCondition ε s t →
      |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {j k l : Fin 3}, j ≠ k → j ≠ l → k ≠ l →
        |beta n s t x y j| ≤ |beta n s t x y k| →
        |beta n s t x y j| ≤ |beta n s t x y l| →
        0 < |(Real.log |beta n s t x y l / beta n s t x y k| +
            Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| ∧
          |(Real.log |beta n s t x y l / beta n s t x y k| +
            Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| <
            1024 / ((y : ℝ) ^ 2 * (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ))) := by
  obtain ⟨N₀, hN₀, hsetup⟩ := large_n_sep_setup hε hc₁_pos hc₁_lt (by norm_num : (0 : ℝ) < 257)
  refine ⟨N₀, hN₀, fun {n s t x y} hn hcond hF hy {j k l} hjk hjl hkl hmink hminl ↦ ?_⟩
  obtain ⟨hst, hmax, h257, _, hsep⟩ := hsetup hn hcond
  exact eq_LF (hN₀.trans hn) hst hF hy hjk hjl hkl hmink hminl (hsep hjk) (hsep hjl) hmax
    (by linarith)

end Papers.arxiv_2306_11331

end
