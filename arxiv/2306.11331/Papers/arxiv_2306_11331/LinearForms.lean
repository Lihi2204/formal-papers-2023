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

public import Papers.arxiv_2306_11331.CoeffBounds

import Papers.arxiv_2306_11331.SmallN
import PaperLib.NumberTheory.NumberField.SimplestCubic.Height
import TauCeti.NumberTheory.Height.NumberField
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baker–Wüstholz Linear-Form Bounds for `y`, `τ`, and Unit Exponents

Formalization of the nonvanishing and integer-coordinate decomposition of the simplified Siegel
linear form $\Lambda'$, Lemma 7, Lemma 8,
Lemma 9, and the resulting pure-$n$ bounds `\eqref{eq: logy-by-n}` and
`\eqref{eq: coeff-by-n}` for Tobias Hilgart and Volker Ziegler, *On a conjecture of Levesque and
Waldschmidt* (`arXiv:2306.11331`).

## Main declarations

* `Papers.arxiv_2306_11331.lambdaprime_ne_zero`: unconditional nonvanishing of the simplified
  Siegel linear form $\Lambda' = \log |\beta_l / \beta_k| + \log |\alpha_u / \alpha_v|$ for
  $n \ge 2$ and $|y| \ge 2$.
* `Papers.arxiv_2306_11331.lambdaprime_int_coords`: integer linear combination representation
  $\Lambda' = A \log \lambda_0 + B \log |\lambda_2|$ with
  $\max(|A|, |B|) \le 3 \max(|a|, |b|) + 3 \tau$.
* `Papers.arxiv_2306_11331.lem_nonzero_LF`: Lemma 8, existence of
  a nonzero linear form in logarithms of $|\beta_k|, |\beta_l|, |\alpha_i|, 2$ with coefficients
  in $\{-1, 0, 1\}$ bounded by $n^{-(c_1 / 2) \tau}$.
* `Papers.arxiv_2306_11331.lem_logy_ub_large_n`, `Papers.arxiv_2306_11331.lem_logy_ub`:
  effective large-$n$ ($n \ge N$) and full ($n \ge 3$) forms of Lemma 7,
  establishing $\log |y| < c_2 \tau (\log n)^3 (\log \tau + \log \log n)$.
* `Papers.arxiv_2306_11331.lem_tau_bound_large_n`, `Papers.arxiv_2306_11331.lem_tau_bound`:
  effective large-$n$ ($n \ge N$) and full ($n \ge 3$) forms of Lemma 9,
  establishing $\tau < c_3 \log n \log \log n$.
* `Papers.arxiv_2306_11331.eq_logy_by_n_large_n`, `Papers.arxiv_2306_11331.eq_logy_by_n`,
  `Papers.arxiv_2306_11331.eq_coeff_by_n_large_n`, `Papers.arxiv_2306_11331.eq_coeff_by_n`:
  effective large-$n$ ($n \ge N$) and full ($n \ge 3$) forms of `\eqref{eq: logy-by-n}` and
  `\eqref{eq: coeff-by-n}`, establishing $\log |y| < c_4 (\log n)^4 (\log \log n)^2$ and
  $\max(|a|, |b|) < c_5 (\log n)^3 (\log \log n)^2$.

## Source correspondence

* Section 4, Lemma 7: `lem_logy_ub_large_n`, `lem_logy_ub`.
* Section 4, Lemma 8: `lambdaprime_ne_zero`, `lem_nonzero_LF`.
* Section 4, Lemma 9: `lambdaprime_int_coords`,
  `lem_tau_bound_large_n`, `lem_tau_bound`.
* Section 4: `eq_logy_by_n_large_n`,
  `eq_logy_by_n`, `eq_coeff_by_n_large_n`, `eq_coeff_by_n`.

## Formalization notes

The Baker–Wüstholz estimates use the standard $1 / D$ modified-height floor from `prop_baWh`.
The explicit-threshold bounds `lem_nonzero_LF` and `*_large_n` track the effective threshold
$n \ge N(\varepsilon)$ inherited from `lem_alphadiff_of_lt_eps` and `lem_alphamax_of_lt_eps`,
while the full statements `lem_logy_ub`, `lem_tau_bound`, `eq_logy_by_n`, and `eq_coeff_by_n`
cover all $n \ge 3$ by combining the large-$n$ bounds with finiteness for $3 \le n < N$ via
`exists_bound_of_lt_threshold`. In the proof of Lemma 7 (`\eqref{eq: heightbound}`), the
formalization uses the exact Mahler-measure bound
$h(\lambda_0) = \frac{1}{3} \log(\lambda_0 + 1) < \log n$ from
`PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₀_lt` (without an auxiliary $\log(n + 2)$
term), and in Lemma 8 `lambdaprime_ne_zero` establishes $\Lambda' \ne 0$ directly.
-/

public section

namespace Papers.arxiv_2306_11331

/-! ### 1. Cyclic Exponent Algebra and Elementary Helpers -/

private def exp₀ (a b : ℤ) : Fin 3 → ℤ
  | 0 => a
  | 1 => -a + b
  | 2 => -b

private def exp₂ (a b : ℤ) : Fin 3 → ℤ
  | 0 => b
  | 1 => -a
  | 2 => a - b

private lemma root₀_ne_zero_lf {n : ℤ} (hn : 2 ≤ n) : root₀ n ≠ 0 :=
  (root₀_pos hn).ne'

private lemma root₂_ne_zero_lf {n : ℤ} (hn : 2 ≤ n) : root₂ n ≠ 0 :=
  ((root₂_lt_neg_one hn).trans (by norm_num)).ne

private lemma log_abs_root₂_pos_lf {n : ℤ} (hn : 2 ≤ n) : 0 < Real.log |root₂ n| := by
  have hlt := root₂_lt_neg_one hn
  exact Real.log_pos (by rw [abs_of_neg (by linarith)]; linarith)

private lemma log_gt_three_and_log_log_gt_one {n : ℤ} (hn : 21 ≤ n) :
    (3 : ℝ) < Real.log (n : ℝ) ∧ (1 : ℝ) < Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn21 : (21 : ℝ) ≤ n := by exact_mod_cast hn
  have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he3_lt : Real.exp 3 < (n : ℝ) := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hsq : Real.exp 1 ^ 2 < (272 / 100 : ℝ) ^ 2 := by nlinarith
    have hcub : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 := by nlinarith
    linarith [show (272 / 100 : ℝ) ^ 3 < 21 by norm_num]
  have hlog3 : (3 : ℝ) < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr he3_lt
  exact ⟨hlog3, (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)⟩

private lemma one_lt_log_of_three_le_nat {m : ℕ} (hm : 3 ≤ m) :
    (1 : ℝ) < Real.log (m : ℝ) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

private lemma one_twentieth_lt_log_log_three : (1 / 20 : ℝ) < Real.log (Real.log (3 : ℝ)) := by
  have hexp_1_16 : Real.exp (1 / 16 : ℝ) ≤ 1091 / 1024 := by
    have hb := Real.exp_bound (x := (1 / 16 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    rw [show |(1 / 16 : ℝ)| = 1 / 16 by norm_num] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    linarith only [hle]
  have hexp_add_lt : Real.exp (1 + 1 / 16 : ℝ) < 3 := by
    rw [Real.exp_add]
    have h1 : Real.exp (1 : ℝ) < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    nlinarith only [h1, hexp_1_16, Real.exp_pos (1 / 16 : ℝ)]
  have hlog3_gt : (1 + 1 / 16 : ℝ) < Real.log (3 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_add_lt
  have hexp_1_20 : Real.exp (1 / 20 : ℝ) ≤ 1683 / 1600 := by
    have hb := Real.exp_bound (x := (1 / 20 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    rw [show |(1 / 20 : ℝ)| = 1 / 20 by norm_num] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    linarith only [hle]
  have hexp_20_lt : Real.exp (1 / 20 : ℝ) < Real.log (3 : ℝ) := by
    linarith only [hexp_1_20, hlog3_gt]
  exact (Real.lt_log_iff_exp_lt (by linarith only [hlog3_gt])).mpr hexp_20_lt

private lemma one_lt_log_and_one_twentieth_lt_log_log {n : ℤ} (hn : 3 ≤ n) :
    (1 : ℝ) < Real.log (n : ℝ) ∧ (1 / 20 : ℝ) < Real.log (Real.log (n : ℝ)) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_le : Real.log (3 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn3
  have hlog3_pos : (0 : ℝ) < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have h3 : (1 : ℝ) < Real.log (3 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
    linarith only [h3, hlog_le]
  have hll_le : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlog3_pos hlog_le
  exact ⟨hlog1, one_twentieth_lt_log_log_three.trans_le hll_le⟩

private lemma lt_two_mul_log_of_lt_mul_log {L P Q : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hQ : 0 < Q) (h : L < P * Real.log (Q * L)) :
    L < 2 * P * Real.log (2 * P * Q) := by
  have h1 : Q * L = (L / (2 * P)) * (2 * P * Q) := by field_simp
  have hlog : Real.log (Q * L) ≤ L / (2 * P) - 1 + Real.log (2 * P * Q) := by
    rw [h1, Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < L / (2 * P) by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hlog hP.le
  have hcancel : P * (L / (2 * P) - 1 + Real.log (2 * P * Q)) =
      L / 2 - P + P * Real.log (2 * P * Q) := by field_simp
  linarith

private lemma exists_min_fin3 (f : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ f j ≤ f k ∧ f j ≤ f l := by
  by_cases h01 : f 0 ≤ f 1
  · by_cases h02 : f 0 ≤ f 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h02⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by linarith, by linarith⟩
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by linarith, h12⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by linarith, by linarith⟩

private lemma alpha_eq_root_zpow {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) (i : Fin 3) :
    alpha n s t i = root₀ n ^ exp₀ (s - t) (-t) i * root₂ n ^ exp₂ (s - t) (-t) i := by
  have hr0 := root₀_ne_zero_lf hn
  have hr2 := root₂_ne_zero_lf hn
  have hr1 : root₁ n = (root₀ n)⁻¹ * (root₂ n)⁻¹ := by
    have hprod := root_prod_eq_one hn
    field_simp; linarith
  fin_cases i
  · change alpha n s t 0 = root₀ n ^ (s - t) * root₂ n ^ (-t)
    rw [alpha_zero, hr1, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
      ← mul_assoc, ← zpow_add₀ hr0, sub_eq_add_neg]
  · change alpha n s t 1 = root₀ n ^ (-(s - t) + -t) * root₂ n ^ (-(s - t))
    rw [alpha_one, hr1, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
      mul_assoc, ← zpow_add₀ hr2]
    congr 2 <;> ring
  · change alpha n s t 2 = root₀ n ^ (-(-t)) * root₂ n ^ ((s - t) - -t)
    rw [alpha_two, mul_comm]; congr 2 <;> ring

private lemma log_abs_alpha_eq_exp {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) (i : Fin 3) :
    Real.log |alpha n s t i| =
      (exp₀ (s - t) (-t) i : ℝ) * Real.log (root₀ n) +
        (exp₂ (s - t) (-t) i : ℝ) * Real.log |root₂ n| := by
  have hr0_pos := root₀_pos hn
  have hr2_ne := root₂_ne_zero_lf hn
  rw [alpha_eq_root_zpow hn s t i, abs_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos,
    Real.log_mul (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ (abs_ne_zero.mpr hr2_ne)),
    Real.log_zpow, Real.log_zpow]

private lemma beta_eq_root_zpow {n s t x y : ℤ} {ε₀ a b : ℤ}
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b)
    (hβ₁ : beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a))
    (hβ₂ : beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b)) (i : Fin 3) :
    beta n s t x y i = (ε₀ : ℝ) * root₀ n ^ exp₀ a b i * root₂ n ^ exp₂ a b i := by
  fin_cases i
  · exact hβ₀
  · exact hβ₁
  · exact hβ₂

private lemma beta_ne_zero_of_zpow {n : ℤ} (hn : 2 ≤ n) {s t x y ε₀ a b : ℤ}
    (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b)
    (hβ₁ : beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a))
    (hβ₂ : beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b)) (i : Fin 3) :
    beta n s t x y i ≠ 0 := by
  have hε_ne : (ε₀ : ℝ) ≠ 0 := by rcases hε₀ with rfl | rfl <;> norm_num
  rw [beta_eq_root_zpow hβ₀ hβ₁ hβ₂ i]
  exact mul_ne_zero (mul_ne_zero hε_ne (zpow_ne_zero _ (root₀_ne_zero_lf hn)))
    (zpow_ne_zero _ (root₂_ne_zero_lf hn))

private lemma log_abs_beta_eq_exp {n : ℤ} (hn : 2 ≤ n) {s t x y ε₀ a b : ℤ}
    (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b)
    (hβ₁ : beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a))
    (hβ₂ : beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b)) (i : Fin 3) :
    Real.log |beta n s t x y i| =
      (exp₀ a b i : ℝ) * Real.log (root₀ n) + (exp₂ a b i : ℝ) * Real.log |root₂ n| := by
  have hr0_pos := root₀_pos hn
  have hr2_ne := root₂_ne_zero_lf hn
  have hε_abs : |(ε₀ : ℝ)| = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
  rw [beta_eq_root_zpow hβ₀ hβ₁ hβ₂ i, abs_mul, abs_mul, hε_abs, one_mul, abs_zpow, abs_zpow,
    abs_of_pos hr0_pos,
    Real.log_mul (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ (abs_ne_zero.mpr hr2_ne)),
    Real.log_zpow, Real.log_zpow]

private lemma exp_diff_eq_zero_imp {a b : ℤ} {k l : Fin 3} (hkl : k ≠ l)
    (h0 : exp₀ a b l - exp₀ a b k = 0) (h2 : exp₂ a b l - exp₂ a b k = 0) :
    a = 0 ∧ b = 0 := by
  fin_cases k <;> fin_cases l <;>
    dsimp only [exp₀, exp₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkl h0 h2 ⊢
  all_goals first | exact (hkl rfl).elim | omega

private lemma exp_case_jl_eq {a b a₀ b₀ : ℤ} {j k l : Fin 3}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h0 : exp₀ a b l - exp₀ a b k + exp₀ a₀ b₀ j - exp₀ a₀ b₀ l = 0)
    (h2 : exp₂ a b l - exp₂ a b k + exp₂ a₀ b₀ j - exp₂ a₀ b₀ l = 0) :
    exp₀ a b j = -exp₀ a₀ b₀ k ∧ exp₂ a b j = -exp₂ a₀ b₀ k ∧
      exp₀ a b k = -exp₀ a₀ b₀ l ∧ exp₂ a b k = -exp₂ a₀ b₀ l := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    dsimp only [exp₀, exp₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hjk hjl hkl h0 h2 ⊢
  all_goals first
    | exact (hjk rfl).elim
    | exact (hjl rfl).elim
    | exact (hkl rfl).elim
    | omega

private lemma exp_diff_abs_le (a b : ℤ) {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    |((exp₀ a b l - exp₀ a b k : ℤ) : ℝ)| ≤ 3 * max |(a : ℝ)| |(b : ℝ)| ∧
      |((exp₂ a b l - exp₂ a b k : ℤ) : ℝ)| ≤ 3 * max |(a : ℝ)| |(b : ℝ)| := by
  set M : ℝ := max |(a : ℝ)| |(b : ℝ)|
  have ha := abs_le.mp (show |(a : ℝ)| ≤ M from le_max_left _ _)
  have hb := abs_le.mp (show |(b : ℝ)| ≤ M from le_max_right _ _)
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    dsimp only [exp₀, exp₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hjk hjl hkl ⊢
  all_goals first
    | exact (hjk rfl).elim
    | exact (hjl rfl).elim
    | exact (hkl rfl).elim
    | (push_cast; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩)

private lemma exp_alpha_diff_abs_le (s t : ℤ) (u v : Fin 3) :
    |((exp₀ (s - t) (-t) u - exp₀ (s - t) (-t) v : ℤ) : ℝ)| ≤ 3 * (tau s t : ℝ) ∧
      |((exp₂ (s - t) (-t) u - exp₂ (s - t) (-t) v : ℤ) : ℝ)| ≤ 3 * (tau s t : ℝ) := by
  have hτ : (tau s t : ℝ) = max |(s : ℝ)| |(t : ℝ)| := cast_tau_eq_max s t
  have hs := abs_le.mp (show |(s : ℝ)| ≤ (tau s t : ℝ) from hτ ▸ le_max_left _ _)
  have ht := abs_le.mp (show |(t : ℝ)| ≤ (tau s t : ℝ) from hτ ▸ le_max_right _ _)
  have hτ_nn : (0 : ℝ) ≤ (tau s t : ℝ) := Nat.cast_nonneg _
  fin_cases u <;> fin_cases v <;>
    dsimp only [exp₀, exp₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    push_cast <;> exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### 2. Nonvanishing and Integer Coordinates of the Simplified Siegel Linear Form -/

/-- Unconditional nonvanishing of the simplified Siegel linear form
`log |β_l / β_k| + log |α_(maxIdx j k) / α_(maxIdx j l)|` for `n ≥ 2` and `|y| ≥ 2`. -/
theorem lambdaprime_ne_zero {n : ℤ} (hn : 2 ≤ n) {s t x y : ℤ}
    (hst : s ≠ 0 ∨ t ≠ 0) (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hmink : |beta n s t x y j| ≤ |beta n s t x y k|)
    (hminl : |beta n s t x y j| ≤ |beta n s t x y l|) :
    Real.log |beta n s t x y l / beta n s t x y k| +
        Real.log |alpha n s t (maxIdx n s t j k) / alpha n s t (maxIdx n s t j l)| ≠ 0 := by
  intro hzero
  obtain ⟨ε₀, a, b, hε₀, hβ₀, hβ₁, hβ₂⟩ := beta_unit_zpow hn hF
  set a₀ : ℤ := s - t
  set b₀ : ℤ := -t
  set u : Fin 3 := maxIdx n s t j k
  set v : Fin 3 := maxIdx n s t j l
  have hβ_ne : ∀ i : Fin 3, beta n s t x y i ≠ 0 := beta_ne_zero n s t x y hF
  have hα_ne : ∀ i : Fin 3, alpha n s t i ≠ 0 := alpha_ne_zero hn s t
  have hlin_zero :
      ((exp₀ a b l - exp₀ a b k + exp₀ a₀ b₀ u - exp₀ a₀ b₀ v : ℤ) : ℝ) *
          Real.log (PaperLib.NumberField.simplestCubicRoot₀ n) +
        ((exp₂ a b l - exp₂ a b k + exp₂ a₀ b₀ u - exp₂ a₀ b₀ v : ℤ) : ℝ) *
          Real.log |PaperLib.NumberField.simplestCubicRoot₂ n| = 0 := by
    rw [abs_div, abs_div,
      Real.log_div (abs_ne_zero.mpr (hβ_ne l)) (abs_ne_zero.mpr (hβ_ne k)),
      Real.log_div (abs_ne_zero.mpr (hα_ne u)) (abs_ne_zero.mpr (hα_ne v)),
      log_abs_beta_eq_exp hn hε₀ hβ₀ hβ₁ hβ₂ l,
      log_abs_beta_eq_exp hn hε₀ hβ₀ hβ₁ hβ₂ k,
      log_abs_alpha_eq_exp hn s t u, log_abs_alpha_eq_exp hn s t v,
      root₀_def, root₂_def] at hzero
    push_cast; linarith
  obtain ⟨h0, h2⟩ := log_simplestCubicRoot_int_linearIndependent hn hlin_zero
  have hα_inj := alpha_injective hn hst
  have hα01 : alpha n s t 1 - alpha n s t 0 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (hα_inj h)
  have hcontra_jl : ∀ {p q : Fin 3}, j ≠ p → j ≠ q → p ≠ q →
      |beta n s t x y j| ≤ |beta n s t x y p| →
      |alpha n s t p| < |alpha n s t j| → |alpha n s t j| < |alpha n s t q| →
      exp₀ a b q - exp₀ a b p + exp₀ a₀ b₀ j - exp₀ a₀ b₀ q = 0 →
      exp₂ a b q - exp₂ a b p + exp₂ a₀ b₀ j - exp₂ a₀ b₀ q = 0 → False :=
    fun {p q} hjp hjq hpq hminp hlt1 hlt2 he0 he2 ↦ by
      obtain ⟨h0j, h2j, h0p, h2p⟩ := exp_case_jl_eq hjp hjq hpq he0 he2
      have hlogj : Real.log |beta n s t x y j| = -Real.log |alpha n s t p| := by
        rw [log_abs_beta_eq_exp hn hε₀ hβ₀ hβ₁ hβ₂ j, log_abs_alpha_eq_exp hn s t p, h0j, h2j]
        push_cast; ring
      have hlogp : Real.log |beta n s t x y p| = -Real.log |alpha n s t q| := by
        rw [log_abs_beta_eq_exp hn hε₀ hβ₀ hβ₁ hβ₂ p, log_abs_alpha_eq_exp hn s t q, h0p, h2p]
        push_cast; ring
      have hlog_α := Real.log_lt_log (abs_pos.mpr (hα_ne p)) (hlt1.trans hlt2)
      have hlog_β := Real.log_le_log (abs_pos.mpr (hβ_ne j)) hminp
      linarith
  have hlt_of_left : ∀ {m : Fin 3}, j ≠ m → maxIdx n s t j m = j →
      |alpha n s t m| < |alpha n s t j| := fun {m} hjm hmax ↦ by
    rcases lt_or_gt_of_ne (alpha_abs_ne hn hst hjm) with hlt | hgt
    · exfalso
      have : maxIdx n s t j m = m := by rw [maxIdx_def]; exact ite_eq_left_iff.mpr (by tauto)
      exact hjm (hmax.symm.trans this)
    · exact hgt
  have hlt_of_right : ∀ {m : Fin 3}, j ≠ m → maxIdx n s t j m = m →
      |alpha n s t j| < |alpha n s t m| := fun {m} hjm hmax ↦ by
    rcases lt_or_gt_of_ne (alpha_abs_ne hn hst hjm) with hlt | hgt
    · exact hlt
    · exfalso
      have : maxIdx n s t j m = j := by
        rw [maxIdx_def]; exact ite_eq_right_iff.mpr fun h ↦ (h.not_ge hgt.le).elim
      exact hjm (this.symm.trans hmax)
  rcases maxIdx_eq_left_or_right n s t j k with hu | hu <;>
    rcases maxIdx_eq_left_or_right n s t j l with hv | hv
  · dsimp only [u, v] at h0 h2; rw [hu, hv] at h0 h2
    obtain ⟨rfl, rfl⟩ := exp_diff_eq_zero_imp (a := a) (b := b) hkl (by omega) (by omega)
    have hβ_eq : beta n s t x y 0 = beta n s t x y 1 := by rw [hβ₀, hβ₁]; simp
    have hmul0 : (alpha n s t 1 - alpha n s t 0) * (y : ℝ) = 0 := by
      rw [beta_def, beta_def] at hβ_eq; linarith
    have hy0 : (y : ℝ) = 0 := (mul_eq_zero.mp hmul0).resolve_left hα01
    have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    rw [hy0, abs_zero] at hy_abs; linarith
  · dsimp only [u, v] at h0 h2; rw [hu, hv] at h0 h2
    exact hcontra_jl hjk hjl hkl hmink (hlt_of_left hjk hu) (hlt_of_right hjl hv) h0 h2
  · dsimp only [u, v] at h0 h2; rw [hu, hv] at h0 h2
    exact hcontra_jl hjl hjk hkl.symm hminl (hlt_of_left hjl hv) (hlt_of_right hjk hu)
      (by omega) (by omega)
  · dsimp only [u, v] at h0 h2; rw [hu, hv] at h0 h2
    have h0' : exp₀ (a - a₀) (b - b₀) l - exp₀ (a - a₀) (b - b₀) k = 0 := by
      fin_cases k <;> fin_cases l <;>
        dsimp only [exp₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 ⊢ <;> omega
    have h2' : exp₂ (a - a₀) (b - b₀) l - exp₂ (a - a₀) (b - b₀) k = 0 := by
      fin_cases k <;> fin_cases l <;>
        dsimp only [exp₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h2 ⊢ <;> omega
    obtain ⟨ha_eq, hb_eq⟩ := exp_diff_eq_zero_imp hkl h0' h2'
    have ha : a = a₀ := sub_eq_zero.mp ha_eq
    have hb : b = b₀ := sub_eq_zero.mp hb_eq
    have h0_eq : beta n s t x y 0 = (ε₀ : ℝ) * alpha n s t 0 := by
      rw [hβ₀, ha, hb, alpha_eq_root_zpow hn s t 0]; dsimp only [exp₀, exp₂, a₀, b₀]; ring
    have h1_eq : beta n s t x y 1 = (ε₀ : ℝ) * alpha n s t 1 := by
      rw [hβ₁, ha, hb, alpha_eq_root_zpow hn s t 1]; dsimp only [exp₀, exp₂, a₀, b₀]; ring
    have hmul0 : (alpha n s t 1 - alpha n s t 0) * ((y : ℝ) + (ε₀ : ℝ)) = 0 := by
      rw [beta_def] at h0_eq h1_eq; linarith
    have hyε : (y : ℝ) = -(ε₀ : ℝ) := by
      have := (mul_eq_zero.mp hmul0).resolve_left hα01; linarith
    have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    rw [hyε, abs_neg] at hy_abs
    rcases hε₀ with rfl | rfl <;> norm_num at hy_abs

/-- Representation of the simplified Siegel linear form
`log |β_l / β_k| + log |α_(maxIdx j k) / α_(maxIdx j l)|` as an integer combination
`A * log (root₀ n) + B * log |root₂ n|` with `max |A| |B| ≤ 3 * max |a| |b| + 3 * τ`. -/
theorem lambdaprime_int_coords {n : ℤ} (hn : 2 ≤ n) {s t x y : ℤ}
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {ε₀ a b : ℤ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b)
    (hβ₁ : beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a))
    (hβ₂ : beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b)) :
    ∃ A B : ℤ,
      Real.log |beta n s t x y l / beta n s t x y k| +
          Real.log |alpha n s t (maxIdx n s t j k) / alpha n s t (maxIdx n s t j l)| =
        (A : ℝ) * Real.log (root₀ n) + (B : ℝ) * Real.log |root₂ n| ∧
      max |(A : ℝ)| |(B : ℝ)| ≤ 3 * max |(a : ℝ)| |(b : ℝ)| + 3 * (tau s t : ℝ) := by
  set u : Fin 3 := maxIdx n s t j k
  set v : Fin 3 := maxIdx n s t j l
  refine ⟨(exp₀ a b l - exp₀ a b k) + (exp₀ (s - t) (-t) u - exp₀ (s - t) (-t) v),
    (exp₂ a b l - exp₂ a b k) + (exp₂ (s - t) (-t) u - exp₂ (s - t) (-t) v), ?_, ?_⟩
  · have hβ_ne := beta_ne_zero_of_zpow hn hε₀ hβ₀ hβ₁ hβ₂
    have hα_ne := alpha_ne_zero hn s t
    rw [abs_div, abs_div,
      Real.log_div (abs_ne_zero.mpr (hβ_ne l)) (abs_ne_zero.mpr (hβ_ne k)),
      Real.log_div (abs_ne_zero.mpr (hα_ne u)) (abs_ne_zero.mpr (hα_ne v)),
      log_abs_beta_eq_exp hn hε₀ hβ₀ hβ₁ hβ₂ l,
      log_abs_beta_eq_exp hn hε₀ hβ₀ hβ₁ hβ₂ k,
      log_abs_alpha_eq_exp hn s t u, log_abs_alpha_eq_exp hn s t v]
    push_cast; ring
  · obtain ⟨hβ0, hβ2⟩ := exp_diff_abs_le a b hjk hjl hkl
    obtain ⟨hα0, hα2⟩ := exp_alpha_diff_abs_le s t u v
    refine max_le ?_ ?_
    · rw [Int.cast_add]; exact (abs_add_le _ _).trans (add_le_add hβ0 hα0)
    · rw [Int.cast_add]; exact (abs_add_le _ _).trans (add_le_add hβ2 hα2)

private lemma indicator_diff_sum (f : Fin 3 → ℝ) (u v : Fin 3) :
    (((if u = 0 then (1 : ℤ) else 0) - (if v = 0 then 1 else 0) : ℤ) : ℝ) * f 0 +
      (((if u = 1 then (1 : ℤ) else 0) - (if v = 1 then 1 else 0) : ℤ) : ℝ) * f 1 +
      (((if u = 2 then (1 : ℤ) else 0) - (if v = 2 then 1 else 0) : ℤ) : ℝ) * f 2 =
      f u - f v := by
  fin_cases u <;> fin_cases v <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> norm_num <;> ring

/-- Existence of a nonvanishing linear form in logarithms of `|β_k|, |β_l|, |α₀|, |α₁|, |α₂|, 2`
with coefficients in `{-1, 0, 1}` bounded above by `1 / n ^ ((c₁ / 2) * τ)`. -/
theorem lem_nonzero_LF {ε c₁ : ℝ} (hε : 0 < ε) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < ε) :
    ∃ N : ℤ, 3 ≤ N ∧ ∀ {n s t x y : ℤ}, N ≤ n → MainCondition ε s t →
      |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {j k l : Fin 3}, j ≠ k → j ≠ l → k ≠ l →
        |beta n s t x y j| ≤ |beta n s t x y k| →
        |beta n s t x y j| ≤ |beta n s t x y l| →
        ∃ (cβk cβl cα₀ cα₁ cα₂ c₂ : ℤ),
          (cβk = -1 ∨ cβk = 0 ∨ cβk = 1) ∧
          (cβl = -1 ∨ cβl = 0 ∨ cβl = 1) ∧
          (cα₀ = -1 ∨ cα₀ = 0 ∨ cα₀ = 1) ∧
          (cα₁ = -1 ∨ cα₁ = 0 ∨ cα₁ = 1) ∧
          (cα₂ = -1 ∨ cα₂ = 0 ∨ cα₂ = 1) ∧
          (c₂ = -1 ∨ c₂ = 0 ∨ c₂ = 1) ∧
          0 < |((cβk : ℝ) * Real.log |beta n s t x y k| +
              (cβl : ℝ) * Real.log |beta n s t x y l| +
              (cα₀ : ℝ) * Real.log |alpha n s t 0| +
              (cα₁ : ℝ) * Real.log |alpha n s t 1| +
              (cα₂ : ℝ) * Real.log |alpha n s t 2| +
              (c₂ : ℝ) * Real.log 2)| ∧
          |((cβk : ℝ) * Real.log |beta n s t x y k| +
              (cβl : ℝ) * Real.log |beta n s t x y l| +
              (cα₀ : ℝ) * Real.log |alpha n s t 0| +
              (cα₁ : ℝ) * Real.log |alpha n s t 1| +
              (cα₂ : ℝ) * Real.log |alpha n s t 2| +
              (c₂ : ℝ) * Real.log 2)| <
            1 / (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) := by
  obtain ⟨N, hN, hΛ'⟩ := eq_lambdaprime hε hc₁_pos hc₁_lt
  refine ⟨N, hN, fun {n s t x y} hn hcond hF hy {j k l} hjk hjl hkl hmink hminl ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hst : s ≠ 0 ∨ t ≠ 0 := by
    have hτ := three_le_tau_of_mainCondition hε hcond; rw [tau_def] at hτ; omega
  set u : Fin 3 := maxIdx n s t j k
  set v : Fin 3 := maxIdx n s t j l
  let d : Fin 3 → ℤ := fun i ↦ (if u = i then 1 else 0) - (if v = i then 1 else 0)
  have hd_mem : ∀ i : Fin 3, d i = -1 ∨ d i = 0 ∨ d i = 1 := fun i ↦ by
    dsimp only [d]; split_ifs <;> omega
  have hβ_ne := beta_ne_zero n s t x y hF
  have hα_ne := alpha_ne_zero hn2 s t
  have hform_eq : ((-1 : ℤ) : ℝ) * Real.log |beta n s t x y k| +
      ((1 : ℤ) : ℝ) * Real.log |beta n s t x y l| +
      (d 0 : ℝ) * Real.log |alpha n s t 0| +
      (d 1 : ℝ) * Real.log |alpha n s t 1| +
      (d 2 : ℝ) * Real.log |alpha n s t 2| +
      ((0 : ℤ) : ℝ) * Real.log 2 =
      Real.log |beta n s t x y l / beta n s t x y k| +
        Real.log |alpha n s t u / alpha n s t v| := by
    rw [abs_div, abs_div,
      Real.log_div (abs_ne_zero.mpr (hβ_ne l)) (abs_ne_zero.mpr (hβ_ne k)),
      Real.log_div (abs_ne_zero.mpr (hα_ne u)) (abs_ne_zero.mpr (hα_ne v))]
    have hsum := indicator_diff_sum (fun i ↦ Real.log |alpha n s t i|) u v
    dsimp only [d] at hsum ⊢
    rw [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_one_mul, one_mul, zero_mul, add_zero]
    linarith only [hsum]
  refine ⟨-1, 1, d 0, d 1, d 2, 0, Or.inl rfl, Or.inr (Or.inr rfl), hd_mem 0, hd_mem 1,
    hd_mem 2, Or.inr (Or.inl rfl), ?_, ?_⟩
  · rw [hform_eq]; exact abs_pos.mpr (lambdaprime_ne_zero hn2 hst hF hy hjk hjl hkl hmink hminl)
  · rw [hform_eq]; exact hΛ' hn hcond hF hy hjk hjl hkl hmink hminl

/-! ### 3. Heights in `SimplestCubicField n` and Baker–Wüstholz Drivers -/

private lemma absLogHeight₁_neg_nf {K : Type*} [Field K] [NumberField K] (x : K) :
    NumberField.absLogHeight₁ (-x) = NumberField.absLogHeight₁ x := by
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div, Height.logHeight₁_neg]

private lemma absLogHeight₁_mul_le_nf {K : Type*} [Field K] [NumberField K] (x y : K) :
    NumberField.absLogHeight₁ (x * y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma absLogHeight₁_sub_le_nf {K : Type*} [Field K] [NumberField K] (x y : K) :
    NumberField.absLogHeight₁ (x - y) ≤
      Real.log 2 + NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [sub_eq_add_neg, NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div]
  have hadd := Height.logHeight₁_add_le x (-y)
  rw [Height.logHeight₁_neg, NumberField.totalWeight_eq_finrank] at hadd
  have hdiv := div_le_div_of_nonneg_right hadd hd.le
  have hrhs : ((Module.finrank ℚ K : ℝ) * Real.log 2 +
        Height.logHeight₁ x + Height.logHeight₁ y) / (Module.finrank ℚ K : ℝ) =
      Real.log 2 + Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) +
        Height.logHeight₁ y / (Module.finrank ℚ K : ℝ) := by field_simp
  linarith

private lemma absLogHeight₁_zpow {F : Type*} [Field F] [CharZero F] (x : F) (z : ℤ) :
    NumberField.absLogHeight₁ (x ^ z) = (z.natAbs : ℝ) * NumberField.absLogHeight₁ x := by
  rcases z with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, NumberField.absLogHeight₁_pow, Int.natAbs_natCast]
  · rw [zpow_negSucc, NumberField.absLogHeight₁_inv, NumberField.absLogHeight₁_pow,
      Int.natAbs_negSucc]

private noncomputable def scEmb (n : ℤ) : SimplestCubicField n →+* ℝ :=
  (IntermediateField.adjoin ℚ
    ({PaperLib.NumberField.simplestCubicRoot₀ n} : Set ℝ)).val.toRingHom

private noncomputable def r0K (n : ℤ) : SimplestCubicField n :=
  ⟨root₀ n, by rw [root₀_def]; exact IntermediateField.mem_adjoin_simple_self ℚ _⟩

private noncomputable def r1K (n : ℤ) : SimplestCubicField n :=
  ⟨root₁ n, by
    rw [root₁_def, PaperLib.NumberField.simplestCubicRoot₁_def]
    exact div_mem (neg_mem (one_mem _))
      (add_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (one_mem _))⟩

private noncomputable def r2K (n : ℤ) : SimplestCubicField n :=
  ⟨root₂ n, by
    rw [root₂_def, PaperLib.NumberField.simplestCubicRoot₂_def]
    exact div_mem (neg_mem (add_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (one_mem _)))
      (IntermediateField.mem_adjoin_simple_self ℚ _)⟩

private noncomputable def alphaK (n s t : ℤ) : Fin 3 → SimplestCubicField n
  | 0 => r0K n ^ s * r1K n ^ t
  | 1 => r1K n ^ s * r2K n ^ t
  | 2 => r2K n ^ s * r0K n ^ t

private lemma scEmb_alphaK (n s t : ℤ) (i : Fin 3) :
    scEmb n (alphaK n s t i) = alpha n s t i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, alphaK,
      alpha_zero, alpha_one, alpha_two, map_mul, map_zpow₀] <;> rfl

private lemma absLogHeight₁_rK_lt {n : ℤ} (hn : 2 ≤ n) :
    NumberField.absLogHeight₁ (r0K n) < Real.log (n : ℝ) ∧
      NumberField.absLogHeight₁ (r1K n) < Real.log (n : ℝ) ∧
      NumberField.absLogHeight₁ (r2K n) < Real.log (n : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← NumberField.absLogHeight₁_map (scEmb n)]
    change NumberField.absLogHeight₁ (root₀ n) < _
    rw [root₀_def]; exact PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₀_lt hn
  · rw [← NumberField.absLogHeight₁_map (scEmb n)]
    change NumberField.absLogHeight₁ (root₁ n) < _
    rw [root₁_def]; exact PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₁_lt hn
  · rw [← NumberField.absLogHeight₁_map (scEmb n)]
    change NumberField.absLogHeight₁ (root₂ n) < _
    rw [root₂_def]; exact PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₂_lt hn

private lemma absLogHeight₁_alphaK_le {n : ℤ} (hn : 3 ≤ n) (s t : ℤ) (i : Fin 3) :
    NumberField.absLogHeight₁ (alphaK n s t i) ≤ 2 * (tau s t : ℝ) * Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have : FiniteDimensional ℚ (SimplestCubicField n) :=
    Module.finite_of_finrank_pos (by rw [simplestCubicField_finrank hn2]; omega)
  have : NumberField (SimplestCubicField n) := {}
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨h0, h1, h2⟩ := absLogHeight₁_rK_lt hn2
  have hs_le : (s.natAbs : ℝ) ≤ (tau s t : ℝ) := by
    rw [tau_def]; exact_mod_cast le_max_left s.natAbs t.natAbs
  have ht_le : (t.natAbs : ℝ) ≤ (tau s t : ℝ) := by
    rw [tau_def]; exact_mod_cast le_max_right s.natAbs t.natAbs
  have hstep : ∀ {u v : SimplestCubicField n},
      NumberField.absLogHeight₁ u < Real.log (n : ℝ) →
      NumberField.absLogHeight₁ v < Real.log (n : ℝ) →
      NumberField.absLogHeight₁ (u ^ s * v ^ t) ≤ 2 * (tau s t : ℝ) * Real.log (n : ℝ) :=
    fun {u v} hu hv ↦ by
      have hmul := absLogHeight₁_mul_le_nf (u ^ s) (v ^ t)
      rw [absLogHeight₁_zpow, absLogHeight₁_zpow] at hmul
      have h1' : (s.natAbs : ℝ) * NumberField.absLogHeight₁ u ≤ (tau s t : ℝ) * Real.log (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hs_le hlogn_pos.le)
      have h2' : (t.natAbs : ℝ) * NumberField.absLogHeight₁ v ≤ (tau s t : ℝ) * Real.log (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hv.le (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right ht_le hlogn_pos.le)
      linarith
  fin_cases i
  · exact hstep h0 h1
  · exact hstep h1 h2
  · exact hstep h2 h0

private lemma modified_height_roots_le {n : ℤ} (hn : 3 ≤ n) :
    max (NumberField.absLogHeight₁ (r0K n))
      (max (|(Real.log (scEmb n (r0K n)))| /
        (Module.finrank ℚ (SimplestCubicField n) : ℝ))
        (1 / (Module.finrank ℚ (SimplestCubicField n) : ℝ))) ≤ Real.log (n : ℝ) ∧
    max (NumberField.absLogHeight₁ (-r2K n))
      (max (|(Real.log (scEmb n (-r2K n)))| /
        (Module.finrank ℚ (SimplestCubicField n) : ℝ))
        (1 / (Module.finrank ℚ (SimplestCubicField n) : ℝ))) ≤ Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have : FiniteDimensional ℚ (SimplestCubicField n) :=
    Module.finite_of_finrank_pos (by rw [simplestCubicField_finrank hn2]; omega)
  have : NumberField (SimplestCubicField n) := {}
  have hfin : (Module.finrank ℚ (SimplestCubicField n) : ℝ) = 3 := by
    exact_mod_cast simplestCubicField_finrank hn2
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_gt : (1 : ℝ) < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  obtain ⟨⟨hlog0_gt, hlog0_lt⟩, _, ⟨_, hlog2_lt⟩⟩ := cor_root_logs_repaired hn
  have hlog2_pos := log_abs_root₂_pos_lf hn2
  have hinv1 : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3
  have hinv2 : 1 / (n : ℝ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2n2 : 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
  obtain ⟨hr0_h, _, hr2_h⟩ := absLogHeight₁_rK_lt hn2
  have hsc0 : scEmb n (r0K n) = root₀ n := rfl
  have hsc2 : scEmb n (-r2K n) = |root₂ n| := by
    rw [map_neg]; change -root₂ n = |root₂ n|
    exact (abs_of_neg (by linarith [root₂_lt_neg_one hn2])).symm
  rw [hfin, hsc0, hsc2, absLogHeight₁_neg_nf]
  refine ⟨max_le hr0_h.le (max_le ?_ (by linarith)), max_le hr2_h.le (max_le ?_ (by linarith))⟩
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos hlog2_pos]; linarith

private lemma abs_log_alpha_le_three_tau_log {n : ℤ} (hn : 3 ≤ n) (s t : ℤ) (i : Fin 3) :
    |(Real.log |alpha n s t i|)| ≤ 3 * (tau s t : ℝ) * Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_gt : (1 : ℝ) < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  obtain ⟨⟨hlog0_gt, hlog0_lt⟩, _, ⟨_, hlog2_lt⟩⟩ := cor_root_logs_repaired hn
  have hlog0_pos : 0 < Real.log (root₀ n) := by linarith
  have hlog2_pos := log_abs_root₂_pos_lf hn2
  have hinv1 : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3
  have hinv2 : 1 / (n : ℝ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2n2 : 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
  have hτ_eq := cast_tau_eq_max s t
  have hs := abs_le.mp (show |(s : ℝ)| ≤ (tau s t : ℝ) from hτ_eq ▸ le_max_left _ _)
  have ht := abs_le.mp (show |(t : ℝ)| ≤ (tau s t : ℝ) from hτ_eq ▸ le_max_right _ _)
  have hτ_nn : (0 : ℝ) ≤ (tau s t : ℝ) := Nat.cast_nonneg _
  have hcore : ∀ {u v p q : ℝ}, |u| ≤ p * (tau s t : ℝ) → |v| ≤ q * (tau s t : ℝ) →
      p * Real.log (root₀ n) + q * Real.log |root₂ n| ≤ 3 * Real.log (n : ℝ) →
      |(u * Real.log (root₀ n) + v * Real.log |root₂ n|)| ≤
        3 * (tau s t : ℝ) * Real.log (n : ℝ) := fun {u v p q} hu hv hpq ↦ by
    calc |(u * Real.log (root₀ n) + v * Real.log |root₂ n|)|
        ≤ |u * Real.log (root₀ n)| + |(v * Real.log |root₂ n|)| := abs_add_le _ _
      _ = |u| * Real.log (root₀ n) + |v| * Real.log |root₂ n| := by
          rw [abs_mul, abs_mul, abs_of_pos hlog0_pos, abs_of_pos hlog2_pos]
      _ ≤ (tau s t : ℝ) * (p * Real.log (root₀ n) + q * Real.log |root₂ n|) := by
          nlinarith only [hu, hv, hlog0_pos, hlog2_pos]
      _ ≤ (tau s t : ℝ) * (3 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hpq hτ_nn
      _ = 3 * (tau s t : ℝ) * Real.log (n : ℝ) := by ring
  fin_cases i
  · change |(Real.log |alpha n s t 0|)| ≤ _
    rw [log_abs_alpha_zero hn2 s t, sub_eq_add_neg, ← neg_mul]
    exact hcore (p := 2) (q := 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
  · change |(Real.log |alpha n s t 1|)| ≤ _
    rw [log_abs_alpha_one hn2 s t]
    exact hcore (p := 1) (q := 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
  · change |(Real.log |alpha n s t 2|)| ≤ _
    rw [log_abs_alpha_two hn2 s t]
    exact hcore (p := 1) (q := 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)

private lemma baker_bound_three {n : ℤ} (hn : 3 ≤ n) {s t : ℤ} (hτ : 3 ≤ tau s t)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l)
    (hsepk : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t k| < |alpha n s t j - alpha n s t k|)
    (hsepl : (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t l| < |alpha n s t j - alpha n s t l|)
    (a' b' : ℤ) (B : ℝ) (hB3 : 3 ≤ B) (ha'B : |(a' : ℝ)| ≤ B) (hb'B : |(b' : ℝ)| ≤ B)
    (hΛ : (a' : ℝ) * Real.log (root₀ n) + (b' : ℝ) * Real.log |root₂ n| +
      Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)| ≠ 0) :
    -(NumberField.bakerWustholzConst 3 3 *
        (10 * (tau s t : ℝ) * Real.log (n : ℝ) ^ 3) * Real.log B) ≤
      Real.log |((a' : ℝ) * Real.log (root₀ n) + (b' : ℝ) * Real.log |root₂ n| +
        Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| := by
  have hn2 : 2 ≤ n := by omega
  have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ; omega
  have hτ3 : (3 : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast hτ
  have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hln1 : (1 : ℝ) < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog2_lt : Real.log 2 < Real.log (n : ℝ) :=
    Real.log_lt_log zero_lt_two (by exact_mod_cast (by omega : 2 < n))
  have hα_inj := alpha_injective hn2 hst
  have hjk_ne : alpha n s t j - alpha n s t k ≠ 0 := sub_ne_zero.mpr fun h ↦ hjk (hα_inj h)
  have hjl_ne : alpha n s t j - alpha n s t l ≠ 0 := sub_ne_zero.mpr fun h ↦ hjl (hα_inj h)
  have : FiniteDimensional ℚ (SimplestCubicField n) :=
    Module.finite_of_finrank_pos (by rw [simplestCubicField_finrank hn2]; omega)
  have : NumberField (SimplestCubicField n) := {}
  let qK : SimplestCubicField n :=
    (alphaK n s t j - alphaK n s t k) / (alphaK n s t j - alphaK n s t l)
  have hsc_qK : scEmb n qK =
      (alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l) := by
    dsimp only [qK]; rw [map_div₀, map_sub, map_sub, scEmb_alphaK, scEmb_alphaK, scEmb_alphaK]
  let γ₂ : SimplestCubicField n := if 0 < scEmb n qK then qK else -qK
  have hsc_γ₂ : scEmb n γ₂ =
      |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)| := by
    dsimp only [γ₂]; split_ifs with hpos
    · rw [← hsc_qK, abs_of_pos hpos]
    · rw [map_neg, ← hsc_qK, abs_of_nonpos (not_lt.mp hpos)]
  let γ : Fin 3 → SimplestCubicField n := ![r0K n, -r2K n, γ₂]
  let coeff : Fin 3 → ℤ := ![a', b', 1]
  have hsc2 : scEmb n (-r2K n) = |root₂ n| := by
    rw [map_neg]; change -root₂ n = |root₂ n|
    exact (abs_of_neg (by linarith [root₂_lt_neg_one hn2])).symm
  have hγ_pos : ∀ i : Fin 3, 0 < scEmb n (γ i) := by
    intro i; fin_cases i
    · exact root₀_pos hn2
    · change 0 < scEmb n (-r2K n); rw [hsc2]; exact abs_pos.mpr (root₂_ne_zero_lf hn2)
    · change 0 < scEmb n γ₂; rw [hsc_γ₂]; exact abs_pos.mpr (div_ne_zero hjk_ne hjl_ne)
  have hsum_eq : (∑ i : Fin 3, (coeff i : ℝ) * Real.log (scEmb n (γ i))) =
      (a' : ℝ) * Real.log (root₀ n) + (b' : ℝ) * Real.log |root₂ n| +
        Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)| := by
    rw [Fin.sum_univ_three]
    dsimp only [coeff, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change (a' : ℝ) * Real.log (root₀ n) + (b' : ℝ) * Real.log (scEmb n (-r2K n)) +
      ((1 : ℤ) : ℝ) * Real.log (scEmb n γ₂) = _
    rw [hsc2, hsc_γ₂]; norm_num
  have hB_le : max (3 : ℝ) ((Finset.univ.sup fun i ↦ (coeff i).natAbs : ℕ) : ℝ) ≤ B := by
    refine max_le hB3 ?_
    have hsup : (Finset.univ.sup fun i ↦ (coeff i).natAbs) ≤ max (max a'.natAbs b'.natAbs) 1 := by
      refine Finset.sup_le fun i _ ↦ ?_
      fin_cases i
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    have hsup_r : ((Finset.univ.sup fun i ↦ (coeff i).natAbs : ℕ) : ℝ) ≤
        max (max |(a' : ℝ)| |(b' : ℝ)|) 1 := by
      have h1 : ((Finset.univ.sup fun i ↦ (coeff i).natAbs : ℕ) : ℝ) ≤
          max (max (a'.natAbs : ℝ) (b'.natAbs : ℝ)) 1 := by exact_mod_cast hsup
      rwa [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h1
    exact hsup_r.trans (max_le (max_le ha'B hb'B) (by linarith))
  let h : Fin 3 → ℝ := ![Real.log (n : ℝ), Real.log (n : ℝ), 10 * (tau s t : ℝ) * Real.log (n : ℝ)]
  have hh : ∀ i : Fin 3, max (NumberField.absLogHeight₁ (γ i))
      (max (|(Real.log (scEmb n (γ i)))| /
        (Module.finrank ℚ (SimplestCubicField n) : ℝ))
        (1 / (Module.finrank ℚ (SimplestCubicField n) : ℝ))) ≤ h i := by
    obtain ⟨hm0, hm1⟩ := modified_height_roots_le hn
    intro i; fin_cases i
    · exact hm0
    · exact hm1
    · change max (NumberField.absLogHeight₁ γ₂)
        (max (|(Real.log (scEmb n γ₂))| /
          (Module.finrank ℚ (SimplestCubicField n) : ℝ))
          (1 / (Module.finrank ℚ (SimplestCubicField n) : ℝ))) ≤
        10 * (tau s t : ℝ) * Real.log (n : ℝ)
      have hfin : (Module.finrank ℚ (SimplestCubicField n) : ℝ) = 3 := by
        exact_mod_cast simplestCubicField_finrank hn2
      have hht_γ₂ : NumberField.absLogHeight₁ γ₂ ≤ 10 * (tau s t : ℝ) * Real.log (n : ℝ) := by
        have hγ₂_qK : NumberField.absLogHeight₁ γ₂ = NumberField.absLogHeight₁ qK := by
          dsimp only [γ₂]; split_ifs
          · rfl
          · exact absLogHeight₁_neg_nf qK
        rw [hγ₂_qK]
        have h1 : NumberField.absLogHeight₁ qK ≤
            NumberField.absLogHeight₁ (alphaK n s t j - alphaK n s t k) +
              NumberField.absLogHeight₁ (alphaK n s t j - alphaK n s t l) := by
          dsimp only [qK]; rw [div_eq_mul_inv]
          exact (absLogHeight₁_mul_le_nf _ _).trans_eq (by rw [NumberField.absLogHeight₁_inv])
        have hsub : ∀ p q : Fin 3, NumberField.absLogHeight₁ (alphaK n s t p - alphaK n s t q) ≤
            Real.log 2 + 4 * (tau s t : ℝ) * Real.log (n : ℝ) := fun p q ↦ by
          have hs' := absLogHeight₁_sub_le_nf (alphaK n s t p) (alphaK n s t q)
          linarith only [hs', absLogHeight₁_alphaK_le hn s t p, absLogHeight₁_alphaK_le hn s t q]
        nlinarith only [h1, hsub j k, hsub j l, hlog2_lt, hτ3, hln1]
      have hlog_γ₂ : |(Real.log (scEmb n γ₂))| / 3 ≤ 10 * (tau s t : ℝ) * Real.log (n : ℝ) := by
        rw [hsc_γ₂, abs_div, Real.log_div (abs_ne_zero.mpr hjk_ne) (abs_ne_zero.mpr hjl_ne)]
        have hdiff_b : ∀ m : Fin 3,
            (1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t m| < |alpha n s t j - alpha n s t m| →
            |(Real.log |alpha n s t j - alpha n s t m|)| ≤
              Real.log 2 + 3 * (tau s t : ℝ) * Real.log (n : ℝ) := fun m hsepm ↦ by
          have hm_pos : 0 < max |alpha n s t j| |alpha n s t m| :=
            lt_of_lt_of_le (abs_pos.mpr (alpha_ne_zero hn2 s t j)) (le_max_left _ _)
          have hd_pos : 0 < |alpha n s t j - alpha n s t m| := lt_trans (by positivity) hsepm
          have hup := Real.log_le_log hd_pos (abs_alpha_sub_le_two_max n s t j m)
          rw [Real.log_mul two_ne_zero hm_pos.ne'] at hup
          have hlo := Real.log_lt_log (by positivity) hsepm
          rw [Real.log_mul (by norm_num) hm_pos.ne', one_div, Real.log_inv] at hlo
          have hmax_log : |(Real.log (max |alpha n s t j| |alpha n s t m|))| ≤
              3 * (tau s t : ℝ) * Real.log (n : ℝ) := by
            rcases le_total |alpha n s t j| |alpha n s t m| with hle | hle
            · rw [max_eq_right hle]; exact abs_log_alpha_le_three_tau_log hn s t m
            · rw [max_eq_left hle]; exact abs_log_alpha_le_three_tau_log hn s t j
          have hb := abs_le.mp hmax_log
          exact abs_le.mpr ⟨by linarith only [hlo, hb.1], by linarith only [hup, hb.2]⟩
        have htri := abs_sub (Real.log |alpha n s t j - alpha n s t k|)
          (Real.log |alpha n s t j - alpha n s t l|)
        nlinarith only [htri, hdiff_b k hsepk, hdiff_b l hsepl, hlog2_lt, hτ3, hln1]
      rw [hfin]
      exact max_le hht_γ₂ (max_le hlog_γ₂ (by nlinarith only [hτ3, hln1]))
  have hBW :=
    prop_baWh (scEmb n) (by norm_num : 1 ≤ 3) γ hγ_pos coeff (by rwa [hsum_eq]) B hB_le h hh
  rw [simplestCubicField_finrank hn2, hsum_eq, Fin.prod_univ_three] at hBW
  dsimp only [h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hBW
  have hprod : Real.log (n : ℝ) * Real.log (n : ℝ) * (10 * (tau s t : ℝ) * Real.log (n : ℝ)) =
      10 * (tau s t : ℝ) * Real.log (n : ℝ) ^ 3 := by ring
  rwa [hprod] at hBW

private lemma baker_bound_two {n : ℤ} (hn : 3 ≤ n) (A B : ℤ) (Bbound : ℝ)
    (hB3 : 3 ≤ Bbound) (hAB : max |(A : ℝ)| |(B : ℝ)| ≤ Bbound)
    (hΛ : (A : ℝ) * Real.log (root₀ n) + (B : ℝ) * Real.log |root₂ n| ≠ 0) :
    -(NumberField.bakerWustholzConst 2 3 * Real.log (n : ℝ) ^ 2 * Real.log Bbound) ≤
      Real.log |((A : ℝ) * Real.log (root₀ n) + (B : ℝ) * Real.log |root₂ n|)| := by
  have hn2 : 2 ≤ n := by omega
  have : FiniteDimensional ℚ (SimplestCubicField n) :=
    Module.finite_of_finrank_pos (by rw [simplestCubicField_finrank hn2]; omega)
  have : NumberField (SimplestCubicField n) := {}
  let γ : Fin 2 → SimplestCubicField n := ![r0K n, -r2K n]
  let coeff : Fin 2 → ℤ := ![A, B]
  have hsc2 : scEmb n (-r2K n) = |root₂ n| := by
    rw [map_neg]; change -root₂ n = |root₂ n|
    exact (abs_of_neg (by linarith [root₂_lt_neg_one hn2])).symm
  have hγ_pos : ∀ i : Fin 2, 0 < scEmb n (γ i) := by
    intro i; fin_cases i
    · exact root₀_pos hn2
    · change 0 < scEmb n (-r2K n); rw [hsc2]; exact abs_pos.mpr (root₂_ne_zero_lf hn2)
  have hsum_eq : (∑ i : Fin 2, (coeff i : ℝ) * Real.log (scEmb n (γ i))) =
      (A : ℝ) * Real.log (root₀ n) + (B : ℝ) * Real.log |root₂ n| := by
    rw [Fin.sum_univ_two]
    dsimp only [coeff, γ, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (A : ℝ) * Real.log (root₀ n) + (B : ℝ) * Real.log (scEmb n (-r2K n)) = _
    rw [hsc2]
  have hB_le : max (3 : ℝ) ((Finset.univ.sup fun i ↦ (coeff i).natAbs : ℕ) : ℝ) ≤ Bbound := by
    refine max_le hB3 ?_
    have hsup : (Finset.univ.sup fun i ↦ (coeff i).natAbs) ≤ max A.natAbs B.natAbs := by
      refine Finset.sup_le fun i _ ↦ ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hsup_r : ((Finset.univ.sup fun i ↦ (coeff i).natAbs : ℕ) : ℝ) ≤
        max |(A : ℝ)| |(B : ℝ)| := by
      have h1 : ((Finset.univ.sup fun i ↦ (coeff i).natAbs : ℕ) : ℝ) ≤
          max (A.natAbs : ℝ) (B.natAbs : ℝ) := by exact_mod_cast hsup
      rwa [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h1
    exact hsup_r.trans hAB
  let h : Fin 2 → ℝ := ![Real.log (n : ℝ), Real.log (n : ℝ)]
  have hh : ∀ i : Fin 2, max (NumberField.absLogHeight₁ (γ i))
      (max (|(Real.log (scEmb n (γ i)))| /
        (Module.finrank ℚ (SimplestCubicField n) : ℝ))
        (1 / (Module.finrank ℚ (SimplestCubicField n) : ℝ))) ≤ h i := by
    obtain ⟨hm0, hm1⟩ := modified_height_roots_le hn
    intro i; fin_cases i
    · exact hm0
    · exact hm1
  have hBW := prop_baWh (scEmb n) (by norm_num : 1 ≤ 2) γ hγ_pos coeff (by rwa [hsum_eq])
    Bbound hB_le h hh
  rw [simplestCubicField_finrank hn2, hsum_eq, Fin.prod_univ_two] at hBW
  dsimp only [h, Matrix.cons_val_zero, Matrix.cons_val_one] at hBW
  rwa [← sq] at hBW

private lemma exists_setup_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℤ, 21 ≤ N ∧ ∀ {n s t x y : ℤ},
      N ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {j k l : Fin 3}, j ≠ k → j ≠ l → k ≠ l →
        |beta n s t x y j| ≤ |beta n s t x y k| →
        |beta n s t x y j| ≤ |beta n s t x y l| →
        ((1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t k| < |alpha n s t j - alpha n s t k|) ∧
        ((1 / 2 : ℝ) * max |alpha n s t j| |alpha n s t l| < |alpha n s t j - alpha n s t l|) ∧
        |beta n s t x y j| ≤ 1 / 32 ∧
        0 < |(Real.log |beta n s t x y l / beta n s t x y k| +
            Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| ∧
        |(Real.log |beta n s t x y l / beta n s t x y k| +
            Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| <
          1 / (y : ℝ) ^ 2 := by
  let c₁ : ℝ := ε / 2
  have hc₁_pos : 0 < c₁ := half_pos hε
  have hc₁_lt : c₁ < ε := half_lt_self hε
  obtain ⟨N₀, _, hdiff⟩ := lem_alphadiff_of_lt_eps hε hc₁_pos hc₁_lt
  obtain ⟨N₁, _, hmax⟩ := lem_alphamax_of_lt_eps hε hc₁_pos hc₁_lt
  obtain ⟨N₂, _, hbig⟩ := rpow_neg_le_of_large hε (half_pos hc₁_pos)
    (by norm_num : (0 : ℝ) < 1 / 1025)
  set N : ℤ := max 21 (max N₀ (max N₁ N₂))
  refine ⟨N, le_max_left _ _,
    fun {n s t x y} hn hcond hF hy {j k l} hjk hjl hkl hmink hminl ↦ ?_⟩
  have hn21 : 21 ≤ n := (le_max_left _ _).trans hn
  have hnN₀ : N₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN₁ : N₁ ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hnN₂ : N₂ ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hst : s ≠ 0 ∨ t ≠ 0 := by
    have hτ := three_le_tau_of_mainCondition hε hcond; rw [tau_def] at hτ; omega
  have hsep_half : ∀ {u v : Fin 3}, u ≠ v → |alpha n s t u| < |alpha n s t v| →
      (1 / 2 : ℝ) * |alpha n s t v| < |alpha n s t u - alpha n s t v| :=
    fun {u v} huv hlt ↦ (hdiff hnN₀ hcond huv hlt).2.2.2
  have hsepk := abs_alpha_sub_gt_half_max hn2 hst hsep_half hjk
  have hsepl := abs_alpha_sub_gt_half_max hn2 hst hsep_half hjl
  have hmax_ge := (hmax hnN₁ hcond).1
  have hE_ge : (1025 : ℝ) ≤ (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) := by
    have h1 := hbig hnN₂ hcond
    have hinv : (n : ℝ) ^ (-(c₁ / 2) * (tau s t : ℝ)) =
        ((n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)))⁻¹ := by
      rw [← Real.rpow_neg hn_pos.le]; congr 1; ring
    rw [hinv, one_div] at h1
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)).mp h1
  have hy2 : (4 : ℝ) ≤ (y : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    nlinarith only [this, sq_abs (y : ℝ)]
  have hβj_le : |beta n s t x y j| ≤ 1 / 32 := by
    have h1 := (betaj_ub hn3 hF hy hjk hjl hkl hmink hminl hsepk hsepl hmax_ge).2
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hy2, hE_ge]
  obtain ⟨hLF_pos, hLF_lt⟩ :=
    eq_LF hn3 hst hF hy hjk hjl hkl hmink hminl hsepk hsepl hmax_ge (by linarith only [hE_ge])
  have hLF_y2 : |(Real.log |beta n s t x y l / beta n s t x y k| +
      Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| <
      1 / (y : ℝ) ^ 2 := by
    refine hLF_lt.trans_le ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hy2, hE_ge]
  exact ⟨hsepk, hsepl, hβj_le, hLF_pos, hLF_y2⟩

/-! ### 4. Baker–Wüstholz Bounds for `log |y|`, `τ`, and Fundamental-Unit Exponents -/

/-- Effective large-`n` Baker–Wüstholz upper bound on `log |y|` in terms of `τ` and `n`:
`log |y| < c₂ * τ * (log n)^3 * (log τ + log (log n))` for all sufficiently large `n`. -/
theorem lem_logy_ub_large_n {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₂ : ℝ) (N : ℤ), 0 < c₂ ∧ 3 ≤ N ∧ ∀ {n s t x y : ℤ},
      N ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      Real.log |(y : ℝ)| <
        c₂ * (tau s t : ℝ) * Real.log (n : ℝ) ^ 3 *
          (Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ))) := by
  obtain ⟨N, hN21, hsetup⟩ := exists_setup_threshold hε
  set C₀ : ℝ := NumberField.bakerWustholzConst 3 3
  have hC₀_pos : 0 < C₀ := NumberField.bakerWustholzConst_pos (by norm_num) (by norm_num)
  set Klog : ℝ := max 1 (Real.log (720 * C₀))
  set c₂ : ℝ := max 1 (10 * C₀ * (Klog + 3))
  refine ⟨c₂, N, lt_of_lt_of_le zero_lt_one (le_max_left _ _), by omega,
    fun {n s t x y} hn hcond hF hy ↦ ?_⟩
  have hn21 : 21 ≤ n := hN21.trans hn
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hτ3_nat : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
  have hτ3 : (3 : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast hτ3_nat
  obtain ⟨hlogn3, hloglogn1⟩ := log_gt_three_and_log_log_gt_one hn21
  have hlogτ1 : (1 : ℝ) < Real.log (tau s t : ℝ) := one_lt_log_of_three_le_nat hτ3_nat
  have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
  have hL_pos : 0 < Real.log |(y : ℝ)| := Real.log_pos (by linarith only [hy_abs])
  set L : ℝ := Real.log |(y : ℝ)|
  set τr : ℝ := (tau s t : ℝ)
  set ln : ℝ := Real.log (n : ℝ)
  by_cases hL_le : L ≤ τr
  · have hln2 : (1 : ℝ) < ln ^ 2 := by nlinarith only [hlogn3]
    have hln3 : (1 : ℝ) < ln ^ 3 := by nlinarith only [hlogn3, hln2]
    have hτln3 : τr < τr * ln ^ 3 := by nlinarith only [hτ3, hln3]
    have hsum : (2 : ℝ) < Real.log τr + Real.log ln := by linarith only [hlogτ1, hloglogn1]
    have h1 : τr < τr * ln ^ 3 * (Real.log τr + Real.log ln) := by nlinarith only [hτ3, hτln3, hsum]
    have hc₂_ge : (1 : ℝ) ≤ c₂ := le_max_left _ _
    have hpos_rhs : 0 ≤ τr * ln ^ 3 * (Real.log τr + Real.log ln) := by positivity
    nlinarith only [hL_le, h1, hc₂_ge, hpos_rhs]
  push Not at hL_le
  obtain ⟨j, k, l, hjk, hjl, hkl, hmink, hminl⟩ := exists_min_fin3 (fun i ↦ |beta n s t x y i|)
  obtain ⟨hsepk, hsepl, hβj_le, hLF_pos, hLF_y2⟩ :=
    hsetup hn hcond hF hy hjk hjl hkl hmink hminl
  obtain ⟨ε₀, a, b, hε₀, hβ₀, hβ₁, hβ₂⟩ := beta_unit_zpow hn2 hF
  have hab_ub :=
    (lem_coeff_ub hn3 hF hy hτ3_nat hjk hjl hkl hsepk hsepl hβj_le hε₀ hβ₀ hβ₁ hβ₂).2
  set a' : ℤ := exp₀ a b l - exp₀ a b k
  set b' : ℤ := exp₂ a b l - exp₂ a b k
  have hβ_ne := beta_ne_zero n s t x y hF
  have hlog_β : Real.log |beta n s t x y l / beta n s t x y k| =
      (a' : ℝ) * Real.log (root₀ n) + (b' : ℝ) * Real.log |root₂ n| := by
    rw [abs_div, Real.log_div (abs_ne_zero.mpr (hβ_ne l)) (abs_ne_zero.mpr (hβ_ne k)),
      log_abs_beta_eq_exp hn2 hε₀ hβ₀ hβ₁ hβ₂ l,
      log_abs_beta_eq_exp hn2 hε₀ hβ₀ hβ₁ hβ₂ k]
    dsimp only [a', b']; push_cast; ring
  obtain ⟨ha'_le, hb'_le⟩ := exp_diff_abs_le a b hjk hjl hkl
  have hL_ln : L / ln + τr < 2 * L := by
    have : L / ln ≤ L := div_le_self hL_pos.le (by linarith only [hlogn3])
    linarith only [this, hL_le]
  have hBW := baker_bound_three hn3 hτ3_nat hjk hjl hsepk hsepl a' b' (72 * L)
    (by linarith only [hτ3, hL_le]) (by linarith only [ha'_le, hab_ub, hL_ln])
    (by linarith only [hb'_le, hab_ub, hL_ln]) (by rw [← hlog_β]; exact abs_pos.mp hLF_pos)
  rw [← hlog_β] at hBW
  have hlog_Λ_lt : Real.log |(Real.log |beta n s t x y l / beta n s t x y k| +
      Real.log |(alpha n s t j - alpha n s t k) / (alpha n s t j - alpha n s t l)|)| <
      -2 * L := by
    have h1 := Real.log_lt_log hLF_pos hLF_y2
    have h2 : Real.log (1 / (y : ℝ) ^ 2) = -2 * L := by
      rw [one_div, Real.log_inv, ← sq_abs (y : ℝ), Real.log_pow]; push_cast; ring
    linarith only [h1, h2]
  set A : ℝ := 5 * C₀ * τr * ln ^ 3
  have hA_pos : 0 < A := by positivity
  have hL_lt_A : L < A * Real.log (72 * L) := by
    have hprod_eq : C₀ * (10 * τr * ln ^ 3) * Real.log (72 * L) = 2 * A * Real.log (72 * L) := by
      dsimp only [A]; ring
    linarith only [hBW, hlog_Λ_lt, hprod_eq]
  have hL_step := lt_two_mul_log_of_lt_mul_log hL_pos hA_pos (by norm_num : (0 : ℝ) < 72) hL_lt_A
  have hlog_144A : Real.log (2 * A * 72) ≤ (Klog + 3) * (Real.log τr + Real.log ln) := by
    have heq : 2 * A * 72 = (720 * C₀) * τr * ln ^ 3 := by dsimp only [A]; ring
    rw [heq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have hK_ge1 : (1 : ℝ) ≤ Klog := le_max_left _ _
    have hK_log : Real.log (720 * C₀) ≤ Klog := le_max_right _ _
    nlinarith only [hK_ge1, hK_log, hlogτ1, hloglogn1]
  have h1 := mul_le_mul_of_nonneg_left hlog_144A (by positivity : (0 : ℝ) ≤ 2 * A)
  have h2 : 2 * A * ((Klog + 3) * (Real.log τr + Real.log ln)) =
      (10 * C₀ * (Klog + 3)) * τr * ln ^ 3 * (Real.log τr + Real.log ln) := by
    dsimp only [A]; ring
  have hc₂_ge : 10 * C₀ * (Klog + 3) ≤ c₂ := le_max_right _ _
  have hpos_f : 0 ≤ τr * ln ^ 3 * (Real.log τr + Real.log ln) := by positivity
  have h3 := mul_le_mul_of_nonneg_right hc₂_ge hpos_f
  linarith only [hL_step, h1, h2, h3]

/-- Full `n ≥ 3` Baker–Wüstholz upper bound on `log |y|` in terms of `τ` and `n`:
`log |y| < c₂ * τ * (log n)^3 * (log τ + log (log n))`. -/
theorem lem_logy_ub {ε : ℝ} (hε : 0 < ε) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ {n s t x y : ℤ},
      3 ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      Real.log |(y : ℝ)| <
        c₂ * (tau s t : ℝ) * Real.log (n : ℝ) ^ 3 *
          (Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ))) := by
  obtain ⟨c₂', N, hc₂'_pos, _, hlarge⟩ := lem_logy_ub_large_n hε
  obtain ⟨K, hK_pos, hsmall⟩ := exists_bound_of_lt_threshold N
  set c₂ : ℝ := max c₂' K
  refine ⟨c₂, lt_of_lt_of_le hc₂'_pos (le_max_left _ _),
    fun {n s t x y} hn3 hcond hF hy ↦ ?_⟩
  obtain ⟨hlogn1, hloglogn⟩ := one_lt_log_and_one_twentieth_lt_log_log hn3
  have hτ3_nat : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
  have hτ3 : (3 : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast hτ3_nat
  have hlogτ1 : (1 : ℝ) < Real.log (tau s t : ℝ) := one_lt_log_of_three_le_nat hτ3_nat
  have hfac_gt3 :
      (3 : ℝ) < (tau s t : ℝ) * Real.log (n : ℝ) ^ 3 *
        (Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ))) := by
    have hln2 : (1 : ℝ) < Real.log (n : ℝ) ^ 2 := by nlinarith only [hlogn1]
    have hln3 : (1 : ℝ) < Real.log (n : ℝ) ^ 3 := by nlinarith only [hlogn1, hln2]
    have hsum : (1 : ℝ) < Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ)) := by
      linarith only [hlogτ1, hloglogn]
    have h1 : (3 : ℝ) < (tau s t : ℝ) * Real.log (n : ℝ) ^ 3 := by nlinarith only [hτ3, hln3]
    nlinarith only [h1, hsum]
  rcases le_or_gt N n with hn_ge | hn_lt
  · have hlt := hlarge hn_ge hcond hF hy
    have hle := mul_le_mul_of_nonneg_right (le_max_left c₂' K)
      (by linarith only [hfac_gt3] :
        0 ≤ (tau s t : ℝ) * Real.log (n : ℝ) ^ 3 *
          (Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ))))
    linarith only [hlt, hle,
      show c₂' * ((tau s t : ℝ) * Real.log (n : ℝ) ^ 3 *
          (Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ)))) =
        c₂' * (tau s t : ℝ) * Real.log (n : ℝ) ^ 3 *
          (Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ))) by ring,
      show c₂ * ((tau s t : ℝ) * Real.log (n : ℝ) ^ 3 *
          (Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ)))) =
        c₂ * (tau s t : ℝ) * Real.log (n : ℝ) ^ 3 *
          (Real.log (tau s t : ℝ) + Real.log (Real.log (n : ℝ))) by ring]
  · have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ3_nat; omega
    have hy_lt : |(y : ℝ)| < K := by
      have hb := hsmall hn3 hn_lt hF hy hst
      exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hb
    have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    have hlogy_lt : Real.log |(y : ℝ)| < K :=
      (Real.log_le_sub_one_of_pos (by linarith only [hy_abs])).trans_lt (by linarith only [hy_lt])
    have hc₂_ge : K ≤ c₂ := le_max_right _ _
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hK_pos hc₂_ge
    nlinarith only [hlogy_lt, hc₂_ge, hc₂_pos, hfac_gt3]

/-- Effective large-`n` Baker–Wüstholz upper bound on the exponent height `τ = max |s| |t|`:
`τ < c₃ * log n * log (log n)` for all sufficiently large `n`. -/
theorem lem_tau_bound_large_n {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₃ : ℝ) (N : ℤ), 0 < c₃ ∧ 3 ≤ N ∧ ∀ {n s t x y : ℤ},
      N ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      (tau s t : ℝ) < c₃ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  let c₁ : ℝ := ε / 2
  have hc₁_pos : 0 < c₁ := half_pos hε
  have hc₁_lt : c₁ < ε := half_lt_self hε
  obtain ⟨c₂, N_y, hc₂_pos, _, hlogy⟩ := lem_logy_ub_large_n hε
  obtain ⟨N_Λ', _, hΛ'⟩ := eq_lambdaprime hε hc₁_pos hc₁_lt
  obtain ⟨N_s, hN_s21, hsetup⟩ := exists_setup_threshold hε
  set C₁ : ℝ := NumberField.bakerWustholzConst 2 3
  have hC₁_pos : 0 < C₁ := NumberField.bakerWustholzConst_pos (by norm_num) (by norm_num)
  set K₁ : ℝ := 36 * c₂ + 39
  have hK₁_gt : (39 : ℝ) < K₁ := by dsimp only [K₁]; linarith only [hc₂_pos]
  have hlog2K₁_pos : 0 < Real.log (2 * K₁) := Real.log_pos (by linarith only [hK₁_gt])
  set C₂ : ℝ := (2 * C₁ / c₁) * (Real.log (2 * K₁) + 4)
  have hC₂_pos : 0 < C₂ := by positivity
  set M₂ : ℝ := max 0 (Real.log (2 * C₂))
  set c₃ : ℝ := max 1 (2 * C₂ * (M₂ + 1))
  set N : ℤ := max N_s (max N_y N_Λ')
  refine ⟨c₃, N, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    by have : 21 ≤ N := hN_s21.trans (le_max_left _ _); omega,
    fun {n s t x y} hn hcond hF hy ↦ ?_⟩
  have hn_s : N_s ≤ n := (le_max_left _ _).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_Λ' : N_Λ' ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn21 : 21 ≤ n := hN_s21.trans hn_s
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hτ3_nat : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
  have hτ3 : (3 : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast hτ3_nat
  have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ3_nat; omega
  obtain ⟨hlogn3, hloglogn1⟩ := log_gt_three_and_log_log_gt_one hn21
  have hlogτ1 : (1 : ℝ) < Real.log (tau s t : ℝ) := one_lt_log_of_three_le_nat hτ3_nat
  set τr : ℝ := (tau s t : ℝ)
  set ln : ℝ := Real.log (n : ℝ)
  by_cases hτ_le : τr ≤ ln
  · have hc₃_ge : (1 : ℝ) ≤ c₃ := le_max_left _ _
    have h1 : τr < ln * Real.log ln := by nlinarith only [hτ_le, hlogn3, hloglogn1]
    have hpos : 0 ≤ ln * Real.log ln := by positivity
    nlinarith only [h1, hc₃_ge, hpos]
  push Not at hτ_le
  obtain ⟨j, k, l, hjk, hjl, hkl, hmink, hminl⟩ := exists_min_fin3 (fun i ↦ |beta n s t x y i|)
  obtain ⟨hsepk, hsepl, hβj_le, _, _⟩ := hsetup hn_s hcond hF hy hjk hjl hkl hmink hminl
  obtain ⟨ε₀, a, b, hε₀, hβ₀, hβ₁, hβ₂⟩ := beta_unit_zpow hn2 hF
  have hab_ub :=
    (lem_coeff_ub hn3 hF hy hτ3_nat hjk hjl hkl hsepk hsepl hβj_le hε₀ hβ₀ hβ₁ hβ₂).2
  obtain ⟨A, B, hΛ'_eq, hAB_le⟩ :=
    lambdaprime_int_coords hn2 hjk hjl hkl hε₀ hβ₀ hβ₁ hβ₂
  have hΛ'_ne := lambdaprime_ne_zero hn2 hst hF hy hjk hjl hkl hmink hminl
  have hΛ'_ub := hΛ' hn_Λ' hcond hF hy hjk hjl hkl hmink hminl
  have hlogy_lt := hlogy hn_y hcond hF hy
  have hlogy_div : Real.log |(y : ℝ)| / ln < c₂ * τr * ln ^ 2 * (Real.log τr + Real.log ln) := by
    rw [div_lt_iff₀ (by linarith only [hlogn3])]
    have heq : c₂ * τr * ln ^ 2 * (Real.log τr + Real.log ln) * ln =
        c₂ * τr * ln ^ 3 * (Real.log τr + Real.log ln) := by ring
    linarith only [hlogy_lt, heq]
  set Bbound : ℝ := 2 * K₁ * τr ^ 4
  have hAB_bound : max |(A : ℝ)| |(B : ℝ)| ≤ Bbound := by
    have hsum_lt : Real.log τr + Real.log ln < 2 * τr := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < τr by linarith only [hτ3])
      have h2 := Real.log_le_sub_one_of_pos (show 0 < ln by linarith only [hlogn3])
      linarith only [h1, h2, hτ_le]
    have hln2 : (1 : ℝ) < ln ^ 2 := by nlinarith only [hlogn3]
    have hτln2 : τr ≤ τr * ln ^ 2 := by nlinarith only [hτ3, hln2]
    have hτ_fac : τr ≤ τr * ln ^ 2 * (Real.log τr + Real.log ln) := by
      nlinarith only [hτ3, hτln2, hlogτ1, hloglogn1]
    have hAB1 : max |(A : ℝ)| |(B : ℝ)| ≤
        K₁ * τr * ln ^ 2 * (Real.log τr + Real.log ln) := by
      dsimp only [K₁]; linarith only [hAB_le, hab_ub, hlogy_div, hτ_fac]
    have hln2_lt : ln ^ 2 < τr ^ 2 := by nlinarith only [hlogn3, hτ_le]
    have h1 : τr * ln ^ 2 ≤ τr ^ 3 := by
      have : τr * ln ^ 2 ≤ τr * τr ^ 2 := mul_le_mul_of_nonneg_left hln2_lt.le (by positivity)
      linarith only [this, show τr * τr ^ 2 = τr ^ 3 by ring]
    have h2 : (τr * ln ^ 2) * (Real.log τr + Real.log ln) ≤ τr ^ 3 * (2 * τr) :=
      mul_le_mul h1 hsum_lt.le (by positivity) (by positivity)
    have hprod_lt : τr * ln ^ 2 * (Real.log τr + Real.log ln) ≤ 2 * τr ^ 4 := by
      linarith only [h2, show τr ^ 3 * (2 * τr) = 2 * τr ^ 4 by ring]
    have h3 := mul_le_mul_of_nonneg_left hprod_lt (by linarith only [hK₁_gt] : (0 : ℝ) ≤ K₁)
    have h4 : K₁ * (τr * ln ^ 2 * (Real.log τr + Real.log ln)) =
        K₁ * τr * ln ^ 2 * (Real.log τr + Real.log ln) := by ring
    have h5 : K₁ * (2 * τr ^ 4) = Bbound := by dsimp only [Bbound]; ring
    linarith only [hAB1, h3, h4, h5]
  have h3_le : (3 : ℝ) ≤ Bbound := by
    have hτ2 : (1 : ℝ) ≤ τr ^ 2 := by nlinarith only [hτ3]
    have hτ4 : (1 : ℝ) ≤ τr ^ 4 := by nlinarith only [hτ2]
    dsimp only [Bbound]; nlinarith only [hK₁_gt, hτ4]
  have hBW := baker_bound_two hn3 A B Bbound h3_le hAB_bound (by rw [← hΛ'_eq]; exact hΛ'_ne)
  rw [← hΛ'_eq] at hBW
  have hlog_Λ'_lt : Real.log |(Real.log |beta n s t x y l / beta n s t x y k| +
      Real.log |alpha n s t (maxIdx n s t j k) / alpha n s t (maxIdx n s t j l)|)| <
      -(c₁ / 2) * τr * ln := by
    have h1 := Real.log_lt_log (abs_pos.mpr hΛ'_ne) hΛ'_ub
    rw [one_div, Real.log_inv, Real.log_rpow hn_pos] at h1
    linarith only [h1]
  have hlog_Bbound : Real.log Bbound ≤ (Real.log (2 * K₁) + 4) * Real.log τr := by
    dsimp only [Bbound]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; nlinarith only [hlog2K₁_pos, hlogτ1]
  have hτ_lt_mul : τr < (C₂ * ln) * Real.log (1 * τr) := by
    rw [one_mul]
    have h1 : (c₁ / 2) * τr * ln < C₁ * ln ^ 2 * Real.log Bbound := by
      linarith only [hBW, hlog_Λ'_lt]
    have h2 : C₁ * ln ^ 2 * Real.log Bbound ≤
        C₁ * ln ^ 2 * ((Real.log (2 * K₁) + 4) * Real.log τr) :=
      mul_le_mul_of_nonneg_left hlog_Bbound (by positivity)
    have heq : (c₁ / 2) * ln * ((C₂ * ln) * Real.log τr) =
        C₁ * ln ^ 2 * ((Real.log (2 * K₁) + 4) * Real.log τr) := by
      dsimp only [C₂]; field_simp
    have h3 : (c₁ / 2) * ln * τr < (c₁ / 2) * ln * ((C₂ * ln) * Real.log τr) := by
      linarith only [h1, h2, heq]
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have hτ_step := lt_two_mul_log_of_lt_mul_log (by linarith only [hτ3]) (by positivity)
    zero_lt_one hτ_lt_mul
  rw [mul_one] at hτ_step
  have hlog_2C₂ln : Real.log (2 * (C₂ * ln)) ≤ (M₂ + 1) * Real.log ln := by
    rw [show 2 * (C₂ * ln) = (2 * C₂) * ln by ring,
      Real.log_mul (by positivity) (by linarith only [hlogn3])]
    have hM_nn : 0 ≤ M₂ := le_max_left _ _
    have hM_log : Real.log (2 * C₂) ≤ M₂ := le_max_right _ _
    nlinarith only [hM_nn, hM_log, hloglogn1]
  have h1 := mul_le_mul_of_nonneg_left hlog_2C₂ln (by positivity : (0 : ℝ) ≤ 2 * (C₂ * ln))
  have hc₃_ge : 2 * C₂ * (M₂ + 1) ≤ c₃ := le_max_right _ _
  have h2 := mul_le_mul_of_nonneg_right hc₃_ge (by positivity : (0 : ℝ) ≤ ln * Real.log ln)
  have h3 : 2 * (C₂ * ln) * ((M₂ + 1) * Real.log ln) = (2 * C₂ * (M₂ + 1)) * (ln * Real.log ln) :=
    by ring
  have h4 : c₃ * (ln * Real.log ln) = c₃ * ln * Real.log ln := by ring
  linarith only [hτ_step, h1, h2, h3, h4]

/-- Full `n ≥ 3` Baker–Wüstholz upper bound on the exponent height `τ = max |s| |t|`:
`τ < c₃ * log n * log (log n)`. -/
theorem lem_tau_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ {n s t x y : ℤ},
      3 ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      (tau s t : ℝ) < c₃ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  obtain ⟨c₃', N, hc₃'_pos, _, hlarge⟩ := lem_tau_bound_large_n hε
  obtain ⟨K, hK_pos, hsmall⟩ := exists_bound_of_lt_threshold N
  set c₃ : ℝ := max c₃' (20 * K)
  refine ⟨c₃, lt_of_lt_of_le hc₃'_pos (le_max_left _ _),
    fun {n s t x y} hn3 hcond hF hy ↦ ?_⟩
  obtain ⟨hlogn1, hloglogn⟩ := one_lt_log_and_one_twentieth_lt_log_log hn3
  have hprod_gt : (1 / 20 : ℝ) < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    nlinarith only [hlogn1, hloglogn]
  rcases le_or_gt N n with hn_ge | hn_lt
  · have hlt := hlarge hn_ge hcond hF hy
    have hle :=
      mul_le_mul_of_nonneg_right (le_max_left c₃' (20 * K))
        (by linarith only [hprod_gt] : 0 ≤ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))
    linarith only [hlt, hle,
      show c₃' * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) =
        c₃' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) by ring,
      show c₃ * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) =
        c₃ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) by ring]
  · have hτ3_nat : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
    have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ3_nat; omega
    have hsmall_b := hsmall hn3 hn_lt hF hy hst
    have hs_lt : |(s : ℝ)| < K :=
      lt_of_le_of_lt ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hsmall_b
    have ht_lt : |(t : ℝ)| < K :=
      lt_of_le_of_lt ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hsmall_b
    have hτ_lt : (tau s t : ℝ) < K := by
      rw [cast_tau_eq_max]; exact max_lt hs_lt ht_lt
    have hc₃_ge : 20 * K ≤ c₃ := le_max_right _ _
    have hc₃_pos : 0 < c₃ := lt_of_lt_of_le (mul_pos (by norm_num) hK_pos) hc₃_ge
    have hmul : c₃ * (1 / 20 : ℝ) < c₃ * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
      mul_lt_mul_of_pos_left hprod_gt hc₃_pos
    linarith only [hτ_lt, hc₃_ge, hmul,
      show c₃ * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) =
        c₃ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) by ring]

/-- Effective large-`n` pure-`n` upper bound on `log |y|`:
`log |y| < c₄ * (log n)^4 * (log (log n))^2` for all sufficiently large `n`. -/
theorem eq_logy_by_n_large_n {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₄ : ℝ) (N : ℤ), 0 < c₄ ∧ 3 ≤ N ∧ ∀ {n s t x y : ℤ},
      N ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      Real.log |(y : ℝ)| < c₄ * Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨c₂, N_y, hc₂_pos, _, hlogy⟩ := lem_logy_ub_large_n hε
  obtain ⟨c₃, N_τ, hc₃_pos, _, htau⟩ := lem_tau_bound_large_n hε
  set M₃ : ℝ := max 0 (Real.log c₃)
  set c₄ : ℝ := c₂ * c₃ * (M₃ + 3)
  set N : ℤ := max 21 (max N_y N_τ)
  refine ⟨c₄, N, by have : 0 ≤ M₃ := le_max_left _ _; positivity,
    by have : 21 ≤ N := le_max_left _ _; omega,
    fun {n s t x y} hn hcond hF hy ↦ ?_⟩
  have hn21 : 21 ≤ n := (le_max_left _ _).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_τ : N_τ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hτ3 : (3 : ℝ) ≤ (tau s t : ℝ) := by exact_mod_cast three_le_tau_of_mainCondition hε hcond
  obtain ⟨hlogn3, hloglogn1⟩ := log_gt_three_and_log_log_gt_one hn21
  set τr : ℝ := (tau s t : ℝ)
  set ln : ℝ := Real.log (n : ℝ)
  have hτ_lt : τr < c₃ * ln * Real.log ln := htau hn_τ hcond hF hy
  have hlogy_lt : Real.log |(y : ℝ)| < c₂ * τr * ln ^ 3 * (Real.log τr + Real.log ln) :=
    hlogy hn_y hcond hF hy
  have hlogτ_sum : Real.log τr + Real.log ln < (M₃ + 3) * Real.log ln := by
    have h1 := Real.log_lt_log (by linarith only [hτ3]) hτ_lt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hc₃_pos.ne' (by linarith only [hlogn3])] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.log ln by linarith only [hloglogn1])
    have hM_nn : 0 ≤ M₃ := le_max_left _ _
    have hM_log : Real.log c₃ ≤ M₃ := le_max_right _ _
    nlinarith only [h1, h2, hM_nn, hM_log, hloglogn1]
  have hlogτ_pos : 0 < Real.log τr := Real.log_pos (by linarith only [hτ3])
  have hprod : τr * (Real.log τr + Real.log ln) <
      (c₃ * ln * Real.log ln) * ((M₃ + 3) * Real.log ln) :=
    mul_lt_mul'' hτ_lt hlogτ_sum (by linarith only [hτ3]) (by positivity)
  have hmul := mul_lt_mul_of_pos_left hprod (show 0 < c₂ * ln ^ 3 by positivity)
  have hlhs : c₂ * ln ^ 3 * (τr * (Real.log τr + Real.log ln)) =
      c₂ * τr * ln ^ 3 * (Real.log τr + Real.log ln) := by ring
  have hrhs : c₂ * ln ^ 3 * ((c₃ * ln * Real.log ln) * ((M₃ + 3) * Real.log ln)) =
      c₄ * ln ^ 4 * Real.log ln ^ 2 := by dsimp only [c₄]; ring
  linarith only [hlogy_lt, hmul, hlhs, hrhs]

/-- Full `n ≥ 3` pure-`n` upper bound on `log |y|`:
`log |y| < c₄ * (log n)^4 * (log (log n))^2`. -/
theorem eq_logy_by_n {ε : ℝ} (hε : 0 < ε) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ {n s t x y : ℤ},
      3 ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      Real.log |(y : ℝ)| < c₄ * Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨c₄', N, hc₄'_pos, _, hlarge⟩ := eq_logy_by_n_large_n hε
  obtain ⟨K, hK_pos, hsmall⟩ := exists_bound_of_lt_threshold N
  set c₄ : ℝ := max c₄' (400 * K)
  refine ⟨c₄, lt_of_lt_of_le hc₄'_pos (le_max_left _ _),
    fun {n s t x y} hn3 hcond hF hy ↦ ?_⟩
  obtain ⟨hlogn1, hloglogn⟩ := one_lt_log_and_one_twentieth_lt_log_log hn3
  have hln4 : (1 : ℝ) < Real.log (n : ℝ) ^ 4 := by
    have h2 : (1 : ℝ) < Real.log (n : ℝ) ^ 2 := by nlinarith only [hlogn1]
    nlinarith only [h2]
  have hll2 : (1 / 400 : ℝ) < Real.log (Real.log (n : ℝ)) ^ 2 := by
    nlinarith only [hloglogn]
  have hfac_gt : (1 / 400 : ℝ) < Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2 := by
    nlinarith only [hln4, hll2]
  rcases le_or_gt N n with hn_ge | hn_lt
  · have hlt := hlarge hn_ge hcond hF hy
    have hle :=
      mul_le_mul_of_nonneg_right (le_max_left c₄' (400 * K))
        (by linarith only [hfac_gt] : 0 ≤ Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2)
    linarith only [hlt, hle,
      show c₄' * (Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2) =
        c₄' * Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2 by ring,
      show c₄ * (Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2) =
        c₄ * Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2 by ring]
  · have hτ3_nat : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
    have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ3_nat; omega
    have hy_lt : |(y : ℝ)| < K := by
      have hb := hsmall hn3 hn_lt hF hy hst
      exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hb
    have hy_abs : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    have hlogy_lt : Real.log |(y : ℝ)| < K :=
      (Real.log_le_sub_one_of_pos (by linarith only [hy_abs])).trans_lt (by linarith only [hy_lt])
    have hc₄_ge : 400 * K ≤ c₄ := le_max_right _ _
    have hc₄_pos : 0 < c₄ := lt_of_lt_of_le (mul_pos (by norm_num) hK_pos) hc₄_ge
    have hmul :
        c₄ * (1 / 400 : ℝ) < c₄ * (Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2) :=
      mul_lt_mul_of_pos_left hfac_gt hc₄_pos
    linarith only [hlogy_lt, hc₄_ge, hmul,
      show c₄ * (Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2) =
        c₄ * Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2 by ring]

/-- Effective large-`n` pure-`n` upper bound on the fundamental-unit exponents `(a, b)`:
`max |a| |b| < c₅ * (log n)^3 * (log (log n))^2` for all sufficiently large `n`. -/
theorem eq_coeff_by_n_large_n {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₅ : ℝ) (N : ℤ), 0 < c₅ ∧ 3 ≤ N ∧ ∀ {n s t x y : ℤ},
      N ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {ε₀ a b : ℤ}, (ε₀ = 1 ∨ ε₀ = -1) →
        beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b →
        max |(a : ℝ)| |(b : ℝ)| < c₅ * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨c₄, N_y4, hc₄_pos, _, hlogy4⟩ := eq_logy_by_n_large_n hε
  obtain ⟨c₃, N_τ, hc₃_pos, _, htau⟩ := lem_tau_bound_large_n hε
  obtain ⟨N_s, hN_s21, hsetup⟩ := exists_setup_threshold hε
  set c₅ : ℝ := 12 * (c₄ + c₃)
  set N : ℤ := max N_s (max N_y4 N_τ)
  refine ⟨c₅, N, by positivity,
    by have : 21 ≤ N := hN_s21.trans (le_max_left _ _); omega,
    fun {n s t x y} hn hcond hF hy {ε₀ a b} hε₀ hβ₀ ↦ ?_⟩
  have hn_s : N_s ≤ n := (le_max_left _ _).trans hn
  have hn_y4 : N_y4 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_τ : N_τ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn21 : 21 ≤ n := hN_s21.trans hn_s
  have hn3 : 3 ≤ n := by omega
  have hτ3_nat : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
  obtain ⟨hlogn3, hloglogn1⟩ := log_gt_three_and_log_log_gt_one hn21
  set ln : ℝ := Real.log (n : ℝ)
  obtain ⟨hβ₁, hβ₂⟩ := beta_conj_of_beta_zero (by omega : 2 ≤ n) hF hε₀ hβ₀
  obtain ⟨j, k, l, hjk, hjl, hkl, hmink, hminl⟩ := exists_min_fin3 (fun i ↦ |beta n s t x y i|)
  obtain ⟨hsepk, hsepl, hβj_le, _, _⟩ := hsetup hn_s hcond hF hy hjk hjl hkl hmink hminl
  have hab_ub :=
    (lem_coeff_ub hn3 hF hy hτ3_nat hjk hjl hkl hsepk hsepl hβj_le hε₀ hβ₀ hβ₁ hβ₂).2
  have hlogy_div : Real.log |(y : ℝ)| / ln < c₄ * ln ^ 3 * Real.log ln ^ 2 := by
    rw [div_lt_iff₀ (by linarith only [hlogn3])]
    have h1 := hlogy4 hn_y4 hcond hF hy
    have heq : c₄ * ln ^ 3 * Real.log ln ^ 2 * ln = c₄ * ln ^ 4 * Real.log ln ^ 2 := by ring
    linarith only [h1, heq]
  have htau_lt : (tau s t : ℝ) < c₃ * ln ^ 3 * Real.log ln ^ 2 := by
    have h1 := htau hn_τ hcond hF hy
    have hln2 : ln ≤ ln ^ 2 := by nlinarith only [hlogn3]
    have hln_le : ln ≤ ln ^ 3 := by nlinarith only [hlogn3, hln2]
    have hll_le : Real.log ln ≤ Real.log ln ^ 2 := by nlinarith only [hloglogn1]
    have h2 : ln * Real.log ln ≤ ln ^ 3 * Real.log ln ^ 2 :=
      mul_le_mul hln_le hll_le (by linarith only [hloglogn1]) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hc₃_pos.le
    linarith only [h1, h3, show c₃ * (ln * Real.log ln) = c₃ * ln * Real.log ln by ring,
      show c₃ * (ln ^ 3 * Real.log ln ^ 2) = c₃ * ln ^ 3 * Real.log ln ^ 2 by ring]
  dsimp only [c₅]
  linarith only [hab_ub, hlogy_div, htau_lt]

/-- Full `n ≥ 3` pure-`n` upper bound on the fundamental-unit exponents `(a, b)`:
`max |a| |b| < c₅ * (log n)^3 * (log (log n))^2`. -/
theorem eq_coeff_by_n {ε : ℝ} (hε : 0 < ε) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ {n s t x y : ℤ},
      3 ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      ∀ {ε₀ a b : ℤ}, (ε₀ = 1 ∨ ε₀ = -1) →
        beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b →
        max |(a : ℝ)| |(b : ℝ)| < c₅ * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨_, c_hi, _, hc_hi_pos, hcoeff⟩ := lem_coeff_ub_of_mainCondition hε
  obtain ⟨c₄, hc₄_pos, hlogy4⟩ := eq_logy_by_n hε
  obtain ⟨c₃, hc₃_pos, htau⟩ := lem_tau_bound hε
  set c₅ : ℝ := c_hi * (c₄ + 20 * c₃)
  refine ⟨c₅, by positivity, fun {n s t x y} hn3 hcond hF hy {ε₀ a b} hε₀ hβ₀ ↦ ?_⟩
  obtain ⟨hlogn1, hloglogn⟩ := one_lt_log_and_one_twentieth_lt_log_log hn3
  set ln : ℝ := Real.log (n : ℝ)
  have hab_ub := (hcoeff hn3 hcond hF hy hε₀ hβ₀).2
  have hlogy_div : Real.log |(y : ℝ)| / ln < c₄ * ln ^ 3 * Real.log ln ^ 2 := by
    rw [div_lt_iff₀ (by linarith only [hlogn1])]
    have h1 := hlogy4 hn3 hcond hF hy
    have heq : c₄ * ln ^ 3 * Real.log ln ^ 2 * ln = c₄ * ln ^ 4 * Real.log ln ^ 2 := by ring
    linarith only [h1, heq]
  have htau_lt : (tau s t : ℝ) < 20 * c₃ * ln ^ 3 * Real.log ln ^ 2 := by
    have h1 := htau hn3 hcond hF hy
    have hln2 : ln ≤ ln ^ 2 := by nlinarith only [hlogn1]
    have hln_le : ln ≤ ln ^ 3 := by nlinarith only [hlogn1, hln2]
    have hll_le : Real.log ln ≤ 20 * Real.log ln ^ 2 := by nlinarith only [hloglogn]
    have h2 : ln * Real.log ln ≤ ln ^ 3 * (20 * Real.log ln ^ 2) :=
      mul_le_mul hln_le hll_le (by linarith only [hloglogn]) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hc₃_pos.le
    linarith only [h1, h3, show c₃ * (ln * Real.log ln) = c₃ * ln * Real.log ln by ring,
      show c₃ * (ln ^ 3 * (20 * Real.log ln ^ 2)) =
        20 * c₃ * ln ^ 3 * Real.log ln ^ 2 by ring]
  have hsum_lt := mul_lt_mul_of_pos_left (add_lt_add hlogy_div htau_lt) hc_hi_pos
  have heq : c_hi * (c₄ * ln ^ 3 * Real.log ln ^ 2 + 20 * c₃ * ln ^ 3 * Real.log ln ^ 2) =
      c₅ * ln ^ 3 * Real.log ln ^ 2 := by
    dsimp only [c₅]; ring
  linarith only [hab_ub, hsum_lt, heq]

end Papers.arxiv_2306_11331

end
