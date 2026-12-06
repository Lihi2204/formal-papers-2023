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

public import Papers.arxiv_2306_11331.LinearForms
public import Papers.arxiv_2306_11331.SmallN

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Finiteness Theorem for Twisted Cubic Thue Equations

Formalization of Lemma 10, the large-$n$ effective bound theorem
from the concluding paragraph of Section 4, and Theorem 1 for Tobias
Hilgart and Volker Ziegler, *On a conjecture of Levesque and Waldschmidt* (`arXiv:2306.11331`),
together with strong (`s * t = 0`-free), real-root, complex-root, and non-vacuity variants.

## Main declarations

* `Papers.arxiv_2306_11331.lem_contradiction`: Lemma 10,
  establishing an explicit integer upper bound $\kappa(\varepsilon) \ge 3$ such that every
  solution $(x, y; n, s, t)$ with $n \ge 3$, $|y| \ge 2$, and `MainCondition ε s t` satisfies
  $n < \kappa$.
* `Papers.arxiv_2306_11331.thm_main_large_n`: effective large-$n$ bound bounding
  $\max(|x|, |y|, n, |s|, |t|) < \kappa$ for all solutions with $n \ge N(\varepsilon)$ by
  combining `lem_contradiction`, `lem_tau_bound`, `eq_logy_by_n`, and the unconditional root
  bound `lem_alphamax_uncond`.
* `Papers.arxiv_2306_11331.thm_main`: Theorem 1, combining
  `thm_main_large_n` for $n \ge N(\varepsilon)$ with `exists_bound_of_lt_threshold` for
  $3 \le n < N(\varepsilon)$ to obtain a uniform bound
  $\max(|x|, |y|, n, |s|, |t|) < \kappa(\varepsilon)$ over all solutions with $n \ge 3$,
  $|y| \ge 2$, $st \ne 0$, and `MainCondition ε s t`.
* `Papers.arxiv_2306_11331.thm_main_strong`: strong variant of `thm_main` without the
  $st \ne 0$ hypothesis, using $(s, t) \ne (0, 0)$ deduced directly from `MainCondition ε s t`.
* `Papers.arxiv_2306_11331.thm_main_of_real_roots`: root-factorization variant of Theorem 1
  over $\mathbb{R}$ for arbitrary unordered roots $(r_0, r_1, r_2) \in \mathbb{R}^3$ of $f_n$.
* `Papers.arxiv_2306_11331.thm_main_of_roots`: root-factorization variant of Theorem 1 over
  $\mathbb{C}$ for arbitrary unordered roots $(r_0, r_1, r_2) \in \mathbb{C}^3$ of $f_n$,
  reducing even permutations to `(s, t)` and odd permutations to `(s - t, -t)` via
  `thm_main_strong`.
* `Papers.arxiv_2306_11331.witness_thm_main`: concrete non-vacuity witness at
  $(\varepsilon, n, s, t, x, y) = (1 / 5, 3, 7, 11, 1, 0)$.

## Source correspondence

* Section 4, Lemma 10: `lem_contradiction`.
* Section 4, concluding paragraph: `thm_main_large_n`.
* Section 1, Theorem 1: `thm_main`, `thm_main_strong`,
  `thm_main_of_real_roots`, `thm_main_of_roots`, `witness_thm_main`.

## Formalization notes

Two proof-structure adjustments relative to `arXiv:2306.11331v1` are incorporated here while
preserving all theorem statements:
1. In the proof of Lemma 10, the source splits into cases for
   $(j, k, l)$ and $(u, v)$ and flips the sign of $\log |\beta_1 / \beta_2|$ when forming
   $\Lambda'$ in the later subcases; `lem_contradiction` handles all index configurations
   uniformly via `lambdaprime_int_coords` and `lambdaprime_ne_zero`, deducing that both integer
   coordinates of $\Lambda'$ vanish and contradicting $\Lambda' \ne 0$.
2. The concluding paragraph of Section 4 applies Lemma 9 and `\eqref{eq: logy-by-n}` directly
   once $n < \kappa$; `thm_main_large_n` tracks their effective threshold $N(\varepsilon)$
   explicitly, and `thm_main` closes the remaining finite range $3 \le n < N(\varepsilon)$ via
   `exists_bound_of_lt_threshold`.
-/

public section

namespace Papers.arxiv_2306_11331

/-! ### 1. Private Growth and Indexing Helpers -/

private lemma log_le_six_rpow_sixth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 6 : ℝ))
  rw [Real.log_rpow hx] at h1
  linarith

private lemma log_gt_three_and_log_log_gt_one_real {x : ℝ} (hx : 21 ≤ x) :
    (3 : ℝ) < Real.log x ∧ (1 : ℝ) < Real.log (Real.log x) := by
  have hx_pos : (0 : ℝ) < x := by linarith
  have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he3_lt : Real.exp 3 < x := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hsq : Real.exp 1 ^ 2 < (272 / 100 : ℝ) ^ 2 := by nlinarith
    have hcub : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 := by nlinarith
    linarith [show (272 / 100 : ℝ) ^ 3 < 21 by norm_num]
  have hlog3 : (3 : ℝ) < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr he3_lt
  exact ⟨hlog3, (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)⟩

private lemma log_poly_le_rpow_five_sixths {x : ℝ} (hx : 21 ≤ x) :
    Real.log x ^ 3 * Real.log (Real.log x) ^ 2 ≤ 6 ^ 5 * x ^ (5 / 6 : ℝ) := by
  have hx_pos : (0 : ℝ) < x := by linarith
  obtain ⟨hlog3, hll1⟩ := log_gt_three_and_log_log_gt_one_real hx
  have hll_le : Real.log (Real.log x) ≤ Real.log x := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log x by linarith)]
  have hlog_le : Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := log_le_six_rpow_sixth hx_pos
  have hll_sq : Real.log (Real.log x) ^ 2 ≤ Real.log x ^ 2 := by nlinarith
  have hprod : Real.log x ^ 3 * Real.log (Real.log x) ^ 2 ≤ Real.log x ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hll_sq (by positivity : 0 ≤ Real.log x ^ 3)
    linarith [show Real.log x ^ 3 * Real.log x ^ 2 = Real.log x ^ 5 by ring]
  have hpow5 : Real.log x ^ 5 ≤ (6 * x ^ (1 / 6 : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by linarith) hlog_le 5
  have hrpow : (6 * x ^ (1 / 6 : ℝ)) ^ 5 = 6 ^ 5 * x ^ (5 / 6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 6 : ℝ)) 5, ← Real.rpow_mul hx_pos.le]
    norm_num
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

private lemma prod_perm_fin3 {α : Type*} [CommMonoid α] (f : Fin 3 → α)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f j * f k * f l = f 0 * f 1 * f 2 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;> first | contradiction | ac_rfl

private lemma min_abs_beta_le_one {n s t x y : ℤ}
    (hF : |twistedThueForm n s t x y| = 1)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hmink : |beta n s t x y j| ≤ |beta n s t x y k|)
    (hminl : |beta n s t x y j| ≤ |beta n s t x y l|) :
    |beta n s t x y j| ≤ 1 := by
  have hprod : |beta n s t x y j| * |beta n s t x y k| * |beta n s t x y l| = 1 := by
    rw [← abs_mul, ← abs_mul, prod_perm_fin3 (beta n s t x y) hjk hjl hkl,
      ← twistedThueForm_eq_mul_beta, hF]
  have hcube : |beta n s t x y j| ^ 3 ≤ 1 := by
    have hnn : 0 ≤ |beta n s t x y j| := abs_nonneg _
    have h1 : |beta n s t x y j| * |beta n s t x y j| ≤
        |beta n s t x y j| * |beta n s t x y k| :=
      mul_le_mul_of_nonneg_left hmink hnn
    have h2 : |beta n s t x y j| * |beta n s t x y j| * |beta n s t x y j| ≤
        |beta n s t x y j| * |beta n s t x y k| * |beta n s t x y l| :=
      mul_le_mul h1 hminl hnn (by positivity)
    linarith [show |beta n s t x y j| ^ 3 =
      |beta n s t x y j| * |beta n s t x y j| * |beta n s t x y j| by ring]
  by_contra hgt
  push Not at hgt
  exact hcube.not_gt (one_lt_pow₀ hgt (by norm_num))

private lemma rpow_eta_lt_recip_diff {η : ℝ} (hη : 0 < η) {n : ℤ} (hn21 : 21 ≤ n)
    (hn_eta : Int.ceil (Real.exp (Real.log 2 / η)) + 1 ≤ n) :
    1 / (n : ℝ) ^ (1 + η) < 1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 := by
  have hn_ge21 : (21 : ℝ) ≤ n := by exact_mod_cast hn21
  have hn_pos : (0 : ℝ) < n := by linarith
  have hexp_lt : Real.exp (Real.log 2 / η) < (n : ℝ) := by
    have hceil := Int.le_ceil (Real.exp (Real.log 2 / η))
    have hge : ((Int.ceil (Real.exp (Real.log 2 / η)) + 1 : ℤ) : ℝ) ≤ n := by
      exact_mod_cast hn_eta
    push_cast at hge
    linarith only [hceil, hge]
  have hlog_gt : Real.log 2 / η < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt
  have hmul_gt : Real.log 2 < Real.log (n : ℝ) * η := by
    linarith only [(div_lt_iff₀ hη).mp hlog_gt]
  have htwo_lt : (2 : ℝ) < (n : ℝ) ^ η := by
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log zero_lt_two]
    exact Real.exp_lt_exp.mpr hmul_gt
  have hden_lt : 2 * (n : ℝ) < (n : ℝ) ^ (1 + η) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    nlinarith only [hn_pos, htwo_lt]
  have hinv_lt : 1 / (n : ℝ) ^ (1 + η) < 1 / (2 * (n : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) hden_lt
  have hhalf_le : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 := by
    have hdiff : 1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 - 1 / (2 * (n : ℝ)) =
        ((n : ℝ) - 4) / (2 * (n : ℝ) ^ 2) := by
      field_simp; ring
    have hnn : (0 : ℝ) ≤ ((n : ℝ) - 4) / (2 * (n : ℝ) ^ 2) :=
      div_nonneg (by linarith only [hn_ge21]) (by positivity)
    linarith only [hdiff, hnn]
  exact hinv_lt.trans_le hhalf_le

private lemma two_mul_coeff_div_le_one {C : ℝ} (hC : 0 < C) {n : ℤ} (hn21 : 21 ≤ n)
    (hn_van : Int.ceil ((2 * C * 6 ^ 5) ^ 6) + 1 ≤ n) :
    2 * (C * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2) / (n : ℝ) ≤ 1 := by
  have hn_ge21 : (21 : ℝ) ≤ n := by exact_mod_cast hn21
  have hn_pos : (0 : ℝ) < n := by linarith only [hn_ge21]
  set K : ℝ := 2 * C * 6 ^ 5
  have hK6_le : K ^ 6 ≤ (n : ℝ) := by
    have hceil := Int.le_ceil (K ^ 6)
    have hge : ((Int.ceil (K ^ 6) + 1 : ℤ) : ℝ) ≤ n := by exact_mod_cast hn_van
    push_cast at hge
    linarith only [hceil, hge]
  have hK_le : K ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (Real.rpow_nonneg hn_pos.le _) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact hK6_le
  have hpoly := log_poly_le_rpow_five_sixths hn_ge21
  have h1 : 2 * (C * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2) ≤
      K * (n : ℝ) ^ (5 / 6 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 2 * C by positivity)
    have hl : 2 * C * (Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2) =
        2 * (C * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2) := by ring
    have hr : 2 * C * (6 ^ 5 * (n : ℝ) ^ (5 / 6 : ℝ)) = K * (n : ℝ) ^ (5 / 6 : ℝ) := by
      dsimp only [K]; ring
    linarith only [hmul, hl, hr]
  have h2 : K * (n : ℝ) ^ (5 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hn_pos.le _)
  have h3 : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  exact (div_le_one hn_pos).mpr (by linarith only [h1, h2, h3])

/-! ### 2. Upper Bound on the Parameter `n` -/

/-- For every `ε > 0`, there exists an explicit integer bound `κ ≥ 3` such that every integer
solution `(x, y, n, s, t)` of `|twistedThueForm n s t x y| = 1` with `n ≥ 3`, `|y| ≥ 2`, and
`MainCondition ε s t` satisfies `n < κ`. -/
theorem lem_contradiction {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℤ, 3 ≤ κ ∧ ∀ {n s t x y : ℤ},
      3 ≤ n → MainCondition ε s t → |twistedThueForm n s t x y| = 1 → 2 ≤ |y| →
      n < κ := by
  obtain ⟨c₁, η, _, hc₁_pos, hc₁_lt, hη_pos, _, hτ_ge, _⟩ := lem_alphadiff hε
  obtain ⟨N₂, _, hΛ'⟩ := eq_lambdaprime hε hc₁_pos hc₁_lt
  obtain ⟨c₃, hc₃_pos, htau⟩ := lem_tau_bound hε
  obtain ⟨c₅, hc₅_pos, hcoeff⟩ := eq_coeff_by_n hε
  set C : ℝ := 3 * (c₅ + c₃)
  have hC_pos : 0 < C := by positivity
  set N_eta : ℤ := Int.ceil (Real.exp (Real.log 2 / η)) + 1
  set N_van : ℤ := Int.ceil ((2 * C * 6 ^ 5) ^ 6) + 1
  set κ : ℤ := max 21 (max N₂ (max N_eta N_van))
  refine ⟨κ, by omega, fun {n s t x y} hn3 hcond hF hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hn21 : 21 ≤ n := by omega
  have hnN₂ : N₂ ≤ n := by omega
  have hn_eta : N_eta ≤ n := by omega
  have hn_van : N_van ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_ge21 : (21 : ℝ) ≤ n := by exact_mod_cast hn21
  have hn_pos : (0 : ℝ) < n := by linarith only [hn_ge21]
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn_ge21]
  have hτ3 : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
  have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ3; omega
  obtain ⟨j, k, l, hjk, hjl, hkl, hmink, hminl⟩ := exists_min_fin3 (fun i ↦ |beta n s t x y i|)
  obtain ⟨ε₀, a, b, hε₀, hβ₀, hβ₁, hβ₂⟩ := beta_unit_zpow hn2 hF
  obtain ⟨A, B, hΛ'_eq, hAB_le⟩ := lambdaprime_int_coords hn2 hjk hjl hkl hε₀ hβ₀ hβ₁ hβ₂
  have hΛ'_ne := lambdaprime_ne_zero hn2 hst hF hy hjk hjl hkl hmink hminl
  have hΛ'_ub := hΛ' hnN₂ hcond hF hy hjk hjl hkl hmink hminl
  rw [hΛ'_eq] at hΛ'_ub
  have hAB_form : |((A : ℝ) * Real.log (root₀ n) + (B : ℝ) * Real.log |root₂ n|)| <
      1 / (n : ℝ) ^ (1 + η) := by
    have hrpow_le : (n : ℝ) ^ (1 + η) ≤ (n : ℝ) ^ ((c₁ / 2) * (tau s t : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (hτ_ge hcond)
    exact hΛ'_ub.trans_le (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) hrpow_le)
  obtain ⟨hlogn3, hll1⟩ := log_gt_three_and_log_log_gt_one_real hn_ge21
  have hB_lt : |(B : ℝ)| < C * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2 := by
    have hab := hcoeff hn3 hcond hF hy hε₀ hβ₀
    have hτ_lt := htau hn3 hcond hF hy
    have hln_le : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 3 := by
      have hsq : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith only [hlogn3]
      nlinarith only [hlogn3, hsq]
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (n : ℝ)) ^ 2 := by
      nlinarith only [hll1]
    have hprod_le : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul hln_le hll_le (by linarith only [hll1]) (by positivity)
    have hτ_le : (tau s t : ℝ) < c₃ * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hprod_le hc₃_pos.le
      linarith only [hτ_lt, hmul,
        show c₃ * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) =
          c₃ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) by ring,
        show c₃ * (Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2) =
          c₃ * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2 by ring]
    have hB_max : |(B : ℝ)| ≤ max |(A : ℝ)| |(B : ℝ)| := le_max_right _ _
    dsimp only [C]
    linarith only [hB_max, hAB_le, hab, hτ_le]
  obtain ⟨⟨hlog0_gt, _⟩, _, ⟨hlog2_gt, hlog2_lt⟩⟩ := cor_root_logs_repaired hn3
  have hlog0_pos : 0 < Real.log (root₀ n) := by linarith only [hlogn3, hlog0_gt]
  have hlog2_pos : 0 < Real.log |root₂ n| := by
    have hlt := root₂_lt_neg_one hn2
    exact Real.log_pos (by rw [abs_of_neg (by linarith only [hlt])]; linarith only [hlt])
  have hlog2_2n : Real.log |root₂ n| < 2 / (n : ℝ) := by
    have hinv2 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by nlinarith only [hn_ge21])
    linarith only [hlog2_lt, hinv2, show 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) by ring]
  have hη_lt : 1 / (n : ℝ) ^ (1 + η) < 1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 :=
    rpow_eta_lt_recip_diff hη_pos hn21 hn_eta
  have hη_lt_one : 1 / (n : ℝ) ^ (1 + η) < 1 := by
    have h1n : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn1
    have h2n2 : (0 : ℝ) < 2 / (n : ℝ) ^ 2 := by positivity
    linarith only [hη_lt, h1n, h2n2]
  have hA0 : A = 0 := by
    by_contra hA
    have hA1 : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
    have hA_ge : Real.log (n : ℝ) < |(A : ℝ) * Real.log (root₀ n)| := by
      rw [abs_mul, abs_of_pos hlog0_pos]
      nlinarith only [hA1, hlog0_gt, hlog0_pos]
    have htri : |(A : ℝ) * Real.log (root₀ n)| ≤
        |((A : ℝ) * Real.log (root₀ n) + (B : ℝ) * Real.log |root₂ n|)| +
          |(B : ℝ)| * Real.log |root₂ n| := by
      have hsub := abs_sub ((A : ℝ) * Real.log (root₀ n) + (B : ℝ) * Real.log |root₂ n|)
        ((B : ℝ) * Real.log |root₂ n|)
      rwa [add_sub_cancel_right, abs_mul (B : ℝ), abs_of_pos hlog2_pos] at hsub
    have hB_term : |(B : ℝ)| * Real.log |root₂ n| ≤
        2 * (C * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by
      calc |(B : ℝ)| * Real.log |root₂ n|
          ≤ |(B : ℝ)| * (2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2_2n.le (abs_nonneg _)
        _ ≤ (C * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2) * (2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hB_lt.le (by positivity)
        _ = 2 * (C * Real.log (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by
            ring
    have hvan := two_mul_coeff_div_le_one hC_pos hn21 hn_van
    linarith only [hlogn3, hA_ge, htri, hAB_form, hη_lt_one, hB_term, hvan]
  have hB0 : B = 0 := by
    by_contra hB
    have hB1 : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
    rw [hA0, Int.cast_zero, zero_mul, zero_add, abs_mul, abs_of_pos hlog2_pos] at hAB_form
    have hge : Real.log |root₂ n| ≤ |(B : ℝ)| * Real.log |root₂ n| := by
      nlinarith only [hB1, hlog2_pos]
    linarith only [hlog2_gt, hge, hAB_form, hη_lt]
  apply hΛ'_ne
  rw [hΛ'_eq, hA0, hB0]
  simp

/-! ### 3. Large-`n` Bound and Main Finiteness Theorem -/

/-- Effective large-`n` bound: for every `ε > 0`, there exist `N ≥ 3` and `κ > 0` such that every
integer solution `(x, y, n, s, t)` of `|twistedThueForm n s t x y| = 1` with `N ≤ n`, `|y| ≥ 2`,
and `MainCondition ε s t` satisfies
`max |x| (max |y| (max n (max |s| |t|))) < κ`. -/
theorem thm_main_large_n {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℤ) (κ : ℝ), 3 ≤ N ∧ 0 < κ ∧ ∀ {x y n s t : ℤ},
      N ≤ n →
      |twistedThueForm n s t x y| = 1 →
      2 ≤ |y| →
      MainCondition ε s t →
      max |(x : ℝ)| (max |(y : ℝ)| (max (n : ℝ) (max |(s : ℝ)| |(t : ℝ)|))) < κ := by
  obtain ⟨κ₀, _, hcontra⟩ := lem_contradiction hε
  obtain ⟨c₃, hc₃_pos, htau⟩ := lem_tau_bound hε
  obtain ⟨c₄, hc₄_pos, hlogy⟩ := eq_logy_by_n hε
  set N : ℤ := 21
  set M_n : ℝ := max (κ₀ : ℝ) 21
  have hMn21 : (21 : ℝ) ≤ M_n := le_max_right _ _
  have hMn_pos : 0 < M_n := by linarith only [hMn21]
  set M_τ : ℝ := c₃ * Real.log M_n * Real.log (Real.log M_n)
  set L_y : ℝ := c₄ * Real.log M_n ^ 4 * Real.log (Real.log M_n) ^ 2
  set M_y : ℝ := Real.exp L_y
  set M_x : ℝ := 1 + M_n ^ (3 * M_τ) * M_y
  set κ : ℝ := max M_x (max M_y (max M_n M_τ))
  refine ⟨N, κ, by omega, lt_of_lt_of_le (by positivity : 0 < M_x) (le_max_left _ _),
    fun {x y n s t} hn hF hy hcond ↦ ?_⟩
  have hn21 : 21 ≤ n := by omega
  have hn_ge21 : (21 : ℝ) ≤ n := by exact_mod_cast hn21
  have hn_pos : (0 : ℝ) < n := by linarith only [hn_ge21]
  have hn_lt_κ₀ : n < κ₀ := hcontra (by omega) hcond hF hy
  have hn_lt_Mn : (n : ℝ) < M_n :=
    lt_of_lt_of_le (by exact_mod_cast hn_lt_κ₀) (le_max_left _ _)
  obtain ⟨hlogn3, hlln1⟩ := log_gt_three_and_log_log_gt_one_real hn_ge21
  have hlog_lt : Real.log (n : ℝ) < Real.log M_n := Real.log_lt_log hn_pos hn_lt_Mn
  have hll_lt : Real.log (Real.log (n : ℝ)) < Real.log (Real.log M_n) :=
    Real.log_lt_log (by linarith only [hlogn3]) hlog_lt
  have hτ_lt : (tau s t : ℝ) < M_τ := by
    have h1 := htau (by omega) hcond hF hy
    have h2 := mul_lt_mul'' hlog_lt hll_lt (by linarith only [hlogn3]) (by linarith only [hlln1])
    have h3 := mul_lt_mul_of_pos_left h2 hc₃_pos
    dsimp only [M_τ]
    linarith only [h1, h3,
      show c₃ * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) =
        c₃ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) by ring,
      show c₃ * (Real.log M_n * Real.log (Real.log M_n)) =
        c₃ * Real.log M_n * Real.log (Real.log M_n) by ring]
  have hst_lt : max |(s : ℝ)| |(t : ℝ)| < M_τ := by rwa [← cast_tau_eq_max]
  have hy_lt : |(y : ℝ)| < M_y := by
    have h1 := hlogy (by omega) hcond hF hy
    have hlog4 := pow_lt_pow_left₀ hlog_lt (by linarith only [hlogn3]) (by norm_num : 4 ≠ 0)
    have hll2 := pow_lt_pow_left₀ hll_lt (by linarith only [hlln1]) (by norm_num : 2 ≠ 0)
    have hprod := mul_lt_mul'' hlog4 hll2 (by positivity) (by positivity)
    have hmul := mul_lt_mul_of_pos_left hprod hc₄_pos
    have hlogy_lt : Real.log |(y : ℝ)| < L_y := by
      dsimp only [L_y]
      linarith only [h1, hmul,
        show c₄ * (Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2) =
          c₄ * Real.log (n : ℝ) ^ 4 * Real.log (Real.log (n : ℝ)) ^ 2 by ring,
        show c₄ * (Real.log M_n ^ 4 * Real.log (Real.log M_n) ^ 2) =
          c₄ * Real.log M_n ^ 4 * Real.log (Real.log M_n) ^ 2 by ring]
    have hy_pos : (0 : ℝ) < |(y : ℝ)| := by
      have : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
      linarith only [this]
    rw [← Real.exp_log hy_pos]
    exact Real.exp_lt_exp.mpr hlogy_lt
  have hx_lt : |(x : ℝ)| < M_x := by
    obtain ⟨j, k, l, hjk, hjl, hkl, hmink, hminl⟩ := exists_min_fin3 (fun i ↦ |beta n s t x y i|)
    have hβj_le : |beta n s t x y j| ≤ 1 := min_abs_beta_le_one hF hjk hjl hkl hmink hminl
    have hαj_le : |alpha n s t j| ≤ M_n ^ (3 * M_τ) := by
      have hmax := (lem_alphamax_uncond (n := n) (by omega) s t).2
      have hj_le : |alpha n s t j| ≤
          max |alpha n s t 0| (max |alpha n s t 1| |alpha n s t 2|) := by
        fin_cases j
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      have hbase : (n : ℝ) ^ (3 * (tau s t : ℝ)) ≤ M_n ^ (3 * (tau s t : ℝ)) :=
        Real.rpow_le_rpow hn_pos.le hn_lt_Mn.le (by positivity)
      have hexp : M_n ^ (3 * (tau s t : ℝ)) ≤ M_n ^ (3 * M_τ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hMn21]) (by linarith only [hτ_lt])
      exact hj_le.trans (hmax.trans (hbase.trans hexp))
    have hx_eq : (x : ℝ) = beta n s t x y j + alpha n s t j * (y : ℝ) := by
      rw [beta_def]; ring
    have hx_tri : |(x : ℝ)| ≤ |beta n s t x y j| + |alpha n s t j| * |(y : ℝ)| := by
      rw [hx_eq, ← abs_mul]
      exact abs_add_le _ _
    have hprod_lt : |alpha n s t j| * |(y : ℝ)| < M_n ^ (3 * M_τ) * M_y :=
      (mul_le_mul_of_nonneg_right hαj_le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hy_lt (Real.rpow_pos_of_pos hMn_pos _))
    dsimp only [M_x]
    linarith only [hx_tri, hβj_le, hprod_lt]
  exact max_lt (hx_lt.trans_le (le_max_left _ _))
    (max_lt (hy_lt.trans_le ((le_max_left _ _).trans (le_max_right _ _)))
      (max_lt (hn_lt_Mn.trans_le
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
        (hst_lt.trans_le
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))))

/-- Main finiteness theorem for twisted cubic Thue equations: for every `ε > 0`, there exists
`κ > 0` such that every integer solution `(x, y, n, s, t)` of `|twistedThueForm n s t x y| = 1`
with `|y| ≥ 2`, `n ≥ 3`, `s * t ≠ 0`, and `MainCondition ε s t` satisfies
`max |x| (max |y| (max n (max |s| |t|))) < κ`. -/
theorem thm_main {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {x y n s t : ℤ},
      |twistedThueForm n s t x y| = 1 →
      2 ≤ |y| →
      3 ≤ n →
      s * t ≠ 0 →
      MainCondition ε s t →
      max |(x : ℝ)| (max |(y : ℝ)| (max (n : ℝ) (max |(s : ℝ)| |(t : ℝ)|))) < κ := by
  obtain ⟨N, κ_large, _, hκ_large_pos, hlarge⟩ := thm_main_large_n hε
  obtain ⟨κ_small, _, hsmall⟩ := exists_bound_of_lt_threshold N
  refine ⟨max κ_large κ_small, lt_of_lt_of_le hκ_large_pos (le_max_left _ _),
    fun {x y n s t} hF hy hn hst hcond ↦ ?_⟩
  rcases le_or_gt N n with hNn | hnN
  · exact (hlarge hNn hF hy hcond).trans_le (le_max_left _ _)
  · exact (hsmall hn hnN hF hy (Or.inl (left_ne_zero_of_mul hst))).trans_le (le_max_right _ _)

/-- Strong finiteness theorem for twisted cubic Thue equations without the `s * t ≠ 0`
hypothesis: for every `ε > 0`, there exists `κ > 0` such that every integer solution
`(x, y, n, s, t)` of `|twistedThueForm n s t x y| = 1` with `|y| ≥ 2`, `n ≥ 3`, and
`MainCondition ε s t` satisfies `max |x| (max |y| (max n (max |s| |t|))) < κ`. -/
theorem thm_main_strong {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {x y n s t : ℤ},
      |twistedThueForm n s t x y| = 1 →
      2 ≤ |y| →
      3 ≤ n →
      MainCondition ε s t →
      max |(x : ℝ)| (max |(y : ℝ)| (max (n : ℝ) (max |(s : ℝ)| |(t : ℝ)|))) < κ := by
  obtain ⟨N, κ_large, _, hκ_large_pos, hlarge⟩ := thm_main_large_n hε
  obtain ⟨κ_small, _, hsmall⟩ := exists_bound_of_lt_threshold N
  refine ⟨max κ_large κ_small, lt_of_lt_of_le hκ_large_pos (le_max_left _ _),
    fun {x y n s t} hF hy hn hcond ↦ ?_⟩
  have hτ3 : 3 ≤ tau s t := three_le_tau_of_mainCondition hε hcond
  have hst : s ≠ 0 ∨ t ≠ 0 := by rw [tau_def] at hτ3; omega
  rcases le_or_gt N n with hNn | hnN
  · exact (hlarge hNn hF hy hcond).trans_le (le_max_left _ _)
  · exact (hsmall hn hnN hF hy hst).trans_le (le_max_right _ _)

/-! ### 4. Unordered Root-Factorization Variants and Non-Vacuity Witness -/

private lemma zpow_sub_mul_neg_zpow {α : Type*} [Field α] {a b c : α} (habc : a * b * c = 1)
    (s t : ℤ) :
    a ^ (s - t) * b ^ (-t) = a ^ s * c ^ t := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (habc ▸ one_ne_zero))
  have hab : a * b = c⁻¹ := eq_inv_of_mul_eq_one_left habc
  rw [sub_eq_add_neg, zpow_add₀ ha, mul_assoc, ← mul_zpow, hab, inv_zpow, zpow_neg, inv_inv]

private lemma roots_cubic_prod (a b c : ℂ) :
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c)).roots = (a ::ₘ b ::ₘ {c} : Multiset ℂ) := by
  have ha : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hb : Polynomial.X - Polynomial.C b ≠ 0 := Polynomial.X_sub_C_ne_zero b
  have hc : Polynomial.X - Polynomial.C c ≠ 0 := Polynomial.X_sub_C_ne_zero c
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero ha hb) hc),
    Polynomial.roots_mul (mul_ne_zero ha hb),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.singleton_add, Multiset.cons_add]

private lemma multiset_two_eq {α : Type*} {r₁ r₂ a b : α}
    (h : (r₁ ::ₘ {r₂} : Multiset α) = a ::ₘ {b}) :
    (r₁ = a ∧ r₂ = b) ∨ (r₁ = b ∧ r₂ = a) := by
  have hmem : r₁ ∈ a ::ₘ {b} := h ▸ Multiset.mem_cons_self r₁ {r₂}
  rcases Multiset.mem_cons.mp hmem with rfl | hmem'
  · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩
  · obtain rfl := Multiset.mem_singleton.mp hmem'
    have hpair : (a ::ₘ {r₁} : Multiset α) = r₁ ::ₘ {a} := Multiset.pair_comm a r₁
    rw [hpair] at h
    exact Or.inr ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩

private lemma multiset_three_even_or_odd {α : Type*} {r₀ r₁ r₂ a b c : α}
    (h : (r₀ ::ₘ r₁ ::ₘ {r₂} : Multiset α) = a ::ₘ b ::ₘ {c}) :
    ((r₀ = a ∧ r₁ = b ∧ r₂ = c) ∨ (r₀ = b ∧ r₁ = c ∧ r₂ = a) ∨
      (r₀ = c ∧ r₁ = a ∧ r₂ = b)) ∨
    ((r₀ = a ∧ r₁ = c ∧ r₂ = b) ∨ (r₀ = b ∧ r₁ = a ∧ r₂ = c) ∨
      (r₀ = c ∧ r₁ = b ∧ r₂ = a)) := by
  have hmem : r₀ ∈ a ::ₘ b ::ₘ {c} := h ▸ Multiset.mem_cons_self r₀ (r₁ ::ₘ {r₂})
  rcases Multiset.mem_cons.mp hmem with rfl | hmem'
  · rcases multiset_two_eq ((Multiset.cons_inj_right _).mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rcases Multiset.mem_cons.mp hmem' with rfl | hmem''
    · have hswap : (a ::ₘ r₀ ::ₘ {c} : Multiset α) = r₀ ::ₘ a ::ₘ {c} :=
        Multiset.cons_swap a r₀ {c}
      rw [hswap] at h
      rcases multiset_two_eq ((Multiset.cons_inj_right _).mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · obtain rfl := Multiset.mem_singleton.mp hmem''
      have hpair : (b ::ₘ {r₀} : Multiset α) = r₀ ::ₘ {b} := Multiset.pair_comm b r₀
      have hswap : (a ::ₘ r₀ ::ₘ {b} : Multiset α) = r₀ ::ₘ a ::ₘ {b} :=
        Multiset.cons_swap a r₀ {b}
      rw [hpair, hswap] at h
      rcases multiset_two_eq ((Multiset.cons_inj_right _).mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

private lemma abs_twistedThueForm_of_complex {n s t x y : ℤ}
    (hnorm : ‖((x : ℂ) - (root₀ n : ℂ) ^ s * (root₁ n : ℂ) ^ t * (y : ℂ)) *
      ((x : ℂ) - (root₁ n : ℂ) ^ s * (root₂ n : ℂ) ^ t * (y : ℂ)) *
      ((x : ℂ) - (root₂ n : ℂ) ^ s * (root₀ n : ℂ) ^ t * (y : ℂ))‖ = 1) :
    |twistedThueForm n s t x y| = 1 := by
  have hcast : ((twistedThueForm n s t x y : ℝ) : ℂ) =
      ((x : ℂ) - (root₀ n : ℂ) ^ s * (root₁ n : ℂ) ^ t * (y : ℂ)) *
      ((x : ℂ) - (root₁ n : ℂ) ^ s * (root₂ n : ℂ) ^ t * (y : ℂ)) *
      ((x : ℂ) - (root₂ n : ℂ) ^ s * (root₀ n : ℂ) ^ t * (y : ℂ)) := by
    rw [twistedThueForm_def]
    push_cast
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, hnorm]

private lemma odd_perm_form_eq_complex {n : ℤ} (hn : 2 ≤ n) (s t x y : ℤ) :
    ((x : ℂ) - (root₀ n : ℂ) ^ s * (root₂ n : ℂ) ^ t * (y : ℂ)) *
      ((x : ℂ) - (root₂ n : ℂ) ^ s * (root₁ n : ℂ) ^ t * (y : ℂ)) *
      ((x : ℂ) - (root₁ n : ℂ) ^ s * (root₀ n : ℂ) ^ t * (y : ℂ)) =
    ((twistedThueForm n (s - t) (-t) x y : ℝ) : ℂ) := by
  set l₀ : ℂ := (root₀ n : ℂ)
  set l₁ : ℂ := (root₁ n : ℂ)
  set l₂ : ℂ := (root₂ n : ℂ)
  have h012 : l₀ * l₁ * l₂ = 1 := by
    dsimp only [l₀, l₁, l₂]
    exact_mod_cast root_prod_eq_one hn
  have h120 : l₁ * l₂ * l₀ = 1 := by linear_combination h012
  have h201 : l₂ * l₀ * l₁ = 1 := by linear_combination h012
  have e0 : l₀ ^ (s - t) * l₁ ^ (-t) = l₀ ^ s * l₂ ^ t := zpow_sub_mul_neg_zpow h012 s t
  have e1 : l₁ ^ (s - t) * l₂ ^ (-t) = l₁ ^ s * l₀ ^ t := zpow_sub_mul_neg_zpow h120 s t
  have e2 : l₂ ^ (s - t) * l₀ ^ (-t) = l₂ ^ s * l₁ ^ t := zpow_sub_mul_neg_zpow h201 s t
  rw [twistedThueForm_def]
  push_cast
  rw [← e0, ← e1, ← e2]
  ring

private lemma thue_eq_one_or_skew_of_roots {n s t x y : ℤ} (hn : 2 ≤ n) {r₀ r₁ r₂ : ℂ}
    (hprod : (fPoly n).map (Int.castRingHom ℂ) =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂))
    (hform : ‖((x : ℂ) - r₀ ^ s * r₁ ^ t * (y : ℂ)) *
      ((x : ℂ) - r₁ ^ s * r₂ ^ t * (y : ℂ)) *
      ((x : ℂ) - r₂ ^ s * r₀ ^ t * (y : ℂ))‖ = 1) :
    |twistedThueForm n s t x y| = 1 ∨ |twistedThueForm n (s - t) (-t) x y| = 1 := by
  have hmap := congrArg (Polynomial.map Complex.ofRealHom)
    (PaperLib.NumberField.simplestCubic_map_eq_prod hn)
  rw [Polynomial.map_map,
    Subsingleton.elim (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)] at hmap
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C] at hmap
  rw [← fPoly_def, ← root₀_def, ← root₁_def, ← root₂_def] at hmap
  have hpoly : (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) =
      (Polynomial.X - Polynomial.C (root₀ n : ℂ)) *
        (Polynomial.X - Polynomial.C (root₁ n : ℂ)) *
        (Polynomial.X - Polynomial.C (root₂ n : ℂ)) :=
    hprod.symm.trans hmap
  have hroots : (r₀ ::ₘ r₁ ::ₘ {r₂} : Multiset ℂ) =
      ((root₀ n : ℂ) ::ₘ (root₁ n : ℂ) ::ₘ {(root₂ n : ℂ)}) := by
    rw [← roots_cubic_prod, ← roots_cubic_prod, hpoly]
  rcases multiset_three_even_or_odd hroots with
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · exact Or.inl (abs_twistedThueForm_of_complex hform)
  · refine Or.inl (abs_twistedThueForm_of_complex ?_)
    convert hform using 2
    ring
  · refine Or.inl (abs_twistedThueForm_of_complex ?_)
    convert hform using 2
    ring
  · rw [odd_perm_form_eq_complex hn, Complex.norm_real, Real.norm_eq_abs] at hform
    exact Or.inr hform
  · rw [show ((x : ℂ) - (root₁ n : ℂ) ^ s * (root₀ n : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (root₀ n : ℂ) ^ s * (root₂ n : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (root₂ n : ℂ) ^ s * (root₁ n : ℂ) ^ t * (y : ℂ)) =
        ((x : ℂ) - (root₀ n : ℂ) ^ s * (root₂ n : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (root₂ n : ℂ) ^ s * (root₁ n : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (root₁ n : ℂ) ^ s * (root₀ n : ℂ) ^ t * (y : ℂ)) by ring,
      odd_perm_form_eq_complex hn, Complex.norm_real, Real.norm_eq_abs] at hform
    exact Or.inr hform
  · rw [show ((x : ℂ) - (root₂ n : ℂ) ^ s * (root₁ n : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (root₁ n : ℂ) ^ s * (root₀ n : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (root₀ n : ℂ) ^ s * (root₂ n : ℂ) ^ t * (y : ℂ)) =
        ((x : ℂ) - (root₀ n : ℂ) ^ s * (root₂ n : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (root₂ n : ℂ) ^ s * (root₁ n : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (root₁ n : ℂ) ^ s * (root₀ n : ℂ) ^ t * (y : ℂ)) by ring,
      odd_perm_form_eq_complex hn, Complex.norm_real, Real.norm_eq_abs] at hform
    exact Or.inr hform

private lemma three_le_abs_int_cast {z : ℤ} (hz : (2 : ℝ) < |(z : ℝ)|) :
    (3 : ℝ) ≤ |(z : ℝ)| := by
  rw [← Int.cast_abs] at hz ⊢
  have hz' : (2 : ℤ) < |z| := Int.cast_lt.mp hz
  exact_mod_cast (by omega : (3 : ℤ) ≤ |z|)

private lemma mainCondition_skew {ε : ℝ} (hε : 0 < ε) {s t : ℤ} (hcond : MainCondition ε s t) :
    max |(s : ℝ)| |(t : ℝ)| ≤ 2 * max |((s - t : ℤ) : ℝ)| |((-t : ℤ) : ℝ)| ∧
    (MainCondition (ε / 2) (s - t) (-t) ∨
      ∃ k ∈ Finset.Icc 3 (Nat.floor (4 / ε)),
        k = tau (s - t) (-t) ∧ MainCondition (5 / (2 * (k : ℝ))) (s - t) (-t)) := by
  set s' : ℤ := s - t
  set t' : ℤ := -t
  have hst_le : max |(s : ℝ)| |(t : ℝ)| ≤ 2 * max |(s' : ℝ)| |(t' : ℝ)| := by
    have hs' : (s : ℝ) = (s' : ℝ) - (t' : ℝ) := by push_cast [s', t']; ring
    have ht' : (t : ℝ) = -(t' : ℝ) := by push_cast [t']; ring
    have hs_abs : |(s : ℝ)| ≤ 2 * max |(s' : ℝ)| |(t' : ℝ)| := by
      rw [hs']
      exact (abs_sub _ _).trans
        (by linarith [le_max_left |(s' : ℝ)| |(t' : ℝ)|, le_max_right |(s' : ℝ)| |(t' : ℝ)|])
    have ht_abs : |(t : ℝ)| ≤ 2 * max |(s' : ℝ)| |(t' : ℝ)| := by
      rw [ht', abs_neg]
      linarith [le_max_right |(s' : ℝ)| |(t' : ℝ)|, abs_nonneg (t' : ℝ)]
    exact max_le hs_abs ht_abs
  refine ⟨hst_le, ?_⟩
  have hs't'_le : max |(s' : ℝ)| |(t' : ℝ)| ≤ 2 * max |(s : ℝ)| |(t : ℝ)| := by
    have hs_abs : |(s' : ℝ)| ≤ 2 * max |(s : ℝ)| |(t : ℝ)| := by
      push_cast [s']
      exact (abs_sub _ _).trans
        (by linarith [le_max_left |(s : ℝ)| |(t : ℝ)|, le_max_right |(s : ℝ)| |(t : ℝ)|])
    have ht_abs : |(t' : ℝ)| ≤ 2 * max |(s : ℝ)| |(t : ℝ)| := by
      push_cast [t']
      rw [abs_neg]
      linarith [le_max_right |(s : ℝ)| |(t : ℝ)|, abs_nonneg (t : ℝ)]
    exact max_le hs_abs ht_abs
  have hL_eq :
      min |(2 * s' - t' : ℝ)| (min |(2 * t' - s' : ℝ)| |(s' + t' : ℝ)|) =
        min |(2 * s - t : ℝ)| (min |(2 * t - s : ℝ)| |(s + t : ℝ)|) := by
    have h1 : (2 * s' - t' : ℝ) = (2 * s - t : ℝ) := by push_cast [s', t']; ring
    have h2 : |(2 * t' - s' : ℝ)| = |(s + t : ℝ)| := by
      have heq : (2 * t' - s' : ℝ) = -(s + t : ℝ) := by push_cast [s', t']; ring
      rw [heq, abs_neg]
    have h3 : |(s' + t' : ℝ)| = |(2 * t - s : ℝ)| := by
      have heq : (s' + t' : ℝ) = -(2 * t - s : ℝ) := by push_cast [s', t']; ring
      rw [heq, abs_neg]
    rw [h1, h2, h3, min_comm |(s + t : ℝ)| |(2 * t - s : ℝ)|]
  rw [mainCondition_def] at hcond
  have h2_lt_L : (2 : ℝ) < min |(2 * s - t : ℝ)| (min |(2 * t - s : ℝ)| |(s + t : ℝ)|) :=
    hcond.1.trans hcond.2
  have h3_le_L : (3 : ℝ) ≤ min |(2 * s - t : ℝ)| (min |(2 * t - s : ℝ)| |(s + t : ℝ)|) := by
    rw [lt_min_iff, lt_min_iff] at h2_lt_L
    rw [le_min_iff, le_min_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h := three_le_abs_int_cast (z := 2 * s - t) (by push_cast; exact h2_lt_L.1)
      push_cast at h; exact h
    · have h := three_le_abs_int_cast (z := 2 * t - s) (by push_cast; exact h2_lt_L.2.1)
      push_cast at h; exact h
    · have h := three_le_abs_int_cast (z := s + t) (by push_cast; exact h2_lt_L.2.2)
      push_cast at h; exact h
  have hL'_le_tau :
      min |(2 * s' - t' : ℝ)| (min |(2 * t' - s' : ℝ)| |(s' + t' : ℝ)|) ≤
        (tau s' t' : ℝ) := by
    rw [cast_tau_eq_max]
    exact min_linear_le_max_abs (s' : ℝ) (t' : ℝ)
  have hτ'3 : 3 ≤ tau s' t' := by
    have : (3 : ℝ) ≤ (tau s' t' : ℝ) := by linarith only [h3_le_L, hL_eq, hL'_le_tau]
    exact_mod_cast this
  by_cases hgt : (2 : ℝ) < (ε / 2) * (tau s' t' : ℝ)
  · left
    rw [mainCondition_def, ← cast_tau_eq_max, hL_eq]
    refine ⟨hgt, ?_⟩
    have hmul1 : (ε / 2) * max |(s' : ℝ)| |(t' : ℝ)| ≤
        (ε / 2) * (2 * max |(s : ℝ)| |(t : ℝ)|) :=
      mul_le_mul_of_nonneg_left hs't'_le (by positivity)
    have hmul2 : (ε / 2) * (2 * max |(s : ℝ)| |(t : ℝ)|) =
        ε * max |(s : ℝ)| |(t : ℝ)| := by ring
    rw [cast_tau_eq_max]
    linarith only [hmul1, hmul2, hcond.2]
  · right
    have hle : (ε / 2) * (tau s' t' : ℝ) ≤ 2 := le_of_not_gt hgt
    have hfloor : tau s' t' ≤ Nat.floor (4 / ε) := by
      rw [Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 4 / ε), le_div_iff₀ hε]
      linarith only [hle]
    refine ⟨tau s' t', Finset.mem_Icc.mpr ⟨hτ'3, hfloor⟩, rfl, ?_⟩
    rw [mainCondition_def, ← cast_tau_eq_max, hL_eq]
    have hk_pos : (0 : ℝ) < (tau s' t' : ℝ) := by exact_mod_cast (by omega : 0 < tau s' t')
    have hmul : (5 / (2 * (tau s' t' : ℝ))) * (tau s' t' : ℝ) = 5 / 2 := by
      field_simp
    rw [hmul]
    exact ⟨by norm_num, by linarith only [h3_le_L]⟩

private noncomputable def boundOfEps (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (thm_main_strong h) else 1

private lemma boundOfEps_pos {ε : ℝ} (hε : 0 < ε) : 0 < boundOfEps ε := by
  rw [boundOfEps, dite_eq_left hε]
  exact (Classical.choose_spec (thm_main_strong hε)).1

private lemma boundOfEps_spec {ε : ℝ} (hε : 0 < ε) {x y n s t : ℤ}
    (hF : |twistedThueForm n s t x y| = 1) (hy : 2 ≤ |y|) (hn : 3 ≤ n)
    (hcond : MainCondition ε s t) :
    max |(x : ℝ)| (max |(y : ℝ)| (max (n : ℝ) (max |(s : ℝ)| |(t : ℝ)|))) <
      boundOfEps ε := by
  rw [boundOfEps, dite_eq_left hε]
  exact (Classical.choose_spec (thm_main_strong hε)).2 hF hy hn hcond

private lemma exists_bound_of_complex_roots {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {x y n s t : ℤ} {r₀ r₁ r₂ : ℂ},
      (fPoly n).map (Int.castRingHom ℂ) =
        (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
          (Polynomial.X - Polynomial.C r₂) →
      ‖((x : ℂ) - r₀ ^ s * r₁ ^ t * (y : ℂ)) *
        ((x : ℂ) - r₁ ^ s * r₂ ^ t * (y : ℂ)) *
        ((x : ℂ) - r₂ ^ s * r₀ ^ t * (y : ℂ))‖ = 1 →
      2 ≤ |y| →
      3 ≤ n →
      s * t ≠ 0 →
      MainCondition ε s t →
      max |(x : ℝ)| (max |(y : ℝ)| (max (n : ℝ) (max |(s : ℝ)| |(t : ℝ)|))) < κ := by
  set M : ℝ := (Finset.Icc 3 (Nat.floor (4 / ε))).fold max (1 : ℝ)
    fun k : ℕ ↦ boundOfEps (5 / (2 * (k : ℝ)))
  set κ₁ : ℝ := max (boundOfEps ε) (max (boundOfEps (ε / 2)) M)
  have hκ₁_pos : 0 < κ₁ := lt_of_lt_of_le (boundOfEps_pos hε) (le_max_left _ _)
  refine ⟨2 * κ₁, by linarith only [hκ₁_pos],
    fun {x y n s t r₀ r₁ r₂} hprod hform hy hn _ hcond ↦ ?_⟩
  rcases thue_eq_one_or_skew_of_roots (by omega : 2 ≤ n) hprod hform with hF | hF_skew
  · have hlt := boundOfEps_spec hε hF hy hn hcond
    have hle : boundOfEps ε ≤ κ₁ := le_max_left _ _
    linarith only [hlt, hle, hκ₁_pos]
  · obtain ⟨hst_le, hskew⟩ := mainCondition_skew hε hcond
    have hlt_skew :
        max |(x : ℝ)| (max |(y : ℝ)|
          (max (n : ℝ) (max |((s - t : ℤ) : ℝ)| |((-t : ℤ) : ℝ)|))) < κ₁ := by
      rcases hskew with hcond_half | ⟨k, hk_mem, _, hcond_k⟩
      · have hlt := boundOfEps_spec (by positivity : 0 < ε / 2) hF_skew hy hn hcond_half
        have hle : boundOfEps (ε / 2) ≤ κ₁ :=
          (le_max_left _ _).trans (le_max_right _ _)
        exact hlt.trans_le hle
      · have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk_mem).1
        have hk_pos : 0 < (5 : ℝ) / (2 * (k : ℝ)) := by positivity
        have hlt := boundOfEps_spec hk_pos hF_skew hy hn hcond_k
        have hle_M : boundOfEps (5 / (2 * (k : ℝ))) ≤ M :=
          (Finset.le_fold_max _).mpr (Or.inr ⟨k, hk_mem, le_rfl⟩)
        have hle_κ₁ : M ≤ κ₁ := (le_max_right _ _).trans (le_max_right _ _)
        exact hlt.trans_le (hle_M.trans hle_κ₁)
    have hx_lt : |(x : ℝ)| < 2 * κ₁ := by
      linarith only [le_max_left |(x : ℝ)|
        (max |(y : ℝ)| (max (n : ℝ) (max |((s - t : ℤ) : ℝ)| |((-t : ℤ) : ℝ)|))),
        hlt_skew, hκ₁_pos]
    have hy_lt : |(y : ℝ)| < 2 * κ₁ := by
      have h1 := (le_max_left |(y : ℝ)| (max (n : ℝ) (max |((s -
        t : ℤ) : ℝ)| |((-t : ℤ) : ℝ)|))).trans
        (le_max_right |(x : ℝ)| _)
      linarith only [h1, hlt_skew, hκ₁_pos]
    have hn_lt : (n : ℝ) < 2 * κ₁ := by
      have h1 := ((le_max_left (n : ℝ) (max |((s - t : ℤ) : ℝ)| |((-t : ℤ) : ℝ)|)).trans
        (le_max_right |(y : ℝ)| _)).trans (le_max_right |(x : ℝ)| _)
      linarith only [h1, hlt_skew, hκ₁_pos]
    have hst_lt : max |(s : ℝ)| |(t : ℝ)| < 2 * κ₁ := by
      have h1 := ((le_max_right (n : ℝ) (max |((s - t : ℤ) : ℝ)| |((-t : ℤ) : ℝ)|)).trans
        (le_max_right |(y : ℝ)| _)).trans (le_max_right |(x : ℝ)| _)
      linarith only [hst_le, h1, hlt_skew]
    exact max_lt hx_lt (max_lt hy_lt (max_lt hn_lt hst_lt))

/-- Real-root variant of `thm_main`: for every `ε > 0`, there exists `κ > 0` bounding
`max |x| (max |y| (max n (max |s| |t|))) < κ` for every solution `(x, y, n, s, t)` over any
unordered triple `(r₀, r₁, r₂) ∈ ℝ^3` of roots factoring `fPoly n` over `ℝ`. -/
theorem thm_main_of_real_roots {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {x y n s t : ℤ} {r₀ r₁ r₂ : ℝ},
      (fPoly n).map (Int.castRingHom ℝ) =
        (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
          (Polynomial.X - Polynomial.C r₂) →
      |((x : ℝ) - r₀ ^ s * r₁ ^ t * (y : ℝ)) *
        ((x : ℝ) - r₁ ^ s * r₂ ^ t * (y : ℝ)) *
        ((x : ℝ) - r₂ ^ s * r₀ ^ t * (y : ℝ))| = 1 →
      2 ≤ |y| →
      3 ≤ n →
      s * t ≠ 0 →
      MainCondition ε s t →
      max |(x : ℝ)| (max |(y : ℝ)| (max (n : ℝ) (max |(s : ℝ)| |(t : ℝ)|))) < κ := by
  obtain ⟨κ, hκ_pos, hbound⟩ := exists_bound_of_complex_roots hε
  refine ⟨κ, hκ_pos, fun {x y n s t r₀ r₁ r₂} hprod hform hy hn hst hcond ↦ ?_⟩
  have hprodC : (fPoly n).map (Int.castRingHom ℂ) =
      (Polynomial.X - Polynomial.C (r₀ : ℂ)) * (Polynomial.X - Polynomial.C (r₁ : ℂ)) *
        (Polynomial.X - Polynomial.C (r₂ : ℂ)) := by
    have hmap := congrArg (Polynomial.map Complex.ofRealHom) hprod
    rw [Polynomial.map_map,
      Subsingleton.elim (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)] at hmap
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at hmap
    exact hmap
  have hformC : ‖((x : ℂ) - (r₀ : ℂ) ^ s * (r₁ : ℂ) ^ t * (y : ℂ)) *
      ((x : ℂ) - (r₁ : ℂ) ^ s * (r₂ : ℂ) ^ t * (y : ℂ)) *
      ((x : ℂ) - (r₂ : ℂ) ^ s * (r₀ : ℂ) ^ t * (y : ℂ))‖ = 1 := by
    set val : ℝ := ((x : ℝ) - r₀ ^ s * r₁ ^ t * (y : ℝ)) *
      ((x : ℝ) - r₁ ^ s * r₂ ^ t * (y : ℝ)) *
      ((x : ℝ) - r₂ ^ s * r₀ ^ t * (y : ℝ))
    have hvalC : ((val : ℝ) : ℂ) =
        ((x : ℂ) - (r₀ : ℂ) ^ s * (r₁ : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (r₁ : ℂ) ^ s * (r₂ : ℂ) ^ t * (y : ℂ)) *
        ((x : ℂ) - (r₂ : ℂ) ^ s * (r₀ : ℂ) ^ t * (y : ℂ)) := by
      simp only [val]
      push_cast
      rfl
    rw [← hvalC, Complex.norm_real, Real.norm_eq_abs]
    exact hform
  exact hbound hprodC hformC hy hn hst hcond

/-- Complex-root variant of `thm_main`: for every `ε > 0`, there exists `κ > 0` bounding
`max |x| (max |y| (max n (max |s| |t|))) < κ` for every solution `(x, y, n, s, t)` over any
unordered triple `(r₀, r₁, r₂) ∈ ℂ^3` of roots factoring `fPoly n` over `ℂ`. -/
theorem thm_main_of_roots {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {x y n s t : ℤ} {r₀ r₁ r₂ : ℂ},
      (fPoly n).map (Int.castRingHom ℂ) =
        (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
          (Polynomial.X - Polynomial.C r₂) →
      ‖((x : ℂ) - r₀ ^ s * r₁ ^ t * (y : ℂ)) *
        ((x : ℂ) - r₁ ^ s * r₂ ^ t * (y : ℂ)) *
        ((x : ℂ) - r₂ ^ s * r₀ ^ t * (y : ℂ))‖ = 1 →
      2 ≤ |y| →
      3 ≤ n →
      s * t ≠ 0 →
      MainCondition ε s t →
      max |(x : ℝ)| (max |(y : ℝ)| (max (n : ℝ) (max |(s : ℝ)| |(t : ℝ)|))) < κ :=
  exists_bound_of_complex_roots hε

/-- Non-vacuity witness showing that the hypotheses of `thm_main` (except `2 ≤ |y|`, since
trivial unit solutions with `y = 0` exist) are jointly inhabited at `(ε, n, s, t, x, y) =
(1 / 5, 3, 7, 11, 1, 0)`. -/
theorem witness_thm_main :
    (0 : ℝ) < 1 / 5 ∧ |twistedThueForm 3 7 11 1 0| = 1 ∧ (3 : ℤ) ≤ 3 ∧ (7 : ℤ) * 11 ≠ 0 ∧
      MainCondition (1 / 5 : ℝ) 7 11 := by
  rw [twistedThueForm_def, mainCondition_def]
  norm_num

end Papers.arxiv_2306_11331

end
