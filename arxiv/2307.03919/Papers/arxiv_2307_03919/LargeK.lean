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

public import PaperLib.Data.Int.KPell
public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2307_03919.Narayana
public import TauCeti.NumberTheory.Height.Absolute

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Papers.arxiv_2307_03919.FibNarayana
import Papers.arxiv_2307_03919.GeneralBounds
import Papers.arxiv_2307_03919.HighPrecLog
import Papers.arxiv_2307_03919.KPellTheory
import Papers.arxiv_2307_03919.LogBounds
import Papers.arxiv_2307_03919.ReductionLemmas
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.MahlerMeasure
import TauCeti.NumberTheory.Height.NumberField

/-!
# Elimination of Large-$k$ Solutions ($k > 360$, $n \ge k + 2$)

This module formalizes Section 3.4 (*"The case of large $k$"*) of Bibhu Prasad Tripathy and Bijan
Kumar Patel, *"Common terms of generalized Pell and Narayana's cows sequences"*
(`arXiv:2307.03919v1`), proving that the equation $P_n^{(k)} = N_m$ has no solutions with $k > 360$
and $n \ge k + 2$ (`no_solution_large_k`).

The algebraic, height, and Dujella–Pethő Step 2 declarations (`lambda2_ne_zero`,
`absLogHeight₁_goldenRatio_add_two`, `not_exists_largeK_step2`) are proved strictly under standard
Lean axioms, while the declarations depending on `lemma_3_1` or
`PaperLib.Real.mul_log_sub_log_lt_of_matveev`
(`large_k_lt_phi_rpow_half`, `abs_lambda2_lt`, `large_k_matveev_bound`, `large_k_linear_form_lt`,
`large_k_le_1113`, `no_solution_large_k`) additionally depend on the allowlisted canonical
megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (via
`PaperLib.Real.matveev_linearForm_log`).

## Main declarations

* `Papers.arxiv_2307_03919.large_k_lt_phi_rpow_half`: $n < \varphi^{k/2}$ for any solution with
  $k > 360$ and $n \ge k + 2$.
* `Papers.arxiv_2307_03919.lambda2`, `Papers.arxiv_2307_03919.lambda2_def`,
  `Papers.arxiv_2307_03919.abs_lambda2_lt`, `Papers.arxiv_2307_03919.lambda2_ne_zero`: the
  multiplicative form $\Lambda_2 = c_\alpha (\varphi + 2) \varphi^{-2n} \alpha^{m+3} - 1$, its
  upper bound $|\Lambda_2| < 7.62\,\varphi^{-k/2}$, and its non-vanishing for $n \ge 4$.
* `Papers.arxiv_2307_03919.absLogHeight₁_goldenRatio_add_two`: exact absolute logarithmic height
  $h(\varphi + 2) = (\log 5) / 2$.
* `Papers.arxiv_2307_03919.large_k_matveev_bound`: Matveev + Sánchez–Luca upper bounds
  $k < 1.51 \times 10^{18}$, $n < 3.1 \times 10^{112}$, and $m < 7.95 \times 10^{112}$.
* `Papers.arxiv_2307_03919.large_k_linear_form_lt`: linear form in logarithms
  $|m \frac{\log \alpha}{\log \varphi} - 2n +
  \frac{\log(\alpha^3 c_\alpha (\varphi + 2))}{\log \varphi}| < 16.84\,\varphi^{-k/2}$.
* `Papers.arxiv_2307_03919.large_k_le_1113`: Step 1 Dujella–Pethő reduction yielding $k \le 1113$.
* `Papers.arxiv_2307_03919.not_exists_largeK_step2`: Step 2 Dujella–Pethő reduction via the
  convergent $p_{75} / q_{75}$ of $\log \alpha / \log \varphi$, eliminating $k \ge 361$ for
  $0 \le m \le 8 \times 10^{34}$.
* `Papers.arxiv_2307_03919.no_solution_large_k`: final elimination $P_n^{(k)} \ne N_m$ for all
  $k > 360$ and $n \ge k + 2$.

## Source correspondence

* `main.tex`, Section 3.4, lines 377–470 (equations
  `(3.26)`–`(3.30)`).

## Formalization Notes

1. Consistent with `Narayana.lean` and `HighPrecLog.lean`, the Narayana Binet exponent shift is
   repaired from $m + 2$ to $m + 3$ in `lambda2`, `large_k_linear_form_lt`, and
   `not_exists_largeK_step2`. Under this repaired shift, the Step 1 convergent $q_{236}$ yields
   $k \le 1113$ (`large_k_le_1113`) rather than $k \le 1112$, and the Step 2 convergent $q_{75}$
   already eliminates all $k \ge 361$ in a single step (`not_exists_largeK_step2`).
2. In `main.tex` line 398, the non-vanishing argument for $\Lambda_2$
   prints $12 < \phi^{2n} / (\phi + 2) < |c_\beta| |\beta|^{m+2} < 1$ with a typo `<` in place of
   `=`; `lambda2_ne_zero` formalizes the corrected equality after applying the embedding $\sigma$.
-/

namespace Papers.arxiv_2307_03919

open Finset NumberField Polynomial Real
open scoped IntermediateField

public section

/-! ### 1. Exponential Domination $n < \varphi^{k/2}$ for $k > 360$ -/

private lemma phi_gt_161 : (161 / 100 : ℝ) < Real.goldenRatio := by
  have h := phi_lo_lt; rw [phi_lo_def] at h; linarith

private lemma phi_gt_1618 : (1618 / 1000 : ℝ) < Real.goldenRatio := by
  have h := phi_lo_lt; rw [phi_lo_def] at h; linarith

private lemma phi_lt_162 : Real.goldenRatio < (162 / 100 : ℝ) := by
  have h := lt_phi_hi; rw [phi_hi_def] at h; linarith

private lemma poly_bound_sq_lt_161_pow {k : ℕ} (hk : 361 ≤ k) :
    (5.28e16 * (k : ℝ) ^ 8) ^ 2 < (161 / 100 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hnat := Nat.cast_lt (α := ℝ).mpr (by decide :
      528 * 10 ^ 14 * 361 ^ 8 * 100 ^ 180 < 161 ^ 180)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat
    have h180 : 5.28e16 * (361 : ℝ) ^ 8 < (161 / 100 : ℝ) ^ 180 := by
      rw [div_pow, lt_div_iff₀ (by positivity)]
      have h528 : (5.28e16 : ℝ) = 528 * (10 : ℝ) ^ 14 := by norm_num
      linarith
    have hsq : (5.28e16 * (361 : ℝ) ^ 8) ^ 2 < (161 / 100 : ℝ) ^ 360 := by
      have h1 := pow_lt_pow_left₀ h180 (by positivity) (by norm_num : 2 ≠ 0)
      rwa [← pow_mul] at h1
    have hstep : (161 / 100 : ℝ) ^ 360 < (161 / 100 : ℝ) ^ 361 :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact hsq.trans hstep
  | succ k hk ih =>
    have hkR : (361 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlin : ((k : ℝ) + 1) * 361 ≤ (k : ℝ) * 362 := by linarith
    have hpow16 : (((k : ℝ) + 1) * 361) ^ 16 ≤ ((k : ℝ) * 362) ^ 16 :=
      pow_le_pow_left₀ (by positivity) hlin 16
    have hnat16 := Nat.cast_lt (α := ℝ).mpr (by decide : 362 ^ 16 * 100 < 361 ^ 16 * 161)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat16
    have hratio : ((k : ℝ) + 1) ^ 16 < (161 / 100 : ℝ) * (k : ℝ) ^ 16 := by
      rw [mul_pow, mul_pow] at hpow16
      have hmul : ((k : ℝ) + 1) ^ 16 * 361 ^ 16 * 100 < (k : ℝ) ^ 16 * (361 ^ 16 * 161) := by
        nlinarith [pow_pos (by linarith : (0 : ℝ) < (k : ℝ)) 16]
      have hden : (0 : ℝ) < 361 ^ 16 * 100 := by positivity
      have h1 : ((k : ℝ) + 1) ^ 16 * (361 ^ 16 * 100) <
          ((161 / 100 : ℝ) * (k : ℝ) ^ 16) * (361 ^ 16 * 100) := by linarith
      exact lt_of_mul_lt_mul_right h1 hden.le
    have hrewrite : (5.28e16 * ((k + 1 : ℕ) : ℝ) ^ 8) ^ 2 =
        (5.28e16 : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 16 := by push_cast; ring
    have hrewrite' : (5.28e16 * (k : ℝ) ^ 8) ^ 2 = (5.28e16 : ℝ) ^ 2 * (k : ℝ) ^ 16 := by ring
    rw [hrewrite, pow_succ' (161 / 100 : ℝ) k]
    calc (5.28e16 : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 16
        < (5.28e16 : ℝ) ^ 2 * ((161 / 100 : ℝ) * (k : ℝ) ^ 16) :=
          mul_lt_mul_of_pos_left hratio (by positivity)
      _ = (161 / 100 : ℝ) * (5.28e16 * (k : ℝ) ^ 8) ^ 2 := by rw [hrewrite']; ring
      _ < (161 / 100 : ℝ) * (161 / 100 : ℝ) ^ k :=
          mul_lt_mul_of_pos_left ih (by norm_num)

/-- For every solution of $P_n^{(k)} = N_m$ with $k > 360$ and $n \ge k + 2$, we have
$n < \varphi^{k/2}$ (Section 3.4, line 380 of `arXiv:2307.03919v1`). -/
theorem large_k_lt_phi_rpow_half {k n m : ℕ} (hk : 360 < k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2) := by
  have hn_ub := (lemma_3_1 (by omega) hn hsol).2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_le : Real.log k ≤ (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < k)]
  have hlog_pow : Real.log k ^ 3 ≤ (k : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.log_nonneg hk1) hlog_le 3
  have hpoly_le : 5.28e16 * (k : ℝ) ^ 5 * Real.log k ^ 3 ≤ 5.28e16 * (k : ℝ) ^ 8 := by
    calc 5.28e16 * (k : ℝ) ^ 5 * Real.log k ^ 3
        ≤ 5.28e16 * (k : ℝ) ^ 5 * (k : ℝ) ^ 3 := by gcongr
      _ = 5.28e16 * (k : ℝ) ^ 8 := by ring
  have hsq : (5.28e16 * (k : ℝ) ^ 8) ^ 2 < (Real.goldenRatio ^ ((k : ℝ) / 2)) ^ 2 := by
    have hrpow_sq : (Real.goldenRatio ^ ((k : ℝ) / 2)) ^ 2 = Real.goldenRatio ^ k := by
      rw [← Real.rpow_two, ← Real.rpow_mul Real.goldenRatio_pos.le,
        div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
    rw [hrpow_sq]
    exact (poly_bound_sq_lt_161_pow (by omega)).trans
      (pow_lt_pow_left₀ phi_gt_161 (by norm_num) (by omega))
  exact (hn_ub.trans_le hpoly_le).trans
    (lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg Real.goldenRatio_pos.le _) hsq)

/-! ### 2. The Second Linear Form $\Lambda_2$, Upper Bound, and Non-Vanishing -/

/-- The second multiplicative linear form
$\Lambda_2 = c_\alpha (\varphi + 2) \varphi^{-2n} \alpha^{m+3} - 1$ (Section 3.4, eq. `(3.27)` of
`arXiv:2307.03919v1`, with the repaired Narayana exponent shift $m + 3$). -/
noncomputable def lambda2 (n m : ℕ) : ℝ :=
  cAlphaReal * (Real.goldenRatio + 2) * Real.goldenRatio ^ (-(2 * n : ℤ)) *
    Real.supergoldenRatio ^ (m + 3 : ℤ) - 1

/-- Definitional expansion of `lambda2`. -/
theorem lambda2_def (n m : ℕ) :
    lambda2 n m =
      cAlphaReal * (Real.goldenRatio + 2) * Real.goldenRatio ^ (-(2 * n : ℤ)) *
        Real.supergoldenRatio ^ (m + 3 : ℤ) - 1 := by
  rfl

/-- Equation `(3.26)`: for every solution of $P_n^{(k)} = N_m$ with $k > 360$ and $n \ge k + 2$,
$|\Lambda_2| < 7.62\,\varphi^{-k/2}$. -/
theorem abs_lambda2_lt {k n m : ℕ} (hk : 360 < k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    |lambda2 n m| < 7.62 * Real.goldenRatio ^ (-(k : ℝ) / 2) := by
  set φ : ℝ := Real.goldenRatio
  set α : ℝ := Real.supergoldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ2_pos : 0 < φ + 2 := by linarith
  obtain ⟨ξ, hξ_eq, hξ_lt⟩ := lemma_2_2 (by omega) (by omega) (large_k_lt_phi_rpow_half hk hn hsol)
  have hsolR : (Int.kPellStdSeq k n : ℝ) = (narayana m : ℝ) := by exact_mod_cast hsol
  have hbinet_k := abs_kPellStdSeq_sub_binet_lt_half (by omega : 2 ≤ k) (n : ℤ)
  rw [zpow_natCast] at hbinet_k
  have hbinet_m := abs_sub_cAlphaReal_mul_pow_lt_half m
  have hdiff1 : |cAlphaReal * α ^ (m + 3) -
      Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n| < 1 := by
    rcases abs_sub_lt_iff.mp hbinet_k with ⟨_, _⟩
    rcases abs_sub_lt_iff.mp hbinet_m with ⟨_, _⟩
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  set D : ℝ := φ ^ (2 * n) / (φ + 2)
  have hD_pos : 0 < D := div_pos (pow_pos hφ_pos (2 * n)) hφ2_pos
  have hdiff2 : |Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n - D| <
      D * (4 / φ ^ ((k : ℝ) / 2)) := by
    have hsub : Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n - D = D * ξ := by
      dsimp [D, φ]; rw [hξ_eq]; ring
    rw [hsub, abs_mul, abs_of_pos hD_pos]
    exact mul_lt_mul_of_pos_left hξ_lt hD_pos
  have hdiff : |cAlphaReal * α ^ (m + 3) - D| < 1 + D * (4 / φ ^ ((k : ℝ) / 2)) := by
    calc |cAlphaReal * α ^ (m + 3) - D|
        = |(cAlphaReal * α ^ (m + 3) -
            Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n) +
            (Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n - D)| := by ring_nf
      _ ≤ |cAlphaReal * α ^ (m + 3) -
            Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n| +
            |Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n - D| := abs_add_le _ _
      _ < 1 + D * (4 / φ ^ ((k : ℝ) / 2)) := add_lt_add hdiff1 hdiff2
  have hlam_eq : lambda2 n m = (cAlphaReal * α ^ (m + 3) - D) / D := by
    rw [lambda2_def]
    have hp1 : φ ^ (-(2 * n : ℤ)) = (φ ^ (2 * n))⁻¹ := by
      rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hp2 : α ^ (m + 3 : ℤ) = α ^ (m + 3) := by exact_mod_cast zpow_natCast α (m + 3)
    dsimp [D]
    rw [hp1, hp2]
    have hpow_ne : φ ^ (2 * n) ≠ 0 := (pow_pos hφ_pos (2 * n)).ne'
    rw [eq_div_iff hD_pos.ne']
    dsimp [D]
    have h1 : (cAlphaReal * (φ + 2) * (φ ^ (2 * n))⁻¹ * α ^ (m + 3) - 1) *
        (φ ^ (2 * n) / (φ + 2)) =
        cAlphaReal * α ^ (m + 3) * ((φ + 2) / (φ + 2)) * ((φ ^ (2 * n))⁻¹ * φ ^ (2 * n)) -
          φ ^ (2 * n) / (φ + 2) := by ring
    rw [h1, div_self hφ2_pos.ne', inv_mul_cancel₀ hpow_ne, mul_one, mul_one]
  have habs_div : |lambda2 n m| < (φ + 2) / φ ^ (2 * n) + 4 / φ ^ ((k : ℝ) / 2) := by
    rw [hlam_eq, abs_div, abs_of_pos hD_pos]
    have h1 := div_lt_div_of_pos_right hdiff hD_pos
    have h2 : (1 + D * (4 / φ ^ ((k : ℝ) / 2))) / D =
        (φ + 2) / φ ^ (2 * n) + 4 / φ ^ ((k : ℝ) / 2) := by
      rw [add_div, mul_div_cancel_left₀ _ hD_pos.ne']; dsimp [D]; rw [one_div_div]
    linarith
  have hpow_le : φ ^ ((k : ℝ) / 2) ≤ φ ^ (2 * n) := by
    rw [← Real.rpow_natCast φ (2 * n)]
    refine Real.rpow_le_rpow_of_exponent_le hφ1.le ?_
    have hkn : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  have hterm1 : (φ + 2) / φ ^ (2 * n) ≤ (φ + 2) / φ ^ ((k : ℝ) / 2) :=
    div_le_div_of_nonneg_left hφ2_pos.le (Real.rpow_pos_of_pos hφ_pos _) hpow_le
  have hφ_lt : φ + 6 < 7.62 := by linarith [phi_lt_162]
  have hrhs_eq : 7.62 * φ ^ (-(k : ℝ) / 2) = 7.62 / φ ^ ((k : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hφ_pos.le, ← div_eq_mul_inv]
  rw [hrhs_eq]
  calc |lambda2 n m|
      < (φ + 2) / φ ^ ((k : ℝ) / 2) + 4 / φ ^ ((k : ℝ) / 2) := by linarith
    _ = (φ + 6) / φ ^ ((k : ℝ) / 2) := by ring
    _ < 7.62 / φ ^ ((k : ℝ) / 2) :=
        div_lt_div_of_pos_right hφ_lt (Real.rpow_pos_of_pos hφ_pos _)

/-- Non-vanishing $\Lambda_2 \ne 0$ for all $n \ge 4$ and $m \ge 0$, proved via the Galois
embedding $\sigma : \mathbb{Q}(\varphi, \alpha) \to \mathbb{C}$ fixing $\varphi$ and mapping
$\alpha \mapsto \beta$ (Section 3.4, line 398 of `arXiv:2307.03919v1`). -/
theorem lambda2_ne_zero {n m : ℕ} (hn : 4 ≤ n) : lambda2 n m ≠ 0 := by
  intro hzero
  set φ : ℝ := Real.goldenRatio
  set α : ℝ := Real.supergoldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ2_pos : 0 < φ + 2 := by linarith
  have heqR : cAlphaReal * α ^ (m + 3) = φ ^ (2 * n) / (φ + 2) := by
    rw [lambda2_def, sub_eq_zero] at hzero
    have hp1 : φ ^ (-(2 * n : ℤ)) = (φ ^ (2 * n))⁻¹ := by
      rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hp2 : α ^ (m + 3 : ℤ) = α ^ (m + 3) := by exact_mod_cast zpow_natCast α (m + 3)
    rw [hp1, hp2] at hzero
    have hmul := congrArg (· * φ ^ (2 * n)) hzero
    have hpow_ne : φ ^ (2 * n) ≠ 0 := (pow_pos hφ_pos (2 * n)).ne'
    have hcancel : cAlphaReal * (φ + 2) * (φ ^ (2 * n))⁻¹ * α ^ (m + 3) * φ ^ (2 * n) =
        cAlphaReal * α ^ (m + 3) * (φ + 2) := by
      rw [show cAlphaReal * (φ + 2) * (φ ^ (2 * n))⁻¹ * α ^ (m + 3) * φ ^ (2 * n) =
          cAlphaReal * α ^ (m + 3) * (φ + 2) * ((φ ^ (2 * n))⁻¹ * φ ^ (2 * n)) by ring,
        inv_mul_cancel₀ hpow_ne, mul_one]
    rw [hcancel, one_mul] at hmul
    exact (eq_div_iff hφ2_pos.ne').mpr hmul
  obtain ⟨σ, hσφ, hσα⟩ := exists_algHom_phiAlphaField_fix_phi_map_alpha
  let φL : phiAlphaField := ⟨φ, goldenRatio_mem_phiAlphaField⟩
  let αL : phiAlphaField := ⟨α, supergoldenRatio_mem_phiAlphaField⟩
  let cL : phiAlphaField := ⟨cAlphaReal, cAlphaReal_mem_phiAlphaField⟩
  have hσ_c : σ cL = cBeta := by
    rw [show cL = 1 / (αL ^ 3 + 2) by ext; exact cAlphaReal_def, cBeta_def, cNarayana_def]
    simp only [map_div₀, map_one, map_add, map_pow, map_ofNat]; rw [hσα]
  have heqC := congrArg σ (show cL * αL ^ (m + 3) = φL ^ (2 * n) / (φL + 2) by ext; exact heqR)
  rw [map_mul, map_pow, map_div₀, map_pow, map_add, map_ofNat, hσ_c, hσα, hσφ] at heqC
  have hnorm := congrArg norm heqC
  rw [norm_mul, norm_pow, norm_div, norm_pow,
    show (φ : ℂ) + 2 = ((φ + 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hφ_pos.le, Real.norm_of_nonneg hφ2_pos.le] at hnorm
  have hlhs_lt : ‖cBeta‖ * ‖Complex.supergoldenConj‖ ^ (m + 3) < 1 / 2 := by
    have hpow_le := pow_le_one₀ (norm_nonneg _) Complex.norm_supergoldenConj_lt_one.le (n := m + 3)
    nlinarith [norm_cBeta_lt_half, norm_nonneg cBeta,
      pow_nonneg (norm_nonneg Complex.supergoldenConj) (m + 3)]
  have hrhs_gt : 1 < φ ^ (2 * n) / (φ + 2) := by
    rw [one_lt_div hφ2_pos]
    have h32 : (3 : ℝ) / 2 < φ := by linarith [phi_gt_161]
    have hp : ((3 : ℝ) / 2) ^ 8 < φ ^ 8 := pow_lt_pow_left₀ h32 (by norm_num) (by omega)
    have hp2n : φ ^ 8 ≤ φ ^ (2 * n) :=
      pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
    linarith [phi_lt_162, show (4 : ℝ) < ((3 : ℝ) / 2) ^ 8 by norm_num]
  linarith

/-! ### 3. Height of $\varphi + 2$ and Matveev + Sánchez–Luca Upper Bounds -/

private lemma isIntegral_int_goldenRatio : IsIntegral ℤ Real.goldenRatio :=
  ⟨X ^ 2 - X - 1, by monicity!, by simp [Real.goldenRatio_sq]⟩

private lemma finiteDimensional_phiAlphaField : FiniteDimensional ℚ phiAlphaField := by
  have h1 : FiniteDimensional ℚ ℚ⟮Real.goldenRatio⟯ :=
    IntermediateField.adjoin.finiteDimensional isIntegral_int_goldenRatio.tower_top
  have h2 : FiniteDimensional ℚ ℚ⟮Real.supergoldenRatio⟯ :=
    IntermediateField.adjoin.finiteDimensional Real.isIntegral_supergoldenRatio.tower_top
  have heq : phiAlphaField = ℚ⟮Real.goldenRatio⟯ ⊔ ℚ⟮Real.supergoldenRatio⟯ := by
    rw [phiAlphaField_def, show ({Real.goldenRatio, Real.supergoldenRatio} : Set ℝ) =
      {Real.goldenRatio} ∪ {Real.supergoldenRatio} by ext x; simp [or_comm],
      IntermediateField.adjoin_union]
  exact heq ▸ IntermediateField.finiteDimensional_sup ℚ⟮Real.goldenRatio⟯ ℚ⟮Real.supergoldenRatio⟯

private lemma absLogHeight₁_mul_le_phiAlphaField (x y : phiAlphaField) :
    NumberField.absLogHeight₁ ((x : ℝ) * (y : ℝ)) ≤
      NumberField.absLogHeight₁ (x : ℝ) + NumberField.absLogHeight₁ (y : ℝ) := by
  have := finiteDimensional_phiAlphaField
  have : NumberField phiAlphaField := {}
  have h1 : NumberField.absLogHeight₁ ((x : ℝ) * (y : ℝ)) = NumberField.absLogHeight₁ (x * y) :=
    phiAlphaField.coe_mul x y ▸ NumberField.absLogHeight₁_map phiAlphaField.val.toRingHom (x * y)
  have hx : NumberField.absLogHeight₁ (x : ℝ) = NumberField.absLogHeight₁ x :=
    NumberField.absLogHeight₁_map phiAlphaField.val.toRingHom x
  have hy : NumberField.absLogHeight₁ (y : ℝ) = NumberField.absLogHeight₁ y :=
    NumberField.absLogHeight₁_map phiAlphaField.val.toRingHom y
  rw [h1, hx, hy, NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

/-- Exact absolute logarithmic height of $\varphi + 2$:
`NumberField.absLogHeight₁ (Real.goldenRatio + 2) = Real.log 5 / 2`. -/
theorem absLogHeight₁_goldenRatio_add_two :
    NumberField.absLogHeight₁ (Real.goldenRatio + 2) = Real.log 5 / 2 := by
  set φ : ℝ := Real.goldenRatio
  set P : ℚ[X] := X ^ 2 - 5 * X + 5
  have hdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hmon : P.Monic := by dsimp [P]; monicity!
  have haev : aeval (φ + 2) P = 0 := by
    dsimp [P]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination Real.goldenRatio_sq
  have hirr : Irreducible P :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr ↦ by
      have hrR : (r : ℝ) ^ 2 - 5 * (r : ℝ) + 5 = 0 := by
        exact_mod_cast (by simpa [P, IsRoot.def] using hr : r ^ 2 - 5 * r + 5 = 0)
      have hfac : ((r : ℝ) - (φ + 2)) * ((r : ℝ) - (3 - φ)) = 0 := by
        linear_combination hrR - Real.goldenRatio_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Real.goldenRatio_irrational ⟨r - 2, by push_cast; linarith⟩
      · exact Real.goldenRatio_irrational ⟨3 - r, by push_cast; linarith⟩
  have hminQ : minpoly ℚ (φ + 2) = P :=
    (minpoly.eq_of_irreducible_of_monic hirr haev hmon).symm
  have hintZ : IsIntegral ℤ (φ + 2) :=
    ⟨X ^ 2 - 5 * X + 5, by monicity!, by
      simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat]
      linear_combination Real.goldenRatio_sq⟩
  have hminZ : minpoly ℤ (φ + 2) = X ^ 2 - 5 * X + 5 := by
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hintZ
    rw [hminQ, show P = (X ^ 2 - 5 * X + 5 : ℤ[X]).map (algebraMap ℤ ℚ) by simp [P]] at hmap
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) hmap.symm
  have hmahler : TauCeti.mahlerMeasure (φ + 2) = 5 := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
      TauCeti.primitiveMinpoly_eq_minpoly_int hintZ, hminZ,
      (by monicity! : (X ^ 2 - 5 * X + 5 : ℤ[X]).Monic).leadingCoeff, Int.cast_one, one_mul, hminQ]
    have hfac : (P.map (algebraMap ℚ ℂ)) =
        (X - C ((φ + 2 : ℝ) : ℂ)) * (X - C ((3 - φ : ℝ) : ℂ)) := by
      have hsum : ((φ + 2 : ℝ) : ℂ) + ((3 - φ : ℝ) : ℂ) = 5 := by
        exact_mod_cast (by ring : (φ + 2) + (3 - φ) = 5)
      have hmul : ((φ + 2 : ℝ) : ℂ) * ((3 - φ : ℝ) : ℂ) = 5 := by
        exact_mod_cast (by linear_combination -Real.goldenRatio_sq : (φ + 2) * (3 - φ) = 5)
      simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        map_X, Polynomial.map_ofNat]
      have hcalc : (X - C ((φ + 2 : ℝ) : ℂ)) * (X - C ((3 - φ : ℝ) : ℂ)) =
          X ^ 2 - C (((φ + 2 : ℝ) : ℂ) + ((3 - φ : ℝ) : ℂ)) * X +
            C (((φ + 2 : ℝ) : ℂ) * ((3 - φ : ℝ) : ℂ)) := by
        simp only [map_add, map_mul]; ring
      rw [hcalc, hsum, hmul, map_ofNat]
    rw [aroots_def, hfac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C, Multiset.map_add, Multiset.prod_add]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, Complex.norm_real]
    have h1 : (1 : ℝ) ≤ φ + 2 := by linarith [Real.one_lt_goldenRatio]
    have h2 : (1 : ℝ) ≤ 3 - φ := by linarith [phi_lt_162]
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
      max_eq_right h1, max_eq_right h2]
    linear_combination -Real.goldenRatio_sq
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (φ + 2)
  rw [hmahler, hminQ, hdeg, Nat.cast_ofNat] at hlog
  linarith

private lemma log_360_gt : (5.886 : ℝ) < Real.log 360 := by
  have h360 : (360 : ℝ) = 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
  rw [h360, Real.log_mul (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private lemma one_add_log_six_lt : 1 + Real.log 6 < 2.792 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

private lemma matveev_const_bound :
    1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 6 ^ 2 * (1 + Real.log 6) *
      (16.8 * 1.45 * 0.77) ≤ 2.6998e14 := by
  have hrpow45 : (3 : ℝ) ^ (4.5 : ℝ) < 81 * 1.7321 := by
    have hsqrt3 : Real.sqrt 3 < 1.7321 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7321)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (4.5 : ℝ) = (9 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, show (3 : ℝ) ^ 9 = 81 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith
  have hpos6 : 0 ≤ 1 + Real.log 6 := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]
  have hmul : (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log 6) ≤ (81 * 1.7321) * 2.792 :=
    mul_le_mul hrpow45.le one_add_log_six_lt.le hpos6 (by norm_num)
  have hrew : 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 6 ^ 2 * (1 + Real.log 6) *
      (16.8 * 1.45 * 0.77) =
      (1.4 * 30 ^ (3 + 3) * 6 ^ 2 * (16.8 * 1.45 * 0.77)) *
        ((3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log 6)) := by ring
  rw [hrew]
  calc (1.4 * 30 ^ (3 + 3) * 6 ^ 2 * (16.8 * 1.45 * 0.77)) *
        ((3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log 6))
      ≤ (1.4 * 30 ^ (3 + 3) * 6 ^ 2 * (16.8 * 1.45 * 0.77)) *
        ((81 * 1.7321) * 2.792) := mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ ≤ 2.6998e14 := by norm_num

/-- Matveev + Sánchez–Luca upper bounds for large $k$: every solution of $P_n^{(k)} = N_m$ with
$k > 360$ and $n \ge k + 2$ satisfies $k < 1.51 \times 10^{18}$, $n < 3.1 \times 10^{112}$, and
$m < 7.95 \times 10^{112}$ (Section 3.4, lines 407–424 of `arXiv:2307.03919v1`). -/
theorem large_k_matveev_bound {k n m : ℕ} (hk : 360 < k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    (k : ℝ) < 1.51e18 ∧ (n : ℝ) < 3.1e112 ∧ (m : ℝ) < 7.95e112 := by
  have := finiteDimensional_phiAlphaField
  obtain ⟨_, hm_lt⟩ := eq_3_14 (by omega) hn hsol
  have hn_ub := (lemma_3_1 (by omega) hn hsol).2
  set φ : ℝ := Real.goldenRatio
  set α : ℝ := Real.supergoldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
  have hφ2_pos : 0 < φ + 2 := by linarith
  have hkR : (361 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 361 ≤ k)
  have hnR : (363 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 363 ≤ n)
  have hφ2_mem : φ + 2 ∈ phiAlphaField :=
    phiAlphaField.add_mem goldenRatio_mem_phiAlphaField (phiAlphaField.algebraMap_mem 2)
  let η : Fin 3 → phiAlphaField :=
    ![⟨cAlphaReal * (φ + 2), phiAlphaField.mul_mem cAlphaReal_mem_phiAlphaField hφ2_mem⟩,
      ⟨φ, goldenRatio_mem_phiAlphaField⟩, ⟨α, supergoldenRatio_mem_phiAlphaField⟩]
  let b : Fin 3 → ℤ := ![1, -(2 * n : ℤ), (m + 3 : ℤ)]
  have hη_pos : ∀ i : Fin 3, 0 < (η i : ℝ) := fun i ↦ by
    fin_cases i; exacts [mul_pos hc_pos hφ2_pos, hφ_pos, Real.supergoldenRatio_pos]
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ)) = lambda2 n m := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three, lambda2_def]
    simp [η, b]; rfl
  let B : ℝ := 2.52 * (n : ℝ) + 3
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ B := fun i ↦ by
    fin_cases i
    · dsimp [b, B]; norm_num; linarith only [hnR]
    · dsimp [b, B]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; linarith only [hnR]
    · dsimp [b, B]; push_cast; rw [abs_of_nonneg (by positivity)]; linarith only [hm_lt]
  let A : Fin 3 → ℝ := ![16.8, 1.45, 0.77]
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ phiAlphaField : ℝ) * NumberField.absLogHeight₁ (η i : ℝ))
        (max |Real.log (η i : ℝ)| 0.16) ≤ A i := by
    rw [finrank_phiAlphaField_eq, Nat.cast_ofNat]; intro i; fin_cases i
    · change max (6 * NumberField.absLogHeight₁ (cAlphaReal * (φ + 2)))
          (max |Real.log (cAlphaReal * (φ + 2))| 0.16) ≤ 16.8
      have hmul := absLogHeight₁_mul_le_phiAlphaField
        ⟨cAlphaReal, cAlphaReal_mem_phiAlphaField⟩ ⟨φ + 2, hφ2_mem⟩
      rw [absLogHeight₁_cAlphaReal, absLogHeight₁_goldenRatio_add_two] at hmul
      have hlog31 : Real.log 31 ≤ 5 * Real.log 2 := by
        have h := Real.log_le_log (by norm_num) (by norm_num : (31 : ℝ) ≤ 2 ^ 5)
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hlog_le : |Real.log (cAlphaReal * (φ + 2))| ≤ 16.8 := by
        have hprod_lt1 : cAlphaReal * (φ + 2) < 1 := by
          nlinarith [cAlphaReal_lt_one_fifth, phi_lt_162]
        have hprod_gt : (1 : ℝ) / 2 < cAlphaReal * (φ + 2) := by
          nlinarith [one_sixth_lt_cAlphaReal, phi_gt_161]
        rw [abs_of_neg (Real.log_neg (mul_pos hc_pos hφ2_pos) hprod_lt1)]
        have h1 := Real.log_lt_log (by norm_num) hprod_gt
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
        linarith only [h1, Real.log_two_lt_d9]
      exact max_le (by linarith only [hmul, hlog31, Real.log_two_lt_d9, Real.log_five_lt_d9])
        (max_le hlog_le (by norm_num))
    · change max (6 * NumberField.absLogHeight₁ φ) (max |Real.log φ| 0.16) ≤ 1.45
      rw [absLogHeight₁_goldenRatio, abs_of_pos (Real.log_pos Real.one_lt_goldenRatio)]
      have h := lt_logPhi_hi; rw [logPhi_hi_def] at h
      exact max_le (by linarith only [h]) (max_le (by linarith only [h]) (by norm_num))
    · change max (6 * NumberField.absLogHeight₁ α) (max |Real.log α| 0.16) ≤ 0.77
      rw [absLogHeight₁_supergoldenRatio, abs_of_pos (Real.log_pos Real.one_lt_supergoldenRatio)]
      have h := lt_logAlpha_hi; rw [logAlpha_hi_def] at h
      exact max_le (by linarith only [h]) (max_le (by linarith only [h]) (by norm_num))
  set ρ : ℝ := φ ^ (1 / 2 : ℝ)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hφ_pos _
  have hub : |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ))| ≤ 7.62 * ρ ^ (-(k : ℝ)) := by
    rw [hΛ_eq]
    have hlt := abs_lambda2_lt hk hn hsol
    have hpow_eq : ρ ^ (-(k : ℝ)) = φ ^ (-(k : ℝ) / 2) := by
      dsimp [ρ]; rw [← Real.rpow_mul hφ_pos.le]; congr 1; ring
    rw [hpow_eq]; exact hlt.le
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev phiAlphaField hη_pos
    (hΛ_eq ▸ lambda2_ne_zero (by omega)) hB hA (by norm_num : (0 : ℝ) < 7.62) hρ_pos hub
  rw [finrank_phiAlphaField_eq, PaperLib.Real.matveevLowerBoundRHS_def, Fin.prod_univ_three] at hmat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Nat.cast_ofNat, A] at hmat
  have hlogB_nn : 0 ≤ 1 + Real.log B := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ B by dsimp [B]; linarith only [hnR])]
  have hC_bound :
      1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 6 ^ 2 * (1 + Real.log 6) * (1 + Real.log B) *
        (16.8 * 1.45 * 0.77) ≤ 2.6998e14 * (1 + Real.log B) := by
    have hrew :
        1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 6 ^ 2 * (1 + Real.log 6) * (1 + Real.log B) *
          (16.8 * 1.45 * 0.77) =
        (1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 6 ^ 2 * (1 + Real.log 6) *
          (16.8 * 1.45 * 0.77)) * (1 + Real.log B) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right matveev_const_bound hlogB_nn
  have hlogn_gt : (5.886 : ℝ) < Real.log n :=
    log_360_gt.trans_le (Real.log_le_log (by norm_num) (by linarith only [hnR]))
  have hlogk_gt : (5.886 : ℝ) < Real.log k :=
    log_360_gt.trans_le (Real.log_le_log (by norm_num) (by linarith only [hkR]))
  have hlogB_lt : 1 + Real.log B < 1.4 * Real.log n := by
    have hB_le : B ≤ 3 * (n : ℝ) := by dsimp [B]; linarith only [hnR]
    have h1 := Real.log_le_log (by dsimp [B]; linarith only [hnR]) hB_le
    rw [Real.log_mul (by norm_num) (by linarith only [hnR])] at h1
    linarith only [h1, hlogn_gt, Real.log_three_lt_d9]
  have hlog762 : Real.log 7.62 < 2.1 := by
    have h1 := Real.log_le_log (by norm_num) (by norm_num : (7.62 : ℝ) ≤ 2 ^ 3)
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hlogρ : (0.2406 : ℝ) < Real.log ρ := by
    dsimp [ρ]; rw [Real.log_rpow hφ_pos]
    have h := logPhi_lo_lt; rw [logPhi_lo_def] at h; linarith only [h]
  have hk_lt_logn : (k : ℝ) < 1.58e15 * Real.log n := by
    have h1 : (k : ℝ) * 0.2406 < (k : ℝ) * Real.log ρ :=
      mul_lt_mul_of_pos_left hlogρ (by linarith only [hkR])
    linarith only [hmat, hC_bound, hlogB_lt, hlog762, hlogn_gt, h1]
  have hlogn_lt_logk : Real.log n < 12.5 * Real.log k := by
    have h1 := Real.log_lt_log (by linarith only [hnR]) hn_ub
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    have h528 : Real.log 5.28e16 < 38.53 := by
      have h2 := Real.log_le_log (by norm_num)
        (by norm_num : (5.28e16 : ℝ) ≤ (2 : ℝ) ^ 16 * (3 : ℝ) ^ 3 * (5 : ℝ) ^ 15)
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith only [h2, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
    have hloglog : Real.log (Real.log k) ≤ Real.log 6 + Real.log k / 6 - 1 := by
      have hdiv_pos : 0 < Real.log k / 6 := by linarith only [hlogk_gt]
      have htan := Real.log_le_sub_one_of_pos hdiv_pos
      have hsplit : Real.log (Real.log k) = Real.log 6 + Real.log (Real.log k / 6) := by
        rw [← Real.log_mul (by norm_num) hdiv_pos.ne']; congr 1; ring
      linarith only [htan, hsplit]
    push_cast at h1
    linarith only [h1, h528, hloglog, one_add_log_six_lt, hlogk_gt]
  have hk_div_lt : (k : ℝ) / Real.log k < 2e16 := by
    rw [div_lt_iff₀ (by linarith only [hlogk_gt])]
    linarith only [hk_lt_logn, hlogn_lt_logk]
  have hk_sl := lemma_2_7 (m := 1) (S := 2e16) (x := (k : ℝ)) le_rfl (by norm_num)
    (by linarith only [hkR]) (by simpa only [pow_one] using hk_div_lt)
  rw [pow_one, pow_one] at hk_sl
  have hlog2e16 : Real.log (2e16 : ℝ) < 37.535 := by
    rw [show (2e16 : ℝ) = 2 ^ 17 * 5 ^ 16 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hk_ub : (k : ℝ) < 1.51e18 := by linarith only [hk_sl, hlog2e16]
  have hlogk_ub : Real.log k < 41.92 := by
    have h1 := Real.log_lt_log (by linarith only [hkR])
      (by linarith only [hk_ub] : (k : ℝ) < 2 ^ 21 * 5 ^ 17)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith only [h1, Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hn_final : (n : ℝ) < 3.1e112 := by
    have hk5 : (k : ℝ) ^ 5 < (1.51e18 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hk_ub (by positivity) (by norm_num)
    have hlk3 : Real.log k ^ 3 < (41.92 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlogk_ub (by linarith only [hlogk_gt]) (by norm_num)
    have hmul : (k : ℝ) ^ 5 * Real.log k ^ 3 < (1.51e18 : ℝ) ^ 5 * (41.92 : ℝ) ^ 3 :=
      mul_lt_mul'' hk5 hlk3 (by positivity) (by positivity)
    calc (n : ℝ)
        < 5.28e16 * ((k : ℝ) ^ 5 * Real.log k ^ 3) := by rw [← mul_assoc]; exact hn_ub
      _ < 5.28e16 * ((1.51e18 : ℝ) ^ 5 * (41.92 : ℝ) ^ 3) :=
          mul_lt_mul_of_pos_left hmul (by norm_num)
      _ < 3.1e112 := by norm_num
  exact ⟨hk_ub, hn_final, by linarith only [hm_lt, hn_final]⟩

/-! ### 4. Logarithmic Linear Form and Step 1 Reduction ($k \le 1113$) -/

/-- Equation `(3.30)` (with repaired Narayana shift $\alpha^3 c_\alpha (\varphi + 2)$): for every
solution of $P_n^{(k)} = N_m$ with $k > 360$ and $n \ge k + 2$,
$|m \frac{\log \alpha}{\log \varphi} - 2n +
\frac{\log(\alpha^3 c_\alpha (\varphi + 2))}{\log \varphi}| < 16.84\,\varphi^{-k/2}$. -/
theorem large_k_linear_form_lt {k n m : ℕ} (hk : 360 < k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    |(m : ℝ) * (Real.log Real.supergoldenRatio / Real.log Real.goldenRatio) - (2 * n : ℝ) +
        Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
          Real.log Real.goldenRatio| <
      16.84 * Real.goldenRatio ^ (-(k : ℝ) / 2) := by
  set φ : ℝ := Real.goldenRatio
  set α : ℝ := Real.supergoldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
  have hφ2_pos : 0 < φ + 2 := by linarith
  have hlogφ_pos : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  set Γ₂ : ℝ := (m : ℝ) * Real.log α - (2 * n : ℝ) * Real.log φ +
    Real.log (α ^ 3 * cAlphaReal * (φ + 2))
  have hexp_eq : Real.exp Γ₂ - 1 = lambda2 n m := by
    rw [lambda2_def]
    dsimp [Γ₂]
    rw [Real.exp_add, Real.exp_sub,
      Real.exp_log (mul_pos (mul_pos (pow_pos Real.supergoldenRatio_pos 3) hc_pos) hφ2_pos),
      mul_comm (m : ℝ), Real.exp_mul, Real.exp_log Real.supergoldenRatio_pos, Real.rpow_natCast,
      show (2 * n : ℝ) * Real.log φ = Real.log φ * ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.exp_mul, Real.exp_log hφ_pos, Real.rpow_natCast,
      show α ^ (m + 3 : ℤ) = α ^ 3 * α ^ m by
        rw [show (m + 3 : ℤ) = ((3 + m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_add],
      show φ ^ (-(2 * n : ℤ)) = (φ ^ (2 * n))⁻¹ by
        rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast],
      div_eq_mul_inv]
    ring
  have habs_exp : |Real.exp Γ₂ - 1| < 7.62 * φ ^ (-(k : ℝ) / 2) :=
    hexp_eq ▸ abs_lambda2_lt hk hn hsol
  have hb_le : 7.62 * φ ^ (-(k : ℝ) / 2) ≤ 0.1 := by
    have hk12 : (12 : ℝ) ≤ (k : ℝ) / 2 := by
      have : (361 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 361 ≤ k)
      linarith
    have hpow12 : (76.2 : ℝ) < φ ^ ((k : ℝ) / 2) := by
      have h32 : (3 : ℝ) / 2 < φ := by linarith [phi_gt_161]
      have hp : ((3 : ℝ) / 2) ^ 12 < φ ^ 12 := pow_lt_pow_left₀ h32 (by norm_num) (by omega)
      have hle : φ ^ 12 ≤ φ ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_natCast φ 12]
        exact Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le (by norm_num; linarith)
      linarith [show (76.2 : ℝ) < ((3 : ℝ) / 2) ^ 12 by norm_num]
    rw [neg_div, Real.rpow_neg hφ_pos.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hφ_pos _)]
    linarith
  have hdeWeger := abs_lt_neg_log_one_sub_div_mul_of_abs_exp_sub_one_lt
    (a := 0.1) (by norm_num) (by norm_num) habs_exp hb_le
  have hlog09 : -Real.log (1 - 0.1) < 0.105361 := by
    have hid : -Real.log (1 - (0.1 : ℝ)) = Real.log 2 + Real.log 5 - 2 * Real.log 3 := by
      rw [show (1 - (0.1 : ℝ)) = (3 : ℝ) ^ 2 / (2 * 5) by norm_num,
        Real.log_div (by positivity) (by norm_num), Real.log_pow,
        Real.log_mul (by norm_num) (by norm_num)]
      push_cast; ring
    rw [hid]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9, Real.log_three_gt_d9]
  have hlogφ_gt : (0.4812 : ℝ) < Real.log φ := by
    have h := logPhi_lo_lt; rw [logPhi_lo_def] at h; linarith
  have hcoeff : (-Real.log (1 - 0.1) / 0.1) * 7.62 / Real.log φ < 16.84 := by
    rw [div_lt_iff₀ hlogφ_pos]
    have hnum : (-Real.log (1 - 0.1) / 0.1) * 7.62 < 8.03 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]; linarith
    linarith
  have hdiv_eq : (m : ℝ) * (Real.log α / Real.log φ) - (2 * n : ℝ) +
      Real.log (α ^ 3 * cAlphaReal * (φ + 2)) / Real.log φ = Γ₂ / Real.log φ := by
    dsimp [Γ₂]; field_simp [hlogφ_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hlogφ_pos]
  calc |Γ₂| / Real.log φ
      < ((-Real.log (1 - 0.1) / 0.1) * (7.62 * φ ^ (-(k : ℝ) / 2))) / Real.log φ :=
        div_lt_div_of_pos_right hdeWeger hlogφ_pos
    _ = ((-Real.log (1 - 0.1) / 0.1) * 7.62 / Real.log φ) * φ ^ (-(k : ℝ) / 2) := by ring
    _ < 16.84 * φ ^ (-(k : ℝ) / 2) :=
        mul_lt_mul_of_pos_right hcoeff (Real.rpow_pos_of_pos hφ_pos _)

/-- Step 1 Dujella–Pethő reduction (via `HighPrecLog.not_exists_largeK_step1` and $q_{236}$):
every solution of $P_n^{(k)} = N_m$ with $k > 360$ and $n \ge k + 2$ satisfies $k \le 1113$. -/
theorem large_k_le_1113 {k n m : ℕ} (hk : 360 < k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    k ≤ 1113 := by
  by_contra! hk_gt
  obtain ⟨_, _, hm_lt⟩ := large_k_matveev_bound hk hn hsol
  have hlin := large_k_linear_form_lt hk hn hsol
  refine not_exists_largeK_step1 (m := (m : ℤ)) (s := (2 * n : ℤ)) (k := (k : ℤ))
    (Int.natCast_nonneg m) (by push_cast; linarith) (by omega) ?_
  simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] using hlin

/-! ### 5. Step 2 Dujella–Pethő Reduction ($q_{75}$) and Final Elimination -/

private def d40 : ℕ := 10 ^ 40
private def d41 : ℕ := 10 ^ 41
private def d75 : ℕ := 10 ^ 75

private def qLK75 : ℕ := 1335292665688398825043234807094910232
private def pLK75 : ℤ := 1060674391271270552805180233470876221
private def m0LK75 : ℤ := 2203448921455472560756619868793878947

private def tau75Lo : ℤ :=
  794338513590538485705576714443146629404282170799982022664860218895555870579
private def tau75Hi : ℤ := tau75Lo + 1

private def a41Lo : ℕ := 146557123187676802665673122521993910802557
private def a41Hi : ℕ := a41Lo + 1
private def p41Lo : ℕ := 161803398874989484820458683436563811772030
private def p41Hi : ℕ := p41Lo + 1

private def muArg40Lo : ℕ := 22123988107264168103211497992341499127103
private def muArg40Hi : ℕ := 22123988107264168103211497992341499127105
private def logMu40Lo : ℤ := 7940773615891620557892228944219646884381
private def logMu40Hi : ℤ := 7940773615891620557892228944219646884385
private def logPhi40Lo : ℤ := 4812118250596034474977589134243684231351
private def logPhi40Hi : ℤ := logPhi40Lo + 1
private def mu40Lo : ℤ := 16501617795672554904443122620479845033855
private def mu40Hi : ℤ := 16501617795672554904443122620479845033868

private lemma tau75_bounds :
    (tau75Lo : ℝ) / (d75 : ℝ) ≤ Real.log Real.supergoldenRatio / Real.log Real.goldenRatio ∧
    Real.log Real.supergoldenRatio / Real.log Real.goldenRatio ≤ (tau75Hi : ℝ) / (d75 : ℝ) := by
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hd75 : (0 : ℝ) < (d75 : ℝ) := by unfold d75; positivity
  have hφ_lo := logPhi_lo_lt; rw [logPhi_lo_def] at hφ_lo
  have hφ_hi := lt_logPhi_hi; rw [logPhi_hi_def] at hφ_hi
  have hα_lo := logAlpha_lo_lt; rw [logAlpha_lo_def] at hα_lo
  have hα_hi := lt_logAlpha_hi; rw [logAlpha_hi_def] at hα_hi
  push_cast at hφ_lo hφ_hi hα_lo hα_hi
  refine ⟨(div_le_div_iff₀ hd75 hlogφ_pos).mpr ?_, (div_le_div_iff₀ hlogφ_pos hd75).mpr ?_⟩
  · have hZ : (tau75Lo : ℝ) *
        (48121182505960344749775891342436842313518433438566051966101816884016386760822178 : ℝ) ≤
        (38224508584003564132935849918485739375941642242019543002928393836165489055058318 : ℝ) *
          (d75 : ℝ) := by
      exact_mod_cast (by decide :
        tau75Lo *
          48121182505960344749775891342436842313518433438566051966101816884016386760822178 ≤
        38224508584003564132935849918485739375941642242019543002928393836165489055058318 *
          (d75 : ℤ))
    have hq : (tau75Lo : ℝ) *
        ((48121182505960344749775891342436842313518433438566051966101816884016386760822178 : ℝ) /
          (10 : ℝ) ^ 80) ≤
        ((38224508584003564132935849918485739375941642242019543002928393836165489055058318 : ℝ) /
          (10 : ℝ) ^ 80) * (d75 : ℝ) := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      exact hZ
    have hpos : (0 : ℝ) ≤ (tau75Lo : ℝ) := by exact_mod_cast (by decide : (0 : ℤ) ≤ tau75Lo)
    exact (mul_le_mul_of_nonneg_left hφ_hi.le hpos).trans
      (hq.trans (mul_le_mul_of_nonneg_right hα_lo.le hd75.le))
  · have hZ :
        (38224508584003564132935849918485739375941642242019543002928393836165489055058319 : ℝ) *
          (d75 : ℝ) ≤
        (tau75Hi : ℝ) *
          (48121182505960344749775891342436842313518433438566051966101816884016386760822177 : ℝ) :=
      by
      exact_mod_cast (by decide :
        38224508584003564132935849918485739375941642242019543002928393836165489055058319 *
          (d75 : ℤ) ≤
        tau75Hi *
          48121182505960344749775891342436842313518433438566051966101816884016386760822177)
    have hq :
        ((38224508584003564132935849918485739375941642242019543002928393836165489055058319 : ℝ) /
          (10 : ℝ) ^ 80) * (d75 : ℝ) ≤
        (tau75Hi : ℝ) *
          ((48121182505960344749775891342436842313518433438566051966101816884016386760822177 : ℝ) /
            (10 : ℝ) ^ 80) := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      exact hZ
    have hpos : (0 : ℝ) ≤ (tau75Hi : ℝ) := by exact_mod_cast (by decide : (0 : ℤ) ≤ tau75Hi)
    exact ((mul_le_mul_of_nonneg_right hα_hi.le hd75.le).trans hq).trans
      (mul_le_mul_of_nonneg_left hφ_lo.le hpos)

private lemma frac_add_two_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (x + 2) ≤ y / (y + 2) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma muArg40_bounds :
    ((mkRat muArg40Lo d40 : ℚ) : ℝ) ≤
      Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2) ∧
    Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2) ≤
      ((mkRat muArg40Hi d40 : ℚ) : ℝ) := by
  have hd40 : (0 : ℝ) < (d40 : ℝ) := by unfold d40; positivity
  have hd41 : (0 : ℝ) < (d41 : ℝ) := by unfold d41; positivity
  have hα_lo : (a41Lo : ℝ) / (d41 : ℝ) ≤ Real.supergoldenRatio := by
    have h := alpha_lo_lt; rw [alpha_lo_def] at h; push_cast at h
    refine (?_ : (a41Lo : ℝ) / (d41 : ℝ) ≤ _).trans h.le
    rw [div_le_div_iff₀ hd41 (by positivity)]
    have hZ : (a41Lo : ℝ) * (10 : ℝ) ^ 80 ≤
        (146557123187676802665673122521993910802557756847228570164318311124926299668501784 : ℝ) *
          (d41 : ℝ) := by
      exact_mod_cast (by decide :
        a41Lo * 10 ^ 80 ≤
          146557123187676802665673122521993910802557756847228570164318311124926299668501784 * d41)
    exact hZ
  have hα_hi : Real.supergoldenRatio ≤ (a41Hi : ℝ) / (d41 : ℝ) := by
    have h := lt_alpha_hi; rw [alpha_hi_def] at h; push_cast at h
    refine h.le.trans ?_
    rw [div_le_div_iff₀ (by positivity) hd41]
    exact_mod_cast (by decide :
      146557123187676802665673122521993910802557756847228570164318311124926299668501785 * d41 ≤
        a41Hi * 10 ^ 80)
  have hφ_lo : (p41Lo : ℝ) / (d41 : ℝ) ≤ Real.goldenRatio := by
    have h := phi_lo_lt; rw [phi_lo_def] at h; push_cast at h
    refine (?_ : (p41Lo : ℝ) / (d41 : ℝ) ≤ _).trans h.le
    rw [div_le_div_iff₀ hd41 (by positivity)]
    exact_mod_cast (by decide :
      p41Lo * 10 ^ 80 ≤
        161803398874989484820458683436563811772030917980576286213544862270526046281890244 * d41)
  have hφ_hi : Real.goldenRatio ≤ (p41Hi : ℝ) / (d41 : ℝ) := by
    have h := lt_phi_hi; rw [phi_hi_def] at h; push_cast at h
    refine h.le.trans ?_
    rw [div_le_div_iff₀ (by positivity) hd41]
    exact_mod_cast (by decide :
      161803398874989484820458683436563811772030917980576286213544862270526046281890245 * d41 ≤
        p41Hi * 10 ^ 80)
  have hc_eq : Real.supergoldenRatio ^ 3 * cAlphaReal =
      Real.supergoldenRatio ^ 3 / (Real.supergoldenRatio ^ 3 + 2) := by rw [cAlphaReal_def]; ring
  have hfrac_lo := hc_eq.symm ▸
    frac_add_two_mono (by positivity) (pow_le_pow_left₀ (by positivity) hα_lo 3)
  have hfrac_hi := hc_eq.symm ▸
    frac_add_two_mono (pow_nonneg Real.supergoldenRatio_pos.le 3)
      (pow_le_pow_left₀ Real.supergoldenRatio_pos.le hα_hi 3)
  have hrew : ∀ (a p : ℕ),
      (((a : ℝ) / (d41 : ℝ)) ^ 3 / (((a : ℝ) / (d41 : ℝ)) ^ 3 + 2)) *
        ((p : ℝ) / (d41 : ℝ) + 2) * (d40 : ℝ) =
      (a : ℝ) ^ 3 * ((p : ℝ) + 2 * (d41 : ℝ)) * (d40 : ℝ) /
        (((a : ℝ) ^ 3 + 2 * (d41 : ℝ) ^ 3) * (d41 : ℝ)) := fun a p ↦ by
    have h1 : 0 < ((a : ℝ) / (d41 : ℝ)) ^ 3 + 2 := by positivity
    have h2 : ((a : ℝ) ^ 3 + 2 * (d41 : ℝ) ^ 3) * (d41 : ℝ) ≠ 0 := by positivity
    field_simp [hd41.ne', h1.ne', h2]
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]; push_cast
  constructor
  · have hloR : (muArg40Lo : ℝ) * (((a41Lo : ℝ) ^ 3 + 2 * (d41 : ℝ) ^ 3) * (d41 : ℝ)) ≤
        (a41Lo : ℝ) ^ 3 * ((p41Lo : ℝ) + 2 * (d41 : ℝ)) * (d40 : ℝ) := by
      exact_mod_cast (by decide :
        muArg40Lo * ((a41Lo ^ 3 + 2 * d41 ^ 3) * d41) ≤
          a41Lo ^ 3 * (p41Lo + 2 * d41) * d40)
    have hstep : (muArg40Lo : ℝ) / (d40 : ℝ) ≤
        (((a41Lo : ℝ) / (d41 : ℝ)) ^ 3 / (((a41Lo : ℝ) / (d41 : ℝ)) ^ 3 + 2)) *
          ((p41Lo : ℝ) / (d41 : ℝ) + 2) := by
      rw [div_le_iff₀ hd40, hrew, le_div_iff₀ (by positivity)]; exact hloR
    exact hstep.trans (mul_le_mul hfrac_lo (by linarith) (by positivity)
      (mul_nonneg (pow_nonneg Real.supergoldenRatio_pos.le 3)
        (by linarith [one_sixth_lt_cAlphaReal])))
  · have hhiR : (a41Hi : ℝ) ^ 3 * ((p41Hi : ℝ) + 2 * (d41 : ℝ)) * (d40 : ℝ) ≤
        (muArg40Hi : ℝ) * (((a41Hi : ℝ) ^ 3 + 2 * (d41 : ℝ) ^ 3) * (d41 : ℝ)) := by
      exact_mod_cast (by decide :
        a41Hi ^ 3 * (p41Hi + 2 * d41) * d40 ≤
          muArg40Hi * ((a41Hi ^ 3 + 2 * d41 ^ 3) * d41))
    have hstep : (((a41Hi : ℝ) / (d41 : ℝ)) ^ 3 / (((a41Hi : ℝ) / (d41 : ℝ)) ^ 3 + 2)) *
          ((p41Hi : ℝ) / (d41 : ℝ) + 2) ≤ (muArg40Hi : ℝ) / (d40 : ℝ) := by
      rw [le_div_iff₀ hd40, hrew, div_le_iff₀ (by positivity)]; exact hhiR
    exact (mul_le_mul hfrac_hi (by linarith)
      (by linarith [Real.one_lt_goldenRatio]) (by positivity)).trans hstep

private lemma mu40_bounds :
    (mu40Lo : ℝ) / (d40 : ℝ) ≤
      Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
        Real.log Real.goldenRatio ∧
    Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
        Real.log Real.goldenRatio ≤
      (mu40Hi : ℝ) / (d40 : ℝ) := by
  have hd40 : (0 : ℝ) < (d40 : ℝ) := by unfold d40; positivity
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have harg := muArg40_bounds
  have hlo_pos : (0 : ℚ) < mkRat muArg40Lo d40 := by
    rw [Rat.mkRat_eq_div]; exact div_pos (by exact_mod_cast (by decide : 0 < muArg40Lo))
      (by exact_mod_cast (by decide : 0 < d40))
  have hhi_pos : (0 : ℚ) < mkRat muArg40Hi d40 := by
    rw [Rat.mkRat_eq_div]; exact div_pos (by exact_mod_cast (by decide : 0 < muArg40Hi))
      (by exact_mod_cast (by decide : 0 < d40))
  have hlogMu_lo : (logMu40Lo : ℝ) / (d40 : ℝ) ≤
      Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) := by
    have hq : ((mkRat logMu40Lo d40 : ℚ) : ℝ) <
        ((logRatInterval (mkRat muArg40Lo d40)).1 : ℝ) := by
      exact_mod_cast (qpLt_iff (qpOfRat_den_ne_zero _) (qpOfRat_den_ne_zero _)).mp
        (by decide : qpLt (qpOfRat (mkRat logMu40Lo d40))
          (qpOfRat (logRatInterval (mkRat muArg40Lo d40)).1) = true)
    have hcast : ((mkRat logMu40Lo d40 : ℚ) : ℝ) = (logMu40Lo : ℝ) / (d40 : ℝ) := by
      rw [Rat.mkRat_eq_div]; push_cast; rfl
    rw [← hcast]
    exact hq.le.trans ((mem_logRatInterval hlo_pos).1.trans
      (Real.log_le_log (Rat.cast_pos.mpr hlo_pos) harg.1))
  have hlogMu_hi :
      Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) ≤
        (logMu40Hi : ℝ) / (d40 : ℝ) := by
    have hq : ((logRatInterval (mkRat muArg40Hi d40)).2 : ℝ) <
        ((mkRat logMu40Hi d40 : ℚ) : ℝ) := by
      exact_mod_cast (qpLt_iff (qpOfRat_den_ne_zero _) (qpOfRat_den_ne_zero _)).mp
        (by decide : qpLt (qpOfRat (logRatInterval (mkRat muArg40Hi d40)).2)
          (qpOfRat (mkRat logMu40Hi d40)) = true)
    have hcast : ((mkRat logMu40Hi d40 : ℚ) : ℝ) = (logMu40Hi : ℝ) / (d40 : ℝ) := by
      rw [Rat.mkRat_eq_div]; push_cast; rfl
    rw [← hcast]
    have harg_pos : 0 < Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2) :=
      (Rat.cast_pos.mpr hlo_pos).trans_le harg.1
    exact ((Real.log_le_log harg_pos harg.2).trans (mem_logRatInterval hhi_pos).2).trans hq.le
  have hφ40_lo : (logPhi40Lo : ℝ) / (d40 : ℝ) ≤ Real.log Real.goldenRatio := by
    have h := logPhi_lo_lt; rw [logPhi_lo_def] at h; push_cast at h
    refine (?_ : (logPhi40Lo : ℝ) / (d40 : ℝ) ≤ _).trans h.le
    rw [div_le_div_iff₀ hd40 (by positivity)]
    exact_mod_cast (by decide :
      logPhi40Lo * (10 ^ 80 : ℤ) ≤
        48121182505960344749775891342436842313518433438566051966101816884016386760822177 *
          (d40 : ℤ))
  have hφ40_hi : Real.log Real.goldenRatio ≤ (logPhi40Hi : ℝ) / (d40 : ℝ) := by
    have h := lt_logPhi_hi; rw [logPhi_hi_def] at h; push_cast at h
    refine h.le.trans ?_
    rw [div_le_div_iff₀ (by positivity) hd40]
    exact_mod_cast (by decide :
      48121182505960344749775891342436842313518433438566051966101816884016386760822178 *
        (d40 : ℤ) ≤ logPhi40Hi * (10 ^ 80 : ℤ))
  refine ⟨(div_le_div_iff₀ hd40 hlogφ_pos).mpr ?_, (div_le_div_iff₀ hlogφ_pos hd40).mpr ?_⟩
  · have hZ : (mu40Lo : ℝ) * (logPhi40Hi : ℝ) ≤ (logMu40Lo : ℝ) * (d40 : ℝ) := by
      exact_mod_cast (by decide : mu40Lo * logPhi40Hi ≤ logMu40Lo * (d40 : ℤ))
    have hpos : (0 : ℝ) ≤ (mu40Lo : ℝ) := by exact_mod_cast (by decide : (0 : ℤ) ≤ mu40Lo)
    have hq : (mu40Lo : ℝ) * ((logPhi40Hi : ℝ) / (d40 : ℝ)) ≤
        ((logMu40Lo : ℝ) / (d40 : ℝ)) * (d40 : ℝ) := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd40]; exact hZ
    exact (mul_le_mul_of_nonneg_left hφ40_hi hpos).trans
      (hq.trans (mul_le_mul_of_nonneg_right hlogMu_lo hd40.le))
  · have hZ : (logMu40Hi : ℝ) * (d40 : ℝ) ≤ (mu40Hi : ℝ) * (logPhi40Lo : ℝ) := by
      exact_mod_cast (by decide : logMu40Hi * (d40 : ℤ) ≤ mu40Hi * logPhi40Lo)
    have hpos : (0 : ℝ) ≤ (mu40Hi : ℝ) := by exact_mod_cast (by decide : (0 : ℤ) ≤ mu40Hi)
    have hq : ((logMu40Hi : ℝ) / (d40 : ℝ)) * (d40 : ℝ) ≤
        (mu40Hi : ℝ) * ((logPhi40Lo : ℝ) / (d40 : ℝ)) := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd40]; exact hZ
    exact ((mul_le_mul_of_nonneg_right hlogMu_hi hd40.le).trans hq).trans
      (mul_le_mul_of_nonneg_left hφ40_lo hpos)

/-- Section 3.4 Step 2 Dujella–Pethő reduction via the convergent $p_{75} / q_{75}$ of
$\tau = \log \alpha / \log \varphi$: no integers $0 \le m \le 8 \times 10^{34}$, $s \in \mathbb{Z}$,
and $k \ge 361$ satisfy
$|m \tau - s + \mu_{\mathrm{LK}}| < 16.84\,\varphi^{-k/2}$. -/
theorem not_exists_largeK_step2 {m s k : ℤ} (hm0 : 0 ≤ m) (hmM : (m : ℝ) ≤ 8e34)
    (hk : 361 ≤ k) :
    ¬ (|(m : ℝ) * (Real.log Real.supergoldenRatio / Real.log Real.goldenRatio) - (s : ℝ) +
          Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
            Real.log Real.goldenRatio| <
        16.84 * Real.goldenRatio ^ (-(k : ℝ) / 2)) := by
  set τ : ℝ := Real.log Real.supergoldenRatio / Real.log Real.goldenRatio
  set μ : ℝ := Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
    Real.log Real.goldenRatio
  have hτ := tau75_bounds
  have hμ := mu40_bounds
  have hd75 : (0 : ℝ) < (d75 : ℝ) := by unfold d75; positivity
  have hd40 : (0 : ℝ) < (d40 : ℝ) := by unfold d40; positivity
  have hq_nat : 0 < qLK75 := by decide
  have hq_pos : (0 : ℝ) < (qLK75 : ℝ) := Nat.cast_pos.mpr hq_nat
  have hτ_loR : -(5 / (10 ^ 37 : ℝ)) ≤
      (tau75Lo : ℝ) / (d75 : ℝ) * (qLK75 : ℝ) - (pLK75 : ℝ) := by
    have hZ : -(5 : ℝ) * (10 ^ 38 : ℝ) ≤
        (tau75Lo : ℝ) * (qLK75 : ℝ) - (pLK75 : ℝ) * (d75 : ℝ) := by
      exact_mod_cast (by decide :
        -5 * (10 ^ 38 : ℤ) ≤ tau75Lo * (qLK75 : ℤ) - pLK75 * (d75 : ℤ))
    have hd_split : (d75 : ℝ) = (10 ^ 37 : ℝ) * (10 ^ 38 : ℝ) := by unfold d75; norm_num
    have hrew : (tau75Lo : ℝ) / (d75 : ℝ) * (qLK75 : ℝ) - (pLK75 : ℝ) =
        ((tau75Lo : ℝ) * (qLK75 : ℝ) - (pLK75 : ℝ) * (d75 : ℝ)) / (d75 : ℝ) := by
      field_simp [hd75.ne']
    rw [hrew, ← neg_div, div_le_div_iff₀ (by positivity) hd75]; nlinarith [hd_split]
  have hτ_hiR : (tau75Hi : ℝ) / (d75 : ℝ) * (qLK75 : ℝ) - (pLK75 : ℝ) ≤ 0 := by
    have hZ : (tau75Hi : ℝ) * (qLK75 : ℝ) - (pLK75 : ℝ) * (d75 : ℝ) ≤ 0 := by
      exact_mod_cast (by decide : tau75Hi * (qLK75 : ℤ) - pLK75 * (d75 : ℤ) ≤ 0)
    have hrew : (tau75Hi : ℝ) / (d75 : ℝ) * (qLK75 : ℝ) - (pLK75 : ℝ) =
        ((tau75Hi : ℝ) * (qLK75 : ℝ) - (pLK75 : ℝ) * (d75 : ℝ)) / (d75 : ℝ) := by
      field_simp [hd75.ne']
    rw [hrew]; exact div_nonpos_of_nonpos_of_nonneg hZ hd75.le
  have hτ_dist : Real.distInt (τ * (qLK75 : ℝ)) ≤ 5 / (10 ^ 37 : ℝ) := by
    refine (Real.distInt_le_abs_sub_int _ pLK75).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [mul_le_mul_of_nonneg_right hτ.1 hq_pos.le]
    · linarith [mul_le_mul_of_nonneg_right hτ.2 hq_pos.le]
  have hμ_loR : -(1 / 2 : ℝ) < (mu40Lo : ℝ) / (d40 : ℝ) * (qLK75 : ℝ) - (m0LK75 : ℝ) := by
    have hZ : -(d40 : ℝ) < 2 * ((mu40Lo : ℝ) * (qLK75 : ℝ) - (m0LK75 : ℝ) * (d40 : ℝ)) := by
      exact_mod_cast (by decide :
        -(d40 : ℤ) < 2 * (mu40Lo * (qLK75 : ℤ) - m0LK75 * (d40 : ℤ)))
    have hrew : (mu40Lo : ℝ) / (d40 : ℝ) * (qLK75 : ℝ) - (m0LK75 : ℝ) =
        ((mu40Lo : ℝ) * (qLK75 : ℝ) - (m0LK75 : ℝ) * (d40 : ℝ)) / (d40 : ℝ) := by
      field_simp [hd40.ne']
    rw [hrew, lt_div_iff₀ hd40]; linarith
  have hμ_hiR : (mu40Hi : ℝ) / (d40 : ℝ) * (qLK75 : ℝ) - (m0LK75 : ℝ) ≤ -(481 / 1000 : ℝ) := by
    have hZ : 1000 * ((mu40Hi : ℝ) * (qLK75 : ℝ) - (m0LK75 : ℝ) * (d40 : ℝ)) ≤
        -481 * (d40 : ℝ) := by
      exact_mod_cast (by decide :
        1000 * (mu40Hi * (qLK75 : ℤ) - m0LK75 * (d40 : ℤ)) ≤ -481 * (d40 : ℤ))
    have hrew : (mu40Hi : ℝ) / (d40 : ℝ) * (qLK75 : ℝ) - (m0LK75 : ℝ) =
        ((mu40Hi : ℝ) * (qLK75 : ℝ) - (m0LK75 : ℝ) * (d40 : ℝ)) / (d40 : ℝ) := by
      field_simp [hd40.ne']
    rw [hrew, div_le_iff₀ hd40]; linarith
  have hμ_dist : (481 / 1000 : ℝ) ≤ Real.distInt (μ * (qLK75 : ℝ)) := by
    obtain ⟨n, hn⟩ := Real.exists_int_distInt_eq (μ * (qLK75 : ℝ))
    have hnhalf : |μ * (qLK75 : ℝ) - (n : ℝ)| ≤ 1 / 2 := hn ▸ Real.distInt_le_half _
    have hμ_neg : μ * (qLK75 : ℝ) - (m0LK75 : ℝ) ≤ -(481 / 1000 : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hμ.2 hq_pos.le]
    have hμ_gt : -(1 / 2 : ℝ) < μ * (qLK75 : ℝ) - (m0LK75 : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hμ.1 hq_pos.le]
    have hdiff : |((m0LK75 - n : ℤ) : ℝ)| < 1 := by
      rw [Int.cast_sub, show (m0LK75 : ℝ) - (n : ℝ) =
        (μ * (qLK75 : ℝ) - (n : ℝ)) - (μ * (qLK75 : ℝ) - (m0LK75 : ℝ)) by ring]
      exact (abs_sub _ _).trans_lt
        (by rw [abs_of_neg (by linarith : μ * (qLK75 : ℝ) - (m0LK75 : ℝ) < 0)]; linarith)
    have hnm : m0LK75 = n := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff))
    rw [hn, ← hnm, abs_of_neg (by linarith)]; linarith
  have hε : (44 / 100 : ℝ) ≤
      Real.distInt (μ * (qLK75 : ℝ)) - 8e34 * Real.distInt (τ * (qLK75 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hτ_dist (by norm_num : (0 : ℝ) ≤ 8e34)
    linarith [show (8e34 : ℝ) * (5 / (10 ^ 37 : ℝ)) = 4 / 100 by norm_num]
  have hq_abs_ge : (44 / 100 : ℝ) ≤ (qLK75 : ℝ) * |(m : ℝ) * τ - (s : ℝ) + μ| :=
    hε.trans (dujella_petho_lower_bound hq_nat τ μ 8e34 hm0 hmM s)
  intro hlt
  have hφ_gt1 := Real.one_lt_goldenRatio
  have hφ_pos := zero_lt_one.trans hφ_gt1
  have hpow361 : (1618 / 1000 : ℝ) ^ 361 < (Real.goldenRatio ^ ((k : ℝ) / 2)) ^ 2 := by
    have hrpow_sq : (Real.goldenRatio ^ ((k : ℝ) / 2)) ^ 2 = Real.goldenRatio ^ (k : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hφ_pos.le, div_mul_cancel₀ _ (by norm_num)]
    rw [hrpow_sq]
    exact (pow_lt_pow_left₀ phi_gt_1618 (by norm_num) (by omega)).trans_le
      (Real.rpow_natCast Real.goldenRatio 361 ▸
        Real.rpow_le_rpow_of_exponent_le hφ_gt1.le (by exact_mod_cast hk))
  have hstep_sq : ((16.84 : ℝ) * (qLK75 : ℝ)) ^ 2 <
      (44 / 100 : ℝ) ^ 2 * (1618 / 1000 : ℝ) ^ 361 := by
    have hc := Nat.cast_lt (α := ℝ).mpr (by decide :
      (1684 * qLK75) ^ 2 * ((1000 ^ 19) ^ 19) < 44 ^ 2 * ((1618 ^ 19) ^ 19))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
    rw [← pow_mul, ← pow_mul] at hc
    have hden : (0 : ℝ) < (100 : ℝ) ^ 2 * (1000 : ℝ) ^ 361 := by positivity
    have h1 := div_lt_div_of_pos_right hc hden
    have hL : (1684 * (qLK75 : ℝ)) ^ 2 * (1000 : ℝ) ^ 361 / ((100 : ℝ) ^ 2 * (1000 : ℝ) ^ 361) =
        ((16.84 : ℝ) * (qLK75 : ℝ)) ^ 2 := by
      rw [mul_div_mul_right _ _ (by positivity : (1000 : ℝ) ^ 361 ≠ 0)]; ring
    have hR : (44 : ℝ) ^ 2 * (1618 : ℝ) ^ 361 / ((100 : ℝ) ^ 2 * (1000 : ℝ) ^ 361) =
        (44 / 100 : ℝ) ^ 2 * (1618 / 1000 : ℝ) ^ 361 := by
      rw [div_pow, div_pow, div_mul_div_comm]
    rwa [hL, hR] at h1
  have hsq_lt : ((16.84 : ℝ) * (qLK75 : ℝ)) ^ 2 <
      ((44 / 100 : ℝ) * Real.goldenRatio ^ ((k : ℝ) / 2)) ^ 2 := by
    conv_rhs => rw [mul_pow]
    exact hstep_sq.trans (mul_lt_mul_of_pos_left hpow361 (by norm_num))
  have hbound : (16.84 : ℝ) * (qLK75 : ℝ) < (44 / 100 : ℝ) * Real.goldenRatio ^ ((k : ℝ) / 2) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hphi_k_pos : 0 < Real.goldenRatio ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hφ_pos _
  have hrhs_lt : (qLK75 : ℝ) * (16.84 * Real.goldenRatio ^ (-(k : ℝ) / 2)) < (44 / 100 : ℝ) := by
    rw [neg_div, Real.rpow_neg hφ_pos.le,
      show (qLK75 : ℝ) * (16.84 * (Real.goldenRatio ^ ((k : ℝ) / 2))⁻¹) =
        (16.84 * (qLK75 : ℝ)) / Real.goldenRatio ^ ((k : ℝ) / 2) by ring,
      div_lt_iff₀ hphi_k_pos]
    linarith
  linarith [mul_lt_mul_of_pos_left hlt hq_pos]

/-- Main theorem of Section 3.4 of `arXiv:2307.03919v1`: there are no solutions to
$P_n^{(k)} = N_m$ with $k > 360$ and $n \ge k + 2$. -/
theorem no_solution_large_k {k n m : ℕ} (hk : 360 < k) (hn : k + 2 ≤ n) :
    Int.kPellStdSeq k n ≠ (narayana m : ℤ) := by
  intro hsol
  have hk1113 : k ≤ 1113 := large_k_le_1113 hk hn hsol
  have hn_ub := (lemma_3_1 (by omega) hn hsol).2
  have hm_lt := (eq_3_14 (by omega) hn hsol).2
  have hkR : (k : ℝ) ≤ 1113 := by exact_mod_cast hk1113
  have hlogk_le : Real.log k < 7.0256 := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
      (by linarith : (k : ℝ) ≤ 3 ^ 2 * 5 ^ 3)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hlogk_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hn34 : (n : ℝ) < 3.13e34 := by
    have hk5 : (k : ℝ) ^ 5 ≤ (1113 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hkR 5
    have hlk3 : Real.log k ^ 3 < (7.0256 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlogk_le hlogk_nn (by norm_num)
    have hmul : (k : ℝ) ^ 5 * Real.log k ^ 3 ≤ (1113 : ℝ) ^ 5 * (7.0256 : ℝ) ^ 3 :=
      mul_le_mul hk5 hlk3.le (by positivity) (by positivity)
    have hnum : (5.28e16 : ℝ) * ((1113 : ℝ) ^ 5 * (7.0256 : ℝ) ^ 3) < 3.13e34 := by norm_num
    nlinarith
  have hm34 : (m : ℝ) ≤ 8e34 := by linarith
  have hlin := large_k_linear_form_lt hk hn hsol
  refine not_exists_largeK_step2 (m := (m : ℤ)) (s := (2 * n : ℤ)) (k := (k : ℤ))
    (Int.natCast_nonneg m) (by push_cast; exact hm34) (by omega) ?_
  simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] using hlin

end

end Papers.arxiv_2307_03919
