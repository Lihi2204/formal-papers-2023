module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Papers.arxiv_2311_13047.BinetError
import Papers.arxiv_2311_13047.HeightsAndAnalytic
import Papers.arxiv_2311_13047.LLLReduction
import Papers.arxiv_2311_13047.LogApprox
import Papers.arxiv_2311_13047.SmallNApprox
import Papers.arxiv_2311_13047.SmoothLinearApprox
import Papers.arxiv_2311_13047.UpperBoundN

/-!
# 7-Smooth $k$-Generalized Lucas Bounds and 4D LLL Elimination

This module formalizes Section 4.1 (`\label{lem4.1}`) and Section 4.2 (4D LLL elimination for
$k > 1000$ and $59 \le k, n \le 620$) of Batte and Luca (`arXiv:2311.13047v1`), building on
`SmoothLinearApprox.lean`.

## Main declarations

- `Papers.arxiv_2311_13047.tight_seven_smooth_n_bound`, `Papers.arxiv_2311_13047.lemma4_1_a`:
  Matveev upper bounds on $n$ when $P(L_n^{(k)}) \le 7$.
- `Papers.arxiv_2311_13047.exists_counterexample_lemma4_1_b`: counterexample at $k = 10^{21}$,
  $n = 2$ showing `\label{lem4.1}(b)` requires $n \ge k + 1$.
- `Papers.arxiv_2311_13047.lemma4_1_b`: repaired `\label{lem4.1}(b)` for $n \ge k + 1$.
- `Papers.arxiv_2311_13047.seven_smooth_k_le_592`,
  `Papers.arxiv_2311_13047.no_seven_smooth_ge_59_le_620`: 4D LLL elimination bounds.
-/

public section

open Finset IntermediateField

namespace Papers.arxiv_2311_13047

/-! ### 1. Tight 7-Smooth Upper Bounds, Counterexample, and Lemma `\label{lem4.1}` -/

private lemma log_three_lt_bound : Real.log 3 ≤ 1.1023 := by
  have h98 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have hsplit : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_pow, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]

private lemma prod_four_primes_log_lt :
    Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7 ≤ 2.407 := by
  have h2 : Real.log 2 ≤ 0.69315 := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3 ≤ 1.1023 := log_three_lt_bound
  have h5 : Real.log 5 ≤ 1.6118 := by
    have h25 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 24)
    have hs : Real.log ((25 : ℝ) / 24) = 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num,
        Real.log_pow, show (24 : ℝ) = 2 ^ (3 : ℕ) * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; ring
    linarith [Real.log_two_lt_d9]
  have h7 : Real.log 7 ≤ 1.9545 := by
    have h87 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
    have hs : Real.log ((8 : ℝ) / 7) = 3 * Real.log 2 - Real.log 7 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hp2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hp3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hp5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hp7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  calc Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7
      ≤ 0.69315 * 1.1023 * 1.6118 * 1.9545 := by gcongr
    _ ≤ 2.407 := by norm_num

private lemma mul_absLogHeight₁_combined_lt_four_k_log_k {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * NumberField.absLogHeight₁ ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) <
      4 * (k : ℝ) * Real.log k := by
  have h1 := mul_absLogHeight₁_two_mul_sub_one_mul_binetCoeff_lt hk
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num at h1 ⊢
    have hlog : Real.log 6 + Real.log 42 < 4 * (2 : ℝ) * Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        show 4 * (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (8 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ (4 : ℕ) := by
      have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by nlinarith
      calc (81 : ℝ) = 9 ^ 2 := by norm_num
        _ ≤ ((k : ℝ) ^ (2 : ℕ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hk2 2
        _ = (k : ℝ) ^ (4 : ℕ) := by ring
    have h6 : Real.log 6 ≤ Real.log ((k : ℝ) ^ (4 : ℕ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h18 : Real.log (18 * (k : ℝ) + 6) ≤ Real.log ((k : ℝ) ^ (4 : ℕ)) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((k : ℝ) - 3)])
    have hmul := mul_le_mul_of_nonneg_left h18 (by linarith : 0 ≤ (k : ℝ) - 1)
    have hpow4 : Real.log ((k : ℝ) ^ (4 : ℕ)) = 4 * Real.log k := by rw [Real.log_pow]; norm_num
    rw [hpow4] at h6 hmul; linarith

private lemma absLogHeight₁_prime_eq_log {p : ℕ} (hp : p.Prime) :
    NumberField.absLogHeight₁ (p : ℝ) = Real.log p := by
  have h := absLogHeight₁_rat_div_eq_log_max (p := (p : ℤ)) (q := 1) le_rfl isCoprime_one_right
  simp only [Int.cast_natCast, Nat.cast_one, div_one, Nat.abs_cast] at h
  rw [h, max_eq_left (by exact_mod_cast hp.one_le)]

/-- Tight 7-smooth upper bound on $n$: for $k \ge 2$, $n \ge k + 1$, and $P(L_n^{(k)}) \le 7$,
$$n < 8.5 \cdot 10^{20} \cdot k^7 (\log k)^3.$$ -/
private lemma tight_seven_smooth_matveev {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    ((n - 1 : ℕ) : ℝ) * Real.log (dominantRoot k) <
      2.55e18 * (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) + Real.log 6 := by
  classical
  have hpos : genLucasNat k n ≠ 0 := (genLucasNat_pos (by omega : 1 ≤ k) n).ne'
  obtain ⟨a, b, c, d, hfact⟩ := exists_seven_smooth_exps hpos hp
  let β : Fin 4 → ℕ := ![a, b, c, d]
  let K := ℚ⟮dominantRoot k⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (isIntegral_dominantRoot hk).tower_top
  let aK : K := AdjoinSimple.gen ℚ (dominantRoot k)
  let cK : K := (2 * aK - 1) * binetCoeff k aK
  have hcK_coe : (cK : ℝ) = (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by
    change (algebraMap K ℝ) cK = _
    simp only [cK, binetCoeff_def, map_mul, map_sub, map_div₀, map_add, map_one, map_ofNat, aK]; rfl
  let γ : Fin 6 → K := fun i ↦
    if i.1 < 4 then (Nat.nth Nat.Prime i.1 : K) else if i.1 = 4 then cK else aK
  let expb : Fin 6 → ℤ := fun i ↦
    if hi : i.1 < 4 then (β ⟨i.1, hi⟩ : ℤ) else if i.1 = 4 then -1 else -((n - 1 : ℕ) : ℤ)
  have hγ_coe_lt : ∀ {i : Fin 6}, i.1 < 4 → (γ i : ℝ) = (Nat.nth Nat.Prime i.1 : ℝ) := fun hi ↦ by
    simp [γ, hi]
  have hγ_coe_4 : (γ ⟨4, by decide⟩ : ℝ) =
      (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by simp [γ, hcK_coe]
  have hγ_coe_5 : (γ ⟨5, by decide⟩ : ℝ) = dominantRoot k := by simp [γ, aK]
  have hγ_pos : ∀ i : Fin 6, 0 < (γ i : ℝ) := fun i ↦ by
    fin_cases i
    · rw [hγ_coe_lt (by decide)]; norm_num [Nat.nth_prime_zero_eq_two]
    · rw [hγ_coe_lt (by decide)]; norm_num [Nat.nth_prime_one_eq_three]
    · rw [hγ_coe_lt (by decide)]; norm_num [Nat.nth_prime_two_eq_five]
    · rw [hγ_coe_lt (by decide)]; norm_num [Nat.nth_prime_three_eq_seven]
    · rw [hγ_coe_4]; exact mul_pos (by linarith [one_lt_dominantRoot hk]) (binetCoeff_pos hk)
    · rw [hγ_coe_5]; exact dominantRoot_pos hk
  have hprod_eq : PaperLib.Real.mulLinearFormSubOne expb (fun i ↦ (γ i : ℝ)) =
      (genLucasNat k n : ℝ) *
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
          dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_six]
    have h0 : (γ 0 : ℝ) ^ expb 0 = (2 : ℝ) ^ a := by
      rw [hγ_coe_lt (by decide)]; simp [expb, β, Nat.nth_prime_zero_eq_two]
    have h1 : (γ 1 : ℝ) ^ expb 1 = (3 : ℝ) ^ b := by
      rw [hγ_coe_lt (by decide)]; simp [expb, β, Nat.nth_prime_one_eq_three]
    have h2 : (γ 2 : ℝ) ^ expb 2 = (5 : ℝ) ^ c := by
      rw [hγ_coe_lt (by decide)]; simp [expb, β, Nat.nth_prime_two_eq_five]
    have h3 : (γ 3 : ℝ) ^ expb 3 = (7 : ℝ) ^ d := by
      rw [hγ_coe_lt (by decide)]; simp [expb, β, Nat.nth_prime_three_eq_seven]
    have h4 : (γ 4 : ℝ) ^ expb 4 =
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ := by
      change (γ ⟨4, by decide⟩ : ℝ) ^ expb 4 = _
      rw [hγ_coe_4, show expb 4 = -1 by simp [expb], zpow_neg_one]
    have h5 : (γ 5 : ℝ) ^ expb 5 = dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) := by
      change (γ ⟨5, by decide⟩ : ℝ) ^ expb 5 = _
      rw [hγ_coe_5, show expb 5 = -((n - 1 : ℕ) : ℤ) by simp [expb]]
    rw [h0, h1, h2, h3, h4, h5]
    have hfactR :
        (genLucasNat k n : ℝ) = (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (7 : ℝ) ^ d := by
      exact_mod_cast hfact
    rw [hfactR]
  have hΛ : PaperLib.Real.mulLinearFormSubOne expb (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hprod_eq]; exact binet_mulLinearFormSubOne_ne_zero hk hn
  obtain ⟨ha_lt, hb_lt, hc_lt, hd_lt⟩ := seven_smooth_exps_lt hk (by omega) hfact
  have hB : ∀ i : Fin 6, |(expb i : ℝ)| ≤ (n : ℝ) + 1 := fun i ↦ by
    by_cases hi : i.1 < 4
    · have hbi : expb i = (β ⟨i.1, hi⟩ : ℤ) := by simp [expb, hi]
      rw [hbi, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      have hβ_le : ∀ j : Fin 4, β j ≤ n + 1 := fun j ↦ by
        fin_cases j
        · exact ha_lt.le
        · exact hb_lt.le
        · exact hc_lt.le
        · exact hd_lt.le
      exact_mod_cast hβ_le ⟨i.1, hi⟩
    · by_cases hi4 : i.1 = 4
      · have hbi : expb i = -1 := by simp [expb, hi4]
        rw [hbi]; norm_num
      · have hbi : expb i = -((n - 1 : ℕ) : ℤ) := by simp [expb, hi, hi4]
        rw [hbi, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : n - 1 ≤ n + 1)
  have hfinD : Module.finrank ℚ K = k := finrank_adjoin_dominantRoot hk
  let A : Fin 6 → ℝ := fun i ↦
    if i.1 < 4 then (k : ℝ) * Real.log (Nat.nth Nat.Prime i.1)
    else if i.1 = 4 then 4 * (k : ℝ) * Real.log k else (7 / 10 : ℝ)
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogk_gt : 0.69 < Real.log k := by
    linarith [Real.log_le_log two_pos hk_real, Real.log_two_gt_d9]
  have hA : ∀ i : Fin 6,
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := fun i ↦ by
    rw [hfinD]
    by_cases hi : i.1 < 4
    · rw [show A i = (k : ℝ) * Real.log (Nat.nth Nat.Prime i.1) by simp [A, hi], hγ_coe_lt hi]
      set pi := Nat.nth Nat.Prime i.1
      have hpi_prime : pi.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
      have hlog_pos : 0 < Real.log pi := Real.log_pos (by exact_mod_cast hpi_prime.one_lt)
      have hlogpi_gt : 0.69 < Real.log pi := by
        linarith [Real.log_le_log two_pos (by exact_mod_cast hpi_prime.two_le : (2 : ℝ) ≤ pi),
          Real.log_two_gt_d9]
      rw [absLogHeight₁_prime_eq_log hpi_prime, abs_of_pos hlog_pos]
      exact max_le le_rfl (max_le (le_mul_of_one_le_left hlog_pos.le (by linarith)) (by nlinarith))
    · fin_cases i
      · exact absurd (by decide : (0 : Fin 6).1 < 4) hi
      · exact absurd (by decide : (1 : Fin 6).1 < 4) hi
      · exact absurd (by decide : (2 : Fin 6).1 < 4) hi
      · exact absurd (by decide : (3 : Fin 6).1 < 4) hi
      · change max ((k : ℝ) * NumberField.absLogHeight₁ (γ ⟨4, by decide⟩ : ℝ))
            (max |Real.log (γ ⟨4, by decide⟩ : ℝ)| 0.16) ≤ 4 * (k : ℝ) * Real.log k
        rw [hγ_coe_4]
        have h4k_ge : 4 ≤ 4 * (k : ℝ) * Real.log k := by nlinarith
        have hlog_c :
            |Real.log ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))| < 1 := by
          have h2a_gt : 2 < 2 * dominantRoot k - 1 := by
            have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
              exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
            have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
              rw [inv_pow, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
            linarith [two_mul_one_sub_lt_dominantRoot hk]
          have h2a_lt : 2 * dominantRoot k - 1 < 3 := by linarith [dominantRoot_lt_two hk]
          have hprod_gt1 : 1 < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by
            nlinarith [(binetCoeff_bounds hk).1]
          have hprod_lt : (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) < 9 / 4 := by
            nlinarith [(binetCoeff_bounds hk).2]
          rw [abs_of_pos (Real.log_pos hprod_gt1)]
          have hlog_le := Real.log_le_sub_one_of_pos (by positivity :
            (0 : ℝ) < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) / 2)
          rw [Real.log_div (by positivity) two_ne_zero] at hlog_le
          linarith [Real.log_two_lt_d9]
        exact max_le (mul_absLogHeight₁_combined_lt_four_k_log_k hk).le
          (max_le (hlog_c.le.trans (by linarith)) (by linarith))
      · change max ((k : ℝ) * NumberField.absLogHeight₁ (γ ⟨5, by decide⟩ : ℝ))
            (max |Real.log (γ ⟨5, by decide⟩ : ℝ)| 0.16) ≤ (7 / 10 : ℝ)
        rw [hγ_coe_5]
        have hmul_ht : (k : ℝ) * NumberField.absLogHeight₁ (dominantRoot k) < 7 / 10 :=
          (lt_div_iff₀' (by positivity : (0 : ℝ) < k)).mp (absLogHeight₁_dominantRoot_lt hk)
        have hlog_a : |Real.log (dominantRoot k)| < 7 / 10 := by
          rw [abs_of_pos (Real.log_pos (one_lt_dominantRoot hk))]
          exact (Real.log_lt_log (dominantRoot_pos hk) (dominantRoot_lt_two hk)).trans
            (by linarith [Real.log_two_lt_d9])
        exact max_le hmul_ht.le (max_le hlog_a.le (by norm_num))
  have hub : |PaperLib.Real.mulLinearFormSubOne expb (fun i ↦ (γ i : ℝ))| ≤
      6 * dominantRoot k ^ (-((n - 1 : ℕ) : ℝ)) := by
    rw [hprod_eq]
    have ha_pos := dominantRoot_pos hk
    have ha15 : (3 : ℝ) / 2 < dominantRoot k := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
        rw [inv_pow, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
      linarith [two_mul_one_sub_lt_dominantRoot hk]
    have hden_gt1 : 1 < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by
      nlinarith [(binetCoeff_bounds hk).1]
    have hden_pos : 0 < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
        dominantRoot k ^ (n - 1) := by positivity
    have herr := abs_genLucas_sub_binet_lt hk (by omega : (2 : ℤ) - k ≤ (n : ℤ))
    have hcast : (genLucas k (n : ℤ) : ℝ) = (genLucasNat k n : ℝ) := by rw [genLucas_natCast]; rfl
    have hzpow : dominantRoot k ^ ((n : ℤ) - 1) = dominantRoot k ^ (n - 1) := by
      rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hcast, hzpow] at herr
    have hid : (genLucasNat k n : ℝ) *
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
          dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) - 1 =
        ((genLucasNat k n : ℝ) -
          binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) *
            dominantRoot k ^ (n - 1)) /
          ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
            dominantRoot k ^ (n - 1)) := by
      rw [zpow_neg, zpow_natCast]
      set c := (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)
      set p := dominantRoot k ^ (n - 1)
      have hc0 : c ≠ 0 := by positivity
      have hp0 : p ≠ 0 := pow_ne_zero (n - 1) ha_pos.ne'
      field_simp [hc0, hp0]; ring
    rw [hid, abs_div, abs_of_pos hden_pos, Real.rpow_neg ha_pos.le, Real.rpow_natCast,
      div_le_iff₀ hden_pos]
    have hle6 : 3 / 2 ≤ 6 * ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) := by
      nlinarith
    have hrhs_eq : 6 * (dominantRoot k ^ (n - 1))⁻¹ *
          ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
            dominantRoot k ^ (n - 1)) =
        6 * ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) := by
      field_simp [pow_ne_zero (n - 1) ha_pos.ne']
    linarith only [herr.le, hle6, hrhs_eq]
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev K hγ_pos hΛ hB hA
    (by norm_num : (0 : ℝ) < 6) (dominantRoot_pos hk) hub
  have hprodA : ∏ i : Fin 6, A i = (k : ℝ) ^ 5 * Real.log k *
      (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7) * 4 * (7 / 10 : ℝ) := by
    rw [Fin.prod_univ_six]
    have h0 : A 0 = (k : ℝ) * Real.log 2 := by simp [A, Nat.nth_prime_zero_eq_two]
    have h1 : A 1 = (k : ℝ) * Real.log 3 := by simp [A, Nat.nth_prime_one_eq_three]
    have h2 : A 2 = (k : ℝ) * Real.log 5 := by simp [A, Nat.nth_prime_two_eq_five]
    have h3 : A 3 = (k : ℝ) * Real.log 7 := by simp [A, Nat.nth_prime_three_eq_seven]
    have h4 : A 4 = 4 * (k : ℝ) * Real.log k := by simp [A]
    have h5 : A 5 = (7 / 10 : ℝ) := by simp [A]
    rw [h0, h1, h2, h3, h4, h5]; ring
  have h1logk : 1 + Real.log k ≤ 2.45 * Real.log k := by
    have hl2 : Real.log 2 ≤ Real.log k := Real.log_le_log two_pos hk_real
    have hinv : 1 / Real.log 2 ≤ 1.45 := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]; linarith [Real.log_two_gt_d9]
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log k := by
      rw [one_div_mul_eq_div, one_le_div (Real.log_pos one_lt_two)]; exact hl2
    nlinarith
  have h1logn : 1 + Real.log ((n : ℝ) + 1) ≤ 1.73 * Real.log ((n : ℝ) + 1) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
    have hlog4 : 2 * Real.log 2 ≤ Real.log ((n : ℝ) + 1) := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) (by norm_num; linarith)
    linarith [Real.log_two_gt_d9]
  have hlogk_pos : 0 < Real.log k := by linarith
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hrhs_bound : PaperLib.Real.matveevLowerBoundRHS 6 (Module.finrank ℚ K) ((n : ℝ) + 1) A <
      2.55e18 * (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) := by
    rw [PaperLib.Real.matveevLowerBoundRHS_def, hfinD, hprodA]
    have hplog : 0 ≤ Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7 := by
      have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
      have h5 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)
      have h7 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7)
      positivity
    have h6rpow : (6 : ℝ) ^ (4.5 : ℝ) < 3175 := by
      have h1 : (6 : ℝ) ^ (4.5 : ℝ) = (6 : ℝ) ^ (4 : ℕ) * (6 : ℝ) ^ (0.5 : ℝ) := by
        rw [← Real.rpow_natCast (6 : ℝ) 4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]; norm_num
      have hsq : ((6 : ℝ) ^ (0.5 : ℝ)) ^ 2 = 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
      have h2 : (6 : ℝ) ^ (0.5 : ℝ) < (24495 / 10000 : ℝ) := by
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (0.5 : ℝ)]
      rw [h1]; norm_num at h2 ⊢; linarith
    have hk7n : 0 < (k : ℝ) ^ 7 * Real.log k := by positivity
    have hplog_le := prod_four_primes_log_lt
    have hconst_pos : (0 : ℝ) < 1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ)) := by norm_num
    have h1 : (6 : ℝ) ^ (4.5 : ℝ) * (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7) <
        3175 * 2.407 := by
      calc (6 : ℝ) ^ (4.5 : ℝ) * (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7)
          ≤ (6 : ℝ) ^ (4.5 : ℝ) * 2.407 := by gcongr
        _ < 3175 * 2.407 := by gcongr
    have h1234 : (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) *
        ((6 : ℝ) ^ (4.5 : ℝ) * (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7)) *
        ((1 + Real.log k) * (1 + Real.log ((n : ℝ) + 1))) <
        (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) * (3175 * 2.407) *
        ((2.45 * Real.log k) * (1.73 * Real.log ((n : ℝ) + 1))) := by
      calc (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) *
            ((6 : ℝ) ^ (4.5 : ℝ) * (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7)) *
            ((1 + Real.log k) * (1 + Real.log ((n : ℝ) + 1)))
          < (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) * (3175 * 2.407) *
            ((1 + Real.log k) * (1 + Real.log ((n : ℝ) + 1))) := by gcongr
        _ ≤ (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) * (3175 * 2.407) *
            ((2.45 * Real.log k) * (1.73 * Real.log ((n : ℝ) + 1))) := by gcongr
    have hmul_k := mul_lt_mul_of_pos_right h1234 hk7n
    have hlhs : 1.4 * 30 ^ (6 + 3) * ((6 : ℕ) : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ 2 *
          (1 + Real.log k) * (1 + Real.log ((n : ℝ) + 1)) *
          ((k : ℝ) ^ 5 * Real.log k *
            (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7) * 4 * (7 / 10 : ℝ)) =
        (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) *
          ((6 : ℝ) ^ (4.5 : ℝ) * (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7)) *
          ((1 + Real.log k) * (1 + Real.log ((n : ℝ) + 1))) * ((k : ℝ) ^ 7 * Real.log k) := by
      norm_num; ring
    have hrhs_le : (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) * (3175 * 2.407) *
          ((2.45 * Real.log k) * (1.73 * Real.log ((n : ℝ) + 1))) *
          ((k : ℝ) ^ 7 * Real.log k) ≤
        2.55e18 * (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) := by
      have hk7 : 0 ≤ (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) := by positivity
      have hnum : (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) * (3175 * 2.407) * (2.45 * 1.73) ≤
          2.55e18 := by norm_num
      calc (1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) * (3175 * 2.407) *
            ((2.45 * Real.log k) * (1.73 * Real.log ((n : ℝ) + 1))) *
            ((k : ℝ) ^ 7 * Real.log k)
          = ((1.4 * 30 ^ 9 * (4 * (7 / 10 : ℝ))) * (3175 * 2.407) * (2.45 * 1.73)) *
              ((k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1)) := by ring
        _ ≤ 2.55e18 * ((k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hnum hk7
        _ = 2.55e18 * (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) := by ring
    exact (hlhs ▸ hmul_k).trans_le hrhs_le
  linarith only [hmat, hrhs_bound]

/-- Tight 7-smooth upper bound on $n$: for $k \ge 2$, $n \ge k + 1$, and $P(L_n^{(k)}) \le 7$,
$$n < 8.5 \cdot 10^{20} \cdot k^7 (\log k)^3.$$ -/
theorem tight_seven_smooth_n_bound {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogk_gt : 0.69 < Real.log k := by
    linarith [Real.log_le_log two_pos hk_real, Real.log_two_gt_d9]
  have hlogk_pos : 0 < Real.log k := by linarith
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hmat := tight_seven_smooth_matveev hk hn hp
  have hlog_a_pos : 0 < Real.log (dominantRoot k) := Real.log_pos (one_lt_dominantRoot hk)
  have hinv_a := inv_log_dominantRoot_lt hk
  have hn1_lt : ((n - 1 : ℕ) : ℝ) <
      (2.55e18 * (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) + Real.log 6) *
        (21 / 10 : ℝ) := by
    have hsum_pos : 0 < 2.55e18 * (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) +
        Real.log 6 := by
      have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
      positivity
    calc ((n - 1 : ℕ) : ℝ)
        < (2.55e18 * (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) + Real.log 6) *
            (Real.log (dominantRoot k))⁻¹ := by
          rw [← div_eq_mul_inv, lt_div_iff₀ hlog_a_pos]; exact hmat
      _ < _ := mul_lt_mul_of_pos_left hinv_a hsum_pos
  have htail_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) := by
    have hk128 : (128 : ℝ) ≤ (k : ℝ) ^ 7 := by
      exact_mod_cast (show 2 ^ 7 ≤ k ^ 7 from Nat.pow_le_pow_left hk 7)
    have hlogk_sq : (0.45 : ℝ) ≤ Real.log k ^ 2 := by nlinarith
    have hlogn_ge : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
      have h4le := Real.log_le_log (by norm_num) hn4
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h4le
      norm_num at h4le
      linarith [Real.log_two_gt_d9]
    have hmul1 : (128 : ℝ) * 0.45 ≤ (k : ℝ) ^ 7 * Real.log k ^ 2 :=
      mul_le_mul hk128 hlogk_sq (by norm_num) (by positivity)
    have hmul2 : (128 * 0.45 : ℝ) * 1 ≤ ((k : ℝ) ^ 7 * Real.log k ^ 2) * Real.log ((n : ℝ) + 1) :=
      mul_le_mul hmul1 hlogn_ge (by norm_num) (by positivity)
    linarith
  have hlog6_lt : Real.log 6 * (21 / 10 : ℝ) + 2 < 10 := by
    have hlog6 : Real.log 6 < 2 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
      have h32 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) two_ne_zero] at h32
      linarith only [Real.log_two_lt_d9, h32]
    linarith only [hlog6]
  have hn_eq : (n : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) + 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  let T : ℝ := 5.4e18 * (k : ℝ) ^ 7 * Real.log k ^ 2
  have hdiv_lt : ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) < T := by
    have hprod_nn : 0 ≤ (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) := by positivity
    have h10 : 10 ≤ 10 * ((k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1)) := by
      linarith only [htail_ge1]
    have hnum : (2.55e18 * (21 / 10 : ℝ) + 10) ≤ 5.4e18 := by norm_num
    have hmain : (2.55e18 * (21 / 10 : ℝ) + 10) *
        ((k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1)) ≤ T * Real.log ((n : ℝ) + 1) := by
      dsimp [T]; rw [show 5.4e18 * (k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1) =
        5.4e18 * ((k : ℝ) ^ 7 * Real.log k ^ 2 * Real.log ((n : ℝ) + 1)) by ring]
      exact mul_le_mul_of_nonneg_right hnum hprod_nn
    have hmul_lt : (n : ℝ) + 1 < T * Real.log ((n : ℝ) + 1) := by
      linarith only [hn1_lt, hlog6_lt, h10, hmain, hn_eq]
    exact (div_lt_iff₀ hlogn_pos).mpr hmul_lt
  have hT_gt : (4 * ((1 : ℕ) : ℝ) ^ 2) ^ (1 : ℕ) < T := by
    have hk128 : (128 : ℝ) ≤ (k : ℝ) ^ 7 := by
      exact_mod_cast (show 2 ^ 7 ≤ k ^ 7 from Nat.pow_le_pow_left hk 7)
    have hlogk_sq : (0.45 : ℝ) ≤ Real.log k ^ 2 := by nlinarith
    dsimp [T]; nlinarith
  have hn1_gt : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
  have hguz := lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt (by decide : 1 ≤ 1) hT_gt hn1_gt
    (by simpa only [pow_one] using hdiv_lt)
  rw [pow_one, pow_one] at hguz
  have hlogT_lt : Real.log T < (43.2 / 0.69 + 9) * Real.log k := by
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlogT_eq : Real.log T =
        Real.log 5.4e18 + 7 * Real.log k + 2 * Real.log (Real.log k) := by
      dsimp [T]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (pow_ne_zero 7 hk_pos.ne'), Real.log_pow, Real.log_pow]
      push_cast; ring
    have he54 : (5.4e18 : ℝ) < Real.exp 43.2 := by
      have he43 : (2.718 : ℝ) ^ 43 < Real.exp 43 := by
        rw [show (43 : ℝ) = (43 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      have he02 : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
      have hexp : Real.exp 43 * Real.exp 0.2 = Real.exp 43.2 := by rw [← Real.exp_add]; norm_num
      have h1 : (5.4e18 : ℝ) < (2.718 : ℝ) ^ 43 * 1.2 := by norm_num
      nlinarith [he43, he02]
    have hlog54 : Real.log 5.4e18 < 43.2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr he54
    have h43 : Real.log 5.4e18 < (43.2 / 0.69) * Real.log k := by nlinarith
    have hllk : Real.log (Real.log k) ≤ Real.log k := by
      linarith [Real.log_le_sub_one_of_pos hlogk_pos]
    rw [hlogT_eq]; linarith
  have hT_nn : 0 ≤ T := by positivity
  calc (n : ℝ) < (n : ℝ) + 1 := by linarith
    _ < (2 : ℝ) * T * Real.log T := hguz
    _ ≤ (2 : ℝ) * T * ((43.2 / 0.69 + 9) * Real.log k) := by gcongr
    _ = (2 * 5.4e18 * (43.2 / 0.69 + 9)) * (k : ℝ) ^ 7 * Real.log k ^ 3 := by dsimp [T]; ring
    _ ≤ 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 := by
        have hpos_k7 : 0 ≤ (k : ℝ) ^ 7 := by positivity
        have hpos_lk3 : 0 ≤ Real.log k ^ 3 := by positivity
        have hnum : (2 * 5.4e18 * (43.2 / 0.69 + 9) : ℝ) ≤ 8.5e20 := by norm_num
        gcongr

/-- Lemma `\label{lem4.1}`(a): if $k \ge 2$, $n \ge 3$, and $P(L_n^{(k)}) \le 7$, then
$n < 1.4 \cdot 10^{27} k^7 (\log k)^3$. -/
theorem lemma4_1_a {k n : ℕ} (hk : 2 ≤ k) (_hn : 3 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    (n : ℝ) < 1.4e27 * (k : ℝ) ^ 7 * Real.log k ^ 3 := by
  rcases le_or_gt n k with hnk | hkn
  · have hlogk : 0.69 < Real.log k := by
      linarith [Real.log_le_log two_pos (by exact_mod_cast hk : (2 : ℝ) ≤ k), Real.log_two_gt_d9]
    have hsq : (0.69 : ℝ) ^ 2 ≤ Real.log k ^ 2 := by nlinarith
    have hcube : (0.32 : ℝ) < Real.log k ^ 3 := by nlinarith
    have hk7 : (n : ℝ) ≤ (k : ℝ) ^ 7 := by
      exact_mod_cast hnk.trans (Nat.le_self_pow (by decide) k)
    have hk7_pos : (0 : ℝ) < (k : ℝ) ^ 7 := by positivity
    nlinarith
  · have htight := tight_seven_smooth_n_bound hk hkn hp
    have hnn : 0 ≤ (k : ℝ) ^ 7 * Real.log k ^ 3 := by
      have : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      positivity
    nlinarith

/-- Counterexample showing that `\label{lem4.1}`(b) in `arXiv:2311.13047v1` fails without the
hypothesis $n \ge k + 1$: for $k = 10^{21}$ and $n = 2$, $P(L_2^{(10^{21})}) = 3 \le 7$,
$k > 1000$, and yet $k \ge 1.64 \cdot 10^{20}$. -/
theorem exists_counterexample_lemma4_1_b :
    ∃ k n : ℕ, 2 ≤ k ∧ 2 ≤ n ∧ largestPrimeFactorNat (genLucasNat k n) ≤ 7 ∧
      1000 < k ∧ ¬ ((k : ℝ) < 1.64e20 ∧ (n : ℝ) < 4.6e173) := by
  refine ⟨10 ^ 21, 2, by decide, le_rfl, ?_, by decide, ?_⟩
  · have hval : genLucasNat (10 ^ 21) 2 = 3 := by
      rw [genLucasNat_eq_three_mul_two_pow le_rfl (by decide)]; norm_num
    rw [hval, largestPrimeFactorNat_le_iff (by decide) (by decide)]
    exact fun p _ hd ↦ (Nat.le_of_dvd (by decide) hd).trans (by decide)
  · norm_num

private lemma mul_ten_pow_le_two_pow_sub_four {k : ℕ} (hk : 1001 ≤ k) :
    8.5e20 * (k : ℝ) ^ 10 ≤ (2 : ℝ) ^ (k - 4) := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact (by norm_num : (8.5e20 : ℝ) * ((1001 : ℕ) : ℝ) ^ 10 ≤ (2 : ℝ) ^ 170).trans
      (pow_le_pow_right₀ (by norm_num) (by decide : 170 ≤ 1001 - 4))
  | succ m hm ih =>
    have hm_real : (1001 : ℝ) ≤ m := by exact_mod_cast hm
    have hpow10 : ((m + 1 : ℕ) : ℝ) ^ 10 ≤ 2 * (m : ℝ) ^ 10 := by
      calc ((m + 1 : ℕ) : ℝ) ^ 10 = ((m : ℝ) + 1) ^ 10 := by push_cast; rfl
        _ ≤ ((1002 / 1001 : ℝ) * (m : ℝ)) ^ 10 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 10
        _ = (1002 / 1001 : ℝ) ^ 10 * (m : ℝ) ^ 10 := by rw [mul_pow]
        _ ≤ 2 * (m : ℝ) ^ 10 := by gcongr; norm_num
    rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ' (2 : ℝ) (m - 4)]
    calc 8.5e20 * ((m + 1 : ℕ) : ℝ) ^ 10 ≤ 2 * (8.5e20 * (m : ℝ) ^ 10) := by linarith
      _ ≤ 2 * (2 : ℝ) ^ (m - 4) := by gcongr

private lemma tight_bound_lt_two_pow_sub_four {k : ℕ} (hk : 1000 < k) :
    8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 ≤ (2 : ℝ) ^ (k - 4) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hcube : Real.log k ^ 3 ≤ (k : ℝ) ^ 3 :=
    pow_le_pow_left₀ hlog_nn (by linarith [Real.log_le_sub_one_of_pos hk_pos]) 3
  have hk_10 : 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 ≤ 8.5e20 * (k : ℝ) ^ 10 := by
    calc 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3
        ≤ 8.5e20 * (k : ℝ) ^ 7 * (k : ℝ) ^ 3 := by gcongr
      _ = 8.5e20 * (k : ℝ) ^ 10 := by ring
  exact hk_10.trans (mul_ten_pow_le_two_pow_sub_four (by omega))

private lemma seven_smooth_vec_abs_le {k n e2 e3 e5 e7 : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n)
    (hfact : genLucasNat k n = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) (i : Fin 4) :
    |((![(e2 : ℤ) - n + 2, (e3 : ℤ) - 1, (e5 : ℤ), (e7 : ℤ)] i : ℤ) : ℝ)| ≤ (n : ℝ) := by
  obtain ⟨ha_lt, hb_lt, hc_lt, hd_lt⟩ := seven_smooth_exps_lt hk hn hfact
  fin_cases i
  · change |(((e2 : ℤ) - n + 2 : ℤ) : ℝ)| ≤ (n : ℝ)
    push_cast; rw [abs_le]
    have ha_le : (e2 : ℝ) ≤ n := by exact_mod_cast (by omega : e2 ≤ n)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    exact ⟨by linarith [show (0 : ℝ) ≤ e2 by positivity], by linarith⟩
  · change |(((e3 : ℤ) - 1 : ℤ) : ℝ)| ≤ (n : ℝ)
    push_cast; rw [abs_le]
    have hb_le : (e3 : ℝ) ≤ n := by exact_mod_cast (by omega : e3 ≤ n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact ⟨by linarith [show (0 : ℝ) ≤ e3 by positivity], by linarith⟩
  · change |((e5 : ℤ) : ℝ)| ≤ (n : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : e5 ≤ n)
  · change |((e7 : ℤ) : ℝ)| ≤ (n : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : e7 ≤ n)

private lemma seven_smooth_gt_1000_bound {k n : ℕ} (hk : 1000 < k) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    (k : ℝ) < 7e16 ∧ (n : ℝ) < 5e143 := by
  have hk2 : 2 ≤ k := by omega
  have htight := tight_seven_smooth_n_bound hk2 hn hp
  have hn_le_2km4 : n ≤ 2 ^ (k - 4) := by
    exact_mod_cast (htight.trans_le (tight_bound_lt_two_pow_sub_four hk)).le
  have hpos : genLucasNat k n ≠ 0 := (genLucasNat_pos (by omega : 1 ≤ k) n).ne'
  obtain ⟨a, b, c, d, hfact⟩ := exists_seven_smooth_exps hpos hp
  let x : Fin 4 → ℤ := ![(a : ℤ) - n + 2, (b : ℤ) - 1, (c : ℤ), (d : ℤ)]
  let γ : Fin 4 → (⊥ : IntermediateField ℚ ℝ) := fun i ↦ (Nat.nth Nat.Prime i.1 : _)
  have hγ_coe : ∀ i : Fin 4, (γ i : ℝ) = (Nat.nth Nat.Prime i.1 : ℝ) := fun _ ↦ by simp [γ]
  have hγ_pos : ∀ i : Fin 4, 0 < (γ i : ℝ) := fun i ↦ by
    rw [hγ_coe]; exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).pos
  have hexp_eq : PaperLib.Real.mulLinearFormSubOne x (fun i ↦ (γ i : ℝ)) =
      Real.exp (((a : ℝ) - n + 2) * Real.log 2 + ((b : ℝ) - 1) * Real.log 3 +
        (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7) - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_eq_exp_sub_one x hγ_pos, Fin.sum_univ_four]
    have h0 : Nat.nth Nat.Prime (0 : Fin 4).1 = 2 := Nat.nth_prime_zero_eq_two
    have h1 : Nat.nth Nat.Prime (1 : Fin 4).1 = 3 := Nat.nth_prime_one_eq_three
    have h2 : Nat.nth Nat.Prime (2 : Fin 4).1 = 5 := Nat.nth_prime_two_eq_five
    have h3 : Nat.nth Nat.Prime (3 : Fin 4).1 = 7 := Nat.nth_prime_three_eq_seven
    simp only [hγ_coe, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2,
      h3]
    push_cast; ring
  have hΛ : PaperLib.Real.mulLinearFormSubOne x (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hexp_eq]; intro h0
    have he1 := sub_eq_zero.mp h0
    rw [exp_tau2_eq (by omega) hfact, div_eq_one_iff_eq (by positivity)] at he1
    have hltR : (genLucasNat k n : ℝ) < 3 * (2 : ℝ) ^ (n - 2) := by
      exact_mod_cast genLucasNat_lt_three_mul_two_pow hk2 hn
    linarith
  have hB : ∀ i : Fin 4, |(x i : ℝ)| ≤ (n : ℝ) := fun i ↦
    seven_smooth_vec_abs_le hk2 (by omega : 3 ≤ n) hfact i
  let A : Fin 4 → ℝ := fun i ↦ Real.log (Nat.nth Nat.Prime i.1)
  have hA : ∀ i : Fin 4,
      max ((Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) : ℝ) *
          NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := fun i ↦ by
    rw [IntermediateField.finrank_bot, Nat.cast_one, one_mul, hγ_coe]
    have hp_prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
    have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime i.1) :=
      Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hpi2R : (2 : ℝ) ≤ (Nat.nth Nat.Prime i.1 : ℝ) := by exact_mod_cast hp_prime.two_le
    have hlog_gt16 : (0.16 : ℝ) ≤ Real.log (Nat.nth Nat.Prime i.1) := by
      linarith [Real.log_le_log two_pos hpi2R, Real.log_two_gt_d9]
    rw [absLogHeight₁_prime_eq_log hp_prime, abs_of_pos hlog_pos]
    exact max_le le_rfl (max_le le_rfl hlog_gt16)
  have hub : |PaperLib.Real.mulLinearFormSubOne x (fun i ↦ (γ i : ℝ))| ≤
      (6 * (n : ℝ)) * (2 : ℝ) ^ (-((k : ℕ) : ℝ)) := by
    rw [hexp_eq]
    have h1 := (exp_tau2_sub_one_lt_linear (by omega) hn hn_le_2km4 hfact).le
    rwa [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← div_eq_mul_inv]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev
    (⊥ : IntermediateField ℚ ℝ) hγ_pos hΛ hB hA
    (by positivity : (0 : ℝ) < 6 * n) two_pos hub
  have hprodA : ∏ i : Fin 4, A i = Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7 := by
    rw [Fin.prod_univ_four]
    have h0 : Nat.nth Nat.Prime (0 : Fin 4).1 = 2 := Nat.nth_prime_zero_eq_two
    have h1 : Nat.nth Nat.Prime (1 : Fin 4).1 = 3 := Nat.nth_prime_one_eq_three
    have h2 : Nat.nth Nat.Prime (2 : Fin 4).1 = 5 := Nat.nth_prime_two_eq_five
    have h3 : Nat.nth Nat.Prime (3 : Fin 4).1 = 7 := Nat.nth_prime_three_eq_seven
    simp only [A, h0, h1, h2, h3]; norm_num
  rw [PaperLib.Real.matveevLowerBoundRHS_def, IntermediateField.finrank_bot, Nat.cast_one, one_pow,
    Real.log_one, add_zero, mul_one, mul_one, hprodA] at hmat
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlogk_gt : 6.9 < Real.log k := by
    have he7 : Real.exp 7 < (2.7183 : ℝ) ^ 7 := by
      rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)
    have hexp : Real.exp 6.9 = Real.exp 7 / Real.exp 0.1 := by
      rw [eq_div_iff (Real.exp_pos 0.1).ne', ← Real.exp_add]; norm_num
    have he69 : Real.exp 6.9 < 1001 := by
      rw [hexp, div_lt_iff₀ (Real.exp_pos 0.1)]
      have h2 : (2.7183 : ℝ) ^ 7 < 1001 * 1.1 := by norm_num
      nlinarith [Real.add_one_le_exp (0.1 : ℝ)]
    exact (Real.lt_log_iff_exp_lt hk_pos).mpr
      (he69.trans_le (by exact_mod_cast (by omega : 1001 ≤ k)))
  have hlogk_pos : 0 < Real.log k := by linarith
  have hlogn_le : Real.log n < 17.1 * Real.log k := by
    have h1 : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 10 := by
      have hcube : Real.log k ^ 3 ≤ (k : ℝ) ^ 3 :=
        pow_le_pow_left₀ hlogk_pos.le (by linarith [Real.log_le_sub_one_of_pos hk_pos]) 3
      calc (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 := htight
        _ ≤ 8.5e20 * (k : ℝ) ^ 7 * (k : ℝ) ^ 3 := by gcongr
        _ = 8.5e20 * (k : ℝ) ^ 10 := by ring
    have h2 : Real.log n < Real.log 8.5e20 + 10 * Real.log k := by
      have hlt := Real.log_lt_log hn_pos h1
      rw [Real.log_mul (by norm_num) (pow_ne_zero 10 hk_pos.ne'), Real.log_pow] at hlt
      push_cast at hlt; exact hlt
    have he48_5 : (8.5e20 : ℝ) < Real.exp 48.5 := by
      have he48 : (2.718 : ℝ) ^ 48 < Real.exp 48 := by
        rw [show (48 : ℝ) = (48 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      have hexp : Real.exp 48 * Real.exp 0.5 = Real.exp 48.5 := by rw [← Real.exp_add]; norm_num
      have hlt : (8.5e20 : ℝ) < (2.718 : ℝ) ^ 48 * 1.5 := by norm_num
      nlinarith [Real.add_one_le_exp (0.5 : ℝ)]
    have hlog85 : Real.log 8.5e20 < 48.5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr he48_5
    have h485 : 48.5 < 7.1 * Real.log k := by nlinarith
    linarith
  have hlog6n_le : Real.log (6 * (n : ℝ)) < 2 + Real.log n := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    have hlog6 : Real.log 6 < 2 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
      linarith [Real.log_two_lt_d9, log_three_lt_bound]
    linarith
  have hrhs_total : (k : ℝ) * Real.log 2 < 6.8e14 * Real.log k := by
    have h4rpow : ((4 : ℕ) : ℝ) ^ (4.5 : ℝ) = 512 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((2 : ℕ) : ℝ) * (4.5 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h1n : 1 + Real.log n < 17.3 * Real.log k := by nlinarith
    have hplog : 0 ≤ Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7 :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by norm_num)))
        (Real.log_nonneg (by norm_num))
    have hmat_le : 1.4 * 30 ^ (4 + 3) * ((4 : ℕ) : ℝ) ^ (4.5 : ℝ) * (1 + Real.log n) *
        (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7) < 6.7e14 * Real.log k := by
      rw [h4rpow]
      calc 1.4 * 30 ^ (4 + 3) * 512 * (1 + Real.log n) *
            (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7)
          ≤ 1.4 * 30 ^ 7 * 512 * (1 + Real.log n) * 2.407 := by
            gcongr; exact prod_four_primes_log_lt
        _ < 1.4 * 30 ^ 7 * 512 * (17.3 * Real.log k) * 2.407 := by gcongr
        _ < 6.7e14 * Real.log k := by nlinarith
    have hlog6n_k : Real.log (6 * (n : ℝ)) < 1e13 * Real.log k := by nlinarith
    linarith
  have hdiv_lt : (k : ℝ) / Real.log k ^ (1 : ℕ) < 1e15 := by
    rw [pow_one, div_lt_iff₀ hlogk_pos]; nlinarith [Real.log_two_gt_d9]
  have hk_lt_guz := lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt (by decide : 1 ≤ 1)
    (by norm_num : (4 * ((1 : ℕ) : ℝ) ^ 2) ^ (1 : ℕ) < 1e15)
    (by exact_mod_cast (by omega : 1 < k) : (1 : ℝ) < k) hdiv_lt
  rw [pow_one, pow_one] at hk_lt_guz
  have hlog_1e15 : Real.log 1e15 < 35 := by
    have he35 : (2.718 : ℝ) ^ 35 < Real.exp 35 := by
      rw [show (35 : ℝ) = (35 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [show (1e15 : ℝ) < (2.718 : ℝ) ^ 35 by norm_num])
  have hk_lt : (k : ℝ) < 7e16 := by nlinarith
  have he39 : (7e16 : ℝ) < Real.exp 39 := by
    have he : (2.718 : ℝ) ^ 39 < Real.exp 39 := by
      rw [show (39 : ℝ) = (39 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    linarith [show (7e16 : ℝ) < (2.718 : ℝ) ^ 39 by norm_num]
  have hlogk_lt39 : Real.log k < 39 :=
    (Real.log_lt_log hk_pos hk_lt).trans ((Real.log_lt_iff_lt_exp (by norm_num)).mpr he39)
  refine ⟨hk_lt, ?_⟩
  calc (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 := htight
    _ < 8.5e20 * (7e16 : ℝ) ^ 7 * 39 ^ 3 := by gcongr
    _ < 5e143 := by norm_num

/-- Repaired Lemma `\label{lem4.1}`(b): if $k > 1000$, $n \ge k + 1$, and $P(L_n^{(k)}) \le 7$,
then $k < 1.64 \cdot 10^{20}$ and $n < 4.6 \cdot 10^{173}$. -/
theorem lemma4_1_b {k n : ℕ} (hk : 1000 < k) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    (k : ℝ) < 1.64e20 ∧ (n : ℝ) < 4.6e173 := by
  have ⟨hk_lt, hn_lt⟩ := seven_smooth_gt_1000_bound hk hn hp
  exact ⟨hk_lt.trans (by norm_num), hn_lt.trans (by norm_num)⟩

/-! ### 3. High-Precision Logarithms and 4D LLL Elimination -/

private def s7_2400 : ℕ := machinSum 2400 7 429
private def s15_2400 : ℕ := machinSum 2400 15 308
private def s17_2400 : ℕ := machinSum 2400 17 295
private def s31_2400 : ℕ := machinSum 2400 31 243

private def lo2_2400 : ℤ := 2 * ((s7_2400 : ℤ) - 1) + ((s17_2400 : ℤ) - 1)
private def hi2_2400 : ℤ := 2 * ((s7_2400 : ℤ) + 859) + ((s17_2400 : ℤ) + 591)
private def lo3_2400 : ℤ := 3 * ((s7_2400 : ℤ) - 1) + 2 * ((s17_2400 : ℤ) - 1)
private def hi3_2400 : ℤ := 3 * ((s7_2400 : ℤ) + 859) + 2 * ((s17_2400 : ℤ) + 591)
private def lo5_2400 : ℤ := 4 * lo2_2400 - hi3_2400 - ((s31_2400 : ℤ) + 487)
private def hi5_2400 : ℤ := 4 * hi2_2400 - lo3_2400 - ((s31_2400 : ℤ) - 1)
private def lo7_2400 : ℤ := 3 * lo2_2400 - ((s15_2400 : ℤ) + 617)
private def hi7_2400 : ℤ := 3 * hi2_2400 - ((s15_2400 : ℤ) - 1)

private lemma log_div_machin_identities :
    Real.log 2 = 2 * Real.log (((7 : ℝ) + 1) / ((7 : ℝ) - 1)) +
        Real.log (((17 : ℝ) + 1) / ((17 : ℝ) - 1)) ∧
      Real.log 3 = 3 * Real.log (((7 : ℝ) + 1) / ((7 : ℝ) - 1)) +
        2 * Real.log (((17 : ℝ) + 1) / ((17 : ℝ) - 1)) ∧
      Real.log 5 = 4 * Real.log 2 - Real.log 3 -
        Real.log (((31 : ℝ) + 1) / ((31 : ℝ) - 1)) ∧
      Real.log 7 = 3 * Real.log 2 -
        Real.log (((15 : ℝ) + 1) / ((15 : ℝ) - 1)) := by
  have h43 : Real.log (((7 : ℝ) + 1) / ((7 : ℝ) - 1)) = 2 * Real.log 2 - Real.log 3 := by
    rw [show ((7 : ℝ) + 1) / ((7 : ℝ) - 1) = (2 : ℝ) ^ (2 : ℕ) / 3 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
  have h98 : Real.log (((17 : ℝ) + 1) / ((17 : ℝ) - 1)) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show ((17 : ℝ) + 1) / ((17 : ℝ) - 1) = (3 : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
  have h1615 : Real.log (((31 : ℝ) + 1) / ((31 : ℝ) - 1)) =
      4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [show ((31 : ℝ) + 1) / ((31 : ℝ) - 1) = (2 : ℝ) ^ (4 : ℕ) / (3 * 5) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num; ring
  have h87 : Real.log (((15 : ℝ) + 1) / ((15 : ℝ) - 1)) = 3 * Real.log 2 - Real.log 7 := by
    rw [show ((15 : ℝ) + 1) / ((15 : ℝ) - 1) = (2 : ℝ) ^ (3 : ℕ) / 7 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma log_2400_enclosures :
    ((lo2_2400 : ℝ) ≤ (2 : ℝ) ^ 2400 * Real.log 2 ∧
        (2 : ℝ) ^ 2400 * Real.log 2 ≤ (hi2_2400 : ℝ)) ∧
      ((lo3_2400 : ℝ) ≤ (2 : ℝ) ^ 2400 * Real.log 3 ∧
        (2 : ℝ) ^ 2400 * Real.log 3 ≤ (hi3_2400 : ℝ)) ∧
      ((lo5_2400 : ℝ) ≤ (2 : ℝ) ^ 2400 * Real.log 5 ∧
        (2 : ℝ) ^ 2400 * Real.log 5 ≤ (hi5_2400 : ℝ)) ∧
      ((lo7_2400 : ℝ) ≤ (2 : ℝ) ^ 2400 * Real.log 7 ∧
        (2 : ℝ) ^ 2400 * Real.log 7 ≤ (hi7_2400 : ℝ)) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (2 : ℝ) ^ 2400 := ⟨_, rfl⟩
  have hb7 := machinSum_bounds (P := 2400) (m := 7) (N := 429) (by decide) (by decide +kernel)
  have hb15 := machinSum_bounds (P := 2400) (m := 15) (N := 308) (by decide) (by decide +kernel)
  have hb17 := machinSum_bounds (P := 2400) (m := 17) (N := 295) (by decide) (by decide +kernel)
  have hb31 := machinSum_bounds (P := 2400) (m := 31) (N := 243) (by decide) (by decide +kernel)
  rw [← hS] at hb7 hb15 hb17 hb31
  change (s7_2400 : ℝ) - 1 ≤ S * Real.log (((7 : ℝ) + 1) / ((7 : ℝ) - 1)) ∧
    S * Real.log (((7 : ℝ) + 1) / ((7 : ℝ) - 1)) ≤ (s7_2400 : ℝ) + (2 * (429 : ℝ) + 1) at hb7
  change (s15_2400 : ℝ) - 1 ≤ S * Real.log (((15 : ℝ) + 1) / ((15 : ℝ) - 1)) ∧
    S * Real.log (((15 : ℝ) + 1) / ((15 : ℝ) - 1)) ≤ (s15_2400 : ℝ) + (2 * (308 : ℝ) + 1) at hb15
  change (s17_2400 : ℝ) - 1 ≤ S * Real.log (((17 : ℝ) + 1) / ((17 : ℝ) - 1)) ∧
    S * Real.log (((17 : ℝ) + 1) / ((17 : ℝ) - 1)) ≤ (s17_2400 : ℝ) + (2 * (295 : ℝ) + 1) at hb17
  change (s31_2400 : ℝ) - 1 ≤ S * Real.log (((31 : ℝ) + 1) / ((31 : ℝ) - 1)) ∧
    S * Real.log (((31 : ℝ) + 1) / ((31 : ℝ) - 1)) ≤ (s31_2400 : ℝ) + (2 * (243 : ℝ) + 1) at hb31
  rcases log_div_machin_identities with ⟨id2, id3, id5, id7⟩
  have h2R : S * Real.log 2 =
      2 * (S * Real.log (((7 : ℝ) + 1) / ((7 : ℝ) - 1))) +
        S * Real.log (((17 : ℝ) + 1) / ((17 : ℝ) - 1)) := by rw [id2]; ring
  have h3R : S * Real.log 3 =
      3 * (S * Real.log (((7 : ℝ) + 1) / ((7 : ℝ) - 1))) +
        2 * (S * Real.log (((17 : ℝ) + 1) / ((17 : ℝ) - 1))) := by rw [id3]; ring
  have h5R : S * Real.log 5 =
      4 * (S * Real.log 2) - S * Real.log 3 -
        S * Real.log (((31 : ℝ) + 1) / ((31 : ℝ) - 1)) := by rw [id5]; ring
  have h7R : S * Real.log 7 =
      3 * (S * Real.log 2) - S * Real.log (((15 : ℝ) + 1) / ((15 : ℝ) - 1)) := by rw [id7]; ring
  rw [← hS]
  dsimp only [lo2_2400, hi2_2400, lo3_2400, hi3_2400, lo5_2400, hi5_2400, lo7_2400, hi7_2400]
  push_cast
  refine ⟨⟨by linarith only [hb7.1, hb17.1, h2R], by linarith only [hb7.2, hb17.2, h2R]⟩,
    ⟨by linarith only [hb7.1, hb17.1, h3R], by linarith only [hb7.2, hb17.2, h3R]⟩,
    ⟨by linarith only [hb7.1, hb7.2, hb17.1, hb17.2, hb31.2, h2R, h3R, h5R],
      by linarith only [hb7.1, hb7.2, hb17.1, hb17.2, hb31.1, h2R, h3R, h5R]⟩,
    ⟨by linarith only [hb7.1, hb17.1, hb15.2, h2R, h7R],
      by linarith only [hb7.2, hb17.2, hb15.1, h2R, h7R]⟩⟩

private def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
  a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
    a02 * (a10 * a21 - a11 * a20)

private def minorMat4 (A : Matrix (Fin 4) (Fin 4) ℤ) (r c : Fin 4) : ℤ :=
  let r0 : Fin 4 := if r.1 = 0 then 1 else 0
  let r1 : Fin 4 := if r.1 ≤ 1 then 2 else 1
  let r2 : Fin 4 := if r.1 ≤ 2 then 3 else 2
  let c0 : Fin 4 := if c.1 = 0 then 1 else 0
  let c1 : Fin 4 := if c.1 ≤ 1 then 2 else 1
  let c2 : Fin 4 := if c.1 ≤ 2 then 3 else 2
  det3 (A r0 c0) (A r0 c1) (A r0 c2) (A r1 c0) (A r1 c1) (A r1 c2)
    (A r2 c0) (A r2 c1) (A r2 c2)

private def adj4 (A : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ (if (i.1 + j.1) % 2 = 0 then 1 else -1) * minorMat4 A j i

private def det4 (A : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  A 0 0 * adj4 A 0 0 + A 0 1 * adj4 A 1 0 + A 0 2 * adj4 A 2 0 + A 0 3 * adj4 A 3 0

private lemma adj4_mul (A : Matrix (Fin 4) (Fin 4) ℤ) :
    adj4 A * A = det4 A • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, adj4, det4, minorMat4, det3] <;> ring

private lemma mul_adj4 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    A * adj4 A = det4 A • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, adj4, det4, minorMat4, det3] <;> ring

private def approxMat (a : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], a]

private def lllStepCheck (b n_ub M_low k_cap : ℕ) (U : Matrix (Fin 4) (Fin 4) ℤ) : Bool :=
  let sh : ℕ := 2400 - b
  let a : Fin 4 → ℤ := ![lo2_2400 >>> sh, lo3_2400 >>> sh, lo5_2400 >>> sh, lo7_2400 >>> sh]
  let B := approxMat a * U
  let M := adj4 B
  let D := det4 B
  let sumSqM : ℤ := ∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2
  let dU := det4 U
  decide (b ≤ 2400) && decide (dU = 1 ∨ dU = -1) && decide (D ≠ 0) &&
    decide (a 0 * ((1 : ℤ) <<< sh) ≤ lo2_2400 ∧ hi2_2400 < (a 0 + 1) * ((1 : ℤ) <<< sh)) &&
    decide (a 1 * ((1 : ℤ) <<< sh) ≤ lo3_2400 ∧ hi3_2400 < (a 1 + 1) * ((1 : ℤ) <<< sh)) &&
    decide (a 2 * ((1 : ℤ) <<< sh) ≤ lo5_2400 ∧ hi5_2400 < (a 2 + 1) * ((1 : ℤ) <<< sh)) &&
    decide (a 3 * ((1 : ℤ) <<< sh) ≤ lo7_2400 ∧ hi7_2400 < (a 3 + 1) * ((1 : ℤ) <<< sh)) &&
    decide (((M_low : ℤ) + 4 * n_ub) ^ 2 * sumSqM + 3 * (n_ub : ℤ) ^ 2 * sumSqM ≤ D ^ 2) &&
    decide ((2 ^ b) * 12 * n_ub ≤ M_low * (2 ^ (k_cap + 1)))

private lemma lll_4d_elim_tau2 {b n_ub M_low k_cap : ℕ} (hM_pos : 0 < M_low)
    (U : Matrix (Fin 4) (Fin 4) ℤ) (hcheck : lllStepCheck b n_ub M_low k_cap U = true)
    {k n : ℕ} (hk6 : 6 ≤ k) (hn : k + 1 ≤ n) (hn_ub : n ≤ n_ub) (hn_le : n ≤ 2 ^ (k - 4))
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    k ≤ k_cap := by
  simp only [lllStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨hb, hdU⟩, hD⟩, hq0⟩, hq1⟩, hq2⟩, hq3⟩, hnorm⟩, hpow_cap⟩
  let sh : ℕ := 2400 - b
  let a : Fin 4 → ℤ := ![lo2_2400 >>> sh, lo3_2400 >>> sh, lo5_2400 >>> sh, lo7_2400 >>> sh]
  have henc := log_2400_enclosures
  have ha0 : a 0 = ⌊(2 : ℝ) ^ b * Real.log 2⌋ :=
    (floor_two_pow_mul_eq_of_bounds hb henc.1.1 henc.1.2 hq0.1 hq0.2).symm
  have ha1 : a 1 = ⌊(2 : ℝ) ^ b * Real.log 3⌋ :=
    (floor_two_pow_mul_eq_of_bounds hb henc.2.1.1 henc.2.1.2 hq1.1 hq1.2).symm
  have ha2 : a 2 = ⌊(2 : ℝ) ^ b * Real.log 5⌋ :=
    (floor_two_pow_mul_eq_of_bounds hb henc.2.2.1.1 henc.2.2.1.2 hq2.1 hq2.2).symm
  have ha3 : a 3 = ⌊(2 : ℝ) ^ b * Real.log 7⌋ :=
    (floor_two_pow_mul_eq_of_bounds hb henc.2.2.2.1 henc.2.2.2.2 hq3.1 hq3.2).symm
  have hpos : genLucasNat k n ≠ 0 := (genLucasNat_pos (by omega : 1 ≤ k) n).ne'
  obtain ⟨e2, e3, e5, e7, hfact⟩ := exists_seven_smooth_exps hpos hp
  let x : Fin 4 → ℤ := ![(e2 : ℤ) - n + 2, (e3 : ℤ) - 1, (e5 : ℤ), (e7 : ℤ)]
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h0 : (e2 : ℤ) - n + 2 = 0 := by simpa [x] using congrFun hx0 0
    have h1 : (e3 : ℤ) - 1 = 0 := by simpa [x] using congrFun hx0 1
    have h2 : (e5 : ℤ) = 0 := by simpa [x] using congrFun hx0 2
    have h3 : (e7 : ℤ) = 0 := by simpa [x] using congrFun hx0 3
    have heq : genLucasNat k n = 3 * 2 ^ (n - 2) := by
      rw [hfact, show e2 = n - 2 by omega, show e3 = 1 by omega, show e5 = 0 by omega,
        show e7 = 0 by omega]; ring
    have hlt := genLucasNat_lt_three_mul_two_pow (by omega : 2 ≤ k) hn
    omega
  have hx_bound : ∀ i : Fin 4, |(x i : ℝ)| ≤ (n_ub : ℝ) := fun i ↦
    (seven_smooth_vec_abs_le (by omega : 2 ≤ k) (by omega : 3 ≤ n) hfact i).trans
      (Nat.cast_le.mpr hn_ub)
  let V : Matrix (Fin 4) (Fin 4) ℤ := det4 U • adj4 U
  have hUV : U * V = 1 := by
    dsimp [V]; rw [Matrix.mul_smul, mul_adj4, smul_smul]
    rcases hdU with h1 | hm1
    · rw [h1, one_mul, one_smul]
    · rw [hm1]; simp
  let A := approxMat a; let B := A * U; let M := adj4 B; let D := det4 B
  have hdual := homogeneous_adjugate_bound A U V B M D rfl hUV (adj4_mul B) hD hx_ne
  have hAx_sq : ∑ j : Fin 4, (Matrix.mulVec A x) j ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3) ^ 2 := by
    rw [Fin.sum_univ_four]
    simp only [A, approxMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hAx_sq] at hdual
  let sumSqM : ℤ := ∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2
  change D ^ 2 ≤ sumSqM *
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3) ^ 2) at hdual
  have hsumSqM_pos : (0 : ℝ) < (sumSqM : ℝ) := by
    by_contra hle
    have h0 : sumSqM ≤ 0 := by exact_mod_cast not_lt.mp hle
    exact hD (sq_eq_zero_iff.mp (le_antisymm
      (hdual.trans (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity))) (sq_nonneg D)))
  have hS_ub : ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) ≤ 3 * (n_ub : ℝ) ^ 2 := by
    have hsq : ∀ i : Fin 4, (x i : ℝ) ^ 2 ≤ (n_ub : ℝ) ^ 2 := fun i ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx_bound i) 2
    linarith [hsq 0, hsq 1, hsq 2]
  set L : ℝ := (x 0 : ℝ) * (a 0 : ℝ) + (x 1 : ℝ) * (a 1 : ℝ) +
    (x 2 : ℝ) * (a 2 : ℝ) + (x 3 : ℝ) * (a 3 : ℝ)
  have hL_sq : ((M_low : ℝ) + 4 * (n_ub : ℝ)) ^ 2 ≤ L ^ 2 := by
    have hdualR : (D : ℝ) ^ 2 ≤ (sumSqM : ℝ) *
        (((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) + L ^ 2) := by
      dsimp [L]; exact_mod_cast hdual
    have hnormR : ((M_low : ℝ) + 4 * (n_ub : ℝ)) ^ 2 * (sumSqM : ℝ) +
        3 * (n_ub : ℝ) ^ 2 * (sumSqM : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hnorm
    have h1 : ((M_low : ℝ) + 4 * (n_ub : ℝ)) ^ 2 * (sumSqM : ℝ) +
        3 * (n_ub : ℝ) ^ 2 * (sumSqM : ℝ) ≤
        ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) * (sumSqM : ℝ) +
          L ^ 2 * (sumSqM : ℝ) := by linarith only [hnormR, hdualR]
    have h2 : ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) * (sumSqM : ℝ) ≤
        3 * (n_ub : ℝ) ^ 2 * (sumSqM : ℝ) :=
      mul_le_mul_of_nonneg_right hS_ub hsumSqM_pos.le
    exact le_of_mul_le_mul_right (by linarith only [h1, h2]) hsumSqM_pos
  have hL_ge : (M_low : ℝ) + 4 * (n_ub : ℝ) ≤ |L| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (M_low : ℝ) + 4 * n_ub)]
    exact Real.sqrt_le_sqrt hL_sq
  let η : Fin 4 → ℝ := ![Real.log 2, Real.log 3, Real.log 5, Real.log 7]
  have hround : |∑ j : Fin 4, (x j : ℝ) * ((a j : ℝ) - (2 : ℝ) ^ b * η j)| ≤ 4 * (n_ub : ℝ) := by
    have herr : ∀ j : Fin 4,
        |(x j : ℝ) * ((a j : ℝ) - (2 : ℝ) ^ b * η j)| ≤ (n_ub : ℝ) := fun j ↦ by
      rw [abs_mul]
      have hfloor_err : |(a j : ℝ) - (2 : ℝ) ^ b * η j| ≤ 1 := by
        have haj : a j = ⌊(2 : ℝ) ^ b * η j⌋ := by fin_cases j <;> simp [η, ha0, ha1, ha2, ha3]
        rw [haj, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ b * η j)]
      calc |(x j : ℝ)| * |(a j : ℝ) - (2 : ℝ) ^ b * η j|
          ≤ (n_ub : ℝ) * 1 := mul_le_mul (hx_bound j) hfloor_err (abs_nonneg _) (by positivity)
        _ = (n_ub : ℝ) := mul_one _
    calc |∑ j : Fin 4, (x j : ℝ) * ((a j : ℝ) - (2 : ℝ) ^ b * η j)|
        ≤ ∑ j : Fin 4, |(x j : ℝ) * ((a j : ℝ) - (2 : ℝ) ^ b * η j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 4, (n_ub : ℝ) := sum_le_sum fun j _ ↦ herr j
      _ = 4 * (n_ub : ℝ) := by simp
  have hsplit : L = (2 : ℝ) ^ b * (∑ j : Fin 4, (x j : ℝ) * η j) +
      ∑ j : Fin 4, (x j : ℝ) * ((a j : ℝ) - (2 : ℝ) ^ b * η j) := by
    rw [mul_sum, ← sum_add_distrib, Fin.sum_univ_four]; dsimp [L]; ring
  have htau2 : |∑ j : Fin 4, (x j : ℝ) * η j| < 12 * (n : ℝ) / (2 : ℝ) ^ k := by
    have h := abs_tau2_lt_linear hk6 hn hn_le hfact
    rwa [Fin.sum_univ_four, show (x 0 : ℝ) * η 0 + (x 1 : ℝ) * η 1 +
        (x 2 : ℝ) * η 2 + (x 3 : ℝ) * η 3 =
      ((e2 : ℝ) - n + 2) * Real.log 2 + ((e3 : ℝ) - 1) * Real.log 3 +
        (e5 : ℝ) * Real.log 5 + (e7 : ℝ) * Real.log 7 by
      simp only [x, η, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_add,
        Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]]
  have htri : |L| ≤ (2 : ℝ) ^ b * |∑ j : Fin 4, (x j : ℝ) * η j| + 4 * (n_ub : ℝ) := by
    calc |L|
        ≤ |(2 : ℝ) ^ b * (∑ j : Fin 4, (x j : ℝ) * η j)| +
            |∑ j : Fin 4, (x j : ℝ) * ((a j : ℝ) - (2 : ℝ) ^ b * η j)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ (2 : ℝ) ^ b * |∑ j : Fin 4, (x j : ℝ) * η j| + 4 * (n_ub : ℝ) := by
          rw [abs_mul, abs_of_pos (pow_pos two_pos b)]; linarith
  have hM_lt : (M_low : ℝ) < (2 : ℝ) ^ b * (12 * (n : ℝ) / (2 : ℝ) ^ k) := by
    have h1 := mul_lt_mul_of_pos_left htau2 (pow_pos two_pos b); linarith
  have hk_lt_pow : (2 : ℝ) ^ k < (2 : ℝ) ^ (k_cap + 1) := by
    have hM_mul : (M_low : ℝ) * (2 : ℝ) ^ k < (2 : ℝ) ^ b * 12 * (n : ℝ) :=
      (lt_div_iff₀ (pow_pos two_pos k)).mp (by
        linarith only [hM_lt, show (2 : ℝ) ^ b * (12 * (n : ℝ) / (2 : ℝ) ^ k) =
          (2 : ℝ) ^ b * 12 * (n : ℝ) / (2 : ℝ) ^ k by ring])
    have hnR : (n : ℝ) ≤ (n_ub : ℝ) := by exact_mod_cast hn_ub
    have hle1 : (2 : ℝ) ^ b * 12 * (n : ℝ) ≤ (2 : ℝ) ^ b * 12 * (n_ub : ℝ) :=
      mul_le_mul_of_nonneg_left hnR (by positivity)
    have hpow_capR : (2 : ℝ) ^ b * 12 * (n_ub : ℝ) ≤ (M_low : ℝ) * (2 : ℝ) ^ (k_cap + 1) := by
      exact_mod_cast hpow_cap
    exact lt_of_mul_lt_mul_left (hM_mul.trans_le (hle1.trans hpow_capR))
      (by exact_mod_cast hM_pos.le : (0 : ℝ) ≤ M_low)
  have hnat : 2 ^ k < 2 ^ (k_cap + 1) := by exact_mod_cast hk_lt_pow
  have hk_lt_cap1 : k < k_cap + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnat
  omega

private def uStep1 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-(23485566701828861791367818255139466060599071527537143285067467247977066649 * 10 ^ 73 +
          1993313868204852781665114530529245588333485621185999041563201664096215965),
      -(43251583276333122834927562503786974995628089503534154233661693897295556679 * 10 ^ 73 +
          3078981239504283519929904826893766819090031846897175782188512103879709477),
      -(48283239135694771721779959033327556371844125393453535777879766253157354240 * 10 ^ 73 +
          6470332844601033884384274846563005224490306240155077758332807271573368660),
      3415301812222117120388787319179631533998997628757499468240232521067123426 * 10 ^ 73 +
        7203823384306517618404576594341786280863905771543545008107490653912824743],
    ![-(9969582730959282877595715370111563496885924447282120391742523888454785205 * 10 ^ 73 +
          4442460801745044808248214280731631582285952939481454349278047134448621757),
      -(42808242408020253197752756785046644950015289605868891682129976965627781139 * 10 ^ 73 +
          9815770126271994436882143191557002493596182877954049535869273234052556684),
      49578373637428530218822830768934703162711851585033886315239583855618104396 * 10 ^ 73 +
        2858395581561144771289578348434325342986171542775087111192444648469330814,
      31602788291203117430138387863288822387085245359222297978707217276038811546 * 10 ^ 73 +
        3003416256556795550674345329574332833967863452053759236982846058511142664],
    ![31456614392514887721369359429276297192035836214292533217518700160290978604 * 10 ^ 73 +
        129612749025409915344554403067542515271029271627616096270013728487534879,
      -(30806359436482538555547446201115729125008806562756602786413970280845908660 * 10 ^ 73 +
          8592721805851862609667545377950734734700943171873617038089290489323602910),
      -(22474028210477115997057874610826102595599181899977291352186474093317544152 * 10 ^ 73 +
          4177822400826576452592813524761221420472671234684376461771057466064252414),
      -(36174925307274486550894653415206376788762480475182082203260211740032794069 * 10 ^ 73 +
          709460732565426430606212921810341411960326884059561946651935697376840933)],
    ![-(12023066618538999930349855884120655933542755550135245363445043160677470363 * 10 ^ 73 +
          2125286416086971541455748158488807502423855778332513564204344928346666039),
      65054543783062910256907915283191463777104471214154714311965344754965132925 * 10 ^ 73 +
        6640691746928886361816054935198026554043050423645312158683179433766591766,
      7796112065796390036686925382754074586767574234506494218725753845888359817 * 10 ^ 73 +
        5379357117968139654608486782059692742865607690805321281233937696248796997,
      10861127315906282028763064422417640856470101604042723542829788507502443035 * 10 ^ 73 +
        3049390979513676178220259149856832978071040286918964704076302785016662891]]

private def uStep2 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2536978598209034696412222778612526964166594185109,
      -8257102299697626121012196165840479559503131305238,
      1911365806594733239559431613057653334299102244386,
      -3284459138432514624345580804056117691011073127204],
    ![-7298619018527116489977141709257381875040183399779,
      -2804853800861133954298135807711655407836698350868,
      2445642353174431447617212413499145739324811493249,
      -1262636973116671146025815953957290426726836978345],
    ![1340709590082743815301262245763231817283435174900,
      -2568067189565490518238346128363194402526663550791,
      -9043397525265821792636891436847415425712664527323,
      -3154716073283685132373191032796757390227974779778],
    ![2108043960672821740490997032908643918880310466800,
      6648805822313931311203448635805258860087694700396,
      5418089975402760819325416954534370707638048259201,
      4492027415455477398383668475003376088880884345104]]

private def uStep3 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1860960766364343930397715386395040131738048603,
      -7438694904070718707451114462542003683335308041,
      -8906690034817081719166027397434454006394056789,
      -6191099247357738516835716294277290470339132812],
    ![-2535681834376918959468797421829599627877128695,
      1332314561083256477769119849710292027999937471,
      -7917605593216010935207801100796844826098364411,
      -4915027437517117434500085372912953212577352831],
    ![714668822430401985749786941168563353904150357,
      4264714085716741203997634879249949564167735796,
      -7382008971071578760787951218726525748613787553,
      7973942478450335976487327157523024528840459767],
    ![177601426034245344588360507850760948848155354,
      -1629766557391741169010065421858530964232314656,
      13748276614029864830137548929033314755738032977,
      -1614932122144621764477825589798296436098839429]]

private def uStep4 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-235462208132177212243293334726809267712650719, -26183919492529097702717628515594439612498839,
      208654528761640568004772331979922344931671958, -10149255823525547157924220585529347076719761],
    ![-16681187537426030049029753428484941814541674, -241667837106900593404840747042543459672437330,
      11828069276018344092244108869245890239698160, 88093677627779869968290695900430151969595649],
    ![102265892867767570007068048840439118073879843, 53840805719954426287166250202970173476430078,
      88737988331247934583838017679635840677895407, -301883306613916782783610270727579574350997638],
    ![8708273704902879716336537421872957079945309, 101235471600619126316370250349986892880985847,
      -154396154118086011066286991042312798626642825,
      203563648738212289926120901743937174898499273]]

private def uStep5 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-363, -29982, -29349, -3155], ![32924, -1974, 17965, -37733],
    ![-17756, 5533, 15813, -20698], ![-3773, 7218, -12767, 39546]]

private lemma lllStep1_ok :
    lllStepCheck 1950 (5 * 10 ^ 143) (3 * 10 ^ 146) 1945 uStep1 = true := by decide +kernel
private lemma lllStep2_ok :
    lllStepCheck 650 (2 * 10 ^ 47) (3 * 10 ^ 48) 650 uStep2 = true := by decide +kernel
private lemma lllStep3_ok :
    lllStepCheck 610 (29 * 10 ^ 43) (19 * 10 ^ 44) 610 uStep3 = true := by decide +kernel
private lemma lllStep4_ok :
    lllStepCheck 590 (8 * 10 ^ 42) (9 * 10 ^ 43) 590 uStep4 = true := by decide +kernel
private lemma lllStep5_ok :
    lllStepCheck 60 620 14916 58 uStep5 = true := by decide +kernel

/-- 4D LLL reduction for $k \ge 2$, $n \ge k + 1$, and $P(L_n^{(k)}) \le 7$: $k \le 592$. -/
theorem seven_smooth_k_le_592 {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) : k ≤ 592 := by
  have hk_le_1000 : k ≤ 1000 := by
    by_contra hk1000
    push Not at hk1000
    have ⟨_, hn_lt⟩ := seven_smooth_gt_1000_bound hk1000 hn hp
    have hn_le_5e143 : n ≤ 5 * 10 ^ 143 := by
      exact_mod_cast (by linarith : (n : ℝ) ≤ 5 * (10 : ℝ) ^ 143)
    have hn_le_2km4 : n ≤ 2 ^ (k - 4) := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (k - 4) :=
        (tight_seven_smooth_n_bound hk hn hp).le.trans (tight_bound_lt_two_pow_sub_four hk1000)
      exact_mod_cast h1
    have hk_1945 : k ≤ 1945 :=
      lll_4d_elim_tau2 (by positivity) uStep1 lllStep1_ok (by omega) hn hn_le_5e143 hn_le_2km4 hp
    have hn_tight := tight_seven_smooth_n_bound hk hn hp
    have hk_le_2p11 : (k : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by
      exact_mod_cast (by omega : k ≤ 2 ^ 11)
    have hlogk_le : Real.log k ≤ 11 * 0.69315 := by
      calc Real.log k ≤ Real.log ((2 : ℝ) ^ (11 : ℕ)) :=
            Real.log_le_log (by positivity) hk_le_2p11
        _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 11 * 0.69315 := by linarith [Real.log_two_lt_d9]
    have hlogk_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hk_real : (k : ℝ) ≤ 1945 := by exact_mod_cast hk_1945
    have hn_lt_2e47 : (n : ℝ) < 2 * (10 : ℝ) ^ 47 := by
      calc (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 := hn_tight
        _ ≤ 8.5e20 * (1945 : ℝ) ^ 7 * (11 * 0.69315) ^ 3 := by gcongr
        _ < 2 * (10 : ℝ) ^ 47 := by norm_num
    have hn_le_2e47 : n ≤ 2 * 10 ^ 47 := by exact_mod_cast hn_lt_2e47.le
    have hk_650 : k ≤ 650 :=
      lll_4d_elim_tau2 (by positivity) uStep2 lllStep2_ok (by omega) hn hn_le_2e47 hn_le_2km4 hp
    omega
  by_contra hk592
  push Not at hk592
  have hn_tight := tight_seven_smooth_n_bound hk hn hp
  have hk_le_2p10 : (k : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by
    exact_mod_cast (by omega : k ≤ 2 ^ 10)
  have hlogk_le10 : Real.log k ≤ 10 * 0.69315 := by
    calc Real.log k ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) :=
          Real.log_le_log (by positivity) hk_le_2p10
      _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 10 * 0.69315 := by linarith [Real.log_two_lt_d9]
  have hlogk_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hk_1000R : (k : ℝ) ≤ 1000 := by exact_mod_cast hk_le_1000
  have hn_lt_29e43 : (n : ℝ) < 29 * (10 : ℝ) ^ 43 := by
    calc (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 := hn_tight
      _ ≤ 8.5e20 * (1000 : ℝ) ^ 7 * (10 * 0.69315) ^ 3 := by gcongr
      _ < 29 * (10 : ℝ) ^ 43 := by norm_num
  have hn_le_29e43 : n ≤ 29 * 10 ^ 43 := by exact_mod_cast hn_lt_29e43.le
  have h2_589 : 29 * 10 ^ 43 ≤ 2 ^ (k - 4) := by
    have h1 : 29 * 10 ^ 43 ≤ (2 ^ 10) ^ 15 := by norm_num
    have h2 : (2 ^ 10) ^ 15 = 2 ^ 150 := by rw [← pow_mul]
    rw [h2] at h1
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega : 150 ≤ k - 4))
  have hn_le_2km4 : n ≤ 2 ^ (k - 4) := hn_le_29e43.trans h2_589
  have hk_610 : k ≤ 610 :=
    lll_4d_elim_tau2 (by positivity) uStep3 lllStep3_ok (by omega) hn hn_le_29e43 hn_le_2km4 hp
  have hk_le_768 : (k : ℝ) ≤ 3 * (2 : ℝ) ^ (8 : ℕ) := by
    exact_mod_cast (by omega : k ≤ 3 * 2 ^ 8)
  have hlogk_le8 : Real.log k ≤ 8 * 0.69315 + 1.1023 := by
    calc Real.log k ≤ Real.log (3 * (2 : ℝ) ^ (8 : ℕ)) :=
          Real.log_le_log (by positivity) hk_le_768
      _ = 8 * Real.log 2 + Real.log 3 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num; ring
      _ ≤ 8 * 0.69315 + 1.1023 := by linarith [Real.log_two_lt_d9, log_three_lt_bound]
  have hk_610R : (k : ℝ) ≤ 610 := by exact_mod_cast hk_610
  have hn_lt_8e42 : (n : ℝ) < 8 * (10 : ℝ) ^ 42 := by
    calc (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 := hn_tight
      _ ≤ 8.5e20 * (610 : ℝ) ^ 7 * (8 * 0.69315 + 1.1023) ^ 3 := by gcongr
      _ < 8 * (10 : ℝ) ^ 42 := by norm_num
  have hn_le_8e42 : n ≤ 8 * 10 ^ 42 := by exact_mod_cast hn_lt_8e42.le
  have hk_590 : k ≤ 590 :=
    lll_4d_elim_tau2 (by positivity) uStep4 lllStep4_ok (by omega) hn hn_le_8e42 hn_le_2km4 hp
  omega

/-- 4D LLL reduction for the intermediate range $59 \le k < n \le 620$: there are no solutions
with $P(L_n^{(k)}) \le 7$. -/
theorem no_seven_smooth_ge_59_le_620 {k n : ℕ} (hk : 59 ≤ k) (hn : k + 1 ≤ n)
    (hn620 : n ≤ 620) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) : False := by
  have h2_55 : 620 ≤ 2 ^ 55 := by decide
  have hn_le_2km4 : n ≤ 2 ^ (k - 4) :=
    hn620.trans (h2_55.trans (Nat.pow_le_pow_right (by decide) (by omega : 55 ≤ k - 4)))
  have hk_58 : k ≤ 58 :=
    lll_4d_elim_tau2 (by positivity) uStep5 lllStep5_ok (by omega) hn hn620 hn_le_2km4 hp
  omega

end Papers.arxiv_2311_13047
