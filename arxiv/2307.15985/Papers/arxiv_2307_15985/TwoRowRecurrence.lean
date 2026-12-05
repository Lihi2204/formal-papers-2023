module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukesh Kumar Nagar, Arbind Kumar Lal,
   Sivaramakrishnan Sivasubramanian, "Inequalities among two rowed immanants of the
   $q$-Laplacian of Trees and Odd height peaks in generalized Dyck paths", arXiv:2307.15985,
   https://arxiv.org/abs/2307.15985, DOI: https://doi.org/10.1080/10236198.2022.2035727.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15985.Defs
public import Papers.arxiv_2307_15985.TrinomialRecurrence

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Row Generating Polynomials, Positivity, and Ratio Inequalities

This module develops the generating-polynomial characterization, nonnegativity, strict
positivity, binomial-Riordan identity, and ratio-monotonicity inequalities for the two-row
Chan--Lam coefficients $\alpha_{n,k,i}$:

1. **Palindromicity and generating polynomials**: `pGenCoeff_symm`, `pGenCoeff_eq_zero_of_gt`,
   `twoRowAlpha_eq_pGenCoeff_diff` (`lem:gen_poly`), `twoRowAlpha_last_eq_lastTable`, and
   `twoRowAlpha_zero_eq_trinomDiff`.
2. **Nonnegativity and strict positivity**: `twoRowAlpha_nonneg`, `twoRowAlpha_pos`, and
   `twoRowAlpha_pos_of_lt`.
3. **Binomial--Riordan expansion**: `lem_binomial_riordan` (`lem:binomial-riordan`).
4. **General $(r, s)$ trinomial inequality**: `rem_more_general_ineq` (repaired form of
   Remark 15 for $1 \le r$, $1 \le s$, $3 \le \ell$, $0 \le k \le \ell - 1$).
5. **Main ratio inequalities**: `lem_main_ineq` (`lem:main_ineq`), `lem_main_ineq_cross`,
   `lem_inequality` (`lem:inequality`), and `lem_inequality_cross`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15985

open Polynomial
open scoped BigOperators

/-! ## 1. Palindromicity and Generating Polynomials (`lem:gen_poly`) -/

private lemma pGenCoeff_at_zero (n i : ℕ) : pGenCoeff n i 0 = 1 := by
  rw [pGenCoeff_of_nonneg n i le_rfl, Int.toNat_zero, Polynomial.coeff_zero_eq_eval_zero,
    pGenPoly_def]
  simp

/-- Palindromic symmetry of the generating-polynomial coefficients $p_{n, i, k}$:
for `2 * i ≤ n` and any `k : ℤ`, $p_{n, i, n - k} = p_{n, i, k}$. -/
theorem pGenCoeff_symm {n i : ℕ} (hi : 2 * i ≤ n) (k : ℤ) :
    pGenCoeff n i ((n : ℤ) - k) = pGenCoeff n i k := by
  induction i generalizing n k with
  | zero =>
    rw [pGenCoeff_zero_right, pGenCoeff_zero_right]
    by_cases hk0 : 0 ≤ k
    · by_cases hkn : k ≤ n
      · rw [ite_eq_left (by omega : 0 ≤ (n : ℤ) - k), ite_eq_left hk0,
          show ((n : ℤ) - k).toNat = n - k.toNat by omega,
          Nat.choose_symm (by omega : k.toNat ≤ n)]
      · rw [ite_eq_right (by omega : ¬ 0 ≤ (n : ℤ) - k), ite_eq_left hk0,
          Nat.choose_eq_zero_of_lt (by omega : n < k.toNat), Nat.cast_zero]
    · rw [ite_eq_left (by omega : 0 ≤ (n : ℤ) - k), ite_eq_right hk0,
        Nat.choose_eq_zero_of_lt (by omega : n < ((n : ℤ) - k).toNat), Nat.cast_zero]
  | succ i' ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [pGenCoeff_add_two_succ, pGenCoeff_add_two_succ]
    have him : 2 * i' ≤ m := by omega
    have h0 : ((m + 2 : ℕ) : ℤ) - k = (m : ℤ) - (k - 2) := by push_cast; ring
    have h1 : (m : ℤ) - (k - 2) - 1 = (m : ℤ) - (k - 1) := by ring
    have h2 : (m : ℤ) - (k - 2) - 2 = (m : ℤ) - k := by ring
    rw [h0, h1, h2, ih him (k - 2), ih him (k - 1), ih him k]
    ring

/-- Vanishing of $p_{n, i, k}$ above degree `n` when `2 * i ≤ n`. -/
theorem pGenCoeff_eq_zero_of_gt {n i : ℕ} (hi : 2 * i ≤ n) {k : ℤ} (hk : (n : ℤ) < k) :
    pGenCoeff n i k = 0 := by
  rw [← pGenCoeff_symm hi k, pGenCoeff_of_neg _ _ (by omega)]

private lemma sum_choose_succ_mul (i : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.range (i + 2), ((i + 1).choose j : ℚ) * f j =
      (∑ j ∈ Finset.range (i + 1), (i.choose j : ℚ) * f j) +
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℚ) * f (j + 1)) := by
  rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit : ∑ j ∈ Finset.range (i + 1), ((i + 1).choose (j + 1) : ℚ) * f (j + 1) =
      (∑ j ∈ Finset.range (i + 1), (i.choose (j + 1) : ℚ) * f (j + 1)) +
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℚ) * f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ i j]
    push_cast
    ring
  have hshift : ∑ j ∈ Finset.range (i + 1), (i.choose (j + 1) : ℚ) * f (j + 1) +
      (1 : ℚ) * f 0 =
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℚ) * f j := by
    rw [Finset.sum_range_succ (fun j ↦ (i.choose (j + 1) : ℚ) * f (j + 1)) i,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Finset.sum_range_succ' (fun j ↦ (i.choose j : ℚ) * f j) i,
      Nat.choose_zero_right, Nat.cast_one]
  rw [hsplit]
  linarith [hshift]

private lemma twoRowChar_eq_of_eq {m a b j : ℕ} (hab : a = b) (ha : 2 * a ≤ m) (hb : 2 * b ≤ m) :
    twoRowChar m a ha j = twoRowChar m b hb j := by
  subst hab; rfl

private lemma twoRowChar_oneStep_pred {m k j : ℕ} (hkm : 2 * (k - 1) ≤ m + 1)
    (hkm0 : 2 * (k - 1) ≤ m) (hj : 2 * j ≤ m) :
    twoRowChar (m + 1) (k - 1) hkm j =
      twoRowChar m (k - 1) hkm0 j +
        (if h2 : 2 ≤ k then twoRowChar m (k - 2) (by omega) j else 0) := by
  rw [twoRow_spechtChar_oneStep hkm hj, dite_eq_left hkm0]
  by_cases hk2 : 2 ≤ k
  · have heq_sub : twoRowChar m (k - 1 - 1) (by omega) j =
        twoRowChar m (k - 2) (by omega) j := twoRowChar_eq_of_eq (by omega) _ _
    rw [dite_eq_left (by omega : 1 ≤ k - 1), dite_eq_left hk2, heq_sub]
  · rw [dite_eq_right (by omega : ¬ 1 ≤ k - 1), dite_eq_right hk2]

private lemma twoRowChar_add_two_sum_le {m k j : ℕ} (hk : 2 * k ≤ m + 2) (hj : 2 * j ≤ m)
    (hle : 2 * k ≤ m) :
    twoRowChar (m + 2) k hk j + twoRowChar (m + 2) k hk (j + 1) =
      2 * twoRowChar m k hle j +
        (if h1 : 1 ≤ k then 2 * twoRowChar m (k - 1) (by omega) j else 0) +
        (if h2 : 2 ≤ k then 2 * twoRowChar m (k - 2) (by omega) j else 0) := by
  have h1 := twoRow_spechtChar_oneStep (m := m + 1) hk (by omega : 2 * j ≤ m + 1)
  have h1a := twoRow_spechtChar_oneStep (m := m) (by omega : 2 * k ≤ m + 1) hj
  have h2 := twoRowChar_add_two_of_le hle (Nat.succ_pos j) (by omega)
  simp only [Nat.succ_sub_one] at h2
  rw [dite_eq_left (by omega : 2 * k ≤ m + 1), h1a, dite_eq_left hle] at h1
  by_cases hk1 : 1 ≤ k
  · simp only [hk1, ↓reduceDIte] at h1 ⊢
    rw [twoRowChar_oneStep_pred _ (by omega : 2 * (k - 1) ≤ m) hj] at h1
    rw [h1, h2]
    split_ifs <;> ring
  · simp only [hk1, ↓reduceDIte, show ¬ 2 ≤ k by omega] at h1 h2 ⊢
    rw [h1, h2]; ring

private lemma twoRowChar_add_two_sum_eq1 {m k j : ℕ} (hk : 2 * k ≤ m + 2) (hj : 2 * j ≤ m)
    (heq1 : 2 * k = m + 1) :
    twoRowChar (m + 2) k hk j + twoRowChar (m + 2) k hk (j + 1) =
      2 * twoRowChar m (k - 1) (by omega) j +
        (if h2 : 2 ≤ k then 2 * twoRowChar m (k - 2) (by omega) j else 0) := by
  have hk1 : 1 ≤ k := by omega
  have h1 := twoRow_spechtChar_oneStep (m := m + 1) hk (by omega : 2 * j ≤ m + 1)
  have h1a := twoRow_spechtChar_oneStep (m := m) (by omega : 2 * k ≤ m + 1) hj
  have h2 := twoRowChar_add_two_of_eq_add_one heq1 (Nat.succ_pos j) (by omega)
  simp only [Nat.succ_sub_one] at h2
  rw [dite_eq_left (by omega : 2 * k ≤ m + 1), h1a, dite_eq_right (by omega : ¬ 2 * k ≤ m),
    zero_add, dite_eq_left hk1, dite_eq_left hk1,
    twoRowChar_oneStep_pred _ (by omega : 2 * (k - 1) ≤ m) hj] at h1
  rw [h1, h2]
  split_ifs <;> ring

private lemma twoRowChar_add_two_sum_eq2 {m k j : ℕ} (hk : 2 * k ≤ m + 2) (hj : 2 * j ≤ m)
    (heq2 : 2 * k = m + 2) :
    twoRowChar (m + 2) k hk j + twoRowChar (m + 2) k hk (j + 1) =
      if h2 : 2 ≤ k then 2 * twoRowChar m (k - 2) (by omega) j else 0 := by
  have hk1 : 1 ≤ k := by omega
  have h1 := twoRow_spechtChar_oneStep (m := m + 1) hk (by omega : 2 * j ≤ m + 1)
  have h2 := twoRowChar_add_two_of_eq_add_two heq2 (Nat.succ_pos j) (by omega)
  simp only [Nat.succ_sub_one] at h2
  rw [dite_eq_right (by omega : ¬ 2 * k ≤ m + 1), zero_add, dite_eq_left hk1,
    twoRowChar_oneStep_pred _ (by omega : 2 * (k - 1) ≤ m) hj] at h1
  rw [h1, h2]
  split_ifs <;> ring

private lemma sum_choose_mul_twoRowChar {m t i : ℕ} (ht : 2 * t ≤ m) (hi : 2 * i ≤ m) :
    ∑ j ∈ Finset.range (i + 1), (i.choose j : ℚ) * (twoRowChar m t ht j : ℚ) =
      (2 : ℚ) ^ i * twoRowAlpha m (t : ℤ) i := by
  simp_rw [twoRowChar_def]
  rw [← two_pow_mul_alpha, twoRowAlpha_nat ht hi]

/-- **Generating-polynomial difference identity** (`lem:gen_poly` part 2):
for `2 * i ≤ n` and `2 * k ≤ n`,
$\alpha_{n,k,i} = p_{n,i,k} - p_{n,i,k-1}$. -/
theorem twoRowAlpha_eq_pGenCoeff_diff {n i : ℕ} {k : ℤ} (hi : 2 * i ≤ n)
    (hk : 2 * k ≤ (n : ℤ)) :
    twoRowAlpha n k i = ((pGenCoeff n i k - pGenCoeff n i (k - 1) : ℤ) : ℚ) := by
  induction n using Nat.strong_induction_on generalizing i k with
  | ind n ih =>
    by_cases hk0 : k < 0
    · rw [twoRowAlpha_eq_zero_of_neg hk0, pGenCoeff_of_neg _ _ hk0,
        pGenCoeff_of_neg _ _ (by omega : k - 1 < 0), sub_zero, Int.cast_zero]
    · have hkn : 0 ≤ k := not_lt.mp hk0
      obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, (Int.toNat_of_nonneg hkn).symm⟩
      rcases i with _ | i'
      · have hk' : 2 * k' ≤ n := by omega
        rw [twoRowAlpha_zero hkn (by simpa using hk'), pGenCoeff_zero_right n k',
          pGenCoeff_zero_right n ((k' : ℤ) - 1), ite_eq_left hkn]
        by_cases hkz : k' = 0
        · subst hkz
          rw [Nat.cast_zero, ite_eq_left rfl, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ 0 - 1)]
          norm_num
        · rw [ite_eq_right (by omega : (k' : ℤ) ≠ 0),
            ite_eq_left (by omega : (0 : ℤ) ≤ (k' : ℤ) - 1), Int.toNat_natCast,
            show ((k' : ℤ) - 1).toNat = k' - 1 by omega]
          push_cast; rfl
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hm_lt : m < m + 2 := by omega
        have him : 2 * i' ≤ m := by omega
        have hk' : 2 * k' ≤ m + 2 := by omega
        have hmul : (2 : ℚ) ^ (i' + 1) * twoRowAlpha (m + 2) (k' : ℤ) (i' + 1) =
            ∑ j ∈ Finset.range (i' + 1), (i'.choose j : ℚ) *
              ((twoRowChar (m + 2) k' hk' j : ℚ) +
                (twoRowChar (m + 2) k' hk' (j + 1) : ℚ)) := by
          rw [twoRowAlpha_nat hk' hi, two_pow_mul_alpha]
          simp_rw [← twoRowChar_def]
          rw [sum_choose_succ_mul i' (fun j ↦ (twoRowChar (m + 2) k' hk' j : ℚ)),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hrec_eq : twoRowAlpha (m + 2) (k' : ℤ) (i' + 1) =
            ((pGenCoeff (m + 2) (i' + 1) k' -
              pGenCoeff (m + 2) (i' + 1) ((k' : ℤ) - 1) : ℤ) : ℚ) := by
          have hp0 := pGenCoeff_add_two_succ m i' (k' : ℤ)
          have hp1 := pGenCoeff_add_two_succ m i' ((k' : ℤ) - 1)
          rw [show (k' : ℤ) - 1 - 1 = k' - 2 by ring,
            show (k' : ℤ) - 1 - 2 = k' - 3 by ring] at hp1
          have hstep : (2 : ℚ) ^ (i' + 1) = 2 * (2 : ℚ) ^ i' := by rw [pow_succ']
          rcases (by omega : 2 * k' ≤ m ∨ 2 * k' = m + 1 ∨ 2 * k' = m + 2) with
              hle | heq1 | heq2
          · have hsum_val :
                (2 : ℚ) ^ (i' + 1) * twoRowAlpha (m + 2) (k' : ℤ) (i' + 1) =
                  2 * (2 : ℚ) ^ i' * (twoRowAlpha m k' i' + twoRowAlpha m ((k' : ℤ) - 1) i' +
                    twoRowAlpha m ((k' : ℤ) - 2) i') := by
              rw [hmul]
              have hcongr : ∑ j ∈ Finset.range (i' + 1), (i'.choose j : ℚ) *
                  ((twoRowChar (m + 2) k' hk' j : ℚ) +
                    (twoRowChar (m + 2) k' hk' (j + 1) : ℚ)) =
                  (2 * ∑ j ∈ Finset.range (i' + 1),
                    (i'.choose j : ℚ) * (twoRowChar m k' hle j : ℚ)) +
                  (if h1 : 1 ≤ k' then 2 * ∑ j ∈ Finset.range (i' + 1),
                    (i'.choose j : ℚ) * (twoRowChar m (k' - 1) (by omega) j : ℚ) else 0) +
                  (if h2 : 2 ≤ k' then 2 * ∑ j ∈ Finset.range (i' + 1),
                    (i'.choose j : ℚ) * (twoRowChar m (k' - 2) (by omega) j : ℚ) else 0) := by
                have hpt : ∀ j ∈ Finset.range (i' + 1), (i'.choose j : ℚ) *
                    ((twoRowChar (m + 2) k' hk' j : ℚ) +
                      (twoRowChar (m + 2) k' hk' (j + 1) : ℚ)) =
                    2 * ((i'.choose j : ℚ) * (twoRowChar m k' hle j : ℚ)) +
                    (if h1 : 1 ≤ k' then
                      2 * ((i'.choose j : ℚ) * (twoRowChar m (k' - 1) (by omega) j : ℚ))
                    else 0) +
                    (if h2 : 2 ≤ k' then
                      2 * ((i'.choose j : ℚ) * (twoRowChar m (k' - 2) (by omega) j : ℚ))
                    else 0) := fun j hj ↦ by
                  have hjm : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
                  have hz := twoRowChar_add_two_sum_le hk' hjm hle
                  have hq := congrArg (Int.cast : ℤ → ℚ) hz
                  push_cast at hq
                  rw [hq]
                  split_ifs <;> push_cast <;> ring
                rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  ← Finset.mul_sum]
                congr 1
                · congr 1
                  by_cases h1 : 1 ≤ k'
                  · simp [h1, Finset.mul_sum]
                  · simp [h1]
                · by_cases h2 : 2 ≤ k'
                  · simp [h2, Finset.mul_sum]
                  · simp [h2]
              rw [hcongr, sum_choose_mul_twoRowChar hle him]
              have ht1 : (if h1 : 1 ≤ k' then 2 * ∑ j ∈ Finset.range (i' + 1),
                  (i'.choose j : ℚ) * (twoRowChar m (k' - 1) (by omega) j : ℚ) else 0) =
                  2 * (2 : ℚ) ^ i' * twoRowAlpha m ((k' : ℤ) - 1) i' := by
                by_cases h1 : 1 ≤ k'
                · rw [dite_eq_left h1, sum_choose_mul_twoRowChar (by omega) him,
                    show ((k' - 1 : ℕ) : ℤ) = (k' : ℤ) - 1 by omega]; ring
                · rw [dite_eq_right h1, twoRowAlpha_eq_zero_of_neg (by omega)]; ring
              have ht2 : (if h2 : 2 ≤ k' then 2 * ∑ j ∈ Finset.range (i' + 1),
                  (i'.choose j : ℚ) * (twoRowChar m (k' - 2) (by omega) j : ℚ) else 0) =
                  2 * (2 : ℚ) ^ i' * twoRowAlpha m ((k' : ℤ) - 2) i' := by
                by_cases h2 : 2 ≤ k'
                · rw [dite_eq_left h2, sum_choose_mul_twoRowChar (by omega) him,
                    show ((k' - 2 : ℕ) : ℤ) = (k' : ℤ) - 2 by omega]; ring
                · rw [dite_eq_right h2, twoRowAlpha_eq_zero_of_neg (by omega)]; ring
              rw [ht1, ht2]; ring
            have hdiv : twoRowAlpha (m + 2) (k' : ℤ) (i' + 1) =
                twoRowAlpha m k' i' + twoRowAlpha m ((k' : ℤ) - 1) i' +
                  twoRowAlpha m ((k' : ℤ) - 2) i' := by
              rw [hstep] at hsum_val
              exact mul_left_cancel₀ (by positivity : (2 * (2 : ℚ) ^ i') ≠ 0) hsum_val
            rw [hdiv, ih m hm_lt him (by omega : 2 * (k' : ℤ) ≤ m),
              ih m hm_lt him (by omega : 2 * ((k' : ℤ) - 1) ≤ m),
              ih m hm_lt him (by omega : 2 * ((k' : ℤ) - 2) ≤ m), hp0, hp1,
              show (k' : ℤ) - 1 - 1 = k' - 2 by ring, show (k' : ℤ) - 2 - 1 = k' - 3 by ring]
            push_cast; ring
          · have hk1 : 1 ≤ k' := by omega
            have hsum_val :
                (2 : ℚ) ^ (i' + 1) * twoRowAlpha (m + 2) (k' : ℤ) (i' + 1) =
                  2 * (2 : ℚ) ^ i' * (twoRowAlpha m ((k' : ℤ) - 1) i' +
                    twoRowAlpha m ((k' : ℤ) - 2) i') := by
              rw [hmul]
              have hcongr : ∑ j ∈ Finset.range (i' + 1), (i'.choose j : ℚ) *
                  ((twoRowChar (m + 2) k' hk' j : ℚ) +
                    (twoRowChar (m + 2) k' hk' (j + 1) : ℚ)) =
                  (2 * ∑ j ∈ Finset.range (i' + 1),
                    (i'.choose j : ℚ) * (twoRowChar m (k' - 1) (by omega) j : ℚ)) +
                  (if h2 : 2 ≤ k' then 2 * ∑ j ∈ Finset.range (i' + 1),
                    (i'.choose j : ℚ) * (twoRowChar m (k' - 2) (by omega) j : ℚ) else 0) := by
                have hpt : ∀ j ∈ Finset.range (i' + 1), (i'.choose j : ℚ) *
                    ((twoRowChar (m + 2) k' hk' j : ℚ) +
                      (twoRowChar (m + 2) k' hk' (j + 1) : ℚ)) =
                    2 * ((i'.choose j : ℚ) * (twoRowChar m (k' - 1) (by omega) j : ℚ)) +
                    (if h2 : 2 ≤ k' then
                      2 * ((i'.choose j : ℚ) * (twoRowChar m (k' - 2) (by omega) j : ℚ))
                    else 0) := fun j hj ↦ by
                  have hjm : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
                  have hz := twoRowChar_add_two_sum_eq1 hk' hjm heq1
                  have hq := congrArg (Int.cast : ℤ → ℚ) hz
                  push_cast at hq
                  rw [hq]
                  split_ifs <;> push_cast <;> ring
                rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
                congr 1
                by_cases h2 : 2 ≤ k'
                · simp [h2, Finset.mul_sum]
                · simp [h2]
              rw [hcongr, sum_choose_mul_twoRowChar (by omega) him,
                show ((k' - 1 : ℕ) : ℤ) = (k' : ℤ) - 1 by omega]
              have ht2 : (if h2 : 2 ≤ k' then 2 * ∑ j ∈ Finset.range (i' + 1),
                  (i'.choose j : ℚ) * (twoRowChar m (k' - 2) (by omega) j : ℚ) else 0) =
                  2 * (2 : ℚ) ^ i' * twoRowAlpha m ((k' : ℤ) - 2) i' := by
                by_cases h2 : 2 ≤ k'
                · rw [dite_eq_left h2, sum_choose_mul_twoRowChar (by omega) him,
                    show ((k' - 2 : ℕ) : ℤ) = (k' : ℤ) - 2 by omega]; ring
                · rw [dite_eq_right h2, twoRowAlpha_eq_zero_of_neg (by omega)]; ring
              rw [ht2]; ring
            have hdiv : twoRowAlpha (m + 2) (k' : ℤ) (i' + 1) =
                twoRowAlpha m ((k' : ℤ) - 1) i' + twoRowAlpha m ((k' : ℤ) - 2) i' := by
              rw [hstep] at hsum_val
              exact mul_left_cancel₀ (by positivity : (2 * (2 : ℚ) ^ i') ≠ 0) hsum_val
            have hsym := pGenCoeff_symm him ((k' : ℤ) - 1)
            rw [show (m : ℤ) - ((k' : ℤ) - 1) = k' by omega] at hsym
            rw [hdiv, ih m hm_lt him (by omega : 2 * ((k' : ℤ) - 1) ≤ m),
              ih m hm_lt him (by omega : 2 * ((k' : ℤ) - 2) ≤ m), hp0, hp1, hsym,
              show (k' : ℤ) - 1 - 1 = k' - 2 by ring, show (k' : ℤ) - 2 - 1 = k' - 3 by ring]
            push_cast; ring
          · have hsum_val :
                (2 : ℚ) ^ (i' + 1) * twoRowAlpha (m + 2) (k' : ℤ) (i' + 1) =
                  2 * (2 : ℚ) ^ i' * twoRowAlpha m ((k' : ℤ) - 2) i' := by
              rw [hmul]
              have hcongr : ∑ j ∈ Finset.range (i' + 1), (i'.choose j : ℚ) *
                  ((twoRowChar (m + 2) k' hk' j : ℚ) +
                    (twoRowChar (m + 2) k' hk' (j + 1) : ℚ)) =
                  if h2 : 2 ≤ k' then 2 * ∑ j ∈ Finset.range (i' + 1),
                    (i'.choose j : ℚ) * (twoRowChar m (k' - 2) (by omega) j : ℚ) else 0 := by
                have hpt : ∀ j ∈ Finset.range (i' + 1), (i'.choose j : ℚ) *
                    ((twoRowChar (m + 2) k' hk' j : ℚ) +
                      (twoRowChar (m + 2) k' hk' (j + 1) : ℚ)) =
                    if h2 : 2 ≤ k' then
                      2 * ((i'.choose j : ℚ) * (twoRowChar m (k' - 2) (by omega) j : ℚ))
                    else 0 := fun j hj ↦ by
                  have hjm : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
                  have hz := twoRowChar_add_two_sum_eq2 hk' hjm heq2
                  have hq := congrArg (Int.cast : ℤ → ℚ) hz
                  push_cast at hq
                  rw [hq]
                  split_ifs <;> push_cast <;> ring
                rw [Finset.sum_congr rfl hpt]
                by_cases h2 : 2 ≤ k'
                · simp [h2, Finset.mul_sum]
                · simp [h2]
              rw [hcongr]
              by_cases h2 : 2 ≤ k'
              · rw [dite_eq_left h2, sum_choose_mul_twoRowChar (by omega) him,
                  show ((k' - 2 : ℕ) : ℤ) = (k' : ℤ) - 2 by omega]; ring
              · rw [dite_eq_right h2, twoRowAlpha_eq_zero_of_neg (by omega), mul_zero]
            have hdiv : twoRowAlpha (m + 2) (k' : ℤ) (i' + 1) =
                twoRowAlpha m ((k' : ℤ) - 2) i' := by
              rw [hstep] at hsum_val
              exact mul_left_cancel₀ (by positivity : (2 * (2 : ℚ) ^ i') ≠ 0) hsum_val
            have hsym := pGenCoeff_symm him ((k' : ℤ) - 2)
            rw [show (m : ℤ) - ((k' : ℤ) - 2) = k' by omega] at hsym
            rw [hdiv, ih m hm_lt him (by omega : 2 * ((k' : ℤ) - 2) ≤ m), hp0, hp1, hsym,
              show (k' : ℤ) - 2 - 1 = k' - 3 by ring]
            push_cast; ring
        exact hrec_eq

private lemma pGenCoeff_two_mul_self (ℓ : ℕ) (k : ℤ) :
    pGenCoeff (2 * ℓ) ℓ k = trinomCoeff 1 ℓ k := by
  by_cases hk : 0 ≤ k
  · rw [pGenCoeff_of_nonneg _ _ hk, trinomCoeff_of_nonneg hk, pGenPoly_def,
      Nat.sub_self, pow_zero, one_mul, Nat.cast_one, one_smul]
  · have hkn : k < 0 := not_le.mp hk
    rw [pGenCoeff_of_neg _ _ hkn, trinomCoeff_of_neg hkn]

private lemma pGenCoeff_two_mul_zero (ℓ : ℕ) (k : ℤ) :
    pGenCoeff (2 * ℓ) 0 k = trinomCoeff 2 ℓ k := by
  rw [pGenCoeff_zero_right, trinomCoeff_two_eq_choose]

/-- At `n = 2 * ℓ` and `i = ℓ`, `twoRowAlpha (2 * ℓ) k ℓ` equals `lastTable ℓ k`. -/
theorem twoRowAlpha_last_eq_lastTable (ℓ : ℕ) (k : ℤ) :
    twoRowAlpha (2 * ℓ) k ℓ = (lastTable ℓ k : ℚ) := by
  by_cases hk0 : 0 ≤ k
  · by_cases hk : k ≤ ℓ
    · rw [twoRowAlpha_eq_pGenCoeff_diff le_rfl (by omega : 2 * k ≤ (2 * ℓ : ℕ)),
        pGenCoeff_two_mul_self, pGenCoeff_two_mul_self, lastTable_of_mem hk0 hk,
        lastEntry_def, trinomDiff_def]
    · rw [twoRowAlpha_eq_zero_of_lt_k (by omega), lastTable_of_not_mem (by omega), Int.cast_zero]
  · rw [twoRowAlpha_eq_zero_of_neg (not_le.mp hk0), lastTable_of_not_mem (by omega),
      Int.cast_zero]

/-- At `n = 2 * ℓ` and `i = 0`, `twoRowAlpha (2 * ℓ) k 0` equals `trinomDiff 2 ℓ k` for
`k ≤ ℓ`. -/
theorem twoRowAlpha_zero_eq_trinomDiff {ℓ : ℕ} {k : ℤ} (hk : k ≤ ℓ) :
    twoRowAlpha (2 * ℓ) k 0 = (trinomDiff 2 ℓ k : ℚ) := by
  rw [twoRowAlpha_eq_pGenCoeff_diff (Nat.zero_le _) (by omega : 2 * k ≤ (2 * ℓ : ℕ)),
    pGenCoeff_two_mul_zero, pGenCoeff_two_mul_zero, trinomDiff_def]

/-- Evaluation at `k = 0`: `twoRowAlpha n 0 i = 1` whenever `2 * i ≤ n`. -/
theorem twoRowAlpha_zero_eq_one {n i : ℕ} (hi : 2 * i ≤ n) : twoRowAlpha n 0 i = 1 := by
  rw [twoRowAlpha_eq_pGenCoeff_diff hi (by omega), pGenCoeff_at_zero,
    pGenCoeff_of_neg _ _ (by omega : (0 : ℤ) - 1 < 0), sub_zero, Int.cast_one]

/-! ## 2. Nonnegativity and Strict Positivity -/

private lemma pGenCoeff_diff_nonneg :
    ∀ (n i : ℕ) (k : ℤ), 2 * i ≤ n → 2 * k ≤ (n : ℤ) →
      0 ≤ pGenCoeff n i k - pGenCoeff n i (k - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i k hi hk
    by_cases hk0 : k < 0
    · rw [pGenCoeff_of_neg _ _ hk0, pGenCoeff_of_neg _ _ (by omega), sub_zero]
    · have hkn : 0 ≤ k := not_lt.mp hk0
      by_cases hkz : k = 0
      · subst hkz
        rw [pGenCoeff_at_zero, pGenCoeff_of_neg _ _ (by omega)]; norm_num
      · by_cases hi0 : i = 0
        · subst hi0
          have hpos := twoRowAlpha_zero_pos hkn (by omega : 2 * k.toNat ≤ n)
          rw [twoRowAlpha_zero hkn (by omega), ite_eq_right hkz] at hpos
          have hpos_int : (0 : ℤ) < (n.choose k.toNat : ℤ) - (n.choose (k.toNat - 1) : ℤ) := by
            exact_mod_cast hpos
          rw [pGenCoeff_zero_right, pGenCoeff_zero_right, ite_eq_left hkn,
            ite_eq_left (by omega : 0 ≤ k - 1), show (k - 1).toNat = k.toNat - 1 by omega]
          omega
        · by_cases hilt : 2 * i < n
          · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            have him : 2 * i ≤ m := by omega
            rw [pGenCoeff_succ_left him k, pGenCoeff_succ_left him (k - 1)]
            have h2 := ih m (by omega) i (k - 1) him (by omega)
            by_cases hkm : 2 * k ≤ (m : ℤ)
            · have h1 := ih m (by omega) i k him hkm
              linarith
            · have hsym := pGenCoeff_symm him (k - 1)
              rw [show (m : ℤ) - (k - 1) = k by omega] at hsym
              linarith
          · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            have him : 2 * i' ≤ m := by omega
            rw [pGenCoeff_add_two_succ m i' k, pGenCoeff_add_two_succ m i' (k - 1),
              show k - 1 - 1 = k - 2 by ring, show k - 1 - 2 = k - 2 - 1 by ring]
            have h3 := ih m (by omega) i' (k - 2) him (by omega)
            by_cases hkm : 2 * k ≤ (m : ℤ)
            · have h1 := ih m (by omega) i' k him hkm
              have h2 := ih m (by omega) i' (k - 1) him (by omega)
              rw [show k - 1 - 1 = k - 2 by ring] at h2
              linarith
            · by_cases hkm1 : 2 * k = (m : ℤ) + 1
              · have h2 := ih m (by omega) i' (k - 1) him (by omega)
                rw [show k - 1 - 1 = k - 2 by ring] at h2
                have hsym := pGenCoeff_symm him (k - 1)
                rw [show (m : ℤ) - (k - 1) = k by omega] at hsym
                linarith
              · have hsym := pGenCoeff_symm him (k - 2)
                rw [show (m : ℤ) - (k - 2) = k by omega] at hsym
                linarith

/-- Unconditional nonnegativity of `twoRowAlpha n k i` for all `n`, `k`, `i`. -/
theorem twoRowAlpha_nonneg (n : ℕ) (k : ℤ) (i : ℕ) : 0 ≤ twoRowAlpha n k i := by
  by_cases hk0 : 0 ≤ k
  · by_cases hkn : 2 * k ≤ (n : ℤ)
    · by_cases hin : 2 * i ≤ n
      · rw [twoRowAlpha_eq_pGenCoeff_diff hin hkn]
        exact_mod_cast pGenCoeff_diff_nonneg n i k hin hkn
      · rw [twoRowAlpha_eq_zero_of_lt_i k (by omega)]
    · rw [twoRowAlpha_eq_zero_of_lt_k (by omega)]
  · rw [twoRowAlpha_eq_zero_of_neg (not_le.mp hk0)]

private lemma pGenCoeff_three_one_one : pGenCoeff 3 1 1 = 2 := by
  rw [pGenCoeff_add_two_succ 1 0 1, pGenCoeff_zero_right, pGenCoeff_zero_right,
    pGenCoeff_zero_right]
  norm_num

/-- Strict positivity of `twoRowAlpha n k i` for `3 ≤ n`, `0 ≤ k`, `2 * k ≤ n`, and
`2 * i ≤ n`. -/
theorem twoRowAlpha_pos {n i : ℕ} {k : ℤ} (hn : 3 ≤ n) (hk0 : 0 ≤ k)
    (hk : 2 * k ≤ (n : ℤ)) (hi : 2 * i ≤ n) :
    0 < twoRowAlpha n k i := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
  clear hn
  induction d generalizing i k with
  | zero =>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact twoRowAlpha_zero_pos hk0 (by omega)
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [twoRowAlpha_zero_eq_one (by omega)]; norm_num
      · rw [twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
          show (1 : ℤ) - 1 = 0 by ring, pGenCoeff_three_one_one, pGenCoeff_at_zero]
        norm_num
  | succ d ih =>
    set m : ℕ := d + 3
    by_cases hieq : 2 * i = m + 1
    · have hi2 : 2 ≤ i := by omega
      have h2i : m + 1 = 2 * i := hieq.symm
      rw [show d + 1 + 3 = m + 1 by omega, h2i, twoRowAlpha_last_eq_lastTable]
      exact_mod_cast lastTable_pos hi2 hk0 (by omega)
    · have him : 2 * i ≤ m := by omega
      rw [show d + 1 + 3 = m + 1 by omega, twoRowAlpha_add_one (by omega) him]
      have hnn1 := twoRowAlpha_nonneg m k i
      have hnn2 := twoRowAlpha_nonneg m (k - 1) i
      by_cases hkm : 2 * k ≤ (m : ℤ)
      · have hp := ih hk0 hkm him
        linarith
      · have hp := ih (by omega : 0 ≤ k - 1) (by omega : 2 * (k - 1) ≤ (m : ℤ)) him
        linarith

/-- Strict positivity of `twoRowAlpha n k i` whenever `0 ≤ k`, `2 * k ≤ n`, and `2 * i < n`. -/
theorem twoRowAlpha_pos_of_lt {n i : ℕ} {k : ℤ} (hk0 : 0 ≤ k)
    (hk : 2 * k ≤ (n : ℤ)) (hi : 2 * i < n) :
    0 < twoRowAlpha n k i := by
  by_cases hn3 : 3 ≤ n
  · exact twoRowAlpha_pos hn3 hk0 hk (le_of_lt hi)
  · have hi0 : i = 0 := by omega
    subst hi0
    exact twoRowAlpha_zero_pos hk0 (by omega)

/-! ## 3. Binomial--Riordan Expansion (`lem:binomial-riordan`) -/

private lemma pGenPoly_two_mul_eq_sum (ℓ i : ℕ) (hi : i ≤ ℓ) :
    pGenPoly (2 * ℓ) i =
      ∑ t ∈ Finset.range (ℓ - i + 1),
        Polynomial.C (((ℓ - i).choose t : ℤ)) *
          (Polynomial.X ^ t * pGenPoly (2 * (ℓ - t)) (ℓ - t)) := by
  rw [pGenPoly_def, show 2 * ℓ - 2 * i = 2 * (ℓ - i) by omega, pow_mul]
  have hsq : (1 + Polynomial.X : Polynomial ℤ) ^ 2 =
      Polynomial.X + (1 + Polynomial.X + Polynomial.X ^ 2) := by ring
  rw [hsq, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htle : t ≤ ℓ - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [pGenPoly_def, show 2 * (ℓ - t) - 2 * (ℓ - t) = 0 by omega, pow_zero, one_mul]
  have hexp : ℓ - i - t + i = ℓ - t := by omega
  rw [← Polynomial.C_eq_natCast]
  calc
    Polynomial.X ^ t * (1 + Polynomial.X + Polynomial.X ^ 2) ^ (ℓ - i - t) *
        Polynomial.C (((ℓ - i).choose t : ℤ)) * (1 + Polynomial.X + Polynomial.X ^ 2) ^ i
        = Polynomial.C (((ℓ - i).choose t : ℤ)) *
            (Polynomial.X ^ t * ((1 + Polynomial.X + Polynomial.X ^ 2) ^ (ℓ - i - t) *
              (1 + Polynomial.X + Polynomial.X ^ 2) ^ i)) := by ring
    _ = Polynomial.C (((ℓ - i).choose t : ℤ)) *
          (Polynomial.X ^ t * (1 + Polynomial.X + Polynomial.X ^ 2) ^ (ℓ - t)) := by
        rw [← pow_add, hexp]

private lemma pGenCoeff_two_mul_eq_sum (ℓ i : ℕ) (hi : i ≤ ℓ) (m : ℤ) :
    pGenCoeff (2 * ℓ) i m =
      ∑ t ∈ Finset.range (ℓ - i + 1),
        ((ℓ - i).choose t : ℤ) * pGenCoeff (2 * (ℓ - t)) (ℓ - t) (m - t) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
    rw [pGenCoeff_of_nonneg _ _ hm, Int.toNat_natCast, pGenPoly_two_mul_eq_sum ℓ i hi,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ t), Polynomial.coeff_mul_X_pow']
    by_cases htm : t ≤ m'
    · rw [ite_eq_left htm, pGenCoeff_of_nonneg _ _ (by omega : 0 ≤ (m' : ℤ) - t),
        show ((m' : ℤ) - t).toNat = m' - t by omega]
    · rw [ite_eq_right htm, pGenCoeff_of_neg _ _ (by omega : (m' : ℤ) - t < 0), mul_zero]
  · have hmn : m < 0 := not_le.mp hm
    rw [pGenCoeff_of_neg _ _ hmn]
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [pGenCoeff_of_neg _ _ (by omega : m - t < 0), mul_zero]

/-- **Binomial--Riordan identity** (`lem:binomial-riordan`):
for `k ≤ ℓ` and `i ≤ ℓ`,
$\alpha_{2\ell, k, i} = \sum_{t=0}^{\ell - i} \binom{\ell - i}{t}
\alpha_{2\ell - 2t, k - t, \ell - t}$. -/
theorem lem_binomial_riordan (ℓ k i : ℕ) (hk : k ≤ ℓ) (hi : i ≤ ℓ) :
    twoRowAlpha (2 * ℓ) k i =
      ∑ t ∈ Finset.range (ℓ - i + 1),
        ((ℓ - i).choose t : ℚ) * twoRowAlpha (2 * (ℓ - t)) ((k : ℤ) - t) (ℓ - t) := by
  rw [twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
    pGenCoeff_two_mul_eq_sum ℓ i hi (k : ℤ),
    pGenCoeff_two_mul_eq_sum ℓ i hi ((k : ℤ) - 1), ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htle : t ≤ ℓ - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hk_t : 2 * ((k : ℤ) - t) ≤ ((2 * (ℓ - t) : ℕ) : ℤ) := by omega
  rw [twoRowAlpha_eq_pGenCoeff_diff le_rfl hk_t]
  push_cast
  rw [show (k : ℤ) - 1 - t = (k : ℤ) - t - 1 by ring]
  ring

/-! ## 3b. General $(r, s)$ Trinomial Inequality (`rem:more_general_ineq`) -/

private lemma trinomDiff_succ (c ℓ : ℕ) (k : ℤ) :
    trinomDiff c (ℓ + 1) k =
      trinomDiff c ℓ k + (c : ℤ) * trinomDiff c ℓ (k - 1) + trinomDiff c ℓ (k - 2) := by
  simp only [trinomDiff_def, trinomCoeff_succ]
  rw [show k - 1 - 1 = k - 2 by ring, show k - 1 - 2 = k - 3 by ring,
    show k - 2 - 1 = k - 3 by ring]
  ring

private lemma trinomDiff_of_neg (c ℓ : ℕ) {k : ℤ} (hk : k < 0) : trinomDiff c ℓ k = 0 := by
  simp [trinomDiff_def, trinomCoeff_of_neg hk, trinomCoeff_of_neg (by omega : k - 1 < 0)]

private lemma trinomDiff_self_succ (c ℓ : ℕ) :
    trinomDiff c (ℓ + 1) (ℓ + 1) =
      ((c : ℤ) - 1) * trinomDiff c ℓ ℓ + trinomDiff c ℓ ((ℓ : ℤ) - 1) := by
  simp only [trinomDiff_def, trinomCoeff_succ]
  have hsym : trinomCoeff c ℓ ((ℓ : ℤ) + 1) = trinomCoeff c ℓ ((ℓ : ℤ) - 1) := by
    have := (trinomCoeff_symm c ℓ ((ℓ : ℤ) + 1)).symm
    rwa [show 2 * (ℓ : ℤ) - ((ℓ : ℤ) + 1) = (ℓ : ℤ) - 1 by ring] at this
  rw [show (ℓ : ℤ) + 1 - 1 = ℓ by ring, show (ℓ : ℤ) + 1 - 2 = (ℓ : ℤ) - 1 by ring,
    show (ℓ : ℤ) - 1 - 1 = (ℓ : ℤ) - 2 by ring, hsym]
  ring

/-- Positivity of `trinomDiff c ℓ k` for `2 ≤ c` and `0 ≤ k ≤ ℓ`. -/
theorem trinomDiff_pos_of_ge_two {c ℓ : ℕ} {k : ℤ} (hc : 2 ≤ c) (hk0 : 0 ≤ k) (hk : k ≤ ℓ) :
    0 < trinomDiff c ℓ k := by
  induction ℓ generalizing k with
  | zero =>
    have hk_eq : k = 0 := by omega
    subst hk_eq; simp [trinomDiff_def]
  | succ ℓ ih =>
    by_cases htop : k = (ℓ + 1 : ℕ)
    · subst htop
      rw [Nat.cast_add, Nat.cast_one, trinomDiff_self_succ]
      have h1 : 0 < trinomDiff c ℓ ℓ := ih (by positivity) le_rfl
      have h2 : 0 ≤ trinomDiff c ℓ ((ℓ : ℤ) - 1) := by
        by_cases hℓ1 : 1 ≤ ℓ
        · exact le_of_lt (ih (by omega) (by omega))
        · have hℓ0 : ℓ = 0 := by omega
          subst hℓ0
          simp [trinomDiff_def]
      have hc1 : (1 : ℤ) ≤ (c : ℤ) - 1 := by omega
      nlinarith
    · rw [trinomDiff_succ]
      have h0 : 0 < trinomDiff c ℓ k := ih hk0 (by omega)
      have h1 : 0 ≤ trinomDiff c ℓ (k - 1) := by
        by_cases hk1 : 0 ≤ k - 1
        · exact le_of_lt (ih hk1 (by omega))
        · rw [trinomDiff_of_neg c ℓ (by omega)]
      have h2 : 0 ≤ trinomDiff c ℓ (k - 2) := by
        by_cases hk2 : 0 ≤ k - 2
        · exact le_of_lt (ih hk2 (by omega))
        · rw [trinomDiff_of_neg c ℓ (by omega)]
      have hc0 : (0 : ℤ) ≤ c := by omega
      nlinarith

/-- Positivity of `trinomDiff c ℓ k` for `1 ≤ c`, `2 ≤ ℓ`, and `0 ≤ k ≤ ℓ`. -/
theorem trinomDiff_pos_general {c ℓ : ℕ} {k : ℤ} (hc : 1 ≤ c) (hℓ : 2 ≤ ℓ)
    (hk0 : 0 ≤ k) (hk : k ≤ ℓ) : 0 < trinomDiff c ℓ k := by
  by_cases hc2 : 2 ≤ c
  · exact trinomDiff_pos_of_ge_two hc2 hk0 hk
  · have hc1 : c = 1 := by omega
    subst hc1
    exact trinomDiff_pos hℓ hk0 hk

private lemma trinomDiff_nonneg_of_ge_two {c ℓ : ℕ} {k : ℤ} (hc : 2 ≤ c) (hk : k ≤ ℓ) :
    0 ≤ trinomDiff c ℓ k := by
  by_cases hk0 : 0 ≤ k
  · exact le_of_lt (trinomDiff_pos_of_ge_two hc hk0 hk)
  · rw [trinomDiff_of_neg c ℓ (not_le.mp hk0)]

private lemma lem_frac_3_c {c a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ} (hc : 1 ≤ c)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
    (h₁₂ : a₁ * b₂ ≤ a₂ * b₁) (h₂₃ : a₂ * b₃ ≤ a₃ * b₂) (h₃₄ : a₃ * b₄ ≤ a₄ * b₃) :
    (a₁ + c * a₂ + a₃) * (b₂ + c * b₃ + b₄) ≤ (a₂ + c * a₃ + a₄) * (b₁ + c * b₂ + b₃) := by
  have h₁₃ : a₁ * b₃ ≤ a₃ * b₁ := by nlinarith
  have h₁₄ : a₁ * b₄ ≤ a₄ * b₁ := by nlinarith
  have h₂₄ : a₂ * b₄ ≤ a₄ * b₂ := by nlinarith
  have hid : (a₂ + c * a₃ + a₄) * (b₁ + c * b₂ + b₃) -
        (a₁ + c * a₂ + a₃) * (b₂ + c * b₃ + b₄) =
      (a₂ * b₁ - a₁ * b₂) + c * (a₃ * b₁ - a₁ * b₃) + (a₄ * b₁ - a₁ * b₄) +
        (c ^ 2 - 1) * (a₃ * b₂ - a₂ * b₃) + c * (a₄ * b₂ - a₂ * b₄) + (a₄ * b₃ - a₃ * b₄) := by
    ring
  have hc0 : 0 ≤ c := by omega
  have hc2 : 0 ≤ c ^ 2 - 1 := by nlinarith
  have ht1 : 0 ≤ a₂ * b₁ - a₁ * b₂ := by omega
  have ht2 : 0 ≤ c * (a₃ * b₁ - a₁ * b₃) := mul_nonneg hc0 (by omega)
  have ht3 : 0 ≤ a₄ * b₁ - a₁ * b₄ := by omega
  have ht4 : 0 ≤ (c ^ 2 - 1) * (a₃ * b₂ - a₂ * b₃) := mul_nonneg hc2 (by omega)
  have ht5 : 0 ≤ c * (a₄ * b₂ - a₂ * b₄) := mul_nonneg hc0 (by omega)
  have ht6 : 0 ≤ a₄ * b₃ - a₃ * b₄ := by omega
  linarith

private lemma trinomCoeff_central_top_step (c k : ℕ) :
    trinomCoeff c (k + 1) (k + 1 : ℕ) =
      (c : ℤ) * trinomCoeff c k k + 2 * trinomCoeff c k ((k : ℤ) - 1) := by
  have hsucc := trinomCoeff_succ c k ((k + 1 : ℕ) : ℤ)
  have hsym : trinomCoeff c k ((k + 1 : ℕ) : ℤ) = trinomCoeff c k ((k : ℤ) - 1) := by
    have := (trinomCoeff_symm c k ((k + 1 : ℕ) : ℤ)).symm
    rwa [show 2 * (k : ℤ) - ((k + 1 : ℕ) : ℤ) = (k : ℤ) - 1 by push_cast; ring] at this
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by push_cast; ring, hsym] at hsucc
  rw [hsucc]; ring

private lemma trinom_rem_nonneg {c k : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k)
    {A B : ℤ} (hB_pos : 0 < B) (hv : 0 < 2 * (k : ℤ) * A - ((c : ℤ) - 1) * B)
    (hQ : 0 ≤ 2 * (k : ℤ) * A ^ 2 - (2 * (c : ℤ) - 2) * A * B -
      (2 * (k : ℤ) + 4 - c) * B ^ 2) :
    0 ≤ (8 * ((k : ℤ) ^ 2 * c - 2 * k ^ 2 + 3 * k * c - 6 * k + 3 * c - 3)) * A -
      (8 * (k : ℤ) ^ 2 * c - 16 * k ^ 2 + 2 * k * c ^ 2 + 24 * k * c - 56 * k +
        12 * c - 48) * B := by
  set C1 : ℤ := 8 * ((k : ℤ) ^ 2 * c - 2 * k ^ 2 + 3 * k * c - 6 * k + 3 * c - 3)
  set C0 : ℤ := 8 * (k : ℤ) ^ 2 * c - 16 * k ^ 2 + 2 * k * c ^ 2 + 24 * k * c - 56 * k +
    12 * c - 48
  have hc2 : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hC1_pos : 0 < C1 := by dsimp [C1]; nlinarith
  have hQ_C : 2 * (k : ℤ) * C0 ^ 2 - (2 * (c : ℤ) - 2) * C0 * C1 -
      (2 * (k : ℤ) + 4 - c) * C1 ^ 2 =
      -(24 * (k : ℤ) * ((k : ℤ) + 2) ^ 2 * ((c : ℤ) - 2) * ((c : ℤ) + 2) ^ 3) := by
    dsimp [C1, C0]; ring
  have hQ_C_le : 2 * (k : ℤ) * C0 ^ 2 - (2 * (c : ℤ) - 2) * C0 * C1 -
      (2 * (k : ℤ) + 4 - c) * C1 ^ 2 ≤ 0 := by
    rw [hQ_C]
    have hc2n : (0 : ℤ) ≤ c - 2 := by omega
    have hpos : 0 ≤ 24 * (k : ℤ) * ((k : ℤ) + 2) ^ 2 * ((c : ℤ) - 2) * ((c : ℤ) + 2) ^ 3 := by
      positivity
    linarith
  by_cases hC0 : 2 * (k : ℤ) * C0 ≤ ((c : ℤ) - 1) * C1
  · have h1 : ((c : ℤ) - 1) * B * C1 < 2 * (k : ℤ) * A * C1 :=
      mul_lt_mul_of_pos_right (by linarith) hC1_pos
    have h2 : 2 * (k : ℤ) * C0 * B ≤ ((c : ℤ) - 1) * C1 * B :=
      mul_le_mul_of_nonneg_right hC0 (le_of_lt hB_pos)
    have h3 : 2 * (k : ℤ) * (C0 * B) < 2 * (k : ℤ) * (C1 * A) := by linarith
    have hk_pos : (0 : ℤ) < 2 * (k : ℤ) := by positivity
    linarith [lt_of_mul_lt_mul_left h3 (le_of_lt hk_pos)]
  · have hC0_gt : ((c : ℤ) - 1) * C1 < 2 * (k : ℤ) * C0 := not_le.mp hC0
    have hsum_pos : 0 < 2 * (k : ℤ) * (C1 * A + C0 * B) - (2 * (c : ℤ) - 2) * B * C1 := by
      have hid_s : 2 * (k : ℤ) * (C1 * A + C0 * B) - (2 * (c : ℤ) - 2) * B * C1 =
          C1 * (2 * (k : ℤ) * A - ((c : ℤ) - 1) * B) +
            B * (2 * (k : ℤ) * C0 - ((c : ℤ) - 1) * C1) := by ring
      rw [hid_s]
      have ha : 0 < C1 * (2 * (k : ℤ) * A - ((c : ℤ) - 1) * B) := mul_pos hC1_pos hv
      have hb : 0 < B * (2 * (k : ℤ) * C0 - ((c : ℤ) - 1) * C1) := mul_pos hB_pos (by linarith)
      linarith
    have hprod : (C1 * A - C0 * B) *
          (2 * (k : ℤ) * (C1 * A + C0 * B) - (2 * (c : ℤ) - 2) * B * C1) =
        C1 ^ 2 * (2 * (k : ℤ) * A ^ 2 - (2 * (c : ℤ) - 2) * A * B -
          (2 * (k : ℤ) + 4 - c) * B ^ 2) -
          B ^ 2 * (2 * (k : ℤ) * C0 ^ 2 - (2 * (c : ℤ) - 2) * C0 * C1 -
            (2 * (k : ℤ) + 4 - c) * C1 ^ 2) := by ring
    have ht1 : 0 ≤ C1 ^ 2 * (2 * (k : ℤ) * A ^ 2 - (2 * (c : ℤ) - 2) * A * B -
        (2 * (k : ℤ) + 4 - c) * B ^ 2) := mul_nonneg (sq_nonneg C1) hQ
    have ht2 : B ^ 2 * (2 * (k : ℤ) * C0 ^ 2 - (2 * (c : ℤ) - 2) * C0 * C1 -
        (2 * (k : ℤ) + 4 - c) * C1 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg B) hQ_C_le
    have hrhs_nn : 0 ≤ (C1 * A - C0 * B) *
        (2 * (k : ℤ) * (C1 * A + C0 * B) - (2 * (c : ℤ) - 2) * B * C1) := by
      rw [hprod]; linarith
    by_contra hlt
    have hneg : (C1 * A - C0 * B) *
        (2 * (k : ℤ) * (C1 * A + C0 * B) - (2 * (c : ℤ) - 2) * B * C1) < 0 :=
      mul_neg_of_neg_of_pos (not_le.mp hlt) hsum_pos
    linarith

private lemma trinom_central_quad_inv {c m : ℕ} (hc : 2 ≤ c) (hm : 1 ≤ m) :
    (0 : ℤ) < 2 * (m : ℤ) * trinomCoeff c m m - ((c : ℤ) - 1) * trinomCoeff c m ((m : ℤ) - 1) ∧
      (0 : ℤ) ≤ 2 * (m : ℤ) * (trinomCoeff c m m) ^ 2 -
        (2 * (c : ℤ) - 2) * trinomCoeff c m m * trinomCoeff c m ((m : ℤ) - 1) -
        (2 * (m : ℤ) + 4 - c) * (trinomCoeff c m ((m : ℤ) - 1)) ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction d with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, sub_self, trinomCoeff_one_right,
      trinomCoeff_zero_right]
    refine ⟨?_, ?_⟩ <;> nlinarith
  | succ d ih =>
    set k : ℕ := d + 1
    set A := trinomCoeff c k k
    set B := trinomCoeff c k ((k : ℤ) - 1)
    set A1 := trinomCoeff c (k + 1) (k + 1 : ℕ)
    set B1 := trinomCoeff c (k + 1) k
    have hk1 : 1 ≤ k := by omega
    have hB_pos : 0 < B := trinomCoeff_pos (by omega) (by omega) (by omega)
    have hA1 : A1 = (c : ℤ) * A + 2 * B := trinomCoeff_central_top_step c k
    have hB1 : ((k : ℤ) + 2) * B1 = ((k : ℤ) + 1) * (2 * A + (c : ℤ) * B) := by
      have h := trinom_step_identity c k k
      rwa [show 2 * (k : ℤ) - (k : ℤ) + 2 = (k : ℤ) + 2 by ring] at h
    have hv_next : 0 < 2 * ((k + 1 : ℕ) : ℤ) * A1 - ((c : ℤ) - 1) * B1 := by
      have hid : 2 * (k : ℤ) * (((k : ℤ) + 2) *
            (2 * ((k + 1 : ℕ) : ℤ) * A1 - ((c : ℤ) - 1) * B1)) =
          ((k : ℤ) + 1) * ((2 * (k : ℤ) * c + 2 * c + 2) *
              (2 * (k : ℤ) * A - ((c : ℤ) - 1) * B) +
            (8 * (k : ℤ) ^ 2 + 16 * k + 2 * (c : ℤ) ^ 2 - 2) * B) := by
        push_cast
        calc
          2 * (k : ℤ) * (((k : ℤ) + 2) * (2 * (k + 1) * A1 - ((c : ℤ) - 1) * B1))
              = 2 * (k : ℤ) * (2 * (k + 1) * (k + 2) * A1 -
                  ((c : ℤ) - 1) * (((k : ℤ) + 2) * B1)) := by ring
          _ = 2 * (k : ℤ) * (2 * (k + 1) * (k + 2) * ((c : ℤ) * A + 2 * B) -
                  ((c : ℤ) - 1) * (((k : ℤ) + 1) * (2 * A + (c : ℤ) * B))) := by rw [hA1, hB1]
          _ = _ := by ring
      have hfac : 0 < 2 * (k : ℤ) * ((k : ℤ) + 2) := by positivity
      have hpos1 : 0 ≤ ((k : ℤ) + 1) * (2 * (k : ℤ) * c + 2 * c + 2) := by positivity
      have hpos2 : 0 < ((k : ℤ) + 1) * (8 * (k : ℤ) ^ 2 + 16 * k + 2 * (c : ℤ) ^ 2 - 2) * B := by
        have hc2 : (2 : ℤ) ≤ c := by exact_mod_cast hc
        have h8 : 0 < 8 * (k : ℤ) ^ 2 + 16 * k + 2 * (c : ℤ) ^ 2 - 2 := by nlinarith
        positivity
      have hmul1 : 0 < ((k : ℤ) + 1) * ((2 * (k : ℤ) * c + 2 * c + 2) *
            (2 * (k : ℤ) * A - ((c : ℤ) - 1) * B) +
          (8 * (k : ℤ) ^ 2 + 16 * k + 2 * (c : ℤ) ^ 2 - 2) * B) := by
        have ht := mul_pos (by positivity : 0 < ((k : ℤ) + 1) * (2 * (k : ℤ) * c + 2 * c + 2))
          ih.1
        nlinarith
      nlinarith
    have hrem_nn := trinom_rem_nonneg hc hk1 hB_pos ih.1 ih.2
    set C1 : ℤ := 8 * ((k : ℤ) ^ 2 * c - 2 * k ^ 2 + 3 * k * c - 6 * k + 3 * c - 3)
    set C0 : ℤ := 8 * (k : ℤ) ^ 2 * c - 16 * k ^ 2 + 2 * k * c ^ 2 + 24 * k * c - 56 * k +
      12 * c - 48
    have hQ_next : 0 ≤ 2 * ((k + 1 : ℕ) : ℤ) * A1 ^ 2 - (2 * (c : ℤ) - 2) * A1 * B1 -
        (2 * ((k + 1 : ℕ) : ℤ) + 4 - c) * B1 ^ 2 := by
      have hid_Q : 2 * (k : ℤ) * ((k : ℤ) + 2) ^ 2 *
            (2 * ((k + 1 : ℕ) : ℤ) * A1 ^ 2 - (2 * (c : ℤ) - 2) * A1 * B1 -
              (2 * ((k + 1 : ℕ) : ℤ) + 4 - c) * B1 ^ 2) =
          2 * ((k : ℤ) + 1) * ((c : ℤ) - 2) *
              ((k : ℤ) ^ 2 * c + 2 * k ^ 2 + 2 * k * c + 8 * k + 6) *
              (2 * (k : ℤ) * A ^ 2 - (2 * (c : ℤ) - 2) * A * B -
                (2 * (k : ℤ) + 4 - c) * B ^ 2) +
            ((k : ℤ) + 1) * ((c : ℤ) - 2) * B * (C1 * A - C0 * B) := by
        push_cast
        calc
          2 * (k : ℤ) * ((k : ℤ) + 2) ^ 2 *
              (2 * (k + 1) * A1 ^ 2 - (2 * (c : ℤ) - 2) * A1 * B1 -
                (2 * (k + 1) + 4 - c) * B1 ^ 2)
              = 2 * (k : ℤ) * (2 * (k + 1) * ((k + 2) * A1) ^ 2 -
                  (2 * c - 2) * ((k + 2) * A1) * ((k + 2) * B1) -
                  (2 * (k + 1) + 4 - c) * ((k + 2) * B1) ^ 2) := by ring
          _ = 2 * (k : ℤ) * (2 * (k + 1) * ((k + 2) * ((c : ℤ) * A + 2 * B)) ^ 2 -
                  (2 * c - 2) * ((k + 2) * ((c : ℤ) * A + 2 * B)) *
                    (((k : ℤ) + 1) * (2 * A + c * B)) -
                  (2 * (k + 1) + 4 - c) * (((k : ℤ) + 1) * (2 * A + c * B)) ^ 2) := by
                rw [hA1, hB1]
          _ = _ := by dsimp [C1, C0]; ring
      have hfac : 0 < 2 * (k : ℤ) * ((k : ℤ) + 2) ^ 2 := by positivity
      have hc2 : (2 : ℤ) ≤ c := by exact_mod_cast hc
      have hc2_nn : (0 : ℤ) ≤ c - 2 := by omega
      have h1 : 0 ≤ 2 * ((k : ℤ) + 1) * ((c : ℤ) - 2) *
          ((k : ℤ) ^ 2 * c + 2 * k ^ 2 + 2 * k * c + 8 * k + 6) *
          (2 * (k : ℤ) * A ^ 2 - (2 * (c : ℤ) - 2) * A * B -
            (2 * (k : ℤ) + 4 - c) * B ^ 2) :=
        mul_nonneg (by positivity) ih.2
      have h2 : 0 ≤ ((k : ℤ) + 1) * ((c : ℤ) - 2) * B * (C1 * A - C0 * B) :=
        mul_nonneg (by positivity) hrem_nn
      by_contra hlt
      have hneg := mul_neg_of_pos_of_neg hfac (not_le.mp hlt)
      linarith
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring]
    exact ⟨hv_next, hQ_next⟩

private lemma trinom_boundary_ge_two {c m : ℕ} (hc : 2 ≤ c) (hm : 2 ≤ m) :
    trinomDiff c (m + 1) (m + 1 : ℕ) * trinomDiff c m ((m : ℤ) - 1) ≤
      trinomDiff c (m + 1) m * trinomDiff c m m := by
  set A := trinomCoeff c m m
  set B := trinomCoeff c m ((m : ℤ) - 1)
  set pm2 := trinomCoeff c m ((m : ℤ) - 2)
  have hB_pos : 0 < B := trinomCoeff_pos (by omega) (by omega) (by omega)
  have hinv := trinom_central_quad_inv hc (by omega : 1 ≤ m)
  have hpm2 : ((m : ℤ) + 2) * pm2 = (m : ℤ) * A - (c : ℤ) * B := by
    have h := trinom_deriv_rec c m (m - 1)
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hm1, show (m : ℤ) - 1 + 1 = m by ring, show (m : ℤ) - ((m : ℤ) - 1) = 1 by ring,
      show 2 * (m : ℤ) - ((m : ℤ) - 1) + 1 = (m : ℤ) + 2 by ring,
      show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring, mul_one] at h
    dsimp [pm2, A, B]; linarith
  have hA1 : trinomCoeff c (m + 1) (m + 1 : ℕ) = (c : ℤ) * A + 2 * B :=
    trinomCoeff_central_top_step c m
  have hB1 : ((m : ℤ) + 2) * trinomCoeff c (m + 1) m =
      ((m : ℤ) + 1) * (2 * A + (c : ℤ) * B) := by
    have h := trinom_step_identity c m m
    rwa [show 2 * (m : ℤ) - (m : ℤ) + 2 = (m : ℤ) + 2 by ring] at h
  have hC1 : ((m : ℤ) + 3) * trinomCoeff c (m + 1) ((m : ℤ) - 1) =
      ((m : ℤ) + 1) * (2 * B + (c : ℤ) * pm2) := by
    have h := trinom_step_identity c m (m - 1)
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hm1, show 2 * (m : ℤ) - ((m : ℤ) - 1) + 2 = (m : ℤ) + 3 by ring,
      show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring] at h
    exact h
  have hD_m : ((m : ℤ) + 2) * ((m : ℤ) + 3) * trinomDiff c (m + 1) m =
      ((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * A + (c : ℤ) * B)) -
        ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * B + (c : ℤ) * ((m : ℤ) * A - (c : ℤ) * B)) := by
    rw [trinomDiff_def]
    calc
      ((m : ℤ) + 2) * ((m : ℤ) + 3) *
          (trinomCoeff c (m + 1) m - trinomCoeff c (m + 1) ((m : ℤ) - 1))
          = ((m : ℤ) + 3) * (((m : ℤ) + 2) * trinomCoeff c (m + 1) m) -
              ((m : ℤ) + 2) * (((m : ℤ) + 3) * trinomCoeff c (m + 1) ((m : ℤ) - 1)) := by ring
      _ = ((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * A + (c : ℤ) * B)) -
              ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * B + (c : ℤ) * (((m : ℤ) + 2) * pm2)) := by
            rw [hB1, hC1]; ring
      _ = _ := by rw [hpm2]
  have hD_p1 : ((m : ℤ) + 2) * trinomDiff c (m + 1) (m + 1 : ℕ) =
      ((m : ℤ) + 2) * ((c : ℤ) * A + 2 * B) - ((m : ℤ) + 1) * (2 * A + (c : ℤ) * B) := by
    rw [trinomDiff_def, show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, mul_sub, hA1, hB1]
  have hD_m_cur : trinomDiff c m m = A - B := by rw [trinomDiff_def]
  have hD_mm1 : ((m : ℤ) + 2) * trinomDiff c m ((m : ℤ) - 1) =
      ((m : ℤ) + 2) * B - ((m : ℤ) * A - (c : ℤ) * B) := by
    rw [trinomDiff_def, show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring, mul_sub, hpm2]
  have hrem_nn := trinom_rem_nonneg hc (by omega : 1 ≤ m) hB_pos hinv.1 hinv.2
  set C1 : ℤ := 8 * ((m : ℤ) ^ 2 * c - 2 * m ^ 2 + 3 * m * c - 6 * m + 3 * c - 3)
  set C0 : ℤ := 8 * (m : ℤ) ^ 2 * c - 16 * m ^ 2 + 2 * m * c ^ 2 + 24 * m * c - 56 * m +
    12 * c - 48
  have hid_main : 2 * (m : ℤ) * ((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3) *
        (trinomDiff c (m + 1) m * trinomDiff c m m -
          trinomDiff c (m + 1) (m + 1 : ℕ) * trinomDiff c m ((m : ℤ) - 1)) =
      (2 * (m : ℤ) ^ 2 * c + 4 * m ^ 2 + 4 * m * c + 16 * m + 12) *
          (2 * (m : ℤ) * A ^ 2 - (2 * (c : ℤ) - 2) * A * B -
            (2 * (m : ℤ) + 4 - c) * B ^ 2) +
        B * (C1 * A - C0 * B) := by
    calc
      2 * (m : ℤ) * ((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3) *
          (trinomDiff c (m + 1) m * trinomDiff c m m -
            trinomDiff c (m + 1) (m + 1 : ℕ) * trinomDiff c m ((m : ℤ) - 1))
          = 2 * (m : ℤ) * (((m : ℤ) + 2) *
              (((m : ℤ) + 2) * ((m : ℤ) + 3) * trinomDiff c (m + 1) m) * trinomDiff c m m -
            ((m : ℤ) + 3) * (((m : ℤ) + 2) * trinomDiff c (m + 1) (m + 1 : ℕ)) *
              (((m : ℤ) + 2) * trinomDiff c m ((m : ℤ) - 1))) := by ring
      _ = 2 * (m : ℤ) * (((m : ℤ) + 2) *
              (((m : ℤ) + 3) * (((m : ℤ) + 1) * (2 * A + (c : ℤ) * B)) -
                ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * B + (c : ℤ) * ((m : ℤ) * A - (c : ℤ) * B))) *
              (A - B) -
            ((m : ℤ) + 3) *
              (((m : ℤ) + 2) * ((c : ℤ) * A + 2 * B) - ((m : ℤ) + 1) * (2 * A + (c : ℤ) * B)) *
              (((m : ℤ) + 2) * B - ((m : ℤ) * A - (c : ℤ) * B))) := by
            rw [hD_m, hD_m_cur, hD_p1, hD_mm1]
      _ = _ := by dsimp [C1, C0]; ring
  have hfac_pos : 0 < 2 * (m : ℤ) * ((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3) := by positivity
  have h1 : 0 ≤ (2 * (m : ℤ) ^ 2 * c + 4 * m ^ 2 + 4 * m * c + 16 * m + 12) *
      (2 * (m : ℤ) * A ^ 2 - (2 * (c : ℤ) - 2) * A * B -
        (2 * (m : ℤ) + 4 - c) * B ^ 2) :=
    mul_nonneg (by positivity) hinv.2
  have h2 : 0 ≤ B * (C1 * A - C0 * B) := mul_nonneg (le_of_lt hB_pos) hrem_nn
  by_contra hlt
  have hneg : 2 * (m : ℤ) * ((m : ℤ) + 2) ^ 2 * ((m : ℤ) + 3) *
      (trinomDiff c (m + 1) m * trinomDiff c m m -
        trinomDiff c (m + 1) (m + 1 : ℕ) * trinomDiff c m ((m : ℤ) - 1)) < 0 :=
    mul_neg_of_pos_of_neg hfac_pos (by linarith)
  linarith

private lemma cor_ank_rec_ge_two_int {c ℓ : ℕ} {k : ℤ} (hc : 2 ≤ c) (hℓ : 2 ≤ ℓ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ - 1) :
    trinomDiff c ℓ (k + 1) * trinomDiff c (ℓ - 1) (k - 1) ≤
      trinomDiff c ℓ k * trinomDiff c (ℓ - 1) k := by
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 2 := ⟨ℓ - 2, by omega⟩
  clear hℓ
  induction d generalizing k with
  | zero =>
    have hk_eq : k = 1 := by omega
    subst hk_eq
    have h10 : trinomDiff c 1 0 = 1 := by simp [trinomDiff_def]
    have h11 : trinomDiff c 1 1 = (c : ℤ) - 1 := by simp [trinomDiff_def]
    have h21 : trinomDiff c 2 1 = 2 * (c : ℤ) - 1 := by
      simp [trinomDiff_def, trinomCoeff_one_right, trinomCoeff_zero_right]; ring
    have h22 : trinomDiff c 2 2 = (c : ℤ) ^ 2 - 2 * c + 2 := by
      have h2 := trinomCoeff_two_right c 2
      rw [trinomDiff_def, show (2 : ℤ) - 1 = 1 by ring, trinomCoeff_one_right]
      push_cast at h2 ⊢; linarith
    rw [show (0 + 2 : ℕ) - 1 = 1 by omega, show (1 : ℤ) + 1 = 2 by ring,
      show (1 : ℤ) - 1 = 0 by ring, h10, h11, h21, h22]
    have hc2 : (2 : ℤ) ≤ c := by exact_mod_cast hc
    nlinarith
  | succ d ih =>
    set m : ℕ := d + 2
    have hm2 : 2 ≤ m := by omega
    rw [show d + 1 + 2 = m + 1 by omega] at hk2 ⊢
    rw [Nat.add_sub_cancel]
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring] at hk2
    by_cases hk_one : k = 1
    · subst hk_one
      have h0 : trinomDiff c m 0 = 1 := by simp [trinomDiff_def]
      have h1 : trinomDiff c m 1 = (c : ℤ) * m - 1 := by
        simp [trinomDiff_def, trinomCoeff_one_right, trinomCoeff_zero_right]
      have h1' : trinomDiff c (m + 1) 1 = (c : ℤ) * (m + 1) - 1 := by
        simp [trinomDiff_def, trinomCoeff_one_right, trinomCoeff_zero_right]
      have h2' : 2 * trinomDiff c (m + 1) 2 =
          2 * ((m : ℤ) + 1) + (c : ℤ) ^ 2 * (m + 1) * m - 2 * (c : ℤ) * (m + 1) := by
        have h := trinomCoeff_two_right c (m + 1)
        rw [trinomDiff_def, show (2 : ℤ) - 1 = 1 by ring, trinomCoeff_one_right, mul_sub]
        push_cast at h ⊢; linarith
      rw [show (1 : ℤ) + 1 = 2 by ring, show (1 : ℤ) - 1 = 0 by ring, h0, h1, h1', mul_one]
      have hc2 : (2 : ℤ) ≤ c := by exact_mod_cast hc
      have hm_z : (2 : ℤ) ≤ m := by exact_mod_cast hm2
      have hdiff : 2 * ((c : ℤ) * (m + 1) - 1) * ((c : ℤ) * m - 1) - 2 * trinomDiff c (m + 1) 2 =
          (m : ℤ) * ((m : ℤ) * c ^ 2 + c * (c - 2) - 2) := by
        linarith
      have hpos : 0 ≤ (m : ℤ) * ((m : ℤ) * c ^ 2 + c * (c - 2) - 2) := by
        have h1 : (4 : ℤ) ≤ (c : ℤ) ^ 2 := by nlinarith
        have h2 : (8 : ℤ) ≤ (m : ℤ) * c ^ 2 := by nlinarith
        have h3 : 0 ≤ (c : ℤ) * (c - 2) := mul_nonneg (by positivity) (by omega)
        nlinarith
      linarith
    · by_cases hk_top : k = m
      · subst hk_top; exact trinom_boundary_ge_two hc hm2
      · by_cases hk_two : k = 2
        · subst hk_two
          have hm3 : 3 ≤ m := by omega
          have hr1 := trinomDiff_succ c m 3
          have hr2 : trinomDiff c m 2 =
              trinomDiff c (m - 1) 2 + (c : ℤ) * trinomDiff c (m - 1) 1 +
                trinomDiff c (m - 1) 0 := by
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using trinomDiff_succ c (m - 1) 2
          have hr3 := trinomDiff_succ c m 2
          have hr4 : trinomDiff c m 1 =
              trinomDiff c (m - 1) 1 + (c : ℤ) * trinomDiff c (m - 1) 0 := by
            have h := trinomDiff_succ c (m - 1) 1
            rw [Nat.sub_add_cancel (by omega : 1 ≤ m), show (1 : ℤ) - 1 = 0 by ring,
              show (1 : ℤ) - 2 = -1 by ring] at h
            have hz : trinomDiff c (m - 1) (-1 : ℤ) = 0 :=
              trinomDiff_of_neg c (m - 1) (by decide)
            linarith
          have hb_m2 : 0 < trinomDiff c m 2 :=
            trinomDiff_pos_of_ge_two hc (by decide) (by omega)
          have hb_1 : 0 < trinomDiff c (m - 1) 1 :=
            trinomDiff_pos_of_ge_two hc (by decide) (by omega)
          have hb_2 : 0 < trinomDiff c (m - 1) 2 :=
            trinomDiff_pos_of_ge_two hc (by decide) (by omega)
          have hb_0 : 0 < trinomDiff c (m - 1) 0 :=
            trinomDiff_pos_of_ge_two hc (by decide) (by omega)
          have h12 : trinomDiff c m 3 * trinomDiff c (m - 1) 1 ≤
              trinomDiff c m 2 * trinomDiff c (m - 1) 2 := by
            simpa [Nat.sub_sub] using ih (k := 2) (by omega) (by omega)
          have h23 : trinomDiff c m 2 * trinomDiff c (m - 1) 0 ≤
              trinomDiff c m 1 * trinomDiff c (m - 1) 1 := by
            simpa [Nat.sub_sub] using ih (k := 1) (by omega) (by omega)
          have h0 : 0 ≤ trinomDiff c m 0 := le_of_lt (trinomDiff_pos_of_ge_two hc le_rfl (by omega))
          have hmed : (trinomDiff c m 3 + (c : ℤ) * trinomDiff c m 2 + trinomDiff c m 1) *
                (trinomDiff c (m - 1) 1 + (c : ℤ) * trinomDiff c (m - 1) 0) ≤
              (trinomDiff c m 2 + (c : ℤ) * trinomDiff c m 1) *
                (trinomDiff c (m - 1) 2 + (c : ℤ) * trinomDiff c (m - 1) 1 +
                  trinomDiff c (m - 1) 0) := by
            have h13 : trinomDiff c m 3 * trinomDiff c (m - 1) 0 ≤
                trinomDiff c m 1 * trinomDiff c (m - 1) 2 := by nlinarith
            have hid : (trinomDiff c m 2 + (c : ℤ) * trinomDiff c m 1) *
                  (trinomDiff c (m - 1) 2 + (c : ℤ) * trinomDiff c (m - 1) 1 +
                    trinomDiff c (m - 1) 0) -
                (trinomDiff c m 3 + (c : ℤ) * trinomDiff c m 2 + trinomDiff c m 1) *
                  (trinomDiff c (m - 1) 1 + (c : ℤ) * trinomDiff c (m - 1) 0) =
                (trinomDiff c m 2 * trinomDiff c (m - 1) 2 -
                    trinomDiff c m 3 * trinomDiff c (m - 1) 1) +
                  (c : ℤ) * (trinomDiff c m 1 * trinomDiff c (m - 1) 2 -
                    trinomDiff c m 3 * trinomDiff c (m - 1) 0) +
                  ((c : ℤ) ^ 2 - 1) * (trinomDiff c m 1 * trinomDiff c (m - 1) 1 -
                    trinomDiff c m 2 * trinomDiff c (m - 1) 0) := by ring
            have hc0 : (0 : ℤ) ≤ c := by positivity
            have hc2 : (0 : ℤ) ≤ (c : ℤ) ^ 2 - 1 := by
              have hc_ge : (2 : ℤ) ≤ c := by exact_mod_cast hc
              nlinarith
            have t1 : 0 ≤ trinomDiff c m 2 * trinomDiff c (m - 1) 2 -
                trinomDiff c m 3 * trinomDiff c (m - 1) 1 := by omega
            have t2 : 0 ≤ (c : ℤ) * (trinomDiff c m 1 * trinomDiff c (m - 1) 2 -
                trinomDiff c m 3 * trinomDiff c (m - 1) 0) := mul_nonneg hc0 (by omega)
            have t3 : 0 ≤ ((c : ℤ) ^ 2 - 1) * (trinomDiff c m 1 * trinomDiff c (m - 1) 1 -
                trinomDiff c m 2 * trinomDiff c (m - 1) 0) := mul_nonneg hc2 (by omega)
            linarith
          have hden_pos : 0 < trinomDiff c (m - 1) 2 + (c : ℤ) * trinomDiff c (m - 1) 1 +
              trinomDiff c (m - 1) 0 := by
            have : (0 : ℤ) ≤ c := by positivity
            nlinarith
          have hadd : (trinomDiff c m 2 + (c : ℤ) * trinomDiff c m 1) *
                (trinomDiff c (m - 1) 2 + (c : ℤ) * trinomDiff c (m - 1) 1 +
                  trinomDiff c (m - 1) 0) ≤
              (trinomDiff c m 2 + (c : ℤ) * trinomDiff c m 1 + trinomDiff c m 0) *
                (trinomDiff c (m - 1) 2 + (c : ℤ) * trinomDiff c (m - 1) 1 +
                  trinomDiff c (m - 1) 0) := by nlinarith
          have htot := le_trans hmed hadd
          rw [show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring,
            hr1, show (3 : ℤ) - 1 = 2 by ring, show (3 : ℤ) - 2 = 1 by ring,
            hr3, show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) - 2 = 0 by ring]
          calc
            _ = (trinomDiff c m 3 + (c : ℤ) * trinomDiff c m 2 + trinomDiff c m 1) *
                  (trinomDiff c (m - 1) 1 + (c : ℤ) * trinomDiff c (m - 1) 0) := by rw [← hr4]
            _ ≤ (trinomDiff c m 2 + (c : ℤ) * trinomDiff c m 1 + trinomDiff c m 0) *
                  (trinomDiff c (m - 1) 2 + (c : ℤ) * trinomDiff c (m - 1) 1 +
                    trinomDiff c (m - 1) 0) := htot
            _ = _ := by rw [← hr2]
        · have hm3 : 3 ≤ m := by omega
          have hr1 := trinomDiff_succ c m (k + 1)
          have hr2 : trinomDiff c m k =
              trinomDiff c (m - 1) k + (c : ℤ) * trinomDiff c (m - 1) (k - 1) +
                trinomDiff c (m - 1) (k - 2) := by
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using trinomDiff_succ c (m - 1) k
          have hr3 := trinomDiff_succ c m k
          have hr4 : trinomDiff c m (k - 1) =
              trinomDiff c (m - 1) (k - 1) + (c : ℤ) * trinomDiff c (m - 1) (k - 2) +
                trinomDiff c (m - 1) (k - 3) := by
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ m), show k - 1 - 1 = k - 2 by ring,
              show k - 1 - 2 = k - 3 by ring] using trinomDiff_succ c (m - 1) (k - 1)
          have hb1 : 0 < trinomDiff c (m - 1) k :=
            trinomDiff_pos_of_ge_two hc (by omega) (by omega)
          have hb2 : 0 < trinomDiff c (m - 1) (k - 1) :=
            trinomDiff_pos_of_ge_two hc (by omega) (by omega)
          have hb3 : 0 < trinomDiff c (m - 1) (k - 2) :=
            trinomDiff_pos_of_ge_two hc (by omega) (by omega)
          have hb4 : 0 < trinomDiff c (m - 1) (k - 3) :=
            trinomDiff_pos_of_ge_two hc (by omega) (by omega)
          have h12 : trinomDiff c m (k + 1) * trinomDiff c (m - 1) (k - 1) ≤
              trinomDiff c m k * trinomDiff c (m - 1) k := ih (by omega) (by omega)
          have h23 : trinomDiff c m k * trinomDiff c (m - 1) (k - 2) ≤
              trinomDiff c m (k - 1) * trinomDiff c (m - 1) (k - 1) := by
            simpa [show k - 1 + 1 = k by ring, show k - 1 - 1 = k - 2 by ring] using
              ih (k := k - 1) (by omega) (by omega)
          have h34 : trinomDiff c m (k - 1) * trinomDiff c (m - 1) (k - 3) ≤
              trinomDiff c m (k - 2) * trinomDiff c (m - 1) (k - 2) := by
            simpa [show k - 2 + 1 = k - 1 by ring, show k - 2 - 1 = k - 3 by ring] using
              ih (k := k - 2) (by omega) (by omega)
          rw [hr1, show k + 1 - 1 = k by ring, show k + 1 - 2 = k - 1 by ring, hr3]
          calc
            _ = (trinomDiff c m (k + 1) + (c : ℤ) * trinomDiff c m k + trinomDiff c m (k - 1)) *
                  (trinomDiff c (m - 1) (k - 1) + (c : ℤ) * trinomDiff c (m - 1) (k - 2) +
                    trinomDiff c (m - 1) (k - 3)) := by rw [← hr4]
            _ ≤ (trinomDiff c m k + (c : ℤ) * trinomDiff c m (k - 1) + trinomDiff c m (k - 2)) *
                  (trinomDiff c (m - 1) k + (c : ℤ) * trinomDiff c (m - 1) (k - 1) +
                    trinomDiff c (m - 1) (k - 2)) :=
                  lem_frac_3_c (Int.ofNat_le.mpr (by omega : 1 ≤ c)) hb1 hb2 hb3 hb4
                    h12 h23 h34
            _ = _ := by rw [← hr2]

private lemma cor_ank_rec_ge_two_chain {c ℓ j : ℕ} {k : ℤ} (hc : 2 ≤ c) (hj : j ≤ k)
    (hk : k ≤ ℓ - 1) :
    trinomDiff c ℓ (k + 1) * trinomDiff c (ℓ - j) (k - j) ≤
      trinomDiff c ℓ k * trinomDiff c (ℓ - j) (k + 1 - j) := by
  induction j with
  | zero => simp; ring_nf; exact le_rfl
  | succ j ih =>
    have h1 := ih (by omega)
    have hstep := cor_ank_rec_ge_two_int (c := c) (ℓ := ℓ - j) (k := k - j) hc (by omega)
      (by omega) (by omega)
    rw [show ℓ - j - 1 = ℓ - (j + 1) by omega,
      show k - (j : ℤ) + 1 = k + 1 - j by ring,
      show k - (j : ℤ) - 1 = k - ((j + 1 : ℕ) : ℤ) by push_cast; ring] at hstep
    have hd1 : 0 < trinomDiff c (ℓ - j) (k - j) :=
      trinomDiff_pos_of_ge_two hc (by omega) (by omega)
    have hd2 : 0 < trinomDiff c (ℓ - j) (k + 1 - j) :=
      trinomDiff_pos_of_ge_two hc (by omega) (by omega)
    have hp := mul_le_mul h1 hstep
      (mul_nonneg (le_of_lt hd2) (trinomDiff_nonneg_of_ge_two hc (by omega)))
      (mul_nonneg (trinomDiff_nonneg_of_ge_two hc (by omega)) (le_of_lt hd2))
    have hmul : trinomDiff c (ℓ - j) (k - j) * trinomDiff c (ℓ - j) (k + 1 - j) *
          (trinomDiff c ℓ (k + 1) * trinomDiff c (ℓ - (j + 1)) (k - ↑(j + 1))) ≤
        trinomDiff c (ℓ - j) (k - j) * trinomDiff c (ℓ - j) (k + 1 - j) *
          (trinomDiff c ℓ k * trinomDiff c (ℓ - (j + 1)) (k - j)) := by
      linarith
    rw [show k + 1 - ((j + 1 : ℕ) : ℤ) = k - (j : ℤ) by push_cast; ring]
    exact le_of_mul_le_mul_left hmul (mul_pos hd1 hd2)

private lemma trinomCoeff_add_right (r s ℓ : ℕ) (k : ℤ) :
    trinomCoeff (r + s) ℓ k =
      ∑ j ∈ Finset.range (ℓ + 1),
        (ℓ.choose j : ℤ) * (r : ℤ) ^ j * trinomCoeff s (ℓ - j) (k - j) := by
  by_cases hk0 : 0 ≤ k
  · rw [trinomCoeff_of_nonneg hk0, Nat.cast_add]
    set P : ℤ[X] := 1 + (s : ℤ) • Polynomial.X + Polynomial.X ^ 2
    set Q : ℤ[X] := (r : ℤ) • Polynomial.X
    have hsum :
        (1 + ((r : ℤ) + (s : ℤ)) • Polynomial.X + Polynomial.X ^ 2 : ℤ[X]) = Q + P := by
      dsimp [P, Q]; rw [add_smul]; ring
    rw [hsum, (Commute.all Q P).add_pow ℓ, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hQj : Q ^ j = Polynomial.C ((r : ℤ) ^ j) * Polynomial.X ^ j := by
      dsimp [Q]; rw [smul_eq_C_mul, mul_pow, Polynomial.C_pow]
    have hterm : (Q ^ j * P ^ (ℓ - j) * (ℓ.choose j : ℤ[X])).coeff k.toNat =
        (ℓ.choose j : ℤ) * (r : ℤ) ^ j * (P ^ (ℓ - j) * Polynomial.X ^ j).coeff k.toNat := by
      rw [hQj, ← Polynomial.C_eq_natCast (ℓ.choose j), show Polynomial.C ((r : ℤ) ^ j) *
            Polynomial.X ^ j * P ^ (ℓ - j) * Polynomial.C ((ℓ.choose j : ℕ) : ℤ) =
          Polynomial.C ((ℓ.choose j : ℤ) * (r : ℤ) ^ j) * (P ^ (ℓ - j) * Polynomial.X ^ j) by
        rw [Polynomial.C_mul]; ring, Polynomial.coeff_C_mul]
    rw [hterm, Polynomial.coeff_mul_X_pow']
    by_cases hjk : (j : ℤ) ≤ k
    · have hjk_n : j ≤ k.toNat := by omega
      rw [ite_eq_left hjk_n, trinomCoeff_of_nonneg (by omega : 0 ≤ k - (j : ℤ)),
        show (k - (j : ℤ)).toNat = k.toNat - j by omega]
    · have hjk_n : ¬ j ≤ k.toNat := by omega
      rw [ite_eq_right hjk_n, trinomCoeff_of_neg (by omega : k - (j : ℤ) < 0), mul_zero]
  · rw [trinomCoeff_of_neg (not_le.mp hk0)]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [trinomCoeff_of_neg (by omega : k - (j : ℤ) < 0), mul_zero]

private lemma trinomDiff_add_right (r s ℓ : ℕ) (k : ℤ) :
    trinomDiff (r + s) ℓ k =
      ∑ j ∈ Finset.range (ℓ + 1),
        (ℓ.choose j : ℤ) * (r : ℤ) ^ j * trinomDiff s (ℓ - j) (k - j) := by
  simp only [trinomDiff_def, trinomCoeff_add_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show k - 1 - (j : ℤ) = k - (j : ℤ) - 1 by ring]; ring

private lemma rem_more_general_ineq_ge_two_int {r s ℓ : ℕ} {k : ℤ} (hs : 2 ≤ s)
    (hk : k ≤ ℓ - 1) :
    trinomDiff s ℓ (k + 1) * trinomDiff (r + s) ℓ k ≤
      trinomDiff s ℓ k * trinomDiff (r + s) ℓ (k + 1) := by
  rw [trinomDiff_add_right r s ℓ k, trinomDiff_add_right r s ℓ (k + 1),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hwt : 0 ≤ (ℓ.choose j : ℤ) * (r : ℤ) ^ j := by positivity
  have hterm : trinomDiff s ℓ (k + 1) * trinomDiff s (ℓ - j) (k - j) ≤
      trinomDiff s ℓ k * trinomDiff s (ℓ - j) (k + 1 - j) := by
    by_cases hjk : (j : ℤ) ≤ k
    · exact cor_ank_rec_ge_two_chain hs hjk hk
    · rw [trinomDiff_of_neg s (ℓ - j) (by omega), mul_zero]
      exact mul_nonneg (trinomDiff_nonneg_of_ge_two hs (by omega))
        (trinomDiff_nonneg_of_ge_two hs (by omega))
  nlinarith

/-- Cross-multiplied integer form of the repaired `rem:more_general_ineq`
(`draft.tex:746-757`, `eqn:more_gen_ieq`): for `1 ≤ r`, `1 ≤ s`, `3 ≤ ℓ`, and `0 ≤ k ≤ ℓ - 1`,
$d_{s,\ell,k+1} d_{r+s,\ell,k} \le d_{s,\ell,k} d_{r+s,\ell,k+1}$. -/
theorem rem_more_general_ineq_int {r s ℓ : ℕ} {k : ℤ} (_hr : 1 ≤ r) (hs : 1 ≤ s)
    (hℓ : 3 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k ≤ ℓ - 1) :
    trinomDiff s ℓ (k + 1) * trinomDiff (r + s) ℓ k ≤
      trinomDiff s ℓ k * trinomDiff (r + s) ℓ (k + 1) := by
  by_cases hs2 : 2 ≤ s
  · exact rem_more_general_ineq_ge_two_int hs2 hk
  · have hs1 : s = 1 := by omega
    subst hs1
    by_cases hr1 : r = 1
    · subst hr1; exact lem_ank_rec_int hℓ hk0 hk
    · have h12 := lem_ank_rec_int hℓ hk0 hk
      have h2rs := rem_more_general_ineq_ge_two_int (r := r - 1) (s := 2) (ℓ := ℓ) (k := k)
        le_rfl hk
      rw [show r - 1 + 2 = r + 1 by omega] at h2rs
      have hd0 : 0 < trinomDiff 2 ℓ k := trinomDiff_pos_of_ge_two le_rfl hk0 (by omega)
      have hd1 : 0 < trinomDiff 2 ℓ (k + 1) :=
        trinomDiff_pos_of_ge_two le_rfl (by omega) (by omega)
      have hp := mul_le_mul h12 h2rs
        (mul_nonneg (le_of_lt hd1)
          (trinomDiff_nonneg_of_ge_two (by omega : 2 ≤ r + 1) (by omega)))
        (mul_nonneg (le_of_lt (trinomDiff_pos (by omega) hk0 (by omega))) (le_of_lt hd1))
      have hmul : trinomDiff 2 ℓ k * trinomDiff 2 ℓ (k + 1) *
            (trinomDiff 1 ℓ (k + 1) * trinomDiff (r + 1) ℓ k) ≤
          trinomDiff 2 ℓ k * trinomDiff 2 ℓ (k + 1) *
            (trinomDiff 1 ℓ k * trinomDiff (r + 1) ℓ (k + 1)) := by
        linarith
      exact le_of_mul_le_mul_left hmul (mul_pos hd0 hd1)

/-- Repaired general $(r, s)$ inequality (`rem:more_general_ineq`, `draft.tex:746-757`,
`eqn:more_gen_ieq`): reversing the printed $\ge$ typo to $\le$ and supplying the domain bounds
`3 ≤ ℓ` and `0 ≤ k ≤ ℓ - 1`, for all `1 ≤ r` and `1 ≤ s`,
$\frac{a_{\ell,k+1,s} - a_{\ell,k,s}}{a_{\ell,k+1,r+s} - a_{\ell,k,r+s}} \le
\frac{a_{\ell,k,s} - a_{\ell,k-1,s}}{a_{\ell,k,r+s} - a_{\ell,k-1,r+s}}$. -/
theorem rem_more_general_ineq {r s ℓ : ℕ} {k : ℤ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hℓ : 3 ≤ ℓ) (hk0 : 0 ≤ k) (hk : k ≤ ℓ - 1) :
    (trinomDiff s ℓ (k + 1) : ℚ) / (trinomDiff (r + s) ℓ (k + 1) : ℚ) ≤
      (trinomDiff s ℓ k : ℚ) / (trinomDiff (r + s) ℓ k : ℚ) := by
  have hd1 : (0 : ℚ) < trinomDiff (r + s) ℓ (k + 1) :=
    Int.cast_pos.mpr (trinomDiff_pos_of_ge_two (by omega) (by omega) (by omega))
  have hd2 : (0 : ℚ) < trinomDiff (r + s) ℓ k :=
    Int.cast_pos.mpr (trinomDiff_pos_of_ge_two (by omega) hk0 (by omega))
  rw [div_le_div_iff₀ hd1 hd2]
  exact_mod_cast rem_more_general_ineq_int hr hs hℓ hk0 hk

/-! ## 4. Main Ratio Inequalities (`lem:main_ineq` and `lem:inequality`) -/

private lemma mediant_rat_le {a b c d : ℚ} (hc : 0 < c) (hd : 0 < d) (hab : a / c ≤ b / d) :
    a / c ≤ (a + b) / (c + d) ∧ (a + b) / (c + d) ≤ b / d := by
  have hm := lem_ineq (a := (a : ℝ)) (b := (b : ℝ)) (c := (c : ℝ)) (d := (d : ℝ))
    (by exact_mod_cast hc) (by exact_mod_cast hd)
  have habr : (a : ℝ) / c ≤ (b : ℝ) / d := by exact_mod_cast hab
  rw [min_eq_left habr, max_eq_right habr] at hm
  exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩

private lemma pGenCoeff_four_one_one : pGenCoeff 4 1 1 = 3 := by
  rw [pGenCoeff_add_two_succ 2 0 1, pGenCoeff_zero_right, pGenCoeff_zero_right,
    pGenCoeff_zero_right]; norm_num

private lemma pGenCoeff_four_one_two : pGenCoeff 4 1 2 = 4 := by
  rw [pGenCoeff_add_two_succ 2 0 2, pGenCoeff_zero_right, pGenCoeff_zero_right,
    pGenCoeff_zero_right]; norm_num

private lemma pGenCoeff_five_one_one : pGenCoeff 5 1 1 = 4 := by
  rw [pGenCoeff_add_two_succ 3 0 1, pGenCoeff_zero_right, pGenCoeff_zero_right,
    pGenCoeff_zero_right]; norm_num

private lemma pGenCoeff_five_one_two : pGenCoeff 5 1 2 = 7 := by
  rw [pGenCoeff_add_two_succ 3 0 2, pGenCoeff_zero_right, pGenCoeff_zero_right,
    pGenCoeff_zero_right]; norm_num

private lemma pGenCoeff_five_two_one : pGenCoeff 5 2 1 = 3 := by
  rw [pGenCoeff_add_two_succ 3 1 1, show (1 : ℤ) - 1 = 0 by ring,
    show (1 : ℤ) - 2 = -1 by ring, pGenCoeff_three_one_one, pGenCoeff_at_zero,
    pGenCoeff_of_neg _ _ (by omega)]; norm_num

private lemma pGenCoeff_five_two_two : pGenCoeff 5 2 2 = 5 := by
  rw [pGenCoeff_add_two_succ 3 1 2, show (2 : ℤ) - 1 = 1 by ring,
    show (2 : ℤ) - 2 = 0 by ring, pGenCoeff_add_two_succ 1 0 2, pGenCoeff_zero_right,
    pGenCoeff_zero_right, pGenCoeff_zero_right, pGenCoeff_three_one_one,
    pGenCoeff_at_zero]; norm_num

private lemma pGenCoeff_four_zero_two : pGenCoeff 4 0 2 = 6 := by
  rw [pGenCoeff_zero_right]; norm_num; decide

private lemma pGenCoeff_five_zero_two : pGenCoeff 5 0 2 = 10 := by
  rw [pGenCoeff_zero_right]; norm_num; decide

private lemma alpha_ratio_zero_row {n k : ℕ} (hk : 2 * (k + 1) ≤ n) :
    twoRowAlpha n ((k : ℤ) + 1) 0 / twoRowAlpha n ((k : ℤ) + 1) 0 ≤
      twoRowAlpha n k 0 / twoRowAlpha n k 0 := by
  have h1 : 0 < twoRowAlpha n ((k : ℤ) + 1) 0 := twoRowAlpha_zero_pos (by omega) (by omega)
  have h0 : 0 < twoRowAlpha n k 0 := twoRowAlpha_zero_pos (Int.natCast_nonneg k) (by omega)
  rw [div_self h1.ne', div_self h0.ne']

private lemma lem_main_ineq_five {k i : ℕ} (hk : 2 * (k + 1) ≤ 5) (hi : 2 * i ≤ 5) :
    twoRowAlpha 5 ((k : ℤ) + 1) i / twoRowAlpha 5 ((k : ℤ) + 1) 0 ≤
      twoRowAlpha 5 k i / twoRowAlpha 5 k 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact alpha_ratio_zero_row hk
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [Nat.cast_zero, zero_add, twoRowAlpha_zero_eq_one (by omega),
        twoRowAlpha_zero_eq_one (by omega), div_one,
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega), show (1 : ℤ) - 1 = 0 by ring,
        pGenCoeff_five_one_one, pGenCoeff_at_zero, pGenCoeff_zero_right, pGenCoeff_zero_right]
      norm_num
    · rw [Nat.cast_one, show (1 : ℤ) + 1 = 2 by ring,
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        show (1 : ℤ) - 1 = 0 by ring, show (2 : ℤ) - 1 = 1 by ring,
        pGenCoeff_five_one_two, pGenCoeff_five_one_one, pGenCoeff_five_zero_two,
        pGenCoeff_at_zero, pGenCoeff_zero_right, pGenCoeff_zero_right]
      norm_num
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [Nat.cast_zero, zero_add, twoRowAlpha_zero_eq_one (by omega),
        twoRowAlpha_zero_eq_one (by omega), div_one,
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega), show (1 : ℤ) - 1 = 0 by ring,
        pGenCoeff_five_two_one, pGenCoeff_at_zero, pGenCoeff_zero_right, pGenCoeff_zero_right]
      norm_num
    · rw [Nat.cast_one, show (1 : ℤ) + 1 = 2 by ring,
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
        show (1 : ℤ) - 1 = 0 by ring, show (2 : ℤ) - 1 = 1 by ring,
        pGenCoeff_five_two_two, pGenCoeff_five_two_one, pGenCoeff_five_zero_two,
        pGenCoeff_at_zero, pGenCoeff_zero_right, pGenCoeff_zero_right]
      norm_num

/-- **Main two-row ratio inequality** (`lem:main_ineq`, `eqn:ratio-proved-fully`):
for `5 ≤ n`, `2 * (k + 1) ≤ n`, and `2 * i ≤ n` (ensuring strictly positive denominators),
$\frac{\alpha_{n,k+1,i}}{\alpha_{n,k+1,0}} \le \frac{\alpha_{n,k,i}}{\alpha_{n,k,0}}$. -/
theorem lem_main_ineq (n k i : ℕ) (hn : 5 ≤ n) (hk : 2 * (k + 1) ≤ n) (hi : 2 * i ≤ n) :
    twoRowAlpha n ((k : ℤ) + 1) i / twoRowAlpha n ((k : ℤ) + 1) 0 ≤
      twoRowAlpha n k i / twoRowAlpha n k 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 5 := ⟨n - 5, by omega⟩
  clear hn
  induction d generalizing k i with
  | zero => exact lem_main_ineq_five hk hi
  | succ d ih =>
    set m : ℕ := d + 5
    rw [show d + 1 + 5 = m + 1 by omega] at hk hi ⊢
    by_cases hieq : 2 * i = m + 1
    · have hm1_eq : m + 1 = 2 * i := hieq.symm
      have hi3 : 3 ≤ i := by omega
      rw [hm1_eq, twoRowAlpha_last_eq_lastTable, twoRowAlpha_last_eq_lastTable,
        twoRowAlpha_zero_eq_trinomDiff (by omega), twoRowAlpha_zero_eq_trinomDiff (by omega)]
      exact lem_ank_rec_div hi3 (by positivity) (by omega)
    · have him : 2 * i ≤ m := by omega
      by_cases hkz : k = 0
      · subst hkz
        rw [Nat.cast_zero, zero_add, twoRowAlpha_zero_eq_one hi,
          twoRowAlpha_zero_eq_one (Nat.zero_le _), div_one]
        have hden_pos : 0 < twoRowAlpha (m + 1) 1 0 :=
          twoRowAlpha_zero_pos (by omega) (by omega)
        rw [div_le_one hden_pos,
          twoRowAlpha_add_one (m := m) (by omega) him,
          twoRowAlpha_add_one (m := m) (by omega) (by omega : 2 * 0 ≤ m),
          show (1 : ℤ) - 1 = 0 by ring,
          twoRowAlpha_zero_eq_one him, twoRowAlpha_zero_eq_one (Nat.zero_le m)]
        have hih := ih 0 i (by omega) him
        rw [Nat.cast_zero, zero_add, twoRowAlpha_zero_eq_one him,
          twoRowAlpha_zero_eq_one (Nat.zero_le m), div_one] at hih
        have hden_m : 0 < twoRowAlpha m 1 0 :=
          twoRowAlpha_zero_pos (by omega) (by omega)
        linarith [(div_le_one hden_m).mp hih]
      · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hkz
        have hrec_ki := twoRowAlpha_add_one (m := m) (k := (k : ℤ)) (by omega) him
        have hrec_k0 := twoRowAlpha_add_one (m := m) (k := (k : ℤ)) (by omega)
          (by omega : 2 * 0 ≤ m)
        have hrec_k1i := twoRowAlpha_add_one (m := m) (k := (k : ℤ) + 1) (by omega) him
        have hrec_k10 := twoRowAlpha_add_one (m := m) (k := (k : ℤ) + 1) (by omega)
          (by omega : 2 * 0 ≤ m)
        rw [show (k : ℤ) + 1 - 1 = k by ring] at hrec_k1i hrec_k10
        have hd_k : 0 < twoRowAlpha m k 0 := twoRowAlpha_zero_pos (by omega) (by omega)
        have hd_km1 : 0 < twoRowAlpha m ((k : ℤ) - 1) 0 :=
          twoRowAlpha_zero_pos (by omega) (by omega)
        have hih_km1 : twoRowAlpha m k i / twoRowAlpha m k 0 ≤
            twoRowAlpha m ((k : ℤ) - 1) i / twoRowAlpha m ((k : ℤ) - 1) 0 := by
          have h := ih (k - 1) i (by omega) him
          rwa [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega,
            show (k : ℤ) - 1 + 1 = k by ring] at h
        have hright : twoRowAlpha m k i / twoRowAlpha m k 0 ≤
            twoRowAlpha (m + 1) k i / twoRowAlpha (m + 1) k 0 := by
          rw [hrec_ki, hrec_k0]
          exact (mediant_rat_le hd_k hd_km1 hih_km1).1
        have hleft : twoRowAlpha (m + 1) ((k : ℤ) + 1) i / twoRowAlpha (m + 1) ((k : ℤ) + 1) 0 ≤
            twoRowAlpha m k i / twoRowAlpha m k 0 := by
          rw [hrec_k1i, hrec_k10]
          by_cases hk1m : 2 * (k + 1) ≤ m
          · have hd_k1 : 0 < twoRowAlpha m ((k : ℤ) + 1) 0 :=
              twoRowAlpha_zero_pos (by omega) (by omega)
            exact (mediant_rat_le hd_k1 hd_k (ih k i hk1m him)).2
          · have hz1 : twoRowAlpha m ((k : ℤ) + 1) i = 0 :=
              twoRowAlpha_eq_zero_of_lt_k (by omega) i
            have hz0 : twoRowAlpha m ((k : ℤ) + 1) 0 = 0 :=
              twoRowAlpha_eq_zero_of_lt_k (by omega) 0
            rw [hz1, hz0, zero_add, zero_add]
        exact le_trans hleft hright

/-- Cross-multiplied rational form of `lem_main_ineq`: for `5 ≤ n`, `2 * k ≤ n`, `2 * i ≤ n`,
$\alpha_{n,k+1,i} \alpha_{n,k,0} \le \alpha_{n,k,i} \alpha_{n,k+1,0}$. -/
theorem lem_main_ineq_cross {n k i : ℕ} (hn : 5 ≤ n) (hk : 2 * k ≤ n) (hi : 2 * i ≤ n) :
    twoRowAlpha n ((k : ℤ) + 1) i * twoRowAlpha n k 0 ≤
      twoRowAlpha n k i * twoRowAlpha n ((k : ℤ) + 1) 0 := by
  by_cases hk1 : 2 * (k + 1) ≤ n
  · have h0 : 0 < twoRowAlpha n ((k : ℤ) + 1) 0 := twoRowAlpha_zero_pos (by omega) (by omega)
    have h1 : 0 < twoRowAlpha n k 0 := twoRowAlpha_zero_pos (by omega) (by omega)
    exact (div_le_div_iff₀ h0 h1).mp (lem_main_ineq n k i hn hk1 hi)
  · rw [twoRowAlpha_eq_zero_of_lt_k (by omega : (n : ℤ) < 2 * ((k : ℤ) + 1)) i,
      twoRowAlpha_eq_zero_of_lt_k (by omega : (n : ℤ) < 2 * ((k : ℤ) + 1)) 0,
      zero_mul, mul_zero]

/-- **Non-last-row ratio inequality** (`lem:inequality`, `eqn:ratio-proved`):
for `2 ≤ n`, `2 * (k + 1) ≤ n`, and `2 * i < n` (ensuring strictly positive denominators),
$\frac{\alpha_{n,k+1,i}}{\alpha_{n,k+1,0}} \le \frac{\alpha_{n,k,i}}{\alpha_{n,k,0}}$. -/
theorem lem_inequality (n k i : ℕ) (hn : 2 ≤ n) (hk : 2 * (k + 1) ≤ n) (hi : 2 * i < n) :
    twoRowAlpha n ((k : ℤ) + 1) i / twoRowAlpha n ((k : ℤ) + 1) 0 ≤
      twoRowAlpha n k i / twoRowAlpha n k 0 := by
  by_cases hn5 : 5 ≤ n
  · exact lem_main_ineq n k i hn5 hk (le_of_lt hi)
  · rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
    · have hi0 : i = 0 := by omega
      subst hi0
      exact alpha_ratio_zero_row hk
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact alpha_ratio_zero_row hk
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [Nat.cast_zero, zero_add, twoRowAlpha_zero_eq_one (by omega),
          twoRowAlpha_zero_eq_one (by omega), div_one,
          twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
          twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
          show (1 : ℤ) - 1 = 0 by ring, pGenCoeff_three_one_one, pGenCoeff_at_zero,
          pGenCoeff_zero_right, pGenCoeff_zero_right]
        norm_num
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact alpha_ratio_zero_row hk
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · rw [Nat.cast_zero, zero_add, twoRowAlpha_zero_eq_one (by omega),
            twoRowAlpha_zero_eq_one (by omega), div_one,
            twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
            twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
            show (1 : ℤ) - 1 = 0 by ring, pGenCoeff_four_one_one, pGenCoeff_at_zero,
            pGenCoeff_zero_right, pGenCoeff_zero_right]
          norm_num
        · rw [Nat.cast_one, show (1 : ℤ) + 1 = 2 by ring,
            twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
            twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
            twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
            twoRowAlpha_eq_pGenCoeff_diff (by omega) (by omega),
            show (1 : ℤ) - 1 = 0 by ring, show (2 : ℤ) - 1 = 1 by ring,
            pGenCoeff_four_one_two, pGenCoeff_four_one_one, pGenCoeff_four_zero_two,
            pGenCoeff_at_zero, pGenCoeff_zero_right, pGenCoeff_zero_right]
          norm_num

/-- Cross-multiplied rational form of `lem_inequality`: for `2 ≤ n`, `2 * k ≤ n`, `2 * i < n`,
$\alpha_{n,k+1,i} \alpha_{n,k,0} \le \alpha_{n,k,i} \alpha_{n,k+1,0}$. -/
theorem lem_inequality_cross {n k i : ℕ} (hn : 2 ≤ n) (hk : 2 * k ≤ n) (hi : 2 * i < n) :
    twoRowAlpha n ((k : ℤ) + 1) i * twoRowAlpha n k 0 ≤
      twoRowAlpha n k i * twoRowAlpha n ((k : ℤ) + 1) 0 := by
  by_cases hk1 : 2 * (k + 1) ≤ n
  · have h0 : 0 < twoRowAlpha n ((k : ℤ) + 1) 0 := twoRowAlpha_zero_pos (by omega) (by omega)
    have h1 : 0 < twoRowAlpha n k 0 := twoRowAlpha_zero_pos (by omega) (by omega)
    exact (div_le_div_iff₀ h0 h1).mp (lem_inequality n k i hn hk1 hi)
  · rw [twoRowAlpha_eq_zero_of_lt_k (by omega : (n : ℤ) < 2 * ((k : ℤ) + 1)) i,
      twoRowAlpha_eq_zero_of_lt_k (by omega : (n : ℤ) < 2 * ((k : ℤ) + 1)) 0,
      zero_mul, mul_zero]

end Papers.arxiv_2307_15985

end
