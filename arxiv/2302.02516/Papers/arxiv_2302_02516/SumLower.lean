module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Akina Kuperus, Natasha
   Morrison, Ashna Wright, "Improved Bounds for Cross-Sperner Systems", arXiv:2302.02516,
   https://arxiv.org/abs/2302.02516, DOI: https://doi.org/10.37236/11860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2302_02516.AntichainComp

import Papers.arxiv_2302_02516.PairBounds
import Mathlib.Tactic

/-!
# Lower Bounds on the Cross-Sperner Sum

This module proves the lower bounds on the maximum sum $\sigma(n, k)$ of family sizes in a
cross-Sperner $k$-tuple in $\mathcal{P}(\mathrm{Fin}\ n)$ using the star-like antichain
`starAntichain` and its incomparable complement:

1. Lemma `lem:sumlower` (`maxCrossSpernerSum_ge_of_ge_sub_logb`): for $k \ge 2$ and
   $n \ge 2k - 1 - \log_2 k$,
   $$\sigma(n, k) \ge 2^n - \frac{3}{\sqrt{2}}\Bigl(1 - \frac{1}{2^{k-1}}\Bigr)^{1/2}
     \sqrt{2^n k} + 2(k - 1).$$
2. Power-of-two corollary (`maxCrossSpernerSum_ge_of_pow_two`): when $k = 2^a \ge 2$, $n \ge 2$,
   $a \equiv n \pmod{2}$, and $n \ge 2(k - 1) - a$,
   $$\sigma(n, k) \ge 2^n - 2\sqrt{2^n k}\Bigl(1 - \frac{1}{2^k}\Bigr) + 2(k - 1).$$
3. Clean power-of-two bound (`maxCrossSpernerSum_ge_of_pow_two_clean`): dropping the factor
   $1 - 2^{-k} \le 1$ yields $\sigma(n, k) \ge 2^n - 2\sqrt{2^n k} + 2(k - 1)$.
4. Counterexample at $(n, k, a) = (1, 2, 1)$ (`erratum_sumlower_cor_n_one_counterexample`)
   showing that no cross-Sperner pair exists in $\mathcal{P}(\mathrm{Fin}\ 1)$ while the claimed
   right-hand side is $1 > 0$, establishing the necessity of $n \ge 2$.

## Main declarations

- `Papers.arxiv_2302_02516.maxCrossSpernerSum_ge_of_ge_sub_logb`: Lemma `lem:sumlower`.
- `Papers.arxiv_2302_02516.maxCrossSpernerSum_ge_of_pow_two`: power-of-two corollary for
  $n \ge 2$.
- `Papers.arxiv_2302_02516.maxCrossSpernerSum_ge_of_pow_two_clean`: clean power-of-two lower
  bound noted in Section 1 for $n \ge 2$.
- `Papers.arxiv_2302_02516.erratum_sumlower_cor_n_one_counterexample`: counterexample at
  $(n, k, a) = (1, 2, 1)$ witnessing nonexistence of a cross-Sperner pair, positivity of the
  right-hand side, and failure of the unguarded bound.

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Section 1 (lines 171–172): `maxCrossSpernerSum_ge_of_pow_two_clean`.
- Section 4.1: `maxCrossSpernerSum_ge_of_ge_sub_logb`.
- Section 4.1 (Corollary after Lemma `lem:sumlower`, lines 538–543):
  `maxCrossSpernerSum_ge_of_pow_two`, `erratum_sumlower_cor_n_one_counterexample`.

## Formalization Notes

- Section 4.1, Corollary after Lemma  (`sperner20230201.tex`, lines 538–543):
  the bound is stated for all $n, k \in \mathbb{N}$ with $k = 2^a$, $a \equiv n \pmod 2$, and
  $n \ge 2(k - 1) - a$, which fails at $(n, k, a) = (1, 2, 1)$
  (`erratum_sumlower_cor_n_one_counterexample`: no cross-Sperner pair exists in
  $\mathcal{P}(\mathrm{Fin}\ 1)$, the right-hand side is $1 > 0$, and $\sigma(1, 2) = 0 < 1$).
  Adding $n \ge 2$ excludes only this degenerate case (`maxCrossSpernerSum_ge_of_pow_two`,
  `maxCrossSpernerSum_ge_of_pow_two_clean`).
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

open Finset

section SumLowerBound

/-- For $k \ge 1$, $k \le 2^{k - 1}$. -/
private lemma self_le_two_pow_pred {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m = (m - 1) + 1 := by omega
    rw [hsub1]
    have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      conv_lhs => rw [hsub2, pow_succ]
      omega
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    omega

/-- For $k \ge 3$, $k < 2^{k - 1}$. -/
private lemma self_lt_two_pow_pred {k : ℕ} (hk : 3 ≤ k) : k < 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m = (m - 1) + 1 := by omega
    rw [hsub1]
    have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      conv_lhs => rw [hsub2, pow_succ]
      omega
    omega

/-- Nonemptiness of the incomparable complement `(compSet (starAntichain h))ᶜ` when either
`k + ℓ ≤ n` or (`3 ≤ k` and `1 ≤ ℓ`). -/
private lemma compl_compSet_starAntichain_nonempty {n k ℓ : ℕ} (hk : 2 ≤ k) (h : k - 1 + ℓ ≤ n)
    (hne : k + ℓ ≤ n ∨ (3 ≤ k ∧ 1 ≤ ℓ)) :
    (compSet (starAntichain h))ᶜ.Nonempty := by
  set 𝒜 := starAntichain h
  have hIE := compNum_add_card_posetConvexHull 𝒜
  rw [posetConvexHull_starAntichain h, card_starAntichain h, card_upsetClosure_starAntichain h,
    card_downsetClosure_starAntichain hk h] at hIE
  set r := n - ℓ - (k - 1)
  have hnl : n - ℓ = r + (k - 1) := by omega
  have hpow_le : 2 ^ r ≤ 2 ^ (n - ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : 2 ^ (n - ℓ) = 2 ^ r * 2 ^ (k - 1) := by rw [hnl, pow_add]
  have hpow2 : 2 ^ n = (2 ^ r * 2 ^ (k - 1)) * 2 ^ ℓ := by
    rw [← hpow1, ← pow_add, Nat.sub_add_cancel (by omega)]
  set P := 2 ^ r * 2 ^ (k - 1)
  set Q := 2 ^ ℓ
  have hIE' : compNum 𝒜 + (k - 1) = P - 2 ^ r + k * Q := by
    rw [← hpow1]; exact hIE
  have hpow_le' : 2 ^ r ≤ P := by
    rw [← hpow1]; exact hpow_le
  have hP_sub : (P - 2 ^ r) + 2 ^ r = P := Nat.sub_add_cancel hpow_le'
  have hlt : compNum 𝒜 < 2 ^ n := by
    rcases hne with hkl | ⟨hk3, hℓ1⟩
    · have hr1 : 1 ≤ r := by omega
      have h2r : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
      have h1 : k ≤ P := by
        calc k ≤ 2 ^ (k - 1) := self_le_two_pow_pred (by omega)
          _ = 1 * 2 ^ (k - 1) := (one_mul _).symm
          _ ≤ 2 ^ r * 2 ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : 1 ≤ Q := Nat.one_le_two_pow
      have hkP : (P - k) + k = P := Nat.sub_add_cancel h1
      have hmul2 : P * Q = (P - k) * Q + k * Q := by
        conv_lhs => rw [← hkP, Nat.add_mul]
      have hmulQ : P - k ≤ (P - k) * Q := by
        simpa using Nat.mul_le_mul_left (P - k) h2
      omega
    · have h1 : k < P := by
        calc k < 2 ^ (k - 1) := self_lt_two_pow_pred hk3
          _ = 1 * 2 ^ (k - 1) := (one_mul _).symm
          _ ≤ 2 ^ r * 2 ^ (k - 1) := Nat.mul_le_mul_right _ Nat.one_le_two_pow
      have h2 : 2 ≤ Q := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ1
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hmul : 1 ≤ (P - k) * (Q - 1) := Nat.mul_pos (by omega) (by omega)
      have h1Q : (Q - 1) + 1 = Q := Nat.sub_add_cancel (by omega)
      have hkP : (P - k) + k = P := Nat.sub_add_cancel (by omega)
      have hmul1 : (P - k) * Q = (P - k) * (Q - 1) + (P - k) := by
        conv_lhs => rw [← h1Q, Nat.mul_add, mul_one]
      have hmul2 : P * Q = (P - k) * Q + k * Q := by
        conv_lhs => rw [← hkP, Nat.add_mul]
      omega
  have hcompl := card_compl (compSet 𝒜)
  rw [Fintype.card_finset, Fintype.card_fin, ← compNum_def] at hcompl
  exact card_pos.mp (by omega)

/-- Helper construction: given $k \ge 2$ and $\ell \in \mathbb{N}$ with $k - 1 + \ell \le n$ such
that `(compSet (starAntichain h))ᶜ` is nonempty, taking $\mathcal{F}_i = \{F_i\}$ for
$0 \le i < k - 1$ and $\mathcal{F}_{k - 1}$ to be all sets incomparable to $\mathcal{A}$ gives a
cross-Sperner $k$-tuple, yielding
$\sigma(n, k) \ge 2^n - k 2^{\ell} - 2^{n - \ell}(1 - 2^{-(k - 1)}) + 2(k - 1)$. -/
private lemma maxCrossSpernerSum_ge_of_starAntichain {n k ℓ : ℕ} (hk : 2 ≤ k)
    (h : k - 1 + ℓ ≤ n) (h𝒞 : (compSet (starAntichain h))ᶜ.Nonempty) :
    (2 : ℝ) ^ n - (k : ℝ) * (2 : ℝ) ^ ℓ - (2 : ℝ) ^ (n - ℓ) * (1 - 1 / (2 : ℝ) ^ (k - 1)) +
        2 * ((k - 1 : ℕ) : ℝ) ≤
      (maxCrossSpernerSum n k : ℝ) := by
  set 𝒜 := starAntichain h
  set 𝒞 := (compSet 𝒜)ᶜ
  let F : Fin k → Finset (Finset (Fin n)) := fun i ↦
    if hi : i.val < k - 1 then {starAntichainMember h ⟨i.val, hi⟩} else 𝒞
  have hF : IsCrossSperner F := by
    refine isCrossSperner_def.mpr ⟨fun i ↦ ?_, fun i j hij A hA B hB hAB ↦ ?_⟩
    · dsimp only [F]
      split_ifs
      · exact singleton_nonempty _
      · exact h𝒞
    · dsimp only [F] at hA hB
      split_ifs at hA hB with hi hj hj
      · rw [mem_singleton] at hA hB; subst hA; subst hB
        have hne : (⟨i.val, hi⟩ : Fin (k - 1)) ≠ ⟨j.val, hj⟩ := fun heq ↦ by
          have hval : i.val = j.val := congrArg (Fin.val : Fin (k - 1) → ℕ) heq
          exact hij (Fin.ext hval)
        exact starAntichainMember_incomparable h hne hAB
      · rw [mem_singleton] at hA; subst hA
        have hBnot : B ∉ compSet 𝒜 := mem_compl.mp hB
        exact hBnot (mem_compSet.mpr ⟨starAntichainMember h ⟨i.val, hi⟩,
          starAntichainMember_mem_starAntichain h ⟨i.val, hi⟩, Or.inl hAB⟩)
      · rw [mem_singleton] at hB; subst hB
        have hAnot : A ∉ compSet 𝒜 := mem_compl.mp hA
        exact hAnot (mem_compSet.mpr ⟨starAntichainMember h ⟨j.val, hj⟩,
          starAntichainMember_mem_starAntichain h ⟨j.val, hj⟩, Or.inr hAB⟩)
      · exact hij (Fin.ext (by omega))
  have hSum : ∑ i : Fin k, #(F i) = (k - 1) + #𝒞 := by
    have hlast : (⟨k - 1, by omega⟩ : Fin k) ∈ univ := mem_univ _
    rw [← add_sum_erase _ _ hlast]
    have hlastVal : #(F ⟨k - 1, by omega⟩) = #𝒞 := by simp [F]
    have hrest : ∑ i ∈ univ.erase (⟨k - 1, by omega⟩ : Fin k), #(F i) = k - 1 := by
      have h1 : ∀ i ∈ univ.erase (⟨k - 1, by omega⟩ : Fin k), #(F i) = 1 := fun i hi ↦ by
        have hne : i ≠ ⟨k - 1, by omega⟩ := (mem_erase.mp hi).1
        have hlt : i.val < k - 1 := by
          have := i.isLt
          by_contra hge
          exact hne (Fin.ext (by dsimp only; omega))
        simp [F, hlt]
      rw [sum_congr rfl h1, sum_const, card_erase_of_mem hlast, card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    rw [hlastVal, hrest, add_comm]
  have h𝒞card : #𝒞 + compNum 𝒜 = 2 ^ n := by
    have hcard := card_compl (compSet 𝒜)
    rw [Fintype.card_finset, Fintype.card_fin, ← compNum_def] at hcard
    have hcard' : #𝒞 = 2 ^ n - compNum 𝒜 := hcard
    have hle : compNum 𝒜 ≤ 2 ^ n := by
      rw [compNum_def]
      simpa [Fintype.card_finset, Fintype.card_fin] using card_le_univ (compSet 𝒜)
    omega
  have hle : (k - 1) + #𝒞 ≤ maxCrossSpernerSum n k :=
    hSum ▸ sum_card_le_maxCrossSpernerSum hF
  have hleR : ((k - 1 : ℕ) : ℝ) + (#𝒞 : ℝ) ≤ (maxCrossSpernerSum n k : ℝ) := by
    exact_mod_cast hle
  have h𝒞R : (#𝒞 : ℝ) + (compNum 𝒜 : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast h𝒞card
  have hcomp := compNum_starAntichain hk h
  linarith

/-- Elementary inequality for $t \in [1/\sqrt{2}, \sqrt{2}]$: $1/t + t \le 3/\sqrt{2}$. -/
private lemma add_inv_le_three_div_sqrt_two {t : ℝ} (ht_lo : 1 / Real.sqrt 2 ≤ t)
    (ht_hi : t ≤ Real.sqrt 2) :
    1 / t + t ≤ 3 / Real.sqrt 2 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  have h1 : 0 ≤ Real.sqrt 2 - t := sub_nonneg.mpr ht_hi
  have h2 : 0 ≤ Real.sqrt 2 * t - 1 := by
    have := (div_le_iff₀ hs2_pos).mp ht_lo
    linarith
  have hprod : 0 ≤ (Real.sqrt 2 - t) * (Real.sqrt 2 * t - 1) := mul_nonneg h1 h2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_add' _ _ _ ht_pos.ne', div_le_div_iff₀ ht_pos hs2_pos]
  nlinarith

/-- Real-algebraic bound for `maxCrossSpernerSum_ge_of_ge_sub_logb` when
`2 * ℓ = n - a` and `a = logb 2 (k / q) + c` with `-1 < c ≤ 1`. -/
private lemma sum_lower_real_bound {n k ℓ : ℕ} {q : ℝ} {a : ℤ}
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hq_pos : 0 < q) (hℓ_le : ℓ ≤ n)
    (h2ℓ_eq : 2 * (ℓ : ℤ) = (n : ℤ) - a)
    (hc_lo : -1 < (a : ℝ) - Real.logb 2 ((k : ℝ) / q))
    (hc_hi : (a : ℝ) - Real.logb 2 ((k : ℝ) / q) ≤ 1) :
    (k : ℝ) * (2 : ℝ) ^ ℓ + (2 : ℝ) ^ (n - ℓ) * q ≤
      (3 / Real.sqrt 2) * Real.sqrt q * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) := by
  set x₀ : ℝ := Real.logb 2 ((k : ℝ) / q)
  set c : ℝ := (a : ℝ) - x₀
  have h2a : (2 : ℝ) ^ (a : ℝ) = ((k : ℝ) / q) * (2 : ℝ) ^ c := by
    have ha_eq : (a : ℝ) = x₀ + c := by simp [c]
    rw [ha_eq, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (div_pos hk_pos hq_pos)]
  set t : ℝ := (2 : ℝ) ^ (c / 2)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht_sq : t ^ 2 = (2 : ℝ) ^ c := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have ht_lo : 1 / Real.sqrt 2 ≤ t := by
    have h1 : (2 : ℝ) ^ ((-1 : ℝ) / 2) ≤ t :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ ((-1 : ℝ) / 2) = 1 / Real.sqrt 2 := by
      rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, one_div]
    rwa [h2] at h1
  have ht_hi : t ≤ Real.sqrt 2 := by
    have h1 : t ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [← Real.sqrt_eq_rpow] at h1
  have ht_sum : 1 / t + t ≤ 3 / Real.sqrt 2 := add_inv_le_three_div_sqrt_two ht_lo ht_hi
  have hℓR : (ℓ : ℝ) = ((n : ℝ) - (a : ℝ)) / 2 := by
    have hR : 2 * (ℓ : ℝ) = (n : ℝ) - (a : ℝ) := by exact_mod_cast h2ℓ_eq
    linarith
  have hnlR : ((n - ℓ : ℕ) : ℝ) = ((n : ℝ) + (a : ℝ)) / 2 := by
    rw [Nat.cast_sub hℓ_le]
    linarith
  have h2ℓ : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(a : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) ℓ, hℓR,
      show ((n : ℝ) - (a : ℝ)) / 2 = (n : ℝ) / 2 + -(a : ℝ) / 2 by ring,
      Real.rpow_add (by norm_num)]
  have h2nl : (2 : ℝ) ^ (n - ℓ) = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((a : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (n - ℓ), hnlR,
      show ((n : ℝ) + (a : ℝ)) / 2 = (n : ℝ) / 2 + (a : ℝ) / 2 by ring,
      Real.rpow_add (by norm_num)]
  have h2a_half : (2 : ℝ) ^ ((a : ℝ) / 2) = (Real.sqrt (k : ℝ) / Real.sqrt q) * t := by
    have hsq_eq : ((2 : ℝ) ^ ((a : ℝ) / 2)) ^ 2 = ((Real.sqrt (k : ℝ) / Real.sqrt q) * t) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num),
        show (a : ℝ) / 2 * ((2 : ℕ) : ℝ) = (a : ℝ) by norm_num, h2a, mul_pow, div_pow,
        Real.sq_sqrt hk_pos.le, Real.sq_sqrt hq_pos.le, ht_sq]
    have hpos1 : 0 ≤ (2 : ℝ) ^ ((a : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have hpos2 : 0 ≤ (Real.sqrt (k : ℝ) / Real.sqrt q) * t := by positivity
    nlinarith
  have h2neg_half : (2 : ℝ) ^ (-(a : ℝ) / 2) = (Real.sqrt q / Real.sqrt (k : ℝ)) * (1 / t) := by
    rw [show -(a : ℝ) / 2 = -((a : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), h2a_half]
    have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    field_simp [hsk, hsq, ht_pos.ne']
  have h2n_half : (2 : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hMainTerm :
      (k : ℝ) * (2 : ℝ) ^ ℓ + (2 : ℝ) ^ (n - ℓ) * q =
        Real.sqrt q * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) * (1 / t + t) := by
    rw [h2ℓ, h2nl, h2neg_half, h2a_half, h2n_half, Real.sqrt_mul (by positivity)]
    have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    field_simp [hsk, hsq, ht_pos.ne']
    rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hq_pos.le]
    ring
  rw [hMainTerm]
  calc Real.sqrt q * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) * (1 / t + t)
      ≤ Real.sqrt q * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) * (3 / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left ht_sum (mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg _))
    _ = (3 / Real.sqrt 2) * Real.sqrt q * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) := by ring

/-- Lower bound on $\sigma(n, k)$: for $k \ge 2$ and
$n \ge 2k - 1 - \log_2 k$,
$$\sigma(n, k) \ge 2^n - \frac{3}{\sqrt{2}} \left(1 - \frac{1}{2^{k - 1}}\right)^{1/2}
\sqrt{2^n k} + 2(k - 1).$$ -/
theorem maxCrossSpernerSum_ge_of_ge_sub_logb {n k : ℕ} (hk : 2 ≤ k)
    (hn : 2 * (k : ℝ) - 1 - Real.logb 2 (k : ℝ) ≤ (n : ℝ)) :
    (2 : ℝ) ^ n -
        (3 / Real.sqrt 2) * Real.sqrt (1 - 1 / (2 : ℝ) ^ (k - 1)) *
          Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) +
        2 * ((k - 1 : ℕ) : ℝ) ≤
      (maxCrossSpernerSum n k : ℝ) := by
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hkR_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set q : ℝ := 1 - 1 / (2 : ℝ) ^ (k - 1)
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hq_pos : 0 < q := by
    simp only [q]
    have : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hpow_ge2
    linarith
  have hq_lt1 : q < 1 := by
    simp only [q]
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) by positivity]
  set x₀ : ℝ := Real.logb 2 ((k : ℝ) / q)
  have hx₀_gt_log : Real.logb 2 (k : ℝ) < x₀ := by
    refine Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hkR_pos ?_
    exact (lt_div_iff₀ hq_pos).mpr (by nlinarith)
  have hx₀_le_add1 : x₀ ≤ Real.logb 2 (k : ℝ) + 1 := by
    have h1 : Real.logb 2 (k : ℝ) + 1 = Real.logb 2 ((k : ℝ) * 2) := by
      rw [Real.logb_mul hkR_pos.ne' (by norm_num),
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    rw [h1]
    refine (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (div_pos hkR_pos hq_pos)
      (by positivity)).mpr ?_
    rw [div_le_iff₀ hq_pos]
    have hq_ge_half : (1 / 2 : ℝ) ≤ q := by
      simp only [q]
      have : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hpow_ge2
      linarith
    nlinarith
  set m : ℤ := ⌈((n : ℝ) - x₀ - 1) / 2⌉
  set a : ℤ := (n : ℤ) - 2 * m
  have hm_ge : ((n : ℝ) - x₀ - 1) / 2 ≤ (m : ℝ) := Int.le_ceil _
  have hm_lt : (m : ℝ) < ((n : ℝ) - x₀ - 1) / 2 + 1 := Int.ceil_lt_add_one _
  have ha_gt : x₀ - 1 < (a : ℝ) := by
    have : (a : ℝ) = (n : ℝ) - 2 * (m : ℝ) := by simp [a]
    linarith
  have ha_le : (a : ℝ) ≤ x₀ + 1 := by
    have : (a : ℝ) = (n : ℝ) - 2 * (m : ℝ) := by simp [a]
    linarith
  have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlog_le_pred : Real.logb 2 (k : ℝ) ≤ (k : ℝ) - 1 := by
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by exact_mod_cast self_le_two_pow_pred hk_pos
    have h1 := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hkR_pos (by positivity)).mpr hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    linarith
  have hn_ge_k : (k : ℝ) ≤ (n : ℝ) := by linarith
  have hm_nonneg : 0 ≤ m := by
    have hgt_neg1 : (-1 : ℝ) < ((n : ℝ) - x₀ - 1) / 2 := by linarith
    have hm_gt : (-1 : ℝ) < (m : ℝ) := hgt_neg1.trans_le hm_ge
    have hm_int : (-1 : ℤ) < m := by exact_mod_cast hm_gt
    omega
  set ℓ : ℕ := m.toNat
  have hℓ_coe : (ℓ : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  have hna_sum : 2 * (k : ℝ) - 2 < (n : ℝ) + (a : ℝ) := by linarith
  have hna_int : (2 * (k : ℤ) - 2) < (n : ℤ) + a := by exact_mod_cast hna_sum
  have hkl_le : k + ℓ ≤ n := by omega
  have h_le : k - 1 + ℓ ≤ n := by omega
  have h𝒞 := compl_compSet_starAntichain_nonempty hk h_le (Or.inl hkl_le)
  have hBase := maxCrossSpernerSum_ge_of_starAntichain hk h_le h𝒞
  have hBoundTerm := sum_lower_real_bound (n := n) (k := k) (ℓ := ℓ) (q := q) (a := a)
    hkR_pos hq_pos (by omega) (by omega) (by linarith) (by linarith)
  linarith

/-- Corollary after Lemma  (repaired for $n \ge 2$): when $k = 2^a \ge 2$
where $a$ has the same parity as $n$ and $n \ge 2(k - 1) - a$,
$$\sigma(n, k) \ge 2^n - 2\sqrt{2^n k}\left(1 - \frac{1}{2^k}\right) + 2(k - 1).$$ -/
theorem maxCrossSpernerSum_ge_of_pow_two {n a : ℕ} (ha : 1 ≤ a) (hn2 : 2 ≤ n)
    (hpar : a % 2 = n % 2) (hn : 2 * (2 ^ a - 1) - a ≤ n) :
    (2 : ℝ) ^ n -
        2 * Real.sqrt ((2 : ℝ) ^ n * ((2 ^ a : ℕ) : ℝ)) * (1 - 1 / (2 : ℝ) ^ (2 ^ a)) +
        2 * (((2 ^ a - 1 : ℕ) : ℝ)) ≤
      (maxCrossSpernerSum n (2 ^ a) : ℝ) := by
  set k := 2 ^ a
  have hk2 : 2 ≤ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have ha_le_pow : a ≤ k - 1 := by
    have := self_le_two_pow_pred ha
    have hk_eq : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      omega
    omega
  have ha_le_n : a ≤ n := by omega
  set ℓ := (n - a) / 2
  have h2ℓ : 2 * ℓ + a = n := by omega
  have h_le : k - 1 + ℓ ≤ n := by omega
  have hne : k + ℓ ≤ n ∨ (3 ≤ k ∧ 1 ≤ ℓ) := by
    rcases eq_or_lt_of_le ha with rfl | ha2
    · left; omega
    · right
      have hk3 : 3 ≤ k := by
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha2
      have hpow_ge : a + 2 ≤ k := by
        have haux : ∀ m ≥ 2, m + 2 ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            rw [pow_succ]
            omega
        exact haux a ha2
      have hℓ1 : 1 ≤ ℓ := by omega
      exact ⟨hk3, hℓ1⟩
  have h𝒞 := compl_compSet_starAntichain_nonempty hk2 h_le hne
  have hBase := maxCrossSpernerSum_ge_of_starAntichain hk2 h_le h𝒞
  have hnl : n - ℓ = ℓ + a := by omega
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) = (2 : ℝ) ^ (ℓ + a) := by
    have hmul : (2 : ℝ) ^ n * (k : ℝ) = ((2 : ℝ) ^ (ℓ + a)) ^ 2 := by
      have hkR : (k : ℝ) = (2 : ℝ) ^ a := by simp [k]
      rw [hkR, ← pow_add, ← pow_mul]
      congr 1
      omega
    rw [hmul, Real.sqrt_sq (by positivity)]
  have hEq :
      (k : ℝ) * (2 : ℝ) ^ ℓ + (2 : ℝ) ^ (n - ℓ) * (1 - 1 / (2 : ℝ) ^ (k - 1)) =
        2 * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) * (1 - 1 / (2 : ℝ) ^ k) := by
    rw [hnl, hsqrt]
    have hkR : (k : ℝ) = (2 : ℝ) ^ a := by simp [k]
    have hka : (k : ℝ) * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ + a) := by
      rw [hkR, pow_add, mul_comm]
    have hpowk : (2 : ℝ) ^ k = (2 : ℝ) * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have h2pos : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    rw [hka, hpowk]
    field_simp [h2pos]
    ring
  linarith

/-- Clean power-of-two lower bound noted in Section 1 (lines 171–172): when $k = 2^a \ge 2$,
$n \ge 2$, $a \equiv n \pmod{2}$, and $n \ge 2(k - 1) - a$,
$\sigma(n, k) \ge 2^n - 2\sqrt{2^n k} + 2(k - 1)$. -/
theorem maxCrossSpernerSum_ge_of_pow_two_clean {n a : ℕ} (ha : 1 ≤ a) (hn2 : 2 ≤ n)
    (hpar : a % 2 = n % 2) (hn : 2 * (2 ^ a - 1) - a ≤ n) :
    (2 : ℝ) ^ n - 2 * Real.sqrt ((2 : ℝ) ^ n * ((2 ^ a : ℕ) : ℝ)) +
        2 * (((2 ^ a - 1 : ℕ) : ℝ)) ≤
      (maxCrossSpernerSum n (2 ^ a) : ℝ) := by
  have h := maxCrossSpernerSum_ge_of_pow_two ha hn2 hpar hn
  have h1 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 ^ a) := by positivity
  have h2 : (0 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n * ((2 ^ a : ℕ) : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- Erratum counterexample for the unguarded Corollary in Section 4.1 (`sperner20230201.tex`,
lines 538–543): at $n = 1, k = 2, a = 1$, all stated hypotheses ($k = 2^a \ge 2$,
$a \equiv n \pmod 2$, $n \ge 2(k - 1) - a$) hold, yet no cross-Sperner pair exists in
$\mathcal{P}(\mathrm{Fin}\ 1)$, the right-hand side is $1 > 0$, and $\sigma(1, 2) = 0 < 1$. -/
theorem erratum_sumlower_cor_n_one_counterexample :
    let n := 1
    let a := 1
    let k := 2 ^ a
    a % 2 = n % 2 ∧ 2 * (k - 1) - a ≤ n ∧
      (¬ ∃ F : Fin k → Finset (Finset (Fin n)), IsCrossSperner F) ∧
      (0 : ℝ) < (2 : ℝ) ^ n -
          2 * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) * (1 - 1 / (2 : ℝ) ^ k) +
          2 * (((k - 1 : ℕ) : ℝ)) ∧
      (maxCrossSpernerSum n k : ℝ) <
        (2 : ℝ) ^ n -
          2 * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) * (1 - 1 / (2 : ℝ) ^ k) +
          2 * (((k - 1 : ℕ) : ℝ)) := by
  dsimp only
  have hno : ¬ ∃ F : Fin (2 ^ 1) → Finset (Finset (Fin 1)), IsCrossSperner F := by
    rintro ⟨F, hF⟩
    have hpair : IsCrossSpernerPair (F 0) (F 1) :=
      isCrossSpernerPair_def.mpr ⟨hF.nonempty 0, hF.nonempty 1, fun A hA B hB ↦
        ⟨hF.not_subset (by decide : (0 : Fin 2) ≠ 1) hA hB,
         hF.not_subset (by decide : (1 : Fin 2) ≠ 0) hB hA⟩⟩
    have h2 := hpair.two_le_card
    simp at h2
  have hzero : maxCrossSpernerSum 1 (2 ^ 1) = 0 := by
    refine Nat.eq_zero_of_le_zero (maxCrossSpernerSum_le fun F hF ↦ ?_)
    exact (hno ⟨F, hF⟩).elim
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 1 * ((2 ^ 1 : ℕ) : ℝ)) = 2 := by
    rw [show (2 : ℝ) ^ 1 * ((2 ^ 1 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, hno, ?_, ?_⟩
  · rw [hsqrt]
    norm_num
  · rw [hzero, hsqrt]
    norm_num

end SumLowerBound

end Papers.arxiv_2302_02516
