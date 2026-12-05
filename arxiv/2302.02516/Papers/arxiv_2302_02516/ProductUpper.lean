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

public import Papers.arxiv_2302_02516.PairBounds

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Upper Bounds on the Cross-Sperner Product

This module proves the upper bounds on the maximum product $\pi(n, k)$ of family sizes in a
cross-Sperner $k$-tuple in $\mathcal{P}(\mathrm{Fin}\ n)$:

1. The classical bounds $\pi(n, k) \le 2^{k(n - 2)}$ (for $k \ge 2$) and
   $\pi(n, k) \le (2^n / k)^k$ (for $k \ge 1$) noted in Section 1.
2. Theorem `thm:produ`: for all $n \in \mathbb{N}$ and $k \ge 2$,
   $$\pi(n, k) \le \left(\frac{2^n}{k^2}\right)^k
     \left\lfloor \frac{k}{2} \right\rfloor^{\lfloor k/2 \rfloor}
     \left\lceil \frac{k}{2} \right\rceil^{\lceil k/2 \rceil}.$$
3. The even and odd specializations $\pi(n, k) \le (2^n / (2k))^k$ ($k$ even) and
   $\pi(n, k) < (1 + 1/k)(2^n / (2k))^k$ ($k$ odd).

## Main declarations

- `Papers.arxiv_2302_02516.maxCrossSpernerProd_le_two_pow`: $\pi(n, k) \le 2^{k(n - 2)}$.
- `Papers.arxiv_2302_02516.maxCrossSpernerProd_le_pow_div`: $\pi(n, k) \le (2^n / k)^k$.
- `Papers.arxiv_2302_02516.IsCrossSperner.prod_card_le_half_pow`: per-family product bound.
- `Papers.arxiv_2302_02516.maxCrossSpernerProd_le_half_pow`: Theorem `thm:produ` for $\pi(n, k)$.
- `Papers.arxiv_2302_02516.maxCrossSpernerProd_le_even`,
  `Papers.arxiv_2302_02516.maxCrossSpernerProd_lt_odd`: even-$k$ and odd-$k$ corollaries.

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Section 1 (line 119): `maxCrossSpernerProd_le_two_pow`, `maxCrossSpernerProd_le_pow_div`.
- Section 1 / 3.2: `IsCrossSperner.prod_card_le_half_pow`,
  `maxCrossSpernerProd_le_half_pow`.
- Section 3.2 (Remarks after Theorem `thm:produ`, lines 429–431):
  `maxCrossSpernerProd_le_even`, `maxCrossSpernerProd_lt_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

open Finset

section ProductUpper

/-- AM–GM product inequality for a finite family of nonnegative reals:
$\prod_{i \in S} x_i \le \bigl(\frac{1}{|S|} \sum_{i \in S} x_i\bigr)^{|S|}$ for nonempty $S$. -/
private lemma prod_le_sum_div_card_pow {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∏ i ∈ S, f i ≤ ((∑ i ∈ S, f i) / (#S : ℝ)) ^ #S := by
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hAMGM := Real.geom_mean_le_arith_mean_weighted S (fun _ ↦ 1 / (#S : ℝ)) f
    (fun _ _ ↦ by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp [hSpos.ne'])
    hf
  have hpow := pow_le_pow_left₀ (prod_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) _) hAMGM #S
  have hLHS : (∏ i ∈ S, f i ^ (1 / (#S : ℝ))) ^ #S = ∏ i ∈ S, f i := by
    rw [← prod_pow]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_natCast (f i ^ _), ← Real.rpow_mul (hf i hi)]
    simp [hSpos.ne']
  have hRHS : ∑ i ∈ S, (1 / (#S : ℝ)) * f i = (∑ i ∈ S, f i) / (#S : ℝ) := by
    rw [← mul_sum, one_div, inv_mul_eq_div]
  rwa [hLHS, hRHS] at hpow

/-- Classical pair-product upper bound (Section 1, line 119): for $k \ge 2$,
$\pi(n, k) \le 2^{k(n - 2)}$. -/
theorem maxCrossSpernerProd_le_two_pow {n k : ℕ} (hk : 2 ≤ k) :
    maxCrossSpernerProd n k ≤ 2 ^ (k * (n - 2)) := by
  refine maxCrossSpernerProd_le fun F hF ↦ ?_
  have hk0 : 0 < k := by omega
  have hk1 : 1 < k := by omega
  have hPair01 : IsCrossSpernerPair (F ⟨0, hk0⟩) (F ⟨1, hk1⟩) :=
    ⟨hF.nonempty _, hF.nonempty _, fun A hA B hB ↦
      ⟨hF.not_subset (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)) hA hB,
       hF.not_subset (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)) hB hA⟩⟩
  have hn2 : 2 ≤ n := by simpa [Fintype.card_fin] using hPair01.two_le_card
  set P := ∏ i : Fin k, #(F i)
  have hPairLe : ∀ i j : Fin k, i ≠ j → #(F i) * #(F j) ≤ 2 ^ (2 * (n - 2)) := by
    intro i j hij
    have hP : IsCrossSpernerPair (F i) (F j) :=
      ⟨hF.nonempty i, hF.nonempty j, fun A hA B hB ↦
        ⟨hF.not_subset hij hA hB, hF.not_subset hij.symm hB hA⟩⟩
    have hcard := hP.card_mul_card_le
    rw [Fintype.card_fin] at hcard
    have hexp : 2 * n - 4 = 2 * (n - 2) := by omega
    rwa [hexp] at hcard
  have hProdOther :
      ∏ i : Fin k, ∏ j ∈ univ.erase i, #(F j) = P ^ (k - 1) := by
    have h1 : ∀ i : Fin k, ∏ j ∈ univ.erase i, #(F j) =
        ∏ j : Fin k, if j = i then 1 else #(F j) := by
      intro i
      rw [← mul_prod_erase univ (fun j ↦ if j = i then 1 else #(F j)) (mem_univ i)]
      simp only [↓reduceIte, one_mul]
      exact prod_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
    rw [prod_congr rfl (fun i _ ↦ h1 i), prod_comm]
    have h2 : ∀ j : Fin k, ∏ i : Fin k, (if j = i then 1 else #(F j)) = #(F j) ^ (k - 1) := by
      intro j
      rw [← mul_prod_erase univ (fun i ↦ if j = i then 1 else #(F j)) (mem_univ j)]
      simp only [↓reduceIte, one_mul]
      have hconst : ∏ i ∈ univ.erase j, (if j = i then 1 else #(F j)) =
          ∏ _i ∈ univ.erase j, #(F j) :=
        prod_congr rfl fun i hi ↦ by simp [(mem_erase.mp hi).1.symm]
      rw [hconst, prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    rw [prod_congr rfl (fun j _ ↦ h2 j), prod_pow]
  have hLHS : ∏ i : Fin k, ∏ j ∈ univ.erase i, (#(F i) * #(F j)) = P ^ (2 * (k - 1)) := by
    have hinner : ∀ i : Fin k,
        ∏ j ∈ univ.erase i, (#(F i) * #(F j)) =
          #(F i) ^ (k - 1) * ∏ j ∈ univ.erase i, #(F j) := by
      intro i
      rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [prod_congr rfl (fun i _ ↦ hinner i), prod_mul_distrib, prod_pow, hProdOther, ← pow_add]
    congr 1
    omega
  have hRHS : ∏ i : Fin k, ∏ j ∈ univ.erase i, (#(F i) * #(F j)) ≤
      (2 ^ (k * (n - 2))) ^ (2 * (k - 1)) := by
    calc ∏ i : Fin k, ∏ j ∈ univ.erase i, (#(F i) * #(F j))
        ≤ ∏ i : Fin k, ∏ _j ∈ univ.erase i, 2 ^ (2 * (n - 2)) := by
          refine prod_le_prod fun i _ ↦ prod_le_prod fun j hj ↦ ?_
          exact hPairLe i j (mem_erase.mp hj).1.symm
      _ = ∏ _i : Fin k, (2 ^ (2 * (n - 2))) ^ (k - 1) := by
          refine prod_congr rfl fun i _ ↦ ?_
          rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      _ = ((2 ^ (2 * (n - 2))) ^ (k - 1)) ^ k := by
          rw [prod_const, card_univ, Fintype.card_fin]
      _ = 2 ^ (2 * (n - 2) * (k - 1) * k) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ = (2 ^ (k * (n - 2))) ^ (2 * (k - 1)) := by
          rw [← pow_mul]
          congr 1
          ring
  rw [hLHS] at hRHS
  by_contra hgt
  push Not at hgt
  have hlt : (2 ^ (k * (n - 2))) ^ (2 * (k - 1)) < P ^ (2 * (k - 1)) :=
    pow_lt_pow_left₀ hgt (Nat.zero_le _) (by omega)
  omega

/-- Classical disjoint-union AM–GM upper bound (Section 1, line 119): for $k \ge 1$,
$\pi(n, k) \le (2^n / k)^k$. -/
theorem maxCrossSpernerProd_le_pow_div {n k : ℕ} (hk : 1 ≤ k) :
    (maxCrossSpernerProd n k : ℝ) ≤ ((2 : ℝ) ^ n / (k : ℝ)) ^ k := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine maxCrossSpernerProd_cast_le (by positivity) fun F hF ↦ ?_
  have hsum_le : ∑ i : Fin k, #(F i) ≤ 2 ^ n := by
    rw [← card_biUnion (fun i _ j _ hij ↦ hF.disjoint hij)]
    simpa [Fintype.card_finset, Fintype.card_fin] using card_le_univ (univ.biUnion F)
  have hsum_leR : (∑ i : Fin k, (#(F i) : ℝ)) ≤ (2 : ℝ) ^ n := by
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_le
  have hAMGM := prod_le_sum_div_card_pow univ
    (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
    (fun i : Fin k ↦ (#(F i) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  rw [card_univ, Fintype.card_fin, ← Nat.cast_prod] at hAMGM
  refine hAMGM.trans (pow_le_pow_left₀ (by positivity) ?_ k)
  exact div_le_div_of_nonneg_right hsum_leR hkR.le

/-- Weighted AM–GM upper bound on $[0, 1]$: for $a, b \ge 1$ and $0 \le x \le 1$,
$x^a (1 - x)^b \le \frac{a^a b^b}{(a + b)^{a + b}}$. -/
private lemma pow_mul_one_sub_pow_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ a * (1 - x) ^ b ≤ ((a : ℝ) ^ a * (b : ℝ) ^ b) / ((a + b : ℕ) : ℝ) ^ (a + b) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have habR : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwa : 0 ≤ (a : ℝ) / ((a + b : ℕ) : ℝ) := by positivity
  have hwb : 0 ≤ (b : ℝ) / ((a + b : ℕ) : ℝ) := by positivity
  have hwsum : (a : ℝ) / ((a + b : ℕ) : ℝ) + (b : ℝ) / ((a + b : ℕ) : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, div_self habR.ne']
  have hAMGM := Real.geom_mean_le_arith_mean2_weighted hwa hwb
    (div_nonneg hx0 haR.le) (div_nonneg (sub_nonneg.mpr hx1) hbR.le) hwsum
  have hRHS : (a : ℝ) / ((a + b : ℕ) : ℝ) * (x / (a : ℝ)) +
      (b : ℝ) / ((a + b : ℕ) : ℝ) * ((1 - x) / (b : ℝ)) = 1 / ((a + b : ℕ) : ℝ) := by
    field_simp [haR.ne', hbR.ne', habR.ne']
    ring
  rw [hRHS] at hAMGM
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hx0 haR.le) _)
      (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hx1) hbR.le) _))
    hAMGM (a + b)
  rw [mul_pow, ← Real.rpow_natCast ((x / a) ^ _), ← Real.rpow_mul (div_nonneg hx0 haR.le),
    ← Real.rpow_natCast (((1 - x) / b) ^ _),
    ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hx1) hbR.le)] at hpow
  have h1 : (a : ℝ) / ((a + b : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) = (a : ℝ) :=
    div_mul_cancel₀ _ habR.ne'
  have h2 : (b : ℝ) / ((a + b : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) = (b : ℝ) :=
    div_mul_cancel₀ _ habR.ne'
  rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, one_div, inv_pow] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (pow_nonneg haR.le a) (pow_nonneg hbR.le b))
  have hL : x ^ a / (a : ℝ) ^ a * ((1 - x) ^ b / (b : ℝ) ^ b) * ((a : ℝ) ^ a * (b : ℝ) ^ b) =
      x ^ a * (1 - x) ^ b := by
    have ha_ne : (a : ℝ) ^ a ≠ 0 := by positivity
    have hb_ne : (b : ℝ) ^ b ≠ 0 := by positivity
    field_simp [ha_ne, hb_ne]
  rw [hL, inv_mul_eq_div] at hmul
  exact hmul

private lemma prod_upper_alg_step (T x aR bR : ℝ) {a b k : ℕ} (hab : a + b = k) :
    ((T ^ 2 * x ^ 2) / aR) ^ a * ((T ^ 2 * (1 - x) ^ 2) / bR) ^ b =
      (T ^ 2) ^ k / (aR ^ a * bR ^ b) * (x ^ a * (1 - x) ^ b) ^ 2 := by
  rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul x 2 a, ← pow_mul (1 - x) 2 b,
    mul_comm 2 a, mul_comm 2 b, pow_mul x a 2, pow_mul (1 - x) b 2, ← hab, pow_add (T ^ 2) a b]
  ring

/-- Upper bound on the product of family sizes in any cross-Sperner $k$-tuple ($k \ge 2$):
$\prod_{i=1}^k |\mathcal{F}_i| \le \bigl(\frac{2^n}{k^2}\bigr)^k
\lfloor k/2 \rfloor^{\lfloor k/2 \rfloor} \lceil k/2 \rceil^{\lceil k/2 \rceil}$. -/
theorem IsCrossSperner.prod_card_le_half_pow {α : Type*} [Fintype α]
    {k : ℕ} (hk : 2 ≤ k) {F : Fin k → Finset (Finset α)} (hF : IsCrossSperner F) :
    ((∏ i : Fin k, #(F i) : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ Fintype.card α / ((k : ℝ) ^ 2)) ^ k *
        ((k / 2 : ℕ) : ℝ) ^ (k / 2) * (((k + 1) / 2 : ℕ) : ℝ) ^ ((k + 1) / 2) := by
  classical
  set n := Fintype.card α
  set a := k / 2
  set b := (k + 1) / 2
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a + b = k := by omega
  have hak : a < k := by omega
  set S₁ : Finset (Fin k) := univ.filter fun i : Fin k ↦ i.val < a
  set S₂ : Finset (Fin k) := univ.filter fun i : Fin k ↦ a ≤ i.val
  obtain ⟨hdisj, hunion, hS₁_card_raw, hS₂_card_raw⟩ := fin_split_lt_ge (k := k) hak.le
  have hS₁_card : #S₁ = a := hS₁_card_raw
  have hS₂_card : #S₂ = b := by
    have h2 : #S₂ = k - a := hS₂_card_raw
    omega
  set 𝒢 := S₁.biUnion F
  set ℋ := S₂.biUnion F
  have hPair : IsCrossSpernerPair 𝒢 ℋ := hF.union_split ha1 hak
  have h𝒢_card : #𝒢 = ∑ i ∈ S₁, #(F i) :=
    card_biUnion fun i _ j _ hij ↦ hF.disjoint hij
  have hℋ_card : #ℋ = ∑ i ∈ S₂, #(F i) :=
    card_biUnion fun i _ j _ hij ↦ hF.disjoint hij
  have hS₁_ne : S₁.Nonempty := card_pos.mp (by omega)
  have hS₂_ne : S₂.Nonempty := card_pos.mp (by omega)
  have hProdSplit : ((∏ i : Fin k, #(F i) : ℕ) : ℝ) =
      (∏ i ∈ S₁, (#(F i) : ℝ)) * (∏ i ∈ S₂, (#(F i) : ℝ)) := by
    rw [Nat.cast_prod, ← prod_union hdisj, hunion]
  have hAM₁ : ∏ i ∈ S₁, (#(F i) : ℝ) ≤ ((#𝒢 : ℝ) / (a : ℝ)) ^ a := by
    have h := prod_le_sum_div_card_pow S₁ hS₁_ne (fun i ↦ (#(F i) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _)
    rwa [← Nat.cast_sum, ← h𝒢_card, hS₁_card] at h
  have hAM₂ : ∏ i ∈ S₂, (#(F i) : ℝ) ≤ ((#ℋ : ℝ) / (b : ℝ)) ^ b := by
    have h := prod_le_sum_div_card_pow S₂ hS₂_ne (fun i ↦ (#(F i) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _)
    rwa [← Nat.cast_sum, ← hℋ_card, hS₂_card] at h
  set T := (2 : ℝ) ^ ((n : ℝ) / 2)
  have hT_pos : 0 < T := by positivity
  have hT_sq : T ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hSey := hPair.sqrt_card_add_sqrt_card_le
  set x : ℝ := Real.sqrt (#𝒢 : ℝ) / T
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have h1 : Real.sqrt (#𝒢 : ℝ) ≤ T := by linarith [Real.sqrt_nonneg (#ℋ : ℝ)]
    exact (div_le_one hT_pos).mpr h1
  have h𝒢_eq : (#𝒢 : ℝ) = T ^ 2 * x ^ 2 := by
    simp only [x]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp [hT_pos.ne']
  have hℋ_le : (#ℋ : ℝ) ≤ T ^ 2 * (1 - x) ^ 2 := by
    have h1 : Real.sqrt (#ℋ : ℝ) ≤ T * (1 - x) := by
      simp only [x]
      have : T * (1 - Real.sqrt (#𝒢 : ℝ) / T) = T - Real.sqrt (#𝒢 : ℝ) := by
        field_simp [hT_pos.ne']
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow] at hsq
  have hOpt : x ^ a * (1 - x) ^ b ≤ ((a : ℝ) ^ a * (b : ℝ) ^ b) / (k : ℝ) ^ k := by
    have h := pow_mul_one_sub_pow_le ha1 hb1 hx0 hx1
    simpa [hab] using h
  have hOptSq : (x ^ a * (1 - x) ^ b) ^ 2 ≤ (((a : ℝ) ^ a * (b : ℝ) ^ b) / (k : ℝ) ^ k) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx0 a) (pow_nonneg (sub_nonneg.mpr hx1) b)) hOpt 2
  have haR_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hStep1 : ((∏ i : Fin k, #(F i) : ℕ) : ℝ) ≤
      ((T ^ 2 * x ^ 2) / (a : ℝ)) ^ a * ((T ^ 2 * (1 - x) ^ 2) / (b : ℝ)) ^ b := by
    have hAM₁' : ∏ i ∈ S₁, (#(F i) : ℝ) ≤ ((T ^ 2 * x ^ 2) / (a : ℝ)) ^ a := by
      rwa [← h𝒢_eq]
    rw [hProdSplit]
    refine mul_le_mul hAM₁' ?_ (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg x)) haR_pos.le) a)
    exact hAM₂.trans (pow_le_pow_left₀
      (div_nonneg (Nat.cast_nonneg _) hbR_pos.le)
      (div_le_div_of_nonneg_right hℋ_le hbR_pos.le) b)
  have hStep2 : ((T ^ 2 * x ^ 2) / (a : ℝ)) ^ a * ((T ^ 2 * (1 - x) ^ 2) / (b : ℝ)) ^ b =
      (T ^ 2) ^ k / ((a : ℝ) ^ a * (b : ℝ) ^ b) * (x ^ a * (1 - x) ^ b) ^ 2 :=
    prod_upper_alg_step T x (a : ℝ) (b : ℝ) hab
  have hStep3 :
      (T ^ 2) ^ k / ((a : ℝ) ^ a * (b : ℝ) ^ b) * (((a : ℝ) ^ a * (b : ℝ) ^ b) / (k : ℝ) ^ k) ^ 2 =
        ((2 : ℝ) ^ n / ((k : ℝ) ^ 2)) ^ k * (a : ℝ) ^ a * (b : ℝ) ^ b := by
    rw [hT_sq, div_pow, div_pow, ← pow_mul (k : ℝ) 2 k, mul_comm 2 k, pow_mul (k : ℝ) k 2]
    have ha_ne : (a : ℝ) ^ a ≠ 0 := by positivity
    have hb_ne : (b : ℝ) ^ b ≠ 0 := by positivity
    have hk_ne : (k : ℝ) ^ k ≠ 0 := by positivity
    field_simp [ha_ne, hb_ne, hk_ne]
  calc ((∏ i : Fin k, #(F i) : ℕ) : ℝ)
      ≤ ((T ^ 2 * x ^ 2) / (a : ℝ)) ^ a * ((T ^ 2 * (1 - x) ^ 2) / (b : ℝ)) ^ b := hStep1
    _ = (T ^ 2) ^ k / ((a : ℝ) ^ a * (b : ℝ) ^ b) * (x ^ a * (1 - x) ^ b) ^ 2 := hStep2
    _ ≤ (T ^ 2) ^ k / ((a : ℝ) ^ a * (b : ℝ) ^ b) *
          (((a : ℝ) ^ a * (b : ℝ) ^ b) / (k : ℝ) ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_left hOptSq (by positivity)
    _ = ((2 : ℝ) ^ n / ((k : ℝ) ^ 2)) ^ k * (a : ℝ) ^ a * (b : ℝ) ^ b := hStep3

/-- Upper bound on $\pi(n, k)$ for all $n \in \mathbb{N}$ and $k \ge 2$:
$\pi(n, k) \le \bigl(\frac{2^n}{k^2}\bigr)^k
\lfloor k/2 \rfloor^{\lfloor k/2 \rfloor} \lceil k/2 \rceil^{\lceil k/2 \rceil}$. -/
theorem maxCrossSpernerProd_le_half_pow (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (maxCrossSpernerProd n k : ℝ) ≤
      ((2 : ℝ) ^ n / ((k : ℝ) ^ 2)) ^ k *
        ((k / 2 : ℕ) : ℝ) ^ (k / 2) * (((k + 1) / 2 : ℕ) : ℝ) ^ ((k + 1) / 2) := by
  refine maxCrossSpernerProd_cast_le (by positivity) fun F hF ↦ ?_
  simpa [Fintype.card_fin] using hF.prod_card_le_half_pow hk

/-- Even-$k$ specialization of the upper bound on $\pi(n, k)$ (Remark after `thm:produ`,
line 429): for even $k \ge 2$, $\pi(n, k) \le \bigl(\frac{2^n}{2k}\bigr)^k$. -/
theorem maxCrossSpernerProd_le_even (n : ℕ) {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    (maxCrossSpernerProd n k : ℝ) ≤ ((2 : ℝ) ^ n / (2 * (k : ℝ))) ^ k := by
  obtain ⟨m, rfl⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have h1 : (m + m) / 2 = m := by omega
  have h2 : (m + m + 1) / 2 = m := by omega
  have h := maxCrossSpernerProd_le_half_pow n hk
  rw [h1, h2] at h
  refine h.trans_eq ?_
  have hkm : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have h2m : m + m = 2 * m := by omega
  have hm_ne : (m : ℝ) ^ (2 * m) ≠ 0 := by positivity
  rw [hkm, h2m, mul_assoc, ← pow_add, ← h2m, h2m, div_pow, div_pow]
  have hsq : (2 * (m : ℝ)) ^ 2 = (2 * (2 * (m : ℝ))) * (m : ℝ) := by ring
  rw [hsq, mul_pow]
  field_simp [hm_ne]

/-- Odd-$k$ specialization of the upper bound on $\pi(n, k)$ (Remark after `thm:produ`,
lines 430–431): for odd $k \ge 3$,
$\pi(n, k) < \bigl(1 + \frac{1}{k}\bigr) \bigl(\frac{2^n}{2k}\bigr)^k$. -/
theorem maxCrossSpernerProd_lt_odd (n : ℕ) {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    (maxCrossSpernerProd n k : ℝ) < (1 + 1 / (k : ℝ)) * ((2 : ℝ) ^ n / (2 * (k : ℝ))) ^ k := by
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h := maxCrossSpernerProd_le_half_pow n hk
  rw [h1, h2] at h
  refine h.trans_lt ?_
  have hkm : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  have hprod_lt : ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) ^ m *
      ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1)) ^ m < 1 := by
    rw [← mul_pow]
    have hbase_lt : (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) *
        ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1)) < 1 := by
      rw [div_mul_div_comm, div_lt_one (mul_pos hk_pos hk_pos)]
      nlinarith
    exact pow_lt_one₀ (by positivity) hbase_lt (by omega)
  have hkey : ((m : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) <
      (1 + 1 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / 2) ^ (2 * m + 1) := by
    have hmul := mul_lt_mul_of_pos_right hprod_lt
      (show (0 : ℝ) < (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) *
        ((2 * (m : ℝ) + 1) / 2) ^ (2 * m + 1) by positivity)
    rw [one_mul] at hmul
    have hLHS :
        ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) ^ m *
            ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1)) ^ m *
          ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) *
            ((2 * (m : ℝ) + 1) / 2) ^ (2 * m + 1)) =
        (m : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ ((m : ℝ) + 1) m, div_pow, div_pow, div_pow]
      have h2m : (2 : ℝ) * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) := by ring
      rw [h2m, mul_pow, mul_pow, show 2 * m + 1 = m + m + 1 by omega, pow_succ, pow_add,
        pow_succ, pow_add]
      field_simp [hk_pos.ne']
    have hRHS : (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) = 1 + 1 / (2 * (m : ℝ) + 1) := by
      field_simp [hk_pos.ne']; ring
    rwa [hLHS, hRHS] at hmul
  rw [hkm]
  have h2pow_pos : (0 : ℝ) < ((2 : ℝ) ^ n / (2 * (m : ℝ) + 1) ^ 2) ^ (2 * m + 1) := by positivity
  have hmul2 := mul_lt_mul_of_pos_left hkey h2pow_pos
  have hEqR : ((2 : ℝ) ^ n / (2 * (m : ℝ) + 1) ^ 2) ^ (2 * m + 1) *
      ((1 + 1 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / 2) ^ (2 * m + 1)) =
      (1 + 1 / (2 * (m : ℝ) + 1)) * ((2 : ℝ) ^ n / (2 * (2 * (m : ℝ) + 1))) ^ (2 * m + 1) := by
    calc ((2 : ℝ) ^ n / (2 * (m : ℝ) + 1) ^ 2) ^ (2 * m + 1) *
            ((1 + 1 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / 2) ^ (2 * m + 1))
        = (1 + 1 / (2 * (m : ℝ) + 1)) *
            (((2 : ℝ) ^ n / (2 * (m : ℝ) + 1) ^ 2) * ((2 * (m : ℝ) + 1) / 2)) ^ (2 * m + 1) := by
          rw [mul_pow]; ring
      _ = (1 + 1 / (2 * (m : ℝ) + 1)) *
            ((2 : ℝ) ^ n / (2 * (2 * (m : ℝ) + 1))) ^ (2 * m + 1) := by
          congr 2; field_simp [hk_pos.ne']
  rw [mul_assoc]
  exact hmul2.trans_eq hEqR

end ProductUpper

end Papers.arxiv_2302_02516
