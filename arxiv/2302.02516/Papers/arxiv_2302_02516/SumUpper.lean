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

public import Papers.arxiv_2302_02516.SumLower

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Upper Bound and Combined Bounds on the Cross-Sperner Sum

This module proves the upper bound on $\sigma(n, k)$ and combines it
with the lower bound of `SumLower` to establish Theorem `thm:cleansum`: for all $k \ge 2$ and
$n \ge 2k$,
$$2^n - \frac{3}{\sqrt{2}}\sqrt{2^n k} + 2(k - 1) \le \sigma(n, k)
  \le 2^n - 2\sqrt{2^n(k - 1)} + 2(k - 1).$$

## Main declarations

- `Papers.arxiv_2302_02516.maxCrossSpernerSum_le_sub_sqrt`: for $k \ge 2$ and
  $2^n \ge (k - 1)(1 + \sqrt{k - 1})^2$,
  $\sigma(n, k) \le 2^n - 2\sqrt{2^n(k - 1)} + 2(k - 1)$.
- `Papers.arxiv_2302_02516.maxCrossSpernerSum_bounds`: Theorem `thm:cleansum` combining the
  lower and upper bounds on $\sigma(n, k)$ for $k \ge 2$ and $n \ge 2k$.

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Section 4.2: `maxCrossSpernerSum_le_sub_sqrt`.
- Section 1 / 4.2: `maxCrossSpernerSum_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

open Finset

section SumUpperBound

/-- Real-algebraic maximization of $s^2 + (T - s)^2$ over $r \le s \le T - r$ when
$r(1 + r) \le T$. -/
private lemma sum_upper_real_bound {T s r m H : ℝ} (hr_pos : 0 < r)
    (hs_sq : s ^ 2 = m) (hs_le_T : s ≤ T) (hH_le : H ≤ (T - s) ^ 2)
    (hm_le : m ≤ r ^ 2 * H) (hr_le_s : r ≤ s) (hT_ge : r * (1 + r) ≤ T) :
    m + H ≤ r ^ 2 + (T - r) ^ 2 := by
  have hs_nonneg : 0 ≤ s := hr_pos.le.trans hr_le_s
  have hdiv_le : s / r ≤ T - s := by
    have h1 : (s / r) ^ 2 ≤ (T - s) ^ 2 := by
      rw [div_pow, hs_sq]
      exact (div_le_iff₀ (sq_pos_of_pos hr_pos)).mpr
        ((hm_le.trans (mul_le_mul_of_nonneg_left hH_le (sq_nonneg r))).trans_eq (mul_comm _ _))
    nlinarith [div_nonneg hs_nonneg hr_pos.le, sub_nonneg.mpr hs_le_T]
  have hs_hi : s ≤ T - r := by
    have h1 : s * (1 + r) ≤ T * r := by
      have := (div_le_iff₀ hr_pos).mp hdiv_le
      linarith
    have h2 : T * r ≤ (T - r) * (1 + r) := by nlinarith
    have hpos : 0 < 1 + r := by linarith
    exact le_of_mul_le_mul_right (h1.trans h2) hpos
  have habs_lo : -(T / 2 - r) ≤ T / 2 - s := by linarith
  have habs_hi : T / 2 - s ≤ T / 2 - r := by linarith
  have hsq_le : (T / 2 - s) ^ 2 ≤ (T / 2 - r) ^ 2 := by
    nlinarith [sub_nonneg.mpr habs_lo, sub_nonneg.mpr habs_hi]
  have hId1 : s ^ 2 + (T - s) ^ 2 = T ^ 2 / 2 + 2 * (T / 2 - s) ^ 2 := by ring
  have hId2 : r ^ 2 + (T - r) ^ 2 = T ^ 2 / 2 + 2 * (T / 2 - r) ^ 2 := by ring
  linarith

/-- Upper bound on $\sigma(n, k)$: for $k \ge 2$ and $n$ such that
$2^n \ge (k - 1)(1 + \sqrt{k - 1})^2$,
$$\sigma(n, k) \le 2^n - 2\sqrt{2^n(k - 1)} + 2(k - 1).$$ -/
theorem maxCrossSpernerSum_le_sub_sqrt {n k : ℕ} (hk : 2 ≤ k)
    (hn : ((k - 1 : ℕ) : ℝ) * (1 + Real.sqrt ((k - 1 : ℕ) : ℝ)) ^ 2 ≤ (2 : ℝ) ^ n) :
    (maxCrossSpernerSum n k : ℝ) ≤
      (2 : ℝ) ^ n - 2 * Real.sqrt ((2 : ℝ) ^ n * ((k - 1 : ℕ) : ℝ)) +
        2 * ((k - 1 : ℕ) : ℝ) := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRHS_nonneg : 0 ≤ (2 : ℝ) ^ n - 2 * Real.sqrt ((2 : ℝ) ^ n * ((k - 1 : ℕ) : ℝ)) +
      2 * ((k - 1 : ℕ) : ℝ) := by
    have hsq : 0 ≤ (Real.sqrt ((2 : ℝ) ^ n) - Real.sqrt ((k - 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hk1_pos.le, mul_assoc,
      ← Real.sqrt_mul (by positivity)] at hsq
    linarith
  refine maxCrossSpernerSum_cast_le hRHS_nonneg fun F hF ↦ ?_
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun i ↦ #(F i))
  let G : Fin k → Finset (Finset (Fin n)) := F ∘ σ
  have hG : IsCrossSperner G := hF.comp_equiv σ
  have hG_mono : Monotone (fun i ↦ #(G i)) := Tuple.monotone_sort (fun i ↦ #(F i))
  have hSum_eq : ∑ i : Fin k, #(F i) = ∑ i : Fin k, #(G i) :=
    (Equiv.sum_comp σ (fun i ↦ #(F i))).symm
  rw [hSum_eq]
  set S₁ : Finset (Fin k) := univ.filter fun i : Fin k ↦ i.val < k - 1
  set S₂ : Finset (Fin k) := univ.filter fun i : Fin k ↦ k - 1 ≤ i.val
  obtain ⟨hDisj, hUnion, hS₁_card_raw, _⟩ := fin_split_lt_ge (k := k) (by omega : k - 1 ≤ k)
  have hS₁_card : #S₁ = k - 1 := hS₁_card_raw
  set 𝒢 := S₁.biUnion G
  set ℋ := S₂.biUnion G
  have hPair : IsCrossSpernerPair 𝒢 ℋ :=
    hG.union_split (by omega : 1 ≤ k - 1) (by omega : k - 1 < k)
  have h𝒢_card : #𝒢 = ∑ i ∈ S₁, #(G i) := card_biUnion fun i _ j _ hij ↦ hG.disjoint hij
  have hℋ_card : #ℋ = ∑ i ∈ S₂, #(G i) := card_biUnion fun i _ j _ hij ↦ hG.disjoint hij
  have hSum_split : ∑ i : Fin k, #(G i) = #𝒢 + #ℋ := by
    rw [h𝒢_card, hℋ_card, ← sum_union hDisj, hUnion]
  have hS₂_eq : S₂ = {⟨k - 1, by omega⟩} := by
    ext i
    simp only [S₂, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hi; ext; dsimp only; omega
    · rintro rfl; simp
  have hℋ_eq : #ℋ = #(G ⟨k - 1, by omega⟩) := by
    rw [hℋ_card, hS₂_eq, sum_singleton]
  set m := #𝒢
  have hm_ge : k - 1 ≤ m := by
    rw [h𝒢_card]
    calc k - 1 = ∑ _i ∈ S₁, 1 := by rw [sum_const, hS₁_card, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ S₁, #(G i) := sum_le_sum fun i _ ↦ card_pos.mpr (hG.nonempty i)
  have hm_le_mul : m ≤ (k - 1) * #ℋ := by
    rw [h𝒢_card, hℋ_eq]
    calc ∑ i ∈ S₁, #(G i) ≤ ∑ _i ∈ S₁, #(G ⟨k - 1, by omega⟩) := by
          refine sum_le_sum fun i hi ↦ hG_mono ?_
          simp only [S₁, mem_filter, mem_univ, true_and] at hi
          exact Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
      _ = (k - 1) * #(G ⟨k - 1, by omega⟩) := by rw [sum_const, hS₁_card, smul_eq_mul]
  have hm_le_pow : m ≤ 2 ^ n := by
    simpa [m, Fintype.card_finset, Fintype.card_fin] using card_le_univ 𝒢
  have hℋ_comp : (#ℋ : ℝ) + (compNum 𝒢 : ℝ) ≤ (2 : ℝ) ^ n := by
    have h := hPair.card_add_compNum_le
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hComp := compNum_ge 𝒢
  rw [Fintype.card_fin] at hComp
  set T : ℝ := Real.sqrt ((2 : ℝ) ^ n)
  set s : ℝ := Real.sqrt (m : ℝ)
  set r : ℝ := Real.sqrt ((k - 1 : ℕ) : ℝ)
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hk1_pos
  have hT_sq : T ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  have hs_sq : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hr_sq : r ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
  have hs_le_T : s ≤ T := Real.sqrt_le_sqrt (by exact_mod_cast hm_le_pow)
  have h2pow_half : (2 : ℝ) ^ ((n : ℝ) / 2 + 1) = 2 * T := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    congr 1
    simp only [T]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hℋ_le_sq : (#ℋ : ℝ) ≤ (T - s) ^ 2 := by
    rw [h2pow_half] at hComp
    have h1 : (#ℋ : ℝ) ≤ (2 : ℝ) ^ n - 2 * T * s + (m : ℝ) := by linarith
    rw [← hT_sq, ← hs_sq] at h1
    linarith
  have hmR : (m : ℝ) ≤ r ^ 2 * (#ℋ : ℝ) := by
    rw [hr_sq]
    exact_mod_cast hm_le_mul
  have hs_lo : r ≤ s := Real.sqrt_le_sqrt (by exact_mod_cast hm_ge)
  have hT_ge : r * (1 + r) ≤ T := by
    have h1 : (r * (1 + r)) ^ 2 ≤ T ^ 2 := by
      rw [mul_pow, hr_sq, hT_sq]
      exact hn
    nlinarith [mul_nonneg hr_pos.le (by positivity : (0 : ℝ) ≤ 1 + r)]
  have hBound := sum_upper_real_bound hr_pos hs_sq hs_le_T hℋ_le_sq hmR hs_lo hT_ge
  have hSumR : ((∑ i : Fin k, #(G i) : ℕ) : ℝ) = (m : ℝ) + (#ℋ : ℝ) := by
    exact_mod_cast hSum_split
  have hId3 :
      r ^ 2 + (T - r) ^ 2 =
        (2 : ℝ) ^ n - 2 * Real.sqrt ((2 : ℝ) ^ n * ((k - 1 : ℕ) : ℝ)) +
          2 * ((k - 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul (by positivity)]
    have hId3' :
        r ^ 2 + (T - r) ^ 2 =
          (2 : ℝ) ^ n - 2 * (T * r) + 2 * ((k - 1 : ℕ) : ℝ) := by
      rw [← hT_sq, ← hr_sq]
      ring
    exact hId3'
  linarith [hSumR, hBound, hId3]

/-- Combined clean bounds on $\sigma(n, k)$: for $k \ge 2$ and $n \ge 2k$,
$$2^n - \frac{3}{\sqrt{2}}\sqrt{2^n k} + 2(k - 1) \le \sigma(n, k)
  \le 2^n - 2\sqrt{2^n(k - 1)} + 2(k - 1).$$ -/
theorem maxCrossSpernerSum_bounds {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (2 : ℝ) ^ n - (3 / Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) +
        2 * ((k - 1 : ℕ) : ℝ) ≤
      (maxCrossSpernerSum n k : ℝ) ∧
    (maxCrossSpernerSum n k : ℝ) ≤
      (2 : ℝ) ^ n - 2 * Real.sqrt ((2 : ℝ) ^ n * ((k - 1 : ℕ) : ℝ)) +
        2 * ((k - 1 : ℕ) : ℝ) := by
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  constructor
  · have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      have h1 := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
        hkR_pos).mpr (by exact_mod_cast hk : (2 : ℝ) ≤ (k : ℝ))
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
    have hn_low : 2 * (k : ℝ) - 1 - Real.logb 2 (k : ℝ) ≤ (n : ℝ) := by
      have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hLow := maxCrossSpernerSum_ge_of_ge_sub_logb hk hn_low
    have hsqrt_le : Real.sqrt (1 - 1 / (2 : ℝ) ^ (k - 1)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have : 0 ≤ 1 / (2 : ℝ) ^ (k - 1) := by positivity
      linarith
    have hterm :
        (3 / Real.sqrt 2) * Real.sqrt (1 - 1 / (2 : ℝ) ^ (k - 1)) *
            Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) ≤
          (3 / Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) := by
      have hnonneg : 0 ≤ (3 / Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) := by positivity
      calc (3 / Real.sqrt 2) * Real.sqrt (1 - 1 / (2 : ℝ) ^ (k - 1)) *
              Real.sqrt ((2 : ℝ) ^ n * (k : ℝ))
          = ((3 / Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ))) *
              Real.sqrt (1 - 1 / (2 : ℝ) ^ (k - 1)) := by ring
        _ ≤ ((3 / Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_le hnonneg
        _ = (3 / Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ n * (k : ℝ)) := mul_one _
    linarith
  · have hcube : ∀ m ≥ 2, m ^ 3 ≤ 4 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hstep : (m + 1) ^ 3 ≤ 4 * m ^ 3 := by
          have h1 : 2 * m ^ 2 ≤ m ^ 3 := by
            calc 2 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm
              _ = m ^ 3 := by ring
          have h2 : 3 * m + 1 ≤ 2 * m ^ 2 := by nlinarith
          linarith [show (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + (3 * m + 1) by ring]
        calc (m + 1) ^ 3 ≤ 4 * m ^ 3 := hstep
          _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
          _ = 4 ^ (m + 1) := by rw [pow_succ']
    have hn_up : ((k - 1 : ℕ) : ℝ) * (1 + Real.sqrt ((k - 1 : ℕ) : ℝ)) ^ 2 ≤ (2 : ℝ) ^ n := by
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hk1_ge1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ k - 1 by omega)
      have hsqrt_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      have h1 : 1 + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by linarith
      have h2 : ((k - 1 : ℕ) : ℝ) * (1 + Real.sqrt ((k - 1 : ℕ) : ℝ)) ^ 2 ≤ (k : ℝ) ^ 3 := by
        have hsq : (1 + Real.sqrt ((k - 1 : ℕ) : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [sq_nonneg (k : ℝ)]
      have h3 : (k : ℝ) ^ 3 ≤ (2 : ℝ) ^ (2 * k) := by
        have h4 : (k : ℝ) ^ 3 ≤ (4 : ℝ) ^ k := by exact_mod_cast hcube k hk
        rwa [show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num] at h4
      have h4 : (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hn
      linarith
    exact maxCrossSpernerSum_le_sub_sqrt hk hn_up

end SumUpperBound

end Papers.arxiv_2302_02516
