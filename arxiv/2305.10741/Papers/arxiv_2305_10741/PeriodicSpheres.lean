module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Gopal Benerjee, Adrish Banerjee,
   "Bounds on Size of Homopolymer Free Codes", arXiv:2305.10741 (v1),
   https://arxiv.org/abs/2305.10741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10741/README.md.
-/

public import Papers.arxiv_2305_10741.SphereSize

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Extremal Periodic Sphere Sizes and Radius-1 Ball Extrema

This module formalizes the second half of Section 3.2 (Propositions 3.2–3.3, radius-1 ball
extrema, and the `README.md#formalization-notes` §1–§2 counterexamples) of `arXiv:2305.10741v1`:
1. **Extremal periodic sequence sphere sizes**: Propositions 3.2 (`i+3 size`) and 3.3
   (`i+2 size`) for period-3 and period-2 HF sequences over arbitrary finite alphabets, together
   with the length-3 counterexample showing why `a 0 ≠ a 2` is required in Proposition 3.2.
2. **Radius-1 sphere and ball extrema**: general lower and upper bounds on `|(hfSphere a 1)|`
   and exact closed forms for `minHFBallSize n 1 α` and `maxHFBallSize n 1 α`.
3. **Radius-2 display counterexamples (`README.md#formalization-notes` §1)**: `literalV2GenExpr` and
   the three explicit
   DNA (`Fin 4`) counterexamples (`n = 2, 4, 5`) separating the printed formula `eq: V 2 gen` from
   the true radius-2 HF sphere cardinality proved in `SphereSize.lean`.

## Main declarations
* `card_hfSphere_one_period_three`, `card_hfSphere_two_period_three_int`,
  `card_hfSphere_two_period_three`, `counterexample_prop32_len_three`.
* `card_hfSphere_one_period_two`, `card_hfSphere_two_period_two_len_two`,
  `card_hfSphere_two_period_two_int`, `card_hfSphere_two_period_two`.
* `le_card_hfSphere_one`, `card_hfSphere_one_le`, `minHFBallSize_one`, `maxHFBallSize_one`.
* `literalV2GenExpr`, `erratum_V2Gen_len_two`, `erratum_V2Gen_len_four`, `erratum_V2Gen_len_five`.

## Source correspondence
* `Arxiv.tex` (`arXiv:2305.10741v1`):
  * Proposition `\label{i+3 size}` (lines 358–369): `card_hfSphere_one_period_three`,
    `card_hfSphere_two_of_len_two`, `card_hfSphere_two_period_three_int`,
    `card_hfSphere_two_period_three`.
  * Proposition `\label{i+2 size}` (lines 370–393): `card_hfSphere_one_of_len_one`,
    `card_hfSphere_one_period_two`, `card_hfSphere_two_period_two_len_two`,
    `card_hfSphere_two_period_two_int`, `card_hfSphere_two_period_two`.

## Formalization Notes
* **Lemma 3.5 (`\label{V 2 gen}`, Eq. `eq: V 2 gen`)**: counterexamples `erratum_V2Gen_len_two`,
  `erratum_V2Gen_len_four`, and `erratum_V2Gen_len_five`.
* **Proposition 3.2**: at `n = 3`, `a_i = a_{i+3}` is vacuous and the
  formulas require `a_1 ≠ a_3` (explicit in Table 2); formalized via `hn3 : ∀ h : n = 3, ...`
  and witnessed by `counterexample_prop32_len_three`.
-/

public section

namespace Papers.arxiv_2305_10741

open Finset

/-! ### Propositions 3.2 and 3.3: Period-3 and period-2 extremal sequences -/

section PeriodicSpheres

private lemma a_eq_of_val {n : ℕ} {α : Type*} (a : Fin n → α) {i j : Fin n} (h : i.1 = j.1) :
    a i = a j := congrArg a (Fin.ext h)

private lemma tau_two_eq_zero_of_period_three {n : ℕ} {α : Type*} [DecidableEq α] {a : Fin n → α}
    (ha : IsHFSeq a) (hper : ∀ i : ℕ, (hi : i + 3 < n) → a ⟨i, by omega⟩ = a ⟨i + 3, hi⟩)
    (hn3 : ∀ h : n = 3, a ⟨0, by omega⟩ ≠ a ⟨2, by omega⟩) {k : ℕ} (hk : k ∈ Finset.Ico 2 n) :
    tau a 2 k = 0 := by
  rw [Finset.mem_Ico] at hk; rw [tau_eq_ite a hk.1 (by omega)]
  have hne : a ⟨k - 2, by omega⟩ ≠ a ⟨k - 2 + 2, by omega⟩ := by
    by_cases hlt : k + 1 < n
    · rw [hper (k - 2) (by omega),
        a_eq_of_val a (i := ⟨k - 2 + 2, by omega⟩) (j := ⟨k, hk.2⟩) (by dsimp only; omega),
        a_eq_of_val a (i := ⟨k - 2 + 3, by omega⟩) (j := ⟨k + 1, hlt⟩) (by dsimp only; omega)]
      exact (ha.ne_succ (i := k) hlt).symm
    · rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn4
      · simpa [Fin.ext_iff, show k = 2 by omega] using hn3 rfl
      · rw [a_eq_of_val a (i := ⟨k - 2 + 2, by omega⟩) (j := ⟨k - 3 + 3, by omega⟩)
            (by dsimp only; omega), ← hper (k - 3) (by omega),
          a_eq_of_val a (i := ⟨k - 2, by omega⟩) (j := ⟨k - 3 + 1, by omega⟩)
            (by dsimp only; omega)]
        exact (ha.ne_succ (i := k - 3) (by omega)).symm
  simp [hne]

private lemma tau_two_eq_one_of_period_two {n : ℕ} {α : Type*} [DecidableEq α] {a : Fin n → α}
    (hper : ∀ i : ℕ, (hi : i + 2 < n) → a ⟨i, by omega⟩ = a ⟨i + 2, hi⟩)
    {k : ℕ} (hk : k ∈ Finset.Ico 2 n) : tau a 2 k = 1 := by
  rw [Finset.mem_Ico] at hk; rw [tau_eq_ite a hk.1 (by omega)]; simp [hper (k - 2) (by omega)]

private lemma sum_Ico_card_pair_int (n : ℕ) (hn : 3 ≤ n) :
    2 * ∑ i ∈ Finset.Ico 2 (n - 2), ∑ _j ∈ Finset.Ico (i + 2) n, (1 : ℤ) =
      ((n : ℤ) - 4) * ((n : ℤ) - 3) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hinner : ∀ i ∈ Finset.Ico 2 (m - 1),
        ∑ _j ∈ Finset.Ico (i + 2) (m + 1), (1 : ℤ) =
          (∑ _j ∈ Finset.Ico (i + 2) m, (1 : ℤ)) + 1 := fun i hi ↦
      Finset.sum_Ico_succ_top (by rw [Finset.mem_Ico] at hi; omega) (fun _ ↦ (1 : ℤ))
    rw [show m + 1 - 2 = m - 1 by omega, Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rcases eq_or_lt_of_le hm with rfl | hm4
    · simp
    · rw [show m - 1 = (m - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ m - 2)]
      simp only [Finset.Ico_eq_empty_of_le (show m ≤ (m - 2) + 2 by omega), Finset.sum_empty,
        show (m - 2) + 1 = m - 1 by omega]
      have hm_cast : ((m - 1 - 2 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
      push_cast [hm, show 3 ≤ m - 1 by omega, show 4 ≤ m by omega]; rw [hm_cast]; linarith

private lemma double_card_hfSphere_two_of_const {n : ℕ} (hn : 3 ≤ n) {α : Type*}
    [Fintype α] [DecidableEq α] {a : Fin n → α} (ha : IsHFSeq a) (t2 t3 : ℤ)
    (ht2 : ∀ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ) = t2)
    (ht3 : ∀ k ∈ Finset.Ico 2 (n - 1), (tau a 3 k : ℤ) = t3) :
    let q : ℤ := Fintype.card α
    2 * ((hfSphere a 2).card : ℤ) =
      ((n : ℤ) - 4) * ((n : ℤ) - 3) * (q - 3 + t2) ^ 2
        + 2 * (3 * (q - 2) ^ 2 + 2 + ((n : ℤ) - 3) * ((q - 2) * (q - 3) + 2)
          - 2 * ((n : ℤ) - 2) * t2 - ((n : ℤ) - 3) * t3
          + 2 * (q - 2) * ((n : ℤ) - 3) * (q - 3 + t2)) := by
  dsimp only; let q : ℤ := Fintype.card α
  have hsum2 : ∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ) = ((n : ℤ) - 2) * t2 := by
    rw [Finset.sum_congr rfl ht2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    push_cast [show 2 ≤ n by omega]; ring
  have hsum3 : ∑ k ∈ Finset.Ico 2 (n - 1), (tau a 3 k : ℤ) = ((n : ℤ) - 3) * t3 := by
    rw [Finset.sum_congr rfl ht3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    push_cast [hn, show n - 1 - 2 = n - 3 by omega]; ring
  have hsub : ∀ s : Finset ℕ, s ⊆ Finset.Ico 2 n →
      ∑ j ∈ s, ((q - 3) + (tau a 2 j : ℤ)) = (s.card : ℤ) * (q - 3 + t2) := fun s hs ↦ by
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [ht2 j (hs hj)]), Finset.sum_const, nsmul_eq_mul]
  have hs3 : ∑ j ∈ Finset.Ico 3 n, ((q - 3) + (tau a 2 j : ℤ)) = ((n : ℤ) - 3) * (q - 3 + t2) := by
    rw [hsub _ (Finset.Ico_subset_Ico_left (by omega)), Nat.card_Ico]; push_cast [hn]; ring
  have hs2 : ∑ i ∈ Finset.Ico 2 (n - 1), ((q - 3) + (tau a 2 i : ℤ)) =
      ((n : ℤ) - 3) * (q - 3 + t2) := by
    rw [hsub _ (Finset.Ico_subset_Ico_right (by omega)), Nat.card_Ico]
    push_cast [hn, show n - 1 - 2 = n - 3 by omega]; ring
  have hdouble :
      2 * ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) + (tau a 2 i : ℤ)) *
          ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + (tau a 2 j : ℤ))) =
        ((n : ℤ) - 4) * ((n : ℤ) - 3) * (q - 3 + t2) ^ 2 := by
    have hcongr :
        ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) + (tau a 2 i : ℤ)) *
            ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + (tau a 2 j : ℤ))) =
          (q - 3 + t2) ^ 2 * ∑ i ∈ Finset.Ico 2 (n - 2), ∑ _j ∈ Finset.Ico (i + 2) n, (1 : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [ht2 i (Finset.mem_Ico.mpr ⟨hi.1, by omega⟩),
        hsub _ (Finset.Ico_subset_Ico_left (by omega)), Finset.sum_const, nsmul_eq_mul]; ring
    rw [hcongr, show 2 * ((q - 3 + t2) ^ 2 *
        ∑ i ∈ Finset.Ico 2 (n - 2), ∑ _j ∈ Finset.Ico (i + 2) n, (1 : ℤ)) =
        (q - 3 + t2) ^ 2 * (2 * ∑ i ∈ Finset.Ico 2 (n - 2), ∑ _j ∈ Finset.Ico (i + 2) n, (1 : ℤ))
        by ring, sum_Ico_card_pair_int n hn]; ring
  have hmain := card_hfSphere_two_int hn ha; dsimp only at hmain
  rw [hsum2, hsum3, hs3, hs2] at hmain
  have h2 := congrArg (fun x : ℤ ↦ 2 * x) hmain
  rw [mul_add, hdouble] at h2; linarith

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For `1 ≤ n`, `4 ≤ Fintype.card α`, and any HF sequence `a : Fin n → α` satisfying
`a_i = a_{i+3}` for `i + 3 < n` (and `a 0 ≠ a 2` when `n = 3`),
`(hfSphere a 1).card = (Fintype.card α - 3) * n + 2`. -/
theorem card_hfSphere_one_period_three {n : ℕ} (hn : 1 ≤ n) (hq : 4 ≤ Fintype.card α)
    {a : Fin n → α} (ha : IsHFSeq a)
    (hper : ∀ i : ℕ, (hi : i + 3 < n) → a ⟨i, by omega⟩ = a ⟨i + 3, hi⟩)
    (hn3 : ∀ h : n = 3, a ⟨0, by omega⟩ ≠ a ⟨2, by omega⟩) :
    (hfSphere a 1).card = (Fintype.card α - 3) * n + 2 := by
  have hsum : ∑ i ∈ Finset.Ico 2 n, tau a 2 i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ tau_two_eq_zero_of_period_three ha hper hn3 hi
  rw [card_hfSphere_one hn (by omega) ha, hsum, add_zero]; ring

/-- For `3 ≤ n` and any HF sequence `a : Fin n → α` satisfying `a_i = a_{i+3}` for `i + 3 < n`
(and `a 0 ≠ a 2` when `n = 3`), gives the exact doubled integer identity for
`2 * ((hfSphere a 2).card : ℤ)`. -/
theorem card_hfSphere_two_period_three_int {n : ℕ} (hn : 3 ≤ n) {a : Fin n → α} (ha : IsHFSeq a)
    (hper : ∀ i : ℕ, (hi : i + 3 < n) → a ⟨i, by omega⟩ = a ⟨i + 3, hi⟩)
    (hn3 : ∀ h : n = 3, a ⟨0, by omega⟩ ≠ a ⟨2, by omega⟩) :
    let q : ℤ := Fintype.card α
    2 * ((hfSphere a 2).card : ℤ) =
      ((n : ℤ) - 4) * ((n : ℤ) - 3) * (q - 3) ^ 2
        + 2 * ((n : ℤ) * (3 * q ^ 2 - 15 * q + 19) - 6 * q ^ 2 + 33 * q - 43) := by
  have h := double_card_hfSphere_two_of_const hn ha 0 1
    (fun k hk ↦ by rw [tau_two_eq_zero_of_period_three ha hper hn3 hk, Nat.cast_zero])
    (fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [tau_eq_ite a hk.1 (by omega)]; simp [hper (k - 2) (by omega)])
  dsimp only at h ⊢; linarith

/-- For `3 ≤ n` and any HF sequence `a : Fin n → α` satisfying `a_i = a_{i+3}` for `i + 3 < n`
(and `a 0 ≠ a 2` when `n = 3`), gives the exact real-valued cardinality of `hfSphere a 2`. -/
theorem card_hfSphere_two_period_three {n : ℕ} (hn : 3 ≤ n) {a : Fin n → α} (ha : IsHFSeq a)
    (hper : ∀ i : ℕ, (hi : i + 3 < n) → a ⟨i, by omega⟩ = a ⟨i + 3, hi⟩)
    (hn3 : ∀ h : n = 3, a ⟨0, by omega⟩ ≠ a ⟨2, by omega⟩) :
    let q : ℝ := Fintype.card α
    ((hfSphere a 2).card : ℝ) =
      (1 / 2 : ℝ) * ((n : ℝ) - 4) * ((n : ℝ) - 3) * (q - 3) ^ 2
        + (n : ℝ) * (3 * q ^ 2 - 15 * q + 19) - 6 * q ^ 2 + 33 * q - 43 := by
  have hint := congrArg (Int.cast (R := ℝ)) (card_hfSphere_two_period_three_int hn ha hper hn3)
  push_cast at hint; linarith

/-- For `2 ≤ n` and any HF sequence `a : Fin n → α` satisfying `a_i = a_{i+2}` for `i + 2 < n`,
`(hfSphere a 1).card = n * (Fintype.card α - 2)`. -/
theorem card_hfSphere_one_period_two {n : ℕ} (hn : 2 ≤ n) {a : Fin n → α} (ha : IsHFSeq a)
    (hper : ∀ i : ℕ, (hi : i + 2 < n) → a ⟨i, by omega⟩ = a ⟨i + 2, hi⟩) :
    (hfSphere a 1).card = n * (Fintype.card α - 2) := by
  have hint := card_hfSphere_one_int (by omega : 1 ≤ n) ha
  have hsum : ∑ i ∈ Finset.Ico 2 n, (tau a 2 i : ℤ) = (n : ℤ) - 2 := by
    have hcongr : ∑ i ∈ Finset.Ico 2 n, (tau a 2 i : ℤ) = ∑ _i ∈ Finset.Ico 2 n, (1 : ℤ) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [tau_two_eq_one_of_period_two hper hi, Nat.cast_one]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast [hn]; ring
  rw [hsum] at hint
  have hmem : a ⟨1, by omega⟩ ∈ Finset.univ.erase (a ⟨0, by omega⟩) :=
    Finset.mem_erase.mpr ⟨(ha.ne_succ (by omega)).symm, Finset.mem_univ _⟩
  have hpos : 0 < (Finset.univ.erase (a ⟨0, by omega⟩)).card := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hpos
  zify [show 2 ≤ Fintype.card α by omega]; linarith

/-- For `3 ≤ Fintype.card α` and any length-2 HF sequence `a : Fin 2 → α`,
`(hfSphere a 2).card = Fintype.card α ^ 2 - 3 * Fintype.card α + 3`. -/
theorem card_hfSphere_two_period_two_len_two (hq : 3 ≤ Fintype.card α)
    (a : Fin 2 → α) (ha : IsHFSeq a) :
    (hfSphere a 2).card = Fintype.card α ^ 2 - 3 * Fintype.card α + 3 := by
  rw [card_hfSphere_two_of_len_two a ha]
  have hle : 3 * Fintype.card α ≤ Fintype.card α ^ 2 := by nlinarith
  zify [hq, hle, show 1 ≤ Fintype.card α by omega, show 2 ≤ Fintype.card α by omega]; ring

/-- For `3 ≤ n` and any HF sequence `a : Fin n → α` satisfying `a_i = a_{i+2}` for `i + 2 < n`,
gives the exact doubled integer identity for `2 * ((hfSphere a 2).card : ℤ)`. -/
theorem card_hfSphere_two_period_two_int {n : ℕ} (hn : 3 ≤ n) {a : Fin n → α} (ha : IsHFSeq a)
    (hper : ∀ i : ℕ, (hi : i + 2 < n) → a ⟨i, by omega⟩ = a ⟨i + 2, hi⟩) :
    let q : ℤ := Fintype.card α
    2 * ((hfSphere a 2).card : ℤ) =
      ((n : ℤ) - 4) * ((n : ℤ) - 3) * (q - 2) ^ 2
        + 2 * ((n : ℤ) * (3 * q ^ 2 - 13 * q + 14) - 6 * q ^ 2 + 27 * q - 30) := by
  have h := double_card_hfSphere_two_of_const hn ha 1 0
    (fun k hk ↦ by rw [tau_two_eq_one_of_period_two hper hk, Nat.cast_one])
    (fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [tau_eq_ite a hk.1 (by omega)]
      have hne : a ⟨k - 2, by omega⟩ ≠ a ⟨k - 2 + 3, by omega⟩ := by
        rw [hper (k - 2) (by omega),
          a_eq_of_val a (i := ⟨k - 2 + 2, by omega⟩) (j := ⟨k, by omega⟩) (by dsimp only; omega),
          a_eq_of_val a (i := ⟨k - 2 + 3, by omega⟩) (j := ⟨k + 1, by omega⟩)
            (by dsimp only; omega)]
        exact ha.ne_succ (i := k) (by omega)
      simp [hne])
  dsimp only at h ⊢; linarith

/-- For `3 ≤ n` and any HF sequence `a : Fin n → α` satisfying `a_i = a_{i+2}` for `i + 2 < n`,
gives the exact real-valued cardinality of `hfSphere a 2`. -/
theorem card_hfSphere_two_period_two {n : ℕ} (hn : 3 ≤ n) {a : Fin n → α} (ha : IsHFSeq a)
    (hper : ∀ i : ℕ, (hi : i + 2 < n) → a ⟨i, by omega⟩ = a ⟨i + 2, hi⟩) :
    let q : ℝ := Fintype.card α
    ((hfSphere a 2).card : ℝ) =
      (1 / 2 : ℝ) * ((n : ℝ) - 4) * ((n : ℝ) - 3) * (q - 2) ^ 2
        + (n : ℝ) * (3 * q ^ 2 - 13 * q + 14) - 6 * q ^ 2 + 27 * q - 30 := by
  have hint := congrArg (Int.cast (R := ℝ)) (card_hfSphere_two_period_two_int hn ha hper)
  push_cast at hint; linarith

end PeriodicSpheres

/-! ### Radius-1 extremal sphere and closed ball sizes -/

section RadiusOneExtrema

/-- General lower bound on radius-1 HF sphere size from `card_hfSphere_one`: for `1 ≤ n` and
`3 ≤ Fintype.card α`, `2 + n * (q - 3) ≤ |H_1(a)|`. -/
theorem le_card_hfSphere_one {n : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 3 ≤ Fintype.card α) {a : Fin n → α} (ha : IsHFSeq a) :
    2 + n * (Fintype.card α - 3) ≤ (hfSphere a 1).card := by
  rw [card_hfSphere_one hn hq ha]; exact Nat.le_add_right _ _

/-- General upper bound on radius-1 HF sphere size from `card_hfSphere_one`: for `2 ≤ n` and
`3 ≤ Fintype.card α`, `|H_1(a)| ≤ n * (q - 2)`. -/
theorem card_hfSphere_one_le {n : ℕ} (hn : 2 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 3 ≤ Fintype.card α) {a : Fin n → α} (ha : IsHFSeq a) :
    (hfSphere a 1).card ≤ n * (Fintype.card α - 2) := by
  have htau : ∑ i ∈ Finset.Ico 2 n, tau a 2 i ≤ n - 2 := by
    calc ∑ i ∈ Finset.Ico 2 n, tau a 2 i
      _ ≤ ∑ _i ∈ Finset.Ico 2 n, 1 := Finset.sum_le_sum fun i _ ↦ tau_le_one a 2 i
      _ = n - 2 := by simp
  have h := card_hfSphere_one (by omega : 1 ≤ n) hq ha
  have hq_le : 2 + n * (Fintype.card α - 3) + (n - 2) = n * (Fintype.card α - 2) := by
    zify [hq, show 2 ≤ Fintype.card α by omega, hn]; ring
  omega

private lemma hfBallCard_one_eq_succ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} (ha : IsHFSeq a) :
    hfBallCard a 1 = 1 + (hfSphere a 1).card := by
  rw [hfBallCard_eq_sum_card_hfSphere, Finset.sum_range_succ, Finset.sum_range_one,
    hfSphere_zero_of_isHFSeq ha, Finset.card_singleton]

/-- Exact minimum radius-1 closed HF ball size for `1 ≤ n` and `3 ≤ Fintype.card α`
(in particular for `2 ≤ n` and `4 ≤ Fintype.card α`). -/
theorem minHFBallSize_one {n : ℕ} (hn : 1 ≤ n) (α : Type*) [Fintype α] [DecidableEq α]
    (hq : 3 ≤ Fintype.card α) :
    minHFBallSize n 1 α = 1 + (Fintype.card α - 3) * n + 2 := by
  let e := Fintype.equivFin α
  let aMin : Fin n → α := fun i ↦ e.symm ⟨i.1 % 3, by omega⟩
  have hMinHF : IsHFSeq aMin := by
    rw [isHFSeq_iff]; intro i hi heq
    have hval := congrArg Fin.val (e.symm.injective heq); dsimp only at hval; omega
  have hper : ∀ i : ℕ, (hi : i + 3 < n) → aMin ⟨i, by omega⟩ = aMin ⟨i + 3, hi⟩ := fun i hi ↦ by
    simp [aMin, Nat.add_mod_right]
  have hn3 : ∀ h : n = 3, aMin ⟨0, by omega⟩ ≠ aMin ⟨2, by omega⟩ := fun hn_eq heq ↦ by
    have hq' := hq; subst hn_eq
    have hval := congrArg Fin.val (e.symm.injective heq); dsimp only at hval; omega
  have haMin_card : hfBallCard aMin 1 = 1 + (Fintype.card α - 3) * n + 2 := by
    have hsum : ∑ i ∈ Finset.Ico 2 n, tau aMin 2 i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ tau_two_eq_zero_of_period_three hMinHF hper hn3 hi
    rw [hfBallCard_one_eq_succ hMinHF, card_hfSphere_one hn hq hMinHF, hsum, add_zero]; ring
  have hne : (hfWords n α).Nonempty := ⟨aMin, mem_hfWords.mpr hMinHF⟩
  refine le_antisymm ?_ ?_
  · rw [← haMin_card]; exact minHFBallSize_le (mem_hfWords.mpr hMinHF) 1
  · obtain ⟨a, ha, heq⟩ := exists_mem_hfWords_hfBallCard_eq_minHFBallSize hne 1
    rw [← heq, hfBallCard_one_eq_succ (mem_hfWords.mp ha)]
    have hle := le_card_hfSphere_one hn hq (mem_hfWords.mp ha); nlinarith

/-- Exact maximum radius-1 closed HF ball size for `2 ≤ n` and `3 ≤ Fintype.card α`. -/
theorem maxHFBallSize_one {n : ℕ} (hn : 2 ≤ n) (α : Type*) [Fintype α] [DecidableEq α]
    (hq : 3 ≤ Fintype.card α) :
    maxHFBallSize n 1 α = 1 + n * (Fintype.card α - 2) := by
  let e := Fintype.equivFin α
  let aMax : Fin n → α := fun i ↦ e.symm ⟨i.1 % 2, by omega⟩
  have hMaxHF : IsHFSeq aMax := by
    rw [isHFSeq_iff]; intro i hi heq
    have hval := congrArg Fin.val (e.symm.injective heq); dsimp only at hval; omega
  have hper : ∀ i : ℕ, (hi : i + 2 < n) → aMax ⟨i, by omega⟩ = aMax ⟨i + 2, hi⟩ := fun i hi ↦ by
    simp [aMax, Nat.add_mod_right]
  have haMax_card : hfBallCard aMax 1 = 1 + n * (Fintype.card α - 2) := by
    rw [hfBallCard_one_eq_succ hMaxHF, card_hfSphere_one_period_two hn hMaxHF hper]
  have hne : (hfWords n α).Nonempty := ⟨aMax, mem_hfWords.mpr hMaxHF⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, heq⟩ := exists_mem_hfWords_hfBallCard_eq_maxHFBallSize hne 1
    rw [← heq, hfBallCard_one_eq_succ (mem_hfWords.mp ha)]
    have hle := card_hfSphere_one_le hn hq (mem_hfWords.mp ha); omega
  · rw [← haMax_card]; exact le_maxHFBallSize (mem_hfWords.mpr hMaxHF) 1

end RadiusOneExtrema

/-! ### Counterexamples to unedited radius-2 display and length-3 boundary condition -/

section ErrataAndExamples

/-- Algebraic expression over `ℤ` evaluating the unedited radius-2 display formula (prior to
restricting to `3 ≤ n`, splitting the penultimate index range, and changing `- tau a 2 i` to
`+ tau a 2 i`). -/
def literalV2GenExpr {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (a : Fin n → α) : ℤ :=
  let q : ℤ := Fintype.card α
  3 * (q - 2) ^ 2 + 2 + ((n : ℤ) - 3) * ((q - 2) * (q - 3) + 2)
    - 2 * ∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ)
    - ∑ k ∈ Finset.Ico 2 (n - 1), (tau a 3 k : ℤ)
    + 2 * (q - 2) * ∑ j ∈ Finset.Ico 3 n, ((q - 3) + (tau a 2 j : ℤ))
    + ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) - (tau a 2 i : ℤ)) *
        ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + (tau a 2 j : ℤ)))

/-- Definitional expansion of `literalV2GenExpr`. -/
theorem literalV2GenExpr_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (a : Fin n → α) :
  literalV2GenExpr a =
    let q : ℤ := Fintype.card α
    3 * (q - 2) ^ 2 + 2 + ((n : ℤ) - 3) * ((q - 2) * (q - 3) + 2)
      - 2 * ∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ)
      - ∑ k ∈ Finset.Ico 2 (n - 1), (tau a 3 k : ℤ)
      + 2 * (q - 2) * ∑ j ∈ Finset.Ico 3 n, ((q - 3) + (tau a 2 j : ℤ))
      + ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) - (tau a 2 i : ℤ)) *
          ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + (tau a 2 j : ℤ))) := by rfl

/-- At length `2` over `Fin 4`, `a = ![0, 1]` satisfies `(hfSphere a 2).card = 7` whereas
`literalV2GenExpr a = 10`. -/
theorem erratum_V2Gen_len_two :
    let a : Fin 2 → Fin 4 := ![0, 1]
    IsHFSeq a ∧ (hfSphere a 2).card = 7 ∧ literalV2GenExpr a = 10 ∧
      ((hfSphere a 2).card : ℤ) ≠ literalV2GenExpr a := by
  let a : Fin 2 → Fin 4 := ![0, 1]
  have ha : IsHFSeq a := by rw [isHFSeq_iff]; decide
  have hs : (hfSphere a 2).card = 7 := by rw [card_hfSphere_two_of_len_two a ha]; simp
  have hlit : literalV2GenExpr a = 10 := by rw [literalV2GenExpr_def]; simp
  exact ⟨ha, hs, hlit, by rw [hs, hlit]; decide⟩

/-- At length `4` over `Fin 4`, `a = ![0, 1, 0, 2]` satisfies `(hfSphere a 2).card = 22` whereas
`literalV2GenExpr a = 20`. -/
theorem erratum_V2Gen_len_four :
    let a : Fin 4 → Fin 4 := ![0, 1, 0, 2]
    IsHFSeq a ∧ (hfSphere a 2).card = 22 ∧ literalV2GenExpr a = 20 ∧
      ((hfSphere a 2).card : ℤ) ≠ literalV2GenExpr a := by
  let a : Fin 4 → Fin 4 := ![0, 1, 0, 2]
  have ha : IsHFSeq a := by rw [isHFSeq_iff]; decide
  have ht22 : tau a 2 2 = 1 := by rw [tau_def]; decide
  have ht23 : tau a 2 3 = 0 := by rw [tau_def]; decide
  have ht32 : tau a 3 2 = 0 := by rw [tau_def]; decide
  have hs_int : ((hfSphere a 2).card : ℤ) = 22 := by
    rw [card_hfSphere_two_int (by omega) ha]; simp [Finset.sum_Ico_succ_top, ht22, ht23, ht32]
  have hlit : literalV2GenExpr a = 20 := by
    rw [literalV2GenExpr_def]; simp [Finset.sum_Ico_succ_top, ht22, ht23, ht32]
  exact ⟨ha, by exact_mod_cast hs_int, hlit, by rw [hs_int, hlit]; decide⟩

/-- At length `5` over `Fin 4`, `a = ![0, 1, 0, 2, 3]` satisfies `(hfSphere a 2).card = 32` whereas
`literalV2GenExpr a = 28`. -/
theorem erratum_V2Gen_len_five :
    let a : Fin 5 → Fin 4 := ![0, 1, 0, 2, 3]
    IsHFSeq a ∧ (hfSphere a 2).card = 32 ∧ literalV2GenExpr a = 28 ∧
      ((hfSphere a 2).card : ℤ) ≠ literalV2GenExpr a := by
  let a : Fin 5 → Fin 4 := ![0, 1, 0, 2, 3]
  have ha : IsHFSeq a := by rw [isHFSeq_iff]; decide
  have ht22 : tau a 2 2 = 1 := by rw [tau_def]; decide
  have ht23 : tau a 2 3 = 0 := by rw [tau_def]; decide
  have ht24 : tau a 2 4 = 0 := by rw [tau_def]; decide
  have ht32 : tau a 3 2 = 0 := by rw [tau_def]; decide
  have ht33 : tau a 3 3 = 0 := by rw [tau_def]; decide
  have hs_int : ((hfSphere a 2).card : ℤ) = 32 := by
    rw [card_hfSphere_two_int (by omega) ha]
    simp [Finset.sum_Ico_succ_top, ht22, ht23, ht24, ht32, ht33]
  have hlit : literalV2GenExpr a = 28 := by
    rw [literalV2GenExpr_def]; simp [Finset.sum_Ico_succ_top, ht22, ht23, ht24, ht32, ht33]
  exact ⟨ha, by exact_mod_cast hs_int, hlit, by rw [hs_int, hlit]; decide⟩

/-- At length `3` over `Fin 4`, `a = ![0, 1, 0]` satisfies `IsHFSeq a` and vacuous period-3
periodicity `∀ i, i + 3 < 3 → a i = a (i + 3)`, while `(hfSphere a 1).card = 6 ≠ 5` and
`(hfSphere a 2).card = 12 ≠ 14` because `a 0 = a 2`. -/
theorem counterexample_prop32_len_three :
    let a : Fin 3 → Fin 4 := ![0, 1, 0]
    IsHFSeq a ∧ (∀ i : ℕ, (hi : i + 3 < 3) → a ⟨i, by omega⟩ = a ⟨i + 3, hi⟩) ∧
      (hfSphere a 1).card ≠ (Fintype.card (Fin 4) - 3) * 3 + 2 ∧
      ((hfSphere a 2).card : ℤ) ≠ 14 := by
  let a : Fin 3 → Fin 4 := ![0, 1, 0]
  have ha : IsHFSeq a := by rw [isHFSeq_iff]; decide
  have hper : ∀ i : ℕ, (hi : i + 3 < 3) → a ⟨i, by omega⟩ = a ⟨i + 3, hi⟩ := fun i hi ↦ by omega
  have ht22 : tau a 2 2 = 1 := by rw [tau_def]; decide
  have hs1 : (hfSphere a 1).card = 6 := by
    rw [card_hfSphere_one (by omega) (by decide) ha]; simp [ht22]
  have hs2 : ((hfSphere a 2).card : ℤ) = 12 := by
    rw [card_hfSphere_two_int (by omega) ha]; simp [ht22]
  exact ⟨ha, hper, by rw [hs1]; decide, by rw [hs2]; decide⟩

end ErrataAndExamples

end Papers.arxiv_2305_10741
