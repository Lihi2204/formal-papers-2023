module

/- Source paper attribution (adapted work):
   Adapted from: Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen,
   "On Lamperti transformation and characterisations of discrete random fields",
   arXiv:2301.01639 (v1), https://arxiv.org/abs/2301.01639v1.
   Copyright (c) 2023 Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2301_01639.Operators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Parity Binomial Sums, Nested Simplex Finsets, and Strip Reconstruction

This module develops the strip-vanishing difference-inversion operator and uniqueness theory for
$\mathbb{Z}^N$-indexed random fields (`(Fin N → ℤ) → Ω → ℝ`):

* Even/odd binomial sum identities (`sum_choose_even_of_odd`, `sum_choose_odd_of_odd`,
  `sum_choose_even_of_even`, `sum_choose_odd_of_even`).
* Recursive nested summation index sets `posNestedFinset` and `negNestedFinset`.
* Piecewise strip-vanishing difference inverse `stripReconstruct`, self-similar noise operator
  `selfSimilarNoise`, and strip-induction uniqueness for fields with prescribed `squareIncrement`.

## Main declarations

* `Papers.arxiv_2301_01639.sum_choose_even_of_odd`,
  `Papers.arxiv_2301_01639.sum_choose_odd_of_odd`,
  `Papers.arxiv_2301_01639.sum_choose_even_of_even`,
  `Papers.arxiv_2301_01639.sum_choose_odd_of_even`
* `Papers.arxiv_2301_01639.posNestedFinset`, `Papers.arxiv_2301_01639.negNestedFinset`,
  `Papers.arxiv_2301_01639.mem_posNestedFinset_iff`,
  `Papers.arxiv_2301_01639.mem_posNestedFinset_one_iff`,
  `Papers.arxiv_2301_01639.mem_negNestedFinset_iff`,
  `Papers.arxiv_2301_01639.mem_negNestedFinset_zero_iff`,
  `Papers.arxiv_2301_01639.negNestedFinset_zero_nonempty_iff`
* `Papers.arxiv_2301_01639.stripReconstruct`, `Papers.arxiv_2301_01639.selfSimilarNoise`,
  `Papers.arxiv_2301_01639.selfSimilarNoise_two`,
  `Papers.arxiv_2301_01639.stripReconstruct_eq_zero_of_sum_mem_Icc`,
  `Papers.arxiv_2301_01639.selfSimilarNoise_eq_zero_of_sum_mem_Icc`,
  `Papers.arxiv_2301_01639.squareIncrement_stripReconstruct`,
  `Papers.arxiv_2301_01639.squareIncrement_selfSimilarNoise`,
  `Papers.arxiv_2301_01639.eq_of_squareIncrement_eq_of_zero_on_strip_eval`,
  `Papers.arxiv_2301_01639.eq_of_squareIncrement_eq_of_zero_on_strip`

## Source correspondence

* `discretefields-arxiv.tex` (`arXiv:2301.01639v1`):
  * `\label{lemma:auxiliary}`,
    `\label{lemma:guniqueness}` (binomial parity sums, nested simplex index sets, strip
    reconstruction of $G_t$, vanishing on $\sum_{l=1}^N t_l \in \{-N+1, \dots, 0\}$, exact
    difference inversion $\Delta_t G = e^{-\langle t, \Theta \rangle} \Delta_t Y$, and uniqueness):
    `Papers.arxiv_2301_01639.sum_choose_even_of_odd`,
    `Papers.arxiv_2301_01639.sum_choose_odd_of_odd`,
    `Papers.arxiv_2301_01639.sum_choose_even_of_even`,
    `Papers.arxiv_2301_01639.sum_choose_odd_of_even`,
    `Papers.arxiv_2301_01639.posNestedFinset`, `Papers.arxiv_2301_01639.negNestedFinset`,
    `Papers.arxiv_2301_01639.mem_posNestedFinset_one_iff`,
    `Papers.arxiv_2301_01639.mem_negNestedFinset_zero_iff`,
    `Papers.arxiv_2301_01639.negNestedFinset_zero_nonempty_iff`,
    `Papers.arxiv_2301_01639.stripReconstruct`, `Papers.arxiv_2301_01639.selfSimilarNoise`,
    `Papers.arxiv_2301_01639.selfSimilarNoise_two`,
    `Papers.arxiv_2301_01639.stripReconstruct_eq_zero_of_sum_mem_Icc`,
    `Papers.arxiv_2301_01639.selfSimilarNoise_eq_zero_of_sum_mem_Icc`,
    `Papers.arxiv_2301_01639.squareIncrement_stripReconstruct`,
    `Papers.arxiv_2301_01639.squareIncrement_selfSimilarNoise`,
    `Papers.arxiv_2301_01639.eq_of_squareIncrement_eq_of_zero_on_strip_eval`,
    `Papers.arxiv_2301_01639.eq_of_squareIncrement_eq_of_zero_on_strip`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01639

open Finset Filter Matrix

private lemma sum_choose_parity_split {M ke ko : ℕ} (hM : 1 ≤ M)
    (hunion : (Finset.Icc 0 ke).image (2 * ·) ∪ (Finset.Icc 0 ko).image (fun m ↦ 2 * m + 1) =
      Finset.range (M + 1)) :
    (∑ m ∈ Finset.Icc 0 ke, M.choose (2 * m) = 2 ^ (M - 1)) ∧
      (∑ m ∈ Finset.Icc 0 ko, M.choose (2 * m + 1) = 2 ^ (M - 1)) := by
  let E : Finset ℕ := (Finset.Icc 0 ke).image (2 * ·)
  let O : Finset ℕ := (Finset.Icc 0 ko).image (fun m ↦ 2 * m + 1)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro x hxE hxO
    rcases Finset.mem_image.mp hxE with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hxO with ⟨b, _, hab⟩
    omega
  have htot : (∑ x ∈ E, M.choose x) + ∑ x ∈ O, M.choose x = 2 ^ M := by
    rw [← Finset.sum_union hdisj, hunion, Nat.sum_range_choose]
  have halt : ((∑ x ∈ E, M.choose x : ℕ) : ℤ) = ((∑ x ∈ O, M.choose x : ℕ) : ℤ) := by
    have h0 := Int.alternating_sum_range_choose_of_ne (Nat.one_le_iff_ne_zero.mp hM)
    rw [← hunion, Finset.sum_union hdisj] at h0
    have hE : ∑ x ∈ E, (-1 : ℤ) ^ x * (M.choose x : ℤ) = ((∑ x ∈ E, M.choose x : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      simp [pow_mul]
    have hO : ∑ x ∈ O, (-1 : ℤ) ^ x * (M.choose x : ℤ) = -((∑ x ∈ O, M.choose x : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      simp [pow_add, pow_mul]
    linarith
  have hEO : ∑ x ∈ E, M.choose x = ∑ x ∈ O, M.choose x := Nat.cast_injective halt
  have hE_eq : ∑ x ∈ E, M.choose x = ∑ m ∈ Finset.Icc 0 ke, M.choose (2 * m) :=
    Finset.sum_image fun a _ b _ h ↦ by omega
  have hO_eq : ∑ x ∈ O, M.choose x = ∑ m ∈ Finset.Icc 0 ko, M.choose (2 * m + 1) :=
    Finset.sum_image fun a _ b _ h ↦ by omega
  have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ']
  rw [← hE_eq, ← hO_eq]
  omega

private lemma parity_union {M ke ko : ℕ} (hke : 2 * ke ≤ M ∧ M ≤ 2 * ke + 1)
    (hko : 2 * ko + 1 ≤ M ∧ M ≤ 2 * ko + 2) :
    (Finset.Icc 0 ke).image (2 * ·) ∪
        (Finset.Icc 0 ko).image (fun m ↦ 2 * m + 1) =
      Finset.range (M + 1) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, zero_le, true_and,
    Finset.mem_range]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
  · intro hx
    rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨m, by omega, by ring⟩
    · exact Or.inr ⟨m, by omega, rfl⟩

/-- For odd $M \ge 1$, the sum of even-indexed binomial coefficients $\sum_{m=0}^{(M-1)/2}
\binom{M}{2m}$ equals $2^{M-1}$. -/
theorem sum_choose_even_of_odd {M : ℕ} (hM : 1 ≤ M) (hOdd : Odd M) :
    ∑ m ∈ Finset.Icc 0 ((M - 1) / 2), M.choose (2 * m) = 2 ^ (M - 1) := by
  rcases hOdd with ⟨k, hk⟩
  exact (sum_choose_parity_split hM
    (parity_union (ke := (M - 1) / 2) (ko := (M - 1) / 2)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)).1

/-- For odd $M \ge 1$, the sum of odd-indexed binomial coefficients $\sum_{m=0}^{(M-1)/2}
\binom{M}{2m+1}$ equals $2^{M-1}$. -/
theorem sum_choose_odd_of_odd {M : ℕ} (hM : 1 ≤ M) (hOdd : Odd M) :
    ∑ m ∈ Finset.Icc 0 ((M - 1) / 2), M.choose (2 * m + 1) = 2 ^ (M - 1) := by
  rcases hOdd with ⟨k, hk⟩
  exact (sum_choose_parity_split hM
    (parity_union (ke := (M - 1) / 2) (ko := (M - 1) / 2)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)).2

/-- For even $M \ge 2$, the sum of even-indexed binomial coefficients $\sum_{m=0}^{M/2}
\binom{M}{2m}$ equals $2^{M-1}$. -/
theorem sum_choose_even_of_even {M : ℕ} (hM : 2 ≤ M) (hEven : Even M) :
    ∑ m ∈ Finset.Icc 0 (M / 2), M.choose (2 * m) = 2 ^ (M - 1) := by
  rcases hEven with ⟨k, hk⟩
  exact (sum_choose_parity_split (by omega)
    (parity_union (ke := M / 2) (ko := M / 2 - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)).1

/-- For even $M \ge 2$, the sum of odd-indexed binomial coefficients $\sum_{m=0}^{M/2 - 1}
\binom{M}{2m+1}$ equals $2^{M-1}$. -/
theorem sum_choose_odd_of_even {M : ℕ} (hM : 2 ≤ M) (hEven : Even M) :
    ∑ m ∈ Finset.Icc 0 (M / 2 - 1), M.choose (2 * m + 1) = 2 ^ (M - 1) := by
  rcases hEven with ⟨k, hk⟩
  exact (sum_choose_parity_split (by omega)
    (parity_union (ke := M / 2) (ko := M / 2 - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)).2

/-- Recursive nested summation index finset for the positive half-space $\sum_l t_l \ge c$:
iterated intervals $k_1 \in [c - \sum_{l \ge 2} t_l, t_1], \dots,
k_N \in [c - \sum_{l < N} k_l, t_N]$. -/
def posNestedFinset : {N : ℕ} → (Fin N → ℤ) → ℤ → Finset (Fin N → ℤ)
  | 0, _, _ => { ![] }
  | N + 1, t, c =>
    (Finset.Icc (c - ∑ l : Fin N, t l.succ) (t 0)).biUnion fun k₁ ↦
      (posNestedFinset (Fin.tail t) (c - k₁)).map
        ⟨Fin.cons k₁, Fin.cons_right_injective (α := fun _ ↦ ℤ) k₁⟩

/-- Recursive nested summation index finset for the negative half-space $\sum_l t_l \le c$:
iterated intervals $k_1 \in [t_1 + 1, c - \sum_{l \ge 2} t_l - N + 1], \dots,
k_N \in [t_N + 1, c - \sum_{l < N} k_l]$. -/
def negNestedFinset : {N : ℕ} → (Fin N → ℤ) → ℤ → Finset (Fin N → ℤ)
  | 0, _, _ => { ![] }
  | N + 1, t, c =>
    (Finset.Icc (t 0 + 1) (c - (∑ l : Fin N, t l.succ) - (N : ℤ))).biUnion fun k₁ ↦
      (negNestedFinset (Fin.tail t) (c - k₁)).map
        ⟨Fin.cons k₁, Fin.cons_right_injective (α := fun _ ↦ ℤ) k₁⟩

/-- For dimension $N \ge 1$ and any threshold $c \in \mathbb{Z}$, `posNestedFinset t c` consists
precisely of the integer lattice points $j \in \mathbb{Z}^N$ satisfying $j_l \le t_l$ for all $l$
and $\sum_l j_l \ge c$. -/
theorem mem_posNestedFinset_iff {N : ℕ} (hN : 1 ≤ N) (t : Fin N → ℤ) (c : ℤ)
    {j : Fin N → ℤ} :
    j ∈ posNestedFinset t c ↔ (∀ l, j l ≤ t l) ∧ c ≤ ∑ l, j l := by
  induction N generalizing c with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      simp only [posNestedFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.univ_eq_empty,
        Finset.sum_empty, sub_zero, Finset.mem_map, Finset.mem_singleton,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨k₁, ⟨hck, hkt⟩, u, -, rfl⟩
        refine ⟨fun l ↦ ?_, ?_⟩
        · rw [Fin.eq_zero l, Fin.cons_zero]; exact hkt
        · rw [Fin.sum_univ_one, Fin.cons_zero]; exact hck
      · rintro ⟨hle, hc⟩
        rw [Fin.sum_univ_one] at hc
        refine ⟨j 0, ⟨hc, hle 0⟩, ![], rfl, ?_⟩
        ext l; rw [Fin.eq_zero l, Fin.cons_zero]
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      rw [posNestedFinset]
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨k₁, ⟨_, hkt⟩, j', hj', rfl⟩
        rw [ih hm (Fin.tail t) (c - k₁)] at hj'
        refine ⟨fun l ↦ ?_, ?_⟩
        · refine Fin.cases hkt (fun l' ↦ ?_) l
          simpa [Fin.tail] using hj'.1 l'
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          have htail : ∑ l : Fin (m + 1), Fin.cons (α := fun _ ↦ ℤ) k₁ j' l.succ = ∑ l, j' l := by
            simp
          linarith [hj'.2]
      · rintro ⟨hle, hc⟩
        refine ⟨j 0, ⟨?_, hle 0⟩, Fin.tail j, ?_, Fin.cons_self_tail j⟩
        · have hsum_le : ∑ l : Fin (m + 1), j l.succ ≤ ∑ l : Fin (m + 1), t l.succ :=
            Finset.sum_le_sum fun l _ ↦ hle l.succ
          rw [Fin.sum_univ_succ] at hc
          linarith
        · rw [ih hm (Fin.tail t) (c - j 0)]
          refine ⟨fun l ↦ hle l.succ, ?_⟩
          rw [Fin.sum_univ_succ] at hc
          simpa [Fin.tail] using sub_le_iff_le_add'.mpr hc

/-- Characterization of `posNestedFinset t 1` when $\sum_l t_l \ge 1$: $j \in
\mathrm{posNestedFinset}\,t\,1$ if and only if $j_l \le t_l$ for all $l$ and $\sum_l j_l \ge 1$. -/
theorem mem_posNestedFinset_one_iff {N : ℕ} {t j : Fin N → ℤ} (ht : 1 ≤ ∑ l, t l) :
    j ∈ posNestedFinset t 1 ↔ (∀ l, j l ≤ t l) ∧ 1 ≤ ∑ l, j l := by
  cases N with
  | zero => simp at ht
  | succ m => exact mem_posNestedFinset_iff (Nat.succ_pos m) t 1

/-- For dimension $N \ge 1$ and any threshold $c \in \mathbb{Z}$, `negNestedFinset t c` consists
precisely of the integer lattice points $j \in \mathbb{Z}^N$ satisfying $t_l + 1 \le j_l$ for all
$l$ and $\sum_l j_l \le c$. -/
theorem mem_negNestedFinset_iff {N : ℕ} (hN : 1 ≤ N) (t : Fin N → ℤ) (c : ℤ)
    {j : Fin N → ℤ} :
    j ∈ negNestedFinset t c ↔ (∀ l, t l + 1 ≤ j l) ∧ ∑ l, j l ≤ c := by
  induction N generalizing c with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      simp only [negNestedFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.univ_eq_empty,
        Finset.sum_empty, sub_zero, Nat.cast_zero, Finset.mem_map, Finset.mem_singleton,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨k₁, ⟨htk, hkc⟩, u, -, rfl⟩
        refine ⟨fun l ↦ ?_, ?_⟩
        · rw [Fin.eq_zero l, Fin.cons_zero]; exact htk
        · rw [Fin.sum_univ_one, Fin.cons_zero]; exact hkc
      · rintro ⟨hle, hc⟩
        rw [Fin.sum_univ_one] at hc
        refine ⟨j 0, ⟨hle 0, hc⟩, ![], rfl, ?_⟩
        ext l; rw [Fin.eq_zero l, Fin.cons_zero]
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      rw [negNestedFinset]
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨k₁, ⟨htk, _⟩, j', hj', rfl⟩
        rw [ih hm (Fin.tail t) (c - k₁)] at hj'
        refine ⟨fun l ↦ ?_, ?_⟩
        · refine Fin.cases htk (fun l' ↦ ?_) l
          simpa [Fin.tail] using hj'.1 l'
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          have htail : ∑ l : Fin (m + 1), Fin.cons (α := fun _ ↦ ℤ) k₁ j' l.succ = ∑ l, j' l := by
            simp
          linarith [hj'.2]
      · rintro ⟨hle, hc⟩
        refine ⟨j 0, ⟨hle 0, ?_⟩, Fin.tail j, ?_, Fin.cons_self_tail j⟩
        · have hsum_le : (∑ l : Fin (m + 1), t l.succ) + ((m + 1 : ℕ) : ℤ) ≤
              ∑ l : Fin (m + 1), j l.succ := by
            calc (∑ l : Fin (m + 1), t l.succ) + ((m + 1 : ℕ) : ℤ)
                = ∑ l : Fin (m + 1), (t l.succ + 1) := by simp [Finset.sum_add_distrib]
              _ ≤ ∑ l : Fin (m + 1), j l.succ := Finset.sum_le_sum fun l _ ↦ hle l.succ
          rw [Fin.sum_univ_succ] at hc
          linarith
        · rw [ih hm (Fin.tail t) (c - j 0)]
          refine ⟨fun l ↦ hle l.succ, ?_⟩
          rw [Fin.sum_univ_succ] at hc
          simpa [Fin.tail] using le_sub_iff_add_le'.mpr hc

/-- Characterization of `negNestedFinset t 0` in all dimensions $N \in \mathbb{N}$:
$j \in \mathrm{negNestedFinset}\,t\,0$ if and only if $t_l + 1 \le j_l$ for all $l$ and
$\sum_l j_l \le 0$. -/
theorem mem_negNestedFinset_zero_iff {N : ℕ} {t j : Fin N → ℤ} :
    j ∈ negNestedFinset t 0 ↔ (∀ l, t l + 1 ≤ j l) ∧ ∑ l, j l ≤ 0 := by
  cases N with
  | zero =>
    have hj : j = ![] := by ext l; exact Fin.elim0 l
    subst hj
    simp [negNestedFinset]
  | succ m =>
    exact mem_negNestedFinset_iff (Nat.succ_pos m) t 0

/-- `negNestedFinset t 0` is nonempty if and only if $\sum_l t_l \le -N$. -/
theorem negNestedFinset_zero_nonempty_iff {N : ℕ} {t : Fin N → ℤ} :
    (negNestedFinset t 0).Nonempty ↔ ∑ l, t l ≤ -(N : ℤ) := by
  constructor
  · rintro ⟨j, hj⟩
    rw [mem_negNestedFinset_zero_iff] at hj
    have hlow : (∑ l, t l) + (N : ℤ) ≤ ∑ l, j l := by
      calc (∑ l, t l) + (N : ℤ)
          = ∑ l : Fin N, (t l + 1) := by simp [Finset.sum_add_distrib]
        _ ≤ ∑ l, j l := Finset.sum_le_sum fun l _ ↦ hj.1 l
    linarith [hj.2]
  · intro ht
    refine ⟨fun l ↦ t l + 1, mem_negNestedFinset_zero_iff.mpr ⟨fun _ ↦ le_rfl, ?_⟩⟩
    have hsum : ∑ l : Fin N, (t l + 1) = (∑ l, t l) + (N : ℤ) := by
      simp [Finset.sum_add_distrib]
    linarith

/-- Piecewise strip-vanishing difference-inversion operator reconstructing a field $G$ on
$\mathbb{Z}^N$ from its prescribed square increments $Z$: sums over `posNestedFinset t 1` when
$\sum_l t_l \ge 1$ and $(-1)^N$ times the sum over `negNestedFinset t 0` when $\sum_l t_l \le
0$. -/
def stripReconstruct {N : ℕ} {Ω : Type*} (Z : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) : ℝ :=
  if 1 ≤ ∑ l, t l then ∑ k ∈ posNestedFinset t 1, Z k ω
  else (-1 : ℝ) ^ N * ∑ k ∈ negNestedFinset t 0, Z k ω

/-- Definitional expansion of `stripReconstruct`. -/
theorem stripReconstruct_def {N : ℕ} {Ω : Type*} (Z : (Fin N → ℤ) → Ω → ℝ) :
    stripReconstruct Z = fun t ω ↦
      if 1 ≤ ∑ l, t l then ∑ k ∈ posNestedFinset t 1, Z k ω
      else (-1 : ℝ) ^ N * ∑ k ∈ negNestedFinset t 0, Z k ω := rfl

/-- Pointwise evaluation formula for `stripReconstruct`. -/
@[grind =]
theorem stripReconstruct_apply {N : ℕ} {Ω : Type*} (Z : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) :
    stripReconstruct Z t ω =
      if 1 ≤ ∑ l, t l then ∑ k ∈ posNestedFinset t 1, Z k ω
      else (-1 : ℝ) ^ N * ∑ k ∈ negNestedFinset t 0, Z k ω := rfl

/-- Canonical stationary-increment noise field $G = \mathrm{selfSimilarNoise}\,\Theta\,Y$
constructed from a $\Theta$-self-similar field $Y$ by applying `stripReconstruct` to the
exponentially tilted square increments $\exp(-\sum_l k_l \Theta_l)\, \Delta_k Y$. -/
noncomputable def selfSimilarNoise {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (Y : (Fin N → ℤ) → Ω → ℝ) : (Fin N → ℤ) → Ω → ℝ :=
  stripReconstruct (fun k ω ↦ Real.exp (-(∑ l, (k l : ℝ) * Θ l)) * squareIncrement Y k ω)

/-- Definitional expansion of `selfSimilarNoise`. -/
theorem selfSimilarNoise_def {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (Y : (Fin N → ℤ) → Ω → ℝ) :
    selfSimilarNoise Θ Y =
      stripReconstruct
        (fun k ω ↦ Real.exp (-(∑ l, (k l : ℝ) * Θ l)) * squareIncrement Y k ω) := rfl

/-- Pointwise evaluation formula for `selfSimilarNoise`. -/
@[grind =]
theorem selfSimilarNoise_apply {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (Y : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) :
    selfSimilarNoise Θ Y t ω =
      stripReconstruct
        (fun k ω' ↦ Real.exp (-(∑ l, (k l : ℝ) * Θ l)) * squareIncrement Y k ω') t ω := rfl

private lemma sum_biUnion_cons_two (S₁ : Finset ℤ) (S₂ : ℤ → Finset ℤ) (f : (Fin 2 → ℤ) → ℝ) :
    (∑ k ∈ S₁.biUnion (fun k₁ ↦
        ((S₂ k₁).biUnion fun k₂ ↦
          ({ ![] } : Finset (Fin 0 → ℤ)).map
            ⟨Fin.cons k₂, Fin.cons_right_injective (α := fun _ ↦ ℤ) k₂⟩).map
          ⟨Fin.cons k₁, Fin.cons_right_injective (α := fun _ ↦ ℤ) k₁⟩), f k) =
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂ k₁, f ![k₁, k₂] := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_map, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coeFn_mk]
      congr 1
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_map, Finset.mem_singleton, Function.Embedding.coeFn_mk] at hu₁ hu₂
      rcases hu₁ with ⟨-, rfl, rfl⟩
      rcases hu₂ with ⟨-, rfl, heq⟩
      exact hab (congrFun heq 0).symm
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu₁ hu₂
    rcases hu₁ with ⟨v₁, _, rfl⟩
    rcases hu₂ with ⟨v₂, _, heq⟩
    exact hab (congrFun heq 0).symm

/-- Explicit two-dimensional nested double-sum formula for `selfSimilarNoise`. -/
theorem selfSimilarNoise_two {Ω : Type*} (Θ : Fin 2 → ℝ) (Y : (Fin 2 → ℤ) → Ω → ℝ)
    (t₁ t₂ : ℤ) (ω : Ω) :
    selfSimilarNoise Θ Y ![t₁, t₂] ω =
      if 1 ≤ t₁ + t₂ then
        ∑ k₁ ∈ Finset.Icc (1 - t₂) t₁, ∑ k₂ ∈ Finset.Icc (1 - k₁) t₂,
          Real.exp (-((k₁ : ℝ) * Θ 0 + (k₂ : ℝ) * Θ 1)) * squareIncrement Y ![k₁, k₂] ω
      else
        ∑ k₁ ∈ Finset.Icc (t₁ + 1) (-t₂ - 1), ∑ k₂ ∈ Finset.Icc (t₂ + 1) (-k₁),
          Real.exp (-((k₁ : ℝ) * Θ 0 + (k₂ : ℝ) * Θ 1)) * squareIncrement Y ![k₁, k₂] ω := by
  rw [selfSimilarNoise_apply, stripReconstruct_apply]
  have hsum_t : (∑ l : Fin 2, (![t₁, t₂] l : ℤ)) = t₁ + t₂ := by simp [Fin.sum_univ_two]
  rw [hsum_t]
  let f (k : Fin 2 → ℤ) : ℝ :=
    Real.exp (-(∑ l, (k l : ℝ) * Θ l)) * squareIncrement Y k ω
  have hf (k₁ k₂ : ℤ) :
      f ![k₁, k₂] =
        Real.exp (-((k₁ : ℝ) * Θ 0 + (k₂ : ℝ) * Θ 1)) * squareIncrement Y ![k₁, k₂] ω := by
    simp [f, Fin.sum_univ_two]
  have hpos : ∑ k ∈ posNestedFinset ![t₁, t₂] 1, f k =
      ∑ k₁ ∈ Finset.Icc (1 - t₂) t₁, ∑ k₂ ∈ Finset.Icc (1 - k₁) t₂, f ![k₁, k₂] := by
    simpa only [posNestedFinset, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.tail, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using
      sum_biUnion_cons_two (Finset.Icc (1 - t₂) t₁) (fun k₁ ↦ Finset.Icc (1 - k₁) t₂) f
  have hneg : (-1 : ℝ) ^ 2 * ∑ k ∈ negNestedFinset ![t₁, t₂] 0, f k =
      ∑ k₁ ∈ Finset.Icc (t₁ + 1) (-t₂ - 1), ∑ k₂ ∈ Finset.Icc (t₂ + 1) (-k₁), f ![k₁, k₂] := by
    have hpow : ((-1 : ℝ) ^ 2) = 1 := by norm_num
    rw [hpow, one_mul]
    simpa only [negNestedFinset, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.tail, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, zero_sub, Nat.cast_one,
      Nat.cast_zero] using
      sum_biUnion_cons_two (Finset.Icc (t₁ + 1) (-t₂ - 1)) (fun k₁ ↦ Finset.Icc (t₂ + 1) (-k₁)) f
  split_ifs
  · simpa only [hf] using hpos
  · simpa only [hf] using hneg

/-- **Strip vanishing of `stripReconstruct`**: for every lattice point $t \in \mathbb{Z}^N$ in the
hyperplane strip $\sum_l t_l \in \{-N + 1, \dots, 0\}$, `stripReconstruct Z t` is identically
zero. -/
theorem stripReconstruct_eq_zero_of_sum_mem_Icc {N : ℕ} {Ω : Type*}
    (Z : (Fin N → ℤ) → Ω → ℝ) {t : Fin N → ℤ}
    (ht : ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0) :
    stripReconstruct Z t = 0 := by
  ext ω
  rw [Pi.zero_apply, stripReconstruct_apply, ite_eq_right (by linarith [ht.2])]
  have hempty : negNestedFinset t 0 = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty, negNestedFinset_zero_nonempty_iff]
    linarith [ht.1]
  rw [hempty, Finset.sum_empty, mul_zero]

/-- **Strip vanishing of `selfSimilarNoise`**: for every $t \in \mathbb{Z}^N$ with
$\sum_l t_l \in \{-N + 1, \dots, 0\}$, `selfSimilarNoise Θ Y t = 0`. -/
theorem selfSimilarNoise_eq_zero_of_sum_mem_Icc {N : ℕ} {Ω : Type*}
    (Θ : Fin N → ℝ) (Y : (Fin N → ℤ) → Ω → ℝ) {t : Fin N → ℤ}
    (ht : ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0) :
    selfSimilarNoise Θ Y t = 0 :=
  stripReconstruct_eq_zero_of_sum_mem_Icc _ ht

private lemma sum_binary_ite_prod {N : ℕ} (P : Fin N → Fin 2 → Prop)
    [∀ l c, Decidable (P l c)] :
    (∑ i : Fin N → Fin 2, if (∀ l, P l (i l)) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) =
      ∏ l : Fin N, ∑ c : Fin 2, if P l c then (-1 : ℝ) ^ (c : ℕ) else 0 := by
  have hfac (i : Fin N → Fin 2) :
      (if (∀ l, P l (i l)) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) =
        ∏ l : Fin N, if P l (i l) then (-1 : ℝ) ^ (i l : ℕ) else 0 := by
    by_cases hall : ∀ l, P l (i l)
    · rw [ite_eq_left hall, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun l _ ↦ (ite_eq_left (hall l)).symm
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨l₀, hl₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right hl₀)
  simp_rw [hfac]
  exact (Fintype.prod_sum fun l (c : Fin 2) ↦ if P l c then (-1 : ℝ) ^ (c : ℕ) else 0).symm

private lemma sum_binary_ite_le {N : ℕ} {j t : Fin N → ℤ} (hjt : ∀ l, j l ≤ t l) :
    (∑ i : Fin N → Fin 2, if (∀ l, j l ≤ t l - (i l : ℤ)) then (-1 : ℝ) ^ (∑ l, (i l : ℕ))
      else 0) = if j = t then 1 else 0 := by
  rw [sum_binary_ite_prod (fun l c ↦ j l ≤ t l - (c : ℤ))]
  have h1d (l : Fin N) :
      (∑ c : Fin 2, if j l ≤ t l - (c : ℤ) then (-1 : ℝ) ^ (c : ℕ) else 0) =
        if j l = t l then 1 else 0 := by
    rw [Fin.sum_univ_two]
    have hle := hjt l
    by_cases heq : j l = t l
    · rw [heq]; simp
    · have hlt : j l ≤ t l - 1 := by omega
      simp [heq, hle, hlt]
  simp_rw [h1d]
  by_cases heq : j = t
  · rw [heq, ite_eq_left rfl]
    exact Finset.prod_eq_one fun l _ ↦ ite_eq_left rfl
  · rw [ite_eq_right heq]
    rcases Function.ne_iff.mp heq with ⟨l₀, hl₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right hl₀)

private lemma sum_binary_ite_ge {N : ℕ} {j t : Fin N → ℤ} (htj : ∀ l, t l ≤ j l) :
    (∑ i : Fin N → Fin 2, if (∀ l, t l - (i l : ℤ) + 1 ≤ j l) then (-1 : ℝ) ^ (∑ l, (i l : ℕ))
      else 0) = if j = t then (-1 : ℝ) ^ N else 0 := by
  rw [sum_binary_ite_prod (fun l c ↦ t l - (c : ℤ) + 1 ≤ j l)]
  have h1d (l : Fin N) :
      (∑ c : Fin 2, if t l - (c : ℤ) + 1 ≤ j l then (-1 : ℝ) ^ (c : ℕ) else 0) =
        if j l = t l then -1 else 0 := by
    rw [Fin.sum_univ_two]
    have hle := htj l
    by_cases heq : j l = t l
    · rw [heq]; simp
    · have hgt : t l + 1 ≤ j l := by omega
      simp [heq, hle, hgt]
  simp_rw [h1d]
  by_cases heq : j = t
  · rw [heq, ite_eq_left rfl]
    simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right heq]
    rcases Function.ne_iff.mp heq with ⟨l₀, hl₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right hl₀)

/-- **Exact difference inversion of `stripReconstruct`**: for every dimension $N \in \mathbb{N}$,
field $Z$, lattice point $t \in \mathbb{Z}^N$, and sample point $\omega$,
`squareIncrement (stripReconstruct Z) t ω = Z t ω`. -/
theorem squareIncrement_stripReconstruct {N : ℕ} {Ω : Type*}
    (Z : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) :
    squareIncrement (stripReconstruct Z) t ω = Z t ω := by
  cases N with
  | zero =>
    have ht : t = ![] := by ext l; exact Fin.elim0 l
    subst ht
    rw [squareIncrement_zero_dim, stripReconstruct_apply]
    simp [negNestedFinset]
  | succ m =>
    have hN : 1 ≤ m + 1 := Nat.succ_pos m
    by_cases ht : 1 ≤ ∑ l, t l
    · have hterm (i : Fin (m + 1) → Fin 2) :
          stripReconstruct Z (fun l ↦ t l - (i l : ℤ)) ω =
            ∑ j ∈ posNestedFinset t 1,
              if (∀ l, j l ≤ t l - (i l : ℤ)) then Z j ω else 0 := by
        by_cases hti : 1 ≤ ∑ l, (t l - (i l : ℤ))
        · rw [stripReconstruct_apply, ite_eq_left hti, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j
          simp only [Finset.mem_filter, mem_posNestedFinset_iff hN]
          constructor
          · rintro ⟨hle, hsum⟩
            exact ⟨⟨fun l ↦ by linarith [hle l, Nat.zero_le (i l : ℕ)], hsum⟩, hle⟩
          · rintro ⟨⟨_, hsum⟩, hle⟩
            exact ⟨hle, hsum⟩
        · have hstrip : ∑ l, (t l - (i l : ℤ)) ∈ Set.Icc (-((m + 1 : ℕ) : ℤ) + 1) 0 := by
            refine ⟨?_, by linarith⟩
            have hi_le : ∑ l : Fin (m + 1), (i l : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by
              calc ∑ l : Fin (m + 1), (i l : ℤ)
                  ≤ ∑ _l : Fin (m + 1), (1 : ℤ) := Finset.sum_le_sum fun l _ ↦ by
                    have hlt := (i l).isLt
                    omega
                _ = ((m + 1 : ℕ) : ℤ) := by simp
            rw [Finset.sum_sub_distrib]
            linarith
          rw [congrFun (stripReconstruct_eq_zero_of_sum_mem_Icc Z hstrip) ω]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hle ↦ hti ?_
          rw [mem_posNestedFinset_iff hN] at hj
          exact le_trans hj.2 (Finset.sum_le_sum fun l _ ↦ hle l)
      rw [squareIncrement_apply]
      simp_rw [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ posNestedFinset t 1,
          (∑ i : Fin (m + 1) → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
            if (∀ l, j l ≤ t l - (i l : ℤ)) then Z j ω else 0) =
            if j = t then Z t ω else 0 := by
        intro j hj
        rw [mem_posNestedFinset_iff hN] at hj
        have hpull : (∑ i : Fin (m + 1) → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
            if (∀ l, j l ≤ t l - (i l : ℤ)) then Z j ω else 0) =
            (∑ i : Fin (m + 1) → Fin 2,
              if (∀ l, j l ≤ t l - (i l : ℤ)) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) *
              Z j ω := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hpull, sum_binary_ite_le hj.1]
        by_cases hjt : j = t
        · subst hjt; simp
        · simp [hjt]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      have ht_mem : t ∈ posNestedFinset t 1 :=
        (mem_posNestedFinset_iff hN t 1).mpr ⟨fun _ ↦ le_rfl, ht⟩
      rw [ite_eq_left ht_mem]
    · have ht_le : ∑ l, t l ≤ 0 := by linarith
      let S : Finset (Fin (m + 1) → ℤ) := negNestedFinset (fun l ↦ t l - 1) 0
      have hterm (i : Fin (m + 1) → Fin 2) :
          stripReconstruct Z (fun l ↦ t l - (i l : ℤ)) ω =
            (-1 : ℝ) ^ (m + 1) * ∑ j ∈ S,
              if (∀ l, t l - (i l : ℤ) + 1 ≤ j l) then Z j ω else 0 := by
        have hti : ¬ 1 ≤ ∑ l, (t l - (i l : ℤ)) := by
          have hle : ∑ l, (t l - (i l : ℤ)) ≤ ∑ l, t l :=
            Finset.sum_le_sum fun l _ ↦ sub_le_self _ (Nat.cast_nonneg _)
          linarith
        rw [stripReconstruct_apply, ite_eq_right hti]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [S, Finset.mem_filter, mem_negNestedFinset_zero_iff]
        constructor
        · rintro ⟨hle, hsum⟩
          refine ⟨⟨fun l ↦ ?_, hsum⟩, hle⟩
          have hi1 : (i l : ℤ) ≤ 1 := by
            have hlt := (i l).isLt
            omega
          linarith [hle l]
        · rintro ⟨⟨_, hsum⟩, hle⟩
          exact ⟨hle, hsum⟩
      rw [squareIncrement_apply]
      simp_rw [hterm]
      have hfactor :
          (∑ i : Fin (m + 1) → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
            ((-1 : ℝ) ^ (m + 1) * ∑ j ∈ S,
              if (∀ l, t l - (i l : ℤ) + 1 ≤ j l) then Z j ω else 0)) =
          (-1 : ℝ) ^ (m + 1) * ∑ j ∈ S,
            (∑ i : Fin (m + 1) → Fin 2,
              if (∀ l, t l - (i l : ℤ) + 1 ≤ j l) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) *
              Z j ω := by
        trans ((-1 : ℝ) ^ (m + 1) * ∑ i : Fin (m + 1) → Fin 2, ∑ j ∈ S,
            (if (∀ l, t l - (i l : ℤ) + 1 ≤ j l) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) *
              Z j ω)
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ (∑ l, (i l : ℕ))), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        · rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
      rw [hfactor]
      have hinner : ∀ j ∈ S,
          (∑ i : Fin (m + 1) → Fin 2,
            if (∀ l, t l - (i l : ℤ) + 1 ≤ j l) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) *
              Z j ω =
            if j = t then (-1 : ℝ) ^ (m + 1) * Z t ω else 0 := by
        intro j hj
        have htj : ∀ l, t l ≤ j l := by
          have hmem := mem_negNestedFinset_zero_iff.mp hj
          intro l
          linarith [hmem.1 l]
        rw [sum_binary_ite_ge htj]
        by_cases hjeq : j = t
        · subst hjeq; simp
        · simp [hjeq]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      have ht_mem : t ∈ S :=
        mem_negNestedFinset_zero_iff.mpr ⟨fun l ↦ by omega, ht_le⟩
      rw [ite_eq_left ht_mem, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num

/-- **Exact difference relation for `selfSimilarNoise`**: for every $t \in \mathbb{Z}^N$ and
$\omega$, $\Delta_t(\mathrm{selfSimilarNoise}\,\Theta\,Y)(\omega) =
\exp(-\sum_l t_l \Theta_l)\, \Delta_t Y(\omega)$. -/
theorem squareIncrement_selfSimilarNoise {N : ℕ} {Ω : Type*}
    (Θ : Fin N → ℝ) (Y : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) :
    squareIncrement (selfSimilarNoise Θ Y) t ω =
      Real.exp (-(∑ l, (t l : ℝ) * Θ l)) * squareIncrement Y t ω :=
  squareIncrement_stripReconstruct _ t ω

/-- **Pointwise strip-induction uniqueness**: if two fields $G, G'$ vanish at sample point $\omega$
throughout the strip $\sum_l t_l \in \{-N + 1, \dots, 0\}$ and satisfy $\Delta_t G(\omega) =
\Delta_t G'(\omega)$ for every $t \in \mathbb{Z}^N$, then $G_t(\omega) = G'_t(\omega)$ for every
$t \in \mathbb{Z}^N$. -/
theorem eq_of_squareIncrement_eq_of_zero_on_strip_eval {N : ℕ} {Ω : Type*}
    {G G' : (Fin N → ℤ) → Ω → ℝ} {ω : Ω}
    (hG : ∀ t, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G t ω = 0)
    (hG' : ∀ t, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G' t ω = 0)
    (hΔ : ∀ t, squareIncrement G t ω = squareIncrement G' t ω) :
    ∀ t, G t ω = G' t ω := by
  let P (s : ℤ) : Prop :=
    ∀ t : Fin N → ℤ, ∑ l, t l ∈ Set.Icc (s - (N : ℤ) + 1) s → G t ω = G' t ω
  have hP0 : P 0 := by
    intro t ht
    have ht0 : ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 := by
      simpa [zero_sub] using ht
    rw [hG t ht0, hG' t ht0]
  cases N with
  | zero =>
    intro t
    have h := hΔ t
    rwa [squareIncrement_zero_dim, squareIncrement_zero_dim] at h
  | succ m =>
    have hup : ∀ s : ℤ, P s → P (s + 1) := by
      intro s hs t ht
      by_cases hle : ∑ l, t l ≤ s
      · exact hs t ⟨by linarith [ht.1], hle⟩
      · have heq : ∑ l, t l = s + 1 := by linarith [ht.2]
        have hprev : prevValue G t ω = prevValue G' t ω := by
          rw [prevValue_eq_sum_nonzero, prevValue_eq_sum_nonzero]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_erase] at hi
          obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hi.1
          have hi_ge : 1 ≤ ∑ l : Fin (m + 1), (i l : ℤ) := by
            have hl1 : (1 : ℤ) ≤ (i l₀ : ℤ) := by
              match i l₀, hl₀ with
              | ⟨0, _⟩, h => exact absurd rfl h
              | ⟨1, _⟩, _ => norm_num
            exact le_trans hl1 (Finset.single_le_sum
              (f := fun l : Fin (m + 1) ↦ (i l : ℤ))
              (fun l _ ↦ Nat.cast_nonneg _) (Finset.mem_univ l₀))
          have hi_le : ∑ l : Fin (m + 1), (i l : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by
            calc ∑ l : Fin (m + 1), (i l : ℤ)
                ≤ ∑ _l : Fin (m + 1), (1 : ℤ) := Finset.sum_le_sum fun l _ ↦ by
                  have hlt := (i l).isLt
                  omega
              _ = ((m + 1 : ℕ) : ℤ) := by simp
          have hmem : ∑ l, (t l - (i l : ℤ)) ∈ Set.Icc (s - ((m + 1 : ℕ) : ℤ) + 1) s := by
            rw [Finset.sum_sub_distrib]
            exact ⟨by linarith, by linarith⟩
          rw [hs _ hmem]
        have hG_rec : G t ω = squareIncrement G t ω + prevValue G t ω := by
          rw [prevValue_apply]; ring
        have hG'_rec : G' t ω = squareIncrement G' t ω + prevValue G' t ω := by
          rw [prevValue_apply]; ring
        rw [hG_rec, hG'_rec, hΔ t, hprev]
    have hdown : ∀ s : ℤ, P s → P (s - 1) := by
      intro s hs t ht
      by_cases hge : s - ((m + 1 : ℕ) : ℤ) + 1 ≤ ∑ l, t l
      · exact hs t ⟨hge, by linarith [ht.2]⟩
      · have heq : ∑ l, t l = s - ((m + 1 : ℕ) : ℤ) := by linarith [ht.1]
        let ones : Fin (m + 1) → Fin 2 := fun _ ↦ 1
        have hinc := hΔ (fun l ↦ t l + 1)
        rw [squareIncrement_apply, squareIncrement_apply,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ones),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ones)] at hinc
        have hrest :
            ∑ i ∈ Finset.univ.erase ones,
              (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * G (fun l ↦ t l + 1 - (i l : ℤ)) ω =
            ∑ i ∈ Finset.univ.erase ones,
              (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * G' (fun l ↦ t l + 1 - (i l : ℤ)) ω := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_erase] at hi
          obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hi.1
          have hi_le : ∑ l : Fin (m + 1), (i l : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 := by
            have hl0 : (i l₀ : ℤ) = 0 := by
              match i l₀, hl₀ with
              | ⟨0, _⟩, _ => rfl
              | ⟨1, _⟩, h => exact absurd rfl h
            have htot : (∑ _l : Fin (m + 1), (1 : ℤ)) = ((m + 1 : ℕ) : ℤ) := by simp
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)] at htot ⊢
            have hle_er : ∑ l ∈ Finset.univ.erase l₀, (i l : ℤ) ≤
                ∑ _l ∈ Finset.univ.erase l₀, (1 : ℤ) :=
              Finset.sum_le_sum fun l _ ↦ by have := (i l).isLt; omega
            linarith
          have hi_ge : 0 ≤ ∑ l : Fin (m + 1), (i l : ℤ) :=
            Finset.sum_nonneg fun l _ ↦ Nat.cast_nonneg _
          have hmem : ∑ l, (t l + 1 - (i l : ℤ)) ∈ Set.Icc (s - ((m + 1 : ℕ) : ℤ) + 1) s := by
            have hsum_eq : ∑ l : Fin (m + 1), (t l + 1 - (i l : ℤ)) =
                (∑ l, t l) + ((m + 1 : ℕ) : ℤ) - ∑ l, (i l : ℤ) := by
              simp [sub_eq_add_neg, Finset.sum_add_distrib]
            rw [hsum_eq]
            exact ⟨by linarith, by linarith⟩
          rw [hs _ hmem]
        have hones : (fun l : Fin (m + 1) ↦ t l + 1 - (ones l : ℤ)) = t := by
          ext l; simp [ones]
        have hpow_ne : (-1 : ℝ) ^ (∑ l : Fin (m + 1), (ones l : ℕ)) ≠ 0 :=
          pow_ne_zero _ (by norm_num)
        rw [hrest, hones] at hinc
        have hcancel : (-1 : ℝ) ^ (∑ l, (ones l : ℕ)) * G t ω =
            (-1 : ℝ) ^ (∑ l, (ones l : ℕ)) * G' t ω := by linarith
        exact mul_left_cancel₀ hpow_ne hcancel
    have hPs : ∀ s : ℤ, P s := fun s ↦
      Int.induction_on s hP0 (fun i hi ↦ hup i hi)
        (fun i hi ↦ by simpa only [sub_eq_add_neg] using hdown (-(i : ℤ)) hi)
    intro t
    refine hPs (∑ l, t l) t ⟨?_, le_rfl⟩
    push_cast
    linarith

/-- **Strip-induction uniqueness of fields with prescribed square increments**: if two
$\mathbb{Z}^N$-indexed fields $G, G'$ vanish on the strip $\sum_l t_l \in \{-N + 1, \dots, 0\}$ and
have identical square increments everywhere, then $G = G'$. -/
theorem eq_of_squareIncrement_eq_of_zero_on_strip {N : ℕ} {Ω : Type*}
    {G G' : (Fin N → ℤ) → Ω → ℝ}
    (hG : ∀ t, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G t = 0)
    (hG' : ∀ t, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G' t = 0)
    (hΔ : ∀ t, squareIncrement G t = squareIncrement G' t) :
    G = G' := by
  ext t ω
  exact eq_of_squareIncrement_eq_of_zero_on_strip_eval
    (fun u hu ↦ congrFun (hG u hu) ω)
    (fun u hu ↦ congrFun (hG' u hu) ω)
    (fun u ↦ congrFun (hΔ u) ω) t

end Papers.arxiv_2301_01639
