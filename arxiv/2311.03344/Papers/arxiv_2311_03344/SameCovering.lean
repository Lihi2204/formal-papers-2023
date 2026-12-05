module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Simple proofs for lattice
   coverings and sparse tensors", arXiv:2311.03344, https://arxiv.org/abs/2311.03344v1, DOI:
   https://doi.org/10.1016/j.ejc.2024.103975. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SliceRank.Covering

import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2311_03344.TreeRestriction

/-!
# Bounded-Size Coordinate Restrictions Preserving the Covering Number

This module establishes the asymptotic bound $C_d \max(|M|, d)^{d l}$ for Theorem 2.7 of
`arXiv:2311.03344` in dimension $d \ge 2$, together with the sharp $d = 1$ bound $|X_0| \le l$
and a concrete counterexample showing that the literal $O(\max(|M|, d)^{d l})$ bound fails at
$d = 1, M = \{\emptyset\}$ for arbitrarily large $l$.

## Main declarations

- `Papers.arxiv_2311_03344.exists_boxRestrict_same_coveringNumber_ge`: for $d \ge 2$, there
  exists a constant $C_d$ depending only on $d$ such that every lattice subset $A$ with
  $\mathrm{Mc}(A) \ge l \ge 1$ admits coordinate subsets $X_i$ of size at most
  $C_d \max(|M|, d)^{d l}$ with $\mathrm{Mc}(A(X)) \ge l$.
- `Papers.arxiv_2311_03344.exists_boxRestrict_same_coveringNumber_ge_d_eq_one`: sharp $d = 1$
  version with $|X_0| \le l$.
- `Papers.arxiv_2311_03344.exists_counterexample_theorem_2_7_d_eq_one`: counterexample showing
  that for $d = 1, M = \{\emptyset\}$, no constant $C$ and threshold $L_0$ can make
  $C \cdot \max(|M|, 1)^{1 \cdot l}$ hold for all $l \ge L_0$.

## Source correspondence

Sections 2.3 and 4.3 of `main.tex` (`arXiv:2311.03344v1`):

- :
  `Papers.arxiv_2311_03344.exists_boxRestrict_same_coveringNumber_ge`,
  `Papers.arxiv_2311_03344.exists_boxRestrict_same_coveringNumber_ge_d_eq_one`,
  `Papers.arxiv_2311_03344.exists_counterexample_theorem_2_7_d_eq_one`.

## Formalization Notes

- In Theorem 2.7 (`arXiv:2311.03344v1`, Section 2 and Section 4.3), the bound
  $O(\max(|M|, d)^{d l})$ (with $d, M$ fixed and $l$ large) fails at $d = 1, M = \{\emptyset\}$,
  where $\max(|M|, d)^{d l} = 1$ while $[l]$ requires $|X_1| \ge l$. For $d = 1$ the sharp bound is
  $|X_1| \le l$, while for $d \ge 2$ the bound $C_d \max(|M|, d)^{d l}$ holds unconditionally.
-/

public section

namespace Papers.arxiv_2311_03344

open PaperLib.Combinatorics

/-! ### Asymptotic Estimate and Theorem 2.7 -/

section SameCoveringRestriction

private lemma succ_mul_choose_eq : ∀ (n k : ℕ), (n + 1) * Nat.choose n k =
    Nat.choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose_eq n k
    have h2 := succ_mul_choose_eq n (k + 1)
    rw [Nat.choose_succ_succ (n + 1) (k + 1)]
    have h3 : (n + 1 + 1) * Nat.choose (n + 1) (k + 1) =
        (n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1) + (n + 1) * Nat.choose n (k + 1) := by
      rw [Nat.choose_succ_succ n k]; ring
    linarith

private lemma prod_range_add_eq_factorial_mul_choose (l : ℕ) :
    ∀ k : ℕ, ∏ i ∈ Finset.range k, (l + 1 + i) = Nat.factorial k * Nat.choose (l + k) k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ, prod_range_add_eq_factorial_mul_choose l k]
    have hch : (l + k + 1) * Nat.choose (l + k) k =
        Nat.choose (l + (k + 1)) (k + 1) * (k + 1) := by
      rw [show l + (k + 1) = l + k + 1 by omega]
      exact succ_mul_choose_eq (l + k) k
    calc
      Nat.factorial k * Nat.choose (l + k) k * (l + 1 + k)
        = Nat.factorial k * ((l + k + 1) * Nat.choose (l + k) k) := by ring
      _ = Nat.factorial k * (Nat.choose (l + (k + 1)) (k + 1) * (k + 1)) := by rw [hch]
      _ = Nat.factorial (k + 1) * Nat.choose (l + (k + 1)) (k + 1) := by
          rw [Nat.factorial_succ]; ring

private lemma pow_le_factorial_mul_two_pow (k l : ℕ) :
    (l + 1) ^ k ≤ Nat.factorial k * 2 ^ k * 2 ^ l := by
  have hchoose : Nat.choose (l + k) k ≤ 2 ^ (l + k) := by
    rw [← Nat.sum_range_choose (l + k)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  calc
    (l + 1) ^ k = ∏ _i ∈ Finset.range k, (l + 1) := by simp
    _ ≤ ∏ i ∈ Finset.range k, (l + 1 + i) :=
        Finset.prod_le_prod fun i _ ↦ Nat.le_add_right _ _
    _ = Nat.factorial k * Nat.choose (l + k) k := prod_range_add_eq_factorial_mul_choose l k
    _ ≤ Nat.factorial k * 2 ^ (l + k) := Nat.mul_le_mul_left _ hchoose
    _ = Nat.factorial k * 2 ^ k * 2 ^ l := by rw [pow_add]; ring

private lemma exists_const_treeSizeBound_succ :
    ∀ (d : ℕ) (_hd : 2 ≤ d),
      ∃ K : ℕ, ∀ (l : ℕ) (_hl : 1 ≤ l),
        treeSizeBound d l (d + 1) ≤ K * (l + 1) ^ (2 * (d - 1)) * (d + 1) ^ ((d - 1) * l)
  | 0, hd => by omega
  | 1, hd => by omega
  | 2, _ => by
    refine ⟨2, fun l _ ↦ ?_⟩
    rw [treeSizeBound_add_two, treeSizeBound_one]
    have h2 : 3 ^ l * l ^ 2 ≤ 3 ^ l * (l + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ l) 2)
    have hsum : (l + 1) * 3 ^ l * (l + 1) + 3 ^ l * l ^ 2 ≤ 2 * (l + 1) ^ 2 * 3 ^ l := by
      have : (l + 1) * 3 ^ l * (l + 1) = 3 ^ l * (l + 1) ^ 2 := by ring
      linarith
    exact hsum.trans_eq (by ring)
  | d + 3, _ => by
    obtain ⟨K, hK⟩ := exists_const_treeSizeBound_succ (d + 2) (by omega)
    refine ⟨K * 2 ^ (2 * (d + 1)) * (d + 4) ^ (d + 1) + 1, fun l hl ↦ ?_⟩
    rw [treeSizeBound_add_two]
    have hrec := hK (l + 1) (by omega)
    rw [show d + 2 - 1 = d + 1 by omega] at hrec
    have hpow_l : (l + 2) ^ (2 * (d + 1)) ≤ 2 ^ (2 * (d + 1)) * (l + 1) ^ (2 * (d + 1)) :=
      (Nat.pow_le_pow_left (by omega : l + 2 ≤ 2 * (l + 1)) _).trans
        (le_of_eq (Nat.mul_pow _ _ _))
    have hpow_d : (d + 3) ^ ((d + 1) * (l + 1)) ≤
        (d + 4) ^ (d + 1) * (d + 4) ^ ((d + 1) * l) := by
      refine (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (le_of_eq ?_)
      rw [mul_add, mul_one, pow_add, mul_comm]
    have hbase : (d + 4) ^ l * (d + 4) ^ ((d + 1) * l) = (d + 4) ^ ((d + 2) * l) := by
      rw [← pow_add]; congr 1; ring
    have ht1 : (l + 1) * (d + 4) ^ l * treeSizeBound (d + 2) (l + 1) (d + 3) ≤
        (K * 2 ^ (2 * (d + 1)) * (d + 4) ^ (d + 1)) *
          (l + 1) ^ (2 * (d + 2)) * (d + 4) ^ ((d + 2) * l) := by
      have hstep := Nat.mul_le_mul_left ((l + 1) * (d + 4) ^ l)
        (hrec.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K hpow_l) hpow_d))
      have hrearr : (l + 1) * (d + 4) ^ l *
          (K * (2 ^ (2 * (d + 1)) * (l + 1) ^ (2 * (d + 1))) *
            ((d + 4) ^ (d + 1) * (d + 4) ^ ((d + 1) * l))) =
          (K * 2 ^ (2 * (d + 1)) * (d + 4) ^ (d + 1)) *
            (l + 1) ^ (2 * (d + 1) + 1) * (d + 4) ^ ((d + 2) * l) := by
        rw [← hbase, pow_succ]; ring
      rw [hrearr] at hstep
      exact hstep.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (by omega))))
    have ht2 : (d + 4) ^ l * l ^ (d + 3) ≤
        1 * (l + 1) ^ (2 * (d + 2)) * (d + 4) ^ ((d + 2) * l) := by
      have hl_le : l ^ (d + 3) ≤ (l + 1) ^ (2 * (d + 2)) :=
        (Nat.pow_le_pow_left (Nat.le_succ l) _).trans
          (Nat.pow_le_pow_right (by omega) (show d + 3 ≤ 2 * (d + 2) by omega))
      have hd_le : (d + 4) ^ l ≤ (d + 4) ^ ((d + 2) * l) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left l (by omega))
      simpa [one_mul, mul_comm] using Nat.mul_le_mul hd_le hl_le
    calc
      (l + 1) * (d + 4) ^ l * treeSizeBound (d + 2) (l + 1) (d + 3) + (d + 4) ^ l * l ^ (d + 3)
        ≤ (K * 2 ^ (2 * (d + 1)) * (d + 4) ^ (d + 1)) *
            (l + 1) ^ (2 * (d + 2)) * (d + 4) ^ ((d + 2) * l) +
          1 * (l + 1) ^ (2 * (d + 2)) * (d + 4) ^ ((d + 2) * l) := Nat.add_le_add ht1 ht2
      _ = (K * 2 ^ (2 * (d + 1)) * (d + 4) ^ (d + 1) + 1) *
            (l + 1) ^ (2 * (d + 2)) * (d + 4) ^ ((d + 2) * l) := by ring

private lemma exists_const_treeSizeBound :
    ∀ (d : ℕ) (_hd : 2 ≤ d),
      ∃ C : ℕ, ∀ (l : ℕ) (_hl : 1 ≤ l) (m : ℕ) (_hm : 1 ≤ m),
        treeSizeBound d l m ≤ C * max m d ^ (d * l)
  | 0, hd => by omega
  | 1, hd => by omega
  | 2, _ => by
    refine ⟨2 * (2 * 4), fun l hl m hm ↦ ?_⟩
    rw [treeSizeBound_add_two, treeSizeBound_one]
    set B := max m 2
    have hmB : m ≤ B := le_max_left m 2
    have hB2 : 2 ≤ B := le_max_right m 2
    have h2lB : 2 ^ l ≤ B ^ l := Nat.pow_le_pow_left hB2 l
    have hl_pow : (l + 1) ^ 2 ≤ 2 * 4 * 2 ^ l := by
      have h := pow_le_factorial_mul_two_pow 2 l
      simpa [Nat.factorial] using h
    have ht1 : (l + 1) * m ^ l * (l + 1) ≤ (2 * 4) * B ^ (2 * l) := by
      calc
        (l + 1) * m ^ l * (l + 1) = m ^ l * (l + 1) ^ 2 := by ring
        _ ≤ B ^ l * (2 * 4 * 2 ^ l) := Nat.mul_le_mul (Nat.pow_le_pow_left hmB l) hl_pow
        _ = (2 * 4) * (B ^ l * 2 ^ l) := by ring
        _ ≤ (2 * 4) * (B ^ l * B ^ l) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2lB)
        _ = (2 * 4) * B ^ (2 * l) := by rw [← pow_add, ← two_mul]
    have ht2 : m ^ l * l ^ 2 ≤ (2 * 4) * B ^ (2 * l) := by
      calc
        m ^ l * l ^ 2 ≤ m ^ l * (l + 1) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ l) 2)
        _ ≤ B ^ l * (2 * 4 * 2 ^ l) := Nat.mul_le_mul (Nat.pow_le_pow_left hmB l) hl_pow
        _ = (2 * 4) * (B ^ l * 2 ^ l) := by ring
        _ ≤ (2 * 4) * (B ^ l * B ^ l) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2lB)
        _ = (2 * 4) * B ^ (2 * l) := by rw [← pow_add, ← two_mul]
    calc
      (l + 1) * m ^ l * (l + 1) + m ^ l * l ^ 2 ≤ (2 * 4) * B ^ (2 * l) + (2 * 4) * B ^ (2 * l) :=
        Nat.add_le_add ht1 ht2
      _ = 2 * (2 * 4) * B ^ (2 * l) := by ring
  | d + 3, _ => by
    obtain ⟨K, hK⟩ := exists_const_treeSizeBound_succ (d + 2) (by omega)
    let P1 := Nat.factorial (2 * (d + 2)) * 2 ^ (2 * (d + 2))
    let P2 := Nat.factorial (d + 3) * 2 ^ (d + 3)
    refine ⟨K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1) * P1 + P2, fun l hl m _ ↦ ?_⟩
    set B := max m (d + 3)
    have hB2 : 2 ≤ B := le_trans (by omega) (le_max_right m (d + 3))
    have hmB : m ≤ B := le_max_left m (d + 3)
    have hdB : d + 3 ≤ B := le_max_right m (d + 3)
    have h2lB : 2 ^ l ≤ B ^ l := Nat.pow_le_pow_left hB2 l
    have hrec := hK (l + 1) (by omega)
    rw [show d + 2 - 1 = d + 1 by omega] at hrec
    have hpow_l : (l + 2) ^ (2 * (d + 1)) ≤ 2 ^ (2 * (d + 1)) * (l + 1) ^ (2 * (d + 1)) :=
      (Nat.pow_le_pow_left (by omega : l + 2 ≤ 2 * (l + 1)) (2 * (d + 1))).trans
        (le_of_eq (Nat.mul_pow 2 (l + 1) (2 * (d + 1))))
    have hpow_d' : (d + 3) ^ ((d + 1) * (l + 1)) ≤ (d + 3) ^ (d + 1) * B ^ ((d + 1) * l) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdB _)
    have hB_exp : B ^ l * (B ^ l * B ^ ((d + 1) * l)) = B ^ ((d + 3) * l) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have ht1 : (l + 1) * m ^ l * treeSizeBound (d + 2) (l + 1) (d + 3) ≤
        (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1) * P1) * B ^ ((d + 3) * l) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left (l + 1) (Nat.pow_le_pow_left hmB l))
        (hrec.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K hpow_l) hpow_d'))
      have h2 : (l + 1) * B ^ l *
          (K * (2 ^ (2 * (d + 1)) * (l + 1) ^ (2 * (d + 1))) *
            ((d + 3) ^ (d + 1) * B ^ ((d + 1) * l))) ≤
          (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1)) * (P1 * 2 ^ l) *
            (B ^ l * B ^ ((d + 1) * l)) := by
        have hrearr : (l + 1) * B ^ l *
            (K * (2 ^ (2 * (d + 1)) * (l + 1) ^ (2 * (d + 1))) *
              ((d + 3) ^ (d + 1) * B ^ ((d + 1) * l))) =
            (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1)) * (l + 1) ^ (2 * (d + 1) + 1) *
              (B ^ l * B ^ ((d + 1) * l)) := by
          rw [pow_succ]; ring
        rw [hrearr]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_right (by omega) (by omega : 2 * (d + 1) + 1 ≤ 2 * (d + 2))).trans
            (pow_le_factorial_mul_two_pow (2 * (d + 2)) l)))
      have h3 : (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1)) * (P1 * 2 ^ l) *
            (B ^ l * B ^ ((d + 1) * l)) ≤
          (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1) * P1) * B ^ ((d + 3) * l) := by
        rw [← hB_exp]
        have hrearr : (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1)) * (P1 * 2 ^ l) *
              (B ^ l * B ^ ((d + 1) * l)) =
            (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1) * P1) *
              (2 ^ l * (B ^ l * B ^ ((d + 1) * l))) := by ring
        rw [hrearr]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2lB)
      exact h1.trans (h2.trans h3)
    have ht2 : m ^ l * l ^ (d + 3) ≤ P2 * B ^ ((d + 3) * l) := by
      have hl_pow : l ^ (d + 3) ≤ P2 * 2 ^ l :=
        (Nat.pow_le_pow_left (Nat.le_succ l) (d + 3)).trans (pow_le_factorial_mul_two_pow (d + 3) l)
      have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left hmB l) hl_pow
      have h2 : B ^ l * (P2 * 2 ^ l) ≤ P2 * (B ^ l * B ^ l) := by
        rw [show B ^ l * (P2 * 2 ^ l) = P2 * (B ^ l * 2 ^ l) by ring]
        exact Nat.mul_le_mul_left P2 (Nat.mul_le_mul_left _ h2lB)
      have h3 : P2 * (B ^ l * B ^ l) ≤ P2 * B ^ ((d + 3) * l) := by
        rw [← pow_add, ← two_mul]
        exact Nat.mul_le_mul_left P2 (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_right l (by omega)))
      exact h1.trans (h2.trans h3)
    rw [treeSizeBound_add_two]
    calc
      (l + 1) * m ^ l * treeSizeBound (d + 2) (l + 1) (d + 3) + m ^ l * l ^ (d + 3)
        ≤ (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1) * P1) * B ^ ((d + 3) * l) +
            P2 * B ^ ((d + 3) * l) := Nat.add_le_add ht1 ht2
      _ = (K * 2 ^ (2 * (d + 1)) * (d + 3) ^ (d + 1) * P1 + P2) * B ^ ((d + 3) * l) := by ring

/-- For $d \ge 2$, there exists a constant $C_d$ depending only on $d$ such that every lattice
subset $A$ with $\mathrm{coveringNumber}(M, A) \ge l \ge 1$ admits coordinate subsets $X_i$ of
cardinality at most $C_d \max(|M|, d)^{d l}$ with $\mathrm{coveringNumber}(M, A(X)) \ge l$. -/
theorem exists_boxRestrict_same_coveringNumber_ge {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ (l : ℕ) (_hl : 1 ≤ l) (n : Fin d → ℕ) (_hn : ∀ i, 0 < n i)
      (M : Finset (Finset (Fin d))) (_hM : M.Nonempty) (A : Finset (∀ i : Fin d, Fin (n i))),
      l ≤ coveringNumber M A →
      ∃ X : ∀ i : Fin d, Finset (Fin (n i)),
        (∀ i, (X i).card ≤ C * max M.card d ^ (d * l)) ∧
        l ≤ coveringNumber M (boxRestrict A X) := by
  obtain ⟨C, hC⟩ := exists_const_treeSizeBound d hd
  refine ⟨C, fun l hl n hn M hM A hcov ↦ ?_⟩
  obtain ⟨X, hXcard, hXcov⟩ :=
    exists_boxRestrict_same_coveringNumber_treeSizeBound d (by omega) l hl n hn M hM A hcov
  exact ⟨X, fun i ↦ (hXcard i).trans (hC l hl M.card (Finset.card_pos.mpr hM)), hXcov⟩

/-- Sharp $d = 1$ version of `exists_boxRestrict_same_coveringNumber_ge`: for $d = 1$, every
subset $A$ with $\mathrm{coveringNumber}(M, A) \ge l \ge 1$ admits $X_0$ of cardinality at most $l$
with $\mathrm{coveringNumber}(M, A(X)) \ge l$. -/
theorem exists_boxRestrict_same_coveringNumber_ge_d_eq_one {l : ℕ} (hl : 1 ≤ l)
    {n : Fin 1 → ℕ} (hn : ∀ i, 0 < n i) {M : Finset (Finset (Fin 1))} (hM : M.Nonempty)
    {A : Finset (∀ i : Fin 1, Fin (n i))} (hcov : l ≤ coveringNumber M A) :
    ∃ X : ∀ i : Fin 1, Finset (Fin (n i)),
      (∀ i, (X i).card ≤ l) ∧ l ≤ coveringNumber M (boxRestrict A X) :=
  exists_boxRestrict_same_coveringNumber_treeSizeBound 1 le_rfl l hl n hn M hM A hcov

/-- Boundary witness for Theorem 2.7 (`arXiv:2311.03344v1`, Section 2 and Section 4.3): when
$d = 1$ and $M = \{\emptyset\}$, $\max(|M|, d)^{d l} = 1^{1 \cdot l} = 1$ for every $l \ge 1$,
whereas $A = \mathrm{Fin}\ l$ has $\{\emptyset\}$-covering number $l$ and any restriction
$A(X)$ with $\{\emptyset\}$-covering number at least $l$ requires $|X_0| \ge l > C \cdot 1$,
falsifying the asymptotic $O(\max(|M|, d)^{d l})$ bound for every $C$ and threshold $L_0$. -/
theorem exists_counterexample_theorem_2_7_d_eq_one (C L₀ : ℕ) :
    ∃ (l : ℕ) (n : Fin 1 → ℕ) (M : Finset (Finset (Fin 1)))
      (_hM : M.Nonempty) (A : Finset (∀ i : Fin 1, Fin (n i))),
      L₀ ≤ l ∧ 1 ≤ l ∧ (∀ i, 0 < n i) ∧ l ≤ coveringNumber M A ∧
      ¬ ∃ X : ∀ i : Fin 1, Finset (Fin (n i)),
        (∀ i, (X i).card ≤ C * max M.card 1 ^ (1 * l)) ∧
        l ≤ coveringNumber M (boxRestrict A X) := by
  let l := max (C + 1) (max L₀ 1)
  let n : Fin 1 → ℕ := fun _ ↦ l
  let M : Finset (Finset (Fin 1)) := {∅}
  let A : Finset (∀ i : Fin 1, Fin (n i)) := Finset.univ
  have hM : M.Nonempty := Finset.singleton_nonempty ∅
  have hne : ∀ i : Fin 1, Nonempty (Fin (n i)) := fun _ ↦ ⟨⟨0, by dsimp only [n, l]; omega⟩⟩
  have hcovA : l ≤ coveringNumber M A := by
    rw [@coveringNumber_singleton_empty _ _ _ _ hne]
    simp [A, n]
  refine ⟨l, n, M, hM, A, by dsimp only [l]; omega, by dsimp only [l]; omega,
    fun _ ↦ by dsimp only [n, l]; omega, hcovA, ?_⟩
  rintro ⟨X, hXcard, hXcov⟩
  have hX0 : (X 0).card ≤ C := by simpa [M] using hXcard 0
  have hbox_card : (boxRestrict A X).card ≤ (X 0).card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ x 0)
      (fun x hx ↦ (mem_boxRestrict_iff.mp hx).2 0)
      (fun x _ y _ hEq ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hEq)
  rw [@coveringNumber_singleton_empty _ _ _ _ hne] at hXcov
  dsimp only [l] at hXcov
  omega

end SameCoveringRestriction

end Papers.arxiv_2311_03344
