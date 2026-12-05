module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.MvpOutcome
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2309_11788.Subgraphs

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Enumeration of Subgraph Bounds and Complete Split Permutations

This module formalizes the first part of Section 6 of Selig and Zhu:

* the bijection between horizontally separated `1`-subgraphs of the decreasing permutation
  `Combinatorics.decPerm n` and subsets of `Fin (n - 1)`, yielding cardinality `2 ^ (n - 1)`;
* the bijection between `P₂`-free `1`-subgraphs of any permutation `π` and set partitions of
  `Fin n` whose part minima are inverted with all other elements of their part, specializing on
  `Combinatorics.decPerm n` to all `Finpartition`s and Bell number enumeration `Nat.bell n`;
* the factorial count of `1`-subgraphs of `Combinatorics.decPerm n` and the combined chain of
  inequalities `2 ^ (n - 1) ≤ |mvpFibre (decPerm n)| ≤ Nat.bell n ≤ n!`;
* the complete split permutations `splitLeftPerm` and `splitLeftTwoPerm`, their inversion sets
  (and `m = 1`, `n = 1` specializations to complete and star graphs), the non-matching valid
  `1`-subgraph example for `splitRightTwoPerm 4`, and the conditional consequence of
  `Combinatorics.MvpLargestFibreConjecture`.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 6 (`\label{table:bound_comparison}`, HS and `P₂`-free bijections, complete split
  permutations, and the `3421` non-matching valid subgraph example).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Decreasing permutation inversion set and `1`-subgraph factorial count -/

/-- Every ordered pair `e.1 < e.2` is an inversion of `Combinatorics.decPerm n`. -/
private theorem mem_invSet_decPerm {n : ℕ} {e : Fin n × Fin n} :
    e ∈ invSet (Combinatorics.decPerm n) ↔ e.1 < e.2 := by
  rw [mem_invSet]
  constructor
  · exact fun h ↦ h.1
  · intro hlt
    refine ⟨hlt, ?_⟩
    rw [Fin.lt_def, Combinatorics.decPerm_apply, Combinatorics.decPerm_apply]
    have h1 := e.1.2
    have h2 := e.2.2
    have hlt' : e.1.1 < e.2.1 := hlt
    omega

/-- The left-inversion set of `Combinatorics.decPerm n` at `i` is `{j | j < i}`. -/
theorem mem_leftInv_decPerm {n : ℕ} {i j : Fin n} :
    j ∈ leftInv (Combinatorics.decPerm n) i ↔ j < i := by
  rw [mem_leftInv_iff_mem_invSet, mem_invSet_decPerm]

/-- The left-inversion set of `Combinatorics.decPerm n` at `i` has cardinality `i.1`. -/
theorem card_leftInv_decPerm {n : ℕ} (i : Fin n) :
    (leftInv (Combinatorics.decPerm n) i).card = i.1 := by
  have hbij : (leftInv (Combinatorics.decPerm n) i).card = (Finset.range i.1).card := by
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (mem_leftInv_decPerm.mp hj))
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.2⟩,
        mem_leftInv_decPerm.mpr (Finset.mem_range.mp hk), rfl⟩
  rw [hbij, Finset.card_range]

/-- The total number of `1`-subgraphs of `Combinatorics.decPerm n` is `n!`. -/
theorem card_oneSubgraphs_decPerm (n : ℕ) :
    (oneSubgraphs (Combinatorics.decPerm n)).card = n.factorial := by
  rw [card_oneSubgraphs]
  have hprod : (∏ i : Fin n, (1 + (leftInv (Combinatorics.decPerm n) i).card)) =
      ∏ k ∈ Finset.range n, (k + 1) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k ↦ k + 1) n]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [card_leftInv_decPerm, Nat.add_comm]
  rw [hprod]
  clear hprod
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.mul_comm]

/-! ### Horizontally separated `1`-subgraphs of `decPerm n` and `2 ^ (n - 1)` enumeration -/

/-- The covered gap set `⋃_{(i, j) ∈ S} {k : Fin (n - 1) | i ≤ k < j}` of an edge set `S`. -/
def hsCoveredSet (n : ℕ) (S : Finset (Fin n × Fin n)) : Finset (Fin (n - 1)) :=
  S.biUnion fun e ↦ Finset.univ.filter fun k : Fin (n - 1) ↦ e.1.1 ≤ k.1 ∧ k.1 < e.2.1

/-- Definitional unfolding of `hsCoveredSet`. -/
theorem hsCoveredSet_def (n : ℕ) (S : Finset (Fin n × Fin n)) :
    hsCoveredSet n S =
      S.biUnion fun e ↦ Finset.univ.filter fun k : Fin (n - 1) ↦ e.1.1 ≤ k.1 ∧ k.1 < e.2.1 := by
  rfl

/-- Membership characterization for `hsCoveredSet`. -/
@[simp]
theorem mem_hsCoveredSet {n : ℕ} {S : Finset (Fin n × Fin n)} {k : Fin (n - 1)} :
    k ∈ hsCoveredSet n S ↔ ∃ e ∈ S, e.1.1 ≤ k.1 ∧ k.1 < e.2.1 := by
  simp [hsCoveredSet]

/-- Inverse construction sending a subset `A ⊆ Fin (n - 1)` to its maximal contiguous intervals
represented as edges `(i, j)` in `Fin n × Fin n`. -/
def subsetToHS (n : ℕ) (A : Finset (Fin (n - 1))) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e : Fin n × Fin n ↦
    e.1 < e.2 ∧
    (∀ k : Fin (n - 1), e.1.1 ≤ k.1 → k.1 < e.2.1 → k ∈ A) ∧
    (∀ k : Fin (n - 1), k.1 + 1 = e.1.1 → k ∉ A) ∧
    (∀ k : Fin (n - 1), k.1 = e.2.1 → k ∉ A)

/-- Definitional unfolding of `subsetToHS`. -/
theorem subsetToHS_def (n : ℕ) (A : Finset (Fin (n - 1))) :
    subsetToHS n A =
      Finset.univ.filter fun e : Fin n × Fin n ↦
        e.1 < e.2 ∧
        (∀ k : Fin (n - 1), e.1.1 ≤ k.1 → k.1 < e.2.1 → k ∈ A) ∧
        (∀ k : Fin (n - 1), k.1 + 1 = e.1.1 → k ∉ A) ∧
        (∀ k : Fin (n - 1), k.1 = e.2.1 → k ∉ A) := by
  rfl

/-- Membership characterization for `subsetToHS`. -/
@[simp]
theorem mem_subsetToHS {n : ℕ} {A : Finset (Fin (n - 1))} {e : Fin n × Fin n} :
    e ∈ subsetToHS n A ↔
      e.1 < e.2 ∧
      (∀ k : Fin (n - 1), e.1.1 ≤ k.1 → k.1 < e.2.1 → k ∈ A) ∧
      (∀ k : Fin (n - 1), k.1 + 1 = e.1.1 → k ∉ A) ∧
      (∀ k : Fin (n - 1), k.1 = e.2.1 → k ∉ A) := by
  simp [subsetToHS]

private theorem isHorizSeparated_subsetToHS (n : ℕ) (A : Finset (Fin (n - 1))) :
    IsHorizSeparated (subsetToHS n A) := by
  rw [isHorizSeparated_iff]
  intro e₁ h₁ e₂ h₂ hne
  rw [mem_subsetToHS] at h₁ h₂
  rcases h₁ with ⟨hlt₁, hcov₁, hlmax₁, hrmax₁⟩
  rcases h₂ with ⟨hlt₂, hcov₂, hlmax₂, hrmax₂⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h21, h12⟩
  have he12_lt : e₁.1.1 < e₁.2.1 := hlt₁
  have he22_lt : e₂.1.1 < e₂.2.1 := hlt₂
  have h1_lt : e₁.1.1 < e₂.2.1 := by
    by_contra hge
    have heq : e₁.1.1 = e₂.2.1 := by omega
    have hk_lt : e₁.1.1 < n - 1 := by have := e₁.2.2; omega
    let k : Fin (n - 1) := ⟨e₁.1.1, hk_lt⟩
    exact hrmax₂ k heq (hcov₁ k le_rfl he12_lt)
  have h2_lt : e₂.1.1 < e₁.2.1 := by
    by_contra hge
    have heq : e₂.1.1 = e₁.2.1 := by omega
    have hk_lt : e₂.1.1 < n - 1 := by have := e₂.2.2; omega
    let k : Fin (n - 1) := ⟨e₂.1.1, hk_lt⟩
    exact hrmax₁ k heq (hcov₂ k le_rfl he22_lt)
  have hfst : e₁.1 = e₂.1 := by
    apply Fin.ext
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hk_lt : e₂.1.1 - 1 < n - 1 := by have := e₂.2.2; omega
      let k : Fin (n - 1) := ⟨e₂.1.1 - 1, hk_lt⟩
      exact hlmax₂ k (by dsimp [k]; omega) (hcov₁ k (by dsimp [k]; omega) (by dsimp [k]; omega))
    · have hk_lt : e₁.1.1 - 1 < n - 1 := by have := e₁.2.2; omega
      let k : Fin (n - 1) := ⟨e₁.1.1 - 1, hk_lt⟩
      exact hlmax₁ k (by dsimp [k]; omega) (hcov₂ k (by dsimp [k]; omega) (by dsimp [k]; omega))
  have hsnd : e₁.2 = e₂.2 := by
    apply Fin.ext
    by_contra hne2
    rcases lt_or_gt_of_ne hne2 with hlt | hgt
    · have hk_lt : e₁.2.1 < n - 1 := by have := e₂.2.2; omega
      let k : Fin (n - 1) := ⟨e₁.2.1, hk_lt⟩
      exact hrmax₁ k rfl (hcov₂ k (by rw [← hfst]; exact le_of_lt he12_lt) hlt)
    · have hk_lt : e₂.2.1 < n - 1 := by have := e₁.2.2; omega
      let k : Fin (n - 1) := ⟨e₂.2.1, hk_lt⟩
      exact hrmax₂ k rfl (hcov₁ k (by rw [hfst]; exact le_of_lt he22_lt) hgt)
  exact hne (Prod.ext hfst hsnd)

private theorem subsetToHS_mem_horizSeparated (n : ℕ) (A : Finset (Fin (n - 1))) :
    subsetToHS n A ∈ horizSeparatedOneSubgraphs (Combinatorics.decPerm n) := by
  have hhs := isHorizSeparated_subsetToHS n A
  rw [mem_horizSeparatedOneSubgraphs, isOneSubgraph_iff]
  refine ⟨⟨fun e he ↦ mem_invSet_decPerm.mpr (mem_subsetToHS.mp he).1, fun i ↦ ?_⟩, hhs⟩
  rw [Finset.card_le_one]
  intro e₁ h₁ e₂ h₂
  rw [Finset.mem_filter] at h₁ h₂
  by_contra hne
  have hlt₁ : e₁.1 < e₁.2 := (mem_subsetToHS.mp h₁.1).1
  have hlt₂ : e₂.1 < e₂.2 := (mem_subsetToHS.mp h₂.1).1
  rcases isHorizSeparated_iff.mp hhs e₁ h₁.1 e₂ h₂.1 hne with h | h
  · rw [h₁.2, ← h₂.2] at h
    exact lt_irrefl e₂.2 (lt_trans h hlt₂)
  · rw [h₂.2, ← h₁.2] at h
    exact lt_irrefl e₁.2 (lt_trans h hlt₁)

private theorem subsetToHS_hsCoveredSet {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : S ∈ horizSeparatedOneSubgraphs (Combinatorics.decPerm n)) :
    subsetToHS n (hsCoveredSet n S) = S := by
  rw [mem_horizSeparatedOneSubgraphs] at hS
  rcases hS with ⟨hOne, hHS⟩
  rw [isHorizSeparated_iff] at hHS
  have hsub : S ⊆ subsetToHS n (hsCoveredSet n S) := by
    intro e he
    have hlt : e.1 < e.2 := hOne.lt_of_mem he
    rw [mem_subsetToHS]
    refine ⟨hlt, fun k h1 h2 ↦ mem_hsCoveredSet.mpr ⟨e, he, h1, h2⟩, ?_, ?_⟩
    · intro k hk hmem
      obtain ⟨e', he', h1, h2⟩ := mem_hsCoveredSet.mp hmem
      have hne : e' ≠ e := by
        intro heq
        subst heq
        omega
      rcases hHS e' he' e he hne with h | h
      · exact absurd h (not_lt_of_ge (by change e.1.1 ≤ e'.2.1; omega))
      · have hlt' : e.1.1 < e.2.1 := hlt
        exact absurd h (not_lt_of_ge (by change e'.1.1 ≤ e.2.1; omega))
    · intro k hk hmem
      obtain ⟨e', he', h1, h2⟩ := mem_hsCoveredSet.mp hmem
      have hne : e' ≠ e := by
        intro heq
        subst heq
        omega
      rcases hHS e' he' e he hne with h | h
      · have hlt' : e.1.1 < e.2.1 := hlt
        exact absurd h (not_lt_of_ge (by change e.1.1 ≤ e'.2.1; omega))
      · exact absurd h (not_lt_of_ge (by change e'.1.1 ≤ e.2.1; omega))
  apply Finset.Subset.antisymm _ hsub
  intro e he
  have hlt : e.1.1 < e.2.1 := (mem_subsetToHS.mp he).1
  have hk_lt : e.1.1 < n - 1 := by have := e.2.2; omega
  let k₀ : Fin (n - 1) := ⟨e.1.1, hk_lt⟩
  have hk₀_mem : k₀ ∈ hsCoveredSet n S := (mem_subsetToHS.mp he).2.1 k₀ le_rfl hlt
  obtain ⟨e', he', h1, h2⟩ := mem_hsCoveredSet.mp hk₀_mem
  have he'_mem : e' ∈ subsetToHS n (hsCoveredSet n S) := hsub he'
  by_cases heq : e = e'
  · rwa [heq]
  · rcases isHorizSeparated_iff.mp (isHorizSeparated_subsetToHS n (hsCoveredSet n S))
        e he e' he'_mem heq with h | h
    · have : e.2.1 < e'.1.1 := h
      dsimp [k₀] at h1
      omega
    · have : e'.2.1 < e.1.1 := h
      dsimp [k₀] at h2
      omega

private theorem hsCoveredSet_subsetToHS (n : ℕ) (A : Finset (Fin (n - 1))) :
    hsCoveredSet n (subsetToHS n A) = A := by
  ext k
  constructor
  · intro hk
    obtain ⟨e, he, h1, h2⟩ := mem_hsCoveredSet.mp hk
    exact (mem_subsetToHS.mp he).2.1 k h1 h2
  · intro hk
    have hk_lt : k.1 < n - 1 := k.2
    let L : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦
      a.1 ≤ k.1 ∧ ∀ t : Fin (n - 1), a.1 ≤ t.1 → t.1 ≤ k.1 → t ∈ A
    have hLne : L.Nonempty := ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_rfl, fun t h1 h2 ↦ by
        have ht : t = k := Fin.ext (le_antisymm h2 h1)
        rwa [ht]⟩⟩
    let i : Fin n := L.min' hLne
    have hiL := Finset.mem_filter.mp (Finset.min'_mem L hLne)
    let R : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦
      k.1 < b.1 ∧ ∀ t : Fin (n - 1), k.1 ≤ t.1 → t.1 < b.1 → t ∈ A
    have hRne : R.Nonempty := ⟨⟨k.1 + 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.lt_succ_self _, fun t h1 h2 ↦ by
        dsimp only at h2
        have ht : t = k := Fin.ext (by omega)
        rwa [ht]⟩⟩
    let j : Fin n := R.max' hRne
    have hjR := Finset.mem_filter.mp (Finset.max'_mem R hRne)
    refine mem_hsCoveredSet.mpr ⟨(i, j), ?_, hiL.2.1, hjR.2.1⟩
    rw [mem_subsetToHS]
    dsimp only
    refine ⟨Fin.lt_def.mpr (lt_of_le_of_lt hiL.2.1 hjR.2.1), fun t h1 h2 ↦ ?_, fun t ht htA ↦ ?_,
      fun t ht htA ↦ ?_⟩
    · by_cases htk : t.1 ≤ k.1
      · exact hiL.2.2 t h1 htk
      · exact hjR.2.2 t (by omega) h2
    · let a' : Fin n := ⟨t.1, by have := t.2; omega⟩
      have ha'L : a' ∈ L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a']; omega, fun u hu1 hu2 ↦ ?_⟩
        by_cases hut : u.1 = t.1
        · exact (Fin.ext hut).symm ▸ htA
        · exact hiL.2.2 u (by dsimp [a'] at hu1; omega) hu2
      have hle : i ≤ a' := Finset.min'_le L a' ha'L
      have : i.1 ≤ t.1 := hle
      omega
    · let b' : Fin n := ⟨j.1 + 1, by have := t.2; omega⟩
      have hb'R : b' ∈ R := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [b']; omega, fun u hu1 hu2 ↦ ?_⟩
        by_cases hut : u.1 = j.1
        · exact (Fin.ext (hut.trans ht.symm)).symm ▸ htA
        · exact hjR.2.2 u hu1 (by dsimp [b'] at hu2; omega)
      have hle : b' ≤ j := Finset.le_max' R b' hb'R
      have : j.1 + 1 ≤ j.1 := hle
      omega

/-- Bijection between horizontally separated `1`-subgraphs of `Combinatorics.decPerm n` and
subsets of `Fin (n - 1)`. -/
def horizSeparatedDecEquivSubset (n : ℕ) :
    horizSeparatedOneSubgraphs (Combinatorics.decPerm n) ≃ Finset (Fin (n - 1)) where
  toFun S := hsCoveredSet n S.1
  invFun A := ⟨subsetToHS n A, subsetToHS_mem_horizSeparated n A⟩
  left_inv S := Subtype.ext (subsetToHS_hsCoveredSet S.2)
  right_inv A := hsCoveredSet_subsetToHS n A

@[simp]
theorem horizSeparatedDecEquivSubset_apply (n : ℕ)
    (S : horizSeparatedOneSubgraphs (Combinatorics.decPerm n)) :
    horizSeparatedDecEquivSubset n S = hsCoveredSet n S.1 := by
  rfl

@[simp]
theorem horizSeparatedDecEquivSubset_symm_apply (n : ℕ) (A : Finset (Fin (n - 1))) :
    ((horizSeparatedDecEquivSubset n).symm A).1 = subsetToHS n A := by
  rfl

/-- There are exactly `2 ^ (n - 1)` horizontally separated `1`-subgraphs of
`Combinatorics.decPerm n`. -/
theorem card_horizSeparatedOneSubgraphs_decPerm (n : ℕ) :
    (horizSeparatedOneSubgraphs (Combinatorics.decPerm n)).card = 2 ^ (n - 1) := by
  rw [← Fintype.card_coe (horizSeparatedOneSubgraphs (Combinatorics.decPerm n)),
    Fintype.card_congr (horizSeparatedDecEquivSubset n), Fintype.card_finset, Fintype.card_fin]

/-! ### `P₂`-free `1`-subgraphs, inversion partitions, and Bell numbers -/

/-- A set partition `P` of `Fin n` is an inversion partition for `π` when in every part `B`, the
minimum element `m` forms an inversion `(m, x) ∈ invSet π` with every other `x ∈ B`. -/
def IsInvPartition {n : ℕ} (π : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B (hB : B ∈ P.parts), ∀ x ∈ B, x ≠ B.min' (P.nonempty_of_mem_parts hB) →
    (B.min' (P.nonempty_of_mem_parts hB), x) ∈ invSet π

/-- Definitional unfolding of `IsInvPartition`. -/
theorem isInvPartition_def {n : ℕ} (π : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsInvPartition π P =
      ∀ B (hB : B ∈ P.parts), ∀ x ∈ B, x ≠ B.min' (P.nonempty_of_mem_parts hB) →
        (B.min' (P.nonempty_of_mem_parts hB), x) ∈ invSet π := by
  rfl

/-- Characterization of `IsInvPartition`. -/
@[simp]
theorem isInvPartition_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    IsInvPartition π P ↔
      ∀ B (hB : B ∈ P.parts), ∀ x ∈ B, x ≠ B.min' (P.nonempty_of_mem_parts hB) →
        (B.min' (P.nonempty_of_mem_parts hB), x) ∈ invSet π := by
  rfl

/-- Edge set connecting the minimum element of each part of `P` to all other elements of that
part. -/
def partitionToSub {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset (Fin n × Fin n) :=
  P.parts.attach.biUnion fun B ↦
    let m := B.1.min' (P.nonempty_of_mem_parts B.2)
    (B.1.erase m).image fun x ↦ (m, x)

/-- Definitional unfolding of `partitionToSub`. -/
theorem partitionToSub_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionToSub P =
      P.parts.attach.biUnion fun B ↦
        let m := B.1.min' (P.nonempty_of_mem_parts B.2)
        (B.1.erase m).image fun x ↦ (m, x) := by
  rfl

/-- Membership characterization for `partitionToSub`. -/
@[simp]
theorem mem_partitionToSub {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {e : Fin n × Fin n} :
    e ∈ partitionToSub P ↔
      ∃ (B : Finset (Fin n)) (hB : B ∈ P.parts),
        e.1 = B.min' (P.nonempty_of_mem_parts hB) ∧ e.2 ∈ B ∧ e.2 ≠ e.1 := by
  rw [partitionToSub_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨B, hB⟩, _, he⟩
    rw [Finset.mem_image] at he
    obtain ⟨x, hx, hxe⟩ := he
    rw [Finset.mem_erase] at hx
    rcases e with ⟨a, b⟩
    simp only [Prod.mk.injEq] at hxe
    rcases hxe with ⟨rfl, rfl⟩
    exact ⟨B, hB, rfl, hx.2, hx.1⟩
  · rintro ⟨B, hB, h1, h2, hne⟩
    refine ⟨⟨B, hB⟩, Finset.mem_attach _ _, Finset.mem_image.mpr
      ⟨e.2, Finset.mem_erase.mpr ⟨h1 ▸ hne, h2⟩, Prod.ext h1.symm rfl⟩⟩

private theorem partitionToSub_mem_p2Free {n : ℕ} {π : Equiv.Perm (Fin n)}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsInvPartition π P) :
    partitionToSub P ∈ p2FreeOneSubgraphs π := by
  rw [mem_p2FreeOneSubgraphs, isOneSubgraph_iff, isP2Free_iff]
  refine ⟨⟨fun e he ↦ ?_, fun i ↦ ?_⟩, fun i j k hij _ ⟨hij_mem, hjk_mem⟩ ↦ ?_⟩
  · rcases e with ⟨a, b⟩
    obtain ⟨B, hB, h1, h2, hne⟩ := mem_partitionToSub.mp he
    dsimp only at h1 h2 hne
    subst h1
    exact hP B hB b h2 hne
  · rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    obtain ⟨B₁, hB₁, h1₁, h2₁, _⟩ := mem_partitionToSub.mp h₁.1
    obtain ⟨B₂, hB₂, h1₂, h2₂, _⟩ := mem_partitionToSub.mp h₂.1
    have hBeq : B₁ = B₂ := P.eq_of_mem_parts hB₁ hB₂ (h₁.2 ▸ h2₁) (h₂.2 ▸ h2₂)
    subst hBeq
    exact Prod.ext (h1₁.trans h1₂.symm) (h₁.2.trans h₂.2.symm)
  · obtain ⟨B₁, hB₁, h1₁, h2₁, _⟩ := mem_partitionToSub.mp hij_mem
    obtain ⟨B₂, hB₂, h1₂, _, _⟩ := mem_partitionToSub.mp hjk_mem
    have hjB₂ : j ∈ B₂ := by
      dsimp only at h1₂
      rw [h1₂]
      exact Finset.min'_mem B₂ (P.nonempty_of_mem_parts hB₂)
    have hBeq : B₁ = B₂ := P.eq_of_mem_parts hB₁ hB₂ h2₁ hjB₂
    subst hBeq
    exact ne_of_lt hij (h1₁.trans h1₂.symm)

private def p2FreeRoots {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun m : Fin n ↦ ∀ j : Fin n, (j, m) ∉ S

private def p2FreePart {n : ℕ} (S : Finset (Fin n × Fin n)) (m : Fin n) : Finset (Fin n) :=
  insert m (Finset.univ.filter fun x : Fin n ↦ (m, x) ∈ S)

private theorem mem_p2FreePart {n : ℕ} {S : Finset (Fin n × Fin n)} {m x : Fin n} :
    x ∈ p2FreePart S m ↔ x = m ∨ (m, x) ∈ S := by
  simp [p2FreePart]

private theorem min'_p2FreePart {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)}
    (hS : IsOneSubgraph π S) (m : Fin n)
    (hne : (p2FreePart S m).Nonempty) :
    (p2FreePart S m).min' hne = m := by
  apply le_antisymm
  · exact Finset.min'_le _ m (mem_p2FreePart.mpr (Or.inl rfl))
  · apply Finset.le_min'
    intro x hx
    rcases mem_p2FreePart.mp hx with rfl | hmx
    · exact le_rfl
    · exact le_of_lt (hS.lt_of_mem hmx)

private def p2FreeToPartition {n : ℕ} {π : Equiv.Perm (Fin n)}
    (S : Finset (Fin n × Fin n)) (hS : S ∈ p2FreeOneSubgraphs π) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique ((p2FreeRoots S).image (p2FreePart S))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      have hOne : IsOneSubgraph π S := (mem_p2FreeOneSubgraphs.mp hS).1
      have hP2 : IsP2Free S := (mem_p2FreeOneSubgraphs.mp hS).2
      have huniq : ∀ m₁ ∈ p2FreeRoots S, ∀ m₂ ∈ p2FreeRoots S,
          a ∈ p2FreePart S m₁ → a ∈ p2FreePart S m₂ → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ ha₁ ha₂
        have hr₁ := (Finset.mem_filter.mp hm₁).2
        have hr₂ := (Finset.mem_filter.mp hm₂).2
        rcases mem_p2FreePart.mp ha₁ with rfl | h1
        · rcases mem_p2FreePart.mp ha₂ with rfl | h2
          · rfl
          · exact absurd h2 (hr₁ m₂)
        · rcases mem_p2FreePart.mp ha₂ with rfl | h2
          · exact absurd h1 (hr₂ m₁)
          · exact hOne.eq_of_mem h1 h2
      by_cases har : a ∈ p2FreeRoots S
      · refine ⟨p2FreePart S a, ⟨Finset.mem_image_of_mem _ har,
          mem_p2FreePart.mpr (Or.inl rfl)⟩, fun B ⟨hB, haB⟩ ↦ ?_⟩
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
        rw [huniq m hm a har haB (mem_p2FreePart.mpr (Or.inl rfl))]
      · simp only [p2FreeRoots, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          Classical.not_not] at har
        obtain ⟨m, hma⟩ := har
        have hmr : m ∈ p2FreeRoots S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hjm ↦ ?_⟩
          exact isP2Free_iff.mp hP2 j m a (hOne.lt_of_mem hjm) (hOne.lt_of_mem hma) ⟨hjm, hma⟩
        refine ⟨p2FreePart S m, ⟨Finset.mem_image_of_mem _ hmr,
          mem_p2FreePart.mpr (Or.inr hma)⟩, fun B ⟨hB, haB⟩ ↦ ?_⟩
        obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hB
        rw [huniq m' hm' m hmr haB (mem_p2FreePart.mpr (Or.inr hma))])
    (by
      intro hmem
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
      have : m ∈ (∅ : Finset (Fin n)) := hm ▸ mem_p2FreePart.mpr (Or.inl rfl)
      exact Finset.notMem_empty m this)

private theorem isInvPartition_p2FreeToPartition {n : ℕ} {π : Equiv.Perm (Fin n)}
    (S : Finset (Fin n × Fin n)) (hS : S ∈ p2FreeOneSubgraphs π) :
    IsInvPartition π (p2FreeToPartition S hS) := by
  have hOne : IsOneSubgraph π S := (mem_p2FreeOneSubgraphs.mp hS).1
  intro B hB x hx hne
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hB
  have hmin : (p2FreePart S m).min' ((p2FreeToPartition S hS).nonempty_of_mem_parts hB) = m :=
    min'_p2FreePart hOne m _
  rw [hmin] at hne ⊢
  rcases mem_p2FreePart.mp hx with rfl | hmx
  · exact absurd rfl hne
  · exact hOne.subset_invSet hmx

private theorem partitionToSub_p2FreeToPartition {n : ℕ} {π : Equiv.Perm (Fin n)}
    (S : Finset (Fin n × Fin n)) (hS : S ∈ p2FreeOneSubgraphs π) :
    partitionToSub (p2FreeToPartition S hS) = S := by
  have hOne : IsOneSubgraph π S := (mem_p2FreeOneSubgraphs.mp hS).1
  have hP2 : IsP2Free S := (mem_p2FreeOneSubgraphs.mp hS).2
  ext ⟨a, b⟩
  rw [mem_partitionToSub]
  constructor
  · rintro ⟨B, hB, h1, h2, hne⟩
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hB
    have hmin : (p2FreePart S m).min' ((p2FreeToPartition S hS).nonempty_of_mem_parts hB) = m :=
      min'_p2FreePart hOne m _
    have ham : a = m := h1.trans hmin
    subst ham
    rcases mem_p2FreePart.mp h2 with hbm | hmb
    · exact absurd hbm hne
    · exact hmb
  · intro hab
    have har : a ∈ p2FreeRoots S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hja ↦ ?_⟩
      exact isP2Free_iff.mp hP2 j a b (hOne.lt_of_mem hja) (hOne.lt_of_mem hab) ⟨hja, hab⟩
    have hB : p2FreePart S a ∈ (p2FreeToPartition S hS).parts := Finset.mem_image_of_mem _ har
    refine ⟨p2FreePart S a, hB, (min'_p2FreePart hOne a _).symm,
      mem_p2FreePart.mpr (Or.inr hab), ne_of_gt (hOne.lt_of_mem hab)⟩

private theorem p2FreeToPartition_partitionToSub {n : ℕ} {π : Equiv.Perm (Fin n)}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsInvPartition π P) :
    p2FreeToPartition (partitionToSub P) (partitionToSub_mem_p2Free hP) = P := by
  apply Finpartition.ext
  ext B
  change B ∈ (p2FreeRoots (partitionToSub P)).image (p2FreePart (partitionToSub P)) ↔ B ∈ P.parts
  have hroot : ∀ m : Fin n, m ∈ p2FreeRoots (partitionToSub P) ↔
      ∃ (C : Finset (Fin n)) (hC : C ∈ P.parts), m = C.min' (P.nonempty_of_mem_parts hC) := by
    intro m
    simp only [p2FreeRoots, Finset.mem_filter, Finset.mem_univ, true_and, mem_partitionToSub]
    constructor
    · intro hm
      obtain ⟨C, hC, hmC⟩ := P.exists_mem (Finset.mem_univ m)
      refine ⟨C, hC, ?_⟩
      by_contra hne
      exact hm (C.min' (P.nonempty_of_mem_parts hC)) ⟨C, hC, rfl, hmC, hne⟩
    · rintro ⟨C, hC, rfl⟩ j ⟨C', hC', h1, h2, hne⟩
      have hCeq : C = C' :=
        P.eq_of_mem_parts hC hC' (Finset.min'_mem C (P.nonempty_of_mem_parts hC)) h2
      subst hCeq
      exact hne h1.symm
  have hpart : ∀ (C : Finset (Fin n)) (hC : C ∈ P.parts),
      p2FreePart (partitionToSub P) (C.min' (P.nonempty_of_mem_parts hC)) = C := by
    intro C hC
    ext x
    rw [mem_p2FreePart, mem_partitionToSub]
    constructor
    · rintro (rfl | ⟨C', hC', h1, hxC', _⟩)
      · exact Finset.min'_mem C (P.nonempty_of_mem_parts hC)
      · have hminC' : C.min' (P.nonempty_of_mem_parts hC) ∈ C' := by
          dsimp only at h1
          rw [h1]
          exact Finset.min'_mem C' (P.nonempty_of_mem_parts hC')
        have hCeq : C = C' := P.eq_of_mem_parts hC hC'
          (Finset.min'_mem C (P.nonempty_of_mem_parts hC)) hminC'
        rwa [hCeq]
    · intro hxC
      by_cases hxeq : x = C.min' (P.nonempty_of_mem_parts hC)
      · exact Or.inl hxeq
      · exact Or.inr ⟨C, hC, rfl, hxC, hxeq⟩
  constructor
  · intro hB
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C, hC, rfl⟩ := (hroot m).mp hm
    rwa [hpart C hC]
  · intro hB
    refine Finset.mem_image.mpr ⟨B.min' (P.nonempty_of_mem_parts hB),
      (hroot _).mpr ⟨B, hB, rfl⟩, hpart B hB⟩

/-- Explicit bijection between `P₂`-free `1`-subgraphs of `G_π` and inversion partitions of `Fin n`
for any permutation `π`. -/
def p2FreeEquivInvFinpartition {n : ℕ} (π : Equiv.Perm (Fin n)) :
    p2FreeOneSubgraphs π ≃
      { P : Finpartition (Finset.univ : Finset (Fin n)) // IsInvPartition π P } where
  toFun S := ⟨p2FreeToPartition S.1 S.2, isInvPartition_p2FreeToPartition S.1 S.2⟩
  invFun P := ⟨partitionToSub P.1, partitionToSub_mem_p2Free P.2⟩
  left_inv S := Subtype.ext (partitionToSub_p2FreeToPartition S.1 S.2)
  right_inv P := Subtype.ext (p2FreeToPartition_partitionToSub P.2)

@[simp]
theorem p2FreeEquivInvFinpartition_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (P : { P : Finpartition (Finset.univ : Finset (Fin n)) // IsInvPartition π P }) :
    ((p2FreeEquivInvFinpartition π).symm P).1 = partitionToSub P.1 := by
  rfl

/-- Parts of the partition associated to a `P₂`-free `1`-subgraph `S` are `{m} ∪ {x | (m, x) ∈ S}`
for each vertex `m` with no incoming left-arc in `S`. -/
theorem mem_parts_p2FreeEquivInvFinpartition {n : ℕ} (π : Equiv.Perm (Fin n))
    (S : p2FreeOneSubgraphs π) (B : Finset (Fin n)) :
    B ∈ (p2FreeEquivInvFinpartition π S).1.parts ↔
      ∃ m : Fin n, (∀ j : Fin n, (j, m) ∉ S.1) ∧
        B = insert m (Finset.univ.filter fun x : Fin n ↦ (m, x) ∈ S.1) := by
  change B ∈ (p2FreeRoots S.1).image (p2FreePart S.1) ↔ _
  simp [p2FreeRoots, p2FreePart, eq_comm]

/-- Every set partition of `Fin n` is an inversion partition for `Combinatorics.decPerm n`. -/
theorem isInvPartition_decPerm {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsInvPartition (Combinatorics.decPerm n) P := by
  intro B hB x hx hne
  rw [mem_invSet_decPerm]
  exact lt_of_le_of_ne (Finset.min'_le B x hx) hne.symm

/-- Bijection between `P₂`-free `1`-subgraphs of `Combinatorics.decPerm n` and all set partitions
of `Fin n`. -/
def p2FreeDecEquivFinpartition (n : ℕ) :
    p2FreeOneSubgraphs (Combinatorics.decPerm n) ≃
      Finpartition (Finset.univ : Finset (Fin n)) :=
  (p2FreeEquivInvFinpartition (Combinatorics.decPerm n)).trans
    (Equiv.subtypeUnivEquiv isInvPartition_decPerm)

@[simp]
theorem p2FreeDecEquivFinpartition_symm_apply (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ((p2FreeDecEquivFinpartition n).symm P).1 = partitionToSub P := by
  rfl

/-- The number of `P₂`-free `1`-subgraphs of `Combinatorics.decPerm n` is the `n`-th Bell number
`Nat.bell n`. -/
theorem card_p2FreeOneSubgraphs_decPerm (n : ℕ) :
    (p2FreeOneSubgraphs (Combinatorics.decPerm n)).card = Nat.bell n := by
  rw [← Fintype.card_coe (p2FreeOneSubgraphs (Combinatorics.decPerm n)),
    Fintype.card_congr (p2FreeDecEquivFinpartition n),
    Finpartition.card_finpartition, Finset.card_univ, Fintype.card_fin]

/-- Combined cardinality bounds for `Combinatorics.decPerm n`:
`2 ^ (n - 1) ≤ |mvpFibre (decPerm n)| ≤ Nat.bell n ≤ n!`. -/
theorem card_mvpFibre_decPerm_bounds (n : ℕ) :
    2 ^ (n - 1) ≤ (Combinatorics.mvpFibre (Combinatorics.decPerm n)).card ∧
      (Combinatorics.mvpFibre (Combinatorics.decPerm n)).card ≤ Nat.bell n ∧
      Nat.bell n ≤ n.factorial := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_horizSeparatedOneSubgraphs_decPerm n]
    exact card_horizSeparated_le_card_mvpFibre (Combinatorics.decPerm n)
  · rw [← card_p2FreeOneSubgraphs_decPerm n]
    exact card_mvpFibre_le_card_p2Free (Combinatorics.decPerm n)
  · rw [← card_p2FreeOneSubgraphs_decPerm n, ← card_oneSubgraphs_decPerm n,
      p2FreeOneSubgraphs_def]
    exact Finset.card_le_card (Finset.filter_subset _ _)

/-! ### Complete split permutations `splitLeftPerm`, `splitLeftTwoPerm`, and Conjecture 6.1 -/

/-- The left-clique complete split permutation `\overline{split}^{m, n}` on `Fin (m + n)`:
places `m + n - 1, …, m` first in decreasing order, followed by `0, …, m - 1` in increasing
order. -/
def splitLeftPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) where
  toFun i :=
    if h : i.1 < n then ⟨m + n - 1 - i.1, by omega⟩ else ⟨i.1 - n, by have := i.2; omega⟩
  invFun v :=
    if h : v.1 < m then ⟨n + v.1, by omega⟩ else ⟨m + n - 1 - v.1, by have := v.2; omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases hi : i.1 < n
    · have hnot : ¬ m + n - 1 - i.1 < m := by omega
      simp [hi, hnot]
      omega
    · have hlt : i.1 - n < m := by have := i.2; omega
      simp [hi, hlt]
      omega
  right_inv v := by
    ext
    dsimp only
    by_cases hv : v.1 < m
    · have hnot : ¬ n + v.1 < n := by omega
      simp [hv, hnot]
    · have hlt : m + n - 1 - v.1 < n := by have := v.2; omega
      simp [hv, hlt]
      have := v.2
      omega

theorem splitLeftPerm_apply_of_lt {m n : ℕ} {i : Fin (m + n)} (hi : i.1 < n) :
    (splitLeftPerm m n i).1 = m + n - 1 - i.1 := by
  simp [splitLeftPerm, hi]

theorem splitLeftPerm_apply_of_ge {m n : ℕ} {i : Fin (m + n)} (hi : n ≤ i.1) :
    (splitLeftPerm m n i).1 = i.1 - n := by
  simp [splitLeftPerm, not_lt_of_ge hi]

/-- The inversion set of `splitLeftPerm m n` is the complete split graph `S_{m, n}` with clique
`{0, …, n - 1}`, independent set `{n, …, m + n - 1}`, and all cross-edges. -/
theorem invSet_splitLeftPerm {m n : ℕ} {i j : Fin (m + n)} :
    (i, j) ∈ invSet (splitLeftPerm m n) ↔ i < j ∧ i.1 < n := by
  rw [mem_invSet]
  constructor
  · rintro ⟨hij, hgt⟩
    refine ⟨hij, ?_⟩
    by_contra hge
    push Not at hge
    have hjge : n ≤ j.1 := le_trans hge (le_of_lt hij)
    rw [Fin.lt_def, splitLeftPerm_apply_of_ge hjge, splitLeftPerm_apply_of_ge hge] at hgt
    have hij' : i.1 < j.1 := hij
    omega
  · rintro ⟨hij, hin⟩
    refine ⟨hij, ?_⟩
    rw [Fin.lt_def, splitLeftPerm_apply_of_lt hin]
    have hij' : i.1 < j.1 := hij
    by_cases hjn : j.1 < n
    · rw [splitLeftPerm_apply_of_lt hjn]
      omega
    · rw [splitLeftPerm_apply_of_ge (le_of_not_gt hjn)]
      have := j.2
      omega

/-- The inversion set of `Combinatorics.splitRightPerm m n` is the complete split graph `S_{m, n}`
with independent set `{0, …, m - 1}`, clique `{m, …, m + n - 1}`, and all cross-edges. -/
theorem invSet_splitRightPerm {m n : ℕ} {i j : Fin (m + n)} :
    (i, j) ∈ invSet (Combinatorics.splitRightPerm m n) ↔ i < j ∧ m ≤ j.1 := by
  rw [mem_invSet]
  constructor
  · rintro ⟨hij, hgt⟩
    refine ⟨hij, ?_⟩
    by_contra hlt
    push Not at hlt
    have hilt : i.1 < m := lt_trans hij hlt
    rw [Fin.lt_def, Combinatorics.splitRightPerm_apply_of_lt hlt,
      Combinatorics.splitRightPerm_apply_of_lt hilt] at hgt
    have hij' : i.1 < j.1 := hij
    omega
  · rintro ⟨hij, hjm⟩
    refine ⟨hij, ?_⟩
    rw [Fin.lt_def, Combinatorics.splitRightPerm_apply_of_ge hjm]
    have hij' : i.1 < j.1 := hij
    by_cases him : i.1 < m
    · rw [Combinatorics.splitRightPerm_apply_of_lt him]
      have := j.2
      omega
    · rw [Combinatorics.splitRightPerm_apply_of_ge (le_of_not_gt him)]
      have := j.2
      omega

/-- The split permutation `\overline{split}^{2, n - 2}` directly on `Fin n` (`n ≥ 2`). -/
def splitLeftTwoPerm (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.1 < n - 2 then ⟨n - 1 - i.1, by omega⟩ else ⟨i.1 - (n - 2), by have := i.2; omega⟩
  invFun v :=
    if h : v.1 < 2 then ⟨n - 2 + v.1, by omega⟩ else ⟨n - 1 - v.1, by have := v.2; omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases hi : i.1 < n - 2
    · have hnot : ¬ n - 1 - i.1 < 2 := by omega
      simp [hi, hnot]
      omega
    · have hlt : i.1 - (n - 2) < 2 := by have := i.2; omega
      simp [hi, hlt]
      omega
  right_inv v := by
    ext
    dsimp only
    by_cases hv : v.1 < 2
    · have hnot : ¬ n - 2 + v.1 < n - 2 := by omega
      simp [hv, hnot]
    · have hlt : n - 1 - v.1 < n - 2 := by have := v.2; omega
      simp [hv, hlt]
      have := v.2
      omega

theorem splitLeftTwoPerm_apply_of_lt {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : i.1 < n - 2) :
    (splitLeftTwoPerm n hn i).1 = n - 1 - i.1 := by
  simp [splitLeftTwoPerm, hi]

theorem splitLeftTwoPerm_apply_of_ge {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : n - 2 ≤ i.1) :
    (splitLeftTwoPerm n hn i).1 = i.1 - (n - 2) := by
  simp [splitLeftTwoPerm, not_lt_of_ge hi]

/-- `splitLeftTwoPerm n hn` is conjugate to `splitLeftPerm 2 (n - 2)` via `finCongr`. -/
theorem splitLeftTwoPerm_eq_permCongr (n : ℕ) (hn : 2 ≤ n) :
    splitLeftTwoPerm n hn =
      (finCongr (by omega : 2 + (n - 2) = n)).permCongr (splitLeftPerm 2 (n - 2)) := by
  ext i
  have hi_lt := i.2
  dsimp [splitLeftTwoPerm, splitLeftPerm]
  by_cases hi : i.1 < n - 2
  · simp [hi]
    omega
  · simp [hi]

/-- The inversion set of `splitLeftTwoPerm n hn` is the complete graph minus the edge
`(n - 2, n - 1)`. -/
theorem invSet_splitLeftTwoPerm {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} :
    (i, j) ∈ invSet (splitLeftTwoPerm n hn) ↔ i < j ∧ ¬ (i.1 = n - 2 ∧ j.1 = n - 1) := by
  rw [mem_invSet]
  dsimp only
  have hi2 := i.2
  have hj2 := j.2
  constructor
  · rintro ⟨hij, hgt⟩
    refine ⟨hij, ?_⟩
    rintro ⟨hi, hj⟩
    rw [Fin.lt_def, splitLeftTwoPerm_apply_of_ge hn (by omega),
      splitLeftTwoPerm_apply_of_ge hn (by omega)] at hgt
    omega
  · rintro ⟨hij, hne⟩
    refine ⟨hij, ?_⟩
    have hij' : i.1 < j.1 := hij
    have hin : i.1 < n - 2 := by omega
    rw [Fin.lt_def, splitLeftTwoPerm_apply_of_lt hn hin]
    by_cases hjn : j.1 < n - 2
    · rw [splitLeftTwoPerm_apply_of_lt hn hjn]
      omega
    · rw [splitLeftTwoPerm_apply_of_ge hn (le_of_not_gt hjn)]
      omega

/-- The inversion set of `Combinatorics.splitRightTwoPerm n hn` is the complete graph minus the
edge `(0, 1)`. -/
theorem invSet_splitRightTwoPerm {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} :
    (i, j) ∈ invSet (Combinatorics.splitRightTwoPerm n hn) ↔
      i < j ∧ ¬ (i.1 = 0 ∧ j.1 = 1) := by
  let e : Fin (2 + (n - 2)) ≃ Fin n := finCongr (by omega)
  have hcongr := Combinatorics.splitRightTwoPerm_eq_permCongr n hn
  have hmem : (i, j) ∈ invSet (Combinatorics.splitRightTwoPerm n hn) ↔
      (e.symm i, e.symm j) ∈ invSet (Combinatorics.splitRightPerm 2 (n - 2)) := by
    rw [mem_invSet, mem_invSet, hcongr]
    simp only [Equiv.permCongr_apply, Fin.lt_def, e, finCongr_apply, finCongr_symm,
      Fin.val_cast]
  rw [hmem, invSet_splitRightPerm]
  simp only [Fin.lt_def, e, finCongr_symm, finCongr_apply, Fin.val_cast]
  omega

/-- For `m = 1`, `Combinatorics.splitRightPerm 1 n` coincides with `Combinatorics.decPerm (1 + n)`.
-/
theorem splitRightPerm_one_left (n : ℕ) :
    Combinatorics.splitRightPerm 1 n = Combinatorics.decPerm (1 + n) := by
  ext i
  rw [Combinatorics.decPerm_apply]
  by_cases hi : i.1 < 1
  · rw [Combinatorics.splitRightPerm_apply_of_lt hi]
    omega
  · rw [Combinatorics.splitRightPerm_apply_of_ge (le_of_not_gt hi)]

/-- For `m = 1`, `splitLeftPerm 1 n` coincides with `Combinatorics.decPerm (1 + n)`. -/
theorem splitLeftPerm_one_left (n : ℕ) :
    splitLeftPerm 1 n = Combinatorics.decPerm (1 + n) := by
  ext i
  rw [Combinatorics.decPerm_apply]
  by_cases hi : i.1 < n
  · rw [splitLeftPerm_apply_of_lt hi]
  · rw [splitLeftPerm_apply_of_ge (le_of_not_gt hi)]
    have := i.2
    omega

/-- For `n = 1`, `Combinatorics.splitRightPerm m 1` has a star inversion set centered at
`Fin.last m`. -/
theorem invSet_splitRightPerm_one_right {m : ℕ} {i j : Fin (m + 1)} :
    (i, j) ∈ invSet (Combinatorics.splitRightPerm m 1) ↔
      i ≠ Fin.last m ∧ j = Fin.last m := by
  rw [invSet_splitRightPerm]
  have hi2 := i.2
  have hj2 := j.2
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_last]
  omega

/-- For `n = 1`, the inversion graph of `Combinatorics.splitRightPerm m 1` is the star graph
centered at `Fin.last m`. -/
theorem inversionGraph_splitRightPerm_one_right {m : ℕ} {u v : Fin (m + 1)} :
    (SimpleGraph.inversionGraph (Combinatorics.splitRightPerm m 1)).Adj u v ↔
      (u = Fin.last m ∧ v ≠ Fin.last m) ∨ (v = Fin.last m ∧ u ≠ Fin.last m) := by
  rw [inversionGraph_adj_iff_mem_invSet, invSet_splitRightPerm_one_right,
    invSet_splitRightPerm_one_right]
  tauto

/-- For `n = 1`, `splitLeftPerm m 1` has a star inversion set centered at `0 : Fin (m + 1)`. -/
theorem invSet_splitLeftPerm_one_right {m : ℕ} {i j : Fin (m + 1)} :
    (i, j) ∈ invSet (splitLeftPerm m 1) ↔ i = 0 ∧ j ≠ 0 := by
  rw [invSet_splitLeftPerm]
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_zero]
  omega

/-- For `n = 1`, the inversion graph of `splitLeftPerm m 1` is the star graph centered at
`0 : Fin (m + 1)`. -/
theorem inversionGraph_splitLeftPerm_one_right {m : ℕ} {u v : Fin (m + 1)} :
    (SimpleGraph.inversionGraph (splitLeftPerm m 1)).Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by
  rw [inversionGraph_adj_iff_mem_invSet, invSet_splitLeftPerm_one_right,
    invSet_splitLeftPerm_one_right]

/-- For `π = 3421 = splitRightTwoPerm 4`, the non-matching `1`-subgraph `S = {(0, 2), (0, 3)}` is
valid and maps under `subToPF` to `![0, 0, 0, 1]` (`1`-indexed `(1, 1, 1, 2)`). -/
theorem example_valid_nonmatching_splitRightTwoPerm_four :
    let π := Combinatorics.splitRightTwoPerm 4 (by decide)
    IsValidOneSubgraph π {(0, 2), (0, 3)} ∧
      subToPF π {(0, 2), (0, 3)} = ![0, 0, 0, 1] := by
  let π := Combinatorics.splitRightTwoPerm 4 (by decide)
  have hpi : ⇑π = (![2, 3, 1, 0] : Fin 4 → Fin 4) := by
    funext i
    have hcongr := Combinatorics.splitRightTwoPerm_eq_permCongr 4 (by decide)
    have hval : (π i).1 = (Combinatorics.splitRightPerm 2 2
        ((finCongr (by decide : 2 + 2 = 4)).symm i)).1 := by
      change (Combinatorics.splitRightTwoPerm 4 (by decide) i).1 = _
      rw [hcongr]
      simp
    fin_cases i
    · apply Fin.ext; rw [hval, Combinatorics.splitRightPerm_apply_of_lt (by decide)]; rfl
    · apply Fin.ext; rw [hval, Combinatorics.splitRightPerm_apply_of_lt (by decide)]; rfl
    · apply Fin.ext; rw [hval, Combinatorics.splitRightPerm_apply_of_ge (by decide)]; rfl
    · apply Fin.ext; rw [hval, Combinatorics.splitRightPerm_apply_of_ge (by decide)]; rfl
  have h1 : IsOneSubgraph π {(0, 2), (0, 3)} := by
    rw [isOneSubgraph_iff]
    refine ⟨?_, by decide⟩
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rw [invSet_splitRightTwoPerm] <;> decide
  have hpf : subToPF π {(0, 2), (0, 3)} = ![0, 0, 0, 1] := by
    have hp0 : π 0 = 2 := by rw [hpi]; rfl
    have hp1 : π 1 = 3 := by rw [hpi]; rfl
    have hp2 : π 2 = 1 := by rw [hpi]; rfl
    have hp3 : π 3 = 0 := by rw [hpi]; rfl
    funext c
    fin_cases c
    · simpa [hp3] using subToPF_apply_of_mem h1 (j := 0) (i := 3) (by decide)
    · simpa [hp2] using subToPF_apply_of_mem h1 (j := 0) (i := 2) (by decide)
    · simpa [hp0] using
        subToPF_apply_of_not_mem (π := π) (S := {(0, 2), (0, 3)}) (i := 0) (by decide)
    · simpa [hp1] using
        subToPF_apply_of_not_mem (π := π) (S := {(0, 2), (0, 3)}) (i := 1) (by decide)
  let g : Fin 5 → Fin 4 → Option (Fin 4) := ![
    ![none, none, none, none],
    ![some 0, none, none, none],
    ![some 1, some 0, none, none],
    ![some 2, some 0, some 1, none],
    ![some 2, some 3, some 1, some 0]
  ]
  refine ⟨?_, hpf⟩
  rw [isValidOneSubgraph_iff, hpf]
  refine ⟨h1, mvpOutcome?_eq_some_of_trace g (by decide)
    (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide)
    (fun s ↦ by rw [hpi]; fin_cases s <;> decide)⟩

/-- Conditional consequence of `Combinatorics.MvpLargestFibreConjecture`: for every `n ≥ 6`,
`splitRightTwoPerm n` has at least as large an MVP fibre as `decPerm n`. -/
theorem card_mvpFibre_decPerm_le_splitRightTwoPerm_of_conjecture
    (h : Combinatorics.MvpLargestFibreConjecture) {n : ℕ} (hn : 6 ≤ n) :
    (Combinatorics.mvpFibre (Combinatorics.decPerm n)).card ≤
      (Combinatorics.mvpFibre (Combinatorics.splitRightTwoPerm n (by omega))).card :=
  Combinatorics.card_mvpFibre_le_of_mvpLargestFibreConjecture h hn (Combinatorics.decPerm n)

/-- Sharpness of the threshold `n ≥ 6` in `Combinatorics.MvpLargestFibreConjecture` at `n = 3`:
`splitRightTwoPerm 3` has strictly smaller MVP fibre cardinality than `decPerm 3`. -/
theorem card_mvpFibre_splitRightTwoPerm_lt_decPerm_three_sharpness :
    (Combinatorics.mvpFibre (Combinatorics.splitRightTwoPerm 3 (by decide))).card <
      (Combinatorics.mvpFibre (Combinatorics.decPerm 3)).card :=
  Combinatorics.card_mvpFibre_splitRightTwoPerm_lt_decPerm_three

end Papers.arxiv_2309_11788
