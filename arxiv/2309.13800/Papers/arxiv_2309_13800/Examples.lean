module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mircea Marin, Temur Kutsia, Cleo Pau,
   Mikheil Rukhaia, "Enumerating All Maximal Clique-Partitions of an Undirected Graph",
   arXiv:2309.13800, https://arxiv.org/abs/2309.13800, DOI: https://doi.org/10.4204/EPTCS.389.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13800.Algorithm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Benchmark Graph Families (`H_n`, `G_{m,n}`) and Worked Examples (`empi`, `ex:dumbo`)

This module formalizes the remaining benchmark graph families from Section 7 (`sect:complexity`) and
the worked search-tree examples from Sections 2–4 of Marin, Kutsia, Pau, and Rukhaia,
*Enumerating All Maximal Clique-Partitions of an Undirected Graph* (`arXiv:2309.13800`, EPTCS 389,
2023):

1. **Benchmark family `H_n`**: `hnGraph n` (`4n` vertices, `2n` shared vertices, 3 maximal cliques),
   proved to have `4 ^ n - 2 ^ (n + 1) + 2` maximal clique-partitions for `n ≥ 2`, with tabulated
   values for `H_4, ..., H_{10}` and the counterexample `H11_count_ne_paper_table`.
2. **Benchmark family `G_{m,n}`**: `gmnGraph m n` (`m + n - 1` vertices, `n` maximal cliques of
   size `m`), proved via `isMaximalCliqueEnum_gmnGraph` and evaluated on concrete instances using
   `enumerateMCP_length_eq_card`.
3. **Example 1 (`empi`)**: 6-vertex graph `empiGraph` with 4 maximal cliques, 2 shared vertices
   `[3, 0]` (`[x_4, x_1]`), 6 unpruned leaves, and 3 maximal clique-partitions.
4. **Examples 2 and 3 (`ex:dumbo`)**: 7-vertex graph `dumboGraph` with 4 maximal cliques, 5 shared
   vertices `[1, 2, 3, 4, 5]`, 32 unpruned leaves, 25 non-root nodes / 8 leaves in
   `\mathbb{T}^S_{!(T1)}` (with duplicate leaves `cfg_1` and `cfg_5`), and 22 non-root nodes / 7
   leaves in `\mathbb{T}^S_{!(T1,T2)}`.

## Main declarations

- `hnGraph`, `hnClq`, `isMaximalCliqueEnum_hnGraph`, `card_vertices_hnGraph`,
  `card_shared_hnGraph`, `card_maximalCliquePartitions_hnGraph`, `hnGraph_table_values`,
  `H11_count_ne_paper_table`
- `gmnGraph`, `gmnClq`, `isMaximalCliqueEnum_gmnGraph`, `card_vertices_gmnGraph`,
  `card_maximalCliquePartitions_gmnGraph_3_2`, `card_maximalCliquePartitions_gmnGraph_3_3`,
  `card_maximalCliquePartitions_gmnGraph_3_4`
- `empiGraph`, `empiClq`, `empiShared`, `isMaximalCliqueEnum_empiGraph`,
  `card_leafSearchTree_empiGraph`, `card_maximalCliquePartitions_empiGraph`
- `dumboGraph`, `dumboClq`, `dumboShared`, `isMaximalCliqueEnum_dumboGraph`,
  `card_leafSearchTree_dumboGraph`, `card_maximalCliquePartitions_dumboGraph`,
  `dumbo_cfg1_repr_eq_cfg5_repr`, `dumbo_T1_counts`, `dumbo_T12_counts`

## Source correspondence

- `FROM_Marin.tex`, Section 7 (`sect:complexity`, L709–938: families `H_n` and `G_{m,n}`),
  Example 1 (`empi`, L162–212), Example 2 (`ex:dumbo`, L284–368), and Example 3 (L457–523).

## Formalization Notes

- `FROM_Marin.tex`, L795 prints `2094082` as the number of maximal clique-partitions of `H_{11}`;
  the true count is `4 ^ 11 - 2 ^ 12 + 2 = 4190210` (`H11_count_ne_paper_table`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2309_13800

section FamilyHn

/-- Graph `H_n` on `Fin 4 × Fin n` (`4n` vertices): three maximal cliques of size `2n` on
blocks `{0,1}`, `{1,2}`, and `{2,3}`. -/
def hnGraph (n : ℕ) : SimpleGraph (Fin 4 × Fin n) where
  Adj u v := u ≠ v ∧ u.1.1 ≤ v.1.1 + 1 ∧ v.1.1 ≤ u.1.1 + 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `hnGraph` adjacency. -/
lemma hnGraph_adj_def {n : ℕ} (u v : Fin 4 × Fin n) :
    (hnGraph n).Adj u v = (u ≠ v ∧ u.1.1 ≤ v.1.1 + 1 ∧ v.1.1 ≤ u.1.1 + 1) := rfl

/-- Adjacency characterization for `hnGraph`. -/
@[simp, grind =]
theorem hnGraph_adj_iff {n : ℕ} {u v : Fin 4 × Fin n} :
    (hnGraph n).Adj u v ↔ u ≠ v ∧ u.1.1 ≤ v.1.1 + 1 ∧ v.1.1 ≤ u.1.1 + 1 := Iff.rfl

instance (n : ℕ) : DecidableRel (hnGraph n).Adj := fun _ _ ↦
  decidable_of_iff' _ hnGraph_adj_iff

/-- The three maximal cliques of `H_n`: `hnClq n k` consists of blocks `k` and `k + 1`. -/
def hnClq (n : ℕ) (k : Fin 3) : Finset (Fin 4 × Fin n) :=
  Finset.univ.filter fun u : Fin 4 × Fin n ↦ u.1.1 = k.1 ∨ u.1.1 = k.1 + 1

/-- Definitional expansion of `hnClq`. -/
lemma hnClq_def (n : ℕ) (k : Fin 3) :
    hnClq n k = Finset.univ.filter fun u : Fin 4 × Fin n ↦ u.1.1 = k.1 ∨ u.1.1 = k.1 + 1 := rfl

/-- Membership characterization for `hnClq`. -/
@[simp, grind =]
theorem mem_hnClq_iff {n : ℕ} {k : Fin 3} {u : Fin 4 × Fin n} :
    u ∈ hnClq n k ↔ u.1.1 = k.1 ∨ u.1.1 = k.1 + 1 := by
  simp [hnClq_def]

private theorem isClique_hnClq {n : ℕ} (k : Fin 3) :
    (hnGraph n).IsClique (hnClq n k : Set (Fin 4 × Fin n)) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_hnClq_iff] at hu hv
  rw [hnGraph_adj_iff]
  refine ⟨huv, by omega, by omega⟩

/-- `hnClq n` is a duplicate-free enumeration of all maximal cliques of `hnGraph n` for
`n ≥ 2` (and in fact for `n ≥ 1`). -/
theorem isMaximalCliqueEnum_hnGraph {n : ℕ} (hn : 2 ≤ n) :
    IsMaximalCliqueEnum (hnGraph n) (hnClq n) := by
  rw [isMaximalCliqueEnum_iff]
  have hpos : 0 < n := by omega
  let z : Fin n := ⟨0, hpos⟩
  refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm : (⟨i.1, by omega⟩, z) ∈ hnClq n j := by
        rw [← hij, mem_hnClq_iff]; exact Or.inl rfl
      rw [mem_hnClq_iff] at hm; dsimp at hm; omega
    · have hm : (⟨j.1, by omega⟩, z) ∈ hnClq n i := by
        rw [hij, mem_hnClq_iff]; exact Or.inl rfl
      rw [mem_hnClq_iff] at hm; dsimp at hm; omega
  · constructor
    · rintro ⟨k, rfl⟩
      rw [isMaximalClique_iff_forall_notMem]
      refine ⟨⟨(⟨k.1, by omega⟩, z), by rw [mem_hnClq_iff]; exact Or.inl rfl⟩,
        isClique_hnClq k, fun x hx ↦ ?_⟩
      rw [mem_hnClq_iff] at hx
      by_cases hlt : x.1.1 < k.1
      · refine ⟨(⟨k.1 + 1, by omega⟩, z), by rw [mem_hnClq_iff]; exact Or.inr rfl, ?_⟩
        rw [hnGraph_adj_iff]; intro h; dsimp at h; omega
      · refine ⟨(⟨k.1, by omega⟩, z), by rw [mem_hnClq_iff]; exact Or.inl rfl, ?_⟩
        rw [hnGraph_adj_iff]; intro h; dsimp at h; omega
    · intro hC
      rw [isMaximalClique_iff] at hC
      by_cases h0 : ∃ u ∈ C, u.1 = 0
      · obtain ⟨u, huC, hu0⟩ := h0
        have hsub : C ⊆ hnClq n 0 := fun v hv ↦ by
          rw [mem_hnClq_iff]
          by_cases huv : v = u
          · subst huv; simp [hu0]
          · have hadj := hC.2.prop hv huC huv
            rw [hnGraph_adj_iff] at hadj; simp [hu0] at hadj; dsimp; omega
        have heq : (C : Set (Fin 4 × Fin n)) = (hnClq n 0 : Set _) :=
          hC.2.eq_of_le (isClique_hnClq 0) hsub
        exact ⟨0, (Finset.coe_inj.mp heq).symm⟩
      · by_cases h3 : ∃ u ∈ C, u.1 = 3
        · obtain ⟨u, huC, hu3⟩ := h3
          have hsub : C ⊆ hnClq n 2 := fun v hv ↦ by
            rw [mem_hnClq_iff]
            by_cases huv : v = u
            · subst huv; simp [hu3]
            · have hadj := hC.2.prop hv huC huv
              rw [hnGraph_adj_iff] at hadj; simp [hu3] at hadj; dsimp; omega
          have heq : (C : Set (Fin 4 × Fin n)) = (hnClq n 2 : Set _) :=
            hC.2.eq_of_le (isClique_hnClq 2) hsub
          exact ⟨2, (Finset.coe_inj.mp heq).symm⟩
        · have hsub : C ⊆ hnClq n 1 := fun v hv ↦ by
            rw [mem_hnClq_iff]
            have hv0 : v.1.1 ≠ 0 := Fin.val_ne_of_ne fun h ↦ h0 ⟨v, hv, h⟩
            have hv3 : v.1.1 ≠ 3 := Fin.val_ne_of_ne fun h ↦ h3 ⟨v, hv, h⟩
            have hlt4 := v.1.isLt
            dsimp; omega
          have heq : (C : Set (Fin 4 × Fin n)) = (hnClq n 1 : Set _) :=
            hC.2.eq_of_le (isClique_hnClq 1) hsub
          exact ⟨1, (Finset.coe_inj.mp heq).symm⟩

/-- `hnGraph n` has `4 * n` vertices. -/
theorem card_vertices_hnGraph (n : ℕ) : Fintype.card (Fin 4 × Fin n) = 4 * n := by
  simp

/-- Outer-block vertices `(0, i)` and `(3, i)` of `hnGraph n` each lie in `1` maximal clique,
while inner-block vertices `(1, i)` and `(2, i)` each lie in `2` maximal cliques. -/
theorem cliqueMult_hnClq_blocks (n : ℕ) (i : Fin n) :
    cliqueMult (hnClq n) (0, i) = 1 ∧ cliqueMult (hnClq n) (3, i) = 1 ∧
      cliqueMult (hnClq n) (1, i) = 2 ∧ cliqueMult (hnClq n) (2, i) = 2 := by
  have h0 : cliquesOfVertex (hnClq n) (0, i) = {0} := by
    ext k; fin_cases k <;> simp [mem_cliquesOfVertex_iff]
  have h3 : cliquesOfVertex (hnClq n) (3, i) = {2} := by
    ext k; fin_cases k <;> simp [mem_cliquesOfVertex_iff]
  have h1 : cliquesOfVertex (hnClq n) (1, i) = {0, 1} := by
    ext k; fin_cases k <;> simp [mem_cliquesOfVertex_iff]
  have h2 : cliquesOfVertex (hnClq n) (2, i) = {1, 2} := by
    ext k; fin_cases k <;> simp [mem_cliquesOfVertex_iff]
  simp [cliqueMult_def, h0, h3, h1, h2]

/-- `hnGraph n` has `2 * n` shared vertices (blocks `1` and `2`). -/
theorem card_shared_hnGraph (n : ℕ) :
    (Finset.univ.filter fun v : Fin 4 × Fin n ↦ 1 < cliqueMult (hnClq n) v).card = 2 * n := by
  have hfilt : (Finset.univ.filter fun v : Fin 4 × Fin n ↦ 1 < cliqueMult (hnClq n) v) =
      ({1, 2} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext ⟨a, i⟩
    have hm := cliqueMult_hnClq_blocks n i
    fin_cases a <;> simp [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  rw [hfilt, Finset.card_product, Finset.card_pair (by decide), Finset.card_univ,
    Fintype.card_fin]

/-- Left part `{0} × Fin n ∪ {1} × A` of a partition of `hnGraph n`. -/
def hnL (n : ℕ) (A : Finset (Fin n)) : Finset (Fin 4 × Fin n) :=
  Finset.univ.filter fun u : Fin 4 × Fin n ↦ u.1 = 0 ∨ (u.1 = 1 ∧ u.2 ∈ A)

/-- Definitional expansion of `hnL`. -/
lemma hnL_def (n : ℕ) (A : Finset (Fin n)) :
    hnL n A = Finset.univ.filter fun u : Fin 4 × Fin n ↦ u.1 = 0 ∨ (u.1 = 1 ∧ u.2 ∈ A) := rfl

/-- Right part `{3} × Fin n ∪ {2} × B` of a partition of `hnGraph n`. -/
def hnR (n : ℕ) (B : Finset (Fin n)) : Finset (Fin 4 × Fin n) :=
  Finset.univ.filter fun u : Fin 4 × Fin n ↦ u.1 = 3 ∨ (u.1 = 2 ∧ u.2 ∈ B)

/-- Definitional expansion of `hnR`. -/
lemma hnR_def (n : ℕ) (B : Finset (Fin n)) :
    hnR n B = Finset.univ.filter fun u : Fin 4 × Fin n ↦ u.1 = 3 ∨ (u.1 = 2 ∧ u.2 ∈ B) := rfl

/-- Optional middle part `{1} × Aᶜ ∪ {2} × Bᶜ` of a partition of `hnGraph n`. -/
def hnM (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin 4 × Fin n) :=
  Finset.univ.filter fun u : Fin 4 × Fin n ↦ (u.1 = 1 ∧ u.2 ∉ p.1) ∨ (u.1 = 2 ∧ u.2 ∉ p.2)

/-- Definitional expansion of `hnM`. -/
lemma hnM_def (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
    hnM n p =
      Finset.univ.filter fun u : Fin 4 × Fin n ↦ (u.1 = 1 ∧ u.2 ∉ p.1) ∨ (u.1 = 2 ∧ u.2 ∉ p.2) :=
  rfl

/-- Candidate partition of `hnGraph n` for `(A, B) : Finset (Fin n) × Finset (Fin n)`. -/
def hnPart (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) : Finset (Finset (Fin 4 × Fin n)) :=
  {hnL n p.1, hnR n p.2} ∪ (if (hnM n p).Nonempty then {hnM n p} else ∅)

/-- Definitional expansion of `hnPart`. -/
lemma hnPart_def (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
    hnPart n p = {hnL n p.1, hnR n p.2} ∪ (if (hnM n p).Nonempty then {hnM n p} else ∅) := rfl

/-- Admissibility condition on `(A, B)` for `hnPart n (A, B)` to be a maximal clique-partition:
neither `A = univ ∧ B ≠ univ` nor `B = univ ∧ A ≠ univ`. -/
def hnGood (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) : Prop :=
  ¬ ((p.1 = Finset.univ ∧ p.2 ≠ Finset.univ) ∨ (p.2 = Finset.univ ∧ p.1 ≠ Finset.univ))

/-- Definitional expansion of `hnGood`. -/
lemma hnGood_def (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
    hnGood n p =
      ¬ ((p.1 = Finset.univ ∧ p.2 ≠ Finset.univ) ∨ (p.2 = Finset.univ ∧ p.1 ≠ Finset.univ)) :=
  rfl

/-- Characterization of `hnGood`. -/
@[simp, grind =]
theorem hnGood_iff {n : ℕ} {p : Finset (Fin n) × Finset (Fin n)} :
    hnGood n p ↔
      ¬ ((p.1 = Finset.univ ∧ p.2 ≠ Finset.univ) ∨ (p.2 = Finset.univ ∧ p.1 ≠ Finset.univ)) :=
  Iff.rfl

/-- For every admissible pair `p` (`hnGood n p`, `n ≥ 1`), `hnPart n p` is a maximal
clique-partition of `hnGraph n`. -/
theorem hnPart_isMaximalCliquePartition {n : ℕ} (hn : 1 ≤ n)
    {p : Finset (Fin n) × Finset (Fin n)} (hp : hnGood n p) :
    IsMaximalCliquePartition (hnGraph n) (hnPart n p) := by
  let z : Fin n := ⟨0, hn⟩
  have hzL : (0, z) ∈ hnL n p.1 := by simp [hnL]
  have hzR : (3, z) ∈ hnR n p.2 := by simp [hnR]
  have hL_sub : hnL n p.1 ⊆ hnClq n 0 := fun u hu ↦ by
    simp only [hnL, mem_filter, mem_univ, true_and] at hu
    rw [mem_hnClq_iff]
    rcases hu with h | ⟨h, _⟩ <;> simp [h]
  have hR_sub : hnR n p.2 ⊆ hnClq n 2 := fun u hu ↦ by
    simp only [hnR, mem_filter, mem_univ, true_and] at hu
    rw [mem_hnClq_iff]
    rcases hu with h | ⟨h, _⟩ <;> simp [h]
  have hM_sub : hnM n p ⊆ hnClq n 1 := fun u hu ↦ by
    simp only [hnM, mem_filter, mem_univ, true_and] at hu
    rw [mem_hnClq_iff]
    rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hdisj_LR : Disjoint (hnL n p.1) (hnR n p.2) := by
    rw [Finset.disjoint_left]; intro u huL huR
    simp only [hnL, mem_filter, mem_univ, true_and] at huL
    simp only [hnR, mem_filter, mem_univ, true_and] at huR
    rcases huL with h | ⟨h, _⟩ <;> rcases huR with h' | ⟨h', _⟩ <;> simp_all
  have hdisj_LM : Disjoint (hnL n p.1) (hnM n p) := by
    rw [Finset.disjoint_left]; intro u huL huM
    simp only [hnL, mem_filter, mem_univ, true_and] at huL
    simp only [hnM, mem_filter, mem_univ, true_and] at huM
    rcases huL with h | ⟨h, hA⟩ <;> rcases huM with ⟨h', hA'⟩ | ⟨h', _⟩ <;> simp_all
  have hdisj_RM : Disjoint (hnR n p.2) (hnM n p) := by
    rw [Finset.disjoint_left]; intro u huR huM
    simp only [hnR, mem_filter, mem_univ, true_and] at huR
    simp only [hnM, mem_filter, mem_univ, true_and] at huM
    rcases huR with h | ⟨h, hB⟩ <;> rcases huM with ⟨h', _⟩ | ⟨h', hB'⟩ <;> simp_all
  have hmem_elim : ∀ C ∈ hnPart n p,
      C = hnL n p.1 ∨ C = hnR n p.2 ∨ ((hnM n p).Nonempty ∧ C = hnM n p) := by
    intro C hC
    simp only [hnPart, mem_union, mem_insert, mem_singleton] at hC
    rcases hC with (rfl | rfl) | hM
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · split_ifs at hM with hne
      · rw [mem_singleton] at hM; exact Or.inr (Or.inr ⟨hne, hM⟩)
      · simp at hM
  have hnot_clq_LR : ¬ (hnGraph n).IsClique ((hnL n p.1 : Set _) ∪ hnR n p.2) := fun hcl ↦ by
    have hadj := hcl (x := (0, z)) (y := (3, z))
      (Or.inl (Finset.mem_coe.mpr hzL)) (Or.inr (Finset.mem_coe.mpr hzR)) (by simp)
    rw [hnGraph_adj_iff] at hadj; dsimp at hadj; omega
  have hnot_clq_LM : (hnM n p).Nonempty →
      ¬ (hnGraph n).IsClique ((hnL n p.1 : Set _) ∪ hnM n p) := fun hne hcl ↦ by
    have hp1 : p.1 ≠ Finset.univ := fun h1 ↦ by
      obtain ⟨u, hu⟩ := hne
      simp only [hnM, mem_filter, mem_univ, true_and, h1] at hu
      rcases hu with ⟨_, hmem⟩ | ⟨_, hmem⟩
      · exact hmem trivial
      · exact hp (Or.inl ⟨h1, fun h2 ↦ hmem (h2.symm ▸ mem_univ _)⟩)
    have hp2 : p.2 ≠ Finset.univ := fun h2 ↦ hp (Or.inr ⟨h2, hp1⟩)
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ p.2 := by
      by_contra hall; push Not at hall; exact hp2 (Finset.eq_univ_iff_forall.mpr hall)
    have hjM : (2, j) ∈ hnM n p := by simp [hnM, hj]
    have hadj := hcl (x := (0, z)) (y := (2, j))
      (Or.inl (Finset.mem_coe.mpr hzL)) (Or.inr (Finset.mem_coe.mpr hjM)) (by simp)
    rw [hnGraph_adj_iff] at hadj; dsimp at hadj; omega
  have hnot_clq_RM : (hnM n p).Nonempty →
      ¬ (hnGraph n).IsClique ((hnR n p.2 : Set _) ∪ hnM n p) := fun hne hcl ↦ by
    have hp2 : p.2 ≠ Finset.univ := fun h2 ↦ by
      obtain ⟨u, hu⟩ := hne
      simp only [hnM, mem_filter, mem_univ, true_and, h2] at hu
      rcases hu with ⟨_, hmem⟩ | ⟨_, hmem⟩
      · exact hp (Or.inr ⟨h2, fun h1 ↦ hmem (h1.symm ▸ mem_univ _)⟩)
      · exact hmem trivial
    have hp1 : p.1 ≠ Finset.univ := fun h1 ↦ hp (Or.inl ⟨h1, hp2⟩)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ p.1 := by
      by_contra hall; push Not at hall; exact hp1 (Finset.eq_univ_iff_forall.mpr hall)
    have hiM : (1, i) ∈ hnM n p := by simp [hnM, hi]
    have hadj := hcl (x := (3, z)) (y := (1, i))
      (Or.inl (Finset.mem_coe.mpr hzR)) (Or.inr (Finset.mem_coe.mpr hiM)) (by simp)
    rw [hnGraph_adj_iff] at hadj; dsimp at hadj; omega
  rw [isMaximalCliquePartition_iff, isCliquePartition_iff, isCliqueCover_iff, isCover_iff]
  refine ⟨⟨⟨⟨fun C hC ↦ ?_, fun v ↦ ?_⟩, fun C hC ↦ ?_⟩, ?_⟩, ?_⟩
  · rcases hmem_elim C hC with rfl | rfl | ⟨hne, rfl⟩
    · exact ⟨(0, z), hzL⟩
    · exact ⟨(3, z), hzR⟩
    · exact hne
  · rcases v with ⟨a, i⟩
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
      rcases a with ⟨a, ha⟩; simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hnL n p.1, by simp [hnPart], by simp [hnL]⟩
    · by_cases hi : i ∈ p.1
      · exact ⟨hnL n p.1, by simp [hnPart], by simp [hnL, hi]⟩
      · have hne : (hnM n p).Nonempty := ⟨(1, i), by simp [hnM, hi]⟩
        exact ⟨hnM n p, by simp [hnPart, hne], by simp [hnM, hi]⟩
    · by_cases hi : i ∈ p.2
      · exact ⟨hnR n p.2, by simp [hnPart], by simp [hnR, hi]⟩
      · have hne : (hnM n p).Nonempty := ⟨(2, i), by simp [hnM, hi]⟩
        exact ⟨hnM n p, by simp [hnPart, hne], by simp [hnM, hi]⟩
    · exact ⟨hnR n p.2, by simp [hnPart], by simp [hnR]⟩
  · rcases hmem_elim C hC with rfl | rfl | ⟨_, rfl⟩
    · exact (isClique_hnClq 0).subset (Finset.coe_subset.mpr hL_sub)
    · exact (isClique_hnClq 2).subset (Finset.coe_subset.mpr hR_sub)
    · exact (isClique_hnClq 1).subset (Finset.coe_subset.mpr hM_sub)
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases hmem_elim C₁ hC₁ with rfl | rfl | ⟨_, rfl⟩ <;>
      rcases hmem_elim C₂ hC₂ with rfl | rfl | ⟨_, rfl⟩ <;>
      first | exact absurd rfl hne | exact hdisj_LR | exact hdisj_LR.symm |
        exact hdisj_LM | exact hdisj_LM.symm | exact hdisj_RM | exact hdisj_RM.symm
  · intro C₁ hC₁ C₂ hC₂ hne hcl
    rcases hmem_elim C₁ hC₁ with rfl | rfl | ⟨hne1, rfl⟩ <;>
      rcases hmem_elim C₂ hC₂ with rfl | rfl | ⟨hne2, rfl⟩
    · exact hne rfl
    · exact hnot_clq_LR hcl
    · exact hnot_clq_LM hne2 hcl
    · exact hnot_clq_LR (Set.union_comm _ _ ▸ hcl)
    · exact hne rfl
    · exact hnot_clq_RM hne2 hcl
    · exact hnot_clq_LM hne1 (Set.union_comm _ _ ▸ hcl)
    · exact hnot_clq_RM hne1 (Set.union_comm _ _ ▸ hcl)
    · exact hne rfl

/-- Inversion lemma recovering the admissible pair `(A, B)` from any maximal clique-partition `P`
of `hnGraph n` (`n ≥ 1`). -/
theorem hnPart_inv_aux {n : ℕ} (hn : 1 ≤ n)
    {P : Finset (Finset (Fin 4 × Fin n))}
    (hP : IsMaximalCliquePartition (hnGraph n) P) :
    let A := Finset.univ.filter fun i : Fin n ↦
      (1, i) ∈ (hP.1.existsUnique_mem (0, ⟨0, hn⟩)).choose
    let B := Finset.univ.filter fun j : Fin n ↦
      (2, j) ∈ (hP.1.existsUnique_mem (3, ⟨0, hn⟩)).choose
    hnGood n (A, B) ∧ hnPart n (A, B) = P := by
  classical
  intro A B
  let z : Fin n := ⟨0, hn⟩
  have h1 := hP.1.existsUnique_mem (0, z)
  have h2 := hP.1.existsUnique_mem (3, z)
  let C_L := h1.choose
  let C_R := h2.choose
  have hC_LP : C_L ∈ P := h1.choose_spec.1.1
  have hz_L : (0, z) ∈ C_L := h1.choose_spec.1.2
  have hC_RP : C_R ∈ P := h2.choose_spec.1.1
  have hz_R : (3, z) ∈ C_R := h2.choose_spec.1.2
  have hsub_0 : ∀ C ∈ P, (∃ i : Fin n, (0, i) ∈ C) → C ⊆ hnClq n 0 := by
    intro C hCP ⟨i, hiC⟩ u huC
    rw [mem_hnClq_iff]
    by_cases heq : u = (0, i)
    · simp [heq]
    · have hadj := hP.1.1.2 C hCP huC hiC heq
      rw [hnGraph_adj_iff] at hadj; dsimp at hadj; omega
  have hsub_3 : ∀ C ∈ P, (∃ i : Fin n, (3, i) ∈ C) → C ⊆ hnClq n 2 := by
    intro C hCP ⟨i, hiC⟩ u huC
    rw [mem_hnClq_iff]
    by_cases heq : u = (3, i)
    · simp [heq]
    · have hadj := hP.1.1.2 C hCP huC hiC heq
      rw [hnGraph_adj_iff] at hadj; dsimp at hadj; omega
  have hC_L_sub : C_L ⊆ hnClq n 0 := hsub_0 C_L hC_LP ⟨z, hz_L⟩
  have hC_R_sub : C_R ⊆ hnClq n 2 := hsub_3 C_R hC_RP ⟨z, hz_R⟩
  have h0_mem_L : ∀ i : Fin n, (0, i) ∈ C_L := fun i ↦ by
    obtain ⟨C, hCP, hiC⟩ := hP.1.1.1.2 (0, i)
    by_cases hne : C = C_L
    · exact hne ▸ hiC
    · have hcl : (hnGraph n).IsClique ((C : Set _) ∪ C_L) := (isClique_hnClq 0).subset
        (Set.union_subset (Finset.coe_subset.mpr (hsub_0 C hCP ⟨i, hiC⟩))
          (Finset.coe_subset.mpr hC_L_sub))
      exact absurd hcl (hP.2 C hCP C_L hC_LP hne)
  have h3_mem_R : ∀ i : Fin n, (3, i) ∈ C_R := fun i ↦ by
    obtain ⟨C, hCP, hiC⟩ := hP.1.1.1.2 (3, i)
    by_cases hne : C = C_R
    · exact hne ▸ hiC
    · have hcl : (hnGraph n).IsClique ((C : Set _) ∪ C_R) := (isClique_hnClq 2).subset
        (Set.union_subset (Finset.coe_subset.mpr (hsub_3 C hCP ⟨i, hiC⟩))
          (Finset.coe_subset.mpr hC_R_sub))
      exact absurd hcl (hP.2 C hCP C_R hC_RP hne)
  have hC_L_eq : C_L = hnL n A := by
    ext ⟨a, i⟩
    simp only [hnL, mem_filter, mem_univ, true_and]
    constructor
    · intro hmem
      have h01 := mem_hnClq_iff.mp (hC_L_sub hmem)
      rcases h01 with ha | ha
      · exact Or.inl (Fin.ext (by exact ha))
      · have ha1 : a = 1 := Fin.ext (by exact ha)
        subst ha1; exact Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
    · rintro (rfl | ⟨rfl, hiA⟩)
      · exact h0_mem_L i
      · exact (Finset.mem_filter.mp hiA).2
  have hC_R_eq : C_R = hnR n B := by
    ext ⟨a, i⟩
    simp only [hnR, mem_filter, mem_univ, true_and]
    constructor
    · intro hmem
      have h23 := mem_hnClq_iff.mp (hC_R_sub hmem)
      rcases h23 with ha | ha
      · have ha2 : a = 2 := Fin.ext (by exact ha)
        subst ha2; exact Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
      · exact Or.inl (Fin.ext (by exact ha))
    · rintro (rfl | ⟨rfl, hiB⟩)
      · exact h3_mem_R i
      · exact (Finset.mem_filter.mp hiB).2
  have hother_sub : ∀ C ∈ P, C ≠ C_L → C ≠ C_R → C ⊆ hnClq n 1 := by
    intro C hCP hneL hneR ⟨a, i⟩ haC
    rw [mem_hnClq_iff]
    have ha0 : a.1 ≠ 0 := Fin.val_ne_of_ne (n := 4) fun (h : a = 0) ↦ hneL
      (hP.1.existsUnique_mem (0, i) |>.unique ⟨hCP, h ▸ haC⟩ ⟨hC_LP, h0_mem_L i⟩)
    have ha3 : a.1 ≠ 3 := Fin.val_ne_of_ne (n := 4) fun (h : a = 3) ↦ hneR
      (hP.1.existsUnique_mem (3, i) |>.unique ⟨hCP, h ▸ haC⟩ ⟨hC_RP, h3_mem_R i⟩)
    have hlt4 := a.isLt
    dsimp; omega
  have hother_eq : ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C_L → C₁ ≠ C_R → C₂ ≠ C_L → C₂ ≠ C_R → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ h1L h1R h2L h2R
    by_contra hne
    have hcl : (hnGraph n).IsClique ((C₁ : Set _) ∪ C₂) := (isClique_hnClq 1).subset
      (Set.union_subset (Finset.coe_subset.mpr (hother_sub C₁ h₁ h1L h1R))
        (Finset.coe_subset.mpr (hother_sub C₂ h₂ h2L h2R)))
    exact hP.2 C₁ h₁ C₂ h₂ hne hcl
  have hM_all : ∀ C ∈ P, C ≠ C_L → C ≠ C_R → C = hnM n (A, B) := by
    intro C hCP hneL hneR
    ext ⟨a, i⟩
    simp only [hnM, mem_filter, mem_univ, true_and]
    constructor
    · intro haC
      have h12 := mem_hnClq_iff.mp (hother_sub C hCP hneL hneR haC)
      rcases h12 with ha | ha
      · have ha1 : a = 1 := Fin.ext (by exact ha); subst ha1
        refine Or.inl ⟨rfl, fun hiA ↦ ?_⟩
        have hmemL : (1, i) ∈ C_L := (Finset.mem_filter.mp hiA).2
        exact hneL (hP.1.existsUnique_mem (1, i) |>.unique ⟨hCP, haC⟩ ⟨hC_LP, hmemL⟩)
      · have ha2 : a = 2 := Fin.ext (by exact ha); subst ha2
        refine Or.inr ⟨rfl, fun hiB ↦ ?_⟩
        have hmemR : (2, i) ∈ C_R := (Finset.mem_filter.mp hiB).2
        exact hneR (hP.1.existsUnique_mem (2, i) |>.unique ⟨hCP, haC⟩ ⟨hC_RP, hmemR⟩)
    · rintro (⟨rfl, hiA⟩ | ⟨rfl, hiB⟩)
      · obtain ⟨C', hC'P, hiC'⟩ := hP.1.1.1.2 (1, i)
        have hneL' : C' ≠ C_L := fun h ↦ by
          rw [h] at hiC'; exact hiA (Finset.mem_filter.mpr ⟨mem_univ _, hiC'⟩)
        have hneR' : C' ≠ C_R := fun h ↦ by
          have : (1, i) ∈ hnClq n 2 := hC_R_sub (h ▸ hiC')
          rw [mem_hnClq_iff] at this; dsimp at this; omega
        exact (hother_eq C hCP C' hC'P hneL hneR hneL' hneR') ▸ hiC'
      · obtain ⟨C', hC'P, hiC'⟩ := hP.1.1.1.2 (2, i)
        have hneR' : C' ≠ C_R := fun h ↦ by
          rw [h] at hiC'; exact hiB (Finset.mem_filter.mpr ⟨mem_univ _, hiC'⟩)
        have hneL' : C' ≠ C_L := fun h ↦ by
          have : (2, i) ∈ hnClq n 0 := hC_L_sub (h ▸ hiC')
          rw [mem_hnClq_iff] at this; dsimp at this; omega
        exact (hother_eq C hCP C' hC'P hneL hneR hneL' hneR') ▸ hiC'
  have hgood : hnGood n (A, B) := by
    rw [hnGood_iff]
    rintro (⟨hA, hB⟩ | ⟨hB, hA⟩)
    · dsimp at hA hB
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ B := by
        by_contra hall; push Not at hall; exact hB (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨C, hCP, hjC⟩ := hP.1.1.1.2 (2, j)
      have hneR : C ≠ C_R := fun h ↦ by
        rw [h] at hjC; exact hj (Finset.mem_filter.mpr ⟨mem_univ _, hjC⟩)
      have hneL : C ≠ C_L := fun h ↦ by
        have : (2, j) ∈ hnClq n 0 := hC_L_sub (h ▸ hjC)
        rw [mem_hnClq_iff] at this; dsimp at this; omega
      have hsub : C ⊆ hnClq n 2 := fun u hu ↦ by
        rw [hM_all C hCP hneL hneR] at hu
        simp only [hnM, mem_filter, mem_univ, true_and] at hu
        rcases hu with ⟨hu1, huA⟩ | ⟨hu1, _⟩
        · rw [hA] at huA; exact absurd (mem_univ _) huA
        · rw [mem_hnClq_iff]; simp [hu1]
      exact hP.2 C hCP C_R hC_RP hneR ((isClique_hnClq 2).subset
        (Set.union_subset (Finset.coe_subset.mpr hsub) (Finset.coe_subset.mpr hC_R_sub)))
    · dsimp at hA hB
      obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ A := by
        by_contra hall; push Not at hall; exact hA (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨C, hCP, hiC⟩ := hP.1.1.1.2 (1, i)
      have hneL : C ≠ C_L := fun h ↦ by
        rw [h] at hiC; exact hi (Finset.mem_filter.mpr ⟨mem_univ _, hiC⟩)
      have hneR : C ≠ C_R := fun h ↦ by
        have : (1, i) ∈ hnClq n 2 := hC_R_sub (h ▸ hiC)
        rw [mem_hnClq_iff] at this; dsimp at this; omega
      have hsub : C ⊆ hnClq n 0 := fun u hu ↦ by
        rw [hM_all C hCP hneL hneR] at hu
        simp only [hnM, mem_filter, mem_univ, true_and] at hu
        rcases hu with ⟨hu1, _⟩ | ⟨hu1, huB⟩
        · rw [mem_hnClq_iff]; simp [hu1]
        · rw [hB] at huB; exact absurd (mem_univ _) huB
      exact hP.2 C hCP C_L hC_LP hneL ((isClique_hnClq 0).subset
        (Set.union_subset (Finset.coe_subset.mpr hsub) (Finset.coe_subset.mpr hC_L_sub)))
  refine ⟨hgood, ?_⟩
  ext C
  simp only [hnPart, mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((rfl | rfl) | hM)
    · exact hC_L_eq ▸ hC_LP
    · exact hC_R_eq ▸ hC_RP
    · split_ifs at hM with hne
      · rw [mem_singleton] at hM; subst hM
        obtain ⟨⟨a, i⟩, hu⟩ := hne
        obtain ⟨C', hC'P, huC'⟩ := hP.1.1.1.2 (a, i)
        simp only [hnM, mem_filter, mem_univ, true_and] at hu
        have hneL : C' ≠ C_L := fun h ↦ by
          rcases hu with ⟨rfl, h1⟩ | ⟨rfl, _⟩
          · rw [h] at huC'; exact h1 (Finset.mem_filter.mpr ⟨mem_univ _, huC'⟩)
          · have : (2, i) ∈ hnClq n 0 := hC_L_sub (h ▸ huC')
            rw [mem_hnClq_iff] at this; dsimp at this; omega
        have hneR : C' ≠ C_R := fun h ↦ by
          rcases hu with ⟨rfl, _⟩ | ⟨rfl, h2⟩
          · have : (1, i) ∈ hnClq n 2 := hC_R_sub (h ▸ huC')
            rw [mem_hnClq_iff] at this; dsimp at this; omega
          · rw [h] at huC'; exact h2 (Finset.mem_filter.mpr ⟨mem_univ _, huC'⟩)
        exact (hM_all C' hC'P hneL hneR) ▸ hC'P
      · simp at hM
  · intro hCP
    by_cases hL : C = C_L
    · exact Or.inl (Or.inl (hL.trans hC_L_eq))
    · by_cases hR : C = C_R
      · exact Or.inl (Or.inr (hR.trans hC_R_eq))
      · have hCM := hM_all C hCP hL hR
        have hne : (hnM n (A, B)).Nonempty := hCM ▸ hP.1.1.1.1 C hCP
        exact Or.inr (by simp [hne, hCM])

/-- Bijection between `{ p : Finset (Fin n) × Finset (Fin n) // hnGood n p }` and maximal
clique-partitions of `hnGraph n` (`n ≥ 1`). -/
noncomputable def hnEquiv {n : ℕ} (hn : 1 ≤ n) :
    { p : Finset (Fin n) × Finset (Fin n) // hnGood n p } ≃
      { P : Finset (Finset (Fin 4 × Fin n)) // IsMaximalCliquePartition (hnGraph n) P } where
  toFun p := ⟨hnPart n p.1, hnPart_isMaximalCliquePartition hn p.2⟩
  invFun P := by
    classical
    let A := Finset.univ.filter fun i : Fin n ↦
      (1, i) ∈ (P.2.1.existsUnique_mem (0, ⟨0, hn⟩)).choose
    let B := Finset.univ.filter fun j : Fin n ↦
      (2, j) ∈ (P.2.1.existsUnique_mem (3, ⟨0, hn⟩)).choose
    exact ⟨(A, B), (hnPart_inv_aux hn P.2).1⟩
  left_inv p := by
    classical
    apply Subtype.ext
    have h1 := (hnPart_isMaximalCliquePartition hn p.2).1.existsUnique_mem (0, ⟨0, hn⟩)
    have h2 := (hnPart_isMaximalCliquePartition hn p.2).1.existsUnique_mem (3, ⟨0, hn⟩)
    have hL : h1.choose = hnL n p.1.1 :=
      (h1.choose_spec.2 _ ⟨by simp [hnPart], by simp [hnL]⟩).symm
    have hR : h2.choose = hnR n p.1.2 :=
      (h2.choose_spec.2 _ ⟨by simp [hnPart], by simp [hnR]⟩).symm
    ext i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hL]; simp [hnL]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hR]; simp [hnR]
  right_inv P := by
    classical
    exact Subtype.ext (hnPart_inv_aux hn P.2).2

@[simp]
theorem hnEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (p : { p : Finset (Fin n) × Finset (Fin n) // hnGood n p }) :
    (hnEquiv hn p).1 = hnPart n p.1 := rfl

/-- `hnGraph n` (`n ≥ 2`) has `4 ^ n - 2 ^ (n + 1) + 2` maximal clique-partitions. -/
theorem card_maximalCliquePartitions_hnGraph {n : ℕ} (hn : 2 ≤ n) :
    Nat.card { P : Finset (Finset (Fin 4 × Fin n)) // IsMaximalCliquePartition (hnGraph n) P } =
      4 ^ n - 2 ^ (n + 1) + 2 := by
  classical
  have hn1 : 1 ≤ n := by omega
  let bad := fun p : Finset (Fin n) × Finset (Fin n) ↦
    (p.1 = Finset.univ ∧ p.2 ≠ Finset.univ) ∨ (p.2 = Finset.univ ∧ p.1 ≠ Finset.univ)
  have hgood_eq :
      Fintype.card { p : Finset (Fin n) × Finset (Fin n) // hnGood n p } =
      Fintype.card { p : Finset (Fin n) × Finset (Fin n) // ¬ bad p } :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun p ↦ by simp [hnGood_iff, bad])
  let badEquiv :
      { p : Finset (Fin n) × Finset (Fin n) // bad p } ≃
      { B : Finset (Fin n) // B ≠ Finset.univ } ⊕ { A : Finset (Fin n) // A ≠ Finset.univ } :=
    { toFun := fun ⟨p, hp⟩ ↦
        if h1 : p.1 = Finset.univ then Sum.inl ⟨p.2, by
          rcases hp with ⟨_, h2⟩ | ⟨_, h1'⟩ <;> [exact h2; exact absurd h1 h1']⟩
        else Sum.inr ⟨p.1, by
          rcases hp with ⟨h1', _⟩ | ⟨_, h1'⟩ <;> [exact absurd h1' h1; exact h1']⟩
      invFun := fun
        | .inl ⟨B, hB⟩ => ⟨(Finset.univ, B), Or.inl ⟨rfl, hB⟩⟩
        | .inr ⟨A, hA⟩ => ⟨(A, Finset.univ), Or.inr ⟨rfl, hA⟩⟩
      left_inv := fun ⟨⟨A, B⟩, hp⟩ ↦ by
        dsimp; split_ifs with h1
        · subst h1; rfl
        · rcases hp with ⟨h1', _⟩ | ⟨h2, _⟩ <;> [exact absurd h1' h1; (dsimp at h2; subst h2; rfl)]
      right_inv := fun s ↦ by rcases s with ⟨B, hB⟩ | ⟨A, hA⟩ <;> simp [*] }
  have hbad_half : Fintype.card { A : Finset (Fin n) // A ≠ Finset.univ } = 2 ^ n - 1 := by
    rw [Fintype.card_subtype_compl (fun A : Finset (Fin n) ↦ A = Finset.univ)]
    simp [Fintype.card_finset, Fintype.card_fin]
  have htot : Fintype.card (Finset (Fin n) × Finset (Fin n)) = 4 ^ n := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, show (4 : ℕ) = 2 * 2 by norm_num,
      mul_pow]
  have h2n : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hn1
  have h2pow : 2 ^ (n + 1) ≤ 4 ^ n := by
    rw [pow_succ', show (4 : ℕ) ^ n = 2 ^ n * 2 ^ n by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]]
    exact Nat.mul_le_mul_right _ h2n
  have hpow1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ', two_mul]
  rw [← Nat.card_congr (hnEquiv hn1), Nat.card_eq_fintype_card, hgood_eq,
    Fintype.card_subtype_compl bad, htot, Fintype.card_congr badEquiv, Fintype.card_sum, hbad_half]
  omega

/-- Tabulated maximal clique-partition counts for `H_4, ..., H_{10}`. -/
theorem hnGraph_table_values :
    Nat.card { P : Finset (Finset (Fin 4 × Fin 4)) // IsMaximalCliquePartition (hnGraph 4) P } =
        226 ∧
      Nat.card { P : Finset (Finset (Fin 4 × Fin 5)) // IsMaximalCliquePartition (hnGraph 5) P } =
        962 ∧
      Nat.card { P : Finset (Finset (Fin 4 × Fin 6)) // IsMaximalCliquePartition (hnGraph 6) P } =
        3970 ∧
      Nat.card { P : Finset (Finset (Fin 4 × Fin 7)) // IsMaximalCliquePartition (hnGraph 7) P } =
        16130 ∧
      Nat.card { P : Finset (Finset (Fin 4 × Fin 8)) // IsMaximalCliquePartition (hnGraph 8) P } =
        65026 ∧
      Nat.card { P : Finset (Finset (Fin 4 × Fin 9)) // IsMaximalCliquePartition (hnGraph 9) P } =
        261122 ∧
      Nat.card { P : Finset (Finset (Fin 4 × Fin 10)) // IsMaximalCliquePartition (hnGraph 10) P } =
        1046530 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [card_maximalCliquePartitions_hnGraph (by norm_num)] <;> norm_num

/-- The true maximal clique-partition count of `hnGraph 11` is `4 ^ 11 - 2 ^ 12 + 2 = 4190210`,
not `2094082`. -/
theorem H11_count_ne_paper_table :
    Nat.card { P : Finset (Finset (Fin 4 × Fin 11)) // IsMaximalCliquePartition (hnGraph 11) P } =
        4190210 ∧
      Nat.card { P : Finset (Finset (Fin 4 × Fin 11)) // IsMaximalCliquePartition (hnGraph 11) P } ≠
        2094082 := by
  rw [card_maximalCliquePartitions_hnGraph (n := 11) (by norm_num)]
  norm_num

end FamilyHn

section SharedHelpers

private def sharedVertsFin {N m : ℕ} (clq : Fin m → Finset (Fin N)) : List (Fin N) :=
  (List.finRange N).filter fun v ↦ 1 < (cliquesOfVertexExec clq v).card

private theorem isSharedVertList_sharedVertsFin {N m : ℕ} (clq : Fin m → Finset (Fin N)) :
    IsSharedVertList clq (sharedVertsFin clq) := by
  refine ⟨(List.nodup_finRange N).filter _, fun v ↦ ?_⟩
  simp [sharedVertsFin, List.mem_filter, List.mem_finRange, cliqueMult_def]

private def isT1Bool {V : Type*} [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (decs : List (Fin m)) (cfg : Fin m → Finset V) : Bool :=
  decide <|
    (∃ a ∈ decs, a ∉ rgd ∧ ((cliquesOfSetExec clq (cfg a)) ∩ rgd).Nonempty) ∨
      (∃ a ∈ decs, ∃ b ∈ decs, a ≠ b ∧
        ((cliquesOfSetExec clq (cfg a)) ∩ (cliquesOfSetExec clq (cfg b))).Nonempty)

private theorem isT1Bool_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (clq : Fin m → Finset V) (decs : List (Fin m)) (cfg : Fin m → Finset V) :
    isT1Bool clq (rigidCliquesExec clq) decs cfg = true ↔ IsT1Node clq decs cfg := by
  simp [isT1Bool, isT1Node_iff]

private def isT2Bool {V : Type*} [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (decs : List (Fin m)) (cfg : Fin m → Finset V) : Bool :=
  decide <|
    ∃ j ∈ decs, j ∉ rgd ∧ ∃ i : Fin m, j < i ∧ i ∈ cliquesOfSetExec clq (cfg j)

private theorem isT2Bool_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (clq : Fin m → Finset V) (decs : List (Fin m)) (cfg : Fin m → Finset V) :
    isT2Bool clq (rigidCliquesExec clq) decs cfg = true ↔ IsT2Node clq decs cfg := by
  simp [isT2Bool, isT2Node_iff]

private def nextLayer {V : Type*} [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (keep : List (Fin m) → (Fin m → Finset V) → Bool) (v : V)
    (acc : List (List (Fin m) × (Fin m → Finset V))) :
    List (List (Fin m) × (Fin m → Finset V)) :=
  acc.flatMap fun (decs, cfg) ↦
    ((List.finRange m).filter fun i ↦ v ∈ clq i).filterMap fun i ↦
      let decs' := decs ++ [i]
      let cfg' := applyDecision v i cfg
      if keep decs' cfg' then some (decs', cfg') else none

private def searchLayers {V : Type*} [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (keep : List (Fin m) → (Fin m → Finset V) → Bool) :
    List V → List (List (Fin m) × (Fin m → Finset V)) →
      List (List (List (Fin m) × (Fin m → Finset V)))
  | [], acc => [acc]
  | v :: vs, acc => acc :: searchLayers clq keep vs (nextLayer clq keep v acc)

private def allKeptDecs {V : Type*} [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (keep : List (Fin m) → (Fin m → Finset V) → Bool) (S : List V) :
    List (List (Fin m)) :=
  ((searchLayers clq keep S [([], clq)]).tail.flatten).map Prod.fst

private def leafKeptDecs {V : Type*} [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (keep : List (Fin m) → (Fin m → Finset V) → Bool) (S : List V) : List (List (Fin m)) :=
  ((searchLayers clq keep S [([], clq)]).getLast (by cases S <;> simp [searchLayers])).map Prod.fst

private theorem mem_nextLayer_iff {V : Type*} [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {keep : List (Fin m) → (Fin m → Finset V) → Bool} {v : V}
    {acc : List (List (Fin m) × (Fin m → Finset V))} {decs' : List (Fin m)}
    {cfg' : Fin m → Finset V} :
    (decs', cfg') ∈ nextLayer clq keep v acc ↔
      ∃ decs cfg i, (decs, cfg) ∈ acc ∧ i ∈ cliquesOfVertex clq v ∧
        decs' = decs ++ [i] ∧ cfg' = applyDecision v i cfg ∧ keep decs' cfg' = true := by
  simp only [nextLayer, List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, mem_cliquesOfVertex_iff]
  constructor
  · rintro ⟨⟨decs, cfg⟩, hacc, i, hi, hif⟩
    by_cases hk : keep (decs ++ [i]) (applyDecision v i cfg) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
      obtain ⟨rfl, rfl⟩ := hif; exact ⟨decs, cfg, i, hacc, hi, rfl, rfl, hk⟩
    · simp [hk] at hif
  · rintro ⟨decs, cfg, i, hacc, hi, rfl, rfl, hk⟩; exact ⟨(decs, cfg), hacc, i, hi, by simp [hk]⟩

private theorem forall₂_append_iff' {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {r₁ r₂ : List β} (hlen : l₁.length = r₁.length) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) ↔ List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂ := by
  induction l₁ generalizing r₁ with
  | nil => cases r₁ with | nil => simp | cons => simp at hlen
  | cons a t ih =>
    cases r₁ with
    | nil => simp at hlen
    | cons b s => simp only [List.length_cons, Nat.succ.injEq] at hlen; simp [ih hlen, and_assoc]

private theorem mem_searchLayers_iff {V : Type*} [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {keep : List (Fin m) → (Fin m → Finset V) → Bool}
    (S : List V) (pref : List V) (acc : List (List (Fin m) × (Fin m → Finset V)))
    (hacc : ∀ decs cfg, (decs, cfg) ∈ acc ↔
      decs.length = pref.length ∧ ValidDecisions clq pref decs ∧
      cfg = runDecisions pref decs clq ∧
      ∀ k ≤ pref.length, 1 ≤ k →
        keep (decs.take k) (runDecisions (pref.take k) (decs.take k) clq) = true) :
    ∀ ℓ (hℓ : ℓ ≤ S.length), ∀ decs cfg,
      (decs, cfg) ∈ (searchLayers clq keep S acc)[ℓ]'(by
        clear hacc; induction S generalizing acc ℓ with
        | nil => simp [searchLayers] at hℓ ⊢; omega
        | cons _ _ ih =>
          cases ℓ with
          | zero => simp [searchLayers]
          | succ ℓ' =>
            simp only [searchLayers, List.length_cons, Nat.succ_lt_succ_iff]
            exact ih _ _ (Nat.le_of_succ_le_succ (by simpa using hℓ))) ↔
      decs.length = (pref ++ S.take ℓ).length ∧
      ValidDecisions clq (pref ++ S.take ℓ) decs ∧
      cfg = runDecisions (pref ++ S.take ℓ) decs clq ∧
      ∀ k ≤ (pref ++ S.take ℓ).length, 1 ≤ k →
        keep (decs.take k) (runDecisions ((pref ++ S.take ℓ).take k) (decs.take k) clq) = true := by
  induction S generalizing pref acc with
  | nil =>
    intro ℓ hℓ decs cfg
    obtain rfl : ℓ = 0 := Nat.le_zero.mp (by simpa using hℓ)
    simpa [searchLayers] using hacc decs cfg
  | cons v vs ih =>
    intro ℓ hℓ decs cfg
    cases ℓ with
    | zero => simpa [searchLayers] using hacc decs cfg
    | succ ℓ' =>
      have hℓ' : ℓ' ≤ vs.length := by simpa using hℓ
      have hacc_next : ∀ d c, (d, c) ∈ nextLayer clq keep v acc ↔
          d.length = (pref ++ [v]).length ∧ ValidDecisions clq (pref ++ [v]) d ∧
          c = runDecisions (pref ++ [v]) d clq ∧
          ∀ k ≤ (pref ++ [v]).length, 1 ≤ k →
            keep (d.take k) (runDecisions ((pref ++ [v]).take k) (d.take k) clq) = true := by
        intro d c; rw [mem_nextLayer_iff]
        constructor
        · rintro ⟨d₀, c₀, i, hmem₀, hi, rfl, rfl, hkeep⟩
          obtain ⟨hlen₀, hval₀, rfl, hprev⟩ := (hacc d₀ c₀).mp hmem₀
          have hval' : ValidDecisions clq (pref ++ [v]) (d₀ ++ [i]) := by
            rw [validDecisions_iff, forall₂_append_iff' hlen₀.symm]
            exact ⟨validDecisions_iff.mp hval₀, List.Forall₂.cons hi List.Forall₂.nil⟩
          have hrun' : runDecisions (pref ++ [v]) (d₀ ++ [i]) clq =
              applyDecision v i (runDecisions pref d₀ clq) := by
            rw [runDecisions_append hlen₀.symm, runDecisions_cons, runDecisions_nil]
          refine ⟨by simp [hlen₀], hval', hrun'.symm, fun k hk hk1 ↦ ?_⟩
          rw [List.length_append, List.length_singleton] at hk
          rcases Nat.lt_or_eq_of_le hk with hlt | rfl
          · have hk_le : k ≤ pref.length := Nat.lt_succ_iff.mp hlt
            rw [List.take_append_of_le_length hk_le,
              List.take_append_of_le_length (hlen₀ ▸ hk_le)]
            exact hprev k hk_le hk1
          · rw [List.take_of_length_le (by simp [hlen₀]),
              show (pref ++ [v]).take (pref.length + 1) = pref ++ [v] from
                List.take_of_length_le (by simp)]
            simpa [hrun'] using hkeep
        · rintro ⟨hlen, hval, hc, hprev⟩
          rcases List.eq_nil_or_concat d with rfl | ⟨d₀, i, rfl⟩
          · simp at hlen
          have hlen₀ : d₀.length = pref.length := by simpa using hlen
          have hval_and := validDecisions_iff.mp hval
          rw [List.concat_eq_append] at hval_and hlen hc hprev ⊢
          rw [forall₂_append_iff' hlen₀.symm] at hval_and
          have hval₀ : ValidDecisions clq pref d₀ := validDecisions_iff.mpr hval_and.1
          have hi : i ∈ cliquesOfVertex clq v := (List.forall₂_cons.mp hval_and.2).1
          have hrun' : runDecisions (pref ++ [v]) (d₀ ++ [i]) clq =
              applyDecision v i (runDecisions pref d₀ clq) := by
            rw [runDecisions_append hlen₀.symm, runDecisions_cons, runDecisions_nil]
          have hmem₀ : (d₀, runDecisions pref d₀ clq) ∈ acc := (hacc d₀ _).mpr ⟨hlen₀, hval₀, rfl,
            fun k hk hk1 ↦ by
              have hk' : k ≤ (pref ++ [v]).length := by simp [hk.trans (Nat.le_succ _)]
              have hp := hprev k hk' hk1
              rwa [List.take_append_of_le_length hk,
                List.take_append_of_le_length (hlen₀ ▸ hk)] at hp⟩
          have htop := hprev (pref.length + 1) (by simp) (by omega)
          rw [List.take_of_length_le (by simp [hlen₀]),
            show (pref ++ [v]).take (pref.length + 1) = pref ++ [v] from
              List.take_of_length_le (by simp), hrun'] at htop
          exact ⟨d₀, runDecisions pref d₀ clq, i, hmem₀, hi, rfl, hc.trans hrun',
            (hc.trans hrun') ▸ htop⟩
      have ih_res := ih (pref ++ [v]) (nextLayer clq keep v acc) hacc_next ℓ' hℓ' decs cfg
      simpa [searchLayers, List.append_assoc] using ih_res

private theorem searchLayers_root_acc {V : Type*} [DecidableEq V] {m : ℕ}
    (clq : Fin m → Finset V) (keep : List (Fin m) → (Fin m → Finset V) → Bool)
    (decs : List (Fin m)) (cfg : Fin m → Finset V) :
    (decs, cfg) ∈ ([([], clq)] : List (List (Fin m) × (Fin m → Finset V))) ↔
      decs.length = ([] : List V).length ∧ ValidDecisions clq [] decs ∧
      cfg = runDecisions [] decs clq ∧
      ∀ k ≤ ([] : List V).length, 1 ≤ k →
        keep (decs.take k) (runDecisions (([] : List V).take k) (decs.take k) clq) = true := by
  simp only [List.mem_singleton, Prod.mk.injEq, List.length_nil, validDecisions_iff,
    List.forall₂_nil_left_iff, List.length_eq_zero_iff, Nat.le_zero]
  constructor
  · rintro ⟨rfl, rfl⟩; refine ⟨rfl, rfl, rfl, fun k hk0 hk1 ↦ by omega⟩
  · rintro ⟨rfl, _, rfl, _⟩; exact ⟨rfl, rfl⟩

private theorem natCard_mem_list_eq_length {α : Type*} {L : List α}
    (hNodup : L.Nodup) : Nat.card { x : α // x ∈ L } = L.length := by
  classical
  let e : Fin L.length ≃ { x : α // x ∈ L } :=
    { toFun := fun i ↦ ⟨L[i], List.getElem_mem i.isLt⟩
      invFun := fun x ↦ ⟨L.idxOf x.1, List.idxOf_lt_length_of_mem x.2⟩
      left_inv := fun i ↦ Fin.ext (hNodup.idxOf_getElem i.val i.isLt)
      right_inv := fun x ↦ Subtype.ext (List.getElem_idxOf _) }
  rw [← Nat.card_fin L.length, Nat.card_congr e]

private theorem searchLayers_length {V : Type*} [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (keep : List (Fin m) → (Fin m → Finset V) → Bool) (rem : List V)
    (acc : List (List (Fin m) × (Fin m → Finset V))) :
    (searchLayers clq keep rem acc).length = rem.length + 1 := by
  induction rem generalizing acc <;> simp [searchLayers, *]

private theorem mem_allKeptDecs_iff {V : Type*} [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {keep : List (Fin m) → (Fin m → Finset V) → Bool}
    {S : List V} {decs : List (Fin m)} :
    decs ∈ allKeptDecs clq keep S ↔
      1 ≤ decs.length ∧ decs.length ≤ S.length ∧
      ValidDecisions clq (S.take decs.length) decs ∧
      ∀ k ≤ decs.length, 1 ≤ k →
        keep (decs.take k) (runDecisions (S.take k) (decs.take k) clq) = true := by
  have hlen_layers := searchLayers_length clq keep S [([], clq)]
  have htail_len : (searchLayers clq keep S [([], clq)]).tail.length = S.length := by
    simp [hlen_layers]
  simp only [allKeptDecs, List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨⟨d, cfg⟩, ⟨L, hL_mem, hmem⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL_mem
    have hj_lt : j + 1 < (searchLayers clq keep S [([], clq)]).length := by
      rw [htail_len] at hj; omega
    have hmem' : (d, cfg) ∈ (searchLayers clq keep S [([], clq)])[j + 1]'hj_lt := by
      simpa [List.getElem_tail] using hmem
    have hj_le : j + 1 ≤ S.length := by rw [htail_len] at hj; omega
    have hspec := (mem_searchLayers_iff S [] [([], clq)] (searchLayers_root_acc clq keep)
      (j + 1) hj_le d cfg).mp hmem'
    simp only [List.nil_append] at hspec
    have hlen_take : (S.take (j + 1)).length = j + 1 := by
      rw [List.length_take, Nat.min_eq_left hj_le]
    have hdlen : d.length = j + 1 := hspec.1.trans hlen_take
    refine ⟨hdlen ▸ Nat.succ_pos j, hdlen ▸ hj_le, ?_, fun k hk hk1 ↦ ?_⟩
    · rw [show S.take d.length = S.take (j + 1) by rw [hdlen]]; exact hspec.2.1
    · have hk_j : k ≤ j + 1 := hdlen ▸ hk
      have hkt : k ≤ (S.take (j + 1)).length := by rw [hlen_take]; exact hk_j
      simpa [List.take_take, Nat.min_eq_left hk_j] using hspec.2.2.2 k hkt hk1
  · rintro ⟨h1, hlen, hval, hkeep⟩
    have hm := (mem_searchLayers_iff S [] [([], clq)] (searchLayers_root_acc clq keep)
      decs.length hlen decs (runDecisions (S.take decs.length) decs clq)).mpr
      ⟨by simp [Nat.min_eq_left hlen], hval, rfl, fun k hk hk1 ↦ by
        have hk' : k ≤ decs.length := by
          simpa [List.length_take, Nat.min_eq_left hlen] using hk
        simpa [List.take_take, Nat.min_eq_left hk'] using hkeep k hk' hk1⟩
    have hm_tail :
        (decs, runDecisions (S.take decs.length) decs clq) ∈
          (searchLayers clq keep S [([], clq)]).tail[decs.length - 1]'(by
            rw [htail_len]; omega) := by
      have hid : (decs.length - 1) + 1 = decs.length := by omega
      simpa [List.getElem_tail, hid] using hm
    exact ⟨_, ⟨_, List.getElem_mem _, hm_tail⟩, rfl⟩

private theorem mem_leafKeptDecs_iff {V : Type*} [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {keep : List (Fin m) → (Fin m → Finset V) → Bool}
    {S : List V} {decs : List (Fin m)} :
    decs ∈ leafKeptDecs clq keep S ↔
      ValidDecisions clq S decs ∧
      ∀ k ≤ S.length, 1 ≤ k →
        keep (decs.take k) (runDecisions (S.take k) (decs.take k) clq) = true := by
  have hlen_layers := searchLayers_length clq keep S [([], clq)]
  simp only [leafKeptDecs, List.mem_map]
  constructor
  · rintro ⟨⟨d, cfg⟩, hmem, rfl⟩
    rw [List.getLast_eq_getElem] at hmem
    have hmem' : (d, cfg) ∈ (searchLayers clq keep S [([], clq)])[S.length]'(by omega) := by
      simpa [hlen_layers] using hmem
    have hspec := (mem_searchLayers_iff S [] [([], clq)] (searchLayers_root_acc clq keep)
      S.length le_rfl d cfg).mp hmem'
    simp only [List.nil_append, List.take_length] at hspec; exact ⟨hspec.2.1, hspec.2.2.2⟩
  · rintro ⟨hval, hkeep⟩
    have hm := (mem_searchLayers_iff S [] [([], clq)] (searchLayers_root_acc clq keep)
      S.length le_rfl decs (runDecisions S decs clq)).mpr
      ⟨by simpa using hval.length_eq.symm, by simpa using hval, by simp, by simpa using hkeep⟩
    have hmem_last : (decs, runDecisions S decs clq) ∈
        (searchLayers clq keep S [([], clq)]).getLast (by cases S <;> simp [searchLayers]) := by
      rw [List.getLast_eq_getElem]; simpa [hlen_layers] using hm
    exact ⟨(decs, runDecisions S decs clq), hmem_last, rfl⟩

private theorem card_nonRoot_of_searchLayers {V : Type*} [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} (hS : IsSharedVertList clq S)
    {keep : List (Fin m) → (Fin m → Finset V) → Bool}
    {P : List (Fin m) → (Fin m → Finset V) → Prop}
    (hP : ∀ decs cfg, keep decs cfg = true ↔ P decs cfg)
    (hroot : P [] clq) (hNodup : (allKeptDecs clq keep S).Nodup) :
    Nat.card { cfg : Fin m → Finset V //
      (∃ ℓ decs, ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
        cfg = runDecisions (S.take ℓ) decs clq ∧
        ∀ k ≤ ℓ, P (decs.take k) (runDecisions (S.take k) (decs.take k) clq)) ∧ cfg ≠ clq } =
      (allKeptDecs clq keep S).length := by
  classical
  have hne_root : ∀ ℓ decs, 1 ≤ ℓ → ℓ ≤ S.length → ValidDecisions clq (S.take ℓ) decs →
      runDecisions (S.take ℓ) decs clq ≠ clq := fun ℓ decs h1 hℓ hval heq ↦ by
    have h0val : ValidDecisions clq (S.take 0) ([] : List (Fin m)) := by simp
    have hpair := validDecisions_runDecisions_injective hS hℓ (Nat.zero_le _) hval h0val
      (by simpa using heq)
    omega
  let e : { d : List (Fin m) // d ∈ allKeptDecs clq keep S } ≃
      { cfg : Fin m → Finset V //
        (∃ ℓ decs, ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
          cfg = runDecisions (S.take ℓ) decs clq ∧
          ∀ k ≤ ℓ, P (decs.take k) (runDecisions (S.take k) (decs.take k) clq)) ∧
        cfg ≠ clq } :=
    Equiv.ofBijective
      (fun d ↦
        have hm := mem_allKeptDecs_iff.mp d.2
        ⟨runDecisions (S.take d.1.length) d.1 clq,
          ⟨d.1.length, d.1, hm.2.1, hm.2.2.1, rfl, fun k hk ↦ by
            cases k with
            | zero => simpa using hroot
            | succ k' => exact (hP _ _).mp (hm.2.2.2 (k' + 1) hk (by omega))⟩,
          hne_root d.1.length d.1 hm.1 hm.2.1 hm.2.2.1⟩)
      ⟨fun d₁ d₂ hEq ↦ by
        have hm₁ := mem_allKeptDecs_iff.mp d₁.2; have hm₂ := mem_allKeptDecs_iff.mp d₂.2
        exact Subtype.ext (validDecisions_runDecisions_injective hS hm₁.2.1 hm₂.2.1
          hm₁.2.2.1 hm₂.2.2.1 (congrArg Subtype.val hEq)).2,
      fun ⟨cfg, ⟨ℓ, decs, hℓ, hval, hcfg, hno⟩, hne⟩ ↦ by
        have h1 : 1 ≤ ℓ := by
          by_contra h0
          obtain rfl : ℓ = 0 := by omega
          have hnil : decs = [] := by rw [validDecisions_iff] at hval; simpa using hval
          subst hnil; exact hne (by simpa using hcfg)
        have hlen : decs.length = ℓ := by
          simpa [List.length_take, Nat.min_eq_left hℓ] using hval.length_eq.symm
        have hd_mem : decs ∈ allKeptDecs clq keep S := mem_allKeptDecs_iff.mpr
          ⟨hlen ▸ h1, hlen ▸ hℓ, hlen ▸ hval, fun k hk _ ↦ (hP _ _).mpr (hno k (hlen ▸ hk))⟩
        exact ⟨⟨decs, hd_mem⟩, Subtype.ext (by simpa [hlen] using hcfg.symm)⟩⟩
  rw [← Nat.card_congr e, natCard_mem_list_eq_length hNodup]

private theorem card_leaves_of_searchLayers {V : Type*} [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} (hS : IsSharedVertList clq S)
    {keep : List (Fin m) → (Fin m → Finset V) → Bool}
    {P : List (Fin m) → (Fin m → Finset V) → Prop}
    (hP : ∀ decs cfg, keep decs cfg = true ↔ P decs cfg)
    (hroot : P [] clq) (hNodup : (leafKeptDecs clq keep S).Nodup) :
    Nat.card { cfg : Fin m → Finset V //
      ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq ∧
        ∀ k ≤ S.length, P (decs.take k) (runDecisions (S.take k) (decs.take k) clq) } =
      (leafKeptDecs clq keep S).length := by
  classical
  let e : { d : List (Fin m) // d ∈ leafKeptDecs clq keep S } ≃
      { cfg : Fin m → Finset V //
        ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq ∧
          ∀ k ≤ S.length, P (decs.take k) (runDecisions (S.take k) (decs.take k) clq) } :=
    Equiv.ofBijective
      (fun d ↦
        have hm := mem_leafKeptDecs_iff.mp d.2
        ⟨runDecisions S d.1 clq, d.1, hm.1, rfl, fun k hk ↦ by
          cases k with
          | zero => simpa using hroot
          | succ k' => exact (hP _ _).mp (hm.2 (k' + 1) hk (by omega))⟩)
      ⟨fun d₁ d₂ hEq ↦ by
        have hm₁ := mem_leafKeptDecs_iff.mp d₁.2; have hm₂ := mem_leafKeptDecs_iff.mp d₂.2
        exact Subtype.ext (validDecisions_runDecisions_injective hS le_rfl le_rfl
          (by simpa using hm₁.1) (by simpa using hm₂.1)
          (by simpa using congrArg Subtype.val hEq)).2,
      fun ⟨cfg, decs, hval, hcfg, hno⟩ ↦
        ⟨⟨decs, mem_leafKeptDecs_iff.mpr ⟨hval, fun k hk _ ↦ (hP _ _).mpr (hno k hk)⟩⟩,
          Subtype.ext hcfg.symm⟩⟩
  rw [← Nat.card_congr e, natCard_mem_list_eq_length hNodup]

end SharedHelpers

section FamilyGmn

/-- Benchmark graph `G_{m,n}` on `Fin (m + n - 1)`: `n` cliques `{i, ..., i + m - 1}` of size
`m`. -/
def gmnGraph (m n : ℕ) : SimpleGraph (Fin (m + n - 1)) where
  Adj u v := u ≠ v ∧ ∃ i : Fin n, i.1 ≤ u.1 ∧ u.1 < i.1 + m ∧ i.1 ≤ v.1 ∧ v.1 < i.1 + m
  symm := ⟨fun _ _ ⟨hne, i, h1, h2, h3, h4⟩ ↦ ⟨hne.symm, i, h3, h4, h1, h2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `gmnGraph` adjacency. -/
lemma gmnGraph_adj_def (m n : ℕ) (u v : Fin (m + n - 1)) :
    (gmnGraph m n).Adj u v =
      (u ≠ v ∧ ∃ i : Fin n, i.1 ≤ u.1 ∧ u.1 < i.1 + m ∧ i.1 ≤ v.1 ∧ v.1 < i.1 + m) := rfl

/-- Adjacency characterization for `gmnGraph`. -/
@[simp, grind =]
theorem gmnGraph_adj_iff {m n : ℕ} {u v : Fin (m + n - 1)} :
    (gmnGraph m n).Adj u v ↔
      u ≠ v ∧ ∃ i : Fin n, i.1 ≤ u.1 ∧ u.1 < i.1 + m ∧ i.1 ≤ v.1 ∧ v.1 < i.1 + m :=
  Iff.rfl

instance (m n : ℕ) : DecidableRel (gmnGraph m n).Adj := fun _ _ ↦
  decidable_of_iff' _ gmnGraph_adj_iff

/-- The `n` maximal cliques of `G_{m,n}`: `gmnClq m n i = {j | i ≤ j < i + m}`. -/
def gmnClq (m n : ℕ) (i : Fin n) : Finset (Fin (m + n - 1)) :=
  Finset.univ.filter fun u : Fin (m + n - 1) ↦ i.1 ≤ u.1 ∧ u.1 < i.1 + m

/-- Definitional expansion of `gmnClq`. -/
lemma gmnClq_def (m n : ℕ) (i : Fin n) :
    gmnClq m n i = Finset.univ.filter fun u : Fin (m + n - 1) ↦ i.1 ≤ u.1 ∧ u.1 < i.1 + m := rfl

/-- Membership characterization for `gmnClq`. -/
@[simp, grind =]
theorem mem_gmnClq_iff {m n : ℕ} {i : Fin n} {u : Fin (m + n - 1)} :
    u ∈ gmnClq m n i ↔ i.1 ≤ u.1 ∧ u.1 < i.1 + m := by
  simp [gmnClq_def]

private theorem isClique_gmnClq {m n : ℕ} (i : Fin n) :
    (gmnGraph m n).IsClique (gmnClq m n i : Set (Fin (m + n - 1))) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_gmnClq_iff] at hu hv
  exact ⟨huv, i, hu.1, hu.2, hv.1, hv.2⟩

/-- `gmnClq m n` is a duplicate-free enumeration of all maximal cliques of `gmnGraph m n` for
`m ≥ 2` and `n ≥ 1`. -/
theorem isMaximalCliqueEnum_gmnGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    IsMaximalCliqueEnum (gmnGraph m n) (gmnClq m n) := by
  rw [isMaximalCliqueEnum_iff]
  refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm' : (⟨i.1, by omega⟩ : Fin (m + n - 1)) ∈ gmnClq m n j := by
        rw [← hij, mem_gmnClq_iff]; exact ⟨le_rfl, by dsimp; omega⟩
      rw [mem_gmnClq_iff] at hm'; dsimp at hm'; omega
    · have hm' : (⟨j.1, by omega⟩ : Fin (m + n - 1)) ∈ gmnClq m n i := by
        rw [hij, mem_gmnClq_iff]; exact ⟨le_rfl, by dsimp; omega⟩
      rw [mem_gmnClq_iff] at hm'; dsimp at hm'; omega
  · constructor
    · rintro ⟨i, rfl⟩
      rw [isMaximalClique_iff_forall_notMem]
      refine ⟨⟨⟨i.1, by omega⟩, by rw [mem_gmnClq_iff]; dsimp; omega⟩, isClique_gmnClq i,
        fun x hx ↦ ?_⟩
      rw [mem_gmnClq_iff] at hx
      by_cases hlt : x.1 < i.1
      · refine ⟨⟨i.1 + m - 1, by omega⟩, by rw [mem_gmnClq_iff]; dsimp; omega, ?_⟩
        rw [gmnGraph_adj_iff]
        rintro ⟨_, j, hj1, hj2, hj3, hj4⟩
        dsimp at hj3 hj4; omega
      · refine ⟨⟨i.1, by omega⟩, by rw [mem_gmnClq_iff]; dsimp; omega, ?_⟩
        rw [gmnGraph_adj_iff]
        rintro ⟨_, j, hj1, hj2, hj3, hj4⟩
        dsimp at hj3 hj4; omega
    · intro hC
      rw [isMaximalClique_iff] at hC
      have hne : C.Nonempty := hC.1
      let a := C.min' hne
      let b := C.max' hne
      have haC : a ∈ C := C.min'_mem hne
      have hbC : b ∈ C := C.max'_mem hne
      obtain ⟨i, hi⟩ : ∃ i : Fin n, C ⊆ gmnClq m n i := by
        by_cases hab : a = b
        · have ha_lt : a.1 < m + n - 1 := a.isLt
          by_cases han : a.1 < n
          · refine ⟨⟨a.1, han⟩, fun x hx ↦ ?_⟩
            have hxa : a ≤ x := C.min'_le x hx
            have hxb : x ≤ b := C.le_max' x hx
            have hval : x = a := le_antisymm (hab ▸ hxb) hxa
            subst hval; rw [mem_gmnClq_iff]; dsimp; omega
          · refine ⟨⟨n - 1, by omega⟩, fun x hx ↦ ?_⟩
            have hxa : a ≤ x := C.min'_le x hx
            have hxb : x ≤ b := C.le_max' x hx
            have hval : x = a := le_antisymm (hab ▸ hxb) hxa
            subst hval; rw [mem_gmnClq_iff]; dsimp; omega
        · obtain ⟨_, i, hai1, hai2, hbi1, hbi2⟩ := hC.2.prop haC hbC hab
          refine ⟨i, fun x hx ↦ ?_⟩
          have hax : a.1 ≤ x.1 := C.min'_le x hx
          have hxb : x.1 ≤ b.1 := C.le_max' x hx
          rw [mem_gmnClq_iff]; omega
      have heq : (C : Set (Fin (m + n - 1))) = (gmnClq m n i : Set _) :=
        hC.2.eq_of_le (isClique_gmnClq i) hi
      exact ⟨i, (Finset.coe_inj.mp heq).symm⟩

/-- `gmnGraph m n` (`m ≥ 2`, `n ≥ 1`) has `m + n - 1` vertices. -/
theorem card_vertices_gmnGraph (m n : ℕ) : Fintype.card (Fin (m + n - 1)) = m + n - 1 :=
  Fintype.card_fin _

/-- Maximal clique-partition counts for benchmark instances `G_{3,2}`, `G_{3,3}`, `G_{3,4}`
verified via `enumerateMCP_length_eq_card`. -/
theorem card_maximalCliquePartitions_gmnGraph_3_2 :
    Nat.card { P : Finset (Finset (Fin (3 + 2 - 1))) //
        IsMaximalCliquePartition (gmnGraph 3 2) P } = 4 := by
  rw [← enumerateMCP_length_eq_card (isMaximalCliqueEnum_gmnGraph (by omega) (by omega))
    (isSharedVertList_sharedVertsFin (gmnClq 3 2))]; decide

/-- Maximal clique-partition count for `G_{3,3}` (`5`). -/
theorem card_maximalCliquePartitions_gmnGraph_3_3 :
    Nat.card { P : Finset (Finset (Fin (3 + 3 - 1))) //
        IsMaximalCliquePartition (gmnGraph 3 3) P } = 5 := by
  rw [← enumerateMCP_length_eq_card (isMaximalCliqueEnum_gmnGraph (by omega) (by omega))
    (isSharedVertList_sharedVertsFin (gmnClq 3 3))]; decide

/-- Maximal clique-partition count for `G_{3,4}` (`7`). -/
theorem card_maximalCliquePartitions_gmnGraph_3_4 :
    Nat.card { P : Finset (Finset (Fin (3 + 4 - 1))) //
        IsMaximalCliquePartition (gmnGraph 3 4) P } = 7 := by
  rw [← enumerateMCP_length_eq_card (isMaximalCliqueEnum_gmnGraph (by omega) (by omega))
    (isSharedVertList_sharedVertsFin (gmnClq 3 4))]; decide

end FamilyGmn

section Example1_Empi

/-- Maximal clique enumeration of `empiGraph`: `C_0 = {0,1,2}`, `C_1 = {0,3}`, `C_2 = {3,4}`,
`C_3 = {3,5}` (0-indexed for `{x_1, ..., x_6}`). -/
def empiClq : Fin 4 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {0, 3}
  | 2 => {3, 4}
  | 3 => {3, 5}

/-- Definitional expansion of `empiClq`. -/
lemma empiClq_def :
    empiClq = fun | 0 => ({0, 1, 2} : Finset (Fin 6)) | 1 => {0, 3} | 2 => {3, 4} | 3 => {3, 5} :=
  rfl

/-- Six-vertex graph on `Fin 6` (`0..5` for `{x_1,...,x_6}`) with triangle `{0,1,2}` and edges
`{0,3}`, `{3,4}`, `{3,5}`. -/
def empiGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ∃ k : Fin 4, u ∈ empiClq k ∧ v ∈ empiClq k
  symm := ⟨fun _ _ ⟨hne, k, hu, hv⟩ ↦ ⟨hne.symm, k, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `empiGraph` adjacency. -/
lemma empiGraph_adj_def (u v : Fin 6) :
    empiGraph.Adj u v = (u ≠ v ∧ ∃ k : Fin 4, u ∈ empiClq k ∧ v ∈ empiClq k) := rfl

/-- Shared vertex list `S = [3, 0]` (`[x_4, x_1]`) for `empiGraph`. -/
def empiShared : List (Fin 6) := [3, 0]

/-- Definitional expansion of `empiShared`. -/
lemma empiShared_def : empiShared = [3, 0] := rfl

/-- Adjacency characterization for `empiGraph`. -/
@[simp, grind =]
theorem empiGraph_adj_iff {u v : Fin 6} :
    empiGraph.Adj u v ↔ u ≠ v ∧ ∃ k : Fin 4, u ∈ empiClq k ∧ v ∈ empiClq k :=
  Iff.rfl

instance : DecidableRel empiGraph.Adj := fun _ _ ↦ decidable_of_iff' _ empiGraph_adj_iff

private theorem isClique_empiClq (k : Fin 4) : empiGraph.IsClique (empiClq k : Set (Fin 6)) :=
  fun _ hu _ hv huv ↦ ⟨huv, k, hu, hv⟩

/-- `empiClq` is a duplicate-free enumeration of all maximal cliques of `empiGraph`. -/
theorem isMaximalCliqueEnum_empiGraph : IsMaximalCliqueEnum empiGraph empiClq := by
  rw [isMaximalCliqueEnum_iff]
  refine ⟨by decide, fun C ↦ ?_⟩
  constructor
  · rintro ⟨k, rfl⟩
    rw [isMaximalClique_iff_forall_notMem]
    refine ⟨?_, isClique_empiClq k, fun x hx ↦
      (show ∀ k : Fin 4, ∀ x : Fin 6, x ∉ empiClq k → ∃ y ∈ empiClq k, ¬ empiGraph.Adj x y by
        decide) k x hx⟩
    fin_cases k <;> decide
  · intro hC
    rw [isMaximalClique_iff] at hC
    have hadj : ∀ {u v : Fin 6}, u ∈ C → v ∈ C → u ≠ v → empiGraph.Adj u v :=
      fun hu hv huv ↦ hC.2.prop hu hv huv
    have hsub : ∃ k : Fin 4, C ⊆ empiClq k := by
      by_cases h1 : 1 ∈ C ∨ 2 ∈ C
      · refine ⟨0, fun x hx ↦ ?_⟩
        obtain ⟨y, hyC, hy1, hy0⟩ : ∃ y ∈ C, (y = 1 ∨ y = 2) ∧ y ∈ empiClq 0 :=
          h1.elim (fun h ↦ ⟨1, h, Or.inl rfl, by decide⟩)
            (fun h ↦ ⟨2, h, Or.inr rfl, by decide⟩)
        by_cases hxy : x = y
        · exact hxy ▸ hy0
        · have ha := hadj hx hyC hxy
          fin_cases x <;>
            first | decide | (rcases hy1 with rfl | rfl <;> exact absurd ha (by decide))
      · push Not at h1
        by_cases h4 : 4 ∈ C
        · refine ⟨2, fun x hx ↦ ?_⟩
          by_cases hx4 : x = 4
          · subst hx4; decide
          · have ha := hadj hx h4 hx4
            fin_cases x <;> first | exact absurd ha (by decide) | decide
        · by_cases h5 : 5 ∈ C
          · refine ⟨3, fun x hx ↦ ?_⟩
            by_cases hx5 : x = 5
            · subst hx5; decide
            · have ha := hadj hx h5 hx5
              fin_cases x <;> first | exact absurd ha (by decide) | decide
          · refine ⟨1, fun x hx ↦ ?_⟩
            fin_cases x <;> first | decide | exact absurd hx h1.1 |
              exact absurd hx h1.2 | exact absurd hx h4 | exact absurd hx h5
    obtain ⟨k, hk⟩ := hsub
    exact ⟨k, (Finset.coe_inj.mp (hC.2.eq_of_le (isClique_empiClq k) hk)).symm⟩

/-- `empiShared = [3, 0]` is a valid shared-vertex list for `empiClq`. -/
theorem isSharedVertList_empiGraph : IsSharedVertList empiClq empiShared := by
  refine ⟨by decide, fun v ↦ ?_⟩
  rw [cliqueMult_def, ← cliquesOfVertexExec_eq]
  exact (show ∀ w : Fin 6, w ∈ empiShared ↔ 1 < (cliquesOfVertexExec empiClq w).card by decide) v

/-- The unpruned search tree `\mathbb{T}^S(empiGraph)` has `6` leaf configurations. -/
theorem card_leafSearchTree_empiGraph :
    Nat.card { cfg : Fin 4 → Finset (Fin 6) // IsLeafSearchTree empiClq empiShared cfg } = 6 := by
  rw [card_leafSearchTree_eq_prod isMaximalCliqueEnum_empiGraph isSharedVertList_empiGraph]
  simp_rw [cliqueMult_def, ← cliquesOfVertexExec_eq]; decide

/-- `empiGraph` has `3` maximal clique-partitions. -/
theorem card_maximalCliquePartitions_empiGraph :
    Nat.card { P : Finset (Finset (Fin 6)) // IsMaximalCliquePartition empiGraph P } = 3 := by
  rw [← enumerateMCP_length_eq_card isMaximalCliqueEnum_empiGraph isSharedVertList_empiGraph]
  decide

/-- `enumerateMCP empiClq empiShared` produces the exact 3 maximal clique-partitions of
`empiGraph`. -/
theorem enumerateMCP_empiGraph :
    enumerateMCP empiClq empiShared =
      [({{1, 2}, {0, 3}, {4}, {5}} : Finset (Finset (Fin 6))),
       ({{0, 1, 2}, {3, 4}, {5}} : Finset (Finset (Fin 6))),
       ({{0, 1, 2}, {4}, {3, 5}} : Finset (Finset (Fin 6)))] := by decide

end Example1_Empi

section Example2And3_Dumbo

/-- Maximal clique enumeration of `dumboGraph` (0-indexed `0..6` for vertices `1..7`):
`C_0 = {0,1,2}`, `C_1 = {1,2,3}`, `C_2 = {3,4,5}`, `C_3 = {4,5,6}`. -/
def dumboClq : Fin 4 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {3, 4, 5}
  | 3 => {4, 5, 6}

/-- Definitional expansion of `dumboClq`. -/
lemma dumboClq_def :
    dumboClq = fun
      | 0 => ({0, 1, 2} : Finset (Fin 7)) | 1 => {1, 2, 3} | 2 => {3, 4, 5}
      | 3 => {4, 5, 6} := rfl

/-- Seven-vertex graph on `Fin 7` (`0..6` for `1..7`) consisting of two `K_4 - e` diamonds sharing
vertex `3`. -/
def dumboGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ∃ k : Fin 4, u ∈ dumboClq k ∧ v ∈ dumboClq k
  symm := ⟨fun _ _ ⟨hne, k, hu, hv⟩ ↦ ⟨hne.symm, k, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `dumboGraph` adjacency. -/
lemma dumboGraph_adj_def (u v : Fin 7) :
    dumboGraph.Adj u v = (u ≠ v ∧ ∃ k : Fin 4, u ∈ dumboClq k ∧ v ∈ dumboClq k) := rfl

/-- Shared vertex list `S = [1, 2, 3, 4, 5]` (`[2, 3, 4, 5, 6]`) for `dumboGraph`. -/
def dumboShared : List (Fin 7) := [1, 2, 3, 4, 5]

/-- Definitional expansion of `dumboShared`. -/
lemma dumboShared_def : dumboShared = [1, 2, 3, 4, 5] := rfl

/-- Adjacency characterization for `dumboGraph`. -/
@[simp, grind =]
theorem dumboGraph_adj_iff {u v : Fin 7} :
    dumboGraph.Adj u v ↔ u ≠ v ∧ ∃ k : Fin 4, u ∈ dumboClq k ∧ v ∈ dumboClq k :=
  Iff.rfl

instance : DecidableRel dumboGraph.Adj := fun _ _ ↦ decidable_of_iff' _ dumboGraph_adj_iff

private theorem isClique_dumboClq (k : Fin 4) : dumboGraph.IsClique (dumboClq k : Set (Fin 7)) :=
  fun _ hu _ hv huv ↦ ⟨huv, k, hu, hv⟩

/-- `dumboClq` is a duplicate-free enumeration of all maximal cliques of `dumboGraph`. -/
theorem isMaximalCliqueEnum_dumboGraph : IsMaximalCliqueEnum dumboGraph dumboClq := by
  rw [isMaximalCliqueEnum_iff]
  refine ⟨by decide, fun C ↦ ?_⟩
  constructor
  · rintro ⟨k, rfl⟩
    rw [isMaximalClique_iff_forall_notMem]
    refine ⟨?_, isClique_dumboClq k, fun x hx ↦
      (show ∀ k : Fin 4, ∀ x : Fin 7, x ∉ dumboClq k → ∃ y ∈ dumboClq k, ¬ dumboGraph.Adj x y by
        decide) k x hx⟩
    fin_cases k <;> decide
  · intro hC
    rw [isMaximalClique_iff] at hC
    have hadj : ∀ {u v : Fin 7}, u ∈ C → v ∈ C → u ≠ v → dumboGraph.Adj u v :=
      fun hu hv huv ↦ hC.2.prop hu hv huv
    have hsub : ∃ k : Fin 4, C ⊆ dumboClq k := by
      by_cases h0 : 0 ∈ C
      · refine ⟨0, fun x hx ↦ ?_⟩
        by_cases hx0 : x = 0
        · subst hx0; decide
        · have ha := hadj hx h0 hx0; fin_cases x <;> first | exact absurd ha (by decide) | decide
      · by_cases h6 : 6 ∈ C
        · refine ⟨3, fun x hx ↦ ?_⟩
          by_cases hx6 : x = 6
          · subst hx6; decide
          · have ha := hadj hx h6 hx6; fin_cases x <;> first | exact absurd ha (by decide) | decide
        · by_cases h12 : 1 ∈ C ∨ 2 ∈ C
          · refine ⟨1, fun x hx ↦ ?_⟩
            obtain ⟨y, hyC, hy1, hy⟩ : ∃ y ∈ C, (y = 1 ∨ y = 2) ∧ y ∈ dumboClq 1 :=
              h12.elim (fun h ↦ ⟨1, h, Or.inl rfl, by decide⟩)
                (fun h ↦ ⟨2, h, Or.inr rfl, by decide⟩)
            by_cases hxy : x = y
            · exact hxy ▸ hy
            · have ha := hadj hx hyC hxy
              fin_cases x <;> first | exact absurd hx h0 | exact absurd hx h6 | decide |
                (rcases hy1 with rfl | rfl <;> exact absurd ha (by decide))
          · push Not at h12
            refine ⟨2, fun x hx ↦ ?_⟩
            fin_cases x <;> first | decide | exact absurd hx h0 | exact absurd hx h6 |
              exact absurd hx h12.1 | exact absurd hx h12.2
    obtain ⟨k, hk⟩ := hsub
    exact ⟨k, (Finset.coe_inj.mp (hC.2.eq_of_le (isClique_dumboClq k) hk)).symm⟩

/-- `dumboShared = [1, 2, 3, 4, 5]` is a valid shared-vertex list for `dumboClq`. -/
theorem isSharedVertList_dumboGraph : IsSharedVertList dumboClq dumboShared := by
  refine ⟨by decide, fun v ↦ ?_⟩
  rw [cliqueMult_def, ← cliquesOfVertexExec_eq]
  exact (show ∀ w : Fin 7, w ∈ dumboShared ↔ 1 < (cliquesOfVertexExec dumboClq w).card by
    decide) v

/-- The unpruned search tree `\mathbb{T}^S(dumboGraph)` has `32` leaf configurations. -/
theorem card_leafSearchTree_dumboGraph :
    Nat.card { cfg : Fin 4 → Finset (Fin 7) // IsLeafSearchTree dumboClq dumboShared cfg } =
      32 := by
  rw [card_leafSearchTree_eq_prod isMaximalCliqueEnum_dumboGraph isSharedVertList_dumboGraph]
  simp_rw [cliqueMult_def, ← cliquesOfVertexExec_eq]; decide

/-- `dumboGraph` has `7` maximal clique-partitions. -/
theorem card_maximalCliquePartitions_dumboGraph :
    Nat.card { P : Finset (Finset (Fin 7)) // IsMaximalCliquePartition dumboGraph P } = 7 := by
  rw [← enumerateMCP_length_eq_card isMaximalCliqueEnum_dumboGraph isSharedVertList_dumboGraph]
  decide

/-- `enumerateMCP dumboClq dumboShared` lists all 7 maximal clique-partitions of `dumboGraph`. -/
theorem enumerateMCP_dumboGraph :
    enumerateMCP dumboClq dumboShared =
      [({{0, 1, 2}, {3, 4, 5}, {6}} : Finset (Finset (Fin 7))),
       ({{0, 1, 2}, {3, 4}, {5, 6}} : Finset (Finset (Fin 7))),
       ({{0, 1, 2}, {3, 5}, {4, 6}} : Finset (Finset (Fin 7))),
       ({{0, 1, 2}, {3}, {4, 5, 6}} : Finset (Finset (Fin 7))),
       ({{0, 1}, {2, 3}, {4, 5, 6}} : Finset (Finset (Fin 7))),
       ({{0, 2}, {1, 3}, {4, 5, 6}} : Finset (Finset (Fin 7))),
       ({{0}, {1, 2, 3}, {4, 5, 6}} : Finset (Finset (Fin 7)))] := by decide

/-- Distinct leaf configurations `cfg₁` (`[0,0,1,3,3]`) and `cfg₅` (`[0,0,2,3,3]`) in
`\mathbb{T}^S_{!(T1)}(dumboGraph)` both represent `{{0,1,2}, {3}, {4,5,6}}` (not
`{{0,1,2}, {3,4,5}, {6}}`). -/
theorem dumbo_cfg1_repr_eq_cfg5_repr :
    let cfg₁ := runDecisions dumboShared [0, 0, 1, 3, 3] dumboClq
    let cfg₅ := runDecisions dumboShared [0, 0, 2, 3, 3] dumboClq
    IsLeafT1Tree dumboClq dumboShared cfg₁ ∧
      IsLeafT1Tree dumboClq dumboShared cfg₅ ∧
      cfg₁ ≠ cfg₅ ∧
      cfgRepr cfg₁ = cfgRepr cfg₅ ∧
      cfgRepr cfg₁ = ({{0, 1, 2}, {3}, {4, 5, 6}} : Finset (Finset (Fin 7))) ∧
      cfgRepr cfg₁ ≠ ({{0, 1, 2}, {3, 4, 5}, {6}} : Finset (Finset (Fin 7))) := by
  let cfg₁ := runDecisions dumboShared [0, 0, 1, 3, 3] dumboClq
  let cfg₅ := runDecisions dumboShared [0, 0, 2, 3, 3] dumboClq
  have hval1 : ValidDecisions dumboClq dumboShared [0, 0, 1, 3, 3] := by
    rw [validDecisions_iff]; simp [dumboShared, dumboClq]
  have hval5 : ValidDecisions dumboClq dumboShared [0, 0, 2, 3, 3] := by
    rw [validDecisions_iff]; simp [dumboShared, dumboClq]
  have hno1 : ∀ k : Fin 6,
      ¬ isT1Bool dumboClq (rigidCliquesExec dumboClq) ([0, 0, 1, 3, 3].take k.1)
        (runDecisions (dumboShared.take k.1) ([0, 0, 1, 3, 3].take k.1) dumboClq) = true := by
    decide
  have hno5 : ∀ k : Fin 6,
      ¬ isT1Bool dumboClq (rigidCliquesExec dumboClq) ([0, 0, 2, 3, 3].take k.1)
        (runDecisions (dumboShared.take k.1) ([0, 0, 2, 3, 3].take k.1) dumboClq) = true := by
    decide
  refine ⟨⟨[0, 0, 1, 3, 3], hval1, rfl, fun k hk ↦ ?_⟩,
    ⟨[0, 0, 2, 3, 3], hval5, rfl, fun k hk ↦ ?_⟩, by decide, by decide, by decide, by decide⟩
  · rw [← isT1Bool_eq_true_iff]; exact hno1 ⟨k, by simp [dumboShared] at hk; omega⟩
  · rw [← isT1Bool_eq_true_iff]; exact hno5 ⟨k, by simp [dumboShared] at hk; omega⟩

/-- `\mathbb{T}^S_{!(T1)}(dumboGraph)` has `25` non-root nodes and `8` leaves. -/
theorem dumbo_T1_counts :
    Nat.card { cfg : Fin 4 → Finset (Fin 7) //
        InT1Tree dumboClq dumboShared cfg ∧ cfg ≠ dumboClq } = 25 ∧
      Nat.card { cfg : Fin 4 → Finset (Fin 7) // IsLeafT1Tree dumboClq dumboShared cfg } = 8 := by
  let keep := fun d c ↦ !isT1Bool dumboClq (rigidCliquesExec dumboClq) d c
  have hP : ∀ d c, keep d c = true ↔ ¬ IsT1Node dumboClq d c := fun d c ↦ by
    dsimp only [keep]
    rw [Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, isT1Bool_eq_true_iff]
  have hroot : ¬ IsT1Node dumboClq [] dumboClq := not_isT1Node_nil _ _
  have h1 := card_nonRoot_of_searchLayers isSharedVertList_dumboGraph hP hroot (by decide)
  have h2 := card_leaves_of_searchLayers isSharedVertList_dumboGraph hP hroot (by decide)
  exact ⟨h1.trans (by decide), h2.trans (by decide)⟩

/-- `\mathbb{T}^S_{!(T1,T2)}(dumboGraph)` has `22` non-root nodes and `7` leaves. -/
theorem dumbo_T12_counts :
    Nat.card { cfg : Fin 4 → Finset (Fin 7) //
        InT12Tree dumboClq dumboShared cfg ∧ cfg ≠ dumboClq } = 22 ∧
      Nat.card { cfg : Fin 4 → Finset (Fin 7) // IsLeafT12Tree dumboClq dumboShared cfg } = 7 := by
  let keep := fun d c ↦
    !isT1Bool dumboClq (rigidCliquesExec dumboClq) d c &&
      !isT2Bool dumboClq (rigidCliquesExec dumboClq) d c
  have hP : ∀ d c, keep d c = true ↔ ¬ IsT1Node dumboClq d c ∧ ¬ IsT2Node dumboClq d c :=
    fun d c ↦ by
      dsimp only [keep]
      rw [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_eq_eq_eq_not, Bool.not_true,
        ← Bool.not_eq_true, ← Bool.not_eq_true, isT1Bool_eq_true_iff, isT2Bool_eq_true_iff]
  have hroot : ¬ IsT1Node dumboClq [] dumboClq ∧ ¬ IsT2Node dumboClq [] dumboClq :=
    ⟨not_isT1Node_nil _ _, not_isT2Node_nil _ _⟩
  have h1 := card_nonRoot_of_searchLayers isSharedVertList_dumboGraph hP hroot (by decide)
  have h2 := card_leaves_of_searchLayers isSharedVertList_dumboGraph hP hroot (by decide)
  exact ⟨h1.trans (by decide), h2.trans (by decide)⟩

end Example2And3_Dumbo

end Papers.arxiv_2309_13800
