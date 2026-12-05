module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Penny Haxell, Ross J. Kang,
   Ronen Wdowinski, "A Precise Condition for Independent Transversals in Bipartite Covers",
   arXiv:2308.14778, https://arxiv.org/abs/2308.14778, DOI: https://doi.org/10.1137/23m1600384.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.Combinatorics.SimpleGraph.CoverGraph
public import PaperLib.Combinatorics.SimpleGraph.IndependentTransversal

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Disjoint Graph Joining and Structural Operations for Bipartite Covers

Formalization of disjoint vertex-partitioned graph joining (`join-bipartite`),
`(k_A, k_B, D_A, D_B)`-graphs, deficits, and class-distribution, shrinking, and degree-weakening
operations for Cambie, Haxell, Kang, and Wdowinski, *A Precise Condition for Independent
Transversals in Bipartite Covers* (`arXiv:2308.14778`), under standard Lean axioms.

## Main declarations

- `join_bipartite_not_hasIndepTransversal`, `join_bipartite_card_parts`: joining lemma and
  part-count formula `m(H) + m(J) - 1`.
- `KBDAGraph`, `KBDAGraph.aDeficit`, `KBDAGraph.bDeficit`, `KBDAGraph.IsFull`,
  `KBDAGraph.toBipartiteCoverGraph`: `(k_A, k_B, D_A, D_B)`-graphs, deficits, and cover graph.
- `KBDAGraph.swapSides`, `KBDAGraph.baseCompleteBipartite`, `KBDAGraph.joinDistributeA`,
  `KBDAGraph.joinDistributeB`, `KBDAGraph.shrinkAClassesTo`, `KBDAGraph.shrinkSingleAClass`,
  `KBDAGraph.weakenDegA`, `KBDAGraph.weakenDegB`: structural graph operations.

## Source correspondence

Corresponds to `bihaxell.tex`:
- `join-bipartite`: `join_bipartite_not_hasIndepTransversal`, `join_bipartite_card_parts`.
- `(k_A, k_B, D_A, D_B)`-graphs and deficits: `KBDAGraph` and its structural operations.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_14778

open SimpleGraph

/-- Disjoint graph joining (`join-bipartite`): distributing one partition class of `J` into the
parts of `H` preserves the absence of an independent transversal. -/
theorem join_bipartite_not_hasIndepTransversal {W₁ W₂ ι₁ ι₂ : Type*}
    {H : SimpleGraph W₁} {J : SimpleGraph W₂} {L₁ : ι₁ → Set W₁} {L₂ : ι₂ → Set W₂}
    (hL₁ : IsPartitionMap L₁) (hL₂ : IsPartitionMap L₂)
    (hH : ¬ H.HasIndepTransversal L₁) (hJ : ¬ J.HasIndepTransversal L₂)
    (j₀ : ι₂) (φ : W₂ → ι₁) :
    ¬ (H ⊕g J).HasIndepTransversal (distributePartMap L₁ L₂ j₀ φ) :=
  sum_not_hasIndepTransversal_of_distributePartMap hL₁ hL₂ hH hJ j₀ φ

/-- Part-count formula for `SimpleGraph.distributePartMap`: `m(H) + m(J) - 1`. -/
theorem join_bipartite_card_parts {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (j₀ : ι₂) [Fintype {j : ι₂ // j ≠ j₀}] :
    Fintype.card (ι₁ ⊕ {j : ι₂ // j ≠ j₀}) = Fintype.card ι₁ + Fintype.card ι₂ - 1 := by
  classical
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun j ↦ j = j₀), Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card ι₂ := Fintype.card_pos_iff.mpr ⟨j₀⟩
  omega

/-- A `(k_A, k_B, D_A, D_B)`-graph: a finite bipartite graph `H` on `(A, B)` equipped with finite
partitions of `A` and `B` into nonempty classes of sizes at most `k_A` and `k_B`, and vertex
degrees bounded by `D_A` on `A` and `D_B` on `B`. -/
structure KBDAGraph (k_A k_B D_A D_B : ℕ) where
  /-- Underlying vertex type. -/ W : Type
  finiteW : Finite W
  /-- Underlying simple graph. -/ H : SimpleGraph W
  /-- First bipartition part. -/ A : Set W
  /-- Second bipartition part. -/ B : Set W
  hbip : H.IsBipartiteWith A B
  huniv : A ∪ B = Set.univ
  /-- Number of `A`-classes. -/ aNum : ℕ
  /-- Number of `B`-classes. -/ bNum : ℕ
  /-- Partition classes of `A`. -/ aClass : Fin aNum → Set W
  /-- Partition classes of `B`. -/ bClass : Fin bNum → Set W
  aDisj : Pairwise fun i₁ i₂ ↦ Disjoint (aClass i₁) (aClass i₂)
  bDisj : Pairwise fun j₁ j₂ ↦ Disjoint (bClass j₁) (bClass j₂)
  aNonempty : ∀ i, (aClass i).Nonempty
  bNonempty : ∀ j, (bClass j).Nonempty
  aUnion : (⋃ i, aClass i) = A
  bUnion : (⋃ j, bClass j) = B
  deg_A : ∀ x ∈ A, (H.neighborSet x).ncard ≤ D_A
  deg_B : ∀ y ∈ B, (H.neighborSet y).ncard ≤ D_B
  size_A : ∀ i, (aClass i).ncard ≤ k_A
  size_B : ∀ j, (bClass j).ncard ≤ k_B

namespace KBDAGraph

variable {k_A k_B D_A D_B : ℕ}

/-- Combined vertex-partition map of a `(k_A, k_B, D_A, D_B)`-graph over `Fin aNum ⊕ Fin bNum`. -/
def partitionMap (G : KBDAGraph k_A k_B D_A D_B) : Fin G.aNum ⊕ Fin G.bNum → Set G.W :=
  Sum.elim G.aClass G.bClass

/-- `G` admits an independent transversal with respect to its partition classes. -/
def HasIndepTransversal (G : KBDAGraph k_A k_B D_A D_B) : Prop :=
  G.H.HasIndepTransversal G.partitionMap

/-- The `A`-deficit of `G`: `aNum * k_A - |A|`. -/
noncomputable def aDeficit (G : KBDAGraph k_A k_B D_A D_B) : ℕ := G.aNum * k_A - G.A.ncard

/-- The `B`-deficit of `G`: `bNum * k_B - |B|`. -/
noncomputable def bDeficit (G : KBDAGraph k_A k_B D_A D_B) : ℕ := G.bNum * k_B - G.B.ncard

/-- A `(k_A, k_B, D_A, D_B)`-graph is **full** if both its deficits are zero. -/
def IsFull (G : KBDAGraph k_A k_B D_A D_B) : Prop := G.aDeficit = 0 ∧ G.bDeficit = 0

private lemma ncard_iUnion_emb {W ι₁ ι₂ : Type*} [Finite W] {L : ι₁ → Set W}
    (hL : IsPartitionMap L) [Fintype ι₂] (f : ι₂ ↪ ι₁) {S : Set W}
    (hS : (⋃ i, L (f i)) = S) : S.ncard = ∑ i : ι₂, (L (f i)).ncard := by
  classical
  have hsub : S = ⋃ p ∈ Finset.univ.image f, L p := by rw [← hS]; ext x; simp
  rw [hsub, hL.ncard_biUnion, Finset.sum_image fun _ _ _ _ h ↦ f.injective h]

private lemma deficit_eq_sum_aux {n k total : ℕ} {f : Fin n → ℕ}
    (hf : ∀ i, f i ≤ k) (hsum : total = ∑ i, f i) : n * k - total = ∑ i, (k - f i) := by
  have : (∑ i, (k - f i)) + total = n * k := by
    rw [hsum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hf i)).trans (by simp)
  omega

private lemma sum_sub_eq_zero_iff {n k : ℕ} {f : Fin n → ℕ} (hf : ∀ i, f i ≤ k) :
    (∑ i : Fin n, (k - f i)) = 0 ↔ ∀ i : Fin n, f i = k := by
  rw [Finset.sum_eq_zero_iff]
  exact ⟨fun h i ↦ Nat.le_antisymm (hf i) (Nat.sub_eq_zero_iff_le.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by rw [h i, Nat.sub_self]⟩

section CoreAPI
variable (G : KBDAGraph k_A k_B D_A D_B)

lemma partitionMap_def : G.partitionMap = Sum.elim G.aClass G.bClass :=
  by unfold partitionMap; rfl
@[simp, grind =] theorem partitionMap_inl (i : Fin G.aNum) :
    G.partitionMap (Sum.inl i) = G.aClass i := by unfold partitionMap; rfl
@[simp, grind =] theorem partitionMap_inr (j : Fin G.bNum) :
    G.partitionMap (Sum.inr j) = G.bClass j := by unfold partitionMap; rfl

/-- `G.partitionMap` is a partition map of `G.W`. -/
theorem isPartitionMap : IsPartitionMap G.partitionMap := by
  rw [isPartitionMap_iff]
  refine ⟨?_, fun | .inl i => G.aNonempty i | .inr j => G.bNonempty j, ?_⟩
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact G.aDisj (hne ∘ congrArg Sum.inl)
    · exact Set.disjoint_of_subset (G.aUnion ▸ Set.subset_iUnion _ i₁)
        (G.bUnion ▸ Set.subset_iUnion _ j₂) G.hbip.disjoint
    · exact Set.disjoint_of_subset (G.bUnion ▸ Set.subset_iUnion _ j₁)
        (G.aUnion ▸ Set.subset_iUnion _ i₂) G.hbip.disjoint.symm
    · exact G.bDisj (hne ∘ congrArg Sum.inr)
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases (G.huniv ▸ Set.mem_univ x) with hx | hx
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (G.aUnion.symm ▸ hx); exact ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (G.bUnion.symm ▸ hx); exact ⟨.inr j, hj⟩

lemma hasIndepTransversal_def : G.HasIndepTransversal = G.H.HasIndepTransversal G.partitionMap :=
  by unfold HasIndepTransversal; rfl
@[grind =] theorem hasIndepTransversal_iff :
    G.HasIndepTransversal ↔ G.H.HasIndepTransversal G.partitionMap := by
  unfold HasIndepTransversal; rfl

/-- Every `KBDAGraph` is a genuine bipartite-cover graph over its minimal covered graph. -/
theorem toBipartiteCoverGraph :
    G.H.IsBipartiteCoverGraph (minCoveredGraph G.H G.partitionMap)
      (Set.range Sum.inl) (Set.range Sum.inr) G.A G.B G.partitionMap := by
  have hd := G.hbip.disjoint
  have hA : ∀ i, G.aClass i ⊆ G.A := fun i ↦ G.aUnion ▸ Set.subset_iUnion _ i
  have hB : ∀ j, G.bClass j ⊆ G.B := fun j ↦ G.bUnion ▸ Set.subset_iUnion _ j
  rw [isBipartiteCoverGraph_iff, isCoverGraph_iff]
  refine ⟨⟨G.isPartitionMap, fun u v huv x hx y hy hadj ↦ huv ?_⟩, ?_, ?_,
    G.hbip, G.huniv, fun _ ⟨i, hi⟩ ↦ hi ▸ hA i, fun _ ⟨j, hj⟩ ↦ hj ▸ hB j⟩
  · refine minCoveredGraph_adj.mpr ⟨fun h ↦ ?_, x, hx, y, hy, hadj⟩
    subst h; rcases u with i | j
    · exact Set.disjoint_left.mp hd (hA i hy) (G.hbip.mem_of_mem_adj (hA i hx) hadj)
    · exact Set.disjoint_right.mp hd (hB j hy) (G.hbip.mem_of_mem_adj' (hB j hx) hadj.symm)
  · refine ⟨Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm),
      fun u v huv ↦ ?_⟩
    obtain ⟨_, x, hx, y, hy, hadj⟩ := minCoveredGraph_adj.mp huv
    rcases G.hbip.mem_of_adj hadj with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩ <;>
      rcases u with i | j <;> rcases v with i' | j' <;> first
        | exact .inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | exact .inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
        | exact (Set.disjoint_left.mp hd (hA _ hx) hxB).elim
        | exact (Set.disjoint_left.mp hd (hA _ hy) hyB).elim
        | exact (Set.disjoint_left.mp hd hxA (hB _ hx)).elim
        | exact (Set.disjoint_left.mp hd hyA (hB _ hy)).elim
  · ext (i | j) <;> simp

theorem degree_A_le [Fintype G.W] [DecidableRel G.H.Adj] {x : G.W} (hx : x ∈ G.A) :
    G.H.degree x ≤ D_A := by rw [← G.H.ncard_neighborSet]; exact G.deg_A x hx
theorem degree_B_le [Fintype G.W] [DecidableRel G.H.Adj] {y : G.W} (hy : y ∈ G.B) :
    G.H.degree y ≤ D_B := by rw [← G.H.ncard_neighborSet]; exact G.deg_B y hy
theorem ncard_A_eq_sum : G.A.ncard = ∑ i : Fin G.aNum, (G.aClass i).ncard := by
  have := G.finiteW; exact ncard_iUnion_emb G.isPartitionMap ⟨Sum.inl, Sum.inl_injective⟩ G.aUnion
theorem ncard_B_eq_sum : G.B.ncard = ∑ j : Fin G.bNum, (G.bClass j).ncard := by
  have := G.finiteW; exact ncard_iUnion_emb G.isPartitionMap ⟨Sum.inr, Sum.inr_injective⟩ G.bUnion
theorem ncard_A_le : G.A.ncard ≤ G.aNum * k_A :=
  G.ncard_A_eq_sum ▸ (Finset.sum_le_sum fun i _ ↦ G.size_A i).trans (by simp)
theorem ncard_B_le : G.B.ncard ≤ G.bNum * k_B :=
  G.ncard_B_eq_sum ▸ (Finset.sum_le_sum fun j _ ↦ G.size_B j).trans (by simp)
lemma aDeficit_def : G.aDeficit = G.aNum * k_A - G.A.ncard := by unfold aDeficit; rfl
lemma bDeficit_def : G.bDeficit = G.bNum * k_B - G.B.ncard := by unfold bDeficit; rfl
theorem aDeficit_add_ncard_A : G.aDeficit + G.A.ncard = G.aNum * k_A :=
  aDeficit_def G ▸ Nat.sub_add_cancel G.ncard_A_le
theorem bDeficit_add_ncard_B : G.bDeficit + G.B.ncard = G.bNum * k_B :=
  bDeficit_def G ▸ Nat.sub_add_cancel G.ncard_B_le
theorem aDeficit_eq_sum : G.aDeficit = ∑ i : Fin G.aNum, (k_A - (G.aClass i).ncard) :=
  aDeficit_def G ▸ deficit_eq_sum_aux G.size_A G.ncard_A_eq_sum
theorem bDeficit_eq_sum : G.bDeficit = ∑ j : Fin G.bNum, (k_B - (G.bClass j).ncard) :=
  bDeficit_def G ▸ deficit_eq_sum_aux G.size_B G.ncard_B_eq_sum
theorem aDeficit_eq_zero_iff : G.aDeficit = 0 ↔ ∀ i : Fin G.aNum, (G.aClass i).ncard = k_A :=
  G.aDeficit_eq_sum ▸ sum_sub_eq_zero_iff G.size_A
theorem bDeficit_eq_zero_iff : G.bDeficit = 0 ↔ ∀ j : Fin G.bNum, (G.bClass j).ncard = k_B :=
  G.bDeficit_eq_sum ▸ sum_sub_eq_zero_iff G.size_B
lemma isFull_def : G.IsFull = (G.aDeficit = 0 ∧ G.bDeficit = 0) := by unfold IsFull; rfl
@[grind =] theorem isFull_iff : G.IsFull ↔ G.aDeficit = 0 ∧ G.bDeficit = 0 :=
  by unfold IsFull; rfl
theorem isFull_iff_forall_ncard_eq :
    G.IsFull ↔ (∀ i : Fin G.aNum, (G.aClass i).ncard = k_A) ∧
      (∀ j : Fin G.bNum, (G.bClass j).ncard = k_B) := by
  rw [isFull_iff, G.aDeficit_eq_zero_iff, G.bDeficit_eq_zero_iff]
end CoreAPI

section Operations

/-- Equivalence between `Fin (n - 1)` and `{x : Fin n // x ≠ p}` for any `p : Fin n`. -/
def finSuccAboveEquiv' : ∀ {n : ℕ} (p : Fin n), Fin (n - 1) ≃ {x : Fin n // x ≠ p}
  | 0, p => p.elim0
  | _ + 1, p => finSuccAboveEquiv p

@[simp] theorem finSuccAboveEquiv'_succ {n : ℕ} (p : Fin (n + 1)) :
    finSuccAboveEquiv' p = finSuccAboveEquiv p := by unfold finSuccAboveEquiv'; rfl

private lemma fin_add_cases {m n : ℕ} (p : Fin (m + n)) :
    (∃ i : Fin m, p = Fin.castAdd n i) ∨ (∃ j : Fin n, p = Fin.natAdd m j) := by
  by_cases h : p.1 < m
  · exact Or.inl ⟨⟨p.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨p.1 - m, by omega⟩, Fin.ext (by dsimp; omega)⟩

/-- Case split on `Fin p` along a decomposition `p = m + n`. -/
theorem fin_cast_add_cases {m n p : ℕ} (hp : p = m + n) (x : Fin p) :
    (∃ i : Fin m, x = Fin.cast hp.symm (Fin.castAdd n i)) ∨
      (∃ j : Fin n, x = Fin.cast hp.symm (Fin.natAdd m j)) := by
  rcases fin_add_cases (Fin.cast hp x) with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨i, by simpa using congrArg (Fin.cast hp.symm) hi⟩
  · exact Or.inr ⟨j, by simpa using congrArg (Fin.cast hp.symm) hj⟩

private lemma iUnion_addCases {W : Type*} {m n : ℕ} (f : Fin m → Set W) (g : Fin n → Set W) :
    (⋃ p : Fin (m + n), Fin.addCases f g p) = (⋃ i, f i) ∪ (⋃ j, g j) := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  exact ⟨fun ⟨p, hp⟩ ↦ (fin_add_cases p).elim (fun ⟨i, h⟩ ↦ .inl ⟨i, by simpa [h] using hp⟩)
    fun ⟨j, h⟩ ↦ .inr ⟨j, by simpa [h] using hp⟩,
    fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨Fin.castAdd n i, by simpa using hi⟩)
      fun ⟨j, hj⟩ ↦ ⟨Fin.natAdd m j, by simpa using hj⟩⟩

private lemma ncard_sum_union {W₁ W₂ : Type*} [Finite W₁] [Finite W₂] (S : Set W₁) (T : Set W₂) :
    (Sum.inl '' S ∪ Sum.inr '' T).ncard = S.ncard + T.ncard := by
  have hdisj : Disjoint (Sum.inl '' S) (Sum.inr '' T) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma isPartitionMap_comp_equiv {W ι₁ ι₂ : Type*} {L : ι₂ → Set W}
    (hL : IsPartitionMap L) (e : ι₁ ≃ ι₂) : IsPartitionMap (L ∘ e) := by
  rw [isPartitionMap_iff]
  refine ⟨fun _ _ h ↦ hL.pairwiseDisjoint (e.injective.ne h), fun i ↦ hL.nonempty (e i), ?_⟩
  ext x; simp only [Set.mem_iUnion, Function.comp_apply, Set.mem_univ, iff_true]
  obtain ⟨j, hj, _⟩ := hL.existsUnique_mem x; exact ⟨e.symm j, by simpa using hj⟩

private lemma exists_dist_map_le {W₂ ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Nonempty ι)
    (T : Finset W₂) (cap : ι → ℕ) (hcap : T.card ≤ ∑ i : ι, cap i) :
    ∃ φ : W₂ → ι, ∀ i : ι, (T.filter (fun y ↦ φ y = i)).card ≤ cap i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ hι.some, fun _ ↦ by simp⟩
  | @insert x T hx ih =>
    have hcard : T.card + 1 ≤ ∑ i : ι, cap i := by simpa [hx] using hcap
    obtain ⟨φ, hφ⟩ := ih (by omega)
    have hsum : ∑ i : ι, (T.filter (fun y ↦ φ y = i)).card = T.card := by
      rw [← Finset.card_biUnion fun i _ j _ h ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h (h1.symm.trans h2)]
      exact congrArg Finset.card (by ext y; simp)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_lt_of_sum_lt (show
      ∑ i : ι, (T.filter (fun y ↦ φ y = i)).card < ∑ i : ι, cap i by omega)
    refine ⟨fun y ↦ if y = x then i₀ else φ y, fun i ↦ ?_⟩
    have hcongr : T.filter (fun y ↦ (if y = x then i₀ else φ y) = i) =
        T.filter (fun y ↦ φ y = i) :=
      Finset.filter_congr fun y hy ↦ by simp [ne_of_mem_of_not_mem hy hx]
    rw [Finset.filter_insert, hcongr]; simp only [↓reduceIte]; split_ifs with h
    · rw [← h]; exact (Finset.card_insert_le x _).trans hi₀
    · exact hφ i

/-- Swap the `A` and `B` sides of a `(k_A, k_B, D_A, D_B)`-graph, yielding a
`(k_B, k_A, D_B, D_A)`-graph. -/
def swapSides (G : KBDAGraph k_A k_B D_A D_B) : KBDAGraph k_B k_A D_B D_A where
  W := G.W; finiteW := G.finiteW; H := G.H; A := G.B; B := G.A
  hbip := G.hbip.symm; huniv := by rw [Set.union_comm, G.huniv]
  aNum := G.bNum; bNum := G.aNum; aClass := G.bClass; bClass := G.aClass
  aDisj := G.bDisj; bDisj := G.aDisj; aNonempty := G.bNonempty; bNonempty := G.aNonempty
  aUnion := G.bUnion; bUnion := G.aUnion
  deg_A := G.deg_B; deg_B := G.deg_A; size_A := G.size_B; size_B := G.size_A

section SwapSides
variable (G : KBDAGraph k_A k_B D_A D_B)
@[simp, grind =] theorem swapSides_aNum : G.swapSides.aNum = G.bNum := by unfold swapSides; rfl
@[simp, grind =] theorem swapSides_bNum : G.swapSides.bNum = G.aNum := by unfold swapSides; rfl
@[simp, grind =] theorem swapSides_ncard_A : G.swapSides.A.ncard = G.B.ncard := by
  unfold swapSides; rfl
@[simp, grind =] theorem swapSides_ncard_B : G.swapSides.B.ncard = G.A.ncard := by
  unfold swapSides; rfl
@[simp, grind =] theorem swapSides_aDeficit : G.swapSides.aDeficit = G.bDeficit := by
  rw [aDeficit_def, bDeficit_def]; unfold swapSides; rfl
@[simp, grind =] theorem swapSides_bDeficit : G.swapSides.bDeficit = G.aDeficit := by
  rw [aDeficit_def, bDeficit_def]; unfold swapSides; rfl
@[simp, grind =] theorem swapSides_isFull_iff : G.swapSides.IsFull ↔ G.IsFull := by
  rw [isFull_iff, isFull_iff, swapSides_aDeficit, swapSides_bDeficit, and_comm]
theorem swapSides_ncard_aClass (j : Fin G.swapSides.aNum) :
    (G.swapSides.aClass j).ncard = (G.bClass (Fin.cast G.swapSides_aNum j)).ncard := by
  unfold swapSides; rfl
theorem swapSides_ncard_bClass (i : Fin G.swapSides.bNum) :
    (G.swapSides.bClass i).ncard = (G.aClass (Fin.cast G.swapSides_bNum i)).ncard := by
  unfold swapSides; rfl
@[simp, grind =] theorem swapSides_hasIndepTransversal_iff :
    G.swapSides.HasIndepTransversal ↔ G.HasIndepTransversal := by
  rw [hasIndepTransversal_iff, hasIndepTransversal_iff]
  change G.H.HasIndepTransversal (Sum.elim G.bClass G.aClass) ↔
    G.H.HasIndepTransversal G.partitionMap
  rw [show Sum.elim G.bClass G.aClass = G.partitionMap ∘ Equiv.sumComm (Fin G.bNum) (Fin G.aNum)
    from funext fun x ↦ by unfold partitionMap; rcases x with _ | _ <;> rfl,
    hasIndepTransversal_comp_equiv_iff]
end SwapSides

/-- Base `(k_A, k_B, D_A, D_B)`-graph given by the complete bipartite graph `K_{m,n}` with one
`A`-class of size `m` and one `B`-class of size `n`. -/
def baseCompleteBipartite (k_A k_B D_A D_B m n : ℕ) (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hmA : m ≤ k_A) (hnB : n ≤ k_B) (hnDA : n ≤ D_A) (hmDB : m ≤ D_B) :
    KBDAGraph k_A k_B D_A D_B where
  W := Fin m ⊕ Fin n; finiteW := inferInstance
  H := completeBipartiteGraph (Fin m) (Fin n)
  A := Set.range Sum.inl; B := Set.range Sum.inr
  hbip := IsBipartiteWith.completeBipartiteGraph (Fin m) (Fin n)
  huniv := by ext (i | j) <;> simp
  aNum := 1; bNum := 1
  aClass := fun _ ↦ Set.range Sum.inl; bClass := fun _ ↦ Set.range Sum.inr
  aDisj := fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim
  bDisj := fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim
  aNonempty := fun _ ↦ ⟨Sum.inl ⟨0, hm1⟩, ⟨0, hm1⟩, rfl⟩
  bNonempty := fun _ ↦ ⟨Sum.inr ⟨0, hn1⟩, ⟨0, hn1⟩, rfl⟩
  aUnion := Set.iUnion_const _; bUnion := Set.iUnion_const _
  deg_A := by rintro _ ⟨i, rfl⟩; rw [show (completeBipartiteGraph (Fin m) (Fin n)).neighborSet
    (.inl i) = Set.range Sum.inr from by ext (_ | _) <;> simp,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]; exact hnDA
  deg_B := by rintro _ ⟨j, rfl⟩; rw [show (completeBipartiteGraph (Fin m) (Fin n)).neighborSet
    (.inr j) = Set.range Sum.inl from by ext (_ | _) <;> simp,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]; exact hmDB
  size_A := fun _ ↦ by simp [Set.ncard_range_of_injective Sum.inl_injective, hmA]
  size_B := fun _ ↦ by simp [Set.ncard_range_of_injective Sum.inr_injective, hnB]

section BaseCompleteBipartite
variable (k_A k_B D_A D_B m n : ℕ) (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
  (hmA : m ≤ k_A) (hnB : n ≤ k_B) (hnDA : n ≤ D_A) (hmDB : m ≤ D_B)

theorem baseCompleteBipartite_aNum : (baseCompleteBipartite
    k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).aNum = 1 :=
  by unfold baseCompleteBipartite; rfl
theorem baseCompleteBipartite_bNum : (baseCompleteBipartite
    k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).bNum = 1 :=
  by unfold baseCompleteBipartite; rfl
theorem baseCompleteBipartite_ncard_A : (baseCompleteBipartite
    k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).A.ncard = m := by
  unfold baseCompleteBipartite; simp [Set.ncard_range_of_injective Sum.inl_injective]
theorem baseCompleteBipartite_ncard_B : (baseCompleteBipartite
    k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).B.ncard = n := by
  unfold baseCompleteBipartite; simp [Set.ncard_range_of_injective Sum.inr_injective]
theorem baseCompleteBipartite_ncard_aClass
    (i : Fin (baseCompleteBipartite k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).aNum) :
    ((baseCompleteBipartite k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).aClass i).ncard =
      m := by
  unfold baseCompleteBipartite; simp [Set.ncard_range_of_injective Sum.inl_injective]
theorem baseCompleteBipartite_ncard_bClass
    (j : Fin (baseCompleteBipartite k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).bNum) :
    ((baseCompleteBipartite k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).bClass j).ncard =
      n := by
  unfold baseCompleteBipartite; simp [Set.ncard_range_of_injective Sum.inr_injective]
theorem baseCompleteBipartite_aDeficit : (baseCompleteBipartite
    k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).aDeficit = k_A - m := by
  rw [aDeficit_def, baseCompleteBipartite_aNum, baseCompleteBipartite_ncard_A, one_mul]
theorem baseCompleteBipartite_bDeficit : (baseCompleteBipartite
    k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).bDeficit = k_B - n := by
  rw [bDeficit_def, baseCompleteBipartite_bNum, baseCompleteBipartite_ncard_B, one_mul]
theorem baseCompleteBipartite_not_hasIndepTransversal : ¬ (baseCompleteBipartite
    k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB).HasIndepTransversal := by
  let G := baseCompleteBipartite k_A k_B D_A D_B m n hm1 hn1 hmA hnB hnDA hmDB
  rw [hasIndepTransversal_iff,
    hasIndepTransversal_iff_exists_choice G.isPartitionMap.pairwiseDisjoint]
  rintro ⟨f, hf, hind⟩
  obtain ⟨i, hi⟩ := hf (.inl ⟨0, by rw [baseCompleteBipartite_aNum]; exact Nat.zero_lt_one⟩)
  obtain ⟨j, hj⟩ := hf (.inr ⟨0, by rw [baseCompleteBipartite_bNum]; exact Nat.zero_lt_one⟩)
  dsimp [G, baseCompleteBipartite] at hi hj hind
  exact hind (i := .inl 0) (j := .inr 0) (by rw [← hi, ← hj]; simp)
end BaseCompleteBipartite

private lemma exists_aDistMap {G₁ G₂ : KBDAGraph k_A k_B D_A D_B}
    (i₀ : Fin G₂.aNum) (hfit : (G₂.aClass i₀).ncard ≤ G₁.aDeficit) :
    ∃ φ : G₂.W → Fin G₁.aNum,
      ∀ i : Fin G₁.aNum, (G₂.aClass i₀ ∩ φ ⁻¹' {i}).ncard ≤ k_A - (G₁.aClass i).ncard := by
  classical
  have hfin₂ := G₂.finiteW
  have ha₁ : 0 < G₁.aNum := by
    obtain ⟨y, hy⟩ := G₂.aNonempty i₀
    have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hy⟩
    have hle : 1 ≤ G₁.aNum * k_A := by have := G₁.aDeficit_add_ncard_A; omega
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hle
  let T := (Set.toFinite (G₂.aClass i₀)).toFinset
  obtain ⟨φ, hφ⟩ := exists_dist_map_le ⟨⟨0, ha₁⟩⟩ T (fun i ↦ k_A - (G₁.aClass i).ncard)
    (by rwa [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← G₁.aDeficit_eq_sum])
  refine ⟨φ, fun i ↦ ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), show (Set.toFinite
    (G₂.aClass i₀ ∩ φ ⁻¹' {i})).toFinset = T.filter (fun y ↦ φ y = i) by ext; simp [T]]
  exact hφ i

private def joinDistA_aCls (G₁ G₂ : KBDAGraph k_A k_B D_A D_B) (i₀ : Fin G₂.aNum)
    (φ : G₂.W → Fin G₁.aNum) : Fin (G₁.aNum + (G₂.aNum - 1)) → Set (G₁.W ⊕ G₂.W) :=
  Fin.addCases (m := G₁.aNum) (n := G₂.aNum - 1)
    (fun i ↦ Sum.inl '' G₁.aClass i ∪ Sum.inr '' (G₂.aClass i₀ ∩ φ ⁻¹' {i}))
    (fun i ↦ Sum.inr '' G₂.aClass (finSuccAboveEquiv' i₀ i).1)

private def joinDistA_bCls (G₁ G₂ : KBDAGraph k_A k_B D_A D_B) :
    Fin (G₁.bNum + G₂.bNum) → Set (G₁.W ⊕ G₂.W) :=
  Fin.addCases (fun j ↦ Sum.inl '' G₁.bClass j) (fun j ↦ Sum.inr '' G₂.bClass j)

private def joinDistributeAEquiv (a₁ a₂ b₁ b₂ : ℕ) (i₀ : Fin a₂) :
    Fin (a₁ + (a₂ - 1)) ⊕ Fin (b₁ + b₂) ≃
      (Fin a₁ ⊕ Fin b₁) ⊕ {p : Fin a₂ ⊕ Fin b₂ // p ≠ Sum.inl i₀} where
  toFun
    | .inl p => p.addCases (fun i ↦ .inl (.inl i)) fun i' ↦ .inr
        ⟨.inl (finSuccAboveEquiv' i₀ i').1, fun h ↦ (finSuccAboveEquiv' i₀ i').2 (Sum.inl.inj h)⟩
    | .inr q => q.addCases (fun j ↦ .inl (.inr j)) fun j ↦ .inr ⟨.inr j, Sum.inr_ne_inl⟩
  invFun
    | .inl (.inl i) => .inl (Fin.castAdd (a₂ - 1) i)
    | .inl (.inr j) => .inr (Fin.castAdd b₂ j)
    | .inr ⟨.inl i, hi⟩ =>
      .inl (Fin.natAdd a₁ ((finSuccAboveEquiv' i₀).symm ⟨i, fun h ↦ hi (congrArg Sum.inl h)⟩))
    | .inr ⟨.inr j, _⟩ => .inr (Fin.natAdd b₁ j)
  left_inv
    | .inl p => by rcases fin_add_cases p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    | .inr q => by rcases fin_add_cases q with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  right_inv y := by rcases y with (i | j) | ⟨(i | j), _⟩ <;> simp

private lemma joinDistributeA_elim_eq (G₁ G₂ : KBDAGraph k_A k_B D_A D_B)
    (i₀ : Fin G₂.aNum) (φ : G₂.W → Fin G₁.aNum) :
    Sum.elim (joinDistA_aCls G₁ G₂ i₀ φ) (joinDistA_bCls G₁ G₂) =
      distributePartMap G₁.partitionMap G₂.partitionMap (Sum.inl i₀) (Sum.inl ∘ φ) ∘
        joinDistributeAEquiv G₁.aNum G₂.aNum G₁.bNum G₂.bNum i₀ := by
  have h1 : ∀ i, (Sum.inl ∘ φ : G₂.W → Fin G₁.aNum ⊕ Fin G₁.bNum) ⁻¹' {.inl i} = φ ⁻¹' {i} :=
    fun _ ↦ by ext; simp
  have h2 : ∀ j, (Sum.inl ∘ φ : G₂.W → Fin G₁.aNum ⊕ Fin G₁.bNum) ⁻¹' {.inr j} = ∅ :=
    fun _ ↦ by ext; simp
  funext x; rcases x with p | q <;> [rcases fin_add_cases p with ⟨_, rfl⟩ | ⟨_, rfl⟩;
    rcases fin_add_cases q with ⟨_, rfl⟩ | ⟨_, rfl⟩] <;>
    simp [joinDistributeAEquiv, joinDistA_aCls, joinDistA_bCls, distributePartMap_def, h1, h2]

private lemma deg_sum_le {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {A₁ : Set W₁} {A₂ : Set W₂} {D : ℕ}
    (h₁ : ∀ x ∈ A₁, (H₁.neighborSet x).ncard ≤ D)
    (h₂ : ∀ y ∈ A₂, (H₂.neighborSet y).ncard ≤ D) :
    ∀ z ∈ Sum.inl '' A₁ ∪ Sum.inr '' A₂, ((H₁ ⊕g H₂).neighborSet z).ncard ≤ D := by
  rintro (x | y) h
  · rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact h₁ x (by simpa using h)
  · rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
    exact h₂ y (by simpa using h)

/-- Join `G₁` and `G₂` by distributing `A`-class `i₀` of `G₂` into existing `A`-classes of `G₁`
whenever `|G₂.aClass i₀| ≤ G₁.aDeficit`. -/
noncomputable def joinDistributeA (G₁ G₂ : KBDAGraph k_A k_B D_A D_B) (i₀ : Fin G₂.aNum)
    (hfit : (G₂.aClass i₀).ncard ≤ G₁.aDeficit) : KBDAGraph k_A k_B D_A D_B :=
  let φ := (exists_aDistMap i₀ hfit).choose
  have hφ : ∀ i : Fin G₁.aNum, (G₂.aClass i₀ ∩ φ ⁻¹' {i}).ncard ≤ k_A - (G₁.aClass i).ncard :=
    (exists_aDistMap i₀ hfit).choose_spec
  have hpart' : IsPartitionMap (Sum.elim (joinDistA_aCls G₁ G₂ i₀ φ) (joinDistA_bCls G₁ G₂)) := by
    rw [joinDistributeA_elim_eq]
    exact isPartitionMap_comp_equiv (isPartitionMap_distributePartMap G₁.isPartitionMap
      G₂.isPartitionMap (Sum.inl i₀) (Sum.inl ∘ φ)) _
  { W := G₁.W ⊕ G₂.W, finiteW := @Finite.instSum _ _ G₁.finiteW G₂.finiteW
    H := G₁.H ⊕g G₂.H, A := Sum.inl '' G₁.A ∪ Sum.inr '' G₂.A
    B := Sum.inl '' G₁.B ∪ Sum.inr '' G₂.B, hbip := sum_isBipartiteWith G₁.hbip G₂.hbip
    huniv := by ext (x | y) <;> [rcases G₁.huniv ▸ Set.mem_univ x with h | h;
      rcases G₂.huniv ▸ Set.mem_univ y with h | h] <;> simp [h]
    aNum := G₁.aNum + (G₂.aNum - 1), bNum := G₁.bNum + G₂.bNum
    aClass := joinDistA_aCls G₁ G₂ i₀ φ, bClass := joinDistA_bCls G₁ G₂
    aDisj := fun _ _ hi ↦ hpart'.pairwiseDisjoint (hi ∘ Sum.inl.inj)
    bDisj := fun _ _ hj ↦ hpart'.pairwiseDisjoint (hj ∘ Sum.inr.inj)
    aNonempty := fun i ↦ hpart'.nonempty (.inl i), bNonempty := fun j ↦ hpart'.nonempty (.inr j)
    aUnion := by
      dsimp only [joinDistA_aCls]; rw [iUnion_addCases]; ext (x | y)
      · simp [← G₁.aUnion]
      · simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_singleton_iff, Sum.inl_ne_inr, and_false, exists_false,
          false_or, Sum.inr.injEq, exists_eq_right, ← G₂.aUnion]
        exact ⟨fun h ↦ h.elim (fun ⟨_, hy, _⟩ ↦ ⟨i₀, hy⟩) fun ⟨_, hi'⟩ ↦ ⟨_, hi'⟩,
          fun ⟨i, hi⟩ ↦ if hii : i = i₀ then .inl ⟨φ y, hii ▸ hi, rfl⟩ else
            .inr ⟨(finSuccAboveEquiv' i₀).symm ⟨i, hii⟩, by
              simpa [congrArg Subtype.val ((finSuccAboveEquiv' i₀).apply_symm_apply ⟨i, hii⟩)]⟩⟩
    bUnion := by dsimp only [joinDistA_bCls]; rw [iUnion_addCases, ← Set.image_iUnion,
      ← Set.image_iUnion, G₁.bUnion, G₂.bUnion]
    deg_A := deg_sum_le G₁.deg_A G₂.deg_A
    deg_B := deg_sum_le G₁.deg_B G₂.deg_B
    size_A := fun p ↦ by
      have := G₁.finiteW; have := G₂.finiteW
      rcases fin_add_cases p with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [joinDistA_aCls, Fin.addCases_left, ncard_sum_union]
        have := G₁.size_A i; have := hφ i; omega
      · simp [joinDistA_aCls, Set.ncard_image_of_injective _ Sum.inr_injective, G₂.size_A _]
    size_B := fun q ↦ by
      rcases fin_add_cases q with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp [joinDistA_bCls, Set.ncard_image_of_injective _ Sum.inl_injective, G₁.size_B j]
      · simp [joinDistA_bCls, Set.ncard_image_of_injective _ Sum.inr_injective, G₂.size_B j] }

section JoinDistributeA
variable (G₁ G₂ : KBDAGraph k_A k_B D_A D_B) (i₀ : Fin G₂.aNum)
  (hfit : (G₂.aClass i₀).ncard ≤ G₁.aDeficit)

@[simp, grind =] theorem joinDistributeA_aNum :
    (G₁.joinDistributeA G₂ i₀ hfit).aNum = G₁.aNum + (G₂.aNum - 1) :=
  by unfold joinDistributeA; rfl
@[simp, grind =] theorem joinDistributeA_bNum :
    (G₁.joinDistributeA G₂ i₀ hfit).bNum = G₁.bNum + G₂.bNum := by unfold joinDistributeA; rfl
theorem joinDistributeA_ncard_A :
    (G₁.joinDistributeA G₂ i₀ hfit).A.ncard = G₁.A.ncard + G₂.A.ncard := by
  have := G₁.finiteW; have := G₂.finiteW; unfold joinDistributeA; exact ncard_sum_union G₁.A G₂.A
theorem joinDistributeA_ncard_B :
    (G₁.joinDistributeA G₂ i₀ hfit).B.ncard = G₁.B.ncard + G₂.B.ncard := by
  have := G₁.finiteW; have := G₂.finiteW; unfold joinDistributeA; exact ncard_sum_union G₁.B G₂.B
theorem joinDistributeA_aDeficit_add :
    (G₁.joinDistributeA G₂ i₀ hfit).aDeficit + k_A = G₁.aDeficit + G₂.aDeficit := by
  have h1 := (G₁.joinDistributeA G₂ i₀ hfit).aDeficit_add_ncard_A
  have h2 := G₁.aDeficit_add_ncard_A; have h3 := G₂.aDeficit_add_ncard_A
  rw [joinDistributeA_aNum, joinDistributeA_ncard_A, Nat.add_mul, Nat.sub_mul, one_mul] at h1
  have : k_A ≤ G₂.aNum * k_A := Nat.le_mul_of_pos_left k_A i₀.pos; omega
theorem joinDistributeA_aDeficit :
    (G₁.joinDistributeA G₂ i₀ hfit).aDeficit = G₁.aDeficit + G₂.aDeficit - k_A :=
  by have := joinDistributeA_aDeficit_add G₁ G₂ i₀ hfit; omega
@[simp, grind =] theorem joinDistributeA_bDeficit :
    (G₁.joinDistributeA G₂ i₀ hfit).bDeficit = G₁.bDeficit + G₂.bDeficit := by
  have h1 := (G₁.joinDistributeA G₂ i₀ hfit).bDeficit_add_ncard_B
  have h2 := G₁.bDeficit_add_ncard_B; have h3 := G₂.bDeficit_add_ncard_B
  rw [joinDistributeA_bNum, joinDistributeA_ncard_B, Nat.add_mul] at h1; omega
theorem joinDistributeA_ncard_bClass_left (j : Fin G₁.bNum) :
    ((G₁.joinDistributeA G₂ i₀ hfit).bClass (Fin.cast (joinDistributeA_bNum G₁ G₂ i₀ hfit).symm
      (Fin.castAdd G₂.bNum j))).ncard = (G₁.bClass j).ncard := by
  unfold joinDistributeA joinDistA_bCls; simp [Set.ncard_image_of_injective _ Sum.inl_injective]
theorem joinDistributeA_ncard_bClass_right (j : Fin G₂.bNum) :
    ((G₁.joinDistributeA G₂ i₀ hfit).bClass (Fin.cast (joinDistributeA_bNum G₁ G₂ i₀ hfit).symm
      (Fin.natAdd G₁.bNum j))).ncard = (G₂.bClass j).ncard := by
  unfold joinDistributeA joinDistA_bCls; simp [Set.ncard_image_of_injective _ Sum.inr_injective]
theorem joinDistributeA_ncard_aClass_left_ge (i : Fin G₁.aNum) :
    (G₁.aClass i).ncard ≤ ((G₁.joinDistributeA G₂ i₀ hfit).aClass (Fin.cast
      (joinDistributeA_aNum G₁ G₂ i₀ hfit).symm (Fin.castAdd (G₂.aNum - 1) i))).ncard := by
  have := G₁.finiteW; have := G₂.finiteW; unfold joinDistributeA joinDistA_aCls; dsimp only
  rw [Fin.cast_refl, id_eq, Fin.addCases_left, ← Set.ncard_image_of_injective _ Sum.inl_injective]
  exact Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _)
theorem joinDistributeA_ncard_aClass_left_eq_kA (i : Fin G₁.aNum)
    (hi : (G₁.aClass i).ncard = k_A) :
    ((G₁.joinDistributeA G₂ i₀ hfit).aClass (Fin.cast (joinDistributeA_aNum G₁ G₂ i₀ hfit).symm
      (Fin.castAdd (G₂.aNum - 1) i))).ncard = k_A :=
  Nat.le_antisymm ((G₁.joinDistributeA G₂ i₀ hfit).size_A _)
    (by simpa [hi] using joinDistributeA_ncard_aClass_left_ge G₁ G₂ i₀ hfit i)
theorem joinDistributeA_ncard_aClass_right (i' : Fin (G₂.aNum - 1)) :
    ((G₁.joinDistributeA G₂ i₀ hfit).aClass (Fin.cast (joinDistributeA_aNum G₁ G₂ i₀ hfit).symm
      (Fin.natAdd G₁.aNum i'))).ncard = (G₂.aClass (finSuccAboveEquiv' i₀ i').1).ncard := by
  unfold joinDistributeA joinDistA_aCls; simp [Set.ncard_image_of_injective _ Sum.inr_injective]
end JoinDistributeA

theorem joinDistributeA_not_hasIndepTransversal {G₁ G₂ : KBDAGraph k_A k_B D_A D_B}
    (i₀ : Fin G₂.aNum) (hfit : (G₂.aClass i₀).ncard ≤ G₁.aDeficit)
    (h₁ : ¬ G₁.HasIndepTransversal) (h₂ : ¬ G₂.HasIndepTransversal) :
    ¬ (G₁.joinDistributeA G₂ i₀ hfit).HasIndepTransversal := by
  rw [hasIndepTransversal_iff] at h₁ h₂ ⊢; unfold joinDistributeA partitionMap; dsimp only
  rw [joinDistributeA_elim_eq, hasIndepTransversal_comp_equiv_iff]
  exact sum_not_hasIndepTransversal_of_distributePartMap
    G₁.isPartitionMap G₂.isPartitionMap h₁ h₂ (Sum.inl i₀) _

private lemma swapSides_bFit {G₁ G₂ : KBDAGraph k_A k_B D_A D_B} {j₀ : Fin G₂.bNum}
    (hfit : (G₂.bClass j₀).ncard ≤ G₁.bDeficit) :
    (G₂.swapSides.aClass (Fin.cast G₂.swapSides_aNum.symm j₀)).ncard ≤ G₁.swapSides.aDeficit :=
  by rw [swapSides_aDeficit, swapSides_ncard_aClass]; simpa using hfit

/-- Join `G₁` and `G₂` by distributing `B`-class `j₀` of `G₂` into existing `B`-classes of `G₁`
whenever `|G₂.bClass j₀| ≤ G₁.bDeficit`, defined via `swapSides` and `joinDistributeA`. -/
noncomputable def joinDistributeB (G₁ G₂ : KBDAGraph k_A k_B D_A D_B) (j₀ : Fin G₂.bNum)
    (hfit : (G₂.bClass j₀).ncard ≤ G₁.bDeficit) : KBDAGraph k_A k_B D_A D_B :=
  (G₁.swapSides.joinDistributeA G₂.swapSides (Fin.cast G₂.swapSides_aNum.symm j₀)
    (swapSides_bFit hfit)).swapSides

section JoinDistributeB
variable (G₁ G₂ : KBDAGraph k_A k_B D_A D_B) (j₀ : Fin G₂.bNum)
  (hfit : (G₂.bClass j₀).ncard ≤ G₁.bDeficit)

@[simp, grind =] theorem joinDistributeB_aNum :
    (G₁.joinDistributeB G₂ j₀ hfit).aNum = G₁.aNum + G₂.aNum := by unfold joinDistributeB; simp
@[simp, grind =] theorem joinDistributeB_bNum :
    (G₁.joinDistributeB G₂ j₀ hfit).bNum = G₁.bNum + (G₂.bNum - 1) :=
  by unfold joinDistributeB; simp
theorem joinDistributeB_ncard_A :
    (G₁.joinDistributeB G₂ j₀ hfit).A.ncard = G₁.A.ncard + G₂.A.ncard :=
  joinDistributeA_ncard_B G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit)
theorem joinDistributeB_ncard_B :
    (G₁.joinDistributeB G₂ j₀ hfit).B.ncard = G₁.B.ncard + G₂.B.ncard :=
  joinDistributeA_ncard_A G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit)
@[simp, grind =] theorem joinDistributeB_aDeficit :
    (G₁.joinDistributeB G₂ j₀ hfit).aDeficit = G₁.aDeficit + G₂.aDeficit :=
  joinDistributeA_bDeficit G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit)
theorem joinDistributeB_bDeficit_add :
    (G₁.joinDistributeB G₂ j₀ hfit).bDeficit + k_B = G₁.bDeficit + G₂.bDeficit :=
  joinDistributeA_aDeficit_add G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit)
theorem joinDistributeB_bDeficit :
    (G₁.joinDistributeB G₂ j₀ hfit).bDeficit = G₁.bDeficit + G₂.bDeficit - k_B :=
  by have := joinDistributeB_bDeficit_add G₁ G₂ j₀ hfit; omega
theorem joinDistributeB_ncard_aClass_left (i : Fin G₁.aNum) :
    ((G₁.joinDistributeB G₂ j₀ hfit).aClass (Fin.cast (joinDistributeB_aNum G₁ G₂ j₀ hfit).symm
      (Fin.castAdd G₂.aNum i))).ncard = (G₁.aClass i).ncard :=
  joinDistributeA_ncard_bClass_left G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit) i
theorem joinDistributeB_ncard_aClass_right (i : Fin G₂.aNum) :
    ((G₁.joinDistributeB G₂ j₀ hfit).aClass (Fin.cast (joinDistributeB_aNum G₁ G₂ j₀ hfit).symm
      (Fin.natAdd G₁.aNum i))).ncard = (G₂.aClass i).ncard :=
  joinDistributeA_ncard_bClass_right G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit) i
theorem joinDistributeB_ncard_bClass_left_ge (j : Fin G₁.bNum) :
    (G₁.bClass j).ncard ≤ ((G₁.joinDistributeB G₂ j₀ hfit).bClass (Fin.cast
      (joinDistributeB_bNum G₁ G₂ j₀ hfit).symm (Fin.castAdd (G₂.bNum - 1) j))).ncard :=
  joinDistributeA_ncard_aClass_left_ge G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit) j
theorem joinDistributeB_ncard_bClass_left_eq_kB (j : Fin G₁.bNum)
    (hj : (G₁.bClass j).ncard = k_B) :
    ((G₁.joinDistributeB G₂ j₀ hfit).bClass (Fin.cast (joinDistributeB_bNum G₁ G₂ j₀ hfit).symm
      (Fin.castAdd (G₂.bNum - 1) j))).ncard = k_B :=
  joinDistributeA_ncard_aClass_left_eq_kA G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit) j hj
theorem joinDistributeB_ncard_bClass_right (j' : Fin (G₂.bNum - 1)) :
    ((G₁.joinDistributeB G₂ j₀ hfit).bClass (Fin.cast (joinDistributeB_bNum G₁ G₂ j₀ hfit).symm
      (Fin.natAdd G₁.bNum j'))).ncard = (G₂.bClass (finSuccAboveEquiv' j₀ j').1).ncard :=
  joinDistributeA_ncard_aClass_right G₁.swapSides G₂.swapSides _ (swapSides_bFit hfit) j'
end JoinDistributeB

theorem joinDistributeB_not_hasIndepTransversal {G₁ G₂ : KBDAGraph k_A k_B D_A D_B}
    (j₀ : Fin G₂.bNum) (hfit : (G₂.bClass j₀).ncard ≤ G₁.bDeficit)
    (h₁ : ¬ G₁.HasIndepTransversal) (h₂ : ¬ G₂.HasIndepTransversal) :
    ¬ (G₁.joinDistributeB G₂ j₀ hfit).HasIndepTransversal := by
  unfold joinDistributeB; rw [swapSides_hasIndepTransversal_iff]
  exact joinDistributeA_not_hasIndepTransversal _ (swapSides_bFit hfit)
    (by rwa [swapSides_hasIndepTransversal_iff]) (by rwa [swapSides_hasIndepTransversal_iff])

private lemma ncard_subtype_preimage {W : Type*} {V T : Set W} (hTV : T ⊆ V) :
    ({x : ↥V | x.1 ∈ T} : Set ↥V).ncard = T.ncard := by
  have himg : Subtype.val '' {x : ↥V | x.1 ∈ T} = T :=
    Set.ext fun x ↦ ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨⟨x, hTV hx⟩, hx, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]

private lemma ncard_induce_neighborSet_le {W : Type*} [Finite W] {H : SimpleGraph W}
    {V : Set W} (x : ↥V) : ((H.induce V).neighborSet x).ncard ≤ (H.neighborSet x.1).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard (fun _ ⟨_, hy, h⟩ ↦ h ▸ hy) (Set.toFinite _)

section ShrinkWith
variable {k_A' : ℕ} (G : KBDAGraph k_A' k_B D_A D_B) (S : Fin G.aNum → Set G.W)
  (hsub : ∀ i, S i ⊆ G.aClass i) (hne : ∀ i, (S i).Nonempty) (hsize : ∀ i, (S i).ncard ≤ k_A)

private def shrinkAClassesWith : KBDAGraph k_A k_B D_A D_B :=
  let V : Set G.W := (⋃ i, S i) ∪ G.B
  { W := ↥V, finiteW := @Subtype.finite G.W G.finiteW (· ∈ V), H := G.H.induce V
    A := {x : ↥V | x.1 ∈ ⋃ i, S i}, B := {x : ↥V | x.1 ∈ G.B}
    hbip := ⟨Set.disjoint_left.mpr fun _ hxA hxB ↦
        let ⟨i, hi⟩ := Set.mem_iUnion.mp hxA
        Set.disjoint_left.mp G.hbip.disjoint (G.aUnion ▸ Set.mem_iUnion.mpr ⟨i, hsub i hi⟩) hxB,
      fun x y hadj ↦ by
        have hA_of : ∀ z : ↥V, z.1 ∈ G.A → z.1 ∈ ⋃ i, S i :=
          fun z hzA ↦ z.2.elim id fun hzB ↦ (Set.disjoint_left.mp G.hbip.disjoint hzA hzB).elim
        rcases G.hbip.mem_of_adj hadj with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩ <;>
          [exact .inl ⟨hA_of x hxA, hyB⟩; exact .inr ⟨hxB, hA_of y hyA⟩]⟩
    huniv := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
    aNum := G.aNum, bNum := G.bNum
    aClass := fun i ↦ {x : ↥V | x.1 ∈ S i}, bClass := fun j ↦ {x : ↥V | x.1 ∈ G.bClass j}
    aDisj := fun _ _ hi ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      Set.disjoint_left.mp (G.aDisj hi) (hsub _ h1) (hsub _ h2)
    bDisj := fun _ _ hj ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      Set.disjoint_left.mp (G.bDisj hj) h1 h2
    aNonempty := fun i ↦ let ⟨x, hx⟩ := hne i; ⟨⟨x, .inl (Set.mem_iUnion.mpr ⟨i, hx⟩)⟩, hx⟩
    bNonempty := fun j ↦ let ⟨y, hy⟩ := G.bNonempty j
      ⟨⟨y, .inr (G.bUnion ▸ Set.mem_iUnion.mpr ⟨j, hy⟩)⟩, hy⟩
    aUnion := by ext x; simp [Set.mem_iUnion], bUnion := by ext x; simp [← G.bUnion]
    deg_A := fun x hxA ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hxA
      (@ncard_induce_neighborSet_le _ G.finiteW _ _ x).trans
        (G.deg_A x.1 (G.aUnion ▸ Set.mem_iUnion.mpr ⟨i, hsub i hi⟩))
    deg_B := fun y hyB ↦
      (@ncard_induce_neighborSet_le _ G.finiteW _ _ y).trans (G.deg_B y.1 hyB)
    size_A := fun i ↦ (ncard_subtype_preimage (Set.subset_union_of_subset_left
      (Set.subset_iUnion S i) _)).le.trans (hsize i)
    size_B := fun j ↦ (ncard_subtype_preimage (Set.subset_union_of_subset_right
      (G.bUnion ▸ Set.subset_iUnion G.bClass j) _)).le.trans (G.size_B j) }

private lemma fin_cast_surj {m n : ℕ} (h : m = n) (i : Fin m) :
    ∃ i' : Fin n, i = Fin.cast h.symm i' := ⟨Fin.cast h i, by simp⟩
private lemma shrinkAClassesWith_aNum :
    (shrinkAClassesWith G S hsub hne hsize).aNum = G.aNum := rfl
private lemma shrinkAClassesWith_bNum :
    (shrinkAClassesWith G S hsub hne hsize).bNum = G.bNum := rfl
private lemma shrinkAClassesWith_ncard_aClass (i : Fin G.aNum) :
    ((shrinkAClassesWith G S hsub hne hsize).aClass
      (Fin.cast (shrinkAClassesWith_aNum G S hsub hne hsize).symm i)).ncard = (S i).ncard := by
  unfold shrinkAClassesWith; simp [ncard_subtype_preimage
    (Set.subset_union_of_subset_left (Set.subset_iUnion S i) _)]
private lemma shrinkAClassesWith_ncard_bClass (j : Fin G.bNum) :
    ((shrinkAClassesWith G S hsub hne hsize).bClass
      (Fin.cast (shrinkAClassesWith_bNum G S hsub hne hsize).symm j)).ncard =
      (G.bClass j).ncard := by
  unfold shrinkAClassesWith; simp [ncard_subtype_preimage
    (Set.subset_union_of_subset_right (G.bUnion ▸ Set.subset_iUnion G.bClass j) _)]
private lemma shrinkAClassesWith_bDeficit :
    (shrinkAClassesWith G S hsub hne hsize).bDeficit = G.bDeficit := by
  rw [bDeficit_eq_sum, G.bDeficit_eq_sum]
  exact Finset.sum_equiv (finCongr (shrinkAClassesWith_bNum G S hsub hne hsize))
    (fun _ ↦ by simp) fun j _ ↦ congrArg (k_B - ·) <| by
      have h := shrinkAClassesWith_ncard_bClass G S hsub hne hsize
        (Fin.cast (shrinkAClassesWith_bNum G S hsub hne hsize) j)
      simpa using h
private lemma shrinkAClassesWith_not_hasIndepTransversal (hno : ¬ G.HasIndepTransversal) :
    ¬ (shrinkAClassesWith G S hsub hne hsize).HasIndepTransversal := by
  rw [hasIndepTransversal_iff, hasIndepTransversal_iff_exists_choice
    (shrinkAClassesWith G S hsub hne hsize).isPartitionMap.pairwiseDisjoint]
  rintro ⟨f, hfmem, hfindep⟩; apply hno
  rw [hasIndepTransversal_iff,
    hasIndepTransversal_iff_exists_choice G.isPartitionMap.pairwiseDisjoint]
  refine ⟨fun p ↦ (f p).1, fun p ↦ ?_, fun _ _ hadj ↦ hfindep hadj⟩
  rcases p with i | j; exacts [hsub i (hfmem (.inl i)), hfmem (.inr j)]
end ShrinkWith

/-- Shrink every `A`-class of `G` to a `k_A`-element subset while leaving `B`-classes intact. -/
noncomputable def shrinkAClassesTo {k_A' : ℕ} (G : KBDAGraph k_A' k_B D_A D_B)
    {k_A : ℕ} (hk : 1 ≤ k_A) (hle : ∀ i : Fin G.aNum, k_A ≤ (G.aClass i).ncard) :
    KBDAGraph k_A k_B D_A D_B :=
  shrinkAClassesWith G (fun i ↦ (Set.exists_subset_card_eq (hle i)).choose)
    (fun i ↦ (Set.exists_subset_card_eq (hle i)).choose_spec.1)
    (fun i ↦ Set.nonempty_of_ncard_ne_zero
      (by rw [(Set.exists_subset_card_eq (hle i)).choose_spec.2]; omega))
    (fun i ↦ le_of_eq (Set.exists_subset_card_eq (hle i)).choose_spec.2)

section ShrinkAClassesTo
variable {k_A' : ℕ} (G : KBDAGraph k_A' k_B D_A D_B) (hk : 1 ≤ k_A)
  (hle : ∀ i : Fin G.aNum, k_A ≤ (G.aClass i).ncard)

@[simp, grind =] theorem shrinkAClassesTo_aNum :
    (G.shrinkAClassesTo hk hle).aNum = G.aNum := by unfold shrinkAClassesTo; rfl
@[simp, grind =] theorem shrinkAClassesTo_bNum :
    (G.shrinkAClassesTo hk hle).bNum = G.bNum := by unfold shrinkAClassesTo; rfl
theorem shrinkAClassesTo_ncard_aClass (i : Fin (G.shrinkAClassesTo hk hle).aNum) :
    ((G.shrinkAClassesTo hk hle).aClass i).ncard = k_A := by
  obtain ⟨i', rfl⟩ := fin_cast_surj (shrinkAClassesTo_aNum G hk hle) i
  unfold shrinkAClassesTo; exact (shrinkAClassesWith_ncard_aClass G _ _ _ _ i').trans
    (Set.exists_subset_card_eq (hle i')).choose_spec.2
theorem shrinkAClassesTo_ncard_bClass (j : Fin (G.shrinkAClassesTo hk hle).bNum) :
    ((G.shrinkAClassesTo hk hle).bClass j).ncard =
      (G.bClass (Fin.cast (shrinkAClassesTo_bNum G hk hle) j)).ncard := by
  obtain ⟨j', rfl⟩ := fin_cast_surj (shrinkAClassesTo_bNum G hk hle) j
  rw [Fin.cast_cast, Fin.cast_refl, id_eq]; unfold shrinkAClassesTo
  exact shrinkAClassesWith_ncard_bClass G _ _ _ _ j'
@[simp, grind =] theorem shrinkAClassesTo_aDeficit : (G.shrinkAClassesTo hk hle).aDeficit = 0 :=
  (aDeficit_eq_zero_iff _).mpr fun i ↦ shrinkAClassesTo_ncard_aClass G hk hle i
@[simp, grind =] theorem shrinkAClassesTo_bDeficit :
    (G.shrinkAClassesTo hk hle).bDeficit = G.bDeficit := by
  unfold shrinkAClassesTo; exact shrinkAClassesWith_bDeficit G _ _ _ _
theorem shrinkAClassesTo_isFull (hb : G.bDeficit = 0) : (G.shrinkAClassesTo hk hle).IsFull := by
  rw [isFull_iff, shrinkAClassesTo_aDeficit, shrinkAClassesTo_bDeficit, hb]; exact ⟨rfl, rfl⟩
theorem shrinkAClassesTo_not_hasIndepTransversal (hno : ¬ G.HasIndepTransversal) :
    ¬ (G.shrinkAClassesTo hk hle).HasIndepTransversal := by
  unfold shrinkAClassesTo; exact shrinkAClassesWith_not_hasIndepTransversal G _ _ _ _ hno
end ShrinkAClassesTo

/-- Trim ONLY the single `A`-class `i₀` down to `m` vertices (`1 ≤ m ≤ |G.aClass i₀|`) while
keeping every other `A`-class and every `B`-class unchanged. -/
noncomputable def shrinkSingleAClass (G : KBDAGraph k_A k_B D_A D_B)
    (i₀ : Fin G.aNum) (m : ℕ) (hm1 : 1 ≤ m) (hle : m ≤ (G.aClass i₀).ncard) :
    KBDAGraph k_A k_B D_A D_B :=
  let S₀ := (Set.exists_subset_card_eq hle).choose
  have hS₀ : S₀ ⊆ G.aClass i₀ ∧ S₀.ncard = m := (Set.exists_subset_card_eq hle).choose_spec
  shrinkAClassesWith G (fun i ↦ if i = i₀ then S₀ else G.aClass i)
    (fun i ↦ by split_ifs with h; exacts [h ▸ hS₀.1, Set.Subset.rfl])
    (fun i ↦ by split_ifs; exacts [Set.nonempty_of_ncard_ne_zero (by rw [hS₀.2]; omega),
      G.aNonempty i])
    (fun i ↦ by split_ifs; exacts [hS₀.2.symm ▸ hle.trans (G.size_A i₀), G.size_A i])

section ShrinkSingleAClass
variable (G : KBDAGraph k_A k_B D_A D_B) (i₀ : Fin G.aNum) (m : ℕ) (hm1 : 1 ≤ m)
  (hle : m ≤ (G.aClass i₀).ncard)

@[simp, grind =] theorem shrinkSingleAClass_aNum :
    (G.shrinkSingleAClass i₀ m hm1 hle).aNum = G.aNum := by unfold shrinkSingleAClass; rfl
@[simp, grind =] theorem shrinkSingleAClass_bNum :
    (G.shrinkSingleAClass i₀ m hm1 hle).bNum = G.bNum := by unfold shrinkSingleAClass; rfl
theorem shrinkSingleAClass_ncard_aClass (i : Fin (G.shrinkSingleAClass i₀ m hm1 hle).aNum) :
    ((G.shrinkSingleAClass i₀ m hm1 hle).aClass i).ncard =
      if Fin.cast (shrinkSingleAClass_aNum G i₀ m hm1 hle) i = i₀ then m
      else (G.aClass (Fin.cast (shrinkSingleAClass_aNum G i₀ m hm1 hle) i)).ncard := by
  obtain ⟨i', rfl⟩ := fin_cast_surj (shrinkSingleAClass_aNum G i₀ m hm1 hle) i
  rw [Fin.cast_cast, Fin.cast_refl, id_eq]; unfold shrinkSingleAClass
  rw [shrinkAClassesWith_ncard_aClass]
  split_ifs; exacts [(Set.exists_subset_card_eq hle).choose_spec.2, rfl]
theorem shrinkSingleAClass_ncard_bClass (j : Fin (G.shrinkSingleAClass i₀ m hm1 hle).bNum) :
    ((G.shrinkSingleAClass i₀ m hm1 hle).bClass j).ncard =
      (G.bClass (Fin.cast (shrinkSingleAClass_bNum G i₀ m hm1 hle) j)).ncard := by
  obtain ⟨j', rfl⟩ := fin_cast_surj (shrinkSingleAClass_bNum G i₀ m hm1 hle) j
  rw [Fin.cast_cast, Fin.cast_refl, id_eq]; unfold shrinkSingleAClass
  exact shrinkAClassesWith_ncard_bClass G _ _ _ _ j'
theorem shrinkSingleAClass_aDeficit :
    (G.shrinkSingleAClass i₀ m hm1 hle).aDeficit = G.aDeficit + ((G.aClass i₀).ncard - m) := by
  classical
  rw [aDeficit_eq_sum, G.aDeficit_eq_sum]
  have hsum : (∑ i : Fin (G.shrinkSingleAClass i₀ m hm1 hle).aNum,
        (k_A - ((G.shrinkSingleAClass i₀ m hm1 hle).aClass i).ncard)) =
      ∑ i : Fin G.aNum, (k_A - if i = i₀ then m else (G.aClass i).ncard) :=
    Finset.sum_equiv (finCongr (shrinkSingleAClass_aNum G i₀ m hm1 hle))
      (fun _ ↦ by simp) fun i _ ↦ by rw [shrinkSingleAClass_ncard_aClass]; rfl
  have hrest : (∑ i ∈ Finset.univ.erase i₀, (k_A - if i = i₀ then m else (G.aClass i).ncard)) =
      ∑ i ∈ Finset.univ.erase i₀, (k_A - (G.aClass i).ncard) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ k_A - (G.aClass i).ncard) (Finset.mem_univ i₀),
    hrest, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have := G.size_A i₀; omega
@[simp, grind =] theorem shrinkSingleAClass_bDeficit :
    (G.shrinkSingleAClass i₀ m hm1 hle).bDeficit = G.bDeficit := by
  unfold shrinkSingleAClass; exact shrinkAClassesWith_bDeficit G _ _ _ _
theorem shrinkSingleAClass_not_hasIndepTransversal (hno : ¬ G.HasIndepTransversal) :
    ¬ (G.shrinkSingleAClass i₀ m hm1 hle).HasIndepTransversal := by
  unfold shrinkSingleAClass; exact shrinkAClassesWith_not_hasIndepTransversal G _ _ _ _ hno
end ShrinkSingleAClass

private def weakenDeg {D_A' D_B' D_A D_B : ℕ} (G : KBDAGraph k_A k_B D_A' D_B')
    (hDA : D_A' ≤ D_A) (hDB : D_B' ≤ D_B) : KBDAGraph k_A k_B D_A D_B :=
  { G with deg_A := fun x hx ↦ (G.deg_A x hx).trans hDA,
           deg_B := fun y hy ↦ (G.deg_B y hy).trans hDB }

/-- Cast a `(k_A, k_B, D_A', D_B)`-graph to a `(k_A, k_B, D_A, D_B)`-graph when `D_A' ≤ D_A`. -/
def weakenDegA {D_A' D_A : ℕ} (G : KBDAGraph k_A k_B D_A' D_B) (hDA : D_A' ≤ D_A) :
    KBDAGraph k_A k_B D_A D_B := weakenDeg G hDA le_rfl

section WeakenDegA
variable {D_A' : ℕ} (G : KBDAGraph k_A k_B D_A' D_B) (hDA : D_A' ≤ D_A)
@[simp, grind =] theorem weakenDegA_aNum : (G.weakenDegA hDA).aNum = G.aNum := by
  unfold weakenDegA weakenDeg; rfl
@[simp, grind =] theorem weakenDegA_bNum : (G.weakenDegA hDA).bNum = G.bNum := by
  unfold weakenDegA weakenDeg; rfl
@[simp, grind =] theorem weakenDegA_aDeficit : (G.weakenDegA hDA).aDeficit = G.aDeficit := by
  rw [aDeficit_def, aDeficit_def]; unfold weakenDegA weakenDeg; rfl
@[simp, grind =] theorem weakenDegA_bDeficit : (G.weakenDegA hDA).bDeficit = G.bDeficit := by
  rw [bDeficit_def, bDeficit_def]; unfold weakenDegA weakenDeg; rfl
@[simp, grind =] theorem weakenDegA_isFull_iff : (G.weakenDegA hDA).IsFull ↔ G.IsFull := by
  rw [isFull_iff, isFull_iff, weakenDegA_aDeficit, weakenDegA_bDeficit]
@[simp, grind =] theorem weakenDegA_hasIndepTransversal_iff :
    (G.weakenDegA hDA).HasIndepTransversal ↔ G.HasIndepTransversal :=
  by unfold HasIndepTransversal weakenDegA weakenDeg partitionMap; rfl
end WeakenDegA

/-- Cast a `(k_A, k_B, D_A, D_B')`-graph to a `(k_A, k_B, D_A, D_B)`-graph when `D_B' ≤ D_B`. -/
def weakenDegB {D_B' D_B : ℕ} (G : KBDAGraph k_A k_B D_A D_B') (hDB : D_B' ≤ D_B) :
    KBDAGraph k_A k_B D_A D_B := weakenDeg G le_rfl hDB

section WeakenDegB
variable {D_B' : ℕ} (G : KBDAGraph k_A k_B D_A D_B') (hDB : D_B' ≤ D_B)
@[simp, grind =] theorem weakenDegB_aNum : (G.weakenDegB hDB).aNum = G.aNum := by
  unfold weakenDegB weakenDeg; rfl
@[simp, grind =] theorem weakenDegB_bNum : (G.weakenDegB hDB).bNum = G.bNum := by
  unfold weakenDegB weakenDeg; rfl
@[simp, grind =] theorem weakenDegB_aDeficit : (G.weakenDegB hDB).aDeficit = G.aDeficit := by
  rw [aDeficit_def, aDeficit_def]; unfold weakenDegB weakenDeg; rfl
@[simp, grind =] theorem weakenDegB_bDeficit : (G.weakenDegB hDB).bDeficit = G.bDeficit := by
  rw [bDeficit_def, bDeficit_def]; unfold weakenDegB weakenDeg; rfl
@[simp, grind =] theorem weakenDegB_isFull_iff : (G.weakenDegB hDB).IsFull ↔ G.IsFull := by
  rw [isFull_iff, isFull_iff, weakenDegB_aDeficit, weakenDegB_bDeficit]
@[simp, grind =] theorem weakenDegB_hasIndepTransversal_iff :
    (G.weakenDegB hDB).HasIndepTransversal ↔ G.HasIndepTransversal :=
  by unfold HasIndepTransversal weakenDegB weakenDeg partitionMap; rfl
end WeakenDegB

end Operations
end KBDAGraph
end Papers.arxiv_2308_14778
