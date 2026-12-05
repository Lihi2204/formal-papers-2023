/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Wang, Xinmin Hou, Yue Ma, "Spectral
   extrema of graphs with bounded clique number and matching number", arXiv:2302.04695v1,
   https://arxiv.org/abs/2302.04695v1, DOI: https://doi.org/10.1016/j.laa.2023.03.026. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04695.Defs
public import PaperLib.Combinatorics.SimpleGraph.TutteBerge
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import PaperLib.Combinatorics.SpectralGraph.EquitableQuotient

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Preliminaries and Switching Lemmas

This module formalizes the graph-theoretic and spectral preliminaries from Section 2 of Wang, Hou,
and Ma (arXiv:2302.04695):
- non-cut vertex removal in finite connected graphs (`exists_connected_induce_ne`,
  `exists_two_connected_induce_sdiff`);
- `OddComponentPartition`, the small-order counterexample `lemma2_1_counterexample_small_n`
  showing that the Tutte–Berge characterization requires `s ≤ Fintype.card V`, and the sharp
  equivalence `isMatchingFree_succ_iff_exists_oddComponentPartition` (Lemma 2.1);
- equitable quotient spectral radius and greatest characteristic-polynomial root
  `equitable_quotient_spectralRadius` (Lemma 2.4);
- set-switching quadratic perturbation `dotProduct_adjMatrix_setSwitch_sub_mulVec`,
  spectral-radius dichotomy `setSwitch_adjSpectralRadius_ge_or` (Proposition 2.5),
  clique-freeness preservation `cliqueFree_setSwitch_of_uniform_neighbor`, and simultaneous
  subset switching to a single vertex (`dotProduct_adjMatrix_setSwitch_singleton_sub_mulVec`,
  `dotProduct_adjMatrix_setSwitch_subset_ge`).
-/

public section

namespace Papers.arxiv_2302_04695

open SimpleGraph
open scoped Matrix

section NonCutRemoval

private def iso_induce_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    (v : (A : Set V)) :
    (G.induce (A : Set V)).induce {w : (A : Set V) | w ≠ v} ≃g
      G.induce ((A.erase v.1 : Finset V) : Set V) where
  toFun x :=
    ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩)⟩
  invFun y :=
    ⟨⟨y.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp y.2))⟩,
      fun h ↦ Finset.ne_of_mem_erase (Finset.mem_coe.mp y.2) (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; rfl

/-- Every finite connected graph on at least two vertices has a non-cut vertex, whose deletion
leaves a connected induced subgraph. -/
theorem exists_connected_induce_ne {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.Connected) (hcard : 2 ≤ Fintype.card W) :
    ∃ v : W, (H.induce {w : W | w ≠ v}).Connected := by
  classical
  let r : W := hH.nonempty.some
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset W)
    (fun u ↦ H.dist r u) ⟨r, Finset.mem_univ r⟩
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z, hzr⟩ := exists_ne r
  have hz_pos : 0 < H.dist r z := hH.pos_dist_of_ne hzr.symm
  have hv_pos : 0 < H.dist r v := lt_of_lt_of_le hz_pos (hvmax z (Finset.mem_univ z))
  have hrv : r ≠ v := by
    intro hEq
    subst hEq
    simp at hv_pos
  have hreach_r : ∀ x' : {w : W | w ≠ v},
      (H.induce {w : W | w ≠ v}).Reachable ⟨r, hrv⟩ x' := by
    rintro ⟨x, hxv⟩
    obtain ⟨w, hw⟩ := hH.exists_walk_length_eq_dist r x
    have hv_not_mem : v ∉ w.support := by
      intro hv_supp
      have hsplit :
          (w.takeUntil v hv_supp).length + (w.dropUntil v hv_supp).length = w.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have hdrop_ne : (w.dropUntil v hv_supp).length ≠ 0 := by
        intro hzero
        exact hxv ((SimpleGraph.Walk.eq_of_length_eq_zero hzero).symm)
      have htake_lt : (w.takeUntil v hv_supp).length < w.length := by omega
      have hdist_v : H.dist r v ≤ (w.takeUntil v hv_supp).length :=
        H.dist_le (w.takeUntil v hv_supp)
      have hdist_x : H.dist r x ≤ H.dist r v := hvmax x (Finset.mem_univ x)
      omega
    exact ⟨w.induce {u : W | u ≠ v} (fun y hy hEq ↦ hv_not_mem (hEq ▸ hy))⟩
  have : Nonempty {w : W | w ≠ v} := ⟨⟨r, hrv⟩⟩
  exact ⟨v, ⟨fun x y ↦ (hreach_r x).symm.trans (hreach_r y)⟩⟩

/-- Every connected induced subgraph on at least three vertices contains two distinct vertices
whose removal leaves a connected induced subgraph. -/
theorem exists_two_connected_induce_sdiff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} (hconn : (G.induce (A : Set V)).Connected)
    (hcard : 3 ≤ A.card) :
    ∃ u₁ u₂ : V, u₁ ∈ A ∧ u₂ ∈ A ∧ u₁ ≠ u₂ ∧
      (G.induce ((A \ {u₁, u₂} : Finset V) : Set V)).Connected := by
  have hcard₁ : 2 ≤ Fintype.card (A : Set V) := by
    simpa [Fintype.card_coe] using by omega
  obtain ⟨v₁, hv₁⟩ := exists_connected_induce_ne hconn hcard₁
  have hconn₁ : (G.induce ((A.erase v₁.1 : Finset V) : Set V)).Connected :=
    (iso_induce_erase G A v₁).connected_iff.mp hv₁
  have hcard₂ : 2 ≤ Fintype.card ((A.erase v₁.1 : Finset V) : Set V) := by
    have herase : (A.erase v₁.1).card = A.card - 1 := Finset.card_erase_of_mem v₁.2
    simpa [Fintype.card_coe] using by omega
  obtain ⟨v₂, hv₂⟩ := exists_connected_induce_ne hconn₁ hcard₂
  have hconn₂ : (G.induce (((A.erase v₁.1).erase v₂.1 : Finset V) : Set V)).Connected :=
    (iso_induce_erase G (A.erase v₁.1) v₂).connected_iff.mp hv₂
  have hv₂_mem : v₂.1 ∈ A.erase v₁.1 := v₂.2
  have hv₂_ne : v₁.1 ≠ v₂.1 := (Finset.ne_of_mem_erase hv₂_mem).symm
  have hsdiff : (A.erase v₁.1).erase v₂.1 = A \ {v₁.1, v₂.1} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hsdiff] at hconn₂
  exact ⟨v₁.1, v₂.1, v₁.2, Finset.mem_of_mem_erase hv₂_mem, hv₂_ne, hconn₂⟩

end NonCutRemoval

section OddPartition

/-- An *odd-component partition* of a finite simple graph `G` with barrier `B : Finset V` and
components `A : Fin m → Finset V` of `G - B` all of odd cardinality. -/
structure OddComponentPartition {V : Type*} [Fintype V] (G : SimpleGraph V) (B : Finset V)
    {m : ℕ} (A : Fin m → Finset V) : Prop where
  /-- Every component `A i` is disjoint from the barrier `B`. -/
  disjoint_B : ∀ i, Disjoint B (A i)
  /-- Distinct components `A i` and `A j` are disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint A)
  /-- `B` together with `{A i}` covers all vertices of `V`. -/
  cover : ∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i
  /-- Every induced subgraph `G[A i]` is connected (and hence nonempty). -/
  connected : ∀ i, (G.induce (A i : Set V)).Connected
  /-- No edge of `G` crosses between distinct components `A i` and `A j`. -/
  no_cross_adj : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v
  /-- Every component `A i` has odd vertex cardinality. -/
  odd_card : ∀ i, Odd (A i).card

theorem oddComponentPartition_def {V : Type*} [Fintype V] (G : SimpleGraph V) (B : Finset V)
    {m : ℕ} (A : Fin m → Finset V) :
    OddComponentPartition G B A ↔
      (∀ i, Disjoint B (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧
      (∀ i, (G.induce (A i : Set V)).Connected) ∧
      (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
      (∀ i, Odd (A i).card) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

@[simp, grind =]
theorem oddComponentPartition_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {B : Finset V}
    {m : ℕ} {A : Fin m → Finset V} :
    OddComponentPartition G B A ↔
      (∀ i, Disjoint B (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧
      (∀ i, (G.induce (A i : Set V)).Connected) ∧
      (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
      (∀ i, Odd (A i).card) :=
  oddComponentPartition_def G B A

theorem OddComponentPartition.card_add_sum_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V} (h : OddComponentPartition G B A) :
    B.card + ∑ i, (A i).card = Fintype.card V := by
  classical
  have hdisj_union : Disjoint B (Finset.univ.biUnion A) :=
    (Finset.disjoint_biUnion_right B Finset.univ A).mpr fun i _ ↦ h.disjoint_B i
  have hunion_univ : B ∪ Finset.univ.biUnion A = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact h.cover v
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ h.pairwise_disjoint hij),
    ← Finset.card_union_of_disjoint hdisj_union, hunion_univ, Finset.card_univ]

theorem OddComponentPartition.card_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V} (h : OddComponentPartition G B A)
    (i : Fin m) :
    0 < (A i).card :=
  (h.odd_card i).pos

theorem OddComponentPartition.of_tutteBerge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : G.IsTutteBergeOddDecomposition B A) :
    OddComponentPartition G B A :=
  ⟨h.disjoint_B, h.pairwise_disjoint, h.cover, h.connected, h.no_cross_adj, h.odd_card⟩

theorem isMatchingFree_succ_of_oddComponentPartition_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : OddComponentPartition G B A) {s : ℕ}
    (hs : B.card + ∑ i, ((A i).card - 1) / 2 ≤ s) :
    IsMatchingFree G (s + 1) := by
  rw [isMatchingFree_succ_iff_maxMatchingSize_le]
  exact le_trans
    (SimpleGraph.maxMatchingSize_le_card_add_sum_sub_one_div_two_of_separated_partition
      h.cover h.no_cross_adj h.odd_card) hs

theorem isMatchingFree_succ_of_oddComponentPartition {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : OddComponentPartition G B A) {s : ℕ}
    (hs : B.card + ∑ i, ((A i).card - 1) / 2 = s) :
    IsMatchingFree G (s + 1) :=
  isMatchingFree_succ_of_oddComponentPartition_le h hs.le

/-- Counterexample showing that Lemma 2.1 fails when `s > |V|`: the 1-vertex empty graph is
`M_3`-free (`s = 2`), yet admits no odd-component partition with `|B| + ∑ (|A_i| - 1)/2 = 2`. -/
theorem lemma2_1_counterexample_small_n :
    IsMatchingFree (⊥ : SimpleGraph (Fin 1)) (2 + 1) ∧
      ¬ ∃ (B : Finset (Fin 1)) (m : ℕ) (A : Fin m → Finset (Fin 1)),
        OddComponentPartition (⊥ : SimpleGraph (Fin 1)) B A ∧
          B.card + ∑ i, ((A i).card - 1) / 2 = 2 := by
  refine ⟨isMatchingFree_bot 2, ?_⟩
  rintro ⟨B, m, A, hpart, hsum⟩
  have hle : ∑ i : Fin m, ((A i).card - 1) / 2 ≤ ∑ i : Fin m, (A i).card :=
    Finset.sum_le_sum fun i _ ↦ by omega
  have hcard : B.card + ∑ i, (A i).card = Fintype.card (Fin 1) := hpart.card_add_sum_card
  simp only [Fintype.card_fin] at hcard
  omega

private lemma exists_oddComponentPartition_of_sum_add_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} (hs : s ≤ Fintype.card V) :
    ∀ d : ℕ, ∀ (B : Finset V) (m : ℕ) (A : Fin m → Finset V),
      OddComponentPartition G B A →
      B.card + ∑ i, ((A i).card - 1) / 2 + d = s →
      ∃ (B' : Finset V) (m' : ℕ) (A' : Fin m' → Finset V),
        OddComponentPartition G B' A' ∧ B'.card + ∑ i, ((A' i).card - 1) / 2 = s
  | 0, B, m, A, hP, hsum => ⟨B, m, A, hP, by omega⟩
  | d + 1, B, m, A, hP, hsum => by
    classical
    have hm_ne : m ≠ 0 := by
      rintro rfl
      have hcard := hP.card_add_sum_card
      simp only [Fin.sum_univ_zero, add_zero] at hcard hsum
      omega
    obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hodd0 : Odd (A 0).card := hP.odd_card 0
    by_cases hcard1 : (A 0).card = 1
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
      have hu_mem : u ∈ A 0 := hu ▸ Finset.mem_singleton_self u
      have hu_not_B : u ∉ B := Finset.disjoint_left.mp (hP.disjoint_B 0).symm hu_mem
      let B' : Finset V := insert u B
      let A' : Fin m₁ → Finset V := fun j ↦ A j.succ
      have hP' : OddComponentPartition G B' A' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Finset.disjoint_insert_left.mpr ⟨?_, hP.disjoint_B j.succ⟩
          exact Finset.disjoint_left.mp
            (hP.pairwise_disjoint (Fin.succ_ne_zero j).symm) hu_mem
        · intro j₁ j₂ hj
          exact hP.pairwise_disjoint ((Fin.succ_injective m₁).ne hj)
        · intro v
          rcases hP.cover v with hvB | ⟨i, hvi⟩
          · exact Or.inl (Finset.mem_insert_of_mem hvB)
          · refine Fin.cases ?_ (fun j h ↦ Or.inr ⟨j, h⟩) i hvi
            intro hv0
            rw [hu, Finset.mem_singleton] at hv0
            exact Or.inl (hv0 ▸ Finset.mem_insert_self u B)
        · intro j
          exact hP.connected j.succ
        · intro j₁ j₂ hj u' hu' v' hv'
          exact hP.no_cross_adj ((Fin.succ_injective m₁).ne hj) hu' hv'
        · intro j
          exact hP.odd_card j.succ
      have hsum' : B'.card + ∑ j, ((A' j).card - 1) / 2 + d = s := by
        have hB' : B'.card = B.card + 1 := Finset.card_insert_of_notMem hu_not_B
        have hS : ∑ i : Fin (m₁ + 1), ((A i).card - 1) / 2 =
            ((A 0).card - 1) / 2 + ∑ j : Fin m₁, ((A' j).card - 1) / 2 :=
          Fin.sum_univ_succ (fun i ↦ ((A i).card - 1) / 2)
        rw [hS, hcard1] at hsum
        have h0 : (1 - 1) / 2 = 0 := by norm_num
        rw [h0, zero_add] at hsum
        rw [hB']
        omega
      exact exists_oddComponentPartition_of_sum_add_eq hs d B' m₁ A' hP' hsum'
    · have hcard3 : 3 ≤ (A 0).card := by
        obtain ⟨q, hq⟩ := hodd0
        omega
      obtain ⟨u₁, u₂, hu₁, hu₂, hne, hconn'⟩ :=
        exists_two_connected_induce_sdiff (hP.connected 0) hcard3
      have hu₁B : u₁ ∉ B := Finset.disjoint_left.mp (hP.disjoint_B 0).symm hu₁
      have hu₂B : u₂ ∉ B := Finset.disjoint_left.mp (hP.disjoint_B 0).symm hu₂
      let B' : Finset V := insert u₁ (insert u₂ B)
      let A' : Fin (m₁ + 1) → Finset V := fun i ↦ if i = 0 then A 0 \ {u₁, u₂} else A i
      have hA'sub : ∀ i, A' i ⊆ A i := fun i ↦ by
        by_cases hi : i = 0
        · simp [A', hi, Finset.sdiff_subset]
        · simp [A', hi]
      have hP' : OddComponentPartition G B' A' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Finset.disjoint_insert_left.mpr ⟨?_, Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩⟩
          · by_cases hi : i = 0
            · simp [A', hi]
            · simp only [A', hi, ↓reduceIte]
              exact Finset.disjoint_left.mp (hP.pairwise_disjoint (Ne.symm hi)) hu₁
          · by_cases hi : i = 0
            · simp [A', hi]
            · simp only [A', hi, ↓reduceIte]
              exact Finset.disjoint_left.mp (hP.pairwise_disjoint (Ne.symm hi)) hu₂
          · exact (hP.disjoint_B i).mono_right (hA'sub i)
        · intro i j hij
          exact (hP.pairwise_disjoint hij).mono (hA'sub i) (hA'sub j)
        · intro v
          rcases hP.cover v with hvB | ⟨i, hvi⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvB))
          · by_cases hi : i = 0
            · subst hi
              by_cases h1 : v = u₁
              · subst h1
                exact Or.inl (Finset.mem_insert_self v _)
              · by_cases h2 : v = u₂
                · subst h2
                  exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
                · refine Or.inr ⟨0, ?_⟩
                  simp [A', hvi, h1, h2]
            · exact Or.inr ⟨i, by simp [A', hi, hvi]⟩
        · intro i
          by_cases hi : i = 0
          · subst hi
            have hA'0 : A' 0 = A 0 \ {u₁, u₂} := by simp [A']
            rw [hA'0]
            exact hconn'
          · have hA'i : A' i = A i := by simp [A', hi]
            rw [hA'i]
            exact hP.connected i
        · intro i j hij u hu v hv
          exact hP.no_cross_adj hij (hA'sub i hu) (hA'sub j hv)
        · intro i
          by_cases hi : i = 0
          · subst hi
            have hsub : ({u₁, u₂} : Finset V) ⊆ A 0 := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hu₁
              · rw [Finset.mem_singleton] at hx
                exact hx ▸ hu₂
            have hpair_card : ({u₁, u₂} : Finset V).card = 2 := Finset.card_pair hne
            have hcard0 : (A' 0).card = (A 0).card - 2 := by
              simp [A', Finset.card_sdiff_of_subset hsub, hpair_card]
            rw [hcard0]
            obtain ⟨q, hq⟩ := hodd0
            refine ⟨q - 1, by omega⟩
          · simpa [A', hi] using hP.odd_card i
      have hsum' : B'.card + ∑ i, ((A' i).card - 1) / 2 + d = s := by
        have hB' : B'.card = B.card + 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hu₂B]
          simp [hne, hu₁B]
        have hsub : ({u₁, u₂} : Finset V) ⊆ A 0 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu₁
          · rw [Finset.mem_singleton] at hx
            exact hx ▸ hu₂
        have hcard0 : (A' 0).card = (A 0).card - 2 := by
          simp [A', Finset.card_sdiff_of_subset hsub, Finset.card_pair hne]
        have hS : ∑ i : Fin (m₁ + 1), ((A i).card - 1) / 2 =
            ((A 0).card - 1) / 2 + ∑ j : Fin m₁, ((A j.succ).card - 1) / 2 :=
          Fin.sum_univ_succ (fun i ↦ ((A i).card - 1) / 2)
        have hS' : ∑ i : Fin (m₁ + 1), ((A' i).card - 1) / 2 =
            ((A' 0).card - 1) / 2 + ∑ j : Fin m₁, ((A' j.succ).card - 1) / 2 :=
          Fin.sum_univ_succ (fun i ↦ ((A' i).card - 1) / 2)
        have htail : ∑ j : Fin m₁, ((A' j.succ).card - 1) / 2 =
            ∑ j : Fin m₁, ((A j.succ).card - 1) / 2 :=
          Finset.sum_congr rfl fun j _ ↦ by simp [A', Fin.succ_ne_zero j]
        have hdiv : ((A 0).card - 2 - 1) / 2 + 1 = ((A 0).card - 1) / 2 := by omega
        rw [hS] at hsum
        rw [hB', hS', htail, hcard0]
        omega
      exact exists_oddComponentPartition_of_sum_add_eq hs d B' (m₁ + 1) A' hP' hsum'

/-- **Sharp Lemma 2.1 (Tutte–Berge characterization)**: when `s ≤ |V|`, a finite simple graph `G`
is `M_{s+1}`-free if and only if there exists an odd-component partition `(B, A)` with
`|B| + ∑ i, (|A_i| - 1) / 2 = s`. -/
theorem isMatchingFree_succ_iff_exists_oddComponentPartition {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} (hs : s ≤ Fintype.card V) :
    IsMatchingFree G (s + 1) ↔
      ∃ (B : Finset V) (m : ℕ) (A : Fin m → Finset V),
        OddComponentPartition G B A ∧ B.card + ∑ i, ((A i).card - 1) / 2 = s := by
  constructor
  · intro hfree
    classical
    rw [isMatchingFree_succ_iff_maxMatchingSize_le] at hfree
    obtain ⟨B, m, A, hTB⟩ := G.exists_isTutteBergeOddDecomposition
    have hP : OddComponentPartition G B A := OddComponentPartition.of_tutteBerge hTB
    have hle : B.card + ∑ i, ((A i).card - 1) / 2 ≤ s := by
      rw [hTB.maxMatchingSize_eq]
      exact hfree
    refine exists_oddComponentPartition_of_sum_add_eq hs
      (s - (B.card + ∑ i, ((A i).card - 1) / 2)) B m A hP (by omega)
  · rintro ⟨B, m, A, hP, hsum⟩
    exact isMatchingFree_succ_of_oddComponentPartition hP hsum

end OddPartition

section EquitableQuotientLemma

/-- **Lemma 2.4 (`\label{quotmatrix}`)**: if `M` is a symmetric irreducible real matrix on a
nonempty finite type and `B` is an equitable quotient matrix of `M` under a surjective partition
`P`, then `M` and `B` have the same spectral radius and `M.realSpectralRadius` is the greatest
real root of `B.charpoly`. -/
theorem equitable_quotient_spectralRadius {V ι : Type*} [Fintype V] [Nonempty V]
    [Fintype ι] [DecidableEq ι] {P : V → ι} {M : Matrix V V ℝ} {B : Matrix ι ι ℝ}
    (hMsymm : M.IsSymm) (hMirr : M.IsIrreducible) (hP : Matrix.IsEquitablePartition P B M)
    (hsurj : Function.Surjective P) :
    M.realSpectralRadius = B.realSpectralRadius ∧
      IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} M.realSpectralRadius := by
  classical
  have hMnn : ∀ i j, 0 ≤ M i j := hMirr.nonneg
  have hMherm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hMsymm
  have hgreat := hP.isGreatest_isRoot_charpoly_maxEigenvalue hsurj hMherm hMnn
  rw [← hMsymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hMnn] at hgreat
  let S : Matrix ι ι ℝ := Matrix.symmetrizedEquitableQuotient P B
  have hS_symm : S.IsSymm := hP.isSymm_symmetrizedEquitableQuotient hMherm
  have hB_nn : ∀ a b : ι, 0 ≤ B a b := fun a b ↦ by
    obtain ⟨i, rfl⟩ := hsurj a
    rw [← hP i b]
    exact Finset.sum_nonneg fun j _ ↦ hMnn i j
  have hS_nn : ∀ a b : ι, 0 ≤ S a b := fun a b ↦ by
    simp only [S, Matrix.symmetrizedEquitableQuotient_apply]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hB_nn a b)) (Real.sqrt_nonneg _)
  have hS_spec : S.realSpectralRadius = B.realSpectralRadius := by
    have hcp : S.charpoly = B.charpoly := Matrix.charpoly_symmetrizedEquitableQuotient hsurj B
    have hspec :
        spectrum ℂ (S.map Complex.ofRealHom : Matrix ι ι ℂ) =
          spectrum ℂ (B.map Complex.ofRealHom : Matrix ι ι ℂ) := by
      ext μ
      simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hcp]
    rw [Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def,
      spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  have hS_max : M.realSpectralRadius = S.realSpectralRadius := by
    have : Nonempty ι := Nonempty.map P ‹Nonempty V›
    rw [hMsymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hMnn,
      ← hP.maxEigenvalue_symmetrizedEquitableQuotient hsurj hMherm hMnn,
      ← hS_symm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hS_nn]
  exact ⟨hS_max.trans hS_spec, hgreat⟩

end EquitableQuotientLemma

section SetSwitching

theorem setNeighbor_singleton {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    setNeighbor G {v} = G.neighborFinset v := by
  ext z
  simp [mem_setNeighbor]

/-- Quadratic-form identity for set switching `G_{S → T}` when `S` is an independent set with
uniform neighborhoods and no edges to `T` (`\label{PROP:p1}` calculation). -/
theorem dotProduct_adjMatrix_setSwitch_sub_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    (hSind : G.IsIndepSet (S : Set V))
    (hSu : ∀ u ∈ S, G.neighborFinset u = setNeighbor G S)
    (hSTno : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) (x : V → ℝ) :
    x ⬝ᵥ (((setSwitch G S T).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * (∑ u ∈ S, x u) * (∑ z ∈ setNeighbor G T, x z - ∑ z ∈ setNeighbor G S, x z) := by
  rw [SimpleGraph.dotProduct_adjMatrix_sub_mulVec G (setSwitch G S T) x x]
  let w : V → ℝ := fun z ↦
    (if z ∈ setNeighbor G T then (1 : ℝ) else 0) - (if z ∈ setNeighbor G S then 1 else 0)
  have hw_S : ∀ z ∈ S, w z = 0 := by
    intro z hz
    have hnotT : z ∉ setNeighbor G T := by
      rw [mem_setNeighbor]
      rintro ⟨v, hv, hadj⟩
      exact hSTno z hz v hv hadj.symm
    have hnotS : z ∉ setNeighbor G S := by
      rw [mem_setNeighbor]
      rintro ⟨u, hu, hadj⟩
      exact hSind hu hz hadj.ne hadj
    simp only [w, hnotT, hnotS, ↓reduceIte, sub_self]
  have hpoint : ∀ u v : V,
      ((if (setSwitch G S T).Adj u v then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) *
        (x u * x v) =
      (if u ∈ S then w v * (x u * x v) else 0) +
        (if v ∈ S then w u * (x u * x v) else 0) := by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have h1 : ¬ (setSwitch G S T).Adj u v := by simp [setSwitch_adj, hu, hv]
      have h2 : ¬ G.Adj u v := by
        by_cases heq : u = v
        · subst heq; exact G.loopless.irrefl u
        · exact hSind hu hv heq
      simp only [hu, hv, ↓reduceIte, h1, h2, sub_self, zero_mul, hw_S u hu, hw_S v hv, add_zero]
    · have h1 : (setSwitch G S T).Adj u v ↔ v ∈ setNeighbor G T := by
        simp [setSwitch_adj, hu, hv, mem_setNeighbor]
      have h2 : G.Adj u v ↔ v ∈ setNeighbor G S := by
        rw [← mem_neighborFinset, hSu u hu]
      by_cases hT : v ∈ setNeighbor G T <;> by_cases hS : v ∈ setNeighbor G S <;>
        simp only [hu, hv, ↓reduceIte, add_zero, w, h1, h2, hT, hS]
    · have h1 : (setSwitch G S T).Adj u v ↔ u ∈ setNeighbor G T := by
        simp [setSwitch_adj, hu, hv, mem_setNeighbor]
      have h2 : G.Adj u v ↔ u ∈ setNeighbor G S := by
        rw [G.adj_comm, ← mem_neighborFinset, hSu v hv]
      by_cases hT : u ∈ setNeighbor G T <;> by_cases hS : u ∈ setNeighbor G S <;>
        simp only [hu, hv, ↓reduceIte, zero_add, w, h1, h2, hT, hS]
    · have h1 : (setSwitch G S T).Adj u v ↔ G.Adj u v := by
        simp [setSwitch_adj, hu, hv]
      by_cases huv : G.Adj u v <;>
        simp only [hu, hv, ↓reduceIte, h1, huv, sub_self, zero_mul, add_zero]
  simp_rw [hpoint, Finset.sum_add_distrib]
  have hsum1 :
      ∑ u : V, ∑ v : V, (if u ∈ S then w v * (x u * x v) else 0) =
        (∑ u ∈ S, x u) * (∑ z ∈ setNeighbor G T, x z - ∑ z ∈ setNeighbor G S, x z) := by
    have hsplit :
        ∑ u : V, ∑ v : V, (if u ∈ S then w v * (x u * x v) else 0) =
          ∑ u ∈ S, x u * ∑ v : V, w v * x v := by
      have hinner : ∀ u : V,
          ∑ v : V, (if u ∈ S then w v * (x u * x v) else 0) =
            if u ∈ S then x u * ∑ v : V, w v * x v else 0 := fun u ↦ by
        by_cases hu : u ∈ S
        · simp only [hu, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
        · simp [hu]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
    have hwsum : ∑ v : V, w v * x v =
        ∑ z ∈ setNeighbor G T, x z - ∑ z ∈ setNeighbor G S, x z := by
      simp_rw [w, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsplit, ← Finset.sum_mul, hwsum]
  have hsum2 :
      ∑ u : V, ∑ v : V, (if v ∈ S then w u * (x u * x v) else 0) =
        (∑ u ∈ S, x u) * (∑ z ∈ setNeighbor G T, x z - ∑ z ∈ setNeighbor G S, x z) := by
    rw [Finset.sum_comm]
    have hcomm :
        ∑ v : V, ∑ u : V, (if v ∈ S then w u * (x u * x v) else 0) =
          ∑ v : V, ∑ u : V, (if v ∈ S then w u * (x v * x u) else 0) := by
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      ring_nf
    rw [hcomm]
    have hsplit :
        ∑ v : V, ∑ u : V, (if v ∈ S then w u * (x v * x u) else 0) =
          ∑ v ∈ S, x v * ∑ u : V, w u * x u := by
      have hinner : ∀ v : V,
          ∑ u : V, (if v ∈ S then w u * (x v * x u) else 0) =
            if v ∈ S then x v * ∑ u : V, w u * x u else 0 := fun v ↦ by
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
        · simp [hv]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
    have hwsum : ∑ u : V, w u * x u =
        ∑ z ∈ setNeighbor G T, x z - ∑ z ∈ setNeighbor G S, x z := by
      simp_rw [w, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsplit, ← Finset.sum_mul, hwsum]
  rw [hsum1, hsum2]
  ring

/-- **Proposition 2.5 (`\label{PROP:p1}`)**: for independent sets `S` and `T` with uniform
neighborhoods and no edges between `S` and `T`, switching `S → T` or `T → S` does not decrease the
adjacency spectral radius. -/
theorem setSwitch_adjSpectralRadius_ge_or {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    (hSind : G.IsIndepSet (S : Set V)) (hTind : G.IsIndepSet (T : Set V))
    (hSu : ∀ u ∈ S, G.neighborFinset u = setNeighbor G S)
    (hTv : ∀ v ∈ T, G.neighborFinset v = setNeighbor G T)
    (hSTno : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    G.adjSpectralRadius ≤ (setSwitch G S T).adjSpectralRadius ∨
      G.adjSpectralRadius ≤ (setSwitch G T S).adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · left
    rw [adjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty]
  · obtain ⟨x, hx_nn, hxx, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hx_ne : x ≠ 0 := by
      intro hzero
      subst hzero
      simp at hxx
    have hray_switch :
        ∀ {U W : Finset V}, G.IsIndepSet (U : Set V) →
          (∀ u ∈ U, G.neighborFinset u = setNeighbor G U) →
          (∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w) →
          ∑ z ∈ setNeighbor G U, x z ≤ ∑ z ∈ setNeighbor G W, x z →
          G.adjSpectralRadius ≤ (setSwitch G U W).adjSpectralRadius := by
      intro U W hUind hUu hUWno hsum
      have hquad := dotProduct_adjMatrix_setSwitch_sub_mulVec hUind hUu hUWno x
      have hnonneg :
          0 ≤ x ⬝ᵥ (((setSwitch G U W).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
        rw [hquad]
        exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ hx_nn u))
          (sub_nonneg.mpr hsum)
      rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul,
        sub_nonneg] at hnonneg
      exact SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne hnonneg
    rcases le_total (∑ z ∈ setNeighbor G S, x z) (∑ z ∈ setNeighbor G T, x z) with hle | hge
    · exact Or.inl (hray_switch hSind hSu hSTno hle)
    · exact Or.inr (hray_switch hTind hTv (fun v hv u hu hadj ↦ hSTno u hu v hv hadj.symm) hge)

/-- `setSwitch G S T` preserves `K_{k+1}`-freeness when `T` is a nonempty independent set whose
vertices all share the neighborhood `setNeighbor G T`. -/
theorem cliqueFree_setSwitch_of_uniform_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S T : Finset V}
    (hcf : G.CliqueFree (k + 1)) (hTne : T.Nonempty) (hTind : G.IsIndepSet (T : Set V))
    (hTv : ∀ v ∈ T, G.neighborFinset v = setNeighbor G T) :
    (setSwitch G S T).CliqueFree (k + 1) := by
  intro t ht
  by_cases hdisj : ∃ u₀ ∈ t, u₀ ∈ S
  · obtain ⟨u₀, hu₀t, hu₀S⟩ := hdisj
    have hnotS : ∀ z ∈ t.erase u₀, z ∉ S := by
      intro z hz hzS
      have hzt : z ∈ t := Finset.mem_of_mem_erase hz
      have hzne : u₀ ≠ z := (Finset.ne_of_mem_erase hz).symm
      have hadj := ht.1 hu₀t hzt hzne
      simp [setSwitch_adj, hu₀S, hzS] at hadj
    obtain ⟨w, hwT⟩ := hTne
    have hw_not_erase : w ∉ t.erase u₀ := by
      intro hw_mem
      have hwt : w ∈ t := Finset.mem_of_mem_erase hw_mem
      have hwne : u₀ ≠ w := (Finset.ne_of_mem_erase hw_mem).symm
      have hwS : w ∉ S := hnotS w hw_mem
      have hadj := ht.1 hu₀t hwt hwne
      simp only [setSwitch_adj, hu₀S, hwS, and_false, ↓reduceIte] at hadj
      obtain ⟨v, hvT, hvw⟩ := hadj
      by_cases hvw_eq : v = w
      · subst hvw_eq
        exact G.loopless.irrefl v hvw
      · exact hTind hvT hwT hvw_eq hvw
    let t' : Finset V := insert w (t.erase u₀)
    refine hcf t' ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · have hy' : y ∈ t.erase u₀ := (Finset.mem_insert.mp hy).resolve_left hxy.symm
        have hyt : y ∈ t := Finset.mem_of_mem_erase hy'
        have hyne : u₀ ≠ y := (Finset.ne_of_mem_erase hy').symm
        have hyS : y ∉ S := hnotS y hy'
        have hadj := ht.1 hu₀t hyt hyne
        simp only [setSwitch_adj, hu₀S, hyS, and_false, ↓reduceIte] at hadj
        have hyN : y ∈ setNeighbor G T := mem_setNeighbor.mpr hadj
        rw [← hTv x hwT, mem_neighborFinset] at hyN
        exact hyN
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · have hxt : x ∈ t := Finset.mem_of_mem_erase hx'
          have hxne : u₀ ≠ x := (Finset.ne_of_mem_erase hx').symm
          have hxS : x ∉ S := hnotS x hx'
          have hadj := ht.1 hu₀t hxt hxne
          simp only [setSwitch_adj, hu₀S, hxS, and_false, ↓reduceIte] at hadj
          have hxN : x ∈ setNeighbor G T := mem_setNeighbor.mpr hadj
          rw [← hTv y hwT, mem_neighborFinset] at hxN
          exact hxN.symm
        · have hxS : x ∉ S := hnotS x hx'
          have hyS : y ∉ S := hnotS y hy'
          have hadj := ht.1 (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
          simpa [setSwitch_adj, hxS, hyS] using hadj
    · rw [Finset.card_insert_of_notMem hw_not_erase, Finset.card_erase_of_mem hu₀t, ht.card_eq]
      omega
  · push Not at hdisj
    refine hcf t ⟨?_, ht.card_eq⟩
    intro x hx y hy hxy
    have hadj := ht.1 hx hy hxy
    simpa [setSwitch_adj, hdisj x hx, hdisj y hy] using hadj

/-- Quadratic-form identity for simultaneous switching of `S` to `{v₁}` when `N_G(v₁) ∩ S = ∅`. -/
theorem dotProduct_adjMatrix_setSwitch_singleton_sub_mulVec {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v₁ : V}
    (hno : ∀ u ∈ S, ¬ G.Adj v₁ u) (x : V → ℝ) :
    x ⬝ᵥ (((setSwitch G S {v₁}).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * (∑ u ∈ S, x u *
        (∑ z ∈ G.neighborFinset v₁, x z - ∑ z ∈ G.neighborFinset u, x z)) +
        ∑ u ∈ S, x u * ∑ z ∈ G.neighborFinset u ∩ S, x z := by
  rw [SimpleGraph.dotProduct_adjMatrix_sub_mulVec G (setSwitch G S {v₁}) x x]
  have hpoint : ∀ u v : V,
      ((if (setSwitch G S {v₁}).Adj u v then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) *
        (x u * x v) =
      (if u ∈ S then
        ((if G.Adj v₁ v then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) * (x u * x v)
      else 0) +
      (if v ∈ S then
        ((if G.Adj v₁ u then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) * (x u * x v)
      else 0) +
      (if u ∈ S ∧ v ∈ S then (if G.Adj u v then (1 : ℝ) else 0) * (x u * x v) else 0) := by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have h1 : ¬ (setSwitch G S {v₁}).Adj u v := by simp [setSwitch_adj, hu, hv]
      have hnu : ¬ G.Adj v₁ u := hno u hu
      have hnv : ¬ G.Adj v₁ v := hno v hv
      simp only [hu, hv, and_self, h1, hnu, hnv, ↓reduceIte]
      ring
    · have h1 : (setSwitch G S {v₁}).Adj u v ↔ G.Adj v₁ v := by
        simp [setSwitch_adj, hu, hv]
      by_cases hv1v : G.Adj v₁ v <;> by_cases huv : G.Adj u v <;>
        simp only [hu, hv, and_false, ↓reduceIte, h1, hv1v, huv, add_zero]
    · have h1 : (setSwitch G S {v₁}).Adj u v ↔ G.Adj v₁ u := by
        simp [setSwitch_adj, hu, hv]
      by_cases hv1u : G.Adj v₁ u <;> by_cases huv : G.Adj u v <;>
        simp only [hu, hv, false_and, ↓reduceIte, h1, hv1u, huv, zero_add, add_zero]
    · have h1 : (setSwitch G S {v₁}).Adj u v ↔ G.Adj u v := by
        simp [setSwitch_adj, hu, hv]
      by_cases huv : G.Adj u v <;>
        simp only [hu, hv, false_and, ↓reduceIte, h1, huv, sub_self, zero_mul, add_zero]
  simp_rw [hpoint, Finset.sum_add_distrib]
  have hsum1 :
      ∑ u : V, ∑ v : V, (if u ∈ S then
          ((if G.Adj v₁ v then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) *
            (x u * x v) else 0) =
        ∑ u ∈ S, x u * (∑ z ∈ G.neighborFinset v₁, x z - ∑ z ∈ G.neighborFinset u, x z) := by
    have houter : ∀ u : V,
        ∑ v : V, (if u ∈ S then
            ((if G.Adj v₁ v then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) *
              (x u * x v) else 0) =
          if u ∈ S then
            x u * (∑ z ∈ G.neighborFinset v₁, x z - ∑ z ∈ G.neighborFinset u, x z)
          else 0 := fun u ↦ by
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte]
        have hterm : ∀ v : V,
            ((if G.Adj v₁ v then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) *
                (x u * x v) =
              x u * ((if G.Adj v₁ v then x v else 0) - (if G.Adj u v then x v else 0)) := by
          intro v; split_ifs <;> ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← mem_neighborFinset,
          Finset.sum_ite_mem, Finset.univ_inter]
      · simp [hu]
    simp_rw [houter, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum2 :
      ∑ u : V, ∑ v : V, (if v ∈ S then
          ((if G.Adj v₁ u then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) *
            (x u * x v) else 0) =
        ∑ v ∈ S, x v * (∑ z ∈ G.neighborFinset v₁, x z - ∑ z ∈ G.neighborFinset v, x z) := by
    rw [Finset.sum_comm]
    have hcomm :
        ∑ v : V, ∑ u : V, (if v ∈ S then
            ((if G.Adj v₁ u then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) *
              (x u * x v) else 0) =
          ∑ v : V, ∑ u : V, (if v ∈ S then
            ((if G.Adj v₁ u then (1 : ℝ) else 0) - (if G.Adj v u then 1 else 0)) *
              (x v * x u) else 0) := by
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [G.adj_comm u v, mul_comm (x u) (x v)]
    rw [hcomm]
    have houter : ∀ v : V,
        ∑ u : V, (if v ∈ S then
            ((if G.Adj v₁ u then (1 : ℝ) else 0) - (if G.Adj v u then 1 else 0)) *
              (x v * x u) else 0) =
          if v ∈ S then
            x v * (∑ z ∈ G.neighborFinset v₁, x z - ∑ z ∈ G.neighborFinset v, x z)
          else 0 := fun v ↦ by
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]
        have hterm : ∀ u : V,
            ((if G.Adj v₁ u then (1 : ℝ) else 0) - (if G.Adj v u then 1 else 0)) *
                (x v * x u) =
              x v * ((if G.Adj v₁ u then x u else 0) - (if G.Adj v u then x u else 0)) := by
          intro u; split_ifs <;> ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← mem_neighborFinset,
          Finset.sum_ite_mem, Finset.univ_inter]
      · simp [hv]
    simp_rw [houter, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum3 :
      ∑ u : V, ∑ v : V, (if u ∈ S ∧ v ∈ S then
          (if G.Adj u v then (1 : ℝ) else 0) * (x u * x v) else 0) =
        ∑ u ∈ S, x u * ∑ z ∈ G.neighborFinset u ∩ S, x z := by
    have houter : ∀ u : V,
        ∑ v : V, (if u ∈ S ∧ v ∈ S then
            (if G.Adj u v then (1 : ℝ) else 0) * (x u * x v) else 0) =
          if u ∈ S then x u * ∑ z ∈ G.neighborFinset u ∩ S, x z else 0 := fun u ↦ by
      by_cases hu : u ∈ S
      · simp only [hu, true_and, ↓reduceIte]
        have hterm : ∀ v : V,
            (if v ∈ S then (if G.Adj u v then (1 : ℝ) else 0) * (x u * x v) else 0) =
              x u * (if v ∈ G.neighborFinset u ∩ S then x v else 0) := by
          intro v
          simp only [Finset.mem_inter, mem_neighborFinset]
          by_cases hv : v ∈ S <;> by_cases huv : G.Adj u v <;> simp [hv, huv]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      · simp [hu]
    simp_rw [houter, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum1, hsum2, hsum3]
  ring

/-- Nonnegativity of the quadratic form when switching `S` simultaneously to `{v₁}`. -/
theorem dotProduct_adjMatrix_setSwitch_singleton_sub_mulVec_nonneg {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v₁ : V}
    {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hno : ∀ u ∈ S, ¬ G.Adj v₁ u)
    (hle : ∀ u ∈ S, ∑ z ∈ G.neighborFinset u, x z ≤ ∑ z ∈ G.neighborFinset v₁, x z) :
    0 ≤ x ⬝ᵥ (((setSwitch G S {v₁}).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
  rw [dotProduct_adjMatrix_setSwitch_singleton_sub_mulVec hno x]
  refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u hu ↦ ?_))
    (Finset.sum_nonneg fun u _ ↦ ?_)
  · exact mul_nonneg (hx_nn u) (sub_nonneg.mpr (hle u hu))
  · exact mul_nonneg (hx_nn u) (Finset.sum_nonneg fun z _ ↦ hx_nn z)

/-- Simultaneous subset switching to `{v₁}` does not decrease the adjacency spectral radius when
`v₁` has no neighbors in `S` and `∑_{z ∈ N(u)} x_z ≤ ∑_{z ∈ N(v₁)} x_z` for all `u ∈ S`. -/
theorem dotProduct_adjMatrix_setSwitch_subset_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v₁ : V}
    {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hno : ∀ u ∈ S, ¬ G.Adj v₁ u)
    (hle : ∀ u ∈ S, ∑ z ∈ G.neighborFinset u, x z ≤ ∑ z ∈ G.neighborFinset v₁, x z) :
    G.adjSpectralRadius ≤ (setSwitch G S {v₁}).adjSpectralRadius := by
  have hnonneg := dotProduct_adjMatrix_setSwitch_singleton_sub_mulVec_nonneg hx_nn hno hle
  rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at hnonneg
  exact SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne hnonneg

end SetSwitching

end Papers.arxiv_2302_04695
