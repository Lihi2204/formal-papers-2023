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

public import Papers.arxiv_2309_13800.Prelims
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Complexity Bound, Tightness Graph, and Benchmark Family `G_n`

This module formalizes the complexity upper bound, tightness construction, and first benchmark
graph family `G_n` from Section 7 (`sect:complexity`) of Marin, Kutsia, Pau, and Rukhaia,
*Enumerating All Maximal Clique-Partitions of an Undirected Graph* (`arXiv:2309.13800`, EPTCS 389,
2023):

1. Upper bound on maximal clique-partitions (`theorem1_card_maximalCliquePartitions_le_prod`):
   at most `∏ v, cliqueMult clq v`, proved via injection into leaf configurations of `\mathbb{T}^S`.
2. Tightness family `truthGraph n` (`2 ^ n` maximal clique-partitions attaining the bound).
3. Benchmark family `G_n` (`gnGraph n`, `2 ^ n - n` maximal clique-partitions for `n ≥ 2`), together
   with the tabulated values for `G_4, G_5, G_6, G_7, G_8, G_{10}, G_{20}, G_{25}`.

## Main declarations

- `theorem1_card_maximalCliquePartitions_le_prod`
- `truthGraph`, `truthClq`, `isMaximalCliqueEnum_truthGraph`, `prod_cliqueMult_truthClq_eq`,
  `truthPart`, `truthEquiv`, `card_maximalCliquePartitions_truthGraph_eq`,
  `card_maximalCliquePartitions_truthGraph_eq_bound`
- `gnGraph`, `gnClq`, `isMaximalCliqueEnum_gnGraph`, `prod_cliqueMult_gnClq_eq`,
  `card_shared_gnGraph`, `gnPart`, `gnEquiv`, `card_maximalCliquePartitions_gnGraph_all`,
  `card_maximalCliquePartitions_gnGraph`, `gnGraph_table_values`

## Source correspondence

- `FROM_Marin.tex`, Section 7 (`sect:complexity`, L617–708: Theorem 1, tightness remark, and
  benchmark family `G_n`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2309_13800

section ComplexityBound

/-- Upper bound on the number of maximal clique-partitions of a finite graph: at most the product
of maximal-clique multiplicities `∏ v, cliqueMult clq v`. -/
theorem theorem1_card_maximalCliquePartitions_le_prod {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) :
    Nat.card { P : Finset (Finset V) // IsMaximalCliquePartition G P } ≤
      ∏ v : V, cliqueMult clq v := by
  classical
  obtain ⟨S, hS⟩ := exists_isSharedVertList clq
  let f : { P : Finset (Finset V) // IsMaximalCliquePartition G P } →
      { cfg : Fin m → Finset V // IsLeafSearchTree clq S cfg } := fun P ↦
    let h := corollary1_exists_leaf_repr_of_isMaximalCliquePartition hclq hS P.2
    ⟨h.choose, h.choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro P₁ P₂ hEq
    have hval : (f P₁).1 = (f P₂).1 := congrArg Subtype.val hEq
    have h₁ :=
      (corollary1_exists_leaf_repr_of_isMaximalCliquePartition hclq hS P₁.2).choose_spec.2
    have h₂ :=
      (corollary1_exists_leaf_repr_of_isMaximalCliquePartition hclq hS P₂.2).choose_spec.2
    exact Subtype.ext (h₁.symm.trans ((congrArg cfgRepr hval).trans h₂))
  calc
    Nat.card { P : Finset (Finset V) // IsMaximalCliquePartition G P }
        ≤ Nat.card { cfg : Fin m → Finset V // IsLeafSearchTree clq S cfg } :=
          Nat.card_le_card_of_injective f hf_inj
    _ = ∏ v : V, cliqueMult clq v := card_leafSearchTree_eq_prod hclq hS

end ComplexityBound

section TightnessTruthGraph

/-- Graph on `Fin n ⊕ Bool` with two maximal cliques sharing the `n` core vertices `inl i`, where
`inr true` and `inr false` are the unique non-adjacent pair of distinct vertices. -/
def truthGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Bool) where
  Adj u v := u ≠ v ∧ ¬ ((u = .inr true ∧ v = .inr false) ∨ (u = .inr false ∧ v = .inr true))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (by
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `truthGraph` adjacency. -/
lemma truthGraph_adj_def {n : ℕ} (u v : Fin n ⊕ Bool) :
    (truthGraph n).Adj u v =
      (u ≠ v ∧ ¬ ((u = .inr true ∧ v = .inr false) ∨ (u = .inr false ∧ v = .inr true))) := rfl

/-- Adjacency characterization for `truthGraph`. -/
@[simp, grind =]
theorem truthGraph_adj_iff {n : ℕ} {u v : Fin n ⊕ Bool} :
    (truthGraph n).Adj u v ↔
      u ≠ v ∧ ¬ ((u = .inr true ∧ v = .inr false) ∨ (u = .inr false ∧ v = .inr true)) :=
  Iff.rfl

instance (n : ℕ) : DecidableRel (truthGraph n).Adj := fun _ _ ↦
  decidable_of_iff' _ truthGraph_adj_iff

/-- The two maximal cliques of `truthGraph n`: core `{inl i}` together with `inr true` or
`inr false`. -/
def truthClq (n : ℕ) : Fin 2 → Finset (Fin n ⊕ Bool)
  | 0 => insert (.inr true) (Finset.univ.image Sum.inl)
  | 1 => insert (.inr false) (Finset.univ.image Sum.inl)

/-- First maximal clique of `truthGraph n` (containing `inr true`). -/
@[simp]
theorem truthClq_zero (n : ℕ) :
    truthClq n 0 = insert (.inr true) (Finset.univ.image Sum.inl) := rfl

/-- Second maximal clique of `truthGraph n` (containing `inr false`). -/
@[simp]
theorem truthClq_one (n : ℕ) :
    truthClq n 1 = insert (.inr false) (Finset.univ.image Sum.inl) := rfl

/-- Membership characterization for `truthClq n 0`. -/
theorem mem_truthClq_zero {n : ℕ} {v : Fin n ⊕ Bool} :
    v ∈ truthClq n 0 ↔ v ≠ .inr false := by
  rcases v with i | b
  · simp [truthClq]
  · cases b <;> simp [truthClq]

/-- Membership characterization for `truthClq n 1`. -/
theorem mem_truthClq_one {n : ℕ} {v : Fin n ⊕ Bool} :
    v ∈ truthClq n 1 ↔ v ≠ .inr true := by
  rcases v with i | b
  · simp [truthClq]
  · cases b <;> simp [truthClq]

private lemma fin2_eq (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨k, hk⟩
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
  omega

private theorem isClique_truthClq {n : ℕ} (k : Fin 2) :
    (truthGraph n).IsClique (truthClq n k : Set (Fin n ⊕ Bool)) := by
  intro u hu v hv huv
  rw [truthGraph_adj_iff]
  refine ⟨huv, ?_⟩
  rcases fin2_eq k with rfl | rfl
  · rw [Finset.mem_coe, mem_truthClq_zero] at hu hv
    rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction
  · rw [Finset.mem_coe, mem_truthClq_one] at hu hv
    rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction

/-- `truthClq n` is a duplicate-free enumeration of all maximal cliques of `truthGraph n`. -/
theorem isMaximalCliqueEnum_truthGraph (n : ℕ) :
    IsMaximalCliqueEnum (truthGraph n) (truthClq n) := by
  rw [isMaximalCliqueEnum_iff]
  refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
  · rcases fin2_eq i with rfl | rfl <;>
      rcases fin2_eq j with rfl | rfl <;> try rfl
    · have hmem : Sum.inr true ∈ truthClq n 1 := by
        rw [← hij]; exact mem_truthClq_zero.mpr (by simp)
      simp at hmem
    · have hmem : Sum.inr false ∈ truthClq n 0 := by
        rw [← hij]; exact mem_truthClq_one.mpr (by simp)
      simp at hmem
  · constructor
    · rintro ⟨i, rfl⟩
      rw [isMaximalClique_iff_forall_notMem]
      refine ⟨?_, isClique_truthClq i, fun x hx ↦ ?_⟩
      · rcases fin2_eq i with rfl | rfl
        · exact ⟨.inr true, by simp⟩
        · exact ⟨.inr false, by simp⟩
      · rcases fin2_eq i with rfl | rfl
        · have hx' : x = .inr false := by
            by_contra hne; exact hx (mem_truthClq_zero.mpr hne)
          subst hx'
          exact ⟨.inr true, by simp, by simp⟩
        · have hx' : x = .inr true := by
            by_contra hne; exact hx (mem_truthClq_one.mpr hne)
          subst hx'
          exact ⟨.inr false, by simp, by simp⟩
    · intro hC
      rw [isMaximalClique_iff] at hC
      by_cases hf : Sum.inr false ∈ C
      · have ht : Sum.inr true ∉ C := fun ht ↦
          (hC.2.prop ht hf (by simp)).2 (Or.inl ⟨rfl, rfl⟩)
        have hsub : C ⊆ truthClq n 1 := fun x hx ↦
          mem_truthClq_one.mpr fun h ↦ ht (h ▸ hx)
        have heq : (C : Set (Fin n ⊕ Bool)) = (truthClq n 1 : Set (Fin n ⊕ Bool)) :=
          Set.Subset.antisymm hsub (fun x hx ↦
            hC.2.eq_of_le (isClique_truthClq 1) hsub ▸ hx)
        exact ⟨1, (Finset.coe_inj.mp heq).symm⟩
      · have hsub : C ⊆ truthClq n 0 := fun x hx ↦
          mem_truthClq_zero.mpr fun h ↦ hf (h ▸ hx)
        have heq : (C : Set (Fin n ⊕ Bool)) = (truthClq n 0 : Set (Fin n ⊕ Bool)) :=
          Set.Subset.antisymm hsub (fun x hx ↦
            hC.2.eq_of_le (isClique_truthClq 0) hsub ▸ hx)
        exact ⟨0, (Finset.coe_inj.mp heq).symm⟩

/-- Every shared core vertex `inl i` of `truthGraph n` lies in `2` maximal cliques. -/
theorem cliqueMult_truthClq_inl (n : ℕ) (i : Fin n) :
    cliqueMult (truthClq n) (.inl i) = 2 := by
  rw [cliqueMult_def]
  have h : cliquesOfVertex (truthClq n) (.inl i) = Finset.univ := by
    ext k
    rcases fin2_eq k with rfl | rfl <;> simp [mem_cliquesOfVertex_iff, truthClq]
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- Each endpoint vertex `inr b` of `truthGraph n` lies in a unique maximal clique. -/
theorem cliqueMult_truthClq_inr (n : ℕ) (b : Bool) :
    cliqueMult (truthClq n) (.inr b) = 1 := by
  rw [cliqueMult_def]
  cases b
  · have h : cliquesOfVertex (truthClq n) (.inr false) = {1} := by
      ext k; rcases fin2_eq k with rfl | rfl <;> simp [mem_cliquesOfVertex_iff]
    rw [h, Finset.card_singleton]
  · have h : cliquesOfVertex (truthClq n) (.inr true) = {0} := by
      ext k; rcases fin2_eq k with rfl | rfl <;> simp [mem_cliquesOfVertex_iff]
    rw [h, Finset.card_singleton]

/-- The clique-multiplicity product upper bound on `truthGraph n` equals `2 ^ n`. -/
theorem prod_cliqueMult_truthClq_eq (n : ℕ) :
    (∏ v : Fin n ⊕ Bool, cliqueMult (truthClq n) v) = 2 ^ n := by
  rw [Fintype.prod_sum_type]
  simp [cliqueMult_truthClq_inl, cliqueMult_truthClq_inr]

/-- Maximal clique-partition of `truthGraph n` associated with a truth assignment
`f : Fin n → Bool`. -/
def truthPart (n : ℕ) (f : Fin n → Bool) : Finset (Finset (Fin n ⊕ Bool)) :=
  { insert (.inr true) ((Finset.univ.filter fun i ↦ f i = true).image Sum.inl),
    insert (.inr false) ((Finset.univ.filter fun i ↦ f i = false).image Sum.inl) }

/-- Definitional expansion of `truthPart`. -/
lemma truthPart_def (n : ℕ) (f : Fin n → Bool) :
    truthPart n f =
      { insert (.inr true) ((Finset.univ.filter fun i ↦ f i = true).image Sum.inl),
        insert (.inr false) ((Finset.univ.filter fun i ↦ f i = false).image Sum.inl) } := rfl

/-- For every assignment `f : Fin n → Bool`, `truthPart n f` is a maximal clique-partition of
`truthGraph n`. -/
theorem isMaximalCliquePartition_truthPart (n : ℕ) (f : Fin n → Bool) :
    IsMaximalCliquePartition (truthGraph n) (truthPart n f) := by
  let A : Finset (Fin n ⊕ Bool) :=
    insert (.inr true) ((Finset.univ.filter fun i ↦ f i = true).image Sum.inl)
  let B : Finset (Fin n ⊕ Bool) :=
    insert (.inr false) ((Finset.univ.filter fun i ↦ f i = false).image Sum.inl)
  change IsMaximalCliquePartition (truthGraph n) {A, B}
  have hA_sub : A ⊆ truthClq n 0 := by
    intro x hx
    simp only [A, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, _, rfl⟩ <;> simp
  have hB_sub : B ⊆ truthClq n 1 := by
    intro x hx
    simp only [B, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, _, rfl⟩ <;> simp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hxA
    simp only [B, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hxB
    rcases hxA with rfl | ⟨i, hi, rfl⟩
    · simp at hxB
    · rcases hxB with h | ⟨j, hj, hEq⟩
      · simp at h
      · have hij := Sum.inl.inj hEq
        subst hij
        rw [hi] at hj
        simp at hj
  have hncl : ¬ (truthGraph n).IsClique ((A : Set (Fin n ⊕ Bool)) ∪ B) := by
    intro hcl
    have ht : Sum.inr true ∈ (A : Set (Fin n ⊕ Bool)) ∪ B := Or.inl (by simp [A])
    have hf : Sum.inr false ∈ (A : Set (Fin n ⊕ Bool)) ∪ B := Or.inr (by simp [B])
    exact (hcl ht hf (by simp)).2 (Or.inl ⟨rfl, rfl⟩)
  rw [isMaximalCliquePartition_iff, isCliquePartition_iff, isCliqueCover_iff, isCover_iff]
  refine ⟨⟨⟨⟨fun C hC ↦ ?_, fun v ↦ ?_⟩, fun C hC ↦ ?_⟩, ?_⟩, ?_⟩
  · simp only [mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨.inr true, by simp [A]⟩
    · exact ⟨.inr false, by simp [B]⟩
  · rcases v with i | b
    · cases hfi : f i
      · exact ⟨B, by simp, by simp [B, hfi]⟩
      · exact ⟨A, by simp, by simp [A, hfi]⟩
    · cases b
      · exact ⟨B, by simp, by simp [B]⟩
      · exact ⟨A, by simp, by simp [A]⟩
  · simp only [mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact (isClique_truthClq 0).subset (Finset.coe_subset.mpr hA_sub)
    · exact (isClique_truthClq 1).subset (Finset.coe_subset.mpr hB_sub)
  · intro C₁ hC₁ C₂ hC₂ hne
    simp only [mem_coe, mem_insert, mem_singleton] at hC₁ hC₂
    rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hne
  · intro C₁ hC₁ C₂ hC₂ hne
    simp only [mem_insert, mem_singleton] at hC₁ hC₂
    rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hncl
    · rw [Set.union_comm]; exact hncl
    · exact absurd rfl hne

/-- Bijection between truth assignments `Fin n → Bool` and maximal clique-partitions of
`truthGraph n`. -/
noncomputable def truthEquiv (n : ℕ) :
    (Fin n → Bool) ≃
      { P : Finset (Finset (Fin n ⊕ Bool)) // IsMaximalCliquePartition (truthGraph n) P } where
  toFun f := ⟨truthPart n f, isMaximalCliquePartition_truthPart n f⟩
  invFun P := by
    classical
    exact fun i ↦ decide (Sum.inl i ∈ (P.2.1.existsUnique_mem (.inr true)).choose)
  left_inv f := by
    classical
    ext i
    have huniq := (isMaximalCliquePartition_truthPart n f).1.existsUnique_mem (.inr true)
    have hmemA :
        insert (.inr true) ((Finset.univ.filter fun j ↦ f j = true).image Sum.inl) ∈
            truthPart n f ∧
          Sum.inr true ∈
            insert (.inr true) ((Finset.univ.filter fun j ↦ f j = true).image Sum.inl) :=
      ⟨by simp [truthPart_def], by simp⟩
    have hEq : huniq.choose =
        insert (.inr true) ((Finset.univ.filter fun j ↦ f j = true).image Sum.inl) :=
      (huniq.choose_spec.2 _ hmemA).symm
    change decide (Sum.inl i ∈ huniq.choose) = f i
    rw [hEq]
    cases hfi : f i <;> simp [hfi]
  right_inv P := by
    classical
    apply Subtype.ext
    obtain ⟨P, hP⟩ := P
    have h1 := hP.1.existsUnique_mem (.inr true)
    have h2 := hP.1.existsUnique_mem (.inr false)
    let C₁ := h1.choose
    let C₂ := h2.choose
    have hC₁P : C₁ ∈ P := h1.choose_spec.1.1
    have htC₁ : Sum.inr true ∈ C₁ := h1.choose_spec.1.2
    have hC₂P : C₂ ∈ P := h2.choose_spec.1.1
    have hfC₂ : Sum.inr false ∈ C₂ := h2.choose_spec.1.2
    have hC₁neC₂ : C₁ ≠ C₂ := by
      intro hEq
      have hcl := hP.1.1.2 C₁ hC₁P
      have hfC₁ : Sum.inr false ∈ C₁ := hEq ▸ hfC₂
      exact (hcl htC₁ hfC₁ (by simp)).2 (Or.inl ⟨rfl, rfl⟩)
    have hf_not_C₁ : Sum.inr false ∉ C₁ := fun hf ↦
      (hP.1.1.2 C₁ hC₁P htC₁ hf (by simp)).2 (Or.inl ⟨rfl, rfl⟩)
    have ht_not_C₂ : Sum.inr true ∉ C₂ := fun ht ↦
      (hP.1.1.2 C₂ hC₂P ht hfC₂ (by simp)).2 (Or.inl ⟨rfl, rfl⟩)
    have hP_eq : P = {C₁, C₂} := by
      ext C
      simp only [mem_insert, mem_singleton]
      refine ⟨fun hCP ↦ ?_, fun hC ↦ by rcases hC with rfl | rfl <;> assumption⟩
      by_contra hne
      push Not at hne
      have hne1 : C ≠ C₁ := hne.1
      have hne2 : C ≠ C₂ := hne.2
      have ht_not_C : Sum.inr true ∉ C := fun ht ↦ hne1 (h1.choose_spec.2 C ⟨hCP, ht⟩)
      have hf_not_C : Sum.inr false ∉ C := fun hf ↦ hne2 (h2.choose_spec.2 C ⟨hCP, hf⟩)
      have hsub : (C : Set (Fin n ⊕ Bool)) ∪ C₁ ⊆ (truthClq n 0 : Set (Fin n ⊕ Bool)) := by
        intro x hx
        rcases hx with hxC | hxC₁
        · exact mem_truthClq_zero.mpr fun h ↦ hf_not_C (h ▸ hxC)
        · exact mem_truthClq_zero.mpr fun h ↦ hf_not_C₁ (h ▸ hxC₁)
      exact hP.2 C hCP C₁ hC₁P hne1 ((isClique_truthClq 0).subset hsub)
    let f : Fin n → Bool := fun i ↦ decide (Sum.inl i ∈ C₁)
    have hC₁_eq : C₁ =
        insert (.inr true) ((Finset.univ.filter fun i ↦ f i = true).image Sum.inl) := by
      ext x
      rcases x with i | b
      · simp [f]
      · cases b
        · simp [hf_not_C₁]
        · simp [htC₁]
    have hC₂_eq : C₂ =
        insert (.inr false) ((Finset.univ.filter fun i ↦ f i = false).image Sum.inl) := by
      ext x
      rcases x with i | b
      · simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and, f]
        constructor
        · intro hxC₂
          refine Or.inr ⟨i, ?_, rfl⟩
          rw [decide_eq_false_iff_not]
          intro hxC₁
          exact Finset.disjoint_left.mp (hP.1.2 hC₁P hC₂P hC₁neC₂) hxC₁ hxC₂
        · rintro (h | ⟨j, hj, hEq⟩)
          · simp at h
          · have hij := Sum.inl.inj hEq
            subst hij
            rw [decide_eq_false_iff_not] at hj
            obtain ⟨C, hCP, hjC⟩ := hP.1.1.1.2 (.inl j)
            rw [hP_eq] at hCP
            simp only [mem_insert, mem_singleton] at hCP
            rcases hCP with rfl | rfl
            · exact absurd hjC hj
            · exact hjC
      · cases b
        · simp [hfC₂]
        · simp [ht_not_C₂]
    change truthPart n f = P
    rw [truthPart_def, hP_eq, hC₁_eq, hC₂_eq]

@[simp]
theorem truthEquiv_apply (n : ℕ) (f : Fin n → Bool) :
    (truthEquiv n f).1 = truthPart n f := rfl

/-- `truthGraph n` has exactly `2 ^ n` maximal clique-partitions, attaining the
clique-multiplicity product upper bound for every `n : ℕ`. -/
theorem card_maximalCliquePartitions_truthGraph_eq (n : ℕ) :
    Nat.card { P : Finset (Finset (Fin n ⊕ Bool)) // IsMaximalCliquePartition (truthGraph n) P } =
      2 ^ n := by
  rw [← Nat.card_congr (truthEquiv n), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- The number of maximal clique-partitions of `truthGraph n` equals its clique-multiplicity
product bound. -/
theorem card_maximalCliquePartitions_truthGraph_eq_bound (n : ℕ) :
    Nat.card { P : Finset (Finset (Fin n ⊕ Bool)) // IsMaximalCliquePartition (truthGraph n) P } =
      ∏ v : Fin n ⊕ Bool, cliqueMult (truthClq n) v := by
  rw [card_maximalCliquePartitions_truthGraph_eq, prod_cliqueMult_truthClq_eq]

end TightnessTruthGraph

section FamilyGn

/-- Graph `G_n` on `Fin n ⊕ Fin n`: `inl i` form a complete graph `K_n` and each `inr i` is a
pendant vertex adjacent only to `inl i`. -/
def gnGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [eq_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-- Definitional expansion of `gnGraph` adjacency. -/
lemma gnGraph_adj_def {n : ℕ} (u v : Fin n ⊕ Fin n) :
    (gnGraph n).Adj u v =
      (match u, v with
        | .inl i, .inl j => i ≠ j
        | .inl i, .inr j => i = j
        | .inr i, .inl j => i = j
        | .inr _, .inr _ => False) := rfl

/-- Adjacency characterization for `gnGraph`. -/
@[simp, grind =]
theorem gnGraph_adj_iff {n : ℕ} {u v : Fin n ⊕ Fin n} :
    (gnGraph n).Adj u v ↔
      (match u, v with
        | .inl i, .inl j => i ≠ j
        | .inl i, .inr j => i = j
        | .inr i, .inl j => i = j
        | .inr _, .inr _ => False) := Iff.rfl

instance (n : ℕ) : DecidableRel (gnGraph n).Adj := fun u v ↦ by
  rw [gnGraph_adj_iff]
  cases u <;> cases v <;> infer_instance

/-- The `n + 1` maximal cliques of `G_n` (`n ≥ 2`): `n` pendant edges `{inl i, inr i}` at
`castSucc i` and the `K_n` core at `last n`. -/
def gnClq (n : ℕ) : Fin (n + 1) → Finset (Fin n ⊕ Fin n) :=
  Fin.lastCases (Finset.univ.image Sum.inl) fun i ↦ {Sum.inl i, Sum.inr i}

/-- Core clique `gnClq n (last n)` consisting of all `inl i` vertices. -/
@[simp]
theorem gnClq_last (n : ℕ) :
    gnClq n (Fin.last n) = Finset.univ.image Sum.inl := by
  simp [gnClq]

/-- Pendant edge clique `gnClq n (castSucc i) = {inl i, inr i}`. -/
@[simp]
theorem gnClq_castSucc (n : ℕ) (i : Fin n) :
    gnClq n (Fin.castSucc i) = {Sum.inl i, Sum.inr i} := by
  simp [gnClq]

private theorem isClique_gnClq {n : ℕ} (k : Fin (n + 1)) :
    (gnGraph n).IsClique (gnClq n k : Set (Fin n ⊕ Fin n)) := by
  refine Fin.lastCases ?_ ?_ k
  · intro u hu v hv huv
    simp only [Finset.mem_coe, gnClq_last, mem_image, mem_univ, true_and] at hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    exact fun h ↦ huv (congrArg Sum.inl h)
  · intro i u hu v hv huv
    simp only [Finset.mem_coe, gnClq_castSucc, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

/-- `gnClq n` is a duplicate-free enumeration of all maximal cliques of `gnGraph n` for
`n ≥ 2`. -/
theorem isMaximalCliqueEnum_gnGraph {n : ℕ} (hn : 2 ≤ n) :
    IsMaximalCliqueEnum (gnGraph n) (gnClq n) := by
  rw [isMaximalCliqueEnum_iff]
  refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
  · refine Fin.lastCases (fun j hij ↦ ?_) (fun i j hij ↦ ?_) i j hij
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j hij ↦ ?_) j hij
      have hmem : Sum.inr j ∈ gnClq n (Fin.last n) := hij ▸ by simp
      simp at hmem
    · refine Fin.lastCases (fun hij ↦ ?_) (fun j hij ↦ ?_) j hij
      · have hmem : Sum.inr i ∈ gnClq n (Fin.last n) := hij ▸ by simp
        simp at hmem
      · have hmem : Sum.inr i ∈ gnClq n (Fin.castSucc j) := hij ▸ by simp
        simp only [gnClq_castSucc, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          false_or] at hmem
        subst hmem; rfl
  · constructor
    · rintro ⟨k, rfl⟩
      rw [isMaximalClique_iff_forall_notMem]
      refine Fin.lastCases ?_ ?_ k
      · refine ⟨⟨Sum.inl ⟨0, by omega⟩, by simp⟩, isClique_gnClq (Fin.last n), fun x hx ↦ ?_⟩
        rcases x with i | i
        · simp at hx
        · by_cases h0 : i.1 = 0
          · exact ⟨.inl ⟨1, by omega⟩, by simp, by simp [Fin.ext_iff, h0]⟩
          · exact ⟨.inl ⟨0, by omega⟩, by simp, by simp [Fin.ext_iff, h0]⟩
      · intro i
        refine ⟨⟨Sum.inl i, by simp⟩, isClique_gnClq (Fin.castSucc i), fun x hx ↦ ?_⟩
        refine ⟨.inr i, by simp, ?_⟩
        rcases x with j | j
        · exact fun h ↦ hx (by simp only [gnGraph_adj_iff] at h; simp [h])
        · simp
    · intro hC
      rw [isMaximalClique_iff] at hC
      by_cases hex : ∃ i : Fin n, Sum.inr i ∈ C
      · obtain ⟨i, hiC⟩ := hex
        have hsub : C ⊆ gnClq n (Fin.castSucc i) := by
          intro x hx
          rcases x with j | j
          · have hij : j = i := by
              by_contra hne
              have hadj := hC.2.prop hx hiC (by simp)
              simp only [gnGraph_adj_iff] at hadj
              exact hne hadj
            simp [hij]
          · have hij : j = i := by
              by_contra hne
              have hadj := hC.2.prop hx hiC (by simp [hne])
              simp at hadj
            simp [hij]
        have heq : (C : Set (Fin n ⊕ Fin n)) = (gnClq n (Fin.castSucc i) : Set _) :=
          hC.2.eq_of_le (isClique_gnClq (Fin.castSucc i)) hsub
        exact ⟨Fin.castSucc i, (Finset.coe_inj.mp heq).symm⟩
      · have hsub : C ⊆ gnClq n (Fin.last n) := by
          intro x hx
          rcases x with i | i
          · simp
          · exact absurd ⟨i, hx⟩ hex
        have heq : (C : Set (Fin n ⊕ Fin n)) = (gnClq n (Fin.last n) : Set _) :=
          hC.2.eq_of_le (isClique_gnClq (Fin.last n)) hsub
        exact ⟨Fin.last n, (Finset.coe_inj.mp heq).symm⟩

/-- Every core vertex `inl i` of `gnGraph n` lies in `2` maximal cliques. -/
theorem cliqueMult_gnClq_inl (n : ℕ) (i : Fin n) :
    cliqueMult (gnClq n) (.inl i) = 2 := by
  rw [cliqueMult_def]
  have h : cliquesOfVertex (gnClq n) (.inl i) = {Fin.castSucc i, Fin.last n} := by
    ext k
    rw [mem_cliquesOfVertex_iff, mem_insert, mem_singleton]
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro j; simp [Fin.castSucc_inj, eq_comm]
  rw [h, Finset.card_pair (Fin.castSucc_ne_last i)]

/-- Every pendant vertex `inr i` of `gnGraph n` lies in a unique maximal clique. -/
theorem cliqueMult_gnClq_inr (n : ℕ) (i : Fin n) :
    cliqueMult (gnClq n) (.inr i) = 1 := by
  rw [cliqueMult_def]
  have h : cliquesOfVertex (gnClq n) (.inr i) = {Fin.castSucc i} := by
    ext k
    rw [mem_cliquesOfVertex_iff, mem_singleton]
    refine Fin.lastCases ?_ ?_ k
    · simp [(Fin.castSucc_ne_last i).symm]
    · intro j; simp [Fin.castSucc_inj, eq_comm]
  rw [h, Finset.card_singleton]

/-- The clique-multiplicity product upper bound on `gnGraph n` equals `2 ^ n`. -/
theorem prod_cliqueMult_gnClq_eq (n : ℕ) :
    (∏ v : Fin n ⊕ Fin n, cliqueMult (gnClq n) v) = 2 ^ n := by
  rw [Fintype.prod_sum_type]
  simp [cliqueMult_gnClq_inl, cliqueMult_gnClq_inr]

/-- `gnGraph n` has exactly `n` shared vertices (the `inl i` core). -/
theorem card_shared_gnGraph (n : ℕ) :
    (Finset.univ.filter fun v : Fin n ⊕ Fin n ↦ 1 < cliqueMult (gnClq n) v).card = n := by
  have hfilt : (Finset.univ.filter fun v : Fin n ⊕ Fin n ↦ 1 < cliqueMult (gnClq n) v) =
      Finset.univ.image Sum.inl := by
    ext v
    rcases v with i | i <;> simp [cliqueMult_gnClq_inl, cliqueMult_gnClq_inr]
  rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin]

/-- Maximal clique-partition of `gnGraph n` indexed by `S : Finset (Fin n)` with `S.card ≠ 1`. -/
def gnPart (n : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n ⊕ Fin n)) :=
  (if S.Nonempty then {S.image Sum.inl} else ∅) ∪
    (S.image fun i ↦ ({Sum.inr i} : Finset (Fin n ⊕ Fin n))) ∪
    ((Finset.univ \ S).image fun i ↦ ({Sum.inl i, Sum.inr i} : Finset (Fin n ⊕ Fin n)))

/-- Definitional expansion of `gnPart`. -/
lemma gnPart_def (n : ℕ) (S : Finset (Fin n)) :
    gnPart n S =
      (if S.Nonempty then {S.image Sum.inl} else ∅) ∪
        (S.image fun i ↦ ({Sum.inr i} : Finset (Fin n ⊕ Fin n))) ∪
        ((Finset.univ \ S).image fun i ↦ ({Sum.inl i, Sum.inr i} : Finset (Fin n ⊕ Fin n))) :=
  rfl

private theorem mem_gnPart_singleton_inr_iff {n : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    ({Sum.inr i} : Finset (Fin n ⊕ Fin n)) ∈ gnPart n S ↔ i ∈ S := by
  rw [gnPart_def]
  simp only [mem_union, mem_image, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ((h | ⟨j, hj, hEq⟩) | ⟨j, _, hEq⟩)
    · split_ifs at h with hne
      · simp only [mem_singleton] at h
        have hmem : Sum.inr i ∈ S.image (Sum.inl : Fin n → Fin n ⊕ Fin n) := h ▸ by simp
        simp at hmem
      · simp at h
    · have : Sum.inr i ∈ ({Sum.inr j} : Finset (Fin n ⊕ Fin n)) := hEq ▸ by simp
      simp only [mem_singleton, Sum.inr.injEq] at this
      exact this ▸ hj
    · have : Sum.inl j ∈ ({Sum.inr i} : Finset (Fin n ⊕ Fin n)) := hEq ▸ by simp
      simp at this
  · intro hi; exact Or.inl (Or.inr ⟨i, hi, rfl⟩)

private theorem gnPart_mem_elim {n : ℕ} {S : Finset (Fin n)} {C : Finset (Fin n ⊕ Fin n)}
    (hC : C ∈ gnPart n S) :
    (S.Nonempty ∧ C = S.image Sum.inl) ∨
      (∃ i ∈ S, C = {Sum.inr i}) ∨ (∃ i ∉ S, C = {Sum.inl i, Sum.inr i}) := by
  rw [gnPart_def] at hC
  simp only [mem_union, mem_image, mem_sdiff, mem_univ, true_and] at hC
  rcases hC with (h | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · split_ifs at h with hne
    · simp only [mem_singleton] at h; exact Or.inl ⟨hne, h⟩
    · simp at h
  · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

private theorem gnPart_not_clique_pair {n : ℕ} {S : Finset (Fin n)} (hS : S.card ≠ 1)
    {C₁ C₂ : Finset (Fin n ⊕ Fin n)} (hC₁ : C₁ ∈ gnPart n S) (hC₂ : C₂ ∈ gnPart n S)
    (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ ∧ ¬ (gnGraph n).IsClique ((C₁ : Set (Fin n ⊕ Fin n)) ∪ C₂) := by
  have hnot_inl_inr : ∀ {A B : Finset (Fin n ⊕ Fin n)} {k j : Fin n}, k ≠ j →
      Sum.inl k ∈ A → Sum.inr j ∈ B → ¬ (gnGraph n).IsClique ((A : Set _) ∪ B) := by
    intro A B k j hkj hk hj hcl
    have hadj := hcl (x := Sum.inl k) (y := Sum.inr j)
      (Or.inl (Finset.mem_coe.mpr hk)) (Or.inr (Finset.mem_coe.mpr hj)) (by simp)
    simp only [gnGraph_adj_iff] at hadj
    exact hkj hadj
  have hnot_inr_inr : ∀ {A B : Finset (Fin n ⊕ Fin n)} {i j : Fin n}, i ≠ j →
      Sum.inr i ∈ A → Sum.inr j ∈ B → ¬ (gnGraph n).IsClique ((A : Set _) ∪ B) := by
    intro A B i j hij hi hj hcl
    have hadj := hcl (x := Sum.inr i) (y := Sum.inr j)
      (Or.inl (Finset.mem_coe.mpr hi)) (Or.inr (Finset.mem_coe.mpr hj)) (by simp [hij])
    simp at hadj
  rcases gnPart_mem_elim hC₁ with ⟨hne1, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    rcases gnPart_mem_elim hC₂ with ⟨hne2, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact absurd rfl hne
  · refine ⟨Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, ?_⟩
    · simp only [mem_image, mem_singleton] at hx₁ hx₂
      obtain ⟨k, _, rfl⟩ := hx₁; simp at hx₂
    · have hgt : 1 < S.card := by have := hne1.card_pos; omega
      obtain ⟨k, hk, hkj⟩ := Finset.exists_mem_ne hgt j
      exact hnot_inl_inr hkj (by simp [hk]) (by simp)
  · refine ⟨Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, ?_⟩
    · simp only [mem_image, mem_insert, mem_singleton] at hx₁ hx₂
      obtain ⟨k, hk, rfl⟩ := hx₁
      rcases hx₂ with h | h
      · exact hj (Sum.inl.inj h ▸ hk)
      · simp at h
    · obtain ⟨k, hk⟩ := hne1
      have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
      exact hnot_inl_inr hkj (by simp [hk]) (by simp)
  · refine ⟨Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, ?_⟩
    · simp only [mem_image, mem_singleton] at hx₁ hx₂
      obtain ⟨k, _, rfl⟩ := hx₂; simp at hx₁
    · have hgt : 1 < S.card := by have := hne2.card_pos; omega
      obtain ⟨k, hk, hki⟩ := Finset.exists_mem_ne hgt i
      exact fun hcl ↦ hnot_inl_inr hki (by simp [hk]) (by simp) (Set.union_comm _ _ ▸ hcl)
  · have hij : i ≠ j := fun h ↦ hne (by simp [h])
    exact ⟨by simp [hij], hnot_inr_inr hij (by simp) (by simp)⟩
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    exact ⟨by simp [hij], hnot_inr_inr hij (by simp) (by simp)⟩
  · refine ⟨Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, ?_⟩
    · simp only [mem_image, mem_insert, mem_singleton] at hx₁ hx₂
      obtain ⟨k, hk, rfl⟩ := hx₂
      rcases hx₁ with h | h
      · exact hi (Sum.inl.inj h ▸ hk)
      · simp at h
    · obtain ⟨k, hk⟩ := hne2
      have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
      exact fun hcl ↦ hnot_inl_inr hki (by simp [hk]) (by simp) (Set.union_comm _ _ ▸ hcl)
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    exact ⟨by simp [hij.symm], hnot_inr_inr hij (by simp) (by simp)⟩
  · have hij : i ≠ j := fun h ↦ hne (by simp [h])
    refine ⟨Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
      hnot_inr_inr hij (by simp) (by simp)⟩
    simp only [mem_insert, mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hij (Sum.inl.inj h)
    · simp at h
    · simp at h
    · exact hij (Sum.inr.inj h)

/-- For every subset `S : Finset (Fin n)` with `S.card ≠ 1`, `gnPart n S` is a maximal
clique-partition of `gnGraph n`. -/
theorem isMaximalCliquePartition_gnPart {n : ℕ} {S : Finset (Fin n)} (hS : S.card ≠ 1) :
    IsMaximalCliquePartition (gnGraph n) (gnPart n S) := by
  rw [isMaximalCliquePartition_iff, isCliquePartition_iff, isCliqueCover_iff, isCover_iff]
  refine ⟨⟨⟨⟨fun C hC ↦ ?_, fun v ↦ ?_⟩, fun C hC ↦ ?_⟩,
    fun C₁ hC₁ C₂ hC₂ hne ↦ (gnPart_not_clique_pair hS hC₁ hC₂ hne).1⟩,
    fun C₁ hC₁ C₂ hC₂ hne ↦ (gnPart_not_clique_pair hS hC₁ hC₂ hne).2⟩
  · rcases gnPart_mem_elim hC with ⟨hne, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact hne.image _
    · exact ⟨Sum.inr i, by simp⟩
    · exact ⟨Sum.inl i, by simp⟩
  · rcases v with i | i
    · by_cases hi : i ∈ S
      · refine ⟨S.image Sum.inl, ?_, by simp [hi]⟩
        rw [gnPart_def]; have hne : S.Nonempty := ⟨i, hi⟩; simp [hne]
      · refine ⟨{Sum.inl i, Sum.inr i}, ?_, by simp⟩
        rw [gnPart_def]
        exact mem_union_right _ (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, rfl⟩)
    · by_cases hi : i ∈ S
      · exact ⟨{Sum.inr i}, mem_gnPart_singleton_inr_iff.mpr hi, by simp⟩
      · refine ⟨{Sum.inl i, Sum.inr i}, ?_, by simp⟩
        rw [gnPart_def]
        exact mem_union_right _ (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, rfl⟩)
  · rcases gnPart_mem_elim hC with ⟨_, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact (isClique_gnClq (Fin.last n)).subset (fun x hx ↦ by
        rw [Finset.mem_coe, mem_image] at hx
        rw [Finset.mem_coe, gnClq_last, mem_image]
        obtain ⟨k, _, rfl⟩ := hx
        exact ⟨k, mem_univ _, rfl⟩)
    · simp
    · exact (isClique_gnClq (Fin.castSucc i)).subset (by simp)

/-- Inversion lemma recovering the core subset `S` from any maximal clique-partition `P` of
`gnGraph n`. -/
theorem gnPart_inv_aux {n : ℕ} {P : Finset (Finset (Fin n ⊕ Fin n))}
    (hP : IsMaximalCliquePartition (gnGraph n) P) :
    let S := Finset.univ.filter fun i : Fin n ↦ ({Sum.inr i} : Finset (Fin n ⊕ Fin n)) ∈ P
    S.card ≠ 1 ∧ gnPart n S = P := by
  classical
  intro S
  have hCi : ∀ i : Fin n, ∃ C ∈ P, Sum.inr i ∈ C ∧
      ((i ∈ S ∧ C = {Sum.inr i}) ∨ (i ∉ S ∧ C = {Sum.inl i, Sum.inr i})) := by
    intro i
    obtain ⟨C, hCP, hiC⟩ := hP.1.1.1.2 (.inr i)
    have hsub : C ⊆ {Sum.inl i, Sum.inr i} := fun x hx ↦ by
      by_cases hxi : x = Sum.inr i
      · simp [hxi]
      · have hadj := hP.1.1.2 C hCP hx hiC hxi
        rcases x with j | j
        · simp only [gnGraph_adj_iff] at hadj; simp [hadj]
        · simp at hadj
    refine ⟨C, hCP, hiC, ?_⟩
    by_cases hmem : ({Sum.inr i} : Finset (Fin n ⊕ Fin n)) ∈ P
    · refine Or.inl ⟨Finset.mem_filter.mpr ⟨mem_univ _, hmem⟩, ?_⟩
      exact hP.1.existsUnique_mem (.inr i) |>.unique ⟨hCP, hiC⟩ ⟨hmem, by simp⟩
    · refine Or.inr ⟨fun hiS ↦ hmem (Finset.mem_filter.mp hiS).2, ?_⟩
      refine Finset.Subset.antisymm hsub fun x hx ↦ ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · by_contra hnot
        have hC_eq : C = {Sum.inr i} := by
          ext y
          refine ⟨fun hy ↦ ?_, fun hy ↦ by simp only [mem_singleton] at hy; exact hy ▸ hiC⟩
          have hy' := hsub hy; simp only [mem_insert, mem_singleton] at hy'
          rcases hy' with rfl | rfl <;> [exact absurd hy hnot; simp]
        exact hmem (hC_eq ▸ hCP)
      · exact hiC
  have hD_all : ∀ D ∈ P, (∃ i ∈ S, Sum.inl i ∈ D) → D = S.image Sum.inl := by
    intro D hDP ⟨i₀, hi₀S, hi₀D⟩
    have hD_inr : ∀ j : Fin n, Sum.inr j ∉ D := fun j hjD ↦ by
      obtain ⟨C, hCP, hjC, hC_cases⟩ := hCi j
      have hCD : C = D := hP.1.existsUnique_mem (.inr j) |>.unique ⟨hCP, hjC⟩ ⟨hDP, hjD⟩
      subst hCD
      rcases hC_cases with ⟨_, hC_eq⟩ | ⟨hjS, _⟩
      · have : Sum.inl i₀ ∈ ({Sum.inr j} : Finset (Fin n ⊕ Fin n)) := hC_eq ▸ hi₀D; simp at this
      · have hadj := hP.1.1.2 C hCP hi₀D hjC (by simp)
        simp only [gnGraph_adj_iff] at hadj; exact hjS (hadj ▸ hi₀S)
    have hD_sub_core : D ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
      rcases x with j | j <;> [simp; exact absurd hx (hD_inr j)]
    ext x
    simp only [mem_image]
    constructor
    · intro hxD
      rcases x with j | j
      · refine ⟨j, ?_, rfl⟩
        by_contra hjS
        obtain ⟨C, hCP, _, hC_cases⟩ := hCi j
        rcases hC_cases with ⟨hjS', _⟩ | ⟨_, hC_eq⟩
        · exact hjS hjS'
        · have hCD : C = D :=
            hP.1.existsUnique_mem (.inl j) |>.unique ⟨hCP, hC_eq ▸ by simp⟩ ⟨hDP, hxD⟩
          exact hD_inr j (hCD ▸ hC_eq ▸ by simp)
      · exact absurd hxD (hD_inr j)
    · rintro ⟨j, hjS, rfl⟩
      obtain ⟨D', hD'P, hjD'⟩ := hP.1.1.1.2 (.inl j)
      have hD'_sub : D' ⊆ Finset.univ.image Sum.inl := fun y hy ↦ by
        rcases y with k | k
        · simp
        · obtain ⟨C, hCP, hkC, hC_cases⟩ := hCi k
          have hCD' : C = D' :=
            hP.1.existsUnique_mem (.inr k) |>.unique ⟨hCP, hkC⟩ ⟨hD'P, hy⟩
          rcases hC_cases with ⟨_, hC_eq⟩ | ⟨hkS, _⟩
          · have : Sum.inl j ∈ ({Sum.inr k} : Finset (Fin n ⊕ Fin n)) := (hCD' ▸ hC_eq) ▸ hjD'
            simp at this
          · by_cases hjk : j = k
            · exact absurd (hjk ▸ hjS) hkS
            · have hadj := hP.1.1.2 D' hD'P hjD' hy (by simp)
              simp only [gnGraph_adj_iff] at hadj; exact absurd hadj hjk
      have hD_eq_D' : D = D' := by
        by_contra hne
        have hsub : (D : Set (Fin n ⊕ Fin n)) ∪ D' ⊆ (gnClq n (Fin.last n) : Set _) := by
          intro y hy
          rcases hy with hy | hy
          · exact Finset.mem_coe.mpr (by simpa using hD_sub_core hy)
          · exact Finset.mem_coe.mpr (by simpa using hD'_sub hy)
        exact hP.2 D hDP D' hD'P hne ((isClique_gnClq (Fin.last n)).subset hsub)
      exact hD_eq_D' ▸ hjD'
  have hS_ne_one : S.card ≠ 1 := by
    intro hcard
    obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp hcard
    have hi_mem_S : i ∈ S := by rw [hiS]; exact Finset.mem_singleton_self i
    have hiP : ({Sum.inr i} : Finset (Fin n ⊕ Fin n)) ∈ P := (Finset.mem_filter.mp hi_mem_S).2
    obtain ⟨D, hDP, hiD⟩ := hP.1.1.1.2 (.inl i)
    have hD_eq : D = {Sum.inl i} := by rw [hD_all D hDP ⟨i, hi_mem_S, hiD⟩, hiS]; simp
    have hD_ne : D ≠ {Sum.inr i} := by rw [hD_eq]; simp
    have hcl : (gnGraph n).IsClique
        ((D : Set (Fin n ⊕ Fin n)) ∪ ({Sum.inr i} : Finset (Fin n ⊕ Fin n))) := by
      rw [hD_eq]
      intro u hu v hv huv
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
    exact hP.2 D hDP {Sum.inr i} hiP hD_ne hcl
  refine ⟨hS_ne_one, ?_⟩
  ext C
  constructor
  · intro hC
    rcases gnPart_mem_elim hC with ⟨hne, rfl⟩ | ⟨i, hiS, rfl⟩ | ⟨i, hiS, rfl⟩
    · obtain ⟨i, hiS⟩ := hne
      obtain ⟨D, hDP, hiD⟩ := hP.1.1.1.2 (.inl i)
      exact hD_all D hDP ⟨i, hiS, hiD⟩ ▸ hDP
    · exact (Finset.mem_filter.mp hiS).2
    · obtain ⟨C', hC'P, _, hC'_cases⟩ := hCi i
      rcases hC'_cases with ⟨hiS', _⟩ | ⟨_, hC'_eq⟩
      · exact absurd hiS' hiS
      · exact hC'_eq ▸ hC'P
  · intro hCP
    obtain ⟨x, hxC⟩ := hP.1.1.1.1 C hCP
    rcases x with i | i
    · by_cases hiS : i ∈ S
      · rw [hD_all C hCP ⟨i, hiS, hxC⟩, gnPart_def]
        have hne : S.Nonempty := ⟨i, hiS⟩; simp [hne]
      · obtain ⟨C', hC'P, _, hC'_cases⟩ := hCi i
        rcases hC'_cases with ⟨hiS', _⟩ | ⟨_, hC'_eq⟩
        · exact absurd hiS' hiS
        · have hEq : C = C' :=
            hP.1.existsUnique_mem (.inl i) |>.unique ⟨hCP, hxC⟩ ⟨hC'P, hC'_eq ▸ by simp⟩
          rw [hEq, hC'_eq, gnPart_def]
          exact mem_union_right _ (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hiS⟩, rfl⟩)
    · obtain ⟨C', hC'P, hiC', hC'_cases⟩ := hCi i
      have hEq : C = C' := hP.1.existsUnique_mem (.inr i) |>.unique ⟨hCP, hxC⟩ ⟨hC'P, hiC'⟩
      rcases hC'_cases with ⟨hiS, hC'_eq⟩ | ⟨hiS, hC'_eq⟩
      · rw [hEq, hC'_eq]; exact mem_gnPart_singleton_inr_iff.mpr hiS
      · rw [hEq, hC'_eq, gnPart_def]
        exact mem_union_right _ (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hiS⟩, rfl⟩)

/-- Bijection between `{ S : Finset (Fin n) // S.card ≠ 1 }` and maximal clique-partitions of
`gnGraph n`. -/
noncomputable def gnEquiv (n : ℕ) :
    { S : Finset (Fin n) // S.card ≠ 1 } ≃
      { P : Finset (Finset (Fin n ⊕ Fin n)) // IsMaximalCliquePartition (gnGraph n) P } where
  toFun S := ⟨gnPart n S.1, isMaximalCliquePartition_gnPart S.2⟩
  invFun P := by
    classical
    let S := Finset.univ.filter fun i : Fin n ↦ ({Sum.inr i} : Finset (Fin n ⊕ Fin n)) ∈ P.1
    exact ⟨S, (gnPart_inv_aux P.2).1⟩
  left_inv S := by
    classical
    apply Subtype.ext; ext i; simp [mem_gnPart_singleton_inr_iff]
  right_inv P := by
    classical
    exact Subtype.ext (gnPart_inv_aux P.2).2

@[simp]
theorem gnEquiv_apply (n : ℕ) (S : { S : Finset (Fin n) // S.card ≠ 1 }) :
    (gnEquiv n S).1 = gnPart n S.1 := rfl

/-- `gnGraph n` (`n ≥ 2`) has `2 ^ n - n` maximal clique-partitions. -/
theorem card_maximalCliquePartitions_gnGraph_all (n : ℕ) :
    Nat.card { P : Finset (Finset (Fin n ⊕ Fin n)) // IsMaximalCliquePartition (gnGraph n) P } =
      2 ^ n - n := by
  classical
  rw [← Nat.card_congr (gnEquiv n), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun S : Finset (Fin n) ↦ S.card = 1)]
  have h1 : Fintype.card { S : Finset (Fin n) // S.card = 1 } = n := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = 1) =
        Finset.powersetCard 1 (Finset.univ : Finset (Fin n)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
  have htot : Fintype.card (Finset (Fin n)) = 2 ^ n := by
    rw [Fintype.card_finset, Fintype.card_fin]
  rw [h1, htot]

/-- `gnGraph n` (`n ≥ 2`) has exactly `2 ^ n - n` maximal clique-partitions, matching the
benchmark family `G_n` (`n ≥ 2`). -/
theorem card_maximalCliquePartitions_gnGraph (n : ℕ) (hn : 2 ≤ n) :
    IsMaximalCliqueEnum (gnGraph n) (gnClq n) ∧
      Nat.card { P : Finset (Finset (Fin n ⊕ Fin n)) // IsMaximalCliquePartition (gnGraph n) P } =
        2 ^ n - n :=
  ⟨isMaximalCliqueEnum_gnGraph hn, card_maximalCliquePartitions_gnGraph_all n⟩

/-- Tabulated maximal clique-partition counts for `G_4, G_5, G_6, G_7, G_8, G_{10}, G_{20},
G_{25}`. -/
theorem gnGraph_table_values :
    Nat.card { P : Finset (Finset (Fin 4 ⊕ Fin 4)) // IsMaximalCliquePartition (gnGraph 4) P } =
        12 ∧
      Nat.card
        { P : Finset (Finset (Fin 5 ⊕ Fin 5)) // IsMaximalCliquePartition (gnGraph 5) P } = 27 ∧
      Nat.card
        { P : Finset (Finset (Fin 6 ⊕ Fin 6)) // IsMaximalCliquePartition (gnGraph 6) P } = 58 ∧
      Nat.card
        { P : Finset (Finset (Fin 7 ⊕ Fin 7)) // IsMaximalCliquePartition (gnGraph 7) P } = 121 ∧
      Nat.card
        { P : Finset (Finset (Fin 8 ⊕ Fin 8)) // IsMaximalCliquePartition (gnGraph 8) P } = 248 ∧
      Nat.card
        { P : Finset (Finset (Fin 10 ⊕ Fin 10)) // IsMaximalCliquePartition (gnGraph 10) P } =
        1014 ∧
      Nat.card
        { P : Finset (Finset (Fin 20 ⊕ Fin 20)) // IsMaximalCliquePartition (gnGraph 20) P } =
        1048556 ∧
      Nat.card
        { P : Finset (Finset (Fin 25 ⊕ Fin 25)) // IsMaximalCliquePartition (gnGraph 25) P } =
        33554407 := by
  simp only [card_maximalCliquePartitions_gnGraph_all]
  norm_num

end FamilyGn

end Papers.arxiv_2309_13800
