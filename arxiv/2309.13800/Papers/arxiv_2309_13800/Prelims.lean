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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Forall2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.TakeDrop

/-!
# Preliminaries and Search Space for Maximal Clique-Partitions

This module formalizes Section 2 of Marin, Kutsia, Pau, and Rukhaia,
*Enumerating All Maximal Clique-Partitions of an Undirected Graph* (`arXiv:2309.13800`):

1. Cliques (nonempty pairwise-adjacent subsets), maximal cliques, covers, clique-covers,
   clique-partitions, and maximal clique-partitions of an undirected graph `G`.
2. Maximal clique enumerations `clq : Fin m → Finset V`, vertex clique indices `cliquesOfVertex`,
   clique multiplicity `cliqueMult`, set clique indices `cliquesOfSet`, rigid cliques
   `rigidCliques`, and shared-vertex lists `IsSharedVertList`.
3. Configurations `[C₁, ..., Cₘ]`, clique-cover representation `cfgRepr`, sets `inPiCP` and
   `inPiMCP`, decision transitions `applyDecision` / `DecisionStep`, and the search tree
   `\mathbb{T}^S(G)` via `InSearchTree` and `IsLeafSearchTree`.
4. Section 2 results:
   - `lemma1_exists_repr_eq_of_isMaximalCliquePartition`
   - `lemma2_nonempty_of_mem_rgd_or_decisions`
   - `lemma3_inPiMCP_subset_leafSearchTree` (repaired with pairwise disjointness across
     component indices, accompanied by `lemma3_literal_counterexample` on a 5-vertex path graph)
   - `corollary1_exists_leaf_repr_of_isMaximalCliquePartition`

## Main declarations

- `IsNonemptyClique`, `IsMaximalClique`, `IsCover`, `IsCliqueCover`, `IsCliquePartition`,
  `IsMaximalCliquePartition`
- `IsMaximalCliqueEnum`, `cliquesOfVertex`, `cliqueMult`, `cliquesOfSet`, `rigidCliques`,
  `IsSharedVertList`
- `IsConfiguration`, `cfgRepr`, `inPiCP`, `inPiMCP`, `IsPairwiseDisjointCfg`
- `applyDecision`, `DecisionStep`, `runDecisions`, `ValidDecisions`, `InSearchTree`,
  `IsLeafSearchTree`
- `lemma1_exists_repr_eq_of_isMaximalCliquePartition`,
  `lemma2_nonempty_of_mem_rgd_or_decisions`,
  `lemma3_inPiMCP_subset_leafSearchTree`, `lemma3_literal_counterexample`,
  `corollary1_exists_leaf_repr_of_isMaximalCliquePartition`

## Source correspondence

- `FROM_Marin.tex`, Section 2 (`sect:prelim`, `mcp-cp`, `core-lemma`, `gambit`).

## Formalization Notes

- Under the literal set-valued definition `\repr(\cvr) = \{C_i \mid C_i \neq \emptyset\}`,
  two distinct indices `i ≠ j` may carry the same nonempty clique `C_i = C_j`, so
  `lemma3_literal_counterexample` exhibits a configuration in `\Pi_{mcp}(P_5)` outside
  `\leaf(\tT^S(P_5))`. Adding `IsPairwiseDisjointCfg` repairs Lemma 3 cleanly while preserving
  Corollary 1 unconditionally.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2309_13800

section GraphCliquesAndPartitions

variable {V : Type*} (G : SimpleGraph V)

/-- A **clique** in `G` is a nonempty subset of vertices that are pairwise adjacent. -/
def IsNonemptyClique (C : Finset V) : Prop :=
  C.Nonempty ∧ G.IsClique (C : Set V)

/-- Definitional expansion of `IsNonemptyClique`. -/
lemma isNonemptyClique_def (C : Finset V) :
    IsNonemptyClique G C = (C.Nonempty ∧ G.IsClique (C : Set V)) := rfl

@[simp, grind =]
theorem isNonemptyClique_iff {C : Finset V} :
    IsNonemptyClique G C ↔ C.Nonempty ∧ G.IsClique (C : Set V) := Iff.rfl

instance [DecidableEq V] [DecidableRel G.Adj] {C : Finset V} :
    Decidable (IsNonemptyClique G C) :=
  decidable_of_iff' _ (isNonemptyClique_iff G)

/-- A **maximal clique** in `G` is a nonempty clique not properly contained in any other
clique. -/
def IsMaximalClique (C : Finset V) : Prop :=
  C.Nonempty ∧ Maximal G.IsClique (C : Set V)

/-- Definitional expansion of `IsMaximalClique`. -/
lemma isMaximalClique_def (C : Finset V) :
    IsMaximalClique G C = (C.Nonempty ∧ Maximal G.IsClique (C : Set V)) := rfl

@[simp, grind =]
theorem isMaximalClique_iff {C : Finset V} :
    IsMaximalClique G C ↔ C.Nonempty ∧ Maximal G.IsClique (C : Set V) := Iff.rfl

/-- Equivalent set-level formulation: `C` is maximal among nonempty cliques in `G`. -/
theorem isMaximalClique_iff_maximal_nonempty :
    ∀ {C : Finset V}, IsMaximalClique G C ↔
      Maximal (fun s : Set V ↦ s.Nonempty ∧ G.IsClique s) (C : Set V) := by
  intro C
  rw [isMaximalClique_iff, Maximal, Maximal]
  refine ⟨fun ⟨hne, hcl, hmax⟩ ↦ ⟨⟨hne, hcl⟩, fun T ⟨_, hTcl⟩ hCT ↦ hmax hTcl hCT⟩,
    fun ⟨⟨hne, hcl⟩, hmax⟩ ↦ ⟨hne, hcl, fun T hTcl hCT ↦ hmax ⟨hne.mono hCT, hTcl⟩ hCT⟩⟩

/-- Elementwise characterization of maximal cliques in `G`: `C` is a nonempty clique and every
vertex outside `C` fails to be adjacent to some vertex of `C`. -/
theorem isMaximalClique_iff_forall_notMem {C : Finset V} :
    IsMaximalClique G C ↔
      C.Nonempty ∧ G.IsClique (C : Set V) ∧ ∀ x ∉ C, ∃ y ∈ C, ¬ G.Adj x y := by
  classical
  rw [isMaximalClique_iff]
  refine ⟨fun ⟨hne, hcl, hmax⟩ ↦ ⟨hne, hcl, fun x hx ↦ ?_⟩,
    fun ⟨hne, hcl, hext⟩ ↦ ⟨hne, hcl, fun T hTcl hCT x hxT ↦ ?_⟩⟩
  · by_contra! hall
    have hsub : (C : Set V) ⊆ insert x (C : Set V) := Set.subset_insert x _
    have hcl' : G.IsClique (insert x (C : Set V)) :=
      SimpleGraph.isClique_insert.mpr ⟨hcl, fun y hy _ ↦ hall y hy⟩
    exact hx (hmax hcl' hsub (Set.mem_insert x _))
  · by_contra hxC
    obtain ⟨y, hyC, hnadj⟩ := hext x hxC
    have hne : x ≠ y := fun h ↦ hxC (h ▸ hyC)
    exact hnadj (hTcl hxT (hCT hyC) hne)

variable {G} in
/-- Every nonempty clique of a finite graph extends to a maximal clique. -/
theorem exists_maximalClique_superset [Finite V] {C : Finset V}
    (hC : IsNonemptyClique G C) : ∃ M : Finset V, IsMaximalClique G M ∧ C ⊆ M := by
  classical
  have := Fintype.ofFinite V
  have hne : (Finset.univ.filter fun M : Finset V ↦ C ⊆ M ∧ G.IsClique (M : Set V)).Nonempty :=
    ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hC.2⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ :=
    (Finset.univ.filter fun M : Finset V ↦ C ⊆ M ∧ G.IsClique (M : Set V)).exists_max_image
      Finset.card hne
  obtain ⟨-, hCM, hMcl⟩ := Finset.mem_filter.mp hMmem
  refine ⟨M, ⟨hC.1.mono hCM, hMcl, fun T hTcl hMT ↦ ?_⟩, hCM⟩
  let Tf : Finset V := (Set.toFinite T).toFinset
  have hTf_coe : (Tf : Set V) = T := Set.Finite.coe_toFinset _
  have hMTf : M ⊆ Tf := Finset.coe_subset.mp (hTf_coe.symm ▸ hMT)
  have hTmem : Tf ∈ Finset.univ.filter fun K : Finset V ↦ C ⊆ K ∧ G.IsClique (K : Set V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCM.trans hMTf, hTf_coe.symm ▸ hTcl⟩
  have hEq : M = Tf := Finset.eq_of_subset_of_card_le hMTf (hMmax Tf hTmem)
  rw [← hTf_coe, ← hEq]

variable {G} in
/-- Every vertex of a finite graph lies in at least one maximal clique. -/
theorem exists_maximalClique_mem [Finite V] (v : V) :
    ∃ M : Finset V, IsMaximalClique G M ∧ v ∈ M := by
  obtain ⟨M, hM, hsub⟩ :=
    exists_maximalClique_superset (C := {v}) ⟨Finset.singleton_nonempty v, by simp⟩
  exact ⟨M, hM, Finset.singleton_subset_iff.mp hsub⟩

variable (V) in
/-- A **cover** of `V` is a finite family of nonempty subsets whose union is `V`. -/
def IsCover (P : Finset (Finset V)) : Prop :=
  (∀ C ∈ P, C.Nonempty) ∧ ∀ v : V, ∃ C ∈ P, v ∈ C

/-- Definitional expansion of `IsCover`. -/
lemma isCover_def (P : Finset (Finset V)) :
    IsCover V P = ((∀ C ∈ P, C.Nonempty) ∧ ∀ v : V, ∃ C ∈ P, v ∈ C) := rfl

@[simp, grind =]
theorem isCover_iff {P : Finset (Finset V)} :
    IsCover V P ↔ (∀ C ∈ P, C.Nonempty) ∧ ∀ v : V, ∃ C ∈ P, v ∈ C := Iff.rfl

/-- A **clique-cover** of `G` is a cover of `V` in which every part is a clique. -/
def IsCliqueCover (P : Finset (Finset V)) : Prop :=
  IsCover V P ∧ ∀ C ∈ P, G.IsClique (C : Set V)

/-- Definitional expansion of `IsCliqueCover`. -/
lemma isCliqueCover_def (P : Finset (Finset V)) :
    IsCliqueCover G P = (IsCover V P ∧ ∀ C ∈ P, G.IsClique (C : Set V)) := rfl

@[simp, grind =]
theorem isCliqueCover_iff {P : Finset (Finset V)} :
    IsCliqueCover G P ↔ IsCover V P ∧ ∀ C ∈ P, G.IsClique (C : Set V) := Iff.rfl

/-- A **clique-partition** of `G` is a clique-cover whose parts are pairwise disjoint. -/
def IsCliquePartition (P : Finset (Finset V)) : Prop :=
  IsCliqueCover G P ∧ (P : Set (Finset V)).Pairwise Disjoint

/-- Definitional expansion of `IsCliquePartition`. -/
lemma isCliquePartition_def (P : Finset (Finset V)) :
    IsCliquePartition G P = (IsCliqueCover G P ∧ (P : Set (Finset V)).Pairwise Disjoint) := rfl

@[simp, grind =]
theorem isCliquePartition_iff {P : Finset (Finset V)} :
    IsCliquePartition G P ↔ IsCliqueCover G P ∧ (P : Set (Finset V)).Pairwise Disjoint := Iff.rfl

/-- Every vertex belongs to a unique part of a clique-partition. -/
theorem IsCliquePartition.existsUnique_mem {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : IsCliquePartition G P) (v : V) : ∃! C ∈ P, v ∈ C := by
  obtain ⟨⟨⟨_, hcov⟩, _⟩, hdisj⟩ := hP
  obtain ⟨C, hCP, hvC⟩ := hcov v
  refine ⟨C, ⟨hCP, hvC⟩, fun C' ⟨hC'P, hvC'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hC'P hCP hne) hvC' hvC

/-- A **maximal clique-partition** of `G` is a clique-partition having no two distinct parts whose
union is a clique. -/
def IsMaximalCliquePartition (P : Finset (Finset V)) : Prop :=
  IsCliquePartition G P ∧ ∀ C ∈ P, ∀ C' ∈ P, C ≠ C' → ¬ G.IsClique ((C : Set V) ∪ (C' : Set V))

/-- Definitional expansion of `IsMaximalCliquePartition`. -/
lemma isMaximalCliquePartition_def (P : Finset (Finset V)) :
    IsMaximalCliquePartition G P =
      (IsCliquePartition G P ∧
        ∀ C ∈ P, ∀ C' ∈ P, C ≠ C' → ¬ G.IsClique ((C : Set V) ∪ (C' : Set V))) := rfl

@[simp, grind =]
theorem isMaximalCliquePartition_iff {P : Finset (Finset V)} :
    IsMaximalCliquePartition G P ↔
      IsCliquePartition G P ∧
        ∀ C ∈ P, ∀ C' ∈ P, C ≠ C' → ¬ G.IsClique ((C : Set V) ∪ (C' : Set V)) := Iff.rfl

end GraphCliquesAndPartitions

section EnumerationsAndParameters

variable {V : Type*}

/-- `clq : Fin m → Finset V` is a duplicate-free enumeration of all maximal cliques of `G`. -/
def IsMaximalCliqueEnum (G : SimpleGraph V) {m : ℕ} (clq : Fin m → Finset V) : Prop :=
  Function.Injective clq ∧ ∀ C : Finset V, (∃ i : Fin m, clq i = C) ↔ IsMaximalClique G C

/-- Definitional expansion of `IsMaximalCliqueEnum`. -/
lemma isMaximalCliqueEnum_def (G : SimpleGraph V) {m : ℕ} (clq : Fin m → Finset V) :
    IsMaximalCliqueEnum G clq =
      (Function.Injective clq ∧ ∀ C : Finset V, (∃ i : Fin m, clq i = C) ↔ IsMaximalClique G C) :=
  rfl

@[simp, grind =]
theorem isMaximalCliqueEnum_iff {G : SimpleGraph V} {m : ℕ} {clq : Fin m → Finset V} :
    IsMaximalCliqueEnum G clq ↔
      Function.Injective clq ∧ ∀ C : Finset V, (∃ i : Fin m, clq i = C) ↔ IsMaximalClique G C :=
  Iff.rfl

/-- Every `clq i` in a maximal clique enumeration is a maximal clique of `G`. -/
theorem IsMaximalCliqueEnum.isMaximalClique {G : SimpleGraph V} {m : ℕ} {clq : Fin m → Finset V}
    (hclq : IsMaximalCliqueEnum G clq) (i : Fin m) : IsMaximalClique G (clq i) :=
  (hclq.2 (clq i)).mp ⟨i, rfl⟩

/-- The canonical maximal clique enumeration exists for every finite simple graph. -/
theorem exists_isMaximalCliqueEnum [Finite V] (G : SimpleGraph V) :
    ∃ (m : ℕ) (clq : Fin m → Finset V), IsMaximalCliqueEnum G clq := by
  classical
  have := Fintype.ofFinite V
  let s : Finset (Finset V) := Finset.univ.filter fun C : Finset V ↦ IsMaximalClique G C
  let e := s.equivFin
  refine ⟨s.card, fun i ↦ (e.symm i).1, fun i j hij ↦ e.symm.injective (Subtype.ext hij), ?_⟩
  intro C
  constructor
  · rintro ⟨i, rfl⟩
    exact (Finset.mem_filter.mp (e.symm i).2).2
  · intro hC
    have hCs : C ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
    exact ⟨e ⟨C, hCs⟩, congrArg Subtype.val (e.symm_apply_apply ⟨C, hCs⟩)⟩

/-- The set of indices of maximal cliques containing a vertex `v` (`cliques(v)`). -/
noncomputable def cliquesOfVertex {m : ℕ} (clq : Fin m → Finset V) (v : V) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ v ∈ clq i

/-- Definitional expansion of `cliquesOfVertex`. -/
lemma cliquesOfVertex_def {m : ℕ} (clq : Fin m → Finset V) (v : V)
    [DecidablePred fun i : Fin m ↦ v ∈ clq i] :
    cliquesOfVertex clq v = Finset.univ.filter fun i ↦ v ∈ clq i := by
  classical rw [cliquesOfVertex]; ext i; simp

@[simp, grind =]
theorem mem_cliquesOfVertex_iff {m : ℕ} {clq : Fin m → Finset V} {v : V} {i : Fin m} :
    i ∈ cliquesOfVertex clq v ↔ v ∈ clq i := by
  classical simp [cliquesOfVertex_def]

/-- The number of maximal cliques containing `v` (`d(v)`). -/
noncomputable def cliqueMult {m : ℕ} (clq : Fin m → Finset V) (v : V) : ℕ :=
  (cliquesOfVertex clq v).card

/-- Definitional expansion of `cliqueMult`. -/
lemma cliqueMult_def {m : ℕ} (clq : Fin m → Finset V) (v : V) :
    cliqueMult clq v = (cliquesOfVertex clq v).card := rfl

/-- The set of indices of maximal cliques containing a subset `C` (`cliques(C)`). -/
noncomputable def cliquesOfSet {m : ℕ} (clq : Fin m → Finset V) (C : Finset V) :
    Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ C ⊆ clq i

/-- Definitional expansion of `cliquesOfSet`. -/
lemma cliquesOfSet_def {m : ℕ} (clq : Fin m → Finset V) (C : Finset V)
    [DecidablePred fun i : Fin m ↦ C ⊆ clq i] :
    cliquesOfSet clq C = Finset.univ.filter fun i ↦ C ⊆ clq i := by
  classical rw [cliquesOfSet]; ext i; simp

@[simp, grind =]
theorem mem_cliquesOfSet_iff {m : ℕ} {clq : Fin m → Finset V} {C : Finset V} {i : Fin m} :
    i ∈ cliquesOfSet clq C ↔ C ⊆ clq i := by
  classical simp [cliquesOfSet_def]

/-- When `C` is nonempty, `cliquesOfSet clq C` equals the intersection of `cliquesOfVertex clq v`
over `v ∈ C`. -/
theorem cliquesOfSet_eq_inf_of_nonempty {m : ℕ} (clq : Fin m → Finset V) {C : Finset V}
    (hC : C.Nonempty) :
    cliquesOfSet clq C = C.inf' hC (cliquesOfVertex clq) := by
  ext i
  simp [Finset.mem_inf', Finset.subset_iff]

/-- Antitonicity of `cliquesOfSet` with respect to subset inclusion. -/
theorem cliquesOfSet_anti {m : ℕ} (clq : Fin m → Finset V) {C₁ C₂ : Finset V}
    (hsub : C₁ ⊆ C₂) : cliquesOfSet clq C₂ ⊆ cliquesOfSet clq C₁ := by
  intro i hi
  rw [mem_cliquesOfSet_iff] at hi ⊢
  exact hsub.trans hi

/-- A nonempty vertex subset `C` is a clique iff `cliquesOfSet clq C` is nonempty. -/
theorem isClique_iff_cliquesOfSet_nonempty [Finite V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {C : Finset V}
    (hC : C.Nonempty) :
    G.IsClique (C : Set V) ↔ (cliquesOfSet clq C).Nonempty := by
  constructor
  · intro hcl
    obtain ⟨M, hM, hCM⟩ := exists_maximalClique_superset ⟨hC, hcl⟩
    obtain ⟨i, hi⟩ := (hclq.2 M).mpr hM
    exact ⟨i, mem_cliquesOfSet_iff.mpr (hi ▸ hCM)⟩
  · rintro ⟨i, hi⟩
    rw [mem_cliquesOfSet_iff] at hi
    exact ((hclq.isMaximalClique i).2.prop).subset (Finset.coe_subset.mpr hi)

/-- Every vertex belongs to at least one maximal clique, so `cliqueMult clq v > 0`. -/
theorem cliqueMult_pos [Finite V] {G : SimpleGraph V} {m : ℕ} {clq : Fin m → Finset V}
    (hclq : IsMaximalCliqueEnum G clq) (v : V) : 0 < cliqueMult clq v := by
  rw [cliqueMult_def, Finset.card_pos]
  obtain ⟨M, hM, hvM⟩ := exists_maximalClique_mem (G := G) v
  obtain ⟨i, hi⟩ := (hclq.2 M).mpr hM
  exact ⟨i, mem_cliquesOfVertex_iff.mpr (hi ▸ hvM)⟩

/-- `rigidCliques clq` (`\Rgd`) is the set of maximal clique indices `k` containing at least one
vertex unique to `clq k`. -/
noncomputable def rigidCliques {m : ℕ} (clq : Fin m → Finset V) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun k ↦ ∃ v : V, cliquesOfVertex clq v = {k}

/-- Definitional expansion of `rigidCliques`. -/
lemma rigidCliques_def {m : ℕ} (clq : Fin m → Finset V)
    [DecidablePred fun k : Fin m ↦ ∃ v : V, cliquesOfVertex clq v = {k}] :
    rigidCliques clq = Finset.univ.filter fun k ↦ ∃ v : V, cliquesOfVertex clq v = {k} := by
  classical rw [rigidCliques]; ext k; simp

@[simp, grind =]
theorem mem_rigidCliques_iff {m : ℕ} {clq : Fin m → Finset V} {k : Fin m} :
    k ∈ rigidCliques clq ↔ ∃ v : V, cliquesOfVertex clq v = {k} := by
  classical simp [rigidCliques_def]

/-- If `C ⊆ clq k` contains a vertex unique to `clq k`, then `cliquesOfSet clq C = {k}`. -/
theorem cliquesOfSet_eq_singleton_of_witness {m : ℕ} {clq : Fin m → Finset V} {k : Fin m}
    {C : Finset V} (hkC : C ⊆ clq k) (hv : ∃ v ∈ C, cliquesOfVertex clq v = {k}) :
    cliquesOfSet clq C = {k} := by
  obtain ⟨v, hvC, hvk⟩ := hv
  ext i
  simp only [mem_cliquesOfSet_iff, Finset.mem_singleton]
  refine ⟨fun hCi ↦ ?_, fun hi ↦ hi ▸ hkC⟩
  have hvi : i ∈ cliquesOfVertex clq v := mem_cliquesOfVertex_iff.mpr (hCi hvC)
  rw [hvk, Finset.mem_singleton] at hvi
  exact hvi

/-- `IsSharedVertList clq S` asserts that `S` is a duplicate-free enumeration of all shared
vertices (`cliqueMult clq v > 1`). -/
def IsSharedVertList {m : ℕ} (clq : Fin m → Finset V) (S : List V) : Prop :=
  S.Nodup ∧ ∀ v : V, v ∈ S ↔ 1 < cliqueMult clq v

/-- Definitional expansion of `IsSharedVertList`. -/
lemma isSharedVertList_def {m : ℕ} (clq : Fin m → Finset V) (S : List V) :
    IsSharedVertList clq S = (S.Nodup ∧ ∀ v : V, v ∈ S ↔ 1 < cliqueMult clq v) := rfl

@[simp, grind =]
theorem isSharedVertList_iff {m : ℕ} {clq : Fin m → Finset V} {S : List V} :
    IsSharedVertList clq S ↔ S.Nodup ∧ ∀ v : V, v ∈ S ↔ 1 < cliqueMult clq v := Iff.rfl

/-- Every enumeration `clq` admits a shared-vertex list `S`. -/
theorem exists_isSharedVertList [Finite V] {m : ℕ} (clq : Fin m → Finset V) :
    ∃ S : List V, IsSharedVertList clq S := by
  classical
  have := Fintype.ofFinite V
  let sf : Finset V := Finset.univ.filter fun v : V ↦ 1 < cliqueMult clq v
  refine ⟨sf.toList, sf.nodup_toList, fun v ↦ ?_⟩
  simp [sf]

/-- Non-shared vertices have `cliqueMult clq v = 1` when `clq` enumerates all maximal cliques. -/
theorem cliqueMult_eq_one_of_notMem_shared [Finite V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {v : V} (hv : v ∉ S) :
    cliqueMult clq v = 1 := by
  have hpos : 0 < cliqueMult clq v := cliqueMult_pos hclq v
  have hle : ¬ 1 < cliqueMult clq v := fun h ↦ hv ((hS.2 v).mpr h)
  omega

/-- Every non-shared vertex `v` belongs to a unique maximal clique `k ∈ rigidCliques clq`. -/
theorem existsUnique_cliquesOfVertex_of_notMem_shared [Finite V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {v : V} (hv : v ∉ S) :
    ∃ k : Fin m, cliquesOfVertex clq v = {k} ∧ k ∈ rigidCliques clq := by
  have hcard : (cliquesOfVertex clq v).card = 1 := by
    rw [← cliqueMult_def]
    exact cliqueMult_eq_one_of_notMem_shared hclq hS hv
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  exact ⟨k, hk, mem_rigidCliques_iff.mpr ⟨v, hk⟩⟩

end EnumerationsAndParameters

section ConfigurationsAndSearchTree

variable {V : Type*}

/-- A **configuration** `[C₁, ..., Cₘ]` relative to `clq` is a family of empty sets or cliques
whose union is `V` and satisfying `Cᵢ ⊆ clq i` for every `i`. -/
def IsConfiguration (G : SimpleGraph V) {m : ℕ} (clq cfg : Fin m → Finset V) : Prop :=
  (∀ i : Fin m, cfg i = ∅ ∨ G.IsClique (cfg i : Set V)) ∧
    (∀ v : V, ∃ i : Fin m, v ∈ cfg i) ∧
    (∀ i : Fin m, cfg i ⊆ clq i)

/-- Definitional expansion of `IsConfiguration`. -/
lemma isConfiguration_def (G : SimpleGraph V) {m : ℕ} (clq cfg : Fin m → Finset V) :
    IsConfiguration G clq cfg =
      ((∀ i : Fin m, cfg i = ∅ ∨ G.IsClique (cfg i : Set V)) ∧
        (∀ v : V, ∃ i : Fin m, v ∈ cfg i) ∧
        (∀ i : Fin m, cfg i ⊆ clq i)) := rfl

@[simp, grind =]
theorem isConfiguration_iff {G : SimpleGraph V} {m : ℕ} {clq cfg : Fin m → Finset V} :
    IsConfiguration G clq cfg ↔
      (∀ i : Fin m, cfg i = ∅ ∨ G.IsClique (cfg i : Set V)) ∧
        (∀ v : V, ∃ i : Fin m, v ∈ cfg i) ∧
        (∀ i : Fin m, cfg i ⊆ clq i) := Iff.rfl

/-- The initial maximal-clique enumeration `clq` is itself a configuration. -/
theorem isConfiguration_init [Finite V] {G : SimpleGraph V} {m : ℕ} {clq : Fin m → Finset V}
    (hclq : IsMaximalCliqueEnum G clq) : IsConfiguration G clq clq := by
  refine ⟨fun i ↦ Or.inr (hclq.isMaximalClique i).2.prop, fun v ↦ ?_, fun _ ↦ Subset.rfl⟩
  obtain ⟨M, hM, hvM⟩ := exists_maximalClique_mem (G := G) v
  obtain ⟨i, hi⟩ := (hclq.2 M).mpr hM
  exact ⟨i, hi ▸ hvM⟩

/-- The clique-cover `repr(cfg)` represented by the nonempty components of `cfg`. -/
def cfgRepr [DecidableEq V] {m : ℕ} (cfg : Fin m → Finset V) : Finset (Finset V) :=
  (Finset.univ.image cfg).filter Finset.Nonempty

/-- Definitional expansion of `cfgRepr`. -/
lemma cfgRepr_def [DecidableEq V] {m : ℕ} (cfg : Fin m → Finset V) :
    cfgRepr cfg = (Finset.univ.image cfg).filter Finset.Nonempty := rfl

@[simp, grind =]
theorem mem_cfgRepr_iff [DecidableEq V] {m : ℕ} {cfg : Fin m → Finset V} {C : Finset V} :
    C ∈ cfgRepr cfg ↔ C.Nonempty ∧ ∃ i : Fin m, cfg i = C := by
  simp [cfgRepr_def, and_comm]

/-- Any configuration `cfg` represents a clique-cover of `G`. -/
theorem isCliqueCover_cfgRepr [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq cfg : Fin m → Finset V} (hcfg : IsConfiguration G clq cfg) :
    IsCliqueCover G (cfgRepr cfg) := by
  refine ⟨⟨fun C hC ↦ (mem_cfgRepr_iff.mp hC).1, fun v ↦ ?_⟩, fun C hC ↦ ?_⟩
  · obtain ⟨i, hvi⟩ := hcfg.2.1 v
    exact ⟨cfg i, mem_cfgRepr_iff.mpr ⟨⟨v, hvi⟩, i, rfl⟩, hvi⟩
  · obtain ⟨hCne, i, rfl⟩ := mem_cfgRepr_iff.mp hC
    rcases hcfg.1 i with h0 | hcl
    · exfalso; rw [h0] at hCne; exact hCne.ne_empty rfl
    · exact hcl

/-- Set `\Pi_{cp}(G)` of configurations representing clique-partitions of `G`. -/
def inPiCP [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (clq cfg : Fin m → Finset V) : Prop :=
  IsConfiguration G clq cfg ∧ IsCliquePartition G (cfgRepr cfg)

/-- Definitional expansion of `inPiCP`. -/
lemma inPiCP_def [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (clq cfg : Fin m → Finset V) :
    inPiCP G clq cfg = (IsConfiguration G clq cfg ∧ IsCliquePartition G (cfgRepr cfg)) := rfl

@[simp, grind =]
theorem inPiCP_iff [DecidableEq V] {G : SimpleGraph V} {m : ℕ} {clq cfg : Fin m → Finset V} :
    inPiCP G clq cfg ↔ IsConfiguration G clq cfg ∧ IsCliquePartition G (cfgRepr cfg) := Iff.rfl

/-- Set `\Pi_{mcp}(G)` of configurations representing maximal clique-partitions of `G`. -/
def inPiMCP [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (clq cfg : Fin m → Finset V) : Prop :=
  IsConfiguration G clq cfg ∧ IsMaximalCliquePartition G (cfgRepr cfg)

/-- Definitional expansion of `inPiMCP`. -/
lemma inPiMCP_def [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (clq cfg : Fin m → Finset V) :
    inPiMCP G clq cfg =
      (IsConfiguration G clq cfg ∧ IsMaximalCliquePartition G (cfgRepr cfg)) := rfl

@[simp, grind =]
theorem inPiMCP_iff [DecidableEq V] {G : SimpleGraph V} {m : ℕ} {clq cfg : Fin m → Finset V} :
    inPiMCP G clq cfg ↔ IsConfiguration G clq cfg ∧ IsMaximalCliquePartition G (cfgRepr cfg) :=
  Iff.rfl

/-- Pairwise disjointness across component indices `i ≠ j` of a configuration `cfg`. -/
def IsPairwiseDisjointCfg {m : ℕ} (cfg : Fin m → Finset V) : Prop :=
  ∀ i j : Fin m, i ≠ j → Disjoint (cfg i) (cfg j)

/-- Definitional expansion of `IsPairwiseDisjointCfg`. -/
lemma isPairwiseDisjointCfg_def {m : ℕ} (cfg : Fin m → Finset V) :
    IsPairwiseDisjointCfg cfg = ∀ i j : Fin m, i ≠ j → Disjoint (cfg i) (cfg j) := rfl

@[simp, grind =]
theorem isPairwiseDisjointCfg_iff {m : ℕ} {cfg : Fin m → Finset V} :
    IsPairwiseDisjointCfg cfg ↔ ∀ i j : Fin m, i ≠ j → Disjoint (cfg i) (cfg j) := Iff.rfl

/-- When `cfg` has pairwise disjoint components covering `V`, every vertex belongs to a unique
index `i : Fin m`. -/
theorem IsConfiguration.existsUnique_mem_of_pairwiseDisjoint {G : SimpleGraph V} {m : ℕ}
    {clq cfg : Fin m → Finset V} (hcfg : IsConfiguration G clq cfg)
    (hdisj : IsPairwiseDisjointCfg cfg) (v : V) :
    ∃! i : Fin m, v ∈ cfg i := by
  obtain ⟨i, hvi⟩ := hcfg.2.1 v
  refine ⟨i, hvi, fun j hvj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj j i hne) hvj hvi

/-- Any configuration `cfg` whose components are pairwise disjoint represents a
clique-partition of `G`. -/
theorem inPiCP_of_isConfiguration_pairwiseDisjoint [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq cfg : Fin m → Finset V} (hcfg : IsConfiguration G clq cfg)
    (hdisj : IsPairwiseDisjointCfg cfg) : inPiCP G clq cfg := by
  refine ⟨hcfg, isCliqueCover_cfgRepr hcfg, ?_⟩
  rintro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨_, i, rfl⟩ := mem_cfgRepr_iff.mp hC₁
  obtain ⟨_, j, rfl⟩ := mem_cfgRepr_iff.mp hC₂
  exact hdisj i j (fun hij ↦ hne (congrArg cfg hij))

/-- Every maximal clique-partition `P` of `G` is represented by a configuration in `\Pi_{mcp}(G)`
whose components are pairwise disjoint across indices. -/
theorem lemma1_exists_repr_eq_of_isMaximalCliquePartition [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq)
    {P : Finset (Finset V)} (hP : IsMaximalCliquePartition G P) :
    ∃ cfg : Fin m → Finset V,
      inPiMCP G clq cfg ∧ IsPairwiseDisjointCfg cfg ∧ cfgRepr cfg = P := by
  classical
  have hphi : ∀ C : P, ∃ i : Fin m, C.1 ⊆ clq i := by
    intro ⟨C, hCP⟩
    obtain ⟨M, hM, hCM⟩ := exists_maximalClique_superset
      ⟨hP.1.1.1.1 C hCP, hP.1.1.2 C hCP⟩
    obtain ⟨i, hi⟩ := (hclq.2 M).mpr hM
    exact ⟨i, hi ▸ hCM⟩
  choose φ hφ using hphi
  have hφ_inj : Function.Injective φ := by
    intro C₁ C₂ hEq
    by_contra hne
    have hval : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext h)
    have hsub : (C₁.1 : Set V) ∪ (C₂.1 : Set V) ⊆ (clq (φ C₂) : Set V) := by
      intro x hx
      rcases hx with hx₁ | hx₂
      · exact hEq ▸ hφ C₁ hx₁
      · exact hφ C₂ hx₂
    have hcl : G.IsClique ((C₁.1 : Set V) ∪ (C₂.1 : Set V)) :=
      ((hclq.isMaximalClique (φ C₂)).2.prop).subset hsub
    exact hP.2 C₁.1 C₁.2 C₂.1 C₂.2 hval hcl
  let cfg : Fin m → Finset V := fun k ↦
    if hk : ∃ C : P, φ C = k then hk.choose.1 else ∅
  have hcfg_at : ∀ C : P, cfg (φ C) = C.1 := by
    intro C
    have hk : ∃ D : P, φ D = φ C := ⟨C, rfl⟩
    simp only [cfg]
    rw [dite_eq_left hk]
    exact congrArg Subtype.val (hφ_inj hk.choose_spec)
  have hcfg_other : ∀ k : Fin m, (∀ C : P, φ C ≠ k) → cfg k = ∅ := by
    intro k hk
    have hnot : ¬ ∃ C : P, φ C = k := by rintro ⟨C, hC⟩; exact hk C hC
    simp only [cfg]
    rw [dite_eq_right hnot]
  have hrepr : cfgRepr cfg = P := by
    ext C
    rw [mem_cfgRepr_iff]
    constructor
    · rintro ⟨hCne, k, rfl⟩
      by_cases hk : ∃ D : P, φ D = k
      · obtain ⟨D, hD⟩ := hk
        rw [← hD, hcfg_at D]
        exact D.2
      · rw [hcfg_other k (fun D hD ↦ hk ⟨D, hD⟩)] at hCne
        exact False.elim (hCne.ne_empty rfl)
    · intro hCP
      refine ⟨hP.1.1.1.1 C hCP, φ ⟨C, hCP⟩, hcfg_at ⟨C, hCP⟩⟩
  refine ⟨cfg, ⟨⟨fun k ↦ ?_, fun v ↦ ?_, fun k ↦ ?_⟩, hrepr.symm ▸ hP⟩, ?_, hrepr⟩
  · by_cases hk : ∃ D : P, φ D = k
    · obtain ⟨D, rfl⟩ := hk
      rw [hcfg_at D]
      exact Or.inr (hP.1.1.2 D.1 D.2)
    · exact Or.inl (hcfg_other k fun D hD ↦ hk ⟨D, hD⟩)
  · obtain ⟨C, hCP, hvC⟩ := hP.1.1.1.2 v
    exact ⟨φ ⟨C, hCP⟩, (hcfg_at ⟨C, hCP⟩).symm ▸ hvC⟩
  · by_cases hk : ∃ D : P, φ D = k
    · obtain ⟨D, rfl⟩ := hk
      rw [hcfg_at D]
      exact hφ D
    · rw [hcfg_other k fun D hD ↦ hk ⟨D, hD⟩]
      exact Finset.empty_subset _
  · intro i j hij
    by_cases hi : ∃ D₁ : P, φ D₁ = i
    · obtain ⟨D₁, rfl⟩ := hi
      by_cases hj : ∃ D₂ : P, φ D₂ = j
      · obtain ⟨D₂, rfl⟩ := hj
        rw [hcfg_at D₁, hcfg_at D₂]
        exact hP.1.2 D₁.2 D₂.2 (fun h ↦ hij (congrArg φ (Subtype.ext h)))
      · rw [hcfg_other j fun D hD ↦ hj ⟨D, hD⟩]
        exact Finset.disjoint_empty_right _
    · rw [hcfg_other i fun D hD ↦ hi ⟨D, hD⟩]
      exact Finset.disjoint_empty_left _

/-- Single decision assignment: keep `v` in component `i` and erase `v` from all components
`k ≠ i`. -/
def applyDecision [DecidableEq V] {m : ℕ} (v : V) (i : Fin m) (cfg : Fin m → Finset V) :
    Fin m → Finset V :=
  fun k ↦ if k = i then cfg k else (cfg k).erase v

/-- Definitional expansion of `applyDecision`. -/
lemma applyDecision_def [DecidableEq V] {m : ℕ} (v : V) (i : Fin m) (cfg : Fin m → Finset V) :
    applyDecision v i cfg = fun k ↦ if k = i then cfg k else (cfg k).erase v := rfl

@[simp, grind =]
theorem applyDecision_apply [DecidableEq V] {m : ℕ} (v : V) (i k : Fin m)
    (cfg : Fin m → Finset V) :
    applyDecision v i cfg k = if k = i then cfg k else (cfg k).erase v := rfl

/-- Applying a decision shrinks or preserves every component. -/
theorem applyDecision_subset [DecidableEq V] {m : ℕ} (v : V) (i k : Fin m)
    (cfg : Fin m → Finset V) :
    applyDecision v i cfg k ⊆ cfg k := by
  simp only [applyDecision_apply]
  split_ifs
  · exact Subset.rfl
  · exact Finset.erase_subset _ _

/-- After `applyDecision v i cfg`, `w` belongs to component `k` iff `k = i` (preserving membership)
or `k ≠ i ∧ w ≠ v ∧ w ∈ cfg k`. -/
theorem mem_applyDecision_iff [DecidableEq V] {m : ℕ} (v w : V) (i k : Fin m)
    (cfg : Fin m → Finset V) :
    w ∈ applyDecision v i cfg k ↔ (if k = i then w ∈ cfg k else w ≠ v ∧ w ∈ cfg k) := by
  simp only [applyDecision_apply]
  split_ifs with h
  · rfl
  · exact Finset.mem_erase

/-- Single-vertex decision transition step `cfg →_{(v, i)} cfg'`. -/
def DecisionStep [DecidableEq V] {m : ℕ} (v : V) (i : Fin m)
    (cfg cfg' : Fin m → Finset V) : Prop :=
  v ∈ cfg i ∧ cfg' = applyDecision v i cfg

/-- Definitional expansion of `DecisionStep`. -/
lemma decisionStep_def [DecidableEq V] {m : ℕ} (v : V) (i : Fin m)
    (cfg cfg' : Fin m → Finset V) :
    DecisionStep v i cfg cfg' = (v ∈ cfg i ∧ cfg' = applyDecision v i cfg) := rfl

@[simp, grind =]
theorem decisionStep_iff [DecidableEq V] {m : ℕ} {v : V} {i : Fin m}
    {cfg cfg' : Fin m → Finset V} :
    DecisionStep v i cfg cfg' ↔ v ∈ cfg i ∧ cfg' = applyDecision v i cfg := Iff.rfl

/-- Applying a list of decisions `(v, i)` in sequence starting from `cfg`. -/
def runDecisions [DecidableEq V] {m : ℕ} (vs : List V) (decs : List (Fin m))
    (cfg : Fin m → Finset V) : Fin m → Finset V :=
  (vs.zip decs).foldl (fun c p ↦ applyDecision p.1 p.2 c) cfg

/-- Definitional expansion of `runDecisions`. -/
lemma runDecisions_def [DecidableEq V] {m : ℕ} (vs : List V) (decs : List (Fin m))
    (cfg : Fin m → Finset V) :
    runDecisions vs decs cfg = (vs.zip decs).foldl (fun c p ↦ applyDecision p.1 p.2 c) cfg := rfl

@[simp]
theorem runDecisions_nil [DecidableEq V] {m : ℕ} (cfg : Fin m → Finset V) :
    runDecisions [] [] cfg = cfg := rfl

@[simp]
theorem runDecisions_cons [DecidableEq V] {m : ℕ} (v : V) (vs : List V) (i : Fin m)
    (decs : List (Fin m)) (cfg : Fin m → Finset V) :
    runDecisions (v :: vs) (i :: decs) cfg =
      runDecisions vs decs (applyDecision v i cfg) := rfl

/-- Splitting `runDecisions` over concatenated vertex and decision lists of equal length. -/
theorem runDecisions_append [DecidableEq V] {m : ℕ} {vs₁ vs₂ : List V}
    {decs₁ decs₂ : List (Fin m)} (hlen : vs₁.length = decs₁.length) (cfg : Fin m → Finset V) :
    runDecisions (vs₁ ++ vs₂) (decs₁ ++ decs₂) cfg =
      runDecisions vs₂ decs₂ (runDecisions vs₁ decs₁ cfg) := by
  simp only [runDecisions_def, List.zip_append hlen, List.foldl_append]

/-- Every component of `runDecisions vs decs cfg` is a subset of the corresponding component of
`cfg`. -/
theorem runDecisions_subset [DecidableEq V] {m : ℕ} (vs : List V) (decs : List (Fin m))
    (cfg : Fin m → Finset V) (k : Fin m) :
    runDecisions vs decs cfg k ⊆ cfg k := by
  induction vs generalizing decs cfg with
  | nil => simp [runDecisions_def]
  | cons v vs ih =>
    cases decs with
    | nil => simp [runDecisions_def]
    | cons i decs =>
      rw [runDecisions_cons]
      exact (ih decs (applyDecision v i cfg)).trans (applyDecision_subset v i k cfg)

/-- If a vertex `w` does not appear in `vs`, its membership in component `k` is preserved by
`runDecisions`. -/
theorem mem_runDecisions_of_notMem [DecidableEq V] {m : ℕ} {vs : List V} (decs : List (Fin m))
    (cfg : Fin m → Finset V) {w : V} (hw : w ∉ vs) (k : Fin m) :
    w ∈ runDecisions vs decs cfg k ↔ w ∈ cfg k := by
  induction vs generalizing decs cfg with
  | nil => simp [runDecisions_def]
  | cons v vs ih =>
    cases decs with
    | nil => simp [runDecisions_def]
    | cons i decs =>
      have hwv : w ≠ v := fun h ↦ hw (List.mem_cons.mpr (Or.inl h))
      have hwvs : w ∉ vs := fun h ↦ hw (List.mem_cons.mpr (Or.inr h))
      rw [runDecisions_cons, ih decs (applyDecision v i cfg) hwvs]
      rw [mem_applyDecision_iff]
      split_ifs
      · rfl
      · exact ⟨fun h ↦ h.2, fun h ↦ ⟨hwv, h⟩⟩

/-- If `w` appears exactly once in `vs` at index `r` (since `vs.Nodup`) and `w ∈ cfg decs[r]`,
then in `runDecisions vs decs cfg`, `w` belongs to component `k` iff `k = decs[r]`. -/
theorem mem_runDecisions_iff_of_nodup [DecidableEq V] {m : ℕ} {vs : List V} (hnodup : vs.Nodup)
    {decs : List (Fin m)} (hlen : vs.length = decs.length) (cfg : Fin m → Finset V)
    {r : Fin vs.length} (hw : vs[r] ∈ cfg (decs[r]'(hlen ▸ r.isLt))) (k : Fin m) :
    vs[r] ∈ runDecisions vs decs cfg k ↔ k = decs[r]'(hlen ▸ r.isLt) := by
  induction vs generalizing decs cfg with
  | nil => exact Fin.elim0 r
  | cons v vs ih =>
    cases decs with
    | nil => simp at hlen
    | cons i decs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnodup
      rw [runDecisions_cons]
      obtain ⟨rval, hrlt⟩ := r
      cases rval with
      | zero =>
        change v ∈ runDecisions vs decs (applyDecision v i cfg) k ↔ k = i
        change v ∈ cfg i at hw
        rw [mem_runDecisions_of_notMem decs (applyDecision v i cfg) hnodup.1 k]
        rw [mem_applyDecision_iff]
        split_ifs with hk
        · subst hk; exact ⟨fun _ ↦ rfl, fun _ ↦ hw⟩
        · exact ⟨fun h ↦ False.elim (h.1 rfl), fun h ↦ False.elim (hk h)⟩
      | succ r' =>
        have hr' : r' < vs.length := Nat.lt_of_succ_lt_succ hrlt
        change vs[r'] ∈ runDecisions vs decs (applyDecision v i cfg) k ↔ k = decs[r']
        change vs[r'] ∈ cfg decs[r'] at hw
        have hvne : vs[r'] ≠ v := fun h ↦ hnodup.1 (h ▸ List.getElem_mem hr')
        have hw' : vs[r'] ∈ applyDecision v i cfg decs[r'] := by
          rw [mem_applyDecision_iff]
          split_ifs
          · exact hw
          · exact ⟨hvne, hw⟩
        exact ih hnodup.2 hlen (applyDecision v i cfg) (r := ⟨r', hr'⟩) hw'

/-- Valid sequence of assignment decisions along a vertex prefix `vs`: every vertex `v` is
assigned to a maximal clique index `i ∈ cliquesOfVertex clq v`. -/
def ValidDecisions {m : ℕ} (clq : Fin m → Finset V) (vs : List V) (decs : List (Fin m)) : Prop :=
  List.Forall₂ (fun v i ↦ i ∈ cliquesOfVertex clq v) vs decs

/-- Definitional expansion of `ValidDecisions`. -/
lemma validDecisions_def {m : ℕ} (clq : Fin m → Finset V) (vs : List V) (decs : List (Fin m)) :
    ValidDecisions clq vs decs = List.Forall₂ (fun v i ↦ i ∈ cliquesOfVertex clq v) vs decs := rfl

@[simp, grind =]
theorem validDecisions_iff {m : ℕ} {clq : Fin m → Finset V} {vs : List V} {decs : List (Fin m)} :
    ValidDecisions clq vs decs ↔ List.Forall₂ (fun v i ↦ i ∈ cliquesOfVertex clq v) vs decs :=
  Iff.rfl

/-- A valid decision list has the same length as its vertex list. -/
theorem ValidDecisions.length_eq {m : ℕ} {clq : Fin m → Finset V} {vs : List V}
    {decs : List (Fin m)} (h : ValidDecisions clq vs decs) : vs.length = decs.length :=
  List.Forall₂.length_eq h

/-- A configuration `cfg` belongs to the search tree `\mathbb{T}^S(G)` at depth `ℓ ≤ S.length`
with decision path `decs` if `decs` is valid on `S.take ℓ` and `cfg` equals
`runDecisions (S.take ℓ) decs clq`. -/
def InSearchTree [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) : Prop :=
  ∃ (ℓ : ℕ) (decs : List (Fin m)),
    ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
      cfg = runDecisions (S.take ℓ) decs clq

/-- Definitional expansion of `InSearchTree`. -/
lemma inSearchTree_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) :
    InSearchTree clq S cfg =
      ∃ (ℓ : ℕ) (decs : List (Fin m)),
        ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
          cfg = runDecisions (S.take ℓ) decs clq := rfl

@[simp, grind =]
theorem inSearchTree_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} :
    InSearchTree clq S cfg ↔
      ∃ (ℓ : ℕ) (decs : List (Fin m)),
        ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
          cfg = runDecisions (S.take ℓ) decs clq := Iff.rfl

/-- A final (leaf) configuration in `\mathbb{T}^S(G)` occurs at full depth `S.length`. -/
def IsLeafSearchTree [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) : Prop :=
  ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq

/-- Definitional expansion of `IsLeafSearchTree`. -/
lemma isLeafSearchTree_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) :
    IsLeafSearchTree clq S cfg =
      ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq := rfl

@[simp, grind =]
theorem isLeafSearchTree_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} :
    IsLeafSearchTree clq S cfg ↔
      ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq := Iff.rfl

/-- Every leaf in `\mathbb{T}^S(G)` belongs to `\mathbb{T}^S(G)`. -/
theorem IsLeafSearchTree.inSearchTree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {S : List V} {cfg : Fin m → Finset V} (h : IsLeafSearchTree clq S cfg) :
    InSearchTree clq S cfg := by
  obtain ⟨decs, hval, rfl⟩ := h
  exact ⟨S.length, decs, le_rfl, by simpa using hval, by simp⟩

/-- Along any prefix `vs` of `S` with `vs.Nodup` and valid `decs`, each vertex `vs[r]` lies in
`runDecisions (vs.take r) (decs.take r) clq decs[r]`, so every step is a `DecisionStep`. -/
theorem decisionStep_along_valid [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {vs : List V}
    (hnodup : vs.Nodup) {decs : List (Fin m)} (hval : ValidDecisions clq vs decs)
    {r : ℕ} (hr : r < vs.length) :
    DecisionStep vs[r] (decs[r]'(hval.length_eq ▸ hr))
      (runDecisions (vs.take r) (decs.take r) clq)
      (runDecisions (vs.take (r + 1)) (decs.take (r + 1)) clq) := by
  have hlen := hval.length_eq
  have hr_dec : r < decs.length := hlen ▸ hr
  have htake_v : vs.take (r + 1) = vs.take r ++ [vs[r]] := List.take_succ_eq_append_getElem hr
  have htake_d : decs.take (r + 1) = decs.take r ++ [decs[r]] :=
    List.take_succ_eq_append_getElem hr_dec
  have htake_len : (vs.take r).length = (decs.take r).length := by
    simp [List.length_take, hlen]
  have hnot : vs[r] ∉ vs.take r := by
    intro hmem
    obtain ⟨k, hk_lt, hkeq⟩ := List.getElem_of_mem hmem
    have hlt_take : k < min r vs.length := by simpa [List.length_take] using hk_lt
    have hk_r : k < r := lt_of_lt_of_le hlt_take (min_le_left _ _)
    have hk_vs : k < vs.length := hk_r.trans hr
    rw [List.getElem_take] at hkeq
    have hk_eq_r : (⟨k, hk_vs⟩ : Fin vs.length) = ⟨r, hr⟩ :=
      (List.Nodup.get_inj_iff hnodup).mp (by exact hkeq)
    have hkr : k = r := congrArg Fin.val hk_eq_r
    omega
  have hv_mem_init : vs[r] ∈ clq decs[r] := by
    rw [← mem_cliquesOfVertex_iff]
    exact (List.forall₂_iff_get.mp hval).2 r hr hr_dec
  have hv_mem_cur : vs[r] ∈ runDecisions (vs.take r) (decs.take r) clq decs[r] := by
    rw [mem_runDecisions_of_notMem (decs.take r) clq hnot decs[r]]
    exact hv_mem_init
  refine ⟨hv_mem_cur, ?_⟩
  rw [htake_v, htake_d, runDecisions_append htake_len clq, runDecisions_cons, runDecisions_nil]

/-- Every configuration in `\mathbb{T}^S(G)` is a valid `IsConfiguration G clq cfg`. -/
theorem InSearchTree.isConfiguration [Finite V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V} (hS : S.Nodup)
    {cfg : Fin m → Finset V} (hcfg : InSearchTree clq S cfg) :
    IsConfiguration G clq cfg := by
  obtain ⟨ℓ, decs, _, hval, rfl⟩ := hcfg
  have hsub : ∀ k : Fin m, runDecisions (S.take ℓ) decs clq k ⊆ clq k :=
    fun k ↦ runDecisions_subset (S.take ℓ) decs clq k
  refine ⟨fun k ↦ ?_, fun v ↦ ?_, hsub⟩
  · by_cases hne : (runDecisions (S.take ℓ) decs clq k).Nonempty
    · right
      exact ((hclq.isMaximalClique k).2.prop).subset (Finset.coe_subset.mpr (hsub k))
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  · by_cases hv : v ∈ S.take ℓ
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
      have hnodup_take : (S.take ℓ).Nodup := hS.take
      have hlen : (S.take ℓ).length = decs.length := hval.length_eq
      have hinit : (S.take ℓ)[r] ∈ clq (decs[r]'(hlen ▸ hr)) := by
        rw [← mem_cliquesOfVertex_iff]
        exact (List.forall₂_iff_get.mp hval).2 r hr (hlen ▸ hr)
      refine ⟨decs[r]'(hlen ▸ hr), ?_⟩
      exact (mem_runDecisions_iff_of_nodup hnodup_take hlen clq (r := ⟨r, hr⟩) hinit _).mpr rfl
    · obtain ⟨M, hM, hvM⟩ := exists_maximalClique_mem (G := G) v
      obtain ⟨k, hk⟩ := (hclq.2 M).mpr hM
      refine ⟨k, (mem_runDecisions_of_notMem decs clq hv k).mpr (hk ▸ hvM)⟩

/-- Every leaf of `\mathbb{T}^S(G)` has pairwise disjoint components across indices `Fin m`, and
hence belongs to `\Pi_{cp}(G)`. -/
theorem IsLeafSearchTree.isPairwiseDisjointCfg [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} (hS : IsSharedVertList clq S)
    {cfg : Fin m → Finset V} (hcfg : IsLeafSearchTree clq S cfg) :
    IsPairwiseDisjointCfg cfg := by
  obtain ⟨decs, hval, rfl⟩ := hcfg
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  have hsub_i : v ∈ clq i := runDecisions_subset S decs clq i hvi
  have hsub_j : v ∈ clq j := runDecisions_subset S decs clq j hvj
  have hcard_gt : 1 < cliqueMult clq v := by
    rw [cliqueMult_def]
    exact Finset.one_lt_card.mpr
      ⟨i, mem_cliquesOfVertex_iff.mpr hsub_i, j, mem_cliquesOfVertex_iff.mpr hsub_j, hij⟩
  have hvS : v ∈ S := (hS.2 v).mpr hcard_gt
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hvS
  have hlen := hval.length_eq
  have hinit : S[r] ∈ clq (decs[r]'(hlen ▸ hr)) := by
    rw [← mem_cliquesOfVertex_iff]
    exact (List.forall₂_iff_get.mp hval).2 r hr (hlen ▸ hr)
  have hi_eq : i = decs[r]'(hlen ▸ hr) :=
    (mem_runDecisions_iff_of_nodup hS.1 hlen clq (r := ⟨r, hr⟩) hinit i).mp hvi
  have hj_eq : j = decs[r]'(hlen ▸ hr) :=
    (mem_runDecisions_iff_of_nodup hS.1 hlen clq (r := ⟨r, hr⟩) hinit j).mp hvj
  exact hij (hi_eq.trans hj_eq.symm)

/-- Every leaf configuration in `\mathbb{T}^S(G)` represents a clique-partition (`inPiCP`). -/
theorem IsLeafSearchTree.inPiCP [Finite V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {cfg : Fin m → Finset V} (hcfg : IsLeafSearchTree clq S cfg) :
    inPiCP G clq cfg :=
  inPiCP_of_isConfiguration_pairwiseDisjoint
    (hcfg.inSearchTree.isConfiguration hclq hS.1)
    (hcfg.isPairwiseDisjointCfg hS)

/-- Path uniqueness in `\mathbb{T}^S(G)`: if two valid paths from `clq` reach the same
configuration, then they have the same depth and identical decision lists `decs₁ = decs₂`. -/
theorem validDecisions_runDecisions_injective [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {S : List V} (hS : IsSharedVertList clq S) {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁ ≤ S.length)
    (hℓ₂ : ℓ₂ ≤ S.length) {decs₁ decs₂ : List (Fin m)}
    (hval₁ : ValidDecisions clq (S.take ℓ₁) decs₁)
    (hval₂ : ValidDecisions clq (S.take ℓ₂) decs₂)
    (heq : runDecisions (S.take ℓ₁) decs₁ clq = runDecisions (S.take ℓ₂) decs₂ clq) :
    ℓ₁ = ℓ₂ ∧ decs₁ = decs₂ := by
  have hlen₁ : decs₁.length = ℓ₁ := by rw [← hval₁.length_eq, List.length_take, min_eq_left hℓ₁]
  have hlen₂ : decs₂.length = ℓ₂ := by rw [← hval₂.length_eq, List.length_take, min_eq_left hℓ₂]
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    by_contra hne
    suffices hlt_absurd : ∀ a b : ℕ, ∀ da db : List (Fin m), a ≤ S.length → b ≤ S.length →
        ValidDecisions clq (S.take a) da → ValidDecisions clq (S.take b) db →
        runDecisions (S.take a) da clq = runDecisions (S.take b) db clq → a < b → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_absurd ℓ₁ ℓ₂ decs₁ decs₂ hℓ₁ hℓ₂ hval₁ hval₂ heq hlt
      · exact hlt_absurd ℓ₂ ℓ₁ decs₂ decs₁ hℓ₂ hℓ₁ hval₂ hval₁ heq.symm hgt
    intro a b da db _ hb hva hvb hab hlt
    have ha_lt : a < S.length := lt_of_lt_of_le hlt hb
    let v := S[a]
    have hv_not_a : v ∉ S.take a := by
      intro hmem
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
      have hk_lt : k < a := lt_of_lt_of_le (by simpa [List.length_take] using hk) (min_le_left _ _)
      have hk_S : k < S.length := hk_lt.trans ha_lt
      rw [List.getElem_take] at hkeq
      have hkeq' : (⟨k, hk_S⟩ : Fin S.length) = ⟨a, ha_lt⟩ :=
        (List.Nodup.get_inj_iff hS.1).mp (by exact hkeq)
      have hka : k = a := congrArg Fin.val hkeq'
      omega
    have hvS : v ∈ S := List.getElem_mem ha_lt
    have hv_mult : 1 < (cliquesOfVertex clq v).card := by
      rw [← cliqueMult_def]
      exact (hS.2 v).mp hvS
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hv_mult
    have hvi_a : v ∈ runDecisions (S.take a) da clq i :=
      (mem_runDecisions_of_notMem da clq hv_not_a i).mpr (mem_cliquesOfVertex_iff.mp hi)
    have hvj_a : v ∈ runDecisions (S.take a) da clq j :=
      (mem_runDecisions_of_notMem da clq hv_not_a j).mpr (mem_cliquesOfVertex_iff.mp hj)
    have ha_take_b : a < (S.take b).length := by
      rw [List.length_take, min_eq_left hb]; exact hlt
    have hval_take_b := hvb.length_eq
    have hv_take_b : (S.take b)[a] = v := List.getElem_take
    have hv_init_b : (S.take b)[a] ∈ clq (db[a]'(hval_take_b ▸ ha_take_b)) := by
      rw [← mem_cliquesOfVertex_iff]
      exact (List.forall₂_iff_get.mp hvb).2 a ha_take_b (hval_take_b ▸ ha_take_b)
    have hvi_b : v ∈ runDecisions (S.take b) db clq i := hab ▸ hvi_a
    have hvj_b : v ∈ runDecisions (S.take b) db clq j := hab ▸ hvj_a
    have hi_eq :=
      (mem_runDecisions_iff_of_nodup hS.1.take hval_take_b clq (r := ⟨a, ha_take_b⟩) hv_init_b i).mp
        (hv_take_b.symm ▸ hvi_b)
    have hj_eq :=
      (mem_runDecisions_iff_of_nodup hS.1.take hval_take_b clq (r := ⟨a, ha_take_b⟩) hv_init_b j).mp
        (hv_take_b.symm ▸ hvj_b)
    exact hij (hi_eq.trans hj_eq.symm)
  subst hℓ_eq
  refine ⟨rfl, List.ext_get (hlen₁.trans hlen₂.symm) fun r hr₁ hr₂ ↦ ?_⟩
  have hr_take : r < (S.take ℓ₁).length := hval₁.length_eq.symm ▸ hr₁
  have hv_init₁ : (S.take ℓ₁)[r] ∈ clq decs₁[r] := by
    rw [← mem_cliquesOfVertex_iff]
    exact (List.forall₂_iff_get.mp hval₁).2 r hr_take hr₁
  have hv_init₂ : (S.take ℓ₁)[r] ∈ clq decs₂[r] := by
    rw [← mem_cliquesOfVertex_iff]
    exact (List.forall₂_iff_get.mp hval₂).2 r hr_take hr₂
  have hmem₁ : (S.take ℓ₁)[r] ∈ runDecisions (S.take ℓ₁) decs₁ clq decs₁[r] :=
    (mem_runDecisions_iff_of_nodup hS.1.take hval₁.length_eq clq (r := ⟨r, hr_take⟩) hv_init₁
      decs₁[r]).mpr rfl
  have hmem₂ : (S.take ℓ₁)[r] ∈ runDecisions (S.take ℓ₁) decs₂ clq decs₁[r] := heq ▸ hmem₁
  exact (mem_runDecisions_iff_of_nodup hS.1.take hval₂.length_eq clq (r := ⟨r, hr_take⟩) hv_init₂
    decs₁[r]).mp hmem₂

/-- Every configuration in `\mathbb{T}^S(G)` has a unique depth and decision sequence `δ(cfg)`. -/
theorem InSearchTree.existsUnique_decisions [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {S : List V} (hS : IsSharedVertList clq S) {cfg : Fin m → Finset V}
    (hcfg : InSearchTree clq S cfg) :
    ∃! p : ℕ × List (Fin m), p.1 ≤ S.length ∧ ValidDecisions clq (S.take p.1) p.2 ∧
      cfg = runDecisions (S.take p.1) p.2 clq := by
  obtain ⟨ℓ, decs, hℓ, hval, rfl⟩ := hcfg
  refine ⟨(ℓ, decs), ⟨hℓ, hval, rfl⟩, ?_⟩
  rintro ⟨ℓ', decs'⟩ ⟨hℓ', hval', heq⟩
  obtain ⟨h1, h2⟩ := validDecisions_runDecisions_injective hS hℓ' hℓ hval' hval heq.symm
  exact Prod.ext h1 h2

/-- Descendant nonemptiness along valid decision paths: if a node at depth `ℓ₁` has decision list
`decs₁`, then every descendant configuration at depth `ℓ₂ ≥ ℓ₁` (including itself) has a nonempty
`i`-component for all `i ∈ rigidCliques clq` and all `i ∈ decs₁`. -/
theorem lemma2_nonempty_of_mem_rgd_or_decisions [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {S : List V} (hS : IsSharedVertList clq S) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (hℓ₂ : ℓ₂ ≤ S.length)
    {decs₁ decs₂ : List (Fin m)} (hval₁ : ValidDecisions clq (S.take ℓ₁) decs₁)
    (hval₂ : ValidDecisions clq (S.take ℓ₂) decs₂) (hpref : decs₁ <+: decs₂) {i : Fin m}
    (hi : i ∈ rigidCliques clq ∨ i ∈ decs₁) :
    (runDecisions (S.take ℓ₂) decs₂ clq i).Nonempty := by
  rcases hi with hrgd | hdec
  · obtain ⟨v, hv⟩ := mem_rigidCliques_iff.mp hrgd
    have hv_in_i : v ∈ clq i := by
      rw [← mem_cliquesOfVertex_iff, hv]
      exact Finset.mem_singleton_self i
    have hv_mult : cliqueMult clq v = 1 := by
      rw [cliqueMult_def, hv, Finset.card_singleton]
    have hv_notS : v ∉ S := fun hmem ↦ by
      have hgt := (hS.2 v).mp hmem
      omega
    have hv_not_take : v ∉ S.take ℓ₂ := fun hmem ↦ hv_notS (List.mem_of_mem_take hmem)
    exact ⟨v, (mem_runDecisions_of_notMem decs₂ clq hv_not_take i).mpr hv_in_i⟩
  · obtain ⟨r, hr_dec₁, rfl⟩ := List.getElem_of_mem hdec
    have hlen₁ := hval₁.length_eq
    have hr_take₁ : r < (S.take ℓ₁).length := hlen₁ ▸ hr_dec₁
    have hr_ℓ₁ : r < ℓ₁ := lt_of_lt_of_le (by simpa [List.length_take] using hr_take₁)
      (min_le_left _ _)
    have hr_ℓ₂ : r < ℓ₂ := lt_of_lt_of_le hr_ℓ₁ hℓ
    have hr_take₂ : r < (S.take ℓ₂).length := by
      rw [List.length_take, min_eq_left hℓ₂]; exact hr_ℓ₂
    have hlen₂ := hval₂.length_eq
    have hpref_get : decs₁[r] = decs₂[r]'(hlen₂ ▸ hr_take₂) :=
      List.IsPrefix.getElem hpref hr_dec₁
    have hS_get : (S.take ℓ₂)[r] = (S.take ℓ₁)[r] := by
      rw [List.getElem_take, List.getElem_take]
    have hv_init : (S.take ℓ₂)[r] ∈ clq (decs₂[r]'(hlen₂ ▸ hr_take₂)) := by
      rw [hS_get, ← hpref_get, ← mem_cliquesOfVertex_iff]
      exact (List.forall₂_iff_get.mp hval₁).2 r hr_take₁ hr_dec₁
    refine ⟨(S.take ℓ₂)[r], ?_⟩
    rw [hpref_get]
    exact (mem_runDecisions_iff_of_nodup hS.1.take hlen₂ clq (r := ⟨r, hr_take₂⟩) hv_init
      _).mpr rfl

/-- Auxiliary implication showing that every configuration in `\Pi_{mcp}(G)` with pairwise
disjoint components is a leaf of `\mathbb{T}^S(G)`. -/
theorem inPiMCP_pairwiseDisjoint_subset_leafSearchTree [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq)
    {S : List V} (hS : IsSharedVertList clq S) {cfg : Fin m → Finset V}
    (hcfg : inPiMCP G clq cfg) (hdisj : IsPairwiseDisjointCfg cfg) :
    IsLeafSearchTree clq S cfg := by
  have huniq : ∀ v : V, ∃! i : Fin m, v ∈ cfg i :=
    hcfg.1.existsUnique_mem_of_pairwiseDisjoint hdisj
  choose κ hκ_spec using huniq
  have hκ_mem : ∀ v : V, v ∈ cfg (κ v) := fun v ↦ (hκ_spec v).1
  have hκ_unique : ∀ v : V, ∀ i : Fin m, v ∈ cfg i → i = κ v :=
    fun v i hvi ↦ (hκ_spec v).2 i hvi
  let decs : List (Fin m) := S.map κ
  have hval : ValidDecisions clq S decs := by
    rw [validDecisions_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun v _ ↦ ?_
    rw [mem_cliquesOfVertex_iff]
    exact hcfg.1.2.2 (κ v) (hκ_mem v)
  refine ⟨decs, hval, ?_⟩
  ext k v
  by_cases hvS : v ∈ S
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hvS
    have hlen := hval.length_eq
    have hinit : S[r] ∈ clq (decs[r]'(hlen ▸ hr)) := by
      rw [← mem_cliquesOfVertex_iff]
      exact (List.forall₂_iff_get.mp hval).2 r hr (hlen ▸ hr)
    have hmem := mem_runDecisions_iff_of_nodup hS.1 hlen clq (r := ⟨r, hr⟩) hinit k
    change (S[r] ∈ runDecisions S decs clq k ↔ k = decs[r]'(hlen ▸ hr)) at hmem
    rw [hmem]
    have hdec_r : decs[r]'(hlen ▸ hr) = κ S[r] := by simp [decs]
    rw [hdec_r]
    exact ⟨fun hv ↦ hκ_unique S[r] k hv, fun hk ↦ hk ▸ hκ_mem S[r]⟩
  · rw [mem_runDecisions_of_notMem decs clq hvS k]
    obtain ⟨j, hj_eq, _⟩ := existsUnique_cliquesOfVertex_of_notMem_shared hclq hS hvS
    have hmem_iff : ∀ i : Fin m, v ∈ clq i ↔ i = j := fun i ↦ by
      rw [← mem_cliquesOfVertex_iff, hj_eq, Finset.mem_singleton]
    constructor
    · intro hv_cfg
      have hj_κ : κ v = j := (hmem_iff (κ v)).mp (hcfg.1.2.2 (κ v) (hκ_mem v))
      have hi_κ : k = κ v := hκ_unique v k hv_cfg
      rw [hi_κ, hj_κ]
      exact (hmem_iff j).mpr rfl
    · intro hv_clq
      have hkj : k = j := (hmem_iff k).mp hv_clq
      have hκj : κ v = j := (hmem_iff (κ v)).mp (hcfg.1.2.2 (κ v) (hκ_mem v))
      rw [hkj, ← hκj]
      exact hκ_mem v

/-- Every configuration in `\Pi_{mcp}(G)` whose components are pairwise disjoint across indices
(`IsPairwiseDisjointCfg`) is a leaf of `\mathbb{T}^S(G)`. -/
theorem lemma3_inPiMCP_subset_leafSearchTree [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {cfg : Fin m → Finset V}
    (hcfg : inPiMCP G clq cfg) (hdisj : IsPairwiseDisjointCfg cfg) :
    IsLeafSearchTree clq S cfg :=
  inPiMCP_pairwiseDisjoint_subset_leafSearchTree hclq hS hcfg hdisj

/-- Counterexample on the 5-vertex path graph `P_5` (`0-1-2-3-4`) with maximal cliques `{0,1}`,
`{1,2}`, `{2,3}`, `{3,4}`: the configuration `cfg = [{0,1}, {2}, {2}, {3,4}]` satisfies
`inPiMCP G clq cfg` (since `cfgRepr cfg = {{0,1}, {2}, {3,4}}`), yet `cfg` is not a leaf of
`\mathbb{T}^S(G)` because vertex `2` belongs to two distinct components of `cfg`. -/
theorem lemma3_literal_counterexample :
    ∃ (m : ℕ) (G : SimpleGraph (Fin 5)) (clq : Fin m → Finset (Fin 5))
      (S : List (Fin 5)) (cfg : Fin m → Finset (Fin 5)),
      IsMaximalCliqueEnum G clq ∧ IsSharedVertList clq S ∧
        inPiMCP G clq cfg ∧ ¬ IsLeafSearchTree clq S cfg := by
  let G : SimpleGraph (Fin 5) :=
    SimpleGraph.fromRel fun a b : Fin 5 ↦ a.val + 1 = b.val
  let clq : Fin 4 → Finset (Fin 5) := fun
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2, 3}
    | 3 => {3, 4}
  let S : List (Fin 5) := [1, 2, 3]
  let cfg : Fin 4 → Finset (Fin 5) := fun
    | 0 => {0, 1}
    | 1 => {2}
    | 2 => {2}
    | 3 => {3, 4}
  have hinj : ∀ i j : Fin 4, clq i = clq j → i = j := by decide
  have hmaxBool : ∀ C : Finset (Fin 5),
      (∃ i : Fin 4, clq i = C) ↔
        (C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧
          ∀ x : Fin 5, x ∉ C → ∃ y ∈ C, ¬ G.Adj x y) := by decide
  have hclq : IsMaximalCliqueEnum G clq := by
    refine ⟨hinj, fun C ↦ ?_⟩
    rw [isMaximalClique_iff_forall_notMem]
    exact hmaxBool C
  have hS : IsSharedVertList clq S := by
    refine ⟨by decide, fun v ↦ ?_⟩
    have hv_dec : v ∈ S ↔
        1 < (Finset.univ.filter fun i : Fin 4 ↦ v ∈ clq i).card := by
      revert v; decide
    rw [hv_dec, cliqueMult_def, cliquesOfVertex_def]
  have hcfg1 : ∀ i : Fin 4, cfg i = ∅ ∨ ∀ x ∈ cfg i, ∀ y ∈ cfg i, x ≠ y → G.Adj x y := by decide
  have hcfg2 : ∀ v : Fin 5, ∃ i : Fin 4, v ∈ cfg i := by decide
  have hcfg3 : ∀ i : Fin 4, cfg i ⊆ clq i := by decide
  have hrepr_cov : ∀ v : Fin 5, ∃ C ∈ cfgRepr cfg, v ∈ C := fun v ↦ by
    obtain ⟨i, hvi⟩ := hcfg2 v
    exact ⟨cfg i, mem_cfgRepr_iff.mpr ⟨⟨v, hvi⟩, i, rfl⟩, hvi⟩
  have hpi : inPiMCP G clq cfg := by
    refine ⟨⟨fun i ↦ ?_, hcfg2, hcfg3⟩, ⟨⟨⟨⟨fun C hC ↦ (mem_cfgRepr_iff.mp hC).1, hrepr_cov⟩,
      fun C hC ↦ ?_⟩, ?_⟩, ?_⟩⟩
    · rcases hcfg1 i with h0 | hcl
      · exact Or.inl h0
      · exact Or.inr fun x hx y hy hxy ↦ hcl x hx y hy hxy
    · obtain ⟨_, i, rfl⟩ := mem_cfgRepr_iff.mp hC
      rcases hcfg1 i with h0 | hcl
      · exact False.elim ((mem_cfgRepr_iff.mp hC).1.ne_empty h0)
      · exact fun x hx y hy hxy ↦ hcl x hx y hy hxy
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨_, i, rfl⟩ := mem_cfgRepr_iff.mp (Finset.mem_coe.mp hC₁)
      obtain ⟨_, j, rfl⟩ := mem_cfgRepr_iff.mp (Finset.mem_coe.mp hC₂)
      have hdisj : ∀ a b : Fin 4, cfg a ≠ cfg b → Disjoint (cfg a) (cfg b) := by decide
      exact hdisj i j hne
    · intro C₁ hC₁ C₂ hC₂ hne hcl
      obtain ⟨_, i, rfl⟩ := mem_cfgRepr_iff.mp hC₁
      obtain ⟨_, j, rfl⟩ := mem_cfgRepr_iff.mp hC₂
      have hncl : ∀ a b : Fin 4, cfg a ≠ cfg b →
          ¬ ∀ x ∈ cfg a ∪ cfg b, ∀ y ∈ cfg a ∪ cfg b, x ≠ y → G.Adj x y := by decide
      apply hncl i j hne
      intro x hx y hy hxy
      exact hcl (by simpa [Finset.mem_coe] using hx) (by simpa [Finset.mem_coe] using hy) hxy
  have hnot : ¬ IsLeafSearchTree clq S cfg := by
    intro hleaf
    have hdisj := hleaf.isPairwiseDisjointCfg hS
    have h12 : Disjoint (cfg 1) (cfg 2) := hdisj 1 2 (by decide)
    exact Finset.disjoint_left.mp h12 (by simp [cfg] : (2 : Fin 5) ∈ cfg 1) (by simp [cfg])
  exact ⟨4, G, clq, S, cfg, hclq, hS, hpi, hnot⟩

/-- Every maximal clique-partition of `G` is represented by a leaf configuration in
`\mathbb{T}^S(G)`. -/
theorem corollary1_exists_leaf_repr_of_isMaximalCliquePartition [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq)
    {S : List V} (hS : IsSharedVertList clq S) {P : Finset (Finset V)}
    (hP : IsMaximalCliquePartition G P) :
    ∃ cfg : Fin m → Finset V, IsLeafSearchTree clq S cfg ∧ cfgRepr cfg = P := by
  obtain ⟨cfg, hpi, hdisj, hrepr⟩ :=
    lemma1_exists_repr_eq_of_isMaximalCliquePartition hclq hP
  exact ⟨cfg, lemma3_inPiMCP_subset_leafSearchTree hclq hS hpi hdisj, hrepr⟩

private theorem natCard_validDecisions_eq_prod {V : Type*} {m : ℕ}
    (clq : Fin m → Finset V) (vs : List V) :
    Nat.card { decs : List (Fin m) // ValidDecisions clq vs decs } =
      (vs.map (cliqueMult clq)).prod := by
  induction vs with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨⟨[], by simp⟩⟩⟩
    obtain ⟨da, ha⟩ := a; obtain ⟨db, hb⟩ := b
    simp only [validDecisions_iff, List.forall₂_nil_left_iff] at ha hb
    exact ha.trans hb.symm
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons]
    let e : { decs : List (Fin m) // ValidDecisions clq (v :: vs) decs } ≃
        (cliquesOfVertex clq v) × { decs : List (Fin m) // ValidDecisions clq vs decs } :=
      { toFun := fun ⟨d, hd⟩ ↦ match d, hd with
          | i :: ds, hds => ⟨⟨i, (List.forall₂_cons.mp hds).1⟩, ⟨ds, (List.forall₂_cons.mp hds).2⟩⟩
        invFun := fun ⟨⟨i, hi⟩, ⟨ds, hds⟩⟩ ↦ ⟨i :: ds, List.forall₂_cons.mpr ⟨hi, hds⟩⟩
        left_inv := fun ⟨d, hd⟩ ↦ match d, hd with
          | _ :: _, _ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
      ← cliqueMult_def, ih]

/-- Exact cardinality of the set of leaves in `\mathbb{T}^S(G)`:
`|Leaf(\mathbb{T}^S(G))| = ∏ v : V, cliqueMult clq v`. -/
theorem card_leafSearchTree_eq_prod [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) :
    Nat.card { cfg : Fin m → Finset V // IsLeafSearchTree clq S cfg } =
      ∏ v : V, cliqueMult clq v := by
  let leafPred := { cfg : Fin m → Finset V // IsLeafSearchTree clq S cfg }
  let e : { decs : List (Fin m) // ValidDecisions clq S decs } ≃ leafPred :=
    { toFun := fun d ↦ ⟨runDecisions S d.1 clq, ⟨d.1, d.2, rfl⟩⟩
      invFun := fun cfg ↦ ⟨Classical.choose cfg.2, (Classical.choose_spec cfg.2).1⟩
      left_inv := fun ⟨d, hd⟩ ↦ by
        have hc : IsLeafSearchTree clq S (runDecisions S d clq) := ⟨d, hd, rfl⟩
        change ⟨Classical.choose hc, _⟩ =
          (⟨d, hd⟩ : { decs : List (Fin m) // ValidDecisions clq S decs })
        have hspec := Classical.choose_spec hc
        have hlen₁ : ValidDecisions clq (S.take S.length) (Classical.choose hc) := by
          simpa using hspec.1
        have hlen₂ : ValidDecisions clq (S.take S.length) d := by simpa using hd
        have heq : runDecisions (S.take S.length) (Classical.choose hc) clq =
            runDecisions (S.take S.length) d clq := by simpa using hspec.2.symm
        exact Subtype.ext (validDecisions_runDecisions_injective hS le_rfl le_rfl hlen₁ hlen₂ heq).2
      right_inv := fun ⟨cfg, hcfg⟩ ↦ Subtype.ext (Classical.choose_spec hcfg).2.symm }
  rw [← Nat.card_congr e, natCard_validDecisions_eq_prod clq S, ← List.prod_toFinset _ hS.1]
  have hsub : S.toFinset ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  intro v _ hv_not
  exact cliqueMult_eq_one_of_notMem_shared hclq hS (by simpa using hv_not)

end ConfigurationsAndSearchTree

end Papers.arxiv_2309_13800
