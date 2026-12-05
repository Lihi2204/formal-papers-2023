module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", arXiv:2311.11733 (v1),
https://arxiv.org/abs/2311.11733 (CC-BY-4.0). Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Unique, Partial Injective, and Tree-Unique Graph Colourings

Core combinatorial definitions and deterministic structural properties for Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", `arXiv:2311.11733v1`:

1. **Set-level unique colours and colour-permutation invariance**: `(f, S)`-unique vertices
   `IsUniqueVertexIn`, unique-colour vertex sets `uniqueVertexSet`, unique-colour counts
   `uniqueColorCount`, bijection with singleton colour fibres, invariance under colour bijections,
   unique proper `k`-colourability up to colour permutation `IsUniquelyKColorable`, and open versus
   closed neighbourhood comparison (`uniqueColorCount_closedNeighborSet_le_succ`).
2. **Partial `η`-injective colourings**: `IsEtaInjectiveColoring` and
   `etaInjectiveChromaticNumber` (`χ_{i,η}(G)`), attainment on finite nonempty vertex sets,
   reduction at `η = 1` to open-neighbourhood injective colourings, and deterministic minimum-degree
   lower bound.
3. **`r`-unique, conflict-free (`r = 1`), and strong injective (`r = ∞`) colourings**:
   `IsRUniqueColoring`, `rUniqueChromaticNumber` (`χ_{U,r}(G)`), `IsConflictFreeColoring`,
   `IsStrongInjectiveColoring`, `strongInjectiveChromaticNumber` (`χ_{U,∞}(G)`), the deterministic
   sandwich `χ_{U,1}(G) ≤ χ(G) ≤ χ_{U,∞}(G)`, and concrete finite graphs witnessing that neither
   converse implication holds.
4. **Tree-unique colourings and rooted nearly-regular trees**: `IsTreeUniqueColoring`,
`treeUniqueChromaticNumber` (`χ_T(G)`),
   equivalence with `SimpleGraph.Copy`, reduction for a single-edge tree `K₂` to proper colouring
   (`χ_{K₂}(G) = χ(G)`), colour-class size obstruction on induced subgraphs, and the rooted
   nearly-regular tree `rootedNearlyRegularTree` (`T_{l,t}`).

## Main declarations

- `Papers.arxiv_2311_11733.IsUniqueVertexIn`,
  `Papers.arxiv_2311_11733.uniqueVertexSet`,
  `Papers.arxiv_2311_11733.uniqueColorCount`,
  `Papers.arxiv_2311_11733.IsUniquelyKColorable`
- `Papers.arxiv_2311_11733.IsEtaInjectiveColoring`,
  `Papers.arxiv_2311_11733.etaInjectiveChromaticNumber`
- `Papers.arxiv_2311_11733.IsRUniqueColoring`,
  `Papers.arxiv_2311_11733.rUniqueChromaticNumber`,
  `Papers.arxiv_2311_11733.IsConflictFreeColoring`,
  `Papers.arxiv_2311_11733.IsStrongInjectiveColoring`,
  `Papers.arxiv_2311_11733.strongInjectiveChromaticNumber`
- `Papers.arxiv_2311_11733.IsTreeUniqueColoring`,
  `Papers.arxiv_2311_11733.treeUniqueChromaticNumber`
- `Papers.arxiv_2311_11733.RootedTreeVert`,
  `Papers.arxiv_2311_11733.rootedNearlyRegularTree`

## Source correspondence

- `con_col24.tex:389-395`, `\label{conf_def}`: `IsUniqueVertexIn`, `uniqueColorCount`,
  `IsEtaInjectiveColoring`, `etaInjectiveChromaticNumber`, `isEtaInjectiveColoring_one_iff`.
- `con_col24.tex:406-409`: `IsRUniqueColoring`, `rUniqueChromaticNumber`,
  `IsConflictFreeColoring`, `IsStrongInjectiveColoring`, `strongInjectiveChromaticNumber`,
  `rUniqueChromaticNumber_one_le_chromaticNumber`,
  `chromaticNumber_le_strongInjectiveChromaticNumber`,
  `exists_conflictFree_not_proper`, `exists_proper_not_strongInjective`.
- `con_col24.tex:494-499`, `\label{def_two}`: `IsTreeUniqueColoring`,
  `treeUniqueChromaticNumber`, `treeUniqueChromaticNumber_completeGraph_two`.
- `con_col24.tex:524-533`, `\label{fig_tree}`: `RootedTreeVert`, `rootedNearlyRegularTree`,
  `isTree_rootedNearlyRegularTree`.
-/

@[expose] public section

namespace Papers.arxiv_2311_11733

open Finset Function SimpleGraph

/-! ### 1. Unique Vertices, Colour Counts, and Colour Permutations -/

section UniqueVertices

variable {V α β : Type*}

/-- A vertex `v` is `(f, S)`-unique if `v ∈ S` and no other vertex `w ∈ S` receives the same
colour under `f`. -/
def IsUniqueVertexIn (S : Set V) (f : V → α) (v : V) : Prop :=
  v ∈ S ∧ ∀ w ∈ S, w ≠ v → f v ≠ f w

@[simp, grind =]
theorem isUniqueVertexIn_iff {S : Set V} {f : V → α} {v : V} :
    IsUniqueVertexIn S f v ↔ v ∈ S ∧ ∀ w ∈ S, w ≠ v → f v ≠ f w :=
  Iff.rfl

/-- Every vertex is uniquely coloured in its own singleton set `{v}`. -/
theorem isUniqueVertexIn_singleton (v : V) (f : V → α) :
    IsUniqueVertexIn ({v} : Set V) f v :=
  ⟨Set.mem_singleton v, fun _ hw hne ↦ absurd (Set.mem_singleton_iff.mp hw) hne⟩

/-- The subset of vertices in `S` whose colour under `f` appears with multiplicity one in `S`. -/
def uniqueVertexSet (S : Set V) (f : V → α) : Set V :=
  {v : V | IsUniqueVertexIn S f v}

@[simp, grind =]
theorem mem_uniqueVertexSet {S : Set V} {f : V → α} {v : V} :
    v ∈ uniqueVertexSet S f ↔ IsUniqueVertexIn S f v :=
  Iff.rfl

/-- Every `(f, S)`-unique vertex belongs to `S`. -/
theorem uniqueVertexSet_subset (S : Set V) (f : V → α) :
    uniqueVertexSet S f ⊆ S :=
  fun _ hv ↦ hv.1

/-- The number of vertices in `S` receiving a unique colour in `S` under `f` (equivalently, the
number of colours appearing with multiplicity one on `S`). -/
noncomputable def uniqueColorCount (S : Set V) (f : V → α) : ℕ :=
  (uniqueVertexSet S f).ncard

theorem uniqueColorCount_def (S : Set V) (f : V → α) :
    uniqueColorCount S f = (uniqueVertexSet S f).ncard :=
  rfl

@[simp]
theorem uniqueColorCount_empty (f : V → α) :
    uniqueColorCount (∅ : Set V) f = 0 := by
  have heq : uniqueVertexSet (∅ : Set V) f = ∅ := by
    ext v
    simp [IsUniqueVertexIn]
  rw [uniqueColorCount_def, heq, Set.ncard_empty]

@[simp]
theorem uniqueColorCount_singleton (v : V) (f : V → α) :
    uniqueColorCount ({v} : Set V) f = 1 := by
  have heq : uniqueVertexSet ({v} : Set V) f = {v} := by
    ext x
    simp only [mem_uniqueVertexSet, isUniqueVertexIn_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun w hw hne ↦ absurd (hw.trans hx.symm) hne⟩⟩
  rw [uniqueColorCount_def, heq, Set.ncard_singleton]

/-- On a finite set `S`, `uniqueColorCount S f` never exceeds `S.ncard`. -/
theorem uniqueColorCount_le_ncard {S : Set V} (hS : S.Finite) (f : V → α) :
    uniqueColorCount S f ≤ S.ncard :=
  Set.ncard_le_ncard (uniqueVertexSet_subset S f) hS

/-- On a `Finset`, `uniqueColorCount` equals the cardinality of the filtered `Finset` of unique
vertices. -/
theorem uniqueColorCount_coe_finset [DecidableEq V] [DecidableEq α] (S : Finset V) (f : V → α) :
    uniqueColorCount (S : Set V) f =
      #(S.filter fun v ↦ ∀ w ∈ S, w ≠ v → f v ≠ f w) := by
  rw [uniqueColorCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [IsUniqueVertexIn]

/-- On `uniqueVertexSet S f`, the colouring `f` is injective. -/
theorem injOn_uniqueVertexSet (S : Set V) (f : V → α) :
    Set.InjOn f (uniqueVertexSet S f) := by
  intro u hu v hv huv
  by_contra hne
  exact hv.2 u hu.1 hne huv.symm

/-- `uniqueColorCount S f` equals the number of colours whose fibre in `S` is a singleton. -/
theorem uniqueColorCount_eq_ncard_singleton_fibers (S : Set V) (f : V → α) :
    uniqueColorCount S f = {c : α | (S ∩ f ⁻¹' {c}).ncard = 1}.ncard := by
  have himg : f '' uniqueVertexSet S f = {c : α | (S ∩ f ⁻¹' {c}).ncard = 1} := by
    ext c
    simp only [Set.mem_image, mem_uniqueVertexSet, isUniqueVertexIn_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨hvS, hvU⟩, rfl⟩
      have hfib : S ∩ f ⁻¹' {f v} = {v} := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun ⟨hwS, hfw⟩ ↦ ?_, fun hw ↦ ?_⟩
        · by_contra hne
          exact hvU w hwS hne hfw.symm
        · subst hw
          exact ⟨hvS, rfl⟩
      rw [hfib, Set.ncard_singleton]
    · intro hcard
      obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hcard
      have hv_mem : v ∈ S ∩ f ⁻¹' {c} := hv ▸ Set.mem_singleton v
      refine ⟨v, ⟨hv_mem.1, fun w hwS hne hfv ↦ hne ?_⟩, hv_mem.2⟩
      have hw_mem : w ∈ S ∩ f ⁻¹' {c} := ⟨hwS, hfv.symm.trans hv_mem.2⟩
      rw [hv] at hw_mem
      exact hw_mem
  rw [uniqueColorCount_def, ← himg]
  exact ((injOn_uniqueVertexSet S f).ncard_image).symm

/-- When coloured by a finite palette `α`, `uniqueColorCount S f` is at most `Fintype.card α`. -/
theorem uniqueColorCount_le_card_colors (S : Set V) [Fintype α] (f : V → α) :
    uniqueColorCount S f ≤ Fintype.card α := by
  calc
    uniqueColorCount S f = (f '' uniqueVertexSet S f).ncard :=
      ((injOn_uniqueVertexSet S f).ncard_image).symm
    _ ≤ (Set.univ : Set α).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = Fintype.card α := by simp

/-- If `f` is injective on `S`, every vertex of `S` receives a unique colour in `S`. -/
theorem uniqueVertexSet_eq_of_injOn {S : Set V} {f : V → α} (hinj : Set.InjOn f S) :
    uniqueVertexSet S f = S := by
  ext v
  simp only [mem_uniqueVertexSet, isUniqueVertexIn_iff]
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun w hw hne hfv ↦ hne (hinj hw hv hfv.symm)⟩⟩

/-- An injective colouring on `S` attains `uniqueColorCount S f = S.ncard`. -/
theorem uniqueColorCount_eq_ncard_of_injOn {S : Set V} {f : V → α}
    (hinj : Set.InjOn f S) : uniqueColorCount S f = S.ncard := by
  rw [uniqueColorCount_def, uniqueVertexSet_eq_of_injOn hinj]

/-- Post-composing a colouring with an injective palette map preserves `(f, S)`-uniqueness. -/
theorem isUniqueVertexIn_comp_of_injective {S : Set V} {f : V → α} {g : α → β}
    (hg : Injective g) {v : V} :
    IsUniqueVertexIn S (g ∘ f) v ↔ IsUniqueVertexIn S f v := by
  simp only [isUniqueVertexIn_iff, Function.comp_apply, hg.ne_iff]

/-- Permuting or relabelling colours via an equivalence preserves `uniqueColorCount`. -/
@[simp]
theorem uniqueColorCount_equiv_comp (S : Set V) (f : V → α) (e : α ≃ β) :
    uniqueColorCount S (e ∘ f) = uniqueColorCount S f := by
  have heq : uniqueVertexSet S (e ∘ f) = uniqueVertexSet S f := by
    ext v
    exact isUniqueVertexIn_comp_of_injective e.injective
  rw [uniqueColorCount_def, uniqueColorCount_def, heq]

/-- Removing a single element `u` from a finite set `insert u S` reduces `uniqueColorCount` by at
most `1`: every vertex in `S` that was unique in `insert u S` remains unique in `S`. -/
theorem uniqueColorCount_insert_le_succ {S : Set V} (hS : S.Finite) (u : V) (f : V → α) :
    uniqueColorCount (insert u S) f ≤ uniqueColorCount S f + 1 := by
  have hsub : uniqueVertexSet (insert u S) f ⊆ insert u (uniqueVertexSet S f) := by
    intro v hv
    rcases hv.1 with hvu | hvS
    · subst hvu
      exact Set.mem_insert v _
    · right
      exact ⟨hvS, fun w hwS hne ↦ hv.2 w (Set.mem_insert_of_mem u hwS) hne⟩
  have hfin : (insert u (uniqueVertexSet S f)).Finite :=
    (hS.subset (uniqueVertexSet_subset S f)).insert u
  calc
    uniqueColorCount (insert u S) f ≤ (insert u (uniqueVertexSet S f)).ncard :=
      Set.ncard_le_ncard hsub hfin
    _ ≤ (uniqueVertexSet S f).ncard + 1 := Set.ncard_insert_le u _
    _ = uniqueColorCount S f + 1 := rfl

/-- A simple graph `G` is uniquely properly `k`-colourable up to colour permutation if `G` admits
a surjective proper `Fin k`-colouring and every two proper `Fin k`-colourings differ by a colour
permutation `σ : Equiv.Perm (Fin k)`. -/
def IsUniquelyKColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  (∃ C : G.Coloring (Fin k), Surjective C) ∧
    ∀ C₁ C₂ : G.Coloring (Fin k), ∃ σ : Equiv.Perm (Fin k), ∀ v : V, C₂ v = σ (C₁ v)

@[simp]
theorem isUniquelyKColorable_iff {G : SimpleGraph V} {k : ℕ} :
    IsUniquelyKColorable G k ↔
      (∃ C : G.Coloring (Fin k), Surjective C) ∧
        ∀ C₁ C₂ : G.Coloring (Fin k), ∃ σ : Equiv.Perm (Fin k), ∀ v : V, C₂ v = σ (C₁ v) :=
  Iff.rfl

/-- The complete graph `K_n` on `Fin n` is uniquely `n`-colourable up to colour permutation. -/
theorem isUniquelyKColorable_top (n : ℕ) :
    IsUniquelyKColorable (⊤ : SimpleGraph (Fin n)) n := by
  refine ⟨⟨Coloring.mk id (fun {_ _} h ↦ h), surjective_id⟩, fun C₁ C₂ ↦ ?_⟩
  have hinj₁ : Injective C₁ := fun u v huv ↦ by
    by_contra hne
    exact C₁.valid hne huv
  have hinj₂ : Injective C₂ := fun u v huv ↦ by
    by_contra hne
    exact C₂.valid hne huv
  let e₁ : Fin n ≃ Fin n := Equiv.ofBijective C₁ ((Finite.injective_iff_bijective).mp hinj₁)
  let e₂ : Fin n ≃ Fin n := Equiv.ofBijective C₂ ((Finite.injective_iff_bijective).mp hinj₂)
  refine ⟨e₁.symm.trans e₂, fun v ↦ ?_⟩
  simp [e₁, e₂]

end UniqueVertices

/-! ### 2. Partial `η`-Injective Colourings -/

section EtaInjective

variable {V α β : Type*}

/-- An `η`-injective colouring of `G` assigns colours so that for every
vertex `u`, at least a fraction `η` of the vertices in the open neighbourhood `G.neighborSet u`
receive unique colours in `G.neighborSet u`. -/
def IsEtaInjectiveColoring (G : SimpleGraph V) (η : ℝ) (f : V → α) : Prop :=
  ∀ u : V, η * ((G.neighborSet u).ncard : ℝ) ≤ (uniqueColorCount (G.neighborSet u) f : ℝ)

@[simp, grind =]
theorem isEtaInjectiveColoring_iff {G : SimpleGraph V} {η : ℝ} {f : V → α} :
    IsEtaInjectiveColoring G η f ↔
      ∀ u : V, η * ((G.neighborSet u).ncard : ℝ) ≤ (uniqueColorCount (G.neighborSet u) f : ℝ) :=
  Iff.rfl

/-- Relabelling colours along an equivalence preserves `IsEtaInjectiveColoring`. -/
theorem isEtaInjectiveColoring_equiv_comp {G : SimpleGraph V} {η : ℝ} {f : V → α} (e : α ≃ β) :
    IsEtaInjectiveColoring G η (e ∘ f) ↔ IsEtaInjectiveColoring G η f := by
  simp only [isEtaInjectiveColoring_iff, uniqueColorCount_equiv_comp]

/-- Monotonicity of `IsEtaInjectiveColoring` in the uniqueness fraction `η`. -/
theorem IsEtaInjectiveColoring.anti_eta {G : SimpleGraph V} {η₁ η₂ : ℝ} {f : V → α}
    (hle : η₁ ≤ η₂) (hf : IsEtaInjectiveColoring G η₂ f) :
    IsEtaInjectiveColoring G η₁ f := fun u ↦
  (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans (hf u)

/-- Any globally injective vertex colouring is `η`-injective whenever `η ≤ 1`. -/
theorem isEtaInjectiveColoring_of_injective {G : SimpleGraph V} {η : ℝ} (hη : η ≤ 1)
    {f : V → α} (hf : Injective f) : IsEtaInjectiveColoring G η f := by
  intro u
  rw [uniqueColorCount_eq_ncard_of_injOn hf.injOn]
  nlinarith [Nat.cast_nonneg (α := ℝ) (G.neighborSet u).ncard]

/-- At `η = 1` on a finite graph, `IsEtaInjectiveColoring G 1 f` is equivalent to the classical
open-neighbourhood injective colouring condition (`Set.InjOn f (G.neighborSet u)` for all `u`). -/
theorem isEtaInjectiveColoring_one_iff [Finite V] {G : SimpleGraph V} {f : V → α} :
    IsEtaInjectiveColoring G 1 f ↔ ∀ u : V, Set.InjOn f (G.neighborSet u) := by
  constructor
  · intro hf u x hx y hy hxy
    by_contra hne
    have hfin : (G.neighborSet u).Finite := Set.toFinite _
    have hle : ((G.neighborSet u).ncard : ℝ) ≤ (uniqueColorCount (G.neighborSet u) f : ℝ) := by
      simpa using hf u
    have hcard_eq : uniqueColorCount (G.neighborSet u) f = (G.neighborSet u).ncard :=
      le_antisymm (uniqueColorCount_le_ncard hfin f) (Nat.cast_le.mp hle)
    have hset_eq : uniqueVertexSet (G.neighborSet u) f = G.neighborSet u :=
      Set.eq_of_subset_of_ncard_le (uniqueVertexSet_subset _ _) (hcard_eq.symm.le) hfin
    have hxU : x ∈ uniqueVertexSet (G.neighborSet u) f := hset_eq.symm ▸ hx
    exact hxU.2 y hy (Ne.symm hne) hxy
  · intro hinj u
    rw [one_mul, uniqueColorCount_eq_ncard_of_injOn (hinj u)]

/-- The `η`-injective chromatic number `χ_{i,η}(G)`: the minimum number of
colours `k ≥ 1` required for an `η`-injective `k`-colouring of `G`. -/
noncomputable def etaInjectiveChromaticNumber (G : SimpleGraph V) (η : ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsEtaInjectiveColoring G η f}

theorem etaInjectiveChromaticNumber_def (G : SimpleGraph V) (η : ℝ) :
    etaInjectiveChromaticNumber G η =
      sInf {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsEtaInjectiveColoring G η f} :=
  rfl

/-- On a finite nonempty graph with `η ≤ 1`, the set of admissible `η`-injective palette sizes is
nonempty because colouring all vertices distinctly uses `Fintype.card V ≥ 1` colours. -/
theorem exists_isEtaInjectiveColoring_card [Fintype V] [Nonempty V] (G : SimpleGraph V) {η : ℝ}
    (hη : η ≤ 1) :
    1 ≤ Fintype.card V ∧
      ∃ f : V → Fin (Fintype.card V), IsEtaInjectiveColoring G η f :=
  ⟨Fintype.card_pos, ⟨Fintype.equivFin V,
    isEtaInjectiveColoring_of_injective hη (Fintype.equivFin V).injective⟩⟩

/-- Upper bound `χ_{i,η}(G) ≤ k` from an explicit `η`-injective `k`-colouring (`k ≥ 1`). -/
theorem etaInjectiveChromaticNumber_le_of_coloring {G : SimpleGraph V} {η : ℝ} {k : ℕ}
    (hk : 1 ≤ k) {f : V → Fin k} (hf : IsEtaInjectiveColoring G η f) :
    etaInjectiveChromaticNumber G η ≤ k :=
  Nat.sInf_le ⟨hk, f, hf⟩

/-- On a finite nonempty graph with `η ≤ 1`, `χ_{i,η}(G)` is attained by an explicit
`η`-injective colouring into `Fin (etaInjectiveChromaticNumber G η)` and satisfies
`1 ≤ χ_{i,η}(G) ≤ Fintype.card V`. -/
theorem etaInjectiveChromaticNumber_spec [Fintype V] [Nonempty V] (G : SimpleGraph V) {η : ℝ}
    (hη : η ≤ 1) :
    1 ≤ etaInjectiveChromaticNumber G η ∧
      etaInjectiveChromaticNumber G η ≤ Fintype.card V ∧
      ∃ f : V → Fin (etaInjectiveChromaticNumber G η), IsEtaInjectiveColoring G η f := by
  have hex : Fintype.card V ∈
      {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsEtaInjectiveColoring G η f} :=
    exists_isEtaInjectiveColoring_card G hη
  obtain ⟨hk, f, hf⟩ := Nat.sInf_mem ⟨Fintype.card V, hex⟩
  exact ⟨hk, Nat.sInf_le hex, f, hf⟩

/-- Deterministic degree lower bound: for every vertex `u` on a finite nonempty graph with `η ≤ 1`,
`η * |N(u)| ≤ χ_{i,η}(G)`. -/
theorem mul_neighborSet_ncard_le_etaInjectiveChromaticNumber [Finite V] [Nonempty V]
    (G : SimpleGraph V) {η : ℝ} (hη : η ≤ 1) (u : V) :
    η * ((G.neighborSet u).ncard : ℝ) ≤ (etaInjectiveChromaticNumber G η : ℝ) := by
  cases nonempty_fintype V
  obtain ⟨_, _, f, hf⟩ := etaInjectiveChromaticNumber_spec G hη
  have hle : uniqueColorCount (G.neighborSet u) f ≤ etaInjectiveChromaticNumber G η := by
    simpa using uniqueColorCount_le_card_colors (G.neighborSet u) f
  exact (hf u).trans (Nat.cast_le.mpr hle)

end EtaInjective

/-! ### 3. `r`-Unique, Conflict-Free (`r = 1`), and Strong Injective (`r = ∞`) Colourings -/

section RUnique

variable {V α β : Type*}

/-- Closed neighbourhood `N(u) ∪ {u}` of a vertex `u` in `G`. -/
def closedNeighborSet (G : SimpleGraph V) (u : V) : Set V :=
  insert u (G.neighborSet u)

@[simp, grind =]
theorem mem_closedNeighborSet {G : SimpleGraph V} {u v : V} :
    v ∈ closedNeighborSet G u ↔ v = u ∨ G.Adj u v :=
  Iff.rfl

@[simp]
theorem closedNeighborSet_ncard [Finite V] (G : SimpleGraph V) (u : V) :
    (closedNeighborSet G u).ncard = (G.neighborSet u).ncard + 1 :=
  Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)

/-- Comparing unique colours between the closed neighbourhood `N(u) ∪ {u}` and open neighbourhood
`N(u)`: removing `u` reduces `uniqueColorCount` by at most `1`. -/
theorem uniqueColorCount_closedNeighborSet_le_succ [Finite V] (G : SimpleGraph V) (u : V)
    (f : V → α) :
    uniqueColorCount (closedNeighborSet G u) f ≤ uniqueColorCount (G.neighborSet u) f + 1 :=
  uniqueColorCount_insert_le_succ (Set.toFinite _) u f

/-- An `r`-unique colouring of `G` assigns colours so that every closed neighbourhood
`N(u) ∪ {u}` contains at least `min(r, d(u) + 1)` unique colours. -/
def IsRUniqueColoring (G : SimpleGraph V) (r : ℝ) (f : V → α) : Prop :=
  ∀ u : V, min r (((G.neighborSet u).ncard + 1 : ℕ) : ℝ) ≤
    (uniqueColorCount (closedNeighborSet G u) f : ℝ)

@[simp, grind =]
theorem isRUniqueColoring_iff {G : SimpleGraph V} {r : ℝ} {f : V → α} :
    IsRUniqueColoring G r f ↔
      ∀ u : V, min r (((G.neighborSet u).ncard + 1 : ℕ) : ℝ) ≤
        (uniqueColorCount (closedNeighborSet G u) f : ℝ) :=
  Iff.rfl

/-- Relabelling colours along an equivalence preserves `IsRUniqueColoring`. -/
theorem isRUniqueColoring_equiv_comp {G : SimpleGraph V} {r : ℝ} {f : V → α} (e : α ≃ β) :
    IsRUniqueColoring G r (e ∘ f) ↔ IsRUniqueColoring G r f := by
  simp only [isRUniqueColoring_iff, uniqueColorCount_equiv_comp]

/-- Monotonicity of `IsRUniqueColoring` in the parameter `r`. -/
theorem IsRUniqueColoring.anti_r {G : SimpleGraph V} {r₁ r₂ : ℝ} {f : V → α}
    (hle : r₁ ≤ r₂) (hf : IsRUniqueColoring G r₂ f) :
    IsRUniqueColoring G r₁ f := fun u ↦
  (min_le_min_right _ hle).trans (hf u)

/-- Any globally injective colouring on a finite vertex set is `r`-unique for every `r : ℝ`. -/
theorem isRUniqueColoring_of_injective [Finite V] (G : SimpleGraph V) (r : ℝ) {f : V → α}
    (hf : Injective f) : IsRUniqueColoring G r f := by
  intro u
  rw [uniqueColorCount_eq_ncard_of_injOn hf.injOn, closedNeighborSet_ncard]
  exact min_le_right _ _

/-- The `r`-unique chromatic number `χ_{U,r}(G)`: the minimum number of colours `k ≥ 1` required
for an `r`-unique `k`-colouring of `G`. -/
noncomputable def rUniqueChromaticNumber (G : SimpleGraph V) (r : ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsRUniqueColoring G r f}

theorem rUniqueChromaticNumber_def (G : SimpleGraph V) (r : ℝ) :
    rUniqueChromaticNumber G r =
      sInf {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsRUniqueColoring G r f} :=
  rfl

/-- Upper bound `χ_{U,r}(G) ≤ k` from an explicit `r`-unique `k`-colouring (`k ≥ 1`). -/
theorem rUniqueChromaticNumber_le_of_coloring {G : SimpleGraph V} {r : ℝ} {k : ℕ}
    (hk : 1 ≤ k) {f : V → Fin k} (hf : IsRUniqueColoring G r f) :
    rUniqueChromaticNumber G r ≤ k :=
  Nat.sInf_le ⟨hk, f, hf⟩

/-- On a finite nonempty graph, `χ_{U,r}(G)` is attained and satisfies
`1 ≤ χ_{U,r}(G) ≤ Fintype.card V`. -/
theorem rUniqueChromaticNumber_spec [Fintype V] [Nonempty V] (G : SimpleGraph V) (r : ℝ) :
    1 ≤ rUniqueChromaticNumber G r ∧
      rUniqueChromaticNumber G r ≤ Fintype.card V ∧
      ∃ f : V → Fin (rUniqueChromaticNumber G r), IsRUniqueColoring G r f := by
  have hex : Fintype.card V ∈
      {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsRUniqueColoring G r f} :=
    ⟨Fintype.card_pos, Fintype.equivFin V,
      isRUniqueColoring_of_injective G r (Fintype.equivFin V).injective⟩
  obtain ⟨hk, f, hf⟩ := Nat.sInf_mem ⟨Fintype.card V, hex⟩
  exact ⟨hk, Nat.sInf_le hex, f, hf⟩

/-- Deterministic lower bound: if some vertex `u` has closed-neighbourhood size `d(u) + 1 ≥ r`,
then `r ≤ χ_{U,r}(G)`. -/
theorem le_rUniqueChromaticNumber_of_exists_degree_ge [Finite V] [Nonempty V]
    {G : SimpleGraph V} {r : ℝ} {u : V}
    (hu : r ≤ (((G.neighborSet u).ncard + 1 : ℕ) : ℝ)) :
    r ≤ (rUniqueChromaticNumber G r : ℝ) := by
  cases nonempty_fintype V
  obtain ⟨_, _, f, hf⟩ := rUniqueChromaticNumber_spec G r
  have hmin : min r (((G.neighborSet u).ncard + 1 : ℕ) : ℝ) = r := min_eq_left hu
  have hbound : uniqueColorCount (closedNeighborSet G u) f ≤ rUniqueChromaticNumber G r := by
    simpa using uniqueColorCount_le_card_colors (closedNeighborSet G u) f
  exact (hmin ▸ hf u).trans (Nat.cast_le.mpr hbound)

/-- A conflict-free colouring (`r = 1` case of `IsRUniqueColoring`) assigns at least one unique
colour in every closed neighbourhood `N(u) ∪ {u}`. -/
def IsConflictFreeColoring (G : SimpleGraph V) (f : V → α) : Prop :=
  IsRUniqueColoring G 1 f

@[simp]
theorem isConflictFreeColoring_iff {G : SimpleGraph V} {f : V → α} :
    IsConflictFreeColoring G f ↔ IsRUniqueColoring G 1 f :=
  Iff.rfl

/-- A strong injective colouring (`r = ∞` limit of `IsRUniqueColoring`) assigns pairwise distinct
colours on every closed neighbourhood `N(u) ∪ {u}`. -/
def IsStrongInjectiveColoring (G : SimpleGraph V) (f : V → α) : Prop :=
  ∀ u : V, Set.InjOn f (closedNeighborSet G u)

@[simp]
theorem isStrongInjectiveColoring_iff {G : SimpleGraph V} {f : V → α} :
    IsStrongInjectiveColoring G f ↔ ∀ u : V, Set.InjOn f (closedNeighborSet G u) :=
  Iff.rfl

/-- The strong injective chromatic number `χ_{U,∞}(G)`: the minimum `k ≥ 1` for which `G` admits
a strong injective `k`-colouring. -/
noncomputable def strongInjectiveChromaticNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsStrongInjectiveColoring G f}

/-- On a finite nonempty graph, `χ_{U,∞}(G)` is attained and bounded by `Fintype.card V`. -/
theorem strongInjectiveChromaticNumber_spec [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ strongInjectiveChromaticNumber G ∧
      strongInjectiveChromaticNumber G ≤ Fintype.card V ∧
      ∃ f : V → Fin (strongInjectiveChromaticNumber G), IsStrongInjectiveColoring G f := by
  have hex : Fintype.card V ∈
      {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsStrongInjectiveColoring G f} :=
    ⟨Fintype.card_pos, Fintype.equivFin V, fun _ ↦ (Fintype.equivFin V).injective.injOn⟩
  obtain ⟨hk, f, hf⟩ := Nat.sInf_mem ⟨Fintype.card V, hex⟩
  exact ⟨hk, Nat.sInf_le hex, f, hf⟩

/-- Every proper colouring `C : G.Coloring α` on a finite graph is conflict-free (`1`-unique),
since every vertex `u` has colour distinct from all of its neighbours `w ∈ N(u)`. -/
theorem isConflictFreeColoring_of_proper [Finite V] {G : SimpleGraph V} (C : G.Coloring α) :
    IsConflictFreeColoring G C := by
  intro u
  have hu_uniq : u ∈ uniqueVertexSet (closedNeighborSet G u) C := by
    refine ⟨Set.mem_insert u _, fun w hw hne ↦ ?_⟩
    rcases hw with rfl | hadj
    · exact absurd rfl hne
    · exact C.valid hadj
  have hfin : (uniqueVertexSet (closedNeighborSet G u) C).Finite := Set.toFinite _
  have hpos : 1 ≤ uniqueColorCount (closedNeighborSet G u) C :=
    Nat.succ_le_of_lt (Set.ncard_pos hfin |>.mpr ⟨u, hu_uniq⟩)
  have hmin : min (1 : ℝ) (((G.neighborSet u).ncard + 1 : ℕ) : ℝ) = 1 :=
    min_eq_left (by exact_mod_cast Nat.succ_pos _)
  rw [hmin]
  exact_mod_cast hpos

/-- Every strong injective colouring `f` of `G` defines a proper colouring `G.Coloring α`. -/
def IsStrongInjectiveColoring.toColoring {G : SimpleGraph V} {f : V → α}
    (hf : IsStrongInjectiveColoring G f) : G.Coloring α :=
  Coloring.mk f fun hadj huv ↦
    hadj.ne (hf _ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hadj) huv)

/-- Deterministic inequality `χ_{U,1}(G) ≤ χ(G)` on any finite nonempty graph
(`con_col24.tex:408`). -/
theorem rUniqueChromaticNumber_one_le_chromaticNumber [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    (rUniqueChromaticNumber G 1 : ℕ∞) ≤ G.chromaticNumber := by
  cases nonempty_fintype V
  have hfin : G.Colorable (Fintype.card V) := G.colorable_of_fintype
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  have hk_pos : 1 ≤ G.chromaticNumber.toNat := by
    by_contra h0
    have hzero : G.chromaticNumber.toNat = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero] at C
    exact IsEmpty.false (C (Classical.arbitrary V))
  have hle : rUniqueChromaticNumber G 1 ≤ G.chromaticNumber.toNat :=
    rUniqueChromaticNumber_le_of_coloring hk_pos (isConflictFreeColoring_of_proper C)
  have hne_top : G.chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_iff_exists.mpr ⟨_, hfin⟩
  exact (ENat.natCast_le_natCast.mpr hle).trans_eq (ENat.natCast_toNat hne_top)

/-- Deterministic inequality `χ(G) ≤ χ_{U,∞}(G)` on any finite nonempty graph
(`con_col24.tex:408`). -/
theorem chromaticNumber_le_strongInjectiveChromaticNumber [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    G.chromaticNumber ≤ (strongInjectiveChromaticNumber G : ℕ∞) := by
  cases nonempty_fintype V
  obtain ⟨_, _, f, hf⟩ := strongInjectiveChromaticNumber_spec G
  exact Colorable.chromaticNumber_le ⟨hf.toColoring⟩

/-- Converse failure 1 (`con_col24.tex:408`): on `K₃`, colouring vertex `0` with `0` and vertices
`1, 2` with `1` is conflict-free (`1`-unique) yet not proper. -/
theorem exists_conflictFree_not_proper :
    ∃ f : Fin 3 → Fin 2,
      IsConflictFreeColoring (⊤ : SimpleGraph (Fin 3)) f ∧
        ¬ ∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v → f u ≠ f v := by
  let f : Fin 3 → Fin 2 := ![0, 1, 1]
  refine ⟨f, ?_, ?_⟩
  · intro u
    have hclosed : closedNeighborSet (⊤ : SimpleGraph (Fin 3)) u = Set.univ := by
      ext x
      simp only [mem_closedNeighborSet, top_adj, ne_eq]
      exact ⟨fun _ ↦ trivial, fun _ ↦ eq_or_ne x u |>.imp_right Ne.symm⟩
    have h0 : (0 : Fin 3) ∈ uniqueVertexSet Set.univ f := by
      refine ⟨trivial, fun w _ hne ↦ ?_⟩
      fin_cases w
      · exact absurd rfl hne
      · decide
      · decide
    rw [hclosed]
    have hpos : 1 ≤ uniqueColorCount (Set.univ : Set (Fin 3)) f :=
      Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨0, h0⟩)
    have hmin : min (1 : ℝ) (((((⊤ : SimpleGraph (Fin 3)).neighborSet u).ncard + 1 : ℕ) : ℝ)) = 1 :=
      min_eq_left (by exact_mod_cast Nat.succ_pos _)
    rw [hmin]
    exact_mod_cast hpos
  · intro hprop
    exact hprop (u := 1) (v := 2) (by decide) rfl

/-- Converse failure 2 (`con_col24.tex:408`): on the 3-vertex path `pathGraph 3`, alternating
colours `![0, 1, 0]` is proper yet not strong injective. -/
theorem exists_proper_not_strongInjective :
    ∃ C : (pathGraph 3).Coloring (Fin 2),
      ¬ IsStrongInjectiveColoring (pathGraph 3) C := by
  let f : Fin 3 → Fin 2 := ![0, 1, 0]
  have hvalid : ∀ {u v : Fin 3}, (pathGraph 3).Adj u v → f u ≠ f v := by
    intro u v
    fin_cases u
    · fin_cases v
      · intro h
        exact absurd rfl h.ne
      · intro _
        decide
      · intro h
        simp [pathGraph_adj] at h
    · fin_cases v
      · intro _
        decide
      · intro h
        exact absurd rfl h.ne
      · intro _
        decide
    · fin_cases v
      · intro h
        simp [pathGraph_adj] at h
      · intro _
        decide
      · intro h
        exact absurd rfl h.ne
  refine ⟨Coloring.mk f hvalid, fun hstrong ↦ ?_⟩
  have h0 : (0 : Fin 3) ∈ closedNeighborSet (pathGraph 3) 1 :=
    Or.inr (by
      rw [mem_neighborSet, pathGraph_adj]
      omega)
  have h2 : (2 : Fin 3) ∈ closedNeighborSet (pathGraph 3) 1 :=
    Or.inr (by
      rw [mem_neighborSet, pathGraph_adj]
      omega)
  have heq : (0 : Fin 3) = 2 := hstrong 1 h0 h2 rfl
  exact absurd heq (by decide)

end RUnique

/-! ### 4. Tree-Unique Colourings and Rooted Trees -/

section TreeUnique

variable {V W α β : Type*}

/-- A `T`-unique colouring of `G` assigns colours so that every subgraph `H`
of `G` isomorphic to `T` contains at least one vertex whose colour is unique in `H.verts`. -/
def IsTreeUniqueColoring (G : SimpleGraph V) (T : SimpleGraph W) (f : V → α) : Prop :=
  ∀ H : G.Subgraph, Nonempty (H.coe ≃g T) → ∃ v : V, IsUniqueVertexIn H.verts f v

@[simp, grind =]
theorem isTreeUniqueColoring_iff {G : SimpleGraph V} {T : SimpleGraph W} {f : V → α} :
    IsTreeUniqueColoring G T f ↔
      ∀ H : G.Subgraph, Nonempty (H.coe ≃g T) → ∃ v : V, IsUniqueVertexIn H.verts f v :=
  Iff.rfl

/-- Characterization of `IsTreeUniqueColoring` via Mathlib's `SimpleGraph.Copy T G`. -/
theorem isTreeUniqueColoring_iff_forall_copy {G : SimpleGraph V} {T : SimpleGraph W} {f : V → α} :
    IsTreeUniqueColoring G T f ↔
      ∀ τ : Copy T G, ∃ x : W, ∀ y : W, y ≠ x → f (τ x) ≠ f (τ y) := by
  constructor
  · intro hf τ
    let H : G.Subgraph := Subgraph.map τ.toHom ⊤
    have hiso : Nonempty (H.coe ≃g T) := ⟨τ.isoToSubgraph.symm⟩
    obtain ⟨v, hvH, hvU⟩ := hf H hiso
    have hv_range : v ∈ Set.range τ := by
      simpa [H, Subgraph.map_verts] using hvH
    rcases hv_range with ⟨x, rfl⟩
    refine ⟨x, fun y hne ↦ hvU (τ y) ?_ (τ.injective.ne hne)⟩
    simp [H, Subgraph.map_verts]
  · intro hcopy H ⟨e⟩
    let τ : Copy T G := H.coeCopy.comp e.symm.toCopy
    obtain ⟨x, hx⟩ := hcopy τ
    refine ⟨τ x, (e.symm x).2, fun w hw hne ↦ ?_⟩
    have hne' : (⟨w, hw⟩ : H.verts) ≠ e.symm x := fun h ↦ hne (congrArg Subtype.val h)
    have hy : e ⟨w, hw⟩ ≠ x := fun h ↦ hne' (by simpa using congrArg e.symm h)
    have hcall := hx (e ⟨w, hw⟩) hy
    have heval : τ (e ⟨w, hw⟩) = w := by
      change H.coeCopy (e.symm (e ⟨w, hw⟩)) = w
      rw [e.symm_apply_apply]
      rfl
    rwa [heval] at hcall

/-- Relabelling colours along an equivalence preserves `IsTreeUniqueColoring`. -/
theorem isTreeUniqueColoring_equiv_comp {G : SimpleGraph V} {T : SimpleGraph W} {f : V → α}
    (e : α ≃ β) :
    IsTreeUniqueColoring G T (e ∘ f) ↔ IsTreeUniqueColoring G T f := by
  simp only [isTreeUniqueColoring_iff, isUniqueVertexIn_comp_of_injective e.injective]

/-- Any globally injective colouring is `T`-unique whenever `W` is nonempty. -/
theorem isTreeUniqueColoring_of_injective [Nonempty W] {G : SimpleGraph V} (T : SimpleGraph W)
    {f : V → α} (hf : Injective f) : IsTreeUniqueColoring G T f := by
  rw [isTreeUniqueColoring_iff_forall_copy]
  intro τ
  exact ⟨Classical.arbitrary W, fun _ hne ↦ hf.ne (τ.injective.ne hne.symm)⟩

/-- The `T`-unique chromatic number `χ_T(G)`: the minimum number of colours
`k ≥ 1` required for a `T`-unique `k`-colouring of `G`. -/
noncomputable def treeUniqueChromaticNumber (G : SimpleGraph V) (T : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsTreeUniqueColoring G T f}

theorem treeUniqueChromaticNumber_def (G : SimpleGraph V) (T : SimpleGraph W) :
    treeUniqueChromaticNumber G T =
      sInf {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsTreeUniqueColoring G T f} :=
  rfl

/-- Upper bound `χ_T(G) ≤ k` from an explicit `T`-unique `k`-colouring (`k ≥ 1`). -/
theorem treeUniqueChromaticNumber_le_of_coloring {G : SimpleGraph V} {T : SimpleGraph W} {k : ℕ}
    (hk : 1 ≤ k) {f : V → Fin k} (hf : IsTreeUniqueColoring G T f) :
    treeUniqueChromaticNumber G T ≤ k :=
  Nat.sInf_le ⟨hk, f, hf⟩

/-- On a finite nonempty graph `G` and nonempty pattern `W`, `χ_T(G)` is attained and satisfies
`1 ≤ χ_T(G) ≤ Fintype.card V`. -/
theorem treeUniqueChromaticNumber_spec [Fintype V] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (T : SimpleGraph W) :
    1 ≤ treeUniqueChromaticNumber G T ∧
      treeUniqueChromaticNumber G T ≤ Fintype.card V ∧
      ∃ f : V → Fin (treeUniqueChromaticNumber G T), IsTreeUniqueColoring G T f := by
  have hex : Fintype.card V ∈
      {k : ℕ | 1 ≤ k ∧ ∃ f : V → Fin k, IsTreeUniqueColoring G T f} :=
    ⟨Fintype.card_pos, Fintype.equivFin V,
      isTreeUniqueColoring_of_injective T (Fintype.equivFin V).injective⟩
  obtain ⟨hk, f, hf⟩ := Nat.sInf_mem ⟨Fintype.card V, hex⟩
  exact ⟨hk, Nat.sInf_le hex, f, hf⟩

/-- Single-edge reduction (`con_col24.tex:499`): for the 2-vertex tree `completeGraph (Fin 2)`,
`IsTreeUniqueColoring G (completeGraph (Fin 2)) f` holds if and only if `f` is a proper colouring
of `G`. -/
theorem isTreeUniqueColoring_completeGraph_two_iff {G : SimpleGraph V} {f : V → α} :
    IsTreeUniqueColoring G (completeGraph (Fin 2)) f ↔
      ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v := by
  rw [isTreeUniqueColoring_iff_forall_copy]
  constructor
  · intro hf u v hadj
    let hom : completeGraph (Fin 2) →g G :=
      { toFun := ![u, v]
        map_rel' := by
          intro i j hij
          fin_cases i
          · fin_cases j
            · exact absurd rfl hij
            · exact hadj
          · fin_cases j
            · exact hadj.symm
            · exact absurd rfl hij }
    have hinj : Injective hom := by
      intro i j hij
      fin_cases i
      · fin_cases j
        · rfl
        · exact absurd hij hadj.ne
      · fin_cases j
        · exact absurd hij hadj.symm.ne
        · rfl
    obtain ⟨x, hx⟩ := hf ⟨hom, hinj⟩
    fin_cases x
    · exact hx 1 (by decide)
    · exact (hx 0 (by decide)).symm
  · intro hprop τ
    refine ⟨0, fun y hy ↦ ?_⟩
    fin_cases y
    · exact absurd rfl hy
    · exact hprop (τ.toHom.map_adj (by decide : (completeGraph (Fin 2)).Adj 0 1))

/-- Single-edge chromatic equality (`con_col24.tex:499`): on any finite nonempty graph `G`,
`χ_{K₂}(G) = χ(G)`. -/
theorem treeUniqueChromaticNumber_completeGraph_two [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    (treeUniqueChromaticNumber G (completeGraph (Fin 2)) : ℕ∞) = G.chromaticNumber := by
  cases nonempty_fintype V
  apply le_antisymm
  · have hfin : G.Colorable (Fintype.card V) := G.colorable_of_fintype
    obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
    have hk_pos : 1 ≤ G.chromaticNumber.toNat := by
      by_contra h0
      have hzero : G.chromaticNumber.toNat = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero] at C
      exact IsEmpty.false (C (Classical.arbitrary V))
    have hf : IsTreeUniqueColoring G (completeGraph (Fin 2)) C :=
      isTreeUniqueColoring_completeGraph_two_iff.mpr fun _ _ hadj ↦ C.valid hadj
    have hle := treeUniqueChromaticNumber_le_of_coloring hk_pos hf
    have hne_top : G.chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_iff_exists.mpr ⟨_, hfin⟩
    exact (ENat.natCast_le_natCast.mpr hle).trans_eq (ENat.natCast_toNat hne_top)
  · obtain ⟨_, _, f, hf⟩ := treeUniqueChromaticNumber_spec G (completeGraph (Fin 2))
    have hprop := isTreeUniqueColoring_completeGraph_two_iff.mp hf
    exact Colorable.chromaticNumber_le ⟨Coloring.mk f fun hadj ↦ hprop hadj⟩

/-- Colour-class bound for `T`-unique colourings (`con_col24.tex:613`): if `T` has at least `2`
vertices and every induced subgraph of `G` on `s` vertices contains a copy of `T`, then every
colour class of a `T`-unique colouring has size strictly less than `s`, whence
`Fintype.card V ≤ s * χ_T(G)`. -/
theorem card_le_mul_treeUniqueChromaticNumber [Fintype V] [Nonempty V] [Fintype W]
    (hW : 2 ≤ Fintype.card W) {G : SimpleGraph V} {T : SimpleGraph W} {s : ℕ}
    (hevery : ∀ S : Finset V, #S = s → T ⊑ G.induce (S : Set V)) :
    Fintype.card V ≤ s * treeUniqueChromaticNumber G T := by
  classical
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, _, f, hf⟩ := treeUniqueChromaticNumber_spec G T
  have hfiber_lt : ∀ c : Fin (treeUniqueChromaticNumber G T),
      #(Finset.univ.filter fun v : V ↦ f v = c) < s := by
    intro c
    by_contra hge
    push Not at hge
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
    obtain ⟨τS⟩ := hevery S hS_card
    let emb : G.induce (S : Set V) ↪g G := Embedding.induce (S : Set V)
    let τ : Copy T G := emb.toCopy.comp τS
    obtain ⟨x, hx⟩ := (isTreeUniqueColoring_iff_forall_copy.mp hf) τ
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hyx⟩ := exists_ne x
    have hfx : f (τ x) = c := by
      have hxS : (τS x : V) ∈ S := (τS x).2
      exact (Finset.mem_filter.mp (hS_sub hxS)).2
    have hfy : f (τ y) = c := by
      have hyS : (τS y : V) ∈ S := (τS y).2
      exact (Finset.mem_filter.mp (hS_sub hyS)).2
    exact hx y hyx (hfx.trans hfy.symm)
  calc
    Fintype.card V = ∑ c : Fin (treeUniqueChromaticNumber G T),
        #(Finset.univ.filter fun v : V ↦ f v = c) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    _ ≤ ∑ _c : Fin (treeUniqueChromaticNumber G T), s :=
      Finset.sum_le_sum fun c _ ↦ (hfiber_lt c).le
    _ = treeUniqueChromaticNumber G T * s := by simp
    _ = s * treeUniqueChromaticNumber G T := Nat.mul_comm _ _

/-- Vertex type of the `l`-level, `t`-branching rooted nearly-regular tree `T_{l,t}`: words over
`Fin t` of length at most `l`, with root `[]`. -/
def RootedTreeVert (l t : ℕ) : Type :=
  {xs : List (Fin t) // xs.length ≤ l}

/-- Decidable equality on `RootedTreeVert l t`. -/
scoped instance instDecidableEqRootedTreeVert (l t : ℕ) : DecidableEq (RootedTreeVert l t) :=
  inferInstanceAs (DecidableEq {xs : List (Fin t) // xs.length ≤ l})

/-- Finite-type structure on `RootedTreeVert l t`. -/
scoped instance instFintypeRootedTreeVert (l t : ℕ) : Fintype (RootedTreeVert l t) := by
  let f : (Σ k : Fin (l + 1), List.Vector (Fin t) k.1) → RootedTreeVert l t :=
    fun ⟨k, v⟩ ↦ ⟨v.toList, by
      rw [List.Vector.toList_length]
      omega⟩
  refine Fintype.ofSurjective f ?_
  rintro ⟨xs, hxs⟩
  exact ⟨⟨⟨xs.length, by omega⟩, ⟨xs, rfl⟩⟩, rfl⟩

/-- The root vertex `[]` of `RootedTreeVert l t`. -/
def rootedTreeRoot (l t : ℕ) : RootedTreeVert l t :=
  ⟨[], Nat.zero_le l⟩

/-- Default root inhabitant of `RootedTreeVert l t`. -/
scoped instance instInhabitedRootedTreeVert (l t : ℕ) : Inhabited (RootedTreeVert l t) :=
  ⟨rootedTreeRoot l t⟩

/-- Parent–child relation on `RootedTreeVert l t`: `v` is a child of `u` when `v.1 = a :: u.1`. -/
def IsRootedTreeChild {l t : ℕ} (u v : RootedTreeVert l t) : Prop :=
  ∃ a : Fin t, v.1 = a :: u.1

/-- The rooted nearly-regular tree `T_{l,t}`, having root degree `t`,
internal non-root vertex degree `t + 1`, and `l` branching levels. -/
def rootedNearlyRegularTree (l t : ℕ) : SimpleGraph (RootedTreeVert l t) where
  Adj u v := IsRootedTreeChild u v ∨ IsRootedTreeChild v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hlen := congrArg List.length ha
      simp at hlen
    · have hlen := congrArg List.length ha
      simp at hlen⟩

@[simp]
theorem rootedNearlyRegularTree_adj {l t : ℕ} {u v : RootedTreeVert l t} :
    (rootedNearlyRegularTree l t).Adj u v ↔ IsRootedTreeChild u v ∨ IsRootedTreeChild v u :=
  Iff.rfl

private lemma reachable_rootedTreeRoot_aux {l t : ℕ} :
    ∀ (xs : List (Fin t)) (hlen : xs.length ≤ l),
      (rootedNearlyRegularTree l t).Reachable (rootedTreeRoot l t) ⟨xs, hlen⟩
  | [], _ => Reachable.refl _
  | a :: xs, hlen => by
    have hxs : xs.length ≤ l := Nat.le_of_succ_le hlen
    have ih := reachable_rootedTreeRoot_aux xs hxs
    have hadj : (rootedNearlyRegularTree l t).Adj ⟨xs, hxs⟩ ⟨a :: xs, hlen⟩ :=
      Or.inl ⟨a, rfl⟩
    exact ih.trans hadj.reachable

private lemma isBridge_child_rootedNearlyRegularTree {l t : ℕ} {u v : RootedTreeVert l t}
    (hchild : IsRootedTreeChild u v) :
    (rootedNearlyRegularTree l t).IsBridge s(u, v) := by
  rcases hchild with ⟨a, hva⟩
  rw [isBridge_iff]
  intro hreach
  let S : Set (RootedTreeVert l t) := {w | v.1 <:+ w.1}
  have hvS : v ∈ S := List.suffix_refl v.1
  have huS : u ∉ S := by
    intro hu
    have hlen := hu.length_le
    rw [hva] at hlen
    simp at hlen
  obtain ⟨p⟩ := hreach.symm
  -- Walk `p` from `v ∈ S` to `u ∉ S` in `deleteEdges {s(u, v)}` must exit `S` at some dart.
  have hexit : ∀ {x y : RootedTreeVert l t},
      ((rootedNearlyRegularTree l t).deleteEdges {s(u, v)}).Walk x y → x ∈ S → y ∈ S := by
    intro x y w hx
    induction w with
    | nil => exact hx
    | @cons x z y hxz rest ih =>
      apply ih
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hxz
      rcases hxz with ⟨hxz_adj, hne_edge⟩
      rcases hxz_adj with ⟨b, hzb⟩ | ⟨b, hxb⟩
      · change v.1 <:+ z.1
        rw [hzb]
        exact hx.trans (List.suffix_cons b x.1)
      · -- `x.1 = b :: z.1` and `v.1 <:+ x.1`: either `v.1 = x.1` (forcing `z = u` and `x = v`,
        -- contradicting `hne_edge`) or `v.1 <:+ z.1`.
        rcases hx with ⟨pref, hpref⟩
        cases pref with
        | nil =>
          simp only [List.nil_append] at hpref
          have hxv : x = v := Subtype.ext hpref.symm
          have hzu : z = u := by
            apply Subtype.ext
            have h1 : b :: z.1 = a :: u.1 := hxb.symm.trans (hpref.symm.trans hva)
            exact (List.cons.inj h1).2
          subst hxv hzu
          exact absurd Sym2.eq_swap hne_edge
        | cons c pref' =>
          have h1 : c :: (pref' ++ v.1) = b :: z.1 := by
            simpa [List.cons_append] using hpref.trans hxb
          exact ⟨pref', (List.cons.inj h1).2⟩
  exact huS (hexit p hvS)

/-- For every `l` and `t`, `rootedNearlyRegularTree l t` (`T_{l,t}`) is a
tree (`SimpleGraph.IsTree`). -/
theorem isTree_rootedNearlyRegularTree (l t : ℕ) :
    (rootedNearlyRegularTree l t).IsTree := by
  refine ⟨⟨fun u v ↦
      (reachable_rootedTreeRoot_aux u.1 u.2).symm.trans
        (reachable_rootedTreeRoot_aux v.1 v.2)⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun u v hadj ↦ ?_⟩
  rcases hadj with huv | hvu
  · exact isBridge_child_rootedNearlyRegularTree huv
  · rw [Sym2.eq_swap]
    exact isBridge_child_rootedNearlyRegularTree hvu

/-- Root degree of `T_{l,t}`: when `l ≥ 1`, the root `[]` has degree `t`. -/
theorem root_degree_rootedNearlyRegularTree {l : ℕ} (hl : 1 ≤ l) (t : ℕ) :
    ((rootedNearlyRegularTree l t).neighborSet (rootedTreeRoot l t)).ncard = t := by
  let child : Fin t → RootedTreeVert l t := fun a ↦ ⟨[a], by simpa using hl⟩
  have hinj : Injective child := fun a b hab ↦ by
    have h := congrArg Subtype.val hab
    simpa [child] using h
  have hset : (rootedNearlyRegularTree l t).neighborSet (rootedTreeRoot l t) = Set.range child := by
    ext v
    constructor
    · intro hv
      rcases hv with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨a, Subtype.ext ha.symm⟩
      · change [] = a :: v.1 at ha
        simp at ha
    · rintro ⟨a, rfl⟩
      exact Or.inl ⟨a, rfl⟩
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

end TreeUnique

end Papers.arxiv_2311_11733
