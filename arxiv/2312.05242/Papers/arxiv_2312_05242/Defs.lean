module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiep Trinh, Trevor M. Wilson, "The infinite
   Fibonacci cube and its generalizations", arXiv:2312.05242 (v1),
   https://arxiv.org/abs/2312.05242v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.EdgeInduced
public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Set.SymmDiff

/-!
# Generalized Fibonacci Cubes of Hypergraphs: Basic Definitions

This module formalizes Section 1 of Hiep Trinh and Trevor M. Wilson, *The infinite Fibonacci cube
and its generalizations* (`arXiv:2312.05242v1`), built directly on `Hypergraph`,
`Hypergraph.HasNoIsolated`, `Hypergraph.IsStrongIndep`, `Hypergraph.Iso`, and
`SimpleGraph.ConnectedComponent`.

## Main declarations

- `IsFinitary`, `IsSimple`, `IsLocallyFinite`, `IsTail`: finitary, simple, locally finite, and tail
  predicates on `Hypergraph α` (complementing `Hypergraph.HasNoIsolated` and transported along
  isomorphisms via `hasNoIsolated_iff_of_iso`).
- `IndepSubset`: independent vertex subsets `{s : Set α // s ⊆ V(G) ∧ G.IsStrongIndep s}` of a
  hypergraph `G`.
- `fibCube`: the generalized Fibonacci cube `Γ_G : SimpleGraph (IndepSubset G)` where two
  independent subsets are adjacent iff their symmetric difference is a singleton.
- `exists_removeAdd_chain`: any two independent subsets differing by finitely many vertices are
  joined by a remove-then-add sequence in `fibCube G` whose intermediate sets lie in one of the
  endpoints.
- `reachable_fibCube_iff`, `mem_connectedComponentMk_fibCube_iff`: characterization of the
  connected component `Γ_G(s)` as all independent subsets whose symmetric difference with `s` is
  finite.
- `fibCubeIsoOfHypergraphIso`, `componentIsoOfHypergraphIso`: graph isomorphisms between
  generalized Fibonacci cubes (and their connected components) induced by hypergraph isomorphisms.

## Source correspondence

- Section 1 (`main.tex`, lines 33–46): `IsFinitary`, `IsSimple`,
  `IsLocallyFinite`, `IsTail`, `hasNoIsolated_iff_of_iso` (on `Hypergraph.HasNoIsolated`),
  `IndepSubset`, `fibCube`, `fibCube_adj_iff_encard_eq_one`,
  `mem_connectedComponentMk_fibCube_iff`.

## Formalization Notes

None.
-/

public section

open scoped Hypergraph symmDiff

namespace Papers.arxiv_2312_05242

section HypergraphPredicates

variable {α β : Type*}

/-- A hypergraph `G` is *finitary* if every hyperedge `e ∈ E(G)` is finite. -/
def IsFinitary (G : Hypergraph α) : Prop :=
  ∀ e ∈ E(G), e.Finite

/-- Definitional unfolding of `IsFinitary`. -/
lemma isFinitary_def (G : Hypergraph α) :
    IsFinitary G ↔ ∀ e ∈ E(G), e.Finite := Iff.rfl

/-- Every hyperedge of a finitary hypergraph is finite. -/
theorem IsFinitary.finite_of_mem {G : Hypergraph α} (hG : IsFinitary G) {e : Set α}
    (he : e ∈ E(G)) : e.Finite :=
  hG e he

/-- A hypergraph `G` is *simple* if every hyperedge contains more than one vertex and no
hyperedge is a subset of any other hyperedge. -/
def IsSimple (G : Hypergraph α) : Prop :=
  (∀ e ∈ E(G), e.Nontrivial) ∧ IsAntichain (· ⊆ ·) E(G)

/-- Definitional unfolding of `IsSimple`. -/
lemma isSimple_def (G : Hypergraph α) :
    IsSimple G ↔ (∀ e ∈ E(G), e.Nontrivial) ∧ IsAntichain (· ⊆ ·) E(G) := Iff.rfl

/-- Every hyperedge of a simple hypergraph has at least two vertices. -/
theorem IsSimple.nontrivial_of_mem {G : Hypergraph α} (hG : IsSimple G) {e : Set α}
    (he : e ∈ E(G)) : e.Nontrivial :=
  hG.1 e he

/-- In a simple hypergraph, if one hyperedge is a subset of another then they are equal. -/
theorem IsSimple.eq_of_subset {G : Hypergraph α} (hG : IsSimple G) {e₁ e₂ : Set α}
    (h₁ : e₁ ∈ E(G)) (h₂ : e₂ ∈ E(G)) (hsub : e₁ ⊆ e₂) : e₁ = e₂ :=
  hG.2.eq h₁ h₂ hsub

/-- Every hyperedge of a simple hypergraph is nonempty. -/
theorem IsSimple.nonempty_of_mem {G : Hypergraph α} (hG : IsSimple G) {e : Set α}
    (he : e ∈ E(G)) : e.Nonempty :=
  (hG.nontrivial_of_mem he).nonempty

/-- A hypergraph `G` is *locally finite* if every vertex `v ∈ V(G)` belongs to only finitely many
hyperedges. -/
def IsLocallyFinite (G : Hypergraph α) : Prop :=
  ∀ v ∈ V(G), (G.incEdges v).Finite

/-- Definitional unfolding of `IsLocallyFinite`. -/
lemma isLocallyFinite_def (G : Hypergraph α) :
    IsLocallyFinite G ↔ ∀ v ∈ V(G), (G.incEdges v).Finite := Iff.rfl

/-- In a locally finite hypergraph, every vertex (even outside `V(G)`) has finitely many incident
hyperedges. -/
theorem IsLocallyFinite.finite_incEdges {G : Hypergraph α} (hG : IsLocallyFinite G) (v : α) :
    (G.incEdges v).Finite := by
  by_cases hv : v ∈ V(G)
  · exact hG v hv
  · rw [G.incEdges_eq_empty_of_notMem hv]
    exact Set.finite_empty

/-- In a finitary, locally finite hypergraph, every vertex has only finitely many neighbors. -/
theorem finite_neighborSet_of_finitary_locallyFinite {G : Hypergraph α}
    (hfin : IsFinitary G) (hlf : IsLocallyFinite G) (v : α) :
    (G.neighborSet v).Finite := by
  refine ((hlf.finite_incEdges v).sUnion fun e he ↦ hfin.finite_of_mem he.1).subset ?_
  rintro w ⟨-, e, he, hv, hw⟩
  exact ⟨e, ⟨he, hv⟩, hw⟩

/-- A set of vertices `A` is a *tail* of a vertex `b` in `G` if `b ∉ A` and `insert b A ∈ E(G)`. -/
def IsTail (G : Hypergraph α) (b : α) (A : Set α) : Prop :=
  b ∉ A ∧ insert b A ∈ E(G)

/-- Definitional unfolding of `IsTail`. -/
lemma isTail_def (G : Hypergraph α) (b : α) (A : Set α) :
    IsTail G b A ↔ b ∉ A ∧ insert b A ∈ E(G) := Iff.rfl

/-- Membership characterization of `IsTail`. -/
@[simp]
theorem isTail_iff {G : Hypergraph α} {b : α} {A : Set α} :
    IsTail G b A ↔ b ∉ A ∧ insert b A ∈ E(G) := Iff.rfl

/-- In a simple hypergraph, every tail of a vertex is nonempty. -/
theorem IsTail.nonempty {G : Hypergraph α} (hsimp : IsSimple G) {b : α} {A : Set α}
    (hA : IsTail G b A) : A.Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hsimp.nontrivial_of_mem hA.2
  rcases Set.mem_insert_iff.mp hx with rfl | hxA
  · rcases Set.mem_insert_iff.mp hy with rfl | hyA
    · exact (hxy rfl).elim
    · exact ⟨y, hyA⟩
  · exact ⟨x, hxA⟩

/-- Every element of a tail of `b` belongs to the open neighborhood `G.neighborSet b`. -/
theorem IsTail.subset_neighborSet {G : Hypergraph α} {b : α} {A : Set α} (hA : IsTail G b A) :
    A ⊆ G.neighborSet b := by
  intro w hw
  refine ⟨fun hwb ↦ hA.1 (hwb ▸ hw), insert b A, hA.2, Set.mem_insert b A,
    Set.mem_insert_of_mem b hw⟩

/-- Hypergraph isomorphisms preserve the property of having no isolated vertices. -/
theorem hasNoIsolated_iff_of_iso {S : Hypergraph α} {T : Hypergraph β} (φ : S.Iso T) :
    S.HasNoIsolated ↔ T.HasNoIsolated := by
  rw [Hypergraph.hasNoIsolated_iff_forall_not_isIsolated,
    Hypergraph.hasNoIsolated_iff_forall_not_isIsolated]
  constructor
  · intro hS w hw hIso
    have hS' : S.HasNoIsolated := ⟨hS⟩
    obtain ⟨e, he, hve⟩ :=
      @Hypergraph.HasNoIsolated.exists_mem_edgeSet _ _ hS' _ (φ.toEquiv.symm ⟨w, hw⟩).2
    refine hIso (φ.mapSet e) (φ.mapSet_mem_edgeSet he) ?_
    exact φ.mem_mapSet_iff.mpr ⟨hw, hve⟩
  · intro hT v hv hIso
    have hT' : T.HasNoIsolated := ⟨hT⟩
    obtain ⟨f, hf, hwf⟩ :=
      @Hypergraph.HasNoIsolated.exists_mem_edgeSet _ _ hT' _ (φ.toEquiv ⟨v, hv⟩).2
    refine hIso (φ.symm.mapSet f) (φ.symm_mapSet_mem_edgeSet hf) ?_
    exact φ.symm.mem_mapSet_iff.mpr ⟨hv, by simpa using hwf⟩

end HypergraphPredicates

section FibCube

variable {α β : Type*}

/-- The type of *independent subsets* of a hypergraph `G`: subsets `s ⊆ V(G)` containing no
hyperedge of `G`. -/
abbrev IndepSubset (G : Hypergraph α) : Type _ :=
  {s : Set α // s ⊆ V(G) ∧ G.IsStrongIndep s}

/-- Adding a vertex `v ∈ V(G)` to an independent subset `s` produces an independent subset
provided `s` contains no tail of `v`. -/
theorem isStrongIndep_insert_of_no_tail {G : Hypergraph α} {s : Set α} (hs : G.IsStrongIndep s)
    {v : α} (htail : ∀ A, IsTail G v A → ¬ A ⊆ s) :
    G.IsStrongIndep (insert v s) := by
  intro e he hesub
  by_cases hv : v ∈ e
  · refine htail (e \ {v}) ⟨by simp, by simpa [Set.insert_sdiff_singleton, hv] using he⟩ ?_
    intro x hx
    rcases Set.mem_insert_iff.mp (hesub hx.1) with rfl | hxs
    · exact (hx.2 rfl).elim
    · exact hxs
  · refine hs e he fun x hx ↦ ?_
    rcases Set.mem_insert_iff.mp (hesub hx) with rfl | hxs
    · exact (hv hx).elim
    · exact hxs

/-- If `insert v s` is independent in `G`, then `s` contains no tail of `v`. -/
theorem not_subset_of_isTail_of_isStrongIndep_insert {G : Hypergraph α} {s : Set α} {v : α}
    (hins : G.IsStrongIndep (insert v s)) {A : Set α} (hA : IsTail G v A) :
    ¬ A ⊆ s := by
  intro hsub
  exact hins (insert v A) hA.2 (Set.insert_subset_insert hsub)

/-- The *generalized Fibonacci cube* `Γ_G` of a hypergraph `G`: the simple graph on `IndepSubset G`
in which two independent subsets are adjacent iff their symmetric difference is a singleton. -/
def fibCube (G : Hypergraph α) : SimpleGraph (IndepSubset G) where
  Adj s t := ∃ v : α, s.1 ∆ t.1 = {v}
  symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, by rwa [symmDiff_comm]⟩⟩
  loopless := ⟨fun s ⟨v, hv⟩ ↦ by simp at hv⟩

/-- Adjacency characterization in `fibCube G`. -/
@[simp]
theorem fibCube_adj_iff {G : Hypergraph α} {s t : IndepSubset G} :
    (fibCube G).Adj s t ↔ ∃ v : α, s.1 ∆ t.1 = {v} := by rfl

/-- Adjacency in `fibCube G` is equivalent to `|s ∆ t| = 1` in `ℕ∞`. -/
theorem fibCube_adj_iff_encard_eq_one {G : Hypergraph α} {s t : IndepSubset G} :
    (fibCube G).Adj s t ↔ (s.1 ∆ t.1).encard = 1 := by
  simp [Set.encard_eq_one]

/-- If `s ∆ t = {v}` for independent subsets `s, t` of `G`, then `v ∈ V(G)`. -/
theorem mem_vertexSet_of_symmDiff_eq_singleton {G : Hypergraph α} {s t : IndepSubset G} {v : α}
    (h : s.1 ∆ t.1 = {v}) : v ∈ V(G) := by
  have hv : v ∈ s.1 ∆ t.1 := by rw [h]; exact Set.mem_singleton v
  rcases hv with ⟨hvs, -⟩ | ⟨hvt, -⟩
  · exact s.2.1 hvs
  · exact t.2.1 hvt

/-- If `s ∆ t = {v}`, then either `v ∉ s ∧ t = insert v s` or `v ∉ t ∧ s = insert v t`. -/
theorem symmDiff_eq_singleton_cases {s t : Set α} {v : α} (h : s ∆ t = {v}) :
    (v ∉ s ∧ t = insert v s) ∨ (v ∉ t ∧ s = insert v t) := by
  have hv : v ∈ s ∆ t := by rw [h]; exact Set.mem_singleton v
  rcases hv with ⟨hvs, hvt⟩ | ⟨hvt, hvs⟩
  · right
    refine ⟨hvt, ?_⟩
    ext x
    simp only [Set.mem_insert_iff]
    by_cases hxv : x = v
    · subst hxv; simp [hvs]
    · have hx : x ∉ s ∆ t := by rw [h]; exact hxv
      simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hx
      exact ⟨fun hxs ↦ Or.inr (hx.1 hxs), fun hx' ↦ hx'.elim (fun h' ↦ (hxv h').elim) hx.2⟩
  · left
    refine ⟨hvs, ?_⟩
    ext x
    simp only [Set.mem_insert_iff]
    by_cases hxv : x = v
    · subst hxv; simp [hvt]
    · have hx : x ∉ s ∆ t := by rw [h]; exact hxv
      simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hx
      exact ⟨fun hxt ↦ Or.inr (hx.2 hxt), fun hx' ↦ hx'.elim (fun h' ↦ (hxv h').elim) hx.1⟩

/-- If `v ∉ s`, then `s ∆ insert v s = {v}`. -/
theorem symmDiff_insert_of_notMem {s : Set α} {v : α} (hv : v ∉ s) :
    s ∆ insert v s = {v} := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hxv : x = v
  · subst hxv; simp [hv]
  · simp [hxv]

/-- Removing an element `v ∈ s` changes `s` by symmetric difference `{v}`. -/
theorem symmDiff_diff_singleton_of_mem {s : Set α} {v : α} (hv : v ∈ s) :
    s ∆ (s \ {v}) = {v} := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hxv : x = v
  · subst hxv; simp [hv]
  · simp [hxv]

/-- Auxiliary lemma: given finite sets `u ⊆ a`, we can step from `a` down to `a \ u` one element
at a time inside subsets of `a`. -/
private lemma exists_remove_chain {G : Hypergraph α} (a : IndepSubset G) :
    ∀ {u : Set α}, u.Finite → u ⊆ a.1 →
      ∃ (n : ℕ) (x : Fin (n + 1) → IndepSubset G),
        x 0 = a ∧ (x (Fin.last n)).1 = a.1 \ u ∧
        (∀ i : Fin n, (fibCube G).Adj (x i.castSucc) (x i.succ)) ∧
        (∀ i : Fin (n + 1), (x i).1 ⊆ a.1) := by
  intro u hu
  refine Set.Finite.induction_on u hu ?_ ?_
  · intro _
    refine ⟨0, fun _ ↦ a, rfl, by simp, fun i ↦ i.elim0, fun _ ↦ Set.Subset.rfl⟩
  · intro v s hv _ ih hsub
    have hsub' : s ⊆ a.1 := (Set.subset_insert v s).trans hsub
    obtain ⟨n, x, hx0, hxn, hadj, hinc⟩ := ih hsub'
    have hva : v ∈ a.1 := hsub (Set.mem_insert v s)
    have hvn : v ∈ (x (Fin.last n)).1 := by
      rw [hxn]
      exact ⟨hva, hv⟩
    let lastSet : IndepSubset G :=
      ⟨(x (Fin.last n)).1 \ {v},
        Set.sdiff_subset.trans (x (Fin.last n)).2.1,
        (x (Fin.last n)).2.2.anti Set.sdiff_subset⟩
    refine ⟨n + 1, Fin.snoc x lastSet, ?_, ?_, ?_, ?_⟩
    · simp [Fin.snoc, hx0]
    · simp only [Fin.snoc_last, lastSet, hxn]
      ext w
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      tauto
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨v, symmDiff_diff_singleton_of_mem hvn⟩
      · simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
        exact hadj j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, lastSet]
        exact Set.sdiff_subset.trans (hinc (Fin.last n))
      · simp only [Fin.snoc_castSucc]
        exact hinc j

/-- Auxiliary lemma: given `a₀ ⊆ b` with `(b \ a₀).Finite`, we can step from `a₀` up to `b` one
element at a time inside subsets of `b`. -/
private lemma exists_add_chain {G : Hypergraph α} (b : IndepSubset G) :
    ∀ {u : Set α}, u.Finite → u ⊆ b.1 →
      ∀ (a₀ : IndepSubset G), a₀.1 = b.1 \ u →
        ∃ (m : ℕ) (y : Fin (m + 1) → IndepSubset G),
          y 0 = a₀ ∧ y (Fin.last m) = b ∧
          (∀ i : Fin m, (fibCube G).Adj (y i.castSucc) (y i.succ)) ∧
          (∀ i : Fin (m + 1), (y i).1 ⊆ b.1) := by
  intro u hu
  refine Set.Finite.induction_on u hu ?_ ?_
  · intro _ a₀ ha₀
    have heq : a₀ = b := Subtype.ext (by simpa using ha₀)
    subst heq
    exact ⟨0, fun _ ↦ a₀, rfl, rfl, fun i ↦ i.elim0, fun _ ↦ Set.Subset.rfl⟩
  · intro v s hv _ ih hsub a₀ ha₀
    have hsub' : s ⊆ b.1 := (Set.subset_insert v s).trans hsub
    have hvb : v ∈ b.1 := hsub (Set.mem_insert v s)
    have hva₀ : v ∉ a₀.1 := by rw [ha₀]; simp
    have hins_eq : insert v a₀.1 = b.1 \ s := by
      rw [ha₀]
      ext w
      simp only [Set.mem_insert_iff, Set.mem_sdiff]
      by_cases hwv : w = v
      · subst hwv; simp [hvb, hv]
      · simp [hwv]
    have hins_sub : insert v a₀.1 ⊆ b.1 := by
      rw [hins_eq]
      exact Set.sdiff_subset
    let a₁ : IndepSubset G :=
      ⟨insert v a₀.1, hins_sub.trans b.2.1, b.2.2.anti hins_sub⟩
    obtain ⟨m, y, hy0, hym, hadj, hinc⟩ := ih hsub' a₁ hins_eq
    refine ⟨m + 1, Fin.cons a₀ y, rfl, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hym
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one, hy0]
        exact ⟨v, symmDiff_insert_of_notMem hva₀⟩
      · simp only [Fin.castSucc_succ, Fin.cons_succ]
        exact hadj j
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero, ha₀]
        exact Set.sdiff_subset
      · simp only [Fin.cons_succ]
        exact hinc j

/-- Remove-then-add chain in `fibCube G`: given two independent subsets `a, b` with finite
symmetric difference, there exists a finite adjacent sequence from `a` to `b` in `fibCube G`
such that every intermediate vertex is contained in `a` or in `b`. -/
theorem exists_removeAdd_chain {G : Hypergraph α} {a b : IndepSubset G}
    (hfin : (a.1 ∆ b.1).Finite) :
    ∃ (n : ℕ) (x : Fin (n + 1) → IndepSubset G),
      x 0 = a ∧ x (Fin.last n) = b ∧
      (∀ i : Fin n, (fibCube G).Adj (x i.castSucc) (x i.succ)) ∧
      (∀ i : Fin (n + 1), (x i).1 ⊆ a.1 ∨ (x i).1 ⊆ b.1) := by
  have hfin₁ : (a.1 \ b.1).Finite := hfin.subset Set.subset_union_left
  have hfin₂ : (b.1 \ a.1).Finite := hfin.subset Set.subset_union_right
  obtain ⟨n₁, x₁, hx₁0, hx₁last, hadj₁, hinc₁⟩ := exists_remove_chain a hfin₁ Set.sdiff_subset
  have hmid : (x₁ (Fin.last n₁)).1 = b.1 \ (b.1 \ a.1) := by
    rw [hx₁last]
    ext w
    simp only [Set.mem_sdiff]
    tauto
  obtain ⟨n₂, x₂, hx₂0, hx₂last, hadj₂, hinc₂⟩ :=
    exists_add_chain b hfin₂ Set.sdiff_subset (x₁ (Fin.last n₁)) hmid
  let z : Fin (n₁ + n₂ + 1) → IndepSubset G := fun i ↦
    if h : i.val ≤ n₁ then x₁ ⟨i.val, by omega⟩ else x₂ ⟨i.val - n₁, by omega⟩
  refine ⟨n₁ + n₂, z, ?_, ?_, ?_, ?_⟩
  · simp [z, hx₁0]
  · by_cases hn₂ : n₂ = 0
    · subst hn₂
      have hlast : z (Fin.last (n₁ + 0)) = x₁ (Fin.last n₁) := by
        simp [z, Fin.last]
      rw [hlast, ← hx₂0]
      simpa using hx₂last
    · have hnot : ¬ (n₁ + n₂ ≤ n₁) := by omega
      have hsub : n₁ + n₂ - n₁ = n₂ := by omega
      simp only [z, Fin.val_last, hnot, ↓reduceDIte]
      convert hx₂last using 2
      exact Fin.ext hsub
  · intro i
    by_cases hlt : i.val < n₁
    · have h1 : i.val ≤ n₁ := by omega
      have h2 : i.val + 1 ≤ n₁ := by omega
      simp only [z, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      exact hadj₁ ⟨i.val, hlt⟩
    · by_cases heq : i.val = n₁
      · have h1 : i.val ≤ n₁ := by omega
        have h2 : ¬ (i.val + 1 ≤ n₁) := by omega
        have hn₂_pos : 0 < n₂ := by omega
        simp only [z, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
        have hx1 : (⟨i.val, by omega⟩ : Fin (n₁ + 1)) = Fin.last n₁ := by
          apply Fin.ext; simp [heq]
        have hx2 : (⟨i.val + 1 - n₁, by omega⟩ : Fin (n₂ + 1)) =
            (⟨0, hn₂_pos⟩ : Fin n₂).succ := by
          apply Fin.ext; simp [heq]
        rw [hx1, hx2, ← hx₂0]
        exact hadj₂ ⟨0, hn₂_pos⟩
      · have h1 : ¬ (i.val ≤ n₁) := by omega
        have h2 : ¬ (i.val + 1 ≤ n₁) := by omega
        simp only [z, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
        have hidx : i.val - n₁ < n₂ := by omega
        have hcast : (⟨i.val - n₁, by omega⟩ : Fin (n₂ + 1)) =
            (⟨i.val - n₁, hidx⟩ : Fin n₂).castSucc := by
          apply Fin.ext; simp
        have hsucc : (⟨i.val + 1 - n₁, by omega⟩ : Fin (n₂ + 1)) =
            (⟨i.val - n₁, hidx⟩ : Fin n₂).succ := by
          apply Fin.ext; simp; omega
        rw [hcast, hsucc]
        exact hadj₂ ⟨i.val - n₁, hidx⟩
  · intro i
    by_cases h : i.val ≤ n₁
    · simp only [z, h, ↓reduceDIte]
      exact Or.inl (hinc₁ ⟨i.val, by omega⟩)
    · simp only [z, h, ↓reduceDIte]
      exact Or.inr (hinc₂ ⟨i.val - n₁, by omega⟩)

/-- A walk in `fibCube G` connects vertices whose symmetric difference is finite. -/
private lemma finite_symmDiff_of_walk {G : Hypergraph α} {a b : IndepSubset G}
    (w : (fibCube G).Walk a b) : (a.1 ∆ b.1).Finite := by
  induction w with
  | nil => simp
  | @cons u v w hadj _ ih =>
    obtain ⟨x, hx⟩ := hadj
    have hsub : u.1 ∆ w.1 ⊆ (u.1 ∆ v.1) ∪ (v.1 ∆ w.1) := by
      intro z hz
      simp only [Set.mem_union, Set.mem_symmDiff] at hz ⊢
      tauto
    refine (Set.Finite.union ?_ ih).subset hsub
    rw [hx]
    exact Set.finite_singleton x

/-- An adjacent sequence in `SimpleGraph` yields `Reachable` between its endpoints. -/
private lemma reachable_of_chain {V : Type*} {G : SimpleGraph V} {n : ℕ} (x : Fin (n + 1) → V)
    (hadj : ∀ i : Fin n, G.Adj (x i.castSucc) (x i.succ)) :
    G.Reachable (x 0) (x (Fin.last n)) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    have hprev := ih (fun i ↦ x i.castSucc) (fun i ↦ hadj i.castSucc)
    have hstep := (hadj (Fin.last n)).reachable
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := by
      apply Fin.ext; simp
    have h1 : (Fin.last n).castSucc = (Fin.last n : Fin (n + 1)).castSucc := rfl
    have h2 : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := by
      apply Fin.ext; simp
    rw [h0] at hprev
    rw [h2] at hstep
    exact hprev.trans hstep

/-- Two independent subsets of `G` lie in the same connected component of `fibCube G` iff their
symmetric difference is finite. -/
theorem reachable_fibCube_iff {G : Hypergraph α} {s r : IndepSubset G} :
    (fibCube G).Reachable s r ↔ (s.1 ∆ r.1).Finite := by
  constructor
  · rintro ⟨w⟩
    exact finite_symmDiff_of_walk w
  · intro hfin
    obtain ⟨n, x, hx0, hxn, hadj, -⟩ := exists_removeAdd_chain hfin
    rw [← hx0, ← hxn]
    exact reachable_of_chain x hadj

/-- The connected component `Γ_G(s)` of `fibCube G` containing `s` consists precisely of those
independent subsets of `G` whose symmetric difference with `s` is finite. -/
theorem mem_connectedComponentMk_fibCube_iff {G : Hypergraph α} {s r : IndepSubset G} :
    r ∈ (fibCube G).connectedComponentMk s ↔ (s.1 ∆ r.1).Finite := by
  change (fibCube G).connectedComponentMk r = (fibCube G).connectedComponentMk s ↔ _
  rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm, reachable_fibCube_iff]

end FibCube

section MapSetAndIso

variable {α β : Type*}

/-- `Hypergraph.mapSet` preserves subset inclusions. -/
theorem mapSet_mono {S : Hypergraph α} {T : Hypergraph β} (e : V(S) ≃ V(T)) {a b : Set α}
    (h : a ⊆ b) : Hypergraph.mapSet e a ⊆ Hypergraph.mapSet e b := by
  intro y hy
  obtain ⟨x, hxa, rfl⟩ := (Hypergraph.mem_mapSet_iff e).mp hy
  exact (Hypergraph.mem_mapSet_iff e).mpr ⟨x, h hxa, rfl⟩

/-- `Hypergraph.mapSet` sends a singleton `{v.1}` (`v : V(S)`) to `{(e v).1}`. -/
theorem mapSet_singleton {S : Hypergraph α} {T : Hypergraph β} (e : V(S) ≃ V(T)) (v : V(S)) :
    Hypergraph.mapSet e {v.1} = {(e v).1} := by
  ext y
  rw [Hypergraph.mem_mapSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxv : x = v := Subtype.ext hx
    rw [hxv]
  · rintro rfl
    exact ⟨v, rfl, rfl⟩

/-- `Hypergraph.mapSet` commutes with symmetric difference. -/
theorem mapSet_symmDiff {S : Hypergraph α} {T : Hypergraph β} (e : V(S) ≃ V(T))
    (a b : Set α) :
    Hypergraph.mapSet e (a ∆ b) = Hypergraph.mapSet e a ∆ Hypergraph.mapSet e b := by
  ext y
  by_cases hy : y ∈ V(T)
  · set x : V(S) := e.symm ⟨y, hy⟩
    have hxy : (e x : β) = y := by simp [x]
    rw [← hxy, Set.mem_symmDiff, Hypergraph.val_mem_mapSet_iff, Hypergraph.val_mem_mapSet_iff,
      Hypergraph.val_mem_mapSet_iff, Set.mem_symmDiff]
  · have h1 : y ∉ Hypergraph.mapSet e (a ∆ b) :=
      fun h ↦ hy (Hypergraph.mapSet_subset_vertexSet e _ h)
    have h2 : y ∉ Hypergraph.mapSet e a :=
      fun h ↦ hy (Hypergraph.mapSet_subset_vertexSet e _ h)
    have h3 : y ∉ Hypergraph.mapSet e b :=
      fun h ↦ hy (Hypergraph.mapSet_subset_vertexSet e _ h)
    simp only [Set.mem_symmDiff, h1, h2, h3, false_and, or_self]

/-- `Hypergraph.mapSet` commutes with set difference. -/
theorem mapSet_diff {S : Hypergraph α} {T : Hypergraph β} (e : V(S) ≃ V(T)) (a b : Set α) :
    Hypergraph.mapSet e (a \ b) = Hypergraph.mapSet e a \ Hypergraph.mapSet e b := by
  ext y
  by_cases hy : y ∈ V(T)
  · set x : V(S) := e.symm ⟨y, hy⟩
    have hxy : (e x : β) = y := by simp [x]
    rw [← hxy, Set.mem_sdiff, Hypergraph.val_mem_mapSet_iff, Hypergraph.val_mem_mapSet_iff,
      Hypergraph.val_mem_mapSet_iff, Set.mem_sdiff]
  · have h1 : y ∉ Hypergraph.mapSet e (a \ b) :=
      fun h ↦ hy (Hypergraph.mapSet_subset_vertexSet e _ h)
    have h2 : y ∉ Hypergraph.mapSet e a :=
      fun h ↦ hy (Hypergraph.mapSet_subset_vertexSet e _ h)
    simp [h1, h2]

/-- A hypergraph isomorphism maps independent subsets of `S` to independent subsets of `T`. -/
theorem isStrongIndep_mapSet_of_iso {S : Hypergraph α} {T : Hypergraph β} (φ : S.Iso T)
    {s : Set α} (hs : s ⊆ V(S)) (hind : S.IsStrongIndep s) :
    T.IsStrongIndep (φ.mapSet s) := by
  intro f hf hfsub
  have he : φ.symm.mapSet f ∈ E(S) := φ.symm_mapSet_mem_edgeSet hf
  refine hind (φ.symm.mapSet f) he ?_
  have hsub := mapSet_mono φ.toEquiv.symm hfsub
  rwa [Hypergraph.Iso.mapSet_def, Hypergraph.mapSet_symm_mapSet φ.toEquiv hs] at hsub

/-- Pushforward of an `IndepSubset S` along a hypergraph isomorphism `φ : S.Iso T`. -/
def mapIndepSubset {S : Hypergraph α} {T : Hypergraph β} (φ : S.Iso T) (s : IndepSubset S) :
    IndepSubset T :=
  ⟨φ.mapSet s.1, φ.mapSet_subset_vertexSet s.1, isStrongIndep_mapSet_of_iso φ s.2.1 s.2.2⟩

/-- Underlying set of `mapIndepSubset φ s`. -/
@[simp]
theorem mapIndepSubset_val {S : Hypergraph α} {T : Hypergraph β} (φ : S.Iso T)
    (s : IndepSubset S) : (mapIndepSubset φ s).1 = φ.mapSet s.1 := by rfl

/-- Graph isomorphism `fibCube S ≃g fibCube T` induced by a hypergraph isomorphism `φ : S.Iso T`. -/
def fibCubeIsoOfHypergraphIso {S : Hypergraph α} {T : Hypergraph β} (φ : S.Iso T) :
    fibCube S ≃g fibCube T where
  toFun := mapIndepSubset φ
  invFun := mapIndepSubset φ.symm
  left_inv s := Subtype.ext (by simp [φ.symm_mapSet_mapSet s.2.1])
  right_inv t := Subtype.ext (by simp [φ.mapSet_symm_mapSet t.2.1])
  map_rel_iff' := by
    intro a b
    change (∃ w : β, (mapIndepSubset φ a).1 ∆ (mapIndepSubset φ b).1 = {w}) ↔
      ∃ v : α, a.1 ∆ b.1 = {v}
    simp only [mapIndepSubset_val, Hypergraph.Iso.mapSet_def]
    constructor
    · rintro ⟨w, hw⟩
      have hwV : w ∈ V(T) :=
        mem_vertexSet_of_symmDiff_eq_singleton (s := mapIndepSubset φ a) (t := mapIndepSubset φ b)
          hw
      refine ⟨(φ.toEquiv.symm ⟨w, hwV⟩).1, ?_⟩
      have h1 : Hypergraph.mapSet φ.toEquiv.symm
          (Hypergraph.mapSet φ.toEquiv (a.1 ∆ b.1)) =
          Hypergraph.mapSet φ.toEquiv.symm {w} := by
        rw [mapSet_symmDiff, hw]
      have hsub : a.1 ∆ b.1 ⊆ V(S) := by
        intro x hx
        rcases hx with ⟨hxa, -⟩ | ⟨hxb, -⟩
        · exact a.2.1 hxa
        · exact b.2.1 hxb
      rw [Hypergraph.mapSet_symm_mapSet φ.toEquiv hsub,
        mapSet_singleton φ.toEquiv.symm ⟨w, hwV⟩] at h1
      exact h1
    · rintro ⟨v, hv⟩
      have hvV : v ∈ V(S) := mem_vertexSet_of_symmDiff_eq_singleton hv
      refine ⟨(φ.toEquiv ⟨v, hvV⟩).1, ?_⟩
      rw [← mapSet_symmDiff, hv, mapSet_singleton φ.toEquiv ⟨v, hvV⟩]

/-- Evaluation of `fibCubeIsoOfHypergraphIso`. -/
@[simp]
theorem fibCubeIsoOfHypergraphIso_apply {S : Hypergraph α} {T : Hypergraph β} (φ : S.Iso T)
    (s : IndepSubset S) :
    (fibCubeIsoOfHypergraphIso φ s).1 = φ.mapSet s.1 := by rfl

/-- Graph isomorphism between connected components `Γ_S(s) ≃g Γ_T(φ[s])` induced by a hypergraph
isomorphism `φ : S.Iso T`. -/
def componentIsoOfHypergraphIso {S : Hypergraph α} {T : Hypergraph β} (φ : S.Iso T)
    (s : IndepSubset S) :
    ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk (mapIndepSubset φ s)).toSimpleGraph where
  toFun r :=
    ⟨mapIndepSubset φ r.1, by
      have h := r.2
      rw [mem_connectedComponentMk_fibCube_iff] at h ⊢
      rw [mapIndepSubset_val, mapIndepSubset_val, Hypergraph.Iso.mapSet_def,
        Hypergraph.Iso.mapSet_def, ← mapSet_symmDiff]
      have hsub : s.1 ∆ r.1.1 ⊆ V(S) := by
        intro x hx
        rcases hx with ⟨hxs, -⟩ | ⟨hxr, -⟩
        · exact s.2.1 hxs
        · exact r.1.2.1 hxr
      exact (Hypergraph.finite_mapSet_iff φ.toEquiv hsub).mpr h⟩
  invFun r :=
    ⟨mapIndepSubset φ.symm r.1, by
      have h := r.2
      rw [mem_connectedComponentMk_fibCube_iff] at h ⊢
      have hsub : (mapIndepSubset φ s).1 ∆ r.1.1 ⊆ V(T) := by
        intro x hx
        rcases hx with ⟨hxs, -⟩ | ⟨hxr, -⟩
        · exact (mapIndepSubset φ s).2.1 hxs
        · exact r.1.2.1 hxr
      have hfin := (Hypergraph.finite_mapSet_iff φ.toEquiv.symm hsub).mpr h
      rw [mapSet_symmDiff, mapIndepSubset_val, Hypergraph.Iso.mapSet_def,
        Hypergraph.mapSet_symm_mapSet φ.toEquiv s.2.1] at hfin
      exact hfin⟩
  left_inv r := Subtype.ext (Subtype.ext (by simp [φ.symm_mapSet_mapSet r.1.2.1]))
  right_inv r := Subtype.ext (Subtype.ext (by simp [φ.mapSet_symm_mapSet r.1.2.1]))
  map_rel_iff' := by
    intro a b
    exact (fibCubeIsoOfHypergraphIso φ).map_rel_iff'

/-- Evaluation of `componentIsoOfHypergraphIso`. -/
@[simp]
theorem componentIsoOfHypergraphIso_apply {S : Hypergraph α} {T : Hypergraph β} (φ : S.Iso T)
    (s : IndepSubset S) (r : (fibCube S).connectedComponentMk s) :
    (componentIsoOfHypergraphIso φ s r).1.1 = φ.mapSet r.1.1 := by rfl

end MapSetAndIso

end Papers.arxiv_2312_05242
