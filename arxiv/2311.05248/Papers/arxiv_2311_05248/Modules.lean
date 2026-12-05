module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjin Li, "A General Space of Belief
   Updates for Model Misspecification in Bayesian Networks", arXiv:2311.05248 (v1),
   https://arxiv.org/abs/2311.05248. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Combinatorics.Digraph.ArrowWalk

/-!
# Modules, Module Merging, and Undirected/Directed Module Graphs

This module formalizes Section 2.1 (`\label{section_definitions}`) and Section 2.2
(`\label{section_module_graphs}`) of Tianjin Li, *A General Space of Belief Updates for Model
Misspecification in Bayesian Networks* (`arXiv:2311.05248v1`), building directly on canonical
`Digraph`, `Finpartition`, `SimpleGraph`, and `TauCeti.ReachableAvoiding` carriers.

## Main declarations

- `Papers.«arxiv-2311.05248».moduleVertices`,
  `Papers.«arxiv-2311.05248».moduleVerticesFinset` (Definition 1, `\label{moduledef}`)
- `Papers.«arxiv-2311.05248».mem_moduleVertices_iff_mem_or_adj_reachableAvoiding`
- `Papers.«arxiv-2311.05248».moduleVertices_biUnion_parts`,
  `Papers.«arxiv-2311.05248».moduleVerticesFinset_sup_parts`
  (Proposition 1, `\label{prop_unique_module}`)
- `Papers.«arxiv-2311.05248».undirectedModuleGraph`
  (Definition 2, `\label{modulegraphdef}`)
- `Papers.«arxiv-2311.05248».IsDirectedModuleGraph`,
  `Papers.«arxiv-2311.05248».exists_isDirectedModuleGraph` (Definition 3)
- `Papers.«arxiv-2311.05248».moduleSetOfParam`, `Papers.«arxiv-2311.05248».sharedParams`,
  `Papers.«arxiv-2311.05248».uniqueParams`, `Papers.«arxiv-2311.05248».isolatedParams`

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Definition 1 (`\label{moduledef}`, `main.tex:125-131`): `moduleVertices`
  - Proposition 1 (`\label{prop_unique_module}`, `main.tex:135-140`):
    `moduleVertices_biUnion_parts`
  - Definition 2 (`\label{modulegraphdef}`, `main.tex:148-150`): `undirectedModuleGraph`
  - Definition 3 (`main.tex:153-155`): `IsDirectedModuleGraph`
-/

public section

namespace Papers.arxiv_2311_05248

open Function Relation

section Modules

variable {V : Type*}

/-- **Module vertices** (`\label{moduledef}`, `main.tex:125-131`): given a directed graph `D`,
a data-node subset `X : Finset V`, and a subset `B : Finset V` (intended as a block of a partition
of `X`), `moduleVertices D X B` is the set of vertices collected from all directed walks ending in
`B` by taking either the full walk if it avoids `X \ B`, or its suffix starting at its last visit
to `X \ B`. -/
def moduleVertices (D : Digraph V) (X B : Finset V) : Set V :=
  {v : V | ∃ (u Y : V) (p : TauCeti.ArrowWalk D.AdjHom u Y), Y ∈ B ∧
    (((∀ z ∈ p.vertices, z ∉ (X : Set V) \ (B : Set V)) ∧ v ∈ p.vertices) ∨
      ∃ (Z : V) (p₁ : TauCeti.ArrowWalk D.AdjHom u Z)
        (p₂ : TauCeti.ArrowWalk D.AdjHom Z Y),
        p = p₁.comp p₂ ∧ Z ∈ (X : Set V) \ (B : Set V) ∧
        (∀ z ∈ p₂.vertices.tail, z ∉ (X : Set V) \ (B : Set V)) ∧
        v ∈ p₂.vertices)}

/-- Definitional unfolding for `moduleVertices`. -/
lemma moduleVertices_def (D : Digraph V) (X B : Finset V) :
    moduleVertices D X B =
      {v : V | ∃ (u Y : V) (p : TauCeti.ArrowWalk D.AdjHom u Y), Y ∈ B ∧
        (((∀ z ∈ p.vertices, z ∉ (X : Set V) \ (B : Set V)) ∧ v ∈ p.vertices) ∨
          ∃ (Z : V) (p₁ : TauCeti.ArrowWalk D.AdjHom u Z)
            (p₂ : TauCeti.ArrowWalk D.AdjHom Z Y),
            p = p₁.comp p₂ ∧ Z ∈ (X : Set V) \ (B : Set V) ∧
            (∀ z ∈ p₂.vertices.tail, z ∉ (X : Set V) \ (B : Set V)) ∧
            v ∈ p₂.vertices)} := by rfl

private lemma arrowWalk_vertices_ne_nil {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) : p.vertices ≠ [] := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  simp

private lemma arrowWalk_vertices_head? {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) : p.vertices.head? = some s := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl

private lemma exists_suffix_of_mem_vertices {D : Digraph V} {u Y v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u Y) (hv : v ∈ p.vertices) :
    ∃ q : TauCeti.ArrowWalk D.AdjHom v Y,
      ∀ z ∈ q.vertices.tail, z ∈ p.vertices.tail := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨.nil _, fun z hz ↦ by simp at hz⟩
  | @cons x z p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with hv | rfl
    · obtain ⟨q, hq⟩ := ih hv
      refine ⟨q.cons e, fun w hw ↦ ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at hw ⊢
      cases hqv : q.vertices with
      | nil => exact absurd hqv (arrowWalk_vertices_ne_nil q)
      | cons a l =>
        rw [hqv] at hw
        have htail : (a :: l ++ [z]).tail = l ++ [z] := rfl
        rw [htail, List.mem_append, List.mem_singleton] at hw
        have hmem_tail : ∀ t, t ∈ l → t ∈ p.vertices.tail := fun t ht ↦
          hq t (by rw [hqv]; exact ht)
        cases hpv : p.vertices with
        | nil => exact absurd hpv (arrowWalk_vertices_ne_nil p)
        | cons b m =>
          have htail2 : (b :: m ++ [z]).tail = m ++ [z] := rfl
          rw [show TauCeti.ArrowWalk.vertices p = b :: m from hpv,
            htail2, List.mem_append, List.mem_singleton]
          rcases hw with hw | rfl
          · exact Or.inl (by have := hmem_tail w hw; rwa [hpv] at this)
          · exact Or.inr rfl
    · exact ⟨.nil _, fun w hw ↦ by simp at hw⟩

private lemma tail_reachableAvoiding_of_walk {D : Digraph V} {v Y : V} {F : Set V}
    (q : TauCeti.ArrowWalk D.AdjHom v Y) (hq : ∀ z ∈ q.vertices.tail, z ∉ F) :
    v = Y ∨ ∃ w : V, D.Adj v w ∧ TauCeti.ReachableAvoiding D.AdjHom F w Y := by
  have hchain : q.vertices.IsChain (fun a b ↦ Nonempty (D.AdjHom a b)) :=
    TauCeti.ArrowWalk.isChain_vertices q
  have hhead : q.vertices.head? = some v := arrowWalk_vertices_head? q
  have hlast : q.vertices.getLast? = some Y := TauCeti.ArrowWalk.vertices_getLast? q
  cases hqv : q.vertices with
  | nil => simp [hqv] at hhead
  | cons a l =>
    rw [hqv] at hhead hlast hchain hq
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl hlast
    | cons w rest =>
      right
      have hcc := List.isChain_cons_cons.mp hchain
      have hvw : D.Adj a w := hcc.1.some.down
      have hlast_tail : (w :: rest).getLast? = some Y := by
        simpa [List.getLast?_cons_cons] using hlast
      obtain ⟨r, hr⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hcc.2 rfl hlast_tail
      refine ⟨w, hvw, TauCeti.reachableAvoiding_def.mpr
        ⟨r, fun z hz ↦ hq z (by simp only [List.tail_cons]; rw [← hr]; exact hz)⟩⟩

/-- Exact characterization of `moduleVertices D X B`: a vertex `v` lies in the module for `B`
if and only if `v ∈ B` or there is an edge `D.Adj v w` followed by a directed walk from `w` to
some `Y ∈ B` avoiding `X \ B`. -/
theorem mem_moduleVertices_iff_mem_or_adj_reachableAvoiding {D : Digraph V} {X B : Finset V}
    {v : V} :
    v ∈ moduleVertices D X B ↔
      v ∈ B ∨ ∃ w Y : V, Y ∈ B ∧ D.Adj v w ∧
        TauCeti.ReachableAvoiding D.AdjHom ((X : Set V) \ (B : Set V)) w Y := by
  constructor
  · rintro ⟨u, Y, p, hYB, h1 | ⟨Z, p₁, p₂, rfl, _, hp2_tail, hv2⟩⟩
    · obtain ⟨q, hq⟩ := exists_suffix_of_mem_vertices p h1.2
      have hq_tail : ∀ z ∈ q.vertices.tail, z ∉ (X : Set V) \ (B : Set V) :=
        fun z hz ↦ h1.1 z (List.mem_of_mem_tail (hq z hz))
      rcases tail_reachableAvoiding_of_walk q hq_tail with rfl | ⟨w, hvw, hw⟩
      · exact Or.inl hYB
      · exact Or.inr ⟨w, Y, hYB, hvw, hw⟩
    · obtain ⟨q, hq⟩ := exists_suffix_of_mem_vertices p₂ hv2
      have hq_tail : ∀ z ∈ q.vertices.tail, z ∉ (X : Set V) \ (B : Set V) :=
        fun z hz ↦ hp2_tail z (hq z hz)
      rcases tail_reachableAvoiding_of_walk q hq_tail with rfl | ⟨w, hvw, hw⟩
      · exact Or.inl hYB
      · exact Or.inr ⟨w, Y, hYB, hvw, hw⟩
  · rintro (hvB | ⟨w, Y, hYB, hvw, hreach⟩)
    · refine ⟨v, v, .nil v, hvB, .inl ⟨?_, ?_⟩⟩
      · intro z hz
        rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
        subst hz
        exact fun hmem ↦ hmem.2 hvB
      · simp
    · obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
      let step : TauCeti.ArrowWalk D.AdjHom v w := (TauCeti.ArrowWalk.nil v).cons ⟨hvw⟩
      let p : TauCeti.ArrowWalk D.AdjHom v Y := step.comp q
      have hpv : p.vertices = v :: q.vertices :=
        TauCeti.ArrowWalk.vertices_nil_cons_comp ⟨hvw⟩ q
      by_cases hvF : v ∈ (X : Set V) \ (B : Set V)
      · refine ⟨v, Y, p, hYB, .inr ⟨v, .nil v, p,
          (@Quiver.Path.nil_comp V ⟨D.AdjHom⟩ _ _ p).symm, hvF, ?_, ?_⟩⟩
        · simpa [hpv] using hq
        · simp [hpv]
      · refine ⟨v, Y, p, hYB, .inl ⟨?_, ?_⟩⟩
        · intro z hz
          rw [hpv, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hvF
          · exact hq z hz
        · simp [hpv]

/-- Every data vertex in `B` belongs to its module `moduleVertices D X B`. -/
theorem subset_moduleVertices (D : Digraph V) (X B : Finset V) :
    (B : Set V) ⊆ moduleVertices D X B := fun _ hv ↦
  mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr (Or.inl hv)

/-- Every vertex of `moduleVertices D X B` reaches some data vertex `Y ∈ B` in `D`. -/
theorem reflTransGen_of_mem_moduleVertices {D : Digraph V} {X B : Finset V} {v : V}
    (hv : v ∈ moduleVertices D X B) : ∃ Y ∈ B, ReflTransGen D.Adj v Y := by
  rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hv with
    hvB | ⟨w, Y, hYB, hvw, hreach⟩
  · exact ⟨v, hvB, .refl⟩
  · obtain ⟨q, -⟩ := TauCeti.reachableAvoiding_def.mp hreach
    exact ⟨Y, hYB, .head hvw (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩)⟩

/-- The module generated by the empty subset `∅` is empty. -/
@[simp] theorem moduleVertices_empty (D : Digraph V) (X : Finset V) :
    moduleVertices D X ∅ = ∅ := by
  ext v
  simp [mem_moduleVertices_iff_mem_or_adj_reachableAvoiding]

/-- Every parent of a vertex `v ∈ moduleVertices D X B` with `v ∉ (X : Set V) \ B` also lies in
`moduleVertices D X B`. -/
theorem inNeighborSet_subset_moduleVertices {D : Digraph V} {X B : Finset V} {v : V}
    (hv : v ∈ moduleVertices D X B) (hv_not : v ∉ (X : Set V) \ (B : Set V)) :
    D.inNeighborSet v ⊆ moduleVertices D X B := by
  intro u hu
  have huv : D.Adj u v := Digraph.mem_inNeighborSet_iff.mp hu
  rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hv with
    hvB | ⟨w, Y, hYB, hvw, hreach⟩
  · refine mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
      (Or.inr ⟨v, v, hvB, huv, TauCeti.reachableAvoiding_def.mpr ⟨.nil v, fun z hz ↦ ?_⟩⟩)
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
    subst hz
    exact hv_not
  · obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
    let step : TauCeti.ArrowWalk D.AdjHom v w := (TauCeti.ArrowWalk.nil v).cons ⟨hvw⟩
    let p : TauCeti.ArrowWalk D.AdjHom v Y := step.comp q
    have hpv : p.vertices = v :: q.vertices :=
      TauCeti.ArrowWalk.vertices_nil_cons_comp ⟨hvw⟩ q
    refine mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
      (Or.inr ⟨v, Y, hYB, huv, TauCeti.reachableAvoiding_def.mpr ⟨p, fun z hz ↦ ?_⟩⟩)
    rw [hpv, List.mem_cons] at hz
    exact hz.elim (fun hzv ↦ hzv ▸ hv_not) (hq z)

private lemma exists_first_prefix_in_set_list {D : Digraph V} :
    ∀ (l : List V) {w Y : V} (S : Set V),
      l.IsChain (fun a b ↦ Nonempty (D.AdjHom a b)) →
      l.head? = some w → l.getLast? = some Y → Y ∈ S →
      ∃ Y' ∈ S, ∃ q' : TauCeti.ArrowWalk D.AdjHom w Y',
        (∀ z ∈ q'.vertices, z ∈ l) ∧ ∀ z ∈ q'.vertices.dropLast, z ∉ S
  | [], _, _, _, _, hhead, _, _ => by simp at hhead
  | [a], w, Y, S, _, hhead, hlast, hYS => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact ⟨a, hYS, .nil a, fun z hz ↦ by
      rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz; simp [hz],
      fun z hz ↦ by simp at hz⟩
  | a :: b :: rest, w, Y, S, hchain, hhead, hlast, hYS => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    by_cases ha : a ∈ S
    · refine ⟨a, ha, .nil a, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
        simp [hz]
      · simp at hz
    · have hcc := List.isChain_cons_cons.mp hchain
      have hlast_tail : (b :: rest).getLast? = some Y := by
        simpa [List.getLast?_cons_cons] using hlast
      obtain ⟨Y', hY'S, r, hr_sub, hr_drop⟩ :=
        exists_first_prefix_in_set_list (b :: rest) S hcc.2 rfl hlast_tail hYS
      let q' : TauCeti.ArrowWalk D.AdjHom a Y' := ((TauCeti.ArrowWalk.nil a).cons hcc.1.some).comp r
      have hqv : q'.vertices = a :: r.vertices :=
        TauCeti.ArrowWalk.vertices_nil_cons_comp hcc.1.some r
      have hne_r : r.vertices ≠ [] := arrowWalk_vertices_ne_nil r
      refine ⟨Y', hY'S, q', fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [hqv, List.mem_cons] at hz
        exact hz.elim (fun hza ↦ hza ▸ List.mem_cons_self)
          fun hzr ↦ List.mem_cons_of_mem _ (hr_sub z hzr)
      · rw [hqv, List.dropLast_cons_of_ne_nil hne_r, List.mem_cons] at hz
        exact hz.elim (fun hza ↦ hza ▸ ha) (hr_drop z)

private lemma mem_dropLast_or_eq_last {D : Digraph V} {w Y' : V}
    {q : TauCeti.ArrowWalk D.AdjHom w Y'} {z : V}
    (hz : z ∈ q.vertices) : z ∈ q.vertices.dropLast ∨ z = Y' := by
  have hne : q.vertices ≠ [] := arrowWalk_vertices_ne_nil q
  have hlast : q.vertices.getLast hne = Y' := by
    have := TauCeti.ArrowWalk.vertices_getLast? q
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at this
    exact Option.some.inj this
  have heq : q.vertices.dropLast ++ [q.vertices.getLast hne] = q.vertices :=
    List.dropLast_append_getLast hne
  rw [hlast] at heq
  rw [← heq, List.mem_append, List.mem_singleton] at hz
  exact hz

/-- Binary union property (special case of Proposition 1, `\label{prop_unique_module}`):
forming a module from `B₁ ∪ B₂` yields the union of the modules for `B₁` and `B₂`. -/
theorem moduleVertices_union [DecidableEq V] (D : Digraph V) (X B₁ B₂ : Finset V) :
    moduleVertices D X (B₁ ∪ B₂) = moduleVertices D X B₁ ∪ moduleVertices D X B₂ := by
  ext v
  simp only [Set.mem_union, mem_moduleVertices_iff_mem_or_adj_reachableAvoiding, Finset.mem_union]
  constructor
  · rintro ((hv₁ | hv₂) | ⟨w, Y, hY, hvw, hreach⟩)
    · exact Or.inl (Or.inl hv₁)
    · exact Or.inr (Or.inl hv₂)
    · obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hchain := TauCeti.ArrowWalk.isChain_vertices q
      have hhead : q.vertices.head? = some w := arrowWalk_vertices_head? q
      have hlast : q.vertices.getLast? = some Y := TauCeti.ArrowWalk.vertices_getLast? q
      have hYS : Y ∈ ((B₁ ∪ B₂ : Finset V) : Set V) := by simpa using hY
      obtain ⟨Y', hY'S, q', hq'_sub, hq'_drop⟩ :=
        exists_first_prefix_in_set_list q.vertices ((B₁ ∪ B₂ : Finset V) : Set V)
          hchain hhead hlast hYS
      have hnot_out : ∀ z ∈ q'.vertices.dropLast, z ∉ (X : Set V) := by
        intro z hz hzX
        have hzq : z ∈ q.vertices := hq'_sub z (List.mem_of_mem_dropLast hz)
        exact hq z hzq ⟨hzX, fun hzB ↦ hq'_drop z hz (by simpa using hzB)⟩
      rcases show Y' ∈ B₁ ∨ Y' ∈ B₂ by simpa using hY'S with hY'₁ | hY'₂
      · refine Or.inl (Or.inr ⟨w, Y', hY'₁, hvw,
          TauCeti.reachableAvoiding_def.mpr ⟨q', fun z hz ↦ ?_⟩⟩)
        rcases mem_dropLast_or_eq_last hz with hz_drop | rfl
        · exact fun hzX ↦ hnot_out z hz_drop hzX.1
        · exact fun hmem ↦ hmem.2 hY'₁
      · refine Or.inr (Or.inr ⟨w, Y', hY'₂, hvw,
          TauCeti.reachableAvoiding_def.mpr ⟨q', fun z hz ↦ ?_⟩⟩)
        rcases mem_dropLast_or_eq_last hz with hz_drop | rfl
        · exact fun hzX ↦ hnot_out z hz_drop hzX.1
        · exact fun hmem ↦ hmem.2 hY'₂
  · rintro ((hv₁ | ⟨w, Y, hY₁, hvw, hq⟩) | (hv₂ | ⟨w, Y, hY₂, hvw, hq⟩))
    · exact Or.inl (Or.inl hv₁)
    · refine Or.inr ⟨w, Y, Or.inl hY₁, hvw, hq.mono ?_⟩
      intro z ⟨hzX, hzB⟩
      exact ⟨hzX, fun hz₁ ↦ hzB (Finset.mem_coe.mpr (Finset.mem_union_left B₂ hz₁))⟩
    · exact Or.inl (Or.inr hv₂)
    · refine Or.inr ⟨w, Y, Or.inr hY₂, hvw, hq.mono ?_⟩
      intro z ⟨hzX, hzB⟩
      exact ⟨hzX, fun hz₂ ↦ hzB (Finset.mem_coe.mpr (Finset.mem_union_right B₁ hz₂))⟩

/-- **Module merging identity** (Proposition 1, `\label{prop_unique_module}`, `main.tex:135-140`):
for any subset `I ⊆ P.parts` of a partition `P` of `X`, the union of the corresponding modules
`⋃ B ∈ I, moduleVertices D X B` equals the single module `moduleVertices D X (I.sup id)` formed
from `⋃ I`. -/
theorem moduleVertices_biUnion_parts [DecidableEq V] (D : Digraph V) {X : Finset V}
    (P : Finpartition X) (I : Finset (Finset V)) (_hI : I ⊆ P.parts) :
    (⋃ B ∈ I, moduleVertices D X B) = moduleVertices D X (I.sup id) := by
  clear _hI P
  induction I using Finset.induction_on with
  | empty => simp
  | @insert B I hBI ih =>
    rw [Finset.sup_insert, id_eq, moduleVertices_union, ← ih]
    ext v
    simp

/-- Finite set of vertices belonging to `moduleVertices D X B`. -/
noncomputable def moduleVerticesFinset [Fintype V] (D : Digraph V) (X B : Finset V) :
    Finset V := by
  classical exact (moduleVertices D X B).toFinset

/-- Membership characterization for `moduleVerticesFinset`. -/
@[simp] theorem mem_moduleVerticesFinset_iff [Fintype V] {D : Digraph V} {X B : Finset V}
    {v : V} :
    v ∈ moduleVerticesFinset D X B ↔ v ∈ moduleVertices D X B := by
  classical
  dsimp only [moduleVerticesFinset]
  rw [Set.mem_toFinset]

/-- Coercion of `moduleVerticesFinset` to `Set V` equals `moduleVertices`. -/
@[simp] theorem coe_moduleVerticesFinset [Fintype V] (D : Digraph V) (X B : Finset V) :
    (moduleVerticesFinset D X B : Set V) = moduleVertices D X B := by
  ext v; simp

/-- `Finset` form of Proposition 1 (`\label{prop_unique_module}`): merging a subset `I` of
partition blocks commutes with module formation under `Finset.biUnion`. -/
theorem moduleVerticesFinset_sup_parts [Fintype V] [DecidableEq V] (D : Digraph V)
    {X : Finset V} (P : Finpartition X) (I : Finset (Finset V)) (hI : I ⊆ P.parts) :
    I.biUnion (moduleVerticesFinset D X) = moduleVerticesFinset D X (I.sup id) := by
  apply Finset.coe_injective
  rw [Finset.coe_biUnion, coe_moduleVerticesFinset, ← moduleVertices_biUnion_parts D P I hI]
  ext v; simp

/-- On a finite acyclic digraph `D`, distinct nonempty pairwise-disjoint subsets of `X` induce
distinct modules `moduleVertices D X B`. -/
theorem moduleVertices_injOn_of_isAcyclic [Finite V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {X : Finset V} (P : Finpartition X) :
    Set.InjOn (moduleVertices D X) (P.parts : Set (Finset V)) := by
  let _ : Fintype V := Fintype.ofFinite V
  intro B₁ hB₁ B₂ hB₂ heq
  by_contra hne
  have hdisj : Disjoint B₁ B₂ := P.disjoint hB₁ hB₂ hne
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  let U : Finset V := B₁ ∪ B₂
  have hU_ne : U.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB₁)
    exact ⟨x, Finset.mem_union_left B₂ hx⟩
  obtain ⟨y, hyU, hy_max⟩ := U.exists_max_image (fun v ↦ (σ.symm v : ℕ)) hU_ne
  rcases Finset.mem_union.mp hyU with hy₁ | hy₂
  · have hyM₁ : y ∈ moduleVertices D X B₁ := subset_moduleVertices D X B₁ hy₁
    have hyM₂ : y ∈ moduleVertices D X B₂ := heq ▸ hyM₁
    obtain ⟨z, hz₂, hyz⟩ := reflTransGen_of_mem_moduleVertices hyM₂
    have hle : σ.symm y ≤ σ.symm z := hσ.symm_le_of_reflTransGen hyz
    have hle' : (σ.symm z : ℕ) ≤ (σ.symm y : ℕ) :=
      hy_max z (Finset.mem_union_right B₁ hz₂)
    have hsy : σ.symm y = σ.symm z := Fin.ext (le_antisymm (Fin.le_def.mp hle) hle')
    have hyz_eq : y = z := σ.symm.injective hsy
    exact Finset.disjoint_left.mp hdisj hy₁ (hyz_eq ▸ hz₂)
  · have hyM₂ : y ∈ moduleVertices D X B₂ := subset_moduleVertices D X B₂ hy₂
    have hyM₁ : y ∈ moduleVertices D X B₁ := heq.symm ▸ hyM₂
    obtain ⟨z, hz₁, hyz⟩ := reflTransGen_of_mem_moduleVertices hyM₁
    have hle : σ.symm y ≤ σ.symm z := hσ.symm_le_of_reflTransGen hyz
    have hle' : (σ.symm z : ℕ) ≤ (σ.symm y : ℕ) :=
      hy_max z (Finset.mem_union_left B₂ hz₁)
    have hsy : σ.symm y = σ.symm z := Fin.ext (le_antisymm (Fin.le_def.mp hle) hle')
    have hyz_eq : y = z := σ.symm.injective hsy
    exact Finset.disjoint_right.mp hdisj hy₂ (hyz_eq ▸ hz₁)

end Modules

section ModuleGraphs

variable {V : Type*} [DecidableEq V]

/-- **Undirected module graph** (`\label{modulegraphdef}`, `main.tex:148-150`): given a digraph
`D`, data nodes `X`, and a partition `P : Finpartition X`, `undirectedModuleGraph D X P` has
vertices indexed by `P.parts`, with an undirected edge between distinct blocks `A` and `B`
whenever their modules intersect in `V`. -/
def undirectedModuleGraph (D : Digraph V) (X : Finset V) (P : Finpartition X) :
    SimpleGraph P.parts where
  Adj A B := A ≠ B ∧ ¬ Disjoint (moduleVertices D X A.1) (moduleVertices D X B.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hdisj ↦ h.2 hdisj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `undirectedModuleGraph`. -/
@[simp] theorem undirectedModuleGraph_adj (D : Digraph V) (X : Finset V) (P : Finpartition X)
    {A B : P.parts} :
    (undirectedModuleGraph D X P).Adj A B ↔
      A ≠ B ∧ ¬ Disjoint (moduleVertices D X A.1) (moduleVertices D X B.1) := by rfl

/-- **Directed module graph** (Definition 3, `main.tex:153-155`): an acyclic orientation of the
undirected module graph `undirectedModuleGraph D X P`. -/
def IsDirectedModuleGraph (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (G_M : Digraph P.parts) : Prop :=
  G_M.IsOrientationOf (undirectedModuleGraph D X P) ∧ G_M.IsAcyclic

/-- Definitional unfolding of `IsDirectedModuleGraph`. -/
lemma isDirectedModuleGraph_def (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (G_M : Digraph P.parts) :
    IsDirectedModuleGraph D X P G_M =
      (G_M.IsOrientationOf (undirectedModuleGraph D X P) ∧ G_M.IsAcyclic) := by rfl

/-- Characterization of `IsDirectedModuleGraph`. -/
@[simp, grind =] theorem isDirectedModuleGraph_iff (D : Digraph V) (X : Finset V)
    (P : Finpartition X) {G_M : Digraph P.parts} :
    IsDirectedModuleGraph D X P G_M ↔
      G_M.IsOrientationOf (undirectedModuleGraph D X P) ∧ G_M.IsAcyclic := by rfl

/-- Every finite partition `P : Finpartition X` admits at least one directed module graph. -/
theorem exists_isDirectedModuleGraph (D : Digraph V) (X : Finset V) (P : Finpartition X) :
    ∃ G_M : Digraph P.parts, IsDirectedModuleGraph D X P G_M := by
  let H := undirectedModuleGraph D X P
  let σ : P.parts ≃ Fin (Fintype.card P.parts) := Fintype.equivFin P.parts
  let G_M : Digraph P.parts := ⟨fun A B ↦ H.Adj A B ∧ σ A < σ B⟩
  refine ⟨G_M, ?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext A B
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, G_M]
      intro h
      exact lt_asymm h.1.2 h.2.2
    · ext A B
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, G_M]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun hAB ↦ ?_⟩
      rcases lt_or_gt_of_ne (σ.injective.ne (H.ne_of_adj hAB)) with hlt | hgt
      exacts [.inl ⟨hAB, hlt⟩, .inr ⟨hAB.symm, hgt⟩]
  · exact Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨σ, fun _ _ h ↦ h.2⟩

end ModuleGraphs

section ParameterPartitions

variable {V : Type*} [DecidableEq V]

/-- The finite set `ℳ_θ` of modules (blocks `B : P.parts`) containing parameter `θ`. -/
noncomputable def moduleSetOfParam (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (θ : V) : Finset P.parts := by
  classical exact P.parts.attach.filter fun B : P.parts ↦ θ ∈ moduleVertices D X B.1

/-- Membership characterization for `moduleSetOfParam`. -/
@[simp] theorem mem_moduleSetOfParam_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {θ : V} {B : P.parts} :
    B ∈ moduleSetOfParam D X P θ ↔ θ ∈ moduleVertices D X B.1 := by
  classical
  dsimp only [moduleSetOfParam]
  simp

variable [Fintype V]

/-- The subset of hidden parameters `Θ = Xᶜ` in the bipartition `(X, Θ)` of `V`. -/
def paramNodes (X : Finset V) : Finset V := Xᶜ

/-- Membership in `paramNodes X` characterizes non-data vertices `θ ∉ X`. -/
@[simp] theorem mem_paramNodes_iff {X : Finset V} {θ : V} : θ ∈ paramNodes X ↔ θ ∉ X := by
  dsimp only [paramNodes]; simp

/-- **Shared parameters** `\underline{\Theta}` (`main.tex:160`): hidden parameters belonging
to two or more modules. -/
noncomputable def sharedParams (D : Digraph V) (X : Finset V) (P : Finpartition X) : Finset V :=
  (paramNodes X).filter fun θ ↦ 2 ≤ (moduleSetOfParam D X P θ).card

/-- Membership characterization for `sharedParams`. -/
@[simp] theorem mem_sharedParams_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {θ : V} :
    θ ∈ sharedParams D X P ↔ θ ∉ X ∧ 2 ≤ (moduleSetOfParam D X P θ).card := by
  dsimp only [sharedParams]
  simp

/-- **Unique-module parameters** `\doubleunderline{\Theta}` (`main.tex:160`): hidden parameters
belonging to exactly one module. -/
noncomputable def uniqueParams (D : Digraph V) (X : Finset V) (P : Finpartition X) : Finset V :=
  (paramNodes X).filter fun θ ↦ (moduleSetOfParam D X P θ).card = 1

/-- Membership characterization for `uniqueParams`. -/
@[simp] theorem mem_uniqueParams_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {θ : V} :
    θ ∈ uniqueParams D X P ↔ θ ∉ X ∧ (moduleSetOfParam D X P θ).card = 1 := by
  dsimp only [uniqueParams]
  simp

/-- **Isolated parameters** `\Theta_S` (`main.tex:223`): hidden parameters belonging to no
module. -/
noncomputable def isolatedParams (D : Digraph V) (X : Finset V) (P : Finpartition X) : Finset V :=
  (paramNodes X).filter fun θ ↦ (moduleSetOfParam D X P θ).card = 0

/-- Membership characterization for `isolatedParams`. -/
@[simp] theorem mem_isolatedParams_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {θ : V} :
    θ ∈ isolatedParams D X P ↔ θ ∉ X ∧ (moduleSetOfParam D X P θ).card = 0 := by
  dsimp only [isolatedParams]
  simp

/-- Any child of an isolated parameter `θ ∈ \Theta_S` is also an isolated parameter. -/
theorem mem_isolatedParams_of_adj {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {θ w : V} (hθ : θ ∈ isolatedParams D X P) (hadj : D.Adj θ w) :
    w ∈ isolatedParams D X P := by
  rw [mem_isolatedParams_iff] at hθ ⊢
  have hnot : ∀ B : P.parts, w ∉ moduleVertices D X B.1 := by
    intro B hw
    have hw_or := mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hw
    rcases hw_or with hwB | ⟨u, Y, hYB, hwu, hreach⟩
    · have hθ_in : θ ∈ moduleVertices D X B.1 :=
        mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
          (Or.inr ⟨w, w, hwB, hadj, TauCeti.reachableAvoiding_def.mpr ⟨.nil w, fun z hz ↦ by
            rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
            subst hz
            exact fun h ↦ h.2 hwB⟩⟩)
      have hpos : 0 < (moduleSetOfParam D X P θ).card :=
        Finset.card_pos.mpr ⟨B, mem_moduleSetOfParam_iff.mpr hθ_in⟩
      omega
    · have hw_not_X : w ∉ (X : Set V) \ (B.1 : Set V) := by
        intro hwXB
        have hw_supp : w ∈ P.parts.sup id := P.sup_parts.symm ▸ hwXB.1
        rw [Finset.mem_sup] at hw_supp
        obtain ⟨B', hB'p, hwB'⟩ := hw_supp
        have hθ_in : θ ∈ moduleVertices D X B' :=
          mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
            (Or.inr ⟨w, w, hwB', hadj, TauCeti.reachableAvoiding_def.mpr ⟨.nil w, fun z hz ↦ by
              rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
              subst hz
              exact fun h ↦ h.2 hwB'⟩⟩)
        have hpos : 0 < (moduleSetOfParam D X P θ).card :=
          Finset.card_pos.mpr ⟨⟨B', hB'p⟩, mem_moduleSetOfParam_iff.mpr hθ_in⟩
        omega
      have hθ_in : θ ∈ moduleVertices D X B.1 :=
        inNeighborSet_subset_moduleVertices hw hw_not_X (Digraph.mem_inNeighborSet_iff.mpr hadj)
      have hpos : 0 < (moduleSetOfParam D X P θ).card :=
        Finset.card_pos.mpr ⟨B, mem_moduleSetOfParam_iff.mpr hθ_in⟩
      omega
  refine ⟨fun hwX ↦ ?_, ?_⟩
  · have hw_supp : w ∈ P.parts.sup id := P.sup_parts.symm ▸ hwX
    rw [Finset.mem_sup] at hw_supp
    obtain ⟨B, hBp, hwB⟩ := hw_supp
    exact hnot ⟨B, hBp⟩ (subset_moduleVertices D X B hwB)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro B hB
    exact hnot B (mem_moduleSetOfParam_iff.mp hB)

/-- Every parameter in `Xᶜ` belongs to either `isolatedParams`, `uniqueParams`, or
`sharedParams`. -/
theorem mem_paramNodes_cases {D : Digraph V} {X : Finset V} {P : Finpartition X} {θ : V}
    (hθ : θ ∈ paramNodes X) :
    θ ∈ isolatedParams D X P ∨ θ ∈ uniqueParams D X P ∨ θ ∈ sharedParams D X P := by
  have hθX : θ ∉ X := mem_paramNodes_iff.mp hθ
  rcases Nat.lt_trichotomy (moduleSetOfParam D X P θ).card 1 with h0 | h1 | h2
  · exact Or.inl (mem_isolatedParams_iff.mpr ⟨hθX, by omega⟩)
  · exact Or.inr (Or.inl (mem_uniqueParams_iff.mpr ⟨hθX, h1⟩))
  · exact Or.inr (Or.inr (mem_sharedParams_iff.mpr ⟨hθX, h2⟩))

/-- If the underlying graph of `D` is connected and there are no isolated parameters
(`isolatedParams D X P = ∅`), then `undirectedModuleGraph D X P` is connected whenever `X`
is nonempty. -/
theorem undirectedModuleGraph_connected_of_connected {D : Digraph V} {X : Finset V}
    {P : Finpartition X} (hX : X.Nonempty)
    (hconn : D.toSimpleGraphInclusive.Connected)
    (hisol : isolatedParams D X P = ∅) :
    (undirectedModuleGraph D X P).Connected := by
  have hne_parts : Nonempty P.parts := by
    obtain ⟨x, hx⟩ := hX
    have hxsup : x ∈ P.parts.sup id := P.sup_parts.symm ▸ hx
    rw [Finset.mem_sup] at hxsup
    obtain ⟨B, hBp, -⟩ := hxsup
    exact ⟨⟨B, hBp⟩⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨B₀⟩ := hne_parts
  refine ⟨B₀, fun B₁ ↦ ?_⟩
  by_contra hnot
  let Aset : Set P.parts := {B : P.parts | (undirectedModuleGraph D X P).Reachable B₀ B}
  have hB₀A : B₀ ∈ Aset := SimpleGraph.Reachable.refl B₀
  have hB₁_notA : B₁ ∉ Aset := hnot
  let V_A : Set V := ⋃ B ∈ Aset, moduleVertices D X B.1
  let V_B : Set V := ⋃ B ∉ Aset, moduleVertices D X B.1
  have hcover : ∀ v : V, v ∈ V_A ∨ v ∈ V_B := by
    intro v
    by_cases hvX : v ∈ X
    · have hvsup : v ∈ P.parts.sup id := P.sup_parts.symm ▸ hvX
      rw [Finset.mem_sup] at hvsup
      obtain ⟨B, hBp, hvB⟩ := hvsup
      by_cases hA : (⟨B, hBp⟩ : P.parts) ∈ Aset
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨B, hBp⟩, hA, subset_moduleVertices D X B hvB⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨B, hBp⟩, hA, subset_moduleVertices D X B hvB⟩)
    · have hnot_isol : v ∉ isolatedParams D X P := by rw [hisol]; simp
      rw [mem_isolatedParams_iff, not_and] at hnot_isol
      have hpos : 0 < (moduleSetOfParam D X P v).card := Nat.pos_of_ne_zero (hnot_isol hvX)
      obtain ⟨B, hB⟩ := Finset.card_pos.mp hpos
      have hvM : v ∈ moduleVertices D X B.1 := mem_moduleSetOfParam_iff.mp hB
      by_cases hA : B ∈ Aset
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨B, hA, hvM⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨B, hA, hvM⟩)
  have hVA_ne : V_A.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B₀.2)
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨B₀, hB₀A, subset_moduleVertices D X B₀.1 hx⟩⟩
  have hVB_ne : V_B.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B₁.2)
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨B₁, hB₁_notA, subset_moduleVertices D X B₁.1 hx⟩⟩
  obtain ⟨x, hxA⟩ := hVA_ne
  obtain ⟨y, hyB⟩ := hVB_ne
  have hwalk := hconn x y
  have hstep : ∃ u v : V, (D.Adj u v ∨ D.Adj v u) ∧ u ∈ V_A ∧ v ∈ V_B := by
    obtain ⟨w⟩ := hwalk
    induction w with
    | nil =>
      exact absurd hyB fun h ↦ by
        obtain ⟨B, hB, hxM⟩ := Set.mem_iUnion₂.mp hxA
        obtain ⟨B', hB', hyM'⟩ := Set.mem_iUnion₂.mp h
        have hadj : (undirectedModuleGraph D X P).Adj B B' := by
          rw [undirectedModuleGraph_adj]
          exact ⟨fun heq ↦ hB' (heq ▸ hB), Set.not_disjoint_iff.mpr ⟨_, hxM, hyM'⟩⟩
        exact hB' (hB.trans (SimpleGraph.Adj.reachable hadj))
    | @cons a b c hab rest ih =>
      by_cases hbA : b ∈ V_A
      · exact ih hbA hyB
      · have hbB : b ∈ V_B := (hcover b).resolve_left hbA
        exact ⟨a, b, hab.2, hxA, hbB⟩
  obtain ⟨u, v, huv, huA, hvB⟩ := hstep
  obtain ⟨Ba, hBa, huM⟩ := Set.mem_iUnion₂.mp huA
  obtain ⟨Bb, hBb, hvM⟩ := Set.mem_iUnion₂.mp hvB
  rcases huv with hadj | hvu
  · by_cases hv_not : v ∉ (X : Set V) \ (Bb.1 : Set V)
    · have huMb : u ∈ moduleVertices D X Bb.1 :=
        inNeighborSet_subset_moduleVertices hvM hv_not (Digraph.mem_inNeighborSet_iff.mpr hadj)
      have hne : Ba ≠ Bb := fun heq ↦ hBb (heq ▸ hBa)
      have hadjM : (undirectedModuleGraph D X P).Adj Ba Bb :=
        (undirectedModuleGraph_adj D X P).mpr ⟨hne, Set.not_disjoint_iff.mpr ⟨u, huM, huMb⟩⟩
      exact hBb (hBa.trans (SimpleGraph.Adj.reachable hadjM))
    · rw [not_not] at hv_not
      have hvsup : v ∈ P.parts.sup id := P.sup_parts.symm ▸ hv_not.1
      rw [Finset.mem_sup] at hvsup
      obtain ⟨B', hB'p, hvB'⟩ := hvsup
      let B'' : P.parts := ⟨B', hB'p⟩
      have hvMB'' : v ∈ moduleVertices D X B''.1 := subset_moduleVertices D X B'' hvB'
      have huMB'' : u ∈ moduleVertices D X B''.1 :=
        inNeighborSet_subset_moduleVertices hvMB'' (fun h ↦ h.2 hvB')
          (Digraph.mem_inNeighborSet_iff.mpr hadj)
      by_cases hB''A : B'' ∈ Aset
      · have hne : B'' ≠ Bb := fun heq ↦ hBb (heq ▸ hB''A)
        have hadjM : (undirectedModuleGraph D X P).Adj B'' Bb :=
          (undirectedModuleGraph_adj D X P).mpr ⟨hne, Set.not_disjoint_iff.mpr ⟨v, hvMB'', hvM⟩⟩
        exact hBb (hB''A.trans (SimpleGraph.Adj.reachable hadjM))
      · have hne : Ba ≠ B'' := fun heq ↦ hB''A (heq ▸ hBa)
        have hadjM : (undirectedModuleGraph D X P).Adj Ba B'' :=
          (undirectedModuleGraph_adj D X P).mpr ⟨hne, Set.not_disjoint_iff.mpr ⟨u, huM, huMB''⟩⟩
        exact hB''A (hBa.trans (SimpleGraph.Adj.reachable hadjM))
  · by_cases hu_not : u ∉ (X : Set V) \ (Ba.1 : Set V)
    · have hvMa : v ∈ moduleVertices D X Ba.1 :=
        inNeighborSet_subset_moduleVertices huM hu_not (Digraph.mem_inNeighborSet_iff.mpr hvu)
      have hne : Ba ≠ Bb := fun heq ↦ hBb (heq ▸ hBa)
      have hadjM : (undirectedModuleGraph D X P).Adj Ba Bb :=
        (undirectedModuleGraph_adj D X P).mpr ⟨hne, Set.not_disjoint_iff.mpr ⟨v, hvMa, hvM⟩⟩
      exact hBb (hBa.trans (SimpleGraph.Adj.reachable hadjM))
    · rw [not_not] at hu_not
      have husup : u ∈ P.parts.sup id := P.sup_parts.symm ▸ hu_not.1
      rw [Finset.mem_sup] at husup
      obtain ⟨B', hB'p, huB'⟩ := husup
      let B'' : P.parts := ⟨B', hB'p⟩
      have huMB'' : u ∈ moduleVertices D X B''.1 := subset_moduleVertices D X B'' huB'
      have hvMB'' : v ∈ moduleVertices D X B''.1 :=
        inNeighborSet_subset_moduleVertices huMB'' (fun h ↦ h.2 huB')
          (Digraph.mem_inNeighborSet_iff.mpr hvu)
      by_cases hB''A : B'' ∈ Aset
      · have hne : B'' ≠ Bb := fun heq ↦ hBb (heq ▸ hB''A)
        have hadjM : (undirectedModuleGraph D X P).Adj B'' Bb :=
          (undirectedModuleGraph_adj D X P).mpr ⟨hne, Set.not_disjoint_iff.mpr ⟨v, hvMB'', hvM⟩⟩
        exact hBb (hB''A.trans (SimpleGraph.Adj.reachable hadjM))
      · have hne : Ba ≠ B'' := fun heq ↦ hB''A (heq ▸ hBa)
        have hadjM : (undirectedModuleGraph D X P).Adj Ba B'' :=
          (undirectedModuleGraph_adj D X P).mpr ⟨hne, Set.not_disjoint_iff.mpr ⟨u, huM, huMB''⟩⟩
        exact hB''A (hBa.trans (SimpleGraph.Adj.reachable hadjM))

end ParameterPartitions

end Papers.arxiv_2311_05248
