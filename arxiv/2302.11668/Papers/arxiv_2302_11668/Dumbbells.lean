module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, Nathaniel Harms,
   George B. Mertzios, Viktor Zamaraev, "Graphs with minimum fractional domatic number",
   arXiv:2302.11668, https://arxiv.org/abs/2302.11668. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11668.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Dumbbell Decompositions, Balanced Partitions, and Minimum-Degree-Two Decomposition

Dumbbell graph decompositions (`IsDumbbellHandle`, `IsDumbbellSubgraphs`, `IsDumbbell`,
`IsDumbbellGraph`), structural partitioning lemmas, balanced multiset partitions, and the
minimum-degree-two decomposition into `2`-vertex-connected graphs and dumbbells, formalized in
standard Lean axioms.

## Main declarations

- **Dumbbell decompositions and structural API**:
  `Papers.arxiv_2302_11668.IsDumbbellHandle`,
  `Papers.arxiv_2302_11668.IsDumbbellSubgraphs`,
  `Papers.arxiv_2302_11668.IsDumbbell`,
  `Papers.arxiv_2302_11668.IsDumbbellGraph`,
  `Papers.arxiv_2302_11668.IsDumbbellSubgraphs.symm`,
  `Papers.arxiv_2302_11668.IsDumbbell.symm`,
  `Papers.arxiv_2302_11668.isDumbbellSubgraphs_iff_oriented`,
  `Papers.arxiv_2302_11668.disjoint_parts_of_oriented`,
  `Papers.arxiv_2302_11668.IsDumbbellSubgraphs.ncard_verts_left_lt`,
  `Papers.arxiv_2302_11668.IsDumbbellSubgraphs.ncard_verts_right_lt`.
- **Balanced multiset partitions**:
  `Papers.arxiv_2302_11668.IsBalancedMultisetPartition`,
  `Papers.arxiv_2302_11668.exists_multiset_parts_of_sum_eq_card`,
  `Papers.arxiv_2302_11668.exists_isBalancedMultisetPartition`,
  `Papers.arxiv_2302_11668.IsBalancedMultisetPartition.div_le_card`,
  `Papers.arxiv_2302_11668.IsBalancedMultisetPartition.card_le_ceil_div`,
  `Papers.arxiv_2302_11668.IsBalancedMultisetPartition.card_eq_div_or_eq_ceil_div`.
- **Minimum-degree-two decomposition**:
  `Papers.arxiv_2302_11668.isVertexConnected_two_or_exists_isDumbbellSubgraphs`,
  `Papers.arxiv_2302_11668.isVertexConnected_two_or_exists_isDumbbellSubgraphs_minDegree`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 2:
  - Dumbbell definitions: `IsDumbbellHandle`, `IsDumbbellSubgraphs`, `IsDumbbell`,
    `IsDumbbellGraph`, `isDumbbellSubgraphs_iff_oriented`, `disjoint_parts_of_oriented`.
  - `\label{lem:deg2decomposition}`: `isVertexConnected_two_or_exists_isDumbbellSubgraphs`,
    `isVertexConnected_two_or_exists_isDumbbellSubgraphs_minDegree`.
- Section 3.1:
  - Balanced partitions: `IsBalancedMultisetPartition`, `exists_isBalancedMultisetPartition`,
    `IsBalancedMultisetPartition.card_eq_div_or_eq_ceil_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11668

open SimpleGraph

/-! ### 1. Dumbbell Decompositions and Structural Consequences -/

/-- `p : G.Walk u v` is the handle of an `(H₁, H₂)`-dumbbell decomposition of `G` with plate
subgraphs `H₁, H₂ : G.Subgraph`. -/
def IsDumbbellHandle {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph)
    {u v : V} (p : G.Walk u v) : Prop :=
  (H₁.verts ∩ H₂.verts).Subsingleton ∧
  H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤ ∧
  IsBinaryPath G p ∧
  (∃ x ∈ ({u, v} : Set V), H₁.verts ∩ p.toSubgraph.verts = {x}) ∧
  (∃ y ∈ ({u, v} : Set V), H₂.verts ∩ p.toSubgraph.verts = {y}) ∧
  (2 ≤ p.toSubgraph.verts.ncard → Disjoint H₁.verts H₂.verts)

lemma isDumbbellHandle_def {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph)
    {u v : V} (p : G.Walk u v) :
    IsDumbbellHandle G H₁ H₂ p =
      ((H₁.verts ∩ H₂.verts).Subsingleton ∧
      H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤ ∧
      IsBinaryPath G p ∧
      (∃ x ∈ ({u, v} : Set V), H₁.verts ∩ p.toSubgraph.verts = {x}) ∧
      (∃ y ∈ ({u, v} : Set V), H₂.verts ∩ p.toSubgraph.verts = {y}) ∧
      (2 ≤ p.toSubgraph.verts.ncard → Disjoint H₁.verts H₂.verts)) := rfl

@[simp, grind =]
lemma isDumbbellHandle_iff {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph)
    {u v : V} (p : G.Walk u v) :
    IsDumbbellHandle G H₁ H₂ p ↔
      (H₁.verts ∩ H₂.verts).Subsingleton ∧
      H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤ ∧
      IsBinaryPath G p ∧
      (∃ x ∈ ({u, v} : Set V), H₁.verts ∩ p.toSubgraph.verts = {x}) ∧
      (∃ y ∈ ({u, v} : Set V), H₂.verts ∩ p.toSubgraph.verts = {y}) ∧
      (2 ≤ p.toSubgraph.verts.ncard → Disjoint H₁.verts H₂.verts) := Iff.rfl

/-- `G` decomposes into plate subgraphs `H₁` and `H₂` connected by a binary handle path. -/
def IsDumbbellSubgraphs {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), IsDumbbellHandle G H₁ H₂ p

lemma isDumbbellSubgraphs_def {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) :
    IsDumbbellSubgraphs G H₁ H₂ = ∃ (u v : V) (p : G.Walk u v), IsDumbbellHandle G H₁ H₂ p := rfl

@[simp, grind =]
lemma isDumbbellSubgraphs_iff {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) :
    IsDumbbellSubgraphs G H₁ H₂ ↔ ∃ (u v : V) (p : G.Walk u v), IsDumbbellHandle G H₁ H₂ p :=
  Iff.rfl

/-- `G` is a `(K₁, K₂)`-dumbbell if it decomposes into plate subgraphs isomorphic to `K₁` and
`K₂` connected by a binary handle path. -/
def IsDumbbell {V W₁ W₂ : Type*} (G : SimpleGraph V)
    (K₁ : SimpleGraph W₁) (K₂ : SimpleGraph W₂) : Prop :=
  ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ ∧
    Nonempty (H₁.coe ≃g K₁) ∧ Nonempty (H₂.coe ≃g K₂)

lemma isDumbbell_def {V W₁ W₂ : Type*} (G : SimpleGraph V)
    (K₁ : SimpleGraph W₁) (K₂ : SimpleGraph W₂) :
    IsDumbbell G K₁ K₂ = ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ ∧
      Nonempty (H₁.coe ≃g K₁) ∧ Nonempty (H₂.coe ≃g K₂) := rfl

@[simp, grind =]
lemma isDumbbell_iff {V W₁ W₂ : Type*} (G : SimpleGraph V)
    (K₁ : SimpleGraph W₁) (K₂ : SimpleGraph W₂) :
    IsDumbbell G K₁ K₂ ↔ ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ ∧
      Nonempty (H₁.coe ≃g K₁) ∧ Nonempty (H₂.coe ≃g K₂) := Iff.rfl

/-- `G` is a dumbbell if it is an `(H₁, H₂)`-dumbbell for some plate subgraphs `H₁, H₂`. -/
def IsDumbbellGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂

lemma isDumbbellGraph_def {V : Type*} (G : SimpleGraph V) :
    IsDumbbellGraph G = ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ := rfl

@[simp, grind =]
lemma isDumbbellGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsDumbbellGraph G ↔ ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ := Iff.rfl

lemma IsDumbbellHandle.symm {V : Type*} {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    {u v : V} {p : G.Walk u v} (h : IsDumbbellHandle G H₁ H₂ p) :
    IsDumbbellHandle G H₂ H₁ p := by
  rcases h with ⟨hsub, hsup, hbin, hx, hy, hdisj⟩
  exact ⟨Set.inter_comm H₂.verts H₁.verts ▸ hsub, sup_comm H₂ H₁ ▸ hsup, hbin, hy, hx,
    fun h2 ↦ (hdisj h2).symm⟩

lemma IsDumbbellSubgraphs.symm {V : Type*} {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    (h : IsDumbbellSubgraphs G H₁ H₂) : IsDumbbellSubgraphs G H₂ H₁ :=
  let ⟨u, v, p, hp⟩ := h; ⟨u, v, p, hp.symm⟩

lemma IsDumbbell.symm {V W₁ W₂ : Type*} {G : SimpleGraph V}
    {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂}
    (h : IsDumbbell G K₁ K₂) : IsDumbbell G K₂ K₁ :=
  let ⟨H₁, H₂, hd, e₁, e₂⟩ := h; ⟨H₂, H₁, hd.symm, e₂, e₁⟩

lemma IsDumbbell.isDumbbellGraph {V W₁ W₂ : Type*} {G : SimpleGraph V}
    {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (h : IsDumbbell G K₁ K₂) :
    IsDumbbellGraph G :=
  let ⟨H₁, H₂, hd, _, _⟩ := h; ⟨H₁, H₂, hd⟩

private lemma finite_verts_toSubgraph {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.toSubgraph.verts.Finite := by
  rw [Walk.verts_toSubgraph]
  exact p.support.finite_toSet

private lemma eq_nil_of_isPath_loop {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hp : p.IsPath) : p = Walk.nil := by
  have hnil := Walk.isPath_iff_nil.mp hp
  cases p
  · rfl
  · cases hnil

private lemma two_le_ncard_verts_toSubgraph_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    2 ≤ p.toSubgraph.verts.ncard ↔ u ≠ v := by
  refine ⟨fun h2 huv ↦ ?_, fun huv ↦ ?_⟩
  · subst huv
    rw [eq_nil_of_isPath_loop p hp] at h2
    simp at h2
  · have hsub : ({u, v} : Set V) ⊆ p.toSubgraph.verts := by
      intro w hw
      rcases hw with rfl | rfl
      exacts [p.start_mem_verts_toSubgraph, p.end_mem_verts_toSubgraph]
    have hpair : ({u, v} : Set V).ncard = 2 := Set.ncard_pair huv
    exact hpair ▸ Set.ncard_le_ncard hsub (finite_verts_toSubgraph p)

/-- Oriented handle characterization of `IsDumbbellSubgraphs`: the handle `p : G.Walk u v` can be
oriented so that `H₁` meets `p` at `{u}` and `H₂` meets `p` at `{v}`. -/
theorem isDumbbellSubgraphs_iff_oriented {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) :
    IsDumbbellSubgraphs G H₁ H₂ ↔
      ∃ (u v : V) (p : G.Walk u v),
        (H₁.verts ∩ H₂.verts).Subsingleton ∧
        H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤ ∧
        IsBinaryPath G p ∧
        H₁.verts ∩ p.toSubgraph.verts = {u} ∧
        H₂.verts ∩ p.toSubgraph.verts = {v} ∧
        (u ≠ v → Disjoint H₁.verts H₂.verts) := by
  constructor
  · rintro ⟨u, v, p, hsub, hsup, hbin, ⟨x, hx, hH₁⟩, ⟨y, hy, hH₂⟩, hdisj⟩
    have hdisj' : u ≠ v → Disjoint H₁.verts H₂.verts :=
      fun huv ↦ hdisj ((two_le_ncard_verts_toSubgraph_iff hbin.1).mpr huv)
    by_cases huv : u = v
    · subst huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hx hy
      rw [hx] at hH₁
      rw [hy] at hH₂
      exact ⟨u, u, p, hsub, hsup, hbin, hH₁, hH₂, fun h ↦ absurd rfl h⟩
    · have hxy : x ≠ y := by
        rintro rfl
        have hx₁ : x ∈ H₁.verts := (hH₁.symm.subset rfl).1
        have hx₂ : x ∈ H₂.verts := (hH₂.symm.subset rfl).1
        exact Set.disjoint_left.mp (hdisj' huv) hx₁ hx₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨x, y, p, hsub, hsup, hbin, hH₁, hH₂, hdisj'⟩
      · refine ⟨x, y, p.reverse, hsub, ?_, hbin.reverse, ?_, ?_, fun hxy' ↦ hdisj' hxy'.symm⟩
        · rwa [Walk.toSubgraph_reverse]
        · rwa [Walk.toSubgraph_reverse]
        · rwa [Walk.toSubgraph_reverse]
      · exact absurd rfl hxy
  · rintro ⟨u, v, p, hsub, hsup, hbin, hH₁, hH₂, hdisj⟩
    refine ⟨u, v, p, hsub, hsup, hbin, ⟨u, by simp, hH₁⟩, ⟨v, by simp, hH₂⟩, fun h2 ↦ ?_⟩
    exact hdisj ((two_le_ncard_verts_toSubgraph_iff hbin.1).mp h2)

/-- For an oriented handle `p : G.Walk u v` of an `(H₁, H₂)`-dumbbell, the plate union `H₁ ⊔ H₂`
has vertex set `(internalSupport p)ᶜ`. -/
theorem verts_sup_eq_compl_internalSupport_of_oriented {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hsup : H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤)
    (hH₁ : H₁.verts ∩ p.toSubgraph.verts = {u})
    (hH₂ : H₂.verts ∩ p.toSubgraph.verts = {v}) :
    (H₁ ⊔ H₂).verts = (internalSupport p)ᶜ := by
  have hu₁ : u ∈ H₁.verts := (hH₁.symm.subset rfl).1
  have hv₂ : v ∈ H₂.verts := (hH₂.symm.subset rfl).1
  ext w
  simp only [Subgraph.verts_sup, Set.mem_union, Set.mem_compl_iff, mem_internalSupport]
  constructor
  · rintro (hw₁ | hw₂) ⟨hwp, hwu, hwv⟩
    · have : w ∈ H₁.verts ∩ p.toSubgraph.verts := ⟨hw₁, p.mem_verts_toSubgraph.mpr hwp⟩
      rw [hH₁, Set.mem_singleton_iff] at this
      exact hwu this
    · have : w ∈ H₂.verts ∩ p.toSubgraph.verts := ⟨hw₂, p.mem_verts_toSubgraph.mpr hwp⟩
      rw [hH₂, Set.mem_singleton_iff] at this
      exact hwv this
  · intro hw
    have hall : w ∈ (H₁ ⊔ H₂ ⊔ p.toSubgraph).verts := by rw [hsup]; trivial
    simp only [Subgraph.verts_sup, Set.mem_union, Walk.mem_verts_toSubgraph] at hall
    rcases hall with (hw₁ | hw₂) | hwp
    · exact Or.inl hw₁
    · exact Or.inr hw₂
    · by_cases hwu : w = u
      · exact Or.inl (hwu ▸ hu₁)
      · by_cases hwv : w = v
        · exact Or.inr (hwv ▸ hv₂)
        · exact absurd ⟨hwp, hwu, hwv⟩ hw

/-- When an oriented handle `p : G.Walk u u` has equal endpoints, `H₁ ⊔ H₂ = ⊤` and
`H₁.verts ∩ H₂.verts = {u}`. -/
theorem sup_eq_top_and_inter_eq_singleton_of_oriented_eq {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} {u : V} {p : G.Walk u u}
    (hsub : (H₁.verts ∩ H₂.verts).Subsingleton)
    (hsup : H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤)
    (hbin : IsBinaryPath G p)
    (hH₁ : H₁.verts ∩ p.toSubgraph.verts = {u})
    (hH₂ : H₂.verts ∩ p.toSubgraph.verts = {u}) :
    H₁ ⊔ H₂ = ⊤ ∧ H₁.verts ∩ H₂.verts = {u} := by
  have hu₁ : u ∈ H₁.verts := (hH₁.symm.subset rfl).1
  have hu₂ : u ∈ H₂.verts := (hH₂.symm.subset rfl).1
  have hnil : p = Walk.nil := eq_nil_of_isPath_loop p hbin.1
  have hp_le : p.toSubgraph ≤ H₁ ⊔ H₂ := by
    rw [hnil, Walk.toSubgraph, singletonSubgraph_le_iff]
    exact Or.inl hu₁
  refine ⟨by rwa [sup_eq_left.mpr hp_le] at hsup, ?_⟩
  exact Set.Subset.antisymm (fun w hw ↦ hsub hw ⟨hu₁, hu₂⟩)
    (Set.singleton_subset_iff.mpr ⟨hu₁, hu₂⟩)

lemma disjoint_parts_of_oriented {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hsub : (H₁.verts ∩ H₂.verts).Subsingleton)
    (hsup : H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤)
    (hH₁ : H₁.verts ∩ p.toSubgraph.verts = {u})
    (hH₂ : H₂.verts ∩ p.toSubgraph.verts = {v})
    (hdisj : u ≠ v → Disjoint H₁.verts H₂.verts) :
    Disjoint (H₁.verts \ {u}) p.toSubgraph.verts ∧
    Disjoint (H₂.verts \ {v}) p.toSubgraph.verts ∧
    Disjoint (H₁.verts \ {u}) H₂.verts ∧
    Disjoint H₁.verts (H₂.verts \ {v}) ∧
    (H₁.verts \ {u}) ∪ p.toSubgraph.verts ∪ (H₂.verts \ {v}) = Set.univ := by
  have hu₁ : u ∈ H₁.verts := (hH₁.symm.subset rfl).1
  have hv₂ : v ∈ H₂.verts := (hH₂.symm.subset rfl).1
  refine ⟨Set.disjoint_left.mpr fun w hw hwp ↦ hw.2 (by
      have : w ∈ H₁.verts ∩ p.toSubgraph.verts := ⟨hw.1, hwp⟩
      rwa [hH₁] at this),
    Set.disjoint_left.mpr fun w hw hwp ↦ hw.2 (by
      have : w ∈ H₂.verts ∩ p.toSubgraph.verts := ⟨hw.1, hwp⟩
      rwa [hH₂] at this),
    Set.disjoint_left.mpr fun w hw hw₂ ↦ ?_,
    Set.disjoint_left.mpr fun w hw₁ hw ↦ ?_, ?_⟩
  · by_cases huv : u = v
    · subst huv
      exact hw.2 (hsub ⟨hw.1, hw₂⟩ ⟨hu₁, hv₂⟩)
    · exact Set.disjoint_left.mp (hdisj huv) hw.1 hw₂
  · by_cases huv : u = v
    · subst huv
      exact hw.2 (hsub ⟨hw₁, hw.1⟩ ⟨hu₁, hv₂⟩)
    · exact Set.disjoint_left.mp (hdisj huv) hw₁ hw.1
  · ext w
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    have hall : w ∈ (H₁ ⊔ H₂ ⊔ p.toSubgraph).verts := by rw [hsup]; trivial
    simp only [Subgraph.verts_sup, Set.mem_union] at hall
    rcases hall with (hw₁ | hw₂) | hwp
    · by_cases hwu : w = u
      · exact Or.inl (Or.inr (hwu ▸ p.start_mem_verts_toSubgraph))
      · exact Or.inl (Or.inl ⟨hw₁, hwu⟩)
    · by_cases hwv : w = v
      · exact Or.inl (Or.inr (hwv ▸ p.end_mem_verts_toSubgraph))
      · exact Or.inr ⟨hw₂, hwv⟩
    · exact Or.inl (Or.inr hwp)

/-- If `H₂` has at least `2` vertices in an `(H₁, H₂)`-dumbbell on a finite vertex type `V`, then
`H₁` has strictly fewer vertices than `G`. -/
theorem IsDumbbellSubgraphs.ncard_verts_left_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (hd : IsDumbbellSubgraphs G H₁ H₂) (hH₂ : 2 ≤ H₂.verts.ncard) :
    H₁.verts.ncard < Nat.card V := by
  obtain ⟨u, v, p, hsub, hsup, _, hH₁, hH₂_inter, hdisj⟩ :=
    (isDumbbellSubgraphs_iff_oriented G H₁ H₂).mp hd
  have hparts := disjoint_parts_of_oriented hsub hsup hH₁ hH₂_inter hdisj
  have hne : (H₂.verts \ {v}).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h0
    have hle : H₂.verts.ncard ≤ ({v} : Set V).ncard :=
      Set.ncard_le_ncard h0 (Set.finite_singleton v)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨w, hw⟩ := hne
  have hw_not_H₁ : w ∉ H₁.verts := fun hw₁ ↦ Set.disjoint_left.mp hparts.2.2.2.1 hw₁ hw
  have hssub : H₁.verts ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun huniv ↦ hw_not_H₁ (huniv (Set.mem_univ w))⟩
  simpa [Set.ncard_univ] using Set.ncard_lt_ncard hssub Set.finite_univ

/-- If `H₁` has at least `2` vertices in an `(H₁, H₂)`-dumbbell on a finite vertex type `V`, then
`H₂` has strictly fewer vertices than `G`. -/
theorem IsDumbbellSubgraphs.ncard_verts_right_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (hd : IsDumbbellSubgraphs G H₁ H₂) (hH₁ : 2 ≤ H₁.verts.ncard) :
    H₂.verts.ncard < Nat.card V :=
  hd.symm.ncard_verts_left_lt hH₁

/-- `Nat.card` form of `IsDumbbellSubgraphs.ncard_verts_left_lt`. -/
theorem IsDumbbellSubgraphs.natCard_verts_left_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (hd : IsDumbbellSubgraphs G H₁ H₂) (hH₂ : 2 ≤ Nat.card H₂.verts) :
    Nat.card H₁.verts < Nat.card V := by
  rw [Nat.card_coe_set_eq] at hH₂ ⊢
  exact hd.ncard_verts_left_lt hH₂

/-- `Nat.card` form of `IsDumbbellSubgraphs.ncard_verts_right_lt`. -/
theorem IsDumbbellSubgraphs.natCard_verts_right_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (hd : IsDumbbellSubgraphs G H₁ H₂) (hH₁ : 2 ≤ Nat.card H₁.verts) :
    Nat.card H₂.verts < Nat.card V :=
  hd.symm.natCard_verts_left_lt hH₁

/-! ### 2. Balanced Multiset Partitions -/

/-- `parts : List (Multiset α)` is a balanced `k`-partition of a multiset `D` if `parts` has
length `k`, sums to `D`, and the cardinalities of any two parts differ by at most `1`. -/
def IsBalancedMultisetPartition {α : Type*} (D : Multiset α) (k : ℕ)
    (parts : List (Multiset α)) : Prop :=
  parts.length = k ∧ parts.sum = D ∧ ∀ A ∈ parts, ∀ B ∈ parts, A.card ≤ B.card + 1

lemma isBalancedMultisetPartition_def {α : Type*} (D : Multiset α) (k : ℕ)
    (parts : List (Multiset α)) :
    IsBalancedMultisetPartition D k parts =
      (parts.length = k ∧ parts.sum = D ∧ ∀ A ∈ parts, ∀ B ∈ parts, A.card ≤ B.card + 1) := rfl

@[simp, grind =]
lemma isBalancedMultisetPartition_iff {α : Type*} (D : Multiset α) (k : ℕ)
    (parts : List (Multiset α)) :
    IsBalancedMultisetPartition D k parts ↔
      parts.length = k ∧ parts.sum = D ∧ ∀ A ∈ parts, ∀ B ∈ parts, A.card ≤ B.card + 1 := Iff.rfl

lemma exists_multiset_parts_of_sum_eq_card {α : Type*} (D : Multiset α) :
    ∀ sizes : List ℕ, sizes.sum = D.card →
      ∃ parts : List (Multiset α), parts.map Multiset.card = sizes ∧ parts.sum = D
  | [], hsum => by
    have hD0 : D = 0 := Multiset.card_eq_zero.mp (by simpa using hsum.symm)
    exact ⟨[], rfl, hD0.symm⟩
  | m :: ms, hsum => by
    obtain ⟨L, rfl⟩ : ∃ L : List α, (L : Multiset α) = D := Quot.exists_rep D
    simp only [List.sum_cons, Multiset.coe_card] at hsum
    have hm : m ≤ L.length := by omega
    have hdrop : ms.sum = (L.drop m : Multiset α).card := by simp [List.length_drop]; omega
    obtain ⟨parts', hcards', hsum'⟩ :=
      exists_multiset_parts_of_sum_eq_card (L.drop m : Multiset α) ms hdrop
    refine ⟨(L.take m : Multiset α) :: parts', ?_, ?_⟩
    · simp [List.length_take_of_le hm, hcards']
    · rw [List.sum_cons, hsum']
      exact (Multiset.coe_add (L.take m) (L.drop m)).symm.trans
        (congrArg (fun l : List α ↦ (l : Multiset α)) (List.take_append_drop m L))

/-- Every multiset `D` admits a balanced `k`-partition for every `k ≥ 1`. -/
theorem exists_isBalancedMultisetPartition {α : Type*} (D : Multiset α) {k : ℕ} (hk : 1 ≤ k) :
    ∃ parts : List (Multiset α), IsBalancedMultisetPartition D k parts := by
  let q := D.card / k
  let r := D.card % k
  have hr : r < k := Nat.mod_lt D.card (by omega)
  let sizes : List ℕ := List.replicate r (q + 1) ++ List.replicate (k - r) q
  have hlen : sizes.length = k := by simp [sizes]; omega
  have hsum : sizes.sum = D.card := by
    simp only [sizes, List.sum_append, List.sum_replicate, smul_eq_mul]
    have hdiv := Nat.div_add_mod D.card k
    calc
      r * (q + 1) + (k - r) * q = (r + (k - r)) * q + r := by ring
      _ = k * q + r := by rw [Nat.add_sub_of_le hr.le]
      _ = D.card := hdiv
  obtain ⟨parts, hcards, hparts_sum⟩ := exists_multiset_parts_of_sum_eq_card D sizes hsum
  refine ⟨parts, ?_, hparts_sum, fun A hA B hB ↦ ?_⟩
  · rw [← List.length_map Multiset.card, hcards, hlen]
  · have hA_mem : A.card ∈ sizes := hcards ▸ List.mem_map_of_mem hA
    have hB_mem : B.card ∈ sizes := hcards ▸ List.mem_map_of_mem hB
    simp only [sizes, List.mem_append, List.mem_replicate] at hA_mem hB_mem
    rcases hA_mem with ⟨_, hAq⟩ | ⟨_, hAq⟩ <;> rcases hB_mem with ⟨_, hBq⟩ | ⟨_, hBq⟩ <;> omega

private lemma sum_map_card_eq {α : Type*} {parts : List (Multiset α)} :
    (parts.map Multiset.card).sum = parts.sum.card := by
  induction parts with
  | nil => simp
  | cons A ps ih => simp [ih]

/-- Every part `A` in a balanced `k`-partition of `D` has cardinality at least `D.card / k`. -/
theorem IsBalancedMultisetPartition.div_le_card {α : Type*} {D : Multiset α} {k : ℕ}
    {parts : List (Multiset α)} (h : IsBalancedMultisetPartition D k parts)
    {A : Multiset α} (hA : A ∈ parts) : D.card / k ≤ A.card := by
  rcases h with ⟨hlen, hsum, hbal⟩
  have hk : 1 ≤ k := by have := List.length_pos_of_mem hA; omega
  by_contra! hlt
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hA
  let q := D.card / k
  have hle_q : ∀ B ∈ l₁ ++ A :: l₂, B.card ≤ q := fun B hB ↦ (hbal B hB A (by simp)).trans hlt
  have hsum_l₁ : (l₁.map Multiset.card).sum ≤ l₁.length * q := by
    simpa using List.sum_le_sum (f := Multiset.card) (g := fun _ ↦ q)
      fun B hB ↦ hle_q B (by simp [hB])
  have hsum_l₂ : (l₂.map Multiset.card).sum ≤ l₂.length * q := by
    simpa using List.sum_le_sum (f := Multiset.card) (g := fun _ ↦ q)
      fun B hB ↦ hle_q B (by simp [hB])
  have htot : D.card = (l₁.map Multiset.card).sum + A.card + (l₂.map Multiset.card).sum := by
    rw [← hsum, ← sum_map_card_eq]; simp [Nat.add_assoc]
  have hlen' : l₁.length + (l₂.length + 1) = k := by simpa using hlen
  have hk_mul : k * q ≤ D.card := Nat.mul_div_le D.card k
  have hcalc : (l₁.length + (l₂.length + 1)) * q = l₁.length * q + q + l₂.length * q := by ring
  rw [hlen'] at hcalc; omega

/-- Every part `A` in a balanced `k`-partition of `D` has cardinality at most
`(D.card + k - 1) / k`. -/
theorem IsBalancedMultisetPartition.card_le_ceil_div {α : Type*} {D : Multiset α} {k : ℕ}
    {parts : List (Multiset α)} (h : IsBalancedMultisetPartition D k parts)
    {A : Multiset α} (hA : A ∈ parts) : A.card ≤ (D.card + k - 1) / k := by
  rcases h with ⟨hlen, hsum, hbal⟩
  have hk : 1 ≤ k := by have := List.length_pos_of_mem hA; omega
  by_contra! hgt
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hA
  let c := (D.card + k - 1) / k
  have hc_ge : D.card ≤ k * c := by
    have hdiv := Nat.div_add_mod (D.card + k - 1) k
    have hmod := Nat.mod_lt (D.card + k - 1) (by omega : 0 < k)
    change k * c + (D.card + k - 1) % k = D.card + k - 1 at hdiv; omega
  have hge_c : ∀ B ∈ l₁ ++ A :: l₂, c ≤ B.card := fun B hB ↦ by have := hbal A (by simp) B hB; omega
  have hsum_l₁ : l₁.length * c ≤ (l₁.map Multiset.card).sum := by
    simpa using List.sum_le_sum (f := fun _ ↦ c) (g := Multiset.card)
      fun B hB ↦ hge_c B (by simp [hB])
  have hsum_l₂ : l₂.length * c ≤ (l₂.map Multiset.card).sum := by
    simpa using List.sum_le_sum (f := fun _ ↦ c) (g := Multiset.card)
      fun B hB ↦ hge_c B (by simp [hB])
  have htot : D.card = (l₁.map Multiset.card).sum + A.card + (l₂.map Multiset.card).sum := by
    rw [← hsum, ← sum_map_card_eq]; simp [Nat.add_assoc]
  have hlen' : l₁.length + (l₂.length + 1) = k := by simpa using hlen
  have hcalc : (l₁.length + (l₂.length + 1)) * c = l₁.length * c + c + l₂.length * c := by ring
  rw [hlen'] at hcalc; omega

/-- Every part `A` in a balanced `k`-partition of `D` has cardinality equal to either
`⌊D.card / k⌋` or `⌈D.card / k⌉`. -/
theorem IsBalancedMultisetPartition.card_eq_div_or_eq_ceil_div {α : Type*} {D : Multiset α}
    {k : ℕ} {parts : List (Multiset α)} (h : IsBalancedMultisetPartition D k parts)
    {A : Multiset α} (hA : A ∈ parts) :
    A.card = D.card / k ∨ A.card = (D.card + k - 1) / k := by
  have hk : 1 ≤ k := by have := List.length_pos_of_mem hA; rw [h.1] at this; exact this
  have hlo := h.div_le_card hA
  have hhi := h.card_le_ceil_div hA
  let q := D.card / k
  let c := (D.card + k - 1) / k
  have hcq : c ≤ q + 1 := by
    have hdiv1 := Nat.div_add_mod D.card k
    have hmod1 := Nat.mod_lt D.card (by omega : 0 < k)
    have hdiv2 := Nat.div_add_mod (D.card + k - 1) k
    have hmod2 := Nat.mod_lt (D.card + k - 1) (by omega : 0 < k)
    change k * q + D.card % k = D.card at hdiv1
    change k * c + (D.card + k - 1) % k = D.card + k - 1 at hdiv2
    by_contra! hgt
    have hle : k * (q + 2) ≤ k * c := Nat.mul_le_mul_left k hgt
    have : k * (q + 2) = k * q + k + k := by ring
    omega
  change q ≤ A.card at hlo
  change A.card ≤ c at hhi
  omega

/-! ### 3. Minimum-Degree-Two Decomposition -/

private lemma ncard_neighborSet_induce_top {V : Type*} {G : SimpleGraph V} (S : Set V)
    (x : ((⊤ : G.Subgraph).induce S).verts) :
    (((⊤ : G.Subgraph).induce S).coe.neighborSet x).ncard = (G.neighborSet x.1 ∩ S).ncard := by
  have himg : Subtype.val '' (((⊤ : G.Subgraph).induce S).coe.neighborSet x) =
      G.neighborSet x.1 ∩ S := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, Subgraph.coe_adj, Subgraph.induce_adj,
      Subgraph.top_adj, Set.mem_inter_iff, Subtype.exists]
    exact ⟨fun ⟨_, hu, ⟨_, _, hadj⟩, h⟩ ↦ ⟨h ▸ hadj, h ▸ hu⟩,
      fun ⟨hadj, hw⟩ ↦ ⟨w, hw, ⟨x.2, hw, hadj⟩, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private def cutCompVerts {V : Type*} (G : SimpleGraph V) (v : V)
    (C : (G.induce {v}ᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

private lemma mem_cutCompVerts_iff {V : Type*} {G : SimpleGraph V} {v w : V}
    {C : (G.induce {v}ᶜ).ConnectedComponent} :
    w ∈ cutCompVerts G v C ↔
      ∃ hw : w ≠ v, (G.induce {v}ᶜ).connectedComponentMk ⟨w, hw⟩ = C := by
  simp [cutCompVerts, Subtype.exists]

private lemma notMem_cutCompVerts_self {V : Type*} {G : SimpleGraph V} (v : V)
    (C : (G.induce {v}ᶜ).ConnectedComponent) : v ∉ cutCompVerts G v C := by
  rw [mem_cutCompVerts_iff]; rintro ⟨hv, -⟩; exact hv rfl

private lemma disjoint_cutCompVerts {V : Type*} {G : SimpleGraph V} {v : V}
    {C₁ C₂ : (G.induce {v}ᶜ).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (cutCompVerts G v C₁) (cutCompVerts G v C₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨_, rfl⟩ := mem_cutCompVerts_iff.mp hw₁
  obtain ⟨_, h₂⟩ := mem_cutCompVerts_iff.mp hw₂
  exact hne h₂

private lemma mem_cutCompVerts_of_adj {V : Type*} {G : SimpleGraph V} {v x y : V}
    {C : (G.induce {v}ᶜ).ConnectedComponent}
    (hx : x ∈ cutCompVerts G v C) (hadj : G.Adj x y) (hyv : y ≠ v) :
    y ∈ cutCompVerts G v C := by
  obtain ⟨hxv, rfl⟩ := mem_cutCompVerts_iff.mp hx
  exact mem_cutCompVerts_iff.mpr ⟨hyv, ConnectedComponent.eq.mpr (Adj.reachable hadj.symm)⟩

private lemma eq_of_adj_of_notMem_cutCompVerts {V : Type*} {G : SimpleGraph V} {v x y : V}
    {C : (G.induce {v}ᶜ).ConnectedComponent}
    (hx : x ∈ cutCompVerts G v C) (hadj : G.Adj x y) (hy : y ∉ cutCompVerts G v C) : y = v := by
  by_contra hyv; exact hy (mem_cutCompVerts_of_adj hx hadj hyv)

private lemma exists_ne_cutComp_of_isCutVertex {V : Type*} {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) :
    ∃ C₁ C₂ : (G.induce {v}ᶜ).ConnectedComponent, C₁ ≠ C₂ := by
  obtain ⟨u, w, huv, hwv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  refine ⟨(G.induce {v}ᶜ).connectedComponentMk ⟨u, huv⟩,
    (G.induce {v}ᶜ).connectedComponentMk ⟨w, hwv⟩, fun heq ↦ ?_⟩
  obtain ⟨q⟩ := ConnectedComponent.exact heq
  let f : G.induce {v}ᶜ →g G := (Embedding.induce {v}ᶜ).toHom
  have hp : v ∈ (q.map f).support := hall (q.map f)
  rw [Walk.support_map, List.mem_map] at hp
  obtain ⟨⟨z, hzv⟩, -, hzv_eq⟩ := hp
  exact hzv hzv_eq

private lemma exists_adj_cutCompVerts {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) (C : (G.induce {v}ᶜ).ConnectedComponent) :
    (G.neighborSet v ∩ cutCompVerts G v C).Nonempty := by
  classical
  obtain ⟨⟨x, hxv⟩, hxC⟩ := C.nonempty_supp
  obtain ⟨w₀⟩ := hconn.preconnected v x
  have hq : (w₀.toPath : G.Walk v x).IsPath := w₀.toPath.2
  generalize hq_eq : (w₀.toPath : G.Walk v x) = q at hq
  cases q with
  | nil => exact absurd rfl hxv
  | @cons _ z _ hadj q' =>
    have hv_not : v ∉ q'.support := hq.start_notMem_tail_support
    have hzv : z ≠ v := hadj.ne.symm
    have hreach : (G.induce {v}ᶜ).Reachable ⟨z, hzv⟩ ⟨x, hxv⟩ :=
      (q'.induce {v}ᶜ fun u hu huv ↦ hv_not (huv ▸ hu)).reachable
    refine ⟨z, hadj, mem_cutCompVerts_iff.mpr ⟨hzv, ?_⟩⟩
    rw [ConnectedComponent.mem_supp_iff] at hxC
    exact (ConnectedComponent.eq.mpr hreach).trans hxC

private lemma reachable_induce_of_cutComp {V : Type*} {G : SimpleGraph V} {v : V}
    {C : (G.induce {v}ᶜ).ConnectedComponent} {S : Set V} (hCS : cutCompVerts G v C ⊆ S)
    {x y : V} (hxC : x ∈ cutCompVerts G v C) (hyC : y ∈ cutCompVerts G v C) :
    (((⊤ : G.Subgraph).induce S).coe).Reachable ⟨x, hCS hxC⟩ ⟨y, hCS hyC⟩ := by
  obtain ⟨hxv, hx_mk⟩ := mem_cutCompVerts_iff.mp hxC
  obtain ⟨hyv, hy_mk⟩ := mem_cutCompVerts_iff.mp hyC
  obtain ⟨q⟩ := ConnectedComponent.exact (hx_mk.trans hy_mk.symm)
  let f : G.induce {v}ᶜ →g G := (Embedding.induce {v}ᶜ).toHom
  have hq_mem : ∀ z ∈ (q.map f).support, z ∈ S := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    refine hCS (mem_cutCompVerts_iff.mpr ⟨u.2, ?_⟩)
    exact (ConnectedComponent.eq.mpr
      (q.reachable_of_mem_support q.start_mem_support hu).symm).trans hx_mk
  rw [← induce_eq_coe_induce_top]
  exact ((q.map f).induce S hq_mem).reachable

private lemma connected_induce_cutCompVerts {V : Type*} {G : SimpleGraph V} (v : V)
    (C : (G.induce {v}ᶜ).ConnectedComponent) :
    ((⊤ : G.Subgraph).induce (cutCompVerts G v C)).Connected := by
  obtain ⟨⟨x₀, hx₀v⟩, hx₀C⟩ := C.nonempty_supp
  rw [Subgraph.connected_iff]
  exact ⟨⟨fun a b ↦ reachable_induce_of_cutComp Set.Subset.rfl a.2 b.2⟩,
    ⟨x₀, ⟨⟨x₀, hx₀v⟩, hx₀C, rfl⟩⟩⟩

private lemma connected_induce_compl_cutCompVerts {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) (C : (G.induce {v}ᶜ).ConnectedComponent) :
    ((⊤ : G.Subgraph).induce (cutCompVerts G v C)ᶜ).Connected := by
  have hv_mem : v ∈ (cutCompVerts G v C)ᶜ := notMem_cutCompVerts_self v C
  rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
  refine ⟨⟨v, hv_mem⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  by_cases hyv : y = v
  · subst hyv; rfl
  · let C' := (G.induce {v}ᶜ).connectedComponentMk ⟨y, hyv⟩
    have hne : C' ≠ C := fun heq ↦ hy (mem_cutCompVerts_iff.mpr ⟨hyv, heq⟩)
    have hsub : cutCompVerts G v C' ⊆ (cutCompVerts G v C)ᶜ :=
      fun z hz hzC ↦ Set.disjoint_left.mp (disjoint_cutCompVerts hne) hz hzC
    obtain ⟨a, ha_adj, haC'⟩ := exists_adj_cutCompVerts hconn v C'
    have hadj_ind : (((⊤ : G.Subgraph).induce (cutCompVerts G v C)ᶜ).coe).Adj
        ⟨v, hv_mem⟩ ⟨a, hsub haC'⟩ := ⟨hv_mem, hsub haC', ha_adj⟩
    exact hadj_ind.reachable.trans
      (reachable_induce_of_cutComp hsub haC' (mem_cutCompVerts_iff.mpr ⟨hyv, rfl⟩))

private lemma neighborSet_eq_toSubgraph_of_mem_internalSupport {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y w : V} {p : G.Walk x y}
    (hbin : IsBinaryPath G p) (hw : w ∈ internalSupport p) :
    G.neighborSet w = p.toSubgraph.neighborSet w := by
  obtain ⟨q, r, -, -, hqr⟩ := hbin.1.mem_support_iff_exists_append.mp hw.1
  have hstep : ∀ {z : V} (s : G.Walk w z), w ≠ z →
      ∃ u, s.toSubgraph.Adj w u ∧ u ∈ s.support.tail := by
    intro z s hwz
    cases s with
    | nil => exact absurd rfl hwz
    | @cons _ u _ hadj s' =>
      exact ⟨u, Or.inl (subgraphOfAdj_adj_self hadj), s'.start_mem_support⟩
  obtain ⟨u₁, hadj₁, hu₁⟩ := hstep q.reverse hw.2.1
  rw [Walk.toSubgraph_reverse] at hadj₁
  have hmem₁ : u₁ ∈ q.support := by
    have := List.mem_of_mem_tail hu₁
    rwa [Walk.support_reverse, List.mem_reverse] at this
  obtain ⟨u₂, hadj₂, hmem₂⟩ := hstep r hw.2.2
  have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ by
    have hnd := hbin.1.support_nodup
    rw [hqr, Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 u₁ hmem₁ u₂ hmem₂ heq
  have hp_sub : ({u₁, u₂} : Set V) ⊆ p.toSubgraph.neighborSet w := by
    intro z hz; rw [hqr, Walk.toSubgraph_append]
    rcases hz with rfl | rfl; exacts [Or.inl hadj₁, Or.inr hadj₂]
  have h2 : 2 ≤ (p.toSubgraph.neighborSet w).ncard :=
    Set.ncard_pair hu₁₂ ▸ Set.ncard_le_ncard hp_sub (Set.toFinite _)
  exact (Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset w)
    (by rw [hbin.2 w hw]; exact h2) (Set.toFinite _)).symm

private lemma exists_neighborSet_toSubgraph_start {V : Type*} {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) (hxy : x ≠ y) :
    ∃ w₁, p.toSubgraph.neighborSet x = {w₁} := by
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ w₁ _ hadj p' =>
    have hx_not : x ∉ p'.toSubgraph.verts :=
      Walk.mem_verts_toSubgraph p' |>.not.mpr hp.start_notMem_tail_support
    have hemp : p'.toSubgraph.neighborSet x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hx_not (p'.toSubgraph.edge_vert h)
    refine ⟨w₁, ?_⟩
    ext z
    change z ∈ (G.subgraphOfAdj hadj).neighborSet x ∨ z ∈ p'.toSubgraph.neighborSet x ↔ z ∈ {w₁}
    simp [hemp]

private lemma cut_deg_two_info {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {v : V} (hv_cut : G.IsCutVertex v)
    (hv_deg : (G.neighborSet v).ncard = 2) :
    ∃ (C₁ C₂ : (G.induce {v}ᶜ).ConnectedComponent) (a₁ a₂ : V),
      C₁ ≠ C₂ ∧ a₁ ≠ a₂ ∧ a₁ ∈ cutCompVerts G v C₁ ∧ a₂ ∈ cutCompVerts G v C₂ ∧
      G.neighborSet v = {a₁, a₂} ∧
      cutCompVerts G v C₁ ∪ cutCompVerts G v C₂ = {v}ᶜ := by
  obtain ⟨C₁, C₂, hC₁₂⟩ := exists_ne_cutComp_of_isCutVertex hv_cut
  obtain ⟨a₁, ha₁_adj, ha₁C₁⟩ := exists_adj_cutCompVerts hconn v C₁
  obtain ⟨a₂, ha₂_adj, ha₂C₂⟩ := exists_adj_cutCompVerts hconn v C₂
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦
    Set.disjoint_left.mp (disjoint_cutCompVerts hC₁₂) ha₁C₁ (h ▸ ha₂C₂)
  have hsub : ({a₁, a₂} : Set V) ⊆ G.neighborSet v := by rintro z (rfl | rfl) <;> assumption
  have hset : G.neighborSet v = {a₁, a₂} :=
    (Set.eq_of_subset_of_ncard_le hsub (by rw [hv_deg, Set.ncard_pair ha₁₂]) (Set.toFinite _)).symm
  refine ⟨C₁, C₂, a₁, a₂, hC₁₂, ha₁₂, ha₁C₁, ha₂C₂, hset, ?_⟩
  ext z
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hzv ↦ ?_⟩
  · rcases h with h | h <;> exact fun hzv ↦ notMem_cutCompVerts_self v _ (hzv ▸ h)
  · let C := (G.induce {v}ᶜ).connectedComponentMk ⟨z, hzv⟩
    obtain ⟨b, hb_adj, hbC⟩ := exists_adj_cutCompVerts hconn v C
    rcases (hset ▸ hb_adj : b ∈ ({a₁, a₂} : Set V)) with rfl | rfl
    · obtain ⟨_, rfl⟩ := mem_cutCompVerts_iff.mp ha₁C₁
      obtain ⟨_, hC⟩ := mem_cutCompVerts_iff.mp hbC
      exact Or.inl (mem_cutCompVerts_iff.mpr ⟨hzv, hC.symm⟩)
    · obtain ⟨_, rfl⟩ := mem_cutCompVerts_iff.mp ha₂C₂
      obtain ⟨_, hC⟩ := mem_cutCompVerts_iff.mp hbC
      exact Or.inr (mem_cutCompVerts_iff.mpr ⟨hzv, hC.symm⟩)

private lemma walk_from_cut_mem_cutCompVerts {V : Type*} {G : SimpleGraph V} {v y b : V}
    {C : (G.induce {v}ᶜ).ConnectedComponent} {r' : G.Walk b y}
    (hb : b ∈ cutCompVerts G v C) (hv_not : v ∉ r'.support)
    {z : V} (hz : z ∈ r'.support) : z ∈ cutCompVerts G v C := by
  obtain ⟨hbv, hb_mk⟩ := mem_cutCompVerts_iff.mp hb
  have hzv : z ≠ v := fun h ↦ hv_not (h ▸ hz)
  have hreach : (G.induce {v}ᶜ).Reachable ⟨b, hbv⟩ ⟨z, hzv⟩ :=
    (r'.induce {v}ᶜ fun u hu huv ↦ hv_not (huv ▸ hu)).reachable_of_mem_support (by simp)
      (by rw [Walk.support_induce, List.mem_attachWith]; exact hz)
  exact mem_cutCompVerts_iff.mpr ⟨hzv, (ConnectedComponent.eq.mpr hreach.symm).trans hb_mk⟩

private lemma endpoints_cutComp_of_cut_deg_two {V : Type*} {G : SimpleGraph V} {v a₁ a₂ x y : V}
    {C₁ C₂ : (G.induce {v}ᶜ).ConnectedComponent}
    (ha₁ : a₁ ∈ cutCompVerts G v C₁) (ha₂ : a₂ ∈ cutCompVerts G v C₂)
    (hset : G.neighborSet v = {a₁, a₂})
    {p : G.Walk x y} (hp : p.IsPath) (hv : v ∈ internalSupport p) :
    (x ∈ cutCompVerts G v C₁ ∧ y ∈ cutCompVerts G v C₂) ∨
      (x ∈ cutCompVerts G v C₂ ∧ y ∈ cutCompVerts G v C₁) := by
  obtain ⟨q, r, hq_path, hr_path, hqr⟩ := hp.mem_support_iff_exists_append.mp hv.1
  have hstep : ∀ {z : V} (s : G.Walk v z), s.IsPath → v ≠ z →
      ∃ (b : V) (s' : G.Walk b z), G.Adj v b ∧ v ∉ s'.support ∧ b ∈ s.support.tail := by
    intro z s hs hvz
    cases s with
    | nil => exact absurd rfl hvz
    | @cons _ b _ hadj s' =>
      exact ⟨b, s', hadj, hs.start_notMem_tail_support, s'.start_mem_support⟩
  obtain ⟨b₁, q', hadj₁, hv_q', hb₁_tail⟩ := hstep q.reverse hq_path.reverse hv.2.1
  obtain ⟨b₂, r', hadj₂, hv_r', hb₂_tail⟩ := hstep r hr_path hv.2.2
  have hb₁_q : b₁ ∈ q.support := by
    have := List.mem_of_mem_tail hb₁_tail
    rwa [Walk.support_reverse, List.mem_reverse] at this
  have hb₁₂ : b₁ ≠ b₂ := fun heq ↦ by
    have hnd := hp.support_nodup
    rw [hqr, Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 b₁ hb₁_q b₂ hb₂_tail heq
  have hb₁_mem : b₁ ∈ ({a₁, a₂} : Set V) := by rw [← hset]; exact hadj₁
  have hb₂_mem : b₂ ∈ ({a₁, a₂} : Set V) := by rw [← hset]; exact hadj₂
  rcases hb₁_mem with rfl | rfl <;> rcases hb₂_mem with rfl | rfl
  · exact absurd rfl hb₁₂
  · exact Or.inl ⟨walk_from_cut_mem_cutCompVerts ha₁ hv_q' q'.end_mem_support,
      walk_from_cut_mem_cutCompVerts ha₂ hv_r' r'.end_mem_support⟩
  · exact Or.inr ⟨walk_from_cut_mem_cutCompVerts ha₂ hv_q' q'.end_mem_support,
      walk_from_cut_mem_cutCompVerts ha₁ hv_r' r'.end_mem_support⟩
  · exact absurd rfl hb₁₂

private lemma ncard_neighborSet_start_ne_two_of_max_binaryPath {V : Type*} [Finite V]
    {G : SimpleGraph V} {v x y : V} {p : G.Walk x y}
    (hbin : IsBinaryPath G p) (hv : v ∈ internalSupport p) (hnot_adj : ¬G.Adj x y)
    (hmax : ∀ (x' y' : V) (q : G.Walk x' y'),
      IsBinaryPath G q → v ∈ internalSupport q → q.length ≤ p.length) :
    (G.neighborSet x).ncard ≠ 2 := by
  intro hx_deg
  have hxy : x ≠ y := fun hxy ↦ by
    subst hxy
    have h1 := hv.1
    rw [eq_nil_of_isPath_loop p hbin.1] at h1
    exact hv.2.1 (by simpa using h1)
  obtain ⟨w₁, hw₁_eq⟩ := exists_neighborSet_toSubgraph_start hbin.1 hxy
  have hne : (G.neighborSet x \ {w₁}).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h0
    have hle := Set.ncard_le_ncard h0 (Set.finite_singleton w₁)
    rw [Set.ncard_singleton, hx_deg] at hle; omega
  obtain ⟨x', hx'_adj, hx'_ne⟩ := hne
  have hadj₀ : G.Adj x' x := hx'_adj.symm
  have hx'_not_supp : x' ∉ p.support := by
    intro hx'_supp
    by_cases hx'x : x' = x
    · exact hadj₀.ne hx'x
    · by_cases hx'y : x' = y
      · exact hnot_adj (hx'y ▸ hadj₀.symm)
      · have hnb := neighborSet_eq_toSubgraph_of_mem_internalSupport hbin ⟨hx'_supp, hx'x, hx'y⟩
        have hx_in : x ∈ p.toSubgraph.neighborSet x' := hnb ▸ hadj₀
        have hx'_in : x' ∈ p.toSubgraph.neighborSet x := hx_in.symm
        rw [hw₁_eq, Set.mem_singleton_iff] at hx'_in
        exact hx'_ne hx'_in
  let q : G.Walk x' y := Walk.cons hadj₀ p
  have hq_bin : IsBinaryPath G q := by
    refine ⟨(Walk.cons_isPath_iff hadj₀ p).mpr ⟨hbin.1, hx'_not_supp⟩, fun w ⟨hw_s, hwx', hwy⟩ ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hw_s
    by_cases hwx : w = x
    · exact hwx ▸ hx_deg
    · exact hbin.2 w ⟨hw_s.resolve_left hwx', hwx, hwy⟩
  have hv_q : v ∈ internalSupport q :=
    ⟨List.mem_cons_of_mem _ hv.1, fun hvx' ↦ hx'_not_supp (hvx' ▸ hv.1), hv.2.2⟩
  have hle := hmax x' y q hq_bin hv_q
  simp [q] at hle

private lemma walk_exists_adj_end {W : Type*} {H : SimpleGraph W} {a b : W} (B : H.Walk a b)
    (hab : a ≠ b) : ∃ u ∈ B.support, u ≠ b ∧ H.Adj u b := by
  induction B with
  | nil => exact absurd rfl hab
  | @cons a c b hadj B' ih =>
    by_cases hcb : c = b
    · subst hcb; exact ⟨a, List.mem_cons_self, hab, hadj⟩
    · obtain ⟨u, hu, hub, hadj'⟩ := ih hcb
      exact ⟨u, List.mem_cons_of_mem _ hu, hub, hadj'⟩

private lemma connected_plate_minus_internalSupport {V : Type*} [Finite V] {G : SimpleGraph V}
    {v x y : V} {C₁ C₂ : (G.induce {v}ᶜ).ConnectedComponent}
    (hC₁₂ : C₁ ≠ C₂) {p : G.Walk x y} (hbin : IsBinaryPath G p)
    (hxC₁ : x ∈ cutCompVerts G v C₁) (hyC₂ : y ∈ cutCompVerts G v C₂) :
    ((⊤ : G.Subgraph).induce (cutCompVerts G v C₁ \ internalSupport p)).Connected := by
  classical
  let P₁ := cutCompVerts G v C₁ \ internalSupport p
  have hxP₁ : x ∈ P₁ := ⟨hxC₁, left_notMem_internalSupport p⟩
  rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
  refine ⟨⟨x, hxP₁⟩, fun ⟨z, hzP₁⟩ ↦ ?_⟩
  obtain ⟨hzv, hz_mk⟩ := mem_cutCompVerts_iff.mp hzP₁.1
  obtain ⟨hxv, hx_mk⟩ := mem_cutCompVerts_iff.mp hxC₁
  obtain ⟨w₀⟩ := ConnectedComponent.exact (hz_mk.trans hx_mk.symm)
  let Q : (G.induce {v}ᶜ).Walk ⟨z, hzv⟩ ⟨x, hxv⟩ := w₀.toPath
  have hQ_path : Q.IsPath := w₀.toPath.2
  have hQ_C₁ : ∀ u ∈ Q.support, u.1 ∈ cutCompVerts G v C₁ := fun u hu ↦
    mem_cutCompVerts_iff.mpr ⟨u.2,
      (ConnectedComponent.eq.mpr (Q.reachable_of_mem_support Q.start_mem_support hu).symm).trans
        hz_mk⟩
  have hQ_avoid : ∀ u ∈ Q.support, u.1 ∉ internalSupport p := by
    by_contra! hex
    obtain ⟨u₀, hu₀_supp, hu₀_int⟩ := hex
    cases nonempty_fintype V
    let F : Finset ({v}ᶜ : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ internalSupport p
    obtain ⟨b, B, Q₂, hQ_eq, hbF, hBF, -⟩ :=
      Walk.exists_eq_append_of_exists_mem_support F Q
        ⟨u₀, hu₀_supp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_int⟩⟩
    have hb_int : b.1 ∈ internalSupport p := (Finset.mem_filter.mp hbF).2
    have hzb : (⟨z, hzv⟩ : ({v}ᶜ : Set V)) ≠ b := fun h ↦ by
      have hb_eq : z = b.1 := congrArg Subtype.val h
      exact hzP₁.2 (hb_eq.symm ▸ hb_int)
    have hbx : b ≠ ⟨x, hxv⟩ := fun h ↦ by
      have hb_eq : b.1 = x := congrArg Subtype.val h
      exact left_notMem_internalSupport p (hb_eq ▸ hb_int)
    obtain ⟨u, huB, hub, hadj_ub⟩ := walk_exists_adj_end B hzb
    have hu_not_int : u.1 ∉ internalSupport p := fun huint ↦
      hBF u huB hub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huint⟩)
    have hnb := neighborSet_eq_toSubgraph_of_mem_internalSupport hbin hb_int
    have hu_nb : u.1 ∈ p.toSubgraph.neighborSet b.1 := hnb ▸ hadj_ub.symm
    have hu_in_p : u.1 ∈ p.support := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hu_nb.symm)
    have hu_C₁ : u.1 ∈ cutCompVerts G v C₁ :=
      hQ_C₁ u (by rw [hQ_eq, Walk.mem_support_append_iff]; exact Or.inl huB)
    have hu_ne_y : u.1 ≠ y :=
      fun huy ↦ Set.disjoint_left.mp (disjoint_cutCompVerts hC₁₂) hu_C₁ (huy ▸ hyC₂)
    have hu_eq_x : u = ⟨x, hxv⟩ :=
      Subtype.ext (by_contra fun hux ↦ hu_not_int ⟨hu_in_p, hux, hu_ne_y⟩)
    have hx_tail : ⟨x, hxv⟩ ∈ Q₂.support.tail := Q₂.end_mem_tail_support fun hnil ↦ hbx hnil.eq
    have hnd := hQ_path.support_nodup
    rw [hQ_eq, Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 ⟨x, hxv⟩ (hu_eq_x ▸ huB) ⟨x, hxv⟩ hx_tail rfl
  let f : G.induce {v}ᶜ →g G := (Embedding.induce {v}ᶜ).toHom
  have hmap_mem : ∀ w ∈ (Q.map f).support, w ∈ P₁ := by
    intro w hw; rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw; exact ⟨hQ_C₁ u hu, hQ_avoid u hu⟩
  rw [← induce_eq_coe_induce_top]
  exact (((Q.map f).induce P₁ hmap_mem).reachable).symm

private lemma deg_two_case_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    {v : V} (hv_cut : G.IsCutVertex v) (hv_deg : (G.neighborSet v).ncard = 2) :
    ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ ∧
      H₁.Connected ∧ H₂.Connected ∧
      (∀ x : H₁.verts, 2 ≤ (H₁.coe.neighborSet x).ncard) ∧
      (∀ y : H₂.verts, 2 ≤ (H₂.coe.neighborSet y).ncard) := by
  classical
  cases nonempty_fintype V
  obtain ⟨C₁₀, C₂₀, a₁, a₂, hC₁₂₀, ha₁₂, ha₁C₁, ha₂C₂, hv_set, hS_union₀⟩ :=
    cut_deg_two_info hconn hv_cut hv_deg
  let L : Set ℕ := {n | ∃ (x y : V) (p : G.Walk x y),
    IsBinaryPath G p ∧ v ∈ internalSupport p ∧ p.length = n}
  have hL_ne : L.Nonempty := by
    have ha₁_nb : a₁ ∈ G.neighborSet v := by rw [hv_set]; simp
    have ha₂_nb : a₂ ∈ G.neighborSet v := by rw [hv_set]; simp
    have hadj₁ : G.Adj a₁ v := ha₁_nb.symm
    have hadj₂ : G.Adj v a₂ := ha₂_nb
    let p₀ : G.Walk a₁ a₂ := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
    have hp₀_path : p₀.IsPath := by
      rw [Walk.isPath_def]; simp [p₀, hadj₁.ne, hadj₂.ne, ha₁₂]
    have hp₀_bin : IsBinaryPath G p₀ := ⟨hp₀_path, fun w ⟨hw_s, hwa₁, hwa₂⟩ ↦ by
      simp only [p₀, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw_s
      rcases hw_s with rfl | rfl | rfl
      exacts [absurd rfl hwa₁, hv_deg, absurd rfl hwa₂]⟩
    exact ⟨2, a₁, a₂, p₀, hp₀_bin, ⟨by simp [p₀], hadj₁.ne.symm, hadj₂.ne⟩, rfl⟩
  have hL_bdd : BddAbove L := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨_, _, p, hp, -, rfl⟩
    have hlen : p.support.length ≤ Fintype.card V := hp.1.support_nodup.length_le_card
    rw [Walk.length_support] at hlen; omega
  obtain ⟨x, y, p, hbin, hv_int, hp_len⟩ := Nat.sSup_mem hL_ne hL_bdd
  have hmax : ∀ (x' y' : V) (q : G.Walk x' y'),
      IsBinaryPath G q → v ∈ internalSupport q → q.length ≤ p.length :=
    fun x' y' q hq hvq ↦ hp_len ▸ le_csSup hL_bdd ⟨x', y', q, hq, hvq, rfl⟩
  obtain ⟨C₁, C₂, hC₁₂, hS_union, hxC₁, hyC₂⟩ :
      ∃ C₁ C₂ : (G.induce {v}ᶜ).ConnectedComponent,
        C₁ ≠ C₂ ∧ cutCompVerts G v C₁ ∪ cutCompVerts G v C₂ = {v}ᶜ ∧
        x ∈ cutCompVerts G v C₁ ∧ y ∈ cutCompVerts G v C₂ := by
    rcases endpoints_cutComp_of_cut_deg_two ha₁C₁ ha₂C₂ hv_set hbin.1 hv_int with h | h
    · exact ⟨C₁₀, C₂₀, hC₁₂₀, hS_union₀, h.1, h.2⟩
    · exact ⟨C₂₀, C₁₀, hC₁₂₀.symm, Set.union_comm _ _ ▸ hS_union₀, h.1, h.2⟩
  have hnot_adj_xy : ¬G.Adj x y := fun hadj ↦ hv_int.2.2
    (eq_of_adj_of_notMem_cutCompVerts hxC₁ hadj
      (fun hy₁ ↦ Set.disjoint_left.mp (disjoint_cutCompVerts hC₁₂) hy₁ hyC₂)).symm
  have hinter_rev : internalSupport p.reverse = internalSupport p := by
    ext u; simp [mem_internalSupport, and_comm]
  have hx_deg3 : 3 ≤ (G.neighborSet x).ncard := by
    have := hdeg x
    have := ncard_neighborSet_start_ne_two_of_max_binaryPath hbin hv_int hnot_adj_xy hmax
    omega
  have hy_deg3 : 3 ≤ (G.neighborSet y).ncard := by
    have := hdeg y
    have := ncard_neighborSet_start_ne_two_of_max_binaryPath hbin.reverse (hinter_rev ▸ hv_int)
      (fun h ↦ hnot_adj_xy h.symm) fun x' y' q hq hvq ↦ by simpa using hmax x' y' q hq hvq
    omega
  let S₁ := cutCompVerts G v C₁
  let S₂ := cutCompVerts G v C₂
  let H₁ : G.Subgraph := (⊤ : G.Subgraph).induce (S₁ \ internalSupport p)
  let H₂ : G.Subgraph := (⊤ : G.Subgraph).induce (S₂ \ internalSupport p)
  have hdisj_H : Disjoint H₁.verts H₂.verts :=
    (disjoint_cutCompVerts hC₁₂).mono Set.sdiff_subset Set.sdiff_subset
  have hH₁_p : H₁.verts ∩ p.toSubgraph.verts = {x} := by
    ext z; simp only [H₁, Subgraph.induce_verts, Set.mem_inter_iff, Set.mem_sdiff,
      Walk.mem_verts_toSubgraph, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hzS₁, hz_not_int⟩, hzp⟩ ↦ by_contra fun hzx ↦ hz_not_int ⟨hzp, hzx,
      fun h ↦ Set.disjoint_left.mp (disjoint_cutCompVerts hC₁₂) hzS₁ (h ▸ hyC₂)⟩, ?_⟩
    rintro rfl; exact ⟨⟨hxC₁, left_notMem_internalSupport p⟩, p.start_mem_support⟩
  have hH₂_p : H₂.verts ∩ p.toSubgraph.verts = {y} := by
    ext z; simp only [H₂, Subgraph.induce_verts, Set.mem_inter_iff, Set.mem_sdiff,
      Walk.mem_verts_toSubgraph, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hzS₂, hz_not_int⟩, hzp⟩ ↦ by_contra fun hzy ↦ hz_not_int ⟨hzp,
      fun h ↦ Set.disjoint_left.mp (disjoint_cutCompVerts hC₁₂) (h ▸ hxC₁) hzS₂, hzy⟩, ?_⟩
    rintro rfl; exact ⟨⟨hyC₂, right_notMem_internalSupport p⟩, p.end_mem_support⟩
  have hsup : H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤ := by
    ext z w
    · simp only [Subgraph.verts_sup, Subgraph.verts_top, Set.mem_union, Set.mem_univ, iff_true,
        H₁, H₂, Subgraph.induce_verts, Set.mem_sdiff, Walk.mem_verts_toSubgraph]
      by_cases hzp : z ∈ internalSupport p
      · exact Or.inr hzp.1
      · have hzv : z ∈ ({v}ᶜ : Set V) := fun hzv ↦ hzp (hzv ▸ hv_int)
        rw [← hS_union] at hzv
        exact hzv.elim (fun h ↦ Or.inl (Or.inl ⟨h, hzp⟩)) (fun h ↦ Or.inl (Or.inr ⟨h, hzp⟩))
    · simp only [Subgraph.sup_adj, Subgraph.top_adj]
      refine ⟨fun h ↦ h.elim (fun h ↦ h.elim H₁.adj_sub H₂.adj_sub) p.toSubgraph.adj_sub,
        fun hadj ↦ ?_⟩
      by_cases hzp : z ∈ internalSupport p
      · have hwz : w ∈ p.toSubgraph.neighborSet z := by
          rw [← neighborSet_eq_toSubgraph_of_mem_internalSupport hbin hzp]; exact hadj
        exact Or.inr hwz
      · by_cases hwp : w ∈ internalSupport p
        · have hzw : z ∈ p.toSubgraph.neighborSet w := by
            rw [← neighborSet_eq_toSubgraph_of_mem_internalSupport hbin hwp]; exact hadj.symm
          exact Or.inr hzw.symm
        · have hzv : z ∈ ({v}ᶜ : Set V) := fun h ↦ hzp (h ▸ hv_int)
          have hwv : w ≠ v := fun h ↦ hwp (h ▸ hv_int)
          rw [← hS_union] at hzv
          rcases hzv with hz₁ | hz₂
          · exact Or.inl (Or.inl ⟨⟨hz₁, hzp⟩, ⟨mem_cutCompVerts_of_adj hz₁ hadj hwv, hwp⟩, hadj⟩)
          · exact Or.inl (Or.inr ⟨⟨hz₂, hzp⟩, ⟨mem_cutCompVerts_of_adj hz₂ hadj hwv, hwp⟩, hadj⟩)
  have hdeg_plate : ∀ (C' C'' : (G.induce {v}ᶜ).ConnectedComponent) (hc : C' ≠ C'')
      (e : V) (he : e ∈ cutCompVerts G v C') (he_other : V)
      (he_other_mem : he_other ∈ cutCompVerts G v C'')
      (hp' : G.Walk e he_other) (hbin' : IsBinaryPath G hp')
      (hv' : v ∈ internalSupport hp') (he_deg : 3 ≤ (G.neighborSet e).ncard)
      (z : ((⊤ : G.Subgraph).induce (cutCompVerts G v C' \ internalSupport hp')).verts),
      2 ≤ ((((⊤ : G.Subgraph).induce
        (cutCompVerts G v C' \ internalSupport hp')).coe).neighborSet z).ncard := by
    intro C' C'' hc e he he_other he_other_mem hp' hbin' hv' he_deg z
    rw [ncard_neighborSet_induce_top]
    obtain ⟨w₁, hw₁_eq⟩ := exists_neighborSet_toSubgraph_start hbin'.1
      (fun heq ↦ Set.disjoint_left.mp (disjoint_cutCompVerts hc) he (heq ▸ he_other_mem))
    have hdiff_sub : G.neighborSet z.1 \ (cutCompVerts G v C' \ internalSupport hp') ⊆
        if z.1 = e then {w₁} else ∅ := by
      intro u ⟨hu_adj, hu_not⟩
      by_cases hu_int : u ∈ internalSupport hp'
      · have hnb := neighborSet_eq_toSubgraph_of_mem_internalSupport hbin' hu_int
        have hz_nb : z.1 ∈ hp'.toSubgraph.neighborSet u := hnb ▸ hu_adj.symm
        have hz_in_p : z.1 ∈ hp'.support :=
          hp'.mem_verts_toSubgraph.mp (hp'.toSubgraph.edge_vert hz_nb.symm)
        have hze : z.1 = e := by_contra fun hze ↦ z.2.2 ⟨hz_in_p, hze,
          fun h ↦ Set.disjoint_left.mp (disjoint_cutCompVerts hc) z.2.1
            (by rw [h]; exact he_other_mem)⟩
        rw [hze] at hz_nb ⊢; simp only [↓reduceIte]
        exact hw₁_eq ▸ hz_nb.symm
      · exact absurd ⟨mem_cutCompVerts_of_adj z.2.1 hu_adj fun huv ↦ hu_int (huv ▸ hv'), hu_int⟩
          hu_not
    by_cases hze : z.1 = e
    · simp only [hze, ↓reduceIte] at hdiff_sub
      have hsub_u : G.neighborSet e ⊆
          (G.neighborSet e ∩ (cutCompVerts G v C' \ internalSupport hp')) ∪ {w₁} := fun u hu ↦
        if hu' : u ∈ cutCompVerts G v C' \ internalSupport hp' then Or.inl ⟨hu, hu'⟩
        else Or.inr (hdiff_sub ⟨hu, hu'⟩)
      have hle := (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_singleton] at hle; rw [hze]; omega
    · simp only [hze, ↓reduceIte, Set.subset_empty_iff, Set.sdiff_eq_empty] at hdiff_sub
      rw [Set.inter_eq_left.mpr hdiff_sub]; exact hdeg z.1
  refine ⟨H₁, H₂, (isDumbbellSubgraphs_iff_oriented G H₁ H₂).mpr
      ⟨x, y, p, by rw [hdisj_H.inter_eq]; exact Set.subsingleton_empty,
        hsup, hbin, hH₁_p, hH₂_p, fun _ ↦ hdisj_H⟩,
    connected_plate_minus_internalSupport hC₁₂ hbin hxC₁ hyC₂,
    connected_plate_minus_internalSupport hC₁₂.symm hbin.reverse hyC₂ hxC₁ |>.mono'
      (fun a b hab ↦ by simpa [H₂, S₂, hinter_rev] using hab)
      (by ext u; simp [H₂, S₂, hinter_rev]),
    hdeg_plate C₁ C₂ hC₁₂ x hxC₁ y hyC₂ p hbin hv_int hx_deg3,
    fun z ↦ ?_⟩
  have h := hdeg_plate C₂ C₁ hC₁₂.symm y hyC₂ x hxC₁ p.reverse hbin.reverse
    (hinter_rev ▸ hv_int) hy_deg3 ⟨z.1, by simpa [H₂, S₂, hinter_rev] using z.2⟩
  rw [ncard_neighborSet_induce_top] at h ⊢
  simpa [hinter_rev] using h

private lemma deg_two_case_two_unique_neighbor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hall3 : ∀ w : V, G.IsCutVertex w → 3 ≤ (G.neighborSet w).ncard)
    {v : V} (hv_cut : G.IsCutVertex v)
    {C : (G.induce {v}ᶜ).ConnectedComponent}
    (huniq : (G.neighborSet v ∩ cutCompVerts G v C).ncard = 1) :
    ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ ∧
      H₁.Connected ∧ H₂.Connected ∧
      (∀ x : H₁.verts, 2 ≤ (H₁.coe.neighborSet x).ncard) ∧
      (∀ y : H₂.verts, 2 ≤ (H₂.coe.neighborSet y).ncard) := by
  classical
  cases nonempty_fintype V
  let S := cutCompVerts G v C
  obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp huniq
  have hu_mem : u ∈ G.neighborSet v ∩ S := hu_eq ▸ Set.mem_singleton u
  have hadj_uv : G.Adj u v := hu_mem.1.symm
  have huS : u ∈ S := hu_mem.2
  have hSne : (S \ {u}).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h0
    have hSu : S = {u} := Set.Subset.antisymm h0 (Set.singleton_subset_iff.mpr huS)
    have hnb_v : G.neighborSet u ⊆ {v} := fun z hz ↦ by
      by_cases hzv : z = v
      · exact hzv
      · have hzS : z ∈ S := mem_cutCompVerts_of_adj huS hz hzv
        rw [hSu, Set.mem_singleton_iff] at hzS
        exact absurd hzS hz.ne'
    have := Set.ncard_le_ncard hnb_v (Set.finite_singleton v)
    have := hdeg u
    rw [Set.ncard_singleton] at *
    omega
  obtain ⟨w, hwS, hwu⟩ := hSne
  have hwv : w ≠ v := by rintro rfl; exact notMem_cutCompVerts_self w C hwS
  have hu_cut : G.IsCutVertex u := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨w, v, hwu, hadj_uv.ne.symm, hconn.preconnected w v, fun q ↦ ?_⟩
    have hp_path : (q.reverse.toPath : G.Walk v w).IsPath := q.reverse.toPath.2
    have hp_sub : ∀ a ∈ (q.reverse.toPath : G.Walk v w).support, a ∈ q.support := fun a ha ↦ by
      have := Walk.support_toPath_subset_support q.reverse ha
      rwa [Walk.support_reverse, List.mem_reverse] at this
    generalize hpr : (q.reverse.toPath : G.Walk v w) = pr at hp_path hp_sub
    cases pr with
    | nil => exact absurd rfl hwv.symm
    | @cons _ z _ hadj_vz p' =>
      have hv_rev : v ∉ p'.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        exact hp_path.start_notMem_tail_support
      have hzS : z ∈ S := walk_from_cut_mem_cutCompVerts hwS hv_rev p'.reverse.end_mem_support
      have hzu : z = u := by
        have : z ∈ G.neighborSet v ∩ S := ⟨hadj_vz, hzS⟩
        rwa [hu_eq, Set.mem_singleton_iff] at this
      exact hzu ▸ hp_sub z (List.mem_cons_of_mem _ p'.start_mem_support)
  have hu_deg3 : 3 ≤ (G.neighborSet u).ncard := hall3 u hu_cut
  have hv_deg3 : 3 ≤ (G.neighborSet v).ncard := hall3 v hv_cut
  let H₁ : G.Subgraph := (⊤ : G.Subgraph).induce S
  let H₂ : G.Subgraph := (⊤ : G.Subgraph).induce Sᶜ
  let p : G.Walk u v := Walk.cons hadj_uv Walk.nil
  have hp_bin : IsBinaryPath G p := by
    refine ⟨by rw [Walk.isPath_def]; simp [p, hadj_uv.ne], fun z ⟨hzs, hzu, hzv⟩ ↦ ?_⟩
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzs
    rcases hzs with rfl | rfl; exacts [absurd rfl hzu, absurd rfl hzv]
  have hdisj_H : Disjoint H₁.verts H₂.verts := disjoint_compl_right
  have hp_sub_eq : p.toSubgraph = G.subgraphOfAdj hadj_uv := by simp [p]
  have hH₁_p : H₁.verts ∩ p.toSubgraph.verts = {u} := by
    ext z; simp only [H₁, hp_sub_eq, Subgraph.induce_verts,
      subgraphOfAdj_verts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzS, hzv⟩ ↦ ?_, ?_⟩
    · rcases hzv with rfl | rfl
      · rfl
      · exact absurd hzS (notMem_cutCompVerts_self z C)
    · rintro rfl; exact ⟨huS, Or.inl rfl⟩
  have hH₂_p : H₂.verts ∩ p.toSubgraph.verts = {v} := by
    ext z; simp only [H₂, hp_sub_eq, Subgraph.induce_verts, Set.mem_compl_iff,
      subgraphOfAdj_verts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzS, hzv⟩ ↦ ?_, ?_⟩
    · rcases hzv with rfl | rfl
      · exact absurd huS hzS
      · rfl
    · rintro rfl; exact ⟨notMem_cutCompVerts_self z C, Or.inr rfl⟩
  have hsup : H₁ ⊔ H₂ ⊔ p.toSubgraph = ⊤ := by
    ext a b
    · simp only [Subgraph.verts_sup, Subgraph.verts_top, H₁, H₂, Subgraph.induce_verts,
        Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      exact Or.inl (em (a ∈ S))
    · simp only [Subgraph.sup_adj, Subgraph.top_adj, H₁, H₂, Subgraph.induce_adj, hp_sub_eq,
        subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
      · rcases h with (h | h) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [h.2.2, h.2.2, hadj_uv, hadj_uv.symm]
      · by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
        · exact Or.inl (Or.inl ⟨haS, hbS, hab⟩)
        · have hbv : b = v := eq_of_adj_of_notMem_cutCompVerts haS hab hbS
          subst hbv
          have hau : a = u := by
            have : a ∈ G.neighborSet b ∩ S := ⟨hab.symm, haS⟩
            rwa [hu_eq, Set.mem_singleton_iff] at this
          exact Or.inr (Or.inl ⟨hau.symm, rfl⟩)
        · have hav : a = v := eq_of_adj_of_notMem_cutCompVerts hbS hab.symm haS
          subst hav
          have hbu : b = u := by
            have : b ∈ G.neighborSet a ∩ S := ⟨hab, hbS⟩
            rwa [hu_eq, Set.mem_singleton_iff] at this
          exact Or.inr (Or.inr ⟨hbu.symm, rfl⟩)
        · exact Or.inl (Or.inr ⟨haS, hbS, hab⟩)
  refine ⟨H₁, H₂, (isDumbbellSubgraphs_iff_oriented G H₁ H₂).mpr
      ⟨u, v, p, by rw [hdisj_H.inter_eq]; exact Set.subsingleton_empty,
        hsup, hp_bin, hH₁_p, hH₂_p, fun _ ↦ hdisj_H⟩,
    connected_induce_cutCompVerts v C, connected_induce_compl_cutCompVerts hconn v C,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [ncard_neighborSet_induce_top]
    by_cases hxu : x.1 = u
    · have hsub_u : G.neighborSet u ⊆ (G.neighborSet u ∩ S) ∪ {v} := fun z hz ↦
        if hzv : z = v then Or.inr hzv else Or.inl ⟨hz, mem_cutCompVerts_of_adj huS hz hzv⟩
      have hle := (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_singleton] at hle; rw [hxu]; omega
    · have heq : G.neighborSet x.1 ∩ S = G.neighborSet x.1 :=
        Set.inter_eq_left.mpr fun z hz ↦ by
          by_cases hzv : z = v
          · subst hzv
            have : x.1 ∈ G.neighborSet z ∩ S := ⟨hz.symm, x.2⟩
            rw [hu_eq, Set.mem_singleton_iff] at this
            exact absurd this hxu
          · exact mem_cutCompVerts_of_adj x.2 hz hzv
      rw [heq]; exact hdeg x.1
  · rw [ncard_neighborSet_induce_top]
    by_cases hyv : y.1 = v
    · have hsub_v : G.neighborSet v ⊆ (G.neighborSet v ∩ Sᶜ) ∪ {u} := fun z hz ↦
        if hzS : z ∈ S then Or.inr (hu_eq ▸ ⟨hz, hzS⟩) else Or.inl ⟨hz, hzS⟩
      have hle := (Set.ncard_le_ncard hsub_v (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_singleton] at hle; rw [hyv]; omega
    · have heq : G.neighborSet y.1 ∩ Sᶜ = G.neighborSet y.1 :=
        Set.inter_eq_left.mpr fun z hz hzS ↦
          hyv (eq_of_adj_of_notMem_cutCompVerts hzS hz.symm y.2)
      rw [heq]; exact hdeg y.1

private lemma deg_two_case_two_all_ge_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    {v : V} (hv_cut : G.IsCutVertex v)
    (hall2 : ∀ C : (G.induce {v}ᶜ).ConnectedComponent,
      2 ≤ (G.neighborSet v ∩ cutCompVerts G v C).ncard) :
    ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ ∧
      H₁.Connected ∧ H₂.Connected ∧
      (∀ x : H₁.verts, 2 ≤ (H₁.coe.neighborSet x).ncard) ∧
      (∀ y : H₂.verts, 2 ≤ (H₂.coe.neighborSet y).ncard) := by
  classical
  obtain ⟨C₁, C₂, hC₁₂⟩ := exists_ne_cutComp_of_isCutVertex hv_cut
  let S₁ := cutCompVerts G v C₁
  let H₁ : G.Subgraph := (⊤ : G.Subgraph).induce (insert v S₁)
  let H₂ : G.Subgraph := (⊤ : G.Subgraph).induce S₁ᶜ
  have hv_S₁c : v ∈ S₁ᶜ := notMem_cutCompVerts_self v C₁
  have hinter : H₁.verts ∩ H₂.verts = {v} := by
    ext z; simp only [H₁, H₂, Subgraph.induce_verts, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ h₁.resolve_right h₂, ?_⟩
    rintro rfl; exact ⟨Or.inl rfl, hv_S₁c⟩
  have hsup : H₁ ⊔ H₂ ⊔ (Walk.nil : G.Walk v v).toSubgraph = ⊤ := by
    ext a b
    · simp only [Subgraph.verts_sup, Subgraph.verts_top, H₁, H₂, Subgraph.induce_verts,
        Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_univ, iff_true]
      exact Or.inl (by by_cases h : a ∈ S₁; exacts [Or.inl (Or.inr h), Or.inr h])
    · simp only [Subgraph.sup_adj, Subgraph.top_adj, H₁, H₂, Subgraph.induce_adj,
        Walk.toSubgraph, singletonSubgraph_adj, Pi.bot_apply]
      refine ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.elim (fun x ↦ x.2.2) (fun x ↦ x.2.2)) False.elim,
        fun hab ↦ Or.inl ?_⟩
      by_cases ha : a ∈ S₁
      · have hb : b ∈ insert v S₁ :=
          if hbv : b = v then Or.inl hbv else Or.inr (mem_cutCompVerts_of_adj ha hab hbv)
        exact Or.inl ⟨Or.inr ha, hb, hab⟩
      · by_cases hb : b ∈ S₁
        · exact Or.inl ⟨Or.inl (eq_of_adj_of_notMem_cutCompVerts hb hab.symm ha), Or.inr hb, hab⟩
        · exact Or.inr ⟨ha, hb, hab⟩
  have hH₁_conn : H₁.Connected := by
    obtain ⟨a, ha_adj, haS₁⟩ := exists_adj_cutCompVerts hconn v C₁
    rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
    refine ⟨⟨v, Or.inl rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    rcases hz with rfl | hzS₁
    · rfl
    · have hadj_va : H₁.coe.Adj ⟨v, Or.inl rfl⟩ ⟨a, Or.inr haS₁⟩ :=
        ⟨Or.inl rfl, Or.inr haS₁, ha_adj⟩
      exact hadj_va.reachable.trans
        (reachable_induce_of_cutComp (Set.subset_insert v S₁) haS₁ hzS₁)
  refine ⟨H₁, H₂, (isDumbbellSubgraphs_iff_oriented G H₁ H₂).mpr
      ⟨v, v, Walk.nil, hinter ▸ Set.subsingleton_singleton, hsup, isBinaryPath_nil G v,
        by ext z; simp [H₁], by ext z; simp [H₂, hv_S₁c], fun h ↦ absurd rfl h⟩,
    hH₁_conn, connected_induce_compl_cutCompVerts hconn v C₁, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [ncard_neighborSet_induce_top]
    rcases x.2 with hxv | hxS₁
    · have hsub : G.neighborSet v ∩ S₁ ⊆ G.neighborSet v ∩ insert v S₁ :=
        Set.inter_subset_inter_right _ (Set.subset_insert v S₁)
      rw [hxv]
      exact (hall2 C₁).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    · have heq : G.neighborSet x.1 ∩ insert v S₁ = G.neighborSet x.1 :=
        Set.inter_eq_left.mpr fun z hz ↦
          if hzv : z = v then Or.inl hzv else Or.inr (mem_cutCompVerts_of_adj hxS₁ hz hzv)
      rw [heq]; exact hdeg x.1
  · rw [ncard_neighborSet_induce_top]
    by_cases hyv : y.1 = v
    · have hsub : G.neighborSet v ∩ cutCompVerts G v C₂ ⊆ G.neighborSet v ∩ S₁ᶜ :=
        Set.inter_subset_inter_right _ fun z hz₂ hz₁ ↦
          Set.disjoint_left.mp (disjoint_cutCompVerts hC₁₂) hz₁ hz₂
      rw [hyv]
      exact (hall2 C₂).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    · have heq : G.neighborSet y.1 ∩ S₁ᶜ = G.neighborSet y.1 :=
        Set.inter_eq_left.mpr fun z hz hz₁ ↦
          hyv (eq_of_adj_of_notMem_cutCompVerts hz₁ hz.symm y.2)
      rw [heq]; exact hdeg y.1

/-- Minimum-degree-two decomposition: every finite connected graph with minimum degree at least `2`
is either `2`-vertex-connected or decomposes as an `(H₁, H₂)`-dumbbell whose plate subgraphs are
connected and have minimum degree at least `2`. -/
theorem isVertexConnected_two_or_exists_isDumbbellSubgraphs
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    G.IsVertexConnected 2 ∨
      ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ ∧
        H₁.Connected ∧ H₂.Connected ∧
        (∀ x : H₁.verts, 2 ≤ (H₁.coe.neighborSet x).ncard) ∧
        (∀ y : H₂.verts, 2 ≤ (H₂.coe.neighborSet y).ncard) := by
  by_cases h2conn : G.IsVertexConnected 2
  · exact Or.inl h2conn
  · right
    have hcard3 : 3 ≤ ENat.card V := by
      obtain ⟨v₀⟩ := hconn.nonempty
      have hsub : insert v₀ (G.neighborSet v₀) ⊆ Set.univ := Set.subset_univ _
      have hnc := Set.ncard_le_ncard hsub Set.finite_univ
      have hnot : v₀ ∉ G.neighborSet v₀ := G.notMem_neighborSet_self
      rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_univ] at hnc
      have h2 := hdeg v₀
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast (by omega : 3 ≤ Nat.card V)
    have hhas_cut : ∃ v : V, G.IsCutVertex v := by
      rw [isVertexConnected_two_iff] at h2conn
      push Not at h2conn
      exact h2conn hcard3 hconn
    by_cases hex2 : ∃ v : V, G.IsCutVertex v ∧ (G.neighborSet v).ncard = 2
    · obtain ⟨v, hv_cut, hv_deg⟩ := hex2
      exact deg_two_case_one hconn hdeg hv_cut hv_deg
    · push Not at hex2
      have hall3 : ∀ w : V, G.IsCutVertex w → 3 ≤ (G.neighborSet w).ncard := fun w hw ↦ by
        have h1 := hdeg w; have h2 := hex2 w hw; omega
      obtain ⟨v, hv_cut⟩ := hhas_cut
      by_cases huniq : ∃ C : (G.induce {v}ᶜ).ConnectedComponent,
          (G.neighborSet v ∩ cutCompVerts G v C).ncard = 1
      · obtain ⟨C, hC⟩ := huniq
        exact deg_two_case_two_unique_neighbor hconn hdeg hall3 hv_cut hC
      · push Not at huniq
        refine deg_two_case_two_all_ge_two hconn hdeg hv_cut fun C ↦ ?_
        have hne : 1 ≤ (G.neighborSet v ∩ cutCompVerts G v C).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr (exists_adj_cutCompVerts hconn v C)
        have hne1 := huniq C
        omega

/-- `SimpleGraph.minDegree` version of `isVertexConnected_two_or_exists_isDumbbellSubgraphs`. -/
theorem isVertexConnected_two_or_exists_isDumbbellSubgraphs_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : 2 ≤ G.minDegree) :
    G.IsVertexConnected 2 ∨
      ∃ H₁ H₂ : G.Subgraph, IsDumbbellSubgraphs G H₁ H₂ ∧
        H₁.Connected ∧ H₂.Connected ∧
        (∀ x : H₁.verts, 2 ≤ (H₁.coe.neighborSet x).ncard) ∧
        (∀ y : H₂.verts, 2 ≤ (H₂.coe.neighborSet y).ncard) := by
  refine isVertexConnected_two_or_exists_isDumbbellSubgraphs hconn fun v ↦ ?_
  have hncard : (G.neighborSet v).ncard = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
      Set.ncard_eq_toFinset_card']
  rw [hncard]
  exact hdeg.trans (G.minDegree_le_degree v)

end Papers.arxiv_2302_11668
