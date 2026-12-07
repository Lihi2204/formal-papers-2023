module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v4,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.IrreducibleSpanningTree.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Cutsets, Blocking Sets, Exceptional Families, and `(k, U)`-Good Trees

Foundational graph-theoretic definitions, obstructions, exceptional sharp families, and
`(k, U)`-good tree predicates for `[2, k]`-spanning trees:

1. **Cutsets and `k`-blocking sets (`IsCutset`, `IsBlockingSet`)**: vertex cutsets via
   `SimpleGraph.IsVertexSep`, nonemptiness on connected graphs, component characterizations, and
   the cutset degree obstruction to `[2, k]`-spanning trees.
2. **Exceptional family `𝒢_{k,n}` (`IsExceptionalPartition`, `IsExceptionalGraph`,
   `exceptionalFamily`)**: partition conditions `(L1)`–`(L5)`, isomorphism invariance,
   connectedness, `σ₂(G) = n - 2`, the `k`-blocking set `L₂`, and `canonicalExceptionalGraph`.
3. **`(k, U)`-good trees (`IsGoodTree`, `IsSpanningGoodTree`)**: degree conditions outside and
   inside `U`, isomorphism transfer, equivalence at `U = ∅` with `[2, k]`-stem-free trees, and
   star-graph witnesses.

## Main declarations

- `IsCutset`, `IsCutset.nonempty_of_connected`, `isCutset_iff_nonempty_and_not_connected`,
  `isCutset_iff_two_le_card_connectedComponent`, `isCutset_image_iff`, `IsBlockingSet`,
  `isBlockingSet_iff_degree`, `isBlockingSet_image_iff`, `exists_isBlockingSet_iff`,
  `exists_mem_cutset_ncard_ge_of_isSpanningStemFreeTree`,
  `not_exists_isBlockingSet_of_isSpanningStemFreeTree`
- `IsExceptionalPartition`, `IsExceptionalGraph`, `exceptionalFamily`,
  `isExceptionalPartition_image_iff`, `isExceptionalGraph_iff_of_iso`,
  `isExceptionalGraph_iff_exists_iso_exceptionalFamily`,
  `isBlockingSet_snd_of_isExceptionalPartition`, `exists_isBlockingSet_of_isExceptionalGraph`,
  `not_exists_isSpanningStemFreeTree_of_isExceptionalGraph`, `connected_of_isExceptionalGraph`,
  `sigmaTwo_eq_of_isExceptionalGraph`, `connected_and_sigmaTwo_eq_of_mem_exceptionalFamily`,
  `canonicalExceptionalGraph`, `canonicalExceptionalGraph_mem_exceptionalFamily`,
  `exceptionalFamily_nonempty`
- `IsGoodTree`, `IsSpanningGoodTree`, `IsSpanningGoodTree.mono`, `isGoodTree_iff_of_iso`,
  `exists_isSpanningGoodTree_iff_of_iso`, `isStemFreeTree_of_isGoodTree_empty`,
  `isGoodTree_empty_iff_isStemFreeTree`, `isSpanningGoodTree_empty_iff_isSpanningStemFreeTree`,
  `isGoodTree_of_isStemFreeTree`, `isGoodTree_starGraph_singleton`

## Source correspondence

Corresponds to `arXiv:2303.03762v4` (`Part2_202412.tex`):
- `\label{sec1}` (lines 193–241): `(L1)`–`(L5)` (`IsExceptionalPartition`, `IsExceptionalGraph`,
  `exceptionalFamily`), cutsets, and `k`-blocking sets (`IsCutset`, `IsBlockingSet`,
  `exists_mem_cutset_ncard_ge_of_isSpanningStemFreeTree`,
  `not_exists_isBlockingSet_of_isSpanningStemFreeTree`).
- `\label{sec-pre}` (lines 338–342): `(k, U)`-good trees (`IsGoodTree`, `IsSpanningGoodTree`,
  `isGoodTree_empty_iff_isStemFreeTree`, `isSpanningGoodTree_empty_iff_isSpanningStemFreeTree`).
- `\label{prop-GGkn}` and `\label{sec-pf-thm3}` (lines 529–572): `connected_of_isExceptionalGraph`,
  `sigmaTwo_eq_of_isExceptionalGraph`, `connected_and_sigmaTwo_eq_of_mem_exceptionalFamily`,
  `isBlockingSet_snd_of_isExceptionalPartition`, `exists_isBlockingSet_of_isExceptionalGraph`,
  `not_exists_isSpanningStemFreeTree_of_isExceptionalGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Cutsets, `k`-Blocking Sets, and the `[2, k]`-Spanning Tree Obstruction -/

section CutsetsAndBlockingSets

variable {V W : Type*}

/-- A subset `U ⊆ V` is a vertex cutset of `G` if `U` separates some pair of vertices in `G`. -/
def IsCutset (G : SimpleGraph V) (U : Set V) : Prop := ∃ u v : V, G.IsVertexSep u v U

theorem isCutset_def (G : SimpleGraph V) (U : Set V) :
    IsCutset G U = (∃ u v : V, G.IsVertexSep u v U) := by rfl

@[simp, grind =]
theorem isCutset_iff {G : SimpleGraph V} {U : Set V} :
    IsCutset G U ↔ ∃ u v : V, G.IsVertexSep u v U := Iff.rfl

/-- Every vertex cutset of a connected graph is nonempty. -/
theorem IsCutset.nonempty_of_connected {G : SimpleGraph V} {U : Set V}
    (hG : G.Connected) (hU : IsCutset G U) : U.Nonempty := by
  obtain ⟨u, v, hsep⟩ := isCutset_iff.mp hU; obtain ⟨p⟩ := hG u v
  obtain ⟨w, _, hwU⟩ := (isVertexSep_iff.mp hsep).2.2 p; exact ⟨w, hwU⟩

/-- A subset `U ⊆ V` is a cutset of `G` if and only if `Uᶜ` is nonempty and `G.induce Uᶜ` is not
connected. -/
theorem isCutset_iff_nonempty_and_not_connected {G : SimpleGraph V} {U : Set V} :
    IsCutset G U ↔ (Uᶜ : Set V).Nonempty ∧ ¬ (G.induce Uᶜ).Connected := by
  simp only [isCutset_iff, isVertexSep_iff_not_reachable_induce_compl, connected_iff, Preconnected]
  refine ⟨fun ⟨u, v, hu, hv, hn⟩ ↦ ⟨⟨u, hu⟩, fun ⟨hp, _⟩ ↦ hn (hp ⟨u, hu⟩ ⟨v, hv⟩)⟩, ?_⟩
  rintro ⟨⟨x, hx⟩, hnconn⟩
  have hnpre : ¬ ∀ a b : ↑Uᶜ, (G.induce Uᶜ).Reachable a b := fun hp ↦ hnconn ⟨hp, ⟨⟨x, hx⟩⟩⟩
  push Not at hnpre; obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hnreach⟩ := hnpre; exact ⟨u, v, hu, hv, hnreach⟩

/-- On a finite vertex type, `U ⊆ V` is a cutset of `G` if and only if `G.induce Uᶜ` has at least
two connected components. -/
theorem isCutset_iff_two_le_card_connectedComponent [Finite V] {G : SimpleGraph V} {U : Set V} :
    IsCutset G U ↔ 2 ≤ Nat.card (G.induce Uᶜ).ConnectedComponent := by
  classical
  let _ : Fintype (G.induce Uᶜ).ConnectedComponent := Fintype.ofFinite _
  simp only [isCutset_iff, isVertexSep_iff_not_reachable_induce_compl, Nat.card_eq_fintype_card]
  have hnt : (2 ≤ Fintype.card (G.induce Uᶜ).ConnectedComponent) ↔
      Nontrivial (G.induce Uᶜ).ConnectedComponent := by
    rw [← Fintype.one_lt_card_iff_nontrivial]; omega
  rw [hnt, nontrivial_iff]
  refine ⟨fun ⟨u, v, hu, hv, hn⟩ ↦ ⟨(G.induce Uᶜ).connectedComponentMk ⟨u, hu⟩,
    (G.induce Uᶜ).connectedComponentMk ⟨v, hv⟩, fun heq ↦ hn (ConnectedComponent.eq.mp heq)⟩, ?_⟩
  rintro ⟨c₁, c₂, hne⟩
  induction c₁ using ConnectedComponent.ind with | h a =>
  induction c₂ using ConnectedComponent.ind with | h b =>
  exact ⟨a.1, b.1, a.2, b.2, fun hr ↦ hne (ConnectedComponent.eq.mpr hr)⟩

private lemma neighborSet_image_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) : H.neighborSet (e u) = e '' G.neighborSet u := by
  ext w; simp only [mem_neighborSet, Set.mem_image]
  exact ⟨fun h ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using h), e.apply_symm_apply w⟩,
    fun ⟨_, hv, hvw⟩ ↦ hvw ▸ e.map_rel_iff.mpr hv⟩

private lemma ncard_neighborSet_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) : (G.neighborSet u).ncard = (H.neighborSet (e u)).ncard := by
  rw [neighborSet_image_of_iso e u, Set.ncard_image_of_injective _ e.injective]

private lemma isVertexSep_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {u v : V} {U : Set V} : H.IsVertexSep (e u) (e v) (e '' U) ↔ G.IsVertexSep u v U := by
  simp only [isVertexSep_iff, e.injective.mem_set_image]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨w, hw, hwU⟩ := h (p.map e.toHom); rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw; exact ⟨z, hz, e.injective.mem_set_image.mp hwU⟩
  · obtain ⟨z, hz, hzU⟩ := h ((q.map e.symm.toHom).copy (e.symm_apply_apply u)
      (e.symm_apply_apply v))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, heq⟩ := hz; exact ⟨w, hw, ⟨z, hzU, by simp [← heq]⟩⟩

/-- Graph isomorphisms preserve and reflect vertex cutsets. -/
theorem isCutset_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {U : Set V} :
    IsCutset H (e '' U) ↔ IsCutset G U := by
  simp only [isCutset_iff]
  exact ⟨fun ⟨x, y, h⟩ ↦ ⟨e.symm x, e.symm y,
      (isVertexSep_image_iff_of_iso e).mp (by simpa using h)⟩,
    fun ⟨u, v, h⟩ ↦ ⟨e u, e v, (isVertexSep_image_iff_of_iso e).mpr h⟩⟩

/-- A subset `U ⊆ V` is a `k`-blocking set of `G` if `U` is a cutset of `G` and every vertex in `U`
has neighborhood cardinality in `[2, k]`. -/
def IsBlockingSet (k : ℕ) (G : SimpleGraph V) (U : Set V) : Prop :=
  IsCutset G U ∧ ∀ u ∈ U, 2 ≤ (G.neighborSet u).ncard ∧ (G.neighborSet u).ncard ≤ k

theorem isBlockingSet_def (k : ℕ) (G : SimpleGraph V) (U : Set V) :
    IsBlockingSet k G U =
      (IsCutset G U ∧ ∀ u ∈ U, 2 ≤ (G.neighborSet u).ncard ∧ (G.neighborSet u).ncard ≤ k) := by
  rfl

@[simp, grind =]
theorem isBlockingSet_iff {k : ℕ} {G : SimpleGraph V} {U : Set V} :
    IsBlockingSet k G U ↔
      IsCutset G U ∧ ∀ u ∈ U, 2 ≤ (G.neighborSet u).ncard ∧ (G.neighborSet u).ncard ≤ k := Iff.rfl

/-- Degree characterization of `IsBlockingSet` when `G.Adj` is decidable. -/
theorem isBlockingSet_iff_degree [Fintype V] {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} :
    IsBlockingSet k G U ↔ IsCutset G U ∧ ∀ u ∈ U, 2 ≤ G.degree u ∧ G.degree u ≤ k := by
  simp [isBlockingSet_iff]

/-- Graph isomorphisms preserve and reflect `k`-blocking sets. -/
theorem isBlockingSet_image_iff {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {U : Set V} : IsBlockingSet k H (e '' U) ↔ IsBlockingSet k G U := by
  simp only [isBlockingSet_iff, isCutset_image_iff e, Set.forall_mem_image]
  exact and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ by rw [← ncard_neighborSet_eq_of_iso e u]

/-- Graph isomorphisms preserve the existence of a `k`-blocking set. -/
theorem exists_isBlockingSet_iff {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (∃ U, IsBlockingSet k G U) ↔ ∃ U', IsBlockingSet k H U' :=
  ⟨fun ⟨U, hU⟩ ↦ ⟨e '' U, (isBlockingSet_image_iff e).mpr hU⟩,
    fun ⟨U', hU'⟩ ↦ ⟨e.symm '' U', (isBlockingSet_image_iff e.symm).mpr hU'⟩⟩

private lemma two_le_ncard_neighborSet_of_isPath [Finite V] {T : SimpleGraph V} {x y u : V}
    {p : T.Walk x y} (hp : p.IsPath) (hu : u ∈ p.support) (hux : u ≠ x) (huy : u ≠ y) :
    2 ≤ (T.neighborSet u).ncard := by
  classical
  let p₁ : T.Walk x u := p.takeUntil u hu; let p₂ : T.Walk u y := p.dropUntil u hu
  have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
    rw [← Walk.support_append, Walk.take_spec p hu]; exact hp.support_nodup
  obtain ⟨a, hadj₁, ha_mem⟩ : ∃ a, T.Adj u a ∧ a ∈ p₁.support := by
    cases hr : p₁.reverse with
    | nil => exact absurd rfl hux
    | @cons _ a _ hadj q₁ =>
      have hmem : a ∈ p₁.reverse.support := by
        rw [hr, Walk.support_cons]; exact List.mem_cons_of_mem u q₁.start_mem_support
      exact ⟨a, hadj, by rwa [Walk.support_reverse, List.mem_reverse] at hmem⟩
  obtain ⟨b, hadj₂, hb_mem⟩ : ∃ b, T.Adj u b ∧ b ∈ p₂.support.tail := by
    cases p₂ with
    | nil => exact absurd rfl huy
    | @cons _ b _ hadj q₂ =>
      exact ⟨b, hadj, by rw [Walk.support_cons, List.tail_cons]; exact q₂.start_mem_support⟩
  have hab : a ≠ b := (List.nodup_append.mp hnodup).2.2 a ha_mem b hb_mem
  have hsub : ({a, b} : Set V) ⊆ T.neighborSet u := by rintro z (rfl | rfl) <;> assumption
  exact (Set.ncard_pair hab).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- If a finite graph `G` admits a `[2, k]`-spanning tree `T`, then every cutset `L` of `G`
contains a vertex `u ∈ L` with `T`-neighborhood cardinality at least `k + 1`. -/
theorem exists_mem_cutset_ncard_ge_of_isSpanningStemFreeTree [Finite V] {k : ℕ}
    {G T : SimpleGraph V} {L : Set V} (hT : G.IsSpanningStemFreeTree k T) (hL : IsCutset G L) :
    ∃ u ∈ L, k + 1 ≤ (T.neighborSet u).ncard := by
  obtain ⟨hle, htree, hstem⟩ := (isSpanningStemFreeTree_iff.mp hT).imp_right isStemFreeTree_iff.mp
  obtain ⟨x, y, hxL, hyL, hsep⟩ :=
    (isCutset_iff.mp hL).imp fun _ h ↦ h.imp fun _ ↦ isVertexSep_iff.mp
  obtain ⟨u, hu_map, huL⟩ := hsep ((htree.uniquePath x y).map (Hom.ofLE hle))
  have h2 : 2 ≤ (T.neighborSet u).ncard :=
    two_le_ncard_neighborSet_of_isPath (htree.uniquePath_isPath x y) (by simpa using hu_map)
      (fun h ↦ hxL (h ▸ huL)) (fun h ↦ hyL (h ▸ huL))
  have hnot := hstem u; exact ⟨u, huL, by omega⟩

/-- If a finite graph `G` admits a `[2, k]`-spanning tree, then `G` has no `k`-blocking set. -/
theorem not_exists_isBlockingSet_of_isSpanningStemFreeTree [Finite V] {k : ℕ}
    {G T : SimpleGraph V} (hT : G.IsSpanningStemFreeTree k T) : ¬ ∃ U, IsBlockingSet k G U := by
  rintro ⟨U, hU⟩; rw [isBlockingSet_iff] at hU
  obtain ⟨u, huU, hge⟩ := exists_mem_cutset_ncard_ge_of_isSpanningStemFreeTree hT hU.1
  have hle_G : (T.neighborSet u).ncard ≤ (G.neighborSet u).ncard :=
    Set.ncard_le_ncard (neighborSet_mono (isSpanningStemFreeTree_iff.mp hT).1 u) (Set.toFinite _)
  have hub := (hU.2 u huU).2; omega

end CutsetsAndBlockingSets

/-! ### 2. The Exceptional Family `𝒢_{k,n}` and Its Structural Properties -/

section ExceptionalFamily

variable {V W : Type*}

/-- Four subsets `L₁, L₂, L₃, L₄` of a finite graph `G` form a `k`-exceptional partition
(conditions `(L1)`–`(L5)`) if they partition `V` into four nonempty pairwise disjoint sets such
that `L₁ ∪ L₂` and `L₄` are cliques, `L₁` has no edges to `L₃ ∪ L₄`, every `u₂ ∈ L₂` has a
neighbor in `L₃`, no neighbor in `L₄`, and degree at most `k`, and every `u₃ ∈ L₃` has a neighbor
in `L₂`, is adjacent to all of `L₄`, and has degree at least `|V| - |L₁ ∪ L₂| - 1`. -/
def IsExceptionalPartition [Fintype V] (k : ℕ) (G : SimpleGraph V) (L₁ L₂ L₃ L₄ : Set V) : Prop :=
  (L₁.Nonempty ∧ L₂.Nonempty ∧ L₃.Nonempty ∧ L₄.Nonempty ∧ Disjoint L₁ L₂ ∧ Disjoint L₁ L₃ ∧
      Disjoint L₁ L₄ ∧ Disjoint L₂ L₃ ∧ Disjoint L₂ L₄ ∧ Disjoint L₃ L₄ ∧
      L₁ ∪ L₂ ∪ L₃ ∪ L₄ = Set.univ) ∧
    (G.IsClique (L₁ ∪ L₂) ∧ G.IsClique L₄) ∧
    (∀ u₁ ∈ L₁, Disjoint (G.neighborSet u₁) (L₃ ∪ L₄)) ∧
    (∀ u₂ ∈ L₂, (G.neighborSet u₂ ∩ L₃).Nonempty ∧ Disjoint (G.neighborSet u₂) L₄ ∧
      (G.neighborSet u₂).ncard ≤ k) ∧
    (∀ u₃ ∈ L₃, (G.neighborSet u₃ ∩ L₂).Nonempty ∧ L₄ ⊆ G.neighborSet u₃ ∧
      Fintype.card V - (L₁ ∪ L₂).ncard - 1 ≤ (G.neighborSet u₃).ncard)

theorem isExceptionalPartition_def [Fintype V] (k : ℕ) (G : SimpleGraph V) (L₁ L₂ L₃ L₄ : Set V) :
    IsExceptionalPartition k G L₁ L₂ L₃ L₄ =
      ((L₁.Nonempty ∧ L₂.Nonempty ∧ L₃.Nonempty ∧ L₄.Nonempty ∧ Disjoint L₁ L₂ ∧ Disjoint L₁ L₃ ∧
          Disjoint L₁ L₄ ∧ Disjoint L₂ L₃ ∧ Disjoint L₂ L₄ ∧ Disjoint L₃ L₄ ∧
          L₁ ∪ L₂ ∪ L₃ ∪ L₄ = Set.univ) ∧ (G.IsClique (L₁ ∪ L₂) ∧ G.IsClique L₄) ∧
        (∀ u₁ ∈ L₁, Disjoint (G.neighborSet u₁) (L₃ ∪ L₄)) ∧
        (∀ u₂ ∈ L₂, (G.neighborSet u₂ ∩ L₃).Nonempty ∧ Disjoint (G.neighborSet u₂) L₄ ∧
          (G.neighborSet u₂).ncard ≤ k) ∧
        (∀ u₃ ∈ L₃, (G.neighborSet u₃ ∩ L₂).Nonempty ∧ L₄ ⊆ G.neighborSet u₃ ∧
          Fintype.card V - (L₁ ∪ L₂).ncard - 1 ≤ (G.neighborSet u₃).ncard)) := by rfl

@[simp, grind =]
theorem isExceptionalPartition_iff [Fintype V] {k : ℕ} {G : SimpleGraph V} {L₁ L₂ L₃ L₄ : Set V} :
    IsExceptionalPartition k G L₁ L₂ L₃ L₄ ↔
      (L₁.Nonempty ∧ L₂.Nonempty ∧ L₃.Nonempty ∧ L₄.Nonempty ∧ Disjoint L₁ L₂ ∧ Disjoint L₁ L₃ ∧
          Disjoint L₁ L₄ ∧ Disjoint L₂ L₃ ∧ Disjoint L₂ L₄ ∧ Disjoint L₃ L₄ ∧
          L₁ ∪ L₂ ∪ L₃ ∪ L₄ = Set.univ) ∧ (G.IsClique (L₁ ∪ L₂) ∧ G.IsClique L₄) ∧
        (∀ u₁ ∈ L₁, Disjoint (G.neighborSet u₁) (L₃ ∪ L₄)) ∧
        (∀ u₂ ∈ L₂, (G.neighborSet u₂ ∩ L₃).Nonempty ∧ Disjoint (G.neighborSet u₂) L₄ ∧
          (G.neighborSet u₂).ncard ≤ k) ∧
        (∀ u₃ ∈ L₃, (G.neighborSet u₃ ∩ L₂).Nonempty ∧ L₄ ⊆ G.neighborSet u₃ ∧
          Fintype.card V - (L₁ ∪ L₂).ncard - 1 ≤ (G.neighborSet u₃).ncard) := Iff.rfl

/-- Degree characterization of `IsExceptionalPartition` when `G.Adj` is decidable. -/
theorem isExceptionalPartition_iff_degree [Fintype V] {k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {L₁ L₂ L₃ L₄ : Set V} :
    IsExceptionalPartition k G L₁ L₂ L₃ L₄ ↔
      (L₁.Nonempty ∧ L₂.Nonempty ∧ L₃.Nonempty ∧ L₄.Nonempty ∧ Disjoint L₁ L₂ ∧ Disjoint L₁ L₃ ∧
          Disjoint L₁ L₄ ∧ Disjoint L₂ L₃ ∧ Disjoint L₂ L₄ ∧ Disjoint L₃ L₄ ∧
          L₁ ∪ L₂ ∪ L₃ ∪ L₄ = Set.univ) ∧ (G.IsClique (L₁ ∪ L₂) ∧ G.IsClique L₄) ∧
        (∀ u₁ ∈ L₁, Disjoint (G.neighborSet u₁) (L₃ ∪ L₄)) ∧
        (∀ u₂ ∈ L₂, (G.neighborSet u₂ ∩ L₃).Nonempty ∧ Disjoint (G.neighborSet u₂) L₄ ∧
          G.degree u₂ ≤ k) ∧
        (∀ u₃ ∈ L₃, (G.neighborSet u₃ ∩ L₂).Nonempty ∧ L₄ ⊆ G.neighborSet u₃ ∧
          Fintype.card V - (L₁ ∪ L₂).ncard - 1 ≤ G.degree u₃) := by
  simp [isExceptionalPartition_iff]

/-- A finite graph `G` is `k`-exceptional if `V` admits a `k`-exceptional four-part partition
`(L₁, L₂, L₃, L₄)`. -/
def IsExceptionalGraph [Fintype V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ L₁ L₂ L₃ L₄ : Set V, IsExceptionalPartition k G L₁ L₂ L₃ L₄

theorem isExceptionalGraph_def [Fintype V] (k : ℕ) (G : SimpleGraph V) :
    IsExceptionalGraph k G = ∃ L₁ L₂ L₃ L₄ : Set V, IsExceptionalPartition k G L₁ L₂ L₃ L₄ := by rfl

@[simp, grind =]
theorem isExceptionalGraph_iff [Fintype V] {k : ℕ} {G : SimpleGraph V} :
    IsExceptionalGraph k G ↔
      ∃ L₁ L₂ L₃ L₄ : Set V, IsExceptionalPartition k G L₁ L₂ L₃ L₄ := Iff.rfl

/-- The canonical exceptional family `𝒢_{k,n}` of labeled graphs on `Fin n` satisfying
`(L1)`–`(L5)`. -/
def exceptionalFamily (k n : ℕ) : Set (SimpleGraph (Fin n)) := {H | IsExceptionalGraph k H}

theorem exceptionalFamily_def (k n : ℕ) :
    exceptionalFamily k n = {H | IsExceptionalGraph k H} := by rfl

@[simp, grind =]
theorem mem_exceptionalFamily_iff {k n : ℕ} {H : SimpleGraph (Fin n)} :
    H ∈ exceptionalFamily k n ↔ IsExceptionalGraph k H := Iff.rfl

private lemma isClique_image_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : H.IsClique (e '' S) ↔ G.IsClique S := by
  simp only [isClique_iff, Set.Pairwise, Set.forall_mem_image]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by rw [e.injective.ne_iff, e.map_adj_iff]

/-- Graph isomorphisms preserve and reflect `k`-exceptional partitions. -/
theorem isExceptionalPartition_image_iff [Fintype V] [Fintype W] {k : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {L₁ L₂ L₃ L₄ : Set V} :
    IsExceptionalPartition k H (e '' L₁) (e '' L₂) (e '' L₃) (e '' L₄) ↔
      IsExceptionalPartition k G L₁ L₂ L₃ L₄ := by
  have hinj := e.injective
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.symm.toEquiv
  have huniv : (e '' (L₁ ∪ L₂ ∪ L₃ ∪ L₄) = Set.univ) ↔ L₁ ∪ L₂ ∪ L₃ ∪ L₄ = Set.univ := by
    rw [← Set.image_univ_of_surjective e.surjective, Set.image_eq_image hinj]
  simp only [isExceptionalPartition_iff, Set.image_nonempty, Set.disjoint_image_iff hinj,
    ← Set.image_union, huniv, isClique_image_iff_of_iso e, Set.forall_mem_image, hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · exact forall₂_congr fun u₁ _ ↦ by rw [neighborSet_image_of_iso e, Set.disjoint_image_iff hinj]
  · refine forall₂_congr fun u₂ _ ↦ ?_
    rw [neighborSet_image_of_iso e, ← Set.image_inter hinj, Set.image_nonempty,
      Set.disjoint_image_iff hinj, Set.ncard_image_of_injective _ hinj]
  · refine forall₂_congr fun u₃ _ ↦ ?_
    rw [neighborSet_image_of_iso e, ← Set.image_inter hinj, Set.image_nonempty,
      Set.image_subset_image_iff hinj, Set.ncard_image_of_injective _ hinj,
      Set.ncard_image_of_injective _ hinj]

/-- Graph isomorphisms preserve and reflect `IsExceptionalGraph`. -/
theorem isExceptionalGraph_iff_of_iso [Fintype V] [Fintype W] {k : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : IsExceptionalGraph k G ↔ IsExceptionalGraph k H := by
  simp only [isExceptionalGraph_iff]
  exact ⟨fun ⟨L₁, L₂, L₃, L₄, h⟩ ↦
      ⟨e '' L₁, e '' L₂, e '' L₃, e '' L₄, (isExceptionalPartition_image_iff e).mpr h⟩,
    fun ⟨M₁, M₂, M₃, M₄, h⟩ ↦ ⟨e.symm '' M₁, e.symm '' M₂, e.symm '' M₃, e.symm '' M₄,
      (isExceptionalPartition_image_iff e.symm).mpr h⟩⟩

/-- A finite graph `G` is `k`-exceptional if and only if `G` is isomorphic to a member of
`exceptionalFamily k (Fintype.card V)`. -/
theorem isExceptionalGraph_iff_exists_iso_exceptionalFamily [Fintype V] {k : ℕ}
    {G : SimpleGraph V} :
    IsExceptionalGraph k G ↔ ∃ H ∈ exceptionalFamily k (Fintype.card V), Nonempty (G ≃g H) := by
  refine ⟨fun hG ↦ ?_, fun ⟨H, hH, ⟨e⟩⟩ ↦ (isExceptionalGraph_iff_of_iso e).mpr hH⟩
  let e : G ≃g G.map (Fintype.equivFin V).toEmbedding := Iso.map (Fintype.equivFin V) G
  exact ⟨_, (isExceptionalGraph_iff_of_iso e).mp hG, ⟨e⟩⟩

section ExceptionalProperties

variable [Fintype V] {k : ℕ} {G : SimpleGraph V} {L₁ L₂ L₃ L₄ : Set V}

private lemma compl_union_fst_snd_of_isExceptionalPartition
    (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) : (L₁ ∪ L₂)ᶜ = L₃ ∪ L₄ := by
  obtain ⟨⟨_, _, _, _, _, hd13, hd14, hd23, hd24, _, huniv⟩, _⟩ := isExceptionalPartition_iff.mp h
  have hd : Disjoint (L₁ ∪ L₂) (L₃ ∪ L₄) :=
    (hd13.union_right hd14).union_left (hd23.union_right hd24)
  have hu : (L₁ ∪ L₂) ∪ (L₃ ∪ L₄) = Set.univ := by rw [← huniv]; simp [Set.union_assoc]
  ext x; exact ⟨fun hx ↦ ((hu ▸ Set.mem_univ x : x ∈ (L₁ ∪ L₂) ∪ (L₃ ∪ L₄))).resolve_left hx,
    fun hx hx12 ↦ hd.le_bot ⟨hx12, hx⟩⟩

private lemma two_le_ncard_fst_union_snd_of_isExceptionalPartition
    (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) : 2 ≤ (L₁ ∪ L₂).ncard := by
  obtain ⟨⟨h1, h2, _, _, hd12, _⟩, _⟩ := isExceptionalPartition_iff.mp h
  rw [Set.ncard_union_eq hd12]
  have c1 := (Set.ncard_pos).mpr h1; have c2 := (Set.ncard_pos).mpr h2; omega

private lemma neighborSet_of_mem_fst_of_isExceptionalPartition
    (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) {u₁ : V} (hu₁ : u₁ ∈ L₁) :
    G.neighborSet u₁ = (L₁ ∪ L₂) \ {u₁} := by
  obtain ⟨_, ⟨hcl12, _⟩, hL3, _⟩ := isExceptionalPartition_iff.mp h
  ext v; simp only [mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun hadj ↦ ⟨by_contra fun hv12 ↦ (hL3 u₁ hu₁).le_bot
    ⟨hadj, compl_union_fst_snd_of_isExceptionalPartition h ▸ hv12⟩, hadj.ne'⟩,
    fun ⟨hv12, hne⟩ ↦ hcl12 (Or.inl hu₁) hv12 (Ne.symm hne)⟩

private lemma ncard_neighborSet_of_mem_fst_of_isExceptionalPartition
    (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) {u₁ : V} (hu₁ : u₁ ∈ L₁) :
    (G.neighborSet u₁).ncard = (L₁ ∪ L₂).ncard - 1 := by
  rw [neighborSet_of_mem_fst_of_isExceptionalPartition h hu₁,
    Set.ncard_sdiff_singleton_of_mem (Or.inl hu₁)]

private lemma ncard_fst_union_snd_le_of_mem_snd_of_isExceptionalPartition
    (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) {u₂ : V} (hu₂ : u₂ ∈ L₂) :
    (L₁ ∪ L₂).ncard ≤ (G.neighborSet u₂).ncard := by
  obtain ⟨⟨_, _, _, _, _, hd13, _, hd23, _⟩, ⟨hcl12, _⟩, _, hL4, _⟩ :=
    isExceptionalPartition_iff.mp h
  obtain ⟨v₃, hv₃_nb, hv₃_L3⟩ := (hL4 u₂ hu₂).1
  have hsub : insert v₃ ((L₁ ∪ L₂) \ {u₂}) ⊆ G.neighborSet u₂ := fun x hx ↦
    (Set.mem_insert_iff.mp hx).elim (· ▸ hv₃_nb) fun ⟨hx12, hxne⟩ ↦
      hcl12 (Or.inr hu₂) hx12 (Ne.symm (Set.mem_singleton_iff.not.mp hxne))
  have hnotMem : v₃ ∉ (L₁ ∪ L₂) \ {u₂} := fun ⟨hv12, _⟩ ↦
    (hd13.union_left hd23).le_bot ⟨hv12, hv₃_L3⟩
  have hpos := two_le_ncard_fst_union_snd_of_isExceptionalPartition h
  have hcard : (insert v₃ ((L₁ ∪ L₂) \ {u₂})).ncard = (L₁ ∪ L₂).ncard := by
    rw [Set.ncard_insert_of_notMem hnotMem, Set.ncard_sdiff_singleton_of_mem (Or.inr hu₂)]; omega
  exact hcard ▸ Set.ncard_le_ncard hsub

private lemma neighborSet_of_mem_fourth_of_isExceptionalPartition
    (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) {u₄ : V} (hu₄ : u₄ ∈ L₄) :
    G.neighborSet u₄ = (L₃ ∪ L₄) \ {u₄} := by
  obtain ⟨_, ⟨_, hcl4⟩, hL3, hL4, hL5⟩ := isExceptionalPartition_iff.mp h
  ext v; simp only [mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun hadj ↦ ⟨by_contra fun hv34 ↦ ?_, hadj.ne'⟩, fun ⟨hv34, hne⟩ ↦ ?_⟩
  · have hv12 : v ∈ L₁ ∪ L₂ := by
      by_contra hv12; exact hv34 (compl_union_fst_snd_of_isExceptionalPartition h ▸ hv12)
    exact hv12.elim (fun hv1 ↦ (hL3 v hv1).le_bot ⟨hadj.symm, Or.inr hu₄⟩)
      (fun hv2 ↦ (hL4 v hv2).2.1.le_bot ⟨hadj.symm, hu₄⟩)
  · exact hv34.elim (fun hv3 ↦ ((hL5 v hv3).2.1 hu₄).symm) (fun hv4 ↦ hcl4 hu₄ hv4 (Ne.symm hne))

private lemma ncard_neighborSet_of_mem_fourth_of_isExceptionalPartition
    (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) {u₄ : V} (hu₄ : u₄ ∈ L₄) :
    (G.neighborSet u₄).ncard = Fintype.card V - (L₁ ∪ L₂).ncard - 1 := by
  rw [neighborSet_of_mem_fourth_of_isExceptionalPartition h hu₄,
    Set.ncard_sdiff_singleton_of_mem (Or.inr hu₄),
    ← compl_union_fst_snd_of_isExceptionalPartition h, Set.ncard_compl, Nat.card_eq_fintype_card]

private lemma mem_snd_of_walk_from_fst (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) :
    ∀ {x y : V} (p : G.Walk x y), x ∈ L₁ → y ∉ L₁ → ∃ w ∈ p.support, w ∈ L₂
  | _, _, .nil, hx, hy => absurd hx hy
  | x, _, .cons (v := z) hadj q, hx, hy => by
    have hz_nb : z ∈ G.neighborSet x := hadj
    rw [neighborSet_of_mem_fst_of_isExceptionalPartition h hx] at hz_nb
    rcases hz_nb.1 with hz1 | hz2
    · obtain ⟨w, hw, hw2⟩ := mem_snd_of_walk_from_fst h q hz1 hy
      exact ⟨w, List.mem_cons_of_mem x hw, hw2⟩
    · exact ⟨z, List.mem_cons_of_mem x q.start_mem_support, hz2⟩

/-- In any `k`-exceptional partition `(L₁, L₂, L₃, L₄)` of `G`, `L₂` is a `k`-blocking set. -/
theorem isBlockingSet_snd_of_isExceptionalPartition
    (h : IsExceptionalPartition k G L₁ L₂ L₃ L₄) : IsBlockingSet k G L₂ := by
  obtain ⟨⟨⟨u₁, hu₁⟩, _, ⟨u₃, hu₃⟩, _, hd12, hd13, _, hd23, _⟩, _, _, hL4, _⟩ :=
    isExceptionalPartition_iff.mp h
  refine isBlockingSet_iff.mpr ⟨isCutset_iff.mpr ⟨u₁, u₃, isVertexSep_iff.mpr ?_⟩, fun u₂ hu₂ ↦ ?_⟩
  · exact ⟨fun h2 ↦ hd12.le_bot ⟨hu₁, h2⟩, fun h2 ↦ hd23.le_bot ⟨h2, hu₃⟩,
      fun p ↦ mem_snd_of_walk_from_fst h p hu₁ (fun h1 ↦ hd13.le_bot ⟨h1, hu₃⟩)⟩
  · exact ⟨le_trans (two_le_ncard_fst_union_snd_of_isExceptionalPartition h)
      (ncard_fst_union_snd_le_of_mem_snd_of_isExceptionalPartition h hu₂), (hL4 u₂ hu₂).2.2⟩

/-- Every `k`-exceptional graph possesses a `k`-blocking set. -/
theorem exists_isBlockingSet_of_isExceptionalGraph (h : IsExceptionalGraph k G) :
    ∃ U, IsBlockingSet k G U :=
  let ⟨_, L₂, _, _, hp⟩ := isExceptionalGraph_iff.mp h
  ⟨L₂, isBlockingSet_snd_of_isExceptionalPartition hp⟩

/-- No `k`-exceptional graph admits a `[2, k]`-spanning tree. -/
theorem not_exists_isSpanningStemFreeTree_of_isExceptionalGraph (h : IsExceptionalGraph k G) :
    ¬ ∃ T, G.IsSpanningStemFreeTree k T := fun ⟨_, hT⟩ ↦
  not_exists_isBlockingSet_of_isSpanningStemFreeTree hT
    (exists_isBlockingSet_of_isExceptionalGraph h)

/-- Every `k`-exceptional graph is connected. -/
theorem connected_of_isExceptionalGraph (h : IsExceptionalGraph k G) : G.Connected := by
  classical
  obtain ⟨L₁, L₂, L₃, L₄, hp⟩ := isExceptionalGraph_iff.mp h
  obtain ⟨⟨_, ⟨v₂, hv₂⟩, _, _, _, _, _, _, _, _, huniv⟩, ⟨hcl12, _⟩, _, hL4, hL5⟩ :=
    isExceptionalPartition_iff.mp hp
  obtain ⟨v₃, hv₃_adj, hv₃_L3⟩ := (hL4 v₂ hv₂).1; have : Nonempty V := ⟨v₂⟩
  have hreach : ∀ x : V, G.Reachable x v₂ := fun x ↦ by
    rcases (huniv ▸ Set.mem_univ x : x ∈ L₁ ∪ L₂ ∪ L₃ ∪ L₄) with ((hx12 | hx3) | hx4)
    · exact if hxv : x = v₂ then hxv ▸ Reachable.rfl else (hcl12 hx12 (Or.inr hv₂) hxv).reachable
    · obtain ⟨u₂, hu₂_adj, hu₂_L2⟩ := (hL5 x hx3).1
      exact hu₂_adj.reachable.trans (if huv : u₂ = v₂ then huv ▸ Reachable.rfl
        else (hcl12 (Or.inr hu₂_L2) (Or.inr hv₂) huv).reachable)
    · exact ((hL5 v₃ hv₃_L3).2.1 hx4).symm.reachable.trans hv₃_adj.symm.reachable
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

/-- For `2 ≤ k` and `2k + 1 ≤ Fintype.card V`, every `k`-exceptional graph `G` satisfies
`σ₂(G) = Fintype.card V - 2`. -/
theorem sigmaTwo_eq_of_isExceptionalGraph (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ Fintype.card V)
    (h : IsExceptionalGraph k G) : G.sigmaTwo = ((Fintype.card V - 2 : ℝ) : WithTop ℝ) := by
  obtain ⟨L₁, L₂, L₃, L₄, hp⟩ := isExceptionalGraph_iff.mp h
  have hp_iff := isExceptionalPartition_iff.mp hp
  let n := Fintype.card V; let m := (L₁ ∪ L₂).ncard
  have hm2 : 2 ≤ m := two_le_ncard_fst_union_snd_of_isExceptionalPartition hp
  have hmk : m ≤ k := by
    obtain ⟨u₂, hu₂⟩ := hp_iff.1.2.1
    exact le_trans (ncard_fst_union_snd_le_of_mem_snd_of_isExceptionalPartition hp hu₂)
      (hp_iff.2.2.2.1 u₂ hu₂).2.2
  have hn2 : 2 ≤ n := by omega
  have h34_lb : ∀ y ∈ L₃ ∪ L₄, n - m - 1 ≤ (G.neighborSet y).ncard := fun y hy ↦
    hy.elim (fun hy3 ↦ (hp_iff.2.2.2.2 y hy3).2.2)
      (fun hy4 ↦ (ncard_neighborSet_of_mem_fourth_of_isExceptionalPartition hp hy4).ge)
  have hall_lb : ∀ z : V, m - 1 ≤ (G.neighborSet z).ncard := fun z ↦ by
    by_cases hz : z ∈ L₁ ∪ L₂
    · rcases hz with hz1 | hz2
      · rw [ncard_neighborSet_of_mem_fst_of_isExceptionalPartition hp hz1]
      · have := ncard_fst_union_snd_le_of_mem_snd_of_isExceptionalPartition hp hz2; omega
    · have := h34_lb z (compl_union_fst_snd_of_isExceptionalPartition hp ▸ hz); omega
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn2]; norm_num
  rw [sigmaTwo_eq_coe_iff_ncard]; refine ⟨?_, fun u v hne hnadj ↦ ?_⟩
  · obtain ⟨u₁, hu₁⟩ := hp_iff.1.1; obtain ⟨u₄, hu₄⟩ := hp_iff.1.2.2.2.1
    refine ⟨u₁, u₄, fun heq ↦ hp_iff.1.2.2.2.2.2.2.1.le_bot ⟨hu₁, heq ▸ hu₄⟩,
      fun hadj ↦ (hp_iff.2.2.1 u₁ hu₁).le_bot ⟨hadj, Or.inr hu₄⟩, ?_⟩
    have hsum : (G.neighborSet u₁).ncard + (G.neighborSet u₄).ncard = n - 2 := by
      rw [ncard_neighborSet_of_mem_fst_of_isExceptionalPartition hp hu₁,
        ncard_neighborSet_of_mem_fourth_of_isExceptionalPartition hp hu₄]; omega
    rw [← Nat.cast_add, hsum, hcast]
  · have hor : u ∈ L₃ ∪ L₄ ∨ v ∈ L₃ ∪ L₄ := by
      by_contra! hnot
      have hu12 : u ∈ L₁ ∪ L₂ := by
        by_contra hu; exact hnot.1 (compl_union_fst_snd_of_isExceptionalPartition hp ▸ hu)
      have hv12 : v ∈ L₁ ∪ L₂ := by
        by_contra hv; exact hnot.2 (compl_union_fst_snd_of_isExceptionalPartition hp ▸ hv)
      exact hnadj (hp_iff.2.1.1 hu12 hv12 hne)
    have hsum : n - 2 ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
      rcases hor with hu34 | hv34
      · have := h34_lb u hu34; have := hall_lb v; omega
      · have := hall_lb u; have := h34_lb v hv34; omega
    rw [← hcast, ← Nat.cast_add]; exact Nat.cast_le.mpr hsum

end ExceptionalProperties

/-- Every graph `G ∈ exceptionalFamily k n` with `2 ≤ k` and `2k + 1 ≤ n` is connected and
satisfies `σ₂(G) = n - 2`. -/
theorem connected_and_sigmaTwo_eq_of_mem_exceptionalFamily {k n : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hG : G ∈ exceptionalFamily k n) :
    G.Connected ∧ G.sigmaTwo = ((n - 2 : ℝ) : WithTop ℝ) := by
  rw [mem_exceptionalFamily_iff] at hG; refine ⟨connected_of_isExceptionalGraph hG, ?_⟩
  have hsig := sigmaTwo_eq_of_isExceptionalGraph hk (by simpa [Fintype.card_fin] using hn) hG
  rwa [Fintype.card_fin] at hsig

/-- Canonical witness on `Fin n` for `exceptionalFamily k n`, obtained from cliques on `{0..k-1}`
and `{k..n-1}` joined by the single bridge edge between `k - 1` and `k`. -/
def canonicalExceptionalGraph (k n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧ ((i.val < k ∧ j.val < k) ∨ (i.val + 1 = k ∧ j.val = k) ∨
      (i.val = k ∧ j.val + 1 = k) ∨ (k ≤ i.val ∧ k ≤ j.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨h2, h1⟩, Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)), Or.inr (Or.inl ⟨h2, h1⟩),
      Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem canonicalExceptionalGraph_def (k n : ℕ) :
    canonicalExceptionalGraph k n =
      { Adj := fun i j ↦ i ≠ j ∧ ((i.val < k ∧ j.val < k) ∨ (i.val + 1 = k ∧ j.val = k) ∨
          (i.val = k ∧ j.val + 1 = k) ∨ (k ≤ i.val ∧ k ≤ j.val))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          exacts [Or.inl ⟨h2, h1⟩, Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)), Or.inr (Or.inl ⟨h2, h1⟩),
            Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem canonicalExceptionalGraph_adj {k n : ℕ} {i j : Fin n} :
    (canonicalExceptionalGraph k n).Adj i j ↔
      i ≠ j ∧ ((i.val < k ∧ j.val < k) ∨ (i.val + 1 = k ∧ j.val = k) ∨
        (i.val = k ∧ j.val + 1 = k) ∨ (k ≤ i.val ∧ k ≤ j.val)) := Iff.rfl

private lemma ncard_fin_val_lt {m n : ℕ} (hmn : m ≤ n) :
    ({i : Fin n | i.val < m} : Set (Fin n)).ncard = m := by
  have hrange : Set.range (Fin.castLE hmn) = {i : Fin n | i.val < m} := by
    ext i; simp only [Set.mem_range, Set.mem_ofPred]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩⟩
  rw [← hrange, Set.ncard_range_of_injective (Fin.castLE_injective hmn), Nat.card_fin]

/-- For all `2 ≤ k` and `2k + 1 ≤ n`, `canonicalExceptionalGraph k n` belongs to
`exceptionalFamily k n`. -/
theorem canonicalExceptionalGraph_mem_exceptionalFamily {k n : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k + 1 ≤ n) : canonicalExceptionalGraph k n ∈ exceptionalFamily k n := by
  rw [mem_exceptionalFamily_iff, isExceptionalGraph_iff]
  let L₁ : Set (Fin n) := {i | i.val + 1 < k}; let L₂ : Set (Fin n) := {i | i.val + 1 = k}
  let L₃ : Set (Fin n) := {i | i.val = k}; let L₄ : Set (Fin n) := {i | k + 1 ≤ i.val}
  have h12 : L₁ ∪ L₂ = {i : Fin n | i.val < k} := by
    ext i; simp only [L₁, L₂, Set.mem_union, Set.mem_ofPred]; omega
  have hnc12 : (L₁ ∪ L₂).ncard = k := by rw [h12]; exact ncard_fin_val_lt (by omega)
  refine ⟨L₁, L₂, L₃, L₄, isExceptionalPartition_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨⟨⟨0, by omega⟩, by simp [L₁]; omega⟩, ⟨⟨k - 1, by omega⟩, by simp [L₂]; omega⟩,
      ⟨⟨k, by omega⟩, by simp [L₃]⟩, ⟨⟨k + 1, by omega⟩, by simp [L₄]⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try exact Set.disjoint_left.mpr fun i ha hb ↦ (by
        simp only [L₁, L₂, L₃, L₄, Set.mem_ofPred] at ha hb; omega)
    ext i; simp only [L₁, L₂, L₃, L₄, Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true]; omega
  · refine ⟨fun i hi j hj hne ↦ ?_, fun i hi j hj hne ↦ ?_⟩
    · rw [h12] at hi hj; exact canonicalExceptionalGraph_adj.mpr ⟨hne, Or.inl ⟨hi, hj⟩⟩
    · simp only [L₄, Set.mem_ofPred] at hi hj
      exact canonicalExceptionalGraph_adj.mpr ⟨hne, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
  · intro u₁ hu₁; refine Set.disjoint_left.mpr fun j hj h34 ↦ ?_
    simp only [L₁, L₃, L₄, Set.mem_union, Set.mem_ofPred, mem_neighborSet,
      canonicalExceptionalGraph_adj] at hu₁ hj h34; omega
  · intro u₂ hu₂; simp only [L₂, Set.mem_ofPred] at hu₂
    refine ⟨⟨⟨k, by omega⟩, canonicalExceptionalGraph_adj.mpr
      ⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inr (Or.inl ⟨hu₂, rfl⟩)⟩, by simp [L₃]⟩,
      Set.disjoint_left.mpr fun j hj h4 ↦ ?_, ?_⟩
    · simp only [L₄, Set.mem_ofPred, mem_neighborSet, canonicalExceptionalGraph_adj] at hj h4; omega
    · have hsub : (canonicalExceptionalGraph k n).neighborSet u₂ ⊆
          {j : Fin n | j.val < k + 1} \ {u₂} := fun j hj ↦ by
        simp only [mem_neighborSet, canonicalExceptionalGraph_adj] at hj
        exact ⟨by simp; omega, hj.1.symm⟩
      have hcard : ({j : Fin n | j.val < k + 1} \ {u₂} : Set (Fin n)).ncard = k := by
        rw [Set.ncard_sdiff_singleton_of_mem (by simp; omega), ncard_fin_val_lt (by omega)]; omega
      exact le_trans (Set.ncard_le_ncard hsub) hcard.le
  · intro u₃ hu₃; simp only [L₃, Set.mem_ofPred] at hu₃
    have hL4_sub : L₄ ⊆ (canonicalExceptionalGraph k n).neighborSet u₃ := fun j hj ↦ by
      simp only [L₄, Set.mem_ofPred] at hj; rw [mem_neighborSet, canonicalExceptionalGraph_adj]
      exact ⟨Fin.ne_of_val_ne (by omega), Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
    refine ⟨⟨⟨k - 1, by omega⟩, canonicalExceptionalGraph_adj.mpr
      ⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inr (Or.inr (Or.inl ⟨hu₃, by dsimp; omega⟩))⟩,
      by simp [L₂]; omega⟩, hL4_sub, ?_⟩
    have hnc4 : L₄.ncard = n - (k + 1) := by
      rw [show L₄ = {j : Fin n | j.val < k + 1}ᶜ by ext j; simp [L₄], Set.ncard_compl,
        Nat.card_fin, ncard_fin_val_lt (by omega)]
    rw [Fintype.card_fin, hnc12]; have hle := Set.ncard_le_ncard hL4_sub; omega

/-- For all `2 ≤ k` and `2k + 1 ≤ n`, `exceptionalFamily k n` is nonempty. -/
theorem exceptionalFamily_nonempty {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (exceptionalFamily k n).Nonempty :=
  ⟨canonicalExceptionalGraph k n, canonicalExceptionalGraph_mem_exceptionalFamily hk hn⟩

end ExceptionalFamily

/-! ### 3. `(k, U)`-Good Trees and Spanning `(k, U)`-Good Trees -/

section GoodTrees

variable {V W : Type*}

/-- A graph `T` on `V` is a `(k, U)`-good tree if `T` is a tree, every vertex outside `U` has
neighborhood cardinality `1` or at least `k + 1`, and every vertex in `U` has neighborhood
cardinality at least `k`. -/
def IsGoodTree (k : ℕ) (U : Set V) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ (∀ v, v ∉ U → (T.neighborSet v).ncard = 1 ∨ k + 1 ≤ (T.neighborSet v).ncard) ∧
    (∀ u ∈ U, k ≤ (T.neighborSet u).ncard)

theorem isGoodTree_def (k : ℕ) (U : Set V) (T : SimpleGraph V) :
    IsGoodTree k U T = (T.IsTree ∧
      (∀ v, v ∉ U → (T.neighborSet v).ncard = 1 ∨ k + 1 ≤ (T.neighborSet v).ncard) ∧
      (∀ u ∈ U, k ≤ (T.neighborSet u).ncard)) := by rfl

@[simp, grind =]
theorem isGoodTree_iff {k : ℕ} {U : Set V} {T : SimpleGraph V} :
    IsGoodTree k U T ↔ T.IsTree ∧
      (∀ v, v ∉ U → (T.neighborSet v).ncard = 1 ∨ k + 1 ≤ (T.neighborSet v).ncard) ∧
      (∀ u ∈ U, k ≤ (T.neighborSet u).ncard) := Iff.rfl

/-- Degree characterization of `IsGoodTree` on a finite vertex type when `T.Adj` is decidable. -/
theorem isGoodTree_iff_degree [Fintype V] {k : ℕ} {U : Set V} {T : SimpleGraph V}
    [DecidableRel T.Adj] : IsGoodTree k U T ↔ T.IsTree ∧
      (∀ v, v ∉ U → T.degree v = 1 ∨ k + 1 ≤ T.degree v) ∧ (∀ u ∈ U, k ≤ T.degree u) := by
  simp [isGoodTree_iff]

/-- A subgraph `T` of `G` is a spanning `(k, U)`-good tree of `G` if `T ≤ G` and `T` is a
`(k, U)`-good tree. -/
def IsSpanningGoodTree (k : ℕ) (U : Set V) (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ IsGoodTree k U T

theorem isSpanningGoodTree_def (k : ℕ) (U : Set V) (G T : SimpleGraph V) :
    IsSpanningGoodTree k U G T = (T ≤ G ∧ IsGoodTree k U T) := by rfl

@[simp, grind =]
theorem isSpanningGoodTree_iff {k : ℕ} {U : Set V} {G T : SimpleGraph V} :
    IsSpanningGoodTree k U G T ↔ T ≤ G ∧ IsGoodTree k U T := Iff.rfl

/-- Degree characterization of `IsSpanningGoodTree` when `T.Adj` is decidable. -/
theorem isSpanningGoodTree_iff_degree [Fintype V] {k : ℕ} {U : Set V} {G T : SimpleGraph V}
    [DecidableRel T.Adj] : IsSpanningGoodTree k U G T ↔ T ≤ G ∧ T.IsTree ∧
      (∀ v, v ∉ U → T.degree v = 1 ∨ k + 1 ≤ T.degree v) ∧ (∀ u ∈ U, k ≤ T.degree u) := by
  simp [isSpanningGoodTree_iff]

/-- Monotonicity of `IsSpanningGoodTree` in the ambient graph `G`. -/
theorem IsSpanningGoodTree.mono {k : ℕ} {U : Set V} {G H T : SimpleGraph V} (hle : G ≤ H)
    (hT : IsSpanningGoodTree k U G T) : IsSpanningGoodTree k U H T := ⟨hT.1.trans hle, hT.2⟩

/-- Graph isomorphisms preserve and reflect `(k, U)`-good trees along set images. -/
theorem isGoodTree_iff_of_iso {k : ℕ} {U : Set V} {T : SimpleGraph V} {T' : SimpleGraph W}
    (e : T ≃g T') : IsGoodTree k U T ↔ IsGoodTree k (e '' U) T' := by
  simp only [isGoodTree_iff]
  refine ⟨fun ⟨ht, hout, hin⟩ ↦ ⟨e.isTree_iff.mp ht, fun w hw ↦ ?_, fun w hw ↦ ?_⟩,
    fun ⟨ht, hout, hin⟩ ↦ ⟨e.isTree_iff.mpr ht, fun v hv ↦ ?_, fun u hu ↦ ?_⟩⟩
  · rw [ncard_neighborSet_eq_of_iso e.symm w]
    exact hout (e.symm w) fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩
  · obtain ⟨u, hu, rfl⟩ := hw; rw [← ncard_neighborSet_eq_of_iso e u]; exact hin u hu
  · rw [ncard_neighborSet_eq_of_iso e v]; exact hout (e v) (by rwa [e.injective.mem_set_image])
  · rw [ncard_neighborSet_eq_of_iso e u]; exact hin (e u) ⟨u, hu, rfl⟩

/-- Graph isomorphisms preserve the existence of a spanning `(k, U)`-good tree along set images. -/
theorem exists_isSpanningGoodTree_iff_of_iso {k : ℕ} {U : Set V} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') :
    (∃ T, IsSpanningGoodTree k U G T) ↔ ∃ T', IsSpanningGoodTree k (e '' U) G' T' := by
  refine ⟨fun ⟨T, hle, hT⟩ ↦ ?_, fun ⟨T', hle', hT'⟩ ↦ ?_⟩
  · let T' : SimpleGraph W := T.map e.toEquiv.toEmbedding; let eT : T ≃g T' := Iso.map e.toEquiv T
    have hcoe : (eT : V → W) = e := rfl
    exact ⟨T', fun _ _ ⟨_, _, _, huv, hx, hy⟩ ↦ hx ▸ hy ▸ e.map_rel_iff.mpr (hle huv),
      hcoe ▸ (isGoodTree_iff_of_iso eT).mp hT⟩
  · let T : SimpleGraph V := T'.map e.symm.toEquiv.toEmbedding
    let eT : T' ≃g T := Iso.map e.symm.toEquiv T'; have hcoe : (eT : W → V) = e.symm := rfl
    have himg : e.symm '' (e '' U) = U := Set.image_image e.symm e U ▸ by simp
    exact ⟨T, fun _ _ ⟨_, _, _, huv, hx, hy⟩ ↦ hx ▸ hy ▸ e.symm.map_rel_iff.mpr (hle' huv),
      himg ▸ hcoe ▸ (isGoodTree_iff_of_iso eT).mp hT'⟩

/-- Every `(k, ∅)`-good tree is a `[2, k]`-stem-free tree. -/
theorem isStemFreeTree_of_isGoodTree_empty {k : ℕ} {T : SimpleGraph V} (hT : IsGoodTree k ∅ T) :
    T.IsStemFreeTree k := by
  obtain ⟨htree, hout, _⟩ := isGoodTree_iff.mp hT
  refine isStemFreeTree_iff.mpr ⟨htree, fun v ↦ ?_⟩; have := hout v (Set.notMem_empty v); omega

/-- On a finite vertex set of size `≥ 2`, `(k, ∅)`-good trees coincide with `[2, k]`-stem-free
trees. -/
theorem isGoodTree_empty_iff_isStemFreeTree [Fintype V] {k : ℕ} {T : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) : IsGoodTree k ∅ T ↔ T.IsStemFreeTree k := by
  classical
  rw [isGoodTree_iff_degree, isStemFreeTree_iff_degree_eq_one_or_le hcard]; simp

/-- On a finite vertex set of size `≥ 2`, spanning `(k, ∅)`-good trees are `[2, k]`-STs. -/
theorem isSpanningGoodTree_empty_iff_isSpanningStemFreeTree [Fintype V] {k : ℕ}
    {G T : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) :
    IsSpanningGoodTree k ∅ G T ↔ G.IsSpanningStemFreeTree k T := by
  rw [isSpanningGoodTree_iff, isSpanningStemFreeTree_iff, isGoodTree_empty_iff_isStemFreeTree hcard]

/-- On a finite vertex set of size `≥ 2`, any `[2, k]`-stem-free tree where vertices of `U` have
neighborhood cardinality `≥ k` is `(k, U)`-good. -/
theorem isGoodTree_of_isStemFreeTree [Fintype V] {k : ℕ} {U : Set V} {T : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hT : T.IsStemFreeTree k)
    (hU : ∀ u ∈ U, k ≤ (T.neighborSet u).ncard) : IsGoodTree k U T := by
  classical
  obtain ⟨ht, hd⟩ := (isStemFreeTree_iff_degree_eq_one_or_le hcard).mp hT
  exact isGoodTree_iff_degree.mpr ⟨ht, fun v _ ↦ hd v, fun u hu ↦ by simpa using hU u hu⟩

/-- On a finite vertex set of size `≥ k + 1`, `starGraph c` is a `(k, {c})`-good tree. -/
theorem isGoodTree_starGraph_singleton [Fintype V] {k : ℕ} (c : V)
    (hcard : k + 1 ≤ Fintype.card V) : IsGoodTree k {c} (starGraph c) := by
  classical
  rw [isGoodTree_iff_degree]
  refine ⟨isTree_starGraph c, fun v hv ↦ Or.inl (degree_starGraph_of_ne_center
    (Set.mem_singleton_iff.not.mp hv)), fun u hu ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hu, degree_starGraph_center]; omega

end GoodTrees

end Papers.arxiv_2303_03762
