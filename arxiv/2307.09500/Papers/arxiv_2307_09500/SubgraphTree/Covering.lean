module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2307_09500.HubbardModel

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum

/-!
# Subgraph Tree Structure, Site Count, and Unique `N`-Mer Covering

This module formalizes the geometric and combinatorial setup of Section III
(, lines 240–255 and Fig. 2(c)) of Kim and Katsura
(`arXiv:2307.09500v1`):

1. **Block-incidence graph and single-hole block hops**: defines `incidenceGraph` on
   `Fin numSubgraphs ⊕ V`, `BlockHopStep` on bijections `Fin (N + 1) ≃ B`, and the
   `SubgraphTree G N` structure of `(N + 1)`-site connected subgraphs.
2. **Site count and unique `N`-mer covering**: proves `SubgraphTree.card_verts`
   (`Fintype.card V = N * T.numSubgraphs + 1`), constructs the unique root site `T.rootSite h s`
   and `N`-mer `T.nMer h s = (T.block s).erase (T.rootSite h s)` for each hole site `h : V`,
   and proves unique covering (`SubgraphTree.existsUnique_nMer`) and pairwise disjointness
   (`SubgraphTree.disjoint_nMer`).
3. **`N`-mer invariance under single-hole hops**: proves that hopping the hole along an edge
   `G.Adj u v` leaves `T.nMer · s` unchanged outside the unique block containing `{u, v}` and
   exchanges `v` with `u` inside that block.

## Main declarations

* `incidenceGraph`, `BlockHopStep`, `SubgraphTree`: subgraph tree structure on `G : SimpleGraph V`.
* `SubgraphTree.card_verts`, `SubgraphTree.exists_mem_block`: site count and block covering.
* `SubgraphTree.rootSite`, `SubgraphTree.nMer`, `SubgraphTree.card_nMer`,
  `SubgraphTree.hole_notMem_nMer`, `SubgraphTree.mem_nMer_iff_penultimate_eq`,
  `SubgraphTree.existsUnique_nMer`, `SubgraphTree.disjoint_nMer`: unique `N`-mer covering.
* `SubgraphTree.rootSite_eq_of_mem_block_of_ne`, `SubgraphTree.rootSite_eq_of_adj_of_ne`,
  `SubgraphTree.nMer_eq_of_adj_of_ne`, `SubgraphTree.nMer_eq_of_adj_self`: `N`-mer transformation
  under single-hole hops.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
   (lines 240–255 and Fig. 2(c)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09500

section SubgraphTreeDefs

/-- Bipartite block-incidence graph on `Fin numSubgraphs ⊕ V`, connecting subgraph index `s` to
every site `v ∈ block s`. -/
@[expose] def incidenceGraph {V : Type*} {numSubgraphs : ℕ}
    (block : Fin numSubgraphs → Finset V) : SimpleGraph (Fin numSubgraphs ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl s, Sum.inr v => v ∈ block s
    | Sum.inr v, Sum.inl s => v ∈ block s
    | _, _ => False
  symm := ⟨by
    rintro (s | v) (s' | v') h <;> exact h⟩
  loopless := ⟨by
    rintro (s | v) h <;> exact h⟩

@[simp]
theorem incidenceGraph_adj_inl_inr {V : Type*} {numSubgraphs : ℕ}
    (block : Fin numSubgraphs → Finset V) (s : Fin numSubgraphs) (v : V) :
    (incidenceGraph block).Adj (Sum.inl s) (Sum.inr v) ↔ v ∈ block s :=
  Iff.rfl

@[simp]
theorem incidenceGraph_adj_inr_inl {V : Type*} {numSubgraphs : ℕ}
    (block : Fin numSubgraphs → Finset V) (v : V) (s : Fin numSubgraphs) :
    (incidenceGraph block).Adj (Sum.inr v) (Sum.inl s) ↔ v ∈ block s :=
  Iff.rfl

@[simp]
theorem incidenceGraph_adj_inl_inl {V : Type*} {numSubgraphs : ℕ}
    (block : Fin numSubgraphs → Finset V) (s₁ s₂ : Fin numSubgraphs) :
    ¬ (incidenceGraph block).Adj (Sum.inl s₁) (Sum.inl s₂) :=
  id

@[simp]
theorem incidenceGraph_adj_inr_inr {V : Type*} {numSubgraphs : ℕ}
    (block : Fin numSubgraphs → Finset V) (v₁ v₂ : V) :
    ¬ (incidenceGraph block).Adj (Sum.inr v₁) (Sum.inr v₂) :=
  id

/-- Single-hole hop step inside a block `B : Finset V` on bijections `f : Fin (N + 1) ≃ B`, where
`f 0` is the hole site in `B` and `f a.succ` is the site occupied by flavor `a : Fin N`. -/
@[expose] def BlockHopStep {V : Type*} (G : SimpleGraph V) (N : ℕ) (B : Finset V)
    (f f' : Fin (N + 1) ≃ B) : Prop :=
  ∃ a : Fin N, G.Adj (f 0).1 (f a.succ).1 ∧ f' = (Equiv.swap 0 a.succ).trans f

/-- Definitional expansion of `BlockHopStep`. -/
theorem blockHopStep_def {V : Type*} (G : SimpleGraph V) (N : ℕ) (B : Finset V)
    (f f' : Fin (N + 1) ≃ B) :
    BlockHopStep G N B f f' ↔
      ∃ a : Fin N, G.Adj (f 0).1 (f a.succ).1 ∧ f' = (Equiv.swap 0 a.succ).trans f :=
  Iff.rfl

/-- `BlockHopStep G N B` is symmetric. -/
theorem BlockHopStep.symm {V : Type*} {G : SimpleGraph V} {N : ℕ} {B : Finset V}
    {f f' : Fin (N + 1) ≃ B} (h : BlockHopStep G N B f f') : BlockHopStep G N B f' f := by
  rcases h with ⟨a, hadj, rfl⟩
  refine ⟨a, ?_, ?_⟩
  · simpa using hadj.symm
  · ext x
    simp

/-- A subgraph tree (Husimi-like tree of `(N + 1)`-site connected blocks) on `G : SimpleGraph V`
with `numSubgraphs` subgraphs and `N` fermion flavors (Section III, lines 240–255). -/
structure SubgraphTree {V : Type*} [Fintype V] (G : SimpleGraph V) (N : ℕ) where
  /-- Number of `(N + 1)`-site subgraphs `N_SG ≥ 1`. -/
  numSubgraphs : ℕ
  /-- At least one subgraph (`N_SG ≥ 1`). -/
  one_le_numSubgraphs : 1 ≤ numSubgraphs
  /-- At least two fermion flavors (`N ≥ 2`). -/
  two_le_flavors : 2 ≤ N
  /-- Vertex set of each `(N + 1)`-site subgraph `s`. -/
  block : Fin numSubgraphs → Finset V
  /-- Each subgraph has `N + 1` sites. -/
  block_card : ∀ s : Fin numSubgraphs, (block s).card = N + 1
  /-- Every edge of `G` belongs to a unique subgraph. -/
  edge_unique_block : ∀ {u v : V}, G.Adj u v → ∃! s : Fin numSubgraphs, u ∈ block s ∧ v ∈ block s
  /-- The bipartite block-incidence graph on `Fin numSubgraphs ⊕ V` is a tree. -/
  incidence_isTree : (incidenceGraph block).IsTree
  /-- Each subgraph satisfies the single-hole connectivity condition along edges of `G` inside
  `block s`. -/
  block_connected : ∀ (s : Fin numSubgraphs) (f g : Fin (N + 1) ≃ block s),
    Relation.ReflTransGen (BlockHopStep G N (block s)) f g

end SubgraphTreeDefs

section SubgraphTreeCovering

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {N : ℕ}

private lemma walk_penultimate_cons {α : Type*} {H : SimpleGraph α} {u v w : α}
    (h : H.Adj u v) (p : H.Walk v w) (hp : ¬ p.Nil) :
    (SimpleGraph.Walk.cons h p).penultimate = p.penultimate := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | cons _ _ => rfl

/-- **Site count formula (Section III, line 245)**: a subgraph tree with `N_SG` subgraphs of
size `N + 1` has `Fintype.card V = N * T.numSubgraphs + 1` sites. -/
theorem SubgraphTree.card_verts (T : SubgraphTree G N) :
    Fintype.card V = N * T.numSubgraphs + 1 := by
  classical
  have htree := (SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card).mp
    T.incidence_isTree
  have hcard_verts : Nat.card (Fin T.numSubgraphs ⊕ V) = T.numSubgraphs + Fintype.card V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  have hcard_edges :
      (incidenceGraph T.block).edgeSet.ncard = T.numSubgraphs * (N + 1) := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hbij : (incidenceGraph T.block).edgeFinset.card =
        Fintype.card (Σ s : Fin T.numSubgraphs, T.block s) := by
      symm; refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2.1)) ?_ ?_ ?_
      · intro p _; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact p.2.2
      · rintro ⟨s₁, v₁⟩ _ ⟨s₂, v₂⟩ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inl.inj h1; obtain rfl := Subtype.ext (Sum.inr.inj h2); rfl
        · cases h1
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          rcases x with s | v <;> rcases y with s' | v'
          · simp at he
          · exact ⟨⟨s, ⟨v', he⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨s', ⟨v, he⟩⟩, Finset.mem_univ _, Sym2.eq_swap⟩
          · simp at he
    rw [hbij, Fintype.card_sigma]; simp [T.block_card]
  have hsum := htree.2
  rw [hcard_edges, hcard_verts, Nat.mul_add, Nat.mul_one, Nat.mul_comm T.numSubgraphs N] at hsum
  omega

/-- Every site `v : V` lies in at least one subgraph block of `T`. -/
theorem SubgraphTree.exists_mem_block (T : SubgraphTree G N) (v : V) :
    ∃ s : Fin T.numSubgraphs, v ∈ T.block s := by
  have hs0 : Nonempty (Fin T.numSubgraphs) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one T.one_le_numSubgraphs⟩⟩
  obtain ⟨s₀⟩ := hs0
  obtain ⟨w⟩ := T.incidence_isTree.connected (Sum.inr v) (Sum.inl s₀)
  cases w with
  | @cons _ y _ hadj _ =>
    rcases y with s | v'
    · exact ⟨s, hadj⟩
    · simp at hadj

private theorem SubgraphTree.exists_rootSite_spec (T : SubgraphTree G N) (h : V)
    (s : Fin T.numSubgraphs) :
    ∃ r : V, r ∈ T.block s ∧
      ∀ p : (incidenceGraph T.block).Walk (Sum.inr h) (Sum.inl s), p.IsPath →
        p.penultimate = Sum.inr r := by
  obtain ⟨p₀, hp₀, huniq⟩ := T.incidence_isTree.existsUnique_path (Sum.inr h) (Sum.inl s)
  have hnot_nil : ¬ p₀.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inr_ne_inl
  have hadj : (incidenceGraph T.block).Adj p₀.penultimate (Sum.inl s) :=
    p₀.adj_penultimate hnot_nil
  cases hpen : p₀.penultimate with
  | inl s' =>
    rw [hpen] at hadj
    simp at hadj
  | inr r =>
    rw [hpen] at hadj
    refine ⟨r, hadj, fun p hp ↦ ?_⟩
    rw [huniq p hp, hpen]

/-- The unique root site `r ∈ T.block s` adjacent to `Sum.inl s` on the unique simple path from
`Sum.inr h` to `Sum.inl s` in `incidenceGraph T.block` (Fig. 2(c)). -/
noncomputable def SubgraphTree.rootSite (T : SubgraphTree G N) (h : V)
    (s : Fin T.numSubgraphs) : V :=
  Classical.choose (T.exists_rootSite_spec h s)

/-- `T.rootSite h s` belongs to `T.block s`. -/
theorem SubgraphTree.rootSite_mem_block (T : SubgraphTree G N) (h : V)
    (s : Fin T.numSubgraphs) : T.rootSite h s ∈ T.block s :=
  (Classical.choose_spec (T.exists_rootSite_spec h s)).1

/-- On any simple path `p` in `incidenceGraph T.block` from `Sum.inr h` to `Sum.inl s`, the
penultimate vertex is `Sum.inr (T.rootSite h s)`. -/
theorem SubgraphTree.penultimate_eq_rootSite (T : SubgraphTree G N) {h : V}
    {s : Fin T.numSubgraphs} {p : (incidenceGraph T.block).Walk (Sum.inr h) (Sum.inl s)}
    (hp : p.IsPath) : p.penultimate = Sum.inr (T.rootSite h s) :=
  (Classical.choose_spec (T.exists_rootSite_spec h s)).2 p hp

/-- Whenever `h ∈ T.block s`, the root site `T.rootSite h s` is `h` itself. -/
theorem SubgraphTree.rootSite_of_mem_block (T : SubgraphTree G N) {h : V}
    {s : Fin T.numSubgraphs} (hh : h ∈ T.block s) : T.rootSite h s = h := by
  have hadj : (incidenceGraph T.block).Adj (Sum.inr h) (Sum.inl s) := hh
  let p : (incidenceGraph T.block).Walk (Sum.inr h) (Sum.inl s) :=
    SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
  have hp : p.IsPath := by
    simp [p, SimpleGraph.Walk.cons_isPath_iff]
  have hpen := T.penultimate_eq_rootSite hp
  simp only [p, SimpleGraph.Walk.penultimate_cons_nil] at hpen
  exact Sum.inr.inj hpen.symm

/-- The `N`-mer `T.nMer h s` obtained by deleting the root site `T.rootSite h s` from `T.block s`
when the hole is at `h` (Section III, line 251 & Fig. 2(c)). -/
noncomputable def SubgraphTree.nMer (T : SubgraphTree G N) [DecidableEq V] (h : V)
    (s : Fin T.numSubgraphs) : Finset V :=
  (T.block s).erase (T.rootSite h s)

/-- Definitional expansion of `SubgraphTree.nMer`. -/
theorem SubgraphTree.nMer_def (T : SubgraphTree G N) [DecidableEq V] (h : V)
    (s : Fin T.numSubgraphs) :
    T.nMer h s = (T.block s).erase (T.rootSite h s) := by
  unfold SubgraphTree.nMer; rfl

/-- Membership characterization for `T.nMer h s`. -/
@[simp]
theorem SubgraphTree.mem_nMer_iff (T : SubgraphTree G N) [DecidableEq V] {h v : V}
    {s : Fin T.numSubgraphs} :
    v ∈ T.nMer h s ↔ v ≠ T.rootSite h s ∧ v ∈ T.block s :=
  Finset.mem_erase

/-- Every site in `T.nMer h s` belongs to `T.block s`. -/
theorem SubgraphTree.mem_block_of_mem_nMer (T : SubgraphTree G N) [DecidableEq V] {h v : V}
    {s : Fin T.numSubgraphs} (hv : v ∈ T.nMer h s) : v ∈ T.block s :=
  (T.mem_nMer_iff.mp hv).2

/-- Each `N`-mer `T.nMer h s` has cardinality `N`. -/
theorem SubgraphTree.card_nMer (T : SubgraphTree G N) [DecidableEq V] (h : V)
    (s : Fin T.numSubgraphs) : (T.nMer h s).card = N := by
  rw [SubgraphTree.nMer_def, Finset.card_erase_of_mem (T.rootSite_mem_block h s), T.block_card]
  omega

/-- The hole site `h` never belongs to `T.nMer h s`. -/
theorem SubgraphTree.hole_notMem_nMer (T : SubgraphTree G N) [DecidableEq V] (h : V)
    (s : Fin T.numSubgraphs) : h ∉ T.nMer h s := by
  intro hmem
  obtain ⟨hne, hblk⟩ := T.mem_nMer_iff.mp hmem
  exact hne (T.rootSite_of_mem_block hblk).symm

/-- Characterization of `v ∈ T.nMer h s` for `v ≠ h`: `v` lies in `T.nMer h s` if and only if
the penultimate vertex of the unique simple path from `Sum.inr h` to `Sum.inr v` is `Sum.inl s`. -/
theorem SubgraphTree.mem_nMer_iff_penultimate_eq (T : SubgraphTree G N) [DecidableEq V]
    {h v : V} (hv : v ≠ h) (s : Fin T.numSubgraphs)
    {p : (incidenceGraph T.block).Walk (Sum.inr h) (Sum.inr v)} (hp : p.IsPath) :
    v ∈ T.nMer h s ↔ p.penultimate = Sum.inl s := by
  obtain ⟨q, hq, huniq_q⟩ := T.incidence_isTree.existsUnique_path (Sum.inr h) (Sum.inl s)
  constructor
  · intro hv_nmer
    obtain ⟨hne, hblk⟩ := T.mem_nMer_iff.mp hv_nmer
    have hadj : (incidenceGraph T.block).Adj (Sum.inl s) (Sum.inr v) := hblk
    have hnot_supp : (Sum.inr v : Fin T.numSubgraphs ⊕ V) ∉ q.support := fun hsupp ↦ by
      have heq := T.incidence_isTree.isAcyclic.eq_penultimate_of_adj_end hq hadj hsupp
      rw [T.penultimate_eq_rootSite hq] at heq
      exact hne (Sum.inr.inj heq)
    have hp_eq : p = q.concat hadj :=
      (T.incidence_isTree.existsUnique_path (Sum.inr h) (Sum.inr v)).unique hp
        (hq.concat hnot_supp hadj)
    rw [hp_eq, SimpleGraph.Walk.penultimate_concat]
  · intro hpen
    have hadj_pen : (incidenceGraph T.block).Adj p.penultimate (Sum.inr v) :=
      p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (fun heq ↦ hv (Sum.inr.inj heq).symm))
    rw [hpen] at hadj_pen
    refine T.mem_nMer_iff.mpr ⟨fun hroot ↦ ?_, hadj_pen⟩
    have hrev_path := hp.reverse; have hp_rev_eq := p.reverse_reverse
    cases hrev : p.reverse with
    | nil => exact hv rfl
    | @cons _ u' _ hadj_rev p' =>
      rw [hrev] at hrev_path hp_rev_eq
      have hp'_path := ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hrev_path).1
      have hv_not_p' := ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hrev_path).2
      have hpen_rev : (SimpleGraph.Walk.cons hadj_rev p').reverse.penultimate = u' := by
        rw [SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append,
          SimpleGraph.Walk.penultimate_concat]
      rw [hp_rev_eq, hpen] at hpen_rev; subst hpen_rev
      have hp'_rev_eq_q : p'.reverse = q := huniq_q p'.reverse hp'_path.reverse
      have hv_in_q : q.penultimate ∈ q.support :=
        SimpleGraph.Walk.getVert_mem_support q (q.length - 1)
      rw [T.penultimate_eq_rootSite hq, ← hroot, ← hp'_rev_eq_q,
        SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv_in_q
      exact hv_not_p' hv_in_q

/-- **Unique `N`-mer covering (Section III, line 251)**: for every hole site `h : V` and every
other site `v ≠ h`, there exists a unique subgraph `s` whose `N`-mer `T.nMer h s` contains `v`. -/
theorem SubgraphTree.existsUnique_nMer (T : SubgraphTree G N) [DecidableEq V] (h : V)
    {v : V} (hv : v ≠ h) : ∃! s : Fin T.numSubgraphs, v ∈ T.nMer h s := by
  obtain ⟨p, hp, _⟩ := T.incidence_isTree.existsUnique_path (Sum.inr h) (Sum.inr v)
  have hadj : (incidenceGraph T.block).Adj p.penultimate (Sum.inr v) :=
    p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (fun heq ↦ hv (Sum.inr.inj heq).symm))
  cases hpen : p.penultimate with
  | inr w => rw [hpen] at hadj; simp at hadj
  | inl s =>
    refine ⟨s, (T.mem_nMer_iff_penultimate_eq hv s hp).mpr hpen, fun s' hs' ↦ ?_⟩
    have hpen' := (T.mem_nMer_iff_penultimate_eq hv s' hp).mp hs'
    rw [hpen] at hpen'; exact Sum.inl.inj hpen'.symm

/-- Distinct subgraphs have disjoint `N`-mers for any fixed hole site `h : V`. -/
theorem SubgraphTree.disjoint_nMer (T : SubgraphTree G N) [DecidableEq V] (h : V)
    {s₁ s₂ : Fin T.numSubgraphs} (hs : s₁ ≠ s₂) : Disjoint (T.nMer h s₁) (T.nMer h s₂) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  have hvh : v ≠ h := fun heq ↦ T.hole_notMem_nMer h s₁ (heq ▸ hv₁)
  obtain ⟨_, _, huniq⟩ := T.existsUnique_nMer h hvh
  exact hs ((huniq s₁ hv₁).trans (huniq s₂ hv₂).symm)

/-- For any two sites `u, v ∈ T.block s₀` and any block `s ≠ s₀`,
`T.rootSite u s = T.rootSite v s`. -/
theorem SubgraphTree.rootSite_eq_of_mem_block_of_ne (T : SubgraphTree G N) {u v : V}
    {s₀ s : Fin T.numSubgraphs} (hu : u ∈ T.block s₀) (hv : v ∈ T.block s₀) (hs : s ≠ s₀) :
    T.rootSite u s = T.rootSite v s := by
  obtain ⟨p₀, hp₀, _⟩ := T.incidence_isTree.existsUnique_path (Sum.inl s₀) (Sum.inl s)
  have hnot_nil : ¬ p₀.Nil := SimpleGraph.Walk.not_nil_of_ne (fun h ↦ hs (Sum.inl.inj h).symm)
  have hpen_w : ∀ {w : V}, w ∈ T.block s₀ → Sum.inr (T.rootSite w s) = p₀.penultimate := by
    intro w hw
    have hadj : (incidenceGraph T.block).Adj (Sum.inr w) (Sum.inl s₀) := hw
    by_cases hsupp : (Sum.inr w : Fin T.numSubgraphs ⊕ V) ∈ p₀.support
    · have hsnd := T.incidence_isTree.isAcyclic.eq_snd_of_adj_start hp₀ hadj.symm hsupp
      cases p₀ with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hnot_nil
      | @cons _ y _ hadj_y p' =>
        simp only [SimpleGraph.Walk.snd_cons] at hsnd; subst hsnd
        have hp' := ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hp₀).1
        rw [walk_penultimate_cons hadj_y p' (SimpleGraph.Walk.not_nil_of_ne Sum.inr_ne_inl),
          ← T.penultimate_eq_rootSite hp']
    · have hp_w : (SimpleGraph.Walk.cons hadj p₀).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp₀, hsupp⟩
      rw [← T.penultimate_eq_rootSite hp_w, walk_penultimate_cons hadj p₀ hnot_nil]
  exact Sum.inr.inj ((hpen_w hu).trans (hpen_w hv).symm)

/-- **`N`-mer invariance under hole hops (Section III, line 252)**: if `G.Adj u v` with unique
containing block `s₀`, then for every other block `s ≠ s₀`, `T.rootSite u s = T.rootSite v s`. -/
theorem SubgraphTree.rootSite_eq_of_adj_of_ne (T : SubgraphTree G N) {u v : V}
    (hadj : G.Adj u v) {s : Fin T.numSubgraphs} (hnot : ¬ (u ∈ T.block s ∧ v ∈ T.block s)) :
    T.rootSite u s = T.rootSite v s := by
  obtain ⟨s₀, hs₀, _⟩ := T.edge_unique_block hadj
  exact T.rootSite_eq_of_mem_block_of_ne hs₀.1 hs₀.2 (fun heq ↦ hnot (heq ▸ hs₀))

/-- For `G.Adj u v` and any block `s` not containing the edge `{u, v}`, the `N`-mer at `s` is
invariant under hopping between `u` and `v` (Section III, line 252). -/
theorem SubgraphTree.nMer_eq_of_adj_of_ne (T : SubgraphTree G N) [DecidableEq V] {u v : V}
    (hadj : G.Adj u v) {s : Fin T.numSubgraphs} (hnot : ¬ (u ∈ T.block s ∧ v ∈ T.block s)) :
    T.nMer u s = T.nMer v s := by
  simp only [SubgraphTree.nMer_def, T.rootSite_eq_of_adj_of_ne hadj hnot]

/-- For `G.Adj u v` in unique block `s₀`, moving the hole from `u` to `v` updates `T.nMer · s₀`
by replacing `v` with `u`: `T.nMer v s₀ = insert u ((T.nMer u s₀).erase v)`
(Section III, line 252). -/
theorem SubgraphTree.nMer_eq_of_adj_self (T : SubgraphTree G N) [DecidableEq V] {u v : V}
    (hadj : G.Adj u v) {s₀ : Fin T.numSubgraphs} (hs₀ : u ∈ T.block s₀ ∧ v ∈ T.block s₀) :
    T.nMer v s₀ = insert u ((T.nMer u s₀).erase v) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  simp only [SubgraphTree.nMer_def, T.rootSite_of_mem_block hs₀.1, T.rootSite_of_mem_block hs₀.2]
  ext w; simp only [Finset.mem_erase, Finset.mem_insert]
  refine ⟨fun ⟨hwv, hws⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hwu : w = u <;> [exact Or.inl hwu; exact Or.inr ⟨hwv, hwu, hws⟩]
  · rcases h with rfl | ⟨hwv, _, hws⟩ <;> [exact ⟨huv, hs₀.1⟩; exact ⟨hwv, hws⟩]

end SubgraphTreeCovering

section FlavorReplacement

variable {V : Type*} {N : ℕ}

/-- Auxiliary `SingleHoleState` obtained from `c` by setting the fermion flavor at site
`v ≠ c.hole` to `a`. -/
noncomputable def SingleHoleState.setFlavor (c : SingleHoleState V N) {v : V}
    (hv : v ≠ c.hole) (a : Fin N) : SingleHoleState V N where
  occ w := by classical exact if w = v then some a else c.occ w
  unique_hole := by
    classical
    refine ⟨c.hole, by simp [hv.symm], fun w hw ↦ ?_⟩
    dsimp only at hw; by_cases hwv : w = v
    · simp [hwv] at hw
    · simp only [hwv, ↓reduceIte] at hw; exact c.eq_hole_of_occ_eq_none hw

/-- Any occupied site `v` (`c.occ v = some b`) differs from `c.hole`. -/
theorem SingleHoleState.ne_hole_of_occ_eq_some (c : SingleHoleState V N) {v : V} {b : Fin N}
    (hv : c.occ v = some b) : v ≠ c.hole :=
  fun h ↦ by rw [h, c.occ_hole] at hv; cases hv

/-- The hole site is preserved by `SingleHoleState.setFlavor`. -/
@[simp]
theorem SingleHoleState.hole_setFlavor (c : SingleHoleState V N) {v : V}
    (hv : v ≠ c.hole) (a : Fin N) : (c.setFlavor hv a).hole = c.hole := by
  classical
  exact ((c.setFlavor hv a).eq_hole_of_occ_eq_none
    (by simp [SingleHoleState.setFlavor, hv.symm])).symm

/-- At the modified site `v`, `(c.setFlavor hv a).occ v = some a`. -/
@[simp]
theorem SingleHoleState.occ_setFlavor_self (c : SingleHoleState V N) {v : V}
    (hv : v ≠ c.hole) (a : Fin N) : (c.setFlavor hv a).occ v = some a := by
  classical
  simp [SingleHoleState.setFlavor]

/-- Away from `v`, `c.setFlavor hv a` agrees with `c.occ`. -/
theorem SingleHoleState.occ_setFlavor_of_ne (c : SingleHoleState V N) {v w : V}
    (hv : v ≠ c.hole) (hwv : w ≠ v) (a : Fin N) : (c.setFlavor hv a).occ w = c.occ w := by
  classical
  simp [SingleHoleState.setFlavor, hwv]

variable [Fintype V] [LinearOrder V]

/-- Mode set of `c.setFlavor` when replacing flavor `b` at `v` by `a`. -/
theorem SingleHoleState.toModeSet_setFlavor (c : SingleHoleState V N) {v : V}
    {a b : Fin N} (hvb : c.occ v = some b) :
    (c.setFlavor (c.ne_hole_of_occ_eq_some hvb) a).toModeSet =
      insert (modeIdx v a) (c.toModeSet.erase (modeIdx v b)) := by
  classical
  refine Finset.ext fun p ↦ ?_
  simp only [SingleHoleState.mem_toModeSet, SingleHoleState.setFlavor, Finset.mem_insert,
    Finset.mem_erase]
  by_cases hpv : (ofLex p).1 = v
  · rw [ite_eq_left hpv, hpv, hvb]
    refine ⟨fun h ↦ Or.inl (ofLex_inj.mp (Prod.ext hpv (Option.some.inj h.symm))), fun hor ↦ ?_⟩
    rcases hor with rfl | ⟨hne, hsome⟩
    · rfl
    · exact False.elim (hne (ofLex_inj.mp (Prod.ext hpv (Option.some.inj hsome.symm))))
  · rw [ite_eq_right hpv]
    have hne1 : p ≠ modeIdx v a := fun h ↦ hpv (congr_arg (fun q ↦ (ofLex q).1) h)
    have hne2 : p ≠ modeIdx v b := fun h ↦ hpv (congr_arg (fun q ↦ (ofLex q).1) h)
    simp [hne1, hne2]

/-- Mode-set commutation between `SingleHoleState.hop` and `SingleHoleState.setFlavor`. -/
theorem SingleHoleState.toModeSet_setFlavor_hop (c : SingleHoleState V N) {y v v' : V}
    {a : Fin N} (hxy : c.hole ≠ y) (hy : c.occ y ≠ none)
    (hv_ne : v ≠ c.hole) (hv'_ne : v' ≠ (c.hop hy rfl).hole)
    (hcases : (v = y ∧ v' = c.hole) ∨ (v = v' ∧ v ≠ c.hole ∧ v ≠ y)) :
    ((c.hop hy rfl).setFlavor hv'_ne a).toModeSet =
      ((c.setFlavor hv_ne a).hop
        ((c.setFlavor hv_ne a).occ_ne_none_of_ne (i := y)
          (by rw [SingleHoleState.hole_setFlavor]; exact hxy.symm))
        (SingleHoleState.hole_setFlavor c hv_ne a)).toModeSet := by
  refine congr_arg SingleHoleState.toModeSet (SingleHoleState.ext (funext fun w ↦ ?_))
  rcases hcases with ⟨hvy, hv'c⟩ | ⟨hvv', hvc, hvy⟩
  · subst hvy; subst hv'c
    by_cases hwy : w = v
    · subst hwy
      rw [SingleHoleState.occ_setFlavor_of_ne _ _ hxy.symm,
        SingleHoleState.occ_hop_self _ _ rfl,
        SingleHoleState.occ_hop_self _ _ (SingleHoleState.hole_setFlavor _ _ _)]
    · by_cases hwx : w = c.hole
      · subst hwx
        rw [SingleHoleState.occ_setFlavor_self,
          SingleHoleState.occ_hop_target (c.setFlavor _ a) _ (SingleHoleState.hole_setFlavor _ _ _),
          SingleHoleState.occ_setFlavor_self]
      · simp [SingleHoleState.occ_setFlavor_of_ne _ _ hwx,
          SingleHoleState.occ_setFlavor_of_ne _ _ hwy,
          SingleHoleState.occ_hop_of_ne c hy rfl hwx hwy,
          SingleHoleState.occ_hop_of_ne (c.setFlavor _ a) _
            (SingleHoleState.hole_setFlavor _ _ _) hwx hwy]
  · subst hvv'
    by_cases hwv : w = v
    · subst hwv
      rw [SingleHoleState.occ_setFlavor_self,
        SingleHoleState.occ_hop_of_ne (c.setFlavor hv_ne a) _
          (SingleHoleState.hole_setFlavor _ _ _) hvc hvy,
        SingleHoleState.occ_setFlavor_self]
    · by_cases hwy : w = y
      · subst hwy
        rw [SingleHoleState.occ_setFlavor_of_ne _ _ hvy.symm,
          SingleHoleState.occ_hop_self c hy rfl,
          SingleHoleState.occ_hop_self (c.setFlavor hv_ne a) _
            (SingleHoleState.hole_setFlavor _ _ _)]
      · by_cases hwx : w = c.hole
        · subst hwx
          rw [SingleHoleState.occ_setFlavor_of_ne _ _ hvc.symm,
            SingleHoleState.occ_hop_target c hy rfl,
            SingleHoleState.occ_hop_target (c.setFlavor hv_ne a) _
              (SingleHoleState.hole_setFlavor _ _ _),
            SingleHoleState.occ_setFlavor_of_ne _ _ hvy.symm]
        · simp [SingleHoleState.occ_setFlavor_of_ne _ _ hwv,
            SingleHoleState.occ_hop_of_ne c hy rfl hwx hwy,
            SingleHoleState.occ_hop_of_ne (c.setFlavor hv_ne a) _
              (SingleHoleState.hole_setFlavor _ _ _) hwx hwy]

/-- Action of on-site flavor replacement `c†_{v,a} c_{v,b}` (`a ≠ b`) on a single-hole Fock
basis vector. -/
theorem createOp_annihilateOp_same_site (c : SingleHoleState V N) (v : V) {a b : Fin N}
    (hab : a ≠ b) :
    createOp v a (annihilateOp v b (fockBasis c.toModeSet)) =
      if hv : c.occ v = some b then
        fockBasis (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a).toModeSet
      else 0 := by
  classical
  have hm : ∀ (x : V) (y : Fin N), ofLex (modeIdx x y) = (x, y) := fun _ _ ↦ rfl
  rw [annihilateOp_fockBasis]
  by_cases hvb : c.occ v = some b
  · have hmem : modeIdx v b ∈ c.toModeSet := by
      rw [SingleHoleState.mem_toModeSet, hm]; exact hvb
    rw [dite_eq_left hvb, ite_eq_left hmem, map_smul, createOp_fockBasis]
    have hnot_a : modeIdx v a ∉ c.toModeSet.erase (modeIdx v b) := by
      rw [Finset.mem_erase, SingleHoleState.mem_toModeSet, hm, hvb]
      rintro ⟨_, hmem⟩; exact hab (Option.some.inj hmem.symm)
    rw [ite_eq_right hnot_a, smul_smul, ← pow_add, ← SingleHoleState.toModeSet_setFlavor c hvb]
    have hfilt : (c.toModeSet.filter (· < modeIdx v b)).card =
        ((c.toModeSet.erase (modeIdx v b)).filter (· < modeIdx v a)).card := by
      congr 1; refine Finset.ext fun p ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_erase, SingleHoleState.mem_toModeSet]
      refine ⟨fun ⟨hp, hlt⟩ ↦ ⟨⟨fun heq ↦ ?_, hp⟩, ?_⟩, fun ⟨⟨hne_b, hp⟩, hlt⟩ ↦ ⟨hp, ?_⟩⟩
      · subst heq; exact lt_irrefl _ hlt
      · have hpv : (ofLex p).1 ≠ v := fun h ↦ by
          rw [h, hvb] at hp
          have hp_eq : p = modeIdx v b := ofLex_inj.mp (Prod.ext h (Option.some.inj hp.symm))
          exact lt_irrefl _ (hp_eq ▸ hlt)
        exact Prod.Lex.left _ _ (lt_of_le_of_ne ((Prod.lex_iff.mp hlt).elim le_of_lt
          (fun h ↦ absurd h.1 hpv)) hpv)
      · have hpv : (ofLex p).1 ≠ v := fun h ↦ by
          rw [h, hvb] at hp
          exact hne_b (ofLex_inj.mp (Prod.ext h (Option.some.inj hp.symm)))
        exact Prod.Lex.left _ _ (lt_of_le_of_ne ((Prod.lex_iff.mp hlt).elim le_of_lt
          (fun h ↦ absurd h.1 hpv)) hpv)
    rw [hfilt, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  · have hnot_b : modeIdx v b ∉ c.toModeSet := by
      intro hmem; rw [SingleHoleState.mem_toModeSet, hm] at hmem; exact hvb hmem
    rw [dite_eq_right hvb, ite_eq_right hnot_b, map_zero]

end FlavorReplacement

end Papers.arxiv_2307_09500
