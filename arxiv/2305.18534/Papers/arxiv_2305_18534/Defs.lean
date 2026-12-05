module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Chan, Simon C. Benjamin, "Actis: A
   Strictly Local Union-Find Decoder", arXiv:2305.18534, https://arxiv.org/abs/2305.18534, DOI:
   https://doi.org/10.22331/q-2023-11-14-1183. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Sym.Sym2

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decoding Graphs, Syndromes, and 2D/3D Surface-Code Lattices

Core definitions and foundational properties for the formalization of Tim Chan and Simon C.
Benjamin, *"Actis: A Strictly Local Union-Find Decoder"* (`arXiv:2305.18534`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2305_18534.bigSymmDiff`: iterated symmetric difference over a finite index set.
* `Papers.arxiv_2305_18534.DecodingGraph`: a finite simple graph `G = (V, E)` together with a
  bulk vertex set `bulk ⊆ V` (and complementary boundary `boundary = bulkᶜ`).
* `Papers.arxiv_2305_18534.DecodingGraph.syndrome`: the syndrome operator
  `σ(E) = V_bulk ∩ ⨂_{e ∈ E} e` (`main.tex`, `eq:syndrome_definition`).
* `Papers.arxiv_2305_18534.IndexedDecodingGraph` and
  `Papers.arxiv_2305_18534.LocalDecodingGraph`: decoding graphs with unique node IDs (boundary
  IDs strictly below bulk IDs) and strictly local `signalee`/`hop` routing toward node `0`.
* `Papers.arxiv_2305_18534.surfaceCode2D` and `Papers.arxiv_2305_18534.surfaceCode3D`: the
  concrete 2D `d × (d + 1)` and 3D `τ × d × (d + 1)` unrotated surface-code decoding graphs
  (`main.tex`, Sections 2.1.1, 2.1.2, 4.1).

## Main results

* `Papers.arxiv_2305_18534.DecodingGraph.syndrome_symmDiff` (`eq:syndrome_of_2_errors`) and
  `Papers.arxiv_2305_18534.DecodingGraph.syndrome_bigSymmDiff` (Appendix A Lemma,
  `eq:syndrome_of_n_errors`): distributivity of `σ` over binary and `n`-fold symmetric differences.
* `Papers.arxiv_2305_18534.DecodingGraph.syndrome_trail_edges`: the syndrome of a trail's
  edge set consists of its bulk endpoints (or `∅` for closed trails).
* `Papers.arxiv_2305_18534.surfaceCode2D_boundary_degree_one`,
  `Papers.arxiv_2305_18534.surfaceCode3D_boundary_degree_one`,
  `Papers.arxiv_2305_18534.surfaceCode2D_connected`,
  `Papers.arxiv_2305_18534.surfaceCode3D_connected`,
  `Papers.arxiv_2305_18534.surfaceCode2DLocal`, and
  `Papers.arxiv_2305_18534.surfaceCode3DLocal`: structural, degree-1 boundary, connectivity,
  distance-to-boundary (`≤ d / 2`), and strictly local routing properties of the 2D and 3D lattices.
-/

public section

namespace Papers.arxiv_2305_18534

open scoped symmDiff

section BigSymmDiff

variable {α ι : Type*} [DecidableEq α]

/-- Iterated symmetric difference `bigSymmDiff s f = ⨂_{i ∈ s} f i` of a finite family of
finsets. -/
def bigSymmDiff (s : Finset ι) (f : ι → Finset α) : Finset α :=
  @Finset.fold ι (Finset α) symmDiff ⟨symmDiff_comm⟩ ⟨symmDiff_assoc⟩ ∅ f s

/-- The iterated symmetric difference over the empty index set is empty. -/
@[simp]
theorem bigSymmDiff_empty (f : ι → Finset α) : bigSymmDiff (∅ : Finset ι) f = ∅ := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  exact Finset.fold_empty

/-- Inserting a fresh index `a ∉ s` prepends `f a` via symmetric difference. -/
theorem bigSymmDiff_insert [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (f : ι → Finset α) :
    bigSymmDiff (insert a s) f = f a ∆ bigSymmDiff s f := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  exact Finset.fold_insert ha

/-- Iterated symmetric difference over a singleton index set `{a}` equals `f a`. -/
@[simp]
theorem bigSymmDiff_singleton (a : ι) (f : ι → Finset α) : bigSymmDiff {a} f = f a := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  simp [bigSymmDiff]

/-- Congruence for `bigSymmDiff`. -/
theorem bigSymmDiff_congr {s : Finset ι} {f g : ι → Finset α}
    (h : ∀ i ∈ s, f i = g i) : bigSymmDiff s f = bigSymmDiff s g := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  exact Finset.fold_congr h

/-- Distributivity of `bigSymmDiff` over disjoint unions of index sets. -/
theorem bigSymmDiff_disjUnion {s₁ s₂ : Finset ι} (h : Disjoint s₁ s₂) (f : ι → Finset α) :
    bigSymmDiff (s₁.disjUnion s₂ h) f = bigSymmDiff s₁ f ∆ bigSymmDiff s₂ f := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  simpa [bigSymmDiff] using
    (Finset.fold_disjUnion (op := symmDiff) (b₁ := (∅ : Finset α)) (b₂ := ∅) (f := f) h)

/-- Distributivity of `bigSymmDiff` over symmetric differences of index sets:
`⨂_{i ∈ s ∆ t} f i = (⨂_{i ∈ s} f i) ∆ (⨂_{i ∈ t} f i)`. -/
theorem bigSymmDiff_symmDiff [DecidableEq ι] (s t : Finset ι) (f : ι → Finset α) :
    bigSymmDiff (s ∆ t) f = bigSymmDiff s f ∆ bigSymmDiff t f := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  have hdisj : Disjoint (s ∆ t) (s ∩ t) := by
    rw [Finset.disjoint_left]
    intro x hxt hxi
    rw [Finset.mem_symmDiff] at hxt
    rw [Finset.mem_inter] at hxi
    exact hxt.elim (fun h ↦ h.2 hxi.2) (fun h ↦ h.2 hxi.1)
  have hunion : (s ∆ t).disjUnion (s ∩ t) hdisj = s ∪ t := by
    ext x
    simp only [Finset.mem_disjUnion, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union]
    tauto
  have h1 : bigSymmDiff (s ∪ t) f = bigSymmDiff (s ∆ t) f ∆ bigSymmDiff (s ∩ t) f := by
    rw [← hunion, bigSymmDiff_disjUnion]
  have h2 : bigSymmDiff (s ∪ t) f ∆ bigSymmDiff (s ∩ t) f =
      bigSymmDiff s f ∆ bigSymmDiff t f := by
    exact Finset.fold_union_inter (op := symmDiff) (b₁ := (∅ : Finset α)) (b₂ := ∅) (f := f)
  rw [← h2, h1, symmDiff_assoc, symmDiff_self, symmDiff_bot]

/-- Membership in an iterated symmetric difference holds iff the element belongs to an odd number
of summands. -/
theorem mem_bigSymmDiff_iff (s : Finset ι) (f : ι → Finset α) (x : α) :
    x ∈ bigSymmDiff s f ↔ Odd (s.filter (fun i ↦ x ∈ f i)).card := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [bigSymmDiff_empty]
  | @insert a s ha ih =>
    rw [bigSymmDiff_insert ha, Finset.mem_symmDiff, ih, Finset.filter_insert]
    by_cases hxa : x ∈ f a
    · simp only [hxa, true_and, not_true_eq_false, and_false, or_false, ↓reduceIte]
      have hna : a ∉ s.filter (fun i ↦ x ∈ f i) := fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hna]
      simp only [Nat.odd_iff]
      constructor <;> intro h <;> omega
    · simp only [hxa, false_and, not_false_eq_true, and_true, false_or, ↓reduceIte]

/-- Intersection with a fixed finset distributes across `bigSymmDiff`. -/
theorem inter_bigSymmDiff (t : Finset α) (s : Finset ι) (f : ι → Finset α) :
    t ∩ bigSymmDiff s f = bigSymmDiff s (fun i ↦ t ∩ f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [bigSymmDiff_insert ha, bigSymmDiff_insert ha, ← ih]
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    tauto

/-- Reindexing `bigSymmDiff` along an injection into the index set. -/
theorem bigSymmDiff_image [DecidableEq ι] {κ : Type*}
    {g : κ → ι} {s : Finset κ} (hg : Set.InjOn g s) (f : ι → Finset α) :
    bigSymmDiff (s.image g) f = bigSymmDiff s (f ∘ g) := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  exact Finset.fold_image hg

/-- Parity of the cardinality of a symmetric difference equals the sum of cardinalities mod 2. -/
theorem card_symmDiff_mod_two (s t : Finset α) :
    (s ∆ t).card % 2 = (s.card + t.card) % 2 := by
  have h1 : (s \ t).card + (s ∩ t).card = s.card := Finset.card_sdiff_add_card_inter s t
  have h2 : (t \ s).card + (s ∩ t).card = t.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter t s
  have hdisj : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hcard : (s ∆ t).card = (s \ t).card + (t \ s).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  omega

/-- Parity of `|s ∆ t|`: `Even |s ∆ t| ↔ (Even |s| ↔ Even |t|)`. -/
theorem even_card_symmDiff_iff (s t : Finset α) :
    Even (s ∆ t).card ↔ (Even s.card ↔ Even t.card) := by
  have h := card_symmDiff_mod_two s t
  simp only [Nat.even_iff]
  omega

/-- If every summand has even cardinality, then their iterated symmetric difference has even
cardinality. -/
theorem even_card_bigSymmDiff {s : Finset ι} {f : ι → Finset α}
    (hf : ∀ i ∈ s, Even (f i).card) : Even (bigSymmDiff s f).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [bigSymmDiff_insert ha, even_card_symmDiff_iff]
    exact iff_of_true (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- If `f i` are pairwise disjoint finsets, their iterated symmetric difference equals their
biUnion. -/
theorem bigSymmDiff_eq_biUnion_of_pairwiseDisjoint {s : Finset ι}
    {f : ι → Finset α} (hdisj : (s : Set ι).PairwiseDisjoint f) :
    bigSymmDiff s f = s.biUnion f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [bigSymmDiff_insert ha, Finset.biUnion_insert]
    have hdisj_s : (s : Set ι).PairwiseDisjoint f :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    rw [ih hdisj_s]
    apply Finset.symmDiff_eq_union
    rw [Finset.disjoint_biUnion_right]
    intro i hi
    exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
      (fun h ↦ ha (h ▸ hi))

end BigSymmDiff

section DecodingGraphDefs

/-- A non-diagonal edge has exactly two vertices. -/
theorem card_toFinset_of_not_isDiag {V : Type*} [DecidableEq V] {e : Sym2 V}
    (he : ¬ e.IsDiag) : e.toFinset.card = 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hne : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he
    simp [Sym2.toFinset_mk_eq, Finset.card_pair hne]

/-- A finite decoding graph `G = (V, E)` partitioned into bulk nodes `bulk` and boundary nodes
`bulkᶜ` (`main.tex`, Section 2.1.1). -/
@[ext]
structure DecodingGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying simple graph of data/measurement edges. -/
  graph : SimpleGraph V
  /-- Bulk (ancilla/measure) vertices; the remaining vertices are boundary nodes. -/
  bulk : Finset V

namespace DecodingGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of boundary nodes `V_boundary = V \ V_bulk`. -/
def boundary (dg : DecodingGraph V) : Finset V := dg.bulkᶜ

/-- Membership in `dg.boundary` is non-membership in `dg.bulk`. -/
@[simp]
theorem mem_boundary_iff (dg : DecodingGraph V) {v : V} :
    v ∈ dg.boundary ↔ v ∉ dg.bulk := by
  simp [boundary]

/-- Bulk and boundary vertices are disjoint. -/
theorem disjoint_bulk_boundary (dg : DecodingGraph V) :
    Disjoint dg.bulk dg.boundary := by
  rw [boundary]
  exact disjoint_compl_right

/-- Bulk and boundary partition the vertex set `V`. -/
@[simp]
theorem bulk_union_boundary (dg : DecodingGraph V) :
    dg.bulk ∪ dg.boundary = Finset.univ := by
  rw [boundary, Finset.union_compl]

/-- The syndrome operator `σ(E) := V_bulk ∩ ⨂_{e ∈ E} e` (`main.tex`, `eq:syndrome_definition`). -/
def syndrome (dg : DecodingGraph V) (E : Finset (Sym2 V)) : Finset V :=
  dg.bulk ∩ bigSymmDiff E Sym2.toFinset

/-- Every syndrome is a subset of the bulk vertices. -/
theorem syndrome_subset_bulk (dg : DecodingGraph V) (E : Finset (Sym2 V)) :
    dg.syndrome E ⊆ dg.bulk :=
  Finset.inter_subset_left

/-- The empty error produces the empty syndrome. -/
@[simp]
theorem syndrome_empty (dg : DecodingGraph V) : dg.syndrome ∅ = ∅ := by
  simp [syndrome]

/-- The syndrome of a single edge `e` is `V_bulk ∩ e`. -/
@[simp]
theorem syndrome_singleton (dg : DecodingGraph V) (e : Sym2 V) :
    dg.syndrome {e} = dg.bulk ∩ e.toFinset := by
  simp [syndrome]

/-- A vertex `v` belongs to `dg.syndrome E` iff `v` is a bulk vertex incident to an odd number
of edges in `E`. -/
theorem mem_syndrome_iff (dg : DecodingGraph V) (E : Finset (Sym2 V)) (v : V) :
    v ∈ dg.syndrome E ↔ v ∈ dg.bulk ∧ Odd (E.filter (fun e ↦ v ∈ e)).card := by
  simp only [syndrome, Finset.mem_inter, mem_bigSymmDiff_iff, Sym2.mem_toFinset]

/-- Binary distributivity of the syndrome operator (`main.tex`, `eq:syndrome_of_2_errors`):
`σ(E₁ ∆ E₂) = σ(E₁) ∆ σ(E₂)`. -/
theorem syndrome_symmDiff (dg : DecodingGraph V) (E₁ E₂ : Finset (Sym2 V)) :
    dg.syndrome (E₁ ∆ E₂) = dg.syndrome E₁ ∆ dg.syndrome E₂ := by
  simp only [syndrome, bigSymmDiff_symmDiff]
  ext v
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

/-- Iterated distributivity of the syndrome operator over any finite family of errors:
`σ(⨂_{i ∈ s} E_i) = ⨂_{i ∈ s} σ(E_i)`. -/
theorem syndrome_bigSymmDiff_finset {ι : Type*} (dg : DecodingGraph V)
    (s : Finset ι) (E : ι → Finset (Sym2 V)) :
    dg.syndrome (bigSymmDiff s E) = bigSymmDiff s (fun i ↦ dg.syndrome (E i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [bigSymmDiff_insert ha, bigSymmDiff_insert ha, syndrome_symmDiff, ih]

/-- **Appendix A Lemma (Distributivity of `σ`)** (`main.tex`, `eq:syndrome_of_n_errors`):
for any `n` (in particular `n ≥ 2`) and errors `E : Fin n → Finset (Sym2 V)`,
`σ(⨂_{i=1}^n E_i) = ⨂_{i=1}^n σ(E_i)`. -/
theorem syndrome_bigSymmDiff (dg : DecodingGraph V) {n : ℕ}
    (E : Fin n → Finset (Sym2 V)) :
    dg.syndrome (bigSymmDiff Finset.univ E) =
      bigSymmDiff Finset.univ (fun i ↦ dg.syndrome (E i)) :=
  dg.syndrome_bigSymmDiff_finset Finset.univ E

/-- Every trail in `dg.graph` from `u` to `v` has edge-set syndrome `V_bulk ∩ ({u} ∆ {v})`. -/
theorem syndrome_trail_edges (dg : DecodingGraph V) {u v : V} {p : dg.graph.Walk u v}
    (hp : p.IsTrail) :
    dg.syndrome p.edges.toFinset = dg.bulk ∩ ({u} ∆ {v}) := by
  induction p with
  | nil =>
    simp
  | @cons a b c hab q ih =>
    have hnodup : (SimpleGraph.Walk.cons hab q).edges.Nodup := hp.edges_nodup
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hq : q.IsTrail := ⟨hnodup.2⟩
    have hnotmem : s(a, b) ∉ q.edges.toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have htoFinset : (SimpleGraph.Walk.cons hab q).edges.toFinset =
        insert s(a, b) q.edges.toFinset := by
      simp [SimpleGraph.Walk.edges_cons]
    have hne : a ≠ b := hab.ne
    have hpair : s(a, b).toFinset = ({a} : Finset V) ∆ {b} := by
      rw [Sym2.toFinset_mk_eq, Finset.symmDiff_eq_union (Finset.disjoint_singleton.mpr hne)]
      ext x; simp
    rw [htoFinset]
    have hsymm : insert s(a, b) q.edges.toFinset = {s(a, b)} ∆ q.edges.toFinset := by
      rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr hnotmem)]
      simp
    rw [hsymm, dg.syndrome_symmDiff, dg.syndrome_singleton, ih hq, hpair]
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton]
    tauto

/-- A simple path between distinct bulk vertices `u ≠ v` has syndrome `{u, v}`. -/
theorem syndrome_path_bulk (dg : DecodingGraph V) {u v : V} (hu : u ∈ dg.bulk)
    (hv : v ∈ dg.bulk) (hne : u ≠ v) {p : dg.graph.Walk u v} (hp : p.IsPath) :
    dg.syndrome p.edges.toFinset = {u, v} := by
  rw [dg.syndrome_trail_edges hp.isTrail]
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨_, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨hu, Or.inl ⟨rfl, hne⟩⟩
    · exact ⟨hv, Or.inr ⟨rfl, hne.symm⟩⟩

/-- A simple path from a bulk vertex `u` to a boundary vertex `b` has syndrome `{u}`. -/
theorem syndrome_path_bulk_boundary (dg : DecodingGraph V) {u b : V} (hu : u ∈ dg.bulk)
    (hb : b ∈ dg.boundary) {p : dg.graph.Walk u b} (hp : p.IsPath) :
    dg.syndrome p.edges.toFinset = {u} := by
  rw [dg.syndrome_trail_edges hp.isTrail]
  have hne : u ≠ b := fun h ↦ (dg.mem_boundary_iff.mp hb) (h ▸ hu)
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩
    · rfl
    · exact absurd hx (dg.mem_boundary_iff.mp hb)
  · rintro rfl
    exact ⟨hu, Or.inl ⟨rfl, hne⟩⟩

/-- Every edge-induced simple graph on `V` from an edge subset `L ⊆ G.edgeFinset`. -/
def edgeSubgraph (dg : DecodingGraph V) (L : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := dg.graph.Adj u v ∧ s(u, v) ∈ L
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ dg.graph.loopless.irrefl _ h.1⟩

/-- `dg.edgeSubgraph L` is a subgraph of `dg.graph`. -/
theorem edgeSubgraph_le (dg : DecodingGraph V) (L : Finset (Sym2 V)) :
    dg.edgeSubgraph L ≤ dg.graph :=
  fun _ _ h ↦ h.1

/-- Adjacency in `dg.edgeSubgraph L`. -/
theorem edgeSubgraph_adj_iff (dg : DecodingGraph V) (L : Finset (Sym2 V)) {u v : V} :
    (dg.edgeSubgraph L).Adj u v ↔ dg.graph.Adj u v ∧ s(u, v) ∈ L :=
  Iff.rfl

/-- The edges of `dg.edgeSubgraph L` are precisely `L ∩ G.edgeSet`. -/
theorem mem_edgeSet_edgeSubgraph_iff (dg : DecodingGraph V) (L : Finset (Sym2 V)) {e : Sym2 V} :
    e ∈ (dg.edgeSubgraph L).edgeSet ↔ e ∈ dg.graph.edgeSet ∧ e ∈ L := by
  induction e using Sym2.ind with
  | _ u v =>
    simp [edgeSubgraph, SimpleGraph.mem_edgeSet]

/-- The degree of a vertex `v` in `dg.edgeSubgraph L` equals the number of edges of `L` incident
to `v`, provided `L ⊆ G.edgeSet`. -/
theorem degree_edgeSubgraph_eq_card_filter (dg : DecodingGraph V)
    {L : Finset (Sym2 V)} (hL : ∀ e ∈ L, e ∈ dg.graph.edgeSet) (v : V)
    [DecidableRel (dg.edgeSubgraph L).Adj] :
    (dg.edgeSubgraph L).degree v = (L.filter (fun e ↦ v ∈ e)).card := by
  let H := dg.edgeSubgraph L
  have hbij : H.neighborFinset v =
      (L.filter (fun e ↦ v ∈ e)).biUnion (fun e ↦ e.toFinset.erase v) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_erase, Sym2.mem_toFinset]
    constructor
    · intro hvw
      have hvw' : dg.graph.Adj v w ∧ s(v, w) ∈ L := (dg.edgeSubgraph_adj_iff L).mp hvw
      refine ⟨s(v, w), ⟨hvw'.2, Sym2.mem_mk_left v w⟩, hvw'.1.ne.symm, Sym2.mem_mk_right v w⟩
    · rintro ⟨e, ⟨heL, hve⟩, hwne, hwe⟩
      have heG : e ∈ dg.graph.edgeSet := hL e heL
      have heq : e = s(v, w) := by
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Sym2.mem_iff] at hve hwe
          rcases hve with rfl | rfl <;> rcases hwe with rfl | rfl
          · exact absurd rfl hwne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hwne
      subst heq
      exact (dg.edgeSubgraph_adj_iff L).mpr ⟨by simpa [SimpleGraph.mem_edgeSet] using heG, heL⟩
  have hcard : (H.neighborFinset v).card = (L.filter (fun e ↦ v ∈ e)).card := by
    rw [hbij, Finset.card_biUnion]
    · trans ∑ _e ∈ L.filter (fun e ↦ v ∈ e), 1
      · apply Finset.sum_congr rfl
        intro e he
        have heL : e ∈ L := (Finset.mem_filter.mp he).1
        have hve : v ∈ e := (Finset.mem_filter.mp he).2
        have hnd : ¬ e.IsDiag := dg.graph.not_isDiag_of_mem_edgeSet (hL e heL)
        rw [Finset.card_erase_of_mem (Sym2.mem_toFinset.mpr hve),
          card_toFinset_of_not_isDiag hnd]
      · simp
    · intro e₁ he₁ e₂ he₂ hne
      change Disjoint (e₁.toFinset.erase v) (e₂.toFinset.erase v)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := Finset.mem_erase.mp hw1
      have h2 := Finset.mem_erase.mp hw2
      have hv1 : v ∈ e₁ := (Finset.mem_filter.mp he₁).2
      have hv2 : v ∈ e₂ := (Finset.mem_filter.mp he₂).2
      have hw1' : w ∈ e₁ := Sym2.mem_toFinset.mp h1.2
      have hw2' : w ∈ e₂ := Sym2.mem_toFinset.mp h2.2
      have eq1 : e₁ = s(v, w) := by
        induction e₁ using Sym2.ind with
        | _ x y =>
          simp only [Sym2.mem_iff] at hv1 hw1'
          rcases hv1 with rfl | rfl <;> rcases hw1' with rfl | rfl
          · exact absurd rfl h1.1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl h1.1
      have eq2 : e₂ = s(v, w) := by
        induction e₂ using Sym2.ind with
        | _ x y =>
          simp only [Sym2.mem_iff] at hv2 hw2'
          rcases hv2 with rfl | rfl <;> rcases hw2' with rfl | rfl
          · exact absurd rfl h2.1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl h2.1
      exact hne (eq1.trans eq2.symm)
  exact (SimpleGraph.card_neighborFinset_eq_degree (G := H) (v := v)).symm.trans hcard

end DecodingGraph

/-- A decoding graph equipped with unique node IDs such that every boundary node has a strictly
lower ID than every bulk node (`main.tex`, Sections 3.2 and 3.2.1). -/
structure IndexedDecodingGraph (V : Type*) [Fintype V] [DecidableEq V]
    extends DecodingGraph V where
  /-- Unique integer node identifier `v.ID`. -/
  nodeId : V → ℕ
  /-- Node IDs are unique across `V`. -/
  nodeId_injective : Function.Injective nodeId
  /-- Every boundary node has lower ID than every bulk node (`main.tex`, L1048). -/
  boundary_lt_bulk : ∀ ⦃b u : V⦄, b ∉ bulk → u ∈ bulk → nodeId b < nodeId u

/-- A decoding graph equipped with strictly local `signalee` routing toward controller-attached
node `0`, with 1-Lipschitz hop distance `hop : V → ℕ` (`main.tex`, Section 4.1). -/
structure LocalDecodingGraph (V : Type*) [Fintype V] [DecidableEq V]
    extends IndexedDecodingGraph V where
  /-- Designated node `0` communicating directly with the controller. -/
  rootNode : V
  /-- `rootNode` has `nodeId = 0` (`main.tex`, L1214). -/
  rootNode_id : nodeId rootNode = 0
  /-- Next-hop neighbour toward the controller (`none` iff `v = rootNode`). -/
  signalee : V → Option V
  /-- `rootNode` signals directly to the controller. -/
  signalee_root : signalee rootNode = none
  /-- Every non-root node has a `signalee`. -/
  signalee_ne_root : ∀ v, v ≠ rootNode → (signalee v).isSome
  /-- Hop distance (in edges) from the controller to node `v` (`hop rootNode = 1`). -/
  hop : V → ℕ
  /-- Distance from controller to `rootNode` is `1`. -/
  hop_root : hop rootNode = 1
  /-- Distance strictly decreases by `1` along every `signalee` step. -/
  hop_signalee : ∀ ⦃v u : V⦄, signalee v = some u → hop v = hop u + 1
  /-- Controller constant `span`: maximum hop distance from controller to any node. -/
  span : ℕ
  /-- Every node's hop distance is at most `span`. -/
  hop_le_span : ∀ v, hop v ≤ span
  /-- At least one node attains `span` (the furthest node). -/
  exists_hop_eq_span : ∃ v, hop v = span
  /-- Every decoding-graph edge changes `hop` by at most `1` (locality / 1-Lipschitz). -/
  hop_adj_le : ∀ ⦃u v : V⦄, graph.Adj u v → hop v ≤ hop u + 1

namespace LocalDecodingGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Node-local constant `v.span := controller.span - hop v`, equal to the number of edges from `v`
to the furthest node (`main.tex`, L1271–1274). -/
def nodeSpan (ldg : LocalDecodingGraph V) (v : V) : ℕ :=
  ldg.span - ldg.hop v

/-- Every node has positive hop distance `1 ≤ hop v`. -/
theorem one_le_hop (ldg : LocalDecodingGraph V) (v : V) : 1 ≤ ldg.hop v := by
  by_cases hv : v = ldg.rootNode
  · rw [hv, ldg.hop_root]
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (ldg.signalee_ne_root v hv)
    have h := ldg.hop_signalee hu
    omega

/-- `span` is positive. -/
theorem one_le_span (ldg : LocalDecodingGraph V) : 1 ≤ ldg.span := by
  obtain ⟨v, hv⟩ := ldg.exists_hop_eq_span
  have := ldg.one_le_hop v
  omega

/-- Along a `signalee` edge `v → u`, `nodeSpan u = nodeSpan v + 1`. -/
theorem nodeSpan_signalee (ldg : LocalDecodingGraph V) {v u : V}
    (h : ldg.signalee v = some u) : ldg.nodeSpan u = ldg.nodeSpan v + 1 := by
  have h1 := ldg.hop_signalee h
  have h2 := ldg.hop_le_span v
  simp only [nodeSpan]
  omega

/-- Complement relation `v.span + hop v = span` (`main.tex`, L1271–1274). -/
theorem nodeSpan_add_hop (ldg : LocalDecodingGraph V) (v : V) :
    ldg.nodeSpan v + ldg.hop v = ldg.span := by
  have h := ldg.hop_le_span v
  unfold nodeSpan
  omega

/-- `hop` is symmetric 1-Lipschitz on edges: `hop u ≤ hop v + 1` and `hop v ≤ hop u + 1`. -/
theorem hop_adj_symm (ldg : LocalDecodingGraph V) {u v : V} (h : ldg.graph.Adj u v) :
    ldg.hop u ≤ ldg.hop v + 1 ∧ ldg.hop v ≤ ldg.hop u + 1 :=
  ⟨ldg.hop_adj_le h.symm, ldg.hop_adj_le h⟩

end LocalDecodingGraph

end DecodingGraphDefs

section SurfaceCode2D

/-- Vertex type of the 2D distance-`d` surface-code decoding graph: a `d × (d + 1)` grid
(`main.tex`, Section 2.1.1, Figure 1(a)). -/
abbrev SurfaceVert2D (d : ℕ) := Fin d × Fin (d + 1)

/-- Adjacency relation of the 2D distance-`d` surface-code graph: horizontal edges across all
columns and north–south edges between bulk columns `1 ≤ c < d`. -/
@[expose] def surfaceAdj2D (d : ℕ) (u v : SurfaceVert2D d) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ 0 < u.2.val ∧ u.2.val < d ∧
    (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

instance instDecidableRelSurfaceAdj2D (d : ℕ) : DecidableRel (surfaceAdj2D d) :=
  fun u v ↦ by unfold surfaceAdj2D; infer_instance

/-- Underlying simple graph of the 2D distance-`d` surface code. -/
@[expose] def surfaceGraph2D (d : ℕ) : SimpleGraph (SurfaceVert2D d) where
  Adj := surfaceAdj2D d
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3, h4 | h4⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, h1 ▸ h2, h1 ▸ h3, Or.inr h4⟩
    · exact Or.inr ⟨h1.symm, h1 ▸ h2, h1 ▸ h3, Or.inl h4⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h2 | h2⟩ | ⟨_, _, _, h4 | h4⟩ <;> omega⟩

instance instDecidableRelSurfaceGraph2D (d : ℕ) : DecidableRel (surfaceGraph2D d).Adj :=
  instDecidableRelSurfaceAdj2D d

/-- Bulk vertices of the 2D distance-`d` surface code: columns `1 ≤ c ≤ d - 1`. -/
def surfaceBulk2D (d : ℕ) : Finset (SurfaceVert2D d) :=
  Finset.univ.filter (fun v ↦ 0 < v.2.val ∧ v.2.val < d)

/-- The 2D distance-`d` surface-code decoding graph (`main.tex`, Section 2.1.1). -/
@[expose] def surfaceCode2D (d : ℕ) : DecodingGraph (SurfaceVert2D d) where
  graph := surfaceGraph2D d
  bulk := surfaceBulk2D d

instance instDecidableRelSurfaceCode2D (d : ℕ) : DecidableRel (surfaceCode2D d).graph.Adj :=
  instDecidableRelSurfaceAdj2D d

/-- Membership in `(surfaceCode2D d).bulk`. -/
@[simp]
theorem mem_surfaceBulk2D_iff (d : ℕ) (v : SurfaceVert2D d) :
    v ∈ (surfaceCode2D d).bulk ↔ 0 < v.2.val ∧ v.2.val < d := by
  simp [surfaceCode2D, surfaceBulk2D]

/-- Membership in `(surfaceCode2D d).boundary`. -/
theorem mem_surfaceBoundary2D_iff (d : ℕ) (v : SurfaceVert2D d) :
    v ∈ (surfaceCode2D d).boundary ↔ v.2.val = 0 ∨ v.2.val = d := by
  rw [DecodingGraph.mem_boundary_iff, mem_surfaceBulk2D_iff]
  have hv := v.2.isLt
  omega

/-- Every boundary node of `surfaceCode2D d` (`d ≥ 1`) has degree exactly `1`
(`main.tex`, L1806). -/
theorem surfaceCode2D_boundary_degree_one {d : ℕ} (hd : 1 ≤ d) {v : SurfaceVert2D d}
    (hv : v ∈ (surfaceCode2D d).boundary) :
    (surfaceCode2D d).graph.degree v = 1 := by
  rw [mem_surfaceBoundary2D_iff] at hv
  rcases hv with h0 | htop
  · have hnb : (surfaceCode2D d).graph.neighborFinset v = {(v.1, ⟨1, by omega⟩)} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      simp only [surfaceCode2D, surfaceGraph2D, surfaceAdj2D]
      constructor
      · rintro (⟨h1, h2 | h2⟩ | ⟨_, h2, _, _⟩)
        · exact Prod.ext h1.symm (Fin.ext (by simp; omega))
        · omega
        · omega
      · rintro rfl
        left
        exact ⟨rfl, Or.inl (by simp [h0])⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  · have hnb : (surfaceCode2D d).graph.neighborFinset v = {(v.1, ⟨d - 1, by omega⟩)} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      simp only [surfaceCode2D, surfaceGraph2D, surfaceAdj2D]
      constructor
      · rintro (⟨h1, h2 | h2⟩ | ⟨_, _, h3, _⟩)
        · have hw := w.2.isLt; omega
        · exact Prod.ext h1.symm (Fin.ext (by simp; omega))
        · omega
      · rintro rfl
        left
        exact ⟨rfl, Or.inr (by simp [htop]; omega)⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Horizontal walk between two columns in the same row of `surfaceCode2D d`. -/
theorem surfaceCode2D_reachable_col (d : ℕ) (r : Fin d) (c₁ c₂ : Fin (d + 1)) :
    (surfaceCode2D d).graph.Reachable (r, c₁) (r, c₂) := by
  suffices h : ∀ k (c : Fin (d + 1)), c.val = k →
      (surfaceCode2D d).graph.Reachable (r, ⟨0, Nat.succ_pos d⟩) (r, c) by
    exact (h c₁.val c₁ rfl).symm.trans (h c₂.val c₂ rfl)
  intro k
  induction k with
  | zero =>
    intro c hc
    have hEq : c = ⟨0, Nat.succ_pos d⟩ := Fin.ext hc
    rw [hEq]
  | succ k ih =>
    intro c hc
    have hlt : k < d + 1 := by omega
    have hprev := ih ⟨k, hlt⟩ rfl
    have hadj : (surfaceCode2D d).graph.Adj (r, ⟨k, hlt⟩) (r, c) :=
      Or.inl ⟨rfl, Or.inl (by simp [hc])⟩
    exact hprev.trans hadj.reachable

/-- Vertical walk along bulk column `1` in `surfaceCode2D d` (`d ≥ 2`). -/
theorem surfaceCode2D_reachable_row {d : ℕ} (hd : 2 ≤ d) (r₁ r₂ : Fin d) :
    (surfaceCode2D d).graph.Reachable (r₁, ⟨1, by omega⟩) (r₂, ⟨1, by omega⟩) := by
  suffices h : ∀ k (r : Fin d), r.val = k →
      (surfaceCode2D d).graph.Reachable (⟨0, by omega⟩, ⟨1, by omega⟩) (r, ⟨1, by omega⟩) by
    exact (h r₁.val r₁ rfl).symm.trans (h r₂.val r₂ rfl)
  intro k
  induction k with
  | zero =>
    intro r hr
    have hEq : r = ⟨0, by omega⟩ := Fin.ext hr
    rw [hEq]
  | succ k ih =>
    intro r hr
    have hlt : k < d := by omega
    have hprev := ih ⟨k, hlt⟩ rfl
    have hadj : (surfaceCode2D d).graph.Adj (⟨k, hlt⟩, ⟨1, by omega⟩) (r, ⟨1, by omega⟩) :=
      Or.inr ⟨rfl, by simp, by simp; omega, Or.inl (by simp [hr])⟩
    exact hprev.trans hadj.reachable

/-- For `d ≥ 2`, the 2D surface-code graph `surfaceCode2D d` is connected. -/
theorem surfaceCode2D_connected {d : ℕ} (hd : 2 ≤ d) :
    (surfaceCode2D d).graph.Connected := by
  have : Nonempty (SurfaceVert2D d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine ⟨fun u v ↦ ?_⟩
  have h1 := surfaceCode2D_reachable_col d u.1 u.2 ⟨1, by omega⟩
  have h2 := surfaceCode2D_reachable_row hd u.1 v.1
  have h3 := surfaceCode2D_reachable_col d v.1 ⟨1, by omega⟩ v.2
  exact h1.trans (h2.trans h3)

/-- Explicit horizontal walk from `(r, c)` to `(r, 0)` of length `c.val`. -/
private def walkLeft2D (d : ℕ) (r : Fin d) :
    ∀ (k : ℕ) (hk : k < d + 1),
      { p : (surfaceCode2D d).graph.Walk (r, ⟨k, hk⟩) (r, ⟨0, Nat.succ_pos d⟩) // p.length = k }
  | 0, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | k + 1, hk =>
    let ⟨q, hq⟩ := walkLeft2D d r k (by omega)
    let hadj : (surfaceCode2D d).graph.Adj (r, ⟨k + 1, hk⟩) (r, ⟨k, by omega⟩) :=
      Or.inl ⟨rfl, Or.inr rfl⟩
    ⟨SimpleGraph.Walk.cons hadj q, by rw [SimpleGraph.Walk.length_cons, hq]⟩

/-- Explicit horizontal walk from `(r, c)` to `(r, d)` of length `d - c.val`. -/
private def walkRight2D (d : ℕ) (r : Fin d) :
    ∀ (k : ℕ) (c : Fin (d + 1)), d - c.val = k →
      { p : (surfaceCode2D d).graph.Walk (r, c) (r, ⟨d, Nat.lt_succ_self d⟩) // p.length = k }
  | 0, c, hc =>
    have hEq : c = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by simp; have := c.isLt; omega)
    ⟨hEq ▸ SimpleGraph.Walk.nil, by subst hEq; rfl⟩
  | k + 1, c, hc =>
    let c' : Fin (d + 1) := ⟨c.val + 1, by have := c.isLt; omega⟩
    let ⟨q, hq⟩ := walkRight2D d r k c' (by simp [c']; omega)
    let hadj : (surfaceCode2D d).graph.Adj (r, c) (r, c') :=
      Or.inl ⟨rfl, Or.inl rfl⟩
    ⟨SimpleGraph.Walk.cons hadj q, by rw [SimpleGraph.Walk.length_cons, hq]⟩

/-- Every vertex in `surfaceCode2D d` has graph distance at most `d / 2` to a boundary node. -/
theorem surfaceCode2D_exists_boundary_dist_le {d : ℕ} (v : SurfaceVert2D d) :
    ∃ b ∈ (surfaceCode2D d).boundary, (surfaceCode2D d).graph.dist v b ≤ d / 2 := by
  rcases v with ⟨r, c⟩
  by_cases hle : c.val ≤ d / 2
  · refine ⟨(r, ⟨0, Nat.succ_pos d⟩), ?_, ?_⟩
    · rw [mem_surfaceBoundary2D_iff]; left; rfl
    · obtain ⟨p, hp⟩ := walkLeft2D d r c.val c.isLt
      have hdist := (surfaceCode2D d).graph.dist_le p
      rw [hp] at hdist
      have hc : (⟨c.val, c.isLt⟩ : Fin (d + 1)) = c := Fin.eta c c.isLt
      rw [hc] at hdist
      omega
  · refine ⟨(r, ⟨d, Nat.lt_succ_self d⟩), ?_, ?_⟩
    · rw [mem_surfaceBoundary2D_iff]; right; rfl
    · obtain ⟨p, hp⟩ := walkRight2D d r (d - c.val) c rfl
      have hdist := (surfaceCode2D d).graph.dist_le p
      have hge : d - c.val ≤ d / 2 := by have := c.isLt; omega
      omega

/-- Total vertex count `N = d (d + 1)` of `surfaceCode2D d`. -/
theorem card_surfaceVert2D (d : ℕ) : Fintype.card (SurfaceVert2D d) = d * (d + 1) := by
  simp

/-- Unique node ID assignment for `surfaceCode2D d`: east boundary `[0, d)`, west boundary
`[d, 2d)`, bulk row-major `[2d, d(d+1))`. -/
@[expose] def surfaceNodeId2D (d : ℕ) (v : SurfaceVert2D d) : ℕ :=
  if v.2.val = d then v.1.val
  else if v.2.val = 0 then d + v.1.val
  else 2 * d + (d - 1) * v.1.val + (v.2.val - 1)

/-- `surfaceNodeId2D d` is injective. -/
theorem surfaceNodeId2D_injective (d : ℕ) : Function.Injective (surfaceNodeId2D d) := by
  intro u v huv
  unfold surfaceNodeId2D at huv
  have hu1 := u.1.isLt; have hu2 := u.2.isLt
  have hv1 := v.1.isLt; have hv2 := v.2.isLt
  by_cases hud : u.2.val = d <;> by_cases hvd : v.2.val = d
  · simp only [hud, hvd, ↓reduceIte] at huv
    exact Prod.ext (Fin.ext huv) (Fin.ext (by omega))
  · simp only [hud, hvd, ↓reduceIte] at huv
    split_ifs at huv <;> omega
  · simp only [hud, hvd, ↓reduceIte] at huv
    split_ifs at huv <;> omega
  · simp only [hud, hvd, ↓reduceIte] at huv
    by_cases hu0 : u.2.val = 0 <;> by_cases hv0 : v.2.val = 0
    · simp only [hu0, hv0, ↓reduceIte] at huv
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · simp only [hu0, hv0, ↓reduceIte] at huv
      omega
    · simp only [hu0, hv0, ↓reduceIte] at huv
      omega
    · simp only [hu0, hv0, ↓reduceIte] at huv
      have hd1 : 0 < d - 1 := by omega
      have hq : (d - 1) * u.1.val + (u.2.val - 1) = (d - 1) * v.1.val + (v.2.val - 1) := by omega
      have hur : u.2.val - 1 < d - 1 := by omega
      have hvr : v.2.val - 1 < d - 1 := by omega
      have hrow : u.1.val = v.1.val := by
        have hdiv := congrArg (· / (d - 1)) hq
        rw [Nat.mul_add_div hd1, Nat.mul_add_div hd1,
          Nat.div_eq_of_lt hur, Nat.div_eq_of_lt hvr] at hdiv
        omega
      have hcol : u.2.val = v.2.val := by
        rw [hrow] at hq
        omega
      exact Prod.ext (Fin.ext hrow) (Fin.ext hcol)

/-- Signalee routing for `surfaceCode2D d` toward node `0 = (0, d)`: move east, then north. -/
def surfaceSignalee2D (d : ℕ) (v : SurfaceVert2D d) : Option (SurfaceVert2D d) :=
  if h : v.2.val < d then some (v.1, ⟨v.2.val + 1, by omega⟩)
  else if hr : 0 < v.1.val then some (⟨v.1.val - 1, by omega⟩, v.2)
  else none

/-- Hop distance from the controller on `surfaceCode2D d`: `1 + r + (d - c)`. -/
def surfaceHop2D (d : ℕ) (v : SurfaceVert2D d) : ℕ :=
  1 + v.1.val + (d - v.2.val)

/-- Strictly local decoding graph structure for the 2D distance-`d` surface code (`d ≥ 1`). -/
def surfaceCode2DLocal (d : ℕ) (hd : 1 ≤ d) : LocalDecodingGraph (SurfaceVert2D d) where
  graph := (surfaceCode2D d).graph
  bulk := (surfaceCode2D d).bulk
  nodeId := surfaceNodeId2D d
  nodeId_injective := surfaceNodeId2D_injective d
  boundary_lt_bulk := by
    intro b u hb hu
    rw [mem_surfaceBulk2D_iff] at hb hu
    unfold surfaceNodeId2D
    have hb1 := b.1.isLt; have hb2 := b.2.isLt
    split_ifs <;> omega
  rootNode := (⟨0, by omega⟩, ⟨d, by omega⟩)
  rootNode_id := by simp [surfaceNodeId2D]
  signalee := surfaceSignalee2D d
  signalee_root := by simp [surfaceSignalee2D]
  signalee_ne_root := by
    intro v hne
    unfold surfaceSignalee2D
    split_ifs with h1 h2
    · rfl
    · rfl
    · exfalso
      apply hne
      have hv2 := v.2.isLt
      exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
  hop := surfaceHop2D d
  hop_root := by simp [surfaceHop2D]
  hop_signalee := by
    intro v u h
    unfold surfaceSignalee2D at h
    split_ifs at h with h1 h2
    · cases h; simp only [surfaceHop2D]; omega
    · cases h; simp only [surfaceHop2D]; omega
  span := 2 * d
  hop_le_span := by
    intro v
    have hv1 := v.1.isLt
    simp only [surfaceHop2D]
    omega
  exists_hop_eq_span := by
    refine ⟨(⟨d - 1, by omega⟩, ⟨0, by omega⟩), ?_⟩
    simp only [surfaceHop2D]
    omega
  hop_adj_le := by
    intro u v hadj
    simp only [surfaceCode2D, surfaceGraph2D, surfaceAdj2D] at hadj
    simp only [surfaceHop2D]
    have hu2 := u.2.isLt; have hv2 := v.2.isLt
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, _, _, h4 | h4⟩
    · rw [h1]; omega
    · rw [h1]; omega
    · rw [h1]; omega
    · rw [h1]; omega

/-- The underlying decoding graph of `surfaceCode2DLocal d hd` is `surfaceCode2D d`. -/
@[simp]
theorem surfaceCode2DLocal_toDecodingGraph (d : ℕ) (hd : 1 ≤ d) :
    (surfaceCode2DLocal d hd).toDecodingGraph = surfaceCode2D d := by
  unfold surfaceCode2DLocal
  rfl

/-- `span` of `surfaceCode2DLocal d` equals `2 * d`. -/
@[simp]
theorem surfaceCode2DLocal_span (d : ℕ) (hd : 1 ≤ d) :
    (surfaceCode2DLocal d hd).span = 2 * d := by
  unfold surfaceCode2DLocal; rfl

/-- `nodeId` of `surfaceCode2DLocal d` equals `surfaceNodeId2D d`. -/
@[simp]
theorem surfaceCode2DLocal_nodeId (d : ℕ) (hd : 1 ≤ d) (v : SurfaceVert2D d) :
    (surfaceCode2DLocal d hd).nodeId v = surfaceNodeId2D d v := by
  unfold surfaceCode2DLocal; rfl

/-- `hop` of `surfaceCode2DLocal d` equals `1 + r + (d - c)`. -/
@[simp]
theorem surfaceCode2DLocal_hop (d : ℕ) (hd : 1 ≤ d) (v : SurfaceVert2D d) :
    (surfaceCode2DLocal d hd).hop v = 1 + v.1.val + (d - v.2.val) := by
  unfold surfaceCode2DLocal surfaceHop2D; rfl

instance instDecidableRelSurfaceCode2DLocal (d : ℕ) (hd : 1 ≤ d) :
    DecidableRel (surfaceCode2DLocal d hd).toIndexedDecodingGraph.graph.Adj :=
  fun u v ↦ decidable_of_iff ((surfaceCode2D d).graph.Adj u v) (by
    rw [show (surfaceCode2DLocal d hd).toIndexedDecodingGraph.graph = (surfaceCode2D d).graph from
      congrArg DecodingGraph.graph (surfaceCode2DLocal_toDecodingGraph d hd)])

/-- In `surfaceCode2DLocal d`, the unique node achieving maximum hop distance `span = 2d` is the
south-west boundary node `(d - 1, 0)`. -/
theorem surfaceCode2DLocal_hop_eq_span_iff (d : ℕ) (hd : 1 ≤ d) (v : SurfaceVert2D d) :
    (surfaceCode2DLocal d hd).hop v = (surfaceCode2DLocal d hd).span ↔
      v = (⟨d - 1, by omega⟩, ⟨0, by omega⟩) := by
  simp only [surfaceCode2DLocal, surfaceHop2D]
  have hv1 := v.1.isLt; have hv2 := v.2.isLt
  constructor
  · intro h
    exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by change v.2.val = 0; omega))
  · rintro rfl; simp; omega

end SurfaceCode2D

section SurfaceCode3D

/-- Vertex type of the 3D faulty-measurement surface-code decoding graph: `τ` stacked
`d × (d + 1)` sheets (`main.tex`, Section 2.1.2, Figure 2(a)). -/
abbrev SurfaceVert3D (d τ : ℕ) := Fin τ × Fin d × Fin (d + 1)

/-- Adjacency relation of the 3D surface-code lattice: within-sheet 2D edges plus vertical
timelike edges between consecutive sheets at bulk coordinates (`main.tex`, Section 2.1.2). -/
@[expose] def surfaceAdj3D (d τ : ℕ) (u v : SurfaceVert3D d τ) : Prop :=
  (u.1 = v.1 ∧ surfaceAdj2D d u.2 v.2) ∨
  (u.2 = v.2 ∧ 0 < u.2.2.val ∧ u.2.2.val < d ∧
    (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

instance instDecidableRelSurfaceAdj3D (d τ : ℕ) : DecidableRel (surfaceAdj3D d τ) :=
  fun u v ↦ by unfold surfaceAdj3D; infer_instance

/-- Underlying simple graph of the 3D surface-code lattice. -/
@[expose] def surfaceGraph3D (d τ : ℕ) : SimpleGraph (SurfaceVert3D d τ) where
  Adj := surfaceAdj3D d τ
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4 | h4⟩
    · exact Or.inl ⟨h1.symm, (surfaceGraph2D d).symm.symm _ _ h2⟩
    · exact Or.inr ⟨h1.symm, h1 ▸ h2, h1 ▸ h3, Or.inr h4⟩
    · exact Or.inr ⟨h1.symm, h1 ▸ h2, h1 ▸ h3, Or.inl h4⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, _, _, h4 | h4⟩
    · exact (surfaceGraph2D d).loopless.irrefl _ h2
    · omega
    · omega⟩

instance instDecidableRelSurfaceGraph3D (d τ : ℕ) : DecidableRel (surfaceGraph3D d τ).Adj :=
  instDecidableRelSurfaceAdj3D d τ

/-- Bulk vertices of the 3D surface-code lattice: columns `1 ≤ c ≤ d - 1` on every sheet. -/
def surfaceBulk3D (d τ : ℕ) : Finset (SurfaceVert3D d τ) :=
  Finset.univ.filter (fun v ↦ 0 < v.2.2.val ∧ v.2.2.val < d)

/-- The 3D faulty-measurement surface-code decoding graph (`main.tex`, Section 2.1.2). -/
@[expose] def surfaceCode3D (d τ : ℕ) : DecodingGraph (SurfaceVert3D d τ) where
  graph := surfaceGraph3D d τ
  bulk := surfaceBulk3D d τ

instance instDecidableRelSurfaceCode3D (d τ : ℕ) : DecidableRel (surfaceCode3D d τ).graph.Adj :=
  instDecidableRelSurfaceAdj3D d τ

/-- Membership in `(surfaceCode3D d τ).bulk`. -/
@[simp]
theorem mem_surfaceBulk3D_iff (d τ : ℕ) (v : SurfaceVert3D d τ) :
    v ∈ (surfaceCode3D d τ).bulk ↔ 0 < v.2.2.val ∧ v.2.2.val < d := by
  simp [surfaceCode3D, surfaceBulk3D]

/-- Membership in `(surfaceCode3D d τ).boundary`. -/
theorem mem_surfaceBoundary3D_iff (d τ : ℕ) (v : SurfaceVert3D d τ) :
    v ∈ (surfaceCode3D d τ).boundary ↔ v.2.2.val = 0 ∨ v.2.2.val = d := by
  rw [DecodingGraph.mem_boundary_iff, mem_surfaceBulk3D_iff]
  have hv := v.2.2.isLt
  omega

/-- Every boundary node of `surfaceCode3D d τ` (`d ≥ 1`) has degree exactly `1`
(`main.tex`, L399–400, L1806). -/
theorem surfaceCode3D_boundary_degree_one {d τ : ℕ} (hd : 1 ≤ d) {v : SurfaceVert3D d τ}
    (hv : v ∈ (surfaceCode3D d τ).boundary) :
    (surfaceCode3D d τ).graph.degree v = 1 := by
  rw [mem_surfaceBoundary3D_iff] at hv
  rcases hv with h0 | htop
  · have hnb : (surfaceCode3D d τ).graph.neighborFinset v =
        {(v.1, v.2.1, ⟨1, by omega⟩)} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      simp only [surfaceCode3D, surfaceGraph3D, surfaceAdj3D, surfaceAdj2D]
      constructor
      · rintro (⟨h1, ⟨h2, h3 | h3⟩ | ⟨_, h3, _, _⟩⟩ | ⟨_, h3, _, _⟩)
        · exact Prod.ext h1.symm (Prod.ext h2.symm (Fin.ext (by simp; omega)))
        · omega
        · omega
        · omega
      · rintro rfl
        left
        exact ⟨rfl, Or.inl ⟨rfl, Or.inl (by simp [h0])⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  · have hnb : (surfaceCode3D d τ).graph.neighborFinset v =
        {(v.1, v.2.1, ⟨d - 1, by omega⟩)} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      simp only [surfaceCode3D, surfaceGraph3D, surfaceAdj3D, surfaceAdj2D]
      constructor
      · rintro (⟨h1, ⟨h2, h3 | h3⟩ | ⟨_, _, h3, _⟩⟩ | ⟨_, _, h3, _⟩)
        · have hw := w.2.2.isLt; omega
        · exact Prod.ext h1.symm (Prod.ext h2.symm (Fin.ext (by simp; omega)))
        · omega
        · omega
      · rintro rfl
        left
        exact ⟨rfl, Or.inl ⟨rfl, Or.inr (by simp [htop]; omega)⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Lift a 2D walk in sheet `t` to a walk in `surfaceCode3D d τ`. -/
def surfaceCode3DWalkOf2D (d τ : ℕ) (t : Fin τ) {u v : SurfaceVert2D d}
    (p : (surfaceCode2D d).graph.Walk u v) :
    (surfaceCode3D d τ).graph.Walk (t, u) (t, v) :=
  p.map ⟨fun x ↦ (t, x), fun h ↦ Or.inl ⟨rfl, h⟩⟩

/-- For `d ≥ 2`, `surfaceCode3D d τ` is connected (assuming `τ ≥ 1`). -/
theorem surfaceCode3D_connected {d τ : ℕ} (hd : 2 ≤ d) (hτ : 1 ≤ τ) :
    (surfaceCode3D d τ).graph.Connected := by
  have : Nonempty (SurfaceVert3D d τ) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have h2d := surfaceCode2D_connected hd
  have hvert : ∀ (t₁ t₂ : Fin τ),
      (surfaceCode3D d τ).graph.Reachable (t₁, ⟨0, by omega⟩, ⟨1, by omega⟩)
        (t₂, ⟨0, by omega⟩, ⟨1, by omega⟩) := by
    suffices h : ∀ k (t : Fin τ), t.val = k →
        (surfaceCode3D d τ).graph.Reachable (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
          (t, ⟨0, by omega⟩, ⟨1, by omega⟩) by
      intro t₁ t₂
      exact (h t₁.val t₁ rfl).symm.trans (h t₂.val t₂ rfl)
    intro k
    induction k with
    | zero =>
      intro t ht
      have hEq : t = ⟨0, by omega⟩ := Fin.ext ht
      rw [hEq]
    | succ k ih =>
      intro t ht
      have hlt : k < τ := by omega
      have hprev := ih ⟨k, hlt⟩ rfl
      have hadj : (surfaceCode3D d τ).graph.Adj (⟨k, hlt⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
          (t, ⟨0, by omega⟩, ⟨1, by omega⟩) :=
        Or.inr ⟨rfl, by simp, by simp; omega, Or.inl (by simp [ht])⟩
      exact hprev.trans hadj.reachable
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p₁⟩ := h2d u.2 (⟨0, by omega⟩, ⟨1, by omega⟩)
  obtain ⟨p₂⟩ := h2d (⟨0, by omega⟩, ⟨1, by omega⟩) v.2
  have h1 : (surfaceCode3D d τ).graph.Reachable u (u.1, ⟨0, by omega⟩, ⟨1, by omega⟩) :=
    ⟨surfaceCode3DWalkOf2D d τ u.1 p₁⟩
  have h3 : (surfaceCode3D d τ).graph.Reachable (v.1, ⟨0, by omega⟩, ⟨1, by omega⟩) v :=
    ⟨surfaceCode3DWalkOf2D d τ v.1 p₂⟩
  exact h1.trans ((hvert u.1 v.1).trans h3)

/-- Every vertex in `surfaceCode3D d τ` has graph distance at most `d / 2` to a boundary node. -/
theorem surfaceCode3D_exists_boundary_dist_le {d τ : ℕ} (v : SurfaceVert3D d τ) :
    ∃ b ∈ (surfaceCode3D d τ).boundary, (surfaceCode3D d τ).graph.dist v b ≤ d / 2 := by
  rcases v with ⟨t, r, c⟩
  by_cases hle : c.val ≤ d / 2
  · refine ⟨(t, r, ⟨0, Nat.succ_pos d⟩), ?_, ?_⟩
    · rw [mem_surfaceBoundary3D_iff]; left; rfl
    · obtain ⟨p, hp⟩ := walkLeft2D d r c.val c.isLt
      have hdist := (surfaceCode3D d τ).graph.dist_le (surfaceCode3DWalkOf2D d τ t p)
      have hlen : (surfaceCode3DWalkOf2D d τ t p).length = p.length :=
        SimpleGraph.Walk.length_map _ _
      rw [hlen, hp] at hdist
      have hc : (⟨c.val, c.isLt⟩ : Fin (d + 1)) = c := Fin.eta c c.isLt
      rw [hc] at hdist
      omega
  · refine ⟨(t, r, ⟨d, Nat.lt_succ_self d⟩), ?_, ?_⟩
    · rw [mem_surfaceBoundary3D_iff]; right; rfl
    · obtain ⟨p, hp⟩ := walkRight2D d r (d - c.val) c rfl
      have hdist := (surfaceCode3D d τ).graph.dist_le (surfaceCode3DWalkOf2D d τ t p)
      have hlen : (surfaceCode3DWalkOf2D d τ t p).length = p.length :=
        SimpleGraph.Walk.length_map _ _
      have hge : d - c.val ≤ d / 2 := by have := c.isLt; omega
      omega

/-- Total vertex count `N = τ d (d + 1)` of `surfaceCode3D d τ`. -/
theorem card_surfaceVert3D (d τ : ℕ) :
    Fintype.card (SurfaceVert3D d τ) = τ * (d * (d + 1)) := by
  simp

/-- Unique node ID assignment for `surfaceCode3D d τ`: east boundary `[0, τ d)`, west boundary
`[τ d, 2 τ d)`, bulk `[2 τ d, τ d (d + 1))` (matching `main.tex`, Figure 2(a): for `d = τ = 3`,
boundary IDs are `0..17` and bulk IDs are `18..35`, with node `0 = (0, 0, d)`, node `17` at
`(τ - 1, d - 1, 0)`, and timelike edge `18--19` between `(0, 0, 1)` and `(1, 0, 1)`). -/
@[expose] def surfaceNodeId3D (d τ : ℕ) (v : SurfaceVert3D d τ) : ℕ :=
  if v.2.2.val = d then d * v.1.val + v.2.1.val
  else if v.2.2.val = 0 then τ * d + (d * v.1.val + v.2.1.val)
  else 2 * (τ * d) + τ * ((d - 1) * v.2.1.val + (v.2.2.val - 1)) + v.1.val

/-- `surfaceNodeId3D d τ` is injective. -/
theorem surfaceNodeId3D_injective (d τ : ℕ) : Function.Injective (surfaceNodeId3D d τ) := by
  intro u v huv
  unfold surfaceNodeId3D at huv
  have hu0 := u.1.isLt; have hu1 := u.2.1.isLt; have hu2 := u.2.2.isLt
  have hv0 := v.1.isLt; have hv1 := v.2.1.isLt; have hv2 := v.2.2.isLt
  have hd_pos : 0 < d := by omega
  have hτ_pos : 0 < τ := by omega
  have hub1 : d * u.1.val + u.2.1.val < τ * d := by
    calc d * u.1.val + u.2.1.val < d * u.1.val + d := by omega
    _ = (u.1.val + 1) * d := by ring
    _ ≤ τ * d := Nat.mul_le_mul_right d (by omega)
  have hvb1 : d * v.1.val + v.2.1.val < τ * d := by
    calc d * v.1.val + v.2.1.val < d * v.1.val + d := by omega
    _ = (v.1.val + 1) * d := by ring
    _ ≤ τ * d := Nat.mul_le_mul_right d (by omega)
  by_cases hud : u.2.2.val = d <;> by_cases hvd : v.2.2.val = d
  · simp only [hud, hvd, ↓reduceIte] at huv
    have ht : u.1.val = v.1.val := by
      have hdiv := congrArg (· / d) huv
      rw [Nat.mul_add_div hd_pos, Nat.mul_add_div hd_pos,
        Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hv1] at hdiv
      omega
    have hr : u.2.1.val = v.2.1.val := by rw [ht] at huv; omega
    exact Prod.ext (Fin.ext ht) (Prod.ext (Fin.ext hr) (Fin.ext (by omega)))
  · simp only [hud, hvd, ↓reduceIte] at huv
    split_ifs at huv <;> omega
  · simp only [hud, hvd, ↓reduceIte] at huv
    split_ifs at huv <;> omega
  · simp only [hud, hvd, ↓reduceIte] at huv
    by_cases huc0 : u.2.2.val = 0 <;> by_cases hvc0 : v.2.2.val = 0
    · simp only [huc0, hvc0, ↓reduceIte] at huv
      have hq : d * u.1.val + u.2.1.val = d * v.1.val + v.2.1.val := by omega
      have ht : u.1.val = v.1.val := by
        have hdiv := congrArg (· / d) hq
        rw [Nat.mul_add_div hd_pos, Nat.mul_add_div hd_pos,
          Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hv1] at hdiv
        omega
      have hr : u.2.1.val = v.2.1.val := by rw [ht] at hq; omega
      exact Prod.ext (Fin.ext ht) (Prod.ext (Fin.ext hr) (Fin.ext (by omega)))
    · simp only [huc0, hvc0, ↓reduceIte] at huv
      omega
    · simp only [huc0, hvc0, ↓reduceIte] at huv
      omega
    · simp only [huc0, hvc0, ↓reduceIte] at huv
      have hq : τ * ((d - 1) * u.2.1.val + (u.2.2.val - 1)) + u.1.val =
          τ * ((d - 1) * v.2.1.val + (v.2.2.val - 1)) + v.1.val := by omega
      have hrc : (d - 1) * u.2.1.val + (u.2.2.val - 1) =
          (d - 1) * v.2.1.val + (v.2.2.val - 1) := by
        have hdiv := congrArg (· / τ) hq
        rw [Nat.mul_add_div hτ_pos, Nat.mul_add_div hτ_pos,
          Nat.div_eq_of_lt hu0, Nat.div_eq_of_lt hv0] at hdiv
        omega
      have ht : u.1.val = v.1.val := by rw [hrc] at hq; omega
      have hd1 : 0 < d - 1 := by omega
      have hur : u.2.2.val - 1 < d - 1 := by omega
      have hvr : v.2.2.val - 1 < d - 1 := by omega
      have hr : u.2.1.val = v.2.1.val := by
        have hdiv := congrArg (· / (d - 1)) hrc
        rw [Nat.mul_add_div hd1, Nat.mul_add_div hd1,
          Nat.div_eq_of_lt hur, Nat.div_eq_of_lt hvr] at hdiv
        omega
      have hc : u.2.2.val = v.2.2.val := by rw [hr] at hrc; omega
      exact Prod.ext (Fin.ext ht) (Prod.ext (Fin.ext hr) (Fin.ext hc))

/-- Signalee routing for `surfaceCode3D d τ` (`main.tex`, L1279–1285): neighbour below (`t - 1`),
else east (`c + 1`), else north (`r - 1`), else `none` (controller at `(0, 0, d)`). -/
def surfaceSignalee3D (d τ : ℕ) (v : SurfaceVert3D d τ) : Option (SurfaceVert3D d τ) :=
  if ht : 0 < v.1.val then some (⟨v.1.val - 1, by omega⟩, v.2)
  else if hc : v.2.2.val < d then some (v.1, v.2.1, ⟨v.2.2.val + 1, by omega⟩)
  else if hr : 0 < v.2.1.val then some (v.1, ⟨v.2.1.val - 1, by omega⟩, v.2.2)
  else none

/-- Hop distance from the controller on `surfaceCode3D d τ`: `1 + t + r + (d - c)`. -/
def surfaceHop3D (d τ : ℕ) (v : SurfaceVert3D d τ) : ℕ :=
  1 + v.1.val + v.2.1.val + (d - v.2.2.val)

/-- Strictly local decoding graph structure for the 3D surface code (`d ≥ 1`, `τ ≥ 1`). -/
def surfaceCode3DLocal (d τ : ℕ) (hd : 1 ≤ d) (hτ : 1 ≤ τ) :
    LocalDecodingGraph (SurfaceVert3D d τ) where
  graph := (surfaceCode3D d τ).graph
  bulk := (surfaceCode3D d τ).bulk
  nodeId := surfaceNodeId3D d τ
  nodeId_injective := surfaceNodeId3D_injective d τ
  boundary_lt_bulk := by
    intro b u hb hu
    rw [mem_surfaceBulk3D_iff] at hb hu
    unfold surfaceNodeId3D
    have hb0 := b.1.isLt; have hb1 := b.2.1.isLt; have hb2 := b.2.2.isLt
    have hbd : d * b.1.val + b.2.1.val < τ * d := by
      calc d * b.1.val + b.2.1.val < d * b.1.val + d := by omega
      _ = (b.1.val + 1) * d := by ring
      _ ≤ τ * d := Nat.mul_le_mul_right d (by omega)
    split_ifs <;> omega
  rootNode := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨d, by omega⟩)
  rootNode_id := by simp [surfaceNodeId3D]
  signalee := surfaceSignalee3D d τ
  signalee_root := by simp [surfaceSignalee3D]
  signalee_ne_root := by
    intro v hne
    unfold surfaceSignalee3D
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · rfl
    · exfalso
      apply hne
      have hv2 := v.2.2.isLt
      exact Prod.ext (Fin.ext (by simp; omega))
        (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
  hop := surfaceHop3D d τ
  hop_root := by simp [surfaceHop3D]
  hop_signalee := by
    intro v u h
    unfold surfaceSignalee3D at h
    split_ifs at h with h1 h2 h3
    · cases h; simp only [surfaceHop3D]; omega
    · cases h; simp only [surfaceHop3D]; omega
    · cases h; simp only [surfaceHop3D]; omega
  span := τ + 2 * d - 1
  hop_le_span := by
    intro v
    have hv0 := v.1.isLt; have hv1 := v.2.1.isLt
    simp only [surfaceHop3D]
    omega
  exists_hop_eq_span := by
    refine ⟨(⟨τ - 1, by omega⟩, ⟨d - 1, by omega⟩, ⟨0, by omega⟩), ?_⟩
    simp only [surfaceHop3D]
    omega
  hop_adj_le := by
    intro u v hadj
    simp only [surfaceCode3D, surfaceGraph3D, surfaceAdj3D, surfaceAdj2D] at hadj
    simp only [surfaceHop3D]
    have hu2 := u.2.2.isLt; have hv2 := v.2.2.isLt
    rcases hadj with ⟨h1, ⟨h2, h3 | h3⟩ | ⟨h2, _, _, h4 | h4⟩⟩ | ⟨h1, _, _, h4 | h4⟩
    · rw [h1, h2]; omega
    · rw [h1, h2]; omega
    · rw [h1, h2]; omega
    · rw [h1, h2]; omega
    · rw [h1]; omega
    · rw [h1]; omega

/-- The underlying decoding graph of `surfaceCode3DLocal d τ hd hτ` is `surfaceCode3D d τ`. -/
@[simp]
theorem surfaceCode3DLocal_toDecodingGraph (d τ : ℕ) (hd : 1 ≤ d) (hτ : 1 ≤ τ) :
    (surfaceCode3DLocal d τ hd hτ).toDecodingGraph = surfaceCode3D d τ := by
  unfold surfaceCode3DLocal
  rfl

/-- `span` of `surfaceCode3DLocal d τ` equals `τ + 2 * d - 1`. -/
@[simp]
theorem surfaceCode3DLocal_span (d τ : ℕ) (hd : 1 ≤ d) (hτ : 1 ≤ τ) :
    (surfaceCode3DLocal d τ hd hτ).span = τ + 2 * d - 1 := by
  unfold surfaceCode3DLocal; rfl

/-- `nodeId` of `surfaceCode3DLocal d τ` equals `surfaceNodeId3D d τ`. -/
@[simp]
theorem surfaceCode3DLocal_nodeId (d τ : ℕ) (hd : 1 ≤ d) (hτ : 1 ≤ τ) (v : SurfaceVert3D d τ) :
    (surfaceCode3DLocal d τ hd hτ).nodeId v = surfaceNodeId3D d τ v := by
  unfold surfaceCode3DLocal; rfl

/-- `hop` of `surfaceCode3DLocal d τ` equals `1 + t + r + (d - c)`. -/
@[simp]
theorem surfaceCode3DLocal_hop (d τ : ℕ) (hd : 1 ≤ d) (hτ : 1 ≤ τ) (v : SurfaceVert3D d τ) :
    (surfaceCode3DLocal d τ hd hτ).hop v = 1 + v.1.val + v.2.1.val + (d - v.2.2.val) := by
  unfold surfaceCode3DLocal surfaceHop3D; rfl

instance instDecidableRelSurfaceCode3DLocal (d τ : ℕ) (hd : 1 ≤ d) (hτ : 1 ≤ τ) :
    DecidableRel (surfaceCode3DLocal d τ hd hτ).toIndexedDecodingGraph.graph.Adj :=
  fun u v ↦ decidable_of_iff ((surfaceCode3D d τ).graph.Adj u v) (by
    rw [show (surfaceCode3DLocal d τ hd hτ).toIndexedDecodingGraph.graph =
      (surfaceCode3D d τ).graph from
      congrArg DecodingGraph.graph (surfaceCode3DLocal_toDecodingGraph d τ hd hτ)])

/-- In `surfaceCode3DLocal d τ`, the unique node achieving maximum hop distance
`span = τ + 2d - 1` is the boundary node `(τ - 1, d - 1, 0)` (node 17 in `main.tex`, Fig. 2(a)
for `d = τ = 3`). -/
theorem surfaceCode3DLocal_hop_eq_span_iff (d τ : ℕ) (hd : 1 ≤ d) (hτ : 1 ≤ τ)
    (v : SurfaceVert3D d τ) :
    (surfaceCode3DLocal d τ hd hτ).hop v = (surfaceCode3DLocal d τ hd hτ).span ↔
      v = (⟨τ - 1, by omega⟩, ⟨d - 1, by omega⟩, ⟨0, by omega⟩) := by
  simp only [surfaceCode3DLocal, surfaceHop3D]
  have hv0 := v.1.isLt; have hv1 := v.2.1.isLt; have hv2 := v.2.2.isLt
  constructor
  · intro h
    exact Prod.ext (Fin.ext (by simp; omega))
      (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by change v.2.2.val = 0; omega)))
  · rintro rfl; simp; omega

end SurfaceCode3D

end Papers.arxiv_2305_18534
