module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.LatentProjection
public import Papers.arxiv_2309_06053.Defs
public import Papers.arxiv_2309_06053.Preservation

/-!
# Iterative Graph Expansion State, Working Graphs, and Algorithms 1 and 3

This module formalizes the graph-expansion state representation, working graphs, recursive
`Algorithm 3` (`alg:confound-select-recursion`), priority-queue `Algorithm 1`
(`alg:confound-select`), and priority invariance (`confounderSelectQueue_eq_graphExpandRec`) for
`arXiv:2309.06053` (*Confounder selection via iterative graph expansion* by F. Richard Guo and
Qingyuan Zhao) on `Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main declarations

- `ExpansionState`, `SBar`, `byGraph`, `unblockedPairGraph`, `uncertainPairGraph`,
  `offDiagSym2Finset`, `uncertainEdges`,
  `nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable`,
  `unblockedPairGraph_reachable_of_sameDistrict_latentProjection`,
  `unblockedPairGraph_reachable_of_sameDistrict_of_bn_blocked`,
- `edgeSlack`, `graphExpandRec`, `graphExpandRecLiteral`, `confounderSelectQueue`,
  `confounderSelectQueue_eq_graphExpandRec`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

/-! ### Expansion states and working undirected graphs -/

section ExpansionGraphs

/-- State `(S, B_y, B_n)` of iterative graph expansion over vertex type `V`: working adjustment set
`S`, fixed solid bidirected edges `B_y`, and blocked or absent edges `B_n`. -/
@[ext]
structure ExpansionState (V : Type*) where
  /-- Current working adjustment set. -/
  S : Finset V
  /-- Bidirected edges retained as unexpandable (`\mathcal{B}_y`). -/
  B_y : Finset (Sym2 V)
  /-- Bidirected edges known to be absent or blocked (`\mathcal{B}_n`). -/
  B_n : Finset (Sym2 V)

/-- Extended working vertex set `\bar{S} := S ∪ {X, Y}` as a `Finset V`. -/
def SBar {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) : Finset V :=
  insert X (insert Y st.S)
lemma SBar_def {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    SBar X Y st = insert X (insert Y st.S) := by rfl
@[simp, grind =] theorem mem_SBar_iff {V : Type*} [DecidableEq V] {X Y z : V}
    {st : ExpansionState V} : z ∈ SBar X Y st ↔ z = X ∨ z = Y ∨ z ∈ st.S := by simp [SBar]
theorem left_mem_SBar {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    X ∈ SBar X Y st := by simp
theorem right_mem_SBar {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    Y ∈ SBar X Y st := by simp
theorem subset_SBar {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    st.S ⊆ SBar X Y st := fun _ hz ↦ mem_SBar_iff.mpr (.inr (.inr hz))
theorem coe_SBar {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    (SBar X Y st : Set V) = (st.S : Set V) ∪ ({X, Y} : Set V) := by
  ext z; simp only [Finset.mem_coe, mem_SBar_iff, mem_union, mem_insert_iff, mem_singleton_iff]
  tauto
theorem SBar_mono {V : Type*} [DecidableEq V] (X Y : V) {st₁ st₂ : ExpansionState V}
    (h : st₁.S ⊆ st₂.S) : SBar X Y st₁ ⊆ SBar X Y st₂ := fun _ hz ↦ by
  rcases mem_SBar_iff.mp hz with rfl | rfl | hzS <;>
    [simp; simp; exact mem_SBar_iff.mpr (.inr (.inr (h hzS)))]

/-- Undirected graph on `V` retaining solid bidirected edges `st.B_y` inside `SBar X Y st`. -/
def byGraph {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) : SimpleGraph V :=
  ⟨fun u v ↦ u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∈ st.B_y,
    ⟨fun _ _ ⟨hne, hu, hv, h⟩ ↦ ⟨hne.symm, hv, hu, by rwa [Sym2.eq_swap]⟩⟩,
    ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩
lemma byGraph_def {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    byGraph X Y st = ⟨fun u v ↦ u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∈ st.B_y,
      ⟨fun _ _ ⟨hne, hu, hv, h⟩ ↦ ⟨hne.symm, hv, hu, by rwa [Sym2.eq_swap]⟩⟩,
      ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩ := by rfl
@[simp, grind =] theorem byGraph_adj {V : Type*} [DecidableEq V] {X Y : V}
    {st : ExpansionState V} {u v : V} : (byGraph X Y st).Adj u v ↔
      u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∈ st.B_y := by rfl

/-- Undirected graph `(\bar{S} × \bar{S}) \ \mathcal{B}_n` of pairs in `SBar X Y st` outside
`st.B_n`. -/
def unblockedPairGraph {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    SimpleGraph V :=
  ⟨fun u v ↦ u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∉ st.B_n,
    ⟨fun _ _ ⟨hne, hu, hv, h⟩ ↦ ⟨hne.symm, hv, hu, by rwa [Sym2.eq_swap]⟩⟩,
    ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩
lemma unblockedPairGraph_def {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    unblockedPairGraph X Y st =
      ⟨fun u v ↦ u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∉ st.B_n,
        ⟨fun _ _ ⟨hne, hu, hv, h⟩ ↦ ⟨hne.symm, hv, hu, by rwa [Sym2.eq_swap]⟩⟩,
        ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩ := by rfl
@[simp, grind =] theorem unblockedPairGraph_adj {V : Type*} [DecidableEq V] {X Y : V}
    {st : ExpansionState V} {u v : V} : (unblockedPairGraph X Y st).Adj u v ↔
      u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∉ st.B_n := by rfl

/-- Undirected graph `\mathcal{B}_u` of uncertain pairs in `SBar X Y st` outside `st.B_y` and
`st.B_n`. -/
def uncertainPairGraph {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    SimpleGraph V :=
  ⟨fun u v ↦ u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∉ st.B_y ∧ s(u, v) ∉ st.B_n,
    ⟨fun _ _ ⟨hne, hu, hv, hy, hn⟩ ↦
      ⟨hne.symm, hv, hu, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩⟩,
    ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩
lemma uncertainPairGraph_def {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    uncertainPairGraph X Y st = ⟨fun u v ↦ u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧
      s(u, v) ∉ st.B_y ∧ s(u, v) ∉ st.B_n, ⟨fun _ _ ⟨hne, hu, hv, hy, hn⟩ ↦
        ⟨hne.symm, hv, hu, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩⟩,
      ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩ := by rfl
@[simp, grind =] theorem uncertainPairGraph_adj {V : Type*} [DecidableEq V] {X Y : V}
    {st : ExpansionState V} {u v : V} : (uncertainPairGraph X Y st).Adj u v ↔
      u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∉ st.B_y ∧ s(u, v) ∉ st.B_n := by rfl

/-- Finset of all non-diagonal unordered pairs `s(u, v)` (`u ≠ v`) in `V`. -/
def offDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  (Finset.univ : Finset V).offDiag.image (fun p ↦ s(p.1, p.2))
lemma offDiagSym2Finset_def {V : Type*} [Fintype V] [DecidableEq V] :
    (offDiagSym2Finset : Finset (Sym2 V)) =
      (Finset.univ : Finset V).offDiag.image (fun p ↦ s(p.1, p.2)) := by rfl
@[simp, grind =] theorem mem_offDiagSym2Finset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} : s(u, v) ∈ (offDiagSym2Finset : Finset (Sym2 V)) ↔ u ≠ v := by
  simp only [offDiagSym2Finset, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and,
    Sym2.eq_iff]
  exact ⟨fun ⟨⟨a, b⟩, hab, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hab)
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hab.symm), fun h ↦ ⟨(u, v), h, .inl ⟨rfl, rfl⟩⟩⟩

/-- Finset of uncertain unordered pairs `s(u, v)` inside `SBar X Y st` outside `st.B_y ∪ st.B_n`.
-/
def uncertainEdges {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    Finset (Sym2 V) :=
  ((SBar X Y st).offDiag.image (fun p ↦ s(p.1, p.2))) \ (st.B_y ∪ st.B_n)
lemma uncertainEdges_def {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    uncertainEdges X Y st =
      ((SBar X Y st).offDiag.image (fun p ↦ s(p.1, p.2))) \ (st.B_y ∪ st.B_n) := by rfl
@[simp, grind =] theorem mem_uncertainEdges_mk_iff {V : Type*} [DecidableEq V] {X Y : V}
    {st : ExpansionState V} {u v : V} : s(u, v) ∈ uncertainEdges X Y st ↔
      u ≠ v ∧ u ∈ SBar X Y st ∧ v ∈ SBar X Y st ∧ s(u, v) ∉ st.B_y ∧ s(u, v) ∉ st.B_n := by
  simp only [uncertainEdges, Finset.mem_sdiff, Finset.mem_image, Finset.mem_offDiag,
    Finset.mem_union, not_or, Sym2.eq_iff]
  refine ⟨?_, fun ⟨hne, hu, hv, hy, hn⟩ ↦ ⟨⟨(u, v), ⟨hu, hv, hne⟩, .inl ⟨rfl, rfl⟩⟩, hy, hn⟩⟩
  rintro ⟨⟨_, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hy, hn⟩ <;>
    [exact ⟨hab, ha, hb, hy, hn⟩; exact ⟨hab.symm, hb, ha, hy, hn⟩]

theorem mem_uncertainEdges_iff_uncertainPairGraph_adj {V : Type*} [DecidableEq V] {X Y : V}
    {st : ExpansionState V} {u v : V} :
    s(u, v) ∈ uncertainEdges X Y st ↔ (uncertainPairGraph X Y st).Adj u v := by
  rw [mem_uncertainEdges_mk_iff, uncertainPairGraph_adj]
theorem ne_of_mem_uncertainEdges {V : Type*} [DecidableEq V] {X Y : V} {st : ExpansionState V}
    {u v : V} (h : s(u, v) ∈ uncertainEdges X Y st) : u ≠ v := (mem_uncertainEdges_mk_iff.mp h).1
theorem uncertainEdges_subset_offDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : V) (st : ExpansionState V) :
    uncertainEdges X Y st ⊆ offDiagSym2Finset \ (st.B_y ∪ st.B_n) := by
  intro e he; rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
  obtain ⟨hne, _, _, hy, hn⟩ := mem_uncertainEdges_mk_iff.mp he
  exact Finset.mem_sdiff.mpr ⟨mem_offDiagSym2Finset_iff.mpr hne, by simp [hy, hn]⟩
theorem byGraph_le_unblockedPairGraph_of_disjoint {V : Type*} [DecidableEq V] {X Y : V}
    {st : ExpansionState V} (hdisj : Disjoint st.B_y st.B_n) :
    byGraph X Y st ≤ unblockedPairGraph X Y st :=
  fun _ _ ⟨hne, hu, hv, hy⟩ ↦ ⟨hne, hu, hv, Finset.disjoint_left.mp hdisj hy⟩

/-- If `X` and `Y` are not connected in `byGraph X Y st` yet remain connected in
`unblockedPairGraph X Y st`, then `uncertainEdges X Y st` is nonempty. -/
theorem nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable
    {V : Type*} [DecidableEq V] {X Y : V} {st : ExpansionState V}
    (hnby : ¬ (byGraph X Y st).Reachable X Y)
    (hunb : (unblockedPairGraph X Y st).Reachable X Y) : (uncertainEdges X Y st).Nonempty := by
  classical
  by_contra hnone; rw [Finset.not_nonempty_iff_eq_empty] at hnone
  exact hnby (hunb.mono' fun u v huv ↦ by
    obtain ⟨hne, hu, hv, hn⟩ := unblockedPairGraph_adj.mp huv
    exact ⟨hne, hu, hv, by_contra fun hy ↦
      Finset.notMem_empty _ (hnone ▸ mem_uncertainEdges_mk_iff.mpr ⟨hne, hu, hv, hy, hn⟩)⟩)

/-- Bridge to latent-projection districts: if every pair in `st.B_n` is absent from the bidirected
edges of `G.latentProjection (SBar X Y st : Set V)`, then `SameDistrict` in that projection implies
reachability in `unblockedPairGraph X Y st`. -/
theorem unblockedPairGraph_reachable_of_sameDistrict_latentProjection {V : Type*} [DecidableEq V]
    {G : DirectedMixedGraph V} {X Y : V} {st : ExpansionState V}
    (hbn : ∀ a b : (SBar X Y st : Set V),
      (G.latentProjection (SBar X Y st : Set V)).bidirected.Adj a b → s(a.1, b.1) ∉ st.B_n)
    (hsd : (G.latentProjection (SBar X Y st : Set V)).SameDistrict
      ⟨X, left_mem_SBar X Y st⟩ ⟨Y, right_mem_SBar X Y st⟩) :
    (unblockedPairGraph X Y st).Reachable X Y := by
  have hrec : ∀ a b : (SBar X Y st : Set V),
      ReflTransGen (G.latentProjection (SBar X Y st : Set V)).bidirected.Adj a b →
      (unblockedPairGraph X Y st).Reachable a.1 b.1 := by
    intro a b hab
    induction hab with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail c d _ hcd ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (unblockedPairGraph_adj.mpr
        ⟨fun h ↦ hcd.ne (Subtype.ext h), c.2, d.2, hbn c d hcd⟩))
  exact hrec _ _ (sameDistrict_iff.mp hsd)

/-- Soundness form of the district bridge via `HasConfArcConn` and `cor2_confArc_sdiff_iff`. -/
theorem unblockedPairGraph_reachable_of_sameDistrict_of_bn_blocked {V : Type*} [DecidableEq V]
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} {st : ExpansionState V}
    (hbn : ∀ u v : V, s(u, v) ∈ st.B_n → ¬ HasConfArcConn G u v ((SBar X Y st : Set V) \ {u, v}))
    (hsd : (G.latentProjection (SBar X Y st : Set V)).SameDistrict
      ⟨X, left_mem_SBar X Y st⟩ ⟨Y, right_mem_SBar X Y st⟩) :
    (unblockedPairGraph X Y st).Reachable X Y :=
  unblockedPairGraph_reachable_of_sameDistrict_latentProjection
    (fun a b hab hmem ↦ hbn a.1 b.1 hmem ((cor2_confArc_sdiff_iff hG a.2 b.2).mpr hab)) hsd

end ExpansionGraphs

/-! ### Recursive Algorithm 3, priority-queue Algorithm 1, and priority invariance -/

section Algorithms

/-- Well-founded slack measure counting unordered pairs of distinct vertices not yet committed to
`st.B_y ∪ st.B_n`. -/
def edgeSlack {V : Type*} [Fintype V] [DecidableEq V] (st : ExpansionState V) : ℕ :=
  (offDiagSym2Finset (V := V) \ (st.B_y ∪ st.B_n)).card
lemma edgeSlack_def {V : Type*} [Fintype V] [DecidableEq V] (st : ExpansionState V) :
    edgeSlack st = (offDiagSym2Finset (V := V) \ (st.B_y ∪ st.B_n)).card := by rfl

private lemma edgeSlack_lt_of_union {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {st : ExpansionState V} {π : Sym2 V} (hπ : π ∈ uncertainEdges X Y st)
    {S' : Finset V} {B_y' B_n' : Finset (Sym2 V)}
    (hsub : st.B_y ∪ st.B_n ⊆ B_y' ∪ B_n') (hmem : π ∈ B_y' ∪ B_n') :
    edgeSlack ⟨S', B_y', B_n'⟩ < edgeSlack st :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset_sdiff Subset.rfl hsub, fun heq ↦
      ((Finset.mem_sdiff.mp (heq ▸ uncertainEdges_subset_offDiagSym2Finset X Y st hπ)).2
        hmem)⟩)

theorem edgeSlack_insert_bn_lt {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {st : ExpansionState V} {π : Sym2 V} (hπ : π ∈ uncertainEdges X Y st) (S' : Finset V) :
    edgeSlack ⟨S', st.B_y, insert π st.B_n⟩ < edgeSlack st :=
  edgeSlack_lt_of_union hπ (Finset.union_subset_union_right (Finset.subset_insert _ _))
    (Finset.mem_union_right _ (Finset.mem_insert_self _ _))

theorem edgeSlack_insert_by_lt {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {st : ExpansionState V} {π : Sym2 V} (hπ : π ∈ uncertainEdges X Y st) (S' : Finset V) :
    edgeSlack ⟨S', insert π st.B_y, st.B_n⟩ < edgeSlack st :=
  edgeSlack_lt_of_union hπ (Finset.union_subset_union_left (Finset.subset_insert _ _))
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _))

private lemma mem_foldl_union_iff {α : Type*} [DecidableEq α] (l : List (Finset α))
    (s₀ : Finset α) (x : α) : x ∈ l.foldl (· ∪ ·) s₀ ↔ x ∈ s₀ ∨ ∃ s ∈ l, x ∈ s := by
  induction l generalizing s₀ with
  | nil => simp
  | cons _ _ ih => simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]; tauto

private def condSetRepaired {V : Type*} [DecidableEq V] (X Y A B : V)
    (st : ExpansionState V) : Finset V := ((SBar X Y st).erase A).erase B
private def condSetLiteral {V : Type*} [DecidableEq V] (A B : V) (st : ExpansionState V) :
    Finset V := (st.S.erase A).erase B

private def expandChildren {V : Type*} [DecidableEq V]
    (condSet : V → V → ExpansionState V → Finset V) {X Y : V}
    (selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V)
    (findPrimary : V → V → Finset V → List (Finset V))
    (st : ExpansionState V) (h : (uncertainEdges X Y st).Nonempty) : List (ExpansionState V) :=
  let e := selectEdge st h; let π := s(e.1, e.2)
  let L := findPrimary e.1 e.2 (condSet e.1 e.2 st)
  if (∅ : Finset V) ∈ L then [⟨st.S, st.B_y, insert π st.B_n⟩]
  else (L.map fun C ↦ ⟨st.S ∪ C, st.B_y, insert π st.B_n⟩) ++ [⟨st.S, insert π st.B_y, st.B_n⟩]

private lemma exists_mem_expandChildren_iff {V : Type*} [DecidableEq V]
    {condSet : V → V → ExpansionState V → Finset V} {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    {findPrimary : V → V → Finset V → List (Finset V)}
    {st : ExpansionState V} {h : (uncertainEdges X Y st).Nonempty} {P : ExpansionState V → Prop} :
    (∃ c ∈ expandChildren condSet selectEdge findPrimary st h, P c) ↔
      let e := selectEdge st h; let π := s(e.1, e.2)
      let L := findPrimary e.1 e.2 (condSet e.1 e.2 st)
      if (∅ : Finset V) ∈ L then P ⟨st.S, st.B_y, insert π st.B_n⟩
      else (∃ C ∈ L, P ⟨st.S ∪ C, st.B_y, insert π st.B_n⟩) ∨
        P ⟨st.S, insert π st.B_y, st.B_n⟩ := by
  dsimp only [expandChildren]; split_ifs with h0 <;> simp

private lemma edgeSlack_lt_of_mem_expandChildren {V : Type*} [Fintype V] [DecidableEq V]
    {condSet : V → V → ExpansionState V → Finset V} {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)} {st c : ExpansionState V}
    {h : (uncertainEdges X Y st).Nonempty}
    (hc : c ∈ expandChildren condSet selectEdge findPrimary st h) : edgeSlack c < edgeSlack st := by
  dsimp only [expandChildren] at hc; split_ifs at hc
  · simp only [List.mem_singleton] at hc; subst hc; exact edgeSlack_insert_bn_lt (hSelect st h) st.S
  · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ⟨C, _, rfl⟩ | rfl <;>
      [exact edgeSlack_insert_bn_lt (hSelect st h) (st.S ∪ C);
       exact edgeSlack_insert_by_lt (hSelect st h) st.S]

private lemma subset_of_mem_expandChildren {V : Type*} [DecidableEq V]
    {condSet : V → V → ExpansionState V → Finset V} {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    {findPrimary : V → V → Finset V → List (Finset V)} {st c : ExpansionState V}
    {h : (uncertainEdges X Y st).Nonempty}
    (hc : c ∈ expandChildren condSet selectEdge findPrimary st h) : st.S ⊆ c.S := by
  dsimp only [expandChildren] at hc; split_ifs at hc
  · simp only [List.mem_singleton] at hc; subst hc; exact Subset.rfl
  · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ⟨C, _, rfl⟩ | rfl <;> [exact Finset.subset_union_left; exact Subset.rfl]

private noncomputable def graphExpandRecGen {V : Type*} [Fintype V] [DecidableEq V]
    (condSet : V → V → ExpansionState V → Finset V) (X Y : V)
    (selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V)
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (findPrimary : V → V → Finset V → List (Finset V))
    (st : ExpansionState V) : Finset (Finset V) := by
  classical
  exact if hby : (byGraph X Y st).Reachable X Y then ∅
  else if hunb : ¬ (unblockedPairGraph X Y st).Reachable X Y then {st.S}
  else
    let h := nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable
      hby (not_not.mp hunb)
    ((expandChildren condSet selectEdge findPrimary st h).attach.map fun ⟨c, _⟩ ↦
      graphExpandRecGen condSet X Y selectEdge hSelect findPrimary c).foldl (· ∪ ·) ∅
termination_by edgeSlack st
decreasing_by exact edgeSlack_lt_of_mem_expandChildren hSelect (by assumption)

private lemma mem_graphExpandRecGen_iff {V : Type*} [Fintype V] [DecidableEq V]
    {condSet : V → V → ExpansionState V → Finset V} {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)} {st : ExpansionState V} {S : Finset V} :
    S ∈ graphExpandRecGen condSet X Y selectEdge hSelect findPrimary st ↔
      (¬ (byGraph X Y st).Reachable X Y ∧
        ((¬ (unblockedPairGraph X Y st).Reachable X Y ∧ S = st.S) ∨
          (∃ h : (uncertainEdges X Y st).Nonempty, (unblockedPairGraph X Y st).Reachable X Y ∧
            ∃ c ∈ expandChildren condSet selectEdge findPrimary st h,
              S ∈ graphExpandRecGen condSet X Y selectEdge hSelect findPrimary c))) := by
  classical
  conv_lhs => rw [graphExpandRecGen]; dsimp only
  by_cases hby : (byGraph X Y st).Reachable X Y
  · simp [hby]
  · simp only [hby, ↓reduceDIte, not_false_eq_true, true_and]
    by_cases hunb : ¬ (unblockedPairGraph X Y st).Reachable X Y
    · simp [hunb]
    · have hunb' := not_not.mp hunb
      have hne := nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable
        hby hunb'
      simp only [hunb, ↓reduceDIte, false_and, false_or, mem_foldl_union_iff,
        Finset.notMem_empty, List.mem_map, List.mem_attach, true_and, false_or]
      exact ⟨fun ⟨_, ⟨⟨c, hc⟩, rfl⟩, hS⟩ ↦ ⟨hne, hunb', c, hc, hS⟩,
        fun ⟨_, _, c, hc, hS⟩ ↦ ⟨_, ⟨⟨c, hc⟩, rfl⟩, hS⟩⟩

private lemma subset_of_mem_graphExpandRecGen {V : Type*} [Fintype V] [DecidableEq V]
    {condSet : V → V → ExpansionState V → Finset V} {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)} {st : ExpansionState V} {S : Finset V}
    (hS : S ∈ graphExpandRecGen condSet X Y selectEdge hSelect findPrimary st) : st.S ⊆ S := by
  suffices ∀ (n : ℕ) (st : ExpansionState V), edgeSlack st ≤ n →
      S ∈ graphExpandRecGen condSet X Y selectEdge hSelect findPrimary st → st.S ⊆ S from
    this (edgeSlack st) st le_rfl hS
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro st hle hmem
    rcases (mem_graphExpandRecGen_iff hSelect).mp hmem with ⟨_, ⟨_, rfl⟩ | ⟨_, _, c, hc, hcm⟩⟩
    · exact Subset.rfl
    · exact (subset_of_mem_expandChildren hc).trans
        (ih _ ((edgeSlack_lt_of_mem_expandChildren hSelect hc).trans_le hle) c le_rfl hcm)

/-- Repaired recursive confounder-selection algorithm (`Algorithm 3`), passing
`\bar{S} \ {A, B} = ((SBar X Y st).erase A).erase B` to `findPrimary`. -/
noncomputable def graphExpandRec {V : Type*} [Fintype V] [DecidableEq V] (X Y : V)
    (selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V)
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (findPrimary : V → V → Finset V → List (Finset V))
    (st : ExpansionState V) : Finset (Finset V) :=
  graphExpandRecGen (condSetRepaired X Y) X Y selectEdge hSelect findPrimary st

/-- Membership characterization of one step of `graphExpandRec`. -/
theorem mem_graphExpandRec_iff {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)} {st : ExpansionState V} {S : Finset V} :
    S ∈ graphExpandRec X Y selectEdge hSelect findPrimary st ↔
      (¬ (byGraph X Y st).Reachable X Y ∧
        ((¬ (unblockedPairGraph X Y st).Reachable X Y ∧ S = st.S) ∨
          (∃ h : (uncertainEdges X Y st).Nonempty, (unblockedPairGraph X Y st).Reachable X Y ∧
            let e := selectEdge st h; let π := s(e.1, e.2)
            let L := findPrimary e.1 e.2 (((SBar X Y st).erase e.1).erase e.2)
            if (∅ : Finset V) ∈ L then
              S ∈ graphExpandRec X Y selectEdge hSelect findPrimary ⟨st.S, st.B_y, insert π st.B_n⟩
            else
              (∃ C ∈ L, S ∈ graphExpandRec X Y selectEdge hSelect findPrimary
                ⟨st.S ∪ C, st.B_y, insert π st.B_n⟩) ∨
              S ∈ graphExpandRec X Y selectEdge hSelect findPrimary
                ⟨st.S, insert π st.B_y, st.B_n⟩))) := by
  rw [graphExpandRec, mem_graphExpandRecGen_iff hSelect]
  simp only [exists_mem_expandChildren_iff, condSetRepaired]; rfl

/-- Literal recursive algorithm (`alg:confound-select` / `alg:confound-select-recursion` without the
Erratum 2 fix), passing `st.S \ {A, B} = (st.S.erase A).erase B` to `findPrimary`. -/
noncomputable def graphExpandRecLiteral {V : Type*} [Fintype V] [DecidableEq V] (X Y : V)
    (selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V)
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (findPrimary : V → V → Finset V → List (Finset V))
    (st : ExpansionState V) : Finset (Finset V) :=
  graphExpandRecGen condSetLiteral X Y selectEdge hSelect findPrimary st

/-- Membership characterization of one step of `graphExpandRecLiteral`. -/
theorem mem_graphExpandRecLiteral_iff {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)} {st : ExpansionState V} {S : Finset V} :
    S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary st ↔
      (¬ (byGraph X Y st).Reachable X Y ∧
        ((¬ (unblockedPairGraph X Y st).Reachable X Y ∧ S = st.S) ∨
          (∃ h : (uncertainEdges X Y st).Nonempty, (unblockedPairGraph X Y st).Reachable X Y ∧
            let e := selectEdge st h; let π := s(e.1, e.2)
            let L := findPrimary e.1 e.2 ((st.S.erase e.1).erase e.2)
            if (∅ : Finset V) ∈ L then
              S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary
                ⟨st.S, st.B_y, insert π st.B_n⟩
            else
              (∃ C ∈ L, S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary
                ⟨st.S ∪ C, st.B_y, insert π st.B_n⟩) ∨
              S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary
                ⟨st.S, insert π st.B_y, st.B_n⟩))) := by
  rw [graphExpandRecLiteral, mem_graphExpandRecGen_iff hSelect]
  simp only [exists_mem_expandChildren_iff, condSetLiteral]; rfl

theorem subset_of_mem_graphExpandRecLiteral {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)} {st : ExpansionState V} {S : Finset V}
    (hS : S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary st) : st.S ⊆ S :=
  subset_of_mem_graphExpandRecGen hSelect hS

private def popMinLastAux {α : Type*} (priority : α → ℕ∞) : α → List α → α × List α
  | x, [] => (x, [])
  | x, y :: ys =>
    let pr := popMinLastAux priority y ys
    if priority x < priority pr.1 then (x, y :: ys) else (pr.1, x :: pr.2)

private lemma popMinLastAux_perm {α : Type*} (priority : α → ℕ∞) (x : α) (xs : List α) :
    ((popMinLastAux priority x xs).1 :: (popMinLastAux priority x xs).2).Perm (x :: xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [popMinLastAux]
    split_ifs
    · rfl
    · exact (List.Perm.swap _ _ _).trans ((ih y).cons x)

private def queueBase {V : Type*} [Fintype V]
    (findPrimary : V → V → Finset V → List (Finset V)) : ℕ :=
  2 + Finset.univ.sup (fun p : V × V × Finset V ↦ (findPrimary p.1 p.2.1 p.2.2).length)

private def queueMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (findPrimary : V → V → Finset V → List (Finset V)) (q : List (ExpansionState V)) : ℕ :=
  (q.map fun st ↦ (queueBase findPrimary) ^ edgeSlack st).sum

private lemma queueMeasure_popMinLastAux {V : Type*} [Fintype V] [DecidableEq V]
    (findPrimary : V → V → Finset V → List (Finset V)) (priority : ExpansionState V → ℕ∞)
    (x : ExpansionState V) (xs : List (ExpansionState V)) :
    (queueBase findPrimary) ^ edgeSlack (popMinLastAux priority x xs).1 +
      queueMeasure findPrimary (popMinLastAux priority x xs).2 =
    queueMeasure findPrimary (x :: xs) := by
  simpa [queueMeasure, List.map_cons, List.sum_cons] using
    ((popMinLastAux_perm priority x xs).map
      (fun c ↦ (queueBase findPrimary) ^ edgeSlack c)).sum_eq

private lemma expandChildren_measure_lt {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (findPrimary : V → V → Finset V → List (Finset V)) (st : ExpansionState V)
    (h : (uncertainEdges X Y st).Nonempty) :
    queueMeasure findPrimary (expandChildren (condSetRepaired X Y) selectEdge findPrimary st h) <
      (queueBase findPrimary) ^ edgeSlack st := by
  let M := queueBase findPrimary
  let ch := expandChildren (condSetRepaired X Y) selectEdge findPrimary st h
  have hM2 : 2 ≤ M := by simp [M, queueBase]
  have hlen : ch.length + 1 ≤ M := by
    dsimp only [ch, expandChildren]; split_ifs
    · simpa using hM2
    · have hsup := Finset.le_sup
        (f := fun p : V × V × Finset V ↦ (findPrimary p.1 p.2.1 p.2.2).length) (Finset.mem_univ
          ((selectEdge st h).1, (selectEdge st h).2,
            condSetRepaired X Y (selectEdge st h).1 (selectEdge st h).2 st))
      dsimp only [M, queueBase] at hsup ⊢; simp; omega
  obtain ⟨π, hπ⟩ := h
  have hpos : 0 < edgeSlack st :=
    Finset.card_pos.mpr ⟨π, uncertainEdges_subset_offDiagSym2Finset X Y st hπ⟩
  have h1 := List.sum_le_length_nsmul (ch.map fun c ↦ M ^ edgeSlack c) (M ^ (edgeSlack st - 1))
    fun y hy ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      exact Nat.pow_le_pow_right (by omega)
        (Nat.le_sub_one_of_lt (edgeSlack_lt_of_mem_expandChildren hSelect hc))
  rw [List.length_map, smul_eq_mul] at h1
  calc queueMeasure findPrimary ch ≤ ch.length * M ^ (edgeSlack st - 1) := h1
    _ < M * M ^ (edgeSlack st - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ = M ^ edgeSlack st := by rw [← pow_succ', Nat.sub_add_cancel hpos]

private noncomputable def confounderSelectQueueAux {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : V) (selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V)
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (findPrimary : V → V → Finset V → List (Finset V)) (priority : ExpansionState V → ℕ∞)
    (q : List (ExpansionState V)) (acc : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact match q with
  | [] => acc
  | x :: xs =>
    if hby : (byGraph X Y (popMinLastAux priority x xs).1).Reachable X Y then
      confounderSelectQueueAux X Y selectEdge hSelect findPrimary priority
        (popMinLastAux priority x xs).2 acc
    else if hunb : ¬ (unblockedPairGraph X Y (popMinLastAux priority x xs).1).Reachable X Y then
      confounderSelectQueueAux X Y selectEdge hSelect findPrimary priority
        (popMinLastAux priority x xs).2 (insert (popMinLastAux priority x xs).1.S acc)
    else
      let h := nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable
        hby (not_not.mp hunb)
      confounderSelectQueueAux X Y selectEdge hSelect findPrimary priority
        ((popMinLastAux priority x xs).2 ++ expandChildren (condSetRepaired X Y) selectEdge
          findPrimary (popMinLastAux priority x xs).1 h) acc
termination_by queueMeasure findPrimary q
decreasing_by
  all_goals
    have hsum := queueMeasure_popMinLastAux findPrimary priority x xs
    have hpos : 0 < (queueBase findPrimary) ^ edgeSlack (popMinLastAux priority x xs).1 :=
      Nat.pow_pos (by simp [queueBase])
    try omega
  have hch := expandChildren_measure_lt hSelect findPrimary (popMinLastAux priority x xs).1 h
  simp only [queueMeasure, List.map_append, List.sum_append] at hsum hch ⊢; omega

/-- Priority-queue confounder selection algorithm (`Algorithm 1` `alg:confound-select` with
repaired conditioning set `\bar{S} \ {A, B}`), parameterized by an arbitrary `priority` index
and using last-pushed minimum-priority tie-breaking. -/
noncomputable def confounderSelectQueue {V : Type*} [Fintype V] [DecidableEq V] (X Y : V)
    (selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V)
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (findPrimary : V → V → Finset V → List (Finset V))
    (priority : ExpansionState V → ℕ∞) : Finset (Finset V) :=
  confounderSelectQueueAux X Y selectEdge hSelect findPrimary priority [⟨∅, ∅, ∅⟩] ∅

private lemma mem_confounderSelectQueueAux_iff {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)} {priority : ExpansionState V → ℕ∞}
    (q : List (ExpansionState V)) (acc : Finset (Finset V)) (S : Finset V) :
    S ∈ confounderSelectQueueAux X Y selectEdge hSelect findPrimary priority q acc ↔
      S ∈ acc ∨ ∃ st ∈ q, S ∈ graphExpandRec X Y selectEdge hSelect findPrimary st := by
  classical
  suffices ∀ (n : ℕ) (q : List (ExpansionState V)) (acc : Finset (Finset V)),
      queueMeasure findPrimary q ≤ n → (S ∈ confounderSelectQueueAux X Y selectEdge hSelect
        findPrimary priority q acc ↔
        S ∈ acc ∨ ∃ st ∈ q, S ∈ graphExpandRec X Y selectEdge hSelect findPrimary st) from
    this (queueMeasure findPrimary q) q acc le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q acc hle; cases q with
    | nil => simp [confounderSelectQueueAux]
    | cons x xs =>
      have hsum := queueMeasure_popMinLastAux findPrimary priority x xs
      have hpos : 0 < (queueBase findPrimary) ^ edgeSlack (popMinLastAux priority x xs).1 :=
        Nat.pow_pos (by simp [queueBase])
      have hq_mem : ∀ st', st' ∈ x :: xs ↔
          st' = (popMinLastAux priority x xs).1 ∨ st' ∈ (popMinLastAux priority x xs).2 :=
        fun _ ↦ by simpa [List.mem_cons] using (popMinLastAux_perm priority x xs).symm.mem_iff
      conv_lhs => rw [confounderSelectQueueAux]; dsimp only
      split_ifs with hby hunb
      · rw [ih _ (by omega) _ acc le_rfl]
        have hst : S ∉ graphExpandRec X Y selectEdge hSelect findPrimary
            (popMinLastAux priority x xs).1 :=
          fun h ↦ ((mem_graphExpandRec_iff hSelect).mp h).1 hby
        simp only [hq_mem, exists_eq_or_imp, hst, false_or]
      · have hne := nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable
          hby hunb
        have hch := expandChildren_measure_lt hSelect findPrimary _ hne
        have hmeas_lt : queueMeasure findPrimary ((popMinLastAux priority x xs).2 ++
            expandChildren (condSetRepaired X Y) selectEdge findPrimary
              (popMinLastAux priority x xs).1 hne) < n := by
          simp only [queueMeasure, List.map_append, List.sum_append] at hch hsum hle ⊢; omega
        rw [ih _ hmeas_lt _ acc le_rfl]
        have hst_ch : S ∈ graphExpandRec X Y selectEdge hSelect findPrimary
              (popMinLastAux priority x xs).1 ↔
            ∃ c ∈ expandChildren (condSetRepaired X Y) selectEdge findPrimary
                (popMinLastAux priority x xs).1 hne,
              S ∈ graphExpandRec X Y selectEdge hSelect findPrimary c := by
          rw [graphExpandRec, mem_graphExpandRecGen_iff hSelect]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h', _⟩ ↦ (h' hunb).elim) fun ⟨_, _, c, hc, hS⟩ ↦
              ⟨c, hc, hS⟩, fun ⟨c, hc, hS⟩ ↦ ⟨hby, .inr ⟨hne, hunb, c, hc, hS⟩⟩⟩
        simp only [List.mem_append, hq_mem, exists_eq_or_imp, hst_ch]
        exact ⟨fun h ↦ by
          rcases h with h | ⟨c, hc | hc, hS⟩
          · exact .inl h
          · exact .inr (.inr ⟨c, hc, hS⟩)
          · exact .inr (.inl ⟨c, hc, hS⟩),
          fun h ↦ by
            rcases h with h | ⟨c, hc, hS⟩ | ⟨st', hrest, hS⟩
            · exact .inl h
            · exact .inr ⟨c, .inr hc, hS⟩
            · exact .inr ⟨st', .inl hrest, hS⟩⟩
      · rw [ih _ (by omega) _ (insert (popMinLastAux priority x xs).1.S acc) le_rfl]
        have hst : S ∈ graphExpandRec X Y selectEdge hSelect findPrimary
            (popMinLastAux priority x xs).1 ↔ S = (popMinLastAux priority x xs).1.S := by
          rw [mem_graphExpandRec_iff hSelect]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim And.right fun ⟨_, h', _⟩ ↦ (hunb h').elim,
            fun heq ↦ ⟨hby, .inl ⟨hunb, heq⟩⟩⟩
        simp only [Finset.mem_insert, hq_mem, exists_eq_or_imp, hst]; tauto

/-- **Priority invariance**: for every priority function `priority : ExpansionState V → ℕ∞`, the
priority-queue algorithm `confounderSelectQueue` returns the exact same `Finset (Finset V)` as the
recursive algorithm `graphExpandRec` starting from `(∅, ∅, ∅)`. -/
theorem confounderSelectQueue_eq_graphExpandRec {V : Type*} [Fintype V] [DecidableEq V] (X Y : V)
    (selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V)
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (findPrimary : V → V → Finset V → List (Finset V))
    (priority : ExpansionState V → ℕ∞) :
    confounderSelectQueue X Y selectEdge hSelect findPrimary priority =
      graphExpandRec X Y selectEdge hSelect findPrimary ⟨∅, ∅, ∅⟩ := by
  ext S
  change S ∈ confounderSelectQueueAux X Y selectEdge hSelect findPrimary priority [⟨∅, ∅, ∅⟩] ∅ ↔ _
  rw [mem_confounderSelectQueueAux_iff hSelect]; simp

end Algorithms

end Papers.arxiv_2309_06053
