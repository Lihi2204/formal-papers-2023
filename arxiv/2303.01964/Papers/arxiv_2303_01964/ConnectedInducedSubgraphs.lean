module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.Ring

/-!
# Connected Induced Subgraphs and Their Counts

Foundational definitions, structural equivalences, monotonicity laws, and closed-form counts for
the family of connected induced subgraphs of a simple graph $G$ and its cardinality $\eta(G)$,
together with the vertex-rooted counterpart $\eta(G)_u$ counting connected induced subgraphs that
contain a specified vertex $u$.

## Main declarations

- **Core sets and counts**: `connectedInducedSubgraphSet`,
  `connectedInducedSubgraphSet_def`, `mem_connectedInducedSubgraphSet_iff`,
  `connectedInducedSubgraphSetAt`, `connectedInducedSubgraphSetAt_def`,
  `mem_connectedInducedSubgraphSetAt_iff`,
  `mem_connectedInducedSubgraphSetAt_iff_mem`,
  `connectedInducedSubgraphCount`, `connectedInducedSubgraphCount_def`,
  `connectedInducedSubgraphCountAt`, `connectedInducedSubgraphCountAt_def`.
- **Membership criteria and structural lemmas**:
  `empty_notMem_connectedInducedSubgraphSet`,
  `nonempty_of_mem_connectedInducedSubgraphSet`,
  `singleton_mem_connectedInducedSubgraphSet`,
  `singleton_mem_connectedInducedSubgraphSetAt`,
  `pair_mem_connectedInducedSubgraphSet_iff`,
  `pair_mem_connectedInducedSubgraphSet_iff_of_ne`,
  `mem_connectedInducedSubgraphSet_of_forall_adj`,
  `mem_connectedInducedSubgraphSetAt_of_forall_adj`,
  `mem_connectedInducedSubgraphSet_iff_of_isClique`,
  `mem_connectedInducedSubgraphSet_iff_of_isIndepSet`,
  `mem_connectedInducedSubgraphSetAt_iff_of_isIndepSet`,
  `mem_connectedInducedSubgraphSet_union_disjoint_iff`,
  `nonempty_inter_neighborSet_of_mem_connectedInducedSubgraphSetAt`.
- **Graph isomorphism and induced-subgraph transport**:
  `connectedInducedSubgraphSetEquiv_of_iso`,
  `connectedInducedSubgraphSetAtEquiv_of_iso`,
  `connectedInducedSubgraphCount_eq_of_iso`,
  `connectedInducedSubgraphCountAt_eq_of_iso`, `connectedInducedSubgraphCount_map_equiv`,
  `connectedInducedSubgraphCount_map_toEmbedding`,
  `connectedInducedSubgraphSetInduceEquiv`,
  `connectedInducedSubgraphCount_induce`,
  `connectedInducedSubgraphSetAtInduceEquiv`,
  `connectedInducedSubgraphCountAt_induce`.
- **Finite counting, vertex-deletion split, and strict monotonicity**:
  `connectedInducedSubgraphCount_of_isEmpty`,
  `connectedInducedSubgraphCount_of_unique`,
  `connectedInducedSubgraphCount_of_natCard_eq_one`,
  `connectedInducedSubgraphCount_eq_natCard_finset`,
  `connectedInducedSubgraphCount_eq_induce_compl_singleton_add`,
  `connectedInducedSubgraphCount_mono`,
  `connectedInducedSubgraphCountAt_mono`,
  `connectedInducedSubgraphCount_lt_of_le_of_ne`,
  `connectedInducedSubgraphCount_lt_of_lt`.
- **Closed-form counts, extremal characterizations, and disconnected upper bound**:
  `connectedInducedSubgraphCountAt_of_isUniversal`,
  `connectedInducedSubgraphCount_top`,
  `connectedInducedSubgraphCountAt_top`,
  `connectedInducedSubgraphCount_le_two_pow_sub_one`,
  `connectedInducedSubgraphCount_eq_two_pow_sub_one_iff`,
  `connectedInducedSubgraphCount_bot`,
  `natCard_le_connectedInducedSubgraphCount`,
  `connectedInducedSubgraphCount_eq_natCard_iff`,
  `connectedInducedSubgraphCount_starGraph`,
  `connectedInducedSubgraphCount_of_compl_no_edges`,
  `two_pow_add_two_pow_le`, `two_pow_add_two_pow_lt`,
  `connectedInducedSubgraphCount_le_of_not_connected`.

## Source correspondence

- `arXiv:2303.01964v1`:
  - Section 1 (Preliminaries: induced subgraphs $G - (V(G) \setminus S)$, connectedness, cliques,
    independent sets, complete graphs $K_n$, and the invariant $\eta(G)$).
  - Section 2 (Vertex-rooted count $\eta(G)_u$, vertex-deletion decomposition
    $\eta(G) = \eta(G - u) + \eta(G)_u$, strict edge-addition monotonicity, star graph count
    $\eta(S_n)$, and component additivity).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### Core definitions -/

section Defs

variable {V : Type*}

/-- The set of vertex subsets $S \subseteq V$ whose induced subgraph `G.induce S` is connected. -/
def connectedInducedSubgraphSet (G : SimpleGraph V) : Set (Set V) :=
  {S : Set V | (G.induce S).Connected}

/-- Explicit set-builder unfolding of `connectedInducedSubgraphSet`. -/
theorem connectedInducedSubgraphSet_def (G : SimpleGraph V) :
    connectedInducedSubgraphSet G = {S : Set V | (G.induce S).Connected} := (rfl)

@[simp, grind =] theorem mem_connectedInducedSubgraphSet_iff {G : SimpleGraph V} {S : Set V} :
    S ∈ connectedInducedSubgraphSet G ↔ (G.induce S).Connected := .rfl

/-- The set of vertex subsets $S \subseteq V$ containing `u` whose induced subgraph `G.induce S` is
connected. -/
def connectedInducedSubgraphSetAt (G : SimpleGraph V) (u : V) : Set (Set V) :=
  {S : Set V | u ∈ S ∧ (G.induce S).Connected}

/-- Explicit set-builder unfolding of `connectedInducedSubgraphSetAt`. -/
theorem connectedInducedSubgraphSetAt_def (G : SimpleGraph V) (u : V) :
    connectedInducedSubgraphSetAt G u = {S : Set V | u ∈ S ∧ (G.induce S).Connected} := (rfl)

@[simp, grind =] theorem mem_connectedInducedSubgraphSetAt_iff {G : SimpleGraph V} {u : V}
    {S : Set V} : S ∈ connectedInducedSubgraphSetAt G u ↔ u ∈ S ∧ (G.induce S).Connected := .rfl

/-- Membership in `connectedInducedSubgraphSetAt G u` expressed via
`connectedInducedSubgraphSet G`. -/
@[grind =] theorem mem_connectedInducedSubgraphSetAt_iff_mem {G : SimpleGraph V} {u : V}
    {S : Set V} :
    S ∈ connectedInducedSubgraphSetAt G u ↔ u ∈ S ∧ S ∈ connectedInducedSubgraphSet G := .rfl

/-- The number $\eta(G)$ of connected induced subgraphs of `G`, defined as the natural-number
cardinality of `connectedInducedSubgraphSet G`. -/
noncomputable def connectedInducedSubgraphCount (G : SimpleGraph V) : ℕ :=
  Nat.card (connectedInducedSubgraphSet G)

/-- Definitional unfolding of `connectedInducedSubgraphCount`. -/
theorem connectedInducedSubgraphCount_def (G : SimpleGraph V) :
    connectedInducedSubgraphCount G = Nat.card (connectedInducedSubgraphSet G) := (rfl)

/-- The number $\eta(G)_u$ of connected induced subgraphs of `G` that contain the vertex `u`,
defined as the natural-number cardinality of `connectedInducedSubgraphSetAt G u`. -/
noncomputable def connectedInducedSubgraphCountAt (G : SimpleGraph V) (u : V) : ℕ :=
  Nat.card (connectedInducedSubgraphSetAt G u)

/-- Definitional unfolding of `connectedInducedSubgraphCountAt`. -/
theorem connectedInducedSubgraphCountAt_def (G : SimpleGraph V) (u : V) :
    connectedInducedSubgraphCountAt G u = Nat.card (connectedInducedSubgraphSetAt G u) := (rfl)

end Defs

/-! ### Basic membership and structural lemmas -/

section Membership

variable {V : Type*} {G : SimpleGraph V}

/-- Every connected induced subgraph containing `u` is a connected induced subgraph. -/
theorem connectedInducedSubgraphSetAt_subset (G : SimpleGraph V) (u : V) :
    connectedInducedSubgraphSetAt G u ⊆ connectedInducedSubgraphSet G := fun _ h ↦ h.2

private lemma not_connected_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : ¬ G.Connected :=
  fun h ↦ isEmptyElim (Classical.choice h.nonempty)

/-- The empty vertex subset never induces a connected subgraph. -/
theorem empty_notMem_connectedInducedSubgraphSet : ∅ ∉ connectedInducedSubgraphSet G :=
  fun h ↦ (Set.not_nonempty_empty (Set.nonempty_coe_sort.mp h.nonempty)).elim

/-- The empty vertex subset never belongs to `connectedInducedSubgraphSetAt G u`. -/
theorem empty_notMem_connectedInducedSubgraphSetAt (u : V) :
    ∅ ∉ connectedInducedSubgraphSetAt G u := fun h ↦ h.1

/-- Every vertex subset in `connectedInducedSubgraphSet G` is nonempty. -/
theorem nonempty_of_mem_connectedInducedSubgraphSet {S : Set V}
    (hS : S ∈ connectedInducedSubgraphSet G) : S.Nonempty :=
  Set.nonempty_coe_sort.mp hS.nonempty

/-- Every singleton `{v}` induces a connected subgraph of `G`. -/
theorem singleton_mem_connectedInducedSubgraphSet (v : V) :
    ({v} : Set V) ∈ connectedInducedSubgraphSet G :=
  mem_connectedInducedSubgraphSet_iff.mpr Connected.of_subsingleton

/-- The singleton `{u}` belongs to `connectedInducedSubgraphSetAt G u`. -/
theorem singleton_mem_connectedInducedSubgraphSetAt (u : V) :
    ({u} : Set V) ∈ connectedInducedSubgraphSetAt G u :=
  ⟨Set.mem_singleton u, singleton_mem_connectedInducedSubgraphSet u⟩

private lemma connected_induce_univ_iff : (G.induce Set.univ).Connected ↔ G.Connected :=
  G.induceUnivIso.connected_iff

@[grind =] theorem univ_mem_connectedInducedSubgraphSet_iff :
    Set.univ ∈ connectedInducedSubgraphSet G ↔ G.Connected :=
  G.induceUnivIso.connected_iff

@[grind =] theorem univ_mem_connectedInducedSubgraphSetAt_iff {u : V} :
    Set.univ ∈ connectedInducedSubgraphSetAt G u ↔ G.Connected := by
  rw [mem_connectedInducedSubgraphSetAt_iff_mem, univ_mem_connectedInducedSubgraphSet_iff]
  exact and_iff_right (Set.mem_univ u)

/-- A vertex subset `S` containing a vertex `u` adjacent in `G` to every other vertex of `S`
induces a connected subgraph of `G`. -/
theorem mem_connectedInducedSubgraphSet_of_forall_adj {S : Set V} {u : V} (hu : u ∈ S)
    (h : ∀ v ∈ S, v ≠ u → G.Adj u v) : S ∈ connectedInducedSubgraphSet G := by
  rw [mem_connectedInducedSubgraphSet_iff]
  exact Connected.of_isUniversal (v := ⟨u, hu⟩) fun ⟨v, hv⟩ hne ↦
    h v hv fun hvu ↦ hne (Subtype.ext hvu.symm)

/-- Rooted form of `mem_connectedInducedSubgraphSet_of_forall_adj`: if `u ∈ S` is
adjacent to every other vertex of `S`, then `S ∈ connectedInducedSubgraphSetAt G u`. -/
theorem mem_connectedInducedSubgraphSetAt_of_forall_adj {S : Set V} {u : V} (hu : u ∈ S)
    (h : ∀ v ∈ S, v ≠ u → G.Adj u v) : S ∈ connectedInducedSubgraphSetAt G u :=
  ⟨hu, mem_connectedInducedSubgraphSet_of_forall_adj hu h⟩

private lemma connected_induce_pair_iff {u v : V} :
    (G.induce ({u, v} : Set V)).Connected ↔ u = v ∨ G.Adj u v := by
  constructor
  · intro hconn
    rcases eq_or_ne u v with rfl | huv
    · exact .inl rfl
    · right
      let u' : ({u, v} : Set V) := ⟨u, Set.mem_insert u {v}⟩
      let v' : ({u, v} : Set V) := ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v)⟩
      obtain ⟨p⟩ := hconn u' v'
      generalize hz : v' = z at p
      cases p with
      | nil => exact (huv (congrArg Subtype.val hz).symm).elim
      | @cons _ w' _ hadj _ =>
        have hwu : (w' : V) ≠ u := fun h ↦ hadj.ne (Subtype.ext h.symm)
        rcases w'.2 with h | h
        · exact (hwu h).elim
        · exact Set.mem_singleton_iff.mp h ▸ hadj
  · rintro (rfl | hadj)
    · rw [Set.pair_eq_singleton]
      exact Connected.of_subsingleton
    · refine mem_connectedInducedSubgraphSet_iff.mp
        (mem_connectedInducedSubgraphSet_of_forall_adj (Set.mem_insert u {v}) fun w hw hwu ↦ ?_)
      rcases hw with rfl | hw
      · exact (hwu rfl).elim
      · exact Set.mem_singleton_iff.mp hw ▸ hadj

@[grind =] theorem pair_mem_connectedInducedSubgraphSet_iff {u v : V} :
    ({u, v} : Set V) ∈ connectedInducedSubgraphSet G ↔ u = v ∨ G.Adj u v :=
  connected_induce_pair_iff

/-- Two distinct vertices `{u, v}` induce a connected subgraph of `G` if and only if they are
adjacent in `G`. -/
theorem pair_mem_connectedInducedSubgraphSet_iff_of_ne {u v : V} (huv : u ≠ v) :
    ({u, v} : Set V) ∈ connectedInducedSubgraphSet G ↔ G.Adj u v := by
  rw [pair_mem_connectedInducedSubgraphSet_iff, or_iff_right huv]

/-- A clique `S` in `G` induces a connected subgraph if and only if `S` is nonempty. -/
theorem mem_connectedInducedSubgraphSet_iff_of_isClique {S : Set V} (hS : G.IsClique S) :
    S ∈ connectedInducedSubgraphSet G ↔ S.Nonempty :=
  ⟨nonempty_of_mem_connectedInducedSubgraphSet, fun ⟨_, hu⟩ ↦
    mem_connectedInducedSubgraphSet_of_forall_adj hu fun _ hv hvu ↦ hS hu hv hvu.symm⟩

/-- An independent set `S` in `G` induces a connected subgraph if and only if `S` is a singleton. -/
theorem mem_connectedInducedSubgraphSet_iff_of_isIndepSet {S : Set V} (hS : G.IsIndepSet S) :
    S ∈ connectedInducedSubgraphSet G ↔ ∃ v, S = {v} := by
  constructor
  · intro hconn
    obtain ⟨v, hv⟩ := nonempty_of_mem_connectedInducedSubgraphSet hconn
    refine ⟨v, Set.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hv⟩⟩
    obtain ⟨p⟩ := (mem_connectedInducedSubgraphSet_iff.mp hconn) ⟨v, hv⟩ ⟨w, hw⟩
    cases p with
    | nil => exact Set.mem_singleton v
    | @cons _ z _ hadj _ => exact (hS hv z.2 (G.ne_of_adj hadj) hadj).elim
  · rintro ⟨v, rfl⟩
    exact singleton_mem_connectedInducedSubgraphSet v

/-- An independent set `S` in `G` belongs to `connectedInducedSubgraphSetAt G u` if and only if
`S = {u}`. -/
theorem mem_connectedInducedSubgraphSetAt_iff_of_isIndepSet {S : Set V} {u : V}
    (hS : G.IsIndepSet S) : S ∈ connectedInducedSubgraphSetAt G u ↔ S = {u} := by
  rw [mem_connectedInducedSubgraphSetAt_iff_mem,
    mem_connectedInducedSubgraphSet_iff_of_isIndepSet hS]
  exact ⟨fun ⟨hu, _, h⟩ ↦ h.trans (congrArg singleton (Set.mem_singleton_iff.mp (h ▸ hu)).symm),
    fun h ↦ ⟨h ▸ Set.mem_singleton u, u, h⟩⟩

private lemma walk_mem_left_of_no_edges {A B S : Set V} (hSUB : S ⊆ A ∪ B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) {x y : S} (p : (G.induce S).Walk x y)
    (hx : (x : V) ∈ A) : (y : V) ∈ A := by
  induction p with
  | nil => exact hx
  | @cons u v _ hadj _ ih =>
    exact (hSUB v.2).elim ih fun hvB ↦ (hno u.1 hx v.1 hvB hadj).elim

/-- If `S ⊆ A ∪ B` where `A` and `B` are disjoint and have no edges of `G` between them, then `S`
induces a connected subgraph if and only if `S` is contained entirely in `A` or entirely in `B` and
induces a connected subgraph. -/
theorem mem_connectedInducedSubgraphSet_union_disjoint_iff {A B S : Set V} (hSUB : S ⊆ A ∪ B)
    (hdisj : Disjoint A B) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    S ∈ connectedInducedSubgraphSet G ↔
      S ⊆ A ∧ S ∈ connectedInducedSubgraphSet G ∨
        S ⊆ B ∧ S ∈ connectedInducedSubgraphSet G := by
  refine ⟨fun hconn ↦ ?_, fun h ↦ h.elim And.right And.right⟩
  obtain ⟨x, hxS⟩ := nonempty_of_mem_connectedInducedSubgraphSet hconn
  have hconn' := mem_connectedInducedSubgraphSet_iff.mp hconn
  rcases hSUB hxS with hxA | hxB
  · left
    refine ⟨fun y hyS ↦ ?_, hconn⟩
    obtain ⟨p⟩ := hconn' ⟨x, hxS⟩ ⟨y, hyS⟩
    exact walk_mem_left_of_no_edges hSUB hno p hxA
  · right
    refine ⟨fun y hyS ↦ (hSUB hyS).elim (fun hyA ↦ ?_) id, hconn⟩
    obtain ⟨p⟩ := hconn' ⟨y, hyS⟩ ⟨x, hxS⟩
    exact (Set.disjoint_left.mp hdisj (walk_mem_left_of_no_edges hSUB hno p hyA) hxB).elim

/-- Any connected induced subgraph containing `u` strictly larger than `{u}` must contain at least
one neighbor of `u` in `G`. -/
theorem nonempty_inter_neighborSet_of_mem_connectedInducedSubgraphSetAt {S : Set V} {u : V}
    (hS : S ∈ connectedInducedSubgraphSetAt G u) (hne : S ≠ {u}) :
    (S ∩ G.neighborSet u).Nonempty := by
  obtain ⟨hu, hconn⟩ := mem_connectedInducedSubgraphSetAt_iff.mp hS
  have hex : ∃ v ∈ S, v ≠ u := by
    by_contra! hall
    exact hne (Set.Subset.antisymm (fun v hv ↦ Set.mem_singleton_iff.mpr (hall v hv))
      (Set.singleton_subset_iff.mpr hu))
  obtain ⟨v, hv, hvu⟩ := hex
  obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  cases p with
  | nil => exact (hvu rfl).elim
  | @cons _ w _ hadj _ => exact ⟨w.1, w.2, hadj⟩

end Membership

/-! ### Graph isomorphism and induced-subgraph transport -/

section Transport

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma connected_induce_image_iff (e : G ≃g H) {S : Set V} :
    (H.induce (e '' S)).Connected ↔ (G.induce S).Connected :=
  (e.induce e.injective.bijOn_image).connected_iff.symm

@[grind =] theorem image_mem_connectedInducedSubgraphSet_iff_of_iso (e : G ≃g H) {S : Set V} :
    e '' S ∈ connectedInducedSubgraphSet H ↔ S ∈ connectedInducedSubgraphSet G :=
  connected_induce_image_iff e

@[grind =] theorem image_mem_connectedInducedSubgraphSetAt_iff_of_iso (e : G ≃g H) {u : V}
    {S : Set V} :
    e '' S ∈ connectedInducedSubgraphSetAt H (e u) ↔ S ∈ connectedInducedSubgraphSetAt G u := by
  rw [mem_connectedInducedSubgraphSetAt_iff_mem, mem_connectedInducedSubgraphSetAt_iff_mem,
    image_mem_connectedInducedSubgraphSet_iff_of_iso, e.injective.mem_set_image]

/-- A graph isomorphism `e : G ≃g H` induces an equivalence between the connected induced subgraphs
of `G` and those of `H` by taking vertex-set images. -/
def connectedInducedSubgraphSetEquiv_of_iso (e : G ≃g H) :
    connectedInducedSubgraphSet G ≃ connectedInducedSubgraphSet H where
  toFun S := ⟨e '' S.1, (image_mem_connectedInducedSubgraphSet_iff_of_iso e).mpr S.2⟩
  invFun T := ⟨e.symm '' T.1, (image_mem_connectedInducedSubgraphSet_iff_of_iso e.symm).mpr T.2⟩
  left_inv S := Subtype.ext (e.symm_image_image S.1)
  right_inv T := Subtype.ext (e.image_symm_image T.1)

@[simp] theorem coe_connectedInducedSubgraphSetEquiv_of_iso_apply (e : G ≃g H)
    (S : connectedInducedSubgraphSet G) :
    (connectedInducedSubgraphSetEquiv_of_iso e S : Set W) = e '' (S : Set V) := (rfl)

@[simp] theorem coe_connectedInducedSubgraphSetEquiv_of_iso_symm_apply (e : G ≃g H)
    (T : connectedInducedSubgraphSet H) :
    ((connectedInducedSubgraphSetEquiv_of_iso e).symm T : Set V) = e.symm '' (T : Set W) := (rfl)

/-- A graph isomorphism `e : G ≃g H` induces an equivalence between the connected induced subgraphs
of `G` containing `u` and those of `H` containing `e u`. -/
def connectedInducedSubgraphSetAtEquiv_of_iso (e : G ≃g H) (u : V) :
    connectedInducedSubgraphSetAt G u ≃ connectedInducedSubgraphSetAt H (e u) where
  toFun S := ⟨e '' S.1, (image_mem_connectedInducedSubgraphSetAt_iff_of_iso e).mpr S.2⟩
  invFun T := ⟨e.symm '' T.1, by
    have h := (image_mem_connectedInducedSubgraphSetAt_iff_of_iso e.symm (u := e u)).mpr T.2
    rwa [e.symm_apply_apply] at h⟩
  left_inv S := Subtype.ext (e.symm_image_image S.1)
  right_inv T := Subtype.ext (e.image_symm_image T.1)

@[simp] theorem coe_connectedInducedSubgraphSetAtEquiv_of_iso_apply (e : G ≃g H) (u : V)
    (S : connectedInducedSubgraphSetAt G u) :
    (connectedInducedSubgraphSetAtEquiv_of_iso e u S : Set W) = e '' (S : Set V) := (rfl)

@[simp] theorem coe_connectedInducedSubgraphSetAtEquiv_of_iso_symm_apply (e : G ≃g H) (u : V)
    (T : connectedInducedSubgraphSetAt H (e u)) :
    ((connectedInducedSubgraphSetAtEquiv_of_iso e u).symm T : Set V) =
      e.symm '' (T : Set W) := (rfl)

/-- Isomorphic graphs have the same number of connected induced subgraphs. -/
theorem connectedInducedSubgraphCount_eq_of_iso (e : G ≃g H) :
    connectedInducedSubgraphCount G = connectedInducedSubgraphCount H :=
  Nat.card_congr (connectedInducedSubgraphSetEquiv_of_iso e)

/-- A graph isomorphism `e : G ≃g H` preserves vertex-rooted connected induced subgraph counts. -/
theorem connectedInducedSubgraphCountAt_eq_of_iso (e : G ≃g H) (u : V) :
    connectedInducedSubgraphCountAt G u = connectedInducedSubgraphCountAt H (e u) :=
  Nat.card_congr (connectedInducedSubgraphSetAtEquiv_of_iso e u)

end Transport

section MapAndInduce

variable {V W : Type*}

@[simp] theorem connectedInducedSubgraphCount_map_equiv (f : V ≃ W) (G : SimpleGraph V) :
    connectedInducedSubgraphCount (G.map f) = connectedInducedSubgraphCount G :=
  (connectedInducedSubgraphCount_eq_of_iso (Iso.map f G)).symm

/-- Pushing a graph forward along the embedding of a vertex equivalence preserves
`connectedInducedSubgraphCount`. -/
theorem connectedInducedSubgraphCount_map_toEmbedding (f : V ≃ W) (G : SimpleGraph V) :
    connectedInducedSubgraphCount (G.map f.toEmbedding) = connectedInducedSubgraphCount G :=
  (connectedInducedSubgraphCount_eq_of_iso (Iso.map f G)).symm

@[simp] theorem connectedInducedSubgraphCountAt_map_equiv (f : V ≃ W) (G : SimpleGraph V) (u : V) :
    connectedInducedSubgraphCountAt (G.map f) (f u) = connectedInducedSubgraphCountAt G u :=
  (connectedInducedSubgraphCountAt_eq_of_iso (Iso.map f G) u).symm

/-- Pushing a graph forward along the embedding of a vertex equivalence preserves rooted counts. -/
theorem connectedInducedSubgraphCountAt_map_toEmbedding (f : V ≃ W) (G : SimpleGraph V) (u : V) :
    connectedInducedSubgraphCountAt (G.map f.toEmbedding) (f u) =
      connectedInducedSubgraphCountAt G u :=
  (connectedInducedSubgraphCountAt_eq_of_iso (Iso.map f G) u).symm

/-- Canonical graph isomorphism identifying the iterated induced subgraph
`(G.induce A).induce (Subtype.val ⁻¹' S)` with `G.induce S` when `S ⊆ A`. -/
private def inducePreimageIso (G : SimpleGraph V) {A S : Set V} (hSA : S ⊆ A) :
    (G.induce A).induce (Subtype.val ⁻¹' S) ≃g G.induce S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hSA y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

/-- For `S ⊆ A`, the preimage of `S` in `A` induces a connected subgraph of `G.induce A` if and
only if `S` induces a connected subgraph of `G`. -/
theorem preimage_coe_mem_connectedInducedSubgraphSet_iff {G : SimpleGraph V} {A S : Set V}
    (hSA : S ⊆ A) : Subtype.val ⁻¹' S ∈ connectedInducedSubgraphSet (G.induce A) ↔
      S ∈ connectedInducedSubgraphSet G :=
  (inducePreimageIso G hSA).connected_iff

private lemma connected_induce_image_coe_iff {G : SimpleGraph V} {A : Set V} {T : Set A} :
    (G.induce (Subtype.val '' T)).Connected ↔ ((G.induce A).induce T).Connected := by
  change Subtype.val '' T ∈ connectedInducedSubgraphSet G ↔
    T ∈ connectedInducedSubgraphSet (G.induce A)
  rw [← preimage_coe_mem_connectedInducedSubgraphSet_iff (Subtype.coe_image_subset A T),
    Set.preimage_image_eq T Subtype.val_injective]

@[grind =] theorem image_coe_mem_connectedInducedSubgraphSet_iff {G : SimpleGraph V} {A : Set V}
    {T : Set A} : Subtype.val '' T ∈ connectedInducedSubgraphSet G ↔
      T ∈ connectedInducedSubgraphSet (G.induce A) :=
  connected_induce_image_coe_iff

/-- Equivalence between connected induced subgraphs of `G.induce A` and connected induced subgraphs
of `G` whose vertex set is contained in `A`. -/
def connectedInducedSubgraphSetInduceEquiv (G : SimpleGraph V) (A : Set V) :
    connectedInducedSubgraphSet (G.induce A) ≃
      {S : Set V | S ⊆ A ∧ S ∈ connectedInducedSubgraphSet G} where
  toFun T := ⟨Subtype.val '' T.1, Subtype.coe_image_subset A T.1,
    image_coe_mem_connectedInducedSubgraphSet_iff.mpr T.2⟩
  invFun S := ⟨Subtype.val ⁻¹' S.1,
    (preimage_coe_mem_connectedInducedSubgraphSet_iff S.2.1).mpr S.2.2⟩
  left_inv T := Subtype.ext (Set.preimage_image_eq T.1 Subtype.val_injective)
  right_inv S := Subtype.ext (by
    dsimp only
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr S.2.1])

@[simp] theorem coe_connectedInducedSubgraphSetInduceEquiv_apply (G : SimpleGraph V) (A : Set V)
    (T : connectedInducedSubgraphSet (G.induce A)) :
    (connectedInducedSubgraphSetInduceEquiv G A T : Set V) = Subtype.val '' (T : Set A) := (rfl)

@[simp] theorem coe_connectedInducedSubgraphSetInduceEquiv_symm_apply (G : SimpleGraph V)
    (A : Set V) (S : {S : Set V | S ⊆ A ∧ S ∈ connectedInducedSubgraphSet G}) :
    ((connectedInducedSubgraphSetInduceEquiv G A).symm S : Set A) =
      Subtype.val ⁻¹' (S : Set V) := (rfl)

/-- The number of connected induced subgraphs of `G.induce A` equals the number of connected
induced subgraphs of `G` contained in `A`. -/
theorem connectedInducedSubgraphCount_induce (G : SimpleGraph V) (A : Set V) :
    connectedInducedSubgraphCount (G.induce A) =
      Nat.card {S : Set V | S ⊆ A ∧ S ∈ connectedInducedSubgraphSet G} :=
  Nat.card_congr (connectedInducedSubgraphSetInduceEquiv G A)

/-- Equivalence between connected induced subgraphs of `G.induce A` containing `a : A` and
connected induced subgraphs of `G` contained in `A` and containing `(a : V)`. -/
def connectedInducedSubgraphSetAtInduceEquiv (G : SimpleGraph V) (A : Set V) (a : A) :
    connectedInducedSubgraphSetAt (G.induce A) a ≃
      {S : Set V | S ⊆ A ∧ S ∈ connectedInducedSubgraphSetAt G (a : V)} where
  toFun T := ⟨Subtype.val '' T.1, Subtype.coe_image_subset A T.1,
    ⟨a, (mem_connectedInducedSubgraphSetAt_iff_mem.mp T.2).1, rfl⟩,
    image_coe_mem_connectedInducedSubgraphSet_iff.mpr
      (mem_connectedInducedSubgraphSetAt_iff_mem.mp T.2).2⟩
  invFun S := ⟨Subtype.val ⁻¹' S.1, mem_connectedInducedSubgraphSetAt_iff_mem.mpr
    ⟨S.2.2.1, (preimage_coe_mem_connectedInducedSubgraphSet_iff S.2.1).mpr S.2.2.2⟩⟩
  left_inv T := Subtype.ext (Set.preimage_image_eq T.1 Subtype.val_injective)
  right_inv S := Subtype.ext (by
    dsimp only
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr S.2.1])

@[simp] theorem coe_connectedInducedSubgraphSetAtInduceEquiv_apply (G : SimpleGraph V) (A : Set V)
    (a : A) (T : connectedInducedSubgraphSetAt (G.induce A) a) :
    (connectedInducedSubgraphSetAtInduceEquiv G A a T : Set V) = Subtype.val '' (T : Set A) := (rfl)

@[simp] theorem coe_connectedInducedSubgraphSetAtInduceEquiv_symm_apply (G : SimpleGraph V)
    (A : Set V) (a : A) (S : {S : Set V | S ⊆ A ∧ S ∈ connectedInducedSubgraphSetAt G (a : V)}) :
    ((connectedInducedSubgraphSetAtInduceEquiv G A a).symm S : Set A) =
      Subtype.val ⁻¹' (S : Set V) := (rfl)

/-- Rooted connected induced subgraph count inside `G.induce A` at `a : A`. -/
theorem connectedInducedSubgraphCountAt_induce (G : SimpleGraph V) (A : Set V) (a : A) :
    connectedInducedSubgraphCountAt (G.induce A) a =
      Nat.card {S : Set V | S ⊆ A ∧ S ∈ connectedInducedSubgraphSetAt G (a : V)} :=
  Nat.card_congr (connectedInducedSubgraphSetAtInduceEquiv G A a)

end MapAndInduce

/-! ### Small vertex types, `Finset` bridge, vertex-deletion split, and monotonicity -/

section SmallAndFinset

variable {V : Type*}

private lemma eq_singleton_of_subsingleton [Subsingleton V] {S : Set V} (hS : S.Nonempty)
    (u : V) : S = {u} := by
  obtain ⟨v, hv⟩ := hS
  exact Set.ext fun w ↦ ⟨fun _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim w u),
    fun _ ↦ Subsingleton.elim v w ▸ hv⟩

@[simp] theorem connectedInducedSubgraphSet_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    connectedInducedSubgraphSet G = ∅ := by
  ext S
  rw [Set.eq_empty_of_isEmpty S]
  simp only [empty_notMem_connectedInducedSubgraphSet, Set.mem_empty_iff_false]

@[simp] theorem connectedInducedSubgraphCount_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    connectedInducedSubgraphCount G = 0 := by
  rw [connectedInducedSubgraphCount_def, connectedInducedSubgraphSet_of_isEmpty]
  exact Nat.card_of_isEmpty

@[simp] theorem connectedInducedSubgraphCount_of_unique [Unique V] (G : SimpleGraph V) :
    connectedInducedSubgraphCount G = 1 := by
  rw [connectedInducedSubgraphCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun S T ↦ Subtype.ext ?_⟩, ⟨⟨{default}, singleton_mem_connectedInducedSubgraphSet _⟩⟩⟩
  exact (eq_singleton_of_subsingleton (nonempty_of_mem_connectedInducedSubgraphSet S.2) default)
    |>.trans (eq_singleton_of_subsingleton
      (nonempty_of_mem_connectedInducedSubgraphSet T.2) default).symm

@[simp] theorem connectedInducedSubgraphCountAt_of_unique [Unique V] (G : SimpleGraph V) (u : V) :
    connectedInducedSubgraphCountAt G u = 1 := by
  rw [connectedInducedSubgraphCountAt_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun S T ↦ Subtype.ext ?_⟩, ⟨⟨{u}, singleton_mem_connectedInducedSubgraphSetAt u⟩⟩⟩
  exact (eq_singleton_of_subsingleton ⟨u, (mem_connectedInducedSubgraphSetAt_iff.mp S.2).1⟩ u)
    |>.trans (eq_singleton_of_subsingleton
      ⟨u, (mem_connectedInducedSubgraphSetAt_iff.mp T.2).1⟩ u).symm

/-- Every graph on a type of cardinality `1` has exactly `1` connected induced subgraph. -/
theorem connectedInducedSubgraphCount_of_natCard_eq_one (G : SimpleGraph V)
    (hV : Nat.card V = 1) : connectedInducedSubgraphCount G = 1 := by
  obtain ⟨hSub, ⟨v⟩⟩ := Nat.card_eq_one_iff_unique.mp hV
  let _ : Unique V := { default := v, uniq := fun x ↦ hSub.elim x v }
  exact connectedInducedSubgraphCount_of_unique G

/-- Equivalence between `connectedInducedSubgraphSet G` and connected induced `Finset V`s on a
finite vertex type. -/
noncomputable def connectedInducedSubgraphSetEquivFinset [Finite V] (G : SimpleGraph V) :
    connectedInducedSubgraphSet G ≃ {S : Finset V // (G.induce (S : Set V)).Connected} := by
  classical
  have := Fintype.ofFinite V
  exact { toFun := fun S ↦ ⟨S.1.toFinset,
            (Set.coe_toFinset S.1).symm ▸ mem_connectedInducedSubgraphSet_iff.mp S.2⟩
          invFun := fun S ↦ ⟨(S.1 : Set V), mem_connectedInducedSubgraphSet_iff.mpr S.2⟩
          left_inv := fun S ↦ Subtype.ext (Set.coe_toFinset S.1)
          right_inv := fun S ↦ Subtype.ext (Finset.ext fun _ ↦ by
            simp only [Set.mem_toFinset, Finset.mem_coe]) }

/-- On a finite vertex type, `connectedInducedSubgraphCount G` counts the `Finset V`s inducing a
connected subgraph of `G`. -/
theorem connectedInducedSubgraphCount_eq_natCard_finset [Finite V] (G : SimpleGraph V) :
    connectedInducedSubgraphCount G =
      Nat.card {S : Finset V // (G.induce (S : Set V)).Connected} :=
  Nat.card_congr (connectedInducedSubgraphSetEquivFinset G)

/-- On a finite vertex type, `connectedInducedSubgraphCountAt G u` counts the `Finset V`s
containing `u` that induce a connected subgraph of `G`. -/
theorem connectedInducedSubgraphCountAt_eq_natCard_finset [Finite V] (G : SimpleGraph V) (u : V) :
    connectedInducedSubgraphCountAt G u =
      Nat.card {S : Finset V // u ∈ S ∧ (G.induce (S : Set V)).Connected} := by
  classical
  have := Fintype.ofFinite V
  refine Nat.card_congr
    { toFun := fun S ↦
        have hS := mem_connectedInducedSubgraphSetAt_iff.mp S.2
        ⟨S.1.toFinset, Set.mem_toFinset.mpr hS.1, (Set.coe_toFinset S.1).symm ▸ hS.2⟩
      invFun := fun S ↦
        ⟨(S.1 : Set V), mem_connectedInducedSubgraphSetAt_iff.mpr ⟨Finset.mem_coe.mpr S.2.1, S.2.2⟩⟩
      left_inv := fun S ↦ Subtype.ext (Set.coe_toFinset S.1)
      right_inv := fun S ↦ Subtype.ext (Finset.ext fun _ ↦ by
        simp only [Set.mem_toFinset, Finset.mem_coe]) }

end SmallAndFinset

section SplitAndMono

variable {V : Type*}

/-- Canonical partition of the connected induced subgraphs of `G` into those avoiding a vertex `u`
(identified with connected induced subgraphs of `G - u`) and those containing `u`. -/
noncomputable def connectedInducedSubgraphSetEquivComplSingletonSum (G : SimpleGraph V) (u : V) :
    connectedInducedSubgraphSet G ≃ connectedInducedSubgraphSet (G.induce ({u}ᶜ : Set V)) ⊕
      connectedInducedSubgraphSetAt G u := by
  classical
  refine (Equiv.sumCompl (fun S : connectedInducedSubgraphSet G ↦ u ∉ S.1)).symm.trans
    (Equiv.sumCongr ?_ ?_)
  · exact Equiv.trans
      { toFun := fun S ↦ ⟨S.1.1, Set.subset_compl_singleton_iff.mpr S.2, S.1.2⟩
        invFun := fun S ↦ ⟨⟨S.1, S.2.2⟩, Set.subset_compl_singleton_iff.mp S.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      (connectedInducedSubgraphSetInduceEquiv G ({u}ᶜ : Set V)).symm
  · exact { toFun := fun S ↦ ⟨S.1.1, mem_connectedInducedSubgraphSetAt_iff_mem.mpr
              ⟨not_not.mp S.2, S.1.2⟩⟩
            invFun := fun S ↦ ⟨⟨S.1, (mem_connectedInducedSubgraphSetAt_iff_mem.mp S.2).2⟩,
              not_not.mpr (mem_connectedInducedSubgraphSetAt_iff_mem.mp S.2).1⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Vertex-deletion split identity $\eta(G) = \eta(G - u) + \eta(G)_u$ on a finite vertex type. -/
theorem connectedInducedSubgraphCount_eq_induce_compl_singleton_add [Finite V]
    (G : SimpleGraph V) (u : V) : connectedInducedSubgraphCount G =
      connectedInducedSubgraphCount (G.induce ({u}ᶜ : Set V)) +
        connectedInducedSubgraphCountAt G u := by
  rw [connectedInducedSubgraphCount_def, connectedInducedSubgraphCount_def,
    connectedInducedSubgraphCountAt_def,
    Nat.card_congr (connectedInducedSubgraphSetEquivComplSingletonSum G u), Nat.card_sum]

/-- Adding edges to a graph preserves connectedness of every induced subgraph. -/
@[gcongr] theorem connectedInducedSubgraphSet_mono {G H : SimpleGraph V} (h : G ≤ H) :
    connectedInducedSubgraphSet G ⊆ connectedInducedSubgraphSet H :=
  fun _ hS ↦ (mem_connectedInducedSubgraphSet_iff.mp hS).mono fun _ _ hadj ↦ h hadj

/-- Adding edges to a graph preserves connectedness of every vertex-rooted induced subgraph. -/
@[gcongr] theorem connectedInducedSubgraphSetAt_mono {G H : SimpleGraph V} (h : G ≤ H) (u : V) :
    connectedInducedSubgraphSetAt G u ⊆ connectedInducedSubgraphSetAt H u :=
  fun _ hS ↦ ⟨(mem_connectedInducedSubgraphSetAt_iff.mp hS).1,
    (mem_connectedInducedSubgraphSetAt_iff.mp hS).2.mono fun _ _ hadj ↦ h hadj⟩

/-- Monotonicity of $\eta(G)$ under spanning subgraph inclusion $G \le H$ on a finite vertex
type. -/
@[gcongr] theorem connectedInducedSubgraphCount_mono [Finite V] {G H : SimpleGraph V}
    (h : G ≤ H) : connectedInducedSubgraphCount G ≤ connectedInducedSubgraphCount H := by
  rw [connectedInducedSubgraphCount_def, connectedInducedSubgraphCount_def,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (connectedInducedSubgraphSet_mono h)

/-- Monotonicity of $\eta(G)_u$ under spanning subgraph inclusion $G \le H$ on a finite vertex
type. -/
@[gcongr] theorem connectedInducedSubgraphCountAt_mono [Finite V] {G H : SimpleGraph V}
    (h : G ≤ H) (u : V) :
    connectedInducedSubgraphCountAt G u ≤ connectedInducedSubgraphCountAt H u := by
  rw [connectedInducedSubgraphCountAt_def, connectedInducedSubgraphCountAt_def,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (connectedInducedSubgraphSetAt_mono h u)

/-- Strict monotonicity of $\eta(G)_u$ when `G ≤ H` and `H` has an edge incident to `u` absent from
`G`. -/
theorem connectedInducedSubgraphCountAt_lt_of_le_of_adj [Finite V] {G H : SimpleGraph V} {u v : V}
    (h : G ≤ H) (hH : H.Adj u v) (hG : ¬ G.Adj u v) :
    connectedInducedSubgraphCountAt G u < connectedInducedSubgraphCountAt H u := by
  rw [connectedInducedSubgraphCountAt_def, connectedInducedSubgraphCountAt_def,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  refine Set.ncard_lt_ncard ⟨connectedInducedSubgraphSetAt_mono h u, fun hsub ↦ ?_⟩ (Set.toFinite _)
  have hmemH : ({u, v} : Set V) ∈ connectedInducedSubgraphSetAt H u :=
    ⟨Set.mem_insert u {v}, (pair_mem_connectedInducedSubgraphSet_iff_of_ne hH.ne).mpr hH⟩
  exact hG ((pair_mem_connectedInducedSubgraphSet_iff_of_ne hH.ne).mp
    (mem_connectedInducedSubgraphSetAt_iff_mem.mp (hsub hmemH)).2)

/-- Strict monotonicity of $\eta(G)$ under proper spanning subgraph inclusion ($G \le H$ and
$G \ne H$) on a finite vertex type. -/
theorem connectedInducedSubgraphCount_lt_of_le_of_ne [Finite V] {G H : SimpleGraph V} (h : G ≤ H)
    (hne : G ≠ H) : connectedInducedSubgraphCount G < connectedInducedSubgraphCount H := by
  have hex : ∃ u v, H.Adj u v ∧ ¬ G.Adj u v := by
    by_contra! hall; exact hne (le_antisymm h fun u v hadj ↦ hall u v hadj)
  obtain ⟨u, v, hH, hG⟩ := hex
  rw [connectedInducedSubgraphCount_def, connectedInducedSubgraphCount_def,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  refine Set.ncard_lt_ncard ⟨connectedInducedSubgraphSet_mono h, fun hsub ↦ ?_⟩ (Set.toFinite _)
  have hmemH : ({u, v} : Set V) ∈ connectedInducedSubgraphSet H :=
    (pair_mem_connectedInducedSubgraphSet_iff_of_ne hH.ne).mpr hH
  exact hG ((pair_mem_connectedInducedSubgraphSet_iff_of_ne hH.ne).mp (hsub hmemH))

/-- Strict monotonicity of $\eta(G)$ under $G < H$ on a finite vertex type. -/
@[gcongr] theorem connectedInducedSubgraphCount_lt_of_lt [Finite V] {G H : SimpleGraph V}
    (h : G < H) : connectedInducedSubgraphCount G < connectedInducedSubgraphCount H :=
  connectedInducedSubgraphCount_lt_of_le_of_ne h.le h.ne

end SplitAndMono

/-! ### Exact closed-form counts and extremal characterizations -/

section Families

variable {V : Type*}

private lemma natCard_set_eq [Finite V] : Nat.card (Set V) = 2 ^ Nat.card V := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

private lemma natCard_compl_singleton [Finite V] (u : V) :
    Nat.card ({u}ᶜ : Set V) = Nat.card V - 1 := by
  have h := Set.ncard_add_ncard_compl ({u} : Set V)
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at h
  omega

/-- Bijection between subsets of `Aᶜ` and subsets of `V` containing `A`. -/
private def setComplEquivSuperset (A : Set V) : Set (Aᶜ : Set V) ≃ {S : Set V | A ⊆ S} where
  toFun T := ⟨A ∪ Subtype.val '' T, Set.subset_union_left⟩
  invFun S := Subtype.val ⁻¹' S.1
  left_inv T := by
    ext ⟨x, hx⟩
    have hxA : x ∉ A := hx
    simp only [Set.mem_preimage, Set.mem_union, hxA, false_or]
    refine ⟨fun ⟨w, hwT, hwz⟩ ↦ ?_, fun hT ↦ ⟨⟨x, hx⟩, hT, rfl⟩⟩
    have hw : w = ⟨x, hx⟩ := Subtype.ext hwz
    exact hw ▸ hwT
  right_inv := fun ⟨S, hAS⟩ ↦ Subtype.ext (by
    dsimp only
    rw [Subtype.image_preimage_coe]
    ext x
    by_cases hxA : x ∈ A
    · exact ⟨fun _ ↦ hAS hxA, fun _ ↦ .inl hxA⟩
    · exact ⟨fun h ↦ (h.resolve_left hxA).2, fun hxS ↦ .inr ⟨hxA, hxS⟩⟩)

/-- If `u` is a universal vertex of `G`, then every subset of `V` containing `u` induces a
connected subgraph of `G`. -/
theorem connectedInducedSubgraphSetAt_of_isUniversal {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) : connectedInducedSubgraphSetAt G u = {S : Set V | u ∈ S} := by
  ext S
  exact ⟨fun h ↦ (mem_connectedInducedSubgraphSetAt_iff.mp h).1, fun huS ↦
    mem_connectedInducedSubgraphSetAt_of_forall_adj huS fun _ _ hvu ↦ hu hvu.symm⟩

/-- If `u` is a universal vertex of `G` on a finite vertex type, then
$\eta(G)_u = 2^{|V| - 1}$. -/
theorem connectedInducedSubgraphCountAt_of_isUniversal [Finite V] {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) :
    connectedInducedSubgraphCountAt G u = 2 ^ (Nat.card V - 1) := by
  have heq : {S : Set V | u ∈ S} = {S : Set V | ({u} : Set V) ⊆ S} := by
    ext S; simp only [Set.mem_ofPred_eq, Set.singleton_subset_iff]
  rw [connectedInducedSubgraphCountAt_def, connectedInducedSubgraphSetAt_of_isUniversal hu, heq,
    ← Nat.card_congr (setComplEquivSuperset ({u} : Set V)), natCard_set_eq,
    natCard_compl_singleton]

@[grind =] theorem mem_connectedInducedSubgraphSet_top_iff {S : Set V} :
    S ∈ connectedInducedSubgraphSet (⊤ : SimpleGraph V) ↔ S.Nonempty :=
  mem_connectedInducedSubgraphSet_iff_of_isClique fun _ _ _ _ hne ↦ hne

@[grind =] theorem mem_connectedInducedSubgraphSetAt_top_iff {u : V} {S : Set V} :
    S ∈ connectedInducedSubgraphSetAt (⊤ : SimpleGraph V) u ↔ u ∈ S := by
  rw [connectedInducedSubgraphSetAt_of_isUniversal IsUniversal.top]
  rfl

@[simp] theorem connectedInducedSubgraphCount_top [Finite V] :
    connectedInducedSubgraphCount (⊤ : SimpleGraph V) = 2 ^ Nat.card V - 1 := by
  have heq : connectedInducedSubgraphSet (⊤ : SimpleGraph V) = ({∅} : Set (Set V))ᶜ := by
    ext S
    simp only [mem_connectedInducedSubgraphSet_top_iff, Set.nonempty_iff_ne_empty,
      Set.mem_compl_iff, Set.mem_singleton_iff]
  rw [connectedInducedSubgraphCount_def, heq, Nat.card_coe_set_eq]
  have h := Set.ncard_add_ncard_compl ({∅} : Set (Set V))
  rw [Set.ncard_singleton, natCard_set_eq] at h
  omega

@[simp] theorem connectedInducedSubgraphCountAt_top [Finite V] (u : V) :
    connectedInducedSubgraphCountAt (⊤ : SimpleGraph V) u = 2 ^ (Nat.card V - 1) :=
  connectedInducedSubgraphCountAt_of_isUniversal IsUniversal.top

/-- Every simple graph `G` on a finite vertex type has at most $2^{|V|} - 1$ connected induced
subgraphs. -/
theorem connectedInducedSubgraphCount_le_two_pow_sub_one [Finite V] (G : SimpleGraph V) :
    connectedInducedSubgraphCount G ≤ 2 ^ Nat.card V - 1 :=
  connectedInducedSubgraphCount_top (V := V) ▸ connectedInducedSubgraphCount_mono le_top

/-- On a finite vertex type, $\eta(G) = 2^{|V|} - 1$ if and only if $G = \top$. -/
theorem connectedInducedSubgraphCount_eq_two_pow_sub_one_iff [Finite V] {G : SimpleGraph V} :
    connectedInducedSubgraphCount G = 2 ^ Nat.card V - 1 ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ connectedInducedSubgraphCount_top⟩
  by_contra hne
  have hlt := connectedInducedSubgraphCount_lt_of_le_of_ne (le_top : G ≤ ⊤) hne
  exact lt_irrefl _ (connectedInducedSubgraphCount_top (V := V) ▸ h ▸ hlt)

@[grind =] theorem mem_connectedInducedSubgraphSet_bot_iff {S : Set V} :
    S ∈ connectedInducedSubgraphSet (⊥ : SimpleGraph V) ↔ ∃ v, S = {v} :=
  mem_connectedInducedSubgraphSet_iff_of_isIndepSet fun _ _ _ _ _ hadj ↦ hadj

@[grind =] theorem mem_connectedInducedSubgraphSetAt_bot_iff {u : V} {S : Set V} :
    S ∈ connectedInducedSubgraphSetAt (⊥ : SimpleGraph V) u ↔ S = {u} :=
  mem_connectedInducedSubgraphSetAt_iff_of_isIndepSet fun _ _ _ _ _ hadj ↦ hadj

@[simp] theorem connectedInducedSubgraphCount_bot :
    connectedInducedSubgraphCount (⊥ : SimpleGraph V) = Nat.card V := by
  rw [connectedInducedSubgraphCount_def]
  exact Nat.card_congr
    { toFun := fun S ↦ (mem_connectedInducedSubgraphSet_bot_iff.mp S.2).choose
      invFun := fun v ↦ ⟨{v}, singleton_mem_connectedInducedSubgraphSet (G := ⊥) v⟩
      left_inv := fun S ↦
        Subtype.ext (mem_connectedInducedSubgraphSet_bot_iff.mp S.2).choose_spec.symm
      right_inv := fun v ↦ Set.singleton_injective (mem_connectedInducedSubgraphSet_bot_iff.mp
        (singleton_mem_connectedInducedSubgraphSet (G := ⊥) v)).choose_spec.symm }

@[simp] theorem connectedInducedSubgraphCountAt_bot (u : V) :
    connectedInducedSubgraphCountAt (⊥ : SimpleGraph V) u = 1 := by
  rw [connectedInducedSubgraphCountAt_def, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun S T ↦ Subtype.ext ((mem_connectedInducedSubgraphSetAt_bot_iff.mp S.2).trans
    (mem_connectedInducedSubgraphSetAt_bot_iff.mp T.2).symm)⟩,
    ⟨⟨{u}, singleton_mem_connectedInducedSubgraphSetAt u⟩⟩⟩

/-- Every simple graph `G` on a finite vertex type has at least `Nat.card V` connected induced
subgraphs (the singletons). -/
theorem natCard_le_connectedInducedSubgraphCount [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ connectedInducedSubgraphCount G :=
  connectedInducedSubgraphCount_bot (V := V) ▸ connectedInducedSubgraphCount_mono bot_le

/-- On a finite vertex type, $\eta(G) = |V|$ if and only if $G = \bot$. -/
theorem connectedInducedSubgraphCount_eq_natCard_iff [Finite V] {G : SimpleGraph V} :
    connectedInducedSubgraphCount G = Nat.card V ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ connectedInducedSubgraphCount_bot⟩
  by_contra hne
  have hlt := connectedInducedSubgraphCount_lt_of_le_of_ne (bot_le : ⊥ ≤ G) (Ne.symm hne)
  exact lt_irrefl _ (connectedInducedSubgraphCount_bot (V := V) ▸ h ▸ hlt)

private lemma induce_compl_singleton_starGraph (r : V) :
    (starGraph r).induce ({r}ᶜ : Set V) = ⊥ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨fun h ↦ (starGraph_adj.mp h).2.elim hx hy, False.elim⟩

@[simp] theorem connectedInducedSubgraphCountAt_starGraph_self [Finite V] (r : V) :
    connectedInducedSubgraphCountAt (starGraph r) r = 2 ^ (Nat.card V - 1) :=
  connectedInducedSubgraphCountAt_of_isUniversal isUniversal_starGraph_self

/-- The star graph `starGraph r` on a finite vertex type `V` has $2^{|V| - 1} + (|V| - 1)$
connected induced subgraphs. -/
@[simp] theorem connectedInducedSubgraphCount_starGraph [Finite V] (r : V) :
    connectedInducedSubgraphCount (starGraph r) = 2 ^ (Nat.card V - 1) + (Nat.card V - 1) := by
  rw [connectedInducedSubgraphCount_eq_induce_compl_singleton_add (starGraph r) r,
    induce_compl_singleton_starGraph, connectedInducedSubgraphCount_bot,
    natCard_compl_singleton, connectedInducedSubgraphCountAt_starGraph_self, add_comm]

/-- For a non-center vertex `v ≠ r` of `starGraph r` on a finite vertex type,
$\eta(S_{|V|})_v = 1 + 2^{|V| - 2}$. -/
theorem connectedInducedSubgraphCountAt_starGraph_of_ne [Finite V] {r v : V} (hv : v ≠ r) :
    connectedInducedSubgraphCountAt (starGraph r) v = 1 + 2 ^ (Nat.card V - 2) := by
  have heq : connectedInducedSubgraphSetAt (starGraph r) v =
      {{v}} ∪ {S : Set V | ({r, v} : Set V) ⊆ S} := by
    ext S
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · by_cases hSv : S = {v}
      · exact .inl hSv
      · obtain ⟨w, hwS, hwN⟩ :=
          nonempty_inter_neighborSet_of_mem_connectedInducedSubgraphSetAt hS hSv
        rw [mem_neighborSet, starGraph_adj] at hwN
        exact (hwN.2.resolve_left hv) ▸ .inr ⟨hwS, (mem_connectedInducedSubgraphSetAt_iff.mp hS).1⟩
    · rintro (rfl | ⟨hrS, hvS⟩)
      · exact singleton_mem_connectedInducedSubgraphSetAt v
      · exact mem_connectedInducedSubgraphSetAt_iff_mem.mpr ⟨hvS,
          mem_connectedInducedSubgraphSet_of_forall_adj hrS fun _ _ hxr ↦
            starGraph_center_adj hxr.symm⟩
  have hdisj : Disjoint ({{v}} : Set (Set V)) {S : Set V | ({r, v} : Set V) ⊆ S} := by
    rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq, Set.insert_subset_iff]
    exact fun h ↦ hv (Set.mem_singleton_iff.mp h.1).symm
  rw [connectedInducedSubgraphCountAt_def, heq, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj,
    Set.ncard_singleton, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (setComplEquivSuperset ({r, v} : Set V)), natCard_set_eq]
  have hpair := Set.ncard_add_ncard_compl ({r, v} : Set V)
  rw [Set.ncard_pair hv.symm, ← Nat.card_coe_set_eq] at hpair
  have hcard : Nat.card (({r, v} : Set V)ᶜ : Set V) = Nat.card V - 2 := by omega
  rw [hcard]

/-- If there are no edges of `G` between `A` and `Aᶜ` and `u ∈ A`, then every connected induced
subgraph containing `u` lies in `A`. -/
theorem connectedInducedSubgraphCountAt_of_compl_no_edges {G : SimpleGraph V} {A : Set V} {u : V}
    (hu : u ∈ A) (hno : ∀ a ∈ A, ∀ b ∉ A, ¬ G.Adj a b) :
    connectedInducedSubgraphCountAt G u = connectedInducedSubgraphCountAt (G.induce A) ⟨u, hu⟩ := by
  rw [connectedInducedSubgraphCountAt_induce, connectedInducedSubgraphCountAt_def]
  refine Nat.card_congr
    { toFun := fun S ↦ ⟨S.1, ?_, S.2⟩
      invFun := fun S ↦ ⟨S.1, S.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hunion : S.1 ⊆ A ∪ Aᶜ := by rw [Set.union_compl_self]; exact Set.subset_univ _
  have hS := mem_connectedInducedSubgraphSetAt_iff_mem.mp S.2
  exact ((mem_connectedInducedSubgraphSet_union_disjoint_iff hunion disjoint_compl_right hno).mp
    hS.2).elim And.left fun h ↦ (h.1 hS.1 hu).elim

/-- Additivity of $\eta(G)$ across a vertex partition $(A, Aᶜ)$ with no crossing edges on a finite
vertex type. -/
theorem connectedInducedSubgraphCount_of_compl_no_edges [Finite V] {G : SimpleGraph V}
    {A : Set V} (hno : ∀ a ∈ A, ∀ b ∉ A, ¬ G.Adj a b) :
    connectedInducedSubgraphCount G =
      connectedInducedSubgraphCount (G.induce A) +
        connectedInducedSubgraphCount (G.induce Aᶜ) := by
  have heq : connectedInducedSubgraphSet G =
      {S : Set V | S ⊆ A ∧ S ∈ connectedInducedSubgraphSet G} ∪
        {S : Set V | S ⊆ Aᶜ ∧ S ∈ connectedInducedSubgraphSet G} := by
    ext S
    have hunion : S ⊆ A ∪ Aᶜ := by rw [Set.union_compl_self]; exact Set.subset_univ S
    exact mem_connectedInducedSubgraphSet_union_disjoint_iff hunion disjoint_compl_right hno
  have hdisj : Disjoint {S : Set V | S ⊆ A ∧ S ∈ connectedInducedSubgraphSet G}
      {S : Set V | S ⊆ Aᶜ ∧ S ∈ connectedInducedSubgraphSet G} := by
    rw [Set.disjoint_left]
    intro S ⟨hSA, hS⟩ ⟨hSAc, _⟩
    obtain ⟨z, hz⟩ := nonempty_of_mem_connectedInducedSubgraphSet hS
    exact hSAc hz (hSA hz)
  rw [connectedInducedSubgraphCount_def, heq, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← connectedInducedSubgraphCount_induce,
    ← connectedInducedSubgraphCount_induce]

/-- Convexity inequality $2^a + 2^b \le 2 + 2^{a + b - 1}$ for positive natural numbers $a, b$. -/
theorem two_pow_add_two_pow_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 + 2 ^ (a + b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hsub : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
  rw [hsub]
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := a'))
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := b'))
  have h1 : 2 ^ (a' + 1) = 2 * (u + 1) := by rw [pow_succ', hu]
  have h2 : 2 ^ (b' + 1) = 2 * (v + 1) := by rw [pow_succ', hv]
  have h3 : 2 ^ (a' + b' + 1) = 2 * ((u + 1) * (v + 1)) := by rw [pow_succ', pow_add, hu, hv]
  rw [h1, h2, h3]
  have hid : 2 + 2 * ((u + 1) * (v + 1)) = 2 * (u * v) + (2 * (u + 1) + 2 * (v + 1)) := by ring
  omega

/-- Strict convexity inequality $2^a + 2^b < 2 + 2^{a + b - 1}$ for natural numbers
$a, b \ge 2$. -/
theorem two_pow_add_two_pow_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    2 ^ a + 2 ^ b < 2 + 2 ^ (a + b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ a)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ b)
  have hsub : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
  rw [hsub]
  have hu2 : 2 ≤ 2 ^ a' := (pow_one 2).symm ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hv2 : 2 ≤ 2 ^ b' := (pow_one 2).symm ▸ Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hu2
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le' hv2
  have h1 : 2 ^ (a' + 1) = 2 * (u + 2) := by rw [pow_succ', hu]
  have h2 : 2 ^ (b' + 1) = 2 * (v + 2) := by rw [pow_succ', hv]
  have h3 : 2 ^ (a' + b' + 1) = 2 * ((u + 2) * (v + 2)) := by rw [pow_succ', pow_add, hu, hv]
  rw [h1, h2, h3]
  have hid : 2 + 2 * ((u + 2) * (v + 2)) =
      2 * ((u + 1) * (v + 1)) + (2 * (u + 2) + 2 * (v + 2)) := by ring
  have hpos : 0 < (u + 1) * (v + 1) := Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)
  omega

/-- Every disconnected simple graph `G` on a finite vertex type of cardinality at least `2` has at
most $2^{|V| - 1}$ connected induced subgraphs. -/
theorem connectedInducedSubgraphCount_le_of_not_connected [Finite V] {G : SimpleGraph V}
    (hcard : 2 ≤ Nat.card V) (hconn : ¬ G.Connected) :
    connectedInducedSubgraphCount G ≤ 2 ^ (Nat.card V - 1) := by
  have hneV : Nonempty V := (Nat.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hcard)).1
  have hnotpre : ¬ G.Preconnected := fun hpre ↦ hconn ⟨hpre⟩
  unfold Preconnected at hnotpre
  push Not at hnotpre
  obtain ⟨u, v, huv⟩ := hnotpre
  let A : Set V := (G.connectedComponentMk u).supp
  have huA : u ∈ A := ConnectedComponent.connectedComponentMk_mem
  have hvAc : v ∈ Aᶜ := by
    change ¬ v ∈ (G.connectedComponentMk u).supp
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
    exact huv
  have hno : ∀ a ∈ A, ∀ b ∉ A, ¬ G.Adj a b := fun _ ha _ hb hadj ↦
    hb (((G.connectedComponentMk u).mem_supp_congr_adj hadj).mp ha)
  rw [connectedInducedSubgraphCount_of_compl_no_edges hno]
  have hleA := connectedInducedSubgraphCount_le_two_pow_sub_one (G.induce A)
  have hleAc := connectedInducedSubgraphCount_le_two_pow_sub_one (G.induce Aᶜ)
  have hcardA : 1 ≤ Nat.card A := by
    have : Nonempty A := ⟨⟨u, huA⟩⟩
    exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hcardAc : 1 ≤ Nat.card (Aᶜ : Set V) := by
    have : Nonempty (Aᶜ : Set V) := ⟨⟨v, hvAc⟩⟩
    exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hsum : Nat.card A + Nat.card (Aᶜ : Set V) = Nat.card V := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
  have hpow := hsum ▸ two_pow_add_two_pow_le hcardA hcardAc
  have hp1 : 1 ≤ 2 ^ Nat.card A := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ Nat.card (Aᶜ : Set V) := Nat.one_le_two_pow
  omega

end Families

end Papers.arxiv_2303_01964
