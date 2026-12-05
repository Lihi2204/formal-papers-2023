module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A contraction-recursive
   algorithm for treewidth", arXiv:2307.01318, https://arxiv.org/abs/2307.01318. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import PaperLib.Combinatorics.GraphMinor.CliqueSum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Preliminaries: Open Neighborhoods, Induced Components, Clique Splits, and Contractors

Foundational graph-theoretic definitions and lemmas for Section 2 (`sec:prelim`) of Hisao Tamaki,
*A contraction-recursive algorithm for treewidth* (`arXiv:2307.01318`), built on canonical
`SimpleGraph`, `IsTreeDecomposition`, `treewidth`, `IsChordal`, `IsMinVertexSep`, `IsMinor`, and
`contractEdge` carriers.

## Main definitions

* `openNeighborhood`, `IsAntiCompleteBetween`, `IsConnectedComponentOf`, `connectedComponentOf`,
  `IsMinimalSeparator`, `IsFullComponentOf`: open neighborhoods $N_G(U)$, induced connected
  components $\mathcal{C}(U)$, minimal separators, and full components (`main.tex:331-343`,
  `384-392`).
* `IsContractor`, `contractGraph`, `IsContractionOf`: general connected-partition contractors
  $\gamma$, contractions $G / \gamma$, and the graph contraction relation (`main.tex:495-508`).

## Main results

* `isMinVertexSep_iff_exists_isFullComponentOf`,
  `isMinimalSeparator_iff_exists_two_isFullComponentOf`: full-component characterizations of
  minimal separators.
* `isChordal_of_clique_sep`, `treewidth_of_clique_sep`, `isChordal_deleteBetween_of_isClique`:
  chordality and exact treewidth across clique separations via `SimpleGraph.cliqueSum`.
* `IsContractor.isMinor`, `IsContractor.treewidth_le`, `IsContractor.of_adj_contractEdge`,
  `IsContractor.comp`, `IsContractionOf.trans`, `IsContractionOf.treewidth_le`: contractor and
  contraction monotonicity and composition.
-/

public section

namespace Papers.arxiv_2307_01318

open SimpleGraph

/-! ### 1. Open Neighborhoods, Induced Components, and Minimal Separators -/

section NeighborhoodsAndComponents

variable {V : Type*}

/-- The open neighborhood $N_G(U) = (\bigcup_{u \in U} N_G(u)) \setminus U$ of a vertex subset
`U ⊆ V` in `G` (Section 2, `main.tex:331-333`). -/
def openNeighborhood (G : SimpleGraph V) (U : Set V) : Set V :=
  {v : V | v ∉ U ∧ ∃ u ∈ U, G.Adj u v}

/-- Membership characterization for `openNeighborhood`. -/
theorem mem_openNeighborhood_iff {G : SimpleGraph V} {U : Set V} {v : V} :
    v ∈ openNeighborhood G U ↔ v ∉ U ∧ ∃ u ∈ U, G.Adj u v := Iff.rfl

/-- `U` is disjoint from its open neighborhood `openNeighborhood G U`. -/
theorem disjoint_openNeighborhood (G : SimpleGraph V) (U : Set V) :
    Disjoint U (openNeighborhood G U) :=
  Set.disjoint_left.mpr fun _ hvU hvN ↦ hvN.1 hvU

/-- The open neighborhood of `Set.univ` is empty. -/
@[simp]
theorem openNeighborhood_univ (G : SimpleGraph V) : openNeighborhood G Set.univ = ∅ := by
  ext v; simp [mem_openNeighborhood_iff]

/-- The open neighborhood of `∅` is empty. -/
@[simp]
theorem openNeighborhood_empty (G : SimpleGraph V) : openNeighborhood G ∅ = ∅ := by
  ext v; simp [mem_openNeighborhood_iff]

/-- The open neighborhood of a singleton `{v}` equals `G.neighborSet v`. -/
@[simp]
theorem openNeighborhood_singleton (G : SimpleGraph V) (v : V) :
    openNeighborhood G {v} = G.neighborSet v := by
  ext u
  simp only [mem_openNeighborhood_iff, Set.mem_singleton_iff, exists_eq_left, mem_neighborSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- Monotonicity of `openNeighborhood` in the graph `G ≤ H`. -/
theorem openNeighborhood_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (U : Set V) :
    openNeighborhood G U ⊆ openNeighborhood H U :=
  fun _ ⟨hvU, u, huU, huv⟩ ↦ ⟨hvU, u, huU, hGH huv⟩

/-- Two subsets `A, B ⊆ V` are anti-complete in `G` if no edge of `G` joins `A` to `B`. -/
def IsAntiCompleteBetween (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ¬ G.Adj a b

/-- Characterization of `IsAntiCompleteBetween`. -/
theorem isAntiCompleteBetween_iff {G : SimpleGraph V} {A B : Set V} :
    IsAntiCompleteBetween G A B ↔ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ¬ G.Adj a b := Iff.rfl

/-- Anti-completeness forbids edges between `A` and `B`. -/
theorem IsAntiCompleteBetween.not_adj {G : SimpleGraph V} {A B : Set V}
    (h : IsAntiCompleteBetween G A B) {a b : V} (ha : a ∈ A) (hb : b ∈ B) : ¬ G.Adj a b :=
  h ha hb

/-- Symmetry of `IsAntiCompleteBetween`. -/
theorem IsAntiCompleteBetween.symm {G : SimpleGraph V} {A B : Set V}
    (h : IsAntiCompleteBetween G A B) : IsAntiCompleteBetween G B A :=
  fun _ hb _ ha hab ↦ h ha hb hab.symm

/-- A subset `C ⊆ V` is a connected component of `G[U]` (`C ∈ C(U)`) if `C ⊆ U`, `G.induce C` is
connected, and `C` has no edges to `U \ C` (Section 2, `main.tex:335-341`). -/
def IsConnectedComponentOf (G : SimpleGraph V) (U C : Set V) : Prop :=
  C ⊆ U ∧ (G.induce C).Connected ∧ IsAntiCompleteBetween G C (U \ C)

/-- Characterization of `IsConnectedComponentOf`. -/
theorem isConnectedComponentOf_iff {G : SimpleGraph V} {U C : Set V} :
    IsConnectedComponentOf G U C ↔
      C ⊆ U ∧ (G.induce C).Connected ∧ IsAntiCompleteBetween G C (U \ C) := Iff.rfl

/-- A connected component of `G[U]` is contained in `U`. -/
theorem IsConnectedComponentOf.subset {G : SimpleGraph V} {U C : Set V}
    (h : IsConnectedComponentOf G U C) : C ⊆ U := h.1

/-- A connected component of `G[U]` induces a connected subgraph. -/
theorem IsConnectedComponentOf.connected {G : SimpleGraph V} {U C : Set V}
    (h : IsConnectedComponentOf G U C) : (G.induce C).Connected := h.2.1

/-- A connected component of `G[U]` is anti-complete to `U \ C`. -/
theorem IsConnectedComponentOf.antiComplete {G : SimpleGraph V} {U C : Set V}
    (h : IsConnectedComponentOf G U C) : IsAntiCompleteBetween G C (U \ C) := h.2.2

/-- Every connected component of `G[U]` is nonempty. -/
theorem IsConnectedComponentOf.nonempty {G : SimpleGraph V} {U C : Set V}
    (h : IsConnectedComponentOf G U C) : C.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := h.2.1.nonempty; exact ⟨v, hv⟩

/-- Any walk inside `U` starting in `C` stays in `C` when `C` is anti-complete to `U \ C`. -/
theorem walk_mem_of_antiComplete {G : SimpleGraph V} {U C : Set V}
    (hanti : IsAntiCompleteBetween G C (U \ C)) {x y : V} (p : G.Walk x y)
    (hx : x ∈ C) (hp : ∀ w ∈ p.support, w ∈ U) : y ∈ C := by
  induction p with
  | nil => exact hx
  | @cons a b _ hab _ ih =>
    have hbC : b ∈ C := by
      by_contra hbnotC; exact hanti hx ⟨hp b (by simp), hbnotC⟩ hab
    exact ih hbC fun w hw ↦ hp w (by simp [hw])

/-- Any connected subset `D ⊆ U` meeting a connected component `C` of `G[U]` is contained in `C`. -/
theorem IsConnectedComponentOf.subset_of_connected {G : SimpleGraph V} {U C D : Set V}
    (hC : IsConnectedComponentOf G U C) (hD : (G.induce D).Connected)
    (hDU : D ⊆ U) (hinter : (C ∩ D).Nonempty) : D ⊆ C := by
  obtain ⟨x, hxC, hxD⟩ := hinter
  intro y hyD
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hD.preconnected ⟨x, hxD⟩ ⟨y, hyD⟩)
  exact walk_mem_of_antiComplete hC.2.2 p hxC fun w hw ↦ hDU (hp w hw)

/-- Any two connected components of `G[U]` are either equal or disjoint. -/
theorem IsConnectedComponentOf.eq_or_disjoint {G : SimpleGraph V} {U C₁ C₂ : Set V}
    (h₁ : IsConnectedComponentOf G U C₁) (h₂ : IsConnectedComponentOf G U C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ := by
  classical
  by_cases h : (C₁ ∩ C₂).Nonempty
  · exact Or.inl (Set.Subset.antisymm
      (h₂.subset_of_connected h₁.2.1 h₁.1 (Set.inter_comm C₁ C₂ ▸ h))
      (h₁.subset_of_connected h₂.2.1 h₂.1 h))
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- Equal connected components from a shared vertex. -/
theorem IsConnectedComponentOf.eq_of_mem {G : SimpleGraph V} {U C₁ C₂ : Set V} {x : V}
    (h₁ : IsConnectedComponentOf G U C₁) (h₂ : IsConnectedComponentOf G U C₂)
    (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ :=
  (h₁.eq_or_disjoint h₂).resolve_right fun hd ↦ Set.disjoint_left.mp hd hx₁ hx₂

/-- Every external neighbor of a connected component `C` of `G[Sᶜ]` lies in `S`. -/
theorem IsConnectedComponentOf.openNeighborhood_subset {G : SimpleGraph V} {S C : Set V}
    (hC : IsConnectedComponentOf G Sᶜ C) : openNeighborhood G C ⊆ S := by
  rintro v ⟨hvC, u, huC, huv⟩
  by_contra hvS
  exact hC.2.2 huC ⟨hvS, hvC⟩ huv

/-- The connected component of `G[U]` containing `x ∈ U`. -/
def connectedComponentOf (G : SimpleGraph V) (U : Set V) (x : V) (hx : x ∈ U) : Set V :=
  {y : V | ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- Membership characterization for `connectedComponentOf`. -/
theorem mem_connectedComponentOf_iff {G : SimpleGraph V} {U : Set V} {x y : V} (hx : x ∈ U) :
    y ∈ connectedComponentOf G U x hx ↔
      ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

/-- `x` belongs to `connectedComponentOf G U x hx`. -/
theorem self_mem_connectedComponentOf (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    x ∈ connectedComponentOf G U x hx := ⟨hx, .refl _⟩

private lemma mem_support_induce_of_mem_support {G : SimpleGraph V} {X : Set V} {u v : X}
    {p : G.Walk u.1 v.1} (hp : ∀ w ∈ p.support, w ∈ X) {w : V} (hw : w ∈ p.support) :
    (⟨w, hp w hw⟩ : X) ∈ (p.induce X hp).support := by
  have h1 : w ∈ ((p.induce X hp).map (Embedding.induce X).toHom).support := by
    rwa [Walk.map_induce p hp]
  rw [Walk.support_map, List.mem_map] at h1
  obtain ⟨z, hz, hzw⟩ := h1
  exact (Subtype.ext hzw : z = ⟨w, hp w hw⟩) ▸ hz

/-- `connectedComponentOf G U x hx` is a connected component of `G[U]`. -/
theorem isConnectedComponentOf_connectedComponentOf (G : SimpleGraph V) (U : Set V) {x : V}
    (hx : x ∈ U) : IsConnectedComponentOf G U (connectedComponentOf G U x hx) := by
  refine ⟨fun _ hy ↦ hy.1, ?_, fun a ha b hb hadj ↦ ?_⟩
  · rw [connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨x, self_mem_connectedComponentOf G U hx⟩⟩⟩
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (ha.2.symm.trans hb.2)
    refine reachable_induce_iff.mpr ⟨p, fun w hw ↦ ⟨hp w hw, ?_⟩⟩
    have hmem := mem_support_induce_of_mem_support (u := ⟨a, ha.1⟩) (v := ⟨b, hb.1⟩) hp hw
    exact ha.2.trans (Walk.reachable_of_mem_support (p.induce U hp).start_mem_support hmem)
  · exact hb.2 ⟨hb.1, ha.2.trans (Adj.reachable (G := G.induce U) hadj)⟩

/-- If `G[C]` is connected and `S = N_G(C)`, then `C` is automatically a connected component of
`G[Sᶜ]`. -/
theorem isConnectedComponentOf_compl_openNeighborhood {G : SimpleGraph V} {C : Set V}
    (hconn : (G.induce C).Connected) :
    IsConnectedComponentOf G (openNeighborhood G C)ᶜ C :=
  ⟨Set.subset_compl_iff_disjoint_right.mpr (disjoint_openNeighborhood G C), hconn,
    fun _ ha _ hb hab ↦ hb.1 ⟨hb.2, _, ha, hab⟩⟩

/-- A subset `S ⊆ V` is a **minimal separator** of `G` if there exist `u, v : V` such that `S`
is an inclusion-minimal `u`–`v` vertex separator in `G` (Section 2, `main.tex:384-392`). -/
def IsMinimalSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ u v : V, G.IsMinVertexSep u v S

/-- Characterization of `IsMinimalSeparator`. -/
theorem isMinimalSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsMinimalSeparator G S ↔ ∃ u v : V, G.IsMinVertexSep u v S := Iff.rfl

/-- A subset `C ⊆ V` is an **`S`-full component** of `G` if `C` is a connected component of
`G[Sᶜ]` whose open neighborhood `N_G(C)` equals `S`. -/
def IsFullComponentOf (G : SimpleGraph V) (S C : Set V) : Prop :=
  IsConnectedComponentOf G Sᶜ C ∧ openNeighborhood G C = S

/-- Characterization of `IsFullComponentOf`. -/
theorem isFullComponentOf_iff {G : SimpleGraph V} {S C : Set V} :
    IsFullComponentOf G S C ↔ IsConnectedComponentOf G Sᶜ C ∧ openNeighborhood G C = S := Iff.rfl

/-- Every `S`-full component is a connected component of `G[Sᶜ]`. -/
theorem IsFullComponentOf.isConnectedComponentOf {G : SimpleGraph V} {S C : Set V}
    (h : IsFullComponentOf G S C) : IsConnectedComponentOf G Sᶜ C := h.1

/-- Every `S`-full component has open neighborhood equal to `S`. -/
theorem IsFullComponentOf.openNeighborhood_eq {G : SimpleGraph V} {S C : Set V}
    (h : IsFullComponentOf G S C) : openNeighborhood G C = S := h.2

/-- Every `S`-full component is nonempty. -/
theorem IsFullComponentOf.nonempty {G : SimpleGraph V} {S C : Set V}
    (h : IsFullComponentOf G S C) : C.Nonempty := h.1.nonempty

/-- Every `S`-full component is disjoint from `S`. -/
theorem IsFullComponentOf.disjoint_sep {G : SimpleGraph V} {S C : Set V}
    (h : IsFullComponentOf G S C) : Disjoint C S :=
  Set.disjoint_left.mpr fun _ hxC hxS ↦ h.1.1 hxC hxS

private lemma exists_adj_of_walk_exit {G : SimpleGraph V} {S C : Set V}
    (hanti : IsAntiCompleteBetween G C (Sᶜ \ C)) {w x y : V} (p : G.Walk x y)
    (hx : x ∈ C) (hy : y ∉ C) (hp : ∀ z ∈ p.support, z ∈ S → z = w) :
    ∃ c ∈ C, G.Adj c w := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b _ hab _ ih =>
    classical
    by_cases hbC : b ∈ C
    · exact ih hbC hy fun z hz hzS ↦ hp z (by simp [hz]) hzS
    · by_cases hbS : b ∈ S
      · exact ⟨a, hx, (hp b (by simp) hbS) ▸ hab⟩
      · exact (hanti hx ⟨hbS, hbC⟩ hab).elim

/-- Full-component characterization of minimal `u`–`v` vertex separators. -/
theorem isMinVertexSep_iff_exists_isFullComponentOf {G : SimpleGraph V} {u v : V} {S : Set V} :
    G.IsMinVertexSep u v S ↔
      ∃ Cu Cv : Set V, IsFullComponentOf G S Cu ∧ IsFullComponentOf G S Cv ∧
        Disjoint Cu Cv ∧ u ∈ Cu ∧ v ∈ Cv := by
  constructor
  · intro hmin
    obtain ⟨⟨hu, hv, _⟩, _⟩ := isMinVertexSep_iff.mp hmin
    obtain ⟨_, _, hnotReach⟩ := isVertexSep_iff_not_reachable_induce_compl.mp hmin.1
    let Cu := connectedComponentOf G Sᶜ u hu
    let Cv := connectedComponentOf G Sᶜ v hv
    have hCu := isConnectedComponentOf_connectedComponentOf G Sᶜ hu
    have hCv := isConnectedComponentOf_connectedComponentOf G Sᶜ hv
    have hdisj : Disjoint Cu Cv :=
      Set.disjoint_left.mpr fun _ hxu hxv ↦ hnotReach (hxu.2.trans hxv.2.symm)
    have hfull : ∀ (a b : V) (ha : a ∉ S) (hb : b ∉ S),
        G.IsMinVertexSep a b S →
        Disjoint (connectedComponentOf G Sᶜ a ha) (connectedComponentOf G Sᶜ b hb) →
        S ⊆ openNeighborhood G (connectedComponentOf G Sᶜ a ha) := by
      intro a b ha hb hminab hdisjab w hwS
      have hCa := isConnectedComponentOf_connectedComponentOf G Sᶜ ha
      refine ⟨fun hwC ↦ hCa.1 hwC hwS, ?_⟩
      have hnotSep : ¬ G.IsVertexSep a b (S \ {w}) := fun hsep' ↦ by
        have hEq : S \ {w} = S := hminab.2 Set.sdiff_subset hsep'
        have hw' : w ∈ S \ {w} := by rwa [hEq]
        exact hw'.2 rfl
      rw [isVertexSep_iff] at hnotSep
      push Not at hnotSep
      obtain ⟨p, hp⟩ := hnotSep (fun h ↦ ha h.1) (fun h ↦ hb h.1)
      have hp' : ∀ z ∈ p.support, z ∈ S → z = w := fun z hz hzS ↦ by
        by_contra hzw; exact hp z hz ⟨hzS, hzw⟩
      exact exists_adj_of_walk_exit hCa.2.2 p (self_mem_connectedComponentOf G Sᶜ ha)
        (Set.disjoint_right.mp hdisjab (self_mem_connectedComponentOf G Sᶜ hb)) hp'
    exact ⟨Cu, Cv,
      ⟨hCu, Set.Subset.antisymm hCu.openNeighborhood_subset (hfull u v hu hv hmin hdisj)⟩,
      ⟨hCv, Set.Subset.antisymm hCv.openNeighborhood_subset
        (hfull v u hv hu hmin.symm hdisj.symm)⟩,
      hdisj, self_mem_connectedComponentOf G Sᶜ hu, self_mem_connectedComponentOf G Sᶜ hv⟩
  · rintro ⟨Cu, Cv, hCu, hCv, hdisj, hu, hv⟩
    have hsep : G.IsVertexSep u v S := by
      refine isVertexSep_iff.mpr ⟨hCu.1.1 hu, hCv.1.1 hv, fun p ↦ ?_⟩
      by_contra! hp
      exact Set.disjoint_left.mp hdisj (walk_mem_of_antiComplete hCu.1.2.2 p hu hp) hv
    refine isMinVertexSep_iff.mpr ⟨hsep, fun T hTS hTsep ↦ Set.Subset.antisymm hTS fun w hwS ↦ ?_⟩
    by_contra hwT
    obtain ⟨_, x, hxCu, hxw⟩ := hCu.2.symm.subset hwS
    obtain ⟨_, y, hyCv, hyw⟩ := hCv.2.symm.subset hwS
    obtain ⟨p₁, hp₁⟩ := reachable_induce_iff.mp (hCu.1.2.1.preconnected ⟨u, hu⟩ ⟨x, hxCu⟩)
    obtain ⟨p₂, hp₂⟩ := reachable_induce_iff.mp (hCv.1.2.1.preconnected ⟨y, hyCv⟩ ⟨v, hv⟩)
    obtain ⟨z, hz, hzT⟩ := hTsep.2.2 (p₁.append (.cons hxw (.cons hyw.symm p₂)))
    have hzS : z ∈ S := hTS hzT
    rcases (Walk.mem_support_append_iff p₁ _).mp hz with h1 | h2
    · exact hCu.1.1 (hp₁ z h1) hzS
    · simp only [Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | rfl | h3
      · exact hCu.1.1 hxCu hzS
      · exact hwT hzT
      · exact hCv.1.1 (hp₂ z h3) hzS

/-- A subset `S ⊆ V` is a minimal separator of `G` if and only if `G[Sᶜ]` has at least two
disjoint `S`-full components. -/
theorem isMinimalSeparator_iff_exists_two_isFullComponentOf {G : SimpleGraph V} {S : Set V} :
    IsMinimalSeparator G S ↔
      ∃ C₁ C₂ : Set V, IsFullComponentOf G S C₁ ∧ IsFullComponentOf G S C₂ ∧ Disjoint C₁ C₂ := by
  constructor
  · rintro ⟨u, v, hmin⟩
    obtain ⟨Cu, Cv, hCu, hCv, hdisj, -, -⟩ := isMinVertexSep_iff_exists_isFullComponentOf.mp hmin
    exact ⟨Cu, Cv, hCu, hCv, hdisj⟩
  · rintro ⟨C₁, C₂, hC₁, hC₂, hdisj⟩
    obtain ⟨u, hu⟩ := hC₁.nonempty
    obtain ⟨v, hv⟩ := hC₂.nonempty
    exact ⟨u, v, isMinVertexSep_iff_exists_isFullComponentOf.mpr ⟨C₁, C₂, hC₁, hC₂, hdisj, hu, hv⟩⟩

/-- In a connected graph `G`, a nonempty subset `B` has empty open neighborhood iff `B = univ`. -/
theorem openNeighborhood_eq_empty_iff_eq_univ {G : SimpleGraph V} (hG : G.Connected) {B : Set V}
    (hBne : B.Nonempty) : openNeighborhood G B = ∅ ↔ B = Set.univ := by
  refine ⟨fun hEmpty ↦ Set.eq_univ_of_forall fun v ↦ ?_, fun hEq ↦ hEq ▸ openNeighborhood_univ G⟩
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨p⟩ := hG b₀ v
  have hanti : IsAntiCompleteBetween G B (Set.univ \ B) := fun a ha b hb hab ↦ by
    have hmem : b ∈ openNeighborhood G B := ⟨hb.2, a, ha, hab⟩
    rw [hEmpty] at hmem; exact hmem
  exact walk_mem_of_antiComplete hanti p hb₀ (fun _ _ ↦ trivial)

end NeighborhoodsAndComponents

/-! ### 2. Clique-Separator Splitting via `SimpleGraph.cliqueSum` -/

section CliqueSplit

variable {V : Type*}

private def cliqueCopyLeft (G : SimpleGraph V) {A S : Set V} (hcl : G.IsClique S) :
    Copy (completeGraph S) (G.induce (A ∪ S)) where
  toHom :=
    { toFun := fun s ↦ ⟨s.1, Or.inr s.2⟩
      map_rel' := fun {s₁ s₂} hne ↦ hcl s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hne) }
  injective' _ _ h := Subtype.ext (congrArg (Subtype.val : (A ∪ S : Set V) → V) h)

private noncomputable def cliqueSplitIso (G : SimpleGraph V) {A B S : Set V}
    (hAB : Disjoint A B) (hcov : A ∪ B ∪ S = Set.univ)
    (hanti : IsAntiCompleteBetween G A B) (hcl : G.IsClique S) :
    SimpleGraph.cliqueSum (cliqueCopyLeft G (A := A) hcl) (cliqueCopyLeft G (A := B) hcl) ≃g G := by
  classical
  let g₁ := cliqueCopyLeft G (A := A) hcl
  let g₂ := cliqueCopyLeft G (A := B) hcl
  have hmemB : ∀ {x : V}, x ∉ A ∪ S → x ∈ B ∪ S := fun {x} hx ↦ by
    have hu : x ∈ A ∪ B ∪ S := hcov.symm ▸ Set.mem_univ x
    rcases hu with (hA | hB) | hS
    · exact (hx (Or.inl hA)).elim
    · exact Or.inl hB
    · exact (hx (Or.inr hS)).elim
  have hlift : ∀ x y : (A ∪ S : Set V) ⊕ (B ∪ S : Set V),
      (amalgSetoid g₁ g₂).r x y → Sum.elim Subtype.val Subtype.val x =
        Sum.elim Subtype.val Subtype.val y := by
    intro x y hxy
    rcases (amalgSetoid_rel_iff_of_injective g₁.injective g₂.injective).mp hxy with
      rfl | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · rfl
    · rfl
    · rfl
  let toFun : Quotient (amalgSetoid g₁ g₂) → V :=
    Quotient.lift (Sum.elim Subtype.val Subtype.val) hlift
  let invFun : V → Quotient (amalgSetoid g₁ g₂) := fun x ↦
    if hx : x ∈ A ∪ S then amalgInl g₁ g₂ ⟨x, hx⟩ else amalgInr g₁ g₂ ⟨x, hmemB hx⟩
  have hto_inl (x : (A ∪ S : Set V)) : toFun (amalgInl g₁ g₂ x) = x.1 := by
    rw [amalgInl_def]; rfl
  have hto_inr (y : (B ∪ S : Set V)) : toFun (amalgInr g₁ g₂ y) = y.1 := by
    rw [amalgInr_def]; rfl
  refine
    { toEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := fun q ↦ by
            rcases exists_amalgInl_or_amalgInr (f₁ := g₁) (f₂ := g₂) q with ⟨x, rfl⟩ | ⟨y, rfl⟩
            · simp only [invFun, hto_inl, x.2, ↓reduceDIte]
            · simp only [invFun, hto_inr]
              split_ifs with hy
              · have hyS : y.1 ∈ S := by
                  rcases hy with hA | hS
                  · rcases y.2 with hB | hS
                    · exact (Set.disjoint_left.mp hAB hA hB).elim
                    · exact hS
                  · exact hS
                exact amalgInl_apply_f₁_eq_amalgInr g₁ g₂ ⟨y.1, hyS⟩
              · rfl
          right_inv := fun x ↦ by
            simp only [invFun]
            split_ifs with hx
            · exact hto_inl ⟨x, hx⟩
            · exact hto_inr ⟨x, hmemB hx⟩ }
      map_rel_iff' := by
        intro c₁ c₂
        change G.Adj (toFun c₁) (toFun c₂) ↔ (cliqueSum g₁ g₂).Adj c₁ c₂
        rw [hSum_adj_iff]
        constructor
        · intro hadj
          have hmem : ∀ q : Quotient (amalgSetoid g₁ g₂),
              (toFun q ∈ A ∪ S →
                ∃ x : (A ∪ S : Set V), x.1 = toFun q ∧ amalgInl g₁ g₂ x = q) ∧
              (toFun q ∈ B ∪ S →
                ∃ y : (B ∪ S : Set V), y.1 = toFun q ∧ amalgInr g₁ g₂ y = q) := by
            intro q
            rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
            · refine ⟨fun _ ↦ ⟨x, (hto_inl x).symm, rfl⟩, fun hB ↦ ?_⟩
              rw [hto_inl] at hB
              have hxS : x.1 ∈ S := by
                rcases x.2 with hA | hS
                · rcases hB with hB' | hS
                  · exact (Set.disjoint_left.mp hAB hA hB').elim
                  · exact hS
                · exact hS
              exact ⟨⟨x.1, Or.inr hxS⟩, (hto_inl x).symm,
                (amalgInl_apply_f₁_eq_amalgInr g₁ g₂ ⟨x.1, hxS⟩).symm⟩
            · refine ⟨fun hA ↦ ?_, fun _ ↦ ⟨y, (hto_inr y).symm, rfl⟩⟩
              rw [hto_inr] at hA
              have hyS : y.1 ∈ S := by
                rcases hA with hA' | hS
                · rcases y.2 with hB | hS
                  · exact (Set.disjoint_left.mp hAB hA' hB).elim
                  · exact hS
                · exact hS
              exact ⟨⟨y.1, Or.inr hyS⟩, (hto_inr y).symm,
                amalgInl_apply_f₁_eq_amalgInr g₁ g₂ ⟨y.1, hyS⟩⟩
          by_cases h1A : toFun c₁ ∈ A ∪ S
          · by_cases h2A : toFun c₂ ∈ A ∪ S
            · obtain ⟨x₁, hx₁, rfl⟩ := (hmem c₁).1 h1A
              obtain ⟨x₂, hx₂, rfl⟩ := (hmem c₂).1 h2A
              exact Or.inl ⟨x₁, x₂, by simpa [hx₁, hx₂] using hadj, rfl, rfl⟩
            · have h2B : toFun c₂ ∈ B := (hmemB h2A).resolve_right fun hS ↦ h2A (Or.inr hS)
              have h1S : toFun c₁ ∈ S :=
                h1A.resolve_left fun hA ↦ hanti hA h2B hadj
              obtain ⟨y₁, hy₁, rfl⟩ := (hmem c₁).2 (Or.inr h1S)
              obtain ⟨y₂, hy₂, rfl⟩ := (hmem c₂).2 (Or.inl h2B)
              exact Or.inr ⟨y₁, y₂, by simpa [hy₁, hy₂] using hadj, rfl, rfl⟩
          · have h1B : toFun c₁ ∈ B := (hmemB h1A).resolve_right fun hS ↦ h1A (Or.inr hS)
            have h2BS : toFun c₂ ∈ B ∪ S := by
              by_cases h2A : toFun c₂ ∈ A
              · exact (hanti h2A h1B hadj.symm).elim
              · have hu : toFun c₂ ∈ A ∪ B ∪ S := hcov.symm ▸ Set.mem_univ _
                rcases hu with (hA | hB) | hS
                · exact (h2A hA).elim
                · exact Or.inl hB
                · exact Or.inr hS
            obtain ⟨y₁, hy₁, rfl⟩ := (hmem c₁).2 (Or.inl h1B)
            obtain ⟨y₂, hy₂, rfl⟩ := (hmem c₂).2 h2BS
            exact Or.inr ⟨y₁, y₂, by simpa [hy₁, hy₂] using hadj, rfl, rfl⟩
        · rintro (⟨x₁, x₂, hxy, rfl, rfl⟩ | ⟨y₁, y₂, hxy, rfl, rfl⟩)
          · rwa [hto_inl, hto_inl]
          · rwa [hto_inr, hto_inr] }

/-- If `A`, `B`, `S` partition `V` with no `G`-edges between `A` and `B`, `S` is a clique of `G`,
and both `G[A ∪ S]` and `G[B ∪ S]` are chordal, then `G` is chordal. -/
theorem isChordal_of_clique_sep {G : SimpleGraph V} {A B S : Set V}
    (hAB : Disjoint A B) (hcov : A ∪ B ∪ S = Set.univ)
    (hanti : IsAntiCompleteBetween G A B) (hcl : G.IsClique S)
    (h₁ : (G.induce (A ∪ S)).IsChordal) (h₂ : (G.induce (B ∪ S)).IsChordal) : G.IsChordal :=
  ((cliqueSplitIso G hAB hcov hanti hcl).isChordal_iff).mp (h₁.cliqueSum h₂ _ _)

/-- Exact treewidth formula across a clique separator `S` partitioning `V` into `A`, `B`, `S`
with no edges between `A` and `B`. -/
theorem treewidth_of_clique_sep [Finite V] {G : SimpleGraph V} {A B S : Set V}
    (hAB : Disjoint A B) (hcov : A ∪ B ∪ S = Set.univ)
    (hanti : IsAntiCompleteBetween G A B) (hcl : G.IsClique S) :
    G.treewidth = max (G.induce (A ∪ S)).treewidth (G.induce (B ∪ S)).treewidth := by
  have hEq := (cliqueSplitIso G hAB hcov hanti hcl).treewidth_eq
  rw [← hEq]
  exact treewidth_cliqueSum (cliqueCopyLeft G (A := A) hcl) (cliqueCopyLeft G (A := B) hcl)

/-- Deleting all edges between `A` and `B` from a chordal graph `H` preserves chordality whenever
`A`, `B`, `S` partition `V` and `S` is a clique of `H`. -/
theorem isChordal_deleteBetween_of_isClique {H : SimpleGraph V} {A B S : Set V}
    (hH : H.IsChordal) (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hcov : A ∪ B ∪ S = Set.univ) (hcl : H.IsClique S) :
    let H' : SimpleGraph V :=
      { Adj := fun u v ↦ H.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
        symm := ⟨fun _ _ ⟨hadj, hno⟩ ↦
          ⟨hadj.symm, fun h ↦ hno (h.elim (fun ⟨hb, ha⟩ ↦ Or.inr ⟨ha, hb⟩)
            (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩))⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩ }
    H'.IsChordal := by
  intro H'
  have hanti : IsAntiCompleteBetween H' A B := fun _ ha _ hb ⟨_, hno⟩ ↦ hno (Or.inl ⟨ha, hb⟩)
  have hcl' : H'.IsClique S := fun u hu v hv hne ↦ ⟨hcl hu hv hne, fun h ↦
    h.elim (fun ⟨ha, _⟩ ↦ Set.disjoint_left.mp hAS ha hu)
      (fun ⟨hb, _⟩ ↦ Set.disjoint_left.mp hBS hb hu)⟩
  have hEq₁ : H'.induce (A ∪ S) = H.induce (A ∪ S) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun h ↦ h.elim ?_ ?_⟩⟩
    · rintro ⟨_, hvB⟩
      exact hv.elim (fun hvA ↦ Set.disjoint_left.mp hAB hvA hvB)
        (fun hvS ↦ Set.disjoint_left.mp hBS hvB hvS)
    · rintro ⟨huB, _⟩
      exact hu.elim (fun huA ↦ Set.disjoint_left.mp hAB huA huB)
        (fun huS ↦ Set.disjoint_left.mp hBS huB huS)
  have hEq₂ : H'.induce (B ∪ S) = H.induce (B ∪ S) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun h ↦ h.elim ?_ ?_⟩⟩
    · rintro ⟨huA, _⟩
      exact hu.elim (fun huB ↦ Set.disjoint_left.mp hAB huA huB)
        (fun huS ↦ Set.disjoint_left.mp hAS huA huS)
    · rintro ⟨_, hvA⟩
      exact hv.elim (fun hvB ↦ Set.disjoint_left.mp hAB hvA hvB)
        (fun hvS ↦ Set.disjoint_left.mp hAS hvA hvS)
  exact isChordal_of_clique_sep hAB hcov hanti hcl' (hEq₁ ▸ hH.induce _) (hEq₂ ▸ hH.induce _)

end CliqueSplit

/-! ### 3. Contractors and Graph Contractions (Section 2, `main.tex:495-508`) -/

section Contractors

variable {U V W : Type*}

/-- A map `γ : V → W` is a **contractor** of `G` if `γ` is surjective and every fiber
`γ ⁻¹' {w}` induces a connected subgraph of `G` (Section 2, `main.tex:497-507`). -/
def IsContractor (G : SimpleGraph V) (γ : V → W) : Prop :=
  Function.Surjective γ ∧ ∀ w : W, (G.induce (γ ⁻¹' {w})).Connected

/-- Characterization of `IsContractor`. -/
theorem isContractor_iff {G : SimpleGraph V} {γ : V → W} :
    IsContractor G γ ↔ Function.Surjective γ ∧ ∀ w : W, (G.induce (γ ⁻¹' {w})).Connected :=
  Iff.rfl

/-- Every contractor is surjective. -/
theorem IsContractor.surjective {G : SimpleGraph V} {γ : V → W} (hγ : IsContractor G γ) :
    Function.Surjective γ := hγ.1

/-- Every fiber of a contractor induces a connected subgraph of `G`. -/
theorem IsContractor.connected_preimage {G : SimpleGraph V} {γ : V → W} (hγ : IsContractor G γ)
    (w : W) : (G.induce (γ ⁻¹' {w})).Connected := hγ.2 w

/-- The contraction `G / γ` of `G` by a contractor `γ : V → W`, defined as `G.map γ`
(Section 2, `main.tex:498-500`). -/
def contractGraph (G : SimpleGraph V) (γ : V → W) : SimpleGraph W :=
  G.map γ

/-- Adjacency in `contractGraph G γ`: distinct `w₁, w₂` are adjacent iff some edge of `G`
connects `γ ⁻¹' {w₁}` to `γ ⁻¹' {w₂}`. -/
theorem contractGraph_adj_iff {G : SimpleGraph V} {γ : V → W} {w₁ w₂ : W} :
    (contractGraph G γ).Adj w₁ w₂ ↔
      w₁ ≠ w₂ ∧ ∃ u v : V, G.Adj u v ∧ γ u = w₁ ∧ γ v = w₂ := Iff.rfl

/-- Every contractor induces a minor model of `contractGraph G γ` in `G`. -/
theorem IsContractor.isMinorModel {G : SimpleGraph V} {γ : V → W} (hγ : IsContractor G γ) :
    IsMinorModel (contractGraph G γ) G (fun w ↦ γ ⁻¹' {w}) := by
  refine (isMinorModel_iff _ _ _).mpr ⟨fun w ↦ ?_, hγ.2, fun w₁ w₂ hne ↦ ?_, fun _ _ hadj ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hγ.1 w; exact ⟨v, hv⟩
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  · obtain ⟨_, u, v, huv, hu, hv⟩ := hadj; exact ⟨u, hu, v, hv, huv⟩

/-- Every contraction `contractGraph G γ` is a minor of `G`. -/
theorem IsContractor.isMinor {G : SimpleGraph V} {γ : V → W} (hγ : IsContractor G γ) :
    IsMinor (contractGraph G γ) G :=
  (isMinor_iff _ _).mpr ⟨_, hγ.isMinorModel⟩

/-- Contracting a finite graph `G` by any contractor cannot increase treewidth
(`tw(G / γ) ≤ tw(G)`, Section 1, `main.tex:205-206`). -/
theorem IsContractor.treewidth_le [Finite V] [Finite W] {G : SimpleGraph V} {γ : V → W}
    (hγ : IsContractor G γ) : (contractGraph G γ).treewidth ≤ G.treewidth :=
  hγ.isMinor.treewidth_le

/-- The identity map is a contractor of every graph `G`, with `contractGraph G id = G`. -/
theorem isContractor_id (G : SimpleGraph V) : IsContractor G id := by
  refine ⟨Function.surjective_id, fun v ↦ ?_⟩
  have hset : (id ⁻¹' {v} : Set V) = {v} := rfl
  rw [hset, connected_iff]
  exact ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩

/-- `contractGraph G id = G`. -/
@[simp]
theorem contractGraph_id (G : SimpleGraph V) : contractGraph G id = G := by
  ext u v
  refine ⟨fun ⟨_, _, _, huv, rfl, rfl⟩ ↦ huv, fun huv ↦ ⟨huv.ne, u, v, huv, rfl, rfl⟩⟩

/-- Single-edge contraction projection `contractProj s(u, v)` is a contractor whenever `G.Adj u v`,
and `contractGraph G (contractProj s(u, v)) = G.contractEdge s(u, v)`. -/
theorem IsContractor.of_adj_contractEdge {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    IsContractor G (contractProj s(u, v)) ∧
      contractGraph G (contractProj s(u, v)) = G.contractEdge s(u, v) := by
  refine ⟨⟨Quotient.mk_surjective, fun c ↦ ?_⟩, rfl⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep c
  have hset : contractProj s(u, v) ⁻¹' {Quotient.mk (edgeSetoid s(u, v)) w} =
      {x : V | (edgeSetoid s(u, v)).r x w} := by
    ext x; exact Quotient.eq
  exact hset ▸ huv.isConnectedSetoid_edgeSetoid w

/-- Single-edge contraction projection `contractProj e` is a contractor for every
`e ∈ G.edgeSet`. -/
theorem IsContractor.of_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsContractor G (contractProj e) ∧ contractGraph G (contractProj e) = G.contractEdge e := by
  induction e with | h u v => exact IsContractor.of_adj_contractEdge (G.mem_edgeSet.mp he)

/-- Contractors preserve graph connectedness. -/
theorem IsContractor.connected {G : SimpleGraph V} {γ : V → W} (hγ : IsContractor G γ)
    (hG : G.Connected) : (contractGraph G γ).Connected := by
  rw [connected_iff]
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨fun w₁ w₂ ↦ ?_, ⟨γ v₀⟩⟩
  obtain ⟨u₁, rfl⟩ := hγ.1 w₁
  obtain ⟨u₂, rfl⟩ := hγ.1 w₂
  obtain ⟨p⟩ := hG u₁ u₂
  clear hG
  induction p with
  | nil => exact .refl _
  | @cons a b _ hab _ ih =>
    by_cases hEq : γ a = γ b
    · exact hEq ▸ ih
    · exact (Adj.reachable (show (contractGraph G γ).Adj (γ a) (γ b) from
        ⟨hEq, a, b, hab, rfl, rfl⟩)).trans ih

/-- Composition of contractors is a contractor, and `contractGraph (contractGraph G γ₁) γ₂ =
contractGraph G (γ₂ ∘ γ₁)`. -/
theorem IsContractor.comp {G : SimpleGraph U} {γ₁ : U → V} {γ₂ : V → W}
    (h₁ : IsContractor G γ₁) (h₂ : IsContractor (contractGraph G γ₁) γ₂) :
    IsContractor G (γ₂ ∘ γ₁) ∧
      contractGraph (contractGraph G γ₁) γ₂ = contractGraph G (γ₂ ∘ γ₁) := by
  refine ⟨⟨h₂.1.comp h₁.1, fun w ↦ ?_⟩, ?_⟩
  · have hpre : (γ₂ ∘ γ₁) ⁻¹' {w} = ⋃ v ∈ γ₂ ⁻¹' {w}, γ₁ ⁻¹' {v} := by
      ext u; simp [Set.mem_iUnion]
    rw [hpre]
    exact h₁.isMinorModel.connected_biUnion (h₂.2 w)
  · ext w₁ w₂
    simp only [contractGraph_adj_iff, Function.comp_apply]
    refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
    · rintro ⟨v₁, v₂, ⟨_, u₁, u₂, hu, rfl, rfl⟩, hv₁, hv₂⟩
      exact ⟨u₁, u₂, hu, hv₁, hv₂⟩
    · rintro ⟨u₁, u₂, hu, hw₁, hw₂⟩
      have hvne : γ₁ u₁ ≠ γ₁ u₂ := fun h ↦ hne (hw₁.symm.trans (congrArg γ₂ h |>.trans hw₂))
      exact ⟨γ₁ u₁, γ₁ u₂, ⟨hvne, u₁, u₂, hu, rfl, rfl⟩, hw₁, hw₂⟩

/-- `H` is a **contraction** of `G` if `H` is isomorphic to `contractGraph G γ` for some
contractor `γ` of `G` (Section 1, `main.tex:203-204`; Section 2, `main.tex:497-500`). -/
def IsContractionOf (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ γ : V → W, IsContractor G γ ∧ Nonempty (H ≃g contractGraph G γ)

/-- Characterization of `IsContractionOf`. -/
theorem isContractionOf_iff {H : SimpleGraph W} {G : SimpleGraph V} :
    IsContractionOf H G ↔ ∃ γ : V → W, IsContractor G γ ∧ Nonempty (H ≃g contractGraph G γ) :=
  Iff.rfl

/-- Reflexivity of `IsContractionOf`. -/
@[refl]
theorem IsContractionOf.refl (G : SimpleGraph V) : IsContractionOf G G :=
  ⟨id, isContractor_id G, ⟨{ toEquiv := Equiv.refl V, map_rel_iff' := by simp }⟩⟩

/-- Every single-edge contraction `G.contractEdge e` (`e ∈ G.edgeSet`) is a contraction of `G`. -/
theorem IsContractionOf.of_contractEdge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsContractionOf (G.contractEdge e) G :=
  let ⟨hγ, hEq⟩ := IsContractor.of_mem_edgeSet he
  ⟨contractProj e, hγ, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := by rw [hEq]; simp }⟩⟩

/-- Transitivity of `IsContractionOf`. -/
@[trans]
theorem IsContractionOf.trans {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (hFH : IsContractionOf F H) (hHG : IsContractionOf H G) : IsContractionOf F G := by
  obtain ⟨γ₂, hγ₂, ⟨e₂⟩⟩ := hFH
  obtain ⟨γ₁, hγ₁, ⟨e₁⟩⟩ := hHG
  let γ₂' : W → U := γ₂ ∘ e₁.symm
  have hγ₂' : IsContractor (contractGraph G γ₁) γ₂' := by
    refine ⟨hγ₂.1.comp e₁.symm.surjective, fun u ↦ ?_⟩
    have hpre : γ₂' ⁻¹' {u} = e₁ '' (γ₂ ⁻¹' {u}) := by
      ext w; simp only [γ₂', Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_image]
      exact ⟨fun h ↦ ⟨e₁.symm w, h, e₁.apply_symm_apply w⟩,
        fun ⟨y, hy, hyw⟩ ↦ by rw [← hyw, e₁.symm_apply_apply]; exact hy⟩
    rw [hpre]
    let eSub : H.induce (γ₂ ⁻¹' {u}) ≃g (contractGraph G γ₁).induce (e₁ '' (γ₂ ⁻¹' {u})) :=
      { toEquiv := Equiv.Set.image e₁ (γ₂ ⁻¹' {u}) e₁.injective
        map_rel_iff' := fun {a b} ↦ by simp [e₁.map_adj_iff] }
    exact eSub.connected_iff.mp (hγ₂.2 u)
  obtain ⟨hcomp, hEq⟩ := hγ₁.comp hγ₂'
  refine ⟨γ₂' ∘ γ₁, hcomp, ⟨e₂.trans ?_⟩⟩
  rw [← hEq]
  refine { toEquiv := Equiv.refl U, map_rel_iff' := fun {u₁ u₂} ↦ ?_ }
  simp only [Equiv.refl_apply, contractGraph_adj_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w₁, w₂, hw, h₁, h₂⟩
    exact ⟨e₁.symm w₁, e₁.symm w₂, e₁.symm.map_adj_iff.mpr hw, h₁, h₂⟩
  · rintro ⟨x₁, x₂, hx, h₁, h₂⟩
    refine ⟨e₁ x₁, e₁ x₂, e₁.map_adj_iff.mpr hx, ?_, ?_⟩ <;>
      simpa [γ₂', e₁.symm_apply_apply]

/-- Every contraction of `G` is a minor of `G`. -/
theorem IsContractionOf.isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsContractionOf H G) : IsMinor H G := by
  obtain ⟨γ, hγ, ⟨e⟩⟩ := h
  exact (e.isMinor_congr_left).mpr hγ.isMinor

/-- Contraction monotonicity of treewidth: `IsContractionOf H G → H.treewidth ≤ G.treewidth`
(`main.tex:205-206`). -/
theorem IsContractionOf.treewidth_le [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsContractionOf H G) : H.treewidth ≤ G.treewidth :=
  h.isMinor.treewidth_le

/-- Transporting `IsContractionOf` along a graph isomorphism on the left. -/
theorem IsContractionOf.congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    (e : H₁ ≃g H₂) (h : IsContractionOf H₂ G) : IsContractionOf H₁ G := by
  obtain ⟨γ, hγ, ⟨e'⟩⟩ := h
  let φ : H₁ ≃g contractGraph G γ := e.trans e'
  refine ⟨φ.symm ∘ γ, ⟨φ.symm.surjective.comp hγ.1, fun u ↦ ?_⟩, ⟨?_⟩⟩
  · have hpre : (φ.symm ∘ γ) ⁻¹' {u} = γ ⁻¹' {φ u} := by
      ext v; simp [φ.symm_apply_eq]
    rw [hpre]; exact hγ.2 (φ u)
  · refine { toEquiv := Equiv.refl U, map_rel_iff' := fun {u₁ u₂} ↦ ?_ }
    have hφ := φ.map_adj_iff (v := u₁) (w := u₂)
    simp only [Equiv.refl_apply, contractGraph_adj_iff, Function.comp_apply]
    rw [← hφ, contractGraph_adj_iff]
    refine ⟨fun ⟨hne, x, y, hxy, hx, hy⟩ ↦ ⟨fun hEq ↦ hne (φ.injective hEq), x, y, hxy,
      by rwa [φ.symm_apply_eq] at hx, by rwa [φ.symm_apply_eq] at hy⟩,
      fun ⟨hne, x, y, hxy, hx, hy⟩ ↦ ⟨fun hEq ↦ hne (congrArg φ hEq), x, y, hxy,
        by rw [hx, φ.symm_apply_apply], by rw [hy, φ.symm_apply_apply]⟩⟩

end Contractors

end Papers.arxiv_2307_01318
