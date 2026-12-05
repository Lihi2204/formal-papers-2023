module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Edge Constrained Eulerian Extensions",
arXiv:2301.05383 (v1), https://arxiv.org/abs/2301.05383.
Original paper copyright (c) 2023 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Eulerian

/-!
# Eulerian Extensions and Edge-Constrained Extendability

This module formalizes the foundational definitions, degree-parity characterizations, and
concrete witnesses for Eulerian simple graphs, Eulerian extensions, and edge-constrained
`m`-Eulerian extendability from Ghurumuruhan Ganesan, *"Edge Constrained Eulerian Extensions"*
(`arXiv:2301.05383v1`, Section 2):

1. **Eulerian circuits**: `Papers.«arxiv-2301.05383».IsEulerianCircuit`, combining `Walk.IsCircuit`
   (a nonempty closed trail) with traversal of every edge of the ambient simple graph, together
   with length and edge-cardinality bounds (`3 ≤ p.length` and `G.edgeSet.ncard = p.length`).
2. **Eulerian simple graphs**: `Papers.«arxiv-2301.05383».IsEulerian` (existence of an Eulerian
   circuit), isomorphism invariance, and finite-vertex degree-parity characterizations via active
   connectivity and ordinary connectivity (`isEulerian_iff_even_degree_of_connected`).
3. **Eulerian extensions**: `Papers.«arxiv-2301.05383».IsEulerianExtension`, spanning-subgraph and
   connectivity inheritance, isomorphism invariance along vertex bijections, and the even-degree
   characterization over finite connected base graphs.
4. **Edge-constrained `m`-Eulerian extendability**:
   `Papers.«arxiv-2301.05383».IsEulerianExtendable`, edge-count lower bounds (`3 ≤ m`, `1 ≤ m`,
   `G.edgeSet.ncard ≤ m`), isomorphism invariance, and the finite-graph `edgeFinset` degree-parity
   characterization.
5. **Concrete witnesses**: Eulerianity of `cycleGraph n` for `3 ≤ n`, `4`-Eulerian extendability
   of `pathGraph 4` (which is not itself Eulerian), and non-extendability of the complete graph
   `⊤ : SimpleGraph (Fin 4)` ($K_4$) for every target edge count `m`.

## Main declarations

- `Papers.«arxiv-2301.05383».IsEulerianCircuit`,
  `Papers.«arxiv-2301.05383».isEulerianCircuit_iff`,
  `Papers.«arxiv-2301.05383».IsEulerianCircuit.ncard_edgeSet_eq_length`,
  `Papers.«arxiv-2301.05383».IsEulerianCircuit.three_le_ncard_edgeSet`
- `Papers.«arxiv-2301.05383».IsEulerian`, `Papers.«arxiv-2301.05383».not_isEulerian_bot`,
  `Papers.«arxiv-2301.05383».isEulerian_iff_of_iso`,
  `Papers.«arxiv-2301.05383».isEulerian_iff_edgeSet_nonempty_and_isActiveConnected_and_even_degree`,
  `Papers.«arxiv-2301.05383».isEulerian_iff_connected_and_even_degree_of_forall_not_isIsolated`,
  `Papers.«arxiv-2301.05383».isEulerian_iff_even_degree_of_connected`
- `Papers.«arxiv-2301.05383».IsEulerianExtension`,
  `Papers.«arxiv-2301.05383».isEulerianExtension_iff_of_iso`,
  `Papers.«arxiv-2301.05383».isEulerianExtension_iff_le_and_even_degree_of_connected`
- `Papers.«arxiv-2301.05383».IsEulerianExtendable`,
  `Papers.«arxiv-2301.05383».IsEulerianExtendable.three_le`,
  `Papers.«arxiv-2301.05383».IsEulerianExtendable.ncard_edgeSet_le`,
  `Papers.«arxiv-2301.05383».isEulerianExtendable_iff_of_iso`,
  `Papers.«arxiv-2301.05383».ncard_edgeSet_eq_card_edgeFinset`,
  `Papers.«arxiv-2301.05383».isEulerianExtendable_iff_exists_even_degree_of_connected`
- `Papers.«arxiv-2301.05383».isEulerian_cycleGraph`,
  `Papers.«arxiv-2301.05383».isEulerianExtendable_pathGraph_four`,
  `Papers.«arxiv-2301.05383».not_isEulerianExtendable_top_fin_four`

## Source correspondence

- Section 2 (`\label{sec_eul_ext}`, prose preceding Definition 1):
  `Papers.«arxiv-2301.05383».IsEulerianCircuit`, `Papers.«arxiv-2301.05383».IsEulerian`,
  `Papers.«arxiv-2301.05383».IsEulerianExtension`, and the cited degree-parity characterization
  of Eulerian simple graphs
  (`Papers.«arxiv-2301.05383».isEulerian_iff_connected_and_even_degree_of_forall_not_isIsolated`,
  `Papers.«arxiv-2301.05383».isEulerian_iff_even_degree_of_connected`,
  `Papers.«arxiv-2301.05383».isEulerianExtension_iff_le_and_even_degree_of_connected`).
- Definition 1 (`\label{def_one}`): `Papers.«arxiv-2301.05383».IsEulerianExtendable`,
  `Papers.«arxiv-2301.05383».isEulerianExtendable_def`,
  `Papers.«arxiv-2301.05383».isEulerianExtendable_iff`,
  `Papers.«arxiv-2301.05383».IsEulerianExtendable.one_le`,
  `Papers.«arxiv-2301.05383».IsEulerianExtendable.three_le`,
  `Papers.«arxiv-2301.05383».IsEulerianExtendable.ncard_edgeSet_le`,
  `Papers.«arxiv-2301.05383».isEulerianExtendable_iff_exists_even_degree_of_connected`.
-/

public section

namespace Papers.arxiv_2301_05383

open Finset SimpleGraph

section EulerianCircuit

variable {V : Type*} {G : SimpleGraph V} {u : V}

/-- A closed walk `p : G.Walk u u` is an *Eulerian circuit* if `p` is a circuit (a nonempty closed
trail) and traverses every edge of `G` once. -/
def IsEulerianCircuit (p : G.Walk u u) : Prop :=
  p.IsCircuit ∧ @Walk.IsEulerian V G u u (Classical.typeDecidableEq V) p

/-- Expansion of `IsEulerianCircuit` as `p.IsCircuit ∧ p.IsEulerian`. -/
theorem isEulerianCircuit_def [DecidableEq V] (p : G.Walk u u) :
    IsEulerianCircuit p = (p.IsCircuit ∧ p.IsEulerian) := by
  change (p.IsCircuit ∧ @Walk.IsEulerian V G u u (Classical.typeDecidableEq V) p) = _
  rw [Subsingleton.elim (Classical.typeDecidableEq V) ‹DecidableEq V›]

/-- Logical characterization of `IsEulerianCircuit`. -/
@[simp, grind =]
theorem isEulerianCircuit_iff [DecidableEq V] {p : G.Walk u u} :
    IsEulerianCircuit p ↔ p.IsCircuit ∧ p.IsEulerian :=
  (isEulerianCircuit_def p).to_iff

/-- Every Eulerian circuit is a circuit. -/
theorem IsEulerianCircuit.isCircuit {p : G.Walk u u} (hp : IsEulerianCircuit p) :
    p.IsCircuit :=
  hp.1

/-- Every Eulerian circuit is a trail. -/
theorem IsEulerianCircuit.isTrail {p : G.Walk u u} (hp : IsEulerianCircuit p) :
    p.IsTrail :=
  hp.isCircuit.isTrail

/-- Every Eulerian circuit is an Eulerian trail. -/
theorem IsEulerianCircuit.isEulerian [DecidableEq V] {p : G.Walk u u}
    (hp : IsEulerianCircuit p) : p.IsEulerian :=
  (isEulerianCircuit_iff.mp hp).2

/-- Every Eulerian circuit is nonempty (`p ≠ Walk.nil`). -/
theorem IsEulerianCircuit.ne_nil {p : G.Walk u u} (hp : IsEulerianCircuit p) :
    p ≠ Walk.nil :=
  hp.isCircuit.ne_nil

/-- Every Eulerian circuit in a simple graph has length at least `3`. -/
theorem IsEulerianCircuit.three_le_length {p : G.Walk u u} (hp : IsEulerianCircuit p) :
    3 ≤ p.length :=
  hp.isCircuit.three_le_length

/-- The edge cardinality `G.edgeSet.ncard` of a simple graph equals the length of any Eulerian
circuit in `G`. -/
theorem IsEulerianCircuit.ncard_edgeSet_eq_length {p : G.Walk u u}
    (hp : IsEulerianCircuit p) : G.edgeSet.ncard = p.length := by
  classical
  have hcoe : (hp.isTrail.edgesFinset : Set (Sym2 V)) = G.edgeSet := by
    rw [← hp.isEulerian.edgeSet_eq]
    ext e
    simp [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet]
  rw [← hcoe, Set.ncard_coe_finset]
  change Multiset.card (Multiset.ofList p.edges) = p.length
  simp

/-- A simple graph admitting an Eulerian circuit has at least `3` edges. -/
theorem IsEulerianCircuit.three_le_ncard_edgeSet {p : G.Walk u u}
    (hp : IsEulerianCircuit p) : 3 ≤ G.edgeSet.ncard :=
  hp.ncard_edgeSet_eq_length ▸ hp.three_le_length

end EulerianCircuit

section EulerianGraph

variable {V W : Type*}

/-- A simple graph `G` is *Eulerian* if it contains an Eulerian circuit based at some vertex. -/
def IsEulerian (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), IsEulerianCircuit p

/-- Definitional expansion of `IsEulerian`. -/
theorem isEulerian_def (G : SimpleGraph V) :
    IsEulerian G = ∃ (u : V) (p : G.Walk u u), IsEulerianCircuit p := by rfl

/-- Logical characterization of `IsEulerian`. -/
@[simp, grind =]
theorem isEulerian_iff {G : SimpleGraph V} :
    IsEulerian G ↔ ∃ (u : V) (p : G.Walk u u), IsEulerianCircuit p := Iff.rfl

/-- The edgeless simple graph `⊥` is not Eulerian because it contains no circuit. -/
theorem not_isEulerian_bot : ¬ IsEulerian (⊥ : SimpleGraph V) := by
  rintro ⟨_, _, hp⟩
  have h3 := hp.three_le_ncard_edgeSet
  simp at h3

/-- Every Eulerian simple graph has a nonempty edge set. -/
theorem IsEulerian.edgeSet_nonempty {G : SimpleGraph V} (hG : IsEulerian G) :
    G.edgeSet.Nonempty := by
  obtain ⟨_, _, hp⟩ := hG
  refine Set.nonempty_iff_ne_empty.mpr fun hempty ↦ ?_
  have h3 := hp.three_le_ncard_edgeSet
  simp [hempty] at h3

/-- Every Eulerian simple graph has a finite edge set. -/
theorem IsEulerian.edgeSet_finite {G : SimpleGraph V} (hG : IsEulerian G) :
    G.edgeSet.Finite := by
  classical
  obtain ⟨_, p, hp⟩ := hG
  have hcoe : (hp.isTrail.edgesFinset : Set (Sym2 V)) = G.edgeSet := by
    rw [← hp.isEulerian.edgeSet_eq]
    ext e
    simp [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet]
  exact hcoe ▸ hp.isTrail.edgesFinset.finite_toSet

/-- Every Eulerian simple graph has at least `3` edges. -/
theorem IsEulerian.three_le_ncard_edgeSet {G : SimpleGraph V} (hG : IsEulerian G) :
    3 ≤ G.edgeSet.ncard := by
  obtain ⟨_, _, hp⟩ := hG
  exact hp.three_le_ncard_edgeSet

private lemma isEulerian_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (hG : IsEulerian G) : IsEulerian H := by
  classical
  obtain ⟨u, p, hp⟩ := hG
  have hc : (p.map φ.toHom).IsCircuit := hp.isCircuit.map φ.injective
  have heul : (p.map φ.toHom).IsEulerian := by
    refine hc.isTrail.isEulerian_iff.mpr ?_
    ext e
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨a₀, rfl⟩ := φ.surjective a
      obtain ⟨b₀, rfl⟩ := φ.surjective b
      have hinj : Function.Injective φ.toHom := φ.injective
      have hmem : s(φ a₀, φ b₀) ∈ (p.map φ.toHom).edgeSet ↔ s(a₀, b₀) ∈ p.edgeSet := by
        rw [Walk.edgeSet_map]
        exact (Sym2.map.injective hinj).mem_set_image (a := s(a₀, b₀))
      rw [hmem, hp.isEulerian.edgeSet_eq, G.mem_edgeSet, ← φ.map_adj_iff, H.mem_edgeSet]
  exact ⟨φ u, p.map φ.toHom, isEulerianCircuit_iff.mpr ⟨hc, heul⟩⟩

/-- Graph isomorphisms preserve and reflect Eulerianity. -/
theorem isEulerian_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    IsEulerian G ↔ IsEulerian H :=
  ⟨isEulerian_of_iso φ, isEulerian_of_iso φ.symm⟩

/-- On a finite vertex type, a simple graph `G` is Eulerian if and only if `G` has at least one
edge, `G` is actively connected, and every vertex of `G` has even degree. -/
theorem isEulerian_iff_edgeSet_nonempty_and_isActiveConnected_and_even_degree
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsEulerian G ↔ G.edgeSet.Nonempty ∧ G.IsActiveConnected ∧ ∀ v : V, Even (G.degree v) := by
  classical
  refine ⟨fun hG ↦ ?_, fun ⟨hne, hact, heven⟩ ↦ ?_⟩
  · have ⟨u, p, hp⟩ := hG
    obtain ⟨-, hact, heven⟩ := exists_vertex_closed_isEulerian_iff.mp ⟨u, p, hp.isEulerian⟩
    exact ⟨hG.edgeSet_nonempty, hact, heven⟩
  · obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ u v =>
      have : Nonempty V := ⟨u⟩
      obtain ⟨w, p, hp⟩ := exists_vertex_closed_isEulerian_iff.mpr ⟨‹Nonempty V›, hact, heven⟩
      have hne_nil : p ≠ Walk.nil := fun hnil ↦ by
        have hbot : G = ⊥ := hp.nil_iff.mp (hnil ▸ Walk.Nil.nil)
        simp [hbot] at he
      exact ⟨w, p, isEulerianCircuit_iff.mpr ⟨⟨hp.isTrail, hne_nil⟩, hp⟩⟩

/-- On a finite nonempty vertex type, a simple graph `G` without isolated vertices is Eulerian if
and only if `G` is connected and every vertex of `G` has even degree. -/
theorem isEulerian_iff_connected_and_even_degree_of_forall_not_isIsolated
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    IsEulerian G ↔ G.Connected ∧ ∀ v : V, Even (G.degree v) := by
  have hne : G.edgeSet.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨e, he, -⟩ := not_isIsolated_iff_exists_edgeSet_mem.mp (hiso v₀)
    exact ⟨e, he⟩
  rw [isEulerian_iff_edgeSet_nonempty_and_isActiveConnected_and_even_degree,
    isActiveConnected_iff_connected_of_forall_not_isIsolated hiso, and_iff_right hne]

/-- A connected simple graph `G` on a finite nontrivial vertex type is Eulerian if and only if
every vertex of `G` has even degree. -/
theorem isEulerian_iff_even_degree_of_connected [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    IsEulerian G ↔ ∀ v : V, Even (G.degree v) := by
  have hiso : ∀ v : V, ¬ G.IsIsolated v := fun v hiso_v ↦ by
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨q⟩ := hG.preconnected v w
    cases q with
    | nil => exact hvw rfl
    | @cons _ z _ hadj _ => exact hiso_v z hadj
  rw [isEulerian_iff_connected_and_even_degree_of_forall_not_isIsolated hiso, and_iff_right hG]

end EulerianGraph

section EulerianExtension

variable {V W : Type*}

/-- A simple graph `H` on the same vertex type as `G` is an *Eulerian extension* of `G` if `G ≤ H`
and `H` is Eulerian. -/
def IsEulerianExtension (G H : SimpleGraph V) : Prop :=
  G ≤ H ∧ IsEulerian H

/-- Definitional expansion of `IsEulerianExtension`. -/
theorem isEulerianExtension_def (G H : SimpleGraph V) :
    IsEulerianExtension G H = (G ≤ H ∧ IsEulerian H) := by rfl

/-- Logical characterization of `IsEulerianExtension`. -/
@[simp, grind =]
theorem isEulerianExtension_iff {G H : SimpleGraph V} :
    IsEulerianExtension G H ↔ G ≤ H ∧ IsEulerian H := Iff.rfl

/-- Every Eulerian extension `H` of `G` contains `G` as a spanning subgraph (`G ≤ H`). -/
theorem IsEulerianExtension.le {G H : SimpleGraph V} (h : IsEulerianExtension G H) : G ≤ H :=
  h.1

/-- Every Eulerian extension `H` of `G` is an Eulerian simple graph. -/
theorem IsEulerianExtension.isEulerian {G H : SimpleGraph V} (h : IsEulerianExtension G H) :
    IsEulerian H :=
  h.2

/-- Every Eulerian simple graph is an Eulerian extension of itself. -/
theorem IsEulerian.isEulerianExtension_self {G : SimpleGraph V} (hG : IsEulerian G) :
    IsEulerianExtension G G :=
  ⟨le_rfl, hG⟩

/-- Any Eulerian extension of a connected simple graph is connected. -/
theorem IsEulerianExtension.connected_of_connected {G H : SimpleGraph V} (hG : G.Connected)
    (h : IsEulerianExtension G H) : H.Connected :=
  hG.mono h.le

/-- Graph isomorphisms preserve and reflect Eulerian extensions along the induced vertex
equivalence. -/
theorem isEulerianExtension_iff_of_iso {G H : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    IsEulerianExtension G H ↔ IsEulerianExtension G' (H.map φ.toEquiv) := by
  have hle : G ≤ H ↔ G' ≤ H.map φ.toEquiv := by
    refine ⟨fun h x y hxy ↦ ?_, fun h u v huv ↦ ?_⟩
    · refine ⟨G'.ne_of_adj hxy, φ.symm x, φ.symm y,
        h (φ.symm.map_adj_iff.mpr hxy), φ.apply_symm_apply x, φ.apply_symm_apply y⟩
    · obtain ⟨-, a, b, hab, ha, hb⟩ := h (φ.map_adj_iff.mpr huv)
      obtain rfl := φ.injective ha
      obtain rfl := φ.injective hb
      exact hab
  exact and_congr hle (isEulerian_iff_of_iso (Iso.map φ.toEquiv H))

/-- Over a connected simple graph `G` on a finite nontrivial vertex type, `H` is an Eulerian
extension of `G` if and only if `G ≤ H` and every vertex of `H` has even degree. -/
theorem isEulerianExtension_iff_le_and_even_degree_of_connected [Fintype V] [Nontrivial V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] (hG : G.Connected) :
    IsEulerianExtension G H ↔ G ≤ H ∧ ∀ v : V, Even (H.degree v) :=
  and_congr_right fun hle ↦ isEulerian_iff_even_degree_of_connected (hG.mono hle)

end EulerianExtension

section EulerianExtendable

variable {V W : Type*}

/-- A simple graph `G` is *`m`-Eulerian extendable* if there exists an Eulerian extension `H` of
`G` on the same vertex type whose edge set has cardinality `m`. -/
def IsEulerianExtendable (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ H : SimpleGraph V, IsEulerianExtension G H ∧ H.edgeSet.ncard = m

/-- Definitional expansion of `IsEulerianExtendable`. -/
theorem isEulerianExtendable_def (G : SimpleGraph V) (m : ℕ) :
    IsEulerianExtendable G m =
      ∃ H : SimpleGraph V, IsEulerianExtension G H ∧ H.edgeSet.ncard = m := by rfl

/-- Logical characterization of `IsEulerianExtendable`. -/
@[simp, grind =]
theorem isEulerianExtendable_iff {G : SimpleGraph V} {m : ℕ} :
    IsEulerianExtendable G m ↔
      ∃ H : SimpleGraph V, IsEulerianExtension G H ∧ H.edgeSet.ncard = m := Iff.rfl

/-- If a simple graph `G` is `m`-Eulerian extendable, then `3 ≤ m`. -/
theorem IsEulerianExtendable.three_le {G : SimpleGraph V} {m : ℕ}
    (h : IsEulerianExtendable G m) : 3 ≤ m := by
  obtain ⟨_, hGH, rfl⟩ := h
  exact hGH.isEulerian.three_le_ncard_edgeSet

/-- If a simple graph `G` is `m`-Eulerian extendable, then `1 ≤ m`. -/
theorem IsEulerianExtendable.one_le {G : SimpleGraph V} {m : ℕ}
    (h : IsEulerianExtendable G m) : 1 ≤ m :=
  Nat.le_trans (by decide : 1 ≤ 3) h.three_le

/-- If a simple graph `G` is `m`-Eulerian extendable, then `G.edgeSet.ncard ≤ m`. -/
theorem IsEulerianExtendable.ncard_edgeSet_le {G : SimpleGraph V} {m : ℕ}
    (h : IsEulerianExtendable G m) : G.edgeSet.ncard ≤ m := by
  obtain ⟨_, hGH, rfl⟩ := h
  exact Set.ncard_le_ncard (edgeSet_mono hGH.le) hGH.isEulerian.edgeSet_finite

private lemma isEulerianExtendable_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {m : ℕ} (hG : IsEulerianExtendable G m) : IsEulerianExtendable G' m := by
  obtain ⟨H, hGH, rfl⟩ := hG
  refine ⟨H.map φ.toEquiv, (isEulerianExtension_iff_of_iso φ).mp hGH, ?_⟩
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (Iso.map φ.toEquiv H).mapEdgeSet.symm

/-- Graph isomorphisms preserve and reflect `m`-Eulerian extendability. -/
theorem isEulerianExtendable_iff_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {m : ℕ} : IsEulerianExtendable G m ↔ IsEulerianExtendable G' m :=
  ⟨isEulerianExtendable_of_iso φ, isEulerianExtendable_of_iso φ.symm⟩

/-- On a finite vertex type, the `Set.ncard` edge count `G.edgeSet.ncard` agrees with
`#G.edgeFinset`. -/
theorem ncard_edgeSet_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = #G.edgeFinset := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

/-- For a connected simple graph `G` on a finite nontrivial vertex type, `G` is `m`-Eulerian
extendable if and only if there exists a spanning supergraph `H` (equipped with decidable
adjacency) having `#H.edgeFinset = m` and even degree at every vertex. -/
theorem isEulerianExtendable_iff_exists_even_degree_of_connected [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {m : ℕ} (hG : G.Connected) :
    IsEulerianExtendable G m ↔
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        G ≤ H ∧ #H.edgeFinset = m ∧ ∀ v : V, Even (H.degree v) := by
  refine ⟨fun ⟨H, hGH, hm⟩ ↦ ?_, fun ⟨H, inst, hle, hm, heven⟩ ↦ ?_⟩
  · classical
    refine ⟨H, inferInstance, hGH.le, ?_,
      ((isEulerianExtension_iff_le_and_even_degree_of_connected hG).mp hGH).2⟩
    rwa [← ncard_edgeSet_eq_card_edgeFinset H]
  · refine ⟨H, (@isEulerianExtension_iff_le_and_even_degree_of_connected V _ _ G H inst hG).mpr
      ⟨hle, heven⟩, ?_⟩
    rw [@ncard_edgeSet_eq_card_edgeFinset V _ H inst]
    exact hm

end EulerianExtendable

section Witnesses

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is Eulerian. -/
theorem isEulerian_cycleGraph {n : ℕ} (hn : 3 ≤ n) : IsEulerian (cycleGraph n) := by
  have hk : n - 3 + 3 = n := Nat.sub_add_cancel hn
  rw [← hk]
  refine (isEulerian_iff_even_degree_of_connected
    (connected_cycleGraph_add_one (n := n - 3 + 2))).mpr fun v ↦ ?_
  rw [cycleGraph_degree_three_le]
  exact even_two

/-- The `4`-vertex path graph `pathGraph 4` ($P_4$) is not Eulerian, yet is `4`-Eulerian extendable
via its cycle supergraph `cycleGraph 4` ($C_4$). -/
theorem isEulerianExtendable_pathGraph_four :
    ¬ IsEulerian (pathGraph 4) ∧ IsEulerianExtendable (pathGraph 4) 4 := by
  refine ⟨fun h ↦ ?_, ⟨cycleGraph 4, ⟨pathGraph_le_cycleGraph, isEulerian_cycleGraph (by decide)⟩,
    ?_⟩⟩
  · have hev := (isEulerian_iff_even_degree_of_connected (connected_pathGraph_add_one 3)).mp h 0
    have hdeg : (pathGraph 4).degree 0 = 1 := by decide
    rw [hdeg] at hev
    exact Nat.not_even_one hev
  · rw [ncard_edgeSet_eq_card_edgeFinset]
    decide

/-- The complete graph `⊤ : SimpleGraph (Fin 4)` ($K_4$) admits no Eulerian extension of any edge
cardinality `m`. -/
theorem not_isEulerianExtendable_top_fin_four (m : ℕ) :
    ¬ IsEulerianExtendable (⊤ : SimpleGraph (Fin 4)) m := by
  rintro ⟨H, hGH, -⟩
  obtain rfl : H = ⊤ := top_unique hGH.le
  have hev := (isEulerian_iff_even_degree_of_connected (connected_top (V := Fin 4))).mp
    hGH.isEulerian 0
  have hdeg : (⊤ : SimpleGraph (Fin 4)).degree 0 = 3 := by decide
  rw [hdeg] at hev
  exact (by decide : ¬ Even 3) hev

end Witnesses

end Papers.arxiv_2301_05383
