module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joannes Vermant, Klara Stokes, "Structural
   rigidity and flexibility using graphs of groups", arXiv:2305.07588 (v1),
   https://arxiv.org/abs/2305.07588v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2305_07588.Defs

import Mathlib.Tactic.Group
import Mathlib.Topology.Constructions

/-!
# Hypergraph Connectivity, Banana Motions, and Coset-Graph Sections

This module formalizes Sections 3.4 and 3.5 of Vermant and Stokes (`arXiv:2305.07588v1`):

* **Disconnecting sets and Theorem `banana`** (Section 3.4, L735–765): the trace adjacency
  graph `traceGraph Γ V₀` on $V \setminus V_0$, disconnecting sets `IsDisconnectingSet`, the
  banana motion `bananaMotion` supported on a trace component `C₁`, proof that it is a motion
  (`banana_isMotion`), sufficient condition for non-equivalence to any trivial motion
  (`banana_not_equiv_trivial`), its continuous-curve variant (`banana_continuous`), and a
  counterexample (`banana_strict_induced_counterexample`) showing that using the strictly
  induced hypergraph $E(V \setminus V_0) = \{e \in E \mid e \subseteq V \setminus V_0\}$ fails
  for hyperedges of size $\ge 3$ meeting $V_0$.
* **Coset graph and Theorem `sections - motions`** (Section 3.5, L766–849): the coset graph
  `cosetGraph ρ` with vertex set $\bigsqcup_{x \in V \sqcup E} G / \rho(x)$, its canonical
  projection `cosetGraphProj ρ` onto the incidence graph $I(\Gamma)$, the left $G$-action by
  graph automorphisms `cosetGraphAct ρ` preserving the projection and acting faithfully when
  $\bigcap_{x \in V \sqcup E \sqcup I} \rho(x) = \{1\}$, and the canonical bijection
  `motionsQuotientEquivSections` between equivalence classes of motions and graph-homomorphism
  sections of `cosetGraphProj ρ`.

## Main declarations

* `Papers.arxiv_2305_07588.traceGraph`, `Papers.arxiv_2305_07588.IsDisconnectingSet`,
  `Papers.arxiv_2305_07588.isDisconnectingSet_iff_walk_mem`,
  `Papers.arxiv_2305_07588.traceComponentSet`
* `Papers.arxiv_2305_07588.bananaMotionOnSet`, `Papers.arxiv_2305_07588.bananaMotion`,
  `Papers.arxiv_2305_07588.banana_isMotion`,
  `Papers.arxiv_2305_07588.banana_not_equiv_trivial`,
  `Papers.arxiv_2305_07588.banana_continuous`
* `Papers.arxiv_2305_07588.strictInducedAdjGraph`,
  `Papers.arxiv_2305_07588.strictBananaHypergraph`,
  `Papers.arxiv_2305_07588.strictBananaRealisation`,
  `Papers.arxiv_2305_07588.banana_strict_induced_counterexample`
* `Papers.arxiv_2305_07588.cosetGraph`, `Papers.arxiv_2305_07588.cosetGraphProj`,
  `Papers.arxiv_2305_07588.cosetGraphAct`,
  `Papers.arxiv_2305_07588.cosetGraphAct_injective`
* `Papers.arxiv_2305_07588.motionToSection`,
  `Papers.arxiv_2305_07588.motionsQuotientEquivSections`

## Source correspondence

Corresponds to Sections 3.4 and 3.5 of `arXiv:2305.07588v1`
(`First_revision27August2024.tex`, lines 735–849):

* Hypergraph paths and disconnecting sets (L739–740): `traceGraph`, `IsDisconnectingSet`,
  `isDisconnectingSet_iff_walk_mem`.
* Theorem `\label{banana}` (L743–759): `bananaMotion`, `banana_isMotion`,
  `banana_not_equiv_trivial`.
* Continuous banana motions (L761–764): `banana_continuous`.
* Coset graph $X$, projection $q$, and $G$-action (L777–799): `cosetGraph`, `cosetGraphProj`,
  `cosetGraphAct`, `cosetGraphProj_cosetGraphAct`, `cosetGraphAct_injective`.
* Theorem `\label{sections - motions}` (L801–845): `motionToSection`,
  `motionsQuotientEquivSections`.

## Formalization Notes

* Theorem `\label{banana}` (`arXiv:2305.07588v1`, L740–759): the text defines the deleted
  hypergraph $\Gamma[V \setminus V_0]$ with strictly contained hyperedges
  $E(V \setminus V_0) = \{e \in E \mid e \subseteq V \setminus V_0\}$. For hyperedges of size
  $\ge 3$ intersecting both $V_0$ and multiple components of
  $(V \setminus V_0, E(V \setminus V_0))$, the tuple $M$ fails the motion condition at
  incidences outside $C_1 \cup V_0$ (`banana_strict_induced_counterexample`). Taking components
  of the trace adjacency graph `traceGraph Γ V₀` (paths in $\Gamma$ avoiding $V_0$, which
  coincides with the induced subgraph for ordinary graphs) makes Theorem `banana` hold for
  arbitrary hypergraphs.
-/

public section

namespace Papers.arxiv_2305_07588

/-! ### Section 3.4: Hypergraph connectivity, disconnecting sets, and Theorem `banana` -/

section Connectivity

variable {V E : Type*}

/-- The trace adjacency graph on $V \setminus V_0$: two distinct vertices outside `V₀` are
adjacent if they share a hyperedge of `Γ` (which may also contain vertices of `V₀`). -/
def traceGraph (Γ : IncidenceHypergraph V E) (V₀ : Set V) :
    SimpleGraph { v : V // v ∉ V₀ } :=
  Γ.adjGraph.induce V₀ᶜ

/-- Definitional unfolding of `traceGraph`. -/
theorem traceGraph_def (Γ : IncidenceHypergraph V E) (V₀ : Set V) :
    traceGraph Γ V₀ = Γ.adjGraph.induce V₀ᶜ := by
  rfl

@[simp]
theorem traceGraph_adj (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (u w : { v : V // v ∉ V₀ }) :
    (traceGraph Γ V₀).Adj u w ↔ u.1 ≠ w.1 ∧ ∃ e : E, Γ.inc u.1 e ∧ Γ.inc w.1 e := by
  rw [traceGraph_def, SimpleGraph.induce_adj, IncidenceHypergraph.adjGraph_adj]

/-- A set of vertices $V_0 \subseteq V$ is a disconnecting set of `Γ` if there exist
$v, w \in V \setminus V_0$ that are not connected by any path in `Γ` avoiding `V₀`. -/
def IsDisconnectingSet (Γ : IncidenceHypergraph V E) (V₀ : Set V) : Prop :=
  ∃ (v w : V) (hv : v ∉ V₀) (hw : w ∉ V₀),
    ¬ (traceGraph Γ V₀).Reachable ⟨v, hv⟩ ⟨w, hw⟩

/-- Definitional unfolding of `IsDisconnectingSet`. -/
theorem isDisconnectingSet_def (Γ : IncidenceHypergraph V E) (V₀ : Set V) :
    IsDisconnectingSet Γ V₀ =
      (∃ (v w : V) (hv : v ∉ V₀) (hw : w ∉ V₀),
        ¬ (traceGraph Γ V₀).Reachable ⟨v, hv⟩ ⟨w, hw⟩) := by
  rfl

private def liftWalkToTrace {Γ : IncidenceHypergraph V E} {V₀ : Set V} :
    ∀ {v w : V} (p : Γ.adjGraph.Walk v w) (hp : ∀ u ∈ p.support, u ∉ V₀),
      (traceGraph Γ V₀).Walk ⟨v, hp v p.start_mem_support⟩ ⟨w, hp w p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | v, _, .cons hadj q, hp =>
      have hq : ∀ u ∈ q.support, u ∉ V₀ := fun u hu ↦
        hp u (List.mem_cons_of_mem v hu)
      have hadj' : (traceGraph Γ V₀).Adj
          ⟨v, hp v (List.mem_cons_self ..)⟩ ⟨_, hq _ q.start_mem_support⟩ := by
        rw [traceGraph_def, SimpleGraph.induce_adj]
        exact hadj
      .cons hadj' (liftWalkToTrace q hq)

/-- Characterization of disconnecting sets matching the paper's definition (L740): `V₀` is a
disconnecting set iff there exist $v, w \in V \setminus V_0$ such that every hypergraph path
between $v$ and $w$ meets $V_0$. -/
theorem isDisconnectingSet_iff_walk_mem (Γ : IncidenceHypergraph V E) (V₀ : Set V) :
    IsDisconnectingSet Γ V₀ ↔
      ∃ v w : V, v ∉ V₀ ∧ w ∉ V₀ ∧ ∀ p : Γ.adjGraph.Walk v w, ∃ u ∈ p.support, u ∈ V₀ := by
  rw [isDisconnectingSet_def]
  constructor
  · rintro ⟨v, w, hv, hw, hnr⟩
    refine ⟨v, w, hv, hw, ?_⟩
    intro p
    by_contra hnone
    push Not at hnone
    exact hnr ⟨liftWalkToTrace p hnone⟩
  · rintro ⟨v, w, hv, hw, hall⟩
    refine ⟨v, w, hv, hw, ?_⟩
    rintro ⟨q⟩
    let emb : traceGraph Γ V₀ →g Γ.adjGraph :=
      { toFun := Subtype.val
        map_rel' := fun h ↦ by
          rw [traceGraph_def, SimpleGraph.induce_adj] at h
          exact h }
    obtain ⟨u, hu_supp, hu_mem⟩ := hall (q.map emb)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hu_supp
    rcases hu_supp with ⟨x, _, rfl⟩
    exact x.2 hu_mem

/-- The vertex set in `V` corresponding to a connected component `C₁` of `traceGraph Γ V₀`. -/
def traceComponentSet (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) : Set V :=
  { v : V | ∃ hv : v ∉ V₀, (traceGraph Γ V₀).connectedComponentMk ⟨v, hv⟩ = C₁ }

/-- Definitional unfolding of `traceComponentSet`. -/
theorem traceComponentSet_def (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) :
    traceComponentSet Γ V₀ C₁ =
      { v : V | ∃ hv : v ∉ V₀, (traceGraph Γ V₀).connectedComponentMk ⟨v, hv⟩ = C₁ } := by
  rfl

@[simp]
theorem mem_traceComponentSet_iff (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) (v : V) :
    v ∈ traceComponentSet Γ V₀ C₁ ↔
      ∃ hv : v ∉ V₀, (traceGraph Γ V₀).connectedComponentMk ⟨v, hv⟩ = C₁ := by
  rfl

theorem traceComponentSet_subset_compl (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) :
    traceComponentSet Γ V₀ C₁ ⊆ V₀ᶜ := by
  rintro v ⟨hv, _⟩
  exact hv

theorem not_mem_traceComponentSet_of_mem {Γ : IncidenceHypergraph V E} {V₀ : Set V}
    {C₁ : (traceGraph Γ V₀).ConnectedComponent} {v : V} (hv : v ∈ V₀) :
    v ∉ traceComponentSet Γ V₀ C₁ := by
  rintro ⟨hnot, _⟩
  exact hnot hv

/-- If a hyperedge `e` contains both a vertex `v` in the trace component `C₁` and a vertex
`u ∉ V₀`, then `u` also lies in `C₁`. -/
theorem mem_traceComponentSet_of_inc {Γ : IncidenceHypergraph V E} {V₀ : Set V}
    {C₁ : (traceGraph Γ V₀).ConnectedComponent} {u v : V} {e : E}
    (hv : v ∈ traceComponentSet Γ V₀ C₁) (hve : Γ.inc v e) (hue : Γ.inc u e) (hu : u ∉ V₀) :
    u ∈ traceComponentSet Γ V₀ C₁ := by
  rcases hv with ⟨hv0, hvc⟩
  by_cases huv : u = v
  · subst huv
    exact ⟨hv0, hvc⟩
  · refine ⟨hu, ?_⟩
    rw [← hvc]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    exact SimpleGraph.Adj.reachable ((traceGraph_adj Γ V₀ ⟨u, hu⟩ ⟨v, hv0⟩).mpr ⟨huv, e, hue, hve⟩)

/-- A disconnecting set splits $V \setminus V_0$ into at least two nonempty trace components. -/
theorem exists_traceComponent_of_isDisconnectingSet {Γ : IncidenceHypergraph V E} {V₀ : Set V}
    (hdisc : IsDisconnectingSet Γ V₀) :
    ∃ (C₁ : (traceGraph Γ V₀).ConnectedComponent) (v₁ v₂ : V),
      v₁ ∈ traceComponentSet Γ V₀ C₁ ∧ v₂ ∈ V₀ᶜ \ traceComponentSet Γ V₀ C₁ := by
  rcases (isDisconnectingSet_def Γ V₀ ▸ hdisc) with ⟨v, w, hv, hw, hnr⟩
  refine ⟨(traceGraph Γ V₀).connectedComponentMk ⟨v, hv⟩, v, w, ⟨hv, rfl⟩, hw, ?_⟩
  rintro ⟨_, hEq⟩
  exact hnr (SimpleGraph.ConnectedComponent.exact hEq.symm)

end Connectivity

section BananaTheorem

variable {V E G : Type*} [Group G]

/-- The candidate banana tuple associated to an arbitrary vertex subset `S : Set V` and
group element `σ : G`: vertices in `S`, hyperedges meeting `S`, and incidences whose hyperedge
meets `S` receive `σ`, while all other elements receive `1`. -/
noncomputable def bananaMotionOnSet (Γ : IncidenceHypergraph V E) (S : Set V) (σ : G) :
    ElemIdx Γ → G
  | Sum.inl (Sum.inl v) => @ite _ (v ∈ S) (Classical.propDecidable _) σ 1
  | Sum.inl (Sum.inr e) => @ite _ (∃ v ∈ S, Γ.inc v e) (Classical.propDecidable _) σ 1
  | Sum.inr i => @ite _ (∃ v ∈ S, Γ.inc v i.edge) (Classical.propDecidable _) σ 1

theorem bananaMotionOnSet_inl_inl_of_mem {Γ : IncidenceHypergraph V E} {S : Set V} {σ : G}
    {v : V} (hv : v ∈ S) :
    bananaMotionOnSet Γ S σ (Sum.inl (Sum.inl v)) = σ := by
  simp [bananaMotionOnSet, hv]

theorem bananaMotionOnSet_inl_inl_of_not_mem {Γ : IncidenceHypergraph V E} {S : Set V} {σ : G}
    {v : V} (hv : v ∉ S) :
    bananaMotionOnSet Γ S σ (Sum.inl (Sum.inl v)) = 1 := by
  simp [bananaMotionOnSet, hv]

theorem bananaMotionOnSet_inl_inr_of_exists {Γ : IncidenceHypergraph V E} {S : Set V} {σ : G}
    {e : E} (he : ∃ v ∈ S, Γ.inc v e) :
    bananaMotionOnSet Γ S σ (Sum.inl (Sum.inr e)) = σ := by
  simp [bananaMotionOnSet, he]

theorem bananaMotionOnSet_inl_inr_of_not_exists {Γ : IncidenceHypergraph V E} {S : Set V} {σ : G}
    {e : E} (he : ¬ ∃ v ∈ S, Γ.inc v e) :
    bananaMotionOnSet Γ S σ (Sum.inl (Sum.inr e)) = 1 := by
  simp [bananaMotionOnSet, he]

@[simp]
theorem bananaMotionOnSet_inr_eq_edge (Γ : IncidenceHypergraph V E) (S : Set V) (σ : G)
    (i : Incidence Γ) :
    bananaMotionOnSet Γ S σ (Sum.inr i) =
      bananaMotionOnSet Γ S σ (Sum.inl (Sum.inr i.edge)) := by
  rfl

@[simp]
theorem bananaMotionOnSet_one (Γ : IncidenceHypergraph V E) (S : Set V) :
    bananaMotionOnSet Γ S (1 : G) = trivialMotion 1 := by
  funext x
  classical
  rcases x with (v | e) | i <;> simp [bananaMotionOnSet]

/-- The banana motion $M$ constructed in Theorem `banana` (L743–750) from a vertex subset `V₀`,
a connected component `C₁` of `traceGraph Γ V₀`, and an element `σ ∈ G`. -/
noncomputable def bananaMotion (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) (σ : G) : ElemIdx Γ → G :=
  bananaMotionOnSet Γ (traceComponentSet Γ V₀ C₁) σ

/-- Definitional unfolding of `bananaMotion`. -/
theorem bananaMotion_def (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) (σ : G) :
    bananaMotion Γ V₀ C₁ σ = bananaMotionOnSet Γ (traceComponentSet Γ V₀ C₁) σ := by
  rfl

@[simp]
theorem bananaMotion_one (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) :
    bananaMotion Γ V₀ C₁ (1 : G) = trivialMotion 1 :=
  bananaMotionOnSet_one Γ (traceComponentSet Γ V₀ C₁)

/-- Theorem `banana`, part 1 (L743–756): if $\sigma \in \bigcap_{v \in V_0} \rho(v)$, then
`bananaMotion Γ V₀ C₁ σ` is a motion of `ρ`. -/
theorem banana_isMotion {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) {σ : G}
    (hσ : σ ∈ ⨅ v : V₀, ρ.subgroup (Sum.inl v.1)) :
    IsMotion ρ (bananaMotion Γ V₀ C₁ σ) := by
  rw [isMotion_iff]
  intro i
  rw [bananaMotion_def]
  constructor
  · rw [bananaMotionOnSet_inr_eq_edge]
    by_cases he : ∃ v ∈ traceComponentSet Γ V₀ C₁, Γ.inc v i.edge
    · rw [bananaMotionOnSet_inl_inr_of_exists he]
      by_cases hu : i.vertex ∈ V₀
      · have hnot : i.vertex ∉ traceComponentSet Γ V₀ C₁ :=
          not_mem_traceComponentSet_of_mem hu
        rw [bananaMotionOnSet_inl_inl_of_not_mem hnot, mul_one]
        rw [Subgroup.mem_iInf] at hσ
        exact (ρ.subgroup (Sum.inl i.vertex)).inv_mem (hσ ⟨i.vertex, hu⟩)
      · rcases he with ⟨v, hv, hve⟩
        have hmem : i.vertex ∈ traceComponentSet Γ V₀ C₁ :=
          mem_traceComponentSet_of_inc hv hve i.inc_mem hu
        rw [bananaMotionOnSet_inl_inl_of_mem hmem, inv_mul_cancel]
        exact (ρ.subgroup (Sum.inl i.vertex)).one_mem
    · have hnot : i.vertex ∉ traceComponentSet Γ V₀ C₁ := fun hv ↦ he ⟨i.vertex, hv, i.inc_mem⟩
      rw [bananaMotionOnSet_inl_inr_of_not_exists he, bananaMotionOnSet_inl_inl_of_not_mem hnot]
      simp
  · rw [bananaMotionOnSet_inr_eq_edge, inv_mul_cancel]
    exact (ρ.subgroup (Sum.inr i.edge)).one_mem

/-- Theorem `banana`, part 2 (L749–759): if $\sigma \in \bigcap_{v \in V_0} \rho(v)$ is
non-identity and there exist $K_1 \subseteq C_1$ and $K_2 \subseteq (V \setminus V_0) \setminus C_1$
with $\bigcap_{x \in V_0 \cup K_1} \rho(x) = \bigcap_{y \in V_0 \cup K_2} \rho(y) = \{1\}$, then
`bananaMotion Γ V₀ C₁ σ` is not equivalent to any trivial motion. -/
theorem banana_not_equiv_trivial {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (V₀ : Set V)
    (C₁ : (traceGraph Γ V₀).ConnectedComponent) {σ : G}
    (hσ : σ ∈ ⨅ v : V₀, ρ.subgroup (Sum.inl v.1)) (hσ_ne : σ ≠ 1)
    {K₁ K₂ : Set V}
    (hK₁_sub : K₁ ⊆ traceComponentSet Γ V₀ C₁)
    (hK₂_sub : K₂ ⊆ V₀ᶜ \ traceComponentSet Γ V₀ C₁)
    (hK₁ : (⨅ x : (V₀ ∪ K₁ : Set V), ρ.subgroup (Sum.inl x.1)) = ⊥)
    (hK₂ : (⨅ y : (V₀ ∪ K₂ : Set V), ρ.subgroup (Sum.inl y.1)) = ⊥) :
    ¬ ∃ σ' : G, MotionEquiv ρ (bananaMotion Γ V₀ C₁ σ) (trivialMotion σ') := by
  rintro ⟨σ', hEq⟩
  rw [motionEquiv_iff] at hEq
  rw [Subgroup.mem_iInf] at hσ
  have hV₀_inv : ∀ v ∈ V₀, σ'⁻¹ ∈ ρ.subgroup (Sum.inl v) := by
    intro v hv
    have h1 := hEq (Sum.inl (Sum.inl v))
    rw [Realisation.subgroupAt_inl, trivialMotion_apply, bananaMotion_def,
      bananaMotionOnSet_inl_inl_of_not_mem (not_mem_traceComponentSet_of_mem hv), mul_one] at h1
    exact h1
  have hσ'_eq_σ : σ' = σ := by
    have hmem : σ'⁻¹ * σ ∈ ⨅ x : (V₀ ∪ K₁ : Set V), ρ.subgroup (Sum.inl x.1) := by
      rw [Subgroup.mem_iInf]
      rintro ⟨x, hx | hx⟩
      · exact (ρ.subgroup (Sum.inl x)).mul_mem (hV₀_inv x hx) (hσ ⟨x, hx⟩)
      · have h1 := hEq (Sum.inl (Sum.inl x))
        rw [Realisation.subgroupAt_inl, trivialMotion_apply, bananaMotion_def,
          bananaMotionOnSet_inl_inl_of_mem (hK₁_sub hx)] at h1
        exact h1
    rw [hK₁, Subgroup.mem_bot] at hmem
    exact (inv_mul_eq_one.mp hmem)
  have hσ'_eq_one : σ' = 1 := by
    have hmem : σ'⁻¹ ∈ ⨅ y : (V₀ ∪ K₂ : Set V), ρ.subgroup (Sum.inl y.1) := by
      rw [Subgroup.mem_iInf]
      rintro ⟨y, hy | hy⟩
      · exact hV₀_inv y hy
      · have h1 := hEq (Sum.inl (Sum.inl y))
        rw [Realisation.subgroupAt_inl, trivialMotion_apply, bananaMotion_def,
          bananaMotionOnSet_inl_inl_of_not_mem (hK₂_sub hy).2, mul_one] at h1
        exact h1
    rw [hK₂, Subgroup.mem_bot] at hmem
    exact inv_eq_one.mp hmem
  exact hσ_ne (hσ'_eq_σ.symm.trans hσ'_eq_one)

/-- Continuous variant of Theorem `banana` (L761–764): any continuous curve
$\gamma \colon [0, 1] \to \bigcap_{v \in V_0} \rho(v)$ starting at $1$ yields a continuous family
of motions starting at the trivial identity motion; if $\gamma(t_0) \ne 1$ and the intersection
conditions hold, then the motion at $t_0$ is not equivalent to any trivial motion. -/
theorem banana_continuous [TopologicalSpace G] {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (V₀ : Set V) (C₁ : (traceGraph Γ V₀).ConnectedComponent)
    (γ : unitInterval → G) (hγ_cont : Continuous γ) (hγ0 : γ 0 = 1)
    (hγ_mem : ∀ t : unitInterval, γ t ∈ ⨅ v : V₀, ρ.subgroup (Sum.inl v.1))
    {t₀ : unitInterval} (ht₀ : γ t₀ ≠ 1)
    {K₁ K₂ : Set V}
    (hK₁_sub : K₁ ⊆ traceComponentSet Γ V₀ C₁)
    (hK₂_sub : K₂ ⊆ V₀ᶜ \ traceComponentSet Γ V₀ C₁)
    (hK₁ : (⨅ x : (V₀ ∪ K₁ : Set V), ρ.subgroup (Sum.inl x.1)) = ⊥)
    (hK₂ : (⨅ y : (V₀ ∪ K₂ : Set V), ρ.subgroup (Sum.inl y.1)) = ⊥) :
    Continuous (fun t : unitInterval ↦ bananaMotion Γ V₀ C₁ (γ t)) ∧
    bananaMotion Γ V₀ C₁ (γ 0) = trivialMotion 1 ∧
    (∀ t : unitInterval, IsMotion ρ (bananaMotion Γ V₀ C₁ (γ t))) ∧
    ¬ ∃ σ' : G, MotionEquiv ρ (bananaMotion Γ V₀ C₁ (γ t₀)) (trivialMotion σ') := by
  refine ⟨?_, ?_, fun t ↦ banana_isMotion ρ V₀ C₁ (hγ_mem t),
    banana_not_equiv_trivial ρ V₀ C₁ (hγ_mem t₀) ht₀ hK₁_sub hK₂_sub hK₁ hK₂⟩
  · rw [continuous_pi_iff]
    intro x
    classical
    rcases x with (v | e) | i
    · by_cases hv : v ∈ traceComponentSet Γ V₀ C₁
      · convert hγ_cont using 1
        funext t
        exact bananaMotionOnSet_inl_inl_of_mem hv
      · convert continuous_const (y := (1 : G)) using 1
        funext t
        exact bananaMotionOnSet_inl_inl_of_not_mem hv
    · by_cases he : ∃ v ∈ traceComponentSet Γ V₀ C₁, Γ.inc v e
      · convert hγ_cont using 1
        funext t
        exact bananaMotionOnSet_inl_inr_of_exists he
      · convert continuous_const (y := (1 : G)) using 1
        funext t
        exact bananaMotionOnSet_inl_inr_of_not_exists he
    · by_cases he : ∃ v ∈ traceComponentSet Γ V₀ C₁, Γ.inc v i.edge
      · convert hγ_cont using 1
        funext t
        rw [bananaMotion_def, bananaMotionOnSet_inr_eq_edge]
        exact bananaMotionOnSet_inl_inr_of_exists he
      · convert continuous_const (y := (1 : G)) using 1
        funext t
        rw [bananaMotion_def, bananaMotionOnSet_inr_eq_edge]
        exact bananaMotionOnSet_inl_inr_of_not_exists he
  · rw [hγ0, bananaMotion_one]

end BananaTheorem

/-! #### Counterexample for Erratum #2 (strictly induced hypergraph in Theorem `banana`) -/

section BananaErratum

/-- The adjacency graph of the strictly induced hypergraph $(V \setminus V_0, E(V \setminus V_0))$
where $E(V \setminus V_0) = \{e \in E \mid e \subseteq V \setminus V_0\}$ (`arXiv:2305.07588v1`,
L740). -/
def strictInducedAdjGraph {V E : Type*} (Γ : IncidenceHypergraph V E) (V₀ : Set V) :
    SimpleGraph { v : V // v ∉ V₀ } where
  Adj u w := u.1 ≠ w.1 ∧ ∃ e : E, (∀ x : V, Γ.inc x e → x ∉ V₀) ∧ Γ.inc u.1 e ∧ Γ.inc w.1 e
  symm := ⟨fun _ _ ⟨hne, e, hsub, hu, hw⟩ ↦ ⟨hne.symm, e, hsub, hw, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `strictInducedAdjGraph`. -/
theorem strictInducedAdjGraph_def {V E : Type*} (Γ : IncidenceHypergraph V E) (V₀ : Set V) :
    strictInducedAdjGraph Γ V₀ =
      { Adj := fun u w ↦
          u.1 ≠ w.1 ∧ ∃ e : E, (∀ x : V, Γ.inc x e → x ∉ V₀) ∧ Γ.inc u.1 e ∧ Γ.inc w.1 e
        symm := ⟨fun _ _ ⟨hne, e, hsub, hu, hw⟩ ↦ ⟨hne.symm, e, hsub, hw, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

@[simp]
theorem strictInducedAdjGraph_adj {V E : Type*} (Γ : IncidenceHypergraph V E) (V₀ : Set V)
    (u w : { v : V // v ∉ V₀ }) :
    (strictInducedAdjGraph Γ V₀).Adj u w ↔
      u.1 ≠ w.1 ∧ ∃ e : E, (∀ x : V, Γ.inc x e → x ∉ V₀) ∧ Γ.inc u.1 e ∧ Γ.inc w.1 e := by
  rfl

/-- Counterexample hypergraph on `Fin 4` with two hyperedges $e_0 = \{0, 1, 2\}$ and
$e_1 = \{2, 3\}$. -/
def strictBananaHypergraph : IncidenceHypergraph (Fin 4) (Fin 2) where
  inc v e :=
    match e with
    | ⟨0, _⟩ => v = 0 ∨ v = 1 ∨ v = 2
    | ⟨1, _⟩ => v = 2 ∨ v = 3

/-- Graph-of-groups realisation of `strictBananaHypergraph` in `Equiv.Perm (Fin 2)` assigning
$\top$ to vertex $2$ and $\bot$ to all other vertices and hyperedges. -/
def strictBananaRealisation :
    Realisation strictBananaHypergraph (Equiv.Perm (Fin 2)) where
  subgroup
    | Sum.inl v => if v = 2 then ⊤ else ⊥
    | Sum.inr _ => ⊥

/-- Counterexample for Erratum #2 (`arXiv:2305.07588v1`, L740–759): with disconnecting set
$V_0 = \{2\}$ in `strictBananaHypergraph` and $\sigma = \mathrm{swap}(0, 1) \in \rho(2) \setminus
\{1\}$, the singleton $\{0\}$ is a connected component of `strictInducedAdjGraph` (and satisfies
the intersection hypotheses with $K_1 = \{0\}, K_2 = \{3\}$), yet the resulting tuple
`bananaMotionOnSet strictBananaHypergraph {0} σ` is not a motion. -/
theorem banana_strict_induced_counterexample :
    let V₀ : Set (Fin 4) := {2}
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let h0 : (0 : Fin 4) ∉ V₀ := by simp [V₀]
    let C₀ := (strictInducedAdjGraph strictBananaHypergraph V₀).connectedComponentMk ⟨0, h0⟩
    IsDisconnectingSet strictBananaHypergraph V₀ ∧
    σ ≠ 1 ∧
    σ ∈ (⨅ v : V₀, strictBananaRealisation.subgroup (Sum.inl v.1)) ∧
    { v : Fin 4 | ∃ hv : v ∉ V₀,
        (strictInducedAdjGraph strictBananaHypergraph V₀).connectedComponentMk ⟨v, hv⟩ = C₀ } =
      {0} ∧
    (⨅ x : (V₀ ∪ ({0} : Set (Fin 4)) : Set (Fin 4)),
      strictBananaRealisation.subgroup (Sum.inl x.1)) = ⊥ ∧
    (⨅ y : (V₀ ∪ ({3} : Set (Fin 4)) : Set (Fin 4)),
      strictBananaRealisation.subgroup (Sum.inl y.1)) = ⊥ ∧
    ¬ IsMotion strictBananaRealisation (bananaMotionOnSet strictBananaHypergraph {0} σ) := by
  intro V₀ σ h0 C₀
  have h3 : (3 : Fin 4) ∉ V₀ := by simp [V₀]
  have hdisc : IsDisconnectingSet strictBananaHypergraph V₀ := by
    refine ⟨0, 3, h0, h3, ?_⟩
    rintro ⟨p⟩
    cases p.reverse with
    | @cons _ u _ hadj _ =>
      rw [traceGraph_adj] at hadj
      rcases hadj with ⟨hne, e, h3e, hue⟩
      fin_cases e
      · simp [strictBananaHypergraph] at h3e
      · rcases hue with hu2 | hu3
        · exact u.2 hu2
        · exact hne hu3.symm
  have hσ_ne : σ ≠ 1 := by decide
  have hσ_mem : σ ∈ ⨅ v : V₀, strictBananaRealisation.subgroup (Sum.inl v.1) := by
    rw [Subgroup.mem_iInf]
    rintro ⟨v, hv⟩
    have hv2 : v = 2 := hv
    subst hv2
    simp [strictBananaRealisation]
  have hcomp : { v : Fin 4 | ∃ hv : v ∉ V₀,
      (strictInducedAdjGraph strictBananaHypergraph V₀).connectedComponentMk ⟨v, hv⟩ = C₀ } =
      {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv, hEq⟩
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hEq
      cases p with
      | nil => rfl
      | @cons _ _ _ hadj _ =>
        rcases hadj with ⟨_, e, hsub, _, _⟩
        fin_cases e
        · exact absurd (by simp [V₀]) (hsub 2 (by simp [strictBananaHypergraph]))
        · exact absurd (by simp [V₀]) (hsub 2 (by simp [strictBananaHypergraph]))
    · rintro rfl
      exact ⟨h0, rfl⟩
  have hK₁ : (⨅ x : (V₀ ∪ ({0} : Set (Fin 4)) : Set (Fin 4)),
      strictBananaRealisation.subgroup (Sum.inl x.1)) = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      (⨅ x : (V₀ ∪ ({0} : Set (Fin 4)) : Set (Fin 4)),
          strictBananaRealisation.subgroup (Sum.inl x.1)) ≤
          strictBananaRealisation.subgroup (Sum.inl 0) :=
        iInf_le (fun x : (V₀ ∪ ({0} : Set (Fin 4)) : Set (Fin 4)) ↦
          strictBananaRealisation.subgroup (Sum.inl x.1)) ⟨0, Or.inr rfl⟩
      _ = ⊥ := by simp [strictBananaRealisation]
  have hK₂ : (⨅ y : (V₀ ∪ ({3} : Set (Fin 4)) : Set (Fin 4)),
      strictBananaRealisation.subgroup (Sum.inl y.1)) = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      (⨅ y : (V₀ ∪ ({3} : Set (Fin 4)) : Set (Fin 4)),
          strictBananaRealisation.subgroup (Sum.inl y.1)) ≤
          strictBananaRealisation.subgroup (Sum.inl 3) :=
        iInf_le (fun y : (V₀ ∪ ({3} : Set (Fin 4)) : Set (Fin 4)) ↦
          strictBananaRealisation.subgroup (Sum.inl y.1)) ⟨3, Or.inr rfl⟩
      _ = ⊥ := by simp [strictBananaRealisation]
  have hnot : ¬ IsMotion strictBananaRealisation
      (bananaMotionOnSet strictBananaHypergraph {0} σ) := by
    intro hM
    let i : Incidence strictBananaHypergraph := ⟨1, 0, by simp [strictBananaHypergraph]⟩
    have hi := (isMotion_iff.mp hM i).1
    have he0 : ∃ v ∈ ({0} : Set (Fin 4)), strictBananaHypergraph.inc v 0 :=
      ⟨0, rfl, by simp [strictBananaHypergraph]⟩
    have h1not : (1 : Fin 4) ∉ ({0} : Set (Fin 4)) := by decide
    rw [bananaMotionOnSet_inr_eq_edge, bananaMotionOnSet_inl_inr_of_exists he0,
      bananaMotionOnSet_inl_inl_of_not_mem h1not, mul_one] at hi
    have hbot : strictBananaRealisation.subgroup (Sum.inl 1) = ⊥ := by
      simp [strictBananaRealisation]
    rw [hbot, Subgroup.mem_bot] at hi
    exact hσ_ne (inv_eq_one.mp hi)
  exact ⟨hdisc, hσ_ne, hσ_mem, hcomp, hK₁, hK₂, hnot⟩

end BananaErratum

/-! ### Section 3.5: The coset graph and Theorem `sections - motions` -/

section CosetGraphSections

variable {V E G : Type*} [Group G]

/-- The coset graph $X$ of a graph-of-groups realisation $\rho(\Gamma)$ (Section 3.5, L777–790):
vertices are $\bigsqcup_{x \in V \sqcup E} G / \rho(x)$, and $\langle \mathrm{inl}\,v, c_1 \rangle$
is adjacent to $\langle \mathrm{inr}\,e, c_2 \rangle$ iff `Γ.inc v e` and there exists $g \in G$
representing both cosets $c_1 = g\rho(v)$ and $c_2 = g\rho(e)$. -/
def cosetGraph {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    SimpleGraph ((x : V ⊕ E) × (G ⧸ ρ.subgroup x)) where
  Adj p q :=
    match p, q with
    | ⟨Sum.inl v, c₁⟩, ⟨Sum.inr e, c₂⟩ =>
        Γ.inc v e ∧ ∃ g : G,
          (g : G ⧸ ρ.subgroup (Sum.inl v)) = c₁ ∧
          (g : G ⧸ ρ.subgroup (Sum.inr e)) = c₂
    | ⟨Sum.inr e, c₂⟩, ⟨Sum.inl v, c₁⟩ =>
        Γ.inc v e ∧ ∃ g : G,
          (g : G ⧸ ρ.subgroup (Sum.inl v)) = c₁ ∧
          (g : G ⧸ ρ.subgroup (Sum.inr e)) = c₂
    | _, _ => False
  symm := ⟨fun p q h ↦ by
    rcases p with ⟨x | x, c₁⟩ <;> rcases q with ⟨y | y, _⟩ <;> exact h⟩
  loopless := ⟨fun p ↦ by
    rcases p with ⟨x | x, c⟩ <;> exact id⟩

/-- Definitional unfolding of `cosetGraph`. -/
theorem cosetGraph_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    cosetGraph ρ =
      { Adj := fun p q ↦
          match p, q with
          | ⟨Sum.inl v, c₁⟩, ⟨Sum.inr e, c₂⟩ =>
              Γ.inc v e ∧ ∃ g : G,
                (g : G ⧸ ρ.subgroup (Sum.inl v)) = c₁ ∧
                (g : G ⧸ ρ.subgroup (Sum.inr e)) = c₂
          | ⟨Sum.inr e, c₂⟩, ⟨Sum.inl v, c₁⟩ =>
              Γ.inc v e ∧ ∃ g : G,
                (g : G ⧸ ρ.subgroup (Sum.inl v)) = c₁ ∧
                (g : G ⧸ ρ.subgroup (Sum.inr e)) = c₂
          | _, _ => False
        symm := ⟨fun p q h ↦ by
          rcases p with ⟨x | x, c₁⟩ <;> rcases q with ⟨y | y, _⟩ <;> exact h⟩
        loopless := ⟨fun p ↦ by
          rcases p with ⟨x | x, c⟩ <;> exact id⟩ } := by
  rfl

@[simp]
theorem cosetGraph_adj_inl_inr {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (v : V) (e : E) (c₁ : G ⧸ ρ.subgroup (Sum.inl v)) (c₂ : G ⧸ ρ.subgroup (Sum.inr e)) :
    (cosetGraph ρ).Adj ⟨Sum.inl v, c₁⟩ ⟨Sum.inr e, c₂⟩ ↔
      Γ.inc v e ∧ ∃ g : G,
        (g : G ⧸ ρ.subgroup (Sum.inl v)) = c₁ ∧
        (g : G ⧸ ρ.subgroup (Sum.inr e)) = c₂ := by
  rfl

@[simp]
theorem cosetGraph_adj_inr_inl {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (e : E) (v : V) (c₂ : G ⧸ ρ.subgroup (Sum.inr e)) (c₁ : G ⧸ ρ.subgroup (Sum.inl v)) :
    (cosetGraph ρ).Adj ⟨Sum.inr e, c₂⟩ ⟨Sum.inl v, c₁⟩ ↔
      Γ.inc v e ∧ ∃ g : G,
        (g : G ⧸ ρ.subgroup (Sum.inl v)) = c₁ ∧
        (g : G ⧸ ρ.subgroup (Sum.inr e)) = c₂ := by
  rfl

@[simp]
theorem not_cosetGraph_adj_inl_inl {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (v₁ v₂ : V) (c₁ : G ⧸ ρ.subgroup (Sum.inl v₁)) (c₂ : G ⧸ ρ.subgroup (Sum.inl v₂)) :
    ¬ (cosetGraph ρ).Adj ⟨Sum.inl v₁, c₁⟩ ⟨Sum.inl v₂, c₂⟩ := by
  intro h
  exact h

@[simp]
theorem not_cosetGraph_adj_inr_inr {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (e₁ e₂ : E) (c₁ : G ⧸ ρ.subgroup (Sum.inr e₁)) (c₂ : G ⧸ ρ.subgroup (Sum.inr e₂)) :
    ¬ (cosetGraph ρ).Adj ⟨Sum.inr e₁, c₁⟩ ⟨Sum.inr e₂, c₂⟩ := by
  intro h
  exact h

/-- Two group elements defining the same endpoints $g_1 \rho(v) = g_2 \rho(v)$ and
$g_1 \rho(e) = g_2 \rho(e)$ define the same incidence coset $g_1 \rho(i) = g_2 \rho(i)$, showing
that edges of $X$ have no parallel multiplicities. -/
theorem incidence_coset_eq_of_endpoints_eq {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (i : Incidence Γ) {g₁ g₂ : G}
    (hv : (g₁ : G ⧸ ρ.subgroup (Sum.inl i.vertex)) = (g₂ : G ⧸ ρ.subgroup (Sum.inl i.vertex)))
    (he : (g₁ : G ⧸ ρ.subgroup (Sum.inr i.edge)) = (g₂ : G ⧸ ρ.subgroup (Sum.inr i.edge))) :
    (g₁ : G ⧸ ρ.subgroupAt (Sum.inr i)) = (g₂ : G ⧸ ρ.subgroupAt (Sum.inr i)) := by
  rw [QuotientGroup.eq] at hv he ⊢
  rw [Realisation.subgroupAt_inr]
  exact ⟨hv, he⟩

/-- The canonical graph homomorphism $q \colon X \to I(\Gamma)$ sending $g\rho(x) \mapsto x$
(L791–795). -/
def cosetGraphProj {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    cosetGraph ρ →g incidenceGraph Γ where
  toFun p := p.1
  map_rel' := by
    rintro ⟨x | x, c₁⟩ ⟨y | y, c₂⟩ h
    · exact False.elim h
    · exact (incidenceGraph_adj_inl_inr Γ x y).mpr h.1
    · exact (incidenceGraph_adj_inr_inl Γ x y).mpr h.1
    · exact False.elim h

/-- Definitional unfolding of `cosetGraphProj`. -/
theorem cosetGraphProj_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    cosetGraphProj ρ =
      { toFun := fun p ↦ p.1
        map_rel' := by
          rintro ⟨x | x, c₁⟩ ⟨y | y, c₂⟩ h
          · exact False.elim h
          · exact (incidenceGraph_adj_inl_inr Γ x y).mpr h.1
          · exact (incidenceGraph_adj_inr_inl Γ x y).mpr h.1
          · exact False.elim h } := by
  rfl

@[simp]
theorem cosetGraphProj_apply {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (p : (x : V ⊕ E) × (G ⧸ ρ.subgroup x)) :
    cosetGraphProj ρ p = p.1 := by
  rfl

/-- The left action of `g : G` on `cosetGraph ρ` by graph automorphisms, sending
$\langle x, c \rangle \mapsto \langle x, g \cdot c \rangle$ (L795–799). -/
def cosetGraphAct {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (g : G) :
    cosetGraph ρ ≃g cosetGraph ρ where
  toFun p := ⟨p.1, g • p.2⟩
  invFun p := ⟨p.1, g⁻¹ • p.2⟩
  left_inv p := by
    rcases p with ⟨x, c⟩
    simp
  right_inv p := by
    rcases p with ⟨x, c⟩
    simp
  map_rel_iff' := by
    rintro ⟨v | e, c₁⟩ ⟨w | f, c₂⟩
    · simp
    · simp only [cosetGraph_adj_inl_inr, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨hinc, h, hh₁, hh₂⟩
        refine ⟨hinc, g⁻¹ * h, ?_, ?_⟩
        · have h1 := congrArg (g⁻¹ • ·) hh₁
          simpa [← mul_smul] using h1
        · have h2 := congrArg (g⁻¹ • ·) hh₂
          simpa [← mul_smul] using h2
      · rintro ⟨hinc, h, hh₁, hh₂⟩
        refine ⟨hinc, g * h, ?_, ?_⟩
        · rw [← hh₁]
          rfl
        · rw [← hh₂]
          rfl
    · simp only [cosetGraph_adj_inr_inl, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨hinc, h, hh₁, hh₂⟩
        refine ⟨hinc, g⁻¹ * h, ?_, ?_⟩
        · have h1 := congrArg (g⁻¹ • ·) hh₁
          simpa [← mul_smul] using h1
        · have h2 := congrArg (g⁻¹ • ·) hh₂
          simpa [← mul_smul] using h2
      · rintro ⟨hinc, h, hh₁, hh₂⟩
        refine ⟨hinc, g * h, ?_, ?_⟩
        · rw [← hh₁]
          rfl
        · rw [← hh₂]
          rfl
    · simp

@[simp]
theorem cosetGraphAct_apply {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (g : G)
    (x : V ⊕ E) (c : G ⧸ ρ.subgroup x) :
    cosetGraphAct ρ g ⟨x, c⟩ = ⟨x, g • c⟩ := by
  rfl

@[simp]
theorem cosetGraphAct_one {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (p : (x : V ⊕ E) × (G ⧸ ρ.subgroup x)) :
    cosetGraphAct ρ 1 p = p := by
  rcases p with ⟨x, c⟩
  simp

theorem cosetGraphAct_mul {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (g₁ g₂ : G)
    (p : (x : V ⊕ E) × (G ⧸ ρ.subgroup x)) :
    cosetGraphAct ρ (g₁ * g₂) p = cosetGraphAct ρ g₁ (cosetGraphAct ρ g₂ p) := by
  rcases p with ⟨x, c⟩
  simp [mul_smul]

/-- The projection $q \colon X \to I(\Gamma)$ is invariant under the $G$-action (L799). -/
theorem cosetGraphProj_cosetGraphAct {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (g : G)
    (p : (x : V ⊕ E) × (G ⧸ ρ.subgroup x)) :
    cosetGraphProj ρ (cosetGraphAct ρ g p) = cosetGraphProj ρ p := by
  rcases p with ⟨x, c⟩
  rfl

/-- If $\bigcap_{x \in V \sqcup E \sqcup I} \rho(x) = \{1\}$, then the $G$-action on `cosetGraph ρ`
is faithful (L799). -/
theorem cosetGraphAct_injective {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (hinf : (⨅ x : ElemIdx Γ, ρ.subgroupAt x) = ⊥) :
    Function.Injective (cosetGraphAct ρ) := by
  intro g₁ g₂ heq
  have hmem : g₂⁻¹ * g₁ ∈ ⨅ x : ElemIdx Γ, ρ.subgroupAt x := by
    rw [Subgroup.mem_iInf]
    have hxy : ∀ x : V ⊕ E, g₂⁻¹ * g₁ ∈ ρ.subgroup x := by
      intro x
      have hp := congrArg
        (fun f : cosetGraph ρ ≃g cosetGraph ρ ↦ f ⟨x, ((1 : G) : G ⧸ ρ.subgroup x)⟩) heq
      simp only [cosetGraphAct_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hp
      have hmk : (g₁ : G ⧸ ρ.subgroup x) = (g₂ : G ⧸ ρ.subgroup x) := by
        change ((g₁ * 1 : G) : G ⧸ ρ.subgroup x) = ((g₂ * 1 : G) : G ⧸ ρ.subgroup x) at hp
        simpa using hp
      exact QuotientGroup.eq.mp hmk.symm
    intro z
    rcases z with x | i
    · rw [Realisation.subgroupAt_inl]
      exact hxy x
    · rw [Realisation.subgroupAt_inr]
      exact ⟨hxy (Sum.inl i.vertex), hxy (Sum.inr i.edge)⟩
  rw [hinf, Subgroup.mem_bot] at hmem
  exact (inv_mul_eq_one.mp hmem).symm

/-- The graph-homomorphism section $s_M \colon I(\Gamma) \to X$ associated to a motion `M` of
`ρ`, sending $x \in V \sqcup E$ to $\langle x, M_x \rho(x) \rangle$ (Theorem `sections - motions`,
L808–832). -/
def motionToSection {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (M : Motion ρ) :
    { s : incidenceGraph Γ →g cosetGraph ρ // ∀ x, cosetGraphProj ρ (s x) = x } :=
  ⟨{ toFun := fun x ↦ ⟨x, (M.1 (Sum.inl x) : G ⧸ ρ.subgroup x)⟩
     map_rel' := by
       rintro (v | e) (w | f) h
       · exact False.elim (not_incidenceGraph_adj_inl_inl Γ v w h)
       · have hvf : Γ.inc v f := (incidenceGraph_adj_inl_inr Γ v f).mp h
         let i : Incidence Γ := ⟨v, f, hvf⟩
         have hi := isMotion_iff.mp M.2 i
         refine ⟨hvf, M.1 (Sum.inr i), ?_, ?_⟩
         · exact QuotientGroup.eq.mpr hi.1
         · exact QuotientGroup.eq.mpr hi.2
       · have hwe : Γ.inc w e := (incidenceGraph_adj_inr_inl Γ e w).mp h
         let i : Incidence Γ := ⟨w, e, hwe⟩
         have hi := isMotion_iff.mp M.2 i
         refine ⟨hwe, M.1 (Sum.inr i), ?_, ?_⟩
         · exact QuotientGroup.eq.mpr hi.1
         · exact QuotientGroup.eq.mpr hi.2
       · exact False.elim (not_incidenceGraph_adj_inr_inr Γ e f h) },
   fun _ ↦ rfl⟩

@[simp]
theorem motionToSection_apply {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (M : Motion ρ)
    (x : V ⊕ E) :
    (motionToSection ρ M).1 x = ⟨x, (M.1 (Sum.inl x) : G ⧸ ρ.subgroup x)⟩ := by
  rfl

/-- Two motions of `ρ` induce the same section of `cosetGraphProj ρ` if and only if they are
equivalent motions (L833–842). -/
theorem motionToSection_eq_iff {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (M₁ M₂ : Motion ρ) :
    motionToSection ρ M₁ = motionToSection ρ M₂ ↔ MotionEquiv ρ M₁.1 M₂.1 := by
  constructor
  · intro heq
    have hx : ∀ x : V ⊕ E, (M₂.1 (Sum.inl x))⁻¹ * M₁.1 (Sum.inl x) ∈ ρ.subgroup x := by
      intro x
      have h1 := congrArg (fun s ↦ s.1 x) heq
      simp only [motionToSection_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h1
      exact QuotientGroup.eq.mp h1.symm
    rw [motionEquiv_iff]
    intro z
    rcases z with x | i
    · rw [Realisation.subgroupAt_inl]
      exact hx x
    · have h1i := isMotion_iff.mp M₁.2 i
      have h2i := isMotion_iff.mp M₂.2 i
      rw [Realisation.subgroupAt_inr]
      constructor
      · have hprod := (ρ.subgroup (Sum.inl i.vertex)).mul_mem
          ((ρ.subgroup (Sum.inl i.vertex)).mul_mem h2i.1 (hx (Sum.inl i.vertex)))
          ((ρ.subgroup (Sum.inl i.vertex)).inv_mem h1i.1)
        have hEq : (M₂.1 (Sum.inr i))⁻¹ * M₁.1 (Sum.inr i) =
            ((M₂.1 (Sum.inr i))⁻¹ * M₂.1 (Sum.inl (Sum.inl i.vertex))) *
              ((M₂.1 (Sum.inl (Sum.inl i.vertex)))⁻¹ * M₁.1 (Sum.inl (Sum.inl i.vertex))) *
              ((M₁.1 (Sum.inr i))⁻¹ * M₁.1 (Sum.inl (Sum.inl i.vertex)))⁻¹ := by
          group
        rwa [hEq]
      · have hprod := (ρ.subgroup (Sum.inr i.edge)).mul_mem
          ((ρ.subgroup (Sum.inr i.edge)).mul_mem h2i.2 (hx (Sum.inr i.edge)))
          ((ρ.subgroup (Sum.inr i.edge)).inv_mem h1i.2)
        have hEq : (M₂.1 (Sum.inr i))⁻¹ * M₁.1 (Sum.inr i) =
            ((M₂.1 (Sum.inr i))⁻¹ * M₂.1 (Sum.inl (Sum.inr i.edge))) *
              ((M₂.1 (Sum.inl (Sum.inr i.edge)))⁻¹ * M₁.1 (Sum.inl (Sum.inr i.edge))) *
              ((M₁.1 (Sum.inr i))⁻¹ * M₁.1 (Sum.inl (Sum.inr i.edge)))⁻¹ := by
          group
        rwa [hEq]
  · intro heq
    rw [motionEquiv_iff] at heq
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    have hx := heq (Sum.inl x)
    rw [Realisation.subgroupAt_inl] at hx
    simp only [motionToSection_apply]
    exact congrArg (Sigma.mk x) (QuotientGroup.eq.mpr hx).symm

private theorem sigma_eq_mk_cast {α : Type*} {β : α → Type*} {x : α} (p : (y : α) × β y)
    (h : p.1 = x) : p = ⟨x, h ▸ p.2⟩ := by
  rcases p with ⟨y, b⟩
  subst h
  rfl

private def sectionCoset {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (s : { s : incidenceGraph Γ →g cosetGraph ρ // ∀ x, cosetGraphProj ρ (s x) = x })
    (x : V ⊕ E) : G ⧸ ρ.subgroup x :=
  (s.2 x) ▸ (s.1 x).2

private theorem section_eq_mk_sectionCoset {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (s : { s : incidenceGraph Γ →g cosetGraph ρ // ∀ x, cosetGraphProj ρ (s x) = x })
    (x : V ⊕ E) :
    s.1 x = ⟨x, sectionCoset ρ s x⟩ :=
  sigma_eq_mk_cast (s.1 x) (s.2 x)

/-- Every section of `cosetGraphProj ρ` arises from a motion of `ρ` (L844). -/
theorem motionToSection_surjective {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    Function.Surjective (motionToSection ρ) := by
  intro s
  have hrep : ∀ x : V ⊕ E, ∃ g : G, (g : G ⧸ ρ.subgroup x) = sectionCoset ρ s x :=
    fun x ↦ Quotient.exists_rep (sectionCoset ρ s x)
  choose gElem hgElem using hrep
  have hinc : ∀ i : Incidence Γ, ∃ g : G,
      (g : G ⧸ ρ.subgroup (Sum.inl i.vertex)) = (gElem (Sum.inl i.vertex) : _) ∧
      (g : G ⧸ ρ.subgroup (Sum.inr i.edge)) = (gElem (Sum.inr i.edge) : _) := by
    intro i
    have hadj : (cosetGraph ρ).Adj (s.1 (Sum.inl i.vertex)) (s.1 (Sum.inr i.edge)) :=
      s.1.map_rel ((incidenceGraph_adj_inl_inr Γ i.vertex i.edge).mpr i.inc_mem)
    rw [section_eq_mk_sectionCoset ρ s (Sum.inl i.vertex),
      section_eq_mk_sectionCoset ρ s (Sum.inr i.edge), cosetGraph_adj_inl_inr] at hadj
    rcases hadj.2 with ⟨g, hgv, hge⟩
    exact ⟨g, hgv.trans (hgElem (Sum.inl i.vertex)).symm, hge.trans (hgElem (Sum.inr i.edge)).symm⟩
  choose gInc hgInc using hinc
  let σ : ElemIdx Γ → G
    | Sum.inl x => gElem x
    | Sum.inr i => gInc i
  have hM : IsMotion ρ σ := by
    rw [isMotion_iff]
    intro i
    exact ⟨QuotientGroup.eq.mp (hgInc i).1, QuotientGroup.eq.mp (hgInc i).2⟩
  refine ⟨⟨σ, hM⟩, ?_⟩
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  rw [motionToSection_apply, section_eq_mk_sectionCoset ρ s x]
  exact congrArg (Sigma.mk x) (hgElem x)

/-- Theorem `sections - motions` (L801–845): canonical bijection between equivalence classes of
motions of $\rho(\Gamma)$ and graph-homomorphism sections of $q \colon X \to I(\Gamma)$,
sending $[M] \mapsto (x \mapsto \langle x, M_x \rho(x) \rangle)$. -/
noncomputable def motionsQuotientEquivSections {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    Quotient (motionSetoid ρ) ≃
      { s : incidenceGraph Γ →g cosetGraph ρ // ∀ x, cosetGraphProj ρ (s x) = x } :=
  Equiv.ofBijective
    (Quotient.lift (motionToSection ρ) fun M₁ M₂ h ↦
      (motionToSection_eq_iff ρ M₁ M₂).mpr ((motionSetoid_r ρ M₁ M₂).mp h))
    ⟨by
      intro q₁ q₂ h
      induction q₁ using Quotient.ind with | _ M₁ =>
      induction q₂ using Quotient.ind with | _ M₂ =>
      exact Quotient.sound ((motionSetoid_r ρ M₁ M₂).mpr ((motionToSection_eq_iff ρ M₁ M₂).mp h)),
     by
      intro s
      obtain ⟨M, rfl⟩ := motionToSection_surjective ρ s
      exact ⟨Quotient.mk (motionSetoid ρ) M, rfl⟩⟩

@[simp]
theorem motionsQuotientEquivSections_mk {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (M : Motion ρ) :
    motionsQuotientEquivSections ρ (Quotient.mk (motionSetoid ρ) M) = motionToSection ρ M := by
  rfl

theorem motionsQuotientEquivSections_mk_apply {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (M : Motion ρ) (x : V ⊕ E) :
    (motionsQuotientEquivSections ρ (Quotient.mk (motionSetoid ρ) M)).1 x =
      ⟨x, (M.1 (Sum.inl x) : G ⧸ ρ.subgroup x)⟩ := by
  rfl

theorem motionsQuotientEquivSections_symm_apply_eq {Γ : IncidenceHypergraph V E}
    (ρ : Realisation Γ G)
    (s : { s : incidenceGraph Γ →g cosetGraph ρ // ∀ x, cosetGraphProj ρ (s x) = x })
    (M : Motion ρ) :
    (motionsQuotientEquivSections ρ).symm s = Quotient.mk (motionSetoid ρ) M ↔
      motionToSection ρ M = s := by
  rw [Equiv.symm_apply_eq, motionsQuotientEquivSections_mk, eq_comm]

end CosetGraphSections

end Papers.arxiv_2305_07588
