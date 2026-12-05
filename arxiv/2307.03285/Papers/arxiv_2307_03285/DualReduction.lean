module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Bérczi-Kovács, András Frank, "A
   network flow approach to a common generalization of Clar and Fries numbers",
   arXiv:2307.03285, https://arxiv.org/abs/2307.03285, DOI:
   https://doi.org/10.1016/j.disc.2024.114145. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03285.PlanarCohomology

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Planar Dual Reduction of the Double-Weighted Clar–Fries Problem

This module formalizes under standard Lean axioms the planar dual reduction of the
double-weighted Clar–Fries problem to the double-weighted source-sink pair problem on directed
graphs in E. Bérczi-Kovács and A. Frank, *A network flow approach to a common generalization of
Clar and Fries numbers* (`arXiv:2307.03285`).

Given a 2-connected plane bipartite graph $G = (S, T; E)$ and a reference perfect matching $M$, we
construct the primal matching orientation $\overrightarrow{G}_M$ (`PlaneBipartiteGraph.primalHom`)
and its left-to-right planar dual digraph $D_M$ (`PlaneBipartiteGraph.dualHom`), prove the standing
digraph axioms for $D_M$ (looplessness, at least two faces, weak connectivity, and edge-arc
bijection), establish the exact bijection between perfect matchings of $G$ and dicut-equivalent
reorientations of $D_M$ via planar `1`-cochain coboundary exactness, and deduce the equivalence
between maximizing the double-weighted Clar–Fries objective over perfect matchings of $G$ and
maximizing the double-weighted source-sink objective over source-sink pairs of $D_M$. We also
verify on `dominoPlaneGraph` that asymmetric double weightings separate the `(w₁, w₂)` and
`(w₂, w₁)` optima.

## Main declarations

* `Papers.arxiv_2307_03285.sourceNodes`, `Papers.arxiv_2307_03285.sinkNodes`,
  `Papers.arxiv_2307_03285.doubleWeightedReorientObj`,
  `Papers.arxiv_2307_03285.isGreatest_doubleWeightedReorientObj_iff_soSi`: double-weighted
  source-sink pair problem on general weakly connected digraphs.
* `Papers.arxiv_2307_03285.PlaneBipartiteGraph.primalHom`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.primalFlipOfMatching`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isDiCircuitEquiv_of_isPerfectMatching`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.exists_isPerfectMatching_of_isDiCircuitEquiv`:
  primal matching orientation $\overrightarrow{G}_M$ and di-circuit equivalence of perfect
  matchings.
* `Papers.arxiv_2307_03285.PlaneBipartiteGraph.dualHom`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isLoopless_dualHom`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.two_le_card_face`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isWeaklyConnected_dualHom`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.arcDualHomEquivEdge`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.card_arc_dualHom`: left-to-right planar dual
  digraph $D_M$ and standing digraph properties.
* `Papers.arxiv_2307_03285.PlaneBipartiteGraph.dualFlipOfMatching`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.matchingOfDualFlip`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isDicutEquivReorientation_dualFlipOfMatching`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isPerfectMatching_matchingOfDualFlip`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.perfectMatchingEquivDicutEquivReorientation`:
  mutually inverse bijection between perfect matchings of $G$ and dicut-equivalent reorientations
  of $D_M$.
* `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isSourceNode_dualHom_iff`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isSinkNode_dualHom_iff`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isSoSiPair_dualHom_iff`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isSinkStable_dualHom_iff_isClarSet`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isResonant_dualHom_iff_isFriesSet`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isGreatest_doubleWeightedClarFriesObj_iff_soSi`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.doubleWeightedClarFries_eq_soSi_max`:
  source-sink characterization of alternating faces and equivalence of the double-weighted
  Clar–Fries and source-sink pair problems.
* `Papers.arxiv_2307_03285.dominoPlaneGraph_doubleWeighted_asymmetric`: concrete benchmark on
  `dominoPlaneGraph` witnessing directional asymmetry of `(w₁, w₂)` versus `(w₂, w₁)`.

## Source correspondence

* Section 2.1, Problem 1 `\label{def:DWCFP}`, Problem 2 `\label{def:WSSP}`, and Claim 2.1
  (lines 830–894): `doubleWeightedReorientObj`, `isGreatest_doubleWeightedReorientObj_iff_soSi`,
  `PlaneBipartiteGraph.dualHom`, `PlaneBipartiteGraph.isDiCircuitEquiv_of_isPerfectMatching`,
  `PlaneBipartiteGraph.isDicutEquivReorientation_dualFlipOfMatching`,
  `PlaneBipartiteGraph.isPerfectMatching_matchingOfDualFlip`,
  `PlaneBipartiteGraph.perfectMatchingEquivDicutEquivReorientation`,
  `PlaneBipartiteGraph.isSoSiPair_dualHom_iff`,
  `PlaneBipartiteGraph.isGreatest_doubleWeightedClarFriesObj_iff_soSi`,
  `PlaneBipartiteGraph.doubleWeightedClarFries_eq_soSi_max`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03285

open Finset TauCeti
universe u

/-! ### 1. Double-Weighted Source-Sink Pair Problem on General Digraphs -/

section GeneralDigraphWSSP

variable {V : Type*} (Q : V → V → Type*)

/-- Reorienting selected arrows preserves the underlying undirected simple graph. -/
theorem underlyingSimpleGraph_reorientedHom_eq (σ : ∀ ⦃u v : V⦄, Q u v → Bool) :
    underlyingSimpleGraph (ReorientedHom Q σ) = underlyingSimpleGraph Q := by
  ext u v
  simp only [underlyingSimpleGraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨⟨e, _⟩ | ⟨e, _⟩⟩ | ⟨⟨e, _⟩ | ⟨e, _⟩⟩
    exacts [.inl ⟨e⟩, .inr ⟨e⟩, .inr ⟨e⟩, .inl ⟨e⟩]
  · rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · by_cases hσ : σ e = true
      exacts [.inr ⟨.inr ⟨e, hσ⟩⟩, .inl ⟨.inl ⟨e, hσ⟩⟩]
    · by_cases hσ : σ e = true
      exacts [.inl ⟨.inr ⟨e, hσ⟩⟩, .inr ⟨.inl ⟨e, hσ⟩⟩]

/-- Reorienting selected arrows preserves weak connectivity. -/
theorem isWeaklyConnected_reorientedHom_iff (σ : ∀ ⦃u v : V⦄, Q u v → Bool) :
    IsWeaklyConnected (ReorientedHom Q σ) ↔ IsWeaklyConnected Q := by
  rw [isWeaklyConnected_def, isWeaklyConnected_def, underlyingSimpleGraph_reorientedHom_eq]

/-- Computable decidability of `IsSourceNode` on finite arrow families. -/
instance instDecidablePredIsSourceNode [Fintype V] [∀ u v, Fintype (Q u v)] :
    DecidablePred (IsSourceNode Q) :=
  fun v ↦ decidable_of_iff (∀ u : V, Fintype.card (Q u v) = 0)
    (by simp_rw [isSourceNode_def, Fintype.card_eq_zero_iff])

/-- Computable decidability of `IsSinkNode` on finite arrow families. -/
instance instDecidablePredIsSinkNode [Fintype V] [∀ u v, Fintype (Q u v)] :
    DecidablePred (IsSinkNode Q) :=
  fun v ↦ decidable_of_iff (∀ w : V, Fintype.card (Q v w) = 0)
    (by simp_rw [isSinkNode_def, Fintype.card_eq_zero_iff])

section FiniteDigraph

variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Finite set of source nodes $\{v \in V \mid \varrho_D(v) = 0\}$ of `Q`. -/
@[expose] def sourceNodes : Finset V := univ.filter (IsSourceNode Q)

/-- Definitional expansion of `sourceNodes`. -/
theorem sourceNodes_def : sourceNodes Q = univ.filter (IsSourceNode Q) := rfl

/-- Membership characterization for `sourceNodes`. -/
@[simp, grind =] theorem mem_sourceNodes_iff {v : V} :
    v ∈ sourceNodes Q ↔ IsSourceNode Q v := by
  simp [sourceNodes]

/-- `sourceNodes Q` is a source set of `Q`. -/
theorem isSourceSet_sourceNodes : IsSourceSet Q (sourceNodes Q) :=
  fun _ hv ↦ (mem_sourceNodes_iff Q).mp hv

/-- A subset $Y \subseteq V$ is a source set of `Q` iff $Y \subseteq \mathrm{sourceNodes}(Q)$. -/
theorem isSourceSet_iff_subset_sourceNodes {Y : Finset V} :
    IsSourceSet Q Y ↔ Y ⊆ sourceNodes Q :=
  ⟨fun h _ hv ↦ (mem_sourceNodes_iff Q).mpr (h _ hv),
   fun h _ hv ↦ (mem_sourceNodes_iff Q).mp (h hv)⟩

/-- Finite set of sink nodes $\{v \in V \mid \delta_D(v) = 0\}$ of `Q`. -/
@[expose] def sinkNodes : Finset V := univ.filter (IsSinkNode Q)

/-- Definitional expansion of `sinkNodes`. -/
theorem sinkNodes_def : sinkNodes Q = univ.filter (IsSinkNode Q) := rfl

/-- Membership characterization for `sinkNodes`. -/
@[simp, grind =] theorem mem_sinkNodes_iff {v : V} :
    v ∈ sinkNodes Q ↔ IsSinkNode Q v := by
  simp [sinkNodes]

/-- `sinkNodes Q` is a sink set of `Q`. -/
theorem isSinkSet_sinkNodes : IsSinkSet Q (sinkNodes Q) :=
  fun _ hv ↦ (mem_sinkNodes_iff Q).mp hv

/-- A subset $Y \subseteq V$ is a sink set of `Q` iff $Y \subseteq \mathrm{sinkNodes}(Q)$. -/
theorem isSinkSet_iff_subset_sinkNodes {Y : Finset V} :
    IsSinkSet Q Y ↔ Y ⊆ sinkNodes Q :=
  ⟨fun h _ hv ↦ (mem_sinkNodes_iff Q).mpr (h _ hv),
   fun h _ hv ↦ (mem_sinkNodes_iff Q).mp (h hv)⟩

/-- Double-weighted source-sink objective of a reorientation `σ` of `Q`, summing the `w_o`-weight
of the resulting source nodes and the `w_i`-weight of the resulting sink nodes. -/
@[expose] def doubleWeightedReorientObj {R : Type*} [AddCommMonoid R] (w_o w_i : V → R)
    (σ : ∀ ⦃u v : V⦄, Q u v → Bool) : R :=
  setWeight w_o (sourceNodes (ReorientedHom Q σ)) +
    setWeight w_i (sinkNodes (ReorientedHom Q σ))

/-- Definitional expansion of `doubleWeightedReorientObj`. -/
theorem doubleWeightedReorientObj_def {R : Type*} [AddCommMonoid R] (w_o w_i : V → R)
    (σ : ∀ ⦃u v : V⦄, Q u v → Bool) :
    doubleWeightedReorientObj Q w_o w_i σ =
      setWeight w_o (sourceNodes (ReorientedHom Q σ)) +
        setWeight w_i (sinkNodes (ReorientedHom Q σ)) := rfl

end FiniteDigraph

/-- Computable decidability of `IsDicut` on finite arrow families. -/
instance instDecidablePredIsDicut [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] : DecidablePred (IsDicut Q) := fun C ↦ by
  let _ : ∀ u, Fintype (Σ v : V, Q u v) := fun _ ↦ inferInstance
  let _ : Fintype (Arc Q) := inferInstanceAs (Fintype (Σ u : V, Σ v : V, Q u v))
  let _ : ∀ u, DecidableEq (Σ v : V, Q u v) := fun _ ↦ inferInstance
  let _ : DecidableEq (Arc Q) := inferInstanceAs (DecidableEq (Σ u : V, Σ v : V, Q u v))
  exact decidable_of_iff (∃ Z : Finset V, inDegreeSet Q Z = 0 ∧ C = arcsLeaving Q Z)
    (isDicut_iff Q).symm

/-- Computable decidability of `IsDisjointDicutUnion` on finite arrow families. -/
instance instDecidablePredIsDisjointDicutUnion [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] :
    DecidablePred (IsDisjointDicutUnion Q) := fun F ↦ by
  let _ : ∀ u, Fintype (Σ v : V, Q u v) := fun _ ↦ inferInstance
  let _ : Fintype (Arc Q) := inferInstanceAs (Fintype (Σ u : V, Σ v : V, Q u v))
  let _ : ∀ u, DecidableEq (Σ v : V, Q u v) := fun _ ↦ inferInstance
  let _ : DecidableEq (Arc Q) := inferInstanceAs (DecidableEq (Σ u : V, Σ v : V, Q u v))
  exact decidable_of_iff
    (∃ Cs : Finset (Finset (Arc Q)), (∀ C ∈ Cs, IsDicut Q C) ∧
      (∀ C₁ : Finset (Arc Q), C₁ ∈ Cs → ∀ C₂ : Finset (Arc Q), C₂ ∈ Cs → C₁ ≠ C₂ →
        Disjoint C₁ C₂) ∧ Cs.biUnion id = F)
    (by
      rw [isDisjointDicutUnion_def]
      exact exists_congr fun Cs ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
        ⟨fun h ⦃C₁⦄ h₁ ⦃C₂⦄ h₂ hne ↦ h C₁ (mem_coe.mp h₁) C₂ (mem_coe.mp h₂) hne,
         fun h C₁ h₁ C₂ h₂ hne ↦ @h C₁ (mem_coe.mpr h₁) C₂ (mem_coe.mpr h₂) hne⟩)

/-- Computable decidability of `IsDicutEquivReorientation` on finite arrow families. -/
instance instDecidablePredIsDicutEquivReorientation [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] :
    DecidablePred (IsDicutEquivReorientation Q) := fun σ ↦ by
  let _ : ∀ u, Fintype (Σ v : V, Q u v) := fun _ ↦ inferInstance
  let _ : Fintype (Arc Q) := inferInstanceAs (Fintype (Σ u : V, Σ v : V, Q u v))
  exact decidable_of_iff (IsDisjointDicutUnion Q (univ.filter fun a : Arc Q ↦ σ a.2.2))
    (Eq.to_iff (isDicutEquivReorientation_def Q σ).symm)

/-- Computable decidability of `IsSoSiPair` on finite arrow families. -/
instance instDecidableRelIsSoSiPair [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] :
    DecidableRel (IsSoSiPair Q) := fun Y_o Y_i ↦ by
  let _ : ∀ u, Fintype (Σ v : V, Q u v) := fun _ ↦ inferInstance
  let _ : Fintype (Arc Q) := inferInstanceAs (Fintype (Σ u : V, Σ v : V, Q u v))
  let _ : ∀ u, DecidableEq (Σ v : V, Q u v) := fun _ ↦ inferInstance
  let _ : DecidableEq (Arc Q) := inferInstanceAs (DecidableEq (Σ u : V, Σ v : V, Q u v))
  let e : (∀ ⦃u v : V⦄, Q u v → Bool) ≃ (Arc Q → Bool) :=
    { toFun := fun σ a ↦ σ a.2.2
      invFun := fun f _ _ a ↦ f ⟨_, _, a⟩
      left_inv := by intro _; rfl
      right_inv := by intro _; funext ⟨_, _, _⟩; rfl }
  let _ : Fintype (∀ ⦃u v : V⦄, Q u v → Bool) := Fintype.ofEquiv (Arc Q → Bool) e.symm
  exact decidable_of_iff
    (Disjoint Y_o Y_i ∧ ∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool,
      IsDicutEquivReorientation Q σ ∧
      Y_o ⊆ sourceNodes (ReorientedHom Q σ) ∧ Y_i ⊆ sinkNodes (ReorientedHom Q σ))
    (by
      rw [isSoSiPair_def]
      exact and_congr_right fun _ ↦ exists_congr fun σ ↦ and_congr_right fun _ ↦
        and_congr (isSourceSet_iff_subset_sourceNodes _).symm
          (isSinkSet_iff_subset_sinkNodes _).symm)

/-- In a weakly connected digraph on at least two vertices, no node is both a source and a sink,
so `sourceNodes Q` and `sinkNodes Q` are disjoint. -/
theorem disjoint_sourceNodes_sinkNodes {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) :
    Disjoint (sourceNodes Q) (sinkNodes Q) := by
  refine Finset.disjoint_left.mpr fun v hsrc hsink ↦ ?_
  have hsrc' := (mem_sourceNodes_iff Q).mp hsrc
  have hsink' := (mem_sinkNodes_iff Q).mp hsink
  rcases exists_incident_arc_of_isWeaklyConnected hconn hcard v with ⟨u, ⟨e⟩⟩ | ⟨u, ⟨e⟩⟩
  exacts [(hsink' u).false e, (hsrc' u).false e]

/-- For any dicut-equivalent reorientation `σ` of a weakly connected digraph `Q` on at least two
vertices, the source and sink node sets of `ReorientedHom Q σ` form a source-sink pair of `Q`. -/
theorem isSoSiPair_sourceNodes_sinkNodes_reorientedHom {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {σ : ∀ ⦃u v : V⦄, Q u v → Bool} (hσ : IsDicutEquivReorientation Q σ) :
    IsSoSiPair Q (sourceNodes (ReorientedHom Q σ)) (sinkNodes (ReorientedHom Q σ)) :=
  ⟨disjoint_sourceNodes_sinkNodes ((isWeaklyConnected_reorientedHom_iff Q σ).mpr hconn) hcard,
    σ, hσ, isSourceSet_sourceNodes _, isSinkSet_sinkNodes _⟩

private theorem isGreatest_iff_of_mutual_le {R : Type*} [PartialOrder R] {S T : Set R}
    (hST : ∀ x ∈ S, ∃ y ∈ T, x ≤ y) (hTS : ∀ y ∈ T, ∃ x ∈ S, y ≤ x) (v : R) :
    IsGreatest S v ↔ IsGreatest T v := by
  refine ⟨fun ⟨hv, hub⟩ ↦ ?_, fun ⟨hv, hub⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hvy⟩ := hST v hv
    obtain ⟨x, hx, hyx⟩ := hTS y hy
    have hveq : v = y := le_antisymm hvy (hyx.trans (hub hx))
    exact ⟨hveq ▸ hy, fun z hz ↦ let ⟨w, hw, hzw⟩ := hTS z hz; hzw.trans (hub hw)⟩
  · obtain ⟨x, hx, hvx⟩ := hTS v hv
    obtain ⟨y, hy, hxy⟩ := hST x hx
    have hveq : v = x := le_antisymm hvx (hxy.trans (hub hy))
    exact ⟨hveq ▸ hx, fun z hz ↦ let ⟨w, hw, hzw⟩ := hST z hz; hzw.trans (hub hw)⟩

/-- On any weakly connected finite digraph `Q` with at least two vertices and non-negative node
weightings `w_o` and `w_i`, maximizing `doubleWeightedReorientObj Q w_o w_i σ` over
dicut-equivalent reorientations `σ` is equivalent to maximizing
`setWeight w_o Y_o + setWeight w_i Y_i` over source-sink pairs `(Y_o, Y_i)` of `Q`. -/
theorem isGreatest_doubleWeightedReorientObj_iff_soSi {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {w_o w_i : V → R} (hwo : ∀ u : V, 0 ≤ w_o u) (hwi : ∀ u : V, 0 ≤ w_i u) (v : R) :
    IsGreatest {x : R | ∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool, IsDicutEquivReorientation Q σ ∧
        doubleWeightedReorientObj Q w_o w_i σ = x} v ↔
      IsGreatest {x : R | ∃ Y_o Y_i : Finset V,
        IsSoSiPair Q Y_o Y_i ∧ setWeight w_o Y_o + setWeight w_i Y_i = x} v := by
  apply isGreatest_iff_of_mutual_le
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨doubleWeightedReorientObj Q w_o w_i σ,
      ⟨sourceNodes (ReorientedHom Q σ), sinkNodes (ReorientedHom Q σ),
        isSoSiPair_sourceNodes_sinkNodes_reorientedHom hconn hcard hσ, rfl⟩, le_rfl⟩
  · rintro _ ⟨Y_o, Y_i, hY, rfl⟩
    obtain ⟨_, σ, hσ, hsrc, hsink⟩ := hY
    refine ⟨doubleWeightedReorientObj Q w_o w_i σ, ⟨σ, hσ, rfl⟩, add_le_add ?_ ?_⟩
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        ((isSourceSet_iff_subset_sourceNodes _).mp hsrc) (fun u _ _ ↦ hwo u)
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        ((isSinkSet_iff_subset_sinkNodes _).mp hsink) (fun u _ _ ↦ hwi u)

end GeneralDigraphWSSP

namespace PlaneBipartiteGraph

/-! ### 2. Shared Dart-Projection Bijections and Primal Matching Digraph $\overrightarrow{G}_M$ -/

/-- `isPrimalArc` uniquely determines the edge subset `M`. -/
theorem isPrimalArc_injective (G : PlaneBipartiteGraph.{u}) :
    Function.Injective G.isPrimalArc := fun M₁ M₂ h ↦ by
  ext e; obtain ⟨d, rfl⟩ := G.map.edgeOf_surjective e
  have hd := congrFun h d
  rw [G.isPrimalArc_eq_beq, G.isPrimalArc_eq_beq] at hd
  by_cases h1 : G.map.edgeOf d ∈ M₁ <;> by_cases h2 : G.map.edgeOf d ∈ M₂ <;>
    cases hp : G.part (G.map.vertexOf (G.map.edgeRev d)) <;> simp_all

/-- Comparing `isPrimalArc` between two edge sets `M` and `M'` via `symmDiff M M'`. -/
theorem isPrimalArc_symmDiff_eq (G : PlaneBipartiteGraph.{u}) (M M' : Finset G.map.Edge)
    (d : G.map.D) :
    G.isPrimalArc M' d = bne (G.isPrimalArc M d) (decide (G.map.edgeOf d ∈ symmDiff M M')) := by
  rw [G.isPrimalArc_eq_beq, G.isPrimalArc_eq_beq]
  by_cases hm : G.map.edgeOf d ∈ M <;> by_cases hm' : G.map.edgeOf d ∈ M' <;>
    cases G.part (G.map.vertexOf (G.map.edgeRev d)) <;> simp [Finset.mem_symmDiff, hm, hm']

private def primalDartRep (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) (d : G.map.D) :
    {x : G.map.D // G.isPrimalArc M x = true} :=
  if hp : G.isPrimalArc M d = true then ⟨d, hp⟩
  else ⟨G.map.edgeRev d, by
    rw [G.isPrimalArc_edgeRev]
    cases hp' : G.isPrimalArc M d with
    | false => rfl
    | true => exact absurd hp' hp⟩

private theorem primalDartRep_edgeRev (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (d : G.map.D) : primalDartRep G M (G.map.edgeRev d) = primalDartRep G M d := by
  apply Subtype.ext
  dsimp only [primalDartRep]
  split_ifs with h1 h2 h2
  · have hpr : G.isPrimalArc M (G.map.edgeRev d) = false := by
      rw [G.isPrimalArc_edgeRev, h2]; rfl
    exact absurd (hpr.symm.trans h1) Bool.false_ne_true
  · rfl
  · exact G.map.edgeRev_apply_apply d
  · have hpr : G.isPrimalArc M (G.map.edgeRev d) = true := by
      rw [G.isPrimalArc_edgeRev]
      cases hp' : G.isPrimalArc M d with
      | false => rfl
      | true => exact absurd hp' h2
    exact absurd hpr h1

/-- Computable bijection between primal-oriented darts of $\overrightarrow{G}_M$ and unoriented
edges of `G`. -/
def primalDartEquivEdge (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    {d : G.map.D // G.isPrimalArc M d = true} ≃ G.map.Edge where
  toFun x := G.map.edgeOf x.1
  invFun := Quotient.lift (primalDartRep G M) (by
    intro a b hab
    exact ((G.map.involutive_edgeRev.sameCycle_iff a b).mp hab).elim
      (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ primalDartRep_edgeRev G M b))
  left_inv := by
    intro x
    apply Subtype.ext
    change (primalDartRep G M x.1).1 = x.1
    dsimp only [primalDartRep]
    split_ifs with h
    · rfl
    · exact absurd x.2 h
  right_inv := by
    intro q
    refine Quotient.inductionOn q fun d ↦ ?_
    change G.map.edgeOf (primalDartRep G M d).1 = G.map.edgeOf d
    dsimp only [primalDartRep]
    split_ifs
    · rfl
    · exact G.map.edgeOf_edgeRev d

private abbrev dartArrowHom (G : PlaneBipartiteGraph.{u}) {α : Type u} (proj : G.map.D → α)
    (M : Finset G.map.Edge) (x y : α) : Type u :=
  {d : G.map.D // G.isPrimalArc M d = true ∧ proj d = x ∧ proj (G.map.edgeRev d) = y}

private def arcDartArrowHomEquivPrimalDart (G : PlaneBipartiteGraph.{u}) {α : Type u}
    (proj : G.map.D → α) (M : Finset G.map.Edge) :
    Arc (dartArrowHom G proj M) ≃ {d : G.map.D // G.isPrimalArc M d = true} where
  toFun a := ⟨a.2.2.1, a.2.2.2.1⟩
  invFun d := ⟨proj d.1, proj (G.map.edgeRev d.1), ⟨d.1, d.2, rfl, rfl⟩⟩
  left_inv := by rintro ⟨_, _, ⟨_, _, rfl, rfl⟩⟩; rfl
  right_inv := by rintro ⟨_, _⟩; rfl

private def reorientedDartArrowHomEquiv (G : PlaneBipartiteGraph.{u}) {α : Type u}
    (proj : G.map.D → α) (M M' : Finset G.map.Edge) (x y : α) :
    ReorientedHom (dartArrowHom G proj M)
      (fun _ _ a ↦ decide (G.map.edgeOf a.1 ∈ symmDiff M M')) x y ≃
      dartArrowHom G proj M' x y where
  toFun s := match s with
    | .inl ⟨a, hnot⟩ =>
      ⟨a.1, by
        rw [G.isPrimalArc_symmDiff_eq M M' a.1, a.2.1]
        have hf : decide (G.map.edgeOf a.1 ∈ symmDiff M M') = false :=
          Bool.eq_false_iff.mpr hnot
        rw [hf]; rfl, a.2.2.1, a.2.2.2⟩
    | .inr ⟨b, hflip⟩ =>
      ⟨G.map.edgeRev b.1, by
        have hflip' : decide (G.map.edgeOf b.1 ∈ symmDiff M M') = true := hflip
        rw [G.isPrimalArc_symmDiff_eq M M' (G.map.edgeRev b.1), G.isPrimalArc_edgeRev, b.2.1,
          G.map.edgeOf_edgeRev, hflip']
        rfl, b.2.2.2, by rw [G.map.edgeRev_apply_apply]; exact b.2.2.1⟩
  invFun c :=
    if hp : G.isPrimalArc M c.1 = true then
      .inl ⟨⟨c.1, hp, c.2.2.1, c.2.2.2⟩, by
        intro hsd
        have hsd' : decide (G.map.edgeOf c.1 ∈ symmDiff M M') = true := hsd
        have hc := c.2.1
        rw [G.isPrimalArc_symmDiff_eq M M' c.1, hp, hsd'] at hc
        exact Bool.false_ne_true hc⟩
    else
      .inr ⟨⟨G.map.edgeRev c.1, by
          rw [G.isPrimalArc_edgeRev]
          cases hp' : G.isPrimalArc M c.1 with
          | false => rfl
          | true => exact absurd hp' hp,
        c.2.2.2, by rw [G.map.edgeRev_apply_apply]; exact c.2.2.1⟩, by
        change decide (G.map.edgeOf (G.map.edgeRev c.1) ∈ symmDiff M M') = true
        have hc := c.2.1
        have hpf : G.isPrimalArc M c.1 = false := Bool.eq_false_iff.mpr hp
        rw [G.isPrimalArc_symmDiff_eq M M' c.1, hpf] at hc
        rw [G.map.edgeOf_edgeRev]
        cases hsd : decide (G.map.edgeOf c.1 ∈ symmDiff M M') with
        | false => rw [hsd] at hc; exact (Bool.false_ne_true hc).elim
        | true => rfl⟩
  left_inv := by
    intro s
    rcases s with ⟨a, hnot⟩ | ⟨b, hflip⟩
    · dsimp only
      split_ifs with h
      · rfl
      · exact absurd a.2.1 h
    · dsimp only
      have hpf : ¬ G.isPrimalArc M (G.map.edgeRev b.1) = true := by
        rw [G.isPrimalArc_edgeRev, b.2.1]; decide
      split_ifs
      congr 1; apply Subtype.ext; apply Subtype.ext; exact G.map.edgeRev_apply_apply b.1
  right_inv := by
    intro c
    apply Subtype.ext
    dsimp only
    split_ifs
    · rfl
    · exact G.map.edgeRev_apply_apply c.1

/-- Directed arrow family of the primal matching orientation $\overrightarrow{G}_M$ on
`G.map.Vertex`, whose arrows from `u` to `v` are the darts `d` with `G.isPrimalArc M d = true`,
`G.map.vertexOf d = u`, and `G.map.vertexOf (G.map.edgeRev d) = v`. -/
@[expose] def primalHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (u v : G.map.Vertex) : Type u :=
  {d : G.map.D // G.isPrimalArc M d = true ∧ G.map.vertexOf d = u ∧
    G.map.vertexOf (G.map.edgeRev d) = v}

/-- Definitional expansion of `primalHom`. -/
theorem primalHom_def (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (u v : G.map.Vertex) :
    G.primalHom M u v = {d : G.map.D // G.isPrimalArc M d = true ∧ G.map.vertexOf d = u ∧
      G.map.vertexOf (G.map.edgeRev d) = v} := rfl

/-- Computable finiteness of `G.primalHom M u v`. -/
instance instFintypePrimalHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (u v : G.map.Vertex) : Fintype (G.primalHom M u v) :=
  inferInstanceAs (Fintype {d : G.map.D // G.isPrimalArc M d = true ∧ G.map.vertexOf d = u ∧
    G.map.vertexOf (G.map.edgeRev d) = v})

/-- Computable decidable equality on `G.primalHom M u v`. -/
instance instDecidableEqPrimalHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (u v : G.map.Vertex) : DecidableEq (G.primalHom M u v) :=
  inferInstanceAs (DecidableEq {d : G.map.D // G.isPrimalArc M d = true ∧ G.map.vertexOf d = u ∧
    G.map.vertexOf (G.map.edgeRev d) = v})

/-- The primal digraph `G.primalHom M` is loopless. -/
theorem isLoopless_primalHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    IsLoopless (G.primalHom M) :=
  fun _ ↦ ⟨fun a ↦ G.vertexOf_edgeRev_ne a.1 (a.2.2.2.trans a.2.2.1.symm)⟩

/-- Explicit bijection between bundled arcs of `G.primalHom M` and unoriented edges of `G`. -/
def arcPrimalHomEquivEdge (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    Arc (G.primalHom M) ≃ G.map.Edge :=
  (arcDartArrowHomEquivPrimalDart G G.map.vertexOf M).trans (G.primalDartEquivEdge M)

/-- `arcPrimalHomEquivEdge` sends each primal arc to `G.map.edgeOf` of its underlying dart. -/
@[simp, grind =] theorem arcPrimalHomEquivEdge_apply (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (a : Arc (G.primalHom M)) :
    G.arcPrimalHomEquivEdge M a = G.map.edgeOf a.2.2.1 := by rfl

/-- The number of arcs of `G.primalHom M` equals `G.map.edgeCount`. -/
theorem card_arc_primalHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    Fintype.card (Arc (G.primalHom M)) = G.map.edgeCount :=
  (Fintype.card_congr (G.arcPrimalHomEquivEdge M)).trans G.map.edgeCount_def.symm

/-- Boolean reorientation selector on `G.primalHom M` reversing edges in `symmDiff M M'`. -/
@[expose] def primalFlipOfMatching (G : PlaneBipartiteGraph.{u}) (M M' : Finset G.map.Edge) :
    ∀ ⦃u v : G.map.Vertex⦄, G.primalHom M u v → Bool :=
  fun _ _ a ↦ decide (G.map.edgeOf a.1 ∈ symmDiff M M')

/-- Definitional expansion of `primalFlipOfMatching`. -/
theorem primalFlipOfMatching_def (G : PlaneBipartiteGraph.{u}) (M M' : Finset G.map.Edge) :
    G.primalFlipOfMatching M M' = fun _ _ a ↦ decide (G.map.edgeOf a.1 ∈ symmDiff M M') := rfl

/-- Evaluation of `primalFlipOfMatching` on a primal arc. -/
@[simp, grind =] theorem primalFlipOfMatching_apply (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) {u v : G.map.Vertex} (a : G.primalHom M u v) :
    G.primalFlipOfMatching M M' a = decide (G.map.edgeOf a.1 ∈ symmDiff M M') := rfl

/-- Reorienting `G.primalHom M` along `symmDiff M M'` yields an arrow family canonically
equivalent to `G.primalHom M'`. -/
def reorientedPrimalHomEquiv (G : PlaneBipartiteGraph.{u}) (M M' : Finset G.map.Edge)
    (u v : G.map.Vertex) :
    ReorientedHom (G.primalHom M) (G.primalFlipOfMatching M M') u v ≃ G.primalHom M' u v :=
  reorientedDartArrowHomEquiv G G.map.vertexOf M M' u v

private theorem inDegreeNode_congr {W : Type*} [Fintype W] {Q₁ Q₂ : W → W → Type*}
    [∀ u v, Fintype (Q₁ u v)] [∀ u v, Fintype (Q₂ u v)] (e : ∀ u v, Q₁ u v ≃ Q₂ u v) (v : W) :
    inDegreeNode Q₁ v = inDegreeNode Q₂ v := by
  change inWeightNode (1 : Assignment Q₁ ℕ) v = inWeightNode (1 : Assignment Q₂ ℕ) v
  simp only [inWeightNode_def, Pi.one_apply, sum_const, card_univ, smul_eq_mul, mul_one]
  exact sum_congr rfl fun u _ ↦ Fintype.card_congr (e u v)

/-- Out-degree of vertex `v` in `G.primalHom M` equals the number of primal darts leaving `v`. -/
theorem outDegreeNode_primalHom_eq (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (v : G.map.Vertex) :
    outDegreeNode (G.primalHom M) v =
      (univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card := by
  change outWeightNode (1 : Assignment (G.primalHom M) ℕ) v = _
  simp only [outWeightNode_def, Pi.one_apply, sum_const, card_univ, smul_eq_mul, mul_one,
    ← Fintype.card_sigma]
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun s ↦ ⟨s.2.1, s.2.2.2.1, s.2.2.1⟩
      invFun := fun d ↦ ⟨G.map.vertexOf (G.map.edgeRev d.1), ⟨d.1, d.2.2, d.2.1, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, _, rfl⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- In-degree of vertex `v` in `G.primalHom M` equals the number of non-primal darts leaving `v`. -/
theorem inDegreeNode_primalHom_eq (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (v : G.map.Vertex) :
    inDegreeNode (G.primalHom M) v =
      (univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = false).card := by
  change inWeightNode (1 : Assignment (G.primalHom M) ℕ) v = _
  simp only [inWeightNode_def, Pi.one_apply, sum_const, card_univ, smul_eq_mul, mul_one,
    ← Fintype.card_sigma]
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun s ↦ ⟨G.map.edgeRev s.2.1, s.2.2.2.2, by
        rw [G.isPrimalArc_edgeRev, s.2.2.1]; rfl⟩
      invFun := fun d ↦ ⟨G.map.vertexOf (G.map.edgeRev d.1),
        ⟨G.map.edgeRev d.1, by rw [G.isPrimalArc_edgeRev, d.2.2]; rfl, rfl, by
          rw [G.map.edgeRev_apply_apply]; exact d.2.1⟩⟩
      left_inv := fun ⟨_, ⟨d, _, rfl, _⟩⟩ ↦ by
        ext <;> simp [G.map.edgeRev_apply_apply]
      right_inv := fun ⟨d, _, _⟩ ↦ Subtype.ext (G.map.edgeRev_apply_apply d) }

/-- Sum of in-degree and out-degree at vertex `v` in `G.primalHom M` equals `G.map.vertexDegree v`.
-/
theorem inDegreeNode_add_outDegreeNode_primalHom (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (v : G.map.Vertex) :
    inDegreeNode (G.primalHom M) v + outDegreeNode (G.primalHom M) v = G.map.vertexDegree v := by
  rw [G.inDegreeNode_primalHom_eq, G.outDegreeNode_primalHom_eq, add_comm, G.map.vertexDegree_def]
  let Sv := univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v
  have hsplit := card_filter_add_card_filter_not (s := Sv) (fun d ↦ G.isPrimalArc M d = true)
  have h1 : Sv.filter (fun d ↦ G.isPrimalArc M d = true) =
      univ.filter (fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true) := by
    ext d; simp only [Sv, mem_filter, mem_univ, true_and]
  have h2 : Sv.filter (fun d ↦ ¬ G.isPrimalArc M d = true) =
      univ.filter (fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = false) := by
    ext d; simp only [Sv, mem_filter, mem_univ, true_and, Bool.not_eq_true]
  rwa [h1, h2] at hsplit

/-- Explicit vertex in-degree formula for $\overrightarrow{G}_M$ when `M` is a perfect matching:
`1` at `S` (`part v = true`) and `vertexDegree v - 1` at `T` (`part v = false`). -/
theorem IsPerfectMatching.inDegreeNode_primalHom_eq {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (v : G.map.Vertex) :
    inDegreeNode (G.primalHom M) v =
      if G.part v = true then 1 else G.map.vertexDegree v - 1 := by
  have hsum := G.inDegreeNode_add_outDegreeNode_primalHom M v
  rw [G.outDegreeNode_primalHom_eq, hM.card_isPrimalArc_eq v] at hsum
  have hpos := G.map.vertexDegree_pos v
  cases hp : G.part v <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hsum ⊢ <;> omega

/-- For any two perfect matchings `M` and `M'` of `G`, the primal orientations
$\overrightarrow{G}_M$ and $\overrightarrow{G}_{M'}$ are di-circuit equivalent. -/
theorem isDiCircuitEquiv_of_isPerfectMatching {G : PlaneBipartiteGraph.{u}}
    {M M' : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (hM' : G.IsPerfectMatching M') :
    IsDiCircuitEquivReorientation (G.primalHom M) (G.primalFlipOfMatching M M') := by
  rw [isDiCircuitEquivReorientation_iff_inDegreeNode_eq]
  intro v
  rw [inDegreeNode_congr (G.reorientedPrimalHomEquiv M M') v,
    hM'.inDegreeNode_primalHom_eq v, hM.inDegreeNode_primalHom_eq v]

/-- Converse primal characterization: if `M` is a perfect matching of `G`, every
di-circuit-equivalent reorientation `σ` of `G.primalHom M` arises from a unique perfect matching
`M'` via `G.primalFlipOfMatching M M'`. -/
theorem exists_isPerfectMatching_of_isDiCircuitEquiv {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    {σ : ∀ ⦃u v : G.map.Vertex⦄, G.primalHom M u v → Bool}
    (hσ : IsDiCircuitEquivReorientation (G.primalHom M) σ) :
    ∃! M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧ G.primalFlipOfMatching M M' = σ := by
  let S : Finset G.map.Edge :=
    (univ.filter fun a : Arc (G.primalHom M) ↦ σ a.2.2).image (G.arcPrimalHomEquivEdge M)
  let M' : Finset G.map.Edge := symmDiff M S
  have hflip : G.primalFlipOfMatching M M' = σ := by
    funext u v e
    rw [G.primalFlipOfMatching_apply, symmDiff_symmDiff_cancel_left]
    have hmem : G.map.edgeOf e.1 ∈ S ↔ σ e = true := by
      simp only [S, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨a, ha, heq⟩ ↦ ?_, fun he ↦ ⟨⟨u, v, e⟩, he, rfl⟩⟩
      have hae : a = ⟨u, v, e⟩ := (G.arcPrimalHomEquivEdge M).injective
        ((G.arcPrimalHomEquivEdge_apply M a).trans heq)
      subst hae; exact ha
    by_cases h : σ e = true <;> simp [hmem, h]
  have hindeg := (isDiCircuitEquivReorientation_iff_inDegreeNode_eq σ).mp hσ
  rw [← hflip] at hindeg
  have hdeg_out : ∀ v : G.map.Vertex,
      (univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M' d = true).card =
        (univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card := by
    intro v
    rw [← G.outDegreeNode_primalHom_eq M' v, ← G.outDegreeNode_primalHom_eq M v]
    have hs1 := G.inDegreeNode_add_outDegreeNode_primalHom M' v
    have hs2 := G.inDegreeNode_add_outDegreeNode_primalHom M v
    have hin : inDegreeNode (G.primalHom M') v = inDegreeNode (G.primalHom M) v :=
      (inDegreeNode_congr (G.reorientedPrimalHomEquiv M M') v).symm.trans (hindeg v)
    omega
  obtain ⟨M'', hM'', harc⟩ :=
    (hM.exists_isPerfectMatching_isPrimalArc_eq_iff (G.isPrimalArc_edgeRev M')).mpr hdeg_out
  have hM''_eq : M'' = M' := G.isPrimalArc_injective harc
  refine ⟨M', ⟨hM''_eq ▸ hM'', hflip⟩, fun N ⟨_, hN⟩ ↦ ?_⟩
  apply G.isPrimalArc_injective
  ext d
  rcases hp : G.isPrimalArc M d with _ | _
  · have hpr : G.isPrimalArc M (G.map.edgeRev d) = true := by
      rw [G.isPrimalArc_edgeRev, hp]; rfl
    let a : G.primalHom M _ _ := ⟨G.map.edgeRev d, hpr, rfl, rfl⟩
    have ha := congrFun (congrFun (congrFun (hN.trans hflip.symm) _) _) a
    simp only [primalFlipOfMatching_apply] at ha
    have hed : G.map.edgeOf a.1 = G.map.edgeOf d := G.map.edgeOf_edgeRev d
    rw [hed] at ha
    rw [G.isPrimalArc_symmDiff_eq M N d, G.isPrimalArc_symmDiff_eq M M' d, ha]
  · let a : G.primalHom M _ _ := ⟨d, hp, rfl, rfl⟩
    have ha := congrFun (congrFun (congrFun (hN.trans hflip.symm) _) _) a
    simp only [primalFlipOfMatching_apply] at ha
    rw [G.isPrimalArc_symmDiff_eq M N d, G.isPrimalArc_symmDiff_eq M M' d, ha]

/-! ### 3. Left-to-Right Planar Dual Digraph $D_M$ and Standing Digraph Properties -/

/-- Left-to-right planar dual arrow family $D_M$ of $\overrightarrow{G}_M$ on `G.map.Face`, where
each dual arc is oriented from the left face `G.map.faceOf d` to the right face
`G.map.faceOf (G.map.edgeRev d)` of a primal arc `d` (`G.isPrimalArc M d = true`). -/
@[expose] def dualHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (F₁ F₂ : G.map.Face) : Type u :=
  {d : G.map.D // G.isPrimalArc M d = true ∧ G.map.faceOf d = F₁ ∧
    G.map.faceOf (G.map.edgeRev d) = F₂}

/-- Definitional expansion of `dualHom`. -/
theorem dualHom_def (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (F₁ F₂ : G.map.Face) :
    G.dualHom M F₁ F₂ = {d : G.map.D // G.isPrimalArc M d = true ∧ G.map.faceOf d = F₁ ∧
      G.map.faceOf (G.map.edgeRev d) = F₂} := rfl

/-- Computable finiteness of `G.dualHom M F₁ F₂`. -/
instance instFintypeDualHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (F₁ F₂ : G.map.Face) : Fintype (G.dualHom M F₁ F₂) :=
  inferInstanceAs (Fintype {d : G.map.D // G.isPrimalArc M d = true ∧ G.map.faceOf d = F₁ ∧
    G.map.faceOf (G.map.edgeRev d) = F₂})

/-- Computable decidable equality on `G.dualHom M F₁ F₂`. -/
instance instDecidableEqDualHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (F₁ F₂ : G.map.Face) : DecidableEq (G.dualHom M F₁ F₂) :=
  inferInstanceAs (DecidableEq {d : G.map.D // G.isPrimalArc M d = true ∧ G.map.faceOf d = F₁ ∧
    G.map.faceOf (G.map.edgeRev d) = F₂})

/-- Because every `PlaneBipartiteGraph` is bridgeless (`faceOf_edgeRev_ne`), its planar dual
digraph `G.dualHom M` is loopless. -/
theorem isLoopless_dualHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    IsLoopless (G.dualHom M) :=
  fun _ ↦ ⟨fun a ↦ G.faceOf_edgeRev_ne a.1 (a.2.2.2.trans a.2.2.1.symm)⟩

/-- Every `PlaneBipartiteGraph` has at least two faces. -/
theorem two_le_card_face (G : PlaneBipartiteGraph.{u}) : 2 ≤ Fintype.card G.map.Face := by
  obtain ⟨⟨d⟩, _⟩ := G.map.isConnected_iff.mp G.isConnected
  have : Nontrivial G.map.Face := ⟨⟨G.map.faceOf (G.map.edgeRev d), G.map.faceOf d,
    G.faceOf_edgeRev_ne d⟩⟩
  exact Fintype.one_lt_card

/-- The planar dual digraph `G.dualHom M` is weakly connected. -/
theorem isWeaklyConnected_dualHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    IsWeaklyConnected (G.dualHom M) := by
  obtain ⟨⟨d₀⟩, hpre⟩ := G.map.isConnected_iff.mp G.isConnected
  have hadj_edgeRev (d : G.map.D) :
      (underlyingSimpleGraph (G.dualHom M)).Reachable (G.map.faceOf d)
        (G.map.faceOf (G.map.edgeRev d)) := by
    refine SimpleGraph.Adj.reachable ⟨(G.faceOf_edgeRev_ne d).symm, ?_⟩
    cases hp : G.isPrimalArc M d
    · refine .inr ⟨⟨G.map.edgeRev d, by rw [G.isPrimalArc_edgeRev, hp]; rfl, rfl, ?_⟩⟩
      exact congrArg G.map.faceOf (G.map.edgeRev_apply_apply d)
    · exact .inl ⟨⟨d, hp, rfl, rfl⟩⟩
  let H : Subgroup (Equiv.Perm G.map.D) :=
    { carrier := {τ | ∀ d : G.map.D,
        (underlyingSimpleGraph (G.dualHom M)).Reachable (G.map.faceOf d) (G.map.faceOf (τ d))}
      one_mem' := fun _ ↦ .refl _
      mul_mem' := fun h₁ h₂ d ↦ (h₂ d).trans (h₁ _)
      inv_mem' := fun {τ} h d ↦ by
        have hd := (h (τ⁻¹ d)).symm
        rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hd }
  have hle : G.map.monodromyGroup ≤ H := by
    rw [G.map.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ d
    rcases hρ with rfl | rfl
    · have hfp : G.map.facePerm (G.map.edgeRev (G.map.rot d)) = d :=
        congrArg (fun σ : Equiv.Perm G.map.D ↦ σ d) G.map.facePerm_mul_edgeRev_mul_rot
      have hf : G.map.faceOf d = G.map.faceOf (G.map.edgeRev (G.map.rot d)) := by
        rw [← hfp, G.map.faceOf_facePerm, hfp]
      rw [hf]
      exact (hadj_edgeRev (G.map.rot d)).symm
    · exact hadj_edgeRev d
  have : Nonempty G.map.Face := ⟨G.map.faceOf d₀⟩
  refine ⟨fun F₁ F₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := G.map.faceOf_surjective F₁
  obtain ⟨x₂, rfl⟩ := G.map.faceOf_surjective F₂
  obtain ⟨g, hg⟩ := hpre.exists_smul_eq x₁ x₂
  have hg' : (g : Equiv.Perm G.map.D) x₁ = x₂ := hg
  rw [← hg']
  exact hle g.2 x₁

/-- Explicit computable bijection between bundled arcs of `G.dualHom M` and unoriented edges of
`G`. -/
def arcDualHomEquivEdge (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    Arc (G.dualHom M) ≃ G.map.Edge :=
  (arcDartArrowHomEquivPrimalDart G G.map.faceOf M).trans (G.primalDartEquivEdge M)

/-- `arcDualHomEquivEdge` maps each bundled dual arc to `G.map.edgeOf` of its underlying dart. -/
@[simp, grind =] theorem arcDualHomEquivEdge_apply (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (a : Arc (G.dualHom M)) :
    G.arcDualHomEquivEdge M a = G.map.edgeOf a.2.2.1 := by rfl

/-- The number of arcs of `G.dualHom M` equals `G.map.edgeCount`. -/
theorem card_arc_dualHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    Fintype.card (Arc (G.dualHom M)) = G.map.edgeCount :=
  (Fintype.card_congr (G.arcDualHomEquivEdge M)).trans G.map.edgeCount_def.symm

/-! ### 4. Exact Matching ↔ Dicut-Equivalence Bijection on $D_M$ -/

/-- Boolean reorientation selector on `G.dualHom M` reversing dual arcs whose underlying edge lies
in `symmDiff M M'`. -/
@[expose] def dualFlipOfMatching (G : PlaneBipartiteGraph.{u}) (M M' : Finset G.map.Edge) :
    ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool :=
  fun _ _ a ↦ decide (G.map.edgeOf a.1 ∈ symmDiff M M')

/-- Definitional expansion of `dualFlipOfMatching`. -/
theorem dualFlipOfMatching_def (G : PlaneBipartiteGraph.{u}) (M M' : Finset G.map.Edge) :
    G.dualFlipOfMatching M M' = fun _ _ a ↦ decide (G.map.edgeOf a.1 ∈ symmDiff M M') := rfl

/-- Evaluation of `dualFlipOfMatching` on a dual arc. -/
@[simp, grind =] theorem dualFlipOfMatching_apply (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) {F₁ F₂ : G.map.Face} (a : G.dualHom M F₁ F₂) :
    G.dualFlipOfMatching M M' a = decide (G.map.edgeOf a.1 ∈ symmDiff M M') := rfl

/-- Reorienting `G.dualHom M` along `G.dualFlipOfMatching M M'` yields an arrow family canonically
equivalent to `G.dualHom M'`. -/
def reorientedDualHomEquiv (G : PlaneBipartiteGraph.{u}) (M M' : Finset G.map.Edge)
    (F₁ F₂ : G.map.Face) :
    ReorientedHom (G.dualHom M) (G.dualFlipOfMatching M M') F₁ F₂ ≃ G.dualHom M' F₁ F₂ :=
  reorientedDartArrowHomEquiv G G.map.faceOf M M' F₁ F₂

/-- Edge subset obtained from `M` by reversing membership on the edges of `σ`-selected dual arcs of
`G.dualHom M`. -/
@[expose] def matchingOfDualFlip (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool) : Finset G.map.Edge :=
  symmDiff M ((univ.filter fun a : Arc (G.dualHom M) ↦ σ a.2.2).image
    fun a ↦ G.map.edgeOf a.2.2.1)

/-- Definitional expansion of `matchingOfDualFlip`. -/
theorem matchingOfDualFlip_def (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool) :
    G.matchingOfDualFlip M σ =
      symmDiff M ((univ.filter fun a : Arc (G.dualHom M) ↦ σ a.2.2).image
        fun a ↦ G.map.edgeOf a.2.2.1) := rfl

/-- Left inverse identity: `matchingOfDualFlip` recovers `M'` from `dualFlipOfMatching M M'`. -/
@[simp, grind =] theorem matchingOfDualFlip_dualFlipOfMatching (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) :
    G.matchingOfDualFlip M (G.dualFlipOfMatching M M') = M' := by
  have himg : ((univ.filter fun a : Arc (G.dualHom M) ↦ G.dualFlipOfMatching M M' a.2.2).image
      fun a ↦ G.map.edgeOf a.2.2.1) = symmDiff M M' := by
    ext e
    simp only [mem_image, mem_filter, mem_univ, true_and, dualFlipOfMatching_apply,
      decide_eq_true_eq]
    refine ⟨fun ⟨_, hsd, heq⟩ ↦ heq ▸ hsd, fun hsd ↦ ?_⟩
    let a := (G.arcDualHomEquivEdge M).symm e
    have ha : G.map.edgeOf a.2.2.1 = e :=
      (G.arcDualHomEquivEdge_apply M a).symm.trans ((G.arcDualHomEquivEdge M).apply_symm_apply e)
    exact ⟨a, ha.symm ▸ hsd, ha⟩
  rw [matchingOfDualFlip_def, himg, symmDiff_symmDiff_cancel_left]

/-- Right inverse identity: `dualFlipOfMatching` recovers `σ` from `matchingOfDualFlip M σ`. -/
@[simp, grind =] theorem dualFlipOfMatching_matchingOfDualFlip (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool) :
    G.dualFlipOfMatching M (G.matchingOfDualFlip M σ) = σ := by
  funext F₁ F₂ e
  rw [dualFlipOfMatching_apply, matchingOfDualFlip_def, symmDiff_symmDiff_cancel_left]
  have hmem : (G.map.edgeOf e.1 ∈ (univ.filter fun a : Arc (G.dualHom M) ↦ σ a.2.2).image
      fun a ↦ G.map.edgeOf a.2.2.1) ↔ σ e = true := by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨a, ha, heq⟩ ↦ ?_, fun he ↦ ⟨⟨F₁, F₂, e⟩, he, rfl⟩⟩
    have hae : a = ⟨F₁, F₂, e⟩ := (G.arcDualHomEquivEdge M).injective
      ((G.arcDualHomEquivEdge_apply M a).trans heq)
    subst hae; exact ha
  by_cases h : σ e = true <;> simp [hmem, h]

private theorem sum_vertexOf_isPrimalArc_int (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (v : G.map.Vertex) :
    (∑ d ∈ univ.filter (fun d : G.map.D ↦ G.map.vertexOf d = v),
        (if G.isPrimalArc M d = true then (1 : ℤ) else 0)) =
      ((univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card :
        ℤ) := by
  rw [sum_boole, filter_filter, Nat.cast_inj]

/-- Forward planar duality bridge: for any two perfect matchings `M` and `M'` of `G`,
`G.dualFlipOfMatching M M'` is a dicut-equivalent reorientation of `G.dualHom M`. -/
theorem isDicutEquivReorientation_dualFlipOfMatching {G : PlaneBipartiteGraph.{u}}
    {M M' : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (hM' : G.IsPerfectMatching M') :
    IsDicutEquivReorientation (G.dualHom M) (G.dualFlipOfMatching M M') := by
  let ind (N : Finset G.map.Edge) (d : G.map.D) : ℤ :=
    if G.isPrimalArc N d = true then 1 else 0
  let g : G.map.D → ℤ := fun d ↦ ind M d - ind M' d
  have hg_skew (d : G.map.D) : g (G.map.edgeRev d) = -g d := by
    dsimp only [g, ind]
    rw [G.isPrimalArc_edgeRev M d, G.isPrimalArc_edgeRev M' d]
    cases G.isPrimalArc M d <;> cases G.isPrimalArc M' d <;> simp
  have hg_vsum (v : G.map.Vertex) :
      (∑ d ∈ univ.filter (fun d : G.map.D ↦ G.map.vertexOf d = v), g d) = 0 := by
    dsimp only [g]
    rw [sum_sub_distrib, G.sum_vertexOf_isPrimalArc_int M v, G.sum_vertexOf_isPrimalArc_int M' v,
      hM.card_isPrimalArc_eq v, hM'.card_isPrimalArc_eq v, sub_self]
  obtain ⟨π, hπ⟩ :=
    (exists_facePotential_iff_forall_vertexSum_eq_zero G.isPlanar hg_skew).mpr hg_vsum
  rw [isDicutEquivReorientation_iff_exists_int_potential]
  refine ⟨π, fun F₁ F₂ a ↦ ?_, fun F₁ F₂ a ↦ ?_⟩
  · have ha := (hπ a.1).symm
    rw [a.2.2.1, a.2.2.2] at ha
    dsimp only [g, ind] at ha
    rw [a.2.1] at ha
    cases G.isPrimalArc M' a.1 <;> simp at ha <;> omega
  · have ha := (hπ a.1).symm
    rw [a.2.2.1, a.2.2.2] at ha
    dsimp only [g, ind] at ha
    rw [a.2.1, G.isPrimalArc_symmDiff_eq M M' a.1, a.2.1] at ha
    rw [dualFlipOfMatching_apply]
    cases hsd : decide (G.map.edgeOf a.1 ∈ symmDiff M M') <;> simp [hsd] at ha ⊢ <;> omega

/-- Reverse planar duality bridge: for any perfect matching `M` of `G` and any dicut-equivalent
reorientation `σ` of `G.dualHom M`, `G.matchingOfDualFlip M σ` is a perfect matching of `G`. -/
theorem isPerfectMatching_matchingOfDualFlip {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    {σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool}
    (hσ : IsDicutEquivReorientation (G.dualHom M) σ) :
    G.IsPerfectMatching (G.matchingOfDualFlip M σ) := by
  let M' := G.matchingOfDualFlip M σ
  have hflip : G.dualFlipOfMatching M M' = σ := G.dualFlipOfMatching_matchingOfDualFlip M σ
  obtain ⟨π, hdrop, hσ_eq⟩ := (isDicutEquivReorientation_iff_exists_int_potential _).mp hσ
  let ind (N : Finset G.map.Edge) (d : G.map.D) : ℤ :=
    if G.isPrimalArc N d = true then 1 else 0
  let g : G.map.D → ℤ := fun d ↦ π (G.map.faceOf (G.map.edgeRev d)) - π (G.map.faceOf d)
  have hg_skew (d : G.map.D) : g (G.map.edgeRev d) = -g d := by
    dsimp only [g]; rw [G.map.edgeRev_apply_apply, neg_sub]
  have hg_vsum : ∀ v : G.map.Vertex,
      (∑ d ∈ univ.filter (fun d : G.map.D ↦ G.map.vertexOf d = v), g d) = 0 :=
    (exists_facePotential_iff_forall_vertexSum_eq_zero G.isPlanar hg_skew).mp ⟨π, fun _ ↦ rfl⟩
  have hg_primal {d : G.map.D} (hp : G.isPrimalArc M d = true) : g d = ind M d - ind M' d := by
    let a : G.dualHom M (G.map.faceOf d) (G.map.faceOf (G.map.edgeRev d)) := ⟨d, hp, rfl, rfl⟩
    have hσa : decide (G.map.edgeOf d ∈ symmDiff M M') = decide (g d = 1) := by
      have h1 := congrFun (congrFun (congrFun hflip _) _) a
      rw [dualFlipOfMatching_apply] at h1
      exact h1.trans (hσ_eq a)
    dsimp only [ind]
    rw [hp, G.isPrimalArc_symmDiff_eq M M' d, hp, hσa]
    rcases hdrop a with h0 | h1 <;> [change g d = 0 at h0; change g d = 1 at h1]
    · simp [h0]
    · simp [h1]
  have hg_eq (d : G.map.D) : g d = ind M d - ind M' d := by
    by_cases hp : G.isPrimalArc M d = true
    · exact hg_primal hp
    · have hpr : G.isPrimalArc M (G.map.edgeRev d) = true := by
        rw [G.isPrimalArc_edgeRev]
        cases hp' : G.isPrimalArc M d with
        | false => rfl
        | true => exact absurd hp' hp
      have hrev := hg_primal hpr
      rw [hg_skew d] at hrev
      dsimp only [ind] at hrev ⊢
      rw [G.isPrimalArc_edgeRev M d, G.isPrimalArc_edgeRev M' d] at hrev
      cases h1 : G.isPrimalArc M d <;> cases h2 : G.isPrimalArc M' d <;>
        simp [h1, h2] at hrev ⊢ <;> omega
  have hdeg : ∀ v : G.map.Vertex,
      (univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M' d = true).card =
        (univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card := by
    intro v
    have hv := hg_vsum v
    rw [sum_congr rfl fun d _ ↦ hg_eq d, sum_sub_distrib,
      G.sum_vertexOf_isPrimalArc_int M v, G.sum_vertexOf_isPrimalArc_int M' v, sub_eq_zero,
      Nat.cast_inj] at hv
    exact hv.symm
  obtain ⟨M'', hM'', harc⟩ :=
    (hM.exists_isPerfectMatching_isPrimalArc_eq_iff (G.isPrimalArc_edgeRev M')).mpr hdeg
  have hM''_eq : M'' = M' := G.isPrimalArc_injective harc
  rwa [hM''_eq] at hM''

/-- Under a perfect matching `M`, `dualFlipOfMatching M M'` is dicut-equivalent to `G.dualHom M`
iff `M'` is a perfect matching of `G`. -/
theorem isDicutEquivReorientation_dualFlipOfMatching_iff {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (M' : Finset G.map.Edge) :
    IsDicutEquivReorientation (G.dualHom M) (G.dualFlipOfMatching M M') ↔
      G.IsPerfectMatching M' :=
  ⟨fun hσ ↦ G.matchingOfDualFlip_dualFlipOfMatching M M' ▸
      isPerfectMatching_matchingOfDualFlip hM hσ,
   isDicutEquivReorientation_dualFlipOfMatching hM⟩

/-- Under a perfect matching `M`, `matchingOfDualFlip M σ` is a perfect matching of `G` iff `σ`
is dicut-equivalent to `G.dualHom M`. -/
theorem isPerfectMatching_matchingOfDualFlip_iff {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    (σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool) :
    G.IsPerfectMatching (G.matchingOfDualFlip M σ) ↔
      IsDicutEquivReorientation (G.dualHom M) σ :=
  ⟨fun hM' ↦ G.dualFlipOfMatching_matchingOfDualFlip M σ ▸
      isDicutEquivReorientation_dualFlipOfMatching hM hM',
   isPerfectMatching_matchingOfDualFlip hM⟩

/-- A reorientation `σ` of `G.dualHom M` is dicut-equivalent iff it is `G.dualFlipOfMatching M M'`
for a perfect matching `M'` of `G`. -/
theorem isDicutEquivReorientation_dualHom_iff {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    (σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool) :
    IsDicutEquivReorientation (G.dualHom M) σ ↔
      ∃ M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧ G.dualFlipOfMatching M M' = σ :=
  ⟨fun hσ ↦ ⟨G.matchingOfDualFlip M σ, isPerfectMatching_matchingOfDualFlip hM hσ,
      G.dualFlipOfMatching_matchingOfDualFlip M σ⟩,
   fun ⟨_, hM', hflip⟩ ↦ hflip ▸ isDicutEquivReorientation_dualFlipOfMatching hM hM'⟩

/-- Mutually inverse bijection between perfect matchings of `G` and dicut-equivalent
reorientations of `G.dualHom M`. -/
def perfectMatchingEquivDicutEquivReorientation {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) :
    {M' : Finset G.map.Edge // G.IsPerfectMatching M'} ≃
      {σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool //
        IsDicutEquivReorientation (G.dualHom M) σ} where
  toFun M' := ⟨G.dualFlipOfMatching M M'.1, isDicutEquivReorientation_dualFlipOfMatching hM M'.2⟩
  invFun σ := ⟨G.matchingOfDualFlip M σ.1, isPerfectMatching_matchingOfDualFlip hM σ.2⟩
  left_inv := by intro M'; exact Subtype.ext (G.matchingOfDualFlip_dualFlipOfMatching M M'.1)
  right_inv := by intro σ; exact Subtype.ext (G.dualFlipOfMatching_matchingOfDualFlip M σ.1)

/-! ### 5. Source-Sink Pairs of $D_M$, Alternating Faces, and Equivalence of Optima -/

/-- Equivalent `true`-valued characterization of `IsAntiClockwiseFace`. -/
theorem isAntiClockwiseFace_iff_isPrimalArc_eq_true (G : PlaneBipartiteGraph.{u})
    {M : Finset G.map.Edge} {F : G.map.Face} :
    G.IsAntiClockwiseFace M F ↔ ∀ d : G.map.D, G.map.faceOf d = F → G.isPrimalArc M d = true :=
  (@decide_eq_true_iff (G.IsAntiClockwiseFace M F) (G.instDecidableIsAntiClockwiseFace M F)).symm
    |>.trans ((congrArg (· = true) (by rfl)).to_iff.trans decide_eq_true_iff)

/-- Explicit characterization of `IsClarSet`. -/
theorem isClarSet_iff (G : PlaneBipartiteGraph.{u}) {C' : Finset G.map.Face} :
    G.IsClarSet C' ↔ (C' : Set G.map.Face).Pairwise G.AreFaceDisjoint ∧
      ∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧ ∀ F ∈ C', G.IsAlternatingFace M F :=
  (@decide_eq_true_iff (G.IsClarSet C') (G.instDecidablePredIsClarSet C')).symm
    |>.trans ((congrArg (· = true) (by rfl)).to_iff.trans decide_eq_true_iff)

/-- Explicit characterization of `IsFriesSet`. -/
theorem isFriesSet_iff (G : PlaneBipartiteGraph.{u}) {F' : Finset G.map.Face} :
    G.IsFriesSet F' ↔
      ∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧ ∀ F ∈ F', G.IsAlternatingFace M F :=
  (@decide_eq_true_iff (G.IsFriesSet F') (G.instDecidablePredIsFriesSet F')).symm
    |>.trans ((congrArg (· = true) (by rfl)).to_iff.trans decide_eq_true_iff)

/-- A face `F` is a source node of `G.dualHom M'` iff `F` is anti-clockwise `M'`-alternating. -/
@[simp, grind =] theorem isSourceNode_dualHom_iff (G : PlaneBipartiteGraph.{u})
    (M' : Finset G.map.Edge) (F : G.map.Face) :
    IsSourceNode (G.dualHom M') F ↔ G.IsAntiClockwiseFace M' F := by
  rw [G.isAntiClockwiseFace_iff_isPrimalArc_eq_true]
  refine ⟨fun h d hdF ↦ ?_, fun hacw F₁ ↦ ⟨fun a ↦ ?_⟩⟩
  · by_contra hnot
    have hpr : G.isPrimalArc M' (G.map.edgeRev d) = true := by
      rw [G.isPrimalArc_edgeRev]
      cases hp : G.isPrimalArc M' d with
      | false => rfl
      | true => exact absurd hp hnot
    exact (h (G.map.faceOf (G.map.edgeRev d))).false
      ⟨G.map.edgeRev d, hpr, rfl, (congrArg G.map.faceOf (G.map.edgeRev_apply_apply d)).trans hdF⟩
  · have h1 := hacw (G.map.edgeRev a.1) a.2.2.2
    rw [G.isPrimalArc_edgeRev, a.2.1] at h1
    exact Bool.false_ne_true h1

/-- A face `F` is a sink node of `G.dualHom M'` iff `F` is clockwise `M'`-alternating. -/
@[simp, grind =] theorem isSinkNode_dualHom_iff (G : PlaneBipartiteGraph.{u})
    (M' : Finset G.map.Edge) (F : G.map.Face) :
    IsSinkNode (G.dualHom M') F ↔ G.IsClockwiseFace M' F := by
  rw [G.isClockwiseFace_iff_isPrimalArc_eq_false]
  refine ⟨fun h d hdF ↦ ?_, fun hcw F₂ ↦ ⟨fun a ↦ ?_⟩⟩
  · cases hp : G.isPrimalArc M' d
    · rfl
    · exact False.elim ((h (G.map.faceOf (G.map.edgeRev d))).false ⟨d, hp, hdF, rfl⟩)
  · exact Bool.false_ne_true ((hcw a.1 a.2.2.1).symm.trans a.2.1)

/-- The source node set of `G.dualHom M'` equals `G.antiClockwiseFaces M'`. -/
theorem sourceNodes_dualHom_eq (G : PlaneBipartiteGraph.{u}) (M' : Finset G.map.Edge) :
    sourceNodes (G.dualHom M') = G.antiClockwiseFaces M' := by
  change sourceNodes (G.dualHom M') = univ.filter (G.IsAntiClockwiseFace M')
  ext F; simp [sourceNodes]

/-- The sink node set of `G.dualHom M'` equals `G.clockwiseFaces M'`. -/
theorem sinkNodes_dualHom_eq (G : PlaneBipartiteGraph.{u}) (M' : Finset G.map.Edge) :
    sinkNodes (G.dualHom M') = G.clockwiseFaces M' := by
  change sinkNodes (G.dualHom M') = univ.filter (G.IsClockwiseFace M')
  ext F; simp [sinkNodes]

/-- A face subset `Y` is a source set of `G.dualHom M'` iff `Y ⊆ G.antiClockwiseFaces M'`. -/
@[simp, grind =] theorem isSourceSet_dualHom_iff (G : PlaneBipartiteGraph.{u})
    (M' : Finset G.map.Edge) (Y : Finset G.map.Face) :
    IsSourceSet (G.dualHom M') Y ↔ Y ⊆ G.antiClockwiseFaces M' := by
  rw [isSourceSet_iff_subset_sourceNodes, sourceNodes_dualHom_eq]

/-- A face subset `Y` is a sink set of `G.dualHom M'` iff `Y ⊆ G.clockwiseFaces M'`. -/
@[simp, grind =] theorem isSinkSet_dualHom_iff (G : PlaneBipartiteGraph.{u})
    (M' : Finset G.map.Edge) (Y : Finset G.map.Face) :
    IsSinkSet (G.dualHom M') Y ↔ Y ⊆ G.clockwiseFaces M' := by
  rw [isSinkSet_iff_subset_sinkNodes, sinkNodes_dualHom_eq]

/-- After reorienting `G.dualHom M` by `G.dualFlipOfMatching M M'`, `F` is a source node iff `F`
is anti-clockwise `M'`-alternating. -/
theorem isSourceNode_reoriented_dualHom_iff (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) (F : G.map.Face) :
    IsSourceNode (ReorientedHom (G.dualHom M) (G.dualFlipOfMatching M M')) F ↔
      G.IsAntiClockwiseFace M' F :=
  (forall_congr' fun F₁ ↦ (G.reorientedDualHomEquiv M M' F₁ F).isEmpty_congr).trans
    (G.isSourceNode_dualHom_iff M' F)

/-- After reorienting `G.dualHom M` by `G.dualFlipOfMatching M M'`, `F` is a sink node iff `F` is
clockwise `M'`-alternating. -/
theorem isSinkNode_reoriented_dualHom_iff (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) (F : G.map.Face) :
    IsSinkNode (ReorientedHom (G.dualHom M) (G.dualFlipOfMatching M M')) F ↔
      G.IsClockwiseFace M' F :=
  (forall_congr' fun F₂ ↦ (G.reorientedDualHomEquiv M M' F F₂).isEmpty_congr).trans
    (G.isSinkNode_dualHom_iff M' F)

/-- Source nodes of `G.dualHom M` reoriented by `dualFlipOfMatching M M'` equal
`G.antiClockwiseFaces M'`. -/
theorem sourceNodes_reoriented_dualHom_eq (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) :
    sourceNodes (ReorientedHom (G.dualHom M) (G.dualFlipOfMatching M M')) =
      G.antiClockwiseFaces M' := by
  change sourceNodes _ = univ.filter (G.IsAntiClockwiseFace M')
  ext F; simp [sourceNodes, G.isSourceNode_reoriented_dualHom_iff]

/-- Sink nodes of `G.dualHom M` reoriented by `dualFlipOfMatching M M'` equal
`G.clockwiseFaces M'`. -/
theorem sinkNodes_reoriented_dualHom_eq (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) :
    sinkNodes (ReorientedHom (G.dualHom M) (G.dualFlipOfMatching M M')) =
      G.clockwiseFaces M' := by
  change sinkNodes _ = univ.filter (G.IsClockwiseFace M')
  ext F; simp [sinkNodes, G.isSinkNode_reoriented_dualHom_iff]

/-- Source-set characterization after reorienting `G.dualHom M` by `dualFlipOfMatching M M'`. -/
theorem isSourceSet_reoriented_dualHom_iff (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) (Y : Finset G.map.Face) :
    IsSourceSet (ReorientedHom (G.dualHom M) (G.dualFlipOfMatching M M')) Y ↔
      Y ⊆ G.antiClockwiseFaces M' := by
  rw [isSourceSet_iff_subset_sourceNodes, sourceNodes_reoriented_dualHom_eq]

/-- Sink-set characterization after reorienting `G.dualHom M` by `dualFlipOfMatching M M'`. -/
theorem isSinkSet_reoriented_dualHom_iff (G : PlaneBipartiteGraph.{u})
    (M M' : Finset G.map.Edge) (Y : Finset G.map.Face) :
    IsSinkSet (ReorientedHom (G.dualHom M) (G.dualFlipOfMatching M M')) Y ↔
      Y ⊆ G.clockwiseFaces M' := by
  rw [isSinkSet_iff_subset_sinkNodes, sinkNodes_reoriented_dualHom_eq]

/-- Exact objective agreement: evaluating `doubleWeightedReorientObj (G.dualHom M) w₂ w₁` on
`G.dualFlipOfMatching M M'` equals `G.doubleWeightedClarFriesObj w₁ w₂ M'`. -/
theorem doubleWeightedReorientObj_dualFlipOfMatching_eq (G : PlaneBipartiteGraph.{u})
    {R : Type*} [AddCommMonoid R] (w₁ w₂ : G.map.Face → R) (M M' : Finset G.map.Edge) :
    doubleWeightedReorientObj (G.dualHom M) w₂ w₁ (G.dualFlipOfMatching M M') =
      G.doubleWeightedClarFriesObj w₁ w₂ M' := by
  rw [doubleWeightedReorientObj_def, G.sourceNodes_reoriented_dualHom_eq,
    G.sinkNodes_reoriented_dualHom_eq, G.doubleWeightedClarFriesObj_def, add_comm]

/-- Exact characterization of source-sink pairs `(Y_o, Y_i)` of `G.dualHom M` in terms of
anti-clockwise and clockwise alternating faces of a perfect matching `M'` of `G`. -/
theorem isSoSiPair_dualHom_iff {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) (Y_o Y_i : Finset G.map.Face) :
    IsSoSiPair (G.dualHom M) Y_o Y_i ↔
      Disjoint Y_o Y_i ∧ ∃ M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧
        Y_o ⊆ G.antiClockwiseFaces M' ∧ Y_i ⊆ G.clockwiseFaces M' := by
  rw [isSoSiPair_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨σ, hσ, hsrc, hsink⟩ ↦ ?_, fun ⟨M', hM', ho, hi⟩ ↦ ?_⟩
  · refine ⟨G.matchingOfDualFlip M σ, isPerfectMatching_matchingOfDualFlip hM hσ, ?_, ?_⟩
    · rwa [← G.isSourceSet_reoriented_dualHom_iff M, G.dualFlipOfMatching_matchingOfDualFlip]
    · rwa [← G.isSinkSet_reoriented_dualHom_iff M, G.dualFlipOfMatching_matchingOfDualFlip]
  · exact ⟨G.dualFlipOfMatching M M', isDicutEquivReorientation_dualFlipOfMatching hM hM',
      (G.isSourceSet_reoriented_dualHom_iff M M' Y_o).mpr ho,
      (G.isSinkSet_reoriented_dualHom_iff M M' Y_i).mpr hi⟩

/-- Disjointness-implicit characterization of source-sink pairs of `G.dualHom M`, since
`antiClockwiseFaces M'` and `clockwiseFaces M'` are automatically disjoint. -/
theorem isSoSiPair_dualHom_iff' {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) (Y_o Y_i : Finset G.map.Face) :
    IsSoSiPair (G.dualHom M) Y_o Y_i ↔
      ∃ M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧
        Y_o ⊆ G.antiClockwiseFaces M' ∧ Y_i ⊆ G.clockwiseFaces M' :=
  (isSoSiPair_dualHom_iff hM Y_o Y_i).trans
    ⟨And.right, fun ⟨M', hM', ho, hi⟩ ↦
      ⟨Disjoint.mono ho hi (G.disjoint_clockwiseFaces_antiClockwiseFaces M').symm, M', hM', ho, hi⟩⟩

/-- Sink-stable face subsets of `G.dualHom M` coincide with Clar-sets of `G`. -/
theorem isSinkStable_dualHom_iff_isClarSet {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) (Y : Finset G.map.Face) :
    IsSinkStable (G.dualHom M) Y ↔ G.IsClarSet Y := by
  refine ((tfae_isSinkStable (G.dualHom M) Y).out 1 4).trans
    ((isSoSiPair_dualHom_iff' hM ∅ Y).trans ⟨fun ⟨M', hM', _, hi⟩ ↦ ?_, fun hC ↦ ?_⟩)
  · obtain ⟨hdisj, M₀, hM₀, halt₀⟩ := (G.isClarSet_iff).mp hM'.isClarSet_clockwiseFaces
    exact (G.isClarSet_iff).mpr ⟨hdisj.mono hi, M₀, hM₀, fun F hF ↦ halt₀ F (hi hF)⟩
  · obtain ⟨M', hM', hcw⟩ := hC.exists_isPerfectMatching_forall_isClockwiseFace
    exact ⟨M', hM', empty_subset _, fun F hF ↦ mem_filter.mpr ⟨mem_univ F, hcw F hF⟩⟩

/-- Source-stable face subsets of `G.dualHom M` coincide with Clar-sets of `G`. -/
theorem isSourceStable_dualHom_iff_isClarSet {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) (Y : Finset G.map.Face) :
    IsSourceStable (G.dualHom M) Y ↔ G.IsClarSet Y :=
  ((tfae_isSinkStable (G.dualHom M) Y).out 2 1).trans (isSinkStable_dualHom_iff_isClarSet hM Y)

/-- Resonant face subsets of `G.dualHom M` coincide with Fries-sets of `G`. -/
theorem isResonant_dualHom_iff_isFriesSet {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) (Y : Finset G.map.Face) :
    IsResonant (G.dualHom M) Y ↔ G.IsFriesSet Y := by
  rw [isResonant_def]
  refine ⟨fun ⟨Y_o, Y_i, hunion, hsosi⟩ ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨M', hM', ho, hi⟩ := (isSoSiPair_dualHom_iff' hM Y_o Y_i).mp hsosi
    refine (G.isFriesSet_iff).mpr ⟨M', hM', fun F hFY ↦ ?_⟩
    rw [← hunion, mem_union] at hFY
    exact G.isAlternatingFace_iff.mpr (hFY.elim
      (fun h ↦ .inr (mem_filter.mp (ho h)).2) (fun h ↦ .inl (mem_filter.mp (hi h)).2))
  · obtain ⟨M', hM', _, _, _, hpart⟩ := hF.exists_clarSet_partition
    refine ⟨Y.filter (G.IsAntiClockwiseFace M'), Y.filter (G.IsClockwiseFace M'),
      by rw [union_comm]; exact hpart, (isSoSiPair_dualHom_iff' hM _ _).mpr
        ⟨M', hM', fun F h ↦ mem_filter.mpr ⟨mem_univ F, (mem_filter.mp h).2⟩,
          fun F h ↦ mem_filter.mpr ⟨mem_univ F, (mem_filter.mp h).2⟩⟩⟩

/-- Unconditional reorientation-level equivalence: maximizing `G.doubleWeightedClarFriesObj w₁ w₂`
over perfect matchings of `G` has the exact same set of attained objective values as maximizing
`doubleWeightedReorientObj (G.dualHom M) w₂ w₁` over dicut-equivalent reorientations of
`G.dualHom M`. -/
theorem doubleWeightedClarFriesObj_range_eq_reorientObj {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    {R : Type*} [AddCommMonoid R] (w₁ w₂ : G.map.Face → R) :
    {x : R | ∃ M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧
        G.doubleWeightedClarFriesObj w₁ w₂ M' = x} =
      {x : R | ∃ σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool,
        IsDicutEquivReorientation (G.dualHom M) σ ∧
          doubleWeightedReorientObj (G.dualHom M) w₂ w₁ σ = x} := by
  ext x
  refine ⟨fun ⟨M', hM', hx⟩ ↦ ⟨G.dualFlipOfMatching M M',
      isDicutEquivReorientation_dualFlipOfMatching hM hM',
      (G.doubleWeightedReorientObj_dualFlipOfMatching_eq w₁ w₂ M M').trans hx⟩,
    fun ⟨σ, hσ, hx⟩ ↦ ⟨G.matchingOfDualFlip M σ, isPerfectMatching_matchingOfDualFlip hM hσ, ?_⟩⟩
  rw [← G.doubleWeightedReorientObj_dualFlipOfMatching_eq w₁ w₂ M,
    G.dualFlipOfMatching_matchingOfDualFlip, hx]

/-- Equivalence of the double-weighted Clar–Fries problem on `G` and the double-weighted
source-sink pair problem on the left-to-right planar dual digraph `G.dualHom M` for non-negative
face weightings `w₁` and `w₂`. -/
theorem isGreatest_doubleWeightedClarFriesObj_iff_soSi {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {w₁ w₂ : G.map.Face → R} (hw₁ : ∀ F : G.map.Face, 0 ≤ w₁ F)
    (hw₂ : ∀ F : G.map.Face, 0 ≤ w₂ F) (v : R) :
    IsGreatest {x : R | ∃ M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧
        G.doubleWeightedClarFriesObj w₁ w₂ M' = x} v ↔
      IsGreatest {x : R | ∃ Y_o Y_i : Finset G.map.Face,
        IsSoSiPair (G.dualHom M) Y_o Y_i ∧ setWeight w₂ Y_o + setWeight w₁ Y_i = x} v := by
  rw [doubleWeightedClarFriesObj_range_eq_reorientObj hM w₁ w₂]
  exact isGreatest_doubleWeightedReorientObj_iff_soSi
    (G.isWeaklyConnected_dualHom M) G.two_le_card_face hw₂ hw₁ v

/-- Explicit `Finset.sup'` maximum equality over a linearly ordered additive commutative monoid
between the double-weighted Clar–Fries problem on `G` and the double-weighted source-sink pair
problem on `G.dualHom M`. -/
theorem doubleWeightedClarFries_eq_soSi_max {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {w₁ w₂ : G.map.Face → R} (hw₁ : ∀ F : G.map.Face, 0 ≤ w₁ F)
    (hw₂ : ∀ F : G.map.Face, 0 ≤ w₂ F) :
    (univ.filter G.IsPerfectMatching).sup' ⟨M, mem_filter.mpr ⟨mem_univ M, hM⟩⟩
        (G.doubleWeightedClarFriesObj w₁ w₂) =
      (univ.filter fun p : Finset G.map.Face × Finset G.map.Face ↦
          IsSoSiPair (G.dualHom M) p.1 p.2).sup'
        ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, (isSoSiPair_dualHom_iff' hM ∅ ∅).mpr
          ⟨M, hM, empty_subset _, empty_subset _⟩⟩⟩
        (fun p ↦ setWeight w₂ p.1 + setWeight w₁ p.2) := by
  refine le_antisymm (sup'_le _ _ fun M' hM' ↦ ?_) (sup'_le _ _ fun p hp ↦ ?_)
  · have hM'_pm : G.IsPerfectMatching M' := (mem_filter.mp hM').2
    have hmem : (G.antiClockwiseFaces M', G.clockwiseFaces M') ∈
        univ.filter (fun q : Finset G.map.Face × Finset G.map.Face ↦
          IsSoSiPair (G.dualHom M) q.1 q.2) :=
      mem_filter.mpr ⟨mem_univ _,
        (isSoSiPair_dualHom_iff' hM _ _).mpr ⟨M', hM'_pm, Subset.refl _, Subset.refl _⟩⟩
    rw [G.doubleWeightedClarFriesObj_def, add_comm]
    exact le_sup' (fun q : Finset G.map.Face × Finset G.map.Face ↦
      setWeight w₂ q.1 + setWeight w₁ q.2) hmem
  · obtain ⟨M', hM', ho, hi⟩ := (isSoSiPair_dualHom_iff' hM p.1 p.2).mp (mem_filter.mp hp).2
    have hle : setWeight w₂ p.1 + setWeight w₁ p.2 ≤ G.doubleWeightedClarFriesObj w₁ w₂ M' := by
      rw [G.doubleWeightedClarFriesObj_def, add_comm (setWeight w₁ _)]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg ho fun F _ _ ↦ hw₂ F)
        (sum_le_sum_of_subset_of_nonneg hi fun F _ _ ↦ hw₁ F)
    exact hle.trans (le_sup' (G.doubleWeightedClarFriesObj w₁ w₂)
      (mem_filter.mpr ⟨mem_univ M', hM'⟩))

/-- Forward optimizer conversion: if `M_opt` is an optimal perfect matching for
`G.doubleWeightedClarFriesObj w₁ w₂`, then `(G.antiClockwiseFaces M_opt, G.clockwiseFaces M_opt)`
is an optimal source-sink pair of `G.dualHom M` attaining the same objective value. -/
theorem isSoSiPair_maximizer_of_clarFries_maximizer {G : PlaneBipartiteGraph.{u}}
    {M M_opt : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (hM_opt : G.IsPerfectMatching M_opt)
    {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {w₁ w₂ : G.map.Face → R} (hw₁ : ∀ F : G.map.Face, 0 ≤ w₁ F)
    (hw₂ : ∀ F : G.map.Face, 0 ≤ w₂ F)
    (hopt : ∀ M' : Finset G.map.Edge, G.IsPerfectMatching M' →
      G.doubleWeightedClarFriesObj w₁ w₂ M' ≤ G.doubleWeightedClarFriesObj w₁ w₂ M_opt) :
    IsSoSiPair (G.dualHom M) (G.antiClockwiseFaces M_opt) (G.clockwiseFaces M_opt) ∧
      setWeight w₂ (G.antiClockwiseFaces M_opt) + setWeight w₁ (G.clockwiseFaces M_opt) =
        G.doubleWeightedClarFriesObj w₁ w₂ M_opt ∧
      ∀ Y_o Y_i : Finset G.map.Face, IsSoSiPair (G.dualHom M) Y_o Y_i →
        setWeight w₂ Y_o + setWeight w₁ Y_i ≤
          setWeight w₂ (G.antiClockwiseFaces M_opt) + setWeight w₁ (G.clockwiseFaces M_opt) := by
  have hval : setWeight w₂ (G.antiClockwiseFaces M_opt) + setWeight w₁ (G.clockwiseFaces M_opt) =
      G.doubleWeightedClarFriesObj w₁ w₂ M_opt := by
    rw [G.doubleWeightedClarFriesObj_def, add_comm]
  have hgreat : IsGreatest {x : R | ∃ M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧
      G.doubleWeightedClarFriesObj w₁ w₂ M' = x} (G.doubleWeightedClarFriesObj w₁ w₂ M_opt) :=
    ⟨⟨M_opt, hM_opt, rfl⟩, fun _ ⟨M', hM', hx⟩ ↦ hx ▸ hopt M' hM'⟩
  have hgreat_sosi := (isGreatest_doubleWeightedClarFriesObj_iff_soSi hM hw₁ hw₂ _).mp hgreat
  exact ⟨(isSoSiPair_dualHom_iff' hM _ _).mpr ⟨M_opt, hM_opt, Subset.refl _, Subset.refl _⟩,
    hval, fun Y_o Y_i hY ↦ hval.symm ▸ hgreat_sosi.2 ⟨Y_o, Y_i, hY, rfl⟩⟩

/-- Reverse constructive optimizer conversion: given an optimal source-sink pair `(Y_o, Y_i)` of
`G.dualHom M` witnessed by a dicut-equivalent reorientation `σ`, `G.matchingOfDualFlip M σ` is an
optimal perfect matching for `G.doubleWeightedClarFriesObj w₁ w₂` attaining the exact same
objective value. -/
theorem clarFries_maximizer_of_isSoSiPair_maximizer {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    {Y_o Y_i : Finset G.map.Face} {σ : ∀ ⦃F₁ F₂ : G.map.Face⦄, G.dualHom M F₁ F₂ → Bool}
    (hσ : IsDicutEquivReorientation (G.dualHom M) σ)
    (hsrc : IsSourceSet (ReorientedHom (G.dualHom M) σ) Y_o)
    (hsink : IsSinkSet (ReorientedHom (G.dualHom M) σ) Y_i)
    {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {w₁ w₂ : G.map.Face → R} (hw₁ : ∀ F : G.map.Face, 0 ≤ w₁ F)
    (hw₂ : ∀ F : G.map.Face, 0 ≤ w₂ F)
    (hopt : ∀ Z_o Z_i : Finset G.map.Face, IsSoSiPair (G.dualHom M) Z_o Z_i →
      setWeight w₂ Z_o + setWeight w₁ Z_i ≤ setWeight w₂ Y_o + setWeight w₁ Y_i) :
    let M_opt := G.matchingOfDualFlip M σ
    G.IsPerfectMatching M_opt ∧
      Y_o ⊆ G.antiClockwiseFaces M_opt ∧ Y_i ⊆ G.clockwiseFaces M_opt ∧
      G.doubleWeightedClarFriesObj w₁ w₂ M_opt = setWeight w₂ Y_o + setWeight w₁ Y_i ∧
      ∀ M' : Finset G.map.Edge, G.IsPerfectMatching M' →
        G.doubleWeightedClarFriesObj w₁ w₂ M' ≤ G.doubleWeightedClarFriesObj w₁ w₂ M_opt := by
  let M_opt := G.matchingOfDualFlip M σ
  have hM_opt : G.IsPerfectMatching M_opt := isPerfectMatching_matchingOfDualFlip hM hσ
  have ho : Y_o ⊆ G.antiClockwiseFaces M_opt := by
    rwa [← G.isSourceSet_reoriented_dualHom_iff M, G.dualFlipOfMatching_matchingOfDualFlip]
  have hi : Y_i ⊆ G.clockwiseFaces M_opt := by
    rwa [← G.isSinkSet_reoriented_dualHom_iff M, G.dualFlipOfMatching_matchingOfDualFlip]
  have hle : setWeight w₂ Y_o + setWeight w₁ Y_i ≤ G.doubleWeightedClarFriesObj w₁ w₂ M_opt := by
    rw [G.doubleWeightedClarFriesObj_def, add_comm (setWeight w₁ _)]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg ho fun F _ _ ↦ hw₂ F)
      (sum_le_sum_of_subset_of_nonneg hi fun F _ _ ↦ hw₁ F)
  have hge : G.doubleWeightedClarFriesObj w₁ w₂ M_opt ≤ setWeight w₂ Y_o + setWeight w₁ Y_i := by
    rw [G.doubleWeightedClarFriesObj_def, add_comm (setWeight w₁ _)]
    exact hopt (G.antiClockwiseFaces M_opt) (G.clockwiseFaces M_opt)
      ((isSoSiPair_dualHom_iff' hM _ _).mpr ⟨M_opt, hM_opt, Subset.refl _, Subset.refl _⟩)
  have heq := le_antisymm hge hle
  refine ⟨hM_opt, ho, hi, heq, fun M' hM' ↦ heq.symm ▸ ?_⟩
  rw [G.doubleWeightedClarFriesObj_def, add_comm (setWeight w₁ _)]
  exact hopt (G.antiClockwiseFaces M') (G.clockwiseFaces M')
    ((isSoSiPair_dualHom_iff' hM _ _).mpr ⟨M', hM', Subset.refl _, Subset.refl _⟩)

end PlaneBipartiteGraph

/-! ### 6. Concrete Benchmark: Directional Asymmetry on `dominoPlaneGraph` -/

section DominoAsymmetryBenchmark

/-- Vertical three-edge perfect matching `{e₀, e₃, e₅}` of `dominoPlaneGraph`. -/
def dominoCenterMatching : Finset dominoPlaneGraph.map.Edge :=
  {dominoMap.edgeOf (0 : Fin 14), dominoMap.edgeOf (6 : Fin 14), dominoMap.edgeOf (10 : Fin 14)}

/-- Left-horizontal three-edge perfect matching `{e₁, e₂, e₅}` of `dominoPlaneGraph`. -/
def dominoLeftMatching : Finset dominoPlaneGraph.map.Edge :=
  {dominoMap.edgeOf (2 : Fin 14), dominoMap.edgeOf (4 : Fin 14), dominoMap.edgeOf (10 : Fin 14)}

/-- Indicator weight on the right inner `4`-face `faceOf 6` of `dominoPlaneGraph`. -/
def dominoRightFaceWeight (F : dominoPlaneGraph.map.Face) : ℕ :=
  if F = dominoPlaneGraph.map.faceOf (6 : Fin 14) then 1 else 0

/-- Indicator weight on the left inner `4`-face `faceOf 1` of `dominoPlaneGraph`. -/
def dominoLeftFaceWeight (F : dominoPlaneGraph.map.Face) : ℕ :=
  if F = dominoPlaneGraph.map.faceOf (1 : Fin 14) then 1 else 0

/-- `dominoCenterMatching` is a perfect matching of `dominoPlaneGraph`. -/
theorem isPerfectMatching_dominoCenterMatching :
    dominoPlaneGraph.IsPerfectMatching dominoCenterMatching := by
  decide

/-- `dominoLeftMatching` is a perfect matching of `dominoPlaneGraph`. -/
theorem isPerfectMatching_dominoLeftMatching :
    dominoPlaneGraph.IsPerfectMatching dominoLeftMatching := by
  decide

private theorem setWeight_indicator_eq {α : Type*} [DecidableEq α] (a : α) (S : Finset α) :
    setWeight (fun x ↦ if x = a then (1 : ℕ) else 0) S = if a ∈ S then 1 else 0 := by
  rw [setWeight_def]
  by_cases ha : a ∈ S
  · rw [sum_eq_single a (fun x _ hne ↦ by simp [hne]) (fun h ↦ absurd ha h)]
    simp [ha]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    exact sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hxa ↦ (ha (hxa ▸ hx)).elim

/-- No perfect matching of `dominoPlaneGraph` makes the left inner square `faceOf 1` clockwise and
the right inner square `faceOf 6` anti-clockwise simultaneously. -/
theorem not_clockwise_left_and_antiClockwise_right_dominoPlaneGraph
    {M' : Finset dominoPlaneGraph.map.Edge} (hM' : dominoPlaneGraph.IsPerfectMatching M') :
    ¬ (dominoPlaneGraph.IsClockwiseFace M' (dominoPlaneGraph.map.faceOf (1 : Fin 14)) ∧
        dominoPlaneGraph.IsAntiClockwiseFace M' (dominoPlaneGraph.map.faceOf (6 : Fin 14))) := by
  rintro ⟨hcw1, hacw6⟩
  let d4 : dominoPlaneGraph.map.D := (4 : Fin 14)
  let d8 : dominoPlaneGraph.map.D := (8 : Fin 14)
  let d9 : dominoPlaneGraph.map.D := (9 : Fin 14)
  have hd4 : dominoPlaneGraph.isPrimalArc M' d4 = false :=
    dominoPlaneGraph.isClockwiseFace_iff_isPrimalArc_eq_false.mp hcw1 d4 (by decide)
  have hd9 : dominoPlaneGraph.isPrimalArc M' d9 = true :=
    dominoPlaneGraph.isAntiClockwiseFace_iff_isPrimalArc_eq_true.mp hacw6 d9 (by decide)
  have he4 : dominoPlaneGraph.map.edgeOf d4 ∈ M' := by
    rw [dominoPlaneGraph.isPrimalArc_eq_beq] at hd4
    have hp4 : dominoPlaneGraph.part
        (dominoPlaneGraph.map.vertexOf (dominoPlaneGraph.map.edgeRev d4)) = false := by
      decide
    rw [hp4] at hd4
    by_cases hm : dominoPlaneGraph.map.edgeOf d4 ∈ M'
    · exact hm
    · simp [hm] at hd4
  have he8 : dominoPlaneGraph.map.edgeOf d8 ∈ M' := by
    have hed89 : dominoPlaneGraph.map.edgeOf d8 = dominoPlaneGraph.map.edgeOf d9 := by decide
    rw [hed89]
    rw [dominoPlaneGraph.isPrimalArc_eq_beq] at hd9
    have hp9 : dominoPlaneGraph.part
        (dominoPlaneGraph.map.vertexOf (dominoPlaneGraph.map.edgeRev d9)) = true := by
      decide
    rw [hp9] at hd9
    exact of_decide_eq_true (by simpa using hd9)
  obtain ⟨e₀, _, huniq⟩ := dominoPlaneGraph.isPerfectMatching_iff.mp hM'
    (dominoPlaneGraph.map.vertexOf d4)
  have hv4 : dominoPlaneGraph.map.vertexOf d4 ∈
      dominoPlaneGraph.incidentVertices (dominoPlaneGraph.map.edgeOf d4) :=
    dominoPlaneGraph.mem_incidentVertices.mpr ⟨d4, rfl, rfl⟩
  have hv8 : dominoPlaneGraph.map.vertexOf d4 ∈
      dominoPlaneGraph.incidentVertices (dominoPlaneGraph.map.edgeOf d8) :=
    dominoPlaneGraph.mem_incidentVertices.mpr ⟨d8, rfl, by decide⟩
  have heq : dominoPlaneGraph.map.edgeOf d4 = dominoPlaneGraph.map.edgeOf d8 :=
    (huniq _ ⟨he4, hv4⟩).trans (huniq _ ⟨he8, hv8⟩).symm
  exact (by decide : dominoPlaneGraph.map.edgeOf d4 ≠ dominoPlaneGraph.map.edgeOf d8) heq

/-- Concrete directional asymmetry on `dominoPlaneGraph`: for the non-negative face weightings
`w₁ = dominoRightFaceWeight` and `w₂ = dominoLeftFaceWeight`, the maximum double-weighted
Clar–Fries value for `(w₁, w₂)` equals `2`, strictly exceeding the maximum value `1` for the
swapped pair `(w₂, w₁)`; equivalently in the dual digraph `D_M`, `({faceOf 1}, {faceOf 6})` is a
source-sink pair whereas `({faceOf 6}, {faceOf 1})` is not. -/
theorem dominoPlaneGraph_doubleWeighted_asymmetric :
    (∀ F, 0 ≤ dominoRightFaceWeight F) ∧ (∀ F, 0 ≤ dominoLeftFaceWeight F) ∧
    IsGreatest {x : ℕ | ∃ M' : Finset dominoPlaneGraph.map.Edge,
        dominoPlaneGraph.IsPerfectMatching M' ∧
          dominoPlaneGraph.doubleWeightedClarFriesObj
            dominoRightFaceWeight dominoLeftFaceWeight M' = x} 2 ∧
    IsGreatest {x : ℕ | ∃ M' : Finset dominoPlaneGraph.map.Edge,
        dominoPlaneGraph.IsPerfectMatching M' ∧
          dominoPlaneGraph.doubleWeightedClarFriesObj
            dominoLeftFaceWeight dominoRightFaceWeight M' = x} 1 ∧
    IsSoSiPair (dominoPlaneGraph.dualHom dominoCenterMatching)
      {dominoPlaneGraph.map.faceOf (1 : Fin 14)} {dominoPlaneGraph.map.faceOf (6 : Fin 14)} ∧
    ¬ IsSoSiPair (dominoPlaneGraph.dualHom dominoCenterMatching)
      {dominoPlaneGraph.map.faceOf (6 : Fin 14)} {dominoPlaneGraph.map.faceOf (1 : Fin 14)} := by
  let F₁ := dominoPlaneGraph.map.faceOf (1 : Fin 14)
  let F₂ := dominoPlaneGraph.map.faceOf (6 : Fin 14)
  have hobj12 (M' : Finset dominoPlaneGraph.map.Edge) :
      dominoPlaneGraph.doubleWeightedClarFriesObj dominoRightFaceWeight dominoLeftFaceWeight M' =
        (if F₂ ∈ dominoPlaneGraph.clockwiseFaces M' then 1 else 0) +
          (if F₁ ∈ dominoPlaneGraph.antiClockwiseFaces M' then 1 else 0) := by
    rw [dominoPlaneGraph.doubleWeightedClarFriesObj_def]
    exact congrArg₂ (· + ·) (setWeight_indicator_eq F₂ _) (setWeight_indicator_eq F₁ _)
  have hobj21 (M' : Finset dominoPlaneGraph.map.Edge) :
      dominoPlaneGraph.doubleWeightedClarFriesObj dominoLeftFaceWeight dominoRightFaceWeight M' =
        (if F₁ ∈ dominoPlaneGraph.clockwiseFaces M' then 1 else 0) +
          (if F₂ ∈ dominoPlaneGraph.antiClockwiseFaces M' then 1 else 0) := by
    rw [dominoPlaneGraph.doubleWeightedClarFriesObj_def]
    exact congrArg₂ (· + ·) (setWeight_indicator_eq F₁ _) (setWeight_indicator_eq F₂ _)
  have hcw_center : dominoPlaneGraph.IsClockwiseFace dominoCenterMatching F₂ := by decide
  have hacw_center : dominoPlaneGraph.IsAntiClockwiseFace dominoCenterMatching F₁ := by decide
  have hcw_left : dominoPlaneGraph.IsClockwiseFace dominoLeftMatching F₁ := by decide
  have hnot_acw_left : ¬ dominoPlaneGraph.IsAntiClockwiseFace dominoLeftMatching F₂ := by decide
  refine ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨dominoCenterMatching, isPerfectMatching_dominoCenterMatching, ?_⟩,
        fun _ ⟨M', _, hx⟩ ↦ hx ▸ ?_⟩
    · rw [hobj12]
      have h1 : F₂ ∈ dominoPlaneGraph.clockwiseFaces dominoCenterMatching :=
        mem_filter.mpr ⟨mem_univ _, hcw_center⟩
      have h2 : F₁ ∈ dominoPlaneGraph.antiClockwiseFaces dominoCenterMatching :=
        mem_filter.mpr ⟨mem_univ _, hacw_center⟩
      simp [h1, h2]
    · rw [hobj12]; split_ifs <;> omega
  · refine ⟨⟨dominoLeftMatching, isPerfectMatching_dominoLeftMatching, ?_⟩,
        fun _ ⟨M', hM', hx⟩ ↦ hx ▸ ?_⟩
    · rw [hobj21]
      have h1 : F₁ ∈ dominoPlaneGraph.clockwiseFaces dominoLeftMatching :=
        mem_filter.mpr ⟨mem_univ _, hcw_left⟩
      have h2 : F₂ ∉ dominoPlaneGraph.antiClockwiseFaces dominoLeftMatching :=
        fun h ↦ hnot_acw_left (mem_filter.mp h).2
      simp [h1, h2]
    · rw [hobj21]
      by_cases h1 : F₁ ∈ dominoPlaneGraph.clockwiseFaces M' <;>
        by_cases h2 : F₂ ∈ dominoPlaneGraph.antiClockwiseFaces M'
      · exact False.elim (not_clockwise_left_and_antiClockwise_right_dominoPlaneGraph hM'
          ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  · exact (PlaneBipartiteGraph.isSoSiPair_dualHom_iff'
      isPerfectMatching_dominoCenterMatching {F₁} {F₂}).mpr
      ⟨dominoCenterMatching, isPerfectMatching_dominoCenterMatching,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hacw_center⟩),
        singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcw_center⟩)⟩
  · intro hsosi
    obtain ⟨M', hM', ho, hi⟩ := (PlaneBipartiteGraph.isSoSiPair_dualHom_iff'
      isPerfectMatching_dominoCenterMatching {F₂} {F₁}).mp hsosi
    exact not_clockwise_left_and_antiClockwise_right_dominoPlaneGraph hM'
      ⟨(mem_filter.mp (singleton_subset_iff.mp hi)).2,
       (mem_filter.mp (singleton_subset_iff.mp ho)).2⟩

end DominoAsymmetryBenchmark

end Papers.arxiv_2307_03285
