module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11984.SphereWedgeArithmetic
public import Papers.arxiv_2303_11984.LexicographicPolyhedral
public import Papers.arxiv_2303_11984.PathPolyhedralJoin

import Mathlib.Topology.Constructions.SumProd
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

/-!
# Independence Complexes of Lexicographic Products over Forests and Paths (Theorems 1.2 & 1.4)

Formalization of Theorem 1.2 (`\label{forest wedge of spheres}`, `L159-164`, `L1018-1027`) and
Theorem 1.4 (`\label{line theorem}`, `L187-199`, `L1029-1060`) from Kengo Okura, *On the Homotopy
Type of the Polyhedral Join over the Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.theorem_1_2_empty_forest_counterexample`: counterexample
  showing Theorem 1.2 fails when the forest vertex set `V` is empty.
- `Papers.arxiv_2303_11984.theorem_1_2_forest_wedge_of_spheres`: repaired Theorem 1.2 under
  `[Nonempty V]`, `[Finite V]`, `[Finite W]`.
- `Papers.arxiv_2303_11984.cycle4_indepComplex_homotopyEquiv`,
  `Papers.arxiv_2303_11984.theorem_1_2_witness`: concrete non-vacuity witness on
  `SimpleGraph.pathGraph 4` and `SimpleGraph.cycleGraph 4`.
- `Papers.arxiv_2303_11984.lineCoeff`: explicit sphere-multiplicity sum for `m ≥ 4`.
- `Papers.arxiv_2303_11984.theorem_1_4_line_one`,
  `Papers.arxiv_2303_11984.theorem_1_4_line_two`,
  `Papers.arxiv_2303_11984.theorem_1_4_line_three`,
  `Papers.arxiv_2303_11984.theorem_1_4_line_large`: Theorem 1.4 for all `m ≥ 1`, `n ≥ 0`, `k ≥ 0`.
- `Papers.arxiv_2303_11984.theorem_1_4_witness`: explicit verification on `L_4[C_4]`.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`):
  - Theorem 1.2 (`L159-164`, `L1018-1027`), Theorem 1.4 (`L187-199`, `L1029-1060`).

## Formalization notes

- Theorem 1.2 (`L159-164`) implicitly assumes `V(G)` is nonempty: when `G = (⊥ : SimpleGraph Empty)`
  and `H = (⊤ : SimpleGraph (Fin 2))`, `G` is a forest with no universal vertex and
  `|I(H)| ≃ₜ S⁰` is a wedge of spheres, yet `|I(G[H])|` is empty and hence not homotopy equivalent
  to any wedge sum of spheres (`theorem_1_2_empty_forest_counterexample`). Adding `[Nonempty V]`
  yields the repaired theorem (`theorem_1_2_forest_wedge_of_spheres`).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex PreAbstractSimplicialComplex
open scoped ContinuousMap BigOperators

namespace Papers.arxiv_2303_11984

universe u v w

/-! ### 1. Finite CW Structure on Geometric Realizations and `|I(C₄)| ≃ₕ S⁰` -/

section RealizationAndWitnessHelpers

private lemma discrete_punit_cw :
    let _ : CWComplex (univ : Set PUnit.{1}) := CWComplex.ofDiscreteTopology
    RelCWComplex.Finite (univ : Set PUnit.{1}) :=
  TauCeti.finite_univ_of_discreteTopology

/-- Transported finite Hausdorff CW structure on `AbstractSimplicialComplex.Realization K` for any
abstract simplicial complex `K` on a finite vertex type `W`. -/
@[instance_reducible]
def realizationCWComplexUniv {W : Type w} [Finite W] (K : AbstractSimplicialComplex W) :
    CWComplex (univ : Set (AbstractSimplicialComplex.Realization K)) :=
  let _ : CWComplex (univ : Set PUnit.{1}) := CWComplex.ofDiscreteTopology
  have _ : RelCWComplex.Finite (univ : Set PUnit.{1}) :=
    TauCeti.finite_univ_of_discreteTopology
  let S := IndexedTopJoin.polyhedralJoinEmptySubcomplex
    K.toPreAbstractSimplicialComplex (fun _ : W ↦ PUnit.{1})
  let _ := Topology.CWComplex.univOfSubtype (S : Set (IndexedTopJoin fun _ : W ↦ PUnit.{1}))
  have _ := Topology.CWComplex.finite_univOfSubtype
    (S : Set (IndexedTopJoin fun _ : W ↦ PUnit.{1}))
  let e : ↥S ≃ₜ AbstractSimplicialComplex.Realization K :=
    (Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex
      (X := fun _ : W ↦ PUnit.{1}) K.toPreAbstractSimplicialComplex)).trans
      K.realizationHomeomorphPolyhedralJoinEmpty.symm
  homeomorphFiniteCWComplex.{w, 0} e

/-- Finiteness of `realizationCWComplexUniv`. -/
theorem realizationFiniteCW {W : Type w} [Finite W] (K : AbstractSimplicialComplex W) :
    let _ := realizationCWComplexUniv K
    RelCWComplex.Finite (univ : Set (AbstractSimplicialComplex.Realization K)) :=
  let _ : CWComplex (univ : Set PUnit.{1}) := CWComplex.ofDiscreteTopology
  have _ : RelCWComplex.Finite (univ : Set PUnit.{1}) :=
    TauCeti.finite_univ_of_discreteTopology
  let S := IndexedTopJoin.polyhedralJoinEmptySubcomplex
    K.toPreAbstractSimplicialComplex (fun _ : W ↦ PUnit.{1})
  let _ := Topology.CWComplex.univOfSubtype (S : Set (IndexedTopJoin fun _ : W ↦ PUnit.{1}))
  have _ := Topology.CWComplex.finite_univOfSubtype
    (S : Set (IndexedTopJoin fun _ : W ↦ PUnit.{1}))
  let e : ↥S ≃ₜ AbstractSimplicialComplex.Realization K :=
    (Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex
      (X := fun _ : W ↦ PUnit.{1}) K.toPreAbstractSimplicialComplex)).trans
      K.realizationHomeomorphPolyhedralJoinEmpty.symm
  homeomorphFiniteCWComplex_finite.{w, 0} e

/-- Disjoint union of two contractible spaces is homotopy equivalent to `Bool`. -/
lemma sum_homotopyEquiv_bool_of_contractible {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [ContractibleSpace A] [ContractibleSpace B] :
    Nonempty (A ⊕ B ≃ₕ Bool) := by
  obtain ⟨a₀, ha₀⟩ := TauCeti.HasHomotopyExtensionProperty.nullhomotopic_of_contractible
    (ContinuousMap.id A)
  obtain ⟨b₀, hb₀⟩ := TauCeti.HasHomotopyExtensionProperty.nullhomotopic_of_contractible
    (ContinuousMap.id B)
  obtain ⟨HA⟩ := ha₀
  obtain ⟨HB⟩ := hb₀
  let toF : C(A ⊕ B, Bool) :=
    ⟨Sum.elim (fun _ ↦ false) (fun _ ↦ true), continuous_const.sumElim continuous_const⟩
  let invF : C(Bool, A ⊕ B) :=
    ⟨fun b ↦ if b then Sum.inr b₀ else Sum.inl a₀, continuous_of_discreteTopology⟩
  have hR : toF.comp invF = ContinuousMap.id Bool := by
    ext b; cases b <;> rfl
  let H' : ContinuousMap.Homotopy (invF.comp toF) (ContinuousMap.id (A ⊕ B)) :=
    { toFun := fun p ↦ Sum.elim (fun a ↦ Sum.inl (HA.symm (p.1, a)))
        (fun b ↦ Sum.inr (HB.symm (p.1, b))) p.2
      continuous_toFun := by
        have hg' : Continuous (Sum.elim (Sum.inl ∘ HA.symm) (Sum.inr ∘ HB.symm)) :=
          (continuous_inl.comp HA.symm.continuous).sumElim
            (continuous_inr.comp HB.symm.continuous)
        have heq' : (fun p : unitInterval × (A ⊕ B) ↦
            Sum.elim (fun a ↦ Sum.inl (HA.symm (p.1, a)))
              (fun b ↦ Sum.inr (HB.symm (p.1, b))) p.2) =
            Sum.elim (Sum.inl ∘ HA.symm) (Sum.inr ∘ HB.symm) ∘
              (Homeomorph.prodSumDistrib (X := unitInterval) (Y := A) (Z := B)) := by
          ext ⟨t, x⟩; rcases x with a | b <;> rfl
        rw [heq']
        exact hg'.comp (Homeomorph.prodSumDistrib (X := unitInterval) (Y := A) (Z := B)).continuous
      map_zero_left := fun x ↦ by
        rcases x with a | b
        · change Sum.inl (HA.symm (0, a)) = Sum.inl a₀
          rw [HA.symm.apply_zero]; rfl
        · change Sum.inr (HB.symm (0, b)) = Sum.inr b₀
          rw [HB.symm.apply_zero]; rfl
      map_one_left := fun x ↦ by
        rcases x with a | b
        · change Sum.inl (HA.symm (1, a)) = Sum.inl a
          rw [HA.symm.apply_one]; rfl
        · change Sum.inr (HB.symm (1, b)) = Sum.inr b
          rw [HB.symm.apply_one]; rfl }
  exact ⟨{ toFun := toF, invFun := invF, left_inv := ⟨H'⟩, right_inv := hR ▸ .refl _ }⟩

/-- Identification `Bool ≃ₜ nSphereWedge 1 0` (the single `0`-sphere `S⁰`). -/
def boolHomeomorphSphereZero : Bool ≃ₜ nSphereWedge 1 0 :=
  let eBFin : Bool ≃ₜ Fin 2 :=
    ⟨⟨fun b ↦ if b then 1 else 0, fun i ↦ decide (i = 1),
      fun b ↦ by cases b <;> decide, fun i ↦ by fin_cases i <;> decide⟩,
      continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  eBFin.trans (nSphereWedge_sphereZero_homeomorph 1).symm

private lemma joinPow_punit_contractible :
    ∀ {m : ℕ}, 1 ≤ m → ContractibleSpace (TopJoin.joinPow PUnit.{1} m)
  | 0, hm => by omega
  | 1, _ =>
    let _ : Subsingleton PUnit.{1} := inferInstance
    let _ : Nonempty PUnit.{1} := inferInstance
    ⟨⟨{ toFun := ContinuousMap.const _ PUnit.unit
        invFun := ContinuousMap.const _ PUnit.unit
        left_inv := .refl _
        right_inv := .refl _ }⟩⟩
  | m + 2, _ => by
    change ContractibleSpace (TopJoin (TopJoin.joinPow PUnit.{1} (m + 1)) PUnit.{1})
    exact TopJoin.contractibleSpace_punit_right _

/-- The independence complex of the 4-cycle `C₄` has geometric realization homotopy equivalent to
`S⁰` (`nSphereWedge 1 0`). -/
theorem cycle4_indepComplex_homotopyEquiv :
    Nonempty (AbstractSimplicialComplex.Realization
      (SimpleGraph.cycleGraph 4).indepComplex ≃ₕ nSphereWedge 1 0) := by
  let _ : CWComplex (univ : Set PUnit.{1}) := CWComplex.ofDiscreteTopology
  have _ : RelCWComplex.Finite (univ : Set PUnit.{1}) :=
    TauCeti.finite_univ_of_discreteTopology
  have hC4 : (SimpleGraph.cycleGraph 4).indepComplex.toPreAbstractSimplicialComplex =
      simplex ({0, 2} : Finset (Fin 4)) ⊔ simplex ({1, 3} : Finset (Fin 4)) :=
        SetLike.ext fun σ ↦ by
    simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_indepComplex_iff, mem_sup, mem_simplex, SimpleGraph.IsIndepSet,
      Set.Pairwise, Finset.mem_coe, SimpleGraph.cycleGraph_adj]
    decide +revert
  let eReal :=
    (SimpleGraph.cycleGraph 4).indepComplex.realizationHomeomorphPolyhedralJoinEmpty.trans
      (Homeomorph.setCongr ((IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex
        (X := fun _ : Fin 4 ↦ PUnit.{1}) _).symm.trans (congrArg SetLike.coe (congrArg
          (IndexedTopJoin.polyhedralJoinEmptySubcomplex · (fun _ : Fin 4 ↦ PUnit.{1})) hC4))))
  let eSup := polyhedralJoinEmptySubcomplex_sup_homeomorph
    (L₁ := simplex ({0, 2} : Finset (Fin 4))) (L₂ := simplex ({1, 3} : Finset (Fin 4)))
    (X := fun _ : Fin 4 ↦ PUnit.{1})
    (by rw [vertices_simplex, vertices_simplex]; exact Set.disjoint_iff_forall_ne.2 (by decide))
  let e02 := ((splittingTerm_simplex_homeomorph ({0, 2} : Finset (Fin 4))
    (fun _ : Fin 4 ↦ PUnit.{1})).trans
    (splittingTerm_homeomorph_iterSuspension_joinPow PUnit.{1} 0 _)).trans
    (TopJoin.iterSuspensionHomeomorphCongr Homeomorph.ulift 0)
  let e13 := ((splittingTerm_simplex_homeomorph ({1, 3} : Finset (Fin 4))
    (fun _ : Fin 4 ↦ PUnit.{1})).trans
    (splittingTerm_homeomorph_iterSuspension_joinPow PUnit.{1} 0 _)).trans
    (TopJoin.iterSuspensionHomeomorphCongr Homeomorph.ulift 0)
  have hcard02 : (∑ i : Fin 4, if i ∈ ({0, 2} : Finset (Fin 4)) then 1 else 0) = 2 := by decide
  have hcard13 : (∑ i : Fin 4, if i ∈ ({1, 3} : Finset (Fin 4)) then 1 else 0) = 2 := by decide
  have _ : ContractibleSpace (TopJoin.iterSuspension 0 (TopJoin.joinPow PUnit.{1}
      (∑ i : Fin 4, if i ∈ ({0, 2} : Finset (Fin 4)) then 1 else 0))) := by
    rw [hcard02]; change ContractibleSpace (TopJoin.joinPow PUnit.{1} 2)
    exact joinPow_punit_contractible (by omega)
  have _ : ContractibleSpace (TopJoin.iterSuspension 0 (TopJoin.joinPow PUnit.{1}
      (∑ i : Fin 4, if i ∈ ({1, 3} : Finset (Fin 4)) then 1 else 0))) := by
    rw [hcard13]; change ContractibleSpace (TopJoin.joinPow PUnit.{1} 2)
    exact joinPow_punit_contractible (by omega)
  obtain ⟨eBool⟩ := sum_homotopyEquiv_bool_of_contractible
    (A := TopJoin.iterSuspension 0 (TopJoin.joinPow PUnit.{1}
      (∑ i : Fin 4, if i ∈ ({0, 2} : Finset (Fin 4)) then 1 else 0)))
    (B := TopJoin.iterSuspension 0 (TopJoin.joinPow PUnit.{1}
      (∑ i : Fin 4, if i ∈ ({1, 3} : Finset (Fin 4)) then 1 else 0)))
  exact ⟨((eReal.trans (eSup.trans (Homeomorph.sumCongr e02 e13))).toHomotopyEquiv.trans
    eBool).trans boolHomeomorphSphereZero.toHomotopyEquiv⟩

end RealizationAndWitnessHelpers

/-! ### 2. Theorem 1.2: Independence Complexes of Lexicographic Products over Forests -/

section Theorem12

/-- Counterexample to Theorem 1.2 (`\label{forest wedge of spheres}`, `L159-164`):
taking `G = (⊥ : SimpleGraph Empty)` and `H = (⊤ : SimpleGraph (Fin 2))`, `G` is a forest with no
vertex adjacent to all others and `|I(H)| ≃ₜ nSphereWedge 1 0` is a wedge of spheres, yet
`|I(G[H])|` is empty and hence not homotopy equivalent to any wedge sum of spheres. -/
theorem theorem_1_2_empty_forest_counterexample :
    let G : SimpleGraph Empty := ⊥
    let H : SimpleGraph (Fin 2) := ⊤
    G.IsAcyclic ∧ (¬ ∃ u : Empty, ∀ v : Empty, v ≠ u → G.Adj u v) ∧
      IsWedgeOfSpheres (AbstractSimplicialComplex.Realization H.indepComplex) ∧
      IsEmpty (AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex) ∧
      ¬ IsWedgeOfSpheres (AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex) := by
  intro G H
  have hH_top : H.indepComplex = (⊥ : AbstractSimplicialComplex (Fin 2)) :=
    SimpleGraph.indepComplex_top
  let eH : AbstractSimplicialComplex.Realization H.indepComplex ≃ₜ nSphereWedge 1 0 :=
    (Eq.rec (motive := fun K _ ↦ AbstractSimplicialComplex.Realization H.indepComplex ≃ₜ
      AbstractSimplicialComplex.Realization K) (Homeomorph.refl _) hH_top |>.trans
      AbstractSimplicialComplex.realizationBotHomeomorph).trans
      (nSphereWedge_sphereZero_homeomorph 1).symm
  have hH_w : IsWedgeOfSpheres (AbstractSimplicialComplex.Realization H.indepComplex) :=
    isWedgeOfSpheres_of_homotopyEquiv eH.symm.toHomotopyEquiv (isWedgeOfSpheres_nSphereWedge 1 0)
  have hGH_bot : (G.lexProd H).indepComplex = (⊥ : AbstractSimplicialComplex (Empty × Fin 2)) :=
    eq_bot_iff.2 fun σ hσ ↦ by
      obtain ⟨⟨u, _⟩, _⟩ := (SimpleGraph.mem_indepComplex_iff.1 hσ).1
      exact u.elim
  have hEmpty : IsEmpty (AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex) :=
    ⟨fun x ↦ by
      let eB : AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex ≃ₜ
          Empty × Fin 2 :=
        (Eq.rec (motive := fun K _ ↦
          AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex ≃ₜ
          AbstractSimplicialComplex.Realization K) (Homeomorph.refl _) hGH_bot).trans
          (AbstractSimplicialComplex.realizationBotHomeomorph (ι := Empty × Fin 2))
      exact (eB x).1.elim⟩
  refine ⟨SimpleGraph.isAcyclic_bot, fun ⟨u, _⟩ ↦ u.elim, hH_w, hEmpty, fun hW ↦ ?_⟩
  obtain ⟨α, _, d, ⟨e⟩⟩ := hW
  exact hEmpty.false (e.invFun (TauCeti.WedgeSum.base _))

/-- Theorem 1.2 (repaired with `[Nonempty V]`, `L159-164`,
`L1018-1027`): if `G` is a nonempty finite forest having no vertex adjacent to all other vertices
and `|I(H)|` is homotopy equivalent to a wedge sum of spheres, then `|I(G[H])|` is homotopy
equivalent to a wedge sum of spheres. -/
theorem theorem_1_2_forest_wedge_of_spheres {V : Type w} {W : Type v}
    [Nonempty V] [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) (hno : ¬ ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v)
    (hH : IsWedgeOfSpheres (AbstractSimplicialComplex.Realization H.indepComplex)) :
    IsWedgeOfSpheres (AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  obtain ⟨αH, _, dH, ⟨eH⟩⟩ := hH
  have _ : Nonempty (AbstractSimplicialComplex.Realization H.indepComplex) :=
    ⟨eH.invFun (TauCeti.WedgeSum.base _)⟩
  have hsvd : IsSVertexDecomposable G.indepComplex.toPreAbstractSimplicialComplex :=
    theorem_3_2_forest_s_vertex_decomposable hG
  let K := G.indepComplex.toPreAbstractSimplicialComplex
  have hne : K ≠ ⊥ := fun hbot ↦ by
    let v₀ := Classical.arbitrary V
    have hv₀ : ({v₀} : Finset V) ∈ K := G.indepComplex.singleton_mem v₀
    rw [hbot] at hv₀
    exact hv₀
  have hconn : K.IsConnected := by
    by_contra hnc
    obtain ⟨u, _, w, _, hKeq, hdis⟩ := prop_3_4_non_connected hne hsvd hnc
    apply hno
    refine ⟨u, fun v hvu ↦ ?_⟩
    by_contra hnadj
    have huv_mem : ({u, v} : Finset V) ∈ K := by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        SimpleGraph.mem_indepComplex_iff]
      refine ⟨Finset.insert_nonempty u {v}, fun a ha b hb hab hadj ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hnadj hadj
      · exact hnadj hadj.symm
      · exact hab rfl
    rw [hKeq, mem_sup] at huv_mem
    rcases huv_mem with hcw | hsimp
    · exact (Set.disjoint_right.1 hdis (Set.mem_singleton u))
        (mem_vertices_of_mem hcw (Finset.mem_insert_self u {v}))
    · exact hvu (Finset.mem_singleton.1 ((mem_simplex.1 hsimp).2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))))
  have hntV : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hno ⟨Classical.arbitrary V, fun v hv ↦ (hv (Subsingleton.elim v _)).elim⟩
  have hV_eq : K.vertices = Set.univ := by
    ext v; simp only [mem_vertices, Set.mem_univ, iff_true]
    exact G.indepComplex.singleton_mem v
  have htwo_card : 2 ≤ K.vertices.ncard := by
    rw [hV_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  let X := AbstractSimplicialComplex.Realization H.indepComplex
  let _ : CWComplex (univ : Set X) := realizationCWComplexUniv H.indepComplex
  have _ : RelCWComplex.Finite (univ : Set X) := realizationFiniteCW H.indepComplex
  have _ : CompactSpace X :=
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set X)))
  obtain ⟨α, _, _, r, k, pt, hpt, hone, htwo, ⟨eSplit⟩⟩ :=
    theorem_1_1_s_vertex_decomposable_splitting hconn hne hsvd (fun _ : V ↦ X)
  have _ (a : α) : PathConnectedSpace (splittingTerm (fun _ : V ↦ X) (r a) (k a)) :=
    splittingTerm_pathConnectedSpace (htwo htwo_card a)
  have hW : IsWedgeOfSpheres (TauCeti.WedgeSum pt) :=
    isWedgeOfSpheres_wedgeSum pt
      (fun a ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hpt a))
      fun a ↦ isWedgeOfSpheres_splittingTerm ⟨αH, inferInstance, dH, ⟨eH⟩⟩ (r a) (k a) (hone a)
  let eReal := (lexicographic_polyhedral_join_realization (G := G) (H := H)).trans
    (Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex (X := fun _ : V ↦ X)
      K).symm)
  exact isWedgeOfSpheres_of_homotopyEquiv (eReal.toHomotopyEquiv.trans eSplit).symm hW

/-- Non-vacuity witness for Theorem 1.2 on `G = pathGraph 4` and `H = cycleGraph 4`: `G` is a
nonempty finite forest with no universal vertex, `|I(H)| ≃ₕ S⁰` is a wedge of spheres, and
`theorem_1_2_forest_wedge_of_spheres` proves `|I(L_4[C_4])|` is a wedge sum of spheres. -/
theorem theorem_1_2_witness :
    let G := SimpleGraph.pathGraph 4
    let H := SimpleGraph.cycleGraph 4
    G.IsAcyclic ∧ (¬ ∃ u : Fin 4, ∀ v : Fin 4, v ≠ u → G.Adj u v) ∧
      IsWedgeOfSpheres (AbstractSimplicialComplex.Realization H.indepComplex) ∧
      IsWedgeOfSpheres (AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex) := by
  intro G H
  have hG : G.IsAcyclic := SimpleGraph.isAcyclic_pathGraph 4
  have hno : ¬ ∃ u : Fin 4, ∀ v : Fin 4, v ≠ u → G.Adj u v := by
    rintro ⟨u, hu⟩
    fin_cases u
    · exact absurd (hu 2 (by decide)) (by simp [G, SimpleGraph.pathGraph_adj])
    · exact absurd (hu 3 (by decide)) (by simp [G, SimpleGraph.pathGraph_adj])
    · exact absurd (hu 0 (by decide)) (by simp [G, SimpleGraph.pathGraph_adj])
    · exact absurd (hu 0 (by decide)) (by simp [G, SimpleGraph.pathGraph_adj])
  obtain ⟨eC4⟩ := cycle4_indepComplex_homotopyEquiv
  have hH : IsWedgeOfSpheres (AbstractSimplicialComplex.Realization H.indepComplex) :=
    isWedgeOfSpheres_of_homotopyEquiv eC4.symm (isWedgeOfSpheres_nSphereWedge 1 0)
  exact ⟨hG, hno, hH, theorem_1_2_forest_wedge_of_spheres hG hno hH⟩

end Theorem12

/-! ### 3. Theorem 1.4: Explicit Formula for Lexicographic Products over Paths -/

section Theorem14

/-- Sphere multiplicity `∑_{p ≥ 0} n^p * binom(p+1, 3(d - pk + 1) - m) * binom(d - pk + 1, p)`
in Theorem 1.4 (`\label{line theorem}`, `L196`). -/
@[expose] def lineCoeff (m n k d : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (d + 2),
    n ^ p * zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) *
      zChoose ((d : ℤ) - (p : ℤ) * k + 1) p

/-- Definitional formula for `lineCoeff`. -/
theorem lineCoeff_def (m n k d : ℕ) :
    lineCoeff m n k d = ∑ p ∈ Finset.range (d + 2),
      n ^ p * zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) *
        zChoose ((d : ℤ) - (p : ℤ) * k + 1) p := rfl

private lemma lineCoeff_term_eq_zero_of_le {m n k d p : ℕ} (hp : d + 2 ≤ p) :
    n ^ p * zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) *
      zChoose ((d : ℤ) - (p : ℤ) * k + 1) p = 0 := by
  have hpk : (0 : ℤ) ≤ (p : ℤ) * k := by positivity
  have hlt : (d : ℤ) - (p : ℤ) * k + 1 < (p : ℤ) := by omega
  rw [zChoose_of_lt hlt, mul_zero]

private lemma lineCoeff_term_eq_zero_of_gt_m {m n k d p : ℕ} (hm : 4 ≤ m) (hp : m + 2 ≤ p) :
    n ^ p * zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) *
      zChoose ((d : ℤ) - (p : ℤ) * k + 1) p = 0 := by
  by_contra h0
  have h1 : 0 < zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) :=
    Nat.pos_of_ne_zero fun h ↦ h0 (by simp [h])
  have h2 : 0 < zChoose ((d : ℤ) - (p : ℤ) * k + 1) p :=
    Nat.pos_of_ne_zero fun h ↦ h0 (by simp [h])
  have hb1 := bounds_of_zChoose_pos h1
  have hb2 := bounds_of_zChoose_pos h2
  omega

/-- For `m ≥ 4`, the `0`-sphere multiplicity `lineCoeff m n k 0` always vanishes. -/
theorem lineCoeff_zero {m : ℕ} (hm : 4 ≤ m) (n k : ℕ) : lineCoeff m n k 0 = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp2 : p < 2 := Finset.mem_range.1 hp
  have hpk : (0 : ℤ) ≤ (p : ℤ) * k := by positivity
  rw [zChoose_of_neg (p := (p : ℤ) + 1) (by omega), mul_zero, zero_mul]

/-- For `m ≥ 4`, `lineCoeff m n k d = 0` whenever `m * (k + 1) + 1 ≤ d`. -/
theorem lineCoeff_eq_zero_of_le {m n k d : ℕ} (hm : 4 ≤ m) (hd : m * (k + 1) + 1 ≤ d) :
    lineCoeff m n k d = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_contra h0
  have h1 : 0 < zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) :=
    Nat.pos_of_ne_zero fun h ↦ h0 (by simp [h])
  have h2 : 0 < zChoose ((d : ℤ) - (p : ℤ) * k + 1) p :=
    Nat.pos_of_ne_zero fun h ↦ h0 (by simp [h])
  have hb1 := bounds_of_zChoose_pos h1
  have hb2 := bounds_of_zChoose_pos h2
  have hpm : p ≤ m := by omega
  have hmul : (p : ℤ) * k ≤ (m : ℤ) * k :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hpm) (Int.natCast_nonneg k)
  have hmk : ((m * (k + 1) : ℕ) : ℤ) = (m : ℤ) * k + m := by push_cast; ring
  omega

private lemma pathCoeff_lineCoeff_term {m n k d p : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) :
    ∑ r ∈ Finset.range (m + 2), pathCoeff m p r *
        (if p * (k + 1) + r - 1 = d then n ^ p else 0) =
      n ^ p * zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) *
        zChoose ((d : ℤ) - (p : ℤ) * k + 1) p := by
  have hpk_le : p * (k + 1) ≤ d + 1 ∨ d + 1 < p * (k + 1) := le_or_gt _ _
  have hpkZ : ((p * (k + 1) : ℕ) : ℤ) = (p : ℤ) * k + p := by push_cast; ring
  rcases hpk_le with hle | hgt
  · let r₀ := d + 1 - p * (k + 1)
    have hr₀_eq : (r₀ : ℤ) = ((d : ℤ) - (p : ℤ) * k + 1) - p := by omega
    have hsum_single :
        ∑ r ∈ Finset.range (m + 2), pathCoeff m p r *
            (if p * (k + 1) + r - 1 = d then n ^ p else 0) =
          if r₀ < m + 2 then pathCoeff m p r₀ * n ^ p else 0 := by
      by_cases hr₀ : r₀ < m + 2
      · rw [ite_eq_left hr₀, Finset.sum_eq_single r₀]
        · have heq : p * (k + 1) + r₀ - 1 = d := by omega
          rw [ite_eq_left heq]
        · intro r _ hne
          by_cases heq : p * (k + 1) + r - 1 = d
          · by_cases hpos : pathCoeff m p r = 0
            · simp [hpos]
            · have hbd := bounds_of_pathCoeff_pos (Nat.pos_of_ne_zero hpos)
              have h2pr : 2 ≤ p + r := by omega
              exfalso; apply hne; omega
          · simp [heq]
        · intro hmem; exfalso; exact hmem (Finset.mem_range.2 hr₀)
      · rw [ite_eq_right hr₀]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrm := Finset.mem_range.1 hr
        by_cases heq : p * (k + 1) + r - 1 = d
        · by_cases hpos : pathCoeff m p r = 0
          · simp [hpos]
          · have hbd := bounds_of_pathCoeff_pos (Nat.pos_of_ne_zero hpos)
            exfalso; omega
        · simp [heq]
    rw [hsum_single]
    by_cases hr₀ : r₀ < m + 2
    · rw [ite_eq_left hr₀]
      rw [pathCoeff_def, mul_right_comm, mul_comm (zChoose _ _) (n ^ p)]
      have hq : 0 ≤ (d : ℤ) - (p : ℤ) * k + 1 := by omega
      have hsym1 : zChoose ((p : ℤ) + 1) ((m : ℤ) - 2 * p - 3 * r₀ + 1) =
          zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) := by
        rw [zChoose_symm (by omega)]
        congr 1; omega
      have hsym2 : (Nat.choose (p + r₀) r₀ : ℕ) = zChoose ((d : ℤ) - (p : ℤ) * k + 1) p := by
        have hpr : (p + r₀ : ℕ) = ((d : ℤ) - (p : ℤ) * k + 1).toNat := by omega
        rw [← zChoose_nat (p + r₀) r₀, hpr]
        have hsub : ((((d : ℤ) - (p : ℤ) * k + 1).toNat : ℤ) - (r₀ : ℤ)) = (p : ℤ) := by omega
        rw [zChoose_symm (by omega), Int.ofNat_sub (by omega)]
        have : (((d : ℤ) - (p : ℤ) * k + 1).toNat : ℤ) = (d : ℤ) - (p : ℤ) * k + 1 := by omega
        rw [this]; congr 1; omega
      rw [hsym1, hsym2]
    · rw [ite_eq_right hr₀]
      have hlt : (p : ℤ) + 1 < 3 * ((d : ℤ) - (p : ℤ) * k + 1) - m := by omega
      rw [zChoose_of_lt hlt, mul_zero, zero_mul]
  · have hzero : ∑ r ∈ Finset.range (m + 2), pathCoeff m p r *
        (if p * (k + 1) + r - 1 = d then n ^ p else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : p * (k + 1) + r - 1 ≠ d := by omega
      simp [hne]
    have hlt : (d : ℤ) - (p : ℤ) * k + 1 < (p : ℤ) := by omega
    rw [hzero, zChoose_of_lt hlt, mul_zero]

private lemma card_path_fiber_eq_lineCoeff {m n k d : ℕ} (hm : 4 ≤ m) :
    Fintype.card {q : (Σ i : PathWedgeIdx m, Fin (n ^ i.1.1.1)) //
      q.1.1.1.1 * (k + 1) + q.1.1.2.1 - 1 = d} = lineCoeff m n k d := by
  let Q := Σ i : PathWedgeIdx m, Fin (n ^ i.1.1.1)
  rw [Fintype.card_subtype, Finset.card_filter]
  change ∑ q : Q, (if q.1.1.1.1 * (k + 1) + q.1.1.2.1 - 1 = d then 1 else 0) = lineCoeff m n k d
  rw [Fintype.sum_sigma]
  have hterm : ∀ i : PathWedgeIdx m,
      ∑ _ : Fin (n ^ i.1.1.1), (if i.1.1.1 * (k + 1) + i.1.2.1 - 1 = d then 1 else 0) =
        if i.1.1.1 * (k + 1) + i.1.2.1 - 1 = d then n ^ i.1.1.1 else 0 := fun i ↦ by
    split_ifs <;> simp
  simp_rw [hterm]
  change ∑ i : (Σ p : Fin (m + 2) × Fin (m + 2), Fin (pathCoeff m p.1 p.2)),
    (if i.1.1.1 * (k + 1) + i.1.2.1 - 1 = d then n ^ i.1.1.1 else 0) = lineCoeff m n k d
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun p ↦ ∑ r : Fin (m + 2),
    pathCoeff m p r * (if p * (k + 1) + r.1 - 1 = d then n ^ p else 0)) (m + 2)]
  rw [Finset.sum_congr rfl fun p _ ↦ Fin.sum_univ_eq_sum_range
    (fun r ↦ pathCoeff m p r * (if p * (k + 1) + r - 1 = d then n ^ p else 0)) (m + 2)]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [lineCoeff_zero hm]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hpc : pathCoeff m p r = 0
    · simp [hpc]
    · have hbd := bounds_of_pathCoeff_pos (Nat.pos_of_ne_zero hpc)
      have hpk1 : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (by omega)
      have hne : p * (k + 1) + r - 1 ≠ 0 := by omega
      simp [hne]
  · let M := d + m + 2
    have hM1 : m + 2 ≤ M := by omega
    have hM2 : d + 2 ≤ M := by omega
    have hL : ∑ p ∈ Finset.range (m + 2), ∑ r ∈ Finset.range (m + 2),
          pathCoeff m p r * (if p * (k + 1) + r - 1 = d then n ^ p else 0) =
        ∑ p ∈ Finset.range M, ∑ r ∈ Finset.range (m + 2),
          pathCoeff m p r * (if p * (k + 1) + r - 1 = d then n ^ p else 0) :=
      Finset.sum_subset (Finset.range_mono hM1) fun p _ hp ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp only [Finset.mem_range, not_lt] at hp
        by_cases hpc : pathCoeff m p r = 0
        · simp [hpc]
        · have := bounds_of_pathCoeff_pos (Nat.pos_of_ne_zero hpc); exfalso; omega
    have hR : lineCoeff m n k d = ∑ p ∈ Finset.range M,
        n ^ p * zChoose ((p : ℤ) + 1) (3 * ((d : ℤ) - (p : ℤ) * k + 1) - m) *
          zChoose ((d : ℤ) - (p : ℤ) * k + 1) p :=
      Finset.sum_subset (Finset.range_mono hM2) fun p _ hp ↦ by
        simp only [Finset.mem_range, not_lt] at hp
        exact lineCoeff_term_eq_zero_of_le hp
    rw [hL, hR]
    exact Finset.sum_congr rfl fun p _ ↦ pathCoeff_lineCoeff_term hm hd

private lemma iterSuspensionHomotopyEquivCross {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    ∀ s : ℕ, Nonempty (TopJoin.iterSuspension s A ≃ₕ TopJoin.iterSuspension s B)
  | 0 => ⟨e⟩
  | s + 1 =>
    let ⟨ih⟩ := iterSuspensionHomotopyEquivCross e s
    ⟨ih.unreducedSuspensionCongr⟩

private lemma joinPowHomotopyEquivCross {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) :
    ∀ p : ℕ, Nonempty (TopJoin.joinPow A p ≃ₕ TopJoin.joinPow B p)
  | 0 =>
    let _ : IsEmpty (TopJoin.joinPow A 0) := inferInstanceAs (IsEmpty PEmpty.{u + 1})
    let _ : IsEmpty (TopJoin.joinPow B 0) := inferInstanceAs (IsEmpty PEmpty.{v + 1})
    let _ : DiscreteTopology (TopJoin.joinPow A 0) :=
      inferInstanceAs (DiscreteTopology PEmpty.{u + 1})
    let _ : DiscreteTopology (TopJoin.joinPow B 0) :=
      inferInstanceAs (DiscreteTopology PEmpty.{v + 1})
    ⟨Homeomorph.toHomotopyEquiv
      ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩⟩
  | 1 => ⟨e⟩
  | p + 2 =>
    let ⟨ih⟩ := joinPowHomotopyEquivCross e (p + 1)
    let eA : TopJoin.joinPow A (p + 2) ≃ₜ TopJoin (TopJoin.joinPow A (p + 1)) A :=
      TopJoin.joinPowSuccHomeomorph A (p + 1)
    let eB : TopJoin.joinPow B (p + 2) ≃ₜ TopJoin (TopJoin.joinPow B (p + 1)) B :=
      TopJoin.joinPowSuccHomeomorph B (p + 1)
    let l1 : TopJoin (TopJoin.joinPow A (p + 1)) A ≃ₜ
        TopJoin (ULift.{v} (TopJoin.joinPow A (p + 1))) (ULift.{v} A) :=
      TopJoin.congrHomeomorph Homeomorph.ulift.symm Homeomorph.ulift.symm
    let l2 : TopJoin (ULift.{v} (TopJoin.joinPow A (p + 1))) (ULift.{v} A) ≃ₕ
        TopJoin (ULift.{u} (TopJoin.joinPow B (p + 1))) (ULift.{u} B) :=
      TopJoin.homotopyEquivCongr
        ((Homeomorph.ulift.toHomotopyEquiv.trans ih).trans Homeomorph.ulift.symm.toHomotopyEquiv)
        ((Homeomorph.ulift.toHomotopyEquiv.trans e).trans Homeomorph.ulift.symm.toHomotopyEquiv)
    let l3 : TopJoin (ULift.{u} (TopJoin.joinPow B (p + 1))) (ULift.{u} B) ≃ₜ
        TopJoin (TopJoin.joinPow B (p + 1)) B :=
      TopJoin.congrHomeomorph Homeomorph.ulift Homeomorph.ulift
    ⟨(eA.toHomotopyEquiv.trans ((l1.toHomotopyEquiv.trans l2).trans l3.toHomotopyEquiv)).trans
      eB.symm.toHomotopyEquiv⟩

private def sphereCastLine {m n : ℕ} (h : m = n) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  h ▸ Homeomorph.refl _

private lemma sphereCastLine_apply_sphereBase {m n : ℕ} (h : m = n) :
    sphereCastLine h (sphereBase m) = sphereBase n := by
  subst h; rfl

/-- Theorem 1.4 (`m = 1`, `L193`, `L1035`). -/
theorem theorem_1_4_line_one {W : Type*} [Finite W] {H : SimpleGraph W} {n k : ℕ}
    (hH : Nonempty (AbstractSimplicialComplex.Realization H.indepComplex ≃ₕ nSphereWedge n k)) :
    Nonempty (AbstractSimplicialComplex.Realization
      ((SimpleGraph.pathGraph 1).lexProd H).indepComplex ≃ₕ nSphereWedge n k) := by
  let X := AbstractSimplicialComplex.Realization H.indepComplex
  let _ : CWComplex (univ : Set X) := realizationCWComplexUniv H.indepComplex
  have _ : RelCWComplex.Finite (univ : Set X) := realizationFiniteCW H.indepComplex
  obtain ⟨⟨e1⟩, _, _⟩ := theorem_1_3_path_small X
  obtain ⟨eH⟩ := hH
  let eReal := (lexicographic_polyhedral_join_realization (G := SimpleGraph.pathGraph 1)
    (H := H)).trans (Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex
      (X := fun _ : Fin 1 ↦ X) _).symm)
  exact ⟨(eReal.trans e1).toHomotopyEquiv.trans eH⟩

/-- Theorem 1.4 (`m = 2`, `L194`, `L1036`). -/
theorem theorem_1_4_line_two {W : Type*} [Finite W] {H : SimpleGraph W} {n k : ℕ}
    (hH : Nonempty (AbstractSimplicialComplex.Realization H.indepComplex ≃ₕ nSphereWedge n k)) :
    Nonempty (AbstractSimplicialComplex.Realization
      ((SimpleGraph.pathGraph 2).lexProd H).indepComplex ≃ₕ
      nSphereWedge n k ⊕ nSphereWedge n k) := by
  let X := AbstractSimplicialComplex.Realization H.indepComplex
  let _ : CWComplex (univ : Set X) := realizationCWComplexUniv H.indepComplex
  have _ : RelCWComplex.Finite (univ : Set X) := realizationFiniteCW H.indepComplex
  obtain ⟨_, ⟨e2⟩, _⟩ := theorem_1_3_path_small X
  obtain ⟨eH⟩ := hH
  let eReal := (lexicographic_polyhedral_join_realization (G := SimpleGraph.pathGraph 2)
    (H := H)).trans (Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex
      (X := fun _ : Fin 2 ↦ X) _).symm)
  let eSum : X ⊕ X ≃ₕ nSphereWedge n k ⊕ nSphereWedge n k :=
    { toFun := ⟨Sum.map eH.toFun eH.toFun, eH.toFun.continuous.sumMap eH.toFun.continuous⟩
      invFun := ⟨Sum.map eH.invFun eH.invFun, eH.invFun.continuous.sumMap eH.invFun.continuous⟩
      left_inv := ⟨{
        toFun := fun p ↦ Sum.elim (fun a ↦ Sum.inl (eH.left_inv.some (p.1, a)))
          (fun b ↦ Sum.inr (eH.left_inv.some (p.1, b))) p.2
        continuous_toFun := by
          have hg : Continuous (Sum.elim (Sum.inl ∘ eH.left_inv.some)
              (Sum.inr ∘ eH.left_inv.some)) :=
            (continuous_inl.comp eH.left_inv.some.continuous).sumElim
              (continuous_inr.comp eH.left_inv.some.continuous)
          have heq : (fun p : unitInterval × (X ⊕ X) ↦
              Sum.elim (fun a ↦ Sum.inl (eH.left_inv.some (p.1, a)))
                (fun b ↦ Sum.inr (eH.left_inv.some (p.1, b))) p.2) =
              Sum.elim (Sum.inl ∘ eH.left_inv.some) (Sum.inr ∘ eH.left_inv.some) ∘
                (Homeomorph.prodSumDistrib (X := unitInterval) (Y := X) (Z := X)) := by
            ext ⟨t, x⟩; rcases x with a | b <;> rfl
          rw [heq]
          exact hg.comp
            (Homeomorph.prodSumDistrib (X := unitInterval) (Y := X) (Z := X)).continuous
        map_zero_left := fun x ↦ by
          rcases x with a | b <;> simp [eH.left_inv.some.apply_zero]
        map_one_left := fun x ↦ by
          rcases x with a | b <;> simp [eH.left_inv.some.apply_one] }⟩
      right_inv := ⟨{
        toFun := fun p ↦ Sum.elim (fun a ↦ Sum.inl (eH.right_inv.some (p.1, a)))
          (fun b ↦ Sum.inr (eH.right_inv.some (p.1, b))) p.2
        continuous_toFun := by
          have hg : Continuous (Sum.elim (Sum.inl ∘ eH.right_inv.some)
              (Sum.inr ∘ eH.right_inv.some)) :=
            (continuous_inl.comp eH.right_inv.some.continuous).sumElim
              (continuous_inr.comp eH.right_inv.some.continuous)
          have heq : (fun p : unitInterval × (nSphereWedge n k ⊕ nSphereWedge n k) ↦
              Sum.elim (fun a ↦ Sum.inl (eH.right_inv.some (p.1, a)))
                (fun b ↦ Sum.inr (eH.right_inv.some (p.1, b))) p.2) =
              Sum.elim (Sum.inl ∘ eH.right_inv.some) (Sum.inr ∘ eH.right_inv.some) ∘
                (Homeomorph.prodSumDistrib (X := unitInterval) (Y := nSphereWedge n k)
                  (Z := nSphereWedge n k)) := by
            ext ⟨t, x⟩; rcases x with a | b <;> rfl
          rw [heq]
          exact hg.comp (Homeomorph.prodSumDistrib (X := unitInterval)
            (Y := nSphereWedge n k) (Z := nSphereWedge n k)).continuous
        map_zero_left := fun x ↦ by
          rcases x with a | b <;> simp [eH.right_inv.some.apply_zero]
        map_one_left := fun x ↦ by
          rcases x with a | b <;> simp [eH.right_inv.some.apply_one] }⟩ }
  exact ⟨(eReal.trans e2).toHomotopyEquiv.trans eSum⟩

/-- Theorem 1.4 (`m = 3`, `L195`, `L1037`). -/
theorem theorem_1_4_line_three {W : Type*} [Finite W] {H : SimpleGraph W} {n k : ℕ}
    (hH : Nonempty (AbstractSimplicialComplex.Realization H.indepComplex ≃ₕ nSphereWedge n k)) :
    Nonempty (AbstractSimplicialComplex.Realization
      ((SimpleGraph.pathGraph 3).lexProd H).indepComplex ≃ₕ
      nSphereWedge (n ^ 2) (2 * k + 1) ⊕ nSphereWedge n k) := by
  let X := AbstractSimplicialComplex.Realization H.indepComplex
  let _ : CWComplex (univ : Set X) := realizationCWComplexUniv H.indepComplex
  have _ : RelCWComplex.Finite (univ : Set X) := realizationFiniteCW H.indepComplex
  obtain ⟨_, _, ⟨e3⟩⟩ := theorem_1_3_path_small X
  obtain ⟨eH⟩ := hH
  obtain ⟨eJ2⟩ := joinPow_nSphereWedge_homotopyEquiv (n := n) (k := k) (p := 2) (by omega)
  have hdim : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  let eL : TopJoin X X ≃ₕ nSphereWedge (n ^ 2) (2 * k + 1) :=
    ((TopJoin.homotopyEquivCongr eH eH).trans eJ2).trans
      ((show nSphereWedge (n ^ 2) (2 * (k + 1) - 1) ≃ₜ nSphereWedge (n ^ 2) (2 * k + 1) from
        hdim ▸ Homeomorph.refl _).toHomotopyEquiv)
  let eReal := (lexicographic_polyhedral_join_realization (G := SimpleGraph.pathGraph 3)
    (H := H)).trans (Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex
      (X := fun _ : Fin 3 ↦ X) _).symm)
  let eSum : TopJoin X X ⊕ X ≃ₕ nSphereWedge (n ^ 2) (2 * k + 1) ⊕ nSphereWedge n k :=
    { toFun := ⟨Sum.map eL.toFun eH.toFun, eL.toFun.continuous.sumMap eH.toFun.continuous⟩
      invFun := ⟨Sum.map eL.invFun eH.invFun, eL.invFun.continuous.sumMap eH.invFun.continuous⟩
      left_inv := ⟨{
        toFun := fun p ↦ Sum.elim (fun a ↦ Sum.inl (eL.left_inv.some (p.1, a)))
          (fun b ↦ Sum.inr (eH.left_inv.some (p.1, b))) p.2
        continuous_toFun := by
          have hg : Continuous (Sum.elim (Sum.inl ∘ eL.left_inv.some)
              (Sum.inr ∘ eH.left_inv.some)) :=
            (continuous_inl.comp eL.left_inv.some.continuous).sumElim
              (continuous_inr.comp eH.left_inv.some.continuous)
          have heq : (fun p : unitInterval × (TopJoin X X ⊕ X) ↦
              Sum.elim (fun a ↦ Sum.inl (eL.left_inv.some (p.1, a)))
                (fun b ↦ Sum.inr (eH.left_inv.some (p.1, b))) p.2) =
              Sum.elim (Sum.inl ∘ eL.left_inv.some) (Sum.inr ∘ eH.left_inv.some) ∘
                (Homeomorph.prodSumDistrib (X := unitInterval) (Y := TopJoin X X) (Z := X)) := by
            ext ⟨t, x⟩; rcases x with a | b <;> rfl
          rw [heq]
          exact hg.comp (Homeomorph.prodSumDistrib (X := unitInterval) (Y := TopJoin X X)
            (Z := X)).continuous
        map_zero_left := fun x ↦ by
          rcases x with a | b <;> simp [eL.left_inv.some.apply_zero, eH.left_inv.some.apply_zero]
        map_one_left := fun x ↦ by
          rcases x with a | b <;> simp [eL.left_inv.some.apply_one, eH.left_inv.some.apply_one] }⟩
      right_inv := ⟨{
        toFun := fun p ↦ Sum.elim (fun a ↦ Sum.inl (eL.right_inv.some (p.1, a)))
          (fun b ↦ Sum.inr (eH.right_inv.some (p.1, b))) p.2
        continuous_toFun := by
          have hg : Continuous (Sum.elim (Sum.inl ∘ eL.right_inv.some)
              (Sum.inr ∘ eH.right_inv.some)) :=
            (continuous_inl.comp eL.right_inv.some.continuous).sumElim
              (continuous_inr.comp eH.right_inv.some.continuous)
          have heq : (fun p : unitInterval × (nSphereWedge (n ^ 2) (2 * k + 1) ⊕ nSphereWedge n k) ↦
              Sum.elim (fun a ↦ Sum.inl (eL.right_inv.some (p.1, a)))
                (fun b ↦ Sum.inr (eH.right_inv.some (p.1, b))) p.2) =
              Sum.elim (Sum.inl ∘ eL.right_inv.some) (Sum.inr ∘ eH.right_inv.some) ∘
                (Homeomorph.prodSumDistrib (X := unitInterval)
                  (Y := nSphereWedge (n ^ 2) (2 * k + 1)) (Z := nSphereWedge n k)) := by
            ext ⟨t, x⟩; rcases x with a | b <;> rfl
          rw [heq]
          exact hg.comp (Homeomorph.prodSumDistrib (X := unitInterval)
            (Y := nSphereWedge (n ^ 2) (2 * k + 1)) (Z := nSphereWedge n k)).continuous
        map_zero_left := fun x ↦ by
          rcases x with a | b <;> simp [eL.right_inv.some.apply_zero, eH.right_inv.some.apply_zero]
        map_one_left := fun x ↦ by
          rcases x with a | b <;> simp [eL.right_inv.some.apply_one,
            eH.right_inv.some.apply_one] }⟩ }
  exact ⟨(eReal.trans e3).toHomotopyEquiv.trans eSum⟩

/-- Theorem 1.4 (`m ≥ 4`, `L196`, `L1038-1059`):
if `|I(H)| ≃ₕ ⋁_n S^k` (`n, k : ℕ`), then for any `m ≥ 4`,
`|I(L_m[H])| ≃ₕ ⋁_{d = 0}^{m(k+1)} (⋁_{lineCoeff m n k d} S^d)`. -/
theorem theorem_1_4_line_large {m : ℕ} (hm : 4 ≤ m) {W : Type w} [Finite W]
    {H : SimpleGraph W} {n k : ℕ}
    (hH : Nonempty (AbstractSimplicialComplex.Realization H.indepComplex ≃ₕ nSphereWedge n k)) :
    Nonempty (AbstractSimplicialComplex.Realization
      ((SimpleGraph.pathGraph m).lexProd H).indepComplex ≃ₕ
      TauCeti.WedgeSum (fun p : Σ d : Fin (m * (k + 1) + 1), Fin (lineCoeff m n k d) ↦
        sphereBase p.1.1)) := by
  classical
  let X := AbstractSimplicialComplex.Realization H.indepComplex
  let _ : CWComplex (univ : Set X) := realizationCWComplexUniv H.indepComplex
  have _ : RelCWComplex.Finite (univ : Set X) := realizationFiniteCW H.indepComplex
  obtain ⟨eH⟩ := hH
  have _ : Nonempty X := ⟨eH.invFun (TauCeti.WedgeSum.base _)⟩
  obtain ⟨pt, hpt, ⟨ePath⟩⟩ := theorem_1_3_path_large hm X
  have eCongr : ∀ i : PathWedgeIdx m,
      pathWedgeFamily X m i ≃ₕ nSphereWedge (n ^ i.1.1.1) (i.1.1.1 * (k + 1) + i.1.2.1 - 1) :=
    fun i ↦
      have htwo := pathWedgeIdx_two_le hm i
      let eS := (iterSuspension_joinPow_nSphereWedge_homotopyEquiv (n := n) (k := k) htwo).some
      have eX : pathWedgeFamily X m i ≃ₕ pathWedgeFamily (nSphereWedge n k) m i :=
        (iterSuspensionHomotopyEquivCross (joinPowHomotopyEquivCross eH i.1.1.1).some
          i.1.2.1).some
      eX.trans eS
  have _ (i : PathWedgeIdx m) : PathConnectedSpace
      (nSphereWedge (n ^ i.1.1.1) (i.1.1.1 * (k + 1) + i.1.2.1 - 1)) := by
    have htwo := pathWedgeIdx_two_le hm i
    have hpos : 1 ≤ i.1.1.1 * (k + 1) + i.1.2.1 - 1 := by
      rcases Nat.eq_zero_or_pos i.1.1.1 with hp0 | hp1
      · rw [hp0] at htwo ⊢; omega
      · have hm1 : 2 ≤ i.1.1.1 * (k + 1) + i.1.2.1 := by
          have hk : i.1.1.1 ≤ i.1.1.1 * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        omega
    exact nSphereWedge_pathConnectedSpace hpos
  obtain ⟨eW⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (fun _ ↦ isClosed_singleton) (fun i ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one
      (hpt i)) (fun _ ↦ isClosed_singleton) (fun _ ↦ nSphereWedge_base_hep _ _) eCongr
  let ptFlat : ∀ q : Σ i : PathWedgeIdx m, Fin (n ^ i.1.1.1),
      sphere (0 : EuclideanSpace ℝ (Fin ((q.1.1.1.1 * (k + 1) + q.1.1.2.1 - 1) + 1))) 1 :=
    fun q ↦ sphereBase (q.1.1.1.1 * (k + 1) + q.1.1.2.1 - 1)
  let ptMid (i : PathWedgeIdx m) :=
    TauCeti.WedgeSum.base (fun _ : Fin (n ^ i.1.1.1) ↦
      sphereBase (i.1.1.1 * (k + 1) + i.1.2.1 - 1))
  let toSigma : TauCeti.WedgeSum ptMid ≃ₜ TauCeti.WedgeSum ptFlat := by
    let ptSub (i : PathWedgeIdx m) : ∀ _ : Fin (n ^ i.1.1.1),
        sphere (0 : EuclideanSpace ℝ (Fin ((i.1.1.1 * (k + 1) + i.1.2.1 - 1) + 1))) 1 :=
      fun _ ↦ sphereBase (i.1.1.1 * (k + 1) + i.1.2.1 - 1)
    let toF : C(TauCeti.WedgeSum ptMid, TauCeti.WedgeSum ptFlat) := TauCeti.WedgeSum.lift
      (fun i ↦ TauCeti.WedgeSum.lift (fun a ↦ TauCeti.WedgeSum.incl ptFlat ⟨i, a⟩)
        (TauCeti.WedgeSum.base ptFlat) fun _ ↦ TauCeti.WedgeSum.incl_apply_self _)
      (TauCeti.WedgeSum.base ptFlat) fun _ ↦ TauCeti.WedgeSum.lift_base _ _ _
    let invF : C(TauCeti.WedgeSum ptFlat, TauCeti.WedgeSum ptMid) := TauCeti.WedgeSum.lift
      (fun q ↦ (TauCeti.WedgeSum.incl ptMid q.1).comp (TauCeti.WedgeSum.incl (ptSub q.1) q.2))
      (TauCeti.WedgeSum.base ptMid) fun ⟨i, a⟩ ↦ by
        change TauCeti.WedgeSum.incl ptMid i (TauCeti.WedgeSum.incl (ptSub i) a (ptSub i a)) = _
        rw [TauCeti.WedgeSum.incl_apply_self (x := ptSub i) a, TauCeti.WedgeSum.incl_apply_self]
    exact
      { toFun := toF, invFun := invF, continuous_toFun := toF.2, continuous_invFun := invF.2
        left_inv w := by
          dsimp only [toF, invF]
          induction w using TauCeti.WedgeSum.ind with
          | base => simp
          | incl i u =>
            rw [TauCeti.WedgeSum.lift_incl]
            induction u using TauCeti.WedgeSum.ind with
            | base =>
              have hb : TauCeti.WedgeSum.lift
                  (fun a ↦ TauCeti.WedgeSum.incl ptFlat ⟨i, a⟩)
                  (TauCeti.WedgeSum.base ptFlat)
                  (fun _ ↦ TauCeti.WedgeSum.incl_apply_self _)
                  (TauCeti.WedgeSum.base (ptSub i)) = TauCeti.WedgeSum.base ptFlat :=
                TauCeti.WedgeSum.lift_base _ _ _
              change TauCeti.WedgeSum.lift _ _ _ (TauCeti.WedgeSum.lift
                (fun a ↦ TauCeti.WedgeSum.incl ptFlat ⟨i, a⟩)
                (TauCeti.WedgeSum.base ptFlat) _ (TauCeti.WedgeSum.base (ptSub i))) = _
              rw [hb, TauCeti.WedgeSum.lift_base]
              exact (TauCeti.WedgeSum.incl_apply_self (x := ptMid) i).symm
            | incl a x =>
              rw [TauCeti.WedgeSum.lift_incl]
              change (TauCeti.WedgeSum.lift _ _ _)
                ((TauCeti.WedgeSum.incl ptFlat ⟨i, a⟩) x) = _
              rw [TauCeti.WedgeSum.lift_incl]; rfl
        right_inv w := by
          dsimp only [toF, invF]
          induction w using TauCeti.WedgeSum.ind with
          | base => simp
          | incl q x =>
            rw [TauCeti.WedgeSum.lift_incl]
            change (TauCeti.WedgeSum.lift _ _ _)
              ((TauCeti.WedgeSum.incl ptMid q.1) ((TauCeti.WedgeSum.incl (ptSub q.1) q.2) x)) = _
            rw [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_incl] }
  let Q := Σ i : PathWedgeIdx m, Fin (n ^ i.1.1.1)
  have hdim_lt : ∀ q : Q, q.1.1.1.1 * (k + 1) + q.1.1.2.1 - 1 < m * (k + 1) + 1 := fun q ↦ by
    have hbd := bounds_of_pathCoeff_pos (Fin.pos q.1.2)
    have hpm : q.1.1.1.1 ≤ m := by omega
    have hmul : q.1.1.1.1 * k ≤ m * k := Nat.mul_le_mul_right k hpm
    have hq1 : q.1.1.1.1 * (k + 1) = q.1.1.1.1 * k + q.1.1.1.1 := by ring
    have hm1 : m * (k + 1) = m * k + m := by ring
    omega
  let proj : Q → Fin (m * (k + 1) + 1) :=
    fun q ↦ ⟨q.1.1.1.1 * (k + 1) + q.1.1.2.1 - 1, hdim_lt q⟩
  let eFib : ∀ d : Fin (m * (k + 1) + 1), {q : Q // proj q = d} ≃ Fin (lineCoeff m n k d) :=
    fun d ↦ by
      have hcard : Fintype.card {q : Q // proj q = d} = lineCoeff m n k d := by
        rw [← card_path_fiber_eq_lineCoeff hm (n := n) (k := k) (d := d.1)]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun q ↦ Fin.ext_iff)
      exact (Fintype.equivFin _).trans (finCongr hcard)
  let eIdx : Q ≃ Σ d : Fin (m * (k + 1) + 1), Fin (lineCoeff m n k d) :=
    (Equiv.sigmaFiberEquiv proj).symm.trans (Equiv.sigmaCongrRight eFib)
  have heDim : ∀ q : Q, q.1.1.1.1 * (k + 1) + q.1.1.2.1 - 1 = (eIdx q).1.1 := fun _ ↦ rfl
  let eSphere : ∀ q : Q,
      sphere (0 : EuclideanSpace ℝ (Fin ((q.1.1.1.1 * (k + 1) + q.1.1.2.1 - 1) + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin ((eIdx q).1.1 + 1))) 1 :=
    fun q ↦ sphereCastLine (heDim q)
  have heSphere : ∀ q : Q, eSphere q (ptFlat q) = sphereBase (eIdx q).1.1 := fun q ↦
    sphereCastLine_apply_sphereBase (heDim q)
  let eCongrFin : TauCeti.WedgeSum ptFlat ≃ₜ
      TauCeti.WedgeSum (fun p : Σ d : Fin (m * (k + 1) + 1), Fin (lineCoeff m n k d) ↦
        sphereBase p.1.1) :=
    (TauCeti.WedgeSum.congrHomeomorph eSphere heSphere).trans
      (TauCeti.WedgeSum.equivHomeomorph
        (fun p : Σ d : Fin (m * (k + 1) + 1), Fin (lineCoeff m n k d) ↦ sphereBase p.1.1) eIdx)
  let eReal := (lexicographic_polyhedral_join_realization (G := SimpleGraph.pathGraph m)
    (H := H)).trans (Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex
      (X := fun _ : Fin m ↦ X) _).symm)
  exact ⟨((eReal.toHomotopyEquiv.trans ePath).trans eW).trans
    (toSigma.trans eCongrFin).toHomotopyEquiv⟩

/-- Explicit witness for Theorem 1.4 on `L_4[C_4]` (`m = 4, n = 1, k = 0`): `lineCoeff 4 1 0 1 = 5`,
`lineCoeff 4 1 0 d = 0` for `d ≠ 1`, and `|I(L_4[C_4])| ≃ₕ ⋁_5 S¹`. -/
theorem theorem_1_4_witness :
    lineCoeff 4 1 0 0 = 0 ∧ lineCoeff 4 1 0 1 = 5 ∧ (∀ d : ℕ, d ≠ 1 → lineCoeff 4 1 0 d = 0) ∧
      Nonempty (AbstractSimplicialComplex.Realization
        ((SimpleGraph.pathGraph 4).lexProd (SimpleGraph.cycleGraph 4)).indepComplex ≃ₕ
        nSphereWedge 5 1) := by
  have hc0 : lineCoeff 4 1 0 0 = 0 := lineCoeff_zero (by omega) 1 0
  have hc1 : lineCoeff 4 1 0 1 = 5 := by
    simp [lineCoeff_def, Finset.sum_range_succ, zChoose_def]
  have hc_ne : ∀ d : ℕ, d ≠ 1 → lineCoeff 4 1 0 d = 0 := fun d hd ↦ by
    rcases (by omega : d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | rfl | rfl | h5
    · exact hc0
    · simp [lineCoeff_def, Finset.sum_range_succ, zChoose_def]
    · simp [lineCoeff_def, Finset.sum_range_succ, zChoose_def]
    · simp [lineCoeff_def, Finset.sum_range_succ, zChoose_def]
    · exact lineCoeff_eq_zero_of_le (by omega) (by omega)
  obtain ⟨eLine⟩ := theorem_1_4_line_large (m := 4) (by omega) cycle4_indepComplex_homotopyEquiv
  let s : Set (Σ d : Fin (4 * (0 + 1) + 1), Fin (lineCoeff 4 1 0 d)) :=
    {p | p.1.1 = 1}
  have eDrop : Nonempty (TauCeti.WedgeSum (fun p : Σ d : Fin (4 * (0 + 1) + 1),
        Fin (lineCoeff 4 1 0 d) ↦ sphereBase p.1.1) ≃ₕ
      TauCeti.WedgeSum (fun p : s ↦ sphereBase p.1.1.1)) :=
    TauCeti.WedgeSum.homotopyEquivSubfamily_of_contractible _ s fun p hp ↦ by
      exfalso; have hp' : p.1.1 ≠ 1 := hp
      have h0 : lineCoeff 4 1 0 p.1.1 = 0 := hc_ne p.1.1 hp'
      have hlt : p.2.1 < lineCoeff 4 1 0 p.1.1 := p.2.isLt
      omega
  obtain ⟨eD⟩ := eDrop
  let eIdx : s ≃ Fin 5 :=
    { toFun := fun ⟨⟨d, j⟩, hd⟩ ↦ ⟨j.1, by
        have hd1 : d.1 = 1 := hd
        have hlt : j.1 < lineCoeff 4 1 0 d.1 := j.isLt
        have hd_eq : lineCoeff 4 1 0 d.1 = 5 := by rw [hd1, hc1]
        exact hlt.trans_eq hd_eq⟩
      invFun := fun j ↦ ⟨⟨⟨1, by omega⟩, ⟨j.1, by rw [hc1]; exact j.isLt⟩⟩, rfl⟩
      left_inv := fun ⟨⟨d, j⟩, hd⟩ ↦ by
        obtain rfl : d = ⟨1, by omega⟩ := Fin.ext hd; rfl
      right_inv := fun j ↦ by ext; rfl }
  let eSph : ∀ p : s, sphere (0 : EuclideanSpace ℝ (Fin (p.1.1.1 + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
    fun p ↦ sphereCastLine p.2
  have heSph : ∀ p : s, eSph p (sphereBase p.1.1.1) = sphereBase 1 := fun p ↦
    sphereCastLine_apply_sphereBase p.2
  let eFin : TauCeti.WedgeSum (fun p : s ↦ sphereBase p.1.1.1) ≃ₜ nSphereWedge 5 1 :=
    (TauCeti.WedgeSum.congrHomeomorph eSph heSph).trans
      (TauCeti.WedgeSum.equivHomeomorph (fun _ : Fin 5 ↦ sphereBase 1) eIdx)
  exact ⟨hc0, hc1, hc_ne, ⟨(eLine.trans eD).trans eFin.toHomotopyEquiv⟩⟩

end Theorem14

end Papers.arxiv_2303_11984

end
