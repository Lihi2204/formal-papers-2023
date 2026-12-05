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

public import Papers.arxiv_2303_11984.SplittingTerm

import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Polyhedral Join Splitting for S-Vertex-Decomposable Complexes (Theorem 1.1)

Formalization of Theorem 1.1 (`\label{s-vertex-decomposable splitting}`, `L98-105`, `L768-828`)
and its empty-factor counterexample from Kengo Okura, *On the Homotopy Type of the Polyhedral Join
over the Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.theorem_1_1_s_vertex_decomposable_splitting`: Theorem 1.1 and Remark
  `L825-828` (`2 ≤ r a + ∑ i, k a i` whenever `2 ≤ K.vertices.ncard`).
- `Papers.arxiv_2303_11984.ex11Complex`, `Papers.arxiv_2303_11984.ex11Family`,
  `Papers.arxiv_2303_11984.theorem_1_1_empty_counterexample`: genuine-carrier counterexample
  showing Theorem 1.1 fails when empty CW factors `X i = ∅` are permitted.
- `Papers.arxiv_2303_11984.theorem_1_1_circle_witness`: non-vacuity witness on `Circle`.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`):
  - Theorem 1.1 (`L98-105`, `L768-823`) and Remark (`L825-828`):
    `theorem_1_1_s_vertex_decomposable_splitting`, `theorem_1_1_empty_counterexample`,
    `theorem_1_1_circle_witness`.

## Formalization notes

- Theorem 1.1 (`L98-105`) omits the nonemptiness hypothesis on the CW factors `X_i` (which is
  explicitly required by Theorem 4.5 at `L657` used in the proof at `L783`);
  `theorem_1_1_empty_counterexample` exhibits the failure when `X 1 = PEmpty` on `⟨{0,1},{1,2}⟩`,
  and `theorem_1_1_s_vertex_decomposable_splitting` supplies the repaired statement with
  `[∀ i, Nonempty (X i)]`.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex PreAbstractSimplicialComplex
open scoped ContinuousMap BigOperators

namespace Papers.arxiv_2303_11984

universe u w

private lemma compactSpace_of_cw11 {A : Type*} [TopologicalSpace A]
    [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)] :
    CompactSpace A :=
  isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set A)))

private lemma sum_update_add_svd {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (v : ι) :
    ∑ i : ι, Function.update f v (f v + 1) i = (∑ i : ι, f i) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v), Finset.sdiff_singleton_eq_erase]
  ring

private theorem isSVertexDecomposable_left_of_sup_disjoint_simplex {ι : Type*} [DecidableEq ι]
    {L L₁ : PreAbstractSimplicialComplex ι} (hL₁ : L₁ ≠ ⊥) {u' : ι}
    (hLeq : L = L₁ ⊔ simplex {u'}) (hdis : Disjoint L₁.vertices ({u'} : Set ι))
    (hsv : IsSVertexDecomposable L) : IsSVertexDecomposable L₁ := by
  have hu'_not : u' ∉ L₁.vertices := Set.disjoint_right.1 hdis (Set.mem_singleton u')
  cases hsv with
  | bot => exact False.elim (show ({u'} : Finset ι) ∈ (⊥ : PreAbstractSimplicialComplex ι) from
      hLeq ▸ mem_sup.2 (Or.inr (self_mem_simplex.2 (Finset.singleton_nonempty u'))))
  | simplex V =>
    obtain ⟨x, hx⟩ := vertices_nonempty_iff.2 hL₁
    have hxV := (mem_simplex.1 (hLeq ▸ mem_sup.2 (Or.inl (mem_vertices.1 hx)))).2
      (Finset.mem_singleton_self x)
    have huV := (mem_simplex.1 (hLeq ▸ mem_sup.2 (Or.inr (self_mem_simplex.2
      (Finset.singleton_nonempty u'))))).2 (Finset.mem_singleton_self u')
    rcases mem_sup.1 (hLeq ▸ mem_simplex.2 ⟨Finset.insert_nonempty x {u'},
        Finset.insert_subset_iff.2 ⟨hxV, Finset.singleton_subset_iff.2 huV⟩⟩) with h1 | h2
    · exact (hu'_not (mem_vertices_of_mem h1 (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self u')))).elim
    · exact (hu'_not (Finset.mem_singleton.1
        ((mem_simplex.1 h2).2 (Finset.mem_insert_self x {u'})) ▸ hx)).elim
  | @shed _ v' w' _ _ hdl' _ heq' =>
    by_cases hvu : v' = u'
    · subst hvu
      have hdl_eq : L.deletion {v'} = L₁ := SetLike.ext fun σ ↦ by
        rw [mem_deletion, hLeq, mem_sup, Finset.singleton_subset_iff]
        exact ⟨fun ⟨h, hn⟩ ↦ h.elim id fun hs ↦ (hn ((mem_simplex.1 hs).1.subset_singleton_iff.1
            (mem_simplex.1 hs).2 ▸ Finset.mem_singleton_self v')).elim,
          fun hσ ↦ ⟨Or.inl hσ, fun hvσ ↦ hu'_not (mem_vertices_of_mem hσ hvσ)⟩⟩
      exact hdl_eq ▸ hdl'
    · have hu_dl : ({u'} : Finset ι) ∈ L.deletion {v'} := mem_deletion.2
        ⟨hLeq ▸ mem_sup.2 (Or.inr (self_mem_simplex.2 (Finset.singleton_nonempty u'))),
          fun hs ↦ hvu (Finset.mem_singleton.1 (Finset.singleton_subset_iff.1 hs))⟩
      have hwu : w' = u' := by
        rcases mem_sup.1 (hLeq ▸ (mem_closedStar.1 (heq' ▸ hu_dl)).2) with h1 | h2
        · exact (hu'_not (mem_vertices_of_mem h1
            (Finset.mem_union_left _ (Finset.mem_singleton_self u')))).elim
        · exact Finset.mem_singleton.1 ((mem_simplex.1 h2).2
            (Finset.mem_union_right _ (Finset.mem_singleton_self w')))
      rw [hwu] at heq'
      have hdl_sub : L.deletion {v'} ≤ simplex ({u'} : Finset ι) := fun σ hσ ↦ by
        rcases mem_sup.1 (hLeq ▸ (mem_closedStar.1 (heq' ▸ hσ)).2) with h1 | h2
        · exact (hu'_not (mem_vertices_of_mem h1
            (Finset.mem_union_right _ (Finset.mem_singleton_self u')))).elim
        · exact mem_simplex.2 ⟨((L.deletion {v'}).isRelLowerSet_faces hσ).1,
            Finset.subset_union_left.trans (mem_simplex.1 h2).2⟩
      have hs_eq_v : ∀ {x : ι}, x ∈ L₁.vertices → x = v' := fun {x} hx ↦ by_contra fun hxv ↦
        hu'_not <| (Finset.mem_singleton.1 <| (mem_simplex.1 (hdl_sub (mem_deletion.2
          ⟨hLeq ▸ mem_sup.2 (Or.inl (mem_vertices.1 hx)), fun hs ↦ hxv
            (Finset.mem_singleton.1 (Finset.singleton_subset_iff.1 hs)).symm⟩))).2
              (Finset.mem_singleton_self x)) ▸ hx
      have hL1_eq : L₁ = simplex ({v'} : Finset ι) := SetLike.ext fun σ ↦
        ⟨fun hσ ↦ mem_simplex.2 ⟨(L₁.isRelLowerSet_faces hσ).1, fun x hx ↦
          Finset.mem_singleton.2 (hs_eq_v (mem_vertices_of_mem hσ hx))⟩, fun hσ ↦ by
          obtain ⟨hσne, hσsub⟩ := mem_simplex.1 hσ; rw [hσne.subset_singleton_iff.1 hσsub]
          obtain ⟨y, hy⟩ := vertices_nonempty_iff.2 hL₁; exact (hs_eq_v hy) ▸ mem_vertices.1 hy⟩
      exact hL1_eq ▸ .simplex {v'}

private theorem theorem_1_1_disjoint_link_step {ι : Type w} [Fintype ι]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] {L L₁ : PreAbstractSimplicialComplex ι} (hL₁ : L₁ ≠ ⊥)
    (v u' : ι) (hLeq : L = L₁ ⊔ simplex {u'}) (hdis : Disjoint L₁.vertices ({u'} : Set ι))
    {α₁ : Type} [Finite α₁] [Nonempty α₁] {r₁ : α₁ → ℕ} {k₁ : α₁ → ι → ℕ}
    (pt₁ : ∀ a, splittingTerm X (r₁ a) (k₁ a))
    (hpt₁ : ∀ a, pt₁ a ∈ skeletonLT (univ : Set (splittingTerm X (r₁ a) (k₁ a))) 1)
    (hone₁ : ∀ a, 1 ≤ r₁ a + ∑ i : ι, k₁ a i)
    (e_L1 : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X) ≃ₕ TauCeti.WedgeSum pt₁) :
    ∃ (αS : Type) (_ : Fintype αS) (_ : Nonempty αS) (rS : αS → ℕ) (kS : αS → ι → ℕ)
      (ptS : ∀ a : αS, splittingTerm X (rS a) (kS a)),
      (∀ a, ptS a ∈ skeletonLT (univ : Set (splittingTerm X (rS a) (kS a))) 1) ∧
      (∀ a, 2 ≤ rS a + ∑ i : ι, kS a i) ∧
      Nonempty (TauCeti.UnreducedSuspension ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L X) ≃ₕ
        TauCeti.WedgeSum ptS) ∧
      ∃ (αJ : Type) (_ : Fintype αJ) (_ : Nonempty αJ) (rJ : αJ → ℕ) (kJ : αJ → ι → ℕ)
        (ptJ : ∀ a : αJ, splittingTerm X (rJ a) (kJ a)),
        (∀ a, ptJ a ∈ skeletonLT (univ : Set (splittingTerm X (rJ a) (kJ a))) 1) ∧
        (∀ a, 2 ≤ rJ a + ∑ i : ι, kJ a i) ∧
        Nonempty (TopJoin ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L X) (ULift.{w} (X v)) ≃ₕ
          TauCeti.WedgeSum ptJ) := by
  classical
  let _ := Fintype.ofFinite α₁; have _ (i : ι) := compactSpace_of_cw11 (A := X i)
  let eLkDisj := ((Homeomorph.setCongr (congrArg SetLike.coe (congrArg
    (IndexedTopJoin.polyhedralJoinEmptySubcomplex · X) hLeq))).trans
    (polyhedralJoinEmptySubcomplex_sup_homeomorph (by
      rw [vertices_simplex, Finset.coe_singleton]; exact hdis))).trans
    (Homeomorph.sumCongr (Homeomorph.refl _)
      (polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph u' X))
  have _ := nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot (X := X) hL₁
  let _ := Topology.CWComplex.univOfSubtype
    (IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X : Set (IndexedTopJoin X))
  have _ := Topology.CWComplex.finite_univOfSubtype
    (IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X : Set (IndexedTopJoin X))
  let _ : CWComplex (univ : Set (ULift.{w} (X u'))) :=
    homeomorphFiniteCWComplex.{u, w} (Homeomorph.ulift.{w}.symm : X u' ≃ₜ ULift.{w} (X u'))
  have _ : RelCWComplex.Finite (univ : Set (ULift.{w} (X u'))) :=
    homeomorphFiniteCWComplex_finite.{u, w} (Homeomorph.ulift.{w}.symm : X u' ≃ₜ ULift.{w} (X u'))
  let _ : CWComplex (univ : Set (ULift.{w} (X v))) :=
    homeomorphFiniteCWComplex.{u, w} (Homeomorph.ulift.{w}.symm : X v ≃ₜ ULift.{w} (X v))
  have _ : RelCWComplex.Finite (univ : Set (ULift.{w} (X v))) :=
    homeomorphFiniteCWComplex_finite.{u, w} (Homeomorph.ulift.{w}.symm : X v ≃ₜ ULift.{w} (X v))
  have _ : Nonempty (ULift.{w} (X u')) := ⟨ULift.up (Classical.arbitrary (X u'))⟩
  have _ : Nonempty (ULift.{w} (X v)) := ⟨ULift.up (Classical.arbitrary (X v))⟩
  obtain ⟨eDS⟩ := prop_2_3_disjoint_suspension_ulift
    (X := ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X)) (Y := ULift.{w} (X u'))
  obtain ⟨hpt_s1, htwo_s1, ⟨e_s1⟩⟩ := splittingTerm_wedge_suspension pt₁ hpt₁ hone₁ e_L1
  let k_u' : ι → ℕ := Function.update (0 : ι → ℕ) u' 1
  have hsum_u' : ∑ i : ι, k_u' i = 1 := by simpa [k_u'] using sum_update_add_svd (0 : ι → ℕ) u'
  obtain ⟨pt_su', hpt_su', ⟨e_su'⟩⟩ := splittingTerm_wedge_unit X 1 k_u' (by omega)
    (splittingTerm_single_one_homeomorph X u').unreducedSuspensionCongr
  obtain ⟨pt_s2, hpt_s2, ⟨e_s2⟩⟩ := splittingTerm_wedge_unit X 2 0 (by simp)
    (splittingTerm_sphere_homeomorph X 2).symm
  let rS := Sum.elim (Sum.elim (fun a ↦ r₁ a + 1) (fun _ : PUnit ↦ 1)) (fun _ : PUnit ↦ 2)
  let kS := Sum.elim (Sum.elim k₁ (fun _ : PUnit ↦ k_u')) (fun _ : PUnit ↦ (0 : ι → ℕ))
  let ptS := sumThreePt (F := fun p ↦ splittingTerm X (rS p) (kS p))
    (fun _ ↦ TauCeti.UnreducedSuspension.north) pt_su' pt_s2
  have hptS : ∀ p, ptS p ∈ skeletonLT (univ : Set (splittingTerm X (rS p) (kS p))) 1 :=
    fun | .inl (.inl a) => hpt_s1 a | .inl (.inr u) => hpt_su' u | .inr u => hpt_s2 u
  have htwoS : ∀ p, 2 ≤ rS p + ∑ i : ι, kS p i := fun
    | .inl (.inl a) => htwo_s1 a
    | .inl (.inr _) => by simp only [rS, kS, Sum.elim_inl, Sum.elim_inr]; rw [hsum_u']
    | .inr _ => by simp [rS, kS]
  have _ (p : (α₁ ⊕ PUnit) ⊕ PUnit) : PathConnectedSpace (splittingTerm X (rS p) (kS p)) :=
    splittingTerm_pathConnectedSpace (htwoS p)
  obtain ⟨eCombS⟩ := wedgeThree_combine_homotopyEquiv
    (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _)
    (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _) hep_ulift_sphereNorthPole
    ptS hptS e_s1 e_su' e_s2
  obtain ⟨yL1, x_u', hyL1, hx_u', ⟨eDJ⟩⟩ := prop_2_3_disjoint_join
    (X := ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X))
    (Y := ULift.{w} (X u')) (Z := ULift.{w} (X v))
  obtain ⟨pt_j1, hpt_j1, htwo_j1, ⟨e_j1⟩⟩ := splittingTerm_wedge_join pt₁ hpt₁ hone₁ v e_L1
  let k_u'v : ι → ℕ := Function.update k_u' v (k_u' v + 1)
  have hsum_u'v : ∑ i : ι, k_u'v i = 2 := by
    have := sum_update_add_svd k_u' v; dsimp only [k_u'v]; omega
  obtain ⟨pt_ju'v, hpt_ju'v, ⟨e_ju'v⟩⟩ := splittingTerm_wedge_unit X 0 k_u'v (by omega) <|
    (TopJoin.congrHomeomorph (splittingTerm_single_one_homeomorph X u') (Homeomorph.refl _)).trans
      (splittingTerm_join_homeomorph X 0 k_u' v)
  let k_v : ι → ℕ := Function.update (0 : ι → ℕ) v 1
  have hsum_v : ∑ i : ι, k_v i = 1 := by simpa [k_v] using sum_update_add_svd (0 : ι → ℕ) v
  obtain ⟨pt_sv, hpt_sv, ⟨e_sv⟩⟩ := splittingTerm_wedge_unit X 1 k_v (by omega)
    (splittingTerm_single_one_homeomorph X v).unreducedSuspensionCongr
  let rJ := Sum.elim (Sum.elim r₁ (fun _ : PUnit ↦ 0)) (fun _ : PUnit ↦ 1)
  let kJ := Sum.elim (Sum.elim (fun a ↦ Function.update (k₁ a) v (k₁ a v + 1))
    (fun _ : PUnit ↦ k_u'v)) (fun _ : PUnit ↦ k_v)
  let ptJ := sumThreePt (F := fun p ↦ splittingTerm X (rJ p) (kJ p)) pt_j1 pt_ju'v pt_sv
  have hptJ : ∀ p, ptJ p ∈ skeletonLT (univ : Set (splittingTerm X (rJ p) (kJ p))) 1 :=
    fun | .inl (.inl a) => hpt_j1 a | .inl (.inr u) => hpt_ju'v u | .inr u => hpt_sv u
  have htwoJ : ∀ p, 2 ≤ rJ p + ∑ i : ι, kJ p i := fun
    | .inl (.inl a) => htwo_j1 a
    | .inl (.inr _) => by simp only [rJ, kJ, Sum.elim_inl, Sum.elim_inr]; rw [hsum_u'v]
    | .inr _ => by simp only [rJ, kJ, Sum.elim_inr]; rw [hsum_v]
  have _ (p : (α₁ ⊕ PUnit) ⊕ PUnit) : PathConnectedSpace (splittingTerm X (rJ p) (kJ p)) :=
    splittingTerm_pathConnectedSpace (htwoJ p)
  obtain ⟨eCombJ⟩ := wedgeThree_combine_homotopyEquiv (hep_inl_pj hyL1) (hep_inl_pj hx_u')
    (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _) ptJ hptJ e_j1 e_ju'v e_sv
  exact ⟨(α₁ ⊕ PUnit) ⊕ PUnit, inferInstance, inferInstance, rS, kS, ptS, hptS, htwoS,
    ⟨(eLkDisj.unreducedSuspensionCongr.toHomotopyEquiv.trans eDS).trans eCombS⟩,
    (α₁ ⊕ PUnit) ⊕ PUnit, inferInstance, inferInstance, rJ, kJ, ptJ, hptJ, htwoJ,
    ⟨((TopJoin.congrHomeomorph eLkDisj (Homeomorph.refl _)).toHomotopyEquiv.trans eDJ).trans
      eCombJ⟩⟩

private theorem combine_splitting_three {ι : Type w} [Fintype ι] [DecidableEq ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    {K : PreAbstractSimplicialComplex ι} {v : ι} {x_v : X v}
    {y_dl : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.deletion {v}) X)}
    (hlk_ne : K.link {v} ≠ ⊥) (hx_v : x_v ∈ skeletonLT (univ : Set (X v)) 1)
    (hy_dl : (y_dl : IndexedTopJoin X) ∈ skeletonLT (IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (K.deletion {v}) X : Set (IndexedTopJoin X)) 1)
    (e45 : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex K X) ≃ₕ TauCeti.WedgeSum (wedgeThreePt
      (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension
        ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.link {v}) X))
      (TopJoin.inr (ULift.up x_v) : TopJoin
        ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.link {v}) X) (ULift.{w} (X v)))
      y_dl))
    {αS αJ β : Type} [Finite αS] [Finite αJ] [Finite β] [Nonempty β]
    (rS : αS → ℕ) (kS : αS → ι → ℕ) (rJ : αJ → ℕ) (kJ : αJ → ι → ℕ) (s : β → ℕ) (l : β → ι → ℕ)
    (ptS : ∀ a, splittingTerm X (rS a) (kS a))
    (hptS : ∀ a, ptS a ∈ skeletonLT (univ : Set (splittingTerm X (rS a) (kS a))) 1)
    (htwoS : ∀ a, 2 ≤ rS a + ∑ i : ι, kS a i)
    (eS : TauCeti.UnreducedSuspension
      ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.link {v}) X) ≃ₕ TauCeti.WedgeSum ptS)
    (ptJ : ∀ a, splittingTerm X (rJ a) (kJ a))
    (hptJ : ∀ a, ptJ a ∈ skeletonLT (univ : Set (splittingTerm X (rJ a) (kJ a))) 1)
    (htwoJ : ∀ a, 2 ≤ rJ a + ∑ i : ι, kJ a i)
    (eJ : TopJoin ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.link {v}) X)
      (ULift.{w} (X v)) ≃ₕ TauCeti.WedgeSum ptJ)
    (pt_dl : ∀ b, splittingTerm X (s b) (l b))
    (hpt_dl : ∀ b, pt_dl b ∈ skeletonLT (univ : Set (splittingTerm X (s b) (l b))) 1)
    (htwo_dl : ∀ b, 2 ≤ s b + ∑ i : ι, l b i)
    (e_dl : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.deletion {v}) X) ≃ₕ
      TauCeti.WedgeSum pt_dl) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (r : α → ℕ) (k : α → ι → ℕ)
      (pt : ∀ a : α, splittingTerm X (r a) (k a)),
      (∀ a, pt a ∈ skeletonLT (univ : Set (splittingTerm X (r a) (k a))) 1) ∧
      (∀ a, 1 ≤ r a + ∑ i : ι, k a i) ∧
      (2 ≤ K.vertices.ncard → ∀ a, 2 ≤ r a + ∑ i : ι, k a i) ∧
      Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex K X) ≃ₕ TauCeti.WedgeSum pt) := by
  let _ := Fintype.ofFinite αS; let _ := Fintype.ofFinite αJ; let _ := Fintype.ofFinite β
  let rRes := Sum.elim (Sum.elim rS rJ) s; let kRes := Sum.elim (Sum.elim kS kJ) l
  let ptRes := sumThreePt (F := fun p ↦ splittingTerm X (rRes p) (kRes p)) ptS ptJ pt_dl
  have hptRes : ∀ p, ptRes p ∈ skeletonLT (univ : Set (splittingTerm X (rRes p) (kRes p))) 1 :=
    fun | .inl (.inl a) => hptS a | .inl (.inr a) => hptJ a | .inr b => hpt_dl b
  have htwoRes : ∀ p, 2 ≤ rRes p + ∑ i : ι, kRes p i :=
    fun | .inl (.inl a) => htwoS a | .inl (.inr a) => htwoJ a | .inr b => htwo_dl b
  have _ (p : (αS ⊕ αJ) ⊕ β) : PathConnectedSpace (splittingTerm X (rRes p) (kRes p)) :=
    splittingTerm_pathConnectedSpace (htwoRes p)
  have _ := nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot (X := X) hlk_ne
  obtain ⟨eComb⟩ := wedgeThree_combine_homotopyEquiv
    (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _)
    (TopJoin.hasHomotopyExtensionProperty_inr isClosed_singleton
      ((hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx_v).of_homeomorph_singleton
        isClosed_singleton Homeomorph.ulift.symm))
    (Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.deletion {v}) X :
        Set (IndexedTopJoin X))) (x := y_dl) hy_dl)
    ptRes hptRes eS eJ e_dl
  exact ⟨(αS ⊕ αJ) ⊕ β, inferInstance, inferInstance, rRes, kRes, ptRes, hptRes,
    fun p ↦ by have := htwoRes p; omega, fun _ p ↦ htwoRes p, ⟨e45.trans eComb⟩⟩

private theorem theorem_1_1_aux {ι : Type w} [Fintype ι] [DecidableEq ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] :
    ∀ (m : ℕ) (K : PreAbstractSimplicialComplex ι),
      K.vertices.ncard ≤ m → K.IsConnected → K ≠ ⊥ → IsSVertexDecomposable K →
      ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (r : α → ℕ) (k : α → ι → ℕ)
        (pt : ∀ a : α, splittingTerm X (r a) (k a)),
        (∀ a, pt a ∈ skeletonLT (univ : Set (splittingTerm X (r a) (k a))) 1) ∧
        (∀ a, 1 ≤ r a + ∑ i : ι, k a i) ∧
        (2 ≤ K.vertices.ncard → ∀ a, 2 ≤ r a + ∑ i : ι, k a i) ∧
        Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex K X) ≃ₕ
          TauCeti.WedgeSum pt) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K hm hconn hne hsvd
    have _ (i : ι) := compactSpace_of_cw11 (A := X i)
    have hKfin : K.IsFinite := IsSVertexDecomposable.isFinite hsvd
    cases hsvd with
    | bot => exact (hne rfl).elim
    | simplex V =>
      have hVne : V.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; exact hne (h ▸ simplex_empty)
      let k₀ : ι → ℕ := fun i ↦ if i ∈ V then 1 else 0
      have hkSum : ∑ i : ι, k₀ i = V.card := by simp [k₀]
      have hkPos : 1 ≤ 0 + ∑ i : ι, k₀ i := by rw [zero_add, hkSum]; exact hVne.card_pos
      obtain ⟨pt₀, hpt₀⟩ := splittingTerm_exists_zeroCell (X := X) (r := 0) (k := k₀) hkPos
      refine ⟨PUnit, inferInstance, inferInstance, fun _ ↦ 0, fun _ ↦ k₀, fun _ ↦ pt₀,
        fun _ ↦ hpt₀, fun _ ↦ hkPos, fun htwo _ ↦ ?_,
        ⟨((splittingTerm_simplex_homeomorph V X).trans
          (TauCeti.WedgeSum.uniqueHomeomorph (fun _ ↦ pt₀)).symm).toHomotopyEquiv⟩⟩
      rw [zero_add, hkSum]; rw [vertices_simplex, Set.ncard_coe_finset] at htwo; exact htwo
    | @shed _ v w hv hw hdl hlk heq =>
      have hlk_ne : K.link {v} ≠ ⊥ := fun hbot ↦
        not_isConnected_sup_of_inf_eq_bot (isConnected_closedStar_singleton hv).ne_bot
          (heq ▸ (isConnected_closedStar_singleton hw).ne_bot)
          (by rw [closedStar_inf_deletion_singleton, hbot])
          ((closedStar_sup_deletion_singleton K v).symm ▸ hconn)
      have hdl_conn : (K.deletion {v}).IsConnected := heq ▸ isConnected_closedStar_singleton hw
      have hdl_two : 2 ≤ (K.deletion {v}).vertices.ncard := by
        obtain ⟨z, hz⟩ := vertices_nonempty_iff.2 hlk_ne
        have hz_dl := vertices_mono (link_le_deletion_of_nonempty ⟨v, by simp⟩) hz
        have hw_dl : w ∈ (K.deletion {v}).vertices := heq ▸ mem_vertices_of_mem
          (mem_closedStar.2 ⟨mem_vertices.1 hw, by simpa using mem_vertices.1 hw⟩) (by simp)
        have hzw : z ≠ w := fun h ↦ Finset.disjoint_singleton_right.1 (mem_link.1
          (link_le_link_of_deletion_eq_closedStar hv hw heq (mem_vertices.1 (h ▸ hz)))).2.1
          (by simp)
        simpa [Set.ncard_pair hzw] using Set.ncard_le_ncard
          (show ({z, w} : Set ι) ⊆ (K.deletion {v}).vertices from fun x hx ↦ by
            rcases hx with rfl | rfl <;> assumption) (Set.toFinite _)
      obtain ⟨β, _, _, s, l, pt_dl, hpt_dl, _, htwo_dl, ⟨e_dl⟩⟩ :=
        ih (K.deletion {v}).vertices.ncard (lt_of_lt_of_le (ncard_vertices_deletion_singleton_lt
          hKfin hv) hm) (K.deletion {v}) le_rfl hdl_conn hdl_conn.ne_bot hdl
      obtain ⟨x_v, y_dl, hx_v, hy_dl, ⟨e45⟩⟩ := theorem_4_5_splitting K hv hw hlk_ne heq X
      by_cases hconn_lk : (K.link {v}).IsConnected
      · obtain ⟨α, _, _, r, k, pt_lk, hpt_lk, hone_lk, _, ⟨e_lk⟩⟩ :=
          ih (K.link {v}).vertices.ncard (lt_of_lt_of_le (ncard_vertices_link_singleton_lt
            hKfin hv) hm) (K.link {v}) le_rfl hconn_lk hlk_ne hlk
        obtain ⟨hpt_s, htwo_s, ⟨e_s⟩⟩ := splittingTerm_wedge_suspension pt_lk hpt_lk hone_lk e_lk
        obtain ⟨pt_j, hpt_j, htwo_j, ⟨e_j⟩⟩ :=
          splittingTerm_wedge_join pt_lk hpt_lk hone_lk v e_lk
        exact combine_splitting_three hlk_ne hx_v hy_dl e45
          (fun a ↦ r a + 1) k r (fun a ↦ Function.update (k a) v (k a v + 1)) s l
          (fun _ ↦ TauCeti.UnreducedSuspension.north)
          hpt_s htwo_s e_s pt_j hpt_j htwo_j e_j pt_dl hpt_dl (htwo_dl hdl_two) e_dl
      · obtain ⟨u', _, u, hu, hlk_eq, hdis_u⟩ := prop_3_4_non_connected hlk_ne hlk hconn_lk
        let L₁ := (K.link {v}).closedStar {u}
        have hL1_conn : L₁.IsConnected := isConnected_closedStar_singleton hu
        have hL1_lt : L₁.vertices.ncard < K.vertices.ncard := Set.ncard_lt_ncard
          ((vertices_mono closedStar_le).trans_ssubset (vertices_link_singleton_ssubset hv)) hKfin
        obtain ⟨α₁, _, _, r₁, k₁, pt₁, hpt₁, hone₁, _, ⟨e_L1⟩⟩ := ih L₁.vertices.ncard
          (lt_of_lt_of_le hL1_lt hm) L₁ le_rfl hL1_conn hL1_conn.ne_bot
          (isSVertexDecomposable_left_of_sup_disjoint_simplex hL1_conn.ne_bot hlk_eq hdis_u hlk)
        obtain ⟨αS, _, _, rS, kS, ptS, hptS, htwoS, ⟨eS⟩,
          αJ, _, _, rJ, kJ, ptJ, hptJ, htwoJ, ⟨eJ⟩⟩ := theorem_1_1_disjoint_link_step X
            hL1_conn.ne_bot v u' hlk_eq hdis_u pt₁ hpt₁ hone₁ e_L1
        exact combine_splitting_three hlk_ne hx_v hy_dl e45 rS kS rJ kJ s l
          ptS hptS htwoS eS ptJ hptJ htwoJ eJ pt_dl hpt_dl (htwo_dl hdl_two) e_dl

/-- Theorem 1.1 and Remark (`L825-828`):
for any connected nonempty s-vertex-decomposable simplicial complex `K` on finite `ι` and nonempty
finite Hausdorff CW complexes `X i`, `Z*(K; X)` is homotopy equivalent to a finite wedge sum of
`splittingTerm X (r a) (k a)` with `1 ≤ r a + ∑ i, k a i` (and `≥ 2` when `2 ≤ K.vertices.ncard`).
-/
theorem theorem_1_1_s_vertex_decomposable_splitting {ι : Type w} [Fintype ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hconn : K.IsConnected) (hne : K ≠ ⊥)
    (hsvd : IsSVertexDecomposable K) (X : ι → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)] :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (r : α → ℕ) (k : α → ι → ℕ)
      (pt : ∀ a : α, splittingTerm X (r a) (k a)),
      (∀ a, pt a ∈ skeletonLT (univ : Set (splittingTerm X (r a) (k a))) 1) ∧
      (∀ a, 1 ≤ r a + ∑ i : ι, k a i) ∧
      (2 ≤ K.vertices.ncard → ∀ a, 2 ≤ r a + ∑ i : ι, k a i) ∧
      Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex K X) ≃ₕ TauCeti.WedgeSum pt) :=
  theorem_1_1_aux X K.vertices.ncard K le_rfl hconn hne hsvd

/-- Counterexample complex `⟨{0, 1}, {1, 2}⟩` on `Fin 3` showing Theorem 1.1 fails when an empty
CW factor `X 1 = PEmpty` is permitted. -/
@[expose] def ex11Complex : PreAbstractSimplicialComplex (Fin 3) :=
  simplex ({0, 1} : Finset (Fin 3)) ⊔ simplex ({1, 2} : Finset (Fin 3))

/-- Empty-vertex space family `![Circle, PEmpty, Circle]` for `theorem_1_1_empty_counterexample`.
-/
@[expose] def ex11Family : Fin 3 → Type
  | ⟨0, _⟩ | ⟨2, _⟩ => Circle | ⟨1, _⟩ => PEmpty

/-- Topological space instance on `ex11Family i`. -/
scoped instance instTopologicalSpaceEx11Family : ∀ i, TopologicalSpace (ex11Family i)
  | ⟨0, _⟩ | ⟨2, _⟩ => inferInstanceAs (TopologicalSpace Circle)
  | ⟨1, _⟩ => inferInstanceAs (TopologicalSpace PEmpty)

scoped instance instT2SpaceEx11Family : ∀ i, T2Space (ex11Family i)
  | ⟨0, _⟩ | ⟨2, _⟩ => inferInstanceAs (T2Space Circle)
  | ⟨1, _⟩ => inferInstanceAs (T2Space PEmpty)

/-- Local CW complex structure on `ex11Family i`. -/
@[instance_reducible]
def instCWComplexUnivEx11Family : ∀ i, CWComplex (univ : Set (ex11Family i))
  | ⟨0, _⟩ | ⟨2, _⟩ => circleCWComplex_pj
  | ⟨1, _⟩ => CWComplex.ofDiscreteTopology (X := PEmpty)

attribute [local instance] instCWComplexUnivEx11Family

theorem finite_cwComplexUniv_ex11Family : ∀ i, RelCWComplex.Finite (univ : Set (ex11Family i))
  | ⟨0, _⟩ | ⟨2, _⟩ => circleFinite_pj
  | ⟨1, _⟩ => TauCeti.finite_univ_of_discreteTopology (X := PEmpty)

private lemma nontrivial_fundamentalGroup_of_retract {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (i : C(A, B)) (r : C(B, A)) (hri : r.comp i = ContinuousMap.id A)
    (a : A) [Nontrivial (FundamentalGroup A a)] : Nontrivial (FundamentalGroup B (i a)) := by
  have hria : r (i a) = a := ContinuousMap.congr_fun hri a
  exact (show Function.Injective (FundamentalGroup.mapOfEq i (rfl : i a = i a)) from
    fun x y hxy ↦ (FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id r i rfl hria hri x).symm.trans
      ((congrArg (FundamentalGroup.mapOfEq r hria) hxy).trans
        (FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id r i rfl hria hri y))).nontrivial

private lemma joinPow_circle_pathConnected :
    ∀ (m : ℕ), Nonempty (TopJoin.joinPow Circle m) → PathConnectedSpace (TopJoin.joinPow Circle m)
  | 0, h => False.elim (h.elim PEmpty.elim)
  | 1, _ => inferInstanceAs (PathConnectedSpace Circle)
  | m + 2, _ => have _ := joinPow_nonempty (X := Circle) (m + 1) (by omega)
    TopJoin.instPathConnectedSpace

private lemma splittingTerm_ex11_joined_or_subsingleton {α : Type} (r : α → ℕ) (k : α → Fin 3 → ℕ)
    (pt : ∀ a : α, splittingTerm ex11Family (r a) (k a)) (a : α) :
    ∀ x : splittingTerm ex11Family (r a) (k a),
      Joined (TauCeti.WedgeSum.incl pt a x) (TauCeti.WedgeSum.base pt) ∨
        Subsingleton (FundamentalGroup (TauCeti.WedgeSum pt) (TauCeti.WedgeSum.incl pt a x)) := by
  classical
  let _ : ∀ i : Fin 3, CompactSpace (ex11Family i) := fun
    | ⟨0, _⟩ | ⟨2, _⟩ => inferInstanceAs (CompactSpace Circle)
    | ⟨1, _⟩ => @Finite.compactSpace PEmpty.{1} _ Finite.of_subsingleton
  let J := IndexedTopJoin (fun i : Fin 3 ↦ TopJoin.joinPow (ex11Family i) (k a i))
  by_cases hJ : Nonempty J
  · intro x; obtain ⟨i₀, _⟩ := IndexedTopJoin.nonempty_iff.1 hJ
    have _ : PathConnectedSpace J := indexedTopJoin_pathConnectedSpace_of_forall_pathConnected i₀
      fun | ⟨0, _⟩ | ⟨2, _⟩ => joinPow_circle_pathConnected _
          | ⟨1, _⟩ => fun h ↦ ((joinPow_isEmpty_of_isEmpty (X := PEmpty) _).false h.some).elim
    have _ : PathConnectedSpace (splittingTerm ex11Family (r a) (k a)) :=
      iterSuspension_pathConnectedSpace_of_pathConnected (A := J) (r a)
    exact Or.inl <| ((PathConnectedSpace.joined x (pt a)).map
      (TauCeti.WedgeSum.incl pt a).continuous).trans (by rw [TauCeti.WedgeSum.incl_apply_self])
  · have hEmptyJ : IsEmpty J := not_nonempty_iff.1 hJ
    intro x; rcases Nat.lt_trichotomy (r a) 1 with hr0 | hr1 | hr2
    · exact hEmptyJ.elim (cast (by rw [Nat.lt_one_iff.1 hr0, splittingTerm_def]; rfl) x)
    · by_cases hxa : x = pt a
      · subst hxa; rw [TauCeti.WedgeSum.incl_apply_self]; exact Or.inl (Joined.refl _)
      · right; let w₀ := TauCeti.WedgeSum.incl pt a x
        have hdisc : DiscreteTopology (splittingTerm ex11Family (r a) (k a)) :=
          hr1 ▸ @TauCeti.UnreducedSuspension.instDiscreteTopology J _ hEmptyJ
        have hpre_self : TauCeti.WedgeSum.incl pt a ⁻¹' ({w₀} : Set _) = {x} := by
          ext y; exact TauCeti.WedgeSum.incl_inj
        have hpre_ne (b : α) (hba : b ≠ a) : TauCeti.WedgeSum.incl pt b ⁻¹' ({w₀} : Set _) = ∅ := by
          ext y; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          intro hy; rcases TauCeti.WedgeSum.incl_eq_incl_iff.1 hy with ⟨_, hxa'⟩ | hsig
          exacts [hxa hxa', hba (congrArg Sigma.fst hsig)]
        have hclopen : IsClopen ({w₀} : Set (TauCeti.WedgeSum pt)) :=
          ⟨TauCeti.WedgeSum.isClosed_iff.2 fun b ↦ by
            by_cases hba : b = a
            · subst hba; rw [hpre_self]; exact @isClosed_discrete _ _ hdisc _
            · rw [hpre_ne b hba]; exact isClosed_empty,
          TauCeti.WedgeSum.isOpen_iff.2 fun b ↦ by
            by_cases hba : b = a
            · subst hba; rw [hpre_self]; exact @isOpen_discrete _ _ hdisc _
            · rw [hpre_ne b hba]; exact isOpen_empty⟩
        rw [TauCeti.subsingleton_fundamentalGroup_iff]; intro γ
        have hpreγ : γ ⁻¹' ({w₀} : Set (TauCeti.WedgeSum pt)) = univ :=
          (isClopen_iff.1 (hclopen.preimage γ.continuous)).resolve_left
            (Set.nonempty_iff_ne_empty.1 ⟨0, by simp [w₀, γ.source]⟩)
        have hconst : γ = Path.refl w₀ := Path.ext (funext fun t ↦ mem_singleton_iff.1
          (show t ∈ γ ⁻¹' ({w₀} : Set (TauCeti.WedgeSum pt)) from hpreγ.symm ▸ mem_univ t))
        rw [hconst]
    · obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr2
      have _ : PathConnectedSpace (splittingTerm ex11Family (r a) (k a)) :=
        hr' ▸ iterSuspension_pathConnectedSpace_of_two_le (r' + 2) (by omega)
      exact Or.inl <| ((PathConnectedSpace.joined x (pt a)).map
        (TauCeti.WedgeSum.incl pt a).continuous).trans (by rw [TauCeti.WedgeSum.incl_apply_self])

private lemma ex11Complex_props :
    ex11Complex.IsConnected ∧ ex11Complex ≠ ⊥ ∧ IsSVertexDecomposable ex11Complex := by
  have hconn : ex11Complex.IsConnected := isConnected_sup_of_not_disjoint
    (isCone_simplex (Finset.mem_insert_self (0 : Fin 3) {1})).isConnected
    (isCone_simplex (Finset.mem_insert_self (1 : Fin 3) {2})).isConnected
    ⟨1, by simp [vertices_simplex]⟩
  have hv0 : (0 : Fin 3) ∈ ex11Complex.vertices := by
    rw [mem_vertices, ex11Complex, mem_sup, mem_simplex]
    exact Or.inl ⟨Finset.singleton_nonempty _, by simp⟩
  have hv2 : (2 : Fin 3) ∈ ex11Complex.vertices := by
    simp only [mem_vertices, ex11Complex, mem_sup, mem_simplex]
    exact Or.inr ⟨Finset.singleton_nonempty _, by simp⟩
  have hdl : ex11Complex.deletion {0} = simplex ({1, 2} : Finset (Fin 3)) := SetLike.ext fun _ ↦ by
    simp only [mem_deletion, ex11Complex, mem_sup, mem_simplex]; decide +revert
  have hst : ex11Complex.closedStar {2} = simplex ({1, 2} : Finset (Fin 3)) :=
    SetLike.ext fun _ ↦ by
      simp only [mem_closedStar_nonempty, ex11Complex, mem_sup, mem_simplex]; decide +revert
  have hlk : ex11Complex.link {0} = simplex ({1} : Finset (Fin 3)) := SetLike.ext fun _ ↦ by
    simp only [mem_link_nonempty, ex11Complex, mem_sup, mem_simplex]; decide +revert
  exact ⟨hconn, hconn.ne_bot,
    .shed 0 2 hv0 hv2 (hdl ▸ .simplex {1, 2}) (hlk ▸ .simplex {1}) (hdl.trans hst.symm)⟩

/-- Empty-space counterexample to Theorem 1.1: `ex11Complex = ⟨{0, 1}, {1, 2}⟩` is connected,
nonempty, and s-vertex-decomposable, yet for `ex11Family = ![Circle, PEmpty, Circle]`,
`Z*(ex11Complex; ex11Family) ≃ₜ Circle ⊕ Circle`, which is not homotopy equivalent to `PUnit` or
any finite wedge sum of `splittingTerm ex11Family (r a) (k a)` summands. -/
theorem theorem_1_1_empty_counterexample :
    have _ := finite_cwComplexUniv_ex11Family
    ex11Complex.IsConnected ∧ ex11Complex ≠ ⊥ ∧ IsSVertexDecomposable ex11Complex ∧
      Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex ex11Complex ex11Family) ≃ₜ
        Circle ⊕ Circle) ∧
      IsEmpty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex ex11Complex ex11Family) ≃ₕ PUnit) ∧
      ∀ (α : Type) [Finite α] [Nonempty α] (r : α → ℕ) (k : α → Fin 3 → ℕ)
        (pt : ∀ a : α, splittingTerm ex11Family (r a) (k a)),
        IsEmpty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex ex11Complex ex11Family) ≃ₕ
          TauCeti.WedgeSum pt) := by
  have _ := finite_cwComplexUniv_ex11Family
  obtain ⟨hconn, hne, hsvd⟩ := ex11Complex_props
  have hEqSub : IndexedTopJoin.polyhedralJoinEmptySubcomplex ex11Complex ex11Family =
      IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (simplex ({0} : Finset (Fin 3)) ⊔ simplex ({2} : Finset (Fin 3))) ex11Family := by
    refine SetLike.ext fun z ↦ ?_
    simp only [← SetLike.mem_coe, IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex,
      IndexedTopJoin.mem_polyhedralJoinEmpty_iff]
    have hnot1 : (1 : Fin 3) ∉ z.support := fun h1 ↦
      (IndexedTopJoin.coord z 1 (IndexedTopJoin.mem_support_iff.1 h1)).elim
    change z.support ∈ ex11Complex ↔
      z.support ∈ simplex ({0} : Finset (Fin 3)) ⊔ simplex ({2} : Finset (Fin 3))
    generalize z.support = σ at hnot1 ⊢
    simp only [ex11Complex, mem_sup, mem_simplex]; decide +revert
  let eSum := (Homeomorph.setCongr (congrArg SetLike.coe hEqSub)).trans
    ((polyhedralJoinEmptySubcomplex_sup_homeomorph (by
      rw [vertices_simplex, vertices_simplex]; simp)).trans (Homeomorph.sumCongr
      ((polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph 0 ex11Family).trans
        Homeomorph.ulift)
      ((polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph 2 ex11Family).trans
        Homeomorph.ulift)))
  refine ⟨hconn, hne, hsvd, ⟨eSum⟩, ⟨fun eP ↦ ?_⟩, fun α _ _ r k pt ↦ ⟨fun e ↦ ?_⟩⟩
  · have _ : ContractibleSpace (Circle ⊕ Circle) :=
      (eSum.symm.toHomotopyEquiv.trans eP).contractibleSpace
    have hcc : ConnectedSpace (Circle ⊕ Circle) := inferInstance
    rcases isClopen_iff.1 (isClopen_range_inl : IsClopen (range (Sum.inl : Circle →
      Circle ⊕ Circle)))
      with h | h
    · exact (Set.ext_iff.1 h (.inl 1)).1 ⟨1, rfl⟩
    · obtain ⟨c, hc⟩ := (Set.ext_iff.1 h (.inr 1)).2 (mem_univ _); cases hc
  · let e' : (Circle ⊕ Circle) ≃ₕ TauCeti.WedgeSum pt := eSum.symm.toHomotopyEquiv.trans e
    have hjBase : ∀ w : TauCeti.WedgeSum pt, Joined w (TauCeti.WedgeSum.base pt) ∨
        Subsingleton (FundamentalGroup (TauCeti.WedgeSum pt) w) := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base => exact Or.inl (Joined.refl _)
      | incl a x => exact splittingTerm_ex11_joined_or_subsingleton r k pt a x
    have hnotSub (p : Circle ⊕ Circle) :
        ¬ Subsingleton (FundamentalGroup (TauCeti.WedgeSum pt) (e' p)) := fun _ ↦ by
      have hnt : Nontrivial (FundamentalGroup (Circle ⊕ Circle) p) := by
        rcases p with z | z <;> have := Circle.nontrivial_fundamentalGroup z
        · exact nontrivial_fundamentalGroup_of_retract ⟨Sum.inl, continuous_inl⟩
            ⟨Sum.elim id (fun _ ↦ z), continuous_id.sumElim continuous_const⟩ (by ext; rfl) z
        · exact nontrivial_fundamentalGroup_of_retract ⟨Sum.inr, continuous_inr⟩
            ⟨Sum.elim (fun _ ↦ z) id, continuous_const.sumElim continuous_id⟩ (by ext; rfl) z
      exact not_subsingleton_iff_nontrivial.2 hnt
        ((e'.fundamentalGroupMulEquiv p).toEquiv.subsingleton)
    have hjLR : Joined (Sum.inl 1 : Circle ⊕ Circle) (Sum.inr 1) := by
      obtain ⟨γ₀⟩ := ((hjBase (e' (Sum.inl 1))).resolve_right (hnotSub _) |>.trans
        ((hjBase (e' (Sum.inr 1))).resolve_right (hnotSub _)).symm).map e'.invFun.continuous
      obtain ⟨H⟩ := e'.left_inv
      exact Joined.trans ⟨(H.evalAt (Sum.inl 1)).symm⟩ (Joined.trans ⟨γ₀⟩ ⟨H.evalAt (Sum.inr 1)⟩)
    obtain ⟨γ⟩ := hjLR
    rcases isClopen_iff.1 ((isClopen_range_inl :
        IsClopen (range (Sum.inl : Circle → Circle ⊕ Circle))).preimage γ.continuous) with h | h
    · exact (Set.ext_iff.1 h 0).1 ⟨1, by simp [γ.source]⟩
    · obtain ⟨c, hc⟩ := (Set.ext_iff.1 h 1).2 (mem_univ _); simp [γ.target] at hc

/-- Non-vacuity witness instantiating `theorem_1_1_s_vertex_decomposable_splitting` on
`ex11Complex` and `fun _ : Fin 3 ↦ Circle`, witnessing Remark `L825-828` (`2 ≤ r a + ∑ k a`). -/
theorem theorem_1_1_circle_witness :
    let _ := circleCWComplex_pj; have _ := circleFinite_pj
    2 ≤ ex11Complex.vertices.ncard ∧
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (r : α → ℕ) (k : α → Fin 3 → ℕ)
      (pt : ∀ a : α, splittingTerm (fun _ : Fin 3 ↦ Circle) (r a) (k a)),
      (∀ a, pt a ∈ skeletonLT (univ : Set (splittingTerm (fun _ : Fin 3 ↦ Circle) (r a) (k a))) 1) ∧
      (∀ a, 2 ≤ r a + ∑ i : Fin 3, k a i) ∧
      Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex ex11Complex
        (fun _ : Fin 3 ↦ Circle)) ≃ₕ TauCeti.WedgeSum pt) := by
  let _ := circleCWComplex_pj; have _ := circleFinite_pj
  obtain ⟨hconn, hne, hsvd⟩ := ex11Complex_props
  have hv : ex11Complex.vertices = {0, 1, 2} := by
    ext x; simp only [ex11Complex, vertices_sup, vertices_simplex, Set.mem_union, Finset.mem_coe]
    fin_cases x <;> decide
  have htwo : 2 ≤ ex11Complex.vertices.ncard := by rw [hv]; simp
  obtain ⟨α, hF, hN, r, k, pt, hpt, _, htwoR, hE⟩ :=
    theorem_1_1_s_vertex_decomposable_splitting hconn hne hsvd (fun _ : Fin 3 ↦ Circle)
  exact ⟨htwo, α, hF, hN, r, k, pt, hpt, htwoR htwo, hE⟩

end Papers.arxiv_2303_11984

end
