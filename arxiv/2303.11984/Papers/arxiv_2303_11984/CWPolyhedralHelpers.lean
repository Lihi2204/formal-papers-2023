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

public import Papers.arxiv_2303_11984.Splitting
public import PaperLib.Topology.CWComplex.JoinSphere

import TauCeti.Topology.CWComplex.Classical.Image

/-!
# Finite CW Transport and Wedge Gluing Helpers for Polyhedral Joins

Shared finite CW complex transport instances, basepoint homotopy-extension helpers, ternary wedge
recombination, and disjoint-union subcomplex homeomorphisms used in Sections 1 and 4 of Kengo Okura,
*On the Homotopy Type of the Polyhedral Join over the Independence Complex of a Forest*
(`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.homeomorphFiniteCWComplex`,
  `Papers.arxiv_2303_11984.homeomorphFiniteCWComplex_finite`: transport of finite CW structures
  along a homeomorphism.
- `Papers.arxiv_2303_11984.joinPowCW`, `Papers.arxiv_2303_11984.unreducedSuspensionCW`,
  `Papers.arxiv_2303_11984.iterSuspensionCW`: finite CW structures on iterated joins and
  suspensions.
- `Papers.arxiv_2303_11984.hep_inl_pj`: homotopy extension property for a `0`-cell mapped via
  `TopJoin.inl`.
- `Papers.arxiv_2303_11984.wedgeThree_combine_homotopyEquiv`: combining three homotopy
  equivalences over a ternary wedge sum.
- `Papers.arxiv_2303_11984.polyhedralJoinEmptySubcomplexSupHomeomorph`: disjoint union of
  vertex-disjoint subcomplex polyhedral joins.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Section 2 & Theorem 1.1/1.3).

## Formalization notes

None.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex PreAbstractSimplicialComplex
open scoped ContinuousMap BigOperators

namespace Papers.arxiv_2303_11984

universe u v w

private lemma compactSpace_of_cw {A : Type*} [TopologicalSpace A]
    [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)] :
    CompactSpace A :=
  isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set A)))

lemma pathConnectedSpace_of_homeomorph_pj {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [PathConnectedSpace A] (e : A ≃ₜ B) : PathConnectedSpace B :=
  pathConnectedSpace_iff_univ.2 <| by
    simpa [e.surjective.range_eq] using
      (pathConnectedSpace_iff_univ.1 inferInstance).image' e.continuous.continuousOn

private lemma ev_ulift_pj {A : Type u} [TopologicalSpace A] [hCW : CWComplex (univ : Set A)]
    (hFinA : RelCWComplex.Finite (univ : Set A)) :
    Filter.Eventually (fun n ↦ IsEmpty (ULift.{w} (cell (univ : Set A) n))) Filter.atTop :=
  let _ := hFinA.toFiniteDimensional
  (CWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set A))).mono
    fun _ hn ↦ ⟨fun x ↦ hn.false x.down⟩

/-- Transport a finite whole-space CW structure along a homeomorphism `e : A ≃ₜ B`. -/
@[instance_reducible]
def homeomorphFiniteCWComplex {A : Type u} {B : Type (max u w)} [TopologicalSpace A]
    [TopologicalSpace B] [hCW : CWComplex (univ : Set A)]
    [hFinA : RelCWComplex.Finite (univ : Set A)] (e : A ≃ₜ B) : CWComplex (univ : Set B) :=
  let m n (i : cell (univ : Set A) n) :=
    (map (C := (univ : Set A)) n i).trans e.toEquiv.toPartialEquiv
  have hm {n i T} : m n i '' T = e '' (map (C := (univ : Set A)) n i '' T) := by
    simp only [m, PartialEquiv.coe_trans, image_comp]; rfl
  CWComplex.mkFinite (univ : Set B) (fun n ↦ ULift.{w} (cell (univ : Set A) n))
    (fun n i ↦ m n i.down) (ev_ulift_pj hFinA)
    (fun n ↦ @Finite.of_equiv _ _ (hFinA.finite_cell n) Equiv.ulift.symm)
    (fun n i ↦ by simp [m, PartialEquiv.trans_source, RelCWComplex.source_eq])
    (fun n i ↦ e.continuous.comp_continuousOn (RelCWComplex.continuousOn n i.down))
    (fun n i ↦ by
      dsimp only [m]; rw [PartialEquiv.coe_trans_symm, PartialEquiv.trans_target]
      exact (RelCWComplex.continuousOn_symm n i.down).comp
        e.symm.continuous.continuousOn fun _ hy ↦ hy.2)
    (fun ⟨n, i⟩ _ ⟨p, j⟩ _ hne ↦ by
      change Disjoint (m n i.down '' ball 0 1) (m p j.down '' ball 0 1); rw [hm, hm]
      refine (disjoint_image_iff e.injective).2 (RelCWComplex.disjoint_openCell_of_ne fun h ↦ ?_)
      obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.1 h
      exact hne (congrArg _ (ULift.down_injective (eq_of_heq hij))))
    (fun n i _ hx ↦ by
      obtain ⟨_, hJ⟩ := Topology.CWComplex.mapsTo (C := (univ : Set A)) n i.down
      obtain ⟨k, hk, j, _, hxj⟩ := by simpa only [mem_iUnion, exists_prop] using hJ hx
      exact mem_iUnion₂.2 ⟨k, hk, mem_iUnion.2 ⟨⟨j⟩, hm ▸ mem_image_of_mem e hxj⟩⟩)
    (eq_univ_of_forall fun y ↦ by
      obtain ⟨n, i, hxi⟩ := mem_iUnion₂.1
        (CWComplex.union (C := (univ : Set A)) ▸ mem_univ (e.symm y))
      exact mem_iUnion₂.2 ⟨n, ⟨i⟩, hm ▸ ⟨e.symm y, hxi, e.apply_symm_apply y⟩⟩)

/-- Finiteness of `homeomorphFiniteCWComplex`. -/
theorem homeomorphFiniteCWComplex_finite {A : Type u} {B : Type (max u w)}
    [TopologicalSpace A] [TopologicalSpace B] [hCW : CWComplex (univ : Set A)]
    [hFinA : RelCWComplex.Finite (univ : Set A)] (e : A ≃ₜ B) :
    let _ := homeomorphFiniteCWComplex.{u, w} e; RelCWComplex.Finite (univ : Set B) :=
  let _ := homeomorphFiniteCWComplex.{u, w} e
  { eventually_isEmpty_cell := ev_ulift_pj hFinA
    finite_cell := fun n ↦ @Finite.of_equiv _ _ (hFinA.finite_cell n) Equiv.ulift.symm }

lemma homeomorphFiniteCWComplex_mem_skeletonLT_one {A : Type u} {B : Type (max u w)}
    [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B]
    [hCW : CWComplex (univ : Set A)] [hFinA : RelCWComplex.Finite (univ : Set A)]
    (e : A ≃ₜ B) {a : A} (ha : a ∈ skeletonLT (univ : Set A) 1) :
    let _ := homeomorphFiniteCWComplex.{u, w} e; e a ∈ skeletonLT (univ : Set B) 1 := by
  let _ := homeomorphFiniteCWComplex.{u, w} e
  obtain ⟨m, hm, c, hca⟩ := Topology.CWComplex.mem_skeletonLT_iff.1 ha
  refine Topology.CWComplex.mem_skeletonLT_iff.2 ⟨m, hm, ⟨c⟩, ?_⟩
  change e a ∈ ((map (C := (univ : Set A)) m c).trans e.toEquiv.toPartialEquiv) '' ball 0 1
  rw [PartialEquiv.coe_trans, image_comp]; exact mem_image_of_mem e hca

lemma iterSuspension_t2Space (A : Type v) [TopologicalSpace A] [T2Space A] :
    ∀ r : ℕ, T2Space (TopJoin.iterSuspension r A)
  | 0 => inferInstanceAs (T2Space A)
  | r + 1 => have _ := iterSuspension_t2Space A r; TauCeti.UnreducedSuspension.instT2Space

lemma iterSuspension_compactSpace (A : Type v) [TopologicalSpace A] [CompactSpace A] :
    ∀ r : ℕ, CompactSpace (TopJoin.iterSuspension r A)
  | 0 => inferInstanceAs (CompactSpace A)
  | r + 1 => have _ := iterSuspension_compactSpace A r; TauCeti.UnreducedSuspension.instCompactSpace

/-- Finite CW structure on the iterated join power `TopJoin.joinPow X k`. -/
@[instance_reducible]
def joinPowCW (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] :
    ∀ k : ℕ, CWComplex (univ : Set (TopJoin.joinPow X k))
  | 0 => CWComplex.ofDiscreteTopology (X := PEmpty.{u + 1})
  | 1 => hCW
  | k + 2 =>
    have _ := compactSpace_of_cw (A := X)
    let _ := joinPowCW X (k + 1)
    have _ : RelCWComplex.Finite (univ : Set (TopJoin.joinPow X (k + 1))) :=
      Topology.RelCWComplex.finite_of_isCompact isCompact_univ
    TopJoin.cwComplexUniv

/-- Finiteness of `joinPowCW`. -/
lemma joinPowFin (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] (k : ℕ) :
    let _ := joinPowCW X k; RelCWComplex.Finite (univ : Set (TopJoin.joinPow X k)) :=
  have _ := compactSpace_of_cw (A := X)
  let _ := joinPowCW X k
  Topology.RelCWComplex.finite_of_isCompact isCompact_univ

private lemma discrete_uliftBool : DiscreteTopology (ULift.{v} Bool) :=
  Homeomorph.ulift.symm.discreteTopology

private lemma finite_uliftBool : Finite (ULift.{v} Bool) := Finite.of_equiv Bool Equiv.ulift.symm

/-- Finite CW structure on the unreduced suspension `TauCeti.UnreducedSuspension A`. -/
@[instance_reducible]
def unreducedSuspensionCW (A : Type v) [TopologicalSpace A]
    [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)] :
    CWComplex (univ : Set (TauCeti.UnreducedSuspension A)) :=
  let _ := discrete_uliftBool.{v}; have _ := finite_uliftBool.{v}
  let _ : CWComplex (univ : Set (ULift.{v} Bool)) := CWComplex.ofDiscreteTopology
  have _ : RelCWComplex.Finite (univ : Set (ULift.{v} Bool)) :=
    TauCeti.finite_univ_of_discreteTopology
  let _ : CWComplex (univ : Set (TopJoin A (ULift.{v} Bool))) := TopJoin.cwComplexUniv
  have _ : RelCWComplex.Finite (univ : Set (TopJoin A (ULift.{v} Bool))) :=
    TopJoin.finite_cwComplexUniv
  homeomorphFiniteCWComplex.{v, 0} (TopJoin.homeomorphUnreducedSuspension (X := A))

/-- Finite CW structure on the iterated unreduced suspension `TopJoin.iterSuspension r A`. -/
@[instance_reducible]
def iterSuspensionCW (A : Type v) [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)] :
    ∀ r : ℕ, CWComplex (univ : Set (TopJoin.iterSuspension r A))
  | 0 => hCW
  | r + 1 =>
    let _ := iterSuspensionCW A r; have _ := iterSuspension_t2Space A r
    have _ := iterSuspension_compactSpace A r
    have _ : RelCWComplex.Finite (univ : Set (TopJoin.iterSuspension r A)) :=
      Topology.RelCWComplex.finite_of_isCompact isCompact_univ
    unreducedSuspensionCW _

lemma unreducedSuspension_north_mem_skeletonLT_one (A : Type v) [TopologicalSpace A]
    [T2Space A] [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)] :
    let _ := unreducedSuspensionCW A
    (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A) ∈
      skeletonLT (univ : Set (TauCeti.UnreducedSuspension A)) 1 := by
  let _ := discrete_uliftBool.{v}; have _ := finite_uliftBool.{v}
  let _ : CWComplex (univ : Set (ULift.{v} Bool)) := CWComplex.ofDiscreteTopology
  have _ : RelCWComplex.Finite (univ : Set (ULift.{v} Bool)) :=
    TauCeti.finite_univ_of_discreteTopology
  obtain ⟨n, j, hjb⟩ := mem_iUnion₂.1 <| (Topology.CWComplex.iUnion_openCell_eq_complex
    (C := (univ : Set (ULift.{v} Bool)))).symm ▸ mem_univ (ULift.up.{v} true)
  obtain rfl : n = 0 := by
    cases n with
    | zero => rfl
    | succ m => exact ((TauCeti.isEmpty_cell_univ_succ m).false j).elim
  let _ : CWComplex (univ : Set (TopJoin A (ULift.{v} Bool))) := TopJoin.cwComplexUniv
  have _ : RelCWComplex.Finite (univ : Set (TopJoin A (ULift.{v} Bool))) :=
    TopJoin.finite_cwComplexUniv
  have hinr : (TopJoin.inr (ULift.up.{v} true) : TopJoin A (ULift.{v} Bool)) ∈
      skeletonLT (univ : Set (TopJoin A (ULift.{v} Bool))) 1 :=
    Topology.CWComplex.mem_skeletonLT_iff.2 ⟨0, zero_lt_one,
      (TopJoin.cellJoinEquiv 0).symm (TopJoin.JoinCell.inr j), by
      rw [TopJoin.openCell_cellJoinEquiv_symm_inr]; exact mem_image_of_mem TopJoin.inr hjb⟩
  have h := homeomorphFiniteCWComplex_mem_skeletonLT_one.{v, 0}
    (TopJoin.homeomorphUnreducedSuspension (X := A)) hinr
  rwa [TopJoin.homeomorphUnreducedSuspension_inr_true] at h

lemma iterSuspension_north_mem_skeletonLT_one (A : Type v) [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)]
    (r : ℕ) :
    let _ := iterSuspensionCW A (r + 1); have _ := iterSuspension_t2Space A (r + 1)
    (TauCeti.UnreducedSuspension.north : TopJoin.iterSuspension (r + 1) A) ∈
      skeletonLT (univ : Set (TopJoin.iterSuspension (r + 1) A)) 1 := by
  let _ := iterSuspensionCW A r
  have _ := iterSuspension_t2Space A r; have _ := iterSuspension_compactSpace A r
  have _ : RelCWComplex.Finite (univ : Set (TopJoin.iterSuspension r A)) :=
    Topology.RelCWComplex.finite_of_isCompact isCompact_univ
  exact unreducedSuspension_north_mem_skeletonLT_one (TopJoin.iterSuspension r A)

lemma hep_inl_pj {A B : Type v} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    [CWComplex (univ : Set A)] {a : A} (ha : a ∈ skeletonLT (univ : Set A) 1) :
    TauCeti.HasHomotopyExtensionProperty
      ({(TopJoin.inl a : TopJoin A B)} : Set (TopJoin A B)) :=
  TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
    (hasHomotopyExtensionProperty_of_mem_skeletonLT_one ha)

lemma hep_ulift_sphereNorthPole :
    TauCeti.HasHomotopyExtensionProperty
      (Set.singleton (ULift.up.{v} (TauCeti.sphereNorthPole 1))) := by
  let e := (TauCeti.sphereSuspensionHomeomorph 1).trans Homeomorph.ulift.{v}.symm
  have heq : e TauCeti.UnreducedSuspension.north = ULift.up.{v} (TauCeti.sphereNorthPole 1) := by
    rw [Homeomorph.trans_apply, TauCeti.sphereSuspensionHomeomorph_north]; rfl
  exact heq ▸ (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north
    _).of_homeomorph_singleton isClosed_singleton e

lemma joinPow_nonempty {X : Type u} [Nonempty X] :
    ∀ k : ℕ, 1 ≤ k → Nonempty (TopJoin.joinPow X k)
  | 0, hk => by omega
  | 1, _ => inferInstanceAs (Nonempty X)
  | k + 2, _ => have _ := joinPow_nonempty (X := X) (k + 1) (by omega)
    ⟨TopJoin.inr (Classical.arbitrary X)⟩

lemma joinPow_isEmpty_of_isEmpty {X : Type u} [IsEmpty X] :
    ∀ k : ℕ, IsEmpty (TopJoin.joinPow X k)
  | 0 => inferInstanceAs (IsEmpty PEmpty)
  | 1 => inferInstanceAs (IsEmpty X)
  | k + 2 => have _ := joinPow_isEmpty_of_isEmpty (X := X) (k + 1)
    ⟨fun z ↦ by induction z using TopJoin.ind with
      | hinl a => exact (joinPow_isEmpty_of_isEmpty (k + 1)).false a
      | hinr b | hseg _ _ b => exact IsEmpty.false b⟩

lemma iterSuspension_pathConnectedSpace_of_two_le {A : Type v} [TopologicalSpace A] :
    ∀ r : ℕ, 2 ≤ r → PathConnectedSpace (TopJoin.iterSuspension r A)
  | 0, hr | 1, hr => by omega
  | r + 2, _ => have _ : Nonempty (TopJoin.iterSuspension (r + 1) A) :=
      ⟨TauCeti.UnreducedSuspension.north⟩
    TauCeti.UnreducedSuspension.instPathConnectedSpace

lemma iterSuspension_pathConnectedSpace_of_pathConnected {A : Type v}
    [TopologicalSpace A] [PathConnectedSpace A] :
    ∀ r : ℕ, PathConnectedSpace (TopJoin.iterSuspension r A)
  | 0 => inferInstanceAs (PathConnectedSpace A)
  | r + 1 => have _ := iterSuspension_pathConnectedSpace_of_pathConnected (A := A) r
    TauCeti.UnreducedSuspension.instPathConnectedSpace

private lemma indexedTopJoin_fin_pathConnectedSpace_of_forall :
    ∀ (n : ℕ) {Y : Fin n → Type u} [∀ i, TopologicalSpace (Y i)]
      [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)],
      (∃ i, Nonempty (Y i)) → (∀ i, Nonempty (Y i) → PathConnectedSpace (Y i)) →
      PathConnectedSpace (IndexedTopJoin Y)
  | 0, _, _, _, _, ⟨i, _⟩, _ => Fin.elim0 i
  | n + 1, Y, _, _, _, ⟨k, hk⟩, hpc => by
    let JL := IndexedTopJoin (fun i : Fin n ↦ Y i.castSucc)
    have hE := IndexedTopJoin.topJoinFinSuccHomeomorph (X := Y)
    by_cases hR : Nonempty (Y (Fin.last n))
    · by_cases hL : ∃ i : Fin n, Nonempty (Y i.castSucc)
      · have _ : Nonempty JL := IndexedTopJoin.nonempty_iff.2 hL
        exact pathConnectedSpace_of_homeomorph_pj hE
      · have _ : IsEmpty JL := IndexedTopJoin.isEmpty_of_forall fun i ↦
          not_nonempty_iff.1 fun hi ↦ hL ⟨i, hi⟩
        have _ := hpc (Fin.last n) hR
        exact pathConnectedSpace_of_homeomorph_pj (TopJoin.homeomorphEmptyLeft.symm.trans hE)
    · have _ : IsEmpty (Y (Fin.last n)) := not_nonempty_iff.1 hR
      have _ := indexedTopJoin_fin_pathConnectedSpace_of_forall n
        ⟨k.castPred (fun h ↦ hR (h ▸ hk)), by simpa using hk⟩ fun i ↦ hpc i.castSucc
      exact pathConnectedSpace_of_homeomorph_pj (TopJoin.homeomorphEmptyRight.symm.trans hE)

theorem indexedTopJoin_pathConnectedSpace_of_two_nonempty {ι : Type w} [Finite ι]
    {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, T2Space (Y i)] {i₀ j₀ : ι} (hij : i₀ ≠ j₀) [Nonempty (Y i₀)] [Nonempty (Y j₀)] :
    PathConnectedSpace (IndexedTopJoin Y) := by
  classical
  have _ : Nonempty (IndexedTopJoin fun i : {i : ι // i ≠ i₀} ↦ Y i.1) :=
    IndexedTopJoin.nonempty_iff.2 ⟨⟨j₀, hij.symm⟩, inferInstance⟩
  have _ : Nonempty (ULift.{w} (Y i₀)) := ⟨ULift.up (Classical.arbitrary (Y i₀))⟩
  exact pathConnectedSpace_of_homeomorph_pj (IndexedTopJoin.topJoinSubtypeNeHomeomorph i₀)

theorem indexedTopJoin_pathConnectedSpace_of_forall_pathConnected {ι : Type w} [Finite ι]
    {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, T2Space (Y i)] (i₀ : ι) [Nonempty (Y i₀)]
    (hpc : ∀ i, Nonempty (Y i) → PathConnectedSpace (Y i)) :
    PathConnectedSpace (IndexedTopJoin Y) := by
  let _ := Fintype.ofFinite ι; let e := (Fintype.equivFin ι).symm
  have _ : PathConnectedSpace (IndexedTopJoin fun i : Fin (Fintype.card ι) ↦ Y (e i)) :=
    indexedTopJoin_fin_pathConnectedSpace_of_forall (Fintype.card ι)
      ⟨e.symm i₀, by simpa using ‹Nonempty (Y i₀)›⟩ fun i ↦ hpc (e i)
  exact pathConnectedSpace_of_homeomorph_pj (IndexedTopJoin.equivHomeomorph e)

lemma nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot {ι : Type w} [Finite ι]
    {L : PreAbstractSimplicialComplex ι} (hL : L ≠ ⊥) {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] :
    Nonempty ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L X) := by
  obtain ⟨σ, hσ⟩ : L.faces.Nonempty := Set.nonempty_iff_ne_empty.2 fun h ↦ hL <|
    SetLike.ext fun τ ↦ ⟨fun hτ ↦ by change τ ∈ L.faces at hτ; rw [h] at hτ; exact hτ, False.elim⟩
  obtain ⟨i, hi⟩ := (L.isRelLowerSet_faces hσ).1
  refine ⟨⟨IndexedTopJoin.inl i (Classical.arbitrary (X i)), ?_⟩⟩
  rw [← SetLike.mem_coe, IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex,
    IndexedTopJoin.mem_polyhedralJoinEmpty_iff]
  have hs : (IndexedTopJoin.inl i (Classical.arbitrary (X i)) : IndexedTopJoin X).support =
      {i} := by
    ext j; simp only [IndexedTopJoin.mem_support_iff, Finset.mem_singleton]
    exact ⟨fun hj ↦ by_contra fun hn ↦ by simp [IndexedTopJoin.weight_inl_of_ne hn] at hj,
      fun hj ↦ by subst hj; simp⟩
  exact hs ▸ (L.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hi) ⟨i, by simp⟩

/-- Disjoint union decomposition of `polyhedralJoinEmptySubcomplex (L₁ ⊔ L₂) X` for
vertex-disjoint subcomplexes `L₁` and `L₂`. -/
def polyhedralJoinEmptySubcomplexSupHomeomorph {ι : Type w} [Finite ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    {L₁ L₂ : PreAbstractSimplicialComplex ι} (hdis : Disjoint L₁.vertices L₂.vertices) :
    ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (L₁ ⊔ L₂) X) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X) ⊕
        ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L₂ X) := by
  have hcp (L : PreAbstractSimplicialComplex ι) :
      CompactSpace ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L X) :=
    isCompact_iff_compactSpace.1 (IsClosed.isCompact <| by
      rw [IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex]
      exact IndexedTopJoin.isClosed_polyhedralJoinEmpty L)
  have _ := hcp L₁; have _ := hcp L₂
  let invF : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X) ⊕
      ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex L₂ X) →
      ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (L₁ ⊔ L₂) X) :=
    Sum.elim (fun a ↦ ⟨a.1, prop_4_2_subcomplex le_sup_left a.2⟩)
      (fun b ↦ ⟨b.1, prop_4_2_subcomplex le_sup_right b.2⟩)
  have hinf : IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X ⊓
      IndexedTopJoin.polyhedralJoinEmptySubcomplex L₂ X = ⊥ := by
    rw [← prop_4_2_inter, inf_eq_bot_iff_disjoint_vertices.2 hdis,
      IndexedTopJoin.polyhedralJoinEmptySubcomplex_bot]
  have hinj : Function.Injective invF := by
    rintro (a | a) (b | b) hab
    · simp only [invF, Sum.elim_inl] at hab
      exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj hab))
    · have hm : a.1 ∈ IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X ⊓
          IndexedTopJoin.polyhedralJoinEmptySubcomplex L₂ X :=
            ⟨a.2, (congrArg Subtype.val hab) ▸ b.2⟩
      rw [hinf] at hm; exact hm.elim
    · have hm : a.1 ∈ IndexedTopJoin.polyhedralJoinEmptySubcomplex L₁ X ⊓
          IndexedTopJoin.polyhedralJoinEmptySubcomplex L₂ X :=
        ⟨(congrArg Subtype.val hab).symm ▸ b.2, a.2⟩
      rw [hinf] at hm; exact hm.elim
    · simp only [invF, Sum.elim_inr] at hab
      exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj hab))
  have hsurj : Function.Surjective invF := fun ⟨z, hz⟩ ↦ by
    rw [prop_4_2_union L₁ L₂, ← SetLike.mem_coe, CWComplex.Subcomplex.coe_sup] at hz
    exact hz.elim (fun h1 ↦ ⟨Sum.inl ⟨z, h1⟩, rfl⟩) (fun h2 ↦ ⟨Sum.inr ⟨z, h2⟩, rfl⟩)
  exact (((continuous_subtype_val.subtype_mk _).sumElim
    (continuous_subtype_val.subtype_mk _)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective invF ⟨hinj, hsurj⟩)).symm

/-- Triple-sum basepoint constructor over `(α₀ ⊕ α₁) ⊕ α₂`. -/
@[expose] def sumThreePt {α₀ α₁ α₂ : Type} {F : (α₀ ⊕ α₁) ⊕ α₂ → Type v}
    (p₀ : ∀ a, F (.inl (.inl a))) (p₁ : ∀ b, F (.inl (.inr b))) (p₂ : ∀ c, F (.inr c)) :
    ∀ p : (α₀ ⊕ α₁) ⊕ α₂, F p
  | .inl (.inl a) => p₀ a | .inl (.inr b) => p₁ b | .inr c => p₂ c

private def wedgeThreeWedgeSumHomeomorph {α₀ α₁ α₂ : Type} {F : (α₀ ⊕ α₁) ⊕ α₂ → Type v}
    [∀ p, TopologicalSpace (F p)] (pt : ∀ p, F p) :
    TauCeti.WedgeSum (wedgeThreePt
      (TauCeti.WedgeSum.base fun a : α₀ ↦ pt (.inl (.inl a)))
      (TauCeti.WedgeSum.base fun b : α₁ ↦ pt (.inl (.inr b)))
      (TauCeti.WedgeSum.base fun c : α₂ ↦ pt (.inr c))) ≃ₜ TauCeti.WedgeSum pt :=
  let p₀ : ∀ a : α₀, F (.inl (.inl a)) := fun a ↦ pt (.inl (.inl a))
  let p₁ : ∀ b : α₁, F (.inl (.inr b)) := fun b ↦ pt (.inl (.inr b))
  let p₂ : ∀ c : α₂, F (.inr c) := fun c ↦ pt (.inr c)
  let q := wedgeThreePt (TauCeti.WedgeSum.base p₀) (TauCeti.WedgeSum.base p₁)
    (TauCeti.WedgeSum.base p₂)
  let toF : C(TauCeti.WedgeSum q, TauCeti.WedgeSum pt) := TauCeti.WedgeSum.lift (fun
    | ⟨0, _⟩ => TauCeti.WedgeSum.lift (fun a ↦ TauCeti.WedgeSum.incl pt (.inl (.inl a)))
        (TauCeti.WedgeSum.base pt) (fun _ ↦ TauCeti.WedgeSum.incl_apply_self _)
    | ⟨1, _⟩ => TauCeti.WedgeSum.lift (fun b ↦ TauCeti.WedgeSum.incl pt (.inl (.inr b)))
        (TauCeti.WedgeSum.base pt) (fun _ ↦ TauCeti.WedgeSum.incl_apply_self _)
    | ⟨2, _⟩ => TauCeti.WedgeSum.lift (fun c ↦ TauCeti.WedgeSum.incl pt (.inr c))
        (TauCeti.WedgeSum.base pt) (fun _ ↦ TauCeti.WedgeSum.incl_apply_self _))
    (TauCeti.WedgeSum.base pt) fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => TauCeti.WedgeSum.lift_base _ _ _
  let invF : C(TauCeti.WedgeSum pt, TauCeti.WedgeSum q) := TauCeti.WedgeSum.lift (fun
    | .inl (.inl a) => (TauCeti.WedgeSum.incl q 0).comp (TauCeti.WedgeSum.incl p₀ a)
    | .inl (.inr b) => (TauCeti.WedgeSum.incl q 1).comp (TauCeti.WedgeSum.incl p₁ b)
    | .inr c => (TauCeti.WedgeSum.incl q 2).comp (TauCeti.WedgeSum.incl p₂ c))
    (TauCeti.WedgeSum.base q) fun
      | .inl (.inl a) => by
          change TauCeti.WedgeSum.incl q 0 (TauCeti.WedgeSum.incl p₀ a (p₀ a)) = _
          rw [TauCeti.WedgeSum.incl_apply_self (x := p₀) a]
          exact TauCeti.WedgeSum.incl_apply_self 0
      | .inl (.inr b) => by
          change TauCeti.WedgeSum.incl q 1 (TauCeti.WedgeSum.incl p₁ b (p₁ b)) = _
          rw [TauCeti.WedgeSum.incl_apply_self (x := p₁) b]
          exact TauCeti.WedgeSum.incl_apply_self 1
      | .inr c => by
          change TauCeti.WedgeSum.incl q 2 (TauCeti.WedgeSum.incl p₂ c (p₂ c)) = _
          rw [TauCeti.WedgeSum.incl_apply_self (x := p₂) c]
          exact TauCeti.WedgeSum.incl_apply_self 2
  { toFun := toF, invFun := invF, continuous_toFun := toF.2, continuous_invFun := invF.2
    left_inv w := by
      dsimp only [toF, invF, q, p₀, p₁, p₂]
      induction w using TauCeti.WedgeSum.ind with
      | base => simp
      | incl j u =>
        fin_cases j <;> induction u using TauCeti.WedgeSum.ind with
          | base => simp only [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_base]
                    exact (TauCeti.WedgeSum.incl_apply_self _).symm
          | incl _ _ => simp
    right_inv w := by
      dsimp only [toF, invF, q, p₀, p₁, p₂]
      induction w using TauCeti.WedgeSum.ind with
      | base => simp
      | incl p _ => rcases p with (_ | _) | _ <;> simp }

/-- Combine homotopy equivalences for three summands of a ternary wedge into a single indexed
wedge sum over `(α₀ ⊕ α₁) ⊕ α₂`. -/
theorem wedgeThree_combine_homotopyEquiv {A₀ A₁ A₂ : Type v}
    [TopologicalSpace A₀] [TopologicalSpace A₁] [TopologicalSpace A₂]
    [T2Space A₀] [T2Space A₁] [T2Space A₂] {a₀ : A₀} {a₁ : A₁} {a₂ : A₂}
    (ha₀ : TauCeti.HasHomotopyExtensionProperty {a₀})
    (ha₁ : TauCeti.HasHomotopyExtensionProperty {a₁})
    (ha₂ : TauCeti.HasHomotopyExtensionProperty {a₂})
    {α₀ α₁ α₂ : Type}
    {F : (α₀ ⊕ α₁) ⊕ α₂ → Type v} [∀ p, TopologicalSpace (F p)] [∀ p, T2Space (F p)]
    [∀ p, CWComplex (univ : Set (F p))] [∀ p, PathConnectedSpace (F p)]
    (pt : ∀ p, F p) (hpt : ∀ p, pt p ∈ skeletonLT (univ : Set (F p)) 1)
    (e₀ : A₀ ≃ₕ TauCeti.WedgeSum fun a : α₀ ↦ pt (.inl (.inl a)))
    (e₁ : A₁ ≃ₕ TauCeti.WedgeSum fun b : α₁ ↦ pt (.inl (.inr b)))
    (e₂ : A₂ ≃ₕ TauCeti.WedgeSum fun c : α₂ ↦ pt (.inr c)) :
    Nonempty (TauCeti.WedgeSum (wedgeThreePt a₀ a₁ a₂) ≃ₕ TauCeti.WedgeSum pt) := by
  let pt₀ : ∀ a : α₀, F (.inl (.inl a)) := fun a ↦ pt (.inl (.inl a))
  let pt₁ : ∀ b : α₁, F (.inl (.inr b)) := fun b ↦ pt (.inl (.inr b))
  let pt₂ : ∀ c : α₂, F (.inr c) := fun c ↦ pt (.inr c)
  let _ : ∀ j : Fin 3, PathConnectedSpace (wedgeThreeFamily (TauCeti.WedgeSum pt₀)
      (TauCeti.WedgeSum pt₁) (TauCeti.WedgeSum pt₂) j)
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => TauCeti.WedgeSum.instPathConnectedSpace
  have hhepDst : ∀ j : Fin 3, TauCeti.HasHomotopyExtensionProperty (Set.singleton
      (wedgeThreePt (TauCeti.WedgeSum.base pt₀) (TauCeti.WedgeSum.base pt₁)
        (TauCeti.WedgeSum.base pt₂) j)) := fun
    | ⟨0, _⟩ => TauCeti.WedgeSum.hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton)
        fun a ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hpt (.inl (.inl a)))
    | ⟨1, _⟩ => TauCeti.WedgeSum.hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton)
        fun b ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hpt (.inl (.inr b)))
    | ⟨2, _⟩ => TauCeti.WedgeSum.hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton)
        fun c ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hpt (.inr c))
  obtain ⟨eCongr⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (x := wedgeThreePt a₀ a₁ a₂) (y := wedgeThreePt (TauCeti.WedgeSum.base pt₀)
      (TauCeti.WedgeSum.base pt₁) (TauCeti.WedgeSum.base pt₂))
    (fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => isClosed_singleton)
    (fun | ⟨0, _⟩ => ha₀ | ⟨1, _⟩ => ha₁ | ⟨2, _⟩ => ha₂)
    (fun | ⟨0, _⟩ => TauCeti.WedgeSum.isClosed_base pt₀ fun _ ↦ isClosed_singleton
         | ⟨1, _⟩ => TauCeti.WedgeSum.isClosed_base pt₁ fun _ ↦ isClosed_singleton
         | ⟨2, _⟩ => TauCeti.WedgeSum.isClosed_base pt₂ fun _ ↦ isClosed_singleton)
    hhepDst (fun | ⟨0, _⟩ => e₀ | ⟨1, _⟩ => e₁ | ⟨2, _⟩ => e₂)
  exact ⟨eCongr.trans (wedgeThreeWedgeSumHomeomorph pt).toHomotopyEquiv⟩

end Papers.arxiv_2303_11984

end
