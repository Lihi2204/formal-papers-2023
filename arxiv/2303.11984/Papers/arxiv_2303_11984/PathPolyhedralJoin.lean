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

public import Papers.arxiv_2303_11984.PathCoeff

/-!
# Explicit Homotopy Type of Polyhedral Joins over Path Graphs (Theorem 1.3)

Formalization of Theorem 1.3 (`\label{LnX homotopy}`, `L170-185`, `L830-932`) and its `n = 4`
empty-space counterexample from Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the
Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.theorem_1_3_path_small`: explicit homeomorphisms for `n = 1, 2, 3`.
- `Papers.arxiv_2303_11984.theorem_1_3_path_large`: homotopy equivalence for `n ≥ 4` and
  nonempty finite Hausdorff CW complex `X`.
- `Papers.arxiv_2303_11984.theorem_1_3_empty_counterexample`: counterexample at `n = 4` when
  `X = PEmpty`.
- `Papers.arxiv_2303_11984.theorem_1_3_circle_witness`: non-vacuity witness on `Circle` at
  `n = 4`.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Theorem 1.3, `L170-185`,
  `L830-932`).

## Formalization notes

- Theorem 1.3 (`L170-182`) implicitly assumes `X` is nonempty when `n ≥ 4`: for `n = 4` and
  `X = PEmpty`, `Z*(I(L_4); PEmpty)` is empty while `pathCoeff 4 1 1 = 2` contributes nonempty
  `S⁰`-summands `Σ PEmpty` in `Y_4` (`theorem_1_3_empty_counterexample`). The small cases
  `n = 1, 2, 3` hold unconditionally (`theorem_1_3_path_small`), and `n ≥ 4` holds under
  `[Nonempty X]` (`theorem_1_3_path_large`).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex PreAbstractSimplicialComplex
open scoped ContinuousMap BigOperators

namespace Papers.arxiv_2303_11984

universe u

private lemma compactSpace_of_cw13 {A : Type*} [TopologicalSpace A]
    [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)] :
    CompactSpace A :=
  isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set A)))

/-- Theorem 1.3 (`n = 1, 2, 3`, `L174-178`, `L831-839`), holding
unconditionally for every finite Hausdorff CW complex `X` (including `X = ∅`). -/
theorem theorem_1_3_path_small (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] :
    Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (SimpleGraph.pathGraph 1).indepComplex.toPreAbstractSimplicialComplex
      (fun _ : Fin 1 ↦ X)) ≃ₜ X) ∧
    Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (SimpleGraph.pathGraph 2).indepComplex.toPreAbstractSimplicialComplex
      (fun _ : Fin 2 ↦ X)) ≃ₜ X ⊕ X) ∧
    Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (SimpleGraph.pathGraph 3).indepComplex.toPreAbstractSimplicialComplex
      (fun _ : Fin 3 ↦ X)) ≃ₜ TopJoin X X ⊕ X) := by
  have _ := compactSpace_of_cw13 (A := X)
  have h1 : (SimpleGraph.pathGraph 1).indepComplex.toPreAbstractSimplicialComplex =
      simplex ({0} : Finset (Fin 1)) := SetLike.ext fun σ ↦ by
    simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_indepComplex_iff, mem_simplex]
    exact ⟨fun ⟨hne, _⟩ ↦ ⟨hne, fun x _ ↦ by rw [Fin.eq_zero x]; exact Finset.mem_singleton_self 0⟩,
      fun ⟨hne, _⟩ ↦ ⟨hne, fun x _ y _ hxy _ ↦ absurd (Subsingleton.elim x y) hxy⟩⟩
  have h2 : (SimpleGraph.pathGraph 2).indepComplex.toPreAbstractSimplicialComplex =
      simplex ({0} : Finset (Fin 2)) ⊔ simplex ({1} : Finset (Fin 2)) := SetLike.ext fun σ ↦ by
    simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_indepComplex_iff, mem_sup, mem_simplex, SimpleGraph.IsIndepSet,
      Set.Pairwise, Finset.mem_coe, SimpleGraph.pathGraph_adj]; decide +revert
  have h3 : (SimpleGraph.pathGraph 3).indepComplex.toPreAbstractSimplicialComplex =
      simplex ({0, 2} : Finset (Fin 3)) ⊔ simplex ({1} : Finset (Fin 3)) := SetLike.ext fun σ ↦ by
    simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_indepComplex_iff, mem_sup, mem_simplex, SimpleGraph.IsIndepSet,
      Set.Pairwise, Finset.mem_coe, SimpleGraph.pathGraph_adj]; decide +revert
  have e1 : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (SimpleGraph.pathGraph 1).indepComplex.toPreAbstractSimplicialComplex
      (fun _ : Fin 1 ↦ X)) ≃ₜ X :=
    ((Homeomorph.setCongr (congrArg SetLike.coe (congrArg
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex · _) h1))).trans
      (polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph 0 (fun _ : Fin 1 ↦ X))).trans
      Homeomorph.ulift
  have e2 : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (SimpleGraph.pathGraph 2).indepComplex.toPreAbstractSimplicialComplex
      (fun _ : Fin 2 ↦ X)) ≃ₜ X ⊕ X :=
    ((Homeomorph.setCongr (congrArg SetLike.coe (congrArg
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex · _) h2))).trans
      (polyhedralJoinEmptySubcomplex_sup_homeomorph (by
        rw [vertices_simplex, vertices_simplex]; simp))).trans (Homeomorph.sumCongr
      ((polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph 0 _).trans Homeomorph.ulift)
      ((polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph 1 _).trans Homeomorph.ulift))
  let f02 : Bool → Fin 3 := fun | false => 0 | true => 2
  have hf02 : Function.Injective f02 := fun | false, false, _ => rfl | true, true, _ => rfl
  let KBool := simplex (Finset.univ : Finset Bool)
  have hmap02 : simplex ({0, 2} : Finset (Fin 3)) = KBool.map f02 := SetLike.ext fun σ ↦ by
    rw [mem_map_iff, mem_simplex]; refine ⟨fun ⟨hσne, hsub⟩ ↦ ?_, ?_⟩
    · refine ⟨Finset.univ.filter (fun b ↦ f02 b ∈ σ), mem_simplex.2 ⟨?_, Finset.subset_univ _⟩,
        ?_⟩
      · obtain ⟨x, hx⟩ := hσne
        rcases Finset.mem_insert.1 (hsub hx) with rfl | hx2
        · exact ⟨false, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
        · rw [Finset.mem_singleton.1 hx2] at hx
          exact ⟨true, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
      · ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨b, hb, hbx⟩ ↦ hbx ▸ hb, fun hx ↦ by
          rcases Finset.mem_insert.1 (hsub hx) with rfl | hx2
          · exact ⟨false, hx, rfl⟩
          · rw [Finset.mem_singleton.1 hx2] at hx ⊢; exact ⟨true, hx, rfl⟩⟩
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨(mem_simplex.1 hτ).1.image _, fun x hx ↦ ?_⟩
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hx; cases b <;> simp [f02]
  have hUniv : (IndexedTopJoin.polyhedralJoinEmptySubcomplex KBool (fun _ : Bool ↦ X) :
      Set (IndexedTopJoin fun _ : Bool ↦ X)) = univ := by
    rw [IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex,
      IndexedTopJoin.polyhedralJoinEmpty_simplex, Finset.coe_univ,
      IndexedTopJoin.polyhedralFace_univ]
  let _ : Unique {i : Bool // i ≠ true} :=
    ⟨⟨⟨false, by decide⟩⟩, fun ⟨b, hb⟩ ↦ Subtype.ext (by cases b <;> simp_all)⟩
  have e02 : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (simplex ({0, 2} : Finset (Fin 3))) (fun _ : Fin 3 ↦ X)) ≃ₜ TopJoin X X :=
    (((Homeomorph.setCongr (congrArg SetLike.coe (congrArg
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex · _) hmap02))).trans
      (polyhedralJoinEmptySubcomplex_map_homeomorph KBool hf02 fun _ : Fin 3 ↦ X)).trans
      ((Homeomorph.setCongr hUniv).trans
        (Homeomorph.Set.univ (IndexedTopJoin fun _ : Bool ↦ X)))).trans
      ((IndexedTopJoin.topJoinSubtypeNeHomeomorph (X := fun _ : Bool ↦ X) true).symm.trans
        (TopJoin.congrHomeomorph IndexedTopJoin.uniqueHomeomorph Homeomorph.ulift))
  have e3 : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (SimpleGraph.pathGraph 3).indepComplex.toPreAbstractSimplicialComplex
      (fun _ : Fin 3 ↦ X)) ≃ₜ TopJoin X X ⊕ X :=
    ((Homeomorph.setCongr (congrArg SetLike.coe (congrArg
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex · _) h3))).trans
      (polyhedralJoinEmptySubcomplex_sup_homeomorph (by
        rw [vertices_simplex, vertices_simplex]; simp))).trans (Homeomorph.sumCongr e02
      ((polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph 1 _).trans Homeomorph.ulift))
  exact ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩

private def idx1Equiv : PUnit.{1} ≃ PathWedgeIdx 1 where
  toFun _ := ⟨(1, 0), ⟨0, by simp [pathCoeff_def, zChoose_def]⟩⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv := fun ⟨(k, r), j⟩ ↦ by
    have hbd := bounds_of_pathCoeff_pos (Fin.pos j); dsimp only at hbd
    have hk : k.1 = 1 := by omega
    have hr : r.1 = 0 := by omega
    have hpc : pathCoeff 1 k.1 r.1 = 1 := by
      rw [hk, hr]; simp [pathCoeff_def, zChoose_def]
    have hj0 : j.1 = 0 := by have hlt : j.1 < pathCoeff 1 k.1 r.1 := j.isLt; omega
    exact pathWedgeIdx_ext hk.symm hr.symm hj0.symm

private def idx2Equiv : Fin 3 ≃ PathWedgeIdx 2 where
  toFun
    | ⟨0, _⟩ => ⟨(1, 0), ⟨0, by simp [pathCoeff_def, zChoose_def]⟩⟩
    | ⟨1, _⟩ => ⟨(1, 0), ⟨1, by simp [pathCoeff_def, zChoose_def]⟩⟩
    | ⟨2, _⟩ => ⟨(0, 1), ⟨0, by simp [pathCoeff_def, zChoose_def]⟩⟩
  invFun := fun ⟨(k, r), j⟩ ↦ if k.1 = 1 ∧ r.1 = 0 then (if j.1 = 0 then 0 else 1) else 2
  left_inv x := by fin_cases x <;> rfl
  right_inv := fun ⟨(k, r), j⟩ ↦ by
    have hbd := bounds_of_pathCoeff_pos (Fin.pos j); dsimp only at hbd
    rcases (by omega : (k.1 = 1 ∧ r.1 = 0) ∨ (k.1 = 0 ∧ r.1 = 1)) with ⟨hk, hr⟩ | ⟨hk, hr⟩
    · have hpc : pathCoeff 2 k.1 r.1 = 2 := by rw [hk, hr]; simp [pathCoeff_def, zChoose_def]
      rcases (by have hlt : j.1 < pathCoeff 2 k.1 r.1 := j.isLt; omega :
          j.1 = 0 ∨ j.1 = 1) with h0 | h1
      · simp only [hk, hr, and_self, ↓reduceIte, h0]
        exact pathWedgeIdx_ext hk.symm hr.symm h0.symm
      · simp only [hk, hr, and_self, ↓reduceIte, h1]
        exact pathWedgeIdx_ext hk.symm hr.symm h1.symm
    · have hpc : pathCoeff 2 k.1 r.1 = 1 := by rw [hk, hr]; simp [pathCoeff_def, zChoose_def]
      have hj0 : j.1 = 0 := by have hlt : j.1 < pathCoeff 2 k.1 r.1 := j.isLt; omega
      simp only [hk, hr]; exact pathWedgeIdx_ext hk.symm hr.symm hj0.symm

private def idx3Equiv : Fin 3 ≃ PathWedgeIdx 3 where
  toFun
    | ⟨0, _⟩ => ⟨(2, 0), ⟨0, by simp [pathCoeff_def, zChoose_def]⟩⟩
    | ⟨1, _⟩ => ⟨(1, 0), ⟨0, by simp [pathCoeff_def, zChoose_def]⟩⟩
    | ⟨2, _⟩ => ⟨(0, 1), ⟨0, by simp [pathCoeff_def, zChoose_def]⟩⟩
  invFun := fun ⟨(k, r), _⟩ ↦
    if k.1 = 2 ∧ r.1 = 0 then 0 else if k.1 = 1 ∧ r.1 = 0 then 1 else 2
  left_inv x := by fin_cases x <;> rfl
  right_inv := fun ⟨(k, r), j⟩ ↦ by
    have hbd := bounds_of_pathCoeff_pos (Fin.pos j); dsimp only at hbd
    rcases (by omega : (k.1 = 2 ∧ r.1 = 0) ∨ (k.1 = 1 ∧ r.1 = 0) ∨
        (k.1 = 0 ∧ r.1 = 1)) with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩
    · have hpc : pathCoeff 3 k.1 r.1 = 1 := by rw [hk, hr]; simp [pathCoeff_def, zChoose_def]
      have hj0 : j.1 = 0 := by have hlt : j.1 < pathCoeff 3 k.1 r.1 := j.isLt; omega
      simp only [hk, hr, and_self, ↓reduceIte]; exact pathWedgeIdx_ext hk.symm hr.symm hj0.symm
    · have hpc : pathCoeff 3 k.1 r.1 = 1 := by rw [hk, hr]; simp [pathCoeff_def, zChoose_def]
      have hj0 : j.1 = 0 := by have hlt : j.1 < pathCoeff 3 k.1 r.1 := j.isLt; omega
      simp only [hk, hr, and_self, ↓reduceIte]; exact pathWedgeIdx_ext hk.symm hr.symm hj0.symm
    · have hpc : pathCoeff 3 k.1 r.1 = 1 := by rw [hk, hr]; simp [pathCoeff_def, zChoose_def]
      have hj0 : j.1 = 0 := by have hlt : j.1 < pathCoeff 3 k.1 r.1 := j.isLt; omega
      simp only [hk, hr]; exact pathWedgeIdx_ext hk.symm hr.symm hj0.symm

private lemma path_susp_join_of_sum_homeomorph (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCWX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)] [Nonempty X]
    {m k₀ : ℕ} (hm : 2 ≤ m) (_hk₀ : 1 ≤ k₀) (A : Type u) [TopologicalSpace A] [T2Space A]
    [hCWA : CWComplex (univ : Set A)] [hFinA : RelCWComplex.Finite (univ : Set A)] [Nonempty A]
    (eA : A ≃ₜ TopJoin.joinPow X k₀)
    (eSum : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (SimpleGraph.pathGraph m).indepComplex.toPreAbstractSimplicialComplex
      (fun _ : Fin m ↦ X)) ≃ₜ A ⊕ X)
    (idx : Fin 3 ≃ PathWedgeIdx m)
    (h0k : (idx 0).1.1.1 = k₀) (h0r : (idx 0).1.2.1 = 0)
    (h1k : (idx 1).1.1.1 = 1) (h1r : (idx 1).1.2.1 = 0)
    (h2k : (idx 2).1.1.1 = 0) (h2r : (idx 2).1.2.1 = 1) :
    (∃ ptS : ∀ i : PathWedgeIdx m, pathSummand X i.1.1 (i.1.2 + 1),
      (∀ i, ptS i ∈ skeletonLT (univ : Set (pathSummand X i.1.1 (i.1.2 + 1))) 1) ∧
      Nonempty (TauCeti.UnreducedSuspension ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (SimpleGraph.pathGraph m).indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin m ↦ X)) ≃ₕ TauCeti.WedgeSum ptS)) ∧
    (∃ ptJ : ∀ i : PathWedgeIdx m, pathSummand X (i.1.1 + 1) i.1.2,
      (∀ i, ptJ i ∈ skeletonLT (univ : Set (pathSummand X (i.1.1 + 1) i.1.2)) 1) ∧
      Nonempty (TopJoin ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (SimpleGraph.pathGraph m).indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin m ↦ X)) X ≃ₕ TauCeti.WedgeSum ptJ)) := by
  have _ := compactSpace_of_cw13 (A := X)
  obtain ⟨eDS⟩ := prop_2_3_disjoint_suspension_ulift (X := A) (Y := X)
  let ptS : ∀ i : PathWedgeIdx m, pathSummand X i.1.1 (i.1.2 + 1) :=
    fun _ ↦ TauCeti.UnreducedSuspension.north
  have hptS : ∀ i, ptS i ∈ skeletonLT (univ : Set _) 1 := fun i ↦
    pathSummand_north_mem_skeletonLT_one (i.1.1.1) (i.1.2.1)
  have _ (i : PathWedgeIdx m) : PathConnectedSpace (pathSummand X i.1.1 (i.1.2 + 1)) :=
    pathSummand_pathConnectedSpace (by have := pathWedgeIdx_one_le (by omega) i; omega)
  let fS : ∀ j : Fin 3,
      wedgeThreeFamily (TauCeti.UnreducedSuspension A) (TauCeti.UnreducedSuspension X)
        (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) j ≃ₜ
      pathSummand X (idx j).1.1 ((idx j).1.2 + 1)
    | ⟨0, _⟩ => eA.unreducedSuspensionCongr.trans
        (pathSummandCast (k₁ := k₀) (r₁ := 1) h0k.symm (by simp [h0r]))
    | ⟨1, _⟩ => pathSummandCast (k₁ := 1) (r₁ := 1) h1k.symm (by simp [h1r])
    | ⟨2, _⟩ => (iterSuspension_pempty_homeomorph_sphere 2).symm.trans
        (pathSummandCast (k₁ := 0) (r₁ := 2) h2k.symm (by simp [h2r]))
  let _ : ∀ j : Fin 3, T2Space (wedgeThreeFamily (TauCeti.UnreducedSuspension A)
      (TauCeti.UnreducedSuspension X) (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) j)
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => inferInstance
  let ptW3 := wedgeThreePt (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A)
    (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension X)
    (ULift.up.{u} (TauCeti.sphereNorthPole 1))
  obtain ⟨eCS⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (x := ptW3) (y := fun j ↦ ptS (idx j))
    (fun _ ↦ isClosed_singleton)
    (fun | ⟨0, _⟩ | ⟨1, _⟩ => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _
         | ⟨2, _⟩ => hep_ulift_sphereNorthPole)
    (fun _ ↦ isClosed_singleton) (fun j ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one
      (hptS (idx j))) (fun j ↦ (fS j).toHomotopyEquiv)
  obtain ⟨y₁, y₂, hy₁, hy₂, ⟨eDJ⟩⟩ := prop_2_3_disjoint_join (X := A) (Y := X) (Z := X)
  have _ (i : PathWedgeIdx m) : Nonempty (pathSummand X (i.1.1 + 1) i.1.2) :=
    pathSummand_nonempty (by omega)
  choose ptJ hptJ using fun i : PathWedgeIdx m ↦ Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (univ : Set (pathSummand X (i.1.1 + 1) i.1.2)))
    ⟨Classical.arbitrary (pathSummand X (i.1.1 + 1) i.1.2), mem_univ _⟩
  have _ (i : PathWedgeIdx m) : PathConnectedSpace (pathSummand X (i.1.1 + 1) i.1.2) :=
    pathSummand_pathConnectedSpace (by have := pathWedgeIdx_one_le (by omega) i; omega)
  let fJ : ∀ j : Fin 3, Topology.Homotopy.TwoPointGluing.wedgeFamily (TopJoin A X)
      (TopJoin X X) X j ≃ₜ pathSummand X ((idx j).1.1 + 1) (idx j).1.2
    | ⟨0, _⟩ => (TopJoin.congrHomeomorph eA (Homeomorph.refl X)).trans
        ((TopJoin.joinPowSuccHomeomorph X k₀).symm.trans
          (pathSummandCast (k₁ := k₀ + 1) (r₁ := 0) (by change k₀ + 1 = (idx 0).1.1.1 + 1; omega)
            (by change 0 = (idx 0).1.2.1; omega)))
    | ⟨1, _⟩ => pathSummandCast (k₁ := 2) (r₁ := 0)
        (by change 2 = (idx 1).1.1.1 + 1; omega) (by change 0 = (idx 1).1.2.1; omega)
    | ⟨2, _⟩ => pathSummandCast (k₁ := 1) (r₁ := 1)
        (by change 1 = (idx 2).1.1.1 + 1; omega) (by change 1 = (idx 2).1.2.1; omega)
  let _ : ∀ j : Fin 3, T2Space
      (Topology.Homotopy.TwoPointGluing.wedgeFamily (TopJoin A X) (TopJoin X X) X j)
    | ⟨0, _⟩ => inferInstanceAs (T2Space (TopJoin A X))
    | ⟨1, _⟩ => inferInstanceAs (T2Space (TopJoin X X))
    | ⟨2, _⟩ => inferInstanceAs (T2Space (TauCeti.UnreducedSuspension X))
  let ptDJ := Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := X)
    (TopJoin.inl y₁ : TopJoin A X) (TopJoin.inl y₂ : TopJoin X X)
  obtain ⟨eCJ⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (x := ptDJ) (y := fun j ↦ ptJ (idx j))
    (fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => isClosed_singleton)
    (fun | ⟨0, _⟩ => hep_inl_pj hy₁ | ⟨1, _⟩ => hep_inl_pj hy₂
         | ⟨2, _⟩ => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _)
    (fun _ ↦ isClosed_singleton) (fun j ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one
      (hptJ (idx j))) (fun j ↦ (fJ j).toHomotopyEquiv)
  exact ⟨⟨ptS, hptS, ⟨(eSum.unreducedSuspensionCongr.toHomotopyEquiv.trans eDS).trans
      (eCS.trans (TauCeti.WedgeSum.equivHomeomorph ptS idx).toHomotopyEquiv)⟩⟩,
    ⟨ptJ, hptJ, ⟨((TopJoin.congrHomeomorph eSum (Homeomorph.refl X)).toHomotopyEquiv.trans
      eDJ).trans (eCJ.trans (TauCeti.WedgeSum.equivHomeomorph ptJ idx).toHomotopyEquiv)⟩⟩⟩

private theorem theorem_1_3_ind_aux (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] [Nonempty X] :
    ∀ (m : ℕ), 1 ≤ m →
      (∃ ptS : ∀ i : PathWedgeIdx m, pathSummand X i.1.1 (i.1.2 + 1),
        (∀ i, ptS i ∈ skeletonLT (univ : Set (pathSummand X i.1.1 (i.1.2 + 1))) 1) ∧
        Nonempty (TauCeti.UnreducedSuspension ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph m).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin m ↦ X)) ≃ₕ TauCeti.WedgeSum ptS)) ∧
      (∃ ptJ : ∀ i : PathWedgeIdx m, pathSummand X (i.1.1 + 1) i.1.2,
        (∀ i, ptJ i ∈ skeletonLT (univ : Set (pathSummand X (i.1.1 + 1) i.1.2)) 1) ∧
        Nonempty (TopJoin ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph m).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin m ↦ X)) X ≃ₕ TauCeti.WedgeSum ptJ)) ∧
      (4 ≤ m → ∃ pt : ∀ i : PathWedgeIdx m, pathWedgeFamily X m i,
        (∀ i, pt i ∈ skeletonLT (univ : Set (pathWedgeFamily X m i)) 1) ∧
        Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph m).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin m ↦ X)) ≃ₕ TauCeti.WedgeSum pt)) := by
  have _ := compactSpace_of_cw13 (A := X)
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := theorem_1_3_path_small X
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have susp_and_join_of_main {n : ℕ} (hn : 1 ≤ n)
        (pt : ∀ i : PathWedgeIdx n, pathWedgeFamily X n i)
        (hpt : ∀ i, pt i ∈ skeletonLT (univ : Set (pathWedgeFamily X n i)) 1)
        (e : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph n).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin n ↦ X)) ≃ₕ TauCeti.WedgeSum pt) :
        (∃ ptS : ∀ i : PathWedgeIdx n, pathSummand X i.1.1 (i.1.2 + 1),
          (∀ i, ptS i ∈ skeletonLT (univ : Set (pathSummand X i.1.1 (i.1.2 + 1))) 1) ∧
          Nonempty (TauCeti.UnreducedSuspension ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
            (SimpleGraph.pathGraph n).indepComplex.toPreAbstractSimplicialComplex
            (fun _ : Fin n ↦ X)) ≃ₕ TauCeti.WedgeSum ptS)) ∧
        (∃ ptJ : ∀ i : PathWedgeIdx n, pathSummand X (i.1.1 + 1) i.1.2,
          (∀ i, ptJ i ∈ skeletonLT (univ : Set (pathSummand X (i.1.1 + 1) i.1.2)) 1) ∧
          Nonempty (TopJoin ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
            (SimpleGraph.pathGraph n).indepComplex.toPreAbstractSimplicialComplex
            (fun _ : Fin n ↦ X)) X ≃ₕ TauCeti.WedgeSum ptJ)) := by
      have _ := pathWedgeIdx_nonempty hn
      have _ (i : PathWedgeIdx n) : Nonempty (pathWedgeFamily X n i) :=
        pathSummand_nonempty (pathWedgeIdx_one_le hn i)
      obtain ⟨eWS⟩ := wedgeSum_suspension_homotopyEquiv pt hpt
      obtain ⟨eWJ⟩ := wedgeSum_join_homotopyEquiv pt hpt X
      have _ (i : PathWedgeIdx n) : Nonempty (pathSummand X (i.1.1 + 1) i.1.2) :=
        pathSummand_nonempty (by omega)
      choose ptJ hptJ using fun i : PathWedgeIdx n ↦ Topology.RelCWComplex.exists_mem_skeletonLT_one
        (C := (univ : Set (pathSummand X (i.1.1 + 1) i.1.2)))
        ⟨Classical.arbitrary (pathSummand X (i.1.1 + 1) i.1.2), mem_univ _⟩
      have _ (i : PathWedgeIdx n) : PathConnectedSpace (pathSummand X (i.1.1 + 1) i.1.2) :=
        pathSummand_pathConnectedSpace (by have := pathWedgeIdx_one_le hn i; omega)
      obtain ⟨eJC⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
        (fun _ ↦ isClosed_singleton) (fun i ↦ hep_inl_pj (hpt i))
        (fun _ ↦ isClosed_singleton) (fun i ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one
          (hptJ i)) (fun i ↦ (pathSummand_join_homeomorph X i.1.1 i.1.2).toHomotopyEquiv)
      let ptS : ∀ i : PathWedgeIdx n, pathSummand X i.1.1 (i.1.2 + 1) :=
        fun _ ↦ TauCeti.UnreducedSuspension.north
      exact ⟨⟨ptS, fun i ↦ pathSummand_north_mem_skeletonLT_one (i.1.1.1) (i.1.2.1),
        ⟨e.unreducedSuspensionCongr.trans eWS⟩⟩,
        ⟨ptJ, hptJ, ⟨((TopJoin.homotopyEquivCongr e (.refl X)).trans eWJ).trans eJC⟩⟩⟩
    rcases m with _ | _ | _ | _ | n'
    · omega
    · let ptS : ∀ i : PathWedgeIdx 1, pathSummand X i.1.1 (i.1.2 + 1) :=
        fun _ ↦ TauCeti.UnreducedSuspension.north
      let eS := (e1.unreducedSuspensionCongr.trans
        (TauCeti.WedgeSum.uniqueHomeomorph
          (fun _ : PUnit.{1} ↦ ptS (idx1Equiv PUnit.unit))).symm).trans
        (TauCeti.WedgeSum.equivHomeomorph ptS idx1Equiv)
      have _ (i : PathWedgeIdx 1) : Nonempty (pathSummand X (i.1.1 + 1) i.1.2) :=
        pathSummand_nonempty (by omega)
      choose ptJ hptJ using fun i : PathWedgeIdx 1 ↦ Topology.RelCWComplex.exists_mem_skeletonLT_one
        (C := (univ : Set (pathSummand X (i.1.1 + 1) i.1.2)))
        ⟨Classical.arbitrary (pathSummand X (i.1.1 + 1) i.1.2), mem_univ _⟩
      let eJ := (((TopJoin.congrHomeomorph e1 (Homeomorph.refl X)).trans
        (pathSummandCast (X := X) (k₁ := 2) (k₂ := (idx1Equiv PUnit.unit).1.1 + 1)
          (r₁ := 0) (r₂ := (idx1Equiv PUnit.unit).1.2) rfl rfl)).trans
        (TauCeti.WedgeSum.uniqueHomeomorph
          (fun _ : PUnit.{1} ↦ ptJ (idx1Equiv PUnit.unit))).symm).trans
        (TauCeti.WedgeSum.equivHomeomorph ptJ idx1Equiv)
      exact ⟨⟨ptS, fun i ↦ pathSummand_north_mem_skeletonLT_one (i.1.1.1) (i.1.2.1),
          ⟨eS.toHomotopyEquiv⟩⟩,
        ⟨ptJ, hptJ, ⟨eJ.toHomotopyEquiv⟩⟩, fun h4 ↦ by omega⟩
    · obtain ⟨hS, hJ⟩ := path_susp_join_of_sum_homeomorph X (m := 2) (k₀ := 1) (by omega) (by omega)
        X (Homeomorph.refl X) e2 idx2Equiv rfl rfl rfl rfl rfl rfl
      exact ⟨hS, hJ, fun h4 ↦ by omega⟩
    · have _ : Nonempty (TopJoin X X) := ⟨TopJoin.inl (Classical.arbitrary X)⟩
      obtain ⟨hS, hJ⟩ := path_susp_join_of_sum_homeomorph X (m := 3) (k₀ := 2) (by omega) (by omega)
        (TopJoin X X) (Homeomorph.refl (TopJoin X X)) e3 idx3Equiv rfl rfl rfl rfl rfl rfl
      exact ⟨hS, hJ, fun h4 ↦ by omega⟩
    · let k := n' + 1
      have hk1 : 1 ≤ k := by omega
      obtain ⟨⟨ptS, hptS, ⟨eS⟩⟩, ⟨ptJ1, hptJ1, ⟨eJ1⟩⟩, _⟩ := ih k (by omega) hk1
      obtain ⟨_, ⟨ptJ2, hptJ2, ⟨eJ2⟩⟩, _⟩ := ih (k + 1) (by omega) (by omega)
      obtain ⟨a₀, b₀, ha₀, hb₀, ⟨eStep⟩⟩ := pathPolyhedralJoin_step hk1 X
      have _ := pathWedgeIdx_nonempty hk1
      have _ := pathWedgeIdx_nonempty (show 1 ≤ k + 1 by omega)
      let fam := fun p : (PathWedgeIdx k ⊕ PathWedgeIdx k) ⊕ PathWedgeIdx (k + 1) ↦ match p with
        | .inl (.inl a) => pathSummand X a.1.1 (a.1.2 + 1)
        | .inl (.inr a) => pathSummand X (a.1.1 + 1) a.1.2
        | .inr b => pathSummand X (b.1.1 + 1) b.1.2
      let _ : ∀ p, TopologicalSpace (fam p)
        | .inl (.inl _) | .inl (.inr _) | .inr _ => inferInstance
      let _ : ∀ p, T2Space (fam p)
        | .inl (.inl _) | .inl (.inr _) | .inr _ => inferInstance
      let ptComb : ∀ p, fam p
        | .inl (.inl a) => ptS a | .inl (.inr a) => ptJ1 a | .inr b => ptJ2 b
      let _ : ∀ p, CWComplex (univ : Set (fam p))
        | .inl (.inl _) | .inl (.inr _) | .inr _ => instCWComplexUnivPathSummand X _ _
      have hptComb : ∀ p, ptComb p ∈ skeletonLT (univ : Set (fam p)) 1
        | .inl (.inl a) => hptS a | .inl (.inr a) => hptJ1 a | .inr b => hptJ2 b
      have _ : ∀ p, PathConnectedSpace (fam p)
        | .inl (.inl a) => pathSummand_pathConnectedSpace
            (by have := pathWedgeIdx_one_le hk1 a; omega)
        | .inl (.inr a) => pathSummand_pathConnectedSpace
            (by have := pathWedgeIdx_one_le hk1 a; omega)
        | .inr b => pathSummand_pathConnectedSpace (by
            have := pathWedgeIdx_one_le (show 1 ≤ k + 1 by omega) b; omega)
      have ha₀_hep := Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
        (C := (IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph k).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin k ↦ X) : Set _)) (x := ⟨a₀.1, a₀.2⟩) ha₀
      have hb₀_hep := Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
        (C := (IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph (k + 1)).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin (k + 1) ↦ X) : Set _)) (x := ⟨b₀.1, b₀.2⟩) hb₀
      obtain ⟨eComb⟩ := wedgeThree_combine_homotopyEquiv (F := fam)
        (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _)
        (TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton ha₀_hep)
        (TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton hb₀_hep)
        ptComb hptComb eS eJ1 eJ2
      have _ (i : PathWedgeIdx (k + 3)) : Nonempty (pathWedgeFamily X (k + 3) i) :=
        pathSummand_nonempty (by have := pathWedgeIdx_two_le (by omega) i; omega)
      choose ptMain hptMain using fun i : PathWedgeIdx (k + 3) ↦
        Topology.RelCWComplex.exists_mem_skeletonLT_one
          (C := (univ : Set (pathWedgeFamily X (k + 3) i)))
          ⟨Classical.arbitrary (pathWedgeFamily X (k + 3) i), mem_univ _⟩
      have _ (i : PathWedgeIdx (k + 3)) : PathConnectedSpace (pathWedgeFamily X (k + 3) i) :=
        pathSummand_pathConnectedSpace (pathWedgeIdx_two_le (by omega) i)
      let fCast : ∀ p, fam p ≃ₜ pathWedgeFamily X (k + 3) (stepIdxEquiv k p)
        | .inl (.inl a) => pathSummandCast (stepIdxEquiv_inl_inl k a).1.symm
            (stepIdxEquiv_inl_inl k a).2.symm
        | .inl (.inr a) => pathSummandCast (stepIdxEquiv_inl_inr k a).1.symm
            (stepIdxEquiv_inl_inr k a).2.symm
        | .inr b => pathSummandCast (stepIdxEquiv_inr k b).1.symm (stepIdxEquiv_inr k b).2.symm
      obtain ⟨eC⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
        (fun _ ↦ isClosed_singleton) (fun p ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one
          (hptComb p)) (fun _ ↦ isClosed_singleton)
        (fun p ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hptMain (stepIdxEquiv k p)))
        (fun p ↦ (fCast p).toHomotopyEquiv)
      have eMain : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph (k + 3)).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin (k + 3) ↦ X)) ≃ₕ TauCeti.WedgeSum ptMain :=
        ((eStep.trans eComb).trans eC).trans
          (TauCeti.WedgeSum.equivHomeomorph ptMain (stepIdxEquiv k)).toHomotopyEquiv
      obtain ⟨hS, hJ⟩ := susp_and_join_of_main (show 1 ≤ k + 3 by omega) ptMain hptMain eMain
      exact ⟨hS, hJ, fun _ ↦ ⟨ptMain, hptMain, ⟨eMain⟩⟩⟩

/-- Theorem 1.3 (`n ≥ 4`, `L179-182`, `L854-932`): for `n ≥ 4` and any
nonempty finite Hausdorff CW complex `X`, `Z*(I(L_n); X) ≃ₕ ⋁_{k, r} ⋁_{pathCoeff n k r}
Σ^r X^{*k}`, where every wedge summand is path-connected (`2 ≤ k + r`). -/
theorem theorem_1_3_path_large {n : ℕ} (hn : 4 ≤ n) (X : Type u) [TopologicalSpace X]
    [T2Space X] [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)]
    [Nonempty X] :
    ∃ pt : ∀ i : PathWedgeIdx n, pathWedgeFamily X n i,
      (∀ i, pt i ∈ skeletonLT (univ : Set (pathWedgeFamily X n i)) 1) ∧
      Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (SimpleGraph.pathGraph n).indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin n ↦ X)) ≃ₕ TauCeti.WedgeSum pt) :=
  (theorem_1_3_ind_aux X n (by omega)).2.2 hn

/-- Empty-space counterexample to Theorem 1.3 for `n = 4` (`X = PEmpty`): `Z*(I(L_4); PEmpty)` is
empty, whereas `PUnit` and `Y_4` (via `pathCoeff 4 1 1 = 2` giving `S⁰`-summands
`pathSummand PEmpty 1 1`) are nonempty, so no homotopy equivalence exists. -/
theorem theorem_1_3_empty_counterexample :
    let _ : CWComplex (univ : Set PEmpty.{u + 1}) := CWComplex.ofDiscreteTopology
    have _ : RelCWComplex.Finite (univ : Set PEmpty.{u + 1}) :=
      TauCeti.finite_univ_of_discreteTopology
    pathCoeff 4 1 1 = 2 ∧ Nonempty (pathSummand PEmpty.{u + 1} 1 1) ∧
      IsEmpty ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (SimpleGraph.pathGraph 4).indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin 4 ↦ PEmpty.{u + 1})) ∧
      IsEmpty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (SimpleGraph.pathGraph 4).indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin 4 ↦ PEmpty.{u + 1})) ≃ₕ PUnit) ∧
      ∃ (α : Type) (_ : Nonempty α) (idx : α → PathWedgeIdx 4)
        (pt : ∀ a : α, pathWedgeFamily PEmpty.{u + 1} 4 (idx a)),
        IsEmpty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph 4).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin 4 ↦ PEmpty.{u + 1})) ≃ₕ TauCeti.WedgeSum pt) := by
  let _ : CWComplex (univ : Set PEmpty.{u + 1}) := CWComplex.ofDiscreteTopology
  have _ : RelCWComplex.Finite (univ : Set PEmpty.{u + 1}) :=
    TauCeti.finite_univ_of_discreteTopology
  have hpc : pathCoeff 4 1 1 = 2 := by simp [pathCoeff_def, zChoose_def]
  have hneS : Nonempty (pathSummand PEmpty.{u + 1} 1 1) := ⟨TauCeti.UnreducedSuspension.north⟩
  have hEmpty : IsEmpty ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (SimpleGraph.pathGraph 4).indepComplex.toPreAbstractSimplicialComplex
      (fun _ : Fin 4 ↦ PEmpty.{u + 1})) := by
    let _ : IsEmpty (IndexedTopJoin fun _ : Fin 4 ↦ PEmpty.{u + 1}) :=
      IndexedTopJoin.isEmpty_of_forall fun _ ↦ inferInstance
    exact ⟨fun z ↦ IsEmpty.false z.1⟩
  let idx0 : PathWedgeIdx 4 := ⟨(1, 1), ⟨0, by simp [hpc]⟩⟩
  let α := {i : PathWedgeIdx 4 // Nonempty (pathWedgeFamily PEmpty.{u + 1} 4 i)}
  let pt : ∀ a : α, pathWedgeFamily PEmpty.{u + 1} 4 a.1 := fun a ↦ Classical.choice a.2
  refine ⟨hpc, hneS, hEmpty, ⟨fun e ↦ hEmpty.false (e.invFun PUnit.unit)⟩,
    α, ⟨⟨idx0, hneS⟩⟩, Subtype.val, pt,
      ⟨fun e ↦ hEmpty.false (e.invFun (TauCeti.WedgeSum.base pt))⟩⟩

/-- Non-vacuity witness for Theorem 1.3 on `Circle` at `n = 4`: `PathWedgeIdx 4` has cardinality
`5` (`pathCoeff 4 2 0 = 3` and `pathCoeff 4 1 1 = 2`) and `Z*(I(L_4); Circle)` is homotopy
equivalent to `TauCeti.WedgeSum pt`. -/
theorem theorem_1_3_circle_witness :
    let _ := circleCWComplex_pj; have _ := circleFinite_pj
    Fintype.card (PathWedgeIdx 4) = 5 ∧ pathCoeff 4 2 0 = 3 ∧ pathCoeff 4 1 1 = 2 ∧
      ∃ pt : ∀ i : PathWedgeIdx 4, pathWedgeFamily Circle 4 i,
        (∀ i, pt i ∈ skeletonLT (univ : Set (pathWedgeFamily Circle 4 i)) 1) ∧
        Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph 4).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin 4 ↦ Circle)) ≃ₕ TauCeti.WedgeSum pt) := by
  let _ := circleCWComplex_pj; have _ := circleFinite_pj
  have hc20 : pathCoeff 4 2 0 = 3 := by simp [pathCoeff_def, zChoose_def]
  have hc11 : pathCoeff 4 1 1 = 2 := by simp [pathCoeff_def, zChoose_def]
  have hcard : Fintype.card (PathWedgeIdx 4) = 5 := by
    change Fintype.card (Σ p : Fin 6 × Fin 6, Fin (pathCoeff 4 p.1 p.2)) = 5
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp_rw [Fintype.card_fin]; simp [Fin.sum_univ_six, pathCoeff_def, zChoose_def]
  exact ⟨hcard, hc20, hc11, theorem_1_3_path_large (by omega) Circle⟩

end Papers.arxiv_2303_11984

end
