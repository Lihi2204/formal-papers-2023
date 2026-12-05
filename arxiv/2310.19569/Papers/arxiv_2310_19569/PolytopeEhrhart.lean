/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.GradedMonoidSeries

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.AffineSpace.Independent
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Map
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision

/-!
# Conic Ehrhart Structure Theorem and Ehrhart Quasi-Polynomiality

Develops the conic Ehrhart structure theorem (`bound_v12.tex` Fact 1.2, `\label{fact}`) and
Ehrhart quasi-polynomiality for rational polytopes containing the origin in their interior,
building on `Papers.«arxiv-2310.19569».PolytopeConeGeometry` and
`Papers.«arxiv-2310.19569».GradedMonoidSeries`:

- `minLatticeScale`, `scaledLatticeVec`, `ehrhartSet`,
  `ehrhartConeSet`, `ehrhartSubmonoid`
- `exists_isPolytopeTriangulation_of_isPolytope`
- `exists_isFreeAddMonoidSet_ehrhartConeSet`
- `isQuasiPolynomial_rat_ehrhart`, `isQuasiPolynomial_complex_ehrhart`
- `exists_counterexample_ehrhartConeSet_strict_bound_empty_face`,
  `exists_counterexample_ehrhartConeSet_strict_bound_nonempty_face`

## Main declarations

- `minLatticeScale`, `scaledLatticeVec`, `ehrhartSet`,
  `ehrhartConeSet`, `ehrhartSubmonoid`
- `exists_isPolytopeTriangulation_of_isPolytope`
- `exists_isFreeAddMonoidSet_ehrhartConeSet`
- `isQuasiPolynomial_rat_ehrhart`, `isQuasiPolynomial_complex_ehrhart`
- `exists_counterexample_ehrhartConeSet_strict_bound_empty_face`,
  `exists_counterexample_ehrhartConeSet_strict_bound_nonempty_face`

## Source correspondence

- `bound_v12.tex` Section 1 Fact 1.2 (`\label{fact}`, lines 176–215):
  `minLatticeScale`, `ehrhartSet`, `ehrhartConeSet`,
  `ehrhartSubmonoid`, `exists_isFreeAddMonoidSet_ehrhartConeSet`,
  `isQuasiPolynomial_rat_ehrhart`, `isQuasiPolynomial_complex_ehrhart`.
-/

@[expose] public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal Polynomial

/-! ### 3. Conic Ehrhart Structure Theorem (`\label{fact}`) and Ehrhart Quasi-Polynomiality -/

section RationalPolytopeEhrhart

open scoped RealInnerProductSpace

/-- Minimal positive integer scale `a_v = minLatticeScale L v` (`a_v ∈ ℕ_{> 0}`) such that
`a_v • v ∈ (L : Set E)`. -/
noncomputable def minLatticeScale {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) (v : E) : ℕ :=
  by classical exact
    if h : ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set E) then Nat.find h else 1

theorem minLatticeScale_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) (v : E) :
    minLatticeScale L v =
      by classical exact
        if h : ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set E) then Nat.find h else 1 := rfl

theorem minLatticeScale_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) (v : E) : 0 < minLatticeScale L v := by
  classical
  dsimp only [minLatticeScale]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact zero_lt_one

/-- Scaled lattice vector `a_v • v` in `L`, given `∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ L`. -/
noncomputable def scaledLatticeVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) (v : E) (hv : ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set E)) : L :=
  ⟨(minLatticeScale L v : ℝ) • v, by
    classical
    dsimp only [minLatticeScale]
    split_ifs
    exact (Nat.find_spec hv).2⟩

@[simp]
theorem scaledLatticeVec_coe {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) (v : E) (hv : ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set E)) :
    (scaledLatticeVec L v hv : E) = (minLatticeScale L v : ℝ) • v := rfl

/-- The graded Ehrhart set `{(d, x) ∈ ℕ × L | (x : E) ∈ (d : ℝ) • P}`. -/
def ehrhartSet {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (L : Submodule ℤ E) :
    Set (ℕ × L) :=
  {dx : ℕ × L | (dx.2 : E) ∈ (dx.1 : ℝ) • P}

theorem ehrhartSet_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (L : Submodule ℤ E) :
    ehrhartSet P L = {dx : ℕ × L | (dx.2 : E) ∈ (dx.1 : ℝ) • P} := rfl

@[simp, grind =]
theorem mem_ehrhartSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {L : Submodule ℤ E} {d : ℕ} {x : L} :
    (d, x) ∈ ehrhartSet P L ↔ (x : E) ∈ (d : ℝ) • P := Iff.rfl

/-- Cone-restricted Ehrhart set `{(d, x) ∈ ℕ × L | (x : E) ∈ (d : ℝ) • P ∧ (x : E) ∈ C}`. -/
def ehrhartConeSet {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (L : Submodule ℤ E)
    (C : Set E) : Set (ℕ × L) :=
  {dx : ℕ × L | (dx.2 : E) ∈ (dx.1 : ℝ) • P ∧ (dx.2 : E) ∈ C}

theorem ehrhartConeSet_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (L : Submodule ℤ E)
    (C : Set E) :
    ehrhartConeSet P L C = {dx : ℕ × L | (dx.2 : E) ∈ (dx.1 : ℝ) • P ∧ (dx.2 : E) ∈ C} := rfl

@[simp, grind =]
theorem mem_ehrhartConeSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {L : Submodule ℤ E} {C : Set E} {d : ℕ} {x : L} :
    (d, x) ∈ ehrhartConeSet P L C ↔ (x : E) ∈ (d : ℝ) • P ∧ (x : E) ∈ C := Iff.rfl

/-- The graded submonoid `M_{σ, Δ'} := gradedSubmonoid gen` generated by `(1, 0)` and
`(minLatticeScale L v.1, scaledLatticeVec L v.1 ...)` for `v ∈ V'`. -/
noncomputable def ehrhartSubmonoid {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) (V' : Set E)
    (hV' : ∀ v ∈ V', ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set E)) :
    AddSubmonoid (ℕ × L) :=
  gradedSubmonoid fun v : V' ↦
    (minLatticeScale L v.1, scaledLatticeVec L v.1 (hV' v.1 v.2))

section TriangulationExistence

private lemma exists_simplicialComplex_of_isPolytope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {σ : Set E} (hσ : IsPolytope σ)
    (hσne : σ.Nonempty) :
    ∃ K : Geometry.SimplicialComplex ℝ E,
      K.space = σ ∧ K.faces.Finite ∧ (⋃ s ∈ K.faces, (s : Set E)) ⊆ σ := by
  classical
  let J := {F : Set E // IsFace σ F ∧ F.Nonempty}
  have _ : Finite J :=
    ((hσ.finite_faces).subset (t := {F : Set E | IsFace σ F ∧ F.Nonempty}) fun _ h ↦ h.1).to_subtype
  let P : J → Set E := Subtype.val
  have hPc : ∀ j : J, IsCompact (P j) := fun j ↦ (hσ.of_isFace j.2.1).isCompact
  have hPv : ∀ j : J, Convex ℝ (P j) := fun j ↦ (hσ.of_isFace j.2.1).convex
  choose pt hpt using fun j : J ↦ j.2.2.intrinsicInterior (hPv j)
  have hPlf : LocallyFinite P := locallyFinite_of_finite P
  have hri : Pairwise fun j₁ j₂ : J ↦
      Disjoint (intrinsicInterior ℝ (P j₁)) (intrinsicInterior ℝ (P j₂)) := fun j₁ j₂ hne ↦
    disjoint_intrinsicInterior_of_isFace_ne j₁.2.1 j₂.2.1 (fun h ↦ hne (Subtype.ext h))
  have hfr : ∀ j : J, intrinsicFrontier ℝ (P j) ⊆ ⋃ (k : J) (_ : k ≠ j ∧ P k ⊆ P j), P k := by
    intro j
    refine TauCeti.intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior j
      (hPc j).isClosed fun x hx ↦ ?_
    have hxσ : x ∈ σ := j.2.1.subset hx
    let k : J := ⟨minimalFace σ x, isFace_minimalFace hσ hxσ, minimalFace_nonempty σ x⟩
    refine ⟨k, mem_intrinsicInterior_minimalFace hσ hxσ, ?_⟩
    exact minimalFace_subset j.2.1 hx
  obtain ⟨K, hKs, hKrestrict, hKface, _⟩ :=
    Geometry.SimplicialComplex.exists_subdivision P hPc hPv pt hpt hPlf hri hfr
  have hKspace : K.space = σ := by
    rw [hKs]
    refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ j.2.1.subset) fun x hx ↦ ?_
    exact Set.mem_iUnion.mpr ⟨⟨σ, isFace_self σ, hσne⟩, hx⟩
  have hKfin : K.faces.Finite := by
    refine (Set.finite_iUnion fun j : J ↦ (hKrestrict j).2).subset fun s hs ↦ ?_
    obtain ⟨j, _, hsj⟩ := hKface s hs
    exact Set.mem_iUnion.mpr ⟨j, Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hs, hsj⟩⟩
  refine ⟨K, hKspace, hKfin, ?_⟩
  exact Set.iUnion₂_subset fun s hs ↦ hKspace ▸ K.subset_space hs

/-- Every nonempty polytope $\sigma$ in a finite-dimensional real module-topology space admits a
polytope triangulation whose simplex vertices all lie in $\sigma$. -/
theorem exists_isPolytopeTriangulation_of_isPolytope {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsModuleTopology ℝ E] [FiniteDimensional ℝ E] {σ : Set E}
    (hσ : IsPolytope σ) (hσne : σ.Nonempty) :
    ∃ T : Set (Set E), IsPolytopeTriangulation σ T ∧ ∀ Δ ∈ T, Δ.extremePoints ℝ ⊆ σ := by
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e₀ : E ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq E F finrank_euclideanSpace_fin.symm
  have : IsModuleTopology ℝ F := isModuleTopologyOfFiniteDimensional
  have : ContinuousAdd E := IsModuleTopology.toContinuousAdd ℝ E
  let e : E ≃L[ℝ] F :=
    { e₀ with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e₀.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e₀.symm.toLinearMap }
  have hσ' : IsPolytope ((e : E → F) '' σ) := hσ.image_linearMap e.toLinearMap
  obtain ⟨K, hKs, hKfin, hKsub⟩ := exists_simplicialComplex_of_isPolytope hσ' (hσne.image e)
  obtain ⟨hT'₁, hT'₂⟩ := isPolytopeTriangulation_of_simplicialComplex hσ' (hσne.image e) K hKfin hKs
  let T' : Set (Set F) :=
    {Δ | ∃ s ∈ K.faces, s.card = affineDim ((e : E → F) '' σ) + 1 ∧ Δ = convexHull ℝ (s : Set F)}
  refine ⟨(Set.image (e.symm : F → E)) '' T', ?_, ?_⟩
  · have hback := (isPolytopeTriangulation_image_continuousLinearEquiv e.symm ((e : E → F) '' σ)
      T').mpr hT'₁
    have himg : ((e.symm : F → E) '' ((e : E → F) '' σ)) = σ := by ext; simp
    rwa [himg] at hback
  · rintro _ ⟨Δ', hΔ', rfl⟩ x hx
    have hx' : e x ∈ Δ'.extremePoints ℝ := by
      have himg : (e.symm : F → E) '' Δ'.extremePoints ℝ =
          ((e.symm : F → E) '' Δ').extremePoints ℝ := by
        ext y; obtain ⟨z, rfl⟩ := e.symm.surjective y
        have hseg : ∀ a b : F, (e.symm : F → E) '' openSegment ℝ a b =
            openSegment ℝ (e.symm a) (e.symm b) :=
          fun a b ↦ image_openSegment ℝ e.symm.toLinearMap.toAffineMap a b
        simp only [mem_extremePoints, e.symm.surjective.forall, e.symm.injective.mem_set_image,
          e.symm.injective.eq_iff, ← hseg]
      rw [← himg] at hx
      obtain ⟨z, hz, hzx⟩ := hx
      simpa [← hzx] using hz
    have hzx := hKsub (hT'₂ Δ' hΔ' hx')
    obtain ⟨w, hwσ, hwe⟩ := hzx
    exact e.injective hwe.symm ▸ hwσ

private lemma exists_mem_intrinsicInterior_rational_of_isPolytope {n : ℕ}
    {σ : Set (EuclideanSpace ℝ (Fin n))} (hσ : IsPolytope σ) (hσne : σ.Nonempty)
    (hσ_rat : ∀ v ∈ σ.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧
      ∃ z : Fin n → ℤ, (a : ℝ) • ((EuclideanSpace.equiv (Fin n) ℝ) v) = fun i ↦ (z i : ℝ)) :
    ∃ p ∈ intrinsicInterior ℝ σ, ∃ a : ℕ, 0 < a ∧
      ∃ z : Fin n → ℤ, (a : ℝ) • ((EuclideanSpace.equiv (Fin n) ℝ) p) = fun i ↦ (z i : ℝ) := by
  classical
  have hVfin : (σ.extremePoints ℝ).Finite := hσ.extremePoints_finite
  let V : Set (EuclideanSpace ℝ (Fin n)) := σ.extremePoints ℝ
  have hVne : V.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hσ_eq := hσ.convexHull_extremePoints
    change σ = convexHull ℝ V at hσ_eq
    rw [hemp, convexHull_empty] at hσ_eq
    rw [hσ_eq] at hσne
    exact hσne.ne_empty rfl
  obtain ⟨B, hBV, hBspan, hBind⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin n)) V
  have hBfin : B.Finite := hVfin.subset hBV
  let B_fin : Finset (EuclideanSpace ℝ (Fin n)) := hBfin.toFinset
  have hB_eq : (B_fin : Set (EuclideanSpace ℝ (Fin n))) = B := hBfin.coe_toFinset
  have hBne : B_fin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hB_empty : B = ∅ := by rw [← hB_eq, hemp, Finset.coe_empty]
    rw [hB_empty] at hBspan
    obtain ⟨v₀, hv₀⟩ := hVne
    have hmem : v₀ ∈ affineSpan ℝ (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
      hBspan ▸ subset_affineSpan ℝ V hv₀
    rw [AffineSubspace.span_empty] at hmem
    exact Set.notMem_empty v₀ hmem
  let pt : EuclideanSpace ℝ (Fin n) := B_fin.centroid ℝ id
  have hpt_int : pt ∈ intrinsicInterior ℝ σ := by
    have h1 : pt ∈ intrinsicInterior ℝ (convexHull ℝ B) := by
      let _ : Nonempty B_fin := hBne.to_subtype
      let eqvB : B_fin ≃ B :=
        { toFun := fun x ↦ ⟨x.1, by rw [← hB_eq]; exact x.2⟩
          invFun := fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, hB_eq]; exact x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hBind_fin : AffineIndependent ℝ ((↑) : B_fin → EuclideanSpace ℝ (Fin n)) :=
        hBind.comp_embedding eqvB.toEmbedding
      have hcent := hBind_fin.centroid_mem_intrinsicInterior_convexHull
      have hrange : Set.range ((↑) : B_fin → EuclideanSpace ℝ (Fin n)) = B := by
        ext x; simp [hB_eq]
      have hcent_eq : (Finset.univ : Finset B_fin).centroid ℝ ((↑) : B_fin → _) = pt := by
        simpa [pt, id] using Finset.centroid_univ ℝ B_fin
      rwa [hrange, hcent_eq] at hcent
    have hsub : convexHull ℝ B ⊆ σ := by
      rw [hσ.convexHull_extremePoints]
      exact convexHull_mono hBV
    have hspan_eq : affineSpan ℝ (convexHull ℝ B) = affineSpan ℝ σ := by
      rw [affineSpan_convexHull, hBspan, hσ.convexHull_extremePoints, affineSpan_convexHull]
    exact TauCeti.intrinsicInterior_mono_of_affineSpan_eq hsub hspan_eq h1
  refine ⟨pt, hpt_int, ?_⟩
  choose denom hdenom_pos z hz using fun v : B_fin ↦ hσ_rat v.1 (hBV (by rw [← hB_eq]; exact v.2))
  let D : ℕ := natFinsetLcm (Finset.univ.image denom)
  have hD_pos : 0 < D := natFinsetLcm_pos fun x hx ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact hdenom_pos v
  have hdiv : ∀ v : B_fin, denom v ∣ D := fun v ↦
    dvd_natFinsetLcm (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hsum_w : ∑ _v ∈ B_fin, (B_fin.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hBne.card_pos.ne')]
  have hpt_eq : pt = (B_fin.card : ℝ)⁻¹ • ∑ v ∈ B_fin, v := by
    dsimp [pt]
    rw [Finset.centroid_def]
    change B_fin.affineCombination ℝ id (fun _ ↦ (B_fin.card : ℝ)⁻¹) = _
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_w]
    simp only [id_eq, Finset.smul_sum]
  refine ⟨B_fin.card * D, Nat.mul_pos hBne.card_pos hD_pos,
    fun i ↦ ∑ v ∈ B_fin.attach, ((D / denom v : ℕ) : ℤ) * z v i, ?_⟩
  rw [hpt_eq, map_smul, smul_smul, Nat.cast_mul, mul_comm (B_fin.card : ℝ) (D : ℝ),
    mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hBne.card_pos.ne'), mul_one,
    map_sum, Finset.smul_sum, ← Finset.sum_attach B_fin]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hq := Nat.mul_div_cancel' (hdiv v)
  have hEq : (D : ℝ) • ((EuclideanSpace.equiv (Fin n) ℝ) v.1) =
      ((D / denom v : ℕ) : ℝ) • ((denom v : ℝ) • (EuclideanSpace.equiv (Fin n) ℝ) v.1) := by
    rw [smul_smul, ← Nat.cast_mul, mul_comm (D / denom v) (denom v), hq]
  rw [hz v] at hEq
  exact congrFun hEq i

private lemma exists_rat_simplicialComplex_of_isPolytope {n : ℕ}
    {σ : Set (Fin n → ℝ)} (hσ : IsPolytope σ) (hσne : σ.Nonempty)
    (hσ_rat : ∀ v ∈ σ.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧
      ∃ z : Fin n → ℤ, (a : ℝ) • v = fun i ↦ (z i : ℝ)) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin n → ℝ),
      K.space = σ ∧ K.faces.Finite ∧
      ∀ v ∈ ⋃ s ∈ K.faces, (s : Set (Fin n → ℝ)),
        ∃ a : ℕ, 0 < a ∧ ∃ z : Fin n → ℤ, (a : ℝ) • v = fun i ↦ (z i : ℝ) := by
  classical
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hσ' : IsPolytope ((e : _ → _) '' σ) := hσ.image_linearMap e.toLinearMap
  have hσ'ne : ((e : _ → _) '' σ).Nonempty := hσne.image e
  let J := {F : Set (EuclideanSpace ℝ (Fin n)) // IsFace ((e : _ → _) '' σ) F ∧ F.Nonempty}
  let _ : Finite J :=
    ((hσ'.finite_faces).subset
      (t := {F : Set (EuclideanSpace ℝ (Fin n)) | IsFace ((e : _ → _) '' σ) F ∧ F.Nonempty})
      fun _ h ↦ h.1).to_subtype
  let P : J → Set (EuclideanSpace ℝ (Fin n)) := Subtype.val
  have hPc : ∀ j : J, IsCompact (P j) := fun j ↦ (hσ'.of_isFace j.2.1).isCompact
  have hPv : ∀ j : J, Convex ℝ (P j) := fun j ↦ (hσ'.of_isFace j.2.1).convex
  have hrat_face : ∀ j : J, ∃ p ∈ intrinsicInterior ℝ (P j), ∃ a : ℕ, 0 < a ∧
      ∃ z : Fin n → ℤ, (a : ℝ) • (e.symm p) = fun i ↦ (z i : ℝ) := by
    intro j
    have hj_poly : IsPolytope (P j) := hσ'.of_isFace j.2.1
    have hj_rat : ∀ v ∈ (P j).extremePoints ℝ, ∃ a : ℕ, 0 < a ∧
        ∃ z : Fin n → ℤ, (a : ℝ) • ((EuclideanSpace.equiv (Fin n) ℝ) v) = fun i ↦ (z i : ℝ) := by
      intro v hv
      have hv_σ' : v ∈ ((e : _ → _) '' σ).extremePoints ℝ := by
        rw [j.2.1.extremePoints_eq] at hv; exact hv.1
      have himg_ext : (e : _ → _) '' (σ.extremePoints ℝ) =
          ((e : _ → _) '' σ).extremePoints ℝ := by
        ext y; obtain ⟨x, rfl⟩ := e.surjective y
        have hseg : ∀ a b : Fin n → ℝ, (e : _ → _) '' openSegment ℝ a b =
            openSegment ℝ (e a) (e b) :=
          fun a b ↦ image_openSegment ℝ e.toLinearMap.toAffineMap a b
        simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
          e.injective.eq_iff, ← hseg]
      rw [← himg_ext] at hv_σ'
      obtain ⟨w, hw, rfl⟩ := hv_σ'
      have hew : (EuclideanSpace.equiv (Fin n) ℝ) (e w) = w :=
        (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply w
      rw [hew]
      exact hσ_rat w hw
    exact exists_mem_intrinsicInterior_rational_of_isPolytope hj_poly j.2.2 hj_rat
  choose pt hpt hpt_rat using hrat_face
  have hPlf : LocallyFinite P := locallyFinite_of_finite P
  have hri : Pairwise fun j₁ j₂ : J ↦
      Disjoint (intrinsicInterior ℝ (P j₁)) (intrinsicInterior ℝ (P j₂)) := fun j₁ j₂ hne ↦
    disjoint_intrinsicInterior_of_isFace_ne j₁.2.1 j₂.2.1 (fun h ↦ hne (Subtype.ext h))
  have hfr : ∀ j : J, intrinsicFrontier ℝ (P j) ⊆ ⋃ (k : J) (_ : k ≠ j ∧ P k ⊆ P j), P k := by
    intro j
    refine TauCeti.intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior j
      (hPc j).isClosed fun x hx ↦ ?_
    have hxσ : x ∈ (e : _ → _) '' σ := j.2.1.subset hx
    let k : J := ⟨minimalFace ((e : _ → _) '' σ) x, isFace_minimalFace hσ' hxσ,
      minimalFace_nonempty _ x⟩
    refine ⟨k, mem_intrinsicInterior_minimalFace hσ' hxσ, ?_⟩
    exact minimalFace_subset j.2.1 hx
  obtain ⟨K', hK's, hK'restrict, hK'face, _⟩ :=
    Geometry.SimplicialComplex.exists_subdivision P hPc hPv pt hpt hPlf hri hfr
  have hK'space : K'.space = (e : _ → _) '' σ := by
    rw [hK's]
    refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ j.2.1.subset) fun x hx ↦ ?_
    exact Set.mem_iUnion.mpr ⟨⟨(e : _ → _) '' σ, isFace_self _, hσ'ne⟩, hx⟩
  have hK'fin : K'.faces.Finite := by
    refine (Set.finite_iUnion fun j : J ↦ (hK'restrict j).2).subset fun s hs ↦ ?_
    obtain ⟨j, _, hsj⟩ := hK'face s hs
    exact Set.mem_iUnion.mpr ⟨j, Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hs, hsj⟩⟩
  have hK'vert_rat : ∀ v ∈ ⋃ s ∈ K'.faces, (s : Set (EuclideanSpace ℝ (Fin n))),
      ∃ a : ℕ, 0 < a ∧ ∃ z : Fin n → ℤ, (a : ℝ) • (e.symm v) = fun i ↦ (z i : ℝ) := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := Set.mem_iUnion₂.mp hv
    have hs_sing : ({v} : Finset (EuclideanSpace ℝ (Fin n))) ∈ K'.faces :=
      K'.down_closed hs (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
    obtain ⟨j, hjpt, _⟩ := hK'face {v} hs_sing
    rw [Finset.mem_singleton] at hjpt
    exact hjpt ▸ hpt_rat j
  have hinj_map : Set.InjOn (e.symm : _ → _) K'.space := e.symm.injective.injOn
  have haff_map : ∀ s ∈ K'.faces,
      ∃ g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] (Fin n → ℝ),
        Set.EqOn (e.symm : _ → _) g (convexHull ℝ (s : Set _)) :=
    fun _ _ ↦ ⟨e.symm.toLinearMap.toAffineMap, fun _ _ ↦ rfl⟩
  let K := K'.map (e.symm : _ → _) hinj_map haff_map
  refine ⟨K, ?_, K'.finite_faces_map hK'fin, ?_⟩
  · rw [Geometry.SimplicialComplex.space_map, hK'space]
    ext x; simp
  · intro v hv
    obtain ⟨t, ht, hvt⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨s, hs, hst⟩ := Geometry.SimplicialComplex.mem_map_faces.mp ht
    rw [← hst] at hvt
    obtain ⟨w, hws, rfl⟩ := hvt
    exact hK'vert_rat w (Set.mem_iUnion₂.mpr ⟨s, hs, hws⟩)

/-- **Fact 1.2 (`\label{fact}`)** — Let `P ⊆ ℝ^n` be a rational polytope (`P` has rational extreme
points) with `0 ∈ interior P`. For a facet `σ` of `P`, an affine `(dim σ)`-simplex `Δ ⊆ σ` whose
vertices are rational (`∀ v ∈ Δ.extremePoints ℝ, ∃ a > 0, a • v ∈ L`), and any face `Δ'` of `Δ`,
the cone-restricted Ehrhart set `ehrhartConeSet P L (coneOver Δ')` is a free
`ehrhartSubmonoid L (Δ'.extremePoints ℝ)`-set with a finite basis `S` whose elements all have
degree `d ≤ ∑ v ∈ V(Δ'), a_v`. -/
theorem exists_isFreeAddMonoidSet_ehrhartConeSet {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPolytope P) (h0 : (0 : Fin n → ℝ) ∈ interior P)
    {L : Submodule ℤ (Fin n → ℝ)} (hL_disc : DiscreteTopology (L : Set (Fin n → ℝ)))
    {σ Δ Δ' : Set (Fin n → ℝ)} (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (hΔ' : IsFace Δ Δ')
    (hΔ_rat : ∀ v ∈ Δ.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin n → ℝ))) :
    let hV' : ∀ v ∈ Δ'.extremePoints ℝ,
        ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin n → ℝ)) :=
      fun v hv ↦ hΔ_rat v (by rw [hΔ'.extremePoints_eq] at hv; exact hv.1)
    let _ : Fintype (Δ'.extremePoints ℝ) :=
      (hΔ.extremePoints_finite.subset fun _ hv ↦ by
        rw [hΔ'.extremePoints_eq] at hv; exact hv.1).fintype
    ∃ S : Finset (ℕ × L),
      IsFreeAddMonoidSet (ehrhartSubmonoid L (Δ'.extremePoints ℝ) hV')
        (ehrhartConeSet P L (coneOver Δ')) (S : Set (ℕ × L)) ∧
      ∀ s ∈ S, s.1 ≤ ∑ v : Δ'.extremePoints ℝ, minLatticeScale L v.1 := by
  classical
  dsimp only
  have hv_mem_ext : ∀ {v : Fin n → ℝ}, v ∈ Δ'.extremePoints ℝ → v ∈ Δ.extremePoints ℝ :=
    fun hv ↦ by rw [hΔ'.extremePoints_eq] at hv; exact hv.1
  let V' : Set (Fin n → ℝ) := Δ'.extremePoints ℝ
  let hV' : ∀ v ∈ V', ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin n → ℝ)) :=
    fun v hv ↦ hΔ_rat v (hv_mem_ext hv)
  let _ : Fintype V' := (hΔ.extremePoints_finite.subset fun _ hv ↦ hv_mem_ext hv).fintype
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ.extremePoints_finite.fintype
  let liftV : V' → Δ.extremePoints ℝ := fun v ↦ ⟨v.1, hv_mem_ext v.2⟩
  let a_fn : V' → ℕ := fun v ↦ minLatticeScale L v.1
  let w_fn : V' → L := fun v ↦ scaledLatticeVec L v.1 (hV' v.1 v.2)
  let gen : V' → ℕ × L := fun v ↦ (a_fn v, w_fn v)
  have ha_pos : ∀ v : V', 0 < a_fn v := fun v ↦ minLatticeScale_pos L v.1
  let c : Δ.extremePoints ℝ → (Fin n → ℝ) → ℝ :=
    fun v x ↦ simplexCoord P hP h0 hσ hΔsub hΔ v x
  let D_max : ℕ := ∑ v : V', a_fn v
  have hP_comp : IsCompact P := hP.isCompact
  have hL_closed : IsClosed (L : Set (Fin n → ℝ)) :=
    L.toAddSubgroup.isClosed_of_discreteTopology
  have hfinite_slice (d : ℕ) :
      ({x : L | (x : Fin n → ℝ) ∈ (d : ℝ) • P} : Set L).Finite := by
    have hK_comp : IsCompact ((d : ℝ) • P) := hP_comp.smul (d : ℝ)
    have hbd : Bornology.IsBounded ((d : ℝ) • P) := hK_comp.isBounded
    have hfinE : (((d : ℝ) • P) ∩ (L : Set (Fin n → ℝ))).Finite :=
      Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hbd hL_closed
    refine (hfinE.preimage Subtype.coe_injective.injOn).subset fun x hx ↦ ?_
    exact ⟨hx, x.2⟩
  let S_all : Finset (ℕ × L) :=
    (Finset.range (D_max + 1)).biUnion fun d ↦
      (hfinite_slice d).toFinset.image fun x ↦ (d, x)
  let S : Finset (ℕ × L) := S_all.filter fun p ↦
    (p.2 : Fin n → ℝ) ∈ coneOver Δ' ∧
    (∀ v : V', c (liftV v) p.2 < a_fn v) ∧
    p.1 = Nat.ceil (polytopeDist P p.2)
  have hsum_V'_eq (x : Fin n → ℝ) (hzero_out : ∀ u : Δ.extremePoints ℝ, u.1 ∉ V' → c u x = 0) :
      ∑ u : Δ.extremePoints ℝ, c u x = ∑ v : V', c (liftV v) x := by
    let V_sub : Finset (Δ.extremePoints ℝ) := Finset.univ.filter fun u ↦ u.1 ∈ V'
    have hzero : ∀ u ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)), u ∉ V_sub → c u x = 0 :=
      fun u _ hu ↦ hzero_out u fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    rw [← Finset.sum_subset (Finset.subset_univ V_sub) hzero]
    let eqvV : V_sub ≃ V' :=
      { toFun := fun u ↦ ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
        invFun := fun v ↦ ⟨liftV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_attach V_sub]
    exact Fintype.sum_equiv eqvV _ _ fun _ ↦ rfl
  have hS_mem (d : ℕ) (x : L) : (d, x) ∈ S ↔
      (x : Fin n → ℝ) ∈ (d : ℝ) • P ∧ (x : Fin n → ℝ) ∈ coneOver Δ' ∧
      (∀ v : V', c (liftV v) x < a_fn v) ∧
      d = Nat.ceil (polytopeDist P x) := by
    simp only [S, Finset.mem_filter, S_all, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨d', _, y, hy, hdy⟩, hcone, hlt, hceil⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hdy
      exact ⟨hy, hcone, hlt, hceil⟩
    · rintro ⟨hxP, hcone, hlt, rfl⟩
      have hd_le : Nat.ceil (polytopeDist P x) ≤ D_max := by
        have hdist_eq : polytopeDist P x = ∑ v : Δ.extremePoints ℝ, c v x :=
          polytopeDist_eq_sum_simplexCoord P hP h0 hσ hΔsub hΔ (coneOver_mono hΔ'.subset hcone)
        have hmem_cone := (mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ hΔ').mp hcone
        have hsum_le : polytopeDist P x ≤ (D_max : ℝ) := by
          rw [hdist_eq, hsum_V'_eq x hmem_cone.2,
            show (D_max : ℝ) = ∑ v : V', (a_fn v : ℝ) by simp [D_max]]
          exact Finset.sum_le_sum fun v _ ↦ (hlt v).le
        exact Nat.ceil_le.mpr hsum_le
      refine ⟨⟨_, Nat.lt_succ_of_le hd_le, x, hxP, rfl⟩, hcone, hlt, rfl⟩
  have hS_sub : (S : Set (ℕ × L)) ⊆ ehrhartConeSet P L (coneOver Δ') := by
    rintro ⟨d, x⟩ hx
    obtain ⟨hxP, hcone, -, -⟩ := (hS_mem d x).mp (Finset.mem_coe.mp hx)
    exact ⟨hxP, hcone⟩
  have hc_gen (u : Δ.extremePoints ℝ) (v : V') :
      c u (w_fn v : Fin n → ℝ) = if u.1 = v.1 then (a_fn v : ℝ) else 0 := by
    change simplexCoord P hP h0 hσ hΔsub hΔ u ((a_fn v : ℝ) • v.1) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with hEq
    · have hu_eq : u = liftV v := Subtype.ext hEq
      rw [hu_eq, simplexCoord_self, mul_one]
    · have hu_ne : u ≠ liftV v := fun h ↦ hEq (congrArg Subtype.val h)
      rw [simplexCoord_eq_zero_of_ne P hP h0 hσ hΔsub hΔ hu_ne, mul_zero]
  have hc_sum (b : V' → ℕ) (u : Δ.extremePoints ℝ) :
      c u (∑ v : V', (b v : ℝ) • (w_fn v : Fin n → ℝ)) =
        if hu : u.1 ∈ V' then ((b ⟨u.1, hu⟩ * a_fn ⟨u.1, hu⟩ : ℕ) : ℝ) else 0 := by
    change simplexCoord P hP h0 hσ hΔsub hΔ u _ = _
    rw [map_sum]
    split_ifs with hu
    · rw [Finset.sum_eq_single ⟨u.1, hu⟩]
      · rw [map_smul, smul_eq_mul]
        have h1 := hc_gen u ⟨u.1, hu⟩
        simp only [↓reduceIte] at h1
        rw [show simplexCoord P hP h0 hσ hΔsub hΔ u (w_fn ⟨u.1, hu⟩ : Fin n → ℝ) =
            c u (w_fn ⟨u.1, hu⟩ : Fin n → ℝ) from rfl, h1, Nat.cast_mul]
      · intro v _ hvu
        rw [map_smul, smul_eq_mul]
        have hne : u.1 ≠ v.1 := fun h ↦ hvu (Subtype.ext h.symm)
        have h1 := hc_gen u v
        simp only [hne, ↓reduceIte] at h1
        rw [show simplexCoord P hP h0 hσ hΔsub hΔ u (w_fn v : Fin n → ℝ) =
            c u (w_fn v : Fin n → ℝ) from rfl, h1, mul_zero]
      · intro hv; exact False.elim (hv (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hne : u.1 ≠ v.1 := fun h ↦ hu (h ▸ v.2)
      have h1 := hc_gen u v
      simp only [hne, ↓reduceIte] at h1
      rw [show simplexCoord P hP h0 hσ hΔsub hΔ u (w_fn v : Fin n → ℝ) =
          c u (w_fn v : Fin n → ℝ) from rfl, h1, mul_zero]
  have hc_sum_lift (b : V' → ℕ) (v : V') :
      c (liftV v) (∑ w : V', (b w : ℝ) • (w_fn w : Fin n → ℝ)) = ((b v * a_fn v : ℕ) : ℝ) := by
    rw [hc_sum b (liftV v)]
    have hv' : (liftV v).1 ∈ V' := v.2
    split_ifs
    rfl
  have hc_sum_not (b : V' → ℕ) (u : Δ.extremePoints ℝ) (hu : u.1 ∉ V') :
      c u (∑ w : V', (b w : ℝ) • (w_fn w : Fin n → ℝ)) = 0 := by
    rw [hc_sum b u]
    split_ifs
    rfl
  have hcoe_nsmul_sum (b : V' → ℕ) :
      ((∑ v : V', b v • w_fn v : L) : Fin n → ℝ) =
        ∑ v : V', (b v : ℝ) • (w_fn v : Fin n → ℝ) := by
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ext i; simp [nsmul_eq_mul]
  have hM_act : ∀ m ∈ ehrhartSubmonoid L V' hV',
      ∀ s ∈ ehrhartConeSet P L (coneOver Δ'),
      gradedVAdd m s ∈ ehrhartConeSet P L (coneOver Δ') := by
    rintro ⟨dm, xm⟩ hm ⟨ds, xs⟩ ⟨hxsP, hxsC⟩
    rw [mem_ehrhartConeSet_iff, gradedVAdd_fst, gradedVAdd_snd, vadd_eq_add, AddSubmonoid.coe_add]
    obtain ⟨a, b, hab⟩ := (mem_gradedSubmonoid_iff _ _).mp hm
    have hdm : dm = a + ∑ v : V', b v * a_fn v := (congrArg Prod.fst hab).symm
    have hxm : (xm : Fin n → ℝ) = ∑ v : V', (b v : ℝ) • (w_fn v : Fin n → ℝ) := by
      have h1 : xm = ∑ v : V', b v • w_fn v := (congrArg Prod.snd hab).symm
      rw [h1, hcoe_nsmul_sum]
    have hxmC : (xm : Fin n → ℝ) ∈ coneOver Δ' := by
      rw [hxm]
      refine (Submodule.span ℝ≥0 Δ').sum_mem fun v _ ↦ ?_
      change (b v : ℝ) • ((a_fn v : ℝ) • v.1) ∈ coneOver Δ'
      exact smul_mem_coneOver (Nat.cast_nonneg _)
        (smul_mem_coneOver (Nat.cast_nonneg _) (subset_coneOver Δ' (extremePoints_subset v.2)))
    have hdist_xm : polytopeDist P (xm : Fin n → ℝ) = ∑ v : V', ((b v * a_fn v : ℕ) : ℝ) := by
      rw [polytopeDist_eq_sum_simplexCoord P hP h0 hσ hΔsub hΔ (coneOver_mono hΔ'.subset hxmC)]
      rw [hsum_V'_eq xm fun u hu ↦ by rw [hxm]; exact hc_sum_not b u hu]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hxm]; exact hc_sum_lift b v
    have hdist_xs : polytopeDist P (xs : Fin n → ℝ) ≤ ds :=
      (polytopeDist_le_iff hP h0 (Nat.cast_nonneg ds)).mpr hxsP
    have hdist_sum : polytopeDist P ((xm : Fin n → ℝ) + xs) ≤ (dm + ds : ℕ) := by
      calc
        polytopeDist P ((xm : Fin n → ℝ) + xs)
            ≤ polytopeDist P xm + polytopeDist P xs := polytopeDist_add_le hP h0 xm xs
        _ ≤ (∑ v : V', ((b v * a_fn v : ℕ) : ℝ)) + ds := by
            rw [hdist_xm]; exact add_le_add_right hdist_xs _
        _ ≤ (dm : ℝ) + ds := by
            rw [hdm, Nat.cast_add, Nat.cast_sum]; linarith [Nat.cast_nonneg (α := ℝ) a]
        _ = ((dm + ds : ℕ) : ℝ) := by push_cast; ring
    exact ⟨(polytopeDist_le_iff hP h0 (Nat.cast_nonneg (dm + ds))).mp hdist_sum,
      add_mem_coneOver hxmC hxsC⟩
  refine ⟨S, ⟨hS_sub, hM_act, fun ⟨d, x⟩ hx ↦ ?_⟩, fun ⟨d, x⟩ hdx ↦ ?_⟩
  · obtain ⟨hxP, hxC⟩ := mem_ehrhartConeSet_iff.mp hx
    have hx_cone := (mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ hΔ').mp hxC
    let b : V' → ℕ := fun v ↦ Nat.floor (c (liftV v) x / (a_fn v : ℝ))
    let xm : L := ∑ v : V', b v • w_fn v
    let xs : L := x - xm
    have hxm_coe : (xm : Fin n → ℝ) = ∑ v : V', (b v : ℝ) • (w_fn v : Fin n → ℝ) :=
      hcoe_nsmul_sum b
    have hxs_coord_lift (v : V') :
        c (liftV v) (xs : Fin n → ℝ) = c (liftV v) x - ((b v * a_fn v : ℕ) : ℝ) := by
      have h1 : simplexCoord P hP h0 hσ hΔsub hΔ (liftV v) ((x : Fin n → ℝ) - (xm : Fin n → ℝ)) =
          c (liftV v) x - c (liftV v) xm := map_sub _ _ _
      exact h1.trans (by rw [hxm_coe, hc_sum_lift b v])
    have hxs_coord_not (u : Δ.extremePoints ℝ) (hu : u.1 ∉ V') :
        c u (xs : Fin n → ℝ) = c u x := by
      have h1 : simplexCoord P hP h0 hσ hΔsub hΔ u ((x : Fin n → ℝ) - (xm : Fin n → ℝ)) =
          c u x - c u xm := map_sub _ _ _
      exact h1.trans (by rw [hxm_coe, hc_sum_not b u hu, sub_zero])
    have hxs_range (v : V') :
        0 ≤ c (liftV v) xs ∧ c (liftV v) xs < (a_fn v : ℝ) := by
      have hnn : 0 ≤ c (liftV v) x := hx_cone.1 (liftV v) v.2
      have haR : (0 : ℝ) < a_fn v := Nat.cast_pos.mpr (ha_pos v)
      have hfl := Nat.floor_le (div_nonneg hnn haR.le)
      have hlt := Nat.lt_floor_add_one (c (liftV v) x / (a_fn v : ℝ))
      rw [hxs_coord_lift v, Nat.cast_mul]
      constructor
      · have := (le_div_iff₀ haR).mp hfl
        linarith
      · have := (div_lt_iff₀ haR).mp hlt
        linarith
    have hxsC : (xs : Fin n → ℝ) ∈ coneOver Δ' := by
      rw [mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ hΔ']
      refine ⟨fun u hu ↦ (hxs_range ⟨u.1, hu⟩).1, fun u hu ↦ ?_⟩
      change c u xs = 0
      rw [hxs_coord_not u hu]
      exact hx_cone.2 u hu
    let d_s : ℕ := Nat.ceil (polytopeDist P (xs : Fin n → ℝ))
    have hxsP : (xs : Fin n → ℝ) ∈ (d_s : ℝ) • P :=
      (polytopeDist_le_iff hP h0 (Nat.cast_nonneg d_s)).mp (Nat.le_ceil _)
    have hxsS : (d_s, xs) ∈ S := (hS_mem d_s xs).mpr ⟨hxsP, hxsC, fun v ↦ (hxs_range v).2, rfl⟩
    have hdist_x : polytopeDist P (x : Fin n → ℝ) =
        (∑ v : V', ((b v * a_fn v : ℕ) : ℝ)) + polytopeDist P (xs : Fin n → ℝ) := by
      rw [polytopeDist_eq_sum_simplexCoord P hP h0 hσ hΔsub hΔ (coneOver_mono hΔ'.subset hxC),
        polytopeDist_eq_sum_simplexCoord P hP h0 hσ hΔsub hΔ (coneOver_mono hΔ'.subset hxsC)]
      have hx_add : (x : Fin n → ℝ) = (xm : Fin n → ℝ) + xs := by simp [xs]
      have hsum_split : ∑ u : Δ.extremePoints ℝ, c u x =
          (∑ u : Δ.extremePoints ℝ, c u xm) + ∑ u : Δ.extremePoints ℝ, c u xs := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        change simplexCoord P hP h0 hσ hΔsub hΔ u x =
          simplexCoord P hP h0 hσ hΔsub hΔ u xm + simplexCoord P hP h0 hσ hΔsub hΔ u xs
        rw [← map_add, ← hx_add]
      rw [hsum_split, hsum_V'_eq xm fun u hu ↦ by rw [hxm_coe]; exact hc_sum_not b u hu]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hxm_coe]; exact hc_sum_lift b v
    have hd_ge_ceil : ∑ v : V', b v * a_fn v + d_s ≤ d := by
      have hle_d : polytopeDist P (x : Fin n → ℝ) ≤ d :=
        (polytopeDist_le_iff hP h0 (Nat.cast_nonneg d)).mpr hxP
      rw [hdist_x] at hle_d
      have hdiff : polytopeDist P (xs : Fin n → ℝ) ≤ ((d : ℝ) - (∑ v : V', b v * a_fn v : ℕ)) := by
        rw [Nat.cast_sum]
        linarith
      by_cases hle_sum : ∑ v : V', b v * a_fn v ≤ d
      · have hdiff_nat :
            polytopeDist P (xs : Fin n → ℝ) ≤ ((d - ∑ v : V', b v * a_fn v : ℕ) : ℝ) := by
          rwa [Nat.cast_sub hle_sum]
        have hceil_le : d_s ≤ d - ∑ v : V', b v * a_fn v := Nat.ceil_le.mpr hdiff_nat
        omega
      · exfalso
        have hnn_xs : 0 ≤ polytopeDist P (xs : Fin n → ℝ) := polytopeDist_nonneg P xs
        have hgt : (d : ℝ) < (∑ v : V', b v * a_fn v : ℕ) :=
          Nat.cast_lt.mpr (Nat.lt_of_not_ge hle_sum)
        linarith
    let a : ℕ := d - (∑ v : V', b v * a_fn v + d_s)
    let m : ℕ × L := gradedSubmonoidHom gen (a, b)
    have hm_mem : m ∈ ehrhartSubmonoid L V' hV' := (mem_gradedSubmonoid_iff gen m).mpr ⟨a, b, rfl⟩
    refine ⟨(⟨m, hm_mem⟩, ⟨(d_s, xs), hxsS⟩), ?_, ?_⟩
    · ext1
      · change a + ∑ v : V', b v * a_fn v + d_s = d
        omega
      · apply Subtype.ext
        change (xm : Fin n → ℝ) + xs = x
        simp [xs]
    · rintro ⟨⟨m₁, hm₁⟩, ⟨⟨d₁, x₁⟩, hx₁S⟩⟩ hEq
      obtain ⟨hx₁P, hx₁C, hx₁_lt, rfl⟩ := (hS_mem d₁ x₁).mp (Finset.mem_coe.mp hx₁S)
      obtain ⟨a₁, b₁, hm₁_eq⟩ := (mem_gradedSubmonoid_iff gen m₁).mp hm₁
      have h_snd := congrArg (fun p : ℕ × L ↦ (p.2 : Fin n → ℝ)) hEq
      have h_fst := congrArg Prod.fst hEq
      simp only [gradedVAdd_fst, gradedVAdd_snd, vadd_eq_add] at h_fst h_snd
      change (m₁.2 : Fin n → ℝ) + x₁ = x at h_snd
      have hm₁_coe : (m₁.2 : Fin n → ℝ) = ∑ v : V', (b₁ v : ℝ) • (w_fn v : Fin n → ℝ) := by
        have h : m₁.2 = ∑ v : V', b₁ v • w_fn v := (congrArg Prod.snd hm₁_eq).symm
        rw [h, hcoe_nsmul_sum]
      have hb₁_eq : b₁ = b := by
        ext v
        have hx₁_cone := (mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ hΔ').mp hx₁C
        have hcv := congrArg (c (liftV v)) h_snd
        change simplexCoord P hP h0 hσ hΔsub hΔ (liftV v) ((m₁.2 : Fin n → ℝ) + x₁) =
          c (liftV v) x at hcv
        rw [map_add] at hcv
        have hm₁_c : simplexCoord P hP h0 hσ hΔsub hΔ (liftV v) (m₁.2 : Fin n → ℝ) =
            (b₁ v : ℝ) * (a_fn v : ℝ) := by
          change c (liftV v) m₁.2 = _
          rw [hm₁_coe, hc_sum_lift b₁ v, Nat.cast_mul]
        rw [hm₁_c] at hcv
        change (b₁ v : ℝ) * (a_fn v : ℝ) + c (liftV v) x₁ = c (liftV v) x at hcv
        have h0c : 0 ≤ c (liftV v) x₁ := hx₁_cone.1 (liftV v) v.2
        have hltc : c (liftV v) x₁ < (a_fn v : ℝ) := hx₁_lt v
        have haR : (0 : ℝ) < a_fn v := Nat.cast_pos.mpr (ha_pos v)
        have hnn_x : 0 ≤ c (liftV v) x := hx_cone.1 (liftV v) v.2
        dsimp [b]
        symm
        apply (Nat.floor_eq_iff (div_nonneg hnn_x haR.le)).mpr
        rw [← hcv]
        constructor
        · rw [le_div_iff₀ haR]; linarith
        · rw [div_lt_iff₀ haR]; linarith
      subst hb₁_eq
      have hx₁_eq : x₁ = xs := by
        apply Subtype.ext
        have h1 : (m₁.2 : Fin n → ℝ) = (xm : Fin n → ℝ) := hm₁_coe.trans hxm_coe.symm
        ext i
        have hi := congrFun h_snd i
        have h1i := congrFun h1 i
        change (m₁.2 : Fin n → ℝ) i + (x₁ : Fin n → ℝ) i = (x : Fin n → ℝ) i at hi
        change (x₁ : Fin n → ℝ) i = (x : Fin n → ℝ) i - (xm : Fin n → ℝ) i
        linarith
      subst hx₁_eq
      have ha₁_eq : a₁ = a := by
        have h1 := congrArg Prod.fst hm₁_eq
        change a₁ + ∑ v : V', b v * a_fn v = m₁.1 at h1
        dsimp [a]
        omega
      subst ha₁_eq
      have hm_eq : m₁ = m := hm₁_eq.symm
      exact Prod.ext (Subtype.ext hm_eq) rfl
  · obtain ⟨_, hxC, hlt, rfl⟩ := (hS_mem d x).mp hdx
    have hdist_eq : polytopeDist P x = ∑ v : Δ.extremePoints ℝ, c v x :=
      polytopeDist_eq_sum_simplexCoord P hP h0 hσ hΔsub hΔ (coneOver_mono hΔ'.subset hxC)
    have hmem_cone := (mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ hΔ').mp hxC
    have hsum_le : polytopeDist P x ≤ (D_max : ℝ) := by
      rw [hdist_eq, hsum_V'_eq x hmem_cone.2,
        show (D_max : ℝ) = ∑ v : V', (a_fn v : ℝ) by simp [D_max]]
      exact Finset.sum_le_sum fun v _ ↦ (hlt v).le
    exact Nat.ceil_le.mpr hsum_le

/-- **Ehrhart quasi-polynomiality for rational polytopes (`ℚ`-valued)** — If `P ⊆ ℝ^n` is a
rational polytope with `0 ∈ interior P`, then `d ↦ (((ehrhartSet P (Z^n)).degreeSlice d).ncard : ℚ)`
is a quasi-polynomial on all `d : ℕ`. -/
theorem isQuasiPolynomial_rat_ehrhart {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsPolytope P)
    (h0 : (0 : Fin n → ℝ) ∈ interior P)
    (hP_rat : ∀ v ∈ P.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧
      ∃ z : Fin n → ℤ, (a : ℝ) • v = fun i ↦ (z i : ℝ)) :
    let L : Submodule ℤ (Fin n → ℝ) :=
      LinearMap.range
        ({ toFun := fun z i ↦ (z i : ℝ)
           map_add' := fun x y ↦ by ext i; simp
           map_smul' := fun c x ↦ by ext i; simp } : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℝ))
    IsQuasiPolynomial ℚ fun d : ℕ ↦ ((sliceCount (ehrhartSet P L) d : ℕ) : ℚ) := by
  classical
  intro L
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · -- When `n = 0`, `Fin 0 → ℝ` is a subsingleton, so `L = {0}` and `0 ∈ d • P` for all `d`.
    have hconst : ∀ d : ℕ, sliceCount (ehrhartSet P L) d = 1 := fun d ↦ by
      rw [sliceCount_def]
      have h0P : (0 : Fin 0 → ℝ) ∈ P := interior_subset h0
      have hset : degreeSlice (ehrhartSet P L) d = {(0 : L)} := by
        ext x
        simp only [mem_degreeSlice_iff, mem_ehrhartSet_iff, Set.mem_singleton_iff]
        constructor
        · intro _; exact Subtype.ext (Subsingleton.elim _ _)
        · rintro rfl; exact ⟨0, h0P, smul_zero _⟩
      rw [hset, Set.ncard_singleton]
    simp_rw [hconst, Nat.cast_one]
    exact (isQuasiPolynomialOfPeriod_const (1 : ℚ)).isQuasiPolynomial
  · -- When `n ≥ 1`, triangulate each facet of `P` into rational simplices and apply Fact 1.2 +
    -- `exists_polynomial_mul_sliceSeries_biUnion` +
    -- `isQuasiPolynomialOfPeriod_of_mul_one_sub_X_pow_pow_eq_poly`.
    have hL_disc : DiscreteTopology (L : Set (Fin n → ℝ)) := by
      refine discreteTopology_iff_isOpen_singleton_zero.mpr
        ⟨Metric.ball 0 1, Metric.isOpen_ball, ?_⟩
      ext ⟨x, hxL⟩
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one,
        Real.norm_eq_abs, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero,
        funext_iff, Pi.zero_apply]
      obtain ⟨z, rfl⟩ := hxL
      refine forall_congr' fun i ↦ ?_
      change |(z i : ℝ)| < 1 ↔ (z i : ℝ) = 0
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, Int.cast_eq_zero]
    have hdim_E : 1 ≤ Module.finrank ℝ (Fin n → ℝ) := by
      rw [Module.finrank_fin_fun]; exact hn_pos
    have hfacets_fin : {σ : Set (Fin n → ℝ) | IsFacet P σ}.Finite :=
      finite_facets_of_isModuleTopology hP
    let Facets : Finset (Set (Fin n → ℝ)) := hfacets_fin.toFinset
    obtain ⟨K, hKs, hKfin, hKrat⟩ :=
      exists_rat_simplicialComplex_of_isPolytope hP ⟨0, interior_subset h0⟩ hP_rat
    have hK_sub_rat : ∀ s ∈ K.faces, ∀ v ∈ (convexHull ℝ (s : Set (Fin n → ℝ))).extremePoints ℝ,
        ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin n → ℝ)) := by
      intro s hs v hv
      have hv_s : v ∈ (s : Set (Fin n → ℝ)) := extremePoints_convexHull_subset hv
      obtain ⟨a, ha, z, hz⟩ := hKrat v (Set.mem_iUnion₂.mpr ⟨s, hs, hv_s⟩)
      exact ⟨a, ha, z, hz.symm⟩
    have hfacet_tri : ∀ σ ∈ Facets,
        let K_σ := K.restrict σ
        let T_set : Set (Set (Fin n → ℝ)) :=
          {Δ | ∃ s ∈ K_σ.faces, s.card = affineDim σ + 1 ∧ Δ = convexHull ℝ (s : Set _)}
        IsPolytopeTriangulation σ T_set ∧
        ∀ Δ ∈ T_set, ∃ s ∈ K.faces, s.card = affineDim σ + 1 ∧ Δ = convexHull ℝ (s : Set _) := by
      intro σ hσ_mem
      have hσ : IsFacet P σ := hfacets_fin.mem_toFinset.mp hσ_mem
      have hσ_poly : IsPolytope σ := hP.of_isFace hσ.isFace
      have hKσ_fin : (K.restrict σ).faces.Finite :=
        hKfin.subset fun _ hs ↦ (Geometry.SimplicialComplex.mem_restrict_faces.mp hs).1
      have hKσ_space : (K.restrict σ).space = σ := by
        have hextr : IsExtreme ℝ K.space σ := hKs ▸ hσ.isFace.isExtreme
        rw [Geometry.SimplicialComplex.space_restrict_of_isExtreme hextr
          (hσ.isFace.convex hP.convex), hKs, Set.inter_eq_self_of_subset_right hσ.isFace.subset]
      obtain ⟨hT₁, _⟩ :=
        isPolytopeTriangulation_of_simplicialComplex hσ_poly hσ.nonempty (K.restrict σ)
          hKσ_fin hKσ_space
      refine ⟨hT₁, fun Δ ⟨s, hs, hcard, hEq⟩ ↦
        ⟨s, (Geometry.SimplicialComplex.mem_restrict_faces.mp hs).1, hcard, hEq⟩⟩
    let T_fin (σ : Facets) : Finset (Set (Fin n → ℝ)) :=
      (hfacet_tri σ.1 σ.2).1.finite.toFinset
    let Idx := Σ σ : Facets, T_fin σ
    let I_fin : Finset Idx := Finset.univ
    let B : Idx → Set (ℕ × L) := fun i ↦ ehrhartConeSet P L (coneOver i.2.1)
    have h_union : ehrhartSet P L = ⋃ i ∈ I_fin, B i := by
      ext ⟨d, x⟩
      simp only [mem_ehrhartSet_iff, Set.mem_iUnion, exists_prop, B, mem_ehrhartConeSet_iff]
      constructor
      · intro hxP
        obtain ⟨σ, hσ, hxσ⟩ := exists_isFacet_mem_coneOver hP h0 hdim_E (x : Fin n → ℝ)
        let σ' : Facets := ⟨σ, hfacets_fin.mem_toFinset.mpr hσ⟩
        have hT_σ' : IsPolytopeTriangulation σ
            {Δ | ∃ s ∈ (K.restrict σ).faces,
              s.card = affineDim σ + 1 ∧ Δ = convexHull ℝ (s : Set _)} :=
          (hfacet_tri σ'.1 σ'.2).1
        by_cases hx0 : (x : Fin n → ℝ) = 0
        · obtain ⟨y, hy⟩ := hσ.nonempty
          have hy_u := hT_σ'.eq_biUnion ▸ hy
          obtain ⟨Δ, hΔ, -⟩ := Set.mem_iUnion₂.mp hy_u
          exact ⟨⟨σ', ⟨Δ, hT_σ'.finite.mem_toFinset.mpr hΔ⟩⟩, Finset.mem_univ _,
            hxP, hx0 ▸ zero_mem_coneOver _⟩
        · obtain ⟨t, ht, y, hyσ, hxy⟩ :=
            (mem_coneOver_iff hσ.nonempty (hσ.isFace.convex hP.convex)).mp hxσ
          have hy_u := hT_σ'.eq_biUnion ▸ hyσ
          obtain ⟨Δ, hΔ, hyΔ⟩ := Set.mem_iUnion₂.mp hy_u
          exact ⟨⟨σ', ⟨Δ, hT_σ'.finite.mem_toFinset.mpr hΔ⟩⟩, Finset.mem_univ _,
            hxP, hxy ▸ smul_mem_coneOver ht (subset_coneOver Δ hyΔ)⟩
      · rintro ⟨_, _, hxP, -⟩; exact hxP
    have hi_spec (i : Idx) : ∃ s ∈ K.faces, s.card = affineDim i.1.1 + 1 ∧
        i.2.1 = convexHull ℝ (s : Set (Fin n → ℝ)) :=
      (hfacet_tri i.1.1 i.1.2).2 i.2.1 (((hfacet_tri i.1.1 i.1.2).1.finite.mem_toFinset).mp i.2.2)
    choose s_fn hs_faces hs_card hs_hull using hi_spec
    have hs_ext_eq (i : Idx) : i.2.1.extremePoints ℝ = (s_fn i : Set (Fin n → ℝ)) := by
      have hT_i := (hfacet_tri i.1.1 i.1.2).1
      have hsimp : IsAffineSimplexOfDim (affineDim i.1.1) i.2.1 :=
        hT_i.isAffineSimplexOfDim (hT_i.finite.mem_toFinset.mp i.2.2)
      have hcard_ext := hsimp.ncard_extremePoints
      rw [hs_hull i] at hcard_ext ⊢
      exact Set.eq_of_subset_of_ncard_le extremePoints_convexHull_subset
        (by rw [Set.ncard_coe_finset, hs_card i, hcard_ext]) (s_fn i).finite_toSet
    have hcone_inf : ∀ (W : Finset Idx) (hWne : W.Nonempty),
        (⋂ i ∈ W, coneOver i.2.1) =
          coneOver (convexHull ℝ ((W.inf' hWne s_fn : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
      intro W
      induction W using Finset.induction_on with
      | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
      | @insert i₁ W hi₁W ih =>
        intro _
        rcases W.eq_empty_or_nonempty with rfl | hWne
        · simp [hs_hull i₁]
        · have hsplit : (⋂ i ∈ insert i₁ W, coneOver i.2.1) =
              coneOver i₁.2.1 ∩ ⋂ i ∈ W, coneOver i.2.1 := by
            ext z; simp
          rw [hsplit, ih hWne]
          let t_W : Finset (Fin n → ℝ) := W.inf' hWne s_fn
          have hinf_insert : (insert i₁ W).inf' (Finset.insert_nonempty i₁ W) s_fn =
              s_fn i₁ ∩ t_W := Finset.inf'_insert hWne s_fn
          rw [hinf_insert]
          obtain ⟨j₀, hj₀W⟩ := hWne
          have ht_sub_j₀ : t_W ⊆ s_fn j₀ := Finset.inf'_le s_fn hj₀W
          have hσ₁ : IsFacet P i₁.1.1 := hfacets_fin.mem_toFinset.mp i₁.1.2
          have hσ₀ : IsFacet P j₀.1.1 := hfacets_fin.mem_toFinset.mp j₀.1.2
          have hΔ₁_sub : i₁.2.1 ⊆ i₁.1.1 :=
            (hfacet_tri i₁.1.1 i₁.1.2).1.subset
              (((hfacet_tri i₁.1.1 i₁.1.2).1.finite.mem_toFinset).mp i₁.2.2)
          have hΔ₀_sub : j₀.2.1 ⊆ j₀.1.1 :=
            (hfacet_tri j₀.1.1 j₀.1.2).1.subset
              (((hfacet_tri j₀.1.1 j₀.1.2).1.finite.mem_toFinset).mp j₀.2.2)
          have htW_sub_Δ₀ : convexHull ℝ (t_W : Set (Fin n → ℝ)) ⊆ j₀.2.1 := by
            rw [hs_hull j₀]; exact convexHull_mono (Finset.coe_subset.mpr ht_sub_j₀)
          have hcone_eq : coneOver i₁.2.1 ∩ coneOver (convexHull ℝ (t_W : Set (Fin n → ℝ))) =
              coneOver (i₁.2.1 ∩ convexHull ℝ (t_W : Set (Fin n → ℝ))) := by
            refine Set.Subset.antisymm ?_
              (Set.subset_inter (coneOver_mono Set.inter_subset_left)
                (coneOver_mono Set.inter_subset_right))
            rcases t_W.eq_empty_or_nonempty with ht_emp | ht_ne
            · simp [ht_emp]
            · rintro z ⟨hz₁, hz₂⟩
              by_cases hz0 : z = 0
              · exact hz0 ▸ zero_mem_coneOver _
              have hΔ₁_ne : i₁.2.1.Nonempty := by
                rw [hs_hull i₁]; exact (K.nonempty_of_mem_faces (hs_faces i₁)).to_set.convexHull
              have hΔ₁_conv : Convex ℝ i₁.2.1 := by
                rw [hs_hull i₁]; exact convex_convexHull ℝ _
              obtain ⟨c₁, hc₁, x₁, hx₁, hzx₁⟩ := (mem_coneOver_iff hΔ₁_ne hΔ₁_conv).mp hz₁
              obtain ⟨c₂, hc₂, x₂, hx₂, hzx₂⟩ :=
                (mem_coneOver_iff ht_ne.to_set.convexHull (convex_convexHull ℝ _)).mp hz₂
              have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ fun h ↦ hz0 (by simp [hzx₁, ← h])
              have hd₁ : polytopeDist P z = c₁ := by
                rw [hzx₁, polytopeDist_smul_of_nonneg hP h0 hc₁,
                  polytopeDist_eq_one_of_mem_isFacet hP h0 hσ₁ (hΔ₁_sub hx₁), mul_one]
              have hd₂ : polytopeDist P z = c₂ := by
                rw [hzx₂, polytopeDist_smul_of_nonneg hP h0 hc₂,
                  polytopeDist_eq_one_of_mem_isFacet hP h0 hσ₀ (hΔ₀_sub (htW_sub_Δ₀ hx₂)), mul_one]
              have hc_eq : c₁ = c₂ := hd₁.symm.trans hd₂
              have hx_eq : x₁ = x₂ := by
                have h := hzx₁.symm.trans (hc_eq ▸ hzx₂)
                simpa [inv_smul_smul₀ hc₁_pos.ne'] using congrArg (c₁⁻¹ • ·) h
              rw [hzx₁]
              exact smul_mem_coneOver hc₁ (subset_coneOver _ ⟨hx₁, hx_eq ▸ hx₂⟩)
          rw [hcone_eq]
          have hinter_hull : i₁.2.1 ∩ convexHull ℝ (t_W : Set (Fin n → ℝ)) =
              convexHull ℝ ((s_fn i₁ ∩ t_W : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
            rcases t_W.eq_empty_or_nonempty with ht_emp | ht_ne
            · simp [ht_emp]
            · have ht_face : t_W ∈ K.faces := K.down_closed (hs_faces j₀) ht_sub_j₀ ht_ne
              rw [hs_hull i₁, K.convexHull_inter_convexHull (hs_faces i₁) ht_face,
                Finset.coe_inter]
          rw [hinter_hull]
    let P_set := I_fin.powerset.erase ∅
    have hU_data : ∀ U : P_set,
        ∃ (V' : Set (Fin n → ℝ))
          (hV' : ∀ v ∈ V', ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin n → ℝ)))
          (_ : Fintype V')
          (S_U : Finset (ℕ × L)),
          Function.Injective (gradedSubmonoidHom fun v : V' ↦
            (minLatticeScale L v.1, scaledLatticeVec L v.1 (hV' v.1 v.2))) ∧
          IsFreeAddMonoidSet (ehrhartSubmonoid L V' hV') (⋂ i ∈ U.1, B i) (S_U : Set (ℕ × L)) ∧
          ∀ s ∈ S_U, s.1 ≤ ∑ v : V', minLatticeScale L v.1 := by
      intro ⟨U, hU⟩
      have hUne : U.Nonempty := Finset.nonempty_of_ne_empty (Finset.mem_erase.mp hU).1
      obtain ⟨i₀, hi₀U⟩ := hUne
      let t_U : Finset (Fin n → ℝ) := U.inf' ⟨i₀, hi₀U⟩ s_fn
      let Δ' : Set (Fin n → ℝ) := convexHull ℝ (t_U : Set (Fin n → ℝ))
      have hT_i₀ := (hfacet_tri i₀.1.1 i₀.1.2).1
      have hΔ₀_simp : IsAffineSimplexOfDim (affineDim i₀.1.1) i₀.2.1 :=
        hT_i₀.isAffineSimplexOfDim (hT_i₀.finite.mem_toFinset.mp i₀.2.2)
      have hΔ₀_sub : i₀.2.1 ⊆ i₀.1.1 :=
        hT_i₀.subset (hT_i₀.finite.mem_toFinset.mp i₀.2.2)
      have hσ₀ : IsFacet P i₀.1.1 := hfacets_fin.mem_toFinset.mp i₀.1.2
      have hΔ'_face : IsFace i₀.2.1 Δ' := by
        rw [hΔ₀_simp.isFace_iff_exists_subset_extremePoints, hs_ext_eq i₀]
        exact ⟨(t_U : Set (Fin n → ℝ)),
          Finset.coe_subset.mpr (Finset.inf'_le s_fn hi₀U), rfl⟩
      have hΔ₀_rat : ∀ v ∈ i₀.2.1.extremePoints ℝ,
          ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin n → ℝ)) := by
        rw [hs_hull i₀]
        exact hK_sub_rat (s_fn i₀) (hs_faces i₀)
      have hB_inter : (⋂ i ∈ U, B i) = ehrhartConeSet P L (coneOver Δ') := by
        have hc := hcone_inf U ⟨i₀, hi₀U⟩
        ext ⟨d, x⟩
        simp only [Set.mem_iInter, B, mem_ehrhartConeSet_iff]
        constructor
        · intro h
          have hxP : (x : Fin n → ℝ) ∈ (d : ℝ) • P := (h i₀ hi₀U).1
          have hxC : (x : Fin n → ℝ) ∈ ⋂ i ∈ U, coneOver i.2.1 :=
            Set.mem_iInter₂.mpr fun i hi ↦ (h i hi).2
          rw [hc] at hxC
          exact ⟨hxP, hxC⟩
        · rintro ⟨hxP, hxC⟩ i hi
          rw [← hc] at hxC
          exact ⟨hxP, Set.mem_iInter₂.mp hxC i hi⟩
      let V' : Set (Fin n → ℝ) := Δ'.extremePoints ℝ
      have hv_ext_mem : ∀ {v : Fin n → ℝ}, v ∈ Δ'.extremePoints ℝ → v ∈ i₀.2.1.extremePoints ℝ :=
        fun hv ↦ by rw [hΔ'_face.extremePoints_eq] at hv; exact hv.1
      let hV' : ∀ v ∈ V', ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin n → ℝ)) :=
        fun v hv ↦ hΔ₀_rat v (hv_ext_mem hv)
      let fV' : Fintype V' :=
        (hΔ₀_simp.extremePoints_finite.subset fun _ hv ↦ hv_ext_mem hv).fintype
      obtain ⟨S_U, hfree_U, hdeg_U⟩ :=
        exists_isFreeAddMonoidSet_ehrhartConeSet hP h0 hL_disc hσ₀ hΔ₀_sub hΔ₀_simp hΔ'_face
          hΔ₀_rat
      have hinj_U : Function.Injective (gradedSubmonoidHom fun v : V' ↦
          (minLatticeScale L v.1, scaledLatticeVec L v.1 (hV' v.1 v.2))) := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
        have hb : b₁ = b₂ := by
          ext v
          let u : i₀.2.1.extremePoints ℝ := ⟨v.1, hv_ext_mem v.2⟩
          have h2 := congrArg (fun p : ℕ × L ↦
            simplexCoord P hP h0 hσ₀ hΔ₀_sub hΔ₀_simp u (p.2 : Fin n → ℝ)) hEq
          have hc_eval (b : V' → ℕ) :
              simplexCoord P hP h0 hσ₀ hΔ₀_sub hΔ₀_simp u
                ((gradedSubmonoidHom (fun w : V' ↦
                  (minLatticeScale L w.1, scaledLatticeVec L w.1 (hV' w.1 w.2)))
                  (0, b)).2 : Fin n → ℝ) =
                ((b v * minLatticeScale L v.1 : ℕ) : ℝ) := by
            change simplexCoord P hP h0 hσ₀ hΔ₀_sub hΔ₀_simp u
              ((∑ w : V', b w • scaledLatticeVec L w.1 (hV' w.1 w.2) : L) : Fin n → ℝ) = _
            rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single v]
            · have hcoe : ((b v • scaledLatticeVec L v.1 (hV' v.1 v.2) : L) : Fin n → ℝ) =
                  (b v : ℝ) • ((minLatticeScale L v.1 : ℝ) • v.1) := by
                ext j; simp [nsmul_eq_mul]
              rw [hcoe, map_smul, map_smul, show v.1 = u.1 from rfl, simplexCoord_self,
                smul_eq_mul, smul_eq_mul, mul_one, Nat.cast_mul]
            · intro w _ hwu
              have hcoe : ((b w • scaledLatticeVec L w.1 (hV' w.1 w.2) : L) : Fin n → ℝ) =
                  (b w : ℝ) • ((minLatticeScale L w.1 : ℝ) • w.1) := by
                ext j; simp [nsmul_eq_mul]
              have hw_ext : w.1 ∈ i₀.2.1.extremePoints ℝ := hv_ext_mem w.2
              have hne : u ≠ ⟨w.1, hw_ext⟩ :=
                fun h ↦ hwu (Subtype.ext (congrArg Subtype.val h).symm)
              rw [hcoe, map_smul, map_smul,
                show w.1 = (⟨w.1, hw_ext⟩ : i₀.2.1.extremePoints ℝ).1 from rfl,
                simplexCoord_eq_zero_of_ne P hP h0 hσ₀ hΔ₀_sub hΔ₀_simp hne,
                smul_eq_mul, smul_eq_mul, mul_zero, mul_zero]
            · intro hv_abs; exact False.elim (hv_abs (Finset.mem_univ v))
          have h2_eq : ((b₁ v * minLatticeScale L v.1 : ℕ) : ℝ) =
              ((b₂ v * minLatticeScale L v.1 : ℕ) : ℝ) := by
            rw [← hc_eval b₁, ← hc_eval b₂]
            exact h2
          rw [Nat.cast_inj] at h2_eq
          exact Nat.eq_of_mul_eq_mul_right (minLatticeScale_pos L v.1) h2_eq
        subst hb
        have ha : a₁ = a₂ := by
          have h1 := congrArg Prod.fst hEq
          simp only [gradedSubmonoidHom_apply] at h1
          omega
        exact Prod.ext ha rfl
      refine ⟨V', hV', fV', S_U, hinj_U, ?_, hdeg_U⟩
      rw [hB_inter]
      exact hfree_U
    choose V'_fn hV'_fn fV'_fn S_fn hinj_fn hfree_fn hdeg_fn using hU_data
    let κ_fn (U : Finset Idx) (hU : U ∈ P_set) : Type := V'_fn ⟨U, hU⟩
    let _ (U : Finset Idx) (hU : U ∈ P_set) : Fintype (κ_fn U hU) := fV'_fn ⟨U, hU⟩
    obtain ⟨m, K_exp, P_num, hm_pos, hK_pos, hP_deg, hP_rel, _⟩ :=
      exists_polynomial_mul_sliceSeries_biUnion I_fin B κ_fn
        (fun U hU v ↦ (minLatticeScale L v.1, scaledLatticeVec L v.1 (hV'_fn ⟨U, hU⟩ v.1 v.2)))
        (fun U hU ↦ hinj_fn ⟨U, hU⟩)
        (fun _ _ v ↦ minLatticeScale_pos L v.1)
        (fun U hU ↦ S_fn ⟨U, hU⟩)
        (fun U hU ↦ hfree_fn ⟨U, hU⟩)
        (fun U hU ↦ hdeg_fn ⟨U, hU⟩)
    rw [← h_union] at hP_rel
    have hseries_eq : sliceSeries ℤ (ehrhartSet P L) =
        PowerSeries.mk fun d : ℕ ↦ (sliceCount (ehrhartSet P L) d : ℤ) := rfl
    rw [hseries_eq] at hP_rel
    have hqp := isQuasiPolynomialOfPeriod_of_mul_one_sub_X_pow_pow_eq_poly
      hm_pos hK_pos hP_deg hP_rel
    exact ⟨m, by simpa using hqp⟩

/-- **Ehrhart quasi-polynomiality (`ℂ`-valued)** — Complex-valued corollary of
`isQuasiPolynomial_rat_ehrhart`. -/
theorem isQuasiPolynomial_complex_ehrhart {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsPolytope P)
    (h0 : (0 : Fin n → ℝ) ∈ interior P)
    (hP_rat : ∀ v ∈ P.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧
      ∃ z : Fin n → ℤ, (a : ℝ) • v = fun i ↦ (z i : ℝ)) :
    let L : Submodule ℤ (Fin n → ℝ) :=
      LinearMap.range
        ({ toFun := fun z i ↦ (z i : ℝ)
           map_add' := fun x y ↦ by ext i; simp
           map_smul' := fun c x ↦ by ext i; simp } : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℝ))
    IsQuasiPolynomial ℂ fun d : ℕ ↦ ((sliceCount (ehrhartSet P L) d : ℕ) : ℂ) := by
  intro L
  exact (isQuasiPolynomial_rat_ehrhart hP h0 hP_rat).map (Rat.castHom ℂ)

private lemma interval_fin_one_setup (c_val : ℝ) (hc_pos : 0 < c_val) :
    let p_pos : Fin 1 → ℝ := fun _ ↦ c_val
    let p_neg : Fin 1 → ℝ := fun _ ↦ -c_val
    let P : Set (Fin 1 → ℝ) := convexHull ℝ ({p_neg, p_pos} : Set (Fin 1 → ℝ))
    let σ : Set (Fin 1 → ℝ) := {p_pos}
    IsPolytope P ∧ (0 : Fin 1 → ℝ) ∈ interior P ∧ IsFacet P σ ∧
      IsAffineSimplexOfDim (affineDim σ) σ := by
  classical
  intro p_pos p_neg P σ
  have hP_eq : P = {x : Fin 1 → ℝ | -c_val ≤ x 0 ∧ x 0 ≤ c_val} := by
    ext x
    constructor
    · intro hx
      have hconv : Convex ℝ {y : Fin 1 → ℝ | -c_val ≤ y 0 ∧ y 0 ≤ c_val} := by
        intro a ha b hb u v hu hv huv
        change -c_val ≤ u * a 0 + v * b 0 ∧ u * a 0 + v * b 0 ≤ c_val
        exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
      refine convexHull_min ?_ hconv hx
      rintro y (rfl | rfl) <;> simp [p_neg, p_pos, hc_pos.le]
    · rintro ⟨h1, h2⟩
      let t : ℝ := (x 0 + c_val) / (2 * c_val)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      have hcombo : (1 - t) • p_neg + t • p_pos = x := by
        ext i; fin_cases i
        dsimp [t, p_neg, p_pos]
        field_simp [hc_pos.ne']; ring
      rw [← hcombo]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        ht1 ht0 (by ring)
  have hP_poly : IsPolytope P := ⟨{p_neg, p_pos}, by simp [P]⟩
  have h0_int : (0 : Fin 1 → ℝ) ∈ interior P := by
    rw [mem_interior]
    refine ⟨{x : Fin 1 → ℝ | -c_val < x 0 ∧ x 0 < c_val}, fun x ⟨h1, h2⟩ ↦ ?_, ?_, ?_⟩
    · rw [hP_eq]; exact ⟨h1.le, h2.le⟩
    · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    · simp [hc_pos]
  have hP_dim : affineDim P = 1 := by
    have hle : affineDim P ≤ Module.finrank ℝ (Fin 1 → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_fin_fun] at hle
    have hge : 1 ≤ affineDim P := by
      rw [affineDim_def]
      have hne0 : p_pos -ᵥ p_neg ≠ 0 := fun h ↦ by
        have := congrFun h 0
        simp [p_pos, p_neg] at this
        linarith
      have hmem : p_pos -ᵥ p_neg ∈ vectorSpan ℝ P :=
        vsub_mem_vectorSpan ℝ
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (subset_convexHull ℝ _ (Set.mem_insert _ _))
      refine Nat.pos_of_ne_zero fun h0 ↦ hne0 ?_
      have hbot : vectorSpan ℝ P = ⊥ := Submodule.finrank_eq_zero.mp h0
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    omega
  have hσ_dim : affineDim σ = 0 := by
    dsimp [σ, affineDim_def]
    rw [vectorSpan_singleton, finrank_bot]
  have hσ_face : IsFace P σ := by
    rw [isFace_iff]
    let l : StrongDual ℝ (Fin 1 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
    refine fun _ ↦ ⟨l, ?_⟩
    ext x
    simp only [σ, Set.mem_singleton_iff, hP_eq, Set.mem_ofPred_eq, l,
      ContinuousLinearMap.proj_apply]
    constructor
    · rintro rfl; exact ⟨⟨by linarith, le_rfl⟩, fun y hy ↦ hy.2⟩
    · rintro ⟨⟨_, hx2⟩, hmax⟩
      ext i; fin_cases i
      have hge : c_val ≤ x 0 := hmax p_pos ⟨by linarith, le_rfl⟩
      exact le_antisymm hx2 hge
  have hσ_ne_P : σ ≠ P := fun hEq ↦ by
    have hmem : p_neg ∈ P := subset_convexHull ℝ _ (Set.mem_insert _ _)
    rw [← hEq, Set.mem_singleton_iff] at hmem
    have := congrFun hmem 0
    simp [p_neg, p_pos] at this; linarith
  have hσ_facet : IsFacet P σ :=
    ⟨hσ_face, Set.singleton_nonempty p_pos, hσ_ne_P, by rw [hσ_dim, hP_dim]⟩
  have hσ_simp : IsAffineSimplexOfDim (affineDim σ) σ := by
    rw [hσ_dim]
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨⟨fun _ ↦ p_pos, affineIndependent_of_subsingleton ℝ _⟩, ?_⟩
    rw [Affine.Simplex.closedSimplex_def]
    have hr : Set.range (fun _ : Fin 1 ↦ p_pos) = {p_pos} := by ext x; simp
    rw [hr, convexHull_singleton]
  exact ⟨hP_poly, h0_int, hσ_facet, hσ_simp⟩

/-- **Erratum counterexample 1 (`Δ' = ∅`)**: On the standard integer lattice `L = ℤ^1 ⊂ ℝ^1`,
rational polytope `Q = [-1, 1] ⊂ ℝ^1` (`0 ∈ int(Q)`), facet `σ = {1}`, vertex-preserving
triangulation `T = {σ}` (`Δ = σ ∈ T`), and face `Δ' = ∅`, one has `∑ v ∈ V(∅), a_v = 0`, yet
`(0, 0) ∈ A(L_∅)` forces any free basis to contain an element of degree `0`, refuting strict `< 0`.
-/
theorem exists_counterexample_ehrhartConeSet_strict_bound_empty_face :
    let L : Submodule ℤ (Fin 1 → ℝ) :=
      LinearMap.range
        ({ toFun := fun z i ↦ (z i : ℝ)
           map_add' := fun x y ↦ by ext i; simp
           map_smul' := fun c x ↦ by ext i; simp } : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℝ))
    ∃ (P σ Δ Δ' : Set (Fin 1 → ℝ)) (T : Set (Set (Fin 1 → ℝ))),
      IsPolytope P ∧ (0 : Fin 1 → ℝ) ∈ interior P ∧
      (∀ v ∈ P.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ))) ∧
      IsFacet P σ ∧ IsPolytopeTriangulation σ T ∧
      (∀ Δ₀ ∈ T, Δ₀.extremePoints ℝ ⊆ σ.extremePoints ℝ) ∧ Δ ∈ T ∧
      ∃ (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (hΔ' : IsFace Δ Δ')
        (hΔ_rat : ∀ v ∈ Δ.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ))),
        let hV' : ∀ v ∈ Δ'.extremePoints ℝ,
            ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ)) :=
          fun v hv ↦ hΔ_rat v (by rw [hΔ'.extremePoints_eq] at hv; exact hv.1)
        let _ : Fintype (Δ'.extremePoints ℝ) :=
          (hΔ.extremePoints_finite.subset fun _ hv ↦ by
            rw [hΔ'.extremePoints_eq] at hv; exact hv.1).fintype
        ¬ ∃ S : Finset (ℕ × L),
          IsFreeAddMonoidSet (ehrhartSubmonoid L (Δ'.extremePoints ℝ) hV')
            (ehrhartConeSet P L (coneOver Δ')) (S : Set (ℕ × L)) ∧
          ∀ s ∈ S, s.1 < ∑ v : Δ'.extremePoints ℝ, minLatticeScale L v.1 := by
  classical
  intro L
  obtain ⟨hP, h0, hσ, hΔ⟩ := interval_fin_one_setup 1 zero_lt_one
  let p_pos : Fin 1 → ℝ := fun _ ↦ 1
  let p_neg : Fin 1 → ℝ := fun _ ↦ -1
  let P : Set (Fin 1 → ℝ) := convexHull ℝ ({p_neg, p_pos} : Set (Fin 1 → ℝ))
  let σ : Set (Fin 1 → ℝ) := {p_pos}
  have hP_rat : ∀ v ∈ P.extremePoints ℝ,
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ)) := by
    intro v hv
    rcases extremePoints_convexHull_subset hv with rfl | hpos_eq
    · exact ⟨1, zero_lt_one, fun _ ↦ -1, by ext i; simp [p_neg]⟩
    · rw [Set.mem_singleton_iff.mp hpos_eq]
      exact ⟨1, zero_lt_one, fun _ ↦ 1, by ext i; simp [p_pos]⟩
  have hΔ_rat : ∀ v ∈ σ.extremePoints ℝ,
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ)) := by
    intro v hv
    have hv_eq : v = p_pos := extremePoints_subset hv
    subst hv_eq
    exact ⟨1, zero_lt_one, fun _ ↦ 1, by ext i; simp [p_pos]⟩
  have hT : IsPolytopeTriangulation σ {σ} := isPolytopeTriangulation_singleton hΔ
  have hT_verts : ∀ Δ₀ ∈ ({σ} : Set (Set (Fin 1 → ℝ))), Δ₀.extremePoints ℝ ⊆ σ.extremePoints ℝ :=
    fun Δ₀ hΔ₀ ↦ by rw [Set.mem_singleton_iff.mp hΔ₀]
  have hΔ' : IsFace σ (∅ : Set (Fin 1 → ℝ)) := isFace_empty σ
  refine ⟨P, σ, σ, ∅, {σ}, hP, h0, hP_rat, hσ, hT, hT_verts, Set.mem_singleton σ,
    hΔ, hΔ', hΔ_rat, ?_⟩
  let _ : Fintype ((∅ : Set (Fin 1 → ℝ)).extremePoints ℝ) :=
    (hΔ.extremePoints_finite.subset fun _ hv ↦ by
      rw [hΔ'.extremePoints_eq] at hv; exact hv.1).fintype
  dsimp only
  rintro ⟨S, hfree, hlt⟩
  have h0_mem : ((0 : ℕ), (0 : L)) ∈ ehrhartConeSet P L (coneOver (∅ : Set (Fin 1 → ℝ))) := by
    rw [mem_ehrhartConeSet_iff]
    refine ⟨⟨0, interior_subset h0, by simp⟩, zero_mem_coneOver _⟩
  obtain ⟨⟨m, s⟩, hms, -⟩ := hfree.2.2 (0, 0) h0_mem
  have hs_mem : s.1 ∈ S := Finset.mem_coe.mp s.2
  have hs_lt := hlt s.1 hs_mem
  have hemp : ((∅ : Set (Fin 1 → ℝ)).extremePoints ℝ) = ∅ := extremePoints_empty
  have hsum_zero : (∑ v : ((∅ : Set (Fin 1 → ℝ)).extremePoints ℝ), minLatticeScale L v.1) = 0 := by
    apply Finset.sum_eq_zero; intro v _; exact False.elim (by simpa [hemp] using v.2)
  rw [hsum_zero] at hs_lt
  exact Nat.not_lt_zero _ hs_lt

/-- **Erratum counterexample 2 (`Δ' = {2}` nonempty)**: On the standard integer lattice
`L = ℤ^1 ⊂ ℝ^1`, rational polytope `Q = [-2, 2] ⊂ ℝ^1` (`0 ∈ int(Q)`), facet `σ = {2}`,
vertex-preserving triangulation `T = {σ}` (`Δ = σ ∈ T`), and nonempty face `Δ' = {2}`, `a_2 = 1`
gives `∑ v ∈ V({2}), a_v = 1`, yet `(1, 1) ∈ A(L_{2})` cannot be generated over
`M = ℕ(1, 0) + ℕ(1, 2)` from basis elements of degree `< 1`. -/
theorem exists_counterexample_ehrhartConeSet_strict_bound_nonempty_face :
    let L : Submodule ℤ (Fin 1 → ℝ) :=
      LinearMap.range
        ({ toFun := fun z i ↦ (z i : ℝ)
           map_add' := fun x y ↦ by ext i; simp
           map_smul' := fun c x ↦ by ext i; simp } : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℝ))
    ∃ (P σ Δ Δ' : Set (Fin 1 → ℝ)) (T : Set (Set (Fin 1 → ℝ))),
      IsPolytope P ∧ (0 : Fin 1 → ℝ) ∈ interior P ∧
      (∀ v ∈ P.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ))) ∧
      IsFacet P σ ∧ IsPolytopeTriangulation σ T ∧
      (∀ Δ₀ ∈ T, Δ₀.extremePoints ℝ ⊆ σ.extremePoints ℝ) ∧ Δ ∈ T ∧
      ∃ (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (hΔ' : IsFace Δ Δ')
        (hΔ_rat : ∀ v ∈ Δ.extremePoints ℝ, ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ))),
        let hV' : ∀ v ∈ Δ'.extremePoints ℝ,
            ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ)) :=
          fun v hv ↦ hΔ_rat v (by rw [hΔ'.extremePoints_eq] at hv; exact hv.1)
        let _ : Fintype (Δ'.extremePoints ℝ) :=
          (hΔ.extremePoints_finite.subset fun _ hv ↦ by
            rw [hΔ'.extremePoints_eq] at hv; exact hv.1).fintype
        ¬ ∃ S : Finset (ℕ × L),
          IsFreeAddMonoidSet (ehrhartSubmonoid L (Δ'.extremePoints ℝ) hV')
            (ehrhartConeSet P L (coneOver Δ')) (S : Set (ℕ × L)) ∧
          ∀ s ∈ S, s.1 < ∑ v : Δ'.extremePoints ℝ, minLatticeScale L v.1 := by
  classical
  intro L
  obtain ⟨hP, h0, hσ, hΔ⟩ := interval_fin_one_setup 2 (by norm_num)
  let p_pos : Fin 1 → ℝ := fun _ ↦ 2
  let p_neg : Fin 1 → ℝ := fun _ ↦ -2
  let P : Set (Fin 1 → ℝ) := convexHull ℝ ({p_neg, p_pos} : Set (Fin 1 → ℝ))
  let σ : Set (Fin 1 → ℝ) := {p_pos}
  have hp_memL : ((1 : ℕ) : ℝ) • p_pos ∈ (L : Set (Fin 1 → ℝ)) :=
    ⟨fun _ ↦ 2, by ext i; simp [p_pos]⟩
  have hP_rat : ∀ v ∈ P.extremePoints ℝ,
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ)) := by
    intro v hv
    rcases extremePoints_convexHull_subset hv with rfl | hpos_eq
    · exact ⟨1, zero_lt_one, fun _ ↦ -2, by ext i; simp [p_neg]⟩
    · rw [Set.mem_singleton_iff.mp hpos_eq]
      exact ⟨1, zero_lt_one, hp_memL⟩
  have hΔ_rat : ∀ v ∈ σ.extremePoints ℝ,
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) • v ∈ (L : Set (Fin 1 → ℝ)) := by
    intro v hv
    have hv_eq : v = p_pos := extremePoints_subset hv
    subst hv_eq
    exact ⟨1, zero_lt_one, hp_memL⟩
  have hT : IsPolytopeTriangulation σ {σ} := isPolytopeTriangulation_singleton hΔ
  have hT_verts : ∀ Δ₀ ∈ ({σ} : Set (Set (Fin 1 → ℝ))), Δ₀.extremePoints ℝ ⊆ σ.extremePoints ℝ :=
    fun Δ₀ hΔ₀ ↦ by rw [Set.mem_singleton_iff.mp hΔ₀]
  have hΔ' : IsFace σ σ := isFace_self σ
  refine ⟨P, σ, σ, σ, {σ}, hP, h0, hP_rat, hσ, hT, hT_verts, Set.mem_singleton σ,
    hΔ, hΔ', hΔ_rat, ?_⟩
  let _ : Fintype (σ.extremePoints ℝ) :=
    (hΔ.extremePoints_finite.subset fun _ hv ↦ by
      rw [hΔ'.extremePoints_eq] at hv; exact hv.1).fintype
  dsimp only
  rintro ⟨S, hfree, hlt⟩
  have hext_σ : σ.extremePoints ℝ = {p_pos} := by simp [σ]
  have hscale_1 : minLatticeScale L p_pos = 1 := by
    have hpos := minLatticeScale_pos L p_pos
    have hle : minLatticeScale L p_pos ≤ 1 := by
      dsimp only [minLatticeScale]
      have hex : ∃ a : ℕ, 0 < a ∧ (a : ℝ) • p_pos ∈ (L : Set (Fin 1 → ℝ)) :=
        ⟨1, zero_lt_one, hp_memL⟩
      split_ifs with h_ex
      · exact Nat.find_min' h_ex ⟨zero_lt_one, hp_memL⟩
      · exact False.elim (h_ex hex)
    omega
  have hp_ext : p_pos ∈ σ.extremePoints ℝ := by rw [hext_σ]; exact Set.mem_singleton p_pos
  have hsum_one : (∑ v : σ.extremePoints ℝ, minLatticeScale L v.1) = 1 := by
    rw [Finset.sum_eq_single ⟨p_pos, hp_ext⟩]
    · exact hscale_1
    · intro v _ hne
      have hv_mem : v.1 ∈ ({p_pos} : Set (Fin 1 → ℝ)) := hext_σ ▸ v.2
      exact False.elim (hne (Subtype.ext (Set.mem_singleton_iff.mp hv_mem)))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  let x_one : L := ⟨fun _ ↦ 1, ⟨fun _ ↦ 1, by ext i; simp⟩⟩
  have hx_one_mem : ((1 : ℕ), x_one) ∈ ehrhartConeSet P L (coneOver σ) := by
    rw [mem_ehrhartConeSet_iff]
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_one, one_smul]
      have h14 : (1 / 4 : ℝ) • p_neg + (3 / 4 : ℝ) • p_pos = (x_one : Fin 1 → ℝ) := by
        ext i; fin_cases i; dsimp [p_neg, p_pos, x_one]; norm_num
      rw [← h14]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (by norm_num) (by norm_num) (by norm_num)
    · have hhalf : (x_one : Fin 1 → ℝ) = (1 / 2 : ℝ) • p_pos := by
        ext i; fin_cases i; dsimp [x_one, p_pos]; norm_num
      rw [hhalf]
      exact smul_mem_coneOver (by positivity) (subset_coneOver σ (Set.mem_singleton p_pos))
  obtain ⟨⟨m, s⟩, hms, -⟩ := hfree.2.2 (1, x_one) hx_one_mem
  have hs_deg_zero : s.1.1 = 0 := by
    have hs_lt := hlt s.1 (Finset.mem_coe.mp s.2)
    rw [hsum_one] at hs_lt
    omega
  have hs_mem_cone : s.1 ∈ ehrhartConeSet P L (coneOver σ) := hfree.1 s.2
  have hs_snd_zero : (s.1.2 : Fin 1 → ℝ) = 0 := by
    have hP0 : (s.1.2 : Fin 1 → ℝ) ∈ (s.1.1 : ℝ) • P := hs_mem_cone.1
    rw [hs_deg_zero, Nat.cast_zero] at hP0
    obtain ⟨y, _, hy0⟩ := Set.mem_smul_set.mp hP0
    simpa using hy0.symm
  obtain ⟨a, b, hab⟩ := (mem_gradedSubmonoid_iff _ m.1).mp m.2
  have h_snd := congrArg (fun q : ℕ × L ↦ (q.2 : Fin 1 → ℝ) 0) hms
  change ((m.1.2 : Fin 1 → ℝ) + (s.1.2 : Fin 1 → ℝ)) 0 = (x_one : Fin 1 → ℝ) 0 at h_snd
  rw [hs_snd_zero, add_zero] at h_snd
  have hm_val : (m.1.2 : Fin 1 → ℝ) 0 = 2 * (b ⟨p_pos, hp_ext⟩ : ℝ) := by
    have h2 := congrArg (fun q : ℕ × L ↦ (q.2 : Fin 1 → ℝ) 0) hab
    simp only [gradedSubmonoidHom_apply, Submodule.coe_sum, Finset.sum_apply] at h2
    rw [← h2, Finset.sum_eq_single ⟨p_pos, hp_ext⟩]
    · simp [scaledLatticeVec_coe, hscale_1, p_pos, nsmul_eq_mul, mul_comm]
    · intro v _ hne
      have hv_mem : v.1 ∈ ({p_pos} : Set (Fin 1 → ℝ)) := hext_σ ▸ v.2
      exact False.elim (hne (Subtype.ext (Set.mem_singleton_iff.mp hv_mem)))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hx_val : (x_one : Fin 1 → ℝ) 0 = 1 := rfl
  rw [hm_val, hx_val] at h_snd
  have h_nat : (2 * b ⟨p_pos, hp_ext⟩ : ℕ) = 1 := by exact_mod_cast h_snd
  omega

end TriangulationExistence

end RationalPolytopeEhrhart

end Papers.arxiv_2310_19569
