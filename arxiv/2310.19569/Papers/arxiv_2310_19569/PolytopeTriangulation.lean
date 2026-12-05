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

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision

/-!
# Finite LCMs, Affine Simplices, Module-Topology Transport, and Polytope Triangulations

Develops finite least common multiples (`natFinsetLcm`), affine $d$-simplices
(`IsAffineSimplexOfDim`), continuous linear equivalence bridges from finite-dimensional real
module-topology spaces to `EuclideanSpace` (`moduleTopologyEquivEuclidean`), and polytope
triangulations (`IsPolytopeTriangulation`) with a bridge from finite `Geometry.SimplicialComplex`es
(`isPolytopeTriangulation_of_simplicialComplex`).

## Main declarations

- `natFinsetLcm`, `natFinsetLcm_def`, `natFinsetLcm_empty`, `dvd_natFinsetLcm`, `natFinsetLcm_pos`
- `IsAffineSimplexOfDim`, `moduleTopologyEquivEuclidean`,
  `eq_convexHull_extremePoints_of_isModuleTopology`, `finite_faces_of_isModuleTopology`,
  `isFace_trans_of_isModuleTopology`
- `IsPolytopeTriangulation`, `isPolytopeTriangulation_of_simplicialComplex`

## Source correspondence

- `bound_v12.tex` (`\label{section:notation}`, lines 316–338): `natFinsetLcm`,
  `IsAffineSimplexOfDim`, `IsPolytopeTriangulation`,
  `isPolytopeTriangulation_of_simplicialComplex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex PaperLib.Convex
open scoped BigOperators Pointwise NNReal ENNReal Polynomial RealInnerProductSpace

/-! ### 1. Finite-Set Least Common Multiple -/

section NatFinsetLcm

/-- Least common multiple $\mathrm{LCM}(S)$ of a finite set of natural numbers $S$. -/
def natFinsetLcm (S : Finset ℕ) : ℕ := S.lcm id
theorem natFinsetLcm_def (S : Finset ℕ) : natFinsetLcm S = S.lcm id := rfl
@[simp, grind =] theorem natFinsetLcm_empty : natFinsetLcm ∅ = 1 := Finset.lcm_empty

/-- Every element of $S$ divides `natFinsetLcm S`. -/
theorem dvd_natFinsetLcm {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x ∣ natFinsetLcm S :=
  Finset.dvd_lcm hx

/-- If every element of $S$ is positive, then `natFinsetLcm S` is positive. -/
theorem natFinsetLcm_pos {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) : 0 < natFinsetLcm S :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨x, hx, hx0⟩ := Finset.lcm_eq_zero_iff.mp h0; exact (hS x hx).ne' hx0

end NatFinsetLcm

/-! ### 2. Affine $d$-Simplices, Triangulations, and Simplicial-Complex Bridge -/

section AffineSimplexModule
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An **affine $d$-simplex**: the closed simplex of an `Affine.Simplex ℝ E d`. -/
def IsAffineSimplexOfDim (d : ℕ) (Δ : Set E) : Prop :=
  ∃ s : Affine.Simplex ℝ E d, Δ = s.closedSimplex
theorem isAffineSimplexOfDim_def (d : ℕ) (Δ : Set E) :
    IsAffineSimplexOfDim d Δ = (∃ s : Affine.Simplex ℝ E d, Δ = s.closedSimplex) := rfl
@[simp, grind =] theorem isAffineSimplexOfDim_iff {d : ℕ} {Δ : Set E} :
    IsAffineSimplexOfDim d Δ ↔ ∃ s : Affine.Simplex ℝ E d, Δ = s.closedSimplex := Iff.rfl

theorem IsAffineSimplexOfDim.nonempty {d : ℕ} {Δ : Set E} (hΔ : IsAffineSimplexOfDim d Δ) :
    Δ.Nonempty := by obtain ⟨s, rfl⟩ := hΔ; exact s.closedSimplex_nonempty

theorem IsAffineSimplexOfDim.convex {d : ℕ} {Δ : Set E} (hΔ : IsAffineSimplexOfDim d Δ) :
    Convex ℝ Δ := by obtain ⟨s, rfl⟩ := hΔ; exact s.convex_closedSimplex

theorem IsAffineSimplexOfDim.isPolytope {d : ℕ} {Δ : Set E} (hΔ : IsAffineSimplexOfDim d Δ) :
    IsPolytope Δ := by
  classical
  obtain ⟨s, rfl⟩ := hΔ
  exact ⟨Finset.univ.image s.points, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩

theorem IsAffineSimplexOfDim.affineDim_eq {d : ℕ} {Δ : Set E} (hΔ : IsAffineSimplexOfDim d Δ) :
    affineDim Δ = d := by
  obtain ⟨s, rfl⟩ := hΔ
  rw [affineDim_def, Affine.Simplex.closedSimplex_def, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan]
  exact s.independent.finrank_vectorSpan (Fintype.card_fin _)

theorem IsAffineSimplexOfDim.extremePoints_finite {d : ℕ} {Δ : Set E}
    (hΔ : IsAffineSimplexOfDim d Δ) : (Δ.extremePoints ℝ).Finite :=
  hΔ.isPolytope.extremePoints_finite

theorem IsAffineSimplexOfDim.ncard_extremePoints {d : ℕ} {Δ : Set E}
    (hΔ : IsAffineSimplexOfDim d Δ) : (Δ.extremePoints ℝ).ncard = d + 1 := by
  obtain ⟨s, rfl⟩ := hΔ
  rw [extremePoints_closedSimplex s, Set.ncard_range_of_injective s.independent.injective,
    Nat.card_fin]

theorem IsAffineSimplexOfDim.affineIndependent_extremePoints {d : ℕ} {Δ : Set E}
    (hΔ : IsAffineSimplexOfDim d Δ) : AffineIndependent ℝ ((↑) : Δ.extremePoints ℝ → E) := by
  obtain ⟨s, rfl⟩ := hΔ
  exact AffineIndependent.mono s.independent.range (extremePoints_closedSimplex s).le

theorem IsAffineSimplexOfDim.eq_convexHull_extremePoints {d : ℕ} {Δ : Set E}
    (hΔ : IsAffineSimplexOfDim d Δ) : Δ = convexHull ℝ (Δ.extremePoints ℝ) := by
  obtain ⟨s, rfl⟩ := hΔ; rw [extremePoints_closedSimplex s, Affine.Simplex.closedSimplex_def]

private lemma affineIndependent_comp_linearEquiv (e : E ≃ₗ[ℝ] F) {ι : Type*} {p : ι → E}
    (hp : AffineIndependent ℝ p) : AffineIndependent ℝ (e ∘ p) := by
  intro s w hw hsum i hi
  rw [s.weightedVSub_eq_linear_combination hw] at hsum
  have hlin : e (s.weightedVSub p w) = 0 := by
    rw [s.weightedVSub_eq_linear_combination hw, map_sum]; simpa [map_smul] using hsum
  exact hp s w hw (e.injective (hlin.trans (map_zero e).symm)) i hi

private lemma linearEquiv_image_convexHull (e : E ≃ₗ[ℝ] F) (S : Set E) :
    (e : E → F) '' convexHull ℝ S = convexHull ℝ ((e : E → F) '' S) :=
  e.toLinearMap.image_convexHull S

theorem IsAffineSimplexOfDim.image_linearEquiv {d : ℕ} {Δ : Set E}
    (hΔ : IsAffineSimplexOfDim d Δ) (e : E ≃ₗ[ℝ] F) : IsAffineSimplexOfDim d (e '' Δ) := by
  obtain ⟨s, rfl⟩ := hΔ
  refine ⟨⟨e ∘ s.points, affineIndependent_comp_linearEquiv e s.independent⟩, ?_⟩
  rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def, Set.range_comp,
    ← linearEquiv_image_convexHull e]

theorem isAffineSimplexOfDim_image_linearEquiv (e : E ≃ₗ[ℝ] F) (d : ℕ) (Δ : Set E) :
    IsAffineSimplexOfDim d (e '' Δ) ↔ IsAffineSimplexOfDim d Δ :=
  ⟨fun h ↦ by
    simpa [show (e.symm : F → E) '' (e '' Δ) = Δ by ext; simp] using h.image_linearEquiv e.symm,
   fun h ↦ h.image_linearEquiv e⟩

theorem isAffineSimplexOfDim_image_continuousLinearEquiv [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃L[ℝ] F) (d : ℕ) (Δ : Set E) :
    IsAffineSimplexOfDim d (e '' Δ) ↔ IsAffineSimplexOfDim d Δ :=
  isAffineSimplexOfDim_image_linearEquiv e.toLinearEquiv d Δ

end AffineSimplexModule

section AffineSimplexTopological
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

theorem IsAffineSimplexOfDim.extremePoints_of_isFace {d : ℕ} {Δ Δ' : Set E}
    (_hΔ : IsAffineSimplexOfDim d Δ) (hΔ' : IsFace Δ Δ') :
    Δ'.extremePoints ℝ = Δ.extremePoints ℝ ∩ Δ' := hΔ'.extremePoints_eq

theorem IsAffineSimplexOfDim.isFace_empty {d : ℕ} {Δ : Set E} (_hΔ : IsAffineSimplexOfDim d Δ) :
    IsFace Δ ∅ := Convex.isFace_empty Δ

theorem IsAffineSimplexOfDim.isFace_self {d : ℕ} {Δ : Set E} (_hΔ : IsAffineSimplexOfDim d Δ) :
    IsFace Δ Δ := Convex.isFace_self Δ

theorem IsAffineSimplexOfDim.isFace_inter {d : ℕ} {Δ Δ₁ Δ₂ : Set E}
    (_hΔ : IsAffineSimplexOfDim d Δ) (h₁ : IsFace Δ Δ₁) (h₂ : IsFace Δ Δ₂) :
    IsFace Δ (Δ₁ ∩ Δ₂) := h₁.inter h₂

end AffineSimplexTopological

section ModuleTopologyTransport

/-- Canonical continuous `ℝ`-linear equivalence `E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))`
for a finite-dimensional real module-topology space `E`. -/
noncomputable def moduleTopologyEquivEuclidean (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsModuleTopology ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e₀ : E ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq E F finrank_euclideanSpace_fin.symm
  have : IsModuleTopology ℝ F := isModuleTopologyOfFiniteDimensional
  have : ContinuousAdd E := IsModuleTopology.toContinuousAdd ℝ E
  { e₀ with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e₀.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e₀.symm.toLinearMap }

/-- Continuous linear equivalences commute with taking `extremePoints ℝ`. -/
theorem continuousLinearEquiv_image_extremePoints {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (e : E ≃L[ℝ] F) (S : Set E) :
    e '' S.extremePoints ℝ = (e '' S).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b : E, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    fun a b ↦ image_openSegment ℝ e.toLinearMap.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

/-- Continuous linear equivalences preserve `0 ∈ interior P`. -/
theorem continuousLinearEquiv_zero_mem_interior {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F)
    {P : Set E} (h0 : (0 : E) ∈ interior P) : (0 : F) ∈ interior (e '' P) := by
  have himg : (e : E → F) '' interior P = interior ((e : E → F) '' P) :=
    e.toHomeomorph.image_interior P
  rw [← himg]
  exact ⟨0, h0, map_zero e⟩

/-- Continuous linear equivalences preserve `IsFace`. -/
theorem isFace_image_continuousLinearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (e : E ≃L[ℝ] F) (P Q : Set E) :
    IsFace (e '' P) (e '' Q) ↔ IsFace P Q := by
  rw [isFace_iff, isFace_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_continuousAffineEquiv e.toContinuousAffineEquiv⟩
  have hback := h.image_continuousAffineEquiv e.symm.toContinuousAffineEquiv
  rwa [show (e.symm.toContinuousAffineEquiv : F → E) '' (e '' P) = P by ext; simp,
    show (e.symm.toContinuousAffineEquiv : F → E) '' (e '' Q) = Q by ext; simp] at hback

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsModuleTopology ℝ E] [FiniteDimensional ℝ E]

/-- Every convex polytope in a finite-dimensional real module-topology space equals the convex hull
of its extreme points. -/
theorem eq_convexHull_extremePoints_of_isModuleTopology {P : Set E} (hP : IsPolytope P) :
    P = convexHull ℝ (P.extremePoints ℝ) := by
  let e := moduleTopologyEquivEuclidean E
  have hPe : IsPolytope (e '' P) := hP.image_linearMap e.toLinearMap
  have heq := hPe.convexHull_extremePoints
  have himg_conv : (e : E → _) '' convexHull ℝ (P.extremePoints ℝ) =
      convexHull ℝ ((e : E → _) '' P.extremePoints ℝ) :=
    e.toLinearMap.image_convexHull (P.extremePoints ℝ)
  change (e : E → _) '' P = convexHull ℝ ((e : E → _) '' P |>.extremePoints ℝ) at heq
  rw [← continuousLinearEquiv_image_extremePoints e P, ← himg_conv] at heq
  exact Set.image_injective.mpr e.injective heq

/-- Every convex polytope in a finite-dimensional real module-topology space has finitely many
faces. -/
theorem finite_faces_of_isModuleTopology {P : Set E} (hP : IsPolytope P) :
    {Q : Set E | IsFace P Q}.Finite := by
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let e := moduleTopologyEquivEuclidean E
  have hPe : IsPolytope (e '' P) := hP.image_linearMap e.toLinearMap
  refine (hPe.finite_faces.image (Set.image e.symm)).subset fun Q hQ ↦ ?_
  exact ⟨e '' Q, (isFace_image_continuousLinearEquiv e P Q).mpr hQ, by ext; simp⟩

/-- Face transitivity for convex polytopes in finite-dimensional real module-topology spaces. -/
theorem isFace_trans_of_isModuleTopology {P Q R : Set E} (hP : IsPolytope P)
    (hPQ : IsFace P Q) (hQR : IsFace Q R) : IsFace P R := by
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let e := moduleTopologyEquivEuclidean E
  have hPe : IsPolytope (e '' P) := hP.image_linearMap e.toLinearMap
  exact (isFace_image_continuousLinearEquiv e P R).mp <|
    IsFace.trans hPe ((isFace_image_continuousLinearEquiv e P Q).mpr hPQ)
      ((isFace_image_continuousLinearEquiv e Q R).mpr hQR)

/-- Complete characterization of faces of an affine $d$-simplex: $\Delta'$ is a face of $\Delta$ iff
$\Delta'$ is the convex hull of some subset of `Δ.extremePoints ℝ`. -/
theorem IsAffineSimplexOfDim.isFace_iff_exists_subset_extremePoints {d : ℕ} {Δ Δ' : Set E}
    (hΔ : IsAffineSimplexOfDim d Δ) :
    IsFace Δ Δ' ↔ ∃ I ⊆ Δ.extremePoints ℝ, Δ' = convexHull ℝ I := by
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let e := moduleTopologyEquivEuclidean E
  obtain ⟨s, rfl⟩ := hΔ
  let s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) d :=
    ⟨e ∘ s.points, affineIndependent_comp_linearEquiv e.toLinearEquiv s.independent⟩
  have hs' : e '' s.closedSimplex = s'.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def, Set.range_comp]
    exact e.toLinearMap.image_convexHull (Set.range s.points)
  rw [← isFace_image_continuousLinearEquiv e s.closedSimplex Δ', hs', isFace_closedSimplex_iff s',
    extremePoints_closedSimplex s]
  constructor
  · rintro ⟨J, hJ⟩
    refine ⟨s.points '' J, Set.image_subset_range _ _, ?_⟩
    have himg : (e : E → _) '' Δ' = (e : E → _) '' convexHull ℝ (s.points '' J) := by
      rw [hJ]
      symm
      calc
        (e : E → _) '' convexHull ℝ (s.points '' J)
            = convexHull ℝ ((e : E → _) '' (s.points '' J)) :=
          e.toLinearMap.image_convexHull (s.points '' J)
        _ = convexHull ℝ (s'.points '' J) := by congr 1; ext y; simp [s']
    exact Set.image_injective.mpr e.injective himg
  · rintro ⟨I, hI, rfl⟩
    refine ⟨s.points ⁻¹' I, ?_⟩
    calc
      (e : E → _) '' convexHull ℝ I = convexHull ℝ ((e : E → _) '' I) :=
        e.toLinearMap.image_convexHull I
      _ = convexHull ℝ (s'.points '' (s.points ⁻¹' I)) := by
        congr 1; ext y
        simp only [Set.mem_image, Set.mem_preimage, s', Function.comp_apply]
        constructor
        · rintro ⟨x, hxI, rfl⟩; obtain ⟨i, rfl⟩ := hI hxI; exact ⟨i, hxI, rfl⟩
        · rintro ⟨i, hiI, rfl⟩; exact ⟨s.points i, hiI, rfl⟩

/-- Every face $\Delta'$ of an affine $d$-simplex $\Delta$ equals the convex hull of its extreme
points. -/
theorem IsAffineSimplexOfDim.eq_convexHull_extremePoints_of_isFace {d : ℕ} {Δ Δ' : Set E}
    (hΔ : IsAffineSimplexOfDim d Δ) (hΔ' : IsFace Δ Δ') :
    Δ' = convexHull ℝ (Δ'.extremePoints ℝ) :=
  eq_convexHull_extremePoints_of_isModuleTopology (hΔ.isPolytope.of_isFace hΔ')

/-- Every affine $d$-simplex has only finitely many faces. -/
theorem IsAffineSimplexOfDim.finite_faces {d : ℕ} {Δ : Set E} (hΔ : IsAffineSimplexOfDim d Δ) :
    {Δ' : Set E | IsFace Δ Δ'}.Finite :=
  finite_faces_of_isModuleTopology hΔ.isPolytope

/-- A face of a face of an affine $d$-simplex is a face of the simplex. -/
theorem IsAffineSimplexOfDim.isFace_trans {d : ℕ} {Δ Δ₁ Δ₂ : Set E}
    (hΔ : IsAffineSimplexOfDim d Δ) (h₁ : IsFace Δ Δ₁) (h₂ : IsFace Δ₁ Δ₂) :
    IsFace Δ Δ₂ :=
  isFace_trans_of_isModuleTopology hΔ.isPolytope h₁ h₂

end ModuleTopologyTransport

section PolytopeTriangulation

/-- A **triangulation** $T$ of a subset $\sigma \subseteq E$ of affine dimension
$d = \mathrm{dim}\,\sigma$: a finite collection of affine $d$-simplices whose union is $\sigma$
and any two of which intersect in a face of the first. -/
def IsPolytopeTriangulation {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (σ : Set E) (T : Set (Set E)) : Prop :=
  T.Finite ∧ (∀ Δ ∈ T, IsAffineSimplexOfDim (affineDim σ) Δ) ∧ σ = ⋃ Δ ∈ T, Δ ∧
    ∀ Δ₁ ∈ T, ∀ Δ₂ ∈ T, IsFace Δ₁ (Δ₁ ∩ Δ₂)

theorem isPolytopeTriangulation_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (σ : Set E) (T : Set (Set E)) :
    IsPolytopeTriangulation σ T =
      (T.Finite ∧ (∀ Δ ∈ T, IsAffineSimplexOfDim (affineDim σ) Δ) ∧ σ = ⋃ Δ ∈ T, Δ ∧
        ∀ Δ₁ ∈ T, ∀ Δ₂ ∈ T, IsFace Δ₁ (Δ₁ ∩ Δ₂)) := rfl

@[simp, grind =]
theorem isPolytopeTriangulation_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {σ : Set E} {T : Set (Set E)} :
    IsPolytopeTriangulation σ T ↔
      T.Finite ∧ (∀ Δ ∈ T, IsAffineSimplexOfDim (affineDim σ) Δ) ∧ σ = ⋃ Δ ∈ T, Δ ∧
        ∀ Δ₁ ∈ T, ∀ Δ₂ ∈ T, IsFace Δ₁ (Δ₁ ∩ Δ₂) := Iff.rfl

theorem IsPolytopeTriangulation.finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {σ : Set E} {T : Set (Set E)} (hT : IsPolytopeTriangulation σ T) :
    T.Finite := hT.1

theorem IsPolytopeTriangulation.isAffineSimplexOfDim {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {σ Δ : Set E} {T : Set (Set E)} (hT : IsPolytopeTriangulation σ T)
    (hΔ : Δ ∈ T) : IsAffineSimplexOfDim (affineDim σ) Δ := hT.2.1 Δ hΔ

theorem IsPolytopeTriangulation.eq_biUnion {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {σ : Set E} {T : Set (Set E)} (hT : IsPolytopeTriangulation σ T) :
    σ = ⋃ Δ ∈ T, Δ := hT.2.2.1

theorem IsPolytopeTriangulation.isFace_inter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {σ Δ₁ Δ₂ : Set E} {T : Set (Set E)} (hT : IsPolytopeTriangulation σ T)
    (h₁ : Δ₁ ∈ T) (h₂ : Δ₂ ∈ T) : IsFace Δ₁ (Δ₁ ∩ Δ₂) := hT.2.2.2 Δ₁ h₁ Δ₂ h₂

theorem IsPolytopeTriangulation.subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {σ Δ : Set E} {T : Set (Set E)} (hT : IsPolytopeTriangulation σ T)
    (hΔ : Δ ∈ T) : Δ ⊆ σ := by
  rw [hT.eq_biUnion]; exact Set.subset_biUnion_of_mem (u := id) hΔ

/-- Singleton triangulation of an affine simplex $\{\sigma\}$. -/
theorem isPolytopeTriangulation_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {σ : Set E} (hσ : IsAffineSimplexOfDim (affineDim σ) σ) :
    IsPolytopeTriangulation σ {σ} := by
  refine ⟨Set.finite_singleton σ, fun Δ hΔ ↦ (Set.mem_singleton_iff.mp hΔ) ▸ hσ, by simp, ?_⟩
  intro Δ₁ h₁ Δ₂ h₂
  rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂, Set.inter_self]
  exact isFace_self σ

/-- Continuous linear equivalences preserve and reflect `IsPolytopeTriangulation`. -/
theorem isPolytopeTriangulation_image_continuousLinearEquiv {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (e : E ≃L[ℝ] F) (σ : Set E)
    (T : Set (Set E)) :
    IsPolytopeTriangulation (e '' σ) ((Set.image e) '' T) ↔ IsPolytopeTriangulation σ T := by
  have hdim : affineDim (e '' σ) = affineDim σ :=
    affineDim_image_affineEquiv e.toLinearEquiv.toAffineEquiv σ
  have hinj_set : Function.Injective (Set.image (e : E → F)) := Set.image_injective.mpr e.injective
  constructor
  · rintro ⟨hfin, hsimp, hunion, hinter⟩
    refine ⟨hfin.of_finite_image hinj_set.injOn, fun Δ hΔ ↦ ?_, ?_, fun Δ₁ h₁ Δ₂ h₂ ↦ ?_⟩
    · have h := hsimp (e '' Δ) ⟨Δ, hΔ, rfl⟩
      rwa [hdim, isAffineSimplexOfDim_image_continuousLinearEquiv e] at h
    · apply hinj_set
      rw [hunion, Set.image_iUnion₂]
      ext y; simp
    · have h := hinter (e '' Δ₁) ⟨Δ₁, h₁, rfl⟩ (e '' Δ₂) ⟨Δ₂, h₂, rfl⟩
      rwa [← Set.image_inter e.injective, isFace_image_continuousLinearEquiv e] at h
  · rintro ⟨hfin, hsimp, hunion, hinter⟩
    refine ⟨hfin.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨Δ, hΔ, rfl⟩
      rw [hdim, isAffineSimplexOfDim_image_continuousLinearEquiv e]
      exact hsimp Δ hΔ
    · nth_rw 1 [hunion]
      ext y
      simp only [Set.mem_image, Set.mem_iUnion]
      exact ⟨fun ⟨x, ⟨Δ, hΔ, hxΔ⟩, hxy⟩ ↦ ⟨e '' Δ, ⟨Δ, hΔ, rfl⟩, x, hxΔ, hxy⟩,
        fun ⟨_, ⟨Δ, hΔ, rfl⟩, x, hxΔ, hxy⟩ ↦ ⟨x, ⟨Δ, hΔ, hxΔ⟩, hxy⟩⟩
    · rintro _ ⟨Δ₁, h₁, rfl⟩ _ ⟨Δ₂, h₂, rfl⟩
      rw [← Set.image_inter e.injective, isFace_image_continuousLinearEquiv e]
      exact hinter Δ₁ h₁ Δ₂ h₂

private lemma isAffineSimplexOfDim_convexHull_of_mem_faces {E : Type*} [AddCommGroup E]
    [Module ℝ E] {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces) {d : ℕ}
    (hcard : s.card = d + 1) : IsAffineSimplexOfDim d (convexHull ℝ (s : Set E)) := by
  classical
  let eqv : Fin (d + 1) ≃ s := (finCongr hcard.symm).trans s.equivFin.symm
  let p : Fin (d + 1) → E := ((↑) : s → E) ∘ eqv
  have hind : AffineIndependent ℝ p := (K.indep hs).comp_embedding eqv.toEmbedding
  refine ⟨⟨p, hind⟩, ?_⟩
  rw [Affine.Simplex.closedSimplex_def]
  congr 1; ext x
  simp only [Finset.mem_coe, Set.mem_range, p, Function.comp_apply]
  exact ⟨fun hx ↦ ⟨eqv.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ (eqv i).2⟩

/-- **Bridge from `Geometry.SimplicialComplex` to `IsPolytopeTriangulation`**: if a finite
geometric simplicial complex $K$ has underlying space equal to a nonempty polytope $\sigma$, then
the convex hulls of the $(d + 1)$-vertex faces of $K$ ($d = \mathrm{dim}\,\sigma$) form a
triangulation of $\sigma$ whose extreme points all belong to the vertices of $K$. -/
theorem isPolytopeTriangulation_of_simplicialComplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsModuleTopology ℝ E] [FiniteDimensional ℝ E] {σ : Set E}
    (hσ : IsPolytope σ) (_hσ_ne : σ.Nonempty) (K : Geometry.SimplicialComplex ℝ E)
    (hK_fin : K.faces.Finite) (hK_space : K.space = σ) :
    let T : Set (Set E) :=
      {Δ | ∃ s ∈ K.faces, s.card = affineDim σ + 1 ∧ Δ = convexHull ℝ (s : Set E)}
    IsPolytopeTriangulation σ T ∧ ∀ Δ ∈ T, Δ.extremePoints ℝ ⊆ ⋃ s ∈ K.faces, (s : Set E) := by
  classical
  intro T
  let e := moduleTopologyEquivEuclidean E
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hT_fin : T.Finite :=
    (hK_fin.image fun s : Finset E ↦ convexHull ℝ (s : Set E)).subset fun _ ⟨s, hs, _, hEq⟩ ↦
      ⟨s, hs, hEq.symm⟩
  have hT_simp : ∀ Δ ∈ T, IsAffineSimplexOfDim (affineDim σ) Δ := by
    rintro _ ⟨s, hs, hcard, rfl⟩
    exact isAffineSimplexOfDim_convexHull_of_mem_faces hs hcard
  have hT_inter : ∀ Δ₁ ∈ T, ∀ Δ₂ ∈ T, IsFace Δ₁ (Δ₁ ∩ Δ₂) := by
    rintro _ ⟨s₁, hs₁, hcard₁, rfl⟩ _ ⟨s₂, hs₂, _, rfl⟩
    have hsimp₁ := isAffineSimplexOfDim_convexHull_of_mem_faces hs₁ hcard₁
    rw [K.convexHull_inter_convexHull hs₁ hs₂, hsimp₁.isFace_iff_exists_subset_extremePoints]
    refine ⟨(s₁ ∩ s₂ : Set E), ?_, rfl⟩
    have hcard_ext : ((convexHull ℝ (s₁ : Set E)).extremePoints ℝ).ncard = affineDim σ + 1 :=
      IsAffineSimplexOfDim.ncard_extremePoints hsimp₁
    have h_eq : (convexHull ℝ (s₁ : Set E)).extremePoints ℝ = (s₁ : Set E) :=
      Set.eq_of_subset_of_ncard_le extremePoints_convexHull_subset
        (by rw [Set.ncard_coe_finset, hcard₁, hcard_ext]) s₁.finite_toSet
    rw [h_eq]; exact Set.inter_subset_left
  have hT_ext : ∀ Δ ∈ T, Δ.extremePoints ℝ ⊆ ⋃ s ∈ K.faces, (s : Set E) := by
    rintro _ ⟨s, hs, _, rfl⟩
    exact extremePoints_convexHull_subset.trans (Set.subset_biUnion_of_mem hs)
  refine ⟨⟨hT_fin, hT_simp, ?_, hT_inter⟩, hT_ext⟩
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun Δ hΔ ↦ by
    rcases hΔ with ⟨s, hs, _, rfl⟩
    exact hK_space ▸ K.convexHull_subset_space hs)
  let σ' : Set F := e '' σ
  have hσ'_poly : IsPolytope σ' := hσ.image_linearMap e.toLinearMap
  have hσ'_dim : affineDim σ' = affineDim σ :=
    affineDim_image_affineEquiv e.toLinearEquiv.toAffineEquiv σ
  let U' : Set F := ⋃ Δ ∈ T, e '' Δ
  have hU'_closed : IsClosed U' := by
    change IsClosed (⋃ Δ ∈ T, e '' Δ)
    rw [← hT_fin.coe_toFinset]
    exact isClosed_biUnion_finset fun Δ hΔ ↦
      ((hT_simp Δ (hT_fin.mem_toFinset.mp hΔ)).image_linearEquiv
        e.toLinearEquiv).isPolytope.isCompact.isClosed
  suffices hint : intrinsicInterior ℝ σ' ⊆ U' by
    have hcl : σ' = closure (intrinsicInterior ℝ σ') := by
      rw [closure_intrinsicInterior_eq_closure hσ'_poly.convex,
        hσ'_poly.isCompact.isClosed.closure_eq]
    intro x hx
    have hex : e x ∈ U' :=
      hU'_closed.closure_eq ▸ closure_mono hint (hcl ▸ Set.mem_image_of_mem e hx)
    obtain ⟨Δ, hΔ, y, hy, hyx⟩ := Set.mem_iUnion₂.mp hex
    exact Set.mem_iUnion₂.mpr ⟨Δ, hΔ, e.injective hyx ▸ hy⟩
  intro x' hx'
  by_contra hx'_notU
  have hev1 : ∀ᶠ y in 𝓝 x', y ∈ affineSpan ℝ σ' → y ∈ σ' :=
    (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx').2
  have hev2 : U'ᶜ ∈ 𝓝 x' := hU'_closed.isOpen_compl.mem_nhds hx'_notU
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
  let r₂ : ℝ := r / 2
  have hr₂_pos : 0 < r₂ := half_pos hr_pos
  let C : Set F := Metric.closedBall x' r₂ ∩ (affineSpan ℝ σ' : Set F)
  have hC_conv : Convex ℝ C := (convex_closedBall x' r₂).inter (affineSpan ℝ σ').convex
  have hx'C : x' ∈ C :=
    ⟨Metric.mem_closedBall_self hr₂_pos.le, subset_affineSpan ℝ σ' (intrinsicInterior_subset hx')⟩
  have hC_sub_σ' : C ⊆ σ' ∩ U'ᶜ := fun y ⟨hyb, hyA⟩ ↦ by
    have hy_lt : y ∈ Metric.ball x' r :=
      Metric.closedBall_subset_ball (half_lt_self hr_pos) hyb
    exact ⟨(hball y hy_lt).1 hyA, (hball y hy_lt).2⟩
  have hC_span : affineSpan ℝ C = affineSpan ℝ σ' := by
    refine le_antisymm (affineSpan_le.mpr Set.inter_subset_right) ?_
    rw [affineSpan_le]
    intro y hyσ'
    by_cases hyx : y = x'
    · subst hyx; exact subset_affineSpan ℝ C hx'C
    · have hnorm_pos : 0 < ‖y - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      let t : ℝ := r₂ / ‖y - x'‖
      have ht_pos : 0 < t := div_pos hr₂_pos hnorm_pos
      let z : F := AffineMap.lineMap x' y t
      have hz_ball : z ∈ Metric.closedBall x' r₂ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        dsimp [z]
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        exact le_of_eq (div_mul_cancel₀ r₂ hnorm_pos.ne')
      have hzC : z ∈ C := ⟨hz_ball, AffineMap.lineMap_mem t hx'C.2 (subset_affineSpan ℝ σ' hyσ')⟩
      have hy_line : y = AffineMap.lineMap x' z t⁻¹ := by
        dsimp [z]
        rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
          add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, sub_add_cancel]
      rw [hy_line]
      exact AffineMap.lineMap_mem t⁻¹ (subset_affineSpan ℝ C hx'C) (subset_affineSpan ℝ C hzC)
  have hfin_face (s : Finset E) (hs : s ∈ K.faces) :
      Module.finrank ℝ (vectorSpan ℝ ((e : E → F) '' (s : Set E))) + 1 = s.card := by
    have hne : s.Nonempty := K.nonempty_of_mem_faces hs
    let eqv_img : s ≃ ((e : E → F) '' (s : Set E)) :=
      Equiv.Set.image (e : E → F) (s : Set E) e.injective
    have hcomp_eq : ((↑) : ((e : E → F) '' (s : Set E)) → F) =
        ((e : E → F) ∘ ((↑) : s → E)) ∘ eqv_img.symm := by
      ext u; obtain ⟨a, rfl⟩ := eqv_img.surjective u
      rw [Function.comp_apply, eqv_img.symm_apply_apply]; rfl
    have hind_e : AffineIndependent ℝ ((↑) : ((e : E → F) '' (s : Set E)) → F) := by
      rw [hcomp_eq]
      exact (affineIndependent_comp_linearEquiv e.toLinearEquiv (K.indep hs)).comp_embedding
        eqv_img.symm.toEmbedding
    have hfin_s := hind_e.finrank_vectorSpan (n := s.card - 1) (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset]
      exact (Nat.sub_add_cancel hne.card_pos).symm)
    rw [Subtype.range_coe] at hfin_s
    have hcard_pos : 1 ≤ s.card := hne.card_pos
    omega
  let S_low : Finset (Finset E) :=
    hK_fin.toFinset.filter fun s ↦ s.card < affineDim σ + 1
  let A_low : Finset (AffineSubspace ℝ F) :=
    S_low.image fun s : Finset E ↦ affineSpan ℝ ((e : E → F) '' (s : Set E))
  have hC_cov : C ⊆ ⋃ A ∈ A_low, (A : Set F) := by
    intro y hyC
    obtain ⟨⟨x, hxσ, rfl⟩, hy_notU⟩ := hC_sub_σ' hyC
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (hK_space.symm ▸ hxσ)
    have hs_le : s.card ≤ affineDim σ + 1 := by
      have hmono : Module.finrank ℝ (vectorSpan ℝ ((e : E → F) '' (s : Set E))) ≤ affineDim σ' :=
        affineDim_mono (Set.image_mono (hK_space ▸ K.subset_space hs))
      have := hfin_face s hs
      rw [hσ'_dim] at hmono; omega
    have hs_lt : s.card < affineDim σ + 1 := lt_of_le_of_ne hs_le fun hEq ↦
      hy_notU (Set.mem_iUnion₂.mpr ⟨convexHull ℝ (s : Set E), ⟨s, hs, hEq, rfl⟩,
        Set.mem_image_of_mem e hxs⟩)
    have hs_mem : s ∈ S_low := Finset.mem_filter.mpr ⟨hK_fin.mem_toFinset.mpr hs, hs_lt⟩
    refine Set.mem_iUnion₂.mpr ⟨affineSpan ℝ ((e : E → F) '' (s : Set E)),
      Finset.mem_image_of_mem _ hs_mem, ?_⟩
    have hx_img : e x ∈ convexHull ℝ ((e : E → F) '' (s : Set E)) :=
      e.toLinearMap.image_convexHull (s : Set E) ▸ Set.mem_image_of_mem e hxs
    exact convexHull_subset_affineSpan _ hx_img
  refine not_subset_biUnion_proper_affineSubspace ⟨x', hx'C⟩ hC_conv A_low (fun A hA hle ↦ ?_)
    hC_cov
  obtain ⟨s, hs_low, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨hs_faces, hs_lt⟩ := Finset.mem_filter.mp hs_low
  rw [hC_span] at hle
  have hdir := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan] at hdir
  have hfin_le : affineDim σ' ≤ Module.finrank ℝ (vectorSpan ℝ ((e : E → F) '' (s : Set E))) :=
    Submodule.finrank_mono hdir
  have := hfin_face s (hK_fin.mem_toFinset.mp hs_faces)
  rw [hσ'_dim] at hfin_le; omega

end PolytopeTriangulation

end Papers.arxiv_2310_19569
