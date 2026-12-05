/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mehraj Ahmad Lone and Prince Majeed, "Warped product Quasi Bi-slant Submanifolds of Kaehler
Manifolds", arXiv:2309.07603 (staged 2023-09-14), https://arxiv.org/abs/2309.07603. Original
paper copyright (c) 2023 Mehraj Ahmad Lone and Prince Majeed, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (including statement corrections and explicit
counterexamples documented in README.md#formalization-notes); no endorsement by the original authors
is implied. See
Papers/arxiv_2309_07603/README.md. -/

public import Papers.arxiv_2309_07603.SubmanifoldClasses

/-!
# Quasi Bi-Slant Submanifolds of Almost Hermitian and Kähler Manifolds

Formalization of Section 3 (and the normal-bundle splitting in Section 4) of *Warped product Quasi
Bi-slant Submanifolds of Kaehler Manifolds* (`arXiv:2309.07603`, staged 2023-09-14):

1. Orthogonal three-factor decompositions `IsOrthogonalDecomp₃` (`TM = D ⊕ D₁ ⊕ D₂`) and their
   orthogonal projections `P, Q, R`.
2. Quasi bi-slant and proper quasi bi-slant submanifolds (`IsQuasiBiSlant`,
   `IsProperQuasiBiSlant`, Definition 3.1) on canonical `TauCeti` manifolds and distributions.
3. Endomorphism decompositions (Equations (3.1)–(3.4)), the normal-bundle orthogonal splitting
   `T^⊥ M = ω(D₁) ⊕ ω(D₂) ⊕ μ` (`muSubmodule`, Equations (3.5) and (4.1)), and `J`-invariance of
   `μ`.
4. Slant-distribution endomorphism identities (Lemmas 3.3 and 3.4):
   `φ² X = -(cos² θᵢ) X` on `Dᵢ`, `⟪φ X, φ Y⟫ = (cos² θᵢ) ⟪X, Y⟫`, and
   `⟪ω X, ω Y⟫ = (sin² θᵢ) ⟪X, Y⟫` for `X, Y ∈ (Dᵢ)_x`.

## Main declarations

* `Papers.arxiv_2309_07603.IsOrthogonalDecomp₃`: orthogonal three-factor tangent decomposition
  `D ⊕ D₁ ⊕ D₂ = ⊤`.
* `Papers.arxiv_2309_07603.IsQuasiBiSlant`, `Papers.arxiv_2309_07603.IsProperQuasiBiSlant`:
  quasi bi-slant and proper quasi bi-slant submanifold predicates (Definition 3.1).
* `Papers.arxiv_2309_07603.muSubmodule`, `Papers.arxiv_2309_07603.normal_sup_muSubmodule`:
  orthogonal normal complement `μ = (ω(D₁) ⊔ ω(D₂))^⊥` and `J`-invariance of `μ`.
* `Papers.arxiv_2309_07603.IsQuasiBiSlant.tanAlmostComplex_sq_of_mem_D₁`,
  `Papers.arxiv_2309_07603.IsQuasiBiSlant.inner_tanAlmostComplex_of_mem_D₁`,
  `Papers.arxiv_2309_07603.IsQuasiBiSlant.inner_norAlmostComplex_of_mem_D₁`: Lemma 3.3.
* `Papers.arxiv_2309_07603.IsQuasiBiSlant.tanAlmostComplex_sq_of_mem_D₂`,
  `Papers.arxiv_2309_07603.IsQuasiBiSlant.inner_tanAlmostComplex_of_mem_D₂`,
  `Papers.arxiv_2309_07603.IsQuasiBiSlant.inner_norAlmostComplex_of_mem_D₂`: Lemma 3.4.

## Source correspondence

* `quasi_bislant.tex`, Section 3 (Definition 3.1, `\label{3.1}`–
  `\label{3.4}`, Eq. (3.5), Lemma 3.3, Lemma 3.4) and Section 4.

## Formalization Notes

None for Section 3 in Lean declarations (Definition 3.1 contains a harmless prose typo writing
`\theta_1 and \theta_1`; Remark 3.2 is non-formalizable informal remark prose; Lemmas 3.3 and 3.4
are proved unconditionally from Definition 3.1 + `IsRiemannianHermitian`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
open PaperLib.Geometry.Riemannian TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2309_07603

section OrthDecomp3

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Orthogonal three-factor decomposition of the tangent bundle `TM = D ⊕ D₁ ⊕ D₂`:
fiberwise `D x ⊔ D₁ x ⊔ D₂ x = ⊤` and pairwise orthogonality `D x ⊥ D₁ x`, `D x ⊥ D₂ x`, and
`D₁ x ⊥ D₂ x`. -/
def IsOrthogonalDecomp₃ (D D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M,
    D x ⊔ D₁ x ⊔ D₂ x = ⊤ ∧
      (∀ u ∈ D x, ∀ v ∈ D₁ x, inner ℝ u v = 0) ∧
      (∀ u ∈ D x, ∀ w ∈ D₂ x, inner ℝ u w = 0) ∧
      (∀ v ∈ D₁ x, ∀ w ∈ D₂ x, inner ℝ v w = 0)

@[simp, grind =]
theorem isOrthogonalDecomp₃_iff
    {D D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)} :
    IsOrthogonalDecomp₃ I D D₁ D₂ ↔
      ∀ x : M,
        D x ⊔ D₁ x ⊔ D₂ x = ⊤ ∧
          (∀ u ∈ D x, ∀ v ∈ D₁ x, inner ℝ u v = 0) ∧
          (∀ u ∈ D x, ∀ w ∈ D₂ x, inner ℝ u w = 0) ∧
          (∀ v ∈ D₁ x, ∀ w ∈ D₂ x, inner ℝ v w = 0) :=
  Iff.rfl

namespace IsOrthogonalDecomp₃

variable {D D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}
  (h : IsOrthogonalDecomp₃ I D D₁ D₂)
include h

/-- Span equality `D x ⊔ D₁ x ⊔ D₂ x = ⊤`. -/
theorem sup_eq_top (x : M) : D x ⊔ D₁ x ⊔ D₂ x = ⊤ := (h x).1

/-- Pairwise orthogonality `⟪u, v⟫ = 0` for `u ∈ D x`, `v ∈ D₁ x`. -/
theorem inner_D_D₁ {x : M} {u v : TangentSpace I x} (hu : u ∈ D x) (hv : v ∈ D₁ x) :
    inner ℝ u v = 0 := (h x).2.1 u hu v hv

/-- Pairwise orthogonality `⟪u, w⟫ = 0` for `u ∈ D x`, `w ∈ D₂ x`. -/
theorem inner_D_D₂ {x : M} {u w : TangentSpace I x} (hu : u ∈ D x) (hw : w ∈ D₂ x) :
    inner ℝ u w = 0 := (h x).2.2.1 u hu w hw

/-- Pairwise orthogonality `⟪v, w⟫ = 0` for `v ∈ D₁ x`, `w ∈ D₂ x`. -/
theorem inner_D₁_D₂ {x : M} {v w : TangentSpace I x} (hv : v ∈ D₁ x) (hw : w ∈ D₂ x) :
    inner ℝ v w = 0 := (h x).2.2.2 v hv w hw

/-- Every tangent vector `v` decomposes uniquely as `v = p + q + r` with `p ∈ D x`, `q ∈ D₁ x`,
and `r ∈ D₂ x`. -/
theorem exists_add_add_eq (x : M) (v : TangentSpace I x) :
    ∃ p ∈ D x, ∃ q ∈ D₁ x, ∃ r ∈ D₂ x, p + q + r = v := by
  have hv : v ∈ D x ⊔ D₁ x ⊔ D₂ x := by
    rw [h.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, r, hr, hur⟩ := Submodule.mem_sup.mp hv
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hu
  exact ⟨p, hp, q, hq, r, hr, by rw [hpq, hur]⟩

/-- Orthogonality between `D₁ x ⊔ D₂ x` and `D x`. -/
theorem inner_of_mem_D_of_mem_D₁_sup_D₂ {x : M} {u w : TangentSpace I x}
    (hu : u ∈ D x) (hw : w ∈ D₁ x ⊔ D₂ x) : inner ℝ u w = 0 := by
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hw
  rw [inner_add_right, h.inner_D_D₁ hu hv₁, h.inner_D_D₂ hu hv₂, add_zero]

/-- `D` and `D₁ ⊔ D₂` form an orthogonal complementary pair `IsOrthogonalCompl`. -/
theorem isOrthogonalCompl_D_sup :
    IsOrthogonalCompl I D (fun x ↦ D₁ x ⊔ D₂ x) := by
  rw [isOrthogonalCompl_iff]
  intro x
  refine ⟨?_, fun u hu w hw ↦ h.inner_of_mem_D_of_mem_D₁_sup_D₂ hu hw⟩
  rw [← sup_assoc]
  exact h.sup_eq_top x

variable [FiniteDimensional ℝ E]

/-- **Equation (3.1)**: orthogonal projections onto `D`, `D₁`, `D₂` sum to the identity:
`P_x v + Q_x v + R_x v = v`. -/
theorem starProjection_add_starProjection_add_starProjection (x : M) (v : TangentSpace I x) :
    (D x).starProjection v + (D₁ x).starProjection v + (D₂ x).starProjection v = v := by
  obtain ⟨p, hp, q, hq, r, hr, rfl⟩ := h.exists_add_add_eq x v
  have hP : (D x).starProjection (p + q + r) = p := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hp
      ((Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ ?_)
    rw [show p + q + r - p = q + r by abel, inner_add_left,
      real_inner_comm w q, h.inner_D_D₁ hw hq,
      real_inner_comm w r, h.inner_D_D₂ hw hr, add_zero]
  have hQ : (D₁ x).starProjection (p + q + r) = q := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hq
      ((Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ ?_)
    rw [show p + q + r - q = p + r by abel, inner_add_left, h.inner_D_D₁ hp hw,
      real_inner_comm w r, h.inner_D₁_D₂ hw hr, add_zero]
  have hR : (D₂ x).starProjection (p + q + r) = r := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hr
      ((Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ ?_)
    rw [add_sub_cancel_right, inner_add_left, h.inner_D_D₂ hp hw, h.inner_D₁_D₂ hq hw,
      add_zero]
  rw [hP, hQ, hR]

/-- Projections onto `D₁` and `D₂` sum to the projection onto `D₁ ⊔ D₂`. -/
theorem starProjection_D₁_add_D₂_eq_sup (x : M) (v : TangentSpace I x) :
    (D₁ x).starProjection v + (D₂ x).starProjection v = (D₁ x ⊔ D₂ x).starProjection v := by
  have h1 := h.starProjection_add_starProjection_add_starProjection x v
  have h2 := h.isOrthogonalCompl_D_sup.starProjection_add_starProjection x v
  rw [add_assoc] at h1
  exact add_left_cancel (h1.trans h2.symm)

/-- `(D x).starProjection` annihilates vectors in `D₁ x`. -/
theorem starProjection_D_of_mem_D₁ {x : M} {v : TangentSpace I x} (hv : v ∈ D₁ x) :
    (D x).starProjection v = 0 :=
  h.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right (Submodule.mem_sup_left hv)

/-- `(D x).starProjection` annihilates vectors in `D₂ x`. -/
theorem starProjection_D_of_mem_D₂ {x : M} {v : TangentSpace I x} (hv : v ∈ D₂ x) :
    (D x).starProjection v = 0 :=
  h.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right (Submodule.mem_sup_right hv)

/-- `(D₁ x).starProjection` annihilates vectors in `D x`. -/
theorem starProjection_D₁_of_mem_D {x : M} {v : TangentSpace I x} (hv : v ∈ D x) :
    (D₁ x).starProjection v = 0 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (zero_mem (D₁ x)) ?_
  rw [sub_zero]
  exact (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ h.inner_D_D₁ hv hw

/-- `(D₁ x).starProjection` annihilates vectors in `D₂ x`. -/
theorem starProjection_D₁_of_mem_D₂ {x : M} {v : TangentSpace I x} (hv : v ∈ D₂ x) :
    (D₁ x).starProjection v = 0 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (zero_mem (D₁ x)) ?_
  rw [sub_zero]
  exact (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ by
    rw [real_inner_comm]; exact h.inner_D₁_D₂ hw hv

/-- `(D₂ x).starProjection` annihilates vectors in `D x`. -/
theorem starProjection_D₂_of_mem_D {x : M} {v : TangentSpace I x} (hv : v ∈ D x) :
    (D₂ x).starProjection v = 0 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (zero_mem (D₂ x)) ?_
  rw [sub_zero]
  exact (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ h.inner_D_D₂ hv hw

/-- `(D₂ x).starProjection` annihilates vectors in `D₁ x`. -/
theorem starProjection_D₂_of_mem_D₁ {x : M} {v : TangentSpace I x} (hv : v ∈ D₁ x) :
    (D₂ x).starProjection v = 0 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (zero_mem (D₂ x)) ?_
  rw [sub_zero]
  exact (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ h.inner_D₁_D₂ hv hw

/-- Orthogonality of `starProjection` onto `D x` and `D₁ x`. -/
theorem inner_starProjection_D_D₁ (x : M) (u v : TangentSpace I x) :
    inner ℝ ((D x).starProjection u) ((D₁ x).starProjection v) = 0 :=
  h.inner_D_D₁ (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)

/-- Orthogonality of `starProjection` onto `D x` and `D₂ x`. -/
theorem inner_starProjection_D_D₂ (x : M) (u v : TangentSpace I x) :
    inner ℝ ((D x).starProjection u) ((D₂ x).starProjection v) = 0 :=
  h.inner_D_D₂ (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)

/-- Orthogonality of `starProjection` onto `D₁ x` and `D₂ x`. -/
theorem inner_starProjection_D₁_D₂ (x : M) (u v : TangentSpace I x) :
    inner ℝ ((D₁ x).starProjection u) ((D₂ x).starProjection v) = 0 :=
  h.inner_D₁_D₂ (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)

end IsOrthogonalDecomp₃

end OrthDecomp3

section MuSubmodule

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]

variable (I I') in
/-- **Equations (3.5) and (4.1)**: the invariant orthogonal complement `μ_x` of
`ω_x(D₁ x) ⊕ ω_x(D₂ x)` inside the normal space `(range (dφ_x))ᗮ`. -/
def muSubmodule (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    Submodule ℝ (TangentSpace I' (φ x)) :=
  (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ ⊓
    (Submodule.map (norAlmostComplex I I' φ J x).toLinearMap (D₁ x) ⊔
      Submodule.map (norAlmostComplex I I' φ J x).toLinearMap (D₂ x))ᗮ

theorem muSubmodule_def (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    muSubmodule I I' φ J D₁ D₂ x =
      (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ ⊓
        (Submodule.map (norAlmostComplex I I' φ J x).toLinearMap (D₁ x) ⊔
          Submodule.map (norAlmostComplex I I' φ J x).toLinearMap (D₂ x))ᗮ := by
  rfl

/-- Membership characterization of `muSubmodule`: `ν ∈ μ_x` iff `ν ⊥ range(dφ_x)`,
`ν ⊥ ω_x(D₁ x)`, and `ν ⊥ ω_x(D₂ x)`. -/
@[simp, grind =]
theorem mem_muSubmodule {φ : M → N} {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)} {x : M} {ν : TangentSpace I' (φ x)} :
    ν ∈ muSubmodule I I' φ J D₁ D₂ x ↔
      ν ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ ∧
        (∀ u ∈ D₁ x, inner ℝ ν (norAlmostComplex I I' φ J x u) = 0) ∧
        (∀ w ∈ D₂ x, inner ℝ ν (norAlmostComplex I I' φ J x w) = 0) := by
  rw [muSubmodule_def, Submodule.mem_inf, Submodule.mem_orthogonal]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩, fun ⟨h1, h2⟩ z hz ↦ ?_⟩
  · rw [real_inner_comm]
    exact h _ (Submodule.mem_sup_left ⟨u, hu, rfl⟩)
  · rw [real_inner_comm]
    exact h _ (Submodule.mem_sup_right ⟨w, hw, rfl⟩)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    have hu0 : inner ℝ (norAlmostComplex I I' φ J x u) ν = 0 :=
      (real_inner_comm _ _).trans (h1 u hu)
    have hw0 : inner ℝ (norAlmostComplex I I' φ J x w) ν = 0 :=
      (real_inner_comm _ _).trans (h2 w hw)
    dsimp only [ContinuousLinearMap.coe_coe]
    rw [inner_add_left, hu0, hw0, add_zero]

/-- **Equations (3.5) and (4.1)**: orthogonal decomposition of the normal space
`(range dφ_x)^⊥ = ω_x(D₁ x) ⊔ ω_x(D₂ x) ⊔ μ_x`. -/
theorem normal_sup_muSubmodule (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    Submodule.map (norAlmostComplex I I' φ J x).toLinearMap (D₁ x) ⊔
        Submodule.map (norAlmostComplex I I' φ J x).toLinearMap (D₂ x) ⊔
        muSubmodule I I' φ J D₁ D₂ x =
      (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ := by
  let W₁ := Submodule.map (norAlmostComplex I I' φ J x).toLinearMap (D₁ x)
  let W₂ := Submodule.map (norAlmostComplex I I' φ J x).toLinearMap (D₂ x)
  let Nsp := (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ
  have hW₁_le : W₁ ≤ Nsp := by
    rintro _ ⟨u, _, rfl⟩
    exact norAlmostComplex_mem_orthogonal φ J x u
  have hW₂_le : W₂ ≤ Nsp := by
    rintro _ ⟨v, _, rfl⟩
    exact norAlmostComplex_mem_orthogonal φ J x v
  have hW_le : W₁ ⊔ W₂ ≤ Nsp := sup_le hW₁_le hW₂_le
  refine le_antisymm (sup_le hW_le inf_le_left) fun ν hν ↦ ?_
  have hdec := (W₁ ⊔ W₂).starProjection_add_starProjection_orthogonal ν
  have h1 : (W₁ ⊔ W₂).starProjection ν ∈ W₁ ⊔ W₂ := Submodule.starProjection_apply_mem _ _
  have h2mem : (W₁ ⊔ W₂)ᗮ.starProjection ν ∈ Nsp := by
    rw [Submodule.starProjection_orthogonal_val]
    exact Nsp.sub_mem hν (hW_le h1)
  have h2 : (W₁ ⊔ W₂)ᗮ.starProjection ν ∈ Nsp ⊓ (W₁ ⊔ W₂)ᗮ :=
    ⟨h2mem, Submodule.starProjection_apply_mem _ _⟩
  exact hdec ▸ Submodule.mem_sup.mpr ⟨_, h1, _, h2, rfl⟩

end MuSubmodule

section QuasiBiSlantDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]

variable (I I') in
/-- **Definition 3.1 (Quasi bi-slant submanifold)**: an immersion `φ : M → N` into an almost
Hermitian manifold `(N, J, g)` equipped with an orthogonal tangent decomposition
`TM = D ⊕ D₁ ⊕ D₂` and slant angles `θ₁, θ₂ ∈ [0, π/2]` such that:
- `D` is `J`-invariant (`J(dφ_x(D_x)) ⊆ dφ_x(D_x)`),
- `J(dφ_x(D₁ x)) ⊥ dφ_x(D₂ x)`,
- `D₁` is slant with constant angle `θ₁`, and `D₂` is slant with constant angle `θ₂`. -/
structure IsQuasiBiSlant (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) (θ₁ θ₂ : ℝ) : Prop where
  /-- Orthogonal three-factor decomposition `TM = D ⊕ D₁ ⊕ D₂`. -/
  decomp : IsOrthogonalDecomp₃ I D D₁ D₂
  /-- Invariance of `D` under `J`. -/
  invariant_D : IsInvariantDistribution I I' φ J D
  /-- Orthogonality `J(dφ_x(D₁ x)) ⊥ dφ_x(D₂ x)`. -/
  orth_J_D₁_D₂ :
    ∀ x : M, ∀ u ∈ D₁ x, ∀ v ∈ D₂ x,
      inner ℝ (J (φ x) (mfderiv I I' φ x u)) (mfderiv I I' φ x v) = 0
  /-- Constant slantness of `D₁` with angle `θ₁`. -/
  slant_D₁ : IsSlantDistribution I I' φ J D₁ θ₁
  /-- Constant slantness of `D₂` with angle `θ₂`. -/
  slant_D₂ : IsSlantDistribution I I' φ J D₂ θ₂

variable (I I') in
/-- **Proper quasi bi-slant submanifold**: a quasi bi-slant submanifold whose slant angles
satisfy `θ₁, θ₂ ∈ (0, π/2)` (non-invariant and non-totally-real slant factors). -/
structure IsProperQuasiBiSlant (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) (θ₁ θ₂ : ℝ) : Prop where
  /-- Underlying quasi bi-slant structure. -/
  toIsQuasiBiSlant : IsQuasiBiSlant I I' φ J D D₁ D₂ θ₁ θ₂
  /-- Strict slant angle `θ₁ ∈ (0, π/2)`. -/
  θ₁_mem_Ioo : θ₁ ∈ Set.Ioo 0 (Real.pi / 2)
  /-- Strict slant angle `θ₂ ∈ (0, π/2)`. -/
  θ₂_mem_Ioo : θ₂ ∈ Set.Ioo 0 (Real.pi / 2)

namespace IsQuasiBiSlant

variable {φ : M → N} {J : TauCeti.SmoothAlmostComplexStructure I' N}
  {D D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)} {θ₁ θ₂ : ℝ}
  (hq : IsQuasiBiSlant I I' φ J D D₁ D₂ θ₁ θ₂)
include hq

/-- Symmetric orthogonality `J(dφ_x(D₂ x)) ⊥ dφ_x(D₁ x)` deduced from `J(D₁) ⊥ D₂` and
`J.IsRiemannianHermitian`. -/
theorem orth_J_D₂_D₁ (hJ : J.IsRiemannianHermitian) (x : M) {u v : TangentSpace I x}
    (hu : u ∈ D₁ x) (hv : v ∈ D₂ x) :
    inner ℝ (J (φ x) (mfderiv I I' φ x v)) (mfderiv I I' φ x u) = 0 := by
  rw [hJ.inner_apply_left, neg_eq_zero, real_inner_comm]
  exact hq.orth_J_D₁_D₂ x u hu v hv

/-- Tangential part `φ_x` preserves `D x` and normal part `ω_x` vanishes on `D x`. -/
theorem tan_mem_D_and_nor_eq_zero {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    {x : M} {u : TangentSpace I x} (hu : u ∈ D x) :
    tanAlmostComplex I I' φ J x u ∈ D x ∧ norAlmostComplex I I' φ J x u = 0 :=
  (isInvariantDistribution_iff_tan_nor hφ).mp hq.invariant_D x u hu

/-- **Equation (3.2) / (3.3) / (3.4)**:
`J(dφ_x v) = dφ_x(φ_x P_x v) + dφ_x(φ_x Q_x v) + ω_x(Q_x v) + dφ_x(φ_x R_x v) + ω_x(R_x v)`. -/
theorem J_mfderiv_decomp {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (x : M) (v : TangentSpace I x) :
    J (φ x) (mfderiv I I' φ x v) =
      mfderiv I I' φ x (tanAlmostComplex I I' φ J x ((D x).starProjection v)) +
        mfderiv I I' φ x (tanAlmostComplex I I' φ J x ((D₁ x).starProjection v)) +
        norAlmostComplex I I' φ J x ((D₁ x).starProjection v) +
        mfderiv I I' φ x (tanAlmostComplex I I' φ J x ((D₂ x).starProjection v)) +
        norAlmostComplex I I' φ J x ((D₂ x).starProjection v) := by
  have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection x v
  have hJ0 : norAlmostComplex I I' φ J x ((D x).starProjection v) = 0 :=
    (hq.tan_mem_D_and_nor_eq_zero hφ (Submodule.starProjection_apply_mem _ _)).2
  have hL (w : TangentSpace I x) :
      J (φ x) (mfderiv I I' φ x w) =
        mfderiv I I' φ x (tanAlmostComplex I I' φ J x w) + norAlmostComplex I I' φ J x w :=
    (mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x w).symm
  have h1 : mfderiv I I' φ x v =
      (mfderiv I I' φ x ((D x).starProjection v) + mfderiv I I' φ x ((D₁ x).starProjection v)) +
        mfderiv I I' φ x ((D₂ x).starProjection v) := by
    rw [← map_add, ← map_add, hdec]
  rw [h1]
  change (J.toEndomorphism (φ x)) _ = _
  rw [map_add, map_add]
  change J (φ x) (mfderiv I I' φ x ((D x).starProjection v)) +
      J (φ x) (mfderiv I I' φ x ((D₁ x).starProjection v)) +
      J (φ x) (mfderiv I I' φ x ((D₂ x).starProjection v)) = _
  rw [hL ((D x).starProjection v), hJ0, add_zero, hL ((D₁ x).starProjection v),
    hL ((D₂ x).starProjection v)]
  abel

/-- Tangential decomposition of `φ_x v`:
`φ_x v = φ_x (P_x v) + φ_x (Q_x v) + φ_x (R_x v)`. -/
theorem tanAlmostComplex_decomp (x : M) (v : TangentSpace I x) :
    tanAlmostComplex I I' φ J x v =
      tanAlmostComplex I I' φ J x ((D x).starProjection v) +
        tanAlmostComplex I I' φ J x ((D₁ x).starProjection v) +
        tanAlmostComplex I I' φ J x ((D₂ x).starProjection v) := by
  have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection x v
  conv_lhs => rw [← hdec, map_add, map_add]

/-- Normal decomposition of `ω_x v`:
`ω_x v = ω_x (Q_x v) + ω_x (R_x v)`. -/
theorem norAlmostComplex_decomp {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (x : M) (v : TangentSpace I x) :
    norAlmostComplex I I' φ J x v =
      norAlmostComplex I I' φ J x ((D₁ x).starProjection v) +
        norAlmostComplex I I' φ J x ((D₂ x).starProjection v) := by
  have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection x v
  have hJ0 : norAlmostComplex I I' φ J x ((D x).starProjection v) = 0 :=
    (hq.tan_mem_D_and_nor_eq_zero hφ (Submodule.starProjection_apply_mem _ _)).2
  conv_lhs => rw [← hdec, map_add, map_add, hJ0, zero_add]

/-- On `D₁`, `φ_x u` lies in `D₁ x` (no `D` or `D₂` component). -/
theorem tanAlmostComplex_mem_D₁ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {u : TangentSpace I x} (hu : u ∈ D₁ x) :
    tanAlmostComplex I I' φ J x u ∈ D₁ x := by
  have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection x
    (tanAlmostComplex I I' φ J x u)
  have hP0 : (D x).starProjection (tanAlmostComplex I I' φ J x u) = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left, Submodule.inner_starProjection_left_eq_right,
      inner_tanAlmostComplex_left φ hJ, real_inner_comm]
    have hDmem : tanAlmostComplex I I' φ J x ((D x).starProjection w) ∈ D x :=
      (hq.tan_mem_D_and_nor_eq_zero hφ (Submodule.starProjection_apply_mem _ _)).1
    rw [hq.decomp.inner_D_D₁ hDmem hu, neg_zero]
  have hR0 : (D₂ x).starProjection (tanAlmostComplex I I' φ J x u) = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left, Submodule.inner_starProjection_left_eq_right,
      inner_tanAlmostComplex_eq_inner_J]
    exact hq.orth_J_D₁_D₂ x u hu _ (Submodule.starProjection_apply_mem _ _)
  rw [hP0, zero_add, hR0, add_zero] at hdec
  rw [← hdec]
  exact Submodule.starProjection_apply_mem _ _

/-- On `D₂`, `φ_x v` lies in `D₂ x` (no `D` or `D₁` component). -/
theorem tanAlmostComplex_mem_D₂ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {v : TangentSpace I x} (hv : v ∈ D₂ x) :
    tanAlmostComplex I I' φ J x v ∈ D₂ x := by
  have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection x
    (tanAlmostComplex I I' φ J x v)
  have hP0 : (D x).starProjection (tanAlmostComplex I I' φ J x v) = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left, Submodule.inner_starProjection_left_eq_right,
      inner_tanAlmostComplex_left φ hJ, real_inner_comm]
    have hDmem : tanAlmostComplex I I' φ J x ((D x).starProjection w) ∈ D x :=
      (hq.tan_mem_D_and_nor_eq_zero hφ (Submodule.starProjection_apply_mem _ _)).1
    rw [hq.decomp.inner_D_D₂ hDmem hv, neg_zero]
  have hQ0 : (D₁ x).starProjection (tanAlmostComplex I I' φ J x v) = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left, Submodule.inner_starProjection_left_eq_right,
      inner_tanAlmostComplex_eq_inner_J]
    exact hq.orth_J_D₂_D₁ hJ x (Submodule.starProjection_apply_mem _ _) hv
  rw [hP0, hQ0, zero_add, zero_add] at hdec
  rw [← hdec]
  exact Submodule.starProjection_apply_mem _ _

/-- Orthogonality of normal parts `ω_x(D₁ x)` and `ω_x(D₂ x)` (Equations (3.5) and (4.1)). -/
theorem inner_norAlmostComplex_D₁_D₂ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {u v : TangentSpace I x}
    (hu : u ∈ D₁ x) (hv : v ∈ D₂ x) :
    inner ℝ (norAlmostComplex I I' φ J x u) (norAlmostComplex I I' φ J x v) = 0 := by
  have hJuv : inner ℝ (J (φ x) (mfderiv I I' φ x u)) (J (φ x) (mfderiv I I' φ x v)) = 0 := by
    rw [hJ.inner_apply, hφ.inner_mfderiv, hq.decomp.inner_D₁_D₂ hu hv]
  have hdec1 := mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x u
  have hdec2 := mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x v
  rw [← hdec1, ← hdec2, inner_add_left, inner_add_right, inner_add_right,
    hφ.inner_mfderiv, hq.decomp.inner_D₁_D₂ (hq.tanAlmostComplex_mem_D₁ hφ hJ hu)
      (hq.tanAlmostComplex_mem_D₂ hφ hJ hv),
    real_inner_comm (norAlmostComplex I I' φ J x v)
      (mfderiv I I' φ x (tanAlmostComplex I I' φ J x u)),
    inner_norAlmostComplex_mfderiv_eq_zero,
    inner_norAlmostComplex_mfderiv_eq_zero] at hJuv
  linarith

/-- **`J`-invariance of `μ`**: for any `ν ∈ μ_x`, `J(ν) ∈ μ_x` (i.e. `B_x ν = 0` and
`C_x ν ∈ μ_x`). -/
theorem J_mem_muSubmodule {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {ν : TangentSpace I' (φ x)}
    (hν : ν ∈ muSubmodule I I' φ J D₁ D₂ x) :
    J (φ x) ν ∈ muSubmodule I I' φ J D₁ D₂ x := by
  rw [mem_muSubmodule] at hν ⊢
  refine ⟨?_, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection x v
    have hvP : (D x).starProjection v ∈ D x := Submodule.starProjection_apply_mem _ _
    have hvQ : (D₁ x).starProjection v ∈ D₁ x := Submodule.starProjection_apply_mem _ _
    have hvR : (D₂ x).starProjection v ∈ D₂ x := Submodule.starProjection_apply_mem _ _
    have hD_inv : ∀ z ∈ D x, inner ℝ (mfderiv I I' φ x z) (J (φ x) ν) = 0 := by
      intro z hz
      obtain ⟨z', hz', hJz'⟩ := (isInvariantDistribution_iff.mp hq.invariant_D) x z hz
      rw [real_inner_comm, hJ.inner_apply_left, ← hJz', real_inner_comm]
      exact neg_eq_zero.mpr (Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self _ z') hν.1)
    have hD₁_orth : ∀ z ∈ D₁ x, inner ℝ (mfderiv I I' φ x z) (J (φ x) ν) = 0 := by
      intro z hz
      rw [real_inner_comm, hJ.inner_apply_left, neg_eq_zero,
        ← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x z, inner_add_right]
      have htan : inner ℝ ν (mfderiv I I' φ x (tanAlmostComplex I I' φ J x z)) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν.1
      rw [htan, zero_add]
      exact hν.2.1 z hz
    have hD₂_orth : ∀ z ∈ D₂ x, inner ℝ (mfderiv I I' φ x z) (J (φ x) ν) = 0 := by
      intro z hz
      rw [real_inner_comm, hJ.inner_apply_left, neg_eq_zero,
        ← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x z, inner_add_right]
      have htan : inner ℝ ν (mfderiv I I' φ x (tanAlmostComplex I I' φ J x z)) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν.1
      rw [htan, zero_add]
      exact hν.2.2 z hz
    dsimp only [ContinuousLinearMap.coe_coe]
    rw [← hdec, map_add, map_add, inner_add_left, inner_add_left,
      hD_inv _ hvP, hD₁_orth _ hvQ, hD₂_orth _ hvR, zero_add, zero_add]
  · have hJorth : inner ℝ (J (φ x) ν) (J (φ x) (mfderiv I I' φ x u)) = 0 := by
      rw [hJ.inner_apply]
      exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ u) hν.1
    have htan : inner ℝ (J (φ x) ν)
        (mfderiv I I' φ x (tanAlmostComplex I I' φ J x u)) = 0 := by
      rw [hJ.inner_apply_left, neg_eq_zero, real_inner_comm,
        ← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x
          (tanAlmostComplex I I' φ J x u),
        inner_add_left]
      have htan' : inner ℝ (mfderiv I I' φ x (tanAlmostComplex I I' φ J x
          (tanAlmostComplex I I' φ J x u))) ν = 0 :=
        Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν.1
      rw [htan', zero_add, real_inner_comm]
      exact hν.2.1 _ (hq.tanAlmostComplex_mem_D₁ hφ hJ hu)
    rw [← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x u, inner_add_right, htan,
      zero_add] at hJorth
    exact hJorth
  · have hJorth : inner ℝ (J (φ x) ν) (J (φ x) (mfderiv I I' φ x w)) = 0 := by
      rw [hJ.inner_apply]
      exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ w) hν.1
    have htan : inner ℝ (J (φ x) ν)
        (mfderiv I I' φ x (tanAlmostComplex I I' φ J x w)) = 0 := by
      rw [hJ.inner_apply_left, neg_eq_zero, real_inner_comm,
        ← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x
          (tanAlmostComplex I I' φ J x w),
        inner_add_left]
      have htan' : inner ℝ (mfderiv I I' φ x (tanAlmostComplex I I' φ J x
          (tanAlmostComplex I I' φ J x w))) ν = 0 :=
        Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν.1
      rw [htan', zero_add, real_inner_comm]
      exact hν.2.2 _ (hq.tanAlmostComplex_mem_D₂ hφ hJ hw)
    rw [← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x w, inner_add_right, htan,
      zero_add] at hJorth
    exact hJorth

/-- Tangential part `B_x ν` vanishes for `ν ∈ μ_x`. -/
theorem norTanAlmostComplex_eq_zero_of_mem_mu {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {ν : TangentSpace I' (φ x)}
    (hν : ν ∈ muSubmodule I I' φ J D₁ D₂ x) :
    norTanAlmostComplex I I' φ J x ν = 0 := by
  have hJν := (mem_muSubmodule.mp (hq.J_mem_muSubmodule hφ hJ hν)).1
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [norTanAlmostComplex_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ v) hJν

end IsQuasiBiSlant

private lemma polarize_tan_inner {φ : M → N} {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {x : M} (S : Submodule ℝ (TangentSpace I x)) (c : ℝ)
    (hnorm : ∀ z ∈ S,
      inner ℝ (tanAlmostComplex I I' φ J x z) (tanAlmostComplex I I' φ J x z) =
        c * inner ℝ z z)
    {u v : TangentSpace I x} (hu : u ∈ S) (hv : v ∈ S)
    (hsym : inner ℝ (tanAlmostComplex I I' φ J x u) (tanAlmostComplex I I' φ J x v) =
      inner ℝ (tanAlmostComplex I I' φ J x v) (tanAlmostComplex I I' φ J x u)) :
    inner ℝ (tanAlmostComplex I I' φ J x u) (tanAlmostComplex I I' φ J x v) = c * inner ℝ u v := by
  have hadd := hnorm (u + v) (S.add_mem hu hv)
  have hu' := hnorm u hu
  have hv' := hnorm v hv
  have hvu : inner ℝ v u = inner ℝ u v := real_inner_comm u v
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_add_left, inner_add_right,
    inner_add_right, ← hsym, hvu] at hadd
  linarith

private lemma inner_nor_of_inner_tan {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) {J : TauCeti.SmoothAlmostComplexStructure I' N}
    (hJ : J.IsRiemannianHermitian) (x : M) (θ : ℝ) (u v : TangentSpace I x)
    (htan : inner ℝ (tanAlmostComplex I I' φ J x u) (tanAlmostComplex I I' φ J x v) =
      Real.cos θ ^ 2 * inner ℝ u v) :
    inner ℝ (norAlmostComplex I I' φ J x u) (norAlmostComplex I I' φ J x v) =
      Real.sin θ ^ 2 * inner ℝ u v := by
  have hJuv : inner ℝ (J (φ x) (mfderiv I I' φ x u)) (J (φ x) (mfderiv I I' φ x v)) =
      inner ℝ u v := by
    rw [hJ.inner_apply, hφ.inner_mfderiv]
  rw [← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x u,
    ← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x v,
    inner_add_left, inner_add_right, inner_add_right, hφ.inner_mfderiv,
    real_inner_comm (norAlmostComplex I I' φ J x v)
      (mfderiv I I' φ x (tanAlmostComplex I I' φ J x u)),
    inner_norAlmostComplex_mfderiv_eq_zero,
    inner_norAlmostComplex_mfderiv_eq_zero, htan, add_zero, zero_add] at hJuv
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    inner ℝ (norAlmostComplex I I' φ J x u) (norAlmostComplex I I' φ J x v)
        = (1 - Real.cos θ ^ 2) * inner ℝ u v := by linarith
    _ = Real.sin θ ^ 2 * inner ℝ u v := by
      have hsin : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith
      rw [hsin]

namespace IsQuasiBiSlant

variable {φ : M → N} {J : TauCeti.SmoothAlmostComplexStructure I' N}
  {D D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)} {θ₁ θ₂ : ℝ}
  (hq : IsQuasiBiSlant I I' φ J D D₁ D₂ θ₁ θ₂)
include hq

/-- **Lemma 3.3 (ii)**: `⟪φ_x u, φ_x v⟫ = cos² θ₁ * ⟪u, v⟫` for `u, v ∈ D₁ x`. -/
theorem inner_tanAlmostComplex_of_mem_D₁ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {u v : TangentSpace I x}
    (hu : u ∈ D₁ x) (hv : v ∈ D₁ x) :
    inner ℝ (tanAlmostComplex I I' φ J x u) (tanAlmostComplex I I' φ J x v) =
      Real.cos θ₁ ^ 2 * inner ℝ u v := by
  refine polarize_tan_inner (D₁ x) (Real.cos θ₁ ^ 2) (fun z hz ↦ ?_) hu hv
    (real_inner_comm _ _)
  have hproj : (D₁ x).starProjection (tanAlmostComplex I I' φ J x z) =
      tanAlmostComplex I I' φ J x z :=
    Submodule.starProjection_eq_self_iff.mpr (hq.tanAlmostComplex_mem_D₁ hφ hJ hz)
  have hsl := (isSlantDistribution_iff.mp hq.slant_D₁).2 x z hz
  rw [hproj] at hsl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hsl, mul_pow]

/-- **Lemma 3.3 (i)**: `φ_x² u = -(cos² θ₁) • u` for `u ∈ D₁ x`. -/
theorem tanAlmostComplex_sq_of_mem_D₁ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {u : TangentSpace I x} (hu : u ∈ D₁ x) :
    tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u) =
      -(Real.cos θ₁ ^ 2) • u := by
  have hmem : tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u) ∈ D₁ x :=
    hq.tanAlmostComplex_mem_D₁ hφ hJ (hq.tanAlmostComplex_mem_D₁ hφ hJ hu)
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := hq.decomp.starProjection_add_starProjection_add_starProjection x w
  have hP0 : inner ℝ (tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u))
      ((D x).starProjection w) = 0 := by
    rw [real_inner_comm]
    exact hq.decomp.inner_D_D₁ (Submodule.starProjection_apply_mem _ _) hmem
  have hR0 : inner ℝ (tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u))
      ((D₂ x).starProjection w) = 0 :=
    hq.decomp.inner_D₁_D₂ hmem (Submodule.starProjection_apply_mem _ _)
  have hP0' : inner ℝ u ((D x).starProjection w) = 0 := by
    rw [real_inner_comm]
    exact hq.decomp.inner_D_D₁ (Submodule.starProjection_apply_mem _ _) hu
  have hR0' : inner ℝ u ((D₂ x).starProjection w) = 0 :=
    hq.decomp.inner_D₁_D₂ hu (Submodule.starProjection_apply_mem _ _)
  have hQ : inner ℝ (tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u))
      ((D₁ x).starProjection w) =
      -(Real.cos θ₁ ^ 2) * inner ℝ u ((D₁ x).starProjection w) := by
    rw [inner_tanAlmostComplex_left φ hJ,
      hq.inner_tanAlmostComplex_of_mem_D₁ hφ hJ hu (Submodule.starProjection_apply_mem _ _),
      neg_mul]
  have hL : inner ℝ (tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u)) w =
      -(Real.cos θ₁ ^ 2) * inner ℝ u ((D₁ x).starProjection w) := by
    conv_lhs => rw [← hw]
    simp only [inner_add_right, hP0, hR0, hQ, zero_add, add_zero]
  have hR : inner ℝ (-(Real.cos θ₁ ^ 2) • u) w =
      -(Real.cos θ₁ ^ 2) * inner ℝ u ((D₁ x).starProjection w) := by
    conv_lhs => rw [← hw]
    simp only [inner_add_right, real_inner_smul_left, hP0', hR0', mul_zero, zero_add, add_zero]
  exact hL.trans hR.symm

/-- **Lemma 3.3 (iii)**: `⟪ω_x u, ω_x v⟫ = sin² θ₁ * ⟪u, v⟫` for `u, v ∈ D₁ x`. -/
theorem inner_norAlmostComplex_of_mem_D₁ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {u v : TangentSpace I x}
    (hu : u ∈ D₁ x) (hv : v ∈ D₁ x) :
    inner ℝ (norAlmostComplex I I' φ J x u) (norAlmostComplex I I' φ J x v) =
      Real.sin θ₁ ^ 2 * inner ℝ u v :=
  inner_nor_of_inner_tan hφ hJ x θ₁ u v (hq.inner_tanAlmostComplex_of_mem_D₁ hφ hJ hu hv)

/-- **Lemma 3.4 (ii)**: `⟪φ_x u, φ_x v⟫ = cos² θ₂ * ⟪u, v⟫` for `u, v ∈ D₂ x`. -/
theorem inner_tanAlmostComplex_of_mem_D₂ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {u v : TangentSpace I x}
    (hu : u ∈ D₂ x) (hv : v ∈ D₂ x) :
    inner ℝ (tanAlmostComplex I I' φ J x u) (tanAlmostComplex I I' φ J x v) =
      Real.cos θ₂ ^ 2 * inner ℝ u v := by
  refine polarize_tan_inner (D₂ x) (Real.cos θ₂ ^ 2) (fun z hz ↦ ?_) hu hv
    (real_inner_comm _ _)
  have hproj : (D₂ x).starProjection (tanAlmostComplex I I' φ J x z) =
      tanAlmostComplex I I' φ J x z :=
    Submodule.starProjection_eq_self_iff.mpr (hq.tanAlmostComplex_mem_D₂ hφ hJ hz)
  have hsl := (isSlantDistribution_iff.mp hq.slant_D₂).2 x z hz
  rw [hproj] at hsl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hsl, mul_pow]

/-- **Lemma 3.4 (i)**: `φ_x² u = -(cos² θ₂) • u` for `u ∈ D₂ x`. -/
theorem tanAlmostComplex_sq_of_mem_D₂ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {u : TangentSpace I x} (hu : u ∈ D₂ x) :
    tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u) =
      -(Real.cos θ₂ ^ 2) • u := by
  have hmem : tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u) ∈ D₂ x :=
    hq.tanAlmostComplex_mem_D₂ hφ hJ (hq.tanAlmostComplex_mem_D₂ hφ hJ hu)
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := hq.decomp.starProjection_add_starProjection_add_starProjection x w
  have hP0 : inner ℝ (tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u))
      ((D x).starProjection w) = 0 := by
    rw [real_inner_comm]
    exact hq.decomp.inner_D_D₂ (Submodule.starProjection_apply_mem _ _) hmem
  have hQ0 : inner ℝ (tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u))
      ((D₁ x).starProjection w) = 0 := by
    rw [real_inner_comm]
    exact hq.decomp.inner_D₁_D₂ (Submodule.starProjection_apply_mem _ _) hmem
  have hP0' : inner ℝ u ((D x).starProjection w) = 0 := by
    rw [real_inner_comm]
    exact hq.decomp.inner_D_D₂ (Submodule.starProjection_apply_mem _ _) hu
  have hQ0' : inner ℝ u ((D₁ x).starProjection w) = 0 := by
    rw [real_inner_comm]
    exact hq.decomp.inner_D₁_D₂ (Submodule.starProjection_apply_mem _ _) hu
  have hR : inner ℝ (tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u))
      ((D₂ x).starProjection w) =
      -(Real.cos θ₂ ^ 2) * inner ℝ u ((D₂ x).starProjection w) := by
    rw [inner_tanAlmostComplex_left φ hJ,
      hq.inner_tanAlmostComplex_of_mem_D₂ hφ hJ hu (Submodule.starProjection_apply_mem _ _),
      neg_mul]
  have hL : inner ℝ (tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u)) w =
      -(Real.cos θ₂ ^ 2) * inner ℝ u ((D₂ x).starProjection w) := by
    conv_lhs => rw [← hw]
    simp only [inner_add_right, hP0, hQ0, hR, zero_add, add_zero]
  have hR' : inner ℝ (-(Real.cos θ₂ ^ 2) • u) w =
      -(Real.cos θ₂ ^ 2) * inner ℝ u ((D₂ x).starProjection w) := by
    conv_lhs => rw [← hw]
    simp only [inner_add_right, real_inner_smul_left, hP0', hQ0', mul_zero, add_zero, zero_add]
  exact hL.trans hR'.symm

/-- **Lemma 3.4 (iii)**: `⟪ω_x u, ω_x v⟫ = sin² θ₂ * ⟪u, v⟫` for `u, v ∈ D₂ x`. -/
theorem inner_norAlmostComplex_of_mem_D₂ {r : ℕ∞ω} (hφ : IsIsometricImmersion I I' r φ)
    (hJ : J.IsRiemannianHermitian) {x : M} {u v : TangentSpace I x}
    (hu : u ∈ D₂ x) (hv : v ∈ D₂ x) :
    inner ℝ (norAlmostComplex I I' φ J x u) (norAlmostComplex I I' φ J x v) =
      Real.sin θ₂ ^ 2 * inner ℝ u v :=
  inner_nor_of_inner_tan hφ hJ x θ₂ u v (hq.inner_tanAlmostComplex_of_mem_D₂ hφ hJ hu hv)

end IsQuasiBiSlant

end QuasiBiSlantDefs

end Papers.arxiv_2309_07603

end
