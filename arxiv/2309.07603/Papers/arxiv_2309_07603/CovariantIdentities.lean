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

public import Papers.arxiv_2309_07603.QuasiBiSlant

/-!
# Covariant Identities on Quasi Bi-Slant Submanifolds of Kähler Manifolds

Formalization of Section 4 (Propositions 4.1 and 4.2) of *Warped product Quasi Bi-slant
Submanifolds of Kaehler Manifolds* (`arXiv:2309.07603`, staged 2023-09-14):

1. Repaired Proposition 4.1 (`inner_leviCivita_tanAlmostComplex_eq`): exact covariant expansion of
   `⟪∇_X Y, φ Z⟫` for `Y, Z ∈ Γ(D₁ ⊕ D₂)` on a quasi bi-slant submanifold of a Kähler manifold,
   including the directional derivative term `-X(⟪ω(φ QY), ω Z⟫ + ⟪ω(φ RY), ω Z⟫)` omitted in
   Equation (4.2).
2. Repaired Proposition 4.2 (`inner_mlieBracket_tanAlmostComplex_eq`): exact Lie-bracket inner
   product `⟪[Y, Z], φ X⟫` for `X ∈ Γ(D)` and `Y, Z ∈ Γ(D₁ ⊕ D₂)`, restoring the
   `(cos² θ₁) ⟪∇_Y QZ - ∇_Z QY, φ X⟫ + (cos² θ₂) ⟪∇_Y RZ - ∇_Z RY, φ X⟫` bracket terms omitted
   when subtracting (4.4) from (4.5), and specializing to `Y, Z ∈ Γ(D₁)` and `Y, Z ∈ Γ(D₂)`.

## Main declarations

* `Papers.arxiv_2309_07603.IsQuasiBiSlant.inner_leviCivita_tanAlmostComplex_eq`:
  repaired Proposition 4.1.
* `Papers.arxiv_2309_07603.IsQuasiBiSlant.inner_mlieBracket_tanAlmostComplex_eq`,
  `Papers.arxiv_2309_07603.IsQuasiBiSlant.sin_sq_mul_inner_mlieBracket_of_mem_D₁`,
  `Papers.arxiv_2309_07603.IsQuasiBiSlant.sin_sq_mul_inner_mlieBracket_of_mem_D₂`:
  repaired Proposition 4.2 and its `D₁` and `D₂` specializations.

## Source correspondence

* `quasi_bislant.tex`, Section 4 (Proposition 4.1 `\label{4.2}`,
  Proposition 4.2 `\label{4.3}`–`\label{4.5}`).

## Formalization Notes

* **Proposition 4.1**: differentiating `⟪ω(φ QY), ω Z⟫ = 0` in the proof
  implicitly assumes `⟪ω(φ QY), ω Z⟫ = (sin² θ₁) ⟪φ QY, QZ⟫` vanishes identically, omitting
  `-X(⟪ω(φ QY), ω Z⟫ + ⟪ω(φ RY), ω Z⟫)` from Equation (4.2).
* **Proposition 4.2**: Equation (4.3) states `X ∈ Γ(D₁)` in place of `X ∈ Γ(D)`
  (used in the proof at `\label{4.4}`) and drops `(cos² θ₁) ⟪[QY, QZ], φ X⟫ + (cos² θ₂)
  ⟪[RY, RZ], φ X⟫` when subtracting (4.4) from (4.5).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
open PaperLib.Geometry.Riemannian TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2309_07603

section CovariantIdentities

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ F (fun y : N ↦ TangentSpace I' y)]

/-- Single-distribution covariant identity: for a smooth vector field `W` satisfying
`φ_y²(W y) = -(cos² θ) • W y` near `x`, expands `⟪∇_u W, φ_x(Z x)⟫` in terms of `A` and `∇^⊥`. -/
private lemma inner_leviCivita_tanAlmostComplex_of_sq
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' ∞ φ)
    {J : TauCeti.SmoothAlmostComplexStructure I' N} (hK : J.IsKahlerStructure)
    {x : M} (u : TangentSpace I x) {θ : ℝ}
    {W Z : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z))
    (hsq : ∀ y : M,
      tanAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (W y)) =
        -(Real.cos θ ^ 2) • W y) :
    inner ℝ (leviCivitaConnection I M W x u) (tanAlmostComplex I I' φ J x (Z x)) =
      Real.cos θ ^ 2 *
          inner ℝ (leviCivitaConnection I M W x u) (tanAlmostComplex I I' φ J x (Z x)) +
        inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (W x)))
            (tanAlmostComplex I I' φ J x (Z x))) u -
        Real.sin θ ^ 2 *
          inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Z x)) u) (W x) +
        inner ℝ
          (normalCovDeriv I I' φ (fun y ↦ norAlmostComplex I I' φ J y (Z y)) x u)
          (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (W x))) +
        inner ℝ
          (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (W x)) (Z x)) u -
        mvfderiv I
          (fun y ↦
            inner ℝ
              (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (W y)))
              (norAlmostComplex I I' φ J y (Z y))) x u := by
  have hJ := hK.isRiemannianHermitian
  have hφ2 : IsIsometricImmersion I I' 2 φ := hφ.of_le (by simp)
  have hφC2 : ContMDiffAt I I' 2 φ x := (hφ.contMDiff.of_le (by simp)).contMDiffAt
  have hW_md : ∀ y, MDiffAt (T% W) y := fun y ↦ (hW y).mdifferentiableAt (by simp)
  have hZ_md : ∀ y, MDiffAt (T% Z) y := fun y ↦ (hZ y).mdifferentiableAt (by simp)
  let dφW : Π y : M, TangentSpace I' (φ y) := fun y ↦ mfderiv I I' φ y (W y)
  have hdφW : ∀ y, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) z (dφW z))
      y := fun y ↦ mdifferentiableAt_mfderiv_apply (φ := φ) (hW_md y)
  let φW : Π y : M, TangentSpace I y := fun y ↦ tanAlmostComplex I I' φ J y (W y)
  have hφW_cmd : CMDiff ∞ (T% φW) := fun y ↦ contMDiffAt_tanAlmostComplex_apply J (hW y)
  have hφW_md : ∀ y, MDiffAt (T% φW) y := fun y ↦ (hφW_cmd y).mdifferentiableAt (by simp)
  let dφ_φW : Π y : M, TangentSpace I' (φ y) := fun y ↦ mfderiv I I' φ y (φW y)
  have hdφ_φW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) z (dφ_φW z))
      x := mdifferentiableAt_mfderiv_apply (φ := φ) (hφW_md x)
  let ωW : Π y : M, TangentSpace I' (φ y) := fun y ↦ norAlmostComplex I I' φ J y (W y)
  have hωW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) z (ωW z))
      x :=
    (contMDiffAt_norAlmostComplex_apply (φ := φ) hφ J (hW x)).mdifferentiableAt (by simp)
  let ωZ : Π y : M, TangentSpace I' (φ y) := fun y ↦ norAlmostComplex I I' φ J y (Z y)
  have hωZ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) z (ωZ z))
      x :=
    (contMDiffAt_norAlmostComplex_apply (φ := φ) hφ J (hZ x)).mdifferentiableAt (by simp)
  let ωφW : Π y : M, TangentSpace I' (φ y) := fun y ↦ norAlmostComplex I I' φ J y (φW y)
  have hωφW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) z (ωφW z))
      x :=
    (contMDiffAt_norAlmostComplex_apply (φ := φ) hφ J (hφW_cmd x)).mdifferentiableAt (by simp)
  -- Step 1: Rewrite ⟪∇_u W, φ_x(Z x)⟫ using dφ(φ_x Z) = J(dφ Z) - ω Z
  have hstep1 :
      inner ℝ (leviCivitaConnection I M W x u) (tanAlmostComplex I I' φ J x (Z x)) =
        -inner ℝ (pullbackCovDeriv I I' φ (fun y ↦ J (φ y) (dφW y)) x u)
            (mfderiv I I' φ x (Z x)) -
          inner ℝ (immersionShapeOperator I I' φ x (ωZ x) u) (W x) := by
    rw [← inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita hφ2 (hW_md x) u]
    have hJZ := mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x (Z x)
    have htanZ : mfderiv I I' φ x (tanAlmostComplex I I' φ J x (Z x)) =
        J (φ x) (mfderiv I I' φ x (Z x)) - ωZ x := eq_sub_of_add_eq hJZ
    rw [htanZ, inner_sub_right, hJ.inner_apply_right,
      ← pullbackCovDeriv_apply_J hK (hdφW x) u,
      inner_pullbackCovDeriv_mfderiv_normal_eq_sff hφ2 (hW_md x) u
        (norAlmostComplex_mem_orthogonal φ J x (Z x)),
      ← inner_immersionShapeOperator_apply hφC2]
  -- Step 2: Split J(dφ W) = dφ(φW) + ωW
  have hJ_dφW_eq : (fun y : M ↦ J (φ y) (dφW y)) = dφ_φW + ωW := funext fun y ↦
    (mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J y (W y)).symm
  have hstep2 :
      -inner ℝ (pullbackCovDeriv I I' φ (fun y ↦ J (φ y) (dφW y)) x u) (mfderiv I I' φ x (Z x)) =
        -inner ℝ (pullbackCovDeriv I I' φ dφ_φW x u) (mfderiv I I' φ x (Z x)) +
          inner ℝ (immersionShapeOperator I I' φ x (ωW x) (Z x)) u := by
    rw [hJ_dφW_eq, pullbackCovDeriv_add_sec hdφ_φW hωW u, inner_add_left,
      inner_pullbackCovDeriv_mfderiv_normal_eq hφ hωW
        (Filter.Eventually.of_forall fun y ↦ norAlmostComplex_mem_orthogonal φ J y (W y)) u (Z x),
      inner_immersionShapeOperator_comm hφC2, real_inner_comm u]
    simp only [neg_add, neg_neg]
  -- Step 3: Apply J-invariance of metric and Kähler commutation to ⟪∇̄_u(dφ φW), dφ Z⟫
  have hJ_dφ_φW_eq :
      (fun y : M ↦ J (φ y) (dφ_φW y)) = (fun y ↦ -(Real.cos θ ^ 2) • dφW y) + ωφW := by
    ext y
    have h1 := (mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J y (φW y)).symm
    change J (φ y) (dφ_φW y) = mfderiv I I' φ y (tanAlmostComplex I I' φ J y (φW y)) + ωφW y at h1
    rw [h1, show tanAlmostComplex I I' φ J y (φW y) = -(Real.cos θ ^ 2) • W y from hsq y,
      map_smul]
    rfl
  have hstep3 :
      -inner ℝ (pullbackCovDeriv I I' φ dφ_φW x u) (mfderiv I I' φ x (Z x)) =
        Real.cos θ ^ 2 *
            inner ℝ (leviCivitaConnection I M W x u) (tanAlmostComplex I I' φ J x (Z x)) +
          Real.cos θ ^ 2 *
            inner ℝ (immersionShapeOperator I I' φ x (ωZ x) u) (W x) +
          inner ℝ
            (immersionShapeOperator I I' φ x (ωφW x) (tanAlmostComplex I I' φ J x (Z x))) u +
          inner ℝ (normalCovDeriv I I' φ ωZ x u) (ωφW x) -
          mvfderiv I (fun y ↦ inner ℝ (ωφW y) (ωZ y)) x u := by
    have h0 : inner ℝ (pullbackCovDeriv I I' φ dφ_φW x u) (mfderiv I I' φ x (Z x)) =
        inner ℝ (pullbackCovDeriv I I' φ (fun y ↦ J (φ y) (dφ_φW y)) x u)
          (J (φ x) (mfderiv I I' φ x (Z x))) := by
      rw [pullbackCovDeriv_apply_J hK hdφ_φW u, hJ.inner_apply]
    have hsm_md : MDiffAt (T% (fun y : M ↦ -(Real.cos θ ^ 2) • W y)) x :=
      ((contMDiffAt_const (c := -(Real.cos θ ^ 2))).smul_section (hW x)).mdifferentiableAt
        (by simp)
    have hsm_pb : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
          (-(Real.cos θ ^ 2) • dφW y)) x := by
      have h1 := mdifferentiableAt_mfderiv_apply (φ := φ) hsm_md
      simpa only [dφW, map_smul] using h1
    rw [h0, hJ_dφ_φW_eq,
      pullbackCovDeriv_add_sec hsm_pb hωφW u,
      pullbackCovDeriv_const_smul_sec (-(Real.cos θ ^ 2)) (hdφW x) u,
      ← mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x (Z x)]
    have hp1 : inner ℝ (pullbackCovDeriv I I' φ dφW x u)
        (mfderiv I I' φ x (tanAlmostComplex I I' φ J x (Z x))) =
        inner ℝ (leviCivitaConnection I M W x u) (tanAlmostComplex I I' φ J x (Z x)) :=
      inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita hφ2 (hW_md x) u _
    have hp2 : inner ℝ (pullbackCovDeriv I I' φ dφW x u) (ωZ x) =
        inner ℝ (immersionShapeOperator I I' φ x (ωZ x) u) (W x) := by
      rw [inner_pullbackCovDeriv_mfderiv_normal_eq_sff hφ2 (hW_md x) u
        (norAlmostComplex_mem_orthogonal φ J x (Z x)),
        ← inner_immersionShapeOperator_apply hφC2]
    have hp3 : inner ℝ (pullbackCovDeriv I I' φ ωφW x u)
        (mfderiv I I' φ x (tanAlmostComplex I I' φ J x (Z x))) =
        -inner ℝ (immersionShapeOperator I I' φ x (ωφW x)
          (tanAlmostComplex I I' φ J x (Z x))) u := by
      rw [inner_pullbackCovDeriv_mfderiv_normal_eq hφ hωφW
        (Filter.Eventually.of_forall fun y ↦ norAlmostComplex_mem_orthogonal φ J y (φW y)) u _,
        inner_immersionShapeOperator_comm hφC2, real_inner_comm u]
    have hp4 : inner ℝ (pullbackCovDeriv I I' φ ωφW x u) (ωZ x) =
        mvfderiv I (fun y ↦ inner ℝ (ωφW y) (ωZ y)) x u -
          inner ℝ (normalCovDeriv I I' φ ωZ x u) (ωφW x) := by
      have hm := mvfderiv_inner_normal_eq hφ hωφW hωZ
        (Filter.Eventually.of_forall fun y ↦ norAlmostComplex_mem_orthogonal φ J y (φW y))
        (Filter.Eventually.of_forall fun y ↦ norAlmostComplex_mem_orthogonal φ J y (Z y)) u
      rw [inner_pullbackCovDeriv_normal_eq_normalCovDeriv hφ hωφW
        (Filter.Eventually.of_forall fun y ↦ norAlmostComplex_mem_orthogonal φ J y (φW y)) u
        (norAlmostComplex_mem_orthogonal φ J x (Z x)),
        real_inner_comm (ωφW x) (normalCovDeriv I I' φ ωZ x u)]
      linarith
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left]
    change -( -(Real.cos θ ^ 2) * inner ℝ (pullbackCovDeriv I I' φ dφW x u)
          (mfderiv I I' φ x (tanAlmostComplex I I' φ J x (Z x))) +
        -(Real.cos θ ^ 2) * inner ℝ (pullbackCovDeriv I I' φ dφW x u) (ωZ x) +
        (inner ℝ (pullbackCovDeriv I I' φ ωφW x u)
          (mfderiv I I' φ x (tanAlmostComplex I I' φ J x (Z x))) +
        inner ℝ (pullbackCovDeriv I I' φ ωφW x u) (ωZ x))) = _
    rw [hp1, hp2, hp3, hp4]
    ring
  conv_lhs => rw [hstep1, hstep2, hstep3]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hsin : Real.cos θ ^ 2 - 1 = -Real.sin θ ^ 2 := by linarith
  have halg :
      Real.cos θ ^ 2 *
            inner ℝ (leviCivitaConnection I M W x u) (tanAlmostComplex I I' φ J x (Z x)) +
          Real.cos θ ^ 2 * inner ℝ (immersionShapeOperator I I' φ x (ωZ x) u) (W x) +
          inner ℝ
            (immersionShapeOperator I I' φ x (ωφW x) (tanAlmostComplex I I' φ J x (Z x))) u +
          inner ℝ (normalCovDeriv I I' φ ωZ x u) (ωφW x) -
          mvfderiv I (fun y ↦ inner ℝ (ωφW y) (ωZ y)) x u +
          inner ℝ (immersionShapeOperator I I' φ x (ωW x) (Z x)) u -
          inner ℝ (immersionShapeOperator I I' φ x (ωZ x) u) (W x) =
        Real.cos θ ^ 2 *
            inner ℝ (leviCivitaConnection I M W x u) (tanAlmostComplex I I' φ J x (Z x)) +
          inner ℝ
            (immersionShapeOperator I I' φ x (ωφW x) (tanAlmostComplex I I' φ J x (Z x))) u +
          (Real.cos θ ^ 2 - 1) * inner ℝ (immersionShapeOperator I I' φ x (ωZ x) u) (W x) +
          inner ℝ (normalCovDeriv I I' φ ωZ x u) (ωφW x) +
          inner ℝ (immersionShapeOperator I I' φ x (ωW x) (Z x)) u -
          mvfderiv I (fun y ↦ inner ℝ (ωφW y) (ωZ y)) x u := by ring
  rw [halg, hsin]
  dsimp only [ωZ, ωW, ωφW, φW]
  ring

namespace IsQuasiBiSlant

variable {φ : C^∞⟮I, M; I', N⟯} {J : TauCeti.SmoothAlmostComplexStructure I' N}
  {D D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)} {θ₁ θ₂ : ℝ}
  (hq : IsQuasiBiSlant I I' φ J D D₁ D₂ θ₁ θ₂)
include hq

/-- **Repaired Proposition 4.1**: for a quasi bi-slant isometric immersion
`φ : M → N` into a Kähler manifold, any vector `u ∈ T_x M`, and smooth vector fields `Y, Z` in
`D₁ ⊕ D₂` whose `D₁`- and `D₂`-components `QY, RY` are smooth, expands `⟪∇_u Y, φ_x(Z x)⟫`
explicitly, including the directional derivative term `-u(⟪ω(φ QY), ω Z⟫ + ⟪ω(φ RY), ω Z⟫)`. -/
theorem inner_leviCivita_tanAlmostComplex_eq
    (hφ : IsIsometricImmersion I I' ∞ φ) (hK : J.IsKahlerStructure)
    {x : M} (u : TangentSpace I x)
    {Y Z : Π y : M, TangentSpace I y}
    (hY_mem : ∀ y : M, Y y ∈ D₁ y ⊔ D₂ y)
    (hZ : CMDiff ∞ (T% Z))
    (hQY : CMDiff ∞ (T% (fun y : M ↦ (D₁ y).starProjection (Y y))))
    (hRY : CMDiff ∞ (T% (fun y : M ↦ (D₂ y).starProjection (Y y)))) :
    let QY : Π y : M, TangentSpace I y := fun y ↦ (D₁ y).starProjection (Y y)
    let RY : Π y : M, TangentSpace I y := fun y ↦ (D₂ y).starProjection (Y y)
    inner ℝ (leviCivitaConnection I M Y x u) (tanAlmostComplex I I' φ J x (Z x)) =
      Real.cos θ₁ ^ 2 *
          inner ℝ (leviCivitaConnection I M QY x u) (tanAlmostComplex I I' φ J x (Z x)) +
        inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (QY x)))
            (tanAlmostComplex I I' φ J x (Z x))) u -
        Real.sin θ₁ ^ 2 *
          inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Z x)) u) (QY x) +
        Real.cos θ₂ ^ 2 *
          inner ℝ (leviCivitaConnection I M RY x u) (tanAlmostComplex I I' φ J x (Z x)) +
        inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (RY x)))
            (tanAlmostComplex I I' φ J x (Z x))) u -
        Real.sin θ₂ ^ 2 *
          inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Z x)) u) (RY x) +
        inner ℝ
          (normalCovDeriv I I' φ (fun y ↦ norAlmostComplex I I' φ J y (Z y)) x u)
          (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (QY x))) +
        inner ℝ
          (normalCovDeriv I I' φ (fun y ↦ norAlmostComplex I I' φ J y (Z y)) x u)
          (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (RY x))) +
        inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (QY x)) (Z x)) u +
        inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (RY x)) (Z x)) u -
        mvfderiv I
          (fun y ↦
            inner ℝ
              (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (QY y)))
              (norAlmostComplex I I' φ J y (Z y)) +
            inner ℝ
              (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (RY y)))
              (norAlmostComplex I I' φ J y (Z y))) x u := by
  dsimp only
  let QY : Π y : M, TangentSpace I y := fun y ↦ (D₁ y).starProjection (Y y)
  let RY : Π y : M, TangentSpace I y := fun y ↦ (D₂ y).starProjection (Y y)
  have hY_eq : Y = QY + RY := by
    ext y
    have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection y (Y y)
    have hP0 : (D y).starProjection (Y y) = 0 :=
      hq.decomp.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right (hY_mem y)
    rw [hP0, zero_add] at hdec
    exact hdec.symm
  have hQY_md : MDiffAt (T% QY) x := (hQY x).mdifferentiableAt (by simp)
  have hRY_md : MDiffAt (T% RY) x := (hRY x).mdifferentiableAt (by simp)
  have h1 := inner_leviCivita_tanAlmostComplex_of_sq hφ hK u hQY hZ fun y ↦
    hq.tanAlmostComplex_sq_of_mem_D₁ hφ hK.isRiemannianHermitian
      (Submodule.starProjection_apply_mem (D₁ y) (Y y))
  have h2 := inner_leviCivita_tanAlmostComplex_of_sq hφ hK u hRY hZ fun y ↦
    hq.tanAlmostComplex_sq_of_mem_D₂ hφ hK.isRiemannianHermitian
      (Submodule.starProjection_apply_mem (D₂ y) (Y y))
  have hf1 : MDiffAt
      (fun y ↦
        inner ℝ
          (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (QY y)))
          (norAlmostComplex I I' φ J y (Z y))) x := by
    have hs1 := (contMDiffAt_norAlmostComplex_apply (φ := φ) hφ J
      (contMDiffAt_tanAlmostComplex_apply (φ := φ) J (hQY x))).mdifferentiableAt (by simp)
    have hs2 :=
      (contMDiffAt_norAlmostComplex_apply (φ := φ) hφ J (hZ x)).mdifferentiableAt (by simp)
    have : IsContMDiffRiemannianBundle I 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact MDifferentiableAt.inner_bundle
      (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) hs1 hs2
  have hf2 : MDiffAt
      (fun y ↦
        inner ℝ
          (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (RY y)))
          (norAlmostComplex I I' φ J y (Z y))) x := by
    have hs1 := (contMDiffAt_norAlmostComplex_apply (φ := φ) hφ J
      (contMDiffAt_tanAlmostComplex_apply (φ := φ) J (hRY x))).mdifferentiableAt (by simp)
    have hs2 :=
      (contMDiffAt_norAlmostComplex_apply (φ := φ) hφ J (hZ x)).mdifferentiableAt (by simp)
    have : IsContMDiffRiemannianBundle I 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact MDifferentiableAt.inner_bundle
      (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) hs1 hs2
  have hadd_deriv :
      mvfderiv I
        (fun y ↦
          inner ℝ
            (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (QY y)))
            (norAlmostComplex I I' φ J y (Z y)) +
          inner ℝ
            (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (RY y)))
            (norAlmostComplex I I' φ J y (Z y))) x u =
        mvfderiv I
          (fun y ↦
            inner ℝ
              (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (QY y)))
              (norAlmostComplex I I' φ J y (Z y))) x u +
        mvfderiv I
          (fun y ↦
            inner ℝ
              (norAlmostComplex I I' φ J y (tanAlmostComplex I I' φ J y (RY y)))
              (norAlmostComplex I I' φ J y (Z y))) x u := by
    have := mvfderiv_add hf1 hf2 (x := x)
    exact congrArg (fun L ↦ L u) this
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC_add :
      leviCivitaConnection I M (QY + RY) x u =
        leviCivitaConnection I M QY x u + leviCivitaConnection I M RY x u :=
    congrArg (fun L ↦ L u)
      ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hQY_md hRY_md)
  dsimp only [QY, RY] at hadd_deriv
  rw [hadd_deriv]
  conv_lhs => rw [hY_eq, hLC_add, inner_add_left, h1, h2]
  ring

/-- **Repaired Proposition 4.2**: for `X ∈ Γ(D)` and `Y, Z ∈ Γ(D₁ ⊕ D₂)`,
expresses `⟪[Y, Z]_x, φ_x(X x)⟫` in terms of the shape operator and the `D₁`/`D₂` Lie-bracket
projections `(cos² θ₁) ⟪∇_Y QZ - ∇_Z QY, φ X⟫ + (cos² θ₂) ⟪∇_Y RZ - ∇_Z RY, φ X⟫`. -/
theorem inner_mlieBracket_tanAlmostComplex_eq
    (hφ : IsIsometricImmersion I I' ∞ φ) (hK : J.IsKahlerStructure)
    (x : M) {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hX_mem : ∀ y : M, X y ∈ D y)
    (hY_mem : ∀ y : M, Y y ∈ D₁ y ⊔ D₂ y)
    (hZ_mem : ∀ y : M, Z y ∈ D₁ y ⊔ D₂ y)
    (hQY : CMDiff ∞ (T% (fun y : M ↦ (D₁ y).starProjection (Y y))))
    (hRY : CMDiff ∞ (T% (fun y : M ↦ (D₂ y).starProjection (Y y))))
    (hQZ : CMDiff ∞ (T% (fun y : M ↦ (D₁ y).starProjection (Z y))))
    (hRZ : CMDiff ∞ (T% (fun y : M ↦ (D₂ y).starProjection (Z y)))) :
    let QY : Π y : M, TangentSpace I y := fun y ↦ (D₁ y).starProjection (Y y)
    let RY : Π y : M, TangentSpace I y := fun y ↦ (D₂ y).starProjection (Y y)
    let QZ : Π y : M, TangentSpace I y := fun y ↦ (D₁ y).starProjection (Z y)
    let RZ : Π y : M, TangentSpace I y := fun y ↦ (D₂ y).starProjection (Z y)
    inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x)) =
      Real.cos θ₁ ^ 2 *
          inner ℝ (leviCivitaConnection I M QZ x (Y x) - leviCivitaConnection I M QY x (Z x))
            (tanAlmostComplex I I' φ J x (X x)) +
        Real.cos θ₂ ^ 2 *
          inner ℝ (leviCivitaConnection I M RZ x (Y x) - leviCivitaConnection I M RY x (Z x))
            (tanAlmostComplex I I' φ J x (X x)) +
        inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Z x)))
            (tanAlmostComplex I I' φ J x (X x))) (Y x) -
        inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Y x)))
            (tanAlmostComplex I I' φ J x (X x))) (Z x) +
        inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Z x)) (X x))
          (Y x) -
        inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Y x)) (X x))
          (Z x) := by
  dsimp only
  let QY : Π y : M, TangentSpace I y := fun y ↦ (D₁ y).starProjection (Y y)
  let RY : Π y : M, TangentSpace I y := fun y ↦ (D₂ y).starProjection (Y y)
  let QZ : Π y : M, TangentSpace I y := fun y ↦ (D₁ y).starProjection (Z y)
  let RZ : Π y : M, TangentSpace I y := fun y ↦ (D₂ y).starProjection (Z y)
  have hY_md : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZ_md : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hbr : VectorField.mlieBracket I Y Z x =
      leviCivitaConnection I M Z x (Y x) - leviCivitaConnection I M Y x (Z x) :=
    ((leviCivitaConnection I M).torsion_eq_zero_iff.mp hLC.torsion hY_md hZ_md).symm
  have hωX_all : ∀ y : M, norAlmostComplex I I' φ J y (X y) = 0 := fun y ↦
    (hq.tan_mem_D_and_nor_eq_zero hφ (hX_mem y)).2
  have hfn : (fun y : M ↦ norAlmostComplex I I' φ J y (X y)) =
      (0 : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y) := funext hωX_all
  have hnc0 :
      normalCovDeriv I I' φ (fun y : M ↦ norAlmostComplex I I' φ J y (X y)) x (Y x) = 0 := by
    rw [normalCovDeriv_def, pullbackCovDeriv_def]
    have h0 : ((leviCivitaConnection I' N).pullback I φ)
        (fun y : M ↦ (norAlmostComplex I I' φ J y (X y) :
          ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y)) x (Y x) = 0 := by
      rw [hfn]
      exact congrArg (fun L ↦ L (Y x))
        (((leviCivitaConnection I' N).pullback I φ).isCovariantDerivativeOnUniv.zero)
    exact (congrArg _ h0).trans (map_zero _)
  have hnc0' :
      normalCovDeriv I I' φ (fun y : M ↦ norAlmostComplex I I' φ J y (X y)) x (Z x) = 0 := by
    rw [normalCovDeriv_def, pullbackCovDeriv_def]
    have h0 : ((leviCivitaConnection I' N).pullback I φ)
        (fun y : M ↦ (norAlmostComplex I I' φ J y (X y) :
          ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y)) x (Z x) = 0 := by
      rw [hfn]
      exact congrArg (fun L ↦ L (Z x))
        (((leviCivitaConnection I' N).pullback I φ).isCovariantDerivativeOnUniv.zero)
    exact (congrArg _ h0).trans (map_zero _)
  have hYZ := hq.inner_leviCivita_tanAlmostComplex_eq hφ hK (Y x) hZ_mem hX hQZ hRZ
  have hZY := hq.inner_leviCivita_tanAlmostComplex_eq hφ hK (Z x) hY_mem hX hQY hRY
  dsimp only at hYZ hZY
  rw [hnc0] at hYZ
  rw [hnc0'] at hZY
  simp only [hωX_all, immersionShapeOperator_zero, LinearMap.zero_apply, inner_zero_left,
    inner_zero_right, add_zero, sub_zero, mul_zero, mvfderiv_const, zero_apply] at hYZ hZY
  have hQY_plus_RY : QY x + RY x = Y x := by
    have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection x (Y x)
    have hP0 : (D x).starProjection (Y x) = 0 :=
      hq.decomp.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right (hY_mem x)
    rw [hP0, zero_add] at hdec
    exact hdec
  have hQZ_plus_RZ : QZ x + RZ x = Z x := by
    have hdec := hq.decomp.starProjection_add_starProjection_add_starProjection x (Z x)
    have hP0 : (D x).starProjection (Z x) = 0 :=
      hq.decomp.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right (hZ_mem x)
    rw [hP0, zero_add] at hdec
    exact hdec
  have hω_Y : norAlmostComplex I I' φ J x (QY x) + norAlmostComplex I I' φ J x (RY x) =
      norAlmostComplex I I' φ J x (Y x) := by
    rw [← map_add, hQY_plus_RY]
  have hω_Z : norAlmostComplex I I' φ J x (QZ x) + norAlmostComplex I I' φ J x (RZ x) =
      norAlmostComplex I I' φ J x (Z x) := by
    rw [← map_add, hQZ_plus_RZ]
  have hωφ_Y :
      norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (QY x)) +
        norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (RY x)) =
      norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Y x)) := by
    rw [← map_add, ← map_add, hQY_plus_RY]
  have hωφ_Z :
      norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (QZ x)) +
        norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (RZ x)) =
      norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Z x)) := by
    rw [← map_add, ← map_add, hQZ_plus_RZ]
  have hAωφ_Z :
      immersionShapeOperator I I' φ x
          (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (QZ x))) +
        immersionShapeOperator I I' φ x
          (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (RZ x))) =
      immersionShapeOperator I I' φ x
        (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Z x))) := by
    rw [← immersionShapeOperator_add, hωφ_Z]
  have hAωφ_Y :
      immersionShapeOperator I I' φ x
          (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (QY x))) +
        immersionShapeOperator I I' φ x
          (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (RY x))) =
      immersionShapeOperator I I' φ x
        (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Y x))) := by
    rw [← immersionShapeOperator_add, hωφ_Y]
  have hAω_Z :
      immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (QZ x)) +
        immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (RZ x)) =
      immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Z x)) := by
    rw [← immersionShapeOperator_add, hω_Z]
  have hAω_Y :
      immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (QY x)) +
        immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (RY x)) =
      immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Y x)) := by
    rw [← immersionShapeOperator_add, hω_Y]
  dsimp only [QY, RY, QZ, RZ] at hAωφ_Z hAωφ_Y hAω_Z hAω_Y
  rw [hbr, inner_sub_left, hYZ, hZY, inner_sub_left, inner_sub_left,
    ← hAωφ_Z, ← hAωφ_Y, ← hAω_Z, ← hAω_Y]
  simp only [LinearMap.add_apply, inner_add_left]
  ring

/-- Corollary of repaired Proposition 4.2 for `Y, Z ∈ Γ(D₁)` and `X ∈ Γ(D)`:
`(sin² θ₁) ⟪[Y, Z], φ X⟫ = ⟪A_{ω φ Z} φ X, Y⟫ - ⟪A_{ω φ Y} φ X, Z⟫ + ⟪A_{ω Z} X, Y⟫ -
⟪A_{ω Y} X, Z⟫`. -/
theorem sin_sq_mul_inner_mlieBracket_of_mem_D₁
    (hφ : IsIsometricImmersion I I' ∞ φ) (hK : J.IsKahlerStructure)
    (x : M) {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hX_mem : ∀ y : M, X y ∈ D y)
    (hY_mem : ∀ y : M, Y y ∈ D₁ y)
    (hZ_mem : ∀ y : M, Z y ∈ D₁ y) :
    Real.sin θ₁ ^ 2 *
        inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x)) =
      inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Z x)))
            (tanAlmostComplex I I' φ J x (X x))) (Y x) -
        inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Y x)))
            (tanAlmostComplex I I' φ J x (X x))) (Z x) +
        inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Z x)) (X x))
          (Y x) -
        inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Y x)) (X x))
          (Z x) := by
  have hQY_eq : (fun y : M ↦ (D₁ y).starProjection (Y y)) = Y :=
    funext fun y ↦ Submodule.starProjection_eq_self_iff.mpr (hY_mem y)
  have hQZ_eq : (fun y : M ↦ (D₁ y).starProjection (Z y)) = Z :=
    funext fun y ↦ Submodule.starProjection_eq_self_iff.mpr (hZ_mem y)
  have hRY_eq : (fun y : M ↦ (D₂ y).starProjection (Y y)) = 0 :=
    funext fun y ↦ hq.decomp.starProjection_D₂_of_mem_D₁ (hY_mem y)
  have hRZ_eq : (fun y : M ↦ (D₂ y).starProjection (Z y)) = 0 :=
    funext fun y ↦ hq.decomp.starProjection_D₂_of_mem_D₁ (hZ_mem y)
  have hQY_cmd : CMDiff ∞ (T% (fun y : M ↦ (D₁ y).starProjection (Y y))) := by
    rw [show (T% (fun y : M ↦ (D₁ y).starProjection (Y y))) = T% Y from
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (congrFun hQY_eq y)]
    exact hY
  have hRY_cmd : CMDiff ∞ (T% (fun y : M ↦ (D₂ y).starProjection (Y y))) := by
    rw [show (T% (fun y : M ↦ (D₂ y).starProjection (Y y))) = Bundle.zeroSection E (TangentSpace I)
      from funext fun y ↦ congrArg (TotalSpace.mk' E y) (congrFun hRY_eq y)]
    exact Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  have hQZ_cmd : CMDiff ∞ (T% (fun y : M ↦ (D₁ y).starProjection (Z y))) := by
    rw [show (T% (fun y : M ↦ (D₁ y).starProjection (Z y))) = T% Z from
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (congrFun hQZ_eq y)]
    exact hZ
  have hRZ_cmd : CMDiff ∞ (T% (fun y : M ↦ (D₂ y).starProjection (Z y))) := by
    rw [show (T% (fun y : M ↦ (D₂ y).starProjection (Z y))) = Bundle.zeroSection E (TangentSpace I)
      from funext fun y ↦ congrArg (TotalSpace.mk' E y) (congrFun hRZ_eq y)]
    exact Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  have hmain := hq.inner_mlieBracket_tanAlmostComplex_eq hφ hK x hX hY hZ hX_mem
    (fun y ↦ Submodule.mem_sup_left (hY_mem y)) (fun y ↦ Submodule.mem_sup_left (hZ_mem y))
    hQY_cmd hRY_cmd hQZ_cmd hRZ_cmd
  dsimp only at hmain
  simp only [hQY_eq, hQZ_eq, hRY_eq, hRZ_eq] at hmain
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hbr : leviCivitaConnection I M Z x (Y x) - leviCivitaConnection I M Y x (Z x) =
      VectorField.mlieBracket I Y Z x :=
    (leviCivitaConnection I M).torsion_eq_zero_iff.mp hLC.torsion
      ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp))
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h0 : leviCivitaConnection I M (0 : Π y : M, TangentSpace I y) x (Y x) -
      leviCivitaConnection I M (0 : Π y : M, TangentSpace I y) x (Z x) = 0 := by
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero]
    simp
  rw [hbr, h0, inner_zero_left, mul_zero, add_zero] at hmain
  have hsc : Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₁
  calc
    Real.sin θ₁ ^ 2 *
        inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x))
      = (1 - Real.cos θ₁ ^ 2) *
          inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x)) := by
        rw [show Real.sin θ₁ ^ 2 = 1 - Real.cos θ₁ ^ 2 by linarith]
    _ = inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x)) -
          Real.cos θ₁ ^ 2 *
            inner ℝ (VectorField.mlieBracket I Y Z x)
              (tanAlmostComplex I I' φ J x (X x)) := by ring
    _ = _ := by nth_rw 1 [hmain]; ring

/-- Corollary of repaired Proposition 4.2 for `Y, Z ∈ Γ(D₂)` and `X ∈ Γ(D)`:
`(sin² θ₂) ⟪[Y, Z], φ X⟫ = ⟪A_{ω φ Z} φ X, Y⟫ - ⟪A_{ω φ Y} φ X, Z⟫ + ⟪A_{ω Z} X, Y⟫ -
⟪A_{ω Y} X, Z⟫`. -/
theorem sin_sq_mul_inner_mlieBracket_of_mem_D₂
    (hφ : IsIsometricImmersion I I' ∞ φ) (hK : J.IsKahlerStructure)
    (x : M) {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hX_mem : ∀ y : M, X y ∈ D y)
    (hY_mem : ∀ y : M, Y y ∈ D₂ y)
    (hZ_mem : ∀ y : M, Z y ∈ D₂ y) :
    Real.sin θ₂ ^ 2 *
        inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x)) =
      inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Z x)))
            (tanAlmostComplex I I' φ J x (X x))) (Y x) -
        inner ℝ
          (immersionShapeOperator I I' φ x
            (norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x (Y x)))
            (tanAlmostComplex I I' φ J x (X x))) (Z x) +
        inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Z x)) (X x))
          (Y x) -
        inner ℝ (immersionShapeOperator I I' φ x (norAlmostComplex I I' φ J x (Y x)) (X x))
          (Z x) := by
  have hQY_eq : (fun y : M ↦ (D₁ y).starProjection (Y y)) = 0 :=
    funext fun y ↦ hq.decomp.starProjection_D₁_of_mem_D₂ (hY_mem y)
  have hQZ_eq : (fun y : M ↦ (D₁ y).starProjection (Z y)) = 0 :=
    funext fun y ↦ hq.decomp.starProjection_D₁_of_mem_D₂ (hZ_mem y)
  have hRY_eq : (fun y : M ↦ (D₂ y).starProjection (Y y)) = Y :=
    funext fun y ↦ Submodule.starProjection_eq_self_iff.mpr (hY_mem y)
  have hRZ_eq : (fun y : M ↦ (D₂ y).starProjection (Z y)) = Z :=
    funext fun y ↦ Submodule.starProjection_eq_self_iff.mpr (hZ_mem y)
  have hQY_cmd : CMDiff ∞ (T% (fun y : M ↦ (D₁ y).starProjection (Y y))) := by
    rw [show (T% (fun y : M ↦ (D₁ y).starProjection (Y y))) = Bundle.zeroSection E (TangentSpace I)
      from funext fun y ↦ congrArg (TotalSpace.mk' E y) (congrFun hQY_eq y)]
    exact Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  have hRY_cmd : CMDiff ∞ (T% (fun y : M ↦ (D₂ y).starProjection (Y y))) := by
    rw [show (T% (fun y : M ↦ (D₂ y).starProjection (Y y))) = T% Y from
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (congrFun hRY_eq y)]
    exact hY
  have hQZ_cmd : CMDiff ∞ (T% (fun y : M ↦ (D₁ y).starProjection (Z y))) := by
    rw [show (T% (fun y : M ↦ (D₁ y).starProjection (Z y))) = Bundle.zeroSection E (TangentSpace I)
      from funext fun y ↦ congrArg (TotalSpace.mk' E y) (congrFun hQZ_eq y)]
    exact Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  have hRZ_cmd : CMDiff ∞ (T% (fun y : M ↦ (D₂ y).starProjection (Z y))) := by
    rw [show (T% (fun y : M ↦ (D₂ y).starProjection (Z y))) = T% Z from
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (congrFun hRZ_eq y)]
    exact hZ
  have hmain := hq.inner_mlieBracket_tanAlmostComplex_eq hφ hK x hX hY hZ hX_mem
    (fun y ↦ Submodule.mem_sup_right (hY_mem y)) (fun y ↦ Submodule.mem_sup_right (hZ_mem y))
    hQY_cmd hRY_cmd hQZ_cmd hRZ_cmd
  dsimp only at hmain
  simp only [hQY_eq, hQZ_eq, hRY_eq, hRZ_eq] at hmain
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hbr : leviCivitaConnection I M Z x (Y x) - leviCivitaConnection I M Y x (Z x) =
      VectorField.mlieBracket I Y Z x :=
    (leviCivitaConnection I M).torsion_eq_zero_iff.mp hLC.torsion
      ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp))
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h0 : leviCivitaConnection I M (0 : Π y : M, TangentSpace I y) x (Y x) -
      leviCivitaConnection I M (0 : Π y : M, TangentSpace I y) x (Z x) = 0 := by
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero]
    simp
  rw [hbr, h0, inner_zero_left, mul_zero, zero_add] at hmain
  have hsc : Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₂
  calc
    Real.sin θ₂ ^ 2 *
        inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x))
      = (1 - Real.cos θ₂ ^ 2) *
          inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x)) := by
        rw [show Real.sin θ₂ ^ 2 = 1 - Real.cos θ₂ ^ 2 by linarith]
    _ = inner ℝ (VectorField.mlieBracket I Y Z x) (tanAlmostComplex I I' φ J x (X x)) -
          Real.cos θ₂ ^ 2 *
            inner ℝ (VectorField.mlieBracket I Y Z x)
              (tanAlmostComplex I I' φ J x (X x)) := by ring
    _ = _ := by nth_rw 1 [hmain]; ring

end IsQuasiBiSlant

end CovariantIdentities

end Papers.arxiv_2309_07603

end
