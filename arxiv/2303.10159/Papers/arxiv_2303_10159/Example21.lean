module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehraj Ahmad Lone, Towseef Ali Wani,
   "Conformal Ricci solitons on generalized ($\kappa, \mu$)-space forms", arXiv:2303.10159,
   https://arxiv.org/abs/2303.10159, DOI: https://doi.org/10.1142/S0219887822502267. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# Example 2.1: Manifold, Orthonormal Frame, Metric, and Almost Contact Metric Structure

Formalization of Sections 1–4 of Example 2.1 (`solitons.tex:186–195`, citing
Koufogiorgos–Tsichlias 2000; see `Example21Connection.lean` for Lie brackets, Levi-Civita
covariant derivatives, and the adapted tensor `h`, and `Example21Curvature.lean` for curvature):

- **Manifold**: The 3-dimensional open submanifold
  `Example21M = {(x₁, x₂, x₃) ∈ ℝ³ | x₃ ≠ 0}` of `EuclideanSpace ℝ (Fin 3)`.
- **Orthonormal frame and dual coframe**: `e₁, e₂, e₃` (`solitons.tex:188`) and `θ₁, θ₂, θ₃`,
  inducing the smooth Riemannian metric `g(u, v) = θ₁(u)θ₁(v) + θ₂(u)θ₂(v) + θ₃(u)θ₃(v)`.
- **Almost contact metric structure**: `(φ, ξ, η, g)` with `ξ = e₁`, `η = θ₁`, `φ e₁ = 0`,
  `φ e₂ = e₃`, `φ e₃ = -e₂`.
-/

public section

open Bundle FiberBundle Manifold Metric TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2303_10159

/-! ### 1. The 3-Dimensional Open Manifold `M = {(x₁, x₂, x₃) ∈ ℝ³ | x₃ ≠ 0}` -/

section ManifoldSetup

/-- The model `𝓘(ℝ, EuclideanSpace ℝ (Fin 3))` for Example 2.1. -/
abbrev IExample21 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- The 3-dimensional open submanifold `M = {(x₁, x₂, x₃) ∈ ℝ³ | x₃ ≠ 0}` of
`EuclideanSpace ℝ (Fin 3)` (`solitons.tex:187`). -/
def Example21M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 3) | x 2 ≠ 0},
    isOpen_ne.preimage (EuclideanSpace.proj 2).continuous⟩

/-- First Cartesian coordinate `x₁` on `Example21M`. -/
def example21X1 (x : Example21M) : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 0
/-- Second Cartesian coordinate `x₂` on `Example21M`. -/
def example21X2 (x : Example21M) : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 1
/-- Third Cartesian coordinate `x₃` on `Example21M`. -/
def example21X3 (x : Example21M) : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 2
@[simp] theorem example21X1_apply (x : Example21M) :
    example21X1 x = x.1 0 := by dsimp [example21X1]
@[simp] theorem example21X2_apply (x : Example21M) :
    example21X2 x = x.1 1 := by dsimp [example21X2]
@[simp] theorem example21X3_apply (x : Example21M) :
    example21X3 x = x.1 2 := by dsimp [example21X3]

/-- Every point of `Example21M` satisfies `x₃ ≠ 0`. -/
theorem example21X3_ne_zero (x : Example21M) : example21X3 x ≠ 0 := x.2

/-- The canonical basepoint `(0, 0, 1) ∈ Example21M`. -/
def example21Basepoint : Example21M :=
  ⟨!₂[0, 0, 1], by change (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0; simp⟩

theorem example21X1_basepoint : example21X1 example21Basepoint = 0 := by
  simp [example21X1, example21Basepoint]
theorem example21X2_basepoint : example21X2 example21Basepoint = 0 := by
  simp [example21X2, example21Basepoint]
theorem example21X3_basepoint : example21X3 example21Basepoint = 1 := by
  simp [example21X3, example21Basepoint]
/-- A second point `(0, 0, 2) ∈ Example21M` used to witness non-constancy of `κ` and `μ`. -/
def example21AltPoint : Example21M :=
  ⟨!₂[0, 0, 2], by change (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0; simp⟩
/-- Third coordinate at `example21AltPoint` equals `2`. -/
theorem example21X3_altPoint : example21X3 example21AltPoint = 2 := by
  simp [example21X3, example21AltPoint]
/-- Smoothness (`C^∞`) of the third coordinate `x₃` on `Example21M`. -/
theorem contMDiff_example21X3 : ContMDiff IExample21 𝓘(ℝ) ∞ example21X3 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff).comp
    (contMDiff_subtype_val (I := IExample21) (U := Example21M) (n := ∞))

end ManifoldSetup

/-! ### 2. Orthonormal Frame `e₁, e₂, e₃` and Dual Coframe `θ₁, θ₂, θ₃` -/

section FrameAndCoframe

/-- Identification of `T_x M` with `ℝ³` for `x : Example21M`. -/
def example21TangentEquiv (x : Example21M) :
    TangentSpace IExample21 x ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (tangentSpaceOpenEquiv (I := IExample21) x).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)))

/-- Unfolding lemma for `example21TangentEquiv`. -/
theorem example21TangentEquiv_def (x : Example21M) :
    example21TangentEquiv x =
      (tangentSpaceOpenEquiv (I := IExample21) x).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))) := by
  dsimp [example21TangentEquiv]

private def ambE1Vec (_p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
private def ambE2Vec (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-2 * p 1 * p 2, 2 * p 0 / p 2 ^ 3, -1 / p 2 ^ 2]
private def ambE3Vec (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 1 / p 2, 0]

/-- Ambient extension of `e₁` on `ℝ³`. -/
def ambE1 (p : EuclideanSpace ℝ (Fin 3)) : TangentSpace IExample21 p :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (ambE1Vec p)
/-- Ambient extension of `e₂` on `ℝ³`. -/
def ambE2 (p : EuclideanSpace ℝ (Fin 3)) : TangentSpace IExample21 p :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (ambE2Vec p)
/-- Ambient extension of `e₃` on `ℝ³`. -/
def ambE3 (p : EuclideanSpace ℝ (Fin 3)) : TangentSpace IExample21 p :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (ambE3Vec p)

@[simp] theorem fromTangentSpace_ambE1 (p : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p (ambE1 p) = !₂[1, 0, 0] := by
  simp [ambE1, ambE1Vec]
@[simp] theorem fromTangentSpace_ambE2 (p : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p (ambE2 p) =
      !₂[-2 * p 1 * p 2, 2 * p 0 / p 2 ^ 3, -1 / p 2 ^ 2] := by
  simp [ambE2, ambE2Vec]
@[simp] theorem fromTangentSpace_ambE3 (p : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p (ambE3 p) = !₂[0, 1 / p 2, 0] := by
  simp [ambE3, ambE3Vec]

/-- First frame vector field `e₁ = ∂/∂x₁` (`solitons.tex:188`). -/
def example21E1 (x : Example21M) : TangentSpace IExample21 x :=
  (example21TangentEquiv x).symm (ambE1Vec x.1)
/-- Second frame vector field `e₂ = -2 x₂ x₃ ∂/∂x₁ + (2 x₁ / x₃³) ∂/∂x₂ - (1 / x₃²) ∂/∂x₃`
(`solitons.tex:188`). -/
def example21E2 (x : Example21M) : TangentSpace IExample21 x :=
  (example21TangentEquiv x).symm (ambE2Vec x.1)
/-- Third frame vector field `e₃ = (1 / x₃) ∂/∂x₂` (`solitons.tex:188`). -/
def example21E3 (x : Example21M) : TangentSpace IExample21 x :=
  (example21TangentEquiv x).symm (ambE3Vec x.1)

@[simp] theorem example21TangentEquiv_e1 (x : Example21M) :
    example21TangentEquiv x (example21E1 x) = !₂[1, 0, 0] := by
  simp [example21E1, ambE1Vec]
@[simp] theorem example21TangentEquiv_e2 (x : Example21M) :
    example21TangentEquiv x (example21E2 x) =
      !₂[-2 * example21X2 x * example21X3 x, 2 * example21X1 x / example21X3 x ^ 3,
        -1 / example21X3 x ^ 2] := by
  simp [example21E2, ambE2Vec, example21X1, example21X2, example21X3]
@[simp] theorem example21TangentEquiv_e3 (x : Example21M) :
    example21TangentEquiv x (example21E3 x) = !₂[0, 1 / example21X3 x, 0] := by
  simp [example21E3, ambE3Vec, example21X3]

/-- Directional derivative of `x₃` along `v : T_x M` expressed in coordinates. -/
theorem mvfderiv_example21X3_apply (x : Example21M) (v : TangentSpace IExample21 x) :
    mvfderiv IExample21 example21X3 x v = (example21TangentEquiv x v) 2 := by
  change mvfderiv IExample21
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ (Subtype.val : Example21M → _)) x v = _
  rw [mvfderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.mdifferentiableAt
      ((contMDiff_subtype_val (I := IExample21) (U := Example21M) (n := ∞) x).mdifferentiableAt
        (by simp)),
    ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    mfderiv_subtype_val, ContinuousLinearMap.comp_apply]
  rfl

private def ambTheta1 (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 - (2 * p 1 * p 2 ^ 3) • EuclideanSpace.proj 2
private def ambTheta2 (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (-(p 2 ^ 2)) • EuclideanSpace.proj 2
private def ambTheta3 (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (p 2) • EuclideanSpace.proj 1 + (2 * p 0) • EuclideanSpace.proj 2

/-- First dual coframe `1`-form `θ₁ = dx₁ - 2 x₂ x₃³ dx₃`. -/
def example21Theta1 (x : Example21M) : TangentSpace IExample21 x →L[ℝ] ℝ :=
  (ambTheta1 x.1).comp (example21TangentEquiv x).toContinuousLinearMap
/-- Second dual coframe `1`-form `θ₂ = -x₃² dx₃`. -/
def example21Theta2 (x : Example21M) : TangentSpace IExample21 x →L[ℝ] ℝ :=
  (ambTheta2 x.1).comp (example21TangentEquiv x).toContinuousLinearMap
/-- Third dual coframe `1`-form `θ₃ = x₃ dx₂ + 2 x₁ dx₃`. -/
def example21Theta3 (x : Example21M) : TangentSpace IExample21 x →L[ℝ] ℝ :=
  (ambTheta3 x.1).comp (example21TangentEquiv x).toContinuousLinearMap

@[simp] theorem example21Theta1_e1 (x : Example21M) :
    example21Theta1 x (example21E1 x) = 1 := by
  simp [example21Theta1, example21E1, ambTheta1, ambE1Vec]
@[simp] theorem example21Theta1_e2 (x : Example21M) :
    example21Theta1 x (example21E2 x) = 0 := by
  have hx3 : x.1 2 ≠ 0 := example21X3_ne_zero x
  simp [example21Theta1, example21E2, ambTheta1, ambE2Vec]; field_simp [hx3]; ring
@[simp] theorem example21Theta1_e3 (x : Example21M) :
    example21Theta1 x (example21E3 x) = 0 := by
  simp [example21Theta1, example21E3, ambTheta1, ambE3Vec]
@[simp] theorem example21Theta2_e1 (x : Example21M) :
    example21Theta2 x (example21E1 x) = 0 := by
  simp [example21Theta2, example21E1, ambTheta2, ambE1Vec]
@[simp] theorem example21Theta2_e2 (x : Example21M) :
    example21Theta2 x (example21E2 x) = 1 := by
  have hx3 : x.1 2 ≠ 0 := example21X3_ne_zero x
  simp [example21Theta2, example21E2, ambTheta2, ambE2Vec]; field_simp [hx3]
@[simp] theorem example21Theta2_e3 (x : Example21M) :
    example21Theta2 x (example21E3 x) = 0 := by
  simp [example21Theta2, example21E3, ambTheta2, ambE3Vec]
@[simp] theorem example21Theta3_e1 (x : Example21M) :
    example21Theta3 x (example21E1 x) = 0 := by
  simp [example21Theta3, example21E1, ambTheta3, ambE1Vec]
@[simp] theorem example21Theta3_e2 (x : Example21M) :
    example21Theta3 x (example21E2 x) = 0 := by
  have hx3 : x.1 2 ≠ 0 := example21X3_ne_zero x
  simp [example21Theta3, example21E2, ambTheta3, ambE2Vec]; field_simp [hx3]; ring
@[simp] theorem example21Theta3_e3 (x : Example21M) :
    example21Theta3 x (example21E3 x) = 1 := by
  have hx3 : x.1 2 ≠ 0 := example21X3_ne_zero x
  simp [example21Theta3, example21E3, ambTheta3, ambE3Vec]; field_simp [hx3]

/-- Expansion of any tangent vector in `{e₁, e₂, e₃}` via `{θ₁, θ₂, θ₃}`. -/
theorem example21_frame_expansion (x : Example21M) (v : TangentSpace IExample21 x) :
    v = example21Theta1 x v • example21E1 x + example21Theta2 x v • example21E2 x +
      example21Theta3 x v • example21E3 x := by
  have hx3 : x.1 2 ≠ 0 := example21X3_ne_zero x
  apply (example21TangentEquiv x).injective
  simp only [map_add, map_smul, example21E1, example21E2, example21E3,
    ContinuousLinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;>
    simp [example21Theta1, example21Theta2, example21Theta3, ambTheta1, ambTheta2, ambTheta3,
      ambE1Vec, ambE2Vec, ambE3Vec] <;>
    field_simp [hx3] <;> ring

/-- Pullback of `ambE1` along `Subtype.val : Example21M → ℝ³` equals `example21E1`. -/
theorem mpullback_ambE1 :
    mpullback IExample21 IExample21 (Subtype.val : Example21M → EuclideanSpace ℝ (Fin 3))
      ambE1 = example21E1 := by
  funext x; rw [mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]; rfl
/-- Pullback of `ambE2` along `Subtype.val : Example21M → ℝ³` equals `example21E2`. -/
theorem mpullback_ambE2 :
    mpullback IExample21 IExample21 (Subtype.val : Example21M → EuclideanSpace ℝ (Fin 3))
      ambE2 = example21E2 := by
  funext x; rw [mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]; rfl
/-- Pullback of `ambE3` along `Subtype.val : Example21M → ℝ³` equals `example21E3`. -/
theorem mpullback_ambE3 :
    mpullback IExample21 IExample21 (Subtype.val : Example21M → EuclideanSpace ℝ (Fin 3))
      ambE3 = example21E3 := by
  funext x; rw [mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]; rfl

private theorem contDiffAt_ambE2Vec (p : EuclideanSpace ℝ (Fin 3)) (hp : p 2 ≠ 0) :
    ContDiffAt ℝ ∞ ambE2Vec p := by
  have hc (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt (n := ∞) (x := p)
  have hvec : ambE2Vec = fun q : EuclideanSpace ℝ (Fin 3) ↦
      (-2 * q 1 * q 2) • !₂[1, 0, 0] + (2 * q 0 / q 2 ^ 3) • !₂[0, 1, 0] +
        (-1 / q 2 ^ 2) • !₂[0, 0, 1] := by funext q; ext i; fin_cases i <;> simp [ambE2Vec]
  rw [hvec]
  exact (((((contDiffAt_const (c := (-2 : ℝ))).mul (hc 1)).mul (hc 2)).smul
      contDiffAt_const).add
    ((((contDiffAt_const (c := (2 : ℝ))).mul (hc 0)).div ((hc 2).pow 3)
      (pow_ne_zero 3 hp)).smul contDiffAt_const)).add
    (((contDiffAt_const (c := (-1 : ℝ))).div ((hc 2).pow 2)
      (pow_ne_zero 2 hp)).smul contDiffAt_const)

private theorem contDiffAt_ambE3Vec (p : EuclideanSpace ℝ (Fin 3)) (hp : p 2 ≠ 0) :
    ContDiffAt ℝ ∞ ambE3Vec p := by
  have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt (n := ∞) (x := p)
  have hvec : ambE3Vec = fun q : EuclideanSpace ℝ (Fin 3) ↦ (1 / q 2) • !₂[0, 1, 0] := by
    funext q; ext i; fin_cases i <;> simp [ambE3Vec]
  rw [hvec]; exact ((contDiffAt_const (c := (1 : ℝ))).div hc2 hp).smul contDiffAt_const

/-- Smoothness (`C^∞`) of `ambE1` on `ℝ³`. -/
theorem contMDiff_ambE1 : CMDiff ∞ (T% ambE1) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- Smoothness (`C^∞`) of `ambE2` at points with `p 2 ≠ 0`. -/
theorem contMDiffAt_ambE2 (p : EuclideanSpace ℝ (Fin 3)) (hp : p 2 ≠ 0) :
    CMDiffAt ∞ (T% ambE2) p :=
  (contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞)).2 (contDiffAt_ambE2Vec p hp)

/-- Smoothness (`C^∞`) of `ambE3` at points with `p 2 ≠ 0`. -/
theorem contMDiffAt_ambE3 (p : EuclideanSpace ℝ (Fin 3)) (hp : p 2 ≠ 0) :
    CMDiffAt ∞ (T% ambE3) p :=
  (contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞)).2 (contDiffAt_ambE3Vec p hp)

/-- Smoothness of the first frame vector field `e₁`. -/
theorem contMDiff_example21E1 : CMDiff ∞ (T% example21E1) := by
  rw [← mpullback_ambE1]
  exact contMDiff_ambE1.mpullback_vectorField
    ((contMDiff_subtype_val (I := IExample21) (U := Example21M)).of_le le_top)
    (fun x ↦ by rw [mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv) le_rfl

/-- Smoothness of the second frame vector field `e₂`. -/
theorem contMDiff_example21E2 : CMDiff ∞ (T% example21E2) := by
  rw [← mpullback_ambE2]
  exact fun x ↦ (contMDiffAt_ambE2 x.1 (example21X3_ne_zero x)).mpullback_vectorField_preimage
    ((contMDiff_subtype_val (I := IExample21) (U := Example21M) x).of_le le_top)
    (by rw [mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv) le_rfl

/-- Smoothness of the third frame vector field `e₃`. -/
theorem contMDiff_example21E3 : CMDiff ∞ (T% example21E3) := by
  rw [← mpullback_ambE3]
  exact fun x ↦ (contMDiffAt_ambE3 x.1 (example21X3_ne_zero x)).mpullback_vectorField_preimage
    ((contMDiff_subtype_val (I := IExample21) (U := Example21M) x).of_le le_top)
    (by rw [mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv) le_rfl

end FrameAndCoframe

/-! ### 3. Smooth Riemannian Metric `g` on `Example21M` -/

section RiemannianMetric

private def ambMetricBilinVec (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ambTheta1 p).smulRight (ambTheta1 p) + (ambTheta2 p).smulRight (ambTheta2 p) +
    (ambTheta3 p).smulRight (ambTheta3 p)

private def ambMetricBilin (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace IExample21 p →L[ℝ] TangentSpace IExample21 p →L[ℝ] ℝ :=
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap
  ((ambTheta1 p).comp e).smulRight ((ambTheta1 p).comp e) +
    ((ambTheta2 p).comp e).smulRight ((ambTheta2 p).comp e) +
    ((ambTheta3 p).comp e).smulRight ((ambTheta3 p).comp e)

private theorem restrictOpenTangentSpaceBilinear_ambMetricBilin_apply
    (x : Example21M) (u v : TangentSpace IExample21 x) :
    restrictOpenTangentSpaceBilinear ambMetricBilin Example21M x u v =
      example21Theta1 x u * example21Theta1 x v +
        example21Theta2 x u * example21Theta2 x v +
        example21Theta3 x u * example21Theta3 x v := by
  simp only [restrictOpenTangentSpaceBilinear_apply, ambMetricBilin, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul,
    example21Theta1, example21Theta2, example21Theta3, example21TangentEquiv,
    ContinuousLinearEquiv.trans_apply]

private theorem contDiff_ambMetricBilinVec : ContDiff ℝ ∞ ambMetricBilinVec := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hth1 : ContDiff ℝ ∞ ambTheta1 :=
    contDiff_const.sub (((contDiff_const.mul (hc 1)).mul ((hc 2).pow 3)).smul contDiff_const)
  have hth2 : ContDiff ℝ ∞ ambTheta2 := (((hc 2).pow 2).neg).smul contDiff_const
  have hth3 : ContDiff ℝ ∞ ambTheta3 :=
    ((hc 2).smul contDiff_const).add ((contDiff_const.mul (hc 0)).smul contDiff_const)
  have hsq : ContDiff ℝ ∞ (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L.smulRight L) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).isBoundedBilinearMap.contDiff.comp
      (contDiff_id.prodMk contDiff_id)
  exact ((hsq.comp hth1).add (hsq.comp hth2)).add (hsq.comp hth3)

private def ambInvFrameOp (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight (ambE1Vec p) +
    (EuclideanSpace.proj 1).smulRight (ambE2Vec p) +
    (EuclideanSpace.proj 2).smulRight (ambE3Vec p)

private theorem ambInvFrameOp_theta (x : Example21M) (v : TangentSpace IExample21 x) :
    ambInvFrameOp x.1 !₂[example21Theta1 x v, example21Theta2 x v, example21Theta3 x v] =
      example21TangentEquiv x v := by
  have h := congrArg (example21TangentEquiv x) (example21_frame_expansion x v)
  simp only [map_add, map_smul, example21E1, example21E2, example21E3,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]; simp [ambInvFrameOp]

/-- The smooth Riemannian metric `g(u, v) = θ₁(u)θ₁(v) + θ₂(u)θ₂(v) + θ₃(u)θ₃(v)` on
`Example21M` (`solitons.tex:189`). -/
def example21Metric :
    Bundle.ContMDiffRiemannianMetric IExample21 ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : Example21M ↦ TangentSpace IExample21 x) where
  inner := restrictOpenTangentSpaceBilinear ambMetricBilin Example21M
  symm x u v := by
    rw [restrictOpenTangentSpaceBilinear_ambMetricBilin_apply,
      restrictOpenTangentSpaceBilinear_ambMetricBilin_apply]
    ring
  pos x v hv := by
    rw [restrictOpenTangentSpaceBilinear_ambMetricBilin_apply]
    have hsum : 0 ≤ example21Theta1 x v * example21Theta1 x v +
        example21Theta2 x v * example21Theta2 x v +
        example21Theta3 x v * example21Theta3 x v := by nlinarith
    refine lt_of_le_of_ne hsum (Ne.symm fun h0 ↦ hv ?_)
    have ht1 : example21Theta1 x v = 0 := by nlinarith
    have ht2 : example21Theta2 x v = 0 := by nlinarith
    have ht3 : example21Theta3 x v = 0 := by nlinarith
    rw [example21_frame_expansion x v, ht1, ht2, ht3]; module
  isVonNBounded x := by
    refine ((NormedSpace.isVonNBounded_closedBall ℝ (EuclideanSpace ℝ (Fin 3))
      ‖ambInvFrameOp x.1‖).image
      (example21TangentEquiv x).symm.toContinuousLinearMap).subset fun v hv ↦ ?_
    refine ⟨example21TangentEquiv x v, ?_, (example21TangentEquiv x).symm_apply_apply v⟩
    rw [mem_closedBall_zero_iff, ← ambInvFrameOp_theta x v]
    have hv' : example21Theta1 x v * example21Theta1 x v +
        example21Theta2 x v * example21Theta2 x v +
        example21Theta3 x v * example21Theta3 x v < 1 := by
      simpa only [Set.mem_ofPred_eq, restrictOpenTangentSpaceBilinear_ambMetricBilin_apply] using hv
    have hw : ‖(!₂[example21Theta1 x v, example21Theta2 x v, example21Theta3 x v] :
        EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp; linarith
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hw)
  contMDiff x := by
    refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_
    rw [contMDiffAt_section_iff]
    convert (ContDiff.contMDiff contDiff_ambMetricBilinVec).contMDiffAt (x := x.1) using 1
    ext y v w
    rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    dsimp only [ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (by simp),
      hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      TangentBundle.symmL_trivializationAt_eq_core (by simp)]
    simp [ambMetricBilin, ambMetricBilinVec]; rfl

/-- The `RiemannianBundle` instance on `Example21M` induced by `example21Metric`. -/
instance instRiemannianBundleExample21M :
    RiemannianBundle (fun x : Example21M ↦ TangentSpace IExample21 x) :=
  ⟨example21Metric.toRiemannianMetric⟩

/-- Smoothness (`C^∞`) of the `RiemannianBundle` instance on `Example21M`. -/
instance instIsContMDiffRiemannianBundleExample21M :
    IsContMDiffRiemannianBundle IExample21 ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : Example21M ↦ TangentSpace IExample21 x) :=
  Bundle.instIsContMDiffRiemannianBundle example21Metric

/-- Pointwise formula `g(u, v) = θ₁(u)θ₁(v) + θ₂(u)θ₂(v) + θ₃(u)θ₃(v)` on `Example21M`. -/
theorem inner_example21_eq (x : Example21M) (u v : TangentSpace IExample21 x) :
    inner ℝ u v = example21Theta1 x u * example21Theta1 x v +
      example21Theta2 x u * example21Theta2 x v +
      example21Theta3 x u * example21Theta3 x v :=
  restrictOpenTangentSpaceBilinear_ambMetricBilin_apply x u v

theorem inner_example21E1_self (x : Example21M) :
    inner ℝ (example21E1 x) (example21E1 x) = 1 := by rw [inner_example21_eq]; simp
theorem inner_example21E2_self (x : Example21M) :
    inner ℝ (example21E2 x) (example21E2 x) = 1 := by rw [inner_example21_eq]; simp
theorem inner_example21E3_self (x : Example21M) :
    inner ℝ (example21E3 x) (example21E3 x) = 1 := by rw [inner_example21_eq]; simp

theorem inner_example21E1_e2 (x : Example21M) :
    inner ℝ (example21E1 x) (example21E2 x) = 0 := by rw [inner_example21_eq]; simp
theorem inner_example21E2_e1 (x : Example21M) :
    inner ℝ (example21E2 x) (example21E1 x) = 0 := by rw [inner_example21_eq]; simp
theorem inner_example21E1_e3 (x : Example21M) :
    inner ℝ (example21E1 x) (example21E3 x) = 0 := by rw [inner_example21_eq]; simp
theorem inner_example21E3_e1 (x : Example21M) :
    inner ℝ (example21E3 x) (example21E1 x) = 0 := by rw [inner_example21_eq]; simp
theorem inner_example21E2_e3 (x : Example21M) :
    inner ℝ (example21E2 x) (example21E3 x) = 0 := by rw [inner_example21_eq]; simp
theorem inner_example21E3_e2 (x : Example21M) :
    inner ℝ (example21E3 x) (example21E2 x) = 0 := by rw [inner_example21_eq]; simp

@[simp] theorem inner_example21E1_right (x : Example21M) (u : TangentSpace IExample21 x) :
    inner ℝ u (example21E1 x) = example21Theta1 x u := by rw [inner_example21_eq]; simp
@[simp] theorem inner_example21E2_right (x : Example21M) (u : TangentSpace IExample21 x) :
    inner ℝ u (example21E2 x) = example21Theta2 x u := by rw [inner_example21_eq]; simp
@[simp] theorem inner_example21E3_right (x : Example21M) (u : TangentSpace IExample21 x) :
    inner ℝ u (example21E3 x) = example21Theta3 x u := by rw [inner_example21_eq]; simp

end RiemannianMetric

/-! ### 4. Almost Contact Metric Structure `(φ, ξ, η, g)` (`solitons.tex:191–195`) -/

section AlmostContactMetric

/-- The `(1, 1)`-tensor field `φ` defined by `φ e₁ = 0`, `φ e₂ = e₃`, `φ e₃ = -e₂`
(`solitons.tex:191`). -/
@[expose] def example21Phi (x : Example21M) :
    TangentSpace IExample21 x →ₗ[ℝ] TangentSpace IExample21 x where
  toFun v := example21Theta2 x v • example21E3 x - example21Theta3 x v • example21E2 x
  map_add' u v := by simp [add_smul]; abel
  map_smul' c v := by simp [mul_smul, smul_sub]

@[simp] theorem example21Phi_apply (x : Example21M) (v : TangentSpace IExample21 x) :
    example21Phi x v = example21Theta2 x v • example21E3 x - example21Theta3 x v • example21E2 x :=
  rfl
theorem example21Phi_e1 (x : Example21M) : example21Phi x (example21E1 x) = 0 := by simp
theorem example21Phi_e2 (x : Example21M) :
    example21Phi x (example21E2 x) = example21E3 x := by simp
theorem example21Phi_e3 (x : Example21M) :
    example21Phi x (example21E3 x) = -example21E2 x := by simp

private theorem contMDiff_example21Theta_apply
    {θ : ∀ x : Example21M, TangentSpace IExample21 x →L[ℝ] ℝ}
    {e : ∀ x : Example21M, TangentSpace IExample21 x}
    (he : CMDiff ∞ (T% e)) (hinner : ∀ x u, inner ℝ u (e x) = θ x u)
    {X : Π x : Example21M, TangentSpace IExample21 x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff IExample21 𝓘(ℝ) ∞ (fun x ↦ θ x (X x)) := by
  have heq : (fun x ↦ θ x (X x)) = fun x ↦ inner ℝ (X x) (e x) :=
    funext fun x ↦ (hinner x (X x)).symm
  rw [heq]
  exact ContMDiff.inner_bundle (IB := IExample21) (F := EuclideanSpace ℝ (Fin 3))
    (E := fun y : Example21M ↦ TangentSpace IExample21 y) hX he

/-- Involution identity `φ² v = -v + η(v) ξ` on `Example21M` (fixing the sign typo at
`solitons.tex:191`). -/
theorem example21Phi_apply_phi (x : Example21M) (v : TangentSpace IExample21 x) :
    example21Phi x (example21Phi x v) = -v + example21Theta1 x v • example21E1 x := by
  conv_lhs => arg 2; rw [example21Phi_apply]
  simp only [map_sub, map_smul, example21Phi_e3, example21Phi_e2, smul_neg]
  conv_rhs => arg 1; arg 1; rw [example21_frame_expansion x v]
  module

private theorem example21Phi_inner_phi (x : Example21M) (u v : TangentSpace IExample21 x) :
    inner ℝ (example21Phi x u) (example21Phi x v) =
      inner ℝ u v - example21Theta1 x u * example21Theta1 x v := by
  have h1 (w : TangentSpace IExample21 x) : example21Theta1 x (example21Phi x w) = 0 := by simp
  have h2 (w : TangentSpace IExample21 x) :
      example21Theta2 x (example21Phi x w) = -example21Theta3 x w := by simp
  have h3 (w : TangentSpace IExample21 x) :
      example21Theta3 x (example21Phi x w) = example21Theta2 x w := by simp
  rw [inner_example21_eq, inner_example21_eq, h1, h1, h2, h2, h3, h3]; ring

/-- The almost contact metric structure `(φ, ξ, η, g)` on `Example21M` with `ξ = e₁`, `η = θ₁`,
`φ e₁ = 0`, `φ e₂ = e₃`, and `φ e₃ = -e₂` (`solitons.tex:191–195`). -/
def example21Structure : TauCeti.Manifold.AlmostContactMetricStructure IExample21 Example21M where
  toAlmostContact x :=
    { φ := example21Phi x
      ξ := example21E1 x
      η := (example21Theta1 x).toLinearMap
      φ_apply_φ := example21Phi_apply_phi x
      η_ξ := example21Theta1_e1 x }
  contMDiff_ξ := contMDiff_example21E1
  contMDiff_φ_apply := fun {X} hX ↦ by
    have hsec : (T% fun x ↦ example21Phi x (X x)) =
        T% ((fun x ↦ example21Theta2 x (X x)) • example21E3 -
          (fun x ↦ example21Theta3 x (X x)) • example21E2) :=
      funext fun x ↦ congrArg (TotalSpace.mk x) (example21Phi_apply x (X x))
    rw [hsec]
    exact ((contMDiff_example21Theta_apply contMDiff_example21E2 inner_example21E2_right
        hX).smul_section contMDiff_example21E3).sub_section
      ((contMDiff_example21Theta_apply contMDiff_example21E3 inner_example21E3_right
        hX).smul_section contMDiff_example21E2)
  inner_φ_φ := example21Phi_inner_phi

@[simp] theorem example21Structure_ξ (x : Example21M) :
    example21Structure.ξ x = example21E1 x := by dsimp [example21Structure]; rfl
@[simp] theorem example21Structure_η (x : Example21M) (u : TangentSpace IExample21 x) :
    example21Structure.η x u = example21Theta1 x u := by dsimp [example21Structure]; rfl
@[simp] theorem example21Structure_φ (x : Example21M) (u : TangentSpace IExample21 x) :
    example21Structure.φ x u = example21Phi x u := by dsimp [example21Structure]; rfl

end AlmostContactMetric

end Papers.arxiv_2303_10159

end

