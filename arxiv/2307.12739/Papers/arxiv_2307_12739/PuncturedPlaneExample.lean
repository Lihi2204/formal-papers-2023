module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Hamidine, Mahamane Saminou Ali,
   "Riemann-Poisson and K\"ahler-Poisson complex manifolds and structures", arXiv:2307.12739v1,
   https://arxiv.org/abs/2307.12739v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12739.ContravariantConnection
public import Papers.arxiv_2307_12739.ComplexPoisson

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Section 5 Example: The Punctured Complex Plane $\mathbb{C}^*$

This module formalizes Section 5 of Hamidine and Saminou,
*Riemann-Poisson and Kähler-Poisson complex manifolds and structures* (`arXiv:2307.12739`),
on the open complex submanifold `PuncturedPlane` ($\mathbb{C}^* = \mathbb{C} \setminus \{0\}$)
using canonical shared manifold, Poisson bracket, cometric, and Wirtinger calculus carriers.

## Main declarations

- `PuncturedPlane`, `connectedSpace_puncturedPlane`, `reCoord`, `imCoord`, `normSqCoord`,
  `invNormSqCoord`, `dxForm`, `dyForm`, `partialX`, `partialY`: smooth coordinates, global
  coframe `(dx, dy)`, and commuting partial derivations on $\mathbb{C}^*$.
- `puncturedPlaneMetric`, `puncturedPlaneMetric_cometric_dx_dx`,
  `puncturedPlaneMetric_cometric_dy_dy`, `puncturedPlaneMetric_cometric_dx_dy`,
  `complexifiedCometric_puncturedPlaneMetric_dz_dz`,
  `complexifiedCometric_puncturedPlaneMetric_dz_dzBar`: the conformal Riemannian metric
  $g = |z|^2 (dx^2 + dy^2)$ and its exact dual cometric
  $g^* = |z|^{-2}(\partial_x^2 + \partial_y^2)$ with $\mathbb{C}$-bilinear values
  $g^*(dz, dz) = g^*(d\bar{z}, d\bar{z}) = 0$, $g^*(dz, d\bar{z}) = 2 / |z|^2$.
- `puncturedPlaneBracket`, `isPoissonBracket_puncturedPlaneBracket`: every smooth real function
  $\phi$ on $\mathbb{C}^*$ defines a smooth Poisson bracket
  $\{f, g\} = \phi(\partial_x f \partial_y g - \partial_y f \partial_x g)$.
- `covDerivBivector_diagCometric_dx_dx_dy`, `covDerivBivector_diagCometric_dy_dx_dy`,
  `isRiemannPoisson_diagCometric_iff`: exact contravariant covariant derivative of $\pi$ and
  classification `IsRiemannPoisson ↔ ∃ c, φ = c * μ` for every diagonal cometric
  $g^*(dx, dx) = \mu$, $g^*(dy, dy) = \varepsilon \mu$ ($\varepsilon \in \{1, -1\}$).
- `isPseudoRiemannPoisson_puncturedPlaneMetric_iff`, `prop_5_1_refuted`,
  `prop_5_1_example_2i_refuted`: sharp repair (`φ = c / |z|²`) and refutation of Proposition 5.1
  as stated (including the explicit `c = 2i` example `φ = -|z|²`).
- `paperLiteralCometric`, `paperLiteralCometric_ne_puncturedPlaneMetric_cometric`,
  `paperLiteralCometric_indefinite`, `isRiemannPoisson_paperLiteralCometric_iff`: the indefinite
  Lorentzian cometric matching `main.tex:544-545` literally and its exact classification
  `φ = c |z|²`.
- `isPoissonSplitVecField_paperBivector_holomorphic_iff`,
  `isPoissonSplitVecField_paperBivector_antiholomorphic_iff`,
  `isPoissonSplitVecField_trueRPBivector_holomorphic_iff`,
  `isPoissonSplitVecField_trueRPBivector_antiholomorphic_iff`: holomorphic and antiholomorphic
  Poisson vector fields on $\mathbb{C}^*$ for both $c|z|^2$ and $c/|z|^2$.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Bundle Filter Manifold TopologicalSpace VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_12739

/-! ### 1. The Punctured Complex Plane and Coordinate Calculus -/

/-- The punctured complex plane $\mathbb{C}^* = \mathbb{C} \setminus \{0\}$ as an open set of
`ℂ`. -/
abbrev puncturedPlaneOpens : Opens ℂ := ⟨({0}ᶜ : Set ℂ), isOpen_compl_singleton⟩

/-- The punctured complex plane $\mathbb{C}^* = \mathbb{C} \setminus \{0\}$ as an open smooth
submanifold of `ℂ` modeled on `𝓘(ℝ, ℂ)`. -/
abbrev PuncturedPlane : Type := puncturedPlaneOpens

/-- The punctured complex plane `PuncturedPlane` is connected. -/
theorem connectedSpace_puncturedPlane : ConnectedSpace PuncturedPlane := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  exact isConnected_iff_connectedSpace.mp (isConnected_compl_singleton_of_one_lt_rank hr 0)

/-- Every point of `PuncturedPlane` has positive squared modulus `Complex.normSq z.1 > 0`. -/
theorem normSq_pos_puncturedPlane (z : PuncturedPlane) : 0 < Complex.normSq z.1 :=
  Complex.normSq_pos.mpr z.2

/-- Coordinate basis tangent vector `∂_x|_z = 1 ∈ T_z(ℂ*)`. -/
def tangentX (z : PuncturedPlane) : TangentSpace 𝓘(ℝ, ℂ) z := (1 : ℂ)

/-- Coordinate basis tangent vector `∂_y|_z = i ∈ T_z(ℂ*)`. -/
def tangentY (z : PuncturedPlane) : TangentSpace 𝓘(ℝ, ℂ) z := Complex.I

private def toC {z : PuncturedPlane} (v : TangentSpace 𝓘(ℝ, ℂ) z) : ℂ := v

private lemma tangent_decomp {z : PuncturedPlane} (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    v = (toC v).re • tangentX z + (toC v).im • tangentY z :=
  show (toC v : ℂ) = (toC v).re • (1 : ℂ) + (toC v).im • Complex.I by
    simp [Complex.real_smul, mul_one]

/-- Smooth real-part coordinate function `x(z) = Re(z)` on `PuncturedPlane`. -/
def reCoord : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
  ⟨fun z ↦ z.1.re, Complex.reCLM.contDiff.contMDiff.comp contMDiff_subtype_val⟩

/-- Pointwise evaluation of `reCoord`. -/
@[simp] theorem reCoord_apply (z : PuncturedPlane) : reCoord z = z.1.re := by rfl

/-- Smooth imaginary-part coordinate function `y(z) = Im(z)` on `PuncturedPlane`. -/
def imCoord : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
  ⟨fun z ↦ z.1.im, Complex.imCLM.contDiff.contMDiff.comp contMDiff_subtype_val⟩

/-- Pointwise evaluation of `imCoord`. -/
@[simp] theorem imCoord_apply (z : PuncturedPlane) : imCoord z = z.1.im := by rfl

/-- Smooth squared-modulus function `z ↦ |z|² = Complex.normSq z.1` on `PuncturedPlane`. -/
def normSqCoord : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
  reCoord * reCoord + imCoord * imCoord

/-- Pointwise evaluation of `normSqCoord`. -/
@[simp] theorem normSqCoord_apply (z : PuncturedPlane) : normSqCoord z = Complex.normSq z.1 := by
  change z.1.re * z.1.re + z.1.im * z.1.im = Complex.normSq z.1; rw [Complex.normSq_apply]

/-- Smooth inverse squared-modulus function `z ↦ |z|⁻²` on `PuncturedPlane`. -/
def invNormSqCoord : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
  ⟨fun z ↦ (Complex.normSq z.1)⁻¹, fun z ↦
    (contDiffAt_inv ℝ (normSq_pos_puncturedPlane z).ne').contMDiffAt.comp z
      (normSqCoord.contMDiff z)⟩

/-- Pointwise evaluation of `invNormSqCoord`. -/
@[simp] theorem invNormSqCoord_apply (z : PuncturedPlane) :
    invNormSqCoord z = (Complex.normSq z.1)⁻¹ := by rfl

/-- Coordinate smooth one-form `dx = d(Re z)` on `PuncturedPlane`. -/
def dxForm : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, ℂ) 0 (SmoothForm.ofFunction reCoord)

/-- Definitional formula for `dxForm`. -/
theorem dxForm_def : dxForm = mextDerivₗ 𝓘(ℝ, ℂ) 0 (SmoothForm.ofFunction reCoord) := by rfl

/-- Coordinate smooth one-form `dy = d(Im z)` on `PuncturedPlane`. -/
def dyForm : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, ℂ) 0 (SmoothForm.ofFunction imCoord)

/-- Definitional formula for `dyForm`. -/
theorem dyForm_def : dyForm = mextDerivₗ 𝓘(ℝ, ℂ) 0 (SmoothForm.ofFunction imCoord) := by rfl

/-- Evaluation of `dxForm` on any tangent vector `v : T_z(ℂ*)`. -/
theorem degreeOneEquiv_dxForm_apply (z : PuncturedPlane) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    SmoothForm.degreeOneEquiv dxForm z v = (v : ℂ).re := by
  rw [dxForm_def, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
  have hcomp : (reCoord : PuncturedPlane → ℝ) = (Complex.reCLM : ℂ → ℝ) ∘ Subtype.val := rfl
  rw [hcomp, ContinuousLinearMap.mvfderiv_comp_apply Complex.reCLM
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
    TauCeti.Manifold.mvfderiv_subtype_val_apply]; rfl

/-- Evaluation of `dyForm` on any tangent vector `v : T_z(ℂ*)`. -/
theorem degreeOneEquiv_dyForm_apply (z : PuncturedPlane) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    SmoothForm.degreeOneEquiv dyForm z v = (v : ℂ).im := by
  rw [dyForm_def, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
  have hcomp : (imCoord : PuncturedPlane → ℝ) = (Complex.imCLM : ℂ → ℝ) ∘ Subtype.val := rfl
  rw [hcomp, ContinuousLinearMap.mvfderiv_comp_apply Complex.imCLM
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
    TauCeti.Manifold.mvfderiv_subtype_val_apply]; rfl

private lemma dxForm_tangentX (z : PuncturedPlane) :
    SmoothForm.degreeOneEquiv dxForm z (tangentX z) = 1 := by
  rw [degreeOneEquiv_dxForm_apply]; rfl

private lemma dxForm_tangentY (z : PuncturedPlane) :
    SmoothForm.degreeOneEquiv dxForm z (tangentY z) = 0 := by
  rw [degreeOneEquiv_dxForm_apply]; rfl

private lemma dyForm_tangentX (z : PuncturedPlane) :
    SmoothForm.degreeOneEquiv dyForm z (tangentX z) = 0 := by
  rw [degreeOneEquiv_dyForm_apply]; rfl

private lemma dyForm_tangentY (z : PuncturedPlane) :
    SmoothForm.degreeOneEquiv dyForm z (tangentY z) = 1 := by
  rw [degreeOneEquiv_dyForm_apply]; rfl

private def extZero {F : Type*} [Zero F] (f : PuncturedPlane → F) (w : ℂ) : F := by
  classical exact if h : w ∈ ({0}ᶜ : Set ℂ) then f ⟨w, h⟩ else 0

private theorem extZero_coe {F : Type*} [Zero F] (f : PuncturedPlane → F) (z : PuncturedPlane) :
    extZero f z.1 = f z := by classical simp [extZero]

private theorem contDiffAt_extZero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : PuncturedPlane → F} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ f) (z : PuncturedPlane) :
    ContDiffAt ℝ ∞ (extZero f) z.1 := by
  have hsub : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ (extZero f ∘ Subtype.val) z := by
    simpa only [Function.comp_def, extZero_coe] using hf z
  exact contMDiffAt_iff_contDiffAt.mp (((contDiffWithinAt_localInvariantProp (I := 𝓘(ℝ, ℂ))
    (I' := 𝓘(ℝ, F)) (n := ∞)).liftPropAt_iff_comp_subtype_val (U := puncturedPlaneOpens)
    (extZero f) z).2 hsub)

private theorem mvfderiv_eq_fderiv_extZero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : PuncturedPlane → F} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ f) (z : PuncturedPlane) (v : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) f z (v : TangentSpace 𝓘(ℝ, ℂ) z) = fderiv ℝ (extZero f) z.1 v := by
  have hdiff := (contDiffAt_extZero hf z).differentiableAt (by simp)
  have hcomp : f = extZero f ∘ Subtype.val := funext fun w ↦ (extZero_coe f w).symm
  let vt : TangentSpace 𝓘(ℝ, ℂ) z := v
  change mvfderiv 𝓘(ℝ, ℂ) f z vt = fderiv ℝ (extZero f) z.1 v
  conv_lhs => rw [hcomp]
  rw [mvfderiv_comp_apply_of_differentiableAt hdiff
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) vt,
    TauCeti.Manifold.mvfderiv_subtype_val_apply]

private theorem contMDiff_mvfderiv_const (f : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (v : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
      (fun z : PuncturedPlane ↦ mvfderiv 𝓘(ℝ, ℂ) f z (v : TangentSpace 𝓘(ℝ, ℂ) z)) := fun z ↦ by
  have hcd : ContDiffAt ℝ ∞ (fun w : ℂ ↦ fderiv ℝ (extZero f) w v) z.1 :=
    ((contDiffAt_extZero f.contMDiff z).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (hcd.contMDiffAt.comp z (contMDiff_subtype_val z)).congr_of_eventuallyEq
    (.of_forall fun w ↦ mvfderiv_eq_fderiv_extZero f.contMDiff w v)

private def dirDeriv (v : ℂ) :
    Derivation ℝ C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ where
  toFun f := ⟨fun z ↦ mvfderiv 𝓘(ℝ, ℂ) f z (v : TangentSpace 𝓘(ℝ, ℂ) z),
    contMDiff_mvfderiv_const f v⟩
  map_add' f g := ContMDiffMap.ext fun z ↦ by
    let vt : TangentSpace 𝓘(ℝ, ℂ) z := v
    change mvfderiv 𝓘(ℝ, ℂ) (⇑f + ⇑g) z vt = mvfderiv 𝓘(ℝ, ℂ) f z vt + mvfderiv 𝓘(ℝ, ℂ) g z vt
    rw [mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp))]; rfl
  map_smul' c f := ContMDiffMap.ext fun z ↦ by
    let vt : TangentSpace 𝓘(ℝ, ℂ) z := v
    change mvfderiv 𝓘(ℝ, ℂ) (fun w ↦ c • f w) z vt = c • mvfderiv 𝓘(ℝ, ℂ) f z vt
    rw [mvfderiv_const_smul (f.contMDiff.mdifferentiableAt (by simp))]; rfl
  map_one_eq_zero' := ContMDiffMap.ext fun z ↦ by
    let vt : TangentSpace 𝓘(ℝ, ℂ) z := v
    change mvfderiv 𝓘(ℝ, ℂ) (fun _ : PuncturedPlane ↦ (1 : ℝ)) z vt = 0
    rw [mvfderiv_const]; rfl
  leibniz' f g := ContMDiffMap.ext fun z ↦ by
    let vt : TangentSpace 𝓘(ℝ, ℂ) z := v
    change mvfderiv 𝓘(ℝ, ℂ) (⇑f * ⇑g) z vt =
      f z * mvfderiv 𝓘(ℝ, ℂ) g z vt + g z * mvfderiv 𝓘(ℝ, ℂ) f z vt
    rw [mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]

/-- Coordinate partial derivative derivation `∂_x` on `C^∞(ℂ*, ℝ)`. -/
def partialX :
    Derivation ℝ C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
  dirDeriv 1

/-- Pointwise evaluation of `partialX`. -/
@[simp] theorem partialX_apply (f : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (z : PuncturedPlane) :
    partialX f z = mvfderiv 𝓘(ℝ, ℂ) f z (tangentX z) := by rfl

/-- Coordinate partial derivative derivation `∂_y` on `C^∞(ℂ*, ℝ)`. -/
def partialY :
    Derivation ℝ C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
  dirDeriv Complex.I

/-- Pointwise evaluation of `partialY`. -/
@[simp] theorem partialY_apply (f : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (z : PuncturedPlane) :
    partialY f z = mvfderiv 𝓘(ℝ, ℂ) f z (tangentY z) := by rfl

/-- `∂_x x = 1`. -/
@[simp] theorem partialX_reCoord : partialX reCoord = 1 := by
  ext z; rw [partialX_apply, ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ← dxForm_def,
    dxForm_tangentX]; rfl

/-- `∂_y x = 0`. -/
@[simp] theorem partialY_reCoord : partialY reCoord = 0 := by
  ext z; rw [partialY_apply, ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ← dxForm_def,
    dxForm_tangentY]; rfl

/-- `∂_x y = 0`. -/
@[simp] theorem partialX_imCoord : partialX imCoord = 0 := by
  ext z; rw [partialX_apply, ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ← dyForm_def,
    dyForm_tangentX]; rfl

/-- `∂_y y = 1`. -/
@[simp] theorem partialY_imCoord : partialY imCoord = 1 := by
  ext z; rw [partialY_apply, ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ← dyForm_def,
    dyForm_tangentY]; rfl

/-- Mixed partial derivatives commute on `PuncturedPlane`: `∂_x (∂_y f) = ∂_y (∂_x f)`. -/
theorem partialX_partialY_comm (f : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    partialX (partialY f) = partialY (partialX f) := by
  ext z
  have hf2 : ContDiffAt ℝ 2 (extZero f) z.1 := (contDiffAt_extZero f.contMDiff z).of_le (by simp)
  have hsymm := hf2.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ (extZero f)) z.1 :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heqY : extZero (partialY f) =ᶠ[𝓝 z.1] fun w ↦ fderiv ℝ (extZero f) w Complex.I := by
    filter_upwards [isOpen_compl_singleton.mem_nhds z.2] with w hw
    rw [show extZero (partialY f) w = partialY f ⟨w, hw⟩ from extZero_coe (partialY f) ⟨w, hw⟩,
      partialY_apply]
    exact mvfderiv_eq_fderiv_extZero f.contMDiff ⟨w, hw⟩ Complex.I
  have heqX : extZero (partialX f) =ᶠ[𝓝 z.1] fun w ↦ fderiv ℝ (extZero f) w (1 : ℂ) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds z.2] with w hw
    rw [show extZero (partialX f) w = partialX f ⟨w, hw⟩ from extZero_coe (partialX f) ⟨w, hw⟩,
      partialX_apply]
    exact mvfderiv_eq_fderiv_extZero f.contMDiff ⟨w, hw⟩ (1 : ℂ)
  rw [partialX_apply, partialY_apply]
  change mvfderiv 𝓘(ℝ, ℂ) (partialY f) z (1 : ℂ) = mvfderiv 𝓘(ℝ, ℂ) (partialX f) z Complex.I
  rw [mvfderiv_eq_fderiv_extZero (partialY f).contMDiff z 1,
    mvfderiv_eq_fderiv_extZero (partialX f).contMDiff z Complex.I, heqY.fderiv_eq, heqX.fderiv_eq,
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z.1)).fderiv,
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z.1)).fderiv]
  simpa using hsymm (1 : ℂ) Complex.I

/-- Constant smooth vector field `z ↦ v` on `PuncturedPlane`. -/
def constVecField (v : ℂ) :
    Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℝ, ℂ) : PuncturedPlane → Type _)⟯ :=
  ⟨fun x ↦ (v : TangentSpace 𝓘(ℝ, ℂ) x), by
    let s : (x : PuncturedPlane) → TangentSpace 𝓘(ℝ, ℂ) x := fun x ↦ (v : TangentSpace 𝓘(ℝ, ℂ) x)
    intro a
    change ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun x : PuncturedPlane ↦ TotalSpace.mk' ℂ (E := TangentSpace 𝓘(ℝ, ℂ)) x (s x)) a
    rw [contMDiffAt_section_iff]
    have heq : (fun x : PuncturedPlane ↦
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : PuncturedPlane → Type _) a ⟨x, s x⟩).2) =ᶠ[𝓝 a]
        fun _ ↦ v := by
      filter_upwards with x
      change fderivWithin ℝ (chartAt ℂ a ∘ (chartAt ℂ x).symm) (Set.range 𝓘(ℝ, ℂ))
        (chartAt ℂ x x) v = v
      have hsub : (chartAt ℂ a ∘ (chartAt ℂ x).symm : ℂ → ℂ) =ᶠ[𝓝 x.1] id :=
        (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
          (H := ℂ) puncturedPlaneOpens (x := x)).symm
      have hchart : chartAt ℂ x x = x.1 := rfl
      rw [hchart, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
        hsub.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
    exact contMDiffAt_const.congr_of_eventuallyEq heq⟩

/-- Pointwise evaluation of `constVecField`. -/
@[simp] theorem constVecField_apply (v : ℂ) (z : PuncturedPlane) :
    constVecField v z = (v : TangentSpace 𝓘(ℝ, ℂ) z) := by rfl

/-- The `dx`-component `z ↦ α_z(∂_x)` of a smooth one-form `α` on `PuncturedPlane`. -/
def oneFormCompX (α : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) :
    C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
  SmoothForm.evalVectorField α (constVecField 1)

/-- Pointwise evaluation of `oneFormCompX`. -/
@[simp] theorem oneFormCompX_apply (α : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1)
    (z : PuncturedPlane) :
    oneFormCompX α z = SmoothForm.degreeOneEquiv α z (tangentX z) := by
  rw [oneFormCompX, SmoothForm.evalVectorField_apply, constVecField_apply]; rfl

/-- The `dy`-component `z ↦ α_z(∂_y)` of a smooth one-form `α` on `PuncturedPlane`. -/
def oneFormCompY (α : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) :
    C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
  SmoothForm.evalVectorField α (constVecField Complex.I)

/-- Pointwise evaluation of `oneFormCompY`. -/
@[simp] theorem oneFormCompY_apply (α : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1)
    (z : PuncturedPlane) :
    oneFormCompY α z = SmoothForm.degreeOneEquiv α z (tangentY z) := by
  rw [oneFormCompY, SmoothForm.evalVectorField_apply, constVecField_apply]; rfl

/-- Global coframe expansion `α = (α(∂_x)) • dx + (α(∂_y)) • dy` on `PuncturedPlane`. -/
theorem oneForm_eq_add_dx_dy (α : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) :
    α = oneFormCompX α • dxForm + oneFormCompY α • dyForm := by
  apply SmoothForm.degreeOneEquiv.injective
  ext z v
  simp only [map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_add,
    ContMDiffSection.smul_apply, Pi.add_apply, add_apply, smul_apply, smul_eq_mul,
    oneFormCompX_apply, oneFormCompY_apply, degreeOneEquiv_dxForm_apply,
    degreeOneEquiv_dyForm_apply]
  have hlin := congrArg (SmoothForm.degreeOneEquiv α z) (tangent_decomp v)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlin
  simpa only [mul_comm, toC] using hlin

/-- Exterior derivative expansion `df = (∂_x f) dx + (∂_y f) dy` on `PuncturedPlane`. -/
theorem mextDeriv_eq_partialX_dx_add_partialY_dy (f : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    mextDerivₗ 𝓘(ℝ, ℂ) 0 (SmoothForm.ofFunction f) = partialX f • dxForm + partialY f • dyForm := by
  conv_lhs => rw [oneForm_eq_add_dx_dy (mextDerivₗ 𝓘(ℝ, ℂ) 0 (SmoothForm.ofFunction f))]
  congr 1 <;> congr 1 <;> ext z <;>
    simp [partialX_apply, partialY_apply] <;> rfl

/-! ### 2. Diagonal Metrics, Conformal Metric $g = |z|^2(dx^2 + dy^2)$, and Dual Metric $g^*$ -/

private lemma contMDiff_of_trivial_section {f : PuncturedPlane → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : PuncturedPlane ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial PuncturedPlane ℝ) z (f z))) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f := fun z ↦ by
  have hz := hf z
  rw [contMDiffAt_section_iff] at hz
  simpa only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] using hz

private def diagTangentFiber (a b : ℝ) (z : PuncturedPlane) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  a • (SmoothForm.degreeOneEquiv dxForm z).smulRight (SmoothForm.degreeOneEquiv dxForm z) +
    b • (SmoothForm.degreeOneEquiv dyForm z).smulRight (SmoothForm.degreeOneEquiv dyForm z)

private lemma diagTangentFiber_apply (a b : ℝ) (z : PuncturedPlane)
    (u v : TangentSpace 𝓘(ℝ, ℂ) z) :
    diagTangentFiber a b z u v = a * ((toC u).re * (toC v).re) + b * ((toC u).im * (toC v).im) := by
  simp only [diagTangentFiber, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    degreeOneEquiv_dxForm_apply, degreeOneEquiv_dyForm_apply, smul_eq_mul, toC]

private def conformalDiagMetric (a b : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (ha : ∀ z, a z ≠ 0) (hb : ∀ z, b z ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ)) (M := PuncturedPlane) where
  toContMDiffSection :=
    ⟨fun z ↦ diagTangentFiber (a z) (b z) z, by
      let ϕ : (z : PuncturedPlane) →
          TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) :=
        fun z ↦ diagTangentFiber (a z) (b z) z
      rw [TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, ℂ)) (F := ℂ)
        (V := TangentSpace 𝓘(ℝ, ℂ)) (G := ℂ →L[ℝ] ℝ)
        (W := fun z : PuncturedPlane ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ)]
      intro X hX
      rw [TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, ℂ)) (F := ℂ)
        (V := TangentSpace 𝓘(ℝ, ℂ)) (G := ℝ) (W := Bundle.Trivial PuncturedPlane ℝ)]
      intro Y hY
      have hXre : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : PuncturedPlane ↦ (toC (X z)).re) :=
        contMDiff_of_trivial_section (by
          simpa only [degreeOneEquiv_dxForm_apply, toC] using
            (SmoothForm.degreeOneEquiv dxForm).contMDiff.clm_bundle_apply hX)
      have hXim : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : PuncturedPlane ↦ (toC (X z)).im) :=
        contMDiff_of_trivial_section (by
          simpa only [degreeOneEquiv_dyForm_apply, toC] using
            (SmoothForm.degreeOneEquiv dyForm).contMDiff.clm_bundle_apply hX)
      have hYre : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : PuncturedPlane ↦ (toC (Y z)).re) :=
        contMDiff_of_trivial_section (by
          simpa only [degreeOneEquiv_dxForm_apply, toC] using
            (SmoothForm.degreeOneEquiv dxForm).contMDiff.clm_bundle_apply hY)
      have hYim : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : PuncturedPlane ↦ (toC (Y z)).im) :=
        contMDiff_of_trivial_section (by
          simpa only [degreeOneEquiv_dyForm_apply, toC] using
            (SmoothForm.degreeOneEquiv dyForm).contMDiff.clm_bundle_apply hY)
      have hval := (a.contMDiff.mul (hXre.mul hYre)).add (b.contMDiff.mul (hXim.mul hYim))
      intro z; rw [contMDiffAt_section_iff]
      have hfun : (fun w : PuncturedPlane ↦
          (trivializationAt ℝ (Bundle.Trivial PuncturedPlane ℝ) z
            (TotalSpace.mk' ℝ (E := Bundle.Trivial PuncturedPlane ℝ) w (ϕ w (X w) (Y w)))).2) =
          fun w : PuncturedPlane ↦
            a w * ((toC (X w)).re * (toC (Y w)).re) + b w * ((toC (X w)).im * (toC (Y w)).im) :=
        funext fun w ↦ by
          simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply, ϕ,
            diagTangentFiber_apply]
      rw [hfun]; exact hval z⟩
  symm z := ⟨fun u v ↦ by
    change diagTangentFiber (a z) (b z) z u v = diagTangentFiber (a z) (b z) z v u
    simp only [diagTangentFiber_apply]; ring⟩
  nondegenerate z := by
    have hzero : ∀ u : TangentSpace 𝓘(ℝ, ℂ) z,
        (∀ v : TangentSpace 𝓘(ℝ, ℂ) z, diagTangentFiber (a z) (b z) z u v = 0) → u = 0 := by
      intro u hu
      have h1 := hu (tangentX z)
      have h2 := hu (tangentY z)
      rw [diagTangentFiber_apply] at h1 h2
      simp only [toC, tangentX, tangentY, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      have hre : (toC u).re = 0 := (mul_eq_zero.mp h1).resolve_left (ha z)
      have him : (toC u).im = 0 := (mul_eq_zero.mp h2).resolve_left (hb z)
      rw [tangent_decomp u, hre, him, zero_smul, zero_smul, add_zero]
    refine ⟨fun u hu ↦ hzero u fun v ↦ hu v, fun v hv ↦ hzero v fun u ↦ ?_⟩
    have h := hv u
    change diagTangentFiber (a z) (b z) z u v = 0 at h
    rw [diagTangentFiber_apply] at h ⊢; linarith

private lemma conformalDiagMetric_sharp (a b : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (ha : ∀ z, a z ≠ 0) (hb : ∀ z, b z ≠ 0) (z : PuncturedPlane)
    (α : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) :
    (conformalDiagMetric a b ha hb).sharp z α.toLinearMap =
      ((a z)⁻¹ * α (tangentX z)) • tangentX z + ((b z)⁻¹ * α (tangentY z)) • tangentY z := by
  symm; rw [(conformalDiagMetric a b ha hb).eq_sharp_iff]; intro w
  have hαw : α w = (toC w).re * α (tangentX z) + (toC w).im * α (tangentY z) := by
    conv_lhs => rw [tangent_decomp w]
    simp only [map_add, map_smul, smul_eq_mul]
  change diagTangentFiber (a z) (b z) z _ w = α w
  rw [diagTangentFiber_apply, hαw]
  have hre : (toC (((a z)⁻¹ * α (tangentX z)) • tangentX z +
      ((b z)⁻¹ * α (tangentY z)) • tangentY z)).re = (a z)⁻¹ * α (tangentX z) := by
    change (((a z)⁻¹ * α (tangentX z)) • (1 : ℂ) + ((b z)⁻¹ * α (tangentY z)) • Complex.I).re = _
    simp [Complex.real_smul]
  have him : (toC (((a z)⁻¹ * α (tangentX z)) • tangentX z +
      ((b z)⁻¹ * α (tangentY z)) • tangentY z)).im = (b z)⁻¹ * α (tangentY z) := by
    change (((a z)⁻¹ * α (tangentX z)) • (1 : ℂ) + ((b z)⁻¹ * α (tangentY z)) • Complex.I).im = _
    simp [Complex.real_smul]
  rw [hre, him]; have haz := ha z; have hbz := hb z; field_simp [haz, hbz]

private lemma conformalDiagMetric_cometric_apply (a b : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (ha : ∀ z, a z ≠ 0) (hb : ∀ z, b z ≠ 0) (z : PuncturedPlane)
    (α β : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) :
    (conformalDiagMetric a b ha hb).cometric z α β =
      (a z)⁻¹ * (α (tangentX z) * β (tangentX z)) +
        (b z)⁻¹ * (α (tangentY z) * β (tangentY z)) := by
  rw [ContMDiffNondegenerateMetric.cometric_apply, conformalDiagMetric_sharp]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-- Conformal Riemannian metric `g = |z|² (dx² + dy²) = Re(z z̄ dz ⊗ dz̄)` on `PuncturedPlane`. -/
def puncturedPlaneMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ)) (M := PuncturedPlane) :=
  conformalDiagMetric normSqCoord normSqCoord
    (fun z ↦ by rw [normSqCoord_apply]; exact (normSq_pos_puncturedPlane z).ne')
    (fun z ↦ by rw [normSqCoord_apply]; exact (normSq_pos_puncturedPlane z).ne')

/-- Coordinate evaluation formula for `puncturedPlaneMetric`. -/
@[simp] theorem puncturedPlaneMetric_apply (z : PuncturedPlane) (u v : ℂ) :
    puncturedPlaneMetric z (u : TangentSpace 𝓘(ℝ, ℂ) z) (v : TangentSpace 𝓘(ℝ, ℂ) z) =
      Complex.normSq z.1 * (u.re * v.re + u.im * v.im) := by
  let ut : TangentSpace 𝓘(ℝ, ℂ) z := u
  let vt : TangentSpace 𝓘(ℝ, ℂ) z := v
  change diagTangentFiber (normSqCoord z) (normSqCoord z) z ut vt = _
  rw [diagTangentFiber_apply, normSqCoord_apply]; dsimp [toC, ut, vt]; ring

/-- Inner-product evaluation formula for `puncturedPlaneMetric`. -/
theorem puncturedPlaneMetric_apply_eq_inner (z : PuncturedPlane) (u v : ℂ) :
    puncturedPlaneMetric z (u : TangentSpace 𝓘(ℝ, ℂ) z) (v : TangentSpace 𝓘(ℝ, ℂ) z) =
      Complex.normSq z.1 * inner ℝ u v := by
  rw [puncturedPlaneMetric_apply]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Pointwise evaluation formula for the true dual cometric `puncturedPlaneMetric.cometric`. -/
theorem puncturedPlaneMetric_cometric_apply (z : PuncturedPlane)
    (α β : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) :
    puncturedPlaneMetric.cometric z α β =
      (Complex.normSq z.1)⁻¹ * (α (tangentX z) * β (tangentX z) +
        α (tangentY z) * β (tangentY z)) := by
  rw [puncturedPlaneMetric, conformalDiagMetric_cometric_apply, normSqCoord_apply]; ring

/-- True dual cometric value `g*(dx, dx) = |z|⁻²`. -/
@[simp] theorem puncturedPlaneMetric_cometric_dx_dx :
    puncturedPlaneMetric.cometric.eval dxForm dxForm = invNormSqCoord := by
  ext z; rw [CotangentNondegenerateMetric.eval_apply, puncturedPlaneMetric_cometric_apply,
    dxForm_tangentX, dxForm_tangentY, invNormSqCoord_apply]; ring

/-- True dual cometric value `g*(dy, dy) = |z|⁻²`. -/
@[simp] theorem puncturedPlaneMetric_cometric_dy_dy :
    puncturedPlaneMetric.cometric.eval dyForm dyForm = invNormSqCoord := by
  ext z; rw [CotangentNondegenerateMetric.eval_apply, puncturedPlaneMetric_cometric_apply,
    dyForm_tangentX, dyForm_tangentY, invNormSqCoord_apply]; ring

/-- True dual cometric value `g*(dx, dy) = 0`. -/
@[simp] theorem puncturedPlaneMetric_cometric_dx_dy :
    puncturedPlaneMetric.cometric.eval dxForm dyForm = 0 := by
  ext z; rw [CotangentNondegenerateMetric.eval_apply, puncturedPlaneMetric_cometric_apply,
    dxForm_tangentX, dxForm_tangentY, dyForm_tangentX, dyForm_tangentY]; simp

/-- True dual cometric value `g*(dy, dx) = 0`. -/
@[simp] theorem puncturedPlaneMetric_cometric_dy_dx :
    puncturedPlaneMetric.cometric.eval dyForm dxForm = 0 := by
  rw [CotangentNondegenerateMetric.eval_comm, puncturedPlaneMetric_cometric_dx_dy]

/-- The $\mathbb{C}$-bilinear extension
$g^*_{\mathbb{C}}(\alpha_1 + i \alpha_2, \beta_1 + i \beta_2)$ of a real cometric `gStar` on
`PuncturedPlane`. -/
def complexifiedCometric (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (α₁ α₂ β₁ β₂ : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) (z : PuncturedPlane) : ℂ :=
  ⟨gStar.eval α₁ β₁ z - gStar.eval α₂ β₂ z, gStar.eval α₁ β₂ z + gStar.eval α₂ β₁ z⟩

/-- Definitional formula for `complexifiedCometric`. -/
theorem complexifiedCometric_def (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (α₁ α₂ β₁ β₂ : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) (z : PuncturedPlane) :
    complexifiedCometric gStar α₁ α₂ β₁ β₂ z =
      ⟨gStar.eval α₁ β₁ z - gStar.eval α₂ β₂ z, gStar.eval α₁ β₂ z + gStar.eval α₂ β₁ z⟩ := by rfl

private lemma cometric_eval_neg_left (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (α β : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) : gStar.eval (-α) β = -gStar.eval α β := by
  rw [← CotangentNondegenerateMetric.evalLinear_apply, map_neg, LinearMap.neg_apply,
    CotangentNondegenerateMetric.evalLinear_apply]

private lemma cometric_eval_neg_right (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (α β : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) : gStar.eval α (-β) = -gStar.eval α β := by
  rw [← CotangentNondegenerateMetric.evalLinear_apply, map_neg,
    CotangentNondegenerateMetric.evalLinear_apply]

/-- True dual metric on complex differentials: `g*(dz, dz) = 0` (contrasting `main.tex:544`). -/
theorem complexifiedCometric_puncturedPlaneMetric_dz_dz (z : PuncturedPlane) :
    complexifiedCometric puncturedPlaneMetric.cometric dxForm dyForm dxForm dyForm z = 0 := by
  apply Complex.ext <;> simp [complexifiedCometric_def]

/-- True dual metric on complex differentials: `g*(dz̄, dz̄) = 0` (contrasting `main.tex:544`). -/
theorem complexifiedCometric_puncturedPlaneMetric_dzBar_dzBar (z : PuncturedPlane) :
    complexifiedCometric puncturedPlaneMetric.cometric dxForm (-dyForm) dxForm (-dyForm) z = 0 := by
  apply Complex.ext <;>
    simp [complexifiedCometric_def, cometric_eval_neg_left, cometric_eval_neg_right]

/-- True dual metric on complex differentials: `g*(dz, dz̄) = 2 / |z|²` (contrasting
`main.tex:545`). -/
theorem complexifiedCometric_puncturedPlaneMetric_dz_dzBar (z : PuncturedPlane) :
    complexifiedCometric puncturedPlaneMetric.cometric dxForm dyForm dxForm (-dyForm) z =
      2 / (Complex.normSq z.1 : ℂ) := by
  have hr : Complex.normSq z.1 ≠ 0 := (normSq_pos_puncturedPlane z).ne'
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hr)]
  apply Complex.ext
  · simp [complexifiedCometric_def, cometric_eval_neg_right]; field_simp [hr]; ring
  · simp [complexifiedCometric_def, cometric_eval_neg_right]

/-- True dual metric on complex differentials: `g*(dz̄, dz) = 2 / |z|²`. -/
theorem complexifiedCometric_puncturedPlaneMetric_dzBar_dz (z : PuncturedPlane) :
    complexifiedCometric puncturedPlaneMetric.cometric dxForm (-dyForm) dxForm dyForm z =
      2 / (Complex.normSq z.1 : ℂ) := by
  have hr : Complex.normSq z.1 ≠ 0 := (normSq_pos_puncturedPlane z).ne'
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hr)]
  apply Complex.ext
  · simp [complexifiedCometric_def, cometric_eval_neg_left]; field_simp [hr]; ring
  · simp [complexifiedCometric_def, cometric_eval_neg_left]

/-! ### 3. Smooth Real $(1,1)$-Poisson Bracket on $\mathbb{C}^*$ -/

/-- Smooth real $(1,1)$-Poisson bracket `{f, g} = φ (∂_x f ∂_y g - ∂_y f ∂_x g)` on
`PuncturedPlane`, corresponding to $\pi = \phi \, \partial_x \wedge \partial_y = (-2i\phi)
\partial_z \wedge \partial_{\bar z}$. -/
def puncturedPlaneBracket (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ where
  toFun f :=
    { toFun := fun g ↦ φ * (partialX f * partialY g - partialY f * partialX g)
      map_add' := fun g₁ g₂ ↦ by simp only [map_add]; ring
      map_smul' := fun c g ↦ by
        rw [partialY.map_smul, partialX.map_smul]; ext z
        simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
          Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; ring
  map_smul' c f := LinearMap.ext fun g ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [partialX.map_smul, partialY.map_smul]; ext z
    simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
      Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Algebraic expansion of `puncturedPlaneBracket`. -/
theorem puncturedPlaneBracket_def (φ f g : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    puncturedPlaneBracket φ f g = φ * (partialX f * partialY g - partialY f * partialX g) := by rfl

/-- Pointwise evaluation formula for `puncturedPlaneBracket`. -/
@[simp] theorem puncturedPlaneBracket_apply (φ f g : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (z : PuncturedPlane) :
    puncturedPlaneBracket φ f g z =
      φ z * (mvfderiv 𝓘(ℝ, ℂ) f z (tangentX z) * mvfderiv 𝓘(ℝ, ℂ) g z (tangentY z) -
        mvfderiv 𝓘(ℝ, ℂ) f z (tangentY z) * mvfderiv 𝓘(ℝ, ℂ) g z (tangentX z)) := by rfl

/-- Every smooth real function `φ` on `PuncturedPlane` defines a Poisson bracket
`puncturedPlaneBracket φ`. -/
theorem isPoissonBracket_puncturedPlaneBracket (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    (puncturedPlaneBracket φ).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ by rw [puncturedPlaneBracket_def]; ring, fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · let B := puncturedPlaneBracket φ
    have hpx : ∀ u v, partialX (B u v) =
        partialX φ * (partialX u * partialY v - partialY u * partialX v) +
      φ * (partialX (partialX u) * partialY v + partialX u * partialX (partialY v) -
        (partialX (partialY u) * partialX v + partialY u * partialX (partialX v))) :=
      fun u v ↦ by
      rw [show B u v = φ * (partialX u * partialY v - partialY u * partialX v) from rfl,
        partialX.leibniz, map_sub, partialX.leibniz, partialX.leibniz]
      simp only [smul_eq_mul]; ring
    have hpy : ∀ u v, partialY (B u v) =
        partialY φ * (partialX u * partialY v - partialY u * partialX v) +
          φ * (partialY (partialX u) * partialY v + partialX u * partialY (partialY v) -
            (partialY (partialY u) * partialX v + partialY u * partialY (partialX v))) :=
      fun u v ↦ by
      rw [show B u v = φ * (partialX u * partialY v - partialY u * partialX v) from rfl,
        partialY.leibniz, map_sub, partialY.leibniz, partialY.leibniz]
      simp only [smul_eq_mul]; ring
    calc B f (B g h) + B g (B h f) + B h (B f g)
        = φ * (partialX f * partialY (B g h) - partialY f * partialX (B g h)) +
          φ * (partialX g * partialY (B h f) - partialY g * partialX (B h f)) +
          φ * (partialX h * partialY (B f g) - partialY h * partialX (B f g)) := by
            rw [puncturedPlaneBracket_def φ f (B g h), puncturedPlaneBracket_def φ g (B h f),
              puncturedPlaneBracket_def φ h (B f g)]
      _ = 0 := by
            rw [hpx g h, hpy g h, hpx h f, hpy h f, hpx f g, hpy f g,
              partialX_partialY_comm f, partialX_partialY_comm g, partialX_partialY_comm h]; ring
  · simp only [puncturedPlaneBracket_def, partialX.leibniz, partialY.leibniz, smul_eq_mul]; ring

/-- Anchor derivation along `dxForm`: `π_#(dx)(f) = φ ∂_y f`. -/
theorem anchorDeriv_dxForm (φ f : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    anchorDeriv (isPoissonBracket_puncturedPlaneBracket φ) dxForm f = φ * partialY f := by
  rw [dxForm_def, anchorDeriv_mextDeriv_ofFunction, puncturedPlaneBracket_def, partialX_reCoord,
    partialY_reCoord]; ring

/-- Anchor derivation along `dyForm`: `π_#(dy)(f) = -φ ∂_x f`. -/
theorem anchorDeriv_dyForm (φ f : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    anchorDeriv (isPoissonBracket_puncturedPlaneBracket φ) dyForm f = -(φ * partialX f) := by
  rw [dyForm_def, anchorDeriv_mextDeriv_ofFunction, puncturedPlaneBracket_def, partialX_imCoord,
    partialY_imCoord]; ring

/-- Poisson bivector pairing `π(dx, dy) = φ`. -/
@[simp] theorem oneFormPairing_dxForm_dyForm (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    (isPoissonBracket_puncturedPlaneBracket φ).oneFormPairing dxForm dyForm = φ := by
  rw [dxForm_def, dyForm_def, LinearMap.IsPoissonBracket.oneFormPairing_mextDeriv_ofFunction,
    puncturedPlaneBracket_def, partialX_reCoord, partialY_reCoord, partialX_imCoord,
    partialY_imCoord]; ring

/-- Koszul bracket `[dx, dy]_π = dφ = (∂_x φ) dx + (∂_y φ) dy`. -/
theorem oneFormKoszulBracket_dxForm_dyForm (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    (isPoissonBracket_puncturedPlaneBracket φ).oneFormKoszulBracket dxForm dyForm =
      partialX φ • dxForm + partialY φ • dyForm := by
  conv_lhs => rw [dxForm_def, dyForm_def]
  rw [LinearMap.IsPoissonBracket.oneFormKoszulBracket_mextDeriv_ofFunction]
  have hbr : puncturedPlaneBracket φ reCoord imCoord = φ := by
    rw [puncturedPlaneBracket_def, partialX_reCoord, partialY_reCoord, partialX_imCoord,
      partialY_imCoord]; ring
  rw [hbr, mextDeriv_eq_partialX_dx_add_partialY_dy]

/-! ### 4. General Diagonal Cometric Formula and Sharp Proposition 5.1 Classifications -/

section DiagonalCometric

private lemma eval_diag_dx (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (μ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (hdx : gStar.eval dxForm dxForm = μ)
    (hdxy : gStar.eval dxForm dyForm = 0) (η : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) :
    gStar.eval η dxForm = oneFormCompX η * μ := by
  conv_lhs => rw [oneForm_eq_add_dx_dy η]
  rw [← CotangentNondegenerateMetric.evalLinear_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    CotangentNondegenerateMetric.evalLinear_apply, hdx,
    CotangentNondegenerateMetric.eval_comm gStar dyForm dxForm, hdxy, mul_zero, add_zero]

private lemma eval_diag_dy (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (μ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (ε : ℝ) (hdy : gStar.eval dyForm dyForm = ε • μ)
    (hdxy : gStar.eval dxForm dyForm = 0) (η : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) :
    gStar.eval η dyForm = oneFormCompY η * (ε • μ) := by
  conv_lhs => rw [oneForm_eq_add_dx_dy η]
  rw [← CotangentNondegenerateMetric.evalLinear_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    CotangentNondegenerateMetric.evalLinear_apply, hdxy, hdy, mul_zero, zero_add]

private lemma oneFormPairing_eta_dy (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (η : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) :
    (isPoissonBracket_puncturedPlaneBracket φ).oneFormPairing η dyForm = oneFormCompX η * φ := by
  conv_lhs => rw [oneForm_eq_add_dx_dy η]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    oneFormPairing_dxForm_dyForm, LinearMap.IsPoissonBracket.oneFormPairing_self, mul_zero,
    add_zero]

private lemma oneFormPairing_dx_eta (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (η : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) :
    (isPoissonBracket_puncturedPlaneBracket φ).oneFormPairing dxForm η = oneFormCompY η * φ := by
  conv_lhs => rw [oneForm_eq_add_dx_dy η]
  simp only [map_add, map_smul, smul_eq_mul, LinearMap.IsPoissonBracket.oneFormPairing_self,
    oneFormPairing_dxForm_dyForm, mul_zero, zero_add]

/-- Exact contravariant covariant derivative `D_{dx} π(dx, dy)` for any diagonal cometric
`g*(dx, dx) = μ`, `g*(dy, dy) = ε μ` (`ε ∈ {1, -1}`), `g*(dx, dy) = 0`. -/
theorem covDerivBivector_diagCometric_dx_dx_dy (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (μ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hμ : ∀ z, μ z ≠ 0) (hdx : gStar.eval dxForm dxForm = μ)
    (hdy : gStar.eval dyForm dyForm = ε • μ) (hdxy : gStar.eval dxForm dyForm = 0)
    (z : PuncturedPlane) :
    covDerivBivector (leviCivitaContravariant (isPoissonBracket_puncturedPlaneBracket φ) gStar)
      dxForm dxForm dyForm z = φ z * partialY φ z - φ z ^ 2 * (partialY μ z / μ z) := by
  set hB := isPoissonBracket_puncturedPlaneBracket φ
  set D := leviCivitaContravariant hB gStar
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hg0 : ∀ β, gStar.eval 0 β = 0 := fun β ↦ by
    rw [← CotangentNondegenerateMetric.evalLinear_apply, map_zero, LinearMap.zero_apply]
  have hk1 : gStar.eval (hB.oneFormKoszulBracket dxForm dyForm) dyForm = partialY φ * (ε • μ) := by
    rw [oneFormKoszulBracket_dxForm_dyForm, ← CotangentNondegenerateMetric.evalLinear_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      CotangentNondegenerateMetric.evalLinear_apply, hdxy, hdy, mul_zero, zero_add]
  have hk2 :
      gStar.eval (hB.oneFormKoszulBracket dyForm dxForm) dyForm = -(partialY φ * (ε • μ)) := by
    rw [hB.oneFormKoszulBracket_skew dyForm dxForm, cometric_eval_neg_left, hk1]
  have hkosz1 := congrArg (· z) (koszul_formula hB gStar dxForm dxForm dxForm)
  have hkosz2 := congrArg (· z) (koszul_formula hB gStar dxForm dyForm dyForm)
  rw [eval_diag_dx gStar μ hdx hdxy, hdx, hB.oneFormKoszulBracket_self, hg0,
    anchorDeriv_dxForm] at hkosz1
  rw [eval_diag_dy gStar μ ε hdy hdxy, hdy, hdxy, hB.oneFormKoszulBracket_self, hg0, hk1, hk2,
    anchorDeriv_smul_right, anchorDeriv_dxForm, anchorDeriv_zero_right] at hkosz2
  have hμz : μ z ≠ 0 := hμ z
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.smul_apply,
    Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    at hkosz1 hkosz2
  have hΓ1 : oneFormCompX (D.covDeriv dxForm dxForm) z = φ z * partialY μ z / (2 * μ z) := by
    field_simp [hμz]; linarith
  have hΓ2 : oneFormCompY (D.covDeriv dxForm dyForm) z = φ z * partialY μ z / (2 * μ z) := by
    have h3 : 2 * μ z * oneFormCompY (D.covDeriv dxForm dyForm) z = φ z * partialY μ z :=
      mul_left_cancel₀ hε_ne (by linarith)
    field_simp [hμz]; linarith
  rw [covDerivBivector_def, oneFormPairing_dxForm_dyForm, anchorDeriv_dxForm,
    oneFormPairing_eta_dy, oneFormPairing_dx_eta]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply, hΓ1, hΓ2]
  field_simp [hμz]; ring

/-- Exact contravariant covariant derivative `D_{dy} π(dx, dy)` for any diagonal cometric
`g*(dx, dx) = μ`, `g*(dy, dy) = ε μ` (`ε ∈ {1, -1}`), `g*(dx, dy) = 0`. -/
theorem covDerivBivector_diagCometric_dy_dx_dy (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (μ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hμ : ∀ z, μ z ≠ 0) (hdx : gStar.eval dxForm dxForm = μ)
    (hdy : gStar.eval dyForm dyForm = ε • μ) (hdxy : gStar.eval dxForm dyForm = 0)
    (z : PuncturedPlane) :
    covDerivBivector (leviCivitaContravariant (isPoissonBracket_puncturedPlaneBracket φ) gStar)
      dyForm dxForm dyForm z = -(φ z * partialX φ z) + φ z ^ 2 * (partialX μ z / μ z) := by
  set hB := isPoissonBracket_puncturedPlaneBracket φ
  set D := leviCivitaContravariant hB gStar
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hdyx : gStar.eval dyForm dxForm = 0 := by rw [CotangentNondegenerateMetric.eval_comm, hdxy]
  have hg0 : ∀ β, gStar.eval 0 β = 0 := fun β ↦ by
    rw [← CotangentNondegenerateMetric.evalLinear_apply, map_zero, LinearMap.zero_apply]
  have hk1 : gStar.eval (hB.oneFormKoszulBracket dxForm dyForm) dxForm = partialX φ * μ := by
    rw [oneFormKoszulBracket_dxForm_dyForm, ← CotangentNondegenerateMetric.evalLinear_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      CotangentNondegenerateMetric.evalLinear_apply, hdx, hdyx, mul_zero, add_zero]
  have hk2 : gStar.eval (hB.oneFormKoszulBracket dyForm dxForm) dxForm = -(partialX φ * μ) := by
    rw [hB.oneFormKoszulBracket_skew dyForm dxForm, cometric_eval_neg_left, hk1]
  have hkosz1 := congrArg (· z) (koszul_formula hB gStar dyForm dxForm dxForm)
  have hkosz2 := congrArg (· z) (koszul_formula hB gStar dyForm dyForm dyForm)
  rw [eval_diag_dx gStar μ hdx hdxy, hdx, hdyx, hB.oneFormKoszulBracket_self, hg0, hk1, hk2,
    anchorDeriv_dyForm, anchorDeriv_zero_right] at hkosz1
  rw [eval_diag_dy gStar μ ε hdy hdxy, hdy, hB.oneFormKoszulBracket_self, hg0,
    anchorDeriv_smul_right, anchorDeriv_dyForm] at hkosz2
  have hμz : μ z ≠ 0 := hμ z
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.smul_apply,
    Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    at hkosz1 hkosz2
  have hΓ1 : oneFormCompX (D.covDeriv dyForm dxForm) z = -(φ z * partialX μ z) / (2 * μ z) := by
    field_simp [hμz]; linarith
  have hΓ2 : oneFormCompY (D.covDeriv dyForm dyForm) z = -(φ z * partialX μ z) / (2 * μ z) := by
    have h3 : 2 * μ z * oneFormCompY (D.covDeriv dyForm dyForm) z = -(φ z * partialX μ z) :=
      mul_left_cancel₀ hε_ne (by linarith)
    field_simp [hμz]; linarith
  rw [covDerivBivector_def, oneFormPairing_dxForm_dyForm, anchorDeriv_dyForm,
    oneFormPairing_eta_dy, oneFormPairing_dx_eta]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.sub_apply,
    Pi.neg_apply, Pi.mul_apply, hΓ1, hΓ2]
  field_simp [hμz]; ring

private lemma covDerivBivector_self {φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯}
    {hB : (puncturedPlaneBracket φ).IsPoissonBracket} (D : ContravariantConnection hB)
    (α β : SmoothForm 𝓘(ℝ, ℂ) PuncturedPlane ℝ 1) : covDerivBivector D α β β = 0 := by
  have h := covDerivBivector_skew D α β β
  ext z; have hz := congrArg (· z) h
  simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.neg_apply, Pi.zero_apply] at hz ⊢
  linarith

private lemma isRiemannPoisson_iff_dx_dy (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane) :
    IsRiemannPoisson (isPoissonBracket_puncturedPlaneBracket φ) gStar ↔
      covDerivBivector (leviCivitaContravariant (isPoissonBracket_puncturedPlaneBracket φ) gStar)
          dxForm dxForm dyForm = 0 ∧
        covDerivBivector (leviCivitaContravariant (isPoissonBracket_puncturedPlaneBracket φ) gStar)
          dyForm dxForm dyForm = 0 := by
  rw [isRiemannPoisson_iff]
  set D := leviCivitaContravariant (isPoissonBracket_puncturedPlaneBracket φ) gStar
  refine ⟨fun h ↦ ⟨h dxForm dxForm dyForm, h dyForm dxForm dyForm⟩, fun ⟨h1, h2⟩ α β γ ↦ ?_⟩
  have h1' : covDerivBivector D dxForm dyForm dxForm = 0 := by
    rw [covDerivBivector_skew, h1, neg_zero]
  have h2' : covDerivBivector D dyForm dyForm dxForm = 0 := by
    rw [covDerivBivector_skew, h2, neg_zero]
  rw [oneForm_eq_add_dx_dy α, oneForm_eq_add_dx_dy β, oneForm_eq_add_dx_dy γ]
  simp only [covDerivBivector_add_first, covDerivBivector_smul_first,
    covDerivBivector_add_second, covDerivBivector_smul_second,
    covDerivBivector_add_third, covDerivBivector_smul_third,
    covDerivBivector_self, h1, h2, h1', h2', mul_zero, add_zero]

private lemma deriv_sq_quot_eq_zero
    (D : Derivation ℝ C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (φ μ q : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (z : PuncturedPlane) (hμz : μ z ≠ 0)
    (hqz : q z = φ z / μ z) (hq_mul : q * μ = φ)
    (hode : φ z * D φ z - φ z ^ 2 * (D μ z / μ z) = 0) : D (q * q) z = 0 := by
  have hqm := congrArg (· z) (congrArg D hq_mul)
  rw [D.leibniz] at hqm
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    smul_eq_mul, hqz] at hqm
  have hqm' : φ z * D μ z + μ z ^ 2 * D q z = μ z * D φ z := by
    field_simp [hμz] at hqm; linarith
  have hode' : φ z * D φ z * μ z - φ z ^ 2 * D μ z = 0 := by
    field_simp [hμz] at hode; linarith
  have hsq : μ z ^ 2 * (φ z * D q z) = 0 := by linear_combination φ z * hqm' + hode'
  have hzero : φ z * D q z = 0 := (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hμz)
  rw [D.leibniz]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    smul_eq_mul, hqz]
  rw [show φ z / μ z * D q z + φ z / μ z * D q z = 2 / μ z * (φ z * D q z) by ring,
    hzero, mul_zero]

/-- Sharp classification of Riemann-Poisson structures on `PuncturedPlane` for any diagonal
cometric `g*(dx, dx) = μ`, `g*(dy, dy) = ε μ` (`ε ∈ {1, -1}`), `g*(dx, dy) = 0`:
`(ℂ*, {·,·}_φ, g*)` is Riemann-Poisson iff `φ = c · μ` for a real constant `c`. -/
theorem isRiemannPoisson_diagCometric_iff (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯)
    (gStar : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane)
    (μ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hμ : ∀ z, μ z ≠ 0) (hdx : gStar.eval dxForm dxForm = μ)
    (hdy : gStar.eval dyForm dyForm = ε • μ) (hdxy : gStar.eval dxForm dyForm = 0) :
    IsRiemannPoisson (isPoissonBracket_puncturedPlaneBracket φ) gStar ↔
      ∃ c : ℝ, ∀ z : PuncturedPlane, φ z = c * μ z := by
  rw [isRiemannPoisson_iff_dx_dy]
  constructor
  · rintro ⟨h1, h2⟩
    have : ConnectedSpace PuncturedPlane := connectedSpace_puncturedPlane
    let q : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ :=
      ⟨fun z ↦ φ z / μ z, fun z ↦
        (φ.contMDiff z).mul ((contDiffAt_inv ℝ (hμ z)).contMDiffAt.comp z (μ.contMDiff z))⟩
    let F : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ := q * q
    have hq_mul : q * μ = φ := ContMDiffMap.ext fun z ↦ div_mul_cancel₀ (φ z) (hμ z)
    have hF_x : ∀ z, partialX F z = 0 := fun z ↦ by
      have h2z := congrArg (· z) h2
      rw [covDerivBivector_diagCometric_dy_dx_dy φ gStar μ ε hε hμ hdx hdy hdxy z] at h2z
      simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at h2z
      exact deriv_sq_quot_eq_zero partialX φ μ q z (hμ z) rfl hq_mul (by linarith [h2z])
    have hF_y : ∀ z, partialY F z = 0 := fun z ↦ by
      have h1z := congrArg (· z) h1
      rw [covDerivBivector_diagCometric_dx_dx_dy φ gStar μ ε hε hμ hdx hdy hdxy z] at h1z
      simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at h1z
      exact deriv_sq_quot_eq_zero partialY φ μ q z (hμ z) rfl hq_mul h1z
    have hmf : ∀ z : PuncturedPlane, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) F z = 0 := fun z ↦ by
      ext v; change mvfderiv 𝓘(ℝ, ℂ) F z v = 0
      rw [tangent_decomp v, map_add, map_smul, map_smul]
      change (toC v).re • partialX F z + (toC v).im • partialY F z = 0
      rw [hF_x z, hF_y z, smul_zero, smul_zero, add_zero]
    let z₀ : PuncturedPlane := ⟨1, one_ne_zero⟩
    have hF_const : ∀ z, F z = F z₀ := fun z ↦
      (F.contMDiff.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf z z₀
    refine ⟨q z₀, fun z ↦ (div_eq_iff (hμ z)).mp ?_⟩
    have hsq : ∀ w, q w = q z₀ ∨ q w = -q z₀ := fun w ↦ mul_self_eq_mul_self_iff.mp (hF_const w)
    by_cases hc : q z₀ = 0
    · change q z = q z₀
      rcases hsq z with h | h <;> rw [hc] at h ⊢ <;> simpa using h
    · let S : Set PuncturedPlane := q ⁻¹' {q z₀}
      have hS_closed : IsClosed S := isClosed_singleton.preimage q.contMDiff.continuous
      have hSc_eq : Sᶜ = q ⁻¹' {-q z₀} := by
        ext w; simp only [S, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hne ↦ (hsq w).resolve_left hne,
          fun heq hpos ↦ hc (by rw [heq] at hpos; linarith)⟩
      have hS_open : IsOpen S := by
        rw [← isClosed_compl_iff, hSc_eq]; exact isClosed_singleton.preimage q.contMDiff.continuous
      have hS_univ : S = Set.univ :=
        (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left (Set.Nonempty.ne_empty ⟨z₀, rfl⟩)
      have hzS : z ∈ S := by rw [hS_univ]; trivial
      exact hzS
  · rintro ⟨c, hc⟩
    have hφ_eq : φ = c • μ := ContMDiffMap.ext fun z ↦ by
      simpa only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul] using hc z
    have hpx : partialX φ = c • partialX μ := by rw [hφ_eq, partialX.map_smul]
    have hpy : partialY φ = c • partialY μ := by rw [hφ_eq, partialY.map_smul]
    constructor
    · ext z
      rw [covDerivBivector_diagCometric_dx_dx_dy φ gStar μ ε hε hμ hdx hdy hdxy z, hpy, hφ_eq]
      have hμz := hμ z
      simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_zero, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]; field_simp [hμz]; ring
    · ext z
      rw [covDerivBivector_diagCometric_dy_dx_dy φ gStar μ ε hε hμ hdx hdy hdxy z, hpx, hφ_eq]
      have hμz := hμ z
      simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_zero, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]; field_simp [hμz]; ring

end DiagonalCometric

/-! ### 4a. Sharp Repair and Refutation of Proposition 5.1 (`main.tex:552-590`) -/

/-- **Sharp repair of Proposition 5.1**: `(ℂ*, g, {·,·}_φ)` with the true conformal Riemannian
metric `g = |z|²(dx² + dy²)` is pseudo-Riemann-Poisson iff `φ(z) = c / |z|²` for some `c : ℝ`
(including `c = 0`). -/
theorem isPseudoRiemannPoisson_puncturedPlaneMetric_iff (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    IsPseudoRiemannPoisson (isPoissonBracket_puncturedPlaneBracket φ) puncturedPlaneMetric ↔
      ∃ c : ℝ, ∀ z : PuncturedPlane, φ z = c / Complex.normSq z.1 := by
  rw [isPseudoRiemannPoisson_iff]
  simpa only [invNormSqCoord_apply, div_eq_mul_inv] using
    isRiemannPoisson_diagCometric_iff φ puncturedPlaneMetric.cometric invNormSqCoord 1 (Or.inl rfl)
      (fun z ↦ inv_ne_zero (normSq_pos_puncturedPlane z).ne') puncturedPlaneMetric_cometric_dx_dx
      (by rw [one_smul, puncturedPlaneMetric_cometric_dy_dy]) puncturedPlaneMetric_cometric_dx_dy

/-- Non-vacuity witness: `(ℂ*, g, {·,·}_{|z|⁻²})` is a non-trivial pseudo-Riemann-Poisson
manifold. -/
theorem isPseudoRiemannPoisson_invNormSq_puncturedPlaneMetric :
    IsPseudoRiemannPoisson (isPoissonBracket_puncturedPlaneBracket invNormSqCoord)
      puncturedPlaneMetric ∧
      puncturedPlaneBracket invNormSqCoord reCoord imCoord ⟨1, one_ne_zero⟩ = 1 := by
  refine ⟨(isPseudoRiemannPoisson_puncturedPlaneMetric_iff invNormSqCoord).mpr
    ⟨1, fun z ↦ by simp [div_eq_mul_inv]⟩, ?_⟩
  have h : puncturedPlaneBracket invNormSqCoord reCoord imCoord = invNormSqCoord := by
    rw [puncturedPlaneBracket_def, partialX_reCoord, partialY_reCoord, partialX_imCoord,
      partialY_imCoord]; ring
  rw [h, invNormSqCoord_apply, Complex.normSq_one, inv_one]

/-- The zero Poisson structure (`c = 0 ∉ ℂ*`) is also pseudo-Riemann-Poisson for
`puncturedPlaneMetric`. -/
theorem isPseudoRiemannPoisson_zero_puncturedPlaneMetric :
    IsPseudoRiemannPoisson (isPoissonBracket_puncturedPlaneBracket 0) puncturedPlaneMetric :=
  (isPseudoRiemannPoisson_puncturedPlaneMetric_iff 0).mpr ⟨0, fun _ ↦ by simp⟩

/-- Scalar multiple `z ↦ c * |z|²` as a smooth function on `PuncturedPlane`. -/
def normSqMultiple (c : ℝ) : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯ := c • normSqCoord

/-- Pointwise evaluation of `normSqMultiple`. -/
@[simp] theorem normSqMultiple_apply (c : ℝ) (z : PuncturedPlane) :
    normSqMultiple c z = c * Complex.normSq z.1 := by
  change c * normSqCoord z = _; rw [normSqCoord_apply]

/-- **Refutation of Proposition 5.1 as stated**: for every `c ≠ 0`, the bivector `φ(z) = c |z|²`
is NOT compatible with the Riemannian metric `g = |z|²(dx² + dy²)`. -/
theorem prop_5_1_refuted {c : ℝ} (hc : c ≠ 0) :
    ¬ IsPseudoRiemannPoisson (isPoissonBracket_puncturedPlaneBracket (normSqMultiple c))
      puncturedPlaneMetric := by
  intro hRP
  obtain ⟨k, hk⟩ := (isPseudoRiemannPoisson_puncturedPlaneMetric_iff (normSqMultiple c)).mp hRP
  have h1 := hk ⟨1, one_ne_zero⟩
  have h2 := hk ⟨2, by norm_num⟩
  simp only [normSqMultiple_apply, Complex.normSq_one, mul_one, div_one] at h1
  have hns2 : Complex.normSq (2 : ℂ) = 4 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
  simp only [normSqMultiple_apply, hns2] at h2
  exact hc (by linarith)

/-- Explicit refutation of the `c = 2i` example (`main.tex:590`), where
`π = 2i |z|² ∂_z ∧ ∂_{z̄} = -|z|² ∂_x ∧ ∂_y`. -/
theorem prop_5_1_example_2i_refuted :
    ¬ IsPseudoRiemannPoisson (isPoissonBracket_puncturedPlaneBracket (normSqMultiple (-1)))
      puncturedPlaneMetric :=
  prop_5_1_refuted (by norm_num)

/-! ### 4b. The Paper's Literal Lorentzian Cometric (`main.tex:544-546`) -/

private def paperLiteralMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ)) (M := PuncturedPlane) :=
  conformalDiagMetric ((2 : ℝ) • invNormSqCoord) (-(2 : ℝ) • invNormSqCoord)
    (fun z ↦ by
      simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, invNormSqCoord_apply]
      exact mul_ne_zero (by norm_num) (inv_ne_zero (normSq_pos_puncturedPlane z).ne'))
    (fun z ↦ by
      simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, invNormSqCoord_apply]
      exact mul_ne_zero (by norm_num) (inv_ne_zero (normSq_pos_puncturedPlane z).ne'))

/-- The indefinite Lorentzian cometric on `PuncturedPlane` defined by
`g*(dx, dx) = |z|² / 2`, `g*(dy, dy) = -|z|² / 2`, `g*(dx, dy) = 0`, whose $\mathbb{C}$-bilinear
extension matches `main.tex:544-545` literally. -/
def paperLiteralCometric : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane :=
  paperLiteralMetric.cometric

/-- Pointwise evaluation formula for `paperLiteralCometric`. -/
@[simp] theorem paperLiteralCometric_apply (z : PuncturedPlane)
    (α β : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) :
    paperLiteralCometric z α β =
      (Complex.normSq z.1 / 2) * (α (tangentX z) * β (tangentX z) -
        α (tangentY z) * β (tangentY z)) := by
  rw [paperLiteralCometric, paperLiteralMetric, conformalDiagMetric_cometric_apply]
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, invNormSqCoord_apply, mul_inv_rev,
    inv_inv]
  ring

/-- `paperLiteralCometric.eval dxForm dxForm = (1/2) |z|²`. -/
@[simp] theorem paperLiteralCometric_dx_dx :
    paperLiteralCometric.eval dxForm dxForm = (2⁻¹ : ℝ) • normSqCoord := by
  ext z; rw [CotangentNondegenerateMetric.eval_apply, paperLiteralCometric_apply,
    dxForm_tangentX, dxForm_tangentY]
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, normSqCoord_apply]; ring

/-- `paperLiteralCometric.eval dyForm dyForm = -(1/2) |z|²`. -/
@[simp] theorem paperLiteralCometric_dy_dy :
    paperLiteralCometric.eval dyForm dyForm = (-1 : ℝ) • ((2⁻¹ : ℝ) • normSqCoord) := by
  ext z; rw [CotangentNondegenerateMetric.eval_apply, paperLiteralCometric_apply,
    dyForm_tangentX, dyForm_tangentY]
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, normSqCoord_apply]; ring

/-- `paperLiteralCometric.eval dxForm dyForm = 0`. -/
@[simp] theorem paperLiteralCometric_dx_dy : paperLiteralCometric.eval dxForm dyForm = 0 := by
  ext z; rw [CotangentNondegenerateMetric.eval_apply, paperLiteralCometric_apply,
    dxForm_tangentX, dxForm_tangentY, dyForm_tangentX, dyForm_tangentY]; simp

/-- `paperLiteralCometric.eval dyForm dxForm = 0`. -/
@[simp] theorem paperLiteralCometric_dy_dx : paperLiteralCometric.eval dyForm dxForm = 0 := by
  rw [CotangentNondegenerateMetric.eval_comm, paperLiteralCometric_dx_dy]

/-- `paperLiteralCometric` matches `main.tex:544`: `g*(dz, dz) = |z|²`. -/
theorem complexifiedCometric_paperLiteralCometric_dz_dz (z : PuncturedPlane) :
    complexifiedCometric paperLiteralCometric dxForm dyForm dxForm dyForm z =
      (Complex.normSq z.1 : ℂ) := by
  apply Complex.ext
  · simp [complexifiedCometric_def]; ring
  · simp [complexifiedCometric_def]

/-- `paperLiteralCometric` matches `main.tex:544`: `g*(dz̄, dz̄) = |z|²`. -/
theorem complexifiedCometric_paperLiteralCometric_dzBar_dzBar (z : PuncturedPlane) :
    complexifiedCometric paperLiteralCometric dxForm (-dyForm) dxForm (-dyForm) z =
      (Complex.normSq z.1 : ℂ) := by
  apply Complex.ext
  · simp [complexifiedCometric_def, cometric_eval_neg_left, cometric_eval_neg_right]; ring
  · simp [complexifiedCometric_def, cometric_eval_neg_left, cometric_eval_neg_right]

/-- `paperLiteralCometric` matches `main.tex:545`: `g*(dz, dz̄) = 0`. -/
theorem complexifiedCometric_paperLiteralCometric_dz_dzBar (z : PuncturedPlane) :
    complexifiedCometric paperLiteralCometric dxForm dyForm dxForm (-dyForm) z = 0 := by
  apply Complex.ext <;> simp [complexifiedCometric_def, cometric_eval_neg_right]

/-- `paperLiteralCometric` differs from the true dual metric `puncturedPlaneMetric.cometric`. -/
theorem paperLiteralCometric_ne_puncturedPlaneMetric_cometric :
    paperLiteralCometric ≠ puncturedPlaneMetric.cometric := by
  intro heq
  have h := congrArg (fun g : CotangentNondegenerateMetric 𝓘(ℝ, ℂ) PuncturedPlane ↦
    g.eval dyForm dyForm ⟨1, one_ne_zero⟩) heq
  simp only [paperLiteralCometric_dy_dy, puncturedPlaneMetric_cometric_dy_dy,
    ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, normSqCoord_apply,
    invNormSqCoord_apply, Complex.normSq_one, inv_one] at h
  norm_num at h

/-- `paperLiteralCometric` is indefinite (Lorentzian): positive on `dx`, negative on `dy`. -/
theorem paperLiteralCometric_indefinite (z : PuncturedPlane) :
    0 < paperLiteralCometric.eval dxForm dxForm z ∧
      paperLiteralCometric.eval dyForm dyForm z < 0 := by
  have hpos := normSq_pos_puncturedPlane z
  simp only [paperLiteralCometric_dx_dx, paperLiteralCometric_dy_dy, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, normSqCoord_apply]
  exact ⟨by positivity, by nlinarith⟩

/-- Exact Riemann-Poisson classification for `paperLiteralCometric`:
`(ℂ*, {·,·}_φ, g*_lit)` is Riemann-Poisson iff `φ(z) = c |z|²` for some `c : ℝ`
(explaining the algebraic origin of Proposition 5.1, and noting `c = 0` is also a solution). -/
theorem isRiemannPoisson_paperLiteralCometric_iff (φ : C^∞⟮𝓘(ℝ, ℂ), PuncturedPlane; ℝ⟯) :
    IsRiemannPoisson (isPoissonBracket_puncturedPlaneBracket φ) paperLiteralCometric ↔
      ∃ c : ℝ, ∀ z : PuncturedPlane, φ z = c * Complex.normSq z.1 := by
  rw [isRiemannPoisson_diagCometric_iff φ paperLiteralCometric ((2⁻¹ : ℝ) • normSqCoord)
    (-1) (Or.inr rfl)
    (fun z ↦ by
      simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, normSqCoord_apply]
      exact mul_ne_zero (by norm_num) (normSq_pos_puncturedPlane z).ne')
    paperLiteralCometric_dx_dx paperLiteralCometric_dy_dy paperLiteralCometric_dx_dy]
  constructor
  · rintro ⟨c, hc⟩; refine ⟨c * 2⁻¹, fun z ↦ ?_⟩
    simpa only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, normSqCoord_apply,
      mul_assoc] using hc z
  · rintro ⟨c, hc⟩; refine ⟨2 * c, fun z ↦ ?_⟩
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, normSqCoord_apply]
    linarith [hc z]

/-! ### 5. Poisson Vector Fields on $\mathbb{C}^*$ (`main.tex:592-604`) -/

/-- The punctured complex plane `ℂ*` embedded in `Fin 1 → ℂ`. -/
def puncturedPlaneFin1 : Set (Fin 1 → ℂ) := {z : Fin 1 → ℂ | z 0 ≠ 0}

/-- Membership characterization for `puncturedPlaneFin1`. -/
@[simp] theorem mem_puncturedPlaneFin1_iff (z : Fin 1 → ℂ) :
    z ∈ puncturedPlaneFin1 ↔ z 0 ≠ 0 := by rfl

/-- `puncturedPlaneFin1` is open in `Fin 1 → ℂ`. -/
theorem isOpen_puncturedPlaneFin1 : IsOpen puncturedPlaneFin1 :=
  isOpen_ne.preimage (continuous_apply 0)

/-- `puncturedPlaneFin1` is connected in `Fin 1 → ℂ`. -/
theorem isConnected_puncturedPlaneFin1 : IsConnected puncturedPlaneFin1 := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  let e : ℂ → Fin 1 → ℂ := fun w _ ↦ w
  have himg : e '' ({0}ᶜ : Set ℂ) = puncturedPlaneFin1 := by
    ext z; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
      mem_puncturedPlaneFin1_iff]
    exact ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ hw,
      fun hz ↦ ⟨z 0, hz, funext fun i ↦ by rw [Subsingleton.elim i 0]⟩⟩
  rw [← himg]
  exact (isConnected_compl_singleton_of_one_lt_rank hr 0).image e
    (continuous_pi fun _ ↦ continuous_id).continuousOn

private lemma exists_const_of_wirtinger_zero {f : (Fin 1 → ℂ) → ℂ}
    (hdiff : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ f z)
    (hdel : ∀ z ∈ puncturedPlaneFin1, wirtingerDel f 0 z = 0)
    (hdelBar : ∀ z ∈ puncturedPlaneFin1, wirtingerDelBar f 0 z = 0) :
    ∃ k : ℂ, ∀ z ∈ puncturedPlaneFin1, f z = k := by
  refine isOpen_puncturedPlaneFin1.exists_is_const_of_fderiv_eq_zero
    isConnected_puncturedPlaneFin1.isPreconnected
    (fun z hz ↦ (hdiff z hz).differentiableWithinAt) fun z hz ↦ ?_
  have hd1 := hdel z hz; have hd2 := hdelBar z hz
  rw [wirtingerDel_def] at hd1; rw [wirtingerDelBar_def] at hd2
  have hsub := (mul_eq_zero.mp hd1).resolve_left (by norm_num : (2 : ℂ)⁻¹ ≠ 0)
  have hadd := (mul_eq_zero.mp hd2).resolve_left (by norm_num : (2 : ℂ)⁻¹ ≠ 0)
  have h1 : fderiv ℝ f z (Pi.single (0 : Fin 1) (1 : ℂ)) = 0 :=
    (mul_eq_zero.mp (show (2 : ℂ) * fderiv ℝ f z (Pi.single (0 : Fin 1) (1 : ℂ)) = 0 by
      linear_combination hsub + hadd)).resolve_left (by norm_num)
  have hI : fderiv ℝ f z (Pi.single (0 : Fin 1) Complex.I) = 0 :=
    (mul_eq_zero.mp (show (2 * Complex.I) * fderiv ℝ f z (Pi.single (0 : Fin 1) Complex.I) = 0 by
      linear_combination hadd - hsub)).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  ext v
  have hv : v = (v 0).re • (Pi.single (0 : Fin 1) (1 : ℂ) : Fin 1 → ℂ) +
      (v 0).im • (Pi.single (0 : Fin 1) Complex.I : Fin 1 → ℂ) := by
    ext i; obtain rfl := Subsingleton.elim i 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
    exact (Complex.re_add_im (v 0)).symm
  rw [hv, map_add, map_smul, map_smul, h1, hI]; simp

private lemma differentiableAt_coord0 (z : Fin 1 → ℂ) :
    DifferentiableAt ℝ (fun w : Fin 1 → ℂ ↦ w 0) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).differentiableAt

private lemma differentiableAt_conj_coord0 (z : Fin 1 → ℂ) :
    DifferentiableAt ℝ (fun w : Fin 1 → ℂ ↦ star (w 0)) z :=
  Complex.conjCLE.differentiableAt.comp z (differentiableAt_coord0 z)

private lemma differentiableAt_div_real1 {f g : (Fin 1 → ℂ) → ℂ} {z : Fin 1 → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ f w / g w) z := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (g w)⁻¹) z :=
    (((hasDerivAt_inv hg0).hasFDerivAt.restrictScalars ℝ).comp z hg.hasFDerivAt).differentiableAt
  simpa [div_eq_mul_inv] using hf.fun_mul hinv

private lemma poisson_hol_iff_del_zero {P : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ}
    {a : (Fin 1 → ℂ) → ℂ}
    (hP_diff : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ (fun w ↦ P w 0 0) z)
    (hP_ne : ∀ z ∈ puncturedPlaneFin1, P z 0 0 ≠ 0)
    (ha : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ a z) :
    IsPoissonSplitVecField (fun w ↦ ![a w]) (fun _ ↦ 0) P puncturedPlaneFin1 ↔
      ∀ z ∈ puncturedPlaneFin1, wirtingerDel (fun w ↦ a w / P w 0 0) 0 z = 0 := by
  rw [theorem_3_2_dim_one hP_diff hP_ne (fun z hz ↦ by simpa using ha z hz)
    (fun _ _ ↦ differentiableAt_const 0), satisfiesPaperEq35_iff]
  constructor
  · intro h z hz; simpa [wirtingerDelBar_const] using h z hz 0 0
  · intro h z hz j k; obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    simpa [wirtingerDelBar_const] using h z hz

private lemma poisson_anti_iff_delBar_zero {P : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ}
    {b : (Fin 1 → ℂ) → ℂ}
    (hP_diff : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ (fun w ↦ P w 0 0) z)
    (hP_ne : ∀ z ∈ puncturedPlaneFin1, P z 0 0 ≠ 0)
    (hb : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ b z) :
    IsPoissonSplitVecField (fun _ ↦ 0) (fun w ↦ ![b w]) P puncturedPlaneFin1 ↔
      ∀ z ∈ puncturedPlaneFin1, wirtingerDelBar (fun w ↦ b w / P w 0 0) 0 z = 0 := by
  rw [theorem_3_2_dim_one hP_diff hP_ne (fun _ _ ↦ differentiableAt_const 0)
    (fun z hz ↦ by simpa using hb z hz), satisfiesPaperEq35_iff]
  constructor
  · intro h z hz; simpa [wirtingerDel_const] using h z hz 0 0
  · intro h z hz j k; obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    simpa [wirtingerDel_const] using h z hz

/-- The paper's $(1,1)$-bivector `π(z) = c |z|² ∂_z ∧ ∂_{z̄}` on `Fin 1 → ℂ`. -/
def paperBivector (c : ℂ) (z : Fin 1 → ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ c * (z 0 * star (z 0))

/-- Entrywise formula for `paperBivector`. -/
@[simp] theorem paperBivector_apply (c : ℂ) (z : Fin 1 → ℂ) (j k : Fin 1) :
    paperBivector c z j k = c * (z 0 * star (z 0)) := by rfl

/-- The true Riemann-Poisson $(1,1)$-bivector `π(z) = (c / |z|²) ∂_z ∧ ∂_{z̄}` on `Fin 1 → ℂ`. -/
def trueRPBivector (c : ℂ) (z : Fin 1 → ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ c / (z 0 * star (z 0))

/-- Entrywise formula for `trueRPBivector`. -/
@[simp] theorem trueRPBivector_apply (c : ℂ) (z : Fin 1 → ℂ) (j k : Fin 1) :
    trueRPBivector c z j k = c / (z 0 * star (z 0)) := by rfl

private lemma paperBivector_diff (c : ℂ) (z : Fin 1 → ℂ) :
    DifferentiableAt ℝ (fun w ↦ paperBivector c w 0 0) z :=
  ((differentiableAt_coord0 z).fun_mul (differentiableAt_conj_coord0 z)).const_mul c

private lemma trueRPBivector_diff (c : ℂ) {z : Fin 1 → ℂ} (hz : z ∈ puncturedPlaneFin1) :
    DifferentiableAt ℝ (fun w ↦ trueRPBivector c w 0 0) z :=
  differentiableAt_div_real1 (differentiableAt_const c)
    ((differentiableAt_coord0 z).fun_mul (differentiableAt_conj_coord0 z))
    (mul_ne_zero hz (star_ne_zero.mpr hz))

/-- **Section 5 holomorphic Poisson vector fields (`main.tex:602`)**: for `π = c |z|² ∂_z ∧ ∂_{z̄}`
(`c ≠ 0`), a holomorphic vector field `X = a(z) ∂_z` on `ℂ*` is a Poisson vector field iff
`a(z) = k z` for some `k : ℂ`. -/
theorem isPoissonSplitVecField_paperBivector_holomorphic_iff {c : ℂ} (hc : c ≠ 0)
    {a : (Fin 1 → ℂ) → ℂ} (ha : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℂ a z) :
    IsPoissonSplitVecField (fun w ↦ ![a w]) (fun _ ↦ 0) (paperBivector c) puncturedPlaneFin1 ↔
      ∃ k : ℂ, ∀ z ∈ puncturedPlaneFin1, a z = k * z 0 := by
  have haR : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ a z := fun z hz ↦
    (ha z hz).restrictScalars ℝ
  rw [poisson_hol_iff_del_zero (fun z _ ↦ paperBivector_diff c z)
    (fun z hz ↦ mul_ne_zero hc (mul_ne_zero hz (star_ne_zero.mpr hz))) haR]
  constructor
  · intro heq
    let g : (Fin 1 → ℂ) → ℂ := fun w ↦ a w / w 0
    have hgD : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ g z := fun z hz ↦
      differentiableAt_div_real1 (haR z hz) (differentiableAt_coord0 z) hz
    have hgB : ∀ z ∈ puncturedPlaneFin1, wirtingerDelBar g 0 z = 0 := fun z hz ↦ by
      rw [wirtingerDelBar_div (haR z hz) (differentiableAt_coord0 z) hz,
        wirtingerDelBar_eq_zero_of_differentiableAt (ha z hz), wirtingerDelBar_coord]; simp
    have hgA : ∀ z ∈ puncturedPlaneFin1, wirtingerDel g 0 z = 0 := fun z hz ↦ by
      have h0 := heq z hz; simp only [paperBivector_apply] at h0
      have hfact : (fun w : Fin 1 → ℂ ↦ a w / (c * (w 0 * star (w 0)))) =
          fun w ↦ g w / (c * star (w 0)) := funext fun w ↦ by simp only [g]; ring
      have hcs : c * star (z 0) ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hz)
      rw [hfact, wirtingerDel_div (hgD z hz) ((differentiableAt_conj_coord0 z).const_mul c) hcs,
        wirtingerDel_smul, wirtingerDel_conj_coord] at h0
      simp only [mul_zero, sub_zero, div_eq_zero_iff] at h0
      exact (mul_eq_zero.mp (h0.resolve_right (pow_ne_zero 2 hcs))).resolve_right hcs
    obtain ⟨k, hk⟩ := exists_const_of_wirtinger_zero hgD hgA hgB
    exact ⟨k, fun z hz ↦ (div_eq_iff hz).mp (hk z hz)⟩
  · rintro ⟨k, hk⟩ z hz
    have hev : (fun w : Fin 1 → ℂ ↦ a w / paperBivector c w 0 0) =ᶠ[𝓝 z]
        fun w ↦ (k / c) / star (w 0) := by
      filter_upwards [isOpen_puncturedPlaneFin1.mem_nhds hz] with w hw
      have hw' : w 0 ≠ 0 := hw
      simp only [paperBivector_apply, hk w hw]; field_simp [hc, hw', star_ne_zero.mpr hw']
    rw [wirtingerDel_congr_of_eventuallyEq hev,
      wirtingerDel_div (differentiableAt_const _) (differentiableAt_conj_coord0 z)
        (star_ne_zero.mpr hz), wirtingerDel_const, wirtingerDel_conj_coord]; simp

/-- **Section 5 antiholomorphic Poisson vector fields (`main.tex:604`)**: for
`π = c |z|² ∂_z ∧ ∂_{z̄}` (`c ≠ 0`), an antiholomorphic vector field `X = b(z) ∂_{z̄}` on `ℂ*` is a
Poisson vector field iff `b(z) = k z̄` for some `k : ℂ`. -/
theorem isPoissonSplitVecField_paperBivector_antiholomorphic_iff {c : ℂ} (hc : c ≠ 0)
    {b : (Fin 1 → ℂ) → ℂ} (hb_diff : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ b z)
    (hb_anti : ∀ z ∈ puncturedPlaneFin1, wirtingerDel b 0 z = 0) :
    IsPoissonSplitVecField (fun _ ↦ 0) (fun w ↦ ![b w]) (paperBivector c) puncturedPlaneFin1 ↔
      ∃ k : ℂ, ∀ z ∈ puncturedPlaneFin1, b z = k * star (z 0) := by
  rw [poisson_anti_iff_delBar_zero (fun z _ ↦ paperBivector_diff c z)
    (fun z hz ↦ mul_ne_zero hc (mul_ne_zero hz (star_ne_zero.mpr hz))) hb_diff]
  constructor
  · intro heq
    let g : (Fin 1 → ℂ) → ℂ := fun w ↦ b w / star (w 0)
    have hgD : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ g z := fun z hz ↦
      differentiableAt_div_real1 (hb_diff z hz) (differentiableAt_conj_coord0 z)
        (star_ne_zero.mpr hz)
    have hgA : ∀ z ∈ puncturedPlaneFin1, wirtingerDel g 0 z = 0 := fun z hz ↦ by
      rw [wirtingerDel_div (hb_diff z hz) (differentiableAt_conj_coord0 z) (star_ne_zero.mpr hz),
        hb_anti z hz, wirtingerDel_conj_coord]; simp
    have hgB : ∀ z ∈ puncturedPlaneFin1, wirtingerDelBar g 0 z = 0 := fun z hz ↦ by
      have h0 := heq z hz; simp only [paperBivector_apply] at h0
      have hfact : (fun w : Fin 1 → ℂ ↦ b w / (c * (w 0 * star (w 0)))) =
          fun w ↦ g w / (c * w 0) := funext fun w ↦ by simp only [g]; ring
      have hcz : c * z 0 ≠ 0 := mul_ne_zero hc hz
      rw [hfact, wirtingerDelBar_div (hgD z hz) ((differentiableAt_coord0 z).const_mul c) hcz,
        wirtingerDelBar_smul, wirtingerDelBar_coord] at h0
      simp only [mul_zero, sub_zero, div_eq_zero_iff] at h0
      exact (mul_eq_zero.mp (h0.resolve_right (pow_ne_zero 2 hcz))).resolve_right hcz
    obtain ⟨k, hk⟩ := exists_const_of_wirtinger_zero hgD hgA hgB
    exact ⟨k, fun z hz ↦ (div_eq_iff (star_ne_zero.mpr hz)).mp (hk z hz)⟩
  · rintro ⟨k, hk⟩ z hz
    have hev : (fun w : Fin 1 → ℂ ↦ b w / paperBivector c w 0 0) =ᶠ[𝓝 z]
        fun w ↦ (k / c) / w 0 := by
      filter_upwards [isOpen_puncturedPlaneFin1.mem_nhds hz] with w hw
      have hw' : w 0 ≠ 0 := hw
      simp only [paperBivector_apply, hk w hw]; field_simp [hc, hw', star_ne_zero.mpr hw']
    rw [wirtingerDelBar_congr_of_eventuallyEq hev,
      wirtingerDelBar_div (differentiableAt_const _) (differentiableAt_coord0 z) hz,
      wirtingerDelBar_const, wirtingerDelBar_coord]; simp

/-- **Holomorphic Poisson vector fields for the true Riemann-Poisson bivector `π = (c/|z|²)
∂_z ∧ ∂_{z̄}` (`c ≠ 0`)**: a holomorphic vector field `X = a(z) ∂_z` on `ℂ*` is Poisson iff
`a(z) = k / z` for some `k : ℂ`. -/
theorem isPoissonSplitVecField_trueRPBivector_holomorphic_iff {c : ℂ} (hc : c ≠ 0)
    {a : (Fin 1 → ℂ) → ℂ} (ha : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℂ a z) :
    IsPoissonSplitVecField (fun w ↦ ![a w]) (fun _ ↦ 0) (trueRPBivector c) puncturedPlaneFin1 ↔
      ∃ k : ℂ, ∀ z ∈ puncturedPlaneFin1, a z = k / z 0 := by
  have haR : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ a z := fun z hz ↦
    (ha z hz).restrictScalars ℝ
  rw [poisson_hol_iff_del_zero (fun z hz ↦ trueRPBivector_diff c hz)
    (fun z hz ↦ div_ne_zero hc (mul_ne_zero hz (star_ne_zero.mpr hz))) haR]
  constructor
  · intro heq
    let g : (Fin 1 → ℂ) → ℂ := fun w ↦ a w * w 0
    have hgD : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ g z := fun z hz ↦
      (haR z hz).fun_mul (differentiableAt_coord0 z)
    have hgB : ∀ z ∈ puncturedPlaneFin1, wirtingerDelBar g 0 z = 0 := fun z hz ↦ by
      rw [wirtingerDelBar_mul (haR z hz) (differentiableAt_coord0 z),
        wirtingerDelBar_eq_zero_of_differentiableAt (ha z hz), wirtingerDelBar_coord]; simp
    have hgA : ∀ z ∈ puncturedPlaneFin1, wirtingerDel g 0 z = 0 := fun z hz ↦ by
      have h0 := heq z hz; simp only [trueRPBivector_apply] at h0
      have hfact : (fun w : Fin 1 → ℂ ↦ a w / (c / (w 0 * star (w 0)))) =
          fun w ↦ (c⁻¹ * star (w 0)) * g w := funext fun w ↦ by
        simp only [g, div_div_eq_mul_div]; ring
      rw [hfact, wirtingerDel_mul ((differentiableAt_conj_coord0 z).const_mul c⁻¹) (hgD z hz),
        wirtingerDel_smul, wirtingerDel_conj_coord] at h0
      simp only [mul_zero, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (inv_ne_zero hc) (star_ne_zero.mpr hz))
    obtain ⟨k, hk⟩ := exists_const_of_wirtinger_zero hgD hgA hgB
    exact ⟨k, fun z hz ↦ eq_div_of_mul_eq hz (hk z hz)⟩
  · rintro ⟨k, hk⟩ z hz
    have hev : (fun w : Fin 1 → ℂ ↦ a w / trueRPBivector c w 0 0) =ᶠ[𝓝 z]
        fun w ↦ (k / c) * star (w 0) := by
      filter_upwards [isOpen_puncturedPlaneFin1.mem_nhds hz] with w hw
      have hw' : w 0 ≠ 0 := hw
      simp only [trueRPBivector_apply, hk w hw]; field_simp [hc, hw', star_ne_zero.mpr hw']
    rw [wirtingerDel_congr_of_eventuallyEq hev, wirtingerDel_smul, wirtingerDel_conj_coord,
      mul_zero]

/-- **Antiholomorphic Poisson vector fields for the true Riemann-Poisson bivector `π = (c/|z|²)
∂_z ∧ ∂_{z̄}` (`c ≠ 0`)**: an antiholomorphic vector field `X = b(z) ∂_{z̄}` on `ℂ*` is Poisson iff
`b(z) = k / z̄` for some `k : ℂ`. -/
theorem isPoissonSplitVecField_trueRPBivector_antiholomorphic_iff {c : ℂ} (hc : c ≠ 0)
    {b : (Fin 1 → ℂ) → ℂ} (hb_diff : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ b z)
    (hb_anti : ∀ z ∈ puncturedPlaneFin1, wirtingerDel b 0 z = 0) :
    IsPoissonSplitVecField (fun _ ↦ 0) (fun w ↦ ![b w]) (trueRPBivector c) puncturedPlaneFin1 ↔
      ∃ k : ℂ, ∀ z ∈ puncturedPlaneFin1, b z = k / star (z 0) := by
  rw [poisson_anti_iff_delBar_zero (fun z hz ↦ trueRPBivector_diff c hz)
    (fun z hz ↦ div_ne_zero hc (mul_ne_zero hz (star_ne_zero.mpr hz))) hb_diff]
  constructor
  · intro heq
    let g : (Fin 1 → ℂ) → ℂ := fun w ↦ b w * star (w 0)
    have hgD : ∀ z ∈ puncturedPlaneFin1, DifferentiableAt ℝ g z := fun z hz ↦
      (hb_diff z hz).fun_mul (differentiableAt_conj_coord0 z)
    have hgA : ∀ z ∈ puncturedPlaneFin1, wirtingerDel g 0 z = 0 := fun z hz ↦ by
      rw [wirtingerDel_mul (hb_diff z hz) (differentiableAt_conj_coord0 z),
        hb_anti z hz, wirtingerDel_conj_coord]; simp
    have hgB : ∀ z ∈ puncturedPlaneFin1, wirtingerDelBar g 0 z = 0 := fun z hz ↦ by
      have h0 := heq z hz; simp only [trueRPBivector_apply] at h0
      have hfact : (fun w : Fin 1 → ℂ ↦ b w / (c / (w 0 * star (w 0)))) =
          fun w ↦ (c⁻¹ * w 0) * g w := funext fun w ↦ by
        simp only [g, div_div_eq_mul_div]; ring
      rw [hfact, wirtingerDelBar_mul ((differentiableAt_coord0 z).const_mul c⁻¹) (hgD z hz),
        wirtingerDelBar_smul, wirtingerDelBar_coord] at h0
      simp only [mul_zero, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (inv_ne_zero hc) hz)
    obtain ⟨k, hk⟩ := exists_const_of_wirtinger_zero hgD hgA hgB
    exact ⟨k, fun z hz ↦ eq_div_of_mul_eq (star_ne_zero.mpr hz) (hk z hz)⟩
  · rintro ⟨k, hk⟩ z hz
    have hev : (fun w : Fin 1 → ℂ ↦ b w / trueRPBivector c w 0 0) =ᶠ[𝓝 z]
        fun w ↦ (k / c) * w 0 := by
      filter_upwards [isOpen_puncturedPlaneFin1.mem_nhds hz] with w hw
      have hw' : w 0 ≠ 0 := hw
      simp only [trueRPBivector_apply, hk w hw]; field_simp [hc, hw', star_ne_zero.mpr hw']
    rw [wirtingerDelBar_congr_of_eventuallyEq hev, wirtingerDelBar_smul, wirtingerDelBar_coord,
      mul_zero]

end Papers.arxiv_2307_12739
