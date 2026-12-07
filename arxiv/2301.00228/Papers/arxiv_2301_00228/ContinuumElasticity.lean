module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Schlüter, Henning Müller, Sikang Yan, Erik Faust, Ralf Müller, "A Lattice Boltzmann
Method for Elastic Solids Under Plane Strain Deformation", arXiv:2301.00228 (v1),
https://arxiv.org/abs/2301.00228v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_00228.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Continuum Plane Strain Elastodynamics and Wave-Equation Decomposition

Continuum plane strain linear elastodynamics on `EuclideanSpace ℝ (Fin 2)` over `t : ℝ`,
corresponding to Section 2 of Schlüter, Müller, Yan, Faust, and Müller (`arXiv:2301.00228v1`).
Real planar operators from `Papers.arxiv_2301_00228.Defs` are bridged to
`PaperLib.Analysis.PlanarElasticScattering` and `PaperLib.NumericalAnalysis.LatticeBoltzmann`,
establishing equivalence of Cauchy's equation of motion, the Navier–Cauchy equation, and its
wave-speed form, as well as the decoupled scalar wave equations for dilatation and rotation.
-/

public section

namespace Papers.arxiv_2301_00228

open Elasticity PaperLib.NumericalAnalysis.LatticeBoltzmann Filter InnerProductSpace Matrix
open scoped ContDiff Topology

/-! ### 1. Real Planar Differential and Constitutive Operators -/

section RealPlanarOperators

/-- Definitional unfolding of `realPartial`. -/
theorem realPartial_def (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : realPartial j f x = fderiv ℝ f x (planarBasis j) := rfl
/-- Evaluating `realPartial j f x` from a Fréchet derivative witness `HasFDerivAt f f' x`. -/
theorem hasFDerivAt_realPartial {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f f' x) (j : Fin 2) : realPartial j f x = f' (planarBasis j) := by
  rw [realPartial_def, hf.fderiv]
/-- Bridge connecting `Elasticity.planarPartial` on `fun y ↦ (f y : ℂ)` to `realPartial`. -/
@[simp]
theorem planarPartial_ofReal (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun y ↦ (f y : ℂ)) x = (realPartial j f x : ℂ) := by
  rw [planarPartial_def, realPartial_def]
  match Classical.em (DifferentiableAt ℝ f x) with
  | Or.inl hf =>
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    change fderiv ℝ ((Complex.ofRealCLM : ℝ → ℂ) ∘ f) x (planarBasis j) = _; rw [h]; rfl
  | Or.inr hnf =>
    have hnd : ¬ DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := fun hc ↦
      hnf (Complex.reCLM.differentiableAt.comp x hc)
    rw [fderiv_zero_of_not_differentiableAt hnf, fderiv_zero_of_not_differentiableAt hnd]; simp
/-- Bridge connecting `realPartial` to `NumericalAnalysis.LatticeBoltzmann.coordPartial`. -/
theorem realPartial_eq_coordPartial (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : realPartial j f x = coordPartial f j x := by
  rw [realPartial_def, coordPartial_def, planarBasis_def]
/-- Complexification preserves `DifferentiableAt` for a real scalar field. -/
theorem differentiableAt_ofReal_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x ↔ DifferentiableAt ℝ f x :=
  ⟨fun h ↦ Complex.reCLM.differentiableAt.comp x h,
    fun h ↦ Complex.ofRealCLM.differentiableAt.comp x h⟩
/-- Complexification preserves `ContDiffAt` for a real scalar field. -/
theorem contDiffAt_ofReal_iff {n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    ContDiffAt ℝ n (fun y ↦ (f y : ℂ)) x ↔ ContDiffAt ℝ n f x :=
  ⟨fun h ↦ Complex.reCLM.contDiff.contDiffAt.comp x h,
    fun h ↦ Complex.ofRealCLM.contDiff.contDiffAt.comp x h⟩
private lemma contDiffAt_realCoord {n : ℕ∞ω}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ n u x) (i : Fin 2) :
    ContDiffAt ℝ n (fun y ↦ u y i) x :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp x hu
/-- Pointwise `realToComplexVec` preserves `ContDiffAt`. -/
theorem contDiffAt_realToComplexVec {n : ℕ∞ω}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y ↦ realToComplexVec (u y)) x := by
  have heq : (fun y ↦ realToComplexVec (u y)) =
      fun y ↦ (u y 0 : ℂ) • planarVecMk 1 0 + (u y 1 : ℂ) • planarVecMk 0 1 := by
    ext y i; fin_cases i <;> simp
  rw [heq]
  exact ((contDiffAt_ofReal_iff.mpr (contDiffAt_realCoord hu 0)).smul contDiffAt_const).add
    ((contDiffAt_ofReal_iff.mpr (contDiffAt_realCoord hu 1)).smul contDiffAt_const)
private lemma realPartial_binop (j : Fin 2) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (op : ℝ → ℝ → ℝ) (cop : ℂ → ℂ → ℂ)
    (hcop : ∀ a b : ℝ, ((op a b : ℝ) : ℂ) = cop a b)
    (hplan : planarPartial j (fun y ↦ cop (f y) (g y)) x =
      cop (planarPartial j (fun y ↦ (f y : ℂ)) x) (planarPartial j (fun y ↦ (g y : ℂ)) x)) :
    realPartial j (fun y ↦ op (f y) (g y)) x = op (realPartial j f x) (realPartial j g x) := by
  apply Complex.ofReal_injective
  have heq : (fun y ↦ cop (f y) (g y)) = fun y ↦ ((op (f y) (g y) : ℝ) : ℂ) :=
    funext fun y ↦ (hcop (f y) (g y)).symm
  rw [heq, planarPartial_ofReal] at hplan; simpa [planarPartial_ofReal, hcop] using hplan
/-- Constant scalar multiplication commutes with `realPartial`. -/
@[simp]
theorem realPartial_const_mul (j : Fin 2) (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : realPartial j (fun y ↦ c * f y) x = c * realPartial j f x := by
  apply Complex.ofReal_injective
  have h := planarPartial_const_mul j (c : ℂ) (fun y ↦ (f y : ℂ)) x
  have heq : (fun y ↦ (c : ℂ) * (f y : ℂ)) = fun y ↦ ((c * f y : ℝ) : ℂ) :=
    funext fun y ↦ by push_cast; rfl
  rw [heq, planarPartial_ofReal, planarPartial_ofReal] at h
  push_cast
  exact h
/-- Additivity of `realPartial` at a point of differentiability. -/
theorem realPartial_add (j : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    realPartial j (fun y ↦ f y + g y) x = realPartial j f x + realPartial j g x :=
  realPartial_binop j f g x (· + ·) (· + ·) (fun _ _ ↦ by push_cast; rfl)
    (planarPartial_add j (differentiableAt_ofReal_iff.mpr hf) (differentiableAt_ofReal_iff.mpr hg))
/-- Subtractivity of `realPartial` at a point of differentiability. -/
theorem realPartial_sub (j : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    realPartial j (fun y ↦ f y - g y) x = realPartial j f x - realPartial j g x :=
  realPartial_binop j f g x (· - ·) (· - ·) (fun _ _ ↦ by push_cast; rfl)
    (planarPartial_sub j (differentiableAt_ofReal_iff.mpr hf) (differentiableAt_ofReal_iff.mpr hg))
/-- Symmetry of mixed second partial derivatives `∂_0 ∂_1 f = ∂_1 ∂_0 f` at a $C^2$ point. -/
theorem contDiffAt_realPartial_comm {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    realPartial 0 (realPartial 1 f) x = realPartial 1 (realPartial 0 f) x := by
  apply Complex.ofReal_injective
  simpa [funext (planarPartial_ofReal 0 f), funext (planarPartial_ofReal 1 f)] using
    (contDiffAt_ofReal_iff.mpr hf).planarPartial_comm
/-- First coordinate partial derivatives of a $C^2$ scalar field are differentiable. -/
theorem contDiffAt_differentiableAt_realPartial {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (j : Fin 2) :
    DifferentiableAt ℝ (realPartial j f) x := by
  have h := (contDiffAt_ofReal_iff.mpr hf).differentiableAt_planarPartial j
  rw [funext (planarPartial_ofReal j f)] at h; exact differentiableAt_ofReal_iff.mp h

/-- Definitional unfolding of `realGrad`. -/
theorem realGrad_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realGrad f x = planarRealVecMk (realPartial 0 f x) (realPartial 1 f x) := rfl
/-- Coordinate evaluation of `realGrad`. -/
@[simp, grind =]
theorem realGrad_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : realGrad f x i = realPartial i f x := by fin_cases i <;> rfl
/-- Bridge connecting `realGrad` to `Elasticity.planarGrad`. -/
@[simp, grind =]
theorem realToComplexVec_realGrad (f : EuclideanSpace ℝ (Fin 2) →
    ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realToComplexVec (realGrad f x) = planarGrad (fun y ↦ (f y : ℂ)) x := by
  apply euclideanFinTwo_ext <;> simp [planarGrad_apply]
/-- Bridge connecting `realGrad` to `NumericalAnalysis.LatticeBoltzmann.spatialGrad`. -/
theorem realGrad_eq_spatialGrad (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realGrad f x = spatialGrad f x := by
  apply euclideanRealFinTwo_ext <;> simp [spatialGrad_apply, realPartial_eq_coordPartial]

/-- Definitional unfolding of `realRotGrad`. -/
theorem realRotGrad_def (psi : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realRotGrad psi x = planarRealVecMk (realPartial 1 psi x) (-realPartial 0 psi x) := rfl
/-- Zeroth coordinate of `realRotGrad`. -/
@[simp, grind =]
theorem realRotGrad_zero_apply (psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : realRotGrad psi x 0 = realPartial 1 psi x := rfl
/-- First coordinate of `realRotGrad`. -/
@[simp, grind =]
theorem realRotGrad_one_apply (psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : realRotGrad psi x 1 = -realPartial 0 psi x := rfl
/-- Bridge connecting `realRotGrad` to `Elasticity.planarRotGrad`. -/
@[simp, grind =]
theorem realToComplexVec_realRotGrad (psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    realToComplexVec (realRotGrad psi x) = planarRotGrad (fun y ↦ (psi y : ℂ)) x := by
  apply euclideanFinTwo_ext <;> simp

/-- Definitional unfolding of `realDiv`. -/
theorem realDiv_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    realDiv u x = realPartial 0 (fun y ↦ u y 0) x + realPartial 1 (fun y ↦ u y 1) x := rfl
/-- Bridge connecting `realDiv` to `Elasticity.planarDiv`. -/
@[simp]
theorem planarDiv_realToComplexVec (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (fun y ↦ realToComplexVec (u y)) x = (realDiv u x : ℂ) := by
  rw [planarDiv_def, realDiv_def]
  change planarPartial 0 (fun y ↦ (u y 0 : ℂ)) x + planarPartial 1 (fun y ↦ (u y 1 : ℂ)) x = _
  rw [planarPartial_ofReal, planarPartial_ofReal]; push_cast; rfl
/-- Bridge connecting `realDiv` to `NumericalAnalysis.LatticeBoltzmann.spatialDiv`. -/
theorem realDiv_eq_spatialDiv (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : realDiv u x = spatialDiv u x := by
  rw [realDiv_def, spatialDiv_def, Fin.sum_univ_two, realPartial_eq_coordPartial,
    realPartial_eq_coordPartial]

/-- Definitional unfolding of `realCurl`. -/
theorem realCurl_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    realCurl u x = realPartial 0 (fun y ↦ u y 1) x - realPartial 1 (fun y ↦ u y 0) x := rfl
/-- Bridge connecting `realCurl` to `Elasticity.planarCurl`. -/
@[simp]
theorem planarCurl_realToComplexVec (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (fun y ↦ realToComplexVec (u y)) x = (realCurl u x : ℂ) := by
  rw [planarCurl_def, realCurl_def]
  change planarPartial 0 (fun y ↦ (u y 1 : ℂ)) x - planarPartial 1 (fun y ↦ (u y 0 : ℂ)) x = _
  rw [planarPartial_ofReal, planarPartial_ofReal]; push_cast; rfl

/-- Definitional unfolding of `realScalarLaplacian`. -/
theorem realScalarLaplacian_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realScalarLaplacian f x =
      realPartial 0 (realPartial 0 f) x + realPartial 1 (realPartial 1 f) x := rfl
/-- Bridge connecting `realScalarLaplacian` to `Elasticity.planarScalarLaplacian`. -/
@[simp]
theorem planarScalarLaplacian_ofReal (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalarLaplacian (fun y ↦ (f y : ℂ)) x = (realScalarLaplacian f x : ℂ) := by
  rw [planarScalarLaplacian_def, realScalarLaplacian_def, funext (planarPartial_ofReal 0 f),
    funext (planarPartial_ofReal 1 f), planarPartial_ofReal, planarPartial_ofReal]; push_cast; rfl
/-- Definitional unfolding of `realVecLaplacian`. -/
theorem realVecLaplacian_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    realVecLaplacian u x = planarRealVecMk (realScalarLaplacian (fun y ↦ u y 0) x)
      (realScalarLaplacian (fun y ↦ u y 1) x) := rfl
/-- Coordinate evaluation of `realVecLaplacian`. -/
@[simp, grind =]
theorem realVecLaplacian_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    realVecLaplacian u x i = realScalarLaplacian (fun y ↦ u y i) x := by fin_cases i <;> rfl
/-- Bridge connecting `realVecLaplacian` to `Elasticity.planarVecLaplacian`. -/
@[simp, grind =]
theorem realToComplexVec_realVecLaplacian
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    realToComplexVec (realVecLaplacian u x) =
      planarVecLaplacian (fun y ↦ realToComplexVec (u y)) x := by
  apply euclideanFinTwo_ext <;> simp [planarVecLaplacian_apply]

/-- Definitional unfolding of `realStrainTensor`. -/
theorem realStrainTensor_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    realStrainTensor u x = Matrix.of fun i j ↦
      (2 : ℝ)⁻¹ * (realPartial j (fun y ↦ u y i) x + realPartial i (fun y ↦ u y j) x) := rfl
/-- Entrywise evaluation of `realStrainTensor`. -/
@[simp, grind =]
theorem realStrainTensor_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    realStrainTensor u x i j =
      (2 : ℝ)⁻¹ * (realPartial j (fun y ↦ u y i) x + realPartial i (fun y ↦ u y j) x) := rfl
/-- The real linearized strain tensor is symmetric. -/
@[simp]
theorem isSymm_realStrainTensor (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : (realStrainTensor u x).IsSymm := by
  ext i j; simp [realStrainTensor_apply, add_comm]
/-- The trace of `realStrainTensor u x` equals the dilatation `realDiv u x`. -/
@[simp]
theorem trace_realStrainTensor (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : (realStrainTensor u x).trace = realDiv u x := by
  rw [Matrix.trace_fin_two, realDiv_def]; simp [realStrainTensor_apply]; ring
/-- Bridge connecting `realStrainTensor` to `Elasticity.strainTensor`. -/
@[simp]
theorem strainTensor_realToComplexVec (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    strainTensor (fun y ↦ realToComplexVec (u y)) x =
      (realStrainTensor u x).map Complex.ofReal := by
  ext i j
  have hc (k : Fin 2) : (fun y ↦ realToComplexVec (u y) k) = fun y ↦ (u y k : ℂ) :=
    funext fun y ↦ by simp [realToComplexVec_apply]
  rw [Matrix.map_apply, strainTensor_apply, hc i, hc j, planarPartial_ofReal, planarPartial_ofReal,
    realStrainTensor_apply]; push_cast; rfl

/-- Definitional unfolding of `realCauchyStress`. -/
theorem realCauchyStress_def (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    realCauchyStress lam mu u x =
      (lam * (realStrainTensor u x).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * mu) • realStrainTensor u x := rfl
/-- Constitutive expansion in terms of dilatation and strain tensor. -/
theorem realCauchyStress_eq_div_add_strain (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    realCauchyStress lam mu u x =
      (lam * realDiv u x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu) • realStrainTensor u x := by
  rw [realCauchyStress_def, trace_realStrainTensor]
/-- Entrywise evaluation of `realCauchyStress`. -/
@[simp, grind =]
theorem realCauchyStress_apply (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    realCauchyStress lam mu u x i j =
      lam * realDiv u x * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        mu * (realPartial j (fun y ↦ u y i) x + realPartial i (fun y ↦ u y j) x) := by
  rw [realCauchyStress_eq_div_add_strain]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, realStrainTensor_apply]; ring
/-- The real Cauchy stress tensor is symmetric. -/
@[simp]
theorem isSymm_realCauchyStress (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    (realCauchyStress lam mu u x).IsSymm := by
  ext i j; simp [realCauchyStress_apply, Matrix.one_apply, eq_comm, add_comm]
/-- Bridge connecting `realCauchyStress` to `Elasticity.cauchyStress`. -/
@[simp]
theorem cauchyStress_realToComplexVec (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStress lam mu (fun y ↦ realToComplexVec (u y)) x =
      (realCauchyStress lam mu u x).map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cauchyStress_apply, realCauchyStress_apply]

/-- Definitional unfolding of `realLameNavierOp`. -/
theorem realLameNavierOp_def (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    realLameNavierOp lam mu u x =
      (lam + mu) • realGrad (realDiv u) x + mu • realVecLaplacian u x := rfl
/-- Coordinate evaluation of `realLameNavierOp`. -/
@[simp, grind =]
theorem realLameNavierOp_apply (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    realLameNavierOp lam mu u x i =
      (lam + mu) * realPartial i (realDiv u) x + mu * realScalarLaplacian (fun y ↦ u y i) x := by
  simp [realLameNavierOp_def]
/-- Bridge connecting `realLameNavierOp` to `Elasticity.lameNavierOp`. -/
@[simp, grind =]
theorem realToComplexVec_realLameNavierOp (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    realToComplexVec (realLameNavierOp lam mu u x) =
      lameNavierOp lam mu (fun y ↦ realToComplexVec (u y)) x := by
  have hdiv : planarDiv (fun y ↦ realToComplexVec (u y)) = fun y ↦ (realDiv u y : ℂ) :=
    funext (planarDiv_realToComplexVec u)
  apply euclideanFinTwo_ext <;> (simp [lameNavierOp_apply, realLameNavierOp_apply, hdiv]; ring)
/-- Definitional unfolding of `realStressDiv`. -/
theorem realStressDiv_def (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    realStressDiv lam mu u x = planarRealVecMk
      (∑ j : Fin 2, realPartial j (fun y ↦ realCauchyStress lam mu u y 0 j) x)
      (∑ j : Fin 2, realPartial j (fun y ↦ realCauchyStress lam mu u y 1 j) x) := rfl
/-- Coordinate evaluation of `realStressDiv`. -/
@[simp, grind =]
theorem realStressDiv_apply (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    realStressDiv lam mu u x i =
      ∑ j : Fin 2, realPartial j (fun y ↦ realCauchyStress lam mu u y i j) x := by
  fin_cases i <;> rfl
private lemma eq_of_realToComplexVec {u v : EuclideanSpace ℝ (Fin 2)}
    (h : realToComplexVec u = realToComplexVec v) : u = v :=
  euclideanRealFinTwo_ext
    (Complex.ofReal_injective (congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h))
    (Complex.ofReal_injective (congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) h))
/-- Stress-divergence identity $\nabla \cdot \sigma(\mathbf{u}) = L_{\lambda,\mu}\mathbf{u}$
at a $C^2$ point `x`. -/
theorem realStressDiv_eq_realLameNavierOp (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    realStressDiv lam mu u x = realLameNavierOp lam mu u x := by
  have hc (i : Fin 2) :
      realToComplexVec (realStressDiv lam mu u x) i =
        realToComplexVec (realLameNavierOp lam mu u x) i := by
    have h := sum_planarPartial_cauchyStress_eq_lameNavierOp lam mu
      (contDiffAt_realToComplexVec hu) i
    have hrow (j : Fin 2) :
        (fun y ↦ cauchyStress lam mu (fun z ↦ realToComplexVec (u z)) y i j) =
          fun y ↦ ((realCauchyStress lam mu u y i j : ℝ) : ℂ) :=
      funext fun y ↦ by rw [cauchyStress_realToComplexVec]; simp
    rw [Fin.sum_univ_two, hrow 0, hrow 1, planarPartial_ofReal, planarPartial_ofReal,
      ← realToComplexVec_realLameNavierOp] at h
    simpa [realToComplexVec_apply, realStressDiv_apply, Fin.sum_univ_two] using h
  exact eq_of_realToComplexVec (euclideanFinTwo_ext (hc 0) (hc 1))
/-- Vector Laplacian identity
$\Delta \mathbf{u} = \nabla(\nabla \cdot \mathbf{u}) - \nabla^\perp(\nabla \times \mathbf{u})$
at a $C^2$ point `x`. -/
theorem realVecLaplacian_eq_grad_div_sub_rotGrad_curl
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    realVecLaplacian u x = realGrad (realDiv u) x - realRotGrad (realCurl u) x := by
  have h := planarVecLaplacian_eq_grad_div_sub_rotGrad_curl (contDiffAt_realToComplexVec hu)
  rw [← realToComplexVec_realVecLaplacian, funext (planarDiv_realToComplexVec u),
    funext (planarCurl_realToComplexVec u), ← realToComplexVec_realGrad,
    ← realToComplexVec_realRotGrad] at h
  refine eq_of_realToComplexVec (euclideanFinTwo_ext ?_ ?_)
  · simpa only [realToComplexVec_apply, PiLp.sub_apply, Complex.ofReal_sub] using
      congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  · simpa only [realToComplexVec_apply, PiLp.sub_apply, Complex.ofReal_sub] using
      congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
/-- Lamé–Navier curl–divergence form
$L_{\lambda,\mu}\mathbf{u} = (\lambda + 2\mu)\nabla(\nabla \cdot \mathbf{u})
- \mu \nabla^\perp(\nabla \times \mathbf{u})$ at a $C^2$ point `x`. -/
theorem realLameNavierOp_eq_grad_div_sub_rotGrad_curl (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    realLameNavierOp lam mu u x =
      (lam + 2 * mu) • realGrad (realDiv u) x - mu • realRotGrad (realCurl u) x := by
  rw [realLameNavierOp_def, realVecLaplacian_eq_grad_div_sub_rotGrad_curl hu]
  apply euclideanRealFinTwo_ext <;> simp <;> ring
/-- Divergence of a gradient equals the scalar Laplacian: $\nabla \cdot (\nabla f) = \Delta f$. -/
@[simp, grind =]
theorem realDiv_realGrad (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realDiv (realGrad f) x = realScalarLaplacian f x := by
  rw [realDiv_def, realScalarLaplacian_def]; simp
/-- Scalar curl of a rotated gradient equals minus the scalar Laplacian:
$\nabla \times (\nabla^\perp \psi) = -\Delta \psi$. -/
@[simp, grind =]
theorem realCurl_realRotGrad (psi : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realCurl (realRotGrad psi) x = -realScalarLaplacian psi x := by
  rw [realCurl_def, realScalarLaplacian_def]
  have hneg : realPartial 0 (fun y ↦ realRotGrad psi y 1) x =
      -realPartial 0 (realPartial 0 psi) x := by
    simpa [realRotGrad_one_apply] using realPartial_const_mul 0 (-1 : ℝ) (realPartial 0 psi) x
  rw [hneg]; change _ - realPartial 1 (realPartial 1 psi) x = _; ring
/-- Scalar curl of a gradient vanishes at a $C^2$ point: $\nabla \times (\nabla f) = 0$. -/
theorem realCurl_realGrad {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) : realCurl (realGrad f) x = 0 := by
  rw [realCurl_def]; simp [sub_eq_zero.mpr (contDiffAt_realPartial_comm hf)]
/-- Divergence of a rotated gradient vanishes at a $C^2$ point:
$\nabla \cdot (\nabla^\perp \psi) = 0$. -/
theorem realDiv_realRotGrad {psi : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hpsi : ContDiffAt ℝ 2 psi x) : realDiv (realRotGrad psi) x = 0 := by
  rw [realDiv_def]
  have hneg : realPartial 1 (fun y ↦ -realPartial 0 psi y) x =
      -realPartial 1 (realPartial 0 psi) x := by
    simpa using realPartial_const_mul 1 (-1 : ℝ) (realPartial 0 psi) x
  simp only [realRotGrad_zero_apply, realRotGrad_one_apply, hneg, contDiffAt_realPartial_comm hpsi,
    add_neg_cancel]

end RealPlanarOperators

/-! ### 2. Dynamic Plane Strain Equations and Wave-Equation Reduction -/

section DynamicPlaneStrain

/-- Definitional unfolding of `timeDeriv`. -/
theorem timeDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin 2) → ℝ → E) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeDeriv F x t = deriv (F x) t := rfl
/-- Definitional unfolding of `timeSecondDeriv`. -/
theorem timeSecondDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin 2) → ℝ → E) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeSecondDeriv F x t = deriv (timeDeriv F x) t := rfl
/-- Characterization of `SatisfiesCauchyMotionAt`. -/
theorem satisfiesCauchyMotionAt_iff (lam mu rho : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesCauchyMotionAt lam mu rho u x t ↔
      realStressDiv lam mu (fun y ↦ u y t) x = rho • timeSecondDeriv u x t := Iff.rfl
/-- Characterization of `SatisfiesNavierCauchyAt`. -/
theorem satisfiesNavierCauchyAt_iff (lam mu rho : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesNavierCauchyAt lam mu rho u x t ↔
      realLameNavierOp lam mu (fun y ↦ u y t) x = rho • timeSecondDeriv u x t := Iff.rfl
/-- Characterization of `SatisfiesWaveNavierAt`. -/
theorem satisfiesWaveNavierAt_iff (c_d c_s : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesWaveNavierAt c_d c_s u x t ↔
      c_d ^ 2 • realGrad (realDiv (fun y ↦ u y t)) x -
          c_s ^ 2 • realRotGrad (realCurl (fun y ↦ u y t)) x =
        timeSecondDeriv u x t := Iff.rfl
/-- Characterization of `SatisfiesPotentialNavierAt`. -/
theorem satisfiesPotentialNavierAt_iff (c_d c_s : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (phi psi : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesPotentialNavierAt c_d c_s u phi psi x t ↔
      c_d ^ 2 • realGrad (fun y ↦ phi y t) x -
          c_s ^ 2 • realRotGrad (fun y ↦ psi y t) x =
        timeSecondDeriv u x t := Iff.rfl
/-- Characterization of `SatisfiesScalarWaveAt`. -/
theorem satisfiesScalarWaveAt_iff (c : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesScalarWaveAt c w x t ↔
      c ^ 2 * realScalarLaplacian (fun y ↦ w y t) x = timeSecondDeriv w x t := Iff.rfl
/-- Definitional unfolding of `helmholtzPotentialField`. -/
theorem helmholtzPotentialField_def (Phi Psi : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    helmholtzPotentialField Phi Psi x t =
      realGrad (fun y ↦ Phi y t) x + realRotGrad (fun y ↦ Psi y t) x := rfl
/-- Equivalence between Cauchy's equation of motion and the Navier–Cauchy equation at `(x, t)`. -/
theorem satisfiesCauchyMotionAt_iff_satisfiesNavierCauchyAt (lam mu rho : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hu : ContDiffAt ℝ 2 (fun y ↦ u y t) x) :
    SatisfiesCauchyMotionAt lam mu rho u x t ↔ SatisfiesNavierCauchyAt lam mu rho u x t := by
  rw [satisfiesCauchyMotionAt_iff, satisfiesNavierCauchyAt_iff,
    realStressDiv_eq_realLameNavierOp lam mu hu]
/-- Equivalence between the Navier–Cauchy equation and its wave-speed form at `(x, t)` with
$c_d = \sqrt{(\lambda + 2\mu)/\rho}$ and $c_s = \sqrt{\mu/\rho}$. -/
theorem satisfiesNavierCauchyAt_iff_satisfiesWaveNavierAt {lam mu rho : ℝ}
    (hrho : 0 < rho) (hmu : 0 ≤ mu) (hp : 0 ≤ lam + 2 * mu)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hu : ContDiffAt ℝ 2 (fun y ↦ u y t) x) :
    SatisfiesNavierCauchyAt lam mu rho u x t ↔
      SatisfiesWaveNavierAt (pWaveSpeed lam mu rho) (sWaveSpeed mu rho) u x t := by
  rw [satisfiesNavierCauchyAt_iff, satisfiesWaveNavierAt_iff,
    realLameNavierOp_eq_grad_div_sub_rotGrad_curl lam mu hu,
    pWaveSpeed_sq hrho.le hp, sWaveSpeed_sq hrho.le hmu]
  constructor
  · intro h
    have hdiv := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ rho⁻¹ • v) h
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hrho.ne', one_smul] at hdiv
    simpa [div_eq_inv_mul] using hdiv
  · intro h
    have hmul := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ rho • v) h
    simp only [smul_sub, smul_smul, mul_div_cancel₀ _ hrho.ne'] at hmul; exact hmul
/-- Specializing `SatisfiesPotentialNavierAt` to `φ = ∇ · u` and `ψ = (∇ × u)_z` recovers
`SatisfiesWaveNavierAt`. -/
theorem satisfiesPotentialNavierAt_div_curl_iff (c_d c_s : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesPotentialNavierAt c_d c_s u (fun y s ↦ realDiv (fun z ↦ u z s) y)
        (fun y s ↦ realCurl (fun z ↦ u z s) y) x t ↔
      SatisfiesWaveNavierAt c_d c_s u x t := Iff.rfl

private lemma fderiv_prod_fst_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin 2) × ℝ → E} {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x, t)) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ F (y, t)) x v = fderiv ℝ F (x, t) (v, 0) := by
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ F (y, t))
      ((fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) x :=
    hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  rw [hcomp.fderiv]; rfl
private lemma deriv_prod_snd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin 2) × ℝ → E} {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x, t)) :
    deriv (fun s ↦ F (x, s)) t = fderiv ℝ F (x, t) (0, 1) := by
  have hin : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hF.hasFDerivAt.comp_hasDerivAt t hin).deriv
private lemma contDiffAt_eventually_diff {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞ω} (hn : 1 ≤ n) {f : E → G} {a : E}
    (hf : ContDiffAt ℝ n f a) : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ f z :=
  ((hf.of_le hn).eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero
private lemma contDiffAt_fderiv_eval {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ} {f : E → G} {a : E}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f a) (v : E) :
    ContDiffAt ℝ m (fun z ↦ fderiv ℝ f z v) a :=
  (ContinuousLinearMap.apply ℝ G v).contDiff.contDiffAt.comp a
    (hf.fderiv_right (m := m) (by norm_cast))
private lemma realPartial_timeDeriv_comm {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hF : ContDiffAt ℝ 2 F (x, t)) (j : Fin 2) :
    realPartial j (fun y ↦ timeDeriv (fun z s ↦ F (z, s)) y t) x =
      timeDeriv (fun z s ↦ realPartial j (fun y ↦ F (y, s)) z) x t := by
  have hF_ev := contDiffAt_eventually_diff (by norm_num) hF
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hLHS_ev : (fun y ↦ timeDeriv (fun z s ↦ F (z, s)) y t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ F (y, t) (0, 1) :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hF_ev).mono
      fun _ hy ↦ deriv_prod_snd_eq hy
  have hRHS_ev : (fun s ↦ realPartial j (fun y ↦ F (y, s)) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ F (x, s) (planarBasis j, 0) :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hF_ev).mono
      fun s hs ↦ by
        change realPartial j (fun y ↦ F (y, s)) x = fderiv ℝ F (x, s) (planarBasis j, 0)
        rw [realPartial_def]; exact fderiv_prod_fst_eq hs (planarBasis j)
  have hLHS_fd : HasFDerivAt (fun y ↦ fderiv ℝ F (y, t) (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).comp
        ((fderiv ℝ (fderiv ℝ F) (x, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).hasFDerivAt.comp
      x (hdf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))
  have hRHS_d : HasDerivAt (fun s ↦ fderiv ℝ F (x, s) (planarBasis j, 0))
      (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (planarBasis j, 0)) t := by
    have hin : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (ContinuousLinearMap.apply ℝ ℝ (planarBasis j, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hdf.hasFDerivAt.comp_hasDerivAt t hin)
  rw [realPartial_def, hLHS_ev.fderiv_eq, hLHS_fd.fderiv, timeDeriv_def,
    hRHS_ev.deriv_eq, hRHS_d.deriv]
  simpa using (hF.isSymmSndFDerivAt (by simp)).eq
    (planarBasis j, (0 : ℝ)) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
private lemma realPartial_timeSecondDeriv_comm {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hF : ContDiffAt ℝ 3 F (x, t)) (j : Fin 2) :
    realPartial j (fun y ↦ timeSecondDeriv (fun z s ↦ F (z, s)) y t) x =
      timeSecondDeriv (fun z s ↦ realPartial j (fun y ↦ F (y, s)) z) x t := by
  have hFt : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      timeDeriv (fun z s ↦ F (z, s)) p.1 p.2) (x, t) :=
    (contDiffAt_fderiv_eval (m := 2) hF (0, 1)).congr_of_eventuallyEq
      ((contDiffAt_eventually_diff (by norm_num) hF).mono fun _ hp ↦ deriv_prod_snd_eq hp)
  have hF_ev : ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (x, t), ContDiffAt ℝ 2 F p :=
    (hF.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
  have heq : (fun s ↦ realPartial j (fun y ↦ timeDeriv (fun z r ↦ F (z, r)) y s) x) =ᶠ[𝓝 t]
      fun s ↦ timeDeriv (fun z r ↦ realPartial j (fun y ↦ F (y, r)) z) x s :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hF_ev).mono
      fun s hs ↦ realPartial_timeDeriv_comm hs j
  exact (realPartial_timeDeriv_comm hFt j).trans
    (by rw [timeSecondDeriv_def, timeDeriv_def, heq.deriv_eq])
private lemma differentiableAt_deriv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t := by
  have hev : deriv f =ᶠ[𝓝 t] fun s ↦ fderiv ℝ f s 1 :=
    (contDiffAt_eventually_diff (by norm_num) hf).mono fun _ hs ↦ hs.hasFDerivAt.hasDerivAt.deriv
  exact (Filter.EventuallyEq.symm hev).differentiableAt_iff.mpr
    ((contDiffAt_fderiv_eval (m := 1) hf (1 : ℝ)).differentiableAt one_ne_zero)
/-- Coordinate projection commutes with `timeSecondDeriv` for $C^2$ curves. -/
theorem timeSecondDeriv_coord_eq
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun s ↦ u x s) t) (i : Fin 2) :
    timeSecondDeriv u x t i = timeSecondDeriv (fun z s ↦ u z s i) x t := by
  let proj := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i
  have h1 : (fun s ↦ timeDeriv (fun z r ↦ u z r i) x s) =ᶠ[𝓝 t] fun s ↦ proj (timeDeriv u x s) :=
    (contDiffAt_eventually_diff (by norm_num) hu).mono fun s hs ↦ by
      change timeDeriv (fun z r ↦ u z r i) x s = proj (timeDeriv u x s)
      rw [timeDeriv_def,
        timeDeriv_def]; exact (proj.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv
  have hd2 := differentiableAt_deriv_of_contDiffAt_two hu
  rw [timeSecondDeriv_def, timeSecondDeriv_def, h1.deriv_eq]
  exact ((proj.hasFDerivAt.comp_hasDerivAt t hd2.hasDerivAt).deriv).symm
/-- A space–time $C^3$ field at `(x, t)` restricts to $C^2$ temporal and spatial slices on a
spatial neighborhood of `x`. -/
theorem contDiffAt_two_spatial_nhds
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t)) :
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun s ↦ u y s) t) ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun z ↦ u z t) y) := by
  have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (x, t),
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2) p :=
    (hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
  have hnhds : ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2) (y, t) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually h2
  exact ⟨hnhds.mono fun _ hy ↦ hy.comp t (contDiffAt_const.prodMk contDiffAt_id),
    hnhds.mono fun y hy ↦ hy.comp y (contDiffAt_id.prodMk contDiffAt_const)⟩
private lemma realPartial_timeSecondDeriv_coord
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t))
    (i j : Fin 2) :
    realPartial j (fun y ↦ timeSecondDeriv u y t i) x =
      timeSecondDeriv (fun z s ↦ realPartial j (fun y ↦ u y s i) z) x t := by
  have hui : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2 i) (x, t) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp (x, t) hu
  have hev : (fun y ↦ timeSecondDeriv u y t i) =ᶠ[𝓝 x]
      fun y ↦ timeSecondDeriv (fun z s ↦ u z s i) y t :=
    (contDiffAt_two_spatial_nhds hu).1.mono fun _ hy ↦ timeSecondDeriv_coord_eq hy i
  rw [realPartial_def, hev.fderiv_eq, ← realPartial_def]
  exact realPartial_timeSecondDeriv_comm hui j
private lemma timeDeriv_realPartial_diff
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t))
    (i j : Fin 2) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ realPartial j (fun y ↦ u y r i) x) s) ∧
      DifferentiableAt ℝ (timeDeriv (fun z r ↦ realPartial j (fun y ↦ u y r i) z) x) t := by
  have hui : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2 i) (x, t) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp (x, t) hu
  have hsp : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      realPartial j (fun y ↦ u y p.2 i) p.1) (x, t) :=
    (contDiffAt_fderiv_eval (m := 2) hui (planarBasis j, 0)).congr_of_eventuallyEq
      ((contDiffAt_eventually_diff (by norm_num) hui).mono fun p hp ↦ by
        change realPartial j (fun y ↦ u y p.2 i) p.1 = fderiv ℝ _ p (planarBasis j, 0)
        rw [realPartial_def]; exact fderiv_prod_fst_eq hp (planarBasis j))
  have hdt : ContDiffAt ℝ 2 (fun s ↦ realPartial j (fun y ↦ u y s i) x) t :=
    hsp.comp t (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨contDiffAt_eventually_diff (by norm_num) hdt, differentiableAt_deriv_of_contDiffAt_two hdt⟩
private lemma lin_timeSecondDeriv_eq
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t))
    (i₁ j₁ i₂ j₂ : Fin 2) (s : ℝ) :
    realPartial j₁ (fun y ↦ timeSecondDeriv u y t i₁) x +
        s * realPartial j₂ (fun y ↦ timeSecondDeriv u y t i₂) x =
      timeSecondDeriv (fun z r ↦
        realPartial j₁ (fun y ↦ u y r i₁) z + s * realPartial j₂ (fun y ↦ u y r i₂) z) x t := by
  obtain ⟨hd1, htd1⟩ := timeDeriv_realPartial_diff hu i₁ j₁
  obtain ⟨hd2, htd2⟩ := timeDeriv_realPartial_diff hu i₂ j₂
  have h1 : timeDeriv (fun z r ↦ realPartial j₁ (fun y ↦ u y r i₁) z +
      s * realPartial j₂ (fun y ↦ u y r i₂) z) x =ᶠ[𝓝 t]
      fun r ↦ timeDeriv (fun z q ↦ realPartial j₁ (fun y ↦ u y q i₁) z) x r +
        s * timeDeriv (fun z q ↦ realPartial j₂ (fun y ↦ u y q i₂) z) x r :=
    (hd1.and hd2).mono fun _ ⟨h1, h2⟩ ↦ by
      simp only [timeDeriv_def]; rw [deriv_fun_add h1 (h2.const_mul s), deriv_const_mul _ h2]
  rw [realPartial_timeSecondDeriv_coord hu i₁ j₁, realPartial_timeSecondDeriv_coord hu i₂ j₂,
    timeSecondDeriv_def (fun z r ↦
      realPartial j₁ (fun y ↦ u y r i₁) z + s * realPartial j₂ (fun y ↦ u y r i₂) z),
    h1.deriv_eq, deriv_fun_add htd1 (htd2.const_mul s), deriv_const_mul _ htd2]; rfl
private lemma contDiffAt_realDiv_curl_spatial
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 3 u x) :
    ContDiffAt ℝ 2 (realDiv u) x ∧ ContDiffAt ℝ 2 (realCurl u) x := by
  have hp (i j : Fin 2) : ContDiffAt ℝ 2 (realPartial j (fun y ↦ u y i)) x :=
    contDiffAt_fderiv_eval (m := 2) (contDiffAt_realCoord hu i) (planarBasis j)
  exact ⟨(hp 0 0).add (hp 1 1), (hp 1 0).sub (hp 0 1)⟩
private lemma realPartial_waveNavier_coord_eq {c_d c_s : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hwave : ∀ᶠ y in 𝓝 x, SatisfiesWaveNavierAt c_d c_s u y t) (i j : Fin 2) :
    realPartial j (fun y ↦ (c_d ^ 2 • realGrad (realDiv (fun z ↦ u z t)) y -
      c_s ^ 2 • realRotGrad (realCurl (fun z ↦ u z t)) y) i) x =
    realPartial j (fun y ↦ timeSecondDeriv u y t i) x := by
  have hev : (fun y ↦ (c_d ^ 2 • realGrad (realDiv (fun z ↦ u z t)) y -
      c_s ^ 2 • realRotGrad (realCurl (fun z ↦ u z t)) y) i) =ᶠ[𝓝 x]
      fun y ↦ timeSecondDeriv u y t i := hwave.mono fun _ hy ↦ congr_arg (fun v ↦ v i) hy
  rw [realPartial_def, realPartial_def, hev.fderiv_eq]
private lemma realPartial_wave_sub {phi psi : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hphi : ContDiffAt ℝ 2 phi x) (hpsi : ContDiffAt ℝ 2 psi x)
    (a b j : Fin 2) (c₁ c₂ : ℝ) :
    realPartial j (fun y ↦ c₁ * realPartial a phi y - c₂ * realPartial b psi y) x =
      c₁ * realPartial j (realPartial a phi) x - c₂ * realPartial j (realPartial b psi) x := by
  rw [realPartial_sub j ((contDiffAt_differentiableAt_realPartial hphi a).const_mul _)
    ((contDiffAt_differentiableAt_realPartial hpsi b).const_mul _),
    realPartial_const_mul, realPartial_const_mul]
private lemma realPartial_wave_add {phi psi : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hphi : ContDiffAt ℝ 2 phi x) (hpsi : ContDiffAt ℝ 2 psi x)
    (a b j : Fin 2) (c₁ c₂ : ℝ) :
    realPartial j (fun y ↦ c₁ * realPartial a phi y + c₂ * realPartial b psi y) x =
      c₁ * realPartial j (realPartial a phi) x + c₂ * realPartial j (realPartial b psi) x := by
  rw [realPartial_add j ((contDiffAt_differentiableAt_realPartial hphi a).const_mul _)
    ((contDiffAt_differentiableAt_realPartial hpsi b).const_mul _),
    realPartial_const_mul, realPartial_const_mul]
/-- Dilatational wave equation: if `u` is $C^3$ at `(x, t)` and satisfies `SatisfiesWaveNavierAt`
near `x` at time `t`, then $\phi = \nabla \cdot \mathbf{u}$ satisfies
$c_d^2 \Delta \phi = \partial_t^2 \phi$ at `(x, t)`. -/
theorem dilatation_satisfiesScalarWaveAt {c_d c_s : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t))
    (hwave : ∀ᶠ y in 𝓝 x, SatisfiesWaveNavierAt c_d c_s u y t) :
    SatisfiesScalarWaveAt c_d (fun y s ↦ realDiv (fun z ↦ u z s) y) x t := by
  have hu_sp : ContDiffAt ℝ 3 (fun y ↦ u y t) x :=
    hu.comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨hphi, hpsi⟩ := contDiffAt_realDiv_curl_spatial hu_sp
  have hLHS : realDiv (fun y ↦ c_d ^ 2 • realGrad (realDiv (fun z ↦ u z t)) y -
      c_s ^ 2 • realRotGrad (realCurl (fun z ↦ u z t)) y) x =
      c_d ^ 2 * realScalarLaplacian (realDiv (fun z ↦ u z t)) x := by
    rw [realDiv_def]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, realGrad_apply,
      realRotGrad_zero_apply, realRotGrad_one_apply, mul_neg, sub_neg_eq_add]
    rw [realPartial_wave_sub hphi hpsi 0 1 0 (c_d ^ 2) (c_s ^ 2),
      realPartial_wave_add hphi hpsi 1 0 1 (c_d ^ 2) (c_s ^ 2),
      contDiffAt_realPartial_comm hpsi, realScalarLaplacian_def]; ring
  have htd : realDiv (fun y ↦ timeSecondDeriv u y t) x =
      timeSecondDeriv (fun z s ↦ realDiv (fun y ↦ u y s) z) x t := by
    simpa [realDiv_def] using lin_timeSecondDeriv_eq hu 0 0 1 1 1
  rw [satisfiesScalarWaveAt_iff, ← hLHS, realDiv_def, realPartial_waveNavier_coord_eq hwave 0 0,
    realPartial_waveNavier_coord_eq hwave 1 1, ← realDiv_def, htd]
/-- Rotational wave equation: if `u` is $C^3$ at `(x, t)` and satisfies `SatisfiesWaveNavierAt`
near `x` at time `t`, then $\psi = (\nabla \times \mathbf{u})_z$ satisfies
$c_s^2 \Delta \psi = \partial_t^2 \psi$ at `(x, t)`. -/
theorem rotation_satisfiesScalarWaveAt {c_d c_s : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t))
    (hwave : ∀ᶠ y in 𝓝 x, SatisfiesWaveNavierAt c_d c_s u y t) :
    SatisfiesScalarWaveAt c_s (fun y s ↦ realCurl (fun z ↦ u z s) y) x t := by
  have hu_sp : ContDiffAt ℝ 3 (fun y ↦ u y t) x :=
    hu.comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨hphi, hpsi⟩ := contDiffAt_realDiv_curl_spatial hu_sp
  have hLHS : realCurl (fun y ↦ c_d ^ 2 • realGrad (realDiv (fun z ↦ u z t)) y -
      c_s ^ 2 • realRotGrad (realCurl (fun z ↦ u z t)) y) x =
      c_s ^ 2 * realScalarLaplacian (realCurl (fun z ↦ u z t)) x := by
    rw [realCurl_def]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, realGrad_apply,
      realRotGrad_zero_apply, realRotGrad_one_apply, mul_neg, sub_neg_eq_add]
    rw [realPartial_wave_add hphi hpsi 1 0 0 (c_d ^ 2) (c_s ^ 2),
      realPartial_wave_sub hphi hpsi 0 1 1 (c_d ^ 2) (c_s ^ 2),
      contDiffAt_realPartial_comm hphi, realScalarLaplacian_def]; ring
  have htd : realCurl (fun y ↦ timeSecondDeriv u y t) x =
      timeSecondDeriv (fun z s ↦ realCurl (fun y ↦ u y s) z) x t := by
    have h := lin_timeSecondDeriv_eq hu 1 0 0 1 (-1)
    simpa [realCurl_def, sub_eq_add_neg] using h
  rw [satisfiesScalarWaveAt_iff, ← hLHS, realCurl_def, realPartial_waveNavier_coord_eq hwave 1 0,
    realPartial_waveNavier_coord_eq hwave 0 1, ← realCurl_def, htd]
/-- Combined reduction from Cauchy's equation of motion near `x` at time `t` to the decoupled
dilatational and rotational scalar wave equations at `(x, t)`. -/
theorem wave_equations_of_satisfiesCauchyMotionAt {lam mu rho : ℝ}
    (hrho : 0 < rho) (hmu : 0 ≤ mu) (hp : 0 ≤ lam + 2 * mu)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t))
    (hcauchy : ∀ᶠ y in 𝓝 x, SatisfiesCauchyMotionAt lam mu rho u y t) :
    SatisfiesScalarWaveAt (pWaveSpeed lam mu rho) (fun y s ↦ realDiv (fun z ↦ u z s) y) x t ∧
      SatisfiesScalarWaveAt (sWaveSpeed mu rho) (fun y s ↦ realCurl (fun z ↦ u z s) y) x t := by
  have hwave : ∀ᶠ y in 𝓝 x,
      SatisfiesWaveNavierAt (pWaveSpeed lam mu rho) (sWaveSpeed mu rho) u y t :=
    (hcauchy.and (contDiffAt_two_spatial_nhds hu).2).mono fun _ ⟨hyc, hy2⟩ ↦
      (satisfiesNavierCauchyAt_iff_satisfiesWaveNavierAt hrho hmu hp hy2).mp
        ((satisfiesCauchyMotionAt_iff_satisfiesNavierCauchyAt lam mu rho hy2).mp hyc)
  exact ⟨dilatation_satisfiesScalarWaveAt hu hwave, rotation_satisfiesScalarWaveAt hu hwave⟩

end DynamicPlaneStrain

end Papers.arxiv_2301_00228
