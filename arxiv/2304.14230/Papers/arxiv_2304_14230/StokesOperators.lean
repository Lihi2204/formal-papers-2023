module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Continuous 2D and 3D Differential Operators, de Rham Sequences, and Strong Stokes Systems

This module defines the continuous differential operators (`grad2D`, `div2D`, `curlVec2D`,
`curlScalar2D`, `laplacianVec2D`, `grad3D`, `div3D`, `curl3D`, `laplacianVec3D`, `cross3D`) on the
canonical Hilbert carriers `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`, connects them
to `TauCeti.PDE.divVec` and `EuclideanSpace.rotQuarterFinTwoₗᵢ`, proves the 2D and 3D de Rham
complex exactness identities (`eq:2Dcomplex`, `eq:3Dcomplex`) and the vector Laplacian curl-curl
identity, and states the strong velocity-pressure (`eq:momentum-balance`–`eq:BCu`) and
vorticity-velocity-pressure (`eq:curlStokes`) Stokes formulations in 2D and 3D.

## Main declarations

* `Vec2`, `Vec3`, `vec2`, `vec3`, `inner_vec2_eq`, `inner_vec3_eq`.
* `partialDeriv2`, `grad2D`, `div2D`, `curlVec2D`, `curlScalar2D`, `laplacianScalar2D`,
  `laplacianVec2D`, `matrixDiv2D`, `jacobian2D`, `div2D_eq_divVec`, `div2D_curlScalar2D`,
  `curlVec2D_grad2D`, `neg_matrixDiv2D_stress_eq`,
  `neg_mu_laplacian_eq_curl_curl_sub_grad_div`.
* `IsStrongStokesSolution2D`, `IsStrongVorticityStokesSolution2D`,
  `strongStokes_iff_strongVorticityStokes`.
* `partialDeriv3`, `grad3D`, `div3D`, `curl3D`, `cross3D`, `laplacianVec3D`, `div3D_eq_divVec`,
  `curl3D_grad3D`, `div3D_curl3D`, `neg_mu_laplacian_eq_curl_curl_sub_grad_div_3D`,
  `IsStrongStokesSolution3D`, `IsStrongVorticityStokesSolution3D`,
  `strongStokes3D_iff_strongVorticityStokes3D`.

## Source correspondence

* `Introduction.tex` (`\label{eq:momentum-balance}`–`\label{eq:BCu}`):
  `IsStrongStokesSolution2D`, `matrixDiv2D`, `jacobian2D`.
* `Mesh.tex` (`Section 2.2`): `curlVec2D`, `curlScalar2D`, `div2D`, `grad2D`.
* `NumericalMethods.tex` (`\label{eq:curlStokes}`, `\label{eq:2Dcomplex}`):
  `IsStrongVorticityStokesSolution2D`, `strongStokes_iff_strongVorticityStokes`,
  `div2D_curlScalar2D`, `curlVec2D_grad2D`.
* `NumericalExample.tex` (`\label{sec:mC_3D}`, `\label{eq:3Dcomplex}`):
  `grad3D`, `div3D`, `curl3D`, `cross3D`, `curl3D_grad3D`, `div3D_curl3D`,
  `IsStrongStokesSolution3D`, `IsStrongVorticityStokesSolution3D`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_14230

open scoped InnerProductSpace

/-! ### 1. Canonical Euclidean Carriers and Helper Constructors -/

/-- Canonical two-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Canonical three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a `Vec2` vector from scalar coordinates `(x, y)`. -/
def vec2 (x y : ℝ) : Vec2 := WithLp.toLp 2 ![x, y]

/-- Construct a `Vec3` vector from scalar coordinates `(x, y, z)`. -/
def vec3 (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

lemma vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rw [vec2]
lemma vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := by rw [vec3]

@[simp] lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rw [vec2]; rfl
@[simp] lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by rw [vec2]; rfl
@[simp] lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by rw [vec3]; rfl
@[simp] lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by rw [vec3]; rfl
@[simp] lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by rw [vec3]; rfl

lemma inner_vec2_eq (u v : Vec2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

lemma inner_vec3_eq (u v : Vec3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm, add_assoc]

/-! ### 2. Continuous 2D Differential Operators and Strong Stokes Systems -/

/-- Coordinate partial derivative `\partial_i f(x)` on `Vec2`. -/
noncomputable def partialDeriv2 (i : Fin 2) (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Scalar gradient `\nabla p = (\partial_1 p, \partial_2 p)^T` on `Vec2`. -/
noncomputable def grad2D (p : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  WithLp.toLp 2 (fun i ↦ partialDeriv2 i p x)

/-- Vector divergence `\mathrm{div}\,\mathbf{u} = \partial_1 u_1 + \partial_2 u_2` on `Vec2`. -/
noncomputable def div2D (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  partialDeriv2 0 (fun y ↦ u y 0) x + partialDeriv2 1 (fun y ↦ u y 1) x

/-- Vector-to-scalar 2D curl `\mathrm{curl}\,\mathbf{u} = \partial_2 u_1 - \partial_1 u_2`
(Section 2.2). -/
noncomputable def curlVec2D (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  partialDeriv2 1 (fun y ↦ u y 0) x - partialDeriv2 0 (fun y ↦ u y 1) x

/-- Scalar-to-vector 2D curl `\mathrm{curl}\,p = (-\partial_2 p, \partial_1 p)^T`, expressed via
counterclockwise quarter-turn rotation `EuclideanSpace.rotQuarterFinTwoₗᵢ` (Section 2.2). -/
noncomputable def curlScalar2D (p : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (grad2D p x)

/-- Scalar Laplacian `\Delta f = \partial_1^2 f + \partial_2^2 f` on `Vec2`. -/
noncomputable def laplacianScalar2D (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  partialDeriv2 0 (partialDeriv2 0 f) x + partialDeriv2 1 (partialDeriv2 1 f) x

/-- Componentwise vector Laplacian `\Delta \mathbf{u}` on `Vec2`. -/
noncomputable def laplacianVec2D (u : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  WithLp.toLp 2 (fun i ↦ laplacianScalar2D (fun y ↦ u y i) x)

/-- Jacobian matrix `(\nabla \mathbf{u})_{ij} = \partial_j u_i` of a 2D vector field. -/
noncomputable def jacobian2D (u : Vec2 → Vec2) (x : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ partialDeriv2 j (fun y ↦ u y i) x

/-- Rowwise matrix divergence `(\mathrm{div}\,A)_i = \partial_1 A_{i1} + \partial_2 A_{i2}`. -/
noncomputable def matrixDiv2D (A : Vec2 → Matrix (Fin 2) (Fin 2) ℝ) (x : Vec2) : Vec2 :=
  WithLp.toLp 2 (fun i ↦
    partialDeriv2 0 (fun y ↦ A y i 0) x + partialDeriv2 1 (fun y ↦ A y i 1) x)

lemma partialDeriv2_def (i : Fin 2) (f : Vec2 → ℝ) (x : Vec2) :
    partialDeriv2 i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rw [partialDeriv2]

@[simp] lemma grad2D_apply (p : Vec2 → ℝ) (x : Vec2) (i : Fin 2) :
    grad2D p x i = partialDeriv2 i p x := by rw [grad2D]

lemma div2D_def (u : Vec2 → Vec2) (x : Vec2) :
    div2D u x = partialDeriv2 0 (fun y ↦ u y 0) x + partialDeriv2 1 (fun y ↦ u y 1) x := by
  rw [div2D]

lemma curlVec2D_def (u : Vec2 → Vec2) (x : Vec2) :
    curlVec2D u x = partialDeriv2 1 (fun y ↦ u y 0) x - partialDeriv2 0 (fun y ↦ u y 1) x := by
  rw [curlVec2D]

lemma curlScalar2D_def (p : Vec2 → ℝ) (x : Vec2) :
    curlScalar2D p x = EuclideanSpace.rotQuarterFinTwoₗᵢ (grad2D p x) := by
  rw [curlScalar2D]

@[simp] lemma curlScalar2D_zero (p : Vec2 → ℝ) (x : Vec2) :
    curlScalar2D p x 0 = -partialDeriv2 1 p x := by
  rw [curlScalar2D_def, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, grad2D_apply]

@[simp] lemma curlScalar2D_one (p : Vec2 → ℝ) (x : Vec2) :
    curlScalar2D p x 1 = partialDeriv2 0 p x := by
  rw [curlScalar2D_def, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one, grad2D_apply]

@[simp] lemma laplacianVec2D_apply (u : Vec2 → Vec2) (x : Vec2) (i : Fin 2) :
    laplacianVec2D u x i = laplacianScalar2D (fun y ↦ u y i) x := by
  rw [laplacianVec2D]

lemma div2D_eq_divVec {u : Vec2 → Vec2} {x : Vec2} (hu : DifferentiableAt ℝ u x) :
    div2D u x = TauCeti.PDE.divVec u x := by
  rw [TauCeti.PDE.divVec_eq_sum_single hu, Fin.sum_univ_two, div2D_def]
  simp_rw [partialDeriv2_def]

lemma partialDeriv2_comm {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    partialDeriv2 0 (partialDeriv2 1 f) x = partialDeriv2 1 (partialDeriv2 0 f) x := by
  have hdiff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : fderiv ℝ (partialDeriv2 1 f) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single 1 1) := by
    have heq : partialDeriv2 1 f = fun y ↦ (fderiv ℝ f y) (EuclideanSpace.single 1 1) := by
      ext y; rw [partialDeriv2_def]
    rw [heq, fderiv_clm_apply hdiff.differentiableAt (differentiableAt_const _)]
    ext v; simp
  have h0 : fderiv ℝ (partialDeriv2 0 f) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single 0 1) := by
    have heq : partialDeriv2 0 f = fun y ↦ (fderiv ℝ f y) (EuclideanSpace.single 0 1) := by
      ext y; rw [partialDeriv2_def]
    rw [heq, fderiv_clm_apply hdiff.differentiableAt (differentiableAt_const _)]
    ext v; simp
  have hsymm := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num)
  simp only [partialDeriv2_def, h1, h0, ContinuousLinearMap.flip_apply]
  exact hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

lemma partialDeriv2_zero (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (0 : Vec2 → ℝ) x = 0 := by
  simp [partialDeriv2_def]

lemma partialDeriv2_const (c : ℝ) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv2_def]

lemma partialDeriv2_neg (f : Vec2 → ℝ) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ -f y) x = -partialDeriv2 i f x := by
  have heq : (fun y ↦ -f y) = -f := rfl
  simp [partialDeriv2_def, heq, fderiv_neg]

lemma partialDeriv2_add {f g : Vec2 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ f y + g y) x = partialDeriv2 i f x + partialDeriv2 i g x := by
  have heq : (fun y ↦ f y + g y) = f + g := rfl
  simp [partialDeriv2_def, heq, fderiv_add hf.differentiableAt hg.differentiableAt]

lemma partialDeriv2_sub {f g : Vec2 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ f y - g y) x = partialDeriv2 i f x - partialDeriv2 i g x := by
  have heq : (fun y ↦ f y - g y) = f - g := rfl
  simp [partialDeriv2_def, heq, fderiv_sub hf.differentiableAt hg.differentiableAt]

lemma partialDeriv2_const_mul (c : ℝ) {f : Vec2 → ℝ}
    (hf : Differentiable ℝ f) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ c * f y) x = c * partialDeriv2 i f x := by
  have heq : (fun y ↦ c * f y) = c • f := by ext y; simp [smul_eq_mul]
  simp [partialDeriv2_def, heq, fderiv_const_smul hf.differentiableAt]

lemma grad2D_zero (x : Vec2) : grad2D (0 : Vec2 → ℝ) x = 0 := by
  ext i; simp [grad2D_apply, partialDeriv2_zero]

lemma grad2D_const (c : ℝ) (x : Vec2) : grad2D (fun _ ↦ c) x = 0 := by
  ext i; simp [grad2D_apply, partialDeriv2_const]

lemma grad2D_neg (f : Vec2 → ℝ) (x : Vec2) :
    grad2D (fun y ↦ -f y) x = -grad2D f x := by
  ext i; simp [grad2D_apply, partialDeriv2_neg]

lemma grad2D_add {f g : Vec2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Vec2) :
    grad2D (fun y ↦ f y + g y) x = grad2D f x + grad2D g x := by
  ext i; simp [grad2D_apply, partialDeriv2_add hf hg]

lemma grad2D_sub {f g : Vec2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Vec2) :
    grad2D (fun y ↦ f y - g y) x = grad2D f x - grad2D g x := by
  ext i; simp [grad2D_apply, partialDeriv2_sub hf hg]

lemma grad2D_smul (c : ℝ) {f : Vec2 → ℝ} (hf : Differentiable ℝ f) (x : Vec2) :
    grad2D (fun y ↦ c * f y) x = c • grad2D f x := by
  ext i; simp [grad2D_apply, partialDeriv2_const_mul c hf]

/-- For `C²` velocity `u` and `C¹` pressure `p`, the stress-tensor divergence form
`-\mathrm{div}(\mu \nabla \mathbf{u} - p \mathbf{I})` (`\label{eq:momentum-balance}`) equals
`-\mu \Delta \mathbf{u} + \nabla p`. -/
theorem neg_matrixDiv2D_stress_eq {u : Vec2 → Vec2} (hu : ContDiff ℝ 2 u)
    {p : Vec2 → ℝ} (hp : ContDiff ℝ 1 p) (mu : ℝ) (x : Vec2) :
    -matrixDiv2D (fun y ↦ mu • jacobian2D u y - p y • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x =
      -mu • laplacianVec2D u x + grad2D p x := by
  have hu_comp : ∀ i : Fin 2, ContDiff ℝ 2 (fun y ↦ u y i) := fun i ↦
    (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hd_u : ∀ i j : Fin 2, Differentiable ℝ (partialDeriv2 j (fun y ↦ u y i)) := fun i j ↦
    (((hu_comp i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hd_p : Differentiable ℝ p := hp.differentiable (by norm_num)
  ext i
  rw [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    laplacianVec2D_apply, grad2D_apply, matrixDiv2D]
  fin_cases i <;> dsimp
  · change -(partialDeriv2 0 (fun y ↦ mu * partialDeriv2 0 (fun z ↦ u z 0) y - p y * 1) x +
        partialDeriv2 1 (fun y ↦ mu * partialDeriv2 1 (fun z ↦ u z 0) y - p y * 0) x) =
      -mu * laplacianScalar2D (fun y ↦ u y 0) x + partialDeriv2 0 p x
    simp only [mul_one, mul_zero, sub_zero]
    rw [partialDeriv2_sub ((hd_u 0 0).const_mul mu) hd_p,
      partialDeriv2_const_mul mu (hd_u 0 0), partialDeriv2_const_mul mu (hd_u 0 1),
      laplacianScalar2D]
    ring
  · change -(partialDeriv2 0 (fun y ↦ mu * partialDeriv2 0 (fun z ↦ u z 1) y - p y * 0) x +
        partialDeriv2 1 (fun y ↦ mu * partialDeriv2 1 (fun z ↦ u z 1) y - p y * 1) x) =
      -mu * laplacianScalar2D (fun y ↦ u y 1) x + partialDeriv2 1 p x
    simp only [mul_one, mul_zero, sub_zero]
    rw [partialDeriv2_sub ((hd_u 1 1).const_mul mu) hd_p,
      partialDeriv2_const_mul mu (hd_u 1 0), partialDeriv2_const_mul mu (hd_u 1 1),
      laplacianScalar2D]
    ring

/-- Exactness of the 2D de Rham sequence (`\label{eq:2Dcomplex}`):
`\mathrm{div}(\mathrm{curl}\,p) = 0` for any `C²` scalar field `p`. -/
theorem div2D_curlScalar2D {p : Vec2 → ℝ} (hp : ContDiff ℝ 2 p) (x : Vec2) :
    div2D (curlScalar2D p) x = 0 := by
  rw [div2D_def]
  have hc0 : (fun y ↦ curlScalar2D p y 0) = fun y ↦ -partialDeriv2 1 p y := by
    ext y; rw [curlScalar2D_zero]
  have hc1 : (fun y ↦ curlScalar2D p y 1) = fun y ↦ partialDeriv2 0 p y := by
    ext y; rw [curlScalar2D_one]
  rw [hc0, hc1, partialDeriv2_neg, partialDeriv2_comm hp x]
  ring

/-- Exactness at the first stage of the 2D de Rham sequence (`\label{eq:2Dcomplex}`):
`\mathrm{curl}(\nabla p) = 0` for any `C²` scalar field `p`. -/
theorem curlVec2D_grad2D {p : Vec2 → ℝ} (hp : ContDiff ℝ 2 p) (x : Vec2) :
    curlVec2D (grad2D p) x = 0 := by
  rw [curlVec2D_def]
  have hg0 : (fun y ↦ grad2D p y 0) = fun y ↦ partialDeriv2 0 p y := by
    ext y; rw [grad2D_apply]
  have hg1 : (fun y ↦ grad2D p y 1) = fun y ↦ partialDeriv2 1 p y := by
    ext y; rw [grad2D_apply]
  rw [hg0, hg1, partialDeriv2_comm hp x, sub_self]

/-- Vector-calculus identity (`NumericalMethods.tex:49`):
`-\mu \Delta \mathbf{u} = \mathrm{curl}(\mu\,\mathrm{curl}\,\mathbf{u}) -
  \nabla(\mu\,\mathrm{div}\,\mathbf{u})`. -/
theorem neg_mu_laplacian_eq_curl_curl_sub_grad_div {u : Vec2 → Vec2}
    (hu : ContDiff ℝ 2 u) (mu : ℝ) (x : Vec2) :
    -mu • laplacianVec2D u x =
      curlScalar2D (fun y ↦ mu * curlVec2D u y) x - grad2D (fun y ↦ mu * div2D u y) x := by
  have hu0 : ContDiff ℝ 2 (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hu1 : ContDiff ℝ 2 (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hd00 : Differentiable ℝ (partialDeriv2 0 (fun y ↦ u y 0)) :=
    ((hu0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hd10 : Differentiable ℝ (partialDeriv2 1 (fun y ↦ u y 0)) :=
    ((hu0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hd01 : Differentiable ℝ (partialDeriv2 0 (fun y ↦ u y 1)) :=
    ((hu1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hd11 : Differentiable ℝ (partialDeriv2 1 (fun y ↦ u y 1)) :=
    ((hu1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hcurl_diff : Differentiable ℝ (curlVec2D u) := by
    have heq : curlVec2D u =
        fun y ↦ partialDeriv2 1 (fun z ↦ u z 0) y - partialDeriv2 0 (fun z ↦ u z 1) y := by
      ext y; rw [curlVec2D_def]
    rw [heq]; exact hd10.sub hd01
  have hdiv_diff : Differentiable ℝ (div2D u) := by
    have heq : div2D u =
        fun y ↦ partialDeriv2 0 (fun z ↦ u z 0) y + partialDeriv2 1 (fun z ↦ u z 1) y := by
      ext y; rw [div2D_def]
    rw [heq]; exact hd00.add hd11
  have hc : curlVec2D u =
      fun y ↦ partialDeriv2 1 (fun z ↦ u z 0) y - partialDeriv2 0 (fun z ↦ u z 1) y := by
    ext y; rw [curlVec2D_def]
  have hd : div2D u =
      fun y ↦ partialDeriv2 0 (fun z ↦ u z 0) y + partialDeriv2 1 (fun z ↦ u z 1) y := by
    ext y; rw [div2D_def]
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, laplacianVec2D_apply, laplacianScalar2D,
    PiLp.sub_apply, grad2D_apply]
  fin_cases i <;> dsimp
  · rw [curlScalar2D_zero, partialDeriv2_const_mul mu hcurl_diff,
      partialDeriv2_const_mul mu hdiv_diff, hc, hd, partialDeriv2_sub hd10 hd01,
      partialDeriv2_add hd00 hd11, partialDeriv2_comm hu1 x]
    ring
  · rw [curlScalar2D_one, partialDeriv2_const_mul mu hcurl_diff,
      partialDeriv2_const_mul mu hdiv_diff, hc, hd, partialDeriv2_sub hd10 hd01,
      partialDeriv2_add hd00 hd11, partialDeriv2_comm hu0 x]
    ring

/-- Strong velocity-pressure Stokes system (`\label{eq:momentum-balance}`–`\label{eq:BCu}`). -/
def IsStrongStokesSolution2D (Omega bdryOmega : Set Vec2) (mu : ℝ)
    (f g u : Vec2 → Vec2) (p : Vec2 → ℝ) : Prop :=
  (∀ x ∈ Omega, -mu • laplacianVec2D u x + grad2D p x = f x) ∧
  (∀ x ∈ Omega, div2D u x = 0) ∧
  (∀ x ∈ bdryOmega, u x = g x)

/-- Strong vorticity-velocity-pressure Stokes system (`\label{eq:curlStokes}`). -/
def IsStrongVorticityStokesSolution2D (Omega bdryOmega : Set Vec2) (mu : ℝ)
    (f g : Vec2 → Vec2) (omega : Vec2 → ℝ) (u : Vec2 → Vec2) (p : Vec2 → ℝ) : Prop :=
  (∀ x ∈ Omega, mu⁻¹ * omega x - curlVec2D u x = 0) ∧
  (∀ x ∈ Omega, curlScalar2D omega x + grad2D p x = f x) ∧
  (∀ x ∈ Omega, div2D u x = 0) ∧
  (∀ x ∈ bdryOmega, u x = g x)

/-- Equivalence of velocity-pressure Stokes `(1)`–`(3)` and vorticity-velocity-pressure Stokes
`(17)` for smooth solutions on an open domain `\Omega` with `\mu \ne 0` and
`\omega = \mu\,\mathrm{curl}\,\mathbf{u}`. -/
theorem strongStokes_iff_strongVorticityStokes {Omega bdryOmega : Set Vec2}
    (hOmega : IsOpen Omega) {mu : ℝ} (hmu : mu ≠ 0) {f g u : Vec2 → Vec2}
    (hu : ContDiff ℝ 2 u) {p : Vec2 → ℝ} :
    IsStrongStokesSolution2D Omega bdryOmega mu f g u p ↔
      IsStrongVorticityStokesSolution2D Omega bdryOmega mu f g
        (fun x ↦ mu * curlVec2D u x) u p := by
  have hgrad_div_zero : ∀ (_ : ∀ x ∈ Omega, div2D u x = 0),
      ∀ x ∈ Omega, grad2D (fun y ↦ mu * div2D u y) x = 0 := by
    intro hdiv x hx
    have hev : (fun y ↦ mu * div2D u y) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hOmega.mem_nhds hx) fun y hy ↦ by simp [hdiv y hy]
    ext i
    simp [grad2D_apply, partialDeriv2_def, hev.fderiv_eq]
  constructor
  · rintro ⟨hmom, hdiv, hbc⟩
    refine ⟨fun x _ ↦ by field_simp [hmu]; ring, fun x hx ↦ ?_, hdiv, hbc⟩
    have hid := neg_mu_laplacian_eq_curl_curl_sub_grad_div hu mu x
    rw [hgrad_div_zero hdiv x hx, sub_zero] at hid
    rw [← hid]
    exact hmom x hx
  · rintro ⟨_, hmom, hdiv, hbc⟩
    refine ⟨fun x hx ↦ ?_, hdiv, hbc⟩
    have hid := neg_mu_laplacian_eq_curl_curl_sub_grad_div hu mu x
    rw [hgrad_div_zero hdiv x hx, sub_zero] at hid
    rw [hid]
    exact hmom x hx

/-! ### 3. Continuous 3D Differential Operators, de Rham Complex, and Stokes (Section 7.4) -/

/-- Coordinate partial derivative `\partial_i f(x)` on `Vec3`. -/
noncomputable def partialDeriv3 (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Scalar gradient `\nabla p` on `Vec3`. -/
noncomputable def grad3D (p : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun i ↦ partialDeriv3 i p x)

/-- Vector divergence `\mathrm{div}\,\mathbf{u}` on `Vec3`. -/
noncomputable def div3D (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialDeriv3 0 (fun y ↦ u y 0) x + partialDeriv3 1 (fun y ↦ u y 1) x +
    partialDeriv3 2 (fun y ↦ u y 2) x

/-- Vector curl `\nabla \times \mathbf{u}` on `Vec3` (`\label{eq:3Dcomplex}`). -/
noncomputable def curl3D (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  vec3
    (partialDeriv3 1 (fun y ↦ u y 2) x - partialDeriv3 2 (fun y ↦ u y 1) x)
    (partialDeriv3 2 (fun y ↦ u y 0) x - partialDeriv3 0 (fun y ↦ u y 2) x)
    (partialDeriv3 0 (fun y ↦ u y 1) x - partialDeriv3 1 (fun y ↦ u y 0) x)

/-- Three-dimensional Euclidean cross product `\mathbf{a} \times \mathbf{b}`
(`\label{sec:mC_3D}`). -/
def cross3D (a b : Vec3) : Vec3 :=
  vec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

/-- Componentwise vector Laplacian `\Delta \mathbf{u}` on `Vec3`. -/
noncomputable def laplacianVec3D (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun i ↦ partialDeriv3 0 (partialDeriv3 0 (fun y ↦ u y i)) x +
    partialDeriv3 1 (partialDeriv3 1 (fun y ↦ u y i)) x +
    partialDeriv3 2 (partialDeriv3 2 (fun y ↦ u y i)) x)

lemma partialDeriv3_def (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    partialDeriv3 i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rw [partialDeriv3]

@[simp] lemma grad3D_apply (p : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    grad3D p x i = partialDeriv3 i p x := by rw [grad3D]

lemma div3D_def (u : Vec3 → Vec3) (x : Vec3) :
    div3D u x = partialDeriv3 0 (fun y ↦ u y 0) x + partialDeriv3 1 (fun y ↦ u y 1) x +
      partialDeriv3 2 (fun y ↦ u y 2) x := by rw [div3D]

lemma curl3D_def (u : Vec3 → Vec3) (x : Vec3) :
    curl3D u x = vec3
      (partialDeriv3 1 (fun y ↦ u y 2) x - partialDeriv3 2 (fun y ↦ u y 1) x)
      (partialDeriv3 2 (fun y ↦ u y 0) x - partialDeriv3 0 (fun y ↦ u y 2) x)
      (partialDeriv3 0 (fun y ↦ u y 1) x - partialDeriv3 1 (fun y ↦ u y 0) x) := by
  rw [curl3D]

@[simp] lemma laplacianVec3D_apply (u : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    laplacianVec3D u x i =
      partialDeriv3 0 (partialDeriv3 0 (fun y ↦ u y i)) x +
      partialDeriv3 1 (partialDeriv3 1 (fun y ↦ u y i)) x +
      partialDeriv3 2 (partialDeriv3 2 (fun y ↦ u y i)) x := by rw [laplacianVec3D]

lemma div3D_eq_divVec {u : Vec3 → Vec3} {x : Vec3} (hu : DifferentiableAt ℝ u x) :
    div3D u x = TauCeti.PDE.divVec u x := by
  rw [TauCeti.PDE.divVec_eq_sum_single hu, Fin.sum_univ_three, div3D_def]
  simp_rw [partialDeriv3_def]

lemma partialDeriv3_comm {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : Vec3) :
    partialDeriv3 i (partialDeriv3 j f) x = partialDeriv3 j (partialDeriv3 i f) x := by
  have hdiff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hj : fderiv ℝ (partialDeriv3 j f) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1) := by
    have heq : partialDeriv3 j f = fun y ↦ (fderiv ℝ f y) (EuclideanSpace.single j 1) := by
      ext y; rw [partialDeriv3_def]
    rw [heq, fderiv_clm_apply hdiff.differentiableAt (differentiableAt_const _)]
    ext v; simp
  have hi : fderiv ℝ (partialDeriv3 i f) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single i 1) := by
    have heq : partialDeriv3 i f = fun y ↦ (fderiv ℝ f y) (EuclideanSpace.single i 1) := by
      ext y; rw [partialDeriv3_def]
    rw [heq, fderiv_clm_apply hdiff.differentiableAt (differentiableAt_const _)]
    ext v; simp
  have hsymm := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num)
  simp only [partialDeriv3_def, hj, hi, ContinuousLinearMap.flip_apply]
  exact hsymm.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma partialDeriv3_zero (i : Fin 3) (x : Vec3) :
    partialDeriv3 i (0 : Vec3 → ℝ) x = 0 := by
  simp [partialDeriv3_def]

lemma partialDeriv3_const (c : ℝ) (i : Fin 3) (x : Vec3) :
    partialDeriv3 i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv3_def]

lemma partialDeriv3_neg (f : Vec3 → ℝ) (i : Fin 3) (x : Vec3) :
    partialDeriv3 i (fun y ↦ -f y) x = -partialDeriv3 i f x := by
  have heq : (fun y ↦ -f y) = -f := rfl
  simp [partialDeriv3_def, heq, fderiv_neg]

lemma partialDeriv3_add {f g : Vec3 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 3) (x : Vec3) :
    partialDeriv3 i (fun y ↦ f y + g y) x = partialDeriv3 i f x + partialDeriv3 i g x := by
  have heq : (fun y ↦ f y + g y) = f + g := rfl
  simp [partialDeriv3_def, heq, fderiv_add hf.differentiableAt hg.differentiableAt]

lemma partialDeriv3_sub {f g : Vec3 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 3) (x : Vec3) :
    partialDeriv3 i (fun y ↦ f y - g y) x = partialDeriv3 i f x - partialDeriv3 i g x := by
  have heq : (fun y ↦ f y - g y) = f - g := rfl
  simp [partialDeriv3_def, heq, fderiv_sub hf.differentiableAt hg.differentiableAt]

lemma partialDeriv3_const_mul (c : ℝ) {f : Vec3 → ℝ}
    (hf : Differentiable ℝ f) (i : Fin 3) (x : Vec3) :
    partialDeriv3 i (fun y ↦ c * f y) x = c * partialDeriv3 i f x := by
  have heq : (fun y ↦ c * f y) = c • f := by ext y; simp [smul_eq_mul]
  simp [partialDeriv3_def, heq, fderiv_const_smul hf.differentiableAt]

/-- Exactness of the first stage of the 3D de Rham complex (`\label{eq:3Dcomplex}`):
`\nabla \times (\nabla p) = \mathbf{0}` for any `C²` scalar field `p`. -/
theorem curl3D_grad3D {p : Vec3 → ℝ} (hp : ContDiff ℝ 2 p) (x : Vec3) :
    curl3D (grad3D p) x = 0 := by
  ext i
  have hg : ∀ j : Fin 3, (fun y ↦ grad3D p y j) = fun y ↦ partialDeriv3 j p y := fun j ↦ by
    ext y; rw [grad3D_apply]
  rw [curl3D_def]
  fin_cases i <;> dsimp
  · rw [vec3_zero, hg 2, hg 1, partialDeriv3_comm hp 1 2, sub_self]
  · rw [vec3_one, hg 0, hg 2, partialDeriv3_comm hp 2 0, sub_self]
  · rw [vec3_two, hg 1, hg 0, partialDeriv3_comm hp 0 1, sub_self]

/-- Exactness of the second stage of the 3D de Rham complex (`\label{eq:3Dcomplex}`):
`\mathrm{div}(\nabla \times \mathbf{u}) = 0` for any `C²` vector field `\mathbf{u}`. -/
theorem div3D_curl3D {u : Vec3 → Vec3} (hu : ContDiff ℝ 2 u) (x : Vec3) :
    div3D (curl3D u) x = 0 := by
  have huc : ∀ c : Fin 3, ContDiff ℝ 2 (fun y ↦ u y c) := fun c ↦
    (EuclideanSpace.proj c : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have hd : ∀ c j : Fin 3, Differentiable ℝ (partialDeriv3 j (fun y ↦ u y c)) := fun c j ↦
    (((huc c).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  rw [div3D_def]
  have hc0 : (fun y ↦ curl3D u y 0) =
      fun y ↦ partialDeriv3 1 (fun z ↦ u z 2) y - partialDeriv3 2 (fun z ↦ u z 1) y := by
    ext y; rw [curl3D_def, vec3_zero]
  have hc1 : (fun y ↦ curl3D u y 1) =
      fun y ↦ partialDeriv3 2 (fun z ↦ u z 0) y - partialDeriv3 0 (fun z ↦ u z 2) y := by
    ext y; rw [curl3D_def, vec3_one]
  have hc2 : (fun y ↦ curl3D u y 2) =
      fun y ↦ partialDeriv3 0 (fun z ↦ u z 1) y - partialDeriv3 1 (fun z ↦ u z 0) y := by
    ext y; rw [curl3D_def, vec3_two]
  rw [hc0, hc1, hc2, partialDeriv3_sub (hd 2 1) (hd 1 2),
    partialDeriv3_sub (hd 0 2) (hd 2 0), partialDeriv3_sub (hd 1 0) (hd 0 1)]
  rw [partialDeriv3_comm (huc 2) 0 1, partialDeriv3_comm (huc 0) 1 2,
    partialDeriv3_comm (huc 1) 0 2]
  ring

/-- 3D vector-calculus identity (`\label{sec:mC_3D}`):
`-\mu \Delta \mathbf{u} = \mathrm{curl}(\mu\,\mathrm{curl}\,\mathbf{u}) -
  \nabla(\mu\,\mathrm{div}\,\mathbf{u})`. -/
theorem neg_mu_laplacian_eq_curl_curl_sub_grad_div_3D {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) (mu : ℝ) (x : Vec3) :
    -mu • laplacianVec3D u x =
      curl3D (fun y ↦ mu • curl3D u y) x - grad3D (fun y ↦ mu * div3D u y) x := by
  have huc : ∀ c : Fin 3, ContDiff ℝ 2 (fun y ↦ u y c) := fun c ↦
    (EuclideanSpace.proj c : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have hd : ∀ c j : Fin 3, Differentiable ℝ (partialDeriv3 j (fun y ↦ u y c)) := fun c j ↦
    (((huc c).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have h2 : (fun y ↦ curl3D u y 2) =
      fun y ↦ partialDeriv3 0 (fun z ↦ u z 1) y - partialDeriv3 1 (fun z ↦ u z 0) y := by
    ext y; rw [curl3D_def, vec3_two]
  have h1 : (fun y ↦ curl3D u y 1) =
      fun y ↦ partialDeriv3 2 (fun z ↦ u z 0) y - partialDeriv3 0 (fun z ↦ u z 2) y := by
    ext y; rw [curl3D_def, vec3_one]
  have h0 : (fun y ↦ curl3D u y 0) =
      fun y ↦ partialDeriv3 1 (fun z ↦ u z 2) y - partialDeriv3 2 (fun z ↦ u z 1) y := by
    ext y; rw [curl3D_def, vec3_zero]
  have hc_diff : ∀ i : Fin 3, Differentiable ℝ (fun y ↦ curl3D u y i) := by
    intro i; fin_cases i <;> dsimp
    · rw [h0]; exact (hd 2 1).sub (hd 1 2)
    · rw [h1]; exact (hd 0 2).sub (hd 2 0)
    · rw [h2]; exact (hd 1 0).sub (hd 0 1)
  have hdiv : div3D u = fun y ↦ partialDeriv3 0 (fun z ↦ u z 0) y +
      partialDeriv3 1 (fun z ↦ u z 1) y + partialDeriv3 2 (fun z ↦ u z 2) y := by
    ext y; rw [div3D_def]
  have hdiv01 : Differentiable ℝ (fun y ↦ partialDeriv3 0 (fun z ↦ u z 0) y +
      partialDeriv3 1 (fun z ↦ u z 1) y) := (hd 0 0).add (hd 1 1)
  have hdiv_diff : Differentiable ℝ (div3D u) := by
    rw [hdiv]; exact hdiv01.add (hd 2 2)
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, laplacianVec3D_apply,
    PiLp.sub_apply, curl3D_def, grad3D_apply]
  fin_cases i <;> dsimp
  · rw [vec3_zero, partialDeriv3_const_mul mu (hc_diff 2),
      partialDeriv3_const_mul mu (hc_diff 1), partialDeriv3_const_mul mu hdiv_diff,
      h2, h1, hdiv, partialDeriv3_sub (hd 1 0) (hd 0 1), partialDeriv3_sub (hd 0 2) (hd 2 0),
      partialDeriv3_add hdiv01 (hd 2 2), partialDeriv3_add (hd 0 0) (hd 1 1),
      partialDeriv3_comm (huc 1) 1 0, partialDeriv3_comm (huc 2) 2 0]
    ring
  · rw [vec3_one, partialDeriv3_const_mul mu (hc_diff 0),
      partialDeriv3_const_mul mu (hc_diff 2), partialDeriv3_const_mul mu hdiv_diff,
      h0, h2, hdiv, partialDeriv3_sub (hd 2 1) (hd 1 2), partialDeriv3_sub (hd 1 0) (hd 0 1),
      partialDeriv3_add hdiv01 (hd 2 2), partialDeriv3_add (hd 0 0) (hd 1 1),
      partialDeriv3_comm (huc 0) 0 1, partialDeriv3_comm (huc 2) 2 1]
    ring
  · rw [vec3_two, partialDeriv3_const_mul mu (hc_diff 1),
      partialDeriv3_const_mul mu (hc_diff 0), partialDeriv3_const_mul mu hdiv_diff,
      h1, h0, hdiv, partialDeriv3_sub (hd 0 2) (hd 2 0), partialDeriv3_sub (hd 2 1) (hd 1 2),
      partialDeriv3_add hdiv01 (hd 2 2), partialDeriv3_add (hd 0 0) (hd 1 1),
      partialDeriv3_comm (huc 0) 0 2, partialDeriv3_comm (huc 1) 1 2]
    ring

/-- Strong 3D velocity-pressure Stokes system (`\label{sec:mC_3D}`). -/
def IsStrongStokesSolution3D (Omega bdryOmega : Set Vec3) (mu : ℝ)
    (f g u : Vec3 → Vec3) (p : Vec3 → ℝ) : Prop :=
  (∀ x ∈ Omega, -mu • laplacianVec3D u x + grad3D p x = f x) ∧
  (∀ x ∈ Omega, div3D u x = 0) ∧
  (∀ x ∈ bdryOmega, u x = g x)

/-- Strong 3D vorticity-velocity-pressure Stokes system (`\label{sec:mC_3D}`). -/
def IsStrongVorticityStokesSolution3D (Omega bdryOmega : Set Vec3) (mu : ℝ)
    (f g omega u : Vec3 → Vec3) (p : Vec3 → ℝ) : Prop :=
  (∀ x ∈ Omega, mu⁻¹ • omega x - curl3D u x = 0) ∧
  (∀ x ∈ Omega, curl3D omega x + grad3D p x = f x) ∧
  (∀ x ∈ Omega, div3D u x = 0) ∧
  (∀ x ∈ bdryOmega, u x = g x)

/-- Equivalence of 3D velocity-pressure and vorticity-velocity-pressure Stokes systems for smooth
solutions on an open domain `\Omega` with `\mu \ne 0` and
`\boldsymbol{\omega} = \mu \nabla \times \mathbf{u}`. -/
theorem strongStokes3D_iff_strongVorticityStokes3D {Omega bdryOmega : Set Vec3}
    (hOmega : IsOpen Omega) {mu : ℝ} (hmu : mu ≠ 0) {f g u : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) {p : Vec3 → ℝ} :
    IsStrongStokesSolution3D Omega bdryOmega mu f g u p ↔
      IsStrongVorticityStokesSolution3D Omega bdryOmega mu f g
        (fun x ↦ mu • curl3D u x) u p := by
  have hgrad_div_zero : ∀ (_ : ∀ x ∈ Omega, div3D u x = 0),
      ∀ x ∈ Omega, grad3D (fun y ↦ mu * div3D u y) x = 0 := by
    intro hdiv x hx
    have hev : (fun y ↦ mu * div3D u y) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hOmega.mem_nhds hx) fun y hy ↦ by simp [hdiv y hy]
    ext i
    simp [grad3D_apply, partialDeriv3_def, hev.fderiv_eq]
  constructor
  · rintro ⟨hmom, hdiv, hbc⟩
    refine ⟨fun x _ ↦ by simp [smul_smul, inv_mul_cancel₀ hmu], fun x hx ↦ ?_, hdiv, hbc⟩
    have hid := neg_mu_laplacian_eq_curl_curl_sub_grad_div_3D hu mu x
    rw [hgrad_div_zero hdiv x hx, sub_zero] at hid
    rw [← hid]
    exact hmom x hx
  · rintro ⟨_, hmom, hdiv, hbc⟩
    refine ⟨fun x hx ↦ ?_, hdiv, hbc⟩
    have hid := neg_mu_laplacian_eq_curl_curl_sub_grad_div_3D hu mu x
    rw [hgrad_div_zero hdiv x hx, sub_zero] at hid
    rw [hid]
    exact hmom x hx

lemma div2D_zero (x : Vec2) : div2D (0 : Vec2 → Vec2) x = 0 := by
  simp [div2D_def, partialDeriv2_const]

lemma div2D_neg (u : Vec2 → Vec2) (x : Vec2) :
    div2D (fun y ↦ -u y) x = -div2D u x := by
  simp [div2D_def, partialDeriv2_neg]
  ring

lemma div2D_add {u v : Vec2 → Vec2} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (x : Vec2) :
    div2D (fun y ↦ u y + v y) x = div2D u x + div2D v x := by
  have hu0 : Differentiable ℝ (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  have hu1 : Differentiable ℝ (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  have hv0 : Differentiable ℝ (fun y ↦ v y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiable.comp hv
  have hv1 : Differentiable ℝ (fun y ↦ v y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiable.comp hv
  simp only [div2D_def, PiLp.add_apply]
  rw [partialDeriv2_add hu0 hv0, partialDeriv2_add hu1 hv1]
  ring

lemma div2D_smul (c : ℝ) {u : Vec2 → Vec2} (hu : Differentiable ℝ u) (x : Vec2) :
    div2D (fun y ↦ c • u y) x = c * div2D u x := by
  have hu0 : Differentiable ℝ (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  have hu1 : Differentiable ℝ (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  simp only [div2D_def, PiLp.smul_apply, smul_eq_mul]
  rw [partialDeriv2_const_mul c hu0, partialDeriv2_const_mul c hu1]
  ring

lemma curlVec2D_zero (x : Vec2) : curlVec2D (0 : Vec2 → Vec2) x = 0 := by
  simp [curlVec2D_def, partialDeriv2_const]

lemma curlVec2D_neg (u : Vec2 → Vec2) (x : Vec2) :
    curlVec2D (fun y ↦ -u y) x = -curlVec2D u x := by
  simp [curlVec2D_def, partialDeriv2_neg]
  ring

lemma curlVec2D_add {u v : Vec2 → Vec2} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (x : Vec2) :
    curlVec2D (fun y ↦ u y + v y) x = curlVec2D u x + curlVec2D v x := by
  have hu0 : Differentiable ℝ (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  have hu1 : Differentiable ℝ (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  have hv0 : Differentiable ℝ (fun y ↦ v y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiable.comp hv
  have hv1 : Differentiable ℝ (fun y ↦ v y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiable.comp hv
  simp only [curlVec2D_def, PiLp.add_apply]
  rw [partialDeriv2_add hu0 hv0, partialDeriv2_add hu1 hv1]
  ring

lemma curlVec2D_smul (c : ℝ) {u : Vec2 → Vec2} (hu : Differentiable ℝ u) (x : Vec2) :
    curlVec2D (fun y ↦ c • u y) x = c * curlVec2D u x := by
  have hu0 : Differentiable ℝ (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  have hu1 : Differentiable ℝ (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  simp only [curlVec2D_def, PiLp.smul_apply, smul_eq_mul]
  rw [partialDeriv2_const_mul c hu0, partialDeriv2_const_mul c hu1]
  ring

lemma curlScalar2D_zero_fun (x : Vec2) : curlScalar2D (0 : Vec2 → ℝ) x = 0 := by
  ext i; fin_cases i <;> simp [partialDeriv2_zero]

lemma curlScalar2D_add {f g : Vec2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Vec2) :
    curlScalar2D (fun y ↦ f y + g y) x = curlScalar2D f x + curlScalar2D g x := by
  rw [curlScalar2D_def, grad2D_add hf hg, map_add, curlScalar2D_def, curlScalar2D_def]

lemma curlScalar2D_smul (c : ℝ) {f : Vec2 → ℝ} (hf : Differentiable ℝ f) (x : Vec2) :
    curlScalar2D (fun y ↦ c * f y) x = c • curlScalar2D f x := by
  rw [curlScalar2D_def, grad2D_smul c hf, map_smul, curlScalar2D_def]

lemma jacobian2D_apply (u : Vec2 → Vec2) (x : Vec2) (i j : Fin 2) :
    jacobian2D u x i j = partialDeriv2 j (fun y ↦ u y i) x := by
  rw [jacobian2D]; rfl

lemma cross3D_def (a b : Vec3) :
    cross3D a b =
      vec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0) := by
  rw [cross3D]

@[simp] lemma cross3D_zero (a b : Vec3) : cross3D a b 0 = a 1 * b 2 - a 2 * b 1 := by
  rw [cross3D_def, vec3_zero]

@[simp] lemma cross3D_one (a b : Vec3) : cross3D a b 1 = a 2 * b 0 - a 0 * b 2 := by
  rw [cross3D_def, vec3_one]

@[simp] lemma cross3D_two (a b : Vec3) : cross3D a b 2 = a 0 * b 1 - a 1 * b 0 := by
  rw [cross3D_def, vec3_two]

lemma grad3D_zero (x : Vec3) : grad3D (0 : Vec3 → ℝ) x = 0 := by
  ext i; simp [grad3D_apply, partialDeriv3_zero]

lemma grad3D_add {f g : Vec3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Vec3) :
    grad3D (fun y ↦ f y + g y) x = grad3D f x + grad3D g x := by
  ext i; simp [grad3D_apply, partialDeriv3_add hf hg]

lemma grad3D_smul (c : ℝ) {f : Vec3 → ℝ} (hf : Differentiable ℝ f) (x : Vec3) :
    grad3D (fun y ↦ c * f y) x = c • grad3D f x := by
  ext i; simp [grad3D_apply, partialDeriv3_const_mul c hf]

lemma div3D_zero (x : Vec3) : div3D (0 : Vec3 → Vec3) x = 0 := by
  simp [div3D_def, partialDeriv3_const]

lemma curl3D_zero (x : Vec3) : curl3D (0 : Vec3 → Vec3) x = 0 := by
  ext i
  rw [curl3D_def]
  fin_cases i <;> simp [partialDeriv3_const]

lemma isStrongStokesSolution2D_iff {Omega bdryOmega : Set Vec2} {mu : ℝ}
    {f g u : Vec2 → Vec2} {p : Vec2 → ℝ} :
    IsStrongStokesSolution2D Omega bdryOmega mu f g u p ↔
      (∀ x ∈ Omega, -mu • laplacianVec2D u x + grad2D p x = f x) ∧
      (∀ x ∈ Omega, div2D u x = 0) ∧
      (∀ x ∈ bdryOmega, u x = g x) := Iff.rfl

lemma isStrongVorticityStokesSolution2D_iff {Omega bdryOmega : Set Vec2} {mu : ℝ}
    {f g : Vec2 → Vec2} {omega : Vec2 → ℝ} {u : Vec2 → Vec2} {p : Vec2 → ℝ} :
    IsStrongVorticityStokesSolution2D Omega bdryOmega mu f g omega u p ↔
      (∀ x ∈ Omega, mu⁻¹ * omega x - curlVec2D u x = 0) ∧
      (∀ x ∈ Omega, curlScalar2D omega x + grad2D p x = f x) ∧
      (∀ x ∈ Omega, div2D u x = 0) ∧
      (∀ x ∈ bdryOmega, u x = g x) := Iff.rfl

lemma isStrongStokesSolution3D_iff {Omega bdryOmega : Set Vec3} {mu : ℝ}
    {f g u : Vec3 → Vec3} {p : Vec3 → ℝ} :
    IsStrongStokesSolution3D Omega bdryOmega mu f g u p ↔
      (∀ x ∈ Omega, -mu • laplacianVec3D u x + grad3D p x = f x) ∧
      (∀ x ∈ Omega, div3D u x = 0) ∧
      (∀ x ∈ bdryOmega, u x = g x) := Iff.rfl

lemma isStrongVorticityStokesSolution3D_iff {Omega bdryOmega : Set Vec3} {mu : ℝ}
    {f g omega u : Vec3 → Vec3} {p : Vec3 → ℝ} :
    IsStrongVorticityStokesSolution3D Omega bdryOmega mu f g omega u p ↔
      (∀ x ∈ Omega, mu⁻¹ • omega x - curl3D u x = 0) ∧
      (∀ x ∈ Omega, curl3D omega x + grad3D p x = f x) ∧
      (∀ x ∈ Omega, div3D u x = 0) ∧
      (∀ x ∈ bdryOmega, u x = g x) := Iff.rfl

end Papers.arxiv_2304_14230
