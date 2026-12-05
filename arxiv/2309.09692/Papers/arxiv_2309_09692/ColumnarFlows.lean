module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomi Saleva, Jukka Tuomela, "A Method for
   Finding Exact Solutions to the 2D and 3D Euler-Boussinesq Equations in Lagrangian
   Coordinates", arXiv:2309.09692, https://arxiv.org/abs/2309.09692v1, DOI:
   https://doi.org/10.1007/s00021-023-00835-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2309_09692.Defs
public import Papers.arxiv_2309_09692.LagrangianModel

/-!
# Section 3: 3D and 2D Columnar Flows

This module formalizes Section 3 of Tomi Saleva and Jukka Tuomela, *A Method for Finding Exact
Solutions to the 2D and 3D Euler--Boussinesq Equations in Lagrangian Coordinates*
(`arXiv:2309.09692v1`), including:

1. 3D columnar flows $\varphi(z, t) = (\varphi_1(z_1, z_2, t), \varphi_2(z_1, z_2, t), a(t) z_3)$
   (`main.tex:329-335`, Eq. (3.1)), their Jacobian determinant, and the
   vanishing of the buoyancy cross product $\nabla \rho \times \nabla(a(t) z_3)$ whenever $\rho$
   depends only on $z_3$.
2. Extended 3D columnar flows
   $\varphi(z, t) = (\varphi_1(z_1, z_2, t), \varphi_2(z_1, z_2, t), f(z_1, z_2, t) + a(t) z_3)$
   with linear vertical stratification $\rho(z) = c_0 z_3$ (`main.tex:335-370`), the invariance
   of $\det(d\varphi)$ and the third vorticity component under adding $f(z_1, z_2, t)$, and the
   exact horizontal vorticity formulas $(h^1)'$ and $-(h^2)'$.
3. The vertical perturbation differential equation $a(t) f'' - (a''(t) + c_0) f = 0$ (Eq.
(3.3)), the reduced temporal Sturm--Liouville equation $y'' + q(t) y = 0$ with
   $q(t) = -(a''(t) + c_0) / a(t)$ (Eq. (3.4)), and the two-mode superposition
   $f(z, t) = a_1(t) f^1(z_1, z_2) + a_2(t) f^2(z_1, z_2)$.
4. The Yakubovich--Shrira stably stratified special case $a(t) = 1$, $c_0 = -N^2$ (Eq. (3.2),
`main.tex:339-344`) and the unstratified special case $c_0 = 0$ (`main.tex:370`).
5. 2D columnar flows $\varphi(z, t) = (\varphi_1(z_1, t), f(z_1, t) + a(t) z_2)$ (Eq. (3.5),
`main.tex:375-379`) and their separated $2 \times 4$ matrix-vector form
   Eq. (3.6) (`\label{2d-col}`, `main.tex:380-393`).

## Source correspondence

* `main.tex:326-371` (Section 3, 3D columnar flows, Eqs. (3.1)--(3.4)).
* `main.tex:375-394` (Section 3, 2D columnar flows, Eqs. (3.5)--(3.6)).
-/

public section

namespace Papers.arxiv_2309_09692

open Matrix BigOperators

/-! ### Section 3.1: 3D Homogeneous and Stratified Columnar Flows (Eq. (3.1)) -/

private lemma vec3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma vec2_ext {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma crossProduct_zero (u w : Fin 3 → ℝ) :
    crossProduct u w 0 = u 1 * w 2 - u 2 * w 1 := rfl

private lemma crossProduct_one (u w : Fin 3 → ℝ) :
    crossProduct u w 1 = u 2 * w 0 - u 0 * w 2 := rfl

private lemma crossProduct_two (u w : Fin 3 → ℝ) :
    crossProduct u w 2 = u 0 * w 1 - u 1 * w 0 := rfl

/-- Basic 3D columnar flow
$\varphi(z, t) = (\varphi_1(z, t), \varphi_2(z, t), a(t) z_3)$ from Eq. (3.1)
(`\label{columnar}`, `main.tex:330-333`), where $\varphi_1, \varphi_2$ depend spatially only on
$(z_1, z_2)$. -/
noncomputable def columnarFlow3D (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![φ₁ z t, φ₂ z t, a t * z 2]

lemma columnarFlow3D_def (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    columnarFlow3D φ₁ φ₂ a z t = ![φ₁ z t, φ₂ z t, a t * z 2] := by
  unfold columnarFlow3D; rfl

@[simp]
lemma columnarFlow3D_zero (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    columnarFlow3D φ₁ φ₂ a z t 0 = φ₁ z t := by
  rw [columnarFlow3D_def]; rfl

@[simp]
lemma columnarFlow3D_one (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    columnarFlow3D φ₁ φ₂ a z t 1 = φ₂ z t := by
  rw [columnarFlow3D_def]; rfl

@[simp]
lemma columnarFlow3D_two (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    columnarFlow3D φ₁ φ₂ a z t 2 = a t * z 2 := by
  rw [columnarFlow3D_def]; rfl

/-- Extended 3D columnar flow
$\varphi(z, t) = (\varphi_1(z, t), \varphi_2(z, t), f(z, t) + a(t) z_3)$ from `main.tex:337`,
where $\varphi_1, \varphi_2, f$ depend spatially only on $(z_1, z_2)$. -/
noncomputable def extendedColumnarFlow3D (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![φ₁ z t, φ₂ z t, f z t + a t * z 2]

lemma extendedColumnarFlow3D_def (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    extendedColumnarFlow3D φ₁ φ₂ f a z t = ![φ₁ z t, φ₂ z t, f z t + a t * z 2] := by
  unfold extendedColumnarFlow3D; rfl

@[simp]
lemma extendedColumnarFlow3D_zero (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    extendedColumnarFlow3D φ₁ φ₂ f a z t 0 = φ₁ z t := by
  rw [extendedColumnarFlow3D_def]; rfl

@[simp]
lemma extendedColumnarFlow3D_one (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    extendedColumnarFlow3D φ₁ φ₂ f a z t 1 = φ₂ z t := by
  rw [extendedColumnarFlow3D_def]; rfl

@[simp]
lemma extendedColumnarFlow3D_two (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    extendedColumnarFlow3D φ₁ φ₂ f a z t 2 = f z t + a t * z 2 := by
  rw [extendedColumnarFlow3D_def]; rfl

/-- When $f = 0$, `extendedColumnarFlow3D` reduces to `columnarFlow3D`. -/
@[simp]
theorem extendedColumnarFlow3D_zero_perturbation (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) :
    extendedColumnarFlow3D φ₁ φ₂ 0 a = columnarFlow3D φ₁ φ₂ a := by
  ext z t i; fin_cases i <;> simp

private lemma spatialGrad_const_mul_coord2 (c : ℝ) (z : Fin 3 → ℝ) :
    spatialGrad (fun w : Fin 3 → ℝ ↦ c * w 2) z = ![0, 0, c] := by
  rw [spatialGrad_const_mul c (differentiableAt_pi.mp differentiableAt_id 2),
    spatialGrad_coord 2 z]
  refine vec3_ext ?_ ?_ ?_ <;>
  · simp [stdBasisVec_apply]

/-- When $\varphi_1$ and $\varphi_2$ are independent of $z_3$ ($\partial_{z_3}\varphi_1 =
\partial_{z_3}\varphi_2 = 0$), the Jacobian determinant of `columnarFlow3D φ₁ φ₂ a` at $(z, t)$
is $a(t)(\partial_{z_1}\varphi_1\, \partial_{z_2}\varphi_2 -
\partial_{z_2}\varphi_1\, \partial_{z_1}\varphi_2)$ (`main.tex:330-334`). -/
theorem det_jacobianMatrix_columnarFlow3D (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ)
    (hφ₁ : partialDeriv 2 (fun w ↦ φ₁ w t) z = 0)
    (hφ₂ : partialDeriv 2 (fun w ↦ φ₂ w t) z = 0) :
    (jacobianMatrix (fun w ↦ columnarFlow3D φ₁ φ₂ a w t) z).det =
      a t * (partialDeriv 0 (fun w ↦ φ₁ w t) z * partialDeriv 1 (fun w ↦ φ₂ w t) z -
        partialDeriv 1 (fun w ↦ φ₁ w t) z * partialDeriv 0 (fun w ↦ φ₂ w t) z) := by
  rw [Matrix.det_fin_three]
  have h22 : partialDeriv 2 (fun w : Fin 3 → ℝ ↦ a t * w 2) z = a t := by
    simpa [spatialGrad_apply] using congr_fun (spatialGrad_const_mul_coord2 (a t) z) 2
  simp only [jacobianMatrix_apply, columnarFlow3D_zero, columnarFlow3D_one, columnarFlow3D_two,
    hφ₁, hφ₂, h22]
  ring

/-- When $\varphi_1, \varphi_2, f$ are independent of $z_3$ ($\partial_{z_3}\varphi_1 =
\partial_{z_3}\varphi_2 = \partial_{z_3} f = 0$), the Jacobian determinant of
`extendedColumnarFlow3D φ₁ φ₂ f a` at $(z, t)$ is
$a(t)(\partial_{z_1}\varphi_1\, \partial_{z_2}\varphi_2 -
\partial_{z_2}\varphi_1\, \partial_{z_1}\varphi_2)$ (`main.tex:346`). -/
theorem det_jacobianMatrix_extendedColumnarFlow3D (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ)
    (hφ₁ : partialDeriv 2 (fun w ↦ φ₁ w t) z = 0)
    (hφ₂ : partialDeriv 2 (fun w ↦ φ₂ w t) z = 0)
    (hf_diff : DifferentiableAt ℝ (fun w ↦ f w t) z)
    (hf : partialDeriv 2 (fun w ↦ f w t) z = 0) :
    (jacobianMatrix (fun w ↦ extendedColumnarFlow3D φ₁ φ₂ f a w t) z).det =
      a t * (partialDeriv 0 (fun w ↦ φ₁ w t) z * partialDeriv 1 (fun w ↦ φ₂ w t) z -
        partialDeriv 1 (fun w ↦ φ₁ w t) z * partialDeriv 0 (fun w ↦ φ₂ w t) z) := by
  rw [Matrix.det_fin_three]
  have hlin_diff : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ a t * w 2) z :=
    (differentiableAt_const (a t)).mul (differentiableAt_pi.mp differentiableAt_id 2)
  have h22 : partialDeriv 2 (fun w : Fin 3 → ℝ ↦ f w t + a t * w 2) z = a t := by
    rw [partialDeriv_add 2 hf_diff hlin_diff, hf, zero_add]
    simpa [spatialGrad_apply] using congr_fun (spatialGrad_const_mul_coord2 (a t) z) 2
  simp only [jacobianMatrix_apply, extendedColumnarFlow3D_zero, extendedColumnarFlow3D_one,
    extendedColumnarFlow3D_two, hφ₁, hφ₂, h22]
  ring

/-- Adding $f(z_1, z_2, t)$ with $\partial_{z_3} f = 0$ in `extendedColumnarFlow3D` does not
change the Jacobian determinant $\det(d\varphi)$ (`main.tex:346`). -/
theorem det_jacobianMatrix_extendedColumnarFlow3D_eq_columnarFlow3D
    (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hφ₁ : partialDeriv 2 (fun w ↦ φ₁ w t) z = 0)
    (hφ₂ : partialDeriv 2 (fun w ↦ φ₂ w t) z = 0)
    (hf_diff : DifferentiableAt ℝ (fun w ↦ f w t) z)
    (hf : partialDeriv 2 (fun w ↦ f w t) z = 0) :
    (jacobianMatrix (fun w ↦ extendedColumnarFlow3D φ₁ φ₂ f a w t) z).det =
      (jacobianMatrix (fun w ↦ columnarFlow3D φ₁ φ₂ a w t) z).det := by
  rw [det_jacobianMatrix_extendedColumnarFlow3D φ₁ φ₂ f a z t hφ₁ hφ₂ hf_diff hf,
    det_jacobianMatrix_columnarFlow3D φ₁ φ₂ a z t hφ₁ hφ₂]

/-- When $\rho$ depends only on $z_3$ ($\partial_{z_1}\rho = \partial_{z_2}\rho = 0$), the
buoyancy cross product $\nabla \rho(z) \times \nabla(a(t) z_3)$ vanishes (`main.tex:334`). -/
theorem crossProduct_spatialGrad_vertical_eq_zero (ρ : (Fin 3 → ℝ) → ℝ) (a : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ)
    (hρ0 : partialDeriv 0 ρ z = 0) (hρ1 : partialDeriv 1 ρ z = 0) :
    crossProduct (spatialGrad ρ z) (spatialGrad (fun w : Fin 3 → ℝ ↦ a t * w 2) z) = 0 := by
  rw [spatialGrad_const_mul_coord2 (a t) z]
  refine vec3_ext ?_ ?_ ?_ <;>
  · simp [crossProduct_zero, crossProduct_one, crossProduct_two, spatialGrad_apply, hρ0, hρ1]

/-- For the 3D columnar flow Eq. (3.1), any density $\rho$ depending only on
$z_3$ ($\partial_{z_1}\rho = \partial_{z_2}\rho = 0$) produces the exact same vorticity left-hand
side as $\rho = 0$ (`main.tex:334-335`). -/
theorem vorticityLHS3D_columnarFlow3D_verticalDensity
    (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) (ρ : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ)
    (hρ0 : partialDeriv 0 ρ z = 0) (hρ1 : partialDeriv 1 ρ z = 0) :
    vorticityLHS3D (columnarFlow3D φ₁ φ₂ a) ρ z t =
      vorticityLHS3D (columnarFlow3D φ₁ φ₂ a) 0 z t := by
  rw [vorticityLHS3D_def, vorticityLHS3D_def]
  have hbuoy : crossProduct (spatialGrad ρ z)
      (spatialGrad (fun w ↦ columnarFlow3D φ₁ φ₂ a w t 2) z) = 0 := by
    simpa using crossProduct_spatialGrad_vertical_eq_zero ρ a z t hρ0 hρ1
  have hzero : crossProduct (spatialGrad (0 : (Fin 3 → ℝ) → ℝ) z)
      (spatialGrad (fun w ↦ columnarFlow3D φ₁ φ₂ a w t 2) z) = 0 := by
    have hg0 : spatialGrad (0 : (Fin 3 → ℝ) → ℝ) z = 0 := spatialGrad_const 0 z
    rw [hg0, LinearMap.map_zero₂]
  rw [hbuoy, hzero]

/-- If `columnarFlow3D φ₁ φ₂ a` solves the homogeneous 3D Euler equations ($\rho = 0$) on $D$, then
for any time-independent density $\rho_0$ depending only on $z_3$ on $D$,
`(columnarFlow3D φ₁ φ₂ a, fun z _ ↦ ρ₀ z)` solves the 3D Euler--Boussinesq equations on $D$
(`main.tex:334-335`). -/
theorem isEulerBoussinesqSolution3D_columnarFlow3D_of_verticalDensity
    (D : Set (Fin 3 → ℝ)) (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (ρ₀ : (Fin 3 → ℝ) → ℝ)
    (hρ0 : ∀ z ∈ D, partialDeriv 0 ρ₀ z = 0)
    (hρ1 : ∀ z ∈ D, partialDeriv 1 ρ₀ z = 0)
    (hEuler : IsEulerBoussinesqSolution3D D (columnarFlow3D φ₁ φ₂ a) 0) :
    IsEulerBoussinesqSolution3D D (columnarFlow3D φ₁ φ₂ a) (fun z _ ↦ ρ₀ z) := by
  rw [isEulerBoussinesqSolution3D_iff] at hEuler ⊢
  rcases hEuler with ⟨hdet, hdet', _, hvort⟩
  refine ⟨hdet, hdet', fun _ _ _ ↦ deriv_const _ _, fun z hz t ↦ ?_⟩
  rw [vorticityLHS3D_columnarFlow3D_verticalDensity φ₁ φ₂ a ρ₀ z t (hρ0 z hz) (hρ1 z hz)]
  exact hvort z hz t

/-! ### Section 3.2: Extended 3D Columnar Flows and Eqs. (3.2)--(3.4) -/

private lemma timeDeriv2Vec_columnarFlow3D_two (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (w : Fin 3 → ℝ) (t : ℝ)
    (ha : ∀ s : ℝ, DifferentiableAt ℝ a s) :
    timeDeriv2Vec (columnarFlow3D φ₁ φ₂ a) w t 2 = deriv (deriv a) t * w 2 := by
  rw [timeDeriv2Vec_apply]
  have h1 : (fun s ↦ deriv (fun τ ↦ columnarFlow3D φ₁ φ₂ a w τ 2) s) =
      fun s ↦ deriv a s * w 2 := by
    ext s; simp only [columnarFlow3D_two]
    exact ((ha s).hasDerivAt.mul_const (w 2)).deriv
  rw [h1, deriv_mul_const_field]

private lemma timeDeriv2Vec_extendedColumnarFlow3D_two
    (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) (w : Fin 3 → ℝ) (t : ℝ)
    (hf : ∀ s : ℝ, DifferentiableAt ℝ (fun τ ↦ f w τ) s)
    (hf' : DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ f w τ) s) t)
    (ha : ∀ s : ℝ, DifferentiableAt ℝ a s)
    (ha' : DifferentiableAt ℝ (deriv a) t) :
    timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 2 =
      deriv (deriv (fun s ↦ f w s)) t + deriv (deriv a) t * w 2 := by
  rw [timeDeriv2Vec_apply]
  have h1 : (fun s ↦ deriv (fun τ ↦ extendedColumnarFlow3D φ₁ φ₂ f a w τ 2) s) =
      fun s ↦ deriv (fun τ ↦ f w τ) s + deriv a s * w 2 := by
    ext s; simp only [extendedColumnarFlow3D_two]
    exact ((hf s).hasDerivAt.add ((ha s).hasDerivAt.mul_const (w 2))).deriv
  rw [h1]
  exact (hf'.hasDerivAt.add (ha'.hasDerivAt.mul_const (w 2))).deriv

private lemma spatialGrad_extendedColumnarFlow3D_two
    (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hf_space : DifferentiableAt ℝ (fun w ↦ f w t) z) :
    spatialGrad (fun w ↦ extendedColumnarFlow3D φ₁ φ₂ f a w t 2) z =
      spatialGrad (fun w ↦ f w t) z + ![0, 0, a t] := by
  have hlin_a : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ a t * w 2) z :=
    (differentiableAt_const (a t)).mul (differentiableAt_pi.mp differentiableAt_id 2)
  change spatialGrad (fun w ↦ f w t + a t * w 2) z = _
  rw [spatialGrad_add hf_space hlin_a, spatialGrad_const_mul_coord2 (a t) z]

private lemma spatialGrad_timeDeriv2Vec_extendedColumnarFlow3D_two
    (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hf''_space : DifferentiableAt ℝ (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z)
    (hf_time : ∀ w : Fin 3 → ℝ, ∀ s : ℝ, DifferentiableAt ℝ (fun τ ↦ f w τ) s)
    (hf'_time : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ f w τ) s) t)
    (ha_time : ∀ s : ℝ, DifferentiableAt ℝ a s)
    (ha'_time : DifferentiableAt ℝ (deriv a) t) :
    spatialGrad (fun w ↦ timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 2) z =
      spatialGrad (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z + ![0, 0, deriv (deriv a) t] := by
  have htd2 : (fun w ↦ timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 2) =
      fun w ↦ deriv (deriv (fun s ↦ f w s)) t + deriv (deriv a) t * w 2 := by
    ext w
    exact timeDeriv2Vec_extendedColumnarFlow3D_two φ₁ φ₂ f a w t
      (hf_time w) (hf'_time w) ha_time ha'_time
  have hlin_a'' : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ deriv (deriv a) t * w 2) z :=
    (differentiableAt_const (deriv (deriv a) t)).mul
      (differentiableAt_pi.mp differentiableAt_id 2)
  rw [htd2, spatialGrad_add hf''_space hlin_a'',
    spatialGrad_const_mul_coord2 (deriv (deriv a) t) z]

/-- First component $(h^1)'$ of the 3D vorticity equation for `extendedColumnarFlow3D` with
$\rho(z) = c_0 z_3$ (`main.tex:347-349`):
$(h^1)' = f_{010}'' a - a'' f_{010} - c_0 f_{010}$. -/
theorem vorticityLHS3D_extendedColumnarFlow3D_zero
    (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) (c₀ : ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hφ₁ : partialDeriv 2 (fun w ↦ φ₁ w t) z = 0)
    (hφ₂ : partialDeriv 2 (fun w ↦ φ₂ w t) z = 0)
    (hφ₁'' : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ φ₁ w s)) t) z = 0)
    (hφ₂'' : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ φ₂ w s)) t) z = 0)
    (hf : partialDeriv 2 (fun w ↦ f w t) z = 0)
    (hf'' : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z = 0)
    (hf_space : DifferentiableAt ℝ (fun w ↦ f w t) z)
    (hf''_space : DifferentiableAt ℝ (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z)
    (hf_time : ∀ w : Fin 3 → ℝ, ∀ s : ℝ, DifferentiableAt ℝ (fun τ ↦ f w τ) s)
    (hf'_time : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ f w τ) s) t)
    (ha_time : ∀ s : ℝ, DifferentiableAt ℝ a s)
    (ha'_time : DifferentiableAt ℝ (deriv a) t) :
    vorticityLHS3D (extendedColumnarFlow3D φ₁ φ₂ f a) (fun w ↦ c₀ * w 2) z t 0 =
      partialDeriv 1 (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z * a t -
        deriv (deriv a) t * partialDeriv 1 (fun w ↦ f w t) z -
        c₀ * partialDeriv 1 (fun w ↦ f w t) z := by
  rw [vorticityLHS3D_def]
  have hg2 := spatialGrad_extendedColumnarFlow3D_two φ₁ φ₂ f a z t hf_space
  have hg2'' := spatialGrad_timeDeriv2Vec_extendedColumnarFlow3D_two φ₁ φ₂ f a z t
    hf''_space hf_time hf'_time ha_time ha'_time
  have htd0 : (fun w ↦ timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 0) =
      fun w ↦ deriv (deriv (fun s ↦ φ₁ w s)) t := by
    ext w; simp [timeDeriv2Vec_apply]
  have htd1 : (fun w ↦ timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 1) =
      fun w ↦ deriv (deriv (fun s ↦ φ₂ w s)) t := by
    ext w; simp [timeDeriv2Vec_apply]
  simp only [Fin.sum_univ_three, Pi.add_apply, crossProduct_zero,
    hg2, hg2'', htd0, htd1, spatialGrad_const_mul_coord2 c₀ z,
    extendedColumnarFlow3D_zero, extendedColumnarFlow3D_one,
    spatialGrad_apply, hφ₁, hφ₂, hφ₁'', hφ₂'', hf, hf'',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Negated second component $-(h^2)'$ of the 3D vorticity equation for `extendedColumnarFlow3D`
with $\rho(z) = c_0 z_3$ (`main.tex:347-350`):
$-(h^2)' = f_{100}'' a - a'' f_{100} - c_0 f_{100}$. -/
theorem vorticityLHS3D_extendedColumnarFlow3D_one
    (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) (c₀ : ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hφ₁ : partialDeriv 2 (fun w ↦ φ₁ w t) z = 0)
    (hφ₂ : partialDeriv 2 (fun w ↦ φ₂ w t) z = 0)
    (hφ₁'' : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ φ₁ w s)) t) z = 0)
    (hφ₂'' : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ φ₂ w s)) t) z = 0)
    (hf : partialDeriv 2 (fun w ↦ f w t) z = 0)
    (hf'' : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z = 0)
    (hf_space : DifferentiableAt ℝ (fun w ↦ f w t) z)
    (hf''_space : DifferentiableAt ℝ (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z)
    (hf_time : ∀ w : Fin 3 → ℝ, ∀ s : ℝ, DifferentiableAt ℝ (fun τ ↦ f w τ) s)
    (hf'_time : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ f w τ) s) t)
    (ha_time : ∀ s : ℝ, DifferentiableAt ℝ a s)
    (ha'_time : DifferentiableAt ℝ (deriv a) t) :
    -vorticityLHS3D (extendedColumnarFlow3D φ₁ φ₂ f a) (fun w ↦ c₀ * w 2) z t 1 =
      partialDeriv 0 (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z * a t -
        deriv (deriv a) t * partialDeriv 0 (fun w ↦ f w t) z -
        c₀ * partialDeriv 0 (fun w ↦ f w t) z := by
  rw [vorticityLHS3D_def]
  have hg2 := spatialGrad_extendedColumnarFlow3D_two φ₁ φ₂ f a z t hf_space
  have hg2'' := spatialGrad_timeDeriv2Vec_extendedColumnarFlow3D_two φ₁ φ₂ f a z t
    hf''_space hf_time hf'_time ha_time ha'_time
  have htd0 : (fun w ↦ timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 0) =
      fun w ↦ deriv (deriv (fun s ↦ φ₁ w s)) t := by
    ext w; simp [timeDeriv2Vec_apply]
  have htd1 : (fun w ↦ timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 1) =
      fun w ↦ deriv (deriv (fun s ↦ φ₂ w s)) t := by
    ext w; simp [timeDeriv2Vec_apply]
  simp only [Fin.sum_univ_three, Pi.add_apply, crossProduct_one,
    hg2, hg2'', htd0, htd1, spatialGrad_const_mul_coord2 c₀ z,
    extendedColumnarFlow3D_zero, extendedColumnarFlow3D_one,
    spatialGrad_apply, hφ₁, hφ₂, hφ₁'', hφ₂'', hf, hf'',
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Third component $(h^3)'$ of the 3D vorticity equation for `extendedColumnarFlow3D` with
$\rho(z) = c_0 z_3$ (`main.tex:346`): when
$f_{100}'' f_{010} - f_{010}'' f_{100} = 0$, the vertical perturbation $f$ has no effect on
the third vorticity component. -/
theorem vorticityLHS3D_extendedColumnarFlow3D_two
    (φ₁ φ₂ f : (Fin 3 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ) (c₀ : ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hf_space : DifferentiableAt ℝ (fun w ↦ f w t) z)
    (hf''_space : DifferentiableAt ℝ (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z)
    (hf_time : ∀ w : Fin 3 → ℝ, ∀ s : ℝ, DifferentiableAt ℝ (fun τ ↦ f w τ) s)
    (hf'_time : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ f w τ) s) t)
    (ha_time : ∀ s : ℝ, DifferentiableAt ℝ a s)
    (ha'_time : DifferentiableAt ℝ (deriv a) t)
    (hf_collinear :
      partialDeriv 0 (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z *
          partialDeriv 1 (fun w ↦ f w t) z -
        partialDeriv 1 (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z *
          partialDeriv 0 (fun w ↦ f w t) z = 0) :
    vorticityLHS3D (extendedColumnarFlow3D φ₁ φ₂ f a) (fun w ↦ c₀ * w 2) z t 2 =
      vorticityLHS3D (columnarFlow3D φ₁ φ₂ a) 0 z t 2 := by
  rw [vorticityLHS3D_def, vorticityLHS3D_def]
  have htd2_col : (fun w ↦ timeDeriv2Vec (columnarFlow3D φ₁ φ₂ a) w t 2) =
      fun w ↦ deriv (deriv a) t * w 2 := by
    ext w; exact timeDeriv2Vec_columnarFlow3D_two φ₁ φ₂ a w t ha_time
  have hg2 := spatialGrad_extendedColumnarFlow3D_two φ₁ φ₂ f a z t hf_space
  have hg2'' := spatialGrad_timeDeriv2Vec_extendedColumnarFlow3D_two φ₁ φ₂ f a z t
    hf''_space hf_time hf'_time ha_time ha'_time
  have hg2_col : spatialGrad (fun w ↦ columnarFlow3D φ₁ φ₂ a w t 2) z = ![0, 0, a t] :=
    spatialGrad_const_mul_coord2 (a t) z
  have hg2''_col : spatialGrad (fun w ↦ timeDeriv2Vec (columnarFlow3D φ₁ φ₂ a) w t 2) z =
      ![0, 0, deriv (deriv a) t] := by
    rw [htd2_col, spatialGrad_const_mul_coord2 (deriv (deriv a) t) z]
  have hg0 : spatialGrad (0 : (Fin 3 → ℝ) → ℝ) z = 0 := spatialGrad_const 0 z
  have htd0 : (fun w ↦ timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 0) =
      fun w ↦ timeDeriv2Vec (columnarFlow3D φ₁ φ₂ a) w t 0 := by
    ext w; simp [timeDeriv2Vec_apply]
  have htd1 : (fun w ↦ timeDeriv2Vec (extendedColumnarFlow3D φ₁ φ₂ f a) w t 1) =
      fun w ↦ timeDeriv2Vec (columnarFlow3D φ₁ φ₂ a) w t 1 := by
    ext w; simp [timeDeriv2Vec_apply]
  simp only [Fin.sum_univ_three, Pi.add_apply, crossProduct_two,
    hg2, hg2'', hg2_col, hg2''_col, hg0, htd0, htd1,
    spatialGrad_const_mul_coord2 c₀ z,
    extendedColumnarFlow3D_zero, extendedColumnarFlow3D_one,
    columnarFlow3D_zero, columnarFlow3D_one,
    spatialGrad_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Third component $(h^3)$ of the 3D Cauchy invariant Eq. (2.10) for `extendedColumnarFlow3D`
with $\rho(z) = c_0 z_3$ and two-mode vertical perturbation
$f(z, t) = a_1(t) f^1(z) + a_2(t) f^2(z)$ (`main.tex:346, 358`): its time dependence is
governed by the Wronskian $a_1'(t) a_2(t) - a_2'(t) a_1(t)$, which is constant whenever
$a_1, a_2$ solve the Sturm--Liouville equation $y'' + q(t) y = 0$. -/
theorem deriv_wronskian_eq_zero_of_sturmLiouville (q a₁ a₂ : ℝ → ℝ) (t : ℝ)
    (ha₁ : DifferentiableAt ℝ a₁ t) (ha₁' : DifferentiableAt ℝ (deriv a₁) t)
    (ha₂ : DifferentiableAt ℝ a₂ t) (ha₂' : DifferentiableAt ℝ (deriv a₂) t)
    (hq₁ : deriv (deriv a₁) t + q t * a₁ t = 0)
    (hq₂ : deriv (deriv a₂) t + q t * a₂ t = 0) :
    deriv (fun s ↦ deriv a₁ s * a₂ s - deriv a₂ s * a₁ s) t = 0 := by
  have hd : HasDerivAt (fun s ↦ deriv a₁ s * a₂ s - deriv a₂ s * a₁ s)
      ((deriv (deriv a₁) t * a₂ t + deriv a₁ t * deriv a₂ t) -
        (deriv (deriv a₂) t * a₁ t + deriv a₂ t * deriv a₁ t)) t :=
    (ha₁'.hasDerivAt.mul ha₂.hasDerivAt).sub (ha₂'.hasDerivAt.mul ha₁.hasDerivAt)
  rw [hd.deriv]
  linear_combination a₂ t * hq₁ - a₁ t * hq₂

/-- Eq. (3.3) (`\label{moi}`, `main.tex:353`): the vertical perturbation differential equation
$a(t) f''(z, t) - (a''(t) + c_0) f(z, t) = 0$. -/
def SatisfiesColumnarVerticalODE (a : ℝ → ℝ) (c₀ : ℝ) (f : (Fin 3 → ℝ) → ℝ → ℝ) : Prop :=
  ∀ z : Fin 3 → ℝ, ∀ t : ℝ,
    a t * deriv (deriv (fun s ↦ f z s)) t - (deriv (deriv a) t + c₀) * f z t = 0

@[simp]
lemma satisfiesColumnarVerticalODE_iff (a : ℝ → ℝ) (c₀ : ℝ) (f : (Fin 3 → ℝ) → ℝ → ℝ) :
    SatisfiesColumnarVerticalODE a c₀ f ↔
      ∀ z : Fin 3 → ℝ, ∀ t : ℝ,
        a t * deriv (deriv (fun s ↦ f z s)) t - (deriv (deriv a) t + c₀) * f z t = 0 := by
  unfold SatisfiesColumnarVerticalODE; rfl

/-- The potential function $q(t) = -(a''(t) + c_0) / a(t)$ in Eq. (3.4) (`\label{q-yht}`,
`main.tex:362`). -/
noncomputable def columnarPotentialQ (a : ℝ → ℝ) (c₀ : ℝ) (t : ℝ) : ℝ :=
  -(deriv (deriv a) t + c₀) / a t

lemma columnarPotentialQ_def (a : ℝ → ℝ) (c₀ : ℝ) :
    columnarPotentialQ a c₀ = fun t ↦ -(deriv (deriv a) t + c₀) / a t := by
  unfold columnarPotentialQ; rfl

@[simp]
lemma columnarPotentialQ_apply (a : ℝ → ℝ) (c₀ : ℝ) (t : ℝ) :
    columnarPotentialQ a c₀ t = -(deriv (deriv a) t + c₀) / a t := by
  unfold columnarPotentialQ; rfl

/-- Eq. (3.4) (`\label{q-yht}`, `main.tex:362`): the 1D temporal ODE $y''(t) + q(t) y(t) = 0$
where $q(t) = -(a''(t) + c_0) / a(t)$. -/
def SatisfiesColumnarTimeODE (a : ℝ → ℝ) (c₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, deriv (deriv y) t + columnarPotentialQ a c₀ t * y t = 0

@[simp]
lemma satisfiesColumnarTimeODE_iff (a : ℝ → ℝ) (c₀ : ℝ) (y : ℝ → ℝ) :
    SatisfiesColumnarTimeODE a c₀ y ↔
      ∀ t : ℝ, deriv (deriv y) t + columnarPotentialQ a c₀ t * y t = 0 := by
  unfold SatisfiesColumnarTimeODE; rfl

/-- Pointwise equivalence between $y''(t) + q(t) y(t) = 0$ (Eq. (3.4)) and
$a(t) y''(t) - (a''(t) + c_0) y(t) = 0$ when $a(t) \ne 0$ (`main.tex:360-365`). -/
theorem satisfiesColumnarTimeODE_iff_mul_eq {a y : ℝ → ℝ} {c₀ : ℝ}
    (ha : ∀ t : ℝ, a t ≠ 0) :
    SatisfiesColumnarTimeODE a c₀ y ↔
      ∀ t : ℝ, a t * deriv (deriv y) t - (deriv (deriv a) t + c₀) * y t = 0 := by
  rw [satisfiesColumnarTimeODE_iff]
  refine forall_congr' fun t ↦ ?_
  have hat := ha t
  rw [columnarPotentialQ_apply]
  constructor <;> intro h
  · have hmul := congr_arg (fun x ↦ a t * x) h
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hat] at hmul
    linarith
  · have hdiv : a t * (deriv (deriv y) t + -(deriv (deriv a) t + c₀) / a t * y t) = 0 := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hat]
      linarith
    exact (mul_eq_zero.mp hdiv).resolve_left hat

private lemma deriv2_linear_comb (a₁ a₂ : ℝ → ℝ) (c₁ c₂ t : ℝ)
    (ha₁ : ∀ s : ℝ, DifferentiableAt ℝ a₁ s)
    (ha₁' : DifferentiableAt ℝ (deriv a₁) t)
    (ha₂ : ∀ s : ℝ, DifferentiableAt ℝ a₂ s)
    (ha₂' : DifferentiableAt ℝ (deriv a₂) t) :
    deriv (deriv (fun s ↦ a₁ s * c₁ + a₂ s * c₂)) t =
      deriv (deriv a₁) t * c₁ + deriv (deriv a₂) t * c₂ := by
  have h1 : deriv (fun s ↦ a₁ s * c₁ + a₂ s * c₂) =
      fun s ↦ deriv a₁ s * c₁ + deriv a₂ s * c₂ := by
    ext s
    exact (((ha₁ s).hasDerivAt.mul_const c₁).add ((ha₂ s).hasDerivAt.mul_const c₂)).deriv
  rw [h1]
  exact ((ha₁'.hasDerivAt.mul_const c₁).add (ha₂'.hasDerivAt.mul_const c₂)).deriv

/-- Any superposition $f(z, t) = a_1(t) f^1(z) + a_2(t) f^2(z)$ where $a_1, a_2$ satisfy the
temporal ODE Eq. (3.4) and $a(t) \ne 0$ satisfies the vertical perturbation
ODE Eq. (3.3) (`\label{moi}`, `main.tex:356-365`). -/
theorem satisfiesColumnarVerticalODE_superposition (a a₁ a₂ : ℝ → ℝ) (c₀ : ℝ)
    (f₁ f₂ : (Fin 3 → ℝ) → ℝ)
    (ha : ∀ t : ℝ, a t ≠ 0)
    (ha₁_diff : ∀ s : ℝ, DifferentiableAt ℝ a₁ s)
    (ha₁'_diff : ∀ t : ℝ, DifferentiableAt ℝ (deriv a₁) t)
    (ha₂_diff : ∀ s : ℝ, DifferentiableAt ℝ a₂ s)
    (ha₂'_diff : ∀ t : ℝ, DifferentiableAt ℝ (deriv a₂) t)
    (hODE₁ : SatisfiesColumnarTimeODE a c₀ a₁)
    (hODE₂ : SatisfiesColumnarTimeODE a c₀ a₂) :
    SatisfiesColumnarVerticalODE a c₀ (fun z t ↦ a₁ t * f₁ z + a₂ t * f₂ z) := by
  rw [satisfiesColumnarVerticalODE_iff]
  have h₁ := (satisfiesColumnarTimeODE_iff_mul_eq ha).mp hODE₁
  have h₂ := (satisfiesColumnarTimeODE_iff_mul_eq ha).mp hODE₂
  intro z t
  rw [deriv2_linear_comb a₁ a₂ (f₁ z) (f₂ z) t ha₁_diff (ha₁'_diff t) ha₂_diff (ha₂'_diff t)]
  linear_combination f₁ z * h₁ t + f₂ z * h₂ t

/-- When $f(z, t) = a_1(t) f^1(z) + a_2(t) f^2(z)$ with $a_1, a_2$ solving Eq. (3.4), $a(t) \ne
0$, and $f^1, f^2$ independent of $z_3$, both horizontal vorticity
components $(h^1)'$ and $(h^2)'$ of `extendedColumnarFlow3D` vanish and the vertical component
$(h^3)'$ coincides with that of the base columnar flow `columnarFlow3D φ₁ φ₂ a`
(`main.tex:346-368`). -/
theorem vorticityLHS3D_extendedColumnarFlow3D_superposition
    (φ₁ φ₂ : (Fin 3 → ℝ) → ℝ → ℝ) (a a₁ a₂ : ℝ → ℝ) (c₀ : ℝ)
    (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (ha : a t ≠ 0)
    (hφ₁ : partialDeriv 2 (fun w ↦ φ₁ w t) z = 0)
    (hφ₂ : partialDeriv 2 (fun w ↦ φ₂ w t) z = 0)
    (hφ₁'' : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ φ₁ w s)) t) z = 0)
    (hφ₂'' : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ φ₂ w s)) t) z = 0)
    (hf₁_diff : DifferentiableAt ℝ f₁ z) (hf₂_diff : DifferentiableAt ℝ f₂ z)
    (hf₁_z3 : partialDeriv 2 f₁ z = 0) (hf₂_z3 : partialDeriv 2 f₂ z = 0)
    (ha_time : ∀ s : ℝ, DifferentiableAt ℝ a s)
    (ha'_time : DifferentiableAt ℝ (deriv a) t)
    (ha₁_diff : ∀ s : ℝ, DifferentiableAt ℝ a₁ s)
    (ha₁'_diff : DifferentiableAt ℝ (deriv a₁) t)
    (ha₂_diff : ∀ s : ℝ, DifferentiableAt ℝ a₂ s)
    (ha₂'_diff : DifferentiableAt ℝ (deriv a₂) t)
    (hODE₁ : SatisfiesColumnarTimeODE a c₀ a₁)
    (hODE₂ : SatisfiesColumnarTimeODE a c₀ a₂) :
    vorticityLHS3D
        (extendedColumnarFlow3D φ₁ φ₂ (fun w s ↦ a₁ s * f₁ w + a₂ s * f₂ w) a)
        (fun w ↦ c₀ * w 2) z t =
      ![0, 0, vorticityLHS3D (columnarFlow3D φ₁ φ₂ a) 0 z t 2] := by
  let f : (Fin 3 → ℝ) → ℝ → ℝ := fun w s ↦ a₁ s * f₁ w + a₂ s * f₂ w
  have hf_space : DifferentiableAt ℝ (fun w ↦ f w t) z :=
    (hf₁_diff.const_mul (a₁ t)).add (hf₂_diff.const_mul (a₂ t))
  have hf''_eq : (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) =
      fun w ↦ deriv (deriv a₁) t * f₁ w + deriv (deriv a₂) t * f₂ w := by
    ext w
    exact deriv2_linear_comb a₁ a₂ (f₁ w) (f₂ w) t ha₁_diff ha₁'_diff ha₂_diff ha₂'_diff
  have hf''_space : DifferentiableAt ℝ (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z := by
    rw [hf''_eq]
    exact (hf₁_diff.const_mul (deriv (deriv a₁) t)).add
      (hf₂_diff.const_mul (deriv (deriv a₂) t))
  have hf_time : ∀ w : Fin 3 → ℝ, ∀ s : ℝ, DifferentiableAt ℝ (fun τ ↦ f w τ) s :=
    fun w s ↦ ((ha₁_diff s).mul_const (f₁ w)).add ((ha₂_diff s).mul_const (f₂ w))
  have hf'_time : ∀ w : Fin 3 → ℝ, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ f w τ) s) t := by
    intro w
    have h1 : (fun s ↦ deriv (fun τ ↦ f w τ) s) =
        fun s ↦ deriv a₁ s * f₁ w + deriv a₂ s * f₂ w := by
      ext s
      exact (((ha₁_diff s).hasDerivAt.mul_const (f₁ w)).add
        ((ha₂_diff s).hasDerivAt.mul_const (f₂ w))).deriv
    rw [h1]
    exact (ha₁'_diff.mul_const (f₁ w)).add (ha₂'_diff.mul_const (f₂ w))
  have hpd_f : ∀ j : Fin 3,
      partialDeriv j (fun w ↦ f w t) z =
        a₁ t * partialDeriv j f₁ z + a₂ t * partialDeriv j f₂ z := by
    intro j
    change partialDeriv j (fun w ↦ a₁ t * f₁ w + a₂ t * f₂ w) z = _
    rw [partialDeriv_add j (hf₁_diff.const_mul (a₁ t)) (hf₂_diff.const_mul (a₂ t)),
      partialDeriv_const_mul j (a₁ t) hf₁_diff, partialDeriv_const_mul j (a₂ t) hf₂_diff]
  have hpd_f'' : ∀ j : Fin 3,
      partialDeriv j (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z =
        deriv (deriv a₁) t * partialDeriv j f₁ z +
          deriv (deriv a₂) t * partialDeriv j f₂ z := by
    intro j
    rw [hf''_eq,
      partialDeriv_add j (hf₁_diff.const_mul (deriv (deriv a₁) t))
        (hf₂_diff.const_mul (deriv (deriv a₂) t)),
      partialDeriv_const_mul j (deriv (deriv a₁) t) hf₁_diff,
      partialDeriv_const_mul j (deriv (deriv a₂) t) hf₂_diff]
  have hf_z3 : partialDeriv 2 (fun w ↦ f w t) z = 0 := by
    rw [hpd_f 2, hf₁_z3, hf₂_z3]; ring
  have hf''_z3 : partialDeriv 2 (fun w ↦ deriv (deriv (fun s ↦ f w s)) t) z = 0 := by
    rw [hpd_f'' 2, hf₁_z3, hf₂_z3]; ring
  have h₁ : a t * deriv (deriv a₁) t - (deriv (deriv a) t + c₀) * a₁ t = 0 := by
    have h := hODE₁ t
    rw [columnarPotentialQ_apply] at h
    have hmul := congr_arg (fun x ↦ a t * x) h
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha] at hmul
    linarith
  have h₂ : a t * deriv (deriv a₂) t - (deriv (deriv a) t + c₀) * a₂ t = 0 := by
    have h := hODE₂ t
    rw [columnarPotentialQ_apply] at h
    have hmul := congr_arg (fun x ↦ a t * x) h
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha] at hmul
    linarith
  refine vec3_ext ?_ ?_ ?_
  · rw [vorticityLHS3D_extendedColumnarFlow3D_zero φ₁ φ₂ f a c₀ z t hφ₁ hφ₂ hφ₁'' hφ₂''
      hf_z3 hf''_z3 hf_space hf''_space hf_time hf'_time ha_time ha'_time,
      hpd_f 1, hpd_f'' 1, Matrix.cons_val_zero]
    linear_combination partialDeriv 1 f₁ z * h₁ + partialDeriv 1 f₂ z * h₂
  · have h := vorticityLHS3D_extendedColumnarFlow3D_one φ₁ φ₂ f a c₀ z t hφ₁ hφ₂ hφ₁'' hφ₂''
      hf_z3 hf''_z3 hf_space hf''_space hf_time hf'_time ha_time ha'_time
    rw [hpd_f 0, hpd_f'' 0] at h
    rw [Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination -h - (partialDeriv 0 f₁ z * h₁ + partialDeriv 0 f₂ z * h₂)
  · rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine vorticityLHS3D_extendedColumnarFlow3D_two φ₁ φ₂ f a c₀ z t
      hf_space hf''_space hf_time hf'_time ha_time ha'_time ?_
    rw [hpd_f 0, hpd_f 1, hpd_f'' 0, hpd_f'' 1]
    have hcomb : a t *
        ((deriv (deriv a₁) t * partialDeriv 0 f₁ z + deriv (deriv a₂) t * partialDeriv 0 f₂ z) *
          (a₁ t * partialDeriv 1 f₁ z + a₂ t * partialDeriv 1 f₂ z) -
        (deriv (deriv a₁) t * partialDeriv 1 f₁ z + deriv (deriv a₂) t * partialDeriv 1 f₂ z) *
          (a₁ t * partialDeriv 0 f₁ z + a₂ t * partialDeriv 0 f₂ z)) = 0 := by
      linear_combination
        (partialDeriv 0 f₁ z * partialDeriv 1 f₁ z -
          partialDeriv 1 f₁ z * partialDeriv 0 f₁ z) * a₁ t * h₁ +
        (partialDeriv 0 f₁ z * partialDeriv 1 f₂ z -
          partialDeriv 1 f₁ z * partialDeriv 0 f₂ z) * a₂ t * h₁ +
        (partialDeriv 0 f₂ z * partialDeriv 1 f₁ z -
          partialDeriv 1 f₂ z * partialDeriv 0 f₁ z) * a₁ t * h₂ +
        (partialDeriv 0 f₂ z * partialDeriv 1 f₂ z -
          partialDeriv 1 f₂ z * partialDeriv 0 f₂ z) * a₂ t * h₂
    exact (mul_eq_zero.mp hcomb).resolve_left ha

/-! ### Section 3.3: Yakubovich--Shrira and Unstratified ($c_0 = 0$) Special Cases -/

/-- In the Yakubovich--Shrira stably stratified special case $a(t) = 1$ and $c_0 = -N^2$
(`main.tex:339-344`, Eq. (3.2)), the potential $q(t)$ in Eq. (3.4) equals the
squared Brunt--Väisälä frequency $N^2$. -/
theorem columnarPotentialQ_yakubovichShrira (N t : ℝ) :
    columnarPotentialQ (fun _ ↦ 1) (-N ^ 2) t = N ^ 2 := by
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext s; exact deriv_const s 1
  rw [columnarPotentialQ_apply, hd1, deriv_const]
  ring

private lemma deriv_cos_mul (N : ℝ) :
    deriv (fun t : ℝ ↦ Real.cos (N * t)) = fun t ↦ -N * Real.sin (N * t) := by
  ext t
  have hd := ((hasDerivAt_id t).const_mul N).cos
  change HasDerivAt (fun s : ℝ ↦ Real.cos (N * s)) (-Real.sin (N * id t) * (N * 1)) t at hd
  rw [hd.deriv, id]; ring

private lemma deriv_sin_mul (N : ℝ) :
    deriv (fun t : ℝ ↦ Real.sin (N * t)) = fun t ↦ N * Real.cos (N * t) := by
  ext t
  have hd := ((hasDerivAt_id t).const_mul N).sin
  change HasDerivAt (fun s : ℝ ↦ Real.sin (N * s)) (Real.cos (N * id t) * (N * 1)) t at hd
  rw [hd.deriv, id]; ring

private lemma deriv2_cos_mul (N t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.cos (N * s))) t = -N ^ 2 * Real.cos (N * t) := by
  rw [deriv_cos_mul, deriv_const_mul_field, deriv_sin_mul]
  ring

private lemma deriv2_sin_mul (N t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.sin (N * s))) t = -N ^ 2 * Real.sin (N * t) := by
  rw [deriv_sin_mul, deriv_const_mul_field, deriv_cos_mul]
  ring

/-- In the Yakubovich--Shrira special case $a(t) = 1$, $c_0 = -N^2$ (`main.tex:339-344`,
Eq. (3.2)), $a_1(t) = \cos(N t)$ solves the temporal ODE Eq. (3.4). -/
theorem satisfiesColumnarTimeODE_cos_yakubovichShrira (N : ℝ) :
    SatisfiesColumnarTimeODE (fun _ ↦ 1) (-N ^ 2) (fun t ↦ Real.cos (N * t)) := by
  rw [satisfiesColumnarTimeODE_iff]
  intro t
  rw [columnarPotentialQ_yakubovichShrira, deriv2_cos_mul]
  ring

/-- In the Yakubovich--Shrira special case $a(t) = 1$, $c_0 = -N^2$ (`main.tex:339-344`,
Eq. (3.2)), $a_2(t) = \sin(N t)$ solves the temporal ODE Eq. (3.4). -/
theorem satisfiesColumnarTimeODE_sin_yakubovichShrira (N : ℝ) :
    SatisfiesColumnarTimeODE (fun _ ↦ 1) (-N ^ 2) (fun t ↦ Real.sin (N * t)) := by
  rw [satisfiesColumnarTimeODE_iff]
  intro t
  rw [columnarPotentialQ_yakubovichShrira, deriv2_sin_mul]
  ring

/-- **Eq. (3.2) (`\label{YS}`, Yakubovich--Shrira solution, `main.tex:339-344`)**: for $a(t) = 1$
and $c_0 = -N^2$, the harmonic vertical oscillation
$f(z, t) = f^1(z)\cos(N t) + f^2(z)\sin(N t)$ satisfies the vertical perturbation ODE Eq. (3.3)
for arbitrary spatial functions $f^1, f^2$. -/
theorem satisfiesColumnarVerticalODE_yakubovichShrira (N : ℝ)
    (f₁ f₂ : (Fin 3 → ℝ) → ℝ) :
    SatisfiesColumnarVerticalODE (fun _ ↦ 1) (-N ^ 2)
      (fun z t ↦ f₁ z * Real.cos (N * t) + f₂ z * Real.sin (N * t)) := by
  have hfun : (fun z t ↦ f₁ z * Real.cos (N * t) + f₂ z * Real.sin (N * t)) =
      fun z t ↦ Real.cos (N * t) * f₁ z + Real.sin (N * t) * f₂ z := by
    ext z t; ring
  rw [hfun]
  refine satisfiesColumnarVerticalODE_superposition (fun _ ↦ 1)
    (fun t ↦ Real.cos (N * t)) (fun t ↦ Real.sin (N * t)) (-N ^ 2) f₁ f₂
    (fun _ ↦ one_ne_zero) ?_ ?_ ?_ ?_
    (satisfiesColumnarTimeODE_cos_yakubovichShrira N)
    (satisfiesColumnarTimeODE_sin_yakubovichShrira N)
  · intro s; exact (Real.differentiable_cos.comp (differentiable_id.const_mul N)) s
  · intro t; rw [deriv_cos_mul]
    exact ((Real.differentiable_sin.comp (differentiable_id.const_mul N)).const_mul (-N)) t
  · intro s; exact (Real.differentiable_sin.comp (differentiable_id.const_mul N)) s
  · intro t; rw [deriv_sin_mul]
    exact ((Real.differentiable_cos.comp (differentiable_id.const_mul N)).const_mul N) t

/-- In the unstratified special case $c_0 = 0$ (`main.tex:370`), the vertical scaling function
$y = a$ itself satisfies the temporal ODE Eq. (3.4) whenever $a(t) \ne 0$. -/
theorem satisfiesColumnarTimeODE_unstratified_self (a : ℝ → ℝ) (ha : ∀ t : ℝ, a t ≠ 0) :
    SatisfiesColumnarTimeODE a 0 a := by
  rw [satisfiesColumnarTimeODE_iff_mul_eq ha]
  intro t; ring

/-! ### Section 3.4: 2D Columnar Flows (Eqs. (3.5)--(3.6)) -/

/-- 2D columnar flow $\varphi(z, t) = (\varphi_1(z, t), f(z, t) + a(t) z_2)$ from Eq. (3.5)
(`\label{columnar2d}`, `main.tex:376`), where $\varphi_1$ and $f$ depend spatially only on
$z_1$. -/
noncomputable def columnarFlow2D (φ₁ f : (Fin 2 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![φ₁ z t, f z t + a t * z 1]

lemma columnarFlow2D_def (φ₁ f : (Fin 2 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) :
    columnarFlow2D φ₁ f a z t = ![φ₁ z t, f z t + a t * z 1] := by
  unfold columnarFlow2D; rfl

@[simp]
lemma columnarFlow2D_zero (φ₁ f : (Fin 2 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) :
    columnarFlow2D φ₁ f a z t 0 = φ₁ z t := by
  rw [columnarFlow2D_def]; rfl

@[simp]
lemma columnarFlow2D_one (φ₁ f : (Fin 2 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) :
    columnarFlow2D φ₁ f a z t 1 = f z t + a t * z 1 := by
  rw [columnarFlow2D_def]; rfl

/-- For the 2D columnar flow Eq. (3.5) where $\varphi_1$ and $f$ depend
spatially only on $z_1$ ($\partial_{z_2}\varphi_1 = \partial_{z_2} f = 0$), the Jacobian
determinant is $\det(d\varphi(z, t)) = \partial_{z_1}\varphi_1(z, t) \cdot a(t)$
(`main.tex:379`). -/
theorem det_jacobianMatrix_columnarFlow2D (φ₁ f : (Fin 2 → ℝ) → ℝ → ℝ) (a : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ)
    (hφ₁ : partialDeriv 1 (fun w ↦ φ₁ w t) z = 0)
    (hf_diff : DifferentiableAt ℝ (fun w ↦ f w t) z)
    (hf : partialDeriv 1 (fun w ↦ f w t) z = 0) :
    (jacobianMatrix (fun w ↦ columnarFlow2D φ₁ f a w t) z).det =
      partialDeriv 0 (fun w ↦ φ₁ w t) z * a t := by
  rw [Matrix.det_fin_two]
  have hlin_diff : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ a t * w 1) z :=
    (differentiableAt_const (a t)).mul (differentiableAt_pi.mp differentiableAt_id 1)
  have h11 : partialDeriv 1 (fun w : Fin 2 → ℝ ↦ f w t + a t * w 1) z = a t := by
    rw [partialDeriv_add 1 hf_diff hlin_diff, hf, zero_add,
      partialDeriv_const_mul 1 (a t) (differentiableAt_pi.mp differentiableAt_id 1),
      partialDeriv_id_apply]
    simp
  simp only [jacobianMatrix_apply, columnarFlow2D_zero, columnarFlow2D_one, hφ₁, h11]
  ring

/-- The $2 \times 4$ time-dependent coefficient matrix
$A(t) = \begin{pmatrix} 1/a(t) & 0 & 0 & 0 \\ 0 & a(t) & a_1(t) & a_2(t) \end{pmatrix}$ of the
separated 2D columnar flow Eq. (3.6) (`\label{2d-col}`, `main.tex:382-391`). -/
noncomputable def columnarMatrix2D (a a₁ a₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1 / a t, 0, 0, 0], ![0, a t, a₁ t, a₂ t]]

lemma columnarMatrix2D_def (a a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    columnarMatrix2D a a₁ a₂ t =
      Matrix.of ![![1 / a t, 0, 0, 0], ![0, a t, a₁ t, a₂ t]] := by
  unfold columnarMatrix2D; rfl

/-- The 4-component spatial basis vector
$v(z) = (z_1, z_2, f^1(z_1), f^2(z_1))^T$ of the separated 2D columnar flow Eq. (3.6)
(`\label{2d-col}`, `main.tex:382-391`). -/
def columnarSpatialVec2D (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![z 0, z 1, f₁ (z 0), f₂ (z 0)]

lemma columnarSpatialVec2D_def (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) :
    columnarSpatialVec2D f₁ f₂ z = ![z 0, z 1, f₁ (z 0), f₂ (z 0)] := by
  unfold columnarSpatialVec2D; rfl

/-- Explicit expansion of the separated 2D columnar flow Eq. (3.6) (`\label{2d-col}`,
`main.tex:382-391`):
$\varphi(z, t) = A(t) v(z) = (z_1 / a(t), a_1(t) f^1(z_1) + a_2(t) f^2(z_1) + a(t) z_2)$. -/
theorem separatedFlow_columnarMatrix2D (a a₁ a₂ : ℝ → ℝ) (f₁ f₂ : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) :
    separatedFlow (columnarMatrix2D a a₁ a₂) (columnarSpatialVec2D f₁ f₂) z t =
      ![z 0 / a t, a₁ t * f₁ (z 0) + a₂ t * f₂ (z 0) + a t * z 1] := by
  refine vec2_ext ?_ ?_ <;>
  · simp only [separatedFlow_apply, Fin.sum_univ_four, columnarMatrix2D_def,
      columnarSpatialVec2D_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

private lemma differentiableAt_columnarSpatialVec2D {f₁ f₂ : ℝ → ℝ} {z : Fin 2 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0)) :
    ∀ k : Fin 4, DifferentiableAt ℝ (fun w ↦ columnarSpatialVec2D f₁ f₂ w k) z := by
  intro k
  fin_cases k
  · simpa [columnarSpatialVec2D_def] using differentiableAt_pi.mp differentiableAt_id 0
  · simpa [columnarSpatialVec2D_def] using differentiableAt_pi.mp differentiableAt_id 1
  · exact (hf₁.comp z (differentiableAt_pi.mp differentiableAt_id 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [columnarSpatialVec2D_def])
  · exact (hf₂.comp z (differentiableAt_pi.mp differentiableAt_id 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [columnarSpatialVec2D_def])

private lemma spatialGrad_columnarSpatialVec2D_zero (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) :
    spatialGrad (fun w ↦ columnarSpatialVec2D f₁ f₂ w 0) z = ![1, 0] := by
  have hfun : (fun w ↦ columnarSpatialVec2D f₁ f₂ w 0) = fun w ↦ w 0 := by
    ext w; simp [columnarSpatialVec2D_def]
  rw [hfun, spatialGrad_coord 0 z]
  refine vec2_ext ?_ ?_ <;> simp [stdBasisVec_apply]

private lemma spatialGrad_columnarSpatialVec2D_one (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) :
    spatialGrad (fun w ↦ columnarSpatialVec2D f₁ f₂ w 1) z = ![0, 1] := by
  have hfun : (fun w ↦ columnarSpatialVec2D f₁ f₂ w 1) = fun w ↦ w 1 := by
    ext w; simp [columnarSpatialVec2D_def]
  rw [hfun, spatialGrad_coord 1 z]
  refine vec2_ext ?_ ?_ <;> simp [stdBasisVec_apply]

private lemma spatialGrad_columnarSpatialVec2D_two {f₁ f₂ : ℝ → ℝ} {z : Fin 2 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) :
    spatialGrad (fun w ↦ columnarSpatialVec2D f₁ f₂ w 2) z = ![deriv f₁ (z 0), 0] := by
  have hfun : (fun w ↦ columnarSpatialVec2D f₁ f₂ w 2) = fun w ↦ f₁ (w 0) := by
    ext w; simp [columnarSpatialVec2D_def]
  rw [hfun, spatialGrad_comp_coord 0 hf₁]
  refine vec2_ext ?_ ?_ <;> simp [stdBasisVec_apply]

private lemma spatialGrad_columnarSpatialVec2D_three {f₁ f₂ : ℝ → ℝ} {z : Fin 2 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (z 0)) :
    spatialGrad (fun w ↦ columnarSpatialVec2D f₁ f₂ w 3) z = ![deriv f₂ (z 0), 0] := by
  have hfun : (fun w ↦ columnarSpatialVec2D f₁ f₂ w 3) = fun w ↦ f₂ (w 0) := by
    ext w; simp [columnarSpatialVec2D_def]
  rw [hfun, spatialGrad_comp_coord 0 hf₂]
  refine vec2_ext ?_ ?_ <;> simp [stdBasisVec_apply]

/-- The separated 2D columnar flow Eq. (3.6) (`\label{2d-col}`, `main.tex:380-391`) has unit
Jacobian determinant $\det(d\varphi(z, t)) = 1$ whenever $a(t) \ne 0$ and $f^1, f^2$ are
differentiable at $z_1$. -/
theorem det_jacobianMatrix_separatedFlow_columnarMatrix2D
    (a a₁ a₂ : ℝ → ℝ) (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (ha : a t ≠ 0)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0)) :
    (jacobianMatrix
      (fun w ↦ separatedFlow (columnarMatrix2D a a₁ a₂) (columnarSpatialVec2D f₁ f₂) w t) z).det =
      1 := by
  rw [jacobianMatrix_separatedFlow (columnarMatrix2D a a₁ a₂) (columnarSpatialVec2D f₁ f₂) z t
    (differentiableAt_columnarSpatialVec2D hf₁ hf₂), Matrix.det_fin_two]
  have hg0 := spatialGrad_columnarSpatialVec2D_zero f₁ f₂ z
  have hg1 := spatialGrad_columnarSpatialVec2D_one f₁ f₂ z
  have hg2 := spatialGrad_columnarSpatialVec2D_two (f₂ := f₂) hf₁
  have hg3 := spatialGrad_columnarSpatialVec2D_three (f₁ := f₁) hf₂
  have hpd : ∀ (k : Fin 4) (j : Fin 2),
      partialDeriv j (fun w ↦ columnarSpatialVec2D f₁ f₂ w k) z =
        spatialGrad (fun w ↦ columnarSpatialVec2D f₁ f₂ w k) z j :=
    fun k j ↦ (spatialGrad_apply (fun w ↦ columnarSpatialVec2D f₁ f₂ w k) z j).symm
  simp only [Matrix.mul_apply, Fin.sum_univ_four, jacobianMatrix_apply, hpd,
    hg0, hg1, hg2, hg3, columnarMatrix2D_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

/-- When $a_1, a_2$ solve the temporal ODE Eq. (3.4) with $a(t) \ne 0$, the 2D
vorticity left-hand side vanishes for the separated 2D columnar flow Eq. (3.6)
with linear vertical density $\rho(z) = c_0 z_2$ (`main.tex:380-393`). -/
theorem vorticityLHS2D_separatedFlow_columnarMatrix2D
    (a a₁ a₂ : ℝ → ℝ) (c₀ : ℝ) (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (ha : a t ≠ 0)
    (ha_diff : ∀ s : ℝ, DifferentiableAt ℝ (fun τ ↦ 1 / a τ) s)
    (ha'_diff : DifferentiableAt ℝ (deriv (fun τ ↦ 1 / a τ)) t)
    (ha_time : ∀ s : ℝ, DifferentiableAt ℝ a s)
    (ha'_time : DifferentiableAt ℝ (deriv a) t)
    (ha₁_time : ∀ s : ℝ, DifferentiableAt ℝ a₁ s)
    (ha₁'_time : DifferentiableAt ℝ (deriv a₁) t)
    (ha₂_time : ∀ s : ℝ, DifferentiableAt ℝ a₂ s)
    (ha₂'_time : DifferentiableAt ℝ (deriv a₂) t)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0))
    (hODE₁ : SatisfiesColumnarTimeODE a c₀ a₁)
    (hODE₂ : SatisfiesColumnarTimeODE a c₀ a₂) :
    vorticityLHS2D
      (separatedFlow (columnarMatrix2D a a₁ a₂) (columnarSpatialVec2D f₁ f₂))
      (fun w ↦ c₀ * w 1) z t = 0 := by
  let A := columnarMatrix2D a a₁ a₂
  let v := columnarSpatialVec2D f₁ f₂
  have hv : ∀ k : Fin 4, DifferentiableAt ℝ (fun w ↦ v w k) z :=
    differentiableAt_columnarSpatialVec2D hf₁ hf₂
  have hA : ∀ s : ℝ, ∀ i : Fin 2, ∀ j : Fin 4,
      DifferentiableAt ℝ (fun τ ↦ A τ i j) s := by
    intro s i j
    fin_cases i <;> fin_cases j <;>
    · simp only [A, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, columnarMatrix2D_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      first
      | exact ha_diff s
      | exact ha_time s
      | exact ha₁_time s
      | exact ha₂_time s
      | exact differentiableAt_const 0
  have hA' : ∀ i : Fin 2, ∀ j : Fin 4,
      DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv A s i j) t := by
    intro i j
    fin_cases i <;> fin_cases j <;>
    · simp only [A, matrixTimeDeriv_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        columnarMatrix2D_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      first
      | exact ha'_diff
      | exact ha'_time
      | exact ha₁'_time
      | exact ha₂'_time
      | (have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext s; exact deriv_const s 0
         rw [h0]; exact differentiableAt_const 0)
  have htd2 : ∀ i : Fin 2,
      (fun w ↦ timeDeriv2Vec (separatedFlow A v) w t i) =
        fun w ↦ separatedFlow (matrixTimeDeriv (matrixTimeDeriv A)) v w t i := by
    intro i; ext w; rw [timeDeriv2Vec_separatedFlow A v w t hA hA', separatedFlow_def]
  have hgρ : spatialGrad (fun w : Fin 2 → ℝ ↦ c₀ * w 1) z = ![0, c₀] := by
    rw [spatialGrad_const_mul c₀ (differentiableAt_pi.mp differentiableAt_id 1),
      spatialGrad_coord 1 z]
    refine vec2_ext ?_ ?_ <;> simp [stdBasisVec_apply]
  have h₁ : a t * deriv (deriv a₁) t - (deriv (deriv a) t + c₀) * a₁ t = 0 := by
    have h := hODE₁ t
    rw [columnarPotentialQ_apply] at h
    have hmul := congr_arg (fun x ↦ a t * x) h
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha] at hmul
    linarith
  have h₂ : a t * deriv (deriv a₂) t - (deriv (deriv a) t + c₀) * a₂ t = 0 := by
    have h := hODE₂ t
    rw [columnarPotentialQ_apply] at h
    have hmul := congr_arg (fun x ↦ a t * x) h
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha] at hmul
    linarith
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext s; exact deriv_const s 0
  rw [vorticityLHS2D_def]
  simp only [Fin.sum_univ_two, htd2 0, htd2 1,
    spatialGrad_separatedFlow _ v z t 0 hv,
    spatialGrad_separatedFlow _ v z t 1 hv,
    hgρ, det2Vec_def, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    v, spatialGrad_columnarSpatialVec2D_zero f₁ f₂ z,
    spatialGrad_columnarSpatialVec2D_one f₁ f₂ z,
    spatialGrad_columnarSpatialVec2D_two (f₂ := f₂) hf₁,
    spatialGrad_columnarSpatialVec2D_three (f₁ := f₁) hf₂,
    A, matrixTimeDeriv_apply, columnarMatrix2D_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, hd0]
  linear_combination deriv f₁ (z 0) * h₁ + deriv f₂ (z 0) * h₂

/-- **Eq. (3.6) (`\label{2d-col}`, 2D columnar Euler--Boussinesq solution theorem,
`main.tex:380-393`)**: when $a(t) \ne 0$, $a_1, a_2$ satisfy the temporal ODE Eq. (3.4), and
$f^1, f^2 : \mathbb{R} \to \mathbb{R}$ are differentiable, the separated 2D
columnar flow $\varphi(z, t) = A(t) v(z)$ with $\rho(z, t) = c_0 z_2$ is an exact solution to the
2D Euler--Boussinesq equations on $D$. -/
theorem isEulerBoussinesqSolution2D_columnarMatrix2D
    (D : Set (Fin 2 → ℝ)) (a a₁ a₂ : ℝ → ℝ) (c₀ : ℝ) (f₁ f₂ : ℝ → ℝ)
    (ha : ∀ t : ℝ, a t ≠ 0)
    (ha_time : ∀ s : ℝ, DifferentiableAt ℝ a s)
    (ha'_time : ∀ t : ℝ, DifferentiableAt ℝ (deriv a) t)
    (ha₁_time : ∀ s : ℝ, DifferentiableAt ℝ a₁ s)
    (ha₁'_time : ∀ t : ℝ, DifferentiableAt ℝ (deriv a₁) t)
    (ha₂_time : ∀ s : ℝ, DifferentiableAt ℝ a₂ s)
    (ha₂'_time : ∀ t : ℝ, DifferentiableAt ℝ (deriv a₂) t)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hODE₁ : SatisfiesColumnarTimeODE a c₀ a₁)
    (hODE₂ : SatisfiesColumnarTimeODE a c₀ a₂) :
    IsEulerBoussinesqSolution2D D
      (separatedFlow (columnarMatrix2D a a₁ a₂) (columnarSpatialVec2D f₁ f₂))
      (fun z _ ↦ c₀ * z 1) := by
  have ha_inv_diff : ∀ s : ℝ, DifferentiableAt ℝ (fun τ ↦ 1 / a τ) s :=
    fun s ↦ (differentiableAt_const 1).div (ha_time s) (ha s)
  have ha_inv_deriv : deriv (fun τ ↦ 1 / a τ) = fun s ↦ -deriv a s / (a s) ^ 2 := by
    ext s
    have hhd : HasDerivAt (fun τ ↦ (a τ)⁻¹) (-deriv a s / (a s) ^ 2) s :=
      (ha_time s).hasDerivAt.inv (ha s)
    have heq : (fun τ ↦ 1 / a τ) = fun τ ↦ (a τ)⁻¹ := by ext τ; exact one_div (a τ)
    rw [heq, hhd.deriv]
  have ha'_inv_diff : ∀ t : ℝ, DifferentiableAt ℝ (deriv (fun τ ↦ 1 / a τ)) t := by
    intro t
    rw [ha_inv_deriv]
    exact (ha'_time t).neg.div ((ha_time t).pow 2) (pow_ne_zero 2 (ha t))
  rw [isEulerBoussinesqSolution2D_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z _ t
    rw [det_jacobianMatrix_separatedFlow_columnarMatrix2D a a₁ a₂ f₁ f₂ z t
      (ha t) (hf₁ (z 0)) (hf₂ (z 0))]
    exact one_ne_zero
  · intro z _ t
    have hfun :
        (fun s ↦ (jacobianMatrix
          (fun w ↦ separatedFlow (columnarMatrix2D a a₁ a₂)
            (columnarSpatialVec2D f₁ f₂) w s) z).det) =
        fun _ ↦ (1 : ℝ) := by
      ext s
      exact det_jacobianMatrix_separatedFlow_columnarMatrix2D a a₁ a₂ f₁ f₂ z s
        (ha s) (hf₁ (z 0)) (hf₂ (z 0))
    rw [hfun, deriv_const]
  · intro z _ t
    exact deriv_const t (c₀ * z 1)
  · intro z _ t
    exact vorticityLHS2D_separatedFlow_columnarMatrix2D a a₁ a₂ c₀ f₁ f₂ z t
      (ha t) ha_inv_diff (ha'_inv_diff t) ha_time (ha'_time t)
      ha₁_time (ha₁'_time t) ha₂_time (ha₂'_time t)
      (hf₁ (z 0)) (hf₂ (z 0)) hODE₁ hODE₂

end Papers.arxiv_2309_09692
