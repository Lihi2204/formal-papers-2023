module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2312_03183.CorrelationSymmetry
public import Papers.arxiv_2312_03183.MaxwellianCollision

import Mathlib.Tactic.LinearCombination

/-!
# Cylindrical and Spherical Orthonormal Frames for Axisymmetric Enskog Flows

This module provides the shared boundary impermeability predicate, axial rotations about the
$z$-axis, the characterization of axisymmetric rigid-body velocity fields, and the cylindrical and
spherical orthonormal frames used across Sections 4.1 and 4.2 of Shigeru Takata and Aoto
Takahashi, *Note on the summational invariant and corresponding local Maxwellian for the Enskog
equation* (`arXiv:2312.03183`, `Note20231128.tex`, lines 619–652 and 706–896).

## Main declarations

* `IsImpermeable`: impermeable wall condition $\bm{v} \cdot \bm{n} = 0$.
* `zRot`, `rigidFlowVel_zRot_comm_iff`: rotation about the $z$-axis and equivalence between axial
  symmetry of `rigidFlowVel u ω` and $\bm{u} = u_z \bm{e}_z$, $\bm{\omega} = \omega_z \bm{e}_z$.
* `cylPoint`, `eP`, `ePhi`, `rigidFlowVel_cylPoint`, `meridianReflect_cylPoint`: cylindrical
  coordinates $(P, \phi, z)$ and orthonormal basis $(\bm{e}_P, \bm{e}_\phi, \bm{e}_z)$.
* `sphPoint`, `eR`, `eTheta`, `rigidFlowVel_sphPoint`, `meridianReflect_sphPoint`: spherical
  coordinates $(r, \theta, \varphi)$ and orthonormal basis
  $(\bm{e}_r, \bm{e}_\theta, \bm{e}_\varphi)$.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{sec:ubd}` Case 2 (lines 619–651): `zRot`, `rigidFlowVel_zRot_comm_iff`, `cylPoint`,
    `eP`, `ePhi`, `rigidFlowVel_cylPoint`, `meridianReflect_cylPoint`.
  - `\label{sec:bdd}` (lines 706–708, 820–896): `IsImpermeable`, `sphPoint`, `eR`, `eTheta`,
    `rigidFlowVel_sphPoint`, `meridianReflect_sphPoint`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_03183

/-- Impermeable wall boundary condition $\bm{v} \cdot \bm{n} = 0$ (`Note20231128.tex`, line 707). -/
def IsImpermeable (v n : Vec3) : Prop :=
  ⟪v, n⟫ = 0

theorem isImpermeable_def (v n : Vec3) : IsImpermeable v n = (⟪v, n⟫ = 0) := by rfl

@[simp] theorem isImpermeable_iff {v n : Vec3} : IsImpermeable v n ↔ ⟪v, n⟫ = 0 := Iff.rfl

/-! ### Axial rotations about the $z$-axis and axisymmetric rigid-body velocity -/

/-- Orthogonal rotation about the $z$-axis by angle $\psi$. -/
def zRot (ψ : ℝ) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv :=
    { toFun := fun X ↦
        WithLp.toLp 2 ![Real.cos ψ * X 0 - Real.sin ψ * X 1,
          Real.sin ψ * X 0 + Real.cos ψ * X 1, X 2]
      map_add' := fun X Y ↦ by apply vec3_ext <;> simp <;> ring
      map_smul' := fun c X ↦ by apply vec3_ext <;> simp <;> ring
      invFun := fun X ↦
        WithLp.toLp 2 ![Real.cos ψ * X 0 + Real.sin ψ * X 1,
          -Real.sin ψ * X 0 + Real.cos ψ * X 1, X 2]
      left_inv := fun X ↦ by
        have hcs := Real.cos_sq_add_sin_sq ψ
        apply vec3_ext
        · simp; linear_combination X 0 * hcs
        · simp; linear_combination X 1 * hcs
        · rfl
      right_inv := fun X ↦ by
        have hcs := Real.cos_sq_add_sin_sq ψ
        apply vec3_ext
        · simp; linear_combination X 0 * hcs
        · simp; linear_combination X 1 * hcs
        · rfl }
  norm_map' := fun X ↦ by
    have hcs := Real.cos_sq_add_sin_sq ψ
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec3_eq, norm_sq_vec3_eq]
    simp
    linear_combination (X 0 ^ 2 + X 1 ^ 2) * hcs

theorem zRot_apply (ψ : ℝ) (X : Vec3) :
    zRot ψ X = WithLp.toLp 2 ![Real.cos ψ * X 0 - Real.sin ψ * X 1,
      Real.sin ψ * X 0 + Real.cos ψ * X 1, X 2] := by rfl

@[simp] theorem zRot_eZ (ψ : ℝ) : zRot ψ eZ = eZ := by
  rw [zRot_apply]; apply vec3_ext <;> simp

/-- Characterization of axisymmetric rigid-body velocity fields (`Note20231128.tex`, lines 625,
748, 828): `rigidFlowVel u ω` is equivariant under all rotations about the $z$-axis if and only if
$\bm{u} = u_z \bm{e}_z$ and $\bm{\omega} = \omega_z \bm{e}_z$. -/
theorem rigidFlowVel_zRot_comm_iff (u ω : Vec3) :
    (∀ (ψ : ℝ) (X : Vec3), zRot ψ (rigidFlowVel u ω X) = rigidFlowVel u ω (zRot ψ X)) ↔
      ∃ uz ωz : ℝ, u = uz • eZ ∧ ω = ωz • eZ := by
  constructor
  · intro h
    have hu_pi := h Real.pi 0
    rw [map_zero, rigidFlowVel_def, crossVec_zero_left, add_zero, zRot_apply] at hu_pi
    have hu0 : u 0 = 0 := by
      have h0 := congrArg (fun v : Vec3 ↦ v 0) hu_pi
      simp at h0; linarith
    have hu1 : u 1 = 0 := by
      have h1 := congrArg (fun v : Vec3 ↦ v 1) hu_pi
      simp at h1; linarith
    have hu_eq : u = (u 2) • eZ := by apply vec3_ext <;> simp [hu0, hu1]
    have hω_pi := h Real.pi eZ
    rw [zRot_eZ, rigidFlowVel_def, map_add, hu_eq, map_smul, zRot_eZ] at hω_pi
    have hcross_pi : zRot Real.pi (crossVec eZ ω) = crossVec eZ ω := add_left_cancel hω_pi
    rw [zRot_apply] at hcross_pi
    have hω1 : ω 1 = 0 := by
      have h0 := congrArg (fun v : Vec3 ↦ v 0) hcross_pi
      simp at h0; linarith
    have hω0 : ω 0 = 0 := by
      have h1 := congrArg (fun v : Vec3 ↦ v 1) hcross_pi
      simp at h1; linarith
    refine ⟨u 2, ω 2, hu_eq, ?_⟩
    apply vec3_ext <;> simp [hω0, hω1]
  · rintro ⟨uz, ωz, rfl, rfl⟩ ψ X
    rw [rigidFlowVel_def, rigidFlowVel_def, map_add, map_smul, zRot_eZ]
    congr 1
    rw [zRot_apply, zRot_apply]
    apply vec3_ext <;> simp <;> ring

/-! ### Cylindrical coordinate frame $(P, \phi, z)$ and $(\bm{e}_P, \bm{e}_\phi, \bm{e}_z)$ -/

/-- Point in cylindrical coordinates $(P, \phi, z) \mapsto (P \cos\phi, P \sin\phi, z)$. -/
def cylPoint (P φ z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![P * Real.cos φ, P * Real.sin φ, z]

/-- Radial cylindrical unit basis vector $\bm{e}_P(\phi) = (\cos\phi, \sin\phi, 0)$. -/
def eP (φ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ, 0]

/-- Azimuthal unit basis vector $\bm{e}_\phi(\phi) = (-\sin\phi, \cos\phi, 0)$. -/
def ePhi (φ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]

theorem cylPoint_def (P φ z : ℝ) :
    cylPoint P φ z = WithLp.toLp 2 ![P * Real.cos φ, P * Real.sin φ, z] := by rfl

theorem eP_def (φ : ℝ) : eP φ = WithLp.toLp 2 ![Real.cos φ, Real.sin φ, 0] := by rfl

theorem ePhi_def (φ : ℝ) : ePhi φ = WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0] := by rfl

@[simp] theorem norm_eP (φ : ℝ) : ‖eP φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3_eq, eP_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact Real.cos_sq_add_sin_sq φ

@[simp] theorem norm_ePhi (φ : ℝ) : ‖ePhi φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3_eq, ePhi_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, zero_pow (by decide : 2 ≠ 0), add_zero]
  linarith [Real.cos_sq_add_sin_sq φ]

@[simp] theorem inner_eP_ePhi (φ : ℝ) : ⟪eP φ, ePhi φ⟫ = 0 := by
  rw [inner_vec3_eq, eP_def, ePhi_def]; simp; ring

@[simp] theorem inner_eP_eZ (φ : ℝ) : ⟪eP φ, eZ⟫ = 0 := by
  rw [inner_vec3_eq, eP_def]; simp

@[simp] theorem inner_ePhi_eZ (φ : ℝ) : ⟪ePhi φ, eZ⟫ = 0 := by
  rw [inner_vec3_eq, ePhi_def]; simp

theorem cylPoint_eq (P φ z : ℝ) : cylPoint P φ z = P • eP φ + z • eZ := by
  rw [cylPoint_def, eP_def]; apply vec3_ext <;> simp

/-- Orthogonal decomposition of any vector in the cylindrical frame
$(\bm{e}_P(\phi), \bm{e}_\phi(\phi), \bm{e}_z)$ (lines 622–624). -/
theorem vec3_decomp_cyl (φ : ℝ) (v : Vec3) :
    v = ⟪v, eP φ⟫ • eP φ + ⟪v, ePhi φ⟫ • ePhi φ + ⟪v, eZ⟫ • eZ := by
  have hcs := Real.cos_sq_add_sin_sq φ
  rw [eP_def, ePhi_def, inner_vec3_eq, inner_vec3_eq, inner_vec3_eq]
  apply vec3_ext
  · simp; linear_combination -v 0 * hcs
  · simp; linear_combination -v 1 * hcs
  · simp

/-- Axisymmetric rigid-body flow velocity in cylindrical coordinates (line 625):
$\bm{v} = u \bm{e}_z - P \omega \bm{e}_\phi$. -/
theorem rigidFlowVel_cylPoint (uz ωz P φ z : ℝ) :
    rigidFlowVel (uz • eZ) (ωz • eZ) (cylPoint P φ z) =
      uz • eZ - (P * ωz) • ePhi φ := by
  rw [rigidFlowVel_def, cylPoint_def, ePhi_def]
  apply vec3_ext <;> simp <;> ring

/-- Action of `meridianReflect` at `cylPoint P φ z` (`P > 0`, line 646):
$\mathrm{meridianReflect}(\bm{X})(\bm{V}) = \bm{V} - 2 (\bm{V} \cdot \bm{e}_\phi) \bm{e}_\phi$. -/
theorem meridianReflect_cylPoint {P : ℝ} (hP : 0 < P) (φ z : ℝ) (V : Vec3) :
    meridianReflect (cylPoint P φ z) V = V - (2 * ⟪V, ePhi φ⟫) • ePhi φ := by
  rw [ePhi_def]
  exact meridianReflect_of_xy hP (Real.cos_sq_add_sin_sq φ) rfl rfl V

/-- Shifted squared cylindrical radius $P'^2 = P^2 + \sigma^2(\alpha_P^2 + \alpha_\phi^2) +
2 P \sigma \alpha_P$ (`Note20231128.tex`, line 645). -/
theorem shifted_cylRadius_sq (P φ z σ : ℝ) (α : Vec3) :
    (cylPoint P φ z + σ • α) 0 ^ 2 + (cylPoint P φ z + σ • α) 1 ^ 2 =
      P ^ 2 + σ ^ 2 * (⟪α, eP φ⟫ ^ 2 + ⟪α, ePhi φ⟫ ^ 2) + 2 * P * σ * ⟪α, eP φ⟫ := by
  have hcs := Real.cos_sq_add_sin_sq φ
  rw [cylPoint_def, eP_def, ePhi_def, inner_vec3_eq, inner_vec3_eq]
  simp
  linear_combination (P ^ 2 - σ ^ 2 * (α 0 ^ 2 + α 1 ^ 2)) * hcs

/-! ### Spherical coordinate frame $(r, \theta, \varphi)$ -/

/-- Point in spherical coordinates
$(r, \theta, \varphi) \mapsto
(r \sin\theta \cos\varphi, r \sin\theta \sin\varphi, r \cos\theta)$. -/
def sphPoint (r θ φ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- Radial spherical unit basis vector
$\bm{e}_r(\theta, \varphi) = (\sin\theta \cos\varphi, \sin\theta \sin\varphi, \cos\theta)$. -/
def eR (θ φ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Polar spherical unit basis vector
$\bm{e}_\theta(\theta, \varphi) = (\cos\theta \cos\varphi, \cos\theta \sin\varphi, -\sin\theta)$. -/
def eTheta (θ φ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

theorem sphPoint_def (r θ φ : ℝ) :
    sphPoint r θ φ = WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ,
      r * Real.sin θ * Real.sin φ, r * Real.cos θ] := by rfl

theorem eR_def (θ φ : ℝ) :
    eR θ φ = WithLp.toLp 2 ![Real.sin θ * Real.cos φ,
      Real.sin θ * Real.sin φ, Real.cos θ] := by rfl

theorem eTheta_def (θ φ : ℝ) :
    eTheta θ φ = WithLp.toLp 2 ![Real.cos θ * Real.cos φ,
      Real.cos θ * Real.sin φ, -Real.sin θ] := by rfl

theorem sphPoint_eq (r θ φ : ℝ) : sphPoint r θ φ = r • eR θ φ := by
  rw [sphPoint_def, eR_def]; apply vec3_ext <;> simp [mul_assoc]

@[simp] theorem norm_eR (θ φ : ℝ) : ‖eR θ φ‖ = 1 := by
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3_eq, eR_def]
  simp
  linear_combination Real.sin θ ^ 2 * hφ + hθ

@[simp] theorem norm_eTheta (θ φ : ℝ) : ‖eTheta θ φ‖ = 1 := by
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3_eq, eTheta_def]
  simp
  linear_combination Real.cos θ ^ 2 * hφ + hθ

@[simp] theorem inner_eR_eTheta (θ φ : ℝ) : ⟪eR θ φ, eTheta θ φ⟫ = 0 := by
  have hφ := Real.cos_sq_add_sin_sq φ
  rw [inner_vec3_eq, eR_def, eTheta_def]
  simp
  linear_combination Real.sin θ * Real.cos θ * hφ

@[simp] theorem inner_eR_ePhi (θ φ : ℝ) : ⟪eR θ φ, ePhi φ⟫ = 0 := by
  rw [inner_vec3_eq, eR_def, ePhi_def]; simp; ring

@[simp] theorem inner_eTheta_ePhi (θ φ : ℝ) : ⟪eTheta θ φ, ePhi φ⟫ = 0 := by
  rw [inner_vec3_eq, eTheta_def, ePhi_def]; simp; ring

/-- Spherical basis dot-product identities (`Note20231128.tex`, lines 868–876). -/
theorem sph_basis_inner_axes (θ φ : ℝ) :
    ⟪eR θ φ, eZ⟫ = Real.cos θ ∧
    ⟪eTheta θ φ, eZ⟫ = -Real.sin θ ∧
    ⟪ePhi φ, eZ⟫ = 0 ∧
    ⟪eR θ φ, eX⟫ = Real.sin θ * Real.cos φ ∧
    ⟪eTheta θ φ, eX⟫ = Real.cos θ * Real.cos φ ∧
    ⟪ePhi φ, eX⟫ = -Real.sin φ := by
  rw [eR_def, eTheta_def, ePhi_def]
  refine ⟨by simp [inner_vec3_eq], by simp [inner_vec3_eq], by simp [inner_vec3_eq],
    by simp [inner_vec3_eq], by simp [inner_vec3_eq], by simp [inner_vec3_eq]⟩

/-- Orthogonal decomposition of any vector in the spherical frame
$(\bm{e}_r(\theta,\varphi), \bm{e}_\theta(\theta,\varphi), \bm{e}_\varphi(\varphi))$
(lines 825, 859). -/
theorem vec3_decomp_sph (θ φ : ℝ) (v : Vec3) :
    v = ⟪v, eR θ φ⟫ • eR θ φ + ⟪v, eTheta θ φ⟫ • eTheta θ φ + ⟪v, ePhi φ⟫ • ePhi φ := by
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  rw [eR_def, eTheta_def, ePhi_def, inner_vec3_eq, inner_vec3_eq, inner_vec3_eq]
  apply vec3_ext
  · simp
    linear_combination -v 0 * (Real.cos φ ^ 2 * hθ + hφ) -
      v 1 * Real.sin φ * Real.cos φ * hθ
  · simp
    linear_combination -v 1 * (Real.sin φ ^ 2 * hθ + hφ) -
      v 0 * Real.sin φ * Real.cos φ * hθ
  · simp
    linear_combination -v 2 * hθ

/-- Axisymmetric rigid-body flow velocity in spherical coordinates (line 830):
$\bm{v} = u \cos\theta\,\bm{e}_r - u \sin\theta\,\bm{e}_\theta -
r \omega \sin\theta\,\bm{e}_\varphi$. -/
theorem rigidFlowVel_sphPoint (uz ωz r θ φ : ℝ) :
    rigidFlowVel (uz • eZ) (ωz • eZ) (sphPoint r θ φ) =
      (uz * Real.cos θ) • eR θ φ - (uz * Real.sin θ) • eTheta θ φ -
        (r * ωz * Real.sin θ) • ePhi φ := by
  have hθ := Real.cos_sq_add_sin_sq θ
  rw [rigidFlowVel_def, sphPoint_def, eR_def, eTheta_def, ePhi_def]
  apply vec3_ext
  · simp; ring
  · simp; ring
  · simp; linear_combination -uz * hθ

/-- Action of `meridianReflect` at `sphPoint r θ φ` when $r \sin\theta > 0$ (line 893):
$\mathrm{meridianReflect}(\bm{X})(\bm{V}) =
\bm{V} - 2 (\bm{V} \cdot \bm{e}_\varphi) \bm{e}_\varphi$. -/
theorem meridianReflect_sphPoint {r θ : ℝ} (hrθ : 0 < r * Real.sin θ) (φ : ℝ) (V : Vec3) :
    meridianReflect (sphPoint r θ φ) V = V - (2 * ⟪V, ePhi φ⟫) • ePhi φ := by
  rw [ePhi_def]
  exact meridianReflect_of_xy hrθ (Real.cos_sq_add_sin_sq φ) rfl rfl V

/-- Shifted spherical norm-squared and axial projection identities (`Note20231128.tex`,
lines 859, 879, 883–884). -/
theorem shifted_sphPoint_identities (r θ φ σ : ℝ) {α : Vec3} (hα : ‖α‖ = 1) :
    ‖sphPoint r θ φ + σ • α‖ ^ 2 = r ^ 2 + σ ^ 2 + 2 * r * σ * ⟪α, eR θ φ⟫ ∧
    (sphPoint r θ φ + σ • α) 2 =
      (r + σ * ⟪α, eR θ φ⟫) * Real.cos θ - σ * ⟪α, eTheta θ φ⟫ * Real.sin θ := by
  refine ⟨?_, ?_⟩
  · rw [sphPoint_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_eR,
      real_inner_self_eq_norm_sq, norm_smul, hα, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm (eR θ φ) α]
    simp only [conj_trivial, one_pow]
    ring
  · have hα_eq := vec3_decomp_sph θ φ α
    conv_lhs => rw [sphPoint_def, hα_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [eR_def, eTheta_def, ePhi_def]
    simp
    ring

end Papers.arxiv_2312_03183
