module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Papers.arxiv_2305_08613.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spatial Generalized Frenet Frame and Velocity Decomposition

This module formalizes the spatial generalized Frenet apparatus from Section 3 of Iakunin and Vega
(`arXiv:2305.08613v2`). Along a regular spatial curve `X : ℝ → EuclideanSpace ℝ (Fin 3)`, it defines
positively oriented orthonormal generalized Frenet frames `(T, N₁, N₂)` and their spatial ODE
system, bridges the generalized curvatures `(κ₁, κ₂, ω)` to the canonical Frenet curvature and
torsion (`InnerProductGeometry.frenetCurvature` and `InnerProductGeometry.frenetTorsion`),
decomposes the antiparallel vortex filament velocity in the normal plane `span(N₁, N₂)`, and derives
the stationary functional formula for `ω`.

## Main declarations

* `Papers.«arxiv-2305.08613».IsGeneralizedFrenetFrame`: positively oriented orthonormal generalized
  Frenet frame `(T, N₁, N₂)` along `X` (`\label{eq:basis}`).
* `Papers.«arxiv-2305.08613».SatisfiesSpatialGeneralizedFrenet`,
  `Papers.«arxiv-2305.08613».spatialKappa₁`, `Papers.«arxiv-2305.08613».spatialKappa₂`,
  `Papers.«arxiv-2305.08613».spatialOmega`,
  `Papers.«arxiv-2305.08613».satisfiesSpatialGeneralizedFrenet_canonical`: spatial generalized
  Frenet system (`\label{eq:frenet_T}`–`\label{eq:frenet_N2}`).
* `Papers.«arxiv-2305.08613».frenetCurvature_eq_sqrt_sq_add_sq`,
  `Papers.«arxiv-2305.08613».frenetTorsion_eq_omega_add`: expressions for canonical Frenet
  curvature and torsion in terms of `(κ₁, κ₂, ω)` (`\label{eq:curvature}`, `\label{eq:torsion}`).
* `Papers.«arxiv-2305.08613».frenetUCoeff` (`frenetUCoeff_def`),
  `Papers.«arxiv-2305.08613».frenetVCoeff` (`frenetVCoeff_def`),
  `Papers.«arxiv-2305.08613».liaVelocity_eq_frame_comb`,
  `Papers.«arxiv-2305.08613».interactionVelocity_eq_frame_comb`,
  `Papers.«arxiv-2305.08613».antiparallelFilamentRHS_eq_frame_comb`: normal-frame velocity
  decomposition (`\label{eq:system_basis}`–`\label{eq:v_coeff}`).
* `Papers.«arxiv-2305.08613».omega_eq_stat`: stationary functional expression for `ω` when
  `n₁² + n₂² ≠ 0` (`\label{eq:omega_stat}`).

## Source correspondence

* `frenet.tex` (`arXiv:2305.08613v2`), lines 6–25
  (`\label{eq:basis}`–`\label{eq:torsion}`), lines 33–42
  (`\label{eq:system_basis}`–`\label{eq:v_coeff}`), and lines 83–89 (`\label{eq:omega_stat}`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2305_08613

section OrthonormalDerivHelpers

private lemma inner_deriv_unit_self {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hunit : ∀ᶠ r in nhds s, ‖f r‖ = 1) :
    inner ℝ (deriv f s) (f s) = 0 := by
  have hev : (fun r ↦ inner ℝ (f r) (f r)) =ᶠ[nhds s] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun r hr ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hr, one_pow]
  have h1 := (hf.hasDerivAt.inner ℝ hf.hasDerivAt).unique
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
  have hcomm := real_inner_comm (f s) (deriv f s)
  linarith

private lemma inner_deriv_ortho {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s)
    (horth : ∀ᶠ r in nhds s, inner ℝ (f r) (g r) = 0) :
    inner ℝ (deriv f s) (g s) = -inner ℝ (f s) (deriv g s) := by
  have h1 := (hf.hasDerivAt.inner ℝ hg.hasDerivAt).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq horth)
  linarith

end OrthonormalDerivHelpers

section GeneralizedSpatialFrenet

/-- Pointwise condition at parameter `s` that `(T, N₁, N₂)` forms a positively oriented
orthonormal generalized Frenet frame along a regular curve `X : ℝ → EuclideanSpace ℝ (Fin 3)`:
`X_s(s) ≠ 0`, `T(s) = X_s(s) / ‖X_s(s)‖`, `‖N₁(s)‖ = 1`, `N₁(s) ⊥ T(s)`, and
`N₂(s) = T(s) ∧ N₁(s)` (`\label{eq:basis}`). -/
def IsGeneralizedFrenetFrame (X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : Prop :=
  deriv X s ≠ 0 ∧ T s = InnerProductGeometry.curveTangent X s ∧ ‖N₁ s‖ = 1 ∧
    inner ℝ (N₁ s) (T s) = 0 ∧ N₂ s = vec3Cross (T s) (N₁ s)

@[simp]
lemma isGeneralizedFrenetFrame_iff (X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    IsGeneralizedFrenetFrame X T N₁ N₂ s ↔
      deriv X s ≠ 0 ∧ T s = InnerProductGeometry.curveTangent X s ∧ ‖N₁ s‖ = 1 ∧
        inner ℝ (N₁ s) (T s) = 0 ∧ N₂ s = vec3Cross (T s) (N₁ s) := by rfl

namespace IsGeneralizedFrenetFrame

variable {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}

lemma deriv_ne_zero (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : deriv X s ≠ 0 := hf.1

lemma norm_deriv_pos (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : 0 < ‖deriv X s‖ :=
  norm_pos_iff.mpr hf.deriv_ne_zero

lemma norm_deriv_ne_zero (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : ‖deriv X s‖ ≠ 0 :=
  hf.norm_deriv_pos.ne'

lemma T_eq_curveTangent (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) :
    T s = InnerProductGeometry.curveTangent X s := hf.2.1

lemma norm_T (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : ‖T s‖ = 1 := by
  rw [hf.T_eq_curveTangent]
  exact InnerProductGeometry.norm_curveTangent hf.deriv_ne_zero

lemma norm_N₁ (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : ‖N₁ s‖ = 1 := hf.2.2.1

lemma inner_N₁_T (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : inner ℝ (N₁ s) (T s) = 0 :=
  hf.2.2.2.1

lemma inner_T_N₁ (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : inner ℝ (T s) (N₁ s) = 0 := by
  rw [real_inner_comm, hf.inner_N₁_T]

lemma N₂_eq_vec3Cross (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) :
    N₂ s = vec3Cross (T s) (N₁ s) := hf.2.2.2.2

lemma inner_T_N₂ (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : inner ℝ (T s) (N₂ s) = 0 := by
  rw [hf.N₂_eq_vec3Cross, inner_vec3Cross_self_left]

lemma inner_N₂_T (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : inner ℝ (N₂ s) (T s) = 0 := by
  rw [real_inner_comm, hf.inner_T_N₂]

lemma inner_N₁_N₂ (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : inner ℝ (N₁ s) (N₂ s) = 0 := by
  rw [hf.N₂_eq_vec3Cross, inner_vec3Cross_self_right]

lemma inner_N₂_N₁ (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : inner ℝ (N₂ s) (N₁ s) = 0 := by
  rw [real_inner_comm, hf.inner_N₁_N₂]

lemma norm_N₂ (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) : ‖N₂ s‖ = 1 := by
  have hsq : ‖N₂ s‖ ^ 2 = 1 ^ 2 := by
    rw [hf.N₂_eq_vec3Cross, norm_sq_vec3Cross, hf.norm_T, hf.norm_N₁, hf.inner_T_N₁]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

lemma deriv_eq_norm_smul_T (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) :
    deriv X s = ‖deriv X s‖ • T s := by
  rw [hf.T_eq_curveTangent, InnerProductGeometry.curveTangent_def, smul_smul,
    mul_inv_cancel₀ hf.norm_deriv_ne_zero, one_smul]

lemma apply_zero_T (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) (hX : DifferentiableAt ℝ X s) :
    T s 0 = deriv (fun q ↦ X q 0) s / ‖deriv X s‖ := by
  rw [hf.T_eq_curveTangent, InnerProductGeometry.curveTangent_def, PiLp.smul_apply, smul_eq_mul,
    deriv_vec3_apply hX 0, inv_mul_eq_div]

/-- A generalized Frenet frame `(T(s), N₁(s), N₂(s))` is an orthonormal triple in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem orthonormal (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) :
    Orthonormal ℝ ![T s, N₁ s, N₂ s] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hf.norm_T, hf.norm_N₁, hf.norm_N₂, hf.inner_T_N₁,
      hf.inner_N₁_T, hf.inner_T_N₂, hf.inner_N₂_T, hf.inner_N₁_N₂, hf.inner_N₂_N₁]

/-- Cyclic cross product `T(s) ∧ N₂(s) = -N₁(s)`. -/
theorem vec3Cross_T_N₂ (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) :
    vec3Cross (T s) (N₂ s) = -N₁ s := by
  rw [hf.N₂_eq_vec3Cross, vec3Cross_vec3Cross_right, hf.inner_T_N₁, real_inner_self_eq_norm_sq,
    hf.norm_T]
  simp

/-- Cyclic cross product `N₁(s) ∧ N₂(s) = T(s)`. -/
theorem vec3Cross_N₁_N₂ (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) :
    vec3Cross (N₁ s) (N₂ s) = T s := by
  rw [hf.N₂_eq_vec3Cross, vec3Cross_vec3Cross_right, real_inner_self_eq_norm_sq, hf.norm_N₁,
    hf.inner_N₁_T]
  simp

/-- Orthonormal basis expansion of an arbitrary vector `v` in `(T(s), N₁(s), N₂(s))`. -/
theorem basis_expansion (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s)
    (v : EuclideanSpace ℝ (Fin 3)) :
    v = inner ℝ v (T s) • T s + inner ℝ v (N₁ s) • N₁ s + inner ℝ v (N₂ s) • N₂ s := by
  let w := v - inner ℝ v (T s) • T s - inner ℝ v (N₁ s) • N₁ s
  have hwT : inner ℝ w (T s) = 0 := by
    simp [w, inner_sub_left, real_inner_smul_left, hf.norm_T, hf.inner_N₁_T]
  have hwN₁ : inner ℝ w (N₁ s) = 0 := by
    simp [w, inner_sub_left, real_inner_smul_left, hf.norm_N₁, hf.inner_T_N₁]
  have hwN₂ : inner ℝ (N₂ s) w = inner ℝ v (N₂ s) := by
    rw [real_inner_comm]
    simp [w, inner_sub_left, real_inner_smul_left, hf.inner_T_N₂, hf.inner_N₁_N₂]
  have hcross : vec3Cross w (N₂ s) = 0 := by
    rw [hf.N₂_eq_vec3Cross, vec3Cross_vec3Cross_right, hwN₁, hwT]
    simp
  have hdouble : vec3Cross (N₂ s) (vec3Cross w (N₂ s)) = w - inner ℝ v (N₂ s) • N₂ s := by
    rw [vec3Cross_vec3Cross_right, real_inner_self_eq_norm_sq, hf.norm_N₂, hwN₂]
    simp
  rw [hcross, vec3Cross_zero_right] at hdouble
  have hw_eq : w = inner ℝ v (N₂ s) • N₂ s := sub_eq_zero.mp hdouble.symm
  dsimp only [w] at hw_eq
  rw [← hw_eq]
  abel

/-- Parseval identity `T₁² + n₁² + n₂² = 1` for the first coordinates of `(T(s), N₁(s), N₂(s))`. -/
theorem sq_zero_sum_eq_one (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) :
    T s 0 ^ 2 + N₁ s 0 ^ 2 + N₂ s 0 ^ 2 = 1 := by
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) (hf.basis_expansion e₁)
  simp only [e₁_apply_zero, inner_vec3_e₁_left, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at h0
  linarith [h0]

end IsGeneralizedFrenetFrame

/-- Spatial generalized Frenet ODE system at parameter `s` (`∂_q = ‖X_s‖⁻¹ ∂_s`):
`T_s = ‖X_s‖ (κ₁ N₁ - κ₂ N₂)`, `N_{1,s} = ‖X_s‖ (-κ₁ T + ω N₂)`, and
`N_{2,s} = ‖X_s‖ (κ₂ T - ω N₁)` (`\label{eq:frenet_T}`–`\label{eq:frenet_N2}`). -/
def SatisfiesSpatialGeneralizedFrenet (X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (κ₁ κ₂ ω : ℝ → ℝ) (s : ℝ) : Prop :=
  deriv T s = ‖deriv X s‖ • (κ₁ s • N₁ s - κ₂ s • N₂ s) ∧
    deriv N₁ s = ‖deriv X s‖ • (-κ₁ s • T s + ω s • N₂ s) ∧
    deriv N₂ s = ‖deriv X s‖ • (κ₂ s • T s - ω s • N₁ s)

@[simp]
lemma satisfiesSpatialGeneralizedFrenet_iff (X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (κ₁ κ₂ ω : ℝ → ℝ) (s : ℝ) :
    SatisfiesSpatialGeneralizedFrenet X T N₁ N₂ κ₁ κ₂ ω s ↔
      deriv T s = ‖deriv X s‖ • (κ₁ s • N₁ s - κ₂ s • N₂ s) ∧
        deriv N₁ s = ‖deriv X s‖ • (-κ₁ s • T s + ω s • N₂ s) ∧
        deriv N₂ s = ‖deriv X s‖ • (κ₂ s • T s - ω s • N₁ s) := by rfl

/-- First generalized normal curvature `κ₁(s) = ‖X_s(s)‖⁻¹ ⟨T_s(s), N₁(s)⟩`. -/
noncomputable def spatialKappa₁ (X T N₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  ‖deriv X s‖⁻¹ * inner ℝ (deriv T s) (N₁ s)

@[simp]
lemma spatialKappa₁_apply (X T N₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    spatialKappa₁ X T N₁ s = ‖deriv X s‖⁻¹ * inner ℝ (deriv T s) (N₁ s) := by rfl

/-- Second generalized normal curvature `κ₂(s) = -‖X_s(s)‖⁻¹ ⟨T_s(s), N₂(s)⟩`. -/
noncomputable def spatialKappa₂ (X T N₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  -‖deriv X s‖⁻¹ * inner ℝ (deriv T s) (N₂ s)

@[simp]
lemma spatialKappa₂_apply (X T N₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    spatialKappa₂ X T N₂ s = -‖deriv X s‖⁻¹ * inner ℝ (deriv T s) (N₂ s) := by rfl

/-- Generalized torsion-rate coefficient `ω(s) = ‖X_s(s)‖⁻¹ ⟨N_{1,s}(s), N₂(s)⟩`. -/
noncomputable def spatialOmega (X N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  ‖deriv X s‖⁻¹ * inner ℝ (deriv N₁ s) (N₂ s)

@[simp]
lemma spatialOmega_apply (X N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    spatialOmega X N₁ N₂ s = ‖deriv X s‖⁻¹ * inner ℝ (deriv N₁ s) (N₂ s) := by rfl

/-- Any differentiable generalized Frenet frame along `X` near `s` automatically satisfies
`SatisfiesSpatialGeneralizedFrenet` with `(spatialKappa₁, spatialKappa₂, spatialOmega)`. -/
theorem satisfiesSpatialGeneralizedFrenet_canonical {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {s : ℝ} (hframe : ∀ᶠ r in nhds s, IsGeneralizedFrenetFrame X T N₁ N₂ r)
    (hT : DifferentiableAt ℝ T s) (hN₁ : DifferentiableAt ℝ N₁ s) :
    SatisfiesSpatialGeneralizedFrenet X T N₁ N₂
      (spatialKappa₁ X T N₁) (spatialKappa₂ X T N₂) (spatialOmega X N₁ N₂) s := by
  have hf := hframe.self_of_nhds
  have hL : ‖deriv X s‖ ≠ 0 := hf.norm_deriv_ne_zero
  have hN₂ : DifferentiableAt ℝ N₂ s :=
    ((hasDerivAt_vec3Cross hT.hasDerivAt hN₁.hasDerivAt).congr_of_eventuallyEq
      (hframe.mono fun _ hr ↦ hr.N₂_eq_vec3Cross)).differentiableAt
  have hdTT := inner_deriv_unit_self hT (hframe.mono fun _ hr ↦ hr.norm_T)
  have hdN₁N₁ := inner_deriv_unit_self hN₁ (hframe.mono fun _ hr ↦ hr.norm_N₁)
  have hdN₂N₂ := inner_deriv_unit_self hN₂ (hframe.mono fun _ hr ↦ hr.norm_N₂)
  have hdN₁T : inner ℝ (deriv N₁ s) (T s) = -inner ℝ (deriv T s) (N₁ s) := by
    rw [inner_deriv_ortho hN₁ hT (hframe.mono fun _ hr ↦ hr.inner_N₁_T), real_inner_comm]
  have hdN₂T : inner ℝ (deriv N₂ s) (T s) = -inner ℝ (deriv T s) (N₂ s) := by
    rw [inner_deriv_ortho hN₂ hT (hframe.mono fun _ hr ↦ hr.inner_N₂_T), real_inner_comm]
  have hdN₂N₁ : inner ℝ (deriv N₂ s) (N₁ s) = -inner ℝ (deriv N₁ s) (N₂ s) := by
    rw [inner_deriv_ortho hN₂ hN₁ (hframe.mono fun _ hr ↦ hr.inner_N₂_N₁), real_inner_comm]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hf.basis_expansion (deriv T s)]
    rw [hdTT, zero_smul, zero_add, spatialKappa₁_apply, spatialKappa₂_apply]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hL]
    ring
  · conv_lhs => rw [hf.basis_expansion (deriv N₁ s)]
    rw [hdN₁N₁, zero_smul, add_zero, hdN₁T, spatialKappa₁_apply, spatialOmega_apply]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hL]
  · conv_lhs => rw [hf.basis_expansion (deriv N₂ s)]
    rw [hdN₂N₂, zero_smul, add_zero, hdN₂T, hdN₂N₁, spatialKappa₂_apply, spatialOmega_apply]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hL]
    ring

private lemma curveNormalAccel_eq_frame_comb {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {κ₁ κ₂ : ℝ → ℝ} {s : ℝ} (hX : ContDiffAt ℝ 2 X s)
    (hframe : ∀ᶠ r in nhds s, IsGeneralizedFrenetFrame X T N₁ N₂ r)
    (hdT : deriv T s = ‖deriv X s‖ • (κ₁ s • N₁ s - κ₂ s • N₂ s)) :
    InnerProductGeometry.curveNormalAccel X s =
      (‖deriv X s‖ ^ 2) • (κ₁ s • N₁ s - κ₂ s • N₂ s) := by
  have hf := hframe.self_of_nhds
  have hdTeq : deriv T s = deriv (InnerProductGeometry.curveTangent X) s :=
    Filter.EventuallyEq.deriv_eq (hframe.mono fun _ hr ↦ hr.T_eq_curveTangent)
  have hacc := InnerProductGeometry.deriv_curveTangent_eq_curveNormalAccel hX hf.deriv_ne_zero
  rw [← hdTeq, hdT] at hacc
  calc
    InnerProductGeometry.curveNormalAccel X s =
        ‖deriv X s‖ • (‖deriv X s‖⁻¹ • InnerProductGeometry.curveNormalAccel X s) := by
      rw [smul_smul, mul_inv_cancel₀ hf.norm_deriv_ne_zero, one_smul]
    _ = (‖deriv X s‖ ^ 2) • (κ₁ s • N₁ s - κ₂ s • N₂ s) := by rw [← hacc, smul_smul, sq]

private lemma norm_linComb_N₁_N₂ {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) (a b : ℝ) :
    ‖a • N₁ s + b • N₂ s‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : ‖a • N₁ s + b • N₂ s‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hf.norm_N₁, real_inner_self_eq_norm_sq, hf.norm_N₂,
      hf.inner_N₁_N₂, hf.inner_N₂_N₁]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma principalNormal_eq_frame_comb {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {κ₁ κ₂ : ℝ → ℝ} {s : ℝ} (hX : ContDiffAt ℝ 2 X s)
    (hframe : ∀ᶠ r in nhds s, IsGeneralizedFrenetFrame X T N₁ N₂ r)
    (hdT : deriv T s = ‖deriv X s‖ • (κ₁ s • N₁ s - κ₂ s • N₂ s))
    (hκ : κ₁ s ^ 2 + κ₂ s ^ 2 ≠ 0) :
    InnerProductGeometry.principalNormal X s =
      (Real.sqrt (κ₁ s ^ 2 + κ₂ s ^ 2))⁻¹ • (κ₁ s • N₁ s - κ₂ s • N₂ s) := by
  have hf := hframe.self_of_nhds
  have hkn : Real.sqrt (κ₁ s ^ 2 + κ₂ s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hκ.symm)).ne'
  rw [InnerProductGeometry.principalNormal_def, curveNormalAccel_eq_frame_comb hX hframe hdT,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg, ← neg_smul,
    norm_linComb_N₁_N₂ hf, neg_sq, smul_smul]
  congr 1
  field_simp [hf.norm_deriv_ne_zero, hkn]

private lemma curveBinormal_eq_frame_comb {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {κ₁ κ₂ : ℝ → ℝ} {s : ℝ} (hX : ContDiffAt ℝ 2 X s)
    (hframe : ∀ᶠ r in nhds s, IsGeneralizedFrenetFrame X T N₁ N₂ r)
    (hdT : deriv T s = ‖deriv X s‖ • (κ₁ s • N₁ s - κ₂ s • N₂ s))
    (hκ : κ₁ s ^ 2 + κ₂ s ^ 2 ≠ 0) :
    InnerProductGeometry.curveBinormal X s =
      (Real.sqrt (κ₁ s ^ 2 + κ₂ s ^ 2))⁻¹ • (κ₂ s • N₁ s + κ₁ s • N₂ s) := by
  have hf := hframe.self_of_nhds
  rw [InnerProductGeometry.curveBinormal_def, ← vec3Cross_def, ← hf.T_eq_curveTangent,
    principalNormal_eq_frame_comb hX hframe hdT hκ, vec3Cross_smul_right, vec3Cross_sub_right,
    vec3Cross_smul_right, vec3Cross_smul_right, ← hf.N₂_eq_vec3Cross, hf.vec3Cross_T_N₂]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Canonical Frenet curvature expressed in the generalized Frenet frame:
`κ = √(κ₁² + κ₂²)` (`\label{eq:curvature}`). -/
theorem frenetCurvature_eq_sqrt_sq_add_sq {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {κ₁ κ₂ : ℝ → ℝ} {s : ℝ} (hX : ContDiffAt ℝ 2 X s)
    (hframe : ∀ᶠ r in nhds s, IsGeneralizedFrenetFrame X T N₁ N₂ r)
    (hdT : deriv T s = ‖deriv X s‖ • (κ₁ s • N₁ s - κ₂ s • N₂ s)) :
    InnerProductGeometry.frenetCurvature X s = Real.sqrt (κ₁ s ^ 2 + κ₂ s ^ 2) := by
  have hf := hframe.self_of_nhds
  rw [InnerProductGeometry.frenetCurvature_def, curveNormalAccel_eq_frame_comb hX hframe hdT,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    inv_mul_cancel_left₀ (pow_ne_zero 2 hf.norm_deriv_ne_zero), sub_eq_add_neg, ← neg_smul,
    norm_linComb_N₁_N₂ hf, neg_sq]

/-- Canonical Frenet torsion expressed in the generalized Frenet frame:
`τ = ω + (κ₂ κ_{1,q} - κ₁ κ_{2,q}) / (κ₁² + κ₂²)` where `κ_{i,q} = κ_{i,s} / ‖X_s‖`
(`\label{eq:torsion}`). -/
theorem frenetTorsion_eq_omega_add {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {κ₁ κ₂ ω : ℝ → ℝ} {s : ℝ} (hX : ContDiffAt ℝ 3 X s)
    (hκ₁ : DifferentiableAt ℝ κ₁ s) (hκ₂ : DifferentiableAt ℝ κ₂ s)
    (hframe : ∀ᶠ r in nhds s, IsGeneralizedFrenetFrame X T N₁ N₂ r)
    (hfrenet : ∀ᶠ r in nhds s, SatisfiesSpatialGeneralizedFrenet X T N₁ N₂ κ₁ κ₂ ω r)
    (hκ : κ₁ s ^ 2 + κ₂ s ^ 2 ≠ 0) :
    InnerProductGeometry.frenetTorsion X s =
      ω s + (κ₂ s * (deriv κ₁ s / ‖deriv X s‖) - κ₁ s * (deriv κ₂ s / ‖deriv X s‖)) /
        (κ₁ s ^ 2 + κ₂ s ^ 2) := by
  have hf := hframe.self_of_nhds
  have hfs := hfrenet.self_of_nhds
  have hκ_pos : 0 < κ₁ s ^ 2 + κ₂ s ^ 2 := lt_of_le_of_ne (by positivity) hκ.symm
  have hsqrt_pos : 0 < Real.sqrt (κ₁ s ^ 2 + κ₂ s ^ 2) := Real.sqrt_pos.mpr hκ_pos
  have hacc_ne : InnerProductGeometry.curveNormalAccel X s ≠ 0 := by
    rw [← norm_ne_zero_iff, curveNormalAccel_eq_frame_comb (hX.of_le (by norm_num)) hframe hfs.1,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg, ← neg_smul,
      norm_linComb_N₁_N₂ hf, neg_sq]
    exact mul_ne_zero (pow_ne_zero 2 hf.norm_deriv_ne_zero) hsqrt_pos.ne'
  let κnorm : ℝ → ℝ := fun r ↦ Real.sqrt (κ₁ r ^ 2 + κ₂ r ^ 2)
  let c₁ : ℝ → ℝ := fun r ↦ κ₁ r / κnorm r
  let c₂ : ℝ → ℝ := fun r ↦ κ₂ r / κnorm r
  have hkn_ne : κnorm s ≠ 0 := hsqrt_pos.ne'
  have hsq_kn : κnorm s ^ 2 = κ₁ s ^ 2 + κ₂ s ^ 2 := Real.sq_sqrt hκ_pos.le
  have hN₁_ev : N₁ =ᶠ[nhds s] fun r ↦
      c₁ r • InnerProductGeometry.principalNormal X r +
        c₂ r • InnerProductGeometry.curveBinormal X r := by
    have hcont_κ : ContinuousAt (fun r ↦ κ₁ r ^ 2 + κ₂ r ^ 2) s :=
      (hκ₁.continuousAt.pow 2).add (hκ₂.continuousAt.pow 2)
    obtain ⟨U, hU_sub, hU_open, hsU⟩ := mem_nhds_iff.mp
      ((hX.eventually (by norm_num)).and (hframe.and (hfrenet.and (hcont_κ.eventually_ne hκ))))
    filter_upwards [hU_open.mem_nhds hsU] with r hrU
    obtain ⟨hXr3, hfr, hfsr, hκr⟩ := hU_sub hrU
    have hframe_r : ∀ᶠ u in nhds r, IsGeneralizedFrenetFrame X T N₁ N₂ u :=
      Filter.eventually_of_mem (hU_open.mem_nhds hrU) fun u hu ↦ (hU_sub hu).2.1
    have hκr_pos : 0 < κ₁ r ^ 2 + κ₂ r ^ 2 := lt_of_le_of_ne (by positivity) hκr.symm
    have hknr : κnorm r ≠ 0 := (Real.sqrt_pos.mpr hκr_pos).ne'
    rw [principalNormal_eq_frame_comb (hXr3.of_le (by norm_num)) hframe_r hfsr.1 hκr,
      curveBinormal_eq_frame_comb (hXr3.of_le (by norm_num)) hframe_r hfsr.1 hκr]
    dsimp only [c₁, c₂, κnorm]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hknr]
    rw [Real.sq_sqrt hκr_pos.le]
    ring
  have hN₂_PB : N₂ s = -c₂ s • InnerProductGeometry.principalNormal X s +
      c₁ s • InnerProductGeometry.curveBinormal X s := by
    rw [principalNormal_eq_frame_comb (hX.of_le (by norm_num)) hframe hfs.1 hκ,
      curveBinormal_eq_frame_comb (hX.of_le (by norm_num)) hframe hfs.1 hκ]
    dsimp only [c₁, c₂, κnorm]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hkn_ne]
    rw [hsq_kn]
    ring
  have hκnorm_deriv : HasDerivAt κnorm
      ((κ₁ s * deriv κ₁ s + κ₂ s * deriv κ₂ s) / κnorm s) s := by
    have hsq : HasDerivAt (fun r ↦ κ₁ r ^ 2 + κ₂ r ^ 2)
        (2 * κ₁ s * deriv κ₁ s + 2 * κ₂ s * deriv κ₂ s) s :=
      ((hκ₁.hasDerivAt.pow 2).add (hκ₂.hasDerivAt.pow 2)).congr_deriv (by ring)
    refine (hsq.sqrt hκ).congr_deriv ?_
    change (2 * κ₁ s * deriv κ₁ s + 2 * κ₂ s * deriv κ₂ s) / (2 * κnorm s) = _
    field_simp [hkn_ne]
  have hc₁_deriv := hκ₁.hasDerivAt.div hκnorm_deriv hkn_ne
  have hc₂_deriv := hκ₂.hasDerivAt.div hκnorm_deriv hkn_ne
  have hdN₁_eq : deriv N₁ s = _ :=
    (((hc₁_deriv.smul (InnerProductGeometry.hasDerivAt_principalNormal hX hf.deriv_ne_zero
      hacc_ne)).add (hc₂_deriv.smul (InnerProductGeometry.hasDerivAt_curveBinormal hX
      hf.deriv_ne_zero hacc_ne))).congr_of_eventuallyEq hN₁_ev).deriv
  have hlhs : inner ℝ (deriv N₁ s) (N₂ s) = ‖deriv X s‖ * ω s := by
    rw [hfs.2.1, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hf.inner_T_N₂, real_inner_self_eq_norm_sq, hf.norm_N₂]
    ring
  rw [hdN₁_eq, hN₂_PB] at hlhs
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    InnerProductGeometry.inner_curveTangent_principalNormal,
    InnerProductGeometry.inner_curveTangent_curveBinormal,
    InnerProductGeometry.inner_principalNormal_curveBinormal,
    InnerProductGeometry.inner_curveBinormal_principalNormal,
    real_inner_self_eq_norm_sq, InnerProductGeometry.norm_principalNormal hacc_ne,
    InnerProductGeometry.norm_curveBinormal hf.deriv_ne_zero hacc_ne, one_pow,
    Pi.div_apply] at hlhs
  dsimp only [c₁, c₂] at hlhs
  field_simp [hkn_ne] at hlhs
  have hκ_sq : κnorm s ^ 4 = (κ₁ s ^ 2 + κ₂ s ^ 2) ^ 2 := by
    calc κnorm s ^ 4 = (κnorm s ^ 2) ^ 2 := by ring
    _ = (κ₁ s ^ 2 + κ₂ s ^ 2) ^ 2 := by rw [hsq_kn]
  rw [hsq_kn, hκ_sq] at hlhs
  have hprod : (κ₁ s ^ 2 + κ₂ s ^ 2) *
      ((κ₁ s ^ 2 + κ₂ s ^ 2) * ‖deriv X s‖ * InnerProductGeometry.frenetTorsion X s -
        ((κ₁ s ^ 2 + κ₂ s ^ 2) * ‖deriv X s‖ * ω s +
          (κ₂ s * deriv κ₁ s - κ₁ s * deriv κ₂ s))) = 0 := by
    linear_combination hlhs
  have hlin : (κ₁ s ^ 2 + κ₂ s ^ 2) * ‖deriv X s‖ * InnerProductGeometry.frenetTorsion X s =
      (κ₁ s ^ 2 + κ₂ s ^ 2) * ‖deriv X s‖ * ω s + (κ₂ s * deriv κ₁ s - κ₁ s * deriv κ₂ s) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hκ)
  field_simp [hf.norm_deriv_ne_zero, hκ]
  linarith [hlin]

end GeneralizedSpatialFrenet

section VelocityDecompositionAndStationaryOmega

/-- Coefficient `u = κ₂ + (ε x₁ / (x₁² + r_c²)) n₂` along `N₁` in the generalized Frenet form of
the antiparallel vortex filament equation (`\label{eq:u_coeff}`). -/
noncomputable def frenetUCoeff (ε r_c κ₂ x₁ n₂ : ℝ) : ℝ :=
  κ₂ + interactionFactor ε r_c x₁ * n₂

lemma frenetUCoeff_def (ε r_c κ₂ x₁ n₂ : ℝ) :
    frenetUCoeff ε r_c κ₂ x₁ n₂ = κ₂ + interactionFactor ε r_c x₁ * n₂ := by rfl

@[simp]
lemma frenetUCoeff_zero_eps (r_c κ₂ x₁ n₂ : ℝ) : frenetUCoeff 0 r_c κ₂ x₁ n₂ = κ₂ := by
  simp [frenetUCoeff_def]

@[simp]
lemma frenetUCoeff_zero_n2 (ε r_c κ₂ x₁ : ℝ) : frenetUCoeff ε r_c κ₂ x₁ 0 = κ₂ := by
  simp [frenetUCoeff_def]

/-- Coefficient `v = κ₁ - (ε x₁ / (x₁² + r_c²)) n₁` along `N₂` in the generalized Frenet form of
the antiparallel vortex filament equation (`\label{eq:v_coeff}`). -/
noncomputable def frenetVCoeff (ε r_c κ₁ x₁ n₁ : ℝ) : ℝ :=
  κ₁ - interactionFactor ε r_c x₁ * n₁

lemma frenetVCoeff_def (ε r_c κ₁ x₁ n₁ : ℝ) :
    frenetVCoeff ε r_c κ₁ x₁ n₁ = κ₁ - interactionFactor ε r_c x₁ * n₁ := by rfl

@[simp]
lemma frenetVCoeff_zero_eps (r_c κ₁ x₁ n₁ : ℝ) : frenetVCoeff 0 r_c κ₁ x₁ n₁ = κ₁ := by
  simp [frenetVCoeff_def]

@[simp]
lemma frenetVCoeff_zero_n1 (ε r_c κ₁ x₁ : ℝ) : frenetVCoeff ε r_c κ₁ x₁ 0 = κ₁ := by
  simp [frenetVCoeff_def]

/-- Decomposition of the local self-induction velocity `liaVelocity` in a generalized Frenet
frame: `(X_s ∧ X_{ss}) / ‖X_s‖³ = κ₂ N₁ + κ₁ N₂`. -/
theorem liaVelocity_eq_frame_comb {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {κ₁ κ₂ : ℝ → ℝ} {s : ℝ} (hX : ContDiffAt ℝ 2 X s)
    (hframe : ∀ᶠ r in nhds s, IsGeneralizedFrenetFrame X T N₁ N₂ r)
    (hdT : deriv T s = ‖deriv X s‖ • (κ₁ s • N₁ s - κ₂ s • N₂ s)) :
    liaVelocity X s = κ₂ s • N₁ s + κ₁ s • N₂ s := by
  have hf := hframe.self_of_nhds
  have hcross_acc : vec3Cross (deriv X s) (deriv (deriv X) s) =
      vec3Cross (deriv X s) (InnerProductGeometry.curveNormalAccel X s) := by
    rw [InnerProductGeometry.curveNormalAccel_def, vec3Cross_sub_right, vec3Cross_smul_right,
      vec3Cross_smul_right, vec3Cross_self, smul_zero, smul_zero, sub_zero]
  have hcross : vec3Cross (deriv X s) (InnerProductGeometry.curveNormalAccel X s) =
      (‖deriv X s‖ ^ 3) • (κ₂ s • N₁ s + κ₁ s • N₂ s) := by
    rw [curveNormalAccel_eq_frame_comb hX hframe hdT]
    conv_lhs => arg 1; rw [hf.deriv_eq_norm_smul_T]
    rw [vec3Cross_smul_left, vec3Cross_smul_right, vec3Cross_sub_right,
      vec3Cross_smul_right, vec3Cross_smul_right, ← hf.N₂_eq_vec3Cross, hf.vec3Cross_T_N₂,
      smul_neg, sub_neg_eq_add, smul_smul]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [liaVelocity_def, hcross_acc, hcross, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 3 hf.norm_deriv_ne_zero), one_smul]

/-- Decomposition of the regularized interaction velocity in a generalized Frenet frame:
`interactionVelocity = (factor * n₂) N₁ - (factor * n₁) N₂`. -/
theorem interactionVelocity_eq_frame_comb (ε r_c : ℝ)
    {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s) :
    interactionVelocity ε r_c X s =
      (interactionFactor ε r_c (X s 0) * N₂ s 0) • N₁ s -
        (interactionFactor ε r_c (X s 0) * N₁ s 0) • N₂ s := by
  rw [interactionVelocity_def]
  conv_lhs => arg 2; arg 1; rw [hf.deriv_eq_norm_smul_T]
  rw [vec3Cross_smul_left, smul_smul, neg_mul, div_mul_cancel₀ _ hf.norm_deriv_ne_zero]
  conv_lhs => arg 2; arg 2; rw [hf.basis_expansion e₁]
  simp only [inner_vec3_e₁_left, vec3Cross_add_right, vec3Cross_smul_right, vec3Cross_self,
    ← hf.N₂_eq_vec3Cross, hf.vec3Cross_T_N₂]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul, mul_zero, zero_add]
  ring

/-- Generalized Frenet frame decomposition of the right-hand side of the antiparallel vortex
filament PDE: `antiparallelFilamentRHS = u N₁ + v N₂` (`\label{eq:system_basis}`). -/
theorem antiparallelFilamentRHS_eq_frame_comb (ε r_c : ℝ)
    {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {κ₁ κ₂ : ℝ → ℝ} {s : ℝ}
    (hX : ContDiffAt ℝ 2 X s)
    (hframe : ∀ᶠ r in nhds s, IsGeneralizedFrenetFrame X T N₁ N₂ r)
    (hdT : deriv T s = ‖deriv X s‖ • (κ₁ s • N₁ s - κ₂ s • N₂ s)) :
    antiparallelFilamentRHS ε r_c X s =
      frenetUCoeff ε r_c (κ₂ s) (X s 0) (N₂ s 0) • N₁ s +
        frenetVCoeff ε r_c (κ₁ s) (X s 0) (N₁ s 0) • N₂ s := by
  rw [antiparallelFilamentRHS_def, liaVelocity_eq_frame_comb hX hframe hdT,
    interactionVelocity_eq_frame_comb ε r_c hframe.self_of_nhds, frenetUCoeff_def,
    frenetVCoeff_def]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Stationary functional expression for `ω` when `n₁² + n₂² ≠ 0` (`\label{eq:omega_stat}`). -/
theorem omega_eq_stat {X T N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {κ₁ κ₂ ω : ℝ → ℝ} {s : ℝ}
    (hX : DifferentiableAt ℝ X s) (hN₁ : DifferentiableAt ℝ N₁ s)
    (hN₂ : DifferentiableAt ℝ N₂ s) (hf : IsGeneralizedFrenetFrame X T N₁ N₂ s)
    (hspatial : SatisfiesSpatialGeneralizedFrenet X T N₁ N₂ κ₁ κ₂ ω s)
    (hn : N₁ s 0 ^ 2 + N₂ s 0 ^ 2 ≠ 0) :
    ω s =
      (deriv (fun q ↦ N₁ q 0) s * N₂ s 0 + κ₁ s * deriv (fun q ↦ X q 0) s * N₂ s 0 -
        deriv (fun q ↦ N₂ q 0) s * N₁ s 0 + κ₂ s * deriv (fun q ↦ X q 0) s * N₁ s 0) /
      (‖deriv X s‖ * (N₁ s 0 ^ 2 + N₂ s 0 ^ 2)) := by
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hspatial.2.1
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hspatial.2.2
  simp only [deriv_vec3_apply hN₁ 0, deriv_vec3_apply hN₂ 0, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, hf.apply_zero_T hX] at h1 h2
  have hL := hf.norm_deriv_ne_zero
  field_simp [hL, hn] at h1 h2 ⊢
  linear_combination -(N₂ s 0) * h1 + (N₁ s 0) * h2

end VelocityDecompositionAndStationaryOmega

end Papers.arxiv_2305_08613

end
