module

/- Source paper attribution (adapted work):
Creators: Gil Marques, Marco Martins Afonso, Sílvio Gama.
Title: Tracking Point Vortices and Circulations via Advected Passive Particles: an Estimation
Approach.
Source: arXiv:2305.02737 (v1), https://arxiv.org/abs/2305.02737v1 (arXiv math.OC, 2023-05-04).
Copyright: Copyright © 2023 Gil Marques, Marco Martins Afonso, Sílvio Gama.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
Section 5).
Modifications: Adapted in this AI-generated Lean 4 formalization; modifications were made, and
no endorsement by the authors is implied. -/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Papers.arxiv_2305_02737.Defs

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Circulation Estimation, Jacobian Underdetermination, and Algorithm 1

Formalization of Section 4.1 (, lines 121–160 of
`root.tex`) of Marques, Martins Afonso, and Gama
(`arXiv:2305.02737v1`), covering:

1. **Unknown counting and Jacobian underdetermination**: real vector-space dimensions `3 * N_v` of
   the vortex parameter space `(Fin N_v → ℝ) × (Fin N_v → ℂ)` and `2 * N_p` of the particle
   velocity space `Fin N_p → ℂ`, the `N_p ≥ 3 * N_v / 2` non-underdetermination threshold, kernel
   dimension lower bounds and non-injectivity whenever `2 * N_p < 3 * N_v`, Fréchet
   differentiability of `Papers.arxiv_2305_02737.instantaneousVelocityMap` away from
   particle–vortex collisions, nontrivial kernel of its Jacobian whenever `2 * N_p < 3 * N_v`, and
   a concrete non-vacuity witness on `TauCeti.PDE.twoVortexPair`.
2. **Two-stage circulation linearity and single-vortex injectivity**: linearity of the
   instantaneous particle-velocity map in the circulation vector `Γ`
   (`Papers.arxiv_2305_02737.instantaneousVelocityLinearInGamma`) and a concrete non-degenerate
   injectivity witness (`N_v = 1`, `N_p = 1`) illustrating unique circulation recovery once vortex
   positions are fixed.
3. **Algorithm 1 perturbation and robust aggregation**: uniform error bounds
   for multiplicative circulation perturbation `g * (1 + δ)` (`|δ| ≤ ε`) and uniform error
   preservation under empirical sample mean (`ProbabilityTheory.sampleMean`) and central sample
   median (`ProbabilityTheory.centralSampleMedian`) aggregation.

## Main declarations

* **Dimension counting and linear underdetermination**:
  `Papers.arxiv_2305_02737.finrank_vortexParamSpace`,
  `Papers.arxiv_2305_02737.finrank_particleVelSpace`,
  `Papers.arxiv_2305_02737.three_halves_particle_bound_iff`,
  `Papers.arxiv_2305_02737.finrank_ker_ge_of_underdetermined`,
  `Papers.arxiv_2305_02737.ker_ne_bot_of_underdetermined`,
  `Papers.arxiv_2305_02737.not_injective_of_underdetermined`.
* **Instantaneous velocity map, linearity in `Γ`, and Fréchet differentiability**:
  `Papers.arxiv_2305_02737.instantaneousVelocityMap`,
  `Papers.arxiv_2305_02737.instantaneousVelocityMap_def`,
  `Papers.arxiv_2305_02737.instantaneousVelocityMap_apply`,
  `Papers.arxiv_2305_02737.instantaneousVelocityLinearInGamma`,
  `Papers.arxiv_2305_02737.instantaneousVelocityLinearInGamma_apply`,
  `Papers.arxiv_2305_02737.instantaneousVelocityLinearInGamma_eq_map`,
  `Papers.arxiv_2305_02737.exists_injective_instantaneousVelocityLinearInGamma_singleVortex`,
  `Papers.arxiv_2305_02737.differentiableAt_instantaneousVelocityMap`,
  `Papers.arxiv_2305_02737.finrank_ker_fderiv_instantaneousVelocityMap_ge`,
  `Papers.arxiv_2305_02737.ker_fderiv_instantaneousVelocityMap_ne_bot`,
  `Papers.arxiv_2305_02737.not_injective_fderiv_instantaneousVelocityMap`,
  `Papers.arxiv_2305_02737.finrank_ker_fderiv_instantaneousVelocityMap_twoVortexPair`.
* **Algorithm 1 perturbation and robust aggregation**:
  `Papers.arxiv_2305_02737.abs_mul_one_add_sub_le`,
  `Papers.arxiv_2305_02737.mul_one_add_mem_Icc_of_nonneg`,
  `Papers.arxiv_2305_02737.abs_sampleMean_sub_le`,
  `Papers.arxiv_2305_02737.abs_centralSampleMedian_sub_le`.

## Source correspondence

* Source file: `root.tex` (`arXiv:2305.02737v1`).
* Section 4.1 (, lines 121–160):
  - Lines 127–130 (two-stage circulation-trajectory decoupling and linearity in `Γ`):
    `Papers.arxiv_2305_02737.instantaneousVelocityLinearInGamma`,
    `Papers.arxiv_2305_02737.instantaneousVelocityLinearInGamma_apply`,
    `Papers.arxiv_2305_02737.instantaneousVelocityLinearInGamma_eq_map`,
    `Papers.arxiv_2305_02737.exists_injective_instantaneousVelocityLinearInGamma_singleVortex`.
  - Lines 132–136 (`3 N_v` unknowns, `2 N_p` equations, and `N_p ≥ 3 N_v / 2`):
    `Papers.arxiv_2305_02737.finrank_vortexParamSpace`,
    `Papers.arxiv_2305_02737.finrank_particleVelSpace`,
    `Papers.arxiv_2305_02737.three_halves_particle_bound_iff`,
    `Papers.arxiv_2305_02737.finrank_ker_ge_of_underdetermined`,
    `Papers.arxiv_2305_02737.ker_ne_bot_of_underdetermined`,
    `Papers.arxiv_2305_02737.not_injective_of_underdetermined`,
    `Papers.arxiv_2305_02737.instantaneousVelocityMap`,
    `Papers.arxiv_2305_02737.differentiableAt_instantaneousVelocityMap`,
    `Papers.arxiv_2305_02737.finrank_ker_fderiv_instantaneousVelocityMap_ge`,
    `Papers.arxiv_2305_02737.ker_fderiv_instantaneousVelocityMap_ne_bot`,
    `Papers.arxiv_2305_02737.not_injective_fderiv_instantaneousVelocityMap`,
    `Papers.arxiv_2305_02737.finrank_ker_fderiv_instantaneousVelocityMap_twoVortexPair`.
  - Lines 139–160 (, multiplicative circulation perturbation and mean/median
    aggregation):
    `Papers.arxiv_2305_02737.abs_mul_one_add_sub_le`,
    `Papers.arxiv_2305_02737.mul_one_add_mem_Icc_of_nonneg`,
    `Papers.arxiv_2305_02737.abs_sampleMean_sub_le`,
    `Papers.arxiv_2305_02737.abs_centralSampleMedian_sub_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02737

open TauCeti.PDE
open Set

/-! ### 1. Dimension counting and linear underdetermination -/

/-- Real dimension of the `N_v`-vortex parameter space `(Fin N_v → ℝ) × (Fin N_v → ℂ)`
(`N_v` real circulations and `N_v` complex vortex positions) equals `3 * N_v`. -/
theorem finrank_vortexParamSpace (N_v : ℕ) :
    Module.finrank ℝ ((Fin N_v → ℝ) × (Fin N_v → ℂ)) = 3 * N_v := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype ℝ,
    Complex.finrank_real_complex]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Real dimension of the `N_p`-particle complex velocity space `Fin N_p → ℂ` equals `2 * N_p`. -/
theorem finrank_particleVelSpace (N_p : ℕ) :
    Module.finrank ℝ (Fin N_p → ℂ) = 2 * N_p := by
  rw [Module.finrank_pi_fintype ℝ, Complex.finrank_real_complex]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- The real particle-count threshold `(3 : ℝ) * N_v / 2 ≤ N_p` is equivalent to `3 * N_v ≤ 2 * N_p`
over `ℕ`. -/
theorem three_halves_particle_bound_iff (N_v N_p : ℕ) :
    (3 : ℝ) * (N_v : ℝ) / 2 ≤ (N_p : ℝ) ↔ 3 * N_v ≤ 2 * N_p := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (N_p : ℝ) 2]
  norm_cast

/-- Any `ℝ`-linear map from `(Fin N_v → ℝ) × (Fin N_v → ℂ)` to `Fin N_p → ℂ` when
`2 * N_p < 3 * N_v` has kernel dimension at least `3 * N_v - 2 * N_p`. -/
theorem finrank_ker_ge_of_underdetermined {N_v N_p : ℕ} (h : 2 * N_p < 3 * N_v)
    (L : ((Fin N_v → ℝ) × (Fin N_v → ℂ)) →ₗ[ℝ] (Fin N_p → ℂ)) :
    3 * N_v - 2 * N_p ≤ Module.finrank ℝ (LinearMap.ker L) := by
  have hrk := L.finrank_range_add_finrank_ker
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin N_p → ℂ) :=
    (LinearMap.range L).finrank_le
  rw [finrank_vortexParamSpace] at hrk
  rw [finrank_particleVelSpace] at hle
  omega

/-- Any `ℝ`-linear map from `(Fin N_v → ℝ) × (Fin N_v → ℂ)` to `Fin N_p → ℂ` with
`2 * N_p < 3 * N_v` has a nontrivial kernel. -/
theorem ker_ne_bot_of_underdetermined {N_v N_p : ℕ} (h : 2 * N_p < 3 * N_v)
    (L : ((Fin N_v → ℝ) × (Fin N_v → ℂ)) →ₗ[ℝ] (Fin N_p → ℂ)) :
    LinearMap.ker L ≠ ⊥ := by
  have hker := finrank_ker_ge_of_underdetermined h L
  intro hbot
  rw [hbot, finrank_bot] at hker
  omega

/-- Any `ℝ`-linear map from `(Fin N_v → ℝ) × (Fin N_v → ℂ)` to `Fin N_p → ℂ` with
`2 * N_p < 3 * N_v` fails to be injective. -/
theorem not_injective_of_underdetermined {N_v N_p : ℕ} (h : 2 * N_p < 3 * N_v)
    (L : ((Fin N_v → ℝ) × (Fin N_v → ℂ)) →ₗ[ℝ] (Fin N_p → ℂ)) :
    ¬ Function.Injective L := by
  rw [← LinearMap.ker_eq_bot]
  exact ker_ne_bot_of_underdetermined h L

/-! ### 2. Instantaneous velocity map, linearity in `Γ`, and Jacobian kernel -/

/-- Instantaneous particle-velocity evaluation map
`(Γ, z_v) ↦ (p ↦ passiveParticleVelocity Γ z_v (z_p p))` at fixed passive particle positions
`z_p : Fin N_p → ℂ`. -/
def instantaneousVelocityMap {N_v N_p : ℕ} (z_p : Fin N_p → ℂ)
    (q : (Fin N_v → ℝ) × (Fin N_v → ℂ)) : Fin N_p → ℂ :=
  fun p ↦ passiveParticleVelocity q.1 q.2 (z_p p)

/-- Definitional unfolding of `instantaneousVelocityMap`. -/
theorem instantaneousVelocityMap_def {N_v N_p : ℕ} (z_p : Fin N_p → ℂ)
    (q : (Fin N_v → ℝ) × (Fin N_v → ℂ)) :
    instantaneousVelocityMap z_p q = fun p ↦ passiveParticleVelocity q.1 q.2 (z_p p) := by
  ext p
  rw [instantaneousVelocityMap]

/-- Pointwise evaluation of `instantaneousVelocityMap`. -/
@[simp, grind =]
theorem instantaneousVelocityMap_apply {N_v N_p : ℕ} (z_p : Fin N_p → ℂ)
    (q : (Fin N_v → ℝ) × (Fin N_v → ℂ)) (p : Fin N_p) :
    instantaneousVelocityMap z_p q p = passiveParticleVelocity q.1 q.2 (z_p p) := by
  rw [instantaneousVelocityMap]

/-- For fixed passive particle positions `z_p` and vortex positions `z_v`, the instantaneous
velocity map is `ℝ`-linear in the circulation vector `Γ : Fin N_v → ℝ`. -/
def instantaneousVelocityLinearInGamma {N_v N_p : ℕ}
    (z_p : Fin N_p → ℂ) (z_v : Fin N_v → ℂ) : (Fin N_v → ℝ) →ₗ[ℝ] (Fin N_p → ℂ) where
  toFun Γ := instantaneousVelocityMap z_p (Γ, z_v)
  map_add' Γ₁ Γ₂ := by
    ext p
    simp only [instantaneousVelocityMap_apply, passiveParticleVelocity_apply, Pi.add_apply,
      add_smul, Finset.sum_add_distrib]
  map_smul' c Γ := by
    ext p
    simp only [instantaneousVelocityMap_apply, passiveParticleVelocity_apply, Pi.smul_apply,
      RingHom.id_apply, smul_assoc, Finset.smul_sum]

/-- Pointwise evaluation of `instantaneousVelocityLinearInGamma`. -/
@[simp, grind =]
theorem instantaneousVelocityLinearInGamma_apply {N_v N_p : ℕ}
    (z_p : Fin N_p → ℂ) (z_v : Fin N_v → ℂ) (Γ : Fin N_v → ℝ) (p : Fin N_p) :
    instantaneousVelocityLinearInGamma z_p z_v Γ p = passiveParticleVelocity Γ z_v (z_p p) := by
  rw [instantaneousVelocityLinearInGamma, LinearMap.coe_mk, AddHom.coe_mk,
    instantaneousVelocityMap_apply]

/-- `instantaneousVelocityLinearInGamma z_p z_v Γ` coincides with
`instantaneousVelocityMap z_p (Γ, z_v)`. -/
theorem instantaneousVelocityLinearInGamma_eq_map {N_v N_p : ℕ}
    (z_p : Fin N_p → ℂ) (z_v : Fin N_v → ℂ) (Γ : Fin N_v → ℝ) :
    instantaneousVelocityLinearInGamma z_p z_v Γ = instantaneousVelocityMap z_p (Γ, z_v) := by
  ext p
  rw [instantaneousVelocityLinearInGamma_apply, instantaneousVelocityMap_apply]

/-- Concrete non-degenerate positive witness for the two-stage circulation-trajectory decoupling:
for `N_v = 1` vortex at `z_v 0 = 0` and `N_p = 1` passive particle at `z_p 0 = 1`,
`z_p 0 ≠ z_v 0` and the circulation-to-velocity linear map
`instantaneousVelocityLinearInGamma z_p z_v` is injective, so the circulation `Γ` is uniquely
determined from a single velocity measurement once `z_v` is known. -/
theorem exists_injective_instantaneousVelocityLinearInGamma_singleVortex :
    ∃ (z_p : Fin 1 → ℂ) (z_v : Fin 1 → ℂ),
      (∀ p : Fin 1, ∀ v : Fin 1, z_p p ≠ z_v v) ∧
      Function.Injective (instantaneousVelocityLinearInGamma z_p z_v) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ one_ne_zero, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro Γ hΓ
  rw [LinearMap.mem_ker] at hΓ
  have h0 : Γ 0 • planarBiotSavartKernel (1 : ℂ) = 0 := by
    have hval := congr_fun hΓ 0
    simpa only [instantaneousVelocityLinearInGamma_apply, passiveParticleVelocity_apply,
      Fin.sum_univ_one, sub_zero, Pi.zero_apply] using hval
  rcases smul_eq_zero.mp h0 with hΓ0 | hK0
  · ext v
    fin_cases v
    exact hΓ0
  · exact absurd (planarBiotSavartKernel_eq_zero_iff.mp hK0) one_ne_zero

/-- Away from particle–vortex collisions (`∀ p v, z_p p ≠ z_v v`), the instantaneous velocity map
`instantaneousVelocityMap z_p` is Fréchet differentiable over `ℝ` at `(Γ, z_v)`. -/
theorem differentiableAt_instantaneousVelocityMap {N_v N_p : ℕ}
    (z_p : Fin N_p → ℂ) (Γ : Fin N_v → ℝ) (z_v : Fin N_v → ℂ)
    (hne : ∀ p : Fin N_p, ∀ v : Fin N_v, z_p p ≠ z_v v) :
    DifferentiableAt ℝ (instantaneousVelocityMap z_p) (Γ, z_v) := by
  rw [show instantaneousVelocityMap z_p = fun q p ↦
      ∑ v : Fin N_v, q.1 v • planarBiotSavartKernel (z_p p - q.2 v) by
    funext q p
    rw [instantaneousVelocityMap_apply, passiveParticleVelocity_apply]]
  refine differentiableAt_pi.mpr fun p ↦ DifferentiableAt.fun_sum fun v _ ↦ ?_
  have hΓ : DifferentiableAt ℝ (fun q : (Fin N_v → ℝ) × (Fin N_v → ℂ) ↦ q.1 v) (Γ, z_v) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N_v ↦ ℝ) v).comp
      (ContinuousLinearMap.fst ℝ (Fin N_v → ℝ) (Fin N_v → ℂ))).differentiableAt
  have hz : DifferentiableAt ℝ
      (fun q : (Fin N_v → ℝ) × (Fin N_v → ℂ) ↦ z_p p - q.2 v) (Γ, z_v) :=
    (differentiableAt_const (z_p p)).sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N_v ↦ ℂ) v).comp
        (ContinuousLinearMap.snd ℝ (Fin N_v → ℝ) (Fin N_v → ℂ))).differentiableAt
  have hK : DifferentiableAt ℝ planarBiotSavartKernel (z_p p - z_v v) :=
    (contDiffAt_planarBiotSavartKernel (n := 1) (sub_ne_zero.mpr (hne p v))).differentiableAt
      one_ne_zero
  exact hΓ.fun_smul (hK.fun_comp' (Γ, z_v) hz)

private def biotSavartKernelCLM (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (2 * Real.pi * ‖z‖ ^ 2)⁻¹ • ContinuousLinearMap.mul ℝ ℂ Complex.I -
    ((Real.pi * ‖z‖ ^ 4)⁻¹ • innerSL ℝ z).smulRight (Complex.I * z)

private lemma hasFDerivAt_instantaneousVelocityMap {N_v N_p : ℕ}
    (z_p : Fin N_p → ℂ) (Γ : Fin N_v → ℝ) (z_v : Fin N_v → ℂ)
    (hne : ∀ p : Fin N_p, ∀ v : Fin N_v, z_p p ≠ z_v v) :
    HasFDerivAt (instantaneousVelocityMap z_p)
      (ContinuousLinearMap.pi fun p ↦
        ∑ v : Fin N_v,
          ((Γ v • ((biotSavartKernelCLM (z_p p - z_v v)).comp
              (-((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N_v ↦ ℂ) v).comp
                (ContinuousLinearMap.snd ℝ (Fin N_v → ℝ) (Fin N_v → ℂ)))))) +
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N_v ↦ ℝ) v).comp
                (ContinuousLinearMap.fst ℝ (Fin N_v → ℝ) (Fin N_v → ℂ))).smulRight
              (planarBiotSavartKernel (z_p p - z_v v)))))
      (Γ, z_v) := by
  rw [show instantaneousVelocityMap z_p = fun q p ↦
      ∑ v : Fin N_v, q.1 v • planarBiotSavartKernel (z_p p - q.2 v) by
    funext q p
    rw [instantaneousVelocityMap_apply, passiveParticleVelocity_apply]]
  refine hasFDerivAt_pi.mpr fun p ↦ HasFDerivAt.fun_sum fun v _ ↦ ?_
  have hΓ := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin N_v ↦ ℝ) v Γ).comp (Γ, z_v)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin N_v → ℝ) (F := Fin N_v → ℂ))
  have hz := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin N_v ↦ ℂ) v z_v).comp (Γ, z_v)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin N_v → ℝ) (F := Fin N_v → ℂ))).const_sub (z_p p)
  have hK : HasFDerivAt planarBiotSavartKernel (biotSavartKernelCLM (z_p p - z_v v))
      (z_p p - z_v v) :=
    hasFDerivAt_planarBiotSavartKernel (sub_ne_zero.mpr (hne p v))
  have hres := hΓ.smul (hK.comp (Γ, z_v) hz)
  exact hres

/-- When `2 * N_p < 3 * N_v` and no particle coincides with a vortex, the Jacobian `fderiv` of
`instantaneousVelocityMap z_p` at `(Γ, z_v)` has kernel dimension at least `3 * N_v - 2 * N_p`. -/
theorem finrank_ker_fderiv_instantaneousVelocityMap_ge {N_v N_p : ℕ}
    (h : 2 * N_p < 3 * N_v) (z_p : Fin N_p → ℂ) (Γ : Fin N_v → ℝ) (z_v : Fin N_v → ℂ)
    (hne : ∀ p : Fin N_p, ∀ v : Fin N_v, z_p p ≠ z_v v) :
    3 * N_v - 2 * N_p ≤
      Module.finrank ℝ
        (LinearMap.ker
          (fderiv ℝ (instantaneousVelocityMap z_p) (Γ, z_v) :
            ((Fin N_v → ℝ) × (Fin N_v → ℂ)) →ₗ[ℝ] (Fin N_p → ℂ))) := by
  rw [(hasFDerivAt_instantaneousVelocityMap z_p Γ z_v hne).fderiv]
  exact finrank_ker_ge_of_underdetermined h _

/-- When `2 * N_p < 3 * N_v` and no particle coincides with a vortex, the Jacobian `fderiv` of
`instantaneousVelocityMap z_p` at `(Γ, z_v)` has nontrivial kernel. -/
theorem ker_fderiv_instantaneousVelocityMap_ne_bot {N_v N_p : ℕ}
    (h : 2 * N_p < 3 * N_v) (z_p : Fin N_p → ℂ) (Γ : Fin N_v → ℝ) (z_v : Fin N_v → ℂ)
    (hne : ∀ p : Fin N_p, ∀ v : Fin N_v, z_p p ≠ z_v v) :
    LinearMap.ker
        (fderiv ℝ (instantaneousVelocityMap z_p) (Γ, z_v) :
          ((Fin N_v → ℝ) × (Fin N_v → ℂ)) →ₗ[ℝ] (Fin N_p → ℂ)) ≠ ⊥ := by
  rw [(hasFDerivAt_instantaneousVelocityMap z_p Γ z_v hne).fderiv]
  exact ker_ne_bot_of_underdetermined h _

/-- When `2 * N_p < 3 * N_v` and no particle coincides with a vortex, the Jacobian `fderiv` of
`instantaneousVelocityMap z_p` at `(Γ, z_v)` is not injective. -/
theorem not_injective_fderiv_instantaneousVelocityMap {N_v N_p : ℕ}
    (h : 2 * N_p < 3 * N_v) (z_p : Fin N_p → ℂ) (Γ : Fin N_v → ℝ) (z_v : Fin N_v → ℂ)
    (hne : ∀ p : Fin N_p, ∀ v : Fin N_v, z_p p ≠ z_v v) :
    ¬ Function.Injective (fderiv ℝ (instantaneousVelocityMap z_p) (Γ, z_v)) := by
  rw [(hasFDerivAt_instantaneousVelocityMap z_p Γ z_v hne).fderiv]
  exact not_injective_of_underdetermined h _

/-- Concrete non-vacuity on `twoVortexPair`: for `N_v = 2` co-rotating antipodal vortices of
radius `R > 0` and `N_p = 1` passive particle at the origin, `instantaneousVelocityMap` is
differentiable and its Jacobian has kernel dimension at least `4 = 3 * 2 - 2 * 1`. -/
theorem finrank_ker_fderiv_instantaneousVelocityMap_twoVortexPair (γ : ℝ) {R : ℝ} (hR : 0 < R)
    (t : ℝ) :
    DifferentiableAt ℝ (instantaneousVelocityMap (fun _ : Fin 1 ↦ (0 : ℂ)))
        (fun _ : Fin 2 ↦ γ, twoVortexPair γ R t) ∧
      4 ≤ Module.finrank ℝ
        (LinearMap.ker
          (fderiv ℝ (instantaneousVelocityMap (fun _ : Fin 1 ↦ (0 : ℂ)))
              (fun _ : Fin 2 ↦ γ, twoVortexPair γ R t) :
            ((Fin 2 → ℝ) × (Fin 2 → ℂ)) →ₗ[ℝ] (Fin 1 → ℂ))) := by
  have hne : ∀ (p : Fin 1) (v : Fin 2), (0 : ℂ) ≠ twoVortexPair γ R t v := fun _ v ↦ by
    have hne0 : circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t) ≠ 0 := by
      simpa using circleMap_ne_center (c := 0) hR.ne' (θ := γ / (4 * Real.pi * R ^ 2) * t)
    fin_cases v
    · simpa [twoVortexPair_apply_zero] using hne0.symm
    · simpa [twoVortexPair_apply_one] using (neg_ne_zero.mpr hne0).symm
  exact ⟨differentiableAt_instantaneousVelocityMap _ _ _ hne,
    finrank_ker_fderiv_instantaneousVelocityMap_ge (by decide : 2 * 1 < 3 * 2) _ _ _ hne⟩

/-! ### 3. Algorithm 1 perturbation and mean/median error preservation -/

/-- Multiplicative perturbation bound: if `|δ| ≤ ε`, then `|g * (1 + δ) - g| ≤ ε * |g|`. -/
theorem abs_mul_one_add_sub_le (g : ℝ) {δ ε : ℝ} (hδ : |δ| ≤ ε) :
    |g * (1 + δ) - g| ≤ ε * |g| := by
  rw [show g * (1 + δ) - g = δ * g by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hδ (abs_nonneg g)

/-- Interval containment for multiplicative updates of nonnegative scalars: if `0 ≤ g` and
`|δ| ≤ ε`, then `g * (1 + δ)` lies in `[g * (1 - ε), g * (1 + ε)]`. -/
theorem mul_one_add_mem_Icc_of_nonneg {g δ ε : ℝ} (hg : 0 ≤ g) (hδ : |δ| ≤ ε) :
    g * (1 - ε) ≤ g * (1 + δ) ∧ g * (1 + δ) ≤ g * (1 + ε) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hδ
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hg,
    mul_le_mul_of_nonneg_left (by linarith) hg⟩

/-- Uniform error preservation under empirical sample mean aggregation: if every estimate `est k`
over a nonempty finite index type satisfies `|est k - c| ≤ η`, then
`|ProbabilityTheory.sampleMean est - c| ≤ η`. -/
theorem abs_sampleMean_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {est : ι → ℝ} {c η : ℝ} (h : ∀ k : ι, |est k - c| ≤ η) :
    |ProbabilityTheory.sampleMean est - c| ≤ η := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlo : ∀ k : ι, c - η ≤ est k := fun k ↦ by linarith [(abs_le.mp (h k)).1]
    linarith [ProbabilityTheory.le_sampleMean_of_forall_le hlo]
  · have hhi : ∀ k : ι, est k ≤ c + η := fun k ↦ by linarith [(abs_le.mp (h k)).2]
    linarith [ProbabilityTheory.sampleMean_le_of_forall_le hhi]

/-- Uniform error preservation under central sample median aggregation: if every estimate `est k`
(`k : Fin M`, `[NeZero M]`) satisfies `|est k - c| ≤ η`, then
`|ProbabilityTheory.centralSampleMedian est - c| ≤ η`. -/
theorem abs_centralSampleMedian_sub_le {M : ℕ} [NeZero M]
    {est : Fin M → ℝ} {c η : ℝ} (h : ∀ k : Fin M, |est k - c| ≤ η) :
    |ProbabilityTheory.centralSampleMedian est - c| ≤ η := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlo : ∀ k : Fin M, c - η ≤ est k := fun k ↦ by linarith [(abs_le.mp (h k)).1]
    linarith [ProbabilityTheory.le_centralSampleMedian_of_forall_le hlo]
  · have hhi : ∀ k : Fin M, est k ≤ c + η := fun k ↦ by linarith [(abs_le.mp (h k)).2]
    linarith [ProbabilityTheory.centralSampleMedian_le_of_forall_le hhi]

end Papers.arxiv_2305_02737

end
