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

public import Papers.arxiv_2305_02737.Defs
public import Papers.arxiv_2305_02737.PointVortices

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Vortex-Tracking Least-Squares Estimation Problem and ODE Well-Posedness

Formalization of Section 3 (, lines 94–118 of
`root.tex`) of Marques, Martins Afonso, and Gama
(`arXiv:2305.02737v1`), together with Lipschitz uniqueness and local Picard–Lindelöf existence
for the Kirchhoff vortex and passive-particle ODEs explaining why the initial vortex positions and
circulations form the free decision variables.

## Main declarations

* **Sampling time grid**: `Papers.arxiv_2305_02737.sampleTime_zero`,
  `Papers.arxiv_2305_02737.sampleTime_succ`,
  `Papers.arxiv_2305_02737.strictMono_sampleTime`,
  `Papers.arxiv_2305_02737.sampleTime_mem_Icc`.
* **Least-squares objective and optimization problem**:
  `Papers.arxiv_2305_02737.trackingObjective_nonneg`,
  `Papers.arxiv_2305_02737.trackingObjective_eq_zero_iff`,
  `Papers.arxiv_2305_02737.trackingObjective_comp_equiv_particle`,
  `Papers.arxiv_2305_02737.trackingObjective_eq_of_eqOn`,
  `Papers.arxiv_2305_02737.isProblemFeasible_iff_conj`,
  `Papers.arxiv_2305_02737.IsProblemFeasible.kirchhoff`,
  `Papers.arxiv_2305_02737.IsProblemFeasible.passive`,
  `Papers.arxiv_2305_02737.IsProblemFeasible.init`,
  `Papers.arxiv_2305_02737.IsProblemFeasible.mono`,
  `Papers.arxiv_2305_02737.isProblemFeasible_comp_perm`,
  `Papers.arxiv_2305_02737.IsProblemMinimizer.feasible`,
  `Papers.arxiv_2305_02737.IsProblemMinimizer.le_of_feasible`,
  `Papers.arxiv_2305_02737.isProblemMinimizer_of_exact_trajectory`,
  `Papers.arxiv_2305_02737.isProblemMinimizer_comp_perm`.
* **Biot–Savart Lipschitz bound, ODE uniqueness, and local Picard–Lindelöf existence**:
  `Papers.arxiv_2305_02737.planarBiotSavartKernel_eq_smul_I_div_star`,
  `Papers.arxiv_2305_02737.norm_planarBiotSavartKernel_sub_eq`,
  `Papers.arxiv_2305_02737.norm_planarBiotSavartKernel_sub_le`,
  `Papers.arxiv_2305_02737.lipschitzOnWith_passiveParticleVelocity`,
  `Papers.arxiv_2305_02737.lipschitzOnWith_kirchhoffVelocity`,
  `Papers.arxiv_2305_02737.IsKirchhoffVortexTrajectoryOn.continuousOn`,
  `Papers.arxiv_2305_02737.IsPassiveParticleTrajectoryOn.continuousOn`,
  `Papers.arxiv_2305_02737.IsPassiveParticleTrajectoryOn.congr_vortex`,
  `Papers.arxiv_2305_02737.IsPassiveParticleTrajectoryOn.eqOn_of_eq`,
  `Papers.arxiv_2305_02737.IsKirchhoffVortexTrajectoryOn.eqOn_of_eq`,
  `Papers.arxiv_2305_02737.IsProblemFeasible.eqOn_of_init_eq`,
  `Papers.arxiv_2305_02737.IsProblemFeasible.trackingObjective_eq_of_init_eq`,
  `Papers.arxiv_2305_02737.exists_isKirchhoffVortexTrajectoryOn_of_pairwise_ne`.
* **Analytical minimizer witness**:
  `Papers.arxiv_2305_02737.isPassiveParticleTrajectoryOn_zero_twoVortexPair`,
  `Papers.arxiv_2305_02737.isProblemMinimizer_twoVortexPair`,
  `Papers.arxiv_2305_02737.exists_nontrivial_isProblemMinimizer_twoVortexPair`.

## Source correspondence

* Source file: `root.tex` (`arXiv:2305.02737v1`).
* Section 3 (, lines 94–118):
  - Line 97 (equally spaced time grid $t_k = t_0 + h k$):
    `Papers.arxiv_2305_02737.sampleTime` and its monotonicity/interval-membership API.
  - Eq. (5) (, lines 101–115):
    `Papers.arxiv_2305_02737.trackingObjective`,
    `Papers.arxiv_2305_02737.IsProblemFeasible`,
    `Papers.arxiv_2305_02737.isProblemFeasible_iff_conj`,
    `Papers.arxiv_2305_02737.IsProblemMinimizer`,
    `Papers.arxiv_2305_02737.isProblemMinimizer_of_exact_trajectory`,
    `Papers.arxiv_2305_02737.isProblemFeasible_comp_perm`,
    `Papers.arxiv_2305_02737.isProblemMinimizer_comp_perm`.
  - Lines 108–110 (uniqueness and local existence of trajectories determined by `(z_v(t_0), Γ)`):
    `Papers.arxiv_2305_02737.norm_planarBiotSavartKernel_sub_le`,
    `Papers.arxiv_2305_02737.IsPassiveParticleTrajectoryOn.eqOn_of_eq`,
    `Papers.arxiv_2305_02737.IsKirchhoffVortexTrajectoryOn.eqOn_of_eq`,
    `Papers.arxiv_2305_02737.IsProblemFeasible.eqOn_of_init_eq`,
    `Papers.arxiv_2305_02737.IsProblemFeasible.trackingObjective_eq_of_init_eq`,
    `Papers.arxiv_2305_02737.exists_isKirchhoffVortexTrajectoryOn_of_pairwise_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02737

open TauCeti.PDE
open Set
open scoped NNReal Topology

/-! ### 1. Equally spaced sampling time grid -/

section SampleTime

/-- At index `0`, the sampling time coincides with the initial time `t₀`. -/
theorem sampleTime_zero (t₀ h : ℝ) : sampleTime t₀ h 0 = t₀ := by
  simp

/-- Advancing the sample index by `1` shifts the sampling time by `h`. -/
theorem sampleTime_succ (t₀ h : ℝ) (k : ℕ) :
    sampleTime t₀ h (k + 1) = sampleTime t₀ h k + h := by
  simp only [sampleTime_apply, Nat.cast_succ]
  ring

/-- For a strictly positive time increment `0 < h`, `sampleTime t₀ h` is strictly increasing. -/
theorem strictMono_sampleTime (t₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    StrictMono (sampleTime t₀ h) := by
  intro a b hab
  simp only [sampleTime_apply]
  gcongr

/-- For a non-negative time increment `0 ≤ h`, if `t₀ + h * (N_t - 1) ≤ t_f`, then every sample
instant `sampleTime t₀ h k` with `k < N_t` lies in `Set.Icc t₀ t_f`. -/
theorem sampleTime_mem_Icc {t₀ t_f h : ℝ} {N_t k : ℕ} (hh : 0 ≤ h) (hk : k < N_t)
    (hbound : t₀ + h * ((N_t - 1 : ℕ) : ℝ) ≤ t_f) :
    sampleTime t₀ h k ∈ Set.Icc t₀ t_f := by
  rw [sampleTime_apply, Set.mem_Icc]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hh (Nat.cast_nonneg k)), ?_⟩
  have hk_le : (k : ℝ) ≤ ((N_t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt hk)
  calc t₀ + h * (k : ℝ)
      ≤ t₀ + h * ((N_t - 1 : ℕ) : ℝ) := by gcongr
    _ ≤ t_f := hbound

end SampleTime

/-! ### 2. Least-squares objective, feasibility, and global optimality -/

section OptimizationProblem

/-- The least-squares objective `trackingObjective` is always non-negative. -/
theorem trackingObjective_nonneg (t₀ h : ℝ) (N_t N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    0 ≤ trackingObjective t₀ h N_t N_p z_obs z_tilde := by
  rw [trackingObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The least-squares objective equals zero if and only if the model trajectory matches every
observation at all sampling instants. -/
theorem trackingObjective_eq_zero_iff (t₀ h : ℝ) (N_t N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    trackingObjective t₀ h N_t N_p z_obs z_tilde = 0 ↔
      ∀ k : Fin N_t, ∀ p : Fin N_p, z_tilde (sampleTime t₀ h k) p = z_obs k p := by
  rw [trackingObjective_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ Finset.sum_nonneg fun p _ ↦ sq_nonneg _)]
  refine ⟨fun hk_sum k p ↦ ?_, fun hmatch k _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
  · have hp_sq := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ sq_nonneg _)).mp
      (hk_sum k (Finset.mem_univ k)) p (Finset.mem_univ p)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp_sq))
  · rw [hmatch k p, sub_self, norm_zero, sq_eq_zero_iff]

/-- Reindexing passive particles by an equivalence `e : Fin N_p' ≃ Fin N_p` preserves
`trackingObjective`. -/
theorem trackingObjective_comp_equiv_particle (t₀ h : ℝ) (N_t : ℕ) {N_p N_p' : ℕ}
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) (e : Fin N_p' ≃ Fin N_p) :
    trackingObjective t₀ h N_t N_p' (fun k ↦ z_obs k ∘ e) (fun t ↦ z_tilde t ∘ e) =
      trackingObjective t₀ h N_t N_p z_obs z_tilde := by
  simp only [trackingObjective_def, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Equiv.sum_comp e fun p ↦ ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2

/-- Two model particle trajectories that agree on a set `J` containing all sampling instants
produce identical `trackingObjective` values. -/
theorem trackingObjective_eq_of_eqOn {t₀ h : ℝ} {N_t N_p : ℕ} {J : Set ℝ}
    {z_obs : ℕ → Fin N_p → ℂ} {z_tilde₁ z_tilde₂ : ℝ → Fin N_p → ℂ}
    (hsamp : ∀ k : Fin N_t, sampleTime t₀ h k ∈ J)
    (heq : Set.EqOn z_tilde₁ z_tilde₂ J) :
    trackingObjective t₀ h N_t N_p z_obs z_tilde₁ =
      trackingObjective t₀ h N_t N_p z_obs z_tilde₂ := by
  rw [trackingObjective_def, trackingObjective_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [heq (hsamp k)]

/-- Conjugate-ODE characterization of `IsProblemFeasible`. -/
theorem isProblemFeasible_iff_conj {t₀ t_f : ℝ} {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ} :
    IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v z_tilde ↔
      ((∀ t ∈ Set.Icc t₀ t_f, Pairwise fun j k ↦ z_v t j ≠ z_v t k) ∧
        ∀ t ∈ Set.Icc t₀ t_f, ∀ v : Fin N_v,
          HasDerivWithinAt (fun s ↦ star (z_v s v))
            (conjKirchhoffRHS Γ (z_v t) v) (Set.Icc t₀ t_f) t) ∧
      ((∀ t ∈ Set.Icc t₀ t_f, ∀ p : Fin N_p, ∀ v : Fin N_v, z_tilde t p ≠ z_v t v) ∧
        ∀ t ∈ Set.Icc t₀ t_f, ∀ p : Fin N_p,
          HasDerivWithinAt (fun s ↦ star (z_tilde s p))
            (conjPassiveParticleRHS Γ (z_v t) (z_tilde t p)) (Set.Icc t₀ t_f) t) ∧
      z_tilde t₀ = z_p0 := by
  rw [isProblemFeasible_iff, isKirchhoffVortexTrajectoryOn_iff_conj,
    isPassiveParticleTrajectoryOn_iff_conj]

/-- Extracts the Kirchhoff point-vortex trajectory condition from `IsProblemFeasible`. -/
theorem IsProblemFeasible.kirchhoff {t₀ t_f : ℝ} {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (h : IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v z_tilde) :
    IsKirchhoffVortexTrajectoryOn Γ (Set.Icc t₀ t_f) z_v :=
  (isProblemFeasible_iff.mp h).1

/-- Extracts the advected passive-particle trajectory condition from `IsProblemFeasible`. -/
theorem IsProblemFeasible.passive {t₀ t_f : ℝ} {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (h : IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v z_tilde) :
    IsPassiveParticleTrajectoryOn Γ z_v (Set.Icc t₀ t_f) z_tilde :=
  (isProblemFeasible_iff.mp h).2.1

/-- Extracts the initial particle condition `z_tilde t₀ = z_p0` from `IsProblemFeasible`. -/
theorem IsProblemFeasible.init {t₀ t_f : ℝ} {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (h : IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v z_tilde) :
    z_tilde t₀ = z_p0 :=
  (isProblemFeasible_iff.mp h).2.2

/-- Restriction of a feasible trajectory from `[t₀, t_f₂]` to `[t₀, t_f₁]` when `t_f₁ ≤ t_f₂`. -/
theorem IsProblemFeasible.mono {t₀ t_f₁ t_f₂ : ℝ} {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (h : IsProblemFeasible t₀ t_f₂ N_v N_p z_p0 Γ z_v z_tilde) (ht : t_f₁ ≤ t_f₂) :
    IsProblemFeasible t₀ t_f₁ N_v N_p z_p0 Γ z_v z_tilde :=
  isProblemFeasible_iff.mpr ⟨h.kirchhoff.mono (Set.Icc_subset_Icc_right ht),
    h.passive.mono (Set.Icc_subset_Icc_right ht), h.init⟩

private lemma kirchhoffVelocity_comp_perm {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (Γ : ι → ℝ) (z : ι → ℂ) (v : ι') :
    kirchhoffVelocity (Γ ∘ e) (z ∘ e) v = kirchhoffVelocity Γ z (e v) := by
  simp only [kirchhoffVelocity_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun k ↦ Γ k • planarBiotSavartKernel (z (e v) - z k)

private lemma isKirchhoffVortexTrajectoryOn_comp_perm {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ} (e : Equiv.Perm ι) :
    IsKirchhoffVortexTrajectoryOn (Γ ∘ e) J (fun t ↦ z t ∘ e) ↔
      IsKirchhoffVortexTrajectoryOn Γ J z := by
  rw [isKirchhoffVortexTrajectoryOn_iff, isKirchhoffVortexTrajectoryOn_iff]
  refine and_congr (forall₂_congr fun t _ ↦ ?_) (forall₂_congr fun t _ ↦ ?_)
  · constructor
    · intro h j k hjk
      simpa using h (e.symm.injective.ne hjk)
    · intro h j k hjk
      exact h (e.injective.ne hjk)
  · simp_rw [kirchhoffVelocity_comp_perm]
    exact ⟨fun h v ↦ by simpa using h (e.symm v), fun h v ↦ h (e v)⟩

/-- Invariance of `IsProblemFeasible` under permuting the point-vortex labels. -/
theorem isProblemFeasible_comp_perm {t₀ t_f : ℝ} {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (e : Equiv.Perm (Fin N_v)) :
    IsProblemFeasible t₀ t_f N_v N_p z_p0 (Γ ∘ e) (fun t ↦ z_v t ∘ e) z_tilde ↔
      IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v z_tilde := by
  rw [isProblemFeasible_iff, isProblemFeasible_iff, isKirchhoffVortexTrajectoryOn_comp_perm]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.comp_perm_vortex e⟩
  simpa [Function.comp_def] using h.comp_perm_vortex e.symm

/-- Extracts feasibility from `IsProblemMinimizer`. -/
theorem IsProblemMinimizer.feasible {t₀ t_f h : ℝ} {N_t N_v N_p : ℕ}
    {z_obs : ℕ → Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ}
    (hmin : IsProblemMinimizer t₀ t_f h N_t N_v N_p z_obs Γ z_v z_tilde) :
    IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ z_v z_tilde :=
  (isProblemMinimizer_iff.mp hmin).1

/-- Objective inequality comparing a global minimizer against any feasible candidate. -/
theorem IsProblemMinimizer.le_of_feasible {t₀ t_f h : ℝ} {N_t N_v N_p : ℕ}
    {z_obs : ℕ → Fin N_p → ℂ} {Γ Γ' : Fin N_v → ℝ}
    {z_v z_v' : ℝ → Fin N_v → ℂ} {z_tilde z_tilde' : ℝ → Fin N_p → ℂ}
    (hmin : IsProblemMinimizer t₀ t_f h N_t N_v N_p z_obs Γ z_v z_tilde)
    (hfeas : IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ' z_v' z_tilde') :
    trackingObjective t₀ h N_t N_p z_obs z_tilde ≤
      trackingObjective t₀ h N_t N_p z_obs z_tilde' :=
  (isProblemMinimizer_iff.mp hmin).2 Γ' z_v' z_tilde' hfeas

/-- Any feasible triple whose particle trajectory agrees exactly with noiseless observations on the
sampling grid has zero residual and is therefore a global minimizer. -/
theorem isProblemMinimizer_of_exact_trajectory {t₀ t_f h : ℝ} {N_t N_v N_p : ℕ}
    {z_obs : ℕ → Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ}
    (hfeas : IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ z_v z_tilde)
    (hobs : ∀ k : Fin N_t, ∀ p : Fin N_p, z_tilde (sampleTime t₀ h k) p = z_obs k p) :
    IsProblemMinimizer t₀ t_f h N_t N_v N_p z_obs Γ z_v z_tilde := by
  refine isProblemMinimizer_iff.mpr ⟨hfeas, fun Γ' z_v' z_tilde' _ ↦ ?_⟩
  rw [(trackingObjective_eq_zero_iff t₀ h N_t N_p z_obs z_tilde).mpr hobs]
  exact trackingObjective_nonneg t₀ h N_t N_p z_obs z_tilde'

/-- Invariance of `IsProblemMinimizer` under permuting the point-vortex labels. -/
theorem isProblemMinimizer_comp_perm {t₀ t_f h : ℝ} {N_t N_v N_p : ℕ}
    {z_obs : ℕ → Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ} (e : Equiv.Perm (Fin N_v)) :
    IsProblemMinimizer t₀ t_f h N_t N_v N_p z_obs (Γ ∘ e) (fun t ↦ z_v t ∘ e) z_tilde ↔
      IsProblemMinimizer t₀ t_f h N_t N_v N_p z_obs Γ z_v z_tilde := by
  simp only [isProblemMinimizer_iff, isProblemFeasible_comp_perm]

end OptimizationProblem

/-! ### 3. Biot–Savart Lipschitz bound and ODE uniqueness -/

section ODEUniqueness

/-- Complex-conjugate reciprocal identity
`planarBiotSavartKernel z = (2 * π)⁻¹ • (i / star z)`. -/
theorem planarBiotSavartKernel_eq_smul_I_div_star (z : ℂ) :
    planarBiotSavartKernel z = (2 * Real.pi)⁻¹ • (Complex.I / star z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [planarBiotSavartKernel_def]
    have hnorm2 : (‖z‖ : ℂ) ^ 2 = z * star z := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.star_def, ← Complex.mul_conj]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hstar : star z ≠ 0 := star_ne_zero.mpr hz
    rw [Complex.real_smul]
    push_cast
    rw [hnorm2]
    field_simp

/-- Exact Euclidean difference formula for `planarBiotSavartKernel` away from the origin. -/
theorem norm_planarBiotSavartKernel_sub_eq {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    ‖planarBiotSavartKernel z₁ - planarBiotSavartKernel z₂‖ =
      (2 * Real.pi * (‖z₁‖ * ‖z₂‖))⁻¹ * ‖z₁ - z₂‖ := by
  rw [planarBiotSavartKernel_eq_smul_I_div_star, planarBiotSavartKernel_eq_smul_I_div_star,
    ← smul_sub]
  have hs₁ : star z₁ ≠ 0 := star_ne_zero.mpr hz₁
  have hs₂ : star z₂ ≠ 0 := star_ne_zero.mpr hz₂
  have hdiff : Complex.I / star z₁ - Complex.I / star z₂ =
      Complex.I * star (z₂ - z₁) / (star z₁ * star z₂) := by
    rw [star_sub]
    field_simp
  rw [hdiff, norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.star_def, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj, norm_sub_rev,
    Real.norm_of_nonneg (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.mpr hz₁
  have h2 : ‖z₂‖ ≠ 0 := norm_ne_zero_iff.mpr hz₂
  field_simp

/-- Uniform Lipschitz bound for `planarBiotSavartKernel` outside a disk of radius `δ > 0`:
if `δ ≤ ‖z₁‖` and `δ ≤ ‖z₂‖`, then
`‖K(z₁) - K(z₂)‖ ≤ (2 * π * δ ^ 2)⁻¹ * ‖z₁ - z₂‖`. -/
theorem norm_planarBiotSavartKernel_sub_le {δ : ℝ} (hδ : 0 < δ) {z₁ z₂ : ℂ}
    (hz₁ : δ ≤ ‖z₁‖) (hz₂ : δ ≤ ‖z₂‖) :
    ‖planarBiotSavartKernel z₁ - planarBiotSavartKernel z₂‖ ≤
      (2 * Real.pi * δ ^ 2)⁻¹ * ‖z₁ - z₂‖ := by
  have hz₁' : z₁ ≠ 0 := norm_pos_iff.mp (hδ.trans_le hz₁)
  have hz₂' : z₂ ≠ 0 := norm_pos_iff.mp (hδ.trans_le hz₂)
  rw [norm_planarBiotSavartKernel_sub_eq hz₁' hz₂']
  have hsq : 0 < 2 * Real.pi * δ ^ 2 := by positivity
  have hprod : 2 * Real.pi * δ ^ 2 ≤ 2 * Real.pi * (‖z₁‖ * ‖z₂‖) := by
    rw [sq]
    gcongr
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hsq hprod) (norm_nonneg _)

/-- Lipschitz continuity of `w ↦ passiveParticleVelocity Γ z_v w` on the region at distance at
least `δ > 0` from every vortex `z_v v`. -/
theorem lipschitzOnWith_passiveParticleVelocity {ι : Type*} [Fintype ι]
    (Γ : ι → ℝ) (z_v : ι → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith
      (Real.toNNReal ((∑ v : ι, |Γ v|) * (2 * Real.pi * δ ^ 2)⁻¹))
      (passiveParticleVelocity Γ z_v) {w : ℂ | ∀ v : ι, δ ≤ ‖w - z_v v‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hsub : passiveParticleVelocity Γ z_v w₁ - passiveParticleVelocity Γ z_v w₂ =
      ∑ v : ι, Γ v • (planarBiotSavartKernel (w₁ - z_v v) -
        planarBiotSavartKernel (w₂ - z_v v)) := by
    simp only [passiveParticleVelocity_apply, ← Finset.sum_sub_distrib, smul_sub]
  rw [hsub]
  calc ‖∑ v : ι, Γ v • (planarBiotSavartKernel (w₁ - z_v v) -
          planarBiotSavartKernel (w₂ - z_v v))‖
      ≤ ∑ v : ι, ‖Γ v • (planarBiotSavartKernel (w₁ - z_v v) -
          planarBiotSavartKernel (w₂ - z_v v))‖ := norm_sum_le _ _
    _ = ∑ v : ι, |Γ v| * ‖planarBiotSavartKernel (w₁ - z_v v) -
          planarBiotSavartKernel (w₂ - z_v v)‖ := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ v : ι, |Γ v| * ((2 * Real.pi * δ ^ 2)⁻¹ * ‖(w₁ - z_v v) - (w₂ - z_v v)‖) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (norm_planarBiotSavartKernel_sub_le hδ (hw₁ v) (hw₂ v)) (abs_nonneg _)
    _ = (∑ v : ι, |Γ v|) * (2 * Real.pi * δ ^ 2)⁻¹ * ‖w₁ - w₂‖ := by
        have hrw : ∀ v : ι, (w₁ - z_v v) - (w₂ - z_v v) = w₁ - w₂ := fun _ ↦ by ring
        simp_rw [hrw, ← mul_assoc, ← Finset.sum_mul]

/-- Lipschitz continuity of the Kirchhoff vortex velocity field `z ↦ kirchhoffVelocity Γ z` on the
set of configurations with pairwise vortex separation at least `d > 0`. -/
theorem lipschitzOnWith_kirchhoffVelocity {ι : Type*} [Fintype ι]
    (Γ : ι → ℝ) {d : ℝ} (hd : 0 < d) :
    LipschitzOnWith (Real.toNNReal ((∑ k : ι, |Γ k|) * (Real.pi * d ^ 2)⁻¹))
      (kirchhoffVelocity Γ) {z : ι → ℂ | Pairwise fun j k ↦ d ≤ ‖z j - z k‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))).mpr fun j ↦ ?_
  have hsub : kirchhoffVelocity Γ z₁ j - kirchhoffVelocity Γ z₂ j =
      ∑ k : ι, Γ k • (planarBiotSavartKernel (z₁ j - z₁ k) -
        planarBiotSavartKernel (z₂ j - z₂ k)) := by
    simp only [kirchhoffVelocity_apply, ← Finset.sum_sub_distrib, smul_sub]
  rw [Pi.sub_apply, hsub]
  have hterm : ∀ k : ι, ‖Γ k • (planarBiotSavartKernel (z₁ j - z₁ k) -
        planarBiotSavartKernel (z₂ j - z₂ k))‖ ≤
      |Γ k| * ((Real.pi * d ^ 2)⁻¹ * ‖z₁ - z₂‖) := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne j k with rfl | hjk
    · simp only [sub_self, planarBiotSavartKernel_zero, norm_zero, mul_zero]
      positivity
    · have hk1 := norm_planarBiotSavartKernel_sub_le hd (hz₁ hjk) (hz₂ hjk)
      have hk2 : ‖(z₁ j - z₁ k) - (z₂ j - z₂ k)‖ ≤ 2 * ‖z₁ - z₂‖ := by
        calc ‖(z₁ j - z₁ k) - (z₂ j - z₂ k)‖
            = ‖(z₁ j - z₂ j) - (z₁ k - z₂ k)‖ := by ring_nf
          _ ≤ ‖z₁ j - z₂ j‖ + ‖z₁ k - z₂ k‖ := norm_sub_le _ _
          _ ≤ ‖z₁ - z₂‖ + ‖z₁ - z₂‖ :=
              add_le_add (norm_le_pi_norm (z₁ - z₂) j) (norm_le_pi_norm (z₁ - z₂) k)
          _ = 2 * ‖z₁ - z₂‖ := (two_mul _).symm
      have hmul : (2 * Real.pi * d ^ 2)⁻¹ * ‖(z₁ j - z₁ k) - (z₂ j - z₂ k)‖ ≤
          (Real.pi * d ^ 2)⁻¹ * ‖z₁ - z₂‖ := by
        calc (2 * Real.pi * d ^ 2)⁻¹ * ‖(z₁ j - z₁ k) - (z₂ j - z₂ k)‖
            ≤ (2 * Real.pi * d ^ 2)⁻¹ * (2 * ‖z₁ - z₂‖) := by gcongr
          _ = (Real.pi * d ^ 2)⁻¹ * ‖z₁ - z₂‖ := by
              have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
              have hd' : d ≠ 0 := hd.ne'
              field_simp
      exact mul_le_mul_of_nonneg_left (hk1.trans hmul) (abs_nonneg _)
  calc ‖∑ k : ι, Γ k • (planarBiotSavartKernel (z₁ j - z₁ k) -
          planarBiotSavartKernel (z₂ j - z₂ k))‖
      ≤ ∑ k : ι, ‖Γ k • (planarBiotSavartKernel (z₁ j - z₁ k) -
          planarBiotSavartKernel (z₂ j - z₂ k))‖ := norm_sum_le _ _
    _ ≤ ∑ k : ι, |Γ k| * ((Real.pi * d ^ 2)⁻¹ * ‖z₁ - z₂‖) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : ι, |Γ k|) * (Real.pi * d ^ 2)⁻¹ * ‖z₁ - z₂‖ := by
        rw [← Finset.sum_mul, ← mul_assoc]

/-- Any Kirchhoff point-vortex trajectory on `J` is continuous on `J`. -/
theorem IsKirchhoffVortexTrajectoryOn.continuousOn {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) :
    ContinuousOn z J :=
  continuousOn_pi.mpr fun j _ ht ↦ (hz.hasDerivWithinAt ht j).continuousWithinAt

/-- Any advected passive-particle trajectory on `J` is continuous on `J`. -/
theorem IsPassiveParticleTrajectoryOn.continuousOn {ι κ : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {J : Set ℝ} {z_p : ℝ → κ → ℂ}
    (hz : IsPassiveParticleTrajectoryOn Γ z_v J z_p) :
    ContinuousOn z_p J :=
  continuousOn_pi.mpr fun p _ ht ↦ (hz.hasDerivWithinAt ht p).continuousWithinAt

/-- Replacing the background vortex trajectory by another agreeing with it on `J` preserves
`IsPassiveParticleTrajectoryOn`. -/
theorem IsPassiveParticleTrajectoryOn.congr_vortex {ι κ : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v₁ z_v₂ : ℝ → ι → ℂ} {J : Set ℝ} {z_p : ℝ → κ → ℂ}
    (hz : IsPassiveParticleTrajectoryOn Γ z_v₁ J z_p) (hv : Set.EqOn z_v₁ z_v₂ J) :
    IsPassiveParticleTrajectoryOn Γ z_v₂ J z_p := by
  rw [isPassiveParticleTrajectoryOn_iff] at hz ⊢
  refine ⟨fun t ht p v ↦ ?_, fun t ht p ↦ ?_⟩
  · rw [← hv ht]
    exact hz.1 t ht p v
  · rw [← hv ht]
    exact hz.2 t ht p

private lemma exists_pos_le_of_continuousOn {α : Type*} [Finite α]
    {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) {φ : α → ℝ → ℝ}
    (hcont : ∀ a : α, ContinuousOn (φ a) (Set.Icc t₀ t_f))
    (hpos : ∀ a : α, ∀ t ∈ Set.Icc t₀ t_f, 0 < φ a t) :
    ∃ δ > 0, ∀ a : α, ∀ t ∈ Set.Icc t₀ t_f, δ ≤ φ a t := by
  cases nonempty_fintype α
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨1, one_pos, fun a ↦ (IsEmpty.false a).elim⟩
  · have hneI : (Set.Icc t₀ t_f).Nonempty := ⟨t₀, Set.left_mem_Icc.mpr ht⟩
    have hex : ∀ a : α, ∃ δ > 0, ∀ t ∈ Set.Icc t₀ t_f, δ ≤ φ a t := fun a ↦ by
      obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hneI (hcont a)
      exact ⟨φ a t_min, hpos a t_min ht_min, fun t ht' ↦ hmin ht'⟩
    choose δ_fn hδ_pos hδ_le using hex
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_fn
    refine ⟨δ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hδ_pos a, ?_⟩
    intro a t ht'
    exact (Finset.inf'_le δ_fn (Finset.mem_univ a)).trans (hδ_le a t ht')

/-- **Uniqueness of advected passive-particle trajectories on compact intervals.** If `z_v` is
continuous on `Set.Icc t₀ t_f`, then any two passive-particle trajectories `z_tilde₁, z_tilde₂`
for `(Γ, z_v)` sharing the initial value `z_tilde₁ t₀ = z_tilde₂ t₀` agree identically on
`Set.Icc t₀ t_f`. -/
theorem IsPassiveParticleTrajectoryOn.eqOn_of_eq {ι κ : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {t₀ t_f : ℝ} {z_tilde₁ z_tilde₂ : ℝ → κ → ℂ}
    (hz₁ : IsPassiveParticleTrajectoryOn Γ z_v (Set.Icc t₀ t_f) z_tilde₁)
    (hz₂ : IsPassiveParticleTrajectoryOn Γ z_v (Set.Icc t₀ t_f) z_tilde₂)
    (hz_v : ContinuousOn z_v (Set.Icc t₀ t_f))
    (hinit : z_tilde₁ t₀ = z_tilde₂ t₀) :
    Set.EqOn z_tilde₁ z_tilde₂ (Set.Icc t₀ t_f) := by
  by_cases ht : t₀ ≤ t_f
  · have hcoord : ∀ p : κ, Set.EqOn (fun t ↦ z_tilde₁ t p) (fun t ↦ z_tilde₂ t p)
        (Set.Icc t₀ t_f) := fun p ↦ by
      let φ : ι ⊕ ι → ℝ → ℝ :=
        Sum.elim (fun v t ↦ ‖z_tilde₁ t p - z_v t v‖) (fun v t ↦ ‖z_tilde₂ t p - z_v t v‖)
      have hcont1 : ContinuousOn (fun t ↦ z_tilde₁ t p) (Set.Icc t₀ t_f) :=
        (continuous_apply p).comp_continuousOn hz₁.continuousOn
      have hcont2 : ContinuousOn (fun t ↦ z_tilde₂ t p) (Set.Icc t₀ t_f) :=
        (continuous_apply p).comp_continuousOn hz₂.continuousOn
      have hcontv : ∀ v : ι, ContinuousOn (fun t ↦ z_v t v) (Set.Icc t₀ t_f) := fun v ↦
        (continuous_apply v).comp_continuousOn hz_v
      obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_le_of_continuousOn ht (φ := φ)
        (fun a ↦ match a with
          | Sum.inl v => (hcont1.sub (hcontv v)).norm
          | Sum.inr v => (hcont2.sub (hcontv v)).norm)
        (fun a t ht' ↦ match a with
          | Sum.inl v => norm_pos_iff.mpr (sub_ne_zero.mpr (hz₁.ne_vortex ht' p v))
          | Sum.inr v => norm_pos_iff.mpr (sub_ne_zero.mpr (hz₂.ne_vortex ht' p v)))
      exact ODE_solution_unique_of_mem_Icc_right
        (v := fun t ↦ passiveParticleVelocity Γ (z_v t))
        (s := fun t ↦ {w : ℂ | ∀ v : ι, δ ≤ ‖w - z_v t v‖})
        (fun t _ ↦ lipschitzOnWith_passiveParticleVelocity Γ (z_v t) hδ_pos)
        hcont1
        (fun t ht' ↦ (hz₁.hasDerivWithinAt (Set.Ico_subset_Icc_self ht') p).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsGE ht'.2) (Set.Icc_subset_Icc_left ht'.1)))
        (fun t ht' v ↦ hδ_le (Sum.inl v) t (Set.Ico_subset_Icc_self ht'))
        hcont2
        (fun t ht' ↦ (hz₂.hasDerivWithinAt (Set.Ico_subset_Icc_self ht') p).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsGE ht'.2) (Set.Icc_subset_Icc_left ht'.1)))
        (fun t ht' v ↦ hδ_le (Sum.inr v) t (Set.Ico_subset_Icc_self ht'))
        (congr_fun hinit p)
    intro t ht'
    ext p
    exact hcoord p ht'
  · intro t ht'
    exact absurd (ht'.1.trans ht'.2) ht

/-- **Uniqueness of Kirchhoff point-vortex trajectories on compact intervals.** Any two Kirchhoff
trajectories `z_v₁, z_v₂` with the same circulations `Γ` and initial condition `z_v₁ t₀ = z_v₂ t₀`
coincide everywhere on `Set.Icc t₀ t_f`. -/
theorem IsKirchhoffVortexTrajectoryOn.eqOn_of_eq {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {t₀ t_f : ℝ} {z_v₁ z_v₂ : ℝ → ι → ℂ}
    (hz₁ : IsKirchhoffVortexTrajectoryOn Γ (Set.Icc t₀ t_f) z_v₁)
    (hz₂ : IsKirchhoffVortexTrajectoryOn Γ (Set.Icc t₀ t_f) z_v₂)
    (hinit : z_v₁ t₀ = z_v₂ t₀) :
    Set.EqOn z_v₁ z_v₂ (Set.Icc t₀ t_f) := by
  by_cases ht : t₀ ≤ t_f
  · let P := {p : ι × ι // p.1 ≠ p.2}
    let φ : P ⊕ P → ℝ → ℝ :=
      Sum.elim (fun p t ↦ ‖z_v₁ t p.1.1 - z_v₁ t p.1.2‖)
        (fun p t ↦ ‖z_v₂ t p.1.1 - z_v₂ t p.1.2‖)
    have hzcont1 := IsKirchhoffVortexTrajectoryOn.continuousOn hz₁
    have hzcont2 := IsKirchhoffVortexTrajectoryOn.continuousOn hz₂
    have hcont1 : ∀ j : ι, ContinuousOn (fun t ↦ z_v₁ t j) (Set.Icc t₀ t_f) := fun j ↦
      (continuous_apply j).comp_continuousOn hzcont1
    have hcont2 : ∀ j : ι, ContinuousOn (fun t ↦ z_v₂ t j) (Set.Icc t₀ t_f) := fun j ↦
      (continuous_apply j).comp_continuousOn hzcont2
    obtain ⟨d, hd_pos, hd_le⟩ := exists_pos_le_of_continuousOn ht (φ := φ)
      (fun a ↦ match a with
        | Sum.inl p => ((hcont1 p.1.1).sub (hcont1 p.1.2)).norm
        | Sum.inr p => ((hcont2 p.1.1).sub (hcont2 p.1.2)).norm)
      (fun a t ht' ↦ match a with
        | Sum.inl p => norm_pos_iff.mpr (sub_ne_zero.mpr (hz₁.pairwise_ne ht' p.2))
        | Sum.inr p => norm_pos_iff.mpr (sub_ne_zero.mpr (hz₂.pairwise_ne ht' p.2)))
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun _ ↦ kirchhoffVelocity Γ)
      (s := fun _ ↦ {z : ι → ℂ | Pairwise fun j k ↦ d ≤ ‖z j - z k‖})
      (fun _ _ ↦ lipschitzOnWith_kirchhoffVelocity Γ hd_pos)
      hzcont1
      (fun t ht' ↦ hasDerivWithinAt_pi.mpr fun j ↦
        (hz₁.hasDerivWithinAt (Set.Ico_subset_Icc_self ht') j).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsGE ht'.2) (Set.Icc_subset_Icc_left ht'.1)))
      (fun t ht' j k hjk ↦ hd_le (Sum.inl ⟨(j, k), hjk⟩) t (Set.Ico_subset_Icc_self ht'))
      hzcont2
      (fun t ht' ↦ hasDerivWithinAt_pi.mpr fun j ↦
        (hz₂.hasDerivWithinAt (Set.Ico_subset_Icc_self ht') j).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsGE ht'.2) (Set.Icc_subset_Icc_left ht'.1)))
      (fun t ht' j k hjk ↦ hd_le (Sum.inr ⟨(j, k), hjk⟩) t (Set.Ico_subset_Icc_self ht'))
      hinit
  · intro t ht'
    exact absurd (ht'.1.trans ht'.2) ht

/-- **Parameter determination for feasible trajectories.** Any two feasible triples on
`[t₀, t_f]` sharing `(Γ, z_v t₀, z_p0)` agree identically on `Set.Icc t₀ t_f` in both the vortex
and passive-particle trajectories. -/
theorem IsProblemFeasible.eqOn_of_init_eq {t₀ t_f : ℝ} {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v₁ z_v₂ : ℝ → Fin N_v → ℂ} {z_tilde₁ z_tilde₂ : ℝ → Fin N_p → ℂ}
    (h₁ : IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v₁ z_tilde₁)
    (h₂ : IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v₂ z_tilde₂)
    (hv0 : z_v₁ t₀ = z_v₂ t₀) :
    Set.EqOn z_v₁ z_v₂ (Set.Icc t₀ t_f) ∧ Set.EqOn z_tilde₁ z_tilde₂ (Set.Icc t₀ t_f) := by
  have hv : Set.EqOn z_v₁ z_v₂ (Set.Icc t₀ t_f) :=
    IsKirchhoffVortexTrajectoryOn.eqOn_of_eq h₁.kirchhoff h₂.kirchhoff hv0
  have hp2 : IsPassiveParticleTrajectoryOn Γ z_v₁ (Set.Icc t₀ t_f) z_tilde₂ :=
    h₂.passive.congr_vortex hv.symm
  have hp : Set.EqOn z_tilde₁ z_tilde₂ (Set.Icc t₀ t_f) :=
    h₁.passive.eqOn_of_eq hp2 (IsKirchhoffVortexTrajectoryOn.continuousOn h₁.kirchhoff)
      (h₁.init.trans h₂.init.symm)
  exact ⟨hv, hp⟩

/-- Feasible triples sharing `(Γ, z_v t₀)` and initial particle positions `z_obs 0` achieve
identical `trackingObjective` whenever all sample times lie inside `[t₀, t_f]`. -/
theorem IsProblemFeasible.trackingObjective_eq_of_init_eq
    {t₀ t_f h : ℝ} {N_t N_v N_p : ℕ} {z_obs : ℕ → Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v₁ z_v₂ : ℝ → Fin N_v → ℂ} {z_tilde₁ z_tilde₂ : ℝ → Fin N_p → ℂ}
    (h₁ : IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ z_v₁ z_tilde₁)
    (h₂ : IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ z_v₂ z_tilde₂)
    (hv0 : z_v₁ t₀ = z_v₂ t₀)
    (hh : 0 ≤ h) (hbound : t₀ + h * ((N_t - 1 : ℕ) : ℝ) ≤ t_f) :
    trackingObjective t₀ h N_t N_p z_obs z_tilde₁ =
      trackingObjective t₀ h N_t N_p z_obs z_tilde₂ :=
  trackingObjective_eq_of_eqOn
    (fun k ↦ sampleTime_mem_Icc hh k.isLt hbound)
    (h₁.eqOn_of_init_eq h₂ hv0).2

/-- **Local Picard–Lindelöf existence for Kirchhoff point-vortex trajectories.** Given any
pairwise distinct initial configuration `z₀ : ι → ℂ` and initial time `t₀ : ℝ`, there exists
`ε > 0` and a Kirchhoff point-vortex trajectory `z` on `Set.Icc (t₀ - ε) (t₀ + ε)` with
`z t₀ = z₀`. -/
theorem exists_isKirchhoffVortexTrajectoryOn_of_pairwise_ne {ι : Type*} [Fintype ι]
    (Γ : ι → ℝ) {z₀ : ι → ℂ} (hz₀ : Pairwise fun j k ↦ z₀ j ≠ z₀ k) (t₀ : ℝ) :
    ∃ ε > 0, ∃ z : ℝ → ι → ℂ,
      z t₀ = z₀ ∧ IsKirchhoffVortexTrajectoryOn Γ (Set.Icc (t₀ - ε) (t₀ + ε)) z := by
  rcases subsingleton_or_nontrivial ι with _ | _
  · exact ⟨1, one_pos, fun _ ↦ z₀, rfl,
      isKirchhoffVortexTrajectoryOn_const_of_subsingleton Γ _ z₀⟩
  · classical
    obtain ⟨j₀, k₀, hjk₀⟩ := exists_pair_ne ι
    let P := {p : ι × ι // p.1 ≠ p.2}
    have hP : (Finset.univ : Finset P).Nonempty := ⟨⟨(j₀, k₀), hjk₀⟩, Finset.mem_univ _⟩
    let d : ℝ := Finset.univ.inf' hP fun p ↦ ‖z₀ p.1.1 - z₀ p.1.2‖
    have hd_pos : 0 < d := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hz₀ p.2))
    have hd_le : ∀ {j k : ι}, j ≠ k → d ≤ ‖z₀ j - z₀ k‖ := fun hjk ↦
      Finset.inf'_le (fun p : P ↦ ‖z₀ p.1.1 - z₀ p.1.2‖) (Finset.mem_univ ⟨(_, _), hjk⟩)
    let a : ℝ≥0 := ⟨d / 4, by positivity⟩
    have ha_pos : (0 : ℝ) < a := div_pos hd_pos (by norm_num)
    have hball_sep : ∀ z ∈ Metric.closedBall z₀ (a : ℝ),
        Pairwise fun j k ↦ d / 2 ≤ ‖z j - z k‖ := by
      intro z hz j k hjk
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hj : ‖z j - z₀ j‖ ≤ d / 4 := (norm_le_pi_norm (z - z₀) j).trans hz
      have hk : ‖z k - z₀ k‖ ≤ d / 4 := (norm_le_pi_norm (z - z₀) k).trans hz
      have htri : ‖z₀ j - z₀ k‖ ≤ ‖z j - z₀ j‖ + ‖z j - z k‖ + ‖z k - z₀ k‖ := by
        calc ‖z₀ j - z₀ k‖
            = ‖(z₀ j - z j) + (z j - z k) + (z k - z₀ k)‖ := by congr 1; ring
          _ ≤ ‖(z₀ j - z j) + (z j - z k)‖ + ‖z k - z₀ k‖ := norm_add_le _ _
          _ ≤ (‖z₀ j - z j‖ + ‖z j - z k‖) + ‖z k - z₀ k‖ := by
              gcongr
              exact norm_add_le _ _
          _ = ‖z j - z₀ j‖ + ‖z j - z k‖ + ‖z k - z₀ k‖ := by rw [norm_sub_rev]
      linarith [hd_le hjk]
    let K : ℝ≥0 := Real.toNNReal ((∑ k : ι, |Γ k|) * (Real.pi * (d / 2) ^ 2)⁻¹)
    have hl : LipschitzOnWith K (kirchhoffVelocity Γ) (Metric.closedBall z₀ (a : ℝ)) :=
      (lipschitzOnWith_kirchhoffVelocity Γ (by positivity : 0 < d / 2)).mono hball_sep
    let L : ℝ≥0 := Real.toNNReal ((∑ k : ι, |Γ k|) * (2 * Real.pi * (d / 2))⁻¹)
    have hb : ∀ z ∈ Metric.closedBall z₀ (a : ℝ), ‖kirchhoffVelocity Γ z‖ ≤ (L : ℝ) := by
      intro z hz
      rw [Real.coe_toNNReal _ (by positivity)]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      rw [kirchhoffVelocity_apply]
      calc ‖∑ k : ι, Γ k • planarBiotSavartKernel (z j - z k)‖
          ≤ ∑ k : ι, ‖Γ k • planarBiotSavartKernel (z j - z k)‖ := norm_sum_le _ _
        _ = ∑ k : ι, |Γ k| * ‖planarBiotSavartKernel (z j - z k)‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ k : ι, |Γ k| * (2 * Real.pi * (d / 2))⁻¹ := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [norm_planarBiotSavartKernel]
            rcases eq_or_ne j k with rfl | hjk
            · simp only [sub_self, norm_zero, mul_zero, inv_zero]
              positivity
            · have hsep := hball_sep z hz hjk
              have hpos2 : 0 < 2 * Real.pi * (d / 2) := by positivity
              exact inv_anti₀ hpos2 (by gcongr)
        _ = (∑ k : ι, |Γ k|) * (2 * Real.pi * (d / 2))⁻¹ := (Finset.sum_mul _ _ _).symm
    let ε : ℝ := (a : ℝ) / ((L : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have ht₀ : t₀ ∈ Set.Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
    have hm : (L : ℝ) * max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) ≤ (a : ℝ) - (0 : ℝ≥0) := by
      simp only [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_zero, sub_zero]
      calc (L : ℝ) * ε
          = ((L : ℝ) / ((L : ℝ) + 1)) * (a : ℝ) := by dsimp [ε]; ring
        _ ≤ 1 * (a : ℝ) := by
            gcongr
            rw [div_le_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
            linarith
        _ = (a : ℝ) := one_mul _
    have hpl : IsPicardLindelof (fun _ ↦ kirchhoffVelocity Γ) ⟨t₀, ht₀⟩ z₀ a 0 L K :=
      IsPicardLindelof.of_time_independent hb hl hm
    obtain ⟨α, hα⟩ :=
      ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self le_rfl)
    refine ⟨ε, hε, α.compProj, ?_, ?_⟩
    · rw [ODE.FunSpace.compProj_of_mem ht₀, ← hα, ODE.FunSpace.next_apply₀]
    · rw [isKirchhoffVortexTrajectoryOn_iff]
      refine ⟨fun t ht j k hjk ↦ ?_, fun t ht j ↦ ?_⟩
      · have hmem : α.compProj t ∈ Metric.closedBall z₀ (a : ℝ) :=
          α.compProj_mem_closedBall hpl.mul_max_le
        have hpos_dist : 0 < ‖α.compProj t j - α.compProj t k‖ :=
          (by positivity : 0 < d / 2).trans_le (hball_sep (α.compProj t) hmem hjk)
        exact sub_ne_zero.mp (norm_pos_iff.mp hpos_dist)
      · have hd : HasDerivWithinAt α.compProj (kirchhoffVelocity Γ (α.compProj t))
            (Set.Icc (t₀ - ε) (t₀ + ε)) t := by
          refine (ODE.hasDerivWithinAt_picard_Icc ht₀ hpl.continuousOn_uncurry
            α.continuous_compProj.continuousOn
            (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) z₀ ht).congr_of_mem
            (fun t' ht' ↦ ?_) ht
          nth_rw 1 [← hα]
          rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
        exact (hasDerivWithinAt_pi.mp hd) j

end ODEUniqueness

/-! ### 4. Concrete nontrivial minimizer witness on `twoVortexPair` -/

section ConcreteWitness

/-- A stationary passive particle at the origin `0 ∈ ℂ` is advected by the antipodal co-rotating
two-vortex pair `twoVortexPair γ R` (`0 < R`) on every time set `J`. -/
theorem isPassiveParticleTrajectoryOn_zero_twoVortexPair (γ : ℝ) {R : ℝ} (hR : 0 < R)
    (J : Set ℝ) :
    IsPassiveParticleTrajectoryOn (fun _ : Fin 2 ↦ γ) (twoVortexPair γ R) J
      (fun _ (_ : Fin 1) ↦ 0) := by
  rw [isPassiveParticleTrajectoryOn_iff]
  refine ⟨fun t _ _ v ↦ ?_, fun t _ _ ↦ ?_⟩
  · have hne0 : circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t) ≠ 0 := by
      simpa using circleMap_ne_center (c := 0) hR.ne' (θ := γ / (4 * Real.pi * R ^ 2) * t)
    fin_cases v
    · simpa [twoVortexPair_apply_zero] using hne0.symm
    · simpa [twoVortexPair_apply_one] using (neg_ne_zero.mpr hne0).symm
  · have hvel : passiveParticleVelocity (fun _ : Fin 2 ↦ γ) (twoVortexPair γ R t) 0 = 0 := by
      simp only [passiveParticleVelocity_apply, Fin.sum_univ_two, twoVortexPair_apply_zero,
        twoVortexPair_apply_one, zero_sub, planarBiotSavartKernel_neg, smul_neg, neg_neg,
        neg_add_cancel]
    rw [hvel]
    exact hasDerivWithinAt_const t J (0 : ℂ)

/-- Concrete analytical global minimizer on `twoVortexPair`: two equal-circulation antipodal
vortices `(γ, γ)` orbiting at radius `R > 0` with a stationary passive particle observed at `0`
yield a zero-residual feasible minimizer. -/
theorem isProblemMinimizer_twoVortexPair (t₀ t_f h γ : ℝ) {R : ℝ} (hR : 0 < R) (N_t : ℕ) :
    IsProblemMinimizer t₀ t_f h N_t 2 1 (fun _ _ ↦ 0) (fun _ ↦ γ)
      (twoVortexPair γ R) (fun _ _ ↦ 0) := by
  refine isProblemMinimizer_of_exact_trajectory ?_ (fun _ _ ↦ rfl)
  exact isProblemFeasible_iff.mpr
    ⟨(isKirchhoffVortexTrajectoryOn_twoVortexPair γ hR).mono (Set.subset_univ _),
      isPassiveParticleTrajectoryOn_zero_twoVortexPair γ hR (Set.Icc t₀ t_f), rfl⟩

/-- Non-degenerate global minimizer witness with nonzero circulations and non-stationary vortex
motion on `twoVortexPair`. -/
theorem exists_nontrivial_isProblemMinimizer_twoVortexPair
    (t₀ t_f h : ℝ) (N_t : ℕ) {γ R : ℝ} (hγ : γ ≠ 0) (hR : 0 < R) :
    ∃ (Γ : Fin 2 → ℝ) (z_v : ℝ → Fin 2 → ℂ) (z_tilde : ℝ → Fin 1 → ℂ),
      IsProblemMinimizer t₀ t_f h N_t 2 1 (fun _ _ ↦ 0) Γ z_v z_tilde ∧
      trackingObjective t₀ h N_t 1 (fun _ _ ↦ 0) z_tilde = 0 ∧
      (∀ v : Fin 2, Γ v ≠ 0) ∧
      ∃ t : ℝ, z_v t ≠ z_v 0 := by
  refine ⟨fun _ ↦ γ, twoVortexPair γ R, fun _ _ ↦ 0,
    isProblemMinimizer_twoVortexPair t₀ t_f h γ hR N_t, ?_, fun _ ↦ hγ,
    twoVortexPair_ne_of_ne_zero hγ hR⟩
  exact (trackingObjective_eq_zero_iff t₀ h N_t 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0)).mpr
    fun _ _ ↦ rfl

end ConcreteWitness

end Papers.arxiv_2305_02737

end
