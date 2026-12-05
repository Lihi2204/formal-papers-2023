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

public import PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex
public import Mathlib.MeasureTheory.VectorMeasure.Basic

/-!
# Shared Definitions for Point-Vortex and Passive-Particle Tracking (`arXiv:2305.02737v1`)

Core mathematical definitions and unfolding lemmas for Marques, Martins Afonso, and Gama,
*Tracking Point Vortices and Circulations via Advected Passive Particles: an Estimation Approach*
(`arXiv:2305.02737v1`, `root.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02737

open TauCeti.PDE
open Set

/-- Singular vorticity distribution `ω = ∑ v, Γ_v δ_{z_v}` of a finite system of point vortices
as a signed Borel measure on `ℂ`. -/
def pointVortexVorticityMeasure {ι : Type*} [Fintype ι] (Γ : ι → ℝ) (z : ι → ℂ) :
    MeasureTheory.SignedMeasure ℂ :=
  ∑ v : ι, MeasureTheory.VectorMeasure.dirac (z v) (Γ v)

/-- Definitional unfolding of `pointVortexVorticityMeasure`. -/
theorem pointVortexVorticityMeasure_def {ι : Type*} [Fintype ι] (Γ : ι → ℝ) (z : ι → ℂ) :
    pointVortexVorticityMeasure Γ z = ∑ v : ι, MeasureTheory.VectorMeasure.dirac (z v) (Γ v) := by
  rw [pointVortexVorticityMeasure]

/-- Conjugate-velocity right-hand side `(2 π i)⁻¹ ∑_{s ≠ v} Γ_s / (z_v - z_s)` of the Kirchhoff
point-vortex equations. -/
def conjKirchhoffRHS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : ι → ℝ) (z : ι → ℂ) (v : ι) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∑ s ∈ Finset.univ.erase v, (Γ s : ℂ) / (z v - z s)

/-- Definitional unfolding of `conjKirchhoffRHS`. -/
theorem conjKirchhoffRHS_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : ι → ℝ) (z : ι → ℂ) (v : ι) :
    conjKirchhoffRHS Γ z v =
      (2 * Real.pi * Complex.I)⁻¹ * ∑ s ∈ Finset.univ.erase v, (Γ s : ℂ) / (z v - z s) := by
  rw [conjKirchhoffRHS]

/-- Planar Biot–Savart velocity `∑ v, Γ_v K(w - z_v)` induced at `w ∈ ℂ` by point vortices at
`z_v` with circulations `Γ`. -/
def passiveParticleVelocity {ι : Type*} [Fintype ι] (Γ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) : ℂ :=
  ∑ v : ι, Γ v • planarBiotSavartKernel (w - z_v v)

/-- Unfolding formula for `passiveParticleVelocity`. -/
@[simp, grind =]
theorem passiveParticleVelocity_apply {ι : Type*} [Fintype ι]
    (Γ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) :
    passiveParticleVelocity Γ z_v w = ∑ v : ι, Γ v • planarBiotSavartKernel (w - z_v v) := by
  rw [passiveParticleVelocity]

/-- Conjugate-velocity right-hand side `(2 π i)⁻¹ ∑ v, Γ_v / (w - z_v)` for an advected passive
particle at `w ∈ ℂ`. -/
def conjPassiveParticleRHS {ι : Type*} [Fintype ι] (Γ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∑ v : ι, (Γ v : ℂ) / (w - z_v v)

/-- Definitional unfolding of `conjPassiveParticleRHS`. -/
theorem conjPassiveParticleRHS_def {ι : Type*} [Fintype ι] (Γ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) :
    conjPassiveParticleRHS Γ z_v w =
      (2 * Real.pi * Complex.I)⁻¹ * ∑ v : ι, (Γ v : ℂ) / (w - z_v v) := by
  rw [conjPassiveParticleRHS]

/-- Advected passive-particle trajectory predicate on `J`: no particle collides with any vortex,
and `z_p'(t) = passiveParticleVelocity Γ (z_v t) (z_p t p)` within `J`. -/
def IsPassiveParticleTrajectoryOn {ι κ : Type*} [Fintype ι]
    (Γ : ι → ℝ) (z_v : ℝ → ι → ℂ) (J : Set ℝ) (z_p : ℝ → κ → ℂ) : Prop :=
  (∀ t ∈ J, ∀ p : κ, ∀ v : ι, z_p t p ≠ z_v t v) ∧
    ∀ t ∈ J, ∀ p : κ,
      HasDerivWithinAt (fun s ↦ z_p s p) (passiveParticleVelocity Γ (z_v t) (z_p t p)) J t

/-- Pointwise characterization of `IsPassiveParticleTrajectoryOn`. -/
@[grind =]
theorem isPassiveParticleTrajectoryOn_iff {ι κ : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {J : Set ℝ} {z_p : ℝ → κ → ℂ} :
    IsPassiveParticleTrajectoryOn Γ z_v J z_p ↔
      (∀ t ∈ J, ∀ p : κ, ∀ v : ι, z_p t p ≠ z_v t v) ∧
        ∀ t ∈ J, ∀ p : κ,
          HasDerivWithinAt (fun s ↦ z_p s p) (passiveParticleVelocity Γ (z_v t) (z_p t p)) J t :=
  Iff.rfl

/-- Equally spaced sampling time instant `t₀ + h * k` at step index `k : ℕ`. -/
def sampleTime (t₀ h : ℝ) (k : ℕ) : ℝ :=
  t₀ + h * (k : ℝ)

/-- Unfolding formula for `sampleTime`. -/
@[simp, grind =]
theorem sampleTime_apply (t₀ h : ℝ) (k : ℕ) :
    sampleTime t₀ h k = t₀ + h * (k : ℝ) := by
  rw [sampleTime]

/-- Discrete least-squares particle-tracking objective
`∑ k : Fin N_t, ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2`. -/
def trackingObjective (t₀ h : ℝ) (N_t N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) : ℝ :=
  ∑ k : Fin N_t, ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2

/-- Definitional unfolding of `trackingObjective`. -/
theorem trackingObjective_def (t₀ h : ℝ) (N_t N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    trackingObjective t₀ h N_t N_p z_obs z_tilde =
      ∑ k : Fin N_t, ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2 := by
  rw [trackingObjective]

/-- Feasibility constraints of the vortex-tracking optimization problem on `[t₀, t_f]`. -/
def IsProblemFeasible (t₀ t_f : ℝ) (N_v N_p : ℕ) (z_p0 : Fin N_p → ℂ)
    (Γ : Fin N_v → ℝ) (z_v : ℝ → Fin N_v → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) : Prop :=
  IsKirchhoffVortexTrajectoryOn Γ (Set.Icc t₀ t_f) z_v ∧
    IsPassiveParticleTrajectoryOn Γ z_v (Set.Icc t₀ t_f) z_tilde ∧
    z_tilde t₀ = z_p0

/-- Pointwise characterization of `IsProblemFeasible`. -/
@[grind =]
theorem isProblemFeasible_iff {t₀ t_f : ℝ} {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ} :
    IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v z_tilde ↔
      IsKirchhoffVortexTrajectoryOn Γ (Set.Icc t₀ t_f) z_v ∧
        IsPassiveParticleTrajectoryOn Γ z_v (Set.Icc t₀ t_f) z_tilde ∧
        z_tilde t₀ = z_p0 :=
  Iff.rfl

/-- Global minimizer predicate for the least-squares vortex-tracking problem on `[t₀, t_f]`. -/
def IsProblemMinimizer (t₀ t_f h : ℝ) (N_t N_v N_p : ℕ) (z_obs : ℕ → Fin N_p → ℂ)
    (Γ : Fin N_v → ℝ) (z_v : ℝ → Fin N_v → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) : Prop :=
  IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ z_v z_tilde ∧
    ∀ (Γ' : Fin N_v → ℝ) (z_v' : ℝ → Fin N_v → ℂ) (z_tilde' : ℝ → Fin N_p → ℂ),
      IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ' z_v' z_tilde' →
        trackingObjective t₀ h N_t N_p z_obs z_tilde ≤
          trackingObjective t₀ h N_t N_p z_obs z_tilde'

/-- Equivalence characterization of `IsProblemMinimizer`. -/
@[grind =]
theorem isProblemMinimizer_iff {t₀ t_f h : ℝ} {N_t N_v N_p : ℕ}
    {z_obs : ℕ → Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ} :
    IsProblemMinimizer t₀ t_f h N_t N_v N_p z_obs Γ z_v z_tilde ↔
      IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ z_v z_tilde ∧
        ∀ (Γ' : Fin N_v → ℝ) (z_v' : ℝ → Fin N_v → ℂ) (z_tilde' : ℝ → Fin N_p → ℂ),
          IsProblemFeasible t₀ t_f N_v N_p (z_obs 0) Γ' z_v' z_tilde' →
            trackingObjective t₀ h N_t N_p z_obs z_tilde ≤
              trackingObjective t₀ h N_t N_p z_obs z_tilde' :=
  Iff.rfl

/-- Number of subintervals `⌈(t_f - t₀) / τ⌉` in the trajectory partition. -/
def partitionCount (t₀ t_f τ : ℝ) : ℕ :=
  Int.toNat ⌈(t_f - t₀) / τ⌉

/-- Definitional unfolding of `partitionCount`. -/
theorem partitionCount_def (t₀ t_f τ : ℝ) :
    partitionCount t₀ t_f τ = Int.toNat ⌈(t_f - t₀) / τ⌉ := by
  rw [partitionCount]

/-- `j`-th subinterval `P_j` of the `n`-piece partition of `[t₀, t_f]` with step `τ`. -/
def partitionInterval (t₀ t_f τ : ℝ) (n j : ℕ) : Set ℝ :=
  if j + 1 < n then Set.Icc (t₀ + (j : ℝ) * τ) (t₀ + ((j + 1 : ℕ) : ℝ) * τ)
  else Set.Icc (t₀ + ((n - 1 : ℕ) : ℝ) * τ) t_f

/-- Definitional unfolding of `partitionInterval`. -/
theorem partitionInterval_def (t₀ t_f τ : ℝ) (n j : ℕ) :
    partitionInterval t₀ t_f τ n j =
      if j + 1 < n then Set.Icc (t₀ + (j : ℝ) * τ) (t₀ + ((j + 1 : ℕ) : ℝ) * τ)
      else Set.Icc (t₀ + ((n - 1 : ℕ) : ℝ) * τ) t_f := by
  rw [partitionInterval]

/-- Discrete least-squares objective over a sample index range `k ∈ Finset.Icc kStart kEnd`. -/
def subproblemObjective (t₀ h : ℝ) (kStart kEnd N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) : ℝ :=
  ∑ k ∈ Finset.Icc kStart kEnd, ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2

/-- Definitional unfolding of `subproblemObjective`. -/
theorem subproblemObjective_def (t₀ h : ℝ) (kStart kEnd N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde =
      ∑ k ∈ Finset.Icc kStart kEnd,
        ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2 := by
  rw [subproblemObjective]

/-- Discrete least-squares objective restricted to sample indices `k < N_t` whose sample times
`sampleTime t₀ h k` lie in subinterval `P_j`. -/
def subproblemObjectiveOn (P_j : Set ℝ) (t₀ h : ℝ) (N_t N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) : ℝ :=
  ∑ k ∈ @Finset.filter (Fin N_t) (fun k : Fin N_t ↦ sampleTime t₀ h k ∈ P_j)
      (fun _ ↦ Classical.propDecidable _) Finset.univ,
    ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2

/-- Definitional unfolding of `subproblemObjectiveOn`. -/
theorem subproblemObjectiveOn_def (P_j : Set ℝ) (t₀ h : ℝ) (N_t N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    subproblemObjectiveOn P_j t₀ h N_t N_p z_obs z_tilde =
      ∑ k ∈ @Finset.filter (Fin N_t) (fun k : Fin N_t ↦ sampleTime t₀ h k ∈ P_j)
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
        ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2 := by
  rw [subproblemObjectiveOn]

/-- Feasibility predicate for a subproblem on time subinterval `P_j` starting at `t_start` with
fixed circulations `Γ`. -/
def IsSubproblemFeasible (P_j : Set ℝ) (t_start : ℝ) (N_v N_p : ℕ) (z_p_start : Fin N_p → ℂ)
    (Γ : Fin N_v → ℝ) (z_v : ℝ → Fin N_v → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) : Prop :=
  IsKirchhoffVortexTrajectoryOn Γ P_j z_v ∧
    IsPassiveParticleTrajectoryOn Γ z_v P_j z_tilde ∧
    z_tilde t_start = z_p_start

/-- Pointwise characterization of `IsSubproblemFeasible`. -/
@[grind =]
theorem isSubproblemFeasible_iff {P_j : Set ℝ} {t_start : ℝ} {N_v N_p : ℕ}
    {z_p_start : Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ} :
    IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde ↔
      IsKirchhoffVortexTrajectoryOn Γ P_j z_v ∧
        IsPassiveParticleTrajectoryOn Γ z_v P_j z_tilde ∧
        z_tilde t_start = z_p_start :=
  Iff.rfl

/-- Global minimizer predicate for a fixed-circulation subproblem on `P_j` starting at `t_start`.
-/
def IsSubproblemMinimizer (P_j : Set ℝ) (t_start t₀ h : ℝ) (kStart kEnd N_v N_p : ℕ)
    (z_p_start : Fin N_p → ℂ) (z_obs : ℕ → Fin N_p → ℂ)
    (Γ : Fin N_v → ℝ) (z_v : ℝ → Fin N_v → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) : Prop :=
  IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde ∧
    ∀ (z_v' : ℝ → Fin N_v → ℂ) (z_tilde' : ℝ → Fin N_p → ℂ),
      IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v' z_tilde' →
        subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde ≤
          subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde'

/-- Equivalence characterization of `IsSubproblemMinimizer`. -/
@[grind =]
theorem isSubproblemMinimizer_iff {P_j : Set ℝ} {t_start t₀ h : ℝ} {kStart kEnd N_v N_p : ℕ}
    {z_p_start : Fin N_p → ℂ} {z_obs : ℕ → Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ} :
    IsSubproblemMinimizer P_j t_start t₀ h kStart kEnd N_v N_p z_p_start z_obs Γ z_v z_tilde ↔
      IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde ∧
        ∀ (z_v' : ℝ → Fin N_v → ℂ) (z_tilde' : ℝ → Fin N_p → ℂ),
          IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v' z_tilde' →
            subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde ≤
              subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde' :=
  Iff.rfl

end Papers.arxiv_2305_02737

end
