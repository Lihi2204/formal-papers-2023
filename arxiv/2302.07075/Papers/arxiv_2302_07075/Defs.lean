module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanrui Pang, Siming Liu, Rong Liu, "Orbits
   of charged particles with an azimuthal initial velocity in a dipole magnetic field",
   arXiv:2302.07075 (v1), https://arxiv.org/abs/2302.07075. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Definitions for Open Periodic Orbits in a Dipole Magnetic Field

Core structures, trajectories, periodic-orbit predicates, and Størmer meridian-plane dipole
Hamiltonian definitions corresponding to Sections II–IV of Hanrui Pang, Siming Liu, and Rong Liu,
*Orbits of charged particles with an azimuthal initial velocity in a dipole magnetic field*
(`arXiv:2302.07075v1`).

## Main declarations

* `SecondOrderPlanarSystem`: an autonomous `C¹` second-order planar ODE system
  `\ddot{z} = f(z, \rho)`, `\ddot{\rho} = g(z, \rho)` on an open reflection-symmetric domain
  satisfying `f(-z, \rho) = -f(z, \rho)` and `g(-z, \rho) = g(z, \rho)`.
* `SecondOrderPlanarSystem.IsTrajectory`: global `C²` integral-curve predicate in the domain.
* `SecondOrderPlanarSystem.IsOpenOrbit`: trajectory starting with zero meridian velocity
  `\dot{z}(0) = 0`, `\dot{\rho}(0) = 0`.
* `IsMinPosPeriod`: minimum positive period predicate for planar trajectories.
* `SecondOrderPlanarSystem.IsOpenPeriodicOrbit`: open orbit with minimum positive period `T`.
* `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit`: open periodic orbit symmetric across
  the equatorial plane (`z(0) = -z(T/2)`, `\rho(0) = \rho(T/2)`).
* `stormerPotential`, `stormerHamiltonian`, `stormerForceZ`, `stormerForceRho`, `stormerDomain`:
  dimensionless Størmer meridian-plane dipole potential, Hamiltonian, and force components.
* `equatorialRhoMin`, `equatorialRhoMax`: equatorial turning-point radii for `0 < H < 1/32`.

## Source correspondence

* `apssamp.tex`, Section II (`\label{stormer}`, eqs. (1)–(5)): `stormerHamiltonian`,
  `stormerPotential`, `stormerForceZ`, `stormerForceRho`.
* `apssamp.tex`, Section III (`\label{proof}`, eqs. (6)–(8) and Subsections III.A–III.B):
  `SecondOrderPlanarSystem`, `IsTrajectory`, `IsOpenOrbit`, `IsMinPosPeriod`,
  `IsOpenPeriodicOrbit`, `IsSymmetricOpenPeriodicOrbit`.
* `apssamp.tex`, Section IV (`\label{results}`): `equatorialRhoMin`, `equatorialRhoMax`.
-/

public section

namespace Papers.arxiv_2302_07075

/-- Phase-space state type `((z, \rho), (v_z, v_\rho))` for planar second-order systems. -/
abbrev PhaseState : Type := (ℝ × ℝ) × (ℝ × ℝ)

/-- An autonomous `C¹` second-order planar ODE system `\ddot{z} = f(z, \rho)`,
`\ddot{\rho} = g(z, \rho)` on an open reflection-symmetric domain `domain ⊆ ℝ × ℝ`
satisfying equatorial parity symmetry `f(-z, \rho) = -f(z, \rho)` and `g(-z, \rho) = g(z, \rho)`. -/
@[ext]
structure SecondOrderPlanarSystem where
  /-- Vertical acceleration component `f(z, \rho)`. -/
  f : ℝ → ℝ → ℝ
  /-- Radial acceleration component `g(z, \rho)`. -/
  g : ℝ → ℝ → ℝ
  /-- Open spatial domain of definition in the `(z, \rho)` meridian plane. -/
  domain : Set (ℝ × ℝ)
  /-- The spatial domain is open. -/
  domain_open : IsOpen domain
  /-- The spatial domain is invariant under equatorial reflection `(z, \rho) ↦ (-z, \rho)`. -/
  domain_symm : ∀ {z ρ : ℝ}, (z, ρ) ∈ domain → (-z, ρ) ∈ domain
  /-- Continuous differentiability of `f` on `domain`. -/
  f_contDiff : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2) domain
  /-- Continuous differentiability of `g` on `domain`. -/
  g_contDiff : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) domain
  /-- Odd parity of `f` in `z`. -/
  f_odd : ∀ {z ρ : ℝ}, (z, ρ) ∈ domain → f (-z) ρ = -f z ρ
  /-- Even parity of `g` in `z`. -/
  g_even : ∀ {z ρ : ℝ}, (z, ρ) ∈ domain → g (-z) ρ = g z ρ

namespace SecondOrderPlanarSystem

/-- First-order autonomous phase-space vector field `((z, \rho), (v_z, v_\rho)) ↦
((v_z, v_\rho), (f(z, \rho), g(z, \rho)))` associated to `sys`. -/
def vectorField (sys : SecondOrderPlanarSystem) (x : PhaseState) : PhaseState :=
  ((x.2.1, x.2.2), (sys.f x.1.1 x.1.2, sys.g x.1.1 x.1.2))

lemma vectorField_def (sys : SecondOrderPlanarSystem) :
    sys.vectorField =
      fun x : PhaseState ↦ ((x.2.1, x.2.2), (sys.f x.1.1 x.1.2, sys.g x.1.1 x.1.2)) := by
  unfold vectorField; rfl

@[simp]
lemma vectorField_apply (sys : SecondOrderPlanarSystem) (z ρ vz vρ : ℝ) :
    sys.vectorField ((z, ρ), (vz, vρ)) = ((vz, vρ), (sys.f z ρ, sys.g z ρ)) := by
  unfold vectorField; rfl

/-- Open phase-space domain `sys.domain ×ˢ Set.univ` in `PhaseState`. -/
def phaseDomain (sys : SecondOrderPlanarSystem) : Set PhaseState :=
  sys.domain ×ˢ Set.univ

lemma phaseDomain_def (sys : SecondOrderPlanarSystem) :
    sys.phaseDomain = sys.domain ×ˢ Set.univ := by
  unfold phaseDomain; rfl

@[simp]
lemma mem_phaseDomain_iff (sys : SecondOrderPlanarSystem) (x : PhaseState) :
    x ∈ sys.phaseDomain ↔ x.1 ∈ sys.domain := by
  simp [phaseDomain]

/-- Phase-space trajectory `t ↦ ((z(t), \rho(t)), (\dot{z}(t), \dot{\rho}(t)))`. -/
noncomputable def stateCurve (z ρ : ℝ → ℝ) (t : ℝ) : PhaseState :=
  ((z t, ρ t), (deriv z t, deriv ρ t))

lemma stateCurve_def (z ρ : ℝ → ℝ) :
    stateCurve z ρ = fun t : ℝ ↦ ((z t, ρ t), (deriv z t, deriv ρ t)) := by
  unfold stateCurve; rfl

@[simp]
lemma stateCurve_apply (z ρ : ℝ → ℝ) (t : ℝ) :
    stateCurve z ρ t = ((z t, ρ t), (deriv z t, deriv ρ t)) := by
  unfold stateCurve; rfl

/-- `sys.IsTrajectory z ρ` asserts that `(z, \rho)` is a global twice-differentiable solution of
`\ddot{z} = sys.f(z, \rho)`, `\ddot{\rho} = sys.g(z, \rho)` remaining inside `sys.domain`. -/
def IsTrajectory (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) : Prop :=
  IsIntegralCurve (stateCurve z ρ) (fun _ ↦ sys.vectorField) ∧ ∀ t : ℝ, (z t, ρ t) ∈ sys.domain

lemma isTrajectory_def (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) :
    sys.IsTrajectory z ρ =
      (IsIntegralCurve (stateCurve z ρ) (fun _ ↦ sys.vectorField) ∧
        ∀ t : ℝ, (z t, ρ t) ∈ sys.domain) := by
  unfold IsTrajectory; rfl

/-- Componentwise characterization of `sys.IsTrajectory z ρ` via `HasDerivAt`. -/
theorem isTrajectory_iff (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) :
    sys.IsTrajectory z ρ ↔
      (∀ t : ℝ, HasDerivAt z (deriv z t) t) ∧
      (∀ t : ℝ, HasDerivAt ρ (deriv ρ t) t) ∧
      (∀ t : ℝ, HasDerivAt (deriv z) (sys.f (z t) (ρ t)) t) ∧
      (∀ t : ℝ, HasDerivAt (deriv ρ) (sys.g (z t) (ρ t)) t) ∧
      (∀ t : ℝ, (z t, ρ t) ∈ sys.domain) := by
  unfold IsTrajectory
  constructor
  · rintro ⟨hint, hdom⟩
    refine ⟨?_, ?_, ?_, ?_, hdom⟩
    · intro t
      exact ((hint t).fst).fst
    · intro t
      exact ((hint t).fst).snd
    · intro t
      exact ((hint t).snd).fst
    · intro t
      exact ((hint t).snd).snd
  · rintro ⟨hz, hρ, hdz, hdρ, hdom⟩
    refine ⟨fun t ↦ ?_, hdom⟩
    exact ((hz t).prodMk (hρ t)).prodMk ((hdz t).prodMk (hdρ t))

/-- Construct a trajectory from componentwise `HasDerivAt` hypotheses and domain membership. -/
theorem IsTrajectory.mk {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (deriv z t) t)
    (hρ : ∀ t : ℝ, HasDerivAt ρ (deriv ρ t) t)
    (hdz : ∀ t : ℝ, HasDerivAt (deriv z) (sys.f (z t) (ρ t)) t)
    (hdρ : ∀ t : ℝ, HasDerivAt (deriv ρ) (sys.g (z t) (ρ t)) t)
    (hdom : ∀ t : ℝ, (z t, ρ t) ∈ sys.domain) :
    sys.IsTrajectory z ρ :=
  (sys.isTrajectory_iff z ρ).mpr ⟨hz, hρ, hdz, hdρ, hdom⟩

lemma IsTrajectory.isIntegralCurve {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) :
    IsIntegralCurve (stateCurve z ρ) (fun _ ↦ sys.vectorField) := by
  unfold IsTrajectory at h; exact h.1

lemma IsTrajectory.mem_domain {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) (t : ℝ) : (z t, ρ t) ∈ sys.domain := by
  unfold IsTrajectory at h; exact h.2 t

lemma IsTrajectory.hasDerivAt_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) (t : ℝ) : HasDerivAt z (deriv z t) t :=
  ((sys.isTrajectory_iff z ρ).mp h).1 t

lemma IsTrajectory.hasDerivAt_rho {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) (t : ℝ) : HasDerivAt ρ (deriv ρ t) t :=
  ((sys.isTrajectory_iff z ρ).mp h).2.1 t

lemma IsTrajectory.hasDerivAt_deriv_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) (t : ℝ) : HasDerivAt (deriv z) (sys.f (z t) (ρ t)) t :=
  ((sys.isTrajectory_iff z ρ).mp h).2.2.1 t

lemma IsTrajectory.hasDerivAt_deriv_rho {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) (t : ℝ) : HasDerivAt (deriv ρ) (sys.g (z t) (ρ t)) t :=
  ((sys.isTrajectory_iff z ρ).mp h).2.2.2.1 t

lemma IsTrajectory.differentiable_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Differentiable ℝ z :=
  fun t ↦ (h.hasDerivAt_z t).differentiableAt

lemma IsTrajectory.differentiable_rho {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Differentiable ℝ ρ :=
  fun t ↦ (h.hasDerivAt_rho t).differentiableAt

lemma IsTrajectory.differentiable_deriv_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Differentiable ℝ (deriv z) :=
  fun t ↦ (h.hasDerivAt_deriv_z t).differentiableAt

lemma IsTrajectory.differentiable_deriv_rho {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Differentiable ℝ (deriv ρ) :=
  fun t ↦ (h.hasDerivAt_deriv_rho t).differentiableAt

lemma IsTrajectory.continuous_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Continuous z :=
  h.differentiable_z.continuous

lemma IsTrajectory.continuous_rho {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Continuous ρ :=
  h.differentiable_rho.continuous

lemma IsTrajectory.continuous_deriv_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Continuous (deriv z) :=
  h.differentiable_deriv_z.continuous

lemma IsTrajectory.continuous_deriv_rho {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Continuous (deriv ρ) :=
  h.differentiable_deriv_rho.continuous

/-- An open orbit in the meridian plane: a trajectory launched with zero meridian velocity
`\dot{z}(0) = 0`, `\dot{\rho}(0) = 0`. -/
def IsOpenOrbit (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) : Prop :=
  sys.IsTrajectory z ρ ∧ deriv z 0 = 0 ∧ deriv ρ 0 = 0

lemma isOpenOrbit_def (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) :
    sys.IsOpenOrbit z ρ = (sys.IsTrajectory z ρ ∧ deriv z 0 = 0 ∧ deriv ρ 0 = 0) := by
  unfold IsOpenOrbit; rfl

lemma isOpenOrbit_iff (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) :
    sys.IsOpenOrbit z ρ ↔ sys.IsTrajectory z ρ ∧ deriv z 0 = 0 ∧ deriv ρ 0 = 0 := by
  unfold IsOpenOrbit; exact Iff.rfl

lemma IsOpenOrbit.isTrajectory {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) : sys.IsTrajectory z ρ := by
  unfold IsOpenOrbit at h; exact h.1

lemma IsOpenOrbit.deriv_z_zero {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) : deriv z 0 = 0 := by
  unfold IsOpenOrbit at h; exact h.2.1

lemma IsOpenOrbit.deriv_rho_zero {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) : deriv ρ 0 = 0 := by
  unfold IsOpenOrbit at h; exact h.2.2

end SecondOrderPlanarSystem

/-- `IsMinPosPeriod z ρ T` holds when `T > 0` is a common period of `z` and `\rho` and no smaller
positive real number `T' > 0` is a common period of `z` and `\rho`. -/
def IsMinPosPeriod (z ρ : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic z T ∧ Function.Periodic ρ T ∧
    ∀ T' : ℝ, 0 < T' → Function.Periodic z T' → Function.Periodic ρ T' → T ≤ T'

lemma isMinPosPeriod_def (z ρ : ℝ → ℝ) (T : ℝ) :
    IsMinPosPeriod z ρ T =
      (0 < T ∧ Function.Periodic z T ∧ Function.Periodic ρ T ∧
        ∀ T' : ℝ, 0 < T' → Function.Periodic z T' → Function.Periodic ρ T' → T ≤ T') := by
  unfold IsMinPosPeriod; rfl

lemma isMinPosPeriod_iff (z ρ : ℝ → ℝ) (T : ℝ) :
    IsMinPosPeriod z ρ T ↔
      0 < T ∧ Function.Periodic z T ∧ Function.Periodic ρ T ∧
        ∀ T' : ℝ, 0 < T' → Function.Periodic z T' → Function.Periodic ρ T' → T ≤ T' := by
  unfold IsMinPosPeriod; exact Iff.rfl

lemma IsMinPosPeriod.pos {z ρ : ℝ → ℝ} {T : ℝ} (h : IsMinPosPeriod z ρ T) : 0 < T := by
  unfold IsMinPosPeriod at h; exact h.1

lemma IsMinPosPeriod.periodic_z {z ρ : ℝ → ℝ} {T : ℝ} (h : IsMinPosPeriod z ρ T) :
    Function.Periodic z T := by
  unfold IsMinPosPeriod at h; exact h.2.1

lemma IsMinPosPeriod.periodic_rho {z ρ : ℝ → ℝ} {T : ℝ} (h : IsMinPosPeriod z ρ T) :
    Function.Periodic ρ T := by
  unfold IsMinPosPeriod at h; exact h.2.2.1

lemma IsMinPosPeriod.min_le {z ρ : ℝ → ℝ} {T : ℝ} (h : IsMinPosPeriod z ρ T)
    {T' : ℝ} (hT' : 0 < T') (hz : Function.Periodic z T') (hρ : Function.Periodic ρ T') :
    T ≤ T' := by
  unfold IsMinPosPeriod at h; exact h.2.2.2 T' hT' hz hρ

namespace SecondOrderPlanarSystem

/-- An open periodic orbit with minimum positive period `T > 0`. -/
def IsOpenPeriodicOrbit (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) (T : ℝ) : Prop :=
  sys.IsOpenOrbit z ρ ∧ IsMinPosPeriod z ρ T

lemma isOpenPeriodicOrbit_def (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) (T : ℝ) :
    sys.IsOpenPeriodicOrbit z ρ T = (sys.IsOpenOrbit z ρ ∧ IsMinPosPeriod z ρ T) := by
  unfold IsOpenPeriodicOrbit; rfl

lemma isOpenPeriodicOrbit_iff (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) (T : ℝ) :
    sys.IsOpenPeriodicOrbit z ρ T ↔ sys.IsOpenOrbit z ρ ∧ IsMinPosPeriod z ρ T := by
  unfold IsOpenPeriodicOrbit; exact Iff.rfl

lemma IsOpenPeriodicOrbit.isOpenOrbit {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsOpenPeriodicOrbit z ρ T) : sys.IsOpenOrbit z ρ := by
  unfold IsOpenPeriodicOrbit at h; exact h.1

lemma IsOpenPeriodicOrbit.isMinPosPeriod {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsOpenPeriodicOrbit z ρ T) : IsMinPosPeriod z ρ T := by
  unfold IsOpenPeriodicOrbit at h; exact h.2

/-- An open periodic orbit symmetric with respect to the equatorial plane `z = 0`, meaning
`(z(0), \rho(0)) = (-z(T/2), \rho(T/2))`. -/
def IsSymmetricOpenPeriodicOrbit (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) (T : ℝ) : Prop :=
  sys.IsOpenPeriodicOrbit z ρ T ∧ z 0 = -z (T / 2) ∧ ρ 0 = ρ (T / 2)

lemma isSymmetricOpenPeriodicOrbit_def (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) (T : ℝ) :
    sys.IsSymmetricOpenPeriodicOrbit z ρ T =
      (sys.IsOpenPeriodicOrbit z ρ T ∧ z 0 = -z (T / 2) ∧ ρ 0 = ρ (T / 2)) := by
  unfold IsSymmetricOpenPeriodicOrbit; rfl

lemma isSymmetricOpenPeriodicOrbit_iff (sys : SecondOrderPlanarSystem) (z ρ : ℝ → ℝ) (T : ℝ) :
    sys.IsSymmetricOpenPeriodicOrbit z ρ T ↔
      sys.IsOpenPeriodicOrbit z ρ T ∧ z 0 = -z (T / 2) ∧ ρ 0 = ρ (T / 2) := by
  unfold IsSymmetricOpenPeriodicOrbit; exact Iff.rfl

lemma IsSymmetricOpenPeriodicOrbit.isOpenPeriodicOrbit {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    sys.IsOpenPeriodicOrbit z ρ T := by
  unfold IsSymmetricOpenPeriodicOrbit at h; exact h.1

lemma IsSymmetricOpenPeriodicOrbit.z_zero_eq_neg_half {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    z 0 = -z (T / 2) := by
  unfold IsSymmetricOpenPeriodicOrbit at h; exact h.2.1

lemma IsSymmetricOpenPeriodicOrbit.rho_zero_eq_half {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    ρ 0 = ρ (T / 2) := by
  unfold IsSymmetricOpenPeriodicOrbit at h; exact h.2.2

end SecondOrderPlanarSystem

/-- Dimensionless effective potential `V(z, \rho) = \frac{1}{2}[1/\rho - \rho/(z^2+\rho^2)^{3/2}]^2`
for meridian-plane motion of a charged particle in a magnetic dipole field. -/
noncomputable def stormerPotential (z ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2

lemma stormerPotential_def (z ρ : ℝ) :
    stormerPotential z ρ = (1 / 2 : ℝ) * (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 := by
  unfold stormerPotential; rfl

/-- Dimensionless 2 d.o.f. Størmer Hamiltonian `H = \frac{1}{2}(p_z^2 + p_\rho^2) + V(z, \rho)`. -/
noncomputable def stormerHamiltonian (z ρ pz pρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (pz ^ 2 + pρ ^ 2) + stormerPotential z ρ

lemma stormerHamiltonian_def (z ρ pz pρ : ℝ) :
    stormerHamiltonian z ρ pz pρ = (1 / 2 : ℝ) * (pz ^ 2 + pρ ^ 2) + stormerPotential z ρ := by
  unfold stormerHamiltonian; rfl

/-- Vertical acceleration `-\partial V/\partial z` in the Størmer dipole field. -/
noncomputable def stormerForceZ (z ρ : ℝ) : ℝ :=
  -(3 * z * ρ * (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2))) /
    (z ^ 2 + ρ ^ 2) ^ ((5 : ℝ) / 2)

lemma stormerForceZ_def (z ρ : ℝ) :
    stormerForceZ z ρ =
      -(3 * z * ρ * (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2))) /
        (z ^ 2 + ρ ^ 2) ^ ((5 : ℝ) / 2) := by
  unfold stormerForceZ; rfl

/-- Radial acceleration `-\partial V/\partial \rho` in the Størmer dipole field. -/
noncomputable def stormerForceRho (z ρ : ℝ) : ℝ :=
  (1 / ρ ^ 2 - 3 * ρ ^ 2 / (z ^ 2 + ρ ^ 2) ^ ((5 : ℝ) / 2) +
      1 / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) *
    (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2))

lemma stormerForceRho_def (z ρ : ℝ) :
    stormerForceRho z ρ =
      (1 / ρ ^ 2 - 3 * ρ ^ 2 / (z ^ 2 + ρ ^ 2) ^ ((5 : ℝ) / 2) +
          1 / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) *
        (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) := by
  unfold stormerForceRho; rfl

/-- Physical open half-plane `\{(z, \rho) \in ℝ^2 \mid \rho > 0\}` for meridian-plane dipole
trajectories away from the symmetry axis `\rho = 0`. -/
def stormerDomain : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2}

lemma stormerDomain_def :
    stormerDomain = {p : ℝ × ℝ | 0 < p.2} := by
  unfold stormerDomain; rfl

@[simp]
lemma mem_stormerDomain_iff (p : ℝ × ℝ) :
    p ∈ stormerDomain ↔ 0 < p.2 := by
  unfold stormerDomain; exact Iff.rfl

/-- Inner equatorial turning-point radius
`\rho_{\min}(H) = (\sqrt{1 + 4\sqrt{2H}} - 1) / (2\sqrt{2H})` for energy `0 < H < 1/32`. -/
noncomputable def equatorialRhoMin (H : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * Real.sqrt (2 * H)) - 1) / (2 * Real.sqrt (2 * H))

lemma equatorialRhoMin_def (H : ℝ) :
    equatorialRhoMin H =
      (Real.sqrt (1 + 4 * Real.sqrt (2 * H)) - 1) / (2 * Real.sqrt (2 * H)) := by
  unfold equatorialRhoMin; rfl

/-- Outer equatorial turning-point radius
`\rho_{\max}(H) = (1 - \sqrt{1 - 4\sqrt{2H}}) / (2\sqrt{2H})` for energy `0 < H < 1/32`. -/
noncomputable def equatorialRhoMax (H : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * Real.sqrt (2 * H))) / (2 * Real.sqrt (2 * H))

lemma equatorialRhoMax_def (H : ℝ) :
    equatorialRhoMax H =
      (1 - Real.sqrt (1 - 4 * Real.sqrt (2 * H))) / (2 * Real.sqrt (2 * H)) := by
  unfold equatorialRhoMax; rfl

end Papers.arxiv_2302_07075
