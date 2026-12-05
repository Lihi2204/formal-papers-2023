module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yan, Jiwei Zhang, Qifeng Zhang, "Fully
   Conservative Difference Schemes for the Rotation-Two-Component Camassa-Holm System with
   Smooth/Nonsmooth Initial Data", arXiv:2304.05679 (v1), https://arxiv.org/abs/2304.05679v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05679/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2304_05679.DiscreteOps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semi-Discrete R2CH Scheme, Conservation Laws, Local Well-Posedness, and Erratum Witness

This module formalizes the semi-discrete finite-difference scheme for the periodic
rotation-two-component Camassa-Holm (R2CH) system on `ZMod M`, its semi-discrete invariants
(`I_1`, `I_2`, `E`), exact energy-balance rate, repaired conservation theorem on intervals,
autonomous ODE reformulation via `B⁻¹`, Picard-Lindelöf local existence, non-vacuity witness,
and counterexample for `Ω ≠ 0`.

## Main declarations

* `IsSemiDiscreteR2CH`, `deriv_momentumOp_eq_r2chSpatialRhs`: the semi-discrete R2CH system on
  `ZMod M` and its spatial right-hand-side characterization.
* `semiDiscreteMass`, `semiDiscreteMomentum`, `semiDiscreteEnergy`: time-dependent semi-discrete
  mass, momentum, and energy.
* `hasDerivAt_centralDiff`, `hasDerivAt_momentumOp`, `sum_deriv_momentumOp_eq_sum_deriv`,
  `sum_deriv_momentumOp_eq_two_omega`, `hasDerivAt_semiDiscreteEnergy_pairing`: differentiation
  lemmas for the discrete spatial operators and energy pairing.
* `hasDerivAt_semiDiscreteMass_zero`, `hasDerivAt_semiDiscreteMomentum_zero`,
  `hasDerivAt_semiDiscreteEnergy`, `hasDerivAt_semiDiscreteEnergy_zero`, `theorem2_1_repaired`,
  `semiDiscrete_conserved_on_Icc`, `semiDiscrete_conserved_on_Ioo`: conservation of mass and
  momentum for all parameters, exact energy derivative, and conservation on intervals for
  `σ = 1` and `Ω = 0`.
* `semiDiscreteOdeRhs`, `contDiff_semiDiscreteOdeRhs`, `exists_local_semiDiscreteR2CH`:
  smooth autonomous ODE formulation via `(momentumMatrix M h)⁻¹` and local existence via
  Picard-Lindelöf.
* `exists_nonconstant_semiDiscrete_conserved`: non-constant conserved positive-density solution.
* `semiDiscrete_energy_not_conserved_of_omega_ne_zero`: counterexample showing energy
  non-conservation when `σ = 1` and `Ω = 1 / 10 ∈ [0, 1 / 4)`.

## Source correspondence

* `arXiv:2304.05679v1` (`template.tex`):
  * Section `\ref{sec2}` (lines 149–253): semi-discrete scheme `\eqref{eq2.1}`–`\eqref{eq2.3}`,
    invariants `\eqref{eq2.5}`–`\eqref{eq2.7}`, intermediate identities
    `\eqref{eq2.9}`–`\eqref{eq2.11}`, and Theorem `\ref{Theorem2_1}`.

## Formalization Notes

* Theorem `\ref{Theorem2_1}` (Part III, lines 182–187 and proof lines 236–251) asserts
  $\frac{d}{dt} E(t) = 0$ for $\sigma = 1$ without requiring $\Omega = 0$; the exact derivative
  contains `omegaEnergyResidual` and fails to vanish for $\Omega = 1 / 10 \in [0, 1/4)$, as
  certified by `semiDiscrete_energy_not_conserved_of_omega_ne_zero`.
-/

namespace Papers.arxiv_2304_05679

open Matrix Set

public section

/-! ### Semi-discrete R2CH scheme -/

section Scheme

variable {M : ℕ}

/-- Semi-discrete finite-difference scheme for the periodic R2CH system on `ZMod M` over the time
set `s`. -/
def IsSemiDiscreteR2CH (σ A μ Ω h : ℝ) (s : Set ℝ) (u ρ : ℝ → ZMod M → ℝ) : Prop :=
  ∀ t ∈ s, ∀ i : ZMod M,
    DifferentiableAt ℝ (fun τ ↦ u τ i) t ∧
    DifferentiableAt ℝ (fun τ ↦ ρ τ i) t ∧
    deriv (fun τ ↦ momentumOp h (u τ) i) t +
        σ * momentumAdv h (u t) (momentumOp h (u t)) i =
      -3 * (1 - σ) / (4 * h) * (u t (i + 1) ^ 2 - u t (i - 1) ^ 2) +
        A / (2 * h) * (u t (i + 1) - u t (i - 1)) -
        μ * thirdDiff h (u t) i -
        (1 - 2 * Ω * A) / (4 * h) * (ρ t (i + 1) ^ 2 - ρ t (i - 1) ^ 2) +
        Ω / (2 * h) * ρ t i *
          (densityFlux (u t) (ρ t) i - densityFlux (u t) (ρ t) (i - 1)) ∧
    deriv (fun τ ↦ ρ τ i) t + densityDiv h (u t) (ρ t) i = 0

theorem isSemiDiscreteR2CH_def (σ A μ Ω h : ℝ) (s : Set ℝ) (u ρ : ℝ → ZMod M → ℝ) :
    IsSemiDiscreteR2CH σ A μ Ω h s u ρ =
      (∀ t ∈ s, ∀ i : ZMod M,
        DifferentiableAt ℝ (fun τ ↦ u τ i) t ∧
        DifferentiableAt ℝ (fun τ ↦ ρ τ i) t ∧
        deriv (fun τ ↦ momentumOp h (u τ) i) t +
            σ * momentumAdv h (u t) (momentumOp h (u t)) i =
          -3 * (1 - σ) / (4 * h) * (u t (i + 1) ^ 2 - u t (i - 1) ^ 2) +
            A / (2 * h) * (u t (i + 1) - u t (i - 1)) -
            μ * thirdDiff h (u t) i -
            (1 - 2 * Ω * A) / (4 * h) * (ρ t (i + 1) ^ 2 - ρ t (i - 1) ^ 2) +
            Ω / (2 * h) * ρ t i *
              (densityFlux (u t) (ρ t) i - densityFlux (u t) (ρ t) (i - 1)) ∧
        deriv (fun τ ↦ ρ τ i) t + densityDiv h (u t) (ρ t) i = 0) := by rfl

@[simp]
theorem isSemiDiscreteR2CH_iff (σ A μ Ω h : ℝ) (s : Set ℝ) (u ρ : ℝ → ZMod M → ℝ) :
    IsSemiDiscreteR2CH σ A μ Ω h s u ρ ↔
      ∀ t ∈ s, ∀ i : ZMod M,
        DifferentiableAt ℝ (fun τ ↦ u τ i) t ∧
        DifferentiableAt ℝ (fun τ ↦ ρ τ i) t ∧
        deriv (fun τ ↦ momentumOp h (u τ) i) t +
            σ * momentumAdv h (u t) (momentumOp h (u t)) i =
          -3 * (1 - σ) / (4 * h) * (u t (i + 1) ^ 2 - u t (i - 1) ^ 2) +
            A / (2 * h) * (u t (i + 1) - u t (i - 1)) -
            μ * thirdDiff h (u t) i -
            (1 - 2 * Ω * A) / (4 * h) * (ρ t (i + 1) ^ 2 - ρ t (i - 1) ^ 2) +
            Ω / (2 * h) * ρ t i *
              (densityFlux (u t) (ρ t) i - densityFlux (u t) (ρ t) (i - 1)) ∧
        deriv (fun τ ↦ ρ τ i) t + densityDiv h (u t) (ρ t) i = 0 := by rfl

/-- Characterization of the time derivative of discrete momentum along a semi-discrete R2CH
solution in terms of `r2chSpatialRhs`. -/
theorem deriv_momentumOp_eq_r2chSpatialRhs {σ A μ Ω h : ℝ} {s : Set ℝ}
    {u ρ : ℝ → ZMod M → ℝ} (hsol : IsSemiDiscreteR2CH σ A μ Ω h s u ρ)
    {t : ℝ} (ht : t ∈ s) (i : ZMod M) :
    deriv (fun τ ↦ momentumOp h (u τ) i) t =
      r2chSpatialRhs σ A μ Ω h (u t) (momentumOp h (u t)) (ρ t) i := by
  have heq := ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol t ht i).2.2.1
  rw [r2chSpatialRhs_apply]
  have hre : deriv (fun τ ↦ momentumOp h (u τ) i) t =
      (deriv (fun τ ↦ momentumOp h (u τ) i) t +
        σ * momentumAdv h (u t) (momentumOp h (u t)) i) -
        σ * momentumAdv h (u t) (momentumOp h (u t)) i := by ring
  rw [hre, heq]
  ring

/-- Pointwise density time derivative along a semi-discrete R2CH solution. -/
theorem deriv_rho_eq_neg_densityDiv {σ A μ Ω h : ℝ} {s : Set ℝ}
    {u ρ : ℝ → ZMod M → ℝ} (hsol : IsSemiDiscreteR2CH σ A μ Ω h s u ρ)
    {t : ℝ} (ht : t ∈ s) (i : ZMod M) :
    deriv (fun τ ↦ ρ τ i) t = -densityDiv h (u t) (ρ t) i := by
  have heq := ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol t ht i).2.2.2
  linarith

/-- Pointwise time derivative of `centralDiff h (u τ) i`. -/
theorem hasDerivAt_centralDiff (h : ℝ) {u : ℝ → ZMod M → ℝ} {t : ℝ}
    (hu : ∀ j : ZMod M, DifferentiableAt ℝ (fun τ ↦ u τ j) t) (i : ZMod M) :
    HasDerivAt (fun τ ↦ centralDiff h (u τ) i)
      (centralDiff h (fun j ↦ deriv (fun τ ↦ u τ j) t) i) t := by
  simp_rw [centralDiff_apply]
  exact ((hu (i + 1)).hasDerivAt.sub (hu (i - 1)).hasDerivAt).div_const (2 * h)

/-- Pointwise time derivative of `momentumOp h (u τ) i`. -/
theorem hasDerivAt_momentumOp (h : ℝ) {u : ℝ → ZMod M → ℝ} {t : ℝ}
    (hu : ∀ j : ZMod M, DifferentiableAt ℝ (fun τ ↦ u τ j) t) (i : ZMod M) :
    HasDerivAt (fun τ ↦ momentumOp h (u τ) i)
      (momentumOp h (fun j ↦ deriv (fun τ ↦ u τ j) t) i) t := by
  simp_rw [momentumOp_apply]
  have hcd : ∀ j : ZMod M, DifferentiableAt ℝ (fun τ ↦ centralDiff h (u τ) j) t := fun j ↦
    (hasDerivAt_centralDiff h hu j).differentiableAt
  have hcd2 := hasDerivAt_centralDiff h hcd i
  have hderiv : (fun j ↦ deriv (fun τ ↦ centralDiff h (u τ) j) t) =
      centralDiff h (fun k ↦ deriv (fun τ ↦ u τ k) t) := by
    ext j
    exact (hasDerivAt_centralDiff h hu j).deriv
  rw [hderiv] at hcd2
  exact (hu i).hasDerivAt.sub hcd2

end Scheme

/-! ### Semi-discrete invariants, intermediate identities, and conservation laws -/

section Conservation

variable {M : ℕ} [NeZero M]

/-- Time-dependent semi-discrete mass $I_1(t) = \sum_i \rho_i(t)$. -/
def semiDiscreteMass (ρ : ℝ → ZMod M → ℝ) (t : ℝ) : ℝ :=
  discreteMass (ρ t)

theorem semiDiscreteMass_def (ρ : ℝ → ZMod M → ℝ) :
    semiDiscreteMass ρ = fun t ↦ discreteMass (ρ t) := by rfl

@[simp]
theorem semiDiscreteMass_apply (ρ : ℝ → ZMod M → ℝ) (t : ℝ) :
    semiDiscreteMass ρ t = discreteMass (ρ t) := by rfl

/-- Time-dependent semi-discrete momentum $I_2(t) = \sum_i (u_i(t) + \Omega \rho_i(t)^2)$. -/
def semiDiscreteMomentum (Ω : ℝ) (u ρ : ℝ → ZMod M → ℝ) (t : ℝ) : ℝ :=
  discreteMomentum Ω (u t) (ρ t)

theorem semiDiscreteMomentum_def (Ω : ℝ) (u ρ : ℝ → ZMod M → ℝ) :
    semiDiscreteMomentum Ω u ρ = fun t ↦ discreteMomentum Ω (u t) (ρ t) := by rfl

@[simp]
theorem semiDiscreteMomentum_apply (Ω : ℝ) (u ρ : ℝ → ZMod M → ℝ) (t : ℝ) :
    semiDiscreteMomentum Ω u ρ t = discreteMomentum Ω (u t) (ρ t) := by rfl

/-- Time-dependent semi-discrete energy
$E(t) = \frac{1}{2}\sum_i (u_i(t)^2 + v_i(t)^2 + (1 - 2\Omega A)\rho_i(t)^2)$. -/
noncomputable def semiDiscreteEnergy (h A Ω : ℝ) (u ρ : ℝ → ZMod M → ℝ) (t : ℝ) : ℝ :=
  discreteEnergy h A Ω (u t) (ρ t)

theorem semiDiscreteEnergy_def (h A Ω : ℝ) (u ρ : ℝ → ZMod M → ℝ) :
    semiDiscreteEnergy h A Ω u ρ = fun t ↦ discreteEnergy h A Ω (u t) (ρ t) := by rfl

@[simp]
theorem semiDiscreteEnergy_apply (h A Ω : ℝ) (u ρ : ℝ → ZMod M → ℝ) (t : ℝ) :
    semiDiscreteEnergy h A Ω u ρ t = discreteEnergy h A Ω (u t) (ρ t) := by rfl

/-- The periodic sum of momentum time derivatives equals the sum of velocity time derivatives. -/
theorem sum_deriv_momentumOp_eq_sum_deriv (h : ℝ) {u : ℝ → ZMod M → ℝ} {t : ℝ}
    (hu : ∀ j : ZMod M, DifferentiableAt ℝ (fun τ ↦ u τ j) t) :
    ∑ i : ZMod M, deriv (fun τ ↦ momentumOp h (u τ) i) t =
      ∑ i : ZMod M, deriv (fun τ ↦ u τ i) t := by
  have hpt : ∀ i : ZMod M,
      deriv (fun τ ↦ momentumOp h (u τ) i) t =
        momentumOp h (fun j ↦ deriv (fun τ ↦ u τ j) t) i := fun i ↦
    (hasDerivAt_momentumOp h hu i).deriv
  simp_rw [hpt]
  exact sum_momentumOp_eq_sum h (fun j ↦ deriv (fun τ ↦ u τ j) t)

/-- Along a semi-discrete R2CH solution, the sum of momentum time derivatives equals
$2\Omega \sum_i \rho_i(t)\,(\mathrm{densityDiv}\,h\,u(t)\,\rho(t))_i$. -/
theorem sum_deriv_momentumOp_eq_two_omega {σ A μ Ω h : ℝ} {s : Set ℝ}
    {u ρ : ℝ → ZMod M → ℝ} (_hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH σ A μ Ω h s u ρ)
    {t : ℝ} (ht : t ∈ s) :
    ∑ i : ZMod M, deriv (fun τ ↦ momentumOp h (u τ) i) t =
      2 * Ω * ∑ i : ZMod M, ρ t i * densityDiv h (u t) (ρ t) i := by
  have hpt : ∀ i : ZMod M,
      deriv (fun τ ↦ momentumOp h (u τ) i) t =
        r2chSpatialRhs σ A μ Ω h (u t) (momentumOp h (u t)) (ρ t) i := fun i ↦
    deriv_momentumOp_eq_r2chSpatialRhs hsol ht i
  simp_rw [hpt]
  exact sum_r2chSpatialRhs_eq σ A μ Ω h (u t) (ρ t)

/-- Time derivative of the semi-discrete energy expressed via the momentum-velocity pairing. -/
theorem hasDerivAt_semiDiscreteEnergy_pairing (h A Ω : ℝ) {u ρ : ℝ → ZMod M → ℝ} {t : ℝ}
    (hu : ∀ i : ZMod M, DifferentiableAt ℝ (fun τ ↦ u τ i) t)
    (hρ : ∀ i : ZMod M, DifferentiableAt ℝ (fun τ ↦ ρ τ i) t) :
    HasDerivAt (semiDiscreteEnergy h A Ω u ρ)
      (∑ i : ZMod M, u t i * deriv (fun τ ↦ momentumOp h (u τ) i) t +
        (1 - 2 * Ω * A) * ∑ i : ZMod M, ρ t i * deriv (fun τ ↦ ρ τ i) t) t := by
  have heq : semiDiscreteEnergy h A Ω u ρ =
      fun τ ↦ (1 / 2) * ∑ i : ZMod M,
        (u τ i ^ 2 + centralDiff h (u τ) i ^ 2 + (1 - 2 * Ω * A) * ρ τ i ^ 2) := by
    funext τ
    rw [semiDiscreteEnergy_apply, discreteEnergy_def]
  rw [heq]
  set u' : ZMod M → ℝ := fun j ↦ deriv (fun τ ↦ u τ j) t
  set ρ' : ZMod M → ℝ := fun j ↦ deriv (fun τ ↦ ρ τ j) t
  have hterm : ∀ i : ZMod M,
      HasDerivAt
        (fun τ ↦ u τ i ^ 2 + centralDiff h (u τ) i ^ 2 + (1 - 2 * Ω * A) * ρ τ i ^ 2)
        (2 * u t i * u' i + 2 * centralDiff h (u t) i * centralDiff h u' i +
          (1 - 2 * Ω * A) * (2 * ρ t i * ρ' i)) t := by
    intro i
    have hd1 : HasDerivAt (fun τ ↦ u τ i ^ 2) (2 * u t i * u' i) t :=
      ((hu i).hasDerivAt.pow 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun τ ↦ centralDiff h (u τ) i ^ 2)
        (2 * centralDiff h (u t) i * centralDiff h u' i) t :=
      ((hasDerivAt_centralDiff h hu i).pow 2).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun τ ↦ (1 - 2 * Ω * A) * ρ τ i ^ 2)
        ((1 - 2 * Ω * A) * (2 * ρ t i * ρ' i)) t :=
      (((hρ i).hasDerivAt.pow 2).const_mul (1 - 2 * Ω * A)).congr_deriv (by ring)
    exact (hd1.add hd2).add hd3
  have hsum : HasDerivAt
      (fun τ ↦ (1 / 2) * ∑ i : ZMod M,
        (u τ i ^ 2 + centralDiff h (u τ) i ^ 2 + (1 - 2 * Ω * A) * ρ τ i ^ 2))
      ((1 / 2) * ∑ i : ZMod M,
        (2 * u t i * u' i + 2 * centralDiff h (u t) i * centralDiff h u' i +
          (1 - 2 * Ω * A) * (2 * ρ t i * ρ' i))) t :=
    (HasDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (1 / 2)
  refine hsum.congr_deriv ?_
  have hpair : ∑ i : ZMod M, u t i * deriv (fun τ ↦ momentumOp h (u τ) i) t =
      ∑ i : ZMod M, (u t i * u' i + centralDiff h (u t) i * centralDiff h u' i) := by
    have hm : ∀ i : ZMod M,
        deriv (fun τ ↦ momentumOp h (u τ) i) t = momentumOp h u' i := fun i ↦
      (hasDerivAt_momentumOp h hu i).deriv
    simp_rw [hm]
    exact sum_mul_momentumOp h (u t) u'
  have hsplit :
      (1 / 2) * ∑ i : ZMod M,
        (2 * u t i * u' i + 2 * centralDiff h (u t) i * centralDiff h u' i +
          (1 - 2 * Ω * A) * (2 * ρ t i * ρ' i)) =
        ∑ i : ZMod M, (u t i * u' i + centralDiff h (u t) i * centralDiff h u' i) +
          (1 - 2 * Ω * A) * ∑ i : ZMod M, ρ t i * ρ' i := by
    have hpt : ∀ i : ZMod M,
        2 * u t i * u' i + 2 * centralDiff h (u t) i * centralDiff h u' i +
          (1 - 2 * Ω * A) * (2 * ρ t i * ρ' i) =
          2 * (u t i * u' i + centralDiff h (u t) i * centralDiff h u' i) +
            2 * ((1 - 2 * Ω * A) * (ρ t i * ρ' i)) := fun i ↦ by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hsplit, ← hpair]

/-- Conservation of semi-discrete mass $I_1$: $\frac{d}{dt} I_1(t) = 0$ for all parameters
$(\sigma, A, \mu, \Omega)$ and $h \neq 0$. -/
theorem hasDerivAt_semiDiscreteMass_zero {σ A μ Ω h : ℝ} {s : Set ℝ}
    {u ρ : ℝ → ZMod M → ℝ} (_hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH σ A μ Ω h s u ρ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (semiDiscreteMass ρ) 0 t := by
  have heq : semiDiscreteMass ρ = fun τ ↦ ∑ i : ZMod M, ρ τ i := by
    funext τ
    rw [semiDiscreteMass_apply, discreteMass_def]
  rw [heq]
  have hρ : ∀ i : ZMod M, DifferentiableAt ℝ (fun τ ↦ ρ τ i) t := fun i ↦
    ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol t ht i).2.1
  have hsum : HasDerivAt (fun τ ↦ ∑ i : ZMod M, ρ τ i)
      (∑ i : ZMod M, deriv (fun τ ↦ ρ τ i) t) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hρ i).hasDerivAt
  refine hsum.congr_deriv ?_
  have hpt : ∀ i : ZMod M, deriv (fun τ ↦ ρ τ i) t = -densityDiv h (u t) (ρ t) i := fun i ↦
    deriv_rho_eq_neg_densityDiv hsol ht i
  simp_rw [hpt, Finset.sum_neg_distrib, sum_densityDiv_eq_zero, neg_zero]

/-- Conservation of semi-discrete momentum $I_2$: $\frac{d}{dt} I_2(t) = 0$ for all parameters
$(\sigma, A, \mu, \Omega)$ and $h \neq 0$. -/
theorem hasDerivAt_semiDiscreteMomentum_zero {σ A μ Ω h : ℝ} {s : Set ℝ}
    {u ρ : ℝ → ZMod M → ℝ} (hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH σ A μ Ω h s u ρ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (semiDiscreteMomentum Ω u ρ) 0 t := by
  have heq : semiDiscreteMomentum Ω u ρ =
      fun τ ↦ ∑ i : ZMod M, (u τ i + Ω * ρ τ i ^ 2) := by
    funext τ
    rw [semiDiscreteMomentum_apply, discreteMomentum_def]
  rw [heq]
  have hu : ∀ i : ZMod M, DifferentiableAt ℝ (fun τ ↦ u τ i) t := fun i ↦
    ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol t ht i).1
  have hρ : ∀ i : ZMod M, DifferentiableAt ℝ (fun τ ↦ ρ τ i) t := fun i ↦
    ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol t ht i).2.1
  have hterm : ∀ i : ZMod M,
      HasDerivAt (fun τ ↦ u τ i + Ω * ρ τ i ^ 2)
        (deriv (fun τ ↦ u τ i) t + 2 * Ω * (ρ t i * deriv (fun τ ↦ ρ τ i) t)) t := fun i ↦ by
    have hd1 := (hu i).hasDerivAt
    have hd2 : HasDerivAt (fun τ ↦ Ω * ρ τ i ^ 2)
        (2 * Ω * (ρ t i * deriv (fun τ ↦ ρ τ i) t)) t :=
      (((hρ i).hasDerivAt.pow 2).const_mul Ω).congr_deriv (by ring)
    exact hd1.add hd2
  have hsum : HasDerivAt (fun τ ↦ ∑ i : ZMod M, (u τ i + Ω * ρ τ i ^ 2))
      (∑ i : ZMod M,
        (deriv (fun τ ↦ u τ i) t + 2 * Ω * (ρ t i * deriv (fun τ ↦ ρ τ i) t))) t :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  refine hsum.congr_deriv ?_
  have hu_sum : ∑ i : ZMod M, deriv (fun τ ↦ u τ i) t =
      2 * Ω * ∑ i : ZMod M, ρ t i * densityDiv h (u t) (ρ t) i := by
    rw [← sum_deriv_momentumOp_eq_sum_deriv h hu]
    exact sum_deriv_momentumOp_eq_two_omega hh hsol ht
  have hρ_sum : ∀ i : ZMod M,
      ρ t i * deriv (fun τ ↦ ρ τ i) t = -(ρ t i * densityDiv h (u t) (ρ t) i) := fun i ↦ by
    rw [deriv_rho_eq_neg_densityDiv hsol ht i, mul_neg]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hρ_sum, Finset.sum_neg_distrib, hu_sum]
  ring

/-- Exact time derivative of semi-discrete energy $E(t)$ along a semi-discrete R2CH solution:
$\frac{d}{dt} E(t) = \mathrm{sigmaEnergyResidual} + \mathrm{omegaEnergyResidual}$. -/
theorem hasDerivAt_semiDiscreteEnergy {σ A μ Ω h : ℝ} {s : Set ℝ}
    {u ρ : ℝ → ZMod M → ℝ} (_hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH σ A μ Ω h s u ρ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (semiDiscreteEnergy h A Ω u ρ)
      (sigmaEnergyResidual σ h (u t) + omegaEnergyResidual Ω h (u t) (ρ t)) t := by
  have hu : ∀ i : ZMod M, DifferentiableAt ℝ (fun τ ↦ u τ i) t := fun i ↦
    ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol t ht i).1
  have hρ : ∀ i : ZMod M, DifferentiableAt ℝ (fun τ ↦ ρ τ i) t := fun i ↦
    ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol t ht i).2.1
  refine (hasDerivAt_semiDiscreteEnergy_pairing h A Ω hu hρ).congr_deriv ?_
  have hm : ∀ i : ZMod M,
      u t i * deriv (fun τ ↦ momentumOp h (u τ) i) t =
        u t i * r2chSpatialRhs σ A μ Ω h (u t) (momentumOp h (u t)) (ρ t) i := fun i ↦ by
    rw [deriv_momentumOp_eq_r2chSpatialRhs hsol ht i]
  have hr : ∀ i : ZMod M,
      ρ t i * deriv (fun τ ↦ ρ τ i) t = -(ρ t i * densityDiv h (u t) (ρ t) i) := fun i ↦ by
    rw [deriv_rho_eq_neg_densityDiv hsol ht i, mul_neg]
  simp_rw [hm, hr, Finset.sum_neg_distrib]
  rw [mul_neg, ← sub_eq_add_neg, sum_mul_r2chSpatialRhs_add_densityDiv]

/-- Exact vanishing of the semi-discrete energy time derivative when $\sigma = 1$ and
`omegaEnergyResidual Ω h (u t) (ρ t) = 0`. -/
theorem hasDerivAt_semiDiscreteEnergy_zero {σ A μ Ω h : ℝ} {s : Set ℝ}
    {u ρ : ℝ → ZMod M → ℝ} (hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH σ A μ Ω h s u ρ)
    {t : ℝ} (ht : t ∈ s) (hσ : σ = 1) (hω : omegaEnergyResidual Ω h (u t) (ρ t) = 0) :
    HasDerivAt (semiDiscreteEnergy h A Ω u ρ) 0 t := by
  have hd := hasDerivAt_semiDiscreteEnergy hh hsol ht
  rw [hσ, sigmaEnergyResidual_one, hω, add_zero] at hd
  exact hd

/-- Repaired conservation theorem for the semi-discrete R2CH scheme when $\sigma = 1$ and
$\Omega = 0$: mass, momentum, and energy all have zero time derivative at every $t \in s$. -/
theorem theorem2_1_repaired {A μ h : ℝ} {s : Set ℝ} {u ρ : ℝ → ZMod M → ℝ}
    (hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH 1 A μ 0 h s u ρ) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (semiDiscreteMass ρ) 0 t ∧
    HasDerivAt (semiDiscreteMomentum 0 u ρ) 0 t ∧
    HasDerivAt (semiDiscreteEnergy h A 0 u ρ) 0 t :=
  ⟨hasDerivAt_semiDiscreteMass_zero hh hsol ht,
   hasDerivAt_semiDiscreteMomentum_zero hh hsol ht,
   hasDerivAt_semiDiscreteEnergy_zero hh hsol ht rfl (omegaEnergyResidual_zero h (u t) (ρ t))⟩

private theorem eq_of_hasDerivAt_zero_on_convex {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ := by
  suffices hle : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → f a = f b by
    rcases le_total t₁ t₂ with h | h
    · exact hle t₁ ht₁ t₂ ht₂ h
    · exact (hle t₂ ht₂ t₁ ht₁ h).symm
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hsub : Set.Icc a b ⊆ s := hs.ordConnected.out ha hb
    have hcont : ContinuousOn f (Set.Icc a b) := fun t ht ↦
      (hf t (hsub ht)).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f ((fun _ ↦ (0 : ℝ)) t) t := fun t ht ↦
      hf t (hsub (Set.Ioo_subset_Icc_self ht))
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hlt hcont hderiv
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff : f b - f a = 0 := by
      have hc' : (f b - f a) / (b - a) = 0 := hc.symm
      rwa [div_eq_zero_iff, or_iff_left hne] at hc'
    linarith

/-- Conservation of semi-discrete mass, momentum, and energy on any convex time set $s$
when $\sigma = 1$, $\Omega = 0$, and $h \neq 0$. -/
theorem semiDiscrete_conserved_on_convex {A μ h : ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {u ρ : ℝ → ZMod M → ℝ} (hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH 1 A μ 0 h s u ρ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    semiDiscreteMass ρ t₁ = semiDiscreteMass ρ t₂ ∧
    semiDiscreteMomentum 0 u ρ t₁ = semiDiscreteMomentum 0 u ρ t₂ ∧
    semiDiscreteEnergy h A 0 u ρ t₁ = semiDiscreteEnergy h A 0 u ρ t₂ := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq_of_hasDerivAt_zero_on_convex hs
      (fun t ht ↦ (theorem2_1_repaired hh hsol ht).1) ht₁ ht₂
  · exact eq_of_hasDerivAt_zero_on_convex hs
      (fun t ht ↦ (theorem2_1_repaired hh hsol ht).2.1) ht₁ ht₂
  · exact eq_of_hasDerivAt_zero_on_convex hs
      (fun t ht ↦ (theorem2_1_repaired hh hsol ht).2.2) ht₁ ht₂

/-- Exact conservation of semi-discrete mass, momentum, and energy on a closed time interval
$[0, T]$ ($T \ge 0$) when $\sigma = 1$, $\Omega = 0$, and $h \neq 0$. -/
theorem semiDiscrete_conserved_on_Icc {A μ h T : ℝ} (hT : 0 ≤ T) {u ρ : ℝ → ZMod M → ℝ}
    (hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH 1 A μ 0 h (Set.Icc 0 T) u ρ) :
    ∀ t ∈ Set.Icc 0 T,
      semiDiscreteMass ρ t = semiDiscreteMass ρ 0 ∧
      semiDiscreteMomentum 0 u ρ t = semiDiscreteMomentum 0 u ρ 0 ∧
      semiDiscreteEnergy h A 0 u ρ t = semiDiscreteEnergy h A 0 u ρ 0 :=
  fun _ ht ↦ semiDiscrete_conserved_on_convex (convex_Icc 0 T) hh hsol ht ⟨le_rfl, hT⟩

/-- Exact conservation of semi-discrete mass, momentum, and energy on an open time interval
$(a, b)$ when $\sigma = 1$, $\Omega = 0$, and $h \neq 0$. -/
theorem semiDiscrete_conserved_on_Ioo {A μ h a b : ℝ} {u ρ : ℝ → ZMod M → ℝ}
    (hh : h ≠ 0) (hsol : IsSemiDiscreteR2CH 1 A μ 0 h (Set.Ioo a b) u ρ) :
    ∀ t₁ ∈ Set.Ioo a b, ∀ t₂ ∈ Set.Ioo a b,
      semiDiscreteMass ρ t₁ = semiDiscreteMass ρ t₂ ∧
      semiDiscreteMomentum 0 u ρ t₁ = semiDiscreteMomentum 0 u ρ t₂ ∧
      semiDiscreteEnergy h A 0 u ρ t₁ = semiDiscreteEnergy h A 0 u ρ t₂ :=
  fun _ ht₁ _ ht₂ ↦ semiDiscrete_conserved_on_convex (convex_Ioo a b) hh hsol ht₁ ht₂

end Conservation

/-! ### Autonomous ODE formulation, local existence, non-vacuity, and counterexample -/

section LocalWellPosedness

/-- Autonomous ODE right-hand side for the semi-discrete R2CH system on
`(ZMod M → ℝ) × (ZMod M → ℝ)`, inverting the symmetric positive-definite matrix
`momentumMatrix M h`. -/
noncomputable def semiDiscreteOdeRhs (M : ℕ) [NeZero M] (σ A μ Ω h : ℝ)
    (y : (ZMod M → ℝ) × (ZMod M → ℝ)) : (ZMod M → ℝ) × (ZMod M → ℝ) :=
  let u := (momentumMatrix M h)⁻¹ *ᵥ y.1
  (r2chSpatialRhs σ A μ Ω h u y.1 y.2, fun i ↦ -densityDiv h u y.2 i)

theorem semiDiscreteOdeRhs_def (M : ℕ) [NeZero M] (σ A μ Ω h : ℝ) :
    semiDiscreteOdeRhs M σ A μ Ω h = fun y ↦
      let u := (momentumMatrix M h)⁻¹ *ᵥ y.1
      (r2chSpatialRhs σ A μ Ω h u y.1 y.2, fun i ↦ -densityDiv h u y.2 i) := by rfl

@[simp]
theorem semiDiscreteOdeRhs_apply (M : ℕ) [NeZero M] (σ A μ Ω h : ℝ)
    (y : (ZMod M → ℝ) × (ZMod M → ℝ)) :
    semiDiscreteOdeRhs M σ A μ Ω h y =
      let u := (momentumMatrix M h)⁻¹ *ᵥ y.1
      (r2chSpatialRhs σ A μ Ω h u y.1 y.2, fun i ↦ -densityDiv h u y.2 i) := by rfl

private theorem contDiff_densityFlux_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} {U R : E → ZMod M → ℝ} {n : WithTop ℕ∞}
    (hU : ∀ k : ZMod M, ContDiff ℝ n (fun y ↦ U y k))
    (hR : ∀ k : ZMod M, ContDiff ℝ n (fun y ↦ R y k)) (i : ZMod M) :
    ContDiff ℝ n (fun y ↦ densityFlux (U y) (R y) i) := by
  simp_rw [densityFlux_apply]
  exact ((hU (i + 1)).add (hU i)).mul ((hR (i + 1)).add (hR i))

private theorem contDiff_densityDiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (h : ℝ) {U R : E → ZMod M → ℝ} {n : WithTop ℕ∞}
    (hU : ∀ k : ZMod M, ContDiff ℝ n (fun y ↦ U y k))
    (hR : ∀ k : ZMod M, ContDiff ℝ n (fun y ↦ R y k)) (i : ZMod M) :
    ContDiff ℝ n (fun y ↦ densityDiv h (U y) (R y) i) := by
  simp_rw [densityDiv_apply]
  exact ((contDiff_densityFlux_comp hU hR i).sub
    (contDiff_densityFlux_comp hU hR (i - 1))).div_const (4 * h)

private theorem contDiff_thirdDiff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (h : ℝ) {U : E → ZMod M → ℝ} {n : WithTop ℕ∞}
    (hU : ∀ k : ZMod M, ContDiff ℝ n (fun y ↦ U y k)) (i : ZMod M) :
    ContDiff ℝ n (fun y ↦ thirdDiff h (U y) i) := by
  simp_rw [thirdDiff_apply]
  exact ((((hU (i + 2)).sub (contDiff_const.mul (hU (i + 1)))).add
    (contDiff_const.mul (hU (i - 1)))).sub (hU (i - 2))).div_const (2 * h ^ 3)

private theorem contDiff_momentumAdv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (h : ℝ) {U m : E → ZMod M → ℝ} {n : WithTop ℕ∞}
    (hU : ∀ k : ZMod M, ContDiff ℝ n (fun y ↦ U y k))
    (hm : ∀ k : ZMod M, ContDiff ℝ n (fun y ↦ m y k)) (i : ZMod M) :
    ContDiff ℝ n (fun y ↦ momentumAdv h (U y) (m y) i) := by
  simp_rw [momentumAdv_apply]
  exact ((((hm (i + 1)).mul (hU (i + 1))).sub ((hm (i - 1)).mul (hU (i - 1)))).add
    ((hm i).mul ((hU (i + 1)).sub (hU (i - 1))))).div_const (2 * h)

/-- The autonomous semi-discrete vector field `semiDiscreteOdeRhs` is smooth (`C^∞`). -/
theorem contDiff_semiDiscreteOdeRhs (M : ℕ) [NeZero M] (σ A μ Ω h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (semiDiscreteOdeRhs M σ A μ Ω h) := by
  have heq : semiDiscreteOdeRhs M σ A μ Ω h = fun y ↦
      (r2chSpatialRhs σ A μ Ω h ((momentumMatrix M h)⁻¹ *ᵥ y.1) y.1 y.2,
        fun i ↦ -densityDiv h ((momentumMatrix M h)⁻¹ *ᵥ y.1) y.2 i) := by
    funext y
    exact semiDiscreteOdeRhs_apply M σ A μ Ω h y
  rw [heq]
  have hm : ∀ k : ZMod M, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : (ZMod M → ℝ) × (ZMod M → ℝ) ↦ y.1 k) := fun k ↦
    (contDiff_apply ℝ (fun _ : ZMod M ↦ ℝ) k).comp contDiff_fst
  have hr : ∀ k : ZMod M, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : (ZMod M → ℝ) × (ZMod M → ℝ) ↦ y.2 k) := fun k ↦
    (contDiff_apply ℝ (fun _ : ZMod M ↦ ℝ) k).comp contDiff_snd
  have hu : ∀ k : ZMod M, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : (ZMod M → ℝ) × (ZMod M → ℝ) ↦ ((momentumMatrix M h)⁻¹ *ᵥ y.1) k) := by
    intro k
    have hmul : (fun y : (ZMod M → ℝ) × (ZMod M → ℝ) ↦ ((momentumMatrix M h)⁻¹ *ᵥ y.1) k) =
        fun y ↦ ∑ j : ZMod M, (momentumMatrix M h)⁻¹ k j * y.1 j := by
      funext y
      simp only [mulVec, dotProduct]
    rw [hmul]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hm j)
  refine ContDiff.prodMk (contDiff_pi' fun i ↦ ?_) (contDiff_pi' fun i ↦ ?_)
  · simp_rw [r2chSpatialRhs_apply]
    have h1 := (contDiff_const (c := -σ)).mul (contDiff_momentumAdv_comp h hu hm i)
    have h2 := (contDiff_const (c := 3 * (1 - σ) / (4 * h))).mul
      (((hu (i + 1)).pow 2).sub ((hu (i - 1)).pow 2))
    have h3 := (contDiff_const (c := A / (2 * h))).mul ((hu (i + 1)).sub (hu (i - 1)))
    have h4 := (contDiff_const (c := μ)).mul (contDiff_thirdDiff_comp h hu i)
    have h5 := (contDiff_const (c := (1 - 2 * Ω * A) / (4 * h))).mul
      (((hr (i + 1)).pow 2).sub ((hr (i - 1)).pow 2))
    have h6 := ((contDiff_const (c := Ω / (2 * h))).mul (hr i)).mul
      ((contDiff_densityFlux_comp hu hr i).sub (contDiff_densityFlux_comp hu hr (i - 1)))
    exact ((((h1.sub h2).add h3).sub h4).sub h5).add h6
  · exact (contDiff_densityDiv_comp h hu hr i).neg

/-- Local existence of solutions to the semi-discrete R2CH scheme for any initial data
`(u₀, ρ₀)` on `ZMod M`, via Picard-Lindelöf applied to `semiDiscreteOdeRhs`. -/
theorem exists_local_semiDiscreteR2CH {M : ℕ} [NeZero M] (σ A μ Ω h : ℝ)
    (_hh : h ≠ 0) (u₀ ρ₀ : ZMod M → ℝ) :
    ∃ (δ : ℝ) (u ρ : ℝ → ZMod M → ℝ),
      0 < δ ∧
      u 0 = u₀ ∧
      ρ 0 = ρ₀ ∧
      (∀ i : ZMod M, ContinuousOn (fun t ↦ u t i) (Set.Ioo (-δ) δ)) ∧
      (∀ i : ZMod M, ContinuousOn (fun t ↦ ρ t i) (Set.Ioo (-δ) δ)) ∧
      IsSemiDiscreteR2CH σ A μ Ω h (Set.Ioo (-δ) δ) u ρ := by
  have hc1 : ContDiffAt ℝ 1 (semiDiscreteOdeRhs M σ A μ Ω h) (momentumOp h u₀, ρ₀) :=
    ((contDiff_semiDiscreteOdeRhs M σ A μ Ω h).of_le (by simp)).contDiffAt
  obtain ⟨α, hα0, δ, hδ, hode⟩ :=
    hc1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let u : ℝ → ZMod M → ℝ := fun τ ↦ (momentumMatrix M h)⁻¹ *ᵥ (α τ).1
  let ρ : ℝ → ZMod M → ℝ := fun τ ↦ (α τ).2
  have hm_deriv : ∀ t ∈ Set.Ioo (-δ) δ, ∀ i : ZMod M,
      HasDerivAt (fun τ ↦ (α τ).1 i)
        (r2chSpatialRhs σ A μ Ω h (u t) (α t).1 (ρ t) i) t := by
    intro t ht i
    have ht' : t ∈ Set.Ioo ((0 : ℝ) - δ) (0 + δ) := by simpa using ht
    have hfst := (hode t ht').fst
    rw [semiDiscreteOdeRhs_apply] at hfst
    exact hasDerivAt_pi.mp hfst i
  have hρ_deriv : ∀ t ∈ Set.Ioo (-δ) δ, ∀ i : ZMod M,
      HasDerivAt (fun τ ↦ ρ τ i) (-densityDiv h (u t) (ρ t) i) t := by
    intro t ht i
    have ht' : t ∈ Set.Ioo ((0 : ℝ) - δ) (0 + δ) := by simpa using ht
    have hsnd := (hode t ht').snd
    rw [semiDiscreteOdeRhs_apply] at hsnd
    exact hasDerivAt_pi.mp hsnd i
  have hu_diff : ∀ t ∈ Set.Ioo (-δ) δ, ∀ i : ZMod M,
      DifferentiableAt ℝ (fun τ ↦ u τ i) t := by
    intro t ht i
    have heq : (fun τ ↦ u τ i) =
        fun τ ↦ ∑ j : ZMod M, (momentumMatrix M h)⁻¹ i j * (α τ).1 j := by
      funext τ
      simp only [u, mulVec, dotProduct]
    rw [heq]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (hm_deriv t ht j).differentiableAt.const_mul ((momentumMatrix M h)⁻¹ i j)
  have hm_eq : ∀ τ, momentumOp h (u τ) = (α τ).1 := fun τ ↦
    momentumOp_inv_momentumMatrix_mulVec h (α τ).1
  refine ⟨δ, u, ρ, hδ, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [u, hα0, inv_momentumMatrix_mulVec_momentumOp]
  · simp only [ρ, hα0]
  · exact fun i t ht ↦ (hu_diff t ht i).continuousAt.continuousWithinAt
  · exact fun i t ht ↦ (hρ_deriv t ht i).differentiableAt.continuousAt.continuousWithinAt
  · rw [isSemiDiscreteR2CH_iff]
    intro t ht i
    refine ⟨hu_diff t ht i, (hρ_deriv t ht i).differentiableAt, ?_, ?_⟩
    · have hm_dt : deriv (fun τ ↦ momentumOp h (u τ) i) t =
          r2chSpatialRhs σ A μ Ω h (u t) (momentumOp h (u t)) (ρ t) i := by
        simp_rw [hm_eq]
        exact (hm_deriv t ht i).deriv
      rw [hm_dt, r2chSpatialRhs_apply]
      ring
    · rw [(hρ_deriv t ht i).deriv]
      ring

/-- Non-constant local solution with strictly positive density: for `M = 5`, `h = 1`, `σ = 1`,
`Ω = 0`, and any `A, μ : ℝ`, there exists a solution with `u 0 0 ≠ u 0 2` and `ρ > 0` satisfying
the semi-discrete R2CH scheme and all three conservation laws on `(-δ, δ)`. -/
theorem exists_nonconstant_semiDiscrete_conserved (A μ : ℝ) :
    ∃ (δ : ℝ) (u ρ : ℝ → ZMod 5 → ℝ),
      0 < δ ∧
      u 0 0 ≠ u 0 2 ∧
      (∀ t ∈ Set.Ioo (-δ) δ, ∀ i : ZMod 5, 0 < ρ t i) ∧
      IsSemiDiscreteR2CH 1 A μ 0 1 (Set.Ioo (-δ) δ) u ρ ∧
      (∀ t ∈ Set.Ioo (-δ) δ,
        HasDerivAt (semiDiscreteMass ρ) 0 t ∧
        HasDerivAt (semiDiscreteMomentum 0 u ρ) 0 t ∧
        HasDerivAt (semiDiscreteEnergy 1 A 0 u ρ) 0 t) ∧
      (∀ t ∈ Set.Ioo (-δ) δ,
        semiDiscreteMass ρ t = semiDiscreteMass ρ 0 ∧
        semiDiscreteMomentum 0 u ρ t = semiDiscreteMomentum 0 u ρ 0 ∧
        semiDiscreteEnergy 1 A 0 u ρ t = semiDiscreteEnergy 1 A 0 u ρ 0) := by
  let u₀ : ZMod 5 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ρ₀ : ZMod 5 → ℝ := fun i ↦ if i = 0 then 2 else 1
  obtain ⟨δ₀, u, ρ, hδ₀, hu0, hρ0, _, _, hsol₀⟩ :=
    exists_local_semiDiscreteR2CH (M := 5) 1 A μ 0 1 one_ne_zero u₀ ρ₀
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
  have hpos_event : ∀ᶠ t in nhds (0 : ℝ), ∀ i : ZMod 5, 0 < ρ t i := by
    rw [Filter.eventually_all]
    intro i
    have hcont : ContinuousAt (fun t ↦ ρ t i) 0 :=
      ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol₀ 0 h0_mem i).2.1.continuousAt
    have hρ0_pos : 0 < ρ 0 i := by
      rw [hρ0]
      dsimp only [ρ₀]
      split_ifs <;> norm_num
    exact hcont.eventually (isOpen_Ioi.mem_nhds hρ0_pos)
  obtain ⟨δ₁, hδ₁, hpos_ball⟩ := Metric.eventually_nhds_iff.mp hpos_event
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hsub₀ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₀) δ₀ :=
    Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsol : IsSemiDiscreteR2CH 1 A μ 0 1 (Set.Ioo (-δ) δ) u ρ := fun t ht i ↦
    hsol₀ t (hsub₀ ht) i
  refine ⟨δ, u, ρ, hδ, ?_, ?_, hsol, ?_, ?_⟩
  · rw [hu0]
    dsimp only [u₀]
    have h02 : ((2 : ZMod 5) = 0) ↔ False := by decide
    simp [h02]
  · intro t ht i
    apply hpos_ball
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  · exact fun t ht ↦ theorem2_1_repaired one_ne_zero hsol ht
  · exact fun t ht ↦ semiDiscrete_conserved_on_Ioo one_ne_zero hsol t ht 0
      ⟨neg_lt_zero.mpr hδ, hδ⟩

/-- Explicit non-zero rotational energy-balance residual on `ZMod 5` with `Ω = 1 / 10` and
`h = 1`. -/
theorem omegaEnergyResidual_counterexample :
    omegaEnergyResidual (1 / 10) 1
      (fun i : ZMod 5 ↦ if i = 0 then 1 else if i = 1 then 2 else 0)
      (fun i : ZMod 5 ↦ if i = 0 then 2 else 1) = 1 / 10 := by
  let u₀ : ZMod 5 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0
  let ρ₀ : ZMod 5 → ℝ := fun i ↦ if i = 0 then 2 else 1
  change omegaEnergyResidual (1 / 10) 1 u₀ ρ₀ = 1 / 10
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [omegaEnergyResidual_def, huniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp_rw [densityFlux_apply, u₀, ρ₀]
  have h0 : (0 : ZMod 5) + 1 = 1 := by decide
  have h1 : (1 : ZMod 5) + 1 = 2 := by decide
  have h2 : (2 : ZMod 5) + 1 = 3 := by decide
  have h3 : (3 : ZMod 5) + 1 = 4 := by decide
  have h4 : (4 : ZMod 5) + 1 = 0 := by decide
  have hm0 : (0 : ZMod 5) - 1 = 4 := by decide
  have hm1 : (1 : ZMod 5) - 1 = 0 := by decide
  have hm2 : (2 : ZMod 5) - 1 = 1 := by decide
  have hm3 : (3 : ZMod 5) - 1 = 2 := by decide
  have hm4 : (4 : ZMod 5) - 1 = 3 := by decide
  have hne10 : (1 : ZMod 5) ≠ 0 := by decide
  have hne20 : (2 : ZMod 5) ≠ 0 := by decide
  have hne21 : (2 : ZMod 5) ≠ 1 := by decide
  have hne30 : (3 : ZMod 5) ≠ 0 := by decide
  have hne31 : (3 : ZMod 5) ≠ 1 := by decide
  have hne40 : (4 : ZMod 5) ≠ 0 := by decide
  have hne41 : (4 : ZMod 5) ≠ 1 := by decide
  rw [hm0, hm1, hm2, hm3, hm4, h0, h1, h2, h3, h4]
  simp [hne10, hne20, hne21, hne30, hne31, hne40, hne41]
  norm_num

/-- Counterexample to semi-discrete energy conservation when $\Omega \neq 0$: even with
$\sigma = 1$, $A = 0$, $\mu = 0$, $h = 1 > 0$, $\Omega = 1 / 10 \in [0, 1 / 4)$, and strictly
positive density $\rho > 0$ on `ZMod 5`, there exists a genuine $C^1$ local solution whose
semi-discrete energy is not conserved (`E'(0) = 1 / 10 ≠ 0` and `E(t) ≠ E(0)` on `(-δ, δ)`). -/
theorem semiDiscrete_energy_not_conserved_of_omega_ne_zero :
    ∃ (δ : ℝ) (u ρ : ℝ → ZMod 5 → ℝ),
      0 < δ ∧
      IsSemiDiscreteR2CH 1 0 0 (1 / 10) 1 (Set.Ioo (-δ) δ) u ρ ∧
      (∀ t ∈ Set.Ioo (-δ) δ, ∀ i : ZMod 5, 0 < ρ t i) ∧
      deriv (semiDiscreteEnergy 1 0 (1 / 10) u ρ) 0 = 1 / 10 ∧
      deriv (semiDiscreteEnergy 1 0 (1 / 10) u ρ) 0 ≠ 0 ∧
      ∃ t ∈ Set.Ioo (-δ) δ,
        semiDiscreteEnergy 1 0 (1 / 10) u ρ t ≠ semiDiscreteEnergy 1 0 (1 / 10) u ρ 0 := by
  let u₀ : ZMod 5 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0
  let ρ₀ : ZMod 5 → ℝ := fun i ↦ if i = 0 then 2 else 1
  obtain ⟨δ₀, u, ρ, hδ₀, hu0, hρ0, _, _, hsol₀⟩ :=
    exists_local_semiDiscreteR2CH (M := 5) 1 0 0 (1 / 10) 1 one_ne_zero u₀ ρ₀
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
  have hpos_event : ∀ᶠ t in nhds (0 : ℝ), ∀ i : ZMod 5, 0 < ρ t i := by
    rw [Filter.eventually_all]
    intro i
    have hcont : ContinuousAt (fun t ↦ ρ t i) 0 :=
      ((isSemiDiscreteR2CH_iff _ _ _ _ _ _ _ _).mp hsol₀ 0 h0_mem i).2.1.continuousAt
    have hρ0_pos : 0 < ρ 0 i := by
      rw [hρ0]
      dsimp only [ρ₀]
      split_ifs <;> norm_num
    exact hcont.eventually (isOpen_Ioi.mem_nhds hρ0_pos)
  obtain ⟨δ₁, hδ₁, hpos_ball⟩ := Metric.eventually_nhds_iff.mp hpos_event
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hsub₀ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₀) δ₀ :=
    Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsol : IsSemiDiscreteR2CH 1 0 0 (1 / 10) 1 (Set.Ioo (-δ) δ) u ρ := fun t ht i ↦
    hsol₀ t (hsub₀ ht) i
  have h0_sub : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hd_zero : deriv (semiDiscreteEnergy 1 0 (1 / 10) u ρ) 0 = 1 / 10 := by
    have hd := (hasDerivAt_semiDiscreteEnergy one_ne_zero hsol h0_sub).deriv
    rw [sigmaEnergyResidual_one, zero_add, hu0, hρ0] at hd
    rw [hd, omegaEnergyResidual_counterexample]
  have hd_ne : deriv (semiDiscreteEnergy 1 0 (1 / 10) u ρ) 0 ≠ 0 := by
    rw [hd_zero]
    norm_num
  have hnot_const : ∃ t ∈ Set.Ioo (-δ) δ,
      semiDiscreteEnergy 1 0 (1 / 10) u ρ t ≠ semiDiscreteEnergy 1 0 (1 / 10) u ρ 0 := by
    by_contra hconst
    push Not at hconst
    have hev : semiDiscreteEnergy 1 0 (1 / 10) u ρ =ᶠ[nhds 0]
        fun _ ↦ semiDiscreteEnergy 1 0 (1 / 10) u ρ 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_sub) hconst
    have hd0 : deriv (semiDiscreteEnergy 1 0 (1 / 10) u ρ) 0 = 0 := by
      rw [hev.deriv_eq, deriv_const]
    exact hd_ne hd0
  refine ⟨δ, u, ρ, hδ, hsol, ?_, hd_zero, hd_ne, hnot_const⟩
  intro t ht i
  apply hpos_ball
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
    lt_of_lt_of_le ht.2 (min_le_right _ _)⟩

/-- Rotational counterexample packaged with $\Omega \in [0, 1 / 4)$ matching the standing
parameter hypothesis of the R2CH system. -/
theorem semiDiscrete_energy_not_conserved_in_Ico :
    ∃ Ω ∈ Set.Ico (0 : ℝ) (1 / 4), ∃ (δ : ℝ) (u ρ : ℝ → ZMod 5 → ℝ),
      0 < δ ∧
      IsSemiDiscreteR2CH 1 0 0 Ω 1 (Set.Ioo (-δ) δ) u ρ ∧
      (∀ t ∈ Set.Ioo (-δ) δ, ∀ i : ZMod 5, 0 < ρ t i) ∧
      deriv (semiDiscreteEnergy 1 0 Ω u ρ) 0 ≠ 0 ∧
      ∃ t ∈ Set.Ioo (-δ) δ,
        semiDiscreteEnergy 1 0 Ω u ρ t ≠ semiDiscreteEnergy 1 0 Ω u ρ 0 := by
  obtain ⟨δ, u, ρ, hδ, hsol, hpos, _, hd_ne, hnot_const⟩ :=
    semiDiscrete_energy_not_conserved_of_omega_ne_zero
  exact ⟨1 / 10, ⟨by norm_num, by norm_num⟩, δ, u, ρ, hδ, hsol, hpos, hd_ne, hnot_const⟩

end LocalWellPosedness

end

end Papers.arxiv_2304_05679
