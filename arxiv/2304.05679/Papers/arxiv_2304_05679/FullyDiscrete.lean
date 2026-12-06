module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yan, Jiwei Zhang, Qifeng Zhang, "Fully
   Conservative Difference Schemes for the Rotation-Two-Component Camassa-Holm System with
   Smooth/Nonsmooth Initial Data", arXiv:2304.05679 (v1), https://arxiv.org/abs/2304.05679v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2304_05679.DiscreteOps

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Fully Discrete Conservative Difference Scheme, Reduced System, and Benchmark Properties

This module formalizes the fully discrete implicit midpoint finite-difference scheme for the
periodic rotation-two-component Camassa-Holm (R2CH) system on `ZMod M` (`[NeZero M]`), its
discrete conservation laws (exact conservation of mass $I_1$ and momentum $I_2$, exact energy
balance with residuals `sigmaEnergyResidual` and `omegaEnergyResidual`, and the repaired
conservative regime $\sigma = 1, \Omega = 0$), the reduced $\mathbf{B}^{-1}$ formulation and
fixed-point extrapolation soundness, the threshold-based local numerical viscosity, and the
analytical properties of initial data in the benchmark problems.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsFullyDiscreteStep`, `IsFullyDiscreteTrajectory`, `momentumOp_next_eq`,
  `fullyDiscrete_u_star_eq_midpoint`, `fullyDiscrete_rho_star_eq_midpoint`,
  `centralDiff_star_eq_midpoint`:
  the fully discrete implicit midpoint scheme, midpoint identities, and trajectory predicate.
* `fullyDiscrete_density_step`, `fullyDiscrete_momentum_step`,
  `fullyDiscrete_sum_u_diff_div_tau`, `fullyDiscrete_sum_rho_sq_diff_div_tau`:
  one-step discrete difference identities.
* `fullyDiscrete_mass_conserved`, `fullyDiscrete_momentum_conserved`,
  `fullyDiscrete_energy_diff_div_tau`, `fullyDiscrete_energy_conserved`,
  `theorem3_1_repaired`, `theorem3_1_trajectory_repaired`:
  discrete mass and momentum conservation, exact energy step balance, and repaired energy
  conservation.
* `fullyDiscrete_energy_not_conserved_of_omega_ne_zero`,
  `exists_nonconstant_fullyDiscreteStep_conserved`:
  genuine five-point periodic counterexample when $\Omega \neq 0$ and non-vacuity witness for
  the repaired regime $\sigma = 1, \Omega = 0$.
* `IsReducedBInvStep`, `isFullyDiscreteStep_iff_reducedBInvStep`,
  `isReducedBInvStep_iff_fullyDiscreteStep`, `algorithm1_extrapolation_sound`:
  equivalent $\mathbf{B}^{-1}$ formulation and soundness of fixed-point extrapolation.
* `viscIndicator`, `localViscosity`, `localViscosity_eq_zero_of_smooth`,
  `sum_localViscosity_eq_zero_of_le_zero`, `sum_mul_localViscosity_nonpos_of_le_zero`,
  `sum_mul_localViscosity_le_zero_of_le_zero`, `exists_sum_localViscosity_ne_zero_of_pos`,
  `exists_sum_mul_localViscosity_pos_of_pos`:
  threshold-based local numerical viscosity, global-viscosity ($\varepsilon \le 0$) conservation
  and dissipation estimates, and positive-threshold ($\varepsilon > 0$) counterexamples.
* `discreteMomentum_zero_of_odd`, `discreteMomentum_pos_of_zero_vel_pos_omega`,
  `discreteThirdInvariant_eq_zero_of_odd_even`, `discreteThirdInvariant_zero_vel`,
  `exam54InitialVelocity`, `exam54InitialVelocity_antisymm`,
  `not_continuousAt_exam54InitialVelocity_quarter`,
  `not_continuousAt_exam54InitialVelocity_three_quarters`:
  symmetry, positivity, third-order invariant vanishing, and piecewise smooth initial velocity
  discontinuities.

## Source correspondence

* `arXiv:2304.05679v1` (`template.tex`):
  * Section 3 (Eqs. (3.1)–(3.4), lines 257–267; Eqs. (3.5)–(3.7), lines 270–274; Theorem 3.1,
    lines 276–281; Eqs. (3.8)–(3.11), lines 284–325): fully discrete implicit midpoint scheme and
    conservation laws.
  * Section 4 (Eqs. (4.1)–(4.3), lines 364–374; Algorithm 1, lines 392–403; Remark 4.1 on local
    numerical viscosity, lines 405–429): $\mathbf{B}^{-1}$ formulation, extrapolation step, and
    threshold viscosity.
  * Section 5 (Example 5.1, lines 446–451; Example 5.4, lines 796–806; Example 5.5,
    lines 858–867; Section 5.3 Eq. (5.1), lines 978–980): momentum vanishing/positivity,
    third-order discrete quantity $H^0 = 0$, and antisymmetry and jump discontinuities of
    peakon-antipeakon data.

## Formalization Notes

* For $\sigma = 1$ and $\Omega \neq 0$, the exact energy step balance
  `fullyDiscrete_energy_diff_div_tau` retains `omegaEnergyResidual`, which does not vanish in
  general, as witnessed by `fullyDiscrete_energy_not_conserved_of_omega_ne_zero`; see
  `README.md#formalization-notes`.
* The zero-sum and negative-semidefinite pairing identities `sum_localViscosity_eq_zero_of_le_zero`
  and `sum_mul_localViscosity_nonpos_of_le_zero` restrict to $\varepsilon \le 0$ (global
  viscosity, where `viscIndicator = 1`), since strictly positive thresholds $\varepsilon > 0$
  break both properties in general (`exists_sum_localViscosity_ne_zero_of_pos`,
  `exists_sum_mul_localViscosity_pos_of_pos`).
-/

namespace Papers.arxiv_2304_05679

open Matrix

public section

/-! ### Fully discrete implicit midpoint scheme -/

section MidpointScheme

variable {M : ℕ}

/-- One step of the fully discrete implicit midpoint finite-difference scheme from time level
`(u_n, ρ_n)` through midpoint `(u_star, ρ_star)` to `(u_next, ρ_next)` on `ZMod M`. -/
def IsFullyDiscreteStep (σ A μ Ω h τ : ℝ)
    (u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ) : Prop :=
  (∀ i : ZMod M,
    (momentumOp h u_star i - momentumOp h u_n i) / (τ / 2) +
      σ * momentumAdv h u_star (momentumOp h u_star) i =
    -3 * (1 - σ) / (4 * h) * (u_star (i + 1) ^ 2 - u_star (i - 1) ^ 2) +
      A / (2 * h) * (u_star (i + 1) - u_star (i - 1)) -
      μ * thirdDiff h u_star i -
      (1 - 2 * Ω * A) / (4 * h) * (ρ_star (i + 1) ^ 2 - ρ_star (i - 1) ^ 2) +
      Ω / (2 * h) * ρ_star i *
        (densityFlux u_star ρ_star i - densityFlux u_star ρ_star (i - 1))) ∧
  (∀ i : ZMod M,
    (ρ_star i - ρ_n i) / (τ / 2) + densityDiv h u_star ρ_star i = 0) ∧
  (∀ i : ZMod M, u_next i = 2 * u_star i - u_n i) ∧
  (∀ i : ZMod M, ρ_next i = 2 * ρ_star i - ρ_n i)

theorem isFullyDiscreteStep_def (σ A μ Ω h τ : ℝ)
    (u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ) :
    IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next =
      ((∀ i : ZMod M,
        (momentumOp h u_star i - momentumOp h u_n i) / (τ / 2) +
          σ * momentumAdv h u_star (momentumOp h u_star) i =
        -3 * (1 - σ) / (4 * h) * (u_star (i + 1) ^ 2 - u_star (i - 1) ^ 2) +
          A / (2 * h) * (u_star (i + 1) - u_star (i - 1)) -
          μ * thirdDiff h u_star i -
          (1 - 2 * Ω * A) / (4 * h) * (ρ_star (i + 1) ^ 2 - ρ_star (i - 1) ^ 2) +
          Ω / (2 * h) * ρ_star i *
            (densityFlux u_star ρ_star i - densityFlux u_star ρ_star (i - 1))) ∧
      (∀ i : ZMod M,
        (ρ_star i - ρ_n i) / (τ / 2) + densityDiv h u_star ρ_star i = 0) ∧
      (∀ i : ZMod M, u_next i = 2 * u_star i - u_n i) ∧
      (∀ i : ZMod M, ρ_next i = 2 * ρ_star i - ρ_n i)) := by rfl

@[simp]
theorem isFullyDiscreteStep_iff (σ A μ Ω h τ : ℝ)
    (u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ) :
    IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next ↔
      (∀ i : ZMod M,
        (momentumOp h u_star i - momentumOp h u_n i) / (τ / 2) +
          σ * momentumAdv h u_star (momentumOp h u_star) i =
        -3 * (1 - σ) / (4 * h) * (u_star (i + 1) ^ 2 - u_star (i - 1) ^ 2) +
          A / (2 * h) * (u_star (i + 1) - u_star (i - 1)) -
          μ * thirdDiff h u_star i -
          (1 - 2 * Ω * A) / (4 * h) * (ρ_star (i + 1) ^ 2 - ρ_star (i - 1) ^ 2) +
          Ω / (2 * h) * ρ_star i *
            (densityFlux u_star ρ_star i - densityFlux u_star ρ_star (i - 1))) ∧
      (∀ i : ZMod M,
        (ρ_star i - ρ_n i) / (τ / 2) + densityDiv h u_star ρ_star i = 0) ∧
      (∀ i : ZMod M, u_next i = 2 * u_star i - u_n i) ∧
      (∀ i : ZMod M, ρ_next i = 2 * ρ_star i - ρ_n i) := by rfl

/-- Multi-step trajectory predicate for `N` consecutive steps of the fully discrete scheme. -/
def IsFullyDiscreteTrajectory (σ A μ Ω h τ : ℝ) (N : ℕ)
    (u ρ : ℕ → ZMod M → ℝ) : Prop :=
  ∀ n < N, ∃ u_star ρ_star,
    IsFullyDiscreteStep σ A μ Ω h τ (u n) (ρ n) u_star ρ_star (u (n + 1)) (ρ (n + 1))

theorem isFullyDiscreteTrajectory_def (σ A μ Ω h τ : ℝ) (N : ℕ)
    (u ρ : ℕ → ZMod M → ℝ) :
    IsFullyDiscreteTrajectory σ A μ Ω h τ N u ρ =
      (∀ n < N, ∃ u_star ρ_star,
        IsFullyDiscreteStep σ A μ Ω h τ (u n) (ρ n) u_star ρ_star (u (n + 1)) (ρ (n + 1))) := by
  rfl

@[simp]
theorem isFullyDiscreteTrajectory_iff (σ A μ Ω h τ : ℝ) (N : ℕ)
    (u ρ : ℕ → ZMod M → ℝ) :
    IsFullyDiscreteTrajectory σ A μ Ω h τ N u ρ ↔
      ∀ n < N, ∃ u_star ρ_star,
        IsFullyDiscreteStep σ A μ Ω h τ (u n) (ρ n) u_star ρ_star (u (n + 1)) (ρ (n + 1)) := by
  rfl

/-- Extrapolation linearity for the discrete momentum: if $u^{n+1} = 2u^* - u^n$, then
$m^{n+1} = 2m^* - m^n$. -/
theorem momentumOp_next_eq (h : ℝ) {u_n u_star u_next : ZMod M → ℝ}
    (hu : ∀ i : ZMod M, u_next i = 2 * u_star i - u_n i) (i : ZMod M) :
    momentumOp h u_next i = 2 * momentumOp h u_star i - momentumOp h u_n i := by
  have hfun : u_next = fun j ↦ 2 * u_star j - u_n j := funext hu
  rw [hfun, momentumOp_sub, momentumOp_smul]

private theorem u_star_eq_midpoint {u_n u_star u_next : ZMod M → ℝ}
    (hu : ∀ i : ZMod M, u_next i = 2 * u_star i - u_n i) (i : ZMod M) :
    u_star i = (u_next i + u_n i) / 2 := by
  linarith [hu i]

/-- Midpoint identity for velocity in a fully discrete step:
$u^*_i = (u^{n+1}_i + u^n_i) / 2$. -/
theorem fullyDiscrete_u_star_eq_midpoint {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (i : ZMod M) :
    u_star i = (u_next i + u_n i) / 2 := by
  rcases (isFullyDiscreteStep_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hstep with ⟨_, _, hu, _⟩
  exact u_star_eq_midpoint hu i

/-- Midpoint identity for height in a fully discrete step:
$\rho^*_i = (\rho^{n+1}_i + \rho^n_i) / 2$. -/
theorem fullyDiscrete_rho_star_eq_midpoint {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (i : ZMod M) :
    ρ_star i = (ρ_next i + ρ_n i) / 2 := by
  rcases (isFullyDiscreteStep_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hstep with ⟨_, _, _, hρ⟩
  exact u_star_eq_midpoint hρ i

/-- Midpoint identity for the centered difference:
$(D_1 u^*)_i = ((D_1 u^{n+1})_i + (D_1 u^n)_i) / 2$. -/
theorem centralDiff_star_eq_midpoint (h : ℝ) {u_n u_star u_next : ZMod M → ℝ}
    (hu : ∀ i : ZMod M, u_next i = 2 * u_star i - u_n i) (i : ZMod M) :
    centralDiff h u_star i = (centralDiff h u_next i + centralDiff h u_n i) / 2 := by
  have hfun : u_next = fun j ↦ 2 * u_star j - u_n j := funext hu
  rw [hfun, centralDiff_sub, centralDiff_smul]
  ring

end MidpointScheme

/-! ### Step identities and discrete conservation laws -/

section ConservationLaws

variable {M : ℕ}

/-- One-step density evolution identity
$(\rho^{n+1}_i - \rho^n_i)/\tau + \mathrm{densityDiv}_i = 0$. -/
theorem fullyDiscrete_density_step {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (_hh : h ≠ 0) (hτ : τ ≠ 0) (i : ZMod M) :
    (ρ_next i - ρ_n i) / τ + densityDiv h u_star ρ_star i = 0 := by
  rcases (isFullyDiscreteStep_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hstep with ⟨_, hρ, _, hρ_next⟩
  have hstep_ρ := hρ i
  have hdiff : ρ_next i - ρ_n i = 2 * (ρ_star i - ρ_n i) := by linarith [hρ_next i]
  rw [hdiff]
  have hdiv : 2 * (ρ_star i - ρ_n i) / τ = (ρ_star i - ρ_n i) / (τ / 2) := by
    field_simp [hτ]
  rw [hdiv]
  exact hstep_ρ

/-- One-step momentum evolution identity
$(m^{n+1}_i - m^n_i)/\tau = \mathrm{r2chSpatialRhs}_i$. -/
theorem fullyDiscrete_momentum_step {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (_hh : h ≠ 0) (hτ : τ ≠ 0) (i : ZMod M) :
    (momentumOp h u_next i - momentumOp h u_n i) / τ =
      r2chSpatialRhs σ A μ Ω h u_star (momentumOp h u_star) ρ_star i := by
  rcases (isFullyDiscreteStep_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hstep with
    ⟨hm, _, hu_next, _⟩
  have hm_next := momentumOp_next_eq h hu_next i
  have hdiff : momentumOp h u_next i - momentumOp h u_n i =
      2 * (momentumOp h u_star i - momentumOp h u_n i) := by linarith
  rw [hdiff]
  have hdiv : 2 * (momentumOp h u_star i - momentumOp h u_n i) / τ =
      (momentumOp h u_star i - momentumOp h u_n i) / (τ / 2) := by
    field_simp [hτ]
  rw [hdiv]
  have heq : (momentumOp h u_star i - momentumOp h u_n i) / (τ / 2) =
      (-3 * (1 - σ) / (4 * h) * (u_star (i + 1) ^ 2 - u_star (i - 1) ^ 2) +
        A / (2 * h) * (u_star (i + 1) - u_star (i - 1)) -
        μ * thirdDiff h u_star i -
        (1 - 2 * Ω * A) / (4 * h) * (ρ_star (i + 1) ^ 2 - ρ_star (i - 1) ^ 2) +
        Ω / (2 * h) * ρ_star i *
          (densityFlux u_star ρ_star i - densityFlux u_star ρ_star (i - 1))) -
      σ * momentumAdv h u_star (momentumOp h u_star) i :=
    eq_sub_of_add_eq (hm i)
  rw [heq, r2chSpatialRhs_apply]
  ring

variable [NeZero M]

/-- Summed velocity increment identity:
$\sum_i (u^{n+1}_i - u^n_i)/\tau = 2 \Omega \sum_i \rho^*_i \, \mathrm{densityDiv}_i$. -/
theorem fullyDiscrete_sum_u_diff_div_tau {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (hh : h ≠ 0) (hτ : τ ≠ 0) :
    ∑ i : ZMod M, (u_next i - u_n i) / τ =
      2 * Ω * ∑ i : ZMod M, ρ_star i * densityDiv h u_star ρ_star i := by
  calc
    ∑ i : ZMod M, (u_next i - u_n i) / τ
      = (∑ i : ZMod M, u_next i - ∑ i : ZMod M, u_n i) / τ := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib]
    _ = (∑ i : ZMod M, momentumOp h u_next i - ∑ i : ZMod M, momentumOp h u_n i) / τ := by
          rw [sum_momentumOp_eq_sum, sum_momentumOp_eq_sum]
    _ = ∑ i : ZMod M, (momentumOp h u_next i - momentumOp h u_n i) / τ := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
    _ = ∑ i : ZMod M, r2chSpatialRhs σ A μ Ω h u_star (momentumOp h u_star) ρ_star i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact fullyDiscrete_momentum_step hstep hh hτ i
    _ = 2 * Ω * ∑ i : ZMod M, ρ_star i * densityDiv h u_star ρ_star i :=
          sum_r2chSpatialRhs_eq σ A μ Ω h u_star ρ_star

/-- Summed squared-density increment identity:
$\sum_i ((\rho^{n+1}_i)^2 - (\rho^n_i)^2)/\tau = -2 \sum_i \rho^*_i \, \mathrm{densityDiv}_i$. -/
theorem fullyDiscrete_sum_rho_sq_diff_div_tau {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (hh : h ≠ 0) (hτ : τ ≠ 0) :
    ∑ i : ZMod M, (ρ_next i ^ 2 - ρ_n i ^ 2) / τ =
      -2 * ∑ i : ZMod M, ρ_star i * densityDiv h u_star ρ_star i := by
  rcases (isFullyDiscreteStep_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hstep with ⟨_, _, _, hρ_next⟩
  have hterm : ∀ i : ZMod M, (ρ_next i ^ 2 - ρ_n i ^ 2) / τ =
      -2 * (ρ_star i * densityDiv h u_star ρ_star i) := by
    intro i
    have hmid : ρ_star i = (ρ_next i + ρ_n i) / 2 := u_star_eq_midpoint hρ_next i
    have hd := fullyDiscrete_density_step hstep hh hτ i
    have hdd : densityDiv h u_star ρ_star i = -((ρ_next i - ρ_n i) / τ) := by linarith
    rw [hdd, hmid]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Conservation of discrete mass $I_1^{n+1} = I_1^n$ for arbitrary parameters
$(\sigma, A, \mu, \Omega)$. -/
theorem fullyDiscrete_mass_conserved {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (hh : h ≠ 0) (hτ : τ ≠ 0) :
    discreteMass ρ_next = discreteMass ρ_n := by
  have hsum : ∑ i : ZMod M, ((ρ_next i - ρ_n i) / τ + densityDiv h u_star ρ_star i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ fullyDiscrete_density_step hstep hh hτ i
  rw [Finset.sum_add_distrib, sum_densityDiv_eq_zero, add_zero, ← Finset.sum_div,
    Finset.sum_sub_distrib, ← discreteMass_def, ← discreteMass_def] at hsum
  have hdiff : discreteMass ρ_next - discreteMass ρ_n = 0 :=
    (div_eq_zero_iff.mp hsum).resolve_right hτ
  linarith

/-- Conservation of discrete momentum $I_2^{n+1} = I_2^n$ for arbitrary parameters
$(\sigma, A, \mu, \Omega)$. -/
theorem fullyDiscrete_momentum_conserved {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (hh : h ≠ 0) (hτ : τ ≠ 0) :
    discreteMomentum Ω u_next ρ_next = discreteMomentum Ω u_n ρ_n := by
  have hu := fullyDiscrete_sum_u_diff_div_tau hstep hh hτ
  have hρ := fullyDiscrete_sum_rho_sq_diff_div_tau hstep hh hτ
  have hcomb :
      (discreteMomentum Ω u_next ρ_next - discreteMomentum Ω u_n ρ_n) / τ = 0 := by
    calc
      (discreteMomentum Ω u_next ρ_next - discreteMomentum Ω u_n ρ_n) / τ
        = (∑ i : ZMod M, (u_next i + Ω * ρ_next i ^ 2) -
            ∑ i : ZMod M, (u_n i + Ω * ρ_n i ^ 2)) / τ := by
            rw [discreteMomentum_def, discreteMomentum_def]
      _ = ∑ i : ZMod M, (u_next i - u_n i) / τ +
            Ω * ∑ i : ZMod M, (ρ_next i ^ 2 - ρ_n i ^ 2) / τ := by
            simp only [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = 0 := by rw [hu, hρ]; ring
  have hdiff : discreteMomentum Ω u_next ρ_next - discreteMomentum Ω u_n ρ_n = 0 :=
    (div_eq_zero_iff.mp hcomb).resolve_right hτ
  linarith

/-- Exact discrete energy step identity:
$(E^{n+1} - E^n)/\tau = \mathrm{sigmaEnergyResidual}\,\sigma\,h\,u^* +
\mathrm{omegaEnergyResidual}\,\Omega\,h\,u^*\,\rho^*$. -/
theorem fullyDiscrete_energy_diff_div_tau {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (hh : h ≠ 0) (hτ : τ ≠ 0) :
    (discreteEnergy h A Ω u_next ρ_next - discreteEnergy h A Ω u_n ρ_n) / τ =
      sigmaEnergyResidual σ h u_star + omegaEnergyResidual Ω h u_star ρ_star := by
  rcases (isFullyDiscreteStep_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hstep with
    ⟨_, _, hu_next, hρ_next⟩
  have hm_pair :
      ∑ i : ZMod M, u_star i * ((momentumOp h u_next i - momentumOp h u_n i) / τ) =
        ((1 / 2) * ∑ i : ZMod M,
          ((u_next i ^ 2 - u_n i ^ 2) +
            (centralDiff h u_next i ^ 2 - centralDiff h u_n i ^ 2))) / τ := by
    have hsub : (fun i ↦ (u_next i - u_n i) / τ) =
        fun i ↦ (1 / τ) * (u_next i - u_n i) := by
      ext i; ring
    have hmom : ∀ i : ZMod M,
        (momentumOp h u_next i - momentumOp h u_n i) / τ =
          momentumOp h (fun j ↦ (u_next j - u_n j) / τ) i := by
      intro i
      rw [hsub, momentumOp_smul, momentumOp_sub]
      ring
    simp_rw [hmom, sum_mul_momentumOp]
    have hcd : ∀ i : ZMod M,
        centralDiff h (fun j ↦ (u_next j - u_n j) / τ) i =
          (centralDiff h u_next i - centralDiff h u_n i) / τ := by
      intro i
      rw [hsub, centralDiff_smul, centralDiff_sub]
      ring
    simp_rw [hcd]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hu_mid := u_star_eq_midpoint hu_next i
    have hv_mid := centralDiff_star_eq_midpoint h hu_next i
    rw [hu_mid, hv_mid]
    ring
  have hρ_pair :
      (1 - 2 * Ω * A) * ∑ i : ZMod M, ρ_star i * (-densityDiv h u_star ρ_star i) =
        ((1 / 2) * ∑ i : ZMod M, (1 - 2 * Ω * A) * (ρ_next i ^ 2 - ρ_n i ^ 2)) / τ := by
    have hd : ∀ i : ZMod M, -densityDiv h u_star ρ_star i = (ρ_next i - ρ_n i) / τ := by
      intro i
      linarith [fullyDiscrete_density_step hstep hh hτ i]
    simp_rw [hd]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hρ_mid := u_star_eq_midpoint hρ_next i
    rw [hρ_mid]
    ring
  have henergy_split :
      (discreteEnergy h A Ω u_next ρ_next - discreteEnergy h A Ω u_n ρ_n) / τ =
        ((1 / 2) * ∑ i : ZMod M,
          ((u_next i ^ 2 - u_n i ^ 2) +
            (centralDiff h u_next i ^ 2 - centralDiff h u_n i ^ 2))) / τ +
        ((1 / 2) * ∑ i : ZMod M, (1 - 2 * Ω * A) * (ρ_next i ^ 2 - ρ_n i ^ 2)) / τ := by
    rw [discreteEnergy_def, discreteEnergy_def, ← add_div, ← mul_add, ← Finset.sum_add_distrib,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrhs :
      ∑ i : ZMod M, u_star i * ((momentumOp h u_next i - momentumOp h u_n i) / τ) +
        (1 - 2 * Ω * A) * ∑ i : ZMod M, ρ_star i * (-densityDiv h u_star ρ_star i) =
      sigmaEnergyResidual σ h u_star + omegaEnergyResidual Ω h u_star ρ_star := by
    have hm_step : ∀ i : ZMod M,
        u_star i * ((momentumOp h u_next i - momentumOp h u_n i) / τ) =
          u_star i * r2chSpatialRhs σ A μ Ω h u_star (momentumOp h u_star) ρ_star i := by
      intro i
      rw [fullyDiscrete_momentum_step hstep hh hτ i]
    simp_rw [hm_step, mul_neg, Finset.sum_neg_distrib]
    simpa [sub_eq_add_neg, mul_neg] using
      sum_mul_r2chSpatialRhs_add_densityDiv σ A μ Ω h u_star (momentumOp h u_star) ρ_star
  rw [henergy_split, ← hm_pair, ← hρ_pair, hrhs]

/-- Exact energy conservation when $\sigma = 1$ and `omegaEnergyResidual Ω h u_star ρ_star = 0`.
-/
theorem fullyDiscrete_energy_conserved {A μ Ω h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep 1 A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (hh : h ≠ 0) (hτ : τ ≠ 0)
    (hω : omegaEnergyResidual Ω h u_star ρ_star = 0) :
    discreteEnergy h A Ω u_next ρ_next = discreteEnergy h A Ω u_n ρ_n := by
  have hed := fullyDiscrete_energy_diff_div_tau hstep hh hτ
  rw [sigmaEnergyResidual_one, hω, zero_add] at hed
  have hdiff : discreteEnergy h A Ω u_next ρ_next - discreteEnergy h A Ω u_n ρ_n = 0 :=
    (div_eq_zero_iff.mp hed).resolve_right hτ
  linarith

/-- Exact energy conservation in the non-rotational case $\sigma = 1, \Omega = 0$. -/
theorem fullyDiscrete_energy_conserved_of_omega_zero {A μ h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep 1 A μ 0 h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (hh : h ≠ 0) (hτ : τ ≠ 0) :
    discreteEnergy h A 0 u_next ρ_next = discreteEnergy h A 0 u_n ρ_n :=
  fullyDiscrete_energy_conserved hstep hh hτ (omegaEnergyResidual_zero h u_star ρ_star)

/-- Single-step conservation of discrete mass, momentum, and energy in the repaired regime
$\sigma = 1$ and $\Omega = 0$. -/
theorem theorem3_1_repaired {A μ h τ : ℝ}
    {u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ}
    (hstep : IsFullyDiscreteStep 1 A μ 0 h τ u_n ρ_n u_star ρ_star u_next ρ_next)
    (hh : h ≠ 0) (hτ : τ ≠ 0) :
    discreteMass ρ_next = discreteMass ρ_n ∧
    discreteMomentum 0 u_next ρ_next = discreteMomentum 0 u_n ρ_n ∧
    discreteEnergy h A 0 u_next ρ_next = discreteEnergy h A 0 u_n ρ_n :=
  ⟨fullyDiscrete_mass_conserved hstep hh hτ,
    fullyDiscrete_momentum_conserved hstep hh hτ,
    fullyDiscrete_energy_conserved_of_omega_zero hstep hh hτ⟩

/-- Multi-step trajectory conservation of discrete mass, momentum, and energy in the repaired
regime $\sigma = 1$ and $\Omega = 0$. -/
theorem theorem3_1_trajectory_repaired {A μ h τ : ℝ} {N : ℕ}
    {u ρ : ℕ → ZMod M → ℝ}
    (htraj : IsFullyDiscreteTrajectory 1 A μ 0 h τ N u ρ)
    (hh : h ≠ 0) (hτ : τ ≠ 0) {n : ℕ} (hn : n ≤ N) :
    discreteMass (ρ n) = discreteMass (ρ 0) ∧
    discreteMomentum 0 (u n) (ρ n) = discreteMomentum 0 (u 0) (ρ 0) ∧
    discreteEnergy h A 0 (u n) (ρ n) = discreteEnergy h A 0 (u 0) (ρ 0) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
      have hk : k < N := Nat.lt_of_succ_le hn
      obtain ⟨u_star, ρ_star, hstep⟩ := htraj k hk
      obtain ⟨hmass, hmom, henergy⟩ := theorem3_1_repaired hstep hh hτ
      obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_lt hk)
      exact ⟨hmass.trans ih1, hmom.trans ih2, henergy.trans ih3⟩

/-- Midpoint-based exact construction of a fully discrete step by inverting $\mathbf{B}$. -/
private theorem isFullyDiscreteStep_of_midpoint {σ A μ Ω h τ : ℝ} (hτ : τ ≠ 0)
    (u_star ρ_star : ZMod M → ℝ) :
    let m_star := momentumOp h u_star
    let m_n := fun i ↦ m_star i - (τ / 2) * r2chSpatialRhs σ A μ Ω h u_star m_star ρ_star i
    let u_n := (momentumMatrix M h)⁻¹ *ᵥ m_n
    let ρ_n := fun i ↦ ρ_star i + (τ / 2) * densityDiv h u_star ρ_star i
    let u_next := fun i ↦ 2 * u_star i - u_n i
    let ρ_next := fun i ↦ 2 * ρ_star i - ρ_n i
    IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next := by
  intro m_star m_n u_n ρ_n u_next ρ_next
  refine (isFullyDiscreteStep_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro i
    have hm_n : momentumOp h u_n i = m_n i := by
      have hvec : momentumOp h u_n = m_n := momentumOp_inv_momentumMatrix_mulVec h m_n
      exact congrFun hvec i
    rw [hm_n]
    have hstep : (m_star i - m_n i) / (τ / 2) =
        r2chSpatialRhs σ A μ Ω h u_star m_star ρ_star i := by
      dsimp only [m_n]
      have heq : m_star i - (m_star i - τ / 2 *
          r2chSpatialRhs σ A μ Ω h u_star m_star ρ_star i) =
          τ / 2 * r2chSpatialRhs σ A μ Ω h u_star m_star ρ_star i := by ring
      rw [heq]
      field_simp [hτ]
    rw [hstep, r2chSpatialRhs_apply]
    dsimp only [m_star]
    ring
  · intro i
    dsimp only [ρ_n]
    have heq : ρ_star i - (ρ_star i + τ / 2 * densityDiv h u_star ρ_star i) =
        -(τ / 2 * densityDiv h u_star ρ_star i) := by ring
    rw [heq]
    field_simp [hτ]
    ring

private def exampleUStar : ZMod 5 → ℝ :=
  fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0

private def exampleRhoStar : ZMod 5 → ℝ :=
  fun i ↦ if i = 0 then 2 else 1

private theorem exampleUStar_vals :
    exampleUStar 0 = 1 ∧ exampleUStar 1 = 2 ∧ exampleUStar 2 = 0 ∧
      exampleUStar 3 = 0 ∧ exampleUStar 4 = 0 := by
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have h21 : (2 : ZMod 5) ≠ 1 := by decide
  have h30 : (3 : ZMod 5) ≠ 0 := by decide
  have h31 : (3 : ZMod 5) ≠ 1 := by decide
  have h40 : (4 : ZMod 5) ≠ 0 := by decide
  have h41 : (4 : ZMod 5) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exampleUStar]
  · simp [exampleUStar, h10]
  · simp [exampleUStar, h20, h21]
  · simp [exampleUStar, h30, h31]
  · simp [exampleUStar, h40, h41]

private theorem exampleRhoStar_vals :
    exampleRhoStar 0 = 2 ∧ exampleRhoStar 1 = 1 ∧ exampleRhoStar 2 = 1 ∧
      exampleRhoStar 3 = 1 ∧ exampleRhoStar 4 = 1 := by
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have h30 : (3 : ZMod 5) ≠ 0 := by decide
  have h40 : (4 : ZMod 5) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exampleRhoStar]
  · simp [exampleRhoStar, h10]
  · simp [exampleRhoStar, h20]
  · simp [exampleRhoStar, h30]
  · simp [exampleRhoStar, h40]

private theorem exampleDensityFlux_vals :
    densityFlux exampleUStar exampleRhoStar 0 = 9 ∧
      densityFlux exampleUStar exampleRhoStar 1 = 4 ∧
      densityFlux exampleUStar exampleRhoStar 2 = 0 ∧
      densityFlux exampleUStar exampleRhoStar 3 = 0 ∧
      densityFlux exampleUStar exampleRhoStar 4 = 3 := by
  rcases exampleUStar_vals with ⟨hu0, hu1, hu2, hu3, hu4⟩
  rcases exampleRhoStar_vals with ⟨hρ0, hρ1, hρ2, hρ3, hρ4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [densityFlux_apply]
  · rw [show (0 + 1 : ZMod 5) = 1 by decide, hu1, hu0, hρ1, hρ0]; norm_num
  · rw [show (1 + 1 : ZMod 5) = 2 by decide, hu2, hu1, hρ2, hρ1]; norm_num
  · rw [show (2 + 1 : ZMod 5) = 3 by decide, hu3, hu2, hρ3, hρ2]; norm_num
  · rw [show (3 + 1 : ZMod 5) = 4 by decide, hu4, hu3, hρ4, hρ3]; norm_num
  · rw [show (4 + 1 : ZMod 5) = 0 by decide, hu0, hu4, hρ0, hρ4]; norm_num

private theorem exampleRho_pos :
    let ρ_n : ZMod 5 → ℝ :=
      fun i ↦ exampleRhoStar i + ((1 / 10 : ℝ) / 2) * densityDiv 1 exampleUStar exampleRhoStar i
    let ρ_next : ZMod 5 → ℝ := fun i ↦ 2 * exampleRhoStar i - ρ_n i
    (∀ i : ZMod 5, 0 < ρ_n i) ∧
      (∀ i : ZMod 5, 0 < exampleRhoStar i) ∧
      (∀ i : ZMod 5, 0 < ρ_next i) := by
  intro ρ_n ρ_next
  have hdisj : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases exampleRhoStar_vals with ⟨hρ0, hρ1, hρ2, hρ3, hρ4⟩
  rcases exampleDensityFlux_vals with ⟨hf0, hf1, hf2, hf3, hf4⟩
  have hdiv0 : densityDiv 1 exampleUStar exampleRhoStar 0 = 6 / 4 := by
    rw [densityDiv_apply, show (0 - 1 : ZMod 5) = 4 by decide, hf0, hf4]; norm_num
  have hdiv1 : densityDiv 1 exampleUStar exampleRhoStar 1 = -5 / 4 := by
    rw [densityDiv_apply, show (1 - 1 : ZMod 5) = 0 by decide, hf1, hf0]; norm_num
  have hdiv2 : densityDiv 1 exampleUStar exampleRhoStar 2 = -4 / 4 := by
    rw [densityDiv_apply, show (2 - 1 : ZMod 5) = 1 by decide, hf2, hf1]; norm_num
  have hdiv3 : densityDiv 1 exampleUStar exampleRhoStar 3 = 0 := by
    rw [densityDiv_apply, show (3 - 1 : ZMod 5) = 2 by decide, hf3, hf2]; norm_num
  have hdiv4 : densityDiv 1 exampleUStar exampleRhoStar 4 = 3 / 4 := by
    rw [densityDiv_apply, show (4 - 1 : ZMod 5) = 3 by decide, hf4, hf3]; norm_num
  have hstar : ∀ i : ZMod 5, 0 < exampleRhoStar i := fun i ↦ by
    rcases hdisj i with rfl | rfl | rfl | rfl | rfl
    · rw [hρ0]; norm_num
    · rw [hρ1]; norm_num
    · rw [hρ2]; norm_num
    · rw [hρ3]; norm_num
    · rw [hρ4]; norm_num
  have hn : ∀ i : ZMod 5, 0 < ρ_n i := fun i ↦ by
    dsimp only [ρ_n]
    rcases hdisj i with rfl | rfl | rfl | rfl | rfl
    · rw [hρ0, hdiv0]; norm_num
    · rw [hρ1, hdiv1]; norm_num
    · rw [hρ2, hdiv2]; norm_num
    · rw [hρ3, hdiv3]; norm_num
    · rw [hρ4, hdiv4]; norm_num
  have hnext : ∀ i : ZMod 5, 0 < ρ_next i := fun i ↦ by
    dsimp only [ρ_next, ρ_n]
    rcases hdisj i with rfl | rfl | rfl | rfl | rfl
    · rw [hρ0, hdiv0]; norm_num
    · rw [hρ1, hdiv1]; norm_num
    · rw [hρ2, hdiv2]; norm_num
    · rw [hρ3, hdiv3]; norm_num
    · rw [hρ4, hdiv4]; norm_num
  exact ⟨hn, hstar, hnext⟩

/-- Explicit five-point periodic counterexample showing that for $\sigma = 1$ and
$\Omega = 1/10 \in [0, 1/4)$, a genuine positive-density step of the fully discrete scheme
preserves discrete mass and momentum while violating discrete energy conservation
($E^{n+1} - E^n = 1/100 \neq 0$). -/
theorem fullyDiscrete_energy_not_conserved_of_omega_ne_zero :
    ∃ (u_n ρ_n u_star ρ_star u_next ρ_next : ZMod 5 → ℝ),
      (1 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 4) ∧
      IsFullyDiscreteStep 1 0 0 (1 / 10) 1 (1 / 10) u_n ρ_n u_star ρ_star u_next ρ_next ∧
      (∀ i : ZMod 5, 0 < ρ_n i) ∧
      (∀ i : ZMod 5, 0 < ρ_star i) ∧
      (∀ i : ZMod 5, 0 < ρ_next i) ∧
      discreteMass ρ_next = discreteMass ρ_n ∧
      discreteMomentum (1 / 10) u_next ρ_next = discreteMomentum (1 / 10) u_n ρ_n ∧
      discreteEnergy 1 0 (1 / 10) u_next ρ_next -
        discreteEnergy 1 0 (1 / 10) u_n ρ_n = 1 / 100 ∧
      discreteEnergy 1 0 (1 / 10) u_next ρ_next ≠ discreteEnergy 1 0 (1 / 10) u_n ρ_n := by
  let m_star := momentumOp 1 exampleUStar
  let m_n : ZMod 5 → ℝ := fun i ↦
    m_star i - ((1 / 10 : ℝ) / 2) * r2chSpatialRhs 1 0 0 (1 / 10) 1 exampleUStar m_star
      exampleRhoStar i
  let u_n := (momentumMatrix 5 1)⁻¹ *ᵥ m_n
  let ρ_n : ZMod 5 → ℝ :=
    fun i ↦ exampleRhoStar i + ((1 / 10 : ℝ) / 2) * densityDiv 1 exampleUStar exampleRhoStar i
  let u_next : ZMod 5 → ℝ := fun i ↦ 2 * exampleUStar i - u_n i
  let ρ_next : ZMod 5 → ℝ := fun i ↦ 2 * exampleRhoStar i - ρ_n i
  have hstep : IsFullyDiscreteStep 1 0 0 (1 / 10) 1 (1 / 10)
      u_n ρ_n exampleUStar exampleRhoStar u_next ρ_next :=
    isFullyDiscreteStep_of_midpoint (by norm_num) exampleUStar exampleRhoStar
  obtain ⟨hρ_n_pos, hρ_star_pos, hρ_next_pos⟩ := exampleRho_pos
  have hω : omegaEnergyResidual (1 / 10) 1 exampleUStar exampleRhoStar = 1 / 10 := by
    have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rcases exampleUStar_vals with ⟨hu0, hu1, hu2, hu3, hu4⟩
    rcases exampleRhoStar_vals with ⟨hρ0, hρ1, _, _, _⟩
    rcases exampleDensityFlux_vals with ⟨hf0, hf1, _, _, hf4⟩
    rw [omegaEnergyResidual_def, huniv]
    have h01 : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
    have h12 : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) := by decide
    have h23 : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
    have h34 : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
      Finset.sum_insert h34, Finset.sum_singleton]
    rw [show (0 - 1 : ZMod 5) = 4 by decide, show (1 - 1 : ZMod 5) = 0 by decide]
    rw [hu0, hu1, hu2, hu3, hu4, hρ0, hρ1, hf0, hf1, hf4]
    norm_num
  have hed := fullyDiscrete_energy_diff_div_tau hstep one_ne_zero (by norm_num)
  rw [sigmaEnergyResidual_one, hω, zero_add] at hed
  have hediff : discreteEnergy 1 0 (1 / 10) u_next ρ_next -
      discreteEnergy 1 0 (1 / 10) u_n ρ_n = 1 / 100 := by
    linarith
  refine ⟨u_n, ρ_n, exampleUStar, exampleRhoStar, u_next, ρ_next, ⟨by norm_num, by norm_num⟩,
    hstep, hρ_n_pos, hρ_star_pos, hρ_next_pos,
    fullyDiscrete_mass_conserved hstep one_ne_zero (by norm_num),
    fullyDiscrete_momentum_conserved hstep one_ne_zero (by norm_num),
    hediff, ?_⟩
  intro heq
  rw [heq, sub_self] at hediff
  norm_num at hediff

/-- Joint non-vacuity witness for the repaired fully discrete scheme with $\sigma = 1, \Omega = 0$
and arbitrary dispersion parameters $(A, \mu)$: a non-constant step with strictly positive
densities satisfying all three conservation laws. -/
theorem exists_nonconstant_fullyDiscreteStep_conserved (A μ : ℝ) :
    ∃ (u_n ρ_n u_star ρ_star u_next ρ_next : ZMod 5 → ℝ),
      IsFullyDiscreteStep 1 A μ 0 1 (1 / 10) u_n ρ_n u_star ρ_star u_next ρ_next ∧
      u_star 0 ≠ u_star 2 ∧
      (∀ i : ZMod 5, 0 < ρ_n i) ∧
      (∀ i : ZMod 5, 0 < ρ_star i) ∧
      (∀ i : ZMod 5, 0 < ρ_next i) ∧
      discreteMass ρ_next = discreteMass ρ_n ∧
      discreteMomentum 0 u_next ρ_next = discreteMomentum 0 u_n ρ_n ∧
      discreteEnergy 1 A 0 u_next ρ_next = discreteEnergy 1 A 0 u_n ρ_n := by
  let m_star := momentumOp 1 exampleUStar
  let m_n : ZMod 5 → ℝ := fun i ↦
    m_star i - ((1 / 10 : ℝ) / 2) * r2chSpatialRhs 1 A μ 0 1 exampleUStar m_star
      exampleRhoStar i
  let u_n := (momentumMatrix 5 1)⁻¹ *ᵥ m_n
  let ρ_n : ZMod 5 → ℝ :=
    fun i ↦ exampleRhoStar i + ((1 / 10 : ℝ) / 2) * densityDiv 1 exampleUStar exampleRhoStar i
  let u_next : ZMod 5 → ℝ := fun i ↦ 2 * exampleUStar i - u_n i
  let ρ_next : ZMod 5 → ℝ := fun i ↦ 2 * exampleRhoStar i - ρ_n i
  have hstep : IsFullyDiscreteStep 1 A μ 0 1 (1 / 10)
      u_n ρ_n exampleUStar exampleRhoStar u_next ρ_next :=
    isFullyDiscreteStep_of_midpoint (by norm_num) exampleUStar exampleRhoStar
  obtain ⟨hρ_n_pos, hρ_star_pos, hρ_next_pos⟩ := exampleRho_pos
  rcases exampleUStar_vals with ⟨hu0, _, hu2, _, _⟩
  have hne : exampleUStar 0 ≠ exampleUStar 2 := by
    rw [hu0, hu2]
    norm_num
  obtain ⟨hmass, hmom, henergy⟩ := theorem3_1_repaired hstep one_ne_zero (by norm_num)
  exact ⟨u_n, ρ_n, exampleUStar, exampleRhoStar, u_next, ρ_next, hstep, hne, hρ_n_pos,
    hρ_star_pos, hρ_next_pos, hmass, hmom, henergy⟩

end ConservationLaws

/-! ### Reduced `B⁻¹` system, Algorithm 1 soundness, and local numerical viscosity -/

section AlgorithmAndViscosity

variable {M : ℕ}

/-- Reduced momentum-only formulation of the fully discrete scheme obtained by substituting
$\mathbf{u}^* = \mathbf{B}^{-1} \mathbf{m}^*$. -/
def IsReducedBInvStep [NeZero M] (σ A μ Ω h τ : ℝ)
    (m_n ρ_n m_star ρ_star m_next ρ_next : ZMod M → ℝ) : Prop :=
  let bInvM := (momentumMatrix M h)⁻¹ *ᵥ m_star
  (∀ i : ZMod M,
    (m_star i - m_n i) / (τ / 2) + σ * momentumAdv h bInvM m_star i =
      -3 * (1 - σ) / (4 * h) * (bInvM (i + 1) ^ 2 - bInvM (i - 1) ^ 2) +
        A / (2 * h) * (bInvM (i + 1) - bInvM (i - 1)) -
        μ * thirdDiff h bInvM i -
        (1 - 2 * Ω * A) / (4 * h) * (ρ_star (i + 1) ^ 2 - ρ_star (i - 1) ^ 2) +
        Ω / (2 * h) * ρ_star i *
          (densityFlux bInvM ρ_star i - densityFlux bInvM ρ_star (i - 1))) ∧
  (∀ i : ZMod M,
    (ρ_star i - ρ_n i) / (τ / 2) + densityDiv h bInvM ρ_star i = 0) ∧
  (∀ i : ZMod M, m_next i = 2 * m_star i - m_n i) ∧
  (∀ i : ZMod M, ρ_next i = 2 * ρ_star i - ρ_n i)

theorem isReducedBInvStep_def [NeZero M] (σ A μ Ω h τ : ℝ)
    (m_n ρ_n m_star ρ_star m_next ρ_next : ZMod M → ℝ) :
    IsReducedBInvStep σ A μ Ω h τ m_n ρ_n m_star ρ_star m_next ρ_next =
      (let bInvM := (momentumMatrix M h)⁻¹ *ᵥ m_star
      (∀ i : ZMod M,
        (m_star i - m_n i) / (τ / 2) + σ * momentumAdv h bInvM m_star i =
          -3 * (1 - σ) / (4 * h) * (bInvM (i + 1) ^ 2 - bInvM (i - 1) ^ 2) +
            A / (2 * h) * (bInvM (i + 1) - bInvM (i - 1)) -
            μ * thirdDiff h bInvM i -
            (1 - 2 * Ω * A) / (4 * h) * (ρ_star (i + 1) ^ 2 - ρ_star (i - 1) ^ 2) +
            Ω / (2 * h) * ρ_star i *
              (densityFlux bInvM ρ_star i - densityFlux bInvM ρ_star (i - 1))) ∧
      (∀ i : ZMod M,
        (ρ_star i - ρ_n i) / (τ / 2) + densityDiv h bInvM ρ_star i = 0) ∧
      (∀ i : ZMod M, m_next i = 2 * m_star i - m_n i) ∧
      (∀ i : ZMod M, ρ_next i = 2 * ρ_star i - ρ_n i)) := by rfl

@[simp]
theorem isReducedBInvStep_iff [NeZero M] (σ A μ Ω h τ : ℝ)
    (m_n ρ_n m_star ρ_star m_next ρ_next : ZMod M → ℝ) :
    IsReducedBInvStep σ A μ Ω h τ m_n ρ_n m_star ρ_star m_next ρ_next ↔
      let bInvM := (momentumMatrix M h)⁻¹ *ᵥ m_star
      (∀ i : ZMod M,
        (m_star i - m_n i) / (τ / 2) + σ * momentumAdv h bInvM m_star i =
          -3 * (1 - σ) / (4 * h) * (bInvM (i + 1) ^ 2 - bInvM (i - 1) ^ 2) +
            A / (2 * h) * (bInvM (i + 1) - bInvM (i - 1)) -
            μ * thirdDiff h bInvM i -
            (1 - 2 * Ω * A) / (4 * h) * (ρ_star (i + 1) ^ 2 - ρ_star (i - 1) ^ 2) +
            Ω / (2 * h) * ρ_star i *
              (densityFlux bInvM ρ_star i - densityFlux bInvM ρ_star (i - 1))) ∧
      (∀ i : ZMod M,
        (ρ_star i - ρ_n i) / (τ / 2) + densityDiv h bInvM ρ_star i = 0) ∧
      (∀ i : ZMod M, m_next i = 2 * m_star i - m_n i) ∧
      (∀ i : ZMod M, ρ_next i = 2 * ρ_star i - ρ_n i) := by rfl

/-- Equivalence between the velocity-momentum fully discrete step and the reduced
$\mathbf{B}^{-1}$ step under $\mathbf{m} = \mathrm{momentumOp}\,h\,\mathbf{u}$. -/
theorem isFullyDiscreteStep_iff_reducedBInvStep [NeZero M]
    (σ A μ Ω h τ : ℝ) (u_n ρ_n u_star ρ_star u_next ρ_next : ZMod M → ℝ) :
    IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_star ρ_star u_next ρ_next ↔
      IsReducedBInvStep σ A μ Ω h τ
        (momentumOp h u_n) ρ_n (momentumOp h u_star) ρ_star (momentumOp h u_next) ρ_next := by
  have hinv : (momentumMatrix M h)⁻¹ *ᵥ momentumOp h u_star = u_star :=
    inv_momentumMatrix_mulVec_momentumOp h u_star
  rw [isFullyDiscreteStep_iff, isReducedBInvStep_iff]
  dsimp only
  rw [hinv]
  constructor
  · rintro ⟨hm, hρ, hu_next, hρ_next⟩
    exact ⟨hm, hρ, momentumOp_next_eq h hu_next, hρ_next⟩
  · rintro ⟨hm, hρ, hm_next, hρ_next⟩
    refine ⟨hm, hρ, ?_, hρ_next⟩
    have hfun : momentumOp h u_next = momentumOp h (fun j ↦ 2 * u_star j - u_n j) := by
      ext i
      rw [hm_next i, momentumOp_sub, momentumOp_smul]
    have hu_eq : u_next = fun j ↦ 2 * u_star j - u_n j := by
      calc
        u_next = (momentumMatrix M h)⁻¹ *ᵥ momentumOp h u_next :=
          (inv_momentumMatrix_mulVec_momentumOp h u_next).symm
        _ = (momentumMatrix M h)⁻¹ *ᵥ momentumOp h (fun j ↦ 2 * u_star j - u_n j) := by
            rw [hfun]
        _ = fun j ↦ 2 * u_star j - u_n j :=
            inv_momentumMatrix_mulVec_momentumOp h (fun j ↦ 2 * u_star j - u_n j)
    intro i
    exact congrFun hu_eq i

/-- Converse recovery equivalence: a reduced $\mathbf{B}^{-1}$ step in `(m, ρ)` corresponds to
a fully discrete step in `u = B⁻¹ m` and `ρ`. -/
theorem isReducedBInvStep_iff_fullyDiscreteStep [NeZero M]
    (σ A μ Ω h τ : ℝ) (m_n ρ_n m_star ρ_star m_next ρ_next : ZMod M → ℝ) :
    IsReducedBInvStep σ A μ Ω h τ m_n ρ_n m_star ρ_star m_next ρ_next ↔
      IsFullyDiscreteStep σ A μ Ω h τ
        ((momentumMatrix M h)⁻¹ *ᵥ m_n) ρ_n
        ((momentumMatrix M h)⁻¹ *ᵥ m_star) ρ_star
        ((momentumMatrix M h)⁻¹ *ᵥ m_next) ρ_next := by
  rw [isFullyDiscreteStep_iff_reducedBInvStep,
    momentumOp_inv_momentumMatrix_mulVec,
    momentumOp_inv_momentumMatrix_mulVec,
    momentumOp_inv_momentumMatrix_mulVec]

/-- Soundness of the fixed-point extrapolation step: when `(u_iter, ρ_iter, m_iter)` satisfies
$\mathbf{m}^* = \mathbf{B} \mathbf{u}^*$ and the midpoint equations, linear extrapolation yields
a valid fully discrete step satisfying $\mathbf{m}^{n+1} = 2\mathbf{m}^* - \mathbf{m}^n$. -/
theorem algorithm1_extrapolation_sound [NeZero M] {σ A μ Ω h τ : ℝ}
    {u_n ρ_n u_iter ρ_iter m_iter u_next ρ_next m_next : ZMod M → ℝ}
    (hm_iter : m_iter = momentumMatrix M h *ᵥ u_iter)
    (hm_eq :
      let bInvM := (momentumMatrix M h)⁻¹ *ᵥ m_iter
      ∀ i : ZMod M,
        (m_iter i - momentumOp h u_n i) / (τ / 2) + σ * momentumAdv h bInvM m_iter i =
          -3 * (1 - σ) / (4 * h) * (bInvM (i + 1) ^ 2 - bInvM (i - 1) ^ 2) +
            A / (2 * h) * (bInvM (i + 1) - bInvM (i - 1)) -
            μ * thirdDiff h bInvM i -
            (1 - 2 * Ω * A) / (4 * h) * (ρ_iter (i + 1) ^ 2 - ρ_iter (i - 1) ^ 2) +
            Ω / (2 * h) * ρ_iter i *
              (densityFlux bInvM ρ_iter i - densityFlux bInvM ρ_iter (i - 1)))
    (hρ_eq :
      let bInvM := (momentumMatrix M h)⁻¹ *ᵥ m_iter
      ∀ i : ZMod M,
        (ρ_iter i - ρ_n i) / (τ / 2) + densityDiv h bInvM ρ_iter i = 0)
    (hu_next : u_next = (2 : ℝ) • u_iter - u_n)
    (hρ_next : ρ_next = (2 : ℝ) • ρ_iter - ρ_n)
    (hm_next : m_next = momentumMatrix M h *ᵥ u_next) :
    IsFullyDiscreteStep σ A μ Ω h τ u_n ρ_n u_iter ρ_iter u_next ρ_next ∧
      m_next = (2 : ℝ) • m_iter - momentumOp h u_n := by
  have hm_iter_op : m_iter = momentumOp h u_iter := by
    rw [hm_iter, momentumMatrix_mulVec]
  have hbInv : (momentumMatrix M h)⁻¹ *ᵥ m_iter = u_iter := by
    rw [hm_iter_op, inv_momentumMatrix_mulVec_momentumOp]
  have hm_eq' :
      ∀ i : ZMod M,
        (momentumOp h u_iter i - momentumOp h u_n i) / (τ / 2) +
          σ * momentumAdv h u_iter (momentumOp h u_iter) i =
        -3 * (1 - σ) / (4 * h) * (u_iter (i + 1) ^ 2 - u_iter (i - 1) ^ 2) +
          A / (2 * h) * (u_iter (i + 1) - u_iter (i - 1)) -
          μ * thirdDiff h u_iter i -
          (1 - 2 * Ω * A) / (4 * h) * (ρ_iter (i + 1) ^ 2 - ρ_iter (i - 1) ^ 2) +
          Ω / (2 * h) * ρ_iter i *
            (densityFlux u_iter ρ_iter i - densityFlux u_iter ρ_iter (i - 1)) := by
    intro i
    have hmi := hm_eq i
    rw [hbInv, hm_iter_op] at hmi
    exact hmi
  have hρ_eq' : ∀ i : ZMod M,
      (ρ_iter i - ρ_n i) / (τ / 2) + densityDiv h u_iter ρ_iter i = 0 := by
    intro i
    have hρi := hρ_eq i
    rw [hbInv] at hρi
    exact hρi
  have hu_pt : ∀ i : ZMod M, u_next i = 2 * u_iter i - u_n i := by
    intro i
    rw [hu_next]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hρ_pt : ∀ i : ZMod M, ρ_next i = 2 * ρ_iter i - ρ_n i := by
    intro i
    rw [hρ_next]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hm_next_eq : m_next = (2 : ℝ) • m_iter - momentumOp h u_n := by
    ext i
    rw [hm_next, momentumMatrix_mulVec, momentumOp_next_eq h hu_pt i, hm_iter_op]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨(isFullyDiscreteStep_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hm_eq', hρ_eq', hu_pt, hρ_pt⟩,
    hm_next_eq⟩

/-- Threshold indicator for local numerical viscosity: $1$ when
$|w_{i+1} - 2w_i + w_{i-1}| \ge \varepsilon h$ and $0$ otherwise. -/
noncomputable def viscIndicator (ε h : ℝ) (w : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  if ε * h ≤ |w (i + 1) - 2 * w i + w (i - 1)| then 1 else 0

theorem viscIndicator_def (ε h : ℝ) (w : ZMod M → ℝ) :
    viscIndicator ε h w =
      fun i ↦ if ε * h ≤ |w (i + 1) - 2 * w i + w (i - 1)| then 1 else 0 := by rfl

@[simp]
theorem viscIndicator_apply (ε h : ℝ) (w : ZMod M → ℝ) (i : ZMod M) :
    viscIndicator ε h w i =
      if ε * h ≤ |w (i + 1) - 2 * w i + w (i - 1)| then 1 else 0 := by rfl

/-- Local numerical viscosity operator
$(\epsilon_i / (2h)) (w_{i+1} - 2 w_i + w_{i-1})$. -/
noncomputable def localViscosity (ε h : ℝ) (w : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  (viscIndicator ε h w i / (2 * h)) * (w (i + 1) - 2 * w i + w (i - 1))

theorem localViscosity_def (ε h : ℝ) (w : ZMod M → ℝ) :
    localViscosity ε h w =
      fun i ↦ (viscIndicator ε h w i / (2 * h)) * (w (i + 1) - 2 * w i + w (i - 1)) := by rfl

@[simp]
theorem localViscosity_apply (ε h : ℝ) (w : ZMod M → ℝ) (i : ZMod M) :
    localViscosity ε h w i =
      (viscIndicator ε h w i / (2 * h)) * (w (i + 1) - 2 * w i + w (i - 1)) := by rfl

/-- When second differences stay strictly below the threshold $\varepsilon h$, the local numerical
viscosity vanishes identically. -/
theorem localViscosity_eq_zero_of_smooth {ε h : ℝ} {w : ZMod M → ℝ}
    (hsmooth : ∀ j : ZMod M, |w (j + 1) - 2 * w j + w (j - 1)| < ε * h) (i : ZMod M) :
    localViscosity ε h w i = 0 := by
  have hnot : ¬ (ε * h ≤ |w (i + 1) - 2 * w i + w (i - 1)|) := not_le.mpr (hsmooth i)
  simp [localViscosity_apply, viscIndicator_apply, hnot]

/-- In the global-viscosity / non-positive threshold regime ($\varepsilon h \le 0$), every grid
node triggers the indicator (`viscIndicator = 1`) and the periodic sum of the viscosity vanishes.
(For strictly positive thresholds $\varepsilon > 0$, see
`exists_sum_localViscosity_ne_zero_of_pos`.) -/
theorem sum_localViscosity_eq_zero_of_le_zero [NeZero M] {ε h : ℝ} (w : ZMod M → ℝ)
    (hεh : ε * h ≤ 0) :
    ∑ i : ZMod M, localViscosity ε h w i = 0 := by
  have hind : ∀ i : ZMod M, viscIndicator ε h w i = 1 := fun i ↦ by
    simp [viscIndicator_apply, hεh.trans (abs_nonneg _)]
  have hterm : ∀ i : ZMod M,
      localViscosity ε h w i = (w (i + 1) - 2 * w i + w (i - 1)) / (2 * h) := by
    intro i
    rw [localViscosity_apply, hind i]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  have hsum : ∑ i : ZMod M, (w (i + 1) - 2 * w i + w (i - 1)) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_shift_add, sum_shift_sub]
    ring
  rw [hsum, zero_div]

/-- In the global-viscosity / non-positive threshold regime ($h > 0$ and $\varepsilon \le 0$),
where `viscIndicator = 1`, pairing a periodic grid function with its viscosity satisfies a discrete
negative-semidefinite energy identity. -/
theorem sum_mul_localViscosity_nonpos_of_le_zero [NeZero M] {ε h : ℝ} (w : ZMod M → ℝ)
    (hh : 0 < h) (hε : ε ≤ 0) :
    ∑ i : ZMod M, w i * localViscosity ε h w i =
      -(1 / (2 * h)) * ∑ i : ZMod M, (w (i + 1) - w i) ^ 2 := by
  have hεh : ε * h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε hh.le
  have hind : ∀ i : ZMod M, viscIndicator ε h w i = 1 := fun i ↦ by
    simp [viscIndicator_apply, hεh.trans (abs_nonneg _)]
  have hterm : ∀ i : ZMod M,
      w i * localViscosity ε h w i = (1 / (2 * h)) * (w i * (w (i + 1) - 2 * w i + w (i - 1))) :=
    fun i ↦ by
      rw [localViscosity_apply, hind i]
      ring
  have hshift :
      ∑ i : ZMod M, w i * (w i - w (i - 1)) = ∑ i : ZMod M, w (i + 1) * (w (i + 1) - w i) := by
    calc
      ∑ i : ZMod M, w i * (w i - w (i - 1))
        = ∑ i : ZMod M, w (i + 1) * (w (i + 1) - w (i + 1 - 1)) := (sum_shift_add _ 1).symm
      _ = ∑ i : ZMod M, w (i + 1) * (w (i + 1) - w i) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_cancel_right]
  have hsbp :
      ∑ i : ZMod M, w i * (w (i + 1) - 2 * w i + w (i - 1)) =
        -∑ i : ZMod M, (w (i + 1) - w i) ^ 2 := by
    have hsplit : ∀ i : ZMod M,
        w i * (w (i + 1) - 2 * w i + w (i - 1)) =
          w i * (w (i + 1) - w i) - w i * (w i - w (i - 1)) := fun i ↦ by ring
    calc
      ∑ i : ZMod M, w i * (w (i + 1) - 2 * w i + w (i - 1))
        = ∑ i : ZMod M, (w i * (w (i + 1) - w i) - w i * (w i - w (i - 1))) := by
            refine Finset.sum_congr rfl fun i _ ↦ hsplit i
      _ = ∑ i : ZMod M, w i * (w (i + 1) - w i) - ∑ i : ZMod M, w i * (w i - w (i - 1)) :=
            Finset.sum_sub_distrib _ _
      _ = ∑ i : ZMod M, w i * (w (i + 1) - w i) - ∑ i : ZMod M, w (i + 1) * (w (i + 1) - w i) := by
            rw [hshift]
      _ = -∑ i : ZMod M, (w (i + 1) - w i) ^ 2 := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, hsbp]
  ring

/-- Non-positivity of the discrete viscosity pairing $\sum_i w_i R_i^w \le 0$ in the
global-viscosity regime ($h > 0$ and $\varepsilon \le 0$). (For strictly positive thresholds
$\varepsilon > 0$, see `exists_sum_mul_localViscosity_pos_of_pos`.) -/
theorem sum_mul_localViscosity_le_zero_of_le_zero [NeZero M] {ε h : ℝ} (w : ZMod M → ℝ)
    (hh : 0 < h) (hε : ε ≤ 0) :
    ∑ i : ZMod M, w i * localViscosity ε h w i ≤ 0 := by
  rw [sum_mul_localViscosity_nonpos_of_le_zero w hh hε]
  have hsq : 0 ≤ ∑ i : ZMod M, (w (i + 1) - w i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hpos : 0 ≤ 1 / (2 * h) := by positivity
  nlinarith

/-- For strictly positive threshold $\varepsilon > 0$ (here $\varepsilon = 3 / 2$, $h = 1$ on
`ZMod 5`), threshold-gated `localViscosity` does not have zero periodic sum in general:
$\sum_i R_i^w = -1 \neq 0$. -/
theorem exists_sum_localViscosity_ne_zero_of_pos :
    ∃ w : ZMod 5 → ℝ,
      (0 : ℝ) < 3 / 2 ∧ (0 : ℝ) < 1 ∧
      ∑ i : ZMod 5, localViscosity (3 / 2) 1 w i = -1 ∧
      ∑ i : ZMod 5, localViscosity (3 / 2) 1 w i ≠ 0 := by
  let w : ZMod 5 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  have hsum : ∑ i : ZMod 5, localViscosity (3 / 2) 1 w i = -1 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [localViscosity_apply, viscIndicator_apply, w]
    rw [show (0 + 1 : ZMod 5) = 1 by decide, show (0 - 1 : ZMod 5) = 4 by decide,
      show (1 + 1 : ZMod 5) = 2 by decide, show (1 - 1 : ZMod 5) = 0 by decide,
      show (2 + 1 : ZMod 5) = 3 by decide, show (2 - 1 : ZMod 5) = 1 by decide,
      show (3 + 1 : ZMod 5) = 4 by decide, show (3 - 1 : ZMod 5) = 2 by decide,
      show (4 + 1 : ZMod 5) = 0 by decide, show (4 - 1 : ZMod 5) = 3 by decide]
    simp only [show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide,
      show (3 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 0 by decide, ↓reduceIte]
    norm_num
  exact ⟨w, by norm_num, by norm_num, hsum, by rw [hsum]; norm_num⟩

/-- For strictly positive threshold $\varepsilon > 0$ (here $\varepsilon = 3 / 2$, $h = 1$ on
`ZMod 5`), threshold-gated `localViscosity` does not satisfy discrete energy dissipation in
general: $\sum_i w_i R_i^w = 9 > 0$. -/
theorem exists_sum_mul_localViscosity_pos_of_pos :
    ∃ w : ZMod 5 → ℝ,
      (0 : ℝ) < 3 / 2 ∧ (0 : ℝ) < 1 ∧
      ∑ i : ZMod 5, w i * localViscosity (3 / 2) 1 w i = 9 ∧
      0 < ∑ i : ZMod 5, w i * localViscosity (3 / 2) 1 w i := by
  let w : ZMod 5 → ℝ := fun i ↦ if i = 0 then -9 else -10
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  have hsum : ∑ i : ZMod 5, w i * localViscosity (3 / 2) 1 w i = 9 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [localViscosity_apply, viscIndicator_apply, w]
    rw [show (0 + 1 : ZMod 5) = 1 by decide, show (0 - 1 : ZMod 5) = 4 by decide,
      show (1 + 1 : ZMod 5) = 2 by decide, show (1 - 1 : ZMod 5) = 0 by decide,
      show (2 + 1 : ZMod 5) = 3 by decide, show (2 - 1 : ZMod 5) = 1 by decide,
      show (3 + 1 : ZMod 5) = 4 by decide, show (3 - 1 : ZMod 5) = 2 by decide,
      show (4 + 1 : ZMod 5) = 0 by decide, show (4 - 1 : ZMod 5) = 3 by decide]
    simp only [show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide,
      show (3 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 0 by decide, ↓reduceIte]
    norm_num
  exact ⟨w, by norm_num, by norm_num, hsum, by rw [hsum]; norm_num⟩

end AlgorithmAndViscosity

/-! ### Symmetry, positivity, third-order invariant, and piecewise initial velocity -/

section BenchmarkObservations

variable {M : ℕ}

/-- When $\Omega = 0$ and the velocity field is odd on `ZMod M`, the discrete momentum vanishes. -/
theorem discreteMomentum_zero_of_odd [NeZero M] {u ρ : ZMod M → ℝ}
    (hu : ∀ i : ZMod M, u (-i) = -u i) :
    discreteMomentum 0 u ρ = 0 := by
  rw [discreteMomentum_def]
  have hzero : ∑ i : ZMod M, (u i + 0 * ρ i ^ 2) = ∑ i : ZMod M, u i := by
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hzero]
  have hneg : ∑ i : ZMod M, u i = -∑ i : ZMod M, u i := by
    calc
      ∑ i : ZMod M, u i = ∑ i : ZMod M, u (-i) :=
        (Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun _ ↦ rfl).symm
      _ = ∑ i : ZMod M, (-u i) := Finset.sum_congr rfl fun i _ ↦ hu i
      _ = -∑ i : ZMod M, u i := by rw [Finset.sum_neg_distrib]
  linarith

/-- For zero velocity, positive rotation parameter $\Omega > 0$, and strictly positive height
$\rho > 0$, the discrete momentum is strictly positive. -/
theorem discreteMomentum_pos_of_zero_vel_pos_omega [NeZero M] {Ω : ℝ} {ρ : ZMod M → ℝ}
    (hΩ : 0 < Ω) (hρ : ∀ i : ZMod M, 0 < ρ i) :
    0 < discreteMomentum Ω 0 ρ := by
  rw [discreteMomentum_def]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  dsimp only [Pi.zero_apply]
  rw [zero_add]
  exact mul_pos hΩ (sq_pos_of_pos (hρ i))

/-- For odd velocity, positive rotation parameter $\Omega > 0$, and strictly positive height
$\rho > 0$, the discrete momentum is strictly positive. -/
theorem discreteMomentum_pos_of_odd_pos_omega [NeZero M] {Ω : ℝ} {u ρ : ZMod M → ℝ}
    (hΩ : 0 < Ω) (hu : ∀ i : ZMod M, u (-i) = -u i) (hρ : ∀ i : ZMod M, 0 < ρ i) :
    0 < discreteMomentum Ω u ρ := by
  have hu_sum : ∑ i : ZMod M, u i = 0 := by
    simpa [discreteMomentum_def] using discreteMomentum_zero_of_odd (ρ := ρ) hu
  have hpos : 0 < ∑ i : ZMod M, Ω * ρ i ^ 2 :=
    Finset.sum_pos (fun i _ ↦ mul_pos hΩ (sq_pos_of_pos (hρ i))) Finset.univ_nonempty
  rw [discreteMomentum_def, Finset.sum_add_distrib, hu_sum, zero_add]
  exact hpos

/-- For $A = 0, \mu = 0$, an odd velocity $u$ and an even height $\rho$ make the discrete
third-order quantity $H$ vanish identically. -/
theorem discreteThirdInvariant_eq_zero_of_odd_even [NeZero M] (h : ℝ) {u ρ : ZMod M → ℝ}
    (hu : ∀ i : ZMod M, u (-i) = -u i) (hρ : ∀ i : ZMod M, ρ (-i) = ρ i) :
    discreteThirdInvariant h 0 0 u ρ = 0 := by
  have hcd_even : ∀ i : ZMod M, centralDiff h u (-i) = centralDiff h u i := by
    intro i
    simp only [centralDiff_apply]
    have h1 : -i + 1 = -(i - 1) := by ring
    have h2 : -i - 1 = -(i + 1) := by ring
    rw [h1, h2, hu (i - 1), hu (i + 1)]
    ring
  let f : ZMod M → ℝ := fun i ↦
    u i ^ 3 + u i * centralDiff h u i ^ 2 - 0 * u i ^ 2 -
      0 * centralDiff h u i ^ 2 + u i * ρ i ^ 2
  have hf_odd : ∀ i : ZMod M, f (-i) = -f i := by
    intro i
    dsimp [f]
    rw [hu i, hcd_even i, hρ i]
    ring
  have hneg : ∑ i : ZMod M, f i = -∑ i : ZMod M, f i := by
    calc
      ∑ i : ZMod M, f i = ∑ i : ZMod M, f (-i) :=
        (Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun _ ↦ rfl).symm
      _ = ∑ i : ZMod M, (-f i) := Finset.sum_congr rfl fun i _ ↦ hf_odd i
      _ = -∑ i : ZMod M, f i := by rw [Finset.sum_neg_distrib]
  rw [discreteThirdInvariant_def]
  change ∑ i : ZMod M, f i = 0
  linarith

/-- For identically zero velocity $u = 0$, the discrete third-order quantity $H$ vanishes for all
parameters $(h, A, \mu)$ and any $\rho$. -/
theorem discreteThirdInvariant_zero_vel [NeZero M] (h A μ : ℝ) (ρ : ZMod M → ℝ) :
    discreteThirdInvariant h A μ 0 ρ = 0 := by
  rw [discreteThirdInvariant_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [centralDiff_apply]

/-- Piecewise smooth peakon-antipeakon initial velocity profile on $\mathbb{R}$. -/
noncomputable def exam54InitialVelocity (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then Real.sinh x / (2 * Real.sinh (1 / 4))
  else if x ≤ 3 / 4 then Real.sinh (x - 1 / 2) / Real.sinh (-(1 / 2))
  else Real.sinh (x - 1) / (2 * Real.sinh (1 / 4))

theorem exam54InitialVelocity_def :
    exam54InitialVelocity = fun x : ℝ ↦
      if x ≤ 1 / 4 then Real.sinh x / (2 * Real.sinh (1 / 4))
      else if x ≤ 3 / 4 then Real.sinh (x - 1 / 2) / Real.sinh (-(1 / 2))
      else Real.sinh (x - 1) / (2 * Real.sinh (1 / 4)) := by rfl

@[simp]
theorem exam54InitialVelocity_apply (x : ℝ) :
    exam54InitialVelocity x =
      if x ≤ 1 / 4 then Real.sinh x / (2 * Real.sinh (1 / 4))
      else if x ≤ 3 / 4 then Real.sinh (x - 1 / 2) / Real.sinh (-(1 / 2))
      else Real.sinh (x - 1) / (2 * Real.sinh (1 / 4)) := by rfl

/-- Antisymmetry of the piecewise peakon-antipeakon initial velocity about $x = 1/2$ on
$(0, 1) \setminus \{1/4, 3/4\}$. -/
theorem exam54InitialVelocity_antisymm {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1 \ ({1 / 4, 3 / 4} : Set ℝ)) :
    exam54InitialVelocity (1 - x) = -exam54InitialVelocity x := by
  rcases hx with ⟨⟨_, _⟩, hx_ne⟩
  have hq1 : x ≠ 1 / 4 := fun h ↦ hx_ne (by simp [h])
  have hq3 : x ≠ 3 / 4 := fun h ↦ hx_ne (by simp [h])
  rw [exam54InitialVelocity_apply, exam54InitialVelocity_apply]
  split_ifs
  · exfalso; linarith
  · exfalso; apply hq3; linarith
  · rw [show 1 - x = -(x - 1) by ring, Real.sinh_neg]; ring
  · exfalso; apply hq1; linarith
  · rw [show 1 - x - 1 / 2 = -(x - 1 / 2) by ring, Real.sinh_neg]; ring
  · exfalso; linarith
  · rw [show 1 - x - 1 = -x by ring, Real.sinh_neg]; ring
  · exfalso; linarith
  · exfalso; linarith

private theorem cosh_quarter_ne_one : Real.cosh (1 / 4 : ℝ) ≠ 1 := by
  have hs_pos : 0 < Real.sinh (1 / 4 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  have hid := Real.cosh_sq_sub_sinh_sq (1 / 4 : ℝ)
  intro heq
  rw [heq] at hid
  nlinarith [sq_pos_of_pos hs_pos]

private theorem sinh_quarter_div_sinh_neg_half :
    Real.sinh (1 / 4 : ℝ) / Real.sinh (-(1 / 2 : ℝ)) = -(1 / (2 * Real.cosh (1 / 4 : ℝ))) := by
  have hs_pos : 0 < Real.sinh (1 / 4 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  have hc_pos : 0 < Real.cosh (1 / 4 : ℝ) := Real.cosh_pos (1 / 4 : ℝ)
  have h2 : Real.sinh (1 / 2 : ℝ) = 2 * Real.sinh (1 / 4 : ℝ) * Real.cosh (1 / 4 : ℝ) := by
    have heq : (1 / 2 : ℝ) = 2 * (1 / 4 : ℝ) := by norm_num
    rw [heq, Real.sinh_two_mul]
  rw [Real.sinh_neg, h2]
  field_simp [hs_pos.ne', hc_pos.ne']

/-- Jump discontinuity of `exam54InitialVelocity` at $x = 1/4$. -/
theorem not_continuousAt_exam54InitialVelocity_quarter :
    ¬ ContinuousAt exam54InitialVelocity (1 / 4) := by
  intro hc
  let a : ℕ → ℝ := fun n ↦ 1 / 4 + 1 / (4 * ((n : ℝ) + 1))
  have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (4 * ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have hdiv := tendsto_const_nhds (x := (1 : ℝ) / 4).div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv
    simpa [a] using tendsto_const_nhds.add h0
  have hleft : Filter.Tendsto (fun n ↦ exam54InitialVelocity (a n))
      Filter.atTop (nhds (exam54InitialVelocity (1 / 4))) :=
    hc.tendsto.comp ha_tendsto
  have hval_eval : exam54InitialVelocity (1 / 4) = 1 / 2 := by
    have hs_pos : 0 < Real.sinh (1 / 4 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
    rw [exam54InitialVelocity_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    field_simp [hs_pos.ne']
  have hseq_eq : ∀ n : ℕ, exam54InitialVelocity (a n) =
      Real.sinh (a n - 1 / 2) / Real.sinh (-(1 / 2)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hgt : ¬ (a n ≤ 1 / 4) := by
      dsimp [a]
      linarith [show (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) by positivity]
    have hle : a n ≤ 3 / 4 := by
      dsimp [a]
      have hbound : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 := by
        have : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ n by positivity]
        exact one_div_le_one_div_of_le (by norm_num) this
      linarith
    rw [exam54InitialVelocity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
      ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  have hright_expr : Filter.Tendsto
      (fun n ↦ Real.sinh (a n - 1 / 2) / Real.sinh (-(1 / 2)))
      Filter.atTop (nhds (Real.sinh (1 / 4 - 1 / 2) / Real.sinh (-(1 / 2)))) :=
    (Real.continuous_sinh.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.div_const
      _ |>.comp ha_tendsto
  have hright : Filter.Tendsto (fun n ↦ exam54InitialVelocity (a n))
      Filter.atTop (nhds (Real.sinh (1 / 4 - 1 / 2) / Real.sinh (-(1 / 2)))) :=
    hright_expr.congr fun n ↦ (hseq_eq n).symm
  have heq : exam54InitialVelocity (1 / 4) =
      Real.sinh (1 / 4 - 1 / 2) / Real.sinh (-(1 / 2)) :=
    tendsto_nhds_unique hleft hright
  have hrhs : Real.sinh (1 / 4 - 1 / 2) / Real.sinh (-(1 / 2)) =
      1 / (2 * Real.cosh (1 / 4 : ℝ)) := by
    have hq : (1 / 4 - 1 / 2 : ℝ) = -(1 / 4) := by norm_num
    rw [hq, Real.sinh_neg, neg_div, sinh_quarter_div_sinh_neg_half, neg_neg]
  rw [hval_eval, hrhs] at heq
  have hc_pos : 0 < Real.cosh (1 / 4 : ℝ) := Real.cosh_pos (1 / 4 : ℝ)
  have hc1 : Real.cosh (1 / 4 : ℝ) = 1 := by
    field_simp [hc_pos.ne'] at heq
    linarith
  exact cosh_quarter_ne_one hc1

/-- Jump discontinuity of `exam54InitialVelocity` at $x = 3/4$. -/
theorem not_continuousAt_exam54InitialVelocity_three_quarters :
    ¬ ContinuousAt exam54InitialVelocity (3 / 4) := by
  intro hc
  let b : ℕ → ℝ := fun n ↦ 3 / 4 + 1 / (4 * ((n : ℝ) + 1))
  have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds (3 / 4 : ℝ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (4 * ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have hdiv := tendsto_const_nhds (x := (1 : ℝ) / 4).div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv
    simpa [b] using tendsto_const_nhds.add h0
  have hleft : Filter.Tendsto (fun n ↦ exam54InitialVelocity (b n))
      Filter.atTop (nhds (exam54InitialVelocity (3 / 4))) :=
    hc.tendsto.comp hb_tendsto
  have hval_eval : exam54InitialVelocity (3 / 4) = -(1 / (2 * Real.cosh (1 / 4 : ℝ))) := by
    have h1 : ¬ ((3 / 4 : ℝ) ≤ 1 / 4) := by norm_num
    rw [exam54InitialVelocity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hq : (3 / 4 - 1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [hq, sinh_quarter_div_sinh_neg_half]
  have hseq_eq : ∀ n : ℕ, exam54InitialVelocity (b n) =
      Real.sinh (b n - 1) / (2 * Real.sinh (1 / 4)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    have h1 : ¬ (b n ≤ 1 / 4) := by dsimp [b]; linarith
    have h2 : ¬ (b n ≤ 3 / 4) := by dsimp [b]; linarith
    rw [exam54InitialVelocity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  have hright_expr : Filter.Tendsto
      (fun n ↦ Real.sinh (b n - 1) / (2 * Real.sinh (1 / 4)))
      Filter.atTop (nhds (Real.sinh (3 / 4 - 1) / (2 * Real.sinh (1 / 4)))) :=
    (Real.continuous_sinh.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.div_const
      _ |>.comp hb_tendsto
  have hright : Filter.Tendsto (fun n ↦ exam54InitialVelocity (b n))
      Filter.atTop (nhds (Real.sinh (3 / 4 - 1) / (2 * Real.sinh (1 / 4)))) :=
    hright_expr.congr fun n ↦ (hseq_eq n).symm
  have heq : exam54InitialVelocity (3 / 4) =
      Real.sinh (3 / 4 - 1) / (2 * Real.sinh (1 / 4)) :=
    tendsto_nhds_unique hleft hright
  have hrhs : Real.sinh (3 / 4 - 1) / (2 * Real.sinh (1 / 4)) = -(1 / 2) := by
    have hs_pos : 0 < Real.sinh (1 / 4 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
    have hq : (3 / 4 - 1 : ℝ) = -(1 / 4) := by norm_num
    rw [hq, Real.sinh_neg]
    field_simp [hs_pos.ne']
  rw [hval_eval, hrhs] at heq
  have hc_pos : 0 < Real.cosh (1 / 4 : ℝ) := Real.cosh_pos (1 / 4 : ℝ)
  have hc1 : Real.cosh (1 / 4 : ℝ) = 1 := by
    field_simp [hc_pos.ne'] at heq
    linarith
  exact cosh_quarter_ne_one hc1

end BenchmarkObservations

end

end Papers.arxiv_2304_05679
