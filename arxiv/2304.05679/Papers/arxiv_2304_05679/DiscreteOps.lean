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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Periodic Operators, Invariants, and Circulant Momentum Matrix for R2CH

This module defines the spatial periodic finite-difference operators, discrete invariants,
periodic summation-by-parts identities, and symmetric positive-definite circulant momentum
matrix `B` for the rotation-two-component Camassa-Holm (R2CH) difference schemes on a periodic
grid `ZMod M` (`[NeZero M]`).

## Main declarations

* `centralDiff`, `momentumOp`, `thirdDiff`, `densityFlux`, `densityDiv`, `momentumAdv`,
  `r2chSpatialRhs`: spatial finite-difference operators on `ZMod M → ℝ`.
* `discreteMass`, `discreteMomentum`, `discreteEnergy`, `discreteThirdInvariant`:
  discrete mass $I_1$, momentum $I_2$, energy $E$, and third-order quantity $H$.
* `sigmaEnergyResidual`, `omegaEnergyResidual`: exact algebraic energy-balance residuals for
  $\sigma \neq 1$ and $\Omega \neq 0$.
* `sum_shift_add`, `sum_shift_sub`, `sum_shift_add_sub_shift_sub`, `sum_mul_centralDiff`,
  `sum_momentumOp_eq_sum`, `sum_momentumOp_mul_centralDiff_eq_zero`, `sum_mul_momentumAdv_eq_zero`,
  `sum_rho_mul_densityDiv_eq`, `sum_r2chSpatialRhs_eq`, `sum_mul_r2chSpatialRhs_add_densityDiv`:
  periodic summation-by-parts identities.
* `centralDiffMatrix`, `momentumCirculantVec`, `momentumMatrix`, `momentumMatrix_mulVec`,
  `momentumCirculantVec_of_five_le`, `isSymm_momentumMatrix`, `strictDiagDom_momentumMatrix`,
  `posDef_momentumMatrix`, `isUnit_momentumMatrix`, `inv_momentumMatrix_mulVec_eq_iff`:
  the symmetric, circulant, strictly diagonally dominant, positive-definite matrix `B`.

## Source correspondence

* `arXiv:2304.05679v1` (`template.tex`):
  * Section 2 (Eqs. (2.1)–(2.3), lines 152–161; Eqs. (2.4)–(2.6), lines 176–180): discrete
    operators, invariants, and summation identities.
  * Section 3 (Eqs. (3.1)–(3.4), lines 257–267; Eqs. (3.5)–(3.7), lines 270–274; Eq. (3.11),
    lines 322–325): discrete invariants and flux-pairing identity.
  * Section 4 (lines 342–362): symmetric circulant strictly diagonally dominant momentum matrix
    `B` and its inverse `B⁻¹`.
  * Section 5.3 (Eq. (5.1), lines 978–980): discrete third-order quantity `H^n`.

## Formalization Notes

* The exact algebraic identity `sum_mul_r2chSpatialRhs_add_densityDiv` isolates the nonzero
  residual `omegaEnergyResidual` arising from the rotational coupling term when $\Omega \neq 0$;
  see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2304_05679

open Matrix

public section

section Pointwise

variable {M : ℕ}

/-! ### Spatial finite-difference operators on `ZMod M` -/

/-- Centered first-order spatial difference operator $v_i = (u_{i+1} - u_{i-1}) / (2h)$
on a periodic $M$-point grid `ZMod M`. -/
noncomputable def centralDiff (h : ℝ) (u : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  (u (i + 1) - u (i - 1)) / (2 * h)

theorem centralDiff_def (h : ℝ) (u : ZMod M → ℝ) :
    centralDiff h u = fun i ↦ (u (i + 1) - u (i - 1)) / (2 * h) := by rfl

@[simp]
theorem centralDiff_apply (h : ℝ) (u : ZMod M → ℝ) (i : ZMod M) :
    centralDiff h u i = (u (i + 1) - u (i - 1)) / (2 * h) := by rfl

/-- Discrete momentum operator $m_i = u_i - (v_{i+1} - v_{i-1}) / (2h)$ with
$v = \mathrm{centralDiff}\,h\,u$. -/
noncomputable def momentumOp (h : ℝ) (u : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  u i - centralDiff h (centralDiff h u) i

theorem momentumOp_def (h : ℝ) (u : ZMod M → ℝ) :
    momentumOp h u = fun i ↦ u i - centralDiff h (centralDiff h u) i := by rfl

@[simp]
theorem momentumOp_apply (h : ℝ) (u : ZMod M → ℝ) (i : ZMod M) :
    momentumOp h u i = u i - centralDiff h (centralDiff h u) i := by rfl

/-- Expanded five-point stencil form of the discrete momentum operator:
$m_i = u_i - (u_{i+2} - 2 u_i + u_{i-2}) / (4h^2)$. -/
theorem momentumOp_eq_five_point (h : ℝ) (u : ZMod M → ℝ) (i : ZMod M) :
    momentumOp h u i = u i - (u (i + 2) - 2 * u i + u (i - 2)) / (4 * h ^ 2) := by
  simp only [momentumOp_apply, centralDiff_apply]
  have h1 : i + 1 + 1 = i + 2 := by ring
  have h2 : i + 1 - 1 = i := by ring
  have h3 : i - 1 + 1 = i := by ring
  have h4 : i - 1 - 1 = i - 2 := by ring
  rw [h1, h2, h3, h4]
  by_cases hh : h = 0
  · simp [hh]
  · field_simp [hh]
    ring

/-- Centered third-order dispersive spatial difference
$(u_{i+2} - 2 u_{i+1} + 2 u_{i-1} - u_{i-2}) / (2h^3)$. -/
noncomputable def thirdDiff (h : ℝ) (u : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  (u (i + 2) - 2 * u (i + 1) + 2 * u (i - 1) - u (i - 2)) / (2 * h ^ 3)

theorem thirdDiff_def (h : ℝ) (u : ZMod M → ℝ) :
    thirdDiff h u =
      fun i ↦ (u (i + 2) - 2 * u (i + 1) + 2 * u (i - 1) - u (i - 2)) / (2 * h ^ 3) := by rfl

@[simp]
theorem thirdDiff_apply (h : ℝ) (u : ZMod M → ℝ) (i : ZMod M) :
    thirdDiff h u i =
      (u (i + 2) - 2 * u (i + 1) + 2 * u (i - 1) - u (i - 2)) / (2 * h ^ 3) := by rfl

/-- Conservative half-cell density flux $(u_{i+1} + u_i)(\rho_{i+1} + \rho_i)$. -/
def densityFlux (u ρ : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  (u (i + 1) + u i) * (ρ (i + 1) + ρ i)

theorem densityFlux_def (u ρ : ZMod M → ℝ) :
    densityFlux u ρ = fun i ↦ (u (i + 1) + u i) * (ρ (i + 1) + ρ i) := by rfl

@[simp]
theorem densityFlux_apply (u ρ : ZMod M → ℝ) (i : ZMod M) :
    densityFlux u ρ i = (u (i + 1) + u i) * (ρ (i + 1) + ρ i) := by rfl

/-- Conservative discrete divergence of $\rho u$:
$[(u_{i+1} + u_i)(\rho_{i+1} + \rho_i) - (u_i + u_{i-1})(\rho_i + \rho_{i-1})] / (4h)$. -/
noncomputable def densityDiv (h : ℝ) (u ρ : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  (densityFlux u ρ i - densityFlux u ρ (i - 1)) / (4 * h)

theorem densityDiv_def (h : ℝ) (u ρ : ZMod M → ℝ) :
    densityDiv h u ρ = fun i ↦ (densityFlux u ρ i - densityFlux u ρ (i - 1)) / (4 * h) := by rfl

@[simp]
theorem densityDiv_apply (h : ℝ) (u ρ : ZMod M → ℝ) (i : ZMod M) :
    densityDiv h u ρ i = (densityFlux u ρ i - densityFlux u ρ (i - 1)) / (4 * h) := by rfl

/-- Expanded form of `densityDiv` matching the explicit two-term notation in the scheme. -/
theorem densityDiv_eq_expanded (h : ℝ) (u ρ : ZMod M → ℝ) (i : ZMod M) :
    densityDiv h u ρ i =
      ((u (i + 1) + u i) * (ρ (i + 1) + ρ i) -
        (u (i - 1) + u i) * (ρ (i - 1) + ρ i)) / (4 * h) := by
  simp only [densityDiv_apply, densityFlux_apply, sub_add_cancel]
  ring

/-- Skew-symmetric discrete momentum advection
$[(m_{i+1} u_{i+1} - m_{i-1} u_{i-1}) + m_i (u_{i+1} - u_{i-1})] / (2h)$. -/
noncomputable def momentumAdv (h : ℝ) (u m : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  ((m (i + 1) * u (i + 1) - m (i - 1) * u (i - 1)) +
    m i * (u (i + 1) - u (i - 1))) / (2 * h)

theorem momentumAdv_def (h : ℝ) (u m : ZMod M → ℝ) :
    momentumAdv h u m =
      fun i ↦ ((m (i + 1) * u (i + 1) - m (i - 1) * u (i - 1)) +
        m i * (u (i + 1) - u (i - 1))) / (2 * h) := by rfl

@[simp]
theorem momentumAdv_apply (h : ℝ) (u m : ZMod M → ℝ) (i : ZMod M) :
    momentumAdv h u m i =
      ((m (i + 1) * u (i + 1) - m (i - 1) * u (i - 1)) +
        m i * (u (i + 1) - u (i - 1))) / (2 * h) := by rfl

/-- Spatial right-hand side for the discrete momentum evolution in the R2CH difference schemes,
obtained by moving the $\sigma$-advection term to the right-hand side. -/
noncomputable def r2chSpatialRhs (σ A μ Ω h : ℝ) (u m ρ : ZMod M → ℝ) (i : ZMod M) : ℝ :=
  -σ * momentumAdv h u m i
    - 3 * (1 - σ) / (4 * h) * (u (i + 1) ^ 2 - u (i - 1) ^ 2)
    + A / (2 * h) * (u (i + 1) - u (i - 1))
    - μ * thirdDiff h u i
    - (1 - 2 * Ω * A) / (4 * h) * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2)
    + Ω / (2 * h) * ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1))

theorem r2chSpatialRhs_def (σ A μ Ω h : ℝ) (u m ρ : ZMod M → ℝ) :
    r2chSpatialRhs σ A μ Ω h u m ρ = fun i ↦
      -σ * momentumAdv h u m i
        - 3 * (1 - σ) / (4 * h) * (u (i + 1) ^ 2 - u (i - 1) ^ 2)
        + A / (2 * h) * (u (i + 1) - u (i - 1))
        - μ * thirdDiff h u i
        - (1 - 2 * Ω * A) / (4 * h) * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2)
        + Ω / (2 * h) * ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1)) := by rfl

@[simp]
theorem r2chSpatialRhs_apply (σ A μ Ω h : ℝ) (u m ρ : ZMod M → ℝ) (i : ZMod M) :
    r2chSpatialRhs σ A μ Ω h u m ρ i =
      -σ * momentumAdv h u m i
        - 3 * (1 - σ) / (4 * h) * (u (i + 1) ^ 2 - u (i - 1) ^ 2)
        + A / (2 * h) * (u (i + 1) - u (i - 1))
        - μ * thirdDiff h u i
        - (1 - 2 * Ω * A) / (4 * h) * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2)
        + Ω / (2 * h) * ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1)) := by rfl

end Pointwise

/-! ### Linearity and periodic summation-by-parts identities -/

section Linearity

variable {M : ℕ}

/-- `centralDiff` is additive in the grid function. -/
theorem centralDiff_add (h : ℝ) (u w : ZMod M → ℝ) (i : ZMod M) :
    centralDiff h (fun j ↦ u j + w j) i = centralDiff h u i + centralDiff h w i := by
  simp only [centralDiff_apply]
  ring

/-- `centralDiff` is subtractive in the grid function. -/
theorem centralDiff_sub (h : ℝ) (u w : ZMod M → ℝ) (i : ZMod M) :
    centralDiff h (fun j ↦ u j - w j) i = centralDiff h u i - centralDiff h w i := by
  simp only [centralDiff_apply]
  ring

/-- `centralDiff` scales homogeneously in the grid function. -/
theorem centralDiff_smul (h c : ℝ) (u : ZMod M → ℝ) (i : ZMod M) :
    centralDiff h (fun j ↦ c * u j) i = c * centralDiff h u i := by
  simp only [centralDiff_apply]
  ring

/-- `momentumOp` is additive in the grid function. -/
theorem momentumOp_add (h : ℝ) (u w : ZMod M → ℝ) (i : ZMod M) :
    momentumOp h (fun j ↦ u j + w j) i = momentumOp h u i + momentumOp h w i := by
  simp only [momentumOp_apply, centralDiff_apply]
  ring

/-- `momentumOp` is subtractive in the grid function. -/
theorem momentumOp_sub (h : ℝ) (u w : ZMod M → ℝ) (i : ZMod M) :
    momentumOp h (fun j ↦ u j - w j) i = momentumOp h u i - momentumOp h w i := by
  simp only [momentumOp_apply, centralDiff_apply]
  ring

/-- `momentumOp` scales homogeneously in the grid function. -/
theorem momentumOp_smul (h c : ℝ) (u : ZMod M → ℝ) (i : ZMod M) :
    momentumOp h (fun j ↦ c * u j) i = c * momentumOp h u i := by
  simp only [momentumOp_apply, centralDiff_apply]
  ring

end Linearity

section InvariantsAndSBP

variable {M : ℕ} [NeZero M]

/-! ### Discrete invariants and exact energy-balance residuals -/

/-- Discrete mass $I_1 = \sum_i \rho_i$ on the periodic grid `ZMod M`. -/
def discreteMass (ρ : ZMod M → ℝ) : ℝ :=
  ∑ i : ZMod M, ρ i

theorem discreteMass_def (ρ : ZMod M → ℝ) :
    discreteMass ρ = ∑ i : ZMod M, ρ i := by rfl

/-- Discrete momentum $I_2 = \sum_i (u_i + \Omega \rho_i^2)$ on the periodic grid `ZMod M`. -/
def discreteMomentum (Ω : ℝ) (u ρ : ZMod M → ℝ) : ℝ :=
  ∑ i : ZMod M, (u i + Ω * ρ i ^ 2)

theorem discreteMomentum_def (Ω : ℝ) (u ρ : ZMod M → ℝ) :
    discreteMomentum Ω u ρ = ∑ i : ZMod M, (u i + Ω * ρ i ^ 2) := by rfl

/-- Discrete energy $E = \frac{1}{2} \sum_i (u_i^2 + v_i^2 + (1 - 2 \Omega A) \rho_i^2)$
with $v = \mathrm{centralDiff}\,h\,u$. -/
noncomputable def discreteEnergy (h A Ω : ℝ) (u ρ : ZMod M → ℝ) : ℝ :=
  (1 / 2) * ∑ i : ZMod M, (u i ^ 2 + centralDiff h u i ^ 2 + (1 - 2 * Ω * A) * ρ i ^ 2)

theorem discreteEnergy_def (h A Ω : ℝ) (u ρ : ZMod M → ℝ) :
    discreteEnergy h A Ω u ρ =
      (1 / 2) * ∑ i : ZMod M, (u i ^ 2 + centralDiff h u i ^ 2 + (1 - 2 * Ω * A) * ρ i ^ 2) := by
  rfl

/-- Discrete third-order quantity
$H = \sum_i (u_i^3 + u_i v_i^2 - A u_i^2 - \mu v_i^2 + u_i \rho_i^2)$
with $v = \mathrm{centralDiff}\,h\,u$. -/
noncomputable def discreteThirdInvariant (h A μ : ℝ) (u ρ : ZMod M → ℝ) : ℝ :=
  ∑ i : ZMod M,
    (u i ^ 3 + u i * centralDiff h u i ^ 2 - A * u i ^ 2
      - μ * centralDiff h u i ^ 2 + u i * ρ i ^ 2)

theorem discreteThirdInvariant_def (h A μ : ℝ) (u ρ : ZMod M → ℝ) :
    discreteThirdInvariant h A μ u ρ =
      ∑ i : ZMod M,
        (u i ^ 3 + u i * centralDiff h u i ^ 2 - A * u i ^ 2
          - μ * centralDiff h u i ^ 2 + u i * ρ i ^ 2) := by rfl

/-- Energy-balance residual contributed by the non-conservative $(1 - \sigma) u u_x$ term. -/
noncomputable def sigmaEnergyResidual (σ h : ℝ) (u : ZMod M → ℝ) : ℝ :=
  -(3 * (1 - σ) / (4 * h)) * ∑ i : ZMod M, u i * (u (i + 1) ^ 2 - u (i - 1) ^ 2)

theorem sigmaEnergyResidual_def (σ h : ℝ) (u : ZMod M → ℝ) :
    sigmaEnergyResidual σ h u =
      -(3 * (1 - σ) / (4 * h)) * ∑ i : ZMod M, u i * (u (i + 1) ^ 2 - u (i - 1) ^ 2) := by rfl

@[simp]
theorem sigmaEnergyResidual_one (h : ℝ) (u : ZMod M → ℝ) :
    sigmaEnergyResidual 1 h u = 0 := by
  simp [sigmaEnergyResidual_def]

/-- Energy-balance residual contributed by the discrete rotational coupling term
$(\Omega / (2h)) \sum_i u_i \rho_i [(u_{i+1} + u_i)(\rho_{i+1} + \rho_i)
 - (u_{i-1} + u_i)(\rho_{i-1} + \rho_i)]$. -/
noncomputable def omegaEnergyResidual (Ω h : ℝ) (u ρ : ZMod M → ℝ) : ℝ :=
  (Ω / (2 * h)) * ∑ i : ZMod M, u i * ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1))

theorem omegaEnergyResidual_def (Ω h : ℝ) (u ρ : ZMod M → ℝ) :
    omegaEnergyResidual Ω h u ρ =
      (Ω / (2 * h)) * ∑ i : ZMod M, u i * ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1)) := by
  rfl

@[simp]
theorem omegaEnergyResidual_zero (h : ℝ) (u ρ : ZMod M → ℝ) :
    omegaEnergyResidual 0 h u ρ = 0 := by
  simp [omegaEnergyResidual_def]

/-- Shift invariance of finite sums on `ZMod M` under translation by `k`. -/
theorem sum_shift_add (f : ZMod M → ℝ) (k : ZMod M) :
    ∑ i : ZMod M, f (i + k) = ∑ i : ZMod M, f i :=
  Fintype.sum_equiv (Equiv.addRight k) (fun i ↦ f (i + k)) f (fun _ ↦ rfl)

/-- Shift invariance of finite sums on `ZMod M` under subtraction of `k`. -/
theorem sum_shift_sub (f : ZMod M → ℝ) (k : ZMod M) :
    ∑ i : ZMod M, f (i - k) = ∑ i : ZMod M, f i :=
  Fintype.sum_equiv (Equiv.subRight k) (fun i ↦ f (i - k)) f (fun _ ↦ rfl)

/-- Any periodic difference $f(i + k) - f(i - k)$ sums to zero over `ZMod M`. -/
theorem sum_shift_add_sub_shift_sub (f : ZMod M → ℝ) (k : ZMod M) :
    ∑ i : ZMod M, (f (i + k) - f (i - k)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_shift_add, sum_shift_sub, sub_self]

/-- The periodic sum of `centralDiff h u` vanishes identically. -/
theorem sum_centralDiff_eq_zero (h : ℝ) (u : ZMod M → ℝ) :
    ∑ i : ZMod M, centralDiff h u i = 0 := by
  simp only [centralDiff_apply, ← Finset.sum_div, sum_shift_add_sub_shift_sub, zero_div]

/-- Skew-symmetry of the periodic centered first difference:
$\sum_i a_i (D_1 b)_i = -\sum_i (D_1 a)_i b_i$. -/
theorem sum_mul_centralDiff (h : ℝ) (a b : ZMod M → ℝ) :
    ∑ i : ZMod M, a i * centralDiff h b i = -∑ i : ZMod M, centralDiff h a i * b i := by
  have h1 : ∑ i : ZMod M, a i * b (i + 1) = ∑ i : ZMod M, a (i - 1) * b i := by
    simpa [sub_add_cancel] using
      (sum_shift_sub (fun i : ZMod M ↦ a i * b (i + 1)) 1).symm
  have h2 : ∑ i : ZMod M, a i * b (i - 1) = ∑ i : ZMod M, a (i + 1) * b i := by
    simpa [add_sub_cancel_right] using
      (sum_shift_add (fun i : ZMod M ↦ a i * b (i - 1)) 1).symm
  have hnum :
      ∑ i : ZMod M, a i * (b (i + 1) - b (i - 1)) =
        -∑ i : ZMod M, (a (i + 1) - a (i - 1)) * b i := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2]
    ring
  calc
    ∑ i : ZMod M, a i * centralDiff h b i
      = (∑ i : ZMod M, a i * (b (i + 1) - b (i - 1))) / (2 * h) := by
          simp_rw [centralDiff_apply, ← mul_div_assoc]
          rw [← Finset.sum_div]
    _ = -(∑ i : ZMod M, (a (i + 1) - a (i - 1)) * b i) / (2 * h) := by rw [hnum]
    _ = -∑ i : ZMod M, centralDiff h a i * b i := by
          simp_rw [centralDiff_apply, div_mul_eq_mul_div]
          rw [← Finset.sum_div, neg_div]

/-- Self-pairing of a grid function with its centered first difference vanishes:
$\sum_i a_i (D_1 a)_i = 0$. -/
theorem sum_mul_centralDiff_self (h : ℝ) (a : ZMod M → ℝ) :
    ∑ i : ZMod M, a i * centralDiff h a i = 0 := by
  have hskew := sum_mul_centralDiff h a a
  have hcomm : ∑ i : ZMod M, centralDiff h a i * a i = ∑ i : ZMod M, a i * centralDiff h a i := by
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith

/-- Periodic sum of the discrete momentum equals the periodic sum of velocity:
$\sum_i m_i = \sum_i u_i$. -/
theorem sum_momentumOp_eq_sum (h : ℝ) (u : ZMod M → ℝ) :
    ∑ i : ZMod M, momentumOp h u i = ∑ i : ZMod M, u i := by
  simp only [momentumOp_apply, Finset.sum_sub_distrib, sum_centralDiff_eq_zero, sub_zero]

/-- Periodic pairing of velocity and discrete momentum satisfies
$\sum_i u_i m_i = \sum_i (u_i^2 + v_i^2)$ where $v = \mathrm{centralDiff}\,h\,u$. -/
theorem sum_mul_momentumOp (h : ℝ) (u w : ZMod M → ℝ) :
    ∑ i : ZMod M, u i * momentumOp h w i =
      ∑ i : ZMod M, (u i * w i + centralDiff h u i * centralDiff h w i) := by
  simp only [momentumOp_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_mul_centralDiff]
  ring

/-- Vanishing of the momentum-velocity-gradient pairing $\sum_i m_i v_i = 0$
when $m = \mathrm{momentumOp}\,h\,u$ and $v = \mathrm{centralDiff}\,h\,u$. -/
theorem sum_momentumOp_mul_centralDiff_eq_zero (h : ℝ) (u : ZMod M → ℝ) :
    ∑ i : ZMod M, momentumOp h u i * centralDiff h u i = 0 := by
  have h1 : ∑ i : ZMod M, u i * centralDiff h u i = 0 := sum_mul_centralDiff_self h u
  have h2 : ∑ i : ZMod M, centralDiff h (centralDiff h u) i * centralDiff h u i = 0 := by
    have hs := sum_mul_centralDiff_self h (centralDiff h u)
    simpa [mul_comm] using hs
  simp only [momentumOp_apply, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]

/-- Periodic sum of `densityDiv h u ρ` vanishes identically by telescoping. -/
theorem sum_densityDiv_eq_zero (h : ℝ) (u ρ : ZMod M → ℝ) :
    ∑ i : ZMod M, densityDiv h u ρ i = 0 := by
  simp only [densityDiv_apply, ← Finset.sum_div, Finset.sum_sub_distrib, sum_shift_sub,
    sub_self, zero_div]

/-- Periodic sum of `thirdDiff h u` vanishes identically. -/
theorem sum_thirdDiff_eq_zero (h : ℝ) (u : ZMod M → ℝ) :
    ∑ i : ZMod M, thirdDiff h u i = 0 := by
  have hnum :
      ∑ i : ZMod M, (u (i + 2) - 2 * u (i + 1) + 2 * u (i - 1) - u (i - 2)) = 0 := by
    have hsplit :
        ∀ i : ZMod M,
          u (i + 2) - 2 * u (i + 1) + 2 * u (i - 1) - u (i - 2) =
            (u (i + 2) - u (i - 2)) - 2 * (u (i + 1) - u (i - 1)) := fun i ↦ by ring
    simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_shift_add, sum_shift_sub, sum_shift_add, sum_shift_sub]
    ring
  simp only [thirdDiff_apply, ← Finset.sum_div, hnum, zero_div]

/-- Skew-symmetry of `thirdDiff`: $\sum_i u_i (\mathrm{thirdDiff}\,h\,u)_i = 0$. -/
theorem sum_mul_thirdDiff_eq_zero (h : ℝ) (u : ZMod M → ℝ) :
    ∑ i : ZMod M, u i * thirdDiff h u i = 0 := by
  have h2 : ∑ i : ZMod M, u i * u (i + 2) = ∑ i : ZMod M, u i * u (i - 2) := by
    calc
      ∑ i : ZMod M, u i * u (i + 2)
        = ∑ i : ZMod M, u (i - 2) * u (i - 2 + 2) := (sum_shift_sub _ 2).symm
      _ = ∑ i : ZMod M, u i * u (i - 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_add_cancel, mul_comm]
  have h1 : ∑ i : ZMod M, u i * u (i + 1) = ∑ i : ZMod M, u i * u (i - 1) := by
    calc
      ∑ i : ZMod M, u i * u (i + 1)
        = ∑ i : ZMod M, u (i - 1) * u (i - 1 + 1) := (sum_shift_sub _ 1).symm
      _ = ∑ i : ZMod M, u i * u (i - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_add_cancel, mul_comm]
  have hnum :
      ∑ i : ZMod M, u i * (u (i + 2) - 2 * u (i + 1) + 2 * u (i - 1) - u (i - 2)) = 0 := by
    have hsplit :
        ∀ i : ZMod M,
          u i * (u (i + 2) - 2 * u (i + 1) + 2 * u (i - 1) - u (i - 2)) =
            (u i * u (i + 2) - u i * u (i - 2))
              - 2 * (u i * u (i + 1) - u i * u (i - 1)) := fun i ↦ by ring
    simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h1, sub_self, mul_zero]
  simp_rw [thirdDiff_apply, ← mul_div_assoc]
  rw [← Finset.sum_div, hnum, zero_div]

/-- Skew-symmetry of the discrete momentum advection operator against velocity:
$\sum_i u_i (\mathrm{momentumAdv}\,h\,u\,m)_i = 0$ for arbitrary periodic $u, m$. -/
theorem sum_mul_momentumAdv_eq_zero (h : ℝ) (u m : ZMod M → ℝ) :
    ∑ i : ZMod M, u i * momentumAdv h u m i = 0 := by
  have h1 : ∑ i : ZMod M, u i * (m (i + 1) * u (i + 1)) =
      ∑ i : ZMod M, m i * u i * u (i - 1) := by
    calc
      ∑ i : ZMod M, u i * (m (i + 1) * u (i + 1))
        = ∑ i : ZMod M, u (i - 1) * (m (i - 1 + 1) * u (i - 1 + 1)) := (sum_shift_sub _ 1).symm
      _ = ∑ i : ZMod M, m i * u i * u (i - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_add_cancel]
          ring
  have h2 : ∑ i : ZMod M, u i * (m (i - 1) * u (i - 1)) =
      ∑ i : ZMod M, m i * u i * u (i + 1) := by
    calc
      ∑ i : ZMod M, u i * (m (i - 1) * u (i - 1))
        = ∑ i : ZMod M, u (i + 1) * (m (i + 1 - 1) * u (i + 1 - 1)) := (sum_shift_add _ 1).symm
      _ = ∑ i : ZMod M, m i * u i * u (i + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [add_sub_cancel_right]
          ring
  have hnum :
      ∑ i : ZMod M, u i * ((m (i + 1) * u (i + 1) - m (i - 1) * u (i - 1)) +
        m i * (u (i + 1) - u (i - 1))) = 0 := by
    have hexp :
        ∀ i : ZMod M,
          u i * ((m (i + 1) * u (i + 1) - m (i - 1) * u (i - 1)) +
            m i * (u (i + 1) - u (i - 1))) =
            (u i * (m (i + 1) * u (i + 1)) - u i * (m (i - 1) * u (i - 1))) +
              (m i * u i * u (i + 1) - m i * u i * u (i - 1)) := fun i ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
    ring
  simp_rw [momentumAdv_apply, ← mul_div_assoc]
  rw [← Finset.sum_div, hnum, zero_div]

/-- Periodic sum of `momentumAdv h u (momentumOp h u)` vanishes identically. -/
theorem sum_momentumAdv_eq_zero (h : ℝ) (u : ZMod M → ℝ) :
    ∑ i : ZMod M, momentumAdv h u (momentumOp h u) i = 0 := by
  have h1 : ∑ i : ZMod M,
      (momentumOp h u (i + 1) * u (i + 1) - momentumOp h u (i - 1) * u (i - 1)) = 0 :=
    sum_shift_add_sub_shift_sub (fun i ↦ momentumOp h u i * u i) 1
  have h2 : ∑ i : ZMod M, momentumOp h u i * (u (i + 1) - u (i - 1)) / (2 * h) = 0 := by
    simpa [centralDiff_apply, mul_div_assoc] using sum_momentumOp_mul_centralDiff_eq_zero h u
  calc
    ∑ i : ZMod M, momentumAdv h u (momentumOp h u) i
      = (∑ i : ZMod M,
          (momentumOp h u (i + 1) * u (i + 1) - momentumOp h u (i - 1) * u (i - 1))) / (2 * h) +
        ∑ i : ZMod M, momentumOp h u i * (u (i + 1) - u (i - 1)) / (2 * h) := by
          simp only [momentumAdv_apply, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ = 0 := by rw [h1, h2]; ring

/-- Density-flux pairing identity:
$\sum_i \rho_i \, \mathrm{densityDiv}\,h\,u\,\rho\,i
  = -\sum_i u_i (\rho_{i+1}^2 - \rho_{i-1}^2) / (4h)
  = \sum_i \rho_i^2 (u_{i+1} - u_{i-1}) / (4h)$. -/
theorem sum_rho_mul_densityDiv_eq (h : ℝ) (u ρ : ZMod M → ℝ) :
    ∑ i : ZMod M, ρ i * densityDiv h u ρ i =
      -(∑ i : ZMod M, u i * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2)) / (4 * h) := by
  have hshift :
      ∑ i : ZMod M, ρ i * densityFlux u ρ (i - 1) =
        ∑ i : ZMod M, ρ (i + 1) * densityFlux u ρ i := by
    calc
      ∑ i : ZMod M, ρ i * densityFlux u ρ (i - 1)
        = ∑ i : ZMod M, ρ (i + 1) * densityFlux u ρ (i + 1 - 1) := (sum_shift_add _ 1).symm
      _ = ∑ i : ZMod M, ρ (i + 1) * densityFlux u ρ i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_cancel_right]
  have htel : ∑ i : ZMod M, (ρ i ^ 2 * u i - ρ (i + 1) ^ 2 * u (i + 1)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_shift_add (fun i ↦ ρ i ^ 2 * u i) 1, sub_self]
  have hcross : ∑ i : ZMod M, ρ i ^ 2 * u (i + 1) = ∑ i : ZMod M, u i * ρ (i - 1) ^ 2 := by
    calc
      ∑ i : ZMod M, ρ i ^ 2 * u (i + 1)
        = ∑ i : ZMod M, ρ (i - 1) ^ 2 * u (i - 1 + 1) := (sum_shift_sub _ 1).symm
      _ = ∑ i : ZMod M, u i * ρ (i - 1) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [sub_add_cancel, mul_comm]
  have hnum :
      ∑ i : ZMod M, ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1)) =
        -∑ i : ZMod M, u i * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2) := by
    calc
      ∑ i : ZMod M, ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1))
        = ∑ i : ZMod M, (ρ i - ρ (i + 1)) * densityFlux u ρ i := by
            simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, hshift]
      _ = ∑ i : ZMod M,
            ((ρ i ^ 2 * u i - ρ (i + 1) ^ 2 * u (i + 1)) +
              (ρ i ^ 2 * u (i + 1) - u i * ρ (i + 1) ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [densityFlux_apply]
            ring
      _ = ∑ i : ZMod M, (u i * ρ (i - 1) ^ 2 - u i * ρ (i + 1) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, htel, zero_add, hcross]
      _ = -∑ i : ZMod M, u i * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2) := by
            simp only [mul_sub, Finset.sum_sub_distrib]
            ring
  calc
    ∑ i : ZMod M, ρ i * densityDiv h u ρ i
      = (∑ i : ZMod M, ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1))) / (4 * h) := by
          simp_rw [densityDiv_apply, ← mul_div_assoc]
          rw [← Finset.sum_div]
    _ = -(∑ i : ZMod M, u i * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2)) / (4 * h) := by rw [hnum]

/-- Equivalent form of the density-flux pairing identity:
$\sum_i \rho_i [(u_{i-1} + u_i)(\rho_{i-1} + \rho_i)
  - (u_{i+1} + u_i)(\rho_{i+1} + \rho_i)] / (4h)
  = \sum_i \rho_i^2 (u_{i-1} - u_{i+1}) / (4h)$. -/
theorem sum_neg_rho_mul_densityDiv_eq_rho_sq (h : ℝ) (u ρ : ZMod M → ℝ) :
    -∑ i : ZMod M, ρ i * densityDiv h u ρ i =
      ∑ i : ZMod M, ρ i ^ 2 * ((u (i - 1) - u (i + 1)) / (4 * h)) := by
  rw [sum_rho_mul_densityDiv_eq]
  have h1 : ∑ i : ZMod M, u i * ρ (i + 1) ^ 2 = ∑ i : ZMod M, ρ i ^ 2 * u (i - 1) := by
    calc
      ∑ i : ZMod M, u i * ρ (i + 1) ^ 2
        = ∑ i : ZMod M, u (i - 1) * ρ (i - 1 + 1) ^ 2 := (sum_shift_sub _ 1).symm
      _ = ∑ i : ZMod M, ρ i ^ 2 * u (i - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [sub_add_cancel, mul_comm]
  have h2 : ∑ i : ZMod M, u i * ρ (i - 1) ^ 2 = ∑ i : ZMod M, ρ i ^ 2 * u (i + 1) := by
    calc
      ∑ i : ZMod M, u i * ρ (i - 1) ^ 2
        = ∑ i : ZMod M, u (i + 1) * ρ (i + 1 - 1) ^ 2 := (sum_shift_add _ 1).symm
      _ = ∑ i : ZMod M, ρ i ^ 2 * u (i + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_cancel_right, mul_comm]
  have hnum :
      ∑ i : ZMod M, u i * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2) =
        ∑ i : ZMod M, ρ i ^ 2 * (u (i - 1) - u (i + 1)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
  simp_rw [← mul_div_assoc]
  rw [neg_div, neg_neg, ← Finset.sum_div, hnum]

/-- Periodic sum of the discrete momentum right-hand side reduces purely to the rotational
density-flux pairing:
$\sum_i \mathrm{r2chSpatialRhs}_i = 2 \Omega \sum_i \rho_i \, \mathrm{densityDiv}_i$. -/
theorem sum_r2chSpatialRhs_eq (σ A μ Ω h : ℝ) (u ρ : ZMod M → ℝ) :
    ∑ i : ZMod M, r2chSpatialRhs σ A μ Ω h u (momentumOp h u) ρ i =
      2 * Ω * ∑ i : ZMod M, ρ i * densityDiv h u ρ i := by
  have h_adv : ∑ i : ZMod M, momentumAdv h u (momentumOp h u) i = 0 :=
    sum_momentumAdv_eq_zero h u
  have h_u2 : ∑ i : ZMod M, (u (i + 1) ^ 2 - u (i - 1) ^ 2) = 0 :=
    sum_shift_add_sub_shift_sub (fun i ↦ u i ^ 2) 1
  have h_u : ∑ i : ZMod M, (u (i + 1) - u (i - 1)) = 0 :=
    sum_shift_add_sub_shift_sub u 1
  have h_third : ∑ i : ZMod M, thirdDiff h u i = 0 := sum_thirdDiff_eq_zero h u
  have h_r2 : ∑ i : ZMod M, (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2) = 0 :=
    sum_shift_add_sub_shift_sub (fun i ↦ ρ i ^ 2) 1
  have h_om :
      ∑ i : ZMod M, Ω / (2 * h) * ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1)) =
        2 * Ω * ∑ i : ZMod M, ρ i * densityDiv h u ρ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [densityDiv_apply]
    ring
  simp only [r2chSpatialRhs_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h_adv, h_u2, h_u, h_third, h_r2, h_om]
  ring

/-- Exact discrete energy-balance algebraic identity:
$\sum_i u_i \, \mathrm{r2chSpatialRhs}_i - (1 - 2\Omega A) \sum_i \rho_i \, \mathrm{densityDiv}_i
  = \mathrm{sigmaEnergyResidual} + \mathrm{omegaEnergyResidual}$. -/
theorem sum_mul_r2chSpatialRhs_add_densityDiv (σ A μ Ω h : ℝ) (u m ρ : ZMod M → ℝ) :
    ∑ i : ZMod M, u i * r2chSpatialRhs σ A μ Ω h u m ρ i
      - (1 - 2 * Ω * A) * ∑ i : ZMod M, ρ i * densityDiv h u ρ i =
      sigmaEnergyResidual σ h u + omegaEnergyResidual Ω h u ρ := by
  have h_adv : ∑ i : ZMod M, u i * momentumAdv h u m i = 0 :=
    sum_mul_momentumAdv_eq_zero h u m
  have h_lin : ∑ i : ZMod M, u i * (u (i + 1) - u (i - 1)) = 0 := by
    have h1 : ∑ i : ZMod M, u i * u (i + 1) = ∑ i : ZMod M, u i * u (i - 1) := by
      calc
        ∑ i : ZMod M, u i * u (i + 1)
          = ∑ i : ZMod M, u (i - 1) * u (i - 1 + 1) := (sum_shift_sub _ 1).symm
        _ = ∑ i : ZMod M, u i * u (i - 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [sub_add_cancel, mul_comm]
    simp only [mul_sub, Finset.sum_sub_distrib, h1, sub_self]
  have h_third : ∑ i : ZMod M, u i * thirdDiff h u i = 0 := sum_mul_thirdDiff_eq_zero h u
  have h_rho := sum_rho_mul_densityDiv_eq h u ρ
  have hexp :
      ∀ i : ZMod M,
        u i * r2chSpatialRhs σ A μ Ω h u m ρ i =
          (-σ) * (u i * momentumAdv h u m i)
          - (3 * (1 - σ) / (4 * h)) * (u i * (u (i + 1) ^ 2 - u (i - 1) ^ 2))
          + (A / (2 * h)) * (u i * (u (i + 1) - u (i - 1)))
          - μ * (u i * thirdDiff h u i)
          - ((1 - 2 * Ω * A) / (4 * h)) * (u i * (ρ (i + 1) ^ 2 - ρ (i - 1) ^ 2))
          + (Ω / (2 * h)) * (u i * ρ i * (densityFlux u ρ i - densityFlux u ρ (i - 1))) := by
    intro i
    simp only [r2chSpatialRhs_apply]
    ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h_adv, h_lin, h_third, h_rho, sigmaEnergyResidual_def, omegaEnergyResidual_def]
  ring

end InvariantsAndSBP

/-! ### Section 4: Symmetric circulant strictly diagonally dominant momentum matrix `B` -/

/-- Generator vector of the periodic centered-difference matrix on `ZMod M`. -/
noncomputable def centralDiffCirculantVec (M : ℕ) (h : ℝ) (k : ZMod M) : ℝ :=
  (if k = -1 then 1 / (2 * h) else 0) - (if k = 1 then 1 / (2 * h) else 0)

theorem centralDiffCirculantVec_def (M : ℕ) (h : ℝ) :
    centralDiffCirculantVec M h =
      fun k ↦ (if k = -1 then 1 / (2 * h) else 0) - (if k = 1 then 1 / (2 * h) else 0) := by rfl

@[simp]
theorem centralDiffCirculantVec_apply (M : ℕ) (h : ℝ) (k : ZMod M) :
    centralDiffCirculantVec M h k =
      (if k = -1 then 1 / (2 * h) else 0) - (if k = 1 then 1 / (2 * h) else 0) := by rfl

/-- Circulant matrix representing `centralDiff h` on `ZMod M → ℝ`. -/
noncomputable def centralDiffMatrix (M : ℕ) (h : ℝ) : Matrix (ZMod M) (ZMod M) ℝ :=
  Matrix.circulant (centralDiffCirculantVec M h)

theorem centralDiffMatrix_def (M : ℕ) (h : ℝ) :
    centralDiffMatrix M h = Matrix.circulant (centralDiffCirculantVec M h) := by rfl

@[simp]
theorem centralDiffMatrix_apply (M : ℕ) (h : ℝ) (i j : ZMod M) :
    centralDiffMatrix M h i j = centralDiffCirculantVec M h (i - j) := by rfl

/-- `centralDiffMatrix M h` is skew-symmetric: $D^\top = -D$. -/
theorem transpose_centralDiffMatrix (M : ℕ) (h : ℝ) :
    (centralDiffMatrix M h)ᵀ = -centralDiffMatrix M h := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, centralDiffMatrix_apply,
    centralDiffCirculantVec_apply]
  have h1 : j - i = -1 ↔ i - j = 1 := by
    constructor <;> intro hk
    · calc i - j = -(j - i) := by ring
        _ = -(-1) := by rw [hk]
        _ = 1 := by ring
    · calc j - i = -(i - j) := by ring
        _ = -1 := by rw [hk]
  have h2 : j - i = 1 ↔ i - j = -1 := by
    constructor <;> intro hk
    · calc i - j = -(j - i) := by ring
        _ = -1 := by rw [hk]
    · calc j - i = -(i - j) := by ring
        _ = -(-1) := by rw [hk]
        _ = 1 := by ring
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  ring

/-- Action of `centralDiffMatrix M h` on a periodic grid vector equals `centralDiff h`. -/
theorem centralDiffMatrix_mulVec {M : ℕ} [NeZero M] (h : ℝ) (u : ZMod M → ℝ) :
    centralDiffMatrix M h *ᵥ u = centralDiff h u := by
  ext i
  simp only [mulVec, dotProduct, centralDiffMatrix_apply, centralDiffCirculantVec_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, centralDiff_apply]
  have h1 : ∑ j : ZMod M, (if i - j = -1 then 1 / (2 * h) * u j else 0) =
      1 / (2 * h) * u (i + 1) := by
    rw [Finset.sum_eq_single (i + 1)]
    · simp
    · intro j _ hj
      have hne : i - j ≠ -1 := by
        intro heq
        apply hj
        calc j = i - (i - j) := by ring
          _ = i - (-1) := by rw [heq]
          _ = i + 1 := by ring
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have h2 : ∑ j : ZMod M, (if i - j = 1 then 1 / (2 * h) * u j else 0) =
      1 / (2 * h) * u (i - 1) := by
    rw [Finset.sum_eq_single (i - 1)]
    · simp
    · intro j _ hj
      have hne : i - j ≠ 1 := by
        intro heq
        apply hj
        calc j = i - (i - j) := by ring
          _ = i - 1 := by rw [heq]
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [h1, h2]
  ring

/-- Generator vector of the symmetric circulant momentum matrix $\mathbf{B}$ on `ZMod M`,
valid uniformly for all $M \ge 1$. For $M \ge 5$, its entries are
$c[0] = 1 + 1/(2h^2)$, $c[2] = c[M - 2] = -1/(4h^2)$, and $0$ elsewhere. -/
noncomputable def momentumCirculantVec (M : ℕ) (h : ℝ) (k : ZMod M) : ℝ :=
  (if k = 0 then (1 : ℝ) + 1 / (2 * h ^ 2) else 0)
    - (if k = 2 then 1 / (4 * h ^ 2) else 0)
    - (if k = -2 then 1 / (4 * h ^ 2) else 0)

theorem momentumCirculantVec_def (M : ℕ) (h : ℝ) :
    momentumCirculantVec M h = fun k ↦
      (if k = 0 then (1 : ℝ) + 1 / (2 * h ^ 2) else 0)
        - (if k = 2 then 1 / (4 * h ^ 2) else 0)
        - (if k = -2 then 1 / (4 * h ^ 2) else 0) := by rfl

@[simp]
theorem momentumCirculantVec_apply (M : ℕ) (h : ℝ) (k : ZMod M) :
    momentumCirculantVec M h k =
      (if k = 0 then (1 : ℝ) + 1 / (2 * h ^ 2) else 0)
        - (if k = 2 then 1 / (4 * h ^ 2) else 0)
        - (if k = -2 then 1 / (4 * h ^ 2) else 0) := by rfl

/-- Symmetric circulant momentum matrix $\mathbf{B} = \mathrm{circ}(c)$ satisfying
$\mathbf{m} = \mathbf{B}\mathbf{u}$. -/
noncomputable def momentumMatrix (M : ℕ) (h : ℝ) : Matrix (ZMod M) (ZMod M) ℝ :=
  Matrix.circulant (momentumCirculantVec M h)

theorem momentumMatrix_def (M : ℕ) (h : ℝ) :
    momentumMatrix M h = Matrix.circulant (momentumCirculantVec M h) := by rfl

@[simp]
theorem momentumMatrix_apply (M : ℕ) (h : ℝ) (i j : ZMod M) :
    momentumMatrix M h i j = momentumCirculantVec M h (i - j) := by rfl

/-- Explicit generator entries of $\mathbf{B} = \mathrm{circ}(c)$ for $M \ge 5$:
$c[0] = 1 + 1/(2h^2)$, $c[2] = c[-2] = -1/(4h^2)$, and $c[k] = 0$ for $k \notin \{0, 2, -2\}$. -/
theorem momentumCirculantVec_of_five_le {M : ℕ} (hM : 5 ≤ M) (h : ℝ) :
    momentumCirculantVec M h 0 = 1 + 1 / (2 * h ^ 2) ∧
    momentumCirculantVec M h 2 = -(1 / (4 * h ^ 2)) ∧
    momentumCirculantVec M h (-2) = -(1 / (4 * h ^ 2)) ∧
    ∀ k : ZMod M, k ≠ 0 → k ≠ 2 → k ≠ -2 → momentumCirculantVec M h k = 0 := by
  have h20 : (2 : ZMod M) ≠ 0 := by
    intro h0
    have hdvd : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using h0)
    have hle : M ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hm20 : (-2 : ZMod M) ≠ 0 := by
    intro h0
    exact h20 (neg_eq_zero.mp h0)
  have h2m2 : (2 : ZMod M) ≠ -2 := by
    intro heq
    have h40 : (4 : ZMod M) = 0 := by
      calc (4 : ZMod M) = 2 + 2 := by ring
        _ = 2 + (-(-2)) := by ring
        _ = 2 - (-2) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    have hdvd : M ∣ 4 := (ZMod.natCast_eq_zero_iff 4 M).mp (by simpa using h40)
    have hle : M ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [momentumCirculantVec_apply, h20.symm, hm20.symm]
  · simp [momentumCirculantVec_apply, h20, h2m2]
  · simp [momentumCirculantVec_apply, hm20, h2m2.symm]
  · intro k hk0 hk2 hkm2
    simp [momentumCirculantVec_apply, hk0, hk2, hkm2]

/-- The momentum matrix $\mathbf{B}$ acts on any periodic grid vector as `momentumOp h`. -/
theorem momentumMatrix_mulVec {M : ℕ} [NeZero M] (h : ℝ) (u : ZMod M → ℝ) :
    momentumMatrix M h *ᵥ u = momentumOp h u := by
  ext i
  rw [momentumOp_eq_five_point]
  simp only [mulVec, dotProduct, momentumMatrix_apply, momentumCirculantVec_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  have h0 : ∑ j : ZMod M, (if i - j = 0 then (1 + 1 / (2 * h ^ 2)) * u j else 0) =
      (1 + 1 / (2 * h ^ 2)) * u i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [sub_ne_zero.mpr hj.symm]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have h2 : ∑ j : ZMod M, (if i - j = 2 then 1 / (4 * h ^ 2) * u j else 0) =
      1 / (4 * h ^ 2) * u (i - 2) := by
    rw [Finset.sum_eq_single (i - 2)]
    · simp
    · intro j _ hj
      have hne : i - j ≠ 2 := by
        intro heq
        apply hj
        calc j = i - (i - j) := by ring
          _ = i - 2 := by rw [heq]
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hm2 : ∑ j : ZMod M, (if i - j = -2 then 1 / (4 * h ^ 2) * u j else 0) =
      1 / (4 * h ^ 2) * u (i + 2) := by
    rw [Finset.sum_eq_single (i + 2)]
    · simp
    · intro j _ hj
      have hne : i - j ≠ -2 := by
        intro heq
        apply hj
        calc j = i - (i - j) := by ring
          _ = i - (-2) := by rw [heq]
          _ = i + 2 := by ring
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [h0, h2, hm2]
  by_cases hh : h = 0
  · simp [hh]
  · field_simp [hh]
    ring

/-- Algebraic factorization $\mathbf{B} = I - D_1^2$. -/
theorem momentumMatrix_eq_one_sub_sq (M : ℕ) [NeZero M] (h : ℝ) :
    momentumMatrix M h = 1 - centralDiffMatrix M h * centralDiffMatrix M h := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, momentumMatrix_mulVec,
    centralDiffMatrix_mulVec, centralDiffMatrix_mulVec]
  ext i
  simp [momentumOp_apply]

/-- Symmetric Gram factorization $\mathbf{B} = I + D_1^\top D_1$. -/
theorem momentumMatrix_eq_one_add_transpose_mul (M : ℕ) [NeZero M] (h : ℝ) :
    momentumMatrix M h = 1 + (centralDiffMatrix M h)ᵀ * centralDiffMatrix M h := by
  rw [transpose_centralDiffMatrix, neg_mul, momentumMatrix_eq_one_sub_sq, sub_eq_add_neg]

/-- The momentum matrix $\mathbf{B}$ is symmetric: $\mathbf{B}^\top = \mathbf{B}$. -/
theorem isSymm_momentumMatrix (M : ℕ) [NeZero M] (h : ℝ) :
    (momentumMatrix M h).IsSymm := by
  rw [Matrix.IsSymm, momentumMatrix_eq_one_add_transpose_mul]
  simp [Matrix.transpose_add, Matrix.transpose_mul]

/-- The momentum matrix $\mathbf{B}$ is strictly diagonally dominant in every row:
$\sum_{j \neq i} |B_{ij}| < |B_{ii}|$. -/
theorem strictDiagDom_momentumMatrix (M : ℕ) [NeZero M] (h : ℝ) (i : ZMod M) :
    ∑ j ∈ Finset.univ.erase i, |momentumMatrix M h i j| < |momentumMatrix M h i i| := by
  have hnonneg : 0 ≤ 1 / (4 * h ^ 2) := by positivity
  by_cases h20 : (2 : ZMod M) = 0
  · have hdiag : momentumMatrix M h i i = 1 := by
      simp only [momentumMatrix_apply, momentumCirculantVec_apply, sub_self, h20, neg_zero,
        ↓reduceIte]
      by_cases hh : h = 0
      · simp [hh]
      · field_simp [hh]; ring
    have hoff : ∀ j ∈ Finset.univ.erase i, |momentumMatrix M h i j| = 0 := by
      intro j hj
      have hne : i - j ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm
      simp [momentumMatrix_apply, momentumCirculantVec_apply, h20, hne]
    rw [Finset.sum_eq_zero hoff, hdiag, abs_one]
    exact zero_lt_one
  · have hm20 : (-2 : ZMod M) ≠ 0 := fun h0 ↦ h20 (neg_eq_zero.mp h0)
    have h02 : (0 : ZMod M) ≠ 2 := Ne.symm h20
    have h0m2 : (0 : ZMod M) ≠ -2 := Ne.symm hm20
    have hdiag : momentumMatrix M h i i = 1 + 1 / (2 * h ^ 2) := by
      simp [momentumMatrix_apply, momentumCirculantVec_apply, h02, h0m2]
    have habs_diag : |momentumMatrix M h i i| = 1 + 1 / (2 * h ^ 2) := by
      rw [hdiag, abs_of_pos (by positivity)]
    have hbound :
        ∑ j ∈ Finset.univ.erase i, |momentumMatrix M h i j| ≤
          ∑ j ∈ Finset.univ.erase i,
            ((if i - j = 2 then 1 / (4 * h ^ 2) else 0) +
              (if i - j = -2 then 1 / (4 * h ^ 2) else 0)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hne : i - j ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm
      simp only [momentumMatrix_apply, momentumCirculantVec_apply, hne, ↓reduceIte, zero_sub]
      set a : ℝ := if i - j = 2 then 1 / (4 * h ^ 2) else 0
      set b : ℝ := if i - j = -2 then 1 / (4 * h ^ 2) else 0
      have ha : 0 ≤ a := by dsimp [a]; split_ifs <;> linarith
      have hb : 0 ≤ b := by dsimp [b]; split_ifs <;> linarith
      rw [show -a - b = -(a + b) by ring, abs_neg, abs_of_nonneg (add_nonneg ha hb)]
    have hs1 :
        ∑ j ∈ Finset.univ.erase i, (if i - j = 2 then 1 / (4 * h ^ 2) else 0) =
          1 / (4 * h ^ 2) := by
      have hmem : i - 2 ∈ Finset.univ.erase i := by
        rw [Finset.mem_erase]
        refine ⟨fun heq ↦ h20 ?_, Finset.mem_univ _⟩
        calc (2 : ZMod M) = i - (i - 2) := by ring
          _ = i - i := by rw [heq]
          _ = 0 := sub_self i
      rw [Finset.sum_eq_single (i - 2)]
      · simp
      · intro j _ hj
        have hne : i - j ≠ 2 := by
          intro heq
          apply hj
          calc j = i - (i - j) := by ring
            _ = i - 2 := by rw [heq]
        simp [hne]
      · intro habs; exact absurd hmem habs
    have hs2 :
        ∑ j ∈ Finset.univ.erase i, (if i - j = -2 then 1 / (4 * h ^ 2) else 0) =
          1 / (4 * h ^ 2) := by
      have hmem : i + 2 ∈ Finset.univ.erase i := by
        rw [Finset.mem_erase]
        refine ⟨fun heq ↦ h20 ?_, Finset.mem_univ _⟩
        calc (2 : ZMod M) = (i + 2) - i := by ring
          _ = i - i := by rw [heq]
          _ = 0 := sub_self i
      rw [Finset.sum_eq_single (i + 2)]
      · simp
      · intro j _ hj
        have hne : i - j ≠ -2 := by
          intro heq
          apply hj
          calc j = i - (i - j) := by ring
            _ = i - (-2) := by rw [heq]
            _ = i + 2 := by ring
        simp [hne]
      · intro habs; exact absurd hmem habs
    rw [Finset.sum_add_distrib, hs1, hs2] at hbound
    have hhalf : 1 / (4 * h ^ 2) + 1 / (4 * h ^ 2) = 1 / (2 * h ^ 2) := by
      by_cases hh : h = 0
      · simp [hh]
      · field_simp [hh]; ring
    rw [habs_diag]
    linarith

/-- The momentum matrix $\mathbf{B}$ is positive definite on `ZMod M → ℝ`. -/
theorem posDef_momentumMatrix (M : ℕ) [NeZero M] (h : ℝ) :
    (momentumMatrix M h).PosDef := by
  rw [momentumMatrix_eq_one_add_transpose_mul]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

/-- The momentum matrix $\mathbf{B}$ is invertible (`IsUnit`) for all $M \ge 1$ and
$h \in \mathbb{R}$. -/
theorem isUnit_momentumMatrix (M : ℕ) [NeZero M] (h : ℝ) :
    IsUnit (momentumMatrix M h) :=
  (posDef_momentumMatrix M h).isUnit

/-- Left inverse identity $\mathbf{B}^{-1} (\mathbf{B} u) = u$. -/
theorem inv_momentumMatrix_mulVec_momentumOp {M : ℕ} [NeZero M] (h : ℝ) (u : ZMod M → ℝ) :
    (momentumMatrix M h)⁻¹ *ᵥ momentumOp h u = u := by
  rw [← momentumMatrix_mulVec, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_momentumMatrix M h)),
    one_mulVec]

/-- Right inverse identity $\mathbf{B} (\mathbf{B}^{-1} m) = m$. -/
theorem momentumOp_inv_momentumMatrix_mulVec {M : ℕ} [NeZero M] (h : ℝ) (m : ZMod M → ℝ) :
    momentumOp h ((momentumMatrix M h)⁻¹ *ᵥ m) = m := by
  rw [← momentumMatrix_mulVec, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_momentumMatrix M h)),
    one_mulVec]

/-- Equivalence $\mathbf{u} = \mathbf{B}^{-1} \mathbf{m} \iff \mathbf{m} = \mathbf{B} \mathbf{u}$.
-/
theorem inv_momentumMatrix_mulVec_eq_iff {M : ℕ} [NeZero M] (h : ℝ) (u m : ZMod M → ℝ) :
    (momentumMatrix M h)⁻¹ *ᵥ m = u ↔ m = momentumOp h u := by
  constructor
  · intro heq
    rw [← heq, momentumOp_inv_momentumMatrix_mulVec]
  · intro heq
    rw [heq, inv_momentumMatrix_mulVec_momentumOp]

end

end Papers.arxiv_2304_05679
