module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. W. Nijhoff, D. J. Zhang, "On the
   Lagrangian multiform structure of the extended lattice Boussinesq system", arXiv:2312.12684
   (v3), https://arxiv.org/abs/2312.12684v3, DOI: https://doi.org/10.46298/ocnmp.12759. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Basic
public import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Multiform
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_12684.CornerEquations
public import Papers.arxiv_2312_12684.CubeAction
public import Papers.arxiv_2312_12684.Defs
public import Papers.arxiv_2312_12684.Lagrangians

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn

/-!
# Double-Zero Structure, Multiform Criticality, and Non-Potential Extended lBSQ System

This module formalizes the double-zero factorization of the elementary 3-cube action, its
variational equivalence with the eight corner Euler--Lagrange equations, and the coupled
two-dimensional non-potential extended lattice Boussinesq system from Section 3
(`\label{eq:DoubleZero}`--`\label{eq:DZ}` and the non-potential system) of Nijhoff and Zhang
(`arXiv:2312.12684v3`) under standard Lean axioms.

## Main declarations

- **Component and extended double-zero cube-action identities (`(3.6a)`--`(3.6c)`)**:
  `cubeActionTriv_doubleZero`, `cubeActionKdV_doubleZero`, `cubeActionBSQ_doubleZero`,
  `cubeActionExtBSQ_doubleZero`.
- **Off-shell polynomial & logarithmic factorizations and cube closure (`Section 3`)**:
  `lkpCube_eq_mul_sub_pq_qr`, `lkpCube_eq_mul_sub_qr_rp`, `lkpCube_eq_mul_sub_rp_pq`,
  `one_sub_lkpCube_div_pq_rp`, `one_sub_lkpCube_div_qr_pq`, `one_sub_lkpCube_div_rp_qr`,
  `cubeActionExtBSQ_eq_log_one_sub`, `cubeActionExtBSQ_factorized_of_lkpCube_ne_zero`,
  `cubeActionExtBSQ_eq_zero_of_lkpCube`.
- **Double-zero variational criticality and equivalence (`(3.7a)`--`(3.7b)`)**:
  `doubleZeroPrefactor_cyclic_eq`, `cubeClosure_and_cornerCritical_of_doubleZero_extBSQ`,
  `cornerELExtBSQ_eq_zero_of_doubleZero`, `cornerELExtBSQ_u001_eq_of_lkpCube`,
  `doubleZero_iff_cornerELExtBSQ_eq_zero`, `doubleZero_iff_hasDerivAt_cubeActionExtBSQ_corner`.
- **Non-potential extended lBSQ system (`(3.8a)`--`(3.8b)`)**:
  `nonPotentialExtBSQ2D_of_doubleZero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12684v3`):
- Section 3 (`\label{eq:DoubleZero}`, `\label{eq:DoubleZeroBSQ}`--`\label{eq:DoubleZeroLin}`,
  `\label{eq:DZi}`--`\label{eq:DZii}`, and the 2D non-potential coupled system).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12684

open PaperLib
open Filter
open scoped Topology

/-! ### Component and extended double-zero cube-action identities (`(3.6a)`--`(3.6c)`) -/

section DoubleZeroIdentities

private theorem log_ratio_split {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Real.log ((a * b) / (c * d)) =
      Real.log a + Real.log b - (Real.log c + Real.log d) := by
  rw [Real.log_div (mul_ne_zero ha hb) (mul_ne_zero hc hd), Real.log_mul ha hb, Real.log_mul hc hd]

/-- Double-zero logarithmic decomposition `(3.6c)` for the trivial (`N = 1`) cube action. -/
theorem cubeActionTriv_doubleZero (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    cubeActionTriv p q r u n m l =
      p * Real.log
          ((quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) *
              quadDiff r p (u n m (l + 1)) (u (n + 1) m l)) /
            (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
              quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l))) +
        q * Real.log
          ((quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) *
              quadDiff p q (u (n + 1) m l) (u n (m + 1) l)) /
            (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
              quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)))) +
        r * Real.log
          ((quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) *
              quadDiff q r (u n (m + 1) l) (u n m (l + 1))) /
            (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
              quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)))) := by
  simp only [quadDiff_apply]
  rw [log_ratio_split hpq1 hrp0 hpq0 hrp1,
    log_ratio_split hqr1 hpq0 hqr0 hpq1,
    log_ratio_split hrp1 hqr0 hrp0 hqr1]
  simp only [cubeActionTriv_def, Dynamics.cubeBoxAction3D_eq_cubeEval3D,
    Dynamics.cubeEval3D_apply, Dynamics.cubeActionFn_apply, lagrangianTriv_def]
  ring

/-- Double-zero decomposition `(3.6b)` for the lattice potential KdV (`N = 2`) cube action. -/
theorem cubeActionKdV_doubleZero (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    cubeActionKdV p q r u n m l =
      lkpCube p q r u n m l -
        p ^ 2 * Real.log
          ((quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) *
              quadDiff r p (u n m (l + 1)) (u (n + 1) m l)) /
            (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
              quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l))) -
        q ^ 2 * Real.log
          ((quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) *
              quadDiff p q (u (n + 1) m l) (u n (m + 1) l)) /
            (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
              quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)))) -
        r ^ 2 * Real.log
          ((quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) *
              quadDiff q r (u n (m + 1) l) (u n m (l + 1))) /
            (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
              quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)))) := by
  simp only [quadDiff_apply]
  rw [log_ratio_split hpq1 hrp0 hpq0 hrp1,
    log_ratio_split hqr1 hpq0 hqr0 hpq1,
    log_ratio_split hrp1 hqr0 hrp0 hqr1]
  simp only [cubeActionKdV_def, Dynamics.cubeBoxAction3D_eq_cubeEval3D,
    Dynamics.cubeEval3D_apply, Dynamics.cubeActionFn_apply, lagrangianKdV_def,
    lkpCube_apply, quadDiff_apply]
  ring

/-- Double-zero decomposition `(3.6a)` for the pure lattice Boussinesq (`N = 3`) cube action. -/
theorem cubeActionBSQ_doubleZero (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    cubeActionBSQ p q r u n m l =
      -(p + q + r + u n m l - u (n + 1) (m + 1) (l + 1)) * lkpCube p q r u n m l +
        p ^ 3 * Real.log
          ((quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) *
              quadDiff r p (u n m (l + 1)) (u (n + 1) m l)) /
            (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
              quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l))) +
        q ^ 3 * Real.log
          ((quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) *
              quadDiff p q (u (n + 1) m l) (u n (m + 1) l)) /
            (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
              quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)))) +
        r ^ 3 * Real.log
          ((quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) *
              quadDiff q r (u n (m + 1) l) (u n m (l + 1))) /
            (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
              quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)))) := by
  simp only [quadDiff_apply]
  rw [log_ratio_split hpq1 hrp0 hpq0 hrp1,
    log_ratio_split hqr1 hpq0 hqr0 hpq1,
    log_ratio_split hrp1 hqr0 hrp0 hqr1]
  simp only [cubeActionBSQ_def, Dynamics.cubeBoxAction3D_eq_cubeEval3D,
    Dynamics.cubeEval3D_apply, Dynamics.cubeActionFn_apply, lagrangianBSQ_def,
    lkpCube_apply, quadDiff_apply]
  ring

/-- Double-zero decomposition of `cubeActionExtBSQ` into `lkpCube` plus logarithmic ratios
vanishing whenever `lkpCube p q r u n m l = 0`. -/
theorem cubeActionExtBSQ_doubleZero (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    cubeActionExtBSQ c p q r u n m l =
      (c.α₂ - c.α₃ * (p + q + r + u n m l - u (n + 1) (m + 1) (l + 1))) *
          lkpCube p q r u n m l +
        dispPoly c p * Real.log
          ((quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) *
              quadDiff r p (u n m (l + 1)) (u (n + 1) m l)) /
            (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
              quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l))) +
        dispPoly c q * Real.log
          ((quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) *
              quadDiff p q (u (n + 1) m l) (u n (m + 1) l)) /
            (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
              quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)))) +
        dispPoly c r * Real.log
          ((quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) *
              quadDiff q r (u n (m + 1) l) (u n m (l + 1))) /
            (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
              quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)))) := by
  rw [cubeActionExtBSQ_eq_linear_comb,
    cubeActionTriv_doubleZero p q r u n m l hpq0 hpq1 hqr0 hqr1 hrp0 hrp1,
    cubeActionKdV_doubleZero p q r u n m l hpq0 hpq1 hqr0 hqr1 hrp0 hrp1,
    cubeActionBSQ_doubleZero p q r u n m l hpq0 hpq1 hqr0 hqr1 hrp0 hrp1]
  simp only [dispPoly_apply]
  ring

end DoubleZeroIdentities

/-! ### Off-shell polynomial and `1 - Γ_{pqr} / ...` identities and cube closure -/

section OffShellFactorization

/-- Off-shell polynomial identity `Γ_{pqr} = \ol{Γ}_{pq} Γ_{qr} - Γ_{pq} \wt{Γ}_{qr}`. -/
theorem lkpCube_eq_mul_sub_pq_qr {K : Type*} [CommRing K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    lkpCube p q r u n m l =
      quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) *
          quadDiff q r (u n (m + 1) l) (u n m (l + 1)) -
        quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
          quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) := by
  simp only [lkpCube_apply, quadDiff_apply]
  ring

/-- Off-shell polynomial identity `Γ_{pqr} = \wt{Γ}_{qr} Γ_{rp} - Γ_{qr} \wh{Γ}_{rp}`. -/
theorem lkpCube_eq_mul_sub_qr_rp {K : Type*} [CommRing K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    lkpCube p q r u n m l =
      quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) *
          quadDiff r p (u n m (l + 1)) (u (n + 1) m l) -
        quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
          quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) := by
  simp only [lkpCube_apply, quadDiff_apply]
  ring

/-- Off-shell polynomial identity `Γ_{pqr} = \wh{Γ}_{rp} Γ_{pq} - Γ_{rp} \ol{Γ}_{pq}`. -/
theorem lkpCube_eq_mul_sub_rp_pq {K : Type*} [CommRing K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    lkpCube p q r u n m l =
      quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) *
          quadDiff p q (u (n + 1) m l) (u n (m + 1) l) -
        quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
          quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) := by
  simp only [lkpCube_apply, quadDiff_apply]
  ring

/-- Off-shell ratio identity `1 - Γ_{pqr} / (Γ_{pq} \wh{Γ}_{rp}) = (\ol{Γ}_{pq} Γ_{rp}) /
(Γ_{pq} \wh{Γ}_{rp})`. -/
theorem one_sub_lkpCube_div_pq_rp {K : Type*} [Field K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ)
    (hpq0 : quadDiff p q (u (n + 1) m l) (u n (m + 1) l) ≠ 0)
    (hrp1 : quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) ≠ 0) :
    1 - lkpCube p q r u n m l /
        (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
          quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l)) =
      (quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) *
          quadDiff r p (u n m (l + 1)) (u (n + 1) m l)) /
        (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
          quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l)) := by
  rw [lkpCube_eq_mul_sub_rp_pq]
  field_simp
  ring

/-- Off-shell ratio identity `1 - Γ_{pqr} / (Γ_{qr} \ol{Γ}_{pq}) = (\wt{Γ}_{qr} Γ_{pq}) /
(Γ_{qr} \ol{Γ}_{pq})`. -/
theorem one_sub_lkpCube_div_qr_pq {K : Type*} [Field K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ)
    (hqr0 : quadDiff q r (u n (m + 1) l) (u n m (l + 1)) ≠ 0)
    (hpq1 : quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) ≠ 0) :
    1 - lkpCube p q r u n m l /
        (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
          quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1))) =
      (quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) *
          quadDiff p q (u (n + 1) m l) (u n (m + 1) l)) /
        (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
          quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1))) := by
  rw [lkpCube_eq_mul_sub_pq_qr]
  field_simp
  ring

/-- Off-shell ratio identity `1 - Γ_{pqr} / (Γ_{rp} \wt{Γ}_{qr}) = (\wh{Γ}_{rp} Γ_{qr}) /
(Γ_{rp} \wt{Γ}_{qr})`. -/
theorem one_sub_lkpCube_div_rp_qr {K : Type*} [Field K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ)
    (hrp0 : quadDiff r p (u n m (l + 1)) (u (n + 1) m l) ≠ 0)
    (hqr1 : quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) ≠ 0) :
    1 - lkpCube p q r u n m l /
        (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
          quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1))) =
      (quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) *
          quadDiff q r (u n (m + 1) l) (u n m (l + 1))) /
        (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
          quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1))) := by
  rw [lkpCube_eq_mul_sub_qr_rp]
  field_simp
  ring

/-- Off-shell rewriting of `cubeActionExtBSQ` in terms of `log(1 - Γ_{pqr} / ...)`. -/
theorem cubeActionExtBSQ_eq_log_one_sub (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    cubeActionExtBSQ c p q r u n m l =
      (c.α₂ - c.α₃ * (p + q + r + u n m l - u (n + 1) (m + 1) (l + 1))) *
          lkpCube p q r u n m l +
        dispPoly c p * Real.log
          (1 - lkpCube p q r u n m l /
            (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
              quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l))) +
        dispPoly c q * Real.log
          (1 - lkpCube p q r u n m l /
            (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
              quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)))) +
        dispPoly c r * Real.log
          (1 - lkpCube p q r u n m l /
            (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
              quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)))) := by
  rw [cubeActionExtBSQ_doubleZero c p q r u n m l hpq0 hpq1 hqr0 hqr1 hrp0 hrp1,
    one_sub_lkpCube_div_pq_rp p q r u n m l hpq0 hrp1,
    one_sub_lkpCube_div_qr_pq p q r u n m l hqr0 hpq1,
    one_sub_lkpCube_div_rp_qr p q r u n m l hrp0 hqr1]

/-- Explicit multiplicative double-zero factorization `(□L)_{pqr} = Γ_{pqr} * [...]` on
`Γ_{pqr} ≠ 0` with nonvanishing quad denominators. -/
theorem cubeActionExtBSQ_factorized_of_lkpCube_ne_zero (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0)
    (hlkp : lkpCube p q r u n m l ≠ 0) :
    cubeActionExtBSQ c p q r u n m l =
      lkpCube p q r u n m l *
        (c.α₂ - c.α₃ * (p + q + r + u n m l - u (n + 1) (m + 1) (l + 1)) +
          (1 / lkpCube p q r u n m l) *
            (dispPoly c p * Real.log
                (1 - lkpCube p q r u n m l /
                  (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
                    quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l))) +
              dispPoly c q * Real.log
                (1 - lkpCube p q r u n m l /
                  (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
                    quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)))) +
              dispPoly c r * Real.log
                (1 - lkpCube p q r u n m l /
                  (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
                    quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)))))) := by
  rw [cubeActionExtBSQ_eq_log_one_sub c p q r u n m l hpq0 hpq1 hqr0 hqr1 hrp0 hrp1]
  field_simp
  ring

/-- Cube closure `(□L)_{pqr} = 0` on any cube solving the lKP equation `Γ_{pqr} = 0` with
nonvanishing quad denominators. -/
theorem cubeActionExtBSQ_eq_zero_of_lkpCube (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0)
    (hlkp : lkpCube p q r u n m l = 0) :
    cubeActionExtBSQ c p q r u n m l = 0 := by
  rw [cubeActionExtBSQ_eq_log_one_sub c p q r u n m l hpq0 hpq1 hqr0 hqr1 hrp0 hrp1, hlkp]
  simp

end OffShellFactorization

/-! ### Double-zero variational criticality and equivalence (`(3.7a)`--`(3.7b)`) -/

section DoubleZeroCriticality

/-- Cyclic invariance of the prefactor `Γ_{rp} / \wh{Γ}_{rp} = Γ_{pq} / \ol{Γ}_{pq} =
Γ_{qr} / \wt{Γ}_{qr}` on solutions of `Γ_{pqr} = 0` with nonvanishing quad denominators. -/
theorem doubleZeroPrefactor_cyclic_eq {K : Type*} [Field K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ)
    (hpq1 : quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) ≠ 0)
    (hqr1 : quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) ≠ 0)
    (hrp1 : quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) ≠ 0)
    (hlkp : lkpCube p q r u n m l = 0) :
    quadDiff r p (u n m (l + 1)) (u (n + 1) m l) /
        quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) =
      quadDiff p q (u (n + 1) m l) (u n (m + 1) l) /
        quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) ∧
    quadDiff p q (u (n + 1) m l) (u n (m + 1) l) /
        quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) =
      quadDiff q r (u n (m + 1) l) (u n m (l + 1)) /
        quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) ∧
    quadDiff q r (u n (m + 1) l) (u n m (l + 1)) /
        quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) =
      quadDiff r p (u n m (l + 1)) (u (n + 1) m l) /
        quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) := by
  have h1 := lkpCube_eq_mul_sub_rp_pq p q r u n m l
  have h2 := lkpCube_eq_mul_sub_pq_qr p q r u n m l
  have h3 := lkpCube_eq_mul_sub_qr_rp p q r u n m l
  rw [hlkp] at h1 h2 h3
  have e1 : quadDiff r p (u n m (l + 1)) (u (n + 1) m l) /
      quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) =
      quadDiff p q (u (n + 1) m l) (u n (m + 1) l) /
      quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) := by
    rw [div_eq_div_iff hrp1 hpq1]
    linear_combination h1
  have e2 : quadDiff p q (u (n + 1) m l) (u n (m + 1) l) /
      quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) =
      quadDiff q r (u n (m + 1) l) (u n m (l + 1)) /
      quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) := by
    rw [div_eq_div_iff hpq1 hqr1]
    linear_combination h2
  have e3 : quadDiff q r (u n (m + 1) l) (u n m (l + 1)) /
      quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) =
      quadDiff r p (u n m (l + 1)) (u (n + 1) m l) /
      quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) := by
    rw [div_eq_div_iff hqr1 hrp1]
    linear_combination h3
  exact ⟨e1, e2, e3⟩

private noncomputable def logOneSubDiv (z : ℝ) : ℝ :=
  if z = 0 then -1 else Real.log (1 - z) / z

private theorem mul_logOneSubDiv (z : ℝ) : z * logOneSubDiv z = Real.log (1 - z) := by
  by_cases hz : z = 0
  · simp [logOneSubDiv, hz]
  · simp [logOneSubDiv, hz, mul_div_cancel₀ _ hz]

private theorem continuousAt_logOneSubDiv : ContinuousAt logOneSubDiv 0 := by
  have hg : HasDerivAt (fun z : ℝ ↦ Real.log (1 - z)) (-1) 0 := by
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    simpa using hlin.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have htend : Tendsto (slope (fun z : ℝ ↦ Real.log (1 - z)) 0) (𝓝[≠] 0) (𝓝 (-1)) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  have heq : (slope (fun z : ℝ ↦ Real.log (1 - z)) 0) =ᶠ[𝓝[≠] 0] logOneSubDiv := by
    refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
    have hz' : z ≠ 0 := hz
    simp [slope, logOneSubDiv, hz', div_eq_inv_mul]
  have hwithin : ContinuousWithinAt logOneSubDiv {0}ᶜ 0 := by
    rw [ContinuousWithinAt, show logOneSubDiv 0 = -1 from by simp [logOneSubDiv]]
    exact htend.congr' heq
  exact continuousWithinAt_compl_self.mp hwithin

private theorem lkpVec_eq_mul_sub_rp_pq (p q r : ℝ) (v : Fin 8 → ℝ) :
    (p - q + v 2 - v 1) * (r + v 4) + (q - r + v 3 - v 2) * (p + v 5) +
        (r - p + v 1 - v 3) * (q + v 6) =
      (r - p + v 4 - v 5) * (p - q + v 2 - v 1) -
        (r - p + v 1 - v 3) * (p - q + v 5 - v 6) := by
  ring

private theorem lkpVec_eq_mul_sub_pq_qr (p q r : ℝ) (v : Fin 8 → ℝ) :
    (p - q + v 2 - v 1) * (r + v 4) + (q - r + v 3 - v 2) * (p + v 5) +
        (r - p + v 1 - v 3) * (q + v 6) =
      (p - q + v 5 - v 6) * (q - r + v 3 - v 2) -
        (p - q + v 2 - v 1) * (q - r + v 6 - v 4) := by
  ring

private theorem lkpVec_eq_mul_sub_qr_rp (p q r : ℝ) (v : Fin 8 → ℝ) :
    (p - q + v 2 - v 1) * (r + v 4) + (q - r + v 3 - v 2) * (p + v 5) +
        (r - p + v 1 - v 3) * (q + v 6) =
      (q - r + v 6 - v 4) * (r - p + v 1 - v 3) -
        (q - r + v 3 - v 2) * (r - p + v 4 - v 5) := by
  ring

private theorem cubeActionFn_extBSQ_eq_doubleZero_vec (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (v : Fin 8 → ℝ)
    (hpq0 : p - q + v 2 - v 1 ≠ 0) (hpq1 : p - q + v 5 - v 6 ≠ 0)
    (hqr0 : q - r + v 3 - v 2 ≠ 0) (hqr1 : q - r + v 6 - v 4 ≠ 0)
    (hrp0 : r - p + v 1 - v 3 ≠ 0) (hrp1 : r - p + v 4 - v 5 ≠ 0) :
    let lkp := (p - q + v 2 - v 1) * (r + v 4) + (q - r + v 3 - v 2) * (p + v 5) +
      (r - p + v 1 - v 3) * (q + v 6)
    Dynamics.ofCubeVec8 (Dynamics.cubeActionFn
      (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p) (lagrangianExtBSQ c p q)) v =
      lkp * (c.α₂ - c.α₃ * (p + q + r + v 0 - v 7) +
        (dispPoly c p / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5))) *
          logOneSubDiv (lkp / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5))) +
        (dispPoly c q / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6))) *
          logOneSubDiv (lkp / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6))) +
        (dispPoly c r / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4))) *
          logOneSubDiv (lkp / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4)))) := by
  intro lkp
  have d1 : (p - q + v 2 - v 1) * (r - p + v 4 - v 5) ≠ 0 := mul_ne_zero hpq0 hrp1
  have d2 : (q - r + v 3 - v 2) * (p - q + v 5 - v 6) ≠ 0 := mul_ne_zero hqr0 hpq1
  have d3 : (r - p + v 1 - v 3) * (q - r + v 6 - v 4) ≠ 0 := mul_ne_zero hrp0 hqr1
  have hmul1 : lkp * ((dispPoly c p / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5))) *
      logOneSubDiv (lkp / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5)))) =
      dispPoly c p * Real.log
        (((p - q + v 5 - v 6) * (r - p + v 1 - v 3)) /
          ((p - q + v 2 - v 1) * (r - p + v 4 - v 5))) := by
    have hsub : 1 - lkp / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5)) =
        ((p - q + v 5 - v 6) * (r - p + v 1 - v 3)) /
          ((p - q + v 2 - v 1) * (r - p + v 4 - v 5)) := by
      dsimp only [lkp]; rw [lkpVec_eq_mul_sub_rp_pq]; field_simp; ring
    rw [← hsub, ← mul_logOneSubDiv]
    field_simp
  have hmul2 : lkp * ((dispPoly c q / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6))) *
      logOneSubDiv (lkp / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6)))) =
      dispPoly c q * Real.log
        (((q - r + v 6 - v 4) * (p - q + v 2 - v 1)) /
          ((q - r + v 3 - v 2) * (p - q + v 5 - v 6))) := by
    have hsub : 1 - lkp / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6)) =
        ((q - r + v 6 - v 4) * (p - q + v 2 - v 1)) /
          ((q - r + v 3 - v 2) * (p - q + v 5 - v 6)) := by
      dsimp only [lkp]; rw [lkpVec_eq_mul_sub_pq_qr]; field_simp; ring
    rw [← hsub, ← mul_logOneSubDiv]
    field_simp
  have hmul3 : lkp * ((dispPoly c r / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4))) *
      logOneSubDiv (lkp / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4)))) =
      dispPoly c r * Real.log
        (((r - p + v 4 - v 5) * (q - r + v 3 - v 2)) /
          ((r - p + v 1 - v 3) * (q - r + v 6 - v 4))) := by
    have hsub : 1 - lkp / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4)) =
        ((r - p + v 4 - v 5) * (q - r + v 3 - v 2)) /
          ((r - p + v 1 - v 3) * (q - r + v 6 - v 4)) := by
      dsimp only [lkp]; rw [lkpVec_eq_mul_sub_qr_rp]; field_simp; ring
    rw [← hsub, ← mul_logOneSubDiv]
    field_simp
  rw [mul_add, mul_add, mul_add, hmul1, hmul2, hmul3]
  rw [Real.log_div (mul_ne_zero hpq1 hrp0) d1,
    Real.log_div (mul_ne_zero hqr1 hpq0) d2,
    Real.log_div (mul_ne_zero hrp1 hqr0) d3,
    Real.log_mul hpq1 hrp0, Real.log_mul hpq0 hrp1,
    Real.log_mul hqr1 hpq0, Real.log_mul hqr0 hpq1,
    Real.log_mul hrp1 hqr0, Real.log_mul hrp0 hqr1]
  simp only [Dynamics.ofCubeVec8_apply, Dynamics.cubeActionFn_apply, lagrangianExtBSQ_def,
    lagrangianTriv_def, lagrangianKdV_def, lagrangianBSQ_def, dispPoly_apply, lkp]
  ring

/-- **Double-zero variational criticality for `cubeActionExtBSQ`**: any cube solving `Γ_{pqr} = 0`
(`(3.7a)`) and `DoubleZeroDualBSQ` (`(3.7b)`) with nonvanishing quad denominators satisfies cube
closure `(□L)_{pqr} = 0` and has vanishing corner Euler--Lagrange perturbation derivatives at all
eight corners simultaneously. -/
theorem cubeClosure_and_cornerCritical_of_doubleZero_extBSQ (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0)
    (hlkp : lkpCube p q r u n m l = 0)
    (hdz : DoubleZeroDualBSQ c p q r u n m l) :
    cubeActionExtBSQ c p q r u n m l = 0 ∧ ∀ k : Fin 8,
      HasDerivAt
        (fun ε : ℝ ↦ cubeActionExtBSQ c p q r
          (fun x y z ↦ u x y z + ε * Dynamics.siteBump3D
            (n + (Dynamics.cubeCornerOffset k).1)
            (m + (Dynamics.cubeCornerOffset k).2.1)
            (l + (Dynamics.cubeCornerOffset k).2.2) x y z)
          n m l)
        0 0 := by
  refine ⟨cubeActionExtBSQ_eq_zero_of_lkpCube c p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 hlkp, ?_⟩
  let v₀ : Fin 8 → ℝ := Dynamics.cubeVec3D u n m l
  let F : (Fin 8 → ℝ) → ℝ := fun v ↦
    (p - q + v 2 - v 1) * (r + v 4) + (q - r + v 3 - v 2) * (p + v 5) +
      (r - p + v 1 - v 3) * (q + v 6)
  let Λ : (Fin 8 → ℝ) → ℝ := fun v ↦
    c.α₂ - c.α₃ * (p + q + r + v 0 - v 7) +
      (dispPoly c p / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5))) *
        logOneSubDiv (F v / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5))) +
      (dispPoly c q / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6))) *
        logOneSubDiv (F v / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6))) +
      (dispPoly c r / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4))) *
        logOneSubDiv (F v / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4)))
  have hv0 : v₀ 0 = u n m l ∧ v₀ 1 = u (n + 1) m l ∧ v₀ 2 = u n (m + 1) l ∧
      v₀ 3 = u n m (l + 1) ∧ v₀ 4 = u (n + 1) (m + 1) l ∧ v₀ 5 = u n (m + 1) (l + 1) ∧
      v₀ 6 = u (n + 1) m (l + 1) ∧ v₀ 7 = u (n + 1) (m + 1) (l + 1) := by
    simp only [v₀, Dynamics.cubeVec3D_zero, Dynamics.cubeVec3D_one, Dynamics.cubeVec3D_two,
      Dynamics.cubeVec3D_three, Dynamics.cubeVec3D_four, Dynamics.cubeVec3D_five,
      Dynamics.cubeVec3D_six, Dynamics.cubeVec3D_seven, and_self]
  rcases hv0 with ⟨hv00, hv100, hv010, hv001, hv110, hv011, hv101, hv111⟩
  have hF0 : F v₀ = 0 := by
    dsimp only [F]
    rw [hv100, hv010, hv001, hv110, hv011, hv101]
    simpa [lkpCube_apply, quadDiff_apply] using hlkp
  have hF_diff : DifferentiableAt ℝ F v₀ := by
    dsimp only [F]
    fun_prop
  have hd10 : (p - q + v₀ 2 - v₀ 1) * (r - p + v₀ 4 - v₀ 5) ≠ 0 := by
    rw [hv100, hv010, hv110, hv011]; exact mul_ne_zero hpq0 hrp1
  have hd20 : (q - r + v₀ 3 - v₀ 2) * (p - q + v₀ 5 - v₀ 6) ≠ 0 := by
    rw [hv010, hv001, hv011, hv101]; exact mul_ne_zero hqr0 hpq1
  have hd30 : (r - p + v₀ 1 - v₀ 3) * (q - r + v₀ 6 - v₀ 4) ≠ 0 := by
    rw [hv100, hv001, hv110, hv101]; exact mul_ne_zero hrp0 hqr1
  have hΛ0 : Λ v₀ = 0 := by
    have hcyc := doubleZeroPrefactor_cyclic_eq p q r u n m l hpq1 hqr1 hrp1 hlkp
    dsimp only [Λ]
    rw [hF0, zero_div, zero_div, zero_div]
    have hlog0 : logOneSubDiv 0 = -1 := by simp [logOneSubDiv]
    rw [hlog0, hv00, hv100, hv010, hv001, hv110, hv011, hv101, hv111]
    rw [doubleZeroDualBSQ_def] at hdz
    simp only [quadDiff_apply] at hcyc hdz ⊢
    have hterm1 : (r - p + u (n + 1) m l - u n m (l + 1)) /
        (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) *
        (dispPoly c p / ((p - q + u n (m + 1) l - u (n + 1) m l) *
          (r - p + u (n + 1) m l - u n m (l + 1)))) =
        dispPoly c p / ((p - q + u n (m + 1) l - u (n + 1) m l) *
          (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1))) := by
      field_simp
    have hterm2 : (r - p + u (n + 1) m l - u n m (l + 1)) /
        (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) *
        (dispPoly c q / ((q - r + u n m (l + 1) - u n (m + 1) l) *
          (p - q + u n (m + 1) l - u (n + 1) m l))) =
        dispPoly c q / ((q - r + u n m (l + 1) - u n (m + 1) l) *
          (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1))) := by
      rw [hcyc.1]; field_simp
    have hterm3 : (r - p + u (n + 1) m l - u n m (l + 1)) /
        (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) *
        (dispPoly c r / ((r - p + u (n + 1) m l - u n m (l + 1)) *
          (q - r + u n m (l + 1) - u n (m + 1) l))) =
        dispPoly c r / ((r - p + u (n + 1) m l - u n m (l + 1)) *
          (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l)) := by
      rw [← hcyc.2.2]; field_simp
    have hdz' : c.α₂ + c.α₃ * u (n + 1) (m + 1) (l + 1) =
        c.α₃ * (p + q + r + u n m l) +
          (dispPoly c p / ((p - q + u n (m + 1) l - u (n + 1) m l) *
              (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1))) +
            dispPoly c q / ((q - r + u n m (l + 1) - u n (m + 1) l) *
              (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1))) +
            dispPoly c r / ((r - p + u (n + 1) m l - u n m (l + 1)) *
              (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l))) := by
      have hm1 : (r - p + u (n + 1) m l - u n m (l + 1)) /
          (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) *
          (dispPoly c p / ((p - q + u n (m + 1) l - u (n + 1) m l) *
            (r - p + u (n + 1) m l - u n m (l + 1))) +
          dispPoly c q / ((q - r + u n m (l + 1) - u n (m + 1) l) *
            (p - q + u n (m + 1) l - u (n + 1) m l)) +
          dispPoly c r / ((r - p + u (n + 1) m l - u n m (l + 1)) *
            (q - r + u n m (l + 1) - u n (m + 1) l))) =
          dispPoly c p / ((p - q + u n (m + 1) l - u (n + 1) m l) *
            (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1))) +
          dispPoly c q / ((q - r + u n m (l + 1) - u n (m + 1) l) *
            (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1))) +
          dispPoly c r / ((r - p + u (n + 1) m l - u n m (l + 1)) *
            (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l)) := by
        rw [mul_add, mul_add, hterm1, hterm2, hterm3]
      linarith [hdz, hm1]
    linear_combination hdz'
  have hΛc : ContinuousAt Λ v₀ := by
    have hc1 : ContinuousAt
        (fun v ↦ logOneSubDiv (F v / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5)))) v₀ :=
      continuousAt_logOneSubDiv.comp_of_eq
        (by dsimp only [F]; fun_prop (disch := exact hd10)) (by simp [hF0])
    have hc2 : ContinuousAt
        (fun v ↦ logOneSubDiv (F v / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6)))) v₀ :=
      continuousAt_logOneSubDiv.comp_of_eq
        (by dsimp only [F]; fun_prop (disch := exact hd20)) (by simp [hF0])
    have hc3 : ContinuousAt
        (fun v ↦ logOneSubDiv (F v / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4)))) v₀ :=
      continuousAt_logOneSubDiv.comp_of_eq
        (by dsimp only [F]; fun_prop (disch := exact hd30)) (by simp [hF0])
    have hr1 : ContinuousAt
        (fun v : Fin 8 → ℝ ↦ dispPoly c p / ((p - q + v 2 - v 1) * (r - p + v 4 - v 5))) v₀ := by
      fun_prop (disch := exact hd10)
    have hr2 : ContinuousAt
        (fun v : Fin 8 → ℝ ↦ dispPoly c q / ((q - r + v 3 - v 2) * (p - q + v 5 - v 6))) v₀ := by
      fun_prop (disch := exact hd20)
    have hr3 : ContinuousAt
        (fun v : Fin 8 → ℝ ↦ dispPoly c r / ((r - p + v 1 - v 3) * (q - r + v 6 - v 4))) v₀ := by
      fun_prop (disch := exact hd30)
    have hpoly : ContinuousAt (fun v : Fin 8 → ℝ ↦ c.α₂ - c.α₃ * (p + q + r + v 0 - v 7)) v₀ := by
      fun_prop
    exact (((hpoly.add (hr1.mul hc1)).add (hr2.mul hc2)).add (hr3.mul hc3))
  rcases Dynamics.isDoubleZeroCritical_of_product hF_diff.hasFDerivAt hF0 hΛ0 hΛc with
    ⟨_, hprod_deriv⟩
  let U : Set (Fin 8 → ℝ) :=
    {v | p - q + v 2 - v 1 ≠ 0 ∧ p - q + v 5 - v 6 ≠ 0 ∧
      q - r + v 3 - v 2 ≠ 0 ∧ q - r + v 6 - v 4 ≠ 0 ∧
      r - p + v 1 - v 3 ≠ 0 ∧ r - p + v 4 - v 5 ≠ 0}
  have hU_open : IsOpen U := by
    refine IsOpen.inter (isOpen_ne.preimage (by fun_prop))
      (IsOpen.inter (isOpen_ne.preimage (by fun_prop))
        (IsOpen.inter (isOpen_ne.preimage (by fun_prop))
          (IsOpen.inter (isOpen_ne.preimage (by fun_prop))
            (IsOpen.inter (isOpen_ne.preimage (by fun_prop))
              (isOpen_ne.preimage (by fun_prop))))))
  have hv0_U : v₀ ∈ U := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv100, hv010]; exact hpq0
    · rw [hv011, hv101]; exact hpq1
    · rw [hv010, hv001]; exact hqr0
    · rw [hv110, hv101]; exact hqr1
    · rw [hv100, hv001]; exact hrp0
    · rw [hv110, hv011]; exact hrp1
  have hev : (fun v ↦ F v * Λ v) =ᶠ[𝓝 v₀]
      Dynamics.ofCubeVec8 (Dynamics.cubeActionFn
        (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p) (lagrangianExtBSQ c p q)) := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hv0_U) fun v hv ↦ ?_
    rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    exact (cubeActionFn_extBSQ_eq_doubleZero_vec c p q r v h1 h2 h3 h4 h5 h6).symm
  have hS : HasFDerivAt
      (Dynamics.ofCubeVec8 (Dynamics.cubeActionFn
        (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p) (lagrangianExtBSQ c p q)))
      0 v₀ :=
    hprod_deriv.congr_of_eventuallyEq hev.symm
  intro k
  have hcor := Dynamics.hasDerivAt_cubeBoxAction3D_corner
    (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p) (lagrangianExtBSQ c p q) u n m l hS k
  rw [zero_apply] at hcor
  simpa only [cubeActionExtBSQ_def] using hcor

/-- Simultaneous vanishing of all eight corner Euler--Lagrange expressions `cornerELExtBSQ`
from the double-zero equations `(3.7a)`--`(3.7b)`. -/
theorem cornerELExtBSQ_eq_zero_of_doubleZero (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0)
    (hlkp : lkpCube p q r u n m l = 0)
    (hdz : DoubleZeroDualBSQ c p q r u n m l) (k : Fin 8) :
    cornerELExtBSQ c p q r u n m l k = 0 := by
  have h1 := hasDerivAt_cubeActionExtBSQ_corner_eq c p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 k
  have h2 := (cubeClosure_and_cornerCritical_of_doubleZero_extBSQ c p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 hlkp hdz).2 k
  exact h1.unique h2

private theorem div_sq_swap_dz (a b c d : ℝ) :
    (a ^ 2 - b ^ 2) / (a - b + c - d) = (b ^ 2 - a ^ 2) / (b - a + d - c) := by
  have h1 : -(b ^ 2 - a ^ 2) = a ^ 2 - b ^ 2 := by ring
  have h2 : -(b - a + d - c) = a - b + c - d := by ring
  rw [← h1, ← h2, neg_div_neg_eq]

/-- Exact proportionality between the `u₀₀₁` corner Euler--Lagrange expression and the residual
of `DoubleZeroDualBSQ` on solutions of `lkpCube p q r u n m l = 0`. -/
theorem cornerELExtBSQ_u001_eq_of_lkpCube (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0)
    (hlkp : lkpCube p q r u n m l = 0) :
    cornerELExtBSQ c p q r u n m l 3 =
      quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) *
        ((c.α₂ + c.α₃ * u (n + 1) (m + 1) (l + 1)) -
          (c.α₃ * (p + q + r + u n m l) +
            (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) /
              quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l)) *
              (dispPoly c p /
                  (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
                    quadDiff r p (u n m (l + 1)) (u (n + 1) m l)) +
                dispPoly c q /
                  (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
                    quadDiff p q (u (n + 1) m l) (u n (m + 1) l)) +
                dispPoly c r /
                  (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
                    quadDiff q r (u n (m + 1) l) (u n m (l + 1)))))) := by
  set A : ℝ := quadDiff p q (u (n + 1) m l) (u n (m + 1) l)
  set B : ℝ := quadDiff q r (u n (m + 1) l) (u n m (l + 1))
  set C : ℝ := quadDiff r p (u n m (l + 1)) (u (n + 1) m l)
  set D : ℝ := quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l)
  set E : ℝ := quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1))
  set Pp : ℝ := dispPoly c p
  set Pq : ℝ := dispPoly c q
  set Pr : ℝ := dispPoly c r
  have hA : A ≠ 0 := hpq0
  have hB : B ≠ 0 := hqr0
  have hC : C ≠ 0 := hrp0
  have hD : D ≠ 0 := hrp1
  have hlkp_cd : E * C = A * D := by
    have h1 := lkpCube_eq_mul_sub_rp_pq p q r u n m l
    rw [hlkp] at h1
    change 0 = D * A - C * E at h1
    linear_combination h1
  have hL : cornerELExtBSQ c p q r u n m l 3 =
      ((Pr - Pp) / C - (Pq - Pr) / B) +
        E * ((c.α₂ + c.α₃ * u (n + 1) (m + 1) (l + 1)) - c.α₃ * (p + q + r + u n m l)) := by
    rw [cornerELExtBSQ_three, cornerELKdVU001_def, cornerELBSQU001_def, div_sq_swap_dz p r]
    change c.α₁ * ((r - p) / C - (q - r) / B) +
        c.α₂ * (u n (m + 1) (l + 1) - q + (q ^ 2 - r ^ 2) / B -
          (u (n + 1) m (l + 1) - p + (r ^ 2 - p ^ 2) / C)) +
        c.α₃ * ((r ^ 3 - p ^ 3) / C - (q ^ 3 - r ^ 3) / B -
          p * u (n + 1) m (l + 1) + q * u n (m + 1) (l + 1) -
          E * (p + q - u (n + 1) (m + 1) (l + 1)) +
          (r ^ 2 + r * p + p ^ 2) - (q ^ 2 + r * q + r ^ 2) +
          (q + r + u n m l) * (q + r - u n (m + 1) (l + 1)) -
          (r + p + u n m l) * (r + p - u (n + 1) m (l + 1))) =
      ((Pr - Pp) / C - (Pq - Pr) / B) +
        E * ((c.α₂ + c.α₃ * u (n + 1) (m + 1) (l + 1)) - c.α₃ * (p + q + r + u n m l))
    dsimp only [E, Pp, Pq, Pr]
    simp only [dispPoly_apply, quadDiff_apply]
    have hsplit : ((c.α₁ * r - c.α₂ * r ^ 2 + c.α₃ * r ^ 3) -
          (c.α₁ * p - c.α₂ * p ^ 2 + c.α₃ * p ^ 3)) / C -
        ((c.α₁ * q - c.α₂ * q ^ 2 + c.α₃ * q ^ 3) -
          (c.α₁ * r - c.α₂ * r ^ 2 + c.α₃ * r ^ 3)) / B =
        c.α₁ * ((r - p) / C - (q - r) / B) +
        c.α₂ * ((q ^ 2 - r ^ 2) / B - (r ^ 2 - p ^ 2) / C) +
        c.α₃ * ((r ^ 3 - p ^ 3) / C - (q ^ 3 - r ^ 3) / B) := by
      ring
    rw [hsplit]
    ring
  rw [hL]
  have hden : A * B * C * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) hC) hD
  apply mul_right_cancel₀ hden
  have hf1 : ((Pr - Pp) / C - (Pq - Pr) / B) * (A * B * C * D) =
      ((Pr - Pp) * A * B * D - (Pq - Pr) * A * C * D) := by
    field_simp
  have hf2 : E * (C / D * (Pp / (A * C) + Pq / (B * A) + Pr / (C * B))) * (A * B * C * D) =
      (E * C) * (Pp * B + Pq * C + Pr * A) := by
    field_simp
  have hsum_zero : A + B + C = 0 := by
    dsimp only [A, B, C]
    simp only [quadDiff_apply]
    ring
  rw [add_mul, hf1]
  conv_rhs => rw [sub_add_eq_sub_sub, mul_sub, sub_mul, hf2, hlkp_cd, mul_sub]
  linear_combination (A * D * Pr) * hsum_zero

/-- Full equivalence between the double-zero equations `(3.7a)`--`(3.7b)` and vanishing of all
eight corner Euler--Lagrange expressions `cornerELExtBSQ` when `c.α₃ ≠ 0` and all six face
quad denominators are nonzero. -/
theorem doubleZero_iff_cornerELExtBSQ_eq_zero (c : BoussinesqCoeffs ℝ) (hc : c.α₃ ≠ 0)
    (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    (lkpCube p q r u n m l = 0 ∧ DoubleZeroDualBSQ c p q r u n m l) ↔
      ∀ k : Fin 8, cornerELExtBSQ c p q r u n m l k = 0 := by
  constructor
  · rintro ⟨hlkp, hdz⟩ k
    exact cornerELExtBSQ_eq_zero_of_doubleZero c p q r u n m l
      hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 hlkp hdz k
  · intro hcel
    have h0 := hcel 0
    rw [cornerELExtBSQ_zero, neg_mul, neg_eq_zero, mul_eq_zero] at h0
    have hlkp : lkpCube p q r u n m l = 0 := h0.resolve_left hc
    have h3 := hcel 3
    rw [cornerELExtBSQ_u001_eq_of_lkpCube c p q r u n m l hpq0 hqr0 hrp0 hrp1 hlkp,
      quadDiff_apply, mul_eq_zero] at h3
    have hsub : (c.α₂ + c.α₃ * u (n + 1) (m + 1) (l + 1)) -
        (c.α₃ * (p + q + r + u n m l) +
          (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) /
            quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l)) *
            (dispPoly c p /
                (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
                  quadDiff r p (u n m (l + 1)) (u (n + 1) m l)) +
              dispPoly c q /
                (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
                  quadDiff p q (u (n + 1) m l) (u n (m + 1) l)) +
              dispPoly c r /
                (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
                  quadDiff q r (u n (m + 1) l) (u n m (l + 1))))) = 0 :=
      h3.resolve_left hpq1
    exact ⟨hlkp, sub_eq_zero.mp hsub⟩

/-- Full variational equivalence between the double-zero equations `(3.7a)`--`(3.7b)` and
stationarity of `cubeActionExtBSQ` under all eight corner perturbations when `c.α₃ ≠ 0`. -/
theorem doubleZero_iff_hasDerivAt_cubeActionExtBSQ_corner (c : BoussinesqCoeffs ℝ)
    (hc : c.α₃ ≠ 0) (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    (lkpCube p q r u n m l = 0 ∧ DoubleZeroDualBSQ c p q r u n m l) ↔
      ∀ k : Fin 8, HasDerivAt
        (fun ε : ℝ ↦ cubeActionExtBSQ c p q r
          (fun x y z ↦ u x y z + ε * Dynamics.siteBump3D
            (n + (Dynamics.cubeCornerOffset k).1)
            (m + (Dynamics.cubeCornerOffset k).2.1)
            (l + (Dynamics.cubeCornerOffset k).2.2) x y z)
          n m l)
        0 0 := by
  rw [doubleZero_iff_cornerELExtBSQ_eq_zero c hc p q r u n m l
    hpq0 hpq1 hqr0 hqr1 hrp0 hrp1]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hd := hasDerivAt_cubeActionExtBSQ_corner_eq c p q r u n m l
      hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 k
    exact hd.congr_deriv (h k)
  · have hd := hasDerivAt_cubeActionExtBSQ_corner_eq c p q r u n m l
      hpq0 hpq1 hqr0 hqr1 hrp0 hrp1 k
    exact hd.unique (h k)

end DoubleZeroCriticality

/-! ### Coupled 2D non-potential extended lBSQ system (`(3.8a)`--`(3.8b)`) -/

section NonPotentialSystem

/-- Deduction of the coupled two-dimensional non-potential extended lattice Boussinesq system
`(3.8a)`--`(3.8b)` for `(Γ_p, Γ_q)` at fixed `(r, l)` from the double-zero multiform equations
`(3.7a)`--`(3.7b)`. -/
theorem nonPotentialExtBSQ2D_of_doubleZero {K : Type*} [Field K] (c : BoussinesqCoeffs K)
    (p q r : K) (u : ℤ → ℤ → ℤ → K) (n m l : ℤ)
    (hlkp00 : lkpCube p q r u n m l = 0)
    (hlkp01 : lkpCube p q r u n (m + 1) l = 0)
    (hdz01 : DoubleZeroDualBSQ c p q r u n (m + 1) l)
    (hdz10 : DoubleZeroDualBSQ c p q r u (n + 1) m l)
    (hqr00 : quadDiff q r (u n (m + 1) l) (u n m (l + 1)) ≠ 0)
    (hrp00 : quadDiff r p (u n m (l + 1)) (u (n + 1) m l) ≠ 0)
    (hpq01 : quadDiff p q (u (n + 1) (m + 1) l) (u n (m + 2) l) ≠ 0)
    (hrp02 : quadDiff r p (u n (m + 2) (l + 1)) (u (n + 1) (m + 2) l) ≠ 0)
    (hqr11 : quadDiff q r (u (n + 1) (m + 2) l) (u (n + 1) (m + 1) (l + 1)) ≠ 0) :
    NonPotentialExtBSQ2D c p q r (gammaP p r u) (gammaQ q r u) n m l := by
  refine ⟨?_, ?_⟩
  · have hid := lkpCube_eq_mul_sub_qr_rp p q r u n m l
    rw [hlkp00] at hid
    simp only [gammaP_apply, gammaQ_apply]
    simp only [quadDiff_apply] at hqr00 hrp00 hid ⊢
    rw [div_eq_div_iff (by intro h; apply hrp00; linear_combination -h) hqr00]
    linear_combination -hid
  · have hpq01_bar : quadDiff p q (u (n + 1) (m + 1) (l + 1)) (u n (m + 2) (l + 1)) ≠ 0 := by
      intro h0
      have hmul := lkpCube_eq_mul_sub_qr_rp p q r u n (m + 1) l
      rw [hlkp01] at hmul
      have h1 : quadDiff q r (u (n + 1) (m + 2) l) (u (n + 1) (m + 1) (l + 1)) *
          quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) =
          quadDiff q r (u n (m + 2) l) (u n (m + 1) (l + 1)) *
          quadDiff r p (u n (m + 2) (l + 1)) (u (n + 1) (m + 2) l) := by
        have hm' : (0 : K) =
            quadDiff q r (u (n + 1) (m + 1 + 1) l) (u (n + 1) (m + 1) (l + 1)) *
              quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) -
            quadDiff q r (u n (m + 1 + 1) l) (u n (m + 1) (l + 1)) *
              quadDiff r p (u n (m + 1 + 1) (l + 1)) (u (n + 1) (m + 1 + 1) l) := hmul
        rw [show m + 1 + 1 = m + 2 by omega] at hm'
        exact (sub_eq_zero.mp hm'.symm)
      have h2 : quadDiff p q (u (n + 1) (m + 1) (l + 1)) (u n (m + 2) (l + 1)) =
          -quadDiff q r (u (n + 1) (m + 2) l) (u (n + 1) (m + 1) (l + 1)) -
            quadDiff r p (u n (m + 2) (l + 1)) (u (n + 1) (m + 2) l) := by
        simp only [quadDiff_apply]; ring
      rw [h2] at h0
      have h3 : quadDiff q r (u (n + 1) (m + 2) l) (u (n + 1) (m + 1) (l + 1)) =
          -quadDiff r p (u n (m + 2) (l + 1)) (u (n + 1) (m + 2) l) := by
        linear_combination -h0
      rw [h3] at h1
      have h4 : (quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) +
          quadDiff q r (u n (m + 2) l) (u n (m + 1) (l + 1))) *
          quadDiff r p (u n (m + 2) (l + 1)) (u (n + 1) (m + 2) l) = 0 := by
        linear_combination -h1
      have h5 : quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) +
          quadDiff q r (u n (m + 2) l) (u n (m + 1) (l + 1)) =
          -quadDiff p q (u (n + 1) (m + 1) l) (u n (m + 2) l) := by
        simp only [quadDiff_apply]; ring
      rw [h5] at h4
      rcases mul_eq_zero.mp h4 with ha | hb
      · exact hpq01 (by linear_combination -ha)
      · exact hrp02 hb
    have hcyc01 := doubleZeroPrefactor_cyclic_eq p q r u n (m + 1) l
      (by simpa [show m + 1 + 1 = m + 2 by omega] using hpq01_bar)
      (by simpa [show m + 1 + 1 = m + 2 by omega] using hqr11)
      (by simpa [show m + 1 + 1 = m + 2 by omega] using hrp02)
      hlkp01
    have hrat01 : quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) /
        quadDiff r p (u n (m + 2) (l + 1)) (u (n + 1) (m + 2) l) =
        gammaQ q r u n (m + 1) l / gammaQ q r u (n + 1) (m + 1) l := by
      simpa [gammaQ_apply, show m + 1 + 1 = m + 2 by omega] using hcyc01.2.2.symm
    have hrat10 : quadDiff r p (u (n + 1) m (l + 1)) (u (n + 2) m l) /
        quadDiff r p (u (n + 1) (m + 1) (l + 1)) (u (n + 2) (m + 1) l) =
        gammaP p r u (n + 1) m l / gammaP p r u (n + 1) (m + 1) l := by
      simp only [gammaP_apply, quadDiff_apply]
      rw [← neg_div_neg_eq (r - p + u (n + 2) m l - u (n + 1) m (l + 1))
        (r - p + u (n + 2) (m + 1) l - u (n + 1) (m + 1) (l + 1))]
      congr 1 <;> ring
    rw [doubleZeroDualBSQ_def] at hdz01 hdz10
    rw [show m + 1 + 1 = m + 2 by omega] at hdz01
    rw [show n + 1 + 1 = n + 2 by omega] at hdz10
    rw [hrat01] at hdz01
    rw [hrat10] at hdz10
    have hsub := congrArg₂ (· - ·) hdz01 hdz10
    have hlhs : (c.α₂ + c.α₃ * u (n + 1) (m + 2) (l + 1)) -
        (c.α₂ + c.α₃ * u (n + 2) (m + 1) (l + 1)) =
        c.α₃ * (gammaP p r u (n + 1) (m + 2) l - gammaQ q r u (n + 2) (m + 1) l -
          gammaP p r u n m l + gammaQ q r u n m l) +
        (c.α₃ * (p + q + r + u n (m + 1) l) - c.α₃ * (p + q + r + u (n + 1) m l)) := by
      simp only [gammaP_apply, gammaQ_apply]
      rw [show n + 1 + 1 = n + 2 by omega, show m + 1 + 1 = m + 2 by omega]
      ring
    rw [hlhs] at hsub
    have hgp01 : gammaP p r u n (m + 1) l =
        -quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) := by
      simp only [gammaP_apply, quadDiff_apply]; ring
    have hgq01 : gammaQ q r u n (m + 1) l =
        quadDiff q r (u n (m + 2) l) (u n (m + 1) (l + 1)) := by
      simp only [gammaQ_apply, quadDiff_apply, show m + 1 + 1 = m + 2 by omega]
    have hdiff01_a : gammaQ q r u n (m + 1) l - gammaP p r u n (m + 1) l =
        -quadDiff p q (u (n + 1) (m + 1) l) (u n (m + 2) l) := by
      simp only [gammaP_apply, gammaQ_apply, quadDiff_apply, show m + 1 + 1 = m + 2 by omega]
      ring
    have hdiff01_b : gammaP p r u n (m + 1) l - gammaQ q r u n (m + 1) l =
        quadDiff p q (u (n + 1) (m + 1) l) (u n (m + 2) l) := by
      simp only [gammaP_apply, gammaQ_apply, quadDiff_apply, show m + 1 + 1 = m + 2 by omega]
      ring
    have hgp10 : gammaP p r u (n + 1) m l =
        -quadDiff r p (u (n + 1) m (l + 1)) (u (n + 2) m l) := by
      simp only [gammaP_apply, quadDiff_apply, show n + 1 + 1 = n + 2 by omega]; ring
    have hgq10 : gammaQ q r u (n + 1) m l =
        quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) := by
      simp only [gammaQ_apply, quadDiff_apply]
    have hdiff10_a : gammaQ q r u (n + 1) m l - gammaP p r u (n + 1) m l =
        -quadDiff p q (u (n + 2) m l) (u (n + 1) (m + 1) l) := by
      simp only [gammaP_apply, gammaQ_apply, quadDiff_apply, show n + 1 + 1 = n + 2 by omega]
      ring
    have hdiff10_b : gammaP p r u (n + 1) m l - gammaQ q r u (n + 1) m l =
        quadDiff p q (u (n + 2) m l) (u (n + 1) (m + 1) l) := by
      simp only [gammaP_apply, gammaQ_apply, quadDiff_apply, show n + 1 + 1 = n + 2 by omega]
      ring
    have hrhs01 : (gammaQ q r u n (m + 1) l / gammaQ q r u (n + 1) (m + 1) l) *
        (dispPoly c p /
            (gammaP p r u n (m + 1) l * (gammaQ q r u n (m + 1) l - gammaP p r u n (m + 1) l)) +
          dispPoly c q /
            (gammaQ q r u n (m + 1) l * (gammaP p r u n (m + 1) l - gammaQ q r u n (m + 1) l)) -
          dispPoly c r / (gammaP p r u n (m + 1) l * gammaQ q r u n (m + 1) l)) =
        (gammaQ q r u n (m + 1) l / gammaQ q r u (n + 1) (m + 1) l) *
          (dispPoly c p /
              (quadDiff p q (u (n + 1) (m + 1) l) (u n (m + 2) l) *
                quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l)) +
            dispPoly c q /
              (quadDiff q r (u n (m + 2) l) (u n (m + 1) (l + 1)) *
                quadDiff p q (u (n + 1) (m + 1) l) (u n (m + 2) l)) +
            dispPoly c r /
              (quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) *
                quadDiff q r (u n (m + 2) l) (u n (m + 1) (l + 1)))) := by
      rw [hdiff01_a, hdiff01_b, hgp01, hgq01, neg_mul_neg, mul_comm
        (quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l))
        (quadDiff p q (u (n + 1) (m + 1) l) (u n (m + 2) l)), neg_mul, div_neg, sub_neg_eq_add]
    have hrhs10 : (gammaP p r u (n + 1) m l / gammaP p r u (n + 1) (m + 1) l) *
        (dispPoly c p /
            (gammaP p r u (n + 1) m l * (gammaQ q r u (n + 1) m l - gammaP p r u (n + 1) m l)) +
          dispPoly c q /
            (gammaQ q r u (n + 1) m l * (gammaP p r u (n + 1) m l - gammaQ q r u (n + 1) m l)) -
          dispPoly c r / (gammaP p r u (n + 1) m l * gammaQ q r u (n + 1) m l)) =
        (gammaP p r u (n + 1) m l / gammaP p r u (n + 1) (m + 1) l) *
          (dispPoly c p /
              (quadDiff p q (u (n + 2) m l) (u (n + 1) (m + 1) l) *
                quadDiff r p (u (n + 1) m (l + 1)) (u (n + 2) m l)) +
            dispPoly c q /
              (quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) *
                quadDiff p q (u (n + 2) m l) (u (n + 1) (m + 1) l)) +
            dispPoly c r /
              (quadDiff r p (u (n + 1) m (l + 1)) (u (n + 2) m l) *
                quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)))) := by
      rw [hdiff10_a, hdiff10_b, hgp10, hgq10, neg_mul_neg, mul_comm
        (quadDiff r p (u (n + 1) m (l + 1)) (u (n + 2) m l))
        (quadDiff p q (u (n + 2) m l) (u (n + 1) (m + 1) l)), neg_mul, div_neg, sub_neg_eq_add]
    rw [hrhs01, hrhs10]
    linear_combination hsub

end NonPotentialSystem

end Papers.arxiv_2312_12684
