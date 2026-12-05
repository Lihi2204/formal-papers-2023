module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. W. Nijhoff, D. J. Zhang, "On the
   Lagrangian multiform structure of the extended lattice Boussinesq system", arXiv:2312.12684
   (v1), https://arxiv.org/abs/2312.12684v1, DOI: https://doi.org/10.46298/ocnmp.12759. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Multiform
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_12684.CornerEquations
public import Papers.arxiv_2312_12684.CubeAction
public import Papers.arxiv_2312_12684.Defs
public import Papers.arxiv_2312_12684.DoubleZero
public import Papers.arxiv_2312_12684.Lagrangians

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global 3D Witnesses and Compiled-Source Comparisons for Extended lBSQ

This module constructs global non-degenerate 3D rational and 1-soliton witnesses for the pure and
extended lattice Boussinesq multiform systems (`arXiv:2312.12684v1`), verifying joint
satisfiability of the 3D coupled equations, the lKP cube equation, the double-zero dual equation,
the 2D non-potential system, simultaneous 8-corner Euler--Lagrange criticality, surface
deformation invariance, and the counterexample to the compiled sign in `(3.5c)`.

## Main declarations

- **Global 3D rational pure lBSQ witness (`uRat3D`) and compiled-source comparisons**:
  `uRat3D`, `uRat3D_denom_ne_zero`, `uRat3D_quadDenom_pq_ne_zero`,
  `uRat3D_quadDenom_qr_ne_zero`, `uRat3D_quadDenom_rp_ne_zero`, `extBoussinesq3D_uRat3D`,
  `lkpCube_uRat3D`, `cornerELBSQU001_uRat3D`, `cornerELBSQCompiledU001_uRat3D_ne_zero`,
  `cubeActionBSQCompiled_eq_cubeActionBSQ_uRat3D`.
- **Global 3D rational 1-soliton witness (`uSol3D`, `vSol3D`, `wSol3D`)**:
  `solitonRho3D`, `uSol3D`, `vSol3D`, `wSol3D`, `solitonRho3D_pos`, `uSol3D_pos`, `uSol3D_lt_two`,
  `uSol3D_quadDenom_pq_ne_zero`, `uSol3D_quadDenom_qr_ne_zero`, `uSol3D_quadDenom_rp_ne_zero`,
  `extBoussinesq3D_soliton`, `lkpCube_soliton`, `doubleZeroDualBSQ_soliton`,
  `nonPotentialExtBSQ2D_soliton`, `hasDerivAt_cubeActionExtBSQ_soliton`,
  `extBSQSurfaceAction3D_eq_of_cubeFlip_soliton`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12684v1`):
- Section 3 (`\label{eq:CELc}`, and the 2D non-potential coupled system):
  non-degeneracy and joint satisfiability on global 3D solutions, plus compiled-source
  verification and disproof of the `+` sign in `(3.5c)`.

## Formalization Notes

In `main.tex` (`arXiv:2312.12684v1`), equation `(3.5c)`
(`\label{eq:CELc}`, line 478) prints
`+(p-q+\wh{\ol{u}}-\wt{\ol{u}})(p+q-\wh{\wt{\ol{u}}})` with `+` instead of `-`, disproved on
`uRat3D` by `cornerELBSQCompiledU001_uRat3D_ne_zero` (`3300 / 391 ≠ 0`).
-/

@[expose] public section

namespace Papers.arxiv_2312_12684

open PaperLib

/-! ### Global 3D rational pure lBSQ witness and compiled-source comparisons -/

section RationalWitness3D

/-- Global rational 3D pure lattice Boussinesq solution `u(n, m, l) = 1 / (n/3 + m/2 + l + 1/5)`.
-/
noncomputable def uRat3D (n m l : ℤ) : ℝ :=
  1 / ((n : ℝ) / 3 + (m : ℝ) / 2 + (l : ℝ) + 1 / 5)

theorem uRat3D_def (n m l : ℤ) :
    uRat3D n m l = 1 / ((n : ℝ) / 3 + (m : ℝ) / 2 + (l : ℝ) + 1 / 5) := rfl

theorem uRat3D_denom_ne_zero (n m l : ℤ) :
    (n : ℝ) / 3 + (m : ℝ) / 2 + (l : ℝ) + 1 / 5 ≠ 0 := by
  have h : (10 * n + 15 * m + 30 * l + 6 : ℤ) ≠ 0 := by omega
  have hr : ((10 * n + 15 * m + 30 * l + 6 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  push_cast at hr
  intro h0
  apply hr
  linarith

private theorem uRat3D_eq_thirty_div (n m l : ℤ) :
    uRat3D n m l = 30 / (10 * (n : ℝ) + 15 * (m : ℝ) + 30 * (l : ℝ) + 6) := by
  have hden : (10 * (n : ℝ) + 15 * (m : ℝ) + 30 * (l : ℝ) + 6) ≠ 0 := by
    have h : (10 * n + 15 * m + 30 * l + 6 : ℤ) ≠ 0 := by omega
    have hr : ((10 * n + 15 * m + 30 * l + 6 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
    push_cast at hr
    exact hr
  rw [uRat3D_def]
  field_simp
  ring

private theorem uRat3D_thirty_denom_ne_zero (n m l : ℤ) :
    10 * (n : ℝ) + 15 * (m : ℝ) + 30 * (l : ℝ) + 6 ≠ 0 := by
  have h : (10 * n + 15 * m + 30 * l + 6 : ℤ) ≠ 0 := by omega
  have hr : ((10 * n + 15 * m + 30 * l + 6 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  push_cast at hr
  exact hr

theorem uRat3D_quadDenom_pq_ne_zero (n m l : ℤ) :
    (3 : ℝ) - 2 + uRat3D n (m + 1) l - uRat3D (n + 1) m l ≠ 0 := by
  have d0 := uRat3D_thirty_denom_ne_zero n (m + 1) l
  have d1 := uRat3D_thirty_denom_ne_zero (n + 1) m l
  rw [uRat3D_eq_thirty_div, uRat3D_eq_thirty_div]
  push_cast at d0 d1 ⊢
  intro h0
  have h1 : ((10 * (n : ℝ) + 15 * ((m : ℝ) + 1) + 30 * (l : ℝ) + 6) *
      (10 * ((n : ℝ) + 1) + 15 * (m : ℝ) + 30 * (l : ℝ) + 6)) *
      (3 - 2 + 30 / (10 * (n : ℝ) + 15 * ((m : ℝ) + 1) + 30 * (l : ℝ) + 6) -
        30 / (10 * ((n : ℝ) + 1) + 15 * (m : ℝ) + 30 * (l : ℝ) + 6)) = 0 := by
    rw [h0, mul_zero]
  field_simp at h1
  set X : ℤ := 10 * n + 15 * m + 30 * l + 16
  have hX : ((X ^ 2 + 5 * X - 150 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast [X]
    linear_combination h1
  have hXi : X ^ 2 + 5 * X - 150 = 0 := Int.cast_injective hX
  have hfact : (X + 15) * (X - 10) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with hA | hB
  · have hmod : (10 * n + 15 * m + 30 * l + 31) % 5 = 1 := by omega
    rw [show X + 15 = 10 * n + 15 * m + 30 * l + 31 by simp only [X]; ring] at hA
    omega
  · have hmod : (10 * n + 15 * m + 30 * l + 6) % 5 = 1 := by omega
    rw [show X - 10 = 10 * n + 15 * m + 30 * l + 6 by simp only [X]; ring] at hB
    omega

theorem uRat3D_quadDenom_qr_ne_zero (n m l : ℤ) :
    (2 : ℝ) - 1 + uRat3D n m (l + 1) - uRat3D n (m + 1) l ≠ 0 := by
  have d0 := uRat3D_thirty_denom_ne_zero n m (l + 1)
  have d1 := uRat3D_thirty_denom_ne_zero n (m + 1) l
  rw [uRat3D_eq_thirty_div, uRat3D_eq_thirty_div]
  push_cast at d0 d1 ⊢
  intro h0
  have h1 : ((10 * (n : ℝ) + 15 * (m : ℝ) + 30 * ((l : ℝ) + 1) + 6) *
      (10 * (n : ℝ) + 15 * ((m : ℝ) + 1) + 30 * (l : ℝ) + 6)) *
      (2 - 1 + 30 / (10 * (n : ℝ) + 15 * (m : ℝ) + 30 * ((l : ℝ) + 1) + 6) -
        30 / (10 * (n : ℝ) + 15 * ((m : ℝ) + 1) + 30 * (l : ℝ) + 6)) = 0 := by
    rw [h0, mul_zero]
  field_simp at h1
  set X : ℤ := 10 * n + 15 * m + 30 * l + 21
  have hX : ((X ^ 2 + 15 * X - 450 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast [X]
    linear_combination h1
  have hXi : X ^ 2 + 15 * X - 450 = 0 := Int.cast_injective hX
  have hfact : (X + 30) * (X - 15) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with hA | hB
  · have hmod : (10 * n + 15 * m + 30 * l + 51) % 5 = 1 := by omega
    rw [show X + 30 = 10 * n + 15 * m + 30 * l + 51 by simp only [X]; ring] at hA
    omega
  · have hmod : (10 * n + 15 * m + 30 * l + 6) % 5 = 1 := by omega
    rw [show X - 15 = 10 * n + 15 * m + 30 * l + 6 by simp only [X]; ring] at hB
    omega

theorem uRat3D_quadDenom_rp_ne_zero (n m l : ℤ) :
    (1 : ℝ) - 3 + uRat3D (n + 1) m l - uRat3D n m (l + 1) ≠ 0 := by
  have d0 := uRat3D_thirty_denom_ne_zero (n + 1) m l
  have d1 := uRat3D_thirty_denom_ne_zero n m (l + 1)
  rw [uRat3D_eq_thirty_div, uRat3D_eq_thirty_div]
  push_cast at d0 d1 ⊢
  intro h0
  have h1 : ((10 * ((n : ℝ) + 1) + 15 * (m : ℝ) + 30 * (l : ℝ) + 6) *
      (10 * (n : ℝ) + 15 * (m : ℝ) + 30 * ((l : ℝ) + 1) + 6)) *
      (1 - 3 + 30 / (10 * ((n : ℝ) + 1) + 15 * (m : ℝ) + 30 * (l : ℝ) + 6) -
        30 / (10 * (n : ℝ) + 15 * (m : ℝ) + 30 * ((l : ℝ) + 1) + 6)) = 0 := by
    rw [h0, mul_zero]
  field_simp at h1
  set X : ℤ := 10 * n + 15 * m + 30 * l + 16
  have hX : ((-2 * X ^ 2 - 40 * X + 600 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast [X]
    linear_combination h1
  have hXi : X ^ 2 + 20 * X - 300 = 0 := by
    have hX0 : (-2 * X ^ 2 - 40 * X + 600 : ℤ) = 0 := Int.cast_injective hX
    linarith
  have hfact : (X + 30) * (X - 10) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with hA | hB
  · have hmod : (10 * n + 15 * m + 30 * l + 46) % 5 = 1 := by omega
    rw [show X + 30 = 10 * n + 15 * m + 30 * l + 46 by simp only [X]; ring] at hA
    omega
  · have hmod : (10 * n + 15 * m + 30 * l + 6) % 5 = 1 := by omega
    rw [show X - 10 = 10 * n + 15 * m + 30 * l + 6 by simp only [X]; ring] at hB
    omega

/-- `uRat3D` with trivial auxiliary fields solves the 3D coupled pure lattice Boussinesq system
at `(p, q, r) = (3, 2, 1)` for all `(n, m, l) : ℤ × ℤ × ℤ`. -/
theorem extBoussinesq3D_uRat3D (n m l : ℤ) :
    ExtBoussinesq3D ⟨0, 0, 1⟩ 3 2 1 uRat3D (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) n m l := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [div_eq_iff (uRat3D_quadDenom_pq_ne_zero n m l)]
    have d00 := uRat3D_thirty_denom_ne_zero n m l
    have d10 := uRat3D_thirty_denom_ne_zero (n + 1) m l
    have d01 := uRat3D_thirty_denom_ne_zero n (m + 1) l
    have d11 := uRat3D_thirty_denom_ne_zero (n + 1) (m + 1) l
    simp only [dispPoly_apply, uRat3D_eq_thirty_div]
    push_cast at d00 d10 d01 d11 ⊢; field_simp; ring
  · have d10 := uRat3D_thirty_denom_ne_zero (n + 1) m l
    have d01 := uRat3D_thirty_denom_ne_zero n (m + 1) l
    have d11 := uRat3D_thirty_denom_ne_zero (n + 1) (m + 1) l
    simp only [uRat3D_eq_thirty_div]
    push_cast at d10 d01 d11 ⊢; field_simp; ring
  · have d00 := uRat3D_thirty_denom_ne_zero n m l
    have d10 := uRat3D_thirty_denom_ne_zero (n + 1) m l
    have d01 := uRat3D_thirty_denom_ne_zero n (m + 1) l
    simp only [uRat3D_eq_thirty_div]
    push_cast at d00 d10 d01 ⊢; field_simp; ring
  · rw [div_eq_iff (uRat3D_quadDenom_qr_ne_zero n m l)]
    have d00 := uRat3D_thirty_denom_ne_zero n m l
    have d10 := uRat3D_thirty_denom_ne_zero n (m + 1) l
    have d01 := uRat3D_thirty_denom_ne_zero n m (l + 1)
    have d11 := uRat3D_thirty_denom_ne_zero n (m + 1) (l + 1)
    simp only [dispPoly_apply, uRat3D_eq_thirty_div]
    push_cast at d00 d10 d01 d11 ⊢; field_simp; ring
  · have d10 := uRat3D_thirty_denom_ne_zero n (m + 1) l
    have d01 := uRat3D_thirty_denom_ne_zero n m (l + 1)
    have d11 := uRat3D_thirty_denom_ne_zero n (m + 1) (l + 1)
    simp only [uRat3D_eq_thirty_div]
    push_cast at d10 d01 d11 ⊢; field_simp; ring
  · have d00 := uRat3D_thirty_denom_ne_zero n m l
    have d10 := uRat3D_thirty_denom_ne_zero n (m + 1) l
    have d01 := uRat3D_thirty_denom_ne_zero n m (l + 1)
    simp only [uRat3D_eq_thirty_div]
    push_cast at d00 d10 d01 ⊢; field_simp; ring
  · rw [div_eq_iff (uRat3D_quadDenom_rp_ne_zero n m l)]
    have d00 := uRat3D_thirty_denom_ne_zero n m l
    have d10 := uRat3D_thirty_denom_ne_zero n m (l + 1)
    have d01 := uRat3D_thirty_denom_ne_zero (n + 1) m l
    have d11 := uRat3D_thirty_denom_ne_zero (n + 1) m (l + 1)
    simp only [dispPoly_apply, uRat3D_eq_thirty_div]
    push_cast at d00 d10 d01 d11 ⊢; field_simp; ring
  · have d10 := uRat3D_thirty_denom_ne_zero n m (l + 1)
    have d01 := uRat3D_thirty_denom_ne_zero (n + 1) m l
    have d11 := uRat3D_thirty_denom_ne_zero (n + 1) m (l + 1)
    simp only [uRat3D_eq_thirty_div]
    push_cast at d10 d01 d11 ⊢; field_simp; ring
  · have d00 := uRat3D_thirty_denom_ne_zero n m l
    have d10 := uRat3D_thirty_denom_ne_zero n m (l + 1)
    have d01 := uRat3D_thirty_denom_ne_zero (n + 1) m l
    simp only [uRat3D_eq_thirty_div]
    push_cast at d00 d10 d01 ⊢; field_simp; ring

theorem lkpCube_uRat3D (n m l : ℤ) : lkpCube 3 2 1 uRat3D n m l = 0 :=
  lkpCube_eq_zero_of_extBoussinesq3D (extBoussinesq3D_uRat3D n m l)

/-- Vanishing of the repaired `u₀₀₁` corner Euler--Lagrange equation on `uRat3D`. -/
theorem cornerELBSQU001_uRat3D (n m l : ℤ) :
    cornerELBSQU001 3 2 1 uRat3D n m l = 0 := by
  set X : ℝ := 10 * (n : ℝ) + 15 * (m : ℝ) + 30 * (l : ℝ) + 6
  have h000 : uRat3D n m l = 30 / X := by rw [uRat3D_eq_thirty_div]
  have h100 : uRat3D (n + 1) m l = 30 / (X + 10) := by
    rw [uRat3D_eq_thirty_div]; push_cast; congr 1; simp only [X]; ring
  have h010 : uRat3D n (m + 1) l = 30 / (X + 15) := by
    rw [uRat3D_eq_thirty_div]; push_cast; congr 1; simp only [X]; ring
  have h001 : uRat3D n m (l + 1) = 30 / (X + 30) := by
    rw [uRat3D_eq_thirty_div]; push_cast; congr 1; simp only [X]; ring
  have h011 : uRat3D n (m + 1) (l + 1) = 30 / (X + 45) := by
    rw [uRat3D_eq_thirty_div]; push_cast; congr 1; simp only [X]; ring
  have h101 : uRat3D (n + 1) m (l + 1) = 30 / (X + 40) := by
    rw [uRat3D_eq_thirty_div]; push_cast; congr 1; simp only [X]; ring
  have h111 : uRat3D (n + 1) (m + 1) (l + 1) = 30 / (X + 55) := by
    rw [uRat3D_eq_thirty_div]; push_cast; congr 1; simp only [X]; ring
  have d000 : X ≠ 0 := uRat3D_thirty_denom_ne_zero n m l
  have d100 : X + 10 ≠ 0 := by
    have h0 := uRat3D_thirty_denom_ne_zero (n + 1) m l
    push_cast at h0
    intro h; apply h0; simp only [X] at h; linarith
  have d010 : X + 15 ≠ 0 := by
    have h0 := uRat3D_thirty_denom_ne_zero n (m + 1) l
    push_cast at h0
    intro h; apply h0; simp only [X] at h; linarith
  have d001 : X + 30 ≠ 0 := by
    have h0 := uRat3D_thirty_denom_ne_zero n m (l + 1)
    push_cast at h0
    intro h; apply h0; simp only [X] at h; linarith
  have d011 : X + 45 ≠ 0 := by
    have h0 := uRat3D_thirty_denom_ne_zero n (m + 1) (l + 1)
    push_cast at h0
    intro h; apply h0; simp only [X] at h; linarith
  have d101 : X + 40 ≠ 0 := by
    have h0 := uRat3D_thirty_denom_ne_zero (n + 1) m (l + 1)
    push_cast at h0
    intro h; apply h0; simp only [X] at h; linarith
  have d111 : X + 55 ≠ 0 := by
    have h0 := uRat3D_thirty_denom_ne_zero (n + 1) (m + 1) (l + 1)
    push_cast at h0
    intro h; apply h0; simp only [X] at h; linarith
  have hrp_denom : (1 : ℝ) - 3 + 30 / (X + 10) - 30 / (X + 30) ≠ 0 := by
    simpa [h100, h001] using uRat3D_quadDenom_rp_ne_zero n m l
  have hqr_denom : (2 : ℝ) - 1 + 30 / (X + 30) - 30 / (X + 15) ≠ 0 := by
    simpa [h001, h010] using uRat3D_quadDenom_qr_ne_zero n m l
  have hden_rp : X ^ 2 + 40 * X ≠ 0 := by
    intro h0
    apply hrp_denom
    have hcalc : (1 : ℝ) - 3 + 30 / (X + 10) - 30 / (X + 30) =
        -(2 * (X ^ 2 + 40 * X)) / ((X + 10) * (X + 30)) := by
      field_simp; ring
    rw [hcalc, h0]; simp
  have hinv_rp : (1 - 3 + 30 / (X + 10) - 30 / (X + 30))⁻¹ =
      -((X + 10) * (X + 30)) / (2 * (X ^ 2 + 40 * X)) := by
    have hcalc : (1 : ℝ) - 3 + 30 / (X + 10) - 30 / (X + 30) =
        -(2 * (X ^ 2 + 40 * X)) / ((X + 10) * (X + 30)) := by
      field_simp; ring
    rw [hcalc, inv_div, div_neg, neg_div]
  have hden_qr : X ^ 2 + 45 * X ≠ 0 := by
    intro h0
    apply hqr_denom
    have hcalc : (2 : ℝ) - 1 + 30 / (X + 30) - 30 / (X + 15) =
        (X ^ 2 + 45 * X) / ((X + 30) * (X + 15)) := by
      field_simp; ring
    rw [hcalc, h0]; simp
  have hinv_qr : (2 - 1 + 30 / (X + 30) - 30 / (X + 15))⁻¹ =
      ((X + 30) * (X + 15)) / (X ^ 2 + 45 * X) := by
    have hcalc : (2 : ℝ) - 1 + 30 / (X + 30) - 30 / (X + 15) =
        (X ^ 2 + 45 * X) / ((X + 30) * (X + 15)) := by
      field_simp; ring
    rw [hcalc, inv_div]
  rw [cornerELBSQU001_def, h000, h100, h010, h001, h011, h101, h111]
  have hdiv_rp : ((1 : ℝ) ^ 3 - 3 ^ 3) / (1 - 3 + 30 / (X + 10) - 30 / (X + 30)) =
      13 * (X + 10) * (X + 30) / (X ^ 2 + 40 * X) := by
    rw [div_eq_mul_inv, hinv_rp]
    field_simp; ring
  have hdiv_qr : ((2 : ℝ) ^ 3 - 1 ^ 3) / (2 - 1 + 30 / (X + 30) - 30 / (X + 15)) =
      7 * (X + 30) * (X + 15) / (X ^ 2 + 45 * X) := by
    rw [div_eq_mul_inv, hinv_qr]; ring
  rw [hdiv_rp, hdiv_qr]
  have hX40 : X ^ 2 + 40 * X = X * (X + 40) := by ring
  have hX45 : X ^ 2 + 45 * X = X * (X + 45) := by ring
  rw [hX40, hX45]
  field_simp
  ring

/-- Counterexample disproving the compiled sign in `(3.5c)` (`cornerELBSQCompiledU001`):
on `uRat3D` at `(0, 0, 0)` with `(p, q, r) = (3, 2, 1)`, `cornerELBSQCompiledU001` evaluates
to `3300 / 391 ≠ 0`. -/
theorem cornerELBSQCompiledU001_uRat3D_ne_zero :
    cornerELBSQCompiledU001 3 2 1 uRat3D 0 0 0 ≠ 0 := by
  have hval : cornerELBSQCompiledU001 3 2 1 uRat3D 0 0 0 = 3300 / 391 := by
    rw [cornerELBSQCompiledU001_def]
    simp only [uRat3D_def]
    norm_num
  rw [hval]
  norm_num

/-- Agreement of `cubeActionBSQCompiled` and `cubeActionBSQ` on `uRat3D` at `(0, 0, 0)` with
`(p, q, r) = (3, 2, 1)` (both vanish). -/
theorem cubeActionBSQCompiled_eq_cubeActionBSQ_uRat3D :
    cubeActionBSQCompiled 3 2 1 uRat3D 0 0 0 = cubeActionBSQ 3 2 1 uRat3D 0 0 0 :=
  (sub_eq_zero.mp (cubeActionBSQ_sub_cubeActionBSQCompiled 3 2 1 uRat3D 0 0 0
    (uRat3D_quadDenom_pq_ne_zero 0 0 0) (uRat3D_quadDenom_pq_ne_zero 0 0 1)
    (uRat3D_quadDenom_qr_ne_zero 0 0 0) (uRat3D_quadDenom_qr_ne_zero 1 0 0)
    (uRat3D_quadDenom_rp_ne_zero 0 0 0) (uRat3D_quadDenom_rp_ne_zero 0 1 0))).symm

end RationalWitness3D

/-! ### Global 3D rational 1-soliton witness for the extended lBSQ system -/

section SolitonWitness3D

/-- Three-dimensional plane-wave factor `ρ(n, m, l) = (2/3)^n (3/4)^m (9/11)^l` for the global
rational 1-soliton solution of the extended lBSQ system with `(p, q, r) = (7, 5, 2)`. -/
noncomputable def solitonRho3D (n m l : ℤ) : ℝ :=
  ((2 : ℝ) / 3) ^ n * ((3 : ℝ) / 4) ^ m * ((9 : ℝ) / 11) ^ l

theorem solitonRho3D_def (n m l : ℤ) :
    solitonRho3D n m l = ((2 : ℝ) / 3) ^ n * ((3 : ℝ) / 4) ^ m * ((9 : ℝ) / 11) ^ l := rfl

/-- Primary 3D 1-soliton field `u(n, m, l) = 2 ρ(n, m, l) / (1 + ρ(n, m, l))`. -/
noncomputable def uSol3D (n m l : ℤ) : ℝ :=
  2 * solitonRho3D n m l / (1 + solitonRho3D n m l)

theorem uSol3D_def (n m l : ℤ) :
    uSol3D n m l = 2 * solitonRho3D n m l / (1 + solitonRho3D n m l) := rfl

/-- First auxiliary 3D 1-soliton field `v(n, m, l) = -11 u(n, m, l)`. -/
noncomputable def vSol3D (n m l : ℤ) : ℝ :=
  -11 * uSol3D n m l

theorem vSol3D_def (n m l : ℤ) : vSol3D n m l = -11 * uSol3D n m l := rfl

/-- Second auxiliary 3D 1-soliton field `w(n, m, l) = -13 u(n, m, l)`. -/
noncomputable def wSol3D (n m l : ℤ) : ℝ :=
  -13 * uSol3D n m l

theorem wSol3D_def (n m l : ℤ) : wSol3D n m l = -13 * uSol3D n m l := rfl

theorem solitonRho3D_pos (n m l : ℤ) : 0 < solitonRho3D n m l := by
  rw [solitonRho3D_def]
  positivity

theorem uSol3D_pos (n m l : ℤ) : 0 < uSol3D n m l := by
  have hr := solitonRho3D_pos n m l
  rw [uSol3D_def]
  positivity

theorem uSol3D_lt_two (n m l : ℤ) : uSol3D n m l < 2 := by
  have hr := solitonRho3D_pos n m l
  rw [uSol3D_def, div_lt_iff₀ (by linarith)]
  linarith

theorem uSol3D_quadDenom_pq_ne_zero (n m l : ℤ) :
    (7 : ℝ) - 5 + uSol3D n (m + 1) l - uSol3D (n + 1) m l ≠ 0 := by
  have h1 := uSol3D_pos n (m + 1) l
  have h2 := uSol3D_lt_two (n + 1) m l
  linarith

theorem uSol3D_quadDenom_qr_ne_zero (n m l : ℤ) :
    (5 : ℝ) - 2 + uSol3D n m (l + 1) - uSol3D n (m + 1) l ≠ 0 := by
  have h1 := uSol3D_pos n m (l + 1)
  have h2 := uSol3D_lt_two n (m + 1) l
  linarith

theorem uSol3D_quadDenom_rp_ne_zero (n m l : ℤ) :
    (2 : ℝ) - 7 + uSol3D (n + 1) m l - uSol3D n m (l + 1) ≠ 0 := by
  have h1 := uSol3D_lt_two (n + 1) m l
  have h2 := uSol3D_pos n m (l + 1)
  linarith

/-- Global 3D 1-soliton witness solving `ExtBoussinesq3D solitonCoeffs 7 5 2` everywhere on `ℤ^3`.
-/
theorem extBoussinesq3D_soliton (n m l : ℤ) :
    ExtBoussinesq3D solitonCoeffs 7 5 2 uSol3D vSol3D wSol3D n m l := by
  set s : ℝ := solitonRho3D n m l
  have hs : 0 < s := solitonRho3D_pos n m l
  have h100 : solitonRho3D (n + 1) m l = (2 / 3) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (2 : ℝ) / 3 ≠ 0)]; ring
  have h010 : solitonRho3D n (m + 1) l = (3 / 4) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0)]; ring
  have h001 : solitonRho3D n m (l + 1) = (9 / 11) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (9 : ℝ) / 11 ≠ 0)]; ring
  have h110 : solitonRho3D (n + 1) (m + 1) l = (1 / 2) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (2 : ℝ) / 3 ≠ 0),
      zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0)]; ring
  have h011 : solitonRho3D n (m + 1) (l + 1) = (27 / 44) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0),
      zpow_add_one₀ (by norm_num : (9 : ℝ) / 11 ≠ 0)]; ring
  have h101 : solitonRho3D (n + 1) m (l + 1) = (6 / 11) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (2 : ℝ) / 3 ≠ 0),
      zpow_add_one₀ (by norm_num : (9 : ℝ) / 11 ≠ 0)]; ring
  have ha1 : solitonCoeffs.α₁ = -409 := solitonCoeffs_α₁
  have ha2 : solitonCoeffs.α₂ = 1 := solitonCoeffs_α₂
  have ha3 : solitonCoeffs.α₃ = 1 := solitonCoeffs_α₃
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [div_eq_iff (uSol3D_quadDenom_pq_ne_zero n m l)]
    simp only [uSol3D_def, vSol3D_def, wSol3D_def, dispPoly_apply, ha1, ha2, ha3,
      h100, h010, h110]
    rw [show solitonRho3D n m l = s from rfl]
    field_simp; ring
  · simp only [uSol3D_def, vSol3D_def, h100, h010, h110]; field_simp; ring
  · simp only [uSol3D_def, wSol3D_def, h100, h010]
    rw [show solitonRho3D n m l = s from rfl]; field_simp; ring
  · rw [div_eq_iff (uSol3D_quadDenom_qr_ne_zero n m l)]
    simp only [uSol3D_def, vSol3D_def, wSol3D_def, dispPoly_apply, ha1, ha2, ha3,
      h010, h001, h011]
    rw [show solitonRho3D n m l = s from rfl]
    field_simp; ring
  · simp only [uSol3D_def, vSol3D_def, h010, h001, h011]; field_simp; ring
  · simp only [uSol3D_def, wSol3D_def, h010, h001]
    rw [show solitonRho3D n m l = s from rfl]; field_simp; ring
  · rw [div_eq_iff (uSol3D_quadDenom_rp_ne_zero n m l)]
    simp only [uSol3D_def, vSol3D_def, wSol3D_def, dispPoly_apply, ha1, ha2, ha3,
      h001, h100, h101]
    rw [show solitonRho3D n m l = s from rfl]
    field_simp; ring
  · simp only [uSol3D_def, vSol3D_def, h001, h100, h101]; field_simp; ring
  · simp only [uSol3D_def, wSol3D_def, h001, h100]
    rw [show solitonRho3D n m l = s from rfl]; field_simp; ring

/-- Vanishing of `lkpCube` (`(3.7a)`) on the global 3D 1-soliton field `uSol3D`. -/
theorem lkpCube_soliton (n m l : ℤ) : lkpCube 7 5 2 uSol3D n m l = 0 :=
  lkpCube_eq_zero_of_extBoussinesq3D (extBoussinesq3D_soliton n m l)

/-- Satisfaction of the double-zero dual equation `(3.7b)` (`DoubleZeroDualBSQ`) on the global 3D
1-soliton field `uSol3D` at every lattice site `(n, m, l) : ℤ × ℤ × ℤ`. -/
theorem doubleZeroDualBSQ_soliton (n m l : ℤ) :
    DoubleZeroDualBSQ solitonCoeffs 7 5 2 uSol3D n m l := by
  rw [doubleZeroDualBSQ_def]
  set s : ℝ := solitonRho3D n m l
  have hs : 0 < s := solitonRho3D_pos n m l
  have h100 : solitonRho3D (n + 1) m l = (2 / 3) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (2 : ℝ) / 3 ≠ 0)]; ring
  have h010 : solitonRho3D n (m + 1) l = (3 / 4) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0)]; ring
  have h001 : solitonRho3D n m (l + 1) = (9 / 11) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (9 : ℝ) / 11 ≠ 0)]; ring
  have h110 : solitonRho3D (n + 1) (m + 1) l = (1 / 2) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (2 : ℝ) / 3 ≠ 0),
      zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0)]; ring
  have h011 : solitonRho3D n (m + 1) (l + 1) = (27 / 44) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0),
      zpow_add_one₀ (by norm_num : (9 : ℝ) / 11 ≠ 0)]; ring
  have h111 : solitonRho3D (n + 1) (m + 1) (l + 1) = (9 / 22) * s := by
    simp only [solitonRho3D_def, s, zpow_add_one₀ (by norm_num : (2 : ℝ) / 3 ≠ 0),
      zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0),
      zpow_add_one₀ (by norm_num : (9 : ℝ) / 11 ≠ 0)]; ring
  have hu000 : uSol3D n m l = 2 * s / (1 + s) := rfl
  have hu111 : uSol3D (n + 1) (m + 1) (l + 1) = 18 * s / (22 + 9 * s) := by
    rw [uSol3D_def, h111]; field_simp; ring
  have hA : quadDiff 7 5 (uSol3D (n + 1) m l) (uSol3D n (m + 1) l) =
      12 * (1 + s) * (2 + s) / ((4 + 3 * s) * (3 + 2 * s)) := by
    simp only [quadDiff_apply, uSol3D_def, h100, h010]; field_simp; ring
  have hB : quadDiff 5 2 (uSol3D n (m + 1) l) (uSol3D n m (l + 1)) =
      3 * (1 + s) * (44 + 27 * s) / ((11 + 9 * s) * (4 + 3 * s)) := by
    simp only [quadDiff_apply, uSol3D_def, h010, h001]; field_simp; ring
  have hC : quadDiff 2 7 (uSol3D n m (l + 1)) (uSol3D (n + 1) m l) =
      -15 * (1 + s) * (11 + 6 * s) / ((3 + 2 * s) * (11 + 9 * s)) := by
    simp only [quadDiff_apply, uSol3D_def, h001, h100]; field_simp; ring
  have hD : quadDiff 2 7 (uSol3D n (m + 1) (l + 1)) (uSol3D (n + 1) (m + 1) l) =
      -5 * (4 + 3 * s) * (22 + 9 * s) / ((2 + s) * (44 + 27 * s)) := by
    simp only [quadDiff_apply, uSol3D_def, h110, h011]; field_simp; ring
  have ha1 : solitonCoeffs.α₁ = -409 := solitonCoeffs_α₁
  have ha2 : solitonCoeffs.α₂ = 1 := solitonCoeffs_α₂
  have ha3 : solitonCoeffs.α₃ = 1 := solitonCoeffs_α₃
  have hPp : dispPoly solitonCoeffs 7 = -2569 := by
    simp only [dispPoly_apply, ha1, ha2, ha3]; norm_num
  have hPq : dispPoly solitonCoeffs 5 = -1945 := by
    simp only [dispPoly_apply, ha1, ha2, ha3]; norm_num
  have hPr : dispPoly solitonCoeffs 2 = -814 := by
    simp only [dispPoly_apply, ha1, ha2, ha3]; norm_num
  rw [hu000, hu111, hA, hB, hC, hD, ha2, ha3, hPp, hPq, hPr]
  field_simp
  ring

/-- Global non-degenerate witness for the coupled 2D non-potential extended lBSQ system
`(3.8a)`--`(3.8b)` via `(gammaP 7 2 uSol3D, gammaQ 5 2 uSol3D)` everywhere on `ℤ^3`. -/
theorem nonPotentialExtBSQ2D_soliton (n m l : ℤ) :
    NonPotentialExtBSQ2D solitonCoeffs 7 5 2 (gammaP 7 2 uSol3D) (gammaQ 5 2 uSol3D) n m l :=
  nonPotentialExtBSQ2D_of_doubleZero solitonCoeffs 7 5 2 uSol3D n m l
    (lkpCube_soliton n m l)
    (lkpCube_soliton n (m + 1) l)
    (doubleZeroDualBSQ_soliton n (m + 1) l)
    (doubleZeroDualBSQ_soliton (n + 1) m l)
    (uSol3D_quadDenom_qr_ne_zero n m l)
    (uSol3D_quadDenom_rp_ne_zero n m l)
    (by
      rw [quadDiff_apply]
      simpa [show m + 1 + 1 = m + 2 by omega] using uSol3D_quadDenom_pq_ne_zero n (m + 1) l)
    (by
      rw [quadDiff_apply]
      exact uSol3D_quadDenom_rp_ne_zero n (m + 2) l)
    (by
      rw [quadDiff_apply]
      simpa [show m + 1 + 1 = m + 2 by omega] using uSol3D_quadDenom_qr_ne_zero (n + 1) (m + 1) l)

/-- Simultaneous vanishing of all eight corner Euler--Lagrange perturbation derivatives of
`cubeActionExtBSQ solitonCoeffs 7 5 2` on the global 3D 1-soliton field `uSol3D`. -/
theorem hasDerivAt_cubeActionExtBSQ_soliton (n m l : ℤ) (k : Fin 8) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeActionExtBSQ solitonCoeffs 7 5 2
        (fun x y z ↦ uSol3D x y z + ε * Dynamics.siteBump3D
          (n + (Dynamics.cubeCornerOffset k).1)
          (m + (Dynamics.cubeCornerOffset k).2.1)
          (l + (Dynamics.cubeCornerOffset k).2.2) x y z)
        n m l)
      0 0 :=
  (cubeClosure_and_cornerCritical_of_doubleZero_extBSQ solitonCoeffs 7 5 2 uSol3D n m l
    (uSol3D_quadDenom_pq_ne_zero n m l) (uSol3D_quadDenom_pq_ne_zero n m (l + 1))
    (uSol3D_quadDenom_qr_ne_zero n m l) (uSol3D_quadDenom_qr_ne_zero (n + 1) m l)
    (uSol3D_quadDenom_rp_ne_zero n m l) (uSol3D_quadDenom_rp_ne_zero n (m + 1) l)
    (lkpCube_soliton n m l) (doubleZeroDualBSQ_soliton n m l)).2 k

/-- Surface deformation invariance of `extBSQSurfaceAction3D` on the global 3D 1-soliton field
`uSol3D` across any elementary 3-cube flip. -/
theorem extBSQSurfaceAction3D_eq_of_cubeFlip_soliton (n m l : ℤ)
    {S S' : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ}
    (hflip : S' - S = Dynamics.cubeBoundaryChain3D n m l) :
    extBSQSurfaceAction3D solitonCoeffs 7 5 2 uSol3D S' =
      extBSQSurfaceAction3D solitonCoeffs 7 5 2 uSol3D S :=
  extBSQSurfaceAction3D_eq_of_cubeFlip solitonCoeffs 7 5 2 uSol3D n m l hflip
    (cubeActionExtBSQ_eq_zero_of_lkpCube solitonCoeffs 7 5 2 uSol3D n m l
      (uSol3D_quadDenom_pq_ne_zero n m l) (uSol3D_quadDenom_pq_ne_zero n m (l + 1))
      (uSol3D_quadDenom_qr_ne_zero n m l) (uSol3D_quadDenom_qr_ne_zero (n + 1) m l)
      (uSol3D_quadDenom_rp_ne_zero n m l) (uSol3D_quadDenom_rp_ne_zero n (m + 1) l)
      (lkpCube_soliton n m l))

end SolitonWitness3D

end Papers.arxiv_2312_12684
