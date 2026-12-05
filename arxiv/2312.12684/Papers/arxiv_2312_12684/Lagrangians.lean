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
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2312_12684.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Lattice Boussinesq Equations and Component Lagrangians

This module formalizes Sections 1 and 2 (together with the Section 4 hierarchy sum) of
Nijhoff and Zhang (`arXiv:2312.12684v1`) on the extended lattice Boussinesq (lBSQ) system under
standard Lean axioms.

## Main declarations

- **Coupled system specializations and 9-point scalar elimination (`Section 1`--`Section 2`)**:
  `lpKdV_iff_extBoussinesq2D`, `fullBoussinesq2D_of_extBoussinesq2D`.
- **Hierarchy combination and real/complex bridge (`Section 2`, `Section 4`)**:
  `lagrangianHierarchy_three`, `ofReal_lagrangianExtBSQ`.
- **Coordinate derivatives and discrete Euler--Lagrange variational equivalence (`Section 2`)**:
  `hasDerivAt_lagrangianExtBSQ_x₀₀`, `hasDerivAt_lagrangianExtBSQ_x₁₀`,
  `hasDerivAt_lagrangianExtBSQ_x₀₁`, `hasDerivAt_lagrangianExtBSQ_x₁₁`,
  `hasDerivAt_quadPatchAction_extBSQ`, `discreteEL_lagrangianTriv_iff_linearWave`,
  `discreteEL_lagrangianKdV_iff`, `discreteEL_lagrangianKdV_of_lpKdV`,
  `discreteEL_lagrangianBSQ_iff`, `discreteEL_lagrangianExtBSQ_iff_fullBSQ`,
  `hasDerivAt_quadPatchAction_extBSQ_zero_iff_fullBSQ`,
  `hasDerivAt_quadPatchAction_triv_zero_iff_linearWave`,
  `hasDerivAt_quadPatchAction_kdv_zero_iff`, `hasDerivAt_quadPatchAction_bsq_zero_iff`.
- **Rational 1-soliton witness**: `solitonCoeffs`, `solitonRho`, `uSol2D`, `vSol2D`, `wSol2D`,
  `uSol2D_quadDenom_pos`, `extBoussinesq2D_soliton`, `fullBoussinesq2D_soliton`,
  `hasDerivAt_quadPatchAction_extBSQ_soliton`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12684v1`):
- Section 1 (`\label{eq:extBSQ}`, `\label{eq:extBSQa}`--`\label{eq:extBSQc}`): three-component
  extended lBSQ system and parameter specializations.
- Section 2 (`\label{eq:LBSQLagr}`--`\label{eq:fullBSQ}`): component Lagrangians for the first
  three members of the lattice Gel'fand--Dikii hierarchy, their linear combination, discrete
  Euler--Lagrange equations, and elimination of auxiliary fields to the 9-point scalar equation.
- Section 4: linear combination of hierarchy Lagrangians.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_12684

open PaperLib

/-! ### Coupled system specializations and 9-point scalar elimination -/

section PlanarReduction

/-- On any quad with nonvanishing denominator `p - q + u(n, m+1) - u(n+1, m) ≠ 0`, the lattice
potential KdV quad equation is equivalent to the `⟨0, 1, 0⟩` specialization of the coupled
extended lBSQ system for suitable auxiliary fields `v, w`. -/
theorem lpKdV_iff_extBoussinesq2D {K : Type*} [Field K] {p q : K} {u : ℤ → ℤ → K} {n m : ℤ}
    (hD : p - q + u n (m + 1) - u (n + 1) m ≠ 0) :
    LatticePotentialKdV2D p q u n m ↔ ∃ v w, ExtBoussinesq2D ⟨0, 1, 0⟩ p q u v w n m := by
  classical
  constructor
  · intro hkdv
    refine ⟨fun i j ↦ if i = n ∧ j = m + 1 then
        (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) +
          q * u (n + 1) m - p * u n (m + 1)
      else 0,
      fun i j ↦ if i = n ∧ j = m + 1 then
        -(p - q + u n (m + 1) - u (n + 1) m) * u n m + p * u (n + 1) m - q * u n (m + 1)
      else 0, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [dispPoly_apply, zero_mul, zero_sub, one_mul]
      rw [div_eq_iff hD]
      have hmul : (p - q + u n (m + 1) - u (n + 1) m) * (p + q + u n m - u (n + 1) (m + 1)) =
          p ^ 2 - q ^ 2 := hkdv
      linear_combination hmul
    · simp
    · simp
  · rintro ⟨v, w, h⟩
    have hA := h.eqA
    simp only [dispPoly_apply, zero_mul, zero_sub, one_mul] at hA
    rw [div_eq_iff hD] at hA
    rw [latticePotentialKdV2D_def]
    linear_combination hA

/-- Elimination of auxiliary fields `v, w` from the coupled extended lBSQ system across the
four elementary quads `(n, m)`, `(n, m - 1)`, `(n - 1, m)`, and `(n - 1, m - 1)` yields the
9-point scalar extended lBSQ equation at `(n, m)`. -/
theorem fullBoussinesq2D_of_extBoussinesq2D {K : Type*} [Field K]
    {c : BoussinesqCoeffs K} {p q : K} {u v w : ℤ → ℤ → K} {n m : ℤ}
    (h00 : ExtBoussinesq2D c p q u v w n m)
    (h01 : ExtBoussinesq2D c p q u v w n (m - 1))
    (h10 : ExtBoussinesq2D c p q u v w (n - 1) m)
    (h11 : ExtBoussinesq2D c p q u v w (n - 1) (m - 1)) :
    FullBoussinesq2D c p q u n m := by
  have hA01 := h01.eqA
  have hA10 := h10.eqA
  have hB00 := h00.eqB
  have hC11 := h11.eqC
  have hm1 : m - 1 + 1 = m := sub_add_cancel m 1
  have hn1 : n - 1 + 1 = n := sub_add_cancel n 1
  rw [hm1] at hA01 hC11
  rw [hn1] at hA10 hC11
  rw [fullBoussinesq2D_def, hA01, hA10]
  linear_combination -c.α₃ * hB00 + c.α₃ * hC11

/-- Three-level specialization of `lagrangianHierarchy` matching `lagrangianExtBSQ`. -/
theorem lagrangianHierarchy_three (c : BoussinesqCoeffs ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianHierarchy ![c.α₁, c.α₂, c.α₃]
      ![lagrangianTriv, lagrangianKdV, lagrangianBSQ]
      p q x₀₀ x₁₀ x₀₁ x₁₁ =
      lagrangianExtBSQ c p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  simp [lagrangianHierarchy_apply, Fin.sum_univ_three, lagrangianExtBSQ_apply, add_assoc]

/-- Real-to-complex coercion identity for `lagrangianExtBSQ` on `0 < p - q + x₀₁ - x₁₀`. -/
theorem ofReal_lagrangianExtBSQ (c : BoussinesqCoeffs ℝ) {p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ}
    (hD : 0 < p - q + x₀₁ - x₁₀) :
    ((lagrangianExtBSQ c p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℂ) =
      lagrangianExtBSQC ⟨c.α₁, c.α₂, c.α₃⟩ p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  have hlog : ((Real.log (p - q + x₀₁ - x₁₀) : ℝ) : ℂ) =
      Complex.log ((p : ℂ) - q + x₀₁ - x₁₀) := by
    rw [Complex.ofReal_log (le_of_lt hD)]
    push_cast
    rfl
  simp only [lagrangianExtBSQ_def, lagrangianTriv_def, lagrangianKdV_def, lagrangianBSQ_def,
    lagrangianExtBSQC_def, lagrangianTrivC_def, lagrangianKdVC_def, lagrangianBSQC_def]
  push_cast
  rw [hlog]

end PlanarReduction

/-! ### Coordinate derivatives and discrete Euler--Lagrange variational equivalence -/

section VariationalCalculus

private theorem hasDerivAt_log_sub_ne {a x : ℝ} (h : a - x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (a - t)) (-1 / (a - x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a - t) (-1) x := by
    simpa using (hasDerivAt_const x a).fun_sub (hasDerivAt_id x)
  simpa [div_eq_mul_inv] using h1.log h

private theorem hasDerivAt_log_add_ne {a x : ℝ} (h : a + x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (a + t)) (1 / (a + x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + t) 1 x := by
    simpa using (hasDerivAt_const x a).fun_add (hasDerivAt_id x)
  simpa [div_eq_mul_inv] using h1.log h

/-- Partial derivative of `lagrangianExtBSQ c p q` with respect to `x₀₀`. -/
theorem hasDerivAt_lagrangianExtBSQ_x₀₀ (c : BoussinesqCoeffs ℝ)
    (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    HasDerivAt (fun t ↦ lagrangianExtBSQ c p q t x₁₀ x₀₁ x₁₁)
      (c.α₂ * (p - q + x₀₁ - x₁₀) -
        c.α₃ * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀)) x₀₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (p - q) * Real.log (p - q + x₀₁ - x₁₀)) 0 x₀₀ :=
    hasDerivAt_const x₀₀ _
  have h2 : HasDerivAt
      (fun t : ℝ ↦ (q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) +
        t * (x₀₁ - x₁₀) + (p - q) * (t - x₁₁))
      (p - q + x₀₁ - x₁₀) x₀₀ := by
    have ha := ((hasDerivAt_const x₀₀
      ((q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀))).fun_add
      ((hasDerivAt_id x₀₀).mul_const (x₀₁ - x₁₀))).fun_add
      ((hasDerivAt_const x₀₀ (p - q)).fun_mul
        ((hasDerivAt_id x₀₀).fun_sub (hasDerivAt_const x₀₀ x₁₁)))
    refine ha.congr_deriv ?_
    simp only [id_eq]
    ring
  have h3 : HasDerivAt
      (fun t : ℝ ↦ (p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
        (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
        (p + q + t) * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀) +
        x₁₁ * (q * x₁₀ - p * x₀₁))
      (-(p + q - x₁₁) * (p - q + x₀₁ - x₁₀)) x₀₀ := by
    have hlin : HasDerivAt (fun t ↦ p + q + t) 1 x₀₀ := by
      simpa using (hasDerivAt_const x₀₀ (p + q)).fun_add (hasDerivAt_id x₀₀)
    have ha := ((hasDerivAt_const x₀₀
      ((p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
        (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀))).fun_sub
      ((hlin.mul_const (p + q - x₁₁)).mul_const (p - q + x₀₁ - x₁₀))).fun_add
      (hasDerivAt_const x₀₀ (x₁₁ * (q * x₁₀ - p * x₀₁)))
    refine ha.congr_deriv ?_
    ring
  have hfn : (fun t ↦ lagrangianExtBSQ c p q t x₁₀ x₀₁ x₁₁) =
      fun t ↦ c.α₁ * ((p - q) * Real.log (p - q + x₀₁ - x₁₀)) +
        c.α₂ * ((q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) +
          t * (x₀₁ - x₁₀) + (p - q) * (t - x₁₁)) +
        c.α₃ * ((p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
          (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
          (p + q + t) * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀) +
          x₁₁ * (q * x₁₀ - p * x₀₁)) := rfl
  rw [hfn]
  refine (((h1.const_mul c.α₁).fun_add (h2.const_mul c.α₂)).fun_add
    (h3.const_mul c.α₃)).congr_deriv ?_
  ring

/-- Partial derivative of `lagrangianExtBSQ c p q` with respect to `x₁₀` when
`p - q + x₀₁ - x₁₀ ≠ 0`. -/
theorem hasDerivAt_lagrangianExtBSQ_x₁₀ (c : BoussinesqCoeffs ℝ)
    (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) (hD : p - q + x₀₁ - x₁₀ ≠ 0) :
    HasDerivAt (fun t ↦ lagrangianExtBSQ c p q x₀₀ t x₀₁ x₁₁)
      (-(dispPoly c p - dispPoly c q) / (p - q + x₀₁ - x₁₀) -
        c.α₂ * x₀₀ +
        c.α₃ * (-(p ^ 2 + p * q + q ^ 2) +
          (p + q + x₀₀) * (p + q - x₁₁) + q * x₁₁)) x₁₀ := by
  have hlog := hasDerivAt_log_sub_ne (a := p - q + x₀₁) (x := x₁₀) hD
  have h1 : HasDerivAt (fun t : ℝ ↦ (p - q) * Real.log (p - q + x₀₁ - t))
      (-(p - q) / (p - q + x₀₁ - x₁₀)) x₁₀ := by
    refine ((hasDerivAt_const x₁₀ (p - q)).fun_mul hlog).congr_deriv ?_; ring
  have h2 : HasDerivAt
      (fun t : ℝ ↦ (q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - t) +
        x₀₀ * (x₀₁ - t) + (p - q) * (x₀₀ - x₁₁))
      ((p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) - x₀₀) x₁₀ := by
    have ha := (((hasDerivAt_const x₁₀ (q ^ 2 - p ^ 2)).fun_mul hlog).fun_add
      ((hasDerivAt_const x₁₀ x₀₀).fun_mul
        ((hasDerivAt_const x₁₀ x₀₁).fun_sub (hasDerivAt_id x₁₀)))).fun_add
      (hasDerivAt_const x₁₀ ((p - q) * (x₀₀ - x₁₁)))
    refine ha.congr_deriv ?_
    simp only [id_eq]
    ring
  have h3 : HasDerivAt
      (fun t : ℝ ↦ (p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - t) +
        (p ^ 2 + p * q + q ^ 2) * (x₀₁ - t) -
        (p + q + x₀₀) * (p + q - x₁₁) * (p - q + x₀₁ - t) +
        x₁₁ * (q * t - p * x₀₁))
      (-(p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) - (p ^ 2 + p * q + q ^ 2) +
        (p + q + x₀₀) * (p + q - x₁₁) + q * x₁₁) x₁₀ := by
    have hD' : HasDerivAt (fun t ↦ p - q + x₀₁ - t) (-1) x₁₀ := by
      simpa using (hasDerivAt_const x₁₀ (p - q + x₀₁)).fun_sub (hasDerivAt_id x₁₀)
    have ha := ((((hasDerivAt_const x₁₀ (p ^ 3 - q ^ 3)).fun_mul hlog).fun_add
      ((hasDerivAt_const x₁₀ (p ^ 2 + p * q + q ^ 2)).fun_mul
        ((hasDerivAt_const x₁₀ x₀₁).fun_sub (hasDerivAt_id x₁₀)))).fun_sub
      ((hasDerivAt_const x₁₀ ((p + q + x₀₀) * (p + q - x₁₁))).fun_mul hD')).fun_add
      ((hasDerivAt_const x₁₀ x₁₁).fun_mul
        (((hasDerivAt_const x₁₀ q).fun_mul (hasDerivAt_id x₁₀)).fun_sub
          (hasDerivAt_const x₁₀ (p * x₀₁))))
    refine ha.congr_deriv ?_
    simp only [id_eq]
    ring
  have hfn : (fun t ↦ lagrangianExtBSQ c p q x₀₀ t x₀₁ x₁₁) =
      fun t ↦ c.α₁ * ((p - q) * Real.log (p - q + x₀₁ - t)) +
        c.α₂ * ((q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - t) +
          x₀₀ * (x₀₁ - t) + (p - q) * (x₀₀ - x₁₁)) +
        c.α₃ * ((p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - t) +
          (p ^ 2 + p * q + q ^ 2) * (x₀₁ - t) -
          (p + q + x₀₀) * (p + q - x₁₁) * (p - q + x₀₁ - t) +
          x₁₁ * (q * t - p * x₀₁)) := rfl
  rw [hfn]
  refine (((h1.const_mul c.α₁).fun_add (h2.const_mul c.α₂)).fun_add
    (h3.const_mul c.α₃)).congr_deriv ?_
  simp only [dispPoly_apply]
  ring

/-- Partial derivative of `lagrangianExtBSQ c p q` with respect to `x₀₁` when
`p - q + x₀₁ - x₁₀ ≠ 0`. -/
theorem hasDerivAt_lagrangianExtBSQ_x₀₁ (c : BoussinesqCoeffs ℝ)
    (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) (hD : p - q + x₀₁ - x₁₀ ≠ 0) :
    HasDerivAt (fun t ↦ lagrangianExtBSQ c p q x₀₀ x₁₀ t x₁₁)
      ((dispPoly c p - dispPoly c q) / (p - q + x₀₁ - x₁₀) +
        c.α₂ * x₀₀ +
        c.α₃ * ((p ^ 2 + p * q + q ^ 2) -
          (p + q + x₀₀) * (p + q - x₁₁) - p * x₁₁)) x₀₁ := by
  have hlog := hasDerivAt_log_add_ne (a := p - q - x₁₀) (x := x₀₁) (by
    convert hD using 1; ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ (p - q) * Real.log (p - q - x₁₀ + t))
      ((p - q) / (p - q + x₀₁ - x₁₀)) x₀₁ := by
    refine ((hasDerivAt_const x₀₁ (p - q)).fun_mul hlog).congr_deriv ?_; ring
  have h2 : HasDerivAt
      (fun t : ℝ ↦ (q ^ 2 - p ^ 2) * Real.log (p - q - x₁₀ + t) +
        x₀₀ * (t - x₁₀) + (p - q) * (x₀₀ - x₁₁))
      (-(p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) + x₀₀) x₀₁ := by
    have ha := (((hasDerivAt_const x₀₁ (q ^ 2 - p ^ 2)).fun_mul hlog).fun_add
      ((hasDerivAt_const x₀₁ x₀₀).fun_mul
        ((hasDerivAt_id x₀₁).fun_sub (hasDerivAt_const x₀₁ x₁₀)))).fun_add
      (hasDerivAt_const x₀₁ ((p - q) * (x₀₀ - x₁₁)))
    refine ha.congr_deriv ?_
    simp only [id_eq]
    ring
  have h3 : HasDerivAt
      (fun t : ℝ ↦ (p ^ 3 - q ^ 3) * Real.log (p - q - x₁₀ + t) +
        (p ^ 2 + p * q + q ^ 2) * (t - x₁₀) -
        (p + q + x₀₀) * (p + q - x₁₁) * (p - q - x₁₀ + t) +
        x₁₁ * (q * x₁₀ - p * t))
      ((p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) + (p ^ 2 + p * q + q ^ 2) -
        (p + q + x₀₀) * (p + q - x₁₁) - p * x₁₁) x₀₁ := by
    have hD' : HasDerivAt (fun t ↦ p - q - x₁₀ + t) 1 x₀₁ := by
      simpa using (hasDerivAt_const x₀₁ (p - q - x₁₀)).fun_add (hasDerivAt_id x₀₁)
    have ha := ((((hasDerivAt_const x₀₁ (p ^ 3 - q ^ 3)).fun_mul hlog).fun_add
      ((hasDerivAt_const x₀₁ (p ^ 2 + p * q + q ^ 2)).fun_mul
        ((hasDerivAt_id x₀₁).fun_sub (hasDerivAt_const x₀₁ x₁₀)))).fun_sub
      ((hasDerivAt_const x₀₁ ((p + q + x₀₀) * (p + q - x₁₁))).fun_mul hD')).fun_add
      ((hasDerivAt_const x₀₁ x₁₁).fun_mul
        ((hasDerivAt_const x₀₁ (q * x₁₀)).fun_sub
          ((hasDerivAt_const x₀₁ p).fun_mul (hasDerivAt_id x₀₁))))
    refine ha.congr_deriv ?_
    simp only [id_eq]
    ring
  have hfn : (fun t ↦ lagrangianExtBSQ c p q x₀₀ x₁₀ t x₁₁) =
      fun t ↦ c.α₁ * ((p - q) * Real.log (p - q - x₁₀ + t)) +
        c.α₂ * ((q ^ 2 - p ^ 2) * Real.log (p - q - x₁₀ + t) +
          x₀₀ * (t - x₁₀) + (p - q) * (x₀₀ - x₁₁)) +
        c.α₃ * ((p ^ 3 - q ^ 3) * Real.log (p - q - x₁₀ + t) +
          (p ^ 2 + p * q + q ^ 2) * (t - x₁₀) -
          (p + q + x₀₀) * (p + q - x₁₁) * (p - q - x₁₀ + t) +
          x₁₁ * (q * x₁₀ - p * t)) := by
    ext t
    simp only [lagrangianExtBSQ_def, lagrangianTriv_def, lagrangianKdV_def, lagrangianBSQ_def,
      sub_add_eq_add_sub]
  rw [hfn]
  refine (((h1.const_mul c.α₁).fun_add (h2.const_mul c.α₂)).fun_add
    (h3.const_mul c.α₃)).congr_deriv ?_
  simp only [dispPoly_apply]
  ring

/-- Partial derivative of `lagrangianExtBSQ c p q` with respect to `x₁₁`. -/
theorem hasDerivAt_lagrangianExtBSQ_x₁₁ (c : BoussinesqCoeffs ℝ)
    (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    HasDerivAt (fun t ↦ lagrangianExtBSQ c p q x₀₀ x₁₀ x₀₁ t)
      (c.α₂ * (q - p) +
        c.α₃ * ((p + q + x₀₀) * (p - q + x₀₁ - x₁₀) + q * x₁₀ - p * x₀₁)) x₁₁ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (p - q) * Real.log (p - q + x₀₁ - x₁₀)) 0 x₁₁ :=
    hasDerivAt_const x₁₁ _
  have h2 : HasDerivAt
      (fun t : ℝ ↦ (q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) +
        x₀₀ * (x₀₁ - x₁₀) + (p - q) * (x₀₀ - t))
      (q - p) x₁₁ := by
    have ha := (hasDerivAt_const x₁₁
      ((q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) + x₀₀ * (x₀₁ - x₁₀))).fun_add
      ((hasDerivAt_const x₁₁ (p - q)).fun_mul
        ((hasDerivAt_const x₁₁ x₀₀).fun_sub (hasDerivAt_id x₁₁)))
    refine ha.congr_deriv ?_
    simp only [id_eq]
    ring
  have h3 : HasDerivAt
      (fun t : ℝ ↦ (p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
        (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
        (p + q + x₀₀) * (p + q - t) * (p - q + x₀₁ - x₁₀) +
        t * (q * x₁₀ - p * x₀₁))
      ((p + q + x₀₀) * (p - q + x₀₁ - x₁₀) + q * x₁₀ - p * x₀₁) x₁₁ := by
    have hD' : HasDerivAt (fun t ↦ p + q - t) (-1) x₁₁ := by
      simpa using (hasDerivAt_const x₁₁ (p + q)).fun_sub (hasDerivAt_id x₁₁)
    have ha := ((hasDerivAt_const x₁₁
      ((p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
        (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀))).fun_sub
      (((hasDerivAt_const x₁₁ (p + q + x₀₀)).fun_mul hD').mul_const
        (p - q + x₀₁ - x₁₀))).fun_add
      ((hasDerivAt_id x₁₁).mul_const (q * x₁₀ - p * x₀₁))
    refine ha.congr_deriv ?_
    ring
  have hfn : (fun t ↦ lagrangianExtBSQ c p q x₀₀ x₁₀ x₀₁ t) =
      fun t ↦ c.α₁ * ((p - q) * Real.log (p - q + x₀₁ - x₁₀)) +
        c.α₂ * ((q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) +
          x₀₀ * (x₀₁ - x₁₀) + (p - q) * (x₀₀ - t)) +
        c.α₃ * ((p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
          (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
          (p + q + x₀₀) * (p + q - t) * (p - q + x₀₁ - x₁₀) +
          t * (q * x₁₀ - p * x₀₁)) := rfl
  rw [hfn]
  refine (((h1.const_mul c.α₁).fun_add (h2.const_mul c.α₂)).fun_add
    (h3.const_mul c.α₃)).congr_deriv ?_
  ring

/-- First variation of the 4-quad patch action for `lagrangianExtBSQ` with respect to `u(n, m)`
equals `discreteELExtBSQ c p q u n m`. -/
theorem hasDerivAt_quadPatchAction_extBSQ (c : BoussinesqCoeffs ℝ) {p q : ℝ}
    {u : ℤ → ℤ → ℝ} {n m : ℤ}
    (h10 : p - q + u (n - 1) (m + 1) - u n m ≠ 0)
    (h01 : p - q + u n m - u (n + 1) (m - 1) ≠ 0) :
    HasDerivAt
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianExtBSQ c p q)
        (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m)
      (discreteELExtBSQ c p q u n m) 0 := by
  let dL₀ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₀₀ x₁₀ x₀₁ x₁₁ ↦
    c.α₂ * (p - q + x₀₁ - x₁₀) - c.α₃ * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀)
  let dL₁ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₀₀ x₁₀ x₀₁ x₁₁ ↦
    -(dispPoly c p - dispPoly c q) / (p - q + x₀₁ - x₁₀) - c.α₂ * x₀₀ +
      c.α₃ * (-(p ^ 2 + p * q + q ^ 2) + (p + q + x₀₀) * (p + q - x₁₁) + q * x₁₁)
  let dL₂ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₀₀ x₁₀ x₀₁ x₁₁ ↦
    (dispPoly c p - dispPoly c q) / (p - q + x₀₁ - x₁₀) + c.α₂ * x₀₀ +
      c.α₃ * ((p ^ 2 + p * q + q ^ 2) - (p + q + x₀₀) * (p + q - x₁₁) - p * x₁₁)
  let dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₀₀ x₁₀ x₀₁ x₁₁ ↦
    c.α₂ * (q - p) + c.α₃ * ((p + q + x₀₀) * (p - q + x₀₁ - x₁₀) + q * x₁₀ - p * x₀₁)
  have hd := Dynamics.hasDerivAt_quadPatchAction_of_hasDerivAt
    (lagrangianExtBSQ c p q) dL₀ dL₁ dL₂ dL₃ u n m
    (hasDerivAt_lagrangianExtBSQ_x₀₀ c p q (u n m) (u (n + 1) m) (u n (m + 1)) (u (n + 1) (m + 1)))
    (by
      simpa only [Dynamics.quadEval2D_apply, sub_add_cancel] using
        hasDerivAt_lagrangianExtBSQ_x₁₀ c p q (u (n - 1) m) (u n m) (u (n - 1) (m + 1))
          (u n (m + 1)) h10)
    (by
      simpa only [Dynamics.quadEval2D_apply, sub_add_cancel] using
        hasDerivAt_lagrangianExtBSQ_x₀₁ c p q (u n (m - 1)) (u (n + 1) (m - 1)) (u n m)
          (u (n + 1) m) h01)
    (by
      simpa only [Dynamics.quadEval2D_apply, sub_add_cancel] using
        hasDerivAt_lagrangianExtBSQ_x₁₁ c p q (u (n - 1) (m - 1)) (u n (m - 1)) (u (n - 1) m)
          (u n m))
  refine hd.congr_deriv ?_
  simp only [Dynamics.discreteEulerLagrange_apply, Dynamics.quadEval2D_apply,
    discreteELExtBSQ_apply, discreteELTriv_apply, discreteELKdV_apply, discreteELBSQ_apply,
    dispPoly_apply, sub_add_cancel, dL₀, dL₁, dL₂, dL₃]
  ring

/-- The discrete Euler--Lagrange equation for `lagrangianTriv` is equivalent to the linear
discrete wave equation `DiscreteWave2D u n m` whenever `p ≠ q` and the shifted quad denominators
are nonzero. -/
theorem discreteEL_lagrangianTriv_iff_linearWave {p q : ℝ} (hpq : p ≠ q)
    {u : ℤ → ℤ → ℝ} {n m : ℤ}
    (h01 : p - q + u n m - u (n + 1) (m - 1) ≠ 0)
    (h10 : p - q + u (n - 1) (m + 1) - u n m ≠ 0) :
    discreteELTriv p q u n m = 0 ↔ DiscreteWave2D u n m := by
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  rw [discreteELTriv_apply, discreteWave2D_def, sub_eq_zero, div_eq_div_iff h01 h10,
    (mul_right_injective₀ hpq').eq_iff]
  constructor <;> intro h <;> linarith

/-- Equivalence between the discrete Euler--Lagrange equation for `lagrangianKdV` and the
`⟨0, 1, 0⟩` specialization of `FullBoussinesq2D`. -/
theorem discreteEL_lagrangianKdV_iff (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELKdV p q u n m = 0 ↔ FullBoussinesq2D ⟨0, 1, 0⟩ p q u n m := by
  have hid : discreteELKdV p q u n m =
      ((dispPoly (⟨0, 1, 0⟩ : BoussinesqCoeffs ℝ) p - dispPoly ⟨0, 1, 0⟩ q) /
          (p - q + u n m - u (n + 1) (m - 1)) -
        (dispPoly (⟨0, 1, 0⟩ : BoussinesqCoeffs ℝ) p - dispPoly ⟨0, 1, 0⟩ q) /
          (p - q + u (n - 1) (m + 1) - u n m)) -
      (((0 : ℝ) * (p + q) - 1) *
          (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) +
        (0 : ℝ) * (u (n - 1) m * u n (m + 1) - u n (m - 1) * u (n + 1) m +
          p * (u n (m + 1) + u n (m - 1)) - q * (u (n + 1) m + u (n - 1) m) -
          (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) -
          (p - q + u (n - 1) m - u n (m - 1)) * u (n - 1) (m - 1))) := by
    simp only [discreteELKdV_apply, dispPoly_apply]
    ring
  rw [hid, sub_eq_zero, fullBoussinesq2D_def]

/-- Any solution of the lattice potential KdV quad equation on `(n, m - 1)` and `(n - 1, m)`
with nonvanishing quad denominators solves `discreteELKdV p q u n m = 0`. -/
theorem discreteEL_lagrangianKdV_of_lpKdV {p q : ℝ} {u : ℤ → ℤ → ℝ} {n m : ℤ}
    (hkdv01 : LatticePotentialKdV2D p q u n (m - 1))
    (hkdv10 : LatticePotentialKdV2D p q u (n - 1) m)
    (h01 : p - q + u n m - u (n + 1) (m - 1) ≠ 0)
    (h10 : p - q + u (n - 1) (m + 1) - u n m ≠ 0) :
    discreteELKdV p q u n m = 0 := by
  have h01' : (p - q + u n m - u (n + 1) (m - 1)) *
      (p + q + u n (m - 1) - u (n + 1) m) = p ^ 2 - q ^ 2 := by
    simpa [latticePotentialKdV2D_def, sub_add_cancel] using hkdv01
  have h10' : (p - q + u (n - 1) (m + 1) - u n m) *
      (p + q + u (n - 1) m - u n (m + 1)) = p ^ 2 - q ^ 2 := by
    simpa [latticePotentialKdV2D_def, sub_add_cancel] using hkdv10
  have hd01 : (p ^ 2 - q ^ 2) / (p - q + u n m - u (n + 1) (m - 1)) =
      p + q + u n (m - 1) - u (n + 1) m := by
    rw [← h01', mul_div_cancel_left₀ _ h01]
  have hd10 : (p ^ 2 - q ^ 2) / (p - q + u (n - 1) (m + 1) - u n m) =
      p + q + u (n - 1) m - u n (m + 1) := by
    rw [← h10', mul_div_cancel_left₀ _ h10]
  rw [discreteELKdV_apply, hd01, hd10]
  ring

/-- Equivalence between the discrete Euler--Lagrange equation for `lagrangianBSQ` and the
`⟨0, 0, 1⟩` specialization of `FullBoussinesq2D`. -/
theorem discreteEL_lagrangianBSQ_iff (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELBSQ p q u n m = 0 ↔ FullBoussinesq2D ⟨0, 0, 1⟩ p q u n m := by
  have hid : discreteELBSQ p q u n m =
      ((dispPoly (⟨0, 0, 1⟩ : BoussinesqCoeffs ℝ) p - dispPoly ⟨0, 0, 1⟩ q) /
          (p - q + u n m - u (n + 1) (m - 1)) -
        (dispPoly (⟨0, 0, 1⟩ : BoussinesqCoeffs ℝ) p - dispPoly ⟨0, 0, 1⟩ q) /
          (p - q + u (n - 1) (m + 1) - u n m)) -
      (((1 : ℝ) * (p + q) - 0) *
          (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) +
        (1 : ℝ) * (u (n - 1) m * u n (m + 1) - u n (m - 1) * u (n + 1) m +
          p * (u n (m + 1) + u n (m - 1)) - q * (u (n + 1) m + u (n - 1) m) -
          (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) -
          (p - q + u (n - 1) m - u n (m - 1)) * u (n - 1) (m - 1))) := by
    simp only [discreteELBSQ_apply, dispPoly_apply]
    ring
  rw [hid, sub_eq_zero, fullBoussinesq2D_def]

/-- Equivalence between the discrete Euler--Lagrange equation for `lagrangianExtBSQ` and the
9-point scalar extended lBSQ equation `FullBoussinesq2D c p q u n m`. -/
theorem discreteEL_lagrangianExtBSQ_iff_fullBSQ (c : BoussinesqCoeffs ℝ) (p q : ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELExtBSQ c p q u n m = 0 ↔ FullBoussinesq2D c p q u n m := by
  have hid : discreteELExtBSQ c p q u n m =
      ((dispPoly c p - dispPoly c q) / (p - q + u n m - u (n + 1) (m - 1)) -
        (dispPoly c p - dispPoly c q) / (p - q + u (n - 1) (m + 1) - u n m)) -
      ((c.α₃ * (p + q) - c.α₂) *
          (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) +
        c.α₃ * (u (n - 1) m * u n (m + 1) - u n (m - 1) * u (n + 1) m +
          p * (u n (m + 1) + u n (m - 1)) - q * (u (n + 1) m + u (n - 1) m) -
          (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) -
          (p - q + u (n - 1) m - u n (m - 1)) * u (n - 1) (m - 1))) := by
    simp only [discreteELExtBSQ_apply, discreteELTriv_apply, discreteELKdV_apply,
      discreteELBSQ_apply, dispPoly_apply]
    ring
  rw [hid, sub_eq_zero, fullBoussinesq2D_def]

/-- Stationarity of the 4-quad patch action for `lagrangianExtBSQ` at `(n, m)` is equivalent to
the 9-point scalar extended lBSQ equation `FullBoussinesq2D c p q u n m` whenever the shifted
quad denominators are nonzero. -/
theorem hasDerivAt_quadPatchAction_extBSQ_zero_iff_fullBSQ (c : BoussinesqCoeffs ℝ)
    {p q : ℝ} {u : ℤ → ℤ → ℝ} {n m : ℤ}
    (h10 : p - q + u (n - 1) (m + 1) - u n m ≠ 0)
    (h01 : p - q + u n m - u (n + 1) (m - 1) ≠ 0) :
    HasDerivAt
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianExtBSQ c p q)
        (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m)
      0 0 ↔ FullBoussinesq2D c p q u n m := by
  have hd := hasDerivAt_quadPatchAction_extBSQ c h10 h01
  rw [← discreteEL_lagrangianExtBSQ_iff_fullBSQ]
  exact ⟨fun h0 ↦ hd.unique h0, fun h0 ↦ h0 ▸ hd⟩

/-- Stationarity of the 4-quad patch action for `lagrangianTriv` at `(n, m)` is equivalent to the
linear discrete wave equation `DiscreteWave2D u n m` whenever `p ≠ q` and the shifted quad
denominators are nonzero. -/
theorem hasDerivAt_quadPatchAction_triv_zero_iff_linearWave {p q : ℝ} (hpq : p ≠ q)
    {u : ℤ → ℤ → ℝ} {n m : ℤ}
    (h10 : p - q + u (n - 1) (m + 1) - u n m ≠ 0)
    (h01 : p - q + u n m - u (n + 1) (m - 1) ≠ 0) :
    HasDerivAt
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianTriv p q)
        (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m)
      0 0 ↔ DiscreteWave2D u n m := by
  have hd := hasDerivAt_quadPatchAction_extBSQ ⟨1, 0, 0⟩ h10 h01
  have hfn : (fun ε ↦ Dynamics.quadPatchAction (lagrangianTriv p q)
      (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m) =
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianExtBSQ ⟨1, 0, 0⟩ p q)
        (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m) := by
    ext ε
    simp [Dynamics.quadPatchAction_apply, Dynamics.quadEval2D_apply, lagrangianExtBSQ_apply]
  have hel : discreteELExtBSQ ⟨1, 0, 0⟩ p q u n m = discreteELTriv p q u n m := by
    simp [discreteELExtBSQ_apply]
  rw [hfn, ← discreteEL_lagrangianTriv_iff_linearWave hpq h01 h10, ← hel]
  exact ⟨fun h0 ↦ hd.unique h0, fun h0 ↦ hd.congr_deriv h0⟩

/-- Stationarity of the 4-quad patch action for `lagrangianKdV` at `(n, m)` is equivalent to the
`⟨0, 1, 0⟩` specialization of `FullBoussinesq2D` whenever the shifted quad denominators are
nonzero. -/
theorem hasDerivAt_quadPatchAction_kdv_zero_iff {p q : ℝ}
    {u : ℤ → ℤ → ℝ} {n m : ℤ}
    (h10 : p - q + u (n - 1) (m + 1) - u n m ≠ 0)
    (h01 : p - q + u n m - u (n + 1) (m - 1) ≠ 0) :
    HasDerivAt
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianKdV p q)
        (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m)
      0 0 ↔ FullBoussinesq2D ⟨0, 1, 0⟩ p q u n m := by
  have hfn : (fun ε ↦ Dynamics.quadPatchAction (lagrangianKdV p q)
      (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m) =
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianExtBSQ ⟨0, 1, 0⟩ p q)
        (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m) := by
    ext ε
    simp [Dynamics.quadPatchAction_apply, Dynamics.quadEval2D_apply, lagrangianExtBSQ_apply]
  rw [hfn]
  exact hasDerivAt_quadPatchAction_extBSQ_zero_iff_fullBSQ ⟨0, 1, 0⟩ h10 h01

/-- Stationarity of the 4-quad patch action for `lagrangianBSQ` at `(n, m)` is equivalent to the
`⟨0, 0, 1⟩` specialization of `FullBoussinesq2D` whenever the shifted quad denominators are
nonzero. -/
theorem hasDerivAt_quadPatchAction_bsq_zero_iff {p q : ℝ}
    {u : ℤ → ℤ → ℝ} {n m : ℤ}
    (h10 : p - q + u (n - 1) (m + 1) - u n m ≠ 0)
    (h01 : p - q + u n m - u (n + 1) (m - 1) ≠ 0) :
    HasDerivAt
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianBSQ p q)
        (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m)
      0 0 ↔ FullBoussinesq2D ⟨0, 0, 1⟩ p q u n m := by
  have hfn : (fun ε ↦ Dynamics.quadPatchAction (lagrangianBSQ p q)
      (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m) =
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianExtBSQ ⟨0, 0, 1⟩ p q)
        (fun i j ↦ u i j + ε * Dynamics.siteBump2D n m i j) n m) := by
    ext ε
    simp [Dynamics.quadPatchAction_apply, Dynamics.quadEval2D_apply, lagrangianExtBSQ_apply]
  rw [hfn]
  exact hasDerivAt_quadPatchAction_extBSQ_zero_iff_fullBSQ ⟨0, 0, 1⟩ h10 h01

end VariationalCalculus

/-! ### Non-degenerate rational 1-soliton witness for the extended lBSQ system -/

section SolitonWitness

/-- Non-degenerate extended lBSQ parameter choice `(α₁, α₂, α₃) = (-409, 1, 1)` matching
lattice parameters `(p, q) = (7, 5)` and soliton wavenumbers `(k₁, k₂) = (11, 13)`. -/
def solitonCoeffs : BoussinesqCoeffs ℝ := ⟨-409, 1, 1⟩

@[simp] theorem solitonCoeffs_α₁ : solitonCoeffs.α₁ = -409 := by simp [solitonCoeffs]
@[simp] theorem solitonCoeffs_α₂ : solitonCoeffs.α₂ = 1 := by simp [solitonCoeffs]
@[simp] theorem solitonCoeffs_α₃ : solitonCoeffs.α₃ = 1 := by simp [solitonCoeffs]

/-- Plane-wave factor `ρ(n, m) = (2 / 3)^n (3 / 4)^m` for the rational 1-soliton solution. -/
noncomputable def solitonRho (n m : ℤ) : ℝ :=
  ((2 : ℝ) / 3) ^ n * ((3 : ℝ) / 4) ^ m

/-- Primary 1-soliton lattice field `u(n, m) = 2 ρ(n, m) / (1 + ρ(n, m))`. -/
noncomputable def uSol2D (n m : ℤ) : ℝ :=
  2 * solitonRho n m / (1 + solitonRho n m)

/-- First auxiliary 1-soliton lattice field `v(n, m) = -11 u(n, m)`. -/
noncomputable def vSol2D (n m : ℤ) : ℝ :=
  -11 * uSol2D n m

/-- Second auxiliary 1-soliton lattice field `w(n, m) = -13 u(n, m)`. -/
noncomputable def wSol2D (n m : ℤ) : ℝ :=
  -13 * uSol2D n m

theorem solitonRho_pos (n m : ℤ) : 0 < solitonRho n m :=
  mul_pos (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) m)

theorem uSol2D_pos (n m : ℤ) : 0 < uSol2D n m := by
  have hr := solitonRho_pos n m
  exact div_pos (by linarith) (by linarith)

theorem uSol2D_lt_two (n m : ℤ) : uSol2D n m < 2 := by
  have hr := solitonRho_pos n m
  rw [uSol2D, div_lt_iff₀ (by linarith)]
  linarith

/-- Strict positivity of the quad denominator `7 - 5 + uSol2D n (m + 1) - uSol2D (n + 1) m`
for all lattice sites `(n, m) : ℤ × ℤ`. -/
theorem uSol2D_quadDenom_pos (n m : ℤ) :
    0 < (7 : ℝ) - 5 + uSol2D n (m + 1) - uSol2D (n + 1) m := by
  have h1 := uSol2D_pos n (m + 1)
  have h2 := uSol2D_lt_two (n + 1) m
  linarith

/-- The rational 1-soliton triple `(uSol2D, vSol2D, wSol2D)` satisfies the coupled extended
lBSQ system `ExtBoussinesq2D solitonCoeffs 7 5` at every lattice site `(n, m) : ℤ × ℤ`. -/
theorem extBoussinesq2D_soliton (n m : ℤ) :
    ExtBoussinesq2D solitonCoeffs 7 5 uSol2D vSol2D wSol2D n m := by
  set r : ℝ := solitonRho n m
  have hr : 0 < r := solitonRho_pos n m
  have hr10 : solitonRho (n + 1) m = (2 / 3) * r := by
    simp only [solitonRho, r, zpow_add_one₀ (by norm_num : (2 : ℝ) / 3 ≠ 0)]
    ring
  have hr01 : solitonRho n (m + 1) = (3 / 4) * r := by
    simp only [solitonRho, r, zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0)]
    ring
  have hr11 : solitonRho (n + 1) (m + 1) = (1 / 2) * r := by
    simp only [solitonRho, r, zpow_add_one₀ (by norm_num : (2 : ℝ) / 3 ≠ 0),
      zpow_add_one₀ (by norm_num : (3 : ℝ) / 4 ≠ 0)]
    ring
  have hD : (7 : ℝ) - 5 + uSol2D n (m + 1) - uSol2D (n + 1) m ≠ 0 :=
    (uSol2D_quadDenom_pos n m).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hD]
    simp only [uSol2D, vSol2D, wSol2D, solitonCoeffs, dispPoly_apply, hr10, hr01, hr11]
    rw [show solitonRho n m = r from rfl]
    field_simp
    ring
  · simp only [uSol2D, vSol2D, hr10, hr01, hr11]
    field_simp
    ring
  · simp only [uSol2D, wSol2D, hr10, hr01]
    rw [show solitonRho n m = r from rfl]
    field_simp
    ring

/-- The rational 1-soliton field `uSol2D` satisfies the 9-point scalar extended lBSQ equation
`FullBoussinesq2D solitonCoeffs 7 5 uSol2D n m` at every lattice site `(n, m) : ℤ × ℤ`. -/
theorem fullBoussinesq2D_soliton (n m : ℤ) :
    FullBoussinesq2D solitonCoeffs 7 5 uSol2D n m :=
  fullBoussinesq2D_of_extBoussinesq2D
    (extBoussinesq2D_soliton n m)
    (extBoussinesq2D_soliton n (m - 1))
    (extBoussinesq2D_soliton (n - 1) m)
    (extBoussinesq2D_soliton (n - 1) (m - 1))

/-- Stationarity of the 4-quad patch action for `lagrangianExtBSQ solitonCoeffs 7 5` on the
rational 1-soliton field `uSol2D` at every lattice site `(n, m) : ℤ × ℤ`. -/
theorem hasDerivAt_quadPatchAction_extBSQ_soliton (n m : ℤ) :
    HasDerivAt
      (fun ε ↦ Dynamics.quadPatchAction (lagrangianExtBSQ solitonCoeffs 7 5)
        (fun i j ↦ uSol2D i j + ε * Dynamics.siteBump2D n m i j) n m)
      0 0 := by
  have h10 : (7 : ℝ) - 5 + uSol2D (n - 1) (m + 1) - uSol2D n m ≠ 0 := by
    simpa [sub_add_cancel] using (uSol2D_quadDenom_pos (n - 1) m).ne'
  have h01 : (7 : ℝ) - 5 + uSol2D n m - uSol2D (n + 1) (m - 1) ≠ 0 := by
    simpa [sub_add_cancel] using (uSol2D_quadDenom_pos n (m - 1)).ne'
  exact (hasDerivAt_quadPatchAction_extBSQ_zero_iff_fullBSQ solitonCoeffs h10 h01).mpr
    (fullBoussinesq2D_soliton n m)

end SolitonWitness

end Papers.arxiv_2312_12684
