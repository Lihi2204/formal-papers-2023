module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Hong, Baohui Hou, Liying Sun,
   Xiaojing Zhang, "Novel structure-preserving schemes for stochastic
   Klein--Gordon--Schr\"odinger equations with additive noise", arXiv:2305.05117,
   https://arxiv.org/abs/2305.05117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05117.DiscreteEnergyCharge
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Symplectic Runge–Kutta Methods and Discrete Symplecticity for Stochastic KGS

This module formalizes Section 4 (Example 4.1 and Theorem 4.2) of Hong, Hou, Sun, and Zhang,
*Novel structure-preserving schemes for stochastic Klein--Gordon--Schr\"odinger equations with
additive noise* (`arXiv:2305.05117`), built on `PaperLib`'s `ButcherTableau`,
`ButcherTableau.IsSymplecticTableau`, and `Quadrature` Gauss–Legendre infrastructure under
standard Lean axioms.

## Main declarations

- **Example 4.1 (Parametric symplectic Runge–Kutta tableaux)**:
  - `parametricSRK2Tableau`, `isSymplecticTableau_parametricSRK2Tableau`,
    `isNodeConsistent_parametricSRK2Tableau_zero`: the 2-stage parametric symplectic Runge–Kutta
    family with free parameter `α : ℝ`, reducing to the node-consistent 2-stage Gauss–Legendre
    collocation method at `α = 0`.
  - `shiftedLegendreNormalized`, `integral_shiftedLegendreNormalized_mul`: the `L²([0, 1])`-
    orthonormal shifted Legendre polynomials `l_j(τ) = (-1)^j √(2j + 1) P_j(τ)`.
  - `gaussLegendreVandermonde`, `parametricSRKSkewMatrix`, `parametricSRKTableau`,
    `isSymplecticTableau_parametricSRKTableau`, `parametricSRKTableau_two_eq`: the general
    `s`-stage (`s ≥ 1`) W-transformation parametric symplectic Runge–Kutta family
    `A(α) = W X_s(α) W⁻¹` with `s - 1` real parameters, its symplecticity proof via
    `B A(α) + A(α)ᵀ B = b bᵀ`, and exact agreement with `parametricSRK2Tableau` at `s = 2`.
- **Theorem 4.2 (Discrete symplectic conservation law for SRK schemes)**:
  - `IsSRKStep`, `IsSRKVariation`, `IsSRKStep.hasDerivAt_isSRKVariation`: the `s`-stage
    Runge–Kutta temporal discretization of the stochastic KGS system and its linearized
    variational equations with respect to initial data (where additive noise terms have zero
    variation).
  - `srk_discrete_symplectic_conservation`: conservation of the spatially integrated discrete
    symplectic 2-form `∫_a^b (dQ ∧ dP + dV ∧ dU) dx` under homogeneous Dirichlet boundary
    conditions for any symplectic Butcher tableau.
  - `centralDiffMatrix`, `fd_srk_discrete_symplectic_conservation`,
    `centralDiff_srk_discrete_symplectic_conservation`: conservation of the spatially discrete
    symplectic 2-form for FD-SRK schemes with any symmetric spatial matrix `A`, instantiated on
    the 1D central difference matrix.
-/

open scoped Polynomial Matrix

namespace Papers.arxiv_2305_05117

public section

/-! ### Example 4.1: Two-Stage Parametric Symplectic Runge–Kutta Tableau -/

/-- The 2-stage parametric symplectic Runge–Kutta Butcher tableau of Example 4.1
with free parameter `α : ℝ` and 2-point Gauss–Legendre nodes on `[0, 1]`. At `α = 0`, this is the
2-stage Gauss–Legendre collocation tableau. -/
@[expose] noncomputable def parametricSRK2Tableau (α : ℝ) : ButcherTableau 2 where
  matrix := !![1 / 4, 1 / 4 - Real.sqrt 3 / 6 - α; 1 / 4 + Real.sqrt 3 / 6 + α, 1 / 4]
  weights := ![1 / 2, 1 / 2]
  nodes := Quadrature.gaussLegendreUnitNodes 1

/-- Definitional unfolding of `parametricSRK2Tableau`. -/
theorem parametricSRK2Tableau_def (α : ℝ) :
    parametricSRK2Tableau α =
      { matrix := !![1 / 4, 1 / 4 - Real.sqrt 3 / 6 - α; 1 / 4 + Real.sqrt 3 / 6 + α, 1 / 4]
        weights := ![1 / 2, 1 / 2]
        nodes := Quadrature.gaussLegendreUnitNodes 1 } := rfl

@[simp, grind =] theorem parametricSRK2Tableau_matrix_zero_zero (α : ℝ) :
    (parametricSRK2Tableau α).matrix 0 0 = 1 / 4 := rfl
@[simp, grind =] theorem parametricSRK2Tableau_matrix_zero_one (α : ℝ) :
    (parametricSRK2Tableau α).matrix 0 1 = 1 / 4 - Real.sqrt 3 / 6 - α := rfl
@[simp, grind =] theorem parametricSRK2Tableau_matrix_one_zero (α : ℝ) :
    (parametricSRK2Tableau α).matrix 1 0 = 1 / 4 + Real.sqrt 3 / 6 + α := rfl
@[simp, grind =] theorem parametricSRK2Tableau_matrix_one_one (α : ℝ) :
    (parametricSRK2Tableau α).matrix 1 1 = 1 / 4 := rfl
@[simp, grind =] theorem parametricSRK2Tableau_weights (α : ℝ) (i : Fin 2) :
    (parametricSRK2Tableau α).weights i = 1 / 2 := by fin_cases i <;> rfl
@[simp, grind =] theorem parametricSRK2Tableau_nodes (α : ℝ) :
    (parametricSRK2Tableau α).nodes = Quadrature.gaussLegendreUnitNodes 1 := rfl

/-- For every `α : ℝ`, the 2-stage parametric Runge–Kutta tableau `parametricSRK2Tableau α`
satisfies the symplecticity condition `b_i a_{ij} + b_j a_{ji} = b_i b_j`. -/
theorem isSymplecticTableau_parametricSRK2Tableau (α : ℝ) :
    (parametricSRK2Tableau α).IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff_forall]
  intro i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- At `α = 0` (the 2-stage Gauss–Legendre collocation tableau), `parametricSRK2Tableau 0`
satisfies the node consistency condition `c_i = ∑_j a_{ij}`. -/
theorem isNodeConsistent_parametricSRK2Tableau_zero :
    (parametricSRK2Tableau 0).IsNodeConsistent := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, parametricSRK2Tableau_nodes,
      Fin.sum_univ_two, parametricSRK2Tableau_matrix_zero_zero, one_div,
      parametricSRK2Tableau_matrix_zero_one, sub_zero, parametricSRK2Tableau_matrix_one_zero,
      add_zero, parametricSRK2Tableau_matrix_one_one, Quadrature.gaussLegendreUnitNodes_one_zero,
      Quadrature.gaussLegendreUnitNodes_one_one] <;>
    { field_simp [hpos.ne']; ring_nf at *; nlinarith [hsq] }

/-! ### Example 4.1: General `s`-Stage W-Transformation Parametric Symplectic Tableau -/

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt
private theorem exists_mul_eq_iterate_derivative_X_pow_mul_one_sub_X_pow :
    ∀ (k a b : ℕ), k ≤ a → k ≤ b →
      ∃ r : ℝ[X], Polynomial.derivative^[k] (Polynomial.X ^ a * (1 - Polynomial.X) ^ b) =
        Polynomial.X ^ (a - k) * (1 - Polynomial.X) ^ (b - k) * r
  | 0, _, _, _, _ => ⟨1, by simp⟩
  | k + 1, a, b, ha, hb => by
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_X_pow_mul_one_sub_X_pow k a b
      (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb)
    have hak : a - k = (a - (k + 1)) + 1 := by omega
    have hbk : b - k = (b - (k + 1)) + 1 := by omega
    set u : ℕ := a - (k + 1)
    set v : ℕ := b - (k + 1)
    refine ⟨((Polynomial.C ((u + 1 : ℕ) : ℝ) * (1 - Polynomial.X) -
        Polynomial.C ((v + 1 : ℕ) : ℝ) * Polynomial.X) * r +
        Polynomial.X * (1 - Polynomial.X) * r.derivative), ?_⟩
    rw [Function.iterate_succ_apply', hr, hak, hbk]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, mul_one, mul_neg,
      Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring
private theorem eval_iterate_derivative_X_pow_mul_one_sub_X_pow_endpoints {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 0 = 0 ∧
      (Polynomial.derivative^[k]
        (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 1 = 0 := by
  obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_X_pow_mul_one_sub_X_pow k n n hk.le hk.le
  have hpos : n - k ≠ 0 := by omega
  constructor <;> simp [hr, zero_pow hpos]
private theorem integral_poly_derivative_mul_eq_neg {u v : ℝ[X]}
    (hu0 : u.eval 0 = 0) (hu1 : u.eval 1 = 0) :
    ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x =
      -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x ↦ v.eval x) (u' := fun x ↦ v.derivative.eval x)
    (v := fun x ↦ u.eval x) (v' := fun x ↦ u.derivative.eval x)
    (fun x _ ↦ v.hasDerivAt x) (fun x _ ↦ u.hasDerivAt x)
    ((poly_eval_continuous v.derivative).intervalIntegrable _ _)
    ((poly_eval_continuous u.derivative).intervalIntegrable _ _)
  simp only [hu0, hu1, mul_zero, sub_self, zero_sub] at hibp
  calc ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x
      = ∫ x in (0 : ℝ)..1, v.eval x * u.derivative.eval x := by simp_rw [mul_comm]
    _ = -∫ x in (0 : ℝ)..1, v.derivative.eval x * u.eval x := hibp
    _ = -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by simp_rw [mul_comm]
private theorem integral_iterate_derivative_rodrigues_mul (n : ℕ) :
    ∀ k ≤ n, ∀ q : ℝ[X],
      ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            q.eval x =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n - k] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            (Polynomial.derivative^[k] q).eval x
  | 0, _, q => by simp
  | k + 1, hk, q => by
    rw [integral_iterate_derivative_rodrigues_mul n k (Nat.le_of_succ_le hk) q]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    obtain ⟨h0, h1⟩ := eval_iterate_derivative_X_pow_mul_one_sub_X_pow_endpoints
      (n := n) (k := n - (k + 1)) (by omega)
    rw [hsub, Function.iterate_succ_apply', integral_poly_derivative_mul_eq_neg h0 h1,
      ← Function.iterate_succ_apply' Polynomial.derivative k q]
    ring
private theorem iterate_derivative_X_pow_self (n : ℕ) :
    Polynomial.derivative^[n] (Polynomial.X ^ n : ℝ[X]) = Polynomial.C (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      Polynomial.iterate_derivative_C_mul, ih, Nat.factorial_succ, Nat.cast_mul, Polynomial.C_mul]

private theorem integral_X_pow_mul_one_sub_X_pow (a : ℕ) :
    ∀ b : ℕ, ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)
  | 0 => by
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, integral_pow]
    have hfac : ((a + 1).factorial : ℝ) = (a + 1 : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have ha_ne : (a + 1 : ℝ) ≠ 0 := by positivity
    have hfac_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    rw [hfac]; norm_num; field_simp [ha_ne, hfac_ne]
  | b + 1 => by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun x ↦ (1 - x) ^ (b + 1)) (u' := fun x ↦ -((b + 1 : ℝ) * (1 - x) ^ b))
      (v := fun x ↦ x ^ (a + 1) / (a + 1 : ℝ)) (v' := fun x ↦ x ^ a)
      (fun x _ ↦ (((hasDerivAt_id x).const_sub (1 : ℝ)).pow (b + 1)).congr_deriv (by simp))
      (fun x _ ↦ by
        have ha_ne : (a + 1 : ℝ) ≠ 0 := by positivity
        simpa [ha_ne] using ((hasDerivAt_id x).pow (a + 1)).div_const (a + 1 : ℝ))
      ((Continuous.mul continuous_const
        ((continuous_const.sub continuous_id).pow b)).neg.intervalIntegrable _ _)
      ((continuous_id.pow a).intervalIntegrable _ _)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a),
      zero_div, mul_zero, zero_mul, sub_zero] at hibp
    have hcongr : ∫ x in (0 : ℝ)..1, (1 - x) ^ (b + 1) * x ^ a =
        ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) := by simp_rw [mul_comm]
    have hcongr2 :
        -∫ x in (0 : ℝ)..1, -((b + 1 : ℝ) * (1 - x) ^ b) * (x ^ (a + 1) / (a + 1 : ℝ)) =
          ((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      have hfun : ∀ x : ℝ,
          -((b + 1 : ℝ) * (1 - x) ^ b) * (x ^ (a + 1) / (a + 1 : ℝ)) =
            -((b + 1 : ℝ) / (a + 1 : ℝ)) * (x ^ (a + 1) * (1 - x) ^ b) := fun x ↦ by ring
      simp_rw [hfun]; rw [intervalIntegral.integral_const_mul]; ring
    have hstep : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
        ((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      linarith [hibp, hcongr, hcongr2]
    rw [hstep, integral_X_pow_mul_one_sub_X_pow (a + 1) b]
    have ha_ne : (a + 1 : ℝ) ≠ 0 := by positivity
    have hfac_a : ((a + 1).factorial : ℝ) = (a + 1 : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac_b : ((b + 1).factorial : ℝ) = (b + 1 : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx, hfac_a, hfac_b]; field_simp [ha_ne]

private theorem integral_shiftedLegendreReal_sq (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (Quadrature.shiftedLegendreReal n).eval x ^ 2 = 1 / (2 * (n : ℝ) + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : Quadrature.shiftedLegendreReal 0 = 1 := by
      simpa using Quadrature.factorial_mul_shiftedLegendreReal_eq 0
    simp [h0]
  set P := Quadrature.shiftedLegendreReal n
  have hdeg : P.natDegree = n := Quadrature.natDegree_shiftedLegendreReal n
  have hlead : P.leadingCoeff = (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) := by
    rw [Polynomial.leadingCoeff, hdeg]; dsimp only [P]
    rw [Quadrature.shiftedLegendreReal_def, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
    simp [two_mul]
  set r : ℝ[X] := P.eraseLead
  have hr_deg : r.natDegree < n := by
    have hle : r.natDegree ≤ P.natDegree - 1 := P.eraseLead_natDegree_le
    omega
  have hdecomp :
      P = Polynomial.C ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) * Polynomial.X ^ n + r := by
    have h := P.eraseLead_add_C_mul_X_pow
    rw [hdeg, hlead] at h
    exact h.symm.trans (add_comm _ _)
  have hortho : ∫ x in (0 : ℝ)..1, P.eval x * r.eval x = 0 :=
    Quadrature.integral_shiftedLegendreReal_mul_eq_zero hr_deg
  have hsplit : ∫ x in (0 : ℝ)..1, P.eval x ^ 2 =
      ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) * ∫ x in (0 : ℝ)..1, P.eval x * x ^ n := by
    have hfun : ∀ x : ℝ, P.eval x ^ 2 =
        ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) * (P.eval x * x ^ n) + P.eval x * r.eval x := by
      intro x
      calc P.eval x ^ 2 = P.eval x * P.eval x := sq _
        _ = P.eval x * (((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) * x ^ n + r.eval x) := by
            congr 1
            rw [hdecomp]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
        _ = ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) * (P.eval x * x ^ n) + P.eval x * r.eval x := by
            ring
    simp_rw [hfun]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦
        ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) * (P.eval x * x ^ n))
        MeasureTheory.volume 0 1 :=
      (((poly_eval_continuous P).mul (continuous_id.pow n)).const_mul _).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ P.eval x * r.eval x)
        MeasureTheory.volume 0 1 :=
      ((poly_eval_continuous P).mul (poly_eval_continuous r)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2, hortho, add_zero,
      intervalIntegral.integral_const_mul]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrod : ∫ x in (0 : ℝ)..1, P.eval x * x ^ n =
      (-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n := by
    have hmul : (n.factorial : ℝ) * ∫ x in (0 : ℝ)..1, P.eval x * x ^ n =
        (n.factorial : ℝ) * ((-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n) := by
      rw [← intervalIntegral.integral_const_mul]
      have hfun : ∀ x : ℝ, (n.factorial : ℝ) * (P.eval x * x ^ n) =
          (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            (Polynomial.X ^ n : ℝ[X]).eval x := fun x ↦ by
        have hx := congrArg (Polynomial.eval x) (Quadrature.factorial_mul_shiftedLegendreReal_eq n)
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X] at hx ⊢
        rw [← mul_assoc, hx]
      simp_rw [hfun]
      rw [integral_iterate_derivative_rodrigues_mul n n le_rfl (Polynomial.X ^ n : ℝ[X]),
        Nat.sub_self, Function.iterate_zero_apply, iterate_derivative_X_pow_self]
      have hfun2 : ∀ x : ℝ,
          (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n).eval x *
            (Polynomial.C (n.factorial : ℝ)).eval x =
          (n.factorial : ℝ) * (x ^ n * (1 - x) ^ n) := fun x ↦ by simp [mul_comm, mul_left_comm]
      simp_rw [hfun2, intervalIntegral.integral_const_mul]; ring
    exact (mul_eq_mul_left_iff.mp hmul).resolve_right hfac_ne
  rw [hsplit, hrod, integral_X_pow_mul_one_sub_X_pow n n]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hchoose : (((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ)) =
      ((2 * n).factorial : ℝ) := by
    have hnat : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rwa [show 2 * n - n = n by omega] at h
    exact_mod_cast hnat
  have hfac2n : ((n + n + 1).factorial : ℝ) =
      (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    have hidx : n + n + 1 = (2 * n) + 1 := by omega
    rw [hidx, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
  have h2n_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hfac2n_ne : ((2 * n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  rw [hfac2n]
  calc ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) *
        ((-1 : ℝ) ^ n * ((n.factorial : ℝ) * (n.factorial : ℝ) /
          ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ))))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ)) /
          ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ)) := by ring
    _ = 1 / (2 * (n : ℝ) + 1) := by rw [hsign, hchoose, one_mul]; field_simp [h2n_ne, hfac2n_ne]

/-- The `j`-th `L²([0, 1])`-orthonormal shifted Legendre polynomial
`l_j(τ) = (-1)^j √(2j + 1) P_j(τ)`, normalized so that `l_j(1) = √(2j + 1) > 0` and
`∫_0^1 l_i(τ) l_j(τ) dτ = δ_{ij}`. -/
@[expose] noncomputable def shiftedLegendreNormalized (j : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1)) * Quadrature.shiftedLegendreReal j

/-- Definitional unfolding of `shiftedLegendreNormalized`. -/
theorem shiftedLegendreNormalized_def (j : ℕ) :
    shiftedLegendreNormalized j =
      Polynomial.C ((-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1)) *
        Quadrature.shiftedLegendreReal j := rfl
/-- Degree of the `j`-th orthonormal shifted Legendre polynomial `shiftedLegendreNormalized j`. -/
@[simp, grind =] theorem natDegree_shiftedLegendreNormalized (j : ℕ) :
    (shiftedLegendreNormalized j).natDegree = j := by
  have hc : (-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero j (by norm_num)) (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [shiftedLegendreNormalized_def, Polynomial.natDegree_C_mul hc,
    Quadrature.natDegree_shiftedLegendreReal]
/-- At `j = 0`, the orthonormal shifted Legendre polynomial is the constant polynomial `1`. -/
@[simp, grind =] theorem shiftedLegendreNormalized_zero : shiftedLegendreNormalized 0 = 1 := by
  have h0 : Quadrature.shiftedLegendreReal 0 = 1 := by
    have h := Quadrature.factorial_mul_shiftedLegendreReal_eq 0
    simpa using h
  simp [shiftedLegendreNormalized_def, h0]

/-- **Orthonormality on `[0, 1]`**: `∫_0^1 l_i(τ) l_j(τ) dτ = δ_{ij}`. -/
theorem integral_shiftedLegendreNormalized_mul (i j : ℕ) :
    ∫ x in (0 : ℝ)..1,
        (shiftedLegendreNormalized i).eval x * (shiftedLegendreNormalized j).eval x =
      if i = j then 1 else 0 := by
  have hfun : ∀ x : ℝ,
      (shiftedLegendreNormalized i).eval x * (shiftedLegendreNormalized j).eval x =
        ((-1 : ℝ) ^ i * Real.sqrt (2 * (i : ℝ) + 1)) *
          ((-1 : ℝ) ^ j * Real.sqrt (2 * (j : ℝ) + 1)) *
          ((Quadrature.shiftedLegendreReal i).eval x *
            (Quadrature.shiftedLegendreReal j).eval x) := fun x ↦ by
    simp only [shiftedLegendreNormalized_def, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  simp_rw [hfun, intervalIntegral.integral_const_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceIte]
    have hortho :
        ∫ x in (0 : ℝ)..1,
          (Quadrature.shiftedLegendreReal i).eval x *
            (Quadrature.shiftedLegendreReal j).eval x = 0 := by
      simp_rw [mul_comm ((Quadrature.shiftedLegendreReal i).eval _)]
      exact Quadrature.integral_shiftedLegendreReal_mul_eq_zero
        (by simpa [Quadrature.natDegree_shiftedLegendreReal] using hij)
    rw [hortho, mul_zero]
  · simp only [↓reduceIte]
    have hsq_int : ∫ x in (0 : ℝ)..1,
        (Quadrature.shiftedLegendreReal i).eval x * (Quadrature.shiftedLegendreReal i).eval x =
          1 / (2 * (i : ℝ) + 1) := by
      simp_rw [← sq]
      exact integral_shiftedLegendreReal_sq i
    rw [hsq_int]
    have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsqrt : Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1) = 2 * (i : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hpos : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    calc ((-1 : ℝ) ^ i * Real.sqrt (2 * (i : ℝ) + 1)) *
          ((-1 : ℝ) ^ i * Real.sqrt (2 * (i : ℝ) + 1)) * (1 / (2 * (i : ℝ) + 1))
        = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) *
            (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1)) *
            (1 / (2 * (i : ℝ) + 1)) := by ring
      _ = 1 := by
          rw [hsign, hsqrt, one_mul]
          field_simp [hpos]
  · simp only [hji.ne', ↓reduceIte]
    have hortho := Quadrature.integral_shiftedLegendreReal_mul_eq_zero
      (n := i) (q := Quadrature.shiftedLegendreReal j)
      (by simpa [Quadrature.natDegree_shiftedLegendreReal] using hji)
    rw [hortho, mul_zero]

/-- The `s × s` Vandermonde–Legendre matrix `W_{ij} = l_j(c_i)` (`s ≥ 1`) evaluated at the
`s`-point Gauss–Legendre nodes `c_i` on `[0, 1]`. -/
@[expose] noncomputable def gaussLegendreVandermonde (s : ℕ) [NeZero s] :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j : Fin s ↦
    (shiftedLegendreNormalized j.val).eval
      (Quadrature.gaussLegendreUnitNodes (s - 1)
        (i.cast (Nat.sub_add_cancel (NeZero.pos s)).symm))

/-- Definitional unfolding of `gaussLegendreVandermonde`. -/
theorem gaussLegendreVandermonde_def (s : ℕ) [NeZero s] :
    gaussLegendreVandermonde s =
      Matrix.of fun i j : Fin s ↦
        (shiftedLegendreNormalized j.val).eval
          (Quadrature.gaussLegendreUnitNodes (s - 1)
            (i.cast (Nat.sub_add_cancel (NeZero.pos s)).symm)) := rfl
/-- Entry formula for `gaussLegendreVandermonde`. -/
@[simp, grind =] theorem gaussLegendreVandermonde_apply (s : ℕ) [NeZero s] (i j : Fin s) :
    gaussLegendreVandermonde s i j =
      (shiftedLegendreNormalized j.val).eval
        (Quadrature.gaussLegendreUnitNodes (s - 1)
          (i.cast (Nat.sub_add_cancel (NeZero.pos s)).symm)) := rfl
/-- The first column of `gaussLegendreVandermonde s` consists identically of ones (`W e₀ = 1`). -/
theorem gaussLegendreVandermonde_zero_col (s : ℕ) [NeZero s] (i : Fin s) :
    gaussLegendreVandermonde s i 0 = 1 := by simp [gaussLegendreVandermonde_apply]

/-- The `s`-point Gauss–Legendre quadrature weights indexed by `Fin s` (`s ≥ 1`). -/
@[expose] noncomputable def gaussLegendreWeightsFin (s : ℕ) [NeZero s] : Fin s → ℝ :=
  fun i : Fin s ↦
    (Quadrature.gaussLegendreUnitRule (s - 1)).weights
      (i.cast (Nat.sub_add_cancel (NeZero.pos s)).symm)

/-- **Discrete orthogonality of the Vandermonde–Legendre matrix**: `Wᵀ B W = I_s`, where
`B = diag(b₁, …, b_s)` is the diagonal matrix of `s`-point Gauss–Legendre weights. -/
theorem transpose_gaussLegendreVandermonde_mul_diagonal_mul_self (s : ℕ) [NeZero s] :
    (gaussLegendreVandermonde s)ᵀ * Matrix.diagonal (gaussLegendreWeightsFin s) *
      gaussLegendreVandermonde s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  have hs : s - 1 + 1 = s := Nat.sub_add_cancel (NeZero.pos s)
  let e : Fin (s - 1 + 1) ≃ Fin s := finCongr hs
  have hsum :
      ∑ k : Fin s,
        gaussLegendreVandermonde s k i *
          (gaussLegendreWeightsFin s k * gaussLegendreVandermonde s k j) =
      (Quadrature.gaussLegendreUnitRule (s - 1)).eval fun x : ℝ ↦
        (shiftedLegendreNormalized i.val * shiftedLegendreNormalized j.val).eval x := by
    rw [Quadrature.UnitRule.eval_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [e, finCongr_apply, gaussLegendreVandermonde_apply, gaussLegendreWeightsFin,
      Quadrature.gaussLegendreUnitRule_nodes, Fin.cast_cast, Fin.cast_eq_self, smul_eq_mul,
      Polynomial.eval_mul]
    ring
  simp_rw [mul_assoc]; rw [hsum]
  have hdeg : (shiftedLegendreNormalized i.val * shiftedLegendreNormalized j.val).natDegree ≤
      2 * (s - 1) + 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [natDegree_shiftedLegendreNormalized, natDegree_shiftedLegendreNormalized]; omega
  rw [Quadrature.isExactOfDegree_gaussLegendreUnitRule (s - 1) _ hdeg]
  simp only [Polynomial.eval_mul]
  rw [integral_shiftedLegendreNormalized_mul i.val j.val]
  simp only [Fin.val_eq_val]

/-- The Vandermonde–Legendre matrix `gaussLegendreVandermonde s` is invertible (`IsUnit det`), with
explicit inverse `(gaussLegendreVandermonde s)⁻¹ = (gaussLegendreVandermonde s)ᵀ * B`. -/
theorem gaussLegendreVandermonde_inv_eq (s : ℕ) [NeZero s] :
    (gaussLegendreVandermonde s)⁻¹ =
      (gaussLegendreVandermonde s)ᵀ * Matrix.diagonal (gaussLegendreWeightsFin s) :=
  Matrix.inv_eq_left_inv (transpose_gaussLegendreVandermonde_mul_diagonal_mul_self s)

/-- The `s × s` skew-perturbed tridiagonal matrix `X_s(α)` of Example 4.1, with
`(0, 0)` entry `1/2`, subdiagonal entries `ξ_k + α_k`, and superdiagonal entries `-(ξ_k + α_k)`,
where `ξ_k = 1 / (2 √((2k + 3)(2k + 1)))`. -/
@[expose] noncomputable def parametricSRKSkewMatrix (s : ℕ) (α : Fin (s - 1) → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j : Fin s ↦
    if i.val = 0 ∧ j.val = 0 then (1 : ℝ) / 2
    else if h : i.val = j.val + 1 then
      (let k : Fin (s - 1) := ⟨j.val, by omega⟩;
       1 / (2 * Real.sqrt ((2 * (k.val : ℝ) + 3) * (2 * (k.val : ℝ) + 1))) + α k)
    else if h : j.val = i.val + 1 then
      (let k : Fin (s - 1) := ⟨i.val, by omega⟩;
       -(1 / (2 * Real.sqrt ((2 * (k.val : ℝ) + 3) * (2 * (k.val : ℝ) + 1))) + α k))
    else 0

/-- Definitional unfolding of `parametricSRKSkewMatrix`. -/
theorem parametricSRKSkewMatrix_def (s : ℕ) (α : Fin (s - 1) → ℝ) :
    parametricSRKSkewMatrix s α =
      Matrix.of fun i j : Fin s ↦
        if i.val = 0 ∧ j.val = 0 then (1 : ℝ) / 2
        else if h : i.val = j.val + 1 then
          (let k : Fin (s - 1) := ⟨j.val, by omega⟩;
           1 / (2 * Real.sqrt ((2 * (k.val : ℝ) + 3) * (2 * (k.val : ℝ) + 1))) + α k)
        else if h : j.val = i.val + 1 then
          (let k : Fin (s - 1) := ⟨i.val, by omega⟩;
           -(1 / (2 * Real.sqrt ((2 * (k.val : ℝ) + 3) * (2 * (k.val : ℝ) + 1))) + α k))
        else 0 := rfl

/-- Symmetric part identity `X_s(α) + X_s(α)ᵀ = e₀ e₀ᵀ` for the W-transformation generator
matrix `parametricSRKSkewMatrix`. -/
theorem parametricSRKSkewMatrix_add_transpose (s : ℕ) [NeZero s] (α : Fin (s - 1) → ℝ) :
    parametricSRKSkewMatrix s α + (parametricSRKSkewMatrix s α)ᵀ =
      Matrix.vecMulVec (Pi.single (0 : Fin s) (1 : ℝ)) (Pi.single (0 : Fin s) (1 : ℝ)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, parametricSRKSkewMatrix_def,
    Matrix.of_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  split_ifs <;>
    simp only [Fin.ext_iff, Fin.val_zero, mul_one, mul_zero, add_zero, zero_add] at * <;>
    (try omega) <;>
    norm_num

/-- The general `s`-stage (`s ≥ 1`) W-transformation parametric symplectic Runge–Kutta tableau
of Example 4.1 with `s - 1` real parameters `α : Fin (s - 1) → ℝ`,
coefficient matrix `A(α) = W X_s(α) W⁻¹`, and `s`-point Gauss–Legendre nodes and weights. -/
@[expose] noncomputable def parametricSRKTableau (s : ℕ) [NeZero s] (α : Fin (s - 1) → ℝ) :
    ButcherTableau s where
  matrix :=
    gaussLegendreVandermonde s * parametricSRKSkewMatrix s α * (gaussLegendreVandermonde s)⁻¹
  weights := gaussLegendreWeightsFin s
  nodes := fun i : Fin s ↦
    Quadrature.gaussLegendreUnitNodes (s - 1) (i.cast (Nat.sub_add_cancel (NeZero.pos s)).symm)

/-- Definitional unfolding of `parametricSRKTableau`. -/
theorem parametricSRKTableau_def (s : ℕ) [NeZero s] (α : Fin (s - 1) → ℝ) :
    parametricSRKTableau s α =
      { matrix :=
          gaussLegendreVandermonde s * parametricSRKSkewMatrix s α * (gaussLegendreVandermonde s)⁻¹
        weights := gaussLegendreWeightsFin s
        nodes := fun i : Fin s ↦
          Quadrature.gaussLegendreUnitNodes (s - 1)
            (i.cast (Nat.sub_add_cancel (NeZero.pos s)).symm) } := rfl

/-- Matrix-form symplecticity identity `B A(α) + A(α)ᵀ B = b bᵀ` for `parametricSRKTableau`. -/
theorem diagonal_weights_mul_parametricSRKTableau_matrix_add_transpose (s : ℕ) [NeZero s]
    (α : Fin (s - 1) → ℝ) :
    Matrix.diagonal (parametricSRKTableau s α).weights * (parametricSRKTableau s α).matrix +
      ((parametricSRKTableau s α).matrix)ᵀ * Matrix.diagonal (parametricSRKTableau s α).weights =
      Matrix.vecMulVec (parametricSRKTableau s α).weights (parametricSRKTableau s α).weights := by
  set W := gaussLegendreVandermonde s
  set B := Matrix.diagonal (gaussLegendreWeightsFin s)
  set X := parametricSRKSkewMatrix s α
  have hB_symm : Bᵀ = B := Matrix.diagonal_transpose _
  have hA : (parametricSRKTableau s α).matrix = W * X * Wᵀ * B := by
    simp only [parametricSRKTableau_def, W, X, B, gaussLegendreVandermonde_inv_eq, Matrix.mul_assoc]
  have hBA : B * (parametricSRKTableau s α).matrix = B * W * X * Wᵀ * B := by
    rw [hA]; simp only [Matrix.mul_assoc]
  have hATB : ((parametricSRKTableau s α).matrix)ᵀ * B = B * W * Xᵀ * Wᵀ * B := by
    rw [hA]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB_symm, Matrix.mul_assoc]
  have hBWe0 : Matrix.mulVec (B * W) (Pi.single (0 : Fin s) (1 : ℝ)) =
      gaussLegendreWeightsFin s := by
    ext i; simp [B, W, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      Pi.single_apply]
  have hWTB : ∀ l j : Fin s, (Wᵀ * B) l j = (B * W) j l := by
    intro l j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hBm : B m j = B j m := by
      dsimp only [B]; simp only [Matrix.diagonal_apply]
      by_cases hmj : m = j
      · subst hmj; rfl
      · simp [hmj, Ne.symm hmj]
    rw [hBm, mul_comm]
  set M := B * W
  calc B * (parametricSRKTableau s α).matrix + ((parametricSRKTableau s α).matrix)ᵀ * B
      = B * W * (X + Xᵀ) * Wᵀ * B := by
          rw [hBA, hATB]; simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = M * (Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) * (Wᵀ * B)) := by
          rw [parametricSRKSkewMatrix_add_transpose]; simp only [M, Matrix.mul_assoc]
    _ = Matrix.vecMulVec
          (Matrix.mulVec M (Pi.single 0 1)) (Matrix.mulVec M (Pi.single 0 1)) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, hWTB]
          rw [Finset.sum_mul]; simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = Matrix.vecMulVec (parametricSRKTableau s α).weights (parametricSRKTableau s α).weights := by
          simp only [M]; rw [hBWe0]; rfl

/-- **Symplecticity of the general `s`-stage W-transformation parametric RK method** (Example 4.1):
for every `s ≥ 1` and every parameter vector `α : Fin (s - 1) → ℝ`, `parametricSRKTableau s α`
satisfies the symplecticity condition `b_i a_{ij} + b_j a_{ji} = b_i b_j`. -/
theorem isSymplecticTableau_parametricSRKTableau (s : ℕ) [NeZero s] (α : Fin (s - 1) → ℝ) :
    (parametricSRKTableau s α).IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff_forall]
  intro i j
  have h := congrFun
    (congrFun (diagonal_weights_mul_parametricSRKTableau_matrix_add_transpose s α) i) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.vecMulVec_apply] at h
  linarith

/-- At `s = 2`, the general W-transformation tableau `parametricSRKTableau 2 α` coincides
identically with the explicit 2-stage tableau `parametricSRK2Tableau (α 0)`. -/
theorem parametricSRKTableau_two_eq (α : Fin 1 → ℝ) :
    parametricSRKTableau 2 α = parametricSRK2Tableau (α 0) := by
  ext i j
  · have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnode0 : Quadrature.gaussLegendreUnitNodes (2 - 1)
        ((0 : Fin 2).cast (Nat.sub_add_cancel (NeZero.pos 2)).symm) = (3 - Real.sqrt 3) / 6 := by
      change Quadrature.gaussLegendreUnitNodes 1 0 = _
      rw [Quadrature.gaussLegendreUnitNodes_one_zero]; field_simp [hpos.ne']; nlinarith [hsq]
    have hnode1 : Quadrature.gaussLegendreUnitNodes (2 - 1)
        ((1 : Fin 2).cast (Nat.sub_add_cancel (NeZero.pos 2)).symm) = (3 + Real.sqrt 3) / 6 := by
      change Quadrature.gaussLegendreUnitNodes 1 1 = _
      rw [Quadrature.gaussLegendreUnitNodes_one_one]; field_simp [hpos.ne']; nlinarith [hsq]
    have hW00 : gaussLegendreVandermonde 2 0 0 = 1 := gaussLegendreVandermonde_zero_col 2 0
    have hW10 : gaussLegendreVandermonde 2 1 0 = 1 := gaussLegendreVandermonde_zero_col 2 1
    have hW01 : gaussLegendreVandermonde 2 0 1 = -1 := by
      simp only [gaussLegendreVandermonde_apply, hnode0, shiftedLegendreNormalized_def,
        Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre,
        Fin.val_one, Nat.cast_one, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]
      norm_num; field_simp [hpos.ne']; nlinarith [hsq]
    have hW11 : gaussLegendreVandermonde 2 1 1 = 1 := by
      simp only [gaussLegendreVandermonde_apply, hnode1, shiftedLegendreNormalized_def,
        Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre,
        Fin.val_one, Nat.cast_one, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]
      norm_num; field_simp [hpos.ne']; nlinarith [hsq]
    have hb0 : gaussLegendreWeightsFin 2 0 = 1 / 2 :=
      Quadrature.gaussLegendreUnitRule_one_weights_zero
    have hb1 : gaussLegendreWeightsFin 2 1 = 1 / 2 :=
      Quadrature.gaussLegendreUnitRule_one_weights_one
    have hX00 : parametricSRKSkewMatrix 2 α 0 0 = 1 / 2 := by simp [parametricSRKSkewMatrix_def]
    have hX01 : parametricSRKSkewMatrix 2 α 0 1 = -(Real.sqrt 3 / 6 + α 0) := by
      simp only [parametricSRKSkewMatrix_def, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        ↓reduceDIte]
      norm_num; field_simp [hpos.ne']; nlinarith [hsq]
    have hX10 : parametricSRKSkewMatrix 2 α 1 0 = Real.sqrt 3 / 6 + α 0 := by
      simp only [parametricSRKSkewMatrix_def, Matrix.of_apply, Fin.val_one, Fin.val_zero,
        ↓reduceDIte]
      norm_num; field_simp [hpos.ne']; nlinarith [hsq]
    have hX11 : parametricSRKSkewMatrix 2 α 1 1 = 0 := by simp [parametricSRKSkewMatrix_def]
    have hmat : (parametricSRKTableau 2 α).matrix =
        gaussLegendreVandermonde 2 * parametricSRKSkewMatrix 2 α *
          (gaussLegendreVandermonde 2)ᵀ * Matrix.diagonal (gaussLegendreWeightsFin 2) := by
      simp only [parametricSRKTableau_def, gaussLegendreVandermonde_inv_eq, Matrix.mul_assoc]
    rw [hmat]; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, hW00, hW01, hW10, hW11, hb0, hb1,
        hX00, hX01, hX10, hX11, parametricSRK2Tableau_matrix_zero_zero,
        parametricSRK2Tableau_matrix_zero_one, parametricSRK2Tableau_matrix_one_zero,
        parametricSRK2Tableau_matrix_one_one, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] <;> ring
  · fin_cases i
    · exact Quadrature.gaussLegendreUnitRule_one_weights_zero
    · exact Quadrature.gaussLegendreUnitRule_one_weights_one
  · fin_cases i <;> rfl

/-! ### Theorem 4.2: Discrete Symplectic Conservation Law for SRK Schemes -/

/-- One step of the symplectic Runge–Kutta temporal discretization \eqref{SRK} of the stochastic
Klein–Gordon–Schrödinger system with spatial operator `L` (`∂_{xx}` in the spatially continuous
setting or a symmetric finite-difference matrix `A` in the semi-discrete setting), step size `Δt`,
coupling constants `C₁, C₂`, spatial noise profiles `η₁, η₂`, and Wiener increments
`ΔB₀, ΔB₁, ΔB₂`. -/
structure IsSRKStep {s : ℕ} {E : Type*} [CommRing E] [Algebra ℝ E]
    (T : ButcherTableau s) (L : E → E) (Δt C₁ C₂ : ℝ) (η₁ η₂ : E) (ΔB₀ ΔB₁ ΔB₂ : ℝ)
    (Q₀ P₀ U₀ V₀ Q₁ P₁ U₁ V₁ : E) (Qstage Pstage Ustage Vstage : Fin s → E) : Prop where
  q_stage : ∀ m : Fin s, Qstage m = Q₀ + ∑ l : Fin s, T.matrix m l •
    (Δt • ((1 / 2 : ℝ) • L (Pstage l) + Ustage l * Pstage l) - (C₁ * ΔB₀) • η₁)
  q_step : Q₁ = Q₀ + ∑ m : Fin s, T.weights m •
    (Δt • ((1 / 2 : ℝ) • L (Pstage m) + Ustage m * Pstage m) - (C₁ * ΔB₀) • η₁)
  p_stage : ∀ m : Fin s, Pstage m = P₀ - ∑ l : Fin s, T.matrix m l •
    (Δt • ((1 / 2 : ℝ) • L (Qstage l) + Ustage l * Qstage l) - (C₁ * ΔB₁) • η₁)
  p_step : P₁ = P₀ - ∑ m : Fin s, T.weights m •
    (Δt • ((1 / 2 : ℝ) • L (Qstage m) + Ustage m * Qstage m) - (C₁ * ΔB₁) • η₁)
  v_stage : ∀ m : Fin s, Vstage m = V₀ + (1 / 2 : ℝ) • ∑ l : Fin s, T.matrix m l •
    (Δt • (L (Ustage l) - Ustage l + Pstage l ^ 2 + Qstage l ^ 2) + (C₂ * ΔB₂) • η₂)
  v_step : V₁ = V₀ + (1 / 2 : ℝ) • ∑ m : Fin s, T.weights m •
    (Δt • (L (Ustage m) - Ustage m + Pstage m ^ 2 + Qstage m ^ 2) + (C₂ * ΔB₂) • η₂)
  u_stage : ∀ m : Fin s, Ustage m = U₀ + ((2 : ℝ) * Δt) • ∑ l : Fin s, T.matrix m l • Vstage l
  u_step : U₁ = U₀ + ((2 : ℝ) * Δt) • ∑ m : Fin s, T.weights m • Vstage m

/-- Linearized variational equations with respect to initial data for one step of the symplectic
Runge–Kutta scheme \eqref{SRK} along stage values `(Qstage, Pstage, Ustage)`. Because the
noise terms in \eqref{SRK} are additive, their variations with respect to initial data vanish. -/
structure IsSRKVariation {s : ℕ} {E : Type*} [CommRing E] [Algebra ℝ E]
    (T : ButcherTableau s) (L : E → E) (Δt : ℝ)
    (Qstage Pstage Ustage : Fin s → E)
    (dQ₀ dP₀ dU₀ dV₀ dQ₁ dP₁ dU₁ dV₁ : E)
    (dQstage dPstage dUstage dVstage : Fin s → E) : Prop where
  dq_stage : ∀ m : Fin s, dQstage m = dQ₀ + Δt • ∑ l : Fin s, T.matrix m l •
    ((1 / 2 : ℝ) • L (dPstage l) + Pstage l * dUstage l + Ustage l * dPstage l)
  dq_step : dQ₁ = dQ₀ + Δt • ∑ m : Fin s, T.weights m •
    ((1 / 2 : ℝ) • L (dPstage m) + Pstage m * dUstage m + Ustage m * dPstage m)
  dp_stage : ∀ m : Fin s, dPstage m = dP₀ - Δt • ∑ l : Fin s, T.matrix m l •
    ((1 / 2 : ℝ) • L (dQstage l) + Qstage l * dUstage l + Ustage l * dQstage l)
  dp_step : dP₁ = dP₀ - Δt • ∑ m : Fin s, T.weights m •
    ((1 / 2 : ℝ) • L (dQstage m) + Qstage m * dUstage m + Ustage m * dQstage m)
  dv_stage : ∀ m : Fin s, dVstage m = dV₀ + ((1 / 2 : ℝ) * Δt) • ∑ l : Fin s, T.matrix m l •
    (L (dUstage l) - dUstage l + (2 : ℝ) • (Pstage l * dPstage l) +
      (2 : ℝ) • (Qstage l * dQstage l))
  dv_step : dV₁ = dV₀ + ((1 / 2 : ℝ) * Δt) • ∑ m : Fin s, T.weights m •
    (L (dUstage m) - dUstage m + (2 : ℝ) • (Pstage m * dPstage m) +
      (2 : ℝ) • (Qstage m * dQstage m))
  du_stage : ∀ m : Fin s, dUstage m = dU₀ + ((2 : ℝ) * Δt) • ∑ l : Fin s, T.matrix m l • dVstage l
  du_step : dU₁ = dU₀ + ((2 : ℝ) * Δt) • ∑ m : Fin s, T.weights m • dVstage m

/-- Differentiating any differentiable family of `IsSRKStep` trajectories with respect to initial
data (with fixed additive noise increments) yields a solution of `IsSRKVariation`. -/
theorem IsSRKStep.hasDerivAt_isSRKVariation {s m : ℕ}
    (T : ButcherTableau s) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Δt C₁ C₂ : ℝ) (η₁ η₂ : Fin m → ℝ) (ΔB₀ ΔB₁ ΔB₂ : ℝ)
    {Q₀ P₀ U₀ V₀ Q₁ P₁ U₁ V₁ : ℝ → Fin m → ℝ}
    {Qstage Pstage Ustage Vstage : ℝ → Fin s → Fin m → ℝ}
    {dQ₀ dP₀ dU₀ dV₀ dQ₁ dP₁ dU₁ dV₁ : Fin m → ℝ}
    {dQstage dPstage dUstage dVstage : Fin s → Fin m → ℝ}
    (hstep : ∀ r : ℝ, IsSRKStep T L Δt C₁ C₂ η₁ η₂ ΔB₀ ΔB₁ ΔB₂
      (Q₀ r) (P₀ r) (U₀ r) (V₀ r) (Q₁ r) (P₁ r) (U₁ r) (V₁ r)
      (Qstage r) (Pstage r) (Ustage r) (Vstage r))
    (hQ₀ : HasDerivAt Q₀ dQ₀ 0) (hP₀ : HasDerivAt P₀ dP₀ 0)
    (hU₀ : HasDerivAt U₀ dU₀ 0) (hV₀ : HasDerivAt V₀ dV₀ 0)
    (hQ₁ : HasDerivAt Q₁ dQ₁ 0) (hP₁ : HasDerivAt P₁ dP₁ 0)
    (hU₁ : HasDerivAt U₁ dU₁ 0) (hV₁ : HasDerivAt V₁ dV₁ 0)
    (hQs : ∀ l : Fin s, HasDerivAt (fun r ↦ Qstage r l) (dQstage l) 0)
    (hPs : ∀ l : Fin s, HasDerivAt (fun r ↦ Pstage r l) (dPstage l) 0)
    (hUs : ∀ l : Fin s, HasDerivAt (fun r ↦ Ustage r l) (dUstage l) 0)
    (hVs : ∀ l : Fin s, HasDerivAt (fun r ↦ Vstage r l) (dVstage l) 0) :
    IsSRKVariation T L Δt (Qstage 0) (Pstage 0) (Ustage 0)
      dQ₀ dP₀ dU₀ dV₀ dQ₁ dP₁ dU₁ dV₁ dQstage dPstage dUstage dVstage := by
  have projD : ∀ {f : ℝ → Fin m → ℝ} {df : Fin m → ℝ},
      HasDerivAt f df 0 → ∀ i : Fin m, HasDerivAt (fun r ↦ f r i) (df i) 0 :=
    fun hf i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivAt 0 hf
  have hQ₀i := projD hQ₀; have hP₀i := projD hP₀; have hU₀i := projD hU₀; have hV₀i := projD hV₀
  have hQ₁i := projD hQ₁; have hP₁i := projD hP₁; have hU₁i := projD hU₁; have hV₁i := projD hV₁
  have hQsi : ∀ l i, HasDerivAt (fun r ↦ Qstage r l i) (dQstage l i) 0 := fun l ↦ projD (hQs l)
  have hPsi : ∀ l i, HasDerivAt (fun r ↦ Pstage r l i) (dPstage l i) 0 := fun l ↦ projD (hPs l)
  have hUsi : ∀ l i, HasDerivAt (fun r ↦ Ustage r l i) (dUstage l i) 0 := fun l ↦ projD (hUs l)
  have hVsi : ∀ l i, HasDerivAt (fun r ↦ Vstage r l i) (dVstage l i) 0 := fun l ↦ projD (hVs l)
  have hLPi : ∀ l i, HasDerivAt (fun r ↦ L (Pstage r l) i) (L (dPstage l) i) 0 := fun l ↦
    projD (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hPs l))
  have hLQi : ∀ l i, HasDerivAt (fun r ↦ L (Qstage r l) i) (L (dQstage l) i) 0 := fun l ↦
    projD (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hQs l))
  have hLUi : ∀ l i, HasDerivAt (fun r ↦ L (Ustage r l) i) (L (dUstage l) i) 0 := fun l ↦
    projD (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hUs l))
  have hsumD : ∀ (w : Fin s → ℝ) {F : Fin s → ℝ → ℝ} {dF : Fin s → ℝ} (c : ℝ),
      (∀ l : Fin s, HasDerivAt (F l) (dF l) 0) →
      HasDerivAt (fun r ↦ ∑ l : Fin s, w l * (F l r - c)) (∑ l : Fin s, w l * dF l) 0 := by
    intro w F dF c hF
    convert HasDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦
      ((hF l).sub_const c).const_mul (w l) using 1
    ext r; simp [Finset.sum_apply]
  have hadd : ∀ {y₀ y₁ : ℝ → ℝ} {dy₀ dy₁ : ℝ}
      (w : Fin s → ℝ) {F : Fin s → ℝ → ℝ} {dF : Fin s → ℝ} (c : ℝ),
      (∀ r : ℝ, y₁ r = y₀ r + ∑ l : Fin s, w l * (F l r - c)) →
      HasDerivAt y₀ dy₀ 0 → HasDerivAt y₁ dy₁ 0 →
      (∀ l : Fin s, HasDerivAt (F l) (dF l) 0) → dy₁ = dy₀ + ∑ l : Fin s, w l * dF l := by
    intro y₀ y₁ dy₀ dy₁ w F dF c heq hy₀ hy₁ hF
    rw [funext heq] at hy₁; exact hy₁.unique (hy₀.add (hsumD w c hF))
  have hsub : ∀ {y₀ y₁ : ℝ → ℝ} {dy₀ dy₁ : ℝ}
      (w : Fin s → ℝ) {F : Fin s → ℝ → ℝ} {dF : Fin s → ℝ} (c : ℝ),
      (∀ r : ℝ, y₁ r = y₀ r - ∑ l : Fin s, w l * (F l r - c)) →
      HasDerivAt y₀ dy₀ 0 → HasDerivAt y₁ dy₁ 0 →
      (∀ l : Fin s, HasDerivAt (F l) (dF l) 0) → dy₁ = dy₀ - ∑ l : Fin s, w l * dF l := by
    intro y₀ y₁ dy₀ dy₁ w F dF c heq hy₀ hy₁ hF
    rw [funext heq] at hy₁; exact hy₁.unique (hy₀.sub (hsumD w c hF))
  have hFqi : ∀ l i, HasDerivAt
      (fun r ↦ Δt * ((1 / 2 : ℝ) * L (Pstage r l) i + Ustage r l i * Pstage r l i))
      (Δt * ((1 / 2 : ℝ) * L (dPstage l) i +
        Pstage 0 l i * dUstage l i + Ustage 0 l i * dPstage l i)) 0 := fun l i ↦ by
    convert (((hLPi l i).const_mul (1 / 2 : ℝ)).add ((hUsi l i).mul (hPsi l i))).const_mul Δt
      using 2; ring
  have hFpi : ∀ l i, HasDerivAt
      (fun r ↦ Δt * ((1 / 2 : ℝ) * L (Qstage r l) i + Ustage r l i * Qstage r l i))
      (Δt * ((1 / 2 : ℝ) * L (dQstage l) i +
        Qstage 0 l i * dUstage l i + Ustage 0 l i * dQstage l i)) 0 := fun l i ↦ by
    convert (((hLQi l i).const_mul (1 / 2 : ℝ)).add ((hUsi l i).mul (hQsi l i))).const_mul Δt
      using 2; ring
  have hFvi : ∀ l i, HasDerivAt
      (fun r ↦ Δt * (L (Ustage r l) i - Ustage r l i + Pstage r l i ^ 2 + Qstage r l i ^ 2))
      (Δt * (L (dUstage l) i - dUstage l i + 2 * (Pstage 0 l i * dPstage l i) +
        2 * (Qstage 0 l i * dQstage l i))) 0 := fun l i ↦ by
    have hpsq : HasDerivAt (fun r ↦ Pstage r l i ^ 2) (2 * (Pstage 0 l i * dPstage l i)) 0 := by
      convert (hPsi l i).mul (hPsi l i) using 1
      · funext r; simp only [Pi.mul_apply]; ring
      · ring
    have hqsq : HasDerivAt (fun r ↦ Qstage r l i ^ 2) (2 * (Qstage 0 l i * dQstage l i)) 0 := by
      convert (hQsi l i).mul (hQsi l i) using 1
      · funext r; simp only [Pi.mul_apply]; ring
      · ring
    exact ((((hLUi l i).sub (hUsi l i)).add hpsq).add hqsq).const_mul Δt
  refine { dq_stage := fun k ↦ funext fun i ↦ ?_, dq_step := funext fun i ↦ ?_,
           dp_stage := fun k ↦ funext fun i ↦ ?_, dp_step := funext fun i ↦ ?_,
           dv_stage := fun k ↦ funext fun i ↦ ?_, dv_step := funext fun i ↦ ?_,
           du_stage := fun k ↦ funext fun i ↦ ?_, du_step := funext fun i ↦ ?_ }
  · rw [hadd (T.matrix k) ((C₁ * ΔB₀) * η₁ i) (fun r ↦ by
        simp only [congrFun ((hstep r).q_stage k) i, Finset.sum_apply, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul])
      (hQ₀i i) (hQsi k i) (fun l ↦ hFqi l i)]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [hadd T.weights ((C₁ * ΔB₀) * η₁ i) (fun r ↦ by
        simp only [congrFun (hstep r).q_step i, Finset.sum_apply, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul])
      (hQ₀i i) (hQ₁i i) (fun l ↦ hFqi l i)]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [hsub (T.matrix k) ((C₁ * ΔB₁) * η₁ i) (fun r ↦ by
        simp only [congrFun ((hstep r).p_stage k) i, Finset.sum_apply, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul])
      (hP₀i i) (hPsi k i) (fun l ↦ hFpi l i)]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [hsub T.weights ((C₁ * ΔB₁) * η₁ i) (fun r ↦ by
        simp only [congrFun (hstep r).p_step i, Finset.sum_apply, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul])
      (hP₀i i) (hP₁i i) (fun l ↦ hFpi l i)]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [hadd (T.matrix k) (-((1 / 2 : ℝ) * (C₂ * ΔB₂) * η₂ i)) (fun r ↦ by
        simp only [congrFun ((hstep r).v_stage k) i, Finset.sum_apply, Finset.mul_sum,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, sub_neg_eq_add]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring)
      (hV₀i i) (hVsi k i) (fun l ↦ (hFvi l i).const_mul (1 / 2 : ℝ))]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [hadd T.weights (-((1 / 2 : ℝ) * (C₂ * ΔB₂) * η₂ i)) (fun r ↦ by
        simp only [congrFun (hstep r).v_step i, Finset.sum_apply, Finset.mul_sum,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, sub_neg_eq_add]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring)
      (hV₀i i) (hV₁i i) (fun l ↦ (hFvi l i).const_mul (1 / 2 : ℝ))]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [hadd (T.matrix k) 0 (fun r ↦ by
        simp only [congrFun ((hstep r).u_stage k) i, Finset.sum_apply, Finset.mul_sum,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring)
      (hU₀i i) (hUsi k i) (fun l ↦ (hVsi l i).const_mul ((2 : ℝ) * Δt))]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [hadd T.weights 0 (fun r ↦ by
        simp only [congrFun (hstep r).u_step i, Finset.sum_apply, Finset.mul_sum,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring)
      (hU₀i i) (hU₁i i) (fun l ↦ (hVsi l i).const_mul ((2 : ℝ) * Δt))]
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring

private structure RegularPairing (E : Type*) [CommRing E] [Algebra ℝ E] where
  reg : E → Prop
  pairing : E → E → ℝ
  reg_zero : reg 0
  reg_add : ∀ {u v : E}, reg u → reg v → reg (u + v)
  reg_smul : ∀ (c : ℝ) {u : E}, reg u → reg (c • u)
  reg_mul : ∀ {u v : E}, reg u → reg v → reg (u * v)
  pairing_add_left : ∀ {u₁ u₂ v : E}, reg u₁ → reg u₂ → reg v →
    pairing (u₁ + u₂) v = pairing u₁ v + pairing u₂ v
  pairing_add_right : ∀ {u v₁ v₂ : E}, reg u → reg v₁ → reg v₂ →
    pairing u (v₁ + v₂) = pairing u v₁ + pairing u v₂
  pairing_smul_left : ∀ (c : ℝ) {u v : E}, reg u → reg v → pairing (c • u) v = c * pairing u v
  pairing_smul_right : ∀ (c : ℝ) {u v : E}, reg u → reg v → pairing u (c • v) = c * pairing u v
  pairing_symm : ∀ {u v : E}, reg u → reg v → pairing u v = pairing v u
  pairing_mul : ∀ {u v w : E}, reg u → reg v → reg w →
    pairing (u * v) w = pairing u (v * w)

private theorem RegularPairing.reg_neg {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {u : E} (hu : R.reg u) : R.reg (-u) := by
  simpa using R.reg_smul (-1 : ℝ) hu
private theorem RegularPairing.reg_sub {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {u v : E} (hu : R.reg u) (hv : R.reg v) : R.reg (u - v) := by
  rw [sub_eq_add_neg]; exact R.reg_add hu (R.reg_neg hv)
private theorem RegularPairing.reg_sum {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {ι : Type*} (S : Finset ι) {f : ι → E}
    (hf : ∀ i ∈ S, R.reg (f i)) : R.reg (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using R.reg_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact R.reg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem RegularPairing.pairing_neg_left {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {u v : E} (hu : R.reg u) (hv : R.reg v) :
    R.pairing (-u) v = -R.pairing u v := by simpa using R.pairing_smul_left (-1 : ℝ) hu hv
private theorem RegularPairing.pairing_neg_right {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {u v : E} (hu : R.reg u) (hv : R.reg v) :
    R.pairing u (-v) = -R.pairing u v := by simpa using R.pairing_smul_right (-1 : ℝ) hu hv
private theorem RegularPairing.pairing_sub_left {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {u₁ u₂ v : E} (hu₁ : R.reg u₁) (hu₂ : R.reg u₂) (hv : R.reg v) :
    R.pairing (u₁ - u₂) v = R.pairing u₁ v - R.pairing u₂ v := by
  rw [sub_eq_add_neg, R.pairing_add_left hu₁ (R.reg_neg hu₂) hv,
    R.pairing_neg_left hu₂ hv, ← sub_eq_add_neg]
private theorem RegularPairing.pairing_sub_right {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {u v₁ v₂ : E} (hu : R.reg u) (hv₁ : R.reg v₁) (hv₂ : R.reg v₂) :
    R.pairing u (v₁ - v₂) = R.pairing u v₁ - R.pairing u v₂ := by
  rw [sub_eq_add_neg, R.pairing_add_right hu hv₁ (R.reg_neg hv₂),
    R.pairing_neg_right hu hv₂, ← sub_eq_add_neg]
private theorem RegularPairing.pairing_sum_left {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {ι : Type*} (S : Finset ι) {f : ι → E} {v : E}
    (hf : ∀ i ∈ S, R.reg (f i)) (hv : R.reg v) :
    R.pairing (∑ i ∈ S, f i) v = ∑ i ∈ S, R.pairing (f i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using R.pairing_smul_left 0 R.reg_zero hv
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      R.pairing_add_left (hf a (Finset.mem_insert_self a s))
        (R.reg_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hv,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private theorem RegularPairing.pairing_sum_right {E : Type*} [CommRing E] [Algebra ℝ E]
    (R : RegularPairing E) {ι : Type*} (S : Finset ι) {u : E} {g : ι → E}
    (hu : R.reg u) (hg : ∀ i ∈ S, R.reg (g i)) :
    R.pairing u (∑ i ∈ S, g i) = ∑ i ∈ S, R.pairing u (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using R.pairing_smul_right 0 hu R.reg_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      R.pairing_add_right hu (hg a (Finset.mem_insert_self a s))
        (R.reg_sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem rk_bilinear_step_identity {s : ℕ} {E : Type*} [CommRing E] [Algebra ℝ E]
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau) (R : RegularPairing E)
    (X₀₁ X₀₂ X₁₁ X₁₂ Y₀₁ Y₀₂ Y₁₁ Y₁₂ : E) (Xs₁ Xs₂ Ys₁ Ys₂ KX₁ KX₂ KY₁ KY₂ : Fin s → E)
    (hX₀₁ : R.reg X₀₁) (hX₀₂ : R.reg X₀₂) (hY₀₁ : R.reg Y₀₁) (hY₀₂ : R.reg Y₀₂)
    (hKX₁ : ∀ m : Fin s, R.reg (KX₁ m)) (hKX₂ : ∀ m : Fin s, R.reg (KX₂ m))
    (hKY₁ : ∀ m : Fin s, R.reg (KY₁ m)) (hKY₂ : ∀ m : Fin s, R.reg (KY₂ m))
    (hX₁_step : X₁₁ = X₀₁ + ∑ m : Fin s, T.weights m • KX₁ m)
    (hX₂_step : X₁₂ = X₀₂ + ∑ m : Fin s, T.weights m • KX₂ m)
    (hY₁_step : Y₁₁ = Y₀₁ + ∑ m : Fin s, T.weights m • KY₁ m)
    (hY₂_step : Y₁₂ = Y₀₂ + ∑ m : Fin s, T.weights m • KY₂ m)
    (hX₁_stage : ∀ m : Fin s, Xs₁ m = X₀₁ + ∑ l : Fin s, T.matrix m l • KX₁ l)
    (hX₂_stage : ∀ m : Fin s, Xs₂ m = X₀₂ + ∑ l : Fin s, T.matrix m l • KX₂ l)
    (hY₁_stage : ∀ m : Fin s, Ys₁ m = Y₀₁ + ∑ l : Fin s, T.matrix m l • KY₁ l)
    (hY₂_stage : ∀ m : Fin s, Ys₂ m = Y₀₂ + ∑ l : Fin s, T.matrix m l • KY₂ l) :
    (R.pairing X₁₁ Y₁₂ - R.pairing X₁₂ Y₁₁) - (R.pairing X₀₁ Y₀₂ - R.pairing X₀₂ Y₀₁) =
      ∑ m : Fin s, T.weights m *
        (R.pairing (Xs₁ m) (KY₂ m) - R.pairing (Xs₂ m) (KY₁ m) +
          R.pairing (KX₁ m) (Ys₂ m) - R.pairing (KX₂ m) (Ys₁ m)) := by
  have hsymp := ButcherTableau.isSymplecticTableau_iff_forall.mp hT
  have hpair : ∀ (Z₀₁ Z₀₂ Z₁₁ Z₁₂ : E) (Zs₁ Zs₂ KZ₁ KZ₂ : Fin s → E),
      R.reg Z₀₁ → R.reg Z₀₂ → (∀ m : Fin s, R.reg (KZ₁ m)) → (∀ m : Fin s, R.reg (KZ₂ m)) →
      Z₁₁ = Z₀₁ + ∑ m : Fin s, T.weights m • KZ₁ m →
      Z₁₂ = Z₀₂ + ∑ m : Fin s, T.weights m • KZ₂ m →
      (∀ m : Fin s, Zs₁ m = Z₀₁ + ∑ l : Fin s, T.matrix m l • KZ₁ l) →
      (∀ m : Fin s, Zs₂ m = Z₀₂ + ∑ l : Fin s, T.matrix m l • KZ₂ l) →
      R.pairing Z₁₁ Z₁₂ - R.pairing Z₀₁ Z₀₂ =
        ∑ m : Fin s, T.weights m * (R.pairing (Zs₁ m) (KZ₂ m) + R.pairing (KZ₁ m) (Zs₂ m)) := by
    intro Z₀₁ Z₀₂ Z₁₁ Z₁₂ Zs₁ Zs₂ KZ₁ KZ₂ hZ01_r hZ02_r hKZ1_r hKZ2_r h1 h2 hs1 hs2
    have hS1_r := R.reg_sum Finset.univ fun m _ ↦ R.reg_smul (T.weights m) (hKZ1_r m)
    have hS2_r := R.reg_sum Finset.univ fun m _ ↦ R.reg_smul (T.weights m) (hKZ2_r m)
    rw [h1, h2, R.pairing_add_left hZ01_r hS1_r (R.reg_add hZ02_r hS2_r),
      R.pairing_add_right hZ01_r hZ02_r hS2_r, R.pairing_add_right hS1_r hZ02_r hS2_r,
      R.pairing_sum_right Finset.univ hZ01_r (fun m _ ↦ R.reg_smul _ (hKZ2_r m)),
      R.pairing_sum_left Finset.univ (fun m _ ↦ R.reg_smul _ (hKZ1_r m)) hZ02_r,
      R.pairing_sum_left Finset.univ (fun m _ ↦ R.reg_smul _ (hKZ1_r m)) hS2_r]
    simp_rw [fun m ↦ R.pairing_smul_right (T.weights m) hZ01_r (hKZ2_r m),
      fun m ↦ R.pairing_smul_left (T.weights m) (hKZ1_r m) hZ02_r,
      fun m ↦ R.pairing_smul_left (T.weights m) (hKZ1_r m) hS2_r]
    rw [Finset.sum_congr rfl fun m _ ↦ congrArg (T.weights m * ·)
      (R.pairing_sum_right Finset.univ (hKZ1_r m) (fun l _ ↦ R.reg_smul _ (hKZ2_r l)))]
    simp_rw [fun m l ↦ R.pairing_smul_right (T.weights l) (hKZ1_r m) (hKZ2_r l)]
    have hZ01 : ∀ m : Fin s, R.pairing Z₀₁ (KZ₂ m) =
        R.pairing (Zs₁ m) (KZ₂ m) - ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ l) (KZ₂ m) := by
      intro m
      have hm := congrArg (fun z ↦ R.pairing z (KZ₂ m)) (hs1 m)
      rw [R.pairing_add_left hZ01_r
        (R.reg_sum _ fun l _ ↦ R.reg_smul _ (hKZ1_r l)) (hKZ2_r m),
        R.pairing_sum_left Finset.univ (fun l _ ↦ R.reg_smul _ (hKZ1_r l)) (hKZ2_r m)] at hm
      simp_rw [fun l ↦ R.pairing_smul_left (T.matrix m l) (hKZ1_r l) (hKZ2_r m)] at hm; linarith
    have hZ02 : ∀ m : Fin s, R.pairing (KZ₁ m) Z₀₂ =
        R.pairing (KZ₁ m) (Zs₂ m) - ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ m) (KZ₂ l) := by
      intro m
      have hm := congrArg (fun z ↦ R.pairing (KZ₁ m) z) (hs2 m)
      rw [R.pairing_add_right (hKZ1_r m) hZ02_r
        (R.reg_sum _ fun l _ ↦ R.reg_smul _ (hKZ2_r l)),
        R.pairing_sum_right Finset.univ (hKZ1_r m) (fun l _ ↦ R.reg_smul _ (hKZ2_r l))] at hm
      simp_rw [fun l ↦ R.pairing_smul_right (T.matrix m l) (hKZ1_r m) (hKZ2_r l)] at hm; linarith
    simp_rw [hZ01, hZ02]
    have hswap :
        ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ l) (KZ₂ m) =
          ∑ m : Fin s, ∑ l : Fin s, T.weights l * T.matrix l m * R.pairing (KZ₁ m) (KZ₂ l) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hdouble :
        ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.weights l * R.pairing (KZ₁ m) (KZ₂ l) -
          (∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ l) (KZ₂ m) +
            ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ m) (KZ₂ l)) =
          0 := by
      rw [hswap]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hsl := hsymp m l
      calc T.weights m * (T.weights l * R.pairing (KZ₁ m) (KZ₂ l)) -
            (T.weights l * T.matrix l m * R.pairing (KZ₁ m) (KZ₂ l) +
              T.weights m * (T.matrix m l * R.pairing (KZ₁ m) (KZ₂ l)))
          = -(T.weights m * T.matrix m l + T.weights l * T.matrix l m -
              T.weights m * T.weights l) * R.pairing (KZ₁ m) (KZ₂ l) := by ring
        _ = 0 := by rw [hsl]; ring
    calc R.pairing Z₀₁ Z₀₂ + ∑ m : Fin s, T.weights m *
            (R.pairing (Zs₁ m) (KZ₂ m) - ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ l) (KZ₂ m)) +
          (∑ m : Fin s, T.weights m *
            (R.pairing (KZ₁ m) (Zs₂ m) - ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ m) (KZ₂ l)) +
            ∑ m : Fin s, T.weights m * ∑ l : Fin s, T.weights l * R.pairing (KZ₁ m) (KZ₂ l)) -
          R.pairing Z₀₁ Z₀₂
        = ∑ m : Fin s, T.weights m * (R.pairing (Zs₁ m) (KZ₂ m) + R.pairing (KZ₁ m) (Zs₂ m)) +
            (∑ m : Fin s, T.weights m * ∑ l : Fin s, T.weights l * R.pairing (KZ₁ m) (KZ₂ l) -
              (∑ m : Fin s, T.weights m * ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ l) (KZ₂ m) +
                ∑ m : Fin s, T.weights m *
                  ∑ l : Fin s, T.matrix m l * R.pairing (KZ₁ m) (KZ₂ l))) := by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      _ = ∑ m : Fin s, T.weights m * (R.pairing (Zs₁ m) (KZ₂ m) + R.pairing (KZ₁ m) (Zs₂ m)) := by
          rw [hdouble, add_zero]
  have h12 := hpair X₀₁ Y₀₂ X₁₁ Y₁₂ Xs₁ Ys₂ KX₁ KY₂ hX₀₁ hY₀₂ hKX₁ hKY₂
    hX₁_step hY₂_step hX₁_stage hY₂_stage
  have h21 := hpair X₀₂ Y₀₁ X₁₂ Y₁₁ Xs₂ Ys₁ KX₂ KY₁ hX₀₂ hY₀₁ hKX₂ hKY₁
    hX₂_step hY₁_step hX₂_stage hY₁_stage
  calc (R.pairing X₁₁ Y₁₂ - R.pairing X₁₂ Y₁₁) - (R.pairing X₀₁ Y₀₂ - R.pairing X₀₂ Y₀₁)
      = (R.pairing X₁₁ Y₁₂ - R.pairing X₀₁ Y₀₂) - (R.pairing X₁₂ Y₁₁ - R.pairing X₀₂ Y₀₁) := by ring
    _ = ∑ m : Fin s, T.weights m * (R.pairing (Xs₁ m) (KY₂ m) + R.pairing (KX₁ m) (Ys₂ m)) -
          ∑ m : Fin s, T.weights m * (R.pairing (Xs₂ m) (KY₁ m) + R.pairing (KX₂ m) (Ys₁ m)) := by
        rw [h12, h21]
    _ = ∑ m : Fin s, T.weights m *
          (R.pairing (Xs₁ m) (KY₂ m) - R.pairing (Xs₂ m) (KY₁ m) +
            R.pairing (KX₁ m) (Ys₂ m) - R.pairing (KX₂ m) (Ys₁ m)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring

private theorem srk_abstract_symplectic_conservation {s : ℕ} {E : Type*} [CommRing E] [Algebra ℝ E]
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau) (R : RegularPairing E) (L : E → E) (Δt : ℝ)
    (Qstage Pstage Ustage : Fin s → E) (dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ : E)
    (dQstage₁ dPstage₁ dUstage₁ dVstage₁ : Fin s → E) (dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ : E)
    (dQstage₂ dPstage₂ dUstage₂ dVstage₂ : Fin s → E)
    (hQs_r : ∀ m : Fin s, R.reg (Qstage m)) (hPs_r : ∀ m : Fin s, R.reg (Pstage m))
    (hUs_r : ∀ m : Fin s, R.reg (Ustage m))
    (hdQ₀₁_r : R.reg dQ₀₁) (hdP₀₁_r : R.reg dP₀₁) (hdU₀₁_r : R.reg dU₀₁) (hdV₀₁_r : R.reg dV₀₁)
    (hdQ₀₂_r : R.reg dQ₀₂) (hdP₀₂_r : R.reg dP₀₂) (hdU₀₂_r : R.reg dU₀₂) (hdV₀₂_r : R.reg dV₀₂)
    (hdQs₁_r : ∀ m : Fin s, R.reg (dQstage₁ m)) (hdPs₁_r : ∀ m : Fin s, R.reg (dPstage₁ m))
    (hdUs₁_r : ∀ m : Fin s, R.reg (dUstage₁ m)) (hdVs₁_r : ∀ m : Fin s, R.reg (dVstage₁ m))
    (hdQs₂_r : ∀ m : Fin s, R.reg (dQstage₂ m)) (hdPs₂_r : ∀ m : Fin s, R.reg (dPstage₂ m))
    (hdUs₂_r : ∀ m : Fin s, R.reg (dUstage₂ m)) (hdVs₂_r : ∀ m : Fin s, R.reg (dVstage₂ m))
    (hLQs₁_r : ∀ m : Fin s, R.reg (L (dQstage₁ m))) (hLPs₁_r : ∀ m : Fin s, R.reg (L (dPstage₁ m)))
    (hLUs₁_r : ∀ m : Fin s, R.reg (L (dUstage₁ m)))
    (hLQs₂_r : ∀ m : Fin s, R.reg (L (dQstage₂ m))) (hLPs₂_r : ∀ m : Fin s, R.reg (L (dPstage₂ m)))
    (hLUs₂_r : ∀ m : Fin s, R.reg (L (dUstage₂ m)))
    (hvar₁ : IsSRKVariation T L Δt Qstage Pstage Ustage
      dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ dQstage₁ dPstage₁ dUstage₁ dVstage₁)
    (hvar₂ : IsSRKVariation T L Δt Qstage Pstage Ustage
      dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ dQstage₂ dPstage₂ dUstage₂ dVstage₂)
    (hL_symm : ∀ m : Fin s,
      R.pairing (L (dQstage₁ m)) (dQstage₂ m) = R.pairing (dQstage₁ m) (L (dQstage₂ m)) ∧
      R.pairing (L (dPstage₁ m)) (dPstage₂ m) = R.pairing (dPstage₁ m) (L (dPstage₂ m)) ∧
      R.pairing (L (dUstage₁ m)) (dUstage₂ m) = R.pairing (dUstage₁ m) (L (dUstage₂ m))) :
    (R.pairing dQ₁₁ dP₁₂ - R.pairing dQ₁₂ dP₁₁) + (R.pairing dV₁₁ dU₁₂ - R.pairing dV₁₂ dU₁₁) =
      (R.pairing dQ₀₁ dP₀₂ - R.pairing dQ₀₂ dP₀₁) +
        (R.pairing dV₀₁ dU₀₂ - R.pairing dV₀₂ dU₀₁) := by
  let KQ₁ : Fin s → E := fun m ↦
    Δt • ((1 / 2 : ℝ) • L (dPstage₁ m) + Pstage m * dUstage₁ m + Ustage m * dPstage₁ m)
  let KQ₂ : Fin s → E := fun m ↦
    Δt • ((1 / 2 : ℝ) • L (dPstage₂ m) + Pstage m * dUstage₂ m + Ustage m * dPstage₂ m)
  let KP₁ : Fin s → E := fun m ↦
    -(Δt • ((1 / 2 : ℝ) • L (dQstage₁ m) + Qstage m * dUstage₁ m + Ustage m * dQstage₁ m))
  let KP₂ : Fin s → E := fun m ↦
    -(Δt • ((1 / 2 : ℝ) • L (dQstage₂ m) + Qstage m * dUstage₂ m + Ustage m * dQstage₂ m))
  let KV₁ : Fin s → E := fun m ↦ ((1 / 2 : ℝ) * Δt) •
    (L (dUstage₁ m) - dUstage₁ m + (2 : ℝ) • (Pstage m * dPstage₁ m) +
      (2 : ℝ) • (Qstage m * dQstage₁ m))
  let KV₂ : Fin s → E := fun m ↦ ((1 / 2 : ℝ) * Δt) •
    (L (dUstage₂ m) - dUstage₂ m + (2 : ℝ) • (Pstage m * dPstage₂ m) +
      (2 : ℝ) • (Qstage m * dQstage₂ m))
  let KU₁ : Fin s → E := fun m ↦ ((2 : ℝ) * Δt) • dVstage₁ m
  let KU₂ : Fin s → E := fun m ↦ ((2 : ℝ) * Δt) • dVstage₂ m
  have hKQ₁_r : ∀ m : Fin s, R.reg (KQ₁ m) := fun m ↦ R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_smul _ (hLPs₁_r m)) (R.reg_mul (hPs_r m) (hdUs₁_r m)))
      (R.reg_mul (hUs_r m) (hdPs₁_r m)))
  have hKQ₂_r : ∀ m : Fin s, R.reg (KQ₂ m) := fun m ↦ R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_smul _ (hLPs₂_r m)) (R.reg_mul (hPs_r m) (hdUs₂_r m)))
      (R.reg_mul (hUs_r m) (hdPs₂_r m)))
  have hKP₁_r : ∀ m : Fin s, R.reg (KP₁ m) := fun m ↦ R.reg_neg (R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_smul _ (hLQs₁_r m)) (R.reg_mul (hQs_r m) (hdUs₁_r m)))
      (R.reg_mul (hUs_r m) (hdQs₁_r m))))
  have hKP₂_r : ∀ m : Fin s, R.reg (KP₂ m) := fun m ↦ R.reg_neg (R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_smul _ (hLQs₂_r m)) (R.reg_mul (hQs_r m) (hdUs₂_r m)))
      (R.reg_mul (hUs_r m) (hdQs₂_r m))))
  have hKV₁_r : ∀ m : Fin s, R.reg (KV₁ m) := fun m ↦ R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_sub (hLUs₁_r m) (hdUs₁_r m))
      (R.reg_smul _ (R.reg_mul (hPs_r m) (hdPs₁_r m))))
      (R.reg_smul _ (R.reg_mul (hQs_r m) (hdQs₁_r m))))
  have hKV₂_r : ∀ m : Fin s, R.reg (KV₂ m) := fun m ↦ R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_sub (hLUs₂_r m) (hdUs₂_r m))
      (R.reg_smul _ (R.reg_mul (hPs_r m) (hdPs₂_r m))))
      (R.reg_smul _ (R.reg_mul (hQs_r m) (hdQs₂_r m))))
  have hKU₁_r : ∀ m : Fin s, R.reg (KU₁ m) := fun m ↦ R.reg_smul _ (hdVs₁_r m)
  have hKU₂_r : ∀ m : Fin s, R.reg (KU₂ m) := fun m ↦ R.reg_smul _ (hdVs₂_r m)
  have hadd_eq : ∀ (c : ℝ) (z₀ : E) (w : Fin s → ℝ) (F : Fin s → E),
      z₀ + c • ∑ m : Fin s, w m • F m = z₀ + ∑ m : Fin s, w m • (c • F m) := fun c z₀ w F ↦ by
    simp only [Finset.smul_sum, smul_comm c]
  have hsub_eq : ∀ (c : ℝ) (z₀ : E) (w : Fin s → ℝ) (F : Fin s → E),
      z₀ - c • ∑ m : Fin s, w m • F m = z₀ + ∑ m : Fin s, w m • (-(c • F m)) := fun c z₀ w F ↦ by
    simp only [sub_eq_add_neg, Finset.smul_sum, smul_neg, ← Finset.sum_neg_distrib, smul_comm c]
  have hQP := rk_bilinear_step_identity T hT R
    dQ₀₁ dQ₀₂ dQ₁₁ dQ₁₂ dP₀₁ dP₀₂ dP₁₁ dP₁₂ dQstage₁ dQstage₂ dPstage₁ dPstage₂ KQ₁ KQ₂ KP₁ KP₂
    hdQ₀₁_r hdQ₀₂_r hdP₀₁_r hdP₀₂_r hKQ₁_r hKQ₂_r hKP₁_r hKP₂_r
    (hvar₁.dq_step.trans (hadd_eq _ _ _ _)) (hvar₂.dq_step.trans (hadd_eq _ _ _ _))
    (hvar₁.dp_step.trans (hsub_eq _ _ _ _)) (hvar₂.dp_step.trans (hsub_eq _ _ _ _))
    (fun m ↦ (hvar₁.dq_stage m).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₂.dq_stage m).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₁.dp_stage m).trans (hsub_eq _ _ _ _))
    (fun m ↦ (hvar₂.dp_stage m).trans (hsub_eq _ _ _ _))
  have hVU := rk_bilinear_step_identity T hT R
    dV₀₁ dV₀₂ dV₁₁ dV₁₂ dU₀₁ dU₀₂ dU₁₁ dU₁₂ dVstage₁ dVstage₂ dUstage₁ dUstage₂ KV₁ KV₂ KU₁ KU₂
    hdV₀₁_r hdV₀₂_r hdU₀₁_r hdU₀₂_r hKV₁_r hKV₂_r hKU₁_r hKU₂_r
    (hvar₁.dv_step.trans (hadd_eq _ _ _ _)) (hvar₂.dv_step.trans (hadd_eq _ _ _ _))
    (hvar₁.du_step.trans (hadd_eq _ _ _ _)) (hvar₂.du_step.trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₁.dv_stage m).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₂.dv_stage m).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₁.du_stage m).trans (hadd_eq _ _ _ _))
    (fun m ↦ (hvar₂.du_stage m).trans (hadd_eq _ _ _ _))
  have hexp_KP : ∀ (q dq du ldq u_s q_s : E),
      R.reg q → R.reg dq → R.reg du → R.reg ldq → R.reg u_s → R.reg q_s →
      R.pairing q (-(Δt • ((1 / 2 : ℝ) • ldq + q_s * du + u_s * dq))) =
        -(Δt * ((1 / 2 : ℝ) * R.pairing q ldq +
          R.pairing q (q_s * du) + R.pairing q (u_s * dq))) := by
    intro q dq du ldq u_s q_s hq hdq hdu hldq hus hqs
    rw [R.pairing_neg_right hq (R.reg_smul _ (R.reg_add (R.reg_add (R.reg_smul _ hldq)
        (R.reg_mul hqs hdu)) (R.reg_mul hus hdq))),
      R.pairing_smul_right Δt hq (R.reg_add (R.reg_add (R.reg_smul _ hldq)
        (R.reg_mul hqs hdu)) (R.reg_mul hus hdq)),
      R.pairing_add_right hq (R.reg_add (R.reg_smul _ hldq) (R.reg_mul hqs hdu))
        (R.reg_mul hus hdq),
      R.pairing_add_right hq (R.reg_smul _ hldq) (R.reg_mul hqs hdu),
      R.pairing_smul_right _ hq hldq]
  have hexp_KQ : ∀ (p dp du ldp u_s p_s : E),
      R.reg p → R.reg dp → R.reg du → R.reg ldp → R.reg u_s → R.reg p_s →
      R.pairing (Δt • ((1 / 2 : ℝ) • ldp + p_s * du + u_s * dp)) p =
        Δt * ((1 / 2 : ℝ) * R.pairing ldp p + R.pairing (p_s * du) p + R.pairing (u_s * dp) p) := by
    intro p dp du ldp u_s p_s hp hdp hdu hldp hus hps
    rw [R.pairing_smul_left Δt (R.reg_add (R.reg_add (R.reg_smul _ hldp)
        (R.reg_mul hps hdu)) (R.reg_mul hus hdp)) hp,
      R.pairing_add_left (R.reg_add (R.reg_smul _ hldp) (R.reg_mul hps hdu))
        (R.reg_mul hus hdp) hp,
      R.pairing_add_left (R.reg_smul _ hldp) (R.reg_mul hps hdu) hp, R.pairing_smul_left _ hldp hp]
  have hexp_KV : ∀ (u du ldu p_s dp q_s dq : E),
      R.reg u → R.reg du → R.reg ldu → R.reg p_s → R.reg dp → R.reg q_s → R.reg dq →
      R.pairing (((1 / 2 : ℝ) * Δt) • (ldu - du + (2 : ℝ) • (p_s * dp) + (2 : ℝ) • (q_s * dq))) u =
        ((1 / 2 : ℝ) * Δt) * (R.pairing ldu u - R.pairing du u +
          2 * R.pairing (p_s * dp) u + 2 * R.pairing (q_s * dq) u) := by
    intro u du ldu p_s dp q_s dq hu hdu hldu hps hdp hqs hdq
    rw [R.pairing_smul_left ((1 / 2 : ℝ) * Δt) (R.reg_add (R.reg_add (R.reg_sub hldu hdu)
          (R.reg_smul _ (R.reg_mul hps hdp))) (R.reg_smul _ (R.reg_mul hqs hdq))) hu,
      R.pairing_add_left (R.reg_add (R.reg_sub hldu hdu)
        (R.reg_smul _ (R.reg_mul hps hdp))) (R.reg_smul _ (R.reg_mul hqs hdq)) hu,
      R.pairing_add_left (R.reg_sub hldu hdu) (R.reg_smul _ (R.reg_mul hps hdp)) hu,
      R.pairing_sub_left hldu hdu hu, R.pairing_smul_left 2 (R.reg_mul hps hdp) hu,
      R.pairing_smul_left 2 (R.reg_mul hqs hdq) hu]
  have hcancel : ∀ m : Fin s,
      (R.pairing (dQstage₁ m) (KP₂ m) - R.pairing (dQstage₂ m) (KP₁ m) +
        R.pairing (KQ₁ m) (dPstage₂ m) - R.pairing (KQ₂ m) (dPstage₁ m)) +
      (R.pairing (dVstage₁ m) (KU₂ m) - R.pairing (dVstage₂ m) (KU₁ m) +
        R.pairing (KV₁ m) (dUstage₂ m) - R.pairing (KV₂ m) (dUstage₁ m)) = 0 := by
    intro m
    obtain ⟨hLQ, hLP, hLU⟩ := hL_symm m
    have hLQ' : R.pairing (dQstage₁ m) (L (dQstage₂ m)) = R.pairing (dQstage₂ m) (L (dQstage₁ m)) :=
      hLQ.symm.trans (R.pairing_symm (hLQs₁_r m) (hdQs₂_r m))
    have hLP' : R.pairing (L (dPstage₁ m)) (dPstage₂ m) = R.pairing (L (dPstage₂ m)) (dPstage₁ m) :=
      hLP.trans (R.pairing_symm (hdPs₁_r m) (hLPs₂_r m))
    have hLU' : R.pairing (L (dUstage₁ m)) (dUstage₂ m) = R.pairing (L (dUstage₂ m)) (dUstage₁ m) :=
      hLU.trans (R.pairing_symm (hdUs₁_r m) (hLUs₂_r m))
    have hUU := R.pairing_symm (hdUs₁_r m) (hdUs₂_r m)
    have hVV := R.pairing_symm (hdVs₁_r m) (hdVs₂_r m)
    have hUQ12 : R.pairing (dQstage₁ m) (Ustage m * dQstage₂ m) =
        R.pairing (dQstage₂ m) (Ustage m * dQstage₁ m) := by
      rw [← R.pairing_mul (hdQs₁_r m) (hUs_r m) (hdQs₂_r m),
        R.pairing_symm (R.reg_mul (hdQs₁_r m) (hUs_r m)) (hdQs₂_r m), mul_comm (dQstage₁ m)]
    have hUP12 : R.pairing (Ustage m * dPstage₁ m) (dPstage₂ m) =
        R.pairing (Ustage m * dPstage₂ m) (dPstage₁ m) := by
      rw [R.pairing_mul (hUs_r m) (hdPs₁_r m) (hdPs₂_r m),
        R.pairing_symm (hUs_r m) (R.reg_mul (hdPs₁_r m) (hdPs₂_r m)), mul_comm (dPstage₁ m),
        R.pairing_symm (R.reg_mul (hdPs₂_r m) (hdPs₁_r m)) (hUs_r m),
        ← R.pairing_mul (hUs_r m) (hdPs₂_r m) (hdPs₁_r m)]
    have hQQ12 : R.pairing (Qstage m * dQstage₁ m) (dUstage₂ m) =
        R.pairing (dQstage₁ m) (Qstage m * dUstage₂ m) := by
      rw [mul_comm (Qstage m), R.pairing_mul (hdQs₁_r m) (hQs_r m) (hdUs₂_r m)]
    have hQQ21 : R.pairing (Qstage m * dQstage₂ m) (dUstage₁ m) =
        R.pairing (dQstage₂ m) (Qstage m * dUstage₁ m) := by
      rw [mul_comm (Qstage m), R.pairing_mul (hdQs₂_r m) (hQs_r m) (hdUs₁_r m)]
    have hPP12 : R.pairing (Pstage m * dPstage₁ m) (dUstage₂ m) =
        R.pairing (Pstage m * dUstage₂ m) (dPstage₁ m) := by
      rw [mul_comm (Pstage m), R.pairing_mul (hdPs₁_r m) (hPs_r m) (hdUs₂_r m),
        R.pairing_symm (hdPs₁_r m) (R.reg_mul (hPs_r m) (hdUs₂_r m))]
    have hPP21 : R.pairing (Pstage m * dPstage₂ m) (dUstage₁ m) =
        R.pairing (Pstage m * dUstage₁ m) (dPstage₂ m) := by
      rw [mul_comm (Pstage m), R.pairing_mul (hdPs₂_r m) (hPs_r m) (hdUs₁_r m),
        R.pairing_symm (hdPs₂_r m) (R.reg_mul (hPs_r m) (hdUs₁_r m))]
    dsimp only [KQ₁, KQ₂, KP₁, KP₂, KV₁, KV₂, KU₁, KU₂]
    rw [hexp_KP _ _ _ _ _ _ (hdQs₁_r m) (hdQs₂_r m) (hdUs₂_r m) (hLQs₂_r m) (hUs_r m) (hQs_r m),
      hexp_KP _ _ _ _ _ _ (hdQs₂_r m) (hdQs₁_r m) (hdUs₁_r m) (hLQs₁_r m) (hUs_r m) (hQs_r m),
      hexp_KQ _ _ _ _ _ _ (hdPs₂_r m) (hdPs₁_r m) (hdUs₁_r m) (hLPs₁_r m) (hUs_r m) (hPs_r m),
      hexp_KQ _ _ _ _ _ _ (hdPs₁_r m) (hdPs₂_r m) (hdUs₂_r m) (hLPs₂_r m) (hUs_r m) (hPs_r m),
      R.pairing_smul_right ((2 : ℝ) * Δt) (hdVs₁_r m) (hdVs₂_r m),
      R.pairing_smul_right ((2 : ℝ) * Δt) (hdVs₂_r m) (hdVs₁_r m),
      hexp_KV _ _ _ _ _ _ _ (hdUs₂_r m) (hdUs₁_r m) (hLUs₁_r m)
        (hPs_r m) (hdPs₁_r m) (hQs_r m) (hdQs₁_r m),
      hexp_KV _ _ _ _ _ _ _ (hdUs₁_r m) (hdUs₂_r m) (hLUs₂_r m)
        (hPs_r m) (hdPs₂_r m) (hQs_r m) (hdQs₂_r m),
      hLQ', hLP', hLU', hUU, hVV, hUQ12, hUP12, hQQ12, hQQ21, hPP12, hPP21]
    ring
  have hsum_zero :
      ((R.pairing dQ₁₁ dP₁₂ - R.pairing dQ₁₂ dP₁₁) - (R.pairing dQ₀₁ dP₀₂ - R.pairing dQ₀₂ dP₀₁)) +
        ((R.pairing dV₁₁ dU₁₂ - R.pairing dV₁₂ dU₁₁) -
          (R.pairing dV₀₁ dU₀₂ - R.pairing dV₀₂ dU₀₁)) = 0 := by
    rw [hQP, hVU, ← Finset.sum_add_distrib]; simp [← mul_add, hcancel]
  linarith

private theorem IsSRKVariation.reg_steps {s : ℕ} {E : Type*} [CommRing E] [Algebra ℝ E]
    (T : ButcherTableau s) (L : E → E) (Δt : ℝ) (R : RegularPairing E)
    {Qstage Pstage Ustage : Fin s → E} {dQ₀ dP₀ dU₀ dV₀ dQ₁ dP₁ dU₁ dV₁ : E}
    {dQstage dPstage dUstage dVstage : Fin s → E}
    (hQs : ∀ m : Fin s, R.reg (Qstage m)) (hPs : ∀ m : Fin s, R.reg (Pstage m))
    (hUs : ∀ m : Fin s, R.reg (Ustage m))
    (hdQ₀ : R.reg dQ₀) (hdP₀ : R.reg dP₀) (hdU₀ : R.reg dU₀) (hdV₀ : R.reg dV₀)
    (hdQs : ∀ m : Fin s, R.reg (dQstage m)) (hdPs : ∀ m : Fin s, R.reg (dPstage m))
    (hdUs : ∀ m : Fin s, R.reg (dUstage m)) (hdVs : ∀ m : Fin s, R.reg (dVstage m))
    (hLQs : ∀ m : Fin s, R.reg (L (dQstage m))) (hLPs : ∀ m : Fin s, R.reg (L (dPstage m)))
    (hLUs : ∀ m : Fin s, R.reg (L (dUstage m)))
    (hvar : IsSRKVariation T L Δt Qstage Pstage Ustage
      dQ₀ dP₀ dU₀ dV₀ dQ₁ dP₁ dU₁ dV₁ dQstage dPstage dUstage dVstage) :
    R.reg dQ₁ ∧ R.reg dP₁ ∧ R.reg dU₁ ∧ R.reg dV₁ :=
  ⟨hvar.dq_step ▸ R.reg_add hdQ₀ (R.reg_smul _ (R.reg_sum _ fun m _ ↦ R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_smul _ (hLPs m)) (R.reg_mul (hPs m) (hdUs m)))
      (R.reg_mul (hUs m) (hdPs m))))),
   hvar.dp_step ▸ R.reg_sub hdP₀ (R.reg_smul _ (R.reg_sum _ fun m _ ↦ R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_smul _ (hLQs m)) (R.reg_mul (hQs m) (hdUs m)))
      (R.reg_mul (hUs m) (hdQs m))))),
   hvar.du_step ▸ R.reg_add hdU₀ (R.reg_smul _ (R.reg_sum _ fun m _ ↦ R.reg_smul _ (hdVs m))),
   hvar.dv_step ▸ R.reg_add hdV₀ (R.reg_smul _ (R.reg_sum _ fun m _ ↦ R.reg_smul _
    (R.reg_add (R.reg_add (R.reg_sub (hLUs m) (hdUs m))
      (R.reg_smul _ (R.reg_mul (hPs m) (hdPs m))))
      (R.reg_smul _ (R.reg_mul (hQs m) (hdQs m))))))⟩

private noncomputable def intervalRegularPairing (a b : ℝ) : RegularPairing (ℝ → ℝ) where
  reg f := ContinuousOn f (Set.uIcc a b)
  pairing f g := ∫ x in a..b, f x * g x
  reg_zero := continuousOn_const
  reg_add hf hg := hf.add hg
  reg_smul c _ hf := continuousOn_const.mul hf
  reg_mul hf hg := hf.mul hg
  pairing_add_left hu₁ hu₂ hv := by
    simp_rw [Pi.add_apply, add_mul]
    exact intervalIntegral.integral_add
      (hu₁.mul hv).intervalIntegrable (hu₂.mul hv).intervalIntegrable
  pairing_add_right hu hv₁ hv₂ := by
    simp_rw [Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      (hu.mul hv₁).intervalIntegrable (hu.mul hv₂).intervalIntegrable
  pairing_smul_left c _ _ _ _ := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul]
  pairing_smul_right c _ _ _ _ := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, intervalIntegral.integral_const_mul]
  pairing_symm _ _ := by simp_rw [mul_comm]
  pairing_mul _ _ _ := by simp_rw [Pi.mul_apply, mul_assoc]

private theorem contDiff_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ ((1 : ℕ∞) + 1) f := hf; rw [contDiff_succ_iff_deriv] at hf'; exact hf'.2.2
private theorem integral_deriv_deriv_mul_eq_of_dirichlet {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0) :
    ∫ x in a..b, deriv (deriv f) x * g x = ∫ x in a..b, f x * deriv (deriv g) x := by
  have hibp : ∀ {u v : ℝ → ℝ}, ContDiff ℝ 2 u → ContDiff ℝ 2 v → u a = 0 → u b = 0 →
      ∫ x in a..b, u x * deriv (deriv v) x = -∫ x in a..b, deriv u x * deriv v x := by
    intro u v hu hv hua hub
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
    have hdv1 : ContDiff ℝ 1 (deriv v) := contDiff_deriv_of_two hv
    simpa [hua, hub] using intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := u) (u' := deriv u) (v := deriv v) (v' := deriv (deriv v))
      (fun x _ ↦ (hu1.differentiable (by norm_num) x).hasDerivAt)
      (fun x _ ↦ (hdv1.differentiable (by norm_num) x).hasDerivAt)
      (hu1.continuous_deriv (by norm_num) |>.intervalIntegrable _ _)
      (hdv1.continuous_deriv (by norm_num) |>.intervalIntegrable _ _)
  have h1 := hibp hg hf hga hgb; have h2 := hibp hf hg hfa hfb
  have hcomm0 : ∫ x in a..b, deriv (deriv f) x * g x = ∫ x in a..b, g x * deriv (deriv f) x := by
    simp_rw [mul_comm]
  have hcomm : ∫ x in a..b, deriv g x * deriv f x = ∫ x in a..b, deriv f x * deriv g x := by
    simp_rw [mul_comm]
  linarith

/-- **Theorem 4.2 (Spatially continuous discrete symplectic conservation law)**: for any
symplectic Butcher tableau `T` (`b_i a_{ij} + b_j a_{ji} = b_i b_j`) and any two variational
trajectories `(dQ₁, dP₁, dU₁, dV₁)` and `(dQ₂, dP₂, dU₂, dV₂)` of the temporal discretization
\eqref{SRK} on `[a, b]` satisfying homogeneous Dirichlet boundary conditions at `x = a, b`, the
spatially integrated symplectic 2-form `∫_a^b (dQ ∧ dP + dV ∧ dU) dx` is preserved across the
time step. -/
theorem srk_discrete_symplectic_conservation {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau) (a b Δt : ℝ)
    (Qstage Pstage Ustage : Fin s → ℝ → ℝ) (dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ : ℝ → ℝ)
    (dQstage₁ dPstage₁ dUstage₁ dVstage₁ : Fin s → ℝ → ℝ)
    (dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ : ℝ → ℝ)
    (dQstage₂ dPstage₂ dUstage₂ dVstage₂ : Fin s → ℝ → ℝ)
    (hQs_cont : ∀ m : Fin s, ContinuousOn (Qstage m) (Set.uIcc a b))
    (hPs_cont : ∀ m : Fin s, ContinuousOn (Pstage m) (Set.uIcc a b))
    (hUs_cont : ∀ m : Fin s, ContinuousOn (Ustage m) (Set.uIcc a b))
    (hdQ₀₁_cont : ContinuousOn dQ₀₁ (Set.uIcc a b)) (hdP₀₁_cont : ContinuousOn dP₀₁ (Set.uIcc a b))
    (hdU₀₁_cont : ContinuousOn dU₀₁ (Set.uIcc a b)) (hdV₀₁_cont : ContinuousOn dV₀₁ (Set.uIcc a b))
    (hdQ₀₂_cont : ContinuousOn dQ₀₂ (Set.uIcc a b)) (hdP₀₂_cont : ContinuousOn dP₀₂ (Set.uIcc a b))
    (hdU₀₂_cont : ContinuousOn dU₀₂ (Set.uIcc a b)) (hdV₀₂_cont : ContinuousOn dV₀₂ (Set.uIcc a b))
    (hdQs₁_c2 : ∀ m : Fin s, ContDiff ℝ 2 (dQstage₁ m))
    (hdPs₁_c2 : ∀ m : Fin s, ContDiff ℝ 2 (dPstage₁ m))
    (hdUs₁_c2 : ∀ m : Fin s, ContDiff ℝ 2 (dUstage₁ m))
    (hdVs₁_cont : ∀ m : Fin s, ContinuousOn (dVstage₁ m) (Set.uIcc a b))
    (hdQs₂_c2 : ∀ m : Fin s, ContDiff ℝ 2 (dQstage₂ m))
    (hdPs₂_c2 : ∀ m : Fin s, ContDiff ℝ 2 (dPstage₂ m))
    (hdUs₂_c2 : ∀ m : Fin s, ContDiff ℝ 2 (dUstage₂ m))
    (hdVs₂_cont : ∀ m : Fin s, ContinuousOn (dVstage₂ m) (Set.uIcc a b))
    (hdQs₁_bc : ∀ m : Fin s, dQstage₁ m a = 0 ∧ dQstage₁ m b = 0)
    (hdPs₁_bc : ∀ m : Fin s, dPstage₁ m a = 0 ∧ dPstage₁ m b = 0)
    (hdUs₁_bc : ∀ m : Fin s, dUstage₁ m a = 0 ∧ dUstage₁ m b = 0)
    (hdQs₂_bc : ∀ m : Fin s, dQstage₂ m a = 0 ∧ dQstage₂ m b = 0)
    (hdPs₂_bc : ∀ m : Fin s, dPstage₂ m a = 0 ∧ dPstage₂ m b = 0)
    (hdUs₂_bc : ∀ m : Fin s, dUstage₂ m a = 0 ∧ dUstage₂ m b = 0)
    (hvar₁ : IsSRKVariation T (fun f ↦ deriv (deriv f)) Δt Qstage Pstage Ustage
      dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ dQstage₁ dPstage₁ dUstage₁ dVstage₁)
    (hvar₂ : IsSRKVariation T (fun f ↦ deriv (deriv f)) Δt Qstage Pstage Ustage
      dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ dQstage₂ dPstage₂ dUstage₂ dVstage₂) :
    ∫ x in a..b,
        (dQ₁₁ x * dP₁₂ x - dQ₁₂ x * dP₁₁ x + dV₁₁ x * dU₁₂ x - dV₁₂ x * dU₁₁ x) =
      ∫ x in a..b,
        (dQ₀₁ x * dP₀₂ x - dQ₀₂ x * dP₀₁ x + dV₀₁ x * dU₀₂ x - dV₀₂ x * dU₀₁ x) := by
  let R := intervalRegularPairing a b
  have hc2_r : ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → R.reg f := fun hf ↦ hf.continuous.continuousOn
  have hc2_d2 : ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → R.reg (deriv (deriv f)) :=
    fun hf ↦ ((contDiff_deriv_of_two hf).continuous_deriv (by norm_num)).continuousOn
  have habs := srk_abstract_symplectic_conservation T hT R (fun f ↦ deriv (deriv f)) Δt
    Qstage Pstage Ustage
    dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ dQstage₁ dPstage₁ dUstage₁ dVstage₁
    dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ dQstage₂ dPstage₂ dUstage₂ dVstage₂
    hQs_cont hPs_cont hUs_cont hdQ₀₁_cont hdP₀₁_cont hdU₀₁_cont hdV₀₁_cont
    hdQ₀₂_cont hdP₀₂_cont hdU₀₂_cont hdV₀₂_cont
    (fun m ↦ hc2_r (hdQs₁_c2 m)) (fun m ↦ hc2_r (hdPs₁_c2 m))
    (fun m ↦ hc2_r (hdUs₁_c2 m)) hdVs₁_cont
    (fun m ↦ hc2_r (hdQs₂_c2 m)) (fun m ↦ hc2_r (hdPs₂_c2 m))
    (fun m ↦ hc2_r (hdUs₂_c2 m)) hdVs₂_cont
    (fun m ↦ hc2_d2 (hdQs₁_c2 m)) (fun m ↦ hc2_d2 (hdPs₁_c2 m)) (fun m ↦ hc2_d2 (hdUs₁_c2 m))
    (fun m ↦ hc2_d2 (hdQs₂_c2 m)) (fun m ↦ hc2_d2 (hdPs₂_c2 m)) (fun m ↦ hc2_d2 (hdUs₂_c2 m))
    hvar₁ hvar₂ fun m ↦
      ⟨integral_deriv_deriv_mul_eq_of_dirichlet (hdQs₁_c2 m) (hdQs₂_c2 m)
        (hdQs₁_bc m).1 (hdQs₁_bc m).2 (hdQs₂_bc m).1 (hdQs₂_bc m).2,
       integral_deriv_deriv_mul_eq_of_dirichlet (hdPs₁_c2 m) (hdPs₂_c2 m)
        (hdPs₁_bc m).1 (hdPs₁_bc m).2 (hdPs₂_bc m).1 (hdPs₂_bc m).2,
       integral_deriv_deriv_mul_eq_of_dirichlet (hdUs₁_c2 m) (hdUs₂_c2 m)
        (hdUs₁_bc m).1 (hdUs₁_bc m).2 (hdUs₂_bc m).1 (hdUs₂_bc m).2⟩
  obtain ⟨hdQ₁₁_r, hdP₁₁_r, hdU₁₁_r, hdV₁₁_r⟩ := hvar₁.reg_steps T (fun f ↦ deriv (deriv f)) Δt R
    hQs_cont hPs_cont hUs_cont hdQ₀₁_cont hdP₀₁_cont hdU₀₁_cont hdV₀₁_cont
    (fun m ↦ hc2_r (hdQs₁_c2 m)) (fun m ↦ hc2_r (hdPs₁_c2 m))
    (fun m ↦ hc2_r (hdUs₁_c2 m)) hdVs₁_cont
    (fun m ↦ hc2_d2 (hdQs₁_c2 m)) (fun m ↦ hc2_d2 (hdPs₁_c2 m)) (fun m ↦ hc2_d2 (hdUs₁_c2 m))
  obtain ⟨hdQ₁₂_r, hdP₁₂_r, hdU₁₂_r, hdV₁₂_r⟩ := hvar₂.reg_steps T (fun f ↦ deriv (deriv f)) Δt R
    hQs_cont hPs_cont hUs_cont hdQ₀₂_cont hdP₀₂_cont hdU₀₂_cont hdV₀₂_cont
    (fun m ↦ hc2_r (hdQs₂_c2 m)) (fun m ↦ hc2_r (hdPs₂_c2 m))
    (fun m ↦ hc2_r (hdUs₂_c2 m)) hdVs₂_cont
    (fun m ↦ hc2_d2 (hdQs₂_c2 m)) (fun m ↦ hc2_d2 (hdPs₂_c2 m)) (fun m ↦ hc2_d2 (hdUs₂_c2 m))
  have hcombine : ∀ (q₁ p₁ u₁ v₁ q₂ p₂ u₂ v₂ : ℝ → ℝ),
      R.reg q₁ → R.reg p₁ → R.reg u₁ → R.reg v₁ →
      R.reg q₂ → R.reg p₂ → R.reg u₂ → R.reg v₂ →
      ∫ x in a..b, (q₁ x * p₂ x - q₂ x * p₁ x + v₁ x * u₂ x - v₂ x * u₁ x) =
        (R.pairing q₁ p₂ - R.pairing q₂ p₁) + (R.pairing v₁ u₂ - R.pairing v₂ u₁) := by
    intro q₁ p₁ u₁ v₁ q₂ p₂ u₂ v₂ hq₁ hp₁ hu₁ hv₁ hq₂ hp₂ hu₂ hv₂
    dsimp only [R, intervalRegularPairing] at *
    have h1 := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (hq₁.mul hp₂ |>.intervalIntegrable) (hq₂.mul hp₁ |>.intervalIntegrable)
    have h2 := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (hv₁.mul hu₂ |>.intervalIntegrable) (hv₂.mul hu₁ |>.intervalIntegrable)
    have h3 := intervalIntegral.integral_add (μ := MeasureTheory.volume)
      ((hq₁.mul hp₂).sub (hq₂.mul hp₁) |>.intervalIntegrable)
      ((hv₁.mul hu₂).sub (hv₂.mul hu₁) |>.intervalIntegrable)
    simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3
    have hcongr : ∫ x in a..b, (q₁ x * p₂ x - q₂ x * p₁ x + v₁ x * u₂ x - v₂ x * u₁ x) =
        ∫ x in a..b, ((q₁ x * p₂ x - q₂ x * p₁ x) + (v₁ x * u₂ x - v₂ x * u₁ x)) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  rw [hcombine dQ₁₁ dP₁₁ dU₁₁ dV₁₁ dQ₁₂ dP₁₂ dU₁₂ dV₁₂
      hdQ₁₁_r hdP₁₁_r hdU₁₁_r hdV₁₁_r hdQ₁₂_r hdP₁₂_r hdU₁₂_r hdV₁₂_r,
    hcombine dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₀₂ dP₀₂ dU₀₂ dV₀₂
      hdQ₀₁_cont hdP₀₁_cont hdU₀₁_cont hdV₀₁_cont hdQ₀₂_cont hdP₀₂_cont hdU₀₂_cont hdV₀₂_cont]
  exact habs

/-! ### Spatially Discretized FD-SRK Symplectic Conservation Law -/

private def finDotPairing (m : ℕ) : RegularPairing (Fin m → ℝ) where
  reg _ := True
  pairing u v := ∑ i : Fin m, u i * v i
  reg_zero := trivial; reg_add _ _ := trivial; reg_smul _ _ _ := trivial; reg_mul _ _ := trivial
  pairing_add_left _ _ _ := by simp [add_mul, Finset.sum_add_distrib]
  pairing_add_right _ _ _ := by simp [mul_add, Finset.sum_add_distrib]
  pairing_smul_left c _ _ _ _ := by simp [Finset.mul_sum, mul_assoc]
  pairing_smul_right c _ _ _ _ := by simp [Finset.mul_sum, mul_left_comm]
  pairing_symm _ _ := by simp [mul_comm]
  pairing_mul _ _ _ := by simp [mul_assoc]

/-- **Theorem 4.2 (Spatially discretized FD-SRK discrete symplectic conservation law)**: for any
symplectic Butcher tableau `T`, any symmetric spatial discretization matrix `A`, and any two
variational trajectories `(dQ₁, dP₁, dU₁, dV₁)` and `(dQ₂, dP₂, dU₂, dV₂)` of the FD-SRK
scheme, the discrete symplectic 2-form `∑_i (dQ_i ∧ dP_i + dV_i ∧ dU_i)` is conserved across
the time step. -/
theorem fd_srk_discrete_symplectic_conservation {s m : ℕ}
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau)
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsSymm) (Δt : ℝ)
    (Qstage Pstage Ustage : Fin s → Fin m → ℝ)
    (dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ : Fin m → ℝ)
    (dQstage₁ dPstage₁ dUstage₁ dVstage₁ : Fin s → Fin m → ℝ)
    (dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ : Fin m → ℝ)
    (dQstage₂ dPstage₂ dUstage₂ dVstage₂ : Fin s → Fin m → ℝ)
    (hvar₁ : IsSRKVariation T (fun v ↦ A.mulVec v) Δt Qstage Pstage Ustage
      dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ dQstage₁ dPstage₁ dUstage₁ dVstage₁)
    (hvar₂ : IsSRKVariation T (fun v ↦ A.mulVec v) Δt Qstage Pstage Ustage
      dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ dQstage₂ dPstage₂ dUstage₂ dVstage₂) :
    ∑ i : Fin m,
        (dQ₁₁ i * dP₁₂ i - dQ₁₂ i * dP₁₁ i + dV₁₁ i * dU₁₂ i - dV₁₂ i * dU₁₁ i) =
      ∑ i : Fin m,
        (dQ₀₁ i * dP₀₂ i - dQ₀₂ i * dP₀₁ i + dV₀₁ i * dU₀₂ i - dV₀₂ i * dU₀₁ i) := by
  let R := finDotPairing m
  have hAsymm : ∀ u v : Fin m → ℝ,
      R.pairing (A.mulVec u) v = R.pairing u (A.mulVec v) := by
    intro u v; dsimp only [R, finDotPairing]
    change dotProduct (A.mulVec u) v = dotProduct u (A.mulVec v)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
  have habs := srk_abstract_symplectic_conservation T hT R (fun v ↦ A.mulVec v) Δt
    Qstage Pstage Ustage
    dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ dQstage₁ dPstage₁ dUstage₁ dVstage₁
    dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ dQstage₂ dPstage₂ dUstage₂ dVstage₂
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial) trivial trivial trivial trivial
    trivial trivial trivial trivial (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial)
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial)
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial)
    (fun _ ↦ trivial) hvar₁ hvar₂ fun k ↦
      ⟨hAsymm (dQstage₁ k) (dQstage₂ k),
       hAsymm (dPstage₁ k) (dPstage₂ k),
       hAsymm (dUstage₁ k) (dUstage₂ k)⟩
  dsimp only [R, finDotPairing] at habs
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_sub_assoc] using habs

/-- Instantiation of `fd_srk_discrete_symplectic_conservation` on the 1D central difference
matrix `centralDiffMatrix m h`. -/
theorem centralDiff_srk_discrete_symplectic_conservation {s m : ℕ}
    (T : ButcherTableau s) (hT : T.IsSymplecticTableau) (h Δt : ℝ)
    (Qstage Pstage Ustage : Fin s → Fin m → ℝ)
    (dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ : Fin m → ℝ)
    (dQstage₁ dPstage₁ dUstage₁ dVstage₁ : Fin s → Fin m → ℝ)
    (dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ : Fin m → ℝ)
    (dQstage₂ dPstage₂ dUstage₂ dVstage₂ : Fin s → Fin m → ℝ)
    (hvar₁ : IsSRKVariation T (fun v ↦ (centralDiffMatrix m h).mulVec v) Δt Qstage Pstage Ustage
      dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ dQstage₁ dPstage₁ dUstage₁ dVstage₁)
    (hvar₂ : IsSRKVariation T (fun v ↦ (centralDiffMatrix m h).mulVec v) Δt Qstage Pstage Ustage
      dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ dQstage₂ dPstage₂ dUstage₂ dVstage₂) :
    ∑ i : Fin m,
        (dQ₁₁ i * dP₁₂ i - dQ₁₂ i * dP₁₁ i + dV₁₁ i * dU₁₂ i - dV₁₂ i * dU₁₁ i) =
      ∑ i : Fin m,
        (dQ₀₁ i * dP₀₂ i - dQ₀₂ i * dP₀₁ i + dV₀₁ i * dU₀₂ i - dV₀₂ i * dU₀₁ i) :=
  fd_srk_discrete_symplectic_conservation T hT (centralDiffMatrix m h)
    (isSymm_centralDiffMatrix m h) Δt Qstage Pstage Ustage
    dQ₀₁ dP₀₁ dU₀₁ dV₀₁ dQ₁₁ dP₁₁ dU₁₁ dV₁₁ dQstage₁ dPstage₁ dUstage₁ dVstage₁
    dQ₀₂ dP₀₂ dU₀₂ dV₀₂ dQ₁₂ dP₁₂ dU₁₂ dV₁₂ dQstage₂ dPstage₂ dUstage₂ dVstage₂
    hvar₁ hvar₂

end
end Papers.arxiv_2305_05117
