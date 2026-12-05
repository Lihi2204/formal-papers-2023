module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Selçuk Kutluay, Nuri Murat Yağmurlu, Ali Sercan Karakaş, "A Robust Septic Hermite Collocation
technique for Dirichlet Boundary Condition Heat Conduction Equation", arXiv:2312.05042 (v1)
(2023-12-08), https://arxiv.org/abs/2312.05042v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Interpolation.HermiteCollocation.Basis
public import PaperLib.NumericalAnalysis.Interpolation.HermiteCollocation.Collocation
public import PaperLib.NumericalAnalysis.Interpolation.HermiteCollocation.Spline
public import Papers.arxiv_2312_05042.HeatProblem
public import Papers.arxiv_2312_05042.SpatialDiscretization

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Temporal Discretization, Initial-State System, and Control Problem Instantiation

Formalization of Section 4 ("Temporal discretization", lines 348–446), Subsection 4.1 ("The
initial state", lines 447–535), and the end-to-end Section 5 control-problem instantiation
(lines 536–564) of Kutluay, Yağmurlu, and Karakaş (`arXiv:2312.05042v1`).

## Main declarations

- **Crank–Nicolson semi-discretization and $O(\Delta t^2)$ truncation bound**:
  - `PDE.SepticHermiteCollocation.crankNicolsonSemiDiscrete`,
    `PDE.SepticHermiteCollocation.crankNicolsonSemiDiscrete_def`,
    `PDE.SepticHermiteCollocation.crankNicolsonSemiDiscrete_iff`,
    `PDE.SepticHermiteCollocation.crankNicolsonSemiDiscrete_iff_theta`,
    `PDE.SepticHermiteCollocation.crankNicolson_truncation_bound`,
    `PDE.SepticHermiteCollocation.controlExactSolution_crankNicolson_truncation`.
- **Eq. (7) collocation difference equations, boundary elimination, and Eq. (8) recursion**:
  - `PDE.SepticHermiteCollocation.paperEqSevenLhs`,
    `PDE.SepticHermiteCollocation.paperEqSevenLhs_def`,
    `PDE.SepticHermiteCollocation.paperEqSevenLhs_apply`,
    `PDE.SepticHermiteCollocation.paperEqSevenRhs`,
    `PDE.SepticHermiteCollocation.paperEqSevenRhs_def`,
    `PDE.SepticHermiteCollocation.paperEqSevenRhs_apply`,
    `PDE.SepticHermiteCollocation.IsPaperEqSevenStep`,
    `PDE.SepticHermiteCollocation.isPaperEqSevenStep_def`,
    `PDE.SepticHermiteCollocation.isPaperEqSevenStep_iff`,
    `PDE.SepticHermiteCollocation.isPaperEqSevenStep_iff_crankNicolson_spline`,
    `PDE.SepticHermiteCollocation.eq_eight_iff_eq_seven_of_dirichlet`,
    `PDE.SepticHermiteCollocation.exists_eq_eight_of_eq_seven_dirichlet`,
    `PDE.SepticHermiteCollocation.shcmLegendreStep`,
    `PDE.SepticHermiteCollocation.shcmLegendreStep_def`,
    `PDE.SepticHermiteCollocation.cnLeftMatrix_mulVec_shcmLegendreStep`,
    `PDE.SepticHermiteCollocation.shcmLegendreTrajectory`,
    `PDE.SepticHermiteCollocation.shcmLegendreTrajectory_zero`,
    `PDE.SepticHermiteCollocation.shcmLegendreTrajectory_succ`,
    `PDE.SepticHermiteCollocation.shcmLegendreTrajectory_eq_eight`.
- **Subsection 4.1 initial-state system Eq. (9) ($\mathbf{W}\mathbf{a}^0 = \mathbf{b}$)**:
  - `PDE.SepticHermiteCollocation.paperInitialRhs`,
    `PDE.SepticHermiteCollocation.paperInitialRhs_def`,
    `PDE.SepticHermiteCollocation.paperInitialRhs_apply`,
    `PDE.SepticHermiteCollocation.paperInitialRhs_collocRowEquiv`,
    `PDE.SepticHermiteCollocation.collocMatrix_zero_elem_eq`,
    `PDE.SepticHermiteCollocation.collocMatrix_elem_eq_of_lt`,
    `PDE.SepticHermiteCollocation.collocMatrix_last_elem_last_col`,
    `PDE.SepticHermiteCollocation.eq_nine_iff_initial_colloc`,
    `PDE.SepticHermiteCollocation.existsUnique_initialState_legendre`,
    `PDE.SepticHermiteCollocation.existsUnique_initialState_chebyshev`,
    `PDE.SepticHermiteCollocation.shcmInitialDofs`,
    `PDE.SepticHermiteCollocation.shcmInitialDofs_def`,
    `PDE.SepticHermiteCollocation.collocMatrix_mulVec_shcmInitialDofs`,
    `PDE.SepticHermiteCollocation.septicSpline_shcmInitialDofs_colloc`.
- **Section 5 end-to-end control problem instantiation and concrete witness**:
  - `PDE.SepticHermiteCollocation.shcmControlInitialDofs`,
    `PDE.SepticHermiteCollocation.shcmControlInitialDofs_def`,
    `PDE.SepticHermiteCollocation.shcmControlTrajectory`,
    `PDE.SepticHermiteCollocation.shcmControlTrajectory_def`,
    `PDE.SepticHermiteCollocation.shcmControlTrajectory_wellPosed`,
    `PDE.SepticHermiteCollocation.shcmControl_oneElem_witness`.

## Source correspondence

All references are to compiled `main.tex` (`arXiv:2312.05042v1`):
- Section 4 (, lines 352–368, Crank–Nicolson temporal semi-discretization):
  `PDE.SepticHermiteCollocation.crankNicolsonSemiDiscrete`,
  `PDE.SepticHermiteCollocation.crankNicolsonSemiDiscrete_iff_theta`,
  `PDE.SepticHermiteCollocation.crankNicolson_truncation_bound`,
  `PDE.SepticHermiteCollocation.controlExactSolution_crankNicolson_truncation`.
- Section 4 ( and , lines 370–446, full collocation step,
  boundary elimination, bandedness, and recursive Crank–Nicolson system):
  `PDE.SepticHermiteCollocation.paperEqSevenLhs`,
  `PDE.SepticHermiteCollocation.paperEqSevenRhs`,
  `PDE.SepticHermiteCollocation.IsPaperEqSevenStep`,
  `PDE.SepticHermiteCollocation.isPaperEqSevenStep_iff_crankNicolson_spline`,
  `PDE.SepticHermiteCollocation.eq_eight_iff_eq_seven_of_dirichlet`,
  `PDE.SepticHermiteCollocation.exists_eq_eight_of_eq_seven_dirichlet`,
  `PDE.SepticHermiteCollocation.shcmLegendreStep`,
  `PDE.SepticHermiteCollocation.shcmLegendreTrajectory`,
  `PDE.SepticHermiteCollocation.shcmLegendreTrajectory_eq_eight`.
- Subsection 4.1 (, lines 447–535, initial-state collocation matrix system):
  `PDE.SepticHermiteCollocation.paperInitialRhs`,
  `PDE.SepticHermiteCollocation.collocMatrix_zero_elem_eq`,
  `PDE.SepticHermiteCollocation.collocMatrix_elem_eq_of_lt`,
  `PDE.SepticHermiteCollocation.collocMatrix_last_elem_last_col`,
  `PDE.SepticHermiteCollocation.eq_nine_iff_initial_colloc`,
  `PDE.SepticHermiteCollocation.existsUnique_initialState_legendre`,
  `PDE.SepticHermiteCollocation.existsUnique_initialState_chebyshev`,
  `PDE.SepticHermiteCollocation.shcmInitialDofs`,
  `PDE.SepticHermiteCollocation.collocMatrix_mulVec_shcmInitialDofs`,
  `PDE.SepticHermiteCollocation.septicSpline_shcmInitialDofs_colloc`.
- Section 5 (`lines 536–564`, control problem on `[0, 1]` with `f(x) = sin(π x)`):
  `PDE.SepticHermiteCollocation.shcmControlInitialDofs`,
  `PDE.SepticHermiteCollocation.shcmControlTrajectory`,
  `PDE.SepticHermiteCollocation.shcmControlTrajectory_wellPosed`,
  `PDE.SepticHermiteCollocation.shcmControl_oneElem_witness`.

## Formalization Notes

- **Dirichlet boundary elimination at interior collocation points vs. endpoints**
  (Section 4, lines 417–426): the printed justification claims $H_{m1} = 0$ ($m = 2,\dots,8$) and
  $H_{m6} = 0$ ($m \ne 7$) at the interior nodes $\xi_1, \xi_6 \in (0, 1)$; the formalization uses
  endpoint evaluation at $\xi = 0, 1$ via `repaired_boundary_elimination_at_endpoints` in
  `Papers/arxiv_2312_05042/Errata.lean` and `septicSpline_dirichlet_iff`.
- **Minor typographical items in Sections 4–5**: line 372 states "$4N$ difference equations and
  $4N + 2$ coefficients" instead of $6N$ and $6N + 2$ (correctly stated as $6N$ on lines 413, 432,
  and 444); line 464 writes $u_N(x_i, 0) = u(x_i, 0)$ for $i = 0(1)N$ before forming the $6N \times
  6N$ interior-collocation system ; line 539 writes "Quintic hermite" in Section 5.
-/

@[expose] public section

noncomputable section

namespace PDE.SepticHermiteCollocation

open PaperLib.NumericalAnalysis.HermiteCollocation Matrix

/-! ### 1. Section 4 Crank–Nicolson Semi-Discretization & Truncation Bound -/

section SemiDiscretization

/-- Crank–Nicolson temporal semi-discretization relation (Eq. , Section 4, lines
364–368): `uNext / dt - α ^ 2 * uxxNext / 2 = uPrev / dt + α ^ 2 * uxxPrev / 2`. -/
def crankNicolsonSemiDiscrete (dt α uPrev uNext uxxPrev uxxNext : ℝ) : Prop :=
  uNext / dt - α ^ 2 * uxxNext / 2 = uPrev / dt + α ^ 2 * uxxPrev / 2

/-- Definitional expansion of `crankNicolsonSemiDiscrete`. -/
theorem crankNicolsonSemiDiscrete_def (dt α uPrev uNext uxxPrev uxxNext : ℝ) :
    crankNicolsonSemiDiscrete dt α uPrev uNext uxxPrev uxxNext =
      (uNext / dt - α ^ 2 * uxxNext / 2 = uPrev / dt + α ^ 2 * uxxPrev / 2) := rfl

/-- Characterization of `crankNicolsonSemiDiscrete`. -/
@[simp, grind =]
theorem crankNicolsonSemiDiscrete_iff (dt α uPrev uNext uxxPrev uxxNext : ℝ) :
    crankNicolsonSemiDiscrete dt α uPrev uNext uxxPrev uxxNext ↔
      uNext / dt - α ^ 2 * uxxNext / 2 = uPrev / dt + α ^ 2 * uxxPrev / 2 := Iff.rfl

/-- For `dt ≠ 0`, `crankNicolsonSemiDiscrete` is equivalent to the centered theta-weighted
difference form `(uNext - uPrev) / dt - α ^ 2 * NumericalAnalysis.thetaWeight 0 uxxPrev uxxNext =
0`. -/
theorem crankNicolsonSemiDiscrete_iff_theta {dt : ℝ} (hdt : dt ≠ 0)
    (α uPrev uNext uxxPrev uxxNext : ℝ) :
    crankNicolsonSemiDiscrete dt α uPrev uNext uxxPrev uxxNext ↔
      (uNext - uPrev) / dt - α ^ 2 * NumericalAnalysis.thetaWeight 0 uxxPrev uxxNext = 0 := by
  rw [crankNicolsonSemiDiscrete_iff, NumericalAnalysis.thetaWeight_zero, smul_eq_mul]
  constructor <;> intro h
  · field_simp [hdt] at h ⊢
    linarith
  · field_simp [hdt] at h ⊢
    linarith

/-- Second-order Crank–Nicolson temporal truncation error bound $O(\Delta t^2)$ for any classical
solution `u` of the 1D Dirichlet heat conduction IBVP on `[0, L]`:
`|(u x (t + dt) - u x t) / dt - α ^ 2 * thetaWeight 0 u_xx(x, t) u_xx(x, t + dt)| ≤ (M₃ / 24 +
α ^ 2 * M₂ / 8) * dt ^ 2`. -/
theorem crankNicolson_truncation_bound {u : ℝ → ℝ → ℝ} {L α : ℝ} {f : ℝ → ℝ}
    {t dt x M₃ M₂ : ℝ} (ht : 0 ≤ t) (hdt : 0 < dt) (hx : x ∈ Set.Icc (0 : ℝ) L)
    (hu_sol : IsHeatDirichletSolution L α f u)
    (ht_cd : ContDiffOn ℝ 3 (fun τ ↦ u x τ) (Set.Icc t (t + dt)))
    (hM₃ : ∀ τ ∈ Set.Icc t (t + dt), |iteratedDeriv 3 (fun s ↦ u x s) τ| ≤ M₃)
    (hxx_cd : ContDiffOn ℝ 2 (fun τ ↦ iteratedDeriv 2 (fun y ↦ u y τ) x) (Set.Icc t (t + dt)))
    (hM₂ : ∀ τ ∈ Set.Icc t (t + dt),
      |iteratedDeriv 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ u y s) x) τ| ≤ M₂) :
    |(u x (t + dt) - u x t) / dt -
        α ^ 2 * NumericalAnalysis.thetaWeight 0
          (iteratedDeriv 2 (fun y ↦ u y t) x)
          (iteratedDeriv 2 (fun y ↦ u y (t + dt)) x)| ≤
      (M₃ / 24 + α ^ 2 * M₂ / 8) * dt ^ 2 := by
  have hdiff := NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hdt ht_cd hM₃
  have htmid : 0 < t + dt / 2 := by linarith
  have hderiv_mid :
      deriv (fun τ ↦ u x τ) (t + dt / 2) =
        α ^ 2 * iteratedDeriv 2 (fun y ↦ u y (t + dt / 2)) x :=
    ((isHeatDirichletSolution_iff L α f u).mp hu_sol).1 (t + dt / 2) htmid x hx |>.2.2.deriv
  have hxx_cd' :
      ContDiffOn ℝ 2 (fun τ ↦ iteratedDeriv 2 (fun y ↦ u y τ) x)
        (Set.Icc (t + ((0 : ℕ) : ℝ) * dt) (t + (((0 + 1 : ℕ) : ℝ) * dt))) := by
    simpa only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul] using hxx_cd
  have hM₂' :
      ∀ s ∈ Set.Icc (t + ((0 : ℕ) : ℝ) * dt) (t + (((0 + 1 : ℕ) : ℝ) * dt)),
        |iteratedDeriv 2 (fun τ ↦ iteratedDeriv 2 (fun y ↦ u y τ) x) s| ≤ M₂ := by
    simpa only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul] using hM₂
  have htheta :=
    NumericalAnalysis.abs_thetaWeight_sub_eval_le (θ := 0) (t₀ := t) (n := 0)
      ⟨by norm_num, by norm_num⟩ hdt.le hxx_cd' hM₂'
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
    NumericalAnalysis.thetaTime_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at htheta
  let err1 := (u x (t + dt) - u x t) / dt - deriv (fun τ ↦ u x τ) (t + dt / 2)
  let err2 := NumericalAnalysis.thetaWeight 0
    (iteratedDeriv 2 (fun y ↦ u y t) x)
    (iteratedDeriv 2 (fun y ↦ u y (t + dt)) x) -
    iteratedDeriv 2 (fun y ↦ u y (t + dt / 2)) x
  have hsplit :
      (u x (t + dt) - u x t) / dt -
          α ^ 2 * NumericalAnalysis.thetaWeight 0
            (iteratedDeriv 2 (fun y ↦ u y t) x)
            (iteratedDeriv 2 (fun y ↦ u y (t + dt)) x) =
        err1 - α ^ 2 * err2 := by
    dsimp only [err1, err2]
    rw [hderiv_mid]
    ring
  rw [hsplit, sub_eq_add_neg]
  have htri : |err1 + -(α ^ 2 * err2)| ≤ |err1| + α ^ 2 * |err2| :=
    (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg α)])
  have hbound : |err1| + α ^ 2 * |err2| ≤
      (1 / 24) * M₃ * dt ^ 2 + α ^ 2 * ((1 / 8) * M₂ * dt ^ 2) := by
    have hdiff' : |err1| ≤ (1 / 24) * M₃ * dt ^ 2 := hdiff
    have htheta' : |err2| ≤ (1 / 8) * M₂ * dt ^ 2 := htheta
    gcongr
  calc
    _ ≤ (1 / 24) * M₃ * dt ^ 2 + α ^ 2 * ((1 / 8) * M₂ * dt ^ 2) := htri.trans hbound
    _ = (M₃ / 24 + α ^ 2 * M₂ / 8) * dt ^ 2 := by ring

private lemma controlExactSolution_eq_mul_exp (α x τ : ℝ) :
    controlExactSolution α x τ =
      Real.sin (Real.pi * x) * Real.exp (-(α ^ 2 * Real.pi ^ 2) * τ) := by
  rw [controlExactSolution_apply, div_eq_mul_inv, ← Real.exp_neg, neg_mul]

private lemma iteratedDeriv_two_controlExactSolution_space (α x τ : ℝ) :
    iteratedDeriv 2 (fun y ↦ controlExactSolution α y τ) x =
      -(Real.pi ^ 2 * Real.sin (Real.pi * x)) * Real.exp (-(α ^ 2 * Real.pi ^ 2) * τ) := by
  have hfun1 : (fun y ↦ controlExactSolution α y τ) =
      fun y ↦ Real.exp (-(α ^ 2 * Real.pi ^ 2) * τ) * Real.sin (Real.pi * y) := by
    ext y
    rw [controlExactSolution_eq_mul_exp, mul_comm]
  have hd1 : deriv (fun y ↦ controlExactSolution α y τ) =
      fun y ↦ Real.exp (-(α ^ 2 * Real.pi ^ 2) * τ) * Real.pi * Real.cos (Real.pi * y) := by
    ext y
    rw [hfun1]
    have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (Real.pi * z))
        (Real.cos (Real.pi * y) * (Real.pi * 1)) y :=
      (Real.hasDerivAt_sin (Real.pi * y)).comp y ((hasDerivAt_id y).const_mul Real.pi)
    refine (hsin.const_mul (Real.exp (-(α ^ 2 * Real.pi ^ 2) * τ))).deriv.trans ?_
    ring
  have hd2 : deriv (deriv (fun y ↦ controlExactSolution α y τ)) x =
      -(Real.pi ^ 2 * Real.sin (Real.pi * x)) * Real.exp (-(α ^ 2 * Real.pi ^ 2) * τ) := by
    rw [hd1]
    have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (Real.pi * z))
        (-Real.sin (Real.pi * x) * (Real.pi * 1)) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    refine (hcos.const_mul
      (Real.exp (-(α ^ 2 * Real.pi ^ 2) * τ) * Real.pi)).deriv.trans ?_
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]

/-- Concrete specialization of `crankNicolson_truncation_bound` to the Section 5 analytical
control solution `controlExactSolution α` on `[0, 1]`, with explicit derivative bounds
`M₃ = (α ^ 2 * π ^ 2) ^ 3` and `M₂ = α ^ 4 * π ^ 6`. -/
theorem controlExactSolution_crankNicolson_truncation (α : ℝ) {t dt x : ℝ} (ht : 0 ≤ t)
    (hdt : 0 < dt) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(controlExactSolution α x (t + dt) - controlExactSolution α x t) / dt -
        α ^ 2 * NumericalAnalysis.thetaWeight 0
          (iteratedDeriv 2 (fun y ↦ controlExactSolution α y t) x)
          (iteratedDeriv 2 (fun y ↦ controlExactSolution α y (t + dt)) x)| ≤
      ((α ^ 2 * Real.pi ^ 2) ^ 3 / 24 + α ^ 2 * (α ^ 4 * Real.pi ^ 6) / 8) * dt ^ 2 := by
  let c : ℝ := α ^ 2 * Real.pi ^ 2
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have ht_fun : (fun τ ↦ controlExactSolution α x τ) =
      fun τ ↦ Real.sin (Real.pi * x) * Real.exp ((-c) * τ) := by
    ext τ
    exact controlExactSolution_eq_mul_exp α x τ
  have ht_cd : ContDiffOn ℝ 3 (fun τ ↦ controlExactSolution α x τ) (Set.Icc t (t + dt)) := by
    rw [ht_fun]
    exact (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
  have hM₃ : ∀ τ ∈ Set.Icc t (t + dt),
      |iteratedDeriv 3 (fun s ↦ controlExactSolution α x s) τ| ≤ (α ^ 2 * Real.pi ^ 2) ^ 3 := by
    intro τ hτ
    have hτ_nn : 0 ≤ τ := ht.trans hτ.1
    rw [ht_fun, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_of_nonneg hc_nn, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp ((-c) * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_nn) hτ_nn)
    have hsin_le : |Real.sin (Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
    have hc3_nn : 0 ≤ c ^ 3 := pow_nonneg hc_nn 3
    calc
      |Real.sin (Real.pi * x)| * (c ^ 3 * Real.exp ((-c) * τ))
        ≤ 1 * (c ^ 3 * 1) := by gcongr
      _ = (α ^ 2 * Real.pi ^ 2) ^ 3 := by dsimp only [c]; ring
  have hxx_fun : (fun τ ↦ iteratedDeriv 2 (fun y ↦ controlExactSolution α y τ) x) =
      fun τ ↦ (-(Real.pi ^ 2 * Real.sin (Real.pi * x))) * Real.exp ((-c) * τ) := by
    ext τ
    exact iteratedDeriv_two_controlExactSolution_space α x τ
  have hxx_cd : ContDiffOn ℝ 2 (fun τ ↦ iteratedDeriv 2 (fun y ↦ controlExactSolution α y τ) x)
      (Set.Icc t (t + dt)) := by
    rw [hxx_fun]
    exact (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
  have hM₂ : ∀ τ ∈ Set.Icc t (t + dt),
      |iteratedDeriv 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ controlExactSolution α y s) x) τ| ≤
        α ^ 4 * Real.pi ^ 6 := by
    intro τ hτ
    have hτ_nn : 0 ≤ τ := ht.trans hτ.1
    rw [hxx_fun, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul, abs_mul, abs_mul,
      abs_neg, abs_mul, abs_of_nonneg (sq_nonneg Real.pi), abs_pow, abs_neg,
      abs_of_nonneg hc_nn, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp ((-c) * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_nn) hτ_nn)
    have hsin_le : |Real.sin (Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
    have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
    have hpi2_nn : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
    calc
      Real.pi ^ 2 * |Real.sin (Real.pi * x)| * (c ^ 2 * Real.exp ((-c) * τ))
        ≤ Real.pi ^ 2 * 1 * (c ^ 2 * 1) := by gcongr
      _ = α ^ 4 * Real.pi ^ 6 := by dsimp only [c]; ring
  exact crankNicolson_truncation_bound ht hdt hx
    (isHeatDirichletSolution_controlExactSolution α) ht_cd hM₃ hxx_cd hM₂

end SemiDiscretization

/-! ### 2. Section 4 Eq. (7) Difference System, Boundary Elimination, and Eq. (8) Trajectory -/

section TemporalDifferenceSystem

/-- Left-hand side of the Section 4 collocation difference equation Eq. (, lines
374–391) at element `k : Fin N` and local collocation index `i : Fin 6`, evaluated on a full
global spline vector `aNext : Fin (6 * N + 2) → ℝ`. -/
def paperEqSevenLhs {N : ℕ} (dt α h : ℝ) (ξ : Fin 6 → ℝ) (aNext : Fin (6 * N + 2) → ℝ)
    (k : Fin N) (i : Fin 6) : ℝ :=
  (1 / dt) * (∑ m : Fin 8, elemLocalVec aNext k m * (septicBasis h m).eval (ξ i)) -
    (α ^ 2 / (2 * h ^ 2)) *
      (∑ m : Fin 8, elemLocalVec aNext k m * (septicBasisSecondDeriv h m).eval (ξ i))

/-- Definitional expansion of `paperEqSevenLhs`. -/
theorem paperEqSevenLhs_def {N : ℕ} (dt α h : ℝ) (ξ : Fin 6 → ℝ) (aNext : Fin (6 * N + 2) → ℝ) :
    paperEqSevenLhs dt α h ξ aNext = fun k i ↦
      (1 / dt) * (∑ m : Fin 8, elemLocalVec aNext k m * (septicBasis h m).eval (ξ i)) -
        (α ^ 2 / (2 * h ^ 2)) *
          (∑ m : Fin 8, elemLocalVec aNext k m * (septicBasisSecondDeriv h m).eval (ξ i)) := rfl

/-- Pointwise evaluation of `paperEqSevenLhs`. -/
@[simp, grind =]
theorem paperEqSevenLhs_apply {N : ℕ} (dt α h : ℝ) (ξ : Fin 6 → ℝ) (aNext : Fin (6 * N + 2) → ℝ)
    (k : Fin N) (i : Fin 6) :
    paperEqSevenLhs dt α h ξ aNext k i =
      (1 / dt) * (∑ m : Fin 8, elemLocalVec aNext k m * (septicBasis h m).eval (ξ i)) -
        (α ^ 2 / (2 * h ^ 2)) *
          (∑ m : Fin 8, elemLocalVec aNext k m * (septicBasisSecondDeriv h m).eval (ξ i)) := rfl

/-- Right-hand side of the Section 4 collocation difference equation Eq. (, lines
392–408) at element `k : Fin N` and local collocation index `i : Fin 6`, evaluated on a full
global spline vector `aPrev : Fin (6 * N + 2) → ℝ`. -/
def paperEqSevenRhs {N : ℕ} (dt α h : ℝ) (ξ : Fin 6 → ℝ) (aPrev : Fin (6 * N + 2) → ℝ)
    (k : Fin N) (i : Fin 6) : ℝ :=
  (1 / dt) * (∑ m : Fin 8, elemLocalVec aPrev k m * (septicBasis h m).eval (ξ i)) +
    (α ^ 2 / (2 * h ^ 2)) *
      (∑ m : Fin 8, elemLocalVec aPrev k m * (septicBasisSecondDeriv h m).eval (ξ i))

/-- Definitional expansion of `paperEqSevenRhs`. -/
theorem paperEqSevenRhs_def {N : ℕ} (dt α h : ℝ) (ξ : Fin 6 → ℝ) (aPrev : Fin (6 * N + 2) → ℝ) :
    paperEqSevenRhs dt α h ξ aPrev = fun k i ↦
      (1 / dt) * (∑ m : Fin 8, elemLocalVec aPrev k m * (septicBasis h m).eval (ξ i)) +
        (α ^ 2 / (2 * h ^ 2)) *
          (∑ m : Fin 8, elemLocalVec aPrev k m * (septicBasisSecondDeriv h m).eval (ξ i)) := rfl

/-- Pointwise evaluation of `paperEqSevenRhs`. -/
@[simp, grind =]
theorem paperEqSevenRhs_apply {N : ℕ} (dt α h : ℝ) (ξ : Fin 6 → ℝ) (aPrev : Fin (6 * N + 2) → ℝ)
    (k : Fin N) (i : Fin 6) :
    paperEqSevenRhs dt α h ξ aPrev k i =
      (1 / dt) * (∑ m : Fin 8, elemLocalVec aPrev k m * (septicBasis h m).eval (ξ i)) +
        (α ^ 2 / (2 * h ^ 2)) *
          (∑ m : Fin 8, elemLocalVec aPrev k m * (septicBasisSecondDeriv h m).eval (ξ i)) := rfl

/-- Full Section 4 Eq. Crank–Nicolson collocation difference system relating two
consecutive full global spline coefficient vectors `aPrev` and `aNext` across all `6 * N`
collocation points `(k, i) : Fin N × Fin 6`. -/
def IsPaperEqSevenStep (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ)
    (aPrev aNext : Fin (6 * N + 2) → ℝ) : Prop :=
  ∀ (k : Fin N) (i : Fin 6),
    paperEqSevenLhs dt α h ξ aNext k i = paperEqSevenRhs dt α h ξ aPrev k i

/-- Definitional expansion of `IsPaperEqSevenStep`. -/
theorem isPaperEqSevenStep_def (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ)
    (aPrev aNext : Fin (6 * N + 2) → ℝ) :
    IsPaperEqSevenStep N dt α h ξ aPrev aNext =
      (∀ (k : Fin N) (i : Fin 6),
        paperEqSevenLhs dt α h ξ aNext k i = paperEqSevenRhs dt α h ξ aPrev k i) := rfl

/-- Characterization of `IsPaperEqSevenStep`. -/
@[simp, grind =]
theorem isPaperEqSevenStep_iff (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ)
    (aPrev aNext : Fin (6 * N + 2) → ℝ) :
    IsPaperEqSevenStep N dt α h ξ aPrev aNext ↔
      ∀ (k : Fin N) (i : Fin 6),
        paperEqSevenLhs dt α h ξ aNext k i = paperEqSevenRhs dt α h ξ aPrev k i := Iff.rfl

/-- Exact equivalence between the Section 4 coefficient difference system `IsPaperEqSevenStep` and
pointwise Crank–Nicolson semi-discretization `crankNicolsonSemiDiscrete` of the global $C^1$
septic Hermite splines `uPrev` and `uNext` at all `6 * N` interior collocation points
`collocPoint x_l x_r N k ξ i`. -/
theorem isPaperEqSevenStep_iff_crankNicolson_spline {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ}
    (hN : 0 < N) (dt α : ℝ) {ξ : Fin 6 → ℝ} (hξ : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1)
    (aPrev aNext : Fin (6 * N + 2) → ℝ) :
    IsPaperEqSevenStep N dt α (meshStep x_l x_r N) ξ aPrev aNext ↔
      let uPrev := septicSpline x_l x_r hN aPrev
      let uNext := septicSpline x_l x_r hN aNext
      ∀ (k : Fin N) (i : Fin 6),
        crankNicolsonSemiDiscrete dt α
          (uPrev (collocPoint x_l x_r N k ξ i))
          (uNext (collocPoint x_l x_r N k ξ i))
          (iteratedDeriv 2 uPrev (collocPoint x_l x_r N k ξ i))
          (iteratedDeriv 2 uNext (collocPoint x_l x_r N k ξ i)) := by
  dsimp only
  have hh_ne : meshStep x_l x_r N ≠ 0 := meshStep_ne_zero hxr.ne hN
  have hh2_ne : (meshStep x_l x_r N) ^ 2 ≠ 0 := pow_ne_zero 2 hh_ne
  rw [isPaperEqSevenStep_iff]
  refine forall₂_congr fun k i ↦ ?_
  have hevPrev := paperEqFive_eval hxr hN aPrev k ξ (Set.Ioo_subset_Icc_self (hξ i))
  have hevNext := paperEqFive_eval hxr hN aNext k ξ (Set.Ioo_subset_Icc_self (hξ i))
  have hd2Prev := paperEqFive_spline_iteratedDeriv hxr hN aPrev k ξ (hξ i)
  have hd2Next := paperEqFive_spline_iteratedDeriv hxr hN aNext k ξ (hξ i)
  rw [paperEqSevenLhs_apply, paperEqSevenRhs_apply, ← hevPrev, ← hevNext, ← hd2Prev, ← hd2Next,
    crankNicolsonSemiDiscrete_iff]
  have hcancel : ∀ uxx : ℝ,
      α ^ 2 / (2 * (meshStep x_l x_r N) ^ 2) * ((meshStep x_l x_r N) ^ 2 * uxx) =
        α ^ 2 * uxx / 2 := fun uxx ↦ by
    field_simp [hh2_ne]
  rw [hcancel, hcancel, one_div_mul_eq_div, one_div_mul_eq_div]

/-- Exact equivalence between the reduced homogeneous-Dirichlet matrix step
Eq. (, `L cNext = R cPrev`) and the full collocation difference system
`IsPaperEqSevenStep` evaluated on zero-padded Dirichlet vectors `padDirichletDofs N cPrev` and
`padDirichletDofs N cNext`. -/
theorem eq_eight_iff_eq_seven_of_dirichlet (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ)
    (cPrev cNext : Fin (6 * N) → ℝ) :
    (cnLeftMatrix N dt α h ξ).mulVec cNext = (cnRightMatrix N dt α h ξ).mulVec cPrev ↔
      IsPaperEqSevenStep N dt α h ξ
        (padDirichletDofs N cPrev) (padDirichletDofs N cNext) := by
  rw [isPaperEqSevenStep_iff, funext_iff]
  constructor
  · intro hvec k i
    have hr := hvec (collocRowEquiv (k, i))
    rw [cnLeftMatrix_mulVec_apply, cnRightMatrix_mulVec_apply, collocMatrix_mulVec_apply,
      collocMatrix_mulVec_apply, collocScaledSecondDerivMatrix_mulVec_apply,
      collocScaledSecondDerivMatrix_mulVec_apply] at hr
    simpa only [paperEqSevenLhs_apply, paperEqSevenRhs_apply, elemLocalVec_apply] using hr
  · intro hstep r
    let p := collocRowEquiv.symm r
    have hr_eq : r = collocRowEquiv p := (Equiv.apply_symm_apply collocRowEquiv r).symm
    rw [hr_eq, cnLeftMatrix_mulVec_apply, cnRightMatrix_mulVec_apply, collocMatrix_mulVec_apply,
      collocMatrix_mulVec_apply, collocScaledSecondDerivMatrix_mulVec_apply,
      collocScaledSecondDerivMatrix_mulVec_apply]
    simpa only [paperEqSevenLhs_apply, paperEqSevenRhs_apply, elemLocalVec_apply] using
      hstep p.1 p.2

/-- Endpoint Dirichlet boundary-coefficient elimination for `septicSpline`, connecting global
boundary vanishing `u(x_l) = u(x_r) = 0` to `repaired_boundary_elimination_at_endpoints` from
`Papers/arxiv_2312_05042/Errata.lean`. -/
theorem boundary_elimination_of_septicSpline_dirichlet {x_l x_r : ℝ} (hxr : x_l < x_r)
    {N : ℕ} (hN : 0 < N) {a : Fin (6 * N + 2) → ℝ}
    (hbc : septicSpline x_l x_r hN a x_l = 0 ∧ septicSpline x_l x_r hN a x_r = 0) :
    a 0 = 0 ∧ a ⟨6 * N, by omega⟩ = 0 := by
  have hmemL : x_l ∈ elemCell x_l x_r N ⟨0, hN⟩ := by
    rw [mem_elemCell_iff, meshNode_zero, meshNode_succ, meshNode_zero]
    exact ⟨le_rfl, by linarith [meshStep_pos hxr hN]⟩
  have hmemR : x_r ∈ elemCell x_l x_r N ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
    rw [mem_elemCell_iff]
    have hlast : meshNode x_l x_r N ((N - 1) + 1) = x_r := by
      rw [Nat.sub_add_cancel hN, meshNode_last x_l x_r hN]
    rw [hlast]
    have hsucc := meshNode_succ x_l x_r N (N - 1)
    rw [hlast] at hsucc
    exact ⟨by linarith [meshStep_pos hxr hN], le_rfl⟩
  have hsumL : ∑ m : Fin 8, elemLocalVec a ⟨0, hN⟩ m * (septicBasis (meshStep x_l x_r N) m).eval 0 =
      0 := by
    have h1 := hbc.1
    rw [septicSpline_eqOn_elemCell hxr hN a ⟨0, hN⟩ hmemL, elemEval_def] at h1
    have hloc : localCoord x_l x_r N ⟨0, hN⟩ x_l = 0 := by
      simpa only [meshNode_zero] using localCoord_left x_l x_r N ⟨0, hN⟩
    rwa [hloc] at h1
  have hsumR : ∑ m : Fin 8,
      elemLocalVec a ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ m *
        (septicBasis (meshStep x_l x_r N) m).eval 1 = 0 := by
    have h2 := hbc.2
    rw [septicSpline_eqOn_elemCell hxr hN a ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ hmemR,
      elemEval_def] at h2
    have hlast : meshNode x_l x_r N ((N - 1) + 1) = x_r := by
      rw [Nat.sub_add_cancel hN, meshNode_last x_l x_r hN]
    have hloc : localCoord x_l x_r N ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ x_r = 1 := by
      simpa only [hlast] using
        localCoord_right hxr.ne (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N)
    rwa [hloc] at h2
  have helim := repaired_boundary_elimination_at_endpoints (meshStep x_l x_r N)
    (elemLocalVec a ⟨0, hN⟩) (elemLocalVec a ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) hsumL hsumR
  simpa only [elemLocalVec_apply, elemDofIndex_zero_zero hN, elemDofIndex_last_six hN] using helim

/-- Boundary elimination and reduction from the full Eq. difference equations under
homogeneous Dirichlet boundary conditions at `x_l, x_r` to unique reduced vectors solving the
$6N \times 6N$ Crank–Nicolson system Eq. (, $\mathbf{L}\mathbf{a}^{n+1} =
\mathbf{R}\mathbf{a}^n$). -/
theorem exists_eq_eight_of_eq_seven_dirichlet {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ}
    (hN : 0 < N) (dt α : ℝ) (ξ : Fin 6 → ℝ) {aPrev aNext : Fin (6 * N + 2) → ℝ}
    (hbcPrev : septicSpline x_l x_r hN aPrev x_l = 0 ∧ septicSpline x_l x_r hN aPrev x_r = 0)
    (hbcNext : septicSpline x_l x_r hN aNext x_l = 0 ∧ septicSpline x_l x_r hN aNext x_r = 0)
    (hstep : IsPaperEqSevenStep N dt α (meshStep x_l x_r N) ξ aPrev aNext) :
    (aPrev 0 = 0 ∧ aPrev ⟨6 * N, by omega⟩ = 0) ∧
    (aNext 0 = 0 ∧ aNext ⟨6 * N, by omega⟩ = 0) ∧
    ∃! p : (Fin (6 * N) → ℝ) × (Fin (6 * N) → ℝ),
      padDirichletDofs N p.1 = aPrev ∧
      padDirichletDofs N p.2 = aNext ∧
      (cnLeftMatrix N dt α (meshStep x_l x_r N) ξ).mulVec p.2 =
        (cnRightMatrix N dt α (meshStep x_l x_r N) ξ).mulVec p.1 := by
  have helimPrev := boundary_elimination_of_septicSpline_dirichlet hxr hN hbcPrev
  have helimNext := boundary_elimination_of_septicSpline_dirichlet hxr hN hbcNext
  obtain ⟨cPrev, hcPrev⟩ := exists_padDirichletDofs_eq hN helimPrev.1 helimPrev.2
  obtain ⟨cNext, hcNext⟩ := exists_padDirichletDofs_eq hN helimNext.1 helimNext.2
  have h8 :
      (cnLeftMatrix N dt α (meshStep x_l x_r N) ξ).mulVec cNext =
        (cnRightMatrix N dt α (meshStep x_l x_r N) ξ).mulVec cPrev := by
    rw [eq_eight_iff_eq_seven_of_dirichlet, hcPrev, hcNext]
    exact hstep
  refine ⟨helimPrev, helimNext, ⟨(cPrev, cNext), ⟨hcPrev, hcNext, h8⟩, ?_⟩⟩
  rintro ⟨c1, c2⟩ ⟨hc1, hc2, _⟩
  ext j
  · exact congrFun (padDirichletDofs_injective N (hc1.trans hcPrev.symm)) j
  · exact congrFun (padDirichletDofs_injective N (hc2.trans hcNext.symm)) j

/-- Single Crank–Nicolson time step $\mathbf{a}^{n+1} = \mathbf{L}^{-1}\mathbf{R}\mathbf{a}^n$ for
SHCM-L (`shcmLegendreNodes`). -/
def shcmLegendreStep (N : ℕ) (dt α h : ℝ) (c : Fin (6 * N) → ℝ) : Fin (6 * N) → ℝ :=
  (cnLeftMatrix N dt α h shcmLegendreNodes)⁻¹.mulVec
    ((cnRightMatrix N dt α h shcmLegendreNodes).mulVec c)

/-- Definitional expansion of `shcmLegendreStep`. -/
theorem shcmLegendreStep_def (N : ℕ) (dt α h : ℝ) (c : Fin (6 * N) → ℝ) :
    shcmLegendreStep N dt α h c =
      (cnLeftMatrix N dt α h shcmLegendreNodes)⁻¹.mulVec
        ((cnRightMatrix N dt α h shcmLegendreNodes).mulVec c) := rfl

/-- For `0 < dt` and `h ≠ 0`, `shcmLegendreStep N dt α h c` satisfies Eq.:
`L *ᵥ shcmLegendreStep N dt α h c = R *ᵥ c`. -/
theorem cnLeftMatrix_mulVec_shcmLegendreStep (N : ℕ) {dt α h : ℝ} (hdt : 0 < dt) (hh : h ≠ 0)
    (c : Fin (6 * N) → ℝ) :
    (cnLeftMatrix N dt α h shcmLegendreNodes).mulVec (shcmLegendreStep N dt α h c) =
      (cnRightMatrix N dt α h shcmLegendreNodes).mulVec c := by
  have hunit : IsUnit (cnLeftMatrix N dt α h shcmLegendreNodes) := by
    rw [shcmLegendreNodes_def]
    exact isUnit_cnLeftMatrix_gaussLegendre N hdt hh
  have hdet : IsUnit (cnLeftMatrix N dt α h shcmLegendreNodes).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [shcmLegendreStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Recursive SHCM-L Crank–Nicolson trajectory $n \mapsto \mathbf{a}^n$ starting from an initial
reduced Dirichlet vector `c0 : Fin (6 * N) → ℝ`. -/
def shcmLegendreTrajectory (N : ℕ) (dt α h : ℝ) (c0 : Fin (6 * N) → ℝ) :
    ℕ → (Fin (6 * N) → ℝ)
  | 0 => c0
  | n + 1 => shcmLegendreStep N dt α h (shcmLegendreTrajectory N dt α h c0 n)

/-- Base value of `shcmLegendreTrajectory` at `n = 0`. -/
@[simp, grind =]
theorem shcmLegendreTrajectory_zero (N : ℕ) (dt α h : ℝ) (c0 : Fin (6 * N) → ℝ) :
    shcmLegendreTrajectory N dt α h c0 0 = c0 := rfl

/-- Recursive step relation for `shcmLegendreTrajectory` at `n + 1`. -/
@[simp, grind =]
theorem shcmLegendreTrajectory_succ (N : ℕ) (dt α h : ℝ) (c0 : Fin (6 * N) → ℝ) (n : ℕ) :
    shcmLegendreTrajectory N dt α h c0 (n + 1) =
      shcmLegendreStep N dt α h (shcmLegendreTrajectory N dt α h c0 n) := rfl

/-- Well-posedness summary for `shcmLegendreTrajectory`: for every `0 < dt` and `h ≠ 0`, the
trajectory uniquely solves the 13-banded Eq. system
$\mathbf{L}\mathbf{a}^{n+1} = \mathbf{R}\mathbf{a}^n$ at every time step and satisfies
unconditional discrete weighted $L^2$ contraction
`collocWeightedNormSq N (W *ᵥ c n) ≤ collocWeightedNormSq N (W *ᵥ c0)`. -/
theorem shcmLegendreTrajectory_eq_eight (N : ℕ) {dt α h : ℝ} (hdt : 0 < dt) (hh : h ≠ 0)
    (c0 : Fin (6 * N) → ℝ) :
    let L := cnLeftMatrix N dt α h shcmLegendreNodes
    let R := cnRightMatrix N dt α h shcmLegendreNodes
    let W := collocMatrix N h shcmLegendreNodes
    let c := shcmLegendreTrajectory N dt α h c0
    (∀ n, L.mulVec (c (n + 1)) = R.mulVec (c n)) ∧
    (∀ n d, L.mulVec d = R.mulVec (c n) → d = c (n + 1)) ∧
    (∀ {r col : Fin (6 * N)}, 6 < Nat.dist r.val col.val → L r col = 0 ∧ R r col = 0) ∧
    (∀ n, collocWeightedNormSq N (W.mulVec (c n)) ≤
      collocWeightedNormSq N (W.mulVec c0)) := by
  dsimp only
  have hstep : ∀ n, (cnLeftMatrix N dt α h shcmLegendreNodes).mulVec
        (shcmLegendreTrajectory N dt α h c0 (n + 1)) =
      (cnRightMatrix N dt α h shcmLegendreNodes).mulVec
        (shcmLegendreTrajectory N dt α h c0 n) := fun n ↦ by
    rw [shcmLegendreTrajectory_succ]
    exact cnLeftMatrix_mulVec_shcmLegendreStep N hdt hh _
  have hunit : IsUnit (cnLeftMatrix N dt α h shcmLegendreNodes) := by
    rw [shcmLegendreNodes_def]
    exact isUnit_cnLeftMatrix_gaussLegendre N hdt hh
  have hinj : Function.Injective (cnLeftMatrix N dt α h shcmLegendreNodes).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  refine ⟨hstep, fun n d hd ↦ hinj (hd.trans (hstep n).symm), fun hdist ↦
    ⟨cnLeftMatrix_eq_zero_of_dist_gt N dt α h shcmLegendreNodes hdist,
     cnRightMatrix_eq_zero_of_dist_gt N dt α h shcmLegendreNodes hdist⟩, fun n ↦ ?_⟩
  rw [shcmLegendreNodes_def]
  exact crankNicolson_gaussLegendre_l2_contraction_iter hdt _ n
    fun k _ ↦ by simpa only [← shcmLegendreNodes_def] using hstep k

end TemporalDifferenceSystem

/-! ### 3. Subsection 4.1 Initial State System Eq. (9) ($\mathbf{W}\mathbf{a}^0 = \mathbf{b}$) -/

section InitialStateSystem

/-- Initial-state collocation right-hand side vector $\mathbf{b}$ in Eq. (,
Subsection 4.1, lines 469 and 525–528), evaluating the initial datum `f` at all `6 * N` interior
collocation points `(k, i)`. -/
def paperInitialRhs (x_l x_r : ℝ) (N : ℕ) (f : ℝ → ℝ) (ξ : Fin 6 → ℝ) : Fin (6 * N) → ℝ :=
  fun r ↦ let p := collocRowEquiv.symm r; f (collocPoint x_l x_r N p.1 ξ p.2)

/-- Definitional expansion of `paperInitialRhs`. -/
theorem paperInitialRhs_def (x_l x_r : ℝ) (N : ℕ) (f : ℝ → ℝ) (ξ : Fin 6 → ℝ) :
    paperInitialRhs x_l x_r N f ξ =
      fun r ↦ let p := collocRowEquiv.symm r; f (collocPoint x_l x_r N p.1 ξ p.2) := rfl

/-- Pointwise evaluation of `paperInitialRhs`. -/
@[simp, grind =]
theorem paperInitialRhs_apply (x_l x_r : ℝ) (N : ℕ) (f : ℝ → ℝ) (ξ : Fin 6 → ℝ)
    (r : Fin (6 * N)) :
    paperInitialRhs x_l x_r N f ξ r =
      f (collocPoint x_l x_r N (collocRowEquiv.symm r).1 ξ (collocRowEquiv.symm r).2) := rfl

/-- Evaluation of `paperInitialRhs` at row `collocRowEquiv (k, i)`. -/
theorem paperInitialRhs_collocRowEquiv (x_l x_r : ℝ) (N : ℕ) (f : ℝ → ℝ) (ξ : Fin 6 → ℝ)
    (k : Fin N) (i : Fin 6) :
    paperInitialRhs x_l x_r N f ξ (collocRowEquiv (k, i)) =
      f (collocPoint x_l x_r N k ξ i) := by
  simp

/-- First-block structure of $\mathbf{W}$ (`collocMatrix`, Subsection 4.1, lines 473–486): on
element `0` and reduced columns `j.val < 6 * N - 1`, entries equal $H_{j+2}(\xi_i)$ for `j < 7`
and `0` otherwise. -/
theorem collocMatrix_zero_elem_eq {N : ℕ} (hN : 0 < N) (h : ℝ) (ξ : Fin 6 → ℝ) (i : Fin 6)
    {j : Fin (6 * N)} (hj : j.val < 6 * N - 1) :
    collocMatrix N h ξ (collocRowEquiv (⟨0, hN⟩, i)) j =
      if hlt : j.val < 7 then (septicBasis h ⟨j.val + 1, by omega⟩).eval (ξ i) else 0 := by
  rw [collocMatrix_apply, Equiv.symm_apply_apply]
  dsimp only
  have hdir : dirichletToFull j = ⟨j.val + 1, by omega⟩ := by
    rw [dirichletToFull_def, ite_eq_left hj]
  split_ifs with hlt
  · let m₀ : Fin 8 := ⟨j.val + 1, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · have heq : elemDofIndex ⟨0, hN⟩ m₀ = dirichletToFull j := by
        ext
        simp [m₀, hdir]
      rw [ite_eq_left heq]
    · intro m _ hm
      have hne : elemDofIndex ⟨0, hN⟩ m ≠ dirichletToFull j := by
        intro heq
        apply hm
        have hval := congrArg Fin.val heq
        rw [elemDofIndex_val, hdir] at hval
        ext
        simpa [m₀] using hval
      rw [ite_eq_right hne]
    · simp
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : elemDofIndex ⟨0, hN⟩ m ≠ dirichletToFull j := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [elemDofIndex_val, hdir] at hval
      dsimp only at hval
      have hm : m.val < 8 := m.isLt
      omega
    rw [ite_eq_right hne]

/-- Block-band structure of $\mathbf{W}$ (`collocMatrix`, Subsection 4.1, lines 473–512): on any
element `k : Fin N` and reduced columns `j.val < 6 * N - 1`, the entry equals
$H_{j + 2 - 6k}(\xi_i)$ on the active 8-column band `6 * k ≤ j + 1 ≤ 6 * k + 7` and `0` elsewhere
(in particular reproducing the interior blocks on `0 < k.val`, `k.val + 1 < N`). -/
theorem collocMatrix_elem_eq_of_lt {N : ℕ} (h : ℝ) (ξ : Fin 6 → ℝ) (k : Fin N) (i : Fin 6)
    {j : Fin (6 * N)} (hj : j.val < 6 * N - 1) :
    collocMatrix N h ξ (collocRowEquiv (k, i)) j =
      if hband : 6 * k.val ≤ j.val + 1 ∧ j.val + 1 ≤ 6 * k.val + 7 then
        (septicBasis h ⟨j.val + 1 - 6 * k.val, by omega⟩).eval (ξ i)
      else 0 := by
  rw [collocMatrix_apply, Equiv.symm_apply_apply]
  dsimp only
  have hdir : dirichletToFull j = ⟨j.val + 1, by omega⟩ := by
    rw [dirichletToFull_def, ite_eq_left hj]
  split_ifs with hband
  · let m₀ : Fin 8 := ⟨j.val + 1 - 6 * k.val, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · have heq : elemDofIndex k m₀ = dirichletToFull j := by
        ext
        simp only [elemDofIndex_val, hdir]
        dsimp only [m₀]
        omega
      rw [ite_eq_left heq]
    · intro m _ hm
      have hne : elemDofIndex k m ≠ dirichletToFull j := by
        intro heq
        apply hm
        have hval := congrArg Fin.val heq
        rw [elemDofIndex_val, hdir] at hval
        dsimp only at hval
        have hm_lt : m.val < 8 := m.isLt
        ext
        change m.val = j.val + 1 - 6 * k.val
        omega
      rw [ite_eq_right hne]
    · simp
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : elemDofIndex k m ≠ dirichletToFull j := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [elemDofIndex_val, hdir] at hval
      dsimp only at hval
      have hm_lt : m.val < 8 := m.isLt
      omega
    rw [ite_eq_right hne]

/-- Last-block last-column entry of $\mathbf{W}$ (`collocMatrix`, Subsection 4.1, lines 501–512):
on element `N - 1` and last column `6 * N - 1`, the entry equals $H_8(\xi_i)$ while skipping
$H_7(\xi_i)$. -/
theorem collocMatrix_last_elem_last_col {N : ℕ} (hN : 0 < N) (h : ℝ) (ξ : Fin 6 → ℝ) (i : Fin 6) :
    collocMatrix N h ξ (collocRowEquiv (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩, i))
        ⟨6 * N - 1, by omega⟩ =
      (septicBasis h 7).eval (ξ i) := by
  rw [collocMatrix_apply, Equiv.symm_apply_apply]
  dsimp only
  have hdir : dirichletToFull (N := N) ⟨6 * N - 1, by omega⟩ = ⟨6 * N + 1, by omega⟩ := by
    rw [dirichletToFull_def, ite_eq_right (by dsimp only; exact Nat.lt_irrefl _)]
  rw [Finset.sum_eq_single (7 : Fin 8)]
  · have heq : elemDofIndex ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ 7 =
        dirichletToFull (N := N) ⟨6 * N - 1, by omega⟩ := by
      ext
      rw [elemDofIndex_val, hdir]
      dsimp only
      omega
    rw [ite_eq_left heq]
  · intro m _ hm
    have hne : elemDofIndex ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ m ≠
        dirichletToFull (N := N) ⟨6 * N - 1, by omega⟩ := by
      intro heq
      apply hm
      have hval := congrArg Fin.val heq
      rw [elemDofIndex_val, hdir] at hval
      dsimp only at hval
      have hm_lt : m.val < 8 := m.isLt
      ext
      change m.val = 7
      omega
    rw [ite_eq_right hne]
  · simp

/-- Equivalence between the Subsection 4.1 matrix system Eq. (,
$\mathbf{W}\mathbf{a}^0 = \mathbf{b}$) and pointwise collocation interpolation of the initial
datum `f` at all `6 * N` points `collocPoint x_l x_r N k ξ i`. -/
theorem eq_nine_iff_initial_colloc {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (f : ℝ → ℝ) {ξ : Fin 6 → ℝ} (hξ : ∀ i, ξ i ∈ Set.Icc (0 : ℝ) 1) (c0 : Fin (6 * N) → ℝ) :
    (collocMatrix N (meshStep x_l x_r N) ξ).mulVec c0 = paperInitialRhs x_l x_r N f ξ ↔
      ∀ (k : Fin N) (i : Fin 6),
        septicSpline x_l x_r hN (padDirichletDofs N c0) (collocPoint x_l x_r N k ξ i) =
          f (collocPoint x_l x_r N k ξ i) := by
  rw [funext_iff]
  constructor
  · intro hvec k i
    have hr := hvec (collocRowEquiv (k, i))
    rw [collocMatrix_mulVec_eq_septicSpline hxr hN ξ c0 k (hξ i),
      paperInitialRhs_collocRowEquiv, ← collocPoint_def] at hr
    exact hr
  · intro hcolloc r
    let p := collocRowEquiv.symm r
    have hr_eq : r = collocRowEquiv p := (Equiv.apply_symm_apply collocRowEquiv r).symm
    rw [hr_eq, collocMatrix_mulVec_eq_septicSpline hxr hN ξ c0 p.1 (hξ p.2),
      paperInitialRhs_collocRowEquiv, ← collocPoint_def]
    exact hcolloc p.1 p.2

/-- Unique solvability of the Subsection 4.1 initial-state matrix equation Eq.
for the 6-point Gauss–Legendre collocation nodes `shcmLegendreNodes` (SHCM-L). -/
theorem existsUnique_initialState_legendre {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (f : ℝ → ℝ) :
    ∃! c0 : Fin (6 * N) → ℝ,
      (collocMatrix N (meshStep x_l x_r N) shcmLegendreNodes).mulVec c0 =
        paperInitialRhs x_l x_r N f shcmLegendreNodes :=
  existsUnique_collocMatrix_mulVec N (meshStep_ne_zero hxr.ne hN)
    injective_shcmLegendreNodes shcmLegendreNodes_mem_Ioo _

/-- Unique solvability of the Subsection 4.1 initial-state matrix equation Eq.
for the 6-point shifted Chebyshev collocation nodes `shcmChebyshevNodes` (SHCM-C). -/
theorem existsUnique_initialState_chebyshev {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (f : ℝ → ℝ) :
    ∃! c0 : Fin (6 * N) → ℝ,
      (collocMatrix N (meshStep x_l x_r N) shcmChebyshevNodes).mulVec c0 =
        paperInitialRhs x_l x_r N f shcmChebyshevNodes :=
  existsUnique_collocMatrix_mulVec N (meshStep_ne_zero hxr.ne hN)
    injective_shcmChebyshevNodes shcmChebyshevNodes_mem_Ioo _

/-- Canonical initial reduced degree-of-freedom vector
$\mathbf{a}^0 = \mathbf{W}^{-1} \mathbf{b}$ solving Eq.. -/
def shcmInitialDofs (x_l x_r : ℝ) (N : ℕ) (f : ℝ → ℝ) (ξ : Fin 6 → ℝ) : Fin (6 * N) → ℝ :=
  (collocMatrix N (meshStep x_l x_r N) ξ)⁻¹.mulVec (paperInitialRhs x_l x_r N f ξ)

/-- Definitional expansion of `shcmInitialDofs`. -/
theorem shcmInitialDofs_def (x_l x_r : ℝ) (N : ℕ) (f : ℝ → ℝ) (ξ : Fin 6 → ℝ) :
    shcmInitialDofs x_l x_r N f ξ =
      (collocMatrix N (meshStep x_l x_r N) ξ)⁻¹.mulVec (paperInitialRhs x_l x_r N f ξ) := rfl

/-- For `x_l < x_r`, `0 < N`, and any injective node family `ξ : Fin 6 → (0, 1)`, `shcmInitialDofs`
solves Eq.: `W *ᵥ shcmInitialDofs = paperInitialRhs`. -/
theorem collocMatrix_mulVec_shcmInitialDofs {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (f : ℝ → ℝ) {ξ : Fin 6 → ℝ} (hξ_inj : Function.Injective ξ)
    (hξ_Ioo : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    (collocMatrix N (meshStep x_l x_r N) ξ).mulVec (shcmInitialDofs x_l x_r N f ξ) =
      paperInitialRhs x_l x_r N f ξ := by
  have hunit := isUnit_collocMatrix (N := N) (meshStep_ne_zero hxr.ne hN) hξ_inj hξ_Ioo
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [shcmInitialDofs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- The global septic Hermite spline built from `shcmInitialDofs x_l x_r N f ξ` interpolates `f`
at every collocation point `collocPoint x_l x_r N k ξ i` and satisfies homogeneous Dirichlet
boundary conditions at `x_l` and `x_r`. -/
theorem septicSpline_shcmInitialDofs_colloc {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (f : ℝ → ℝ) {ξ : Fin 6 → ℝ} (hξ_inj : Function.Injective ξ)
    (hξ_Ioo : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (k : Fin N) (i : Fin 6),
      septicSpline x_l x_r hN (padDirichletDofs N (shcmInitialDofs x_l x_r N f ξ))
          (collocPoint x_l x_r N k ξ i) =
        f (collocPoint x_l x_r N k ξ i)) ∧
    septicSpline x_l x_r hN (padDirichletDofs N (shcmInitialDofs x_l x_r N f ξ)) x_l = 0 ∧
    septicSpline x_l x_r hN (padDirichletDofs N (shcmInitialDofs x_l x_r N f ξ)) x_r = 0 :=
  ⟨(eq_nine_iff_initial_colloc hxr hN f (fun i ↦ Set.Ioo_subset_Icc_self (hξ_Ioo i)) _).mp
      (collocMatrix_mulVec_shcmInitialDofs hxr hN f hξ_inj hξ_Ioo),
   septicSpline_padDirichletDofs_left hxr hN _,
   septicSpline_padDirichletDofs_right hxr hN _⟩

end InitialStateSystem

/-! ### 4. Section 5 Control Problem Instantiation & Concrete Witness -/

section ControlInstantiation

/-- Initial reduced degree-of-freedom vector for the Section 5 analytical control problem on
`[0, 1]` with initial condition `controlInitialCond` ($f(x) = \sin(\pi x)$). -/
def shcmControlInitialDofs (N : ℕ) (ξ : Fin 6 → ℝ) : Fin (6 * N) → ℝ :=
  shcmInitialDofs 0 1 N controlInitialCond ξ

/-- Definitional expansion of `shcmControlInitialDofs`. -/
theorem shcmControlInitialDofs_def (N : ℕ) (ξ : Fin 6 → ℝ) :
    shcmControlInitialDofs N ξ = shcmInitialDofs 0 1 N controlInitialCond ξ := rfl

/-- End-to-end SHCM-L Crank–Nicolson discrete trajectory for the Section 5 control problem on
`[0, 1]` with thermal diffusivity `α`, `N` spatial elements, and time step `dt`. -/
def shcmControlTrajectory (α : ℝ) (N : ℕ) (dt : ℝ) : ℕ → (Fin (6 * N) → ℝ) :=
  shcmLegendreTrajectory N dt α (meshStep 0 1 N) (shcmControlInitialDofs N shcmLegendreNodes)

/-- Definitional expansion of `shcmControlTrajectory`. -/
theorem shcmControlTrajectory_def (α : ℝ) (N : ℕ) (dt : ℝ) :
    shcmControlTrajectory α N dt =
      shcmLegendreTrajectory N dt α (meshStep 0 1 N)
        (shcmControlInitialDofs N shcmLegendreNodes) := rfl

/-- End-to-end well-posedness, stability, and discrete nodal error-norm equivalence for the
Section 5 control problem trajectory `shcmControlTrajectory α N dt` for all `0 < N`, `0 < dt`,
and `α : ℝ`. -/
theorem shcmControlTrajectory_wellPosed (α : ℝ) {N : ℕ} (hN : 0 < N) {dt : ℝ} (hdt : 0 < dt) :
    let h := meshStep 0 1 N
    let L := cnLeftMatrix N dt α h shcmLegendreNodes
    let R := cnRightMatrix N dt α h shcmLegendreNodes
    let W := collocMatrix N h shcmLegendreNodes
    let c := shcmControlTrajectory α N dt
    ((∀ (k : Fin N) (i : Fin 6),
        septicSpline 0 1 hN (padDirichletDofs N (c 0))
            (collocPoint 0 1 N k shcmLegendreNodes i) =
          controlInitialCond (collocPoint 0 1 N k shcmLegendreNodes i)) ∧
      septicSpline 0 1 hN (padDirichletDofs N (c 0)) 0 = 0 ∧
      septicSpline 0 1 hN (padDirichletDofs N (c 0)) 1 = 0) ∧
    (∀ n,
      IsPaperEqSevenStep N dt α h shcmLegendreNodes
        (padDirichletDofs N (c n)) (padDirichletDofs N (c (n + 1))) ∧
      L.mulVec (c (n + 1)) = R.mulVec (c n) ∧
      (∀ d, L.mulVec d = R.mulVec (c n) → d = c (n + 1)) ∧
      septicSpline 0 1 hN (padDirichletDofs N (c n)) 0 = 0 ∧
      septicSpline 0 1 hN (padDirichletDofs N (c n)) 1 = 0) ∧
    (∀ n, collocWeightedNormSq N (W.mulVec (c n)) ≤
      collocWeightedNormSq N (W.mulVec (c 0))) ∧
    (∀ n : ℕ,
      let uExact : Fin N → ℝ :=
        fun k ↦ controlExactSolution α (meshNode 0 1 N k.val) ((n : ℝ) * dt)
      let uApprox : Fin N → ℝ :=
        fun k ↦ septicSpline 0 1 hN (padDirichletDofs N (c n)) (meshNode 0 1 N k.val)
      Real.sqrt (1 / (N : ℝ)) * discreteLInfError hN uExact uApprox ≤
          discreteL2Error (1 / (N : ℝ)) uExact uApprox ∧
        discreteL2Error (1 / (N : ℝ)) uExact uApprox ≤
          discreteLInfError hN uExact uApprox) := by
  dsimp only
  have hh_ne : meshStep 0 1 N ≠ 0 := meshStep_ne_zero zero_lt_one.ne hN
  have hinit := septicSpline_shcmInitialDofs_colloc zero_lt_one hN controlInitialCond
    injective_shcmLegendreNodes shcmLegendreNodes_mem_Ioo
  have htraj := shcmLegendreTrajectory_eq_eight (α := α) N hdt hh_ne
    (shcmControlInitialDofs N shcmLegendreNodes)
  dsimp only at htraj
  refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa only [shcmControlTrajectory_def, shcmLegendreTrajectory_zero,
      shcmControlInitialDofs_def] using hinit
  · have h8n :
        (cnLeftMatrix N dt α (meshStep 0 1 N) shcmLegendreNodes).mulVec
            (shcmControlTrajectory α N dt (n + 1)) =
          (cnRightMatrix N dt α (meshStep 0 1 N) shcmLegendreNodes).mulVec
            (shcmControlTrajectory α N dt n) := by
      simpa only [shcmControlTrajectory_def] using htraj.1 n
    have h7n :
        IsPaperEqSevenStep N dt α (meshStep 0 1 N) shcmLegendreNodes
          (padDirichletDofs N (shcmControlTrajectory α N dt n))
          (padDirichletDofs N (shcmControlTrajectory α N dt (n + 1))) :=
      (eq_eight_iff_eq_seven_of_dirichlet N dt α (meshStep 0 1 N) shcmLegendreNodes
        (shcmControlTrajectory α N dt n) (shcmControlTrajectory α N dt (n + 1))).mp h8n
    refine ⟨h7n, h8n, fun d hd ↦ ?_,
      septicSpline_padDirichletDofs_left zero_lt_one hN _,
      septicSpline_padDirichletDofs_right zero_lt_one hN _⟩
    simpa only [shcmControlTrajectory_def] using htraj.2.1 n d hd
  · simpa only [shcmControlTrajectory_def, shcmLegendreTrajectory_zero] using htraj.2.2.2 n
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hh_nonneg : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
    have hlow := discreteLInfError_le_discreteL2Error hN hh_nonneg
      (fun k : Fin N ↦ controlExactSolution α (meshNode 0 1 N k.val) ((n : ℝ) * dt))
      (fun k : Fin N ↦
        septicSpline 0 1 hN (padDirichletDofs N (shcmControlTrajectory α N dt n))
          (meshNode 0 1 N k.val))
    have hup := discreteL2Error_le_discreteLInfError hN hh_nonneg
      (fun k : Fin N ↦ controlExactSolution α (meshNode 0 1 N k.val) ((n : ℝ) * dt))
      (fun k : Fin N ↦
        septicSpline 0 1 hN (padDirichletDofs N (shcmControlTrajectory α N dt n))
          (meshNode 0 1 N k.val))
    have hN_mul : (N : ℝ) * (1 / (N : ℝ)) = 1 := mul_one_div_cancel hN_pos.ne'
    rw [hN_mul, Real.sqrt_one, one_mul] at hup
    exact ⟨hlow, hup⟩

/-- Concrete non-vacuous one-element (`N = 1`, `α = 1`, `dt = 1 / 100`) witness for the Section 5
control problem, verifying nonvanishing collocation RHS, nonvanishing SHCM-L and SHCM-C initial
vectors, strictly positive initial weighted $L^2$ norm, and first-step Crank–Nicolson stability. -/
theorem shcmControl_oneElem_witness :
    let h := meshStep 0 1 1
    let W_L := collocMatrix 1 h shcmLegendreNodes
    let c0_L := shcmControlInitialDofs 1 shcmLegendreNodes
    let c0_C := shcmControlInitialDofs 1 shcmChebyshevNodes
    let c1_L := shcmControlTrajectory 1 1 (1 / 100) 1
    paperInitialRhs 0 1 1 controlInitialCond shcmLegendreNodes ≠ 0 ∧
      c0_L ≠ 0 ∧
      c0_C ≠ 0 ∧
      0 < collocWeightedNormSq 1 (W_L.mulVec c0_L) ∧
      collocWeightedNormSq 1 (W_L.mulVec c1_L) ≤ collocWeightedNormSq 1 (W_L.mulVec c0_L) := by
  dsimp only
  have hh_eq : meshStep 0 1 1 = 1 := by
    rw [meshStep_zero_left]
    norm_num
  have hh_ne : meshStep 0 1 1 ≠ 0 := meshStep_ne_zero zero_lt_one.ne Nat.one_pos
  have hbL_pos :
      0 < paperInitialRhs 0 1 1 controlInitialCond shcmLegendreNodes (collocRowEquiv (0, 0)) := by
    rw [paperInitialRhs_collocRowEquiv, collocPoint_unit_one, ← controlExactSolution_zero_time 1]
    exact controlExactSolution_pos_of_mem_Ioo (shcmLegendreNodes_mem_Ioo 0) 1 0
  have hbL_ne : paperInitialRhs 0 1 1 controlInitialCond shcmLegendreNodes ≠ 0 := by
    intro h0
    have hz := congrFun h0 (collocRowEquiv (0, 0))
    rw [Pi.zero_apply] at hz
    exact hbL_pos.ne' hz
  have hbC_pos :
      0 < paperInitialRhs 0 1 1 controlInitialCond shcmChebyshevNodes (collocRowEquiv (0, 0)) := by
    rw [paperInitialRhs_collocRowEquiv, collocPoint_unit_one, ← controlExactSolution_zero_time 1]
    exact controlExactSolution_pos_of_mem_Ioo (shcmChebyshevNodes_mem_Ioo 0) 1 0
  have hbC_ne : paperInitialRhs 0 1 1 controlInitialCond shcmChebyshevNodes ≠ 0 := by
    intro h0
    have hz := congrFun h0 (collocRowEquiv (0, 0))
    rw [Pi.zero_apply] at hz
    exact hbC_pos.ne' hz
  have hc0L_eq :
      (collocMatrix 1 (meshStep 0 1 1) shcmLegendreNodes).mulVec
          (shcmControlInitialDofs 1 shcmLegendreNodes) =
        paperInitialRhs 0 1 1 controlInitialCond shcmLegendreNodes := by
    rw [shcmControlInitialDofs_def]
    exact collocMatrix_mulVec_shcmInitialDofs zero_lt_one Nat.one_pos controlInitialCond
      injective_shcmLegendreNodes shcmLegendreNodes_mem_Ioo
  have hc0C_eq :
      (collocMatrix 1 (meshStep 0 1 1) shcmChebyshevNodes).mulVec
          (shcmControlInitialDofs 1 shcmChebyshevNodes) =
        paperInitialRhs 0 1 1 controlInitialCond shcmChebyshevNodes := by
    rw [shcmControlInitialDofs_def]
    exact collocMatrix_mulVec_shcmInitialDofs zero_lt_one Nat.one_pos controlInitialCond
      injective_shcmChebyshevNodes shcmChebyshevNodes_mem_Ioo
  have hc0L_ne : shcmControlInitialDofs 1 shcmLegendreNodes ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero] at hc0L_eq
    exact hbL_ne hc0L_eq.symm
  have hc0C_ne : shcmControlInitialDofs 1 shcmChebyshevNodes ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero] at hc0C_eq
    exact hbC_ne hc0C_eq.symm
  have hnorm_pos :
      0 < collocWeightedNormSq 1
        ((collocMatrix 1 (meshStep 0 1 1) shcmLegendreNodes).mulVec
          (shcmControlInitialDofs 1 shcmLegendreNodes)) := by
    refine lt_of_le_of_ne (collocWeightedNormSq_nonneg 1 _) ?_
    intro h0
    have h0' :
        collocWeightedNormSq 1
            ((collocMatrix 1 (meshStep 0 1 1) shcmLegendreNodes).mulVec
              (shcmControlInitialDofs 1 shcmLegendreNodes)) = 0 := h0.symm
    rw [shcmLegendreNodes_def] at h0'
    exact hc0L_ne ((collocWeightedNormSq_collocMatrix_eq_zero_iff 1 hh_ne _).mp h0')
  have hwp := shcmControlTrajectory_wellPosed 1 Nat.one_pos (dt := 1 / 100) (by norm_num)
  have hstab := hwp.2.2.1 1
  simpa only [shcmControlTrajectory_def, shcmLegendreTrajectory_zero] using
    ⟨hbL_ne, hc0L_ne, hc0C_ne, hnorm_pos, hstab⟩

end ControlInstantiation

end PDE.SepticHermiteCollocation
