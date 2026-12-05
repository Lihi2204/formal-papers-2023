module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. W. Collins, C. L. Hall, S. J. Hogan,
   "The rocking can: a reduced equation of motion and a matched asymptotic solution",
   arXiv:2302.08335v1, https://arxiv.org/abs/2302.08335v1, DOI: https://doi.org/10.1137/23m1551031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2302_08335.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Equilibria, Linearized Stability, and Steady Circular Orbits

Formalizes Section 3 (equilibria, stability of balanced rolling, horizontal cylinder rolling,
circular center-of-mass orbits, and frictionless stationary orbits) of `arXiv:2302.08335v1`
(Collins, Hall, and Hogan).

## Main declarations

* `Papers.arxiv_2302_08335.RockingCan.isSteadyState`, `isStaticEquilibrium`,
  `isBalancedSteadyState`, `isStationaryOrbit`, and their algebraic characterizations.
* `Papers.arxiv_2302_08335.RockingCan.nondimVecField`, `steadyStraightJacobian`,
  `straightLineEigenSq`, `thetaCritSq`, `hasDerivAt_nondimVecField_steadyStraight`, and
  `steadyStraightJacobian_charpoly`.
* `Papers.arxiv_2302_08335.RockingCan.nondimComVelocity`, `steadyComOrbit`,
  `circularOrbitRadius`, and existence of stationary orbits.

## Source correspondence

* , , ,
  , , ,
  , ,
  (`main.tex`, lines 373–478).

## Formalization Notes

* Statement discrepancies witnessed on `RockingCan.benchmarkCan`:
  `printed_S_bal_relation_ne_benchmark` (`c \Theta_e` vs `(c_p + h^2) \Theta_e`, lines 412/426),
  `printed_eigenvalue_ne_benchmark` (`h (h + c_p)` vs `c_p + h^2`, lines 416/422),
  `not_isBalancedSteadyState_zero_spin_benchmark` (impossibility of `\Theta_e = 0, \Psi_e \ne 0`
  on `S_{\mathrm{bal}}` when `a \ne c`, line 465),
  `printed_S_rest_denom_ne_benchmark` (`+ c h \sin^2 \phi_0` vs `- c h \sin^2 \phi_0`, line 473),
  and `printed_S_rest_existence_gt_balancingAngle_benchmark` (existence of stationary orbits at
  `\phi_0 = \pi / 4 > \phi^*`, refuting `\phi_0 < \phi^*` on line 475).
-/

public section
noncomputable section

open scoped Matrix Topology

namespace Papers.arxiv_2302_08335

private lemma tan_lt_of_lt_arctan {φ x : ℝ} (hφ1 : -(Real.pi / 2) < φ)
    (hφ2 : φ < Real.arctan x) : Real.tan φ < x := by
  have hφ3 : φ < Real.pi / 2 := hφ2.trans (Real.arctan_lt_pi_div_two x)
  rw [← Real.arctan_tan hφ1 hφ3] at hφ2
  exact Real.arctan_lt_arctan_iff.mp hφ2

private lemma charpoly_four_sparse (u v w z : ℝ) :
    (Matrix.of ![![0, 0, u, 0], ![0, 0, v, 0], ![w, 0, 0, z], ![0, 0, 1, 0]] :
      Matrix (Fin 4) (Fin 4) ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (u * w + z)) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

namespace RockingCan

section SteadyStates

variable (can : RockingCan)
/-- The non-dimensional precession RHS vanishes when $\Phi = 0$. -/
@[simp, grind =]
theorem nondimPsiRHS_of_Phi_zero (Ψ Θ φ : ℝ) : can.nondimPsiRHS Ψ Θ 0 φ = 0 := by
  simp [nondimPsiRHS_def]
/-- The non-dimensional spin RHS vanishes when $\Phi = 0$. -/
@[simp, grind =]
theorem nondimThetaRHS_of_Phi_zero (Ψ Θ φ : ℝ) : can.nondimThetaRHS Ψ Θ 0 φ = 0 := by
  simp [nondimThetaRHS_def]
/-- Non-dimensional 4D vector field for $(\dot{\Psi}, \dot{\Theta}, \dot{\Phi}, \dot{\phi})$ on
$\sin \phi \ne 0$. -/
def nondimVecField (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![can.nondimPsiRHS (x 0) (x 1) (x 2) (x 3) / Real.sin (x 3),
    can.nondimThetaRHS (x 0) (x 1) (x 2) (x 3) / Real.sin (x 3),
    can.nondimPhiRHS (x 0) (x 1) (x 3),
    x 2]
theorem nondimVecField_def (x : Fin 4 → ℝ) : can.nondimVecField x =
    ![can.nondimPsiRHS (x 0) (x 1) (x 2) (x 3) / Real.sin (x 3),
      can.nondimThetaRHS (x 0) (x 1) (x 2) (x 3) / Real.sin (x 3),
      can.nondimPhiRHS (x 0) (x 1) (x 3),
      x 2] := by rfl
/-- Equivalence of the 4D non-dimensional ODE system with `nondimVecField` when $\sin \phi \ne 0$.
-/
theorem nondim_ode_eq_vecField_iff {Ψ Θ Φ φ dΨ dΘ dΦ dφ : ℝ} (hsin : Real.sin φ ≠ 0) :
    (dΨ * Real.sin φ = can.nondimPsiRHS Ψ Θ Φ φ ∧
        dΘ * Real.sin φ = can.nondimThetaRHS Ψ Θ Φ φ ∧
        dΦ = can.nondimPhiRHS Ψ Θ φ ∧ dφ = Φ) ↔
      ![dΨ, dΘ, dΦ, dφ] = can.nondimVecField ![Ψ, Θ, Φ, φ] := by
  rw [nondimVecField_def]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; ext i
    fin_cases i <;> simp [h1, h2, h3, h4, eq_div_iff hsin]
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : dΨ = can.nondimPsiRHS Ψ Θ Φ φ / Real.sin φ := by simpa using congr_fun h 0
      rw [h0, div_mul_cancel₀ _ hsin]
    · have h1 : dΘ = can.nondimThetaRHS Ψ Θ Φ φ / Real.sin φ := by simpa using congr_fun h 1
      rw [h1, div_mul_cancel₀ _ hsin]
    · simpa using congr_fun h 2
    · simpa using congr_fun h 3
/-- Steady-state equilibrium predicate ($\Phi = 0$ and $\dot{\Phi} = 0$) for the non-dimensional
equations of motion. -/
def isSteadyState (Ψ Θ Φ φ : ℝ) : Prop := Φ = 0 ∧ can.nondimPhiRHS Ψ Θ φ = 0
theorem isSteadyState_def (Ψ Θ Φ φ : ℝ) :
    can.isSteadyState Ψ Θ Φ φ = (Φ = 0 ∧ can.nondimPhiRHS Ψ Θ φ = 0) := by rfl
@[simp, grind =]
theorem isSteadyState_iff (Ψ Θ Φ φ : ℝ) :
    can.isSteadyState Ψ Θ Φ φ ↔ Φ = 0 ∧ can.nondimPhiRHS Ψ Θ φ = 0 := by rfl
/-- Equivalence of `isSteadyState` with constant-in-time solutions of the non-dimensional
equations of motion. -/
theorem isSteadyState_iff_const_ode (Ψ Θ Φ φ : ℝ) :
    can.isSteadyState Ψ Θ Φ φ ↔
      ∀ t : ℝ,
        (∃ dΨ, HasDerivAt (fun _ : ℝ ↦ Ψ) dΨ t ∧ dΨ * Real.sin φ = can.nondimPsiRHS Ψ Θ Φ φ) ∧
        (∃ dΘ, HasDerivAt (fun _ : ℝ ↦ Θ) dΘ t ∧ dΘ * Real.sin φ = can.nondimThetaRHS Ψ Θ Φ φ) ∧
        HasDerivAt (fun _ : ℝ ↦ Φ) (can.nondimPhiRHS Ψ Θ φ) t ∧
        HasDerivAt (fun _ : ℝ ↦ φ) Φ t := by
  rw [isSteadyState_def]
  constructor
  · rintro ⟨rfl, hΦ⟩ t
    exact ⟨⟨0, hasDerivAt_const t Ψ, by simp⟩, ⟨0, hasDerivAt_const t Θ, by simp⟩,
      by simpa [hΦ] using hasDerivAt_const t (0 : ℝ), by simpa using hasDerivAt_const t φ⟩
  · intro h
    obtain ⟨_, _, hΦ, hφ⟩ := h 0
    exact ⟨((hasDerivAt_const 0 φ).unique hφ).symm, ((hasDerivAt_const 0 Φ).unique hΦ).symm⟩
/-- Equivalence of `isSteadyState` with vanishing of `nondimVecField`. -/
theorem isSteadyState_iff_vecField_eq_zero (Ψ Θ Φ φ : ℝ) :
    can.isSteadyState Ψ Θ Φ φ ↔ can.nondimVecField ![Ψ, Θ, Φ, φ] = 0 := by
  rw [isSteadyState_def, nondimVecField_def]
  constructor
  · rintro ⟨rfl, hΦ⟩; ext i; fin_cases i <;> simp [hΦ]
  · intro h
    have h2 := congr_fun h 2; have h3 := congr_fun h 3
    simp only [Matrix.cons_val_two, Matrix.cons_val_three, Pi.zero_apply] at h2 h3
    exact ⟨h3, h2⟩
/-- The balancing angle $\phi^* = \arctan(1 / h)$ lies in $(0, \pi / 2)$. -/
theorem balancingAngle_mem_Ioo : can.balancingAngle ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [balancingAngle_def]
  exact ⟨Real.arctan_pos.mpr (div_pos one_pos can.h_pos), Real.arctan_lt_pi_div_two _⟩
/-- The balancing angle $\phi^*$ lies in $(-\pi / 2, \pi / 2)$. -/
theorem balancingAngle_mem_Ioo_symm :
    can.balancingAngle ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [can.balancingAngle_mem_Ioo.1, Real.pi_pos], can.balancingAngle_mem_Ioo.2⟩
private lemma sqrt_one_add_inv_h_sq :
    Real.sqrt (1 + (1 / can.h) ^ 2) = Real.sqrt (can.h ^ 2 + 1) / can.h := by
  have hh := can.h_pos
  calc Real.sqrt (1 + (1 / can.h) ^ 2)
      = Real.sqrt ((can.h ^ 2 + 1) / can.h ^ 2) := by congr 1; field_simp
    _ = Real.sqrt (can.h ^ 2 + 1) / can.h := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]
/-- Exact sine value $\sin \phi^* = 1 / \sqrt{h^2 + 1}$. -/
theorem sin_balancingAngle : Real.sin can.balancingAngle = 1 / Real.sqrt (can.h ^ 2 + 1) := by
  have hsq_ne : Real.sqrt (can.h ^ 2 + 1) ≠ 0 := by positivity
  rw [balancingAngle_def, Real.sin_arctan, can.sqrt_one_add_inv_h_sq]
  field_simp [can.h_pos.ne']
/-- Exact cosine value $\cos \phi^* = h / \sqrt{h^2 + 1}$. -/
theorem cos_balancingAngle : Real.cos can.balancingAngle = can.h / Real.sqrt (can.h ^ 2 + 1) := by
  rw [balancingAngle_def, Real.cos_arctan, can.sqrt_one_add_inv_h_sq, one_div_div]
/-- Positivity $\sin \phi^* > 0$. -/
theorem sin_balancingAngle_pos : 0 < Real.sin can.balancingAngle := by
  rw [sin_balancingAngle]; positivity
/-- Positivity $\cos \phi^* > 0$. -/
theorem cos_balancingAngle_pos : 0 < Real.cos can.balancingAngle := by
  rw [cos_balancingAngle]; exact div_pos can.h_pos (by positivity)
/-- Static equilibrium identity $h \sin \phi^* = \cos \phi^*$. -/
theorem h_mul_sin_balancingAngle_eq_cos :
    can.h * Real.sin can.balancingAngle = Real.cos can.balancingAngle := by
  rw [sin_balancingAngle, cos_balancingAngle]; ring
/-- Static equilibrium $S_{\mathrm{static}}$: all velocities zero and $\phi = \phi^*$. -/
def isStaticEquilibrium (Ψ Θ Φ φ : ℝ) : Prop :=
  Ψ = 0 ∧ Θ = 0 ∧ Φ = 0 ∧ φ = can.balancingAngle
theorem isStaticEquilibrium_def (Ψ Θ Φ φ : ℝ) :
    can.isStaticEquilibrium Ψ Θ Φ φ = (Ψ = 0 ∧ Θ = 0 ∧ Φ = 0 ∧ φ = can.balancingAngle) := by
  rfl
/-- Every state in $S_{\mathrm{static}}$ is a steady state. -/
theorem isStaticEquilibrium.isSteadyState {Ψ Θ Φ φ : ℝ}
    (h : can.isStaticEquilibrium Ψ Θ Φ φ) : can.isSteadyState Ψ Θ Φ φ := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rw [isSteadyState_def, nondimPhiRHS_zero_zero, can.h_mul_sin_balancingAngle_eq_cos, sub_self,
    zero_div]
  exact ⟨rfl, rfl⟩
/-- Uniqueness of the static equilibrium on $(-\pi / 2, \pi / 2)$. -/
theorem isSteadyState_zero_zero_iff_eq_balancingAngle {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    can.isSteadyState 0 0 0 φ ↔ φ = can.balancingAngle := by
  have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  rw [isSteadyState_def, nondimPhiRHS_zero_zero]
  simp only [true_and, div_eq_zero_iff, haP1, or_false, sub_eq_zero]
  constructor
  · intro heq
    have htan : Real.tan φ = 1 / can.h := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos.ne' can.h_pos.ne']; linarith
    rw [balancingAngle_def, ← htan, Real.arctan_tan hφ.1 hφ.2]
  · rintro rfl; exact can.h_mul_sin_balancingAngle_eq_cos
/-- Uniqueness of the static equilibrium on $(0, \pi / 2)$. -/
theorem isSteadyState_zero_zero_iff_eq_balancingAngle_Ioo {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    can.isSteadyState 0 0 0 φ ↔ φ = can.balancingAngle :=
  can.isSteadyState_zero_zero_iff_eq_balancingAngle ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
/-- Balanced steady rolling set $S_{\mathrm{bal}}$ at $\phi = \phi^*$. -/
def isBalancedSteadyState (Ψe Θe Φ φ : ℝ) : Prop :=
  Φ = 0 ∧ φ = can.balancingAngle ∧ can.isSteadyState Ψe Θe Φ φ
theorem isBalancedSteadyState_def (Ψe Θe Φ φ : ℝ) :
    can.isBalancedSteadyState Ψe Θe Φ φ =
      (Φ = 0 ∧ φ = can.balancingAngle ∧ can.isSteadyState Ψe Θe Φ φ) := by rfl
/-- Inclusion $S_{\mathrm{static}} \subset S_{\mathrm{bal}}$. -/
theorem isBalancedSteadyState_of_isStaticEquilibrium {Ψ Θ Φ φ : ℝ}
    (h : can.isStaticEquilibrium Ψ Θ Φ φ) : can.isBalancedSteadyState Ψ Θ Φ φ :=
  ⟨h.2.2.1, h.2.2.2, h.isSteadyState⟩
/-- Inclusion $S_{\mathrm{bal}} \subset S_{\mathrm{steady}}$. -/
theorem isSteadyState_of_isBalancedSteadyState {Ψe Θe Φ φ : ℝ}
    (h : can.isBalancedSteadyState Ψe Θe Φ φ) : can.isSteadyState Ψe Θe Φ φ := h.2.2
/-- Exact equilibrium condition on $S_{\mathrm{bal}}$: note $(c_p + h^2) \Theta_e$ rather than
the misprinted $c \Theta_e$. -/
theorem nondimPhiRHS_balancingAngle_eq_zero_iff (Ψe Θe : ℝ) :
    can.nondimPhiRHS Ψe Θe can.balancingAngle = 0 ↔
      Ψe * Real.sin can.balancingAngle *
        ((can.a - can.c) * Real.cos can.balancingAngle * Ψe - (can.cP + can.h ^ 2) * Θe) = 0 := by
  have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  have hc := can.h_mul_sin_balancingAngle_eq_cos
  rw [nondimPhiRHS_def, div_eq_zero_iff, or_iff_left haP1]
  rw [show ((can.aP - can.cP) * Real.sin can.balancingAngle * Real.cos can.balancingAngle -
        can.h * Real.cos (2 * can.balancingAngle)) * Ψe ^ 2 -
      (can.cP * Real.sin can.balancingAngle + can.h * Real.cos can.balancingAngle) * Θe * Ψe +
      (can.h * Real.sin can.balancingAngle - Real.cos can.balancingAngle) =
      Ψe * Real.sin can.balancingAngle *
        ((can.a - can.c) * Real.cos can.balancingAngle * Ψe - (can.cP + can.h ^ 2) * Θe) by
    rw [aP_def, cP_def, Real.cos_two_mul', ← hc]; ring]
/-- Balanced spinning-and-rolling branch for $\Psi_e \ne 0$. -/
theorem isBalancedSteadyState_iff_of_precess_ne_zero {Ψe : ℝ} (hΨ : Ψe ≠ 0) (Θe : ℝ) :
    can.isBalancedSteadyState Ψe Θe 0 can.balancingAngle ↔
      Θe = (can.a - can.c) * Real.cos can.balancingAngle * Ψe / (can.cP + can.h ^ 2) := by
  have hsin := can.sin_balancingAngle_pos.ne'
  have hden : can.cP + can.h ^ 2 ≠ 0 := by linarith [can.cP_pos, sq_nonneg can.h]
  rw [isBalancedSteadyState_def, isSteadyState_def, nondimPhiRHS_balancingAngle_eq_zero_iff]
  simp only [true_and, mul_eq_zero, hΨ, hsin, false_or, sub_eq_zero, eq_div_iff hden]
  constructor <;> intro h <;> linarith
/-- Straight-line balanced rolling $(0, \Theta_e, 0, \phi^*)$ is a steady state for all
$\Theta_e \in \mathbb{R}$. -/
theorem isBalancedSteadyState_straightLine (Θe : ℝ) :
    can.isBalancedSteadyState 0 Θe 0 can.balancingAngle := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [nondimPhiRHS_balancingAngle_eq_zero_iff]; simp
/-- For any cylinder with $a \ne c$, no balanced steady state has $\Theta_e = 0$ and
$\Psi_e \ne 0$ (`main.tex` line 465). -/
theorem not_isBalancedSteadyState_zero_spin_of_a_ne_c (hneq : can.a ≠ can.c)
    {Ψe : ℝ} (hΨ : Ψe ≠ 0) (Φ φ : ℝ) : ¬ can.isBalancedSteadyState Ψe 0 Φ φ := by
  intro hbal
  have hφ : φ = can.balancingAngle := hbal.2.1
  have hss := hbal.2.2.2
  rw [hφ, can.nondimPhiRHS_balancingAngle_eq_zero_iff] at hss
  have hsin : Real.sin can.balancingAngle ≠ 0 := can.sin_balancingAngle_pos.ne'
  have hcos : Real.cos can.balancingAngle ≠ 0 := by
    rw [balancingAngle_def, Real.cos_arctan]; positivity
  simp only [mul_zero, sub_zero, mul_eq_zero, hΨ, hsin, hcos, false_or, or_false] at hss
  exact hneq (sub_eq_zero.mp hss)
/-- Jacobian of `nondimVecField` at the straight-line rolling state $(0, \Theta_e, 0, \phi^*)$. -/
def steadyStraightJacobian (Θe : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 0, can.k * can.cP * Θe * Real.sqrt (can.h ^ 2 + 1), 0],
      ![0, 0, -can.k * can.c * can.h * Θe, 0],
      ![-(can.cP + can.h ^ 2) * Θe / (Real.sqrt (can.h ^ 2 + 1) * (can.aP + 1)), 0, 0,
        Real.sqrt (can.h ^ 2 + 1) / (can.aP + 1)],
      ![0, 0, 1, 0]]
theorem steadyStraightJacobian_def (Θe : ℝ) : can.steadyStraightJacobian Θe =
    Matrix.of
      ![![0, 0, can.k * can.cP * Θe * Real.sqrt (can.h ^ 2 + 1), 0],
        ![0, 0, -can.k * can.c * can.h * Θe, 0],
        ![-(can.cP + can.h ^ 2) * Θe / (Real.sqrt (can.h ^ 2 + 1) * (can.aP + 1)), 0, 0,
          Real.sqrt (can.h ^ 2 + 1) / (can.aP + 1)],
        ![0, 0, 1, 0]] := by rfl
/-- Every partial derivative of `nondimVecField` at $(0, \Theta_e, 0, \phi^*)$ agrees with
`steadyStraightJacobian`. -/
theorem hasDerivAt_nondimVecField_steadyStraight (Θe : ℝ) (i j : Fin 4) :
    let x₀ : Fin 4 → ℝ := ![0, Θe, 0, can.balancingAngle]
    HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ j s) i)
      (can.steadyStraightJacobian Θe i j) (x₀ j) := by
  intro x₀
  have hsq : 0 < Real.sqrt (can.h ^ 2 + 1) := by positivity
  have hsq_sq : Real.sqrt (can.h ^ 2 + 1) ^ 2 = can.h ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsin := can.sin_balancingAngle; have hcos := can.cos_balancingAngle
  have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  have hu0 : ∀ s, Function.update x₀ 0 s = ![s, Θe, 0, can.balancingAngle] :=
    fun s ↦ by ext k; fin_cases k <;> rfl
  have hu1 : ∀ s, Function.update x₀ 1 s = ![0, s, 0, can.balancingAngle] :=
    fun s ↦ by ext k; fin_cases k <;> rfl
  have hu2 : ∀ s, Function.update x₀ 2 s = ![0, Θe, s, can.balancingAngle] :=
    fun s ↦ by ext k; fin_cases k <;> rfl
  have hu3 : ∀ s, Function.update x₀ 3 s = ![0, Θe, 0, s] :=
    fun s ↦ by ext k; fin_cases k <;> rfl
  have v0 (a b c d : ℝ) : ![a, b, c, d] 0 = a := rfl
  have v1 (a b c d : ℝ) : ![a, b, c, d] 1 = b := rfl
  have v2 (a b c d : ℝ) : ![a, b, c, d] 2 = c := rfl
  have v3 (a b c d : ℝ) : ![a, b, c, d] 3 = d := rfl
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 0 s) 0)
      (can.steadyStraightJacobian Θe 0 0) (x₀ 0)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 0 s) 0) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, v0, hu0, v2]; simp
    rw [hfn]; exact hasDerivAt_const (x₀ 0) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 1 s) 0)
      (can.steadyStraightJacobian Θe 0 1) (x₀ 1)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 1 s) 0) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, v0, hu1, v2]; simp
    rw [hfn]; exact hasDerivAt_const (x₀ 1) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 2 s) 0)
      (can.steadyStraightJacobian Θe 0 2) (x₀ 2)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 2 s) 0) =
        fun s ↦ (can.k * can.cP * Θe * Real.sqrt (can.h ^ 2 + 1)) * s := by
      ext s; rw [nondimVecField_def, v0, hu2, v0, v1, v2, v3, nondimPsiRHS_def, hsin]
      field_simp [hsq.ne']; ring
    rw [hfn, show can.steadyStraightJacobian Θe 0 2 =
        can.k * can.cP * Θe * Real.sqrt (can.h ^ 2 + 1) from rfl]
    simpa using (hasDerivAt_id (x₀ 2)).const_mul _
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 3 s) 0)
      (can.steadyStraightJacobian Θe 0 3) (x₀ 3)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 3 s) 0) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, v0, hu3, v2]; simp
    rw [hfn]; exact hasDerivAt_const (x₀ 3) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 0 s) 1)
      (can.steadyStraightJacobian Θe 1 0) (x₀ 0)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 0 s) 1) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, v1, hu0, v2]; simp
    rw [hfn]; exact hasDerivAt_const (x₀ 0) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 1 s) 1)
      (can.steadyStraightJacobian Θe 1 1) (x₀ 1)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 1 s) 1) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, v1, hu1, v2]; simp
    rw [hfn]; exact hasDerivAt_const (x₀ 1) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 2 s) 1)
      (can.steadyStraightJacobian Θe 1 2) (x₀ 2)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 2 s) 1) =
        fun s ↦ (-can.k * can.c * can.h * Θe) * s := by
      ext s; rw [nondimVecField_def, hu2]; dsimp
      rw [nondimThetaRHS_def, hsin, hcos, cP_def]; field_simp [hsq.ne']; ring
    rw [hfn, show can.steadyStraightJacobian Θe 1 2 = -can.k * can.c * can.h * Θe from rfl]
    simpa [neg_mul] using (hasDerivAt_id (x₀ 2)).const_mul (-can.k * can.c * can.h * Θe)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 3 s) 1)
      (can.steadyStraightJacobian Θe 1 3) (x₀ 3)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 3 s) 1) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, hu3]; dsimp; simp
    rw [hfn]; exact hasDerivAt_const (x₀ 3) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 0 s) 2)
      (can.steadyStraightJacobian Θe 2 0) (x₀ 0)
    let A : ℝ := (can.aP - can.cP) * Real.sin can.balancingAngle * Real.cos can.balancingAngle -
      can.h * Real.cos (2 * can.balancingAngle)
    let B : ℝ := (can.cP * Real.sin can.balancingAngle + can.h * Real.cos can.balancingAngle) * Θe
    let C0 : ℝ := can.h * Real.sin can.balancingAngle - Real.cos can.balancingAngle
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 0 s) 2) =
        fun s ↦ (A * s ^ 2 - B * s + C0) / (can.aP + 1) := by
      ext s; rw [nondimVecField_def, hu0]; dsimp; rw [nondimPhiRHS_def]
    rw [hfn, show can.steadyStraightJacobian Θe 2 0 =
        -(can.cP + can.h ^ 2) * Θe / (Real.sqrt (can.h ^ 2 + 1) * (can.aP + 1)) from rfl]
    have hd := ((((hasDerivAt_id (x₀ 0)).pow 2).const_mul A).sub
      ((hasDerivAt_id (x₀ 0)).const_mul B)).add_const C0 |>.div_const (can.aP + 1)
    convert hd using 1
    · ext x; simp
    · dsimp only [B, x₀]; rw [v0, show id (0 : ℝ) = 0 from rfl, hsin, hcos]
      field_simp [hsq.ne', haP1]; simp
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 1 s) 2)
      (can.steadyStraightJacobian Θe 2 1) (x₀ 1)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 1 s) 2) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, hu1]; dsimp; rw [nondimPhiRHS_def]
      simp [can.h_mul_sin_balancingAngle_eq_cos]
    rw [hfn]; exact hasDerivAt_const (x₀ 1) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 2 s) 2)
      (can.steadyStraightJacobian Θe 2 2) (x₀ 2)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 2 s) 2) =
        fun _ ↦ can.nondimPhiRHS 0 Θe can.balancingAngle := by
      ext s; rw [nondimVecField_def, hu2]; dsimp
    rw [hfn]; exact hasDerivAt_const (x₀ 2) _
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 3 s) 2)
      (can.steadyStraightJacobian Θe 2 3) (x₀ 3)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 3 s) 2) =
        fun s ↦ (can.h * Real.sin s - Real.cos s) / (can.aP + 1) := by
      ext s; rw [nondimVecField_def, hu3]; dsimp; rw [nondimPhiRHS_def]; ring
    rw [hfn, show can.steadyStraightJacobian Θe 2 3 =
        Real.sqrt (can.h ^ 2 + 1) / (can.aP + 1) from rfl]
    have hd := (((Real.hasDerivAt_sin (x₀ 3)).const_mul can.h).sub
      (Real.hasDerivAt_cos (x₀ 3))).div_const (can.aP + 1)
    convert hd using 1
    dsimp only [x₀]; rw [v3, hsin, hcos]; field_simp [hsq.ne', haP1]; linear_combination hsq_sq
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 0 s) 3)
      (can.steadyStraightJacobian Θe 3 0) (x₀ 0)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 0 s) 3) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, hu0]; dsimp
    rw [hfn]; exact hasDerivAt_const (x₀ 0) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 1 s) 3)
      (can.steadyStraightJacobian Θe 3 1) (x₀ 1)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 1 s) 3) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, hu1]; dsimp
    rw [hfn]; exact hasDerivAt_const (x₀ 1) (0 : ℝ)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 2 s) 3)
      (can.steadyStraightJacobian Θe 3 2) (x₀ 2)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 2 s) 3) = fun s ↦ s := by
      ext s; rw [nondimVecField_def, hu2]; dsimp
    rw [hfn, show can.steadyStraightJacobian Θe 3 2 = 1 from rfl]
    exact hasDerivAt_id (x₀ 2)
  · change HasDerivAt (fun s ↦ can.nondimVecField (Function.update x₀ 3 s) 3)
      (can.steadyStraightJacobian Θe 3 3) (x₀ 3)
    have hfn : (fun s ↦ can.nondimVecField (Function.update x₀ 3 s) 3) = fun _ ↦ 0 := by
      ext s; rw [nondimVecField_def, hu3]; dsimp
    rw [hfn]; exact hasDerivAt_const (x₀ 3) (0 : ℝ)
/-- Exact squared non-zero eigenvalue $\lambda^2$ of `steadyStraightJacobian`. -/
def straightLineEigenSq (Θe : ℝ) : ℝ :=
  (Real.sqrt (can.h ^ 2 + 1) - Θe ^ 2 * can.cP * can.k * (can.cP + can.h ^ 2)) / (can.aP + 1)
theorem straightLineEigenSq_def (Θe : ℝ) : can.straightLineEigenSq Θe =
    (Real.sqrt (can.h ^ 2 + 1) - Θe ^ 2 * can.cP * can.k * (can.cP + can.h ^ 2)) /
      (can.aP + 1) := by rfl
/-- Exact characteristic polynomial of `steadyStraightJacobian`. -/
theorem steadyStraightJacobian_charpoly (Θe : ℝ) :
    (can.steadyStraightJacobian Θe).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (can.straightLineEigenSq Θe)) := by
  have hsq : 0 < Real.sqrt (can.h ^ 2 + 1) := by positivity
  have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  rw [steadyStraightJacobian_def, charpoly_four_sparse, straightLineEigenSq_def]
  congr 3; field_simp [hsq.ne', haP1]; ring
/-- Critical squared spin threshold $\Theta_{\mathrm{crit}}^2$. -/
def thetaCritSq : ℝ := Real.sqrt (can.h ^ 2 + 1) / (can.cP * can.k * (can.cP + can.h ^ 2))
theorem thetaCritSq_def : can.thetaCritSq =
    Real.sqrt (can.h ^ 2 + 1) / (can.cP * can.k * (can.cP + can.h ^ 2)) := by rfl
/-- Positivity $\Theta_{\mathrm{crit}}^2 > 0$. -/
theorem thetaCritSq_pos : 0 < can.thetaCritSq := by
  rw [thetaCritSq_def]
  exact div_pos (by positivity)
    (mul_pos (mul_pos can.cP_pos can.k_pos) (by positivity [can.cP_pos]))
/-- Centre-like regime ($\lambda^2 < 0$) iff $\Theta_e^2 > \Theta_{\mathrm{crit}}^2$. -/
theorem straightLineEigenSq_lt_zero_iff (Θe : ℝ) :
    can.straightLineEigenSq Θe < 0 ↔ can.thetaCritSq < Θe ^ 2 := by
  have haP1 : 0 < can.aP + 1 := by linarith [can.aP_pos]
  have hden : 0 < can.cP * can.k * (can.cP + can.h ^ 2) :=
    mul_pos (mul_pos can.cP_pos can.k_pos) (by positivity [can.cP_pos])
  rw [straightLineEigenSq_def, thetaCritSq_def, div_lt_iff₀ haP1, zero_mul, sub_lt_zero,
    div_lt_iff₀ hden]; simp only [mul_assoc]
/-- Saddle-like regime ($\lambda^2 > 0$) iff $\Theta_e^2 < \Theta_{\mathrm{crit}}^2$. -/
theorem straightLineEigenSq_gt_zero_iff (Θe : ℝ) :
    0 < can.straightLineEigenSq Θe ↔ Θe ^ 2 < can.thetaCritSq := by
  have haP1 : 0 < can.aP + 1 := by linarith [can.aP_pos]
  have hden : 0 < can.cP * can.k * (can.cP + can.h ^ 2) :=
    mul_pos (mul_pos can.cP_pos can.k_pos) (by positivity [can.cP_pos])
  rw [straightLineEigenSq_def, thetaCritSq_def, div_pos_iff_of_pos_right haP1, sub_pos,
    lt_div_iff₀ hden]; simp only [mul_assoc]
/-- At $\Theta_e = 0$, `straightLineEigenSq` recovers `pendulumFreq ^ 2`. -/
theorem straightLineEigenSq_zero_eq_pendulumFreq_sq :
    can.straightLineEigenSq 0 = can.pendulumFreq ^ 2 := by
  have haP1 : 0 ≤ can.aP + 1 := by linarith [can.aP_pos]
  rw [straightLineEigenSq_def, pendulumFreq_def, Real.sq_sqrt (div_nonneg (by positivity) haP1)]
  simp
/-- In the saddle-like regime $\Theta_e^2 < \Theta_{\mathrm{crit}}^2$, the characteristic
polynomial has distinct nonzero real roots $\pm \sqrt{\lambda^2}$. -/
theorem steadyStraightJacobian_charpoly_eval_sqrt {Θe : ℝ} (hΘ : Θe ^ 2 < can.thetaCritSq) :
    Polynomial.eval (Real.sqrt (can.straightLineEigenSq Θe))
        (can.steadyStraightJacobian Θe).charpoly = 0 ∧
      Polynomial.eval (-Real.sqrt (can.straightLineEigenSq Θe))
        (can.steadyStraightJacobian Θe).charpoly = 0 ∧
      0 < Real.sqrt (can.straightLineEigenSq Θe) := by
  have hpos : 0 < can.straightLineEigenSq Θe := (can.straightLineEigenSq_gt_zero_iff Θe).mpr hΘ
  have hsq : Real.sqrt (can.straightLineEigenSq Θe) ^ 2 = can.straightLineEigenSq Θe :=
    Real.sq_sqrt hpos.le
  rw [steadyStraightJacobian_charpoly]
  refine ⟨?_, ?_, Real.sqrt_pos_of_pos hpos⟩ <;> simp [hsq]
/-- In the centre-like regime $\Theta_e^2 > \Theta_{\mathrm{crit}}^2$, $0$ is the only real root
of the characteristic polynomial (the remaining two eigenvalues are purely imaginary). -/
theorem steadyStraightJacobian_charpoly_real_root_iff_zero {Θe : ℝ}
    (hΘ : can.thetaCritSq < Θe ^ 2) (μ : ℝ) :
    Polynomial.eval μ (can.steadyStraightJacobian Θe).charpoly = 0 ↔ μ = 0 := by
  have hneg : can.straightLineEigenSq Θe < 0 := (can.straightLineEigenSq_lt_zero_iff Θe).mpr hΘ
  rw [steadyStraightJacobian_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)]
  exact ⟨fun h ↦ h.elim id (fun h0 ↦ by exfalso; linarith [sq_nonneg μ]), fun h ↦ Or.inl h⟩
/-- Algebraic characterization of all steady states $S_{\mathrm{steady}}$. -/
theorem isSteadyState_iff_algebraic (Ψe Θe φ0 : ℝ) :
    can.isSteadyState Ψe Θe 0 φ0 ↔
      ((can.aP - can.cP) * Real.sin φ0 * Real.cos φ0 - can.h * Real.cos (2 * φ0)) * Ψe ^ 2 -
        (can.cP * Real.sin φ0 + can.h * Real.cos φ0) * Θe * Ψe +
        (can.h * Real.sin φ0 - Real.cos φ0) = 0 := by
  have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  rw [isSteadyState_def, nondimPhiRHS_def]; simp [haP1]
/-- Horizontal cylinder steady rolling at $\phi_0 = \pi / 2$ when $h < c_p$ and
$\Psi_e = \Theta_e$ with $\Psi_e^2 = h / (c_p - h)$. -/
theorem isSteadyState_pi_div_two {Ψe Θe : ℝ} (hc : can.h < can.cP) (hΘ : Θe = Ψe)
    (hsq : Ψe ^ 2 = can.h / (can.cP - can.h)) : can.isSteadyState Ψe Θe 0 (Real.pi / 2) := by
  rw [isSteadyState_iff_algebraic, hΘ]
  have h2 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, h2]
  have hne : can.cP - can.h ≠ 0 := sub_ne_zero.mpr hc.ne'
  have hsq' : Ψe ^ 2 * (can.cP - can.h) = can.h := (eq_div_iff hne).mp hsq
  linear_combination -hsq'
/-- Explicit $\pm \sqrt{h / (c_p - h)}$ horizontal rolling steady states at $\phi_0 = \pi / 2$. -/
theorem isSteadyState_pi_div_two_sqrt (hc : can.h < can.cP) :
    let w := Real.sqrt (can.h / (can.cP - can.h))
    can.isSteadyState w w 0 (Real.pi / 2) ∧ can.isSteadyState (-w) (-w) 0 (Real.pi / 2) := by
  intro w
  have hsq : w ^ 2 = can.h / (can.cP - can.h) :=
    Real.sq_sqrt (div_nonneg can.h_pos.le (sub_pos.mpr hc).le)
  exact ⟨can.isSteadyState_pi_div_two hc rfl hsq,
    can.isSteadyState_pi_div_two hc rfl (by simpa [neg_sq] using hsq)⟩
/-- On `benchmarkCan`, $h < c_p$. -/
theorem benchmarkCan_h_lt_cP : benchmarkCan.h < benchmarkCan.cP := by
  rw [h_def, cP_def, c_def]; simp; norm_num
/-- On `nondimBenchmarkCan`, $h < c_p$. -/
theorem nondimBenchmarkCan_h_lt_cP : nondimBenchmarkCan.h < nondimBenchmarkCan.cP := by
  rw [h_def, cP_def, c_def]; simp; norm_num
/-- Concrete horizontal-rolling steady state on `benchmarkCan` at $\phi_0 = \pi / 2 > \phi^*$. -/
theorem benchmarkCan_horizontal_steadyState :
    ∃ Ψe > 0, benchmarkCan.isSteadyState Ψe Ψe 0 (Real.pi / 2) ∧
      benchmarkCan.balancingAngle < Real.pi / 2 :=
  ⟨Real.sqrt (benchmarkCan.h / (benchmarkCan.cP - benchmarkCan.h)),
    Real.sqrt_pos_of_pos (div_pos benchmarkCan.h_pos (sub_pos.mpr benchmarkCan_h_lt_cP)),
    (benchmarkCan.isSteadyState_pi_div_two_sqrt benchmarkCan_h_lt_cP).1,
    benchmarkCan.balancingAngle_mem_Ioo.2⟩

/-! ### Circular Center-of-Mass Orbits and Stationary Motions ($S_{\mathrm{rest}}$) -/

/-- Non-dimensional center-of-mass velocity $(\dot{x}, \dot{y}, \dot{z})^{\mathsf{T}}$ in
$\mathcal{G}$. -/
def nondimComVelocity (ψ φ Ψ Φ Θ : ℝ) : Fin 3 → ℝ :=
  ![-Φ * (Real.sin φ + can.h * Real.cos φ) * Real.cos ψ -
      (Ψ * (Real.cos φ - can.h * Real.sin φ) + Θ) * Real.sin ψ,
    (Ψ * (Real.cos φ - can.h * Real.sin φ) + Θ) * Real.cos ψ -
      Φ * (Real.sin φ + can.h * Real.cos φ) * Real.sin ψ,
    Φ * (Real.cos φ - can.h * Real.sin φ)]
theorem nondimComVelocity_def (ψ φ Ψ Φ Θ : ℝ) : can.nondimComVelocity ψ φ Ψ Φ Θ =
    ![-Φ * (Real.sin φ + can.h * Real.cos φ) * Real.cos ψ -
        (Ψ * (Real.cos φ - can.h * Real.sin φ) + Θ) * Real.sin ψ,
      (Ψ * (Real.cos φ - can.h * Real.sin φ) + Θ) * Real.cos ψ -
        Φ * (Real.sin φ + can.h * Real.cos φ) * Real.sin ψ,
      Φ * (Real.cos φ - can.h * Real.sin φ)] := by rfl
/-- Dimensional center-of-mass velocity equals $(R / \sqrt{R/g}) \cdot \text{nondimComVelocity}$.
-/
theorem comVelocity_eq_scale_smul_nondimComVelocity (ψ φ Ψ Φ Θ : ℝ) :
    can.comVelocity ψ φ (Ψ / can.timeScale) (Φ / can.timeScale) (Θ / can.timeScale) =
      (can.radius / can.timeScale) • can.nondimComVelocity ψ φ Ψ Φ Θ := by
  have hT := can.timeScale_pos.ne'
  ext i; fin_cases i <;>
    simp [comVelocity_def, nondimComVelocity_def, can.halfHeight_eq_h_dim]
  all_goals field_simp [hT]
/-- Componentwise scaling `nondimComVelocity = comVelocity / (R / timeScale)`. -/
theorem nondimComVelocity_eq_comVelocity_div (ψ φ Ψ Φ Θ : ℝ) (i : Fin 3) :
    can.nondimComVelocity ψ φ Ψ Φ Θ i =
      can.comVelocity ψ φ (Ψ / can.timeScale) (Φ / can.timeScale) (Θ / can.timeScale) i /
        (can.radius / can.timeScale) := by
  have hscale : can.radius / can.timeScale ≠ 0 :=
    (div_pos can.radius_pos can.timeScale_pos).ne'
  rw [can.comVelocity_eq_scale_smul_nondimComVelocity, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hscale]
/-- Circular center-of-mass orbit $(x(t), y(t))$ for steady rolling with $\Psi_e \ne 0$. -/
def steadyComOrbit (Ψe Θe φ0 t : ℝ) : ℝ × ℝ :=
  (((Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe) * Real.cos (Ψe * t),
    ((Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe) * Real.sin (Ψe * t))
theorem steadyComOrbit_def (Ψe Θe φ0 t : ℝ) : can.steadyComOrbit Ψe Θe φ0 t =
    (((Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe) * Real.cos (Ψe * t),
      ((Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe) * Real.sin (Ψe * t)) := by rfl
/-- Circular orbit radius $r_{\mathrm{circ}}$. -/
def circularOrbitRadius (Ψe Θe φ0 : ℝ) : ℝ :=
  |(Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe|
theorem circularOrbitRadius_def (Ψe Θe φ0 : ℝ) : can.circularOrbitRadius Ψe Θe φ0 =
    |(Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe| := by rfl
/-- Differentiating `steadyComOrbit` recovers `nondimComVelocity` along $\psi(t) = \Psi_e t$. -/
theorem hasDerivAt_steadyComOrbit {Ψe : ℝ} (hΨ : Ψe ≠ 0) (Θe φ0 t : ℝ) :
    HasDerivAt (fun s ↦ (can.steadyComOrbit Ψe Θe φ0 s).1)
        (can.nondimComVelocity (Ψe * t) φ0 Ψe 0 Θe 0) t ∧
      HasDerivAt (fun s ↦ (can.steadyComOrbit Ψe Θe φ0 s).2)
        (can.nondimComVelocity (Ψe * t) φ0 Ψe 0 Θe 1) t := by
  let A := (Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe
  have hmul : HasDerivAt (fun s ↦ Ψe * s) Ψe t := by
    simpa using (hasDerivAt_id t).const_mul Ψe
  constructor
  · convert ((Real.hasDerivAt_cos (Ψe * t)).comp t hmul).const_mul A using 1
    · ext s; simp [steadyComOrbit_def, A]
    · rw [nondimComVelocity_def]; simp only [Matrix.cons_val_zero, neg_zero, zero_mul, zero_sub]
      dsimp only [A]; field_simp [hΨ]
  · convert ((Real.hasDerivAt_sin (Ψe * t)).comp t hmul).const_mul A using 1
    · ext s; simp [steadyComOrbit_def, A]
    · rw [nondimComVelocity_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, sub_zero]
      dsimp only [A]; field_simp [hΨ]
/-- On any steady circular orbit, $x(t)^2 + y(t)^2 = r_{\mathrm{circ}}^2$. -/
theorem steadyComOrbit_norm_sq (Ψe Θe φ0 t : ℝ) :
    (can.steadyComOrbit Ψe Θe φ0 t).1 ^ 2 + (can.steadyComOrbit Ψe Θe φ0 t).2 ^ 2 =
      can.circularOrbitRadius Ψe Θe φ0 ^ 2 := by
  rw [steadyComOrbit_def, circularOrbitRadius_def, sq_abs]
  calc _ = ((Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe) ^ 2 *
          (Real.cos (Ψe * t) ^ 2 + Real.sin (Ψe * t) ^ 2) := by ring
    _ = ((Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe) / Ψe) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
/-- On $S_{\mathrm{bal}}$, $r_{\mathrm{circ}} = |\Theta_e / \Psi_e|$. -/
theorem circularOrbitRadius_balancingAngle (Ψe Θe : ℝ) :
    can.circularOrbitRadius Ψe Θe can.balancingAngle = |Θe / Ψe| := by
  rw [circularOrbitRadius_def, can.h_mul_sin_balancingAngle_eq_cos, sub_self, mul_zero, zero_add]
/-- Straight-line rolling ($\Psi_e = 0$, $\Phi = 0$) yields constant velocity
$(0, \Theta_e, 0)^{\mathsf{T}}$ at $\psi = 0$. -/
theorem nondimComVelocity_straightLine (ψ φ0 Θe : ℝ) :
    can.nondimComVelocity ψ φ0 0 0 Θe = ![-Θe * Real.sin ψ, Θe * Real.cos ψ, 0] := by
  ext i; fin_cases i <;> simp [nondimComVelocity_def]
/-- Stationary orbits $S_{\mathrm{rest}}$: steady states with zero center-of-mass velocity. -/
def isStationaryOrbit (Ψe Θe Φ φ0 : ℝ) : Prop :=
  can.isSteadyState Ψe Θe Φ φ0 ∧ Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe = 0
theorem isStationaryOrbit_def (Ψe Θe Φ φ0 : ℝ) :
    can.isStationaryOrbit Ψe Θe Φ φ0 =
      (can.isSteadyState Ψe Θe Φ φ0 ∧ Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe = 0) := by
  rfl
/-- Inclusion $S_{\mathrm{rest}} \subset S_{\mathrm{steady}}$. -/
theorem isStationaryOrbit.isSteadyState {Ψe Θe Φ φ0 : ℝ}
    (h : can.isStationaryOrbit Ψe Θe Φ φ0) : can.isSteadyState Ψe Θe Φ φ0 := h.1
/-- Under the stationary-orbit condition $\Psi_e (\cos \phi_0 - h \sin \phi_0) + \Theta_e = 0$,
`nondimComVelocity` vanishes identically. -/
theorem stationaryOrbit_nondimComVelocity_eq_zero {Ψe Θe φ0 : ℝ}
    (hrest : Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe = 0) (ψ : ℝ) :
    can.nondimComVelocity ψ φ0 Ψe 0 Θe = 0 := by
  ext i; fin_cases i <;> simp [nondimComVelocity_def, hrest]
/-- Any stationary orbit experiences zero friction force ($F_x = F_y = 0$) and constant normal
reaction $N = m g$. -/
theorem stationaryOrbit_contactForce_eq {Ψe Θe φ0 : ℝ}
    (hrest : Ψe * (Real.cos φ0 - can.h * Real.sin φ0) + Θe = 0) (ψ : ℝ) :
    can.contactForceX ψ φ0 (Ψe / can.timeScale) 0 (Θe / can.timeScale) 0 0 0 = 0 ∧
      can.contactForceY ψ φ0 (Ψe / can.timeScale) 0 (Θe / can.timeScale) 0 0 0 = 0 ∧
      can.normalForce φ0 0 0 = can.mass * can.gravity := by
  have hL : can.accelCoeffL φ0 0 0 (Ψe / can.timeScale) (Θe / can.timeScale) = 0 := by
    rw [accelCoeffL_def, can.halfHeight_eq_h_dim]
    linear_combination -can.radius * (Ψe / can.timeScale ^ 2) * hrest
  have hM : can.accelCoeffM φ0 0 (Ψe / can.timeScale) 0 0 = 0 := by simp [accelCoeffM_def]
  exact ⟨by simp [contactForceX_def, hL, hM], by simp [contactForceY_def, hL, hM],
    by simp [normalForce_def]⟩
/-- Exact stationary-orbit equation (correcting the printed $+ c h \sin^2 \phi_0$ sign error to
$- c h \sin^2 \phi_0$). -/
theorem nondimPhiRHS_stationary_eq_zero_iff {Ψe Θe φ0 : ℝ}
    (hΘ : Θe = -Ψe * (Real.cos φ0 - can.h * Real.sin φ0)) :
    can.nondimPhiRHS Ψe Θe φ0 = 0 ↔
      Ψe ^ 2 * (can.a * Real.sin φ0 * Real.cos φ0 - can.c * can.h * Real.sin φ0 ^ 2) =
        Real.cos φ0 - can.h * Real.sin φ0 := by
  have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  have hsc := Real.sin_sq_add_cos_sq φ0
  rw [nondimPhiRHS_def, div_eq_zero_iff, or_iff_left haP1, hΘ, aP_def, cP_def, Real.cos_two_mul]
  constructor <;> intro h
  · linear_combination h + can.h * Ψe ^ 2 * hsc
  · linear_combination h - can.h * Ψe ^ 2 * hsc
/-- Existence of a stationary orbit whenever $\cos \phi_0 - h \sin \phi_0$ and
$a \sin \phi_0 \cos \phi_0 - c h \sin^2 \phi_0$ share the same strict sign. -/
private lemma exists_stationaryOrbit_of_pos_ratio {φ0 : ℝ}
    (hpos : 0 < (Real.cos φ0 - can.h * Real.sin φ0) /
      (can.a * Real.sin φ0 * Real.cos φ0 - can.c * can.h * Real.sin φ0 ^ 2)) :
    ∃ Ψe > 0, ∃ Θe, can.isStationaryOrbit Ψe Θe 0 φ0 := by
  let q := (Real.cos φ0 - can.h * Real.sin φ0) /
    (can.a * Real.sin φ0 * Real.cos φ0 - can.c * can.h * Real.sin φ0 ^ 2)
  have hden : can.a * Real.sin φ0 * Real.cos φ0 - can.c * can.h * Real.sin φ0 ^ 2 ≠ 0 := by
    intro hd; rw [hd, div_zero] at hpos; exact lt_irrefl 0 hpos
  let Ψe := Real.sqrt q; let Θe := -Ψe * (Real.cos φ0 - can.h * Real.sin φ0)
  refine ⟨Ψe, Real.sqrt_pos_of_pos hpos, Θe, ⟨rfl, ?_⟩, by dsimp [Θe]; ring⟩
  rw [can.nondimPhiRHS_stationary_eq_zero_iff rfl]; dsimp only [Ψe]
  rw [Real.sq_sqrt hpos.le]; exact div_mul_cancel₀ _ hden
/-- Existence of stationary orbits on $(0, \min(\phi^*, \arctan(a / (c h))))$. -/
theorem exists_stationaryOrbit_of_lt_min {φ0 : ℝ} (h0 : 0 < φ0)
    (h1 : φ0 < min can.balancingAngle (Real.arctan (can.a / (can.c * can.h)))) :
    ∃ Ψe > 0, ∃ Θe, can.isStationaryOrbit Ψe Θe 0 φ0 := by
  have hφ_bal : φ0 < can.balancingAngle := lt_of_lt_of_le h1 (min_le_left _ _)
  have hφ_den : φ0 < Real.arctan (can.a / (can.c * can.h)) := lt_of_lt_of_le h1 (min_le_right _ _)
  have hφ_symm : -(Real.pi / 2) < φ0 := by linarith [Real.pi_pos]
  have hsin : 0 < Real.sin φ0 :=
    Real.sin_pos_of_pos_of_lt_pi h0
      (by linarith [hφ_bal, can.balancingAngle_mem_Ioo.2, Real.pi_pos])
  have hcos : 0 < Real.cos φ0 :=
    Real.cos_pos_of_mem_Ioo ⟨hφ_symm, hφ_bal.trans can.balancingAngle_mem_Ioo.2⟩
  have htan1 : Real.tan φ0 < 1 / can.h :=
    tan_lt_of_lt_arctan hφ_symm (by simpa [balancingAngle_def] using hφ_bal)
  have htan2 : Real.tan φ0 < can.a / (can.c * can.h) := tan_lt_of_lt_arctan hφ_symm hφ_den
  rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos can.h_pos] at htan1
  rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos (mul_pos can.c_pos can.h_pos)] at htan2
  have hnum : 0 < Real.cos φ0 - can.h * Real.sin φ0 := by linarith
  have hden : 0 < can.a * Real.sin φ0 * Real.cos φ0 - can.c * can.h * Real.sin φ0 ^ 2 := by
    have : 0 < can.a * Real.cos φ0 - can.c * can.h * Real.sin φ0 := by linarith
    nlinarith [sq_pos_of_pos hsin]
  exact can.exists_stationaryOrbit_of_pos_ratio (div_pos hnum hden)
/-- On `benchmarkCan`, $c < a$ so stationary orbits exist for all $0 < \phi_0 < \phi^*$. -/
theorem benchmarkCan_exists_stationaryOrbit_of_lt_balancingAngle {φ0 : ℝ} (h0 : 0 < φ0)
    (h1 : φ0 < benchmarkCan.balancingAngle) :
    ∃ Ψe > 0, ∃ Θe, benchmarkCan.isStationaryOrbit Ψe Θe 0 φ0 := by
  have hc_lt_a : benchmarkCan.c < benchmarkCan.a := by rw [c_def, a_def]; simp; norm_num
  have hlt : benchmarkCan.balancingAngle <
      Real.arctan (benchmarkCan.a / (benchmarkCan.c * benchmarkCan.h)) := by
    rw [balancingAngle_def, Real.arctan_lt_arctan_iff,
      div_lt_div_iff₀ benchmarkCan.h_pos (mul_pos benchmarkCan.c_pos benchmarkCan.h_pos)]
    nlinarith [benchmarkCan.h_pos]
  exact benchmarkCan.exists_stationaryOrbit_of_lt_min h0 (lt_min h1 (h1.trans hlt))

end SteadyStates

end RockingCan

/-! ### Source Discrepancy Counterexamples on `benchmarkCan` -/
/-- On `RockingCan.benchmarkCan` at $\phi = \phi^*$, $\Psi_e = 1$, solving the misprinted relation
$(a - c)\cos\phi^* \Psi_e - c\Theta_e = 0$ fails to satisfy `isBalancedSteadyState`. -/
theorem printed_S_bal_relation_ne_benchmark :
    let can := RockingCan.benchmarkCan
    let Ψe : ℝ := 1
    let Θe : ℝ := (can.a - can.c) * Real.cos can.balancingAngle * Ψe / can.c
    (Ψe * Real.sin can.balancingAngle *
        ((can.a - can.c) * Real.cos can.balancingAngle * Ψe - can.c * Θe) = 0) ∧
      ¬ can.isBalancedSteadyState Ψe Θe 0 can.balancingAngle ∧
      can.nondimPhiRHS Ψe Θe can.balancingAngle ≠ 0 := by
  intro can Ψe Θe
  have hc : can.c ≠ 0 := can.c_pos.ne'; have hsin := can.sin_balancingAngle_pos.ne'
  have hcos := can.cos_balancingAngle_pos.ne'
  have hc_lt_a : can.c < can.a := by
    dsimp [can]; rw [RockingCan.c_def, RockingCan.a_def]; simp; norm_num
  have hden : can.cP + can.h ^ 2 ≠ 0 := by linarith [can.cP_pos, sq_nonneg can.h]
  have hdiff : can.cP + can.h ^ 2 - can.c ≠ 0 := by
    rw [RockingCan.cP_def]; linarith [sq_nonneg can.h]
  have hneq : (can.a - can.c) * Real.cos can.balancingAngle * (can.cP + can.h ^ 2 - can.c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hc_lt_a.ne') hcos) hdiff
  refine ⟨by dsimp [Θe]; field_simp [hc]; ring, ?_, ?_⟩
  · intro hbal
    have hsol := (can.isBalancedSteadyState_iff_of_precess_ne_zero one_ne_zero Θe).mp hbal
    dsimp only [Θe, Ψe] at hsol; rw [mul_one, div_eq_div_iff hc hden] at hsol
    exact hneq (by linear_combination hsol)
  · intro hrhs
    have h0 := (can.nondimPhiRHS_balancingAngle_eq_zero_iff Ψe Θe).mp hrhs
    simp only [mul_eq_zero, Ψe, one_ne_zero, hsin, false_or, sub_eq_zero] at h0
    dsimp only [Θe] at h0; rw [mul_one, mul_div_assoc', eq_div_iff hc] at h0
    exact hneq (by linear_combination -h0)
/-- On `RockingCan.benchmarkCan`, replacing $c_p + h^2$ by $h (h + c_p)$ produces the wrong
characteristic polynomial at $\Theta_e = 1$ and misclassifies $\Theta_e = 9 / 10$ as centre-like
when its true linearized eigenvalues are real and nonzero. -/
theorem printed_eigenvalue_ne_benchmark :
    let can := RockingCan.benchmarkCan
    let printedEigenSq : ℝ → ℝ := fun Θe ↦
      (Real.sqrt (can.h ^ 2 + 1) - Θe ^ 2 * can.cP * can.h * can.k * (can.h + can.cP)) /
        (can.aP + 1)
    printedEigenSq 1 ≠ can.straightLineEigenSq 1 ∧
      (can.steadyStraightJacobian 1).charpoly ≠
        Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (printedEigenSq 1)) ∧
      printedEigenSq (9 / 10) < 0 ∧ 0 < can.straightLineEigenSq (9 / 10) := by
  intro can printedEigenSq
  have haP1 : 0 < can.aP + 1 := by linarith [can.aP_pos]
  have hh_val : can.h = 109 / 74 := by dsimp [can]; rw [RockingCan.h_def]; simp; norm_num
  have ha_val : can.a = 69700 / 58867 := by dsimp [can]; rw [RockingCan.a_def]; simp; norm_num
  have hc_val : can.c = 58900 / 58867 := by dsimp [can]; rw [RockingCan.c_def]; simp; norm_num
  have haP_val : can.aP = 789683 / 235468 := by
    rw [RockingCan.aP_def, ha_val, hh_val]; norm_num
  have hcP_val : can.cP = 117767 / 58867 := by rw [RockingCan.cP_def, hc_val]; norm_num
  have hk_val : can.k = 138690652 / 629244483 := by
    rw [RockingCan.k_def, ha_val, hc_val, haP_val]; norm_num
  have hsq_lo : (178 / 100 : ℝ) < Real.sqrt (can.h ^ 2 + 1) := by
    rw [hh_val, Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_hi : Real.sqrt (can.h ^ 2 + 1) < (1781 / 1000 : ℝ) := by
    rw [hh_val, Real.sqrt_lt' (by norm_num)]; norm_num
  have hneq1 : printedEigenSq 1 ≠ can.straightLineEigenSq 1 := by
    intro heq; dsimp only [printedEigenSq] at heq
    rw [RockingCan.straightLineEigenSq_def, div_left_inj₀ haP1.ne'] at heq
    have hpos : 0 < can.cP * can.k * ((can.h - 1) * can.cP) :=
      mul_pos (mul_pos can.cP_pos can.k_pos) (mul_pos (by rw [hh_val]; norm_num) can.cP_pos)
    linarith
  refine ⟨hneq1, ?_, ?_, ?_⟩
  · intro hcp
    rw [can.steadyStraightJacobian_charpoly 1] at hcp
    have hdiv := mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) hcp
    have h2 := congr_arg (Polynomial.eval 0) hdiv
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, neg_inj] at h2
    exact hneq1 h2.symm
  · dsimp only [printedEigenSq]
    rw [div_lt_iff₀ haP1, zero_mul, sub_lt_zero, hk_val, hh_val, hcP_val]
    rw [hh_val] at hsq_hi
    linarith
  · rw [RockingCan.straightLineEigenSq_def, div_pos_iff_of_pos_right haP1, sub_pos, hk_val,
      hh_val, hcP_val]
    rw [hh_val] at hsq_lo
    linarith
/-- On `RockingCan.benchmarkCan` at $\phi_0 = \pi / 8$, the printed $+ c h \sin^2 \phi_0$
denominator differs from the exact $- c h \sin^2 \phi_0$ denominator and fails `isSteadyState`. -/
theorem printed_S_rest_denom_ne_benchmark :
    let can := RockingCan.benchmarkCan
    let φ0 : ℝ := Real.pi / 8
    let denTrue := can.a * Real.sin φ0 * Real.cos φ0 - can.c * can.h * Real.sin φ0 ^ 2
    let denPrint := can.a * Real.sin φ0 * Real.cos φ0 + can.c * can.h * Real.sin φ0 ^ 2
    let Ψe := Real.sqrt ((Real.cos φ0 - can.h * Real.sin φ0) / denPrint)
    let Θe := -Ψe * (Real.cos φ0 - can.h * Real.sin φ0)
    denPrint ≠ denTrue ∧
      Ψe ^ 2 = (Real.cos φ0 - can.h * Real.sin φ0) / denPrint ∧
      ¬ can.isSteadyState Ψe Θe 0 φ0 := by
  intro can φ0 denTrue denPrint Ψe Θe
  have hφ0 : φ0 = Real.pi / 8 := rfl
  have hsin : 0 < Real.sin φ0 :=
    Real.sin_pos_of_pos_of_lt_pi (by rw [hφ0]; positivity) (by rw [hφ0]; linarith [Real.pi_pos])
  have hcos : 0 < Real.cos φ0 :=
    Real.cos_pos_of_mem_Ioo ⟨by rw [hφ0]; linarith [Real.pi_pos],
      by rw [hφ0]; linarith [Real.pi_pos]⟩
  have hsin_lt : Real.sin φ0 < 1 / 2 := by
    rw [← Real.sin_pi_div_six, hφ0]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hh_lt : can.h < Real.sqrt 3 := by
    have hh_sq : can.h ^ 2 < 3 := by dsimp [can]; rw [RockingCan.h_def]; simp; norm_num
    rw [← Real.sqrt_sq can.h_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hh_sq
  have hcos_gt : Real.sqrt 3 / 2 < Real.cos φ0 := by
    rw [← Real.cos_pi_div_six, hφ0]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hnum : 0 < Real.cos φ0 - can.h * Real.sin φ0 := by
    have : can.h * Real.sin φ0 < Real.sqrt 3 * (1 / 2) :=
      mul_lt_mul' hh_lt.le hsin_lt hsin.le (by positivity)
    linarith
  have hdenP : 0 < denPrint :=
    add_pos (mul_pos (mul_pos can.a_pos hsin) hcos)
      (mul_pos (mul_pos can.c_pos can.h_pos) (sq_pos_of_pos hsin))
  have hdiff_pos : 0 < denPrint - denTrue := by
    rw [show denPrint - denTrue = 2 * can.c * can.h * Real.sin φ0 ^ 2 by
      dsimp [denPrint, denTrue]; ring]
    exact mul_pos (mul_pos (mul_pos two_pos can.c_pos) can.h_pos) (sq_pos_of_pos hsin)
  have hsq : Ψe ^ 2 = (Real.cos φ0 - can.h * Real.sin φ0) / denPrint :=
    Real.sq_sqrt (div_pos hnum hdenP).le
  refine ⟨by linarith, hsq, fun hss ↦ ?_⟩
  have hrhs := (can.nondimPhiRHS_stationary_eq_zero_iff rfl).mp hss.2
  rw [show can.a * Real.sin φ0 * Real.cos φ0 - can.c * can.h * Real.sin φ0 ^ 2 = denTrue by rfl,
    hsq, div_mul_eq_mul_div, div_eq_iff hdenP.ne'] at hrhs
  have hzero : (Real.cos φ0 - can.h * Real.sin φ0) * (denTrue - denPrint) = 0 := by
    linear_combination hrhs
  rcases mul_eq_zero.mp hzero with h1 | h2 <;> linarith
/-- On `RockingCan.benchmarkCan`, stationary orbits also exist at $\phi_0 = \pi / 4 > \phi^*$,
disproving the claim that $S_{\mathrm{rest}}$ only exists for $\phi_0 < \phi^*$. -/
theorem printed_S_rest_existence_gt_balancingAngle_benchmark :
    let can := RockingCan.benchmarkCan
    let φ0 : ℝ := Real.pi / 4
    can.balancingAngle < φ0 ∧ ∃ Ψe > 0, ∃ Θe, can.isStationaryOrbit Ψe Θe 0 φ0 := by
  intro can φ0
  have hh_val : can.h = 109 / 74 := by dsimp [can]; rw [RockingCan.h_def]; simp; norm_num
  have ha_val : can.a = 69700 / 58867 := by dsimp [can]; rw [RockingCan.a_def]; simp; norm_num
  have hc_val : can.c = 58900 / 58867 := by dsimp [can]; rw [RockingCan.c_def]; simp; norm_num
  have hbal : can.balancingAngle < φ0 := by
    rw [RockingCan.balancingAngle_def, show φ0 = Real.arctan 1 by simp [φ0, Real.arctan_one],
      Real.arctan_lt_arctan_iff, hh_val]; norm_num
  have hs4 : Real.sin φ0 = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hc4 : Real.cos φ0 = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hnum_neg : Real.cos φ0 - can.h * Real.sin φ0 < 0 := by
    rw [hs4, hc4, hh_val]; nlinarith [Real.sqrt_pos.mpr two_pos]
  have hden_neg : can.a * Real.sin φ0 * Real.cos φ0 - can.c * can.h * Real.sin φ0 ^ 2 < 0 := by
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hs4, hc4, mul_assoc, ← sq, hsq2, ha_val, hc_val, hh_val]; norm_num
  exact ⟨hbal, can.exists_stationaryOrbit_of_pos_ratio (div_pos_of_neg_of_neg hnum_neg hden_neg)⟩

/-- Discrepancy in `main.tex` line 465: on `RockingCan.benchmarkCan` ($a \ne c$), the branch
$S_{\mathrm{bal}}$ contains no state with $\Theta_e = 0$ and $\Psi_e \ne 0$. -/
theorem not_isBalancedSteadyState_zero_spin_benchmark {Ψe : ℝ} (hΨ : Ψe ≠ 0) (Φ φ : ℝ) :
    ¬ RockingCan.benchmarkCan.isBalancedSteadyState Ψe 0 Φ φ := by
  refine RockingCan.benchmarkCan.not_isBalancedSteadyState_zero_spin_of_a_ne_c ?_ hΨ Φ φ
  rw [RockingCan.a_def, RockingCan.c_def]; simp

end Papers.arxiv_2302_08335
