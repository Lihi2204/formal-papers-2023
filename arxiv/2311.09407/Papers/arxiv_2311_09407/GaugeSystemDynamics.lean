module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Paulin Fuente, Carlos Manuel López
   Arellano, Jaime Manuel Cabrera, "Singular Lagrangians and the Faddeev-Jackiw Formalism in
   Classical Mechanics", arXiv:2311.09407 (v1), https://arxiv.org/abs/2311.09407, DOI:
   https://doi.org/10.1007/s10773-024-05626-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_09407.GaugeSystemConstraints

import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.ConstraintReduction
import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.GaugeSymmetry
import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.PoissonBracket
import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Variational
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Brown's Gauge System: Gauge Fixing, Generalized Brackets, Dynamics, and Castellani Invariance

Formalization under standard Lean axioms of the second half of Section 3 (Gauge system,
`\label{43}`–`\label{53}`, lines 483–574) of Jorge Paulin Fuente, Carlos Manuel López Arellano,
and Jaime Manuel Cabrera, *Singular Lagrangians and the Faddeev-Jackiw Formalism in Classical
Mechanics* (`Main.tex`, `arXiv:2311.09407v1`).

## Main declarations

- **Brown's gauge-fixing conditions and second-extended 10D system (`\label{43}`–`\label{45}`)**:
  `gaugeSystemPhi1`, `gaugeSystemPhi2`, `gaugeSystemGaugeFixingVec`,
  `partialDeriv_gaugeSystemGaugeFixingVec`, `gaugeSystemOneForm2`, `gaugeSystemOneForm2_eq`,
  `gaugeSystemReducedPotential`, `gaugeSystemPotential2`,
  `gaugeSystemPotential2_eq_reducedPotential`, `partialDeriv_gaugeSystemPotential2`,
  `grad_gaugeSystemPotential2`, `faddeevJackiwLagrangian_gaugeSystem2`,
  `gaugeSystemFullSurface_iff`, `gaugeSystemPotential2_eq_bnwLift1`,
  `gaugeSystemPotential2_eq_potential0`.
- **Invertible $10 \times 10$ symplectic matrix, exact rational inverse, and FJ brackets
  (`\label{46}`–`\label{47}`)**:
  `gaugeSystemSymplectic2`, `faddeevJackiwMatrix_gaugeSystemOneForm2`,
  `det_gaugeSystemSymplectic2`, `det_faddeevJackiwMatrix_gaugeSystemOneForm2_ne_zero`,
  `gaugeSystemInverse2`, `gaugeSystemSymplectic2_mul_inverse2`,
  `gaugeSystemInverse2_mul_symplectic2`, `faddeevJackiwBracketMatrix_gaugeSystemOneForm2`,
  `isPoissonOperatorField_gaugeSystemOneForm2`, `gaugeSystemBracket_q1_q3`,
  `gaugeSystemBracket_q1_p4`, `gaugeSystemBracket_q2_q3`, `gaugeSystemBracket_q2_p4`,
  `gaugeSystemBracket_q3_q4`, `gaugeSystemBracket_q4_p4`, `gaugeSystemBracket_q4_p2`,
  `gaugeSystemBracket_p2_q4`.
- **Reduced equations of motion and closed-form harmonic trajectories**:
  `noncanonicalHamiltonianVec_gaugeSystemPotential2`, `gaugeSystemHamiltonianVec2_q4`,
  `gaugeSystemHamiltonianVec2_p2`, `gaugeSystemHamiltonianVec_bnwLift1_phys_eq`,
  `gaugeSystemHamiltonianVec_bnwLift1_q4`, `gaugeSystemHamiltonianVec_bnwLift1_p2`,
  `gaugeSystemSolQ4`, `gaugeSystemSolP2`, `hasDerivAt_gaugeSystemSolQ4`,
  `hasDerivAt_gaugeSystemSolP2`, `gaugeSystemSol10`, `gaugeSystemSol10_constraints`,
  `faddeevJackiwEOM_gaugeSystemSol10`.
- **Montani–Wotzasek gauge zero modes and Castellani second-order invariance
  (`\label{52}`–`\label{53}`)**:
  `gaugeSystemGaugeMode1`, `gaugeSystemGaugeMode2`, `linearIndependent_gaugeSystemGaugeModes`,
  `mulVec_gaugeSystemSymplectic1_eq_zero_iff`,
  `transpose_mulVec_gaugeSystemSymplectic1_eq_zero_iff`, `isGaugeZeroMode_gaugeSystemGaugeMode1`,
  `isGaugeZeroMode_gaugeSystemGaugeMode2`, `gaugeSystemDelta1`, `gaugeSystemDeltaQ`,
  `gaugeSystemDelta1_coord_eq_deltaQ`, `faddeevJackiwLagrangian_gaugeSystem1_gauge_eq`,
  `faddeevJackiwEOM_gaugeSystem1_gauge_iff`, `gaugeSystemLagrangian_gauge_sub`,
  `gaugeSystemLagrangian_gauge_eq_of_castellani`,
  `eulerLagrange_gaugeSystemLagrangian_gauge_iff_of_castellani`,
  `castellani_of_eulerLagrange_gaugeSystemLagrangian`, `gaugeSystemSecondOrderSol`,
  `eulerLagrange_gaugeSystemSecondOrderSol`, `eulerLagrange_gaugeSystemLagrangian_zero`,
  `gaugeSystemLagrangian_const_eps2_eq_two`, `not_eulerLagrange_gaugeSystemLagrangian_const_eps2`.

## Source correspondence

From `Main.tex` (`arXiv:2311.09407v1`, Section 3, lines 483–574):
`\label{43}` (`gaugeSystemPhi1`, `gaugeSystemPhi2`, `gaugeSystemGaugeFixingVec`);
`\label{44}`–`\label{45}` (`gaugeSystemOneForm2`, `faddeevJackiwLagrangian_gaugeSystem2`,
`gaugeSystemReducedPotential`, `gaugeSystemPotential2`, `gaugeSystemPotential2_eq_bnwLift1`,
`gaugeSystemPotential2_eq_potential0`); `\label{46}`–`\label{47}` (`gaugeSystemSymplectic2`,
`det_gaugeSystemSymplectic2`, `gaugeSystemInverse2`, `isPoissonOperatorField_gaugeSystemOneForm2`,
`gaugeSystemBracket_q1_q3`, `gaugeSystemBracket_q1_p4`, `gaugeSystemBracket_q2_q3`,
`gaugeSystemBracket_q2_p4`, `gaugeSystemBracket_q3_q4`, `gaugeSystemBracket_q4_p4`,
`gaugeSystemBracket_q4_p2`); lines 548–557 & `\label{51}` (`gaugeSystemHamiltonianVec2_q4`,
`gaugeSystemHamiltonianVec2_p2`, `gaugeSystemSolQ4`, `gaugeSystemSolP2`, `gaugeSystemSol10`,
`faddeevJackiwEOM_gaugeSystemSol10`); `\label{52}`–`\label{53}` & lines 569–573
(`gaugeSystemGaugeMode1`, `gaugeSystemGaugeMode2`, `gaugeSystemDelta1`, `gaugeSystemDeltaQ`,
`faddeevJackiwLagrangian_gaugeSystem1_gauge_eq`, `faddeevJackiwEOM_gaugeSystem1_gauge_iff`,
`gaugeSystemLagrangian_gauge_sub`,
`eulerLagrange_gaugeSystemLagrangian_gauge_iff_of_castellani`).

## Formalization Notes

In `Main.tex` lines 569–573 (`arXiv:2311.09407v1`), the coordinate transformation rules
$\delta q_1 = 2\epsilon^2(t)$, $\delta q_2 = -\epsilon^2(t)$,
$\delta q_3 = 2\epsilon^1(t) + \epsilon^2(t)$, $\delta q_4 = -\epsilon^2(t)$ with independent
arbitrary time functions $\epsilon^1(t), \epsilon^2(t)$ leave the first-extended 8D
Faddeev–Jackiw Lagrangian $\mathcal{L}^{(1)}$ and its first-order equations of motion strictly
invariant (`faddeevJackiwLagrangian_gaugeSystem1_gauge_eq`,
`faddeevJackiwEOM_gaugeSystem1_gauge_iff`), because in $\mathcal{L}^{(1)}$ the variation of the
Lagrange multiplier $\delta \lambda^2 = -2\epsilon^1(t)$ compensates $\delta \dot{q}_3$. For the
original second-order singular Lagrangian $L(q, \dot{q})$ without auxiliary
multipliers, however, $L(q + \delta q, \dot{q} + \delta\dot{q}) - L(q, \dot{q}) =
2(\epsilon^2 + \dot{\epsilon}^1)(q_1 + \dot{q}_2 + \dot{q}_3) + 2(\epsilon^2 + \dot{\epsilon}^1)^2$
(`gaugeSystemLagrangian_gauge_sub`), so invariance of $L$ and of its second-order Euler–Lagrange
equations holds if and only if the Castellani relation $\epsilon^2(t) = -\dot{\epsilon}^1(t)$ is
imposed (`eulerLagrange_gaugeSystemLagrangian_gauge_iff_of_castellani`,
`castellani_of_eulerLagrange_gaugeSystemLagrangian`); for $\epsilon^1 = 0$ and $\epsilon^2 = 1$
on the stationary trajectory $q = 0$, $L$ shifts from `0` to `2` and the Euler–Lagrange equation
fails at $t = 0$ (`gaugeSystemLagrangian_const_eps2_eq_two`,
`not_eulerLagrange_gaugeSystemLagrangian_const_eps2`).
-/

public section

namespace Papers.arxiv_2311_09407

open Dynamics PaperLib.Dynamics
open scoped Matrix

private lemma gsd_diff_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
  differentiableAt_apply (𝕜 := ℝ) j x

private lemma gsd_pd_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [partialDeriv_coord_self]; simp
  · rw [partialDeriv_coord_of_ne hij]; simp [hij]

private lemma gsd_pd_sq {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i f x := by
  rw [show (fun y ↦ f y ^ 2) = fun y ↦ f y * f y from funext fun y ↦ sq (f y),
    partialDeriv_mul i hf hf]; ring

private lemma gsd_fin2_cases (α : Fin 2) : α = 0 ∨ α = 1 := by fin_cases α <;> decide

private lemma gsd_fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma gsd_fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> decide

private lemma gsd_fin8_cases (I : Fin (6 + 2)) :
    I = 0 ∨ I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 ∨ I = 6 ∨ I = 7 := by
  fin_cases I <;> decide

private lemma gsd_fin10_cases (K : Fin ((6 + 2) + 2)) :
    K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 := by
  fin_cases K <;> decide

private lemma gsd_fin10_add_cases (K : Fin ((6 + 2) + 2)) :
    (∃ I : Fin (6 + 2), K = Fin.castAdd 2 I) ∨
      (∃ α : Fin 2, K = Fin.natAdd (6 + 2) α) := by
  rcases gsd_fin10_cases K with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inl ⟨5, rfl⟩
  · exact Or.inl ⟨6, rfl⟩
  · exact Or.inl ⟨7, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

private lemma gsd_sum_fin8 (f : Fin (6 + 2) → ℝ) :
    ∑ K : Fin (6 + 2), f K = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Fin.sum_univ_add, Fin.sum_univ_six, Fin.sum_univ_two]
  change (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) + (f 6 + f 7) = _; ring

private lemma gsd_sum_fin10 (f : Fin ((6 + 2) + 2) → ℝ) :
    ∑ K : Fin ((6 + 2) + 2), f K =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_six, Fin.sum_univ_two, Fin.sum_univ_two]
  change ((f 0 + f 1 + f 2 + f 3 + f 4 + f 5) + (f 6 + f 7)) + (f 8 + f 9) = _; ring

/-! ### 1. Brown's gauge-fixing conditions and second-extended 10D system -/

section GaugeFixingExtension

/-- Brown's first gauge-fixing function $\Phi_1(z) = q_1 - q_2$ on `Fin (6 + 2) → ℝ`. -/
def gaugeSystemPhi1 (z : Fin (6 + 2) → ℝ) : ℝ := z 0 - z 1

theorem gaugeSystemPhi1_def (z : Fin (6 + 2) → ℝ) : gaugeSystemPhi1 z = z 0 - z 1 := (rfl)

@[simp, grind =] theorem gaugeSystemPhi1_apply (z : Fin (6 + 2) → ℝ) :
    gaugeSystemPhi1 z = z 0 - z 1 := (rfl)

/-- Coordinate partial derivatives of `gaugeSystemPhi1`. -/
theorem partialDeriv_gaugeSystemPhi1 (J : Fin (6 + 2)) (z : Fin (6 + 2) → ℝ) :
    partialDeriv J gaugeSystemPhi1 z = (![1, -1, 0, 0, 0, 0, 0, 0] : Fin (6 + 2) → ℝ) J := by
  rw [show gaugeSystemPhi1 = fun y : Fin (6 + 2) → ℝ ↦ y 0 - y 1 from
      funext fun y ↦ gaugeSystemPhi1_apply y,
    partialDeriv_sub J (gsd_diff_coord 0 z) (gsd_diff_coord 1 z),
    gsd_pd_coord J 0 z, gsd_pd_coord J 1 z]
  rcases gsd_fin8_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Brown's second gauge-fixing function $\Phi_2(z) = q_3 + p_4$ on `Fin (6 + 2) → ℝ`. -/
def gaugeSystemPhi2 (z : Fin (6 + 2) → ℝ) : ℝ := z 2 + z 5

theorem gaugeSystemPhi2_def (z : Fin (6 + 2) → ℝ) : gaugeSystemPhi2 z = z 2 + z 5 := (rfl)

@[simp, grind =] theorem gaugeSystemPhi2_apply (z : Fin (6 + 2) → ℝ) :
    gaugeSystemPhi2 z = z 2 + z 5 := (rfl)

/-- Coordinate partial derivatives of `gaugeSystemPhi2`. -/
theorem partialDeriv_gaugeSystemPhi2 (J : Fin (6 + 2)) (z : Fin (6 + 2) → ℝ) :
    partialDeriv J gaugeSystemPhi2 z = (![0, 0, 1, 0, 0, 1, 0, 0] : Fin (6 + 2) → ℝ) J := by
  rw [show gaugeSystemPhi2 = fun y : Fin (6 + 2) → ℝ ↦ y 2 + y 5 from
      funext fun y ↦ gaugeSystemPhi2_apply y,
    partialDeriv_add J (gsd_diff_coord 2 z) (gsd_diff_coord 5 z),
    gsd_pd_coord J 2 z, gsd_pd_coord J 5 z]
  rcases gsd_fin8_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Two-component gauge-fixing vector $\Phi = (\Phi_1, \Phi_2)$ on `Fin (6 + 2) → ℝ`. -/
def gaugeSystemGaugeFixingVec (z : Fin (6 + 2) → ℝ) : Fin 2 → ℝ :=
  ![gaugeSystemPhi1 z, gaugeSystemPhi2 z]

theorem gaugeSystemGaugeFixingVec_def (z : Fin (6 + 2) → ℝ) :
    gaugeSystemGaugeFixingVec z = ![gaugeSystemPhi1 z, gaugeSystemPhi2 z] := (rfl)

@[simp, grind =] theorem gaugeSystemGaugeFixingVec_apply (z : Fin (6 + 2) → ℝ) (α : Fin 2) :
    gaugeSystemGaugeFixingVec z α =
      (![gaugeSystemPhi1 z, gaugeSystemPhi2 z] : Fin 2 → ℝ) α := (rfl)

/-- `gaugeSystemGaugeFixingVec` is differentiable everywhere on `Fin (6 + 2) → ℝ`. -/
theorem differentiable_gaugeSystemGaugeFixingVec :
    Differentiable ℝ gaugeSystemGaugeFixingVec := by
  rw [differentiable_pi]; intro α z
  rcases gsd_fin2_cases α with rfl | rfl
  · rw [show (fun y ↦ gaugeSystemGaugeFixingVec y 0) = fun y ↦ y 0 - y 1 from
      funext fun y ↦ by rw [gaugeSystemGaugeFixingVec_apply, gaugeSystemPhi1_apply]; rfl]
    exact (gsd_diff_coord 0 z).fun_sub (gsd_diff_coord 1 z)
  · rw [show (fun y ↦ gaugeSystemGaugeFixingVec y 1) = fun y ↦ y 2 + y 5 from
      funext fun y ↦ by rw [gaugeSystemGaugeFixingVec_apply, gaugeSystemPhi2_apply]; rfl]
    exact (gsd_diff_coord 2 z).fun_add (gsd_diff_coord 5 z)

/-- Coordinate partial derivatives of `gaugeSystemGaugeFixingVec`. -/
theorem partialDeriv_gaugeSystemGaugeFixingVec (α : Fin 2) (J : Fin (6 + 2))
    (z : Fin (6 + 2) → ℝ) :
    partialDeriv J (fun y ↦ gaugeSystemGaugeFixingVec y α) z =
      if α = 0 then (![1, -1, 0, 0, 0, 0, 0, 0] : Fin (6 + 2) → ℝ) J
      else (![0, 0, 1, 0, 0, 1, 0, 0] : Fin (6 + 2) → ℝ) J := by
  rcases gsd_fin2_cases α with rfl | rfl
  · rw [show (fun y ↦ gaugeSystemGaugeFixingVec y 0) = gaugeSystemPhi1 from
      funext fun y ↦ by rw [gaugeSystemGaugeFixingVec_apply]; rfl,
      partialDeriv_gaugeSystemPhi1]; simp
  · rw [show (fun y ↦ gaugeSystemGaugeFixingVec y 1) = gaugeSystemPhi2 from
      funext fun y ↦ by rw [gaugeSystemGaugeFixingVec_apply]; rfl,
      partialDeriv_gaugeSystemPhi2]; simp

/-- Gauge-fixed 10D canonical one-form $a^{(2)}$ on `Fin ((6 + 2) + 2) → ℝ` with coordinates
`(q₁, q₂, q₃, q₄, p₃, p₄, λ¹, λ², η¹, η²)`. -/
def gaugeSystemOneForm2 : (Fin ((6 + 2) + 2) → ℝ) → Fin ((6 + 2) + 2) → ℝ :=
  bnwExtendedOneForm gaugeSystemOneForm1 gaugeSystemGaugeFixingVec

theorem gaugeSystemOneForm2_def :
    gaugeSystemOneForm2 = bnwExtendedOneForm gaugeSystemOneForm1 gaugeSystemGaugeFixingVec := (rfl)

@[simp, grind =] theorem gaugeSystemOneForm2_castAdd (w : Fin ((6 + 2) + 2) → ℝ)
    (I : Fin (6 + 2)) :
    gaugeSystemOneForm2 w (Fin.castAdd 2 I) = gaugeSystemOneForm1 (bnwPhys w) I :=
  bnwExtendedOneForm_castAdd _ _ w I

@[simp, grind =] theorem gaugeSystemOneForm2_natAdd (w : Fin ((6 + 2) + 2) → ℝ) (α : Fin 2) :
    gaugeSystemOneForm2 w (Fin.natAdd (6 + 2) α) = gaugeSystemGaugeFixingVec (bnwPhys w) α :=
  bnwExtendedOneForm_natAdd _ _ w α

/-- Explicit 10-tuple evaluation of `gaugeSystemOneForm2`. -/
theorem gaugeSystemOneForm2_eq (w : Fin ((6 + 2) + 2) → ℝ) :
    gaugeSystemOneForm2 w =
      ![0, w 4 - w 5, w 4, w 5, 0, 0, 2 * (w 0 + w 1 + w 3),
        w 0 + w 1 + w 3 + w 4, w 0 - w 1, w 2 + w 5] := by
  ext K
  rcases gsd_fin10_cases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : Fin ((6 + 2) + 2)) = Fin.castAdd 2 (Fin.castAdd 2 0) from rfl,
      gaugeSystemOneForm2_castAdd, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (1 : Fin ((6 + 2) + 2)) = Fin.castAdd 2 (Fin.castAdd 2 1) from rfl,
      gaugeSystemOneForm2_castAdd, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (2 : Fin ((6 + 2) + 2)) = Fin.castAdd 2 (Fin.castAdd 2 2) from rfl,
      gaugeSystemOneForm2_castAdd, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (3 : Fin ((6 + 2) + 2)) = Fin.castAdd 2 (Fin.castAdd 2 3) from rfl,
      gaugeSystemOneForm2_castAdd, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (4 : Fin ((6 + 2) + 2)) = Fin.castAdd 2 (Fin.castAdd 2 4) from rfl,
      gaugeSystemOneForm2_castAdd, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (5 : Fin ((6 + 2) + 2)) = Fin.castAdd 2 (Fin.castAdd 2 5) from rfl,
      gaugeSystemOneForm2_castAdd, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (6 : Fin ((6 + 2) + 2)) = Fin.castAdd 2 (Fin.natAdd 6 0) from rfl,
      gaugeSystemOneForm2_castAdd, gaugeSystemOneForm1_natAdd]; simp
  · rw [show (7 : Fin ((6 + 2) + 2)) = Fin.castAdd 2 (Fin.natAdd 6 1) from rfl,
      gaugeSystemOneForm2_castAdd, gaugeSystemOneForm1_natAdd]; simp
  · rw [show (8 : Fin ((6 + 2) + 2)) = Fin.natAdd (6 + 2) 0 from rfl,
      gaugeSystemOneForm2_natAdd]; simp
  · rw [show (9 : Fin ((6 + 2) + 2)) = Fin.natAdd (6 + 2) 1 from rfl,
      gaugeSystemOneForm2_natAdd]; simp

/-- `gaugeSystemOneForm2` is differentiable everywhere on `Fin ((6 + 2) + 2) → ℝ`. -/
theorem differentiable_gaugeSystemOneForm2 : Differentiable ℝ gaugeSystemOneForm2 := by
  have hphys : Differentiable ℝ (bnwPhys : (Fin ((6 + 2) + 2) → ℝ) → Fin (6 + 2) → ℝ) := by
    rw [differentiable_pi]; intro I w
    rw [show (fun y : Fin ((6 + 2) + 2) → ℝ ↦ bnwPhys y I) = fun y ↦ y (Fin.castAdd 2 I) from
      funext fun y ↦ bnwPhys_apply y I]
    exact gsd_diff_coord (Fin.castAdd 2 I) w
  rw [differentiable_pi]; intro K w
  rcases gsd_fin10_add_cases K with ⟨I, rfl⟩ | ⟨α, rfl⟩
  · simp only [gaugeSystemOneForm2_castAdd]
    exact ((differentiable_pi.mp differentiable_gaugeSystemOneForm1 I) (bnwPhys w)).comp w
      (hphys w)
  · simp only [gaugeSystemOneForm2_natAdd]
    exact ((differentiable_pi.mp differentiable_gaugeSystemGaugeFixingVec α) (bnwPhys w)).comp w
      (hphys w)

/-- Reduced two-variable symplectic potential
$V_{\mathrm{red}}(q_4, p_2) = \frac{1}{2}(p_2^2 + \frac{9}{4} q_4^2)$. -/
noncomputable def gaugeSystemReducedPotential (q₄ p₂ : ℝ) : ℝ :=
  1 / 2 * (p₂ ^ 2 + 9 / 4 * q₄ ^ 2)

theorem gaugeSystemReducedPotential_def (q₄ p₂ : ℝ) :
    gaugeSystemReducedPotential q₄ p₂ = 1 / 2 * (p₂ ^ 2 + 9 / 4 * q₄ ^ 2) := (rfl)

@[simp, grind =] theorem gaugeSystemReducedPotential_apply (q₄ p₂ : ℝ) :
    gaugeSystemReducedPotential q₄ p₂ = 1 / 2 * (p₂ ^ 2 + 9 / 4 * q₄ ^ 2) := (rfl)

/-- Second-extended 10D symplectic potential
$V^{(2)}(w) = \frac{1}{2}[(p_3 - p_4)^2 + \frac{9}{4} q_4^2]$ on `Fin ((6 + 2) + 2) → ℝ`
(recalling $p_2 = p_3 - p_4$). -/
noncomputable def gaugeSystemPotential2 (w : Fin ((6 + 2) + 2) → ℝ) : ℝ :=
  1 / 2 * ((w 4 - w 5) ^ 2 + 9 / 4 * w 3 ^ 2)

theorem gaugeSystemPotential2_def (w : Fin ((6 + 2) + 2) → ℝ) :
    gaugeSystemPotential2 w = 1 / 2 * ((w 4 - w 5) ^ 2 + 9 / 4 * w 3 ^ 2) := (rfl)

@[simp, grind =] theorem gaugeSystemPotential2_apply (w : Fin ((6 + 2) + 2) → ℝ) :
    gaugeSystemPotential2 w = 1 / 2 * ((w 4 - w 5) ^ 2 + 9 / 4 * w 3 ^ 2) := (rfl)

/-- `gaugeSystemPotential2 w` equals `gaugeSystemReducedPotential (w 3) (w 4 - w 5)`. -/
theorem gaugeSystemPotential2_eq_reducedPotential (w : Fin ((6 + 2) + 2) → ℝ) :
    gaugeSystemPotential2 w = gaugeSystemReducedPotential (w 3) (w 4 - w 5) := (rfl)

/-- `gaugeSystemPotential2` is differentiable everywhere on `Fin ((6 + 2) + 2) → ℝ`. -/
theorem differentiable_gaugeSystemPotential2 : Differentiable ℝ gaugeSystemPotential2 := by
  intro w
  have hsub := (gsd_diff_coord 4 w).fun_sub (gsd_diff_coord 5 w)
  have hsq1 : DifferentiableAt ℝ (fun y : Fin ((6 + 2) + 2) → ℝ ↦ (y 4 - y 5) ^ 2) w := by
    rw [show (fun y : Fin ((6 + 2) + 2) → ℝ ↦ (y 4 - y 5) ^ 2) =
      fun y ↦ (y 4 - y 5) * (y 4 - y 5) from funext fun y ↦ sq _]
    exact hsub.fun_mul hsub
  have hsq2 : DifferentiableAt ℝ (fun y : Fin ((6 + 2) + 2) → ℝ ↦ y 3 ^ 2) w := by
    rw [show (fun y : Fin ((6 + 2) + 2) → ℝ ↦ y 3 ^ 2) = fun y ↦ y 3 * y 3 from
      funext fun y ↦ sq _]
    exact (gsd_diff_coord 3 w).fun_mul (gsd_diff_coord 3 w)
  rw [show gaugeSystemPotential2 = fun y : Fin ((6 + 2) + 2) → ℝ ↦
      1 / 2 * ((y 4 - y 5) ^ 2 + 9 / 4 * y 3 ^ 2) from
      funext fun y ↦ gaugeSystemPotential2_apply y]
  exact (hsq1.fun_add (hsq2.const_mul (9 / 4))).const_mul (1 / 2)

/-- Coordinate partial derivatives of `gaugeSystemPotential2` for all `K : Fin ((6 + 2) + 2)`. -/
theorem partialDeriv_gaugeSystemPotential2 (K : Fin ((6 + 2) + 2)) (w : Fin ((6 + 2) + 2) → ℝ) :
    partialDeriv K gaugeSystemPotential2 w =
      (![0, 0, 0, 9 / 4 * w 3, w 4 - w 5, w 5 - w 4, 0, 0, 0, 0] :
        Fin ((6 + 2) + 2) → ℝ) K := by
  have hsub := (gsd_diff_coord 4 w).fun_sub (gsd_diff_coord 5 w)
  have hsq1 : DifferentiableAt ℝ (fun y : Fin ((6 + 2) + 2) → ℝ ↦ (y 4 - y 5) ^ 2) w := by
    rw [show (fun y : Fin ((6 + 2) + 2) → ℝ ↦ (y 4 - y 5) ^ 2) =
      fun y ↦ (y 4 - y 5) * (y 4 - y 5) from funext fun y ↦ sq _]
    exact hsub.fun_mul hsub
  have hsq2 : DifferentiableAt ℝ (fun y : Fin ((6 + 2) + 2) → ℝ ↦ y 3 ^ 2) w := by
    rw [show (fun y : Fin ((6 + 2) + 2) → ℝ ↦ y 3 ^ 2) = fun y ↦ y 3 * y 3 from
      funext fun y ↦ sq _]
    exact (gsd_diff_coord 3 w).fun_mul (gsd_diff_coord 3 w)
  rw [show gaugeSystemPotential2 = fun y : Fin ((6 + 2) + 2) → ℝ ↦
      (1 / 2 : ℝ) * ((y 4 - y 5) ^ 2 + (9 / 4 : ℝ) * y 3 ^ 2) from
      funext fun y ↦ gaugeSystemPotential2_apply y,
    partialDeriv_const_mul, partialDeriv_add K hsq1 (hsq2.const_mul _),
    gsd_pd_sq K hsub, partialDeriv_const_mul, gsd_pd_sq K (gsd_diff_coord 3 w),
    partialDeriv_sub K (gsd_diff_coord 4 w) (gsd_diff_coord 5 w),
    gsd_pd_coord K 3 w, gsd_pd_coord K 4 w, gsd_pd_coord K 5 w]
  rcases gsd_fin10_cases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp; norm_num; first | done | ring)

/-- Gradient vector of `gaugeSystemPotential2`. -/
theorem grad_gaugeSystemPotential2 (w : Fin ((6 + 2) + 2) → ℝ) :
    grad gaugeSystemPotential2 w =
      ![0, 0, 0, 9 / 4 * w 3, w 4 - w 5, w 5 - w 4, 0, 0, 0, 0] := by
  ext K; rw [grad_apply, partialDeriv_gaugeSystemPotential2]

/-- Explicit formula for the second-extended 10D Faddeev–Jackiw Lagrangian
$\mathcal{L}^{(2)}(w, dw)$. -/
theorem faddeevJackiwLagrangian_gaugeSystem2 (w dw : Fin ((6 + 2) + 2) → ℝ) :
    faddeevJackiwLagrangian gaugeSystemOneForm2 gaugeSystemPotential2 (w, dw) =
      (w 4 - w 5) * dw 1 + w 4 * dw 2 + w 5 * dw 3 +
        2 * (w 0 + w 1 + w 3) * dw 6 + (w 0 + w 1 + w 3 + w 4) * dw 7 +
        (w 0 - w 1) * dw 8 + (w 2 + w 5) * dw 9 - gaugeSystemPotential2 w := by
  rw [faddeevJackiwLagrangian_mk, gaugeSystemOneForm2_eq, dotProduct, gsd_sum_fin10]
  dsimp; ring

/-- Joint vanishing of the internal constraints $\Omega^{(0)}_1, \Omega^{(0)}_2$ and Brown's
gauge-fixing conditions $\Phi_1, \Phi_2$ reduces the physical coordinates to the two-dimensional
subspace $q_1 = -q_4 / 2$, $q_2 = -q_4 / 2$, $q_3 = -p_4$, and $p_3 = 0$. -/
theorem gaugeSystemFullSurface_iff (w : Fin ((6 + 2) + 2) → ℝ) :
    gaugeSystemConstraint1 (bnwPhys (bnwPhys w)) = 0 ∧
        gaugeSystemConstraint2 (bnwPhys (bnwPhys w)) = 0 ∧
        gaugeSystemPhi1 (bnwPhys w) = 0 ∧
        gaugeSystemPhi2 (bnwPhys w) = 0 ↔
      w 0 = -w 3 / 2 ∧ w 1 = -w 3 / 2 ∧ w 2 = -w 5 ∧ w 4 = 0 := by
  simp only [gaugeSystemConstraint1_apply, gaugeSystemConstraint2_apply,
    gaugeSystemPhi1_apply, gaugeSystemPhi2_apply, bnwPhys_apply]
  change 2 * (w 0 + w 1 + w 3) = 0 ∧ w 0 + w 1 + w 3 + w 4 = 0 ∧
      w 0 - w 1 = 0 ∧ w 2 + w 5 = 0 ↔
    w 0 = -w 3 / 2 ∧ w 1 = -w 3 / 2 ∧ w 2 = -w 5 ∧ w 4 = 0
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₀, h₁, h₂, h₄⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- On $\Omega^{(0)}_1 = 0$, $\Omega^{(0)}_2 = 0$, and $\Phi_1 = 0$ (so $q_1 = q_2 = -q_4 / 2$ and
$p_3 = 0$), `gaugeSystemPotential2 w` agrees with `bnwLift 2 gaugeSystemPotential1 w`. -/
theorem gaugeSystemPotential2_eq_bnwLift1 {w : Fin ((6 + 2) + 2) → ℝ}
    (hΩ₁ : gaugeSystemConstraint1 (bnwPhys (bnwPhys w)) = 0)
    (hΩ₂ : gaugeSystemConstraint2 (bnwPhys (bnwPhys w)) = 0)
    (hΦ₁ : gaugeSystemPhi1 (bnwPhys w) = 0) :
    gaugeSystemPotential2 w = bnwLift 2 gaugeSystemPotential1 w := by
  simp only [gaugeSystemConstraint1_apply, gaugeSystemConstraint2_apply,
    gaugeSystemPhi1_apply, bnwPhys_apply] at hΩ₁ hΩ₂ hΦ₁
  change 2 * (w 0 + w 1 + w 3) = 0 at hΩ₁
  change w 0 + w 1 + w 3 + w 4 = 0 at hΩ₂
  change w 0 - w 1 = 0 at hΦ₁
  have hw0 : w 0 = -w 3 / 2 := by linarith
  have hw1 : w 1 = -w 3 / 2 := by linarith
  have hw4 : w 4 = 0 := by linarith
  rw [gaugeSystemPotential2_apply, bnwLift_apply, gaugeSystemPotential1_apply]
  simp only [bnwPhys_apply]
  change 1 / 2 * ((w 4 - w 5) ^ 2 + 9 / 4 * w 3 ^ 2) =
    1 / 2 * (w 5 ^ 2 - (w 0 + 2 * w 1) * (w 0 + 2 * w 3))
  rw [hw0, hw1, hw4]; ring

/-- On $\Omega^{(0)}_1 = 0$, $\Omega^{(0)}_2 = 0$, and $\Phi_1 = 0$, `gaugeSystemPotential2 w`
agrees with the initial 6D symplectic potential `gaugeSystemPotential0 (bnwPhys (bnwPhys w))`. -/
theorem gaugeSystemPotential2_eq_potential0 {w : Fin ((6 + 2) + 2) → ℝ}
    (hΩ₁ : gaugeSystemConstraint1 (bnwPhys (bnwPhys w)) = 0)
    (hΩ₂ : gaugeSystemConstraint2 (bnwPhys (bnwPhys w)) = 0)
    (hΦ₁ : gaugeSystemPhi1 (bnwPhys w) = 0) :
    gaugeSystemPotential2 w = gaugeSystemPotential0 (bnwPhys (bnwPhys w)) := by
  rw [gaugeSystemPotential2_eq_bnwLift1 hΩ₁ hΩ₂ hΦ₁, bnwLift_apply,
    gaugeSystemPotential1_eq_bnwLift hΩ₁ hΩ₂, bnwLift_apply]

end GaugeFixingExtension

/-! ### 2. Invertible $10 \times 10$ symplectic matrix, exact inverse, and FJ brackets -/

section SymplecticMatrixAndBrackets

/-- Gauge-fixed $10 \times 10$ Faddeev–Jackiw symplectic matrix $f^{(2)}$. -/
def gaugeSystemSymplectic2 : Matrix (Fin ((6 + 2) + 2)) (Fin ((6 + 2) + 2)) ℝ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 2, 1, 1, 0], ![0, 0, 0, 0, -1, 1, 2, 1, -1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, -1, 2, 1, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0], ![0, -1, 0, 1, 0, 0, 0, 0, 0, 1],
    ![-2, -2, 0, -2, 0, 0, 0, 0, 0, 0], ![-1, -1, 0, -1, -1, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, -1, 0, 0, 0, 0]]

theorem gaugeSystemSymplectic2_def : gaugeSystemSymplectic2 =
    Matrix.of ![![0, 0, 0, 0, 0, 0, 2, 1, 1, 0], ![0, 0, 0, 0, -1, 1, 2, 1, -1, 0],
      ![0, 0, 0, 0, -1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, -1, 2, 1, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0], ![0, -1, 0, 1, 0, 0, 0, 0, 0, 1],
      ![-2, -2, 0, -2, 0, 0, 0, 0, 0, 0], ![-1, -1, 0, -1, -1, 0, 0, 0, 0, 0],
      ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, -1, 0, 0, 0, 0]] := (rfl)

@[simp, grind =] theorem gaugeSystemSymplectic2_apply (K L : Fin ((6 + 2) + 2)) :
    gaugeSystemSymplectic2 K L =
      (![![0, 0, 0, 0, 0, 0, 2, 1, 1, 0], ![0, 0, 0, 0, -1, 1, 2, 1, -1, 0],
        ![0, 0, 0, 0, -1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, -1, 2, 1, 0, 0],
        ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0], ![0, -1, 0, 1, 0, 0, 0, 0, 0, 1],
        ![-2, -2, 0, -2, 0, 0, 0, 0, 0, 0], ![-1, -1, 0, -1, -1, 0, 0, 0, 0, 0],
        ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, -1, 0, 0, 0, 0]] :
        Fin ((6 + 2) + 2) → Fin ((6 + 2) + 2) → ℝ) K L := (rfl)

/-- `faddeevJackiwMatrix gaugeSystemOneForm2 w` equals `gaugeSystemSymplectic2` everywhere. -/
theorem faddeevJackiwMatrix_gaugeSystemOneForm2 (w : Fin ((6 + 2) + 2) → ℝ) :
    faddeevJackiwMatrix gaugeSystemOneForm2 w = gaugeSystemSymplectic2 := by
  ext K L; rw [gaugeSystemOneForm2_def]
  rcases gsd_fin10_add_cases K with ⟨I, rfl⟩ | ⟨α, rfl⟩ <;>
    rcases gsd_fin10_add_cases L with ⟨J, rfl⟩ | ⟨β, rfl⟩
  · rw [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_castAdd,
      faddeevJackiwMatrix_gaugeSystemOneForm1, gaugeSystemSymplectic1_apply,
      gaugeSystemSymplectic2_apply]
    rcases gsd_fin8_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases gsd_fin8_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp; first | done | norm_num)
  · rw [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd,
      partialDeriv_gaugeSystemGaugeFixingVec, gaugeSystemSymplectic2_apply]
    rcases gsd_fin8_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases gsd_fin2_cases β with rfl | rfl <;> (dsimp; first | done | norm_num)
  · rw [faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_castAdd,
      partialDeriv_gaugeSystemGaugeFixingVec, gaugeSystemSymplectic2_apply]
    rcases gsd_fin2_cases α with rfl | rfl <;>
      rcases gsd_fin8_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp; first | done | norm_num)
  · rw [faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd, gaugeSystemSymplectic2_apply]
    rcases gsd_fin2_cases α with rfl | rfl <;>
      rcases gsd_fin2_cases β with rfl | rfl <;> (dsimp; first | done | norm_num)

private def gsd_luPerm : Equiv.Perm (Fin ((6 + 2) + 2)) :=
  Equiv.swap 0 6 * Equiv.swap 0 9 * Equiv.swap 0 3 * Equiv.swap 0 8 * Equiv.swap 0 7 *
    Equiv.swap 1 4 * Equiv.swap 2 5

private def gsd_luL : Matrix (Fin ((6 + 2) + 2)) (Fin ((6 + 2) + 2)) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 2, -2, 3, -1, -4, -3, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 2, 0, 1, 0], ![2, 0, 0, 0, -2, -2, 0, 0, 0, 1]]

private def gsd_luU : Matrix (Fin ((6 + 2) + 2)) (Fin ((6 + 2) + 2)) ℝ :=
  Matrix.of ![![-1, -1, 0, -1, -1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, -1, 0, 1, 0, 1],
    ![0, 0, 0, 0, -1, 1, 2, 1, -1, 0], ![0, 0, 0, 0, 0, -1, -2, -1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 2, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -3, 6, 3],
    ![0, 0, 0, 0, 0, 0, 0, 0, -3, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

private lemma gsd_luL_mul_row (M : Matrix (Fin ((6 + 2) + 2)) (Fin ((6 + 2) + 2)) ℝ)
    (I J : Fin ((6 + 2) + 2)) :
    (gsd_luL * M) I J =
      (![M 0 J, M 1 J, -M 1 J + M 2 J, -M 2 J + M 3 J, M 4 J, M 4 J + M 5 J, M 6 J,
        M 0 J + 2 * M 1 J - 2 * M 2 J + 3 * M 3 J - M 4 J - 4 * M 5 J - 3 * M 6 J + M 7 J,
        M 5 J + 2 * M 6 J + M 8 J, 2 * M 0 J - 2 * M 4 J - 2 * M 5 J + M 9 J] :
        Fin ((6 + 2) + 2) → ℝ) I := by
  rw [Matrix.mul_apply, gsd_sum_fin10]
  rcases gsd_fin10_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [gsd_luL, Matrix.of_apply]; dsimp; norm_num; first | done | ring)

/-- `gaugeSystemSymplectic2` is invertible with exact determinant `36`. -/
theorem det_gaugeSystemSymplectic2 : gaugeSystemSymplectic2.det = 36 := by
  have hsign : (Equiv.Perm.sign gsd_luPerm : ℤ) = -1 := by decide
  have hL : gsd_luL.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular gsd_luL]
    · rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_six, Fin.prod_univ_two,
        Fin.prod_univ_two]
      simp only [gsd_luL, Matrix.of_apply]; dsimp; norm_num
    · intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      rcases gsd_fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases gsd_fin10_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (exfalso; revert hij'; decide) | rfl
  have hU : gsd_luU.det = -36 := by
    rw [Matrix.det_of_isUpperTriangular]
    · rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_six, Fin.prod_univ_two,
        Fin.prod_univ_two]
      simp only [gsd_luU, Matrix.of_apply]; dsimp; norm_num
    · intro i j hij
      rcases gsd_fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases gsd_fin10_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (exfalso; revert hij; decide) | rfl
  have hLU : gsd_luL * gsd_luU = gaugeSystemSymplectic2.submatrix gsd_luPerm id := by
    ext I J; rw [gsd_luL_mul_row]
    have hperm : gsd_luPerm I = (![7, 4, 5, 9, 1, 2, 0, 8, 3, 6] :
        Fin ((6 + 2) + 2) → Fin ((6 + 2) + 2)) I := by
      rcases gsd_fin10_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    rw [Matrix.submatrix_apply, hperm, id_eq]
    rcases gsd_fin10_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases gsd_fin10_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [gsd_luU, Matrix.of_apply, gaugeSystemSymplectic2_apply]; dsimp; norm_num)
  have hdet := congrArg Matrix.det hLU
  rw [Matrix.det_mul, hL, hU, Matrix.det_permute,
    show (Equiv.Perm.sign gsd_luPerm : ℝ) = ((Equiv.Perm.sign gsd_luPerm : ℤ) : ℝ) by norm_cast,
    hsign] at hdet
  push_cast at hdet; linarith

/-- The Faddeev–Jackiw matrix of `gaugeSystemOneForm2` is nonsingular everywhere. -/
theorem det_faddeevJackiwMatrix_gaugeSystemOneForm2_ne_zero (w : Fin ((6 + 2) + 2) → ℝ) :
    (faddeevJackiwMatrix gaugeSystemOneForm2 w).det ≠ 0 := by
  rw [faddeevJackiwMatrix_gaugeSystemOneForm2, det_gaugeSystemSymplectic2]; norm_num

/-- Exact $10 \times 10$ rational inverse $[f^{(2)}]^{-1}$ of `gaugeSystemSymplectic2`. -/
noncomputable def gaugeSystemInverse2 : Matrix (Fin ((6 + 2) + 2)) (Fin ((6 + 2) + 2)) ℝ :=
  Matrix.of ![![0, 0, 1 / 3, 0, 0, -1 / 3, 0, -1 / 3, -2 / 3, 0],
    ![0, 0, 1 / 3, 0, 0, -1 / 3, 0, -1 / 3, 1 / 3, 0],
    ![-1 / 3, -1 / 3, 0, 2 / 3, 0, 0, -1 / 6, 1 / 3, 0, -1],
    ![0, 0, -2 / 3, 0, 0, 2 / 3, -1 / 2, 2 / 3, 1 / 3, 0],
    ![0, 0, 0, 0, 0, 0, 1 / 2, -1, 0, 0],
    ![1 / 3, 1 / 3, 0, -2 / 3, 0, 0, 1 / 6, -1 / 3, 0, 0],
    ![0, 0, 1 / 6, 1 / 2, -1 / 2, -1 / 6, 0, -1 / 6, 1 / 6, -1 / 2],
    ![1 / 3, 1 / 3, -1 / 3, -2 / 3, 1, 1 / 3, 1 / 6, 0, -1 / 3, 1],
    ![2 / 3, -1 / 3, 0, -1 / 3, 0, 0, -1 / 6, 1 / 3, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1 / 2, -1, 0, 0]]

theorem gaugeSystemInverse2_def : gaugeSystemInverse2 =
    Matrix.of ![![0, 0, 1 / 3, 0, 0, -1 / 3, 0, -1 / 3, -2 / 3, 0],
      ![0, 0, 1 / 3, 0, 0, -1 / 3, 0, -1 / 3, 1 / 3, 0],
      ![-1 / 3, -1 / 3, 0, 2 / 3, 0, 0, -1 / 6, 1 / 3, 0, -1],
      ![0, 0, -2 / 3, 0, 0, 2 / 3, -1 / 2, 2 / 3, 1 / 3, 0],
      ![0, 0, 0, 0, 0, 0, 1 / 2, -1, 0, 0],
      ![1 / 3, 1 / 3, 0, -2 / 3, 0, 0, 1 / 6, -1 / 3, 0, 0],
      ![0, 0, 1 / 6, 1 / 2, -1 / 2, -1 / 6, 0, -1 / 6, 1 / 6, -1 / 2],
      ![1 / 3, 1 / 3, -1 / 3, -2 / 3, 1, 1 / 3, 1 / 6, 0, -1 / 3, 1],
      ![2 / 3, -1 / 3, 0, -1 / 3, 0, 0, -1 / 6, 1 / 3, 0, 0],
      ![0, 0, 1, 0, 0, 0, 1 / 2, -1, 0, 0]] := (rfl)

@[simp, grind =] theorem gaugeSystemInverse2_apply (K L : Fin ((6 + 2) + 2)) :
    gaugeSystemInverse2 K L =
      (![![0, 0, 1 / 3, 0, 0, -1 / 3, 0, -1 / 3, -2 / 3, 0],
        ![0, 0, 1 / 3, 0, 0, -1 / 3, 0, -1 / 3, 1 / 3, 0],
        ![-1 / 3, -1 / 3, 0, 2 / 3, 0, 0, -1 / 6, 1 / 3, 0, -1],
        ![0, 0, -2 / 3, 0, 0, 2 / 3, -1 / 2, 2 / 3, 1 / 3, 0],
        ![0, 0, 0, 0, 0, 0, 1 / 2, -1, 0, 0],
        ![1 / 3, 1 / 3, 0, -2 / 3, 0, 0, 1 / 6, -1 / 3, 0, 0],
        ![0, 0, 1 / 6, 1 / 2, -1 / 2, -1 / 6, 0, -1 / 6, 1 / 6, -1 / 2],
        ![1 / 3, 1 / 3, -1 / 3, -2 / 3, 1, 1 / 3, 1 / 6, 0, -1 / 3, 1],
        ![2 / 3, -1 / 3, 0, -1 / 3, 0, 0, -1 / 6, 1 / 3, 0, 0],
        ![0, 0, 1, 0, 0, 0, 1 / 2, -1, 0, 0]] :
        Fin ((6 + 2) + 2) → Fin ((6 + 2) + 2) → ℝ) K L := (rfl)

private lemma gsd_sym2_mul_row (M : Matrix (Fin ((6 + 2) + 2)) (Fin ((6 + 2) + 2)) ℝ)
    (K L : Fin ((6 + 2) + 2)) :
    (gaugeSystemSymplectic2 * M) K L =
      (![2 * M 6 L + M 7 L + M 8 L,
        -M 4 L + M 5 L + 2 * M 6 L + M 7 L - M 8 L,
        -M 4 L + M 9 L, -M 5 L + 2 * M 6 L + M 7 L,
        M 1 L + M 2 L + M 7 L, -M 1 L + M 3 L + M 9 L,
        -2 * M 0 L - 2 * M 1 L - 2 * M 3 L,
        -M 0 L - M 1 L - M 3 L - M 4 L,
        -M 0 L + M 1 L, -M 2 L - M 5 L] : Fin ((6 + 2) + 2) → ℝ) K := by
  rw [Matrix.mul_apply, gsd_sum_fin10]
  rcases gsd_fin10_cases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [gaugeSystemSymplectic2_apply]; dsimp; norm_num; first | done | ring)

/-- Right-inverse identity `gaugeSystemSymplectic2 * gaugeSystemInverse2 = 1`. -/
theorem gaugeSystemSymplectic2_mul_inverse2 :
    gaugeSystemSymplectic2 * gaugeSystemInverse2 = 1 := by
  ext K L; rw [gsd_sym2_mul_row]
  rcases gsd_fin10_cases L with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases gsd_fin10_cases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [gaugeSystemInverse2_apply, Matrix.one_apply]; dsimp; norm_num)

/-- Left-inverse identity `gaugeSystemInverse2 * gaugeSystemSymplectic2 = 1`. -/
theorem gaugeSystemInverse2_mul_symplectic2 :
    gaugeSystemInverse2 * gaugeSystemSymplectic2 = 1 :=
  mul_eq_one_comm.mp gaugeSystemSymplectic2_mul_inverse2

/-- `gaugeSystemInverse2` is skew-symmetric. -/
theorem transpose_gaugeSystemInverse2 :
    gaugeSystemInverse2.transpose = -gaugeSystemInverse2 := by
  ext K L
  rcases gsd_fin10_cases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases gsd_fin10_cases L with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Matrix.transpose_apply, Matrix.neg_apply, gaugeSystemInverse2_apply]
     dsimp; norm_num)

/-- `faddeevJackiwBracketMatrix gaugeSystemOneForm2 w` equals `gaugeSystemInverse2` everywhere. -/
theorem faddeevJackiwBracketMatrix_gaugeSystemOneForm2 (w : Fin ((6 + 2) + 2) → ℝ) :
    faddeevJackiwBracketMatrix gaugeSystemOneForm2 w = gaugeSystemInverse2 := by
  rw [faddeevJackiwBracketMatrix_def, faddeevJackiwMatrix_gaugeSystemOneForm2]
  exact Matrix.inv_eq_right_inv gaugeSystemSymplectic2_mul_inverse2

/-- `faddeevJackiwBracketMatrix gaugeSystemOneForm2` is a genuine Poisson operator field
(skew-symmetric and satisfying the Jacobi identity). -/
theorem isPoissonOperatorField_gaugeSystemOneForm2 :
    IsPoissonOperatorField (faddeevJackiwBracketMatrix gaugeSystemOneForm2) := by
  rw [show faddeevJackiwBracketMatrix gaugeSystemOneForm2 = fun _ ↦ gaugeSystemInverse2 from
    funext faddeevJackiwBracketMatrix_gaugeSystemOneForm2]
  exact isPoissonOperatorField_const_of_transpose_eq_neg transpose_gaugeSystemInverse2

/-- Generalized Faddeev–Jackiw bracket $\{q_1, q_3\}_{\mathrm{FJ}} = 1 / 3$. -/
theorem gaugeSystemBracket_q1_q3 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (fun y ↦ y 0) (fun y ↦ y 2) w = 1 / 3 := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gaugeSystemInverse2_apply]; dsimp

/-- Generalized Faddeev–Jackiw bracket $\{q_1, p_4\}_{\mathrm{FJ}} = -1 / 3$. -/
theorem gaugeSystemBracket_q1_p4 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (fun y ↦ y 0) (fun y ↦ y 5) w = -1 / 3 := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gaugeSystemInverse2_apply]; dsimp

/-- Generalized Faddeev–Jackiw bracket $\{q_2, q_3\}_{\mathrm{FJ}} = 1 / 3$. -/
theorem gaugeSystemBracket_q2_q3 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (fun y ↦ y 1) (fun y ↦ y 2) w = 1 / 3 := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gaugeSystemInverse2_apply]; dsimp

/-- Generalized Faddeev–Jackiw bracket $\{q_2, p_4\}_{\mathrm{FJ}} = -1 / 3$. -/
theorem gaugeSystemBracket_q2_p4 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (fun y ↦ y 1) (fun y ↦ y 5) w = -1 / 3 := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gaugeSystemInverse2_apply]; dsimp

/-- Generalized Faddeev–Jackiw bracket $\{q_3, q_4\}_{\mathrm{FJ}} = 2 / 3$. -/
theorem gaugeSystemBracket_q3_q4 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (fun y ↦ y 2) (fun y ↦ y 3) w = 2 / 3 := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gaugeSystemInverse2_apply]; dsimp; norm_num

/-- Generalized Faddeev–Jackiw bracket $\{q_4, p_4\}_{\mathrm{FJ}} = 2 / 3$. -/
theorem gaugeSystemBracket_q4_p4 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (fun y ↦ y 3) (fun y ↦ y 5) w = 2 / 3 := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gaugeSystemInverse2_apply]; dsimp; norm_num

/-- Generalized Faddeev–Jackiw bracket $\{q_4, p_3 - p_4\}_{\mathrm{FJ}} = -2 / 3$
(recalling $p_2 = p_3 - p_4$). -/
theorem gaugeSystemBracket_q4_p2 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (fun y ↦ y 3) (fun y ↦ y 4 - y 5) w = -2 / 3 := by
  rw [noncanonicalBracket_apply, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    grad_coord, grad_sub (gsd_diff_coord 4 w) (gsd_diff_coord 5 w), grad_coord, grad_coord,
    dotProduct, gsd_sum_fin10]
  simp only [Matrix.mulVec, dotProduct, gsd_sum_fin10, Pi.sub_apply, Pi.single_apply,
    gaugeSystemInverse2_apply]
  dsimp; norm_num

/-- Generalized Faddeev–Jackiw bracket $\{p_3 - p_4, q_4\}_{\mathrm{FJ}} = 2 / 3$. -/
theorem gaugeSystemBracket_p2_q4 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (fun y ↦ y 4 - y 5) (fun y ↦ y 3) w = 2 / 3 := by
  rw [noncanonicalBracket_apply, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    grad_sub (gsd_diff_coord 4 w) (gsd_diff_coord 5 w), grad_coord, grad_coord, grad_coord,
    dotProduct, gsd_sum_fin10]
  simp only [Matrix.mulVec, dotProduct, gsd_sum_fin10, Pi.sub_apply, Pi.single_apply,
    gaugeSystemInverse2_apply]
  dsimp; norm_num

end SymplecticMatrixAndBrackets

/-! ### 3. Reduced equations of motion and closed-form harmonic solution -/

section ReducedDynamicsAndSolution

/-- Full 10-component Hamiltonian vector field of `gaugeSystemPotential2` under
`faddeevJackiwBracketMatrix gaugeSystemOneForm2`. -/
theorem noncanonicalHamiltonianVec_gaugeSystemPotential2 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
        gaugeSystemPotential2 w =
      ![1 / 3 * (w 4 - w 5), 1 / 3 * (w 4 - w 5), 3 / 2 * w 3, -2 / 3 * (w 4 - w 5), 0,
        -3 / 2 * w 3, 9 / 8 * w 3 - 1 / 3 * (w 4 - w 5), -3 / 2 * w 3 + 2 / 3 * (w 4 - w 5),
        -3 / 4 * w 3, 0] := by
  ext K
  rw [noncanonicalHamiltonianVec_apply, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    grad_gaugeSystemPotential2, Matrix.mulVec, dotProduct, gsd_sum_fin10]
  rcases gsd_fin10_cases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [gaugeSystemInverse2_apply]; dsimp; norm_num; first | done | ring)

/-- Reduced equation of motion $\dot{q}_4 = -2 / 3 \, p_2$ (`p₂ = w 4 - w 5`) for
`gaugeSystemPotential2`. -/
theorem gaugeSystemHamiltonianVec2_q4 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      gaugeSystemPotential2 w 3 = -2 / 3 * (w 4 - w 5) := by
  rw [noncanonicalHamiltonianVec_gaugeSystemPotential2]; dsimp

/-- Reduced momentum equation $\dot{p}_2 = \dot{p}_3 - \dot{p}_4 = 3 / 2 \, q_4$ for
`gaugeSystemPotential2`. -/
theorem gaugeSystemHamiltonianVec2_p2 (w : Fin ((6 + 2) + 2) → ℝ) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
        gaugeSystemPotential2 w 4 -
      noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
        gaugeSystemPotential2 w 5 = 3 / 2 * w 3 := by
  rw [noncanonicalHamiltonianVec_gaugeSystemPotential2]; dsimp; norm_num

private lemma gsd_grad_bnwLift1 (w : Fin ((6 + 2) + 2) → ℝ) :
    grad (bnwLift 2 gaugeSystemPotential1) w =
      ![-(w 0 + w 1 + w 3), -(w 0 + 2 * w 3), 0, -(w 0 + 2 * w 1), 0, w 5, 0, 0, 0, 0] := by
  ext K; rw [grad_bnwLift]
  rcases gsd_fin10_add_cases K with ⟨I, rfl⟩ | ⟨α, rfl⟩
  · rw [liaoHuangVec_castAdd, partialDeriv_gaugeSystemPotential1]
    rcases gsd_fin8_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [bnwPhys_apply]; dsimp)
  · rw [liaoHuangVec_natAdd]
    rcases gsd_fin2_cases α with rfl | rfl <;> dsimp

/-- On $\Omega^{(0)}_1 = 0$, $\Omega^{(0)}_2 = 0$, and $\Phi_1 = 0$, all six physical components
$(\dot{q}_1, \dot{q}_2, \dot{q}_3, \dot{q}_4, \dot{p}_3, \dot{p}_4)$ of the Hamiltonian vector
field of `bnwLift 2 gaugeSystemPotential1` coincide with those of `gaugeSystemPotential2`. -/
theorem gaugeSystemHamiltonianVec_bnwLift1_phys_eq {w : Fin ((6 + 2) + 2) → ℝ}
    (hΩ₁ : gaugeSystemConstraint1 (bnwPhys (bnwPhys w)) = 0)
    (hΩ₂ : gaugeSystemConstraint2 (bnwPhys (bnwPhys w)) = 0)
    (hΦ₁ : gaugeSystemPhi1 (bnwPhys w) = 0) (i : Fin 6) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
        (bnwLift 2 gaugeSystemPotential1) w (Fin.castAdd 2 (Fin.castAdd 2 i)) =
      noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
        gaugeSystemPotential2 w (Fin.castAdd 2 (Fin.castAdd 2 i)) := by
  simp only [gaugeSystemConstraint1_apply, gaugeSystemConstraint2_apply,
    gaugeSystemPhi1_apply, bnwPhys_apply] at hΩ₁ hΩ₂ hΦ₁
  change 2 * (w 0 + w 1 + w 3) = 0 at hΩ₁
  change w 0 + w 1 + w 3 + w 4 = 0 at hΩ₂
  change w 0 - w 1 = 0 at hΦ₁
  have hw0 : w 0 = -w 3 / 2 := by linarith
  have hw1 : w 1 = -w 3 / 2 := by linarith
  have hw4 : w 4 = 0 := by linarith
  rw [noncanonicalHamiltonianVec_apply, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gsd_grad_bnwLift1, Matrix.mulVec, dotProduct, gsd_sum_fin10,
    noncanonicalHamiltonianVec_gaugeSystemPotential2]
  rcases gsd_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [gaugeSystemInverse2_apply, hw0, hw1, hw4]; dsimp
     first | done | (norm_num; first | done | ring))

/-- On $\Omega^{(0)}_1 = 0$ and $\Omega^{(0)}_2 = 0$, the $\dot{q}_4$ component under
`bnwLift 2 gaugeSystemPotential1` satisfies $\dot{q}_4 = -2 / 3 \, (p_3 - p_4)$. -/
theorem gaugeSystemHamiltonianVec_bnwLift1_q4 {w : Fin ((6 + 2) + 2) → ℝ}
    (hΩ₁ : gaugeSystemConstraint1 (bnwPhys (bnwPhys w)) = 0)
    (hΩ₂ : gaugeSystemConstraint2 (bnwPhys (bnwPhys w)) = 0) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
      (bnwLift 2 gaugeSystemPotential1) w 3 = -2 / 3 * (w 4 - w 5) := by
  have hw4 : w 4 = 0 := by
    have h := ((gaugeSystemConstraints_eq_zero_iff (bnwPhys (bnwPhys w))).mp ⟨hΩ₁, hΩ₂⟩).2
    simpa [bnwPhys_apply] using h
  rw [noncanonicalHamiltonianVec_apply, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gsd_grad_bnwLift1, Matrix.mulVec, dotProduct, gsd_sum_fin10]
  simp only [gaugeSystemInverse2_apply]; dsimp; norm_num; rw [hw4]; ring

/-- On $\Omega^{(0)}_1 = 0$ and $\Phi_1 = 0$, the reduced momentum velocity
$\dot{p}_2 = \dot{p}_3 - \dot{p}_4$ under `bnwLift 2 gaugeSystemPotential1` satisfies
$\dot{p}_2 = 3 / 2 \, q_4$. -/
theorem gaugeSystemHamiltonianVec_bnwLift1_p2 {w : Fin ((6 + 2) + 2) → ℝ}
    (hΩ₁ : gaugeSystemConstraint1 (bnwPhys (bnwPhys w)) = 0)
    (hΦ₁ : gaugeSystemPhi1 (bnwPhys w) = 0) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
        (bnwLift 2 gaugeSystemPotential1) w 4 -
      noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix gaugeSystemOneForm2)
        (bnwLift 2 gaugeSystemPotential1) w 5 = 3 / 2 * w 3 := by
  simp only [gaugeSystemConstraint1_apply, gaugeSystemPhi1_apply, bnwPhys_apply] at hΩ₁ hΦ₁
  change 2 * (w 0 + w 1 + w 3) = 0 at hΩ₁
  change w 0 - w 1 = 0 at hΦ₁
  have hw0 : w 0 = -w 3 / 2 := by linarith
  have hw1 : w 1 = -w 3 / 2 := by linarith
  simp only [noncanonicalHamiltonianVec_apply, faddeevJackiwBracketMatrix_gaugeSystemOneForm2,
    gsd_grad_bnwLift1, Matrix.mulVec, dotProduct, gsd_sum_fin10, gaugeSystemInverse2_apply,
    hw0, hw1]
  dsimp; norm_num; first | done | ring

/-- Closed-form harmonic coordinate trajectory $q_4(t) = C_1 \cos t - \frac{2}{3} C_2 \sin t$. -/
noncomputable def gaugeSystemSolQ4 (C₁ C₂ t : ℝ) : ℝ :=
  C₁ * Real.cos t - 2 / 3 * C₂ * Real.sin t

theorem gaugeSystemSolQ4_def (C₁ C₂ t : ℝ) :
    gaugeSystemSolQ4 C₁ C₂ t = C₁ * Real.cos t - 2 / 3 * C₂ * Real.sin t := (rfl)

@[simp, grind =] theorem gaugeSystemSolQ4_apply (C₁ C₂ t : ℝ) :
    gaugeSystemSolQ4 C₁ C₂ t = C₁ * Real.cos t - 2 / 3 * C₂ * Real.sin t := (rfl)

/-- Initial condition $q_4(0) = C_1$ of `gaugeSystemSolQ4`. -/
theorem gaugeSystemSolQ4_zero (C₁ C₂ : ℝ) :
    gaugeSystemSolQ4 C₁ C₂ 0 = C₁ := by simp

/-- Closed-form harmonic momentum trajectory $p_2(t) = C_2 \cos t + \frac{3}{2} C_1 \sin t$. -/
noncomputable def gaugeSystemSolP2 (C₁ C₂ t : ℝ) : ℝ :=
  C₂ * Real.cos t + 3 / 2 * C₁ * Real.sin t

theorem gaugeSystemSolP2_def (C₁ C₂ t : ℝ) :
    gaugeSystemSolP2 C₁ C₂ t = C₂ * Real.cos t + 3 / 2 * C₁ * Real.sin t := (rfl)

@[simp, grind =] theorem gaugeSystemSolP2_apply (C₁ C₂ t : ℝ) :
    gaugeSystemSolP2 C₁ C₂ t = C₂ * Real.cos t + 3 / 2 * C₁ * Real.sin t := (rfl)

/-- Initial condition $p_2(0) = C_2$ of `gaugeSystemSolP2`. -/
theorem gaugeSystemSolP2_zero (C₁ C₂ : ℝ) :
    gaugeSystemSolP2 C₁ C₂ 0 = C₂ := by simp

/-- `gaugeSystemSolQ4` satisfies $\dot{q}_4(t) = -2 / 3 \, p_2(t)$. -/
theorem hasDerivAt_gaugeSystemSolQ4 (C₁ C₂ t : ℝ) :
    HasDerivAt (gaugeSystemSolQ4 C₁ C₂) (-2 / 3 * gaugeSystemSolP2 C₁ C₂ t) t := by
  rw [show gaugeSystemSolQ4 C₁ C₂ = fun s ↦ C₁ * Real.cos s - (2 / 3 * C₂) * Real.sin s from
    funext fun s ↦ gaugeSystemSolQ4_def C₁ C₂ s]
  refine (((Real.hasDerivAt_cos t).const_mul C₁).sub
    ((Real.hasDerivAt_sin t).const_mul (2 / 3 * C₂))).congr_deriv ?_
  rw [gaugeSystemSolP2_def]; ring

/-- `gaugeSystemSolP2` satisfies $\dot{p}_2(t) = 3 / 2 \, q_4(t)$. -/
theorem hasDerivAt_gaugeSystemSolP2 (C₁ C₂ t : ℝ) :
    HasDerivAt (gaugeSystemSolP2 C₁ C₂) (3 / 2 * gaugeSystemSolQ4 C₁ C₂ t) t := by
  rw [show gaugeSystemSolP2 C₁ C₂ = fun s ↦ C₂ * Real.cos s + (3 / 2 * C₁) * Real.sin s from
    funext fun s ↦ gaugeSystemSolP2_def C₁ C₂ s]
  refine (((Real.hasDerivAt_cos t).const_mul C₂).add
    ((Real.hasDerivAt_sin t).const_mul (3 / 2 * C₁))).congr_deriv ?_
  rw [gaugeSystemSolQ4_def]; ring

/-- Full 10-component gauge-fixed phase-space trajectory solving
$f^{(2)} \dot{w}(t) = \nabla V^{(2)}(w(t))$ along
$\Omega^{(0)}_1 = \Omega^{(0)}_2 = \Phi_1 = \Phi_2 = 0$. -/
noncomputable def gaugeSystemSol10 (C₁ C₂ t : ℝ) : Fin ((6 + 2) + 2) → ℝ :=
  let q₄ := gaugeSystemSolQ4 C₁ C₂ t
  let p₂ := gaugeSystemSolP2 C₁ C₂ t
  ![-1 / 2 * q₄, -1 / 2 * q₄, p₂, q₄, 0, -p₂,
    3 / 4 * p₂ + 1 / 2 * q₄, -p₂ - q₄, -1 / 2 * p₂, 0]

theorem gaugeSystemSol10_def (C₁ C₂ t : ℝ) :
    gaugeSystemSol10 C₁ C₂ t =
      ![-1 / 2 * gaugeSystemSolQ4 C₁ C₂ t, -1 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        gaugeSystemSolP2 C₁ C₂ t, gaugeSystemSolQ4 C₁ C₂ t, 0, -gaugeSystemSolP2 C₁ C₂ t,
        3 / 4 * gaugeSystemSolP2 C₁ C₂ t + 1 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        -gaugeSystemSolP2 C₁ C₂ t - gaugeSystemSolQ4 C₁ C₂ t,
        -1 / 2 * gaugeSystemSolP2 C₁ C₂ t, 0] := (rfl)

@[simp, grind =] theorem gaugeSystemSol10_apply (C₁ C₂ t : ℝ) (K : Fin ((6 + 2) + 2)) :
    gaugeSystemSol10 C₁ C₂ t K =
      (![-1 / 2 * gaugeSystemSolQ4 C₁ C₂ t, -1 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        gaugeSystemSolP2 C₁ C₂ t, gaugeSystemSolQ4 C₁ C₂ t, 0, -gaugeSystemSolP2 C₁ C₂ t,
        3 / 4 * gaugeSystemSolP2 C₁ C₂ t + 1 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        -gaugeSystemSolP2 C₁ C₂ t - gaugeSystemSolQ4 C₁ C₂ t,
        -1 / 2 * gaugeSystemSolP2 C₁ C₂ t, 0] : Fin ((6 + 2) + 2) → ℝ) K := (rfl)

/-- `gaugeSystemSol10` satisfies all four constraints $\Omega^{(0)}_1 = 0$,
$\Omega^{(0)}_2 = 0$, $\Phi_1 = 0$, and $\Phi_2 = 0$ for all `C₁, C₂, t : ℝ`. -/
theorem gaugeSystemSol10_constraints (C₁ C₂ t : ℝ) :
    let w := gaugeSystemSol10 C₁ C₂ t
    gaugeSystemConstraint1 (bnwPhys (bnwPhys w)) = 0 ∧
      gaugeSystemConstraint2 (bnwPhys (bnwPhys w)) = 0 ∧
      gaugeSystemPhi1 (bnwPhys w) = 0 ∧
      gaugeSystemPhi2 (bnwPhys w) = 0 := by
  intro w; rw [gaugeSystemFullSurface_iff]
  simp only [w, gaugeSystemSol10_apply]; dsimp
  exact ⟨by ring, by ring, by ring, rfl⟩

/-- `gaugeSystemSol10` solves the 10D Faddeev–Jackiw equation of motion
`gaugeSystemSymplectic2 *ᵥ deriv (gaugeSystemSol10 C₁ C₂) t =
grad gaugeSystemPotential2 (gaugeSystemSol10 C₁ C₂ t)` for all `C₁, C₂, t : ℝ`. -/
theorem faddeevJackiwEOM_gaugeSystemSol10 (C₁ C₂ t : ℝ) :
    gaugeSystemSymplectic2.mulVec (deriv (gaugeSystemSol10 C₁ C₂) t) =
      grad gaugeSystemPotential2 (gaugeSystemSol10 C₁ C₂ t) := by
  have hq₄ := hasDerivAt_gaugeSystemSolQ4 C₁ C₂ t
  have hp₂ := hasDerivAt_gaugeSystemSolP2 C₁ C₂ t
  have hw : HasDerivAt (gaugeSystemSol10 C₁ C₂)
      ![1 / 3 * gaugeSystemSolP2 C₁ C₂ t, 1 / 3 * gaugeSystemSolP2 C₁ C₂ t,
        3 / 2 * gaugeSystemSolQ4 C₁ C₂ t, -2 / 3 * gaugeSystemSolP2 C₁ C₂ t, 0,
        -3 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        9 / 8 * gaugeSystemSolQ4 C₁ C₂ t - 1 / 3 * gaugeSystemSolP2 C₁ C₂ t,
        -3 / 2 * gaugeSystemSolQ4 C₁ C₂ t + 2 / 3 * gaugeSystemSolP2 C₁ C₂ t,
        -3 / 4 * gaugeSystemSolQ4 C₁ C₂ t, 0] t := by
    rw [hasDerivAt_pi]; intro K
    rcases gsd_fin10_cases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hq₄.const_mul (-1 / 2)).congr_deriv (by dsimp; norm_num; ring)
    · exact (hq₄.const_mul (-1 / 2)).congr_deriv (by dsimp; norm_num; ring)
    · exact hp₂
    · exact hq₄
    · exact hasDerivAt_const t 0
    · exact hp₂.neg.congr_deriv (by dsimp; norm_num)
    · exact ((hp₂.const_mul (3 / 4)).add (hq₄.const_mul (1 / 2))).congr_deriv
        (by dsimp; norm_num; ring)
    · exact (hp₂.neg.sub hq₄).congr_deriv (by dsimp; norm_num)
    · exact (hp₂.const_mul (-1 / 2)).congr_deriv (by dsimp; norm_num; ring)
    · exact hasDerivAt_const t 0
  rw [hw.deriv, grad_gaugeSystemPotential2]
  ext K; rw [Matrix.mulVec, dotProduct, gsd_sum_fin10]
  rcases gsd_fin10_cases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [gaugeSystemSymplectic2_apply, gaugeSystemSol10_apply]; dsimp; norm_num
     first | done | ring)

end ReducedDynamicsAndSolution

/-! ### 4. Montani–Wotzasek gauge zero modes and Castellani second-order invariance -/

section GaugeModesAndCastellani

/-- First Montani–Wotzasek gauge zero mode $v^{(1)}_1 = (0, 0, 2, 0, 0, 0, 1, -2)$ on
`Fin (6 + 2) → ℝ`. -/
def gaugeSystemGaugeMode1 : Fin (6 + 2) → ℝ := ![0, 0, 2, 0, 0, 0, 1, -2]

theorem gaugeSystemGaugeMode1_def :
    gaugeSystemGaugeMode1 = ![0, 0, 2, 0, 0, 0, 1, -2] := (rfl)

@[simp, grind =] theorem gaugeSystemGaugeMode1_apply (I : Fin (6 + 2)) :
    gaugeSystemGaugeMode1 I = (![0, 0, 2, 0, 0, 0, 1, -2] : Fin (6 + 2) → ℝ) I := (rfl)

/-- Second Montani–Wotzasek gauge zero mode $v^{(1)}_2 = (2, -1, 1, -1, 0, 0, 0, 0)$ on
`Fin (6 + 2) → ℝ`. -/
def gaugeSystemGaugeMode2 : Fin (6 + 2) → ℝ := ![2, -1, 1, -1, 0, 0, 0, 0]

theorem gaugeSystemGaugeMode2_def :
    gaugeSystemGaugeMode2 = ![2, -1, 1, -1, 0, 0, 0, 0] := (rfl)

@[simp, grind =] theorem gaugeSystemGaugeMode2_apply (I : Fin (6 + 2)) :
    gaugeSystemGaugeMode2 I = (![2, -1, 1, -1, 0, 0, 0, 0] : Fin (6 + 2) → ℝ) I := (rfl)

/-- `gaugeSystemGaugeMode1` and `gaugeSystemGaugeMode2` are linearly independent over `ℝ`. -/
theorem linearIndependent_gaugeSystemGaugeModes :
    LinearIndependent ℝ ![gaugeSystemGaugeMode1, gaugeSystemGaugeMode2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  have h1 := congrFun hc 1; have h6 := congrFun hc 6
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    gaugeSystemGaugeMode1_apply, gaugeSystemGaugeMode2_apply] at h1 h6
  dsimp at h1 h6
  rcases gsd_fin2_cases α with rfl | rfl <;> linarith

/-- Complete right-nullspace characterization of `gaugeSystemSymplectic1`: `gaugeSystemGaugeMode1`
and `gaugeSystemGaugeMode2` span `ker gaugeSystemSymplectic1`. -/
theorem mulVec_gaugeSystemSymplectic1_eq_zero_iff (v : Fin (6 + 2) → ℝ) :
    gaugeSystemSymplectic1.mulVec v = 0 ↔
      ∃ c₁ c₂ : ℝ, v = c₁ • gaugeSystemGaugeMode1 + c₂ • gaugeSystemGaugeMode2 := by
  constructor
  · intro hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
    have h4 := congrFun hv 4; have h5 := congrFun hv 5; have h6 := congrFun hv 6
    simp only [Matrix.mulVec, dotProduct, gsd_sum_fin8, gaugeSystemSymplectic1_apply,
      Pi.zero_apply] at h0 h1 h2 h4 h5 h6
    dsimp at h0 h1 h2 h4 h5 h6
    norm_num at h0 h1 h2 h4 h5 h6
    refine ⟨v 6, -v 1, ?_⟩
    ext I
    rcases gsd_fin8_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaugeSystemGaugeMode1_apply,
        gaugeSystemGaugeMode2_apply]; dsimp; norm_num; first | done | linarith)
  · rintro ⟨c₁, c₂, rfl⟩; ext I
    simp only [Matrix.mulVec, dotProduct, gsd_sum_fin8, gaugeSystemSymplectic1_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      gaugeSystemGaugeMode1_apply, gaugeSystemGaugeMode2_apply]
    rcases gsd_fin8_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp; norm_num; first | done | ring)

/-- Complete left-nullspace characterization of `gaugeSystemSymplectic1`. -/
theorem transpose_mulVec_gaugeSystemSymplectic1_eq_zero_iff (v : Fin (6 + 2) → ℝ) :
    gaugeSystemSymplectic1.transpose.mulVec v = 0 ↔
      ∃ c₁ c₂ : ℝ, v = c₁ • gaugeSystemGaugeMode1 + c₂ • gaugeSystemGaugeMode2 := by
  rw [← faddeevJackiwMatrix_gaugeSystemOneForm1 0,
    faddeevJackiwMatrix_transpose_mulVec_eq_zero_iff,
    faddeevJackiwMatrix_gaugeSystemOneForm1, mulVec_gaugeSystemSymplectic1_eq_zero_iff]

/-- `gaugeSystemGaugeMode1` is a genuine Montani–Wotzasek gauge zero mode of
`(gaugeSystemOneForm1, gaugeSystemPotential1)`. -/
theorem isGaugeZeroMode_gaugeSystemGaugeMode1 :
    IsGaugeZeroMode gaugeSystemOneForm1 gaugeSystemPotential1 (fun _ ↦ gaugeSystemGaugeMode1) := by
  rw [isGaugeZeroMode_iff]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [faddeevJackiwMatrix_gaugeSystemOneForm1, mulVec_gaugeSystemSymplectic1_eq_zero_iff]
    exact ⟨1, 0, by simp⟩
  · rw [grad_gaugeSystemPotential1, dotProduct, gsd_sum_fin8]
    simp only [gaugeSystemGaugeMode1_apply]; dsimp; norm_num

/-- `gaugeSystemGaugeMode2` is a genuine Montani–Wotzasek gauge zero mode of
`(gaugeSystemOneForm1, gaugeSystemPotential1)`. -/
theorem isGaugeZeroMode_gaugeSystemGaugeMode2 :
    IsGaugeZeroMode gaugeSystemOneForm1 gaugeSystemPotential1 (fun _ ↦ gaugeSystemGaugeMode2) := by
  rw [isGaugeZeroMode_iff]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [faddeevJackiwMatrix_gaugeSystemOneForm1, mulVec_gaugeSystemSymplectic1_eq_zero_iff]
    exact ⟨0, 1, by simp⟩
  · rw [grad_gaugeSystemPotential1, dotProduct, gsd_sum_fin8]
    simp only [gaugeSystemGaugeMode2_apply]; dsimp; norm_num; first | done | ring

/-- First-extended 8D Montani–Wotzasek gauge shift
$\delta z(t) = \epsilon_1(t) v^{(1)}_1 + \epsilon_2(t) v^{(1)}_2$. -/
def gaugeSystemDelta1 (ε₁ ε₂ : ℝ → ℝ) (t : ℝ) : Fin (6 + 2) → ℝ :=
  ε₁ t • gaugeSystemGaugeMode1 + ε₂ t • gaugeSystemGaugeMode2

theorem gaugeSystemDelta1_def (ε₁ ε₂ : ℝ → ℝ) (t : ℝ) :
    gaugeSystemDelta1 ε₁ ε₂ t =
      ε₁ t • gaugeSystemGaugeMode1 + ε₂ t • gaugeSystemGaugeMode2 := (rfl)

@[simp, grind =] theorem gaugeSystemDelta1_apply (ε₁ ε₂ : ℝ → ℝ) (t : ℝ) (I : Fin (6 + 2)) :
    gaugeSystemDelta1 ε₁ ε₂ t I =
      ε₁ t * gaugeSystemGaugeMode1 I + ε₂ t * gaugeSystemGaugeMode2 I := (rfl)

/-- Four-component configuration gauge shift
$\delta q(t) = (2\epsilon_2(t), -\epsilon_2(t), 2\epsilon_1(t) + \epsilon_2(t), -\epsilon_2(t))$. -/
def gaugeSystemDeltaQ (ε₁ ε₂ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![2 * ε₂ t, -ε₂ t, 2 * ε₁ t + ε₂ t, -ε₂ t]

theorem gaugeSystemDeltaQ_def (ε₁ ε₂ : ℝ → ℝ) (t : ℝ) :
    gaugeSystemDeltaQ ε₁ ε₂ t = ![2 * ε₂ t, -ε₂ t, 2 * ε₁ t + ε₂ t, -ε₂ t] := (rfl)

@[simp, grind =] theorem gaugeSystemDeltaQ_apply (ε₁ ε₂ : ℝ → ℝ) (t : ℝ) (i : Fin 4) :
    gaugeSystemDeltaQ ε₁ ε₂ t i =
      (![2 * ε₂ t, -ε₂ t, 2 * ε₁ t + ε₂ t, -ε₂ t] : Fin 4 → ℝ) i := (rfl)

/-- The first four components `(q₁, q₂, q₃, q₄)` of `gaugeSystemDelta1` match
`gaugeSystemDeltaQ`. -/
theorem gaugeSystemDelta1_coord_eq_deltaQ (ε₁ ε₂ : ℝ → ℝ) (t : ℝ) (i : Fin 4) :
    gaugeSystemDelta1 ε₁ ε₂ t (Fin.castAdd 2 (Fin.castAdd 2 i)) =
      gaugeSystemDeltaQ ε₁ ε₂ t i := by
  rcases gsd_fin4_cases i with rfl | rfl | rfl | rfl <;>
    (simp only [gaugeSystemDelta1_apply, gaugeSystemDeltaQ_apply,
      gaugeSystemGaugeMode1_apply, gaugeSystemGaugeMode2_apply]; dsimp; norm_num
     first | done | ring)

private lemma gsd_oneForm1_eq (z : Fin (6 + 2) → ℝ) :
    gaugeSystemOneForm1 z =
      ![0, z 4 - z 5, z 4, z 5, 0, 0, 2 * (z 0 + z 1 + z 3), z 0 + z 1 + z 3 + z 4] := by
  ext I
  rcases gsd_fin8_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : Fin (6 + 2)) = Fin.castAdd 2 0 from rfl, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (1 : Fin (6 + 2)) = Fin.castAdd 2 1 from rfl, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (2 : Fin (6 + 2)) = Fin.castAdd 2 2 from rfl, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (3 : Fin (6 + 2)) = Fin.castAdd 2 3 from rfl, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (4 : Fin (6 + 2)) = Fin.castAdd 2 4 from rfl, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (5 : Fin (6 + 2)) = Fin.castAdd 2 5 from rfl, gaugeSystemOneForm1_castAdd]; simp
  · rw [show (6 : Fin (6 + 2)) = Fin.natAdd 6 0 from rfl, gaugeSystemOneForm1_natAdd]; simp
  · rw [show (7 : Fin (6 + 2)) = Fin.natAdd 6 1 from rfl, gaugeSystemOneForm1_natAdd]; simp

private lemma gsd_oneForm1_shift (y : Fin (6 + 2) → ℝ) (c : ℝ) (α : Fin 2) :
    gaugeSystemOneForm1 (y + c • (![gaugeSystemGaugeMode1, gaugeSystemGaugeMode2] α)) =
      gaugeSystemOneForm1 y := by
  ext I; rw [gsd_oneForm1_eq, gsd_oneForm1_eq]
  rcases gsd_fin2_cases α with rfl | rfl <;>
    rcases gsd_fin8_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaugeSystemGaugeMode1_apply,
      gaugeSystemGaugeMode2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
     first | done | (dsimp; first | done | ring))

private lemma gsd_potential1_shift (y : Fin (6 + 2) → ℝ) (c : ℝ) (α : Fin 2) :
    gaugeSystemPotential1 (y + c • (![gaugeSystemGaugeMode1, gaugeSystemGaugeMode2] α)) =
      gaugeSystemPotential1 y := by
  rw [gaugeSystemPotential1_apply, gaugeSystemPotential1_apply]
  rcases gsd_fin2_cases α with rfl | rfl <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaugeSystemGaugeMode1_apply,
      gaugeSystemGaugeMode2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp; norm_num
     first | done | ring)

private lemma gsd_grad_potential1_shift (y : Fin (6 + 2) → ℝ) (c : ℝ) (α : Fin 2) :
    grad gaugeSystemPotential1 (y + c • (![gaugeSystemGaugeMode1, gaugeSystemGaugeMode2] α)) =
      grad gaugeSystemPotential1 y := by
  ext I; rw [grad_gaugeSystemPotential1, grad_gaugeSystemPotential1]
  rcases gsd_fin2_cases α with rfl | rfl <;>
    rcases gsd_fin8_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaugeSystemGaugeMode1_apply,
      gaugeSystemGaugeMode2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
     first | done | (dsimp; first | done | ring))

/-- Unconditional exact gauge invariance of the first-extended 8D Faddeev–Jackiw Lagrangian
$\mathcal{L}^{(1)}$ for arbitrary independent differentiable parameters `ε₁, ε₂ : ℝ → ℝ`. -/
theorem faddeevJackiwLagrangian_gaugeSystem1_gauge_eq
    {z : ℝ → Fin (6 + 2) → ℝ} {ε₁ ε₂ : ℝ → ℝ} {t : ℝ}
    (hz : DifferentiableAt ℝ z t) (hε₁ : DifferentiableAt ℝ ε₁ t)
    (hε₂ : DifferentiableAt ℝ ε₂ t) :
    faddeevJackiwLagrangian gaugeSystemOneForm1 gaugeSystemPotential1
        (z t + gaugeSystemDelta1 ε₁ ε₂ t, deriv (z + gaugeSystemDelta1 ε₁ ε₂) t) =
      faddeevJackiwLagrangian gaugeSystemOneForm1 gaugeSystemPotential1 (z t, deriv z t) := by
  let v : Fin 2 → Fin (6 + 2) → ℝ := ![gaugeSystemGaugeMode1, gaugeSystemGaugeMode2]
  let ε : Fin 2 → ℝ → ℝ := ![ε₁, ε₂]
  have hsum : ∀ s, gaugeSystemDelta1 ε₁ ε₂ s = ∑ α : Fin 2, ε α s • v α := fun s ↦ by
    rw [Fin.sum_univ_two]; rfl
  have hfn : z + gaugeSystemDelta1 ε₁ ε₂ = fun s ↦ z s + ∑ α : Fin 2, ε α s • v α :=
    funext fun s ↦ by simp [hsum s]
  rw [hsum t, hfn]
  refine faddeevJackiwLagrangian_const_gauge_eq gsd_oneForm1_shift gsd_potential1_shift
    (fun α ↦ ?_) hz (fun α ↦ by rcases gsd_fin2_cases α with rfl | rfl <;> assumption)
  rw [gsd_oneForm1_eq, dotProduct, gsd_sum_fin8]
  rcases gsd_fin2_cases α with rfl | rfl <;>
    (simp only [v, gaugeSystemGaugeMode1_apply, gaugeSystemGaugeMode2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp; norm_num; first | done | ring)

/-- Unconditional exact gauge invariance of the first-extended 8D Faddeev–Jackiw equation of motion
$f^{(1)} \dot{z}(t) = \nabla V^{(1)}(z(t))$ for arbitrary independent differentiable parameters
`ε₁, ε₂ : ℝ → ℝ`. -/
theorem faddeevJackiwEOM_gaugeSystem1_gauge_iff
    {z : ℝ → Fin (6 + 2) → ℝ} {ε₁ ε₂ : ℝ → ℝ} {t : ℝ}
    (hz : DifferentiableAt ℝ z t) (hε₁ : DifferentiableAt ℝ ε₁ t)
    (hε₂ : DifferentiableAt ℝ ε₂ t) :
    (faddeevJackiwMatrix gaugeSystemOneForm1 (z t + gaugeSystemDelta1 ε₁ ε₂ t)).mulVec
        (deriv (z + gaugeSystemDelta1 ε₁ ε₂) t) =
      grad gaugeSystemPotential1 (z t + gaugeSystemDelta1 ε₁ ε₂ t) ↔
      (faddeevJackiwMatrix gaugeSystemOneForm1 (z t)).mulVec (deriv z t) =
        grad gaugeSystemPotential1 (z t) := by
  let v : Fin 2 → Fin (6 + 2) → ℝ := ![gaugeSystemGaugeMode1, gaugeSystemGaugeMode2]
  let ε : Fin 2 → ℝ → ℝ := ![ε₁, ε₂]
  have hsum : ∀ s, gaugeSystemDelta1 ε₁ ε₂ s = ∑ α : Fin 2, ε α s • v α := fun s ↦ by
    rw [Fin.sum_univ_two]; rfl
  have hfn : z + gaugeSystemDelta1 ε₁ ε₂ = fun s ↦ z s + ∑ α : Fin 2, ε α s • v α :=
    funext fun s ↦ by simp [hsum s]
  rw [hsum t, hfn]
  refine faddeevJackiw_const_matrix_gauge_iff faddeevJackiwMatrix_gaugeSystemOneForm1
    (fun α ↦ ?_) gsd_grad_potential1_shift hz
    (fun α ↦ by rcases gsd_fin2_cases α with rfl | rfl <;> assumption)
  rw [mulVec_gaugeSystemSymplectic1_eq_zero_iff]
  rcases gsd_fin2_cases α with rfl | rfl
  · exact ⟨1, 0, by simp [v]⟩
  · exact ⟨0, 1, by simp [v]⟩

private lemma gsd_hasDerivAt_deltaQ {ε₁ ε₂ : ℝ → ℝ} {t : ℝ}
    (hε₁ : DifferentiableAt ℝ ε₁ t) (hε₂ : DifferentiableAt ℝ ε₂ t) :
    HasDerivAt (gaugeSystemDeltaQ ε₁ ε₂)
      ![2 * deriv ε₂ t, -deriv ε₂ t, 2 * deriv ε₁ t + deriv ε₂ t, -deriv ε₂ t] t := by
  rw [hasDerivAt_pi]; intro i; rcases gsd_fin4_cases i with rfl | rfl | rfl | rfl
  · exact hε₂.hasDerivAt.const_mul 2
  · exact hε₂.hasDerivAt.neg
  · exact (hε₁.hasDerivAt.const_mul 2).add hε₂.hasDerivAt
  · exact hε₂.hasDerivAt.neg

private lemma gsd_deriv_add_deltaQ {q : ℝ → Fin 4 → ℝ} {ε₁ ε₂ : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hε₁ : DifferentiableAt ℝ ε₁ t)
    (hε₂ : DifferentiableAt ℝ ε₂ t) :
    deriv (q + gaugeSystemDeltaQ ε₁ ε₂) t =
      deriv q t + ![2 * deriv ε₂ t, -deriv ε₂ t, 2 * deriv ε₁ t + deriv ε₂ t, -deriv ε₂ t] :=
  (hq.hasDerivAt.add (gsd_hasDerivAt_deltaQ hε₁ hε₂)).deriv

/-- Exact finite variation identity for Brown's second-order singular Lagrangian
`gaugeSystemLagrangian` under `q ↦ q + gaugeSystemDeltaQ ε₁ ε₂`. -/
theorem gaugeSystemLagrangian_gauge_sub
    {q : ℝ → Fin 4 → ℝ} {ε₁ ε₂ : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hε₁ : DifferentiableAt ℝ ε₁ t)
    (hε₂ : DifferentiableAt ℝ ε₂ t) :
    gaugeSystemLagrangian
        (q t + gaugeSystemDeltaQ ε₁ ε₂ t, deriv (q + gaugeSystemDeltaQ ε₁ ε₂) t) -
      gaugeSystemLagrangian (q t, deriv q t) =
      2 * (ε₂ t + deriv ε₁ t) * (q t 0 + deriv q t 1 + deriv q t 2) +
        2 * (ε₂ t + deriv ε₁ t) ^ 2 := by
  rw [gsd_deriv_add_deltaQ hq hε₁ hε₂, gaugeSystemLagrangian_mk, gaugeSystemLagrangian_mk]
  simp only [Pi.add_apply, gaugeSystemDeltaQ_apply]; dsimp; ring

/-- Under the Castellani relation $\epsilon_2(t) = -\dot{\epsilon}_1(t)$, Brown's second-order
Lagrangian `gaugeSystemLagrangian` is strictly invariant at `t`. -/
theorem gaugeSystemLagrangian_gauge_eq_of_castellani
    {q : ℝ → Fin 4 → ℝ} {ε₁ ε₂ : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hε₁ : DifferentiableAt ℝ ε₁ t)
    (hε₂ : DifferentiableAt ℝ ε₂ t) (hcast : ε₂ t = -deriv ε₁ t) :
    gaugeSystemLagrangian
        (q t + gaugeSystemDeltaQ ε₁ ε₂ t, deriv (q + gaugeSystemDeltaQ ε₁ ε₂) t) =
      gaugeSystemLagrangian (q t, deriv q t) := by
  have h := gaugeSystemLagrangian_gauge_sub hq hε₁ hε₂
  rw [hcast] at h; linarith

private noncomputable def gsd_dotCLM4 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)

private lemma gsd_dotCLM4_apply (p w : Fin 4 → ℝ) : gsd_dotCLM4 p w = dotProduct p w := by
  simp only [gsd_dotCLM4, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

private lemma gsd_grad_lagrangian_pos (q v : Fin 4 → ℝ) :
    grad (fun y ↦ gaugeSystemLagrangian (y, v)) q =
      ![2 * q 0 + q 1 + q 3 + v 1 + v 2, q 0 + 2 * q 3, 0, q 0 + 2 * q 1] := by
  ext i; rw [grad_apply]
  let c : ℝ := (v 3 - v 1) ^ 2
  have hf₁ : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0 + (v 1 + v 2)) q :=
    (gsd_diff_coord 0 q).fun_add (differentiableAt_const _)
  have hsq₁ : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (y 0 + (v 1 + v 2)) ^ 2) q := by
    rw [show (fun y : Fin 4 → ℝ ↦ (y 0 + (v 1 + v 2)) ^ 2) =
      fun y ↦ (y 0 + (v 1 + v 2)) * (y 0 + (v 1 + v 2)) from funext fun y ↦ sq _]
    exact hf₁.fun_mul hf₁
  have h01 := (gsd_diff_coord 0 q).fun_add ((gsd_diff_coord 1 q).const_mul 2)
  have h03 := (gsd_diff_coord 0 q).fun_add ((gsd_diff_coord 3 q).const_mul 2)
  rw [show (fun y : Fin 4 → ℝ ↦ gaugeSystemLagrangian (y, v)) =
      fun y ↦ (1 / 2 : ℝ) * (((y 0 + (v 1 + v 2)) ^ 2 + c) +
        (y 0 + (2 : ℝ) * y 1) * (y 0 + (2 : ℝ) * y 3)) from
      funext fun y ↦ by rw [gaugeSystemLagrangian_mk]; ring,
    partialDeriv_const_mul,
    partialDeriv_add i (hsq₁.fun_add (differentiableAt_const c)) (h01.fun_mul h03),
    partialDeriv_add i hsq₁ (differentiableAt_const c), partialDeriv_const, add_zero,
    gsd_pd_sq i hf₁, partialDeriv_add i (gsd_diff_coord 0 q) (differentiableAt_const _),
    partialDeriv_const, add_zero, partialDeriv_mul i h01 h03,
    partialDeriv_add i (gsd_diff_coord 0 q) ((gsd_diff_coord 1 q).const_mul 2),
    partialDeriv_add i (gsd_diff_coord 0 q) ((gsd_diff_coord 3 q).const_mul 2),
    partialDeriv_const_mul, partialDeriv_const_mul,
    gsd_pd_coord i 0 q, gsd_pd_coord i 1 q, gsd_pd_coord i 3 q]
  rcases gsd_fin4_cases i with rfl | rfl | rfl | rfl <;> (dsimp; norm_num; first | done | ring)

private lemma gsd_fderiv_lagrangian_vel (q v : Fin 4 → ℝ) :
    fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q, u)) v =
      gsd_dotCLM4 (lagrangianMomentum gaugeSystemLagrangian q v) := by
  ext w; rw [fderiv_apply_eq_dotProduct_grad, ← lagrangianMomentum_def, gsd_dotCLM4_apply]

private lemma gsd_fderiv_lagrangian_pos (q v : Fin 4 → ℝ) :
    fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, v)) q =
      gsd_dotCLM4 ![2 * q 0 + q 1 + q 3 + v 1 + v 2, q 0 + 2 * q 3, 0, q 0 + 2 * q 1] := by
  ext w; rw [fderiv_apply_eq_dotProduct_grad, gsd_grad_lagrangian_pos, gsd_dotCLM4_apply]

/-- Under the Castellani relation $\forall s,\; \epsilon_2(s) = -\dot{\epsilon}_1(s)$, the
second-order Euler–Lagrange equation of `gaugeSystemLagrangian` is strictly invariant under
`q ↦ q + gaugeSystemDeltaQ ε₁ ε₂`. -/
theorem eulerLagrange_gaugeSystemLagrangian_gauge_iff_of_castellani
    {q : ℝ → Fin 4 → ℝ} {ε₁ ε₂ : ℝ → ℝ} (hq : Differentiable ℝ q)
    (hε₁ : Differentiable ℝ ε₁) (hε₂ : Differentiable ℝ ε₂)
    (hcast : ∀ s, ε₂ s = -deriv ε₁ s) (t : ℝ) :
    let q' := q + gaugeSystemDeltaQ ε₁ ε₂
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q' s, u)) (deriv q' s))
        (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q' t)) (q' t)) t ↔
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q s, u)) (deriv q s))
        (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q t)) (q t)) t := by
  intro q'
  have hvel : (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q' s, u)) (deriv q' s)) =
      fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q s, u)) (deriv q s) := by
    ext s : 1
    rw [gsd_fderiv_lagrangian_vel, gsd_fderiv_lagrangian_vel,
      show q' = q + gaugeSystemDeltaQ ε₁ ε₂ from rfl,
      gsd_deriv_add_deltaQ (hq s) (hε₁ s) (hε₂ s)]
    congr 1; ext j
    rw [lagrangianMomentum_gaugeSystemLagrangian, lagrangianMomentum_gaugeSystemLagrangian]
    rcases gsd_fin4_cases j with rfl | rfl | rfl | rfl <;>
      (simp only [Pi.add_apply, gaugeSystemDeltaQ_apply, hcast s]; dsimp; first | done | ring)
  have hpos : fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q' t)) (q' t) =
      fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q t)) (q t) := by
    rw [gsd_fderiv_lagrangian_pos, gsd_fderiv_lagrangian_pos,
      show q' = q + gaugeSystemDeltaQ ε₁ ε₂ from rfl,
      gsd_deriv_add_deltaQ (hq t) (hε₁ t) (hε₂ t)]
    congr 1; ext i
    rcases gsd_fin4_cases i with rfl | rfl | rfl | rfl <;>
      (simp only [Pi.add_apply, gaugeSystemDeltaQ_apply, hcast t]; dsimp; first | done | ring)
  rw [hvel, hpos]

/-- Pointwise necessity of the Castellani relation: if both `q` and `q + gaugeSystemDeltaQ ε₁ ε₂`
satisfy the second-order Euler–Lagrange equation of `gaugeSystemLagrangian` at `t`, then
`ε₂ t = -deriv ε₁ t`. -/
theorem castellani_of_eulerLagrange_gaugeSystemLagrangian
    {q : ℝ → Fin 4 → ℝ} {ε₁ ε₂ : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hε₁ : DifferentiableAt ℝ ε₁ t)
    (hε₂ : DifferentiableAt ℝ ε₂ t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q s, u)) (deriv q s))
      (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q t)) (q t)) t)
    (hEL' :
      let q' := q + gaugeSystemDeltaQ ε₁ ε₂
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q' s, u)) (deriv q' s))
        (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q' t)) (q' t)) t) :
    ε₂ t = -deriv ε₁ t := by
  let ev0 : ((Fin 4 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)
  have hzero : ∀ γ : ℝ → Fin 4 → ℝ,
      (fun s ↦ ev0 (fderiv ℝ (fun u ↦ gaugeSystemLagrangian (γ s, u)) (deriv γ s))) =
        fun _ ↦ 0 := fun γ ↦ funext fun s ↦ by
    rw [show ev0 (fderiv ℝ (fun u ↦ gaugeSystemLagrangian (γ s, u)) (deriv γ s)) =
        (fderiv ℝ (fun u ↦ gaugeSystemLagrangian (γ s, u)) (deriv γ s)) (Pi.single 0 1) from rfl,
      gsd_fderiv_lagrangian_vel, gsd_dotCLM4_apply, dotProduct, Fin.sum_univ_four]
    simp only [Pi.single_apply, lagrangianMomentum_gaugeSystemLagrangian_zero]
    dsimp; norm_num
  have h1 := ev0.hasFDerivAt.comp_hasDerivAt t hEL
  have h2 := ev0.hasFDerivAt.comp_hasDerivAt t hEL'
  change HasDerivAt (fun s ↦ ev0 (fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q s, u)) (deriv q s)))
    (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q t)) (q t) (Pi.single 0 1)) t at h1
  change HasDerivAt (fun s ↦ ev0 (fderiv ℝ (fun u ↦
      gaugeSystemLagrangian ((q + gaugeSystemDeltaQ ε₁ ε₂) s, u))
      (deriv (q + gaugeSystemDeltaQ ε₁ ε₂) s)))
    (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv (q + gaugeSystemDeltaQ ε₁ ε₂) t))
      ((q + gaugeSystemDeltaQ ε₁ ε₂) t) (Pi.single 0 1)) t at h2
  rw [hzero q] at h1
  rw [hzero (q + gaugeSystemDeltaQ ε₁ ε₂)] at h2
  have eq1 : fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q t)) (q t) (Pi.single 0 1) = 0 :=
    h1.unique (hasDerivAt_const t 0)
  have eq2 : fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv (q + gaugeSystemDeltaQ ε₁ ε₂) t))
      ((q + gaugeSystemDeltaQ ε₁ ε₂) t) (Pi.single 0 1) = 0 :=
    h2.unique (hasDerivAt_const t 0)
  rw [gsd_fderiv_lagrangian_pos, gsd_dotCLM4_apply, dotProduct, Fin.sum_univ_four] at eq1 eq2
  rw [gsd_deriv_add_deltaQ hq hε₁ hε₂] at eq2
  simp only [Pi.add_apply, Pi.single_apply, gaugeSystemDeltaQ_apply] at eq1 eq2
  dsimp at eq1 eq2; linarith

/-- Two-parameter oscillating trajectory solving the second-order Euler–Lagrange equation of
`gaugeSystemLagrangian` with reduced coordinates `(gaugeSystemSolQ4 C₁ C₂,
gaugeSystemSolP2 C₁ C₂)`. -/
noncomputable def gaugeSystemSecondOrderSol (C₁ C₂ t : ℝ) : Fin 4 → ℝ :=
  let q₄ := gaugeSystemSolQ4 C₁ C₂ t
  let p₂ := gaugeSystemSolP2 C₁ C₂ t
  ![-1 / 2 * q₄, -1 / 2 * q₄, 1 / 3 * p₂ + 1 / 2 * q₄, q₄]

theorem gaugeSystemSecondOrderSol_def (C₁ C₂ t : ℝ) :
    gaugeSystemSecondOrderSol C₁ C₂ t =
      ![-1 / 2 * gaugeSystemSolQ4 C₁ C₂ t, -1 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        1 / 3 * gaugeSystemSolP2 C₁ C₂ t + 1 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        gaugeSystemSolQ4 C₁ C₂ t] := (rfl)

@[simp, grind =] theorem gaugeSystemSecondOrderSol_apply (C₁ C₂ t : ℝ) (i : Fin 4) :
    gaugeSystemSecondOrderSol C₁ C₂ t i =
      (![-1 / 2 * gaugeSystemSolQ4 C₁ C₂ t, -1 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        1 / 3 * gaugeSystemSolP2 C₁ C₂ t + 1 / 2 * gaugeSystemSolQ4 C₁ C₂ t,
        gaugeSystemSolQ4 C₁ C₂ t] : Fin 4 → ℝ) i := (rfl)

/-- `gaugeSystemSecondOrderSol C₁ C₂` satisfies the second-order Euler–Lagrange equation of
`gaugeSystemLagrangian` for all `C₁, C₂, t : ℝ`. -/
theorem eulerLagrange_gaugeSystemSecondOrderSol (C₁ C₂ t : ℝ) :
    let q := gaugeSystemSecondOrderSol C₁ C₂
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q s, u)) (deriv q s))
      (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q t)) (q t)) t := by
  intro q
  have hq_deriv : ∀ s : ℝ, HasDerivAt q
      ![1 / 3 * gaugeSystemSolP2 C₁ C₂ s, 1 / 3 * gaugeSystemSolP2 C₁ C₂ s,
        1 / 2 * gaugeSystemSolQ4 C₁ C₂ s - 1 / 3 * gaugeSystemSolP2 C₁ C₂ s,
        -2 / 3 * gaugeSystemSolP2 C₁ C₂ s] s := fun s ↦ by
    have hq₄ := hasDerivAt_gaugeSystemSolQ4 C₁ C₂ s
    have hp₂ := hasDerivAt_gaugeSystemSolP2 C₁ C₂ s
    rw [hasDerivAt_pi]; intro i; rcases gsd_fin4_cases i with rfl | rfl | rfl | rfl
    · exact (hq₄.const_mul (-1 / 2)).congr_deriv (by dsimp; ring)
    · exact (hq₄.const_mul (-1 / 2)).congr_deriv (by dsimp; ring)
    · exact ((hp₂.const_mul (1 / 3)).add (hq₄.const_mul (1 / 2))).congr_deriv (by dsimp; ring)
    · exact hq₄
  have hvel : (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q s, u)) (deriv q s)) =
      fun s ↦ gsd_dotCLM4 ![0, gaugeSystemSolP2 C₁ C₂ s, 0, -gaugeSystemSolP2 C₁ C₂ s] := by
    ext s : 1
    rw [gsd_fderiv_lagrangian_vel, (hq_deriv s).deriv, lagrangianMomentum_gaugeSystemLagrangian]
    congr 1; ext j; rcases gsd_fin4_cases j with rfl | rfl | rfl | rfl <;>
      (simp only [q, gaugeSystemSecondOrderSol_apply]; dsimp; first | done | ring)
  have hp_vec : HasDerivAt
      (fun s ↦ (![0, gaugeSystemSolP2 C₁ C₂ s, 0, -gaugeSystemSolP2 C₁ C₂ s] : Fin 4 → ℝ))
      ![0, 3 / 2 * gaugeSystemSolQ4 C₁ C₂ t, 0, -3 / 2 * gaugeSystemSolQ4 C₁ C₂ t] t := by
    have hp₂ := hasDerivAt_gaugeSystemSolP2 C₁ C₂ t
    rw [hasDerivAt_pi]; intro j; rcases gsd_fin4_cases j with rfl | rfl | rfl | rfl
    · exact hasDerivAt_const t 0
    · exact hp₂
    · exact hasDerivAt_const t 0
    · exact hp₂.neg.congr_deriv (by dsimp; ring)
  rw [hvel]; refine (gsd_dotCLM4.hasFDerivAt.comp_hasDerivAt t hp_vec).congr_deriv ?_
  rw [gsd_fderiv_lagrangian_pos, (hq_deriv t).deriv]
  congr 1; ext i; rcases gsd_fin4_cases i with rfl | rfl | rfl | rfl <;>
    (simp only [q, gaugeSystemSecondOrderSol_apply]; dsimp; first | done | ring)

/-- The stationary zero trajectory `q = 0` satisfies `gaugeSystemLagrangian (0, 0) = 0` and the
second-order Euler–Lagrange equation of `gaugeSystemLagrangian` for all `t : ℝ`. -/
theorem eulerLagrange_gaugeSystemLagrangian_zero (t : ℝ) :
    let q : ℝ → Fin 4 → ℝ := 0
    gaugeSystemLagrangian (q t, deriv q t) = 0 ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q s, u)) (deriv q s))
        (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q t)) (q t)) t := by
  intro q
  have hq : q = gaugeSystemSecondOrderSol 0 0 := by
    ext s i; rcases gsd_fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [q, gaugeSystemSecondOrderSol_apply]
  refine ⟨?_, ?_⟩
  · have hd : deriv q t = 0 := by simp [q]
    rw [hd, gaugeSystemLagrangian_mk]; simp [q]
  · rw [hq]; exact eulerLagrange_gaugeSystemSecondOrderSol 0 0 t

/-- Counterexample for unconditional second-order Lagrangian invariance: for `q = 0`, `ε₁ = 0`,
and `ε₂ = 1`, `gaugeSystemLagrangian` evaluates to `2 ≠ 0` along the shifted trajectory at
`t = 0`. -/
theorem gaugeSystemLagrangian_const_eps2_eq_two :
    let q : ℝ → Fin 4 → ℝ := 0
    let q' := q + gaugeSystemDeltaQ (fun _ ↦ 0) (fun _ ↦ 1)
    gaugeSystemLagrangian (q' 0, deriv q' 0) = 2 ∧
      gaugeSystemLagrangian (q' 0, deriv q' 0) ≠ gaugeSystemLagrangian (q 0, deriv q 0) := by
  intro q q'
  have hsub := gaugeSystemLagrangian_gauge_sub (q := q) (ε₁ := fun _ ↦ 0) (ε₂ := fun _ ↦ 1)
    (t := 0) (differentiableAt_const 0) (differentiableAt_const 0) (differentiableAt_const 1)
  have hq0 : gaugeSystemLagrangian (q 0, deriv q 0) = 0 :=
    (eulerLagrange_gaugeSystemLagrangian_zero 0).1
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := deriv_const 0 0
  have hdq : deriv q 0 = 0 := deriv_const 0 0
  change gaugeSystemLagrangian (q' 0, deriv q' 0) - gaugeSystemLagrangian (q 0, deriv q 0) = _
    at hsub
  rw [hq0, hd0, hdq] at hsub
  simp only [q, Pi.zero_apply] at hsub
  have hval : gaugeSystemLagrangian (q' 0, deriv q' 0) = 2 := by linarith
  exact ⟨hval, by rw [hval, hq0]; norm_num⟩

/-- Counterexample for unconditional second-order Euler–Lagrange invariance: shifting `q = 0` by
`gaugeSystemDeltaQ (fun _ ↦ 0) (fun _ ↦ 1)` fails the second-order Euler–Lagrange equation of
`gaugeSystemLagrangian` at `t = 0`. -/
theorem not_eulerLagrange_gaugeSystemLagrangian_const_eps2 :
    let q' : ℝ → Fin 4 → ℝ := 0 + gaugeSystemDeltaQ (fun _ ↦ 0) (fun _ ↦ 1)
    ¬ HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ gaugeSystemLagrangian (q' s, u)) (deriv q' s))
        (fderiv ℝ (fun y ↦ gaugeSystemLagrangian (y, deriv q' 0)) (q' 0)) 0 := by
  intro q' hEL'
  have hcast := castellani_of_eulerLagrange_gaugeSystemLagrangian
    (q := 0) (ε₁ := fun _ ↦ 0) (ε₂ := fun _ ↦ 1) (t := 0)
    (differentiableAt_const 0) (differentiableAt_const 0) (differentiableAt_const 1)
    (eulerLagrange_gaugeSystemLagrangian_zero 0).2 hEL'
  rw [deriv_const 0 (0 : ℝ)] at hcast
  norm_num at hcast

end GaugeModesAndCastellani

end Papers.arxiv_2311_09407
