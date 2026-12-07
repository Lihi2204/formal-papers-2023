module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Moya, Amirhossein Mollaali,
   Guang Lin, and Meng Yue, "On Approximating the Dynamic Response of Synchronous
   Generators via Operator Learning: A Step Towards Building Deep Operator-based Power Grid
   Simulators", arXiv:2301.12538 (v2), https://arxiv.org/abs/2301.12538. Original paper
   copyright (c) 2023-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_12538.NonautonomousODE
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Two-Axis Synchronous Generator Dynamics, Infinite-Bus Network, and Multi-Fidelity Evaluation

Formalization under standard Lean axioms of the synchronous generator dynamical model,
infinite-bus network coupling, multi-fidelity approximate model, experimental benchmark ensembles,
and two-area shadowing formulation from Moya, Mollaali, Lin, and Yue (*On Approximating the
Dynamic Response of Synchronous Generators via Operator Learning: A Step Towards Building Deep
Operator-based Power Grid Simulators*, `arXiv:2301.12538v2`):

1. **Two-axis transient synchronous generator ODE**: `TwoAxisGenerator`, `electricalTorque`,
   `twoAxisVectorField`, coordinatewise evaluation, `C^∞` smoothness, global state Lipschitz
   continuity uniformly over bounded inputs, and local input Lipschitz continuity on bounded
   current balls.
2. **Infinite-bus algebraic network and closed-loop dynamics**: `InfiniteBusNetwork`,
   `infiniteBusResidual`, `networkDet`, `infiniteBusCurrents`, unique Cramer solvability
   `infiniteBusResidual_eq_zero_iff`, `C^∞` smoothness and global Lipschitz sensitivity of
   `infiniteBusCurrents`, and `C^∞`, bounded-ball Lipschitz, and locally Lipschitz regularity of
   `closedLoopTwoAxisVectorField`.
3. **Multi-fidelity `β`-damped approximate model**: `dampedApproxGenerator`,
   `twoAxisVectorField_sub_dampedApprox`, `twoAxisLocalOp`, `approxTwoAxisLocalOp`, and
   `residualTwoAxisLocalOp`.
4. **Training boxes, equilibrium witness, velocity perturbations, and fault switching**:
   `generatorStateBox`, `generatorInputBox`, `IsGeneratorEquilibrium`, `witnessGenerator`,
   `witnessInfiniteBus`, `witnessEquilibriumState`, `equilibriumVelocityFamily`,
   `faultInfiniteBusNetwork`, and `switchedInfiniteBusNetwork`.
5. **Trajectory relative `L_2` error and ensemble statistics**: `trajectoryCoordRelativeL2Error`,
   `ensembleCoordRelativeL2Mean`, and `ensembleCoordRelativeL2StdDev`.
6. **Two-area four-generator shadowing model**: `TwoAreaGrid`, `pstTwoSensorDiscretization`,
   `shadowing_interface_invariant`, `shadowing_one_step_error`,
   `shadowing_one_step_error_incremental`, `witnessTwoAreaGrid`, and
   `isMultiMachineDAESolution_witnessTwoAreaGrid`.

## Source correspondence

- Section 6.1 (*The Power Grid Model*): `TwoAxisGenerator`, `electricalTorque`,
  `twoAxisVectorField`, `InfiniteBusNetwork`, `infiniteBusResidual`, `networkDet`,
  `infiniteBusCurrents`, `infiniteBusResidual_eq_zero_iff`, `lipschitzWith_infiniteBusCurrents`,
  `closedLoopTwoAxisVectorField`.
- Section 6.2 (*Data Generation*): `generatorStateBox`, `generatorInputBox`,
  `isCompact_generatorStateBox`, `isCompact_generatorInputBox`, `dampedApproxGenerator`,
  `twoAxisVectorField_sub_dampedApprox`, `approxTwoAxisLocalOp`, `residualTwoAxisLocalOp`,
  `IsGeneratorEquilibrium`, `equilibriumVelocityFamily`, `faultInfiniteBusNetwork`,
  `switchedInfiniteBusNetwork`.
- Sections 6.4–6.6 (*Numerical Experiments 1–3*): `trajectoryCoordRelativeL2Error`,
  `ensembleCoordRelativeL2Mean`, `ensembleCoordRelativeL2StdDev`.
- Appendix (*Shadowing a Transient Synchronous Generator*): `TwoAreaGrid`,
  `pstTwoSensorDiscretization`, `shadowing_interface_invariant`, `shadowing_one_step_error`,
  `shadowing_one_step_error_incremental`, `witnessTwoAreaGrid`,
  `isMultiMachineDAESolution_witnessTwoAreaGrid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12538

private lemma abs_euclideanSpace_apply_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  simpa [Real.norm_eq_abs] using
    Finset.single_le_sum (f := fun j : Fin n ↦ ‖v j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma abs_sub_euclideanSpace_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |u i - v i| ≤ ‖u - v‖ :=
  abs_euclideanSpace_apply_le (u - v) i

private lemma abs_mul_add_mul_le (a b c d : ℝ) :
    |a * b + c * d| ≤ |a| * |b| + |c| * |d| := by
  simpa only [abs_mul] using abs_add_le (a * b) (c * d)

private lemma abs_three_add_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_sub_mul_le (a b c : ℝ) : |a - b * c| ≤ |a| + |b| * |c| := by
  simpa only [abs_mul] using abs_sub a (b * c)

private lemma norm_euclideanSpace_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      |v i| ^ 2 ≤ |v i| * ∑ j : Fin n, |v j| := fun i _ ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg (v i))
  calc ∑ i : Fin n, |v i| ^ 2
      ≤ ∑ i : Fin n, |v i| * ∑ j : Fin n, |v j| := Finset.sum_le_sum hle
    _ = (∑ i : Fin n, |v i|) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma norm_fin4_le_sum (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ≤ |v 0| + |v 1| + |v 2| + |v 3| := by
  simpa [Fin.sum_univ_four, add_assoc] using norm_euclideanSpace_le_sum_abs v

private lemma contDiff_euclideanCoord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp (PiLp.contDiff_ofLp (p := 2))

/-! ### 1. Two-Axis Transient Synchronous Generator Model -/

section TwoAxisGenerator

/-- Parameters of the two-axis transient synchronous generator ODE model. -/
@[ext]
structure TwoAxisGenerator where
  /-- Direct-axis transient open-circuit time constant `T'_{d_o} > 0`. -/
  Tdo' : ℝ
  /-- Direct-axis synchronous reactance `X_d`. -/
  Xd : ℝ
  /-- Direct-axis transient reactance `X'_d`. -/
  Xd' : ℝ
  /-- Exciter field voltage `E_{fld}`. -/
  Efld : ℝ
  /-- Quadrature-axis transient open-circuit time constant `T'_{q_o} > 0`. -/
  Tqo' : ℝ
  /-- Quadrature-axis synchronous reactance `X_q`. -/
  Xq : ℝ
  /-- Quadrature-axis transient reactance `X'_q`. -/
  Xq' : ℝ
  /-- Synchronous angular velocity `ω_s > 0`. -/
  ωs : ℝ
  /-- Generator inertia constant `H > 0`. -/
  H : ℝ
  /-- Mechanical shaft torque `T_M`. -/
  TM : ℝ
  /-- Mechanical damping coefficient `D`. -/
  D : ℝ
  /-- Strict positivity of `T'_{d_o}`. -/
  Tdo'_pos : 0 < Tdo'
  /-- Strict positivity of `T'_{q_o}`. -/
  Tqo'_pos : 0 < Tqo'
  /-- Strict positivity of `H`. -/
  H_pos : 0 < H
  /-- Strict positivity of `ω_s`. -/
  ωs_pos : 0 < ωs

/-- Electrical air-gap torque `T_E = E'_d I_d + E'_q I_q + (X'_q - X'_d) I_d I_q`. -/
@[expose] def electricalTorque (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1 * y 0 + x 0 * y 1 + (g.Xq' - g.Xd') * y 0 * y 1

/-- Definitional expansion of `electricalTorque`. -/
lemma electricalTorque_def (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    electricalTorque g x y = x 1 * y 0 + x 0 * y 1 + (g.Xq' - g.Xd') * y 0 * y 1 := rfl

/-- Right-hand side vector field of the two-axis transient synchronous generator ODE on
`x = (E'_q, E'_d, δ, ω)^⊤` with interacting stator current input `y = (I_d, I_q)^⊤`. -/
@[expose] noncomputable def twoAxisVectorField (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![(-x 0 - (g.Xd - g.Xd') * y 0 + g.Efld) / g.Tdo',
      (-x 1 + (g.Xq - g.Xq') * y 1) / g.Tqo',
      x 3 - g.ωs,
      (g.ωs / (2 * g.H)) * (g.TM - electricalTorque g x y - g.D * (x 3 - g.ωs))]

/-- Definitional expansion of `twoAxisVectorField`. -/
lemma twoAxisVectorField_def (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    twoAxisVectorField g x y =
      WithLp.toLp 2
        ![(-x 0 - (g.Xd - g.Xd') * y 0 + g.Efld) / g.Tdo',
          (-x 1 + (g.Xq - g.Xq') * y 1) / g.Tqo',
          x 3 - g.ωs,
          (g.ωs / (2 * g.H)) * (g.TM - electricalTorque g x y - g.D * (x 3 - g.ωs))] := rfl

/-- Coordinate `0` (`dE'_q / dt`) of `twoAxisVectorField`. -/
@[simp, grind =]
theorem twoAxisVectorField_apply_zero (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    twoAxisVectorField g x y 0 = (-x 0 - (g.Xd - g.Xd') * y 0 + g.Efld) / g.Tdo' := rfl

/-- Coordinate `1` (`dE'_d / dt`) of `twoAxisVectorField`. -/
@[simp, grind =]
theorem twoAxisVectorField_apply_one (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    twoAxisVectorField g x y 1 = (-x 1 + (g.Xq - g.Xq') * y 1) / g.Tqo' := rfl

/-- Coordinate `2` (`dδ / dt`) of `twoAxisVectorField`. -/
@[simp, grind =]
theorem twoAxisVectorField_apply_two (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    twoAxisVectorField g x y 2 = x 3 - g.ωs := rfl

/-- Coordinate `3` (`dω / dt`) of `twoAxisVectorField`. -/
@[simp, grind =]
theorem twoAxisVectorField_apply_three (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    twoAxisVectorField g x y 3 =
      (g.ωs / (2 * g.H)) * (g.TM - electricalTorque g x y - g.D * (x 3 - g.ωs)) := rfl

/-- Joint `C^∞` smoothness of `(x, y) ↦ twoAxisVectorField g x y`. -/
theorem contDiff_twoAxisVectorField (g : TwoAxisGenerator) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
        twoAxisVectorField g p.1 p.2) := by
  have hx : ∀ i : Fin 4, ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.1 i) := fun i ↦
    (contDiff_euclideanCoord i).comp (contDiff_fst (E := EuclideanSpace ℝ (Fin 4))
      (F := EuclideanSpace ℝ (Fin 2)))
  have hy : ∀ i : Fin 2, ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i) := fun i ↦
    (contDiff_euclideanCoord i).comp (contDiff_snd (E := EuclideanSpace ℝ (Fin 4))
      (F := EuclideanSpace ℝ (Fin 2)))
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((((hx 0).neg.sub (contDiff_const.mul (hy 0))).add contDiff_const).div_const g.Tdo')
  · exact (((hx 1).neg.add (contDiff_const.mul (hy 1))).div_const g.Tqo')
  · exact (hx 3).sub contDiff_const
  · have hte : ContDiff ℝ ⊤
        (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
          electricalTorque g p.1 p.2) :=
      (((hx 1).mul (hy 0)).add ((hx 0).mul (hy 1))).add
        ((contDiff_const (c := g.Xq' - g.Xd').mul (hy 0)).mul (hy 1))
    exact contDiff_const.mul
      ((contDiff_const.sub hte).sub (contDiff_const.mul ((hx 3).sub contDiff_const)))

/-- Explicit state-space Lipschitz constant of `twoAxisVectorField g · y` over `‖y‖ ≤ My`. -/
@[expose] noncomputable def twoAxisStateLipConst (g : TwoAxisGenerator) (My : ℝ) : ℝ :=
  1 / g.Tdo' + 1 / g.Tqo' + 1 + g.ωs * (2 * max My 0 + |g.D|) / (2 * g.H)

/-- Definitional expansion of `twoAxisStateLipConst`. -/
lemma twoAxisStateLipConst_def (g : TwoAxisGenerator) (My : ℝ) :
    twoAxisStateLipConst g My =
      1 / g.Tdo' + 1 / g.Tqo' + 1 + g.ωs * (2 * max My 0 + |g.D|) / (2 * g.H) := rfl

/-- Nonnegativity of `twoAxisStateLipConst g My`. -/
theorem twoAxisStateLipConst_nonneg (g : TwoAxisGenerator) (My : ℝ) :
    0 ≤ twoAxisStateLipConst g My := by
  have hTdo := g.Tdo'_pos; have hTqo := g.Tqo'_pos
  have hH := g.H_pos; have hωs := g.ωs_pos; have hMy := le_max_right My 0
  rw [twoAxisStateLipConst_def]; positivity

/-- Uniform state-space norm Lipschitz inequality for `twoAxisVectorField g · y` over `‖y‖ ≤ My`. -/
theorem norm_twoAxisVectorField_sub_state_le (g : TwoAxisGenerator) {My : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ My) (x₁ x₂ : EuclideanSpace ℝ (Fin 4)) :
    ‖twoAxisVectorField g x₁ y - twoAxisVectorField g x₂ y‖ ≤
      twoAxisStateLipConst g My * ‖x₁ - x₂‖ := by
  have hMy : 0 ≤ My := (norm_nonneg y).trans hy
  have h0 := abs_sub_euclideanSpace_le x₁ x₂ 0
  have h1 := abs_sub_euclideanSpace_le x₁ x₂ 1
  have h3 := abs_sub_euclideanSpace_le x₁ x₂ 3
  have hy0 := (abs_euclideanSpace_apply_le y 0).trans hy
  have hy1 := (abs_euclideanSpace_apply_le y 1).trans hy
  have hc0 : |(twoAxisVectorField g x₁ y - twoAxisVectorField g x₂ y) 0| ≤
      (1 / g.Tdo') * ‖x₁ - x₂‖ := by
    have heq : (twoAxisVectorField g x₁ y - twoAxisVectorField g x₂ y) 0 =
        -(x₁ 0 - x₂ 0) / g.Tdo' := by
      simp only [PiLp.sub_apply, twoAxisVectorField_apply_zero]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos g.Tdo'_pos, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left h0 (div_nonneg zero_le_one g.Tdo'_pos.le)
  have hc1 : |(twoAxisVectorField g x₁ y - twoAxisVectorField g x₂ y) 1| ≤
      (1 / g.Tqo') * ‖x₁ - x₂‖ := by
    have heq : (twoAxisVectorField g x₁ y - twoAxisVectorField g x₂ y) 1 =
        -(x₁ 1 - x₂ 1) / g.Tqo' := by simp only [PiLp.sub_apply, twoAxisVectorField_apply_one]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos g.Tqo'_pos, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one g.Tqo'_pos.le)
  have hc2 : |(twoAxisVectorField g x₁ y - twoAxisVectorField g x₂ y) 2| ≤ 1 * ‖x₁ - x₂‖ := by
    simpa [PiLp.sub_apply, twoAxisVectorField_apply_two, sub_sub_sub_cancel_right] using h3
  have hc3 : |(twoAxisVectorField g x₁ y - twoAxisVectorField g x₂ y) 3| ≤
      (g.ωs * (2 * My + |g.D|) / (2 * g.H)) * ‖x₁ - x₂‖ := by
    have heq : (twoAxisVectorField g x₁ y - twoAxisVectorField g x₂ y) 3 =
        -(g.ωs / (2 * g.H)) *
          (y 0 * (x₁ 1 - x₂ 1) + y 1 * (x₁ 0 - x₂ 0) + g.D * (x₁ 3 - x₂ 3)) := by
      simp only [PiLp.sub_apply, twoAxisVectorField_apply_three, electricalTorque_def]; ring
    have hcoeff : 0 ≤ g.ωs / (2 * g.H) := div_nonneg g.ωs_pos.le (by linarith [g.H_pos])
    have hinner : |y 0 * (x₁ 1 - x₂ 1) + y 1 * (x₁ 0 - x₂ 0) + g.D * (x₁ 3 - x₂ 3)| ≤
        (2 * My + |g.D|) * ‖x₁ - x₂‖ := by
      calc |y 0 * (x₁ 1 - x₂ 1) + y 1 * (x₁ 0 - x₂ 0) + g.D * (x₁ 3 - x₂ 3)|
          ≤ |y 0| * |x₁ 1 - x₂ 1| + |y 1| * |x₁ 0 - x₂ 0| + |g.D| * |x₁ 3 - x₂ 3| := by
            simpa only [abs_mul] using abs_three_add_le
              (y 0 * (x₁ 1 - x₂ 1)) (y 1 * (x₁ 0 - x₂ 0)) (g.D * (x₁ 3 - x₂ 3))
        _ ≤ My * ‖x₁ - x₂‖ + My * ‖x₁ - x₂‖ + |g.D| * ‖x₁ - x₂‖ := by gcongr
        _ = (2 * My + |g.D|) * ‖x₁ - x₂‖ := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hcoeff]
    exact (mul_le_mul_of_nonneg_left hinner hcoeff).trans_eq (by ring)
  refine (norm_fin4_le_sum _).trans ?_
  exact ((add_le_add (add_le_add (add_le_add hc0 hc1) hc2) hc3).trans_eq
    (by rw [twoAxisStateLipConst_def, max_eq_left hMy]; ring))

/-- State-space `LipschitzWith` regularity of `x ↦ twoAxisVectorField g x y` for `‖y‖ ≤ My`. -/
theorem lipschitzWith_twoAxisVectorField_state (g : TwoAxisGenerator) {My : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ My) :
    LipschitzWith ⟨twoAxisStateLipConst g My, twoAxisStateLipConst_nonneg g My⟩
      (fun x ↦ twoAxisVectorField g x y) :=
  lipschitzWith_iff_norm_sub_le.mpr (norm_twoAxisVectorField_sub_state_le g hy)

/-- Explicit input-space Lipschitz constant of `twoAxisVectorField g x` on `{y | ‖y‖ ≤ My}`. -/
@[expose]
noncomputable def twoAxisInputLipConst (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (My : ℝ) : ℝ :=
  |g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
    (g.ωs / (2 * g.H)) * (|x 1| + |x 0| + 2 * |g.Xq' - g.Xd'| * max My 0)

/-- Definitional expansion of `twoAxisInputLipConst`. -/
lemma twoAxisInputLipConst_def (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4)) (My : ℝ) :
    twoAxisInputLipConst g x My =
      |g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
        (g.ωs / (2 * g.H)) * (|x 1| + |x 0| + 2 * |g.Xq' - g.Xd'| * max My 0) := rfl

/-- Nonnegativity of `twoAxisInputLipConst g x My`. -/
theorem twoAxisInputLipConst_nonneg (g : TwoAxisGenerator) (x : EuclideanSpace ℝ (Fin 4))
    (My : ℝ) : 0 ≤ twoAxisInputLipConst g x My := by
  have hTdo := g.Tdo'_pos; have hTqo := g.Tqo'_pos
  have hH := g.H_pos; have hωs := g.ωs_pos; have hMy := le_max_right My 0
  rw [twoAxisInputLipConst_def]; positivity

/-- Input-space norm Lipschitz inequality on bounded current inputs `‖y₁‖ ≤ My`, `‖y₂‖ ≤ My`. -/
theorem norm_twoAxisVectorField_sub_input_le (g : TwoAxisGenerator)
    (x : EuclideanSpace ℝ (Fin 4)) {My : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin 2)}
    (hy₁ : ‖y₁‖ ≤ My) (hy₂ : ‖y₂‖ ≤ My) :
    ‖twoAxisVectorField g x y₁ - twoAxisVectorField g x y₂‖ ≤
      twoAxisInputLipConst g x My * ‖y₁ - y₂‖ := by
  have hMy : 0 ≤ My := (norm_nonneg y₁).trans hy₁
  have hd0 := abs_sub_euclideanSpace_le y₁ y₂ 0
  have hd1 := abs_sub_euclideanSpace_le y₁ y₂ 1
  have hy11 := (abs_euclideanSpace_apply_le y₁ 1).trans hy₁
  have hy20 := (abs_euclideanSpace_apply_le y₂ 0).trans hy₂
  have hc0 : |(twoAxisVectorField g x y₁ - twoAxisVectorField g x y₂) 0| ≤
      (|g.Xd - g.Xd'| / g.Tdo') * ‖y₁ - y₂‖ := by
    have heq : (twoAxisVectorField g x y₁ - twoAxisVectorField g x y₂) 0 =
        -((g.Xd - g.Xd') * (y₁ 0 - y₂ 0)) / g.Tdo' := by
      simp only [PiLp.sub_apply, twoAxisVectorField_apply_zero]; ring
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_pos g.Tdo'_pos, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hd0 (div_nonneg (abs_nonneg _) g.Tdo'_pos.le)
  have hc1 : |(twoAxisVectorField g x y₁ - twoAxisVectorField g x y₂) 1| ≤
      (|g.Xq - g.Xq'| / g.Tqo') * ‖y₁ - y₂‖ := by
    have heq : (twoAxisVectorField g x y₁ - twoAxisVectorField g x y₂) 1 =
        ((g.Xq - g.Xq') * (y₁ 1 - y₂ 1)) / g.Tqo' := by
      simp only [PiLp.sub_apply, twoAxisVectorField_apply_one]; ring
    rw [heq, abs_div, abs_mul, abs_of_pos g.Tqo'_pos, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hd1 (div_nonneg (abs_nonneg _) g.Tqo'_pos.le)
  have hc2 : |(twoAxisVectorField g x y₁ - twoAxisVectorField g x y₂) 2| ≤ 0 := by
    simp only [PiLp.sub_apply, twoAxisVectorField_apply_two, sub_self, abs_zero, le_refl]
  have hc3 : |(twoAxisVectorField g x y₁ - twoAxisVectorField g x y₂) 3| ≤
      ((g.ωs / (2 * g.H)) * (|x 1| + |x 0| + 2 * |g.Xq' - g.Xd'| * My)) * ‖y₁ - y₂‖ := by
    have heq : (twoAxisVectorField g x y₁ - twoAxisVectorField g x y₂) 3 =
        -(g.ωs / (2 * g.H)) *
          (x 1 * (y₁ 0 - y₂ 0) + x 0 * (y₁ 1 - y₂ 1) +
            (g.Xq' - g.Xd') * (y₁ 1 * (y₁ 0 - y₂ 0) + y₂ 0 * (y₁ 1 - y₂ 1))) := by
      simp only [PiLp.sub_apply, twoAxisVectorField_apply_three, electricalTorque_def]; ring
    have hcoeff : 0 ≤ g.ωs / (2 * g.H) := div_nonneg g.ωs_pos.le (by linarith [g.H_pos])
    have hbilin : |y₁ 1 * (y₁ 0 - y₂ 0) + y₂ 0 * (y₁ 1 - y₂ 1)| ≤ 2 * My * ‖y₁ - y₂‖ :=
      (abs_mul_add_mul_le _ _ _ _).trans
        ((add_le_add (mul_le_mul hy11 hd0 (abs_nonneg _) hMy)
          (mul_le_mul hy20 hd1 (abs_nonneg _) hMy)).trans_eq (by ring))
    have hinner :
        |x 1 * (y₁ 0 - y₂ 0) + x 0 * (y₁ 1 - y₂ 1) +
          (g.Xq' - g.Xd') * (y₁ 1 * (y₁ 0 - y₂ 0) + y₂ 0 * (y₁ 1 - y₂ 1))| ≤
          (|x 1| + |x 0| + 2 * |g.Xq' - g.Xd'| * My) * ‖y₁ - y₂‖ := by
      calc |x 1 * (y₁ 0 - y₂ 0) + x 0 * (y₁ 1 - y₂ 1) +
            (g.Xq' - g.Xd') * (y₁ 1 * (y₁ 0 - y₂ 0) + y₂ 0 * (y₁ 1 - y₂ 1))|
          ≤ |x 1| * |y₁ 0 - y₂ 0| + |x 0| * |y₁ 1 - y₂ 1| +
            |g.Xq' - g.Xd'| * |y₁ 1 * (y₁ 0 - y₂ 0) + y₂ 0 * (y₁ 1 - y₂ 1)| := by
            simpa only [abs_mul] using abs_three_add_le
              (x 1 * (y₁ 0 - y₂ 0)) (x 0 * (y₁ 1 - y₂ 1))
              ((g.Xq' - g.Xd') * (y₁ 1 * (y₁ 0 - y₂ 0) + y₂ 0 * (y₁ 1 - y₂ 1)))
        _ ≤ |x 1| * ‖y₁ - y₂‖ + |x 0| * ‖y₁ - y₂‖ +
            |g.Xq' - g.Xd'| * (2 * My * ‖y₁ - y₂‖) := by gcongr
        _ = (|x 1| + |x 0| + 2 * |g.Xq' - g.Xd'| * My) * ‖y₁ - y₂‖ := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hcoeff]
    exact (mul_le_mul_of_nonneg_left hinner hcoeff).trans_eq (by ring)
  refine (norm_fin4_le_sum _).trans ?_
  exact ((add_le_add (add_le_add (add_le_add hc0 hc1) hc2) hc3).trans_eq
    (by rw [twoAxisInputLipConst_def, max_eq_left hMy]; ring))

/-- Input-space `LipschitzOnWith` regularity of `twoAxisVectorField g x` on `{y | ‖y‖ ≤ My}`. -/
theorem lipschitzOn_twoAxisVectorField_input (g : TwoAxisGenerator)
    (x : EuclideanSpace ℝ (Fin 4)) (My : ℝ) :
    LipschitzOnWith ⟨twoAxisInputLipConst g x My, twoAxisInputLipConst_nonneg g x My⟩
      (twoAxisVectorField g x) {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ My} :=
  lipschitzOnWith_iff_norm_sub_le.mpr fun _ hy₁ _ hy₂ ↦
    norm_twoAxisVectorField_sub_input_le g x hy₁ hy₂

end TwoAxisGenerator

/-! ### 2. Infinite-Bus Algebraic Network Equations and Closed-Loop Dynamics -/

section InfiniteBusNetwork

/-- Parameters of the infinite-bus external power network connected to the generator stator. -/
@[ext]
structure InfiniteBusNetwork where
  /-- Stator armature resistance `R_s`. -/
  Rs : ℝ
  /-- External transmission resistance `R_e`. -/
  Re : ℝ
  /-- Direct-axis transient reactance `X'_d`. -/
  Xd' : ℝ
  /-- Quadrature-axis transient reactance `X'_q`. -/
  Xq' : ℝ
  /-- External transmission reactance `X_{ep}`. -/
  Xep : ℝ
  /-- Infinite-bus voltage magnitude `V_∞`. -/
  Vinf : ℝ
  /-- Infinite-bus voltage phase angle `θ_∞`. -/
  θinf : ℝ

/-- Algebraic residual of the infinite-bus stator-network equations. -/
@[expose]
noncomputable def infiniteBusResidual (p : InfiniteBusNetwork) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(p.Rs + p.Re) * y 0 - (p.Xq' + p.Xep) * y 1 - x 1 + p.Vinf * Real.sin (x 2 - p.θinf),
      (p.Rs + p.Re) * y 1 + (p.Xd' + p.Xep) * y 0 - x 0 + p.Vinf * Real.sin (x 2 - p.θinf)]

/-- Definitional expansion of `infiniteBusResidual`. -/
lemma infiniteBusResidual_def (p : InfiniteBusNetwork) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    infiniteBusResidual p x y =
      WithLp.toLp 2
        ![(p.Rs + p.Re) * y 0 - (p.Xq' + p.Xep) * y 1 - x 1 + p.Vinf * Real.sin (x 2 - p.θinf),
          (p.Rs + p.Re) * y 1 + (p.Xd' + p.Xep) * y 0 - x 0 + p.Vinf * Real.sin (x 2 - p.θinf)] :=
  rfl

/-- Coordinate `0` of `infiniteBusResidual`. -/
@[simp, grind =]
theorem infiniteBusResidual_apply_zero (p : InfiniteBusNetwork) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    infiniteBusResidual p x y 0 =
      (p.Rs + p.Re) * y 0 - (p.Xq' + p.Xep) * y 1 - x 1 + p.Vinf * Real.sin (x 2 - p.θinf) :=
  rfl

/-- Coordinate `1` of `infiniteBusResidual`. -/
@[simp, grind =]
theorem infiniteBusResidual_apply_one (p : InfiniteBusNetwork) (x : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 2)) :
    infiniteBusResidual p x y 1 =
      (p.Rs + p.Re) * y 1 + (p.Xd' + p.Xep) * y 0 - x 0 + p.Vinf * Real.sin (x 2 - p.θinf) :=
  rfl

/-- Determinant `(R_s + R_e)^2 + (X'_d + X_{ep}) (X'_q + X_{ep})` of the linear infinite-bus
current system. -/
@[expose] def networkDet (p : InfiniteBusNetwork) : ℝ :=
  (p.Rs + p.Re) ^ 2 + (p.Xd' + p.Xep) * (p.Xq' + p.Xep)

/-- Definitional expansion of `networkDet`. -/
lemma networkDet_def (p : InfiniteBusNetwork) :
    networkDet p = (p.Rs + p.Re) ^ 2 + (p.Xd' + p.Xep) * (p.Xq' + p.Xep) := rfl

/-- Explicit Cramer solution `y(x) = (I_d(x), I_q(x))^⊤` of the infinite-bus algebraic network
equations as a function of generator state `x = (E'_q, E'_d, δ, ω)^⊤`. -/
@[expose]
noncomputable def infiniteBusCurrents (p : InfiniteBusNetwork) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) :=
  let b₀ := x 1 - p.Vinf * Real.sin (x 2 - p.θinf)
  let b₁ := x 0 - p.Vinf * Real.sin (x 2 - p.θinf)
  WithLp.toLp 2
    ![((p.Rs + p.Re) * b₀ + (p.Xq' + p.Xep) * b₁) / networkDet p,
      (-(p.Xd' + p.Xep) * b₀ + (p.Rs + p.Re) * b₁) / networkDet p]

/-- Definitional expansion of `infiniteBusCurrents`. -/
lemma infiniteBusCurrents_def (p : InfiniteBusNetwork) (x : EuclideanSpace ℝ (Fin 4)) :
    infiniteBusCurrents p x =
      WithLp.toLp 2
        ![((p.Rs + p.Re) * (x 1 - p.Vinf * Real.sin (x 2 - p.θinf)) +
            (p.Xq' + p.Xep) * (x 0 - p.Vinf * Real.sin (x 2 - p.θinf))) / networkDet p,
          (-(p.Xd' + p.Xep) * (x 1 - p.Vinf * Real.sin (x 2 - p.θinf)) +
            (p.Rs + p.Re) * (x 0 - p.Vinf * Real.sin (x 2 - p.θinf))) / networkDet p] :=
  rfl

/-- Coordinate `0` (`I_d`) of `infiniteBusCurrents`. -/
@[simp, grind =]
theorem infiniteBusCurrents_apply_zero (p : InfiniteBusNetwork) (x : EuclideanSpace ℝ (Fin 4)) :
    infiniteBusCurrents p x 0 =
      ((p.Rs + p.Re) * (x 1 - p.Vinf * Real.sin (x 2 - p.θinf)) +
        (p.Xq' + p.Xep) * (x 0 - p.Vinf * Real.sin (x 2 - p.θinf))) / networkDet p := rfl

/-- Coordinate `1` (`I_q`) of `infiniteBusCurrents`. -/
@[simp, grind =]
theorem infiniteBusCurrents_apply_one (p : InfiniteBusNetwork) (x : EuclideanSpace ℝ (Fin 4)) :
    infiniteBusCurrents p x 1 =
      (-(p.Xd' + p.Xep) * (x 1 - p.Vinf * Real.sin (x 2 - p.θinf)) +
        (p.Rs + p.Re) * (x 0 - p.Vinf * Real.sin (x 2 - p.θinf))) / networkDet p := rfl

/-- Unique Cramer solvability: when `networkDet p ≠ 0`, `y` solves `infiniteBusResidual p x y = 0`
if and only if `y = infiniteBusCurrents p x`. -/
theorem infiniteBusResidual_eq_zero_iff (p : InfiniteBusNetwork) (hdet : networkDet p ≠ 0)
    (x : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 2)) :
    infiniteBusResidual p x y = 0 ↔ y = infiniteBusCurrents p x := by
  constructor
  · intro hres
    have hr0 : infiniteBusResidual p x y 0 = 0 := by rw [hres]; rfl
    have hr1 : infiniteBusResidual p x y 1 = 0 := by rw [hres]; rfl
    rw [infiniteBusResidual_apply_zero] at hr0
    rw [infiniteBusResidual_apply_one] at hr1
    have hlin0 : (p.Rs + p.Re) * y 0 - (p.Xq' + p.Xep) * y 1 =
        x 1 - p.Vinf * Real.sin (x 2 - p.θinf) := by linarith
    have hlin1 : (p.Rs + p.Re) * y 1 + (p.Xd' + p.Xep) * y 0 =
        x 0 - p.Vinf * Real.sin (x 2 - p.θinf) := by linarith
    ext i
    fin_cases i <;> dsimp
    · rw [eq_div_iff hdet, networkDet_def]
      calc y 0 * ((p.Rs + p.Re) ^ 2 + (p.Xd' + p.Xep) * (p.Xq' + p.Xep))
          = (p.Rs + p.Re) * ((p.Rs + p.Re) * y 0 - (p.Xq' + p.Xep) * y 1) +
              (p.Xq' + p.Xep) * ((p.Rs + p.Re) * y 1 + (p.Xd' + p.Xep) * y 0) := by ring
        _ = _ := by rw [hlin0, hlin1]
    · rw [eq_div_iff hdet, networkDet_def]
      calc y 1 * ((p.Rs + p.Re) ^ 2 + (p.Xd' + p.Xep) * (p.Xq' + p.Xep))
          = -(p.Xd' + p.Xep) * ((p.Rs + p.Re) * y 0 - (p.Xq' + p.Xep) * y 1) +
              (p.Rs + p.Re) * ((p.Rs + p.Re) * y 1 + (p.Xd' + p.Xep) * y 0) := by ring
        _ = _ := by rw [hlin0, hlin1]
  · intro hy
    subst hy
    ext i
    fin_cases i <;> dsimp
    · field_simp [hdet]; rw [networkDet_def]; ring
    · field_simp [hdet]; rw [networkDet_def]; ring

/-- Evaluating `infiniteBusResidual` at `infiniteBusCurrents p x` yields `0` when
`networkDet p ≠ 0`. -/
@[simp]
theorem infiniteBusResidual_infiniteBusCurrents (p : InfiniteBusNetwork) (hdet : networkDet p ≠ 0)
    (x : EuclideanSpace ℝ (Fin 4)) :
    infiniteBusResidual p x (infiniteBusCurrents p x) = 0 :=
  (infiniteBusResidual_eq_zero_iff p hdet x (infiniteBusCurrents p x)).mpr rfl

/-- `C^∞` smoothness of `x ↦ infiniteBusCurrents p x`. -/
theorem contDiff_infiniteBusCurrents (p : InfiniteBusNetwork) :
    ContDiff ℝ ⊤ (infiniteBusCurrents p) := by
  have hx0 := contDiff_euclideanCoord (n := 4) 0
  have hx1 := contDiff_euclideanCoord (n := 4) 1
  have hx2 := contDiff_euclideanCoord (n := 4) 2
  have hsin : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ p.Vinf * Real.sin (x 2 - p.θinf)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (hx2.sub contDiff_const))
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i <;>
    exact ((contDiff_const.mul (hx1.sub hsin)).add
      (contDiff_const.mul (hx0.sub hsin))).div_const (networkDet p)

/-- Explicit global Lipschitz constant of `infiniteBusCurrents p`. -/
@[expose] noncomputable def infiniteBusCurrentsLipConst (p : InfiniteBusNetwork) : ℝ :=
  (2 * |p.Rs + p.Re| + |p.Xd' + p.Xep| + |p.Xq' + p.Xep|) * (1 + |p.Vinf|) / |networkDet p|

/-- Definitional expansion of `infiniteBusCurrentsLipConst`. -/
lemma infiniteBusCurrentsLipConst_def (p : InfiniteBusNetwork) :
    infiniteBusCurrentsLipConst p =
      (2 * |p.Rs + p.Re| + |p.Xd' + p.Xep| + |p.Xq' + p.Xep|) * (1 + |p.Vinf|) / |networkDet p| :=
  rfl

/-- Nonnegativity of `infiniteBusCurrentsLipConst p`. -/
theorem infiniteBusCurrentsLipConst_nonneg (p : InfiniteBusNetwork) :
    0 ≤ infiniteBusCurrentsLipConst p := by
  have _ := p.Rs; rw [infiniteBusCurrentsLipConst_def]; positivity

/-- Global norm Lipschitz bound for `infiniteBusCurrents p`. -/
theorem norm_infiniteBusCurrents_sub_le (p : InfiniteBusNetwork)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 4)) :
    ‖infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂‖ ≤
      infiniteBusCurrentsLipConst p * ‖x₁ - x₂‖ := by
  let b₀ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 1 - p.Vinf * Real.sin (x 2 - p.θinf)
  let b₁ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 0 - p.Vinf * Real.sin (x 2 - p.θinf)
  have hsin : |Real.sin (x₁ 2 - p.θinf) - Real.sin (x₂ 2 - p.θinf)| ≤ ‖x₁ - x₂‖ :=
    (Real.abs_sin_sub_sin_le _ _).trans
      (by simpa [sub_sub_sub_cancel_right] using abs_sub_euclideanSpace_le x₁ x₂ 2)
  have hb : ∀ u v : ℝ, |u - v| ≤ ‖x₁ - x₂‖ →
      |(u - p.Vinf * Real.sin (x₁ 2 - p.θinf)) - (v - p.Vinf * Real.sin (x₂ 2 - p.θinf))| ≤
        (1 + |p.Vinf|) * ‖x₁ - x₂‖ := fun u v huv ↦ by
    have heq : (u - p.Vinf * Real.sin (x₁ 2 - p.θinf)) -
        (v - p.Vinf * Real.sin (x₂ 2 - p.θinf)) =
        (u - v) - p.Vinf * (Real.sin (x₁ 2 - p.θinf) - Real.sin (x₂ 2 - p.θinf)) := by ring
    rw [heq]
    exact (abs_sub_mul_le _ _ _).trans
      ((add_le_add huv (mul_le_mul_of_nonneg_left hsin (abs_nonneg _))).trans_eq (by ring))
  have hb0 := hb (x₁ 1) (x₂ 1) (abs_sub_euclideanSpace_le x₁ x₂ 1)
  have hb1 := hb (x₁ 0) (x₂ 0) (abs_sub_euclideanSpace_le x₁ x₂ 0)
  have hc : ∀ a b : ℝ, |a * (b₀ x₁ - b₀ x₂) + b * (b₁ x₁ - b₁ x₂)| / |networkDet p| ≤
      ((|a| + |b|) * (1 + |p.Vinf|) / |networkDet p|) * ‖x₁ - x₂‖ := fun a b ↦ by
    have hnum : |a * (b₀ x₁ - b₀ x₂) + b * (b₁ x₁ - b₁ x₂)| ≤
        (|a| + |b|) * (1 + |p.Vinf|) * ‖x₁ - x₂‖ :=
      (abs_mul_add_mul_le _ _ _ _).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hb0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))).trans_eq (by ring))
    exact (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans_eq (by ring)
  have hc0 : |(infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂) 0| ≤
      ((|p.Rs + p.Re| + |p.Xq' + p.Xep|) * (1 + |p.Vinf|) / |networkDet p|) * ‖x₁ - x₂‖ := by
    have heq : (infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂) 0 =
        ((p.Rs + p.Re) * (b₀ x₁ - b₀ x₂) + (p.Xq' + p.Xep) * (b₁ x₁ - b₁ x₂)) /
          networkDet p := by
      simp only [PiLp.sub_apply, infiniteBusCurrents_apply_zero, b₀, b₁]; ring
    rw [heq, abs_div]; exact hc (p.Rs + p.Re) (p.Xq' + p.Xep)
  have hc1 : |(infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂) 1| ≤
      ((|p.Xd' + p.Xep| + |p.Rs + p.Re|) * (1 + |p.Vinf|) / |networkDet p|) * ‖x₁ - x₂‖ := by
    have heq : (infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂) 1 =
        (-(p.Xd' + p.Xep) * (b₀ x₁ - b₀ x₂) + (p.Rs + p.Re) * (b₁ x₁ - b₁ x₂)) /
          networkDet p := by simp only [PiLp.sub_apply, infiniteBusCurrents_apply_one, b₀, b₁]; ring
    rw [heq, abs_div]; simpa only [abs_neg] using hc (-(p.Xd' + p.Xep)) (p.Rs + p.Re)
  calc ‖infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂‖
      ≤ ∑ i : Fin 2, |(infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂) i| :=
        norm_euclideanSpace_le_sum_abs _
    _ = |(infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂) 0| +
        |(infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂) 1| := Fin.sum_univ_two _
    _ ≤ ((|p.Rs + p.Re| + |p.Xq' + p.Xep|) * (1 + |p.Vinf|) / |networkDet p|) * ‖x₁ - x₂‖ +
        ((|p.Xd' + p.Xep| + |p.Rs + p.Re|) * (1 + |p.Vinf|) / |networkDet p|) * ‖x₁ - x₂‖ :=
        add_le_add hc0 hc1
    _ = infiniteBusCurrentsLipConst p * ‖x₁ - x₂‖ := by rw [infiniteBusCurrentsLipConst_def]; ring

/-- Global `LipschitzWith` regularity of `infiniteBusCurrents p`. -/
theorem lipschitzWith_infiniteBusCurrents (p : InfiniteBusNetwork) :
    LipschitzWith ⟨infiniteBusCurrentsLipConst p, infiniteBusCurrentsLipConst_nonneg p⟩
      (infiniteBusCurrents p) :=
  lipschitzWith_iff_norm_sub_le.mpr (norm_infiniteBusCurrents_sub_le p)

/-- Closed-loop two-axis generator ODE vector field coupled to `infiniteBusCurrents p`. -/
@[expose]
noncomputable def closedLoopTwoAxisVectorField (g : TwoAxisGenerator) (p : InfiniteBusNetwork)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  twoAxisVectorField g x (infiniteBusCurrents p x)

/-- Definitional expansion of `closedLoopTwoAxisVectorField`. -/
lemma closedLoopTwoAxisVectorField_def (g : TwoAxisGenerator) (p : InfiniteBusNetwork)
    (x : EuclideanSpace ℝ (Fin 4)) :
    closedLoopTwoAxisVectorField g p x = twoAxisVectorField g x (infiniteBusCurrents p x) := rfl

/-- `C^∞` smoothness of `closedLoopTwoAxisVectorField g p`. -/
theorem contDiff_closedLoopTwoAxis (g : TwoAxisGenerator) (p : InfiniteBusNetwork) :
    ContDiff ℝ ⊤ (closedLoopTwoAxisVectorField g p) :=
  (contDiff_twoAxisVectorField g).comp
    (contDiff_id.prodMk (contDiff_infiniteBusCurrents p))

/-- Uniform current-norm bound on `{x | ‖x‖ ≤ Mx}` under `infiniteBusCurrents p`. -/
noncomputable def closedLoopCurrentBound (p : InfiniteBusNetwork) (Mx : ℝ) : ℝ :=
  ‖infiniteBusCurrents p 0‖ + infiniteBusCurrentsLipConst p * max Mx 0

/-- Explicit Lipschitz constant for `closedLoopTwoAxisVectorField g p` on `{x | ‖x‖ ≤ Mx}`. -/
noncomputable def closedLoopLipConst (g : TwoAxisGenerator) (p : InfiniteBusNetwork)
    (Mx : ℝ) : ℝ :=
  let My := closedLoopCurrentBound p Mx
  twoAxisStateLipConst g My +
    (|g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
      (g.ωs / (2 * g.H)) * (2 * max Mx 0 + 2 * |g.Xq' - g.Xd'| * My)) *
      infiniteBusCurrentsLipConst p

/-- Nonnegativity of `closedLoopLipConst g p Mx`. -/
theorem closedLoopLipConst_nonneg (g : TwoAxisGenerator) (p : InfiniteBusNetwork) (Mx : ℝ) :
    0 ≤ closedLoopLipConst g p Mx := by
  have hTdo := g.Tdo'_pos; have hTqo := g.Tqo'_pos; have hH := g.H_pos; have hωs := g.ωs_pos
  have hMx := le_max_right Mx 0; have hLy := infiniteBusCurrentsLipConst_nonneg p
  have hMy : 0 ≤ closedLoopCurrentBound p Mx := by rw [closedLoopCurrentBound]; positivity
  have hstate := twoAxisStateLipConst_nonneg g (closedLoopCurrentBound p Mx)
  rw [closedLoopLipConst]; positivity

private lemma norm_infiniteBusCurrents_le_bound (p : InfiniteBusNetwork) {Mx : ℝ}
    (hMx : 0 ≤ Mx) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ Mx) :
    ‖infiniteBusCurrents p x‖ ≤ closedLoopCurrentBound p Mx := by
  have hdiff := norm_infiniteBusCurrents_sub_le p x 0
  rw [sub_zero] at hdiff
  calc ‖infiniteBusCurrents p x‖
      = ‖infiniteBusCurrents p 0 + (infiniteBusCurrents p x - infiniteBusCurrents p 0)‖ := by
        abel_nf
    _ ≤ ‖infiniteBusCurrents p 0‖ + ‖infiniteBusCurrents p x - infiniteBusCurrents p 0‖ :=
        norm_add_le _ _
    _ ≤ ‖infiniteBusCurrents p 0‖ + infiniteBusCurrentsLipConst p * Mx := by
        gcongr
        exact hdiff.trans (mul_le_mul_of_nonneg_left hx (infiniteBusCurrentsLipConst_nonneg p))
    _ = closedLoopCurrentBound p Mx := by rw [closedLoopCurrentBound, max_eq_left hMx]

/-- Bounded-ball norm Lipschitz inequality for `closedLoopTwoAxisVectorField g p`. -/
theorem norm_closedLoopTwoAxis_sub_le (g : TwoAxisGenerator) (p : InfiniteBusNetwork) {Mx : ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin 4)} (hx₁ : ‖x₁‖ ≤ Mx) (hx₂ : ‖x₂‖ ≤ Mx) :
    ‖closedLoopTwoAxisVectorField g p x₁ - closedLoopTwoAxisVectorField g p x₂‖ ≤
      closedLoopLipConst g p Mx * ‖x₁ - x₂‖ := by
  have hMx : 0 ≤ Mx := (norm_nonneg x₁).trans hx₁
  let My := closedLoopCurrentBound p Mx
  have hy₁ : ‖infiniteBusCurrents p x₁‖ ≤ My := norm_infiniteBusCurrents_le_bound p hMx hx₁
  have hy₂ : ‖infiniteBusCurrents p x₂‖ ≤ My := norm_infiniteBusCurrents_le_bound p hMx hx₂
  have hMy_nn : 0 ≤ My := (norm_nonneg _).trans hy₁
  have hinp_bound :
      twoAxisInputLipConst g x₂ My ≤
        |g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
          (g.ωs / (2 * g.H)) * (2 * Mx + 2 * |g.Xq' - g.Xd'| * My) := by
    have hx20 := (abs_euclideanSpace_apply_le x₂ 0).trans hx₂
    have hx21 := (abs_euclideanSpace_apply_le x₂ 1).trans hx₂
    have hcoeff : 0 ≤ g.ωs / (2 * g.H) := div_nonneg g.ωs_pos.le (by linarith [g.H_pos])
    rw [twoAxisInputLipConst_def, max_eq_left hMy_nn]; gcongr; linarith
  have htail :
      twoAxisInputLipConst g x₂ My * ‖infiniteBusCurrents p x₁ - infiniteBusCurrents p x₂‖ ≤
        (|g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
          (g.ωs / (2 * g.H)) * (2 * Mx + 2 * |g.Xq' - g.Xd'| * My)) *
          (infiniteBusCurrentsLipConst p * ‖x₁ - x₂‖) :=
    mul_le_mul hinp_bound (norm_infiniteBusCurrents_sub_le p x₁ x₂) (norm_nonneg _)
      (by have := g.Tdo'_pos; have := g.Tqo'_pos; have := g.H_pos; have := g.ωs_pos; positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (twoAxisVectorField g x₂ (infiniteBusCurrents p x₁)) _).trans ?_
  exact ((add_le_add (norm_twoAxisVectorField_sub_state_le g hy₁ x₁ x₂)
    (norm_twoAxisVectorField_sub_input_le g x₂ hy₁ hy₂)).trans
    (add_le_add le_rfl htail)).trans_eq (by rw [closedLoopLipConst, max_eq_left hMx]; ring)

/-- `LipschitzOnWith` regularity of `closedLoopTwoAxisVectorField g p` on `{x | ‖x‖ ≤ Mx}`. -/
theorem lipschitzOn_closedLoopTwoAxis (g : TwoAxisGenerator) (p : InfiniteBusNetwork) (Mx : ℝ) :
    LipschitzOnWith ⟨closedLoopLipConst g p Mx, closedLoopLipConst_nonneg g p Mx⟩
      (closedLoopTwoAxisVectorField g p) {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ Mx} :=
  lipschitzOnWith_iff_norm_sub_le.mpr fun _ hx₁ _ hx₂ ↦
    norm_closedLoopTwoAxis_sub_le g p hx₁ hx₂

/-- `LipschitzWith` regularity of the restriction of `closedLoopTwoAxisVectorField g p`
to `{x | ‖x‖ ≤ Mx}`. -/
theorem lipschitzWith_closedLoopTwoAxis (g : TwoAxisGenerator) (p : InfiniteBusNetwork) (Mx : ℝ) :
    LipschitzWith ⟨closedLoopLipConst g p Mx, closedLoopLipConst_nonneg g p Mx⟩
      (Set.domRestrict {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ Mx}
        (closedLoopTwoAxisVectorField g p)) :=
  fun x₁ x₂ ↦ lipschitzOn_closedLoopTwoAxis g p Mx x₁.2 x₂.2

/-- Local Lipschitz continuity of `closedLoopTwoAxisVectorField g p` on `EuclideanSpace ℝ (Fin 4)`.
-/
theorem locallyLipschitz_closedLoopTwoAxis (g : TwoAxisGenerator) (p : InfiniteBusNetwork) :
    LocallyLipschitz (closedLoopTwoAxisVectorField g p) :=
  fun x ↦ ((contDiff_closedLoopTwoAxis g p).of_le le_top).locallyLipschitz x

end InfiniteBusNetwork

/-! ### 3. Multi-Fidelity `β`-Damped Approximate Model and Residual Operator -/

section MultiFidelityModel

/-- Low-fidelity approximate generator model obtained by scaling mechanical damping `D ↦ β * D`
(with `β = 1 / 2` in the multi-fidelity experiments). -/
@[expose] def dampedApproxGenerator (g : TwoAxisGenerator) (β : ℝ) : TwoAxisGenerator where
  Tdo' := g.Tdo'; Xd := g.Xd; Xd' := g.Xd'; Efld := g.Efld
  Tqo' := g.Tqo'; Xq := g.Xq; Xq' := g.Xq'; ωs := g.ωs
  H := g.H; TM := g.TM; D := β * g.D
  Tdo'_pos := g.Tdo'_pos; Tqo'_pos := g.Tqo'_pos; H_pos := g.H_pos; ωs_pos := g.ωs_pos

/-- Definitional expansion of `dampedApproxGenerator`. -/
lemma dampedApproxGenerator_def (g : TwoAxisGenerator) (β : ℝ) :
    (dampedApproxGenerator g β).D = β * g.D := rfl

/-- At fidelity factor `β = 1`, `dampedApproxGenerator g 1` recovers `g` identically. -/
@[simp]
theorem dampedApproxGenerator_one (g : TwoAxisGenerator) :
    dampedApproxGenerator g 1 = g := by
  have _ := g.D; ext <;> simp [dampedApproxGenerator]

/-- Exact componentwise vector-field residual between `g` and `dampedApproxGenerator g β`. -/
theorem twoAxisVectorField_sub_dampedApprox (g : TwoAxisGenerator) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 2)) :
    (twoAxisVectorField g x y - twoAxisVectorField (dampedApproxGenerator g β) x y) 0 = 0 ∧
    (twoAxisVectorField g x y - twoAxisVectorField (dampedApproxGenerator g β) x y) 1 = 0 ∧
    (twoAxisVectorField g x y - twoAxisVectorField (dampedApproxGenerator g β) x y) 2 = 0 ∧
    (twoAxisVectorField g x y - twoAxisVectorField (dampedApproxGenerator g β) x y) 3 =
      -((1 - β) * g.D * g.ωs / (2 * g.H)) * (x 3 - g.ωs) := by
  refine ⟨by simp [dampedApproxGenerator], by simp [dampedApproxGenerator],
    by simp [dampedApproxGenerator], ?_⟩
  simp only [PiLp.sub_apply, twoAxisVectorField_apply_three, electricalTorque_def,
    dampedApproxGenerator]
  ring

/-- Coordinate `0` of the multi-fidelity vector-field residual vanishes. -/
theorem twoAxisVectorField_sub_dampedApprox_zero (g : TwoAxisGenerator) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 2)) :
    (twoAxisVectorField g x y - twoAxisVectorField (dampedApproxGenerator g β) x y) 0 = 0 :=
  (twoAxisVectorField_sub_dampedApprox g β x y).1

/-- Coordinate `1` of the multi-fidelity vector-field residual vanishes. -/
theorem twoAxisVectorField_sub_dampedApprox_one (g : TwoAxisGenerator) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 2)) :
    (twoAxisVectorField g x y - twoAxisVectorField (dampedApproxGenerator g β) x y) 1 = 0 :=
  (twoAxisVectorField_sub_dampedApprox g β x y).2.1

/-- Coordinate `2` of the multi-fidelity vector-field residual vanishes. -/
theorem twoAxisVectorField_sub_dampedApprox_two (g : TwoAxisGenerator) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 2)) :
    (twoAxisVectorField g x y - twoAxisVectorField (dampedApproxGenerator g β) x y) 2 = 0 :=
  (twoAxisVectorField_sub_dampedApprox g β x y).2.2.1

/-- Coordinate `3` of the multi-fidelity vector-field residual equals
`-((1 - β) * g.D * g.ωs / (2 * g.H)) * (x 3 - g.ωs)`. -/
theorem twoAxisVectorField_sub_dampedApprox_three (g : TwoAxisGenerator) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 2)) :
    (twoAxisVectorField g x y - twoAxisVectorField (dampedApproxGenerator g β) x y) 3 =
      -((1 - β) * g.D * g.ωs / (2 * g.H)) * (x 3 - g.ωs) :=
  (twoAxisVectorField_sub_dampedApprox g β x y).2.2.2

/-- Local solution operator `G` of the two-axis synchronous generator ODE on `[0, hn]`. -/
noncomputable def twoAxisLocalOp (g : TwoAxisGenerator) (hn : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) (yLocal : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  localSolutionOp (fun x y _ ↦ twoAxisVectorField g x y) hn z yLocal
    (0 : EuclideanSpace ℝ (Fin 0)) τ

/-- Approximate local solution operator `G_approx` of the `β`-damped generator ODE on `[0, hn]`. -/
noncomputable def approxTwoAxisLocalOp (g : TwoAxisGenerator) (β hn : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) (yLocal : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  twoAxisLocalOp (dampedApproxGenerator g β) hn z yLocal τ

/-- Multi-fidelity residual operator `G_ε = G - G_approx` learned by the residual DeepONet. -/
noncomputable def residualTwoAxisLocalOp (g : TwoAxisGenerator) (β hn : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) (yLocal : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  twoAxisLocalOp g hn z yLocal τ - approxTwoAxisLocalOp g β hn z yLocal τ

/-- Exact decomposition `twoAxisLocalOp = approxTwoAxisLocalOp + residualTwoAxisLocalOp`. -/
theorem twoAxisLocalOp_eq_approx_add_residual (g : TwoAxisGenerator) (β hn : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) (yLocal : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    twoAxisLocalOp g hn z yLocal τ =
      approxTwoAxisLocalOp g β hn z yLocal τ + residualTwoAxisLocalOp g β hn z yLocal τ := by
  have _ := g.D; rw [residualTwoAxisLocalOp, add_sub_cancel]

/-- At `β = 1`, the multi-fidelity residual operator `residualTwoAxisLocalOp` vanishes. -/
@[simp]
theorem residualTwoAxisLocalOp_one_eq_zero (g : TwoAxisGenerator) (hn : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) (yLocal : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    residualTwoAxisLocalOp g 1 hn z yLocal τ = 0 := by
  have _ := g.D
  rw [residualTwoAxisLocalOp, approxTwoAxisLocalOp, dampedApproxGenerator_one, sub_self]

end MultiFidelityModel

/-! ### 4. Training Domains, Equilibrium Witness, Perturbations, and Fault Switching -/

section DomainsAndEquilibrium

/-- Compact state sampling box `X = [0, 1.5] × [-1, 1] × [-π, 4π] × [0, π/2]`. -/
@[expose] def generatorStateBox : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (3 / 2) ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
       x 2 ∈ Set.Icc (-Real.pi) (4 * Real.pi) ∧ x 3 ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}

/-- Compact input sampling box `Y = [-1, 3] × [-1, 1]`. -/
@[expose] def generatorInputBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc (-1 : ℝ) 3 ∧ y 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Compactness of `generatorStateBox`. -/
theorem isCompact_generatorStateBox : IsCompact generatorStateBox := by
  let e : EuclideanSpace ℝ (Fin 4) ≃ₜ (Fin 4 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toHomeomorph
  let S : Fin 4 → Set ℝ := ![Set.Icc 0 (3 / 2), Set.Icc (-1) 1,
    Set.Icc (-Real.pi) (4 * Real.pi), Set.Icc 0 (Real.pi / 2)]
  have hS : IsCompact (Set.pi Set.univ S) :=
    isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hpre : generatorStateBox = e ⁻¹' (Set.pi Set.univ S) := by
    ext x
    simp only [generatorStateBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, e, S]
    rfl
  rw [hpre]; exact e.isCompact_preimage.mpr hS

/-- Compactness of `generatorInputBox`. -/
theorem isCompact_generatorInputBox : IsCompact generatorInputBox := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph
  let S : Fin 2 → Set ℝ := ![Set.Icc (-1) 3, Set.Icc (-1) 1]
  have hS : IsCompact (Set.pi Set.univ S) :=
    isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hpre : generatorInputBox = e ⁻¹' (Set.pi Set.univ S) := by
    ext y
    simp only [generatorInputBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      IsEmpty.forall_iff, and_true, e, S]
    rfl
  rw [hpre]; exact e.isCompact_preimage.mpr hS

/-- The origin `0` lies in `generatorStateBox`. -/
theorem zero_mem_generatorStateBox : (0 : EuclideanSpace ℝ (Fin 4)) ∈ generatorStateBox :=
  ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨neg_nonpos.mpr Real.pi_pos.le, by positivity⟩, ⟨le_rfl, by positivity⟩⟩

/-- The origin `0` lies in `generatorInputBox`. -/
theorem zero_mem_generatorInputBox : (0 : EuclideanSpace ℝ (Fin 2)) ∈ generatorInputBox :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Predicate asserting that `p` is nondegenerate (`networkDet p ≠ 0`) and `xStar` is an
equilibrium of `closedLoopTwoAxisVectorField g p`. -/
@[expose] def IsGeneratorEquilibrium (g : TwoAxisGenerator) (p : InfiniteBusNetwork)
    (xStar : EuclideanSpace ℝ (Fin 4)) : Prop :=
  networkDet p ≠ 0 ∧ closedLoopTwoAxisVectorField g p xStar = 0

/-- Definitional expansion of `IsGeneratorEquilibrium`. -/
lemma isGeneratorEquilibrium_def (g : TwoAxisGenerator) (p : InfiniteBusNetwork)
    (xStar : EuclideanSpace ℝ (Fin 4)) :
    IsGeneratorEquilibrium g p xStar ↔
      networkDet p ≠ 0 ∧ closedLoopTwoAxisVectorField g p xStar = 0 := by
  have _ := (g.D, p.Rs); exact Iff.rfl

/-- At any closed-loop generator equilibrium `xStar`, `xStar 3 = g.ωs`. -/
theorem omega_eq_of_isGeneratorEquilibrium {g : TwoAxisGenerator} {p : InfiniteBusNetwork}
    {xStar : EuclideanSpace ℝ (Fin 4)} (heq : IsGeneratorEquilibrium g p xStar) :
    xStar 3 = g.ωs := by
  have h2 : closedLoopTwoAxisVectorField g p xStar 2 = 0 := by rw [heq.2]; rfl
  rw [closedLoopTwoAxisVectorField_def, twoAxisVectorField_apply_two, sub_eq_zero] at h2
  exact h2

/-- Concrete non-degenerate synchronous generator witness (`ω_s = π / 3`). -/
noncomputable def witnessGenerator : TwoAxisGenerator where
  Tdo' := 5; Xd := 1; Xd' := 1 / 5; Efld := 31 / 20
  Tqo' := 1; Xq := 9 / 10; Xq' := 2 / 5; ωs := Real.pi / 3
  H := 3; TM := 3 / 4; D := 2
  Tdo'_pos := by norm_num
  Tqo'_pos := by norm_num
  H_pos := by norm_num
  ωs_pos := by positivity

/-- Concrete non-degenerate infinite-bus network witness paired with `witnessGenerator`. -/
noncomputable def witnessInfiniteBus : InfiniteBusNetwork where
  Rs := 1 / 10; Re := 2 / 5; Xd' := 1 / 5; Xq' := 2 / 5; Xep := 3 / 5; Vinf := 1; θinf := 0

/-- Concrete equilibrium state `x^* = (23 / 20, 1 / 4, π / 6, π / 3)^⊤`. -/
noncomputable def witnessEquilibriumState : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![23 / 20, 1 / 4, Real.pi / 6, Real.pi / 3]

/-- Exact determinant `networkDet witnessInfiniteBus = 21 / 20 ≠ 0`. -/
theorem networkDet_witnessInfiniteBus : networkDet witnessInfiniteBus = 21 / 20 := by
  rw [networkDet_def]; simp only [witnessInfiniteBus]; norm_num

/-- Exact stator currents `(I_d^*, I_q^*) = (1 / 2, 1 / 2)` at `witnessEquilibriumState`. -/
theorem infiniteBusCurrents_witness :
    infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState =
      WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  have hsin : Real.sin (witnessEquilibriumState 2 - witnessInfiniteBus.θinf) = 1 / 2 := by
    have harg : witnessEquilibriumState 2 - witnessInfiniteBus.θinf = Real.pi / 6 := by
      simp [witnessEquilibriumState, witnessInfiniteBus]
    rw [harg, Real.sin_pi_div_six]
  ext i
  fin_cases i <;> dsimp
  · rw [networkDet_witnessInfiniteBus, hsin]
    simp [witnessEquilibriumState, witnessInfiniteBus]; norm_num
  · rw [networkDet_witnessInfiniteBus, hsin]
    simp [witnessEquilibriumState, witnessInfiniteBus]; norm_num

private lemma twoAxisVectorField_damped_witness_eq_zero (β : ℝ) :
    twoAxisVectorField (dampedApproxGenerator witnessGenerator β)
      witnessEquilibriumState (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 0 := by
  ext i
  fin_cases i <;> dsimp
  · simp [dampedApproxGenerator, witnessGenerator, witnessEquilibriumState]; norm_num
  · simp [dampedApproxGenerator, witnessGenerator, witnessEquilibriumState]; norm_num
  · simp [dampedApproxGenerator, witnessGenerator, witnessEquilibriumState]
  · simp [dampedApproxGenerator, witnessGenerator, witnessEquilibriumState,
      electricalTorque_def]; norm_num

/-- Non-vacuity theorem: `witnessEquilibriumState` is a closed-loop equilibrium of
`(witnessGenerator, witnessInfiniteBus)`. -/
theorem isGeneratorEquilibrium_witness :
    IsGeneratorEquilibrium witnessGenerator witnessInfiniteBus witnessEquilibriumState := by
  refine ⟨by rw [networkDet_witnessInfiniteBus]; norm_num, ?_⟩
  rw [closedLoopTwoAxisVectorField_def, infiniteBusCurrents_witness]
  simpa using twoAxisVectorField_damped_witness_eq_zero 1

/-- `witnessEquilibriumState` lies inside `generatorStateBox`. -/
theorem witnessEquilibriumState_mem_box :
    witnessEquilibriumState ∈ generatorStateBox := by
  dsimp [generatorStateBox, witnessEquilibriumState]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · constructor <;> linarith [Real.pi_pos]

/-- The witness equilibrium stator currents lie inside `generatorInputBox`. -/
theorem witnessEquilibriumCurrents_mem_box :
    infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState ∈ generatorInputBox := by
  rw [infiniteBusCurrents_witness]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Initial angular-velocity perturbation family `x_o(γ) = (E'^*_q, E'^*_d, δ^*, γ ω^*)^⊤`. -/
def equilibriumVelocityFamily (xStar : EuclideanSpace ℝ (Fin 4)) (γ : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![xStar 0, xStar 1, xStar 2, γ * xStar 3]

/-- At `γ = 1`, `equilibriumVelocityFamily xStar 1` recovers `xStar`. -/
@[simp]
theorem equilibriumVelocityFamily_one (xStar : EuclideanSpace ℝ (Fin 4)) :
    equilibriumVelocityFamily xStar 1 = xStar := by
  ext i; fin_cases i <;> simp [equilibriumVelocityFamily]

/-- Exact Euclidean perturbation magnitude `‖equilibriumVelocityFamily xStar γ - xStar‖`. -/
theorem norm_equilibriumVelocityFamily_sub (xStar : EuclideanSpace ℝ (Fin 4)) (γ : ℝ) :
    ‖equilibriumVelocityFamily xStar γ - xStar‖ = |γ - 1| * |xStar 3| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  have h02 : ∀ i : Fin 3, ‖(equilibriumVelocityFamily xStar γ - xStar) i.castSucc‖ ^ 2 = 0 :=
    fun i ↦ by fin_cases i <;> simp [equilibriumVelocityFamily]
  have h0 : ‖(equilibriumVelocityFamily xStar γ - xStar) 0‖ ^ 2 = 0 := h02 0
  have h1 : ‖(equilibriumVelocityFamily xStar γ - xStar) 1‖ ^ 2 = 0 := h02 1
  have h2 : ‖(equilibriumVelocityFamily xStar γ - xStar) 2‖ ^ 2 = 0 := h02 2
  have h3 : ‖(equilibriumVelocityFamily xStar γ - xStar) 3‖ ^ 2 = (|γ - 1| * |xStar 3|) ^ 2 := by
    dsimp [equilibriumVelocityFamily]; simp only [← abs_mul]; ring_nf
  rw [h0, h1, h2, h3, zero_add, zero_add, zero_add, Real.sqrt_sq (by positivity)]

/-- Fault-modified infinite-bus network parameters with disturbed line impedance. -/
def faultInfiniteBusNetwork (p : InfiniteBusNetwork) (ReFault XepFault : ℝ) :
    InfiniteBusNetwork where
  Rs := p.Rs; Re := ReFault; Xd' := p.Xd'; Xq' := p.Xq'; Xep := XepFault
  Vinf := p.Vinf; θinf := p.θinf

/-- Time-dependent infinite-bus network applying `faultInfiniteBusNetwork` on `[tf, tf + Δtf]`. -/
noncomputable def switchedInfiniteBusNetwork (p : InfiniteBusNetwork)
    (ReFault XepFault tf Δtf t : ℝ) : InfiniteBusNetwork :=
  if t ∈ Set.Icc tf (tf + Δtf) then faultInfiniteBusNetwork p ReFault XepFault else p

/-- During `[tf, tf + Δtf]`, `switchedInfiniteBusNetwork` selects `faultInfiniteBusNetwork`. -/
theorem switchedInfiniteBusNetwork_of_mem (p : InfiniteBusNetwork) (ReFault XepFault tf Δtf : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc tf (tf + Δtf)) :
    switchedInfiniteBusNetwork p ReFault XepFault tf Δtf t =
      faultInfiniteBusNetwork p ReFault XepFault := by
  have _ := p.Rs; simp [switchedInfiniteBusNetwork, ht]

/-- Before `tf`, `switchedInfiniteBusNetwork` equals the nominal network `p`. -/
theorem switchedInfiniteBusNetwork_of_lt (p : InfiniteBusNetwork) (ReFault XepFault tf Δtf : ℝ)
    {t : ℝ} (ht : t < tf) :
    switchedInfiniteBusNetwork p ReFault XepFault tf Δtf t = p := by
  have _ := p.Rs; simp [switchedInfiniteBusNetwork, not_le_of_gt ht]

/-- After `tf + Δtf`, `switchedInfiniteBusNetwork` restores `p`. -/
theorem switchedInfiniteBusNetwork_of_gt (p : InfiniteBusNetwork) (ReFault XepFault tf Δtf : ℝ)
    {t : ℝ} (ht : tf + Δtf < t) :
    switchedInfiniteBusNetwork p ReFault XepFault tf Δtf t = p := by
  have _ := p.Rs; simp [switchedInfiniteBusNetwork, not_le_of_gt ht]

end DomainsAndEquilibrium

/-! ### 5. Trajectory Relative `L_2` Error and Test Ensemble Statistics -/

section RelativeL2Metrics

/-- Coordinatewise discrete relative `L_2` error along a partition trajectory of length `M + 1`. -/
@[expose] noncomputable def trajectoryCoordRelativeL2Error {M d : ℕ}
    (xRef xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  NumericalAnalysis.relativeL2Error (fun k ↦ xRef k i) (fun k ↦ xPred k i)

/-- Definitional expansion of `trajectoryCoordRelativeL2Error`. -/
lemma trajectoryCoordRelativeL2Error_def {M d : ℕ}
    (xRef xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    trajectoryCoordRelativeL2Error xRef xPred i =
      NumericalAnalysis.relativeL2Error (fun k ↦ xRef k i) (fun k ↦ xPred k i) := rfl

/-- Nonnegativity of `trajectoryCoordRelativeL2Error`. -/
theorem trajectoryCoordRelativeL2Error_nonneg {M d : ℕ}
    (xRef xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ trajectoryCoordRelativeL2Error xRef xPred i :=
  NumericalAnalysis.relativeL2Error_nonneg _ _

/-- Reflexivity: `trajectoryCoordRelativeL2Error xRef xRef i = 0`. -/
@[simp]
theorem trajectoryCoordRelativeL2Error_self {M d : ℕ}
    (xRef : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    trajectoryCoordRelativeL2Error xRef xRef i = 0 :=
  NumericalAnalysis.relativeL2Error_self _

/-- Vanishing characterization of `trajectoryCoordRelativeL2Error` on non-zero coordinate curves. -/
theorem trajectoryCoordRelativeL2Error_eq_zero_iff {M d : ℕ}
    {xRef xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hnonzero : ∃ k : Fin (M + 1), xRef k i ≠ 0) :
    trajectoryCoordRelativeL2Error xRef xPred i = 0 ↔
      ∀ k : Fin (M + 1), xPred k i = xRef k i := by
  have href : (fun k : Fin (M + 1) ↦ xRef k i) ≠ 0 := fun h0 ↦
    let ⟨k, hk⟩ := hnonzero; hk (congrFun h0 k)
  rw [trajectoryCoordRelativeL2Error_def, NumericalAnalysis.relativeL2Error_eq_zero_iff href,
    funext_iff]

/-- Full trajectory recovery characterization when every coordinate of `xRef` is nonzero. -/
theorem forall_trajectoryCoordRelativeL2Error_eq_zero_iff {M d : ℕ}
    {xRef xPred : Fin (M + 1) → EuclideanSpace ℝ (Fin d)}
    (hnonzero : ∀ i : Fin d, ∃ k : Fin (M + 1), xRef k i ≠ 0) :
    (∀ i : Fin d, trajectoryCoordRelativeL2Error xRef xPred i = 0) ↔ xPred = xRef := by
  have hiff : ∀ i : Fin d,
      trajectoryCoordRelativeL2Error xRef xPred i = 0 ↔ ∀ k : Fin (M + 1), xPred k i = xRef k i :=
    fun i ↦ trajectoryCoordRelativeL2Error_eq_zero_iff (hnonzero i)
  simp only [hiff]
  exact ⟨fun h ↦ by ext k i; exact h i k, fun h i k ↦ by subst h; rfl⟩

/-- Empirical mean of coordinatewise relative `L_2` errors across `Ntest` test trajectories. -/
@[expose] noncomputable def ensembleCoordRelativeL2Mean {Ntest M d : ℕ}
    (xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  ProbabilityTheory.sampleMean (fun s ↦ trajectoryCoordRelativeL2Error (xRef s) (xPred s) i)

/-- Definitional expansion of `ensembleCoordRelativeL2Mean`. -/
lemma ensembleCoordRelativeL2Mean_def {Ntest M d : ℕ}
    (xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ensembleCoordRelativeL2Mean xRef xPred i =
      ProbabilityTheory.sampleMean
        (fun s ↦ trajectoryCoordRelativeL2Error (xRef s) (xPred s) i) := rfl

/-- Nonnegativity of `ensembleCoordRelativeL2Mean`. -/
theorem ensembleCoordRelativeL2Mean_nonneg {Ntest M d : ℕ}
    (xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ ensembleCoordRelativeL2Mean xRef xPred i := by
  rw [ensembleCoordRelativeL2Mean_def, ProbabilityTheory.sampleMean_apply]
  exact div_nonneg
    (Finset.sum_nonneg fun s _ ↦ trajectoryCoordRelativeL2Error_nonneg (xRef s) (xPred s) i)
    (Nat.cast_nonneg _)

/-- Reflexivity: `ensembleCoordRelativeL2Mean xRef xRef i = 0`. -/
@[simp]
theorem ensembleCoordRelativeL2Mean_self {Ntest M d : ℕ}
    (xRef : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ensembleCoordRelativeL2Mean xRef xRef i = 0 := by
  rw [ensembleCoordRelativeL2Mean_def, ProbabilityTheory.sampleMean_apply,
    Finset.sum_eq_zero (fun s _ ↦ trajectoryCoordRelativeL2Error_self (xRef s) i), zero_div]

/-- Vanishing characterization of `ensembleCoordRelativeL2Mean` on nonempty non-zero ensembles. -/
theorem ensembleCoordRelativeL2Mean_eq_zero_iff {Ntest M d : ℕ} (hN : 0 < Ntest)
    {xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hnonzero : ∀ s : Fin Ntest, ∃ k : Fin (M + 1), xRef s k i ≠ 0) :
    ensembleCoordRelativeL2Mean xRef xPred i = 0 ↔
      ∀ (s : Fin Ntest) (k : Fin (M + 1)), xPred s k i = xRef s k i := by
  rw [ensembleCoordRelativeL2Mean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
    div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr hN.ne'),
    Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ ↦ trajectoryCoordRelativeL2Error_nonneg (xRef s) (xPred s) i)]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun s ↦ trajectoryCoordRelativeL2Error_eq_zero_iff (hnonzero s)

/-- Empirical standard deviation of coordinatewise relative `L_2` errors across `Ntest` curves. -/
@[expose] noncomputable def ensembleCoordRelativeL2StdDev {Ntest M d : ℕ}
    (xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  ProbabilityTheory.sampleStdDev (fun s ↦ trajectoryCoordRelativeL2Error (xRef s) (xPred s) i)

/-- Definitional expansion of `ensembleCoordRelativeL2StdDev`. -/
lemma ensembleCoordRelativeL2StdDev_def {Ntest M d : ℕ}
    (xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ensembleCoordRelativeL2StdDev xRef xPred i =
      ProbabilityTheory.sampleStdDev
        (fun s ↦ trajectoryCoordRelativeL2Error (xRef s) (xPred s) i) := rfl

/-- Nonnegativity of `ensembleCoordRelativeL2StdDev`. -/
theorem ensembleCoordRelativeL2StdDev_nonneg {Ntest M d : ℕ}
    (xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ ensembleCoordRelativeL2StdDev xRef xPred i :=
  ProbabilityTheory.sampleStdDev_nonneg _

/-- Reflexivity: `ensembleCoordRelativeL2StdDev xRef xRef i = 0`. -/
@[simp]
theorem ensembleCoordRelativeL2StdDev_self {Ntest M d : ℕ}
    (xRef : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ensembleCoordRelativeL2StdDev xRef xRef i = 0 := by
  rw [ensembleCoordRelativeL2StdDev_def]
  simp only [trajectoryCoordRelativeL2Error_self, ProbabilityTheory.sampleStdDev_const]

/-- `ensembleCoordRelativeL2StdDev` vanishes iff all test curves have equal relative `L_2` error. -/
theorem ensembleCoordRelativeL2StdDev_eq_zero_iff {Ntest M d : ℕ}
    (xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ensembleCoordRelativeL2StdDev xRef xPred i = 0 ↔
      ∀ s₁ s₂ : Fin Ntest,
        trajectoryCoordRelativeL2Error (xRef s₁) (xPred s₁) i =
          trajectoryCoordRelativeL2Error (xRef s₂) (xPred s₂) i :=
  ProbabilityTheory.sampleStdDev_eq_zero_iff _

/-- Zero ensemble mean implies zero ensemble standard deviation on nonempty non-zero ensembles. -/
theorem ensembleCoordRelativeL2StdDev_eq_zero_of_mean_eq_zero {Ntest M d : ℕ} (hN : 0 < Ntest)
    {xRef xPred : Fin Ntest → Fin (M + 1) → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hnonzero : ∀ s : Fin Ntest, ∃ k : Fin (M + 1), xRef s k i ≠ 0)
    (hmean : ensembleCoordRelativeL2Mean xRef xPred i = 0) :
    ensembleCoordRelativeL2StdDev xRef xPred i = 0 := by
  have hexact := (ensembleCoordRelativeL2Mean_eq_zero_iff hN hnonzero).mp hmean
  rw [ensembleCoordRelativeL2StdDev_eq_zero_iff]
  intro s₁ s₂
  rw [(trajectoryCoordRelativeL2Error_eq_zero_iff (hnonzero s₁)).mpr (hexact s₁),
    (trajectoryCoordRelativeL2Error_eq_zero_iff (hnonzero s₂)).mpr (hexact s₂)]

end RelativeL2Metrics

/-! ### 6. PST Two-Area Four-Generator Shadowing Model -/

section TwoAreaShadowing

/-- Two-area four-generator power grid model coupled via `dae` with designated shadowed
generator `shadowIdx` and interface extraction map `interfaceMap`. -/
structure TwoAreaGrid (nz ni nv nu ny : ℕ) where
  /-- The four synchronous generators across the two interconnected areas. -/
  generators : Fin 4 → TwoAxisGenerator
  /-- Index of the generator shadowed by the DeepONet surrogate. -/
  shadowIdx : Fin 4
  /-- Coupled multi-machine DAE governing the two-area grid dynamics and algebraic constraints. -/
  dae : MultiMachineDAE nz ni nv nu
  /-- Interface readout extracting the shadowed generator's interacting inputs `y(t)`. -/
  interfaceMap : EuclideanSpace ℝ (Fin ni) → EuclideanSpace ℝ (Fin nv) →
    EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin ny)

/-- Interacting input trajectory `y(t) = interfaceMap (idq t) (v t) (u t)` supplied by the
two-area simulator to the shadowed generator. -/
def TwoAreaGrid.interfaceTrajectory {nz ni nv nu ny : ℕ} (grid : TwoAreaGrid nz ni nv nu ny)
    (idq : ℝ → EuclideanSpace ℝ (Fin ni)) (v : ℝ → EuclideanSpace ℝ (Fin nv))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) (t : ℝ) : EuclideanSpace ℝ (Fin ny) :=
  grid.interfaceMap (idq t) (v t) (u t)

/-- Two-sensor subinterval discretization `{0, d_1}` with `d_1 ∈ (0, h)`. -/
@[expose] def pstTwoSensorDiscretization {h : ℝ} (d1 : ℝ) (hd1 : d1 ∈ Set.Ioo 0 h) :
    SensorDiscretization 2 h where
  m_pos := by decide
  loc := ![0, d1]
  loc_nonneg k := by fin_cases k <;> simp [hd1.1.le]
  loc_le k := by
    fin_cases k
    · simp [hd1.1.le.trans hd1.2.le]
    · simp [hd1.2.le]

/-- Sensor `0` of `pstTwoSensorDiscretization d1 hd1` is located at relative offset `0`. -/
@[simp]
theorem pstTwoSensorDiscretization_loc_zero {h : ℝ} (d1 : ℝ) (hd1 : d1 ∈ Set.Ioo 0 h) :
    (pstTwoSensorDiscretization d1 hd1).loc 0 = 0 := rfl

/-- Sensor `1` of `pstTwoSensorDiscretization d1 hd1` is located at relative offset `d1`. -/
@[simp]
theorem pstTwoSensorDiscretization_loc_one {h : ℝ} (d1 : ℝ) (hd1 : d1 ∈ Set.Ioo 0 h) :
    (pstTwoSensorDiscretization d1 hd1).loc 1 = d1 := rfl

/-- Sensor sampling of `y` at subinterval start `tn` under `pstTwoSensorDiscretization d1 hd1`. -/
theorem sampleSensors_pstTwoSensorDiscretization {ny : ℕ} {h : ℝ} (d1 : ℝ)
    (hd1 : d1 ∈ Set.Ioo 0 h) (y : ℝ → EuclideanSpace ℝ (Fin ny)) (tn : ℝ) :
    sampleSensors (pstTwoSensorDiscretization d1 hd1) y tn = ![y tn, y (tn + d1)] := by
  ext k i; fin_cases k <;> simp

/-- Shadowing interface invariance: along any multi-machine DAE solution `(z, idq, v, u)` of
`grid.dae` on `[0, T]`, the stator algebraic equations, network algebraic equations, and sampled
interface sensor inputs `y(t_n + d_k)` depend solely on `(z, idq, v, u)` and receive zero
feedback from any shadowed state prediction trajectory `xHat`. -/
theorem shadowing_interface_invariant {nz ni nv nu ny m : ℕ} {T h : ℝ}
    (grid : TwoAreaGrid nz ni nv nu ny)
    {z : ℝ → EuclideanSpace ℝ (Fin nz)} {idq : ℝ → EuclideanSpace ℝ (Fin ni)}
    {v : ℝ → EuclideanSpace ℝ (Fin nv)} {u : ℝ → EuclideanSpace ℝ (Fin nu)}
    (hdae : IsMultiMachineDAESolution grid.dae T z idq v u)
    (P : TimePartition T h) (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n)) :
    (∀ t ∈ Set.Icc 0 T,
      idq t = grid.dae.statorMap (z t) (v t) ∧
      grid.dae.networkMap (z t) (idq t) (v t) = 0) ∧
    (∀ (n : Fin P.numSteps) (k : Fin m),
      sampleSensors (S n) (grid.interfaceTrajectory idq v u) (P.node n.castSucc) k =
        grid.interfaceMap (idq (P.node n.castSucc + (S n).loc k))
          (v (P.node n.castSucc + (S n).loc k)) (u (P.node n.castSucc + (S n).loc k))) := by
  refine ⟨fun t ht ↦ ⟨(hdae t ht).2.1, (hdae t ht).2.2⟩, fun n k ↦ ?_⟩
  rw [sampleSensors_apply, TwoAreaGrid.interfaceTrajectory]

private lemma shadowing_triangle_bound {E : Type*} [NormedAddCommGroup E]
    (a b c : E) {L_Φ d : ℝ} (hlip : ‖b - c‖ ≤ L_Φ * d) :
    ‖a - c‖ ≤ ‖a - b‖ + L_Φ * d :=
  (norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add le_rfl hlip)

/-- One-step shadowing error bound for a direct `LocalDeepONet` `D` on `TwoAreaGrid`. -/
theorem shadowing_one_step_error {nz ni nv nu ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (grid : TwoAreaGrid nz ni nv nu ny)
    (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin 4))
    (D : LocalDeepONet 4 ny m np q withSensorLocs)
    (P : TimePartition T h) (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin 4)) (lam : EuclideanSpace ℝ (Fin np))
    {z : ℝ → EuclideanSpace ℝ (Fin nz)} {idq : ℝ → EuclideanSpace ℝ (Fin ni)}
    {v : ℝ → EuclideanSpace ℝ (Fin nv)} {u : ℝ → EuclideanSpace ℝ (Fin nu)}
    (hdae : IsMultiMachineDAESolution grid.dae T z idq v u)
    (xTrue : ℝ → EuclideanSpace ℝ (Fin 4)) (n : Fin P.numSteps) {L_Φ : ℝ}
    (hxTrue_step : xTrue (P.node n.succ) =
      localSolutionOp f (P.stepSize n) (xTrue (P.node n.castSucc))
        (fun s ↦ grid.interfaceTrajectory idq v u (P.node n.castSucc + s)) lam (P.stepSize n))
    (hlip : ‖localSolutionOp f (P.stepSize n)
        (deepONetScheme (deepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val)
        (fun s ↦ grid.interfaceTrajectory idq v u (P.node n.castSucc + s)) lam (P.stepSize n) -
      localSolutionOp f (P.stepSize n) (xTrue (P.node n.castSucc))
        (fun s ↦ grid.interfaceTrajectory idq v u (P.node n.castSucc + s)) lam (P.stepSize n)‖ ≤
      L_Φ * ‖deepONetScheme (deepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val -
          xTrue (P.node n.castSucc)‖) :
    (∀ t ∈ Set.Icc 0 T,
      idq t = grid.dae.statorMap (z t) (v t) ∧
      grid.dae.networkMap (z t) (idq t) (v t) = 0) ∧
    ‖deepONetScheme (deepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ (n.val + 1) -
        xTrue (P.node n.succ)‖ ≤
      ‖D.eval
          (deepONetScheme (deepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val)
          (flattenSensors
            (sampleSensors (S n) (grid.interfaceTrajectory idq v u) (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n) -
        localSolutionOp f (P.stepSize n)
          (deepONetScheme (deepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val)
          (fun s ↦ grid.interfaceTrajectory idq v u (P.node n.castSucc + s)) lam
          (P.stepSize n)‖ +
      L_Φ * ‖deepONetScheme (deepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val -
          xTrue (P.node n.castSucc)‖ := by
  let y := grid.interfaceTrajectory idq v u
  let xHat := deepONetScheme (deepONetStepOp D P S y lam) x₀
  refine ⟨(shadowing_interface_invariant grid hdae P S).1, ?_⟩
  change ‖xHat (n.val + 1) - xTrue (P.node n.succ)‖ ≤ _
  have hstep : xHat (n.val + 1) =
      D.eval (xHat n.val) (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
        (S n).loc lam (P.stepSize n) := by
    dsimp only [xHat]; rw [deepONetScheme_succ, deepONetStepOp_lt]
  rw [hstep, hxTrue_step]
  exact shadowing_triangle_bound _ _ _ hlip

/-- One-step shadowing error bound for an incremental `LocalDeepONet` `D`. -/
theorem shadowing_one_step_error_incremental {nz ni nv nu ny m np q : ℕ}
    {withSensorLocs : Bool} {T h : ℝ}
    (grid : TwoAreaGrid nz ni nv nu ny)
    (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin 4))
    (D : LocalDeepONet 4 ny m np q withSensorLocs)
    (P : TimePartition T h) (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin 4)) (lam : EuclideanSpace ℝ (Fin np))
    {z : ℝ → EuclideanSpace ℝ (Fin nz)} {idq : ℝ → EuclideanSpace ℝ (Fin ni)}
    {v : ℝ → EuclideanSpace ℝ (Fin nv)} {u : ℝ → EuclideanSpace ℝ (Fin nu)}
    (hdae : IsMultiMachineDAESolution grid.dae T z idq v u)
    (xTrue : ℝ → EuclideanSpace ℝ (Fin 4)) (n : Fin P.numSteps) {L_Φ : ℝ}
    (hxTrue_step : xTrue (P.node n.succ) =
      localSolutionOp f (P.stepSize n) (xTrue (P.node n.castSucc))
        (fun s ↦ grid.interfaceTrajectory idq v u (P.node n.castSucc + s)) lam (P.stepSize n))
    (hlip : ‖localSolutionOp f (P.stepSize n)
        (deepONetScheme
          (incrementalDeepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val)
        (fun s ↦ grid.interfaceTrajectory idq v u (P.node n.castSucc + s)) lam (P.stepSize n) -
      localSolutionOp f (P.stepSize n) (xTrue (P.node n.castSucc))
        (fun s ↦ grid.interfaceTrajectory idq v u (P.node n.castSucc + s)) lam (P.stepSize n)‖ ≤
      L_Φ * ‖deepONetScheme
          (incrementalDeepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val -
          xTrue (P.node n.castSucc)‖) :
    (∀ t ∈ Set.Icc 0 T,
      idq t = grid.dae.statorMap (z t) (v t) ∧
      grid.dae.networkMap (z t) (idq t) (v t) = 0) ∧
    ‖deepONetScheme (incrementalDeepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam)
        x₀ (n.val + 1) - xTrue (P.node n.succ)‖ ≤
      ‖D.eval
          (deepONetScheme
            (incrementalDeepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val)
          (flattenSensors
            (sampleSensors (S n) (grid.interfaceTrajectory idq v u) (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n) -
        incrementalLocalOp f (P.stepSize n)
          (deepONetScheme
            (incrementalDeepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val)
          (fun s ↦ grid.interfaceTrajectory idq v u (P.node n.castSucc + s)) lam
          (P.stepSize n)‖ +
      L_Φ * ‖deepONetScheme
          (incrementalDeepONetStepOp D P S (grid.interfaceTrajectory idq v u) lam) x₀ n.val -
          xTrue (P.node n.castSucc)‖ := by
  let y := grid.interfaceTrajectory idq v u
  let xHat := deepONetScheme (incrementalDeepONetStepOp D P S y lam) x₀
  refine ⟨(shadowing_interface_invariant grid hdae P S).1, ?_⟩
  change ‖xHat (n.val + 1) - xTrue (P.node n.succ)‖ ≤ _
  have hstep : xHat (n.val + 1) =
      xHat n.val + D.eval (xHat n.val) (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
        (S n).loc lam (P.stepSize n) := by
    dsimp only [xHat]; rw [deepONetScheme_succ, incrementalDeepONetStepOp_lt]
  have hdiff :
      (xHat n.val + D.eval (xHat n.val) (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n)) -
        localSolutionOp f (P.stepSize n) (xHat n.val)
          (fun s ↦ y (P.node n.castSucc + s)) lam (P.stepSize n) =
      D.eval (xHat n.val) (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n) -
        incrementalLocalOp f (P.stepSize n) (xHat n.val)
          (fun s ↦ y (P.node n.castSucc + s)) lam (P.stepSize n) := by
    rw [localSolutionOp_eq_add_incremental]; abel
  rw [hstep, hxTrue_step]
  exact (shadowing_triangle_bound _ _ _ hlip).trans_eq (by rw [hdiff])

/-- Four-generator family for `witnessTwoAreaGrid`. -/
noncomputable def witnessTwoAreaGenerators : Fin 4 → TwoAxisGenerator :=
  ![witnessGenerator, dampedApproxGenerator witnessGenerator (4 / 5),
    dampedApproxGenerator witnessGenerator (9 / 10),
    dampedApproxGenerator witnessGenerator (11 / 10)]

/-- Coupled multi-machine DAE for `witnessTwoAreaGrid`. -/
noncomputable def witnessTwoAreaDAE : MultiMachineDAE 16 8 11 4 where
  dynField := fun z idq _ u ↦ WithLp.toLp 2 fun k : Fin 16 ↦
    let gIdx : Fin 4 := ⟨k.val / 4, Nat.div_lt_of_lt_mul k.isLt⟩
    twoAxisVectorField { witnessTwoAreaGenerators gIdx with Efld := u gIdx }
      (WithLp.toLp 2 fun j : Fin 4 ↦ z ⟨4 * gIdx.val + j.val, by omega⟩)
      (WithLp.toLp 2 fun j : Fin 2 ↦ idq ⟨2 * gIdx.val + j.val, by omega⟩)
      ⟨k.val % 4, Nat.mod_lt k.val (by decide)⟩
  statorMap := fun z v ↦ WithLp.toLp 2 fun k : Fin 8 ↦
    let gIdx : Fin 4 := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
    infiniteBusCurrents { witnessInfiniteBus with Vinf := v ⟨gIdx.val, by omega⟩ }
      (WithLp.toLp 2 fun j : Fin 4 ↦ z ⟨4 * gIdx.val + j.val, by omega⟩)
      ⟨k.val % 2, Nat.mod_lt k.val (by decide)⟩
  networkMap := fun z idq v ↦ WithLp.toLp 2 fun b : Fin 11 ↦
    if hb : b.val < 4 then
      let gIdx : Fin 4 := ⟨b.val, hb⟩
      infiniteBusResidual { witnessInfiniteBus with Vinf := v b }
        (WithLp.toLp 2 fun j : Fin 4 ↦ z ⟨4 * gIdx.val + j.val, by omega⟩)
        (WithLp.toLp 2 fun j : Fin 2 ↦ idq ⟨2 * gIdx.val + j.val, by omega⟩) 0
    else v b - 1

/-- Concrete non-degenerate four-generator two-area grid witness (`nz = 16`, `ni = 8`, `nv = 11`,
`nu = 4`, `ny = 3`) shadowing generator `0`. -/
noncomputable def witnessTwoAreaGrid : TwoAreaGrid 16 8 11 4 3 where
  generators := witnessTwoAreaGenerators
  shadowIdx := 0
  dae := witnessTwoAreaDAE
  interfaceMap := fun idq _ u ↦ WithLp.toLp 2 ![idq 0, idq 1, u 0]

/-- Equilibrium state vector `z^* ∈ ℝ^{16}` for `witnessTwoAreaGrid`. -/
noncomputable def witnessTwoAreaEqState : EuclideanSpace ℝ (Fin 16) :=
  WithLp.toLp 2 fun k : Fin 16 ↦ witnessEquilibriumState ⟨k.val % 4, Nat.mod_lt k.val (by decide)⟩

/-- Equilibrium stator current vector `I_{dq}^* ∈ ℝ^8` for `witnessTwoAreaGrid`. -/
noncomputable def witnessTwoAreaEqCurrents : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun _ : Fin 8 ↦ 1 / 2

/-- Nominal `1.0` p.u. bus voltage profile `V^* ∈ ℝ^{11}` for `witnessTwoAreaGrid`. -/
noncomputable def witnessTwoAreaNomVoltages : EuclideanSpace ℝ (Fin 11) :=
  WithLp.toLp 2 fun _ : Fin 11 ↦ 1

/-- Nominal field voltage profile `u^* ∈ ℝ^4` for `witnessTwoAreaGrid`. -/
noncomputable def witnessTwoAreaNomControls : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun _ : Fin 4 ↦ witnessGenerator.Efld

private lemma witnessTwoAreaGenerators_eq (gIdx : Fin 4) :
    ∃ β : ℝ, { witnessTwoAreaGenerators gIdx with Efld := witnessGenerator.Efld } =
      dampedApproxGenerator witnessGenerator β := by
  fin_cases gIdx
  · exact ⟨1, by ext <;> simp [witnessTwoAreaGenerators, dampedApproxGenerator]⟩
  · exact ⟨4 / 5, by ext <;> simp [witnessTwoAreaGenerators, dampedApproxGenerator]⟩
  · exact ⟨9 / 10, by ext <;> simp [witnessTwoAreaGenerators, dampedApproxGenerator]⟩
  · exact ⟨11 / 10, by ext <;> simp [witnessTwoAreaGenerators, dampedApproxGenerator]⟩

/-- Exact multi-machine DAE equilibrium witness for `witnessTwoAreaGrid.dae` on `[0, T]`. -/
theorem isMultiMachineDAESolution_witnessTwoAreaGrid (T : ℝ) :
    IsMultiMachineDAESolution witnessTwoAreaGrid.dae T
      (fun _ ↦ witnessTwoAreaEqState) (fun _ ↦ witnessTwoAreaEqCurrents)
      (fun _ ↦ witnessTwoAreaNomVoltages) (fun _ ↦ witnessTwoAreaNomControls) := by
  have hxLoc : ∀ gIdx : Fin 4,
      (WithLp.toLp 2 fun j : Fin 4 ↦
        witnessTwoAreaEqState ⟨4 * gIdx.val + j.val, by omega⟩) = witnessEquilibriumState := by
    intro gIdx; ext j; have hj := j.isLt
    have hidx : (⟨(4 * gIdx.val + j.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = j :=
      Fin.ext (by dsimp only; omega)
    simp only [witnessTwoAreaEqState, hidx]
  have hyLoc : ∀ gIdx : Fin 4,
      (WithLp.toLp 2 fun j : Fin 2 ↦
        witnessTwoAreaEqCurrents ⟨2 * gIdx.val + j.val, by omega⟩) =
        WithLp.toLp 2 ![1 / 2, 1 / 2] := by
    intro gIdx; ext j; fin_cases j <;> simp [witnessTwoAreaEqCurrents]
  have hpLoc : ∀ b : Fin 11,
      ({ witnessInfiniteBus with Vinf := witnessTwoAreaNomVoltages b } : InfiniteBusNetwork) =
        witnessInfiniteBus := by
    intro b; have hv : witnessTwoAreaNomVoltages b = 1 := rfl
    ext <;> simp [witnessInfiniteBus, hv]
  have hdyn : witnessTwoAreaGrid.dae.dynField witnessTwoAreaEqState witnessTwoAreaEqCurrents
      witnessTwoAreaNomVoltages witnessTwoAreaNomControls = 0 := by
    ext k; dsimp only [witnessTwoAreaGrid, witnessTwoAreaDAE]
    let gIdx : Fin 4 := ⟨k.val / 4, Nat.div_lt_of_lt_mul k.isLt⟩
    rw [hxLoc gIdx, hyLoc gIdx]
    have hu : witnessTwoAreaNomControls gIdx = witnessGenerator.Efld := rfl
    obtain ⟨β, hg⟩ := witnessTwoAreaGenerators_eq gIdx
    rw [hu, hg, twoAxisVectorField_damped_witness_eq_zero β]; rfl
  have hstat : witnessTwoAreaEqCurrents =
      witnessTwoAreaGrid.dae.statorMap witnessTwoAreaEqState witnessTwoAreaNomVoltages := by
    ext k; dsimp only [witnessTwoAreaGrid, witnessTwoAreaDAE]
    let gIdx : Fin 4 := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
    have hhalf : ∀ c : Fin 2,
        (WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) c = 1 / 2 :=
      fun c ↦ by fin_cases c <;> rfl
    rw [hxLoc gIdx, hpLoc ⟨gIdx.val, by omega⟩, infiniteBusCurrents_witness, hhalf]; rfl
  have hnet : witnessTwoAreaGrid.dae.networkMap witnessTwoAreaEqState witnessTwoAreaEqCurrents
      witnessTwoAreaNomVoltages = 0 := by
    ext b; dsimp only [witnessTwoAreaGrid, witnessTwoAreaDAE]
    split_ifs with hb
    · let gIdx : Fin 4 := ⟨b.val, hb⟩
      have hdet : networkDet witnessInfiniteBus ≠ 0 := by
        rw [networkDet_witnessInfiniteBus]; norm_num
      rw [hxLoc gIdx, hyLoc gIdx, hpLoc b, ← infiniteBusCurrents_witness,
        infiniteBusResidual_infiniteBusCurrents witnessInfiniteBus hdet]; rfl
    · simp [witnessTwoAreaNomVoltages]
  intro t _; refine ⟨?_, hstat, hnet⟩
  rw [hdyn]; exact hasDerivWithinAt_const t (Set.Icc 0 T) witnessTwoAreaEqState

/-- Non-vacuity witness for `witnessTwoAreaGrid` and `pstTwoSensorDiscretization`. -/
theorem witnessTwoAreaGrid_nondegenerate :
    ∃ (hd1 : (1 / 40 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 20)),
      (pstTwoSensorDiscretization (1 / 40) hd1).loc = ![0, 1 / 40] ∧
      witnessTwoAreaGrid.shadowIdx = 0 ∧
      (witnessTwoAreaGrid.generators 0).D ≠ (witnessTwoAreaGrid.generators 1).D := by
  have hd1 : (1 / 40 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 20) := ⟨by norm_num, by norm_num⟩
  refine ⟨hd1, rfl, ?_, ?_⟩
  · simp [witnessTwoAreaGrid]
  · simp [witnessTwoAreaGrid, witnessTwoAreaGenerators, witnessGenerator, dampedApproxGenerator]
    norm_num

end TwoAreaShadowing

end Papers.arxiv_2301_12538
