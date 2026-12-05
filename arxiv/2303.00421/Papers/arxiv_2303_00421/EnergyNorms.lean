module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. N. Vabishchevich, "Operator-difference
   schemes on non-uniform grids for second-order evolutionary equations", arXiv:2303.00421 (v1),
   https://arxiv.org/abs/2303.00421v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.InnerProductSpace.WeightedNorm
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Operator-Induced Energy Norms, Dual Cauchy–Schwarz Bounds, and Scheme Weights

Hilbert-space infrastructure for self-adjoint uniformly coercive operators `D : H →L[ℝ] H`
(`D = D^* ≥ ν I` with `ν > 0`), operator-induced energy norms `D.deformedNorm`, inverse-operator
dual norms `(Ring.inverse D).deformedNorm`, polarization and Young estimates, time-derivative
identities along differentiable trajectories, and algebraic identities for two- and three-level
operator-difference weights.

## Main declarations

- `Papers.arxiv_2303_00421.isStrictlyPositive_of_coercive`: strict positivity of a self-adjoint
  uniformly coercive operator on a real Hilbert space.
- `Papers.arxiv_2303_00421.ringInverse_isStrictlyPositive_of_coercive`,
  `Papers.arxiv_2303_00421.ringInverse_selfAdjoint_of_coercive`,
  `Papers.arxiv_2303_00421.apply_ringInverse_self`,
  `Papers.arxiv_2303_00421.ringInverse_apply_self`: inverse calculus for coercive operators.
- `Papers.arxiv_2303_00421.inner_selfAdjoint_comm`,
  `Papers.arxiv_2303_00421.inner_sub_add_eq_deformedNorm_sq_sub`,
  `Papers.arxiv_2303_00421.abs_inner_le_ringInverse_deformedNorm_mul`,
  `Papers.arxiv_2303_00421.inner_le_young_deformedNorm`,
  `Papers.arxiv_2303_00421.hasDerivWithinAt_deformedNorm_sq`,
  `Papers.arxiv_2303_00421.hasDerivWithinAt_sqrt_deformedNorm_sq_add_sq`: energy polarization,
  dual Cauchy–Schwarz / Young inequalities, and energy-norm time derivatives.
- `Papers.arxiv_2303_00421.twoLevelWeight`,
  `Papers.arxiv_2303_00421.threeLevelWeight`,
  `Papers.arxiv_2303_00421.shiftedThreeLevelOp`,
  `Papers.arxiv_2303_00421.shiftedThreeLevelOp_quarter`: weighted time-level combinations and
  shifted energy operator `D = C + (σ - 1 / 4) * τ ^ 2 • A`.

## Source correspondence

- `nonunifrm.tex` (`arXiv:2303.00421v1`, Section 2,
  Eq. `\eqref{2.3}`, Eq. `\eqref{2.8}`, Eq. `\eqref{2.10}`; Section 3, Eq. `\eqref{3.7}`;
  Section 4, Eq. `\eqref{4.1}`, Eq. `\eqref{4.4}`).

## Formalization Notes

None in this foundational infrastructure module.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_00421

section CoerciveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A self-adjoint bounded operator `D : H →L[ℝ] H` satisfying `ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ` for
some `ν > 0` is strictly positive (`IsStrictlyPositive D`). -/
theorem isStrictlyPositive_of_coercive {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    {ν : ℝ} (hν : 0 < ν) (hD : ∀ x : H, ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) :
    IsStrictlyPositive D :=
  ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hD_sa, ν, hν, fun x ↦ by simpa [real_inner_comm] using hD x⟩

/-- A self-adjoint uniformly coercive operator `D : H →L[ℝ] H` is nonnegative (`0 ≤ D`). -/
theorem nonneg_of_coercive {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    {ν : ℝ} (hν : 0 < ν) (hD : ∀ x : H, ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) : 0 ≤ D :=
  (isStrictlyPositive_of_coercive hD_sa hν hD).nonneg

/-- The ring inverse `Ring.inverse D` of a self-adjoint uniformly coercive operator is strictly
positive. -/
theorem ringInverse_isStrictlyPositive_of_coercive {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    {ν : ℝ} (hν : 0 < ν) (hD : ∀ x : H, ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) :
    IsStrictlyPositive (Ring.inverse D) :=
  (isStrictlyPositive_of_coercive hD_sa hν hD).ringInverse

/-- The ring inverse `Ring.inverse D` of a self-adjoint uniformly coercive operator is
self-adjoint. -/
theorem ringInverse_selfAdjoint_of_coercive {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    {ν : ℝ} (hν : 0 < ν) (hD : ∀ x : H, ν * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) :
    IsSelfAdjoint (Ring.inverse D) :=
  (ringInverse_isStrictlyPositive_of_coercive hD_sa hν hD).nonneg.isSelfAdjoint

end CoerciveOperators

section RingInverseApply

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Left inverse identity `D (Ring.inverse D x) = x` for strictly positive `D`. -/
@[scoped simp, scoped grind =]
theorem apply_ringInverse_self {D : H →L[ℝ] H} (hD : IsStrictlyPositive D) (x : H) :
    D (Ring.inverse D x) = x := by
  have hmul : D * Ring.inverse D = 1 := Ring.mul_inverse_cancel D hD.isUnit
  exact DFunLike.congr_fun hmul x

/-- Right inverse identity `Ring.inverse D (D x) = x` for strictly positive `D`. -/
@[scoped simp, scoped grind =]
theorem ringInverse_apply_self {D : H →L[ℝ] H} (hD : IsStrictlyPositive D) (x : H) :
    Ring.inverse D (D x) = x := by
  have hmul : Ring.inverse D * D = 1 := Ring.inverse_mul_cancel D hD.isUnit
  exact DFunLike.congr_fun hmul x

end RingInverseApply

section EnergyPolarizationAndDual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Symmetry of `⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ` for a self-adjoint operator `D`. -/
theorem inner_selfAdjoint_comm {D : H →L[ℝ] H} (hD : IsSelfAdjoint D) (x y : H) :
    ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hD.adjoint_eq]

omit [CompleteSpace H] in
/-- Squared `D`-energy norm equals `⟪D x, x⟫_ℝ` for a positive operator `D`. -/
theorem deformedNorm_sq_eq_inner {D : H →L[ℝ] H} (hD : 0 ≤ D) (x : H) :
    D.deformedNorm x ^ 2 = ⟪D x, x⟫_ℝ := by
  rw [ContinuousLinearMap.sq_deformedNorm hD x, RCLike.re_to_real, real_inner_comm]

/-- Polarization identity `⟪D (a - b), a + b⟫_ℝ = D.deformedNorm a ^ 2 - D.deformedNorm b ^ 2`
for a positive self-adjoint operator `D`. -/
theorem inner_sub_add_eq_deformedNorm_sq_sub {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    (hD_pos : 0 ≤ D) (a b : H) :
    ⟪D (a - b), a + b⟫_ℝ = D.deformedNorm a ^ 2 - D.deformedNorm b ^ 2 := by
  rw [deformedNorm_sq_eq_inner hD_pos a, deformedNorm_sq_eq_inner hD_pos b]
  have hsym : ⟪D a, b⟫_ℝ = ⟪D b, a⟫_ℝ := by
    rw [inner_selfAdjoint_comm hD_sa a b, real_inner_comm]
  simp only [map_sub, inner_sub_left, inner_add_right, hsym]
  ring

/-- Polarization identity `⟪D (a + b), a - b⟫_ℝ = D.deformedNorm a ^ 2 - D.deformedNorm b ^ 2`
for a positive self-adjoint operator `D`. -/
theorem inner_add_sub_eq_deformedNorm_sq_sub {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    (hD_pos : 0 ≤ D) (a b : H) :
    ⟪D (a + b), a - b⟫_ℝ = D.deformedNorm a ^ 2 - D.deformedNorm b ^ 2 := by
  rw [deformedNorm_sq_eq_inner hD_pos a, deformedNorm_sq_eq_inner hD_pos b]
  have hsym : ⟪D a, b⟫_ℝ = ⟪D b, a⟫_ℝ := by
    rw [inner_selfAdjoint_comm hD_sa a b, real_inner_comm]
  simp only [map_add, inner_add_left, inner_sub_right, hsym]
  ring

end EnergyPolarizationAndDual

section DualCauchySchwarzAndCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_invSqrt_eq_deformedNorm {D : H →L[ℝ] H} (hD : IsStrictlyPositive D) (f : H) :
    ‖ContinuousLinearMap.invSqrt D f‖ = (Ring.inverse D).deformedNorm f := by
  have hsq : ‖ContinuousLinearMap.invSqrt D f‖ ^ 2 = (Ring.inverse D).deformedNorm f ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      ← ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.invSqrt D),
      ContinuousLinearMap.adjoint_invSqrt]
    have hcomp : ContinuousLinearMap.invSqrt D (ContinuousLinearMap.invSqrt D f) =
        Ring.inverse D f := by
      simpa only [ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hD) f
    rw [hcomp, deformedNorm_sq_eq_inner hD.ringInverse.nonneg f, real_inner_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (ContinuousLinearMap.deformedNorm_nonneg _ _)).mp hsq

private lemma norm_cfcSqrt_eq_deformedNorm {D : H →L[ℝ] H} (hD : 0 ≤ D) (x : H) :
    ‖CFC.sqrt D x‖ = D.deformedNorm x := by
  have hsq : ‖CFC.sqrt D x‖ ^ 2 = D.deformedNorm x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      ← ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hD x x,
      deformedNorm_sq_eq_inner hD x, real_inner_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (ContinuousLinearMap.deformedNorm_nonneg _ _)).mp hsq

/-- **Dual energy Cauchy–Schwarz inequality**: for strictly positive `D : H →L[ℝ] H` and any
`f, x : H`, `|⟪f, x⟫_ℝ| ≤ (Ring.inverse D).deformedNorm f * D.deformedNorm x`. -/
theorem abs_inner_le_ringInverse_deformedNorm_mul {D : H →L[ℝ] H} (hD : IsStrictlyPositive D)
    (f x : H) :
    |⟪f, x⟫_ℝ| ≤ (Ring.inverse D).deformedNorm f * D.deformedNorm x := by
  have hfx : ⟪f, x⟫_ℝ = ⟪ContinuousLinearMap.invSqrt D f, CFC.sqrt D x⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.invSqrt D),
      ContinuousLinearMap.adjoint_invSqrt, ContinuousLinearMap.invSqrt_apply_cfcSqrt hD x]
  rw [hfx, ← norm_invSqrt_eq_deformedNorm hD f, ← norm_cfcSqrt_eq_deformedNorm hD.nonneg x]
  exact abs_real_inner_le_norm _ _

/-- **Dual energy Cauchy–Schwarz upper bound**: for strictly positive `D : H →L[ℝ] H`,
`⟪f, x⟫_ℝ ≤ (Ring.inverse D).deformedNorm f * D.deformedNorm x`. -/
theorem inner_le_ringInverse_deformedNorm_mul {D : H →L[ℝ] H} (hD : IsStrictlyPositive D)
    (f x : H) :
    ⟪f, x⟫_ℝ ≤ (Ring.inverse D).deformedNorm f * D.deformedNorm x :=
  (le_abs_self _).trans (abs_inner_le_ringInverse_deformedNorm_mul hD f x)

/-- **Dual energy Young inequality**: for strictly positive `D : H →L[ℝ] H` and `0 < ε`,
`⟪f, x⟫_ℝ ≤ ε * D.deformedNorm x ^ 2 + (4 * ε)⁻¹ * (Ring.inverse D).deformedNorm f ^ 2`. -/
theorem inner_le_young_deformedNorm {D : H →L[ℝ] H} (hD : IsStrictlyPositive D)
    {ε : ℝ} (hε : 0 < ε) (f x : H) :
    ⟪f, x⟫_ℝ ≤ ε * D.deformedNorm x ^ 2 + (4 * ε)⁻¹ * (Ring.inverse D).deformedNorm f ^ 2 := by
  set a := D.deformedNorm x
  set b := (Ring.inverse D).deformedNorm f
  have hcs : ⟪f, x⟫_ℝ ≤ b * a := inner_le_ringInverse_deformedNorm_mul hD f x
  have hsq : 0 ≤ (Real.sqrt ε * a - (2 * Real.sqrt ε)⁻¹ * b) ^ 2 := sq_nonneg _
  have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsqrt_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hid : (Real.sqrt ε * a - (2 * Real.sqrt ε)⁻¹ * b) ^ 2 =
      ε * a ^ 2 + (4 * ε)⁻¹ * b ^ 2 - b * a := by
    field_simp
    rw [hsqrt_sq]
    ring
  linarith

/-- **Time derivative of squared `D`-energy norm**: if `D` is self-adjoint and positive and
`u` has derivative `u' t` within `s` at `t`, then `r ↦ D.deformedNorm (u r) ^ 2` has derivative
`2 * ⟪D (u t), u' t⟫_ℝ` within `s` at `t`. -/
theorem hasDerivWithinAt_deformedNorm_sq {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    (hD_pos : 0 ≤ D) {u u' : ℝ → H} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (u' t) s t) :
    HasDerivWithinAt (fun r ↦ D.deformedNorm (u r) ^ 2) (2 * ⟪D (u t), u' t⟫_ℝ) s t := by
  have hfun : (fun r ↦ D.deformedNorm (u r) ^ 2) = fun r ↦ ⟪D (u r), u r⟫_ℝ :=
    funext fun r ↦ deformedNorm_sq_eq_inner hD_pos (u r)
  rw [hfun]
  have hDu : HasDerivWithinAt (fun r ↦ D (u r)) (D (u' t)) s t :=
    D.hasFDerivAt.comp_hasDerivWithinAt t hu
  have hinner := hDu.inner ℝ hu
  have hsym : ⟪D (u' t), u t⟫_ℝ = ⟪D (u t), u' t⟫_ℝ := by
    rw [inner_selfAdjoint_comm hD_sa (u' t) (u t), real_inner_comm]
  rw [hsym, ← two_mul] at hinner
  exact hinner

/-- **Time derivative of regularized `D`-energy norm** `√(D.deformedNorm (u r) ^ 2 + ε ^ 2)`
for `ε ≠ 0`. -/
theorem hasDerivWithinAt_sqrt_deformedNorm_sq_add_sq {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    (hD_pos : 0 ≤ D) {ε : ℝ} (hε : ε ≠ 0) {u u' : ℝ → H} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (u' t) s t) :
    HasDerivWithinAt (fun r ↦ Real.sqrt (D.deformedNorm (u r) ^ 2 + ε ^ 2))
      (⟪D (u t), u' t⟫_ℝ / Real.sqrt (D.deformedNorm (u t) ^ 2 + ε ^ 2)) s t := by
  have hrad : HasDerivWithinAt (fun r ↦ D.deformedNorm (u r) ^ 2 + ε ^ 2)
      (2 * ⟪D (u t), u' t⟫_ℝ) s t :=
    (hasDerivWithinAt_deformedNorm_sq hD_sa hD_pos hu).add_const (ε ^ 2)
  have hpos : D.deformedNorm (u t) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hsqrt := hrad.sqrt hpos
  have hdiv : (2 * ⟪D (u t), u' t⟫_ℝ) / (2 * Real.sqrt (D.deformedNorm (u t) ^ 2 + ε ^ 2)) =
      ⟪D (u t), u' t⟫_ℝ / Real.sqrt (D.deformedNorm (u t) ^ 2 + ε ^ 2) := by
    ring
  rwa [hdiv] at hsqrt

end DualCauchySchwarzAndCalculus

section SchemeWeights

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-level weighted state `σ • yNext + (1 - σ) • yCurr` on time step `[t_n, t_{n+1}]`. -/
def twoLevelWeight (σ : ℝ) (yCurr yNext : E) : E :=
  σ • yNext + (1 - σ) • yCurr

/-- Definitional unfolding of `twoLevelWeight`. -/
theorem twoLevelWeight_def (σ : ℝ) (yCurr yNext : E) :
    twoLevelWeight σ yCurr yNext = σ • yNext + (1 - σ) • yCurr :=
  rfl

/-- Evaluation formula for `twoLevelWeight`. -/
@[simp, grind =]
theorem twoLevelWeight_apply (σ : ℝ) (yCurr yNext : E) :
    twoLevelWeight σ yCurr yNext = σ • yNext + (1 - σ) • yCurr :=
  rfl

/-- Compatibility of `twoLevelWeight` with `NumericalAnalysis.thetaWeight`:
`twoLevelWeight σ a b = NumericalAnalysis.thetaWeight (2 * σ - 1) a b`. -/
theorem twoLevelWeight_eq_thetaWeight (σ : ℝ) (yCurr yNext : E) :
    twoLevelWeight σ yCurr yNext = NumericalAnalysis.thetaWeight (2 * σ - 1) yCurr yNext := by
  rw [twoLevelWeight_def, NumericalAnalysis.thetaWeight_def]
  have h1 : (1 + (2 * σ - 1)) / 2 = σ := by ring
  have h2 : (1 - (2 * σ - 1)) / 2 = 1 - σ := by ring
  rw [h1, h2]

/-- Midpoint-plus-increment decomposition
`σ • b + (1 - σ) • a = (1 / 2) • (a + b) + (σ - 1 / 2) • (b - a)`. -/
theorem twoLevelWeight_eq_midpoint_add (σ : ℝ) (a b : E) :
    twoLevelWeight σ a b = (1 / 2 : ℝ) • (a + b) + (σ - 1 / 2) • (b - a) := by
  rw [twoLevelWeight_def]
  module

/-- Three-level weighted state `σ • yNext + (1 - 2 * σ) • yCurr + σ • yPrev`. -/
def threeLevelWeight (σ : ℝ) (yPrev yCurr yNext : E) : E :=
  σ • yNext + (1 - 2 * σ) • yCurr + σ • yPrev

/-- Definitional unfolding of `threeLevelWeight`. -/
theorem threeLevelWeight_def (σ : ℝ) (yPrev yCurr yNext : E) :
    threeLevelWeight σ yPrev yCurr yNext = σ • yNext + (1 - 2 * σ) • yCurr + σ • yPrev :=
  rfl

/-- Evaluation formula for `threeLevelWeight`. -/
@[simp, grind =]
theorem threeLevelWeight_apply (σ : ℝ) (yPrev yCurr yNext : E) :
    threeLevelWeight σ yPrev yCurr yNext = σ • yNext + (1 - 2 * σ) • yCurr + σ • yPrev :=
  rfl

/-- Quarter-weight decomposition for three-level schemes:
`σ • yNext + (1 - 2 * σ) • yCurr + σ • yPrev =`
`(1 / 4) • (yNext + 2 • yCurr + yPrev) + (σ - 1 / 4) • (yNext - 2 • yCurr + yPrev)`. -/
theorem threeLevelWeight_eq_quarter_add (σ : ℝ) (yPrev yCurr yNext : E) :
    threeLevelWeight σ yPrev yCurr yNext =
      (1 / 4 : ℝ) • (yNext + (2 : ℝ) • yCurr + yPrev) +
        (σ - 1 / 4) • (yNext - (2 : ℝ) • yCurr + yPrev) := by
  rw [threeLevelWeight_def]
  module

end SchemeWeights

section ShiftedThreeLevelOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Modified energy operator `D = C + (σ - 1 / 4) * τ ^ 2 • A` governing the three-level
scheme on a uniform grid with step `τ` and weight `σ`. -/
noncomputable def shiftedThreeLevelOp (C A : H →L[ℝ] H) (τ σ : ℝ) : H →L[ℝ] H :=
  C + ((σ - 1 / 4) * τ ^ 2) • A

/-- Definitional unfolding of `shiftedThreeLevelOp`. -/
theorem shiftedThreeLevelOp_def (C A : H →L[ℝ] H) (τ σ : ℝ) :
    shiftedThreeLevelOp C A τ σ = C + ((σ - 1 / 4) * τ ^ 2) • A :=
  rfl

/-- Pointwise action of `shiftedThreeLevelOp`. -/
@[simp, grind =]
theorem shiftedThreeLevelOp_apply (C A : H →L[ℝ] H) (τ σ : ℝ) (x : H) :
    shiftedThreeLevelOp C A τ σ x = C x + ((σ - 1 / 4) * τ ^ 2) • A x :=
  rfl

/-- At the critical weight `4⁻¹`, `shiftedThreeLevelOp C A τ 4⁻¹` equals `C`. -/
@[simp, grind =]
theorem shiftedThreeLevelOp_inv_four (C A : H →L[ℝ] H) (τ : ℝ) :
    shiftedThreeLevelOp C A τ 4⁻¹ = C := by
  ext x
  simp

/-- At the critical weight `σ = 1 / 4`, `shiftedThreeLevelOp C A τ (1 / 4)` equals `C`. -/
@[grind =]
theorem shiftedThreeLevelOp_quarter (C A : H →L[ℝ] H) (τ : ℝ) :
    shiftedThreeLevelOp C A τ (1 / 4) = C := by
  simp

/-- `shiftedThreeLevelOp C A τ σ` is self-adjoint whenever `C` and `A` are self-adjoint. -/
theorem isSelfAdjoint_shiftedThreeLevelOp [CompleteSpace H] {C A : H →L[ℝ] H}
    (hC : IsSelfAdjoint C) (hA : IsSelfAdjoint A) (τ σ : ℝ) :
    IsSelfAdjoint (shiftedThreeLevelOp C A τ σ) := by
  rw [shiftedThreeLevelOp_def, IsSelfAdjoint, star_add, star_smul, hC.star_eq, hA.star_eq,
    star_trivial]

/-- For `1 / 4 ≤ σ`, `shiftedThreeLevelOp C A τ σ` inherits uniform coercivity `νC` from `C`
whenever `A` is positive semidefinite (`0 ≤ ⟪A x, x⟫_ℝ`). -/
theorem coercive_shiftedThreeLevelOp {C A : H →L[ℝ] H} {νC : ℝ}
    (hC : ∀ x : H, νC * ‖x‖ ^ 2 ≤ ⟪C x, x⟫_ℝ) (hA : ∀ x : H, 0 ≤ ⟪A x, x⟫_ℝ)
    (τ : ℝ) {σ : ℝ} (hσ : 1 / 4 ≤ σ) (x : H) :
    νC * ‖x‖ ^ 2 ≤ ⟪shiftedThreeLevelOp C A τ σ x, x⟫_ℝ := by
  rw [shiftedThreeLevelOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hcoeff : 0 ≤ (σ - 1 / 4) * τ ^ 2 := mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg τ)
  nlinarith [hC x, hA x]

end ShiftedThreeLevelOperator

end Papers.arxiv_2303_00421
