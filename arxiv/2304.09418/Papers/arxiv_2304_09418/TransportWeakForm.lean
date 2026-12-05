module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.SmoothCutoffTrace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_09418.HeatFiniteElement
public import Papers.arxiv_2304_09418.TransportDuality

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak Formulation, Primal Recovery, and Galerkin System for the Dual Linear Transport Equation

This module formalizes the continuous weak formulation, Gâteaux variation, concavity global
maximizer property, variational primal recovery, boundary-term discrepancy counterexamples, and
discrete space-time Galerkin finite element system for the one-dimensional dual linear transport
equation in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.09418».paperTransportWeakResidual`,
  `Papers.«arxiv-2304.09418».unweightedTransportWeakResidual`,
  `Papers.«arxiv-2304.09418».dualTransportWeakResidual`,
  `Papers.«arxiv-2304.09418».unweightedTransportWeakResidual_sub_dualTransportWeakResidual`:
  literal printed weak residual, boundary-test unweighted residual, and exact first-variation weak
  residual of `dualTransportFunctional`.
- `Papers.«arxiv-2304.09418».dualTransportFunctional_perturbation_eq`,
  `Papers.«arxiv-2304.09418».hasDerivAt_dualTransportFunctional`,
  `Papers.«arxiv-2304.09418».dualTransportFunctional_le_of_weakResidual_eq_zero`:
  exact quadratic perturbation identity, Gâteaux first derivative, and concavity global optimality.
- `Papers.«arxiv-2304.09418».dualTransportWeakResidual_eq_zero_of_solution`,
  `Papers.«arxiv-2304.09418».primal_recovery_of_dualTransportWeakResidual_eq_zero`,
  `Papers.«arxiv-2304.09418».paperTransportWeakResidual_counterexample`:
  classical solution consistency, variational weak-to-strong primal recovery, and benchmark
  counterexample on $c = 1 / 4$, $L = 2$, $T = 1$.
- `Papers.«arxiv-2304.09418».transportStiffK`, `Papers.«arxiv-2304.09418».paperTransportLoadR`,
  `Papers.«arxiv-2304.09418».transportLoadR`, `Papers.«arxiv-2304.09418».transportStiffK_symm`,
  `Papers.«arxiv-2304.09418».transportStiffK_eq_two_term`,
  `Papers.«arxiv-2304.09418».transportStiffK_quadratic_eq`,
  `Papers.«arxiv-2304.09418».transportStiffK_quadratic_nonpos`,
  `Papers.«arxiv-2304.09418».dualTransportWeakResidual_fe_eq`,
  `Papers.«arxiv-2304.09418».unweightedTransportWeakResidual_fe_eq`,
  `Papers.«arxiv-2304.09418».dualTransportWeakResidual_fe_iff_nodal`,
  `Papers.«arxiv-2304.09418».unweightedTransportWeakResidual_fe_iff_nodal`:
  space-time Galerkin stiffness matrix, load vectors, symmetry, negative semidefiniteness, and
  weak-to-matrix nodal equivalence.

## Source correspondence

Read against `dual_heat_wave_ERB.tex` (`arXiv:2304.09418v1`):
- Subsection 3.2 (`\label{eq:weak_dual_wave}`, lines 273–287): continuous weak formulation of the
  dual linear transport equation, first variation of `\eqref{eq:wave_dual}`, and primal recovery.
- Subsection 5.2 (`\label{eq:weak_dual_wave_discrete}`, lines 708–731): discrete space-time
  Galerkin stiffness matrix $K^{AB}$, load vector $R^A$, and nodal system $K^{AB} \lambda^B = R^A$.

## Formalization notes

In `arXiv:2304.09418v1`, Subsection 3.2 Eq. `\eqref{eq:weak_dual_wave}` (lines 276–283) prints the
boundary integrals with the trial field $\lambda$ instead of $\delta\lambda$, omits the wave-speed
factor $c$ on the inflow boundary $x = 0$ (`paperTransportWeakResidual`), and writes
$\lambda(x, T) = \lambda_T(T)$ in line 281 for $\lambda(x, T) = \lambda_T(x)$ (cf. lines 262, 729).
Subsection 5.2 (lines 724–726) restores the test shape function $N^A$ in $R^A$
(`paperTransportLoadR`, `unweightedTransportWeakResidual`) but still omits $c$ on
$\int_0^T N^A(0, t) u_l(t)\,dt$. The exact first variation of `dualTransportFunctional` weights the
inflow integral by $c$ (`dualTransportWeakResidual`, `transportLoadR`), matching the spatial flux in
`transport_bulk_ibp`; `paperTransportWeakResidual_counterexample` proves that both printed forms
fail to vanish on an exact $C^\infty$ dual solution at $c = 1 / 4$, $L = 2$, $T = 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

/-! ### Subsection 3.2: Weak Residuals, Gâteaux Variation, Concavity, and Primal Recovery -/

/-- Literal weak-form residual printed in Subsection 3.2 Eq. `(eq:weak_dual_wave)`, which writes
the trial field `lam` instead of the test field `δlam` in the boundary integrals and omits the
wave-speed factor `c` on the inflow boundary `x = 0`. -/
def paperTransportWeakResidual (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam δlam : ℝ → ℝ → ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
    (∫ t in (0 : ℝ)..T, lam 0 t * u_l t) -
    (∫ x in (0 : ℝ)..L, lam x 0 * u₀ x)

/-- Definitional unfolding of `paperTransportWeakResidual`. -/
theorem paperTransportWeakResidual_def (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam δlam : ℝ → ℝ → ℝ) :
    paperTransportWeakResidual c L T u₀ u_l lam δlam =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, lam 0 t * u_l t) - (∫ x in (0 : ℝ)..L, lam x 0 * u₀ x) := by rfl

/-- Pointwise evaluation of `paperTransportWeakResidual`. -/
@[simp, grind =]
theorem paperTransportWeakResidual_apply (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam δlam : ℝ → ℝ → ℝ) :
    paperTransportWeakResidual c L T u₀ u_l lam δlam =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, lam 0 t * u_l t) - (∫ x in (0 : ℝ)..L, lam x 0 * u₀ x) := by rfl

/-- Unweighted-inflow weak residual obtained by replacing the boundary trial factors in
Eq. `(eq:weak_dual_wave)` with the test variation `δlam` (matching the discrete load vector $R^A$
in Subsection 5.2) while omitting the wave-speed factor `c` on the inflow boundary `x = 0`. -/
def unweightedTransportWeakResidual (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam δlam : ℝ → ℝ → ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
    (∫ t in (0 : ℝ)..T, u_l t * δlam 0 t) - (∫ x in (0 : ℝ)..L, u₀ x * δlam x 0)

/-- Definitional unfolding of `unweightedTransportWeakResidual`. -/
theorem unweightedTransportWeakResidual_def (c L T : ℝ) (u₀ u_l : ℝ → ℝ)
    (lam δlam : ℝ → ℝ → ℝ) :
    unweightedTransportWeakResidual c L T u₀ u_l lam δlam =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, u_l t * δlam 0 t) - (∫ x in (0 : ℝ)..L, u₀ x * δlam x 0) := by rfl

/-- Pointwise evaluation of `unweightedTransportWeakResidual`. -/
@[simp, grind =]
theorem unweightedTransportWeakResidual_apply (c L T : ℝ) (u₀ u_l : ℝ → ℝ)
    (lam δlam : ℝ → ℝ → ℝ) :
    unweightedTransportWeakResidual c L T u₀ u_l lam δlam =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, u_l t * δlam 0 t) - (∫ x in (0 : ℝ)..L, u₀ x * δlam x 0) := by rfl

/-- Exact first-variation weak residual of `dualTransportFunctional c L T u₀ u_l` at `lam` in
direction `δlam`, weighting the inflow boundary integral at `x = 0` by the wave speed `c`. -/
def dualTransportWeakResidual (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam δlam : ℝ → ℝ → ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
    (∫ x in (0 : ℝ)..L, u₀ x * δlam x 0) - (∫ t in (0 : ℝ)..T, c * u_l t * δlam 0 t)

/-- Definitional unfolding of `dualTransportWeakResidual`. -/
theorem dualTransportWeakResidual_def (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam δlam : ℝ → ℝ → ℝ) :
    dualTransportWeakResidual c L T u₀ u_l lam δlam =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ x in (0 : ℝ)..L, u₀ x * δlam x 0) - (∫ t in (0 : ℝ)..T, c * u_l t * δlam 0 t) := by rfl

/-- Pointwise evaluation of `dualTransportWeakResidual`. -/
@[simp, grind =]
theorem dualTransportWeakResidual_apply (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam δlam : ℝ → ℝ → ℝ) :
    dualTransportWeakResidual c L T u₀ u_l lam δlam =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) -
        (∫ x in (0 : ℝ)..L, u₀ x * δlam x 0) - (∫ t in (0 : ℝ)..T, c * u_l t * δlam 0 t) := by rfl

/-- Exact inflow-weight difference between `unweightedTransportWeakResidual` and
`dualTransportWeakResidual`: their difference equals `(c - 1) * ∫ t in 0..T, u_l t * δlam 0 t`
(and vanishes whenever `c = 1`). -/
theorem unweightedTransportWeakResidual_sub_dualTransportWeakResidual (c L T : ℝ)
    (u₀ u_l : ℝ → ℝ) (lam δlam : ℝ → ℝ → ℝ) :
    unweightedTransportWeakResidual c L T u₀ u_l lam δlam -
        dualTransportWeakResidual c L T u₀ u_l lam δlam =
      (c - 1) * ∫ t in (0 : ℝ)..T, u_l t * δlam 0 t := by
  simp only [unweightedTransportWeakResidual_apply, dualTransportWeakResidual_apply]
  have hc : (∫ t in (0 : ℝ)..T, c * u_l t * δlam 0 t) =
      c * ∫ t in (0 : ℝ)..T, u_l t * δlam 0 t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hc]
  ring

private theorem continuous_uncurry_dirDeriv (c : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry fun x t ↦ partialT f x t + c * partialX f x t) :=
  (continuous_uncurry_partialT hf).add (continuous_const.mul (continuous_uncurry_partialX hf))

private theorem combine_transport_bulk (c L T : ℝ) {lam δlam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 1 (Function.uncurry lam)) (hδ : ContDiff ℝ 1 (Function.uncurry δlam)) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT δlam x t * (partialT lam x t + c * partialX lam x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) =
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT δlam x t + c * partialX δlam x t) *
          (partialT lam x t + c * partialX lam x t)) := by
  have hu := continuous_uncurry_dirDeriv c hlam
  have hcT : Continuous (Function.uncurry fun x t ↦
      partialT δlam x t * (partialT lam x t + c * partialX lam x t)) :=
    (continuous_uncurry_partialT hδ).mul hu
  have hcX : Continuous (Function.uncurry fun x t ↦
      c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) :=
    (continuous_const.mul (continuous_uncurry_partialX hδ)).mul hu
  have hsum : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT δlam x t * (partialT lam x t + c * partialX lam x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        c * partialX δlam x t * (partialT lam x t + c * partialX lam x t)) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT δlam x t + c * partialX δlam x t) *
          (partialT lam x t + c * partialX lam x t) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_intX L 0 T hcT)
      (intervalIntegrable_intX L 0 T hcX)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_add (intervalIntegrable_sliceX 0 L t hcT)
      (intervalIntegrable_sliceX 0 L t hcX)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

private theorem bdry_perturbation_1d (a b ε : ℝ) {w g δg : ℝ → ℝ}
    (hw : ContinuousOn w (Set.uIcc a b)) (hg : Continuous g) (hδg : Continuous δg) :
    (∫ s in a..b, w s * (g s + ε * δg s)) =
      (∫ s in a..b, w s * g s) + ε * ∫ s in a..b, w s * δg s := by
  have hi1 : IntervalIntegrable (fun s ↦ w s * g s) MeasureTheory.volume a b :=
    (hw.mul hg.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ ε * (w s * δg s)) MeasureTheory.volume a b :=
    (continuousOn_const.mul (hw.mul hδg.continuousOn)).intervalIntegrable
  rw [show (fun s ↦ w s * (g s + ε * δg s)) = fun s ↦ w s * g s + ε * (w s * δg s) by ext s; ring,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]

/-- Exact quadratic perturbation identity for `dualTransportFunctional` along any $C^1$ variation
`lam + ε • δlam` with continuous initial and inflow data `u₀`, `u_l`. -/
theorem dualTransportFunctional_perturbation_eq (c L T ε : ℝ) {u₀ u_l : ℝ → ℝ}
    {lam δlam : ℝ → ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Set.uIcc 0 L)) (hu_l : ContinuousOn u_l (Set.uIcc 0 T))
    (hlam : ContDiff ℝ 1 (Function.uncurry lam)) (hδ : ContDiff ℝ 1 (Function.uncurry δlam)) :
    dualTransportFunctional c L T u₀ u_l (fun x t ↦ lam x t + ε * δlam x t) =
      dualTransportFunctional c L T u₀ u_l lam +
        ε * dualTransportWeakResidual c L T u₀ u_l lam δlam -
        (ε ^ 2 / 2) * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (partialT δlam x t + c * partialX δlam x t) ^ 2 := by
  have hc0 : Continuous (Function.uncurry fun x t ↦
      (partialT lam x t + c * partialX lam x t) ^ 2) := (continuous_uncurry_dirDeriv c hlam).pow 2
  have hc2 : Continuous (Function.uncurry fun x t ↦
      (partialT δlam x t + c * partialX δlam x t) ^ 2) := (continuous_uncurry_dirDeriv c hδ).pow 2
  have hc1 : Continuous (Function.uncurry fun x t ↦
      2 * ε * ((partialT δlam x t + c * partialX δlam x t) *
        (partialT lam x t + c * partialX lam x t))) :=
    continuous_const.mul
      ((continuous_uncurry_dirDeriv c hδ).mul (continuous_uncurry_dirDeriv c hlam))
  have hce2 : Continuous (Function.uncurry fun x t ↦
      ε ^ 2 * (partialT δlam x t + c * partialX δlam x t) ^ 2) := continuous_const.mul hc2
  have hpt : ∀ x t,
      (partialT (fun y s ↦ lam y s + ε * δlam y s) x t +
          c * partialX (fun y s ↦ lam y s + ε * δlam y s) x t) ^ 2 =
      (partialT lam x t + c * partialX lam x t) ^ 2 +
        2 * ε * ((partialT δlam x t + c * partialX δlam x t) *
          (partialT lam x t + c * partialX lam x t)) +
        ε ^ 2 * (partialT δlam x t + c * partialX δlam x t) ^ 2 := fun x t ↦ by
    rw [partialT_add (differentiableAt_partialT_arg hlam x t)
      ((differentiableAt_partialT_arg hδ x t).const_mul ε),
      partialX_add (differentiableAt_partialX_arg hlam x t)
      ((differentiableAt_partialX_arg hδ x t).const_mul ε),
      partialT_const_mul, partialX_const_mul]
    ring
  have hbulk : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT (fun y s ↦ lam y s + ε * δlam y s) x t +
          c * partialX (fun y s ↦ lam y s + ε * δlam y s) x t) ^ 2) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, (partialT lam x t + c * partialX lam x t) ^ 2) +
      2 * ε * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT δlam x t + c * partialX δlam x t) *
          (partialT lam x t + c * partialX lam x t)) +
      ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT δlam x t + c * partialX δlam x t) ^ 2) := by
    have hi0 := intervalIntegrable_intX L 0 T hc0
    have hi1 := intervalIntegrable_intX L 0 T hc1
    have hi2 := intervalIntegrable_intX L 0 T hce2
    have hsplit : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (partialT (fun y s ↦ lam y s + ε * δlam y s) x t +
            c * partialX (fun y s ↦ lam y s + ε * δlam y s) x t) ^ 2) =
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, (partialT lam x t + c * partialX lam x t) ^ 2) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          2 * ε * ((partialT δlam x t + c * partialX δlam x t) *
            (partialT lam x t + c * partialX lam x t))) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          ε ^ 2 * (partialT δlam x t + c * partialX δlam x t) ^ 2) := by
      rw [← intervalIntegral.integral_add hi0 hi1,
        ← intervalIntegral.integral_add (hi0.add hi1) hi2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hx0 := intervalIntegrable_sliceX 0 L t hc0
      have hx1 := intervalIntegrable_sliceX 0 L t hc1
      have hx2 := intervalIntegrable_sliceX 0 L t hce2
      rw [← intervalIntegral.integral_add hx0 hx1,
        ← intervalIntegral.integral_add (hx0.add hx1) hx2]
      exact intervalIntegral.integral_congr fun x _ ↦ hpt x t
    rw [hsplit, ← intervalIntegral.integral_const_mul (2 * ε),
      ← intervalIntegral.integral_const_mul (ε ^ 2)]
    congr 1
    · congr 1
      exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_const_mul _ _
    · exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  have hb0 := bdry_perturbation_1d 0 L ε (g := fun x ↦ lam x 0) (δg := fun x ↦ δlam x 0) hu₀
    (hlam.continuous.comp (continuous_id.prodMk continuous_const))
    (hδ.continuous.comp (continuous_id.prodMk continuous_const))
  have hbl := bdry_perturbation_1d 0 T ε (w := fun t ↦ c * u_l t) (g := fun t ↦ lam 0 t)
    (δg := fun t ↦ δlam 0 t) (continuousOn_const.mul hu_l)
    (hlam.continuous.comp (continuous_const.prodMk continuous_id))
    (hδ.continuous.comp (continuous_const.prodMk continuous_id))
  have hcomb := combine_transport_bulk c L T hlam hδ
  simp only [dualTransportFunctional_apply, dualTransportWeakResidual_apply]
  rw [hbulk, hb0, hbl, hcomb]
  ring

/-- Exact Gâteaux first variation of `dualTransportFunctional` at `lam` in direction `δlam`. -/
theorem hasDerivAt_dualTransportFunctional (c L T : ℝ) {u₀ u_l : ℝ → ℝ}
    {lam δlam : ℝ → ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Set.uIcc 0 L)) (hu_l : ContinuousOn u_l (Set.uIcc 0 T))
    (hlam : ContDiff ℝ 1 (Function.uncurry lam)) (hδ : ContDiff ℝ 1 (Function.uncurry δlam)) :
    HasDerivAt
      (fun ε ↦ dualTransportFunctional c L T u₀ u_l (fun x t ↦ lam x t + ε * δlam x t))
      (dualTransportWeakResidual c L T u₀ u_l lam δlam) 0 := by
  let S0 := dualTransportFunctional c L T u₀ u_l lam
  let R := dualTransportWeakResidual c L T u₀ u_l lam δlam
  let Q := ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    (partialT δlam x t + c * partialX δlam x t) ^ 2
  have hfn : (fun ε ↦ dualTransportFunctional c L T u₀ u_l (fun x t ↦ lam x t + ε * δlam x t)) =
      fun ε ↦ S0 + ε * R - (ε ^ 2 / 2) * Q :=
    funext fun ε ↦ dualTransportFunctional_perturbation_eq c L T ε hu₀ hu_l hlam hδ
  rw [hfn]
  have hd : HasDerivAt (fun ε : ℝ ↦ S0 + ε * R - ((ε ^ 2) / 2) * Q)
      (0 + 1 * R - (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) / 2) * Q) 0 :=
    ((hasDerivAt_const 0 S0).add ((hasDerivAt_id 0).mul_const R)).sub
      (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const Q)
  dsimp only [R]
  exact hd.congr_deriv (by ring)

/-- Concavity global maximizer optimality for `dualTransportFunctional`: whenever `0 ≤ L`, `0 ≤ T`,
and `dualTransportWeakResidual c L T u₀ u_l lam δlam = 0`, the perturbed action at `lam + δlam`
never exceeds `dualTransportFunctional c L T u₀ u_l lam`. -/
theorem dualTransportFunctional_le_of_weakResidual_eq_zero {c L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    {u₀ u_l : ℝ → ℝ} {lam δlam : ℝ → ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Set.uIcc 0 L)) (hu_l : ContinuousOn u_l (Set.uIcc 0 T))
    (hlam : ContDiff ℝ 1 (Function.uncurry lam)) (hδ : ContDiff ℝ 1 (Function.uncurry δlam))
    (hres : dualTransportWeakResidual c L T u₀ u_l lam δlam = 0) :
    dualTransportFunctional c L T u₀ u_l (fun x t ↦ lam x t + δlam x t) ≤
      dualTransportFunctional c L T u₀ u_l lam := by
  have heq : (fun x t ↦ lam x t + δlam x t) = fun x t ↦ lam x t + 1 * δlam x t := by
    ext x t; ring
  rw [heq, dualTransportFunctional_perturbation_eq c L T 1 hu₀ hu_l hlam hδ, hres, mul_zero,
    add_zero]
  have hQ : 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (partialT δlam x t + c * partialX δlam x t) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦
      intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _
  linarith

/-- Classical solution consistency: if `lam` is a $C^2$ solution of `IsDualTransportSolution c L T`
matching the primal initial datum `u₀` at `t = 0` and inflow datum `u_l` at `x = 0`, then
`dualTransportWeakResidual` vanishes against every $C^1$ test variation `δlam` satisfying the
homogeneous dual boundary conditions `δlam(x, T) = 0` on `[0, L]` and `δlam(L, t) = 0` on
`[0, T]`. -/
theorem dualTransportWeakResidual_eq_zero_of_solution {c L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u₀ u_l : ℝ → ℝ} {lam δlam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam))
    (hsol : IsDualTransportSolution c L T lam)
    (hu₀ : ∀ x ∈ Set.Icc 0 L, transportDtP c lam x 0 = u₀ x)
    (hu_l : ∀ t ∈ Set.Icc 0 T, transportDtP c lam 0 t = u_l t)
    (hδ : ContDiff ℝ 1 (Function.uncurry δlam))
    (hδ_top : ∀ x ∈ Set.Icc 0 L, δlam x T = 0)
    (hδ_right : ∀ t ∈ Set.Icc 0 T, δlam L t = 0) :
    dualTransportWeakResidual c L T u₀ u_l lam δlam = 0 := by
  have hlam1 : ContDiff ℝ 1 (Function.uncurry lam) := hlam.of_le (by norm_num)
  have hweak := dualTransportUnconstrainedWeakIdentity hL hT hlam hsol hδ
  have hcomb := combine_transport_bulk c L T hlam1 hδ
  have hb_tb : (∫ x in (0 : ℝ)..L,
        (δlam x T * transportDtP c lam x T - δlam x 0 * transportDtP c lam x 0)) =
      -(∫ x in (0 : ℝ)..L, u₀ x * δlam x 0) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL.le] at hx
    rw [hδ_top x hx, hu₀ x hx]; ring
  have hb_lr : (∫ t in (0 : ℝ)..T,
        (δlam L t * (c * transportDtP c lam L t) -
          δlam 0 t * (c * transportDtP c lam 0 t))) =
      -(∫ t in (0 : ℝ)..T, c * u_l t * δlam 0 t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [hδ_right t ht, hu_l t ht]; ring
  rw [dualTransportWeakResidual_apply]
  linarith

private theorem exists_smooth_left_cutoff {w : ℝ} (hw : 0 < w) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ χ 0 = 1 ∧ χ w = 0 := by
  refine ⟨fun s ↦ TauCeti.smoothEndpointCutoff (w - 0) 1 (s - 0),
    (TauCeti.contDiff_smoothEndpointCutoff (w - 0) 1 (n := (⊤ : ℕ∞))).comp
      (contDiff_id.sub contDiff_const),
    (TauCeti.hasCompactSupport_smoothEndpointCutoff (w - 0) 1).comp_homeomorph
      (Homeomorph.subRight 0),
    by simp [TauCeti.smoothEndpointCutoff_zero],
    TauCeti.smoothEndpointCutoff_eq_zero_of_le_abs (by linarith) ?_⟩
  rw [div_one, abs_of_pos (by linarith)]

private theorem bdry_sub_1d {a b : ℝ} (hab : a ≤ b) {f u δ : ℝ → ℝ}
    (hf : Continuous f) (hu : ContinuousOn u (Set.Icc a b)) (hδ : Continuous δ) :
    (∫ s in a..b, (f s - u s) * δ s) = (∫ s in a..b, f s * δ s) - ∫ s in a..b, u s * δ s := by
  have hi1 : IntervalIntegrable (fun s ↦ f s * δ s) MeasureTheory.volume a b :=
    (hf.mul hδ).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun s ↦ u s * δ s) MeasureTheory.volume a b :=
    (hu.mul hδ.continuousOn).intervalIntegrable_of_Icc hab
  rw [show (fun s ↦ (f s - u s) * δ s) = fun s ↦ f s * δ s - u s * δ s by ext s; ring,
    intervalIntegral.integral_sub hi1 hi2]

/-- Variational weak-to-strong primal recovery theorem: if `0 < c`, `0 < L`, `0 < T`, `lam` is
$C^2$, `u₀` is continuous on `[0, L]`, `u_l` is continuous on `[0, T]`, and
`dualTransportWeakResidual c L T u₀ u_l lam δlam = 0` holds for every smooth compactly supported
test field `δlam` vanishing on the terminal boundary `t = T` and outflow boundary `x = L`, then
`lam` solves `IsDualTransportSolution c L T lam`, `transportDtP c lam` solves
`IsPrimalTransportSolution c L T (transportDtP c lam)`, and `transportDtP c lam` recovers `u₀` on
`[0, L] × {0}` and `u_l` on `{0} × [0, T]`. -/
theorem primal_recovery_of_dualTransportWeakResidual_eq_zero {c L T : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hT : 0 < T) {u₀ u_l : ℝ → ℝ} {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam))
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 L)) (hu_l : ContinuousOn u_l (Set.Icc 0 T))
    (hweak : ∀ δlam : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δlam) → HasCompactSupport (Function.uncurry δlam) →
      (∀ x ∈ Set.Icc 0 L, δlam x T = 0) → (∀ t ∈ Set.Icc 0 T, δlam L t = 0) →
      dualTransportWeakResidual c L T u₀ u_l lam δlam = 0) :
    IsDualTransportSolution c L T lam ∧
      IsPrimalTransportSolution c L T (transportDtP c lam) ∧
      (∀ x ∈ Set.Icc 0 L, transportDtP c lam x 0 = u₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, transportDtP c lam 0 t = u_l t) := by
  have hlam1 : ContDiff ℝ 1 (Function.uncurry lam) := hlam.of_le (by norm_num)
  have hid : ∀ δlam : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δlam) → HasCompactSupport (Function.uncurry δlam) →
      (∀ x ∈ Set.Icc 0 L, δlam x T = 0) → (∀ t ∈ Set.Icc 0 T, δlam L t = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t) * δlam x t) +
      (∫ x in (0 : ℝ)..L, (transportDtP c lam x 0 - u₀ x) * δlam x 0) +
      (∫ t in (0 : ℝ)..T, (c * (transportDtP c lam 0 t - u_l t)) * δlam 0 t) = 0 := by
    intro δlam hδ hδ_s hδ_T hδ_L
    have hδ1 : ContDiff ℝ 1 (Function.uncurry δlam) :=
      hδ.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hw := hweak δlam hδ hδ_s hδ_T hδ_L
    have hcomb := combine_transport_bulk c L T hlam1 hδ1
    have hibp := transport_bulk_ibp c L T hlam hδ1
    simp only [transportDtP_apply] at hibp
    have hbtb : (∫ x in (0 : ℝ)..L,
          (δlam x T * (partialT lam x T + c * partialX lam x T) -
            δlam x 0 * (partialT lam x 0 + c * partialX lam x 0))) =
        -(∫ x in (0 : ℝ)..L, transportDtP c lam x 0 * δlam x 0) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hx; rw [hδ_T x hx, transportDtP_apply]; ring
    have hblr : (∫ t in (0 : ℝ)..T,
          (δlam L t * (c * (partialT lam L t + c * partialX lam L t)) -
            δlam 0 t * (c * (partialT lam 0 t + c * partialX lam 0 t)))) =
        -(∫ t in (0 : ℝ)..T, (c * transportDtP c lam 0 t) * δlam 0 t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht; rw [hδ_L t ht, transportDtP_apply]; ring
    have hd0 := bdry_sub_1d hL.le (f := fun x ↦ transportDtP c lam x 0) (δ := fun x ↦ δlam x 0)
      ((continuous_uncurry_transportDtP c hlam1).comp (continuous_id.prodMk continuous_const)) hu₀
      (hδ.continuous.comp (continuous_id.prodMk continuous_const))
    have hdl : (∫ t in (0 : ℝ)..T, (c * (transportDtP c lam 0 t - u_l t)) * δlam 0 t) =
        (∫ t in (0 : ℝ)..T, (c * transportDtP c lam 0 t) * δlam 0 t) -
          ∫ t in (0 : ℝ)..T, c * u_l t * δlam 0 t := by
      rw [show (fun t ↦ (c * (transportDtP c lam 0 t - u_l t)) * δlam 0 t) =
          fun t ↦ (c * transportDtP c lam 0 t - c * u_l t) * δlam 0 t by ext t; ring]
      exact bdry_sub_1d hT.le (continuous_const.mul ((continuous_uncurry_transportDtP c hlam1).comp
        (continuous_const.prodMk continuous_id))) (continuousOn_const.mul hu_l)
        (hδ.continuous.comp (continuous_const.prodMk continuous_id))
    simp only [dualTransportWeakResidual_apply] at hw
    linarith [hw, hcomb, hibp, hbtb, hblr, hd0, hdl]
  let G : ℝ → ℝ → ℝ := fun x t ↦
    partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t
  have hG_cont : Continuous (Function.uncurry G) :=
    ((continuous_uncurry_partialTT hlam).add
      (continuous_const.mul (continuous_uncurry_partialTX hlam))).add
      (continuous_const.mul (continuous_uncurry_partialXX hlam))
  have hpde_Icc : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, G x t = 0 := by
    refine TauCeti.eq_zero_on_prod_Icc_of_iterated_intervalIntegral_mul_smooth_tsupport_eq_zero
      hT hL (hG_cont.comp continuous_swap).continuousOn fun φ hφ hφ_s hφ_t ↦ ?_
    let δlam : ℝ → ℝ → ℝ := fun x t ↦ φ (t, x)
    have hδ_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δlam) :=
      hφ.comp (contDiff_snd.prodMk contDiff_fst)
    have hδ_s : HasCompactSupport (Function.uncurry δlam) :=
      hφ_s.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
    have hT0 : ∀ x, δlam x T = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ lt_irrefl T (hφ_t hm).1.2
    have hL0 : ∀ t, δlam L t = 0 := fun t ↦
      image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ lt_irrefl L (hφ_t hm).2.2
    have h0x : ∀ x, δlam x 0 = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ lt_irrefl 0 (hφ_t hm).1.1
    have h0t : ∀ t, δlam 0 t = 0 := fun t ↦
      image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ lt_irrefl 0 (hφ_t hm).2.1
    have h := hid δlam hδ_cd hδ_s (fun x _ ↦ hT0 x) (fun t _ ↦ hL0 t)
    simpa [h0x, h0t, G, δlam] using h
  have hsol : IsDualTransportSolution c L T lam :=
    (isDualTransportSolution_iff c L T lam).mpr fun x hx t ht ↦
      hpde_Icc t (Set.Ioo_subset_Icc_self ht) x (Set.Ioo_subset_Icc_self hx)
  have hprimal := (isDualTransportSolution_iff_isPrimalTransportSolution c L T hlam).mp hsol
  have hbulk_zero : ∀ δlam : ℝ → ℝ → ℝ,
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G x t * δlam x t) = 0 := fun δlam ↦ by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hT.le] at ht
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hL.le] at hx
    rw [hpde_Icc t ht x hx, zero_mul]
  have hprod_supp : ∀ {φ ψ : ℝ → ℝ}, HasCompactSupport φ → HasCompactSupport ψ →
      HasCompactSupport (Function.uncurry fun x t ↦ φ x * ψ t) := fun hφ_s hψ_s ↦
    HasCompactSupport.of_support_subset_isCompact (hφ_s.isCompact.prod hψ_s.isCompact)
      fun _ hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
        subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  have hu₀_rec : ∀ x ∈ Set.Icc 0 L, transportDtP c lam x 0 = u₀ x := by
    have hcont : ContinuousOn (fun x ↦ transportDtP c lam x 0 - u₀ x) (Set.Icc 0 L) :=
      ((continuous_uncurry_transportDtP c hlam1).comp
        (continuous_id.prodMk continuous_const)).continuousOn.sub hu₀
    have hzero : ∀ x ∈ Set.Icc 0 L, transportDtP c lam x 0 - u₀ x = 0 := by
      refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hL hcont
        fun φ hφ hφ_s hφ_t ↦ ?_
      have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hφ_t hm).1
      have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl L (hφ_t hm).2
      obtain ⟨χ, hχ, hχ_s, hχ0, hχT⟩ := exists_smooth_left_cutoff hT
      have h := hid (fun x t ↦ φ x * χ t) ((hφ.comp contDiff_fst).mul (hχ.comp contDiff_snd))
        (hprod_supp hφ_s hχ_s) (fun _ _ ↦ by rw [hχT, mul_zero])
        (fun _ _ ↦ by rw [hφL, zero_mul])
      rw [hbulk_zero, zero_add] at h
      simpa [hφ0, hχ0] using h
    exact fun x hx ↦ sub_eq_zero.mp (hzero x hx)
  have hu_l_rec : ∀ t ∈ Set.Icc 0 T, transportDtP c lam 0 t = u_l t := by
    have hcont : ContinuousOn (fun t ↦ c * (transportDtP c lam 0 t - u_l t)) (Set.Icc 0 T) :=
      continuousOn_const.mul (((continuous_uncurry_transportDtP c hlam1).comp
        (continuous_const.prodMk continuous_id)).continuousOn.sub hu_l)
    have hzero : ∀ t ∈ Set.Icc 0 T, c * (transportDtP c lam 0 t - u_l t) = 0 := by
      refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hT hcont
        fun ψ hψ hψ_s hψ_t ↦ ?_
      have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hψ_t hm).1
      have hψT : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hψ_t hm).2
      obtain ⟨χ, hχ, hχ_s, hχ0, hχL⟩ := exists_smooth_left_cutoff hL
      have h := hid (fun x t ↦ χ x * ψ t) ((hχ.comp contDiff_fst).mul (hψ.comp contDiff_snd))
        (hprod_supp hχ_s hψ_s) (fun _ _ ↦ by rw [hψT, mul_zero])
        (fun _ _ ↦ by rw [hχL, zero_mul])
      rw [hbulk_zero, zero_add] at h
      simpa [hψ0, hχ0] using h
    exact fun t ht ↦ sub_eq_zero.mp ((mul_eq_zero.mp (hzero t ht)).resolve_left hc.ne')
  exact ⟨hsol, hprimal, hu₀_rec, hu_l_rec⟩

/-- Benchmark counterexample on $c = 1 / 4$, $L = 2$, $T = 1$ (Subsection 5.2.1 parameters)
witnessing the boundary-term discrepancies in `paperTransportWeakResidual` and
`unweightedTransportWeakResidual`: $\lambda(x, t) = -(1 - t) w(x - t / 4)$ with
$w = \mathrm{smoothSubintervalBump}(-1 / 4, 1 / 4)$ agrees with `characteristicDualTransport`,
satisfies homogeneous dual BCs, solves `IsDualTransportSolution (1 / 4) 2 1` with exact DtP data,
and annihilates `dualTransportWeakResidual`, yet `paperTransportWeakResidual` at $\delta\lambda = 0$
and `unweightedTransportWeakResidual` at $\delta\lambda_{\mathrm{poly}}(x, t) = (2 - x)(1 - t)$
are both nonzero. -/
theorem paperTransportWeakResidual_counterexample :
    let w : ℝ → ℝ := TauCeti.smoothSubintervalBump (-1 / 4) (1 / 4)
    let lam : ℝ → ℝ → ℝ := fun x t ↦ -(1 - t) * w (x - (1 / 4) * t)
    let u₀ : ℝ → ℝ := w
    let u_l : ℝ → ℝ := fun t ↦ w (-(1 / 4) * t)
    let δlam_poly : ℝ → ℝ → ℝ := fun x t ↦ (2 - x) * (1 - t)
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry lam) ∧ ContDiff ℝ (⊤ : ℕ∞) u₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) u_l ∧ u₀ 0 = u_l 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lam x t = characteristicDualTransport (1 / 4) 2 1 w 0 0 x t) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 2, lam x 1 = 0) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lam 2 t = 0) ∧
      IsDualTransportSolution (1 / 4) 2 1 lam ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 2, transportDtP (1 / 4) lam x 0 = u₀ x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, transportDtP (1 / 4) lam 0 t = u_l t) ∧
      (∀ δlam : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry δlam) →
        (∀ x ∈ Set.Icc (0 : ℝ) 2, δlam x 1 = 0) → (∀ t ∈ Set.Icc (0 : ℝ) 1, δlam 2 t = 0) →
        dualTransportWeakResidual (1 / 4) 2 1 u₀ u_l lam δlam = 0) ∧
      paperTransportWeakResidual (1 / 4) 2 1 u₀ u_l lam 0 ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δlam_poly) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 2, δlam_poly x 1 = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, δlam_poly 2 t = 0) ∧
      unweightedTransportWeakResidual (1 / 4) 2 1 u₀ u_l lam δlam_poly ≠ 0 := by
  intro w lam u₀ u_l δlam_poly
  have hab : (-1 / 4 : ℝ) < 1 / 4 := by norm_num
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := TauCeti.contDiff_smoothSubintervalBump (-1 / 4) (1 / 4)
  have hw_diff : Differentiable ℝ w :=
    (hw.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero
  have hw0 : w 0 = 1 := by
    dsimp only [w]; convert TauCeti.smoothSubintervalBump_midpoint (-1 / 4) (1 / 4) using 2; ring
  have hlam_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry lam) :=
    (contDiff_const.sub contDiff_snd).neg.mul
      (hw.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd)))
  have hlam2 : ContDiff ℝ 2 (Function.uncurry lam) :=
    hlam_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hu_l_cd : ContDiff ℝ (⊤ : ℕ∞) u_l := hw.comp (contDiff_const.mul contDiff_id)
  have hcompat : u₀ 0 = u_l 0 := by simp [u₀, u_l]
  have hchar : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      lam x t = characteristicDualTransport (1 / 4) 2 1 w 0 0 x t := fun x _ t ht ↦ by
    rw [characteristicDualTransport_def]
    split_ifs with hle
    · dsimp only [lam, Pi.zero_apply]; ring
    · have hwz : w (x - (1 / 4) * t) = 0 :=
        TauCeti.smoothSubintervalBump_eq_zero_of_notMem_Ioo hab fun hm ↦ by linarith [hm.2, ht.1]
      dsimp only [lam, Pi.zero_apply]; rw [hwz]; ring
  have hbc_top : ∀ x ∈ Set.Icc (0 : ℝ) 2, lam x 1 = 0 := fun x _ ↦ by simp [lam]
  have hbc_right : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam 2 t = 0 := fun t ht ↦ by
    have hwz : w (2 - (1 / 4) * t) = 0 :=
      TauCeti.smoothSubintervalBump_eq_zero_of_notMem_Ioo hab fun hm ↦ by linarith [hm.2, ht.2]
    dsimp only [lam]; rw [hwz, mul_zero]
  have hdtp_eq : ∀ x t : ℝ, transportDtP (1 / 4) lam x t = w (x - (1 / 4) * t) := fun x t ↦ by
    have hdx : HasDerivAt (fun x' ↦ lam x' t)
        (-(1 - t) * (deriv w (x - (1 / 4) * t) * (1 - 0))) x :=
      ((hw_diff (x - (1 / 4) * t)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub (hasDerivAt_const x ((1 / 4) * t)))).const_mul (-(1 - t))
    have hdt : HasDerivAt (fun t' ↦ lam x t') (-(0 - 1) * w (x - (1 / 4) * t) +
        -(1 - t) * (deriv w (x - (1 / 4) * t) * (0 - (1 / 4) * 1))) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).neg).mul
        ((hw_diff (x - (1 / 4) * t)).hasDerivAt.comp t
          ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul (1 / 4))))
    rw [transportDtP_apply, partialT_eq_of_hasDerivAt hdt, partialX_eq_of_hasDerivAt hdx]; ring
  have hprimal : IsPrimalTransportSolution (1 / 4) 2 1 (transportDtP (1 / 4) lam) := by
    rw [show transportDtP (1 / 4) lam = fun x t ↦ w (x - (1 / 4) * t) from
      funext fun x ↦ funext fun t ↦ hdtp_eq x t, isPrimalTransportSolution_iff]
    intro x _ t _
    have hdx : HasDerivAt (fun x' ↦ w (x' - (1 / 4) * t)) (deriv w (x - (1 / 4) * t) * (1 - 0)) x :=
      (hw_diff (x - (1 / 4) * t)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub (hasDerivAt_const x ((1 / 4) * t)))
    have hdt : HasDerivAt (fun t' ↦ w (x - (1 / 4) * t'))
        (deriv w (x - (1 / 4) * t) * (0 - (1 / 4) * 1)) t :=
      (hw_diff (x - (1 / 4) * t)).hasDerivAt.comp t
        ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul (1 / 4)))
    rw [partialT_eq_of_hasDerivAt hdt, partialX_eq_of_hasDerivAt hdx]; ring
  have hdual_sol : IsDualTransportSolution (1 / 4) 2 1 lam :=
    (isDualTransportSolution_iff_isPrimalTransportSolution (1 / 4) 2 1 hlam2).mpr hprimal
  have hdtp_init : ∀ x ∈ Set.Icc (0 : ℝ) 2, transportDtP (1 / 4) lam x 0 = u₀ x := fun x _ ↦ by
    rw [hdtp_eq]; simp [u₀]
  have hdtp_inflow : ∀ t ∈ Set.Icc (0 : ℝ) 1, transportDtP (1 / 4) lam 0 t = u_l t := fun t _ ↦ by
    rw [hdtp_eq]; simp [u_l]
  have hdual_res : ∀ δlam : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry δlam) →
      (∀ x ∈ Set.Icc (0 : ℝ) 2, δlam x 1 = 0) → (∀ t ∈ Set.Icc (0 : ℝ) 1, δlam 2 t = 0) →
      dualTransportWeakResidual (1 / 4) 2 1 u₀ u_l lam δlam = 0 := fun _ hδ htop hright ↦
    dualTransportWeakResidual_eq_zero_of_solution (by norm_num) (by norm_num) hlam2 hdual_sol
      hdtp_init hdtp_inflow hδ htop hright
  have hpaper_ne : paperTransportWeakResidual (1 / 4) 2 1 u₀ u_l lam 0 ≠ 0 := by
    have h0_eval : paperTransportWeakResidual (1 / 4) 2 1 u₀ u_l lam 0 =
        (∫ t in (0 : ℝ)..1, (1 - t) * (u_l t) ^ 2) + ∫ x in (0 : ℝ)..2, (w x) ^ 2 := by
      have hpT : ∀ x t, partialT (0 : ℝ → ℝ → ℝ) x t = 0 := partialT_const (fun _ ↦ 0)
      have hpX : ∀ x t, partialX (0 : ℝ → ℝ → ℝ) x t = 0 := partialX_const (fun _ ↦ 0)
      simp only [paperTransportWeakResidual_apply, hpT, hpX, zero_mul, mul_zero,
        intervalIntegral.integral_zero, neg_zero, sub_zero]
      have ht_eq : -(∫ t in (0 : ℝ)..1, lam 0 t * u_l t) =
          ∫ t in (0 : ℝ)..1, (1 - t) * (u_l t) ^ 2 := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have harg : w (0 - (1 / 4) * t) = u_l t := by dsimp only [u_l]; congr 1; ring
        dsimp only [lam]; rw [harg]; ring
      have hx_eq : (∫ x in (0 : ℝ)..2, lam x 0 * u₀ x) = -(∫ x in (0 : ℝ)..2, (w x) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have harg : w (x - (1 / 4) * 0) = w x := by congr 1; ring
        dsimp only [lam, u₀]; rw [harg]; ring
      linarith
    have hint1_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (u_l t) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        mul_nonneg (by linarith [ht.2]) (sq_nonneg _)
    have hint2_pos : 0 < ∫ x in (0 : ℝ)..2, (w x) ^ 2 :=
      intervalIntegral.integral_pos (by norm_num) (hw.continuous.pow 2).continuousOn
        (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, by norm_num⟩, by rw [hw0]; norm_num⟩
    linarith
  have hpoly_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δlam_poly) :=
    (contDiff_const.sub contDiff_fst).mul (contDiff_const.sub contDiff_snd)
  have hpoly_top : ∀ x ∈ Set.Icc (0 : ℝ) 2, δlam_poly x 1 = 0 := fun x _ ↦ by simp [δlam_poly]
  have hpoly_right : ∀ t ∈ Set.Icc (0 : ℝ) 1, δlam_poly 2 t = 0 := fun t _ ↦ by simp [δlam_poly]
  have hunw_ne : unweightedTransportWeakResidual (1 / 4) 2 1 u₀ u_l lam δlam_poly ≠ 0 := by
    have hzero := hdual_res δlam_poly
      (hpoly_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))) hpoly_top hpoly_right
    have hdiff := unweightedTransportWeakResidual_sub_dualTransportWeakResidual
      (1 / 4) 2 1 u₀ u_l lam δlam_poly
    have hint_pos : 0 < ∫ t in (0 : ℝ)..1, u_l t * δlam_poly 0 t :=
      intervalIntegral.integral_pos (by norm_num)
        (hu_l_cd.continuous.mul
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
        (fun t ht ↦ mul_nonneg (TauCeti.smoothSubintervalBump_nonneg (-1 / 4) (1 / 4) _)
          (by dsimp [δlam_poly]; linarith [ht.2]))
        ⟨0, ⟨le_rfl, by norm_num⟩, by dsimp [u_l, δlam_poly]; simp [hw0]⟩
    linarith
  exact ⟨hlam_cd, hw, hu_l_cd, hcompat, hchar, hbc_top, hbc_right, hdual_sol, hdtp_init,
    hdtp_inflow, hdual_res, hpaper_ne, hpoly_cd, hpoly_top, hpoly_right, hunw_ne⟩

/-! ### Subsection 5.2: Space-Time Galerkin Finite Element System -/

/-- Space-time Galerkin finite element stiffness matrix
$K^{AB} = -\int_0^T \int_0^L (\partial_t N^A + c \partial_x N^A)
(\partial_t N^B + c \partial_x N^B)\,dx\,dt$ for the dual linear transport equation. -/
def transportStiffK {n : ℕ} (c L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) : ℝ :=
  -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    (partialT (N A) x t + c * partialX (N A) x t) *
      (partialT (N B) x t + c * partialX (N B) x t))

/-- Definitional unfolding of `transportStiffK`. -/
theorem transportStiffK_def {n : ℕ} (c L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    transportStiffK c L T N A B =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT (N A) x t + c * partialX (N A) x t) *
          (partialT (N B) x t + c * partialX (N B) x t)) := by rfl

/-- Evaluation formula for `transportStiffK`. -/
@[simp, grind =]
theorem transportStiffK_apply {n : ℕ} (c L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    transportStiffK c L T N A B =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT (N A) x t + c * partialX (N A) x t) *
          (partialT (N B) x t + c * partialX (N B) x t)) := by rfl

/-- Equivalence of `transportStiffK` with the two-term integrand printed in Subsection 5.2. -/
theorem transportStiffK_eq_two_term {n : ℕ} (c L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    transportStiffK c L T N A B =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT (N A) x t * (partialT (N B) x t + c * partialX (N B) x t) +
          c * partialX (N A) x t * (partialT (N B) x t + c * partialX (N B) x t))) := by
  rw [transportStiffK_apply]
  congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Literal discrete load vector $R^A = \int_0^T N^A(0, t) u_l(t)\,dt +
\int_0^L N^A(x, 0) u_0(x)\,dx$ printed in Subsection 5.2 (without the wave-speed factor `c` on the
inflow integral). -/
def paperTransportLoadR {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (u₀ u_l : ℝ → ℝ)
    (A : Fin n) : ℝ :=
  (∫ t in (0 : ℝ)..T, N A 0 t * u_l t) + (∫ x in (0 : ℝ)..L, N A x 0 * u₀ x)

/-- Definitional unfolding of `paperTransportLoadR`. -/
theorem paperTransportLoadR_def {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (u₀ u_l : ℝ → ℝ)
    (A : Fin n) :
    paperTransportLoadR L T N u₀ u_l A =
      (∫ t in (0 : ℝ)..T, N A 0 t * u_l t) + (∫ x in (0 : ℝ)..L, N A x 0 * u₀ x) := by rfl

/-- Evaluation formula for `paperTransportLoadR`. -/
@[simp, grind =]
theorem paperTransportLoadR_apply {n : ℕ} (L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (u₀ u_l : ℝ → ℝ)
    (A : Fin n) :
    paperTransportLoadR L T N u₀ u_l A =
      (∫ t in (0 : ℝ)..T, N A 0 t * u_l t) + (∫ x in (0 : ℝ)..L, N A x 0 * u₀ x) := by rfl

/-- Exact variational discrete load vector $R^A = \int_0^T N^A(0, t) (c u_l(t))\,dt +
\int_0^L N^A(x, 0) u_0(x)\,dx$ corresponding to `dualTransportWeakResidual`. -/
def transportLoadR {n : ℕ} (c L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (u₀ u_l : ℝ → ℝ)
    (A : Fin n) : ℝ :=
  (∫ t in (0 : ℝ)..T, N A 0 t * (c * u_l t)) + (∫ x in (0 : ℝ)..L, N A x 0 * u₀ x)

/-- Definitional unfolding of `transportLoadR`. -/
theorem transportLoadR_def {n : ℕ} (c L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (u₀ u_l : ℝ → ℝ)
    (A : Fin n) :
    transportLoadR c L T N u₀ u_l A =
      (∫ t in (0 : ℝ)..T, N A 0 t * (c * u_l t)) + (∫ x in (0 : ℝ)..L, N A x 0 * u₀ x) := by rfl

/-- Evaluation formula for `transportLoadR`. -/
@[simp, grind =]
theorem transportLoadR_apply {n : ℕ} (c L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (u₀ u_l : ℝ → ℝ)
    (A : Fin n) :
    transportLoadR c L T N u₀ u_l A =
      (∫ t in (0 : ℝ)..T, N A 0 t * (c * u_l t)) + (∫ x in (0 : ℝ)..L, N A x 0 * u₀ x) := by rfl

/-- Symmetry of the discrete transport stiffness matrix: $K^{AB} = K^{BA}$. -/
theorem transportStiffK_symm {n : ℕ} (c L T : ℝ) (N : Fin n → ℝ → ℝ → ℝ) (A B : Fin n) :
    transportStiffK c L T N A B = transportStiffK c L T N B A := by
  simp only [transportStiffK_apply]
  congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private theorem fe_transport_bulk_eq {n : ℕ} (c L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A))) (d δd : Fin n → ℝ) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT (feSpaceTimeField N δd) x t *
          (partialT (feSpaceTimeField N d) x t + c * partialX (feSpaceTimeField N d) x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        c * partialX (feSpaceTimeField N δd) x t *
          (partialT (feSpaceTimeField N d) x t + c * partialX (feSpaceTimeField N d) x t)) =
    ∑ A : Fin n, ∑ B : Fin n, δd A * transportStiffK c L T N A B * d B := by
  rw [combine_transport_bulk c L T (contDiff_feSpaceTimeField hN d)
    (contDiff_feSpaceTimeField hN δd)]
  let K : Fin n → Fin n → ℝ → ℝ → ℝ := fun A B x t ↦
    -(δd A * d B * ((partialT (N A) x t + c * partialX (N A) x t) *
      (partialT (N B) x t + c * partialX (N B) x t)))
  have hK_cont : ∀ A B, Continuous (Function.uncurry (K A B)) := fun A B ↦
    (continuous_const.mul ((continuous_uncurry_dirDeriv c (hN A)).mul
      (continuous_uncurry_dirDeriv c (hN B)))).neg
  have hK_sum_cont : ∀ A, Continuous (Function.uncurry fun x t ↦ ∑ B : Fin n, K A B x t) :=
    fun A ↦ continuous_finsetSum Finset.univ fun B _ ↦ hK_cont A B
  have hRHS : (∑ A : Fin n, ∑ B : Fin n, δd A * transportStiffK c L T N A B * d B) =
      ∑ A : Fin n, ∑ B : Fin n, ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, K A B x t := by
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    rw [transportStiffK_apply, show δd A * -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT (N A) x t + c * partialX (N A) x t) *
          (partialT (N B) x t + c * partialX (N B) x t)) * d B =
      -(δd A * d B) * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT (N A) x t + c * partialX (N A) x t) *
          (partialT (N B) x t + c * partialX (N B) x t) by ring,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [K]; ring
  have hswap : (∑ A : Fin n, ∑ B : Fin n, ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, K A B x t) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, ∑ A : Fin n, ∑ B : Fin n, K A B x t := by
    have hinner : ∀ A, (∑ B : Fin n, ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, K A B x t) =
        ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, ∑ B : Fin n, K A B x t := fun A ↦ by
      rw [← intervalIntegral.integral_finsetSum fun B _ ↦
        intervalIntegrable_intX L 0 T (hK_cont A B)]
      exact intervalIntegral.integral_congr fun t _ ↦ (intervalIntegral.integral_finsetSum
        fun B _ ↦ intervalIntegrable_sliceX 0 L t (hK_cont A B)).symm
    simp_rw [hinner]
    rw [← intervalIntegral.integral_finsetSum fun A _ ↦
      intervalIntegrable_intX L 0 T (hK_sum_cont A)]
    exact intervalIntegral.integral_congr fun t _ ↦ (intervalIntegral.integral_finsetSum
      fun A _ ↦ intervalIntegrable_sliceX 0 L t (hK_sum_cont A)).symm
  rw [hRHS, hswap, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [partialT_feSpaceTimeField hN δd x t, partialX_feSpaceTimeField hN δd x t,
    partialT_feSpaceTimeField hN d x t, partialX_feSpaceTimeField hN d x t]
  have hdir : ∀ e : Fin n → ℝ, (∑ A : Fin n, e A * partialT (N A) x t) +
      c * (∑ A : Fin n, e A * partialX (N A) x t) =
      ∑ A : Fin n, e A * (partialT (N A) x t + c * partialX (N A) x t) := fun e ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdir δd, hdir d, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun B _ ↦ by dsimp [K]; ring

/-- Quadratic-form identity for the discrete transport stiffness matrix `transportStiffK`. -/
theorem transportStiffK_quadratic_eq {n : ℕ} (c L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A))) (d : Fin n → ℝ) :
    (∑ A : Fin n, ∑ B : Fin n, d A * transportStiffK c L T N A B * d B) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT (feSpaceTimeField N d) x t + c * partialX (feSpaceTimeField N d) x t) ^ 2) := by
  have hd := contDiff_feSpaceTimeField hN d
  rw [← fe_transport_bulk_eq c L T hN d d, combine_transport_bulk c L T hd hd]
  congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ (sq _).symm

/-- Negative semidefiniteness of `transportStiffK` when `0 ≤ L` and `0 ≤ T`. -/
theorem transportStiffK_quadratic_nonpos {n : ℕ} {c L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    {N : Fin n → ℝ → ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A))) (d : Fin n → ℝ) :
    (∑ A : Fin n, ∑ B : Fin n, d A * transportStiffK c L T N A B * d B) ≤ 0 := by
  rw [transportStiffK_quadratic_eq c L T hN d, neg_nonpos]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦
    intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _

private theorem fe_bdry_trace_sum {n : ℕ} (a b : ℝ) {M : Fin n → ℝ → ℝ} {w : ℝ → ℝ}
    (hM : ∀ A, Continuous (M A)) (hw : ContinuousOn w (Set.uIcc a b)) (δd : Fin n → ℝ) :
    (∫ s in a..b, w s * ∑ A : Fin n, δd A * M A s) =
      ∑ A : Fin n, δd A * ∫ s in a..b, M A s * w s := by
  have hfun : (fun s ↦ w s * ∑ A : Fin n, δd A * M A s) =
      fun s ↦ ∑ A : Fin n, δd A * (M A s * w s) := by
    ext s; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum fun A _ ↦ ?_]
  · simp [intervalIntegral.integral_const_mul]
  · exact (continuousOn_const.mul ((hM A).continuousOn.mul hw)).intervalIntegrable

/-- Exact Galerkin weak-to-matrix expansion for `dualTransportWeakResidual` on finite element
subspaces `(feSpaceTimeField N d, feSpaceTimeField N δd)`. -/
theorem dualTransportWeakResidual_fe_eq {n : ℕ} (c L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    {u₀ u_l : ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (hu₀ : ContinuousOn u₀ (Set.uIcc 0 L)) (hu_l : ContinuousOn u_l (Set.uIcc 0 T))
    (d δd : Fin n → ℝ) :
    dualTransportWeakResidual c L T u₀ u_l (feSpaceTimeField N d) (feSpaceTimeField N δd) =
      ∑ A : Fin n, δd A *
        ((∑ B : Fin n, transportStiffK c L T N A B * d B) -
          transportLoadR c L T N u₀ u_l A) := by
  have hb0 := fe_bdry_trace_sum 0 L (M := fun A x ↦ N A x 0)
    (fun A ↦ (hN A).continuous.comp (continuous_id.prodMk continuous_const)) hu₀ δd
  have hbl := fe_bdry_trace_sum 0 T (M := fun A t ↦ N A 0 t) (w := fun t ↦ c * u_l t)
    (fun A ↦ (hN A).continuous.comp (continuous_const.prodMk continuous_id))
    (continuousOn_const.mul hu_l) δd
  have hk_sum : (∑ A : Fin n, ∑ B : Fin n, δd A * transportStiffK c L T N A B * d B) =
      ∑ A : Fin n, δd A * ∑ B : Fin n, transportStiffK c L T N A B * d B := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [dualTransportWeakResidual_apply, fe_transport_bulk_eq c L T hN d δd, hk_sum]
  simp only [feSpaceTimeField_apply]
  rw [hb0, hbl, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [transportLoadR_apply]; ring

/-- Exact Galerkin weak-to-matrix expansion for `unweightedTransportWeakResidual` on finite element
subspaces `(feSpaceTimeField N d, feSpaceTimeField N δd)`, matching `paperTransportLoadR`. -/
theorem unweightedTransportWeakResidual_fe_eq {n : ℕ} (c L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    {u₀ u_l : ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (hu₀ : ContinuousOn u₀ (Set.uIcc 0 L)) (hu_l : ContinuousOn u_l (Set.uIcc 0 T))
    (d δd : Fin n → ℝ) :
    unweightedTransportWeakResidual c L T u₀ u_l (feSpaceTimeField N d) (feSpaceTimeField N δd) =
      ∑ A : Fin n, δd A *
        ((∑ B : Fin n, transportStiffK c L T N A B * d B) -
          paperTransportLoadR L T N u₀ u_l A) := by
  have hdiff := unweightedTransportWeakResidual_sub_dualTransportWeakResidual c L T u₀ u_l
    (feSpaceTimeField N d) (feSpaceTimeField N δd)
  have hdual := dualTransportWeakResidual_fe_eq c L T hN hu₀ hu_l d δd
  have hbl := fe_bdry_trace_sum 0 T (M := fun A t ↦ N A 0 t)
    (fun A ↦ (hN A).continuous.comp (continuous_const.prodMk continuous_id)) hu_l δd
  have hload : ∀ A, transportLoadR c L T N u₀ u_l A =
      c * (∫ t in (0 : ℝ)..T, N A 0 t * u_l t) + ∫ x in (0 : ℝ)..L, N A x 0 * u₀ x := fun A ↦ by
    rw [transportLoadR_apply, ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have heq : unweightedTransportWeakResidual c L T u₀ u_l
        (feSpaceTimeField N d) (feSpaceTimeField N δd) =
      dualTransportWeakResidual c L T u₀ u_l (feSpaceTimeField N d) (feSpaceTimeField N δd) +
        (c - 1) * ∫ t in (0 : ℝ)..T, u_l t * ∑ A : Fin n, δd A * N A 0 t := by
    simp only [feSpaceTimeField_apply] at hdiff; linarith
  rw [heq, hdual, hbl, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [hload A, paperTransportLoadR_apply]; ring

private theorem nodal_pairing_eq_zero_iff {n : ℕ} (free : Set (Fin n)) (lhs rhs : Fin n → ℝ) :
    (∀ δd : Fin n → ℝ, (∀ A, A ∉ free → δd A = 0) →
      ∑ A : Fin n, δd A * (lhs A - rhs A) = 0) ↔
    ∀ A ∈ free, lhs A = rhs A := by
  classical
  refine ⟨fun h A hA ↦ ?_, fun h δd hδ ↦ Finset.sum_eq_zero fun A _ ↦ ?_⟩
  · have h0 := h (Pi.single A 1) fun B hB ↦ by simp [ne_of_mem_of_not_mem hA hB]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h0
    exact sub_eq_zero.mp h0
  · by_cases hA : A ∈ free
    · rw [h A hA, sub_self, mul_zero]
    · rw [hδ A hA, zero_mul]

/-- Equivalence between vanishing of `dualTransportWeakResidual` over all test nodal vectors `δd`
supported on `free : Set (Fin n)` and the finite element nodal system
`∑ B, transportStiffK c L T N A B * d B = transportLoadR c L T N u₀ u_l A` for all `A ∈ free`. -/
theorem dualTransportWeakResidual_fe_iff_nodal {n : ℕ} (c L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    {u₀ u_l : ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (hu₀ : ContinuousOn u₀ (Set.uIcc 0 L)) (hu_l : ContinuousOn u_l (Set.uIcc 0 T))
    (free : Set (Fin n)) (d : Fin n → ℝ) :
    (∀ δd : Fin n → ℝ, (∀ A, A ∉ free → δd A = 0) →
      dualTransportWeakResidual c L T u₀ u_l
        (feSpaceTimeField N d) (feSpaceTimeField N δd) = 0) ↔
    (∀ A ∈ free, ∑ B : Fin n, transportStiffK c L T N A B * d B =
      transportLoadR c L T N u₀ u_l A) := by
  simp_rw [dualTransportWeakResidual_fe_eq c L T hN hu₀ hu_l d]
  exact nodal_pairing_eq_zero_iff free _ _

/-- Equivalence between vanishing of `unweightedTransportWeakResidual` over all test nodal vectors
`δd` supported on `free : Set (Fin n)` and the literal discrete nodal system
`∑ B, transportStiffK c L T N A B * d B = paperTransportLoadR L T N u₀ u_l A` for all
`A ∈ free`. -/
theorem unweightedTransportWeakResidual_fe_iff_nodal {n : ℕ} (c L T : ℝ) {N : Fin n → ℝ → ℝ → ℝ}
    {u₀ u_l : ℝ → ℝ} (hN : ∀ A, ContDiff ℝ 1 (Function.uncurry (N A)))
    (hu₀ : ContinuousOn u₀ (Set.uIcc 0 L)) (hu_l : ContinuousOn u_l (Set.uIcc 0 T))
    (free : Set (Fin n)) (d : Fin n → ℝ) :
    (∀ δd : Fin n → ℝ, (∀ A, A ∉ free → δd A = 0) →
      unweightedTransportWeakResidual c L T u₀ u_l
        (feSpaceTimeField N d) (feSpaceTimeField N δd) = 0) ↔
    (∀ A ∈ free, ∑ B : Fin n, transportStiffK c L T N A B * d B =
      paperTransportLoadR L T N u₀ u_l A) := by
  simp_rw [unweightedTransportWeakResidual_fe_eq c L T hN hu₀ hu_l d]
  exact nodal_pairing_eq_zero_iff free _ _

end Papers.arxiv_2304_09418
