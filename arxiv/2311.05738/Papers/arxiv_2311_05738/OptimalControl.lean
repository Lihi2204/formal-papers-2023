module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Smirnova, Xiaojing Ye, "On
   Optimal Control at the Onset of a New Viral Outbreak", arXiv:2311.05738,
   https://arxiv.org/abs/2311.05738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import Papers.arxiv_2311_05738.BarrierCost
public import Papers.arxiv_2311_05738.SIRModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Optimal Control Existence, KKT Conditions, and Terminal Decline (Theorem 3.1)

This module formalizes under standard Lean axioms the optimal control existence theory,
backward adjoint state equations, needle-variation / tent-perturbation Karush–Kuhn–Tucker
stationarity, Theorem 3.1 (terminal decline of the optimal control on $[\tau, T]$), measurable
$L^1$ equivalence to a continuous canonical Pontryagin optimal control, and the Section 5 COVID-19
intended-domain benchmark for Alexandra Smirnova and Xiaojing Ye, *On Optimal Control at the Onset
of a New Viral Outbreak* (`arXiv:2311.05738`).

## Main declarations

* `Papers.arxiv_2311_05738.IsOptimalClassicalControl`,
  `Papers.arxiv_2311_05738.IsOptimalAdmissibleControl`: optimal control predicates over
  continuous and measurable $[0, 1)$-valued admissible controls, guarding cost integrability.
* `Papers.arxiv_2311_05738.sirTerminalCostate`,
  `Papers.arxiv_2311_05738.sirAdjoint`,
  `Papers.arxiv_2311_05738.sirSwitchingSignal`: backward SIR costate with terminal value
  $[-1, 0, 0]^\top$, explicit coordinate equations, difference equation, and exact switching
  cancellation identity $[S I (p_2 - p_1)]' = \gamma p_1 S I$ everywhere on $[0, T]$.
* `Papers.arxiv_2311_05738.ae_penalizedCost_le_of_isOptimalAdmissibleControl`,
  `Papers.arxiv_2311_05738.eq_invMarginalCost_of_isOptimalClassicalControl`,
  `Papers.arxiv_2311_05738.kkt_conditions_of_isOptimalClassicalControl`: Pontryagin / KKT
  conditions (C1)–(C4) proved directly from optimality via continuous tent variations.
* `Papers.arxiv_2311_05738.exists_terminal_decline_of_nonnegMarginal`,
  `Papers.arxiv_2311_05738.exists_terminal_decline_of_isOptimalClassicalControl`,
  `Papers.arxiv_2311_05738.exists_strict_terminal_decline_of_pos_init`,
  `Papers.arxiv_2311_05738.eq_zero_of_isOptimalClassicalControl_of_init_zero`,
  `Papers.arxiv_2311_05738.exists_continuous_rep_terminal_decline_of_isOptimalAdmissibleControl`:
  Theorem 3.1 in both nonnegative-marginal and strict positive-state forms, degenerate boundary
  case, and measurable $L^1$-to-classical upgrade.
* `Papers.arxiv_2311_05738.exists_isOptimalAdmissibleControl_and_classical`,
  `Papers.arxiv_2311_05738.covidBenchmarkInit`,
  `Papers.arxiv_2311_05738.covidBenchmark_exists_optimal_strict_decline` (in
  `Papers.arxiv_2311_05738.OptimalControlExistence`): global existence of a continuous and $L^1$
  optimal control and Section 5 COVID-19 benchmark instantiation.

## Source correspondence

* Source file: `control_revised.tex` (`arXiv:2311.05738`).
* Section 3, Theorem 3.1 (lines 158–160):
  `exists_terminal_decline_of_isOptimalClassicalControl`,
  `exists_terminal_decline_of_nonnegMarginal`,
  `exists_continuous_rep_terminal_decline_of_isOptimalAdmissibleControl`.
* Section 3, degenerate boundary remark (line 162):
  `eq_zero_of_isOptimalClassicalControl_of_init_zero`.
* Section 3, KKT conditions (C1)–(C4) (lines 167–173):
  `kkt_conditions_of_isOptimalClassicalControl`,
  `eq_invMarginalCost_of_isOptimalClassicalControl`.
* Section 3, backward adjoint system  (lines 182–189), difference equation
   (lines 191–192), switching cancellation identity (lines 194–200), and strict
  derivative formula  /  (lines 179–180, 202–204):
  `sirAdjoint_apply_two_eq_zero`, `sirAdjoint_coord_hasDerivWithinAt`,
  `sirAdjoint_diff_hasDerivWithinAt`, `hasDerivWithinAt_sirSwitchingSignal`,
  `exists_strict_terminal_decline_of_pos_init`.
* Section 5, COVID-19 benchmark parameters (lines 445, 471):
  `covidBenchmarkInit`, `covidBenchmarkBeta`, `covidBenchmarkGamma`, `covidBenchmarkHorizon`,
  `covidBenchmark_exists_optimal_strict_decline`.

## Formalization Notes

* `control_revised.tex` (Section 2, line 144, and Section 3, Theorem 3.1, line 159) states
  $c'(u) > 0$ for $u \ge 0$ alongside $c'(u) < 0$ for $u < 0$ on an open domain containing
  $[0, 1)$, whereas continuity of $c'$ at $0$ requires $c'(0) = 0$ (as satisfied by $c_1, c_2, c_3$
  and used at line 178). All results here use `IsBarrierCost` (and the weaker
  `IsNonnegMarginalBarrierCost`).

-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2311_05738

private noncomputable def ocCoordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma integral_Icc_eq_intervalIntegral_oc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-! ### Optimality predicates and continuous cost integrability -/

section OptimalityPredicates

/-- Classical optimality predicate: `u` is a continuous admissible control on `[0, T]` minimizing
`sirObjective lam T c (sirTraj β γ T x₀ v) v` over all continuous admissible controls `v`. -/
@[expose] def IsOptimalClassicalControl (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) : Prop :=
  IsClassicalAdmissibleControl T u ∧
    ∀ v : ℝ → ℝ, IsClassicalAdmissibleControl T v →
      sirObjective lam T c (sirTraj β γ T x₀ u) u ≤
        sirObjective lam T c (sirTraj β γ T x₀ v) v

theorem isOptimalClassicalControl_def (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    IsOptimalClassicalControl β γ lam T c x₀ u =
      (IsClassicalAdmissibleControl T u ∧
        ∀ v : ℝ → ℝ, IsClassicalAdmissibleControl T v →
          sirObjective lam T c (sirTraj β γ T x₀ u) u ≤
            sirObjective lam T c (sirTraj β γ T x₀ v) v) := rfl

@[simp, grind =]
theorem isOptimalClassicalControl_iff {β γ lam T : ℝ} {c : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} :
    IsOptimalClassicalControl β γ lam T c x₀ u ↔
      IsClassicalAdmissibleControl T u ∧
        ∀ v : ℝ → ℝ, IsClassicalAdmissibleControl T v →
          sirObjective lam T c (sirTraj β γ T x₀ u) u ≤
            sirObjective lam T c (sirTraj β γ T x₀ v) v := Iff.rfl

/-- Measurable $L^1$ optimality predicate: `u` is an admissible `L¹` control on `[0, T]` with
`c ∘ u ∈ L¹[0, T]` minimizing `sirObjective lam T c (sirTraj β γ T x₀ v) v` over all admissible
controls `v` with `c ∘ v ∈ L¹[0, T]`. -/
@[expose] def IsOptimalAdmissibleControl (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) : Prop :=
  IsAdmissibleControl T u ∧ IntegrableOn (fun t ↦ c (u t)) (Icc 0 T) ∧
    ∀ v : ℝ → ℝ, IsAdmissibleControl T v → IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) →
      sirObjective lam T c (sirTraj β γ T x₀ u) u ≤
        sirObjective lam T c (sirTraj β γ T x₀ v) v

theorem isOptimalAdmissibleControl_def (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    IsOptimalAdmissibleControl β γ lam T c x₀ u =
      (IsAdmissibleControl T u ∧ IntegrableOn (fun t ↦ c (u t)) (Icc 0 T) ∧
        ∀ v : ℝ → ℝ, IsAdmissibleControl T v → IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) →
          sirObjective lam T c (sirTraj β γ T x₀ u) u ≤
            sirObjective lam T c (sirTraj β γ T x₀ v) v) := rfl

@[simp, grind =]
theorem isOptimalAdmissibleControl_iff {β γ lam T : ℝ} {c : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} :
    IsOptimalAdmissibleControl β γ lam T c x₀ u ↔
      IsAdmissibleControl T u ∧ IntegrableOn (fun t ↦ c (u t)) (Icc 0 T) ∧
        ∀ v : ℝ → ℝ, IsAdmissibleControl T v → IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) →
          sirObjective lam T c (sirTraj β γ T x₀ u) u ≤
            sirObjective lam T c (sirTraj β γ T x₀ v) v := Iff.rfl

theorem continuousOn_comp_of_isClassicalAdmissibleControl {T : ℝ} {c : ℝ → ℝ}
    {u : ℝ → ℝ} (hc : ContinuousOn c (Ico 0 1)) (hu : IsClassicalAdmissibleControl T u) :
    ContinuousOn (fun t ↦ c (u t)) (Icc 0 T) :=
  hc.comp hu.continuousOn fun _ ht ↦ hu.2 _ ht

theorem integrableOn_comp_of_isClassicalAdmissibleControl {T : ℝ} {c : ℝ → ℝ} {u : ℝ → ℝ}
    (hc : ContinuousOn c (Ico 0 1)) (hu : IsClassicalAdmissibleControl T u) :
    IntegrableOn (fun t ↦ c (u t)) (Icc 0 T) :=
  (continuousOn_comp_of_isClassicalAdmissibleControl hc hu).integrableOn_Icc

end OptimalityPredicates

/-! ### Backward SIR adjoint, coordinate equations, and switching cancellation -/

section AdjointAndSwitching

/-- Terminal costate `p(T) = [-1, 0, 0]ᵀ` corresponding to minimizing `S(0) - S(T)`. -/
@[expose] noncomputable def sirTerminalCostate : EuclideanSpace ℝ (Fin 3) :=
  sirVec (-1) 0 0

theorem sirTerminalCostate_def : sirTerminalCostate = sirVec (-1) 0 0 := rfl

@[simp, grind =] theorem sirTerminalCostate_zero : sirTerminalCostate 0 = -1 := rfl
@[simp, grind =] theorem sirTerminalCostate_one : sirTerminalCostate 1 = 0 := rfl
@[simp, grind =] theorem sirTerminalCostate_two : sirTerminalCostate 2 = 0 := rfl

private lemma sirStateJacobian_aestronglyMeasurable (β γ T : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hu : IntegrableOn u (Icc 0 T)) :
    AEStronglyMeasurable (fun t ↦ sirStateJacobian β γ (x t) (u t))
      (volume.restrict (Icc 0 T)) := by
  have hx0 : AEStronglyMeasurable (fun t ↦ x t 0) (volume.restrict (Icc 0 T)) :=
    ((ocCoordCLM 0).continuous.comp_continuousOn hx).aestronglyMeasurable measurableSet_Icc
  have hx1 : AEStronglyMeasurable (fun t ↦ x t 1) (volume.restrict (Icc 0 T)) :=
    ((ocCoordCLM 1).continuous.comp_continuousOn hx).aestronglyMeasurable measurableSet_Icc
  have h1u : AEStronglyMeasurable (fun t ↦ 1 - u t) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_const.sub hu.aestronglyMeasurable
  let e0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let e1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let sr0 := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have hsmul0 : Continuous (fun a : ℝ ↦ (a • e0)) := continuous_id.smul continuous_const
  have hsmul1 : Continuous (fun a : ℝ ↦ (a • e1)) := continuous_id.smul continuous_const
  have hs0 : Continuous (fun l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
      l.smulRight (sirVec 1 0 0)) := sr0.continuous₂.comp (continuous_id.prodMk continuous_const)
  have hs1 : Continuous (fun l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
      l.smulRight (sirVec 0 1 0)) := sr0.continuous₂.comp (continuous_id.prodMk continuous_const)
  have hc1 : AEStronglyMeasurable (fun t ↦ ContinuousLinearMap.smulRight
      ((-β * (1 - u t) * x t 1) • e0 + (-β * (1 - u t) * x t 0) • e1) (sirVec 1 0 0))
      (volume.restrict (Icc 0 T)) :=
    hs0.comp_aestronglyMeasurable
      ((hsmul0.comp_aestronglyMeasurable ((h1u.const_mul (-β)).mul hx1)).add
        (hsmul1.comp_aestronglyMeasurable ((h1u.const_mul (-β)).mul hx0)))
  have hc2 : AEStronglyMeasurable (fun t ↦ ContinuousLinearMap.smulRight
      ((β * (1 - u t) * x t 1) • e0 + (β * (1 - u t) * x t 0 - γ) • e1) (sirVec 0 1 0))
      (volume.restrict (Icc 0 T)) :=
    hs1.comp_aestronglyMeasurable
      ((hsmul0.comp_aestronglyMeasurable ((h1u.const_mul β).mul hx1)).add
        (hsmul1.comp_aestronglyMeasurable (((h1u.const_mul β).mul hx0).sub
          aestronglyMeasurable_const)))
  have hc3 : AEStronglyMeasurable (fun _ : ℝ ↦ ContinuousLinearMap.smulRight (γ • e1)
      (sirVec 0 0 1)) (volume.restrict (Icc 0 T)) := aestronglyMeasurable_const
  exact (hc1.add hc2).add hc3

private lemma continuousOn_sirStateJacobian_comp (β γ T : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t ↦ sirStateJacobian β γ (x t) (u t)) (Icc 0 T) := by
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
    (ocCoordCLM 0).continuous.comp_continuousOn hx
  have hx1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
    (ocCoordCLM 1).continuous.comp_continuousOn hx
  have h1u : ContinuousOn (fun t ↦ 1 - u t) (Icc 0 T) := continuousOn_const.sub hu
  let e0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let e1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let sr0 := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have hsmul0 : Continuous (fun a : ℝ ↦ a • e0) := continuous_id.smul continuous_const
  have hsmul1 : Continuous (fun a : ℝ ↦ a • e1) := continuous_id.smul continuous_const
  have hs0 : Continuous (fun l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
      l.smulRight (sirVec 1 0 0)) := sr0.continuous₂.comp (continuous_id.prodMk continuous_const)
  have hs1 : Continuous (fun l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
      l.smulRight (sirVec 0 1 0)) := sr0.continuous₂.comp (continuous_id.prodMk continuous_const)
  have hc1 : ContinuousOn (fun t ↦ ContinuousLinearMap.smulRight
      ((-β * (1 - u t) * x t 1) • e0 + (-β * (1 - u t) * x t 0) • e1) (sirVec 1 0 0))
      (Icc 0 T) :=
    hs0.comp_continuousOn
      ((hsmul0.comp_continuousOn ((h1u.const_mul (-β)).mul hx1)).add
        (hsmul1.comp_continuousOn ((h1u.const_mul (-β)).mul hx0)))
  have hc2 : ContinuousOn (fun t ↦ ContinuousLinearMap.smulRight
      ((β * (1 - u t) * x t 1) • e0 + (β * (1 - u t) * x t 0 - γ) • e1) (sirVec 0 1 0))
      (Icc 0 T) :=
    hs1.comp_continuousOn
      ((hsmul0.comp_continuousOn ((h1u.const_mul β).mul hx1)).add
        (hsmul1.comp_continuousOn (((h1u.const_mul β).mul hx0).sub continuousOn_const)))
  exact (hc1.add hc2).add continuousOn_const

private lemma norm_sirStateJacobian_le (β γ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ probSimplex) (u : ℝ) :
    ‖sirStateJacobian β γ x u‖ ≤ 4 * |β| * |1 - u| + 2 * |γ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dx ↦ ?_
  have hcoord (i : Fin 3) : |dx i| ≤ ‖dx‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le dx i
  have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], coord_le_one_of_mem_probSimplex hx 0⟩
  have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2.1], coord_le_one_of_mem_probSimplex hx 1⟩
  have hlin : |x 1 * dx 0 + x 0 * dx 1| ≤ 2 * ‖dx‖ := by
    calc |x 1 * dx 0 + x 0 * dx 1|
      _ ≤ |x 1 * dx 0| + |x 0 * dx 1| := abs_add_le _ _
      _ = |x 1| * |dx 0| + |x 0| * |dx 1| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖dx‖ + 1 * ‖dx‖ := add_le_add
          (mul_le_mul hx1 (hcoord 0) (abs_nonneg _) zero_le_one)
          (mul_le_mul hx0 (hcoord 1) (abs_nonneg _) zero_le_one)
      _ = 2 * ‖dx‖ := by ring
  rw [sirStateJacobian_apply]
  refine (norm_sirVec_le_add_abs _ _ _).trans ?_
  have h0 : |-β * (1 - u) * (x 1 * dx 0 + x 0 * dx 1)| ≤ 2 * |β| * |1 - u| * ‖dx‖ := by
    rw [abs_mul, abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_left hlin (mul_nonneg (abs_nonneg β) (abs_nonneg (1 - u)))]
  have h1 : |β * (1 - u) * (x 1 * dx 0 + x 0 * dx 1) - γ * dx 1| ≤
      2 * |β| * |1 - u| * ‖dx‖ + |γ| * ‖dx‖ := by
    have htri := abs_sub (β * (1 - u) * (x 1 * dx 0 + x 0 * dx 1)) (γ * dx 1)
    rw [abs_mul, abs_mul, abs_mul] at htri
    linarith [mul_le_mul_of_nonneg_left hlin (mul_nonneg (abs_nonneg β) (abs_nonneg (1 - u))),
      mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg γ)]
  have h2 : |γ * dx 1| ≤ |γ| * ‖dx‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg _)
  linarith

private lemma integrableOn_norm_sirStateJacobian (β γ T : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    IntegrableOn (fun t ↦ ‖sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)‖) (Icc 0 T) := by
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu
  have hx_mem := sirTraj_mem_probSimplex (β := β) hT hγ hx₀ hu
  have hA := sirStateJacobian_aestronglyMeasurable β γ T (hx_sol.continuousOn hT) hu
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  refine ((h1u.norm.const_mul (4 * |β|)).add
    (continuousOn_const (c := 2 * |γ|).integrableOn_Icc)).mono' hA.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_sirStateJacobian_le β γ (hx_mem t ht) (u t)

/-- Canonical backward SIR adjoint costate `p : ℝ → EuclideanSpace ℝ (Fin 3)` on `[0, T]` solving
`p(t) = [-1, 0, 0]ᵀ + ∫ s in t..T, (∂_x f(x(s), u(s)))* p(s)`. -/
noncomputable def sirAdjoint (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : 0 ≤ T ∧ 0 ≤ γ ∧ x₀ ∈ probSimplex ∧ IntegrableOn u (Icc 0 T) then
    (ODE.existsUnique_backwardAdjointSol h.1
      (sirStateJacobian_aestronglyMeasurable β γ T
        ((isCaratheodorySIRSolution_sirTraj (β := β) h.1 h.2.1 h.2.2.1 h.2.2.2).continuousOn h.1)
        h.2.2.2)
      (integrableOn_norm_sirStateJacobian β γ T h.1 h.2.1 h.2.2.1 h.2.2.2)
      (integrableOn_zero (μ := volume)) sirTerminalCostate).choose
  else fun _ ↦ sirTerminalCostate

private lemma sirAdjoint_spec {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    let p := sirAdjoint β γ T x₀ u
    let A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)
    AbsolutelyContinuousOnInterval p 0 T ∧ p T = sirTerminalCostate ∧
      (∀ t ∈ Icc 0 T, p t = sirTerminalCostate + ∫ s in t..T, (A s).adjoint (p s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt p (-(A t).adjoint (p t)) t) ∧
      ∀ q : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn q (Icc 0 T) →
        (∀ t ∈ Icc 0 T, q t = sirTerminalCostate + ∫ s in t..T, (A s).adjoint (q s)) →
        EqOn q p (Icc 0 T) := by
  classical
  have hc : 0 ≤ T ∧ 0 ≤ γ ∧ x₀ ∈ probSimplex ∧ IntegrableOn u (Icc 0 T) := ⟨hT, hγ, hx₀, hu⟩
  have hspec := (ODE.existsUnique_backwardAdjointSol hT
    (sirStateJacobian_aestronglyMeasurable β γ T
      ((isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu).continuousOn hT) hu)
    (integrableOn_norm_sirStateJacobian β γ T hT hγ hx₀ hu)
    (integrableOn_zero (μ := volume)) sirTerminalCostate).choose_spec
  have hp_eq : sirAdjoint β γ T x₀ u = _ := dite_eq_left hc
  change AbsolutelyContinuousOnInterval _ 0 T ∧ _ at hspec
  rw [← hp_eq] at hspec
  dsimp only
  simpa only [Pi.zero_apply, add_zero, sub_zero] using hspec

@[simp, grind =]
theorem sirAdjoint_terminal (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    sirAdjoint β γ T x₀ u T = sirTerminalCostate := by
  classical
  by_cases hc : 0 ≤ T ∧ 0 ≤ γ ∧ x₀ ∈ probSimplex ∧ IntegrableOn u (Icc 0 T)
  · exact (sirAdjoint_spec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).2.1
  · rw [sirAdjoint, dite_eq_right hc]

theorem absolutelyContinuousOnInterval_sirAdjoint {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (sirAdjoint β γ T x₀ u) 0 T :=
  (sirAdjoint_spec hT hγ hx₀ hu).1

theorem continuousOn_sirAdjoint {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    ContinuousOn (sirAdjoint β γ T x₀ u) (Icc 0 T) := by
  simpa only [uIcc_of_le hT] using
    (absolutelyContinuousOnInterval_sirAdjoint (β := β) hT hγ hx₀ hu).continuousOn

theorem sirAdjoint_eq_add_intervalIntegral {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, sirAdjoint β γ T x₀ u t = sirTerminalCostate +
      ∫ s in t..T, (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint
        (sirAdjoint β γ T x₀ u s) :=
  (sirAdjoint_spec hT hγ hx₀ hu).2.2.1

theorem ae_hasDerivAt_sirAdjoint {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (sirAdjoint β γ T x₀ u)
        (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
          (sirAdjoint β γ T x₀ u t)) t :=
  (sirAdjoint_spec hT hγ hx₀ hu).2.2.2.1

theorem eqOn_sirAdjoint_of_integral {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, q t = sirTerminalCostate +
      ∫ s in t..T, (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint (q s)) :
    EqOn q (sirAdjoint β γ T x₀ u) (Icc 0 T) :=
  (sirAdjoint_spec hT hγ hx₀ hu).2.2.2.2 q hq hsol

/-- Classical backward adjoint differential equation `(C2)` everywhere on `[0, T]` when `u` is
continuous on `[0, T]`. -/
theorem hasDerivWithinAt_sirAdjoint {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : ContinuousOn u (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (sirAdjoint β γ T x₀ u)
        (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
          (sirAdjoint β γ T x₀ u t)) (Icc 0 T) t := by
  have hx_sol := isClassicalSIRSolution_sirTraj (β := β) hT hγ hx₀ hu
  have hp_cont := continuousOn_sirAdjoint (β := β) hT hγ hx₀ hu.integrableOn_Icc
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint (sirAdjoint β γ T x₀ u s)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (continuousOn_sirStateJacobian_comp β γ T hx_sol.2.1 hu)).clm_apply hp_cont
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT
  have hsol := sirAdjoint_eq_add_intervalIntegral (β := β) hT hγ hx₀ hu.integrableOn_Icc
  intro t ht
  rcases hT.eq_or_lt with rfl | _
  · have htr : t = 0 := le_antisymm ht.2 ht.1
    subst htr
    rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self, hasDerivWithinAt_iff_tendsto]
    simp [nhdsWithin_empty]
  · have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hd_int : HasDerivWithinAt (fun r ↦ ∫ s in r..T, g s) (-g t) (Icc 0 T) t := by
      have hg_ii : IntervalIntegrable g volume t T :=
        hg_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hT ▸ ht) right_mem_uIcc)
      exact intervalIntegral.integral_hasDerivWithinAt_left hg_ii
        (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hg_cont t ht)
    exact ((hasDerivWithinAt_const t (Icc 0 T) sirTerminalCostate).add hd_int).congr
      (fun r hr ↦ hsol r hr) (hsol t ht) |>.congr_deriv (zero_add (-g t))

private lemma sirAdjoint_coord_ac {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T))
    (i : Fin 3) :
    AbsolutelyContinuousOnInterval (fun t ↦ sirAdjoint β γ T x₀ u t i) 0 T :=
  (ocCoordCLM i).lipschitzWith.comp_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_sirAdjoint (β := β) hT hγ hx₀ hu)

private lemma sirAdjoint_coord_ae_hasDerivAt {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) (i : Fin 3) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ sirAdjoint β γ T x₀ u s i)
        ((-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
          (sirAdjoint β γ T x₀ u t)) i) t :=
  (ae_hasDerivAt_sirAdjoint (β := β) hT hγ hx₀ hu).mono fun t ht ↦
    (ocCoordCLM i).hasFDerivAt.comp_hasDerivAt t ht

/-- Third costate component vanishes identically: `p₃(t) = 0` on `[0, T]` for every `u ∈ L¹[0, T]`.
-/
theorem sirAdjoint_apply_two_eq_zero {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, sirAdjoint β γ T x₀ u t 2 = 0 := by
  have hp2_ac := sirAdjoint_coord_ac (β := β) hT hγ hx₀ hu 2
  have hp2_ae : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun s ↦ sirAdjoint β γ T x₀ u s 2) 0 t := by
    rw [uIcc_of_le hT]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (sirAdjoint_coord_ae_hasDerivAt (β := β) hT hγ hx₀ hu 2)] with t ht hmem
    have hneg := neg_adjoint_sirStateJacobian_apply β γ (sirTraj β γ T x₀ u t) (u t)
      (sirAdjoint β γ T x₀ u t)
    have hz : (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
        (sirAdjoint β γ T x₀ u t)) 2 = 0 := by
      rw [hneg]; rfl
    simpa only [hz] using ht hmem
  obtain ⟨C, hC⟩ := hp2_ac.const_of_ae_hasDerivAt_zero hp2_ae
  have hCT : C = 0 := by
    have h1 := hC T (uIcc_of_le hT ▸ right_mem_Icc.mpr hT)
    simpa only [sirAdjoint_terminal, sirTerminalCostate_two] using h1.symm
  intro t ht
  have h2 := hC t (uIcc_of_le hT ▸ ht)
  rwa [hCT] at h2

/-- Explicit classical coordinate equations for `p₁`, `p₂`, `p₃` on `[0, T]` when `u` is continuous
on `[0, T]`, together with terminal values `p₁(T) = -1` and `p₂(T) = 0`. -/
theorem sirAdjoint_coord_hasDerivWithinAt {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn u (Icc 0 T)) :
    sirAdjoint β γ T x₀ u T 0 = -1 ∧
      sirAdjoint β γ T x₀ u T 1 = 0 ∧
      (∀ t ∈ Icc 0 T, sirAdjoint β γ T x₀ u t 2 = 0) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ sirAdjoint β γ T x₀ u s 0)
        (-β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 1) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ sirAdjoint β γ T x₀ u s 1)
        (-β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 0 + γ * sirAdjoint β γ T x₀ u t 1)
        (Icc 0 T) t) := by
  have hp2 := sirAdjoint_apply_two_eq_zero (β := β) hT hγ hx₀ hu.integrableOn_Icc
  have hderiv := hasDerivWithinAt_sirAdjoint (β := β) hT hγ hx₀ hu
  refine ⟨by simp, by simp, hp2, ?_, ?_⟩
  · intro t ht
    have h0 := (ocCoordCLM 0).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hneg := neg_adjoint_sirStateJacobian_apply β γ (sirTraj β γ T x₀ u t) (u t)
      (sirAdjoint β γ T x₀ u t)
    have hval : (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
        (sirAdjoint β γ T x₀ u t)) 0 =
        -β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 1 := by
      rw [hneg]; rfl
    exact h0.congr_deriv hval
  · intro t ht
    have h1 := (ocCoordCLM 1).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hneg := neg_adjoint_sirStateJacobian_apply β γ (sirTraj β γ T x₀ u t) (u t)
      (sirAdjoint β γ T x₀ u t)
    have hval : (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
        (sirAdjoint β γ T x₀ u t)) 1 =
        -β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 0 + γ * sirAdjoint β γ T x₀ u t 1 := by
      rw [hneg, sirVec_apply_one, hp2 t ht]; ring
    exact h1.congr_deriv hval

/-- Classical backward adjoint difference equation `(p₂ - p₁)' = β (p₂ - p₁)(1 - u)(I - S) + γ p₂`
on `[0, T]`. -/
theorem sirAdjoint_diff_hasDerivWithinAt {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn u (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ sirAdjoint β γ T x₀ u s 1 - sirAdjoint β γ T x₀ u s 0)
        (β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) * (1 - u t) *
          (sirTraj β γ T x₀ u t 1 - sirTraj β γ T x₀ u t 0) +
          γ * sirAdjoint β γ T x₀ u t 1) (Icc 0 T) t := by
  obtain ⟨_, _, _, hp0, hp1⟩ := sirAdjoint_coord_hasDerivWithinAt (β := β) hT hγ hx₀ hu
  intro t ht
  exact ((hp1 t ht).sub (hp0 t ht)).congr_deriv (by ring)

/-- Pontryagin switching signal
`ψ(t) := -⟪p(t), ∂_u f(x(t), u(t))⟫ = β S(t) I(t) (p₂(t) - p₁(t))`. -/
@[expose] noncomputable def sirSwitchingSignal (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  β * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
    (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0)

theorem sirSwitchingSignal_def (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ)
    (t : ℝ) :
    sirSwitchingSignal β γ T x₀ u t =
      β * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
        (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) := rfl

@[simp, grind =]
theorem sirSwitchingSignal_eq_neg_inner (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ)
    (t : ℝ) :
    sirSwitchingSignal β γ T x₀ u t =
      -inner ℝ (sirAdjoint β γ T x₀ u t) (sirControlDeriv β (sirTraj β γ T x₀ u t)) := by
  rw [inner_sirControlDeriv, sirSwitchingSignal_def]; ring

theorem sirSwitchingSignal_terminal (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    sirSwitchingSignal β γ T x₀ u T =
      β * sirTraj β γ T x₀ u T 0 * sirTraj β γ T x₀ u T 1 := by
  rw [sirSwitchingSignal_def, sirAdjoint_terminal, sirTerminalCostate_one,
    sirTerminalCostate_zero]
  ring

theorem continuousOn_sirSwitchingSignal {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    ContinuousOn (sirSwitchingSignal β γ T x₀ u) (Icc 0 T) := by
  have hx := (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu).continuousOn hT
  have hp := continuousOn_sirAdjoint (β := β) hT hγ hx₀ hu
  have hx0 : ContinuousOn (fun t ↦ sirTraj β γ T x₀ u t 0) (Icc 0 T) :=
    (ocCoordCLM 0).continuous.comp_continuousOn hx
  have hx1 : ContinuousOn (fun t ↦ sirTraj β γ T x₀ u t 1) (Icc 0 T) :=
    (ocCoordCLM 1).continuous.comp_continuousOn hx
  have hp0 : ContinuousOn (fun t ↦ sirAdjoint β γ T x₀ u t 0) (Icc 0 T) :=
    (ocCoordCLM 0).continuous.comp_continuousOn hp
  have hp1 : ContinuousOn (fun t ↦ sirAdjoint β γ T x₀ u t 1) (Icc 0 T) :=
    (ocCoordCLM 1).continuous.comp_continuousOn hp
  exact ((continuousOn_const.mul hx0).mul hx1).mul (hp1.sub hp0)

/-- **Exact switching cancellation identity** on `[0, T]` for every measurable control
`u ∈ L¹[0, T]`:
`d/dt [β S(t) I(t) (p₂(t) - p₁(t))] = β γ p₁(t) S(t) I(t)` everywhere on `[0, T]`!
The control `(1 - u(t))` cancels identically in the a.e. product derivative, leaving a continuous
integrand so the Fundamental Theorem of Calculus upgrades the a.e. identity to a pointwise
`HasDerivWithinAt` at every `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_sirSwitchingSignal {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (sirSwitchingSignal β γ T x₀ u)
        (β * γ * sirAdjoint β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 0 *
          sirTraj β γ T x₀ u t 1) (Icc 0 T) t := by
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu
  have hx_ac := hx_sol.2.1
  have hp_ac := absolutelyContinuousOnInterval_sirAdjoint (β := β) hT hγ hx₀ hu
  have hx0_ac : AbsolutelyContinuousOnInterval (fun t ↦ sirTraj β γ T x₀ u t 0) 0 T :=
    (ocCoordCLM 0).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hx1_ac : AbsolutelyContinuousOnInterval (fun t ↦ sirTraj β γ T x₀ u t 1) 0 T :=
    (ocCoordCLM 1).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hp0_ac := sirAdjoint_coord_ac (β := β) hT hγ hx₀ hu 0
  have hp1_ac := sirAdjoint_coord_ac (β := β) hT hγ hx₀ hu 1
  have hβS_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ β * sirTraj β γ T x₀ u t 0) 0 T :=
    hx0_ac.const_mul β
  have hSI_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ β * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1) 0 T :=
    hβS_ac.mul hx1_ac
  have hpsi_ac : AbsolutelyContinuousOnInterval (sirSwitchingSignal β γ T x₀ u) 0 T :=
    hSI_ac.mul (hp1_ac.sub hp0_ac)
  have hx0_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ sirTraj β γ T x₀ u s 0)
        (-β * (1 - u t) * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1) t :=
    hx_sol.2.2.mono fun t ht ↦ ((ocCoordCLM 0).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv
      (by change sirField β γ (sirTraj β γ T x₀ u t) (u t) 0 = _; simp)
  have hx1_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ sirTraj β γ T x₀ u s 1)
        (β * (1 - u t) * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 -
          γ * sirTraj β γ T x₀ u t 1) t :=
    hx_sol.2.2.mono fun t ht ↦ ((ocCoordCLM 1).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv
      (by change sirField β γ (sirTraj β γ T x₀ u t) (u t) 1 = _; simp)
  have hp0_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ sirAdjoint β γ T x₀ u s 0)
        (-β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 1) t :=
    (sirAdjoint_coord_ae_hasDerivAt (β := β) hT hγ hx₀ hu 0).mono fun t ht ↦ by
      have hneg := neg_adjoint_sirStateJacobian_apply β γ (sirTraj β γ T x₀ u t) (u t)
        (sirAdjoint β γ T x₀ u t)
      have hv : (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
          (sirAdjoint β γ T x₀ u t)) 0 =
          -β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) *
            (1 - u t) * sirTraj β γ T x₀ u t 1 := by
        rw [hneg]; rfl
      exact ht.congr_deriv hv
  have hp1_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ sirAdjoint β γ T x₀ u s 1)
        (-β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 0 + γ * sirAdjoint β γ T x₀ u t 1) t := by
    have hp2 := sirAdjoint_apply_two_eq_zero (β := β) hT hγ hx₀ hu
    filter_upwards [sirAdjoint_coord_ae_hasDerivAt (β := β) hT hγ hx₀ hu 1,
      ae_restrict_mem measurableSet_Icc] with t ht hmem
    have hneg := neg_adjoint_sirStateJacobian_apply β γ (sirTraj β γ T x₀ u t) (u t)
      (sirAdjoint β γ T x₀ u t)
    have hv : (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
        (sirAdjoint β γ T x₀ u t)) 1 =
        -β * (sirAdjoint β γ T x₀ u t 1 - sirAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 0 + γ * sirAdjoint β γ T x₀ u t 1 := by
      rw [hneg, sirVec_apply_one, hp2 t hmem]; ring
    exact ht.congr_deriv hv
  let g : ℝ → ℝ := fun t ↦
    β * γ * sirAdjoint β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have hx := hx_sol.continuousOn hT
    have hp := continuousOn_sirAdjoint (β := β) hT hγ hx₀ hu
    exact (((continuousOn_const.mul ((ocCoordCLM 0).continuous.comp_continuousOn hp)).mul
      ((ocCoordCLM 0).continuous.comp_continuousOn hx)).mul
      ((ocCoordCLM 1).continuous.comp_continuousOn hx))
  have hpsi_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (sirSwitchingSignal β γ T x₀ u) (g t) t := by
    filter_upwards [hx0_ae, hx1_ae, hp0_ae, hp1_ae] with t hx0d hx1d hp0d hp1d
    have hSI := (hx0d.const_mul β).mul hx1d
    have hpdiff := hp1d.sub hp0d
    exact (hSI.mul hpdiff).congr_deriv (by
      dsimp only [Pi.mul_apply, Pi.sub_apply, g]
      ring)
  have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hg_cont.integrableOn_Icc).mp ⟨hpsi_ac, hpsi_ae⟩
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT
  intro t ht
  rcases hT.eq_or_lt with rfl | _
  · have htr : t = 0 := le_antisymm ht.2 ht.1
    subst htr
    rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, Set.sdiff_self,
      hasDerivWithinAt_iff_tendsto]
    simp [nhdsWithin_empty]
  · have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hd_int : HasDerivWithinAt (fun r ↦ ∫ s in 0..r, g s) (g t) (Icc 0 T) t := by
      have hg_ii : IntervalIntegrable g volume 0 t :=
        hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ ht))
      exact intervalIntegral.integral_hasDerivWithinAt_right hg_ii
        (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hg_cont t ht)
    exact ((hasDerivWithinAt_const t (Icc 0 T) (sirSwitchingSignal β γ T x₀ u 0)).add
      hd_int).congr (fun r hr ↦ hiff r hr) (hiff t ht) |>.congr_deriv (zero_add (g t))

end AdjointAndSwitching

/-! ### First-order variation, Pontryagin / KKT conditions (C1)–(C4) -/

section SensitivityAndKKT

private lemma integrableOn_mul_continuousOn_oc {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_sirField_of_continuousOn_oc (β γ : ℝ) {T : ℝ} {u : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : IntegrableOn u (Icc 0 T))
    (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun t ↦ sirField β γ (x t) (u t)) (Icc 0 T) := by
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
    (ocCoordCLM 0).continuous.comp_continuousOn hx
  have hx1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
    (ocCoordCLM 1).continuous.comp_continuousOn hx
  have hprod : IntegrableOn (fun t ↦ (1 - u t) * (x t 0 * x t 1)) (Icc 0 T) :=
    h1u.mul_continuousOn (hx0.mul hx1) isCompact_Icc
  have hf0 : IntegrableOn (fun t ↦ (-β * ((1 - u t) * (x t 0 * x t 1))) • sirVec 1 0 0)
      (Icc 0 T) := (hprod.const_mul (-β)).smul_const (sirVec 1 0 0)
  have hf1 : IntegrableOn (fun t ↦ (β * ((1 - u t) * (x t 0 * x t 1)) - γ * x t 1) • sirVec 0 1 0)
      (Icc 0 T) :=
    ((hprod.const_mul β).sub ((hx1.const_mul γ).integrableOn_Icc)).smul_const (sirVec 0 1 0)
  have hf2 : IntegrableOn (fun t ↦ (γ * x t 1) • sirVec 0 0 1) (Icc 0 T) :=
    ((hx1.const_mul γ).integrableOn_Icc).smul_const (sirVec 0 0 1)
  refine ((hf0.add hf1).add hf2).congr (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
  ext i; fin_cases i <;> simp <;> ring

private lemma integrableOn_sirTraj_norm_bound {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u v : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IsAdmissibleControl T u) (hv : IsAdmissibleControl T v) :
    ∀ t ∈ Icc 0 T, ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ≤
      (2 * |β| * ∫ s in 0..T, |v s - u s|) * Real.exp ((4 * |β| + 2 * |γ|) * t) := by
  have hx_mem := sirTraj_mem_probSimplex (β := β) hT hγ hx₀ hu.integrableOn
  have hy_mem := sirTraj_mem_probSimplex (β := β) hT hγ hx₀ hv.integrableOn
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu.integrableOn
  have hy_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hv.integrableOn
  have hxy_cont : ContinuousOn (fun t ↦ sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t) (Icc 0 T) :=
    (hy_sol.continuousOn hT).sub (hx_sol.continuousOn hT)
  have hx_int := hx_sol.eq_add_intervalIntegral hT hu.integrableOn
  have hy_int := hy_sol.eq_add_intervalIntegral hT hv.integrableOn
  let k : ℝ → ℝ := fun _ ↦ 4 * |β| + 2 * |γ|
  have hk_int : IntegrableOn k (Icc 0 T) := continuousOn_const.integrableOn_Icc
  have hC_nn : 0 ≤ 2 * |β| * ∫ s in 0..T, |v s - u s| :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _)
  have hvu_int : IntegrableOn (fun s ↦ 2 * |β| * |v s - u s|) (Icc 0 T) :=
    (hv.integrableOn.sub hu.integrableOn).norm.const_mul (2 * |β|)
  have h_le : ∀ t ∈ Icc 0 T, ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ≤
      (2 * |β| * ∫ s in 0..T, |v s - u s|) +
        ∫ s in 0..t, k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖ := by
    intro t ht
    rw [hy_int t ht, hx_int t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
    · have hfd : IntegrableOn (fun s ↦ sirField β γ (sirTraj β γ T x₀ v s) (v s) -
          sirField β γ (sirTraj β γ T x₀ u s) (u s)) (Icc 0 t) := by
        have h1 := (integrableOn_sirField_of_continuousOn_oc β γ hv.integrableOn
          (hy_sol.continuousOn hT)).mono_set (Icc_subset_Icc_right ht.2)
        have h2 := (integrableOn_sirField_of_continuousOn_oc β γ hu.integrableOn
          (hx_sol.continuousOn hT)).mono_set (Icc_subset_Icc_right ht.2)
        exact h1.sub h2
      have hvu_ii : IntervalIntegrable (fun s ↦ 2 * |β| * |v s - u s|) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hvu_int.mono_set (Icc_subset_Icc_right ht.2))
      have hkx_ii : IntervalIntegrable (fun s ↦ k s * ‖sirTraj β γ T x₀ v s -
          sirTraj β γ T x₀ u s‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((integrableOn_mul_continuousOn_oc hk_int hxy_cont.norm).mono_set
            (Icc_subset_Icc_right ht.2))
      have hb_int : IntervalIntegrable (fun s ↦ 2 * |β| * |v s - u s| +
          k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖) volume 0 t :=
        hvu_ii.add hkx_ii
      have hsplit : ∀ s ∈ Icc 0 t, ‖sirField β γ (sirTraj β γ T x₀ v s) (v s) -
          sirField β γ (sirTraj β γ T x₀ u s) (u s)‖ ≤ 2 * |β| * |v s - u s| +
          k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖ := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have htri : ‖sirField β γ (sirTraj β γ T x₀ v s) (v s) -
            sirField β γ (sirTraj β γ T x₀ u s) (u s)‖ ≤
            ‖sirField β γ (sirTraj β γ T x₀ v s) (v s) -
              sirField β γ (sirTraj β γ T x₀ v s) (u s)‖ +
            ‖sirField β γ (sirTraj β γ T x₀ v s) (u s) -
              sirField β γ (sirTraj β γ T x₀ u s) (u s)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hctl : ‖sirField β γ (sirTraj β γ T x₀ v s) (v s) -
            sirField β γ (sirTraj β γ T x₀ v s) (u s)‖ ≤ 2 * |β| * |v s - u s| := by
          have hmem := hy_mem s hsT
          have h0 : |sirTraj β γ T x₀ v s 0| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hmem.1], coord_le_one_of_mem_probSimplex hmem 0⟩
          have h1 : |sirTraj β γ T x₀ v s 1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hmem.2.1], coord_le_one_of_mem_probSimplex hmem 1⟩
          have hsi : |sirTraj β γ T x₀ v s 0 * sirTraj β γ T x₀ v s 1| ≤ 1 := by
            rw [abs_mul]
            calc |sirTraj β γ T x₀ v s 0| * |sirTraj β γ T x₀ v s 1|
              _ ≤ 1 * |sirTraj β γ T x₀ v s 1| := mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
              _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left h1 zero_le_one
              _ = 1 := one_mul 1
          have hfd_eq : sirField β γ (sirTraj β γ T x₀ v s) (v s) -
              sirField β γ (sirTraj β γ T x₀ v s) (u s) =
              sirVec (β * (v s - u s) * sirTraj β γ T x₀ v s 0 * sirTraj β γ T x₀ v s 1)
                (-β * (v s - u s) * sirTraj β γ T x₀ v s 0 * sirTraj β γ T x₀ v s 1) 0 := by
            ext i; fin_cases i <;> simp <;> ring
          rw [hfd_eq]
          refine (norm_sirVec_le_add_abs _ _ _).trans ?_
          simp only [abs_zero, add_zero, mul_assoc, abs_mul, abs_neg]
          have hb1 : |β| * (|v s - u s| * |sirTraj β γ T x₀ v s 0 * sirTraj β γ T x₀ v s 1|) ≤
              |β| * (|v s - u s| * 1) := by
            gcongr
          rw [abs_mul] at hb1
          linarith
        have hst : ‖sirField β γ (sirTraj β γ T x₀ v s) (u s) -
            sirField β γ (sirTraj β γ T x₀ u s) (u s)‖ ≤
            k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖ := by
          set Y := sirTraj β γ T x₀ v s
          set X := sirTraj β γ T x₀ u s
          have hY := hy_mem s hsT
          have hX := hx_mem s hsT
          have hcoord (i : Fin 3) : |Y i - X i| ≤ ‖Y - X‖ := by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (Y - X) i
          have hY1 : |Y 1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hY.2.1], coord_le_one_of_mem_probSimplex hY 1⟩
          have hX0 : |X 0| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hX.1], coord_le_one_of_mem_probSimplex hX 0⟩
          have hprod : |Y 0 * Y 1 - X 0 * X 1| ≤ 2 * ‖Y - X‖ := by
            calc |Y 0 * Y 1 - X 0 * X 1|
              _ ≤ |(Y 0 - X 0) * Y 1| + |X 0 * (Y 1 - X 1)| := by
                  rw [show Y 0 * Y 1 - X 0 * X 1 = (Y 0 - X 0) * Y 1 + X 0 * (Y 1 - X 1) by ring]
                  exact abs_add_le _ _
              _ ≤ ‖Y - X‖ * 1 + 1 * ‖Y - X‖ := by
                  rw [abs_mul, abs_mul]
                  exact add_le_add (mul_le_mul (hcoord 0) hY1 (abs_nonneg _) (norm_nonneg _))
                    (mul_le_mul hX0 (hcoord 1) (abs_nonneg _) zero_le_one)
              _ = 2 * ‖Y - X‖ := by ring
          have hu1 : |1 - u s| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hu.lt_one hsT).le)]
            linarith [hu.nonneg hsT]
          have hdiff : sirField β γ Y (u s) - sirField β γ X (u s) =
              sirVec (-β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1))
                (β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1) - γ * (Y 1 - X 1))
                (γ * (Y 1 - X 1)) := by
            ext i; fin_cases i <;> simp <;> ring
          rw [hdiff]; refine (norm_sirVec_le_add_abs _ _ _).trans ?_
          have h0 : |-β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1)| ≤ 2 * |β| * ‖Y - X‖ := by
            rw [abs_mul, abs_mul, abs_neg]
            have := mul_le_mul_of_nonneg_left hprod
              (mul_nonneg (abs_nonneg β) (abs_nonneg (1 - u s)))
            have := mul_le_mul_of_nonneg_left hu1 (abs_nonneg β)
            nlinarith [norm_nonneg (Y - X)]
          have h1 : |β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1) - γ * (Y 1 - X 1)| ≤
              (2 * |β| + |γ|) * ‖Y - X‖ := by
            have htri := abs_sub (β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1)) (γ * (Y 1 - X 1))
            rw [abs_mul, abs_mul, abs_mul] at htri
            have := mul_le_mul_of_nonneg_left hprod
              (mul_nonneg (abs_nonneg β) (abs_nonneg (1 - u s)))
            have := mul_le_mul_of_nonneg_left hu1 (abs_nonneg β)
            have := mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg γ)
            nlinarith [norm_nonneg (Y - X)]
          have h2 : |γ * (Y 1 - X 1)| ≤ |γ| * ‖Y - X‖ := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg _)
          dsimp only [k]; linarith
        linarith
      have hmono := intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hfd.norm) hb_int hsplit
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (hmono.trans ?_)
      rw [intervalIntegral.integral_add hvu_ii hkx_ii]
      have hint_mono : (∫ s in 0..t, 2 * |β| * |v s - u s|) ≤
          2 * |β| * ∫ s in 0..T, |v s - u s| := by
        rw [intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact intervalIntegral.integral_mono_interval (le_rfl : (0 : ℝ) ≤ 0) ht.1 ht.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            (hv.integrableOn.sub hu.integrableOn).norm)
      linarith
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_sirField_of_continuousOn_oc β γ hv.integrableOn
          (hy_sol.continuousOn hT)).mono_set (Icc_subset_Icc_right ht.2))
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_sirField_of_continuousOn_oc β γ hu.integrableOn
          (hx_sol.continuousOn hT)).mono_set (Icc_subset_Icc_right ht.2))
  intro t ht
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hxy_cont.norm hk_int
    (Eventually.of_forall fun _ ↦ by dsimp only [k]; positivity) h_le t ht
  simpa only [k, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] using hgr

/-- **Exact first-order state-adjoint identity** for any two admissible `L¹` controls `u, v ∈ 𝒰`:
`S_u(T) - S_v(T) = ∫₀ᵀ (-ψ_u(t))(v(t) - u(t)) dt + R₂`, where
`|R₂| ≤ ∫₀ᵀ ‖p_u(t)‖ · 2|β| · |v(t) - u(t)| · ‖y(t) - x(t)‖ dt +
∫₀ᵀ ‖p_u(t)‖ · |β| · |1 - u(t)| · ‖y(t) - x(t)‖² dt`.
This underpins both needle-variation Pontryagin optimality for `L¹` controls and smooth
tent-variation optimality for classical continuous controls. -/
private lemma terminal_susceptible_sub_eq_adjoint_pairing {β γ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u v : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IsAdmissibleControl T u) (hv : IsAdmissibleControl T v) :
    let x := sirTraj β γ T x₀ u
    let y := sirTraj β γ T x₀ v
    let p := sirAdjoint β γ T x₀ u
    x T 0 - y T 0 =
      ∫ t in 0..T, ((-sirSwitchingSignal β γ T x₀ u t) * (v t - u t) +
        inner ℝ (p t) (sirField β γ (y t) (v t) - sirField β γ (x t) (u t) -
          sirStateJacobian β γ (x t) (u t) (y t - x t) -
          (v t - u t) • sirControlDeriv β (x t))) := by
  let x := sirTraj β γ T x₀ u
  let y := sirTraj β γ T x₀ v
  let p := sirAdjoint β γ T x₀ u
  let A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ sirStateJacobian β γ (x t) (u t)
  let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    sirField β γ (y t) (v t) - sirField β γ (x t) (u t) - A t (y t - x t)
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu.integrableOn
  have hy_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hv.integrableOn
  have hp_cont := continuousOn_sirAdjoint (β := β) hT hγ hx₀ hu.integrableOn
  have hxy_cont : ContinuousOn (fun t ↦ y t - x t) (Icc 0 T) :=
    (hy_sol.continuousOn hT).sub (hx_sol.continuousOn hT)
  have hA_meas := sirStateJacobian_aestronglyMeasurable β γ T (hx_sol.continuousOn hT)
    hu.integrableOn
  have hA_norm := integrableOn_norm_sirStateJacobian β γ T hT hγ hx₀ hu.integrableOn
  have hf_x := integrableOn_sirField_of_continuousOn_oc β γ hu.integrableOn (hx_sol.continuousOn hT)
  have hf_y := integrableOn_sirField_of_continuousOn_oc β γ hv.integrableOn (hy_sol.continuousOn hT)
  have hA_comp : IntegrableOn (fun t ↦ A t (y t - x t)) (Icc 0 T) := by
    have hmeas : AEStronglyMeasurable (fun t ↦ A t (y t - x t)) (volume.restrict (Icc 0 T)) :=
      (ContinuousLinearMap.isBoundedBilinearMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
        ).continuous.comp_aestronglyMeasurable₂
        hA_meas (hxy_cont.aestronglyMeasurable measurableSet_Icc)
    exact (integrableOn_mul_continuousOn_oc hA_norm hxy_cont.norm).mono' hmeas
      (Eventually.of_forall fun t ↦ (A t).le_opNorm _)
  have hq_int : IntegrableOn q (Icc 0 T) := (hf_y.sub hf_x).sub hA_comp
  have hy_eq : ∀ t ∈ Icc 0 T, (y t - x t) = (y 0 - x 0) +
      ∫ s in 0..t, (A s (y s - x s) + q s) := by
    intro t ht
    dsimp only [y, x]
    rw [hy_sol.eq_add_intervalIntegral hT hv.integrableOn t ht,
      hx_sol.eq_add_intervalIntegral hT hu.integrableOn t ht]
    have h0 : sirTraj β γ T x₀ u 0 = x₀ := hx_sol.1
    have h0' : sirTraj β γ T x₀ v 0 = x₀ := hy_sol.1
    have hadj : (∫ s in 0..t, (A s (y s - x s) + q s)) =
        (∫ s in 0..t, sirField β γ (y s) (v s)) -
          ∫ s in 0..t, sirField β γ (x s) (u s) := by
      have hsub : (fun s ↦ A s (y s - x s) + q s) =
          fun s ↦ sirField β γ (y s) (v s) - sirField β γ (x s) (u s) := by
        ext s; dsimp only [q, y, x]; abel
      rw [hsub, intervalIntegral.integral_sub]
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hf_y.mono_set (Icc_subset_Icc_right ht.2))
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hf_x.mono_set (Icc_subset_Icc_right ht.2))
    rw [hadj, h0, h0', sub_self, zero_add]; abel_nf; dsimp only [y, x]
  have hdual := ODE.inner_adjoint_sub_eq_integral hT hA_meas hA_norm hq_int
    (integrableOn_zero (μ := volume)) hxy_cont hp_cont hy_eq
    (fun t ht ↦ by
      simpa only [add_zero, sirAdjoint_terminal] using
        sirAdjoint_eq_add_intervalIntegral (β := β) (u := u) hT hγ hx₀ hu.integrableOn t ht)
  have h0_eq : y 0 - x 0 = 0 := by simp [x, y]
  have hT_inner : inner ℝ (p T) (y T - x T) = x T 0 - y T 0 := by
    have hpT : p T = sirTerminalCostate := sirAdjoint_terminal β γ T x₀ u
    rw [hpT, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, sirTerminalCostate_zero,
      sirTerminalCostate_one, sirTerminalCostate_two, PiLp.sub_apply]
    ring
  rw [h0_eq, inner_zero_right, sub_zero, hT_inner] at hdual
  simp only [inner_zero_left, sub_zero] at hdual
  dsimp only [x, y, p]
  rw [hdual]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t _
  have hq_eq : q t =
      (q t - (v t - u t) • sirControlDeriv β (x t)) + (v t - u t) • sirControlDeriv β (x t) := by
    abel
  have hsplit : inner ℝ (p t) (q t) = (-sirSwitchingSignal β γ T x₀ u t) * (v t - u t) +
      inner ℝ (p t) (q t - (v t - u t) • sirControlDeriv β (x t)) := by
    conv_lhs => rw [hq_eq]
    rw [inner_add_right, inner_smul_right, sirSwitchingSignal_eq_neg_inner]
    ring
  simpa only [q, A] using hsplit

private lemma norm_sirTaylorRemainder_le {β γ : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ probSimplex) (hy : y ∈ probSimplex) (u v : ℝ) :
    ‖sirField β γ y v - sirField β γ x u - sirStateJacobian β γ x u (y - x) -
      (v - u) • sirControlDeriv β x‖ ≤
      2 * |β| * |v - u| * (‖y - x‖ + ‖y - x‖) + 2 * |β| * |1 - u| * ‖y - x‖ ^ 2 := by
  have hcoord (i : Fin 3) : |y i - x i| ≤ ‖y - x‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
  have hid : sirField β γ y v - sirField β γ x u - sirStateJacobian β γ x u (y - x) -
      (v - u) • sirControlDeriv β x =
      sirVec (-(β * ((1 - u) * ((y 0 - x 0) * (y 1 - x 1)) -
          (v - u) * ((y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) +
            (y 0 - x 0) * (y 1 - x 1)))))
        (β * ((1 - u) * ((y 0 - x 0) * (y 1 - x 1)) -
          (v - u) * ((y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) +
            (y 0 - x 0) * (y 1 - x 1)))) 0 := by
    ext i; fin_cases i <;> simp [sirStateJacobian_apply, sirControlDeriv_def] <;> ring
  have hy1 : |y 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hy.2.1], coord_le_one_of_mem_probSimplex hy 1⟩
  have hx0 : |x 0| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.1], coord_le_one_of_mem_probSimplex hx 0⟩
  have hlin : |(y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) + (y 0 - x 0) * (y 1 - x 1)| ≤
      ‖y - x‖ + ‖y - x‖ := by
    have hrew : (y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) + (y 0 - x 0) * (y 1 - x 1) =
        (y 0 - x 0) * y 1 + x 0 * (y 1 - x 1) := by ring
    rw [hrew]
    calc |(y 0 - x 0) * y 1 + x 0 * (y 1 - x 1)|
      _ ≤ |(y 0 - x 0) * y 1| + |x 0 * (y 1 - x 1)| := abs_add_le _ _
      _ = |y 0 - x 0| * |y 1| + |x 0| * |y 1 - x 1| := by rw [abs_mul, abs_mul]
      _ ≤ ‖y - x‖ * 1 + 1 * ‖y - x‖ := add_le_add
          (mul_le_mul (hcoord 0) hy1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hx0 (hcoord 1) (abs_nonneg _) zero_le_one)
      _ = ‖y - x‖ + ‖y - x‖ := by ring
  have hquad : |(y 0 - x 0) * (y 1 - x 1)| ≤ ‖y - x‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hcoord 0) (hcoord 1) (abs_nonneg _) (norm_nonneg _)
  rw [hid]
  refine (norm_sirVec_le_add_abs _ _ _).trans ?_
  rw [abs_zero, add_zero, abs_neg]
  set E := (1 - u) * ((y 0 - x 0) * (y 1 - x 1)) -
    (v - u) * ((y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) + (y 0 - x 0) * (y 1 - x 1))
  have hE : |E| ≤ |1 - u| * ‖y - x‖ ^ 2 + |v - u| * (‖y - x‖ + ‖y - x‖) := by
    calc |E|
      _ ≤ |(1 - u) * ((y 0 - x 0) * (y 1 - x 1))| +
          |(v - u) * ((y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) +
            (y 0 - x 0) * (y 1 - x 1))| := abs_sub _ _
      _ = |1 - u| * |(y 0 - x 0) * (y 1 - x 1)| +
          |v - u| * |(y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) +
            (y 0 - x 0) * (y 1 - x 1)| := by rw [abs_mul, abs_mul (v - u)]
      _ ≤ |1 - u| * ‖y - x‖ ^ 2 + |v - u| * (‖y - x‖ + ‖y - x‖) := add_le_add
          (mul_le_mul_of_nonneg_left hquad (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hlin (abs_nonneg _))
  have hβE : |β * E| ≤ |β| * (|1 - u| * ‖y - x‖ ^ 2 + |v - u| * (‖y - x‖ + ‖y - x‖)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hE (abs_nonneg _)
  linarith

/-- Continuous symmetric tent kernel `max 0 (1 - |t - τ| / ε)` centered at `τ` of width `2ε`. -/
noncomputable def tent (τ ε t : ℝ) : ℝ := max 0 (1 - |t - τ| / ε)

private lemma continuous_tent (τ ε : ℝ) : Continuous (tent τ ε) :=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const ε))

private lemma tent_nonneg (τ ε t : ℝ) : 0 ≤ tent τ ε t := le_max_left 0 _

private lemma tent_le_one {τ ε : ℝ} (hε : 0 < ε) (t : ℝ) : tent τ ε t ≤ 1 :=
  max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (t - τ)) hε.le])

private lemma tent_eq_zero_of_abs_ge {τ ε t : ℝ} (hε : 0 < ε) (h : ε ≤ |t - τ|) :
    tent τ ε t = 0 := max_eq_left (by linarith [(one_le_div hε).mpr h])

private lemma integral_tent_subinterval {τ ε : ℝ} (hε : 0 < ε) :
    (∫ t in (τ - ε)..(τ + ε), tent τ ε t) = ε := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_tent τ ε).intervalIntegrable (τ - ε) τ)
    ((continuous_tent τ ε).intervalIntegrable τ (τ + ε))]
  have hL : EqOn (tent τ ε) (fun t ↦ 1 + (t - τ) / ε) (uIcc (τ - ε) τ) := by
    rw [uIcc_of_le (by linarith)]; intro t ht
    have ha : |t - τ| = τ - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
    have hg : 0 ≤ 1 - (τ - t) / ε := by
      linarith [(div_le_one (a := τ - t) (b := ε) hε).mpr (by linarith [ht.1])]
    calc tent τ ε t = 1 - (τ - t) / ε := by simp [tent, ha, max_eq_right hg]
      _ = 1 + (t - τ) / ε := by ring
  have hR : EqOn (tent τ ε) (fun t ↦ 1 - (t - τ) / ε) (uIcc τ (τ + ε)) := by
    rw [uIcc_of_le (by linarith)]; intro t ht
    have ha : |t - τ| = t - τ := abs_of_nonneg (by linarith [ht.1])
    have hg : 0 ≤ 1 - (t - τ) / ε := by
      linarith [(div_le_one (a := t - τ) (b := ε) hε).mpr (by linarith [ht.2])]
    simp [tent, ha, max_eq_right hg]
  have hdL : ∀ t ∈ uIcc (τ - ε) τ,
      HasDerivAt (fun s ↦ s + (s - τ) ^ 2 / (2 * ε)) (1 + (t - τ) / ε) t := fun t _ ↦
    ((hasDerivAt_id' t).add
      ((((hasDerivAt_id' t).sub_const τ).pow 2).div_const (2 * ε))).congr_deriv
      (by field_simp [hε.ne']; ring)
  have hdR : ∀ t ∈ uIcc τ (τ + ε),
      HasDerivAt (fun s ↦ s - (s - τ) ^ 2 / (2 * ε)) (1 - (t - τ) / ε) t := fun t _ ↦
    ((hasDerivAt_id' t).sub
      ((((hasDerivAt_id' t).sub_const τ).pow 2).div_const (2 * ε))).congr_deriv
      (by field_simp [hε.ne']; ring)
  rw [intervalIntegral.integral_congr hL, intervalIntegral.integral_congr hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
      ((continuous_const.add ((continuous_id.sub continuous_const).div_const ε)).intervalIntegrable
        _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
      ((continuous_const.sub ((continuous_id.sub continuous_const).div_const ε)).intervalIntegrable
        _ _)]
  field_simp [hε.ne']; ring

private lemma integral_tent_mul_eq_subinterval {T τ ε : ℝ} {g : ℝ → ℝ}
    (hε : 0 < ε) (hleft : 0 ≤ τ - ε) (hright : τ + ε ≤ T) (hg : IntegrableOn g (Icc 0 T)) :
    (∫ t in 0..T, tent τ ε t * g t) = ∫ t in (τ - ε)..(τ + ε), tent τ ε t * g t := by
  have hfg := hg.continuousOn_mul (continuous_tent τ ε).continuousOn isCompact_Icc
  have hii (a b : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ T) :
      IntervalIntegrable (fun t ↦ tent τ ε t * g t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hfg.mono_set (Icc_subset_Icc ha hb))
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hii 0 (τ - ε) hleft le_rfl (by linarith)) (hii (τ - ε) T (by linarith) hleft le_rfl)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hii (τ - ε) (τ + ε) (by linarith) hleft hright) (hii (τ + ε) T hright (by linarith) le_rfl)
  have hz1 : (∫ t in 0..(τ - ε), tent τ ε t * g t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (by
      rw [uIcc_of_le hleft]; intro t ht; change tent τ ε t * g t = 0
      rw [tent_eq_zero_of_abs_ge hε
        (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]), zero_mul]),
      intervalIntegral.integral_zero]
  have hz2 : (∫ t in (τ + ε)..T, tent τ ε t * g t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (by
      rw [uIcc_of_le hright]; intro t ht; change tent τ ε t * g t = 0
      rw [tent_eq_zero_of_abs_ge hε
        (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]), zero_mul]),
      intervalIntegral.integral_zero]
  linarith

theorem tendsto_inv_mul_integral_tent_of_continuousOn {T τ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hτ : τ ∈ Ioo 0 T) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ t in 0..T, tent τ ε t * g t) (𝓝[>] 0) (𝓝 (g τ)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (hg.continuousAt (Icc_mem_nhds hτ.1 hτ.2)) (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη_pos (lt_min hτ.1 (sub_pos.mpr hτ.2)))] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hleft : 0 ≤ τ - ε := by
    linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hright : τ + ε ≤ T := by
    linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have hε_η : ε ≤ η := hε.2.le.trans (min_le_left _ _)
  have h1 : ε⁻¹ * (∫ t in 0..T, tent τ ε t * g t) - g τ =
      ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), tent τ ε t * (g t - g τ) := by
    rw [integral_tent_mul_eq_subinterval hε_pos hleft hright hg.integrableOn_Icc]
    conv_lhs => rw [show g τ = ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), tent τ ε t * g τ by
      rw [intervalIntegral.integral_mul_const, integral_tent_subinterval hε_pos,
        inv_mul_cancel_left₀ hε_pos.ne']]
    rw [← mul_sub]; congr 1
    rw [← intervalIntegral.integral_sub (f := fun t ↦ tent τ ε t * g t)
      (g := fun t ↦ tent τ ε t * g τ)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        ((hg.integrableOn_Icc.continuousOn_mul (continuous_tent τ ε).continuousOn
          isCompact_Icc).mono_set (Icc_subset_Icc hleft hright)))
      (((continuous_tent τ ε).mul continuous_const).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ ↦ (mul_sub _ _ _).symm
  rw [Real.dist_eq, h1, abs_mul, abs_of_pos (inv_pos.mpr hε_pos)]
  have hbnd : |∫ t in (τ - ε)..(τ + ε), tent τ ε t * (g t - g τ)| ≤
      ∫ t in (τ - ε)..(τ + ε), tent τ ε t * (δ / 2) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t ht ↦ ?_)
      (((continuous_tent τ ε).mul continuous_const).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nonneg τ ε t)]
    refine mul_le_mul_of_nonneg_left ?_ (tent_nonneg τ ε t)
    have hlt : |t - τ| < η := by
      rcases ht.2.eq_or_lt with rfl | ht2
      · rw [add_sub_cancel_left, abs_of_pos hε_pos]; exact hε.2.trans_le (min_le_left _ _)
      · rw [abs_lt]; exact ⟨by linarith [ht.1, hε_η], by linarith [ht2, hε_η]⟩
    simpa only [Real.dist_eq] using (hη hlt).le
  calc ε⁻¹ * |∫ t in (τ - ε)..(τ + ε), tent τ ε t * (g t - g τ)|
    _ ≤ ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), tent τ ε t * (δ / 2) :=
        mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hε_pos.le)
    _ = δ / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_tent_subinterval hε_pos,
          inv_mul_cancel_left₀ hε_pos.ne']
    _ < δ := half_lt_self hδ

theorem ae_tendsto_inv_mul_integral_tent {T : ℝ} {g : ℝ → ℝ}
    (hT : 0 ≤ T) (hg : IntegrableOn g (Icc 0 T)) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 T),
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ t in 0..T, tent τ ε t * g t) (𝓝[>] 0) (𝓝 (g τ)) := by
  rcases hT.eq_or_lt with rfl | _
  · simp [Icc_self]
  let gExt : ℝ → ℝ := (Icc 0 T).indicator g
  have hLDT := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume)
    ((integrable_indicator_iff measurableSet_Icc).mpr hg).locallyIntegrable 1
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hLDT, (by simp [ae_iff, measure_singleton] : ∀ᵐ τ : ℝ, τ ≠ 0),
    (by simp [ae_iff, measure_singleton] : ∀ᵐ τ : ℝ, τ ≠ T)] with τ hτ_avg hτ0 hτT hτ_mem
  have hτ_ioo : τ ∈ Ioo 0 T := ⟨hτ_mem.1.lt_of_ne' hτ0, hτ_mem.2.lt_of_ne hτT⟩
  have havg_tend : Tendsto
      (fun ε : ℝ ↦ ⨍ y in Metric.closedBall τ ε, ‖gExt y - gExt τ‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
    hτ_avg (fun _ : ℝ ↦ τ) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Metric.mem_closedBall, dist_self]; exact mul_nonneg zero_le_one hε.le)
  set r : ℝ := min τ (T - τ)
  have hr_pos : 0 < r := lt_min hτ_ioo.1 (sub_pos.mpr hτ_ioo.2)
  have hnorm_tend : Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), |g t - g τ|) (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa only [mul_zero] using havg_tend.const_mul 2 :
      Tendsto (fun ε : ℝ ↦ 2 * ⨍ y in Metric.closedBall τ ε, ‖gExt y - gExt τ‖ ∂volume)
        (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hleft : 0 ≤ τ - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
    have hright : τ + ε ≤ T := by linarith [hε.2.trans_le (min_le_right _ _)]
    rw [Real.closedBall_eq_Icc, setAverage_eq, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show (τ + ε) - (τ - ε) = 2 * ε by ring, smul_eq_mul,
      show 2 * ((2 * ε)⁻¹ * ∫ x in Icc (τ - ε) (τ + ε), ‖gExt x - gExt τ‖) =
        ε⁻¹ * ∫ x in Icc (τ - ε) (τ + ε), ‖gExt x - gExt τ‖ by field_simp [hε_pos.ne'],
      intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    congr 1; refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have ht0T : t ∈ Icc 0 T := ⟨hleft.trans ht.1, ht.2.trans hright⟩
    simp only [gExt, Set.indicator_of_mem ht0T, Set.indicator_of_mem hτ_mem, Real.norm_eq_abs]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_tend)
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hleft : 0 ≤ τ - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
  have hright : τ + ε ≤ T := by linarith [hε.2.trans_le (min_le_right _ _)]
  have hdiff : ε⁻¹ * (∫ t in 0..T, tent τ ε t * g t) - g τ =
      ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), tent τ ε t * (g t - g τ) := by
    rw [integral_tent_mul_eq_subinterval hε_pos hleft hright hg]
    conv_lhs => rw [show g τ = ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), tent τ ε t * g τ by
      rw [intervalIntegral.integral_mul_const, integral_tent_subinterval hε_pos,
        inv_mul_cancel_left₀ hε_pos.ne']]
    rw [← mul_sub]; congr 1
    rw [← intervalIntegral.integral_sub (f := fun t ↦ tent τ ε t * g t)
      (g := fun t ↦ tent τ ε t * g τ)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        ((hg.continuousOn_mul (continuous_tent τ ε).continuousOn isCompact_Icc).mono_set
          (Icc_subset_Icc hleft hright)))
      (((continuous_tent τ ε).mul continuous_const).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ ↦ (mul_sub _ _ _).symm
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε_pos), ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (((hg.mono_set (Icc_subset_Icc hleft hright)).sub
        (continuousOn_const.integrableOn_Icc)).norm))) (inv_nonneg.mpr hε_pos.le)
  refine Eventually.of_forall fun t _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nonneg τ ε t)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (tent_le_one hε_pos t) (abs_nonneg (g t - g τ))
/-- Localized continuous tent-convex control perturbation `u + η * tent τ ε * (w - u)`. -/
noncomputable def tentVariation (u : ℝ → ℝ) (τ ε η w t : ℝ) : ℝ :=
  u t + η * tent τ ε t * (w - u t)

private lemma tentVariation_mem_Ico {T τ ε η w : ℝ} {u : ℝ → ℝ}
    (hu : ∀ t ∈ Icc 0 T, u t ∈ Ico (0 : ℝ) 1) (hw : w ∈ Ico (0 : ℝ) 1)
    (hε : 0 < ε) (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∀ t ∈ Icc 0 T, tentVariation u τ ε η w t ∈ Ico (0 : ℝ) 1 := by
  intro t ht; set α : ℝ := η * tent τ ε t
  have hα0 : 0 ≤ α := mul_nonneg hη.1.le (tent_nonneg τ ε t)
  have hα1 : α < 1 :=
    (mul_le_mul_of_nonneg_left (tent_le_one hε t) hη.1.le).trans_lt (by linarith [hη.2])
  rw [show tentVariation u τ ε η w t = (1 - α) * u t + α * w by dsimp only [tentVariation, α]; ring]
  refine ⟨add_nonneg (mul_nonneg (by linarith) (hu t ht).1) (mul_nonneg hα0 hw.1), ?_⟩
  have h1 : (1 - α) * u t < (1 - α) * 1 := mul_lt_mul_of_pos_left (hu t ht).2 (by linarith)
  have h2 : α * w ≤ α * 1 := mul_le_mul_of_nonneg_left hw.2.le hα0
  linarith

theorem isAdmissibleControl_tentVariation {T τ ε η w : ℝ} {u : ℝ → ℝ}
    (hu : IsAdmissibleControl T u) (hw : w ∈ Ico (0 : ℝ) 1)
    (hε : 0 < ε) (hη : η ∈ Ioo (0 : ℝ) 1) :
    IsAdmissibleControl T (tentVariation u τ ε η w) :=
  isAdmissibleControl_of_aestronglyMeasurable
    (hu.integrableOn.aestronglyMeasurable.add
      (((continuous_const.mul (continuous_tent τ ε)).aestronglyMeasurable).mul
        (aestronglyMeasurable_const.sub hu.integrableOn.aestronglyMeasurable)))
    (tentVariation_mem_Ico hu.2 hw hε hη)

theorem isClassicalAdmissibleControl_tentVariation {T τ ε η w : ℝ} {u : ℝ → ℝ}
    (hu : IsClassicalAdmissibleControl T u) (hw : w ∈ Ico (0 : ℝ) 1)
    (hε : 0 < ε) (hη : η ∈ Ioo (0 : ℝ) 1) :
    IsClassicalAdmissibleControl T (tentVariation u τ ε η w) :=
  ⟨hu.continuousOn.add ((continuousOn_const.mul (continuous_tent τ ε).continuousOn).mul
    (continuousOn_const.sub hu.continuousOn)), tentVariation_mem_Ico hu.2 hw hε hη⟩

theorem integrableOn_comp_tentVariation {T τ ε η w : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {u : ℝ → ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) (hu : IsAdmissibleControl T u)
    (hcu : IntegrableOn (fun t ↦ c (u t)) (Icc 0 T)) (hw : w ∈ Ico (0 : ℝ) 1)
    (hε : 0 < ε) (hη : η ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ c (tentVariation u τ ε η w t)) (Icc 0 T) := by
  have hv := isAdmissibleControl_tentVariation (τ := τ) hu hw hε hη
  have hc_ico : ContinuousOn c (Ico 0 1) := hc.continuousOn.mono hc.Ico_subset
  let u₀ := hv.integrableOn.aestronglyMeasurable.mk _
  have hu₀_meas : Measurable u₀ := hv.integrableOn.aestronglyMeasurable.measurable_mk
  have hu₀_ae : tentVariation u τ ε η w =ᵐ[volume.restrict (Icc 0 T)] u₀ :=
    hv.integrableOn.aestronglyMeasurable.ae_eq_mk
  let u₁ : ℝ → Ico (0 : ℝ) 1 := fun t ↦
    ⟨if u₀ t ∈ Ico (0 : ℝ) 1 then u₀ t else 0, by
      split_ifs with h
      · exact h
      · exact left_mem_Ico.mpr zero_lt_one⟩
  have hu₁_meas : Measurable u₁ :=
    (Measurable.ite (hu₀_meas measurableSet_Ico) hu₀_meas measurable_const).subtype_mk
  have hc_sub : Measurable (fun x : Ico (0 : ℝ) 1 ↦ c x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hc_ico).measurable
  have hm : AEStronglyMeasurable (fun t ↦ c (tentVariation u τ ε η w t))
      (volume.restrict (Icc 0 T)) :=
    (hc_sub.comp hu₁_meas).aestronglyMeasurable.congr
      ((hu₀_ae.and (ae_restrict_of_forall_mem measurableSet_Icc hv.2)).mono fun t ⟨h1, h2⟩ ↦ by
        have ht0 : u₀ t ∈ Ico (0 : ℝ) 1 := h1 ▸ h2
        dsimp only [Function.comp_apply, u₁]; split_ifs; exact congrArg c h1.symm)
  refine (hcu.add (continuousOn_const (c := c w).integrableOn_Icc)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (hc.nonneg_of_mem_Ico (hv.2 t ht))]
  set α : ℝ := η * tent τ ε t
  have hα0 : 0 ≤ α := mul_nonneg hη.1.le (tent_nonneg τ ε t)
  have hα1 : α ≤ 1 :=
    (mul_le_mul_of_nonneg_left (tent_le_one hε t) hη.1.le).trans (by linarith [hη.2])
  have hconv := hc.convexOn_Ico.2 (hu.2 t ht) hw (by linarith : 0 ≤ 1 - α) hα0 (by ring)
  simp only [smul_eq_mul, Pi.add_apply] at hconv ⊢
  rw [show tentVariation u τ ε η w t = (1 - α) * u t + α * w by dsimp only [tentVariation, α]; ring]
  nlinarith [hc.nonneg_of_mem_Ico (hu.2 t ht), hc.nonneg_of_mem_Ico hw]

private lemma integrableOn_sirTaylorRemainder {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u v : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IsAdmissibleControl T u) (hv : IsAdmissibleControl T v) :
    IntegrableOn (fun t ↦
      sirField β γ (sirTraj β γ T x₀ v t) (v t) - sirField β γ (sirTraj β γ T x₀ u t) (u t) -
        sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)
          (sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t) -
        (v t - u t) • sirControlDeriv β (sirTraj β γ T x₀ u t)) (Icc 0 T) := by
  have hx_cont :=
    (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu.integrableOn).continuousOn hT
  have hy_cont :=
    (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hv.integrableOn).continuousOn hT
  have hxy_cont := hy_cont.sub hx_cont
  have hA_comp : IntegrableOn (fun t ↦ sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)
      (sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t)) (Icc 0 T) := by
    have hm : AEStronglyMeasurable (fun t ↦ sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)
        (sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t)) (volume.restrict (Icc 0 T)) :=
      (ContinuousLinearMap.isBoundedBilinearMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3)))).continuous.comp_aestronglyMeasurable₂
        (sirStateJacobian_aestronglyMeasurable β γ T hx_cont hu.integrableOn)
        (hxy_cont.aestronglyMeasurable measurableSet_Icc)
    exact (integrableOn_mul_continuousOn_oc
      (integrableOn_norm_sirStateJacobian β γ T hT hγ hx₀ hu.integrableOn)
      hxy_cont.norm).mono' hm (Eventually.of_forall fun t ↦
        (sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).le_opNorm _)
  have hcd_cont : ContinuousOn (fun t ↦ sirControlDeriv β (sirTraj β γ T x₀ u t)) (Icc 0 T) := by
    have h01 : ContinuousOn
        (fun t ↦ β * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1) (Icc 0 T) :=
      (continuousOn_const.mul ((ocCoordCLM 0).continuous.comp_continuousOn hx_cont)).mul
        ((ocCoordCLM 1).continuous.comp_continuousOn hx_cont)
    exact continuousOn_sirVec_iff.mpr ⟨h01,
      (continuousOn_const (c := (-1 : ℝ)).mul h01).congr fun _ _ ↦ by simp [Pi.mul_apply],
      continuousOn_const⟩
  exact (((integrableOn_sirField_of_continuousOn_oc β γ hv.integrableOn hy_cont).sub
    (integrableOn_sirField_of_continuousOn_oc β γ hu.integrableOn hx_cont)).sub hA_comp).sub
    ((hv.integrableOn.sub hu.integrableOn).smul_continuousOn hcd_cont isCompact_Icc)

private lemma integrableOn_inner_continuousOn_oc {T : ℝ} {p r : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : ContinuousOn p (Icc 0 T)) (hr : IntegrableOn r (Icc 0 T)) :
    IntegrableOn (fun t ↦ inner ℝ (p t) (r t)) (Icc 0 T) := by
  have hc (i : Fin 3) : IntegrableOn (fun t ↦ r t i * p t i) (Icc 0 T) :=
    integrableOn_mul_continuousOn_oc ((ocCoordCLM i).integrable_comp hr)
      ((ocCoordCLM i).continuous.comp_continuousOn hp)
  refine (((hc 0).add (hc 1)).add (hc 2)).congr
    (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem tent_variation_integral_nonneg {β γ lam T τ ε w : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D) (hu : IsAdmissibleControl T u)
    (hcu : IntegrableOn (fun t ↦ c (u t)) (Icc 0 T))
    (hleft : 0 ≤ τ - ε) (hright : τ + ε ≤ T) (hε : 0 < ε) (hw : w ∈ Ico (0 : ℝ) 1)
    (hopt : ∀ η ∈ Ioo (0 : ℝ) 1,
      sirObjective lam T c (sirTraj β γ T x₀ u) u ≤
        sirObjective lam T c (sirTraj β γ T x₀ (tentVariation u τ ε η w))
          (tentVariation u τ ε η w)) :
    0 ≤ ∫ t in 0..T, tent τ ε t *
      ((lam * c w - sirSwitchingSignal β γ T x₀ u t * w) -
        (lam * c (u t) - sirSwitchingSignal β γ T x₀ u t * u t)) := by
  let x := sirTraj β γ T x₀ u; let p := sirAdjoint β γ T x₀ u
  let ψ := sirSwitchingSignal β γ T x₀ u
  have hx_mem := sirTraj_mem_probSimplex (β := β) hT.le hγ hx₀ hu.integrableOn
  have hp_cont := continuousOn_sirAdjoint (β := β) hT.le hγ hx₀ hu.integrableOn
  obtain ⟨Mp₀, hMp₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont.norm
  set Mp : ℝ := max Mp₀ 0
  set C₁ : ℝ := 2 * |β| * Real.exp ((4 * |β| + 2 * |γ|) * T)
  set C₂ : ℝ := Mp * (4 * |β| * C₁ * ε ^ 2 + 2 * |β| * C₁ ^ 2 * ε ^ 2 * T)
  have htent_int : (∫ t in 0..T, tent τ ε t) = ε := by
    have h1 := integral_tent_mul_eq_subinterval (g := fun _ ↦ (1 : ℝ)) hε hleft hright
      (continuousOn_const.integrableOn_Icc)
    simp only [mul_one] at h1; exact h1.trans (integral_tent_subinterval hε)
  have hψ_cont := continuousOn_sirSwitchingSignal (β := β) hT.le hγ hx₀ hu.integrableOn
  set I : ℝ := ∫ t in 0..T, tent τ ε t * ((lam * c w - ψ t * w) - (lam * c (u t) - ψ t * u t))
  have hquad_le : ∀ η ∈ Ioo (0 : ℝ) 1, -C₂ * η ≤ I := by
    intro η hη
    let v := tentVariation u τ ε η w; let y := sirTraj β γ T x₀ v
    have hv := isAdmissibleControl_tentVariation (τ := τ) hu hw hε hη
    have hcv := integrableOn_comp_tentVariation (τ := τ) hc hu hcu hw hε hη
    have hy_mem := sirTraj_mem_probSimplex (β := β) hT.le hγ hx₀ hv.integrableOn
    have hv_sub : ∀ t ∈ Icc 0 T, |v t - u t| ≤ η * tent τ ε t := fun t ht ↦ by
      rw [show v t - u t = η * tent τ ε t * (w - u t) by dsimp only [v, tentVariation]; ring,
        abs_mul, abs_mul, abs_of_pos hη.1, abs_of_nonneg (tent_nonneg τ ε t)]
      have hwu : |w - u t| ≤ 1 := abs_le.mpr
        ⟨by linarith [hw.1, (hu.2 t ht).2], by linarith [hw.2, (hu.2 t ht).1]⟩
      nlinarith [mul_nonneg hη.1.le (tent_nonneg τ ε t)]
    have hL1_le : (∫ s in 0..T, |v s - u s|) ≤ η * ε := by
      have h1 := intervalIntegral.integral_mono_on (f := fun s ↦ |v s - u s|)
        (g := fun s ↦ η * tent τ ε s) hT.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (hv.integrableOn.sub hu.integrableOn).norm)
        ((continuous_const.mul (continuous_tent τ ε)).intervalIntegrable 0 T) hv_sub
      rwa [intervalIntegral.integral_const_mul, htent_int] at h1
    have hyx_le : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ C₁ * (η * ε) := fun t ht ↦ by
      calc ‖y t - x t‖
        _ ≤ (2 * |β| * ∫ s in 0..T, |v s - u s|) * Real.exp ((4 * |β| + 2 * |γ|) * t) :=
            integrableOn_sirTraj_norm_bound hT.le hγ hx₀ hu hv t ht
        _ ≤ (2 * |β| * (η * ε)) * Real.exp ((4 * |β| + 2 * |γ|) * T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL1_le (by positivity))
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
                (by linarith [abs_nonneg β, abs_nonneg γ])))
              (Real.exp_nonneg _)
              (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg β)) (mul_nonneg hη.1.le hε.le))
        _ = C₁ * (η * ε) := by dsimp only [C₁]; ring
    let rem : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      sirField β γ (y t) (v t) - sirField β γ (x t) (u t) -
        sirStateJacobian β γ (x t) (u t) (y t - x t) - (v t - u t) • sirControlDeriv β (x t)
    have hrem_int_le : (∫ t in 0..T, inner ℝ (p t) (rem t)) ≤ C₂ * η ^ 2 := by
      have hii_l : IntervalIntegrable (fun t ↦ inner ℝ (p t) (rem t)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (integrableOn_inner_continuousOn_oc hp_cont
            (integrableOn_sirTaylorRemainder hT.le hγ hx₀ hu hv))
      have hii_r : IntervalIntegrable (fun t ↦ Mp * (4 * |β| * C₁ * η ^ 2 * ε * tent τ ε t +
          2 * |β| * C₁ ^ 2 * η ^ 2 * ε ^ 2)) volume 0 T :=
        (continuous_const.mul ((continuous_const.mul (continuous_tent τ ε)).add
          continuous_const)).intervalIntegrable 0 T
      refine (intervalIntegral.integral_mono_on hT.le hii_l hii_r fun t ht ↦ ?_).trans_eq ?_
      · have hu1 : |1 - u t| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr (hu.lt_one ht).le)]; linarith [hu.nonneg ht]
        have hyx := hyx_le t ht; have hvu := hv_sub t ht
        have hsq : ‖y t - x t‖ ^ 2 ≤ (C₁ * (η * ε)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx 2
        have h0a : 0 ≤ 2 * |β| * (η * tent τ ε t) :=
          mul_nonneg (mul_nonneg zero_le_two (abs_nonneg β))
            (mul_nonneg hη.1.le (tent_nonneg τ ε t))
        have hrem_b : ‖rem t‖ ≤
            4 * |β| * C₁ * η ^ 2 * ε * tent τ ε t + 2 * |β| * C₁ ^ 2 * η ^ 2 * ε ^ 2 := by
          have ht1 : 2 * |β| * |v t - u t| * (‖y t - x t‖ + ‖y t - x t‖) ≤
              2 * |β| * (η * tent τ ε t) * (C₁ * (η * ε) + C₁ * (η * ε)) := by gcongr
          have ht2 : 2 * |β| * |1 - u t| * ‖y t - x t‖ ^ 2 ≤ 2 * |β| * 1 * (C₁ * (η * ε)) ^ 2 := by
            gcongr
          calc ‖rem t‖
            _ ≤ 2 * |β| * |v t - u t| * (‖y t - x t‖ + ‖y t - x t‖) +
                2 * |β| * |1 - u t| * ‖y t - x t‖ ^ 2 :=
                norm_sirTaylorRemainder_le (hx_mem t ht) (hy_mem t ht) (u t) (v t)
            _ ≤ _ := add_le_add ht1 ht2
            _ = _ := by ring
        have hp_le : ‖p t‖ ≤ Mp :=
          (by simpa only [Real.norm_eq_abs, abs_norm] using hMp₀ t ht : ‖p t‖ ≤ Mp₀).trans
            (le_max_left Mp₀ 0)
        exact (real_inner_le_norm _ _).trans
          (mul_le_mul hp_le hrem_b (norm_nonneg _) (le_max_right Mp₀ 0))
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (f := fun t ↦ 4 * |β| * C₁ * η ^ 2 * ε * tent τ ε t)
            (g := fun _ ↦ 2 * |β| * C₁ ^ 2 * η ^ 2 * ε ^ 2)
            ((continuous_const.mul (continuous_tent τ ε)).intervalIntegrable 0 T)
            continuousOn_const.intervalIntegrable,
          intervalIntegral.integral_const_mul, htent_int, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
        dsimp only [C₂]; ring
    have hcost_le : lam * ((∫ t in 0..T, c (v t)) - ∫ t in 0..T, c (u t)) ≤
        η * ∫ t in 0..T, tent τ ε t * (lam * c w - lam * c (u t)) := by
      rw [← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hcv)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hcu)]
      have hm := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on
        (f := fun t ↦ c (v t) - c (u t)) (g := fun t ↦ η * tent τ ε t * (c w - c (u t))) hT.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hcv.sub hcu))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (((continuousOn_const (c := c w).integrableOn_Icc).sub hcu).continuousOn_mul
            (continuous_const.mul (continuous_tent τ ε)).continuousOn isCompact_Icc))
        fun t ht ↦ by
          set α : ℝ := η * tent τ ε t
          have hα0 : 0 ≤ α := mul_nonneg hη.1.le (tent_nonneg τ ε t)
          have hα1 : α ≤ 1 :=
            (mul_le_mul_of_nonneg_left (tent_le_one hε t) hη.1.le).trans (by linarith [hη.2])
          have hconv := hc.convexOn_Ico.2 (hu.2 t ht) hw (by linarith : 0 ≤ 1 - α) hα0 (by ring)
          simp only [smul_eq_mul] at hconv
          rw [show v t = (1 - α) * u t + α * w by dsimp only [v, tentVariation, α]; ring]
          linarith) hlam.le
      refine hm.trans_eq ?_
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    have hadj := terminal_susceptible_sub_eq_adjoint_pairing (β := β) hT.le hγ hx₀ hu hv
    have hobj := hopt η hη
    rw [sirObjective_def, sirObjective_def, sirTraj_zero, sirTraj_zero] at hobj
    have hadj_split : x T 0 - y T 0 =
        (∫ t in 0..T, (-ψ t) * (v t - u t)) + ∫ t in 0..T, inner ℝ (p t) (rem t) := by
      dsimp only [x, y, ψ, p, rem] at hadj ⊢
      rw [hadj, intervalIntegral.integral_add (f := fun t ↦ (-ψ t) * (v t - u t))
        (g := fun t ↦ inner ℝ (p t) (rem t))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          ((hv.integrableOn.sub hu.integrableOn).continuousOn_mul hψ_cont.neg isCompact_Icc))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (integrableOn_inner_continuousOn_oc hp_cont
            (integrableOn_sirTaylorRemainder hT.le hγ hx₀ hu hv)))]
    have hlin_eq : (∫ t in 0..T, (-ψ t) * (v t - u t)) +
        η * ∫ t in 0..T, tent τ ε t * (lam * c w - lam * c (u t)) = η * I := by
      have h1 : (∫ t in 0..T, (-ψ t) * (v t - u t)) =
          η * ∫ t in 0..T, tent τ ε t * (-ψ t * w - -ψ t * u t) := by
        rw [← smul_eq_mul, ← intervalIntegral.integral_smul]
        congr 1; ext t; dsimp only [v, tentVariation, smul_eq_mul]; ring
      have hint0 : IntegrableOn (fun t ↦ -ψ t * w - -ψ t * u t) (Icc 0 T) :=
        Integrable.congr (f := fun t ↦ (-ψ t) * (w - u t)) (g := fun t ↦ -ψ t * w - -ψ t * u t)
          (((continuousOn_const (c := w).integrableOn_Icc).sub hu.integrableOn).continuousOn_mul
            hψ_cont.neg isCompact_Icc)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ by ring)
      have hint1 : IntegrableOn (fun t ↦ tent τ ε t * (-ψ t * w - -ψ t * u t)) (Icc 0 T) :=
        hint0.continuousOn_mul (continuous_tent τ ε).continuousOn isCompact_Icc
      rw [h1, ← mul_add, ← intervalIntegral.integral_add
        (f := fun t ↦ tent τ ε t * (-ψ t * w - -ψ t * u t))
        (g := fun t ↦ tent τ ε t * (lam * c w - lam * c (u t)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hint1)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (((continuousOn_const (c := lam * c w).integrableOn_Icc).sub
            (hcu.const_mul lam)).continuousOn_mul
            (continuous_tent τ ε).continuousOn isCompact_Icc))]
      congr 1; dsimp only [I]; congr 1; ext t; ring
    have hcomb : 0 ≤ (x T 0 - y T 0) + lam * ((∫ t in 0..T, c (v t)) - ∫ t in 0..T, c (u t)) := by
      dsimp only [x, y]; linarith
    have hη_ineq : 0 ≤ η * I + C₂ * η ^ 2 := by linarith
    have hdiv : 0 ≤ I + C₂ * η := by
      have := mul_le_mul_of_nonneg_left hη_ineq (inv_nonneg.mpr hη.1.le)
      have h_id : η⁻¹ * (η * I + C₂ * η ^ 2) = I + C₂ * η := by field_simp [hη.1.ne']
      linarith
    linarith [hdiv]
  have hlim : Tendsto (fun η : ℝ ↦ -C₂ * η) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun η : ℝ ↦ -C₂ * η) (𝓝[>] (0 : ℝ)) (𝓝 (-C₂ * (0 : ℝ))) :=
      (tendsto_const_nhds (x := -C₂)).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rwa [mul_zero] at h0
  exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun η hη ↦ hquad_le η hη)
end SensitivityAndKKT
end Papers.arxiv_2311_05738
