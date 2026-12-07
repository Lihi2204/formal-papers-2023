module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v2), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2312_06625.StationaryMFGSetup
public import Papers.arxiv_2312_06625.TorusPeriodicSetup

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# One-Dimensional Stationary MFG Concrete Example and Trigonometric RKHS Instantiation

This module formalizes the one-dimensional periodic stationary mean field game (MFG) concrete
example, its explicit stationary density formula `m^*(x) = \sqrt{V^*(x) - \overline{H}^*}`, the
sharp necessary and sufficient condition for existence and smoothness of the explicit solution
together with smooth periodic counterexamples when that condition fails, the two-level and
finite-dimensional RKHS optimal recovery formulations with quadratic penalty relaxation, and a
complete concrete periodic trigonometric RKHS instantiation from Subsection `\ref{sub:concex}` of
Guo, Mou, Yang, and Zhou, "Decoding Mean Field Games from Population and Environment Observations
By Gaussian Processes" (`arXiv:2312.06625v2`), under standard Lean axioms.

## Main declarations

* `SolvesOneDimStationaryMFG`, `oneDimExplicitDensity`,
  `solvesOneDimStationaryMFG_explicit_smooth`:
  1-periodic one-dimensional stationary MFG system `\eqref{1dsmfg}` on `\mathbb{R}`, explicit
  density `m^*(x) = \sqrt{V(x) - \overline{H}}`, periodic interval-integral shift invariance,
  `UnitAddTorus (Fin 1)` Haar integral bridge, and `C^\infty` explicit solution theorem when
  `\overline{H} < V(x)` everywhere.
* `strictAntiOn_integral_oneDimExplicitDensity`, `existsUnique_hbar_oneDimStationaryMFG`,
  `existsUnique_smooth_explicit_iff_integral_lt_one`,
  `counterexample_oneDimExplicit_non_differentiable`, `counterexample_oneDimExplicit_no_hbar`:
  strict antitone dependence of
  `\overline{H} \mapsto \int_0^1 \sqrt{V(x) - \overline{H}}\,\mathrm{d}x`, sharp characterization
  `\int_0^1 \sqrt{V(x) - \inf V}\,\mathrm{d}x < 1` for smooth explicit solvability, and smooth
  periodic counterexamples exhibiting boundary non-differentiability and nonexistence of
  `\overline{H}`.
* `oneDimOptObjective`, `IsOneDimOptFeasible`, `oneDimPhiU`, `oneDimPhiM`, `oneDimPhiV`,
  `IsOneDimFinFeasible`, `oneDimFinObjective`, `oneDimRelaxObjective`,
  `oneDimOptObjective_dualInterpolant_eq`, `isOneDimOptFeasible_dualInterpolant_iff`,
  `oneDimRelaxObjective_eq_of_feasible`:
  optimal recovery formulation `\eqref{1ssmfgoptpk}`, two-level reduction `\eqref{1ssmfgopt2lvpk}`,
  finite-dimensional Gram formulation `\eqref{1ssmfgoptfnpk}`, and relaxation `\eqref{relax1D}`.
* `TrigOneDimRKHS`, `trigD1`, `trigD2`, `trigOneDimOptRecovery_witness`:
  concrete 3-dimensional smooth 1-periodic trigonometric RKHS equipped with genuine first- and
  second-derivative continuous linear functionals and strictly positive-definite dual Gram
  matrices.

## Source correspondence

* Subsection `\ref{sub:concex}` (`arXiv:2312.06625v2`, lines 531–612): `\eqref{1dsmfg}`,
  `\eqref{1ssmfgoptpk}`, `\eqref{1ssmfgopt2lvpk}`, `\eqref{1ssmfgoptfnpk}`, and `\eqref{relax1D}`.

## Formalization Notes

* **Explicit solution smoothness (`main.tex`, line 545; Erratum 2 in
  `README.md#formalization-notes`)**: For a smooth
  1-periodic potential `V^*`, the paper states without qualification that `\eqref{1dsmfg}` admits
  a smooth solution `(0, \sqrt{V^* - \overline{H}^*}, \overline{H}^*)` with
  `\int_{\mathbb{T}} \sqrt{V^* - \overline{H}^*}\mathrm{d}x = 1`. In fact, a constant
  `\overline{H}^* < \min V^*` giving `\int_0^1 \sqrt{V^*(x) - \overline{H}^*}\mathrm{d}x = 1`
  exists if and only if `\int_0^1 \sqrt{V^*(x) - \min V^*}\mathrm{d}x < 1`
  (`existsUnique_smooth_explicit_iff_integral_lt_one`). At the critical threshold
  `V^*(x) = (\pi^2 / 8)(1 + \cos(2\pi x))`, `\overline{H}^* = 0` is uniquely forced and
  `m^*(x) = (\pi / 2)|\cos(\pi x)|` fails to be differentiable at `x = 1/2`
  (`counterexample_oneDimExplicit_non_differentiable`); above the threshold, e.g.
  `V^*(x) = 2\pi^2(1 + \cos(2\pi x))`, no `\overline{H}^*` with `V^* - \overline{H}^* \ge 0` can
  normalize the integral to `1` (`counterexample_oneDimExplicit_no_hbar`).
* **Subscript notation (`main.tex`, lines 571, 598, 608)**: Equations `\eqref{1ssmfgopt2lvpk}`,
  `\eqref{1ssmfgoptfnpk}`, and `\eqref{relax1D}` write
  `|\Sigma^{-1}(\boldsymbol{v} - \boldsymbol{V}^o)|^2` as shorthand for the observation block
  `|\Sigma^{-1}(\boldsymbol{v}^{(2)} - \boldsymbol{V}^o)|^2` matching `\eqref{1ssmfgoptpk}`
  (`\boldsymbol{V}(\boldsymbol{x}^{o,1}) - \boldsymbol{V}^o`
  `= \boldsymbol{v}^{(2)} - \boldsymbol{V}^o`).
  Both `oneDimFinObjective` and `oneDimRelaxObjective` use `oneDimV2 v` (`\boldsymbol{v}^{(2)}`),
  making `oneDimOptObjective_dualInterpolant_eq` an exact identity with `\eqref{1ssmfgoptpk}`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2312_06625

/-! ### 1. One-Dimensional Stationary Periodic MFG System `\eqref{1dsmfg}` and Explicit Solution -/

section OneDimSystem

/-- One-dimensional 1-periodic stationary MFG system on `ℝ` representing the unit torus
`𝕋 ≅ [0, 1)`: periodicity `u(x + 1) = u(x)` and `m(x + 1) = m(x)`, `C^2`/`C^1` regularity, the
Hamilton–Jacobi equation `(u_x)^2 / 2 + V = m^2 + Hbar`, the Fokker–Planck equation
`-(m u_x)_x = 0`, and unit-mass / zero-mean normalizations `∫_0^1 m = 1`, `∫_0^1 u = 0`. -/
def SolvesOneDimStationaryMFG (V u m : ℝ → ℝ) (Hbar : ℝ) : Prop :=
  (Function.Periodic u 1 ∧ Function.Periodic m 1) ∧
  (ContDiff ℝ 2 u ∧ ContDiff ℝ 1 m) ∧
  (∀ x : ℝ, (deriv u x) ^ 2 / 2 + V x = (m x) ^ 2 + Hbar) ∧
  (∀ x : ℝ, -deriv (fun y ↦ m y * deriv u y) x = 0) ∧
  ((∫ x in (0 : ℝ)..1, m x) = 1 ∧ (∫ x in (0 : ℝ)..1, u x) = 0)

/-- Definitional equation for `SolvesOneDimStationaryMFG`. -/
theorem SolvesOneDimStationaryMFG_def (V u m : ℝ → ℝ) (Hbar : ℝ) :
    SolvesOneDimStationaryMFG V u m Hbar =
      ((Function.Periodic u 1 ∧ Function.Periodic m 1) ∧
      (ContDiff ℝ 2 u ∧ ContDiff ℝ 1 m) ∧
      (∀ x : ℝ, (deriv u x) ^ 2 / 2 + V x = (m x) ^ 2 + Hbar) ∧
      (∀ x : ℝ, -deriv (fun y ↦ m y * deriv u y) x = 0) ∧
      ((∫ x in (0 : ℝ)..1, m x) = 1 ∧ (∫ x in (0 : ℝ)..1, u x) = 0)) := by rfl

/-- Characterization of `SolvesOneDimStationaryMFG` in terms of periodicity, regularity, PDE
equations, and unit-period integral normalizations. -/
@[simp]
theorem SolvesOneDimStationaryMFG_iff (V u m : ℝ → ℝ) (Hbar : ℝ) :
    SolvesOneDimStationaryMFG V u m Hbar ↔
      (Function.Periodic u 1 ∧ Function.Periodic m 1) ∧
      (ContDiff ℝ 2 u ∧ ContDiff ℝ 1 m) ∧
      (∀ x : ℝ, (deriv u x) ^ 2 / 2 + V x = (m x) ^ 2 + Hbar) ∧
      (∀ x : ℝ, -deriv (fun y ↦ m y * deriv u y) x = 0) ∧
      ((∫ x in (0 : ℝ)..1, m x) = 1 ∧ (∫ x in (0 : ℝ)..1, u x) = 0) := Iff.rfl

/-- Any 1-periodic function on `ℝ` induces an `IsLatticePeriodic` function on `Fin 1 → ℝ`. -/
theorem isLatticePeriodic_of_periodic_one {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    IsLatticePeriodic (fun x : Fin 1 → ℝ ↦ f (x 0)) := by
  rw [IsLatticePeriodic_iff]
  intro k x
  change f (x 0 + (k 0 : ℝ)) = f (x 0)
  simpa using hf.int_mul (k 0) (x 0)

/-- Periodic invariance of the unit-length normalization integrals in
`SolvesOneDimStationaryMFG`: over any interval `[t, t + 1]`, `∫_t^{t+1} m = 1` and
`∫_t^{t+1} u = 0`. -/
theorem solvesOneDimStationaryMFG_intervalIntegral_shift {V u m : ℝ → ℝ} {Hbar : ℝ}
    (hsol : SolvesOneDimStationaryMFG V u m Hbar) (t : ℝ) :
    (∫ x in t..(t + 1), m x) = 1 ∧ (∫ x in t..(t + 1), u x) = 0 := by
  rcases hsol with ⟨⟨hu_per, hm_per⟩, -, -, -, hm_int, hu_int⟩
  have hm_shift := hm_per.intervalIntegral_add_eq t 0
  have hu_shift := hu_per.intervalIntegral_add_eq t 0
  simp only [zero_add] at hm_shift hu_shift
  exact ⟨hm_shift.trans hm_int, hu_shift.trans hu_int⟩

/-- Integrating a function on the one-dimensional torus `UnitAddTorus (Fin 1)` against its Haar
probability measure agrees with the interval integral of its periodic lift on `0..1`. -/
theorem integral_unitAddTorus_finOne_eq_intervalIntegral (g : UnitAddTorus (Fin 1) → ℝ) :
    (∫ z : UnitAddTorus (Fin 1), g z) =
      ∫ x in (0 : ℝ)..1, torusLift g (fun _ : Fin 1 ↦ x) := by
  let e₁ : UnitAddTorus (Fin 1) ≃ᵐ UnitAddCircle :=
    MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have hmp₁ : MeasurePreserving e₁ volume volume := by
    have hvol : (volume : Measure (UnitAddTorus (Fin 1))) =
        Measure.pi fun _ : Fin 1 ↦ (volume : Measure UnitAddCircle) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      exact congrArg Measure.pi (funext fun _ ↦ by simp [AddCircle.volume_eq_smul_haarAddCircle])
    rw [hvol]
    exact MeasureTheory.measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)
  let e₂ : UnitAddCircle ≃ᵐ Set.Ioc (0 : ℝ) (0 + 1) := AddCircle.measurableEquivIoc 1 0
  have hmp₂ : MeasurePreserving e₂ volume (Measure.comap Subtype.val volume) :=
    AddCircle.measurePreserving_equivIoc (T := 1)
  rw [← hmp₁.symm.integral_comp' g, ← hmp₂.symm.integral_comp' (fun w ↦ g (e₁.symm w))]
  have hfun : (fun x : Set.Ioc (0 : ℝ) (0 + 1) ↦ g (e₁.symm (e₂.symm x))) =
      fun x : Set.Ioc (0 : ℝ) (0 + 1) ↦ torusLift g (fun _ : Fin 1 ↦ (x : ℝ)) := by
    funext x; simp only [torusLift_apply]; congr 1
  rw [hfun, integral_subtype_comap measurableSet_Ioc (fun x : ℝ ↦ torusLift g (fun _ ↦ x)),
    zero_add, ← intervalIntegral.integral_of_le zero_le_one]

/-- Explicit stationary density candidate `m^*(x) = \sqrt{V(x) - \overline{H}}` for the
one-dimensional stationary MFG with zero value function `u^* = 0`. -/
def oneDimExplicitDensity (V : ℝ → ℝ) (Hbar : ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (V x - Hbar)

/-- Definitional equation for `oneDimExplicitDensity`. -/
theorem oneDimExplicitDensity_def (V : ℝ → ℝ) (Hbar : ℝ) :
    oneDimExplicitDensity V Hbar = fun x ↦ Real.sqrt (V x - Hbar) := by rfl

/-- Pointwise evaluation of `oneDimExplicitDensity`. -/
@[simp, grind =]
theorem oneDimExplicitDensity_apply (V : ℝ → ℝ) (Hbar x : ℝ) :
    oneDimExplicitDensity V Hbar x = Real.sqrt (V x - Hbar) := by rfl

/-- Periodicity of `oneDimExplicitDensity V Hbar` when `V` is 1-periodic. -/
theorem periodic_oneDimExplicitDensity {V : ℝ → ℝ} (hV : Function.Periodic V 1) (Hbar : ℝ) :
    Function.Periodic (oneDimExplicitDensity V Hbar) 1 :=
  fun x ↦ by simp [hV x]

/-- When `V` is smooth and 1-periodic, `Hbar < V x` everywhere on `ℝ`, and
`∫_0^1 \sqrt{V(x) - Hbar}\,\mathrm{d}x = 1`, the explicit density `oneDimExplicitDensity V Hbar`
is `C^∞` and `(0, oneDimExplicitDensity V Hbar, Hbar)` solves `SolvesOneDimStationaryMFG`. -/
theorem solvesOneDimStationaryMFG_explicit_smooth {V : ℝ → ℝ} {Hbar : ℝ}
    (hV_per : Function.Periodic V 1) (hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V)
    (hpos : ∀ x : ℝ, Hbar < V x)
    (hmass : (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V Hbar x) = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (oneDimExplicitDensity V Hbar) ∧
      SolvesOneDimStationaryMFG V 0 (oneDimExplicitDensity V Hbar) Hbar := by
  have hm_smooth : ContDiff ℝ (⊤ : ℕ∞) (oneDimExplicitDensity V Hbar) := by
    rw [oneDimExplicitDensity_def]
    exact (hV_smooth.sub contDiff_const).sqrt fun x ↦ sub_ne_zero.mpr (ne_of_gt (hpos x))
  refine ⟨hm_smooth, ⟨⟨fun _ ↦ rfl, periodic_oneDimExplicitDensity hV_per Hbar⟩,
    ⟨contDiff_const, hm_smooth.of_le (by norm_cast)⟩,
    ?_, ?_, hmass, intervalIntegral.integral_zero⟩⟩
  · intro x
    simp only [Pi.zero_def, deriv_const, oneDimExplicitDensity_apply,
      Real.sq_sqrt (sub_nonneg.mpr (le_of_lt (hpos x)))]
    ring
  · intro x
    simp [Pi.zero_def]

/-! ### 2. Sharp Solvability Criterion for `\overline{H}^*` and Smooth Counterexamples -/

private theorem abs_sqrt_sub_sqrt_le (a b : ℝ) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hle : ∀ u v : ℝ, v ≤ u → |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
    intro u v huv
    have hsub : 0 ≤ u - v := sub_nonneg.mpr huv
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt huv)), abs_of_nonneg hsub,
      sub_le_iff_le_add]
    by_cases hu : u ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos hu]
      exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · push Not at hu
      by_cases hv : v ≤ 0
      · rw [Real.sqrt_eq_zero_of_nonpos hv, add_zero]; exact Real.sqrt_le_sqrt (by linarith)
      · push Not at hv
        have hsq : (Real.sqrt u) ^ 2 ≤ (Real.sqrt (u - v) + Real.sqrt v) ^ 2 := by
          have hprod : 0 ≤ Real.sqrt (u - v) * Real.sqrt v :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          calc
            (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
            _ ≤ (u - v) + 2 * (Real.sqrt (u - v) * Real.sqrt v) + v := by linarith
            _ = (Real.sqrt (u - v)) ^ 2 + 2 * (Real.sqrt (u - v) * Real.sqrt v) +
                  (Real.sqrt v) ^ 2 := by rw [Real.sq_sqrt hsub, Real.sq_sqrt (le_of_lt hv)]
            _ = (Real.sqrt (u - v) + Real.sqrt v) ^ 2 := by ring
        exact (sq_le_sq₀ (Real.sqrt_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
  rcases le_total b a with hba | hab
  · exact hle a b hba
  · rw [abs_sub_comm, abs_sub_comm a b]; exact hle b a hab

/-- Global continuity of the mass integral `c ↦ ∫_0^1 \sqrt{V(x) - c}\,\mathrm{d}x` for any
function `V` continuous on `[0, 1]`. -/
theorem continuous_integral_oneDimExplicitDensity {V : ℝ → ℝ}
    (hV : ContinuousOn V (Set.Icc 0 1)) :
    Continuous (fun c : ℝ ↦ ∫ x in (0 : ℝ)..1, oneDimExplicitDensity V c x) := by
  rw [Metric.continuous_iff]
  intro c ε hε
  refine ⟨(ε / 2) ^ 2, sq_pos_of_pos (half_pos hε), fun d hd ↦ ?_⟩
  have hcont : ∀ r : ℝ, ContinuousOn (oneDimExplicitDensity V r) (Set.Icc 0 1) := fun r ↦
    Real.continuous_sqrt.comp_continuousOn (hV.sub continuousOn_const)
  have hint : ∀ r : ℝ, IntervalIntegrable (oneDimExplicitDensity V r) volume 0 1 := fun r ↦
    (hcont r).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq] at hd ⊢
  rw [← intervalIntegral.integral_sub (hint d) (hint c)]
  have hnorm_le : |∫ x in (0 : ℝ)..1, (oneDimExplicitDensity V d x -
        oneDimExplicitDensity V c x)| ≤
      ∫ x in (0 : ℝ)..1, |oneDimExplicitDensity V d x - oneDimExplicitDensity V c x| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun x ↦
        oneDimExplicitDensity V d x - oneDimExplicitDensity V c x) zero_le_one
  have hpwise : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |oneDimExplicitDensity V d x - oneDimExplicitDensity V c x| ≤ Real.sqrt |d - c| := by
    intro x _
    have h := abs_sqrt_sub_sqrt_le (V x - d) (V x - c)
    rwa [show (V x - d) - (V x - c) = -(d - c) by ring, abs_neg] at h
  have hint_abs : IntervalIntegrable
      (fun x ↦ |oneDimExplicitDensity V d x - oneDimExplicitDensity V c x|) volume 0 1 :=
    ((hcont d).sub (hcont c)).abs.intervalIntegrable_of_Icc zero_le_one
  have hmono : (∫ x in (0 : ℝ)..1, |oneDimExplicitDensity V d x -
        oneDimExplicitDensity V c x|) ≤ Real.sqrt |d - c| := by
    calc
      (∫ x in (0 : ℝ)..1, |oneDimExplicitDensity V d x - oneDimExplicitDensity V c x|) ≤
          ∫ _ in (0 : ℝ)..1, Real.sqrt |d - c| :=
        intervalIntegral.integral_mono_on zero_le_one hint_abs intervalIntegrable_const hpwise
      _ = Real.sqrt |d - c| := by simp
  have hsqrt_lt : Real.sqrt |d - c| < ε := by
    calc
      Real.sqrt |d - c| ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hd)
      _ = ε / 2 := Real.sqrt_sq (le_of_lt (half_pos hε))
      _ < ε := half_lt_self hε
  linarith

/-- On `{c : ℝ | ∀ x ∈ [0, 1], c ≤ V x}`, the mass functional
`c ↦ ∫_0^1 \sqrt{V(x) - c}\,\mathrm{d}x` is strictly decreasing (`StrictAntiOn`). -/
theorem strictAntiOn_integral_oneDimExplicitDensity {V : ℝ → ℝ}
    (hV : ContinuousOn V (Set.Icc 0 1)) :
    StrictAntiOn (fun c : ℝ ↦ ∫ x in (0 : ℝ)..1, oneDimExplicitDensity V c x)
      {c : ℝ | ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ V x} := by
  intro c₁ hc₁ c₂ hc₂ hc₁₂
  have hcont : ∀ r : ℝ, ContinuousOn (oneDimExplicitDensity V r) (Set.Icc 0 1) := fun r ↦
    Real.continuous_sqrt.comp_continuousOn (hV.sub continuousOn_const)
  have hlt_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      oneDimExplicitDensity V c₂ x < oneDimExplicitDensity V c₁ x := fun x hx ↦ by
    rw [oneDimExplicitDensity_apply, oneDimExplicitDensity_apply]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (hc₂ x hx)) (by linarith)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (hcont c₂) (hcont c₁) (fun x hx ↦ le_of_lt (hlt_pt x (Set.Ioc_subset_Icc_self hx)))
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, hlt_pt 0 (Set.left_mem_Icc.mpr zero_le_one)⟩

private theorem exists_min_on_Icc_eq_sInf_of_periodic {V : ℝ → ℝ}
    (hV_per : Function.Periodic V 1) (hV_cont : Continuous V) :
    (∀ x : ℝ, sInf (Set.range V) ≤ V x) ∧
      ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, V x₀ = sInf (Set.range V) := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hV_cont.continuousOn
  have hmin_all : ∀ x : ℝ, V x₀ ≤ V x := fun x ↦ by
    have hfr : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
    have heq : V (Int.fract x) = V x := by
      rw [Int.fract]; simpa [sub_eq_add_neg] using hV_per.int_mul (-⌊x⌋) x
    rw [← heq]; exact hx₀_min hfr
  have hsInf : sInf (Set.range V) = V x₀ := le_antisymm
    (csInf_le ⟨V x₀, by rintro _ ⟨x, rfl⟩; exact hmin_all x⟩ ⟨x₀, rfl⟩)
    (le_csInf ⟨V x₀, x₀, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hmin_all x))
  exact ⟨fun x ↦ hsInf ▸ hmin_all x, x₀, hx₀_mem, hsInf.symm⟩

/-- Existence and uniqueness of the ergodic constant `Hbar < V x` for a continuous 1-periodic
potential `V` satisfying `∫_0^1 \sqrt{V(x) - \inf V}\,\mathrm{d}x < 1`. -/
theorem existsUnique_hbar_oneDimStationaryMFG {V : ℝ → ℝ}
    (hV_per : Function.Periodic V 1) (hV_cont : Continuous V)
    (hlt : (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V (sInf (Set.range V)) x) < 1) :
    ∃! Hbar : ℝ, (∀ x : ℝ, Hbar < V x) ∧
      (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V Hbar x) = 1 := by
  set m₀ : ℝ := sInf (Set.range V)
  obtain ⟨hmin_all, x₀, hx₀_mem, hx₀_eq⟩ := exists_min_on_Icc_eq_sInf_of_periodic hV_per hV_cont
  let F : ℝ → ℝ := fun c ↦ ∫ x in (0 : ℝ)..1, oneDimExplicitDensity V c x
  have hF_cont : Continuous F := continuous_integral_oneDimExplicitDensity hV_cont.continuousOn
  have hF_anti : StrictAntiOn F {c : ℝ | ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ V x} :=
    strictAntiOn_integral_oneDimExplicitDensity hV_cont.continuousOn
  have hF_low : 1 ≤ F (m₀ - 1) := by
    have hpwise : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ oneDimExplicitDensity V (m₀ - 1) x := fun x _ ↦ by
      nth_rw 1 [← Real.sqrt_one]; rw [oneDimExplicitDensity_apply]
      exact Real.sqrt_le_sqrt (by linarith [hmin_all x])
    have hint : IntervalIntegrable (oneDimExplicitDensity V (m₀ - 1)) volume 0 1 :=
      (Real.continuous_sqrt.comp
        (hV_cont.sub continuous_const)).intervalIntegrable (μ := volume) 0 1
    calc
      (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by simp
      _ ≤ ∫ x in (0 : ℝ)..1, oneDimExplicitDensity V (m₀ - 1) x :=
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint hpwise
  obtain ⟨Hbar, hHbar_Icc, hFHbar⟩ := intermediate_value_Icc' (by linarith : m₀ - 1 ≤ m₀)
    hF_cont.continuousOn ⟨le_of_lt hlt, hF_low⟩
  have hHbar_lt_m₀ : Hbar < m₀ := lt_of_le_of_ne hHbar_Icc.2 fun heq ↦
    ne_of_lt hlt (heq ▸ hFHbar)
  refine ⟨Hbar, ⟨fun x ↦ lt_of_lt_of_le hHbar_lt_m₀ (hmin_all x), hFHbar⟩, ?_⟩
  rintro Hbar' ⟨hpos', hF'⟩
  exact hF_anti.injOn (fun x _ ↦ le_of_lt (hpos' x))
    (fun x _ ↦ le_of_lt (lt_of_lt_of_le hHbar_lt_m₀ (hmin_all x))) (hF'.trans hFHbar.symm)

/-- Sharp necessary and sufficient condition for existence of a constant `Hbar < V x` normalizing
`oneDimExplicitDensity V Hbar` to unit mass (and hence yielding a smooth explicit solution of
`SolvesOneDimStationaryMFG`): for smooth 1-periodic `V`, such `Hbar` exists (and is unique) if and
only if `∫_0^1 \sqrt{V(x) - \inf V}\,\mathrm{d}x < 1`. -/
theorem existsUnique_smooth_explicit_iff_integral_lt_one {V : ℝ → ℝ}
    (hV_per : Function.Periodic V 1) (hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V) :
    ((∃ Hbar : ℝ, (∀ x : ℝ, Hbar < V x) ∧
        (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V Hbar x) = 1) ↔
      (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V (sInf (Set.range V)) x) < 1) ∧
    ((∫ x in (0 : ℝ)..1, oneDimExplicitDensity V (sInf (Set.range V)) x) < 1 →
      ∃! Hbar : ℝ, (∀ x : ℝ, Hbar < V x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (oneDimExplicitDensity V Hbar) ∧
        SolvesOneDimStationaryMFG V 0 (oneDimExplicitDensity V Hbar) Hbar) := by
  have hV_cont : Continuous V := hV_smooth.continuous
  obtain ⟨hmin_all, x₀, -, hx₀_eq⟩ := exists_min_on_Icc_eq_sInf_of_periodic hV_per hV_cont
  have hF_anti : StrictAntiOn (fun c : ℝ ↦ ∫ x in (0 : ℝ)..1, oneDimExplicitDensity V c x)
      {c : ℝ | ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ V x} :=
    strictAntiOn_integral_oneDimExplicitDensity hV_cont.continuousOn
  refine ⟨⟨?_, fun hlt ↦ (existsUnique_hbar_oneDimStationaryMFG hV_per hV_cont hlt).exists⟩,
    fun hlt ↦ ?_⟩
  · rintro ⟨Hbar, hpos, hmass⟩
    have hstrict := hF_anti (fun x _ ↦ le_of_lt (hpos x)) (fun x _ ↦ hmin_all x)
      (hx₀_eq ▸ hpos x₀)
    dsimp only at hstrict
    rwa [hmass] at hstrict
  · obtain ⟨Hbar, ⟨hpos, hmass⟩, huniq⟩ :=
      existsUnique_hbar_oneDimStationaryMFG hV_per hV_cont hlt
    refine ⟨Hbar, ⟨hpos, solvesOneDimStationaryMFG_explicit_smooth hV_per hV_smooth hpos hmass⟩,
      fun Hbar' ⟨hpos', _, hsol'⟩ ↦ huniq Hbar' ⟨hpos', hsol'.2.2.2.2.1⟩⟩

private theorem integral_abs_cos_pi_zero_one :
    (∫ x in (0 : ℝ)..1, |Real.cos (Real.pi * x)|) = 2 / Real.pi := by
  have hcont_abs : Continuous (fun x : ℝ ↦ |Real.cos (Real.pi * x)|) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hcont_abs.intervalIntegrable (μ := volume) (1 / 2) 1)]
  have hderiv_cos : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * x)) x :=
    fun x ↦ by
      convert (((hasDerivAt_id' x).const_mul Real.pi).sin).div_const Real.pi using 1
      field_simp [Real.pi_ne_zero]
  have hleft_eq : (∫ x in (0 : ℝ)..(1 / 2), |Real.cos (Real.pi * x)|) =
      ∫ x in (0 : ℝ)..(1 / 2), Real.cos (Real.pi * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    refine abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [mul_nonneg (le_of_lt Real.pi_pos) hx.1, Real.pi_pos]
    · calc
        Real.pi * x ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hx.2 (le_of_lt Real.pi_pos)
        _ = Real.pi / 2 := by ring
  have hright_eq : (∫ x in (1 / 2 : ℝ)..1, |Real.cos (Real.pi * x)|) =
      ∫ x in (1 / 2 : ℝ)..1, -Real.cos (Real.pi * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    refine abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)
    · calc
        Real.pi / 2 = Real.pi * (1 / 2) := by ring
        _ ≤ Real.pi * x := mul_le_mul_of_nonneg_left hx.1 (le_of_lt Real.pi_pos)
    · calc
        Real.pi * x ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hx.2 (le_of_lt Real.pi_pos)
        _ ≤ Real.pi + Real.pi / 2 := by linarith [Real.pi_pos]
  have hcont_cos : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint_left : (∫ x in (0 : ℝ)..(1 / 2), Real.cos (Real.pi * x)) = 1 / Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_cos x)
      (hcont_cos.intervalIntegrable (μ := volume) 0 (1 / 2)),
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring]
    simp [Real.sin_pi_div_two]
  have hint_right : (∫ x in (1 / 2 : ℝ)..1, -Real.cos (Real.pi * x)) = 1 / Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hderiv_cos x).neg)
      (hcont_cos.neg.intervalIntegrable (μ := volume) (1 / 2) 1)]
    dsimp only [Pi.neg_apply]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, mul_one]
    simp [Real.sin_pi, Real.sin_pi_div_two]
  rw [hleft_eq, hright_eq, hint_left, hint_right]; ring

/-- Critical-threshold counterexample: for the smooth 1-periodic potential
`V(x) = (\pi^2 / 8)(1 + \cos(2\pi x))`, `Hbar = 0` is the unique constant with `0 ≤ V(x) - Hbar`
and `∫_0^1 \sqrt{V(x) - Hbar}\,\mathrm{d}x = 1`, yet the resulting density
`m^*(x) = \sqrt{V(x)} = (\pi / 2)|\cos(\pi x)|` is not differentiable at `x = 1 / 2`. -/
theorem counterexample_oneDimExplicit_non_differentiable :
    let V : ℝ → ℝ := fun x ↦ (Real.pi ^ 2 / 8) * (1 + Real.cos (2 * Real.pi * x))
    Function.Periodic V 1 ∧ ContDiff ℝ (⊤ : ℕ∞) V ∧ (∀ x : ℝ, 0 ≤ V x) ∧
    (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V 0 x) = 1 ∧
    (∀ Hbar : ℝ, (∀ x : ℝ, 0 ≤ V x - Hbar) →
      (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V Hbar x) = 1 → Hbar = 0) ∧
    ¬ DifferentiableAt ℝ (oneDimExplicitDensity V 0) (1 / 2) := by
  intro V
  have hV_sq : ∀ x : ℝ, V x = (Real.pi / 2 * Real.cos (Real.pi * x)) ^ 2 := fun x ↦ by
    change (Real.pi ^ 2 / 8) * (1 + Real.cos (2 * Real.pi * x)) = _
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]; ring
  have hV_per : Function.Periodic V 1 := fun x ↦ by
    change (Real.pi ^ 2 / 8) * (1 + Real.cos (2 * Real.pi * (x + 1))) =
      (Real.pi ^ 2 / 8) * (1 + Real.cos (2 * Real.pi * x))
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V :=
    contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id).cos)
  have hV_nonneg : ∀ x : ℝ, 0 ≤ V x := fun x ↦ by rw [hV_sq x]; exact sq_nonneg _
  have hm_eq : ∀ x : ℝ,
      oneDimExplicitDensity V 0 x = (Real.pi / 2) * |Real.cos (Real.pi * x)| := fun x ↦ by
    rw [oneDimExplicitDensity_apply, sub_zero, hV_sq x, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (half_pos Real.pi_pos)]
  have hmass : (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V 0 x) = 1 := by
    have hcongr : (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V 0 x) =
        (Real.pi / 2) * ∫ x in (0 : ℝ)..1, |Real.cos (Real.pi * x)| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ hm_eq x
    rw [hcongr, integral_abs_cos_pi_zero_one]; field_simp [Real.pi_ne_zero]
  have huniq : ∀ Hbar : ℝ, (∀ x : ℝ, 0 ≤ V x - Hbar) →
      (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V Hbar x) = 1 → Hbar = 0 := by
    intro Hbar hge hHmass
    have hVhalf : V (1 / 2) = 0 := by
      rw [hV_sq (1 / 2), show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
        Real.cos_pi_div_two, mul_zero, sq, mul_zero]
    have hHle0 : Hbar ≤ 0 := by linarith [hge (1 / 2)]
    exact (strictAntiOn_integral_oneDimExplicitDensity hV_smooth.continuous.continuousOn).injOn
      (fun x _ ↦ le_trans hHle0 (hV_nonneg x)) (fun x _ ↦ hV_nonneg x)
      (hHmass.trans hmass.symm)
  refine ⟨hV_per, hV_smooth, hV_nonneg, hmass, huniq, fun hdiff ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ (Real.pi / 2) * Real.cos (Real.pi * x)
  have hg_deriv : HasDerivAt g (-(Real.pi ^ 2 / 2)) (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x)) (-Real.pi) (1 / 2) := by
      convert ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul Real.pi).cos using 1
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
    convert h1.const_mul (Real.pi / 2) using 1; ring
  have heq_left : oneDimExplicitDensity V 0 =ᶠ[𝓝[≤] (1 / 2 : ℝ)] g := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (1 / 2) ∈ 𝓝[≤] (1 / 2 : ℝ) :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num)))
        self_mem_nhdsWithin
    filter_upwards [hmem] with x hx
    rw [hm_eq x, abs_of_nonneg]
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · linarith [mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hx.1.1), Real.pi_pos]
    · calc
        Real.pi * x ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hx.2 (le_of_lt Real.pi_pos)
        _ = Real.pi / 2 := by ring
  have heq_right : oneDimExplicitDensity V 0 =ᶠ[𝓝[≥] (1 / 2 : ℝ)] -g := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∩ Set.Ici (1 / 2) ∈ 𝓝[≥] (1 / 2 : ℝ) :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num)))
        self_mem_nhdsWithin
    filter_upwards [hmem] with x hx
    rw [hm_eq x, Pi.neg_apply, abs_of_nonpos]
    · ring
    · exact Real.cos_nonpos_of_pi_div_two_le_of_le
        (by calc Real.pi / 2 = Real.pi * (1 / 2) := by ring
            _ ≤ Real.pi * x := mul_le_mul_of_nonneg_left hx.2 (le_of_lt Real.pi_pos))
        (by calc Real.pi * x ≤ Real.pi * 1 :=
              mul_le_mul_of_nonneg_left (le_of_lt hx.1.2) (le_of_lt Real.pi_pos)
            _ ≤ Real.pi + Real.pi / 2 := by linarith [Real.pi_pos])
  have hzero_half : oneDimExplicitDensity V 0 (1 / 2) = 0 := by
    rw [hm_eq (1 / 2), show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, abs_zero, mul_zero]
  have hg_half : g (1 / 2) = 0 := by
    dsimp only [g]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
  have hd_left : HasDerivWithinAt (oneDimExplicitDensity V 0) (-(Real.pi ^ 2 / 2))
      (Set.Iic (1 / 2)) (1 / 2) :=
    hg_deriv.hasDerivWithinAt.congr_of_eventuallyEq heq_left (hzero_half.trans hg_half.symm)
  have hd_right : HasDerivWithinAt (oneDimExplicitDensity V 0) (Real.pi ^ 2 / 2)
      (Set.Ici (1 / 2)) (1 / 2) := by
    have hneg : HasDerivAt (-g) (Real.pi ^ 2 / 2) (1 / 2) := by simpa using hg_deriv.neg
    exact hneg.hasDerivWithinAt.congr_of_eventuallyEq heq_right
      (hzero_half.trans (by rw [Pi.neg_apply, hg_half, neg_zero]))
  have heq1 := (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _
    hdiff.hasDerivAt.hasDerivWithinAt hd_left
  have heq2 := (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _
    hdiff.hasDerivAt.hasDerivWithinAt hd_right
  nlinarith [Real.pi_pos, heq1, heq2]

/-- Supercritical counterexample: for the smooth 1-periodic potential
`V(x) = 2\pi^2 (1 + \cos(2\pi x))`, no real constant `Hbar` with `0 ≤ V(x) - Hbar` everywhere can
satisfy the unit-mass condition `∫_0^1 \sqrt{V(x) - Hbar}\,\mathrm{d}x = 1`. -/
theorem counterexample_oneDimExplicit_no_hbar :
    let V : ℝ → ℝ := fun x ↦ 2 * Real.pi ^ 2 * (1 + Real.cos (2 * Real.pi * x))
    Function.Periodic V 1 ∧ ContDiff ℝ (⊤ : ℕ∞) V ∧
    ¬ ∃ Hbar : ℝ, (∀ x : ℝ, 0 ≤ V x - Hbar) ∧
      (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V Hbar x) = 1 := by
  intro V
  have hV_sq : ∀ x : ℝ, V x = (2 * Real.pi * Real.cos (Real.pi * x)) ^ 2 := fun x ↦ by
    change 2 * Real.pi ^ 2 * (1 + Real.cos (2 * Real.pi * x)) = _
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]; ring
  have hV_per : Function.Periodic V 1 := fun x ↦ by
    change 2 * Real.pi ^ 2 * (1 + Real.cos (2 * Real.pi * (x + 1))) =
      2 * Real.pi ^ 2 * (1 + Real.cos (2 * Real.pi * x))
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V :=
    contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id).cos)
  have hm0_eq : ∀ x : ℝ,
      oneDimExplicitDensity V 0 x = (2 * Real.pi) * |Real.cos (Real.pi * x)| := fun x ↦ by
    rw [oneDimExplicitDensity_apply, sub_zero, hV_sq x, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have hmass0 : (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V 0 x) = 4 := by
    have hcongr : (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V 0 x) =
        (2 * Real.pi) * ∫ x in (0 : ℝ)..1, |Real.cos (Real.pi * x)| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ hm0_eq x
    rw [hcongr, integral_abs_cos_pi_zero_one]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨hV_per, hV_smooth, ?_⟩
  rintro ⟨Hbar, hge, hmass⟩
  have hVhalf : V (1 / 2) = 0 := by
    rw [hV_sq (1 / 2), show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero, sq, mul_zero]
  have hHle0 : Hbar ≤ 0 := by linarith [hge (1 / 2)]
  have hint : ∀ r : ℝ, IntervalIntegrable (oneDimExplicitDensity V r) volume 0 1 := fun r ↦
    (Real.continuous_sqrt.comp
      (hV_smooth.continuous.sub continuous_const)).intervalIntegrable (μ := volume) 0 1
  have hle : (∫ x in (0 : ℝ)..1, oneDimExplicitDensity V 0 x) ≤
      ∫ x in (0 : ℝ)..1, oneDimExplicitDensity V Hbar x :=
    intervalIntegral.integral_mono_on zero_le_one (hint 0) (hint Hbar) fun x _ ↦ by
      rw [oneDimExplicitDensity_apply, oneDimExplicitDensity_apply]
      exact Real.sqrt_le_sqrt (by linarith)
  linarith

end OneDimSystem

/-! ### 3. Optimal Recovery Formulation `\eqref{1ssmfgoptpk}`–`\eqref{relax1D}` -/

section OneDimOptimalRecovery

variable {X U M : Type*} {M_col N_m N_v1 : ℕ}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [RKHS ℝ U X ℝ]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [RKHS ℝ M X ℝ]

section InfiniteDimProblem

variable {V_space : Type*} [NormedAddCommGroup V_space] [InnerProductSpace ℝ V_space]
  [RKHS ℝ V_space X ℝ]

/-- Infinite-dimensional optimal recovery objective for the one-dimensional stationary MFG over
scalar RKHSs `U, M, V_space` with noise scale `γ`, environment noise covariance matrix
`Sigma_cov`, and normalization penalty parameter `β`. -/
def oneDimOptObjective (x_col : Fin M_col → X)
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (x_V_obs : Fin N_v1 → X) (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ)
    (V_obs : Fin N_v1 → ℝ) (β : ℝ) (u : U) (m : M) (V : V_space) (Hbar : ℝ) : ℝ :=
  ‖u‖ ^ 2 + ‖m‖ ^ 2 + ‖V‖ ^ 2 + Hbar ^ 2 +
  (γ ^ 2)⁻¹ * ∑ i : Fin N_m, (m (x_m_obs i) - m_obs i) ^ 2 +
  ∑ i : Fin N_v1, ((Sigma_cov⁻¹ *ᵥ (fun j ↦ V (x_V_obs j) - V_obs j)) i) ^ 2 +
  β * ((M_col : ℝ)⁻¹ * ∑ i : Fin M_col, m (x_col i) - 1) ^ 2 +
  β * ((M_col : ℝ)⁻¹ * ∑ i : Fin M_col, u (x_col i)) ^ 2

/-- Definitional equation for `oneDimOptObjective`. -/
theorem oneDimOptObjective_def (x_col : Fin M_col → X)
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (x_V_obs : Fin N_v1 → X) (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ)
    (V_obs : Fin N_v1 → ℝ) (β : ℝ) (u : U) (m : M) (V : V_space) (Hbar : ℝ) :
    oneDimOptObjective x_col x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β u m V Hbar =
      ‖u‖ ^ 2 + ‖m‖ ^ 2 + ‖V‖ ^ 2 + Hbar ^ 2 +
      (γ ^ 2)⁻¹ * ∑ i : Fin N_m, (m (x_m_obs i) - m_obs i) ^ 2 +
      ∑ i : Fin N_v1, ((Sigma_cov⁻¹ *ᵥ (fun j ↦ V (x_V_obs j) - V_obs j)) i) ^ 2 +
      β * ((M_col : ℝ)⁻¹ * ∑ i : Fin M_col, m (x_col i) - 1) ^ 2 +
      β * ((M_col : ℝ)⁻¹ * ∑ i : Fin M_col, u (x_col i)) ^ 2 := by rfl

omit [RKHS ℝ U X ℝ] in
/-- Collocation feasibility constraints for one-dimensional stationary MFG optimal recovery using
continuous linear derivative functionals `d1_u, d2_u : X → (U →L[ℝ] ℝ)` and
`d1_m : X → (M →L[ℝ] ℝ)`. -/
def IsOneDimOptFeasible (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (u : U) (m : M) (V : V_space) (Hbar : ℝ) : Prop :=
  (∀ i : Fin M_col, (d1_u (x_col i) u) ^ 2 / 2 + V (x_col i) = (m (x_col i)) ^ 2 + Hbar) ∧
  (∀ i : Fin M_col, (d1_m (x_col i) m) * (d1_u (x_col i) u) +
    (m (x_col i)) * (d2_u (x_col i) u) = 0)

omit [RKHS ℝ U X ℝ] in
/-- Definitional equation for `IsOneDimOptFeasible`. -/
theorem IsOneDimOptFeasible_def (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (u : U) (m : M) (V : V_space) (Hbar : ℝ) :
    IsOneDimOptFeasible x_col d1_u d2_u d1_m u m V Hbar =
      ((∀ i : Fin M_col, (d1_u (x_col i) u) ^ 2 / 2 + V (x_col i) = (m (x_col i)) ^ 2 + Hbar) ∧
      (∀ i : Fin M_col, (d1_m (x_col i) m) * (d1_u (x_col i) u) +
        (m (x_col i)) * (d2_u (x_col i) u) = 0)) := by rfl

omit [RKHS ℝ U X ℝ] in
/-- Pointwise characterization of `IsOneDimOptFeasible`. -/
@[simp] theorem IsOneDimOptFeasible_iff (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (u : U) (m : M) (V : V_space) (Hbar : ℝ) :
    IsOneDimOptFeasible x_col d1_u d2_u d1_m u m V Hbar ↔
      (∀ i : Fin M_col, (d1_u (x_col i) u) ^ 2 / 2 + V (x_col i) = (m (x_col i)) ^ 2 + Hbar) ∧
      (∀ i : Fin M_col, (d1_m (x_col i) m) * (d1_u (x_col i) u) +
        (m (x_col i)) * (d2_u (x_col i) u) = 0) := Iff.rfl

end InfiniteDimProblem

/-- Any solution of `SolvesOneDimStationaryMFG` in RKHSs over `ℝ` whose derivative functionals
`d1_u, d2_u, d1_m` represent exact first and second derivatives satisfies `IsOneDimOptFeasible`
at arbitrary collocation points `x_col`. -/
theorem solvesOneDimStationaryMFG_to_isOneDimOptFeasible {U' M' V' : Type*}
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [RKHS ℝ U' ℝ ℝ]
    [NormedAddCommGroup M'] [InnerProductSpace ℝ M'] [RKHS ℝ M' ℝ ℝ]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [RKHS ℝ V' ℝ ℝ]
    (x_col : Fin M_col → ℝ) (d1_u d2_u : ℝ → (U' →L[ℝ] ℝ)) (d1_m : ℝ → (M' →L[ℝ] ℝ))
    {u : U'} {m : M'} {V : V'} {Hbar : ℝ}
    (hd1_u : ∀ x, d1_u x u = deriv (⇑u) x) (hd2_u : ∀ x, d2_u x u = deriv (deriv (⇑u)) x)
    (hd1_m : ∀ x, d1_m x m = deriv (⇑m) x)
    (hsol : SolvesOneDimStationaryMFG (⇑V) (⇑u) (⇑m) Hbar) :
    IsOneDimOptFeasible x_col d1_u d2_u d1_m u m V Hbar := by
  rcases hsol with ⟨_, ⟨hu_c2, hm_c1⟩, hHJ, hFP, _⟩
  refine ⟨fun i ↦ by rw [hd1_u (x_col i)]; exact hHJ (x_col i), fun i ↦ ?_⟩
  rw [hd1_m (x_col i), hd1_u (x_col i), hd2_u (x_col i)]
  have hm_diff : DifferentiableAt ℝ (⇑m) (x_col i) :=
    (hm_c1.differentiable one_ne_zero) (x_col i)
  have hc1_du : ContDiff ℝ 1 (deriv (⇑u)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hu_c2).2.2
  have hdu_diff : DifferentiableAt ℝ (deriv (⇑u)) (x_col i) :=
    (hc1_du.differentiable one_ne_zero) (x_col i)
  have hmul : deriv (fun y ↦ m y * deriv (⇑u) y) (x_col i) =
      deriv (⇑m) (x_col i) * deriv (⇑u) (x_col i) +
        m (x_col i) * deriv (deriv (⇑u)) (x_col i) := deriv_mul hm_diff hdu_diff
  linarith [hFP (x_col i)]

/-- Combined dual functional vector
`\boldsymbol{\phi}^u = (\boldsymbol{\delta}, \boldsymbol{\delta} \circ \partial_x,`
`\boldsymbol{\delta} \circ \partial_{xx})` on `U`. -/
def oneDimPhiU (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) :
    (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → (U →L[ℝ] ℝ) :=
  Sum.elim (fun i ↦ RKHS.eval U (x_col i))
    (Sum.elim (fun i ↦ d1_u (x_col i)) (fun i ↦ d2_u (x_col i)))
/-- Definitional equation for `oneDimPhiU`. -/
theorem oneDimPhiU_def (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) :
    oneDimPhiU x_col d1_u d2_u = Sum.elim (fun i ↦ RKHS.eval U (x_col i))
      (Sum.elim (fun i ↦ d1_u (x_col i)) (fun i ↦ d2_u (x_col i))) := by rfl

/-- Combined dual functional vector
`\boldsymbol{\phi}^m = (\boldsymbol{\delta}, \boldsymbol{\delta} \circ \partial_x,`
`\boldsymbol{\delta}^o)` on `M`. -/
def oneDimPhiM (x_col : Fin M_col → X) (d1_m : X → (M →L[ℝ] ℝ)) (x_m_obs : Fin N_m → X) :
    (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → (M →L[ℝ] ℝ) :=
  Sum.elim (fun i ↦ RKHS.eval M (x_col i))
    (Sum.elim (fun i ↦ d1_m (x_col i)) (fun i ↦ RKHS.eval M (x_m_obs i)))
/-- Definitional equation for `oneDimPhiM`. -/
theorem oneDimPhiM_def (x_col : Fin M_col → X) (d1_m : X → (M →L[ℝ] ℝ)) (x_m_obs : Fin N_m → X) :
    oneDimPhiM x_col d1_m x_m_obs = Sum.elim (fun i ↦ RKHS.eval M (x_col i))
      (Sum.elim (fun i ↦ d1_m (x_col i)) (fun i ↦ RKHS.eval M (x_m_obs i))) := by rfl

/-- Combined dual functional vector `\boldsymbol{\phi}^V = (\boldsymbol{\delta},`
`\boldsymbol{\delta}^{o,1})` on `V_space`. -/
def oneDimPhiV (V_space : Type*) [NormedAddCommGroup V_space] [InnerProductSpace ℝ V_space]
    [RKHS ℝ V_space X ℝ] (x_col : Fin M_col → X) (x_V_obs : Fin N_v1 → X) :
    (Fin M_col ⊕ Fin N_v1) → (V_space →L[ℝ] ℝ) :=
  Sum.elim (fun i ↦ RKHS.eval V_space (x_col i)) (fun i ↦ RKHS.eval V_space (x_V_obs i))
/-- Definitional equation for `oneDimPhiV`. -/
theorem oneDimPhiV_def (V_space : Type*) [NormedAddCommGroup V_space]
    [InnerProductSpace ℝ V_space] [RKHS ℝ V_space X ℝ]
    (x_col : Fin M_col → X) (x_V_obs : Fin N_v1 → X) :
    oneDimPhiV V_space x_col x_V_obs = Sum.elim (fun i ↦ RKHS.eval V_space (x_col i))
      (fun i ↦ RKHS.eval V_space (x_V_obs i)) := by rfl

/-- First block `z^{(1)}_i = u(x_i)` of latent vector `z`. -/
def oneDimZ1 (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) : Fin M_col → ℝ := fun i ↦ z (Sum.inl i)
/-- Definitional equation for `oneDimZ1`. -/
theorem oneDimZ1_def (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) :
    oneDimZ1 z = fun i ↦ z (Sum.inl i) := by rfl
/-- Pointwise evaluation of `oneDimZ1`. -/
@[simp, grind =] theorem oneDimZ1_apply (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (i : Fin M_col) : oneDimZ1 z i = z (Sum.inl i) := by rfl

/-- Second block `z^{(2)}_i = u_x(x_i)` of latent vector `z`. -/
def oneDimZ2 (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) : Fin M_col → ℝ :=
  fun i ↦ z (Sum.inr (Sum.inl i))
/-- Definitional equation for `oneDimZ2`. -/
theorem oneDimZ2_def (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) :
    oneDimZ2 z = fun i ↦ z (Sum.inr (Sum.inl i)) := by rfl
/-- Pointwise evaluation of `oneDimZ2`. -/
@[simp, grind =] theorem oneDimZ2_apply (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (i : Fin M_col) : oneDimZ2 z i = z (Sum.inr (Sum.inl i)) := by rfl

/-- Third block `z^{(3)}_i = u_{xx}(x_i)` of latent vector `z`. -/
def oneDimZ3 (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) : Fin M_col → ℝ :=
  fun i ↦ z (Sum.inr (Sum.inr i))
/-- Definitional equation for `oneDimZ3`. -/
theorem oneDimZ3_def (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) :
    oneDimZ3 z = fun i ↦ z (Sum.inr (Sum.inr i)) := by rfl
/-- Pointwise evaluation of `oneDimZ3`. -/
@[simp, grind =] theorem oneDimZ3_apply (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (i : Fin M_col) : oneDimZ3 z i = z (Sum.inr (Sum.inr i)) := by rfl

/-- First block `\rho^{(1)}_i = m(x_i)` of latent vector `ρ`. -/
def oneDimRho1 (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ) : Fin M_col → ℝ :=
  fun i ↦ ρ (Sum.inl i)
/-- Definitional equation for `oneDimRho1`. -/
theorem oneDimRho1_def (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ) :
    oneDimRho1 ρ = fun i ↦ ρ (Sum.inl i) := by rfl
/-- Pointwise evaluation of `oneDimRho1`. -/
@[simp, grind =] theorem oneDimRho1_apply (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (i : Fin M_col) : oneDimRho1 ρ i = ρ (Sum.inl i) := by rfl

/-- Second block `\rho^{(2)}_i = m_x(x_i)` of latent vector `ρ`. -/
def oneDimRho2 (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ) : Fin M_col → ℝ :=
  fun i ↦ ρ (Sum.inr (Sum.inl i))
/-- Definitional equation for `oneDimRho2`. -/
theorem oneDimRho2_def (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ) :
    oneDimRho2 ρ = fun i ↦ ρ (Sum.inr (Sum.inl i)) := by rfl
/-- Pointwise evaluation of `oneDimRho2`. -/
@[simp, grind =] theorem oneDimRho2_apply (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (i : Fin M_col) : oneDimRho2 ρ i = ρ (Sum.inr (Sum.inl i)) := by rfl

/-- Third block `\rho^{(3)}_i = m(x_i^o)` of latent vector `ρ`. -/
def oneDimRho3 (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ) : Fin N_m → ℝ :=
  fun i ↦ ρ (Sum.inr (Sum.inr i))
/-- Definitional equation for `oneDimRho3`. -/
theorem oneDimRho3_def (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ) :
    oneDimRho3 ρ = fun i ↦ ρ (Sum.inr (Sum.inr i)) := by rfl
/-- Pointwise evaluation of `oneDimRho3`. -/
@[simp, grind =] theorem oneDimRho3_apply (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (i : Fin N_m) : oneDimRho3 ρ i = ρ (Sum.inr (Sum.inr i)) := by rfl

/-- First block `v^{(1)}_i = V(x_i)` of latent vector `v`. -/
def oneDimV1 (v : (Fin M_col ⊕ Fin N_v1) → ℝ) : Fin M_col → ℝ := fun i ↦ v (Sum.inl i)
/-- Definitional equation for `oneDimV1`. -/
theorem oneDimV1_def (v : (Fin M_col ⊕ Fin N_v1) → ℝ) :
    oneDimV1 v = fun i ↦ v (Sum.inl i) := by rfl
/-- Pointwise evaluation of `oneDimV1`. -/
@[simp, grind =] theorem oneDimV1_apply (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (i : Fin M_col) :
    oneDimV1 v i = v (Sum.inl i) := by rfl

/-- Second block `v^{(2)}_i = V(x_i^{o,1})` of latent vector `v`. -/
def oneDimV2 (v : (Fin M_col ⊕ Fin N_v1) → ℝ) : Fin N_v1 → ℝ := fun i ↦ v (Sum.inr i)
/-- Definitional equation for `oneDimV2`. -/
theorem oneDimV2_def (v : (Fin M_col ⊕ Fin N_v1) → ℝ) :
    oneDimV2 v = fun i ↦ v (Sum.inr i) := by rfl
/-- Pointwise evaluation of `oneDimV2`. -/
@[simp, grind =] theorem oneDimV2_apply (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (i : Fin N_v1) :
    oneDimV2 v i = v (Sum.inr i) := by rfl

/-- Evaluation of `oneDimZ1` on `dualEval` of `oneDimPhiU`. -/
@[simp] theorem oneDimZ1_dualEval (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) (u : U) :
    oneDimZ1 (dualEval U (oneDimPhiU x_col d1_u d2_u) u) = fun i ↦ u (x_col i) := by
  ext i; simp [oneDimPhiU_def]
/-- Evaluation of `oneDimZ2` on `dualEval` of `oneDimPhiU`. -/
@[simp] theorem oneDimZ2_dualEval (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) (u : U) :
    oneDimZ2 (dualEval U (oneDimPhiU x_col d1_u d2_u) u) = fun i ↦ d1_u (x_col i) u := by
  ext i; simp [oneDimPhiU_def]
/-- Evaluation of `oneDimZ3` on `dualEval` of `oneDimPhiU`. -/
@[simp] theorem oneDimZ3_dualEval (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) (u : U) :
    oneDimZ3 (dualEval U (oneDimPhiU x_col d1_u d2_u) u) = fun i ↦ d2_u (x_col i) u := by
  ext i; simp [oneDimPhiU_def]
/-- Evaluation of `oneDimRho1` on `dualEval` of `oneDimPhiM`. -/
@[simp] theorem oneDimRho1_dualEval (x_col : Fin M_col → X) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (m : M) :
    oneDimRho1 (dualEval M (oneDimPhiM x_col d1_m x_m_obs) m) = fun i ↦ m (x_col i) := by
  ext i; simp [oneDimPhiM_def]
/-- Evaluation of `oneDimRho2` on `dualEval` of `oneDimPhiM`. -/
@[simp] theorem oneDimRho2_dualEval (x_col : Fin M_col → X) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (m : M) :
    oneDimRho2 (dualEval M (oneDimPhiM x_col d1_m x_m_obs) m) = fun i ↦ d1_m (x_col i) m := by
  ext i; simp [oneDimPhiM_def]
/-- Evaluation of `oneDimRho3` on `dualEval` of `oneDimPhiM`. -/
@[simp] theorem oneDimRho3_dualEval (x_col : Fin M_col → X) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (m : M) :
    oneDimRho3 (dualEval M (oneDimPhiM x_col d1_m x_m_obs) m) = fun i ↦ m (x_m_obs i) := by
  ext i; simp [oneDimPhiM_def]

section LatentEquiv

variable {V_space : Type*} [NormedAddCommGroup V_space] [InnerProductSpace ℝ V_space]
  [RKHS ℝ V_space X ℝ]

/-- Evaluation of `oneDimV1` on `dualEval` of `oneDimPhiV`. -/
@[simp] theorem oneDimV1_dualEval (x_col : Fin M_col → X) (x_V_obs : Fin N_v1 → X) (V : V_space) :
    oneDimV1 (dualEval V_space (oneDimPhiV V_space x_col x_V_obs) V) = fun i ↦ V (x_col i) := by
  ext i; simp [oneDimPhiV_def]
/-- Evaluation of `oneDimV2` on `dualEval` of `oneDimPhiV`. -/
@[simp] theorem oneDimV2_dualEval (x_col : Fin M_col → X) (x_V_obs : Fin N_v1 → X) (V : V_space) :
    oneDimV2 (dualEval V_space (oneDimPhiV V_space x_col x_V_obs) V) = fun i ↦ V (x_V_obs i) := by
  ext i; simp [oneDimPhiV_def]

/-- Finite-dimensional collocation PDE constraints on the latent vectors `(z, ρ, v, Hbar)`. -/
def IsOneDimFinFeasible (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) : Prop :=
  (∀ i : Fin M_col, (oneDimZ2 z i) ^ 2 / 2 + oneDimV1 v i = (oneDimRho1 ρ i) ^ 2 + Hbar) ∧
  (∀ i : Fin M_col, oneDimRho2 ρ i * oneDimZ2 z i + oneDimRho1 ρ i * oneDimZ3 z i = 0)
/-- Definitional equation for `IsOneDimFinFeasible`. -/
theorem IsOneDimFinFeasible_def (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) :
    IsOneDimFinFeasible z ρ v Hbar =
      ((∀ i : Fin M_col, (oneDimZ2 z i) ^ 2 / 2 + oneDimV1 v i = (oneDimRho1 ρ i) ^ 2 + Hbar) ∧
      (∀ i : Fin M_col, oneDimRho2 ρ i * oneDimZ2 z i + oneDimRho1 ρ i * oneDimZ3 z i = 0)) :=
  by rfl
/-- Pointwise characterization of `IsOneDimFinFeasible`. -/
@[simp] theorem IsOneDimFinFeasible_iff (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) :
    IsOneDimFinFeasible z ρ v Hbar ↔
      (∀ i : Fin M_col, (oneDimZ2 z i) ^ 2 / 2 + oneDimV1 v i = (oneDimRho1 ρ i) ^ 2 + Hbar) ∧
      (∀ i : Fin M_col, oneDimRho2 ρ i * oneDimZ2 z i + oneDimRho1 ρ i * oneDimZ3 z i = 0) :=
  Iff.rfl

/-- Exact equivalence between `IsOneDimOptFeasible` and finite-dimensional `IsOneDimFinFeasible`
evaluated at the dual pairings of `(u, m, V)`. -/
theorem isOneDimOptFeasible_iff_fin (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (x_V_obs : Fin N_v1 → X)
    (u : U) (m : M) (V : V_space) (Hbar : ℝ) :
    IsOneDimOptFeasible x_col d1_u d2_u d1_m u m V Hbar ↔
      IsOneDimFinFeasible
        (dualEval U (oneDimPhiU x_col d1_u d2_u) u)
        (dualEval M (oneDimPhiM x_col d1_m x_m_obs) m)
        (dualEval V_space (oneDimPhiV V_space x_col x_V_obs) V) Hbar := by
  simp [IsOneDimOptFeasible_iff, IsOneDimFinFeasible_iff, oneDimPhiU_def, oneDimPhiM_def,
    oneDimPhiV_def]

end LatentEquiv

section CompleteRKHS

variable [CompleteSpace U] [CompleteSpace M]

/-- Finite-dimensional Gram-matrix optimal recovery objective over `(z, ρ, v, Hbar)` using the
observation subvector `oneDimV2 v` (`v^{(2)}`) in the `Sigma_cov⁻¹`-weighted misfit term. -/
def oneDimFinObjective (V_space : Type*) [NormedAddCommGroup V_space]
    [InnerProductSpace ℝ V_space] [CompleteSpace V_space] [RKHS ℝ V_space X ℝ]
    (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (x_V_obs : Fin N_v1 → X) (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ)
    (V_obs : Fin N_v1 → ℝ) (β : ℝ) (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) : ℝ :=
  z ⬝ᵥ ((dualGram U (oneDimPhiU x_col d1_u d2_u))⁻¹ *ᵥ z) +
  ρ ⬝ᵥ ((dualGram M (oneDimPhiM x_col d1_m x_m_obs))⁻¹ *ᵥ ρ) +
  v ⬝ᵥ ((dualGram V_space (oneDimPhiV V_space x_col x_V_obs))⁻¹ *ᵥ v) +
  Hbar ^ 2 +
  (γ ^ 2)⁻¹ * ∑ i : Fin N_m, (oneDimRho3 ρ i - m_obs i) ^ 2 +
  ∑ i : Fin N_v1, ((Sigma_cov⁻¹ *ᵥ (fun j ↦ oneDimV2 v j - V_obs j)) i) ^ 2 +
  β * ((M_col : ℝ)⁻¹ * ∑ i : Fin M_col, oneDimRho1 ρ i - 1) ^ 2 +
  β * ((M_col : ℝ)⁻¹ * ∑ i : Fin M_col, oneDimZ1 z i) ^ 2

/-- Definitional equation for `oneDimFinObjective`. -/
theorem oneDimFinObjective_def (V_space : Type*) [NormedAddCommGroup V_space]
    [InnerProductSpace ℝ V_space] [CompleteSpace V_space] [RKHS ℝ V_space X ℝ]
    (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (x_V_obs : Fin N_v1 → X) (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ)
    (V_obs : Fin N_v1 → ℝ) (β : ℝ) (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) :
    oneDimFinObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β
        z ρ v Hbar =
      z ⬝ᵥ ((dualGram U (oneDimPhiU x_col d1_u d2_u))⁻¹ *ᵥ z) +
      ρ ⬝ᵥ ((dualGram M (oneDimPhiM x_col d1_m x_m_obs))⁻¹ *ᵥ ρ) +
      v ⬝ᵥ ((dualGram V_space (oneDimPhiV V_space x_col x_V_obs))⁻¹ *ᵥ v) +
      Hbar ^ 2 +
      (γ ^ 2)⁻¹ * ∑ i : Fin N_m, (oneDimRho3 ρ i - m_obs i) ^ 2 +
      ∑ i : Fin N_v1, ((Sigma_cov⁻¹ *ᵥ (fun j ↦ oneDimV2 v j - V_obs j)) i) ^ 2 +
      β * ((M_col : ℝ)⁻¹ * ∑ i : Fin M_col, oneDimRho1 ρ i - 1) ^ 2 +
      β * ((M_col : ℝ)⁻¹ * ∑ i : Fin M_col, oneDimZ1 z i) ^ 2 := by rfl

/-- Unconstrained penalty relaxation of `oneDimFinObjective` with PDE residual penalty weight
`α`. -/
def oneDimRelaxObjective (V_space : Type*) [NormedAddCommGroup V_space]
    [InnerProductSpace ℝ V_space] [CompleteSpace V_space] [RKHS ℝ V_space X ℝ]
    (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (x_V_obs : Fin N_v1 → X) (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ)
    (V_obs : Fin N_v1 → ℝ) (β α : ℝ) (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) : ℝ :=
  oneDimFinObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β
    z ρ v Hbar +
  α * ∑ i : Fin M_col,
    ((oneDimZ2 z i) ^ 2 / 2 + oneDimV1 v i - (oneDimRho1 ρ i) ^ 2 - Hbar) ^ 2 +
  α * ∑ i : Fin M_col,
    (oneDimRho2 ρ i * oneDimZ2 z i + oneDimRho1 ρ i * oneDimZ3 z i) ^ 2

/-- Definitional equation for `oneDimRelaxObjective`. -/
theorem oneDimRelaxObjective_def (V_space : Type*) [NormedAddCommGroup V_space]
    [InnerProductSpace ℝ V_space] [CompleteSpace V_space] [RKHS ℝ V_space X ℝ]
    (x_col : Fin M_col → X) (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (x_V_obs : Fin N_v1 → X) (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ)
    (V_obs : Fin N_v1 → ℝ) (β α : ℝ) (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ)
    (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) :
    oneDimRelaxObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs
        β α z ρ v Hbar =
      oneDimFinObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β
        z ρ v Hbar +
      α * ∑ i : Fin M_col,
        ((oneDimZ2 z i) ^ 2 / 2 + oneDimV1 v i - (oneDimRho1 ρ i) ^ 2 - Hbar) ^ 2 +
      α * ∑ i : Fin M_col,
        (oneDimRho2 ρ i * oneDimZ2 z i + oneDimRho1 ρ i * oneDimZ3 z i) ^ 2 := by rfl

variable {V_space : Type*} [NormedAddCommGroup V_space] [InnerProductSpace ℝ V_space]
  [CompleteSpace V_space] [RKHS ℝ V_space X ℝ]

/-- Unique solution of the first-level inner RKHS norm minimization problem given fixed latent
vectors `(z, ρ, v)` under positive-definite Gram matrices. -/
theorem existsUnique_oneDimFirstLevelMinimizer (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (x_V_obs : Fin N_v1 → X)
    (hGu : (dualGram U (oneDimPhiU x_col d1_u d2_u)).PosDef)
    (hGm : (dualGram M (oneDimPhiM x_col d1_m x_m_obs)).PosDef)
    (hGV : (dualGram V_space (oneDimPhiV V_space x_col x_V_obs)).PosDef)
    (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) :
    ∃! umV : U × M × V_space,
      (dualEval U (oneDimPhiU x_col d1_u d2_u) umV.1 = z ∧
       dualEval M (oneDimPhiM x_col d1_m x_m_obs) umV.2.1 = ρ ∧
       dualEval V_space (oneDimPhiV V_space x_col x_V_obs) umV.2.2 = v) ∧
      ∀ (u : U) (m : M) (V : V_space),
        dualEval U (oneDimPhiU x_col d1_u d2_u) u = z →
        dualEval M (oneDimPhiM x_col d1_m x_m_obs) m = ρ →
        dualEval V_space (oneDimPhiV V_space x_col x_V_obs) V = v →
        ‖umV.1‖ ^ 2 + ‖umV.2.1‖ ^ 2 + ‖umV.2.2‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖m‖ ^ 2 + ‖V‖ ^ 2 := by
  let u_star := dualInterpolant U (oneDimPhiU x_col d1_u d2_u) z
  let m_star := dualInterpolant M (oneDimPhiM x_col d1_m x_m_obs) ρ
  let V_star := dualInterpolant V_space (oneDimPhiV V_space x_col x_V_obs) v
  have hu_eval := dualEval_dualInterpolant hGu z
  have hm_eval := dualEval_dualInterpolant hGm ρ
  have hV_eval := dualEval_dualInterpolant hGV v
  refine ⟨(u_star, m_star, V_star), ⟨⟨hu_eval, hm_eval, hV_eval⟩, fun u m V hu hm hV ↦ ?_⟩, ?_⟩
  · linarith [norm_dualInterpolant_sq_le hGu z hu,
      norm_dualInterpolant_sq_le hGm ρ hm, norm_dualInterpolant_sq_le hGV v hV]
  · rintro ⟨u, m, V⟩ ⟨⟨hu, hm, hV⟩, hmin⟩
    have hle_sum := hmin u_star m_star V_star hu_eval hm_eval hV_eval
    have h1 := norm_dualInterpolant_sq_le hGu z hu
    have h2 := norm_dualInterpolant_sq_le hGm ρ hm
    have h3 := norm_dualInterpolant_sq_le hGV v hV
    have hu_eq := (norm_sq_eq_iff_of_dualEval_eq
      (dualInterpolant_mem_dualSubspace U (oneDimPhiU x_col d1_u d2_u) z)
      (hu_eval.trans hu.symm) rfl).mp (by linarith)
    have hm_eq := (norm_sq_eq_iff_of_dualEval_eq
      (dualInterpolant_mem_dualSubspace M (oneDimPhiM x_col d1_m x_m_obs) ρ)
      (hm_eval.trans hm.symm) rfl).mp (by linarith)
    have hV_eq := (norm_sq_eq_iff_of_dualEval_eq
      (dualInterpolant_mem_dualSubspace V_space (oneDimPhiV V_space x_col x_V_obs) v)
      (hV_eval.trans hV.symm) rfl).mp (by linarith)
    exact Prod.ext hu_eq (Prod.ext hm_eq hV_eq)

/-- Exact equality between `oneDimOptObjective` on `dualInterpolant` representers and
`oneDimFinObjective` under positive-definite Gram matrices. -/
theorem oneDimOptObjective_dualInterpolant_eq (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ) (x_V_obs : Fin N_v1 → X)
    (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ) (V_obs : Fin N_v1 → ℝ) (β : ℝ)
    (hGu : (dualGram U (oneDimPhiU x_col d1_u d2_u)).PosDef)
    (hGm : (dualGram M (oneDimPhiM x_col d1_m x_m_obs)).PosDef)
    (hGV : (dualGram V_space (oneDimPhiV V_space x_col x_V_obs)).PosDef)
    (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) :
    oneDimOptObjective x_col x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β
        (dualInterpolant U (oneDimPhiU x_col d1_u d2_u) z)
        (dualInterpolant M (oneDimPhiM x_col d1_m x_m_obs) ρ)
        (dualInterpolant V_space (oneDimPhiV V_space x_col x_V_obs) v) Hbar =
      oneDimFinObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β
        z ρ v Hbar := by
  rw [oneDimOptObjective_def, oneDimFinObjective_def,
    norm_dualInterpolant_sq hGu z, norm_dualInterpolant_sq hGm ρ, norm_dualInterpolant_sq hGV v]
  have hz1 : (fun i ↦ (dualInterpolant U (oneDimPhiU x_col d1_u d2_u) z) (x_col i)) =
      oneDimZ1 z := by rw [← oneDimZ1_dualEval x_col d1_u d2_u, dualEval_dualInterpolant hGu z]
  have hm1 : (fun i ↦ (dualInterpolant M (oneDimPhiM x_col d1_m x_m_obs) ρ) (x_col i)) =
      oneDimRho1 ρ := by
    rw [← oneDimRho1_dualEval x_col d1_m x_m_obs, dualEval_dualInterpolant hGm ρ]
  have hm3 : (fun i ↦ (dualInterpolant M (oneDimPhiM x_col d1_m x_m_obs) ρ) (x_m_obs i)) =
      oneDimRho3 ρ := by
    rw [← oneDimRho3_dualEval x_col d1_m x_m_obs, dualEval_dualInterpolant hGm ρ]
  have hv2 : (fun j ↦ (dualInterpolant V_space (oneDimPhiV V_space x_col x_V_obs) v) (x_V_obs j)) =
      oneDimV2 v := by rw [← oneDimV2_dualEval x_col x_V_obs, dualEval_dualInterpolant hGV v]
  have hv2_sub : (fun j ↦
      (dualInterpolant V_space (oneDimPhiV V_space x_col x_V_obs) v) (x_V_obs j) - V_obs j) =
      fun j ↦ oneDimV2 v j - V_obs j := funext fun j ↦ congrArg (· - V_obs j) (congrFun hv2 j)
  have hm3_sub : (∑ i : Fin N_m,
      ((dualInterpolant M (oneDimPhiM x_col d1_m x_m_obs) ρ) (x_m_obs i) - m_obs i) ^ 2) =
      ∑ i : Fin N_m, (oneDimRho3 ρ i - m_obs i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hm3 i]
  rw [hz1, hm1, hv2_sub, hm3_sub]

/-- Objective lower bound: for any `(u, m, V, Hbar)`, `oneDimFinObjective` evaluated at the dual
pairings of `(u, m, V)` never exceeds `oneDimOptObjective`. -/
theorem oneDimFinObjective_eval_le_oneDimOptObjective (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ) (x_V_obs : Fin N_v1 → X)
    (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ) (V_obs : Fin N_v1 → ℝ) (β : ℝ)
    (hGu : (dualGram U (oneDimPhiU x_col d1_u d2_u)).PosDef)
    (hGm : (dualGram M (oneDimPhiM x_col d1_m x_m_obs)).PosDef)
    (hGV : (dualGram V_space (oneDimPhiV V_space x_col x_V_obs)).PosDef)
    (u : U) (m : M) (V : V_space) (Hbar : ℝ) :
    oneDimFinObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β
        (dualEval U (oneDimPhiU x_col d1_u d2_u) u)
        (dualEval M (oneDimPhiM x_col d1_m x_m_obs) m)
        (dualEval V_space (oneDimPhiV V_space x_col x_V_obs) V) Hbar ≤
      oneDimOptObjective x_col x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β u m V Hbar := by
  rw [oneDimFinObjective_def, oneDimOptObjective_def]
  simp only [oneDimZ1_dualEval, oneDimRho1_dualEval, oneDimRho3_dualEval, oneDimV2_dualEval]
  have h1 := norm_dualInterpolant_sq_le hGu (dualEval U (oneDimPhiU x_col d1_u d2_u) u) rfl
  have h2 := norm_dualInterpolant_sq_le hGm (dualEval M (oneDimPhiM x_col d1_m x_m_obs) m) rfl
  have h3 := norm_dualInterpolant_sq_le hGV
    (dualEval V_space (oneDimPhiV V_space x_col x_V_obs) V) rfl
  rw [norm_dualInterpolant_sq hGu] at h1
  rw [norm_dualInterpolant_sq hGm] at h2
  rw [norm_dualInterpolant_sq hGV] at h3
  linarith

/-- Exact equivalence between `IsOneDimOptFeasible` on `dualInterpolant` representers and
`IsOneDimFinFeasible` under positive-definite Gram matrices. -/
theorem isOneDimOptFeasible_dualInterpolant_iff (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (x_V_obs : Fin N_v1 → X)
    (hGu : (dualGram U (oneDimPhiU x_col d1_u d2_u)).PosDef)
    (hGm : (dualGram M (oneDimPhiM x_col d1_m x_m_obs)).PosDef)
    (hGV : (dualGram V_space (oneDimPhiV V_space x_col x_V_obs)).PosDef)
    (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) :
    IsOneDimOptFeasible x_col d1_u d2_u d1_m
        (dualInterpolant U (oneDimPhiU x_col d1_u d2_u) z)
        (dualInterpolant M (oneDimPhiM x_col d1_m x_m_obs) ρ)
        (dualInterpolant V_space (oneDimPhiV V_space x_col x_V_obs) v) Hbar ↔
      IsOneDimFinFeasible z ρ v Hbar := by
  rw [isOneDimOptFeasible_iff_fin (x_m_obs := x_m_obs) (x_V_obs := x_V_obs),
    dualEval_dualInterpolant hGu z, dualEval_dualInterpolant hGm ρ,
    dualEval_dualInterpolant hGV v]

/-- On the feasible constraint set `IsOneDimFinFeasible`, the penalty-relaxed objective
`oneDimRelaxObjective` coincides with `oneDimFinObjective`. -/
theorem oneDimRelaxObjective_eq_of_feasible (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ) (x_V_obs : Fin N_v1 → X)
    (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ) (V_obs : Fin N_v1 → ℝ) (β α : ℝ)
    {z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ} {ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ}
    {v : (Fin M_col ⊕ Fin N_v1) → ℝ} {Hbar : ℝ}
    (hfeas : IsOneDimFinFeasible z ρ v Hbar) :
    oneDimRelaxObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs
        β α z ρ v Hbar =
      oneDimFinObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β
        z ρ v Hbar := by
  rcases hfeas with ⟨hHJ, hFP⟩
  rw [oneDimRelaxObjective_def]
  have h1 : ∀ i : Fin M_col,
      (oneDimZ2 z i) ^ 2 / 2 + oneDimV1 v i - (oneDimRho1 ρ i) ^ 2 - Hbar = 0 :=
    fun i ↦ by linarith [hHJ i]
  rw [Finset.sum_eq_zero fun i _ ↦ by rw [h1 i]; norm_num,
    Finset.sum_eq_zero fun i _ ↦ by rw [hFP i]; norm_num]
  ring

/-- When `0 ≤ α`, `oneDimFinObjective` bounds `oneDimRelaxObjective` from below everywhere. -/
theorem oneDimFinObjective_le_oneDimRelaxObjective (x_col : Fin M_col → X)
    (d1_u d2_u : X → (U →L[ℝ] ℝ)) (d1_m : X → (M →L[ℝ] ℝ))
    (x_m_obs : Fin N_m → X) (γ : ℝ) (m_obs : Fin N_m → ℝ) (x_V_obs : Fin N_v1 → X)
    (Sigma_cov : Matrix (Fin N_v1) (Fin N_v1) ℝ) (V_obs : Fin N_v1 → ℝ)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (z : (Fin M_col ⊕ Fin M_col ⊕ Fin M_col) → ℝ) (ρ : (Fin M_col ⊕ Fin M_col ⊕ Fin N_m) → ℝ)
    (v : (Fin M_col ⊕ Fin N_v1) → ℝ) (Hbar : ℝ) :
    oneDimFinObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs β
        z ρ v Hbar ≤
      oneDimRelaxObjective V_space x_col d1_u d2_u d1_m x_m_obs γ m_obs x_V_obs Sigma_cov V_obs
        β α z ρ v Hbar := by
  rw [oneDimRelaxObjective_def]
  have h1 : 0 ≤ α * ∑ i : Fin M_col,
      ((oneDimZ2 z i) ^ 2 / 2 + oneDimV1 v i - (oneDimRho1 ρ i) ^ 2 - Hbar) ^ 2 :=
    mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ α * ∑ i : Fin M_col,
      (oneDimRho2 ρ i * oneDimZ2 z i + oneDimRho1 ρ i * oneDimZ3 z i) ^ 2 :=
    mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

end CompleteRKHS

end OneDimOptimalRecovery

/-! ### 4. Concrete Smooth Periodic Trigonometric RKHS Instantiation -/

section TrigOneDimRKHS

/-- Three-dimensional smooth 1-periodic trigonometric reproducing kernel Hilbert space consisting
of functions `x ↦ c₀ + c₁ cos(2πx) + c₂ sin(2πx)` with standard `L²` coefficient inner product. -/
@[ext]
structure TrigOneDimRKHS where
  /-- Coefficient vector `(c₀, c₁, c₂)` in `EuclideanSpace ℝ (Fin 3)`. -/
  coeffs : EuclideanSpace ℝ (Fin 3)

namespace TrigOneDimRKHS

/-- Injectivity of `TrigOneDimRKHS.coeffs`. -/
theorem coeffs_injective : Function.Injective coeffs := fun _ _ h ↦ TrigOneDimRKHS.ext h

/-- Zero element of `TrigOneDimRKHS`. -/
instance instZero : Zero TrigOneDimRKHS where zero := ⟨0⟩
/-- Addition on `TrigOneDimRKHS`. -/
instance instAdd : Add TrigOneDimRKHS where add f g := ⟨f.coeffs + g.coeffs⟩
/-- Negation on `TrigOneDimRKHS`. -/
instance instNeg : Neg TrigOneDimRKHS where neg f := ⟨-f.coeffs⟩
/-- Subtraction on `TrigOneDimRKHS`. -/
instance instSub : Sub TrigOneDimRKHS where sub f g := ⟨f.coeffs - g.coeffs⟩
/-- Natural-number scalar multiplication on `TrigOneDimRKHS`. -/
instance instSMulNat : SMul ℕ TrigOneDimRKHS where smul n f := ⟨n • f.coeffs⟩
/-- Integer scalar multiplication on `TrigOneDimRKHS`. -/
instance instSMulInt : SMul ℤ TrigOneDimRKHS where smul n f := ⟨n • f.coeffs⟩
/-- Real scalar multiplication on `TrigOneDimRKHS`. -/
instance instSMulReal : SMul ℝ TrigOneDimRKHS where smul r f := ⟨r • f.coeffs⟩

@[simp] theorem coeffs_zero : (0 : TrigOneDimRKHS).coeffs = 0 := by rfl
@[simp] theorem coeffs_add (f g : TrigOneDimRKHS) : (f + g).coeffs = f.coeffs + g.coeffs := by rfl
@[simp] theorem coeffs_neg (f : TrigOneDimRKHS) : (-f).coeffs = -f.coeffs := by rfl
@[simp] theorem coeffs_sub (f g : TrigOneDimRKHS) : (f - g).coeffs = f.coeffs - g.coeffs := by rfl
@[simp] theorem coeffs_smul (r : ℝ) (f : TrigOneDimRKHS) : (r • f).coeffs = r • f.coeffs := by rfl

/-- Additive commutative group structure on `TrigOneDimRKHS`. -/
instance instAddCommGroup : AddCommGroup TrigOneDimRKHS :=
  fast_instance% coeffs_injective.addCommGroup _ coeffs_zero coeffs_add coeffs_neg
    coeffs_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `TrigOneDimRKHS`. -/
instance instModuleReal : Module ℝ TrigOneDimRKHS :=
  fast_instance% coeffs_injective.module ℝ
    { toFun := coeffs, map_zero' := coeffs_zero, map_add' := coeffs_add } coeffs_smul

/-- Inner product space core on `TrigOneDimRKHS` inherited from `EuclideanSpace ℝ (Fin 3)`. -/
abbrev innerCore : InnerProductSpace.Core ℝ TrigOneDimRKHS where
  inner f g := ⟪f.coeffs, g.coeffs⟫_ℝ
  conj_inner_symm f g := by simp [real_inner_comm]
  re_inner_nonneg _ := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite f hf := TrigOneDimRKHS.ext (inner_self_eq_zero.mp hf)
  add_left f g h := by simp only [coeffs_add, inner_add_left]
  smul_left f g r := by simp only [coeffs_smul, real_inner_smul_left, conj_trivial]

/-- Normed additive commutative group structure on `TrigOneDimRKHS`. -/
instance instNormedAddCommGroup : NormedAddCommGroup TrigOneDimRKHS :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `TrigOneDimRKHS`. -/
instance instInnerProductSpace : InnerProductSpace ℝ TrigOneDimRKHS :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit inner product formula on `TrigOneDimRKHS`. -/
theorem inner_def (f g : TrigOneDimRKHS) :
    ⟪f, g⟫_ℝ = ∑ i : Fin 3, f.coeffs i * g.coeffs i := by
  change ⟪f.coeffs, g.coeffs⟫_ℝ = _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Norm equivalence `‖f‖ = ‖f.coeffs‖` on `TrigOneDimRKHS`. -/
theorem norm_eq_norm_coeffs (f : TrigOneDimRKHS) : ‖f‖ = ‖f.coeffs‖ := by
  have hsq : ‖f‖ ^ 2 = ‖f.coeffs‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Linear isometry equivalence `TrigOneDimRKHS ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
def toEuclideanLIE : TrigOneDimRKHS ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := coeffs
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := (norm_eq_norm_coeffs f).symm

/-- Definitional equation for `TrigOneDimRKHS.toEuclideanLIE`. -/
theorem toEuclideanLIE_def :
    toEuclideanLIE =
      { toFun := coeffs, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        norm_map' := fun f ↦ (norm_eq_norm_coeffs f).symm } := by rfl
/-- Forward application of `TrigOneDimRKHS.toEuclideanLIE`. -/
@[simp] theorem toEuclideanLIE_apply (f : TrigOneDimRKHS) : toEuclideanLIE f = f.coeffs := by rfl
/-- Inverse application of `TrigOneDimRKHS.toEuclideanLIE`. -/
@[simp] theorem toEuclideanLIE_symm_apply (c : EuclideanSpace ℝ (Fin 3)) :
    toEuclideanLIE.symm c = ⟨c⟩ := by rfl

/-- Completeness of `TrigOneDimRKHS`. -/
instance instCompleteSpace : CompleteSpace TrigOneDimRKHS := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (toEuclideanLIE.isometry.uniformContinuous.comp_cauchySeq hu)
  exact ⟨toEuclideanLIE.symm v,
    ((toEuclideanLIE.symm.continuous.tendsto v).comp hv).congr
      fun n ↦ toEuclideanLIE.symm_apply_apply (u n)⟩

/-- Continuous linear coordinate projection `f ↦ f.coeffs i` on `TrigOneDimRKHS`. -/
def coordCLM (i : Fin 3) : TrigOneDimRKHS →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).comp
    toEuclideanLIE.toContinuousLinearEquiv.toContinuousLinearMap
/-- Definitional equation for `TrigOneDimRKHS.coordCLM`. -/
theorem coordCLM_def (i : Fin 3) :
    coordCLM i = (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).comp
      toEuclideanLIE.toContinuousLinearEquiv.toContinuousLinearMap := by rfl
/-- Pointwise evaluation of `TrigOneDimRKHS.coordCLM`. -/
@[simp, grind =] theorem coordCLM_apply (i : Fin 3) (f : TrigOneDimRKHS) :
    coordCLM i f = f.coeffs i := by simp [coordCLM_def]

/-- Pointwise evaluation continuous linear functional on `TrigOneDimRKHS` at `x : ℝ`. -/
def evalAtCLM (x : ℝ) : TrigOneDimRKHS →L[ℝ] ℝ :=
  coordCLM 0 + Real.cos (2 * Real.pi * x) • coordCLM 1 + Real.sin (2 * Real.pi * x) • coordCLM 2
/-- Definitional equation for `TrigOneDimRKHS.evalAtCLM`. -/
theorem evalAtCLM_def (x : ℝ) :
    evalAtCLM x =
      coordCLM 0 + Real.cos (2 * Real.pi * x) • coordCLM 1 +
        Real.sin (2 * Real.pi * x) • coordCLM 2 := by rfl
/-- Pointwise evaluation of `TrigOneDimRKHS.evalAtCLM`. -/
@[simp, grind =] theorem evalAtCLM_apply (x : ℝ) (f : TrigOneDimRKHS) :
    evalAtCLM x f =
      f.coeffs 0 + Real.cos (2 * Real.pi * x) * f.coeffs 1 +
        Real.sin (2 * Real.pi * x) * f.coeffs 2 := by simp [evalAtCLM_def]

/-- Scalar reproducing kernel Hilbert space instance `RKHS ℝ TrigOneDimRKHS ℝ ℝ`. -/
instance instRKHS : RKHS ℝ TrigOneDimRKHS ℝ ℝ where
  coeCLM := ContinuousLinearMap.pi evalAtCLM
  coeCLM_injective := by
    intro f g hfg
    have h0 := congrFun hfg 0
    have hhalf := congrFun hfg (1 / 2)
    have hquarter := congrFun hfg (1 / 4)
    simp only [ContinuousLinearMap.pi_apply, evalAtCLM_apply] at h0 hhalf hquarter
    rw [mul_zero, Real.cos_zero, Real.sin_zero] at h0
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, Real.sin_pi] at hhalf
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at hquarter
    refine TrigOneDimRKHS.ext (PiLp.ext fun i ↦ ?_)
    fin_cases i
    · change f.coeffs 0 = g.coeffs 0; linarith
    · change f.coeffs 1 = g.coeffs 1; linarith
    · change f.coeffs 2 = g.coeffs 2; linarith

/-- Pointwise evaluation formula for `f : TrigOneDimRKHS` at `x : ℝ`. -/
@[simp, grind =] theorem coe_apply (f : TrigOneDimRKHS) (x : ℝ) :
    f x = f.coeffs 0 + Real.cos (2 * Real.pi * x) * f.coeffs 1 +
      Real.sin (2 * Real.pi * x) * f.coeffs 2 := evalAtCLM_apply x f

/-- Every element of `TrigOneDimRKHS` is 1-periodic. -/
theorem periodic_coe (f : TrigOneDimRKHS) : Function.Periodic (⇑f) 1 := fun x ↦ by
  simp only [coe_apply, show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Every element of `TrigOneDimRKHS` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_coe (f : TrigOneDimRKHS) : ContDiff ℝ (⊤ : ℕ∞) (⇑f) := by
  have hfun : (⇑f) = fun x : ℝ ↦ f.coeffs 0 + Real.cos (2 * Real.pi * x) * f.coeffs 1 +
      Real.sin (2 * Real.pi * x) * f.coeffs 2 := funext (coe_apply f)
  rw [hfun]
  exact (contDiff_const.add ((contDiff_const.mul contDiff_id).cos.mul contDiff_const)).add
    ((contDiff_const.mul contDiff_id).sin.mul contDiff_const)

/-- Explicit translation-invariant reproducing kernel `K(x, y) = 1 + cos(2π(x - y))` of
`TrigOneDimRKHS`. -/
theorem kernel_apply (x y : ℝ) :
    RKHS.kernel TrigOneDimRKHS x y 1 = 1 + Real.cos (2 * Real.pi * (x - y)) := by
  have hker : RKHS.scalarKer TrigOneDimRKHS y =
      ⟨!₂[(1 : ℝ), Real.cos (2 * Real.pi * y), Real.sin (2 * Real.pi * y)]⟩ := by
    refine ext_inner_right ℝ fun f ↦ ?_
    rw [RKHS.inner_scalarKer_left, inner_def, Fin.sum_univ_three, coe_apply]
    simp
  rw [← RKHS.scalarKer_apply, hker, coe_apply,
    show 2 * Real.pi * (x - y) = 2 * Real.pi * x - 2 * Real.pi * y by ring, Real.cos_sub]
  simp; ring

end TrigOneDimRKHS

/-- Continuous linear first-derivative functional `f ↦ f'(x)` on `TrigOneDimRKHS`. -/
def trigD1 (x : ℝ) : TrigOneDimRKHS →L[ℝ] ℝ :=
  (-(2 * Real.pi * Real.sin (2 * Real.pi * x))) • TrigOneDimRKHS.coordCLM 1 +
    (2 * Real.pi * Real.cos (2 * Real.pi * x)) • TrigOneDimRKHS.coordCLM 2
/-- Definitional equation for `trigD1`. -/
theorem trigD1_def (x : ℝ) :
    trigD1 x = (-(2 * Real.pi * Real.sin (2 * Real.pi * x))) • TrigOneDimRKHS.coordCLM 1 +
      (2 * Real.pi * Real.cos (2 * Real.pi * x)) • TrigOneDimRKHS.coordCLM 2 := by rfl
/-- Pointwise evaluation of `trigD1`. -/
@[simp, grind =] theorem trigD1_apply (x : ℝ) (f : TrigOneDimRKHS) :
    trigD1 x f = -(2 * Real.pi * Real.sin (2 * Real.pi * x)) * f.coeffs 1 +
      (2 * Real.pi * Real.cos (2 * Real.pi * x)) * f.coeffs 2 := by simp [trigD1_def]

/-- Continuous linear second-derivative functional `f ↦ f''(x)` on `TrigOneDimRKHS`. -/
def trigD2 (x : ℝ) : TrigOneDimRKHS →L[ℝ] ℝ :=
  (-((2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x))) • TrigOneDimRKHS.coordCLM 1 +
    (-((2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * x))) • TrigOneDimRKHS.coordCLM 2
/-- Definitional equation for `trigD2`. -/
theorem trigD2_def (x : ℝ) :
    trigD2 x = (-((2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x))) • TrigOneDimRKHS.coordCLM 1 +
      (-((2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * x))) • TrigOneDimRKHS.coordCLM 2 := by rfl
/-- Pointwise evaluation of `trigD2`. -/
@[simp, grind =] theorem trigD2_apply (x : ℝ) (f : TrigOneDimRKHS) :
    trigD2 x f = -((2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x)) * f.coeffs 1 +
      (-((2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * x))) * f.coeffs 2 := by simp [trigD2_def]

/-- `trigD1 x` computes the exact calculus derivative `deriv (⇑f) x` for every
`f : TrigOneDimRKHS` and `x : ℝ`. -/
theorem trigD1_eq_deriv (f : TrigOneDimRKHS) (x : ℝ) :
    trigD1 x f = deriv (⇑f) x := by
  have hfun : (⇑f) = ((fun _ : ℝ ↦ f.coeffs 0) +
      fun s : ℝ ↦ Real.cos (2 * Real.pi * s) * f.coeffs 1) +
      fun s : ℝ ↦ Real.sin (2 * Real.pi * s) * f.coeffs 2 :=
    funext fun s ↦ TrigOneDimRKHS.coe_apply f s
  have hd : HasDerivAt (⇑f) (trigD1 x f) x := by
    rw [hfun, trigD1_apply]
    have h1 := (((hasDerivAt_id' x).const_mul (2 * Real.pi)).cos).mul_const (f.coeffs 1)
    have h2 := (((hasDerivAt_id' x).const_mul (2 * Real.pi)).sin).mul_const (f.coeffs 2)
    convert ((hasDerivAt_const x (f.coeffs 0)).add h1).add h2 using 1
    ring
  exact hd.deriv.symm

/-- `trigD2 x` computes the exact iterated second derivative `deriv (deriv (⇑f)) x` for every
`f : TrigOneDimRKHS` and `x : ℝ`. -/
theorem trigD2_eq_deriv_deriv (f : TrigOneDimRKHS) (x : ℝ) :
    trigD2 x f = deriv (deriv (⇑f)) x := by
  have hfun : deriv (⇑f) = (fun s : ℝ ↦ (-(2 * Real.pi * f.coeffs 1)) *
      Real.sin (2 * Real.pi * s)) +
      fun s : ℝ ↦ (2 * Real.pi * f.coeffs 2) * Real.cos (2 * Real.pi * s) :=
    funext fun s ↦ by rw [← trigD1_eq_deriv f s, trigD1_apply]; dsimp only [Pi.add_apply]; ring
  have hd : HasDerivAt (deriv (⇑f)) (trigD2 x f) x := by
    rw [hfun, trigD2_apply]
    have h1 := (((hasDerivAt_id' x).const_mul (2 * Real.pi)).sin).const_mul
      (-(2 * Real.pi * f.coeffs 1))
    have h2 := (((hasDerivAt_id' x).const_mul (2 * Real.pi)).cos).const_mul
      (2 * Real.pi * f.coeffs 2)
    convert h1.add h2 using 1
    ring
  exact hd.deriv.symm

/-- Strict positive definiteness of the `u`-Gram matrix on `TrigOneDimRKHS` for collocation at
`0` with exact derivative functionals `trigD1` and `trigD2`. -/
theorem posDef_dualGram_trigOneDimPhiU :
    (dualGram TrigOneDimRKHS (oneDimPhiU (fun _ : Fin 1 ↦ (0 : ℝ)) trigD1 trigD2)).PosDef := by
  rw [posDef_dualGram_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g (Sum.inl 0) = 0 := by
    simpa [Fintype.sum_sum_type, oneDimPhiU_def] using DFunLike.congr_fun hg ⟨!₂[(1 : ℝ), 0, 0]⟩
  have h2 : g (Sum.inr (Sum.inl 0)) = 0 := by
    simpa [Fintype.sum_sum_type, oneDimPhiU_def, Real.pi_ne_zero] using
      DFunLike.congr_fun hg ⟨!₂[(0 : ℝ), 0, 1]⟩
  have h1 : g (Sum.inr (Sum.inr 0)) = 0 := by
    simpa [Fintype.sum_sum_type, oneDimPhiU_def, h0, Real.pi_ne_zero] using
      DFunLike.congr_fun hg ⟨!₂[(0 : ℝ), 1, 0]⟩
  rintro (i | (i | i)) <;> rw [Subsingleton.elim i 0] <;> simp [h0, h1, h2]

/-- Strict positive definiteness of the `m`-Gram matrix on `TrigOneDimRKHS` for collocation at `0`
and density observation at `1 / 2`. -/
theorem posDef_dualGram_trigOneDimPhiM :
    (dualGram TrigOneDimRKHS
      (oneDimPhiM (fun _ : Fin 1 ↦ (0 : ℝ)) trigD1 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))).PosDef := by
  rw [posDef_dualGram_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg
  have hpi_half : 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi := by ring
  have h0 : g (Sum.inl 0) + g (Sum.inr (Sum.inr 0)) = 0 := by
    simpa [Fintype.sum_sum_type, oneDimPhiM_def] using DFunLike.congr_fun hg ⟨!₂[(1 : ℝ), 0, 0]⟩
  have h1 : g (Sum.inl 0) - g (Sum.inr (Sum.inr 0)) = 0 := by
    simpa [Fintype.sum_sum_type, oneDimPhiM_def, hpi_half, sub_eq_add_neg] using
      DFunLike.congr_fun hg ⟨!₂[(0 : ℝ), 1, 0]⟩
  have h2 : g (Sum.inr (Sum.inl 0)) = 0 := by
    simpa [Fintype.sum_sum_type, oneDimPhiM_def, hpi_half, Real.pi_ne_zero] using
      DFunLike.congr_fun hg ⟨!₂[(0 : ℝ), 0, 1]⟩
  rintro (i | (i | i)) <;> rw [Subsingleton.elim i 0] <;> linarith

/-- Strict positive definiteness of the `V`-Gram matrix on `TrigOneDimRKHS` for collocation at `0`
and potential observation at `1 / 2`. -/
theorem posDef_dualGram_trigOneDimPhiV :
    (dualGram TrigOneDimRKHS
      (oneDimPhiV TrigOneDimRKHS (fun _ : Fin 1 ↦ (0 : ℝ))
        (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))).PosDef := by
  rw [posDef_dualGram_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg
  have hpi_half : 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi := by ring
  have h0 : g (Sum.inl 0) + g (Sum.inr 0) = 0 := by
    simpa [Fintype.sum_sum_type, oneDimPhiV_def] using DFunLike.congr_fun hg ⟨!₂[(1 : ℝ), 0, 0]⟩
  have h1 : g (Sum.inl 0) - g (Sum.inr 0) = 0 := by
    simpa [Fintype.sum_sum_type, oneDimPhiV_def, hpi_half, sub_eq_add_neg] using
      DFunLike.congr_fun hg ⟨!₂[(0 : ℝ), 1, 0]⟩
  rintro (i | i) <;> rw [Subsingleton.elim i 0] <;> linarith

/-- Complete joint non-vacuity witness on `TrigOneDimRKHS`: `trigD1` and `trigD2` are genuine
calculus first and second derivatives on the RKHS, all three dual Gram matrices for `(u, m, V)`
are strictly positive definite, and there exist `(u^*, m^*, V^*, Hbar^*)` in `TrigOneDimRKHS`
simultaneously solving `SolvesOneDimStationaryMFG`, satisfying `IsOneDimOptFeasible`, and
realizing the exact `oneDimOptObjective`–`oneDimFinObjective` representer equivalence. -/
theorem trigOneDimOptRecovery_witness :
    let x_col : Fin 1 → ℝ := fun _ ↦ 0
    let x_obs : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let Sigma_cov : Matrix (Fin 1) (Fin 1) ℝ := 1
    (∀ (f : TrigOneDimRKHS) (x : ℝ), trigD1 x f = deriv (⇑f) x) ∧
    (∀ (f : TrigOneDimRKHS) (x : ℝ), trigD2 x f = deriv (deriv (⇑f)) x) ∧
    (dualGram TrigOneDimRKHS (oneDimPhiU x_col trigD1 trigD2)).PosDef ∧
    (dualGram TrigOneDimRKHS (oneDimPhiM x_col trigD1 x_obs)).PosDef ∧
    (dualGram TrigOneDimRKHS (oneDimPhiV TrigOneDimRKHS x_col x_obs)).PosDef ∧
    ∃ (u m V : TrigOneDimRKHS) (Hbar : ℝ),
      SolvesOneDimStationaryMFG (⇑V) (⇑u) (⇑m) Hbar ∧
      IsOneDimOptFeasible x_col trigD1 trigD2 trigD1 u m V Hbar ∧
      oneDimOptObjective x_col x_obs 1 (fun _ ↦ 1) x_obs Sigma_cov (fun _ ↦ 2) 1
          (dualInterpolant TrigOneDimRKHS (oneDimPhiU x_col trigD1 trigD2)
            (dualEval TrigOneDimRKHS (oneDimPhiU x_col trigD1 trigD2) u))
          (dualInterpolant TrigOneDimRKHS (oneDimPhiM x_col trigD1 x_obs)
            (dualEval TrigOneDimRKHS (oneDimPhiM x_col trigD1 x_obs) m))
          (dualInterpolant TrigOneDimRKHS (oneDimPhiV TrigOneDimRKHS x_col x_obs)
            (dualEval TrigOneDimRKHS (oneDimPhiV TrigOneDimRKHS x_col x_obs) V)) Hbar =
        oneDimFinObjective TrigOneDimRKHS x_col trigD1 trigD2 trigD1 x_obs 1 (fun _ ↦ 1)
          x_obs Sigma_cov (fun _ ↦ 2) 1
          (dualEval TrigOneDimRKHS (oneDimPhiU x_col trigD1 trigD2) u)
          (dualEval TrigOneDimRKHS (oneDimPhiM x_col trigD1 x_obs) m)
          (dualEval TrigOneDimRKHS (oneDimPhiV TrigOneDimRKHS x_col x_obs) V) Hbar := by
  intro x_col x_obs Sigma_cov
  refine ⟨trigD1_eq_deriv, trigD2_eq_deriv_deriv, posDef_dualGram_trigOneDimPhiU,
    posDef_dualGram_trigOneDimPhiM, posDef_dualGram_trigOneDimPhiV, ?_⟩
  let u : TrigOneDimRKHS := 0
  let m : TrigOneDimRKHS := ⟨!₂[(1 : ℝ), 0, 0]⟩
  let V : TrigOneDimRKHS := ⟨!₂[(2 : ℝ), 0, 0]⟩
  have hu_eq : (⇑u) = (0 : ℝ → ℝ) := RKHS.coe_zero
  have hm_eq : (⇑m) = fun _ : ℝ ↦ (1 : ℝ) := funext fun x ↦ by simp [m, TrigOneDimRKHS.coe_apply]
  have hV_eq : (⇑V) = fun _ : ℝ ↦ (2 : ℝ) := funext fun x ↦ by simp [V, TrigOneDimRKHS.coe_apply]
  have hsol : SolvesOneDimStationaryMFG (⇑V) (⇑u) (⇑m) 1 := by
    rw [hu_eq, hm_eq, hV_eq, SolvesOneDimStationaryMFG_iff]
    refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨contDiff_const, contDiff_const⟩,
      fun x ↦ ?_, fun x ↦ ?_, by simp, by simp⟩
    · simp [Pi.zero_def]; norm_num
    · simp [Pi.zero_def]
  have hfeas : IsOneDimOptFeasible x_col trigD1 trigD2 trigD1 u m V 1 :=
    solvesOneDimStationaryMFG_to_isOneDimOptFeasible x_col trigD1 trigD2 trigD1
      (trigD1_eq_deriv u) (trigD2_eq_deriv_deriv u) (trigD1_eq_deriv m) hsol
  exact ⟨u, m, V, 1, hsol, hfeas,
    oneDimOptObjective_dualInterpolant_eq x_col trigD1 trigD2 trigD1 x_obs 1 (fun _ ↦ 1)
      x_obs Sigma_cov (fun _ ↦ 2) 1 posDef_dualGram_trigOneDimPhiU
      posDef_dualGram_trigOneDimPhiM posDef_dualGram_trigOneDimPhiV _ _ _ 1⟩

end TrigOneDimRKHS

end Papers.arxiv_2312_06625

end
