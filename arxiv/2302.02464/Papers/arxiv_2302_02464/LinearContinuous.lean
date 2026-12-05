module

/- Source paper attribution (adapted work):
   Adapted from: Ashutosh Bijalwan and José J Muñoz,
   "On the numerical stability of discretised Optimal Control Problems",
   arXiv:2302.02464 (v1), https://arxiv.org/abs/2302.02464v1,
   DOI: 10.1007/978-3-031-50000-8_13. Copyright (c) 2023 Ashutosh Bijalwan
   and José J Muñoz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Linear Optimal Control of a Propelled Body

Continuous-time linear-quadratic optimal control problem for a propelled body subject to linear
hydrodynamic drag and constant gravitational acceleration, formalized under standard Lean axioms
from Section 3 of Ashutosh Bijalwan and José J Muñoz, *On the numerical stability of discretised
Optimal Control Problems* (`arXiv:2302.02464v1`).

## Main declarations

- **Dynamics, initial-value problem, and tracking cost**:
  `Papers.arxiv_2302_02464.propelledDrift`, `Papers.arxiv_2302_02464.IsPropelledStateIVP`,
  `Papers.arxiv_2302_02464.propelledCost`.
- **Closed-form characteristic rate, particular equilibrium, and boundary coefficients**:
  `Papers.arxiv_2302_02464.propelledGamma`, `Papers.arxiv_2302_02464.propelledGamma_pos`,
  `Papers.arxiv_2302_02464.propelledGamma_sq`,
  `Papers.arxiv_2302_02464.b_div_m_lt_propelledGamma`,
  `Papers.arxiv_2302_02464.b_lt_m_mul_propelledGamma`,
  `Papers.arxiv_2302_02464.b_add_m_mul_propelledGamma_pos`,
  `Papers.arxiv_2302_02464.propelledParticularState`,
  `Papers.arxiv_2302_02464.propelledParticularAdjoint`,
  `Papers.arxiv_2302_02464.propelledParticularState_sub_b_div_m_mul_particularAdjoint`,
  `Papers.arxiv_2302_02464.b_div_m_mul_particularState_add_particularAdjoint_div_eq_neg`,
  `Papers.arxiv_2302_02464.propelledDenomC1`, `Papers.arxiv_2302_02464.propelledDenomC1_neg`,
  `Papers.arxiv_2302_02464.propelledDenomC1_ne_zero`,
  `Papers.arxiv_2302_02464.propelledCoeffC1`, `Papers.arxiv_2302_02464.propelledCoeffC2`.
- **Closed-form state, adjoint, and control trajectories**:
  `Papers.arxiv_2302_02464.propelledOptState`, `Papers.arxiv_2302_02464.propelledOptAdjoint`,
  `Papers.arxiv_2302_02464.propelledOptControl`,
  `Papers.arxiv_2302_02464.propelledPrintedControl`.
- **Boundary conditions, Hamiltonian boundary-value problem, and global optimality**:
  `Papers.arxiv_2302_02464.propelledOptState_zero`,
  `Papers.arxiv_2302_02464.propelledOptAdjoint_terminal`,
  `Papers.arxiv_2302_02464.hasDerivAt_propelledOptState`,
  `Papers.arxiv_2302_02464.hasDerivAt_propelledOptAdjoint`,
  `Papers.arxiv_2302_02464.propelledOptControl_optimality`,
  `Papers.arxiv_2302_02464.isPropelledStateIVP_propelledOpt`,
  `Papers.arxiv_2302_02464.propelledCost_sub_propelledOpt`,
  `Papers.arxiv_2302_02464.propelledCost_propelledOpt_le`,
  `Papers.arxiv_2302_02464.propelledCost_eq_propelledOpt_iff`.
- **Continuous-time non-oscillation (at most one critical point unless constant)**:
  `Papers.arxiv_2302_02464.propelledOptState_eq_const_of_deriv_eq_zero`,
  `Papers.arxiv_2302_02464.propelledOptAdjoint_eq_const_of_deriv_eq_zero`,
  `Papers.arxiv_2302_02464.propelledOptControl_eq_const_of_deriv_eq_zero`.
- **Benchmark counterexample for the printed control sign**:
  `Papers.arxiv_2302_02464.propelledOptAdjoint_benchmark_zero_neg`,
  `Papers.arxiv_2302_02464.not_hasDerivAt_propelledPrintedControl_benchmark`,
  `Papers.arxiv_2302_02464.not_isPropelledStateIVP_propelledPrintedControl_benchmark`.

## Source correspondence

Anchored to `BijalwanMunoz_IUTAM.tex` (`arXiv:2302.02464v1`,
Section 3, lines 154–189):

- `\label{e:8}` (lines 159–165): `Papers.arxiv_2302_02464.propelledDrift`,
  `Papers.arxiv_2302_02464.IsPropelledStateIVP`.
- `\label{e:9}` (lines 167–170): `Papers.arxiv_2302_02464.propelledCost`,
  `Papers.arxiv_2302_02464.propelledCost_sub_propelledOpt`,
  `Papers.arxiv_2302_02464.propelledCost_propelledOpt_le`,
  `Papers.arxiv_2302_02464.propelledCost_eq_propelledOpt_iff`.
- `\label{e:10}`, `\label{e:2c58b}` (lines 173–188):
  `Papers.arxiv_2302_02464.propelledGamma`, `Papers.arxiv_2302_02464.propelledParticularState`,
  `Papers.arxiv_2302_02464.propelledParticularAdjoint`,
  `Papers.arxiv_2302_02464.propelledDenomC1`, `Papers.arxiv_2302_02464.propelledCoeffC1`,
  `Papers.arxiv_2302_02464.propelledCoeffC2`, `Papers.arxiv_2302_02464.propelledOptState`,
  `Papers.arxiv_2302_02464.propelledOptAdjoint`, `Papers.arxiv_2302_02464.propelledOptControl`,
  `Papers.arxiv_2302_02464.propelledPrintedControl`,
  `Papers.arxiv_2302_02464.propelledOptState_zero`,
  `Papers.arxiv_2302_02464.propelledOptAdjoint_terminal`,
  `Papers.arxiv_2302_02464.hasDerivAt_propelledOptState`,
  `Papers.arxiv_2302_02464.hasDerivAt_propelledOptAdjoint`,
  `Papers.arxiv_2302_02464.propelledOptControl_optimality`,
  `Papers.arxiv_2302_02464.isPropelledStateIVP_propelledOpt`,
  `Papers.arxiv_2302_02464.propelledOptState_eq_const_of_deriv_eq_zero`,
  `Papers.arxiv_2302_02464.propelledOptAdjoint_eq_const_of_deriv_eq_zero`,
  `Papers.arxiv_2302_02464.propelledOptControl_eq_const_of_deriv_eq_zero`.

## Formalization notes

In `BijalwanMunoz_IUTAM.tex:177` (`\label{e:10}`, `arXiv:2302.02464v1`, Section 3), the third
closed-form equation prints `u(t) = \lambda(t) / (\alpha m)` with a positive sign, whereas the
optimality condition `\alpha u + \lambda / m = 0` in `\label{e:5}`, and `\label{e:19Lc}` gives
`u(t) = -\lambda(t) / (\alpha m)`. Both the
optimality-consistent control `Papers.arxiv_2302_02464.propelledOptControl`
(`-\lambda(t) / (\alpha m)`) and the literally printed expression
`Papers.arxiv_2302_02464.propelledPrintedControl` (`\lambda(t) / (\alpha m)`) are formalized
here. On the benchmark parameter tuple
`(m, b, a, v_o, v_t, \alpha, T) = (1, 1, 1, 0, 20, 1, 10)` (line 365 with `\alpha = 1`),
`Papers.arxiv_2302_02464.propelledOptAdjoint_benchmark_zero_neg` proves `\lambda(0) < 0`, from
which `Papers.arxiv_2302_02464.not_hasDerivAt_propelledPrintedControl_benchmark` and
`Papers.arxiv_2302_02464.not_isPropelledStateIVP_propelledPrintedControl_benchmark` show that
the printed sign does not satisfy the state ODE at `t = 0` with
`Papers.arxiv_2302_02464.propelledOptState`.
-/

public section

namespace Papers.arxiv_2302_02464

open MeasureTheory Set

/-! ### 1. Dynamics, Initial-Value Problem, and Tracking Cost Functional -/

/-- State velocity drift `-(b / m) * v + u / m - a` of a propelled body of mass `m` subject to
linear drag coefficient `b`, gravitational acceleration `a`, velocity `v`, and thrust force `u`. -/
noncomputable def propelledDrift (m b a v u : ℝ) : ℝ :=
  -(b / m) * v + u / m - a

lemma propelledDrift_def (m b a v u : ℝ) :
    propelledDrift m b a v u = -(b / m) * v + u / m - a := by rfl

@[simp, grind =]
lemma propelledDrift_apply (m b a v u : ℝ) :
    propelledDrift m b a v u = -(b / m) * v + u / m - a := by rfl

/-- Predicate asserting that `v : ℝ → ℝ` solves the propelled-body state initial-value problem on
`[0, T]` with initial velocity `v 0 = v_o` and pointwise derivative
`Papers.arxiv_2302_02464.propelledDrift m b a (v t) (u t)` at every `t ∈ Set.Icc 0 T`. -/
def IsPropelledStateIVP (m b a v_o T : ℝ) (v u : ℝ → ℝ) : Prop :=
  v 0 = v_o ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt v (propelledDrift m b a (v t) (u t)) t

lemma isPropelledStateIVP_def (m b a v_o T : ℝ) (v u : ℝ → ℝ) :
    IsPropelledStateIVP m b a v_o T v u =
      (v 0 = v_o ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt v (propelledDrift m b a (v t) (u t)) t) := by rfl

@[simp, grind =]
lemma isPropelledStateIVP_iff {m b a v_o T : ℝ} {v u : ℝ → ℝ} :
    IsPropelledStateIVP m b a v_o T v u ↔
      v 0 = v_o ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt v (propelledDrift m b a (v t) (u t)) t := by rfl

/-- Initial condition `v 0 = v_o` extracted from
`Papers.arxiv_2302_02464.IsPropelledStateIVP`. -/
theorem IsPropelledStateIVP.init {m b a v_o T : ℝ} {v u : ℝ → ℝ}
    (h : IsPropelledStateIVP m b a v_o T v u) : v 0 = v_o :=
  h.1

/-- Pointwise state derivative on `[0, T]` extracted from
`Papers.arxiv_2302_02464.IsPropelledStateIVP`. -/
theorem IsPropelledStateIVP.hasDerivAt {m b a v_o T t : ℝ} {v u : ℝ → ℝ}
    (h : IsPropelledStateIVP m b a v_o T v u) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt v (propelledDrift m b a (v t) (u t)) t :=
  h.2 t ht

/-- Any solution of `Papers.arxiv_2302_02464.IsPropelledStateIVP` on `[0, T]` is continuous on
`[0, T]`. -/
theorem IsPropelledStateIVP.continuousOn {m b a v_o T : ℝ} {v u : ℝ → ℝ}
    (h : IsPropelledStateIVP m b a v_o T v u) : ContinuousOn v (Set.Icc 0 T) :=
  fun _ ht ↦ (h.hasDerivAt ht).continuousAt.continuousWithinAt

/-- Quadratic velocity-tracking and thrust-effort cost functional
`∫ t in (0 : ℝ)..T, ((1 / 2) * (v t - v_t) ^ 2 + (α / 2) * u t ^ 2)` with target velocity `v_t`,
control regularization weight `α`, and horizon `T`. -/
noncomputable def propelledCost (v_t α T : ℝ) (v u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * (v t - v_t) ^ 2 + (α / 2) * u t ^ 2)

lemma propelledCost_def (v_t α T : ℝ) (v u : ℝ → ℝ) :
    propelledCost v_t α T v u =
      ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * (v t - v_t) ^ 2 + (α / 2) * u t ^ 2) := by rfl

@[simp, grind =]
lemma propelledCost_apply (v_t α T : ℝ) (v u : ℝ → ℝ) :
    propelledCost v_t α T v u =
      ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * (v t - v_t) ^ 2 + (α / 2) * u t ^ 2) := by rfl

/-! ### 2. Closed-Form Characteristic Rate, Equilibrium, and Trajectories -/

/-- Characteristic exponential rate `γ = √(b ^ 2 / m ^ 2 + 1 / (α * m ^ 2))` of the linear
Hamiltonian boundary-value problem for the propelled body. -/
noncomputable def propelledGamma (m b α : ℝ) : ℝ :=
  √(b ^ 2 / m ^ 2 + 1 / (α * m ^ 2))

lemma propelledGamma_def (m b α : ℝ) :
    propelledGamma m b α = √(b ^ 2 / m ^ 2 + 1 / (α * m ^ 2)) := by rfl

/-- For `0 < m` and `0 < α` (and arbitrary real drag `b`),
`Papers.arxiv_2302_02464.propelledGamma m b α` is strictly positive. -/
theorem propelledGamma_pos {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    0 < propelledGamma m b α := by
  rw [propelledGamma_def]
  exact Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos
    (div_nonneg (sq_nonneg b) (sq_nonneg m))
    (one_div_pos.mpr (mul_pos hα (sq_pos_of_pos hm))))

/-- For `0 < m` and `0 < α`, `Papers.arxiv_2302_02464.propelledGamma m b α` is nonzero. -/
theorem propelledGamma_ne_zero {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    propelledGamma m b α ≠ 0 :=
  (propelledGamma_pos hm hα).ne'

/-- Exact square `propelledGamma m b α ^ 2 = b ^ 2 / m ^ 2 + 1 / (α * m ^ 2)` for `0 < m` and
`0 < α`. -/
theorem propelledGamma_sq {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    propelledGamma m b α ^ 2 = b ^ 2 / m ^ 2 + 1 / (α * m ^ 2) := by
  rw [propelledGamma_def]
  exact Real.sq_sqrt (add_pos_of_nonneg_of_pos
    (div_nonneg (sq_nonneg b) (sq_nonneg m))
    (one_div_pos.mpr (mul_pos hα (sq_pos_of_pos hm)))).le

private lemma alpha_mul_sq_propelledGamma_sq {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    α * m ^ 2 * propelledGamma m b α ^ 2 = α * b ^ 2 + 1 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  rw [propelledGamma_sq hm hα]
  field_simp

private lemma abs_b_lt_m_mul_propelledGamma {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    |b| < m * propelledGamma m b α := by
  have hmγ_pos : 0 < m * propelledGamma m b α := mul_pos hm (propelledGamma_pos hm hα)
  have hsq : |b| ^ 2 < (m * propelledGamma m b α) ^ 2 := by
    rw [sq_abs, mul_pow, propelledGamma_sq hm hα]
    have hm_ne : m ≠ 0 := hm.ne'
    have hinv_pos : 0 < 1 / α := one_div_pos.mpr hα
    have expand : m ^ 2 * (b ^ 2 / m ^ 2 + 1 / (α * m ^ 2)) = b ^ 2 + 1 / α := by
      field_simp
    linarith
  nlinarith [abs_nonneg b]

/-- For `0 < m` and `0 < α` (and arbitrary real drag `b`), `b < m * propelledGamma m b α`. -/
theorem b_lt_m_mul_propelledGamma {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    b < m * propelledGamma m b α :=
  (le_abs_self b).trans_lt (abs_b_lt_m_mul_propelledGamma hm hα)

/-- For `0 < m` and `0 < α` (and arbitrary real drag `b`), `b / m < propelledGamma m b α`. -/
theorem b_div_m_lt_propelledGamma {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    b / m < propelledGamma m b α :=
  (div_lt_iff₀ hm).mpr (by simpa [mul_comm] using b_lt_m_mul_propelledGamma hm hα)

/-- For `0 < m` and `0 < α` (and arbitrary real drag `b`), `0 < b + m * propelledGamma m b α`. -/
theorem b_add_m_mul_propelledGamma_pos {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    0 < b + m * propelledGamma m b α := by
  have h : -(m * propelledGamma m b α) < b :=
    (abs_lt.mp (abs_b_lt_m_mul_propelledGamma (b := b) hm hα)).1
  linarith

/-- Particular equilibrium velocity `v_p = (v_t - α * b * m * a) / (α * m ^ 2 * γ ^ 2)` of the
continuous linear propelled-body optimal control problem. -/
noncomputable def propelledParticularState (m b a v_t α : ℝ) : ℝ :=
  (v_t - α * b * m * a) / (α * m ^ 2 * propelledGamma m b α ^ 2)

lemma propelledParticularState_def (m b a v_t α : ℝ) :
    propelledParticularState m b a v_t α =
      (v_t - α * b * m * a) / (α * m ^ 2 * propelledGamma m b α ^ 2) := by rfl

/-- Particular equilibrium adjoint covector `λ_p = -(b * v_t + m * a) / (m * γ ^ 2)` of the
continuous linear propelled-body optimal control problem. -/
noncomputable def propelledParticularAdjoint (m b a v_t α : ℝ) : ℝ :=
  -(b * v_t + m * a) / (m * propelledGamma m b α ^ 2)

lemma propelledParticularAdjoint_def (m b a v_t α : ℝ) :
    propelledParticularAdjoint m b a v_t α =
      -(b * v_t + m * a) / (m * propelledGamma m b α ^ 2) := by rfl

/-- For `0 < m` and `0 < α`, the particular equilibrium pair satisfies the adjoint stationarity
identity `v_p - (b / m) * λ_p = v_t`. -/
theorem propelledParticularState_sub_b_div_m_mul_particularAdjoint
    {m b a v_t α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    propelledParticularState m b a v_t α -
      (b / m) * propelledParticularAdjoint m b a v_t α = v_t := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hγ_ne : propelledGamma m b α ≠ 0 := propelledGamma_ne_zero hm hα
  have hden : α * m ^ 2 * propelledGamma m b α ^ 2 = α * b ^ 2 + 1 :=
    alpha_mul_sq_propelledGamma_sq hm hα
  have hden_ne : α * b ^ 2 + 1 ≠ 0 := by positivity
  rw [propelledParticularState_def, propelledParticularAdjoint_def]
  have hcomb :
      (v_t - α * b * m * a) / (α * m ^ 2 * propelledGamma m b α ^ 2) -
        b / m * (-(b * v_t + m * a) / (m * propelledGamma m b α ^ 2)) =
      (α * b ^ 2 + 1) * v_t / (α * m ^ 2 * propelledGamma m b α ^ 2) := by
    field_simp
    ring
  rw [hcomb, hden, mul_div_cancel_left₀ _ hden_ne]

/-- For `0 < m` and `0 < α`, the particular equilibrium pair satisfies the state equilibrium
identity `(b / m) * v_p + λ_p / (α * m ^ 2) = -a`. -/
theorem b_div_m_mul_particularState_add_particularAdjoint_div_eq_neg
    {m b a v_t α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (b / m) * propelledParticularState m b a v_t α +
      propelledParticularAdjoint m b a v_t α / (α * m ^ 2) = -a := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hγ_ne : propelledGamma m b α ≠ 0 := propelledGamma_ne_zero hm hα
  have hden : α * m ^ 2 * propelledGamma m b α ^ 2 = α * b ^ 2 + 1 :=
    alpha_mul_sq_propelledGamma_sq hm hα
  have hden_ne : α * b ^ 2 + 1 ≠ 0 := by positivity
  rw [propelledParticularState_def, propelledParticularAdjoint_def]
  have hcomb :
      b / m * ((v_t - α * b * m * a) / (α * m ^ 2 * propelledGamma m b α ^ 2)) +
        -(b * v_t + m * a) / (m * propelledGamma m b α ^ 2) / (α * m ^ 2) =
      -((α * b ^ 2 + 1) * a) / (α * m ^ 2 * propelledGamma m b α ^ 2) := by
    field_simp
    ring
  rw [hcomb, hden, neg_div, mul_div_cancel_left₀ _ hden_ne]

/-- Boundary-value denominator
`(b - m * γ) * exp (-γ * T) - (b + m * γ) * exp (γ * T)` appearing in `C_1`. -/
noncomputable def propelledDenomC1 (m b α T : ℝ) : ℝ :=
  (b - m * propelledGamma m b α) * Real.exp (-propelledGamma m b α * T) -
    (b + m * propelledGamma m b α) * Real.exp (propelledGamma m b α * T)

lemma propelledDenomC1_def (m b α T : ℝ) :
    propelledDenomC1 m b α T =
      (b - m * propelledGamma m b α) * Real.exp (-propelledGamma m b α * T) -
        (b + m * propelledGamma m b α) * Real.exp (propelledGamma m b α * T) := by rfl

/-- For `0 < m`, `0 < α`, arbitrary real drag `b`, and every horizon `T : ℝ`, the boundary-value
denominator `Papers.arxiv_2302_02464.propelledDenomC1 m b α T` is strictly negative. -/
theorem propelledDenomC1_neg {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) (T : ℝ) :
    propelledDenomC1 m b α T < 0 := by
  rw [propelledDenomC1_def]
  have hsub : b - m * propelledGamma m b α < 0 := sub_neg.mpr (b_lt_m_mul_propelledGamma hm hα)
  have hadd : 0 < b + m * propelledGamma m b α := b_add_m_mul_propelledGamma_pos hm hα
  have hexp_neg : 0 < Real.exp (-propelledGamma m b α * T) := Real.exp_pos _
  have hexp_pos : 0 < Real.exp (propelledGamma m b α * T) := Real.exp_pos _
  linarith [mul_neg_of_neg_of_pos hsub hexp_neg, mul_pos hadd hexp_pos]

/-- For `0 < m`, `0 < α`, arbitrary real drag `b`, and every horizon `T : ℝ`, the boundary-value
denominator `Papers.arxiv_2302_02464.propelledDenomC1 m b α T` is nonzero. -/
theorem propelledDenomC1_ne_zero {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) (T : ℝ) :
    propelledDenomC1 m b α T ≠ 0 :=
  (propelledDenomC1_neg hm hα T).ne

/-- First boundary-value integration constant
`C_1 = (m * (v_o - v_p) * exp (-γ * T) + (b + m * γ) * λ_p) / propelledDenomC1 m b α T`. -/
noncomputable def propelledCoeffC1 (m b a v_o v_t α T : ℝ) : ℝ :=
  (m * (v_o - propelledParticularState m b a v_t α) * Real.exp (-propelledGamma m b α * T) +
    (b + m * propelledGamma m b α) * propelledParticularAdjoint m b a v_t α) /
    propelledDenomC1 m b α T

lemma propelledCoeffC1_def (m b a v_o v_t α T : ℝ) :
    propelledCoeffC1 m b a v_o v_t α T =
      (m * (v_o - propelledParticularState m b a v_t α) * Real.exp (-propelledGamma m b α * T) +
        (b + m * propelledGamma m b α) * propelledParticularAdjoint m b a v_t α) /
        propelledDenomC1 m b α T := by rfl

/-- Second boundary-value integration constant
`C_2 = (m * (v_o - v_p) - (b - m * γ) * C_1) / (b + m * γ)`. -/
noncomputable def propelledCoeffC2 (m b a v_o v_t α T : ℝ) : ℝ :=
  (m * (v_o - propelledParticularState m b a v_t α) -
    (b - m * propelledGamma m b α) * propelledCoeffC1 m b a v_o v_t α T) /
    (b + m * propelledGamma m b α)

lemma propelledCoeffC2_def (m b a v_o v_t α T : ℝ) :
    propelledCoeffC2 m b a v_o v_t α T =
      (m * (v_o - propelledParticularState m b a v_t α) -
        (b - m * propelledGamma m b α) * propelledCoeffC1 m b a v_o v_t α T) /
        (b + m * propelledGamma m b α) := by rfl

/-- Closed-form optimal state velocity trajectory
`v(t) = C_1 * (b / m - γ) * exp (γ * t) + C_2 * (b / m + γ) * exp (-γ * t) + v_p`. -/
noncomputable def propelledOptState (m b a v_o v_t α T t : ℝ) : ℝ :=
  propelledCoeffC1 m b a v_o v_t α T * (b / m - propelledGamma m b α) *
    Real.exp (propelledGamma m b α * t) +
  propelledCoeffC2 m b a v_o v_t α T * (b / m + propelledGamma m b α) *
    Real.exp (-propelledGamma m b α * t) +
  propelledParticularState m b a v_t α

lemma propelledOptState_def (m b a v_o v_t α T t : ℝ) :
    propelledOptState m b a v_o v_t α T t =
      propelledCoeffC1 m b a v_o v_t α T * (b / m - propelledGamma m b α) *
        Real.exp (propelledGamma m b α * t) +
      propelledCoeffC2 m b a v_o v_t α T * (b / m + propelledGamma m b α) *
        Real.exp (-propelledGamma m b α * t) +
      propelledParticularState m b a v_t α := by rfl

/-- Closed-form optimal adjoint trajectory `λ(t) = C_1 * exp (γ * t) + C_2 * exp (-γ * t) + λ_p`.
-/
noncomputable def propelledOptAdjoint (m b a v_o v_t α T t : ℝ) : ℝ :=
  propelledCoeffC1 m b a v_o v_t α T * Real.exp (propelledGamma m b α * t) +
  propelledCoeffC2 m b a v_o v_t α T * Real.exp (-propelledGamma m b α * t) +
  propelledParticularAdjoint m b a v_t α

lemma propelledOptAdjoint_def (m b a v_o v_t α T t : ℝ) :
    propelledOptAdjoint m b a v_o v_t α T t =
      propelledCoeffC1 m b a v_o v_t α T * Real.exp (propelledGamma m b α * t) +
      propelledCoeffC2 m b a v_o v_t α T * Real.exp (-propelledGamma m b α * t) +
      propelledParticularAdjoint m b a v_t α := by rfl

/-- Closed-form optimal thrust control trajectory `u(t) = -λ(t) / (α * m)` satisfying the
first-order stationarity condition `α * u(t) + λ(t) / m = 0`. -/
noncomputable def propelledOptControl (m b a v_o v_t α T t : ℝ) : ℝ :=
  -propelledOptAdjoint m b a v_o v_t α T t / (α * m)

lemma propelledOptControl_def (m b a v_o v_t α T t : ℝ) :
    propelledOptControl m b a v_o v_t α T t =
      -propelledOptAdjoint m b a v_o v_t α T t / (α * m) := by rfl

/-- Positive-sign control expression `λ(t) / (α * m)` contrasting with the optimal control
`Papers.arxiv_2302_02464.propelledOptControl` (`-λ(t) / (α * m)`). -/
noncomputable def propelledPrintedControl (m b a v_o v_t α T t : ℝ) : ℝ :=
  propelledOptAdjoint m b a v_o v_t α T t / (α * m)

lemma propelledPrintedControl_def (m b a v_o v_t α T t : ℝ) :
    propelledPrintedControl m b a v_o v_t α T t =
      propelledOptAdjoint m b a v_o v_t α T t / (α * m) := by rfl

/-! ### 3. Boundary Conditions, HBVP Verification, Global Optimality, and Uniqueness -/

/-- For `0 < m` and `0 < α`, `Papers.arxiv_2302_02464.propelledOptState` satisfies the initial
velocity condition `v(0) = v_o` at `t = 0`. -/
theorem propelledOptState_zero {m b a v_o v_t α T : ℝ} (hm : 0 < m) (hα : 0 < α) :
    propelledOptState m b a v_o v_t α T 0 = v_o := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hadd_ne : b + m * propelledGamma m b α ≠ 0 := (b_add_m_mul_propelledGamma_pos hm hα).ne'
  rw [propelledOptState_def, propelledCoeffC2_def, mul_zero, mul_zero, Real.exp_zero]
  field_simp
  ring

/-- For `0 < m` and `0 < α`, `Papers.arxiv_2302_02464.propelledOptAdjoint` satisfies the terminal
transversality condition `λ(T) = 0` at `t = T`. -/
theorem propelledOptAdjoint_terminal {m b a v_o v_t α T : ℝ} (hm : 0 < m) (hα : 0 < α) :
    propelledOptAdjoint m b a v_o v_t α T T = 0 := by
  have hadd_ne : b + m * propelledGamma m b α ≠ 0 := (b_add_m_mul_propelledGamma_pos hm hα).ne'
  have hden_ne : propelledDenomC1 m b α T ≠ 0 := propelledDenomC1_ne_zero hm hα T
  rw [propelledOptAdjoint_def, propelledCoeffC2_def, propelledCoeffC1_def]
  field_simp [hadd_ne, hden_ne]
  rw [propelledDenomC1_def]
  simp only [neg_mul]
  ring

/-- For `0 < m` and `0 < α`, `Papers.arxiv_2302_02464.propelledOptState` has derivative
`Papers.arxiv_2302_02464.propelledDrift` driven by
`Papers.arxiv_2302_02464.propelledOptControl` at every `t : ℝ`. -/
theorem hasDerivAt_propelledOptState {m b a v_o v_t α T : ℝ} (hm : 0 < m) (hα : 0 < α)
    (t : ℝ) :
    HasDerivAt (propelledOptState m b a v_o v_t α T)
      (propelledDrift m b a (propelledOptState m b a v_o v_t α T t)
        (propelledOptControl m b a v_o v_t α T t)) t := by
  have h1 : HasDerivAt (fun s ↦ propelledGamma m b α * s) (propelledGamma m b α) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (propelledGamma m b α)
  have h2 : HasDerivAt (fun s ↦ -propelledGamma m b α * s) (-propelledGamma m b α) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (-propelledGamma m b α)
  have hexp1 : HasDerivAt (fun s ↦ Real.exp (propelledGamma m b α * s))
      (Real.exp (propelledGamma m b α * t) * propelledGamma m b α) t := h1.exp
  have hexp2 : HasDerivAt (fun s ↦ Real.exp (-propelledGamma m b α * s))
      (Real.exp (-propelledGamma m b α * t) * -propelledGamma m b α) t := h2.exp
  have hterm1 := hexp1.const_mul
    (propelledCoeffC1 m b a v_o v_t α T * (b / m - propelledGamma m b α))
  have hterm2 := hexp2.const_mul
    (propelledCoeffC2 m b a v_o v_t α T * (b / m + propelledGamma m b α))
  have hraw := (hterm1.add hterm2).add_const (propelledParticularState m b a v_t α)
  convert hraw using 1
  · ext s; rw [propelledOptState_def]; rfl
  · rw [propelledDrift_apply, propelledOptState_def, propelledOptControl_def]
    have hm_ne : m ≠ 0 := hm.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hγ_sq : propelledGamma m b α ^ 2 = b ^ 2 / m ^ 2 + 1 / (α * m ^ 2) :=
      propelledGamma_sq hm hα
    have hp : (b / m) * propelledParticularState m b a v_t α +
        propelledParticularAdjoint m b a v_t α / (α * m ^ 2) = -a :=
      b_div_m_mul_particularState_add_particularAdjoint_div_eq_neg hm hα
    have hc1 : -(b / m) * (b / m - propelledGamma m b α) - 1 / (α * m ^ 2) =
        (b / m - propelledGamma m b α) * propelledGamma m b α := by
      calc -(b / m) * (b / m - propelledGamma m b α) - 1 / (α * m ^ 2)
          = -((b / m) ^ 2 + 1 / (α * m ^ 2)) + b / m * propelledGamma m b α := by ring
        _ = -propelledGamma m b α ^ 2 + b / m * propelledGamma m b α := by rw [div_pow, ← hγ_sq]
        _ = (b / m - propelledGamma m b α) * propelledGamma m b α := by ring
    have hc2 : -(b / m) * (b / m + propelledGamma m b α) - 1 / (α * m ^ 2) =
        -(b / m + propelledGamma m b α) * propelledGamma m b α := by
      calc -(b / m) * (b / m + propelledGamma m b α) - 1 / (α * m ^ 2)
          = -((b / m) ^ 2 + 1 / (α * m ^ 2)) - b / m * propelledGamma m b α := by ring
        _ = -propelledGamma m b α ^ 2 - b / m * propelledGamma m b α := by rw [div_pow, ← hγ_sq]
        _ = -(b / m + propelledGamma m b α) * propelledGamma m b α := by ring
    have hdiv : -propelledOptAdjoint m b a v_o v_t α T t / (α * m) / m =
        -(propelledCoeffC1 m b a v_o v_t α T * Real.exp (propelledGamma m b α * t) +
          propelledCoeffC2 m b a v_o v_t α T * Real.exp (-propelledGamma m b α * t) +
          propelledParticularAdjoint m b a v_t α) / (α * m ^ 2) := by
      rw [propelledOptAdjoint_def]
      field_simp
    rw [hdiv]
    linear_combination
      propelledCoeffC1 m b a v_o v_t α T * Real.exp (propelledGamma m b α * t) * hc1 +
      propelledCoeffC2 m b a v_o v_t α T * Real.exp (-propelledGamma m b α * t) * hc2 - hp

/-- For `0 < m` and `0 < α`, `Papers.arxiv_2302_02464.propelledOptAdjoint` has derivative
`(b / m) * λ(t) - (v(t) - v_t)` at every `t : ℝ`. -/
theorem hasDerivAt_propelledOptAdjoint {m b a v_o v_t α T : ℝ} (hm : 0 < m) (hα : 0 < α)
    (t : ℝ) :
    HasDerivAt (propelledOptAdjoint m b a v_o v_t α T)
      ((b / m) * propelledOptAdjoint m b a v_o v_t α T t -
        (propelledOptState m b a v_o v_t α T t - v_t)) t := by
  have h1 : HasDerivAt (fun s ↦ propelledGamma m b α * s) (propelledGamma m b α) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (propelledGamma m b α)
  have h2 : HasDerivAt (fun s ↦ -propelledGamma m b α * s) (-propelledGamma m b α) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (-propelledGamma m b α)
  have hterm1 := h1.exp.const_mul (propelledCoeffC1 m b a v_o v_t α T)
  have hterm2 := h2.exp.const_mul (propelledCoeffC2 m b a v_o v_t α T)
  have hraw := (hterm1.add hterm2).add_const (propelledParticularAdjoint m b a v_t α)
  convert hraw using 1
  · ext s; rw [propelledOptAdjoint_def]; rfl
  · rw [propelledOptAdjoint_def, propelledOptState_def]
    have hp : propelledParticularState m b a v_t α -
        (b / m) * propelledParticularAdjoint m b a v_t α = v_t :=
      propelledParticularState_sub_b_div_m_mul_particularAdjoint hm hα
    linear_combination -hp

/-- Pointwise control-algebraic optimality condition `u(t) + λ(t) / (α * m) = 0` satisfied by
`Papers.arxiv_2302_02464.propelledOptControl` and
`Papers.arxiv_2302_02464.propelledOptAdjoint`. -/
theorem propelledOptControl_optimality (m b a v_o v_t α T t : ℝ) :
    propelledOptControl m b a v_o v_t α T t +
      propelledOptAdjoint m b a v_o v_t α T t / (α * m) = 0 := by
  rw [propelledOptControl_def]
  ring

/-- For `0 < m` and `0 < α`, the closed-form pair `(propelledOptState, propelledOptControl)` solves
`Papers.arxiv_2302_02464.IsPropelledStateIVP` on `[0, T]`. -/
theorem isPropelledStateIVP_propelledOpt {m b a v_o v_t α T : ℝ} (hm : 0 < m) (hα : 0 < α) :
    IsPropelledStateIVP m b a v_o T
      (propelledOptState m b a v_o v_t α T) (propelledOptControl m b a v_o v_t α T) :=
  ⟨propelledOptState_zero hm hα, fun t _ ↦ hasDerivAt_propelledOptState hm hα t⟩

/-- Continuity of `Papers.arxiv_2302_02464.propelledOptState` in time `t`. -/
@[fun_prop]
theorem continuous_propelledOptState (m b a v_o v_t α T : ℝ) :
    Continuous (propelledOptState m b a v_o v_t α T) := by
  rw [funext (propelledOptState_def m b a v_o v_t α T)]
  fun_prop

/-- Continuity of `Papers.arxiv_2302_02464.propelledOptAdjoint` in time `t`. -/
@[fun_prop]
theorem continuous_propelledOptAdjoint (m b a v_o v_t α T : ℝ) :
    Continuous (propelledOptAdjoint m b a v_o v_t α T) := by
  rw [funext (propelledOptAdjoint_def m b a v_o v_t α T)]
  fun_prop

/-- Continuity of `Papers.arxiv_2302_02464.propelledOptControl` in time `t`. -/
@[fun_prop]
theorem continuous_propelledOptControl (m b a v_o v_t α T : ℝ) :
    Continuous (propelledOptControl m b a v_o v_t α T) := by
  rw [funext (propelledOptControl_def m b a v_o v_t α T)]
  fun_prop

/-- **Exact quadratic cost-difference identity**: for `0 < m`, `0 < α`, `0 ≤ T`, and any feasible
state-control pair `(v, u)` with `ContinuousOn u (Set.Icc 0 T)`, the cost excess over
`(propelledOptState, propelledOptControl)` equals the exact quadratic tracking-and-control error
integral on `[0, T]`. -/
theorem propelledCost_sub_propelledOpt {m b a v_o v_t α T : ℝ} {v u : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 < α) (hT : 0 ≤ T)
    (hv : IsPropelledStateIVP m b a v_o T v u) (hu : ContinuousOn u (Set.Icc 0 T)) :
    propelledCost v_t α T v u -
      propelledCost v_t α T (propelledOptState m b a v_o v_t α T)
        (propelledOptControl m b a v_o v_t α T) =
      ∫ t in (0 : ℝ)..T,
        ((1 / 2 : ℝ) * (v t - propelledOptState m b a v_o v_t α T t) ^ 2 +
          (α / 2) * (u t - propelledOptControl m b a v_o v_t α T t) ^ 2) := by
  set vOpt := propelledOptState m b a v_o v_t α T
  set lamOpt := propelledOptAdjoint m b a v_o v_t α T
  set uOpt := propelledOptControl m b a v_o v_t α T
  have hv_cont : ContinuousOn v (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact hv.continuousOn
  have hu_cont : ContinuousOn u (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact hu
  have hvOpt_cont : ContinuousOn vOpt (uIcc 0 T) :=
    (continuous_propelledOptState m b a v_o v_t α T).continuousOn
  have hlamOpt_cont : ContinuousOn lamOpt (uIcc 0 T) :=
    (continuous_propelledOptAdjoint m b a v_o v_t α T).continuousOn
  have huOpt_cont : ContinuousOn uOpt (uIcc 0 T) :=
    (continuous_propelledOptControl m b a v_o v_t α T).continuousOn
  have hint_vu : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * (v t - v_t) ^ 2 + (α / 2) * u t ^ 2) volume 0 T :=
    (((hv_cont.sub continuousOn_const).pow 2).const_mul (1 / 2 : ℝ) |>.add
      ((hu_cont.pow 2).const_mul (α / 2))).intervalIntegrable
  have hint_opt : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * (vOpt t - v_t) ^ 2 + (α / 2) * uOpt t ^ 2) volume 0 T :=
    (((hvOpt_cont.sub continuousOn_const).pow 2).const_mul (1 / 2 : ℝ) |>.add
      ((huOpt_cont.pow 2).const_mul (α / 2))).intervalIntegrable
  have hint_quad : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * (v t - vOpt t) ^ 2 + (α / 2) * (u t - uOpt t) ^ 2) volume 0 T :=
    (((hv_cont.sub hvOpt_cont).pow 2).const_mul (1 / 2 : ℝ) |>.add
      (((hu_cont.sub huOpt_cont).pow 2).const_mul (α / 2))).intervalIntegrable
  have hint_lin : IntervalIntegrable
      (fun t ↦ (vOpt t - v_t) * (v t - vOpt t) + α * uOpt t * (u t - uOpt t)) volume 0 T :=
    (((hvOpt_cont.sub continuousOn_const).mul (hv_cont.sub hvOpt_cont)).add
      ((huOpt_cont.const_mul α).mul (hu_cont.sub huOpt_cont))).intervalIntegrable
  have hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ -(lamOpt s * (v s - vOpt s)))
        ((vOpt t - v_t) * (v t - vOpt t) + α * uOpt t * (u t - uOpt t)) t := by
    intro t ht
    have hdv : HasDerivAt (fun s ↦ v s - vOpt s)
        (propelledDrift m b a (v t) (u t) - propelledDrift m b a (vOpt t) (uOpt t)) t :=
      (hv.hasDerivAt ht).sub (hasDerivAt_propelledOptState hm hα t)
    have hdlam : HasDerivAt lamOpt ((b / m) * lamOpt t - (vOpt t - v_t)) t :=
      hasDerivAt_propelledOptAdjoint hm hα t
    have hprod := (hdlam.mul hdv).neg
    convert hprod using 1
    have huOpt_eq : α * uOpt t = -lamOpt t / m := by
      dsimp only [uOpt, lamOpt]
      rw [propelledOptControl_def]
      have hα_ne : α ≠ 0 := hα.ne'
      field_simp
    rw [propelledDrift_apply, propelledDrift_apply]
    linear_combination (u t - uOpt t) * huOpt_eq
  have hftc : ∫ t in (0 : ℝ)..T,
      ((vOpt t - v_t) * (v t - vOpt t) + α * uOpt t * (u t - uOpt t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      ((hlamOpt_cont.mul (hv_cont.sub hvOpt_cont)).neg.mono (by rw [uIcc_of_le hT]))
      (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩) hint_lin]
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
    have hT_adj : lamOpt T = 0 := propelledOptAdjoint_terminal hm hα
    have h0_v : v 0 = v_o := hv.init
    have h0_vOpt : vOpt 0 = v_o := propelledOptState_zero hm hα
    rw [hT_adj, h0_v, h0_vOpt]
    ring
  rw [propelledCost_apply, propelledCost_apply, ← intervalIntegral.integral_sub hint_vu hint_opt]
  have hpt : (fun t ↦ ((1 / 2 : ℝ) * (v t - v_t) ^ 2 + (α / 2) * u t ^ 2) -
      ((1 / 2 : ℝ) * (vOpt t - v_t) ^ 2 + (α / 2) * uOpt t ^ 2)) =
      fun t ↦ ((vOpt t - v_t) * (v t - vOpt t) + α * uOpt t * (u t - uOpt t)) +
        ((1 / 2 : ℝ) * (v t - vOpt t) ^ 2 + (α / 2) * (u t - uOpt t) ^ 2) := by
    ext t; ring
  rw [hpt, intervalIntegral.integral_add hint_lin hint_quad, hftc, zero_add]

/-- **Global optimality**: for `0 < m`, `0 < α`, `0 ≤ T`, and any feasible state-control pair
`(v, u)` with `ContinuousOn u (Set.Icc 0 T)`, `(propelledOptState, propelledOptControl)` minimizes
`Papers.arxiv_2302_02464.propelledCost v_t α T`. -/
theorem propelledCost_propelledOpt_le {m b a v_o v_t α T : ℝ} {v u : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 < α) (hT : 0 ≤ T)
    (hv : IsPropelledStateIVP m b a v_o T v u) (hu : ContinuousOn u (Set.Icc 0 T)) :
    propelledCost v_t α T (propelledOptState m b a v_o v_t α T)
      (propelledOptControl m b a v_o v_t α T) ≤ propelledCost v_t α T v u := by
  have hdiff := propelledCost_sub_propelledOpt (v_t := v_t) hm hα hT hv hu
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T,
      ((1 / 2 : ℝ) * (v t - propelledOptState m b a v_o v_t α T t) ^ 2 +
        (α / 2) * (u t - propelledOptControl m b a v_o v_t α T t) ^ 2) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ by positivity
  linarith

/-- **Global uniqueness**: for `0 < m`, `0 < α`, `0 < T`, and any feasible state-control pair
`(v, u)` with `ContinuousOn u (Set.Icc 0 T)`, equality in
`Papers.arxiv_2302_02464.propelledCost` holds if and only if `v` and `u` agree pointwise with
`propelledOptState` and `propelledOptControl` on `Set.Icc 0 T`. -/
theorem propelledCost_eq_propelledOpt_iff {m b a v_o v_t α T : ℝ} {v u : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 < α) (hT : 0 < T)
    (hv : IsPropelledStateIVP m b a v_o T v u) (hu : ContinuousOn u (Set.Icc 0 T)) :
    propelledCost v_t α T v u =
      propelledCost v_t α T (propelledOptState m b a v_o v_t α T)
        (propelledOptControl m b a v_o v_t α T) ↔
      ∀ t ∈ Set.Icc 0 T,
        v t = propelledOptState m b a v_o v_t α T t ∧
        u t = propelledOptControl m b a v_o v_t α T t := by
  set vOpt := propelledOptState m b a v_o v_t α T
  set uOpt := propelledOptControl m b a v_o v_t α T
  set Q : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (v t - vOpt t) ^ 2 + (α / 2) * (u t - uOpt t) ^ 2
  have hdiff := propelledCost_sub_propelledOpt (v_t := v_t) hm hα hT.le hv hu
  constructor
  · intro heq t ht
    have hint_zero : ∫ s in (0 : ℝ)..T, Q s = 0 := by linarith
    have hQ_cont : ContinuousOn Q (Set.Icc 0 T) :=
      (((hv.continuousOn.sub (continuous_propelledOptState m b a v_o v_t α T).continuousOn).pow
        2).const_mul (1 / 2 : ℝ)).add
        (((hu.sub (continuous_propelledOptControl m b a v_o v_t α T).continuousOn).pow
          2).const_mul (α / 2))
    have hQ_nonneg : ∀ s, 0 ≤ Q s := fun s ↦ by dsimp only [Q]; positivity
    have hQt_zero : Q t = 0 := by
      by_contra hne
      have hpos : 0 < Q t := lt_of_le_of_ne (hQ_nonneg t) (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousWithinAt_iff.mp (hQ_cont t ht) (Q t / 2)
        (half_pos hpos)
      set a₀ := max (0 : ℝ) (t - δ / 2)
      set b₀ := min T (t + δ / 2)
      have ha₀_ge : 0 ≤ a₀ := le_max_left _ _
      have hb₀_le : b₀ ≤ T := min_le_left _ _
      have ha₀_lt_b₀ : a₀ < b₀ := by
        obtain ⟨ht0, htT⟩ := ht
        simp only [a₀, b₀, max_lt_iff, lt_min_iff]
        exact ⟨⟨hT, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hsub_Icc : Set.Icc a₀ b₀ ⊆ Set.Icc 0 T :=
        fun s hs ↦ ⟨ha₀_ge.trans hs.1, hs.2.trans hb₀_le⟩
      have hQ_lower : ∀ s ∈ Set.Icc a₀ b₀, Q t / 2 ≤ Q s := by
        intro s hs
        have hdist : dist s t < δ := by
          rw [Real.dist_eq, abs_lt]
          have hs1 : t - δ / 2 ≤ s := (le_max_right 0 (t - δ / 2)).trans hs.1
          have hs2 : s ≤ t + δ / 2 := hs.2.trans (min_le_right T (t + δ / 2))
          constructor <;> linarith
        have hlt := hball (hsub_Icc hs) hdist
        rw [Real.dist_eq, abs_lt] at hlt
        linarith
      have hint_full : IntervalIntegrable Q volume 0 T :=
        (hQ_cont.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
      have hint_0a : IntervalIntegrable Q volume 0 a₀ :=
        hint_full.mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le hT.le]; exact ⟨ha₀_ge, ha₀_lt_b₀.le.trans hb₀_le⟩))
      have hint_ab : IntervalIntegrable Q volume a₀ b₀ :=
        (hQ_cont.mono (by rw [uIcc_of_le ha₀_lt_b₀.le]; exact hsub_Icc)).intervalIntegrable
      have hint_bT : IntervalIntegrable Q volume b₀ T :=
        hint_full.mono_set (uIcc_subset_uIcc_right
          (by rw [uIcc_of_le hT.le]; exact ⟨ha₀_ge.trans ha₀_lt_b₀.le, hb₀_le⟩))
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_0a.trans hint_ab) hint_bT).symm
      have h0a_nn : 0 ≤ ∫ s in (0 : ℝ)..a₀, Q s :=
        intervalIntegral.integral_nonneg ha₀_ge fun s _ ↦ hQ_nonneg s
      have hbT_nn : 0 ≤ ∫ s in b₀..T, Q s :=
        intervalIntegral.integral_nonneg hb₀_le fun s _ ↦ hQ_nonneg s
      have hab_ge : (b₀ - a₀) * (Q t / 2) ≤ ∫ s in a₀..b₀, Q s := by
        calc (b₀ - a₀) * (Q t / 2)
            = ∫ _ in a₀..b₀, (Q t / 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ s in a₀..b₀, Q s :=
                intervalIntegral.integral_mono_on ha₀_lt_b₀.le intervalIntegrable_const hint_ab
                  hQ_lower
      have hab_pos : 0 < (b₀ - a₀) * (Q t / 2) :=
        mul_pos (sub_pos.mpr ha₀_lt_b₀) (half_pos hpos)
      linarith
    dsimp only [Q] at hQt_zero
    have hv_sq : (v t - vOpt t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v t - vOpt t), sq_nonneg (u t - uOpt t)]
    have hu_sq : (u t - uOpt t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v t - vOpt t), sq_nonneg (u t - uOpt t)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hv_sq), sub_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)⟩
  · intro hpt
    have hQ_eq : ∫ s in (0 : ℝ)..T, Q s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro s hs
        rw [uIcc_of_le hT.le] at hs
        obtain ⟨hvs, hus⟩ := hpt s hs
        dsimp only [Q]
        rw [hvs, hus]
        ring
    linarith

/-! ### 4. Continuous-Time Non-Oscillation Property -/

private lemma exp_comb_coeffs_eq_zero_of_deriv_eq_zero
    {A B C γ t₁ t₂ : ℝ} (hγ : 0 < γ) (hne : t₁ ≠ t₂)
    (hd₁ : deriv (fun t : ℝ ↦ A * Real.exp (γ * t) + B * Real.exp (-γ * t) + C) t₁ = 0)
    (hd₂ : deriv (fun t : ℝ ↦ A * Real.exp (γ * t) + B * Real.exp (-γ * t) + C) t₂ = 0) :
    A = 0 ∧ B = 0 := by
  have hrel : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ A * Real.exp (γ * s) + B * Real.exp (-γ * s) + C) t = 0 →
        A * Real.exp (2 * γ * t) = B := by
    intro t ht
    have h1 := (hasDerivAt_id t).const_mul γ
    have h2 := (hasDerivAt_id t).const_mul (-γ)
    have h0 := (((h1.exp.const_mul A).add (h2.exp.const_mul B)).add_const C).deriv.symm.trans ht
    dsimp only [id] at h0
    have hexp1 : Real.exp (2 * γ * t) = Real.exp (γ * t) * Real.exp (γ * t) := by
      rw [show (2 * γ * t : ℝ) = γ * t + γ * t by ring, Real.exp_add]
    have hexp2 : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
      rw [← Real.exp_add, show (-γ * t + γ * t : ℝ) = 0 by ring, Real.exp_zero]
    have hmul : γ * (A * Real.exp (2 * γ * t) - B) = 0 := by
      rw [hexp1, show γ * (A * (Real.exp (γ * t) * Real.exp (γ * t)) - B) =
        (A * (Real.exp (γ * t) * (γ * 1)) + B * (Real.exp (-γ * t) * (-γ * 1))) *
        Real.exp (γ * t) + B * γ * (Real.exp (-γ * t) * Real.exp (γ * t) - 1) by ring, hexp2, h0]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hγ.ne')
  have heq₁ := hrel t₁ hd₁
  have heq₂ := hrel t₂ hd₂
  have hexp_ne : Real.exp (2 * γ * t₁) - Real.exp (2 * γ * t₂) ≠ 0 := sub_ne_zero.mpr fun h ↦
    hne (mul_left_cancel₀ (by positivity : (2 * γ : ℝ) ≠ 0) (Real.exp_injective h))
  have hA : A = 0 := (mul_eq_zero.mp (by linear_combination heq₁ - heq₂)).resolve_right hexp_ne
  exact ⟨hA, by rw [hA, zero_mul] at heq₁; exact heq₁.symm⟩

private lemma eq_const_of_eq_exp_comb_of_deriv_eq_zero
    {f : ℝ → ℝ} {A B C γ t₁ t₂ : ℝ} (hγ : 0 < γ)
    (hf : ∀ t : ℝ, f t = A * Real.exp (γ * t) + B * Real.exp (-γ * t) + C)
    (hne : t₁ ≠ t₂) (hd₁ : deriv f t₁ = 0) (hd₂ : deriv f t₂ = 0) :
    ∀ s t : ℝ, f s = f t := by
  rw [show f = fun t : ℝ ↦ A * Real.exp (γ * t) + B * Real.exp (-γ * t) + C from funext hf]
    at hd₁ hd₂
  obtain ⟨hA, hB⟩ := exp_comb_coeffs_eq_zero_of_deriv_eq_zero hγ hne hd₁ hd₂
  intro s t; rw [hf s, hf t, hA, hB]; ring

/-- **Continuous-time state non-oscillation**: for `0 < m` and `0 < α`, if `deriv` of
`Papers.arxiv_2302_02464.propelledOptState` vanishes at `t₁ ≠ t₂`, then the optimal state
trajectory is constant on `ℝ`. -/
theorem propelledOptState_eq_const_of_deriv_eq_zero
    {m b a v_o v_t α T t₁ t₂ : ℝ} (hm : 0 < m) (hα : 0 < α) (hne : t₁ ≠ t₂)
    (hd₁ : deriv (propelledOptState m b a v_o v_t α T) t₁ = 0)
    (hd₂ : deriv (propelledOptState m b a v_o v_t α T) t₂ = 0) :
    ∀ s t : ℝ,
      propelledOptState m b a v_o v_t α T s = propelledOptState m b a v_o v_t α T t :=
  eq_const_of_eq_exp_comb_of_deriv_eq_zero (propelledGamma_pos hm hα)
    (propelledOptState_def m b a v_o v_t α T) hne hd₁ hd₂

/-- **Continuous-time adjoint non-oscillation**: for `0 < m` and `0 < α`, if `deriv` of
`Papers.arxiv_2302_02464.propelledOptAdjoint` vanishes at `t₁ ≠ t₂`, then the optimal adjoint
trajectory is constant on `ℝ`. -/
theorem propelledOptAdjoint_eq_const_of_deriv_eq_zero
    {m b a v_o v_t α T t₁ t₂ : ℝ} (hm : 0 < m) (hα : 0 < α) (hne : t₁ ≠ t₂)
    (hd₁ : deriv (propelledOptAdjoint m b a v_o v_t α T) t₁ = 0)
    (hd₂ : deriv (propelledOptAdjoint m b a v_o v_t α T) t₂ = 0) :
    ∀ s t : ℝ,
      propelledOptAdjoint m b a v_o v_t α T s = propelledOptAdjoint m b a v_o v_t α T t :=
  eq_const_of_eq_exp_comb_of_deriv_eq_zero (propelledGamma_pos hm hα)
    (propelledOptAdjoint_def m b a v_o v_t α T) hne hd₁ hd₂

/-- **Continuous-time control non-oscillation**: for `0 < m` and `0 < α`, if `deriv` of
`Papers.arxiv_2302_02464.propelledOptControl` vanishes at `t₁ ≠ t₂`, then the optimal thrust
control trajectory is constant on `ℝ`. -/
theorem propelledOptControl_eq_const_of_deriv_eq_zero
    {m b a v_o v_t α T t₁ t₂ : ℝ} (hm : 0 < m) (hα : 0 < α) (hne : t₁ ≠ t₂)
    (hd₁ : deriv (propelledOptControl m b a v_o v_t α T) t₁ = 0)
    (hd₂ : deriv (propelledOptControl m b a v_o v_t α T) t₂ = 0) :
    ∀ s t : ℝ,
      propelledOptControl m b a v_o v_t α T s = propelledOptControl m b a v_o v_t α T t := by
  refine eq_const_of_eq_exp_comb_of_deriv_eq_zero (propelledGamma_pos (b := b) hm hα)
    (A := -propelledCoeffC1 m b a v_o v_t α T / (α * m))
    (B := -propelledCoeffC2 m b a v_o v_t α T / (α * m))
    (C := -propelledParticularAdjoint m b a v_t α / (α * m))
    (fun t ↦ by rw [propelledOptControl_def, propelledOptAdjoint_def]; ring) hne hd₁ hd₂

/-! ### 5. Benchmark Counterexample for the Printed Control Sign -/

private lemma denom_mul_propelledOptAdjoint_zero
    {m b a v_o v_t α T : ℝ} (hm : 0 < m) (hα : 0 < α) :
    propelledDenomC1 m b α T * propelledOptAdjoint m b a v_o v_t α T 0 =
      m * (v_o - propelledParticularState m b a v_t α) *
        (Real.exp (-propelledGamma m b α * T) - Real.exp (propelledGamma m b α * T)) +
      propelledParticularAdjoint m b a v_t α *
        (2 * m * propelledGamma m b α + propelledDenomC1 m b α T) := by
  have hadd_ne : b + m * propelledGamma m b α ≠ 0 := (b_add_m_mul_propelledGamma_pos hm hα).ne'
  have hden_ne : propelledDenomC1 m b α T ≠ 0 := propelledDenomC1_ne_zero hm hα T
  rw [propelledOptAdjoint_def, propelledCoeffC2_def, propelledCoeffC1_def,
    mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
  field_simp [hadd_ne, hden_ne]
  rw [propelledDenomC1_def]
  simp only [neg_mul]
  ring

/-- For `(m, b, a, v_o, v_t, α, T) = (1, 1, 1, 0, 20, 1, 10)`, the initial optimal adjoint covector
`Papers.arxiv_2302_02464.propelledOptAdjoint 1 1 1 0 20 1 10 0` is strictly negative. -/
theorem propelledOptAdjoint_benchmark_zero_neg :
    propelledOptAdjoint 1 1 1 0 20 1 10 0 < 0 := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hden_neg : propelledDenomC1 1 1 1 10 < 0 := propelledDenomC1_neg hm hm 10
  have hg_def : propelledGamma 1 1 1 = √2 := by rw [propelledGamma_def]; norm_num
  have hg_gt_one : 1 < propelledGamma 1 1 1 := by
    rw [hg_def]
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √2 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hg_lt : propelledGamma 1 1 1 < 3 / 2 := by
    rw [hg_def, Real.sqrt_lt' (by norm_num)]; norm_num
  have hvp : propelledParticularState 1 1 1 20 1 = 19 / 2 := by
    rw [propelledParticularState_def, propelledGamma_sq hm hm]; norm_num
  have hlp : propelledParticularAdjoint 1 1 1 20 1 = -(21 / 2) := by
    rw [propelledParticularAdjoint_def, propelledGamma_sq hm hm]; norm_num
  have hEpos_ge : 1 + 10 * propelledGamma 1 1 1 ≤ Real.exp (propelledGamma 1 1 1 * 10) := by
    linarith [Real.add_one_le_exp (propelledGamma 1 1 1 * 10)]
  have hEneg_le : Real.exp (-propelledGamma 1 1 1 * 10) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hprod := denom_mul_propelledOptAdjoint_zero (b := 1) (a := 1) (v_o := 0) (v_t := 20)
    (T := 10) hm hm
  rw [hvp, hlp] at hprod
  nth_rw 2 [propelledDenomC1_def] at hprod
  have hprod_pos : 0 < propelledDenomC1 1 1 1 10 * propelledOptAdjoint 1 1 1 0 20 1 10 0 := by
    rw [hprod]; nlinarith
  nlinarith

/-- For `(m, b, a, v_o, v_t, α, T) = (1, 1, 1, 0, 20, 1, 10)`,
`Papers.arxiv_2302_02464.propelledOptState` does **not** have state-drift derivative driven by
`Papers.arxiv_2302_02464.propelledPrintedControl` at `t = 0`. -/
theorem not_hasDerivAt_propelledPrintedControl_benchmark :
    ¬ HasDerivAt (propelledOptState 1 1 1 0 20 1 10)
      (propelledDrift 1 1 1 (propelledOptState 1 1 1 0 20 1 10 0)
        (propelledPrintedControl 1 1 1 0 20 1 10 0)) 0 := by
  intro hprint
  have htrue := hasDerivAt_propelledOptState (b := 1) (a := 1) (v_o := 0) (v_t := 20) (T := 10)
    zero_lt_one zero_lt_one 0
  have heq := hprint.unique htrue
  rw [propelledDrift_apply, propelledDrift_apply, propelledPrintedControl_def,
    propelledOptControl_def] at heq
  have hneg := propelledOptAdjoint_benchmark_zero_neg
  linarith

/-- For `(m, b, a, v_o, v_t, α, T) = (1, 1, 1, 0, 20, 1, 10)`, the pair
`(propelledOptState, propelledPrintedControl)` does **not** solve
`Papers.arxiv_2302_02464.IsPropelledStateIVP`. -/
theorem not_isPropelledStateIVP_propelledPrintedControl_benchmark :
    ¬ IsPropelledStateIVP 1 1 1 0 10
      (propelledOptState 1 1 1 0 20 1 10) (propelledPrintedControl 1 1 1 0 20 1 10) := by
  intro hivp
  exact not_hasDerivAt_propelledPrintedControl_benchmark
    (hivp.hasDerivAt ⟨le_rfl, by norm_num⟩)

end Papers.arxiv_2302_02464
end
