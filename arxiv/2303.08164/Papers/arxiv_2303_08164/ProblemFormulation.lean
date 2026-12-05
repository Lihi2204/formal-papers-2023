module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Papers.arxiv_2303_08164.BoxConstraints
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Problem Formulation and Model-Based Feedback Optimization

Formalization of Sections II and III of Domínguez-García, Zholbaryssov, Amuda, and Ajala,
*An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
Distribution Networks* (`arXiv:2303.08164v1`, compiled TeX lines 156–264), together with the
affine-model, gradient, and convexity infrastructure used downstream:

1. **Power network model and stochastic optimization objective**:
   `Papers.arxiv_2303_08164.exogenousModel`, `Papers.arxiv_2303_08164.voltageRegObj`,
   `Papers.arxiv_2303_08164.optimalSetpointSet` (with Weierstrass existence and compactness),
   `Papers.arxiv_2303_08164.linearVoltageMap`,
   `Papers.arxiv_2303_08164.voltageRegMeanObj`, exact variance-splitting equivalence
   `Papers.arxiv_2303_08164.voltageRegObj_linearVoltageMap`,
   `Papers.arxiv_2303_08164.optimalSetpointSet_voltageRegObj_linear`, local-to-global
   constrained optimality equivalences
   `Papers.arxiv_2303_08164.isLocalMinOn_voltageRegMeanObj_iff_mem_optimalSetpointSet` and
   `Papers.arxiv_2303_08164.isLocalMinOn_voltageRegObj_linear_iff_mem_optimalSetpointSet`,
   gradient `Papers.arxiv_2303_08164.voltageRegGrad` with Fréchet gradient, convexity,
   subgradient inequality, and gradient Lipschitz bound.
2. **Projected stochastic gradient descent (PSGD) and model-based controller**:
   - Inner PSGD iteration (`\label{PSGD_alg}`, eq (8)): `Papers.arxiv_2303_08164.psgdInnerStep`
     and `Papers.arxiv_2303_08164.psgdIterate`.
   - One-step PSGD controller (`\label{one_step_PSGD_alg}`, eq (10)):
     `Papers.arxiv_2303_08164.oneStepPsgd` and
     `Papers.arxiv_2303_08164.psgdIterate_one_eq_oneStepPsgd`.
   - Model-based PSGD step (`\label{model_based_controller}`, eqs (11)–(14)):
     `Papers.arxiv_2303_08164.modelBasedPsgdStep`,
     `Papers.arxiv_2303_08164.modelBasedPsgdStep_mem_box`, and the exact specialization bridges
     `Papers.arxiv_2303_08164.modelBasedPsgdStep_eq_oneStepPsgd` and
     `Papers.arxiv_2303_08164.modelBasedPsgdStep_eq_oneStepPsgd_of_hasFDerivAt`.
3. **Multi-bus non-vacuity witness**: concrete two-bus, two-DER (`n = 2, m = 2, d = 2`)
   non-diagonal witness `Papers.arxiv_2303_08164.exists_problemFormulation_nontrivial_witness`.

## Main declarations

- `Papers.arxiv_2303_08164.exogenousModel`, `Papers.arxiv_2303_08164.voltageRegObj`,
  `Papers.arxiv_2303_08164.voltageRegObj_nonneg`,
  `Papers.arxiv_2303_08164.optimalSetpointSet`,
  `Papers.arxiv_2303_08164.nonempty_isCompact_optimalSetpointSet`.
- `Papers.arxiv_2303_08164.linearVoltageMap`,
  `Papers.arxiv_2303_08164.voltageRegMeanObj`,
  `Papers.arxiv_2303_08164.voltageRegObj_linearVoltageMap`,
  `Papers.arxiv_2303_08164.optimalSetpointSet_voltageRegObj_linear`,
  `Papers.arxiv_2303_08164.isLocalMinOn_voltageRegMeanObj_iff_mem_optimalSetpointSet`,
  `Papers.arxiv_2303_08164.isLocalMinOn_voltageRegObj_linear_iff_mem_optimalSetpointSet`,
  `Papers.arxiv_2303_08164.voltageRegGrad`,
  `Papers.arxiv_2303_08164.hasGradientAt_voltageRegMeanObj`,
  `Papers.arxiv_2303_08164.hasGradientAt_voltageRegObj_linear`,
  `Papers.arxiv_2303_08164.convexOn_voltageRegMeanObj`,
  `Papers.arxiv_2303_08164.inner_voltageRegGrad_sub_le`,
  `Papers.arxiv_2303_08164.norm_voltageRegGrad_sub_le`,
  `Papers.arxiv_2303_08164.hasLipschitzGrad_voltageRegMeanObj`.
- `Papers.arxiv_2303_08164.psgdInnerStep`, `Papers.arxiv_2303_08164.psgdIterate`,
  `Papers.arxiv_2303_08164.psgdIterate_one_eq_oneStepPsgd`,
  `Papers.arxiv_2303_08164.oneStepPsgd`, `Papers.arxiv_2303_08164.oneStepPsgd_mem_box`,
  `Papers.arxiv_2303_08164.modelBasedPsgdStep`,
  `Papers.arxiv_2303_08164.modelBasedPsgdStep_mem_box`,
  `Papers.arxiv_2303_08164.modelBasedPsgdStep_eq_oneStepPsgd`,
  `Papers.arxiv_2303_08164.modelBasedPsgdStep_eq_oneStepPsgd_of_hasFDerivAt`.
- `Papers.arxiv_2303_08164.exists_problemFormulation_nontrivial_witness`.

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):

- Section II (`\label{sec:problemFormulation}`, lines 156–200):
  - `\label{input_output_model_2}` (eq (5)): `exogenousModel`, `exogenousModel_def`,
    `exogenousModel_apply`.
- Section III (`\label{MBFO}`, lines 211–264):
  - `\label{model_based_opt}` (eq (7a)–(7b)): `voltageRegObj`, `optimalSetpointSet`,
    `nonempty_isCompact_optimalSetpointSet`,
    `isLocalMinOn_voltageRegMeanObj_iff_mem_optimalSetpointSet`,
    `isLocalMinOn_voltageRegObj_linear_iff_mem_optimalSetpointSet`.
  - `\label{PSGD_alg}` (eq (8)): `psgdInnerStep`, `psgdInnerStep_def`, `psgdInnerStep_apply`,
    `psgdIterate`, `psgdIterate_zero`, `psgdIterate_succ`.
  - `\label{one_step_PSGD_alg}` (eq (10)): `oneStepPsgd`, `oneStepPsgd_def`, `oneStepPsgd_apply`,
    `psgdIterate_one_eq_oneStepPsgd`, `oneStepPsgd_mem_box`.
  - `\label{approx_1}`–`\label{sensitivity_matrix_k_1}` (eqs (11)–(14)): `modelBasedPsgdStep`,
    `modelBasedPsgdStep_def`, `modelBasedPsgdStep_apply`, `modelBasedPsgdStep_mem_box`,
    `modelBasedPsgdStep_eq_oneStepPsgd`,
    `modelBasedPsgdStep_eq_oneStepPsgd_of_hasFDerivAt`.
- Supporting identities from Sections V–VI used downstream:
  - `\label{power_system}` (eq (35) with $\eta_k = 0$): `linearVoltageMap`, `voltageRegMeanObj`,
    `voltageRegObj_linearVoltageMap`, `optimalSetpointSet_voltageRegObj_linear`.
  - Line 484, `\label{grad_ineq}` (eq (40)), and `\label{Lipschitz}` (eq (42)): `voltageRegGrad`,
    `hasGradientAt_voltageRegMeanObj`, `hasGradientAt_voltageRegObj_linear`,
    `convexOn_voltageRegMeanObj`, `inner_voltageRegGrad_sub_le`, `norm_voltageRegGrad_sub_le`,
    `hasLipschitzGrad_voltageRegMeanObj`.

## Formalization notes

- **Optimization variable subscript in problem (7b)**: The source writes $\varphi_k$ in the
  objective (7a) and unsubscripted $\varphi$ in the box constraint $\underline{q}_k \le \varphi \le
  \overline{q}_k$ (7b); we use a uniform decision variable `φ : EuclideanSpace ℝ (Fin m)`.
- **Local vs. global minimizers**: Section III refers to a local minimum $\varphi_k^*$ of (7a);
  `optimalSetpointSet` formalizes the global constrained minimizer set over `reactivePowerBox l u`,
  which coincides with constrained local minima on `reactivePowerBox l u` for both the mean
  quadratic objective `voltageRegMeanObj`
  (`isLocalMinOn_voltageRegMeanObj_iff_mem_optimalSetpointSet`) and the linearized stochastic
  objective `voltageRegObj` (`isLocalMinOn_voltageRegObj_linear_iff_mem_optimalSetpointSet`).
-/

public section

namespace Papers.arxiv_2303_08164

open MeasureTheory
open scoped InnerProductSpace ENNReal Matrix

/-! ### Power Network Model and Stochastic Optimization Objective -/

section PowerNetworkModel

variable {n m d : ℕ}

/-- Shifted exogenous input-output network map `h_k(q, ξ) = h(q, w₀ + ξ)`. -/
@[expose] def exogenousModel
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (w₀ : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  h q (w₀ + ξ)

/-- Definitional unfolding of `exogenousModel`. -/
theorem exogenousModel_def
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    exogenousModel h w₀ = fun q ξ ↦ h q (w₀ + ξ) := by
  rfl

/-- Pointwise evaluation of `exogenousModel`. -/
@[simp, grind =]
theorem exogenousModel_apply
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (w₀ : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    exogenousModel h w₀ q ξ = h q (w₀ + ξ) := by
  rfl

/-- Stochastic voltage-regulation objective `(1 / 2) * E[‖vStar - hk φ Ξ‖²]` with respect to
probability measure `μ`. -/
@[expose] noncomputable def voltageRegObj {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (vStar : EuclideanSpace ℝ (Fin n))
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (Ξ : Ω → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, ‖vStar - hk φ (Ξ ω)‖ ^ 2 ∂μ

/-- Definitional unfolding of `voltageRegObj`. -/
theorem voltageRegObj_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (vStar : EuclideanSpace ℝ (Fin n))
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (Ξ : Ω → EuclideanSpace ℝ (Fin d)) :
    voltageRegObj μ vStar hk Ξ = fun φ ↦ (1 / 2 : ℝ) * ∫ ω, ‖vStar - hk φ (Ξ ω)‖ ^ 2 ∂μ := by
  rfl

/-- Pointwise evaluation of `voltageRegObj`. -/
@[simp, grind =]
theorem voltageRegObj_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (vStar : EuclideanSpace ℝ (Fin n))
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (Ξ : Ω → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin m)) :
    voltageRegObj μ vStar hk Ξ φ = (1 / 2 : ℝ) * ∫ ω, ‖vStar - hk φ (Ξ ω)‖ ^ 2 ∂μ := by
  rfl

/-- Nonnegativity of `voltageRegObj`. -/
theorem voltageRegObj_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (vStar : EuclideanSpace ℝ (Fin n))
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (Ξ : Ω → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ voltageRegObj μ vStar hk Ξ φ := by
  rw [voltageRegObj_apply]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Optimal setpoint set `{q ∈ reactivePowerBox l u | ∀ φ ∈ reactivePowerBox l u, f q ≤ f φ}`
of box-constrained global minimizers of `f`. -/
@[expose] def optimalSetpointSet (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (l u : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {q ∈ reactivePowerBox l u | ∀ φ ∈ reactivePowerBox l u, f q ≤ f φ}

/-- Definitional unfolding of `optimalSetpointSet`. -/
theorem optimalSetpointSet_def (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (l u : EuclideanSpace ℝ (Fin m)) :
    optimalSetpointSet f l u =
      {q ∈ reactivePowerBox l u | ∀ φ ∈ reactivePowerBox l u, f q ≤ f φ} := by
  rfl

/-- Membership characterization for `optimalSetpointSet f l u`. -/
@[simp, grind =]
theorem mem_optimalSetpointSet_iff {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {l u q : EuclideanSpace ℝ (Fin m)} :
    q ∈ optimalSetpointSet f l u ↔
      q ∈ reactivePowerBox l u ∧ ∀ φ ∈ reactivePowerBox l u, f q ≤ f φ := by
  exact Iff.rfl

/-- Under box feasibility `∀ i, l i ≤ u i` and continuity of `f`, `optimalSetpointSet f l u` is
nonempty and compact. -/
theorem nonempty_isCompact_optimalSetpointSet {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {l u : EuclideanSpace ℝ (Fin m)} (hlu : ∀ i, l i ≤ u i) (hf : Continuous f) :
    (optimalSetpointSet f l u).Nonempty ∧ IsCompact (optimalSetpointSet f l u) := by
  have hne : (reactivePowerBox l u).Nonempty := nonempty_reactivePowerBox_iff.mpr hlu
  have hcomp : IsCompact (reactivePowerBox l u) := isCompact_reactivePowerBox l u
  obtain ⟨q, hq, hmin⟩ := hcomp.exists_isMinOn hne hf.continuousOn
  refine ⟨⟨q, hq, fun φ hφ ↦ hmin hφ⟩, ?_⟩
  have hclosed : IsClosed (optimalSetpointSet f l u) := by
    have heq : optimalSetpointSet f l u =
        reactivePowerBox l u ∩ ⋂ φ ∈ reactivePowerBox l u, {x | f x ≤ f φ} := by
      ext x
      simp [mem_optimalSetpointSet_iff]
    rw [heq]
    exact (isClosed_reactivePowerBox l u).inter
      (isClosed_biInter fun φ _ ↦ isClosed_le hf continuous_const)
  exact hcomp.of_isClosed_subset hclosed fun _ hx ↦ hx.1

/-- Linearized voltage-response map `Sφ q + Sw ξ + μk`. -/
@[expose] noncomputable def linearVoltageMap (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (μk : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  Sφ.toEuclideanLin q + Sw.toEuclideanLin ξ + μk

/-- Definitional unfolding of `linearVoltageMap`. -/
theorem linearVoltageMap_def (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (μk : EuclideanSpace ℝ (Fin n)) :
    linearVoltageMap Sφ Sw μk = fun q ξ ↦ Sφ.toEuclideanLin q + Sw.toEuclideanLin ξ + μk := by
  rfl

/-- Pointwise evaluation of `linearVoltageMap`. -/
@[simp, grind =]
theorem linearVoltageMap_apply (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (μk : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin d)) :
    linearVoltageMap Sφ Sw μk q ξ = Sφ.toEuclideanLin q + Sw.toEuclideanLin ξ + μk := by
  rfl

/-- Mean quadratic voltage-deviation objective `(1 / 2) * ‖vStar - (Sφ φ + μk)‖²`. -/
@[expose] noncomputable def voltageRegMeanObj (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖vStar - (Sφ.toEuclideanLin φ + μk)‖ ^ 2

/-- Definitional unfolding of `voltageRegMeanObj`. -/
theorem voltageRegMeanObj_def (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) :
    voltageRegMeanObj Sφ μk vStar =
      fun φ ↦ (1 / 2 : ℝ) * ‖vStar - (Sφ.toEuclideanLin φ + μk)‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `voltageRegMeanObj`. -/
@[simp, grind =]
theorem voltageRegMeanObj_apply (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin m)) :
    voltageRegMeanObj Sφ μk vStar φ =
      (1 / 2 : ℝ) * ‖vStar - (Sφ.toEuclideanLin φ + μk)‖ ^ 2 := by
  rfl

/-- Exact variance-splitting identity for `voltageRegObj` under the affine model
`linearVoltageMap`: for any zero-mean square-integrable disturbance `Ξ` under a probability
measure `μ`, the stochastic objective equals `voltageRegMeanObj` plus a `φ`-independent disturbance
variance term. -/
theorem voltageRegObj_linearVoltageMap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Sφ : Matrix (Fin n) (Fin m) ℝ} {Sw : Matrix (Fin n) (Fin d) ℝ}
    {μk vStar : EuclideanSpace ℝ (Fin n)} {Ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ_mem : MemLp Ξ 2 μ) (hΞ_mean : ∫ ω, Ξ ω ∂μ = 0) (φ : EuclideanSpace ℝ (Fin m)) :
    voltageRegObj μ vStar (linearVoltageMap Sφ Sw μk) Ξ φ =
      voltageRegMeanObj Sφ μk vStar φ +
        (1 / 2 : ℝ) * ∫ ω, ‖Sw.toEuclideanLin (Ξ ω)‖ ^ 2 ∂μ := by
  let r : EuclideanSpace ℝ (Fin n) := vStar - (Sφ.toEuclideanLin φ + μk)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Sw.toEuclideanLin.toContinuousLinearMap
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ L (Ξ ω)
  have hΞ_int : Integrable Ξ μ := hΞ_mem.integrable (by norm_num)
  have hY_mem : MemLp Y 2 μ := L.comp_memLp' hΞ_mem
  have hY_int : Integrable Y μ := hY_mem.integrable (by norm_num)
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ :=
    hY_mem.integrable_norm_pow (by norm_num)
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪r, Y ω⟫_ℝ) μ :=
    ((innerSL ℝ r).integrable_comp hY_int).const_mul 2
  have hconst_int : Integrable (fun _ : Ω ↦ ‖r‖ ^ 2) μ := integrable_const _
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
    rw [L.integral_comp_comm hΞ_int, hΞ_mean, map_zero]
  have hinner_mean : ∫ ω, 2 * ⟪r, Y ω⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul]
    have h0 : ∫ ω, ⟪r, Y ω⟫_ℝ ∂μ = 0 := by
      change ∫ ω, (innerSL ℝ r) (Y ω) ∂μ = 0
      rw [(innerSL ℝ r).integral_comp_comm hY_int, hY_mean, map_zero]
    rw [h0, mul_zero]
  have hsub_int : Integrable (fun ω ↦ ‖r‖ ^ 2 - 2 * ⟪r, Y ω⟫_ℝ) μ :=
    hconst_int.sub hinner_int
  have hpt : (fun ω ↦ ‖vStar - linearVoltageMap Sφ Sw μk φ (Ξ ω)‖ ^ 2) =
      fun ω ↦ (‖r‖ ^ 2 - 2 * ⟪r, Y ω⟫_ℝ) + ‖Y ω‖ ^ 2 := by
    ext ω
    have hvec : vStar - linearVoltageMap Sφ Sw μk φ (Ξ ω) = r - Y ω := by
      simp only [linearVoltageMap_apply, r, Y, L, LinearMap.coe_toContinuousLinearMap']
      abel
    rw [hvec, norm_sub_sq_real]
  rw [voltageRegObj_apply, hpt, integral_add hsub_int hY_sq_int,
    integral_sub hconst_int hinner_int, hinner_mean, integral_const, probReal_univ, one_smul,
    sub_zero, mul_add]
  rfl

/-- Under zero-mean square-integrable disturbances, the stochastic optimal setpoint set for
`linearVoltageMap` coincides with the deterministic optimal setpoint set for
`voltageRegMeanObj`. -/
theorem optimalSetpointSet_voltageRegObj_linear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Sφ : Matrix (Fin n) (Fin m) ℝ} (Sw : Matrix (Fin n) (Fin d) ℝ)
    {μk vStar : EuclideanSpace ℝ (Fin n)} {Ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ_mem : MemLp Ξ 2 μ) (hΞ_mean : ∫ ω, Ξ ω ∂μ = 0)
    (l u : EuclideanSpace ℝ (Fin m)) :
    optimalSetpointSet (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μk) Ξ) l u =
      optimalSetpointSet (voltageRegMeanObj Sφ μk vStar) l u := by
  ext q
  simp only [mem_optimalSetpointSet_iff,
    voltageRegObj_linearVoltageMap hΞ_mem hΞ_mean, add_le_add_iff_right]

/-- Global convexity of `voltageRegMeanObj Sφ μk vStar` on `Set.univ`. -/
theorem convexOn_voltageRegMeanObj (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (voltageRegMeanObj Sφ μk vStar) := by
  refine ⟨convex_univ, fun φ₁ _ φ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [voltageRegMeanObj_apply, smul_eq_mul]
  let r₁ : EuclideanSpace ℝ (Fin n) := vStar - (Sφ.toEuclideanLin φ₁ + μk)
  let r₂ : EuclideanSpace ℝ (Fin n) := vStar - (Sφ.toEuclideanLin φ₂ + μk)
  have hcomb : vStar - (Sφ.toEuclideanLin (a • φ₁ + b • φ₂) + μk) = a • r₁ + b • r₂ := by
    have hsplit : vStar - μk = a • (vStar - μk) + b • (vStar - μk) := by
      rw [← add_smul, hab, one_smul]
    calc vStar - (Sφ.toEuclideanLin (a • φ₁ + b • φ₂) + μk)
        = (vStar - μk) - (a • Sφ.toEuclideanLin φ₁ + b • Sφ.toEuclideanLin φ₂) := by
          rw [map_add, map_smul, map_smul]; abel
      _ = (a • (vStar - μk) + b • (vStar - μk)) -
            (a • Sφ.toEuclideanLin φ₁ + b • Sφ.toEuclideanLin φ₂) := by
          conv_lhs => rw [hsplit]
      _ = a • r₁ + b • r₂ := by
          simp only [r₁, r₂, smul_sub, smul_add]; abel
  rw [hcomb]
  have hid : a * ‖r₁‖ ^ 2 + b * ‖r₂‖ ^ 2 - ‖a • r₁ + b • r₂‖ ^ 2 =
      a * b * ‖r₁ - r₂‖ ^ 2 := by
    rw [norm_add_sq_real (a • r₁) (b • r₂), norm_sub_sq_real r₁ r₂, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left,
      real_inner_smul_right]
    have ha' : a * (1 - a) = a * b := by rw [← hab]; ring
    have hb' : b * (1 - b) = a * b := by rw [← hab]; ring
    nlinarith [ha', hb']
  have hnn : 0 ≤ a * b * ‖r₁ - r₂‖ ^ 2 := by positivity
  have hconv : ‖a • r₁ + b • r₂‖ ^ 2 ≤ a * ‖r₁‖ ^ 2 + b * ‖r₂‖ ^ 2 := by linarith
  change (1 / 2 : ℝ) * ‖a • r₁ + b • r₂‖ ^ 2 ≤
    a * ((1 / 2 : ℝ) * ‖r₁‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖r₂‖ ^ 2)
  linarith

/-- For any box-feasible setpoint `q ∈ reactivePowerBox l u`, `q` is a constrained local
minimizer of the convex quadratic objective `voltageRegMeanObj Sφ μk vStar` on
`reactivePowerBox l u` if and only if `q ∈ optimalSetpointSet (voltageRegMeanObj Sφ μk vStar) l u`.
-/
theorem isLocalMinOn_voltageRegMeanObj_iff_mem_optimalSetpointSet
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (μk vStar : EuclideanSpace ℝ (Fin n))
    {l u q : EuclideanSpace ℝ (Fin m)} (hq : q ∈ reactivePowerBox l u) :
    IsLocalMinOn (voltageRegMeanObj Sφ μk vStar) (reactivePowerBox l u) q ↔
      q ∈ optimalSetpointSet (voltageRegMeanObj Sφ μk vStar) l u := by
  constructor
  · intro hloc
    have hmin : IsMinOn (voltageRegMeanObj Sφ μk vStar) (reactivePowerBox l u) q :=
      IsMinOn.of_isLocalMinOn_of_convexOn hq hloc
        ((convexOn_voltageRegMeanObj Sφ μk vStar).subset (Set.subset_univ _)
          (convex_reactivePowerBox l u))
    exact ⟨hq, fun φ hφ ↦ hmin hφ⟩
  · intro hopt
    exact IsMinOn.isLocalMinOn fun φ hφ ↦ hopt.2 φ hφ

/-- For any box-feasible setpoint `q ∈ reactivePowerBox l u` and zero-mean square-integrable
disturbance `Ξ`, `q` is a constrained local minimizer of the linearized stochastic objective
`voltageRegObj μ vStar (linearVoltageMap Sφ Sw μk) Ξ` on `reactivePowerBox l u` if and only if
`q ∈ optimalSetpointSet (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μk) Ξ) l u`. -/
theorem isLocalMinOn_voltageRegObj_linear_iff_mem_optimalSetpointSet
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) {Ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ_mem : MemLp Ξ 2 μ) (hΞ_mean : ∫ ω, Ξ ω ∂μ = 0)
    {l u q : EuclideanSpace ℝ (Fin m)} (hq : q ∈ reactivePowerBox l u) :
    IsLocalMinOn (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μk) Ξ)
      (reactivePowerBox l u) q ↔
      q ∈ optimalSetpointSet (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μk) Ξ) l u := by
  have hloc_iff :
      IsLocalMinOn (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μk) Ξ)
        (reactivePowerBox l u) q ↔
        IsLocalMinOn (voltageRegMeanObj Sφ μk vStar) (reactivePowerBox l u) q := by
    simp only [IsLocalMinOn, IsMinFilter,
      voltageRegObj_linearVoltageMap hΞ_mem hΞ_mean, add_le_add_iff_right]
  rw [hloc_iff, optimalSetpointSet_voltageRegObj_linear Sw hΞ_mem hΞ_mean l u]
  exact isLocalMinOn_voltageRegMeanObj_iff_mem_optimalSetpointSet Sφ μk vStar hq

/-- Exact gradient `-(Sφᵀ (vStar - (Sφ φ + μk)))` of `voltageRegMeanObj Sφ μk vStar` at `φ`. -/
@[expose] noncomputable def voltageRegGrad (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  -(Sφᵀ.toEuclideanLin (vStar - (Sφ.toEuclideanLin φ + μk)))

/-- Definitional unfolding of `voltageRegGrad`. -/
theorem voltageRegGrad_def (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) :
    voltageRegGrad Sφ μk vStar =
      fun φ ↦ -(Sφᵀ.toEuclideanLin (vStar - (Sφ.toEuclideanLin φ + μk))) := by
  rfl

/-- Pointwise evaluation of `voltageRegGrad`. -/
@[simp, grind =]
theorem voltageRegGrad_apply (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin m)) :
    voltageRegGrad Sφ μk vStar φ =
      -(Sφᵀ.toEuclideanLin (vStar - (Sφ.toEuclideanLin φ + μk))) := by
  rfl

/-- Exact Fréchet gradient of `voltageRegMeanObj Sφ μk vStar` at `φ`. -/
theorem hasGradientAt_voltageRegMeanObj (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (voltageRegMeanObj Sφ μk vStar) (voltageRegGrad Sφ μk vStar φ) φ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Sφ.toEuclideanLin.toContinuousLinearMap
  have haff : HasFDerivAt (fun ψ ↦ vStar - (L ψ + μk)) (-L) φ :=
    (L.hasFDerivAt.add_const μk).const_sub vStar
  have hsq : HasFDerivAt (voltageRegMeanObj Sφ μk vStar)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (vStar - (L φ + μk)) ∘SL (-L)))) φ :=
    haff.norm_sq.const_mul (1 / 2 : ℝ)
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
      (voltageRegGrad Sφ μk vStar φ) =
      (1 / 2 : ℝ) • (2 • (innerSL ℝ (vStar - (L φ + μk)) ∘SL (-L))) := by
    ext d
    have hadj : ⟪Sφᵀ.toEuclideanLin (vStar - (Sφ.toEuclideanLin φ + μk)), d⟫_ℝ =
        ⟪vStar - (Sφ.toEuclideanLin φ + μk), Sφ.toEuclideanLin d⟫_ℝ := by
      have hct : Sφᵀ = Sφᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp only [InnerProductSpace.toDual_apply_apply, voltageRegGrad_apply, inner_neg_left,
      smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
      inner_neg_right, nsmul_eq_mul, Nat.cast_ofNat]
    have hLφ : L φ = Sφ.toEuclideanLin φ := rfl
    have hLd : L d = Sφ.toEuclideanLin d := rfl
    rw [hLφ, hLd, hadj]
    ring
  rwa [hdual]

/-- Exact Fréchet gradient of `voltageRegObj` under the affine model `linearVoltageMap` with
zero-mean square-integrable disturbances. -/
theorem hasGradientAt_voltageRegObj_linear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) {Ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ_mem : MemLp Ξ 2 μ) (hΞ_mean : ∫ ω, Ξ ω ∂μ = 0) (φ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μk) Ξ)
      (voltageRegGrad Sφ μk vStar φ) φ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let c : ℝ := (1 / 2 : ℝ) * ∫ ω, ‖Sw.toEuclideanLin (Ξ ω)‖ ^ 2 ∂μ
  have hmean := (hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_voltageRegMeanObj Sφ μk vStar φ)).add_const c
  refine hmean.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ψ ↦ ?_)
  exact voltageRegObj_linearVoltageMap hΞ_mem hΞ_mean ψ

/-- First-order convexity inequality for `voltageRegMeanObj`:
`-⟪voltageRegGrad Sφ μk vStar φ, φ - qStar⟫_ℝ ≤ voltageRegMeanObj Sφ μk vStar qStar -
voltageRegMeanObj Sφ μk vStar φ`. -/
theorem inner_voltageRegGrad_sub_le (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) (φ qStar : EuclideanSpace ℝ (Fin m)) :
    -⟪voltageRegGrad Sφ μk vStar φ, φ - qStar⟫_ℝ ≤
      voltageRegMeanObj Sφ μk vStar qStar - voltageRegMeanObj Sφ μk vStar φ := by
  let r : EuclideanSpace ℝ (Fin n) := vStar - (Sφ.toEuclideanLin φ + μk)
  let d : EuclideanSpace ℝ (Fin n) := Sφ.toEuclideanLin (φ - qStar)
  have hct : Sφᵀ = Sφᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hinner : -⟪voltageRegGrad Sφ μk vStar φ, φ - qStar⟫_ℝ = ⟪r, d⟫_ℝ := by
    rw [voltageRegGrad_apply, inner_neg_left, neg_neg, hct,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hsplit : vStar - (Sφ.toEuclideanLin qStar + μk) = r + d := by
    simp only [r, d, map_sub]
    abel
  have hobj : voltageRegMeanObj Sφ μk vStar qStar - voltageRegMeanObj Sφ μk vStar φ =
      ⟪r, d⟫_ℝ + (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    simp only [voltageRegMeanObj_apply, hsplit, norm_add_sq_real]
    ring
  rw [hinner, hobj]
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖d‖)]

/-- Global Lipschitz continuity of `voltageRegGrad Sφ μk vStar` with constant
`‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖`. -/
theorem norm_voltageRegGrad_sub_le (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μk vStar : EuclideanSpace ℝ (Fin n)) (φ₁ φ₂ : EuclideanSpace ℝ (Fin m)) :
    ‖voltageRegGrad Sφ μk vStar φ₁ - voltageRegGrad Sφ μk vStar φ₂‖ ≤
      ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * ‖φ₁ - φ₂‖ := by
  have hdiff : voltageRegGrad Sφ μk vStar φ₁ - voltageRegGrad Sφ μk vStar φ₂ =
      (Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap (φ₁ - φ₂) := by
    have hlin : voltageRegGrad Sφ μk vStar φ₁ - voltageRegGrad Sφ μk vStar φ₂ =
        Sφᵀ.toEuclideanLin (Sφ.toEuclideanLin (φ₁ - φ₂)) := by
      simp only [voltageRegGrad_apply, neg_sub_neg, ← map_sub]
      congr 1
      rw [map_sub]
      abel
    rw [hlin]
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hdiff]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Coordinate-free `L`-smoothness (`TauCeti.HasLipschitzGrad`) of `voltageRegMeanObj Sφ μc vStar`
with gradient `voltageRegGrad Sφ μc vStar` and Lipschitz constant
`‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖`. -/
theorem hasLipschitzGrad_voltageRegMeanObj (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (μc vStar : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasLipschitzGrad ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖
      (voltageRegMeanObj Sφ μc vStar) (voltageRegGrad Sφ μc vStar) := by
  refine TauCeti.hasLipschitzGrad_iff.mpr
    ⟨norm_nonneg _, fun φ ↦ ?_, norm_voltageRegGrad_sub_le Sφ μc vStar⟩
  have hg := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_voltageRegMeanObj Sφ μc vStar φ)
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
          (voltageRegGrad Sφ μc vStar φ) =
        innerSL ℝ (voltageRegGrad Sφ μc vStar φ) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rwa [hdual] at hg

/-! ### Projected Stochastic Gradient Descent (PSGD) and Model-Based Controller -/

/-- One inner iteration of the projected stochastic gradient descent (PSGD) algorithm for problem
`\label{model_based_opt}` (`\label{PSGD_alg}`, eq (8)):
`[φ + γ • (∂h_k(φ, ξ) / ∂φ)ᵀ (vStar - h_k(φ, ξ))]_l^u`. -/
@[expose] noncomputable def psgdInnerStep (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin d))
    (φ l u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  boxClamp l u (φ + γ • (fderiv ℝ (fun ψ ↦ hk ψ ξ) φ).adjoint (vStar - hk φ ξ))

/-- Definitional unfolding of `psgdInnerStep`. -/
theorem psgdInnerStep_def (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin d))
    (φ l u : EuclideanSpace ℝ (Fin m)) :
    psgdInnerStep γ hk vStar ξ φ l u =
      boxClamp l u (φ + γ • (fderiv ℝ (fun ψ ↦ hk ψ ξ) φ).adjoint (vStar - hk φ ξ)) := by
  rfl

/-- Coordinatewise evaluation of `psgdInnerStep`. -/
@[simp, grind =]
theorem psgdInnerStep_apply (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin d))
    (φ l u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    psgdInnerStep γ hk vStar ξ φ l u i =
      max (min (φ i + γ * ((fderiv ℝ (fun ψ ↦ hk ψ ξ) φ).adjoint (vStar - hk φ ξ)) i)
        (u i)) (l i) := by
  rfl

/-- Recursive inner PSGD sequence `φ^r_k` (`\label{PSGD_alg}`, eq (8)) initialized at `φ₀` with
sample sequence `ξSeq`. -/
@[expose] noncomputable def psgdIterate (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξSeq : ℕ → EuclideanSpace ℝ (Fin d))
    (φ₀ l u : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => φ₀
  | r + 1 => psgdInnerStep γ hk vStar (ξSeq r) (psgdIterate γ hk vStar ξSeq φ₀ l u r) l u

/-- Initial value of `psgdIterate` at step `0`. -/
@[simp, grind =]
theorem psgdIterate_zero (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξSeq : ℕ → EuclideanSpace ℝ (Fin d))
    (φ₀ l u : EuclideanSpace ℝ (Fin m)) :
    psgdIterate γ hk vStar ξSeq φ₀ l u 0 = φ₀ := by
  rfl

/-- Inductive step of `psgdIterate` at step `r + 1`. -/
@[simp, grind =]
theorem psgdIterate_succ (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξSeq : ℕ → EuclideanSpace ℝ (Fin d))
    (φ₀ l u : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    psgdIterate γ hk vStar ξSeq φ₀ l u (r + 1) =
      psgdInnerStep γ hk vStar (ξSeq r) (psgdIterate γ hk vStar ξSeq φ₀ l u r) l u := by
  rfl

/-- One-step PSGD update (`\label{one_step_PSGD_alg}`, eq (10)) initialized at
`φ^0_k = qPrev`, `ξ^0_k = ξPrev`, setting `q_k = φ^1_k`. -/
@[expose] noncomputable def oneStepPsgd (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξPrev : EuclideanSpace ℝ (Fin d))
    (qPrev l u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  psgdInnerStep γ hk vStar ξPrev qPrev l u

/-- Definitional unfolding of `oneStepPsgd`. -/
theorem oneStepPsgd_def (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξPrev : EuclideanSpace ℝ (Fin d))
    (qPrev l u : EuclideanSpace ℝ (Fin m)) :
    oneStepPsgd γ hk vStar ξPrev qPrev l u =
      psgdInnerStep γ hk vStar ξPrev qPrev l u := by
  rfl

/-- Coordinatewise evaluation of `oneStepPsgd`. -/
@[simp, grind =]
theorem oneStepPsgd_apply (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξPrev : EuclideanSpace ℝ (Fin d))
    (qPrev l u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    oneStepPsgd γ hk vStar ξPrev qPrev l u i =
      max (min (qPrev i +
        γ * ((fderiv ℝ (fun ψ ↦ hk ψ ξPrev) qPrev).adjoint (vStar - hk qPrev ξPrev)) i)
        (u i)) (l i) := by
  rfl

/-- The first iterate `φ^1_k` of `psgdIterate` with `φ^0_k = qPrev` and `ξ^0_k = ξPrev` equals
`oneStepPsgd` (`\label{one_step_PSGD_alg}`, eq (10)). -/
theorem psgdIterate_one_eq_oneStepPsgd (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξSeq : ℕ → EuclideanSpace ℝ (Fin d))
    (qPrev l u : EuclideanSpace ℝ (Fin m)) :
    psgdIterate γ hk vStar ξSeq qPrev l u 1 =
      oneStepPsgd γ hk vStar (ξSeq 0) qPrev l u := by
  rfl

/-- Under box feasibility `∀ i, l i ≤ u i`, `oneStepPsgd` remains inside
`reactivePowerBox l u`. -/
theorem oneStepPsgd_mem_box (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin n)) (ξPrev : EuclideanSpace ℝ (Fin d))
    {qPrev l u : EuclideanSpace ℝ (Fin m)} (hlu : ∀ i, l i ≤ u i) :
    oneStepPsgd γ hk vStar ξPrev qPrev l u ∈ reactivePowerBox l u :=
  boxClamp_mem hlu _

/-- One step of the model-based projected stochastic gradient descent (PSGD) controller
`boxClamp l u (qPrev + γ • Sᵀ (vStar - vPrev))` (`\label{model_based_controller}`, eq (13)). -/
@[expose] noncomputable def modelBasedPsgdStep (γ : ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) (qPrev l u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  boxClamp l u (qPrev + γ • Sᵀ.toEuclideanLin (vStar - vPrev))

/-- Definitional unfolding of `modelBasedPsgdStep`. -/
theorem modelBasedPsgdStep_def (γ : ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) (qPrev l u : EuclideanSpace ℝ (Fin m)) :
    modelBasedPsgdStep γ S vStar vPrev qPrev l u =
      boxClamp l u (qPrev + γ • Sᵀ.toEuclideanLin (vStar - vPrev)) := by
  rfl

/-- Coordinatewise evaluation of `modelBasedPsgdStep`. -/
@[simp, grind =]
theorem modelBasedPsgdStep_apply (γ : ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) (qPrev l u : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    modelBasedPsgdStep γ S vStar vPrev qPrev l u i =
      max (min (qPrev i + γ * (Sᵀ.toEuclideanLin (vStar - vPrev)) i) (u i)) (l i) := by
  rfl

/-- Under box feasibility `∀ i, l i ≤ u i`, `modelBasedPsgdStep` remains inside
`reactivePowerBox l u`. -/
theorem modelBasedPsgdStep_mem_box (γ : ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) {qPrev l u : EuclideanSpace ℝ (Fin m)}
    (hlu : ∀ i, l i ≤ u i) :
    modelBasedPsgdStep γ S vStar vPrev qPrev l u ∈ reactivePowerBox l u :=
  boxClamp_mem hlu _

private lemma adjoint_toEuclideanLin_eq_transpose (S : Matrix (Fin n) (Fin m) ℝ) :
    S.toEuclideanLin.toContinuousLinearMap.adjoint = Sᵀ.toEuclideanLin.toContinuousLinearMap := by
  ext y i
  have hct : Sᵀ = Sᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have h1 : (S.toEuclideanLin.toContinuousLinearMap.adjoint y) i =
      ⟪EuclideanSpace.single i (1 : ℝ),
        S.toEuclideanLin.toContinuousLinearMap.adjoint y⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : (Sᵀ.toEuclideanLin.toContinuousLinearMap y) i =
      ⟪EuclideanSpace.single i (1 : ℝ), Sᵀ.toEuclideanLin y⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_right, hct,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rfl

/-- Exact specialization from `oneStepPsgd` (eq (10)) to `modelBasedPsgdStep` (eq (13)) under the
substitutions `h_k(q_{k-1}, ξ_{k-1}) = v_{k-1}` and
`∂h_k(φ, ξ)/∂φ |_{(q_{k-1}, ξ_{k-1})} = S_{k-1}` (eqs (11)–(14)). -/
theorem modelBasedPsgdStep_eq_oneStepPsgd (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (vStar vPrev : EuclideanSpace ℝ (Fin n))
    (ξPrev : EuclideanSpace ℝ (Fin d)) (qPrev l u : EuclideanSpace ℝ (Fin m))
    (hv : hk qPrev ξPrev = vPrev)
    (hS : fderiv ℝ (fun ψ ↦ hk ψ ξPrev) qPrev = S.toEuclideanLin.toContinuousLinearMap) :
    oneStepPsgd γ hk vStar ξPrev qPrev l u =
      modelBasedPsgdStep γ S vStar vPrev qPrev l u := by
  rw [oneStepPsgd_def, psgdInnerStep_def, modelBasedPsgdStep_def, hv, hS,
    adjoint_toEuclideanLin_eq_transpose]
  rfl

/-- Exact specialization from `oneStepPsgd` (eq (10)) to `modelBasedPsgdStep` (eq (13)) given a
Fréchet derivative witness
`HasFDerivAt (fun ψ ↦ hk ψ ξPrev) S.toEuclideanLin.toContinuousLinearMap qPrev`
(`\label{approx_1}`–`\label{sensitivity_matrix_k_1}`, eqs (11)–(14)). -/
theorem modelBasedPsgdStep_eq_oneStepPsgd_of_hasFDerivAt (γ : ℝ)
    (hk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (vStar vPrev : EuclideanSpace ℝ (Fin n))
    (ξPrev : EuclideanSpace ℝ (Fin d)) (qPrev l u : EuclideanSpace ℝ (Fin m))
    (hv : hk qPrev ξPrev = vPrev)
    (hS : HasFDerivAt (fun ψ ↦ hk ψ ξPrev) S.toEuclideanLin.toContinuousLinearMap qPrev) :
    oneStepPsgd γ hk vStar ξPrev qPrev l u =
      modelBasedPsgdStep γ S vStar vPrev qPrev l u :=
  modelBasedPsgdStep_eq_oneStepPsgd γ hk S vStar vPrev ξPrev qPrev l u hv hS.fderiv

end PowerNetworkModel

/-! ### Multi-Bus Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness on a two-bus, two-DER (`n = 2, m = 2, d = 2`) distribution model with
non-diagonal sensitivity matrix `Sφ = [[1, 1/2], [0, 1]]`, `Sw = 1`, `l = !₂[-1, -1]`,
`u = !₂[1, 1]`, `vStar = !₂[1, 1]`, `q₀ = !₂[0, 0]`, and `w₀ = !₂[1, 1]`, verifying nominal
initialization `v₀ = vStar`, nonemptiness of `optimalSetpointSet`, nontrivial box-feasible
`modelBasedPsgdStep`, and exact agreement with `oneStepPsgd` and `psgdIterate` at step `1`. -/
theorem exists_problemFormulation_nontrivial_witness :
    ∃ (Sφ : Matrix (Fin 2) (Fin 2) ℝ) (Sw : Matrix (Fin 2) (Fin 2) ℝ)
      (l u q₀ vStar w₀ μk : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
      (vPrev ξPrev : EuclideanSpace ℝ (Fin 2)),
      Sφ 0 0 = 1 ∧ Sφ 0 1 = (1 / 2 : ℝ) ∧ Sφ 1 0 = 0 ∧ Sφ 1 1 = 1 ∧
      Sw = 1 ∧ l = !₂[-1, -1] ∧ u = !₂[1, 1] ∧ vStar = !₂[1, 1] ∧
      q₀ = !₂[0, 0] ∧ w₀ = !₂[1, 1] ∧
      exogenousModel (fun q w ↦ Sφ.toEuclideanLin q + Sw.toEuclideanLin w) w₀ q₀ 0 = vStar ∧
      linearVoltageMap Sφ Sw μk q₀ 0 = vStar ∧
      (optimalSetpointSet (voltageRegMeanObj Sφ μk vStar) l u).Nonempty ∧
      (optimalSetpointSet
        (voltageRegObj
          (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩)
          vStar (linearVoltageMap Sφ Sw μk)
          (fun b : Bool ↦ if b then !₂[1, 0] else !₂[-1, 0])) l u).Nonempty ∧
      0 < γ ∧
      modelBasedPsgdStep γ Sφ vStar vPrev q₀ l u ∈ reactivePowerBox l u ∧
      modelBasedPsgdStep γ Sφ vStar vPrev q₀ l u ≠ q₀ ∧
      let hk := exogenousModel (fun q w ↦ Sφ.toEuclideanLin q + Sw.toEuclideanLin w) w₀
      oneStepPsgd γ hk vStar ξPrev q₀ l u = modelBasedPsgdStep γ Sφ vStar vPrev q₀ l u ∧
      psgdIterate γ hk vStar (fun _ ↦ ξPrev) q₀ l u 1 =
        modelBasedPsgdStep γ Sφ vStar vPrev q₀ l u := by
  let Sφ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = j then 1 else 0
  let Sw : Matrix (Fin 2) (Fin 2) ℝ := 1
  let l : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let vStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let w₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let μk : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let γ : ℝ := 1 / 2
  let vPrev : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let ξPrev : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
  let hk : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    exogenousModel (fun q w ↦ Sφ.toEuclideanLin q + Sw.toEuclideanLin w) w₀
  let prob : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let Ξ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then !₂[1, 0] else !₂[-1, 0]
  have hprob : IsProbabilityMeasure prob := inferInstance
  have hSφ_entries :
      Sφ 0 0 = 1 ∧ Sφ 0 1 = (1 / 2 : ℝ) ∧ Sφ 1 0 = 0 ∧ Sφ 1 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Sφ]
  have hlu : ∀ i, l i ≤ u i := by
    intro i
    fin_cases i <;> simp [l, u]
  have hq₀_box : q₀ ∈ reactivePowerBox l u := by
    intro i
    fin_cases i <;> simp [l, u, q₀]
  have hSφq₀ : Sφ.toEuclideanLin q₀ = 0 := by
    have hq0 : q₀ = 0 := by ext i; fin_cases i <;> simp [q₀]
    rw [hq0, map_zero]
  have hSww₀ : Sw.toEuclideanLin w₀ = vStar := by
    ext i
    fin_cases i <;> simp [Sw, w₀, vStar]
  have hexo : hk q₀ 0 = vStar := by
    simp [hk, exogenousModel_apply, hSφq₀, hSww₀]
  have hlin : linearVoltageMap Sφ Sw μk q₀ 0 = vStar := by
    simp [linearVoltageMap_apply, hSφq₀, μk, vStar]
  have hmean_min : q₀ ∈ optimalSetpointSet (voltageRegMeanObj Sφ μk vStar) l u := by
    refine ⟨hq₀_box, fun φ _ ↦ ?_⟩
    have h0 : voltageRegMeanObj Sφ μk vStar q₀ = 0 := by
      simp [voltageRegMeanObj_apply, hSφq₀, μk, vStar]
    rw [h0, voltageRegMeanObj_apply]
    positivity
  have hΞ_mem : MemLp Ξ 2 prob := MemLp.of_discrete
  have hΞ_mean : ∫ b, Ξ b ∂prob = 0 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    ext i
    (fin_cases i <;> simp [Ξ])
    norm_num
  have hsto_min : (optimalSetpointSet
      (voltageRegObj prob vStar (linearVoltageMap Sφ Sw μk) Ξ) l u).Nonempty := by
    rw [optimalSetpointSet_voltageRegObj_linear (μ := prob) Sw hΞ_mem hΞ_mean l u]
    exact ⟨q₀, hmean_min⟩
  have hstep_mem : modelBasedPsgdStep γ Sφ vStar vPrev q₀ l u ∈ reactivePowerBox l u :=
    modelBasedPsgdStep_mem_box γ Sφ vStar vPrev hlu
  have hstep_ne : modelBasedPsgdStep γ Sφ vStar vPrev q₀ l u ≠ q₀ := by
    intro heq
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    simp only [modelBasedPsgdStep_apply, q₀, vStar, vPrev, Sφ, u, l, γ,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply] at h0
    norm_num at h0
  have hhv : hk q₀ ξPrev = vPrev := by
    ext i
    fin_cases i <;> simp [hk, exogenousModel_apply, hSφq₀, Sw, w₀, ξPrev, vPrev]; norm_num
  have hhS : fderiv ℝ (fun ψ ↦ hk ψ ξPrev) q₀ = Sφ.toEuclideanLin.toContinuousLinearMap := by
    have hfun : (fun ψ ↦ hk ψ ξPrev) =
        fun ψ ↦ Sφ.toEuclideanLin.toContinuousLinearMap ψ + Sw.toEuclideanLin (w₀ + ξPrev) := by
      ext ψ i
      simp [hk, exogenousModel_apply]
    rw [hfun]
    exact (Sφ.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.add_const
      (Sw.toEuclideanLin (w₀ + ξPrev))).fderiv
  have hone : oneStepPsgd γ hk vStar ξPrev q₀ l u =
      modelBasedPsgdStep γ Sφ vStar vPrev q₀ l u :=
    modelBasedPsgdStep_eq_oneStepPsgd γ hk Sφ vStar vPrev ξPrev q₀ l u hhv hhS
  have hiter1 : psgdIterate γ hk vStar (fun _ ↦ ξPrev) q₀ l u 1 =
      modelBasedPsgdStep γ Sφ vStar vPrev q₀ l u := by
    rw [psgdIterate_one_eq_oneStepPsgd, hone]
  exact ⟨Sφ, Sw, l, u, q₀, vStar, w₀, μk, γ, vPrev, ξPrev,
    hSφ_entries.1, hSφ_entries.2.1, hSφ_entries.2.2.1, hSφ_entries.2.2.2,
    rfl, rfl, rfl, rfl, rfl, rfl, hexo, hlin, ⟨q₀, hmean_min⟩, hsto_min,
    by positivity, hstep_mem, hstep_ne, hone, hiter1⟩

end Witnesses

end Papers.arxiv_2303_08164

end
