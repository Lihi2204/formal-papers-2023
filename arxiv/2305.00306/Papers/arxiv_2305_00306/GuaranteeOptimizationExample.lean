module

/- Source paper attribution (adapted work):
   Adapted from: Dmitrii A. Serkov, "On a construction of a partially
   non-anticipative multiselector and its applications to dynamic optimization
   problems", arXiv:2305.00306 (v1), https://arxiv.org/abs/2305.00306.
   Copyright (c) 2023 Dmitrii A. Serkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_00306.ProjectionOperator
public import Papers.arxiv_2305_00306.StepByStep

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Guarantee Optimization Example for Non-Anticipative Multiselectors

Formalization of the dynamic guarantee optimization problem on $[0, 3]$ with Borel measurable
controls in $[-1, 1]$ and a two-element disturbance set, corresponding to Section 5.4 (Example 4)
of Dmitrii A. Serkov, *On a construction of a partially non-anticipative multiselector and its
applications to dynamic optimization problems* (`arXiv:2305.00306v1`).

In this problem, the controlled Cauchy problem $\dot x(t) = u(t) + v(t)$ on $T = [0, 3]$ with
$x(0) = 0$ is driven by Borel measurable controls $u : [0, 3] \to [-1, 1]$ against two piecewise
constant disturbances $v_1, v_2 : [0, 3] \to \{-1, 0, 1\}$, and the control side minimizes the
guaranteed value of the terminal cost $J(u, v) = -|x(3; u, v)|$ over non-anticipative strategies.
Because $\mathbf{V} = \{v_1, v_2\}$ is finite and its maximal common stem on the prefix filtration
is $[0, 1]$, the greatest non-anticipative multiselector reduces to the single-set projection
$\langle \alpha_\rho \rangle_{[0, 1]}$, yielding the optimal guaranteed value $\bar\rho = -7/2$
and an explicit optimal non-anticipative strategy.

## Main declarations

All declarations reside in the `Papers.arxiv_2305_00306` namespace:

- **Zero-extension, Borel measurable control space, and integral bounds**:
  - `guaranteeExtend`, `guaranteeExtend_def`, `guaranteeExtend_coe`, `guaranteeExtend_of_mem`,
    `guaranteeExtend_of_notMem`, `guaranteeExtend_eq_extend`, `guaranteeExtend_measurable`,
    `guaranteeExtend_mem_Icc`, `guaranteeExtend_norm_le_one`, `guaranteeExtend_integrable`,
    `guaranteeExtend_integrableOn`, `guaranteeExtend_intervalIntegrable`.
  - `guaranteeControlSet`, `guaranteeControlSet_def`, `guarantee_mem_controlSet`,
    `guarantee_const_mem_controlSet`, `guaranteeConstControl`, `guaranteeControlSet_nonempty`,
    `instNonemptyGuaranteeControlSet`, `guarantee_splice_mem_controlSet`,
    `guaranteeSpliceControl`, `guarantee_integral_zero_one_bounds`,
    `guarantee_integral_one_three_bounds`, `guarantee_integral_zero_three_split`.
- **Two-element disturbance space, Cauchy trajectory, and terminal cost functional**:
  - `guaranteeDisturbance1`, `guaranteeDisturbance2`, `guaranteeDisturbanceSet`,
    `guaranteeV1`, `guaranteeV2`, `guaranteeDisturbance1_ne_guaranteeDisturbance2`,
    `guaranteeV1_ne_guaranteeV2`, `guarantee_disturbance_dichotomy`,
    `guaranteeDisturbance1_measurable`, `guaranteeDisturbance2_measurable`,
    `guaranteeDisturbance1_mem_Q`, `guaranteeDisturbance2_mem_Q`,
    `guarantee_disturbance_mem_Q`, `instFiniteGuaranteeDisturbanceSet`,
    `guarantee_integral_disturbance1`, `guarantee_integral_disturbance2`.
  - `guaranteeTrajectory`, `guaranteeTrajectory_def`, `guaranteeTrajectory_zero`,
    `guaranteeTrajectory_continuous`, `guaranteeTrajectory_eq_add_integrals`,
    `guaranteeTrajectory_three_v1`, `guaranteeTrajectory_three_v2`,
    `guaranteeCost`, `guaranteeCost_def`, `guaranteeCost_le_zero`.
- **Stem filtration and reduction of classical non-anticipativity to $[0, 1]$**:
  - `guarantee_domRestrict_v1_eq_v2_iff`, `guarantee_disturbanceGerm_prefix_one`,
    `guarantee_maxStem_v1_v2`, `guarantee_maxStem_v2_v1`, `guarantee_maxStem_self`,
    `guarantee_maxStem_mem_commonStems`, `guarantee_stemFiltration_eq`,
    `guarantee_sSup_multiselectors_eq_singleProj`, `guarantee_familyProj_singleton_prefix`,
    `guarantee_mem_singleProj_prefix_one_iff`, `guarantee_restrictFunctions_singleProj_prefix_one`.
- **Level-set multifunction $\alpha_\rho$ and optimal guaranteed value $\bar\rho = -7/2$**:
  - `guaranteeAlpha`, `guaranteeAlpha_def`, `guarantee_mem_alpha`,
    `guarantee_mem_alpha_iff_cost_le`, `guaranteeAlpha_eq_univ_of_nonneg`,
    `guarantee_mem_alpha_v1_iff`, `guarantee_mem_alpha_v2_iff`.
  - `guarantee_effectiveDom_singleProj_alpha_eq_univ_iff_inter_nonempty`,
    `guarantee_domRestrict_mem_restrictFunctions_v1_iff`,
    `guarantee_domRestrict_mem_restrictFunctions_v2_iff`,
    `guarantee_domRestrict_mem_inter_restrictFunctions_iff`,
    `guarantee_prefix_integral_band_nonempty_iff`,
    `guarantee_effectiveDom_singleProj_alpha_eq_univ_iff`,
    `guarantee_effectiveDom_sSup_multiselectors_alpha_eq_univ_iff`,
    `guarantee_nonemptyMultiselectors_alpha_nonempty_iff`,
    `guarantee_isLeast_optimal_rho`, `guarantee_isLeast_singleProj_rho`,
    `guarantee_isLeast_nonemptyMultiselectors_rho`.
- **Explicit optimal non-anticipative strategy at $\bar\rho = -7/2$ and partition feasibility**:
  - `guaranteePrefixHalfSet`, `guaranteePrefixHalfSet_def`, `guarantee_mem_prefixHalfSet`,
    `guaranteePrefixHalfSet_nonempty`, `guaranteePrefixHalfSet_eq_inter_restrictFunctions`.
  - `guarantee_integral_one_three_eq_two_iff_ae`,
    `guarantee_integral_one_three_eq_neg_two_iff_ae`,
    `guarantee_mem_singleProj_optimal_v1_iff`, `guarantee_mem_singleProj_optimal_v1_iff_ae`,
    `guarantee_mem_singleProj_optimal_v1_of_forall`,
    `guarantee_mem_singleProj_optimal_v2_iff`, `guarantee_mem_singleProj_optimal_v2_iff_ae`,
    `guarantee_mem_singleProj_optimal_v2_of_forall`,
    `guarantee_cost_of_mem_singleProj_optimal_v1`,
    `guarantee_cost_of_mem_singleProj_optimal_v2`,
    `guarantee_optimal_mem_nonemptyMultiselectors`, `guarantee_optimal_isGreatest_multiselectors`,
    `guarantee_optimal_isStepByStepFeasible`.

## Source correspondence

Anchored to `SerkovDA-DGA-2023.tex` (`arXiv:2305.00306v1`),
Section 5.4 (`\label{ex4}`, lines 1395–1498):

- Controlled Cauchy system $\dot x = u + v$ on $[0, 3]$, Borel measurable controls in $[-1, 1]$,
  disturbances $\mathbf{V} = \{v_1, v_2\}$, and cost functional $J(u, v) = -|x(3; u, v)|$
  (lines 1401–1434): `guaranteeExtend`, `guaranteeControlSet`, `guaranteeDisturbance1`,
  `guaranteeDisturbance2`, `guaranteeDisturbanceSet`, `guaranteeV1`, `guaranteeV2`,
  `guaranteeTrajectory`, `guaranteeTrajectory_zero`, `guaranteeTrajectory_continuous`,
  `guaranteeCost`.
- Application of Corollary 3 reducing $\top_{\mathbf{N}(\alpha)}$ to
  $\langle \alpha \rangle_{[0, 1]}$ (lines 1424–1426, 1452–1458): `guarantee_maxStem_v1_v2`,
  `guarantee_maxStem_self`, `guarantee_maxStem_mem_commonStems`, `guarantee_stemFiltration_eq`,
  `guarantee_sSup_multiselectors_eq_singleProj`, `guarantee_familyProj_singleton_prefix`,
  `guarantee_mem_singleProj_prefix_one_iff`.
- Level-set multifunction $\alpha_\rho$ (`\label{ex40}`, line 1440) and integral representations
  (`\label{ex41}`, lines 1443–1448): `guaranteeAlpha`,
  `guarantee_mem_alpha_iff_cost_le`, `guarantee_mem_alpha_v1_iff`, `guarantee_mem_alpha_v2_iff`.
- Prefix-restriction characterizations and optimal guaranteed result $\bar\rho = -3.5 = -7/2$
  (lines 1460–1477): `guarantee_effectiveDom_singleProj_alpha_eq_univ_iff_inter_nonempty`,
  `guarantee_domRestrict_mem_restrictFunctions_v1_iff`,
  `guarantee_domRestrict_mem_restrictFunctions_v2_iff`,
  `guarantee_domRestrict_mem_inter_restrictFunctions_iff`,
  `guarantee_prefix_integral_band_nonempty_iff`,
  `guarantee_effectiveDom_singleProj_alpha_eq_univ_iff`,
  `guarantee_effectiveDom_sSup_multiselectors_alpha_eq_univ_iff`,
  `guarantee_isLeast_optimal_rho`, `guarantee_isLeast_singleProj_rho`,
  `guarantee_isLeast_nonemptyMultiselectors_rho`.
- Explicit optimal $[0, 1]$-non-anticipative strategy $\langle \alpha_{-7/2} \rangle_{[0, 1]}$,
  prefix-integral set $\mathbf{U}_{([0, 1], 0.5)}$, and step-by-step feasibility (lines 1478–1498):
  `guaranteePrefixHalfSet`, `guaranteePrefixHalfSet_eq_inter_restrictFunctions`,
  `guarantee_mem_singleProj_optimal_v1_iff`, `guarantee_mem_singleProj_optimal_v1_iff_ae`,
  `guarantee_mem_singleProj_optimal_v1_of_forall`, `guarantee_mem_singleProj_optimal_v2_iff`,
  `guarantee_mem_singleProj_optimal_v2_iff_ae`, `guarantee_mem_singleProj_optimal_v2_of_forall`,
  `guarantee_optimal_mem_nonemptyMultiselectors`, `guarantee_optimal_isStepByStepFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_00306

/-! ### 1. Zero-extension, Borel measurable controls, and interval integral bounds -/

section Controls

/-- Zero-extension of a function on $[0, 3]$ to all of $\mathbb{R}$. -/
noncomputable def guaranteeExtend (f : Set.Icc (0 : ℝ) 3 → ℝ) (s : ℝ) : ℝ :=
  if h : s ∈ Set.Icc (0 : ℝ) 3 then f ⟨s, h⟩ else 0

/-- Definitional unfolding of `guaranteeExtend`. -/
theorem guaranteeExtend_def (f : Set.Icc (0 : ℝ) 3 → ℝ) (s : ℝ) :
    guaranteeExtend f s = if h : s ∈ Set.Icc (0 : ℝ) 3 then f ⟨s, h⟩ else 0 := by rfl

@[simp, grind =] theorem guaranteeExtend_coe (f : Set.Icc (0 : ℝ) 3 → ℝ) (t : Set.Icc (0 : ℝ) 3) :
    guaranteeExtend f t.1 = f t := by
  simp only [guaranteeExtend_def, Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta]

/-- Evaluation of `guaranteeExtend` inside $[0, 3]$. -/
theorem guaranteeExtend_of_mem (f : Set.Icc (0 : ℝ) 3 → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 3) :
    guaranteeExtend f s = f ⟨s, hs⟩ := by simp only [guaranteeExtend_def, hs, ↓reduceDIte]

/-- Evaluation of `guaranteeExtend` outside $[0, 3]$. -/
theorem guaranteeExtend_of_notMem (f : Set.Icc (0 : ℝ) 3 → ℝ) {s : ℝ}
    (hs : s ∉ Set.Icc (0 : ℝ) 3) : guaranteeExtend f s = 0 := by
  simp only [guaranteeExtend_def, hs, ↓reduceDIte]

/-- `guaranteeExtend f` agrees with `Function.extend Subtype.val f 0`. -/
theorem guaranteeExtend_eq_extend (f : Set.Icc (0 : ℝ) 3 → ℝ) :
    guaranteeExtend f = Function.extend Subtype.val f 0 := by
  ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) 3
  · rw [guaranteeExtend_of_mem f hs]
    exact (Subtype.val_injective.extend_apply f (0 : ℝ → ℝ) ⟨s, hs⟩).symm
  · rw [guaranteeExtend_of_notMem f hs]
    exact (Function.extend_apply' f (0 : ℝ → ℝ) s fun ⟨t, ht⟩ ↦ hs (ht ▸ t.2)).symm

/-- Measurability of `f : Set.Icc (0 : ℝ) 3 → ℝ` transfers to `guaranteeExtend f : ℝ → ℝ`. -/
theorem guaranteeExtend_measurable {f : Set.Icc (0 : ℝ) 3 → ℝ} (hf : Measurable f) :
    Measurable (guaranteeExtend f) := by
  rw [guaranteeExtend_eq_extend]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend hf measurable_const

/-- If `f` takes values in $[-1, 1]$ on $[0, 3]`, then `guaranteeExtend f` takes values in
$[-1, 1]$ everywhere on $\mathbb{R}$. -/
theorem guaranteeExtend_mem_Icc {f : Set.Icc (0 : ℝ) 3 → ℝ}
    (hf : ∀ t, f t ∈ Set.Icc (-1 : ℝ) 1) (s : ℝ) : guaranteeExtend f s ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 3
  · rw [guaranteeExtend_of_mem f hs]; exact hf ⟨s, hs⟩
  · rw [guaranteeExtend_of_notMem f hs]; exact ⟨by norm_num, by norm_num⟩

/-- Pointwise norm bound `‖guaranteeExtend f s‖ ≤ 1` for functions valued in $[-1, 1]$. -/
theorem guaranteeExtend_norm_le_one {f : Set.Icc (0 : ℝ) 3 → ℝ}
    (hf : ∀ t, f t ∈ Set.Icc (-1 : ℝ) 1) (s : ℝ) : ‖guaranteeExtend f s‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]; exact guaranteeExtend_mem_Icc hf s

/-- Any Borel measurable function on $[0, 3]$ valued in $[-1, 1]$ extends via `guaranteeExtend` to
a globally Lebesgue integrable function on $\mathbb{R}$. -/
theorem guaranteeExtend_integrable {f : Set.Icc (0 : ℝ) 3 → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ t, f t ∈ Set.Icc (-1 : ℝ) 1) :
    MeasureTheory.Integrable (guaranteeExtend f) MeasureTheory.volume := by
  have hdom : MeasureTheory.Integrable
      ((Set.Icc (0 : ℝ) 3).indicator fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact MeasureTheory.integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine hdom.mono' (guaranteeExtend_measurable hf_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 3
  · rw [Set.indicator_of_mem hs]; exact guaranteeExtend_norm_le_one hf_bdd s
  · rw [Set.indicator_of_notMem hs, guaranteeExtend_of_notMem f hs, norm_zero]

/-- `guaranteeExtend f` is Lebesgue integrable on every subset of $\mathbb{R}$ when `f` is Borel
measurable and valued in $[-1, 1]$. -/
theorem guaranteeExtend_integrableOn {f : Set.Icc (0 : ℝ) 3 → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ t, f t ∈ Set.Icc (-1 : ℝ) 1) (s : Set ℝ) :
    MeasureTheory.IntegrableOn (guaranteeExtend f) s MeasureTheory.volume :=
  (guaranteeExtend_integrable hf_meas hf_bdd).integrableOn

/-- `guaranteeExtend f` is interval-integrable on every real interval $a..b$ when `f` is Borel
measurable and valued in $[-1, 1]$. -/
theorem guaranteeExtend_intervalIntegrable {f : Set.Icc (0 : ℝ) 3 → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ t, f t ∈ Set.Icc (-1 : ℝ) 1) (a b : ℝ) :
    IntervalIntegrable (guaranteeExtend f) MeasureTheory.volume a b :=
  (guaranteeExtend_integrable hf_meas hf_bdd).intervalIntegrable

private lemma guarantee_intervalIntegral_eq_const {f : Set.Icc (0 : ℝ) 3 → ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hf : ∀ t : Set.Icc (0 : ℝ) 3, a < t.1 → t.1 ≤ b → f t = c) :
    ∫ s in a..b, guaranteeExtend f s = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab]
  have heq : Set.EqOn (guaranteeExtend f) (fun _ ↦ c) (Set.Ioc a b) := fun s hs ↦ by
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 3 := ⟨ha.trans hs.1.le, hs.2.trans hb⟩
    rw [guaranteeExtend_of_mem f hsIcc]; exact hf ⟨s, hsIcc⟩ hs.1 hs.2
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]

/-- Set $\mathbf{U}$ of Borel measurable control realizations $u : [0, 3] \to \mathbb{R}$ subject
to the instantaneous constraint $u(t) \in [-1, 1]$. -/
def guaranteeControlSet : Set (Set.Icc (0 : ℝ) 3 → ℝ) :=
  {u | Measurable u ∧ ∀ t, u t ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `guaranteeControlSet`. -/
theorem guaranteeControlSet_def :
    guaranteeControlSet = {u | Measurable u ∧ ∀ t, u t ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =] theorem guarantee_mem_controlSet {u : Set.Icc (0 : ℝ) 3 → ℝ} :
    u ∈ guaranteeControlSet ↔ Measurable u ∧ ∀ t, u t ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Every constant function with value $c \in [-1, 1]$ belongs to `guaranteeControlSet`. -/
theorem guarantee_const_mem_controlSet {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    (fun _ : Set.Icc (0 : ℝ) 3 ↦ c) ∈ guaranteeControlSet :=
  ⟨measurable_const, fun _ ↦ hc⟩

/-- Bundled constant admissible control equal to $c \in [-1, 1]$ on $[0, 3]$. -/
def guaranteeConstControl (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) : ↥guaranteeControlSet :=
  ⟨fun _ ↦ c, guarantee_const_mem_controlSet hc⟩

@[simp] theorem guaranteeConstControl_coe_apply (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (t : Set.Icc (0 : ℝ) 3) : (guaranteeConstControl c hc).1 t = c := by rfl

/-- The Borel measurable control set `guaranteeControlSet` is nonempty. -/
theorem guaranteeControlSet_nonempty : guaranteeControlSet.Nonempty :=
  ⟨fun _ ↦ 0, guarantee_const_mem_controlSet (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)⟩

/-- Nonemptiness instance for the admissible control subtype `↥guaranteeControlSet`. -/
scoped instance instNonemptyGuaranteeControlSet : Nonempty ↥guaranteeControlSet :=
  guaranteeControlSet_nonempty.to_subtype

/-- Closure of `guaranteeControlSet` under splicing at $t = 1$ between $[0, 1]$ and $(1, 3]$. -/
theorem guarantee_splice_mem_controlSet {u₁ u₂ : Set.Icc (0 : ℝ) 3 → ℝ}
    (hu₁ : u₁ ∈ guaranteeControlSet) (hu₂ : u₂ ∈ guaranteeControlSet) :
    (fun t : Set.Icc (0 : ℝ) 3 ↦ if t.1 ≤ 1 then u₁ t else u₂ t) ∈ guaranteeControlSet := by
  refine ⟨Measurable.ite (measurableSet_Iic.preimage measurable_subtype_coe) hu₁.1 hu₂.1,
    fun t ↦ ?_⟩
  by_cases ht : t.1 ≤ 1 <;> simp only [ht, ↓reduceIte]
  · exact hu₁.2 t
  · exact hu₂.2 t

/-- Bundled control obtained by following `u₁` on $[0, 1]$ and `u₂` on $(1, 3]$. -/
noncomputable def guaranteeSpliceControl (u₁ u₂ : ↥guaranteeControlSet) : ↥guaranteeControlSet :=
  ⟨fun t ↦ if t.1 ≤ 1 then u₁.1 t else u₂.1 t, guarantee_splice_mem_controlSet u₁.2 u₂.2⟩

@[simp] theorem guaranteeSpliceControl_coe_apply (u₁ u₂ : ↥guaranteeControlSet)
    (t : Set.Icc (0 : ℝ) 3) :
    (guaranteeSpliceControl u₁ u₂).1 t = if t.1 ≤ 1 then u₁.1 t else u₂.1 t := by rfl

/-- Splicing `u₁` and `u₂` at $t = 1$ preserves the restriction of `u₁` to
`prefixInterval 0 3 1`. -/
@[simp] theorem guarantee_domRestrict_spliceControl (u₁ u₂ : ↥guaranteeControlSet) :
    (prefixInterval 0 3 1).domRestrict (guaranteeSpliceControl u₁ u₂).1 =
      (prefixInterval 0 3 1).domRestrict u₁.1 := by
  ext ⟨t, ht⟩
  simp only [Set.domRestrict_apply, guaranteeSpliceControl_coe_apply, mem_prefixInterval.mp ht,
    ↓reduceIte]

/-- Every admissible control is interval-integrable via `guaranteeExtend` on any $a..b$. -/
theorem guarantee_control_intervalIntegrable (u : ↥guaranteeControlSet) (a b : ℝ) :
    IntervalIntegrable (guaranteeExtend u.1) MeasureTheory.volume a b :=
  guaranteeExtend_intervalIntegrable u.2.1 u.2.2 a b

/-- Integral of a constant admissible control on $[0, 1]$. -/
@[simp] theorem guarantee_integral_zero_one_constControl (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, guaranteeExtend (guaranteeConstControl c hc).1 s = c := by
  rw [guarantee_intervalIntegral_eq_const (by norm_num) (by norm_num) (by norm_num)
    fun _ _ _ ↦ guaranteeConstControl_coe_apply c hc _]; ring

/-- Integral of a constant admissible control on $[1, 3]$. -/
@[simp] theorem guarantee_integral_one_three_constControl (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ s in (1 : ℝ)..3, guaranteeExtend (guaranteeConstControl c hc).1 s = 2 * c := by
  rw [guarantee_intervalIntegral_eq_const (by norm_num) (by norm_num) (by norm_num)
    fun _ _ _ ↦ guaranteeConstControl_coe_apply c hc _]; ring

/-- Splicing `u₁` and `u₂` at $t = 1$ has the same integral on $[0, 1]$ as `u₁`. -/
@[simp] theorem guarantee_integral_zero_one_spliceControl (u₁ u₂ : ↥guaranteeControlSet) :
    ∫ s in (0 : ℝ)..1, guaranteeExtend (guaranteeSpliceControl u₁ u₂).1 s =
      ∫ s in (0 : ℝ)..1, guaranteeExtend u₁.1 s := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 3 := ⟨hs.1.le, hs.2.trans (by norm_num)⟩
  rw [guaranteeExtend_of_mem _ hsIcc, guaranteeExtend_of_mem _ hsIcc,
    guaranteeSpliceControl_coe_apply]
  simp only [hs.2, ↓reduceIte]

/-- Splicing `u₁` and `u₂` at $t = 1$ has the same integral on $[1, 3]$ as `u₂`. -/
@[simp] theorem guarantee_integral_one_three_spliceControl (u₁ u₂ : ↥guaranteeControlSet) :
    ∫ s in (1 : ℝ)..3, guaranteeExtend (guaranteeSpliceControl u₁ u₂).1 s =
      ∫ s in (1 : ℝ)..3, guaranteeExtend u₂.1 s := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [hs.1], hs.2⟩
  rw [guaranteeExtend_of_mem _ hsIcc, guaranteeExtend_of_mem _ hsIcc,
    guaranteeSpliceControl_coe_apply]
  simp only [not_le.mpr hs.1, ↓reduceIte]

/-- Splitting the control integral over $[0, 3]$ into $[0, 1]$ and $[1, 3]$. -/
theorem guarantee_integral_zero_three_split (u : ↥guaranteeControlSet) :
    ∫ s in (0 : ℝ)..3, guaranteeExtend u.1 s =
      (∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s) + ∫ s in (1 : ℝ)..3, guaranteeExtend u.1 s :=
  (intervalIntegral.integral_add_adjacent_intervals
    (guarantee_control_intervalIntegrable u 0 1)
    (guarantee_control_intervalIntegrable u 1 3)).symm

/-- If two controls agree on `prefixInterval 0 3 1`, their integrals on $[0, 1]$ coincide. -/
theorem guarantee_integral_zero_one_congr {u₁ u₂ : ↥guaranteeControlSet}
    (h : (prefixInterval 0 3 1).domRestrict u₁.1 = (prefixInterval 0 3 1).domRestrict u₂.1) :
    ∫ s in (0 : ℝ)..1, guaranteeExtend u₁.1 s = ∫ s in (0 : ℝ)..1, guaranteeExtend u₂.1 s := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 3 := ⟨hs.1.le, hs.2.trans (by norm_num)⟩
  rw [guaranteeExtend_of_mem _ hsIcc, guaranteeExtend_of_mem _ hsIcc]
  exact congr_fun h ⟨⟨s, hsIcc⟩, mem_prefixInterval.mpr hs.2⟩

private lemma guarantee_integral_bounds_of_le (u : ↥guaranteeControlSet) {a b : ℝ} (hab : a ≤ b) :
    -(b - a) ≤ ∫ s in a..b, guaranteeExtend u.1 s ∧
      ∫ s in a..b, guaranteeExtend u.1 s ≤ b - a := by
  constructor
  · have hlow := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (guarantee_control_intervalIntegrable u a b) fun s _ ↦ (guaranteeExtend_mem_Icc u.2.2 s).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_neg_one] at hlow
  · have hhigh := intervalIntegral.integral_mono_on hab
      (guarantee_control_intervalIntegrable u a b) intervalIntegrable_const
      fun s _ ↦ (guaranteeExtend_mem_Icc u.2.2 s).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hhigh

/-- Sharp integral bounds $-1 \le \int_0^1 u(s)\,ds \le 1$ for every admissible control
`u : ↥guaranteeControlSet`. -/
theorem guarantee_integral_zero_one_bounds (u : ↥guaranteeControlSet) :
    -1 ≤ ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s ∧
      ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s ≤ 1 := by
  have hb := guarantee_integral_bounds_of_le u (a := 0) (b := 1) (by norm_num)
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Sharp integral bounds $-2 \le \int_1^3 u(s)\,ds \le 2$ for every admissible control
`u : ↥guaranteeControlSet`. -/
theorem guarantee_integral_one_three_bounds (u : ↥guaranteeControlSet) :
    -2 ≤ ∫ s in (1 : ℝ)..3, guaranteeExtend u.1 s ∧
      ∫ s in (1 : ℝ)..3, guaranteeExtend u.1 s ≤ 2 := by
  have hb := guarantee_integral_bounds_of_le u (a := 1) (b := 3) (by norm_num)
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

end Controls

/-! ### 2. Disturbances, Cauchy integral trajectory, and cost functional -/

section DisturbancesAndSystem

/-- First admissible disturbance $v_1 : [0, 3] \to \mathbb{R}$, equal to $1$ on $(1, 2]$ and $0$ on
$[0, 1] \cup (2, 3]$. -/
noncomputable def guaranteeDisturbance1 (t : Set.Icc (0 : ℝ) 3) : ℝ :=
  if 1 < t.1 ∧ t.1 ≤ 2 then 1 else 0

/-- Definitional unfolding of `guaranteeDisturbance1`. -/
theorem guaranteeDisturbance1_def (t : Set.Icc (0 : ℝ) 3) :
    guaranteeDisturbance1 t = if 1 < t.1 ∧ t.1 ≤ 2 then 1 else 0 := by rfl

/-- Second admissible disturbance $v_2 : [0, 3] \to \mathbb{R}$, equal to $0$ on $[0, 1]$ and $-1$
on $(1, 3]$. -/
noncomputable def guaranteeDisturbance2 (t : Set.Icc (0 : ℝ) 3) : ℝ :=
  if t.1 ≤ 1 then 0 else -1

/-- Definitional unfolding of `guaranteeDisturbance2`. -/
theorem guaranteeDisturbance2_def (t : Set.Icc (0 : ℝ) 3) :
    guaranteeDisturbance2 t = if t.1 ≤ 1 then 0 else -1 := by rfl

/-- Two-element admissible disturbance set $\mathbf{V} = \{v_1, v_2\}$. -/
noncomputable def guaranteeDisturbanceSet : Set (Set.Icc (0 : ℝ) 3 → ℝ) :=
  {guaranteeDisturbance1, guaranteeDisturbance2}

/-- Definitional unfolding of `guaranteeDisturbanceSet`. -/
theorem guaranteeDisturbanceSet_def :
    guaranteeDisturbanceSet = {guaranteeDisturbance1, guaranteeDisturbance2} := by rfl

@[simp, grind =] theorem guarantee_mem_disturbanceSet {v : Set.Icc (0 : ℝ) 3 → ℝ} :
    v ∈ guaranteeDisturbanceSet ↔ v = guaranteeDisturbance1 ∨ v = guaranteeDisturbance2 :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

/-- First bundled disturbance $v_1 \in \mathbf{V}$. -/
noncomputable def guaranteeV1 : ↥guaranteeDisturbanceSet :=
  ⟨guaranteeDisturbance1, Set.mem_insert _ _⟩

/-- Second bundled disturbance $v_2 \in \mathbf{V}$. -/
noncomputable def guaranteeV2 : ↥guaranteeDisturbanceSet :=
  ⟨guaranteeDisturbance2, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩

@[simp] theorem guaranteeV1_coe : guaranteeV1.1 = guaranteeDisturbance1 := by rfl

@[simp] theorem guaranteeV2_coe : guaranteeV2.1 = guaranteeDisturbance2 := by rfl

/-- The two disturbance realizations $v_1$ and $v_2$ are distinct functions on $[0, 3]$. -/
theorem guaranteeDisturbance1_ne_guaranteeDisturbance2 :
    guaranteeDisturbance1 ≠ guaranteeDisturbance2 := by
  intro h
  have h2 := congr_fun h ⟨2, by norm_num, by norm_num⟩
  simp only [guaranteeDisturbance1_def, guaranteeDisturbance2_def] at h2
  norm_num at h2

/-- The bundled disturbances `guaranteeV1` and `guaranteeV2` are distinct. -/
theorem guaranteeV1_ne_guaranteeV2 : guaranteeV1 ≠ guaranteeV2 :=
  fun h ↦ guaranteeDisturbance1_ne_guaranteeDisturbance2 (congr_arg Subtype.val h)

/-- Exhaustive two-element dichotomy for `v : ↥guaranteeDisturbanceSet`. -/
theorem guarantee_disturbance_dichotomy (v : ↥guaranteeDisturbanceSet) :
    v = guaranteeV1 ∨ v = guaranteeV2 := by
  rcases guarantee_mem_disturbanceSet.mp v.2 with hv | hv
  · exact Or.inl (Subtype.ext hv)
  · exact Or.inr (Subtype.ext hv)

/-- The disturbance set `guaranteeDisturbanceSet` is nonempty. -/
theorem guaranteeDisturbanceSet_nonempty : guaranteeDisturbanceSet.Nonempty :=
  ⟨guaranteeDisturbance1, Set.mem_insert _ _⟩

/-- Nonemptiness instance for `↥guaranteeDisturbanceSet`. -/
scoped instance instNonemptyGuaranteeDisturbanceSet : Nonempty ↥guaranteeDisturbanceSet :=
  ⟨guaranteeV1⟩

/-- Finiteness instance for the two-element disturbance subtype `↥guaranteeDisturbanceSet`. -/
scoped instance instFiniteGuaranteeDisturbanceSet : Finite ↥guaranteeDisturbanceSet :=
  ((Set.finite_singleton guaranteeDisturbance2).insert guaranteeDisturbance1).to_subtype

/-- Borel measurability of `guaranteeDisturbance1`. -/
theorem guaranteeDisturbance1_measurable : Measurable guaranteeDisturbance1 :=
  Measurable.ite (measurableSet_Ioc.preimage measurable_subtype_coe)
    measurable_const measurable_const

/-- Borel measurability of `guaranteeDisturbance2`. -/
theorem guaranteeDisturbance2_measurable : Measurable guaranteeDisturbance2 :=
  Measurable.ite (measurableSet_Iic.preimage measurable_subtype_coe)
    measurable_const measurable_const

/-- Every admissible disturbance in `guaranteeDisturbanceSet` is Borel measurable. -/
theorem guarantee_disturbance_measurable (v : ↥guaranteeDisturbanceSet) : Measurable v.1 := by
  rcases guarantee_disturbance_dichotomy v with rfl | rfl
  · exact guaranteeDisturbance1_measurable
  · exact guaranteeDisturbance2_measurable

/-- `guaranteeDisturbance1` takes values in $Q = \{-1, 0, 1\}$. -/
theorem guaranteeDisturbance1_mem_Q (t : Set.Icc (0 : ℝ) 3) :
    guaranteeDisturbance1 t ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [guaranteeDisturbance1_def]; split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

/-- `guaranteeDisturbance2` takes values in $Q = \{-1, 0, 1\}$. -/
theorem guaranteeDisturbance2_mem_Q (t : Set.Icc (0 : ℝ) 3) :
    guaranteeDisturbance2 t ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [guaranteeDisturbance2_def]; split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- Every admissible disturbance takes instantaneous values in $Q = \{-1, 0, 1\}$. -/
theorem guarantee_disturbance_mem_Q (v : ↥guaranteeDisturbanceSet) (t : Set.Icc (0 : ℝ) 3) :
    v.1 t ∈ ({-1, 0, 1} : Set ℝ) := by
  rcases guarantee_disturbance_dichotomy v with rfl | rfl
  · exact guaranteeDisturbance1_mem_Q t
  · exact guaranteeDisturbance2_mem_Q t

/-- Every admissible disturbance takes values in $[-1, 1]$. -/
theorem guarantee_disturbance_mem_Icc (v : ↥guaranteeDisturbanceSet) (t : Set.Icc (0 : ℝ) 3) :
    v.1 t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases guarantee_disturbance_mem_Q v t with h | h | h <;> rw [h] <;>
    exact ⟨by norm_num, by norm_num⟩

/-- Every admissible disturbance is interval-integrable via `guaranteeExtend` on any $a..b$. -/
theorem guarantee_disturbance_intervalIntegrable (v : ↥guaranteeDisturbanceSet) (a b : ℝ) :
    IntervalIntegrable (guaranteeExtend v.1) MeasureTheory.volume a b :=
  guaranteeExtend_intervalIntegrable (guarantee_disturbance_measurable v)
    (guarantee_disturbance_mem_Icc v) a b

/-- Exact integral $\int_0^3 v_1(s)\,ds = 1$ of the first disturbance. -/
@[simp] theorem guarantee_integral_disturbance1 :
    ∫ s in (0 : ℝ)..3, guaranteeExtend guaranteeDisturbance1 s = 1 := by
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (guaranteeExtend guaranteeDisturbance1) MeasureTheory.volume a b :=
    guarantee_disturbance_intervalIntegrable guaranteeV1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 2) (hint 2 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 2),
    guarantee_intervalIntegral_eq_const (c := 0) (by norm_num) (by norm_num) (by norm_num)
      fun t _ ht2 ↦ by
        rw [guaranteeDisturbance1_def]; simp only [not_lt_of_ge ht2, false_and, ↓reduceIte],
    guarantee_intervalIntegral_eq_const (c := 1) (by norm_num) (by norm_num) (by norm_num)
      fun t ht1 ht2 ↦ by rw [guaranteeDisturbance1_def]; simp only [ht1, ht2, and_self, ↓reduceIte],
    guarantee_intervalIntegral_eq_const (c := 0) (by norm_num) (by norm_num) (by norm_num)
      fun t ht1 _ ↦ by
        rw [guaranteeDisturbance1_def]; simp only [not_le_of_gt ht1, and_false, ↓reduceIte]]
  norm_num

/-- Exact integral $\int_0^3 v_2(s)\,ds = -2$ of the second disturbance. -/
@[simp] theorem guarantee_integral_disturbance2 :
    ∫ s in (0 : ℝ)..3, guaranteeExtend guaranteeDisturbance2 s = -2 := by
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (guaranteeExtend guaranteeDisturbance2) MeasureTheory.volume a b :=
    guarantee_disturbance_intervalIntegrable guaranteeV2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 3),
    guarantee_intervalIntegral_eq_const (c := 0) (by norm_num) (by norm_num) (by norm_num)
      fun t _ ht2 ↦ by rw [guaranteeDisturbance2_def]; simp only [ht2, ↓reduceIte],
    guarantee_intervalIntegral_eq_const (c := -1) (by norm_num) (by norm_num) (by norm_num)
      fun t ht1 _ ↦ by rw [guaranteeDisturbance2_def]; simp only [not_le.mpr ht1, ↓reduceIte]]
  norm_num

/-- State trajectory $x(t; u, v) = \int_0^t (u(s) + v(s))\,ds$ solving the Cauchy problem
$\dot x = u + v$, $x(0) = 0$. -/
noncomputable def guaranteeTrajectory (u : ↥guaranteeControlSet) (v : ↥guaranteeDisturbanceSet)
    (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (guaranteeExtend u.1 s + guaranteeExtend v.1 s)

/-- Definitional unfolding of `guaranteeTrajectory`. -/
theorem guaranteeTrajectory_def (u : ↥guaranteeControlSet) (v : ↥guaranteeDisturbanceSet)
    (t : ℝ) :
    guaranteeTrajectory u v t =
      ∫ s in (0 : ℝ)..t, (guaranteeExtend u.1 s + guaranteeExtend v.1 s) := by rfl

/-- Initial condition $x(0; u, v) = 0$ of `guaranteeTrajectory`. -/
@[simp] theorem guaranteeTrajectory_zero (u : ↥guaranteeControlSet)
    (v : ↥guaranteeDisturbanceSet) : guaranteeTrajectory u v 0 = 0 :=
  intervalIntegral.integral_same

/-- Continuity of the state trajectory $t \mapsto x(t; u, v)$ on $\mathbb{R}$. -/
theorem guaranteeTrajectory_continuous (u : ↥guaranteeControlSet) (v : ↥guaranteeDisturbanceSet) :
    Continuous (guaranteeTrajectory u v) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (guarantee_control_intervalIntegrable u a b).add
      (guarantee_disturbance_intervalIntegrable v a b)) 0

/-- Additive decomposition $x(t; u, v) = \int_0^t u(s)\,ds + \int_0^t v(s)\,ds$. -/
theorem guaranteeTrajectory_eq_add_integrals (u : ↥guaranteeControlSet)
    (v : ↥guaranteeDisturbanceSet) (t : ℝ) :
    guaranteeTrajectory u v t =
      (∫ s in (0 : ℝ)..t, guaranteeExtend u.1 s) + ∫ s in (0 : ℝ)..t, guaranteeExtend v.1 s :=
  intervalIntegral.integral_add (guarantee_control_intervalIntegrable u 0 t)
    (guarantee_disturbance_intervalIntegrable v 0 t)

/-- Terminal state $x(3; u, v_1) = \int_0^3 u(s)\,ds + 1$ under the first disturbance. -/
theorem guaranteeTrajectory_three_v1 (u : ↥guaranteeControlSet) :
    guaranteeTrajectory u guaranteeV1 3 = (∫ s in (0 : ℝ)..3, guaranteeExtend u.1 s) + 1 := by
  rw [guaranteeTrajectory_eq_add_integrals, guaranteeV1_coe, guarantee_integral_disturbance1]

/-- Terminal state $x(3; u, v_2) = \int_0^3 u(s)\,ds - 2$ under the second disturbance. -/
theorem guaranteeTrajectory_three_v2 (u : ↥guaranteeControlSet) :
    guaranteeTrajectory u guaranteeV2 3 = (∫ s in (0 : ℝ)..3, guaranteeExtend u.1 s) - 2 := by
  rw [guaranteeTrajectory_eq_add_integrals, guaranteeV2_coe, guarantee_integral_disturbance2,
    sub_eq_add_neg]

/-- Terminal cost functional $J(u, v) = -|x(3; u, v)|$ minimized by the control player. -/
noncomputable def guaranteeCost (u : ↥guaranteeControlSet) (v : ↥guaranteeDisturbanceSet) : ℝ :=
  -|guaranteeTrajectory u v 3|

/-- Definitional unfolding of `guaranteeCost`. -/
theorem guaranteeCost_def (u : ↥guaranteeControlSet) (v : ↥guaranteeDisturbanceSet) :
    guaranteeCost u v = -|guaranteeTrajectory u v 3| := by rfl

/-- The cost functional $J(u, v) = -|x(3; u, v)|$ is nonpositive for all $u$ and $v$. -/
theorem guaranteeCost_le_zero (u : ↥guaranteeControlSet) (v : ↥guaranteeDisturbanceSet) :
    guaranteeCost u v ≤ 0 :=
  neg_nonpos.mpr (abs_nonneg _)

end DisturbancesAndSystem

/-! ### 3. Stem filtration and reduction to $[0, 1]$-non-anticipativity -/

section StemReduction

/-- For any $\tau \in \mathbb{R}$, the disturbances $v_1$ and $v_2$ agree on
`prefixInterval 0 3 τ` if and only if $\tau \le 1$. -/
theorem guarantee_domRestrict_v1_eq_v2_iff (τ : ℝ) :
    (prefixInterval 0 3 τ).domRestrict guaranteeV1.1 =
      (prefixInterval 0 3 τ).domRestrict guaranteeV2.1 ↔ τ ≤ 1 := by
  constructor
  · intro h; by_contra hnot; push Not at hnot
    let s : ℝ := min τ 2
    have hs1 : 1 < s := lt_min hnot (by norm_num)
    have hs2 : s ≤ 2 := min_le_right τ 2
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
    have hs_pref : (⟨s, hsIcc⟩ : Set.Icc (0 : ℝ) 3) ∈ prefixInterval 0 3 τ :=
      mem_prefixInterval.mpr (min_le_left τ 2)
    have heval := congr_fun h ⟨⟨s, hsIcc⟩, hs_pref⟩
    simp only [Set.domRestrict_apply, guaranteeV1_coe, guaranteeV2_coe, guaranteeDisturbance1_def,
      guaranteeDisturbance2_def, hs1, hs2, and_self, not_le.mpr hs1, ↓reduceIte] at heval
    norm_num at heval
  · intro hle; ext ⟨t, ht⟩
    have ht1 : t.1 ≤ 1 := (mem_prefixInterval.mp ht).trans hle
    simp only [Set.domRestrict_apply, guaranteeV1_coe, guaranteeV2_coe, guaranteeDisturbance1_def,
      guaranteeDisturbance2_def, ht1, not_lt_of_ge ht1, false_and, ↓reduceIte]

/-- Every disturbance germ on `[0, 1]` equals the entire two-element disturbance set. -/
@[simp] theorem guarantee_disturbanceGerm_prefix_one (v : ↥guaranteeDisturbanceSet) :
    disturbanceGerm (prefixInterval 0 3 1) v = Set.univ := by
  have h12 := (guarantee_domRestrict_v1_eq_v2_iff 1).mpr le_rfl
  ext v'; simp only [mem_disturbanceGerm, Set.mem_univ, iff_true]
  rcases guarantee_disturbance_dichotomy v' with rfl | rfl <;>
    rcases guarantee_disturbance_dichotomy v with rfl | rfl
  · rfl
  · exact h12
  · exact h12.symm
  · rfl

/-- The maximal common stem $\mathbf{\overline{s}}(v_1, v_2)$ on the prefix filtration of $[0, 3]$
equals $[0, 1]$. -/
@[simp] theorem guarantee_maxStem_v1_v2 :
    maxStem (intervalFiltration 0 3) guaranteeV1 guaranteeV2 = prefixInterval 0 3 1 := by
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨H, hH, htH⟩ := mem_maxStem.mp ht
    obtain ⟨hH_filt, hH_eq⟩ := mem_commonStems.mp hH
    obtain ⟨τ, _, rfl⟩ := mem_intervalFiltration.mp hH_filt
    exact prefixInterval_mono ((guarantee_domRestrict_v1_eq_v2_iff τ).mp hH_eq) htH
  · apply subset_maxStem_of_mem_commonStems
    exact mem_commonStems.mpr ⟨prefixInterval_mem_intervalFiltration ⟨by norm_num, by norm_num⟩,
      (guarantee_domRestrict_v1_eq_v2_iff 1).mpr le_rfl⟩

/-- Symmetric evaluation $\mathbf{\overline{s}}(v_2, v_1) = [0, 1]$. -/
@[simp] theorem guarantee_maxStem_v2_v1 :
    maxStem (intervalFiltration 0 3) guaranteeV2 guaranteeV1 = prefixInterval 0 3 1 := by
  rw [maxStem_symm, guarantee_maxStem_v1_v2]

/-- Every disturbance has full maximal common stem $\mathbf{\overline{s}}(v, v) = [0, 3]$. -/
@[simp] theorem guarantee_maxStem_self (v : ↥guaranteeDisturbanceSet) :
    maxStem (intervalFiltration 0 3) v v = Set.univ :=
  Set.eq_univ_of_univ_subset <| subset_maxStem_of_mem_commonStems <| by
    rw [commonStems_self]; exact univ_mem_intervalFiltration (by norm_num)

/-- Every pair of disturbances in `guaranteeDisturbanceSet` satisfies the closed-stem condition
$\mathbf{\overline{s}}(v, v') \in \mathbf{s}(v, v')$. -/
theorem guarantee_maxStem_mem_commonStems (v v' : ↥guaranteeDisturbanceSet) :
    maxStem (intervalFiltration 0 3) v v' ∈ commonStems (intervalFiltration 0 3) v v' := by
  rw [maxStem_mem_commonStems_iff]
  rcases guarantee_disturbance_dichotomy v with rfl | rfl <;>
    rcases guarantee_disturbance_dichotomy v' with rfl | rfl
  · rw [guarantee_maxStem_self]; exact univ_mem_intervalFiltration (by norm_num)
  · rw [guarantee_maxStem_v1_v2]; exact prefixInterval_mem_intervalFiltration (by norm_num)
  · rw [guarantee_maxStem_v2_v1]; exact prefixInterval_mem_intervalFiltration (by norm_num)
  · rw [guarantee_maxStem_self]; exact univ_mem_intervalFiltration (by norm_num)

/-- The stem filtration $\mathcal{T}_{\mathbf{V}}$ of `guaranteeDisturbanceSet` consists strictly
of `[0, 1]` and `[0, 3]`. -/
theorem guarantee_stemFiltration_eq :
    stemFiltration (intervalFiltration 0 3) guaranteeDisturbanceSet =
      {prefixInterval 0 3 1, Set.univ} := by
  ext A; rw [mem_stemFiltration]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, v', rfl⟩
    rcases guarantee_disturbance_dichotomy v with rfl | rfl <;>
      rcases guarantee_disturbance_dichotomy v' with rfl | rfl
    · exact Or.inr (guarantee_maxStem_self _)
    · exact Or.inl guarantee_maxStem_v1_v2
    · exact Or.inl guarantee_maxStem_v2_v1
    · exact Or.inr (guarantee_maxStem_self _)
  · rintro (rfl | rfl)
    · exact ⟨guaranteeV1, guaranteeV2, guarantee_maxStem_v1_v2.symm⟩
    · exact ⟨guaranteeV1, guaranteeV1, (guarantee_maxStem_self guaranteeV1).symm⟩

/-- For every multifunction $\alpha : \mathbf{V} \to \mathcal{P}(\mathbf{U})$, the greatest
classical non-anticipative multiselector $\top_{\mathbf{N}(\alpha)}$ reduces to the single-set
projection $\langle \alpha \rangle_{[0, 1]}$. -/
theorem guarantee_sSup_multiselectors_eq_singleProj
    (α : ↥guaranteeDisturbanceSet → Set ↥guaranteeControlSet) :
    sSup (multiselectors (intervalFiltration 0 3) α) =
      singleProj (prefixInterval 0 3 1) α := by
  obtain ⟨_, _, _, _, _, hsSup, _⟩ := sSup_multiselectors_intervalFiltration_eq_stemFiltration
    guaranteeDisturbanceSet_nonempty guarantee_maxStem_mem_commonStems α
  have hchain : ([prefixInterval 0 3 1, Set.univ] : List (Set (Set.Icc (0 : ℝ) 3))).IsChain
      (· ⊆ ·) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, Set.subset_univ, and_self]
  have hlist_set : {A : Set (Set.Icc (0 : ℝ) 3) | A ∈ [prefixInterval 0 3 1, Set.univ]} =
      {prefixInterval 0 3 1, Set.univ} := by
    ext A; simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hsSup, guarantee_stemFiltration_eq, ← hlist_set,
    ← iteratedProj_eq_familyProj_of_isChain hchain α, iteratedProj_cons, iteratedProj_cons,
    iteratedProj_nil, singleProj_univ]

/-- Singleton-family projection $\langle \alpha \rangle_{\{[0, 1]\}}$ coincides with
$\langle \alpha \rangle_{[0, 1]}$. -/
theorem guarantee_familyProj_singleton_prefix
    (α : ↥guaranteeDisturbanceSet → Set ↥guaranteeControlSet) :
    familyProj {prefixInterval 0 3 1} α = singleProj (prefixInterval 0 3 1) α :=
  familyProj_singleton (prefixInterval 0 3 1) α

/-- Explicit formula for $\langle \alpha \rangle_{[0, 1]}(v)$ in terms of the intersection of
$[0, 1]$-restrictions over $v_1$ and $v_2$. -/
theorem guarantee_mem_singleProj_prefix_one_iff
    {α : ↥guaranteeDisturbanceSet → Set ↥guaranteeControlSet}
    {v : ↥guaranteeDisturbanceSet} {u : ↥guaranteeControlSet} :
    u ∈ singleProj (prefixInterval 0 3 1) α v ↔
      u ∈ α v ∧
        (prefixInterval 0 3 1).domRestrict u.1 ∈
          restrictFunctions (prefixInterval 0 3 1) (α guaranteeV1) ∩
            restrictFunctions (prefixInterval 0 3 1) (α guaranteeV2) := by
  rw [mem_singleProj, guarantee_disturbanceGerm_prefix_one]
  simp only [Set.mem_univ, forall_const, Set.mem_inter_iff]
  refine and_congr_right' ⟨fun h ↦ ⟨h guaranteeV1, h guaranteeV2⟩, fun ⟨h1, h2⟩ v' ↦ ?_⟩
  rcases guarantee_disturbance_dichotomy v' with rfl | rfl
  · exact h1
  · exact h2

/-- The $[0, 1]$-restriction of $\langle \alpha \rangle_{[0, 1]}(v)$ equals the intersection of the
$[0, 1]$-restrictions of $\alpha(v_1)$ and $\alpha(v_2)$. -/
theorem guarantee_restrictFunctions_singleProj_prefix_one
    (α : ↥guaranteeDisturbanceSet → Set ↥guaranteeControlSet) (v : ↥guaranteeDisturbanceSet) :
    restrictFunctions (prefixInterval 0 3 1) (singleProj (prefixInterval 0 3 1) α v) =
      restrictFunctions (prefixInterval 0 3 1) (α guaranteeV1) ∩
        restrictFunctions (prefixInterval 0 3 1) (α guaranteeV2) := by
  rw [restrictFunctions_singleProj, guarantee_disturbanceGerm_prefix_one]; ext ξ
  simp only [Set.mem_iInter, Set.mem_univ, forall_const, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨h guaranteeV1, h guaranteeV2⟩, fun ⟨h1, h2⟩ v' ↦ ?_⟩
  rcases guarantee_disturbance_dichotomy v' with rfl | rfl
  · exact h1
  · exact h2

end StemReduction

/-! ### 4. Level-set multifunction $\alpha_\rho$ and optimal guaranteed value $\bar\rho = -7/2$ -/

section LevelSetAndOptimalValue

/-- Level-set multifunction $\alpha_\rho(v) = \{u \in \mathbf{U} \mid |x(3; u, v)| \ge -\rho\}$
representing $\rho$-optimal control responses to disturbance $v \in \mathbf{V}$. -/
def guaranteeAlpha (ρ : ℝ) (v : ↥guaranteeDisturbanceSet) : Set ↥guaranteeControlSet :=
  {u | -ρ ≤ |guaranteeTrajectory u v 3|}

/-- Definitional unfolding of `guaranteeAlpha`. -/
theorem guaranteeAlpha_def (ρ : ℝ) (v : ↥guaranteeDisturbanceSet) :
    guaranteeAlpha ρ v = {u | -ρ ≤ |guaranteeTrajectory u v 3|} := by rfl

@[simp, grind =] theorem guarantee_mem_alpha {ρ : ℝ} {v : ↥guaranteeDisturbanceSet}
    {u : ↥guaranteeControlSet} : u ∈ guaranteeAlpha ρ v ↔ -ρ ≤ |guaranteeTrajectory u v 3| :=
  Iff.rfl

/-- Membership in `guaranteeAlpha ρ v` is equivalent to the cost bound $J(u, v) \le \rho$. -/
theorem guarantee_mem_alpha_iff_cost_le {ρ : ℝ} {v : ↥guaranteeDisturbanceSet}
    {u : ↥guaranteeControlSet} : u ∈ guaranteeAlpha ρ v ↔ guaranteeCost u v ≤ ρ := by
  rw [guarantee_mem_alpha, guaranteeCost_def, neg_le]

/-- For $\rho \ge 0$, every control achieves $J(u, v) \le 0 \le \rho$, so
$\alpha_\rho(v) = \mathbf{U}$. -/
theorem guaranteeAlpha_eq_univ_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ↥guaranteeDisturbanceSet) :
    guaranteeAlpha ρ v = Set.univ :=
  Set.eq_univ_of_forall fun u ↦
    guarantee_mem_alpha_iff_cost_le.mpr ((guaranteeCost_le_zero u v).trans hρ)

/-- Integral characterization of $\alpha_\rho(v_1)$:
$u \in \alpha_\rho(v_1) \Leftrightarrow
(\int_0^3 u(s)\,ds \le \rho - 1) \vee (-\rho - 1 \le \int_0^3 u(s)\,ds)$. -/
theorem guarantee_mem_alpha_v1_iff {ρ : ℝ} {u : ↥guaranteeControlSet} :
    u ∈ guaranteeAlpha ρ guaranteeV1 ↔
      (∫ s in (0 : ℝ)..3, guaranteeExtend u.1 s ≤ ρ - 1) ∨
        (-ρ - 1 ≤ ∫ s in (0 : ℝ)..3, guaranteeExtend u.1 s) := by
  rw [guarantee_mem_alpha, guaranteeTrajectory_three_v1, le_abs]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith))⟩

/-- Integral characterization of $\alpha_\rho(v_2)$:
$u \in \alpha_\rho(v_2) \Leftrightarrow
(\int_0^3 u(s)\,ds \le \rho + 2) \vee (-\rho + 2 \le \int_0^3 u(s)\,ds)$. -/
theorem guarantee_mem_alpha_v2_iff {ρ : ℝ} {u : ↥guaranteeControlSet} :
    u ∈ guaranteeAlpha ρ guaranteeV2 ↔
      (∫ s in (0 : ℝ)..3, guaranteeExtend u.1 s ≤ ρ + 2) ∨
        (-ρ + 2 ≤ ∫ s in (0 : ℝ)..3, guaranteeExtend u.1 s) := by
  rw [guarantee_mem_alpha, guaranteeTrajectory_three_v2, le_abs]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith))⟩

/-- Full effective domain $\mathrm{(DOM)}[\langle \alpha_\rho \rangle_{[0, 1]}] = \mathbf{V}$ holds
if and only if the $[0, 1]$-restrictions of $\alpha_\rho(v_1)$ and $\alpha_\rho(v_2)$ have
nonempty intersection. -/
theorem guarantee_effectiveDom_singleProj_alpha_eq_univ_iff_inter_nonempty (ρ : ℝ) :
    effectiveDom (singleProj (prefixInterval 0 3 1) (guaranteeAlpha ρ)) = Set.univ ↔
      (restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha ρ guaranteeV1) ∩
        restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha ρ guaranteeV2)).Nonempty := by
  rw [effectiveDom_eq_univ_iff]
  refine ⟨fun h ↦ ?_, fun hne v ↦ ?_⟩
  · rw [← guarantee_restrictFunctions_singleProj_prefix_one (guaranteeAlpha ρ) guaranteeV1,
      restrictFunctions_nonempty_iff]
    exact h guaranteeV1
  · rw [← restrictFunctions_nonempty_iff (A := prefixInterval 0 3 1),
      guarantee_restrictFunctions_singleProj_prefix_one]
    exact hne

private lemma guarantee_exists_splice_const (u : ↥guaranteeControlSet) (c : ℝ)
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ w : ↥guaranteeControlSet,
      (prefixInterval 0 3 1).domRestrict w.1 = (prefixInterval 0 3 1).domRestrict u.1 ∧
        ∫ s in (0 : ℝ)..3, guaranteeExtend w.1 s =
          (∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s) + 2 * c := by
  refine ⟨guaranteeSpliceControl u (guaranteeConstControl c hc),
    guarantee_domRestrict_spliceControl u _, ?_⟩
  rw [guarantee_integral_zero_three_split, guarantee_integral_zero_one_spliceControl,
    guarantee_integral_one_three_spliceControl, guarantee_integral_one_three_constControl]

/-- Prefix-integral characterization of membership $u|_{[0, 1]} \in
\llparenthesis \alpha_\rho(v_1) \mid [0, 1] \rrparenthesis$. -/
theorem guarantee_domRestrict_mem_restrictFunctions_v1_iff {ρ : ℝ} {u : ↥guaranteeControlSet} :
    (prefixInterval 0 3 1).domRestrict u.1 ∈
      restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha ρ guaranteeV1) ↔
        (∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s ≤ ρ + 1) ∨
          (-ρ - 3 ≤ ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s) := by
  rw [mem_restrictFunctions]
  constructor
  · rintro ⟨w, hw, heq⟩
    have h01 := guarantee_integral_zero_one_congr heq
    have hsplit := guarantee_integral_zero_three_split w
    have hb := guarantee_integral_one_three_bounds w
    exact (guarantee_mem_alpha_v1_iff.mp hw).elim
      (fun h ↦ Or.inl (by linarith [hb.1])) (fun h ↦ Or.inr (by linarith [hb.2]))
  · rintro (hle | hge)
    · obtain ⟨w, hdom, hint⟩ := guarantee_exists_splice_const u (-1)
        (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      exact ⟨w, guarantee_mem_alpha_v1_iff.mpr (Or.inl (by linarith)), hdom⟩
    · obtain ⟨w, hdom, hint⟩ := guarantee_exists_splice_const u 1
        (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      exact ⟨w, guarantee_mem_alpha_v1_iff.mpr (Or.inr (by linarith)), hdom⟩

/-- Prefix-integral characterization of membership $u|_{[0, 1]} \in
\llparenthesis \alpha_\rho(v_2) \mid [0, 1] \rrparenthesis$. -/
theorem guarantee_domRestrict_mem_restrictFunctions_v2_iff {ρ : ℝ} {u : ↥guaranteeControlSet} :
    (prefixInterval 0 3 1).domRestrict u.1 ∈
      restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha ρ guaranteeV2) ↔
        (∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s ≤ ρ + 4) ∨
          (-ρ ≤ ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s) := by
  rw [mem_restrictFunctions]
  constructor
  · rintro ⟨w, hw, heq⟩
    have h01 := guarantee_integral_zero_one_congr heq
    have hsplit := guarantee_integral_zero_three_split w
    have hb := guarantee_integral_one_three_bounds w
    exact (guarantee_mem_alpha_v2_iff.mp hw).elim
      (fun h ↦ Or.inl (by linarith [hb.1])) (fun h ↦ Or.inr (by linarith [hb.2]))
  · rintro (hle | hge)
    · obtain ⟨w, hdom, hint⟩ := guarantee_exists_splice_const u (-1)
        (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      exact ⟨w, guarantee_mem_alpha_v2_iff.mpr (Or.inl (by linarith)), hdom⟩
    · obtain ⟨w, hdom, hint⟩ := guarantee_exists_splice_const u 1
        (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      exact ⟨w, guarantee_mem_alpha_v2_iff.mpr (Or.inr (by linarith)), hdom⟩

/-- Simultaneous membership $u|_{[0, 1]} \in \bigcap_{v \in \{v_1, v_2\}}
\llparenthesis \alpha_\rho(v) \mid [0, 1] \rrparenthesis$ is equivalent to the two-sided prefix
integral band $-\rho - 3 \le \int_0^1 u(s)\,ds \le \rho + 4$. -/
theorem guarantee_domRestrict_mem_inter_restrictFunctions_iff {ρ : ℝ} {u : ↥guaranteeControlSet} :
    (prefixInterval 0 3 1).domRestrict u.1 ∈
      restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha ρ guaranteeV1) ∩
        restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha ρ guaranteeV2) ↔
      -ρ - 3 ≤ ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s ∧
        ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s ≤ ρ + 4 := by
  rw [Set.mem_inter_iff, guarantee_domRestrict_mem_restrictFunctions_v1_iff,
    guarantee_domRestrict_mem_restrictFunctions_v2_iff]
  have hb := guarantee_integral_zero_one_bounds u
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.elim (fun h ↦ by linarith [hb.1]) id,
      h2.elim id (fun h ↦ by linarith [hb.2])⟩,
    fun ⟨hlow, hhigh⟩ ↦ ⟨Or.inr hlow, Or.inl hhigh⟩⟩

/-- Nonemptiness of the prefix-integral band $\{u \in \mathbf{U} \mid -\rho - 3 \le
\int_0^1 u(s)\,ds \le \rho + 4\}$ holds if and only if $\rho \ge -7/2$. -/
theorem guarantee_prefix_integral_band_nonempty_iff (ρ : ℝ) :
    {u : ↥guaranteeControlSet |
      -ρ - 3 ≤ ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s ∧
        ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s ≤ ρ + 4}.Nonempty ↔
      (-7 / 2 : ℝ) ≤ ρ := by
  refine ⟨fun ⟨_, hlow, hhigh⟩ ↦ by linarith, fun hρ ↦ ?_⟩
  have hc : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨guaranteeConstControl (1 / 2) hc, ?_⟩
  simp only [Set.mem_ofPred_eq, guarantee_integral_zero_one_constControl]
  exact ⟨by linarith, by linarith⟩

/-- Full effective domain $\mathrm{(DOM)}[\langle \alpha_\rho \rangle_{[0, 1]}] = \mathbf{V}$ holds
if and only if $\rho \ge -7/2$. -/
theorem guarantee_effectiveDom_singleProj_alpha_eq_univ_iff (ρ : ℝ) :
    effectiveDom (singleProj (prefixInterval 0 3 1) (guaranteeAlpha ρ)) = Set.univ ↔
      (-7 / 2 : ℝ) ≤ ρ := by
  rw [guarantee_effectiveDom_singleProj_alpha_eq_univ_iff_inter_nonempty,
    ← guarantee_prefix_integral_band_nonempty_iff]
  constructor
  · rintro ⟨ξ, hξ₁, hξ₂⟩
    obtain ⟨u, _, rfl⟩ := mem_restrictFunctions.mp hξ₁
    exact ⟨u, guarantee_domRestrict_mem_inter_restrictFunctions_iff.mp ⟨hξ₁, hξ₂⟩⟩
  · rintro ⟨u, hu⟩
    exact ⟨(prefixInterval 0 3 1).domRestrict u.1,
      guarantee_domRestrict_mem_inter_restrictFunctions_iff.mpr hu⟩

/-- Full effective domain $\mathrm{(DOM)}[\top_{\mathbf{N}(\alpha_\rho)}] = \mathbf{V}$ of the
greatest classical non-anticipative multiselector holds if and only if $\rho \ge -7/2$. -/
theorem guarantee_effectiveDom_sSup_multiselectors_alpha_eq_univ_iff (ρ : ℝ) :
    effectiveDom (sSup (multiselectors (intervalFiltration 0 3) (guaranteeAlpha ρ))) = Set.univ ↔
      (-7 / 2 : ℝ) ≤ ρ := by
  rw [guarantee_sSup_multiselectors_eq_singleProj,
    guarantee_effectiveDom_singleProj_alpha_eq_univ_iff]

/-- Existence of a nonempty-valued classical non-anticipative multiselector of $\alpha_\rho$ holds
if and only if $\rho \ge -7/2$. -/
theorem guarantee_nonemptyMultiselectors_alpha_nonempty_iff (ρ : ℝ) :
    (nonemptyMultiselectors (intervalFiltration 0 3) (guaranteeAlpha ρ)).Nonempty ↔
      (-7 / 2 : ℝ) ≤ ρ := by
  rw [nonemptyMultiselectors_nonempty_iff_effectiveDom_familyProj, familyProj_def,
    guarantee_effectiveDom_sSup_multiselectors_alpha_eq_univ_iff]

/-- The optimal guaranteed value $\bar\rho = -7/2$ is the least $\rho \in \mathbb{R}$ for which the
greatest classical non-anticipative multiselector $\top_{\mathbf{N}(\alpha_\rho)}$ has full
effective domain $\mathbf{V}$. -/
theorem guarantee_isLeast_optimal_rho :
    IsLeast
      {ρ : ℝ |
        effectiveDom (sSup (multiselectors (intervalFiltration 0 3) (guaranteeAlpha ρ))) =
          Set.univ}
      (-7 / 2) :=
  ⟨(guarantee_effectiveDom_sSup_multiselectors_alpha_eq_univ_iff (-7 / 2)).mpr le_rfl,
    fun ρ hρ ↦ (guarantee_effectiveDom_sSup_multiselectors_alpha_eq_univ_iff ρ).mp hρ⟩

/-- The optimal guaranteed value $\bar\rho = -7/2$ is the least $\rho \in \mathbb{R}$ for which
$\langle \alpha_\rho \rangle_{[0, 1]}$ has full effective domain $\mathbf{V}$. -/
theorem guarantee_isLeast_singleProj_rho :
    IsLeast
      {ρ : ℝ | effectiveDom (singleProj (prefixInterval 0 3 1) (guaranteeAlpha ρ)) = Set.univ}
      (-7 / 2) :=
  ⟨(guarantee_effectiveDom_singleProj_alpha_eq_univ_iff (-7 / 2)).mpr le_rfl,
    fun ρ hρ ↦ (guarantee_effectiveDom_singleProj_alpha_eq_univ_iff ρ).mp hρ⟩

/-- The optimal guaranteed value $\bar\rho = -7/2$ is the least $\rho \in \mathbb{R}$ for which
$\alpha_\rho$ admits a nonempty-valued classical non-anticipative multiselector. -/
theorem guarantee_isLeast_nonemptyMultiselectors_rho :
    IsLeast
      {ρ : ℝ | (nonemptyMultiselectors (intervalFiltration 0 3) (guaranteeAlpha ρ)).Nonempty}
      (-7 / 2) :=
  ⟨(guarantee_nonemptyMultiselectors_alpha_nonempty_iff (-7 / 2)).mpr le_rfl,
    fun ρ hρ ↦ (guarantee_nonemptyMultiselectors_alpha_nonempty_iff ρ).mp hρ⟩

end LevelSetAndOptimalValue

/-! ### 5. Explicit optimal non-anticipative strategy at $\bar\rho = -7/2$ -/

section OptimalStrategy

/-- Set $\mathbf{U}_{([0, 1], 0.5)}$ of admissible controls whose integral over $[0, 1]$ equals
$1 / 2$. -/
def guaranteePrefixHalfSet : Set ↥guaranteeControlSet :=
  {u | ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s = 1 / 2}

/-- Definitional unfolding of `guaranteePrefixHalfSet`. -/
theorem guaranteePrefixHalfSet_def :
    guaranteePrefixHalfSet = {u | ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s = 1 / 2} := by rfl

@[simp, grind =] theorem guarantee_mem_prefixHalfSet {u : ↥guaranteeControlSet} :
    u ∈ guaranteePrefixHalfSet ↔ ∫ s in (0 : ℝ)..1, guaranteeExtend u.1 s = 1 / 2 := Iff.rfl

/-- `guaranteePrefixHalfSet` is nonempty, witnessed by the constant control $1 / 2$. -/
theorem guaranteePrefixHalfSet_nonempty : guaranteePrefixHalfSet.Nonempty := by
  have hc : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨guaranteeConstControl (1 / 2) hc, guarantee_integral_zero_one_constControl (1 / 2) hc⟩

/-- Equality $\mathbf{U}_{([0, 1], 0.5)} = \{u \in \mathbf{U} \mid u|_{[0, 1]} \in
\bigcap_{v \in \{v_1, v_2\}} \llparenthesis \alpha_{-7/2}(v) \mid [0, 1] \rrparenthesis\}$. -/
theorem guaranteePrefixHalfSet_eq_inter_restrictFunctions :
    guaranteePrefixHalfSet =
      {u : ↥guaranteeControlSet |
        (prefixInterval 0 3 1).domRestrict u.1 ∈
          restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2) guaranteeV1) ∩
            restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2) guaranteeV2)} := by
  ext u
  rw [guarantee_mem_prefixHalfSet, Set.mem_ofPred_eq,
    guarantee_domRestrict_mem_inter_restrictFunctions_iff]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨hlow, hhigh⟩ ↦ by linarith⟩

private lemma guarantee_domRestrict_mem_optimal_inter_iff {u : ↥guaranteeControlSet} :
    (prefixInterval 0 3 1).domRestrict u.1 ∈
      restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2) guaranteeV1) ∩
        restrictFunctions (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2) guaranteeV2) ↔
      u ∈ guaranteePrefixHalfSet := by
  rw [guaranteePrefixHalfSet_eq_inter_restrictFunctions]; rfl

/-- An admissible control has $\int_1^3 u(s)\,ds = 2$ if and only if $u = 1$ almost everywhere on
$(1, 3]$. -/
theorem guarantee_integral_one_three_eq_two_iff_ae {u : ↥guaranteeControlSet} :
    ∫ s in (1 : ℝ)..3, guaranteeExtend u.1 s = 2 ↔
      ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) 3),
        guaranteeExtend u.1 s = 1 := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) 3)
  have hlt : MeasureTheory.volume (Set.Ioc (1 : ℝ) 3) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top
  have hconst : ∫ s, (1 : ℝ) ∂μ = 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3),
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3), ← hconst]
  exact MeasureTheory.integral_eq_iff_of_ae_le
    (guaranteeExtend_integrableOn u.2.1 u.2.2 (Set.Ioc 1 3))
    (MeasureTheory.integrableOn_const hlt.ne)
    (Filter.Eventually.of_forall fun s ↦ (guaranteeExtend_mem_Icc u.2.2 s).2)

/-- An admissible control has $\int_1^3 u(s)\,ds = -2$ if and only if $u = -1$ almost everywhere on
$(1, 3]$. -/
theorem guarantee_integral_one_three_eq_neg_two_iff_ae {u : ↥guaranteeControlSet} :
    ∫ s in (1 : ℝ)..3, guaranteeExtend u.1 s = -2 ↔
      ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) 3),
        guaranteeExtend u.1 s = -1 := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) 3)
  have hlt : MeasureTheory.volume (Set.Ioc (1 : ℝ) 3) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top
  have hconst : ∫ s, (-1 : ℝ) ∂μ = -2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3),
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3), ← hconst, eq_comm]
  exact (MeasureTheory.integral_eq_iff_of_ae_le (MeasureTheory.integrableOn_const hlt.ne)
    (guaranteeExtend_integrableOn u.2.1 u.2.2 (Set.Ioc 1 3))
    (Filter.Eventually.of_forall fun s ↦ (guaranteeExtend_mem_Icc u.2.2 s).1)).trans
    ⟨Filter.EventuallyEq.symm, Filter.EventuallyEq.symm⟩

/-- Integral characterization of the optimal strategy $\langle \alpha_{-7/2} \rangle_{[0, 1]}(v_1)$:
membership holds if and only if $u \in \mathbf{U}_{([0, 1], 0.5)}$ and $\int_1^3 u(s)\,ds = 2$. -/
theorem guarantee_mem_singleProj_optimal_v1_iff {u : ↥guaranteeControlSet} :
    u ∈ singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) guaranteeV1 ↔
      u ∈ guaranteePrefixHalfSet ∧ ∫ s in (1 : ℝ)..3, guaranteeExtend u.1 s = 2 := by
  rw [guarantee_mem_singleProj_prefix_one_iff, guarantee_domRestrict_mem_optimal_inter_iff,
    guarantee_mem_alpha_v1_iff, guarantee_integral_zero_three_split]
  have hb := guarantee_integral_one_three_bounds u
  refine ⟨fun ⟨halpha, hhalf⟩ ↦ ⟨hhalf, ?_⟩, fun ⟨hhalf, h13⟩ ↦ ⟨Or.inr ?_, hhalf⟩⟩
  · have h01 := guarantee_mem_prefixHalfSet.mp hhalf
    exact halpha.elim (fun h ↦ by linarith [hb.1]) (fun h ↦ by linarith [hb.2])
  · have h01 := guarantee_mem_prefixHalfSet.mp hhalf; linarith

/-- Almost-everywhere characterization of $\langle \alpha_{-7/2} \rangle_{[0, 1]}(v_1)$: membership
holds if and only if $u \in \mathbf{U}_{([0, 1], 0.5)}$ and $u = 1$ almost everywhere on
$(1, 3]$. -/
theorem guarantee_mem_singleProj_optimal_v1_iff_ae {u : ↥guaranteeControlSet} :
    u ∈ singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) guaranteeV1 ↔
      u ∈ guaranteePrefixHalfSet ∧
        ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) 3),
          guaranteeExtend u.1 s = 1 :=
  guarantee_mem_singleProj_optimal_v1_iff.trans
    (and_congr_right' guarantee_integral_one_three_eq_two_iff_ae)

/-- Every control $u \in \mathbf{U}_{([0, 1], 0.5)}$ equal pointwise to $1$ on $(1, 3]$ belongs to
$\langle \alpha_{-7/2} \rangle_{[0, 1]}(v_1)$. -/
theorem guarantee_mem_singleProj_optimal_v1_of_forall {u : ↥guaranteeControlSet}
    (hhalf : u ∈ guaranteePrefixHalfSet)
    (hone : ∀ t : Set.Icc (0 : ℝ) 3, 1 < t.1 → u.1 t = 1) :
    u ∈ singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) guaranteeV1 := by
  rw [guarantee_mem_singleProj_optimal_v1_iff_ae]
  refine ⟨hhalf, (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall fun s hs ↦ ?_)⟩
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [hs.1], hs.2⟩
  rw [guaranteeExtend_of_mem _ hsIcc]; exact hone ⟨s, hsIcc⟩ hs.1

/-- Integral characterization of the optimal strategy $\langle \alpha_{-7/2} \rangle_{[0, 1]}(v_2)$:
membership holds if and only if $u \in \mathbf{U}_{([0, 1], 0.5)}$ and $\int_1^3 u(s)\,ds = -2$. -/
theorem guarantee_mem_singleProj_optimal_v2_iff {u : ↥guaranteeControlSet} :
    u ∈ singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) guaranteeV2 ↔
      u ∈ guaranteePrefixHalfSet ∧ ∫ s in (1 : ℝ)..3, guaranteeExtend u.1 s = -2 := by
  rw [guarantee_mem_singleProj_prefix_one_iff, guarantee_domRestrict_mem_optimal_inter_iff,
    guarantee_mem_alpha_v2_iff, guarantee_integral_zero_three_split]
  have hb := guarantee_integral_one_three_bounds u
  refine ⟨fun ⟨halpha, hhalf⟩ ↦ ⟨hhalf, ?_⟩, fun ⟨hhalf, h13⟩ ↦ ⟨Or.inl ?_, hhalf⟩⟩
  · have h01 := guarantee_mem_prefixHalfSet.mp hhalf
    exact halpha.elim (fun h ↦ by linarith [hb.1]) (fun h ↦ by linarith [hb.2])
  · have h01 := guarantee_mem_prefixHalfSet.mp hhalf; linarith

/-- Almost-everywhere characterization of $\langle \alpha_{-7/2} \rangle_{[0, 1]}(v_2)$: membership
holds if and only if $u \in \mathbf{U}_{([0, 1], 0.5)}$ and $u = -1$ almost everywhere on
$(1, 3]$. -/
theorem guarantee_mem_singleProj_optimal_v2_iff_ae {u : ↥guaranteeControlSet} :
    u ∈ singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) guaranteeV2 ↔
      u ∈ guaranteePrefixHalfSet ∧
        ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) 3),
          guaranteeExtend u.1 s = -1 :=
  guarantee_mem_singleProj_optimal_v2_iff.trans
    (and_congr_right' guarantee_integral_one_three_eq_neg_two_iff_ae)

/-- Every control $u \in \mathbf{U}_{([0, 1], 0.5)}$ equal pointwise to $-1$ on $(1, 3]$ belongs to
$\langle \alpha_{-7/2} \rangle_{[0, 1]}(v_2)$. -/
theorem guarantee_mem_singleProj_optimal_v2_of_forall {u : ↥guaranteeControlSet}
    (hhalf : u ∈ guaranteePrefixHalfSet)
    (hneg : ∀ t : Set.Icc (0 : ℝ) 3, 1 < t.1 → u.1 t = -1) :
    u ∈ singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) guaranteeV2 := by
  rw [guarantee_mem_singleProj_optimal_v2_iff_ae]
  refine ⟨hhalf, (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall fun s hs ↦ ?_)⟩
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [hs.1], hs.2⟩
  rw [guaranteeExtend_of_mem _ hsIcc]; exact hneg ⟨s, hsIcc⟩ hs.1

/-- Every optimal response $u \in \langle \alpha_{-7/2} \rangle_{[0, 1]}(v_1)$ achieves exact
terminal cost $J(u, v_1) = -7/2$. -/
theorem guarantee_cost_of_mem_singleProj_optimal_v1 {u : ↥guaranteeControlSet}
    (hu : u ∈ singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) guaranteeV1) :
    guaranteeCost u guaranteeV1 = -7 / 2 := by
  obtain ⟨hhalf, h13⟩ := guarantee_mem_singleProj_optimal_v1_iff.mp hu
  rw [guaranteeCost_def, guaranteeTrajectory_three_v1, guarantee_integral_zero_three_split,
    guarantee_mem_prefixHalfSet.mp hhalf, h13]; norm_num

/-- Every optimal response $u \in \langle \alpha_{-7/2} \rangle_{[0, 1]}(v_2)$ achieves exact
terminal cost $J(u, v_2) = -7/2$. -/
theorem guarantee_cost_of_mem_singleProj_optimal_v2 {u : ↥guaranteeControlSet}
    (hu : u ∈ singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) guaranteeV2) :
    guaranteeCost u guaranteeV2 = -7 / 2 := by
  obtain ⟨hhalf, h13⟩ := guarantee_mem_singleProj_optimal_v2_iff.mp hu
  rw [guaranteeCost_def, guaranteeTrajectory_three_v2, guarantee_integral_zero_three_split,
    guarantee_mem_prefixHalfSet.mp hhalf, h13]; norm_num

/-- At $\bar\rho = -7/2$, the projection $\langle \alpha_{-7/2} \rangle_{[0, 1]}$ is a
nonempty-valued classical non-anticipative multiselector on the full prefix filtration of
$[0, 3]$. -/
theorem guarantee_optimal_mem_nonemptyMultiselectors :
    singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2)) ∈
      nonemptyMultiselectors (intervalFiltration 0 3) (guaranteeAlpha (-7 / 2)) := by
  have hsup := (isGreatest_multiselectors_sSup (intervalFiltration 0 3)
    (guaranteeAlpha (-7 / 2))).1
  rw [guarantee_sSup_multiselectors_eq_singleProj] at hsup
  obtain ⟨hna, hle⟩ := mem_multiselectors.mp hsup
  exact mem_nonemptyMultiselectors.mpr
    ⟨hna, (guarantee_effectiveDom_singleProj_alpha_eq_univ_iff (-7 / 2)).mpr le_rfl, hle⟩

/-- At $\bar\rho = -7/2$, $\langle \alpha_{-7/2} \rangle_{[0, 1]}$ is the $\sqsubseteq$-greatest
classical non-anticipative multiselector of $\alpha_{-7/2}$. -/
theorem guarantee_optimal_isGreatest_multiselectors :
    IsGreatest (multiselectors (intervalFiltration 0 3) (guaranteeAlpha (-7 / 2)))
      (singleProj (prefixInterval 0 3 1) (guaranteeAlpha (-7 / 2))) := by
  rw [← guarantee_sSup_multiselectors_eq_singleProj]
  exact isGreatest_multiselectors_sSup (intervalFiltration 0 3) (guaranteeAlpha (-7 / 2))

/-- At the optimal guaranteed value $\bar\rho = -7/2$, the step-by-step control procedure
$(\alpha_{-7/2}, \Delta)$ is feasible for every finite partition $\Delta$ of $[0, 3]$. -/
theorem guarantee_optimal_isStepByStepFeasible (Δ : TimePartition 0 3) :
    IsStepByStepFeasible (guaranteeAlpha (-7 / 2)) Δ :=
  IsStepByStepFeasible.of_nonemptyMultiselectors_intervalFiltration Δ
    ⟨_, guarantee_optimal_mem_nonemptyMultiselectors⟩

end OptimalStrategy

end Papers.arxiv_2305_00306

end
