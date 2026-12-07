module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.TargetIntegralEq
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Antiderivative Kernel `F` and Integral Conditions for Matching Pursuit

This file develops the antiderivative kernel
`targetF τ f a = ∫ x in τ..a, f x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z)`
and proves that any `C¹` solution `f` of `integralEqLHS τ f a = targetG β τ a` on `[τ, 1]`
satisfies the exact endpoint condition `\eqref{f-integral-condition-1}` and the two integral
identities corresponding to `\eqref{f-integral-intequality-1}` and
`\eqref{f-integral-intequality-2}` in Klusowski and Siegel (`arXiv:2307.07679v3`), under
standard Lean axioms.

## Main declarations

* Extension for mollification (`Papers.«arxiv-2307.07679»`):
  `mollifExt`, `mollifExt_def`, `mollifExt_of_lt`, `mollifExt_of_mem`, `mollifExt_of_one_le`,
  `mollifExt_nonneg`, `mollifExt_le_of_bdd`, `continuousOn_mollifExt_Ici`,
  `stronglyMeasurable_mollifExt`, `locallyIntegrable_mollifExt`,
  `intervalIntegrable_mollifExt`, `mollifExt_bounds_and_lipschitz`.
* Antiderivative kernel `F` and logarithmic tail (`Papers.«arxiv-2307.07679»`):
  `tailLogIntegral`, `tailLogIntegral_def`, `contDiffOn_tailLogIntegral`,
  `targetF`, `targetF_def`, `targetF_self`, `hasDerivWithinAt_targetF`,
  `targetF_eq_formula`, `targetF_one`.
* Integral identities and parameter bounds (`Papers.«arxiv-2307.07679»`):
  `f_cond1_eval`, `f_cond2_eval`, `f_cond2_explicit_bounds`, `mollifExt_cond2_bound`,
  `exists_targetF_solution`.

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* Line 1054: `mollifExt`.
* `definition-of-int-F` (line 1154) and `F-endpoint-condition` (line 1158): `targetF`,
  `hasDerivWithinAt_targetF`, `targetF_eq_formula`, `targetF_one`.
* `f-integral-condition-1` (line 1065), `f-integral-intequality-1` (line 1071),
  `f-integral-intequality-2` (line 1075), and lines 1161–1209: `f_cond1_eval`, `f_cond2_eval`,
  `f_cond2_explicit_bounds`, `mollifExt_cond2_bound`, `exists_targetF_solution`.
-/

public section

open Filter Topology MeasureTheory Set Metric Asymptotics
open scoped NNReal

namespace Papers.arxiv_2307_07679

/-! ### 1. Zero/Constant Extension `mollifExt` for Mollification -/

/-- Extension of `f : ℝ → ℝ` from `[τ, 1]` to `ℝ` by `0` on `(-∞, τ)` and `f 1` on `(1, ∞)`. -/
noncomputable def mollifExt (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < τ then 0 else if x ≤ 1 then f x else f 1

/-- Definitional equation for `mollifExt`. -/
theorem mollifExt_def (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mollifExt τ f x = if x < τ then 0 else if x ≤ 1 then f x else f 1 := by
  unfold mollifExt; rfl

/-- `mollifExt τ f` vanishes on `(-∞, τ)`. -/
theorem mollifExt_of_lt {τ : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x < τ) :
    mollifExt τ f x = 0 := by
  rw [mollifExt_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `mollifExt τ f` equals `f` on `[τ, 1]`. -/
theorem mollifExt_of_mem {τ : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc τ 1) :
    mollifExt τ f x = f x := by
  rw [mollifExt_def]
  split_ifs with h1 h2
  · exact absurd hx.1 h1.not_ge
  · rfl
  · exact absurd hx.2 h2

/-- For `τ ≤ 1`, `mollifExt τ f` equals `f 1` on `[1, ∞)`. -/
theorem mollifExt_of_one_le {τ : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    mollifExt τ f x = f 1 := by
  rw [mollifExt_def]
  split_ifs with h1 h2
  · exact absurd (hτ1.trans hx) h1.not_ge
  · rw [le_antisymm h2 hx]
  · rfl

/-- Nonnegativity of `mollifExt τ f` from nonnegativity of `f` on `[τ, 1]`. -/
theorem mollifExt_nonneg {τ : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1)
    (hf : ∀ x ∈ Icc τ 1, 0 ≤ f x) (x : ℝ) : 0 ≤ mollifExt τ f x := by
  rcases lt_or_ge x τ with hx | hx
  · rw [mollifExt_of_lt hx]
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [mollifExt_of_mem ⟨hx, hx1⟩]; exact hf x ⟨hx, hx1⟩
    · rw [mollifExt_of_one_le hτ1 hx1.le]; exact hf 1 ⟨hτ1, le_rfl⟩

/-- Global upper bound for `mollifExt τ f` from an upper bound on `[τ, 1]`. -/
theorem mollifExt_le_of_bdd {τ M : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1) (hM0 : 0 ≤ M)
    (hfM : ∀ x ∈ Icc τ 1, f x ≤ M) (x : ℝ) : mollifExt τ f x ≤ M := by
  rcases lt_or_ge x τ with hx | hx
  · rw [mollifExt_of_lt hx]; exact hM0
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [mollifExt_of_mem ⟨hx, hx1⟩]; exact hfM x ⟨hx, hx1⟩
    · rw [mollifExt_of_one_le hτ1 hx1.le]; exact hfM 1 ⟨hτ1, le_rfl⟩

private noncomputable def clampExt (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (min 1 (max τ x))

private theorem clampExt_mem {τ : ℝ} (hτ1 : τ ≤ 1) (x : ℝ) : min 1 (max τ x) ∈ Icc τ 1 :=
  ⟨le_min hτ1 (le_max_left τ x), min_le_left 1 _⟩

private theorem clampExt_of_mem {τ : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc τ 1) :
    clampExt τ f x = f x := by
  dsimp [clampExt]; rw [max_eq_right hx.1, min_eq_right hx.2]

private theorem clampExt_of_one_le {τ : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    clampExt τ f x = f 1 := by
  dsimp [clampExt]; rw [max_eq_right (hτ1.trans hx), min_eq_left hx]

private theorem mollifExt_eq_indicator_clampExt {τ : ℝ} (hτ1 : τ ≤ 1) (f : ℝ → ℝ) :
    mollifExt τ f = (Ici τ).indicator (clampExt τ f) := by
  ext x
  by_cases hx : τ ≤ x
  · rw [indicator_of_mem hx]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [mollifExt_of_mem ⟨hx, hx1⟩, clampExt_of_mem ⟨hx, hx1⟩]
    · rw [mollifExt_of_one_le hτ1 hx1.le, clampExt_of_one_le hτ1 hx1.le]
  · rw [indicator_of_notMem hx, mollifExt_of_lt (lt_of_not_ge hx)]

private theorem continuous_clampExt {τ : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1)
    (hf : ContinuousOn f (Icc τ 1)) : Continuous (clampExt τ f) :=
  hf.comp_continuous (continuous_const.min (continuous_const.max continuous_id))
    (clampExt_mem hτ1)

/-- `mollifExt τ f` is continuous on `[τ, ∞)` when `τ ≤ 1` and `f` is continuous on `[τ, 1]`. -/
theorem continuousOn_mollifExt_Ici {τ : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1)
    (hf : ContinuousOn f (Icc τ 1)) : ContinuousOn (mollifExt τ f) (Ici τ) := by
  refine (continuous_clampExt hτ1 hf).continuousOn.congr fun x hx ↦ ?_
  rw [mollifExt_eq_indicator_clampExt hτ1, indicator_of_mem hx]

/-- `mollifExt τ f` is `StronglyMeasurable` on `ℝ` when `τ ≤ 1` and `f` is continuous on
`[τ, 1]`. -/
theorem stronglyMeasurable_mollifExt {τ : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1)
    (hf : ContinuousOn f (Icc τ 1)) : StronglyMeasurable (mollifExt τ f) := by
  rw [mollifExt_eq_indicator_clampExt hτ1]
  exact (continuous_clampExt hτ1 hf).stronglyMeasurable.indicator measurableSet_Ici

/-- `mollifExt τ f` is locally integrable on `ℝ` when `τ ≤ 1` and `f` is continuous on `[τ, 1]`. -/
theorem locallyIntegrable_mollifExt {τ : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1)
    (hf : ContinuousOn f (Icc τ 1)) : LocallyIntegrable (mollifExt τ f) volume := by
  rw [mollifExt_eq_indicator_clampExt hτ1]
  exact (continuous_clampExt hτ1 hf).locallyIntegrable.indicator measurableSet_Ici

/-- `mollifExt τ f` is interval integrable on any `[a, b]` when `τ ≤ 1` and `f` is continuous on
`[τ, 1]`. -/
theorem intervalIntegrable_mollifExt {τ : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1)
    (hf : ContinuousOn f (Icc τ 1)) (a b : ℝ) : IntervalIntegrable (mollifExt τ f) volume a b := by
  have hint : IntegrableOn (mollifExt τ f) (uIcc a b) volume :=
    (locallyIntegrable_mollifExt hτ1 hf).integrableOn_isCompact isCompact_uIcc
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hint
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint
  · rw [uIcc_of_ge hba] at hint
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr hint).symm

/-- Uniform nonnegativity, upper bound, and Lipschitz constant on `[τ, ∞)` for `mollifExt τ f`
when `f` is `C¹` and nonnegative on `[τ, 1]`. -/
theorem mollifExt_bounds_and_lipschitz {τ : ℝ} (hτ1 : τ < 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc τ 1)) (hf0 : ∀ x ∈ Icc τ 1, 0 ≤ f x) :
    ∃ L : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
      (∀ x : ℝ, 0 ≤ mollifExt τ f x ∧ mollifExt τ f x ≤ M) ∧
      LipschitzOnWith L (mollifExt τ f) (Ici τ) := by
  obtain ⟨hf_diff, hfd_cont⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hτ1)).mp hf
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ1.le) hf.continuousOn.norm
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ1.le) hfd_cont.norm
  let M : ℝ := ‖f x₀‖
  let L : ℝ≥0 := ‖derivWithin f (Icc τ 1) x₁‖₊
  have hM0 : 0 ≤ M := norm_nonneg _
  have hf_lip : LipschitzOnWith L f (Icc τ 1) :=
    (convex_Icc τ 1).lipschitzOnWith_of_nnNorm_derivWithin_le hf_diff
      fun x hx ↦ isMaxOn_iff.mp hx₁ x hx
  have hfM : ∀ x ∈ Icc τ 1, f x ≤ M := fun x hx ↦
    (le_abs_self (f x)).trans (by simpa [M, Real.norm_eq_abs] using isMaxOn_iff.mp hx₀ x hx)
  refine ⟨L, M, hM0, fun x ↦ ⟨mollifExt_nonneg hτ1.le hf0 x,
    mollifExt_le_of_bdd hτ1.le hM0 hfM x⟩, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hclamp : ∀ z ∈ Ici τ, mollifExt τ f z = f (min 1 z) := fun z hz ↦ by
    rcases le_or_gt z 1 with hz1 | hz1
    · rw [min_eq_right hz1, mollifExt_of_mem ⟨hz, hz1⟩]
    · rw [min_eq_left hz1.le, mollifExt_of_one_le hτ1.le hz1.le]
  rw [hclamp x hx, hclamp y hy]
  have hmin_mem : ∀ z ∈ Ici τ, min 1 z ∈ Icc τ 1 := fun z hz ↦ ⟨le_min hτ1.le hz, min_le_left 1 z⟩
  have hmin_lip : dist (min 1 x) (min 1 y) ≤ dist x y := by
    simp only [Real.dist_eq, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  exact (hf_lip.dist_le_mul _ (hmin_mem x hx) _ (hmin_mem y hy)).trans
    (mul_le_mul_of_nonneg_left hmin_lip L.coe_nonneg)

/-! ### 2. Logarithmic Tail Integral and Antiderivative Kernel `F` -/

/-- Logarithmic tail integral `P(u) = ∫_{u..1} mollifExt τ f z / z dz`. -/
noncomputable def tailLogIntegral (τ : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ z in u..1, mollifExt τ f z / z

/-- Definitional equation for `tailLogIntegral`. -/
theorem tailLogIntegral_def (τ : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    tailLogIntegral τ f u = ∫ z in u..1, mollifExt τ f z / z := by
  unfold tailLogIntegral; rfl

/-- `tailLogIntegral τ f` equals `∫ z in u..1, f z / z` whenever `u ∈ [τ, 1]`. -/
theorem tailLogIntegral_eq_on_Icc (τ : ℝ) (f : ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc τ 1) :
    tailLogIntegral τ f u = ∫ z in u..1, f z / z := by
  rw [tailLogIntegral_def]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hu.2] at hz
  rw [mollifExt_of_mem ⟨hu.1.trans hz.1, hz.2⟩]

private noncomputable def tailLogClamp (τ : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ z in u..1, clampExt τ f z / z

private theorem tailLogClamp_eq_on_Ici {τ : ℝ} (hτ1 : τ ≤ 1) (f : ℝ → ℝ) {u : ℝ} (hu : τ ≤ u) :
    tailLogClamp τ f u = tailLogIntegral τ f u := by
  rw [tailLogIntegral_def]; dsimp [tailLogClamp]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [uIcc_of_le hu1] at hz
    rw [mollifExt_eq_indicator_clampExt hτ1, indicator_of_mem (hu.trans hz.1)]
  · rw [uIcc_of_ge hu1.le] at hz
    rw [mollifExt_eq_indicator_clampExt hτ1, indicator_of_mem (hτ1.trans hz.1)]

private theorem hasDerivAt_tailLogClamp {τ : ℝ} (hτ1 : τ ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (tailLogClamp τ f) (-clampExt τ f u / u) u := by
  have hcont : ContinuousOn (fun z ↦ clampExt τ f z / z) (Ioi 0) :=
    (continuous_clampExt hτ1 hf).continuousOn.div continuousOn_id
      fun z hz ↦ (mem_Ioi.mp hz).ne'
  have hint : IntervalIntegrable (fun z ↦ clampExt τ f z / z) volume u 1 := by
    refine (hcont.mono ?_).intervalIntegrable
    rcases le_total u 1 with hu1 | hu1
    · rw [uIcc_of_le hu1]; exact fun z hz ↦ lt_of_lt_of_le hu hz.1
    · rw [uIcc_of_ge hu1]; exact fun z hz ↦ lt_of_lt_of_le zero_lt_one hz.1
  have hd := intervalIntegral.integral_hasDerivAt_left hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hu))
  change HasDerivAt (tailLogClamp τ f) (-(clampExt τ f u / u)) u at hd
  simpa [neg_div] using hd

/-- On `[τ, ∞)`, `tailLogIntegral τ f` is `C¹` with within-derivative `-mollifExt τ f u / u`. -/
theorem contDiffOn_tailLogIntegral {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) :
    ContDiffOn ℝ 1 (tailLogIntegral τ f) (Ici τ) ∧
      ∀ u ∈ Ici τ, HasDerivWithinAt (tailLogIntegral τ f) (-mollifExt τ f u / u) (Ici τ) u := by
  have hd_within : ∀ u ∈ Ici τ,
      HasDerivWithinAt (tailLogIntegral τ f) (-mollifExt τ f u / u) (Ici τ) u := fun u hu ↦ by
    have hd :=
      (hasDerivAt_tailLogClamp hτ1 hf (lt_of_lt_of_le hτ0 hu)).hasDerivWithinAt (s := Ici τ)
    refine hd.congr (fun z hz ↦ (tailLogClamp_eq_on_Ici hτ1 f hz).symm)
      (tailLogClamp_eq_on_Ici hτ1 f hu).symm |>.congr_deriv ?_
    rw [mollifExt_eq_indicator_clampExt hτ1, indicator_of_mem hu]
  refine ⟨?_, hd_within⟩
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici τ)]
  refine ⟨fun u hu ↦ (hd_within u hu).differentiableWithinAt, ?_⟩
  have hcont_deriv : ContinuousOn (fun u ↦ -mollifExt τ f u / u) (Ici τ) :=
    (continuousOn_mollifExt_Ici hτ1 hf).neg.div continuousOn_id
      fun u hu ↦ (lt_of_lt_of_le hτ0 hu).ne'
  exact hcont_deriv.congr fun u hu ↦
    (hd_within u hu).derivWithin (uniqueDiffOn_Ici τ u hu)

/-- Antiderivative kernel `F(a) = ∫_{x ∈ τ..a} f(x) (1 + ∫_{z ∈ (a⁻¹ x)..1} f(z) / z dz) dx`. -/
noncomputable def targetF (τ : ℝ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in τ..a, f x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z)

/-- Definitional equation for `targetF`. -/
theorem targetF_def (τ : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    targetF τ f a = ∫ x in τ..a, f x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z) := by
  unfold targetF; rfl

/-- `targetF τ f τ = 0`. -/
@[simp]
theorem targetF_self (τ : ℝ) (f : ℝ → ℝ) : targetF τ f τ = 0 := by
  rw [targetF_def, intervalIntegral.integral_same]

private noncomputable def targetFClamp (τ : ℝ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in τ..a, clampExt τ f x * (1 + tailLogClamp τ f (a⁻¹ * x))

private theorem targetFClamp_eq_on_Icc {τ : ℝ} (hτ0 : 0 < τ) {f : ℝ → ℝ} {a : ℝ}
    (ha : a ∈ Icc τ 1) : targetFClamp τ f a = targetF τ f a := by
  have hτ1 : τ ≤ 1 := ha.1.trans ha.2
  rw [targetF_def]; dsimp [targetFClamp]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le ha.1] at hx
  obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
  rw [clampExt_of_mem hx1, tailLogClamp_eq_on_Ici hτ1 f hax1.1,
    tailLogIntegral_eq_on_Icc τ f hax1]

private theorem hasDerivAt_targetFClamp {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) {a₀ : ℝ} (ha₀ : a₀ ∈ Icc τ 1) :
    HasDerivAt (targetFClamp τ f) (integralEqLHS τ f a₀) a₀ := by
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le hτ0 ha₀.1
  have hcf : Continuous (clampExt τ f) := continuous_clampExt hτ1.le hf
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ1.le) hf.norm
  let M : ℝ := ‖f x₀‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ y : ℝ, |clampExt τ f y| ≤ M := fun y ↦ by
    dsimp [clampExt]
    simpa [M, Real.norm_eq_abs] using isMaxOn_iff.mp hx₀ _ (clampExt_mem hτ1.le y)
  have hP_deriv : ∀ u > 0, HasDerivAt (tailLogClamp τ f) (-clampExt τ f u / u) u := fun u hu ↦
    hasDerivAt_tailLogClamp hτ1.le hf hu
  have hP_cont : ContinuousOn (tailLogClamp τ f) (Ioi 0) := fun u hu ↦
    (hP_deriv u hu).continuousAt.continuousWithinAt
  let H : ℝ → ℝ → ℝ := fun a x ↦ clampExt τ f x * (1 + tailLogClamp τ f (a⁻¹ * x))
  let H' : ℝ → ℝ → ℝ := fun a x ↦ a⁻¹ * clampExt τ f x * clampExt τ f (a⁻¹ * x)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Ioi 0 ×ˢ Ioi 0) :=
    (hcf.comp continuous_snd).continuousOn.mul (continuousOn_const.add
      (hP_cont.comp ((continuousOn_fst.inv₀ fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦
        hp.1.ne').mul continuousOn_snd) fun p hp ↦ mul_pos (inv_pos.mpr hp.1) hp.2))
  have hH_int : ∀ a > 0, ∀ p q : ℝ, 0 < p → 0 < q →
      IntervalIntegrable (H a) volume p q := fun a ha p q hp hq ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    refine hH_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ha, ?_⟩
    exact lt_of_lt_of_le (lt_min hp hq) hx.1
  let I₁ : ℝ → ℝ := fun a ↦ ∫ x in τ..a₀, H a x
  let I₂ : ℝ → ℝ := fun a ↦ ∫ x in a₀..a, H a x
  have hsplit : targetFClamp τ f =ᶠ[𝓝 a₀] fun a ↦ I₁ a + I₂ a := by
    filter_upwards [Ioi_mem_nhds ha₀_pos] with a ha
    change ∫ x in τ..a, H a x = (∫ x in τ..a₀, H a x) + ∫ x in a₀..a, H a x
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hH_int a ha τ a₀ hτ0 ha₀_pos) (hH_int a ha a₀ a ha₀_pos ha)).symm
  have hI₁ : HasDerivAt I₁ (a₀⁻¹ * ∫ x in τ..a₀, f x * f (a₀⁻¹ * x)) a₀ := by
    let μ : Measure ℝ := volume.restrict (Ioc τ a₀)
    have hI₁_eq : I₁ = fun a ↦ ∫ x, H a x ∂μ := by
      ext a; exact intervalIntegral.integral_of_le ha₀.1
    let s : Set ℝ := Ioo (a₀ / 2) (3 * a₀ / 2)
    have hs : s ∈ 𝓝 a₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hF_meas : ∀ᶠ a in 𝓝 a₀, AEStronglyMeasurable (H a) μ := by
      filter_upwards [Ioi_mem_nhds ha₀_pos] with a ha
      exact ((hH_int a ha τ a₀ hτ0 ha₀_pos).1).aestronglyMeasurable
    have hF_int : Integrable (H a₀) μ := (hH_int a₀ ha₀_pos τ a₀ hτ0 ha₀_pos).1
    have hF'_meas : AEStronglyMeasurable (H' a₀) μ :=
      ((continuous_const.mul hcf).mul
        (hcf.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    let B : ℝ := (2 / a₀) * M ^ 2
    have h_bound : ∀ᵐ x ∂μ, ∀ a ∈ s, ‖H' a x‖ ≤ B := by
      filter_upwards with x a ha
      have ha_lb : a₀ / 2 < a := ha.1
      have ha_pos : 0 < a := by linarith
      rw [Real.norm_eq_abs, show H' a x = a⁻¹ * clampExt τ f x * clampExt τ f (a⁻¹ * x) by rfl,
        abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
      calc a⁻¹ * |clampExt τ f x| * |clampExt τ f (a⁻¹ * x)|
          ≤ (a₀ / 2)⁻¹ * M * M :=
            mul_le_mul (mul_le_mul (inv_anti₀ (half_pos ha₀_pos) ha_lb.le) (hM x)
              (abs_nonneg _) (by positivity)) (hM _) (abs_nonneg _) (by positivity)
        _ = B := by dsimp [B]; field_simp [ha₀_pos.ne']
    have h_bound_int : Integrable (fun _ : ℝ ↦ B) μ :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h_diff : ∀ᵐ x ∂μ, ∀ a ∈ s, HasDerivAt (fun a ↦ H a x) (H' a x) a := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx a ha ↦ ?_
      have hx0 : 0 < x := lt_of_lt_of_le hτ0 hx.1.le
      have ha_pos : 0 < a := by linarith [ha.1]
      have harg := (hasDerivAt_inv ha_pos.ne').mul_const x
      have hcomp := (hP_deriv (a⁻¹ * x) (mul_pos (inv_pos.mpr ha_pos) hx0)).comp a harg
      refine ((hcomp.const_add 1).const_mul (clampExt τ f x)).congr_deriv ?_
      dsimp [H']; field_simp [ha_pos.ne', hx0.ne']
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound h_bound_int h_diff).2
    rw [← hI₁_eq] at hdom
    refine hdom.congr_deriv ?_
    rw [← intervalIntegral.integral_of_le ha₀.1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha₀.1] at hx
    obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 ha₀ hx
    dsimp [H']; rw [clampExt_of_mem hx1, clampExt_of_mem hax1]; ring
  have hI₂ : HasDerivAt I₂ (f a₀) a₀ := by
    have hHa₀ : H a₀ a₀ = f a₀ := by
      dsimp [H]
      rw [clampExt_of_mem ha₀, inv_mul_cancel₀ ha₀_pos.ne']
      simp [tailLogClamp]
    rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
    intro ε hε
    have hcat : ContinuousAt (fun p : ℝ × ℝ ↦ H p.1 p.2) (a₀, a₀) :=
      hH_cont.continuousAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha₀_pos, ha₀_pos⟩)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcat ε hε
    filter_upwards [Metric.ball_mem_nhds a₀ (lt_min hδ0 (half_pos ha₀_pos))] with a ha
    have had : dist a a₀ < δ := lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_left _ _)
    have ha_half : |a - a₀| < a₀ / 2 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_right _ _)
    have ha_pos : 0 < a := by linarith [(abs_lt.mp ha_half).1]
    have hconst : (a - a₀) * f a₀ = ∫ _x in a₀..a, f a₀ := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hint_diff : I₂ a - I₂ a₀ - (a - a₀) • f a₀ = ∫ x in a₀..a, (H a x - f a₀) := by
      dsimp [I₂]
      rw [intervalIntegral.integral_same, sub_zero, hconst,
        ← intervalIntegral.integral_sub (hH_int a ha_pos a₀ a ha₀_pos ha_pos)
          intervalIntegrable_const]
    rw [hint_diff]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun x hx ↦ ?_).trans_eq
      (by rw [Real.norm_eq_abs])
    rw [uIoc, mem_Ioc] at hx
    have hle : |x - a₀| ≤ |a - a₀| := by
      rcases le_total a₀ a with hle_a | hle_a
      · rw [min_eq_left hle_a, max_eq_right hle_a] at hx
        rw [abs_of_pos (sub_pos.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hle_a)]
        linarith [hx.2]
      · rw [min_eq_right hle_a, max_eq_left hle_a] at hx
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hle_a)]
        linarith [hx.1]
    have hxd : dist x a₀ < δ := by
      rw [Real.dist_eq]
      exact hle.trans_lt (by simpa [Real.dist_eq] using had)
    have hval := @hδ (a, x) (by simpa [Prod.dist_eq] using max_lt had hxd)
    rw [Real.dist_eq, hHa₀] at hval
    exact hval.le
  refine ((hI₁.add hI₂).congr_of_eventuallyEq hsplit).congr_deriv ?_
  rw [integralEqLHS_def, add_comm]

/-- On `[τ, 1]`, `targetF τ f` has within-derivative `integralEqLHS τ f a` at every `a ∈ [τ, 1]`. -/
theorem hasDerivWithinAt_targetF {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) {a : ℝ} (ha : a ∈ Icc τ 1) :
    HasDerivWithinAt (targetF τ f) (integralEqLHS τ f a) (Icc τ 1) a :=
  ((hasDerivAt_targetFClamp hτ0 hτ1 hf ha).hasDerivWithinAt (s := Icc τ 1)).congr
    (fun _ hx ↦ (targetFClamp_eq_on_Icc hτ0 hx).symm)
    (targetFClamp_eq_on_Icc hτ0 ha).symm

/-! ### 3. Explicit Formula for `targetF`, Integral Identities, and Uniform Bounds -/

/-- Exact formula `\eqref{form-of-F}`: if `integralEqLHS τ f a = targetG β τ a` on `[τ, 1]`, then
`targetF τ f a = (cParam β τ / β) * (τ ^ (-β) * a ^ β - 1)` for all `a ∈ [τ, 1]`. -/
theorem targetF_eq_formula {β τ : ℝ} (hβ0 : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ 1))
    (hf_eq : ∀ a ∈ Icc τ 1, integralEqLHS τ f a = targetG β τ a) :
    ∀ a ∈ Icc τ 1, targetF τ f a = (cParam β τ / β) * (τ ^ (-β) * a ^ β - 1) := by
  intro a ha
  let F₀ : ℝ → ℝ := fun x ↦ (cParam β τ / β) * (τ ^ (-β) * x ^ β - 1)
  have hF₀_tau : F₀ τ = 0 := by
    dsimp [F₀]
    rw [← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero, sub_self, mul_zero]
  have hF₀_deriv : ∀ x ∈ uIcc τ a, HasDerivAt F₀ (targetG β τ x) x := fun x hx ↦ by
    rw [uIcc_of_le ha.1] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hτ0 hx.1
    refine (((((Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := β)).const_mul (τ ^ (-β))).sub
      (hasDerivAt_const x (1 : ℝ)))).const_mul (cParam β τ / β)).congr_deriv ?_
    rw [targetG_def]; field_simp [hβ0.ne']; ring
  have hG_cont : ContinuousOn (targetG β τ) (uIcc τ a) := by
    rw [uIcc_of_le ha.1]
    have hG_c : ContinuousOn (fun x : ℝ ↦ cParam β τ * τ ^ (-β) * x ^ (β - 1)) (Icc τ a) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Icc τ a) ↦
          Or.inl (lt_of_lt_of_le hτ0 hx.1).ne')
    exact hG_c.congr fun x _ ↦ targetG_def β τ x
  have hint_F₀ : ∫ x in τ..a, targetG β τ x = F₀ a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₀_deriv hG_cont.intervalIntegrable,
      hF₀_tau, sub_zero]
  have hF_cont : ContinuousOn (targetF τ f) (Icc τ a) := fun x hx ↦ by
    have hd : HasDerivWithinAt (targetF τ f) (integralEqLHS τ f x) (Icc τ a) x :=
      (hasDerivWithinAt_targetF hτ0 hτ1 hf ⟨hx.1, hx.2.trans ha.2⟩).mono
        (Icc_subset_Icc_right ha.2)
    exact hd.continuousWithinAt
  have hF_deriv : ∀ x ∈ Ioo τ a, HasDerivAt (targetF τ f) (targetG β τ x) x := fun x hx ↦ by
    have hx1 : x ∈ Icc τ 1 := ⟨hx.1.le, hx.2.le.trans ha.2⟩
    have hd := (hasDerivWithinAt_targetF hτ0 hτ1 hf hx1).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ha.2))
    rwa [hf_eq x hx1] at hd
  have hint_F : ∫ x in τ..a, targetG β τ x = targetF τ f a := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1 hF_cont hF_deriv
      hG_cont.intervalIntegrable
    rwa [targetF_self, sub_zero] at h
  exact hint_F.symm.trans hint_F₀

/-- Endpoint condition `\eqref{F-endpoint-condition}` / `\eqref{f-integral-condition-1}`:
`targetF τ f 1 = β / (1 - 2 * β)`. -/
theorem targetF_one {β τ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ 1))
    (hf_eq : ∀ a ∈ Icc τ 1, integralEqLHS τ f a = targetG β τ a) :
    targetF τ f 1 = β / (1 - 2 * β) := by
  have h12β : 1 - 2 * β ≠ 0 := by linarith
  rw [targetF_eq_formula hβ0 hτ0 hτ1 hf hf_eq 1 ⟨hτ1.le, le_rfl⟩, Real.one_rpow, mul_one,
    cParam_def]
  have hden0 : τ ^ (-β) - 1 ≠ 0 := by
    rw [Real.rpow_neg hτ0.le]
    have h1lt : 1 < (τ ^ β)⁻¹ :=
      (one_lt_inv₀ (Real.rpow_pos_of_pos hτ0 β)).mpr (Real.rpow_lt_one hτ0.le hτ1 hβ0)
    linarith
  field_simp [hβ0.ne', h12β, hden0]

/-- Exact evaluation of `\eqref{f-integral-intequality-1}`: for every `a ∈ [τ, 1]`, the
left-hand expression equals `cParam β τ`. -/
theorem f_cond1_eval {β τ : ℝ} (hβ0 : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc τ 1))
    (hf_eq : ∀ a ∈ Icc τ 1, integralEqLHS τ f a = targetG β τ a) :
    ∀ a ∈ Icc τ 1,
      f τ * τ * (1 + ∫ z in (a⁻¹ * τ)..1, f z / z) +
        ∫ x in τ..a, (derivWithin f (Icc τ 1) x * x - (β - 1) * f x) *
          (1 + ∫ z in (a⁻¹ * x)..1, f z / z) = cParam β τ := by
  intro a ha
  have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
  have hF_form : targetF τ f a = (cParam β τ / β) * (τ ^ (-β) * a ^ β - 1) :=
    targetF_eq_formula hβ0 hτ0 hτ1 hf.continuousOn hf_eq a ha
  have halg : a * targetG β τ a - β * targetF τ f a = cParam β τ := by
    rw [hF_form, targetG_def,
      show a * (cParam β τ * τ ^ (-β) * a ^ (β - 1)) = cParam β τ * τ ^ (-β) * (a * a ^ (β - 1))
        by ring,
      ← Real.rpow_one_add' ha0.le (by linarith : 1 + (β - 1) ≠ 0),
      show 1 + (β - 1) = β by ring]
    field_simp [hβ0.ne']; ring
  rcases eq_or_lt_of_le ha.1 with rfl | hτa
  · simp only [inv_mul_cancel₀ hτ0.ne', intervalIntegral.integral_same, add_zero, mul_one]
    have hlhs : integralEqLHS τ f τ = f τ := by
      rw [integralEqLHS_def, intervalIntegral.integral_same, mul_zero, add_zero]
    have hτ_eq := hlhs.symm.trans (hf_eq τ ⟨le_rfl, hτ1.le⟩)
    have hFτ : targetF τ f τ = 0 := targetF_self τ f
    have halg' : τ * f τ - β * 0 = cParam β τ := by rw [hτ_eq, ← hFτ]; exact halg
    linarith
  · obtain ⟨hf_diff, hfd_cont⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hτ1)).mp hf
    let v : ℝ → ℝ := fun x ↦ x * (1 + tailLogClamp τ f (a⁻¹ * x))
    let v' : ℝ → ℝ := fun x ↦ 1 + (∫ z in (a⁻¹ * x)..1, f z / z) - f (a⁻¹ * x)
    have hv_deriv : ∀ x ∈ uIcc τ a, HasDerivWithinAt v (v' x) (uIcc τ a) x := fun x hx ↦ by
      rw [uIcc_of_le ha.1] at hx
      obtain ⟨_, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
      have hx0 : 0 < x := lt_of_lt_of_le hτ0 hx.1
      have harg : HasDerivAt (fun x ↦ a⁻¹ * x) a⁻¹ x := by
        simpa using (hasDerivAt_id x).const_mul a⁻¹
      have hP := (hasDerivAt_tailLogClamp hτ1.le hf.continuousOn
        (mul_pos (inv_pos.mpr ha0) hx0)).comp x harg
      have hv_at : HasDerivAt v (1 * (1 + tailLogClamp τ f (a⁻¹ * x)) +
          x * ((-clampExt τ f (a⁻¹ * x) / (a⁻¹ * x)) * a⁻¹)) x :=
        (hasDerivAt_id x).mul (hP.const_add 1)
      refine hv_at.hasDerivWithinAt.congr_deriv ?_
      rw [clampExt_of_mem hax1, tailLogClamp_eq_on_Ici hτ1.le f hax1.1,
        tailLogIntegral_eq_on_Icc τ f hax1]
      dsimp [v']; field_simp [ha0.ne', hx0.ne']; ring
    have hu_deriv : ∀ x ∈ uIcc τ a,
        HasDerivWithinAt f (derivWithin f (Icc τ 1) x) (uIcc τ a) x := fun x hx ↦ by
      rw [uIcc_of_le ha.1] at hx ⊢
      exact (hf_diff x ⟨hx.1, hx.2.trans ha.2⟩).hasDerivWithinAt.mono (Icc_subset_Icc_right ha.2)
    have hu'_int : IntervalIntegrable (derivWithin f (Icc τ 1)) volume τ a :=
      (uIcc_of_le ha.1 ▸ hfd_cont.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable
    have hv'_cont : ContinuousOn v' (uIcc τ a) := by
      rw [uIcc_of_le ha.1]
      have hcont_tail : ContinuousOn (fun x ↦ tailLogClamp τ f (a⁻¹ * x)) (Icc τ a) :=
        fun x hx ↦
          (hasDerivAt_tailLogClamp hτ1.le hf.continuousOn
            (mul_pos (inv_pos.mpr ha0)
              (lt_of_lt_of_le hτ0 hx.1))).continuousAt.comp_continuousWithinAt
            (continuous_const.mul continuous_id).continuousWithinAt
      have hv'_eq : ContinuousOn (fun x ↦ 1 + tailLogClamp τ f (a⁻¹ * x) -
          clampExt τ f (a⁻¹ * x)) (Icc τ a) :=
        (continuousOn_const.add hcont_tail).sub
          ((continuous_clampExt hτ1.le hf.continuousOn).comp
            (continuous_const.mul continuous_id)).continuousOn
      refine hv'_eq.congr fun x hx ↦ ?_
      obtain ⟨_, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
      dsimp [v']
      rw [clampExt_of_mem hax1, tailLogClamp_eq_on_Ici hτ1.le f hax1.1,
        tailLogIntegral_eq_on_Icc τ f hax1]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      hu_deriv hv_deriv hu'_int hv'_cont.intervalIntegrable
    have hv_eq_int : ∀ x ∈ uIcc τ a, v x = x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z) := fun x hx ↦ by
      rw [uIcc_of_le ha.1] at hx
      obtain ⟨_, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
      dsimp [v]
      rw [tailLogClamp_eq_on_Ici hτ1.le f hax1.1, tailLogIntegral_eq_on_Icc τ f hax1]
    have hv_a : v a = a := by
      dsimp [v]; rw [inv_mul_cancel₀ ha0.ne']; simp [tailLogClamp]
    have hv_tau : v τ = τ * (1 + ∫ z in (a⁻¹ * τ)..1, f z / z) :=
      hv_eq_int τ left_mem_uIcc
    have hprod_int : ∀ g : ℝ → ℝ, ContinuousOn g (Icc τ a) →
        IntervalIntegrable (fun x ↦ g x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z)) volume τ a :=
      fun g hg ↦ by
        have htail_c : ContinuousOn (fun x ↦ 1 + ∫ z in (a⁻¹ * x)..1, f z / z) (Icc τ a) := by
          have hcl : ContinuousOn (fun x ↦ 1 + tailLogClamp τ f (a⁻¹ * x)) (Icc τ a) :=
            continuousOn_const.add fun x hx ↦
              (hasDerivAt_tailLogClamp hτ1.le hf.continuousOn
                (mul_pos (inv_pos.mpr ha0)
                  (lt_of_lt_of_le hτ0 hx.1))).continuousAt.comp_continuousWithinAt
                (continuous_const.mul continuous_id).continuousWithinAt
          refine hcl.congr fun x hx ↦ ?_
          obtain ⟨_, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
          dsimp only
          rw [tailLogClamp_eq_on_Ici hτ1.le f hax1.1, tailLogIntegral_eq_on_Icc τ f hax1]
        exact (uIcc_of_le ha.1 ▸ hg.mul htail_c).intervalIntegrable
    have h1 : ∫ x in τ..a, derivWithin f (Icc τ 1) x * v x =
        ∫ x in τ..a, derivWithin f (Icc τ 1) x * x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [hv_eq_int x hx]; ring
    have h2 : ∫ x in τ..a, f x * v' x =
        targetF τ f a - ∫ x in τ..a, f x * f (a⁻¹ * x) := by
      have hf_scaled : IntervalIntegrable (fun x ↦ f x * f (a⁻¹ * x)) volume τ a := by
        refine (uIcc_of_le ha.1 ▸ ((hf.continuousOn.mono (Icc_subset_Icc_right ha.2)).mul
          (hf.continuousOn.comp (continuousOn_const.mul continuousOn_id)
            fun x hx ↦ (mem_Icc_of_scaled hτ0 ha hx).2))).intervalIntegrable
      have hcongr : ∫ x in τ..a, f x * v' x =
          ∫ x in τ..a, (f x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z) - f x * f (a⁻¹ * x)) :=
        intervalIntegral.integral_congr fun x _ ↦ by dsimp [v']; ring
      rw [hcongr, intervalIntegral.integral_sub
        (hprod_int f (hf.continuousOn.mono (Icc_subset_Icc_right ha.2))) hf_scaled, targetF_def]
    have h3 : ∫ x in τ..a, (derivWithin f (Icc τ 1) x * x - (β - 1) * f x) *
          (1 + ∫ z in (a⁻¹ * x)..1, f z / z) =
        (∫ x in τ..a, derivWithin f (Icc τ 1) x * x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z)) -
          (β - 1) * targetF τ f a := by
      have hsub_eq : (fun x ↦ (derivWithin f (Icc τ 1) x * x - (β - 1) * f x) *
            (1 + ∫ z in (a⁻¹ * x)..1, f z / z)) =
          fun x ↦ derivWithin f (Icc τ 1) x * x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z) -
            ((β - 1) * (f x * (1 + ∫ z in (a⁻¹ * x)..1, f z / z))) := by ext x; ring
      rw [hsub_eq, intervalIntegral.integral_sub
        (hprod_int (fun x ↦ derivWithin f (Icc τ 1) x * x)
          ((hfd_cont.mono (Icc_subset_Icc_right ha.2)).mul continuousOn_id))
        ((hprod_int f (hf.continuousOn.mono (Icc_subset_Icc_right ha.2))).const_mul (β - 1)),
        intervalIntegral.integral_const_mul, targetF_def]
    have hlhs_eq := hf_eq a ha
    rw [integralEqLHS_def] at hlhs_eq
    have hconv_eq : ∫ x in τ..a, f x * f (a⁻¹ * x) = a * (targetG β τ a - f a) := by
      have hsub : a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x) = targetG β τ a - f a := by linarith
      calc ∫ x in τ..a, f x * f (a⁻¹ * x) = a * (a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x)) := by
            field_simp [ha0.ne']
        _ = a * (targetG β τ a - f a) := by rw [hsub]
    rw [h3, ← h1, mul_assoc (f τ), ← hv_tau, ← add_sub_assoc]
    have hswap : f τ * v τ + ∫ x in τ..a, derivWithin f (Icc τ 1) x * v x =
        f a * v a - ∫ x in τ..a, f x * v' x := by linarith [hibp]
    rw [hswap, hv_a, h2, hconv_eq]
    linarith [halg]

/-- Exact evaluation of `\eqref{f-integral-intequality-2}` on `[τ, 1]`: for every `b ∈ [τ, 1]`,
the expression equals `∫ a in b..1, a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a)`. -/
theorem f_cond2_eval {β τ : ℝ} (hβ0 : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ 1))
    (hf_eq : ∀ a ∈ Icc τ 1, integralEqLHS τ f a = targetG β τ a) :
    ∀ b ∈ Icc τ 1,
      (∫ x in τ..1, ((β - 1) + (β - 1) * (∫ z in x..1, f z / z) + f x) *
          (∫ z in (b * x)..x, mollifExt τ f z / z)) +
        ∫ x in b..1, f x / x =
      ∫ a in b..1, a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a) := by
  intro b hb
  have hb0 : 0 < b := lt_of_lt_of_le hτ0 hb.1
  let K : ℝ → ℝ := fun x ↦ (β - 1) + (β - 1) * (∫ z in x..1, f z / z) + f x
  have hK_cont : ContinuousOn K (Icc τ 1) := by
    have htail : ContinuousOn (fun x ↦ tailLogClamp τ f x) (Icc τ 1) := fun x hx ↦
      (hasDerivAt_tailLogClamp hτ1.le hf (lt_of_lt_of_le hτ0 hx.1)).continuousAt.continuousWithinAt
    refine ((continuousOn_const (c := β - 1)).add
      ((continuousOn_const (c := β - 1)).mul htail)).add hf |>.congr fun x hx ↦ ?_
    dsimp [K]
    rw [tailLogClamp_eq_on_Ici hτ1.le f hx.1, tailLogIntegral_eq_on_Icc τ f hx]
  have hscale_z : ∀ x ∈ Icc τ 1,
      ∫ z in (b * x)..x, mollifExt τ f z / z = ∫ a in b..1, mollifExt τ f (a * x) / a := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hτ0 hx.1
    have key := intervalIntegral.integral_comp_mul_right (a := b) (b := 1)
      (fun z ↦ mollifExt τ f z / z) hx0.ne'
    simp only [smul_eq_mul, one_mul] at key
    have hmul : ∫ a in b..1, mollifExt τ f (a * x) / a =
        x * ∫ a in b..1, mollifExt τ f (a * x) / (a * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun a _ ↦ ?_
      field_simp [hx0.ne']
    rw [hmul, key]
    field_simp [hx0.ne']
  have hFubini :
      ∫ x in τ..1, K x * (∫ a in b..1, mollifExt τ f (a * x) / a) =
        ∫ a in b..1, a⁻¹ * ∫ x in τ..1, K x * mollifExt τ f (a * x) := by
    let μ : Measure ℝ := volume.restrict (Ioc τ 1)
    let ν : Measure ℝ := volume.restrict (Ioc b 1)
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    obtain ⟨K₀, _, hK₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ1.le) hK_cont.norm
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ1.le) hf.norm
    let MK : ℝ := ‖K K₀‖
    let MF : ℝ := ‖f x₀‖
    have hMF_bd : ∀ y : ℝ, |mollifExt τ f y| ≤ MF := fun y ↦ by
      rcases lt_or_ge y τ with hy | hy
      · rw [mollifExt_of_lt hy, abs_zero]; exact norm_nonneg _
      · rcases le_or_gt y 1 with hy1 | hy1
        · rw [mollifExt_of_mem ⟨hy, hy1⟩]
          simpa [MF, Real.norm_eq_abs] using isMaxOn_iff.mp hx₀ y ⟨hy, hy1⟩
        · rw [mollifExt_of_one_le hτ1.le hy1.le]
          simpa [MF, Real.norm_eq_abs] using isMaxOn_iff.mp hx₀ 1 ⟨hτ1.le, le_rfl⟩
    have hK_m : AEStronglyMeasurable K μ :=
      (hK_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have ha_m : AEStronglyMeasurable (fun a : ℝ ↦ a⁻¹) ν :=
      ((continuousOn_id.inv₀ fun (a : ℝ) (ha : a ∈ Icc b 1) ↦
        (lt_of_lt_of_le hb0 ha.1).ne').mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hm_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ mollifExt τ f (p.2 * p.1)) (μ.prod ν) :=
      ((stronglyMeasurable_mollifExt hτ1.le hf).comp_measurable
        (measurable_snd.mul measurable_fst)).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun x a ↦ K x * (mollifExt τ f (a * x) / a)) (μ.prod ν) := by
      have heq : Function.uncurry (fun x a ↦ K x * (mollifExt τ f (a * x) / a)) =
          fun p : ℝ × ℝ ↦ K p.1 * p.2⁻¹ * mollifExt τ f (p.2 * p.1) := by
        ext p; dsimp [Function.uncurry]; ring
      rw [heq]
      exact (hK_m.comp_fst.mul ha_m.comp_snd).mul hm_m
    have hint_prod : Integrable
        (Function.uncurry fun x a ↦ K x * (mollifExt τ f (a * x) / a)) (μ.prod ν) := by
      refine Integrable.mono' (integrable_const (MK * MF * b⁻¹)) hmeas ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ Ioc τ 1 ∧ p.2 ∈ Ioc b 1 := by
        rw [Measure.prod_restrict]
        exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp ↦ hp
      refine hae.mono fun p hp ↦ ?_
      have hp2_pos : 0 < p.2 := lt_of_lt_of_le hb0 hp.2.1.le
      have hK_le : |K p.1| ≤ MK := by
        simpa [MK, Real.norm_eq_abs] using isMaxOn_iff.mp hK₀ p.1 ⟨hp.1.1.le, hp.1.2⟩
      have ha_le : p.2⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 hp.2.1.le
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos hp2_pos, div_eq_mul_inv]
      calc |K p.1| * (|mollifExt τ f (p.2 * p.1)| * p.2⁻¹)
          ≤ MK * (MF * b⁻¹) :=
            mul_le_mul hK_le (mul_le_mul (hMF_bd _) ha_le (by positivity) (norm_nonneg _))
              (by positivity) (norm_nonneg _)
        _ = MK * MF * b⁻¹ := by ring
    have hswap := MeasureTheory.integral_integral_swap hint_prod
    have hlhs : ∫ x in τ..1, K x * (∫ a in b..1, mollifExt τ f (a * x) / a) =
        ∫ x, ∫ a, K x * (mollifExt τ f (a * x) / a) ∂ν ∂μ := by
      rw [intervalIntegral.integral_of_le hτ1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [intervalIntegral.integral_of_le hb.2, ← integral_const_mul]
    have hrhs : ∫ a in b..1, a⁻¹ * ∫ x in τ..1, K x * mollifExt τ f (a * x) =
        ∫ a, ∫ x, K x * (mollifExt τ f (a * x) / a) ∂μ ∂ν := by
      rw [intervalIntegral.integral_of_le hb.2]
      refine setIntegral_congr_fun measurableSet_Ioc fun a _ ↦ ?_
      rw [intervalIntegral.integral_of_le hτ1.le, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      ring
    rw [hlhs, hrhs, hswap]
  have hinner : ∀ a ∈ Ioc b 1,
      a⁻¹ * ∫ x in τ..1, K x * mollifExt τ f (a * x) =
        a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a) - f a / a := by
    intro a ha
    have ha_mem : a ∈ Icc τ 1 := ⟨hb.1.trans ha.1.le, ha.2⟩
    have ha0 : 0 < a := lt_of_lt_of_le hb0 ha.1.le
    have hτa_ge : τ ≤ τ / a := (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hτ0.le ha.2)
    have hτa_le : τ / a ≤ 1 := (div_le_one ha0).mpr ha_mem.1
    have hint_mollif : ∀ p q : ℝ, τ ≤ p → p ≤ q → q ≤ 1 →
        IntervalIntegrable (fun x ↦ K x * mollifExt τ f (a * x)) volume p q :=
      fun p q hp hpq hq ↦ by
        have hK_sm : AEStronglyMeasurable K (volume.restrict (Icc p q)) :=
          (hK_cont.mono (Icc_subset_Icc hp hq)).aestronglyMeasurable measurableSet_Icc
        have hm_sm : AEStronglyMeasurable (fun x ↦ mollifExt τ f (a * x))
            (volume.restrict (Icc p q)) :=
          ((stronglyMeasurable_mollifExt hτ1.le hf).comp_measurable
            (measurable_const_mul a)).aestronglyMeasurable
        obtain ⟨K₀, _, hK₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ1.le) hK_cont.norm
        obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ1.le) hf.norm
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
          (Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
            (C := ‖K K₀‖ * ‖f x₀‖)) (hK_sm.mul hm_sm)
            ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_))
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · simpa [Real.norm_eq_abs] using isMaxOn_iff.mp hK₀ x ⟨hp.trans hx.1, hx.2.trans hq⟩
        · rcases lt_or_ge (a * x) τ with hlt | hge
          · rw [mollifExt_of_lt hlt, abs_zero]; exact norm_nonneg _
          · rcases le_or_gt (a * x) 1 with hle1 | hgt1
            · rw [mollifExt_of_mem ⟨hge, hle1⟩]
              simpa [Real.norm_eq_abs] using isMaxOn_iff.mp hx₀ (a * x) ⟨hge, hle1⟩
            · rw [mollifExt_of_one_le hτ1.le hgt1.le]
              simpa [Real.norm_eq_abs] using isMaxOn_iff.mp hx₀ 1 ⟨hτ1.le, le_rfl⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_mollif τ (τ / a) le_rfl hτa_ge hτa_le) (hint_mollif (τ / a) 1 hτa_ge hτa_le le_rfl)
    have hzero : ∫ x in τ..(τ / a), K x * mollifExt τ f (a * x) = 0 := by
      rw [intervalIntegral.integral_of_le hτa_ge, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hax : a * x < τ := (lt_div_iff₀' ha0).mp hx.2
      rw [mollifExt_of_lt hax, mul_zero]
    have htail : ∫ x in (τ / a)..1, K x * mollifExt τ f (a * x) =
        ∫ x in (τ / a)..1, K x * f (a * x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hτa_le] at hx
      have hax_mem : a * x ∈ Icc τ 1 :=
        ⟨(div_le_iff₀' ha0).mp hx.1, (mul_le_of_le_one_right ha0.le hx.2).trans ha.2⟩
      rw [mollifExt_of_mem hax_mem]
    have hsub := intervalIntegral.integral_comp_mul_left (a := τ / a) (b := 1)
      (fun u ↦ K (a⁻¹ * u) * f u) ha0.ne'
    simp only [smul_eq_mul, mul_div_cancel₀ _ ha0.ne', mul_one] at hsub
    have hsub' : ∫ x in (τ / a)..1, K x * f (a * x) = a⁻¹ * ∫ u in τ..a, K (a⁻¹ * u) * f u := by
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [inv_mul_cancel_left₀ ha0.ne']
    have hexpand : ∫ u in τ..a, K (a⁻¹ * u) * f u =
        (∫ u in τ..a, f u * f (a⁻¹ * u)) + (β - 1) * targetF τ f a := by
      have hf_scaled : IntervalIntegrable (fun u ↦ f u * f (a⁻¹ * u)) volume τ a :=
        (uIcc_of_le ha_mem.1 ▸ ((hf.mono (Icc_subset_Icc_right ha_mem.2)).mul
          (hf.comp (continuousOn_const.mul continuousOn_id)
            fun u hu ↦ (mem_Icc_of_scaled hτ0 ha_mem hu).2))).intervalIntegrable
      have hf_ker : IntervalIntegrable
          (fun u ↦ f u * (1 + ∫ z in (a⁻¹ * u)..1, f z / z)) volume τ a := by
        have htail_c : ContinuousOn (fun u ↦ 1 + ∫ z in (a⁻¹ * u)..1, f z / z) (Icc τ a) := by
          have hcl : ContinuousOn (fun u ↦ 1 + tailLogClamp τ f (a⁻¹ * u)) (Icc τ a) :=
            continuousOn_const.add fun u hu ↦
              (hasDerivAt_tailLogClamp hτ1.le hf
                (mul_pos (inv_pos.mpr ha0)
                  (lt_of_lt_of_le hτ0 hu.1))).continuousAt.comp_continuousWithinAt
                (continuous_const.mul continuous_id).continuousWithinAt
          refine hcl.congr fun u hu ↦ ?_
          obtain ⟨_, hau1⟩ := mem_Icc_of_scaled hτ0 ha_mem hu
          dsimp only
          rw [tailLogClamp_eq_on_Ici hτ1.le f hau1.1, tailLogIntegral_eq_on_Icc τ f hau1]
        exact (uIcc_of_le ha_mem.1 ▸
          ((hf.mono (Icc_subset_Icc_right ha_mem.2)).mul htail_c)).intervalIntegrable
      have hcongr : ∫ u in τ..a, K (a⁻¹ * u) * f u =
          ∫ u in τ..a, (f u * f (a⁻¹ * u) +
            (β - 1) * (f u * (1 + ∫ z in (a⁻¹ * u)..1, f z / z))) :=
        intervalIntegral.integral_congr fun u _ ↦ by dsimp [K]; ring
      rw [hcongr, intervalIntegral.integral_add hf_scaled (hf_ker.const_mul (β - 1)),
        intervalIntegral.integral_const_mul, targetF_def]
    have hF_form := targetF_eq_formula hβ0 hτ0 hτ1 hf hf_eq a ha_mem
    have halg : a * targetG β τ a - β * targetF τ f a = cParam β τ := by
      rw [hF_form, targetG_def,
        show a * (cParam β τ * τ ^ (-β) * a ^ (β - 1)) = cParam β τ * τ ^ (-β) * (a * a ^ (β - 1))
          by ring,
        ← Real.rpow_one_add' ha0.le (by linarith : 1 + (β - 1) ≠ 0),
        show 1 + (β - 1) = β by ring]
      field_simp [hβ0.ne']; ring
    have hlhs_eq := hf_eq a ha_mem
    rw [integralEqLHS_def] at hlhs_eq
    have hconv : ∫ u in τ..a, f u * f (a⁻¹ * u) = a * (targetG β τ a - f a) := by
      have h1 : a⁻¹ * ∫ u in τ..a, f u * f (a⁻¹ * u) = targetG β τ a - f a := by linarith
      calc ∫ u in τ..a, f u * f (a⁻¹ * u) = a * (a⁻¹ * ∫ u in τ..a, f u * f (a⁻¹ * u)) := by
            field_simp [ha0.ne']
        _ = a * (targetG β τ a - f a) := by rw [h1]
    rw [← hadj, hzero, zero_add, htail, hsub', hexpand, hconv]
    have hcombine : a⁻¹ * (a⁻¹ * (a * (targetG β τ a - f a) + (β - 1) * targetF τ f a)) =
        a⁻¹ ^ 2 * (a * targetG β τ a + (β - 1) * targetF τ f a) - f a / a := by
      field_simp [ha0.ne']; ring
    rw [hcombine]
    have hcomb2 : a * targetG β τ a + (β - 1) * targetF τ f a =
        cParam β τ - (1 - 2 * β) * targetF τ f a := by linarith [halg]
    rw [hcomb2]
  have hint_sub : IntervalIntegrable (fun a ↦ a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a))
      volume b 1 := by
    have hF_c : ContinuousOn (fun a ↦ a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a))
        (Icc b 1) := by
      have hF_form_c : ContinuousOn
          (fun a ↦ a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * ((cParam β τ / β) *
            (τ ^ (-β) * a ^ β - 1)))) (Icc b 1) :=
        ((continuousOn_id.inv₀ fun (a : ℝ) (ha : a ∈ Icc b 1) ↦
          (lt_of_lt_of_le hb0 ha.1).ne').pow 2).mul
          (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul
            ((continuousOn_const.mul (continuousOn_id.rpow_const fun (a : ℝ) (ha : a ∈ Icc b 1) ↦
              Or.inl (lt_of_lt_of_le hb0 ha.1).ne')).sub continuousOn_const))))
      refine hF_form_c.congr fun a ha ↦ ?_
      rw [targetF_eq_formula hβ0 hτ0 hτ1 hf hf_eq a ⟨hb.1.trans ha.1, ha.2⟩]
    exact (uIcc_of_le hb.2 ▸ hF_c).intervalIntegrable
  have hint_fa : IntervalIntegrable (fun x ↦ f x / x) volume b 1 :=
    (uIcc_of_le hb.2 ▸ ((hf.mono (Icc_subset_Icc_left hb.1)).div continuousOn_id
      fun x hx ↦ (lt_of_lt_of_le hb0 hx.1).ne')).intervalIntegrable
  have hLHS_eq : ∫ x in τ..1, K x * (∫ z in (b * x)..x, mollifExt τ f z / z) =
      ∫ a in b..1, (a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a) - f a / a) := by
    calc ∫ x in τ..1, K x * (∫ z in (b * x)..x, mollifExt τ f z / z)
        = ∫ x in τ..1, K x * (∫ a in b..1, mollifExt τ f (a * x) / a) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le hτ1.le] at hx
          rw [hscale_z x hx]
      _ = ∫ a in b..1, a⁻¹ * ∫ x in τ..1, K x * mollifExt τ f (a * x) := hFubini
      _ = ∫ a in b..1, (a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a) - f a / a) := by
          rw [intervalIntegral.integral_of_le hb.2, intervalIntegral.integral_of_le hb.2]
          exact setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ hinner a ha
  change (∫ x in τ..1, K x * (∫ z in (b * x)..x, mollifExt τ f z / z)) +
      ∫ x in b..1, f x / x =
    ∫ a in b..1, a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a)
  rw [hLHS_eq, intervalIntegral.integral_sub hint_sub hint_fa]
  ring

/-- Explicit bounds for `\eqref{f-integral-intequality-2}` on `[τ, 1]`: for every `b ∈ [τ, 1]`,
the integral lies in `[paramCond2LHS β τ, max 0 (paramCond3LHS β τ)]`. -/
theorem f_cond2_explicit_bounds {β τ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ 1))
    (hf_eq : ∀ a ∈ Icc τ 1, integralEqLHS τ f a = targetG β τ a) :
    ∀ b ∈ Icc τ 1,
      paramCond2LHS β τ ≤
        ∫ a in b..1, a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a) ∧
      ∫ a in b..1, a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a) ≤
        max 0 (paramCond3LHS β τ) := by
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  have hc_pos : 0 < cParam β τ := cParam_pos hβ0 hβhalf hτ0 hτ1
  let K₀ : ℝ := cParam β τ / β
  have hK₀_pos : 0 < K₀ := div_pos hc_pos hβ0
  have hK₀_eq : K₀ = β / ((1 - 2 * β) * (τ ^ (-β) - 1)) := by
    dsimp [K₀]; rw [cParam_def]; field_simp [hβ0.ne']
  let A : ℝ → ℝ := fun a ↦
    -(1 - β) * a⁻¹ + ((1 - 2 * β) / (1 - β)) * τ ^ (-β) * a ^ (β - 1)
  let J : ℝ → ℝ := fun b ↦ K₀ * (A 1 - A b)
  have hA_deriv : ∀ a > 0, HasDerivAt A
      ((1 - β) * a⁻¹ ^ 2 - (1 - 2 * β) * τ ^ (-β) * a ^ (β - 2)) a := fun a ha ↦ by
    have hd1 : HasDerivAt (fun a : ℝ ↦ -(1 - β) * a⁻¹) ((1 - β) * a⁻¹ ^ 2) a := by
      refine ((hasDerivAt_inv ha.ne').const_mul (-(1 - β))).congr_deriv ?_
      field_simp [ha.ne']
    have hd2 : HasDerivAt (fun a : ℝ ↦ ((1 - 2 * β) / (1 - β)) * τ ^ (-β) * a ^ (β - 1))
        (-((1 - 2 * β) * τ ^ (-β) * a ^ (β - 2))) a := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl ha.ne') (p := β - 1)).const_mul
        (((1 - 2 * β) / (1 - β)) * τ ^ (-β))).congr_deriv ?_
      have h1 : β - 1 - 1 = β - 2 := by ring
      rw [h1]; field_simp [h1β.ne']; ring
    exact (hd1.add hd2).congr_deriv (by ring)
  have hJ_eval : ∀ b ∈ Icc τ 1,
      ∫ a in b..1, a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a) = J b := by
    intro b hb
    have hb0 : 0 < b := lt_of_lt_of_le hτ0 hb.1
    have hderiv : ∀ a ∈ uIcc b 1, HasDerivAt (fun a ↦ K₀ * A a)
        (a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a)) a := fun a ha ↦ by
      rw [uIcc_of_le hb.2] at ha
      have ha0 : 0 < a := lt_of_lt_of_le hb0 ha.1
      have ha1 : a ∈ Icc τ 1 := ⟨hb.1.trans ha.1, ha.2⟩
      refine ((hA_deriv a ha0).const_mul K₀).congr_deriv ?_
      rw [targetF_eq_formula hβ0 hτ0 hτ1 hf hf_eq a ha1]
      have ha_pow : a⁻¹ ^ 2 * a ^ β = a ^ (β - 2) := by
        rw [show a⁻¹ ^ 2 = a ^ (-2 : ℝ) by
              rw [Real.rpow_neg ha0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
                inv_pow],
          ← Real.rpow_add ha0, show (-2 : ℝ) + β = β - 2 by ring]
      dsimp [K₀]
      calc (cParam β τ / β) * ((1 - β) * a⁻¹ ^ 2 - (1 - 2 * β) * τ ^ (-β) * a ^ (β - 2))
          = (cParam β τ / β) *
              ((1 - β) * a⁻¹ ^ 2 - (1 - 2 * β) * τ ^ (-β) * (a⁻¹ ^ 2 * a ^ β)) := by
            rw [ha_pow]
        _ = a⁻¹ ^ 2 *
              (cParam β τ - (1 - 2 * β) * ((cParam β τ / β) * (τ ^ (-β) * a ^ β - 1))) := by
            field_simp [hβ0.ne']; ring
    have hcont : ContinuousOn (fun a ↦ a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * targetF τ f a))
        (uIcc b 1) := by
      rw [uIcc_of_le hb.2]
      have hF_form_c : ContinuousOn
          (fun a ↦ a⁻¹ ^ 2 * (cParam β τ - (1 - 2 * β) * ((cParam β τ / β) *
            (τ ^ (-β) * a ^ β - 1)))) (Icc b 1) :=
        ((continuousOn_id.inv₀ fun (a : ℝ) (ha : a ∈ Icc b 1) ↦
          (lt_of_lt_of_le hb0 ha.1).ne').pow 2).mul
          (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul
            ((continuousOn_const.mul (continuousOn_id.rpow_const fun (a : ℝ) (ha : a ∈ Icc b 1) ↦
              Or.inl (lt_of_lt_of_le hb0 ha.1).ne')).sub continuousOn_const))))
      refine hF_form_c.congr fun a ha ↦ ?_
      rw [targetF_eq_formula hβ0 hτ0 hτ1 hf hf_eq a ⟨hb.1.trans ha.1, ha.2⟩]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [J]; ring
  have hA1 : A 1 = β - 1 + τ ^ (-β) * (1 - 2 * β) / (1 - β) := by
    dsimp [A]; rw [inv_one, Real.one_rpow, mul_one]; ring
  have hJ_tau : J τ = paramCond3LHS β τ := by
    have hτ_pow : τ ^ (-β) * τ ^ (β - 1) = τ⁻¹ := by
      rw [← Real.rpow_add hτ0, show -β + (β - 1) = -1 by ring, Real.rpow_neg_one]
    dsimp [J]
    rw [hK₀_eq, hA1, paramCond3LHS_def]
    dsimp [A]
    rw [mul_assoc (((1 - 2 * β) / (1 - β))) (τ ^ (-β)) (τ ^ (β - 1)), hτ_pow]
    congr 1
    field_simp [h1β.ne']; ring
  let b₀ : ℝ := τ * ((1 - β) / (1 - 2 * β)) ^ (1 / β)
  have hb₀_pos : 0 < b₀ := mul_pos hτ0 (Real.rpow_pos_of_pos (div_pos h1β h12β) _)
  have hb₀_ge_tau : τ ≤ b₀ := by
    have h1lt : 1 ≤ (1 - β) / (1 - 2 * β) := (one_le_div h12β).mpr (by linarith)
    exact le_mul_of_one_le_right hτ0.le (Real.one_le_rpow h1lt (one_div_nonneg.mpr hβ0.le))
  have hb₀_pow : b₀ ^ β = τ ^ β * ((1 - β) / (1 - 2 * β)) := by
    dsimp [b₀]
    rw [Real.mul_rpow hτ0.le (Real.rpow_pos_of_pos (div_pos h1β h12β) _).le,
      ← Real.rpow_mul (div_pos h1β h12β).le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hb₀_inv : b₀⁻¹ = τ⁻¹ * ((1 - 2 * β) / (1 - β)) ^ (1 / β) := by
    dsimp [b₀]
    rw [mul_inv, ← Real.inv_rpow (div_pos h1β h12β).le, inv_div]
  have hJ_b₀ : J b₀ = paramCond2LHS β τ := by
    have hterm : ((1 - 2 * β) / (1 - β)) * τ ^ (-β) * b₀ ^ (β - 1) = b₀⁻¹ := by
      have hsplit : b₀ ^ (β - 1) = b₀ ^ β * b₀⁻¹ := by
        rw [← Real.rpow_neg_one b₀, ← Real.rpow_add hb₀_pos, sub_eq_add_neg]
      rw [hsplit, hb₀_pow]
      have hτc : τ ^ (-β) * τ ^ β = 1 := by
        rw [← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero]
      calc ((1 - 2 * β) / (1 - β)) * τ ^ (-β) * (τ ^ β * ((1 - β) / (1 - 2 * β)) * b₀⁻¹)
          = (((1 - 2 * β) / (1 - β)) * ((1 - β) / (1 - 2 * β))) * (τ ^ (-β) * τ ^ β) * b₀⁻¹ := by
            ring
        _ = 1 * 1 * b₀⁻¹ := by rw [div_mul_div_cancel₀ h1β.ne', div_self h12β.ne', hτc]
        _ = b₀⁻¹ := by ring
    dsimp [J]
    rw [hK₀_eq, hA1, paramCond2LHS_def]
    dsimp [A]
    rw [hterm, hb₀_inv]
    ring_nf
  have hJ_one : J 1 = 0 := by dsimp [J]; rw [sub_self, mul_zero]
  have hJ_deriv : ∀ b > 0, HasDerivAt J
      (K₀ * b ^ (-2 : ℝ) * ((1 - 2 * β) * τ ^ (-β) * b ^ β - (1 - β))) b := fun b hb ↦ by
    refine (((hasDerivAt_const b (A 1)).sub (hA_deriv b hb)).const_mul K₀).congr_deriv ?_
    have hb_pow : b⁻¹ ^ 2 = b ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hb.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
    have hb_pow2 : b ^ (β - 2) = b ^ (-2 : ℝ) * b ^ β := by
      rw [← Real.rpow_add hb, show (-2 : ℝ) + β = β - 2 by ring]
    rw [zero_sub, hb_pow, hb_pow2]; ring
  have hJ_anti : AntitoneOn J (Ioc 0 b₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 b₀)
      (fun b hb ↦ (hJ_deriv b hb.1).continuousAt.continuousWithinAt)
      (fun b hb ↦ by
        rw [interior_Ioc] at hb
        exact (hJ_deriv b hb.1).differentiableAt.differentiableWithinAt)
      fun b hb ↦ ?_
    rw [interior_Ioc] at hb
    rw [(hJ_deriv b hb.1).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK₀_pos.le (Real.rpow_nonneg hb.1.le _)) ?_
    have hpow : b ^ β ≤ b₀ ^ β := Real.rpow_le_rpow hb.1.le hb.2.le hβ0.le
    have hτc : τ ^ (-β) * τ ^ β = 1 := by
      rw [← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero]
    have hub : (1 - 2 * β) * τ ^ (-β) * b ^ β ≤ 1 - β := by
      calc (1 - 2 * β) * τ ^ (-β) * b ^ β
          ≤ (1 - 2 * β) * τ ^ (-β) * b₀ ^ β :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg h12β.le (Real.rpow_nonneg hτ0.le _))
        _ = (1 - 2 * β) * (τ ^ (-β) * τ ^ β) * ((1 - β) / (1 - 2 * β)) := by rw [hb₀_pow]; ring
        _ = 1 - β := by rw [hτc, mul_one, mul_div_cancel₀ _ h12β.ne']
    linarith
  have hJ_mono : MonotoneOn J (Ici b₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici b₀)
      (fun b hb ↦ (hJ_deriv b (lt_of_lt_of_le hb₀_pos hb)).continuousAt.continuousWithinAt)
      (fun b hb ↦ by
        rw [interior_Ici] at hb
        exact (hJ_deriv b (hb₀_pos.trans hb)).differentiableAt.differentiableWithinAt)
      fun b hb ↦ ?_
    rw [interior_Ici] at hb
    have hb0 : 0 < b := hb₀_pos.trans hb
    rw [(hJ_deriv b hb0).deriv]
    refine mul_nonneg (mul_nonneg hK₀_pos.le (Real.rpow_nonneg hb0.le _)) ?_
    have hpow : b₀ ^ β ≤ b ^ β := Real.rpow_le_rpow hb₀_pos.le hb.le hβ0.le
    have hτc : τ ^ (-β) * τ ^ β = 1 := by
      rw [← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero]
    have hlb : 1 - β ≤ (1 - 2 * β) * τ ^ (-β) * b ^ β := by
      calc 1 - β
          = (1 - 2 * β) * (τ ^ (-β) * τ ^ β) * ((1 - β) / (1 - 2 * β)) := by
            rw [hτc, mul_one, mul_div_cancel₀ _ h12β.ne']
        _ = (1 - 2 * β) * τ ^ (-β) * b₀ ^ β := by rw [hb₀_pow]; ring
        _ ≤ (1 - 2 * β) * τ ^ (-β) * b ^ β :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg h12β.le (Real.rpow_nonneg hτ0.le _))
    linarith
  intro b hb
  rw [hJ_eval b hb]
  have hb0 : 0 < b := lt_of_lt_of_le hτ0 hb.1
  constructor
  · rw [← hJ_b₀]
    rcases le_or_gt b b₀ with hle | hgt
    · exact hJ_anti ⟨hb0, hle⟩ ⟨hb₀_pos, le_rfl⟩ hle
    · exact hJ_mono (le_rfl : b₀ ∈ Ici b₀) hgt.le hgt.le
  · rcases le_or_gt b b₀ with hle | hgt
    · exact (hJ_anti ⟨hτ0, hb₀_ge_tau⟩ ⟨hb0, hle⟩ hb.1).trans
        (hJ_tau ▸ le_max_right 0 (paramCond3LHS β τ))
    · have h1 : b₀ ≤ 1 := hgt.le.trans hb.2
      exact (hJ_mono hgt.le h1 hb.2).trans (hJ_one ▸ le_max_left 0 (paramCond3LHS β τ))

/-- Uniform bound on `[0, 1]` for the `mollifExt τ f` form of `\eqref{integral-intequality-2}`
using `f_cond2_eval` and `f_cond2_explicit_bounds`. -/
theorem mollifExt_cond2_bound {β τ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ 1))
    (hf_eq : ∀ a ∈ Icc τ 1, integralEqLHS τ f a = targetG β τ a)
    (hcond2 : -1 < paramCond2LHS β τ) (hcond3 : paramCond3LHS β τ < 1) :
    ∃ B₂ < 1, ∀ a ∈ Icc 0 1,
      |(∫ x in (0 : ℝ)..1,
          ((β - 1) + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x) *
            (∫ z in (a * x)..x, mollifExt τ f z / z)) +
          ∫ x in a..1, mollifExt τ f x / x| ≤ B₂ := by
  let B₂ : ℝ := max (-paramCond2LHS β τ) (max 0 (paramCond3LHS β τ))
  have hB₂ : B₂ < 1 := max_lt (by linarith) (max_lt zero_lt_one hcond3)
  refine ⟨B₂, hB₂, fun a ha ↦ ?_⟩
  let g := mollifExt τ f
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ1.le) hf.norm
  let MF : ℝ := ‖f x₀‖
  have hMF_bd : ∀ z : ℝ, |g z| ≤ MF := fun z ↦ by
    rcases lt_or_ge z τ with hlt | hge
    · dsimp [g]; rw [mollifExt_of_lt hlt, abs_zero]; exact norm_nonneg _
    · rcases le_or_gt z 1 with hz1 | hz1
      · dsimp [g]; rw [mollifExt_of_mem ⟨hge, hz1⟩]
        simpa [MF, Real.norm_eq_abs] using isMaxOn_iff.mp hx₀ z ⟨hge, hz1⟩
      · dsimp [g]; rw [mollifExt_of_one_le hτ1.le hz1.le]
        simpa [MF, Real.norm_eq_abs] using isMaxOn_iff.mp hx₀ 1 ⟨hτ1.le, le_rfl⟩
  have hdiv_bd : ∀ z : ℝ, ‖g z / z‖ ≤ MF / τ := fun z ↦ by
    rw [Real.norm_eq_abs, abs_div]
    rcases lt_or_ge z τ with hlt | hge
    · dsimp [g]; rw [mollifExt_of_lt hlt, abs_zero, zero_div]; positivity
    · rw [abs_of_pos (lt_of_lt_of_le hτ0 hge)]
      exact div_le_div₀ (norm_nonneg _) (hMF_bd z) hτ0 hge
  have hint_g_div : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ g z / z) volume p q := fun p q ↦ by
    have hsm : AEStronglyMeasurable (fun z ↦ g z / z) volume :=
      ((stronglyMeasurable_mollifExt hτ1.le hf).div
        measurable_id.stronglyMeasurable).aestronglyMeasurable
    exact IntervalIntegrable.mono_fun' (g := fun _ ↦ MF / τ) intervalIntegrable_const hsm.restrict
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun z _ ↦ hdiv_bd z))
  have hreduce : ∀ b ∈ Icc τ 1,
      (∫ x in (0 : ℝ)..1,
          ((β - 1) + (β - 1) * (∫ z in x..1, g z / z) + g x) *
            (∫ z in (b * x)..x, g z / z)) +
          ∫ x in b..1, g x / x =
        (∫ x in τ..1, ((β - 1) + (β - 1) * (∫ z in x..1, f z / z) + f x) *
            (∫ z in (b * x)..x, g z / z)) +
          ∫ x in b..1, f x / x := by
    intro b hb
    have hb0 : 0 < b := lt_of_lt_of_le hτ0 hb.1
    let Φ : ℝ → ℝ := fun x ↦ ((β - 1) + (β - 1) * (∫ z in x..1, g z / z) + g x) *
      (∫ z in (b * x)..x, g z / z)
    have hΦ_0τ : ∫ x in (0 : ℝ)..τ, Φ x = 0 := by
      rw [intervalIntegral.integral_of_le hτ0.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hxτ : x < τ := hx.2
      have hzx : ∫ z in (b * x)..x, g z / z = 0 := by
        rw [intervalIntegral.integral_of_le (mul_le_of_le_one_left hx.1.le hb.2)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
        have hzτ : z < τ := hz.2.trans_lt hxτ
        dsimp [g]; rw [mollifExt_of_lt hzτ, zero_div]
      dsimp [Φ]; rw [hzx, mul_zero]
    have hΦ_int : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → IntervalIntegrable Φ volume p q :=
      fun p q hp hpq hq ↦ by
        have hP_cont : Continuous fun x : ℝ ↦ ∫ z in x..1, g z / z :=
          (intervalIntegral.continuous_primitive hint_g_div 1).neg.congr fun x ↦
            (intervalIntegral.integral_symm 1 x).symm
        have hI₂_cont : Continuous fun x : ℝ ↦ ∫ z in (b * x)..x, g z / z := by
          have : (fun x : ℝ ↦ ∫ z in (b * x)..x, g z / z) =
              fun x ↦ (∫ z in (0 : ℝ)..x, g z / z) - ∫ z in (0 : ℝ)..(b * x), g z / z := by
            ext x
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_g_div 0 (b * x)) (hint_g_div (b * x) x)]
            ring
          rw [this]
          have hP₀ : Continuous fun x : ℝ ↦ ∫ z in (0 : ℝ)..x, g z / z :=
            intervalIntegral.continuous_primitive hint_g_div 0
          exact hP₀.sub (hP₀.comp (continuous_const.mul continuous_id))
        have hsm : AEStronglyMeasurable Φ volume :=
          (((continuous_const.add (continuous_const.mul hP_cont)).stronglyMeasurable.add
            (stronglyMeasurable_mollifExt hτ1.le hf)).mul
              hI₂_cont.stronglyMeasurable).aestronglyMeasurable
        have hP_bd : ∀ x ∈ Icc 0 1, |∫ z in x..1, g z / z| ≤ MF / τ := fun x hx ↦ by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := MF / τ)
            fun z _ ↦ hdiv_bd z).trans
            (by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
                exact (mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)).trans_eq
                  (mul_one _))
        have hI₂_bd : ∀ x ∈ Icc 0 1, |∫ z in (b * x)..x, g z / z| ≤ MF / τ := fun x hx ↦ by
          rw [← Real.norm_eq_abs]
          have hbx : b * x ≤ x := mul_le_of_le_one_left hx.1 hb.2
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := MF / τ)
            fun z _ ↦ hdiv_bd z).trans
            (by rw [abs_of_nonneg (sub_nonneg.mpr hbx)]
                exact (mul_le_mul_of_nonneg_left (by linarith [hx.2, mul_nonneg hb0.le hx.1])
                  (by positivity)).trans_eq (mul_one _))
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
          (Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
            (C := (|β - 1| + |β - 1| * (MF / τ) + MF) * (MF / τ))) hsm.restrict
            ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_))
        have hx01 : x ∈ Icc 0 1 := ⟨hp.trans hx.1, hx.2.trans hq⟩
        rw [Real.norm_eq_abs, show Φ x = _ by rfl, abs_mul]
        refine mul_le_mul ?_ (hI₂_bd x hx01) (abs_nonneg _) (by positivity)
        calc |β - 1 + (β - 1) * (∫ z in x..1, g z / z) + g x|
            ≤ |β - 1 + (β - 1) * (∫ z in x..1, g z / z)| + |g x| := abs_add_le _ _
          _ ≤ (|β - 1| + |(β - 1) * (∫ z in x..1, g z / z)|) + |g x| := by
              gcongr; exact abs_add_le _ _
          _ ≤ (|β - 1| + |β - 1| * (MF / τ)) + MF := by
              rw [abs_mul]
              gcongr
              · exact hP_bd x hx01
              · exact hMF_bd x
    change (∫ x in (0 : ℝ)..1, Φ x) + ∫ x in b..1, g x / x = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hΦ_int 0 τ le_rfl hτ0.le hτ1.le) (hΦ_int τ 1 hτ0.le hτ1.le le_rfl), hΦ_0τ, zero_add]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hτ1.le] at hx
      dsimp [Φ, g]
      have hcongr_z : ∫ z in x..1, mollifExt τ f z / z = ∫ z in x..1, f z / z := by
        rw [← tailLogIntegral_def, tailLogIntegral_eq_on_Icc τ f hx]
      rw [mollifExt_of_mem hx, hcongr_z]
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hb.2] at hx
      dsimp [g]; rw [mollifExt_of_mem ⟨hb.1.trans hx.1, hx.2⟩]
  have hbd_tau1 : ∀ b ∈ Icc τ 1,
      |(∫ x in (0 : ℝ)..1,
          ((β - 1) + (β - 1) * (∫ z in x..1, g z / z) + g x) *
            (∫ z in (b * x)..x, g z / z)) +
          ∫ x in b..1, g x / x| ≤ B₂ := fun b hb ↦ by
    rw [hreduce b hb, f_cond2_eval hβ0 hτ0 hτ1 hf hf_eq b hb]
    have hbounds := f_cond2_explicit_bounds hβ0 hβhalf hτ0 hτ1 hf hf_eq b hb
    exact abs_le.mpr ⟨by linarith [le_max_left (-paramCond2LHS β τ) (max 0 (paramCond3LHS β τ)),
        hbounds.1],
      by linarith [le_max_right (-paramCond2LHS β τ) (max 0 (paramCond3LHS β τ)), hbounds.2]⟩
  rcases le_or_gt τ a with hta | hat
  · exact hbd_tau1 a ⟨hta, ha.2⟩
  · have ha_eq_tau :
        (∫ x in (0 : ℝ)..1,
            ((β - 1) + (β - 1) * (∫ z in x..1, g z / z) + g x) *
              (∫ z in (a * x)..x, g z / z)) +
            ∫ x in a..1, g x / x =
          (∫ x in (0 : ℝ)..1,
            ((β - 1) + (β - 1) * (∫ z in x..1, g z / z) + g x) *
              (∫ z in (τ * x)..x, g z / z)) +
            ∫ x in τ..1, g x / x := by
      have hdiv_eq : ∫ x in a..1, g x / x = ∫ x in τ..1, g x / x := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_g_div a τ) (hint_g_div τ 1)]
        have hz : ∫ x in a..τ, g x / x = 0 := by
          rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          dsimp [g]; rw [mollifExt_of_lt hx.2, zero_div]
        rw [hz, zero_add]
      have houter_eq :
          ∫ x in (0 : ℝ)..1,
              ((β - 1) + (β - 1) * (∫ z in x..1, g z / z) + g x) *
                (∫ z in (a * x)..x, g z / z) =
            ∫ x in (0 : ℝ)..1,
              ((β - 1) + (β - 1) * (∫ z in x..1, g z / z) + g x) *
                (∫ z in (τ * x)..x, g z / z) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le zero_le_one] at hx
        rcases lt_or_ge x τ with hxτ | hxτ
        · have hz1 : ∫ z in (a * x)..x, g z / z = 0 := by
            rw [intervalIntegral.integral_of_le (mul_le_of_le_one_left hx.1 ha.2)]
            refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
            dsimp [g]; rw [mollifExt_of_lt (hz.2.trans_lt hxτ), zero_div]
          have hz2 : ∫ z in (τ * x)..x, g z / z = 0 := by
            rw [intervalIntegral.integral_of_le (mul_le_of_le_one_left hx.1 hτ1.le)]
            refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
            dsimp [g]; rw [mollifExt_of_lt (hz.2.trans_lt hxτ), zero_div]
          rw [hz1, hz2]
        · have hax_le_tau : a * x ≤ τ * x := mul_le_mul_of_nonneg_right hat.le hx.1
          have hz_eq : ∫ z in (a * x)..x, g z / z = ∫ z in (τ * x)..x, g z / z := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_g_div (a * x) (τ * x)) (hint_g_div (τ * x) x)]
            have hz0 : ∫ z in (a * x)..(τ * x), g z / z = 0 := by
              rw [intervalIntegral.integral_of_le hax_le_tau, integral_Ioc_eq_integral_Ioo]
              refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
              have hzτ : z < τ := hz.2.trans_le (mul_le_of_le_one_right hτ0.le hx.2)
              dsimp [g]; rw [mollifExt_of_lt hzτ, zero_div]
            rw [hz0, zero_add]
          rw [hz_eq]
      rw [houter_eq, hdiv_eq]
    rw [ha_eq_tau]
    exact hbd_tau1 τ ⟨le_rfl, hτ1.le⟩

/-- Packaging all conditions on `(τ, f)` needed for mollification (`Mollification.lean`). -/
theorem exists_targetF_solution {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hβ : betaCondition β) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      0 < cParam β τ ∧ cParam β τ < 1 ∧
      ∃ B₂ < 1, ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc τ 1) ∧
        (∀ x ∈ Icc τ 1, 0 < f x) ∧
        τ * f τ = cParam β τ ∧
        targetF τ f 1 = β / (1 - 2 * β) ∧
        (∀ a ∈ Icc τ 1,
          a * f a + (∫ x in τ..a, f x * f (a⁻¹ * x)) - β * targetF τ f a = cParam β τ) ∧
        (∀ a ∈ Icc 0 1,
          |(∫ x in (0 : ℝ)..1,
              ((β - 1) + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x) *
                (∫ z in (a * x)..x, mollifExt τ f z / z)) +
              ∫ x in a..1, mollifExt τ f x / x| ≤ B₂) := by
  obtain ⟨τ, hτ0, _, hτ1, hc_lt1, hcond2, hcond3, f, hf_c1, hf_bd, hf_eq⟩ :=
    exists_targetG_solution hβ0 hβhalf hβ
  obtain ⟨B₂, hB₂, hbd2⟩ :=
    mollifExt_cond2_bound hβ0 hβhalf hτ0 hτ1 hf_c1.continuousOn hf_eq hcond2 hcond3
  have hc_pos : 0 < cParam β τ := cParam_pos hβ0 hβhalf hτ0 hτ1
  have hτ_fτ : τ * f τ = cParam β τ := by
    have h := f_cond1_eval hβ0 hτ0 hτ1 hf_c1 hf_eq τ ⟨le_rfl, hτ1.le⟩
    simpa [inv_mul_cancel₀ hτ0.ne', mul_comm (f τ) τ] using h
  have h1 : ∀ a ∈ Icc τ 1,
      a * f a + (∫ x in τ..a, f x * f (a⁻¹ * x)) - β * targetF τ f a = cParam β τ := by
    intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
    have hF := targetF_eq_formula hβ0 hτ0 hτ1 hf_c1.continuousOn hf_eq a ha
    have halg : a * targetG β τ a - β * targetF τ f a = cParam β τ := by
      rw [hF, targetG_def,
        show a * (cParam β τ * τ ^ (-β) * a ^ (β - 1)) =
            cParam β τ * τ ^ (-β) * (a * a ^ (β - 1)) by ring,
        ← Real.rpow_one_add' ha0.le (by linarith : 1 + (β - 1) ≠ 0),
        show 1 + (β - 1) = β by ring]
      field_simp [hβ0.ne']; ring
    have hlhs := hf_eq a ha
    rw [integralEqLHS_def] at hlhs
    have hconv : a * f a + ∫ x in τ..a, f x * f (a⁻¹ * x) = a * targetG β τ a := by
      calc a * f a + ∫ x in τ..a, f x * f (a⁻¹ * x)
          = a * (f a + a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x)) := by field_simp [ha0.ne']
        _ = a * targetG β τ a := by rw [hlhs]
    linarith [hconv, halg]
  exact ⟨τ, hτ0, hτ1, hc_pos, hc_lt1, B₂, hB₂, f, hf_c1, fun x hx ↦ (hf_bd x hx).1,
    hτ_fτ, targetF_one hβ0 hβhalf hτ0 hτ1 hf_c1.continuousOn hf_eq, h1, hbd2⟩

end Papers.arxiv_2307_07679
