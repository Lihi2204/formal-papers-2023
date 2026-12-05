module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v1),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.FKernel
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth Mollification and Verification of Main Conditions

This file completes Section 5 of Klusowski and Siegel (`arXiv:2307.07679v1`) by mollifying the
extension `mollifExt τ f` of the `C¹` solution `(τ, f)` constructed in `FKernel.lean` and
proving `second_part_main_proposition` under standard Lean axioms:
1. `bumpKernel` and `mollifiedPhi`: convolution of `mollifExt τ f` with a `C^∞` normed bump
   kernel supported on `(-t, t)`.
2. Pointwise, near-jump, and `L¹([0, 1])` convergence estimates as `t → 0⁺`, together with
   exact positive normalization `C_t → 1` solving `\eqref{phi-integral-condition-1}`.
3. Uniform `< 1` bounds for `\eqref{integral-intequality-1}` (via integration by parts across
   `[0, τ - t]`, `[τ - t, τ + t]`, and `[τ + t, 1]`) and `\eqref{integral-intequality-2}`,
   yielding `second_part_main_proposition`.

## Main declarations

* `bumpKernel`, `bumpKernel_rIn`, `bumpKernel_rOut`
* `mollifiedPhi`, `mollifiedPhi_def`, `mollifiedPhi_eq_convolution`
* `contDiff_mollifiedPhi`, `mollifiedPhi_nonneg`, `mollifiedPhi_le`,
  `mollifiedPhi_eq_zero_of_le`, `abs_mollifiedPhi_sub_le_of_ge`,
  `mollifiedPhi_le_near_tau`, `integral_abs_mollifiedPhi_sub_le`
* `second_part_main_proposition`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v1`):
* Lines 1050–1101: `bumpKernel`, `mollifiedPhi`, and the convergence/mollification proof of
  `second_part_main_proposition`.
* `second-part-main-proposition` (line 368): `second_part_main_proposition`.
-/

public section

open Filter Topology MeasureTheory Set Metric ContinuousLinearMap
open scoped NNReal Convolution

namespace Papers.arxiv_2307_07679

/-! ### 1. Smooth Bump Kernel and Mollification `mollifiedPhi` -/

/-- `C^∞` bump function centered at `0` with inner radius `t / 2` and outer radius `t`. -/
noncomputable def bumpKernel (t : ℝ) (ht : 0 < t) : ContDiffBump (0 : ℝ) where
  rIn := t / 2
  rOut := t
  rIn_pos := half_pos ht
  rIn_lt_rOut := half_lt_self ht

/-- Inner radius of `bumpKernel t ht`. -/
@[simp]
theorem bumpKernel_rIn (t : ℝ) (ht : 0 < t) : (bumpKernel t ht).rIn = t / 2 := by
  unfold bumpKernel; rfl

/-- Outer radius of `bumpKernel t ht`. -/
@[simp]
theorem bumpKernel_rOut (t : ℝ) (ht : 0 < t) : (bumpKernel t ht).rOut = t := by
  unfold bumpKernel; rfl

/-- Mollification of `mollifExt τ f` by the normalized `C^∞` bump kernel of radius `t`. -/
noncomputable def mollifiedPhi (τ : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if ht : 0 < t then
    (((bumpKernel t ht).normed (volume : Measure ℝ)) ⋆[lsmul ℝ ℝ, volume] (mollifExt τ f)) x
  else 0

/-- Definitional equation for `mollifiedPhi`. -/
theorem mollifiedPhi_def (τ : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    mollifiedPhi τ f t x =
      if ht : 0 < t then
        (((bumpKernel t ht).normed (volume : Measure ℝ)) ⋆[lsmul ℝ ℝ, volume]
          (mollifExt τ f)) x
      else 0 := by
  unfold mollifiedPhi; rfl

/-- Convolution representation of `mollifiedPhi τ f t` for `0 < t`. -/
theorem mollifiedPhi_eq_convolution {τ : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    mollifiedPhi τ f t =
      ((bumpKernel t ht).normed (volume : Measure ℝ)) ⋆[lsmul ℝ ℝ, volume]
        (mollifExt τ f) := by
  ext x
  rw [mollifiedPhi_def]
  exact dite_eq_left ht

/-- `mollifiedPhi τ f t` is `C^∞` on `ℝ` whenever `τ ≤ 1` and `f` is continuous on `[τ, 1]`. -/
theorem contDiff_mollifiedPhi {τ : ℝ} (hτ1 : τ ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedPhi τ f t) := by
  rw [mollifiedPhi_eq_convolution ht]
  have hsupp := (bumpKernel t ht).hasCompactSupport_normed (μ := (volume : Measure ℝ))
  exact hsupp.contDiff_convolution_left (lsmul ℝ ℝ)
    (bumpKernel t ht).contDiff_normed (locallyIntegrable_mollifExt hτ1 hf)

/-- Global nonnegativity of `mollifiedPhi τ f t`. -/
theorem mollifiedPhi_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) {f : ℝ → ℝ}
    (hf0 : ∀ x ∈ Icc τ 1, 0 ≤ f x) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ mollifiedPhi τ f t x := by
  rw [mollifiedPhi_eq_convolution ht, convolution_def]
  refine integral_nonneg fun y ↦ ?_
  rw [lsmul_apply, smul_eq_mul]
  exact mul_nonneg ((bumpKernel t ht).nonneg_normed y) (mollifExt_nonneg hτ1 hf0 (x - y))

/-- Global upper bound for `mollifiedPhi τ f t` from a global upper bound `M` on `mollifExt τ f`. -/
theorem mollifiedPhi_le {τ M : ℝ} (hτ1 : τ ≤ 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ 1))
    (hM : ∀ y : ℝ, mollifExt τ f y ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    mollifiedPhi τ f t x ≤ M := by
  let b := (bumpKernel t ht).normed (volume : Measure ℝ)
  have hex : ConvolutionExistsAt b (mollifExt τ f) x (lsmul ℝ ℝ) volume :=
    ((bumpKernel t ht).hasCompactSupport_normed (μ := (volume : Measure ℝ))).convolutionExists_left
      (lsmul ℝ ℝ) (bumpKernel t ht).continuous_normed (locallyIntegrable_mollifExt hτ1 hf) x
  have hint1 : Integrable (fun y ↦ b y * mollifExt τ f (x - y)) volume := by
    simpa [lsmul_apply, smul_eq_mul] using hex.integrable
  have hint2 : Integrable (fun y ↦ b y * M) volume :=
    ((bumpKernel t ht).integrable_normed (μ := (volume : Measure ℝ))).mul_const M
  rw [mollifiedPhi_eq_convolution ht, convolution_def]
  calc ∫ y, (lsmul ℝ ℝ) (b y) (mollifExt τ f (x - y))
      = ∫ y, b y * mollifExt τ f (x - y) := by simp [lsmul_apply, smul_eq_mul]
    _ ≤ ∫ y, b y * M :=
        integral_mono hint1 hint2 fun y ↦
          mul_le_mul_of_nonneg_left (hM (x - y)) ((bumpKernel t ht).nonneg_normed y)
    _ = (∫ y, b y) * M := integral_mul_const M b
    _ = M := by rw [(bumpKernel t ht).integral_normed (μ := (volume : Measure ℝ)), one_mul]

/-- `mollifiedPhi τ f t` vanishes on `(-∞, τ - t]`. -/
theorem mollifiedPhi_eq_zero_of_le {τ : ℝ} {f : ℝ → ℝ} {t x : ℝ} (ht : 0 < t)
    (hx : x ≤ τ - t) : mollifiedPhi τ f t x = 0 := by
  rw [mollifiedPhi_eq_convolution ht]
  have hzero : ∀ y ∈ Metric.ball x (bumpKernel t ht).rOut,
      mollifExt τ f y = mollifExt τ f x := fun y hy ↦ by
    rw [bumpKernel_rOut, Metric.mem_ball, Real.dist_eq] at hy
    rw [mollifExt_of_lt (by linarith [(abs_lt.mp hy).2]), mollifExt_of_lt (by linarith)]
  have heq := (bumpKernel t ht).normed_convolution_eq_right (μ := (volume : Measure ℝ)) hzero
  rw [heq, mollifExt_of_lt (by linarith)]

/-- Uniform `O(t)` approximation of `mollifExt τ f` by `mollifiedPhi τ f t` on `[τ + t, ∞)`. -/
theorem abs_mollifiedPhi_sub_le_of_ge {τ : ℝ} (hτ1 : τ ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) {L : ℝ≥0}
    (hlip : LipschitzOnWith L (mollifExt τ f) (Ici τ)) {t x : ℝ} (ht : 0 < t)
    (hx : τ + t ≤ x) :
    |mollifiedPhi τ f t x - mollifExt τ f x| ≤ (L : ℝ) * t := by
  rw [mollifiedPhi_eq_convolution ht, ← Real.dist_eq]
  refine (bumpKernel t ht).dist_normed_convolution_le (μ := (volume : Measure ℝ))
    ((stronglyMeasurable_mollifExt hτ1 hf).aestronglyMeasurable) fun y hy ↦ ?_
  rw [bumpKernel_rOut, Metric.mem_ball] at hy
  have hy_mem : y ∈ Ici τ := by
    rw [Real.dist_eq] at hy
    change τ ≤ y; linarith [(abs_lt.mp hy).1]
  exact (hlip.dist_le_mul y hy_mem x (show x ∈ Ici τ by change τ ≤ x; linarith)).trans
    (mul_le_mul_of_nonneg_left hy.le L.coe_nonneg)

/-- Upper bound near the jump `τ`: for `x ≤ τ + t`, `mollifiedPhi τ f t x ≤ f τ + 2 * L * t`. -/
theorem mollifiedPhi_le_near_tau {τ : ℝ} (hτ1 : τ ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) (hf0 : 0 ≤ f τ) {L : ℝ≥0}
    (hlip : LipschitzOnWith L (mollifExt τ f) (Ici τ)) {t x : ℝ} (ht : 0 < t)
    (hx : x ≤ τ + t) :
    mollifiedPhi τ f t x ≤ f τ + 2 * (L : ℝ) * t := by
  let b := (bumpKernel t ht).normed (volume : Measure ℝ)
  have hex : ConvolutionExistsAt b (mollifExt τ f) x (lsmul ℝ ℝ) volume :=
    ((bumpKernel t ht).hasCompactSupport_normed (μ := (volume : Measure ℝ))).convolutionExists_left
      (lsmul ℝ ℝ) (bumpKernel t ht).continuous_normed (locallyIntegrable_mollifExt hτ1 hf) x
  have hint1 : Integrable (fun y ↦ b y * mollifExt τ f (x - y)) volume := by
    simpa [lsmul_apply, smul_eq_mul] using hex.integrable
  have hint2 : Integrable (fun y ↦ b y * (f τ + 2 * (L : ℝ) * t)) volume :=
    ((bumpKernel t ht).integrable_normed (μ := (volume : Measure ℝ))).mul_const _
  have hpt : ∀ y : ℝ, b y * mollifExt τ f (x - y) ≤ b y * (f τ + 2 * (L : ℝ) * t) := fun y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : ℝ) t
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      have hxy_ub : x - y ≤ τ + 2 * t := by linarith [(abs_lt.mp hy).1]
      refine mul_le_mul_of_nonneg_left ?_ ((bumpKernel t ht).nonneg_normed y)
      rcases lt_or_ge (x - y) τ with hlt | hge
      · rw [mollifExt_of_lt hlt]; positivity
      · have hdist := hlip.dist_le_mul (x - y) hge τ le_rfl
        simp_rw [Real.dist_eq] at hdist
        rw [abs_of_nonneg (sub_nonneg.mpr hge), mollifExt_of_mem ⟨le_rfl, hτ1⟩] at hdist
        have hle : (L : ℝ) * (x - y - τ) ≤ (L : ℝ) * (2 * t) :=
          mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg
        linarith [(abs_le.mp hdist).2]
    · have hby : b y = 0 := Function.notMem_support.mp <| by
        rwa [ContDiffBump.support_normed_eq, bumpKernel_rOut]
      rw [hby, zero_mul, zero_mul]
  rw [mollifiedPhi_eq_convolution ht, convolution_def]
  calc ∫ y, (lsmul ℝ ℝ) (b y) (mollifExt τ f (x - y))
      = ∫ y, b y * mollifExt τ f (x - y) := by simp [lsmul_apply, smul_eq_mul]
    _ ≤ ∫ y, b y * (f τ + 2 * (L : ℝ) * t) := integral_mono hint1 hint2 hpt
    _ = (∫ y, b y) * (f τ + 2 * (L : ℝ) * t) := integral_mul_const _ b
    _ = f τ + 2 * (L : ℝ) * t := by
        rw [(bumpKernel t ht).integral_normed (μ := (volume : Measure ℝ)), one_mul]

/-- `L¹([0, 1])` error bound `∫_{0..1} |mollifiedPhi τ f t x - mollifExt τ f x| dx ≤ (2M + L) t`. -/
theorem integral_abs_mollifiedPhi_sub_le {τ M : ℝ} (hτ1 : τ < 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) (hf0 : ∀ x ∈ Icc τ 1, 0 ≤ f x) {L : ℝ≥0}
    (hbd : ∀ x : ℝ, 0 ≤ mollifExt τ f x ∧ mollifExt τ f x ≤ M)
    (hlip : LipschitzOnWith L (mollifExt τ f) (Ici τ))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < τ / 2) (ht2 : t < (1 - τ) / 2) :
    ∫ x in (0 : ℝ)..1, |mollifiedPhi τ f t x - mollifExt τ f x| ≤ (2 * M + (L : ℝ)) * t := by
  have h1 : 0 ≤ τ - t := by linarith
  have h2 : τ - t ≤ τ + t := by linarith
  have h3 : τ + t ≤ 1 := by linarith
  let err : ℝ → ℝ := fun x ↦ |mollifiedPhi τ f t x - mollifExt τ f x|
  have h_pt : ∀ x : ℝ, err x ≤ M := fun x ↦ by
    have hp1 := mollifiedPhi_nonneg hτ1.le hf0 ht0 x
    have hp2 := mollifiedPhi_le hτ1.le hf (fun y ↦ (hbd y).2) ht0 x
    exact abs_le.mpr ⟨by linarith [(hbd x).2], by linarith [(hbd x).1]⟩
  have hint : ∀ p q : ℝ, IntervalIntegrable err volume p q := fun p q ↦ by
    have hsm : AEStronglyMeasurable err volume :=
      ((contDiff_mollifiedPhi hτ1.le hf ht0).continuous.stronglyMeasurable.sub
        (stronglyMeasurable_mollifExt hτ1.le hf)).norm.aestronglyMeasurable
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ M) intervalIntegrable_const hsm.restrict
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun x _ ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        exact h_pt x))
  have hi1 : ∫ x in (0 : ℝ)..(τ - t), err x = 0 := by
    rw [intervalIntegral.integral_of_le h1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxτ : x < τ := lt_of_lt_of_le hx.2 (by linarith)
    dsimp [err]
    rw [mollifiedPhi_eq_zero_of_le ht0 hx.2.le, mollifExt_of_lt hxτ, sub_zero, abs_zero]
  have hi2 : ∫ x in (τ - t)..(τ + t), err x ≤ 2 * M * t := by
    have hm := intervalIntegral.integral_mono_on h2 (hint (τ - t) (τ + t))
      intervalIntegrable_const fun x _ ↦ h_pt x
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hi3 : ∫ x in (τ + t)..1, err x ≤ (L : ℝ) * t := by
    have hm := intervalIntegral.integral_mono_on h3 (hint (τ + t) 1) intervalIntegrable_const
      fun x hx ↦ abs_mollifiedPhi_sub_le_of_ge hτ1.le hf hlip ht0 hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left (mul_nonneg L.coe_nonneg ht0.le) (by linarith))
  have hsplit : ∫ x in (0 : ℝ)..1, err x =
      ((∫ x in (0 : ℝ)..(τ - t), err x) + (∫ x in (τ - t)..(τ + t), err x)) +
        ∫ x in (τ + t)..1, err x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (τ - t)) (hint (τ - t) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (τ - t) (τ + t)) (hint (τ + t) 1),
      add_assoc]
  change ∫ x in (0 : ℝ)..1, err x ≤ (2 * M + (L : ℝ)) * t
  rw [hsplit, hi1, zero_add]
  linarith

/-! ### 2. Convergence, Monotonicity, and Subinterval Integral Helpers -/

private lemma continuous_div_id_of_eq_zero_on_Iic {φ : ℝ → ℝ} (hφ : Continuous φ) {δ : ℝ}
    (hδ : 0 < δ) (hzero : ∀ x ≤ δ, φ x = 0) : Continuous fun x ↦ φ x / x := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x δ with hx | hx
  · have hev : (fun z ↦ φ z / z) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with z hz
      simp [hzero z hz.le]
    exact continuousAt_const.congr hev.symm
  · exact hφ.continuousAt.div continuousAt_id (lt_of_lt_of_le hδ hx).ne'

private lemma tendsto_of_abs_sub_le_mul {X : ℝ → ℝ} {X₀ K : ℝ}
    (hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), |X t - X₀| ≤ K * t) :
    Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 X₀) := by
  have h_abs : Tendsto (fun t ↦ |X t - X₀|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (continuousWithinAt_id (s := Ioi 0) (x := 0)).tendsto.const_mul K)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hK
  have hsub : Tendsto (fun t ↦ X t - X₀) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h_abs)
  simpa using hsub.add (tendsto_const_nhds (x := X₀))

private lemma deriv_eq_zero_of_eq_zero_on_Iic {φ : ℝ → ℝ} {b x : ℝ}
    (hzero : ∀ y ≤ b, φ y = 0) (hx : x < b) : deriv φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hzero y hy.le
  exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv

private lemma intervalIntegrable_mollifExt_div {τ M : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ 1))
    (hg_bd : ∀ z, 0 ≤ mollifExt τ f z ∧ mollifExt τ f z ≤ M)
    (p q : ℝ) : IntervalIntegrable (fun z ↦ mollifExt τ f z / z) volume p q := by
  have hM0 : 0 ≤ M := (hg_bd 0).1.trans (hg_bd 0).2
  have hsm : AEStronglyMeasurable (fun z ↦ mollifExt τ f z / z) volume :=
    ((stronglyMeasurable_mollifExt hτ1 hf).div
      measurable_id.stronglyMeasurable).aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ M / τ) intervalIntegrable_const hsm.restrict
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun z _ ↦ ?_))
  dsimp only
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hg_bd z).1]
  rcases lt_or_ge z τ with hlt | hge
  · rw [mollifExt_of_lt hlt, zero_div]
    exact div_nonneg hM0 hτ0.le
  · rw [abs_of_pos (lt_of_lt_of_le hτ0 hge)]
    exact div_le_div₀ hM0 (hg_bd z).2 hτ0 hge

private lemma continuous_tail_div_id {g : ℝ → ℝ}
    (hg_div : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ g z / z) volume p q) :
    Continuous fun x : ℝ ↦ ∫ z in x..1, g z / z :=
  (intervalIntegral.continuous_primitive hg_div 1).neg.congr fun x ↦
    (intervalIntegral.integral_symm 1 x).symm

private lemma intervalIntegrable_abs_sub_comp {φ₁ φ₂ : ℝ → ℝ} {B c : ℝ}
    (h1 : StronglyMeasurable φ₁) (h2 : StronglyMeasurable φ₂)
    (hbd : ∀ z, |φ₁ z - φ₂ z| ≤ B) (p q : ℝ) :
    IntervalIntegrable (fun z ↦ |φ₁ (c * z) - φ₂ (c * z)|) volume p q := by
  have hsm : AEStronglyMeasurable (fun z ↦ |φ₁ (c * z) - φ₂ (c * z)|) volume :=
    ((h1.comp_measurable (measurable_const_mul c)).sub
      (h2.comp_measurable (measurable_const_mul c))).norm.aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ B) intervalIntegrable_const hsm.restrict
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun z _ ↦ ?_))
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
  exact hbd (c * z)

private lemma intervalIntegrable_abs_sub {φ₁ φ₂ : ℝ → ℝ} {B : ℝ}
    (h1 : StronglyMeasurable φ₁) (h2 : StronglyMeasurable φ₂)
    (hbd : ∀ z, |φ₁ z - φ₂ z| ≤ B) (p q : ℝ) :
    IntervalIntegrable (fun z ↦ |φ₁ z - φ₂ z|) volume p q := by
  simpa only [one_mul] using intervalIntegrable_abs_sub_comp (c := 1) h1 h2 hbd p q

private lemma intervalIntegrable_mollifExt_mul {τ M a : ℝ} (hτ1 : τ ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ 1)) (hg_bd : ∀ x, 0 ≤ mollifExt τ f x ∧ mollifExt τ f x ≤ M)
    (p q : ℝ) :
    IntervalIntegrable (fun x ↦ mollifExt τ f x * mollifExt τ f (a⁻¹ * x)) volume p q := by
  have hM0 : 0 ≤ M := (hg_bd 0).1.trans (hg_bd 0).2
  have hsm : AEStronglyMeasurable
      (fun x ↦ mollifExt τ f x * mollifExt τ f (a⁻¹ * x)) volume :=
    ((stronglyMeasurable_mollifExt hτ1 hf).mul
      ((stronglyMeasurable_mollifExt hτ1 hf).comp_measurable
        (measurable_const_mul a⁻¹))).aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ M ^ 2) intervalIntegrable_const hsm.restrict
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun x _ ↦ ?_))
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd x).1, abs_of_nonneg (hg_bd _).1]
  exact (mul_le_mul (hg_bd x).2 (hg_bd _).2 (hg_bd _).1 hM0).trans_eq (sq M).symm

private lemma intervalIntegrable_abs_sub_mono {h : ℝ → ℝ}
    (hint : IntervalIntegrable h volume 0 1) {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    IntervalIntegrable h volume p q := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hp hq
  exact hint.mono_set (uIcc_subset_Icc hp hq)

private lemma integral_nonneg_subinterval_le {h : ℝ → ℝ} (hnn : ∀ x, 0 ≤ h x)
    (hint : IntervalIntegrable h volume 0 1) {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    ∫ x in p..q, h x ≤ ∫ x in (0 : ℝ)..1, h x := by
  have h0p : 0 ≤ ∫ x in (0 : ℝ)..p, h x :=
    intervalIntegral.integral_nonneg hp.1 fun x _ ↦ hnn x
  have hq1 : 0 ≤ ∫ x in q..1, h x :=
    intervalIntegral.integral_nonneg hq.2 fun x _ ↦ hnn x
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_sub_mono hint ⟨le_rfl, zero_le_one⟩ hp)
    (intervalIntegrable_abs_sub_mono hint hp ⟨zero_le_one, le_rfl⟩)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_sub_mono hint hp hq)
    (intervalIntegrable_abs_sub_mono hint hq ⟨zero_le_one, le_rfl⟩)
  linarith

private lemma integral_div_sub_le_of_eq_zero {φ₁ φ₂ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h1_zero : ∀ z ≤ δ, φ₁ z = 0) (h2_zero : ∀ z ≤ δ, φ₂ z = 0)
    (h1_int : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ φ₁ z / z) volume p q)
    (h2_int : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ φ₂ z / z) volume p q)
    (h_err_int : IntervalIntegrable (fun z ↦ |φ₁ z - φ₂ z|) volume 0 1)
    {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    |(∫ z in p..q, φ₁ z / z) - ∫ z in p..q, φ₂ z / z| ≤
      δ⁻¹ * ∫ z in (0 : ℝ)..1, |φ₁ z - φ₂ z| := by
  wlog hpq : p ≤ q generalizing p q
  · have hqp : q ≤ p := (le_or_gt q p).resolve_right fun h ↦ hpq h.le
    rw [intervalIntegral.integral_symm q p, intervalIntegral.integral_symm q p,
      show (-(∫ z in q..p, φ₁ z / z)) - (-(∫ z in q..p, φ₂ z / z)) =
        -((∫ z in q..p, φ₁ z / z) - ∫ z in q..p, φ₂ z / z) by ring, abs_neg]
    exact this hq hp hqp
  rw [← intervalIntegral.integral_sub (h1_int p q) (h2_int p q), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hpq).trans ?_
  have hsub_int : IntervalIntegrable (fun z ↦ ‖φ₁ z / z - φ₂ z / z‖) volume p q :=
    ((h1_int p q).sub (h2_int p q)).norm
  have h_pt : ∀ z ∈ Icc p q, ‖φ₁ z / z - φ₂ z / z‖ ≤ δ⁻¹ * |φ₁ z - φ₂ z| := fun z _ ↦ by
    rw [Real.norm_eq_abs, ← sub_div, abs_div]
    rcases le_or_gt z δ with hzδ | hzδ
    · rw [h1_zero z hzδ, h2_zero z hzδ, sub_zero, abs_zero, zero_div]
      positivity
    · rw [abs_of_pos (hδ.trans hzδ), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hzδ.le) (abs_nonneg _)
  have hm1 := intervalIntegral.integral_mono_on hpq hsub_int
    ((intervalIntegrable_abs_sub_mono h_err_int hp hq).const_mul δ⁻¹) h_pt
  rw [intervalIntegral.integral_const_mul] at hm1
  have hm2 := integral_nonneg_subinterval_le (fun _ ↦ abs_nonneg _) h_err_int hp hq
  exact hm1.trans (mul_le_mul_of_nonneg_left hm2 (inv_nonneg.mpr hδ.le))

private lemma integral_scaled_norm_diff_le {φ₁ φ₂ : ℝ → ℝ}
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ x in (0 : ℝ)..a, |φ₁ (a⁻¹ * x) - φ₂ (a⁻¹ * x)| ≤
      ∫ u in (0 : ℝ)..1, |φ₁ u - φ₂ u| := by
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := a)
    (fun u ↦ |φ₁ u - φ₂ u|) (inv_ne_zero ha0.ne')
  simp only [mul_zero, inv_mul_cancel₀ ha0.ne', inv_inv, smul_eq_mul] at hsub
  rw [hsub]
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, |φ₁ u - φ₂ u| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  exact mul_le_of_le_one_left hnn ha1

private lemma abs_div_integral_le {g : ℝ → ℝ} {M δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hM0 : 0 ≤ M)
    (hg_zero : ∀ z ≤ δ₀, g z = 0) (hg_bd : ∀ z, 0 ≤ g z ∧ g z ≤ M)
    {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    |∫ z in p..q, g z / z| ≤ δ₀⁻¹ * M := by
  wlog hpq : p ≤ q generalizing p q
  · have hqp : q ≤ p := (le_or_gt q p).resolve_right fun h ↦ hpq h.le
    rw [intervalIntegral.integral_symm q p, abs_neg]
    exact this hq hp hqp
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ₀⁻¹ * M) fun z _ ↦ ?_).trans
    (mul_le_of_le_one_right (by positivity)
      (by rw [abs_of_nonneg (sub_nonneg.mpr hpq)]; linarith [hp.1, hq.2]))
  rw [Real.norm_eq_abs, abs_div]
  rcases le_or_gt z δ₀ with hzδ | hzδ
  · rw [hg_zero z hzδ, abs_zero, zero_div]; positivity
  · rw [abs_of_pos (hδ₀.trans hzδ), div_eq_inv_mul, abs_of_nonneg (hg_bd z).1]
    exact mul_le_mul (inv_anti₀ hδ₀ hzδ.le) (hg_bd z).2 (hg_bd z).1 (inv_nonneg.mpr hδ₀.le)

/-! ### 3. Modular Convergence & Inequality Estimates -/

private lemma mollif_norm_const_tendsto {β τ M : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc τ 1))
    (hf_pos : ∀ x ∈ Icc τ 1, 0 < f x) (hF1 : targetF τ f 1 = β / (1 - 2 * β)) {L : ℝ≥0}
    (hg_bd : ∀ x, 0 ≤ mollifExt τ f x ∧ mollifExt τ f x ≤ M)
    (hg_lip : LipschitzOnWith L (mollifExt τ f) (Ici τ)) :
    let L₀ : ℝ := β / (1 - 2 * β)
    let A : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, mollifiedPhi τ f t x
    let B : ℝ → ℝ := fun t ↦
      ∫ x in (0 : ℝ)..1, mollifiedPhi τ f t x * (∫ z in x..1, mollifiedPhi τ f t z / z)
    let C : ℝ → ℝ := fun t ↦ (2 * L₀) / (A t + Real.sqrt (A t ^ 2 + 4 * B t * L₀))
    Tendsto C (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < C t ∧ C t ≤ 2 ∧ A t * C t + B t * C t ^ 2 = L₀) ∧
      Tendsto (fun t ↦ ∫ x in (0 : ℝ)..1, |C t * mollifiedPhi τ f t x - mollifExt τ f x|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro L₀ A B C
  let δ₀ : ℝ := τ / 2
  let tmax : ℝ := min (τ / 2) ((1 - τ) / 2)
  have hf0 : ∀ x ∈ Icc τ 1, 0 ≤ f x := fun x hx ↦ (hf_pos x hx).le
  have hM0 : 0 ≤ M := (hg_bd 0).1.trans (hg_bd 0).2
  have hδ₀_pos : 0 < δ₀ := half_pos hτ0
  have hδ₀_lt_tau : δ₀ < τ := half_lt_self hτ0
  have htmax_pos : 0 < tmax := lt_min (half_pos hτ0) (half_pos (sub_pos.mpr hτ1))
  have hg_zero_δ : ∀ z ≤ δ₀, mollifExt τ f z = 0 :=
    fun _ hz ↦ mollifExt_of_lt (hz.trans_lt hδ₀_lt_tau)
  have hg_div_int := intervalIntegrable_mollifExt_div hτ0 hτ1.le hf_cont hg_bd
  have hg_int := intervalIntegrable_mollifExt hτ1.le hf_cont
  have hg_tail_cont := continuous_tail_div_id hg_div_int
  have hg_prod_int : ∀ p q : ℝ,
      IntervalIntegrable (fun x ↦ mollifExt τ f x * ∫ z in x..1, mollifExt τ f z / z)
        volume p q := fun p q ↦ (hg_int p q).mul_continuousOn hg_tail_cont.continuousOn
  have hL₀_pos : 0 < L₀ := div_pos hβ0 (by linarith)
  let A₀ : ℝ := ∫ x in (0 : ℝ)..1, mollifExt τ f x
  let B₀ : ℝ := ∫ x in (0 : ℝ)..1, mollifExt τ f x * (∫ z in x..1, mollifExt τ f z / z)
  have hA₀_pos : 0 < A₀ := by
    obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hτ1.le) hf_cont
    have h0τ : ∫ x in (0 : ℝ)..τ, mollifExt τ f x = 0 := by
      rw [intervalIntegral.integral_of_le hτ0.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ mollifExt_of_lt hx.2
    have hτ1_int : f xm * (1 - τ) ≤ ∫ x in τ..1, mollifExt τ f x := by
      have hm := intervalIntegral.integral_mono_on hτ1.le intervalIntegrable_const
        (hg_int τ 1) fun x hx ↦ by rw [mollifExt_of_mem hx]; exact isMinOn_iff.mp hmin x hx
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (1 - τ)] using hm
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 τ) (hg_int τ 1)
    have h1 : 0 < f xm * (1 - τ) := mul_pos (hf_pos xm hxm) (sub_pos.mpr hτ1)
    dsimp [A₀]; linarith
  have hB₀_nonneg : 0 ≤ B₀ := intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    mul_nonneg (hg_bd x).1 (intervalIntegral.integral_nonneg hx.2 fun z hz ↦
      div_nonneg (hg_bd z).1 (hx.1.trans hz.1))
  have hAB₀_sum : A₀ + B₀ = L₀ := by
    have hprod_0τ :
        ∫ x in (0 : ℝ)..τ, mollifExt τ f x * (1 + ∫ z in x..1, mollifExt τ f z / z) = 0 := by
      rw [intervalIntegral.integral_of_le hτ0.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [mollifExt_of_lt hx.2, zero_mul]
    have hker_int : ∀ p q : ℝ,
        IntervalIntegrable (fun x ↦ mollifExt τ f x * (1 + ∫ z in x..1, mollifExt τ f z / z))
          volume p q := fun p q ↦
      (hg_int p q).mul_continuousOn (continuousOn_const.add hg_tail_cont.continuousOn)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hker_int 0 τ) (hker_int τ 1)
    have hτ1_eq :
        ∫ x in τ..1, mollifExt τ f x * (1 + ∫ z in x..1, mollifExt τ f z / z) =
          targetF τ f 1 := by
      rw [targetF_def]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hτ1.le] at hx
      rw [mollifExt_of_mem hx, inv_one, one_mul, ← tailLogIntegral_def,
        tailLogIntegral_eq_on_Icc τ f hx]
    have hadd : A₀ + B₀ =
        ∫ x in (0 : ℝ)..1, mollifExt τ f x * (1 + ∫ z in x..1, mollifExt τ f z / z) := by
      dsimp [A₀, B₀]
      rw [← intervalIntegral.integral_add (hg_int 0 1) (hg_prod_int 0 1)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    linarith [hadd, hsplit, hprod_0τ, hτ1_eq, hF1]
  have hphi₀_div_cont : ∀ {t : ℝ}, 0 < t → t < tmax →
      Continuous fun z ↦ mollifiedPhi τ f t z / z := fun {t} ht0 htt ↦ by
    have ht1 : t < τ / 2 := htt.trans_le (min_le_left _ _)
    refine continuous_div_id_of_eq_zero_on_Iic
      (contDiff_mollifiedPhi hτ1.le hf_cont ht0).continuous hδ₀_pos fun z hz ↦ ?_
    dsimp [δ₀] at hz
    exact mollifiedPhi_eq_zero_of_le ht0 (by linarith)
  have hphi₀_L1 : ∀ {t : ℝ}, 0 < t → t < tmax →
      ∫ x in (0 : ℝ)..1, |mollifiedPhi τ f t x - mollifExt τ f x| ≤ (2 * M + (L : ℝ)) * t :=
    fun {t} ht0 htt ↦
      integral_abs_mollifiedPhi_sub_le hτ1 hf_cont hf0 hg_bd hg_lip ht0
        (htt.trans_le (min_le_left _ _)) (htt.trans_le (min_le_right _ _))
  have hphi₀_err_int : ∀ {t : ℝ}, 0 < t →
      IntervalIntegrable (fun z ↦ |mollifiedPhi τ f t z - mollifExt τ f z|) volume 0 1 :=
    fun {t} ht0 ↦ intervalIntegrable_abs_sub (B := M)
      (contDiff_mollifiedPhi hτ1.le hf_cont ht0).continuous.stronglyMeasurable
      (stronglyMeasurable_mollifExt hτ1.le hf_cont)
      (fun z ↦ abs_le.mpr ⟨by linarith [mollifiedPhi_nonneg hτ1.le hf0 ht0 z, (hg_bd z).2],
        by linarith [mollifiedPhi_le hτ1.le hf_cont (fun y ↦ (hg_bd y).2) ht0 z, (hg_bd z).1]⟩)
      0 1
  have hA_tendsto : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 A₀) := by
    refine tendsto_of_abs_sub_le_mul (K := 2 * M + (L : ℝ)) ?_
    filter_upwards [Ioo_mem_nhdsGT htmax_pos] with t ht
    have hphi_int : IntervalIntegrable (mollifiedPhi τ f t) volume 0 1 :=
      (contDiff_mollifiedPhi hτ1.le hf_cont ht.1).continuous.intervalIntegrable 0 1
    dsimp [A, A₀]
    rw [← intervalIntegral.integral_sub hphi_int (hg_int 0 1), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    simpa [Real.norm_eq_abs] using hphi₀_L1 ht.1 ht.2
  have hB_tendsto : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 B₀) := by
    let K_B : ℝ := (δ₀⁻¹ * M + M * δ₀⁻¹) * (2 * M + (L : ℝ))
    refine tendsto_of_abs_sub_le_mul (K := K_B) ?_
    filter_upwards [Ioo_mem_nhdsGT htmax_pos] with t ht
    have ht1 : t < τ / 2 := ht.2.trans_le (min_le_left _ _)
    have hphi_cont := (contDiff_mollifiedPhi hτ1.le hf_cont ht.1).continuous
    have hdiv_int : ∀ p q : ℝ,
        IntervalIntegrable (fun z ↦ mollifiedPhi τ f t z / z) volume p q :=
      fun p q ↦ (hphi₀_div_cont ht.1 ht.2).intervalIntegrable p q
    have htail_cont : Continuous fun x : ℝ ↦ ∫ z in x..1, mollifiedPhi τ f t z / z :=
      (intervalIntegral.continuous_primitive hdiv_int 1).neg.congr fun x ↦
        (intervalIntegral.integral_symm 1 x).symm
    have hB_int1 : IntervalIntegrable
        (fun x ↦ mollifiedPhi τ f t x * ∫ z in x..1, mollifiedPhi τ f t z / z) volume 0 1 :=
      (hphi_cont.mul htail_cont).intervalIntegrable 0 1
    have hzero : ∀ z ≤ δ₀, mollifiedPhi τ f t z = 0 := fun z hz ↦ by
      dsimp [δ₀] at hz; exact mollifiedPhi_eq_zero_of_le ht.1 (by linarith)
    have htail_bd : ∀ x ∈ Icc (0 : ℝ) 1, |∫ z in x..1, mollifiedPhi τ f t z / z| ≤ δ₀⁻¹ * M :=
      fun x hx ↦ abs_div_integral_le hδ₀_pos hM0 hzero
        (fun z ↦ ⟨mollifiedPhi_nonneg hτ1.le hf0 ht.1 z,
          mollifiedPhi_le hτ1.le hf_cont (fun y ↦ (hg_bd y).2) ht.1 z⟩)
        hx ⟨zero_le_one, le_rfl⟩
    have htail_err : ∀ x ∈ Icc (0 : ℝ) 1,
        |(∫ z in x..1, mollifiedPhi τ f t z / z) - ∫ z in x..1, mollifExt τ f z / z| ≤
          δ₀⁻¹ * (2 * M + (L : ℝ)) * t := fun x hx ↦
      (integral_div_sub_le_of_eq_zero hδ₀_pos hzero hg_zero_δ hdiv_int hg_div_int
        (hphi₀_err_int ht.1) hx ⟨zero_le_one, le_rfl⟩).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hphi₀_L1 ht.1 ht.2) (inv_nonneg.mpr hδ₀_pos.le))
    dsimp [B, B₀]
    rw [← intervalIntegral.integral_sub hB_int1 (hg_prod_int 0 1), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hpt_bd : ∀ x ∈ Icc (0 : ℝ) 1,
        ‖mollifiedPhi τ f t x * (∫ z in x..1, mollifiedPhi τ f t z / z) -
          mollifExt τ f x * (∫ z in x..1, mollifExt τ f z / z)‖ ≤
          (δ₀⁻¹ * M) * |mollifiedPhi τ f t x - mollifExt τ f x| +
            M * (δ₀⁻¹ * (2 * M + (L : ℝ)) * t) := fun x hx ↦ by
      rw [Real.norm_eq_abs,
        show mollifiedPhi τ f t x * (∫ z in x..1, mollifiedPhi τ f t z / z) -
            mollifExt τ f x * (∫ z in x..1, mollifExt τ f z / z) =
          (mollifiedPhi τ f t x - mollifExt τ f x) * (∫ z in x..1, mollifiedPhi τ f t z / z) +
            mollifExt τ f x *
              ((∫ z in x..1, mollifiedPhi τ f t z / z) - ∫ z in x..1, mollifExt τ f z / z) by
          ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, mul_comm (δ₀⁻¹ * M), abs_of_nonneg (hg_bd x).1]
      exact add_le_add (mul_le_mul_of_nonneg_left (htail_bd x hx) (abs_nonneg _))
        (mul_le_mul (hg_bd x).2 (htail_err x hx) (abs_nonneg _) hM0)
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hB_int1.sub (hg_prod_int 0 1)).norm
      (((hphi₀_err_int ht.1).const_mul _).add intervalIntegrable_const) hpt_bd
    rw [intervalIntegral.integral_add ((hphi₀_err_int ht.1).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, one_mul] at hm
    have h2 : (δ₀⁻¹ * M) * ∫ x in (0 : ℝ)..1, |mollifiedPhi τ f t x - mollifExt τ f x| ≤
        (δ₀⁻¹ * M) * ((2 * M + (L : ℝ)) * t) :=
      mul_le_mul_of_nonneg_left (hphi₀_L1 ht.1 ht.2) (mul_nonneg (inv_nonneg.mpr hδ₀_pos.le) hM0)
    exact hm.trans (by dsimp [K_B]; linarith)
  have hC_tendsto : Tendsto C (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hden_lim : Tendsto (fun t ↦ A t + Real.sqrt (A t ^ 2 + 4 * B t * L₀))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * L₀)) := by
      have hsq : A₀ ^ 2 + 4 * B₀ * L₀ = (A₀ + 2 * B₀) ^ 2 := by rw [← hAB₀_sum]; ring
      have hsqrt_lim : Real.sqrt (A₀ ^ 2 + 4 * B₀ * L₀) = A₀ + 2 * B₀ := by
        rw [hsq, Real.sqrt_sq (by linarith)]
      have hlim := hA_tendsto.add
        ((((hA_tendsto.pow 2).add
          ((hB_tendsto.const_mul 4).mul (tendsto_const_nhds (x := L₀))))).sqrt)
      have hval : A₀ + Real.sqrt (A₀ ^ 2 + 4 * B₀ * L₀) = 2 * L₀ := by
        rw [hsqrt_lim]; linarith [hAB₀_sum]
      rwa [hval] at hlim
    have h2L₀ : 2 * L₀ ≠ 0 := by positivity
    have hdiv := (tendsto_const_nhds (x := 2 * L₀)).div hden_lim h2L₀
    rw [div_self h2L₀] at hdiv
    exact hdiv
  have hA_pos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < A t := hA_tendsto (Ioi_mem_nhds hA₀_pos)
  have hB_nonneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ B t := by
    filter_upwards [Ioo_mem_nhdsGT htmax_pos] with t ht
    exact intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
      mul_nonneg (mollifiedPhi_nonneg hτ1.le hf0 ht.1 x)
        (intervalIntegral.integral_nonneg hx.2 fun z hz ↦
          div_nonneg (mollifiedPhi_nonneg hτ1.le hf0 ht.1 z) (hx.1.trans hz.1))
  have hC_eq_L₀_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < C t ∧ C t ≤ 2 ∧ A t * C t + B t * C t ^ 2 = L₀ := by
    filter_upwards [hA_pos_ev, hB_nonneg_ev,
      hC_tendsto (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with
      t hAt hBt hCt
    let D : ℝ := A t + Real.sqrt (A t ^ 2 + 4 * B t * L₀)
    have hD_pos : 0 < D := by
      have : 0 ≤ Real.sqrt (A t ^ 2 + 4 * B t * L₀) := Real.sqrt_nonneg _
      dsimp [D]; linarith
    have hD_sq : D ^ 2 = 2 * A t * D + 4 * B t * L₀ := by
      have hsq : Real.sqrt (A t ^ 2 + 4 * B t * L₀) ^ 2 = A t ^ 2 + 4 * B t * L₀ :=
        Real.sq_sqrt (by positivity)
      dsimp [D]; nlinarith [hsq]
    refine ⟨hCt.1, hCt.2.le, ?_⟩
    calc A t * C t + B t * C t ^ 2
        = A t * (2 * L₀ / D) + B t * (2 * L₀ / D) ^ 2 := rfl
      _ = L₀ * (2 * A t * D + 4 * B t * L₀) / D ^ 2 := by
          field_simp [hD_pos.ne']; ring
      _ = L₀ * D ^ 2 / D ^ 2 := by rw [← hD_sq]
      _ = L₀ := by field_simp [hD_pos.ne']
  have hL1 : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..1, |C t * mollifiedPhi τ f t x - mollifExt τ f x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∫ x in (0 : ℝ)..1, |C t * mollifiedPhi τ f t x - mollifExt τ f x|) ≤
          |C t - 1| * M + (2 * M + (L : ℝ)) * t := by
      filter_upwards [Ioo_mem_nhdsGT htmax_pos, hC_eq_L₀_ev] with t ht hCt
      have hphi_int : IntervalIntegrable
          (fun x ↦ |C t * mollifiedPhi τ f t x - mollifExt τ f x|) volume 0 1 :=
        intervalIntegrable_abs_sub (B := 3 * M)
          ((contDiff_mollifiedPhi hτ1.le hf_cont ht.1).continuous.const_mul
            (C t)).stronglyMeasurable
          (stronglyMeasurable_mollifExt hτ1.le hf_cont)
          (fun x ↦ by
            have hp1 := mollifiedPhi_nonneg hτ1.le hf0 ht.1 x
            have hp2 := mollifiedPhi_le hτ1.le hf_cont (fun y ↦ (hg_bd y).2) ht.1 x
            exact abs_le.mpr ⟨by linarith [mul_nonneg hCt.1.le hp1, (hg_bd x).2],
              by nlinarith [hCt.2.1, hp1, hp2, (hg_bd x).1]⟩)
          0 1
      have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
          |C t * mollifiedPhi τ f t x - mollifExt τ f x| ≤
            |C t - 1| * M + |mollifiedPhi τ f t x - mollifExt τ f x| := fun x _ ↦ by
        rw [show C t * mollifiedPhi τ f t x - mollifExt τ f x =
            (C t - 1) * mollifiedPhi τ f t x + (mollifiedPhi τ f t x - mollifExt τ f x) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have hm_phi : |mollifiedPhi τ f t x| ≤ M := by
          rw [abs_of_nonneg (mollifiedPhi_nonneg hτ1.le hf0 ht.1 x)]
          exact mollifiedPhi_le hτ1.le hf_cont (fun y ↦ (hg_bd y).2) ht.1 x
        have hm := mul_le_mul_of_nonneg_left hm_phi (abs_nonneg (C t - 1))
        exact add_le_add hm le_rfl
      have hm := intervalIntegral.integral_mono_on zero_le_one hphi_int
        (intervalIntegrable_const.add (hphi₀_err_int ht.1)) hpt
      rw [intervalIntegral.integral_add intervalIntegrable_const (hphi₀_err_int ht.1),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hm
      exact hm.trans (add_le_add le_rfl (hphi₀_L1 ht.1 ht.2))
    have hrhs : Tendsto (fun t ↦ |C t - 1| * M + (2 * M + (L : ℝ)) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ |C t - 1| * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (hC_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const M
      have h2 : Tendsto (fun t ↦ (2 * M + (L : ℝ)) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using
          (continuousWithinAt_id (s := Ioi 0) (x := 0)).tendsto.const_mul (2 * M + (L : ℝ))
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        abs_nonneg _) hle
  exact ⟨hC_tendsto, hC_eq_L₀_ev, hL1⟩

private lemma mollif_cond2_eventually {β τ B₂ M : ℝ} (hB₂ : B₂ < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc τ 1))
    (hf0 : ∀ x ∈ Icc τ 1, 0 ≤ f x)
    (hg_bd : ∀ x, 0 ≤ mollifExt τ f x ∧ mollifExt τ f x ≤ M)
    (hcond2_f : ∀ a ∈ Icc 0 1,
      |(∫ x in (0 : ℝ)..1,
          ((β - 1) + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x) *
            (∫ z in (a * x)..x, mollifExt τ f z / z)) +
          ∫ x in a..1, mollifExt τ f x / x| ≤ B₂)
    {C : ℝ → ℝ} (hC_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < C t ∧ C t ≤ 2)
    (hL1 : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..1, |C t * mollifiedPhi τ f t x - mollifExt τ f x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ Icc 0 1,
      |(∫ x in (0 : ℝ)..1,
          ((β - 1) + (β - 1) * (∫ z in x..1, (C t * mollifiedPhi τ f t z) / z) +
              C t * mollifiedPhi τ f t x) *
            (∫ z in (a * x)..x, (C t * mollifiedPhi τ f t z) / z)) +
          ∫ x in a..1, (C t * mollifiedPhi τ f t x) / x| ≤ (1 + B₂) / 2 := by
  let δ₀ : ℝ := τ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hτ0
  have hδ₀_lt_tau : δ₀ < τ := half_lt_self hτ0
  let tmax : ℝ := min (τ / 2) ((1 - τ) / 2)
  have htmax_pos : 0 < tmax := lt_min (half_pos hτ0) (half_pos (sub_pos.mpr hτ1))
  have hM0 : 0 ≤ M := (hg_bd 0).1.trans (hg_bd 0).2
  have hg_zero_δ : ∀ z ≤ δ₀, mollifExt τ f z = 0 :=
    fun _ hz ↦ mollifExt_of_lt (hz.trans_lt hδ₀_lt_tau)
  have hg_div_int := intervalIntegrable_mollifExt_div hτ0 hτ1.le hf_cont hg_bd
  have hg_tail_cont := continuous_tail_div_id hg_div_int
  let ε₂ : ℝ := (1 - B₂) / 2
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; linarith
  let K₂ : ℝ :=
    δ₀⁻¹ + (|β - 1| + |β - 1| * (δ₀⁻¹ * M) + M) * δ₀⁻¹ +
      (δ₀⁻¹ * (2 * M)) * (|β - 1| * δ₀⁻¹ + 1)
  have hK₂_pos : 0 < K₂ := by positivity
  filter_upwards [Ioo_mem_nhdsGT htmax_pos, hC_ev,
    hL1 (Iic_mem_nhds (div_pos hε₂_pos hK₂_pos))] with t ht hCt hE_small
  let φ : ℝ → ℝ := fun x ↦ C t * mollifiedPhi τ f t x
  have hphi_cont : Continuous φ :=
    (contDiff_mollifiedPhi hτ1.le hf_cont ht.1).continuous.const_mul (C t)
  have hphi_zero : ∀ z ≤ δ₀, φ z = 0 := fun z hz ↦ by
    have ht1 : t < τ / 2 := ht.2.trans_le (min_le_left _ _)
    dsimp [φ, δ₀] at hz ⊢
    rw [mollifiedPhi_eq_zero_of_le ht.1 (by linarith), mul_zero]
  have hphi_div_int : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ φ z / z) volume p q :=
    fun p q ↦ (continuous_div_id_of_eq_zero_on_Iic hphi_cont hδ₀_pos hphi_zero).intervalIntegrable
      p q
  have hphi_nn : ∀ z : ℝ, 0 ≤ φ z := fun z ↦
    mul_nonneg hCt.1.le (mollifiedPhi_nonneg hτ1.le hf0 ht.1 z)
  have hphi_bd : ∀ z : ℝ, φ z ≤ 2 * M := fun z ↦ by
    have h1 := mollifiedPhi_le hτ1.le hf_cont (fun y ↦ (hg_bd y).2) ht.1 z
    have h2 := mollifiedPhi_nonneg hτ1.le hf0 ht.1 z
    dsimp [φ]; nlinarith [hCt.2]
  have herr_int : IntervalIntegrable (fun z ↦ |φ z - mollifExt τ f z|) volume 0 1 :=
    intervalIntegrable_abs_sub (B := 3 * M) hphi_cont.stronglyMeasurable
      (stronglyMeasurable_mollifExt hτ1.le hf_cont)
      (fun z ↦ abs_le.mpr ⟨by linarith [hphi_nn z, (hg_bd z).2],
        by linarith [hphi_bd z, (hg_bd z).1]⟩)
      0 1
  let E : ℝ := ∫ z in (0 : ℝ)..1, |φ z - mollifExt τ f z|
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have htail_diff : ∀ {p q : ℝ}, p ∈ Icc 0 1 → q ∈ Icc 0 1 →
      |(∫ z in p..q, φ z / z) - ∫ z in p..q, mollifExt τ f z / z| ≤ δ₀⁻¹ * E := fun hp hq ↦
    integral_div_sub_le_of_eq_zero hδ₀_pos hphi_zero hg_zero_δ hphi_div_int hg_div_int herr_int
      hp hq
  intro a ha
  let Hφ : ℝ → ℝ := fun x ↦
    ((β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) * (∫ z in (a * x)..x, φ z / z)
  let Hg : ℝ → ℝ := fun x ↦
    ((β - 1) + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x) *
      (∫ z in (a * x)..x, mollifExt τ f z / z)
  have hHφ_int : IntervalIntegrable Hφ volume 0 1 := by
    have hP1 : Continuous fun x : ℝ ↦ ∫ z in x..1, φ z / z :=
      (intervalIntegral.continuous_primitive hphi_div_int 1).neg.congr fun x ↦
        (intervalIntegral.integral_symm 1 x).symm
    have hP0 : Continuous fun x : ℝ ↦ ∫ z in (0 : ℝ)..x, φ z / z :=
      intervalIntegral.continuous_primitive hphi_div_int 0
    have hP2 : Continuous fun x : ℝ ↦ ∫ z in (a * x)..x, φ z / z := by
      have : (fun x : ℝ ↦ ∫ z in (a * x)..x, φ z / z) =
          fun x ↦ (∫ z in (0 : ℝ)..x, φ z / z) - ∫ z in (0 : ℝ)..(a * x), φ z / z := by
        ext x
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hphi_div_int 0 (a * x)) (hphi_div_int (a * x) x)]
        ring
      rw [this]; exact hP0.sub (hP0.comp (continuous_const.mul continuous_id))
    exact (((continuous_const.add (continuous_const.mul hP1)).add hphi_cont).mul
      hP2).intervalIntegrable 0 1
  have hHg_int : IntervalIntegrable Hg volume 0 1 := by
    have hg_P0 : Continuous fun x : ℝ ↦ ∫ z in (0 : ℝ)..x, mollifExt τ f z / z :=
      intervalIntegral.continuous_primitive hg_div_int 0
    have hg_P2 : Continuous fun x : ℝ ↦ ∫ z in (a * x)..x, mollifExt τ f z / z := by
      have : (fun x : ℝ ↦ ∫ z in (a * x)..x, mollifExt τ f z / z) =
          fun x ↦ (∫ z in (0 : ℝ)..x, mollifExt τ f z / z) -
            ∫ z in (0 : ℝ)..(a * x), mollifExt τ f z / z := by
        ext x
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_div_int 0 (a * x)) (hg_div_int (a * x) x)]
        ring
      rw [this]; exact hg_P0.sub (hg_P0.comp (continuous_const.mul continuous_id))
    have hsm : AEStronglyMeasurable Hg volume :=
      (((continuous_const.add (continuous_const.mul hg_tail_cont)).stronglyMeasurable.add
        (stronglyMeasurable_mollifExt hτ1.le hf_cont)).mul
          hg_P2.stronglyMeasurable).aestronglyMeasurable
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
        (C := (|β - 1| + |β - 1| * (δ₀⁻¹ * M) + M) * (δ₀⁻¹ * M))) hsm.restrict
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_))
    have hax : a * x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ha.1 hx.1, (mul_le_of_le_one_left hx.1 ha.2).trans hx.2⟩
    rw [Real.norm_eq_abs, show Hg x = _ by rfl, abs_mul]
    refine mul_le_mul ?_
      (abs_div_integral_le hδ₀_pos hM0 hg_zero_δ hg_bd hax hx) (abs_nonneg _) (by positivity)
    calc |β - 1 + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x|
        ≤ (|β - 1| + |(β - 1) * (∫ z in x..1, mollifExt τ f z / z)|) + |mollifExt τ f x| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (|β - 1| + |β - 1| * (δ₀⁻¹ * M)) + M := by
          rw [abs_mul, abs_of_nonneg (hg_bd x).1]
          gcongr
          · exact abs_div_integral_le hδ₀_pos hM0 hg_zero_δ hg_bd hx ⟨zero_le_one, le_rfl⟩
          · exact (hg_bd x).2
  have hpt_diff : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖Hφ x - Hg x‖ ≤
        (|β - 1| + |β - 1| * (δ₀⁻¹ * M) + M) * (δ₀⁻¹ * E) +
          (δ₀⁻¹ * (2 * M)) * (|β - 1| * (δ₀⁻¹ * E) + |φ x - mollifExt τ f x|) := fun x hx ↦ by
    have hax : a * x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ha.1 hx.1, (mul_le_of_le_one_left hx.1 ha.2).trans hx.2⟩
    have h1 : |β - 1 + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x| ≤
        |β - 1| + |β - 1| * (δ₀⁻¹ * M) + M := by
      calc |β - 1 + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x|
          ≤ |β - 1| + |(β - 1) * (∫ z in x..1, mollifExt τ f z / z)| + |mollifExt τ f x| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ |β - 1| + |β - 1| * (δ₀⁻¹ * M) + M := by
            rw [abs_mul, abs_of_nonneg (hg_bd x).1]
            gcongr
            · exact abs_div_integral_le hδ₀_pos hM0 hg_zero_δ hg_bd hx ⟨zero_le_one, le_rfl⟩
            · exact (hg_bd x).2
    have h2 : |(β - 1 + (β - 1) * (∫ z in x..1, φ z / z) + φ x) -
        (β - 1 + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x)| ≤
        |β - 1| * (δ₀⁻¹ * E) + |φ x - mollifExt τ f x| := by
      rw [show (β - 1 + (β - 1) * (∫ z in x..1, φ z / z) + φ x) -
            (β - 1 + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x) =
          (β - 1) * ((∫ z in x..1, φ z / z) - ∫ z in x..1, mollifExt τ f z / z) +
            (φ x - mollifExt τ f x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (htail_diff hx ⟨zero_le_one, le_rfl⟩) (abs_nonneg _)) le_rfl
    have h3 : |∫ z in (a * x)..x, φ z / z| ≤ δ₀⁻¹ * (2 * M) :=
      abs_div_integral_le hδ₀_pos (by positivity) hphi_zero (fun z ↦ ⟨hphi_nn z, hphi_bd z⟩) hax hx
    have h4 : |(∫ z in (a * x)..x, φ z / z) - ∫ z in (a * x)..x, mollifExt τ f z / z| ≤
        δ₀⁻¹ * E := htail_diff hax hx
    rw [Real.norm_eq_abs, show Hφ x - Hg x =
        (β - 1 + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x) *
          ((∫ z in (a * x)..x, φ z / z) - ∫ z in (a * x)..x, mollifExt τ f z / z) +
        ((β - 1 + (β - 1) * (∫ z in x..1, φ z / z) + φ x) -
          (β - 1 + (β - 1) * (∫ z in x..1, mollifExt τ f z / z) + mollifExt τ f x)) *
          (∫ z in (a * x)..x, φ z / z) by dsimp [Hφ, Hg]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_comm (δ₀⁻¹ * (2 * M))]
    exact add_le_add (mul_le_mul h1 h4 (abs_nonneg _) (by positivity))
      (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
  have houter_diff : |∫ x in (0 : ℝ)..1, (Hφ x - Hg x)| ≤
      ((|β - 1| + |β - 1| * (δ₀⁻¹ * M) + M) * δ₀⁻¹ +
        (δ₀⁻¹ * (2 * M)) * (|β - 1| * δ₀⁻¹ + 1)) * E := by
    rw [← Real.norm_eq_abs]
    have hsub_int :
        IntervalIntegrable (fun x ↦ |β - 1| * (δ₀⁻¹ * E) + |φ x - mollifExt τ f x|) volume 0 1 :=
      intervalIntegrable_const.add herr_int
    have hm1 : ∫ x in (0 : ℝ)..1,
          ((|β - 1| + |β - 1| * (δ₀⁻¹ * M) + M) * (δ₀⁻¹ * E) +
            (δ₀⁻¹ * (2 * M)) * (|β - 1| * (δ₀⁻¹ * E) + |φ x - mollifExt τ f x|)) =
        (|β - 1| + |β - 1| * (δ₀⁻¹ * M) + M) * (δ₀⁻¹ * E) +
          (δ₀⁻¹ * (2 * M)) * (|β - 1| * (δ₀⁻¹ * E) + E) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hsub_int.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const herr_int,
        intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero, one_mul, one_mul]
    have hm := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one (hHφ_int.sub hHg_int).norm
        (intervalIntegrable_const.add (hsub_int.const_mul _)) hpt_diff).trans_eq hm1)
    exact hm.trans_eq (by ring)
  have htotal_diff : |((∫ x in (0 : ℝ)..1, Hφ x) + ∫ x in a..1, φ x / x) -
      ((∫ x in (0 : ℝ)..1, Hg x) + ∫ x in a..1, mollifExt τ f x / x)| ≤ ε₂ := by
    rw [show ((∫ x in (0 : ℝ)..1, Hφ x) + ∫ x in a..1, φ x / x) -
          ((∫ x in (0 : ℝ)..1, Hg x) + ∫ x in a..1, mollifExt τ f x / x) =
        (∫ x in (0 : ℝ)..1, (Hφ x - Hg x)) +
          ((∫ x in a..1, φ x / x) - ∫ x in a..1, mollifExt τ f x / x) by
        rw [intervalIntegral.integral_sub hHφ_int hHg_int]; ring]
    have hKE : K₂ * E ≤ ε₂ := by
      rw [mul_comm]; exact (le_div_iff₀ hK₂_pos).mp hE_small
    calc |(∫ x in (0 : ℝ)..1, (Hφ x - Hg x)) +
            ((∫ x in a..1, φ x / x) - ∫ x in a..1, mollifExt τ f x / x)|
        ≤ |∫ x in (0 : ℝ)..1, Hφ x - Hg x| +
            |(∫ x in a..1, φ x / x) - ∫ x in a..1, mollifExt τ f x / x| := abs_add_le _ _
      _ ≤ K₂ * E := by
          have := add_le_add houter_diff (htail_diff ha ⟨zero_le_one, le_rfl⟩)
          exact this.trans_eq (by dsimp [K₂]; ring)
      _ ≤ ε₂ := hKE
  have hbase := hcond2_f a ha
  have htri := abs_add_le (((∫ x in (0 : ℝ)..1, Hφ x) + ∫ x in a..1, φ x / x) -
    ((∫ x in (0 : ℝ)..1, Hg x) + ∫ x in a..1, mollifExt τ f x / x))
    ((∫ x in (0 : ℝ)..1, Hg x) + ∫ x in a..1, mollifExt τ f x / x)
  rw [sub_add_cancel] at htri
  dsimp [φ, Hφ, Hg, ε₂] at htri htotal_diff
  linarith

private lemma mollif_cond1_ibp {β τ t δ₀ a : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt_cut : δ₀ < τ - t)
    (ha_gt_cut : τ - t < a) {φ : ℝ → ℝ} (hphi_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hphi_zero_cut : ∀ z ≤ τ - t, φ z = 0) :
    ∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
        (1 + ∫ z in (a⁻¹ * x)..1, φ z / z) =
      a * φ a + (∫ x in δ₀..a, φ x * φ (a⁻¹ * x)) -
        β * ∫ x in δ₀..a, φ x * (1 + ∫ z in (a⁻¹ * x)..1, φ z / z) := by
  have ha_pos : 0 < a := hδ₀_pos.trans (hδ₀_lt_cut.trans ha_gt_cut)
  have hδ₀_le_a : δ₀ ≤ a := (hδ₀_lt_cut.trans ha_gt_cut).le
  have hphi_zero_δ : ∀ z ≤ δ₀, φ z = 0 := fun z hz ↦ hphi_zero_cut z (hz.trans hδ₀_lt_cut.le)
  have hphi_cont : Continuous φ := hphi_smooth.continuous
  have hphi_diff : Differentiable ℝ φ := hphi_smooth.differentiable (by simp)
  have hphi'_cont : Continuous (deriv φ) := hphi_smooth.continuous_deriv (by simp)
  have hphi_div_cont : Continuous fun z ↦ φ z / z :=
    continuous_div_id_of_eq_zero_on_Iic hphi_cont hδ₀_pos hphi_zero_δ
  have hphi_div_int : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ φ z / z) volume p q :=
    fun p q ↦ hphi_div_cont.intervalIntegrable p q
  let Pφ : ℝ → ℝ := fun u ↦ ∫ z in u..1, φ z / z
  have hPφ_cont : Continuous Pφ :=
    (intervalIntegral.continuous_primitive hphi_div_int 1).neg.congr fun u ↦
      (intervalIntegral.integral_symm 1 u).symm
  have hPφ_deriv : ∀ u : ℝ, HasDerivAt Pφ (-φ u / u) u := fun u ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_left (hphi_div_int u 1)
      hphi_div_cont.stronglyMeasurable.stronglyMeasurableAtFilter hphi_div_cont.continuousAt
    change HasDerivAt Pφ (-(φ u / u)) u at hd
    simpa [neg_div] using hd
  let v : ℝ → ℝ := fun x ↦ x * (1 + Pφ (a⁻¹ * x))
  let v' : ℝ → ℝ := fun x ↦ 1 + Pφ (a⁻¹ * x) - φ (a⁻¹ * x)
  have hv_deriv : ∀ x ∈ uIcc δ₀ a, HasDerivAt v (v' x) x := fun x hx ↦ by
    rw [uIcc_of_le hδ₀_le_a] at hx
    have hx0 : 0 < x := hδ₀_pos.trans_le hx.1
    have hP := (hPφ_deriv (a⁻¹ * x)).comp x (by simpa using (hasDerivAt_id x).const_mul a⁻¹)
    refine ((hasDerivAt_id x).mul (hP.const_add 1)).congr_deriv ?_
    dsimp [v']; field_simp [ha_pos.ne', hx0.ne']; ring
  have hv'_cont : Continuous v' :=
    (continuous_const.add (hPφ_cont.comp (continuous_const.mul continuous_id))).sub
      (hphi_cont.comp (continuous_const.mul continuous_id))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hphi_diff x).hasDerivAt) hv_deriv (hphi'_cont.intervalIntegrable δ₀ a)
    (hv'_cont.intervalIntegrable δ₀ a)
  have hv_a : v a = a := by
    dsimp [v, Pφ]
    rw [inv_mul_cancel₀ ha_pos.ne', intervalIntegral.integral_same, add_zero, mul_one]
  have h_int_0δ :
      ∫ x in (0 : ℝ)..δ₀, (deriv φ x * x - (β - 1) * φ x) * (1 + Pφ (a⁻¹ * x)) = 0 := by
    rw [intervalIntegral.integral_of_le hδ₀_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx_lt : x < τ - t := hx.2.trans hδ₀_lt_cut
    rw [deriv_eq_zero_of_eq_zero_on_Iic hphi_zero_cut hx_lt,
      hphi_zero_cut x hx_lt.le, zero_mul, mul_zero, sub_self, zero_mul]
  have h_integrand_int : ∀ p q : ℝ, IntervalIntegrable
      (fun x ↦ (deriv φ x * x - (β - 1) * φ x) * (1 + Pφ (a⁻¹ * x))) volume p q :=
    fun p q ↦ (((hphi'_cont.mul continuous_id).sub (continuous_const.mul hphi_cont)).mul
      (continuous_const.add
        (hPφ_cont.comp (continuous_const.mul continuous_id)))).intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (h_integrand_int 0 δ₀)
    (h_integrand_int δ₀ a), h_int_0δ, zero_add]
  have hsub_eq : (fun x ↦ (deriv φ x * x - (β - 1) * φ x) * (1 + Pφ (a⁻¹ * x))) =
      fun x ↦ deriv φ x * v x - (β - 1) * (φ x * (1 + Pφ (a⁻¹ * x))) := by
    ext x; dsimp [v]; ring
  have hker_int : IntervalIntegrable (fun x ↦ φ x * (1 + Pφ (a⁻¹ * x))) volume δ₀ a :=
    (hphi_cont.mul (continuous_const.add
      (hPφ_cont.comp (continuous_const.mul continuous_id)))).intervalIntegrable δ₀ a
  have hconv_int : IntervalIntegrable (fun x ↦ φ x * φ (a⁻¹ * x)) volume δ₀ a :=
    (hphi_cont.mul (hphi_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable δ₀ a
  have hv'_split : ∫ x in δ₀..a, φ x * v' x =
      (∫ x in δ₀..a, φ x * (1 + Pφ (a⁻¹ * x))) - ∫ x in δ₀..a, φ x * φ (a⁻¹ * x) := by
    rw [show ∫ x in δ₀..a, φ x * v' x =
          ∫ x in δ₀..a, (φ x * (1 + Pφ (a⁻¹ * x)) - φ x * φ (a⁻¹ * x)) from
        intervalIntegral.integral_congr fun x _ ↦ by dsimp [v']; ring,
      intervalIntegral.integral_sub hker_int hconv_int]
  have h_dv_int : IntervalIntegrable (fun x ↦ deriv φ x * v x) volume δ₀ a :=
    (hphi'_cont.mul (continuous_id.mul (continuous_const.add
      (hPφ_cont.comp (continuous_const.mul continuous_id))))).intervalIntegrable δ₀ a
  rw [hphi_zero_δ δ₀ le_rfl, hv_a, zero_mul, sub_zero] at hibp
  have hibp' : ∫ x in δ₀..a, deriv φ x * v x = a * φ a - ∫ x in δ₀..a, φ x * v' x := by
    linarith [hibp]
  rw [hsub_eq, intervalIntegral.integral_sub h_dv_int (hker_int.const_mul (β - 1)),
    intervalIntegral.integral_const_mul, hibp', hv'_split]
  ring

private lemma mollif_cond1_reg3 {β τ M t C a ε₁ : ℝ} {L : ℝ≥0}
    (hβ0 : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hc_pos : 0 < cParam β τ)
    (ht0 : 0 < t) (ht1 : t < τ / 2) (ha_reg3 : τ + t < a) (ha_le1 : a ≤ 1)
    (hCt : 0 < C ∧ C ≤ 2) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc τ 1))
    (hf0 : ∀ x ∈ Icc τ 1, 0 ≤ f x)
    (hg_bd : ∀ x, 0 ≤ mollifExt τ f x ∧ mollifExt τ f x ≤ M)
    (hg_lip : LipschitzOnWith L (mollifExt τ f) (Ici τ))
    (hcond1_f : a * f a + (∫ x in τ..a, f x * f (a⁻¹ * x)) - β * targetF τ f a = cParam β τ)
    (hreg3_a : |C - 1| * M + (L : ℝ) * t ≤ ε₁ / 2)
    (hreg3_E : (2 * M + M + β * (1 + (τ / 2)⁻¹ * (2 * M) + M * (τ / 2)⁻¹)) *
      (∫ z in (0 : ℝ)..1, |C * mollifiedPhi τ f t z - mollifExt τ f z|) ≤ ε₁ / 2)
    (hε₁_eq : ε₁ = (1 - cParam β τ) / 2) :
    |(a * (C * mollifiedPhi τ f t a) +
        ∫ x in (τ / 2)..a, (C * mollifiedPhi τ f t x) * (C * mollifiedPhi τ f t (a⁻¹ * x))) -
      β * ∫ x in (τ / 2)..a, (C * mollifiedPhi τ f t x) *
        (1 + ∫ z in (a⁻¹ * x)..1, (C * mollifiedPhi τ f t z) / z)| ≤ (1 + cParam β τ) / 2 := by
  let δ₀ : ℝ := τ / 2
  let φ : ℝ → ℝ := fun x ↦ C * mollifiedPhi τ f t x
  let E : ℝ := ∫ z in (0 : ℝ)..1, |φ z - mollifExt τ f z|
  let Pφ : ℝ → ℝ := fun u ↦ ∫ z in u..1, φ z / z
  have hM0 : 0 ≤ M := (hg_bd 0).1.trans (hg_bd 0).2
  have hδ₀_pos : 0 < δ₀ := half_pos hτ0
  have hδ₀_lt_tau : δ₀ < τ := half_lt_self hτ0
  have hδ₀_lt_cut : δ₀ < τ - t := by dsimp [δ₀]; linarith
  have ha_mem : a ∈ Icc τ 1 := ⟨by linarith, ha_le1⟩
  have ha_pos : 0 < a := hτ0.trans_le ha_mem.1
  have hδ₀_le_a : δ₀ ≤ a := hδ₀_lt_tau.le.trans ha_mem.1
  have ha_pos1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha_pos.le, ha_le1⟩
  have hδ₀_mem : δ₀ ∈ Icc (0 : ℝ) 1 := ⟨hδ₀_pos.le, hδ₀_le_a.trans ha_le1⟩
  have hphi_cont : Continuous φ :=
    (contDiff_mollifiedPhi hτ1.le hf_cont ht0).continuous.const_mul C
  have hphi_zero_δ : ∀ z ≤ δ₀, φ z = 0 := fun z hz ↦ by
    dsimp [φ, δ₀] at hz ⊢; rw [mollifiedPhi_eq_zero_of_le ht0 (by linarith), mul_zero]
  have hphi_div_int : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ φ z / z) volume p q := fun p q ↦
    (continuous_div_id_of_eq_zero_on_Iic hphi_cont hδ₀_pos hphi_zero_δ).intervalIntegrable p q
  have hphi_nn : ∀ z : ℝ, 0 ≤ φ z := fun z ↦
    mul_nonneg hCt.1.le (mollifiedPhi_nonneg hτ1.le hf0 ht0 z)
  have hphi_bd : ∀ z : ℝ, φ z ≤ 2 * M := fun z ↦ by
    have h1 := mollifiedPhi_le hτ1.le hf_cont (fun y ↦ (hg_bd y).2) ht0 z
    have h2 := mollifiedPhi_nonneg hτ1.le hf0 ht0 z
    dsimp [φ]; nlinarith [hCt.2]
  have hg_zero_δ : ∀ z ≤ δ₀, mollifExt τ f z = 0 :=
    fun _ hz ↦ mollifExt_of_lt (hz.trans_lt hδ₀_lt_tau)
  have hg_div_int := intervalIntegrable_mollifExt_div hτ0 hτ1.le hf_cont hg_bd
  have hg_int := intervalIntegrable_mollifExt hτ1.le hf_cont
  have hg_tail_cont := continuous_tail_div_id hg_div_int
  have hPφ_cont : Continuous Pφ := continuous_tail_div_id hphi_div_int
  have herr_int : IntervalIntegrable (fun z ↦ |φ z - mollifExt τ f z|) volume 0 1 :=
    intervalIntegrable_abs_sub (B := 3 * M) hphi_cont.stronglyMeasurable
      (stronglyMeasurable_mollifExt hτ1.le hf_cont)
      (fun z ↦ abs_le.mpr ⟨by linarith [hphi_nn z, (hg_bd z).2],
        by linarith [hphi_bd z, (hg_bd z).1]⟩)
      0 1
  have htail_diff : ∀ {p q : ℝ}, p ∈ Icc 0 1 → q ∈ Icc 0 1 →
      |(∫ z in p..q, φ z / z) - ∫ z in p..q, mollifExt τ f z / z| ≤ δ₀⁻¹ * E := fun hp hq ↦
    integral_div_sub_le_of_eq_zero hδ₀_pos hphi_zero_δ hg_zero_δ hphi_div_int hg_div_int herr_int
      hp hq
  have hlead_diff : |a * φ a - a * f a| ≤ |C - 1| * M + (L : ℝ) * t := by
    rw [← mul_sub, abs_mul, abs_of_pos ha_pos]
    have h_abs_phi : |mollifiedPhi τ f t a| ≤ M := by
      rw [abs_of_nonneg (mollifiedPhi_nonneg hτ1.le hf0 ht0 a)]
      exact mollifiedPhi_le hτ1.le hf_cont (fun y ↦ (hg_bd y).2) ht0 a
    have h1 := mul_le_mul_of_nonneg_left h_abs_phi (abs_nonneg (C - 1))
    have h2 := abs_mollifiedPhi_sub_le_of_ge hτ1.le hf_cont hg_lip ht0 ha_reg3.le
    have hm : |φ a - f a| ≤ |C - 1| * M + (L : ℝ) * t := by
      dsimp [φ]
      rw [show C * mollifiedPhi τ f t a - f a =
          (C - 1) * mollifiedPhi τ f t a + (mollifiedPhi τ f t a - mollifExt τ f a) by
          rw [mollifExt_of_mem ha_mem]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add h1 h2
    exact (mul_le_mul_of_nonneg_right ha_le1 (abs_nonneg _)).trans (by simpa using hm)
  have hg_conv_eq : ∫ x in δ₀..a, mollifExt τ f x * mollifExt τ f (a⁻¹ * x) =
      ∫ x in τ..a, f x * f (a⁻¹ * x) := by
    have hint_g1 := intervalIntegrable_mollifExt_mul (a := a) hτ1.le hf_cont hg_bd δ₀ τ
    have hint_g2 := intervalIntegrable_mollifExt_mul (a := a) hτ1.le hf_cont hg_bd τ a
    have hz : ∫ x in δ₀..τ, mollifExt τ f x * mollifExt τ f (a⁻¹ * x) = 0 := by
      rw [intervalIntegral.integral_of_le hδ₀_lt_tau.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [mollifExt_of_lt hx.2, zero_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2, hz, zero_add]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha_mem.1] at hx
    obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 ha_mem hx
    rw [mollifExt_of_mem hx1, mollifExt_of_mem hax1]
  have hg_F_eq :
      ∫ x in δ₀..a, mollifExt τ f x * (1 + ∫ z in (a⁻¹ * x)..1, mollifExt τ f z / z) =
        targetF τ f a := by
    have hg_tail_P : Continuous fun x : ℝ ↦ 1 + ∫ z in (a⁻¹ * x)..1, mollifExt τ f z / z :=
      continuous_const.add (hg_tail_cont.comp (continuous_const.mul continuous_id))
    have hz : ∫ x in δ₀..τ, mollifExt τ f x * (1 + ∫ z in (a⁻¹ * x)..1, mollifExt τ f z / z) =
        0 := by
      rw [intervalIntegral.integral_of_le hδ₀_lt_tau.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [mollifExt_of_lt hx.2, zero_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hg_int δ₀ τ).mul_continuousOn hg_tail_P.continuousOn)
        ((hg_int τ a).mul_continuousOn hg_tail_P.continuousOn), hz, zero_add, targetF_def]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha_mem.1] at hx
    obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 ha_mem hx
    rw [mollifExt_of_mem hx1, ← tailLogIntegral_def, tailLogIntegral_eq_on_Icc τ f hax1]
  have hconv_diff : |(∫ x in δ₀..a, φ x * φ (a⁻¹ * x)) -
      ∫ x in τ..a, f x * f (a⁻¹ * x)| ≤ (2 * M + M) * E := by
    have hint1 : IntervalIntegrable (fun x ↦ φ x * φ (a⁻¹ * x)) volume δ₀ a :=
      (hphi_cont.mul (hphi_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable δ₀ a
    have hint2 := intervalIntegrable_mollifExt_mul (a := a) hτ1.le hf_cont hg_bd δ₀ a
    rw [← hg_conv_eq, ← intervalIntegral.integral_sub hint1 hint2, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hδ₀_le_a).trans ?_
    have hpt : ∀ x ∈ Icc δ₀ a,
        ‖φ x * φ (a⁻¹ * x) - mollifExt τ f x * mollifExt τ f (a⁻¹ * x)‖ ≤
          (2 * M) * |φ x - mollifExt τ f x| + M * |φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)| :=
      fun x _ ↦ by
        rw [Real.norm_eq_abs, show φ x * φ (a⁻¹ * x) - mollifExt τ f x * mollifExt τ f (a⁻¹ * x) =
            (φ x - mollifExt τ f x) * φ (a⁻¹ * x) +
              mollifExt τ f x * (φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (φ x - mollifExt τ f x) (φ (a⁻¹ * x)),
          abs_mul (mollifExt τ f x) (φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)),
          abs_of_nonneg (hphi_nn _), abs_of_nonneg (hg_bd x).1, mul_comm (2 * M)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hphi_bd _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hg_bd x).2 (abs_nonneg _))
    have herr_a :
        IntervalIntegrable (fun x ↦ |φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)|) volume 0 a :=
      intervalIntegrable_abs_sub_comp (B := 3 * M) hphi_cont.stronglyMeasurable
        (stronglyMeasurable_mollifExt hτ1.le hf_cont)
        (fun z ↦ abs_le.mpr ⟨by linarith [hphi_nn z, (hg_bd z).2],
          by linarith [hphi_bd z, (hg_bd z).1]⟩)
        0 a
    have h0a : (0 : ℝ) ∈ uIcc 0 a := by
      rw [uIcc_of_le ha_pos.le]; exact ⟨le_rfl, ha_pos.le⟩
    have hδa : δ₀ ∈ uIcc 0 a := by
      rw [uIcc_of_le ha_pos.le]; exact ⟨hδ₀_pos.le, hδ₀_le_a⟩
    have haa : a ∈ uIcc 0 a := by
      rw [uIcc_of_le ha_pos.le]; exact ⟨ha_pos.le, le_rfl⟩
    have herr_a_sub :
        IntervalIntegrable (fun x ↦ |φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)|) volume δ₀ a :=
      herr_a.mono_set (uIcc_subset_Icc hδa haa)
    have hm := intervalIntegral.integral_mono_on hδ₀_le_a (hint1.sub hint2).norm
      (((intervalIntegrable_abs_sub_mono herr_int hδ₀_mem ha_pos1).const_mul (2 * M)).add
        (herr_a_sub.const_mul M)) hpt
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_abs_sub_mono herr_int hδ₀_mem ha_pos1).const_mul (2 * M))
        (herr_a_sub.const_mul M),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have hsub1 : ∫ x in δ₀..a, |φ x - mollifExt τ f x| ≤ E :=
      integral_nonneg_subinterval_le (fun _ ↦ abs_nonneg _) herr_int hδ₀_mem ha_pos1
    have hsub2 : ∫ x in δ₀..a, |φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)| ≤ E := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (herr_a.mono_set (uIcc_subset_Icc h0a hδa)) herr_a_sub
      have h0δ : 0 ≤ ∫ x in (0 : ℝ)..δ₀, |φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)| :=
        intervalIntegral.integral_nonneg hδ₀_pos.le fun _ _ ↦ abs_nonneg _
      exact (by linarith : ∫ x in δ₀..a, |φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)| ≤
          ∫ x in (0 : ℝ)..a, |φ (a⁻¹ * x) - mollifExt τ f (a⁻¹ * x)|).trans
        (integral_scaled_norm_diff_le ha_pos ha_le1)
    exact hm.trans (by
      have h_le1 := mul_le_mul_of_nonneg_left hsub1 (by positivity : 0 ≤ 2 * M)
      have h_le2 := mul_le_mul_of_nonneg_left hsub2 hM0
      linarith)
  have hF_diff : |β * (∫ x in δ₀..a, φ x * (1 + Pφ (a⁻¹ * x))) - β * targetF τ f a| ≤
      β * (1 + δ₀⁻¹ * (2 * M) + M * δ₀⁻¹) * E := by
    have hint1 : IntervalIntegrable (fun x ↦ φ x * (1 + Pφ (a⁻¹ * x))) volume δ₀ a :=
      (hphi_cont.mul (continuous_const.add
        (hPφ_cont.comp (continuous_const.mul continuous_id)))).intervalIntegrable δ₀ a
    have hint2 : IntervalIntegrable
        (fun x ↦ mollifExt τ f x * (1 + ∫ z in (a⁻¹ * x)..1, mollifExt τ f z / z)) volume δ₀ a :=
      (hg_int δ₀ a).mul_continuousOn (continuous_const.add
        (hg_tail_cont.comp (continuous_const.mul continuous_id))).continuousOn
    rw [← hg_F_eq, ← mul_sub, abs_mul, abs_of_pos hβ0, ← intervalIntegral.integral_sub hint1 hint2]
    have hm1 : |∫ x in δ₀..a, (φ x * (1 + Pφ (a⁻¹ * x)) -
          mollifExt τ f x * (1 + ∫ z in (a⁻¹ * x)..1, mollifExt τ f z / z))| ≤
        (1 + δ₀⁻¹ * (2 * M) + M * δ₀⁻¹) * E := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hδ₀_le_a).trans ?_
      have hpt : ∀ x ∈ Icc δ₀ a,
          ‖φ x * (1 + Pφ (a⁻¹ * x)) -
              mollifExt τ f x * (1 + ∫ z in (a⁻¹ * x)..1, mollifExt τ f z / z)‖ ≤
            (1 + δ₀⁻¹ * (2 * M)) * |φ x - mollifExt τ f x| + M * (δ₀⁻¹ * E) := fun x hx ↦ by
        have hax_mem : a⁻¹ * x ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg (inv_nonneg.mpr ha_pos.le) (hδ₀_pos.le.trans hx.1),
            by rw [mul_comm]; exact mul_inv_le_one_of_le₀ hx.2 ha_pos.le⟩
        rw [Real.norm_eq_abs, show φ x * (1 + Pφ (a⁻¹ * x)) -
              mollifExt τ f x * (1 + ∫ z in (a⁻¹ * x)..1, mollifExt τ f z / z) =
            (φ x - mollifExt τ f x) * (1 + Pφ (a⁻¹ * x)) +
              mollifExt τ f x * (Pφ (a⁻¹ * x) - ∫ z in (a⁻¹ * x)..1, mollifExt τ f z / z) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hg_bd x).1, mul_comm (1 + δ₀⁻¹ * (2 * M))]
        refine add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le 1 _).trans ?_) (abs_nonneg _))
          (mul_le_mul (hg_bd x).2 (htail_diff hax_mem ⟨zero_le_one, le_rfl⟩) (abs_nonneg _) hM0)
        rw [abs_one]; gcongr
        exact abs_div_integral_le hδ₀_pos (by positivity) hphi_zero_δ
          (fun z ↦ ⟨hphi_nn z, hphi_bd z⟩) hax_mem ⟨zero_le_one, le_rfl⟩
      have hm := intervalIntegral.integral_mono_on hδ₀_le_a (hint1.sub hint2).norm
        (((intervalIntegrable_abs_sub_mono herr_int hδ₀_mem ha_pos1).const_mul
          (1 + δ₀⁻¹ * (2 * M))).add intervalIntegrable_const) hpt
      rw [intervalIntegral.integral_add
          ((intervalIntegrable_abs_sub_mono herr_int hδ₀_mem ha_pos1).const_mul _)
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
      have hsub1 : ∫ x in δ₀..a, |φ x - mollifExt τ f x| ≤ E :=
        integral_nonneg_subinterval_le (fun _ ↦ abs_nonneg _) herr_int hδ₀_mem ha_pos1
      have h_le1 := mul_le_mul_of_nonneg_left hsub1 (by positivity : 0 ≤ 1 + δ₀⁻¹ * (2 * M))
      have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
      have h_le2 := mul_le_mul_of_nonneg_right (by linarith [ha_le1, hδ₀_pos] : a - δ₀ ≤ 1)
        (mul_nonneg hM0 (mul_nonneg (inv_nonneg.mpr hδ₀_pos.le) hE_nn))
      linarith
    exact (mul_le_mul_of_nonneg_left hm1 hβ0.le).trans_eq (by ring)
  have htot : |(a * φ a + (∫ x in δ₀..a, φ x * φ (a⁻¹ * x)) -
        β * ∫ x in δ₀..a, φ x * (1 + Pφ (a⁻¹ * x))) - cParam β τ| ≤ ε₁ := by
    rw [← hcond1_f, show (a * φ a + (∫ x in δ₀..a, φ x * φ (a⁻¹ * x)) -
          β * ∫ x in δ₀..a, φ x * (1 + Pφ (a⁻¹ * x))) -
        (a * f a + (∫ x in τ..a, f x * f (a⁻¹ * x)) - β * targetF τ f a) =
        (a * φ a - a * f a) +
          ((∫ x in δ₀..a, φ x * φ (a⁻¹ * x)) - ∫ x in τ..a, f x * f (a⁻¹ * x)) -
          (β * (∫ x in δ₀..a, φ x * (1 + Pφ (a⁻¹ * x))) - β * targetF τ f a) by ring]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hK_tot : (2 * M + M) * E + β * (1 + δ₀⁻¹ * (2 * M) + M * δ₀⁻¹) * E ≤ ε₁ / 2 :=
      (by dsimp [δ₀, E]; ring :
        (2 * M + M) * E + β * (1 + δ₀⁻¹ * (2 * M) + M * δ₀⁻¹) * E =
          (2 * M + M + β * (1 + (τ / 2)⁻¹ * (2 * M) + M * (τ / 2)⁻¹)) * E).symm ▸ hreg3_E
    linarith [hlead_diff, hconv_diff, hF_diff]
  have htri := abs_add_le ((a * φ a + (∫ x in δ₀..a, φ x * φ (a⁻¹ * x)) -
    β * ∫ x in δ₀..a, φ x * (1 + Pφ (a⁻¹ * x))) - cParam β τ) (cParam β τ)
  rw [sub_add_cancel, abs_of_pos hc_pos] at htri
  dsimp [φ, δ₀, Pφ] at htri ⊢
  linarith [htot, hε₁_eq]

private lemma mollif_cond1_eventually {β τ M : ℝ} (hβ0 : 0 < β)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hc_pos : 0 < cParam β τ) (hc_lt1 : cParam β τ < 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc τ 1)) (hf_pos : ∀ x ∈ Icc τ 1, 0 < f x)
    (hτ_fτ : τ * f τ = cParam β τ)
    (hcond1_f : ∀ a ∈ Icc τ 1,
      a * f a + (∫ x in τ..a, f x * f (a⁻¹ * x)) - β * targetF τ f a = cParam β τ)
    {L : ℝ≥0} (hg_bd : ∀ x, 0 ≤ mollifExt τ f x ∧ mollifExt τ f x ≤ M)
    (hg_lip : LipschitzOnWith L (mollifExt τ f) (Ici τ))
    {C : ℝ → ℝ} (hC_tendsto : Tendsto C (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hC_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < C t ∧ C t ≤ 2)
    (hL1 : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..1, |C t * mollifiedPhi τ f t x - mollifExt τ f x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ Icc 0 1,
      |∫ x in (0 : ℝ)..a,
          (deriv (fun x ↦ C t * mollifiedPhi τ f t x) x * x -
              (β - 1) * (C t * mollifiedPhi τ f t x)) *
            (1 + ∫ z in (a⁻¹ * x)..1, (C t * mollifiedPhi τ f t z) / z)| ≤
        (1 + cParam β τ) / 2 := by
  let δ₀ : ℝ := τ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hτ0
  let tmax : ℝ := min (τ / 2) ((1 - τ) / 2)
  have htmax_pos : 0 < tmax := lt_min (half_pos hτ0) (half_pos (sub_pos.mpr hτ1))
  have hf0 : ∀ x ∈ Icc τ 1, 0 ≤ f x := fun x hx ↦ (hf_pos x hx).le
  have hM0 : 0 ≤ M := (hg_bd 0).1.trans (hg_bd 0).2
  let ε₁ : ℝ := (1 - cParam β τ) / 2
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith
  let K_reg2 : ℝ := (2 * M) ^ 2 * 2 + β * (2 * M) * (1 + δ₀⁻¹ * (2 * M)) * 2
  let K_reg3_E : ℝ := 2 * M + M + β * (1 + δ₀⁻¹ * (2 * M) + M * δ₀⁻¹)
  have h_t_ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |(τ + t) * C t * (f τ + 2 * (L : ℝ) * t) - cParam β τ| ≤ ε₁ / 2 := by
    have hlim : Tendsto (fun t : ℝ ↦ (τ + t) * C t * (f τ + 2 * (L : ℝ) * t))
        (𝓝[>] (0 : ℝ)) (𝓝 (cParam β τ)) := by
      have ht0_lim : Tendsto (fun t : ℝ ↦ τ + t) (𝓝[>] (0 : ℝ)) (𝓝 τ) := by
        simpa using (tendsto_const_nhds (x := τ)).add
          (continuousWithinAt_id (s := Ioi 0) (x := 0)).tendsto
      have hf_lim : Tendsto (fun t : ℝ ↦ f τ + 2 * (L : ℝ) * t) (𝓝[>] (0 : ℝ)) (𝓝 (f τ)) := by
        simpa using (tendsto_const_nhds (x := f τ)).add
          ((continuousWithinAt_id (s := Ioi 0) (x := 0)).tendsto.const_mul (2 * (L : ℝ)))
      simpa [mul_one, hτ_fτ] using (ht0_lim.mul hC_tendsto).mul hf_lim
    exact hlim (Metric.closedBall_mem_nhds (cParam β τ) (half_pos hε₁_pos))
  have h_t_ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), K_reg2 * t ≤ ε₁ / 2 := by
    rcases eq_or_lt_of_le (show 0 ≤ K_reg2 by positivity) with hK0 | hKpos
    · exact Eventually.of_forall fun t ↦ by rw [← hK0, zero_mul]; positivity
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (half_pos hε₁_pos) hKpos)] with t ht
      exact (le_div_iff₀' hKpos).mp ht.2.le
  have h_t_ev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |C t - 1| * M + (L : ℝ) * t ≤ ε₁ / 2 := by
    have hlim : Tendsto (fun t ↦ |C t - 1| * M + (L : ℝ) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ |C t - 1| * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (hC_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const M
      have h2 : Tendsto (fun t ↦ (L : ℝ) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (continuousWithinAt_id (s := Ioi 0) (x := 0)).tendsto.const_mul (L : ℝ)
      simpa using h1.add h2
    exact hlim (Iic_mem_nhds (half_pos hε₁_pos))
  have hK3E_pos : 0 < K_reg3_E := by
    have : 0 < M := lt_of_lt_of_le (hf_pos τ ⟨le_rfl, hτ1.le⟩)
      (by simpa [mollifExt_of_mem ⟨le_rfl, hτ1.le⟩] using (hg_bd τ).2)
    dsimp [K_reg3_E]; positivity
  filter_upwards [Ioo_mem_nhdsGT htmax_pos, hC_ev, h_t_ev1, h_t_ev2, h_t_ev3,
    hL1 (Iic_mem_nhds (div_pos (half_pos hε₁_pos) hK3E_pos))] with
    t ht hCt hreg2_a hreg2_b hreg3_a hreg3_E
  let φ : ℝ → ℝ := fun x ↦ C t * mollifiedPhi τ f t x
  have ht1 : t < τ / 2 := ht.2.trans_le (min_le_left _ _)
  have hδ₀_lt_cut : δ₀ < τ - t := by dsimp [δ₀]; linarith
  have hphi_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_const.mul (contDiff_mollifiedPhi hτ1.le hf_cont ht.1)
  have hphi_cont : Continuous φ := hphi_smooth.continuous
  have hphi_zero_cut : ∀ z ≤ τ - t, φ z = 0 := fun z hz ↦ by
    dsimp [φ]; rw [mollifiedPhi_eq_zero_of_le ht.1 hz, mul_zero]
  have hphi_zero_δ : ∀ z ≤ δ₀, φ z = 0 := fun z hz ↦ hphi_zero_cut z (hz.trans hδ₀_lt_cut.le)
  have hphi_div_int : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ φ z / z) volume p q := fun p q ↦
    (continuous_div_id_of_eq_zero_on_Iic hphi_cont hδ₀_pos hphi_zero_δ).intervalIntegrable p q
  have hphi_nn : ∀ z : ℝ, 0 ≤ φ z := fun z ↦
    mul_nonneg hCt.1.le (mollifiedPhi_nonneg hτ1.le hf0 ht.1 z)
  have hphi_bd : ∀ z : ℝ, φ z ≤ 2 * M := fun z ↦ by
    have h1 := mollifiedPhi_le hτ1.le hf_cont (fun y ↦ (hg_bd y).2) ht.1 z
    have h2 := mollifiedPhi_nonneg hτ1.le hf0 ht.1 z
    dsimp [φ]; nlinarith [hCt.2]
  intro a ha
  rcases le_or_gt a (τ - t) with ha_reg1 | ha_gt_cut
  · have hz : ∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
        (1 + ∫ z in (a⁻¹ * x)..1, φ z / z) = 0 := by
      rw [intervalIntegral.integral_of_le ha.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_lt : x < τ - t := hx.2.trans_le ha_reg1
      rw [deriv_eq_zero_of_eq_zero_on_Iic hphi_zero_cut hx_lt,
        hphi_zero_cut x hx_lt.le, zero_mul, mul_zero, sub_self, zero_mul]
    change |∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
        (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)| ≤ (1 + cParam β τ) / 2
    rw [hz, abs_zero]
    linarith [hc_pos]
  · have ha_pos : 0 < a := hδ₀_pos.trans (hδ₀_lt_cut.trans ha_gt_cut)
    let Pφ : ℝ → ℝ := fun u ↦ ∫ z in u..1, φ z / z
    have hPφ_cont : Continuous Pφ :=
      (intervalIntegral.continuous_primitive hphi_div_int 1).neg.congr fun u ↦
        (intervalIntegral.integral_symm 1 u).symm
    have h_J_eq := mollif_cond1_ibp (β := β) hδ₀_pos hδ₀_lt_cut ha_gt_cut hphi_smooth hphi_zero_cut
    change |∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
        (1 + Pφ (a⁻¹ * x))| ≤ (1 + cParam β τ) / 2
    rw [h_J_eq]
    rcases le_or_gt a (τ + t) with ha_reg2 | ha_reg3
    · have hcut_le_a : τ - t ≤ a := ha_gt_cut.le
      have hconv_int0 : IntervalIntegrable (fun x ↦ φ x * φ (a⁻¹ * x)) volume δ₀ (τ - t) :=
        (hphi_cont.mul (hphi_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hconv_int1 : IntervalIntegrable (fun x ↦ φ x * φ (a⁻¹ * x)) volume (τ - t) a :=
        (hphi_cont.mul (hphi_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hker_int0 :
          IntervalIntegrable (fun x ↦ φ x * (1 + Pφ (a⁻¹ * x))) volume δ₀ (τ - t) :=
        (hphi_cont.mul (continuous_const.add
          (hPφ_cont.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      have hker_int1 : IntervalIntegrable (fun x ↦ φ x * (1 + Pφ (a⁻¹ * x))) volume (τ - t) a :=
        (hphi_cont.mul (continuous_const.add
          (hPφ_cont.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      have hconv_bd : |∫ x in δ₀..a, φ x * φ (a⁻¹ * x)| ≤ (2 * M) ^ 2 * (2 * t) := by
        have hz : ∫ x in δ₀..(τ - t), φ x * φ (a⁻¹ * x) = 0 := by
          rw [intervalIntegral.integral_of_le hδ₀_lt_cut.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            rw [hphi_zero_cut x hx.2, zero_mul]
        rw [← intervalIntegral.integral_add_adjacent_intervals hconv_int0 hconv_int1, hz, zero_add,
          ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * M) ^ 2)
          fun x _ ↦ ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hphi_nn x),
            abs_of_nonneg (hphi_nn (a⁻¹ * x))]
          exact (mul_le_mul (hphi_bd x) (hphi_bd (a⁻¹ * x)) (hphi_nn _) (by positivity)).trans_eq
            (by ring)
        · rw [abs_of_nonneg (sub_nonneg.mpr hcut_le_a)]; linarith
      have hker_bd : |β * ∫ x in δ₀..a, φ x * (1 + Pφ (a⁻¹ * x))| ≤
          β * (2 * M) * (1 + δ₀⁻¹ * (2 * M)) * (2 * t) := by
        have hz : ∫ x in δ₀..(τ - t), φ x * (1 + Pφ (a⁻¹ * x)) = 0 := by
          rw [intervalIntegral.integral_of_le hδ₀_lt_cut.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            rw [hphi_zero_cut x hx.2, zero_mul]
        rw [← intervalIntegral.integral_add_adjacent_intervals hker_int0 hker_int1, hz, zero_add,
          abs_mul, abs_of_pos hβ0]
        have hm1 : |∫ x in (τ - t)..a, φ x * (1 + Pφ (a⁻¹ * x))| ≤
            (2 * M) * (1 + δ₀⁻¹ * (2 * M)) * (2 * t) := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := (2 * M) * (1 + δ₀⁻¹ * (2 * M))) fun x hx ↦ ?_).trans
            (mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg (sub_nonneg.mpr hcut_le_a)]; linarith) (by positivity))
          rw [uIoc_of_le hcut_le_a] at hx
          have hx_nn : 0 ≤ x := by linarith [hδ₀_pos, hδ₀_lt_cut, hx.1]
          have hax_mem : a⁻¹ * x ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg (inv_nonneg.mpr ha_pos.le) hx_nn,
              by rw [mul_comm]; exact mul_inv_le_one_of_le₀ hx.2 ha_pos.le⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hphi_nn x)]
          refine mul_le_mul (hphi_bd x) ((abs_add_le 1 (Pφ (a⁻¹ * x))).trans ?_)
            (abs_nonneg _) (by positivity)
          rw [abs_one]; gcongr
          exact abs_div_integral_le hδ₀_pos (by positivity) hphi_zero_δ
            (fun z ↦ ⟨hphi_nn z, hphi_bd z⟩) hax_mem ⟨zero_le_one, le_rfl⟩
        exact (mul_le_mul_of_nonneg_left hm1 hβ0.le).trans_eq (by ring)
      have hlead_nn : 0 ≤ a * φ a := mul_nonneg ha_pos.le (hphi_nn a)
      have hlead_ub : a * φ a ≤ (τ + t) * C t * (f τ + 2 * (L : ℝ) * t) := by
        have hnear := mollifiedPhi_le_near_tau hτ1.le hf_cont (hf0 τ ⟨le_rfl, hτ1.le⟩)
          hg_lip ht.1 ha_reg2
        calc a * (C t * mollifiedPhi τ f t a)
            ≤ (τ + t) * (C t * (f τ + 2 * (L : ℝ) * t)) :=
              mul_le_mul ha_reg2 (mul_le_mul_of_nonneg_left hnear hCt.1.le)
                (mul_nonneg hCt.1.le (mollifiedPhi_nonneg hτ1.le hf0 ht.1 a))
                (by linarith [hτ0, ht.1])
          _ = (τ + t) * C t * (f τ + 2 * (L : ℝ) * t) := by ring
      have hub1 := (abs_le.mp hreg2_a).2
      have hK2_eq : K_reg2 * t =
          (2 * M) ^ 2 * (2 * t) + β * (2 * M) * (1 + δ₀⁻¹ * (2 * M)) * (2 * t) := by
        dsimp [K_reg2]; ring
      refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp [ε₁] at * <;>
        linarith [(abs_le.mp hconv_bd).1, (abs_le.mp hconv_bd).2,
          (abs_le.mp hker_bd).1, (abs_le.mp hker_bd).2]
    · have hKE : K_reg3_E *
          (∫ z in (0 : ℝ)..1, |C t * mollifiedPhi τ f t z - mollifExt τ f z|) ≤ ε₁ / 2 :=
        (le_div_iff₀' hK3E_pos).mp hreg3_E
      exact mollif_cond1_reg3 hβ0 hτ0 hτ1 hc_pos ht.1 ht1 ha_reg3 ha.2 hCt hf_cont hf0 hg_bd
        hg_lip (hcond1_f a ⟨by linarith [ht.1], ha.2⟩) hreg3_a hKE rfl

/-! ### 4. Main Result: `second_part_main_proposition` -/

/-- Proposition `second-part-main-proposition` (`matching-pursuit.tex` line 368):
for every `0 < β < 1/2` satisfying `betaCondition β`, there exists a `C^∞` function `φ : ℝ → ℝ`
which is nonnegative on `[0, 1]`, vanishes on `[0, δ]` for some `δ ∈ (0, 1)`, satisfies the
normalization equality `\eqref{phi-integral-condition-1}`, and satisfies both strict `< 1`
integral inequalities `\eqref{integral-intequality-1}` and `\eqref{integral-intequality-2}`. -/
theorem second_part_main_proposition {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hβ : betaCondition β) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x ∈ Icc 0 1, 0 ≤ φ x) ∧
      (∃ δ ∈ Ioo 0 1, ∀ x ∈ Icc 0 δ, φ x = 0) ∧
      (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β) ∧
      sSup ((fun a : ℝ ↦
        |∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
          (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)|) '' Icc 0 1) < 1 ∧
      sSup ((fun a : ℝ ↦
        |(∫ x in (0 : ℝ)..1,
            ((β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) *
              (∫ z in (a * x)..x, φ z / z)) +
          ∫ x in a..1, φ x / x|) '' Icc 0 1) < 1 := by
  obtain ⟨τ, hτ0, hτ1, hc_pos, hc_lt1, B₂, hB₂, f, hf_c1, hf_pos, hτ_fτ, hF1, hcond1_f,
    hcond2_f⟩ := exists_targetF_solution hβ0 hβhalf hβ
  have hf_cont : ContinuousOn f (Icc τ 1) := hf_c1.continuousOn
  have hf0 : ∀ x ∈ Icc τ 1, 0 ≤ f x := fun x hx ↦ (hf_pos x hx).le
  obtain ⟨L, M, _, hg_bd, hg_lip⟩ := mollifExt_bounds_and_lipschitz hτ1 hf_c1 hf0
  let δ₀ : ℝ := τ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hτ0
  have hδ₀_lt1 : δ₀ < 1 := (half_lt_self hτ0).trans hτ1
  let tmax : ℝ := min (τ / 2) ((1 - τ) / 2)
  have htmax_pos : 0 < tmax := lt_min (half_pos hτ0) (half_pos (sub_pos.mpr hτ1))
  let L₀ : ℝ := β / (1 - 2 * β)
  let A : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, mollifiedPhi τ f t x
  let B : ℝ → ℝ := fun t ↦
    ∫ x in (0 : ℝ)..1, mollifiedPhi τ f t x * (∫ z in x..1, mollifiedPhi τ f t z / z)
  let C : ℝ → ℝ := fun t ↦ (2 * L₀) / (A t + Real.sqrt (A t ^ 2 + 4 * B t * L₀))
  obtain ⟨hC_tendsto, hC_eq_L₀_ev, hL1⟩ :=
    mollif_norm_const_tendsto hβ0 hβhalf hτ0 hτ1 hf_cont hf_pos hF1 hg_bd hg_lip
  have hC_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < C t ∧ C t ≤ 2 :=
    hC_eq_L₀_ev.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  have hcond2_ev :=
    mollif_cond2_eventually hB₂ hτ0 hτ1 hf_cont hf0 hg_bd hcond2_f hC_ev hL1
  have hcond1_ev :=
    mollif_cond1_eventually hβ0 hτ0 hτ1 hc_pos hc_lt1 hf_cont hf_pos hτ_fτ hcond1_f
      hg_bd hg_lip hC_tendsto hC_ev hL1
  have ht_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 tmax := Ioo_mem_nhdsGT htmax_pos
  obtain ⟨t, ht, hCt, hcond1, hcond2⟩ :=
    (ht_mem.and (hC_eq_L₀_ev.and (hcond1_ev.and hcond2_ev))).exists
  let φ : ℝ → ℝ := fun x ↦ C t * mollifiedPhi τ f t x
  refine ⟨φ, ?_, ?_, ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt1⟩, ?_⟩, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (contDiff_mollifiedPhi hτ1.le hf_cont ht.1)
  · intro x _
    exact mul_nonneg hCt.1.le (mollifiedPhi_nonneg hτ1.le hf0 ht.1 x)
  · intro x hx
    have ht1 : t < τ / 2 := ht.2.trans_le (min_le_left _ _)
    dsimp [φ, δ₀] at hx ⊢
    rw [mollifiedPhi_eq_zero_of_le ht.1 (by linarith [hx.2]), mul_zero]
  · have hphi_cont : Continuous (mollifiedPhi τ f t) :=
      (contDiff_mollifiedPhi hτ1.le hf_cont ht.1).continuous
    have hphi_div_cont : Continuous fun z ↦ mollifiedPhi τ f t z / z := by
      have ht1 : t < τ / 2 := ht.2.trans_le (min_le_left _ _)
      exact continuous_div_id_of_eq_zero_on_Iic hphi_cont hδ₀_pos fun z hz ↦ by
        dsimp [δ₀] at hz; exact mollifiedPhi_eq_zero_of_le ht.1 (by linarith)
    have hphi_div_int : ∀ p q : ℝ,
        IntervalIntegrable (fun z ↦ mollifiedPhi τ f t z / z) volume p q :=
      fun p q ↦ hphi_div_cont.intervalIntegrable p q
    have htail_cont : Continuous fun x : ℝ ↦ ∫ z in x..1, mollifiedPhi τ f t z / z :=
      (intervalIntegral.continuous_primitive hphi_div_int 1).neg.congr fun x ↦
        (intervalIntegral.integral_symm 1 x).symm
    have hint1 : IntervalIntegrable (mollifiedPhi τ f t) volume 0 1 :=
      hphi_cont.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun x ↦ mollifiedPhi τ f t x * ∫ z in x..1, mollifiedPhi τ f t z / z) volume 0 1 :=
      (hphi_cont.mul htail_cont).intervalIntegrable 0 1
    have hexpand : ∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z) =
        A t * C t + B t * C t ^ 2 := by
      have hcongr : ∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z) =
          ∫ x in (0 : ℝ)..1, (C t * mollifiedPhi τ f t x +
            C t ^ 2 * (mollifiedPhi τ f t x * ∫ z in x..1, mollifiedPhi τ f t z / z)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hinner : ∫ z in x..1, C t * mollifiedPhi τ f t z / z =
            C t * ∫ z in x..1, mollifiedPhi τ f t z / z := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun z _ ↦ by ring
        dsimp [φ]; rw [hinner]; ring
      rw [hcongr, intervalIntegral.integral_add (hint1.const_mul (C t)) (hint2.const_mul (C t ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp [A, B]; ring
    rw [hexpand, hCt.2.2]
  · refine (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_).trans_lt
      (by linarith : (1 + cParam β τ) / 2 < 1)
    rintro _ ⟨a, ha, rfl⟩
    exact hcond1 a ha
  · refine (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_).trans_lt
      (by linarith : (1 + B₂) / 2 < 1)
    rintro _ ⟨a, ha, rfl⟩
    exact hcond2 a ha

end Papers.arxiv_2307_07679
