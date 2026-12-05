module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuesheng Xu,
   "Successive Affine Learning for Deep Neural Networks",
   arXiv:2305.07996 (v1), https://arxiv.org/abs/2305.07996. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2305_07996.AveragePooling

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Evaluation Metrics, Benchmark Target Functions, and Multi-Grade SAL Witnesses

This module formalizes the evaluation metric and benchmark target functions from Section 8 of
Yuesheng Xu, *"Successive Affine Learning for Deep Neural Networks"* (`arXiv:2305.07996v1`),
together with concrete non-degenerate multivariate witnesses for MGDL and SAL:

1. **Relative squared error**: `relativeSquaredError`, `relativeSquaredError_nonneg`, and
   `relativeSquaredError_eq_zero_iff` (guarded by $\sum_{n=1}^N \|\mathbf{y}_n\|^2 \ne 0$).
2. **Benchmark Function 1**: `benchPhi1`--`benchPhi4`, `benchNonDiffFn`,
   `continuous_benchNonDiffFn`, `memLp_benchNonDiffFn`, interior corner `benchNonDiffCorner`,
   `benchNonDiffFn_not_differentiableAt`, and `benchNonDiffFn_not_differentiableOn`.
3. **Benchmark Function 2**: `benchOscillatoryComponent`, `benchOscillatoryFn`,
   `differentiable_benchOscillatoryComponent`, `continuous_benchOscillatoryFn`, and
   `memLp_benchOscillatoryFn`.
4. **Concrete non-degenerate multi-grade witnesses**: `mgdlGradeStep_nondegenerate_witness`,
   `unitCube2` ($[0, 1]^2$), `salWitnessWidths` ($m_0 = 2, m_1 = 3, m_{k+2} = 4$), nonlinear
   quadratic target `salNonlinearTarget` ($\mathbf{f}(x_1, x_2) = (x_1^2, x_2^2)$) with smooth
   activation $\sigma(z) = z^2$ ($\sigma(0) = 0$), active two-grade strict-error-reduction
   witnesses `salSequence_with_pooling_witness` and `squareSALSequence_witness`, and convergent
   SAL witness `salSequence_convergent_witness`.

## Source correspondence

- Section 8 (`Numerical Experiments`, lines 1069--1099, 1573--1584):
  - Relative squared error $\mathrm{rse}$ (lines 1071, 1075): `relativeSquaredError`,
    `relativeSquaredError_def`, `relativeSquaredError_nonneg`, `relativeSquaredError_eq_zero_iff`
  - Benchmark Function 1 (`\eqref{non-differentiable function}`, lines 1088--1099): `benchPhi1`,
    `benchPhi2`, `benchPhi3`, `benchPhi4`, `benchNonDiffFn`, `benchNonDiffFn_def`,
    `continuous_benchNonDiffFn`, `memLp_benchNonDiffFn`, `benchNonDiffCorner`,
    `benchNonDiffCorner_mem_Ioo`, `benchNonDiffCorner_mem_Icc`,
    `benchNonDiffFn_not_differentiableAt`, `benchNonDiffFn_not_differentiableOn`
  - Benchmark Function 2 (`\eqref{oscillatory function}`, lines 1573--1584):
    `benchOscillatoryComponent`, `differentiable_benchOscillatoryComponent`, `benchOscillatoryFn`,
    `benchOscillatoryFn_def`, `benchOscillatoryFn_apply`, `continuous_benchOscillatoryFn`,
    `memLp_benchOscillatoryFn`
- Intended-domain non-degeneracy witnesses for Sections 2--5: `mgdlGradeStep_nondegenerate_witness`,
  `mgdlGradeStep_nondegenerate_witness_spec`, `unitCube2`, `salWitnessWidths`, `salNonlinearTarget`,
  `salSequence_with_pooling_witness`, `squareSALSequence_witness`, `salSequence_convergent_witness`

## Formalization Notes

None in this module; see `Papers/arxiv_2305_07996/Analysis.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_07996

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Matrix

/-! ### Evaluation Metric and Benchmark Target Functions -/

/-- Relative squared error $\frac{\sum_{n=1}^N \|\hat{\mathbf{y}}_n - \mathbf{y}_n\|^2}
{\sum_{n=1}^N \|\mathbf{y}_n\|^2}$ between predicted and ground-truth vector samples in
$\mathbb{R}^t$. -/
noncomputable def relativeSquaredError {N t : ℕ} (yPred yTrue : Fin N → Euclid t) : ℝ :=
  (∑ n : Fin N, ‖yPred n - yTrue n‖ ^ 2) / (∑ n : Fin N, ‖yTrue n‖ ^ 2)

/-- Definitional equation for `relativeSquaredError`. -/
theorem relativeSquaredError_def {N t : ℕ} (yPred yTrue : Fin N → Euclid t) :
    relativeSquaredError yPred yTrue =
      (∑ n : Fin N, ‖yPred n - yTrue n‖ ^ 2) / (∑ n : Fin N, ‖yTrue n‖ ^ 2) := by rfl

/-- Nonnegativity of `relativeSquaredError`. -/
theorem relativeSquaredError_nonneg {N t : ℕ} (yPred yTrue : Fin N → Euclid t) :
    0 ≤ relativeSquaredError yPred yTrue :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When the ground-truth sample energy $\sum_{n=1}^N \|\mathbf{y}_n\|^2$ is nonzero,
`relativeSquaredError yPred yTrue` vanishes if and only if `yPred = yTrue`. -/
theorem relativeSquaredError_eq_zero_iff {N t : ℕ} (yPred yTrue : Fin N → Euclid t)
    (hden : ∑ n : Fin N, ‖yTrue n‖ ^ 2 ≠ 0) :
    relativeSquaredError yPred yTrue = 0 ↔ yPred = yTrue := by
  rw [relativeSquaredError_def, div_eq_zero_iff, or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun n ↦
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h n (Finset.mem_univ n))))) ▸ rfl,
    by rintro rfl n _; simp⟩

private lemma memLp_Icc_of_continuous {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {g : ℝ → E} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Set.Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (by rw [ae_restrict_iff' isClosed_Icc.measurableSet]; exact Filter.Eventually.of_forall hC)

/-- First scalar component $\phi_1(x) := |\cos(\pi(x - 0.3)) - 0.7|$ of the non-differentiable
benchmark target function. -/
noncomputable def benchPhi1 (x : ℝ) : ℝ := |Real.cos (Real.pi * (x - 3 / 10)) - 7 / 10|

/-- Definitional equation for `benchPhi1`. -/
theorem benchPhi1_def (x : ℝ) :
    benchPhi1 x = |Real.cos (Real.pi * (x - 3 / 10)) - 7 / 10| := by rfl

/-- Second scalar component $\phi_2(x) := |\cos(2\pi(x - 0.5)) - 0.5|$ of the non-differentiable
benchmark target function. -/
noncomputable def benchPhi2 (x : ℝ) : ℝ := |Real.cos (2 * Real.pi * (x - 1 / 2)) - 1 / 2|

/-- Definitional equation for `benchPhi2`. -/
theorem benchPhi2_def (x : ℝ) :
    benchPhi2 x = |Real.cos (2 * Real.pi * (x - 1 / 2)) - 1 / 2| := by rfl

/-- Third scalar component $\phi_3(x) := -|x - 1.3| + 1.3$ of the non-differentiable benchmark
target function. -/
noncomputable def benchPhi3 (x : ℝ) : ℝ := -|x - 13 / 10| + 13 / 10

/-- Definitional equation for `benchPhi3`. -/
theorem benchPhi3_def (x : ℝ) : benchPhi3 x = -|x - 13 / 10| + 13 / 10 := by rfl

/-- Fourth scalar component $\phi_4(x) := -|x - 0.9| + 0.9$ of the non-differentiable benchmark
target function. -/
noncomputable def benchPhi4 (x : ℝ) : ℝ := -|x - 9 / 10| + 9 / 10

/-- Definitional equation for `benchPhi4`. -/
theorem benchPhi4_def (x : ℝ) : benchPhi4 x = -|x - 9 / 10| + 9 / 10 := by rfl

/-- Non-differentiable benchmark target function
$f(x) := (x + 1)(\phi_4 \circ \phi_3 \circ \phi_2 \circ \phi_1)(x)$ on $[-1, 1]$. -/
noncomputable def benchNonDiffFn (x : ℝ) : ℝ :=
  (x + 1) * benchPhi4 (benchPhi3 (benchPhi2 (benchPhi1 x)))

/-- Definitional equation for `benchNonDiffFn`. -/
theorem benchNonDiffFn_def (x : ℝ) :
    benchNonDiffFn x = (x + 1) * benchPhi4 (benchPhi3 (benchPhi2 (benchPhi1 x))) := by rfl

/-- Continuity of `benchNonDiffFn` on $\mathbb{R}$. -/
theorem continuous_benchNonDiffFn : Continuous benchNonDiffFn := by
  have h1 : Continuous benchPhi1 := by rw [funext benchPhi1_def]; fun_prop
  have h2 : Continuous benchPhi2 := by rw [funext benchPhi2_def]; fun_prop
  have h3 : Continuous benchPhi3 := by rw [funext benchPhi3_def]; fun_prop
  have h4 : Continuous benchPhi4 := by rw [funext benchPhi4_def]; fun_prop
  rw [funext benchNonDiffFn_def]
  fun_prop

/-- Square-integrability of `benchNonDiffFn` on $[-1, 1]$. -/
theorem memLp_benchNonDiffFn : MemLp benchNonDiffFn 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  memLp_Icc_of_continuous continuous_benchNonDiffFn

/-- Explicit interior corner point $x_0 := \frac{3}{10} + \frac{1}{\pi}\arccos\!\left(\frac{7}{10}
- \left(\frac{1}{2} + \frac{1}{2\pi}\arccos\!\left(-\frac{4}{5}\right)\right)\right) \in (-1, 1)$
at which `benchNonDiffFn` fails to be differentiable. -/
noncomputable def benchNonDiffCorner : ℝ :=
  3 / 10 + (1 / Real.pi) *
    Real.arccos (7 / 10 - (1 / 2 + (1 / (2 * Real.pi)) * Real.arccos (-4 / 5)))

/-- Definitional equation for `benchNonDiffCorner`. -/
theorem benchNonDiffCorner_def :
    benchNonDiffCorner =
      3 / 10 + (1 / Real.pi) *
        Real.arccos (7 / 10 - (1 / 2 + (1 / (2 * Real.pi)) * Real.arccos (-4 / 5))) := by rfl

private noncomputable def benchY0 : ℝ := 1 / 2 + (1 / (2 * Real.pi)) * Real.arccos (-4 / 5)
private noncomputable def benchC1 : ℝ := 7 / 10 - benchY0

private lemma benchNonDiff_bounds :
    0 < Real.arccos (-4 / 5) ∧ Real.arccos (-4 / 5) < Real.pi ∧
      1 / 2 < benchY0 ∧ benchY0 < 1 ∧ -1 / 2 < benchC1 ∧ benchC1 < 1 ∧
      0 < Real.arccos benchC1 ∧ Real.arccos benchC1 < 2 * Real.pi / 3 := by
  have hθ₂_pos : 0 < Real.arccos (-4 / 5) := Real.arccos_pos.mpr (by norm_num)
  have hθ₂_lt : Real.arccos (-4 / 5) < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  have hy₀_gt : 1 / 2 < benchY0 := lt_add_of_pos_right (1 / 2) (by positivity)
  have hy₀_lt : benchY0 < 1 := by
    let s : ℝ := (1 / (2 * Real.pi)) * Real.arccos (-4 / 5)
    have hs : s < 1 / 2 := by
      dsimp only [s]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hθ₂_lt]
    change 1 / 2 + s < 1; linarith only [hs]
  have hc₁_gt : -1 / 2 < benchC1 := by dsimp only [benchC1]; linarith only [hy₀_lt]
  have hc₁_lt : benchC1 < 1 := by dsimp only [benchC1]; linarith only [hy₀_gt]
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hθ₁_lt : Real.arccos benchC1 < 2 * Real.pi / 3 := by
    have hlt := Real.arccos_lt_arccos (by norm_num : (-1 : ℝ) ≤ -1 / 2) hc₁_gt hc₁_lt.le
    have h2pi3_le : 2 * Real.pi / 3 ≤ Real.pi :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by linarith only [Real.pi_pos])
    rwa [← hcos_2pi3, Real.arccos_cos (by positivity) h2pi3_le] at hlt
  exact ⟨hθ₂_pos, hθ₂_lt, hy₀_gt, hy₀_lt, hc₁_gt, hc₁_lt, Real.arccos_pos.mpr hc₁_lt, hθ₁_lt⟩

/-- `benchNonDiffCorner` lies strictly inside the open interval $(-1, 1)$. -/
theorem benchNonDiffCorner_mem_Ioo : benchNonDiffCorner ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨_, _, _, _, _, _, hθ₁_pos, hθ₁_lt⟩ := benchNonDiff_bounds
  let t : ℝ := (1 / Real.pi) * Real.arccos benchC1
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_lt : t < 2 / 3 := by
    dsimp only [t]; rw [one_div_mul_eq_div, div_lt_div_iff₀ Real.pi_pos (by norm_num)]
    linarith only [hθ₁_lt]
  change 3 / 10 + t ∈ Set.Ioo (-1 : ℝ) 1
  exact ⟨by linarith only [ht_pos], by linarith only [ht_lt]⟩

/-- `benchNonDiffCorner` belongs to the benchmark domain $[-1, 1]$. -/
theorem benchNonDiffCorner_mem_Icc : benchNonDiffCorner ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self benchNonDiffCorner_mem_Ioo

private lemma hasDerivAt_abs_cos_sub {a s c x₀ : ℝ} (hneg : Real.cos (a * (x₀ - s)) - c < 0) :
    HasDerivAt (fun x ↦ |Real.cos (a * (x - s)) - c|) (a * Real.sin (a * (x₀ - s))) x₀ := by
  have hev : (fun x ↦ |Real.cos (a * (x - s)) - c|) =ᶠ[𝓝 x₀]
      fun x ↦ c - Real.cos (a * (x - s)) := by
    filter_upwards [(tendsto_order.mp (by fun_prop : ContinuousAt
      (fun x ↦ Real.cos (a * (x - s)) - c) x₀)).2 0 hneg] with x hx
    rw [abs_of_neg hx]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd_lin : HasDerivAt (fun x : ℝ ↦ a * (x - s)) a x₀ := by
    simpa using ((hasDerivAt_id x₀).sub_const s).const_mul a
  exact ((hasDerivAt_const x₀ c).sub
    ((Real.hasDerivAt_cos _).comp x₀ hd_lin)).congr_deriv (by ring)

private lemma not_differentiableAt_abs_of_hasDerivAt_of_eq_zero {B : ℝ → ℝ} {x₀ c : ℝ}
    (hB : HasDerivAt B c x₀) (hB0 : B x₀ = 0) (hc : c ≠ 0) :
    ¬ DifferentiableAt ℝ (fun x ↦ |B x|) x₀ := by
  intro hd; let d : ℝ := deriv (fun x ↦ |B x|) x₀
  have hslB : Tendsto (fun t : ℝ ↦ B (x₀ + t) / t) (𝓝[≠] 0) (𝓝 c) := by
    simpa [hB0, smul_eq_mul, div_eq_inv_mul] using hB.tendsto_slope_zero
  have hslAbs : Tendsto (fun t : ℝ ↦ |B (x₀ + t)| / t) (𝓝[≠] 0) (𝓝 d) := by
    simpa [hB0, smul_eq_mul, div_eq_inv_mul] using hd.hasDerivAt.tendsto_slope_zero
  have hd_pos : d = |c| := tendsto_nhds_unique (hslAbs.mono_left (nhdsGT_le_nhdsNE 0))
    (((continuous_abs.tendsto c).comp (hslB.mono_left (nhdsGT_le_nhdsNE 0))).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Function.comp_apply, abs_div, abs_of_pos (ht : 0 < t)]))
  have hd_neg : d = -|c| := tendsto_nhds_unique (hslAbs.mono_left (nhdsLT_le_nhdsNE 0))
    ((((continuous_neg.comp continuous_abs).tendsto c).comp
      (hslB.mono_left (nhdsLT_le_nhdsNE 0))).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Function.comp_apply, abs_div, abs_of_neg (ht : t < 0), div_neg, neg_neg]))
  exact hc (abs_eq_zero.mp (by linarith only [hd_pos, hd_neg]))

/-- `benchNonDiffFn` is not differentiable at the interior point `benchNonDiffCorner`. -/
theorem benchNonDiffFn_not_differentiableAt :
    ¬ DifferentiableAt ℝ benchNonDiffFn benchNonDiffCorner := by
  obtain ⟨hθ₂_pos, hθ₂_lt, hy₀_gt, _, hc₁_gt, hc₁_lt, hθ₁_pos, hθ₁_lt⟩ := benchNonDiff_bounds
  let θ₂ : ℝ := Real.arccos (-4 / 5); let θ₁ : ℝ := Real.arccos benchC1
  let x₀ : ℝ := benchNonDiffCorner
  have harg1 : Real.pi * (x₀ - 3 / 10) = θ₁ := by
    change Real.pi * ((3 / 10 + (1 / Real.pi) * θ₁) - 3 / 10) = θ₁
    field_simp [Real.pi_pos.ne']; ring
  have harg2 : 2 * Real.pi * (benchY0 - 1 / 2) = θ₂ := by
    dsimp only [benchY0, θ₂]; field_simp [Real.pi_pos.ne']; ring
  have hφ1_x₀ : benchPhi1 x₀ = benchY0 := by
    rw [benchPhi1_def, harg1, Real.cos_arccos (by linarith only [hc₁_gt]) hc₁_lt.le,
      show benchC1 - 7 / 10 = -benchY0 by dsimp only [benchC1]; ring,
      abs_of_neg (by linarith only [hy₀_gt])]; ring
  have hφ2_y₀ : benchPhi2 benchY0 = 13 / 10 := by
    rw [benchPhi2_def, harg2, Real.cos_arccos (by norm_num : (-1 : ℝ) ≤ -4 / 5)
      (by norm_num : (-4 / 5 : ℝ) ≤ 1)]; norm_num
  have hφ1_deriv : HasDerivAt benchPhi1 (Real.pi * Real.sin θ₁) x₀ := by
    have hd := hasDerivAt_abs_cos_sub (a := Real.pi) (s := 3 / 10) (c := 7 / 10) (x₀ := x₀)
      (by rw [harg1, Real.cos_arccos (by linarith only [hc₁_gt]) hc₁_lt.le]
          dsimp only [benchC1]; linarith only [hy₀_gt])
    rwa [harg1] at hd
  have hφ2_deriv : HasDerivAt benchPhi2 (2 * Real.pi * Real.sin θ₂) (benchPhi1 x₀) := by
    rw [hφ1_x₀]
    have hd := hasDerivAt_abs_cos_sub (a := 2 * Real.pi) (s := 1 / 2) (c := 1 / 2)
      (x₀ := benchY0) (by rw [harg2, Real.cos_arccos (by norm_num : (-1 : ℝ) ≤ -4 / 5)
        (by norm_num : (-4 / 5 : ℝ) ≤ 1)]; norm_num)
    rwa [harg2] at hd
  let g : ℝ → ℝ := fun x ↦ benchPhi2 (benchPhi1 x)
  have hg_x₀ : g x₀ = 13 / 10 := by dsimp only [g]; rw [hφ1_x₀, hφ2_y₀]
  have hg_deriv : HasDerivAt g ((2 * Real.pi * Real.sin θ₂) * (Real.pi * Real.sin θ₁)) x₀ :=
    hφ2_deriv.comp x₀ hφ1_deriv
  let B : ℝ → ℝ := fun x ↦ (x + 1) * (g x - 13 / 10)
  have hev_fn : benchNonDiffFn =ᶠ[𝓝 x₀] fun x ↦ (x + 1) / 2 + |B x| := by
    have h1 : ∀ᶠ x : ℝ in 𝓝 x₀, |g x - 13 / 10| < 4 / 10 := by
      refine (tendsto_order.mp (continuous_abs.continuousAt.comp
        (hg_deriv.continuousAt.sub continuousAt_const))).2 (4 / 10) ?_
      simp only [Function.comp_apply, Pi.sub_apply, hg_x₀]; norm_num
    have h2 : ∀ᶠ x : ℝ in 𝓝 x₀, 0 < x + 1 := (tendsto_order.mp
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ x + 1) x₀)).1 0
      (by linarith only [benchNonDiffCorner_mem_Ioo.1])
    filter_upwards [h1.and h2] with x ⟨hgt, hx1⟩
    rw [benchNonDiffFn_def]
    change (x + 1) * benchPhi4 (benchPhi3 (g x)) = (x + 1) / 2 + |B x|
    have hφ3_gt : 9 / 10 < benchPhi3 (g x) := by rw [benchPhi3_def]; linarith only [hgt]
    rw [benchPhi4_def, benchPhi3_def,
      abs_of_pos (by rw [benchPhi3_def] at hφ3_gt; linarith only [hφ3_gt])]
    dsimp only [B]; rw [abs_mul, abs_of_pos hx1]; ring
  intro hdiff
  have hdiff_abs : DifferentiableAt ℝ (fun x ↦ |B x|) x₀ := by
    simpa using (hdiff.congr_of_eventuallyEq hev_fn.symm).sub
      (by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ (x + 1) / 2) x₀)
  have hB_deriv : HasDerivAt B
      (1 * (g x₀ - 13 / 10) + (x₀ + 1) * ((2 * Real.pi * Real.sin θ₂) * (Real.pi * Real.sin θ₁)))
      x₀ := ((hasDerivAt_id x₀).add_const (1 : ℝ)).mul (hg_deriv.sub_const (13 / 10 : ℝ))
  have hBc_ne : 1 * (g x₀ - 13 / 10) +
      (x₀ + 1) * ((2 * Real.pi * Real.sin θ₂) * (Real.pi * Real.sin θ₁)) ≠ 0 := by
    rw [hg_x₀]
    have hs1 : 0 < Real.sin θ₁ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₁_pos (by linarith only [hθ₁_lt, Real.pi_pos])
    have hs2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi hθ₂_pos hθ₂_lt
    have hx1 : 0 < x₀ + 1 := by linarith only [benchNonDiffCorner_mem_Ioo.1]
    have hpi : 0 < Real.pi := Real.pi_pos; positivity
  exact not_differentiableAt_abs_of_hasDerivAt_of_eq_zero hB_deriv (by simp [B, hg_x₀]) hBc_ne
    hdiff_abs

/-- `benchNonDiffFn` is not differentiable on $[-1, 1]$. -/
theorem benchNonDiffFn_not_differentiableOn :
    ¬ DifferentiableOn ℝ benchNonDiffFn (Set.Icc (-1 : ℝ) 1) := fun hdom ↦
  benchNonDiffFn_not_differentiableAt
    (hdom.differentiableAt
      (Icc_mem_nhds benchNonDiffCorner_mem_Ioo.1 benchNonDiffCorner_mem_Ioo.2))

/-- Scalar oscillatory component $\psi_k(x) := (a_k x^2 + b_k x + c_k) \sin(100 x)$ of the
vector-valued oscillatory benchmark target function. -/
noncomputable def benchOscillatoryComponent (a b c x : ℝ) : ℝ :=
  (a * x ^ 2 + b * x + c) * Real.sin (100 * x)

/-- Definitional equation for `benchOscillatoryComponent`. -/
theorem benchOscillatoryComponent_def (a b c x : ℝ) :
    benchOscillatoryComponent a b c x = (a * x ^ 2 + b * x + c) * Real.sin (100 * x) := by rfl

/-- Differentiability of `benchOscillatoryComponent` on $\mathbb{R}$. -/
theorem differentiable_benchOscillatoryComponent (a b c : ℝ) :
    Differentiable ℝ (benchOscillatoryComponent a b c) := by
  rw [funext (benchOscillatoryComponent_def a b c)]; fun_prop

/-- Twenty-dimensional oscillatory vector-valued benchmark target function
$\mathbf{f}(x) := (\psi_1(x), \dots, \psi_{20}(x))^\top$ on $[0, 1]$. -/
noncomputable def benchOscillatoryFn (a b c : Fin 20 → ℝ) (x : ℝ) : Euclid 20 :=
  WithLp.toLp 2 fun k : Fin 20 ↦ benchOscillatoryComponent (a k) (b k) (c k) x

/-- Definitional equation for `benchOscillatoryFn`. -/
theorem benchOscillatoryFn_def (a b c : Fin 20 → ℝ) (x : ℝ) :
    benchOscillatoryFn a b c x =
      WithLp.toLp 2 fun k : Fin 20 ↦ benchOscillatoryComponent (a k) (b k) (c k) x := by rfl

/-- Coordinate evaluation of `benchOscillatoryFn`. -/
@[simp, grind =]
theorem benchOscillatoryFn_apply (a b c : Fin 20 → ℝ) (x : ℝ) (k : Fin 20) :
    (benchOscillatoryFn a b c x).ofLp k = benchOscillatoryComponent (a k) (b k) (c k) x := by rfl

/-- Continuity of `benchOscillatoryFn` on $\mathbb{R}$. -/
theorem continuous_benchOscillatoryFn (a b c : Fin 20 → ℝ) :
    Continuous (benchOscillatoryFn a b c) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 20 ↦ ℝ)).comp
    (continuous_pi fun k ↦ (differentiable_benchOscillatoryComponent (a k) (b k) (c k)).continuous)

/-- Square-integrability of `benchOscillatoryFn` on $[0, 1]$. -/
theorem memLp_benchOscillatoryFn (a b c : Fin 20 → ℝ) :
    MemLp (benchOscillatoryFn a b c) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_Icc_of_continuous (continuous_benchOscillatoryFn a b c)

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate MGDL grade step in `MGDLGradeStep 2 2` with one hidden layer (`depth = 1`) and
nonzero weights, biases, and output at the origin. -/
noncomputable def mgdlGradeStep_nondegenerate_witness : MGDLGradeStep 2 2 where
  depth := 1; widths := fun _ ↦ 2; width_zero := rfl; width_last := rfl
  weights := fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
  biases := fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)

/-- Non-degeneracy properties of `mgdlGradeStep_nondegenerate_witness`: `depth = 1`, nonzero
first-layer weight matrix and bias vector, and nonzero `tanh`-activated network evaluation at
$\mathbf{0} \in \mathbb{R}^2$. -/
theorem mgdlGradeStep_nondegenerate_witness_spec :
    mgdlGradeStep_nondegenerate_witness.depth = 1 ∧
      mgdlGradeStep_nondegenerate_witness.weights 0 ≠ 0 ∧
      mgdlGradeStep_nondegenerate_witness.biases 0 ≠ 0 ∧
      mgdlGradeStep_nondegenerate_witness.eval Real.tanh 0 ≠ 0 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h0; have := congrFun (congrFun h0 ⟨0, by decide⟩) ⟨0, by decide⟩
    simp [mgdlGradeStep_nondegenerate_witness, Matrix.of_apply] at this
  · intro h0; have h00 := congrArg (fun v : Euclid 2 ↦ v.ofLp ⟨0, by decide⟩) h0
    change (1 : ℝ) = (0 : Euclid 2).ofLp ⟨0, by decide⟩ at h00; norm_num at h00
  · intro h0; have h00 := congrArg (fun v : Euclid 2 ↦ v.ofLp ⟨0, by decide⟩) h0
    rw [MGDLGradeStep.eval_def, dnnEval_def] at h00
    dsimp only [mgdlGradeStep_nondegenerate_witness] at h00
    rw [dnnHiddenLayer_succ, dnnHiddenLayer_zero] at h00
    simp only [affineMap_apply, vecAct_apply, Fin.sum_univ_two, WithLp.ofLp_zero,
      Pi.zero_apply, Matrix.of_apply] at h00
    have ht : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) two_pos)
        (Real.cosh_pos 1)
    norm_num at h00; linarith

/-- Closed unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
def unitCube2 : Set (Euclid 2) := {x : Euclid 2 | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `unitCube2`. -/
@[simp, grind =]
theorem mem_unitCube2_iff {x : Euclid 2} :
    x ∈ unitCube2 ↔ ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Borel measurability of `unitCube2`. -/
theorem measurableSet_unitCube2 : MeasurableSet unitCube2 := by
  rw [show unitCube2 = ⋂ i : Fin 2, (fun x : Euclid 2 ↦ x.ofLp i) ⁻¹' Set.Icc (0 : ℝ) 1 by
    ext x; simp]
  exact MeasurableSet.iInter fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable isClosed_Icc.measurableSet

/-- Boundedness of `unitCube2`. -/
theorem isBounded_unitCube2 : Bornology.IsBounded unitCube2 := by
  refine (Metric.isBounded_closedBall (x := (0 : Euclid 2)) (r := 2)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 2, ‖x.ofLp i‖ ^ 2) ≤ 2 ^ 2 := by
    rw [Fin.sum_univ_two]
    have h0 := mem_unitCube2_iff.mp hx 0; have h1 := mem_unitCube2_iff.mp hx 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0.1, abs_of_nonneg h1.1]
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by norm_num))

/-- Unit Lebesgue measure of `unitCube2`. -/
theorem volume_unitCube2 : volume unitCube2 = 1 := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2)).symm.measure_preimage measurableSet_unitCube2.nullMeasurableSet
  rw [MeasurableEquiv.symm_symm, show (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' unitCube2 =
    Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) by
      ext y; simp [Pi.le_def, Fin.forall_fin_two]; tauto] at hmp
  rw [← hmp, volume_pi_pi]; simp

/-- Layer width sequence $m_0 = 2, m_1 = 3, m_{k+2} = 4$ with strictly positive pooling window
sizes $\mu_1 = 1 > 0$ and $\mu_{k+2} = 2 > 0$ relative to output dimension $t = 2$. -/
@[expose] def salWitnessWidths : ℕ → ℕ | 0 => 2 | 1 => 3 | _ + 2 => 4

/-- Input width `salWitnessWidths 0 = 2`. -/
@[simp, grind =]
theorem salWitnessWidths_zero : salWitnessWidths 0 = 2 := by rfl

/-- First hidden width `salWitnessWidths 1 = 3` ($\mu_1 = 1$). -/
@[simp, grind =]
theorem salWitnessWidths_one : salWitnessWidths 1 = 3 := by rfl

/-- Higher-grade hidden widths `salWitnessWidths (k + 2) = 4` ($\mu_{k+2} = 2$). -/
@[simp, grind =]
theorem salWitnessWidths_add_two (k : ℕ) : salWitnessWidths (k + 2) = 4 := by rfl

private theorem memLp_salNonlinearTarget :
    MemLp (fun x : Euclid 2 ↦ WithLp.toLp 2 fun i : Fin 2 ↦ (x.ofLp i) ^ 2) 2
      (volume.restrict unitCube2) :=
  memLp_domainL2_of_bounded_measurable measurableSet_unitCube2 isBounded_unitCube2
    (by fun_prop) (C := 2) fun x hx ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 := mem_unitCube2_iff.mp hx 0; have h1 := mem_unitCube2_iff.mp hx 1
      simp only [Real.norm_eq_abs, abs_sq]
      have hx0 : x.ofLp 0 ^ 2 ≤ 1 := by nlinarith [h0.1, h0.2]
      have hx1 : x.ofLp 1 ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
      have hsq : (x.ofLp 0 ^ 2) ^ 2 + (x.ofLp 1 ^ 2) ^ 2 ≤ 2 ^ 2 := by
        nlinarith [hx0, hx1, sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))

/-- Nonlinear multivariate quadratic target function $\mathbf{f}(x_1, x_2) := (x_1^2, x_2^2)$ in
$L_2([0, 1]^2, \mathbb{R}^2)$. -/
noncomputable def salNonlinearTarget : DomainL2 2 2 unitCube2 := memLp_salNonlinearTarget.toLp _

/-- Almost-everywhere pointwise evaluation of `salNonlinearTarget` on $[0, 1]^2$. -/
theorem coeFn_salNonlinearTarget :
    ⇑salNonlinearTarget =ᵐ[volume.restrict unitCube2]
      fun x : Euclid 2 ↦ WithLp.toLp 2 fun i : Fin 2 ↦ (x.ofLp i) ^ 2 :=
  MemLp.coeFn_toLp memLp_salNonlinearTarget

private lemma setIntegral_unitCube2_eq (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) :
    ∫ x in unitCube2, g (x.ofLp 0) (x.ofLp 1) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g t s := by
  have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hemb1 : MeasurableEmbedding (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hpre1 : (WithLp.toLp 2 : (Fin 2 → ℝ) → Euclid 2) ⁻¹' unitCube2 =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext y; simp [Pi.le_def, Fin.forall_fin_two]; tauto
  rw [← hmp1.setIntegral_preimage_emb hemb1 (fun x : Euclid 2 ↦ g (x.ofLp 0) (x.ofLp 1)) unitCube2]
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp, hpre1]
  have hmp2 := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hemb2 : MeasurableEmbedding (MeasurableEquiv.finTwoArrow (α := ℝ)).symm :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  have hpre2 : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹'
      (Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨t, s⟩; constructor
    · intro hp; exact ⟨by simpa [MeasurableEquiv.finTwoArrow] using hp 0 (Set.mem_univ 0),
        by simpa [MeasurableEquiv.finTwoArrow] using hp 1 (Set.mem_univ 1)⟩
    · rintro ⟨ht, hs⟩ i _; fin_cases i <;> simpa [MeasurableEquiv.finTwoArrow]
  have heq2 := hmp2.setIntegral_preimage_emb hemb2 (fun y : Fin 2 → ℝ ↦ g (y 0) (y 1))
    (Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1))
  rw [hpre2] at heq2
  have heq2' : ∫ (y : Fin 2 → ℝ) in Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
      g (y 0) (y 1) = ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, g p.1 p.2 :=
    heq2.symm.trans (setIntegral_congr_fun (isCompact_Icc.prod isCompact_Icc).measurableSet
      fun p _ ↦ by simp [MeasurableEquiv.finTwoArrow])
  have hint : IntegrableOn (Function.uncurry g) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [heq2', show (fun p : ℝ × ℝ ↦ g p.1 p.2) = Function.uncurry g from rfl,
    Measure.volume_eq_prod ℝ ℝ, MeasureTheory.setIntegral_prod (Function.uncurry g) hint]
  simp only [Function.uncurry_apply_pair, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private lemma integral_quad_res_const :
    ∫ t in (0 : ℝ)..1, (t ^ 2 - (t - 1 / 6)) = 0 := by
  have heq : (fun t : ℝ ↦ t ^ 2 - (t - 1 / 6)) =
      fun t : ℝ ↦ (t ^ 2 - t ^ 1) + (1 / 6 : ℝ) := by ext t; ring
  rw [heq, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const,
    intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 1)
      ((continuous_pow 1).intervalIntegrable 0 1),
    integral_pow, integral_pow, intervalIntegral.integral_const]; norm_num

private lemma integral_quad_res_id :
    ∫ t in (0 : ℝ)..1, (t ^ 2 - (t - 1 / 6)) * t = 0 := by
  have heq : (fun t : ℝ ↦ (t ^ 2 - (t - 1 / 6)) * t) =
      fun t : ℝ ↦ (t ^ 3 - t ^ 2) + (1 / 6 : ℝ) * t ^ 1 := by ext t; ring
  rw [heq, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (((continuous_pow 1).intervalIntegrable 0 1).const_mul _),
    intervalIntegral.integral_sub ((continuous_pow 3).intervalIntegrable 0 1)
      ((continuous_pow 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]; norm_num

private lemma integral_quad_res_shifted_sq :
    ∫ t in (0 : ℝ)..1, (t ^ 2 - (t - 1 / 6)) * (t - 1 / 6) ^ 2 = 1 / 180 := by
  have heq : (fun t : ℝ ↦ (t ^ 2 - (t - 1 / 6)) * (t - 1 / 6) ^ 2) =
      fun t : ℝ ↦ (((t ^ 4 - (4 / 3 : ℝ) * t ^ 3) + (19 / 36 : ℝ) * t ^ 2) -
        (1 / 12 : ℝ) * t ^ 1) + (1 / 216 : ℝ) := by ext t; ring
  have h4 := (continuous_pow 4).intervalIntegrable (μ := volume) 0 1
  have h3 := ((continuous_pow 3).intervalIntegrable (μ := volume) 0 1).const_mul (4 / 3 : ℝ)
  have h2 := ((continuous_pow 2).intervalIntegrable (μ := volume) 0 1).const_mul (19 / 36 : ℝ)
  have h1 := ((continuous_pow 1).intervalIntegrable (μ := volume) 0 1).const_mul (1 / 12 : ℝ)
  rw [heq, intervalIntegral.integral_add (((h4.sub h3).add h2).sub h1) intervalIntegrable_const,
    intervalIntegral.integral_sub ((h4.sub h3).add h2) h1,
    intervalIntegral.integral_add (h4.sub h3) h2, intervalIntegral.integral_sub h4 h3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow, integral_pow,
    intervalIntegral.integral_const]; norm_num

private theorem memLp_salGrade1Target :
    MemLp (fun x : Euclid 2 ↦ WithLp.toLp 2 fun i : Fin 2 ↦ x.ofLp i - 1 / 6) 2
      (volume.restrict unitCube2) :=
  memLp_domainL2_of_bounded_measurable measurableSet_unitCube2 isBounded_unitCube2
    (by fun_prop) (C := 2) fun x hx ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 := mem_unitCube2_iff.mp hx 0; have h1 := mem_unitCube2_iff.mp hx 1
      simp only [Real.norm_eq_abs, sq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith [h0.1, h0.2, h1.1, h1.2])).trans_eq
        (Real.sqrt_sq (by norm_num))

private noncomputable def salGrade1Target : DomainL2 2 2 unitCube2 := memLp_salGrade1Target.toLp _

private lemma coeFn_salGrade1Target :
    ⇑salGrade1Target =ᵐ[volume.restrict unitCube2]
      fun x : Euclid 2 ↦ WithLp.toLp 2 fun i : Fin 2 ↦ x.ofLp i - 1 / 6 :=
  MemLp.coeFn_toLp memLp_salGrade1Target

private lemma salGrade1Target_ne_zero : salGrade1Target ≠ 0 := by
  intro h0
  have hint0 : ∫ x in unitCube2, ((salGrade1Target : Euclid 2 → Euclid 2) x).ofLp 0 = 0 := by
    rw [h0]
    have hz : (fun x : Euclid 2 ↦ (((0 : DomainL2 2 2 unitCube2) : Euclid 2 → Euclid 2) x).ofLp 0)
        =ᵐ[volume.restrict unitCube2] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero (Euclid 2) 2 (volume.restrict unitCube2)] with x hx
      rw [hx]; simp
    rw [integral_congr_ae hz, setIntegral_const, smul_zero]
  have hint1 : ∫ x in unitCube2, ((salGrade1Target : Euclid 2 → Euclid 2) x).ofLp 0 = 1 / 3 := by
    have hae : (fun x : Euclid 2 ↦ ((salGrade1Target : Euclid 2 → Euclid 2) x).ofLp 0) =ᵐ[
        volume.restrict unitCube2] fun x : Euclid 2 ↦ x.ofLp 0 - 1 / 6 := by
      filter_upwards [coeFn_salGrade1Target] with x hx; rw [hx]
    rw [integral_congr_ae hae, setIntegral_unitCube2_eq (fun t _s ↦ t - 1 / 6) (by fun_prop)]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const,
      show (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 1 by ext x; ring,
      integral_pow, intervalIntegral.integral_const]; norm_num
  linarith

private lemma inner_res_salGrade1Target_eq_zero_of_affine (w : DomainL2 2 2 unitCube2)
    (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ)
    (hw : ⇑w =ᵐ[volume.restrict unitCube2] fun x : Euclid 2 ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      if i.1 = 0 then a₀ * x.ofLp 0 + b₀ * x.ofLp 1 + c₀
      else a₁ * x.ofLp 0 + b₁ * x.ofLp 1 + c₁) :
    inner ℝ (salNonlinearTarget - salGrade1Target) w = 0 := by
  rw [inner_domainL2_eq_sum_integral, Fin.sum_univ_two]
  have hc0 : ∫ x in unitCube2,
      (((salNonlinearTarget - salGrade1Target : DomainL2 2 2 unitCube2) :
        Euclid 2 → Euclid 2) x).ofLp 0 * ((w : Euclid 2 → Euclid 2) x).ofLp 0 = 0 := by
    have hae : (fun x : Euclid 2 ↦
        (((salNonlinearTarget - salGrade1Target : DomainL2 2 2 unitCube2) :
          Euclid 2 → Euclid 2) x).ofLp 0 * ((w : Euclid 2 → Euclid 2) x).ofLp 0) =ᵐ[
        volume.restrict unitCube2] fun x : Euclid 2 ↦
          ((x.ofLp 0) ^ 2 - (x.ofLp 0 - 1 / 6)) * (a₀ * x.ofLp 0 + b₀ * x.ofLp 1 + c₀) := by
      filter_upwards [Lp.coeFn_sub salNonlinearTarget salGrade1Target, coeFn_salNonlinearTarget,
        coeFn_salGrade1Target, hw] with x hsub hfx hg1x hwx
      rw [hsub, Pi.sub_apply, hfx, hg1x, hwx]; simp
    rw [integral_congr_ae hae, setIntegral_unitCube2_eq
      (fun t s ↦ (t ^ 2 - (t - 1 / 6)) * (a₀ * t + b₀ * s + c₀)) (by fun_prop)]
    have hin : ∀ t : ℝ, (∫ s in (0 : ℝ)..1, (t ^ 2 - (t - 1 / 6)) * (a₀ * t + b₀ * s + c₀)) =
        a₀ * ((t ^ 2 - (t - 1 / 6)) * t) + (b₀ / 2 + c₀) * (t ^ 2 - (t - 1 / 6)) := fun t ↦ by
      have heq : (fun s : ℝ ↦ (t ^ 2 - (t - 1 / 6)) * (a₀ * t + b₀ * s + c₀)) =
          fun s : ℝ ↦ ((t ^ 2 - (t - 1 / 6)) * (a₀ * t + c₀)) +
            ((t ^ 2 - (t - 1 / 6)) * b₀) * s ^ 1 := by ext s; ring
      rw [heq, intervalIntegral.integral_add intervalIntegrable_const
          (((continuous_pow 1).intervalIntegrable 0 1).const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    simp_rw [hin]
    rw [intervalIntegral.integral_add
        ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _)
        ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_quad_res_id, integral_quad_res_const]; ring
  have hc1 : ∫ x in unitCube2,
      (((salNonlinearTarget - salGrade1Target : DomainL2 2 2 unitCube2) :
        Euclid 2 → Euclid 2) x).ofLp 1 * ((w : Euclid 2 → Euclid 2) x).ofLp 1 = 0 := by
    have hae : (fun x : Euclid 2 ↦
        (((salNonlinearTarget - salGrade1Target : DomainL2 2 2 unitCube2) :
          Euclid 2 → Euclid 2) x).ofLp 1 * ((w : Euclid 2 → Euclid 2) x).ofLp 1) =ᵐ[
        volume.restrict unitCube2] fun x : Euclid 2 ↦
          ((x.ofLp 1) ^ 2 - (x.ofLp 1 - 1 / 6)) * (a₁ * x.ofLp 0 + b₁ * x.ofLp 1 + c₁) := by
      filter_upwards [Lp.coeFn_sub salNonlinearTarget salGrade1Target, coeFn_salNonlinearTarget,
        coeFn_salGrade1Target, hw] with x hsub hfx hg1x hwx
      rw [hsub, Pi.sub_apply, hfx, hg1x, hwx]; simp
    rw [integral_congr_ae hae, setIntegral_unitCube2_eq
      (fun t s ↦ (s ^ 2 - (s - 1 / 6)) * (a₁ * t + b₁ * s + c₁)) (by fun_prop)]
    have hin : ∀ t : ℝ,
        (∫ s in (0 : ℝ)..1, (s ^ 2 - (s - 1 / 6)) * (a₁ * t + b₁ * s + c₁)) = 0 := fun t ↦ by
      have heq : (fun s : ℝ ↦ (s ^ 2 - (s - 1 / 6)) * (a₁ * t + b₁ * s + c₁)) =
          fun s : ℝ ↦ b₁ * ((s ^ 2 - (s - 1 / 6)) * s) +
            (a₁ * t + c₁) * (s ^ 2 - (s - 1 / 6)) := by ext s; ring
      rw [heq, intervalIntegral.integral_add
          ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _)
          ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_quad_res_id, integral_quad_res_const]; ring
    simp_rw [hin, intervalIntegral.integral_zero]
  rw [hc0, hc1, add_zero]

private lemma inner_res_salGrade1Target_mul_sq (w : DomainL2 2 2 unitCube2) (c : ℝ)
    (hw : ⇑w =ᵐ[volume.restrict unitCube2]
      fun x : Euclid 2 ↦ WithLp.toLp 2 fun i : Fin 2 ↦ c * (x.ofLp i - 1 / 6) ^ 2) :
    inner ℝ (salNonlinearTarget - salGrade1Target) w = c / 90 := by
  rw [inner_domainL2_eq_sum_integral, Fin.sum_univ_two]
  have hc0 : ∫ x in unitCube2,
      (((salNonlinearTarget - salGrade1Target : DomainL2 2 2 unitCube2) :
        Euclid 2 → Euclid 2) x).ofLp 0 * ((w : Euclid 2 → Euclid 2) x).ofLp 0 = c / 180 := by
    have hae : (fun x : Euclid 2 ↦
        (((salNonlinearTarget - salGrade1Target : DomainL2 2 2 unitCube2) :
          Euclid 2 → Euclid 2) x).ofLp 0 * ((w : Euclid 2 → Euclid 2) x).ofLp 0) =ᵐ[
        volume.restrict unitCube2] fun x : Euclid 2 ↦
          c * (((x.ofLp 0) ^ 2 - (x.ofLp 0 - 1 / 6)) * (x.ofLp 0 - 1 / 6) ^ 2) := by
      filter_upwards [Lp.coeFn_sub salNonlinearTarget salGrade1Target, coeFn_salNonlinearTarget,
        coeFn_salGrade1Target, hw] with x hsub hfx hg1x hwx
      rw [hsub, Pi.sub_apply, hfx, hg1x, hwx]; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
    rw [integral_congr_ae hae, integral_const_mul, setIntegral_unitCube2_eq
      (fun t _s ↦ (t ^ 2 - (t - 1 / 6)) * (t - 1 / 6) ^ 2) (by fun_prop)]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul, integral_quad_res_shifted_sq]
    ring
  have hc1 : ∫ x in unitCube2,
      (((salNonlinearTarget - salGrade1Target : DomainL2 2 2 unitCube2) :
        Euclid 2 → Euclid 2) x).ofLp 1 * ((w : Euclid 2 → Euclid 2) x).ofLp 1 = c / 180 := by
    have hae : (fun x : Euclid 2 ↦
        (((salNonlinearTarget - salGrade1Target : DomainL2 2 2 unitCube2) :
          Euclid 2 → Euclid 2) x).ofLp 1 * ((w : Euclid 2 → Euclid 2) x).ofLp 1) =ᵐ[
        volume.restrict unitCube2] fun x : Euclid 2 ↦
          c * (((x.ofLp 1) ^ 2 - (x.ofLp 1 - 1 / 6)) * (x.ofLp 1 - 1 / 6) ^ 2) := by
      filter_upwards [Lp.coeFn_sub salNonlinearTarget salGrade1Target, coeFn_salNonlinearTarget,
        coeFn_salGrade1Target, hw] with x hsub hfx hg1x hwx
      rw [hsub, Pi.sub_apply, hfx, hg1x, hwx]; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
    rw [integral_congr_ae hae, integral_const_mul, setIntegral_unitCube2_eq
      (fun _t s ↦ (s ^ 2 - (s - 1 / 6)) * (s - 1 / 6) ^ 2) (by fun_prop)]
    simp only [integral_quad_res_shifted_sq, intervalIntegral.integral_const, sub_zero, one_smul]
    ring
  rw [hc0, hc1]; ring

private lemma salGradeFnLp_ne_zero_of_inner_atom_ne_zero {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b)
    (k : ℕ) (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1)))
    (hinner : inner ℝ (salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k)
      (salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v) ≠ 0) :
    salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) ≠ 0 := by
  let K := salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k
  let ek := salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k
  let gk := salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)
  let w := salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v
  have hproj : K.starProjection ek = gk :=
    (eq_starProjection_iff_forall_norm_sq_le h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k ek gk
      (salGradeFnLp_mem_salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k)).mpr
      ((isSALSequence_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b).mp hsal k)
  intro hzero; change gk = 0 at hzero
  have hortho : inner ℝ (ek - K.starProjection ek) w = 0 :=
    K.starProjection_inner_eq_zero ek w
      (salAtomLp_mem_salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v)
  rw [hproj, hzero, sub_zero] at hortho; exact hinner hortho

private lemma norm_salOptErrorLp_succ_lt_of_gradeFn_ne_zero {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b)
    (k : ℕ) (hne : salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) ≠ 0) :
    ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ <
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ := by
  let K := salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k
  let ek := salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k
  let gk := salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)
  let ek1 := salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)
  have hgk_mem : gk ∈ K := salGradeFnLp_mem_salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k
  have hproj : K.starProjection ek = gk :=
    (eq_starProjection_iff_forall_norm_sq_le h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k ek gk
      hgk_mem).mpr ((isSALSequence_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b).mp hsal k)
  have hortho : inner ℝ ek1 gk = 0 := by
    have h0 := K.starProjection_inner_eq_zero ek gk hgk_mem
    rw [hproj] at h0; simpa only [ek1, ek, gk, salOptErrorLp_succ] using h0
  have hpyth : ‖ek‖ ^ 2 = ‖ek1‖ ^ 2 + ‖gk‖ ^ 2 := by
    have hsplit : ek = ek1 + gk := by
      change ek = salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1) + gk
      rw [salOptErrorLp_succ, sub_add_cancel]
    rw [hsplit, norm_add_sq_real, hortho]; ring
  have hgk_pos : 0 < ‖gk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Concrete non-degenerate multi-grade witness for SAL with nontrivial average pooling
($s = 2, t = 2, m_0 = 2, m_1 = 3, m_{k+2} = 4, \mu_1 = 1, \mu_{k+2} = 2$) on the nonlinear
quadratic target $\mathbf{f}(x_1, x_2) = (x_1^2, x_2^2) \in L_2([0, 1]^2, \mathbb{R}^2)$ with
smooth activation $\sigma(z) = z^2$ ($\sigma(0) = 0$): both Grade 1 and Grade 2 approximations
are strictly nonzero, and the optimal error norm strictly decreases at both grades. -/
theorem salSequence_with_pooling_witness :
    ∃ (W : ∀ k : ℕ, Matrix (Fin (salWitnessWidths (k + 1))) (Fin (salWitnessWidths k)) ℝ)
      (b : ∀ k : ℕ, Euclid (salWitnessWidths (k + 1))),
      IsSALSequence measurableSet_unitCube2 isBounded_unitCube2
        (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
        (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
        salNonlinearTarget W b ∧
      salGradeFnLp (m := salWitnessWidths) measurableSet_unitCube2 isBounded_unitCube2
        (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
        (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
        2 W b 1 ≠ 0 ∧
      salGradeFnLp (m := salWitnessWidths) measurableSet_unitCube2 isBounded_unitCube2
        (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
        (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
        2 W b 2 ≠ 0 ∧
      (‖salOptErrorLp (m := salWitnessWidths) measurableSet_unitCube2 isBounded_unitCube2
          (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
          (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
          salNonlinearTarget W b 2‖ <
        ‖salOptErrorLp (m := salWitnessWidths) measurableSet_unitCube2 isBounded_unitCube2
          (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
          (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
          salNonlinearTarget W b 1‖ ∧
      ‖salOptErrorLp (m := salWitnessWidths) measurableSet_unitCube2 isBounded_unitCube2
          (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
          (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
          salNonlinearTarget W b 1‖ < ‖salNonlinearTarget‖) := by
  let S : Set (Euclid (salWitnessWidths 0)) := unitCube2
  let uM : MeasurableSet S := measurableSet_unitCube2
  let uB : Bornology.IsBounded S := isBounded_unitCube2
  let hσm := (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
  let hσb := Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2)
  let f : DomainL2 (salWitnessWidths 0) 2 S := salNonlinearTarget
  let g1 : DomainL2 (salWitnessWidths 0) 2 S := salGrade1Target
  let W₀' : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else if i.1 = 2 ∧ j.1 = 1 then 2 else 0
  let b₀' : Euclid 3 := WithLp.toLp 2 fun i ↦ if i.1 = 0 ∨ i.1 = 2 then (-1 / 3 : ℝ) else 0
  let W₀ : Matrix (Fin (salWitnessWidths (0 + 1))) (Fin (salWitnessWidths 0)) ℝ := W₀'
  let b₀ : Euclid (salWitnessWidths (0 + 1)) := b₀'
  let Winit : ∀ k : ℕ, Matrix (Fin (salWitnessWidths (k + 1))) (Fin (salWitnessWidths k)) ℝ :=
    fun k ↦ if h : k = 0 then h ▸ W₀ else 0
  let binit : ∀ k : ℕ, Euclid (salWitnessWidths (k + 1)) :=
    fun k ↦ if h : k = 0 then h ▸ b₀ else 0
  have hg1_ae : ⇑g1 =ᵐ[volume.restrict S] fun x : Euclid (salWitnessWidths 0) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ (let x' : Euclid 2 := x; x'.ofLp i - 1 / 6) :=
    coeFn_salGrade1Target
  have hg1_init : salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 Winit binit 0 W₀ b₀ = g1 := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 Winit binit 0 W₀ b₀,
      hg1_ae] with x hx hg
    rw [hx, hg, salAtom_def, salHidden_zero]; let x' : Euclid 2 := x
    change avgPoolTo 2 3 (affineMap W₀' b₀' x') = WithLp.toLp 2 fun i : Fin 2 ↦ x'.ofLp i - 1 / 6
    ext i; rw [avgPoolTo_apply_of_le (by decide : 2 ≤ 3), WithLp.ofLp_toLp]
    fin_cases i <;> · simp [Fin.sum_univ_two, affineMap_apply, W₀', b₀', Matrix.of_apply]; ring
  have hmin0 : ∀ (M : Matrix (Fin (salWitnessWidths 1)) (Fin (salWitnessWidths 0)) ℝ)
      (v : Euclid (salWitnessWidths 1)),
      ‖f - salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 Winit binit 0 W₀ b₀‖ ^ 2 ≤
        ‖f - salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 Winit binit 0 M v‖ ^ 2 := by
    refine (eq_starProjection_iff_forall_norm_sq_le (m := salWitnessWidths) uM uB hσm hσb 2
      Winit binit 0 f _ (salAtomLp_mem_salPoolSubspace (m := salWitnessWidths) uM uB hσm hσb 2
        Winit binit 0 W₀ b₀)).mp ?_
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (salAtomLp_mem_salPoolSubspace (m := salWitnessWidths) uM uB hσm hσb 2 Winit binit 0 W₀ b₀)
      fun w hw ↦ ?_
    obtain ⟨M, v, rfl⟩ :=
      (mem_salPoolSubspace_iff (m := salWitnessWidths) uM uB hσm hσb 2 Winit binit 0 w).mp hw
    let M' : Matrix (Fin 3) (Fin 2) ℝ := M; let v' : Euclid 3 := v
    have hw_ae : ⇑(salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 Winit binit 0 M v) =ᵐ[
        volume.restrict S] fun x : Euclid (salWitnessWidths 0) ↦ WithLp.toLp 2 fun i : Fin 2 ↦
          let x' : Euclid 2 := x
          if i.1 = 0 then ((M' 0 0 + M' 1 0) / 2) * x'.ofLp 0 +
            ((M' 0 1 + M' 1 1) / 2) * x'.ofLp 1 + (v'.ofLp 0 + v'.ofLp 1) / 2
          else ((M' 1 0 + M' 2 0) / 2) * x'.ofLp 0 +
            ((M' 1 1 + M' 2 1) / 2) * x'.ofLp 1 + (v'.ofLp 1 + v'.ofLp 2) / 2 := by
      filter_upwards [coeFn_salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2
        Winit binit 0 M v] with x hx
      rw [hx, salAtom_def, salHidden_zero]; let x' : Euclid 2 := x
      change avgPoolTo 2 3 (affineMap M' v' x') = _
      ext i; rw [avgPoolTo_apply_of_le (by decide : 2 ≤ 3), WithLp.ofLp_toLp]
      fin_cases i <;> · simp [Fin.sum_univ_two, affineMap_apply]; ring
    rw [hg1_init]
    exact inner_res_salGrade1Target_eq_zero_of_affine
      (salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 Winit binit 0 M v)
      ((M' 0 0 + M' 1 0) / 2) ((M' 0 1 + M' 1 1) / 2) ((v'.ofLp 0 + v'.ofLp 1) / 2)
      ((M' 1 0 + M' 2 0) / 2) ((M' 1 1 + M' 2 1) / 2) ((v'.ofLp 1 + v'.ofLp 2) / 2) hw_ae
  obtain ⟨W, b, hW0, hb0, hsal⟩ :=
    exists_salSequence_extending_grade1 (m := salWitnessWidths) uM uB hσm hσb f W₀ b₀ hmin0
  have hf1_eq : salGradeFnLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 1 = g1 := by
    rw [salGradeFnLp_succ, hW0, hb0, Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 0 W₀ b₀,
      hg1_ae] with x hx hg
    rw [hx, hg, salAtom_def, salHidden_zero]; let x' : Euclid 2 := x
    change avgPoolTo 2 3 (affineMap W₀' b₀' x') = WithLp.toLp 2 fun i : Fin 2 ↦ x'.ofLp i - 1 / 6
    ext i; rw [avgPoolTo_apply_of_le (by decide : 2 ≤ 3), WithLp.ofLp_toLp]
    fin_cases i <;> · simp [Fin.sum_univ_two, affineMap_apply, W₀', b₀', Matrix.of_apply]; ring
  have hf1_ne : salGradeFnLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 1 ≠ 0 :=
    hf1_eq.symm ▸ salGrade1Target_ne_zero
  let M₁' : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 3 else if i.1 = 3 ∧ j.1 = 2 then 3 else 0
  let M₁ : Matrix (Fin (salWitnessWidths (1 + 1))) (Fin (salWitnessWidths 1)) ℝ := M₁'
  have hw2_ae : ⇑(salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 1 M₁ 0) =ᵐ[
      volume.restrict S] fun x : Euclid (salWitnessWidths 0) ↦
        WithLp.toLp 2 fun i : Fin 2 ↦ (let x' : Euclid 2 := x; 4 * (x'.ofLp i - 1 / 6) ^ 2) := by
    filter_upwards [coeFn_salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 1 M₁ 0] with x hx
    rw [hx, salAtom_def, salHidden_succ, salHidden_zero, hW0, hb0]; let x' : Euclid 2 := x
    change avgPoolTo 2 4 (affineMap M₁' 0 (vecAct (fun z : ℝ ↦ z ^ 2) (affineMap W₀' b₀' x'))) =
      WithLp.toLp 2 fun i : Fin 2 ↦ 4 * (x'.ofLp i - 1 / 6) ^ 2
    ext i; rw [avgPoolTo_apply_of_le (by decide : 2 ≤ 4), WithLp.ofLp_toLp]
    fin_cases i <;>
      · simp [Fin.sum_univ_three, Fin.sum_univ_two, affineMap_apply, vecAct_apply,
          W₀', b₀', M₁', Matrix.of_apply]; ring
  have hf2_ne : salGradeFnLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 2 ≠ 0 := by
    refine salGradeFnLp_ne_zero_of_inner_atom_ne_zero (m := salWitnessWidths) uM uB hσm hσb
      hsal 1 M₁ 0 ?_
    rw [salOptErrorLp_succ, salOptErrorLp_zero, hf1_eq]
    have hval : inner ℝ (salNonlinearTarget - salGrade1Target)
        (salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 1 M₁ 0) = 4 / 90 :=
      inner_res_salGrade1Target_mul_sq _ 4 hw2_ae
    change inner ℝ (salNonlinearTarget - salGrade1Target)
        (salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 1 M₁ 0) ≠ 0
    rw [hval]; norm_num
  have hlt2 := norm_salOptErrorLp_succ_lt_of_gradeFn_ne_zero (m := salWitnessWidths)
    uM uB hσm hσb hsal 1 hf2_ne
  have hlt1 := norm_salOptErrorLp_succ_lt_of_gradeFn_ne_zero (m := salWitnessWidths)
    uM uB hσm hσb hsal 0 hf1_ne
  rw [salOptErrorLp_zero] at hlt1
  exact ⟨W, b, hsal, hf1_ne, hf2_ne, hlt2, hlt1⟩

/-- Concrete non-degenerate multi-grade witness for square-matrix SAL ($s = 2, t = 2, \mu_k = 0$)
on the nonlinear quadratic target $\mathbf{f}(x_1, x_2) = (x_1^2, x_2^2) \in
L_2([0, 1]^2, \mathbb{R}^2)$ with smooth activation $\sigma(z) = z^2$ ($\sigma(0) = 0$): both
Grade 1 and Grade 2 approximations are strictly nonzero, and the optimal error norm strictly
decreases at both grades. -/
theorem squareSALSequence_witness :
    ∃ (W : ∀ k : ℕ, Matrix (Fin 2) (Fin (if k = 0 then 2 else 2)) ℝ)
      (b : ∀ _k : ℕ, Euclid 2),
      IsSquareSALSequence measurableSet_unitCube2 isBounded_unitCube2
        (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
        (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
        salNonlinearTarget W b ∧
      salGradeFnLp (m := fun k ↦ if k = 0 then 2 else 2) measurableSet_unitCube2
        isBounded_unitCube2 (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
        (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
        2 W b 1 ≠ 0 ∧
      salGradeFnLp (m := fun k ↦ if k = 0 then 2 else 2) measurableSet_unitCube2
        isBounded_unitCube2 (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
        (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
        2 W b 2 ≠ 0 ∧
      (‖salOptErrorLp (m := fun k ↦ if k = 0 then 2 else 2) measurableSet_unitCube2
          isBounded_unitCube2 (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
          (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
          salNonlinearTarget W b 2‖ <
        ‖salOptErrorLp (m := fun k ↦ if k = 0 then 2 else 2) measurableSet_unitCube2
          isBounded_unitCube2 (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
          (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
          salNonlinearTarget W b 1‖ ∧
      ‖salOptErrorLp (m := fun k ↦ if k = 0 then 2 else 2) measurableSet_unitCube2
          isBounded_unitCube2 (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
          (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
          salNonlinearTarget W b 1‖ < ‖salNonlinearTarget‖) := by
  let mSq : ℕ → ℕ := fun k ↦ if k = 0 then 2 else 2
  let S : Set (Euclid (mSq 0)) := unitCube2
  let uM : MeasurableSet S := measurableSet_unitCube2
  let uB : Bornology.IsBounded S := isBounded_unitCube2
  let hσm := (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
  let hσb := Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2)
  let f : DomainL2 (mSq 0) 2 S := salNonlinearTarget
  let g1 : DomainL2 (mSq 0) 2 S := salGrade1Target
  let W₀' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let b₀' : Euclid 2 := WithLp.toLp 2 fun _ ↦ (-1 / 6 : ℝ)
  let W₀ : Matrix (Fin (mSq (0 + 1))) (Fin (mSq 0)) ℝ := W₀'
  let b₀ : Euclid (mSq (0 + 1)) := b₀'
  let Winit : ∀ k : ℕ, Matrix (Fin (mSq (k + 1))) (Fin (mSq k)) ℝ :=
    fun k ↦ if h : k = 0 then h ▸ W₀ else 0
  let binit : ∀ k : ℕ, Euclid (mSq (k + 1)) :=
    fun k ↦ if h : k = 0 then h ▸ b₀ else 0
  have hg1_ae : ⇑g1 =ᵐ[volume.restrict S] fun x : Euclid (mSq 0) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ (let x' : Euclid 2 := x; x'.ofLp i - 1 / 6) :=
    coeFn_salGrade1Target
  have hg1_init : salAtomLp (m := mSq) uM uB hσm hσb 2 Winit binit 0 W₀ b₀ = g1 := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp (m := mSq) uM uB hσm hσb 2 Winit binit 0 W₀ b₀,
      hg1_ae] with x hx hg
    rw [hx, hg, salAtom_def, salHidden_zero]; let x' : Euclid 2 := x
    change avgPoolTo 2 2 (affineMap W₀' b₀' x') = WithLp.toLp 2 fun i : Fin 2 ↦ x'.ofLp i - 1 / 6
    rw [avgPoolTo_self]; ext i
    fin_cases i <;>
      · simp [ContinuousLinearMap.id_apply, Fin.sum_univ_two, affineMap_apply, W₀', b₀',
          Matrix.of_apply]; ring
  have hmin0 : ∀ (M : Matrix (Fin (mSq 1)) (Fin (mSq 0)) ℝ) (v : Euclid (mSq 1)),
      ‖f - salAtomLp (m := mSq) uM uB hσm hσb 2 Winit binit 0 W₀ b₀‖ ^ 2 ≤
        ‖f - salAtomLp (m := mSq) uM uB hσm hσb 2 Winit binit 0 M v‖ ^ 2 := by
    refine (eq_starProjection_iff_forall_norm_sq_le (m := mSq) uM uB hσm hσb 2
      Winit binit 0 f _ (salAtomLp_mem_salPoolSubspace (m := mSq) uM uB hσm hσb 2
        Winit binit 0 W₀ b₀)).mp ?_
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (salAtomLp_mem_salPoolSubspace (m := mSq) uM uB hσm hσb 2 Winit binit 0 W₀ b₀) fun w hw ↦ ?_
    obtain ⟨M, v, rfl⟩ :=
      (mem_salPoolSubspace_iff (m := mSq) uM uB hσm hσb 2 Winit binit 0 w).mp hw
    let M' : Matrix (Fin 2) (Fin 2) ℝ := M; let v' : Euclid 2 := v
    rw [hg1_init]
    exact inner_res_salGrade1Target_eq_zero_of_affine
      (salAtomLp (m := mSq) uM uB hσm hσb 2 Winit binit 0 M v)
      (M' 0 0) (M' 0 1) (v'.ofLp 0) (M' 1 0) (M' 1 1) (v'.ofLp 1) (by
        filter_upwards [coeFn_salAtomLp (m := mSq) uM uB hσm hσb 2 Winit binit 0 M v] with x hx
        rw [hx, salAtom_def, salHidden_zero]
        change avgPoolTo 2 2 (affineMap M' v' x) = _
        rw [avgPoolTo_self]; ext i
        fin_cases i <;> · simp [ContinuousLinearMap.id_apply, Fin.sum_univ_two, affineMap_apply])
  obtain ⟨W, b, hW0, hb0, hsal⟩ :=
    exists_salSequence_extending_grade1 (m := mSq) uM uB hσm hσb f W₀ b₀ hmin0
  have hf1_eq : salGradeFnLp (m := mSq) uM uB hσm hσb 2 W b 1 = g1 := by
    rw [salGradeFnLp_succ, hW0, hb0, Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp (m := mSq) uM uB hσm hσb 2 W b 0 W₀ b₀,
      hg1_ae] with x hx hg
    rw [hx, hg, salAtom_def, salHidden_zero]; let x' : Euclid 2 := x
    change avgPoolTo 2 2 (affineMap W₀' b₀' x') = WithLp.toLp 2 fun i : Fin 2 ↦ x'.ofLp i - 1 / 6
    rw [avgPoolTo_self]; ext i
    fin_cases i <;>
      · simp [ContinuousLinearMap.id_apply, Fin.sum_univ_two, affineMap_apply, W₀', b₀',
          Matrix.of_apply]; ring
  have hf1_ne : salGradeFnLp (m := mSq) uM uB hσm hσb 2 W b 1 ≠ 0 :=
    hf1_eq.symm ▸ salGrade1Target_ne_zero
  let M₁ : Matrix (Fin (mSq (1 + 1))) (Fin (mSq 1)) ℝ := W₀'
  have hw2_ae : ⇑(salAtomLp (m := mSq) uM uB hσm hσb 2 W b 1 M₁ 0) =ᵐ[
      volume.restrict S] fun x : Euclid (mSq 0) ↦
        WithLp.toLp 2 fun i : Fin 2 ↦ (let x' : Euclid 2 := x; 1 * (x'.ofLp i - 1 / 6) ^ 2) := by
    filter_upwards [coeFn_salAtomLp (m := mSq) uM uB hσm hσb 2 W b 1 M₁ 0] with x hx
    rw [hx, salAtom_def, salHidden_succ, salHidden_zero, hW0, hb0]; let x' : Euclid 2 := x
    change avgPoolTo 2 2 (affineMap W₀' 0 (vecAct (fun z : ℝ ↦ z ^ 2) (affineMap W₀' b₀' x'))) =
      WithLp.toLp 2 fun i : Fin 2 ↦ 1 * (x'.ofLp i - 1 / 6) ^ 2
    rw [avgPoolTo_self]; ext i
    fin_cases i <;>
      · simp [ContinuousLinearMap.id_apply, Fin.sum_univ_two, affineMap_apply, vecAct_apply,
          W₀', b₀', Matrix.of_apply]; ring
  have hf2_ne : salGradeFnLp (m := mSq) uM uB hσm hσb 2 W b 2 ≠ 0 := by
    refine salGradeFnLp_ne_zero_of_inner_atom_ne_zero (m := mSq) uM uB hσm hσb hsal 1 M₁ 0 ?_
    rw [salOptErrorLp_succ, salOptErrorLp_zero, hf1_eq]
    have hval : inner ℝ (salNonlinearTarget - salGrade1Target)
        (salAtomLp (m := mSq) uM uB hσm hσb 2 W b 1 M₁ 0) = 1 / 90 :=
      inner_res_salGrade1Target_mul_sq _ 1 hw2_ae
    change inner ℝ (salNonlinearTarget - salGrade1Target)
        (salAtomLp (m := mSq) uM uB hσm hσb 2 W b 1 M₁ 0) ≠ 0
    rw [hval]; norm_num
  have hlt2 := norm_salOptErrorLp_succ_lt_of_gradeFn_ne_zero (m := mSq)
    uM uB hσm hσb hsal 1 hf2_ne
  have hlt1 := norm_salOptErrorLp_succ_lt_of_gradeFn_ne_zero (m := mSq)
    uM uB hσm hσb hsal 0 hf1_ne
  rw [salOptErrorLp_zero] at hlt1
  exact ⟨W, b, (isSquareSALSequence_iff_isSALSequence uM uB hσm hσb salNonlinearTarget W b).mpr
    hsal, hf1_ne, hf2_ne, hlt2, hlt1⟩

/-- Concrete non-degenerate witness for the convergence hypothesis
$\|\mathbf{e}_k^{P*}\| \to 0$ of `Theorem \ref{Theorem-error-Pooling3}` with nontrivial average
pooling (`salWitnessWidths`): on the nonzero target $\mathbf{f}(x_1, x_2) = (x_1 - \frac{1}{6},
x_2 - \frac{1}{6}) \in L_2([0, 1]^2, \mathbb{R}^2)$ with $\sigma(z) = z^2$, Grade 1 recovers
$\mathbf{f}$ exactly ($\mathbf{f}_1^P = \mathbf{f} \ne \mathbf{0}$), every subsequent optimal
error vanishes ($\mathbf{e}_k^{P*} = \mathbf{0}$ for all $k \ge 1$), and
$\|\mathbf{e}_k^{P*}\| \to 0$. -/
theorem salSequence_convergent_witness :
    ∃ (f : DomainL2 (salWitnessWidths 0) 2 unitCube2)
      (W : ∀ k : ℕ, Matrix (Fin (salWitnessWidths (k + 1))) (Fin (salWitnessWidths k)) ℝ)
      (b : ∀ k : ℕ, Euclid (salWitnessWidths (k + 1))),
      f ≠ 0 ∧
      IsSALSequence measurableSet_unitCube2 isBounded_unitCube2
        (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
        (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
        f W b ∧
      salGradeFnLp (m := salWitnessWidths) measurableSet_unitCube2 isBounded_unitCube2
        (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
        (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
        2 W b 1 ≠ 0 ∧
      Tendsto (fun k : ℕ ↦
        ‖salOptErrorLp (m := salWitnessWidths) measurableSet_unitCube2 isBounded_unitCube2
          (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
          (Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2))
          f W b k‖) atTop (𝓝 0) := by
  let S : Set (Euclid (salWitnessWidths 0)) := unitCube2
  let uM : MeasurableSet S := measurableSet_unitCube2
  let uB : Bornology.IsBounded S := isBounded_unitCube2
  let hσm := (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
  let hσb := Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2)
  let f : DomainL2 (salWitnessWidths 0) 2 S := salGrade1Target
  let W₀' : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else if i.1 = 2 ∧ j.1 = 1 then 2 else 0
  let b₀' : Euclid 3 := WithLp.toLp 2 fun i ↦ if i.1 = 0 ∨ i.1 = 2 then (-1 / 3 : ℝ) else 0
  let W₀ : Matrix (Fin (salWitnessWidths (0 + 1))) (Fin (salWitnessWidths 0)) ℝ := W₀'
  let b₀ : Euclid (salWitnessWidths (0 + 1)) := b₀'
  let W : ∀ k : ℕ, Matrix (Fin (salWitnessWidths (k + 1))) (Fin (salWitnessWidths k)) ℝ :=
    fun k ↦ if h : k = 0 then h ▸ W₀ else 0
  let b : ∀ k : ℕ, Euclid (salWitnessWidths (k + 1)) :=
    fun k ↦ if h : k = 0 then h ▸ b₀ else 0
  have hg1_ae : ⇑f =ᵐ[volume.restrict S] fun x : Euclid (salWitnessWidths 0) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ (let x' : Euclid 2 := x; x'.ofLp i - 1 / 6) :=
    coeFn_salGrade1Target
  have hf1 : salGradeFnLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 1 = f := by
    rw [salGradeFnLp_succ, Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp (m := salWitnessWidths) uM uB hσm hσb 2 W b 0 (W 0) (b 0),
      hg1_ae] with x hx hg
    rw [hx, hg, salAtom_def, salHidden_zero]; let x' : Euclid 2 := x
    change avgPoolTo 2 3 (affineMap W₀' b₀' x') = WithLp.toLp 2 fun i : Fin 2 ↦ x'.ofLp i - 1 / 6
    ext i; rw [avgPoolTo_apply_of_le (by decide : 2 ≤ 3), WithLp.ofLp_toLp]
    fin_cases i <;> · simp [Fin.sum_univ_two, affineMap_apply, W₀', b₀', Matrix.of_apply]; ring
  have hg_zero : ∀ k : ℕ, k ≠ 0 →
      salGradeFnLp (m := salWitnessWidths) uM uB hσm hσb 2 W b (k + 1) = 0 := by
    intro k hk
    rw [salGradeFnLp_succ, show W k = 0 from dite_eq_right_iff.mpr fun h ↦ absurd h hk,
      show b k = 0 from dite_eq_right_iff.mpr fun h ↦ absurd h hk,
      ← salFeatureMap_apply (m := salWitnessWidths) uM uB hσm hσb 2 W b k (0, 0)]
    exact (salFeatureMap (m := salWitnessWidths) uM uB hσm hσb 2 W b k).map_zero
  have herr_zero : ∀ k : ℕ, 1 ≤ k →
      salOptErrorLp (m := salWitnessWidths) uM uB hσm hσb f W b k = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [salOptErrorLp_succ, salOptErrorLp_zero, hf1, sub_self]
      · rw [salOptErrorLp_succ, ih (Nat.pos_of_ne_zero hk0), hg_zero k hk0, sub_zero]
  have hsal : IsSALSequence uM uB hσm hσb f W b := by
    rw [isSALSequence_iff]
    intro k M v
    cases k with
    | zero =>
      rw [salOptErrorLp_zero, hf1, sub_self, norm_zero, sq, mul_zero]
      exact sq_nonneg _
    | succ k =>
      rw [herr_zero (k + 1) (Nat.succ_le_succ (Nat.zero_le k)),
        hg_zero (k + 1) (Nat.succ_ne_zero k), sub_self, norm_zero, sq, mul_zero]
      exact sq_nonneg _
  have hconv : Tendsto (fun k : ℕ ↦
      ‖salOptErrorLp (m := salWitnessWidths) uM uB hσm hσb f W b k‖) atTop (𝓝 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
    rw [herr_zero k hk, norm_zero]
  exact ⟨f, W, b, salGrade1Target_ne_zero, hsal, hf1.symm ▸ salGrade1Target_ne_zero, hconv⟩

end Papers.arxiv_2305_07996
