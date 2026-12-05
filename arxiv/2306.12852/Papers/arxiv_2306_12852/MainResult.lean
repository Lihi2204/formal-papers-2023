module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio A. DiMarco, "Zygmund graphs are
   thin for doubling measures", arXiv:2306.12852 (v1), https://arxiv.org/abs/2306.12852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.ThinSet
public import Papers.arxiv_2306_12852.OffsetBalls

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Zygmund Graphs Are Thin for Doubling Measures

This module establishes the main theorem of Claudio A. DiMarco, *Zygmund graphs are thin for
doubling measures* (`arXiv:2306.12852v1`), proving that the Euclidean graph of every real-valued
Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$ has measure zero under every locally finite
globally doubling measure on $\mathbb{R}^{d+1}$ and is therefore thin for doubling measures. We
also recall Lipschitz graph thinness, pair the main theorem with a sharp local-finiteness repair,
a compiling counting-measure counterexample for the paper's unguarded closed-ball half-radius
doubling condition, and a Lebesgue-measure infinite deleted-neighborhood witness, together with
joint intended-domain non-vacuity benchmarks on critical non-Lipschitz Weierstrass Zygmund graphs.

1. **Universal doubling-measure nullity and thinness of Lipschitz and Zygmund graphs**: recalling
   Lipschitz graph thinness
   (`Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph_of_lipschitzWith`) and
   combining closedness of continuous Euclidean graphs
   (`Papers.«arxiv-2306.12852».isClosed_euclideanGraph`), quantitative offset balls in deleted
   thickenings (`Papers.«arxiv-2306.12852».exists_offset_ball_euclideanGraph_le_of_isHomZygmund`),
   and the offset-ball Vitali nullity theorem
   (`MeasureTheory.measure_eq_zero_of_isClosed_of_offset_balls_thickening`) to deduce
   `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_isDoublingMeasure_of_isHomZygmund`,
   `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_isDoublingMeasure`,
   `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph_of_isHomZygmund`,
   `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph`, and their specializations
   to `MeasureTheory.IsDoublingMetricMeasure` and Lebesgue `MeasureTheory.volume`.
2. **Sharp local-finiteness repair, counting-measure counterexample, and Lebesgue thickening
   witness**: proving
   `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_closedBall_half` for locally finite
   measures satisfying $\mu(\overline{B}(x, r)) \le C \mu(\overline{B}(x, r/2))$ on nonempty closed
   balls, refuting the unguarded formulation without local finiteness via counting measure
   (`Papers.«arxiv-2306.12852».count_closedBall_half_and_euclideanGraph_ne_zero`,
   `Papers.«arxiv-2306.12852».exists_memZygmundClass_and_closedBall_half_and_measure_ne_zero`), and
   certifying that the deleted $\delta$-thickening of the zero graph has infinite Lebesgue measure
   (`Papers.«arxiv-2306.12852».volume_thickening_sdiff_euclideanGraph_zero_eq_top`).
3. **Non-Lipschitz critical Weierstrass Zygmund graph benchmarks**: proving global non-Lipschitzness
   of Hardy's critical odd-integer series `TauCeti.weierstrassCos 5`
   (`Papers.«arxiv-2306.12852».not_exists_lipschitzWith_weierstrassCos_five`), lifting to
   `Papers.«arxiv-2306.12852».euclideanWeierstrassCosFive`, and certifying joint intended-domain
   non-vacuity for both `Papers.«arxiv-2306.12852».euclideanWeierstrassCosFive` and
   `TauCeti.euclideanWeierstrassSinFour`, as well as thinness of arbitrary continuous linear
   pullbacks of `TauCeti.weierstrassCos`.

## Main declarations

* `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph_of_lipschitzWith`
* `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_isDoublingMeasure_of_isHomZygmund`,
  `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_isDoublingMeasure`
* `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph_of_isHomZygmund`,
  `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph`
* `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_isHomZygmund`,
  `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero`,
  `Papers.«arxiv-2306.12852».volume_euclideanGraph_eq_zero_of_isHomZygmund`,
  `Papers.«arxiv-2306.12852».volume_euclideanGraph_eq_zero`
* `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_closedBall_half`,
  `Papers.«arxiv-2306.12852».count_closedBall_half_and_euclideanGraph_ne_zero`,
  `Papers.«arxiv-2306.12852».exists_memZygmundClass_and_closedBall_half_and_measure_ne_zero`,
  `Papers.«arxiv-2306.12852».volume_thickening_sdiff_euclideanGraph_zero_eq_top`
* `Papers.«arxiv-2306.12852».not_exists_lipschitzWith_weierstrassCos_five`,
  `Papers.«arxiv-2306.12852».euclideanWeierstrassCosFive`,
  `Papers.«arxiv-2306.12852».euclideanWeierstrassCosFive_def`,
  `Papers.«arxiv-2306.12852».euclideanWeierstrassCosFive_apply`,
  `Papers.«arxiv-2306.12852».memZygmundClass_euclideanWeierstrassCosFive`,
  `Papers.«arxiv-2306.12852».not_exists_lipschitzWith_euclideanWeierstrassCosFive`
* `Papers.«arxiv-2306.12852».euclideanWeierstrassCosFive_thin_benchmark`,
  `Papers.«arxiv-2306.12852».euclideanWeierstrassSinFour_thin_benchmark`,
  `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph_weierstrassCos`

## Source correspondence

* `main.tex` (`arXiv:2306.12852v1`):
  * Section 1, Lipschitz graph thinness (lines 76, 88, 107):
    `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph_of_lipschitzWith`.
  * Section 1 & Section 2, `\label{main_result}` (lines 109–111 and 211–241):
    `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_isDoublingMeasure_of_isHomZygmund`,
    `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_isDoublingMeasure`,
    `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph_of_isHomZygmund`,
    `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph`,
    `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_isHomZygmund`,
    `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero`,
    `Papers.«arxiv-2306.12852».volume_euclideanGraph_eq_zero_of_isHomZygmund`,
    `Papers.«arxiv-2306.12852».volume_euclideanGraph_eq_zero`.
  * Section 2, `\label{doubling_def}` and local-finiteness step in `\label{main_result}`
    (lines 125–127 and 219):
    `Papers.«arxiv-2306.12852».measure_euclideanGraph_eq_zero_of_closedBall_half`,
    `Papers.«arxiv-2306.12852».count_closedBall_half_and_euclideanGraph_ne_zero`,
    `Papers.«arxiv-2306.12852».exists_memZygmundClass_and_closedBall_half_and_measure_ne_zero`,
    `Papers.«arxiv-2306.12852».volume_thickening_sdiff_euclideanGraph_zero_eq_top`.
  * Section 1, critical odd-integer Weierstrass Zygmund graphs (lines 90–98 and 109–111):
    `Papers.«arxiv-2306.12852».not_exists_lipschitzWith_weierstrassCos_five`,
    `Papers.«arxiv-2306.12852».euclideanWeierstrassCosFive`,
    `Papers.«arxiv-2306.12852».memZygmundClass_euclideanWeierstrassCosFive`,
    `Papers.«arxiv-2306.12852».not_exists_lipschitzWith_euclideanWeierstrassCosFive`,
    `Papers.«arxiv-2306.12852».euclideanWeierstrassCosFive_thin_benchmark`,
    `Papers.«arxiv-2306.12852».euclideanWeierstrassSinFour_thin_benchmark`,
    `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_euclideanGraph_weierstrassCos`.
-/

public section

namespace Papers.arxiv_2306_12852

open TauCeti MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Universal Doubling-Measure Nullity and Thinness of Lipschitz and Zygmund Graphs -/

/-- For every globally `K`-Lipschitz function $f : \mathbb{R}^d \to \mathbb{R}$, its Euclidean
graph `euclideanGraph f` in $\mathbb{R}^{d+1}$ is thin for doubling measures. -/
theorem isThinForDoublingMeasures_euclideanGraph_of_lipschitzWith {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    MeasureTheory.IsThinForDoublingMeasures (euclideanGraph f) := by
  rw [euclideanGraph_def]
  exact hf.isThinForDoublingMeasures_euclideanGraph

/-- For every homogeneous Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$ in
`TauCeti.IsHomZygmund` and every locally finite globally doubling measure $\mu$ on
$\mathbb{R}^{d+1}$, the Euclidean graph of $f$ has $\mu$-measure zero. -/
theorem measure_euclideanGraph_eq_zero_of_isDoublingMeasure_of_isHomZygmund {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHomZygmund f)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))))
    [MeasureTheory.IsDoublingMeasure μ] [MeasureTheory.IsLocallyFiniteMeasure μ] :
    μ (euclideanGraph f) = 0 := by
  obtain ⟨M, hM, hoff⟩ := exists_offset_ball_euclideanGraph_le_of_isHomZygmund hf
  exact MeasureTheory.measure_eq_zero_of_isClosed_of_offset_balls_thickening μ
    (isClosed_euclideanGraph (isHomZygmund_iff.mp hf).1) (K := 5 * M + 1) (by linarith) hoff

/-- For every Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$ in `TauCeti.MemZygmundClass` and
every locally finite globally doubling measure $\mu$ on $\mathbb{R}^{d+1}$, the Euclidean graph of
$f$ has $\mu$-measure zero. -/
theorem measure_euclideanGraph_eq_zero_of_isDoublingMeasure {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemZygmundClass f)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))))
    [MeasureTheory.IsDoublingMeasure μ] [MeasureTheory.IsLocallyFiniteMeasure μ] :
    μ (euclideanGraph f) = 0 :=
  measure_euclideanGraph_eq_zero_of_isDoublingMeasure_of_isHomZygmund hf.isHomZygmund μ

/-- For every homogeneous Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$ in
`TauCeti.IsHomZygmund`, its Euclidean graph in $\mathbb{R}^{d+1}$ is thin for doubling measures. -/
theorem isThinForDoublingMeasures_euclideanGraph_of_isHomZygmund {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHomZygmund f) :
    MeasureTheory.IsThinForDoublingMeasures (euclideanGraph f) := by
  obtain ⟨M, hM, hoff⟩ := exists_offset_ball_euclideanGraph_le_of_isHomZygmund hf
  exact MeasureTheory.isThinForDoublingMeasures_of_isClosed_of_offset_balls_thickening
    (isClosed_euclideanGraph (isHomZygmund_iff.mp hf).1) (K := 5 * M + 1) (by linarith) hoff

/-- **Zygmund graphs are thin for doubling measures**: for every Zygmund function
$f : \mathbb{R}^d \to \mathbb{R}$ in `TauCeti.MemZygmundClass`, its Euclidean graph in
$\mathbb{R}^{d+1}$ is thin for doubling measures. -/
theorem isThinForDoublingMeasures_euclideanGraph {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemZygmundClass f) :
    MeasureTheory.IsThinForDoublingMeasures (euclideanGraph f) :=
  isThinForDoublingMeasures_euclideanGraph_of_isHomZygmund hf.isHomZygmund

/-- Every globally doubling metric measure $\mu$ on $\mathbb{R}^{d+1}$ assigns outer measure zero
to the Euclidean graph of any homogeneous Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$. -/
theorem measure_euclideanGraph_eq_zero_of_isHomZygmund {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHomZygmund f)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))))
    [MeasureTheory.IsDoublingMetricMeasure μ] :
    μ (euclideanGraph f) = 0 :=
  measure_euclideanGraph_eq_zero_of_isDoublingMeasure_of_isHomZygmund hf μ

/-- Every globally doubling metric measure $\mu$ on $\mathbb{R}^{d+1}$ assigns outer measure zero
to the Euclidean graph of any Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$ in
`TauCeti.MemZygmundClass`. -/
theorem measure_euclideanGraph_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemZygmundClass f)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))))
    [MeasureTheory.IsDoublingMetricMeasure μ] :
    μ (euclideanGraph f) = 0 :=
  measure_euclideanGraph_eq_zero_of_isHomZygmund hf.isHomZygmund μ

/-- For every homogeneous Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$, its Euclidean graph
has $(d + 1)$-dimensional Lebesgue measure zero. -/
theorem volume_euclideanGraph_eq_zero_of_isHomZygmund {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsHomZygmund f) :
    MeasureTheory.volume (euclideanGraph f) = 0 := by
  have : MeasureTheory.IsDoublingMetricMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    MeasureTheory.isDoublingMetricMeasure_euclidean_volume (d + 1)
  exact measure_euclideanGraph_eq_zero_of_isHomZygmund hf MeasureTheory.volume

/-- For every Zygmund function $f : \mathbb{R}^d \to \mathbb{R}$ in `TauCeti.MemZygmundClass`, its
Euclidean graph has $(d + 1)$-dimensional Lebesgue measure zero. -/
theorem volume_euclideanGraph_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemZygmundClass f) :
    MeasureTheory.volume (euclideanGraph f) = 0 :=
  volume_euclideanGraph_eq_zero_of_isHomZygmund hf.isHomZygmund

/-! ### 2. Sharp Local-Finiteness Repair, Counting-Measure Disproof, and Lebesgue Thickening -/

/-- Locally finite repair for the closed-ball half-radius doubling hypothesis: if
$f : \mathbb{R}^d \to \mathbb{R}$ belongs to `TauCeti.MemZygmundClass` and $\mu$ is any locally
finite measure on $\mathbb{R}^{d+1}$ satisfying $\mu(\overline{B}(x, r)) \le C \mu(\overline{B}(x,
r/2))$ for all nonempty closed balls, then $\mu(\mathrm{euclideanGraph}(f)) = 0$. -/
theorem measure_euclideanGraph_eq_zero_of_closedBall_half {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemZygmundClass f)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))))
    [MeasureTheory.IsLocallyFiniteMeasure μ]
    (hdoub : ∃ C : ℝ, 0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ), (Metric.closedBall x r).Nonempty →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2))) :
    μ (euclideanGraph f) = 0 := by
  obtain ⟨C, -, hhalf⟩ := hdoub
  have hwith : MeasureTheory.IsDoublingMeasureWith (Real.toNNReal C) μ := by
    rw [MeasureTheory.isDoublingMeasureWith_iff]
    intro x r hr
    have h2r_pos : 0 < 2 * r := by positivity
    have hne : (Metric.closedBall x (2 * r)).Nonempty :=
      ⟨x, Metric.mem_closedBall_self h2r_pos.le⟩
    have hle := hhalf x (2 * r) hne
    rwa [mul_div_cancel_left₀ r two_ne_zero] at hle
  have : MeasureTheory.IsDoublingMeasure μ := hwith.isDoublingMeasure
  exact measure_euclideanGraph_eq_zero_of_isDoublingMeasure hf μ

private lemma closedBall_euclideanSpace_infinite_of_pos {d : ℕ}
    (x : EuclideanSpace ℝ (Fin (d + 1))) {r : ℝ} (hr : 0 < r) :
    (Metric.closedBall x r).Infinite := by
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    exact zero_ne_one he₀_norm
  let g : Set.Icc (0 : ℝ) r → EuclideanSpace ℝ (Fin (d + 1)) := fun t ↦ x + (t : ℝ) • e₀
  have hg_inj : Function.Injective g := fun s t hst ↦ Subtype.ext <|
    smul_left_injective ℝ he₀_ne (add_left_cancel hst)
  have hg_sub : Set.range g ⊆ Metric.closedBall x r := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg t.2.1, he₀_norm, mul_one]
    exact t.2.2
  have : Infinite (Set.Icc (0 : ℝ) r) := Set.infinite_coe_iff.mpr (Set.Icc_infinite hr)
  exact (Set.infinite_range_of_injective hg_inj).mono hg_sub

/-- On `EuclideanSpace ℝ (Fin (d + 1))`, counting measure `MeasureTheory.Measure.count` satisfies
the nonempty closed-ball half-radius doubling bound with constant `C = 1` and is an instance of
`MeasureTheory.IsDoublingMeasure`, yet assigns nonzero (infinite) measure to the Euclidean graph of
every function `f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
theorem count_closedBall_half_and_euclideanGraph_ne_zero {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ (x : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ), (Metric.closedBall x r).Nonempty →
      Measure.count (Metric.closedBall x r) ≤
        ENNReal.ofReal 1 * Measure.count (Metric.closedBall x (r / 2))) ∧
    IsDoublingMeasure (Measure.count : Measure (EuclideanSpace ℝ (Fin (d + 1)))) ∧
    Measure.count (euclideanGraph f) ≠ 0 := by
  refine ⟨fun x r hne ↦ ?_, ?_,
    Measure.count_ne_zero (euclideanGraph_nonempty f)⟩
  · obtain ⟨y, hy⟩ := hne
    have hr_nonneg : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hy)
    rcases eq_or_lt_of_le hr_nonneg with rfl | hr_pos
    · simp
    · rw [Measure.count_apply_infinite (closedBall_euclideanSpace_infinite_of_pos x hr_pos),
        Measure.count_apply_infinite
          (closedBall_euclideanSpace_infinite_of_pos x (half_pos hr_pos)),
        ENNReal.ofReal_one, one_mul]
  · have hwith :
        IsDoublingMeasureWith 1 (Measure.count : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [isDoublingMeasureWith_iff]
      intro x r hr
      rw [Measure.count_apply_infinite
          (closedBall_euclideanSpace_infinite_of_pos x (by positivity)),
        Measure.count_apply_infinite (closedBall_euclideanSpace_infinite_of_pos x hr),
        ENNReal.coe_one, one_mul]
    exact hwith.isDoublingMeasure

/-- In every positive dimension `d + 1`, there exist a genuinely non-Lipschitz Zygmund function
`f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ` and a Borel measure `μ` on
`EuclideanSpace ℝ (Fin (d + 2))` satisfying the unguarded nonempty closed-ball half-radius doubling
inequality such that `μ (euclideanGraph f) ≠ 0`, showing that local finiteness (or finiteness on
balls) cannot be omitted. -/
theorem exists_memZygmundClass_and_closedBall_half_and_measure_ne_zero (d : ℕ) :
    ∃ (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 2)))),
      MemZygmundClass f ∧
      (¬ ∃ K : ℝ≥0, LipschitzWith K f) ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ (x : EuclideanSpace ℝ (Fin (d + 2))) (r : ℝ), (Metric.closedBall x r).Nonempty →
          μ (Metric.closedBall x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2))) ∧
      μ (euclideanGraph f) ≠ 0 := by
  obtain ⟨hhalf, -, hne⟩ :=
    count_closedBall_half_and_euclideanGraph_ne_zero (euclideanWeierstrassSinFour d)
  exact ⟨euclideanWeierstrassSinFour d, MeasureTheory.Measure.count,
    memZygmundClass_euclideanWeierstrassSinFour d,
    not_exists_lipschitzWith_euclideanWeierstrassSinFour d,
    ⟨1, zero_lt_one, hhalf⟩, hne⟩

/-- For every `d : ℕ` and every thickening radius `δ > 0`, the global deleted `δ`-thickening of
the Euclidean graph of the zero function on `ℝ^{d+1}` has infinite `(d + 2)`-dimensional Lebesgue
measure, showing that downward continuity from `⋂_{δ > 0} (E_δ \ E) = ∅` requires localization to
bounded balls of finite measure. -/
theorem volume_thickening_sdiff_euclideanGraph_zero_eq_top (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.volume
      (Metric.thickening δ (euclideanGraph (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) \
        euclideanGraph (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) = ⊤ := by
  let S : Set (Fin (d + 2) → ℝ) :=
    Set.univ.pi fun i ↦ if i = Fin.last (d + 1) then Set.Ioo 0 δ else Set.univ
  let e := MeasurableEquiv.toLp 2 (Fin (d + 2) → ℝ)
  have hsub : e.symm ⁻¹' S ⊆
      Metric.thickening δ (euclideanGraph (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) \
        euclideanGraph (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
    intro z hz
    have hlast : z.ofLp (Fin.last (d + 1)) ∈ Set.Ioo 0 δ := by
      have hmem := hz (Fin.last (d + 1)) (Set.mem_univ _)
      simpa [e] using hmem
    refine ⟨?_, ?_⟩
    · let x : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.init z.ofLp)
      let y : ℝ := z.ofLp (Fin.last (d + 1))
      have hz_eq : z = EuclideanSpace.snocHomeomorph (d + 1) (x, y) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [snocHomeomorph_ofLp_last]
        · rw [snocHomeomorph_ofLp_castSucc]
          simp [x, Fin.init_def]
      have hdist_sq :
          dist z (EuclideanSpace.snocHomeomorph (d + 1) (x, 0)) ^ 2 = y ^ 2 := by
        rw [hz_eq, dist_snocHomeomorph_sq]
        simp
      have hdist : dist z (EuclideanSpace.snocHomeomorph (d + 1) (x, 0)) = y :=
        (sq_eq_sq₀ dist_nonneg hlast.1.le).mp hdist_sq
      rw [Metric.mem_thickening_iff]
      refine ⟨EuclideanSpace.snocHomeomorph (d + 1) (x, 0),
        snocHomeomorph_mem_euclideanGraph (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x, ?_⟩
      rw [hdist]
      exact hlast.2
    · intro hmem
      rw [mem_euclideanGraph_iff] at hmem
      obtain ⟨x, hx⟩ := hmem
      have hzero : z.ofLp (Fin.last (d + 1)) = 0 := by
        rw [← hx, snocHomeomorph_ofLp_last]
        rfl
      linarith [hlast.1]
  have hmp : MeasurePreserving e.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 2))
  have hvol_pre : volume (e.symm ⁻¹' S) = volume S := hmp.measure_preimage_equiv S
  have hvol_S : volume S = ⊤ := by
    rw [show S = Set.univ.pi (fun i ↦ if i = Fin.last (d + 1) then Set.Ioo 0 δ else Set.univ)
      from rfl, volume_pi_pi]
    have h0_ne : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 2)))]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h0_ne h)), Real.volume_univ]
    refine ENNReal.top_mul ?_
    rw [Finset.prod_ne_zero_iff]
    intro i _
    split_ifs
    · rw [Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hδ).ne'
    · rw [Real.volume_univ]
      exact ENNReal.top_ne_zero
  exact eq_top_iff.mpr (by rw [← hvol_S, ← hvol_pre]; exact measure_mono hsub)

/-! ### 3. Non-Lipschitz Critical Weierstrass Zygmund Graph Benchmarks -/

private lemma exists_five_pow_eq_four_mul_add_one (n : ℕ) : ∃ k : ℕ, 5 ^ n = 4 * k + 1 := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨5 * k + 1, by rw [pow_succ', hk]; omega⟩

private lemma weierstrassCos_five_one_half : weierstrassCos 5 (1 / 2) = 0 := by
  rw [weierstrassCos_apply]
  convert tsum_zero with n
  obtain ⟨k, hk⟩ := exists_five_pow_eq_four_mul_add_one n
  have hcast : (5 : ℝ) ^ n = 4 * (k : ℝ) + 1 := by exact_mod_cast hk
  have harg : (5 : ℝ) ^ n * Real.pi * (1 / 2) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
    rw [hcast]
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi (Real.pi / 2) k, Real.cos_pi_div_two, mul_zero]

private lemma cos_five_pow_pi_one_half_sub (n : ℕ) (h : ℝ) :
    Real.cos ((5 : ℝ) ^ n * Real.pi * (1 / 2 - h)) = Real.sin ((5 : ℝ) ^ n * Real.pi * h) := by
  obtain ⟨k, hk⟩ := exists_five_pow_eq_four_mul_add_one n
  have hcast : (5 : ℝ) ^ n = 4 * (k : ℝ) + 1 := by exact_mod_cast hk
  have harg : (5 : ℝ) ^ n * Real.pi * (1 / 2 - h) =
      (Real.pi / 2 - (5 : ℝ) ^ n * Real.pi * h) + (k : ℝ) * (2 * Real.pi) := by
    calc (5 : ℝ) ^ n * Real.pi * (1 / 2 - h)
      _ = (5 : ℝ) ^ n * Real.pi * (1 / 2) - (5 : ℝ) ^ n * Real.pi * h := by ring
      _ = (4 * (k : ℝ) + 1) * Real.pi * (1 / 2) - (5 : ℝ) ^ n * Real.pi * h := by rw [hcast]
      _ = (Real.pi / 2 - (5 : ℝ) ^ n * Real.pi * h) + (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi _ k, Real.cos_pi_div_two_sub]

/-- Hardy's critical odd-integer Weierstrass cosine series `TauCeti.weierstrassCos 5` is not
globally `K`-Lipschitz for any `K : ℝ≥0`. -/
theorem not_exists_lipschitzWith_weierstrassCos_five :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (weierstrassCos 5) := by
  rintro ⟨K, hK⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (K : ℝ)
  let h : ℝ := (1 / 2 : ℝ) * (5 : ℝ)⁻¹ ^ N
  have hh_pos : 0 < h := by positivity
  have hsum := summable_weierstrassCos_term (by norm_num : (1 : ℝ) < 5) (1 / 2 - h)
  have hsplit := (hsum.sum_add_tsum_nat_add (N + 1)).symm
  have hfin_ge : 2 * ((N : ℝ) + 1) * h ≤
      ∑ n ∈ Finset.range (N + 1),
        (5 : ℝ)⁻¹ ^ n * Real.cos ((5 : ℝ) ^ n * Real.pi * (1 / 2 - h)) := by
    have hterm_ge : ∀ n ∈ Finset.range (N + 1),
        2 * h ≤ (5 : ℝ)⁻¹ ^ n * Real.cos ((5 : ℝ) ^ n * Real.pi * (1 / 2 - h)) := by
      intro n hn
      rw [cos_five_pow_pi_one_half_sub]
      let θ : ℝ := (5 : ℝ) ^ n * Real.pi * h
      have hθ_le : θ ≤ Real.pi / 2 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        have hpow_le : (5 : ℝ) ^ n * (5 : ℝ)⁻¹ ^ (n + m) ≤ 1 := by
          rw [pow_add (5 : ℝ)⁻¹ n m, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num),
            one_pow, one_mul]
          exact pow_le_one₀ (by norm_num) (by norm_num)
        dsimp only [θ, h]
        linarith [mul_le_mul_of_nonneg_right hpow_le (half_pos Real.pi_pos).le]
      have hsin_ge := Real.mul_le_sin (by dsimp only [θ]; positivity) hθ_le
      have hc : (5 : ℝ)⁻¹ ^ n * (5 : ℝ) ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      have heq_2h : 2 * h = (5 : ℝ)⁻¹ ^ n * (2 / Real.pi * θ) := by
        dsimp only [θ]
        calc 2 * h
          _ = ((5 : ℝ)⁻¹ ^ n * (5 : ℝ) ^ n) * (2 * h) := by rw [hc, one_mul]
          _ = (5 : ℝ)⁻¹ ^ n * (2 / Real.pi * ((5 : ℝ) ^ n * Real.pi * h)) := by
            field_simp [Real.pi_pos.ne']
      rw [heq_2h]
      exact mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    refine (Finset.sum_le_sum hterm_ge).trans_eq' ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have htail_nonneg : 0 ≤ ∑' k : ℕ,
      (5 : ℝ)⁻¹ ^ (k + (N + 1)) *
        Real.cos ((5 : ℝ) ^ (k + (N + 1)) * Real.pi * (1 / 2 - h)) := by
    refine tsum_nonneg fun k ↦ ?_
    rw [cos_five_pow_pi_one_half_sub]
    have hcancel : (5 : ℝ) ^ N * (5 : ℝ)⁻¹ ^ N = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have harg : (5 : ℝ) ^ (k + (N + 1)) * Real.pi * h =
        (5 : ℝ) ^ (k + 1) * Real.pi * (1 / 2) := by
      dsimp only [h]
      rw [show k + (N + 1) = (k + 1) + N by omega, pow_add]
      linear_combination (1 / 2 : ℝ) * (5 : ℝ) ^ (k + 1) * Real.pi * hcancel
    have hsin_one : Real.sin ((5 : ℝ) ^ (k + 1) * Real.pi * (1 / 2)) = 1 := by
      have hc0 := cos_five_pow_pi_one_half_sub (k + 1) (1 / 2)
      rw [sub_self, mul_zero, Real.cos_zero] at hc0
      exact hc0.symm
    rw [harg, hsin_one, mul_one]
    positivity
  have hwh_ge : 2 * ((N : ℝ) + 1) * h ≤ weierstrassCos 5 (1 / 2 - h) := by
    rw [weierstrassCos_apply, hsplit]
    linarith
  have hlip : |weierstrassCos 5 (1 / 2 - h) - weierstrassCos 5 (1 / 2)| ≤
      (K : ℝ) * |(1 / 2 - h) - 1 / 2| := by
    simpa only [Real.dist_eq] using hK.dist_le_mul (1 / 2 - h) (1 / 2)
  have heq_sub : (1 / 2 - h) - 1 / 2 = -h := by ring
  rw [weierstrassCos_five_one_half, sub_zero, heq_sub, abs_neg, abs_of_pos hh_pos,
    abs_of_nonneg (le_trans (by positivity) hwh_ge)] at hlip
  nlinarith

/-- Multivariate base-`5` critical Weierstrass cosine witness on
`EuclideanSpace ℝ (Fin (d + 1))`, depending on the initial coordinate `x.ofLp 0`. -/
noncomputable def euclideanWeierstrassCosFive (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  weierstrassCos 5 (x.ofLp 0)

/-- Definitional unfolding of `euclideanWeierstrassCosFive`. -/
theorem euclideanWeierstrassCosFive_def (d : ℕ) :
    euclideanWeierstrassCosFive d = fun x ↦ weierstrassCos 5 (x.ofLp 0) := by
  funext x
  rw [euclideanWeierstrassCosFive]

/-- Pointwise evaluation of `euclideanWeierstrassCosFive`. -/
@[simp, grind =]
theorem euclideanWeierstrassCosFive_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanWeierstrassCosFive d x = weierstrassCos 5 (x.ofLp 0) := by
  rw [euclideanWeierstrassCosFive]

/-- For every `d : ℕ`, `euclideanWeierstrassCosFive d` belongs to `TauCeti.MemZygmundClass`. -/
theorem memZygmundClass_euclideanWeierstrassCosFive (d : ℕ) :
    MemZygmundClass (euclideanWeierstrassCosFive d) := by
  let proj0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by change ‖x.ofLp 0‖ ≤ 1 * ‖x‖; simpa only [one_mul] using PiLp.norm_apply_le x 0)
  have hcomp : euclideanWeierstrassCosFive d = weierstrassCos 5 ∘ proj0 := by
    funext x
    exact euclideanWeierstrassCosFive_apply d x
  rw [hcomp]
  exact (memZygmundClass_weierstrassCos (by norm_num : (1 : ℝ) < 5)).comp_continuousLinearMap proj0

/-- For every `d : ℕ`, `euclideanWeierstrassCosFive d` is not globally `K`-Lipschitz for any
`K : ℝ≥0`. -/
theorem not_exists_lipschitzWith_euclideanWeierstrassCosFive (d : ℕ) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (euclideanWeierstrassCosFive d) := by
  rintro ⟨K, hK⟩
  refine not_exists_lipschitzWith_weierstrassCos_five
    ⟨K, LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have hval : ∀ u : ℝ, euclideanWeierstrassCosFive d (u • e0) = weierstrassCos 5 u :=
    fun u ↦ by simp [e0]
  rw [← hval s, ← hval t]
  refine (hK.dist_le_mul (s • e0) (t • e0)).trans_eq ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.dist_eq,
    Real.norm_eq_abs]

/-- Joint intended-domain non-vacuity benchmark for `euclideanWeierstrassCosFive d`:
on `EuclideanSpace ℝ (Fin (d + 1))` (with graph in `EuclideanSpace ℝ (Fin (d + 2))`), this critical
odd-integer Weierstrass cosine function belongs to `TauCeti.MemZygmundClass`, is not globally
Lipschitz, and has a closed nonempty Euclidean graph that is thin for doubling measures and has
`(d + 2)`-dimensional Lebesgue measure zero under the globally doubling metric measure
`MeasureTheory.volume`. -/
theorem euclideanWeierstrassCosFive_thin_benchmark (d : ℕ) :
    MemZygmundClass (euclideanWeierstrassCosFive d) ∧
    (¬ ∃ K : ℝ≥0, LipschitzWith K (euclideanWeierstrassCosFive d)) ∧
    IsClosed (euclideanGraph (euclideanWeierstrassCosFive d)) ∧
    (euclideanGraph (euclideanWeierstrassCosFive d)).Nonempty ∧
    MeasureTheory.IsDoublingMetricMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 2)))) ∧
    MeasureTheory.IsThinForDoublingMeasures
      (euclideanGraph (euclideanWeierstrassCosFive d)) ∧
    MeasureTheory.volume (euclideanGraph (euclideanWeierstrassCosFive d)) = 0 := by
  have hf := memZygmundClass_euclideanWeierstrassCosFive d
  exact ⟨hf, not_exists_lipschitzWith_euclideanWeierstrassCosFive d,
    isClosed_euclideanGraph hf.continuous,
    euclideanGraph_nonempty (euclideanWeierstrassCosFive d),
    MeasureTheory.isDoublingMetricMeasure_euclidean_volume (d + 2),
    isThinForDoublingMeasures_euclideanGraph hf, volume_euclideanGraph_eq_zero hf⟩

/-- Joint intended-domain non-vacuity benchmark for `TauCeti.euclideanWeierstrassSinFour d`:
on `EuclideanSpace ℝ (Fin (d + 1))` (with graph in `EuclideanSpace ℝ (Fin (d + 2))`), this base-`4`
Weierstrass sine function belongs to `TauCeti.MemZygmundClass`, is not globally Lipschitz, and has
a closed nonempty Euclidean graph that is thin for doubling measures and has `(d + 2)`-dimensional
Lebesgue measure zero under the globally doubling metric measure `MeasureTheory.volume`. -/
theorem euclideanWeierstrassSinFour_thin_benchmark (d : ℕ) :
    MemZygmundClass (euclideanWeierstrassSinFour d) ∧
    (¬ ∃ K : ℝ≥0, LipschitzWith K (euclideanWeierstrassSinFour d)) ∧
    IsClosed (euclideanGraph (euclideanWeierstrassSinFour d)) ∧
    (euclideanGraph (euclideanWeierstrassSinFour d)).Nonempty ∧
    MeasureTheory.IsDoublingMetricMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 2)))) ∧
    MeasureTheory.IsThinForDoublingMeasures
      (euclideanGraph (euclideanWeierstrassSinFour d)) ∧
    MeasureTheory.volume (euclideanGraph (euclideanWeierstrassSinFour d)) = 0 := by
  have hf := memZygmundClass_euclideanWeierstrassSinFour d
  exact ⟨hf, not_exists_lipschitzWith_euclideanWeierstrassSinFour d,
    isClosed_euclideanGraph hf.continuous,
    euclideanGraph_nonempty (euclideanWeierstrassSinFour d),
    MeasureTheory.isDoublingMetricMeasure_euclidean_volume (d + 2),
    isThinForDoublingMeasures_euclideanGraph hf, volume_euclideanGraph_eq_zero hf⟩

/-- For every `b > 1` and every continuous linear functional
`L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ`, the Euclidean graph of `x ↦ weierstrassCos b (L x)` is thin
for doubling measures on `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem isThinForDoublingMeasures_euclideanGraph_weierstrassCos {d : ℕ} {b : ℝ} (hb : 1 < b)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    MeasureTheory.IsThinForDoublingMeasures
      (euclideanGraph fun x ↦ weierstrassCos b (L x)) :=
  isThinForDoublingMeasures_euclideanGraph
    ((memZygmundClass_weierstrassCos hb).comp_continuousLinearMap L)

end Papers.arxiv_2306_12852
