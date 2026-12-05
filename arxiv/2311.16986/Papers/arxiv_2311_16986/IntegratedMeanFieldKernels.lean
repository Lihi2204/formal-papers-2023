module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Bakaryan, Yuliang Gu, Naira
   Hovakimyan, Tarek Abdelzaher, Christian Lebiere, "Multi-population opinion dynamics model",
   arXiv:2311.16986 (v2), https://arxiv.org/abs/2311.16986v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Integrated Mean-Field Kernels and `[-1, 1]`-Supported Wasserstein Spaces

Formalizes the local opinion kernels, inter-population similarity kernels, complete Wasserstein
spaces of `[-1, 1]`-supported probability measures, and global spatial-Wasserstein Lipschitz
estimates for the integrated mean-field opinion dynamics models from Tigran Bakaryan, Yuliang Gu,
Naira Hovakimyan, Tarek Abdelzaher, and Christian Lebiere, *Multi-population opinion dynamics
model* (`arXiv:2311.16986v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_16986.IsIntegratedLocalKernel`,
  `Papers.arxiv_2311_16986.isIntegratedLocalKernel_of_c1_const_outside_box`,
  `Papers.arxiv_2311_16986.boxStepKernel`,
  `Papers.arxiv_2311_16986.boxTentKernel`, and
  `Papers.arxiv_2311_16986.bumpGaussianKernel`: regularity, global Lipschitz, and uniform
  positivity assumptions on local opinion kernels, compact-box `C¹` sufficient criterion,
  discontinuous/piecewise-linear sharpness counterexamples
  (`boxStepKernel_satisfies_example_hypotheses_and_not_isIntegratedLocalKernel`,
  `not_isIntegratedLocalKernel_boxTentKernel`), and smooth non-constant Gaussian kernel witness.
* `Papers.arxiv_2311_16986.IsIntegratedPopKernel` and
  `Papers.arxiv_2311_16986.clampedExpPopKernel`: global Lipschitz and positive two-sided bound
  assumptions on population-similarity kernels together with an explicit exponential population
  kernel witness agreeing with `exp (-Γ w)` across `[0, 2]`.
* `Papers.arxiv_2311_16986.OmegaWasserstein`: the complete metric space of Borel probability
  measures supported in `[-1, 1]` equipped with the `p`-Wasserstein distance (`1 ≤ p < ∞`), along
  with `[-1, 1]`-restriction identities (`restrict_omega_eq_self`,
  `setIntegral_omega_eq_integral`) and narrow-versus-`W_p` topological equivalence on `[-1, 1]`.
* `Papers.arxiv_2311_16986.singleMeanFieldDenom`,
  `Papers.arxiv_2311_16986.singleMeanFieldVelocity`,
  `Papers.arxiv_2311_16986.multiPopDist`,
  `Papers.arxiv_2311_16986.multiMeanFieldDenom`,
  `Papers.arxiv_2311_16986.multiMeanFieldVelocity`, and
  `Papers.arxiv_2311_16986.exists_multiMeanFieldVelocity_lipschitz`: integrated single- and
  multi-population normalization denominators, mean-field velocity fields, uniform denominator
  positivity, target-average bounds in `[-1, 1]`, and global spatial-Wasserstein Lipschitz bounds.

## Source correspondence

* Section 5.2:
  - Single-population mean-field velocity `\eqref{def-mf-dynamics}`: `singleMeanFieldDenom`,
    `singleMeanFieldVelocity`.
  - Assumption 1: `IsIntegratedLocalKernel`.
  - Example 5.3: `isIntegratedLocalKernel_of_c1_const_outside_box`,
    `boxStepKernel`, `boxStepKernel_satisfies_example_hypotheses_and_not_isIntegratedLocalKernel`,
    `boxTentKernel`, `not_isIntegratedLocalKernel_boxTentKernel`, `bumpGaussianKernel`,
    `isIntegratedLocalKernel_bumpGaussianKernel`.
  - Multi-population mean-field velocity `\eqref{def-multi-mf-dynamics}` and normalization
    `\eqref{def-Zp-law}`: `multiPopDist`, `multiMeanFieldDenom`, `multiMeanFieldVelocity`,
    `exists_multiMeanFieldVelocity_lipschitz`.
  - Assumption 2: `IsIntegratedPopKernel`, `clampedExpPopKernel`,
    `isIntegratedPopKernel_clampedExpPopKernel`.

## Formalization Notes

* In `arXiv:2311.16986v2`, Section 5.2, Example 5.3, a kernel
  `κ_d(·, ε)` that is Lipschitz on `[-2, 2]²`, equal to `c > 0` outside `[-2, 2]²` (written
  `x, y ∈ ℝ \ [-2, 2]`), and valued in `[c, 1]` need not satisfy Assumption 1
  (`\label{assump-Lip-ker}`, `IsIntegratedLocalKernel`), which requires `C¹(ℝ²)` smoothness and
  global Lipschitz continuity on `ℝ²`: `boxStepKernel` has a jump discontinuity across
  `∂([-2, 2]²)` (`boxStepKernel_satisfies_example_hypotheses_and_not_isIntegratedLocalKernel`),
  and even the globally Lipschitz continuous kernel `boxTentKernel` fails `C¹(ℝ²)` regularity
  along its ridges (`not_isIntegratedLocalKernel_boxTentKernel`). Adding `C¹(ℝ²)` regularity
  yields `isIntegratedLocalKernel_of_c1_const_outside_box` (witnessed smoothly by
  `bumpGaussianKernel`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2311_16986

/-! ### Local and population kernel assumptions and smooth witnesses -/

/-- Regularity, global Lipschitz continuity, and uniform bounds for a two-variable local opinion
interaction kernel `κ : ℝ → ℝ → ℝ` (representing `(x, y) ↦ κ_d(x, y, ε)` at fixed confidence
parameter `ε`): `C¹` smoothness on `ℝ × ℝ`, global Lipschitz continuity of `(x, y) ↦ κ x y` and
of the opinion-weighted kernel `(x, y) ↦ κ x y * y`, and a uniform bound `κ x y ∈ [c, 1]` with
`c > 0`. -/
structure IsIntegratedLocalKernel (κ : ℝ → ℝ → ℝ) : Prop where
  /-- Continuous differentiability of `(x, y) ↦ κ x y` on `ℝ × ℝ`. -/
  contDiff : ContDiff ℝ 1 (Function.uncurry κ)
  /-- Global Lipschitz continuity of `(x, y) ↦ κ x y` on `ℝ × ℝ`. -/
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L (Function.uncurry κ)
  /-- Global Lipschitz continuity of `(x, y) ↦ κ x y * y` on `ℝ × ℝ`. -/
  lipschitz_weighted : ∃ L_e : ℝ≥0, LipschitzWith L_e (fun q : ℝ × ℝ ↦ κ q.1 q.2 * q.2)
  /-- Uniform positive lower bound `c > 0` and upper bound `1` across `ℝ × ℝ`. -/
  lower_upper_bound : ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, κ x y ∈ Set.Icc c 1

/-- Unfolding characterization of `IsIntegratedLocalKernel`. -/
theorem isIntegratedLocalKernel_iff {κ : ℝ → ℝ → ℝ} :
    IsIntegratedLocalKernel κ ↔
      ContDiff ℝ 1 (Function.uncurry κ) ∧
        (∃ L : ℝ≥0, LipschitzWith L (Function.uncurry κ)) ∧
        (∃ L_e : ℝ≥0, LipschitzWith L_e (fun q : ℝ × ℝ ↦ κ q.1 q.2 * q.2)) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, κ x y ∈ Set.Icc c 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Any `C¹` kernel `κ : ℝ → ℝ → ℝ` taking values in `[c, 1]` (`c > 0`) that is constant equal to
`c` outside `[-2, 2] × [-2, 2]` satisfies `IsIntegratedLocalKernel κ`. -/
theorem isIntegratedLocalKernel_of_c1_const_outside_box {κ : ℝ → ℝ → ℝ} {c : ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry κ)) (hc_pos : 0 < c)
    (hbound : ∀ x y : ℝ, κ x y ∈ Set.Icc c 1)
    (hconst : ∀ x y : ℝ, (x, y) ∉ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 → κ x y = c) :
    IsIntegratedLocalKernel κ := by
  let box : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let g : ℝ × ℝ → ℝ := fun q ↦ κ q.1 q.2 - c
  have hg_cd : ContDiff ℝ 1 g := hcd.sub contDiff_const
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hbox fun q hq ↦ ?_
    by_contra hnot
    exact hq (sub_eq_zero.2 (hconst q.1 q.2 hnot))
  obtain ⟨M, hM⟩ :=
    (hg_cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hg_supp.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hg_lip : LipschitzWith ⟨M, hM0⟩ g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg_cd.differentiable one_ne_zero) fun q ↦
      NNReal.coe_le_coe.1 (hM q)
  have hκ_lip : LipschitzWith ⟨M, hM0⟩ (Function.uncurry κ) :=
    LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
      have hd := hg_lip.dist_le_mul q₁ q₂
      rw [show dist (g q₁) (g q₂) = dist (Function.uncurry κ q₁) (Function.uncurry κ q₂) by
        dsimp only [g, Function.uncurry]; exact dist_sub_right _ _ c] at hd
      exact hd
  let ge : ℝ × ℝ → ℝ := fun q ↦ (κ q.1 q.2 - c) * q.2
  have hge_cd : ContDiff ℝ 1 ge := hg_cd.mul contDiff_snd
  have hge_supp : HasCompactSupport ge := by
    refine HasCompactSupport.of_support_subset_isCompact hbox fun q hq ↦ ?_
    by_contra hnot
    exact hq (by simp [ge, hconst q.1 q.2 hnot])
  obtain ⟨Me, hMe⟩ :=
    (hge_cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hge_supp.fderiv ℝ)
  have hMe0 : 0 ≤ Me := (norm_nonneg _).trans (hMe 0)
  have hge_lip : LipschitzWith ⟨Me, hMe0⟩ ge :=
    lipschitzWith_of_nnNorm_fderiv_le (hge_cd.differentiable one_ne_zero) fun q ↦
      NNReal.coe_le_coe.1 (hMe q)
  have hlin_lip : LipschitzWith ‖c‖₊ (fun q : ℝ × ℝ ↦ c * q.2) :=
    LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq, coe_nnNorm, Real.norm_eq_abs,
        Prod.dist_eq]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg c)
  have hκe_lip : LipschitzWith (⟨Me, hMe0⟩ + ‖c‖₊) (fun q : ℝ × ℝ ↦ κ q.1 q.2 * q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ κ q.1 q.2 * q.2) = fun q ↦ ge q + c * q.2 := by
      ext ⟨x, y⟩; simp only [ge]; ring
    rw [heq]
    exact hge_lip.add hlin_lip
  exact ⟨hcd, ⟨⟨M, hM0⟩, hκ_lip⟩, ⟨_, hκe_lip⟩, ⟨c, hc_pos, hbound⟩⟩

/-- Piecewise-constant step kernel equal to `1` on `[-2, 2] × [-2, 2]` and `1 / 2` outside
`[-2, 2] × [-2, 2]`. -/
def boxStepKernel (x y : ℝ) : ℝ :=
  if (x, y) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 then 1 else 1 / 2

/-- Definitional unfolding of `boxStepKernel`. -/
theorem boxStepKernel_def (x y : ℝ) :
    boxStepKernel x y =
      if (x, y) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 then 1 else 1 / 2 := by
  rfl

/-- `boxStepKernel` is `0`-Lipschitz on `[-2, 2] × [-2, 2]`, equals `1 / 2` outside
`[-2, 2] × [-2, 2]`, and takes values in `[1 / 2, 1]`, yet is discontinuous on `ℝ × ℝ` and
therefore does not satisfy `IsIntegratedLocalKernel`. -/
theorem boxStepKernel_satisfies_example_hypotheses_and_not_isIntegratedLocalKernel :
    LipschitzOnWith 0 (Function.uncurry boxStepKernel)
      (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) ∧
    (∀ x y : ℝ, (x, y) ∉ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 →
      boxStepKernel x y = 1 / 2) ∧
    (∀ x y : ℝ, boxStepKernel x y ∈ Set.Icc (1 / 2 : ℝ) 1) ∧
    ¬ Continuous (Function.uncurry boxStepKernel) ∧
    ¬ IsIntegratedLocalKernel boxStepKernel := by
  have hnot_cont : ¬ Continuous (Function.uncurry boxStepKernel) := fun hcont ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.1 hcont (2, 0) (1 / 4) (by norm_num)
    have hdist : dist (2 + δ / 2, (0 : ℝ)) (2, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hpos : (0 : ℝ) < δ := hδ_pos
      simp [abs_of_pos (half_pos hpos), half_lt_self hpos, hpos]
    have hlt := hδ (2 + δ / 2, 0) hdist
    have hval1 : Function.uncurry boxStepKernel (2, 0) = 1 := by
      simp [Function.uncurry, boxStepKernel]
    have hval2 : Function.uncurry boxStepKernel (2 + δ / 2, 0) = 1 / 2 := by
      simp [Function.uncurry, boxStepKernel, show ¬ 2 + δ / 2 ≤ 2 by linarith]
    rw [hval2, hval1, Real.dist_eq] at hlt
    norm_num at hlt
  refine ⟨LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ by
      have h1 : Function.uncurry boxStepKernel q₁ = 1 := by
        dsimp only [Function.uncurry, boxStepKernel]
        split_ifs with h
        · rfl
        · exact (h hq₁).elim
      have h2 : Function.uncurry boxStepKernel q₂ = 1 := by
        dsimp only [Function.uncurry, boxStepKernel]
        split_ifs with h
        · rfl
        · exact (h hq₂).elim
      simp [h1, h2],
    fun x y hxy ↦ by
      dsimp only [boxStepKernel]
      split_ifs with h
      · exact (hxy h).elim
      · rfl,
    fun x y ↦ by dsimp only [boxStepKernel]; split_ifs <;> norm_num,
    hnot_cont,
    fun h ↦ hnot_cont h.contDiff.continuous⟩

/-- Continuous, globally Lipschitz piecewise-linear tent kernel taking values in `[1 / 2, 1]` and
equal to `1 / 2` outside `[-2, 2] × [-2, 2]`, with non-differentiable ridges inside the box. -/
def boxTentKernel (x y : ℝ) : ℝ :=
  1 / 2 + (1 / 4) * max 0 (2 - max |x| |y|)

/-- Definitional unfolding of `boxTentKernel`. -/
theorem boxTentKernel_def (x y : ℝ) :
    boxTentKernel x y = 1 / 2 + (1 / 4) * max 0 (2 - max |x| |y|) := by
  rfl

/-- `boxTentKernel` is globally `(1 / 4)`-Lipschitz on `ℝ × ℝ`, equals `1 / 2` outside
`[-2, 2] × [-2, 2]`, and takes values in `[1 / 2, 1]`, yet is not `C¹` on `ℝ × ℝ` and therefore
does not satisfy `IsIntegratedLocalKernel`, showing that the `ContDiff ℝ 1` hypothesis in
`isIntegratedLocalKernel_of_c1_const_outside_box` cannot be dropped. -/
theorem not_isIntegratedLocalKernel_boxTentKernel :
    LipschitzWith (1 / 4 : ℝ≥0) (Function.uncurry boxTentKernel) ∧
    (∀ x y : ℝ, (x, y) ∉ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 →
      boxTentKernel x y = 1 / 2) ∧
    (∀ x y : ℝ, boxTentKernel x y ∈ Set.Icc (1 / 2 : ℝ) 1) ∧
    ¬ ContDiff ℝ 1 (Function.uncurry boxTentKernel) ∧
    ¬ IsIntegratedLocalKernel boxTentKernel := by
  have hlip : LipschitzWith (1 / 4 : ℝ≥0) (Function.uncurry boxTentKernel) := by
    refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
    have hnorm : |(max |q₁.1| |q₁.2|) - (max |q₂.1| |q₂.2|)| ≤ dist q₁ q₂ := by
      simpa only [Prod.norm_def, Real.norm_eq_abs, dist_eq_norm] using abs_norm_sub_norm_le q₁ q₂
    have hmax : |max (0 : ℝ) (2 - max |q₁.1| |q₁.2|) - max 0 (2 - max |q₂.1| |q₂.2|)| ≤
        |(2 - max |q₁.1| |q₁.2|) - (2 - max |q₂.1| |q₂.2|)| := by
      rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
        (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul
          (2 - max |q₁.1| |q₁.2|) (2 - max |q₂.1| |q₂.2|)
    rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num, Real.dist_eq]
    dsimp only [Function.uncurry, boxTentKernel]
    rw [show (1 / 2 + 1 / 4 * max 0 (2 - max |q₁.1| |q₁.2|)) -
          (1 / 2 + 1 / 4 * max 0 (2 - max |q₂.1| |q₂.2|)) =
        (1 / 4) * (max 0 (2 - max |q₁.1| |q₁.2|) - max 0 (2 - max |q₂.1| |q₂.2|)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show (2 - max |q₁.1| |q₁.2|) - (2 - max |q₂.1| |q₂.2|) =
        -((max |q₁.1| |q₁.2|) - (max |q₂.1| |q₂.2|)) by ring, abs_neg] at *
    linarith
  have hout (x y : ℝ) (hxy : (x, y) ∉ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) :
      boxTentKernel x y = 1 / 2 := by
    have hgt : 2 < max |x| |y| := by
      by_contra hle
      push Not at hle
      exact hxy ⟨abs_le.1 (le_of_max_le_left hle), abs_le.1 (le_of_max_le_right hle)⟩
    rw [boxTentKernel, max_eq_left (by linarith)]
    ring
  have hbd (x y : ℝ) : boxTentKernel x y ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    have hm0 : 0 ≤ max |x| |y| := le_max_of_le_left (abs_nonneg x)
    have h0 : 0 ≤ max (0 : ℝ) (2 - max |x| |y|) := le_max_left _ _
    have h2 : max (0 : ℝ) (2 - max |x| |y|) ≤ 2 := max_le (by norm_num) (by linarith)
    dsimp only [boxTentKernel]
    exact ⟨by linarith, by linarith⟩
  have hnot_cd : ¬ ContDiff ℝ 1 (Function.uncurry boxTentKernel) := fun hcd ↦ by
    let g : ℝ → ℝ := fun x ↦ boxTentKernel x 0
    have hd_all : HasDerivAt g (deriv g 0) 0 :=
      (((hcd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) 0).hasDerivAt
    have hd_pos : HasDerivWithinAt g (-1 / 4) (Set.Icc 0 1) 0 := by
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ 1 - (1 / 4) * x) (-1 / 4) (Set.Icc 0 1) 0 := by
        refine ((((hasDerivAt_id (0 : ℝ)).const_mul (1 / 4 : ℝ)).const_sub 1).congr_deriv
          ?_).hasDerivWithinAt
        ring
      refine hlin.congr (fun x hx ↦ ?_) (by norm_num [g, boxTentKernel])
      dsimp only [g, boxTentKernel]
      rw [abs_zero, max_eq_left (abs_nonneg x), abs_of_nonneg hx.1,
        max_eq_right (by linarith [hx.2])]
      ring
    have hd_neg : HasDerivWithinAt g (1 / 4) (Set.Icc (-1) 0) 0 := by
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ 1 + (1 / 4) * x) (1 / 4) (Set.Icc (-1) 0) 0 := by
        refine ((((hasDerivAt_id (0 : ℝ)).const_mul (1 / 4 : ℝ)).const_add 1).congr_deriv
          ?_).hasDerivWithinAt
        ring
      refine hlin.congr (fun x hx ↦ ?_) (by norm_num [g, boxTentKernel])
      dsimp only [g, boxTentKernel]
      rw [abs_zero, max_eq_left (abs_nonneg x), abs_of_nonpos hx.2, sub_neg_eq_add,
        max_eq_right (by linarith [hx.1])]
      ring
    have h1 : deriv g 0 = -1 / 4 :=
      UniqueDiffWithinAt.eq_deriv _
        (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 ⟨le_rfl, zero_le_one⟩)
        hd_all.hasDerivWithinAt hd_pos
    have h2 : deriv g 0 = 1 / 4 :=
      UniqueDiffWithinAt.eq_deriv _
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩)
        hd_all.hasDerivWithinAt hd_neg
    linarith
  exact ⟨hlip, hout, hbd, hnot_cd, fun h ↦ hnot_cd h.contDiff⟩

private def mfLocalBump : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth compactly-transitioned Gaussian opinion kernel on `ℝ × ℝ`, agreeing with
`c + (1 - c) * exp (-((x - y) / ε) ^ 2)` on `[-1, 1] × [-1, 1]` and equal to `c` outside
`[-2, 2] × [-2, 2]`. -/
def bumpGaussianKernel (c ε x y : ℝ) : ℝ :=
  c + (1 - c) * mfLocalBump (x, y) * Real.exp (-((x - y) / ε) ^ 2)

/-- Smoothness (`C^∞`) of `bumpGaussianKernel c ε` on `ℝ × ℝ`. -/
theorem contDiff_bumpGaussianKernel (c ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (bumpGaussianKernel c ε)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦
    c + (1 - c) * mfLocalBump q * Real.exp (-((q.1 - q.2) / ε) ^ 2))
  refine contDiff_const.add ((contDiff_const.mul mfLocalBump.contDiff).mul ?_)
  exact Real.contDiff_exp.comp ((((contDiff_fst.sub contDiff_snd).div_const ε).pow 2).neg)

/-- On `[-1, 1] × [-1, 1]`, `bumpGaussianKernel c ε` equals the exact shifted Gaussian kernel
`c + (1 - c) * exp (-((x - y) / ε) ^ 2)`. -/
theorem bumpGaussianKernel_eq_on_omega {c ε x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    bumpGaussianKernel c ε x y = c + (1 - c) * Real.exp (-((x - y) / ε) ^ 2) := by
  have hmem : (x, y) ∈ Metric.closedBall (0 : ℝ × ℝ) mfLocalBump.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.2 hx) (abs_le.2 hy)
  simp [bumpGaussianKernel, mfLocalBump.one_of_mem_closedBall hmem]

/-- Outside `[-2, 2] × [-2, 2]`, `bumpGaussianKernel c ε` is identically equal to `c`. -/
theorem bumpGaussianKernel_eq_outside_box {c ε x y : ℝ}
    (hxy : (x, y) ∉ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) :
    bumpGaussianKernel c ε x y = c := by
  have hdist : mfLocalBump.rOut ≤ dist (x, y) (0 : ℝ × ℝ) := by
    by_contra hlt
    replace hlt : max |x| |y| < 2 := by
      simpa [mfLocalBump, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs] using not_le.1 hlt
    exact hxy ⟨abs_le.1 (le_of_max_le_left hlt.le), abs_le.1 (le_of_max_le_right hlt.le)⟩
  simp [bumpGaussianKernel, mfLocalBump.zero_of_le_dist hdist]

/-- `bumpGaussianKernel c ε` satisfies `IsIntegratedLocalKernel` for every `c ∈ (0, 1]` and every
parameter `ε : ℝ`. -/
theorem isIntegratedLocalKernel_bumpGaussianKernel {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (ε : ℝ) :
    IsIntegratedLocalKernel (bumpGaussianKernel c ε) := by
  refine isIntegratedLocalKernel_of_c1_const_outside_box
    ((contDiff_bumpGaussianKernel c ε).of_le (by simp)) hc0 (fun x y ↦ ?_)
    (fun x y hxy ↦ bumpGaussianKernel_eq_outside_box hxy)
  have h1c : 0 ≤ 1 - c := sub_nonneg.2 hc1
  have hbump0 : 0 ≤ mfLocalBump (x, y) := mfLocalBump.nonneg
  have hbump1 : mfLocalBump (x, y) ≤ 1 := mfLocalBump.le_one
  have hexp0 : 0 ≤ Real.exp (-((x - y) / ε) ^ 2) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-((x - y) / ε) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  refine ⟨?_, ?_⟩
  · dsimp only [bumpGaussianKernel]
    linarith [mul_nonneg (mul_nonneg h1c hbump0) hexp0]
  · dsimp only [bumpGaussianKernel]
    have hprod : mfLocalBump (x, y) * Real.exp (-((x - y) / ε) ^ 2) ≤ 1 := by
      nlinarith
    nlinarith

/-- Strict off-diagonal decay of `bumpGaussianKernel c ε` on `[-1, 1]` when `0 < c < 1` and
`ε ≠ 0`, confirming that `bumpGaussianKernel` is genuinely non-constant on the opinion domain. -/
theorem bumpGaussianKernel_lt_diag {c ε : ℝ} (hc : c < 1) (hε : ε ≠ 0) :
    bumpGaussianKernel c ε 0 1 < bumpGaussianKernel c ε 0 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [bumpGaussianKernel_eq_on_omega h0 h1, bumpGaussianKernel_eq_on_omega h0 h0]
  have hexp : Real.exp (-((0 - 1) / ε) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.exp_zero, mul_one]
  nlinarith

/-- Global Lipschitz continuity and uniform positive two-sided bounds for a population-similarity
kernel `K_d : ℝ → ℝ → ℝ` (mapping Wasserstein distance `w` and threshold parameter `σ` to an
inter-population weight `K_d w σ ∈ [c, 1 / c]`). -/
structure IsIntegratedPopKernel (K_d : ℝ → ℝ → ℝ) : Prop where
  /-- Global Lipschitz continuity of `(w, σ) ↦ K_d w σ` on `ℝ × ℝ`. -/
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L (Function.uncurry K_d)
  /-- Uniform positive two-sided bound `K_d w σ ∈ [c, 1 / c]` with `c > 0`. -/
  lower_upper_bound : ∃ c : ℝ, 0 < c ∧ ∀ w σ : ℝ, K_d w σ ∈ Set.Icc c (1 / c)

/-- Unfolding characterization of `IsIntegratedPopKernel`. -/
theorem isIntegratedPopKernel_iff {K_d : ℝ → ℝ → ℝ} :
    IsIntegratedPopKernel K_d ↔
      (∃ L : ℝ≥0, LipschitzWith L (Function.uncurry K_d)) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ w σ : ℝ, K_d w σ ∈ Set.Icc c (1 / c)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The unit constant population kernel `(w, σ) ↦ 1` satisfies `IsIntegratedPopKernel`. -/
theorem isIntegratedPopKernel_const_one : IsIntegratedPopKernel (fun _ _ ↦ 1) :=
  ⟨⟨0, LipschitzWith.const 1⟩, ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩⟩

/-- Exponential population-similarity kernel clamped to `[0, 2]` in the Wasserstein distance
argument, agreeing with `exp (-Γ * w)` for all `w ∈ [0, 2]`. -/
def clampedExpPopKernel (Γ w _σ : ℝ) : ℝ :=
  max (Real.exp (-2 * Γ)) (Real.exp (-Γ * max w 0))

private theorem clampedExpPopKernel_eq_exp_min {Γ : ℝ} (hΓ : 0 ≤ Γ) (w σ : ℝ) :
    clampedExpPopKernel Γ w σ = Real.exp (-Γ * min (max w 0) 2) := by
  dsimp only [clampedExpPopKernel]
  rcases le_total (max w 0) 2 with hw | hw
  · rw [min_eq_left hw, max_eq_right]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [min_eq_right hw, max_eq_left]
    · ring_nf
    · exact Real.exp_le_exp.2 (by nlinarith)

/-- On `[0, 2]` (the full range of `W_p` distances between probability measures supported on
`[-1, 1]`), `clampedExpPopKernel Γ` agrees with the exact exponential kernel `exp (-Γ * w)`. -/
theorem clampedExpPopKernel_eq_exp_of_mem_Icc {Γ w : ℝ} (hΓ : 0 ≤ Γ)
    (hw : w ∈ Set.Icc (0 : ℝ) 2) (σ : ℝ) :
    clampedExpPopKernel Γ w σ = Real.exp (-Γ * w) := by
  rw [clampedExpPopKernel_eq_exp_min hΓ, max_eq_left hw.1, min_eq_left hw.2]

/-- For every `Γ ≥ 0`, `clampedExpPopKernel Γ` satisfies `IsIntegratedPopKernel`. -/
theorem isIntegratedPopKernel_clampedExpPopKernel {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsIntegratedPopKernel (clampedExpPopKernel Γ) := by
  have hexp_lip : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := by
    intro a b ha hb
    simpa [Real.norm_eq_abs, one_mul] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp) (C := 1)
        (s := Set.Iic 0) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos x).le]
          exact Real.exp_le_one_iff.2 hx)
        (convex_Iic 0) hb ha
  have hclamp_lip : LipschitzWith 1 (fun q : ℝ × ℝ ↦ min (max q.1 0) 2) :=
    (LipschitzWith.prod_fst.max_const 0).min_const 2
  let u : ℝ × ℝ → ℝ := fun q ↦ -Γ * min (max q.1 0) 2
  have hu_lip : LipschitzWith ⟨Γ, hΓ⟩ u :=
    LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
      have hd := hclamp_lip.dist_le_mul q₁ q₂
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
      change |-Γ * min (max q₁.1 0) 2 - -Γ * min (max q₂.1 0) 2| ≤ Γ * dist q₁ q₂
      have heq : |-Γ * min (max q₁.1 0) 2 - -Γ * min (max q₂.1 0) 2| =
          Γ * |min (max q₁.1 0) 2 - min (max q₂.1 0) 2| := by
        rw [show -Γ * min (max q₁.1 0) 2 - -Γ * min (max q₂.1 0) 2 =
          (-Γ) * (min (max q₁.1 0) 2 - min (max q₂.1 0) 2) by ring,
          abs_mul, abs_neg, abs_of_nonneg hΓ]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hd hΓ
  have hu_nonpos (q : ℝ × ℝ) : u q ≤ 0 := by
    have h0 : 0 ≤ min (max q.1 0) 2 := le_min (le_max_right _ _) (by norm_num)
    dsimp only [u]
    nlinarith
  refine ⟨⟨⟨Γ, hΓ⟩, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_⟩,
    ⟨Real.exp (-2 * Γ), Real.exp_pos _, fun w σ ↦ ?_⟩⟩
  · change dist (clampedExpPopKernel Γ q₁.1 q₁.2) (clampedExpPopKernel Γ q₂.1 q₂.2) ≤ _
    rw [clampedExpPopKernel_eq_exp_min hΓ, clampedExpPopKernel_eq_exp_min hΓ, Real.dist_eq]
    exact (hexp_lip (hu_nonpos q₁) (hu_nonpos q₂)).trans (by
      rw [← Real.dist_eq]
      exact hu_lip.dist_le_mul q₁ q₂)
  · rw [clampedExpPopKernel_eq_exp_min hΓ]
    have h0 : 0 ≤ min (max w 0) 2 := le_min (le_max_right _ _) (by norm_num)
    have h2 : min (max w 0) 2 ≤ 2 := min_le_right _ _
    refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_⟩
    rw [one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)

/-! ### Complete Wasserstein space of `[-1, 1]`-supported laws -/

/-- Almost-everywhere membership in `[-1, 1]` for a Borel measure on `ℝ` supported in `[-1, 1]`. -/
theorem ae_mem_omega_of_support_subset {μ : Measure ℝ}
    (hsupp : μ.support ⊆ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1 :=
  (Filter.eventually_mem_set.2 Measure.support_mem_ae).mono fun _ hx ↦ hsupp hx

/-- Restricting an `[-1, 1]`-supported Borel measure on `ℝ` to `[-1, 1]` leaves the measure
unchanged. -/
theorem restrict_omega_eq_self {μ : Measure ℝ} (hsupp : μ.support ⊆ Set.Icc (-1 : ℝ) 1) :
    μ.restrict (Set.Icc (-1 : ℝ) 1) = μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_omega_of_support_subset hsupp)

/-- For any Borel measure `μ` on `ℝ` with `μ.support ⊆ [-1, 1]`, the restricted Bochner integral
over `[-1, 1]` equals the full-line Bochner integral. -/
theorem setIntegral_omega_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} (hsupp : μ.support ⊆ Set.Icc (-1 : ℝ) 1) (f : ℝ → E) :
    ∫ y in Set.Icc (-1 : ℝ) 1, f y ∂μ = ∫ y, f y ∂μ := by
  rw [restrict_omega_eq_self hsupp]

/-- Every finite Borel measure on `ℝ` supported in `[-1, 1]` has finite `p`-moment for every
exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_of_support_subset_omega (p : ℝ≥0∞) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ.support ⊆ Set.Icc (-1 : ℝ) 1) :
    TauCeti.HasFiniteMoment p μ :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc (-1 : ℝ) 1)
    (ae_mem_omega_of_support_subset hsupp)

private def outsideOmegaPenalty : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ min (max 0 (|x| - 1)) 1)
    (((continuous_const.max (continuous_abs.sub continuous_const))).min continuous_const)
    1 fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (le_max_left _ _) zero_le_one)]
      exact min_le_right _ _

private theorem outsideOmegaPenalty_nonneg (x : ℝ) : 0 ≤ outsideOmegaPenalty x :=
  le_min (le_max_left _ _) zero_le_one

private theorem outsideOmegaPenalty_eq_zero_iff (x : ℝ) :
    outsideOmegaPenalty x = 0 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  change min (max 0 (|x| - 1)) 1 = 0 ↔ x ∈ Set.Icc (-1 : ℝ) 1
  constructor
  · intro h
    rcases min_choice (max 0 (|x| - 1)) 1 with hmin | hmin
    · rw [hmin] at h
      have hle : |x| - 1 ≤ 0 := (le_max_right 0 (|x| - 1)).trans h.le
      exact abs_le.1 (by linarith)
    · rw [hmin] at h
      norm_num at h
  · intro hx
    have hle : |x| - 1 ≤ 0 := by
      have habs : |x| ≤ 1 := abs_le.2 hx
      linarith
    rw [max_eq_left hle, min_eq_left zero_le_one]

/-- The subset of `[-1, 1]`-supported probability laws is closed in `ProbabilityMeasure ℝ` under
the topology of narrow convergence. -/
theorem isClosed_probabilityMeasure_omegaSupport :
    IsClosed {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1} := by
  have heq : {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1} =
      (fun μ : ProbabilityMeasure ℝ ↦ ∫ x, outsideOmegaPenalty x ∂(μ : Measure ℝ)) ⁻¹' {0} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    have hint : Integrable outsideOmegaPenalty (μ : Measure ℝ) :=
      BoundedContinuousFunction.integrable (μ := (μ : Measure ℝ)) outsideOmegaPenalty
    rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ outsideOmegaPenalty_nonneg) hint]
    constructor
    · intro hsupp
      exact (ae_mem_omega_of_support_subset hsupp).mono fun x hx ↦
        (outsideOmegaPenalty_eq_zero_iff x).2 hx
    · intro hae
      exact Measure.support_subset_of_isClosed isClosed_Icc
        (hae.mono fun x hx ↦ (outsideOmegaPenalty_eq_zero_iff x).1 hx)
  rw [heq]
  exact isClosed_singleton.preimage
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction outsideOmegaPenalty)

/-- The subset of `[-1, 1]`-supported laws is closed in `TauCeti.WassersteinSpace p ℝ` (`1 ≤ p`). -/
theorem isClosed_wassersteinSpace_omegaSupport (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed {μ : TauCeti.WassersteinSpace p ℝ |
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1} :=
  isClosed_probabilityMeasure_omegaSupport.preimage
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

/-- The space of Borel probability measures on `ℝ` supported in `[-1, 1]`, equipped with the
`p`-Wasserstein metric inherited from `TauCeti.WassersteinSpace p ℝ`. -/
def OmegaWasserstein (p : ℝ≥0∞) : Type :=
  {μ : TauCeti.WassersteinSpace p ℝ //
    ((μ : ProbabilityMeasure ℝ) : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1}

namespace OmegaWasserstein

variable {p : ℝ≥0∞}

/-- Construct an element of `OmegaWasserstein p` from a probability measure supported in
`[-1, 1]`. -/
def mk (p : ℝ≥0∞) (μ : ProbabilityMeasure ℝ)
    (hsupp : (μ : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) : OmegaWasserstein p :=
  ⟨TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_support_subset_omega p hsupp), by
    simpa using hsupp⟩

/-- Underlying `ProbabilityMeasure ℝ` of a law in `OmegaWasserstein p`. -/
@[coe]
def toProbabilityMeasure (μ : OmegaWasserstein p) : ProbabilityMeasure ℝ :=
  (μ.1 : ProbabilityMeasure ℝ)

instance : CoeOut (OmegaWasserstein p) (ProbabilityMeasure ℝ) :=
  ⟨toProbabilityMeasure⟩

@[simp, grind =]
theorem coe_mk (p : ℝ≥0∞) (μ : ProbabilityMeasure ℝ)
    (hsupp : (μ : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) :
    ((mk p μ hsupp : OmegaWasserstein p) : ProbabilityMeasure ℝ) = μ :=
  TauCeti.WassersteinSpace.coe_mk μ _

/-- Every law in `OmegaWasserstein p` has topological support contained in `[-1, 1]`. -/
theorem support_subset (μ : OmegaWasserstein p) :
    ((μ : ProbabilityMeasure ℝ) : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1 :=
  μ.2

@[ext]
theorem ext {μ ν : OmegaWasserstein p}
    (h : (μ : ProbabilityMeasure ℝ) = (ν : ProbabilityMeasure ℝ)) : μ = ν :=
  Subtype.ext (TauCeti.WassersteinSpace.ext h)

instance [Fact (1 ≤ p)] : MetricSpace (OmegaWasserstein p) :=
  inferInstanceAs (MetricSpace
    {μ : TauCeti.WassersteinSpace p ℝ //
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1})

instance [Fact (1 ≤ p)] : CompleteSpace (OmegaWasserstein p) := by
  have : CompleteSpace
      {μ : TauCeti.WassersteinSpace p ℝ //
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1} :=
    (isClosed_wassersteinSpace_omegaSupport p).completeSpace_coe
  exact this

@[simp, grind =]
theorem edist_eq [Fact (1 ≤ p)] (μ ν : OmegaWasserstein p) :
    edist μ ν = TauCeti.wassersteinEDist p
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
  TauCeti.WassersteinSpace.edist_def μ.1 ν.1

@[simp, grind =]
theorem dist_eq [Fact (1 ≤ p)] (μ ν : OmegaWasserstein p) :
    dist μ ν = (TauCeti.wassersteinEDist p
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ)).toReal :=
  TauCeti.WassersteinSpace.dist_def μ.1 ν.1

private theorem isometry_val [Fact (1 ≤ p)] :
    Isometry (fun μ : OmegaWasserstein p ↦ μ.1) :=
  fun _ _ ↦ rfl

/-- Continuity of the forgetful map from `OmegaWasserstein p` to `ProbabilityMeasure ℝ`. -/
theorem continuous_toProbabilityMeasure [Fact (1 ≤ p)] :
    Continuous (toProbabilityMeasure : OmegaWasserstein p → ProbabilityMeasure ℝ) :=
  TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp isometry_val.continuous

/-- Every pair of laws in `OmegaWasserstein p` (`1 ≤ p`) has `p`-Wasserstein distance at most `2`
(the diameter of `[-1, 1]`). -/
theorem dist_le_two [Fact (1 ≤ p)] (μ ν : OmegaWasserstein p) : dist μ ν ≤ 2 := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hdirac (ρ : OmegaWasserstein p) :
      TauCeti.wassersteinEDist p (Measure.dirac (0 : ℝ))
        ((ρ : ProbabilityMeasure ℝ) : Measure ℝ) ≤ 1 := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist]
    refine (eLpNorm_mono_eNorm_ae measurable_edist_right.aestronglyMeasurable
      (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) ?_).trans ?_
    · refine (ae_mem_omega_of_support_subset ρ.support_subset).mono fun x hx ↦ ?_
      rw [eNorm_eq_self, edist_dist, Real.dist_eq, zero_sub, abs_neg]
      exact ENNReal.ofReal_le_one.2 (abs_le.2 hx)
    · rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _)]
      simp
  have hed : edist μ ν ≤ 2 := by
    rw [edist_eq]
    calc TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
        ≤ 1 + edist (0 : ℝ) (0 : ℝ) + 1 :=
          TauCeti.wassersteinEDist_le_add_edist_add_of_wassersteinEDist_dirac_le
            measurable_edist hp1 (hdirac μ) (hdirac ν)
      _ = 2 := by norm_num
  rw [dist_edist]
  exact ENNReal.toReal_mono ENNReal.ofNat_ne_top hed

private def clampedMomentTest (q : ℝ) (hq : 0 < q) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : ℝ ↦ (min |y| 1) ^ q)
    ((continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr hq.le)
    1 fun y ↦ by
      have h0 : 0 ≤ min |y| 1 := le_min (abs_nonneg y) zero_le_one
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 q)]
      exact Real.rpow_le_one h0 (min_le_right _ _) hq.le

/-- For finite exponent `1 ≤ p < ∞`, convergence in `OmegaWasserstein p` is equivalent to narrow
convergence in `ProbabilityMeasure ℝ`. -/
theorem tendsto_iff_tendsto_toProbabilityMeasure [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {γ : Type*} {L : Filter γ} {μs : γ → OmegaWasserstein p} {μ : OmegaWasserstein p} :
    Tendsto μs L (𝓝 μ) ↔
      Tendsto (fun i ↦ (μs i : ProbabilityMeasure ℝ)) L (𝓝 (μ : ProbabilityMeasure ℝ)) := by
  refine ⟨fun h ↦ (continuous_toProbabilityMeasure.tendsto μ).comp h, fun hw ↦ ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hmom (ρ : OmegaWasserstein p) :
      ∫⁻ y, edist (0 : ℝ) y ^ p.toReal ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) =
        ENNReal.ofReal (∫ y, clampedMomentTest p.toReal hq y
          ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) := by
    have hnn : ∀ y : ℝ, 0 ≤ clampedMomentTest p.toReal hq y := fun y ↦
      Real.rpow_nonneg (le_min (abs_nonneg y) zero_le_one) _
    have hle1 : ∀ y : ℝ, ENNReal.ofReal (clampedMomentTest p.toReal hq y) ≤ 1 := fun y ↦
      ENNReal.ofReal_le_one.2 <|
        Real.rpow_le_one (le_min (abs_nonneg y) zero_le_one) (min_le_right _ _) hq.le
    have hlt_top : ∫⁻ y, ENNReal.ofReal (clampedMomentTest p.toReal hq y)
        ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ) < ∞ :=
      (lintegral_mono hle1).trans_lt (by simp)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn)
      (clampedMomentTest p.toReal hq).continuous.aestronglyMeasurable,
      ENNReal.ofReal_toReal hlt_top.ne]
    refine lintegral_congr_ae <|
      (ae_mem_omega_of_support_subset ρ.support_subset).mono fun y hy ↦ ?_
    change edist (0 : ℝ) y ^ p.toReal = ENNReal.ofReal ((min |y| 1) ^ p.toReal)
    rw [min_eq_left (abs_le.2 hy), edist_dist, Real.dist_eq, zero_sub, abs_neg,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) hq.le]
  have hlim : Tendsto (fun i ↦ ∫⁻ y, edist (0 : ℝ) y ^ p.toReal
      ∂((μs i : ProbabilityMeasure ℝ) : Measure ℝ)) L
      (𝓝 (∫⁻ y, edist (0 : ℝ) y ^ p.toReal ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ))) := by
    simp_rw [hmom]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (clampedMomentTest p.toReal hq)).tendsto (μ : ProbabilityMeasure ℝ)).comp hw)
  have hval : Tendsto (fun i ↦ (μs i).1) L (𝓝 μ.1) :=
    (TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
      hp_top (0 : ℝ)).2 ⟨hw, hlim⟩
  exact Metric.tendsto_nhds.2 fun ε hε ↦ Metric.tendsto_nhds.1 hval ε hε

/-- Lifting a narrowly continuous family of `[-1, 1]`-supported probability measures to
`OmegaWasserstein p` (`1 ≤ p < ∞`) preserves `ContinuousOn`. -/
theorem continuousOn_mk [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {X : Type*} [TopologicalSpace X]
    {s : Set X} {ν : X → ProbabilityMeasure ℝ} (hν : ContinuousOn ν s)
    (hsupp : ∀ x, (ν x : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) :
    ContinuousOn (fun x ↦ mk p (ν x) (hsupp x)) s := by
  intro x hx
  refine (tendsto_iff_tendsto_toProbabilityMeasure hp_top).2 ?_
  have hx' : Tendsto ν (𝓝[s] x) (𝓝 (ν x)) := hν x hx
  simpa only [coe_mk] using hx'

end OmegaWasserstein

/-! ### Integrated mean-field velocities and global Lipschitz estimates -/

/-- Normalization denominator `φ(x, μ) = ∫_{[-1, 1]} κ_d(x, y, ε) dμ(y)` of the integrated
single-population mean-field model. -/
def singleMeanFieldDenom (κ_d : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Icc (-1 : ℝ) 1, κ_d x y ε ∂μ

/-- Definitional unfolding of `singleMeanFieldDenom`. -/
theorem singleMeanFieldDenom_def (κ_d : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (μ : Measure ℝ) (x : ℝ) :
    singleMeanFieldDenom κ_d ε μ x = ∫ y in Set.Icc (-1 : ℝ) 1, κ_d x y ε ∂μ := by
  rfl

/-- Mean-field velocity field
`b(x, μ) = -α x + (α / φ(x, μ)) ∫_{[-1, 1]} κ_d(x, y, ε) y dμ(y)` of the integrated
single-population opinion dynamics model. -/
def singleMeanFieldVelocity (α ε : ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  -α * x + (α / singleMeanFieldDenom κ_d ε μ x) * ∫ y in Set.Icc (-1 : ℝ) 1, κ_d x y ε * y ∂μ

/-- Definitional unfolding of `singleMeanFieldVelocity`. -/
theorem singleMeanFieldVelocity_def (α ε : ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) :
    singleMeanFieldVelocity α ε κ_d μ x =
      -α * x +
        (α / singleMeanFieldDenom κ_d ε μ x) * ∫ y in Set.Icc (-1 : ℝ) 1, κ_d x y ε * y ∂μ := by
  rfl

/-- Real-valued `p`-Wasserstein distance `W_p(μ, ν)` between two Borel measures on `ℝ`. -/
def multiPopDist (p : ℝ≥0∞) (μ ν : Measure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist p μ ν).toReal

/-- Definitional unfolding of `multiPopDist`. -/
theorem multiPopDist_def (p : ℝ≥0∞) (μ ν : Measure ℝ) :
    multiPopDist p μ ν = (TauCeti.wassersteinEDist p μ ν).toReal := by
  rfl

@[simp, grind =]
theorem multiPopDist_omegaWasserstein {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ ν : OmegaWasserstein p) :
    multiPopDist p ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) = dist μ ν := by
  rw [multiPopDist_def, OmegaWasserstein.dist_eq]

/-- Population-weighted normalization denominator
`ψ(x, μ^k) = ∑_r λ_r K_d(W_p(μ^k, μ^r), σ_k) ∫_{[-1, 1]} κ_d^k(x, y, ε_k) dμ^r(y)` of the
integrated multi-population mean-field model. -/
def multiMeanFieldDenom (p : ℝ≥0∞) {P : ℕ} (lam : Fin P → ℝ) (K_d : ℝ → ℝ → ℝ)
    (σ : Fin P → ℝ) (κ_d : Fin P → ℝ → ℝ → ℝ → ℝ) (ε : Fin P → ℝ)
    (μ : Fin P → Measure ℝ) (k : Fin P) (x : ℝ) : ℝ :=
  ∑ r : Fin P, lam r * K_d (multiPopDist p (μ k) (μ r)) (σ k) *
    ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x y (ε k) ∂(μ r)

/-- Definitional unfolding of `multiMeanFieldDenom`. -/
theorem multiMeanFieldDenom_def (p : ℝ≥0∞) {P : ℕ} (lam : Fin P → ℝ) (K_d : ℝ → ℝ → ℝ)
    (σ : Fin P → ℝ) (κ_d : Fin P → ℝ → ℝ → ℝ → ℝ) (ε : Fin P → ℝ)
    (μ : Fin P → Measure ℝ) (k : Fin P) (x : ℝ) :
    multiMeanFieldDenom p lam K_d σ κ_d ε μ k x =
      ∑ r : Fin P, lam r * K_d (multiPopDist p (μ k) (μ r)) (σ k) *
        ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x y (ε k) ∂(μ r) := by
  rfl

/-- Coupled mean-field velocity field
`V^k(x, μ) = -α_k x + (α_k / ψ(x, μ^k)) ∑_r λ_r K_d(W_p(μ^k, μ^r), σ_k) ∫_{[-1, 1]} κ_d^k y dμ^r`
of the integrated multi-population opinion dynamics model. -/
def multiMeanFieldVelocity (p : ℝ≥0∞) {P : ℕ} (α lam : Fin P → ℝ) (K_d : ℝ → ℝ → ℝ)
    (σ : Fin P → ℝ) (κ_d : Fin P → ℝ → ℝ → ℝ → ℝ) (ε : Fin P → ℝ)
    (μ : Fin P → Measure ℝ) (k : Fin P) (x : ℝ) : ℝ :=
  -α k * x + (α k / multiMeanFieldDenom p lam K_d σ κ_d ε μ k x) *
    ∑ r : Fin P, lam r * K_d (multiPopDist p (μ k) (μ r)) (σ k) *
      ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x y (ε k) * y ∂(μ r)

/-- Definitional unfolding of `multiMeanFieldVelocity`. -/
theorem multiMeanFieldVelocity_def (p : ℝ≥0∞) {P : ℕ} (α lam : Fin P → ℝ) (K_d : ℝ → ℝ → ℝ)
    (σ : Fin P → ℝ) (κ_d : Fin P → ℝ → ℝ → ℝ → ℝ) (ε : Fin P → ℝ)
    (μ : Fin P → Measure ℝ) (k : Fin P) (x : ℝ) :
    multiMeanFieldVelocity p α lam K_d σ κ_d ε μ k x =
      -α k * x + (α k / multiMeanFieldDenom p lam K_d σ κ_d ε μ k x) *
        ∑ r : Fin P, lam r * K_d (multiPopDist p (μ k) (μ r)) (σ k) *
          ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x y (ε k) * y ∂(μ r) := by
  rfl

/-- Specialization of `multiMeanFieldVelocity` to `P = 1` with unit weight and unit population
kernel recovers `singleMeanFieldVelocity`. -/
theorem multiMeanFieldVelocity_fin_one (p : ℝ≥0∞) (α ε : ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (μ : Measure ℝ) (x : ℝ) :
    multiMeanFieldVelocity p (fun _ : Fin 1 ↦ α) (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ κ_d) (fun _ ↦ ε) (fun _ ↦ μ) 0 x =
      singleMeanFieldVelocity α ε κ_d μ x := by
  simp [multiMeanFieldVelocity_def, multiMeanFieldDenom_def, singleMeanFieldVelocity_def,
    singleMeanFieldDenom_def]

private theorem integral_sub_integral_le_dist_of_lipschitz_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (μ ν : OmegaWasserstein p) :
    (∫ y, g y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) -
      (∫ y, g y ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)) ≤ dist μ ν := by
  have hμ1 : TauCeti.HasFiniteMoment 1 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    hasFiniteMoment_of_support_subset_omega 1 μ.support_subset
  have hν1 : TauCeti.HasFiniteMoment 1 ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
    hasFiniteMoment_of_support_subset_omega 1 ν.support_subset
  have hkr := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg
    (hμ1.integrable_of_lipschitzWith hg) (hν1.integrable_of_lipschitzWith hg)).trans
    (TauCeti.wassersteinEDist_mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p) _ _)
  have hne : TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ∞ :=
    TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ.1 ν.1
  rw [OmegaWasserstein.dist_eq]
  exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hkr

/-- Kantorovich–Rubinstein Lipschitz expectation bound on `OmegaWasserstein p` (`1 ≤ p`): for any
`L`-Lipschitz function `f : ℝ → ℝ`, the difference of expectations under `μ` and `ν` is at most
`L * dist μ ν`. -/
theorem abs_integral_sub_integral_le_mul_dist {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith L f) (μ ν : OmegaWasserstein p) :
    |(∫ y, f y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) -
      (∫ y, f y ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ))| ≤ (L : ℝ) * dist μ ν := by
  by_cases hL : L = 0
  · have hconst (y : ℝ) : f y = f 0 :=
      dist_le_zero.1 (by simpa [hL] using hf.dist_le_mul y 0)
    simp [hL, hconst]
  · have hLp : 0 < (L : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL)
    let g : ℝ → ℝ := fun y ↦ (L : ℝ)⁻¹ * f y
    have hg : LipschitzWith 1 g :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, show g x - g y = (L : ℝ)⁻¹ * (f x - f y) by
          dsimp only [g]; ring, abs_mul, abs_of_pos (inv_pos.2 hLp), ← Real.dist_eq,
          inv_mul_le_iff₀ hLp]
        exact hf.dist_le_mul x y
    have h1 := integral_sub_integral_le_dist_of_lipschitz_one hg μ ν
    have h2 := integral_sub_integral_le_dist_of_lipschitz_one hg ν μ
    rw [dist_comm] at h2
    have habs : |(∫ y, g y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) -
        (∫ y, g y ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ))| ≤ dist μ ν :=
      abs_sub_le_iff.2 ⟨h1, h2⟩
    simpa only [g, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hLp),
      inv_mul_le_iff₀ hLp] using habs

private theorem localKernel_integral_bounds {p : ℝ≥0∞} {κ : ℝ → ℝ → ℝ}
    (hκ : IsIntegratedLocalKernel κ) (μ : OmegaWasserstein p) (x : ℝ) :
    (hκ.lower_upper_bound.choose ≤
      ∫ y in Set.Icc (-1 : ℝ) 1, κ x y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ∧
    (∫ y in Set.Icc (-1 : ℝ) 1, κ x y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) ≤ 1) ∧
    |∫ y in Set.Icc (-1 : ℝ) 1, κ x y * y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)| ≤
      ∫ y in Set.Icc (-1 : ℝ) 1, κ x y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  set c := hκ.lower_upper_bound.choose
  obtain ⟨hc_pos, hc_mem⟩ := hκ.lower_upper_bound.choose_spec
  set ρ : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hcont_κ : Continuous (fun y ↦ κ x y) :=
    hκ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hint_κ : Integrable (fun y ↦ κ x y) ρ :=
    Integrable.of_bound hcont_κ.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hc_pos.le.trans (hc_mem x y).1)]
      exact (hc_mem x y).2)
  have hint_κe : Integrable (fun y ↦ κ x y * y) (ρ.restrict (Set.Icc (-1 : ℝ) 1)) := by
    refine Integrable.of_bound (hcont_κ.mul continuous_id).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_mul, Real.norm_of_nonneg (hc_pos.le.trans (hc_mem x y).1), Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (hc_pos.le.trans (hc_mem x y).1) (abs_le.2 hy)).trans
      (hc_mem x y).2
  refine ⟨?_, ?_, ?_⟩
  · rw [setIntegral_omega_eq_integral μ.support_subset]
    have hlo := integral_mono (integrable_const c) hint_κ fun y ↦ (hc_mem x y).1
    simpa using hlo
  · rw [setIntegral_omega_eq_integral μ.support_subset]
    have hhi := integral_mono hint_κ (integrable_const (1 : ℝ)) fun y ↦ (hc_mem x y).2
    simpa using hhi
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_κe.norm hint_κ.integrableOn ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_mul, Real.norm_of_nonneg (hc_pos.le.trans (hc_mem x y).1), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (hc_pos.le.trans (hc_mem x y).1) (abs_le.2 hy)

private theorem abs_setIntegral_omega_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℝ≥0}
    {F : ℝ → ℝ → ℝ} (hF : LipschitzWith L (Function.uncurry F))
    (μ₁ μ₂ : OmegaWasserstein p) (x₁ x₂ : ℝ) :
    |(∫ y in Set.Icc (-1 : ℝ) 1, F x₁ y ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)) -
      (∫ y in Set.Icc (-1 : ℝ) 1, F x₂ y ∂((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ))| ≤
      (L : ℝ) * (|x₁ - x₂| + dist μ₁ μ₂) := by
  rw [setIntegral_omega_eq_integral μ₁.support_subset,
    setIntegral_omega_eq_integral μ₂.support_subset]
  have hFy (x : ℝ) : LipschitzWith L (fun y ↦ F x y) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simpa [Prod.dist_eq] using hF.dist_le_mul (x, y₁) (x, y₂)
  have hμ₁_1 : TauCeti.HasFiniteMoment 1 ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    hasFiniteMoment_of_support_subset_omega 1 μ₁.support_subset
  have hi₁ : Integrable (fun y ↦ F x₁ y) ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    hμ₁_1.integrable_of_lipschitzWith (hFy x₁)
  have hi₂ : Integrable (fun y ↦ F x₂ y) ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    hμ₁_1.integrable_of_lipschitzWith (hFy x₂)
  have hstep1 : |(∫ y, F x₁ y ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)) -
      (∫ y, F x₂ y ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ))| ≤ (L : ℝ) * |x₁ - x₂| := by
    rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (L : ℝ) * |x₁ - x₂|)
      (ae_of_all _ fun y ↦ ?_)).trans_eq (by simp)
    simpa [Real.norm_eq_abs, ← Real.dist_eq, Prod.dist_eq] using hF.dist_le_mul (x₁, y) (x₂, y)
  have hstep2 : |(∫ y, F x₂ y ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)) -
      (∫ y, F x₂ y ∂((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ))| ≤ (L : ℝ) * dist μ₁ μ₂ :=
    abs_integral_sub_integral_le_mul_dist (hFy x₂) μ₁ μ₂
  have htri := abs_sub_le
    (∫ y, F x₁ y ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ))
    (∫ y, F x₂ y ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ))
    (∫ y, F x₂ y ∂((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ))
  linarith

/-- Population-weighted target opinion average
`M^k(x, μ) = (∑_r λ_r K_d(W_p(μ^k, μ^r), σ_k) ∫_{[-1, 1]} κ_d^k y dμ^r) / ψ(x, μ^k)`
satisfying `multiMeanFieldVelocity = -α_k * x + α_k * multiMeanFieldTarget`. -/
def multiMeanFieldTarget (p : ℝ≥0∞) {P : ℕ} (lam : Fin P → ℝ) (K_d : ℝ → ℝ → ℝ)
    (σ : Fin P → ℝ) (κ_d : Fin P → ℝ → ℝ → ℝ → ℝ) (ε : Fin P → ℝ)
    (μ : Fin P → Measure ℝ) (k : Fin P) (x : ℝ) : ℝ :=
  (∑ r : Fin P, lam r * K_d (multiPopDist p (μ k) (μ r)) (σ k) *
    ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x y (ε k) * y ∂(μ r)) /
    multiMeanFieldDenom p lam K_d σ κ_d ε μ k x

/-- Decomposition `V^k(x, μ) = -α_k * x + α_k * M^k(x, μ)` of `multiMeanFieldVelocity`. -/
theorem multiMeanFieldVelocity_eq_target (p : ℝ≥0∞) {P : ℕ} (α lam : Fin P → ℝ)
    (K_d : ℝ → ℝ → ℝ) (σ : Fin P → ℝ) (κ_d : Fin P → ℝ → ℝ → ℝ → ℝ) (ε : Fin P → ℝ)
    (μ : Fin P → Measure ℝ) (k : Fin P) (x : ℝ) :
    multiMeanFieldVelocity p α lam K_d σ κ_d ε μ k x =
      -α k * x + α k * multiMeanFieldTarget p lam K_d σ κ_d ε μ k x := by
  rw [multiMeanFieldVelocity_def, multiMeanFieldTarget]
  ring

/-- Coercion of a population profile in `OmegaWasserstein p` to a profile of Borel measures. -/
def OmegaWasserstein.profileToMeasure {p : ℝ≥0∞} {P : ℕ}
    (μ : Fin P → OmegaWasserstein p) : Fin P → Measure ℝ :=
  fun r ↦ ((μ r : ProbabilityMeasure ℝ) : Measure ℝ)

@[simp, grind =]
theorem OmegaWasserstein.profileToMeasure_apply {p : ℝ≥0∞} {P : ℕ}
    (μ : Fin P → OmegaWasserstein p) (r : Fin P) :
    OmegaWasserstein.profileToMeasure μ r = ((μ r : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rfl

/-- Uniform positive lower bound on `multiMeanFieldDenom` across all `x : ℝ` and all
`[-1, 1]`-supported probability profiles `μ : Fin P → OmegaWasserstein p`. -/
theorem multiMeanFieldDenom_pos (p : ℝ≥0∞) {P : ℕ} {lam σ ε : Fin P → ℝ}
    (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    {K_d : ℝ → ℝ → ℝ} (hK : IsIntegratedPopKernel K_d)
    {κ_d : Fin P → ℝ → ℝ → ℝ → ℝ}
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k)))
    (μ : Fin P → OmegaWasserstein p) (k : Fin P) (x : ℝ) :
    hK.lower_upper_bound.choose * (hκ k).lower_upper_bound.choose ≤
      multiMeanFieldDenom p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ) k x ∧
      0 < hK.lower_upper_bound.choose * (hκ k).lower_upper_bound.choose := by
  set cK := hK.lower_upper_bound.choose
  obtain ⟨hcK_pos, hcK_mem⟩ := hK.lower_upper_bound.choose_spec
  set cκ := (hκ k).lower_upper_bound.choose
  obtain ⟨hcκ_pos, _⟩ := (hκ k).lower_upper_bound.choose_spec
  refine ⟨?_, mul_pos hcK_pos hcκ_pos⟩
  calc cK * cκ
      = ∑ r : Fin P, lam r * (cK * cκ) := by
          rw [← Finset.sum_mul, hlam_sum, one_mul]
    _ ≤ multiMeanFieldDenom p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ) k x := by
          rw [multiMeanFieldDenom_def]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hKr := (hcK_mem (multiPopDist p (OmegaWasserstein.profileToMeasure μ k)
            (OmegaWasserstein.profileToMeasure μ r)) (σ k)).1
          have hφr := (localKernel_integral_bounds (hκ k) (μ r) x).1
          rw [mul_assoc (lam r)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hKr hφr hcκ_pos.le (hcK_pos.le.trans hKr)) (hlam_nonneg r)

/-- Uniform target-average bound `|M^k(x, μ)| ≤ 1` for all `x : ℝ` and all `[-1, 1]`-supported
probability profiles `μ : Fin P → OmegaWasserstein p`. -/
theorem abs_multiMeanFieldTarget_le_one (p : ℝ≥0∞) {P : ℕ} {lam σ ε : Fin P → ℝ}
    (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    {K_d : ℝ → ℝ → ℝ} (hK : IsIntegratedPopKernel K_d)
    {κ_d : Fin P → ℝ → ℝ → ℝ → ℝ}
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k)))
    (μ : Fin P → OmegaWasserstein p) (k : Fin P) (x : ℝ) :
    |multiMeanFieldTarget p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ) k x| ≤ 1 := by
  obtain ⟨hden_ge, hc_pos⟩ := multiMeanFieldDenom_pos p hlam_nonneg hlam_sum hK hκ μ k x
  have hden_pos : 0 < multiMeanFieldDenom p lam K_d σ κ_d ε
      (OmegaWasserstein.profileToMeasure μ) k x :=
    hc_pos.trans_le hden_ge
  obtain ⟨hcK_pos, hcK_mem⟩ := hK.lower_upper_bound.choose_spec
  rw [multiMeanFieldTarget, abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [multiMeanFieldDenom_def]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hK_nn : 0 ≤ K_d (multiPopDist p (OmegaWasserstein.profileToMeasure μ k)
      (OmegaWasserstein.profileToMeasure μ r)) (σ k) :=
    hcK_pos.le.trans (hcK_mem _ _).1
  rw [abs_mul, abs_mul, abs_of_nonneg (hlam_nonneg r), abs_of_nonneg hK_nn]
  exact mul_le_mul_of_nonneg_left (localKernel_integral_bounds (hκ k) (μ r) x).2.2
    (mul_nonneg (hlam_nonneg r) hK_nn)

/-- Global spatial and `p`-Wasserstein Lipschitz continuity of `multiMeanFieldVelocity`: there
exist constants `L_x, C_W : ℝ≥0` such that for all `μ₁, μ₂ : Fin P → OmegaWasserstein p`, all
populations `k : Fin P`, and all states `x₁, x₂ : ℝ`,
`|V^k(x₁, μ₁) - V^k(x₂, μ₂)| ≤ L_x * |x₁ - x₂| + C_W * dist μ₁ μ₂`. -/
theorem exists_multiMeanFieldVelocity_lipschitz (p : ℝ≥0∞) [Fact (1 ≤ p)] {P : ℕ}
    (α : Fin P → ℝ) {lam σ ε : Fin P → ℝ}
    (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    {K_d : ℝ → ℝ → ℝ} (hK : IsIntegratedPopKernel K_d)
    {κ_d : Fin P → ℝ → ℝ → ℝ → ℝ}
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k))) :
    ∃ L_x C_W : ℝ≥0, ∀ (μ₁ μ₂ : Fin P → OmegaWasserstein p) (k : Fin P) (x₁ x₂ : ℝ),
      |multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
        (L_x : ℝ) * |x₁ - x₂| + (C_W : ℝ) * dist μ₁ μ₂ := by
  have hne : (Finset.univ : Finset (Fin P)).Nonempty := by
    refine Finset.nonempty_of_ne_empty ?_
    intro hemp
    simp [hemp] at hlam_sum
  obtain ⟨LK, hLK⟩ := hK.lipschitz
  set cK := hK.lower_upper_bound.choose
  obtain ⟨hcK_pos, hcK_mem⟩ := hK.lower_upper_bound.choose_spec
  let Lx_k (k : Fin P) : ℝ :=
    |α k| + |α k| * (((1 / cK) * ((hκ k).lipschitz.choose : ℝ) +
      (1 / cK) * ((hκ k).lipschitz_weighted.choose : ℝ)) /
      (cK * (hκ k).lower_upper_bound.choose))
  let CW_k (k : Fin P) : ℝ :=
    |α k| * (((1 / cK) * ((hκ k).lipschitz.choose : ℝ) + 2 * (LK : ℝ) +
      ((1 / cK) * ((hκ k).lipschitz_weighted.choose : ℝ) + 2 * (LK : ℝ))) /
      (cK * (hκ k).lower_upper_bound.choose))
  have hLx_nn (k : Fin P) : 0 ≤ Lx_k k := by
    have hcκ_pos := (hκ k).lower_upper_bound.choose_spec.1
    dsimp only [Lx_k]
    positivity
  have hCW_nn (k : Fin P) : 0 ≤ CW_k k := by
    have hcκ_pos := (hκ k).lower_upper_bound.choose_spec.1
    dsimp only [CW_k]
    positivity
  let Lx_nn (k : Fin P) : ℝ≥0 := ⟨Lx_k k, hLx_nn k⟩
  let CW_nn (k : Fin P) : ℝ≥0 := ⟨CW_k k, hCW_nn k⟩
  let L_x : ℝ≥0 := Finset.univ.sup' hne Lx_nn
  let C_W : ℝ≥0 := Finset.univ.sup' hne CW_nn
  refine ⟨L_x, C_W, fun μ₁ μ₂ k x₁ x₂ ↦ ?_⟩
  have hLx_le : Lx_k k ≤ L_x :=
    NNReal.coe_le_coe.2 (Finset.le_sup' Lx_nn (Finset.mem_univ k))
  have hCW_le : CW_k k ≤ C_W :=
    NNReal.coe_le_coe.2 (Finset.le_sup' CW_nn (Finset.mem_univ k))
  set Lκ := (hκ k).lipschitz.choose
  have hLκ := (hκ k).lipschitz.choose_spec
  set Le := (hκ k).lipschitz_weighted.choose
  have hLe := (hκ k).lipschitz_weighted.choose_spec
  set cκ := (hκ k).lower_upper_bound.choose
  have hcκ_pos := (hκ k).lower_upper_bound.choose_spec.1
  have hc0_pos : 0 < cK * cκ := mul_pos hcK_pos hcκ_pos
  have hK_diff (r : Fin P) :
      |K_d (multiPopDist p (OmegaWasserstein.profileToMeasure μ₁ k)
          (OmegaWasserstein.profileToMeasure μ₁ r)) (σ k) -
        K_d (multiPopDist p (OmegaWasserstein.profileToMeasure μ₂ k)
          (OmegaWasserstein.profileToMeasure μ₂ r)) (σ k)| ≤
        2 * (LK : ℝ) * dist μ₁ μ₂ := by
    simp only [OmegaWasserstein.profileToMeasure_apply, multiPopDist_omegaWasserstein]
    have hd_lip := hLK.dist_le_mul (dist (μ₁ k) (μ₁ r), σ k) (dist (μ₂ k) (μ₂ r), σ k)
    dsimp only [Function.uncurry] at hd_lip
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at hd_lip
    have htri : |dist (μ₁ k) (μ₁ r) - dist (μ₂ k) (μ₂ r)| ≤ 2 * dist μ₁ μ₂ := by
      have hk_d : dist (μ₁ k) (μ₂ k) ≤ dist μ₁ μ₂ := dist_le_pi_dist μ₁ μ₂ k
      have hr_d : dist (μ₁ r) (μ₂ r) ≤ dist μ₁ μ₂ := dist_le_pi_dist μ₁ μ₂ r
      have h1 : dist (μ₁ k) (μ₁ r) ≤
          dist (μ₁ k) (μ₂ k) + (dist (μ₂ k) (μ₂ r) + dist (μ₂ r) (μ₁ r)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      have h2 : dist (μ₂ k) (μ₂ r) ≤
          dist (μ₂ k) (μ₁ k) + (dist (μ₁ k) (μ₁ r) + dist (μ₁ r) (μ₂ r)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      rw [dist_comm (μ₂ r) (μ₁ r)] at h1
      rw [dist_comm (μ₂ k) (μ₁ k)] at h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith [mul_le_mul_of_nonneg_left htri LK.coe_nonneg]
  let K₁ (r : Fin P) :=
    K_d (multiPopDist p (OmegaWasserstein.profileToMeasure μ₁ k)
      (OmegaWasserstein.profileToMeasure μ₁ r)) (σ k)
  let K₂ (r : Fin P) :=
    K_d (multiPopDist p (OmegaWasserstein.profileToMeasure μ₂ k)
      (OmegaWasserstein.profileToMeasure μ₂ r)) (σ k)
  have hK₁_abs (r : Fin P) : |K₁ r| ≤ 1 / cK := by
    rw [abs_of_nonneg (hcK_pos.le.trans (hcK_mem _ _).1)]
    exact (hcK_mem _ _).2
  have hden_diff :
      |multiMeanFieldDenom p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldDenom p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
        (1 / cK) * (Lκ : ℝ) * |x₁ - x₂| + ((1 / cK) * (Lκ : ℝ) + 2 * (LK : ℝ)) * dist μ₁ μ₂ := by
    rw [multiMeanFieldDenom_def, multiMeanFieldDenom_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin P, |lam r * K₁ r *
            (∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x₁ y (ε k)
              ∂OmegaWasserstein.profileToMeasure μ₁ r) -
          lam r * K₂ r *
            (∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x₂ y (ε k)
              ∂OmegaWasserstein.profileToMeasure μ₂ r)|
        ≤ ∑ r : Fin P, lam r *
            ((1 / cK) * (Lκ : ℝ) * |x₁ - x₂| +
              ((1 / cK) * (Lκ : ℝ) + 2 * (LK : ℝ)) * dist μ₁ μ₂) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          set φ₁ := ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x₁ y (ε k)
            ∂OmegaWasserstein.profileToMeasure μ₁ r
          set φ₂ := ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x₂ y (ε k)
            ∂OmegaWasserstein.profileToMeasure μ₂ r
          have hφ₂_abs : |φ₂| ≤ 1 := by
            have hb := localKernel_integral_bounds (hκ k) (μ₂ r) x₂
            have hφ₂_pos : 0 < φ₂ := hcκ_pos.trans_le hb.1
            rw [abs_of_pos hφ₂_pos]
            exact hb.2.1
          have hφ_d : |φ₁ - φ₂| ≤ (Lκ : ℝ) * (|x₁ - x₂| + dist μ₁ μ₂) :=
            (abs_setIntegral_omega_sub_le hLκ (μ₁ r) (μ₂ r) x₁ x₂).trans
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl (dist_le_pi_dist μ₁ μ₂ r))
                Lκ.coe_nonneg)
          have hprod : |K₁ r * φ₁ - K₂ r * φ₂| ≤
              (1 / cK) * (Lκ : ℝ) * |x₁ - x₂| +
                ((1 / cK) * (Lκ : ℝ) + 2 * (LK : ℝ)) * dist μ₁ μ₂ := by
            have hsplit : |K₁ r * φ₁ - K₂ r * φ₂| ≤
                |K₁ r| * |φ₁ - φ₂| + |φ₂| * |K₁ r - K₂ r| := by
              rw [show K₁ r * φ₁ - K₂ r * φ₂ = K₁ r * (φ₁ - φ₂) + φ₂ * (K₁ r - K₂ r) by ring]
              exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            have h1 : |K₁ r| * |φ₁ - φ₂| ≤ (1 / cK) * ((Lκ : ℝ) * (|x₁ - x₂| + dist μ₁ μ₂)) :=
              mul_le_mul (hK₁_abs r) hφ_d (abs_nonneg _) (by positivity)
            have h2 : |φ₂| * |K₁ r - K₂ r| ≤ 1 * (2 * (LK : ℝ) * dist μ₁ μ₂) :=
              mul_le_mul hφ₂_abs (hK_diff r) (abs_nonneg _) zero_le_one
            linarith
          rw [show lam r * K₁ r * φ₁ - lam r * K₂ r * φ₂ = lam r * (K₁ r * φ₁ - K₂ r * φ₂) by ring,
            abs_mul, abs_of_nonneg (hlam_nonneg r)]
          exact mul_le_mul_of_nonneg_left hprod (hlam_nonneg r)
      _ = (1 / cK) * (Lκ : ℝ) * |x₁ - x₂| +
            ((1 / cK) * (Lκ : ℝ) + 2 * (LK : ℝ)) * dist μ₁ μ₂ := by
          rw [← Finset.sum_mul, hlam_sum, one_mul]
  let num (μ : Fin P → OmegaWasserstein p) (x : ℝ) : ℝ :=
    ∑ r : Fin P, lam r *
      K_d (multiPopDist p (OmegaWasserstein.profileToMeasure μ k)
        (OmegaWasserstein.profileToMeasure μ r)) (σ k) *
      ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x y (ε k) * y ∂OmegaWasserstein.profileToMeasure μ r
  have hnum_diff :
      |num μ₁ x₁ - num μ₂ x₂| ≤
        (1 / cK) * (Le : ℝ) * |x₁ - x₂| + ((1 / cK) * (Le : ℝ) + 2 * (LK : ℝ)) * dist μ₁ μ₂ := by
    dsimp only [num]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin P, |lam r * K₁ r *
            (∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x₁ y (ε k) * y
              ∂OmegaWasserstein.profileToMeasure μ₁ r) -
          lam r * K₂ r *
            (∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x₂ y (ε k) * y
              ∂OmegaWasserstein.profileToMeasure μ₂ r)|
        ≤ ∑ r : Fin P, lam r *
            ((1 / cK) * (Le : ℝ) * |x₁ - x₂| +
              ((1 / cK) * (Le : ℝ) + 2 * (LK : ℝ)) * dist μ₁ μ₂) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          set J₁ := ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x₁ y (ε k) * y
            ∂OmegaWasserstein.profileToMeasure μ₁ r
          set J₂ := ∫ y in Set.Icc (-1 : ℝ) 1, κ_d k x₂ y (ε k) * y
            ∂OmegaWasserstein.profileToMeasure μ₂ r
          have hJ₂_abs : |J₂| ≤ 1 := by
            have hb := localKernel_integral_bounds (hκ k) (μ₂ r) x₂
            exact hb.2.2.trans hb.2.1
          have hJ_d : |J₁ - J₂| ≤ (Le : ℝ) * (|x₁ - x₂| + dist μ₁ μ₂) :=
            (abs_setIntegral_omega_sub_le (F := fun x y ↦ κ_d k x y (ε k) * y)
              hLe (μ₁ r) (μ₂ r) x₁ x₂).trans
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl (dist_le_pi_dist μ₁ μ₂ r))
                Le.coe_nonneg)
          have hprod : |K₁ r * J₁ - K₂ r * J₂| ≤
              (1 / cK) * (Le : ℝ) * |x₁ - x₂| +
                ((1 / cK) * (Le : ℝ) + 2 * (LK : ℝ)) * dist μ₁ μ₂ := by
            have hsplit : |K₁ r * J₁ - K₂ r * J₂| ≤
                |K₁ r| * |J₁ - J₂| + |J₂| * |K₁ r - K₂ r| := by
              rw [show K₁ r * J₁ - K₂ r * J₂ = K₁ r * (J₁ - J₂) + J₂ * (K₁ r - K₂ r) by ring]
              exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            have h1 : |K₁ r| * |J₁ - J₂| ≤ (1 / cK) * ((Le : ℝ) * (|x₁ - x₂| + dist μ₁ μ₂)) :=
              mul_le_mul (hK₁_abs r) hJ_d (abs_nonneg _) (by positivity)
            have h2 : |J₂| * |K₁ r - K₂ r| ≤ 1 * (2 * (LK : ℝ) * dist μ₁ μ₂) :=
              mul_le_mul hJ₂_abs (hK_diff r) (abs_nonneg _) zero_le_one
            linarith
          rw [show lam r * K₁ r * J₁ - lam r * K₂ r * J₂ = lam r * (K₁ r * J₁ - K₂ r * J₂) by ring,
            abs_mul, abs_of_nonneg (hlam_nonneg r)]
          exact mul_le_mul_of_nonneg_left hprod (hlam_nonneg r)
      _ = (1 / cK) * (Le : ℝ) * |x₁ - x₂| +
            ((1 / cK) * (Le : ℝ) + 2 * (LK : ℝ)) * dist μ₁ μ₂ := by
          rw [← Finset.sum_mul, hlam_sum, one_mul]
  set ψ₁ := multiMeanFieldDenom p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁
  set ψ₂ := multiMeanFieldDenom p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂
  have hψ₁_ge := (multiMeanFieldDenom_pos p (σ := σ) hlam_nonneg hlam_sum hK hκ μ₁ k x₁).1
  have hψ₂_ge := (multiMeanFieldDenom_pos p (σ := σ) hlam_nonneg hlam_sum hK hκ μ₂ k x₂).1
  have hψ₁_pos : 0 < ψ₁ := hc0_pos.trans_le hψ₁_ge
  have hψ₂_pos : 0 < ψ₂ := hc0_pos.trans_le hψ₂_ge
  have hM₂_abs :
      |multiMeanFieldTarget p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤ 1 :=
    abs_multiMeanFieldTarget_le_one p hlam_nonneg hlam_sum hK hκ μ₂ k x₂
  have hquot :
      |multiMeanFieldTarget p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldTarget p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
        (|num μ₁ x₁ - num μ₂ x₂| + |ψ₁ - ψ₂|) / (cK * cκ) := by
    have halg : multiMeanFieldTarget p lam K_d σ κ_d ε
          (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldTarget p lam K_d σ κ_d ε
          (OmegaWasserstein.profileToMeasure μ₂) k x₂ =
        ((num μ₁ x₁ - num μ₂ x₂) -
          multiMeanFieldTarget p lam K_d σ κ_d ε
            (OmegaWasserstein.profileToMeasure μ₂) k x₂ * (ψ₁ - ψ₂)) / ψ₁ := by
      change num μ₁ x₁ / ψ₁ - num μ₂ x₂ / ψ₂ =
        ((num μ₁ x₁ - num μ₂ x₂) - (num μ₂ x₂ / ψ₂) * (ψ₁ - ψ₂)) / ψ₁
      have hne1 : ψ₁ ≠ 0 := hψ₁_pos.ne'
      have hne2 : ψ₂ ≠ 0 := hψ₂_pos.ne'
      field_simp
      ring
    rw [halg, abs_div, abs_of_pos hψ₁_pos]
    have hnum_le : |(num μ₁ x₁ - num μ₂ x₂) -
        multiMeanFieldTarget p lam K_d σ κ_d ε
          (OmegaWasserstein.profileToMeasure μ₂) k x₂ * (ψ₁ - ψ₂)| ≤
        |num μ₁ x₁ - num μ₂ x₂| + |ψ₁ - ψ₂| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg (ψ₁ - ψ₂)) hM₂_abs]
    exact (div_le_div_of_nonneg_right hnum_le hψ₁_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hc0_pos hψ₁_ge)
  rw [multiMeanFieldVelocity_eq_target, multiMeanFieldVelocity_eq_target,
    show (-α k * x₁ + α k * multiMeanFieldTarget p lam K_d σ κ_d ε
          (OmegaWasserstein.profileToMeasure μ₁) k x₁) -
      (-α k * x₂ + α k * multiMeanFieldTarget p lam K_d σ κ_d ε
          (OmegaWasserstein.profileToMeasure μ₂) k x₂) =
      -α k * (x₁ - x₂) + α k *
        (multiMeanFieldTarget p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
          multiMeanFieldTarget p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂) by
      ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul]
  have hstep_k : |α k| * |x₁ - x₂| +
      |α k| * |multiMeanFieldTarget p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldTarget p lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
      Lx_k k * |x₁ - x₂| + CW_k k * dist μ₁ μ₂ := by
    have hq2 : (|num μ₁ x₁ - num μ₂ x₂| + |ψ₁ - ψ₂|) / (cK * cκ) ≤
        (((1 / cK) * (Lκ : ℝ) + (1 / cK) * (Le : ℝ)) / (cK * cκ)) * |x₁ - x₂| +
          (((1 / cK) * (Lκ : ℝ) + 2 * (LK : ℝ) +
            ((1 / cK) * (Le : ℝ) + 2 * (LK : ℝ))) / (cK * cκ)) * dist μ₁ μ₂ := by
      have hsum_d : |num μ₁ x₁ - num μ₂ x₂| + |ψ₁ - ψ₂| ≤
          ((1 / cK) * (Lκ : ℝ) + (1 / cK) * (Le : ℝ)) * |x₁ - x₂| +
            ((1 / cK) * (Lκ : ℝ) + 2 * (LK : ℝ) +
              ((1 / cK) * (Le : ℝ) + 2 * (LK : ℝ))) * dist μ₁ μ₂ := by
        linarith
      exact (div_le_div_of_nonneg_right hsum_d hc0_pos.le).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left (hquot.trans hq2) (abs_nonneg (α k))
    dsimp only [Lx_k, CW_k]
    linarith
  exact hstep_k.trans (add_le_add
    (mul_le_mul_of_nonneg_right hLx_le (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hCW_le dist_nonneg))

end Papers.arxiv_2311_16986

end
