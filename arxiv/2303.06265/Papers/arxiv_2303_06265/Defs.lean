module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v2 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Core Definitions and Preliminaries (`arXiv:2303.06265v2`)

Core geometric and analytic definitions, APIs, and preliminary lemmas for the formalization of
Daniel Azagra, Anthony Cappello, and Piotr Hajłasz, *A geometric approach to second-order
differentiability of convex functions* (`arXiv:2303.06265v2`), covering Sections 1–3 and 7.

## Main declarations

- **$C^{1,1}$ and $C^{1,1}_{\mathrm{loc}}$ regularity**:
  `Papers.arxiv_2303_06265.IsC11On`, `Papers.arxiv_2303_06265.isC11On_def`,
  `Papers.arxiv_2303_06265.isC11On_iff`, `Papers.arxiv_2303_06265.IsC11LocOn`,
  `Papers.arxiv_2303_06265.isC11LocOn_def`, `Papers.arxiv_2303_06265.isC11LocOn_iff`,
  `Papers.arxiv_2303_06265.isC11LocOn_iff_locallyLipschitzOn`,
  `Papers.arxiv_2303_06265.IsC11On.isC11LocOn`, `Papers.arxiv_2303_06265.IsC11On.mono`,
  `Papers.arxiv_2303_06265.IsC11LocOn.mono`,
  `Papers.arxiv_2303_06265.IsC11LocOn.isC11On_of_compact_closure`,
  `Papers.arxiv_2303_06265.IsC11LocOn.isC11On_ball`,
  `Papers.arxiv_2303_06265.abs_sub_sub_fderiv_le_of_isC11On`,
  `Papers.arxiv_2303_06265.isBigO_taylorRemainder_of_isC11LocOn`,
  `Papers.arxiv_2303_06265.isC11On_univ_of_eq_outside_closedBall`.
- **Metric projection onto closed convex sets**:
  `Optimization.metricProj` (reused from `PaperLib.Optimization.TrustRegion.ProjectedGradient`),
  `Papers.arxiv_2303_06265.existsUnique_metricProj`,
  `Papers.arxiv_2303_06265.norm_sub_metricProj_le`,
  `Papers.arxiv_2303_06265.dist_metricProj_eq_infDist`,
  `Papers.arxiv_2303_06265.eq_metricProj_iff_dist_eq_infDist`,
  `Papers.arxiv_2303_06265.metricProj_eq_of_le_infDist`,
  `Papers.arxiv_2303_06265.metricProj_mem_frontier_of_notMem`,
  `Papers.arxiv_2303_06265.metricProj_add_smul_eq`,
  `Papers.arxiv_2303_06265.norm_metricProj_sub_le`,
  `Papers.arxiv_2303_06265.lipschitzWith_one_metricProj`.
- **Closed convex bodies, convex hypersurfaces, and $C^{1,1}_{\mathrm{loc}}$ graphs**:
  `Papers.arxiv_2303_06265.IsClosedConvexBody`,
  `Papers.arxiv_2303_06265.isClosedConvexBody_def`,
  `Papers.arxiv_2303_06265.isClosedConvexBody_iff`,
  `Papers.arxiv_2303_06265.IsConvexBody.isClosedConvexBody`,
  `Papers.arxiv_2303_06265.IsConvexBody.frontier_nonempty`,
  `Papers.arxiv_2303_06265.IsClosedConvexBody.closure_interior_eq`,
  `Papers.arxiv_2303_06265.IsClosedConvexBody.frontier_eq_diff_interior`,
  `Papers.arxiv_2303_06265.IsConvexHypersurface`,
  `Papers.arxiv_2303_06265.isConvexHypersurface_def`,
  `Papers.arxiv_2303_06265.isConvexHypersurface_iff`,
  `Papers.arxiv_2303_06265.HasC11LocGraph`,
  `Papers.arxiv_2303_06265.hasC11LocGraph_def`,
  `Papers.arxiv_2303_06265.hasC11LocGraph_iff`,
  `Papers.arxiv_2303_06265.HasC11LocGraph.vadd`,
  `Papers.arxiv_2303_06265.HasC11LocGraph.image_add_left`,
  `Papers.arxiv_2303_06265.HasC11LocGraph.smul_of_pos`.
- **Inner parallel body and rolling-ball union**:
  `Papers.arxiv_2303_06265.innerParallelBody`,
  `Papers.arxiv_2303_06265.innerParallelBody_def`,
  `Papers.arxiv_2303_06265.mem_innerParallelBody_iff`,
  `Papers.arxiv_2303_06265.innerParallelBody_subset`,
  `Papers.arxiv_2303_06265.innerParallelBody_antitone`,
  `Papers.arxiv_2303_06265.isClosed_innerParallelBody`,
  `Papers.arxiv_2303_06265.ballUnionBody`,
  `Papers.arxiv_2303_06265.ballUnionBody_def`,
  `Papers.arxiv_2303_06265.mem_ballUnionBody_iff`,
  `Papers.arxiv_2303_06265.ballUnionBody_subset`,
  `Papers.arxiv_2303_06265.closedBall_subset_ballUnionBody`,
  `Papers.arxiv_2303_06265.mem_innerParallelBody_iff_closedBall_subset`,
  `Papers.arxiv_2303_06265.ballUnionBody_eq_biUnion_innerParallelBody`.
- **Second-order Taylor expansion, lines, essential coercivity, epigraphs, and convex envelopes**:
  `Papers.arxiv_2303_06265.HasSecondOrderTaylorAt`,
  `Papers.arxiv_2303_06265.hasSecondOrderTaylorAt_def`,
  `Papers.arxiv_2303_06265.hasSecondOrderTaylorAt_iff`,
  `Papers.arxiv_2303_06265.hasSecondOrderTaylorAt_iff_isLittleO`,
  `Papers.arxiv_2303_06265.inner_toEuclideanLin_eq_dotProduct`,
  `Papers.arxiv_2303_06265.ContainsLine`,
  `Papers.arxiv_2303_06265.containsLine_def`,
  `Papers.arxiv_2303_06265.containsLine_iff`,
  `Papers.arxiv_2303_06265.containsLine_iff_exists_isometry`,
  `Papers.arxiv_2303_06265.IsEssentiallyCoercive`,
  `Papers.arxiv_2303_06265.isEssentiallyCoercive_def`,
  `Papers.arxiv_2303_06265.isEssentiallyCoercive_iff`,
  `Papers.arxiv_2303_06265.tendsto_cocompact_iff_norm_atTop`,
  `Papers.arxiv_2303_06265.isEssentiallyCoercive_iff_forall_exists`,
  `Papers.arxiv_2303_06265.epigraphOn`,
  `Papers.arxiv_2303_06265.epigraphOn_def`,
  `Papers.arxiv_2303_06265.mem_epigraphOn_iff`,
  `Papers.arxiv_2303_06265.graphOn`,
  `Papers.arxiv_2303_06265.graphOn_def`,
  `Papers.arxiv_2303_06265.mem_graphOn_iff`,
  `Papers.arxiv_2303_06265.graphOn_subset_epigraphOn`,
  `Papers.arxiv_2303_06265.convex_epigraphOn`,
  `Papers.arxiv_2303_06265.isClosed_epigraphOn_univ`,
  `Papers.arxiv_2303_06265.isClosed_graphOn_univ`,
  `Papers.arxiv_2303_06265.isClosedConvexBody_epigraphOn_univ`,
  `Papers.arxiv_2303_06265.convexEnvelope`,
  `Papers.arxiv_2303_06265.convexEnvelope_def`,
  `Papers.arxiv_2303_06265.convexEnvelope_le`,
  `Papers.arxiv_2303_06265.convexEnvelope_le_of_bddBelow`,
  `Papers.arxiv_2303_06265.le_convexEnvelope`,
  `Papers.arxiv_2303_06265.convexOn_convexEnvelope_of_exists_minorant`,
  `Papers.arxiv_2303_06265.convexOn_convexEnvelope`,
  `Papers.arxiv_2303_06265.convexEnvelope_eq_self_of_convexOn`,
  `Papers.arxiv_2303_06265.convexEnvelope_mono`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`):
- Equation `\eqref{eq3}` (Section 1): `Papers.arxiv_2303_06265.HasSecondOrderTaylorAt`,
  `Papers.arxiv_2303_06265.hasSecondOrderTaylorAt_iff_isLittleO`,
  `Papers.arxiv_2303_06265.inner_toEuclideanLin_eq_dotProduct`.
- Section 1 definitions: `Convex.IsConvexBody` (reused from
  `PaperLib.Geometry.Convex.DifferenceBody`), `Papers.arxiv_2303_06265.IsClosedConvexBody`,
  `Papers.arxiv_2303_06265.IsConvexHypersurface`, `Papers.arxiv_2303_06265.HasC11LocGraph`,
  `Papers.arxiv_2303_06265.ContainsLine`,
  `Papers.arxiv_2303_06265.containsLine_iff_exists_isometry`,
  `Papers.arxiv_2303_06265.IsEssentiallyCoercive`,
  `Papers.arxiv_2303_06265.tendsto_cocompact_iff_norm_atTop`.
- Section 2 (`\eqref{eq14}`, `\eqref{eq15}`): `Papers.arxiv_2303_06265.IsC11On`,
  `Papers.arxiv_2303_06265.IsC11LocOn`,
  `Papers.arxiv_2303_06265.abs_sub_sub_fderiv_le_of_isC11On`,
  `Papers.arxiv_2303_06265.isBigO_taylorRemainder_of_isC11LocOn`,
  `Papers.arxiv_2303_06265.isC11On_univ_of_eq_outside_closedBall`.
- Section 2 (`\eqref{eq17}`, Lemma `\label{T15}`): `Optimization.metricProj`,
  `Papers.arxiv_2303_06265.dist_metricProj_eq_infDist`,
  `Papers.arxiv_2303_06265.metricProj_mem_frontier_of_notMem`,
  `Papers.arxiv_2303_06265.lipschitzWith_one_metricProj`,
  `Papers.arxiv_2303_06265.norm_metricProj_sub_le`.
- Section 2–3 (`\eqref{eq1}`): `Papers.arxiv_2303_06265.epigraphOn`,
  `Papers.arxiv_2303_06265.graphOn`, `Papers.arxiv_2303_06265.innerParallelBody`,
  `Papers.arxiv_2303_06265.ballUnionBody`,
  `Papers.arxiv_2303_06265.mem_innerParallelBody_iff_closedBall_subset`.
- Section 7: `Papers.arxiv_2303_06265.convexEnvelope`,
  `Papers.arxiv_2303_06265.convexEnvelope_le`, `Papers.arxiv_2303_06265.le_convexEnvelope`,
  `Papers.arxiv_2303_06265.convexOn_convexEnvelope`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Convex Filter Metric Set Topology
open Optimization (metricProj)
open scoped Asymptotics InnerProductSpace Matrix NNReal Pointwise

/-! ### 1. $C^{1,1}$ and $C^{1,1}_{\mathrm{loc}}$ Regularity -/

section C11Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function `f` on a real normed space is of class $C^{1,1}$ on a set `U` if `U` is
open, `f` is continuously differentiable on `U`, and `fderiv ℝ f` is globally Lipschitz on `U`. -/
@[expose] def IsC11On (U : Set E) (f : E → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 f U ∧ ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ f) U

theorem isC11On_def (U : Set E) (f : E → ℝ) :
    IsC11On U f =
      (IsOpen U ∧ ContDiffOn ℝ 1 f U ∧ ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ f) U) := rfl
theorem isC11On_iff {U : Set E} {f : E → ℝ} :
    IsC11On U f ↔
      IsOpen U ∧ ContDiffOn ℝ 1 f U ∧ ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ f) U := Iff.rfl
theorem IsC11On.isOpen {U : Set E} {f : E → ℝ} (hf : IsC11On U f) : IsOpen U := hf.1
theorem IsC11On.contDiffOn {U : Set E} {f : E → ℝ} (hf : IsC11On U f) :
    ContDiffOn ℝ 1 f U := hf.2.1
theorem IsC11On.differentiableOn {U : Set E} {f : E → ℝ} (hf : IsC11On U f) :
    DifferentiableOn ℝ f U := hf.contDiffOn.differentiableOn one_ne_zero
theorem IsC11On.differentiableAt {U : Set E} {f : E → ℝ} (hf : IsC11On U f)
    {x : E} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  hf.differentiableOn.differentiableAt (hf.isOpen.mem_nhds hx)
theorem IsC11On.continuousOn {U : Set E} {f : E → ℝ} (hf : IsC11On U f) :
    ContinuousOn f U := hf.contDiffOn.continuousOn
theorem IsC11On.exists_lipschitzOnWith {U : Set E} {f : E → ℝ} (hf : IsC11On U f) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ f) U := hf.2.2

/-- A real-valued function `f` on a real normed space is of class $C^{1,1}_{\mathrm{loc}}$ on `U`
if `U` is open, `f` is continuously differentiable on `U`, and every point of `U` has an open ball
contained in `U` on which `fderiv ℝ f` is Lipschitz. -/
@[expose] def IsC11LocOn (U : Set E) (f : E → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 f U ∧
    ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧ ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ f) (ball x r)

theorem isC11LocOn_def (U : Set E) (f : E → ℝ) :
    IsC11LocOn U f =
      (IsOpen U ∧ ContDiffOn ℝ 1 f U ∧
        ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧ ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ f) (ball x r)) :=
  rfl
theorem isC11LocOn_iff {U : Set E} {f : E → ℝ} :
    IsC11LocOn U f ↔
      IsOpen U ∧ ContDiffOn ℝ 1 f U ∧
        ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧ ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ f) (ball x r) :=
  Iff.rfl
theorem IsC11LocOn.isOpen {U : Set E} {f : E → ℝ} (hf : IsC11LocOn U f) : IsOpen U := hf.1
theorem IsC11LocOn.contDiffOn {U : Set E} {f : E → ℝ} (hf : IsC11LocOn U f) :
    ContDiffOn ℝ 1 f U := hf.2.1
theorem IsC11LocOn.differentiableOn {U : Set E} {f : E → ℝ} (hf : IsC11LocOn U f) :
    DifferentiableOn ℝ f U := hf.contDiffOn.differentiableOn one_ne_zero
theorem IsC11LocOn.differentiableAt {U : Set E} {f : E → ℝ} (hf : IsC11LocOn U f)
    {x : E} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  hf.differentiableOn.differentiableAt (hf.isOpen.mem_nhds hx)
theorem IsC11LocOn.continuousOn {U : Set E} {f : E → ℝ} (hf : IsC11LocOn U f) :
    ContinuousOn f U := hf.contDiffOn.continuousOn

/-- Equivalence between `Papers.arxiv_2303_06265.IsC11LocOn` and Mathlib's `LocallyLipschitzOn`
for `fderiv ℝ f`. -/
theorem isC11LocOn_iff_locallyLipschitzOn {U : Set E} {f : E → ℝ} :
    IsC11LocOn U f ↔ IsOpen U ∧ ContDiffOn ℝ 1 f U ∧ LocallyLipschitzOn U (fderiv ℝ f) := by
  constructor
  · rintro ⟨hU, hc, hloc⟩
    refine ⟨hU, hc, fun x hx ↦ ?_⟩
    rcases hloc x hx with ⟨r, hr, _, L, hL⟩
    exact ⟨L, ball x r, nhdsWithin_le_nhds (ball_mem_nhds x hr), hL⟩
  · rintro ⟨hU, hc, hloc⟩
    refine ⟨hU, hc, fun x hx ↦ ?_⟩
    rcases hloc hx with ⟨L, t, ht, hL⟩
    rw [hU.nhdsWithin_eq hx] at ht
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht (hU.mem_nhds hx))
    exact ⟨r, hr, hsub.trans Set.inter_subset_right, L, hL.mono (hsub.trans Set.inter_subset_left)⟩

/-- If `f` is locally $C^{1,1}$ on `U`, then `fderiv ℝ f` is locally Lipschitz on `U`. -/
theorem IsC11LocOn.locallyLipschitzOn_fderiv {U : Set E} {f : E → ℝ} (hf : IsC11LocOn U f) :
    LocallyLipschitzOn U (fderiv ℝ f) :=
  (isC11LocOn_iff_locallyLipschitzOn.mp hf).2.2

/-- Every $C^{1,1}$ function on `U` is $C^{1,1}_{\mathrm{loc}}$ on `U`. -/
theorem IsC11On.isC11LocOn {U : Set E} {f : E → ℝ} (hf : IsC11On U f) : IsC11LocOn U f := by
  rcases hf with ⟨hU, hc, L, hL⟩
  refine ⟨hU, hc, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨r, hr, hsub, L, hL.mono hsub⟩

/-- Restriction of a $C^{1,1}$ function to an open subset remains $C^{1,1}$. -/
theorem IsC11On.mono {U V : Set E} {f : E → ℝ} (hf : IsC11On U f) (hV : IsOpen V)
    (hsub : V ⊆ U) : IsC11On V f := by
  rcases hf with ⟨_, hc, L, hL⟩
  exact ⟨hV, hc.mono hsub, L, hL.mono hsub⟩

/-- Restriction of a $C^{1,1}_{\mathrm{loc}}$ function to an open subset remains
$C^{1,1}_{\mathrm{loc}}$. -/
theorem IsC11LocOn.mono {U V : Set E} {f : E → ℝ} (hf : IsC11LocOn U f) (hV : IsOpen V)
    (hsub : V ⊆ U) : IsC11LocOn V f :=
  isC11LocOn_iff_locallyLipschitzOn.mpr
    ⟨hV, hf.contDiffOn.mono hsub, hf.locallyLipschitzOn_fderiv.mono hsub⟩

/-- Congruence of `Papers.arxiv_2303_06265.IsC11On` under equality on the open domain `U`. -/
theorem IsC11On.congr {U : Set E} {f g : E → ℝ} (hf : IsC11On U f) (hfg : Set.EqOn f g U) :
    IsC11On U g := by
  rcases hf with ⟨hU, hc, L, hL⟩
  have hfd : Set.EqOn (fderiv ℝ f) (fderiv ℝ g) U := fun x hx ↦
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg)
  refine ⟨hU, hc.congr hfg.symm, L, fun x hx y hy ↦ ?_⟩
  rw [← hfd hx, ← hfd hy]
  exact hL hx hy

/-- Congruence of `Papers.arxiv_2303_06265.IsC11LocOn` under equality on the open domain `U`. -/
theorem IsC11LocOn.congr {U : Set E} {f g : E → ℝ} (hf : IsC11LocOn U f) (hfg : Set.EqOn f g U) :
    IsC11LocOn U g := by
  rcases hf with ⟨hU, hc, hloc⟩
  have hfd : Set.EqOn (fderiv ℝ f) (fderiv ℝ g) U := fun x hx ↦
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg)
  refine ⟨hU, hc.congr hfg.symm, fun x hx ↦ ?_⟩
  rcases hloc x hx with ⟨r, hr, hsub, L, hL⟩
  refine ⟨r, hr, hsub, L, fun u hu v hv ↦ ?_⟩
  rw [← hfd (hsub hu), ← hfd (hsub hv)]
  exact hL hu hv

/-- A function that is $C^{1,1}$ on an open neighborhood of every point of an open set `U` is
$C^{1,1}_{\mathrm{loc}}$ on `U`. -/
theorem isC11LocOn_of_forall_exists_isC11On {U : Set E} {f : E → ℝ} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ V ⊆ U ∧ IsC11On V f) : IsC11LocOn U f := by
  refine ⟨hU, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases h x hx with ⟨V, hxV, _, hV⟩
    exact (hV.contDiffOn.contDiffAt (hV.isOpen.mem_nhds hxV)).contDiffWithinAt
  · rcases h x hx with ⟨V, hxV, hVU, hV⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV.isOpen x hxV
    rcases hV.exists_lipschitzOnWith with ⟨L, hL⟩
    exact ⟨r, hr, hsub.trans hVU, L, hL.mono hsub⟩

/-- A $C^{1,1}_{\mathrm{loc}}$ function on `U` is globally $C^{1,1}$ on any open subset `V` whose
closure is compact and contained in `U`. -/
theorem IsC11LocOn.isC11On_of_compact_closure {U V : Set E} {f : E → ℝ} (hf : IsC11LocOn U f)
    (hV : IsOpen V) (hK : IsCompact (closure V)) (hsub : closure V ⊆ U) : IsC11On V f := by
  obtain ⟨L, hL⟩ := (hf.locallyLipschitzOn_fderiv.mono hsub).exists_lipschitzOnWith_of_compact hK
  exact ⟨hV, hf.contDiffOn.mono (subset_closure.trans hsub), L, hL.mono subset_closure⟩

/-- In a proper real normed space, a $C^{1,1}_{\mathrm{loc}}$ function on `ball 0 R` is globally
$C^{1,1}$ on `ball 0 r` for every `r < R`. -/
theorem IsC11LocOn.isC11On_ball [ProperSpace E] {r R : ℝ} {f : E → ℝ} (hrR : r < R)
    (hf : IsC11LocOn (ball (0 : E) R) f) : IsC11On (ball (0 : E) r) f :=
  hf.isC11On_of_compact_closure isOpen_ball
    ((isCompact_closedBall (0 : E) r).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hrR))

/-- First-order Taylor remainder bound for functions with Lipschitz Fréchet derivative on an open
convex set `U`: for all `x, y ∈ U`, `|f y - f x - fderiv ℝ f x (y - x)| ≤ L * ‖y - x‖ ^ 2`. -/
theorem abs_sub_sub_fderiv_le_of_isC11On {U : Set E} {f : E → ℝ} {L : ℝ≥0}
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hf : DifferentiableOn ℝ f U)
    (hL : LipschitzOnWith L (fderiv ℝ f) U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    have hEq : γ t = (1 - t) • x + t • y := by dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hEq]
    exact hU_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (y - x)) t := fun t ht ↦
    ((hf.differentiableAt (hU_open.mem_nhds (hγ_mem t ht))).hasFDerivAt).comp_hasDerivAt t
      (by simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f ∘ γ)
    (fun t ↦ fderiv ℝ f (γ t) (y - x)) zero_lt_one
    (fun t ht ↦ (hcomp_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hcomp_deriv t (Ioo_subset_Icc_self ht))
  have hfyx : f y - f x = fderiv ℝ f (γ c) (y - x) := by
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = y := by simp [γ]
    simpa [Function.comp_apply, hγ0, hγ1] using hslope.symm
  have hdist_fd : ‖fderiv ℝ f (γ c) - fderiv ℝ f x‖ ≤ (L : ℝ) * ‖γ c - x‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul (γ c) (hγ_mem c (Ioo_subset_Icc_self hc)) x hx
  have hγ_sub : ‖γ c - x‖ = c * ‖y - x‖ := by
    simp [γ, norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
  calc
    |f y - f x - fderiv ℝ f x (y - x)|
      = ‖(fderiv ℝ f (γ c) - fderiv ℝ f x) (y - x)‖ := by
        rw [hfyx, Real.norm_eq_abs]; rfl
    _ ≤ ‖fderiv ℝ f (γ c) - fderiv ℝ f x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((L : ℝ) * ‖γ c - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right hdist_fd (norm_nonneg _)
    _ = (L : ℝ) * c * ‖y - x‖ ^ 2 := by rw [hγ_sub]; ring
    _ ≤ (L : ℝ) * 1 * ‖y - x‖ ^ 2 := by gcongr; exact hc.2.le
    _ = (L : ℝ) * ‖y - x‖ ^ 2 := by ring

/-- Asymptotic quadratic Taylor remainder estimate for a $C^{1,1}_{\mathrm{loc}}$ function at any
point `x ∈ U`: `f y - f x - fderiv ℝ f x (y - x) = O(‖y - x‖ ^ 2)` as `y → x`. -/
theorem isBigO_taylorRemainder_of_isC11LocOn {U : Set E} {f : E → ℝ} {x : E}
    (hf : IsC11LocOn U f) (hx : x ∈ U) :
    (fun y ↦ f y - f x - fderiv ℝ f x (y - x)) =O[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
  rcases hf.2.2 x hx with ⟨r, hr, hsub, L, hL⟩
  refine Asymptotics.IsBigO.of_bound (L : ℝ) ?_
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hbound := abs_sub_sub_fderiv_le_of_isC11On (convex_ball x r) isOpen_ball
    (hf.differentiableOn.mono hsub) hL (mem_ball_self hr) hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖)] using hbound

/-- In a proper real normed space, if `H` is $C^{1,1}_{\mathrm{loc}}$ everywhere and coincides
outside a closed ball with a globally $C^{1,1}$ function `q`, then `H` is globally $C^{1,1}$. -/
theorem isC11On_univ_of_eq_outside_closedBall [ProperSpace E] {H q : E → ℝ} {R : ℝ}
    (hH : IsC11LocOn Set.univ H) (hq : IsC11On Set.univ q)
    (heq : ∀ x : E, R < ‖x‖ → H x = q x) : IsC11On Set.univ H := by
  have hfd_eq : ∀ x : E, R < ‖x‖ → fderiv ℝ H x = fderiv ℝ q x := fun x hx ↦
    Filter.EventuallyEq.fderiv_eq <| Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) heq
  let R' : ℝ := max R 0 + 1
  have hRR' : R < R' := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hloc_ball : LocallyLipschitzOn (closedBall (0 : E) R') (fderiv ℝ H) :=
    hH.locallyLipschitzOn_fderiv.mono (Set.subset_univ _)
  obtain ⟨L₁, hL₁⟩ := hloc_ball.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R')
  obtain ⟨L₂, hL₂⟩ := hq.exists_lipschitzOnWith
  have hcross : ∀ x y : E, ‖x‖ ≤ R → R' < ‖y‖ →
      dist (fderiv ℝ H x) (fderiv ℝ H y) ≤ (max L₁ L₂ : ℝ≥0) * dist x y := by
    intro x y hx hy
    let φ : ℝ → ℝ := fun t ↦ ‖x + t • (y - x)‖
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one (f := φ) (by fun_prop)
      ⟨by simpa [φ] using hx.trans hRR'.le, by simpa [φ] using hy.le⟩
    let z : E := x + t • (y - x)
    have h1 : dist (fderiv ℝ H x) (fderiv ℝ H z) ≤ (L₁ : ℝ) * dist x z :=
      hL₁.dist_le_mul x (mem_closedBall_zero_iff.mpr (hx.trans hRR'.le))
        z (mem_closedBall_zero_iff.mpr hφt.le)
    have hz_norm : ‖z‖ = R' := hφt
    have h2 : dist (fderiv ℝ H z) (fderiv ℝ H y) ≤ (L₂ : ℝ) * dist z y := by
      rw [hfd_eq z (hz_norm.symm ▸ hRR'), hfd_eq y (hRR'.trans hy)]
      exact hL₂.dist_le_mul z (mem_univ z) y (mem_univ y)
    have hdist_add : dist x z + dist z y = dist x y := by
      have hxz : dist x z = t * ‖y - x‖ := by
        rw [dist_eq_norm, show x - z = -(t • (y - x)) by simp [z], norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hzy : dist z y = (1 - t) * ‖y - x‖ := by
        have hsub : z - y = -((1 - t) • (y - x)) := by dsimp [z]; rw [sub_smul, one_smul]; abel
        rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2)]
      rw [hxz, hzy, dist_comm, dist_eq_norm]; ring
    calc
      dist (fderiv ℝ H x) (fderiv ℝ H y)
        ≤ dist (fderiv ℝ H x) (fderiv ℝ H z) + dist (fderiv ℝ H z) (fderiv ℝ H y) :=
          dist_triangle _ _ _
      _ ≤ (L₁ : ℝ) * dist x z + (L₂ : ℝ) * dist z y := add_le_add h1 h2
      _ ≤ ((max L₁ L₂ : ℝ≥0) : ℝ) * dist x z + ((max L₁ L₂ : ℝ≥0) : ℝ) * dist z y := by
          gcongr
          · exact_mod_cast le_max_left L₁ L₂
          · exact_mod_cast le_max_right L₁ L₂
      _ = ((max L₁ L₂ : ℝ≥0) : ℝ) * (dist x z + dist z y) := by ring
      _ = ((max L₁ L₂ : ℝ≥0) : ℝ) * dist x y := by rw [hdist_add]
  refine ⟨isOpen_univ, hH.contDiffOn, max L₁ L₂, ?_⟩
  rw [lipschitzOnWith_univ]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hx : ‖x‖ ≤ R' <;> by_cases hy : ‖y‖ ≤ R'
  · refine (hL₁.dist_le_mul x (mem_closedBall_zero_iff.mpr hx) y
      (mem_closedBall_zero_iff.mpr hy)).trans ?_
    gcongr; exact_mod_cast le_max_left L₁ L₂
  · push Not at hy
    by_cases hxR : ‖x‖ ≤ R
    · exact hcross x y hxR hy
    · push Not at hxR
      rw [hfd_eq x hxR, hfd_eq y (hRR'.trans hy)]
      refine (hL₂.dist_le_mul x (mem_univ x) y (mem_univ y)).trans ?_
      gcongr; exact_mod_cast le_max_right L₁ L₂
  · push Not at hx
    by_cases hyR : ‖y‖ ≤ R
    · rw [dist_comm (fderiv ℝ H x), dist_comm x]; exact hcross y x hyR hx
    · push Not at hyR
      rw [hfd_eq x (hRR'.trans hx), hfd_eq y hyR]
      refine (hL₂.dist_le_mul x (mem_univ x) y (mem_univ y)).trans ?_
      gcongr; exact_mod_cast le_max_right L₁ L₂
  · push Not at hx hy
    rw [hfd_eq x (hRR'.trans hx), hfd_eq y (hRR'.trans hy)]
    refine (hL₂.dist_le_mul x (mem_univ x) y (mem_univ y)).trans ?_
    gcongr; exact_mod_cast le_max_right L₁ L₂

end C11Regularity

/-! ### 2. Metric Projection onto Closed Convex Sets and Lemma `T15` -/

section MetricProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every point in a real Hilbert space admits a unique nearest point in any nonempty closed convex
subset `W`. -/
theorem existsUnique_metricProj [CompleteSpace E] {W : Set E} (hWne : W.Nonempty)
    (hWcl : IsClosed W) (hWcvx : Convex ℝ W) (x : E) :
    ∃! p, p ∈ W ∧ ∀ w ∈ W, ‖x - p‖ ≤ ‖x - w‖ := by
  let p : E := Optimization.metricProj W x
  have hpW : p ∈ W := Optimization.metricProj_mem hWne hWcl hWcvx x
  have hinner : ∀ w ∈ W, ⟪x - p, w - p⟫_ℝ ≤ 0 :=
    fun _ hw ↦ Optimization.inner_sub_metricProj_le_zero hWne hWcl hWcvx x hw
  refine ⟨p, ⟨hpW, fun w hw ↦ ?_⟩, fun q ⟨hqW, hqle⟩ ↦ ?_⟩
  · have hsq : ‖x - p‖ ^ 2 ≤ ‖x - w‖ ^ 2 := by
      have hexp : ‖x - w‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, w - p⟫_ℝ + ‖w - p‖ ^ 2 := by
        rw [show x - w = (x - p) - (w - p) by abel]
        exact norm_sub_sq_real (x - p) (w - p)
      have h1 : ⟪x - p, w - p⟫_ℝ ≤ 0 := hinner w hw
      have h2 : 0 ≤ ‖w - p‖ ^ 2 := sq_nonneg _
      linarith
    simpa only [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq
  · have hqp : ‖x - q‖ ≤ ‖x - p‖ := hqle p hpW
    have hsq_qp : ‖x - q‖ ^ 2 ≤ ‖x - p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hqp 2
    have hexp : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, q - p⟫_ℝ + ‖q - p‖ ^ 2 := by
      rw [show x - q = (x - p) - (q - p) by abel]
      exact norm_sub_sq_real (x - p) (q - p)
    have h1 : ⟪x - p, q - p⟫_ℝ ≤ 0 := hinner q hqW
    have hnorm_sq : ‖q - p‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q - p)]))

/-- The metric projection minimizes distance to `x` among all points of `W`. -/
theorem norm_sub_metricProj_le [CompleteSpace E] {W : Set E} (hWne : W.Nonempty)
    (hWcl : IsClosed W) (hWcvx : Convex ℝ W) (x : E) :
    ∀ w ∈ W, ‖x - Optimization.metricProj W x‖ ≤ ‖x - w‖ := by
  intro w hw
  have hsq : ‖x - Optimization.metricProj W x‖ ^ 2 ≤ ‖x - w‖ ^ 2 := by
    have hexp : ‖x - w‖ ^ 2 = ‖x - Optimization.metricProj W x‖ ^ 2 -
        2 * ⟪x - Optimization.metricProj W x, w - Optimization.metricProj W x⟫_ℝ +
        ‖w - Optimization.metricProj W x‖ ^ 2 := by
      rw [show x - w = (x - Optimization.metricProj W x) - (w - Optimization.metricProj W x) by
        abel]
      exact norm_sub_sq_real _ _
    have h1 := Optimization.inner_sub_metricProj_le_zero hWne hWcl hWcvx x hw
    have h2 : 0 ≤ ‖w - Optimization.metricProj W x‖ ^ 2 := sq_nonneg _
    linarith
  simpa only [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq

/-- Distance from `x` to `Optimization.metricProj W x` equals `Metric.infDist x W`. -/
theorem dist_metricProj_eq_infDist [CompleteSpace E] {W : Set E} (hWne : W.Nonempty)
    (hWcl : IsClosed W) (hWcvx : Convex ℝ W) (x : E) :
    dist x (Optimization.metricProj W x) = Metric.infDist x W := by
  have : Nonempty W := hWne.to_subtype
  rw [Metric.infDist_eq_iInf]
  have hbdd : BddBelow (Set.range fun w : W ↦ dist x (w : E)) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
  refine le_antisymm ?_
    (ciInf_le hbdd ⟨Optimization.metricProj W x, Optimization.metricProj_mem hWne hWcl hWcvx x⟩)
  exact le_ciInf fun w ↦ by
    simpa only [dist_eq_norm] using norm_sub_metricProj_le hWne hWcl hWcvx x w.1 w.2

/-- Distance characterization of the metric projection onto a nonempty closed convex set `W`. -/
theorem eq_metricProj_iff_dist_eq_infDist [CompleteSpace E] {W : Set E} (hWne : W.Nonempty)
    (hWcl : IsClosed W) (hWcvx : Convex ℝ W) {x p : E} :
    p = Optimization.metricProj W x ↔ p ∈ W ∧ dist x p = Metric.infDist x W := by
  constructor
  · rintro rfl
    exact ⟨Optimization.metricProj_mem hWne hWcl hWcvx x,
      dist_metricProj_eq_infDist hWne hWcl hWcvx x⟩
  · rintro ⟨hpW, hdist⟩
    have hinf : ‖x - p‖ = ⨅ w : W, ‖x - (w : E)‖ := by
      simpa only [dist_eq_norm] using hdist.trans Metric.infDist_eq_iInf
    exact (Optimization.eq_metricProj_iff hWne hWcl hWcvx).mpr
      ⟨hpW, (norm_eq_iInf_iff_real_inner_le_zero hWcvx hpW).mp hinf⟩

/-- Any point `p ∈ W` with `dist x p ≤ Metric.infDist x W` equals
`Optimization.metricProj W x`. -/
theorem metricProj_eq_of_le_infDist [CompleteSpace E] {W : Set E} (hWne : W.Nonempty)
    (hWcl : IsClosed W) (hWcvx : Convex ℝ W) {x p : E} (hpW : p ∈ W)
    (hle : dist x p ≤ Metric.infDist x W) : Optimization.metricProj W x = p :=
  ((eq_metricProj_iff_dist_eq_infDist hWne hWcl hWcvx).mpr
    ⟨hpW, le_antisymm hle (Metric.infDist_le_dist_of_mem hpW)⟩).symm

/-- If `x ∉ W`, then its metric projection onto the closed convex set `W` lies in `frontier W`. -/
theorem metricProj_mem_frontier_of_notMem [CompleteSpace E] {W : Set E} (hWne : W.Nonempty)
    (hWcl : IsClosed W) (hWcvx : Convex ℝ W) {x : E} (hx : x ∉ W) :
    Optimization.metricProj W x ∈ frontier W := by
  have hpW : Optimization.metricProj W x ∈ W := Optimization.metricProj_mem hWne hWcl hWcvx x
  refine ⟨subset_closure hpW, fun hpInt ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hpInt)
  have hnorm_pos : 0 < ‖x - Optimization.metricProj W x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx (h ▸ hpW))
  let t : ℝ := min (1 / 2) (r / (2 * ‖x - Optimization.metricProj W x‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  let w : E := Optimization.metricProj W x + t • (x - Optimization.metricProj W x)
  have hw_ball : w ∈ ball (Optimization.metricProj W x) r := by
    rw [mem_ball, dist_eq_norm,
      show w - Optimization.metricProj W x = t • (x - Optimization.metricProj W x) by simp [w],
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    calc
      t * ‖x - Optimization.metricProj W x‖
        ≤ (r / (2 * ‖x - Optimization.metricProj W x‖)) * ‖x - Optimization.metricProj W x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
      _ = r / 2 := by field_simp [hnorm_pos.ne']
      _ < r := half_lt_self hr
  have hle := Optimization.inner_sub_metricProj_le_zero hWne hWcl hWcvx x (hball hw_ball)
  have hinner_pos : 0 < ⟪x - Optimization.metricProj W x, w - Optimization.metricProj W x⟫_ℝ := by
    rw [show w - Optimization.metricProj W x = t • (x - Optimization.metricProj W x) by simp [w],
      inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  linarith

/-- Moving from `p ∈ W` along an outward normal ray `p + t • v` (`t ≥ 0`) projects back to `p`. -/
theorem metricProj_add_smul_eq [CompleteSpace E] {W : Set E} (hWne : W.Nonempty)
    (hWcl : IsClosed W) (hWcvx : Convex ℝ W) {p v : E} {t : ℝ} (hpW : p ∈ W)
    (hv : ∀ w ∈ W, ⟪v, w - p⟫_ℝ ≤ 0) (ht : 0 ≤ t) :
    Optimization.metricProj W (p + t • v) = p := by
  symm
  refine (Optimization.eq_metricProj_iff hWne hWcl hWcvx).mpr ⟨hpW, fun w hw ↦ ?_⟩
  rw [add_sub_cancel_left, inner_smul_left]
  simp only [conj_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hv w hw)

/-- Nonexpansiveness of the metric projection onto a subset `W` in norm form. -/
theorem norm_metricProj_sub_le [CompleteSpace E] (W : Set E) (x y : E) :
    ‖Optimization.metricProj W x - Optimization.metricProj W y‖ ≤ ‖x - y‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (Optimization.lipschitzWith_one_metricProj W).dist_le_mul x y

/-- The metric projection onto a subset `W` in a real Hilbert space is $1$-Lipschitz. -/
theorem lipschitzWith_one_metricProj [CompleteSpace E] (W : Set E) :
    LipschitzWith 1 (Optimization.metricProj W) :=
  Optimization.lipschitzWith_one_metricProj W

end MetricProjection

/-! ### 3. Closed Convex Bodies, Convex Hypersurfaces, and $C^{1,1}_{\mathrm{loc}}$ Graphs -/

section ConvexHypersurfaces

section ClosedBodies

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A (possibly unbounded) closed convex body is a closed convex subset with nonempty interior. -/
@[expose] def IsClosedConvexBody (W : Set E) : Prop :=
  IsClosed W ∧ Convex ℝ W ∧ (interior W).Nonempty

theorem isClosedConvexBody_def (W : Set E) :
    IsClosedConvexBody W = (IsClosed W ∧ Convex ℝ W ∧ (interior W).Nonempty) := rfl
@[simp, grind =]
theorem isClosedConvexBody_iff {W : Set E} :
    IsClosedConvexBody W ↔ IsClosed W ∧ Convex ℝ W ∧ (interior W).Nonempty := Iff.rfl
theorem IsClosedConvexBody.isClosed {W : Set E} (hW : IsClosedConvexBody W) : IsClosed W := hW.1
theorem IsClosedConvexBody.convex {W : Set E} (hW : IsClosedConvexBody W) : Convex ℝ W := hW.2.1
theorem IsClosedConvexBody.nonempty_interior {W : Set E} (hW : IsClosedConvexBody W) :
    (interior W).Nonempty := hW.2.2
theorem IsClosedConvexBody.nonempty {W : Set E} (hW : IsClosedConvexBody W) : W.Nonempty :=
  hW.nonempty_interior.mono interior_subset

/-- Every compact convex body in a Hausdorff space is a closed convex body. -/
theorem IsConvexBody.isClosedConvexBody [T2Space E] {K : Set E} (hK : IsConvexBody K) :
    IsClosedConvexBody K := ⟨hK.isClosed, hK.convex, hK.nonempty_interior⟩

/-- Every closed convex body equals the closure of its interior. -/
theorem IsClosedConvexBody.closure_interior_eq [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {W : Set E} (hW : IsClosedConvexBody W) : closure (interior W) = W :=
  (hW.convex.closure_interior_eq_closure_of_nonempty_interior hW.nonempty_interior).trans
    hW.isClosed.closure_eq

/-- The frontier of a closed convex body equals `W \ interior W`. -/
theorem IsClosedConvexBody.frontier_eq_diff_interior {W : Set E} (hW : IsClosedConvexBody W) :
    frontier W = W \ interior W := by
  rw [frontier, hW.isClosed.closure_eq]

/-- A convex hypersurface is the boundary of a (possibly unbounded) closed convex body. -/
@[expose] def IsConvexHypersurface (S : Set E) : Prop :=
  ∃ W : Set E, IsClosedConvexBody W ∧ S = frontier W

theorem isConvexHypersurface_def (S : Set E) :
    IsConvexHypersurface S = (∃ W : Set E, IsClosedConvexBody W ∧ S = frontier W) := rfl
theorem isConvexHypersurface_iff {S : Set E} :
    IsConvexHypersurface S ↔ ∃ W : Set E, IsClosedConvexBody W ∧ S = frontier W := Iff.rfl
theorem IsClosedConvexBody.isConvexHypersurface_frontier {W : Set E}
    (hW : IsClosedConvexBody W) : IsConvexHypersurface (frontier W) := ⟨W, hW, rfl⟩

end ClosedBodies

/-- Every compact convex body in a nontrivial real normed space has nonempty frontier. -/
theorem IsConvexBody.frontier_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {K : Set E} (hK : IsConvexBody K) : (frontier K).Nonempty := by
  by_contra hfr
  rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hfr
  rcases hfr with hEmpty | hUniv
  · exact hK.nonempty.ne_empty hEmpty
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hUniv ▸ hK.isCompact.isBounded)
    have hspec := hC (((max C 0 + 1) / ‖v‖) • v) (mem_univ _)
    have hnorm : ‖((max C 0 + 1) / ‖v‖) • v‖ = max C 0 + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    linarith [le_max_left C 0]

section C11Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `S` of a real inner product space has locally $C^{1,1}$ graph representation if around
every `p ∈ S` there is a unit direction `ν` and a $C^{1,1}$ function `φ` on a ball in `(span {ν})ᗮ`
parametrizing `S` in a cylindrical box around `p`. -/
@[expose] def HasC11LocGraph (S : Set E) : Prop :=
  ∀ p ∈ S, ∃ (ν : E), ‖ν‖ = 1 ∧ ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
    ∃ (φ : (Submodule.span ℝ {ν})ᗮ → ℝ),
      IsC11On (ball 0 b) φ ∧ φ 0 = 0 ∧
      (∀ u ∈ ball 0 b, |φ u| < a) ∧
      ∀ u : (Submodule.span ℝ {ν})ᗮ, ‖u‖ < b → ∀ t ∈ Ioo (-a) a,
        p + (u : E) + t • ν ∈ S ↔ t = φ u

theorem hasC11LocGraph_def (S : Set E) :
    HasC11LocGraph S =
      (∀ p ∈ S, ∃ (ν : E), ‖ν‖ = 1 ∧ ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
        ∃ (φ : (Submodule.span ℝ {ν})ᗮ → ℝ),
          IsC11On (ball 0 b) φ ∧ φ 0 = 0 ∧
          (∀ u ∈ ball 0 b, |φ u| < a) ∧
          ∀ u : (Submodule.span ℝ {ν})ᗮ, ‖u‖ < b → ∀ t ∈ Ioo (-a) a,
            p + (u : E) + t • ν ∈ S ↔ t = φ u) := rfl
theorem hasC11LocGraph_iff {S : Set E} :
    HasC11LocGraph S ↔
      ∀ p ∈ S, ∃ (ν : E), ‖ν‖ = 1 ∧ ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
        ∃ (φ : (Submodule.span ℝ {ν})ᗮ → ℝ),
          IsC11On (ball 0 b) φ ∧ φ 0 = 0 ∧
          (∀ u ∈ ball 0 b, |φ u| < a) ∧
          ∀ u : (Submodule.span ℝ {ν})ᗮ, ‖u‖ < b → ∀ t ∈ Ioo (-a) a,
            p + (u : E) + t • ν ∈ S ↔ t = φ u := Iff.rfl

/-- `Papers.arxiv_2303_06265.HasC11LocGraph` is invariant under translation `v +ᵥ S`. -/
theorem HasC11LocGraph.vadd {S : Set E} (hS : HasC11LocGraph S) (v : E) :
    HasC11LocGraph (v +ᵥ S) := by
  rintro _ ⟨p, hp, rfl⟩
  rcases hS p hp with ⟨ν, hν, a, b, ha, hb, φ, hφ, hφ0, hφa, hgraph⟩
  refine ⟨ν, hν, a, b, ha, hb, φ, hφ, hφ0, hφa, fun u hu t ht ↦ ?_⟩
  dsimp only
  have heq : (v +ᵥ p) + (u : E) + t • ν = v +ᵥ (p + (u : E) + t • ν) := by
    simp only [vadd_eq_add, add_assoc]
  rw [heq, Set.vadd_mem_vadd_set_iff]
  exact hgraph u hu t ht

/-- `Papers.arxiv_2303_06265.HasC11LocGraph` is invariant under left translation
`(v + ·) '' S`. -/
theorem HasC11LocGraph.image_add_left {S : Set E} (hS : HasC11LocGraph S) (v : E) :
    HasC11LocGraph ((v + ·) '' S) := hS.vadd v

/-- `Papers.arxiv_2303_06265.HasC11LocGraph` is invariant under positive dilation
`c • S` (`c > 0`). -/
theorem HasC11LocGraph.smul_of_pos {S : Set E} (hS : HasC11LocGraph S) {c : ℝ} (hc : 0 < c) :
    HasC11LocGraph (c • S) := by
  rintro _ ⟨p, hp, rfl⟩
  rcases hS p hp with ⟨ν, hν, a, b, ha, hb, φ, hφ, hφ0, hφa, hgraph⟩
  let V := (Submodule.span ℝ {ν})ᗮ
  let Smap : V →L[ℝ] V := c⁻¹ • ContinuousLinearMap.id ℝ V
  let ψ : V → ℝ := fun u ↦ c * φ (Smap u)
  have hmaps : MapsTo Smap (ball (0 : V) (c * b)) (ball (0 : V) b) := fun u hu ↦ by
    rw [mem_ball_zero_iff] at hu ⊢
    change ‖c⁻¹ • u‖ < b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    calc
      c⁻¹ * ‖u‖ < c⁻¹ * (c * b) := mul_lt_mul_of_pos_left hu (inv_pos.mpr hc)
      _ = b := by field_simp [hc.ne']
  have hψ_cd : ContDiffOn ℝ 1 ψ (ball (0 : V) (c * b)) :=
    contDiffOn_const.mul (hφ.contDiffOn.comp Smap.contDiff.contDiffOn hmaps)
  have hψ_fd : ∀ u ∈ ball (0 : V) (c * b), fderiv ℝ ψ u = fderiv ℝ φ (Smap u) := fun u hu ↦ by
    have h2 : HasFDerivAt ψ (c • ((fderiv ℝ φ (Smap u)).comp Smap)) u :=
      (((hφ.differentiableAt (hmaps hu)).hasFDerivAt).comp u Smap.hasFDerivAt).const_mul c
    have hsimp : c • ((fderiv ℝ φ (Smap u)).comp Smap) = fderiv ℝ φ (Smap u) := by
      ext w; simp [Smap, smul_eq_mul, mul_inv_cancel_left₀ hc.ne']
    rw [hsimp] at h2
    exact h2.fderiv
  obtain ⟨L, hL⟩ := hφ.exists_lipschitzOnWith
  have hψ_c11 : IsC11On (ball (0 : V) (c * b)) ψ := by
    let cinv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
    refine ⟨isOpen_ball, hψ_cd, L * cinv, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
    rw [hψ_fd u₁ hu₁, hψ_fd u₂ hu₂]
    have hstep := hL.dist_le_mul (Smap u₁) (hmaps hu₁) (Smap u₂) (hmaps hu₂)
    have hSdist : dist (Smap u₁) (Smap u₂) = c⁻¹ * dist u₁ u₂ := by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖c⁻¹ • u₁ - c⁻¹ • u₂‖ = c⁻¹ * ‖u₁ - u₂‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    rw [hSdist] at hstep
    exact hstep.trans_eq (by rw [← mul_assoc]; rfl)
  refine ⟨ν, hν, c * a, c * b, mul_pos hc ha, mul_pos hc hb, ψ, hψ_c11, ?_, ?_, ?_⟩
  · simp [ψ, Smap, hφ0]
  · intro u hu
    change |c * φ (Smap u)| < c * a
    rw [abs_mul, abs_of_pos hc]
    exact mul_lt_mul_of_pos_left (hφa (Smap u) (hmaps hu)) hc
  · intro u hu t ht
    have hu' : ‖Smap u‖ < b := by
      simpa only [mem_ball_zero_iff] using hmaps (mem_ball_zero_iff.mpr hu)
    have ht' : c⁻¹ * t ∈ Ioo (-a) a := ⟨
      calc
        -a = c⁻¹ * -(c * a) := by field_simp [hc.ne']
        _ < c⁻¹ * t := mul_lt_mul_of_pos_left ht.1 (inv_pos.mpr hc),
      calc
        c⁻¹ * t < c⁻¹ * (c * a) := mul_lt_mul_of_pos_left ht.2 (inv_pos.mpr hc)
        _ = a := by field_simp [hc.ne']⟩
    have hEq : c • p + (u : E) + t • ν = c • (p + ((Smap u : V) : E) + (c⁻¹ * t) • ν) := by
      have hScoe : ((Smap u : V) : E) = c⁻¹ • (u : E) := rfl
      rw [hScoe, smul_add, smul_add, smul_smul, smul_smul,
        mul_inv_cancel₀ hc.ne', one_smul, mul_inv_cancel_left₀ hc.ne']
    rw [hEq, Set.smul_mem_smul_set_iff₀ hc.ne', hgraph (Smap u) hu' (c⁻¹ * t) ht']
    exact ⟨fun h ↦ by calc t = c * (c⁻¹ * t) := (mul_inv_cancel_left₀ hc.ne' t).symm
        _ = c * φ (Smap u) := by rw [h],
      fun h ↦ by calc c⁻¹ * t = c⁻¹ * (c * φ (Smap u)) := by rw [h]
        _ = φ (Smap u) := inv_mul_cancel_left₀ hc.ne' _⟩

end C11Graph

end ConvexHypersurfaces

/-! ### 4. Inner Parallel Body $K_r$ and Rolling-Ball Union $K(r)$ -/

section InnerParallelAndBallUnion

variable {E : Type*} [NormedAddCommGroup E]

/-- The inner parallel set `K_r = {x ∈ K | r ≤ dist(x, ∂K)}`. -/
@[expose] def innerParallelBody (K : Set E) (r : ℝ) : Set E :=
  {x ∈ K | r ≤ Metric.infDist x (frontier K)}

theorem innerParallelBody_def (K : Set E) (r : ℝ) :
    innerParallelBody K r = {x ∈ K | r ≤ Metric.infDist x (frontier K)} := rfl
@[simp, grind =]
theorem mem_innerParallelBody_iff {K : Set E} {r : ℝ} {x : E} :
    x ∈ innerParallelBody K r ↔ x ∈ K ∧ r ≤ Metric.infDist x (frontier K) := Iff.rfl
/-- The inner parallel set `innerParallelBody K r` is contained in `K`. -/
theorem innerParallelBody_subset (K : Set E) (r : ℝ) : innerParallelBody K r ⊆ K :=
  fun _ hx ↦ hx.1
/-- `innerParallelBody K` is antitone in the radius `r`. -/
theorem innerParallelBody_antitone (K : Set E) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    innerParallelBody K r₂ ⊆ innerParallelBody K r₁ :=
  fun _ hx ↦ ⟨hx.1, h.trans hx.2⟩

/-- The inner parallel set of a closed set `K` is closed. -/
theorem isClosed_innerParallelBody {K : Set E} (hK : IsClosed K) (r : ℝ) :
    IsClosed (innerParallelBody K r) :=
  hK.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt (frontier K)))

/-- The rolling-ball union `K(r) = ⋃ {closedBall x r | closedBall x r ⊆ K}`. -/
@[expose] def ballUnionBody (K : Set E) (r : ℝ) : Set E :=
  ⋃ (x : E) (_ : closedBall x r ⊆ K), closedBall x r

theorem ballUnionBody_def (K : Set E) (r : ℝ) :
    ballUnionBody K r = ⋃ (x : E) (_ : closedBall x r ⊆ K), closedBall x r := rfl
@[simp, grind =]
theorem mem_ballUnionBody_iff {K : Set E} {r : ℝ} {y : E} :
    y ∈ ballUnionBody K r ↔ ∃ x : E, closedBall x r ⊆ K ∧ y ∈ closedBall x r := by
  simp [ballUnionBody]
/-- The rolling-ball union `ballUnionBody K r` is contained in `K`. -/
theorem ballUnionBody_subset (K : Set E) (r : ℝ) : ballUnionBody K r ⊆ K := by
  intro y hy
  rcases mem_ballUnionBody_iff.mp hy with ⟨_, hsub, hyx⟩
  exact hsub hyx
/-- Every closed ball of radius `r` contained in `K` is contained in `ballUnionBody K r`. -/
theorem closedBall_subset_ballUnionBody {K : Set E} {x : E} {r : ℝ}
    (hsub : closedBall x r ⊆ K) : closedBall x r ⊆ ballUnionBody K r :=
  fun _ hy ↦ mem_ballUnionBody_iff.mpr ⟨x, hsub, hy⟩

/-- For a closed convex body `K` in a real normed space with nonempty frontier and `r > 0`, a point
`x` belongs to the inner parallel body `K_r` if and only if `closedBall x r ⊆ K`. -/
theorem mem_innerParallelBody_iff_closedBall_subset [NormedSpace ℝ E] {K : Set E}
    (hK : IsClosedConvexBody K) (hfr : (frontier K).Nonempty) {r : ℝ} (hr : 0 < r) {x : E} :
    x ∈ innerParallelBody K r ↔ closedBall x r ⊆ K := by
  constructor
  · rintro ⟨hxK, hrdist⟩
    have hdisj : Disjoint (ball x r) (frontier K) :=
      Set.disjoint_left.mpr fun z hz hzf ↦
        not_lt_of_ge (hrdist.trans (Metric.infDist_le_dist_of_mem hzf))
          (by simpa only [dist_comm] using mem_ball.mp hz)
    have hcover : ball x r ⊆ interior K ∪ (closure K)ᶜ := fun z hz ↦ by
      by_cases hzc : z ∈ closure K
      · left; by_contra hzi; exact Set.disjoint_left.mp hdisj hz ⟨hzc, hzi⟩
      · exact Or.inr hzc
    have hx_int : x ∈ interior K :=
      (hcover (mem_ball_self hr)).resolve_right (by simpa using subset_closure hxK)
    have hball_int : ball x r ⊆ interior K :=
      (convex_ball x r).isPreconnected.subset_left_of_subset_union isOpen_interior
        isClosed_closure.isOpen_compl
        (Set.disjoint_left.mpr fun _ hzi hzc ↦ hzc (subset_closure (interior_subset hzi)))
        hcover ⟨x, mem_ball_self hr, hx_int⟩
    rw [← closure_ball x hr.ne']
    exact hK.isClosed.closure_subset_iff.mpr (hball_int.trans interior_subset)
  · intro hsub
    refine ⟨hsub (mem_closedBall_self hr.le), (Metric.le_infDist hfr).mpr fun y hy ↦ ?_⟩
    have hball_int : ball x r ⊆ interior K :=
      interior_maximal (ball_subset_closedBall.trans hsub) isOpen_ball
    have hy_not_ball : y ∉ ball x r := fun hyb ↦ hy.2 (hball_int hyb)
    rw [mem_ball, dist_comm, not_lt] at hy_not_ball
    exact hy_not_ball

/-- For a closed convex body `K` with nonempty frontier and `r > 0`, the rolling-ball union `K(r)`
is the union of closed balls of radius `r` centered at points of the inner parallel body `K_r`. -/
theorem ballUnionBody_eq_biUnion_innerParallelBody [NormedSpace ℝ E] {K : Set E}
    (hK : IsClosedConvexBody K) (hfr : (frontier K).Nonempty) {r : ℝ} (hr : 0 < r) :
    ballUnionBody K r = ⋃ x ∈ innerParallelBody K r, closedBall x r := by
  ext y
  simp [mem_innerParallelBody_iff_closedBall_subset hK hfr hr]

end InnerParallelAndBallUnion

/-! ### 5. Second-Order Taylor Expansion, Lines, Coercivity, Epigraphs, and Convex Envelopes -/

section SecondOrderTaylor

/-- Second-order Taylor expansion in the Alexandrov sense: `f` is differentiable at `x`, `H` is
symmetric, and the quadratic Taylor remainder divided by `‖y - x‖ ^ 2` tends to `0` as `y → x`
with `y ≠ x`. -/
@[expose] def HasSecondOrderTaylorAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ H.IsSymm ∧
    Tendsto
      (fun y ↦ (f y - f x - fderiv ℝ f x (y - x) -
        (1 / 2 : ℝ) * ⟪H.toEuclideanLin (y - x), y - x⟫_ℝ) / ‖y - x‖ ^ 2)
      (𝓝[≠] x) (𝓝 0)

theorem hasSecondOrderTaylorAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) :
    HasSecondOrderTaylorAt f x H =
      (DifferentiableAt ℝ f x ∧ H.IsSymm ∧
        Tendsto
          (fun y ↦ (f y - f x - fderiv ℝ f x (y - x) -
            (1 / 2 : ℝ) * ⟪H.toEuclideanLin (y - x), y - x⟫_ℝ) / ‖y - x‖ ^ 2)
          (𝓝[≠] x) (𝓝 0)) := rfl
theorem hasSecondOrderTaylorAt_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} :
    HasSecondOrderTaylorAt f x H ↔
      DifferentiableAt ℝ f x ∧ H.IsSymm ∧
        Tendsto
          (fun y ↦ (f y - f x - fderiv ℝ f x (y - x) -
            (1 / 2 : ℝ) * ⟪H.toEuclideanLin (y - x), y - x⟫_ℝ) / ‖y - x‖ ^ 2)
          (𝓝[≠] x) (𝓝 0) := Iff.rfl
theorem HasSecondOrderTaylorAt.differentiableAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    (hf : HasSecondOrderTaylorAt f x H) : DifferentiableAt ℝ f x := hf.1
theorem HasSecondOrderTaylorAt.isSymm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    (hf : HasSecondOrderTaylorAt f x H) : H.IsSymm := hf.2.1

/-- Equivalence between `Papers.arxiv_2303_06265.HasSecondOrderTaylorAt` and the little-`o`
formulation at `𝓝 x`. -/
theorem hasSecondOrderTaylorAt_iff_isLittleO {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} :
    HasSecondOrderTaylorAt f x H ↔
      DifferentiableAt ℝ f x ∧ H.IsSymm ∧
        (fun y ↦ f y - f x - fderiv ℝ f x (y - x) -
          (1 / 2 : ℝ) * ⟪H.toEuclideanLin (y - x), y - x⟫_ℝ) =o[𝓝 x]
          (fun y ↦ ‖y - x‖ ^ 2) := by
  let R : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) * ⟪H.toEuclideanLin (y - x), y - x⟫_ℝ
  have hRx : R x = 0 := by simp [R]
  have hzero : ∀ y : EuclideanSpace ℝ (Fin n), ‖y - x‖ ^ 2 = 0 → R y = 0 := fun y hy ↦ by
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy)), hRx]
  have hiff : Tendsto (fun y ↦ R y / ‖y - x‖ ^ 2) (𝓝[≠] x) (𝓝 0) ↔
      R =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
    rw [← Asymptotics.isLittleO_iff_tendsto hzero]
    refine ⟨fun h ↦ ?_, fun h ↦ h.mono nhdsWithin_le_nhds⟩
    rw [Asymptotics.isLittleO_iff] at h ⊢
    intro c hc
    filter_upwards [eventually_nhdsWithin_iff.mp (h hc)] with y hy
    by_cases hyx : y = x
    · subst hyx; simp [hRx]
    · exact hy hyx
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ hiff

/-- Inner product representation of `H.toEuclideanLin` as the Euclidean dot product
`v.ofLp ⬝ᵥ H.mulVec u.ofLp`. -/
theorem inner_toEuclideanLin_eq_dotProduct {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪H.toEuclideanLin u, v⟫_ℝ = v.ofLp ⬝ᵥ H.mulVec u.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rfl

end SecondOrderTaylor

section Lines

/-- A subset `S` of a real vector space contains a line if there exist `x₀` and `v ≠ 0` such that
`x₀ + t • v ∈ S` for every `t ∈ ℝ`. -/
@[expose] def ContainsLine {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ x₀ v : E, v ≠ 0 ∧ ∀ t : ℝ, x₀ + t • v ∈ S

theorem containsLine_def {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    ContainsLine S = (∃ x₀ v : E, v ≠ 0 ∧ ∀ t : ℝ, x₀ + t • v ∈ S) := rfl
theorem containsLine_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} :
    ContainsLine S ↔ ∃ x₀ v : E, v ≠ 0 ∧ ∀ t : ℝ, x₀ + t • v ∈ S := Iff.rfl

/-- In any real inner product space, a set contains an affine line if and only if it contains the
image of an isometric embedding of `ℝ`. -/
theorem containsLine_iff_exists_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} :
    ContainsLine S ↔ ∃ f : ℝ → E, Isometry f ∧ Set.range f ⊆ S := by
  constructor
  · rintro ⟨x₀, v, hv, hmem⟩
    let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    refine ⟨fun t ↦ x₀ + t • u, isometry_iff_dist_eq.mpr fun t₁ t₂ ↦ ?_, ?_⟩
    · rw [dist_eq_norm, show x₀ + t₁ • u - (x₀ + t₂ • u) = (t₁ - t₂) • u by
        rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, hu, mul_one, Real.dist_eq]
    · rintro _ ⟨t, rfl⟩
      simpa only [u, smul_smul] using hmem (t * ‖v‖⁻¹)
  · rintro ⟨f, hf, hrange⟩
    let x₀ : E := f 0
    let v : E := f 1 - f 0
    have hv_norm : ‖v‖ = 1 := by
      simpa only [v, dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_one] using hf.dist_eq 1 0
    refine ⟨x₀, v, fun h ↦ by simp [h] at hv_norm, fun t ↦ ?_⟩
    suffices hft : f t = x₀ + t • v by rw [← hft]; exact hrange (mem_range_self t)
    let w : E := f t - x₀
    have hw_sq : ‖w‖ ^ 2 = t ^ 2 := by
      have hnorm : ‖w‖ = |t| := by
        simpa only [w, x₀, dist_eq_norm, sub_zero, Real.norm_eq_abs] using hf.dist_eq t 0
      rw [hnorm, sq_abs]
    have hwv_sq : ‖w - v‖ ^ 2 = (t - 1) ^ 2 := by
      have hsub : w - v = f t - f 1 := by simp [w, v, x₀]
      have hnorm : ‖w - v‖ = |t - 1| := by
        simpa only [hsub, dist_eq_norm, Real.norm_eq_abs] using hf.dist_eq t 1
      rw [hnorm, sq_abs]
    have hinner : ⟪w, v⟫_ℝ = t := by
      have hexp : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real w v
      rw [hwv_sq, hw_sq, hv_norm] at hexp; linarith
    have hdiff_sq : ‖w - t • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hv_norm, mul_one,
        sq_abs, hw_sq, hinner]; ring
    exact eq_add_of_sub_eq' (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)))

end Lines

section EssentialCoercivity

/-- A real-valued function `f` on a real normed space is essentially coercive if there exists a
linear functional `ℓ` such that `f x - ℓ x → +∞` along the cocompact filter. -/
@[expose] def IsEssentiallyCoercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : Prop :=
  ∃ ℓ : E →ₗ[ℝ] ℝ, Tendsto (fun x ↦ f x - ℓ x) (cocompact E) atTop

theorem isEssentiallyCoercive_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) :
    IsEssentiallyCoercive f =
      (∃ ℓ : E →ₗ[ℝ] ℝ, Tendsto (fun x ↦ f x - ℓ x) (cocompact E) atTop) := rfl
theorem isEssentiallyCoercive_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} :
    IsEssentiallyCoercive f ↔
      ∃ ℓ : E →ₗ[ℝ] ℝ, Tendsto (fun x ↦ f x - ℓ x) (cocompact E) atTop := Iff.rfl

/-- In a proper (in particular, finite-dimensional) normed space, `g x → +∞` along `cocompact E`
if and only if `g x → +∞` as `‖x‖ → ∞`. -/
theorem tendsto_cocompact_iff_norm_atTop {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {g : E → ℝ} :
    Tendsto g (cocompact E) atTop ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ g x := by
  rw [← Metric.cobounded_eq_cocompact,
    Filter.hasBasis_cobounded_norm.tendsto_iff Filter.atTop_basis]
  simp only [Set.mem_Ici, Set.mem_ofPred_eq, true_and, forall_true_left]

/-- Quantitative characterization of `Papers.arxiv_2303_06265.IsEssentiallyCoercive` on a proper
real normed space: there is a linear functional `ℓ` such that `f x - ℓ x → +∞` as `‖x‖ → ∞`. -/
theorem isEssentiallyCoercive_iff_forall_exists {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → ℝ} :
    IsEssentiallyCoercive f ↔
      ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ f x - ℓ x := by
  simp only [isEssentiallyCoercive_iff, tendsto_cocompact_iff_norm_atTop]

end EssentialCoercivity

section EpigraphAndGraph

/-- The epigraph of `f : E → ℝ` over `U : Set E` inside the Euclidean product `WithLp 2 (E × ℝ)`. -/
@[expose] def epigraphOn {E : Type*} (U : Set E) (f : E → ℝ) : Set (WithLp 2 (E × ℝ)) :=
  {p | p.fst ∈ U ∧ f p.fst ≤ p.snd}

theorem epigraphOn_def {E : Type*} (U : Set E) (f : E → ℝ) :
    epigraphOn U f = {p | p.fst ∈ U ∧ f p.fst ≤ p.snd} := rfl
@[simp, grind =]
theorem mem_epigraphOn_iff {E : Type*} {U : Set E} {f : E → ℝ} {p : WithLp 2 (E × ℝ)} :
    p ∈ epigraphOn U f ↔ p.fst ∈ U ∧ f p.fst ≤ p.snd := Iff.rfl
theorem toLp_mem_epigraphOn_iff {E : Type*} {U : Set E} {f : E → ℝ} {x : E} {y : ℝ} :
    WithLp.toLp 2 (x, y) ∈ epigraphOn U f ↔ x ∈ U ∧ f x ≤ y := Iff.rfl

/-- The graph of `f : E → ℝ` over `U : Set E` inside the Euclidean product `WithLp 2 (E × ℝ)`. -/
@[expose] def graphOn {E : Type*} (U : Set E) (f : E → ℝ) : Set (WithLp 2 (E × ℝ)) :=
  {p | p.fst ∈ U ∧ p.snd = f p.fst}

theorem graphOn_def {E : Type*} (U : Set E) (f : E → ℝ) :
    graphOn U f = {p | p.fst ∈ U ∧ p.snd = f p.fst} := rfl
@[simp, grind =]
theorem mem_graphOn_iff {E : Type*} {U : Set E} {f : E → ℝ} {p : WithLp 2 (E × ℝ)} :
    p ∈ graphOn U f ↔ p.fst ∈ U ∧ p.snd = f p.fst := Iff.rfl
theorem toLp_mem_graphOn_iff {E : Type*} {U : Set E} {f : E → ℝ} {x : E} {y : ℝ} :
    WithLp.toLp 2 (x, y) ∈ graphOn U f ↔ x ∈ U ∧ y = f x := Iff.rfl
/-- The graph `graphOn U f` is contained in the epigraph `epigraphOn U f`. -/
theorem graphOn_subset_epigraphOn {E : Type*} (U : Set E) (f : E → ℝ) :
    graphOn U f ⊆ epigraphOn U f := fun _ hp ↦ ⟨hp.1, hp.2.ge⟩

/-- The epigraph of a convex function on `U` is convex in `WithLp 2 (E × ℝ)`. -/
theorem convex_epigraphOn {E : Type*} [AddCommGroup E] [Module ℝ E] {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ U f) : Convex ℝ (epigraphOn U f) := by
  rintro p ⟨hpU, hpf⟩ q ⟨hqU, hqf⟩ a b ha hb hab
  refine ⟨hf.1 hpU hqU ha hb hab, ?_⟩
  calc
    f (a • p.fst + b • q.fst) ≤ a * f p.fst + b * f q.fst := hf.2 hpU hqU ha hb hab
    _ ≤ a * p.snd + b * q.snd :=
      add_le_add (mul_le_mul_of_nonneg_left hpf ha) (mul_le_mul_of_nonneg_left hqf hb)

/-- The epigraph of a continuous function on the whole space is closed in `WithLp 2 (E × ℝ)`. -/
theorem isClosed_epigraphOn_univ {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) : IsClosed (epigraphOn Set.univ f) := by
  have heq : epigraphOn Set.univ f = {p : WithLp 2 (E × ℝ) | f p.fst ≤ p.snd} := by ext p; simp
  rw [heq]
  exact isClosed_le (hf.comp (WithLp.continuous_fst 2 E ℝ)) (WithLp.continuous_snd 2 E ℝ)

/-- The graph of a continuous function on the whole space is closed in `WithLp 2 (E × ℝ)`. -/
theorem isClosed_graphOn_univ {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) : IsClosed (graphOn Set.univ f) := by
  have heq : graphOn Set.univ f = {p : WithLp 2 (E × ℝ) | p.snd = f p.fst} := by ext p; simp
  rw [heq]
  exact isClosed_eq (WithLp.continuous_snd 2 E ℝ) (hf.comp (WithLp.continuous_fst 2 E ℝ))

/-- The epigraph of a continuous convex function on a real normed space is a closed convex body in
`WithLp 2 (E × ℝ)`. -/
theorem isClosedConvexBody_epigraphOn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) :
    IsClosedConvexBody (epigraphOn Set.univ f) := by
  refine ⟨isClosed_epigraphOn_univ hf_cont, convex_epigraphOn hf_conv,
    ⟨WithLp.toLp 2 (0, f 0 + 1), ?_⟩⟩
  have hopen : IsOpen {p : WithLp 2 (E × ℝ) | f p.fst < p.snd} :=
    isOpen_lt (hf_cont.comp (WithLp.continuous_fst 2 E ℝ)) (WithLp.continuous_snd 2 E ℝ)
  have hsub : {p : WithLp 2 (E × ℝ) | f p.fst < p.snd} ⊆ epigraphOn Set.univ f :=
    fun _ hp ↦ ⟨mem_univ _, hp.le⟩
  exact interior_maximal hsub hopen (by simp)

end EpigraphAndGraph

section ConvexEnvelope

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The convex envelope `conv(φ)` of a function `φ : E → ℝ`, defined pointwise as the supremum of
all globally convex minorants of `φ`. -/
@[expose] noncomputable def convexEnvelope (φ : E → ℝ) (x : E) : ℝ :=
  sSup {y : ℝ | ∃ g : E → ℝ, ConvexOn ℝ Set.univ g ∧ (∀ z, g z ≤ φ z) ∧ g x = y}

theorem convexEnvelope_def (φ : E → ℝ) (x : E) :
    convexEnvelope φ x =
      sSup {y : ℝ | ∃ g : E → ℝ, ConvexOn ℝ Set.univ g ∧ (∀ z, g z ≤ φ z) ∧ g x = y} := rfl

/-- If `φ` admits at least one global convex minorant, then `convexEnvelope φ x ≤ φ x`. -/
theorem convexEnvelope_le {φ : E → ℝ}
    (h : ∃ g : E → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ z, g z ≤ φ z) (x : E) :
    convexEnvelope φ x ≤ φ x := by
  rcases h with ⟨g₀, hg₀, hle₀⟩
  exact csSup_le ⟨g₀ x, g₀, hg₀, hle₀, rfl⟩ fun _ ⟨_, _, hle, hy⟩ ↦ hy ▸ hle x

/-- If `φ` is bounded below, then `convexEnvelope φ x ≤ φ x`. -/
theorem convexEnvelope_le_of_bddBelow {φ : E → ℝ} (hbdd : BddBelow (Set.range φ)) (x : E) :
    convexEnvelope φ x ≤ φ x := by
  rcases hbdd with ⟨c, hc⟩
  exact convexEnvelope_le ⟨fun _ ↦ c, convexOn_const c convex_univ, fun z ↦ hc ⟨z, rfl⟩⟩ x

/-- Every globally convex minorant `g ≤ φ` lies pointwise below `convexEnvelope φ`. -/
theorem le_convexEnvelope {φ g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (hle : ∀ z, g z ≤ φ z)
    (x : E) : g x ≤ convexEnvelope φ x :=
  le_csSup ⟨φ x, fun _ ⟨_, _, hle', hy⟩ ↦ hy ▸ hle' x⟩ ⟨g, hg, hle, rfl⟩

/-- If `φ` admits at least one global convex minorant, then `convexEnvelope φ` is convex on
`Set.univ`. -/
theorem convexOn_convexEnvelope_of_exists_minorant {φ : E → ℝ}
    (h : ∃ g : E → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ z, g z ≤ φ z) :
    ConvexOn ℝ Set.univ (convexEnvelope φ) := by
  rcases h with ⟨g₀, hg₀, hle₀⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  refine csSup_le ⟨g₀ (a • x + b • y), g₀, hg₀, hle₀, rfl⟩ ?_
  rintro _ ⟨g, hg, hle, rfl⟩
  calc
    g (a • x + b • y) ≤ a * g x + b * g y := hg.2 (mem_univ x) (mem_univ y) ha hb hab
    _ ≤ a * convexEnvelope φ x + b * convexEnvelope φ y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_convexEnvelope hg hle x) ha)
        (mul_le_mul_of_nonneg_left (le_convexEnvelope hg hle y) hb)

/-- If `φ` is bounded below, then `convexEnvelope φ` is convex on `Set.univ`. -/
theorem convexOn_convexEnvelope {φ : E → ℝ} (hbdd : BddBelow (Set.range φ)) :
    ConvexOn ℝ Set.univ (convexEnvelope φ) := by
  rcases hbdd with ⟨c, hc⟩
  exact convexOn_convexEnvelope_of_exists_minorant
    ⟨fun _ ↦ c, convexOn_const c convex_univ, fun z ↦ hc ⟨z, rfl⟩⟩

/-- The convex envelope of an already globally convex function is itself. -/
theorem convexEnvelope_eq_self_of_convexOn {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    convexEnvelope φ = φ :=
  funext fun x ↦ le_antisymm (convexEnvelope_le ⟨φ, hφ, fun _ ↦ le_rfl⟩ x)
    (le_convexEnvelope hφ (fun _ ↦ le_rfl) x)

/-- Monotonicity of `convexEnvelope` when the smaller function admits a global convex minorant. -/
theorem convexEnvelope_mono {φ₁ φ₂ : E → ℝ} (hle : ∀ z, φ₁ z ≤ φ₂ z)
    (h : ∃ g : E → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ z, g z ≤ φ₁ z) (x : E) :
    convexEnvelope φ₁ x ≤ convexEnvelope φ₂ x := by
  rcases h with ⟨g₀, hg₀, hle₀⟩
  refine csSup_le ⟨g₀ x, g₀, hg₀, hle₀, rfl⟩ ?_
  rintro _ ⟨g, hg, hle', rfl⟩
  exact le_convexEnvelope hg (fun z ↦ (hle' z).trans (hle z)) x

end ConvexEnvelope

end Papers.arxiv_2303_06265
