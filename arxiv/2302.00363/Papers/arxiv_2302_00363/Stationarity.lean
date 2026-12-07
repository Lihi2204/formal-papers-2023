module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Implicit augmented
   Lagrangian and generalized optimization", arXiv:2302.00363, https://arxiv.org/abs/2302.00363v2,
   DOI: https://doi.org/10.23952/jano.6.2024.2.08. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_00363.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Generalized Programming: Slack Reformulation and Stationarity Theorems

This module establishes the equivalence between a composite generalized programming problem
$\min_{x \in E}\; \varphi(x) := f(x) + g(c(x))$ and its slack-constrained reformulation
$\min_{(x, z) \in E \times F}\; f(x) + g(z)$ subject to $c(x) - z = 0$, characterizes approximate
M-stationarity when $c = \mathrm{id}$, and proves that every local minimizer of a
finite-dimensional generalized program is asymptotically KKT-stationary (and KKT-stationary under
AKKT-regularity), together with the literal AKKT counterexample and a nonconvex nonlinear witness.

## Main declarations

- `Papers.arxiv_2302_00363.GeneralizedProgram.slackProgram`, `slackProgram_isFeasible_iff`,
  `slackProgram_isGlobalMin_iff`, `isGlobalMin_iff_slackProgram`, `slackProgram_isLocalMin_iff`,
  `isLocalMin_iff_slackProgram`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.mem_innerLimitingSubdiff_obj_iff_of_c_eq_id`,
  `isApproxMStationary_obj_iff_of_c_eq_id`, `isFeasible_and_isApproxKKTStationary_of_c_eq_id`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.IsLocalMin.isAKKTStationary`,
  `GeneralizedProgram.StandingAssumptions.isAKKTStationary_of_isLocalMin`,
  `GeneralizedProgram.IsLocalMin.isKKTStationary_of_isAKKTRegular`.
- `Papers.arxiv_2302_00363.exists_akktRegular_akktLiteral_not_kkt`,
  `Papers.arxiv_2302_00363.exists_nonconvex_generalizedProgram_akktRegular_kkt`.

## Source correspondence

Anchored to `arXiv:2302.00363v2` (`TeX/Text/Introduction.tex`, `TeX/Text/StationarityConcepts.tex`):
-  (`Introduction.tex:18-29`): `GeneralizedProgram.slackProgram` and
  `slackProgram_isFeasible_iff`, `isGlobalMin_iff_slackProgram`, `isLocalMin_iff_slackProgram`.
- Identity-mapping $\varepsilon$-M-stationarity (`StationarityConcepts.tex:73-75`):
  `GeneralizedProgram.mem_innerLimitingSubdiff_obj_iff_of_c_eq_id`,
  `isApproxMStationary_obj_iff_of_c_eq_id`, `isFeasible_and_isApproxKKTStationary_of_c_eq_id`.
- : `GeneralizedProgram.IsLocalMin.isAKKTStationary`,
  `GeneralizedProgram.StandingAssumptions.isAKKTStationary_of_isLocalMin`.
- : `GeneralizedProgram.IsLocalMin.isKKTStationary_of_isAKKTRegular`.

## Formalization Notes

- In  (`TeX/Text/StationarityConcepts.tex`), omitting primal convergence
  $x_k \to x^\ast$ allows a sequence $x_k \to \tilde{x} \neq x^\ast$ with $c(\tilde{x}) = c(x^\ast)$
  to satisfy `IsAKKTStationaryLiteral` at an AKKT-regular non-stationary point $x^\ast$, refuting
   (`exists_akktRegular_akktLiteral_not_kkt`).
-/

public section

namespace Papers.arxiv_2302_00363

open Filter Set VariationalAnalysis
open scoped Topology RealInnerProductSpace

/-! ### Slack-Lifted Reformulation -/

section SlackReformulation

namespace GeneralizedProgram

/-- The slack-constrained generalized program associated with $P$: over $(x, z) \in E \times F$
equipped with the Euclidean product norm, minimize $f(x) + g(z)$ subject to $c(x) - z = 0$, encoded
via $c_{\mathrm{S}}(x, z) = (c(x) - z, z)$ and $g_{\mathrm{S}}(u, z) = \delta_{\{0\}}(u) + g(z)$. -/
noncomputable def slackProgram {E F : Type*} [Sub F] [Zero F] (P : GeneralizedProgram E F) :
    GeneralizedProgram (WithLp 2 (E × F)) (WithLp 2 (F × F)) :=
  { f := fun p ↦ P.f p.fst
    c := fun p ↦ WithLp.toLp 2 (P.c p.fst - p.snd, p.snd)
    g := fun w ↦ charIndicator ({0} : Set F) w.fst + P.g w.snd }

/-- Definitional unfolding of `GeneralizedProgram.slackProgram`. -/
theorem slackProgram_def {E F : Type*} [Sub F] [Zero F] (P : GeneralizedProgram E F) :
    P.slackProgram =
      { f := fun p ↦ P.f p.fst
        c := fun p ↦ WithLp.toLp 2 (P.c p.fst - p.snd, p.snd)
        g := fun w ↦ charIndicator ({0} : Set F) w.fst + P.g w.snd } := by rfl

@[simp, grind =] theorem slackProgram_f {E F : Type*} [Sub F] [Zero F]
    (P : GeneralizedProgram E F) (p : WithLp 2 (E × F)) : P.slackProgram.f p = P.f p.fst := by rfl
@[simp, grind =] theorem slackProgram_c {E F : Type*} [Sub F] [Zero F]
    (P : GeneralizedProgram E F) (p : WithLp 2 (E × F)) :
    P.slackProgram.c p = WithLp.toLp 2 (P.c p.fst - p.snd, p.snd) := by rfl
@[simp, grind =] theorem slackProgram_g {E F : Type*} [Sub F] [Zero F]
    (P : GeneralizedProgram E F) (w : WithLp 2 (F × F)) :
    P.slackProgram.g w = charIndicator ({0} : Set F) w.fst + P.g w.snd := by rfl

/-- Along the graph $z = c(x)$, the slack-lifted objective coincides with $\varphi(x)$. -/
theorem slackProgram_obj_apply_self {E F : Type*} [AddGroup F]
    (P : GeneralizedProgram E F) (x : E) :
    P.slackProgram.obj (WithLp.toLp 2 (x, P.c x)) = P.obj x := by simp [obj_apply]

/-- When $g$ never attains $-\infty$, the slack-lifted objective evaluates to
$f(x) + g(z) + \delta_{\{0\}}(c(x) - z)$. -/
theorem slackProgram_obj_apply {E F : Type*} [AddGroup F]
    {P : GeneralizedProgram E F} (hg : ∀ z, P.g z ≠ ⊥) (x : E) (z : F) :
    P.slackProgram.obj (WithLp.toLp 2 (x, z)) =
      (P.f x : EReal) + P.g z + charIndicator ({0} : Set F) (P.c x - z) := by
  by_cases hcz : P.c x = z
  · subst hcz; simp [obj_apply]
  · have htop : charIndicator ({0} : Set F) (P.c x - z) = ⊤ :=
      charIndicator_of_notMem (by simpa [sub_eq_zero] using hcz)
    simp only [obj_apply, slackProgram_f, slackProgram_c, slackProgram_g, WithLp.toLp_fst,
      WithLp.toLp_snd]
    rw [htop, EReal.top_add_of_ne_bot (hg z), EReal.coe_add_top,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg z⟩)]

/-- Feasibility in `P.slackProgram` at `(x, z)` is equivalent to $c(x) = z$ and feasibility of $x$
for $P$. -/
theorem slackProgram_isFeasible_iff {E F : Type*} [AddGroup F]
    {P : GeneralizedProgram E F} (hg : ∀ z, P.g z ≠ ⊥) {x : E} {z : F} :
    P.slackProgram.IsFeasible (WithLp.toLp 2 (x, z)) ↔ P.c x = z ∧ P.IsFeasible x := by
  rw [isFeasible_iff_g_ne_top, isFeasible_iff_g_ne_top]
  simp only [slackProgram_c, slackProgram_g, WithLp.toLp_fst, WithLp.toLp_snd]
  by_cases hcz : P.c x = z
  · subst hcz; simp
  · have htop : charIndicator ({0} : Set F) (P.c x - z) = ⊤ :=
      charIndicator_of_notMem (by simpa [sub_eq_zero] using hcz)
    simp [hcz, htop, EReal.top_add_of_ne_bot (hg z)]

/-- A pair `(xStar, zStar)` is a global minimizer of `P.slackProgram` if and only if
$c(x^\ast) = z^\ast$ and $x^\ast$ is a global minimizer of $P$. -/
theorem slackProgram_isGlobalMin_iff {E F : Type*} [AddGroup F]
    {P : GeneralizedProgram E F} (hg : ∀ z, P.g z ≠ ⊥) {xStar : E} {zStar : F} :
    P.slackProgram.IsGlobalMin (WithLp.toLp 2 (xStar, zStar)) ↔
      P.c xStar = zStar ∧ P.IsGlobalMin xStar := by
  rw [isGlobalMin_iff, isGlobalMin_iff, slackProgram_isFeasible_iff hg]
  refine ⟨fun ⟨⟨hcz, hfeas⟩, hmin⟩ ↦ ?_, fun ⟨hcz, hfeas, hmin⟩ ↦ ?_⟩
  · subst hcz
    exact ⟨rfl, hfeas, fun x ↦ by
      simpa [slackProgram_obj_apply_self] using hmin (WithLp.toLp 2 (x, P.c x))⟩
  · subst hcz
    refine ⟨⟨rfl, hfeas⟩, fun p ↦ ?_⟩
    rw [show p = WithLp.toLp 2 (p.fst, p.snd) from rfl, slackProgram_obj_apply_self]
    by_cases hcz : P.c p.fst = p.snd
    · rw [← hcz, slackProgram_obj_apply_self]; exact hmin p.fst
    · rw [slackProgram_obj_apply hg,
        charIndicator_of_notMem (by simpa [sub_eq_zero] using hcz),
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg _⟩)]
      exact le_top

/-- Global optimality of $x^\ast$ for $P$ is equivalent to global optimality of
$(x^\ast, c(x^\ast))$ for `P.slackProgram`. -/
theorem isGlobalMin_iff_slackProgram {E F : Type*} [AddGroup F]
    {P : GeneralizedProgram E F} (hg : ∀ z, P.g z ≠ ⊥) {xStar : E} :
    P.IsGlobalMin xStar ↔ P.slackProgram.IsGlobalMin (WithLp.toLp 2 (xStar, P.c xStar)) := by
  rw [slackProgram_isGlobalMin_iff hg]; simp

/-- When $c$ is continuous at $x^\ast$ and $g$ never attains $-\infty$, `(xStar, zStar)` is a local
minimizer of `P.slackProgram` iff $c(x^\ast) = z^\ast$ and $x^\ast$ is a local minimizer of $P$. -/
theorem slackProgram_isLocalMin_iff {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {P : GeneralizedProgram E F}
    {xStar : E} {zStar : F} (hc : ContinuousAt P.c xStar) (hg : ∀ z, P.g z ≠ ⊥) :
    P.slackProgram.IsLocalMin (WithLp.toLp 2 (xStar, zStar)) ↔
      P.c xStar = zStar ∧ P.IsLocalMin xStar := by
  rw [isLocalMin_iff, isLocalMin_iff, slackProgram_isFeasible_iff hg]
  refine ⟨fun ⟨⟨hcz, hfeas⟩, ε, hε, hmin⟩ ↦ ?_, fun ⟨hcz, hfeas, δ, hδ, hmin⟩ ↦ ?_⟩
  · subst hcz
    have hev : ∀ᶠ x in 𝓝 xStar, ‖P.c x - P.c xStar‖ < ε / 2 := by
      filter_upwards [hc.eventually (Metric.ball_mem_nhds (P.c xStar) (half_pos hε))] with x hx
      simpa [dist_eq_norm] using hx
    rcases Metric.eventually_nhds_iff.1 hev with ⟨δ₁, hδ₁, hδ₁_bound⟩
    refine ⟨rfl, hfeas, min (δ₁ / 2) (ε / 2), by positivity, fun x hx ↦ ?_⟩
    have hx_dist := Metric.mem_closedBall.1 hx
    have hx_lt_δ₁ : dist x xStar < δ₁ :=
      lt_of_le_of_lt (hx_dist.trans (min_le_left _ _)) (half_lt_self hδ₁)
    have hx_le_ε2 : ‖x - xStar‖ ≤ ε / 2 := by
      simpa [dist_eq_norm] using hx_dist.trans (min_le_right _ _)
    have hcx_lt : ‖P.c x - P.c xStar‖ < ε / 2 := hδ₁_bound hx_lt_δ₁
    have hp_ball : WithLp.toLp 2 (x, P.c x) ∈
        Metric.closedBall (WithLp.toLp 2 (xStar, P.c xStar)) ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine le_of_sq_le_sq ?_ hε.le
      rw [WithLp.prod_norm_sq_eq_of_L2,
        show (WithLp.toLp 2 (x, P.c x) - WithLp.toLp 2 (xStar, P.c xStar)).fst = x - xStar from rfl,
        show (WithLp.toLp 2 (x, P.c x) - WithLp.toLp 2 (xStar, P.c xStar)).snd =
          P.c x - P.c xStar from rfl]
      nlinarith [norm_nonneg (x - xStar), norm_nonneg (P.c x - P.c xStar)]
    simpa [slackProgram_obj_apply_self] using hmin (WithLp.toLp 2 (x, P.c x)) hp_ball
  · subst hcz
    refine ⟨⟨rfl, hfeas⟩, δ, hδ, fun p hp ↦ ?_⟩
    have hfst_ball : p.fst ∈ Metric.closedBall xStar δ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hp ⊢
      refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans hp
      rw [WithLp.prod_norm_sq_eq_of_L2,
        show (p - WithLp.toLp 2 (xStar, P.c xStar)).fst = p.fst - xStar from rfl]
      nlinarith [sq_nonneg ‖(p - WithLp.toLp 2 (xStar, P.c xStar)).snd‖]
    rw [show p = WithLp.toLp 2 (p.fst, p.snd) from rfl, slackProgram_obj_apply_self]
    by_cases hcz : P.c p.fst = p.snd
    · rw [← hcz, slackProgram_obj_apply_self]; exact hmin p.fst hfst_ball
    · rw [slackProgram_obj_apply hg,
        charIndicator_of_notMem (by simpa [sub_eq_zero] using hcz),
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg _⟩)]
      exact le_top

/-- When $c$ is continuous at $x^\ast$ and $g$ never attains $-\infty$, local optimality of $x^\ast$
for $P$ is equivalent to local optimality of $(x^\ast, c(x^\ast))$ for `P.slackProgram`. -/
theorem isLocalMin_iff_slackProgram {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {P : GeneralizedProgram E F} {xStar : E}
    (hc : ContinuousAt P.c xStar) (hg : ∀ z, P.g z ≠ ⊥) :
    P.IsLocalMin xStar ↔ P.slackProgram.IsLocalMin (WithLp.toLp 2 (xStar, P.c xStar)) := by
  rw [slackProgram_isLocalMin_iff hc hg]; simp

end GeneralizedProgram

end SlackReformulation

/-! ### Identity-Mapping Approximate M-Stationarity -/

section IdentityMappingStationarity

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun _ _ hxy ↦
  ext_inner_right ℝ fun v ↦ DFunLike.congr_fun hxy v

namespace GeneralizedProgram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When $c = \mathrm{id}$ and $f$ is $C^1$, the primal limiting subdifferential of the composite
objective $\varphi = f + g$ at $x^\ast$ shifts by $\nabla f(x^\ast)$:
$v \in \partial \varphi(x^\ast) \iff v - \nabla f(x^\ast) \in \partial g(x^\ast)$. -/
theorem mem_innerLimitingSubdiff_obj_iff_of_c_eq_id {P : GeneralizedProgram E E}
    (hc : P.c = id) (hf : ContDiff ℝ 1 P.f) {xStar v : E} :
    v ∈ innerLimitingSubdiff P.obj xStar ↔
      v - gradient P.f xStar ∈ innerLimitingSubdiff P.g xStar := by
  have hobj_eq : P.obj = fun y ↦ P.g y + (P.f y : EReal) := by
    ext y
    rw [obj_apply, hc, id_eq, add_comm]
  have hf_fderiv : fderiv ℝ P.f xStar = innerSL ℝ (gradient P.f xStar) := by
    rw [← toDual_eq_innerSL, gradient, LinearIsometryEquiv.apply_symm_apply]
  rw [hobj_eq, mem_innerLimitingSubdiff_iff,
    mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf.contDiffAt,
    hf_fderiv, ← map_sub, ← mem_innerLimitingSubdiff_iff]

/-- When $c = \mathrm{id}$ and $f$ is $C^1$, $\varepsilon$-M-stationarity of $\varphi = f + g$ at
$x^\ast$ is equivalent to nonemptiness of $\partial g(x^\ast)$ together with
$\mathrm{dist}(-\nabla f(x^\ast), \partial g(x^\ast)) \le \varepsilon$. -/
theorem isApproxMStationary_obj_iff_of_c_eq_id {P : GeneralizedProgram E E}
    (hc : P.c = id) (hf : ContDiff ℝ 1 P.f) {ε : ℝ} {xStar : E} :
    IsApproxMStationary P.obj ε xStar ↔
      (innerLimitingSubdiff P.g xStar).Nonempty ∧
      Metric.infDist (-gradient P.f xStar) (innerLimitingSubdiff P.g xStar) ≤ ε := by
  have himg : innerLimitingSubdiff P.obj xStar =
      (fun w ↦ w + gradient P.f xStar) '' innerLimitingSubdiff P.g xStar := by
    ext v
    rw [mem_innerLimitingSubdiff_obj_iff_of_c_eq_id hc hf, mem_image]
    exact ⟨fun hv ↦ ⟨v - gradient P.f xStar, hv, sub_add_cancel v _⟩,
      fun ⟨w, hw, hw_eq⟩ ↦ by rwa [← hw_eq, add_sub_cancel_right]⟩
  have hdist : Metric.infDist (0 : E) (innerLimitingSubdiff P.obj xStar) =
      Metric.infDist (-gradient P.f xStar) (innerLimitingSubdiff P.g xStar) := by
    have h0 : (0 : E) = -gradient P.f xStar + gradient P.f xStar := (neg_add_cancel _).symm
    rw [himg, h0]
    exact Metric.infDist_image (isometry_add_right (gradient P.f xStar))
  rw [isApproxMStationary_iff, hdist, himg, image_nonempty]

/-- When $c = \mathrm{id}$, $f$ is $C^1$, and $\varepsilon \ge 0$, every $\varepsilon$-M-stationary
point $x^\ast$ of $\varphi = f + g$ is feasible for $P$ and $\varepsilon$-KKT-stationary for $P$
(witnessed by $z^\ast = x^\ast$ and $y^\ast = -\nabla f(x^\ast)$). -/
theorem isFeasible_and_isApproxKKTStationary_of_c_eq_id {P : GeneralizedProgram E E}
    (hc : P.c = id) (hf : ContDiff ℝ 1 P.f) {ε : ℝ} (hε : 0 ≤ ε) {xStar : E}
    (hm : IsApproxMStationary P.obj ε xStar) :
    P.IsFeasible xStar ∧ P.IsApproxKKTStationary ε xStar := by
  obtain ⟨⟨w, hw⟩, hdist⟩ := (isApproxMStationary_obj_iff_of_c_eq_id hc hf).1 hm
  have hgx_lt_top : P.g xStar < ⊤ :=
    lt_top_iff_ne_top.2 (ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hw))
  have hfeas : P.IsFeasible xStar := by
    rw [isFeasible_iff_g_lt_top, hc, id_eq]
    exact hgx_lt_top
  refine ⟨hfeas, ?_⟩
  rw [isApproxKKTStationary_iff]
  refine ⟨xStar, -gradient P.f xStar, hgx_lt_top, ⟨w, hw⟩, ?_, hdist, ?_⟩
  · rw [hc, fderiv_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      add_neg_cancel, norm_zero]
    exact hε
  · rw [hc, id_eq, sub_self, norm_zero]
    exact hε

end GeneralizedProgram

end IdentityMappingStationarity

/-! ### Penalized Surrogate Optimality: Every Local Minimizer Is AKKT-Stationary -/

section LocalMinAKKT

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma hasFDerivAt_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) : HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
  convert hasFDerivAt_rpow_norm_div x (p := 2) one_lt_two using 1
  · ext z; rw [show ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ (2 : ℕ) by norm_cast]; ring
  · ext v; simp [Real.rpow_zero]

private lemma hasFDerivAt_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a x : H) :
    HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) (innerSL ℝ (x - a)) x := by
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (hasFDerivAt_half_norm_sq (x - a)).comp x ((hasFDerivAt_id x).sub_const a)

private lemma hasFDerivAt_half_norm_const_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a x : H) :
    HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖a - z‖ ^ 2) (-(innerSL ℝ (a - x))) x := by
  have hsub : HasFDerivAt (fun z : H ↦ a - z) (-(ContinuousLinearMap.id ℝ H)) x := by
    simpa [sub_eq_add_neg] using (hasFDerivAt_id x).neg.const_add a
  have hder : -(innerSL ℝ (a - x)) = (innerSL ℝ (a - x)).comp (-(ContinuousLinearMap.id ℝ H)) := by
    ext v; simp
  simpa only [Function.comp_def, ← hder] using (hasFDerivAt_half_norm_sq (a - x)).comp x hsub

private lemma hasFDerivAt_surrogate_x {P : GeneralizedProgram E F}
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (xStar : E) (z : F) (ρ : ℝ) (x : E) :
    HasFDerivAt (fun u : E ↦ P.f u + (ρ / 2) * ‖P.c u - z‖ ^ 2 + (1 / 2 : ℝ) * ‖u - xStar‖ ^ 2)
      (innerSL ℝ (gradient P.f x +
        ρ • (fderiv ℝ P.c x).adjoint (P.c x - z) + (x - xStar))) x := by
  have hf' : HasFDerivAt P.f (innerSL ℝ (gradient P.f x)) x := by
    have hg := (hf.differentiable one_ne_zero x).hasFDerivAt
    rwa [← toDual_eq_innerSL, gradient, LinearIsometryEquiv.apply_symm_apply]
  have hpen_base : HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖P.c u - z‖ ^ 2)
      ((innerSL ℝ (P.c x - z)).comp (fderiv ℝ P.c x)) x :=
    (hasFDerivAt_half_norm_sub_sq z (P.c x)).comp x (hc.differentiable one_ne_zero x).hasFDerivAt
  have hpen : HasFDerivAt (fun u : E ↦ (ρ / 2) * ‖P.c u - z‖ ^ 2)
      (ρ • ((innerSL ℝ (P.c x - z)).comp (fderiv ℝ P.c x))) x := by
    convert hpen_base.const_mul ρ using 1; ext u; ring
  convert (hf'.add hpen).add (hasFDerivAt_half_norm_sub_sq xStar x) using 1
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    map_add, map_smul, ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]

private lemma lowerSemicontinuous_add_coe_continuous {X : Type*} [TopologicalSpace X]
    {g : X → EReal} (hg_bot : ∀ q, g q ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    {s : X → ℝ} (hs : Continuous s) : LowerSemicontinuous (fun q ↦ g q + (s q : EReal)) := by
  intro p y hy
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · exact Eventually.of_forall fun q ↦ lt_of_le_of_ne bot_le
      (fun h ↦ EReal.add_ne_bot_iff.2 ⟨hg_bot q, EReal.coe_ne_bot _⟩ h.symm)
  · let yR : ℝ := y.toReal
    have hy_eq : y = (yR : EReal) := (EReal.coe_toReal (ne_top_of_lt hy) hy_bot).symm
    rw [hy_eq] at hy ⊢; change (yR : EReal) < g p + (s p : EReal) at hy
    have hex_ε : ∃ ε > (0 : ℝ), ((yR - s p + ε : ℝ) : EReal) < g p := by
      rcases eq_or_ne (g p) ⊤ with htop | htop
      · exact ⟨1, zero_lt_one, by rw [htop]; exact EReal.coe_lt_top _⟩
      · conv_rhs at hy => lhs; rw [← EReal.coe_toReal htop (hg_bot p)]
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
        refine ⟨((g p).toReal - (yR - s p)) / 2, by linarith, ?_⟩
        conv_rhs => rw [← EReal.coe_toReal htop (hg_bot p)]
        rw [EReal.coe_lt_coe_iff]; linarith
    rcases hex_ε with ⟨ε, hε, hgt_mid⟩
    filter_upwards [hg_lsc p _ hgt_mid,
      hs.continuousAt.eventually (Ioi_mem_nhds (by linarith : s p - ε < s p))] with q hqg hqs
    change ((yR - s p + ε : ℝ) : EReal) < g q at hqg
    change (yR : EReal) < g q + (s q : EReal)
    rcases eq_or_ne (g q) ⊤ with hqtop | hqtop
    · rw [hqtop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact EReal.coe_lt_top _
    · conv_rhs at hqg => rw [← EReal.coe_toReal hqtop (hg_bot q)]
      rw [EReal.coe_lt_coe_iff] at hqg
      conv_rhs => lhs; rw [← EReal.coe_toReal hqtop (hg_bot q)]
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

private lemma toReal_liminf_le_of_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {g : X → EReal} (hbot : ∀ z, g z ≠ ⊥) (hlsc : LowerSemicontinuous g)
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) {M : ℝ} (hfin : ∀ k, g (u k) ≤ (M : EReal)) :
    g x ≤ (M : EReal) ∧ ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, (g x).toReal - ε < (g (u k)).toReal := by
  have hne_top_u : ∀ k, g (u k) ≠ ⊤ := fun k ↦ ne_top_of_le_ne_top (EReal.coe_ne_top M) (hfin k)
  have hgx_le : g x ≤ (M : EReal) := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨k, hk⟩ := (hu.eventually (hlsc x (M : EReal) hlt)).exists
    exact not_lt_of_ge (hfin k) hk
  have hgx_ne_top : g x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hgx_le
  refine ⟨hgx_le, fun ε hε ↦ ?_⟩
  have hlt : (((g x).toReal - ε : ℝ) : EReal) < g x := by
    conv_rhs => rw [← EReal.coe_toReal hgx_ne_top (hbot x)]
    rw [EReal.coe_lt_coe_iff]; linarith
  filter_upwards [hu.eventually (hlsc x _ hlt)] with k hk
  exact EReal.coe_lt_coe_iff.1
    (by simpa only [EReal.coe_toReal (hne_top_u k) (hbot (u k))] using hk)

private noncomputable def surrogateObj (P : GeneralizedProgram E F) (xStar : E) (ρ : ℝ)
    (p : E × F) : EReal :=
  P.g p.2 + ((P.f p.1 + (ρ / 2) * ‖P.c p.1 - p.2‖ ^ 2 +
    (1 / 2 : ℝ) * ‖p.1 - xStar‖ ^ 2 : ℝ) : EReal)

private lemma surrogateObj_interior_stationarity {P : GeneralizedProgram E F}
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c) (hg_prop : IsProperPotential P.g)
    {xStar xk : E} {zk : F} {δ ρ : ℝ}
    (hxk_ball : xk ∈ Metric.ball xStar δ) (hzk_ball : zk ∈ Metric.ball (P.c xStar) 1)
    (hgz_top : P.g zk ≠ ⊤)
    (hmin : IsMinOn (surrogateObj P xStar ρ)
      (Metric.closedBall xStar δ ×ˢ Metric.closedBall (P.c xStar) 1) (xk, zk)) :
    gradient P.f xk + (fderiv ℝ P.c xk).adjoint (ρ • (P.c xk - zk)) + (xk - xStar) = 0 ∧
      ρ • (P.c xk - zk) ∈ innerLimitingSubdiff P.g zk := by
  have hgz_bot : P.g zk ≠ ⊥ := hg_prop.ne_bot zk
  have hxk_cl := Metric.ball_subset_closedBall hxk_ball
  have hzk_cl := Metric.ball_subset_closedBall hzk_ball
  constructor
  · let ψx : E → ℝ := fun u ↦ P.f u + (ρ / 2) * ‖P.c u - zk‖ ^ 2 + (1 / 2 : ℝ) * ‖u - xStar‖ ^ 2
    have hloc_ψx : IsLocalMin ψx xk := by
      change IsMinFilter ψx (𝓝 xk) xk
      filter_upwards [Metric.isOpen_ball.mem_nhds hxk_ball] with u hu
      have hmin_u : surrogateObj P xStar ρ (xk, zk) ≤ surrogateObj P xStar ρ (u, zk) :=
        hmin ⟨Metric.ball_subset_closedBall hu, hzk_cl⟩
      dsimp only [surrogateObj] at hmin_u
      rw [← EReal.coe_toReal hgz_top hgz_bot, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_u
      dsimp only [ψx]; linarith
    have hzero := hloc_ψx.hasFDerivAt_eq_zero (hasFDerivAt_surrogate_x hf hc xStar zk ρ xk)
    simpa [map_smul] using innerSL_injective (by simpa using hzero)
  · let ψz : F → ℝ := fun v ↦ (ρ / 2) * ‖P.c xk - v‖ ^ 2
    have hloc_z : IsLocalMin (fun v : F ↦ P.g v + (ψz v : EReal)) zk := by
      change IsMinFilter (fun v : F ↦ P.g v + (ψz v : EReal)) (𝓝 zk) zk
      filter_upwards [Metric.isOpen_ball.mem_nhds hzk_ball] with v hv
      have hmin_v : surrogateObj P xStar ρ (xk, zk) ≤ surrogateObj P xStar ρ (xk, v) :=
        hmin ⟨hxk_cl, Metric.ball_subset_closedBall hv⟩
      dsimp only [surrogateObj] at hmin_v
      rcases eq_or_ne (P.g v) ⊤ with hv_top | hv_top
      · simp [hv_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      · conv_lhs at hmin_v => lhs; rw [← EReal.coe_toReal hgz_top hgz_bot]
        conv_rhs at hmin_v => lhs; rw [← EReal.coe_toReal hv_top (hg_prop.ne_bot v)]
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_v
        conv_lhs => lhs; rw [← EReal.coe_toReal hgz_top hgz_bot]
        conv_rhs => lhs; rw [← EReal.coe_toReal hv_top (hg_prop.ne_bot v)]
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        dsimp [ψz]; linarith
    have h0_mem : (0 : F →L[ℝ] ℝ) ∈ frechetSubdiff (fun v ↦ P.g v + (ψz v : EReal)) zk :=
      zero_mem_frechetSubdiff_of_isLocalMin
        (EReal.add_ne_bot_iff.2 ⟨hgz_bot, EReal.coe_ne_bot _⟩)
        (EReal.add_ne_top hgz_top (EReal.coe_ne_top _)) hloc_z
    have hfd_z : HasFDerivAt ψz (-(innerSL ℝ (ρ • (P.c xk - zk)))) zk := by
      convert (hasFDerivAt_half_norm_const_sub_sq (P.c xk) zk).const_mul ρ using 1
      · ext v; dsimp [ψz]; ring
      · ext w; simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
          RCLike.conj_to_real]; ring
    have hsub := (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfd_z).1 h0_mem
    rw [zero_sub, neg_neg] at hsub
    exact innerFrechetSubdiff_subset_innerLimitingSubdiff P.g zk hsub

/-- Every local minimizer of a finite-dimensional generalized program $P$ with $C^1$ smooth data
$f, c$ and proper lower semicontinuous $g$ is asymptotically KKT-stationary. -/
theorem GeneralizedProgram.IsLocalMin.isAKKTStationary {P : GeneralizedProgram E F} {xStar : E}
    (hf : ContDiff ℝ 1 P.f) (hc : ContDiff ℝ 1 P.c)
    (hg_prop : IsProperPotential P.g) (hg_lsc : LowerSemicontinuous P.g)
    (hmin : P.IsLocalMin xStar) : P.IsAKKTStationary xStar := by
  rw [GeneralizedProgram.isLocalMin_iff] at hmin
  rcases hmin with ⟨hfeas, δ, hδ_pos, hloc⟩
  have hgxStar_ne_top : P.g (P.c xStar) ≠ ⊤ := GeneralizedProgram.isFeasible_iff_g_ne_top.1 hfeas
  have hgxStar_ne_bot : P.g (P.c xStar) ≠ ⊥ := hg_prop.ne_bot (P.c xStar)
  have hφxStar_eq : P.obj xStar = ((P.f xStar + (P.g (P.c xStar)).toReal : ℝ) : EReal) := by
    rw [GeneralizedProgram.obj_apply]
    conv_lhs => rhs; rw [← EReal.coe_toReal hgxStar_ne_top hgxStar_ne_bot]
    rw [← EReal.coe_add]
  let ρ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let K : Set (E × F) := Metric.closedBall xStar δ ×ˢ Metric.closedBall (P.c xStar) 1
  have hK_compact : IsCompact K :=
    (isCompact_closedBall xStar δ).prod (isCompact_closedBall (P.c xStar) 1)
  have hstar_mem : (xStar, P.c xStar) ∈ K :=
    ⟨Metric.mem_closedBall_self hδ_pos.le, Metric.mem_closedBall_self zero_le_one⟩
  have hΦ_lsc : ∀ k, LowerSemicontinuous (surrogateObj P xStar (ρ k)) := fun k ↦ by
    have hcont : Continuous (fun q : E × F ↦
        P.f q.1 + (ρ k / 2) * ‖P.c q.1 - q.2‖ ^ 2 + (1 / 2 : ℝ) * ‖q.1 - xStar‖ ^ 2) :=
      ((hf.continuous.comp continuous_fst).add
        (continuous_const.mul ((((hc.continuous.comp continuous_fst).sub
          continuous_snd).norm).pow 2))).add
        (continuous_const.mul (((continuous_fst.sub continuous_const).norm).pow 2))
    exact lowerSemicontinuous_add_coe_continuous (fun q ↦ hg_prop.ne_bot q.2)
      (fun p y hy ↦ continuous_snd.continuousAt.eventually (hg_lsc p.2 y hy)) hcont
  choose p₀ hp₀_mem hp₀_min using fun k : ℕ ↦
    ((hΦ_lsc k).lowerSemicontinuousOn K).exists_isMinOn ⟨(xStar, P.c xStar), hstar_mem⟩ hK_compact
  obtain ⟨pHat, hpHat_mem, φ, hφ_mono, hp_tend⟩ := hK_compact.tendsto_subseq hp₀_mem
  let x : ℕ → E := fun k ↦ (p₀ (φ k)).1
  let z : ℕ → F := fun k ↦ (p₀ (φ k)).2
  let xHat : E := pHat.1; let zHat : F := pHat.2
  have hx_tend : Tendsto x atTop (𝓝 xHat) := (continuous_fst.tendsto pHat).comp hp_tend
  have hz_tend : Tendsto z atTop (𝓝 zHat) := (continuous_snd.tendsto pHat).comp hp_tend
  have hcx_tend : Tendsto (fun k ↦ P.c (x k)) atTop (𝓝 (P.c xHat)) :=
    (hc.continuous.tendsto xHat).comp hx_tend
  have hfx_tend : Tendsto (fun k ↦ P.f (x k)) atTop (𝓝 (P.f xHat)) :=
    (hf.continuous.tendsto xHat).comp hx_tend
  have hest : ∀ k, surrogateObj P xStar (ρ (φ k)) (x k, z k) ≤ P.obj xStar := fun k ↦ by
    have hval : surrogateObj P xStar (ρ (φ k)) (xStar, P.c xStar) = P.obj xStar := by
      simp [surrogateObj, GeneralizedProgram.obj_apply, add_comm]
    simpa [x, z, hval] using hp₀_min (φ k) hstar_mem
  have hgz_ne_top : ∀ k, P.g (z k) ≠ ⊤ := fun k htop ↦ by
    have hle := hest k
    simp only [surrogateObj, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
    exact (ne_of_lt (GeneralizedProgram.isFeasible_iff.1 hfeas)) hle
  have hgz_ne_bot : ∀ k, P.g (z k) ≠ ⊥ := fun k ↦ hg_prop.ne_bot (z k)
  have hest_real : ∀ k, P.f (x k) + (P.g (z k)).toReal + (ρ (φ k) / 2) * ‖P.c (x k) - z k‖ ^ 2 +
      (1 / 2 : ℝ) * ‖x k - xStar‖ ^ 2 ≤ P.f xStar + (P.g (P.c xStar)).toReal := fun k ↦ by
    have hle := hest k; rw [hφxStar_eq] at hle
    have hΦeq : surrogateObj P xStar (ρ (φ k)) (x k, z k) =
        (((P.g (z k)).toReal + (P.f (x k) + (ρ (φ k) / 2) * ‖P.c (x k) - z k‖ ^ 2 +
          (1 / 2 : ℝ) * ‖x k - xStar‖ ^ 2) : ℝ) : EReal) := by
      dsimp only [surrogateObj]
      conv_lhs => lhs; rw [← EReal.coe_toReal (hgz_ne_top k) (hgz_ne_bot k)]
      rw [← EReal.coe_add]
    rw [hΦeq, EReal.coe_le_coe_iff] at hle; linarith
  obtain ⟨xf_min, -, hxf_min⟩ := (isCompact_closedBall xStar δ).exists_isMinOn
    ⟨xStar, Metric.mem_closedBall_self hδ_pos.le⟩ hf.continuous.continuousOn
  obtain ⟨zg_min, -, hzg_min⟩ := (hg_lsc.lowerSemicontinuousOn _).exists_isMinOn
    ⟨P.c xStar, Metric.mem_closedBall_self zero_le_one⟩ (isCompact_closedBall (P.c xStar) 1)
  have hxf_bdd : ∀ k, P.f xf_min ≤ P.f (x k) := fun k ↦ hxf_min (hp₀_mem (φ k)).1
  have hgz_bddBelow : ∀ k, (P.g zg_min).toReal ≤ (P.g (z k)).toReal := fun k ↦ by
    have hle : P.g zg_min ≤ P.g (z k) := hzg_min (hp₀_mem (φ k)).2
    rwa [← EReal.coe_toReal (ne_top_of_le_ne_top (hgz_ne_top k) hle) (hg_prop.ne_bot zg_min),
      ← EReal.coe_toReal (hgz_ne_top k) (hgz_ne_bot k), EReal.coe_le_coe_iff] at hle
  have hc_eq_zHat : P.c xHat = zHat := by
    let C : ℝ := P.f xStar + (P.g (P.c xStar)).toReal - P.f xf_min - (P.g zg_min).toReal
    have hbound : ∀ k, ‖P.c (x k) - z k‖ ^ 2 ≤ 2 * max C 0 / ρ (φ k) := fun k ↦ by
      have hρ_pos : 0 < ρ (φ k) := by dsimp [ρ]; positivity
      have h4 : (ρ (φ k) / 2) * ‖P.c (x k) - z k‖ ^ 2 ≤ max C 0 :=
        (by nlinarith [hest_real k, hxf_bdd k, hgz_bddBelow k, sq_nonneg ‖x k - xStar‖] :
          (ρ (φ k) / 2) * ‖P.c (x k) - z k‖ ^ 2 ≤ C).trans (le_max_left C 0)
      rw [le_div_iff₀ hρ_pos]; linarith
    have hρ_tend : Tendsto (fun k ↦ ρ (φ k)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hnorm_tend : Tendsto (fun k ↦ ‖P.c (x k) - z k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hbound <| by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hρ_tend)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      (tendsto_nhds_unique (((hcx_tend.sub hz_tend).norm).pow 2) hnorm_tend)))
  let Mg : ℝ := P.f xStar + (P.g (P.c xStar)).toReal - P.f xf_min
  have hgz_le_Mg : ∀ k, P.g (z k) ≤ (Mg : EReal) := fun k ↦ by
    have hρ_nn : 0 ≤ ρ (φ k) / 2 := by dsimp [ρ]; positivity
    rw [← EReal.coe_toReal (hgz_ne_top k) (hgz_ne_bot k), EReal.coe_le_coe_iff]
    nlinarith [hest_real k, hxf_bdd k,
      mul_nonneg hρ_nn (sq_nonneg ‖P.c (x k) - z k‖), sq_nonneg ‖x k - xStar‖]
  obtain ⟨hgzHat_le, hgzHat_lsc⟩ :=
    toReal_liminf_le_of_lowerSemicontinuous hg_prop.ne_bot hg_lsc hz_tend hgz_le_Mg
  have hφ_le_xHat : P.f xStar + (P.g (P.c xStar)).toReal ≤ P.f xHat + (P.g zHat).toReal := by
    have hloc_xHat : P.obj xStar ≤ P.obj xHat := hloc xHat hpHat_mem.1
    rwa [hφxStar_eq, GeneralizedProgram.obj_apply, hc_eq_zHat,
      ← EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top Mg) hgzHat_le)
        (hg_prop.ne_bot zHat), ← EReal.coe_add, EReal.coe_le_coe_iff] at hloc_xHat
  have hxHat_eq : xHat = xStar := by
    have hsq_le_zero : (1 / 2 : ℝ) * ‖xHat - xStar‖ ^ 2 ≤ 0 := by
      by_contra hpos; rw [not_le] at hpos
      let ε : ℝ := ((1 / 2 : ℝ) * ‖xHat - xStar‖ ^ 2) / 3
      have hε : 0 < ε := by positivity
      have hev_f := hfx_tend.eventually (Ioi_mem_nhds (by linarith : P.f xHat - ε < P.f xHat))
      have hquad_tend : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖x k - xStar‖ ^ 2) atTop
          (𝓝 ((1 / 2 : ℝ) * ‖xHat - xStar‖ ^ 2)) :=
        tendsto_const_nhds.mul (((hx_tend.sub tendsto_const_nhds).norm).pow 2)
      have hev_q := hquad_tend.eventually
        (Ioi_mem_nhds (by linarith :
          (1 / 2 : ℝ) * ‖xHat - xStar‖ ^ 2 - ε < (1 / 2 : ℝ) * ‖xHat - xStar‖ ^ 2))
      obtain ⟨k, hkg, hkf, hkq⟩ := ((hgzHat_lsc ε hε).and (hev_f.and hev_q)).exists
      have hρ_nn : 0 ≤ ρ (φ k) / 2 := by dsimp [ρ]; positivity
      have h3ε : (1 / 2 : ℝ) * ‖xHat - xStar‖ ^ 2 = 3 * ε := by dsimp [ε]; ring
      linarith [hest_real k, mul_nonneg hρ_nn (sq_nonneg ‖P.c (x k) - z k‖)]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      (by nlinarith [sq_nonneg ‖xHat - xStar‖])))
  have hzHat_eq : zHat = P.c xStar := by rw [← hc_eq_zHat, hxHat_eq]
  rw [hxHat_eq] at hx_tend hfx_tend; rw [hzHat_eq] at hz_tend hgzHat_lsc
  have hgz_tend : Tendsto (fun k ↦ (P.g (z k)).toReal) atTop (𝓝 (P.g (P.c xStar)).toReal) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hgzHat_lsc (ε / 2) (half_pos hε)).and
      (hfx_tend.eventually (Ioi_mem_nhds (by linarith : P.f xStar - ε / 2 < P.f xStar))))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hlo, hf_lo⟩ := hN k hk
    have hρ_nn : 0 ≤ ρ (φ k) / 2 := by dsimp [ρ]; positivity
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hest_real k, mul_nonneg hρ_nn (sq_nonneg ‖P.c (x k) - z k‖),
      sq_nonneg ‖x k - xStar‖]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hx_tend.eventually (Metric.ball_mem_nhds xStar hδ_pos)).and
      (hz_tend.eventually (Metric.ball_mem_nhds (P.c xStar) zero_lt_one)))
  let xs : ℕ → E := fun k ↦ x (k + N)
  let zs : ℕ → F := fun k ↦ z (k + N)
  let ys : ℕ → F := fun k ↦ ρ (φ (k + N)) • (P.c (xs k) - zs k)
  have hshift : Tendsto (fun k : ℕ ↦ k + N) atTop atTop := tendsto_add_atTop_nat N
  have hxs_tend : Tendsto xs atTop (𝓝 xStar) := hx_tend.comp hshift
  have hzs_tend : Tendsto zs atTop (𝓝 (P.c xStar)) := hz_tend.comp hshift
  have hstat : ∀ k,
      gradient P.f (xs k) + (fderiv ℝ P.c (xs k)).adjoint (ys k) + (xs k - xStar) = 0 ∧
        ys k ∈ innerLimitingSubdiff P.g (zs k) := fun k ↦
    surrogateObj_interior_stationarity hf hc hg_prop
      (hN (k + N) (Nat.le_add_left N k)).1 (hN (k + N) (Nat.le_add_left N k)).2
      (hgz_ne_top (k + N)) (hp₀_min (φ (k + N)))
  rw [GeneralizedProgram.isAKKTStationary_iff]
  refine ⟨hfeas, xs, ys, zs, hxs_tend,
    attentiveTendsto_iff.2 ⟨hgxStar_ne_bot, hgxStar_ne_top, hzs_tend,
      Eventually.of_forall fun k ↦ ⟨hgz_ne_bot (k + N), hgz_ne_top (k + N)⟩,
      hgz_tend.comp hshift⟩, ?_, fun k ↦ (hstat k).2, ?_⟩
  · rw [show (fun k ↦ gradient P.f (xs k) + (fderiv ℝ P.c (xs k)).adjoint (ys k)) =
      fun k ↦ -(xs k - xStar) from funext fun k ↦ eq_neg_of_add_eq_zero_left (hstat k).1]
    have hlim : Tendsto (fun k ↦ -(xs k - xStar)) atTop (𝓝 (-(xStar - xStar))) :=
      (hxs_tend.sub tendsto_const_nhds).neg
    simpa only [sub_self, neg_zero] using hlim
  · have hcx_s : Tendsto (fun k ↦ P.c (xs k)) atTop (𝓝 (P.c xStar)) :=
      (hc.continuous.tendsto xStar).comp hxs_tend
    simpa only [sub_self] using hcx_s.sub hzs_tend

/-- Under `StandingAssumptions` on a finite-dimensional generalized program, every local minimizer
is asymptotically KKT-stationary. -/
theorem GeneralizedProgram.StandingAssumptions.isAKKTStationary_of_isLocalMin
    {P : GeneralizedProgram E F} {xStar : E}
    (hP : P.StandingAssumptions) (hmin : P.IsLocalMin xStar) : P.IsAKKTStationary xStar :=
  hmin.isAKKTStationary hP.contDiff_f hP.contDiff_c hP.proper_g hP.lsc_g

/-- Every AKKT-regular local minimizer of a finite-dimensional generalized program satisfying
`StandingAssumptions` is KKT-stationary. -/
theorem GeneralizedProgram.IsLocalMin.isKKTStationary_of_isAKKTRegular
    {P : GeneralizedProgram E F} {xStar : E} (hP : P.StandingAssumptions)
    (hmin : P.IsLocalMin xStar) (hreg : P.IsAKKTRegular xStar) : P.IsKKTStationary xStar :=
  hreg.isKKTStationary hP.contDiff_f (hP.isAKKTStationary_of_isLocalMin hmin)

end LocalMinAKKT

/-! ### Source Discrepancy Counterexample and Intended-Domain Nonconvex Witness -/

section CounterexampleAndWitness

private lemma isHighOrderProxBounded_of_nonneg {H : Type*} [SeminormedAddCommGroup H]
    {g : H → EReal} (hg : ∀ y, 0 ≤ g y) : IsHighOrderProxBounded g 2 := by
  refine ⟨1, zero_lt_one, 0, (EReal.bot_lt_coe 0).trans_le <| le_highOrderMoreauEnv_iff.2
    fun y ↦ ?_⟩
  rw [highOrderProxObj_apply]
  exact add_nonneg (hg y)
    (EReal.coe_nonneg.2 (by positivity : (0 : ℝ) ≤ ‖(0 : H) - y‖ ^ (2 : ℝ) / (2 * 1)))

private lemma innerLimitingSubdiff_zero_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (z : H) : innerLimitingSubdiff (fun _ : H ↦ (0 : EReal)) z = {0} := by
  ext v
  rw [mem_innerLimitingSubdiff_iff, show (fun _ : H ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal)
      from rfl, limitingSubdiff_coe_eq_singleton_of_contDiffAt (contDiffAt_const (c := (0 : ℝ))),
    fderiv_const_apply, mem_singleton_iff, mem_singleton_iff]
  exact ⟨fun hv ↦ innerSL_injective (by simpa using hv), fun hv ↦ by simp [hv]⟩

private lemma gradient_sub_one_sq (a : ℝ) : gradient (fun x : ℝ ↦ (x - 1) ^ 2) a = 2 * (a - 1) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 a := (hasDerivAt_id a).sub_const 1
  have hd : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (a - 1)) a := by
    convert h1.mul h1 using 1
    · ext x; simp [sq]
    · ring
  have hfd : HasFDerivAt (fun x : ℝ ↦ (x - 1) ^ 2)
      ((2 * (a - 1)) • ContinuousLinearMap.id ℝ ℝ) a := by convert hd.hasFDerivAt using 1; ext; simp
  rw [gradient, hfd.fderiv]; apply innerSL_injective
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]; ext; simp

/-- On $\mathbb{R}$, the generalized program $f(x) = (x - 1)^2$, $c(x) = x^2$, $g(z) = 0$
satisfies all `StandingAssumptions`, and the point $x^\ast = -1$ is both `IsAKKTRegular` and
`IsAKKTStationaryLiteral` (omitting $x_k \to x^\ast$, witnessed by the constant sequence $x_k = 1$
with $c(1) = c(-1) = 1$), yet $x^\ast = -1$ is not `IsKKTStationary`. -/
theorem exists_akktRegular_akktLiteral_not_kkt :
    ∃ (P : GeneralizedProgram ℝ ℝ) (xStar : ℝ), P.StandingAssumptions ∧ P.IsAKKTRegular xStar ∧
      P.IsAKKTStationaryLiteral xStar ∧ ¬ P.IsKKTStationary xStar := by
  let P : GeneralizedProgram ℝ ℝ :=
    { f := fun x ↦ (x - 1) ^ 2, c := fun x ↦ x ^ 2, g := fun _ ↦ (0 : EReal) }
  have hfeas_neg1 : P.IsFeasible (-1) := by
    rw [GeneralizedProgram.isFeasible_iff, GeneralizedProgram.obj_apply]
    simp only [P, add_zero]; exact EReal.coe_lt_top _
  refine ⟨P, -1, ?_, ?_, ?_, ?_⟩
  · refine ⟨(contDiff_id.sub contDiff_const).pow 2, contDiff_id.pow 2,
      ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩, lowerSemicontinuous_const,
      isHighOrderProxBounded_of_nonneg fun _ ↦ le_rfl, ?_,
      (iInf_le P.obj 1).trans_lt (by simp [P])⟩
    exact (EReal.bot_lt_coe 0).trans_le <| le_iInf fun x ↦ by
      simp only [GeneralizedProgram.obj_apply, P, add_zero]; exact EReal.coe_nonneg.2 (sq_nonneg _)
  · rw [GeneralizedProgram.isAKKTRegular_iff]
    refine ⟨hfeas_neg1, fun _ _ w wLim _ _ hw_mem hw_tend ↦ ?_⟩
    have hw_zero : ∀ k, w k = 0 := fun k ↦ by
      rcases GeneralizedProgram.mem_calM_iff.1 (hw_mem k) with ⟨yk, hyk, hwk⟩
      rw [innerLimitingSubdiff_zero_eq, mem_singleton_iff] at hyk
      rw [hyk, map_zero] at hwk; exact hwk.symm
    have hwLim_zero : wLim = 0 := by
      rw [funext hw_zero] at hw_tend; exact tendsto_nhds_unique hw_tend tendsto_const_nhds
    rw [GeneralizedProgram.mem_calM_iff]
    exact ⟨0, by rw [innerLimitingSubdiff_zero_eq]; exact mem_singleton 0, by simp [hwLim_zero]⟩
  · rw [GeneralizedProgram.isAKKTStationaryLiteral_iff]
    refine ⟨hfeas_neg1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, ?_, ?_, ?_, ?_⟩
    · rw [show P.c (-1) = 1 by norm_num [P]]
      exact attentiveTendsto_const (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
    · simp [show gradient P.f 1 = 0 by simpa [P] using gradient_sub_one_sq 1, map_zero]
    · intro _; rw [innerLimitingSubdiff_zero_eq]; exact mem_singleton 0
    · simp [show P.c 1 - 1 = 0 by norm_num [P]]
  · rw [GeneralizedProgram.isKKTStationary_iff]
    rintro ⟨yStar, h0, hy⟩
    rw [innerLimitingSubdiff_zero_eq, mem_singleton_iff] at hy
    rw [hy, map_zero, add_zero, show gradient P.f (-1) = -4 by
      have h := gradient_sub_one_sq (-1); norm_num at h; exact h] at h0
    norm_num at h0

/-- On `EuclideanSpace ℝ (Fin 2)` with $f(x) = (\|x\|^2 - 1)^2$, nonlinear
$c(x) = (x_0^2 - 1, x_1)$, and $g = \delta_{\{0\}}$, the objective $f$ is nonconvex and the point
$x^\ast = (1, 0)$ jointly satisfies `StandingAssumptions`, `IsLocalMin`, `IsAKKTRegular`, and
`IsKKTStationary`. -/
theorem exists_nonconvex_generalizedProgram_akktRegular_kkt :
    ∃ (P : GeneralizedProgram (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (xStar : EuclideanSpace ℝ (Fin 2)), ¬ ConvexOn ℝ Set.univ P.f ∧ P.StandingAssumptions ∧
      P.IsLocalMin xStar ∧ P.IsAKKTRegular xStar ∧ P.IsKKTStationary xStar := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let P : GeneralizedProgram E2 E2 :=
    { f := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
      c := fun x ↦ WithLp.toLp 2 ![x 0 ^ 2 - 1, x 1]
      g := charIndicator ({0} : Set E2) }
  let xStar : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have hxStar_0 : xStar 0 = 1 := by simp [xStar]
  have hxStar_1 : xStar 1 = 0 := by simp [xStar]
  have hxStar_norm : ‖xStar‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, hxStar_0, hxStar_1]
  have hc_xStar : P.c xStar = 0 := by ext i; fin_cases i <;> simp [P, hxStar_0, hxStar_1]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ P.f := fun hconv ↦ by
    have hmid := hconv.2 (mem_univ xStar) (mem_univ (-xStar))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • (-xStar) = 0 by rw [smul_neg, add_neg_cancel]]
      at hmid
    simp only [P, norm_zero, norm_neg, hxStar_norm, smul_eq_mul] at hmid; norm_num at hmid
  let p0 : E2 →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)
  let p1 : E2 →L[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)
  have hp0_apply : ∀ v : E2, p0 v = v 0 := fun _ ↦ rfl
  have hp1_apply : ∀ v : E2, p1 v = v 1 := fun _ ↦ rfl
  have hc_c1 : ContDiff ℝ 1 P.c := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
    fin_cases i
    · exact ((p0.contDiff.pow 2).sub contDiff_const : ContDiff ℝ 1 (fun x : E2 ↦ p0 x ^ 2 - 1))
    · exact (p1.contDiff : ContDiff ℝ 1 (fun x : E2 ↦ p1 x))
  have hobj_nonneg : ∀ x : E2, (0 : EReal) ≤ P.obj x := fun x ↦ by
    rw [GeneralizedProgram.obj_apply]
    exact add_nonneg (EReal.coe_nonneg.2 (sq_nonneg _)) (charIndicator_nonneg _ _)
  have hobj_xStar : P.obj xStar = 0 := by
    rw [GeneralizedProgram.obj_apply, hc_xStar,
      show P.g 0 = 0 from charIndicator_of_mem (mem_singleton 0),
      show P.f xStar = 0 by simp [P, hxStar_norm]]; simp
  have hSA : P.StandingAssumptions :=
    ⟨(((contDiff_norm_sq ℝ).sub contDiff_const).pow 2).of_le le_top, hc_c1,
      ⟨fun z ↦ charIndicator_ne_bot _ z, 0, by simp [P]⟩,
      lowerSemicontinuous_charIndicator_iff.2 isClosed_singleton,
      isHighOrderProxBounded_of_nonneg (charIndicator_nonneg _),
      (EReal.bot_lt_coe 0).trans_le (le_iInf hobj_nonneg),
      (iInf_le P.obj xStar).trans_lt (by rw [hobj_xStar]; exact EReal.coe_lt_top 0)⟩
  have hfeas_xStar : P.IsFeasible xStar := by
    rw [GeneralizedProgram.isFeasible_iff, hobj_xStar]; exact EReal.coe_lt_top 0
  have hmin : P.IsLocalMin xStar := by
    rw [GeneralizedProgram.isLocalMin_iff]
    exact ⟨hfeas_xStar, 1, zero_lt_one, fun x _ ↦ by rw [hobj_xStar]; exact hobj_nonneg x⟩
  let Lpi : E2 →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i : Fin 2 ↦
    match i with | ⟨0, _⟩ => (2 : ℝ) • p0 | ⟨1, _⟩ => p1
  let Lc : E2 →L[ℝ] E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp Lpi
  have hfd_c : HasFDerivAt P.c Lc xStar := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp xStar ?_
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · change HasFDerivAt (fun x : E2 ↦ p0 x ^ 2 - 1) ((2 : ℝ) • p0) xStar
      convert ((p0.hasFDerivAt (x := xStar)).pow 2).sub_const (1 : ℝ) using 1
      ext v; simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, hp0_apply, hxStar_0]
      ring
    · exact (p1.hasFDerivAt : HasFDerivAt (fun x : E2 ↦ p1 x) p1 xStar)
  have hsub_univ : innerLimitingSubdiff P.g 0 = Set.univ := by
    ext v; simp only [mem_innerLimitingSubdiff_iff, mem_univ, iff_true, P]
    apply frechetSubdiff_subset_limitingSubdiff
    rw [mem_frechetSubdiff_iff_exists_pos]
    refine ⟨by simp, by simp, fun _ _ ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
    by_cases hy : y = 0 <;> simp [hy]
  have hadj_surj : Function.Surjective (fderiv ℝ P.c xStar).adjoint := by
    rw [hfd_c.fderiv]; intro w
    refine ⟨WithLp.toLp 2 ![w 0 / 2, w 1], ext_inner_right ℝ fun v ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left,
      show Lc v = WithLp.toLp 2 ![2 * v 0, v 1] by
        ext i; fin_cases i <;> simp [Lc, Lpi, hp0_apply, hp1_apply],
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change 2 * v 0 * (w 0 / 2) + v 1 * w 1 = v 0 * w 0 + v 1 * w 1; ring
  have hcalM_univ : P.calM xStar (P.c xStar) = Set.univ := by
    rw [GeneralizedProgram.calM_def, hc_xStar, hsub_univ, Set.image_univ, hadj_surj.range_eq]
  have hreg : P.IsAKKTRegular xStar := by
    rw [GeneralizedProgram.isAKKTRegular_iff]
    exact ⟨hfeas_xStar, fun _ _ _ _ _ _ _ _ ↦ by rw [hcalM_univ]; exact mem_univ _⟩
  exact ⟨P, xStar, hnot_conv, hSA, hmin, hreg, hmin.isKKTStationary_of_isAKKTRegular hSA hreg⟩

end CounterexampleAndWitness

end Papers.arxiv_2302_00363
