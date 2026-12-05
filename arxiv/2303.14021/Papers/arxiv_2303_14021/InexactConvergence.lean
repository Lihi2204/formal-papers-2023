module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, Giovanni Bruccola, Gabriele
   Scrivanti, The Hung Tran, "Forward-Backward algorithms for weakly convex problems",
   arXiv:2303.14021 (v1), https://arxiv.org/abs/2303.14021. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14021.ProximalMapping

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Inexact Forward-Backward Descent Estimates and Tube Convergence Analysis

Formalizes Sections 5–6 and Appendices B–C of Bednarczuk, Bruccola, Scrivanti, and Tran,
*Forward-Backward algorithms for weakly convex problems* (`arXiv:2303.14021v1`,
`13_arxiv.tex`), inside `namespace Papers.arxiv_2303_14021`.

## Main declarations
* `prop_eps_FB_estimate`, `prop_eps_FB_estimate_toReal`, `prop_eps_FB_descent_quant`,
  `prop_eps_FB_decrease_ge`, `prop_eps_FB_decrease_gt`,
  `not_prop_eps_FB_strict_decrease_at_minimizer`, `rem_FB_estimate_antitone`,
  `rem_FB_estimate_converges`: Proposition 4 and Remark 4 descent and monotonicity estimates.
* `exists_stepSizeConditions`, `rem_tubeE`, `not_rem_tubeE_strict_at_boundary`,
  `stepSizeConditions_zero_iff`, `rem_exact_case`, `tubeUpper_zero_ne_critUpper_zero`:
  Assumption 2 non-vacuity, Remarks 5–6, and boundary/exact-radius counterexamples.
* `inexactContractionFactor`, `tubeLower_quad_eq`, `tubeUpper_quad_eq`,
  `fb_objective_diff_lower_bound`, `inexact_fb_raw_dist_sq_step`, `inexact_fb_dist_sq_step`,
  `lem_inthetube_const_of_isLocallySharp`, `lem_estimation_with_Et_of_isLocallySharp`,
  `lem_inthetube_const_upper`, `lem_inthetube_const_lower`, `lem_estimation_with_Et`:
  Lemmas 2–3 tube invariance and contraction (global and local sharpness).
* `exists_standing_hypotheses_theo_Et`, `theo_Et_constant_convergence_rate`,
  `theo_Et_constant_convergence_limsup`, `not_exists_strict_tube_inexactFBSeq`,
  `exists_infDist_le_tubeLower`, `theo_Et_constant_convergence_tendsto_zero`,
  `cor_eps_strong_conv_zero`: Theorem 1 (and standing-hypothesis witness), Corollary 1,
  open-annulus impossibility, inner-tube entry, and `ε = 0` convergence.

## Source correspondence
Anchored to `13_arxiv.tex` (`arXiv:2303.14021v1`):
`\label{prop:eps:FB estimate g-convex}` (`926`, Proposition 4), `\label{rem:FB estimate g-convex}`
(`989`, Remark 4), `\label{assu:conditions}` (`1005`), `\label{rem:tubeE}` (`1022`, Remark 5),
`\label{rem:exact_case}` (`1033`, Remark 6), `\label{lem:inthetube:const}` (`1092, 2270`, Lemma 2),
`\label{prop:estimation with Et}` (`1120, 2380`, Lemma 3), `\label{theo:Et constant convergence}`
(`1063`, Theorem 1; `exists_standing_hypotheses_theo_Et`), `\label{cor:eps:strong_conv}` (`1245`,
Corollary 1).

## Formalization notes
* Proposition 4 (`\eqref{eq:decrease}`, `13_arxiv.tex:941–946`, `arXiv:2303.14021v1`): strict `>`
  fails at fixed points (`x_{t+1} = x_t`, `ε_t = 0`;
  `not_prop_eps_FB_strict_decrease_at_minimizer`); repaired via `prop_eps_FB_decrease_ge` (`≤`) and
  `prop_eps_FB_decrease_gt` (`x_{t+1} ≠ x_t`).
* Remark 5 (`\label{rem:tubeE}`, `13_arxiv.tex:1022–1031`, `arXiv:2303.14021v1`): strict `E⁻ < E⁺`
  fails at the boundary `α = 2ε(ρ + 1) / (μ^2 - 2ε(ρ + 1))` where `E⁻ = E⁺`
  (`not_rem_tubeE_strict_at_boundary`); `rem_tubeE` characterizes `E⁻ < E⁺`.
* Remark 6 (`\label{rem:exact_case}`, `13_arxiv.tex:1045–1048`, `arXiv:2303.14021v1`): writes
  `E⁺ = τ_2(0) = 2μ / ρ` at `ε = 0`, whereas `E⁺ = 2μ / (ρ + 1) ≠ 2μ / ρ`
  (`tubeUpper_zero_ne_critUpper_zero`, `rem_exact_case`).
* Theorem 1 (Part 2) and Corollary 1 (`\eqref{eq:assu1}`, `13_arxiv.tex:1080–1086, 1245–1247`,
  `arXiv:2303.14021v1`): `∀ t ≥ t₀, E⁻ < dist(x_t, S) < E⁺` is impossible under the standing
  hypotheses (`not_exists_strict_tube_inexactFBSeq`); trajectories with `dist(x_{t₀}, S) < E⁺`
  reach `dist(x_t, S) ≤ E⁻` (`exists_infDist_le_tubeLower`), giving exact convergence at `ε = 0`
  (`theo_Et_constant_convergence_tendsto_zero`, `cor_eps_strong_conv_zero`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2303_14021
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 5: Proposition 4 and Remark 4 -/
private lemma compositeObjective_ne_top_of_ne_top {X : Type*} {f : X → EReal} (g : X → ℝ) {y : X}
    (hy : f y ≠ ⊤) : compositeObjective f g y ≠ ⊤ :=
  compositeObjective_apply f g y ▸ EReal.add_ne_top hy (EReal.coe_ne_top _)

section Proposition4
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {ρ Lg : ℝ} {f : X → EReal} {g : X → ℝ} {gradG : X → X} {α ε : ℕ → ℝ} {x : ℕ → X}
private lemma compositeObjective_ne_bot (hf : IsGammaRho ρ f) (g : X → ℝ) (y : X) :
    compositeObjective f g y ≠ ⊥ :=
  compositeObjective_apply f g y ▸ EReal.add_ne_bot_iff.2 ⟨hf.isProper.ne_bot y, EReal.coe_ne_bot _⟩
private lemma compositeObjective_toReal_eq (hf : IsGammaRho ρ f) (g : X → ℝ) {y : X}
    (hy : f y ≠ ⊤) : (compositeObjective f g y).toReal = (f y).toReal + g y := by
  conv_lhs => rw [compositeObjective_apply, ← EReal.coe_toReal hy (hf.isProper.ne_bot y),
    ← EReal.coe_add]
  exact EReal.toReal_coe _
private lemma compositeObjective_add_coe_le_iff (hf : IsGammaRho ρ f) (g : X → ℝ) {u v : X}
    (hu : f u ≠ ⊤) (hv : f v ≠ ⊤) {c : ℝ} :
    compositeObjective f g u + (c : EReal) ≤ compositeObjective f g v ↔
      (compositeObjective f g u).toReal + c ≤ (compositeObjective f g v).toReal := by
  conv_lhs => rw [← EReal.coe_toReal (compositeObjective_ne_top_of_ne_top g hu)
      (compositeObjective_ne_bot hf g u),
    ← EReal.coe_toReal (compositeObjective_ne_top_of_ne_top g hv)
      (compositeObjective_ne_bot hf g v), ← EReal.coe_add, EReal.coe_le_coe_iff]
private lemma smooth_convex_three_point_bound (hg_conv : ConvexOn ℝ univ g)
    (hg_lip : TauCeti.HasLipschitzGrad Lg g gradG) (u v y : X) :
    g v - g y - Lg / 2 * ‖u - v‖ ^ 2 ≤ -⟪gradG u, y - v⟫ := by
  have hsub0 := mem_proxEpsSubdiff_zero_of_hasFDerivAt (isWeaklyConvexEReal_of_isWeaklyConvexOn
    (PaperLib.Optimization.isWeaklyConvexOn_iff.2 ⟨le_rfl, hg_conv.congr fun _ _ ↦ by simp⟩))
    (hg_lip.hasFDerivAt u)
  have hdesc := (abs_le.1 (prop_subdiff_b_i convex_univ
    (PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hg_lip)
    (mem_univ v) (mem_univ u))).2
  rw [real_inner_comm (gradG u) (v - u), norm_sub_rev v u] at hdesc
  linarith [(mem_proxEpsSubdiff_coe_iff g).1 hsub0 y, show ⟪gradG u, y - u⟫ - ⟪gradG u, v - u⟫ =
    ⟪gradG u, y - v⟫ by rw [← inner_sub_right, sub_sub_sub_cancel_right]]
private lemma smooth_convex_lipschitz_upper (hg_conv : ConvexOn ℝ univ g)
    (hg_lip : TauCeti.HasLipschitzGrad Lg g gradG) (u v p : X) :
    g v - g p ≤ ⟪gradG u, v - p⟫ + Lg * ‖u - v‖ * ‖v - p‖ := by
  have hsub0 := mem_proxEpsSubdiff_zero_of_hasFDerivAt (isWeaklyConvexEReal_of_isWeaklyConvexOn
    (PaperLib.Optimization.isWeaklyConvexOn_iff.2 ⟨le_rfl, hg_conv.congr fun _ _ ↦ by simp⟩))
    (hg_lip.hasFDerivAt v)
  have hcs : ⟪gradG v - gradG u, v - p⟫ ≤ Lg * ‖u - v‖ * ‖v - p‖ :=
    (real_inner_le_norm _ _).trans (by
      rw [norm_sub_rev u v]
      exact mul_le_mul_of_nonneg_right (hg_lip.lipschitz v u) (norm_nonneg _))
  linarith [(mem_proxEpsSubdiff_coe_iff g).1 hsub0 p, hcs,
    show ⟪gradG v, v - p⟫ = ⟪gradG u, v - p⟫ + ⟪gradG v - gradG u, v - p⟫ by
      rw [← inner_add_left, add_sub_cancel],
    show ⟪gradG v, p - v⟫ = -⟪gradG v, v - p⟫ by
      rw [show p - v = -(v - p) by abel, inner_neg_right]]

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG` and
`IsInexactFBSeq f gradG α ε x`, one-step extended-real composite inequality against `y : X`. -/
theorem prop_eps_FB_estimate [CompleteSpace X] (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG α ε x) (t : ℕ) (y : X) :
    compositeObjective f g (x (t + 1)) +
      ((⟪(α t)⁻¹ • (x t - x (t + 1)), y - x (t + 1)⟫ - ρ / 2 * ‖y - x (t + 1)‖ ^ 2 -
        Lg / 2 * ‖x t - x (t + 1)‖ ^ 2 - ε t -
        Real.sqrt (2 * ε t / α t) * ‖y - x (t + 1)‖ : ℝ) : EReal) ≤
      compositeObjective f g y := by
  obtain ⟨hf, -, hg_conv, hg_lip, -⟩ := isFBProblem_iff.1 hp
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · rw [compositeObjective_apply f g y, hy_top, EReal.top_add_coe]; exact le_top
  have hx1_top := hseq.apply_ne_top (t + 1)
  obtain ⟨-, hε_all, hα_all, hprox_all⟩ := isInexactFBSeq_iff.1 hseq
  have hα := hα_all t
  obtain ⟨e, he_norm, hsub⟩ := cor_proxsub_2 hf (hε_all t) hα (hprox_all t)
  have hsub_y := (mem_proxEpsSubdiff_iff.1 hsub).2.2 y
  rw [← EReal.coe_toReal hx1_top (hf.isProper.ne_bot _),
    ← EReal.coe_toReal hy_top (hf.isProper.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff,
    show (α t)⁻¹ • (x t - α t • gradG (x t) - x (t + 1) - e) =
      (α t)⁻¹ • (x t - x (t + 1)) - gradG (x t) - (α t)⁻¹ • e by
        rw [show x t - α t • gradG (x t) - x (t + 1) - e =
          (x t - x (t + 1)) - α t • gradG (x t) - e by abel,
          smul_sub, smul_sub, inv_smul_smul₀ hα.ne'], inner_sub_left, inner_sub_left] at hsub_y
  have hmul : ‖e‖ ^ 2 ≤ 2 * α t * ε t := by
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * α t)).1 he_norm]
  have he_inv : (α t)⁻¹ * ‖e‖ ≤ Real.sqrt (2 * ε t / α t) := Real.le_sqrt_of_sq_le
    ((by field_simp : ((α t)⁻¹ * ‖e‖) ^ 2 = ‖e‖ ^ 2 / (α t) ^ 2).trans_le
      ((div_le_div_of_nonneg_right hmul (sq_nonneg _)).trans_eq (by field_simp)))
  have he_cs : ⟪(α t)⁻¹ • e, y - x (t + 1)⟫ ≤ Real.sqrt (2 * ε t / α t) * ‖y - x (t + 1)‖ :=
    (real_inner_le_norm _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα.le)]
      exact mul_le_mul_of_nonneg_right he_inv (norm_nonneg _))
  rw [compositeObjective_add_coe_le_iff hf g hx1_top hy_top,
    compositeObjective_toReal_eq hf g hx1_top, compositeObjective_toReal_eq hf g hy_top]
  linarith [smooth_convex_three_point_bound hg_conv hg_lip (x t) (x (t + 1)) y]

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG` and
`IsInexactFBSeq f gradG α ε x`, real-valued difference form of the one-step composite bound. -/
theorem prop_eps_FB_estimate_toReal [CompleteSpace X] (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG α ε x) (t : ℕ) {y : X} (hy : f y ≠ ⊤) :
    ⟪(α t)⁻¹ • (x t - x (t + 1)), y - x (t + 1)⟫ - ρ / 2 * ‖y - x (t + 1)‖ ^ 2 -
      Lg / 2 * ‖x t - x (t + 1)‖ ^ 2 - ε t - Real.sqrt (2 * ε t / α t) * ‖y - x (t + 1)‖ ≤
      (compositeObjective f g y).toReal - (compositeObjective f g (x (t + 1))).toReal := by
  linarith [(compositeObjective_add_coe_le_iff (isFBProblem_iff.1 hp).1 g
    (hseq.apply_ne_top (t + 1)) hy).1 (prop_eps_FB_estimate hp hseq t y)]

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG` and
`IsInexactFBSeq f gradG α ε x`, quantitative one-step composite decrease at `y = x t`. -/
theorem prop_eps_FB_descent_quant [CompleteSpace X] (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG α ε x) (t : ℕ) :
    (1 / α t - ρ / 2 - Lg / 2) * ‖x t - x (t + 1)‖ ^ 2 - ε t -
      Real.sqrt (2 * ε t / α t) * ‖x t - x (t + 1)‖ ≤
      (compositeObjective f g (x t)).toReal - (compositeObjective f g (x (t + 1))).toReal := by
  have h := prop_eps_FB_estimate_toReal hp hseq t (hseq.apply_ne_top t)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_eq_one_div] at h; linarith

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`,
`IsInexactFBSeq f gradG α ε x`, and `ρ + Lg < 2 / α t`, non-strict one-step decrease bound. -/
theorem prop_eps_FB_decrease_ge [CompleteSpace X] (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG α ε x) {t : ℕ} (hstep : ρ + Lg < 2 / α t) :
    -ε t - Real.sqrt (2 * ε t / α t) * ‖x t - x (t + 1)‖ ≤
      (compositeObjective f g (x t)).toReal - (compositeObjective f g (x (t + 1))).toReal := by
  have : 0 < 1 / α t - ρ / 2 - Lg / 2 := by linarith [show 2 / α t = 2 * (1 / α t) by ring]
  nlinarith [prop_eps_FB_descent_quant hp hseq t, sq_nonneg ‖x t - x (t + 1)‖]

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsInexactFBSeq f gradG α ε x`,
`ρ + Lg < 2 / α t`, and `x (t + 1) ≠ x t`, strict one-step composite decrease bound. -/
theorem prop_eps_FB_decrease_gt [CompleteSpace X] (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG α ε x) {t : ℕ} (hstep : ρ + Lg < 2 / α t)
    (hne : x (t + 1) ≠ x t) :
    -ε t - Real.sqrt (2 * ε t / α t) * ‖x t - x (t + 1)‖ <
      (compositeObjective f g (x t)).toReal - (compositeObjective f g (x (t + 1))).toReal := by
  have : 0 < 1 / α t - ρ / 2 - Lg / 2 := by linarith [show 2 / α t = 2 * (1 / α t) by ring]
  nlinarith [prop_eps_FB_descent_quant hp hseq t,
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))]

/-- On `ℝ`, there exist `IsFBProblem ρ Lg f g gradG` and an exact stationary trajectory
`IsInexactFBSeq f gradG α ε x` satisfying `∀ t, ρ + Lg < 2 / α t` where strict decrease fails. -/
theorem not_prop_eps_FB_strict_decrease_at_minimizer :
    ∃ (ρ Lg : ℝ) (f : ℝ → EReal) (g gradG : ℝ → ℝ) (α ε x : ℕ → ℝ),
      IsFBProblem ρ Lg f g gradG ∧ IsInexactFBSeq f gradG α ε x ∧ (∀ t : ℕ, ρ + Lg < 2 / α t) ∧
        ¬ (-ε 0 - Real.sqrt (2 * ε 0 / α 0) * ‖x 0 - x 1‖ <
            (compositeObjective f g (x 0)).toReal - (compositeObjective f g (x 1)).toReal) := by
  let f : ℝ → EReal := fun z ↦ (absQuadPenalty 0 0 z : EReal)
  refine ⟨2, 0, f, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_,
    fun _ ↦ by norm_num, by simp [compositeObjective_apply, f, absQuadPenalty_apply]⟩
  · refine isFBProblem_iff.2 ⟨isGammaRho_absQuadPenalty 0 0,
      ⟨0, fun z ↦ EReal.coe_le_coe_iff.2 (abs_nonneg _)⟩, convexOn_const 0 convex_univ,
      TauCeti.hasLipschitzGrad_iff.2 ⟨le_rfl, fun z ↦ by simpa using hasFDerivAt_const (0 : ℝ) z,
        fun _ _ ↦ by simp⟩, ⟨0, mem_solutionSet_iff.2 fun z ↦ ?_⟩⟩
    simp only [compositeObjective_apply, f, absQuadPenalty_apply, sub_zero, mul_zero, abs_zero,
      EReal.coe_zero, add_zero]
    exact EReal.coe_nonneg.2 (abs_nonneg _)
  · refine isInexactFBSeq_iff.2 ⟨by simp [f], fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦
      mem_epsProxSet_iff.2 (isEpsSolution_iff.2 ⟨by simp [f], by simp [f], fun z ↦ ?_⟩)⟩
    simp only [f, absQuadPenalty_apply, sub_zero, smul_zero, mul_zero, abs_zero, norm_zero,
      EReal.coe_zero, zero_add, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [abs_nonneg (z * z), show (0 : ℝ) ≤ ‖z‖ ^ 2 / (2 * (1 / 2)) by positivity]

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG` and `IsInexactFBSeq` with
`ε t = 0` and `ρ + Lg < 2 / α t`, `(compositeObjective f g (x t)).toReal` is antitone and strictly
decreases at non-stationary steps. -/
theorem rem_FB_estimate_antitone [CompleteSpace X] (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG α ε x) (hε : ∀ t, ε t = 0) (hstep : ∀ t, ρ + Lg < 2 / α t) :
    Antitone (fun t ↦ (compositeObjective f g (x t)).toReal) ∧
      ∀ t, x (t + 1) ≠ x t →
        (compositeObjective f g (x (t + 1))).toReal < (compositeObjective f g (x t)).toReal := by
  refine ⟨antitone_nat_of_succ_le fun t ↦ ?_, fun t hne ↦ ?_⟩
  · have h := prop_eps_FB_decrease_ge hp hseq (hstep t)
    rw [hε t] at h; simp only [neg_zero, mul_zero, zero_div, Real.sqrt_zero] at h; linarith
  · have h := prop_eps_FB_decrease_gt hp hseq (hstep t) hne
    rw [hε t] at h; simp only [neg_zero, mul_zero, zero_div, Real.sqrt_zero] at h; linarith

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG` and `IsInexactFBSeq` with
`ε t = 0` and `ρ + Lg < 2 / α t`, `(compositeObjective f g (x t)).toReal` converges to a finite
limit. -/
theorem rem_FB_estimate_converges [CompleteSpace X] (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG α ε x) (hε : ∀ t, ε t = 0) (hstep : ∀ t, ρ + Lg < 2 / α t) :
    ∃ v : ℝ, Tendsto (fun t ↦ (compositeObjective f g (x t)).toReal) atTop (𝓝 v) := by
  obtain ⟨hf, -, -, -, ⟨xStar, hxStar⟩⟩ := isFBProblem_iff.1 hp
  obtain ⟨-, hs_top⟩ := finite_of_mem_solutionSet hp.isGammaRho_compositeObjective.isProper hxStar
  have hxStar_top : f xStar ≠ ⊤ :=
    fun ht ↦ hs_top (by rw [compositeObjective_apply, ht, EReal.top_add_coe])
  refine ⟨_, tendsto_atTop_ciInf (rem_FB_estimate_antitone hp hseq hε hstep).1
    ⟨(compositeObjective f g xStar).toReal, fun _ ⟨t, h⟩ ↦ h ▸ ?_⟩⟩
  linarith [(compositeObjective_add_coe_le_iff hf g hxStar_top (hseq.apply_ne_top t) (c := 0)).1
    (by simpa using mem_solutionSet_iff.1 hxStar (x t))]
end Proposition4

/-! ### Assumption 2 non-vacuity and Remarks 5 & 6 -/
section TubeProperties
variable {μ ρ Lg ε α : ℝ}
private lemma stepSizeConditions_denom_pos (hρ : 0 ≤ ρ) (hc : StepSizeConditions μ ρ Lg ε α) :
    0 < μ ^ 2 - 2 * ε * (ρ + 1) := by
  have hmin_le : min (1 / (Lg + 1)) (1 / (ρ + 2)) ≤ 1 :=
    (min_le_right _ _).trans ((div_le_one (by linarith)).2 (by linarith))
  have h1 : ε < μ ^ 2 / (2 * (ρ + 1)) := lt_of_lt_of_le (stepSizeConditions_iff.1 hc).2.2.1
    ((mul_le_mul_of_nonneg_left hmin_le (div_nonneg (sq_nonneg μ) (by linarith))).trans_eq
      (mul_one _))
  linarith [(lt_div_iff₀ (by linarith : 0 < 2 * (ρ + 1))).1 h1]
private lemma stepSizeConditions_disc_nonneg (hρ : 0 ≤ ρ) (hc : StepSizeConditions μ ρ Lg ε α) :
    0 ≤ μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α) := by
  obtain ⟨-, hα, -, hα_ge, -⟩ := stepSizeConditions_iff.1 hc
  have hmul := (div_le_iff₀ (stepSizeConditions_denom_pos hρ hc)).1 hα_ge
  have hrew : 2 * ε * (ρ + 1) * ((α + 1) / α) ≤ μ ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hα]; linarith
  linarith
private lemma tubeLower_nonneg (hμ : 0 < μ) (hρ : 0 ≤ ρ) (hc : StepSizeConditions μ ρ Lg ε α) :
    0 ≤ tubeLower μ ρ ε α := by
  obtain ⟨hε0, hα, -⟩ := stepSizeConditions_iff.1 hc
  have hnn : 0 ≤ 2 * ε * (ρ + 1) * ((α + 1) / α) := by positivity
  have hsqrt := (Real.sqrt_le_sqrt (by linarith : μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α) ≤ μ ^ 2))
    |>.trans_eq (Real.sqrt_sq hμ.le)
  rw [tubeLower_def]; exact div_nonneg (by linarith) (by linarith)
private lemma tubeLower_le_tubeUpper (hρ : 0 ≤ ρ) : tubeLower μ ρ ε α ≤ tubeUpper μ ρ ε α := by
  rw [tubeLower_def, tubeUpper_def]
  have hs := Real.sqrt_nonneg (μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α))
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)
private lemma tubeUpper_nonneg (hμ : 0 < μ) (hρ : 0 ≤ ρ) (hc : StepSizeConditions μ ρ Lg ε α) :
    0 ≤ tubeUpper μ ρ ε α :=
  (tubeLower_nonneg hμ hρ hc).trans (tubeLower_le_tubeUpper hρ)
private lemma tubeLower_lt_tubeUpper_iff (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hden : 0 < μ ^ 2 - 2 * ε * (ρ + 1)) :
    tubeLower μ ρ ε α < tubeUpper μ ρ ε α ↔
      2 * ε * (ρ + 1) / (μ ^ 2 - 2 * ε * (ρ + 1)) < α := by
  set Δt : ℝ := μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α)
  rw [tubeLower_def, tubeUpper_def, div_lt_div_iff_of_pos_right (by linarith : 0 < ρ + 1),
    show (μ - Real.sqrt Δt < μ + Real.sqrt Δt) ↔ 0 < Real.sqrt Δt by
      constructor <;> intro h <;> linarith, Real.sqrt_pos, div_lt_iff₀ hden,
    show Δt = (α * (μ ^ 2 - 2 * ε * (ρ + 1)) - 2 * ε * (ρ + 1)) / α by
      dsimp [Δt]; have := hα.ne'; field_simp; ring, div_pos_iff_of_pos_right hα]
  constructor <;> intro h <;> linarith

/-- For `0 < μ`, `0 ≤ ρ`, and `0 ≤ Lg`, there exist `ε > 0` and `α > 0` satisfying
`StepSizeConditions μ ρ Lg ε α` and `tubeLower μ ρ ε α < tubeUpper μ ρ ε α`. -/
theorem exists_stepSizeConditions (hμ : 0 < μ) (hρ : 0 ≤ ρ) (hLg : 0 ≤ Lg) :
    ∃ ε > 0, ∃ α > 0, StepSizeConditions μ ρ Lg ε α ∧ tubeLower μ ρ ε α < tubeUpper μ ρ ε α := by
  let α : ℝ := 1 / (2 * (ρ + Lg + 2))
  let B₁ : ℝ := μ ^ 2 / (2 * (ρ + 1)) * min (1 / (Lg + 1)) (1 / (ρ + 2))
  let B₂ : ℝ := α * μ ^ 2 / (2 * (ρ + 1) * (α + 1))
  let ε : ℝ := min B₁ B₂ / 2
  have hα_pos : 0 < α := by positivity
  have hmin_pos : 0 < min B₁ B₂ :=
    lt_min (mul_pos (by positivity) (lt_min (by positivity) (by positivity))) (by positivity)
  have hε_pos : 0 < ε := by positivity
  have hε_lt₁ : ε < B₁ := by change min B₁ B₂ / 2 < B₁; linarith [min_le_left B₁ B₂]
  have hkey := (lt_div_iff₀ (by positivity : 0 < 2 * (ρ + 1) * (α + 1))).1
    (by change min B₁ B₂ / 2 < B₂; linarith [min_le_right B₁ B₂] : ε < B₂)
  have hden : 0 < μ ^ 2 - 2 * ε * (ρ + 1) := by nlinarith [mul_pos hε_pos (by linarith : 0 < ρ + 1)]
  have hα_lt : 2 * ε * (ρ + 1) / (μ ^ 2 - 2 * ε * (ρ + 1)) < α := (div_lt_iff₀ hden).2 (by linarith)
  refine ⟨ε, hε_pos, α, hα_pos, stepSizeConditions_iff.2 ⟨hε_pos.le, hα_pos, hε_lt₁, hα_lt.le,
    ?_, ?_⟩, (tubeLower_lt_tubeUpper_iff hρ hα_pos hden).2 hα_lt⟩ <;>
    (change 1 / (2 * (ρ + Lg + 2)) * _ < 1; rw [one_div_mul_eq_div, div_lt_one (by linarith)]
     linarith)

/-- Under `0 < μ`, `0 < ρ`, and `StepSizeConditions μ ρ Lg ε α`, the tube radii satisfy
`0 ≤ tubeLower ≤ tubeUpper`,
`tubeLower < tubeUpper ↔ 2 * ε * (ρ + 1) / (μ ^ 2 - 2 * ε * (ρ + 1)) < α`, and
`[tubeLower, tubeUpper] ⊆ [critLower μ (ρ / 2) ε, critUpper μ (ρ / 2) ε]`. -/
theorem rem_tubeE (hμ : 0 < μ) (hρ : 0 < ρ) (hc : StepSizeConditions μ ρ Lg ε α) :
    0 ≤ tubeLower μ ρ ε α ∧ tubeLower μ ρ ε α ≤ tubeUpper μ ρ ε α ∧
      (tubeLower μ ρ ε α < tubeUpper μ ρ ε α ↔
        2 * ε * (ρ + 1) / (μ ^ 2 - 2 * ε * (ρ + 1)) < α) ∧
      critLower μ (ρ / 2) ε ≤ tubeLower μ ρ ε α ∧ tubeUpper μ ρ ε α ≤ critUpper μ (ρ / 2) ε := by
  have hdisc_t := stepSizeConditions_disc_nonneg hρ.le hc
  obtain ⟨hε0, hα, -⟩ := stepSizeConditions_iff.1 hc
  set Δt : ℝ := μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α); set Δc : ℝ := μ ^ 2 - 4 * (ρ / 2) * ε
  have hα_ratio : 1 ≤ (α + 1) / α := by rw [le_div_iff₀ hα]; linarith
  have hΔ_le : Δt ≤ Δc := by
    have := mul_le_mul_of_nonneg_left hα_ratio (by positivity : 0 ≤ 2 * ε * (ρ + 1))
    dsimp only [Δt, Δc]; nlinarith
  have hsqrt_le : Real.sqrt Δt ≤ Real.sqrt Δc := Real.sqrt_le_sqrt hΔ_le
  have hρ1 : 0 < ρ + 1 := by linarith
  refine ⟨tubeLower_nonneg hμ hρ.le hc, tubeLower_le_tubeUpper hρ.le,
    tubeLower_lt_tubeUpper_iff hρ.le hα (stepSizeConditions_denom_pos hρ.le hc), ?_, ?_⟩
  · rw [critLower_def, tubeLower_def, show 2 * (ρ / 2) = ρ by ring]
    have hden_c : 0 < μ + Real.sqrt Δc := by linarith [Real.sqrt_nonneg Δc]
    have hden_t : 0 < μ + Real.sqrt Δt := by linarith [Real.sqrt_nonneg Δt]
    rw [show (μ - Real.sqrt Δc) / ρ = 2 * ε / (μ + Real.sqrt Δc) by
        rw [div_eq_div_iff hρ.ne' hden_c.ne']
        linear_combination -(Real.mul_self_sqrt (by linarith : 0 ≤ Δc)),
      show (μ - Real.sqrt Δt) / (ρ + 1) = 2 * ε * ((α + 1) / α) / (μ + Real.sqrt Δt) by
        rw [div_eq_div_iff hρ1.ne' hden_t.ne']; linear_combination -(Real.mul_self_sqrt hdisc_t)]
    exact (div_le_div_of_nonneg_right (by nlinarith) hden_c.le).trans
      (div_le_div_of_nonneg_left (by positivity) hden_t (by linarith))
  · rw [tubeUpper_def, critUpper_def, show 2 * (ρ / 2) = ρ by ring]
    exact (div_le_div_of_nonneg_right (by linarith) hρ1.le).trans
      (div_le_div_of_nonneg_left (by positivity) hρ (by linarith))

/-- At `μ = 4, ρ = 1, Lg = 0, ε = 1, α = 1 / 3`, `StepSizeConditions μ ρ Lg ε α` holds while
`tubeLower μ ρ ε α = tubeUpper μ ρ ε α`, disproving unconditional strict separation. -/
theorem not_rem_tubeE_strict_at_boundary :
    ∃ μ ρ Lg ε α : ℝ, 0 < μ ∧ 0 < ρ ∧ 0 ≤ Lg ∧ 0 < ε ∧ StepSizeConditions μ ρ Lg ε α ∧
      tubeLower μ ρ ε α = tubeUpper μ ρ ε α ∧ ¬ (tubeLower μ ρ ε α < tubeUpper μ ρ ε α) := by
  refine ⟨4, 1, 0, 1, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [stepSizeConditions_iff]; norm_num
  all_goals rw [tubeLower_def, tubeUpper_def]; norm_num

/-- For `0 < μ`, `0 ≤ ρ`, and `0 ≤ Lg`, `StepSizeConditions μ ρ Lg 0 α` is equivalent to
`0 < α ∧ α * Lg < 1 ∧ α * (ρ + 1) < 1`. -/
theorem stepSizeConditions_zero_iff (hμ : 0 < μ) (hρ : 0 ≤ ρ) (hLg : 0 ≤ Lg) :
    StepSizeConditions μ ρ Lg 0 α ↔ 0 < α ∧ α * Lg < 1 ∧ α * (ρ + 1) < 1 := by
  rw [stepSizeConditions_iff]
  have hε_bound : (0 : ℝ) < μ ^ 2 / (2 * (ρ + 1)) * min (1 / (Lg + 1)) (1 / (ρ + 2)) :=
    mul_pos (by positivity) (lt_min (by positivity) (by positivity))
  simp only [le_refl, true_and, hε_bound, mul_zero, zero_mul, sub_zero, zero_div]
  exact ⟨fun ⟨hα, _, h1, h2⟩ ↦ ⟨hα, h1, h2⟩, fun ⟨hα, h1, h2⟩ ↦ ⟨hα, hα.le, h1, h2⟩⟩

/-- Under `0 < μ`, `0 < ρ`, `0 ≤ Lg`, and `StepSizeConditions μ ρ Lg 0 α`, one has
`α * (ρ + Lg) < 2`, `ρ + Lg < 2 / α`, `tubeLower μ ρ 0 α = 0`,
`tubeUpper μ ρ 0 α = 2 * μ / (ρ + 1)`, `critLower μ (ρ / 2) 0 = 0`, and
`critUpper μ (ρ / 2) 0 = 2 * μ / ρ`. -/
theorem rem_exact_case (hμ : 0 < μ) (hρ : 0 < ρ) (hLg : 0 ≤ Lg)
    (hc : StepSizeConditions μ ρ Lg 0 α) :
    α * (ρ + Lg) < 2 ∧ ρ + Lg < 2 / α ∧ tubeLower μ ρ 0 α = 0 ∧
      tubeUpper μ ρ 0 α = 2 * μ / (ρ + 1) ∧ critLower μ (ρ / 2) 0 = 0 ∧
      critUpper μ (ρ / 2) 0 = 2 * μ / ρ := by
  obtain ⟨hα, hαLg, hαρ1⟩ := (stepSizeConditions_zero_iff hμ hρ.le hLg).1 hc
  refine ⟨by nlinarith, (lt_div_iff₀ hα).2 (by nlinarith),
    by rw [tubeLower_def]; simp [Real.sqrt_sq hμ.le], ?_,
    by rw [critLower_def]; simp [Real.sqrt_sq hμ.le], ?_⟩
  · rw [tubeUpper_def]; simp only [mul_zero, zero_mul, sub_zero, Real.sqrt_sq hμ.le]; ring
  · rw [critUpper_def]; simp only [mul_zero, sub_zero, Real.sqrt_sq hμ.le]; ring

/-- For `0 < μ` and `0 < ρ`, `tubeUpper μ ρ 0 α = 2 * μ / (ρ + 1)` is distinct from
`critUpper μ (ρ / 2) 0 = 2 * μ / ρ`. -/
theorem tubeUpper_zero_ne_critUpper_zero (hμ : 0 < μ) (hρ : 0 < ρ) :
    tubeUpper μ ρ 0 α ≠ critUpper μ (ρ / 2) 0 := by
  rw [tubeUpper_def, critUpper_def, show 2 * (ρ / 2) = ρ by ring]
  simp only [mul_zero, zero_mul, sub_zero, Real.sqrt_sq hμ.le]
  exact fun heq ↦ by linarith [(div_eq_div_iff (by linarith : ρ + 1 ≠ 0) hρ.ne').1 heq]
end TubeProperties

/-! ### Section 6 & Appendices B, C: Tube preservation, contraction, Theorem 1, and Corollary 1 -/
/-- State-dependent contraction factor `1 - α * ρ - α + 2 * α * μ / (d + tubeLower μ ρ ε α)`
governing squared distance decay toward the inner tube radius. -/
def inexactContractionFactor (μ ρ ε α d : ℝ) : ℝ :=
  1 - α * ρ - α + 2 * α * μ / (d + tubeLower μ ρ ε α)

/-- Definitional unfolding of `inexactContractionFactor`. -/
theorem inexactContractionFactor_def (μ ρ ε α d : ℝ) :
    inexactContractionFactor μ ρ ε α d =
      1 - α * ρ - α + 2 * α * μ / (d + tubeLower μ ρ ε α) := rfl
private lemma quad_eq_of_sq {μ ρ ε α s : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hs2 : s ^ 2 = μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α)) :
    (1 - α * ρ - α) * ((μ + s) / (ρ + 1)) ^ 2 + 2 * α * μ * ((μ + s) / (ρ + 1)) -
      2 * (α + 1) * ε = ((μ + s) / (ρ + 1)) ^ 2 := by
  have hρ1 : ρ + 1 ≠ 0 := by linarith
  have hα0 : α ≠ 0 := hα.ne'
  have hs2' : α * s ^ 2 = α * μ ^ 2 - 2 * ε * (ρ + 1) * (α + 1) := by rw [hs2]; field_simp
  field_simp; linear_combination -(ρ + 1) * hs2'

/-- For `0 ≤ ρ` and `StepSizeConditions μ ρ Lg ε α`, the inner tube radius `E = tubeLower μ ρ ε α`
satisfies `(1 - α * ρ - α) * E ^ 2 + 2 * α * μ * E - 2 * (α + 1) * ε = E ^ 2`. -/
theorem tubeLower_quad_eq {μ ρ Lg ε α : ℝ} (hρ : 0 ≤ ρ) (hc : StepSizeConditions μ ρ Lg ε α) :
    (1 - α * ρ - α) * (tubeLower μ ρ ε α) ^ 2 + 2 * α * μ * tubeLower μ ρ ε α -
      2 * (α + 1) * ε = (tubeLower μ ρ ε α) ^ 2 := by
  have h := quad_eq_of_sq (μ := μ) (ρ := ρ) (ε := ε) (α := α)
    (s := -Real.sqrt (μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α))) hρ (stepSizeConditions_iff.1 hc).2.1
    (by rw [neg_sq, Real.sq_sqrt (stepSizeConditions_disc_nonneg hρ hc)])
  simpa only [tubeLower_def, sub_eq_add_neg] using h

/-- For `0 ≤ ρ` and `StepSizeConditions μ ρ Lg ε α`, the outer tube radius `E = tubeUpper μ ρ ε α`
satisfies `(1 - α * ρ - α) * E ^ 2 + 2 * α * μ * E - 2 * (α + 1) * ε = E ^ 2`. -/
theorem tubeUpper_quad_eq {μ ρ Lg ε α : ℝ} (hρ : 0 ≤ ρ) (hc : StepSizeConditions μ ρ Lg ε α) :
    (1 - α * ρ - α) * (tubeUpper μ ρ ε α) ^ 2 + 2 * α * μ * tubeUpper μ ρ ε α -
      2 * (α + 1) * ε = (tubeUpper μ ρ ε α) ^ 2 :=
  tubeUpper_def μ ρ ε α ▸ quad_eq_of_sq hρ (stepSizeConditions_iff.1 hc).2.1
    (Real.sq_sqrt (stepSizeConditions_disc_nonneg hρ hc))
private lemma le_infDist_sq_of_forall_mem {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) {c : ℝ} {z : X} (h : ∀ y ∈ S, c ≤ dist z y ^ 2) :
    c ≤ Metric.infDist z S ^ 2 := by
  rcases le_or_gt c 0 with hc0 | hc_pos
  · exact hc0.trans (sq_nonneg _)
  · exact (Real.sq_sqrt hc_pos.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg c)
      ((Metric.le_infDist hS).2 fun y hy ↦ Real.sqrt_le_iff.2 ⟨dist_nonneg, h y hy⟩) 2)
private lemma dist_le_root_of_quad_step {μ ρ Lg ε α d1 dt E : ℝ}
    (hμ : 0 < μ) (hc : StepSizeConditions μ ρ Lg ε α) (hd1 : 0 ≤ d1) (hdt : 0 ≤ dt)
    (hE : 0 ≤ E) (hdt_le : dt ≤ E)
    (hroot : (1 - α * ρ - α) * E ^ 2 + 2 * α * μ * E - 2 * (α + 1) * ε = E ^ 2)
    (hstep : (1 - α * ρ - α) * d1 ^ 2 + 2 * α * μ * d1 - 2 * (α + 1) * ε ≤ dt ^ 2) : d1 ≤ E := by
  obtain ⟨-, hα, -, -, -, hαρ1⟩ := stepSizeConditions_iff.1 hc
  have hdt_sq := pow_le_pow_left₀ hdt hdt_le 2
  have hprod : ((1 - α * ρ - α) * (d1 + E) + 2 * α * μ) * (d1 - E) ≤ 0 := by nlinarith
  have hpos : 0 < (1 - α * ρ - α) * (d1 + E) + 2 * α * μ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - α * ρ - α) (by linarith : 0 ≤ d1 + E)]
  by_contra hgt; nlinarith [show 0 < d1 - E by linarith]
private lemma tubeLower_add_tubeUpper (μ ρ ε α : ℝ) :
    tubeLower μ ρ ε α + tubeUpper μ ρ ε α = 2 * μ / (ρ + 1) := by
  rw [tubeLower_def, tubeUpper_def]; ring
private lemma one_le_inexactContractionFactor {μ ρ ε α d : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hd_pos : 0 < d + tubeLower μ ρ ε α) (hd_le : d ≤ tubeUpper μ ρ ε α) :
    1 ≤ inexactContractionFactor μ ρ ε α d := by
  have hb := (le_div_iff₀' (by linarith : 0 < ρ + 1)).1
    (by linarith [tubeLower_add_tubeUpper μ ρ ε α] : d + tubeLower μ ρ ε α ≤ 2 * μ / (ρ + 1))
  rw [inexactContractionFactor_def]
  linarith [(le_div_iff₀ hd_pos).2 (by nlinarith :
    α * (ρ + 1) * (d + tubeLower μ ρ ε α) ≤ 2 * α * μ)]
private lemma one_lt_inexactContractionFactor {μ ρ ε α d : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hd_pos : 0 < d + tubeLower μ ρ ε α) (hd_lt : d < tubeUpper μ ρ ε α) :
    1 < inexactContractionFactor μ ρ ε α d := by
  have hb := (lt_div_iff₀' (by linarith : 0 < ρ + 1)).1
    (by linarith [tubeLower_add_tubeUpper μ ρ ε α] : d + tubeLower μ ρ ε α < 2 * μ / (ρ + 1))
  rw [inexactContractionFactor_def]
  linarith [(lt_div_iff₀ hd_pos).2 (by nlinarith :
    α * (ρ + 1) * (d + tubeLower μ ρ ε α) < 2 * α * μ)]
private lemma inexactContractionFactor_mul_sub_sq {μ ρ ε α d : ℝ}
    (hd_pos : 0 < d + tubeLower μ ρ ε α) :
    inexactContractionFactor μ ρ ε α d * (d ^ 2 - tubeLower μ ρ ε α ^ 2) =
      (1 - α * ρ - α) * (d ^ 2 - tubeLower μ ρ ε α ^ 2) + 2 * α * μ * (d - tubeLower μ ρ ε α) := by
  set E := tubeLower μ ρ ε α; rw [inexactContractionFactor_def]
  change (1 - α * ρ - α + 2 * α * μ / (d + E)) * (d ^ 2 - E ^ 2) = _
  have := hd_pos.ne'; field_simp; ring
private lemma tendsto_sqrt_tube_rate {E c ζ : ℝ} (hE : 0 ≤ E) (hζ : 1 < ζ) (t₀ : ℕ) :
    Tendsto (fun t : ℕ ↦ Real.sqrt (E ^ 2 + (1 / ζ) ^ (t - t₀) * c)) atTop (𝓝 E) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 1 / ζ)
    ((div_lt_one (by linarith)).2 hζ)
  have hsqrt : Tendsto (fun t : ℕ ↦ Real.sqrt (E ^ 2 + (1 / ζ) ^ (t - t₀) * c)) atTop
      (𝓝 (Real.sqrt (E ^ 2 + 0 * c))) := (Real.continuous_sqrt.tendsto _).comp
    (tendsto_const_nhds.add ((hpow.comp (tendsto_sub_atTop_nat t₀)).mul tendsto_const_nhds))
  rwa [zero_mul, add_zero, Real.sqrt_sq hE] at hsqrt
private lemma exists_localSharp_radius {X : Type*} [PseudoMetricSpace X] (μ ρ ε α : ℝ)
    {h : X → EReal} (hs : IsGloballySharp μ h) :
    ∃ δ : ℝ, IsLocallySharp μ δ h ∧
      Real.sqrt ((tubeUpper μ ρ ε α ^ 2 + 2 * (α + 1) * ε) / (1 - α * (ρ + 1))) < δ := by
  let R := Real.sqrt ((tubeUpper μ ρ ε α ^ 2 + 2 * (α + 1) * ε) / (1 - α * (ρ + 1)))
  exact ⟨R + 1, forall_pos_isLocallySharp_iff_isGloballySharp.2 hs (R + 1) (by positivity),
    lt_add_one R⟩
private lemma dist_lt_root_of_quad_step {μ ρ Lg ε α d1 dt E : ℝ} (hμ : 0 < μ)
    (hc : StepSizeConditions μ ρ Lg ε α) (hd1 : 0 ≤ d1) (hdt : 0 ≤ dt) (hdt_lt : dt < E)
    (hroot : (1 - α * ρ - α) * E ^ 2 + 2 * α * μ * E - 2 * (α + 1) * ε = E ^ 2)
    (hstep : (1 - α * ρ - α) * d1 ^ 2 + 2 * α * μ * d1 - 2 * (α + 1) * ε ≤ dt ^ 2) : d1 < E := by
  obtain ⟨-, hα, -, -, -, hαρ1⟩ := stepSizeConditions_iff.1 hc
  have hdt_sq : dt ^ 2 < E ^ 2 := pow_lt_pow_left₀ hdt_lt hdt two_ne_zero
  have hprod : ((1 - α * ρ - α) * (d1 + E) + 2 * α * μ) * (d1 - E) < 0 := by nlinarith
  have hpos : 0 < (1 - α * ρ - α) * (d1 + E) + 2 * α * μ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - α * ρ - α) (by linarith : 0 ≤ d1 + E)]
  by_contra hge; nlinarith [show 0 ≤ d1 - E by linarith]
private lemma le_linear_quad_infDist {Y : Type*} [PseudoMetricSpace Y] {S : Set Y}
    (hS : S.Nonempty) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {z : Y}
    (h : ∀ p ∈ S, C ≤ A * dist z p + B * dist z p ^ 2) :
    C ≤ A * Metric.infDist z S + B * Metric.infDist z S ^ 2 := by
  set d := Metric.infDist z S; have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  by_contra! hlt
  set M := A + B * (2 * d + 1) + 1; have hM_pos : 0 < M := by positivity
  set η := min 1 ((C - (A * d + B * d ^ 2)) / M)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (sub_pos.2 hlt) hM_pos)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  obtain ⟨p, hpS, hp_lt⟩ := (Metric.infDist_lt_iff hS).1 (lt_add_of_pos_right d hη_pos)
  have hlin : A * dist z p ≤ A * (d + η) := mul_le_mul_of_nonneg_left hp_lt.le hA
  have hquad : B * dist z p ^ 2 ≤ B * (d + η) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hp_lt.le 2) hB
  have hBη : B * η ^ 2 ≤ B * η := mul_le_mul_of_nonneg_left (by nlinarith) hB
  linarith [h p hpS, (le_div_iff₀ hM_pos).1 (min_le_right _ _ : η ≤ _),
    show A * (d + η) + B * (d + η) ^ 2 =
      A * d + B * d ^ 2 + η * (A + 2 * B * d) + B * η ^ 2 by ring,
    show η * M = η * (A + 2 * B * d) + B * η + η by dsimp [M]; ring]

section HilbertTube
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {μ δ ρ Lg ε α : ℝ} {f : X → EReal} {g : X → ℝ} {gradG : X → X} {x : ℕ → X}

/-- On a real Hilbert space `X`, three-point norm expansion of the one-step composite inequality
under `IsFBProblem ρ Lg f g gradG` and `IsInexactFBSeq f gradG αSeq εSeq x` when `f xBar ≠ ⊤`. -/
theorem fb_objective_diff_lower_bound {αSeq εSeq : ℕ → ℝ} (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG αSeq εSeq x) (t : ℕ) {xBar : X} (hxBar : f xBar ≠ ⊤) :
    (1 / (2 * αSeq t) - Lg / 2) * ‖x t - x (t + 1)‖ ^ 2 +
      (1 / (2 * αSeq t) - ρ / 2) * ‖xBar - x (t + 1)‖ ^ 2 -
      1 / (2 * αSeq t) * ‖x t - xBar‖ ^ 2 - εSeq t -
      Real.sqrt (2 * εSeq t / αSeq t) * ‖xBar - x (t + 1)‖ ≤
      (compositeObjective f g xBar).toReal - (compositeObjective f g (x (t + 1))).toReal := by
  have hα : 0 < αSeq t := (isInexactFBSeq_iff.1 hseq).2.2.1 t
  have hest := prop_eps_FB_estimate_toReal hp hseq t hxBar
  have hns := norm_sub_sq_real (x t - x (t + 1)) (xBar - x (t + 1))
  rw [show x t - x (t + 1) - (xBar - x (t + 1)) = x t - xBar by abel] at hns
  have h3pt : ⟪(αSeq t)⁻¹ • (x t - x (t + 1)), xBar - x (t + 1)⟫ =
      1 / (2 * αSeq t) * (‖x t - x (t + 1)‖ ^ 2 + ‖xBar - x (t + 1)‖ ^ 2 - ‖x t - xBar‖ ^ 2) := by
    rw [real_inner_smul_left, show ⟪x t - x (t + 1), xBar - x (t + 1)⟫ =
      (‖x t - x (t + 1)‖ ^ 2 + ‖xBar - x (t + 1)‖ ^ 2 - ‖x t - xBar‖ ^ 2) / 2 by linarith]
    field_simp
  linarith

private lemma inexact_sharp_at_point_dist_sq_step (hp : IsFBProblem ρ Lg f g gradG)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x)
    (hα : 0 < α) (hαρ1 : α * (ρ + 1) ≤ 1) {t : ℕ}
    (hsharp_x1 : (⨅ z, compositeObjective f g z) +
      ((μ * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) : ℝ) : EReal) ≤
      compositeObjective f g (x (t + 1))) :
    (1 - α * ρ - α) * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 +
      2 * α * μ * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) -
      2 * (α + 1) * ε + (1 - α * Lg) * ‖x t - x (t + 1)‖ ^ 2 ≤
      Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2 := by
  obtain ⟨hf, -, -, -, hS_ne⟩ := isFBProblem_iff.1 hp
  have hε : 0 ≤ ε := (isInexactFBSeq_iff.1 hseq).2.1 t
  refine le_infDist_sq_of_forall_mem hS_ne fun xBar hxBar ↦ ?_
  obtain ⟨-, hs_top⟩ := finite_of_mem_solutionSet hp.isGammaRho_compositeObjective.isProper hxBar
  have hxBar_top : f xBar ≠ ⊤ :=
    fun ht ↦ hs_top (by rw [compositeObjective_apply, ht, EReal.top_add_coe])
  have hbase := fb_objective_diff_lower_bound hp hseq t hxBar_top
  have hyoung : Real.sqrt (2 * ε / α) * ‖xBar - x (t + 1)‖ ≤
      1 / 2 * ‖xBar - x (t + 1)‖ ^ 2 + ε / α := by
    have hnn := sq_nonneg (‖xBar - x (t + 1)‖ - Real.sqrt (2 * ε / α))
    rw [sub_sq, Real.sq_sqrt (by positivity)] at hnn
    linarith [show 2 * ε / α / 2 = ε / α by ring]
  have hε_eq : ε + ε / α = (α + 1) / α * ε := by field_simp
  set d1 := Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))
  have hsharp_real := (compositeObjective_add_coe_le_iff hf g hxBar_top
    (hseq.apply_ne_top (t + 1))).1 (apply_eq_iInf_of_mem_solutionSet hxBar ▸ hsharp_x1)
  have hd := Metric.infDist_le_dist_of_mem hxBar (x := x (t + 1))
  rw [dist_comm, dist_eq_norm] at hd
  have hcoef : 0 ≤ 1 / (2 * α) - (ρ + 1) / 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hmul_d1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hd 2) hcoef
  rw [dist_eq_norm, show (1 - α * ρ - α) * d1 ^ 2 + 2 * α * μ * d1 - 2 * (α + 1) * ε +
      (1 - α * Lg) * ‖x t - x (t + 1)‖ ^ 2 =
      2 * α * ((1 / (2 * α) - Lg / 2) * ‖x t - x (t + 1)‖ ^ 2 +
        (1 / (2 * α) - (ρ + 1) / 2) * d1 ^ 2 + μ * d1 - (α + 1) / α * ε) by field_simp; ring,
    show ‖x t - xBar‖ ^ 2 = 2 * α * (1 / (2 * α) * ‖x t - xBar‖ ^ 2) by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, and constant-parameter `IsInexactFBSeq`, one-step quadratic inequality
relating distances to the solution set and `‖x t - x (t + 1)‖ ^ 2`. -/
theorem inexact_fb_raw_dist_sq_step (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) (t : ℕ) :
    (1 - α * ρ - α) * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 +
      2 * α * μ * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) -
      2 * (α + 1) * ε + (1 - α * Lg) * ‖x t - x (t + 1)‖ ^ 2 ≤
      Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2 := by
  obtain ⟨-, hα, -, -, -, hαρ1⟩ := stepSizeConditions_iff.1 hc
  exact inexact_sharp_at_point_dist_sq_step hp hseq hα hαρ1.le ((isGloballySharp_iff.1 hs).2.2 _)

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, and constant-parameter `IsInexactFBSeq`, shifted contraction inequality above
`tubeLower μ ρ ε α ^ 2` when
`0 < Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) + tubeLower μ ρ ε α`. -/
theorem inexact_fb_dist_sq_step (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t : ℕ}
    (hd_pos : 0 < Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) +
      tubeLower μ ρ ε α) :
    inexactContractionFactor μ ρ ε α
        (Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))) *
      (Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 -
        tubeLower μ ρ ε α ^ 2) + (1 - α * Lg) * ‖x t - x (t + 1)‖ ^ 2 ≤
      Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2 - tubeLower μ ρ ε α ^ 2 := by
  linarith [inexact_fb_raw_dist_sq_step hp hs hc hseq t,
    tubeLower_quad_eq (isFBProblem_iff.1 hp).1.nonneg hc,
    inexactContractionFactor_mul_sub_sq hd_pos]
private lemma mem_setNeighborhood_step_of_le_tubeUpper (hp : IsFBProblem ρ Lg f g gradG)
    (hc : StepSizeConditions μ ρ Lg ε α)
    (hδ : Real.sqrt ((tubeUpper μ ρ ε α ^ 2 + 2 * (α + 1) * ε) / (1 - α * (ρ + 1))) < δ)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {s : ℕ}
    (hs_le : Metric.infDist (x s) (solutionSet (compositeObjective f g)) ≤ tubeUpper μ ρ ε α) :
    x (s + 1) ∈ setNeighborhood (solutionSet (compositeObjective f g)) δ := by
  obtain ⟨-, hα, -, -, hαLg, hαρ1⟩ := stepSizeConditions_iff.1 hc
  rw [mem_setNeighborhood_iff_infDist_lt (isFBProblem_iff.1 hp).2.2.2.2]
  have hunc := inexact_sharp_at_point_dist_sq_step (μ := 0) hp hseq hα hαρ1.le (t := s)
    (by rw [zero_mul, EReal.coe_zero, add_zero]; exact iInf_le (compositeObjective f g) (x (s + 1)))
  have hd1_sq : Metric.infDist (x (s + 1)) (solutionSet (compositeObjective f g)) ^ 2 ≤
      (tubeUpper μ ρ ε α ^ 2 + 2 * (α + 1) * ε) / (1 - α * (ρ + 1)) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - α * (ρ + 1))]
    nlinarith [pow_le_pow_left₀ Metric.infDist_nonneg hs_le 2, sq_nonneg ‖x s - x (s + 1)‖]
  exact (Real.sqrt_sq Metric.infDist_nonneg).symm.trans_lt ((Real.sqrt_le_sqrt hd1_sq).trans_lt hδ)
private lemma local_tube_inv_of_root (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsLocallySharp μ δ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hδ : Real.sqrt ((tubeUpper μ ρ ε α ^ 2 + 2 * (α + 1) * ε) / (1 - α * (ρ + 1))) < δ)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {E : ℝ}
    (hE_nn : 0 ≤ E) (hE_up : E ≤ tubeUpper μ ρ ε α)
    (hroot : (1 - α * ρ - α) * E ^ 2 + 2 * α * μ * E - 2 * (α + 1) * ε = E ^ 2) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ≤ E) {t : ℕ}
    (ht : t₀ ≤ t) : Metric.infDist (x t) (solutionSet (compositeObjective f g)) ≤ E := by
  obtain ⟨hμ, -, -, hloc⟩ := isLocallySharp_iff.1 hs
  obtain ⟨-, hα, -, -, hαLg, hαρ1⟩ := stepSizeConditions_iff.1 hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    have hraw := inexact_sharp_at_point_dist_sq_step hp hseq hα hαρ1.le (t := t₀ + k)
      (hloc _ (mem_setNeighborhood_step_of_le_tubeUpper hp hc hδ hseq (ih.trans hE_up)))
    exact dist_le_root_of_quad_step hμ hc Metric.infDist_nonneg Metric.infDist_nonneg hE_nn ih
      hroot (by rw [← Nat.add_assoc]; nlinarith [sq_nonneg ‖x (t₀ + k) - x (t₀ + k + 1)‖])

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsLocallySharp` on a ball
exceeding the one-step excursion bound, `StepSizeConditions`, and constant-parameter
`IsInexactFBSeq`, both closed outer and inner sublevel tubes are forward-invariant. -/
theorem lem_inthetube_const_of_isLocallySharp (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsLocallySharp μ δ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hδ : Real.sqrt ((tubeUpper μ ρ ε α ^ 2 + 2 * (α + 1) * ε) / (1 - α * (ρ + 1))) < δ)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ} :
    (Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ≤ tubeUpper μ ρ ε α →
      ∀ t ≥ t₀, Metric.infDist (x t) (solutionSet (compositeObjective f g)) ≤ tubeUpper μ ρ ε α) ∧
    (Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ≤ tubeLower μ ρ ε α →
      ∀ t ≥ t₀,
        Metric.infDist (x t) (solutionSet (compositeObjective f g)) ≤ tubeLower μ ρ ε α) := by
  have hμ := (isLocallySharp_iff.1 hs).1; have hρ := (isFBProblem_iff.1 hp).1.nonneg
  exact ⟨fun h₀ _ ht ↦ local_tube_inv_of_root hp hs hc hδ hseq (tubeUpper_nonneg hμ hρ hc) le_rfl
      (tubeUpper_quad_eq hρ hc) h₀ ht,
    fun h₀ _ ht ↦ local_tube_inv_of_root hp hs hc hδ hseq (tubeLower_nonneg hμ hρ hc)
      (tubeLower_le_tubeUpper hρ) (tubeLower_quad_eq hρ hc) h₀ ht⟩

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsLocallySharp` on a ball
exceeding the one-step excursion bound, `StepSizeConditions`, constant-parameter `IsInexactFBSeq`,
and `Metric.infDist (x t₀) S ≤ tubeUpper μ ρ ε α` for `S := solutionSet (compositeObjective f g)`,
each step `t ≥ t₀` admits `ζ ≥ 1` contracting `Metric.infDist (x (t + 1)) S ^ 2 - tubeLower ^ 2`. -/
theorem lem_estimation_with_Et_of_isLocallySharp (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsLocallySharp μ δ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hδ : Real.sqrt ((tubeUpper μ ρ ε α ^ 2 + 2 * (α + 1) * ε) / (1 - α * (ρ + 1))) < δ)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ≤ tubeUpper μ ρ ε α)
    {t : ℕ} (ht : t₀ ≤ t) :
    ∃ ζ ≥ 1, ζ * (Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 -
        tubeLower μ ρ ε α ^ 2) + (1 - α * Lg) * ‖x t - x (t + 1)‖ ^ 2 ≤
      Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2 - tubeLower μ ρ ε α ^ 2 := by
  obtain ⟨hμ, -, -, hloc⟩ := isLocallySharp_iff.1 hs
  obtain ⟨-, hα, -, -, -, hαρ1⟩ := stepSizeConditions_iff.1 hc
  have hρ := (isFBProblem_iff.1 hp).1.nonneg
  have hinv := (lem_inthetube_const_of_isLocallySharp hp hs hc hδ hseq).1 h₀
  have hraw := inexact_sharp_at_point_dist_sq_step hp hseq hα hαρ1.le
    (hloc _ (mem_setNeighborhood_step_of_le_tubeUpper hp hc hδ hseq (hinv t ht)))
  have hroot := tubeLower_quad_eq hρ hc
  set d1 := Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g))
  set E := tubeLower μ ρ ε α; have hd1_nn : 0 ≤ d1 := Metric.infDist_nonneg
  rcases (add_nonneg hd1_nn (tubeLower_nonneg hμ hρ hc)).eq_or_lt with hzero | hpos
  · have hd1_0 : d1 = 0 := by linarith [tubeLower_nonneg hμ hρ hc]
    have hE_0 : E = 0 := by linarith
    exact ⟨1, le_rfl, by rw [hd1_0] at hraw ⊢; rw [hE_0] at hroot ⊢; linarith⟩
  · exact ⟨inexactContractionFactor μ ρ ε α d1,
      one_le_inexactContractionFactor hρ hα hpos (hinv (t + 1) (by omega)),
      by linarith [inexactContractionFactor_mul_sub_sq hpos]⟩

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, and constant-parameter `IsInexactFBSeq`, the closed outer tube around
`solutionSet (compositeObjective f g)` of radius `tubeUpper μ ρ ε α` is forward-invariant. -/
theorem lem_inthetube_const_upper (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ≤ tubeUpper μ ρ ε α)
    {t : ℕ} (ht : t₀ ≤ t) :
    Metric.infDist (x t) (solutionSet (compositeObjective f g)) ≤ tubeUpper μ ρ ε α := by
  obtain ⟨δ, hloc, hδ⟩ := exists_localSharp_radius μ ρ ε α hs
  exact (lem_inthetube_const_of_isLocallySharp hp hloc hc hδ hseq).1 h₀ t ht

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, and constant-parameter `IsInexactFBSeq`, the closed inner tube around
`solutionSet (compositeObjective f g)` of radius `tubeLower μ ρ ε α` is forward-invariant. -/
theorem lem_inthetube_const_lower (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ≤ tubeLower μ ρ ε α)
    {t : ℕ} (ht : t₀ ≤ t) :
    Metric.infDist (x t) (solutionSet (compositeObjective f g)) ≤ tubeLower μ ρ ε α := by
  obtain ⟨δ, hloc, hδ⟩ := exists_localSharp_radius μ ρ ε α hs
  exact (lem_inthetube_const_of_isLocallySharp hp hloc hc hδ hseq).2 h₀ t ht

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, constant-parameter `IsInexactFBSeq`, and
`Metric.infDist (x t₀) S ≤ tubeUpper μ ρ ε α` for `S := solutionSet (compositeObjective f g)`, each
step `t ≥ t₀` admits `ζ ≥ 1` and satisfies `Metric.infDist (x (t + 1)) S ≤ Metric.infDist (x t) S`
whenever `tubeLower μ ρ ε α < Metric.infDist (x (t + 1)) S`. -/
theorem lem_estimation_with_Et (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ≤ tubeUpper μ ρ ε α)
    {t : ℕ} (ht : t₀ ≤ t) :
    (∃ ζ ≥ 1, ζ * (Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 -
          tubeLower μ ρ ε α ^ 2) + (1 - α * Lg) * ‖x t - x (t + 1)‖ ^ 2 ≤
        Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2 - tubeLower μ ρ ε α ^ 2) ∧
    (tubeLower μ ρ ε α < Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) →
      Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ≤
        Metric.infDist (x t) (solutionSet (compositeObjective f g))) := by
  obtain ⟨δ, hloc, hδ⟩ := exists_localSharp_radius μ ρ ε α hs
  have hex := lem_estimation_with_Et_of_isLocallySharp hp hloc hc hδ hseq h₀ ht
  refine ⟨hex, fun hgt ↦ ?_⟩
  obtain ⟨ζ, hζ1, hstep⟩ := hex
  have hE_nn := tubeLower_nonneg (isGloballySharp_iff.1 hs).1 (isFBProblem_iff.1 hp).1.nonneg hc
  have hαLg := (stepSizeConditions_iff.1 hc).2.2.2.2.1
  have hdiff_pos := sub_pos.2 (pow_lt_pow_left₀ hgt hE_nn two_ne_zero)
  by_contra hlt; nlinarith [sq_nonneg ‖x t - x (t + 1)‖,
    pow_lt_pow_left₀ (not_le.1 hlt) Metric.infDist_nonneg two_ne_zero]

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, and constant-parameter `IsInexactFBSeq`, if `x t₀` lies strictly between
`tubeLower` and `tubeUpper` from `S := solutionSet (compositeObjective f g)`, there exists `ζ > 1`
geometrically contracting `Metric.infDist (x t) S ^ 2 - tubeLower μ ρ ε α ^ 2` for `t ≥ t₀`. -/
theorem theo_Et_constant_convergence_rate (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (h₀ : tubeLower μ ρ ε α < Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ∧
      Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ ε α) :
    ∃ ζ > 1, ∀ t ≥ t₀,
      Metric.infDist (x t) (solutionSet (compositeObjective f g)) ≤
        Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ∧
      Metric.infDist (x t) (solutionSet (compositeObjective f g)) ^ 2 - tubeLower μ ρ ε α ^ 2 ≤
        (1 / ζ) ^ (t - t₀) * (Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ^ 2 -
          tubeLower μ ρ ε α ^ 2) := by
  have hρ := (isFBProblem_iff.1 hp).1.nonneg; have hμ := (isGloballySharp_iff.1 hs).1
  obtain ⟨-, hα, -, -, hαLg, -⟩ := stepSizeConditions_iff.1 hc
  have hE_nn := tubeLower_nonneg hμ hρ hc
  set d : ℕ → ℝ := fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))
  set E := tubeLower μ ρ ε α; set ζ := inexactContractionFactor μ ρ ε α (d t₀)
  have hζ_gt : 1 < ζ := one_lt_inexactContractionFactor hρ hα (by linarith [h₀.1]) h₀.2
  have hgap0 := sub_nonneg.2 (pow_le_pow_left₀ hE_nn h₀.1.le 2)
  refine ⟨ζ, hζ_gt, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction k with
  | zero => simp [E]
  | succ k ih =>
    obtain ⟨ih_d, ih_rate⟩ := ih; rw [Nat.add_sub_cancel_left] at ih_rate
    rw [show t₀ + (k + 1) - t₀ = k + 1 by omega, ← Nat.add_assoc]
    change d (t₀ + k + 1) ≤ d t₀ ∧
      d (t₀ + k + 1) ^ 2 - E ^ 2 ≤ (1 / ζ) ^ (k + 1) * (d t₀ ^ 2 - E ^ 2)
    by_cases hcase : d (t₀ + k + 1) ≤ E
    · exact ⟨hcase.trans h₀.1.le, (sub_nonpos.2 (pow_le_pow_left₀ Metric.infDist_nonneg hcase 2))
        |>.trans (mul_nonneg (pow_nonneg (by positivity) _) hgap0)⟩
    · push Not at hcase
      have hdec := (lem_estimation_with_Et hp hs hc hseq h₀.2.le (t := t₀ + k) (by omega)).2 hcase
      refine ⟨hdec.trans ih_d, ?_⟩
      have hd1_pos : 0 < d (t₀ + k + 1) + E := by linarith
      have hstep := inexact_fb_dist_sq_step hp hs hc hseq (t := t₀ + k) hd1_pos
      change inexactContractionFactor μ ρ ε α (d (t₀ + k + 1)) * (d (t₀ + k + 1) ^ 2 - E ^ 2) +
        (1 - α * Lg) * ‖x (t₀ + k) - x (t₀ + k + 1)‖ ^ 2 ≤ d (t₀ + k) ^ 2 - E ^ 2 at hstep
      have hζ_le : ζ ≤ inexactContractionFactor μ ρ ε α (d (t₀ + k + 1)) := by
        dsimp only [ζ]; rw [inexactContractionFactor_def, inexactContractionFactor_def]
        linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * α * μ) hd1_pos
          (by linarith [hdec.trans ih_d] : d (t₀ + k + 1) + E ≤ d t₀ + E)]
      have hmul : ζ * (d (t₀ + k + 1) ^ 2 - E ^ 2) ≤ (1 / ζ) ^ k * (d t₀ ^ 2 - E ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hζ_le
            (sub_nonneg.2 (pow_le_pow_left₀ hE_nn hcase.le 2)),
          sq_nonneg ‖x (t₀ + k) - x (t₀ + k + 1)‖]
      exact ((le_div_iff₀' (by linarith : 0 < ζ)).2 hmul).trans_eq
        (by rw [← one_div_mul_eq_div]; ring)

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, and constant-parameter `IsInexactFBSeq`, if `x t₀` lies strictly between
`tubeLower` and `tubeUpper` from `S := solutionSet (compositeObjective f g)`, the distance sequence
is bounded above, cobounded below, and satisfies
`Filter.limsup (fun t ↦ Metric.infDist (x t) S) atTop ≤ tubeLower μ ρ ε α`. -/
theorem theo_Et_constant_convergence_limsup (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (h₀ : tubeLower μ ρ ε α < Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) ∧
      Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ ε α) :
    IsBoundedUnder (· ≤ ·) atTop
        (fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))) ∧
      Filter.limsup (fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))) atTop ≤
        tubeLower μ ρ ε α := by
  set d : ℕ → ℝ := fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))
  set E := tubeLower μ ρ ε α
  obtain ⟨ζ, hζ_gt, hrate⟩ := theo_Et_constant_convergence_rate hp hs hc hseq h₀
  have hE_nn := tubeLower_nonneg (isGloballySharp_iff.1 hs).1 (isFBProblem_iff.1 hp).1.nonneg hc
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop d :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
  have hu := tendsto_sqrt_tube_rate (c := d t₀ ^ 2 - E ^ 2) hE_nn hζ_gt t₀
  have hdu : ∀ᶠ t in atTop, d t ≤ Real.sqrt (E ^ 2 + (1 / ζ) ^ (t - t₀) * (d t₀ ^ 2 - E ^ 2)) :=
    eventually_atTop.2 ⟨t₀, fun t ht ↦ (Real.sqrt_sq Metric.infDist_nonneg).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [(hrate t ht).2]))⟩
  exact ⟨⟨d t₀, eventually_atTop.2 ⟨t₀, fun t ht ↦ (hrate t ht).1⟩⟩, hcobdd,
    (Filter.limsup_le_limsup hdu hcobdd hu.isBoundedUnder_le).trans_eq hu.limsup_eq⟩
private lemma strict_tube_tendsto_and_summable (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (htube : ∀ t ≥ t₀,
      tubeLower μ ρ ε α < Metric.infDist (x t) (solutionSet (compositeObjective f g)) ∧
        Metric.infDist (x t) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ ε α) :
    Tendsto (fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))) atTop
        (𝓝 (tubeLower μ ρ ε α)) ∧ Summable (fun t : ℕ ↦ ‖x t - x (t + 1)‖) := by
  have hρ := (isFBProblem_iff.1 hp).1.nonneg
  obtain ⟨-, hα, -, -, hαLg, -⟩ := stepSizeConditions_iff.1 hc
  have hE_nn := tubeLower_nonneg (isGloballySharp_iff.1 hs).1 hρ hc
  obtain ⟨ζ, hζ_gt, hrate⟩ := theo_Et_constant_convergence_rate hp hs hc hseq (htube t₀ le_rfl)
  set d : ℕ → ℝ := fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))
  set E := tubeLower μ ρ ε α
  have hd_tendsto : Tendsto d atTop (𝓝 E) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_sqrt_tube_rate (c := d t₀ ^ 2 - E ^ 2) hE_nn hζ_gt t₀)
    (eventually_atTop.2 ⟨t₀, fun t ht ↦ (htube t ht).1.le⟩)
    (eventually_atTop.2 ⟨t₀, fun t ht ↦ (Real.sqrt_sq Metric.infDist_nonneg).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [(hrate t ht).2]))⟩)
  have h1Lg : 0 < 1 - α * Lg := by linarith
  have hsqrt_ζ_gt := Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one hζ_gt)
  set r : ℝ := 1 / Real.sqrt ζ; have hr_nn : 0 ≤ r := by positivity
  set C : ℝ := Real.sqrt ((d t₀ ^ 2 - E ^ 2) / (1 - α * Lg))
  have hgap0_nn :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hE_nn (htube t₀ le_rfl).1.le 2)) h1Lg.le
  have htail_le (k : ℕ) : ‖x (k + t₀) - x (k + t₀ + 1)‖ ≤ C * r ^ k := by
    have ht1 := htube (k + t₀ + 1) (by omega)
    have hd1_pos : 0 < d (k + t₀ + 1) + E := by linarith [ht1.1]
    have hstep := inexact_fb_dist_sq_step hp hs hc hseq (t := k + t₀) hd1_pos
    change inexactContractionFactor μ ρ ε α (d (k + t₀ + 1)) * (d (k + t₀ + 1) ^ 2 - E ^ 2) +
      (1 - α * Lg) * ‖x (k + t₀) - x (k + t₀ + 1)‖ ^ 2 ≤ d (k + t₀) ^ 2 - E ^ 2 at hstep
    have hpos_term := mul_pos (zero_lt_one.trans (one_lt_inexactContractionFactor hρ hα hd1_pos
      ht1.2)) (sub_pos.2 (pow_lt_pow_left₀ ht1.1 hE_nn two_ne_zero))
    have hrate_k : d (k + t₀) ^ 2 - E ^ 2 ≤ (1 / ζ) ^ k * (d t₀ ^ 2 - E ^ 2) := by
      simpa [Nat.add_sub_cancel] using (hrate (k + t₀) (Nat.le_add_left t₀ k)).2
    have hnorm_sq : ‖x (k + t₀) - x (k + t₀ + 1)‖ ^ 2 ≤
        (d t₀ ^ 2 - E ^ 2) / (1 - α * Lg) * (1 / ζ) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1Lg]; linarith
    have hr_sq : r ^ 2 = 1 / ζ := by
      dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq)).trans_eq (by
      rw [Real.sqrt_mul hgap0_nn, ← hr_sq, ← pow_mul, mul_comm 2 k, pow_mul,
        Real.sqrt_sq (pow_nonneg hr_nn k)])
  exact ⟨hd_tendsto, (summable_nat_add_iff t₀).1 (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    htail_le ((summable_geometric_of_lt_one hr_nn
      ((div_lt_one (by linarith)).2 hsqrt_ζ_gt)).mul_left C))⟩
private lemma inexact_refined_dist_bound (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) (t : ℕ) :
    μ * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ≤
      (α⁻¹ + Lg) * ‖x t - x (t + 1)‖ *
        Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) +
      (ρ + 1) / 2 * Metric.infDist (x (t + 1)) (solutionSet (compositeObjective f g)) ^ 2 +
      ε / α - ρ * ε := by
  obtain ⟨hf, -, hg_conv, hg_lip, hS_ne⟩ := isFBProblem_iff.1 hp
  obtain ⟨-, hα, -, -, -, hαρ1⟩ := stepSizeConditions_iff.1 hc
  have hρ : 0 ≤ ρ := hf.nonneg; have hLg : 0 ≤ Lg := hg_lip.nonneg
  set S := solutionSet (compositeObjective f g); set y := x t - α • gradG (x t)
  obtain ⟨xBar, hxBar, -⟩ := existsUnique_mem_proxMap_of_lt hf hα (by linarith) y
  have hu := smul_sub_mem_proxEpsSubdiff_zero_of_mem_proxMap hf hα hxBar
  set u := α⁻¹ • (y - xBar); set w := x (t + 1) - xBar; set c := (1 - α * ρ) / (2 * α)
  have hc_pos : 0 < c := div_pos (by linarith) (by positivity)
  have hx1_top := hseq.apply_ne_top (t + 1)
  have hprox := ((isInexactFBSeq_iff.1 hseq).2.2.2 t).2.2 xBar; dsimp only at hprox
  rw [← EReal.coe_toReal hx1_top (hf.isProper.ne_bot _), ← EReal.coe_toReal hu.2.1 hu.1,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
  have hid_y : ‖x (t + 1) - y‖ ^ 2 / (2 * α) - ‖xBar - y‖ ^ 2 / (2 * α) =
      ‖w‖ ^ 2 / (2 * α) - ⟪u, w⟫ := by
    dsimp only [u, w]; rw [show x (t + 1) - y = (x (t + 1) - xBar) + (xBar - y) by abel,
      norm_add_sq_real, show ⟪x (t + 1) - xBar, xBar - y⟫ = -⟪y - xBar, x (t + 1) - xBar⟫ by
        rw [real_inner_comm, show xBar - y = -(y - xBar) by abel, inner_neg_left],
      real_inner_smul_left]
    have := hα.ne'; field_simp; ring
  have hf_x1_bar : (f (x (t + 1))).toReal - (f xBar).toReal ≤
      ⟪u, w⟫ - ‖w‖ ^ 2 / (2 * α) + ε := by linarith
  have hu_x1 := hu.2.2 (x (t + 1))
  rw [← EReal.coe_toReal hu.2.1 hu.1, ← EReal.coe_toReal hx1_top (hf.isProper.ne_bot _),
    ← EReal.coe_add, EReal.coe_le_coe_iff, show x (t + 1) - xBar = w from rfl] at hu_x1
  have hδ_le : c * ‖w‖ ^ 2 ≤ ε := by linarith [show c * ‖w‖ ^ 2 =
    ‖w‖ ^ 2 / (2 * α) - ρ / 2 * ‖w‖ ^ 2 by dsimp only [c]; have := hα.ne'; field_simp]
  have h2c1_pos : 0 < 2 * c - 1 := by
    rw [show 2 * c - 1 = (1 - α * (ρ + 1)) / α by dsimp only [c]; have := hα.ne'; field_simp; ring]
    exact div_pos (by linarith) hα
  have hδ_bound : (2 * c - 1) * (c * ‖w‖ ^ 2) + ε ≤ ε / α - ρ * ε := by
    linarith [mul_le_mul_of_nonneg_left hδ_le h2c1_pos.le,
      show (2 * c - 1) * ε + ε = ε / α - ρ * ε by dsimp only [c]; have := hα.ne'; field_simp; ring]
  have hmain_le : μ * Metric.infDist (x (t + 1)) S - (ε / α - ρ * ε) ≤
      (α⁻¹ + Lg) * ‖x t - x (t + 1)‖ * Metric.infDist (x (t + 1)) S +
        (ρ + 1) / 2 * Metric.infDist (x (t + 1)) S ^ 2 := by
    refine le_linear_quad_infDist hS_ne (by positivity) (by positivity) fun p hpS ↦ ?_
    obtain ⟨-, hp_comp_top⟩ :=
      finite_of_mem_solutionSet hp.isGammaRho_compositeObjective.isProper hpS
    have hp_top : f p ≠ ⊤ :=
      fun ht ↦ hp_comp_top (by rw [compositeObjective_apply, ht, EReal.top_add_coe])
    have hu_p := hu.2.2 p
    rw [← EReal.coe_toReal hu.2.1 hu.1, ← EReal.coe_toReal hp_top (hf.isProper.ne_bot p),
      ← EReal.coe_add, EReal.coe_le_coe_iff, show ⟪u, p - xBar⟫ = -⟪u, xBar - p⟫ by
        rw [show p - xBar = -(xBar - p) by abel, inner_neg_right]] at hu_p
    set q := x (t + 1) - p
    have hu_sum : ⟪u, w⟫ + ⟪u, xBar - p⟫ = ⟪u, q⟫ := by
      rw [← inner_add_right, show w + (xBar - p) = q by dsimp only [w, q]; abel]
    have hu_q : ⟪u, q⟫ = α⁻¹ * ⟪x t - x (t + 1), q⟫ - ⟪gradG (x t), q⟫ + α⁻¹ * ⟪w, q⟫ := by
      have : u = α⁻¹ • (x t - x (t + 1)) - gradG (x t) + α⁻¹ • w := by
        dsimp only [u, y, w]; rw [show x t - α • gradG (x t) - xBar =
          (x t - x (t + 1)) - α • gradG (x t) + (x (t + 1) - xBar) by abel,
          smul_add, smul_sub, inv_smul_smul₀ hα.ne']
      rw [this, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have hcs_step : α⁻¹ * ⟪x t - x (t + 1), q⟫ ≤ α⁻¹ * ‖x t - x (t + 1)‖ * ‖q‖ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.2 hα.le)
    have hquad_wq : α⁻¹ * ⟪w, q⟫ - ‖w‖ ^ 2 / (2 * α) + ρ / 2 * ‖p - xBar‖ ^ 2 =
        ρ / 2 * ‖q‖ ^ 2 + 2 * c * ⟪w, q⟫ - c * ‖w‖ ^ 2 := by
      rw [norm_sub_rev p xBar, show xBar - p = q - w by dsimp only [w, q]; abel,
        norm_sub_sq_real q w, real_inner_comm q w]
      dsimp only [c]; have := hα.ne'; field_simp; ring
    have hcs_wq := mul_le_mul_of_nonneg_left (real_inner_le_norm w q) (by positivity : 0 ≤ 2 * c)
    have hyoung_wq : 2 * c * (‖w‖ * ‖q‖) - c * ‖w‖ ^ 2 ≤
        1 / 2 * ‖q‖ ^ 2 + (2 * c - 1) * (c * ‖w‖ ^ 2) := by
      nlinarith [sq_nonneg (2 * c * ‖w‖ - ‖q‖)]
    have hg_est := smooth_convex_lipschitz_upper hg_conv hg_lip (x t) (x (t + 1)) p
    rw [show x (t + 1) - p = q from rfl] at hg_est
    have hsharp := hs.mul_infDist_le_sub_toReal hp.isGammaRho_compositeObjective.isProper hpS
      (compositeObjective_ne_top_of_ne_top g hx1_top)
    rw [compositeObjective_toReal_eq hf g hx1_top,
      compositeObjective_toReal_eq hf g hp_top] at hsharp
    rw [dist_eq_norm]; change μ * Metric.infDist (x (t + 1)) S - (ε / α - ρ * ε) ≤
      (α⁻¹ + Lg) * ‖x t - x (t + 1)‖ * ‖q‖ + (ρ + 1) / 2 * ‖q‖ ^ 2
    linarith [show (α⁻¹ + Lg) * ‖x t - x (t + 1)‖ * ‖q‖ =
        α⁻¹ * ‖x t - x (t + 1)‖ * ‖q‖ + Lg * ‖x t - x (t + 1)‖ * ‖q‖ by ring,
      show (ρ + 1) / 2 * ‖q‖ ^ 2 = ρ / 2 * ‖q‖ ^ 2 + 1 / 2 * ‖q‖ ^ 2 by ring]
  linarith

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, and constant-parameter `IsInexactFBSeq`, for
`S := solutionSet (compositeObjective f g)` no trajectory satisfies
`tubeLower μ ρ ε α < Metric.infDist (x t) S < tubeUpper μ ρ ε α` (`∀ t ≥ t₀`). -/
theorem not_exists_strict_tube_inexactFBSeq (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) (t₀ : ℕ) :
    ¬ (∀ t ≥ t₀,
      tubeLower μ ρ ε α < Metric.infDist (x t) (solutionSet (compositeObjective f g)) ∧
        Metric.infDist (x t) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ ε α) := by
  intro htube; have hρ := (isFBProblem_iff.1 hp).1.nonneg; have hμ := (isGloballySharp_iff.1 hs).1
  obtain ⟨hε0, hα, -⟩ := stepSizeConditions_iff.1 hc
  obtain ⟨hd_tendsto, hsum⟩ := strict_tube_tendsto_and_summable hp hs hc hseq htube
  set S := solutionSet (compositeObjective f g)
  set d : ℕ → ℝ := fun t ↦ Metric.infDist (x t) S; set E := tubeLower μ ρ ε α
  have hd1_tendsto := (tendsto_add_atTop_iff_nat 1).2 hd_tendsto
  have hstep_tendsto := hsum.tendsto_atTop_zero
  rcases hε0.eq_or_lt with hε_zero | hε_pos
  · subst hε_zero
    have hE0 : E = 0 := by dsimp [E]; rw [tubeLower_def]; simp [Real.sqrt_sq hμ.le]
    rw [hE0] at hd1_tendsto
    have hev : ∀ᶠ t in atTop, μ ≤ (α⁻¹ + Lg) * ‖x t - x (t + 1)‖ + (ρ + 1) / 2 * d (t + 1) := by
      refine eventually_atTop.2 ⟨t₀, fun t ht ↦ ?_⟩
      have hd1_pos : 0 < d (t + 1) := by have h1 := (htube (t + 1) (by omega)).1; rwa [hE0] at h1
      have href := inexact_refined_dist_bound hp hs hc hseq t
      simp only [zero_div, mul_zero, add_zero, sub_zero] at href
      exact le_of_mul_le_mul_right (by linarith :
        μ * d (t + 1) ≤ ((α⁻¹ + Lg) * ‖x t - x (t + 1)‖ + (ρ + 1) / 2 * d (t + 1)) * d (t + 1))
        hd1_pos
    have hlim0 : Tendsto (fun t ↦ (α⁻¹ + Lg) * ‖x t - x (t + 1)‖ + (ρ + 1) / 2 * d (t + 1))
        atTop (𝓝 0) := by
      simpa using (hstep_tendsto.const_mul (α⁻¹ + Lg)).add (hd1_tendsto.const_mul ((ρ + 1) / 2))
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 hev]
  · have hlim_lhs : Tendsto (fun t ↦ μ * d (t + 1)) atTop (𝓝 (μ * E)) := hd1_tendsto.const_mul μ
    have hlim_rhs : Tendsto (fun t ↦ (α⁻¹ + Lg) * ‖x t - x (t + 1)‖ * d (t + 1) +
        (ρ + 1) / 2 * d (t + 1) ^ 2 + ε / α - ρ * ε) atTop
        (𝓝 ((ρ + 1) / 2 * E ^ 2 + ε / α - ρ * ε)) := by
      have h1 := ((hstep_tendsto.const_mul (α⁻¹ + Lg)).mul hd1_tendsto).add
        ((hd1_tendsto.pow 2).const_mul ((ρ + 1) / 2))
      simpa using (h1.add_const (ε / α)).sub_const (ρ * ε)
    have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun t ↦ inexact_refined_dist_bound hp hs hc hseq t)
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * α)
    have hrew : 2 * α * ((ρ + 1) / 2 * E ^ 2 + ε / α - ρ * ε) =
        α * (ρ + 1) * E ^ 2 + 2 * ε - 2 * α * ρ * ε := by have := hα.ne'; field_simp
    have hroot := tubeLower_quad_eq hρ hc
    change (1 - α * ρ - α) * E ^ 2 + 2 * α * μ * E - 2 * (α + 1) * ε = E ^ 2 at hroot
    linarith [show 0 < 2 * α * (ρ + 1) * ε by positivity]
private lemma strict_outer_tube_invariant (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ ε α)
    {t : ℕ} (ht : t₀ ≤ t) :
    Metric.infDist (x t) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ ε α := by
  have hμ := (isGloballySharp_iff.1 hs).1; have hαLg := (stepSizeConditions_iff.1 hc).2.2.2.2.1
  have hroot := tubeUpper_quad_eq (isFBProblem_iff.1 hp).1.nonneg hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    have hraw := inexact_fb_raw_dist_sq_step hp hs hc hseq (t₀ + k)
    exact dist_lt_root_of_quad_step hμ hc Metric.infDist_nonneg Metric.infDist_nonneg ih hroot
      (by rw [← Nat.add_assoc]; nlinarith [sq_nonneg ‖x (t₀ + k) - x (t₀ + k + 1)‖])

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions`, and constant-parameter `IsInexactFBSeq`, any trajectory with
`Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ ε α` reaches
`≤ tubeLower μ ρ ε α` at some `t ≥ t₀`. -/
theorem exists_infDist_le_tubeLower (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg ε α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) x) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ ε α) :
    ∃ t ≥ t₀, Metric.infDist (x t) (solutionSet (compositeObjective f g)) ≤ tubeLower μ ρ ε α := by
  by_contra! hall; exact not_exists_strict_tube_inexactFBSeq hp hs hc hseq t₀ fun t ht ↦
    ⟨hall t ht, strict_outer_tube_invariant hp hs hc hseq h₀ ht⟩

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions μ ρ Lg 0 α`, and exact constant-step `IsInexactFBSeq` (`ε = 0`), for
`S := solutionSet (compositeObjective f g)`, `Metric.infDist (x t₀) S < tubeUpper μ ρ 0 α` implies
`Metric.infDist (x t) S → 0` as `t → ∞`. -/
theorem theo_Et_constant_convergence_tendsto_zero (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg 0 α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ 0) x) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ 0 α) :
    Tendsto (fun t ↦ Metric.infDist (x t) (solutionSet (compositeObjective f g))) atTop (𝓝 0) := by
  obtain ⟨m, -, hm⟩ := exists_infDist_le_tubeLower hp hs hc hseq h₀
  have hE0 : tubeLower μ ρ 0 α = 0 := by
    rw [tubeLower_def]; simp [Real.sqrt_sq (isGloballySharp_iff.1 hs).1.le]
  exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun t ht ↦
    (le_antisymm ((lem_inthetube_const_lower hp hs hc hseq hm ht).trans_eq hE0)
      Metric.infDist_nonneg).symm⟩)

/-- On a real Hilbert space `X`, under `IsFBProblem ρ Lg f g gradG`, `IsGloballySharp`,
`StepSizeConditions μ ρ Lg 0 α`, and exact constant-step `IsInexactFBSeq` (`ε = 0`), for
`S := solutionSet (compositeObjective f g)`, `Metric.infDist (x t₀) S < tubeUpper μ ρ 0 α` implies
finite-time stationary arrival in `S`, summable step norms, and strong convergence to a global
minimizer `xStar ∈ S`. -/
theorem cor_eps_strong_conv_zero (hp : IsFBProblem ρ Lg f g gradG)
    (hs : IsGloballySharp μ (compositeObjective f g)) (hc : StepSizeConditions μ ρ Lg 0 α)
    (hseq : IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ 0) x) {t₀ : ℕ}
    (h₀ : Metric.infDist (x t₀) (solutionSet (compositeObjective f g)) < tubeUpper μ ρ 0 α) :
    (∃ m ≥ t₀, ∀ t ≥ m, x t = x m ∧ x t ∈ solutionSet (compositeObjective f g)) ∧
      Summable (fun t : ℕ ↦ ‖x t - x (t + 1)‖) ∧
      ∃ xStar ∈ solutionSet (compositeObjective f g), Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hf, -, -, -, hS_ne⟩ := isFBProblem_iff.1 hp
  obtain ⟨-, hα, -, -, hαLg, hαρ1⟩ := stepSizeConditions_iff.1 hc
  obtain ⟨m, hm_ge, hm_le⟩ := exists_infDist_le_tubeLower hp hs hc hseq h₀
  have hE0 : tubeLower μ ρ 0 α = 0 := by
    rw [tubeLower_def]; simp [Real.sqrt_sq (isGloballySharp_iff.1 hs).1.le]
  have hxm_mem : x m ∈ solutionSet (compositeObjective f g) :=
    (hp.isClosed_solutionSet.mem_iff_infDist_zero hS_ne).2
      (le_antisymm (hm_le.trans_eq hE0) Metric.infDist_nonneg)
  have hcoef : 0 < 1 / α - ρ / 2 - Lg / 2 := by
    linarith [(lt_div_iff₀ hα).2 (by nlinarith : (ρ + Lg) / 2 * α < 1)]
  have hfix (s : ℕ) (hxs : x s ∈ solutionSet (compositeObjective f g)) : x (s + 1) = x s := by
    have hdesc := prop_eps_FB_descent_quant hp hseq s
    simp only [mul_zero, zero_div, Real.sqrt_zero, sub_zero] at hdesc
    have hmin := (compositeObjective_add_coe_le_iff hf g (hseq.apply_ne_top s)
      (hseq.apply_ne_top (s + 1)) (c := 0)).1 (by simpa using mem_solutionSet_iff.1 hxs (x (s + 1)))
    exact (sub_eq_zero.1 (norm_eq_zero.1
      (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))))).symm
  have hstay (t : ℕ) (ht : m ≤ t) : x t = x m ∧ x t ∈ solutionSet (compositeObjective f g) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction k with
    | zero => exact ⟨rfl, hxm_mem⟩
    | succ k ih => rw [← Nat.add_assoc, hfix (m + k) ih.2, ih.1]; exact ⟨rfl, hxm_mem⟩
  have hsum : Summable (fun t : ℕ ↦ ‖x t - x (t + 1)‖) := (summable_nat_add_iff m).1
    (summable_zero.congr fun k ↦ by
      rw [(hstay (k + m) (Nat.le_add_left m k)).1, (hstay (k + m + 1) (by omega)).1, sub_self,
        norm_zero])
  exact ⟨⟨m, hm_ge, hstay⟩, hsum, x m, hxm_mem,
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun t ht ↦ ((hstay t ht).1).symm⟩)⟩

/-- On `ℝ`, the standing hypotheses `IsFBProblem`, `IsGloballySharp`, `StepSizeConditions` (both
positive and zero accuracy), strict open-annulus initialization outside the solution set, and
constant-step `IsInexactFBSeq` are jointly satisfiable. -/
theorem exists_standing_hypotheses_theo_Et :
    ∃ (ρ Lg μ α εPos : ℝ) (f : ℝ → EReal) (g gradG : ℝ → ℝ) (x₀ : ℝ) (xSeq : ℕ → ℝ),
      0 < ρ ∧ 0 < Lg ∧ 0 < μ ∧ 0 < εPos ∧ 0 < α ∧
      IsFBProblem ρ Lg f g gradG ∧
      IsGloballySharp μ (compositeObjective f g) ∧
      StepSizeConditions μ ρ Lg εPos α ∧
      StepSizeConditions μ ρ Lg 0 α ∧
      x₀ ∉ solutionSet (compositeObjective f g) ∧
      tubeLower μ ρ εPos α < Metric.infDist x₀ (solutionSet (compositeObjective f g)) ∧
      Metric.infDist x₀ (solutionSet (compositeObjective f g)) < tubeUpper μ ρ εPos α ∧
      tubeLower μ ρ 0 α < Metric.infDist x₀ (solutionSet (compositeObjective f g)) ∧
      Metric.infDist x₀ (solutionSet (compositeObjective f g)) < tubeUpper μ ρ 0 α ∧
      Metric.infDist x₀ (solutionSet (compositeObjective f g)) < 2 * μ / ρ ∧
      xSeq 0 = x₀ ∧
      IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ εPos) xSeq ∧
      IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ 0) xSeq := by
  let f : ℝ → EReal := fun z ↦ ((|z| : ℝ) : EReal)
  let g : ℝ → ℝ := fun z ↦ z ^ 2 / 2
  let xSeq : ℕ → ℝ := fun t ↦ if t = 0 then 1 / 3 else 0
  have hf_gamma0 : IsGammaRho 0 f := by
    dsimp only [f]
    refine isGammaRho_iff.2 ⟨TauCeti.isProper_coe abs,
      (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous,
      isWeaklyConvexEReal_of_isWeaklyConvexOn ?_⟩
    rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨le_rfl, convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [zero_div, zero_mul, add_zero, smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hf_gamma1 : IsGammaRho 1 f := hf_gamma0.mono (by norm_num)
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have hg_lip : TauCeti.HasLipschitzGrad 1 g id := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ by simp⟩
    refine ((((hasFDerivAt_id x).mul (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
      ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by dsimp [g]; ring)).congr_fderiv
      (by ext; simp; ring)
  have hS_eq : solutionSet (compositeObjective f g) = {0} := by
    ext z
    simp only [mem_solutionSet_iff, mem_singleton_iff, compositeObjective_apply, f, g,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine ⟨fun hz ↦ ?_, fun h0 y ↦ ?_⟩
    · have hz0 := hz 0
      norm_num at hz0
      exact abs_eq_zero.1 (le_antisymm (by linarith [sq_nonneg z]) (abs_nonneg z))
    · subst h0
      norm_num
      positivity
  have hS_ne : (solutionSet (compositeObjective f g)).Nonempty := by
    rw [hS_eq]; exact ⟨0, rfl⟩
  have hp : IsFBProblem 1 1 f g id :=
    isFBProblem_iff.2 ⟨hf_gamma1, ⟨0, fun z ↦ EReal.coe_nonneg.2 (abs_nonneg z)⟩,
      hg_conv, hg_lip, hS_ne⟩
  have hs : IsGloballySharp 1 (compositeObjective f g) := by
    refine isGloballySharp_iff.2 ⟨by norm_num, hS_ne, fun z ↦ ?_⟩
    have h0_mem : (0 : ℝ) ∈ solutionSet (compositeObjective f g) := by rw [hS_eq]; rfl
    rw [← apply_eq_iInf_of_mem_solutionSet h0_mem, hS_eq, Metric.infDist_singleton, Real.dist_eq,
      sub_zero, one_mul]
    simp only [compositeObjective_apply, f, g, abs_zero, EReal.coe_zero, zero_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num
    exact div_nonneg (sq_nonneg z) (by norm_num)
  have hd_val : Metric.infDist (1 / 3 : ℝ) (solutionSet (compositeObjective f g)) = 1 / 3 := by
    rw [hS_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)]
  have hseq0 : IsInexactFBSeq f id (fun _ ↦ 1 / 4) (fun _ ↦ 0) xSeq := by
    refine isInexactFBSeq_iff.2 ⟨by simp [f, xSeq], fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun t ↦ ?_⟩
    rw [mem_epsProxSet_iff, isEpsSolution_iff]
    refine ⟨by simp [f], by simp [f], fun z ↦ ?_⟩
    rcases t with _ | t
    · simp only [xSeq, ↓reduceIte, f, id_eq, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        EReal.coe_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
      norm_num
      linarith [le_abs_self z, sq_nonneg z]
    · simp only [xSeq, f, id_eq, Real.norm_eq_abs, sq_abs, EReal.coe_zero, add_zero,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      norm_num
      positivity
  have hseqPos : IsInexactFBSeq f id (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 32) xSeq := by
    refine isInexactFBSeq_iff.2 ⟨hseq0.1, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun t ↦ ?_⟩
    exact mem_epsProxSet_iff.2 ((mem_epsProxSet_iff.1 (hseq0.2.2.2 t)).mono (by norm_num))
  refine ⟨1, 1, 1, 1 / 4, 1 / 32, f, g, id, 1 / 3, xSeq, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hp, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hseqPos, hseq0⟩
  · rw [stepSizeConditions_iff]; norm_num
  · rw [stepSizeConditions_iff]; norm_num
  · rw [hS_eq]; norm_num
  · rw [hd_val, tubeLower_def]
    have hsqrt : (1 / 3 : ℝ) <
        Real.sqrt (1 ^ 2 - 2 * (1 / 32) * (1 + 1) * ((1 / 4 + 1) / (1 / 4))) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · rw [hd_val, tubeUpper_def]
    have hnn := Real.sqrt_nonneg (1 ^ 2 - 2 * (1 / 32) * (1 + 1) * ((1 / 4 + 1) / (1 / 4)))
    linarith
  · rw [hd_val, tubeLower_def]; norm_num
  · rw [hd_val, tubeUpper_def]; norm_num
  · rw [hd_val]; norm_num
end HilbertTube
end Papers.arxiv_2303_14021
end
