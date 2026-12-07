module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangkang Deng, Jiang Hu, "Decentralized
   projected Riemannian gradient method for smooth optimization on compact submanifolds",
   arXiv:2304.08241, https://arxiv.org/abs/2304.08241v4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08241.Consensus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Submanifold Inequalities for Decentralized Projected Gradient Methods

This module formalizes the geometric and smoothness inequalities on compact $C^3$ submanifolds
from Sections 2, 4, and 5.2 of Kangkang Deng and Jiang Hu, "Decentralized projected Riemannian
gradient method for smooth optimization on compact submanifolds" (`arXiv:2304.08241`), using
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_08241.CompactSubmanifoldContext.four_mul_γ_le_diam`: reach-diameter bound
  `4 * ctx.γ ≤ ctx.diam` for nontrivial compact submanifolds.
* `Papers.arxiv_2304_08241.CompactSubmanifoldContext.projRetraction_quad_bound`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.smoothAmbientRetraction_quad_bound`:
  quadratic retraction approximation bounds.
* `Papers.arxiv_2304_08241.SmoothDecentralizedProblem.egrad_quad_upper`,
  `Papers.arxiv_2304_08241.SmoothDecentralizedProblem.riemannian_quad_upper`,
  `Papers.arxiv_2304_08241.SmoothDecentralizedProblem.riemannian_obj_quad_upper`,
  `Papers.arxiv_2304_08241.SmoothDecentralizedProblem.norm_riemGrad_sub_le`,
  `Papers.arxiv_2304_08241.SmoothDecentralizedProblem.norm_avgRiemGrad_sub_le`,
  `Papers.arxiv_2304_08241.SmoothDecentralizedProblem.norm_gradVec_sub_le`: Euclidean and
  Riemannian quadratic upper bounds and Lipschitz Riemannian gradient bounds.
* `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_proj_taylor_le`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_projMean_sub_eucMean_le`,
  `CompactSubmanifoldContext.norm_projMean_sub_eucMean_le_of_mem_neighborhood`:
  second-order projection Taylor bound and extrinsic-vs-manifold mean quadratic bound.
* `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_sum_consensusRiemGrad_le`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_eucMean_generalPGStep_sub_add_le`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_eucMean_generalPGStep_add_smul_le`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_eucMean_generalPGStep_sub_le`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_projMean_generalPGStep_sub_le`:
  consensus Riemannian gradient sum bound and consecutive manifold-mean drift estimates.

## Source correspondence

Corresponds to `arXiv-article.tex`:
* Sec. 2 (`\label{eq:lip-retr}`, `\eqref{eq:bound-retraction1}` L379-383):
  `projRetraction_quad_bound`, `smoothAmbientRetraction_quad_bound`.
* Sec. 4 (`\eqref{eq:grad-Lip}` L519, `\eqref{f-riemannian-Lip}`,
  `\eqref{g-riemannian-lip}` L523-560): `egrad_quad_upper`, `riemannian_quad_upper`,
  `riemannian_obj_quad_upper`, `norm_riemGrad_sub_le`, `norm_avgRiemGrad_sub_le`,
  `norm_gradVec_sub_le`.
* Sec. 4 (`\label{lemma-project}`, `\eqref{projec-second-order1}` L567-628):
  `norm_proj_taylor_le`.
* Sec. 4 (`\label{lemma:quadratic}`, `\eqref{eq:distance-an-rm}` L631-666):
  `norm_projMean_sub_eucMean_le` (repaired on closed `ctx.γ`-tube).
* Sec. 5.2 (`\label{lem:grad-consensus}` L773-789, `\label{lem:diff-avg-x}` L792-823):
  `norm_sum_consensusRiemGrad_le`, `norm_eucMean_generalPGStep_sub_add_le`,
  `norm_eucMean_generalPGStep_add_smul_le`, `norm_eucMean_generalPGStep_sub_le`,
  `norm_projMean_generalPGStep_sub_le`.

## Formalization Notes

* `\label{lemma:quadratic}` (L636) writes `M₂ = max_{x ∈ conv(M)} ‖D² P_M(x)‖`, which can be
  undefined inside `conv(M)` away from the reach tube; repaired using `ctx.secondDerivBound`
  on the closed `ctx.γ`-tube `{z | infDist z M ≤ γ}`.
* `\label{lem:grad-consensus}` (L774) writes `L₂ = 2 max_{x ∈ conv(M)} ‖D² P_{T_x M}‖`; repaired
  using `ctx.tangentLipConst = 2 * ctx.projLipConst` on `ctx.manifoldSet`.
* `\label{lem:diff-avg-x}` (L793) has index typo `x_{i,k}` for `x_{j,k}` and implicitly uses
  tube/neighborhood bounds for `\label{lemma:quadratic}`.
-/

public section

namespace Papers.arxiv_2304_08241

open Filter Matrix Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Reach vs. Diameter and Quadratic Retraction Bounds -/

namespace CompactSubmanifoldContext

section ReachAndRetraction

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
  (ctx : CompactSubmanifoldContext (V := V) (M := M) I)

/-- On any nontrivial compact $C^3$ embedded submanifold, `4 * ctx.γ ≤ ctx.diam` (equivalently
twice the Federer reach is at most the extrinsic diameter). -/
theorem four_mul_γ_le_diam [Nontrivial M] : 4 * ctx.γ ≤ ctx.diam := by
  let φ : M × M → ℝ := fun pq ↦ dist (ctx.emb pq.1) (ctx.emb pq.2)
  have hcont : Continuous φ :=
    (ctx.contMDiff_emb.continuous.comp continuous_fst).dist
      (ctx.contMDiff_emb.continuous.comp continuous_snd)
  obtain ⟨⟨p₀, q₀⟩, _, hpq_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hdiam_le : ctx.diam ≤ dist (ctx.emb p₀) (ctx.emb q₀) := by
    rw [ctx.diam_def, ctx.manifoldSet_def]
    refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact hpq_max (Set.mem_univ (p, q))
  have hdist_le : dist (ctx.emb p₀) (ctx.emb q₀) ≤ ctx.diam := by
    rw [dist_eq_norm]
    exact ctx.norm_sub_le_diam (ctx.manifoldSet_def ▸ Set.mem_range_self p₀)
      (ctx.manifoldSet_def ▸ Set.mem_range_self q₀)
  have hdist_eq : ‖ctx.emb q₀ - ctx.emb p₀‖ = ctx.diam := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact le_antisymm hdist_le hdiam_le
  have hnorm_pos : 0 < ‖ctx.emb q₀ - ctx.emb p₀‖ := by
    rw [hdist_eq]
    exact ctx.diam_pos
  let e := extChartAt I p₀
  let g : E → ℝ := fun u ↦ ‖ctx.emb (e.symm u) - ctx.emb q₀‖ ^ 2
  have hg_localMax : IsLocalMax g (e p₀) := by
    have hmem : ∀ᶠ u in 𝓝 (e p₀), u ∈ e.target :=
      (isOpen_extChartAt_target p₀).mem_nhds (mem_extChartAt_target p₀)
    filter_upwards [hmem] with u _
    have hle : ‖ctx.emb (e.symm u) - ctx.emb q₀‖ ≤ ‖ctx.emb p₀ - ctx.emb q₀‖ := by
      simpa only [φ, dist_eq_norm, Set.mem_ofPred_eq] using
        hpq_max (Set.mem_univ (e.symm u, q₀))
    have hu : ‖ctx.emb (e.symm u) - ctx.emb q₀‖ ^ 2 ≤ ‖ctx.emb p₀ - ctx.emb q₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa only [g, e, (extChartAt I p₀).left_inv (mem_extChartAt_source p₀)] using hu
  have : IsManifold I 2 M := IsManifold.of_le (n := (3 : ℕ∞ω)) (by norm_num)
  have hf_at : DifferentiableAt ℝ (ctx.emb ∘ e.symm) (e p₀) :=
    ((ctx.contMDiff_emb p₀).of_le (by norm_num)).mdifferentiableAt one_ne_zero
      |>.differentiableAt_comp_extChartAt_symm
  have hsq_deriv : HasFDerivAt (fun x : V ↦ ‖x - ctx.emb q₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (ctx.emb p₀ - ctx.emb q₀)) (ctx.emb p₀) := by
    have hsub : HasFDerivAt (fun x : V ↦ x - ctx.emb q₀) (ContinuousLinearMap.id ℝ V)
        (ctx.emb p₀) := (hasFDerivAt_id (ctx.emb p₀)).sub_const (ctx.emb q₀)
    have hnorm := (hasStrictFDerivAt_norm_sq (ctx.emb p₀ - ctx.emb q₀)).hasFDerivAt
    have h2eq : (2 : ℕ) • innerSL ℝ (ctx.emb p₀ - ctx.emb q₀) =
        (2 : ℝ) • innerSL ℝ (ctx.emb p₀ - ctx.emb q₀) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
    rw [h2eq] at hnorm
    have heq : (2 : ℝ) • innerSL ℝ (ctx.emb p₀ - ctx.emb q₀) =
        ((2 : ℝ) • innerSL ℝ (ctx.emb p₀ - ctx.emb q₀)).comp
          (ContinuousLinearMap.id ℝ V) := by ext v; simp
    rw [heq]
    change HasFDerivAt ((fun x : V ↦ ‖x‖ ^ 2) ∘ fun x : V ↦ x - ctx.emb q₀) _ (ctx.emb p₀)
    exact hnorm.comp (ctx.emb p₀) hsub
  have he_inv : (ctx.emb ∘ e.symm) (e p₀) = ctx.emb p₀ := by
    simp only [Function.comp_apply, e, (extChartAt I p₀).left_inv (mem_extChartAt_source p₀)]
  have hsq_deriv' : HasFDerivAt (fun x : V ↦ ‖x - ctx.emb q₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (ctx.emb p₀ - ctx.emb q₀)) ((ctx.emb ∘ e.symm) (e p₀)) :=
    he_inv.symm ▸ hsq_deriv
  have hg_deriv : HasFDerivAt g
      (((2 : ℝ) • innerSL ℝ (ctx.emb p₀ - ctx.emb q₀)).comp
        (fderiv ℝ (ctx.emb ∘ e.symm) (e p₀))) (e p₀) := by
    change HasFDerivAt ((fun x : V ↦ ‖x - ctx.emb q₀‖ ^ 2) ∘ ctx.emb ∘ e.symm) _ (e p₀)
    exact hsq_deriv'.comp (e p₀) hf_at.hasFDerivAt
  have hg_fderiv0 : fderiv ℝ g (e p₀) = 0 := hg_localMax.fderiv_eq_zero
  rw [hg_deriv.fderiv] at hg_fderiv0
  have hmf : mfderiv I 𝓘(ℝ, V) ctx.emb p₀ = fderiv ℝ (ctx.emb ∘ e.symm) (e p₀) := by
    have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (f := ctx.emb) (x := p₀)
      (mem_extChartAt_source p₀) hf_at
    rw [h1, TauCeti.mfderiv_extChartAt_eq_id]
    rfl
  have hnorm_mem :
      ctx.emb q₀ - ctx.emb p₀ ∈ Metric.federerNormalCone ctx.manifoldSet (ctx.emb p₀) := by
    have hemb : Topology.IsEmbedding ctx.emb :=
      (ctx.contMDiff_emb.continuous.isClosedEmbedding ctx.injective_emb).isEmbedding
    rw [ctx.manifoldSet_def,
      Metric.federerNormalCone_range (ctx.contMDiff_emb.of_le (by norm_num))
        (ctx.injective_mfderiv p₀) hemb, ← Metric.orthogonal_immersionTangentSubspace]
    intro w hw
    obtain ⟨u, hu⟩ := (Metric.mem_immersionTangentSubspace_iff).mp hw
    have h0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hg_fderiv0
    rw [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, zero_apply, mul_eq_zero, ← hmf] at h0
    have hinner : ⟪ctx.emb p₀ - ctx.emb q₀, (mfderiv I 𝓘(ℝ, V) ctx.emb p₀) u⟫ = 0 :=
      h0.resolve_left two_ne_zero
    have hw_eq : ⟪ctx.emb p₀ - ctx.emb q₀, w⟫ = 0 := by rwa [← hu]
    rw [real_inner_comm, show ctx.emb q₀ - ctx.emb p₀ = -(ctx.emb p₀ - ctx.emb q₀) by abel,
      inner_neg_left, hw_eq, neg_zero]
  have hcone := ctx.inner_normal_le (ctx.manifoldSet_def ▸ Set.mem_range_self p₀)
    (ctx.manifoldSet_def ▸ Set.mem_range_self q₀) hnorm_mem
  rw [real_inner_self_eq_norm_sq] at hcone
  have h4γ : 0 < 4 * ctx.γ := mul_pos (by norm_num) ctx.γ_pos
  have hdiv : 1 ≤ ‖ctx.emb q₀ - ctx.emb p₀‖ / (4 * ctx.γ) := by
    rw [le_div_iff₀ h4γ]
    rw [div_mul_eq_mul_div, le_div_iff₀ h4γ] at hcone
    nlinarith [sq_pos_of_pos hnorm_pos]
  rw [one_le_div h4γ, hdist_eq] at hdiv
  exact hdiv

/-- Quadratic retraction error bound for the nearest-point projection `ctx.proj` viewed as a
retraction on `ctx.manifoldSet` (special case of Proposition `\label{eq:lip-retr}`). -/
theorem projRetraction_quad_bound :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ x ∈ ctx.manifoldSet, ∀ ξ ∈ (ctx.tangentProj x).range,
      ‖ctx.proj (x + ξ) - x - ξ‖ ≤ M₁ * ‖ξ‖ ^ 2 := by
  refine ⟨max ctx.projQuadConst 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx ξ hξ ↦ ?_⟩
  have htan : ctx.tangentProj x ξ = ξ := ctx.tangentProj_self hx hξ
  have hq := ctx.norm_proj_taylor_global_le hx ξ
  rw [htan] at hq
  exact hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- Ambient-form quadratic retraction bound (Boumal Proposition `\label{eq:lip-retr}`): any
ambient $C^2$ retraction `R : V → V → V` satisfying `R x 0 = x`, `R x ξ ∈ ctx.manifoldSet`,
and `fderiv (R x) 0 ξ = ξ` for `x ∈ ctx.manifoldSet`, `ξ ∈ (ctx.tangentProj x).range`
satisfies a uniform global quadratic bound `‖R x ξ - x - ξ‖ ≤ M₁ * ‖ξ‖ ^ 2`. -/
theorem smoothAmbientRetraction_quad_bound (R : V → V → V)
    (hR_cont : ContDiff ℝ 2 (Function.uncurry R))
    (hR_mem : ∀ x ∈ ctx.manifoldSet, ∀ ξ ∈ (ctx.tangentProj x).range,
      R x ξ ∈ ctx.manifoldSet)
    (hR_zero : ∀ x ∈ ctx.manifoldSet, R x 0 = x)
    (hR_deriv : ∀ x ∈ ctx.manifoldSet, ∀ ξ ∈ (ctx.tangentProj x).range,
      fderiv ℝ (fun v ↦ R x v) 0 ξ = ξ) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ x ∈ ctx.manifoldSet, ∀ ξ ∈ (ctx.tangentProj x).range,
      ‖R x ξ - x - ξ‖ ≤ M₁ * ‖ξ‖ ^ 2 := by
  let S : Set (V × V) := ctx.manifoldSet ×ˢ Metric.closedBall (0 : V) 1
  have hS_comp : IsCompact S := ctx.isCompact_manifoldSet.prod (isCompact_closedBall 0 1)
  let g : V × V → (V × V) →L[ℝ] ((V × V) →L[ℝ] V) :=
    fderiv ℝ (fderiv ℝ (Function.uncurry R))
  have hg_cont : Continuous g :=
    (hR_cont.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨p, hp⟩ := ctx.manifoldSet_nonempty
  have hS_ne : S.Nonempty := ⟨(p, 0), hp, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨p₀, _, hp₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hg_cont.norm.continuousOn
  let M₀ : ℝ := ‖g p₀‖
  let M₁ : ℝ := max M₀ (ctx.diam + 1)
  have hM₁_pos : 0 < M₁ :=
    (add_pos_of_nonneg_of_pos ctx.diam_nonneg zero_lt_one).trans_le (le_max_right _ _)
  refine ⟨M₁, hM₁_pos, fun x hx ξ hξ ↦ ?_⟩
  by_cases hle : ‖ξ‖ ≤ 1
  · let φ : ℝ → V := fun t ↦ R x (t • ξ) - x - t • ξ
    have hφ0 : φ 0 = 0 := by simp [φ, hR_zero x hx]
    have hφ1 : φ 1 = R x ξ - x - ξ := by simp [φ]
    let dR : ℝ → V →L[ℝ] V := fun t ↦ fderiv ℝ (fun v ↦ R x v) (t • ξ)
    have hderiv_φ : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ ((dR t - dR 0) ξ) (Icc (0 : ℝ) 1) t := by
      intro t _
      have hRt_diff : DifferentiableAt ℝ (fun v ↦ R x v) (t • ξ) := by
        have hcomp : (fun v ↦ R x v) = (Function.uncurry R) ∘ fun v ↦ (x, v) := rfl
        rw [hcomp]
        exact ((hR_cont.differentiable (by norm_num)) (x, t • ξ)).comp (t • ξ)
          ((differentiableAt_const x).prodMk differentiableAt_id)
      have hline : HasDerivAt (fun s : ℝ ↦ s • ξ) ξ t := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const ξ
      have h1 : HasDerivAt (fun s : ℝ ↦ R x (s • ξ)) (dR t ξ) t :=
        hRt_diff.hasFDerivAt.comp_hasDerivAt t hline
      have h2 : HasDerivAt (fun s : ℝ ↦ s • ξ) (dR 0 ξ) t := by
        simpa [dR, hR_deriv x hx ξ hξ] using hline
      simpa [φ] using ((h1.sub_const x).fun_sub h2).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hbound_φ : ∀ t ∈ Ico (0 : ℝ) 1, ‖(dR t - dR 0) ξ‖ ≤ M₀ * ‖ξ‖ ^ 2 := by
      intro t ht
      have hfun_eq : (fun w' ↦ fderiv ℝ (fun z' ↦ R x z') w') =
          fun w' ↦ (fderiv ℝ (Function.uncurry R) (x, w')).comp
            (ContinuousLinearMap.inr ℝ V V) := by
        ext w' z'
        have hd : DifferentiableAt ℝ (Function.uncurry R) (x, w') :=
          hR_cont.differentiable (by norm_num) (x, w')
        have hp' : HasFDerivAt (fun z'' : V ↦ (x, z'')) (ContinuousLinearMap.inr ℝ V V) w' :=
          (hasFDerivAt_const x w').prodMk (hasFDerivAt_id w')
        have hcomp : (fun z'' : V ↦ R x z'') = Function.uncurry R ∘ fun z'' : V ↦ (x, z'') := rfl
        change fderiv ℝ (fun z'' ↦ R x z'') w' z' = _
        rw [hcomp, (hd.hasFDerivAt.comp w' hp').fderiv]
      have hdiff_dR : ∀ v ∈ segment ℝ (0 : V) (t • ξ),
          DifferentiableAt ℝ (fun w ↦ fderiv ℝ (fun z ↦ R x z) w) v := by
        intro v _
        rw [hfun_eq]
        have hf1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry R)) :=
          hR_cont.fderiv_right (m := 1) (by norm_num)
        have hcomp2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ (Function.uncurry R) (x, w)) v :=
          ((hf1.differentiable one_ne_zero) (x, v)).comp v
            ((differentiableAt_const x).prodMk differentiableAt_id)
        exact (ContinuousLinearMap.compL ℝ V (V × V) V
          |>.flip (ContinuousLinearMap.inr ℝ V V)).differentiableAt.comp v hcomp2
      have hnorm_d2 : ∀ v ∈ segment ℝ (0 : V) (t • ξ),
          ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ R x z) w) v‖ ≤ M₀ := by
        intro v hv
        rw [segment_eq_image] at hv
        obtain ⟨s, hs, rfl⟩ := hv
        have hv_ball : (1 - s) • (0 : V) + s • (t • ξ) ∈ Metric.closedBall (0 : V) 1 := by
          rw [smul_zero, zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul, norm_smul,
            Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
          calc s * (t * ‖ξ‖) ≤ 1 * (1 * 1) :=
                mul_le_mul hs.2 (mul_le_mul ht.2.le hle (norm_nonneg _) zero_le_one)
                  (mul_nonneg ht.1 (norm_nonneg _)) zero_le_one
            _ = 1 := by norm_num
        have hcomp_eq : fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ R x z) w)
              ((1 - s) • 0 + s • (t • ξ)) =
            (ContinuousLinearMap.compL ℝ V (V × V) V |>.flip
              (ContinuousLinearMap.inr ℝ V V)).comp
              ((g (x, (1 - s) • 0 + s • (t • ξ))).comp (ContinuousLinearMap.inr ℝ V V)) := by
          have hf1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry R)) :=
            hR_cont.fderiv_right (m := 1) (by norm_num)
          have hpair : HasFDerivAt (fun w' : V ↦ (x, w')) (ContinuousLinearMap.inr ℝ V V)
              ((1 - s) • 0 + s • (t • ξ)) :=
            (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
          have hinner : HasFDerivAt (fun w' : V ↦ fderiv ℝ (Function.uncurry R) (x, w'))
              ((g (x, (1 - s) • 0 + s • (t • ξ))).comp (ContinuousLinearMap.inr ℝ V V))
              ((1 - s) • 0 + s • (t • ξ)) :=
            ((hf1.differentiable one_ne_zero) (x, _)).hasFDerivAt.comp _ hpair
          have houter : HasFDerivAt
              (fun L : (V × V) →L[ℝ] V ↦ L.comp (ContinuousLinearMap.inr ℝ V V))
              (ContinuousLinearMap.compL ℝ V (V × V) V |>.flip (ContinuousLinearMap.inr ℝ V V))
              (fderiv ℝ (Function.uncurry R) (x, (1 - s) • 0 + s • (t • ξ))) :=
            (ContinuousLinearMap.compL ℝ V (V × V) V |>.flip
              (ContinuousLinearMap.inr ℝ V V)).hasFDerivAt
          rw [hfun_eq]
          change fderiv ℝ ((fun L ↦ L ∘SL ContinuousLinearMap.inr ℝ V V) ∘
              fun w' ↦ fderiv ℝ (Function.uncurry R) (x, w')) ((1 - s) • 0 + s • (t • ξ)) = _
          rw [(houter.comp ((1 - s) • 0 + s • (t • ξ)) hinner).fderiv]
        have hg_le : ‖g (x, (1 - s) • 0 + s • (t • ξ))‖ ≤ M₀ :=
          hp₀_max ⟨hx, hv_ball⟩
        rw [hcomp_eq]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        have h1 : ‖((g (x, (1 - s) • 0 + s • (t • ξ))) ((0 : V), u)) ((0 : V), y)‖ ≤
            ‖g (x, (1 - s) • 0 + s • (t • ξ)) ((0 : V), u)‖ * ‖((0 : V), y)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have h2 : ‖g (x, (1 - s) • 0 + s • (t • ξ)) ((0 : V), u)‖ ≤
            ‖g (x, (1 - s) • 0 + s • (t • ξ))‖ * ‖((0 : V), u)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have hu0 : ‖((0 : V), u)‖ = ‖u‖ := by simp [Prod.norm_def]
        have hy0 : ‖((0 : V), y)‖ = ‖y‖ := by simp [Prod.norm_def]
        calc ‖((g (x, (1 - s) • 0 + s • (t • ξ))) ((0 : V), u)) ((0 : V), y)‖
            ≤ ‖g (x, (1 - s) • 0 + s • (t • ξ))‖ * ‖u‖ * ‖y‖ := by
              rw [hu0] at h2
              rw [hy0] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg y))
          _ ≤ M₀ * ‖u‖ * ‖y‖ := by gcongr
      have hmv := (convex_segment (0 : V) (t • ξ)).norm_image_sub_le_of_norm_fderiv_le hdiff_dR
        hnorm_d2 (left_mem_segment ℝ 0 _) (right_mem_segment ℝ 0 _)
      have hdR_le : ‖dR t - dR 0‖ ≤ M₀ * ‖ξ‖ := by
        have ht_norm : ‖t • ξ - 0‖ ≤ ‖ξ‖ := by
          rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
        have hmv' := hmv.trans (mul_le_mul_of_nonneg_left ht_norm (norm_nonneg _))
        simpa only [dR, zero_smul] using hmv'
      calc ‖(dR t - dR 0) ξ‖ ≤ ‖dR t - dR 0‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₀ * ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right hdR_le (norm_nonneg _)
        _ = M₀ * ‖ξ‖ ^ 2 := by ring
    have hmean := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv_φ hbound_φ
    rw [hφ1, hφ0, sub_zero] at hmean
    exact hmean.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · push Not at hle
    have hmem : R x ξ ∈ ctx.manifoldSet := hR_mem x hx ξ hξ
    have htri : ‖R x ξ - x - ξ‖ ≤ ctx.diam + ‖ξ‖ := by
      calc ‖R x ξ - x - ξ‖ ≤ ‖R x ξ - x‖ + ‖ξ‖ := norm_sub_le _ _
        _ ≤ ctx.diam + ‖ξ‖ := add_le_add (ctx.norm_sub_le_diam hmem hx) le_rfl
    have hsq1 : 1 ≤ ‖ξ‖ ^ 2 := by nlinarith [hle.le]
    have hsq2 : ‖ξ‖ ≤ ‖ξ‖ ^ 2 := by nlinarith [hle.le]
    have hsq : ctx.diam + ‖ξ‖ ≤ (ctx.diam + 1) * ‖ξ‖ ^ 2 := by
      nlinarith [ctx.diam_nonneg, hsq1, hsq2]
    exact htri.trans (hsq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

end ReachAndRetraction

end CompactSubmanifoldContext

/-! ### 2. Riemannian Quadratic Upper Bounds and Gradient Lipschitz Bounds -/

namespace SmoothDecentralizedProblem

section SmoothnessInequalities

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
  {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
  (prob : SmoothDecentralizedProblem ctx n)

/-- Euclidean quadratic upper bound `\eqref{eq:grad-Lip}` on `convexHull ℝ ctx.manifoldSet`. -/
theorem egrad_quad_upper {i : Fin n} {x y : V}
    (hx : x ∈ convexHull ℝ ctx.manifoldSet) (hy : y ∈ convexHull ℝ ctx.manifoldSet) :
    prob.f i y ≤ prob.f i x + ⟪gradient (prob.f i) x, y - x⟫ +
      (prob.Lf / 2) * ‖y - x‖ ^ 2 := by
  let v : V := y - x
  let φ : ℝ → ℝ := fun t ↦
    prob.f i (x + t • v) - prob.f i x - t * ⟪gradient (prob.f i) x, v⟫ -
      (prob.Lf / 2) * t ^ 2 * ‖v‖ ^ 2
  have hconv : Convex ℝ (convexHull ℝ ctx.manifoldSet) := convex_convexHull ℝ ctx.manifoldSet
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ
        (⟪gradient (prob.f i) (x + t • v) - gradient (prob.f i) x, v⟫ - prob.Lf * t * ‖v‖ ^ 2)
        (Icc (0 : ℝ) 1) t := by
    intro t _
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ prob.f i (x + s • v))
        ⟪gradient (prob.f i) (x + t • v), v⟫ t := by
      have hg := (prob.differentiable i (x + t • v)).hasGradientAt
      have hd := hg.hasFDerivAt.comp_hasDerivAt t hγ
      rw [InnerProductSpace.toDual_apply_apply] at hd
      exact hd
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient (prob.f i) x, v⟫)
        ⟪gradient (prob.f i) x, v⟫ t := by
      have h2' := (hasDerivAt_id' t).mul_const ⟪gradient (prob.f i) x, v⟫
      rwa [one_mul] at h2'
    have h3 : HasDerivAt (fun s : ℝ ↦ (prob.Lf / 2) * s ^ 2 * ‖v‖ ^ 2)
        (prob.Lf * t * ‖v‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
        · ext s; simp only [Pi.mul_apply]; ring
        · ring
      have hmul := (hp.const_mul (prob.Lf / 2)).mul_const (‖v‖ ^ 2)
      convert hmul using 1
      ring
    have hcomb := ((h1.sub_const (prob.f i x)).sub h2).sub h3
    convert hcomb.hasDerivWithinAt (s := Icc (0 : ℝ) 1) using 1
    rw [inner_sub_left]
  have hnonpos : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradient (prob.f i) (x + t • v) - gradient (prob.f i) x, v⟫ -
        prob.Lf * t * ‖v‖ ^ 2 ≤ 0 := by
    intro t ht
    have ht_mem : x + t • v ∈ convexHull ℝ ctx.manifoldSet := by
      have hseg_mem : x + t • v ∈ segment ℝ x y := by
        rw [segment_eq_image]
        exact ⟨t, ⟨ht.1, ht.2.le⟩, by dsimp only [v]; module⟩
      exact hconv.segment_subset hx hy hseg_mem
    have hlip := prob.lipschitzOn_egrad i (x + t • v) ht_mem x hx
    have hdiff : ‖(x + t • v) - x‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    rw [hdiff] at hlip
    have hcs : ⟪gradient (prob.f i) (x + t • v) - gradient (prob.f i) x, v⟫ ≤
        ‖gradient (prob.f i) (x + t • v) - gradient (prob.f i) x‖ * ‖v‖ :=
      real_inner_le_norm _ _
    have hmul : ‖gradient (prob.f i) (x + t • v) - gradient (prob.f i) x‖ * ‖v‖ ≤
        (prob.Lf * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
    linarith [show (prob.Lf * (t * ‖v‖)) * ‖v‖ = prob.Lf * t * ‖v‖ ^ 2 by ring]
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    intro t _
    have hγc : Continuous (fun s : ℝ ↦ x + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hf : Continuous (fun s : ℝ ↦ prob.f i (x + s • v)) :=
      (prob.differentiable i).continuous.comp hγc
    have hrest : Continuous (fun s : ℝ ↦
        prob.f i x + s * ⟪gradient (prob.f i) x, v⟫ + (prob.Lf / 2) * s ^ 2 * ‖v‖ ^ 2) :=
      (continuous_const.add (continuous_id.mul continuous_const)).add
        ((continuous_const.mul (continuous_pow 2)).mul continuous_const)
    have hcont_sub : Continuous (fun s : ℝ ↦
        prob.f i (x + s • v) -
          (prob.f i x + s * ⟪gradient (prob.f i) x, v⟫ + (prob.Lf / 2) * s ^ 2 * ‖v‖ ^ 2)) :=
      hf.sub hrest
    have hφ_eq : φ = fun s : ℝ ↦
        prob.f i (x + s • v) -
          (prob.f i x + s * ⟪gradient (prob.f i) x, v⟫ + (prob.Lf / 2) * s ^ 2 * ‖v‖ ^ 2) := by
      ext s; dsimp only [φ]; ring
    rw [hφ_eq]
    exact hcont_sub.continuousWithinAt
  have hant : AntitoneOn φ (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hderiv t (Ioo_subset_Icc_self ht)).mono interior_subset)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hnonpos t (Ioo_subset_Ico_self ht))
  have h10 : φ 1 ≤ φ 0 := hant ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0 : φ 0 = 0 := by simp [φ]
  have h1 : φ 1 = prob.f i y - prob.f i x - ⟪gradient (prob.f i) x, y - x⟫ -
      (prob.Lf / 2) * ‖y - x‖ ^ 2 := by
    simp [φ, v]
  linarith

/-- Riemannian quadratic upper bound `\eqref{f-riemannian-Lip}` for each local objective
`prob.f i` on `ctx.manifoldSet`. -/
theorem riemannian_quad_upper {i : Fin n} {x y : V}
    (hx : x ∈ ctx.manifoldSet) (hy : y ∈ ctx.manifoldSet) :
    prob.f i y - prob.f i x ≤ ⟪prob.riemGrad i x, y - x⟫ + (prob.Lg / 2) * ‖y - x‖ ^ 2 := by
  have hegrad := prob.egrad_quad_upper (i := i)
    (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
  have hsplit : gradient (prob.f i) x =
      prob.riemGrad i x + ctx.normalProj x (gradient (prob.f i) x) := by
    rw [prob.riemGrad_def, ctx.normalProj_apply]; abel
  have hnorm_in : ctx.normalProj x (gradient (prob.f i) x) ∈
      Metric.federerNormalCone ctx.manifoldSet x :=
    ctx.normalProj_mem_federerNormalCone hx _
  have hcone := ctx.inner_normal_le hx hy hnorm_in
  have hnp : ‖ctx.normalProj x (gradient (prob.f i) x)‖ ≤ prob.LG :=
    (ctx.norm_normalProj_apply_le hx _).trans (prob.norm_egrad_le i x hx)
  have hcone2 : ⟪ctx.normalProj x (gradient (prob.f i) x), y - x⟫ ≤
      (prob.LG / (4 * ctx.γ)) * ‖y - x‖ ^ 2 :=
    hcone.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hnp (mul_pos (by norm_num) ctx.γ_pos).le) (sq_nonneg _))
  have hdiv_eq : prob.LG / (4 * ctx.γ) = (prob.LG / (2 * ctx.γ)) / 2 := by ring
  rw [hdiv_eq] at hcone2
  rw [hsplit, inner_add_left] at hegrad
  rw [prob.Lg_def]
  linarith

/-- Riemannian quadratic upper bound for the global average objective `prob.obj` on
`ctx.manifoldSet`. -/
theorem riemannian_obj_quad_upper {x y : V}
    (hx : x ∈ ctx.manifoldSet) (hy : y ∈ ctx.manifoldSet) :
    prob.obj y - prob.obj x ≤ ⟪prob.avgRiemGrad x, y - x⟫ + (prob.Lg / 2) * ‖y - x‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsum : ∑ i : Fin n, (prob.f i y - prob.f i x) ≤
      ∑ i : Fin n, (⟪prob.riemGrad i x, y - x⟫ + (prob.Lg / 2) * ‖y - x‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ prob.riemannian_quad_upper hx hy
  have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, ← prob.obj_apply, ← prob.obj_apply] at hdiv
  rw [Finset.sum_add_distrib, mul_add, ← sum_inner, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, show (n : ℝ)⁻¹ * ((n : ℝ) * ((prob.Lg / 2) * ‖y - x‖ ^ 2)) =
      (prob.Lg / 2) * ‖y - x‖ ^ 2 by field_simp [hn],
    ← real_inner_smul_left, ← prob.avgRiemGrad_eq_avg] at hdiv
  exact hdiv

/-- Lipschitz continuity `\eqref{g-riemannian-lip}` of local Riemannian gradients `prob.riemGrad i`
on `ctx.manifoldSet`. -/
theorem norm_riemGrad_sub_le {i : Fin n} {x y : V}
    (hx : x ∈ ctx.manifoldSet) (hy : y ∈ ctx.manifoldSet) :
    ‖prob.riemGrad i x - prob.riemGrad i y‖ ≤ (prob.Lf + prob.LG * ctx.projLipConst) * ‖x - y‖ := by
  have hsplit : prob.riemGrad i x - prob.riemGrad i y =
      ctx.tangentProj x (gradient (prob.f i) x - gradient (prob.f i) y) +
        (ctx.tangentProj x - ctx.tangentProj y) (gradient (prob.f i) y) := by
    simp only [prob.riemGrad_def, map_sub, sub_apply]
    abel
  rw [hsplit]
  have h1 : ‖ctx.tangentProj x (gradient (prob.f i) x - gradient (prob.f i) y)‖ ≤
      prob.Lf * ‖x - y‖ :=
    (ctx.norm_tangentProj_apply_le hx _).trans
      (prob.lipschitzOn_egrad i x (subset_convexHull ℝ _ hx) y (subset_convexHull ℝ _ hy))
  have h2 : ‖(ctx.tangentProj x - ctx.tangentProj y) (gradient (prob.f i) y)‖ ≤
      prob.LG * ctx.projLipConst * ‖x - y‖ :=
    calc ‖(ctx.tangentProj x - ctx.tangentProj y) (gradient (prob.f i) y)‖
        ≤ ‖ctx.tangentProj x - ctx.tangentProj y‖ * ‖gradient (prob.f i) y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ctx.projLipConst * ‖x - y‖) * prob.LG :=
          mul_le_mul (ctx.norm_tangentProj_sub_le hx hy) (prob.norm_egrad_le i y hy)
            (norm_nonneg _) (mul_nonneg ctx.projLipConst_nonneg (norm_nonneg _))
      _ = prob.LG * ctx.projLipConst * ‖x - y‖ := by ring
  calc ‖ctx.tangentProj x (gradient (prob.f i) x - gradient (prob.f i) y) +
          (ctx.tangentProj x - ctx.tangentProj y) (gradient (prob.f i) y)‖
      ≤ ‖ctx.tangentProj x (gradient (prob.f i) x - gradient (prob.f i) y)‖ +
          ‖(ctx.tangentProj x - ctx.tangentProj y) (gradient (prob.f i) y)‖ := norm_add_le _ _
    _ ≤ prob.Lf * ‖x - y‖ + prob.LG * ctx.projLipConst * ‖x - y‖ := add_le_add h1 h2
    _ = (prob.Lf + prob.LG * ctx.projLipConst) * ‖x - y‖ := by ring

/-- `prob.L`-Lipschitz bound on local Riemannian gradients over `ctx.manifoldSet`. -/
theorem norm_riemGrad_sub_le_L {i : Fin n} {x y : V}
    (hx : x ∈ ctx.manifoldSet) (hy : y ∈ ctx.manifoldSet) :
    ‖prob.riemGrad i x - prob.riemGrad i y‖ ≤ prob.L * ‖x - y‖ :=
  (prob.norm_riemGrad_sub_le hx hy).trans
    (mul_le_mul_of_nonneg_right prob.riemLip_le_L (norm_nonneg _))

/-- `prob.L`-Lipschitz bound on the global Riemannian gradient `prob.avgRiemGrad` over
`ctx.manifoldSet`. -/
theorem norm_avgRiemGrad_sub_le {x y : V}
    (hx : x ∈ ctx.manifoldSet) (hy : y ∈ ctx.manifoldSet) :
    ‖prob.avgRiemGrad x - prob.avgRiemGrad y‖ ≤ prob.L * ‖x - y‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [prob.avgRiemGrad_eq_avg, prob.avgRiemGrad_eq_avg, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), ← Finset.sum_sub_distrib]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (prob.riemGrad i x - prob.riemGrad i y)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.riemGrad i x - prob.riemGrad i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, prob.L * ‖x - y‖ := by
        gcongr with i _
        exact prob.norm_riemGrad_sub_le_L hx hy
    _ = prob.L * ‖x - y‖ := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

/-- `prob.L`-Lipschitz bound for the stacked Riemannian gradient vector `prob.gradVec` over
`ctx.manifoldSet ^ n`. -/
theorem norm_gradVec_sub_le {x y : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet) (hy : ∀ i, y i ∈ ctx.manifoldSet) :
    ‖prob.gradVec x - prob.gradVec y‖ ≤ prob.L * ‖x - y‖ := by
  have hsq : ‖prob.gradVec x - prob.gradVec y‖ ^ 2 ≤ (prob.L * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := prob.norm_riemGrad_sub_le_L (i := i) (hx i) (hy i)
    have hsq_i := pow_le_pow_left₀ (norm_nonneg _) hi 2
    simpa only [PiLp.sub_apply, gradVec_apply, mul_pow] using hsq_i
  exact le_of_sq_le_sq hsq (mul_nonneg prob.L_nonneg (norm_nonneg _))

end SmoothnessInequalities

end SmoothDecentralizedProblem

/-! ### 3. Second-Order Projection Taylor and Mean-Comparison Bounds -/

namespace CompactSubmanifoldContext

section ProjectionTaylorAndMean

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
  (ctx : CompactSubmanifoldContext (V := V) (M := M) I)

/-- Second-order Taylor remainder bound for `ctx.proj` on `‖u‖ ≤ ctx.γ` (`\label{lemma-project}`,
`\eqref{projec-second-order1}`). -/
theorem norm_proj_taylor_le {p : V} (hp : p ∈ ctx.manifoldSet) {u : V} (hu : ‖u‖ ≤ ctx.γ) :
    ‖ctx.proj (p + u) - p - ctx.tangentProj p u‖ ≤ ctx.secondDerivBound * ‖u‖ ^ 2 := by
  rw [ctx.tangentProj_def, ctx.proj_def, ctx.manifoldSet_def]
  rw [ctx.manifoldSet_def] at hp
  exact Metric.norm_nearestPointProj_taylor_le ctx.contMDiff_emb ctx.injective_mfderiv
    ctx.injective_emb ctx.two_mul_γ_pos ctx.le_federerReachEdist ctx.γ_lt_two_mul_γ
    (M₂ := ctx.secondDerivBound)
    (fun z hz ↦ by
      rw [← ctx.manifoldSet_def] at hz ⊢
      rw [← ctx.proj_def]
      exact ctx.norm_secondDeriv_proj_le_on_tube hz)
    hp hu

/-- Second-order bound between the induced manifold mean `ctx.projMean x` and the Euclidean
mean `eucMean x` on the closed `ctx.γ`-tube (`\label{lemma:quadratic}`, repaired on
`{z | infDist z M ≤ γ}`). -/
theorem norm_projMean_sub_eucMean_le {n : ℕ} [NeZero n] {x : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet)
    (hinf : Metric.infDist (eucMean x) ctx.manifoldSet ≤ ctx.γ)
    (hxi : ∀ i, ‖x i - ctx.projMean x‖ ≤ ctx.γ) :
    ‖ctx.projMean x - eucMean x‖ ≤
      ctx.secondDerivBound * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 / n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hraw := Metric.norm_nearestPointProj_mean_sub_le ctx.contMDiff_emb ctx.injective_mfderiv
    ctx.injective_emb ctx.two_mul_γ_pos ctx.le_federerReachEdist ctx.γ_lt_two_mul_γ
    (M₂ := ctx.secondDerivBound)
    (fun z hz ↦ by
      rw [← ctx.manifoldSet_def] at hz ⊢
      rw [← ctx.proj_def]
      exact ctx.norm_secondDeriv_proj_le_on_tube hz)
    hn (fun i ↦ x i)
    (fun i ↦ by rw [← ctx.manifoldSet_def]; exact hx i)
    (by rw [← ctx.manifoldSet_def, ← eucMean_def]; exact hinf)
    (fun i ↦ by
      rw [← ctx.manifoldSet_def, ← eucMean_def, ← ctx.proj_def, ← ctx.projMean_def]
      exact hxi i)
  rw [← ctx.manifoldSet_def, ← ctx.proj_def, ← eucMean_def, ← ctx.projMean_def] at hraw
  have hnorm_sq : ‖x - replicateVec (ctx.projMean x)‖ ^ 2 =
      ∑ i : Fin n, ‖x i - ctx.projMean x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, replicateVec_apply]
  rw [hnorm_sq]
  exact hraw

/-- Specialization of `norm_projMean_sub_eucMean_le` to `x ∈ ctx.neighborhood`. -/
theorem norm_projMean_sub_eucMean_le_of_mem_neighborhood {n : ℕ} [NeZero n]
    {x : PiLp 2 fun _ : Fin n ↦ V} (hx : x ∈ ctx.neighborhood) :
    ‖ctx.projMean x - eucMean x‖ ≤
      ctx.secondDerivBound * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 / n := by
  have hmem := (ctx.mem_neighborhood_iff.mp hx).1
  have hrad := (ctx.mem_neighborhood_iff.mp hx).2
  exact ctx.norm_projMean_sub_eucMean_le hmem
    ((ctx.infDist_eucMean_le_half_γ hx).trans (by linarith [ctx.γ_pos]))
    (fun i ↦ (hrad i).trans (by linarith [ctx.γ_pos]))

end ProjectionTaylorAndMean

/-! ### 4. Consensus Gradient Sum and Consecutive Manifold-Mean Drift -/

section ConsensusGradAndDrift

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
  (ctx : CompactSubmanifoldContext (V := V) (M := M) I)

/-- Quadratic bound on the sum of Riemannian consensus gradients
(`Lemma \label{lem:grad-consensus}`, `\eqref{eq:sum-consen-grad}`). -/
theorem norm_sum_consensusRiemGrad_le {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    (t : ℕ) {x : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet) :
    ‖∑ i : Fin n, consensusRiemGrad ctx net t x i‖ ≤
      Real.sqrt n * ctx.tangentLipConst * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by
  let xBar := ctx.projMean x
  have hzero : ∑ i : Fin n, ctx.tangentProj xBar (consensusEgrad net t x i) = 0 := by
    rw [← map_sum, sum_consensusEgrad_eq_zero net t x, map_zero]
  have heq : ∑ i : Fin n, consensusRiemGrad ctx net t x i =
      ∑ i : Fin n, (ctx.tangentProj (x i) - ctx.tangentProj xBar) (consensusEgrad net t x i) := by
    rw [← sub_zero (∑ i : Fin n, consensusRiemGrad ctx net t x i), ← hzero,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [consensusRiemGrad_apply]
  have hcol_wt : ∀ j : Fin n, ∑ i : Fin n, (net.weights ^ t) i j = 1 :=
    fun j ↦ sum_col_of_mem_doublyStochastic (net.weights_pow_mem_doublyStochastic t) j
  have hrow_wt : ∀ i : Fin n, ∑ j : Fin n, (net.weights ^ t) i j = 1 :=
    fun i ↦ sum_row_of_mem_doublyStochastic (net.weights_pow_mem_doublyStochastic t) i
  have hwt_nonneg : ∀ i j : Fin n, 0 ≤ (net.weights ^ t) i j :=
    fun i j ↦ nonneg_of_mem_doublyStochastic (net.weights_pow_mem_doublyStochastic t)
  have hegrad_sum : ∑ i : Fin n, ‖consensusEgrad net t x i‖ ≤
      2 * ∑ i : Fin n, ‖x i - xBar‖ := by
    calc ∑ i : Fin n, ‖consensusEgrad net t x i‖
        = ∑ i : Fin n, ‖(x i - xBar) - ∑ j : Fin n, (net.weights ^ t) i j • (x j - xBar)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [consensusEgrad_sub_replicate net t x xBar, consensusEgrad_apply]
          simp [PiLp.sub_apply, replicateVec_apply]
      _ ≤ ∑ i : Fin n, (‖x i - xBar‖ +
            ∑ j : Fin n, (net.weights ^ t) i j * ‖x j - xBar‖) := by
          refine Finset.sum_le_sum fun i _ ↦ (norm_sub_le _ _).trans ?_
          refine add_le_add le_rfl (le_of_le_of_eq (norm_sum_le (Finset.univ : Finset (Fin n))
            fun j ↦ (net.weights ^ t) i j • (x j - xBar)) ?_)
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hwt_nonneg i j)]
      _ = (∑ i : Fin n, ‖x i - xBar‖) +
            ∑ i : Fin n, ∑ j : Fin n, (net.weights ^ t) i j * ‖x j - xBar‖ :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin n, ‖x i - xBar‖) + ∑ j : Fin n, ‖x j - xBar‖ := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, hcol_wt j, one_mul]
      _ = 2 * ∑ i : Fin n, ‖x i - xBar‖ := by ring
  have hmax : ∀ i : Fin n, ‖x i - xBar‖ ≤ ‖x - replicateVec xBar‖ := fun i ↦ by
    have hsq : ‖x i - xBar‖ ^ 2 ≤ ‖x - replicateVec xBar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [PiLp.sub_apply, replicateVec_apply] using
        Finset.single_le_sum (f := fun j : Fin n ↦ ‖x j - xBar‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hsum1 : ∑ i : Fin n, ‖x i - xBar‖ ≤ Real.sqrt n * ‖x - replicateVec xBar‖ := by
    have hs := sum_norm_le_sqrt_mul_norm (x - replicateVec xBar)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) hs
    simp [PiLp.sub_apply, replicateVec_apply]
  rw [heq]
  calc ‖∑ i : Fin n, (ctx.tangentProj (x i) - ctx.tangentProj xBar) (consensusEgrad net t x i)‖
      ≤ ∑ i : Fin n, ‖(ctx.tangentProj (x i) - ctx.tangentProj xBar)
          (consensusEgrad net t x i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, (ctx.projLipConst * ‖x i - xBar‖) * ‖consensusEgrad net t x i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖(ctx.tangentProj (x i) - ctx.tangentProj xBar) (consensusEgrad net t x i)‖
            ≤ ‖ctx.tangentProj (x i) - ctx.tangentProj xBar‖ * ‖consensusEgrad net t x i‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (ctx.projLipConst * ‖x i - xBar‖) * ‖consensusEgrad net t x i‖ :=
              mul_le_mul_of_nonneg_right
                (ctx.norm_tangentProj_sub_le (hx i) (ctx.projMean_mem_manifoldSet x))
                (norm_nonneg _)
    _ ≤ ∑ i : Fin n, (ctx.projLipConst * ‖x - replicateVec xBar‖) *
          ‖consensusEgrad net t x i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmax i) ctx.projLipConst_nonneg) (norm_nonneg _)
    _ = (ctx.projLipConst * ‖x - replicateVec xBar‖) * ∑ i : Fin n, ‖consensusEgrad net t x i‖ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (ctx.projLipConst * ‖x - replicateVec xBar‖) * (2 * ∑ i : Fin n, ‖x i - xBar‖) :=
        mul_le_mul_of_nonneg_left hegrad_sum
          (mul_nonneg ctx.projLipConst_nonneg (norm_nonneg _))
    _ ≤ (ctx.projLipConst * ‖x - replicateVec xBar‖) *
          (2 * (Real.sqrt n * ‖x - replicateVec xBar‖)) := by
        gcongr
        exact mul_nonneg ctx.projLipConst_nonneg (norm_nonneg _)
    _ = Real.sqrt n * ctx.tangentLipConst * ‖x - replicateVec xBar‖ ^ 2 := by
        rw [ctx.tangentLipConst_def]; ring

/-- Averaged second-order remainder estimate for `generalPGStep` against
`consensusRiemGrad + α • u`. -/
theorem norm_eucMean_generalPGStep_sub_add_le {n : ℕ} [NeZero n]
    (net : DoublyStochasticNetwork n) (t : ℕ) (α : ℝ)
    {x u : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet) (hu : ∀ i, u i ∈ (ctx.tangentProj (x i)).range) :
    ‖eucMean (generalPGStep ctx net t α x u) - eucMean x +
        (n : ℝ)⁻¹ • ∑ i : Fin n, consensusRiemGrad ctx net t x i + α • eucMean u‖ ≤
      (2 * ctx.projQuadConst / n) * ‖consensusEgrad net t x‖ ^ 2 +
        (2 * ctx.projQuadConst * α ^ 2 / n) * ‖u‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let xNext := generalPGStep ctx net t α x u
  let d : Fin n → V := fun i ↦ -(consensusEgrad net t x i + α • u i)
  have hxNext_eq : ∀ i, xNext i = ctx.proj (x i + d i) := fun i ↦ by
    simp only [xNext, generalPGStep_apply, d, consensusEgrad_apply]
    congr 1; abel
  have htan_d : ∀ i, ctx.tangentProj (x i) (d i) =
      -(consensusRiemGrad ctx net t x i + α • u i) := fun i ↦ by
    simp only [d, map_neg, map_add, map_smul, consensusRiemGrad_apply,
      ctx.tangentProj_self (hx i) (hu i)]
  have hmean_eq : eucMean xNext - eucMean x +
      (n : ℝ)⁻¹ • ∑ i : Fin n, consensusRiemGrad ctx net t x i + α • eucMean u =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (ctx.proj (x i + d i) - x i - ctx.tangentProj (x i) (d i)) := by
    simp only [eucMean_def]
    rw [← smul_sub, ← smul_add, smul_comm α (n : ℝ)⁻¹ _, ← smul_add, Finset.smul_sum]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hxNext_eq i, htan_d i]
    abel
  have hd_sq : ∀ i : Fin n, ‖d i‖ ^ 2 ≤
      2 * ‖consensusEgrad net t x i‖ ^ 2 + 2 * α ^ 2 * ‖u i‖ ^ 2 := fun i ↦ by
    have h1 : ‖d i‖ ≤ ‖consensusEgrad net t x i‖ + ‖α • u i‖ := by
      dsimp only [d]; rw [norm_neg]; exact norm_add_le _ _
    have h2 : ‖d i‖ ^ 2 ≤ (‖consensusEgrad net t x i‖ + |α| * ‖u i‖) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖consensusEgrad net t x i‖ - |α| * ‖u i‖), sq_abs α]
  rw [hmean_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ *
        ‖∑ i : Fin n, (ctx.proj (x i + d i) - x i - ctx.tangentProj (x i) (d i))‖
      ≤ (n : ℝ)⁻¹ *
          ∑ i : Fin n, ‖ctx.proj (x i + d i) - x i - ctx.tangentProj (x i) (d i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ctx.projQuadConst * ‖d i‖ ^ 2 := by
        gcongr with i _
        exact ctx.norm_proj_taylor_global_le (hx i) (d i)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ctx.projQuadConst * (2 * ‖consensusEgrad net t x i‖ ^ 2 + 2 * α ^ 2 * ‖u i‖ ^ 2) := by
        gcongr with i _
        · exact ctx.projQuadConst_nonneg
        · exact hd_sq i
    _ = (2 * ctx.projQuadConst / n) * (∑ i : Fin n, ‖consensusEgrad net t x i‖ ^ 2) +
          (2 * ctx.projQuadConst * α ^ 2 / n) * (∑ i : Fin n, ‖u i‖ ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ = (2 * ctx.projQuadConst / n) * ‖consensusEgrad net t x‖ ^ 2 +
          (2 * ctx.projQuadConst * α ^ 2 / n) * ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]

/-- Remainder estimate for `eucMean (generalPGStep ctx net t α x u) - eucMean x + α • eucMean u`
used in `\eqref{eq:tmp1}`. -/
theorem norm_eucMean_generalPGStep_add_smul_le {n : ℕ} [NeZero n]
    (net : DoublyStochasticNetwork n) (t : ℕ) (α : ℝ)
    {x u : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet) (hu : ∀ i, u i ∈ (ctx.tangentProj (x i)).range) :
    ‖eucMean (generalPGStep ctx net t α x u) - eucMean x + α • eucMean u‖ ≤
      ((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst) / n) *
          ‖x - replicateVec (ctx.projMean x)‖ ^ 2 +
        (2 * ctx.projQuadConst * α ^ 2 / n) * ‖u‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let xNext := generalPGStep ctx net t α x u
  let rem := eucMean xNext - eucMean x +
    (n : ℝ)⁻¹ • ∑ i : Fin n, consensusRiemGrad ctx net t x i + α • eucMean u
  let cterm := (n : ℝ)⁻¹ • ∑ i : Fin n, consensusRiemGrad ctx net t x i
  have hsplit : eucMean xNext - eucMean x + α • eucMean u = rem - cterm := by
    dsimp only [rem, cterm]; abel
  have hrem := ctx.norm_eucMean_generalPGStep_sub_add_le net t α hx hu
  have hegrad : ‖consensusEgrad net t x‖ ≤ 2 * ‖x - replicateVec (ctx.projMean x)‖ := by
    rw [consensusEgrad_sub_replicate net t x (ctx.projMean x)]
    exact norm_consensusEgrad_le net t _
  have hegrad_sq : (2 * ctx.projQuadConst / n) * ‖consensusEgrad net t x‖ ^ 2 ≤
      (8 * ctx.projQuadConst / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hegrad 2
    calc (2 * ctx.projQuadConst / n) * ‖consensusEgrad net t x‖ ^ 2
        ≤ (2 * ctx.projQuadConst / n) * (2 * ‖x - replicateVec (ctx.projMean x)‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq
            (div_nonneg (mul_nonneg zero_le_two ctx.projQuadConst_nonneg) hn_pos.le)
      _ = (8 * ctx.projQuadConst / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by ring
  have hcterm : ‖cterm‖ ≤
      (Real.sqrt n * ctx.tangentLipConst / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by
    dsimp only [cterm]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, consensusRiemGrad ctx net t x i‖
        ≤ (n : ℝ)⁻¹ * (Real.sqrt n * ctx.tangentLipConst *
            ‖x - replicateVec (ctx.projMean x)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (ctx.norm_sum_consensusRiemGrad_le net t hx)
            (inv_nonneg.mpr hn_pos.le)
      _ = (Real.sqrt n * ctx.tangentLipConst / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by
          ring
  rw [hsplit]
  calc ‖rem - cterm‖ ≤ ‖rem‖ + ‖cterm‖ := norm_sub_le _ _
    _ ≤ ((8 * ctx.projQuadConst / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 +
          (2 * ctx.projQuadConst * α ^ 2 / n) * ‖u‖ ^ 2) +
          (Real.sqrt n * ctx.tangentLipConst / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 :=
        add_le_add (hrem.trans (add_le_add hegrad_sq le_rfl)) hcterm
    _ = ((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst) / n) *
          ‖x - replicateVec (ctx.projMean x)‖ ^ 2 +
        (2 * ctx.projQuadConst * α ^ 2 / n) * ‖u‖ ^ 2 := by ring

/-- Bound on `‖eucMean (generalPGStep ctx net t α x u) - eucMean x‖`
(Eq. `(5.22)` in `\label{lem:diff-avg-x}`). -/
theorem norm_eucMean_generalPGStep_sub_le {n : ℕ} [NeZero n]
    (net : DoublyStochasticNetwork n) (t : ℕ) (α : ℝ)
    {x u : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet) (hu : ∀ i, u i ∈ (ctx.tangentProj (x i)).range) :
    ‖eucMean (generalPGStep ctx net t α x u) - eucMean x‖ ≤
      ((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst) / n) *
          ‖x - replicateVec (ctx.projMean x)‖ ^ 2 +
        (2 * ctx.projQuadConst * α ^ 2 / n) * ‖u‖ ^ 2 + |α| * ‖eucMean u‖ := by
  let xNext := generalPGStep ctx net t α x u
  have hsplit : eucMean xNext - eucMean x =
      (eucMean xNext - eucMean x + α • eucMean u) - α • eucMean u := by abel
  rw [hsplit]
  have h1 := ctx.norm_eucMean_generalPGStep_add_smul_le net t α hx hu
  have h2 : ‖α • eucMean u‖ = |α| * ‖eucMean u‖ := by rw [norm_smul, Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (by rw [h2]; exact add_le_add h1 le_rfl)

/-- Consecutive manifold-mean drift estimate (`Lemma \label{lem:diff-avg-x}`,
`\eqref{eq:diff-avg-x}`) under tube bounds on `x` and `generalPGStep ctx net t α x u`. -/
theorem norm_projMean_generalPGStep_sub_le_of_tube {n : ℕ} [NeZero n]
    (net : DoublyStochasticNetwork n) (t : ℕ) (α : ℝ)
    {x u : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet)
    (hx_inf : Metric.infDist (eucMean x) ctx.manifoldSet ≤ ctx.γ)
    (hx_rad : ∀ i, ‖x i - ctx.projMean x‖ ≤ ctx.γ)
    (hxNext_inf : Metric.infDist (eucMean (generalPGStep ctx net t α x u)) ctx.manifoldSet ≤ ctx.γ)
    (hxNext_rad : ∀ i, ‖generalPGStep ctx net t α x u i -
        ctx.projMean (generalPGStep ctx net t α x u)‖ ≤ ctx.γ)
    (hu : ∀ i, u i ∈ (ctx.tangentProj (x i)).range) :
    ‖ctx.projMean (generalPGStep ctx net t α x u) - ctx.projMean x‖ ≤
      ((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound) / n) *
          ‖x - replicateVec (ctx.projMean x)‖ ^ 2 +
        (2 * ctx.projQuadConst * α ^ 2 / n) * ‖u‖ ^ 2 + |α| * ‖eucMean u‖ +
        (ctx.secondDerivBound / n) *
          ‖generalPGStep ctx net t α x u -
            replicateVec (ctx.projMean (generalPGStep ctx net t α x u))‖ ^ 2 := by
  let xNext := generalPGStep ctx net t α x u
  have hxNext_mem : ∀ i, xNext i ∈ ctx.manifoldSet := generalPGStep_mem_manifoldSet ctx net t α x u
  have hsplit : ctx.projMean xNext - ctx.projMean x =
      (ctx.projMean xNext - eucMean xNext) + (eucMean xNext - eucMean x) +
        (eucMean x - ctx.projMean x) := by abel
  have h1 := ctx.norm_projMean_sub_eucMean_le hxNext_mem hxNext_inf hxNext_rad
  have h2 := ctx.norm_eucMean_generalPGStep_sub_le net t α hx hu
  change ‖eucMean xNext - eucMean x‖ ≤ _ at h2
  have h3 := ctx.norm_projMean_sub_eucMean_le hx hx_inf hx_rad
  rw [norm_sub_rev] at h3
  have htri : ‖ctx.projMean xNext - ctx.projMean x‖ ≤
      ‖ctx.projMean xNext - eucMean xNext‖ + ‖eucMean xNext - eucMean x‖ +
        ‖eucMean x - ctx.projMean x‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1' : ‖ctx.projMean xNext - eucMean xNext‖ ≤
      (ctx.secondDerivBound / n) * ‖xNext - replicateVec (ctx.projMean xNext)‖ ^ 2 := by
    simpa [div_mul_eq_mul_div] using h1
  have h3' : ‖eucMean x - ctx.projMean x‖ ≤
      (ctx.secondDerivBound / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by
    simpa [div_mul_eq_mul_div] using h3
  dsimp only [xNext] at h1' h2 h3' htri
  have hsum_coeff :
      (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst) / n *
          ‖x - replicateVec (ctx.projMean x)‖ ^ 2 +
        (ctx.secondDerivBound / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 =
      ((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound) / n) *
        ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by ring
  linarith

/-- Consecutive manifold-mean drift estimate (`Lemma \label{lem:diff-avg-x}`,
`\eqref{eq:diff-avg-x}`) for iterates remaining in `ctx.neighborhood`. -/
theorem norm_projMean_generalPGStep_sub_le {n : ℕ} [NeZero n]
    (net : DoublyStochasticNetwork n) (t : ℕ) (α : ℝ)
    {x u : PiLp 2 fun _ : Fin n ↦ V}
    (hx : x ∈ ctx.neighborhood) (hxNext : generalPGStep ctx net t α x u ∈ ctx.neighborhood)
    (hu : ∀ i, u i ∈ (ctx.tangentProj (x i)).range) :
    ‖ctx.projMean (generalPGStep ctx net t α x u) - ctx.projMean x‖ ≤
      ((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound) / n) *
          ‖x - replicateVec (ctx.projMean x)‖ ^ 2 +
        (2 * ctx.projQuadConst * α ^ 2 / n) * ‖u‖ ^ 2 + |α| * ‖eucMean u‖ +
        (ctx.secondDerivBound / n) *
          ‖generalPGStep ctx net t α x u -
            replicateVec (ctx.projMean (generalPGStep ctx net t α x u))‖ ^ 2 := by
  have hx_mem := (ctx.mem_neighborhood_iff.mp hx).1
  have hx_rad := (ctx.mem_neighborhood_iff.mp hx).2
  have hxNext_rad := (ctx.mem_neighborhood_iff.mp hxNext).2
  exact ctx.norm_projMean_generalPGStep_sub_le_of_tube net t α hx_mem
    ((ctx.infDist_eucMean_le_half_γ hx).trans (by linarith [ctx.γ_pos]))
    (fun i ↦ (hx_rad i).trans (by linarith [ctx.γ_pos]))
    ((ctx.infDist_eucMean_le_half_γ hxNext).trans (by linarith [ctx.γ_pos]))
    (fun i ↦ (hxNext_rad i).trans (by linarith [ctx.γ_pos]))
    hu

end ConsensusGradAndDrift

end CompactSubmanifoldContext

end Papers.arxiv_2304_08241
