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

public import Papers.arxiv_2304_08241.SubmanifoldInequalities

/-!
# Decentralized Projected Riemannian Gradient Tracking (DPRGT)

This module formalizes the gradient-tracking invariance, uniform tracker bound, consensus
contraction, and descent inequalities for DPRGT (`Algorithm \label{alg:drgta}`) from Section 5.2
of Kangkang Deng and Jiang Hu, "Decentralized projected Riemannian gradient method for smooth
optimization on compact submanifolds" (`arXiv:2304.08241`), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_08241

open Filter Matrix Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Tracker Mean Invariance and Gradient Tracking Recurrence -/

section TrackerRecurrence

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

omit [FiniteDimensional ℝ V] in
private lemma replicateVec_eucMean_eq_kronIdMap {n : ℕ}
    (y : PiLp 2 fun _ : Fin n ↦ V) :
    replicateVec (eucMean y) = Matrix.kronIdMap (consensusAvgMatrix n) y := by
  ext i
  simp [replicateVec_apply, eucMean_def, Matrix.kronIdMap_apply, consensusAvgMatrix_apply,
    Finset.smul_sum]

omit [FiniteDimensional ℝ V] in
private lemma norm_kronIdMap_consensusProjMatrix_le {n : ℕ} [NeZero n]
    (y : PiLp 2 fun _ : Fin n ↦ V) :
    ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n)) y‖ ≤ ‖y‖ := by
  have h1 : Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n)) y =
      y - replicateVec (eucMean y) := by
    rw [← one_sub_consensusAvgMatrix n, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
      LinearMap.sub_apply, LinearMap.id_apply, replicateVec_eucMean_eq_kronIdMap]
  rw [h1]
  have h0 : replicateVec (n := n) (0 : V) = 0 := by
    ext i
    simp [replicateVec_apply]
  simpa [h0] using CompactSubmanifoldContext.norm_sub_replicateVec_eucMean_le y 0

/-- Exact Euclidean mean invariance `eucMean (dprgtS ... k) = eucMean (prob.gradVec (dprgtX ... k))`
along the DPRGT sequence (`Algorithm \label{alg:drgta}`). -/
theorem eucMean_dprgtS {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    (t : ℕ) (α : ℝ) (x₀ : PiLp 2 fun _ : Fin n ↦ V) (k : ℕ) :
    eucMean (dprgtS prob net t α x₀ k) = eucMean (prob.gradVec (dprgtX prob net t α x₀ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsumW : ∑ i : Fin n,
        Matrix.kronIdMap (net.weights ^ t) (dprgtS prob net t α x₀ k) i =
        ∑ i : Fin n, dprgtS prob net t α x₀ k i := by
      simp only [Matrix.kronIdMap_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul,
        sum_col_of_mem_doublyStochastic (net.weights_pow_mem_doublyStochastic t) j, one_smul]
    rw [dprgtS_succ]
    simp only [eucMean_def, PiLp.add_apply, PiLp.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [hsumW]
    have hih : (n : ℝ)⁻¹ • ∑ i : Fin n, dprgtS prob net t α x₀ k i =
        (n : ℝ)⁻¹ • ∑ i : Fin n, prob.gradVec (dprgtX prob net t α x₀ k) i := by
      simpa [eucMean_def] using ih
    rw [smul_sub, smul_add, hih, add_sub_cancel_left]

/-- Bound on consecutive stacked Riemannian gradient differences `\eqref{eq:diff-g-g}`
(`Lemma \label{lem:diff-s-g}`). -/
theorem dprgt_grad_diff_le {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    (t : ℕ) {α : ℝ} (hα : 0 ≤ α) {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : ∀ i, x₀ i ∈ ctx.manifoldSet) (k : ℕ) :
    ‖prob.gradVec (dprgtX prob net t α x₀ (k + 1)) -
        prob.gradVec (dprgtX prob net t α x₀ k)‖ ≤
      4 * prob.L *
          ‖dprgtX prob net t α x₀ k - replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ +
        2 * prob.L * α * ‖dprgtV prob net t α x₀ k‖ := by
  let x := dprgtX prob net t α x₀ k
  let xNext := dprgtX prob net t α x₀ (k + 1)
  let v := dprgtV prob net t α x₀ k
  have hx : ∀ i, x i ∈ ctx.manifoldSet := dprgtX_mem_manifoldSet prob net t α hx₀ k
  have hxNext : ∀ i, xNext i ∈ ctx.manifoldSet := dprgtX_mem_manifoldSet prob net t α hx₀ (k + 1)
  let z : PiLp 2 fun _ : Fin n ↦ V := Matrix.kronIdMap (net.weights ^ t) x - α • v
  have hxNext_eq : xNext = ctx.projVec z := by
    dsimp only [xNext, z, x, v]
    rw [dprgtX_succ, generalPGStep_def]
  have hproj_le : ‖xNext - z‖ ≤ ‖x - z‖ := by
    have hsq : ‖xNext - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : (xNext - z) i = ctx.proj (z i) - z i := by
        rw [PiLp.sub_apply, hxNext_eq, CompactSubmanifoldContext.projVec_apply]
      have hxi : (x - z) i = x i - z i := rfl
      rw [hi, hxi, norm_sub_rev (ctx.proj (z i)) (z i), norm_sub_rev (x i) (z i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (ctx.norm_sub_proj_le (z i) (hx i)) 2
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hxz_le : ‖x - z‖ ≤ 2 * ‖x - replicateVec (ctx.projMean x)‖ + α * ‖v‖ := by
    have heq : x - z = consensusEgrad net t x + α • v := by
      dsimp only [z]
      rw [consensusEgrad_def, Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.sub_apply,
        LinearMap.id_apply]
      abel
    rw [heq, consensusEgrad_sub_replicate net t x (ctx.projMean x)]
    calc ‖consensusEgrad net t (x - replicateVec (ctx.projMean x)) + α • v‖
        ≤ ‖consensusEgrad net t (x - replicateVec (ctx.projMean x))‖ + ‖α • v‖ :=
          norm_add_le _ _
      _ ≤ 2 * ‖x - replicateVec (ctx.projMean x)‖ + α * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg hα]
          exact add_le_add (norm_consensusEgrad_le net t _) le_rfl
  have hx_diff : ‖xNext - x‖ ≤ 4 * ‖x - replicateVec (ctx.projMean x)‖ + 2 * α * ‖v‖ := by
    have htri : ‖xNext - x‖ ≤ ‖xNext - z‖ + ‖x - z‖ := by
      rw [show xNext - x = (xNext - z) - (x - z) by abel]
      exact norm_sub_le _ _
    linarith
  calc ‖prob.gradVec xNext - prob.gradVec x‖
      ≤ prob.L * ‖xNext - x‖ := prob.norm_gradVec_sub_le hxNext hx
    _ ≤ prob.L * (4 * ‖x - replicateVec (ctx.projMean x)‖ + 2 * α * ‖v‖) :=
        mul_le_mul_of_nonneg_left hx_diff prob.L_nonneg
    _ = 4 * prob.L * ‖x - replicateVec (ctx.projMean x)‖ + 2 * prob.L * α * ‖v‖ := by ring

/-- One-step tracker consensus contraction `\eqref{eq:diff-s-g}`
(`Lemma \label{lem:diff-s-g}`). -/
theorem dprgt_tracker_consensus_rec {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (α : ℝ) (x₀ : PiLp 2 fun _ : Fin n ↦ V) (k : ℕ) :
    ‖dprgtS prob net t α x₀ (k + 1) -
        replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ (k + 1))))‖ ≤
      net.secondLargestSV ^ t *
          ‖dprgtS prob net t α x₀ k -
            replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ k)))‖ +
        ‖prob.gradVec (dprgtX prob net t α x₀ (k + 1)) -
          prob.gradVec (dprgtX prob net t α x₀ k)‖ := by
  let s := dprgtS prob net t α x₀ k
  let sNext := dprgtS prob net t α x₀ (k + 1)
  let Δ := prob.gradVec (dprgtX prob net t α x₀ (k + 1)) -
    prob.gradVec (dprgtX prob net t α x₀ k)
  let J := consensusAvgMatrix n
  let P := Matrix.consensusProjMatrix (Fin n)
  have hJ_s : replicateVec (n := n) (eucMean s) =
      replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ k))) := by
    rw [eucMean_dprgtS]
  have hJ_sNext : replicateVec (n := n) (eucMean sNext) =
      replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ (k + 1)))) := by
    rw [eucMean_dprgtS]
  have hP_eq : P = 1 - J := (one_sub_consensusAvgMatrix n).symm
  have hWt : net.weights ^ t ∈ doublyStochastic ℝ (Fin n) :=
    net.weights_pow_mem_doublyStochastic t
  have hP_W : P * net.weights ^ t = net.weights ^ t - J := by
    rw [hP_eq, sub_mul, one_mul, consensusAvgMatrix_mul_of_mem_doublyStochastic hWt]
  have hsplit : sNext - replicateVec (eucMean sNext) =
      Matrix.kronIdMap (net.weights ^ t - J) (s - replicateVec (eucMean s)) +
        Matrix.kronIdMap P Δ := by
    have hsNext : sNext = Matrix.kronIdMap (net.weights ^ t) s + Δ := by
      dsimp only [sNext, s, Δ]
      rw [dprgtS_succ]
      abel
    have h1 : sNext - replicateVec (eucMean sNext) = Matrix.kronIdMap P sNext := by
      rw [replicateVec_eucMean_eq_kronIdMap, hP_eq, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
        LinearMap.sub_apply, LinearMap.id_apply]
    have h2 : Matrix.kronIdMap P sNext =
        Matrix.kronIdMap (net.weights ^ t - J) s + Matrix.kronIdMap P Δ := by
      rw [hsNext, map_add, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, hP_W]
    have h3 : Matrix.kronIdMap (net.weights ^ t - J) (replicateVec (eucMean s)) = 0 := by
      rw [replicateVec_eucMean_eq_kronIdMap, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
        sub_mul, consensusAvgMatrix_mul_self,
        mul_consensusAvgMatrix_of_mem_doublyStochastic hWt, sub_self, Matrix.kronIdMap_zero,
        LinearMap.zero_apply]
    rw [h1, h2, map_sub (Matrix.kronIdMap (net.weights ^ t - J)) s (replicateVec (eucMean s)),
      h3, sub_zero]
  change ‖sNext - replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ (k + 1))))‖ ≤
    net.secondLargestSV ^ t *
      ‖s - replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ k)))‖ + ‖Δ‖
  rw [← hJ_sNext, ← hJ_s, hsplit]
  calc ‖Matrix.kronIdMap (net.weights ^ t - J) (s - replicateVec (eucMean s)) +
          Matrix.kronIdMap P Δ‖
      ≤ ‖Matrix.kronIdMap (net.weights ^ t - J) (s - replicateVec (eucMean s))‖ +
          ‖Matrix.kronIdMap P Δ‖ := norm_add_le _ _
    _ ≤ net.secondLargestSV ^ t * ‖s - replicateVec (eucMean s)‖ + ‖Δ‖ :=
        add_le_add (net.norm_kronIdMap_weights_pow_sub_le ht _)
          (norm_kronIdMap_consensusProjMatrix_le Δ)

end TrackerRecurrence

/-! ### 2. Uniform Tracker Bound and Neighborhood Invariance -/

section UniformTrackerBound

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

/-- Neighborhood invariance and uniform tracker bound `‖s_{i,k}‖ ≤ 4 * prob.L` for DPRGT under
explicit mixing and step-size bounds (`Lemma \label{lemma:neibohood}`). -/
theorem dprgt_stay_and_tracker_bound_of_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    ∀ k : ℕ, dprgtX prob net t α x₀ k ∈ ctx.neighborhood ∧
      ∀ i : Fin n, ‖dprgtS prob net t α x₀ k i‖ ≤ 4 * prob.L := by
  have hx₀_mem : ∀ i, x₀ i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hx₀).1
  have havg_le : ∀ x : PiLp 2 fun _ : Fin n ↦ V, (∀ i, x i ∈ ctx.manifoldSet) →
      ‖eucMean (prob.gradVec x)‖ ≤ prob.L := by
    intro x hx
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [eucMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, prob.gradVec x i‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.gradVec x i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, prob.L := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hn_pos.le)
          rw [SmoothDecentralizedProblem.gradVec_apply]
          exact (prob.norm_riemGrad_le (hx i)).trans prob.LG_le_L
      _ = prob.L := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa only [dprgtX_zero] using hx₀, fun i ↦ ?_⟩
    rw [dprgtS_zero, SmoothDecentralizedProblem.gradVec_apply]
    have h1 : ‖prob.riemGrad i (x₀ i)‖ ≤ prob.L :=
      (prob.norm_riemGrad_le (hx₀_mem i)).trans prob.LG_le_L
    linarith [prob.L_nonneg]
  | succ k ih =>
    rcases ih with ⟨hxk, hsk⟩
    let x := dprgtX prob net t α x₀ k
    let xNext := dprgtX prob net t α x₀ (k + 1)
    let s := dprgtS prob net t α x₀ k
    let sNext := dprgtS prob net t α x₀ (k + 1)
    let v := dprgtV prob net t α x₀ k
    have hxk_mem : ∀ i, x i ∈ ctx.manifoldSet := dprgtX_mem_manifoldSet prob net t α hx₀_mem k
    have hxNext_mem : ∀ i, xNext i ∈ ctx.manifoldSet :=
      dprgtX_mem_manifoldSet prob net t α hx₀_mem (k + 1)
    have hvk : ∀ i : Fin n, ‖v i‖ ≤ 4 * prob.L := fun i ↦ by
      rw [dprgtV_apply]
      exact (ctx.norm_tangentProj_apply_le (hxk_mem i) (s i)).trans (hsk i)
    have hαB : α * (4 * prob.L) ≤ ctx.γ / 24 := by
      by_cases hL0 : prob.L = 0
      · simp [hL0]; linarith [ctx.γ_pos]
      · have hL_pos : 0 < prob.L := lt_of_le_of_ne prob.L_nonneg (Ne.symm hL0)
        have h96 : 0 < 96 * prob.L := by positivity
        rw [lt_div_iff₀ h96] at hα
        linarith
    have hstay := stay_neighborhood_of_bound ctx net ht hα0 (B := 4 * prob.L) (u := v)
      hxk hvk hαB ht_bound
    have hxNext_nbhd : xNext ∈ ctx.neighborhood := by
      dsimp only [xNext, x, v]
      rw [dprgtX_succ]
      exact hstay.2
    refine ⟨hxNext_nbhd, fun i ↦ ?_⟩
    let gHat := eucMean (prob.gradVec x)
    have hgHat_eq : gHat = (n : ℝ)⁻¹ • ∑ j : Fin n, s j := by
      dsimp only [gHat, s, x]
      rw [← eucMean_dprgtS prob net t α x₀ k, eucMean_def]
    have hsplit : sNext i - gHat =
        (∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) • s j) +
          (prob.riemGrad i (xNext i) - prob.riemGrad i (x i)) := by
      have h1 : sNext i = (∑ j : Fin n, (net.weights ^ t) i j • s j) +
          (prob.riemGrad i (xNext i) - prob.riemGrad i (x i)) := by
        dsimp only [sNext, s, xNext, x]
        rw [dprgtS_succ, PiLp.sub_apply, PiLp.add_apply, Matrix.kronIdMap_apply,
          SmoothDecentralizedProblem.gradVec_apply, SmoothDecentralizedProblem.gradVec_apply]
        abel
      have h2 : (∑ j : Fin n, (net.weights ^ t) i j • s j) - gHat =
          ∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) • s j := by
        rw [hgHat_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_smul]
      rw [h1, ← h2]
      abel
    have h4L_nn : 0 ≤ 4 * prob.L := mul_nonneg (by norm_num) prob.L_nonneg
    have hterm1 : ‖∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) • s j‖ ≤ prob.L := by
      calc ‖∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) • s j‖
          ≤ ∑ j : Fin n, ‖((net.weights ^ t) i j - (n : ℝ)⁻¹) • s j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹| * ‖s j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹| * (4 * prob.L) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hsk j) (abs_nonneg _)
        _ = (∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹|) * (4 * prob.L) := by
            rw [← Finset.sum_mul]
        _ ≤ (Real.sqrt n * net.secondLargestSV ^ t) * (4 * prob.L) :=
            mul_le_mul_of_nonneg_right (net.sum_abs_weights_pow_sub_inv_le ht i) h4L_nn
        _ ≤ (1 / 4 : ℝ) * (4 * prob.L) :=
            mul_le_mul_of_nonneg_right ht_s h4L_nn
        _ = prob.L := by ring
    have hterm2 : ‖prob.riemGrad i (xNext i) - prob.riemGrad i (x i)‖ ≤ 2 * prob.L := by
      calc ‖prob.riemGrad i (xNext i) - prob.riemGrad i (x i)‖
          ≤ ‖prob.riemGrad i (xNext i)‖ + ‖prob.riemGrad i (x i)‖ := norm_sub_le _ _
        _ ≤ prob.L + prob.L :=
            add_le_add ((prob.norm_riemGrad_le (hxNext_mem i)).trans prob.LG_le_L)
              ((prob.norm_riemGrad_le (hxk_mem i)).trans prob.LG_le_L)
        _ = 2 * prob.L := by ring
    have hdiff_le : ‖sNext i - gHat‖ ≤ 3 * prob.L := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    have htri : ‖sNext i‖ ≤ ‖sNext i - gHat‖ + ‖gHat‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (sNext i - gHat) gHat
    have hgHat_le : ‖gHat‖ ≤ prob.L := havg_le x hxk_mem
    linarith

/-- Logarithmic-threshold form of `dprgt_stay_and_tracker_bound_of_bound`
(`Lemma \label{lemma:neibohood}`). -/
theorem dprgt_stay_and_tracker_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    (ht_log :
      max (Real.logb net.secondLargestSV (1 / (4 * Real.sqrt n)))
        (Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))) ≤ (t : ℝ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    ∀ k : ℕ, dprgtX prob net t α x₀ k ∈ ctx.neighborhood ∧
      ∀ i : Fin n, ‖dprgtS prob net t α x₀ k i‖ ≤ 4 * prob.L := by
  have hn_pos : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hc1 : 0 < 1 / (4 * Real.sqrt n) := by positivity
  have hc2 : 0 < ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    div_pos ctx.γ_pos (mul_pos (mul_pos (by norm_num) hn_pos) hdiam)
  have hpow1 : net.secondLargestSV ^ t ≤ 1 / (4 * Real.sqrt n) :=
    net.logb_le_imp_pow_le hσ hc1 ((le_max_left _ _).trans ht_log)
  have hpow2 : net.secondLargestSV ^ t ≤ ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    net.logb_le_imp_pow_le hσ hc2 ((le_max_right _ _).trans ht_log)
  have ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4 := by
    calc Real.sqrt n * net.secondLargestSV ^ t
        ≤ Real.sqrt n * (1 / (4 * Real.sqrt n)) := by gcongr
      _ = 1 / 4 := by field_simp [hn_pos.ne']
  have ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24 := by
    calc Real.sqrt n * net.secondLargestSV ^ t * ctx.diam
        ≤ Real.sqrt n * (ctx.γ / (24 * Real.sqrt n * ctx.diam)) * ctx.diam := by gcongr
      _ = ctx.γ / 24 := by field_simp [hn_pos.ne', hdiam.ne']
  exact dprgt_stay_and_tracker_bound_of_bound prob net ht ht_bound ht_s hα0 hα hx₀

/-- Euclidean `PiLp 2` norm bound `‖dprgtV ... k‖ ≤ ‖dprgtS ... k‖ ≤ 4 * Real.sqrt n * prob.L`. -/
theorem norm_dprgtV_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) (k : ℕ) :
    ‖dprgtV prob net t α x₀ k‖ ≤ ‖dprgtS prob net t α x₀ k‖ ∧
      ‖dprgtS prob net t α x₀ k‖ ≤ 4 * Real.sqrt n * prob.L := by
  have hx₀_mem : ∀ i, x₀ i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hx₀).1
  have hxk_mem : ∀ i, dprgtX prob net t α x₀ k i ∈ ctx.manifoldSet :=
    dprgtX_mem_manifoldSet prob net t α hx₀_mem k
  have hsk : ∀ i : Fin n, ‖dprgtS prob net t α x₀ k i‖ ≤ 4 * prob.L :=
    (dprgt_stay_and_tracker_bound_of_bound prob net ht ht_bound ht_s hα0 hα hx₀ k).2
  have hvs : ‖dprgtV prob net t α x₀ k‖ ≤ ‖dprgtS prob net t α x₀ k‖ := by
    have hsq : ‖dprgtV prob net t α x₀ k‖ ^ 2 ≤ ‖dprgtS prob net t α x₀ k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [dprgtV_apply]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (ctx.norm_tangentProj_apply_le (hxk_mem i) _) 2
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hs_norm : ‖dprgtS prob net t α x₀ k‖ ≤ 4 * Real.sqrt n * prob.L := by
    have hsq : ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤ (4 * Real.sqrt n * prob.L) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, ‖dprgtS prob net t α x₀ k i‖ ^ 2
          ≤ ∑ _ : Fin n, (4 * prob.L) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hsk i) 2
        _ = (n : ℝ) * (4 * prob.L) ^ 2 := by simp
        _ = 4 ^ 2 * (n : ℝ) * prob.L ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg n))
      prob.L_nonneg)
  exact ⟨hvs, hs_norm⟩

end UniformTrackerBound

/-! ### 3. DPRGT Consensus Recurrence and Bounded Consensus Error -/

section ConsensusError

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I 3 M] [CompactSpace M]
  [Nonempty M] in
private lemma two_mul_sv_pow_lt_one {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4) :
    2 * net.secondLargestSV ^ t < 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast net.two_le_card
  have hsqrt : (1 : ℝ) < Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hpow_nn : 0 ≤ net.secondLargestSV ^ t := pow_nonneg net.secondLargestSV_nonneg t
  nlinarith

/-- One-step DPRGT consensus contraction `\eqref{eq:dgta:consensus}`
(`Lemma \label{lemma:dpgta:consensus}`). -/
theorem dprgt_consensus_rec
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) (k : ℕ) :
    ‖dprgtX prob net t α x₀ (k + 1) -
        replicateVec (ctx.projMean (dprgtX prob net t α x₀ (k + 1)))‖ ≤
      2 * net.secondLargestSV ^ t *
          ‖dprgtX prob net t α x₀ k - replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ +
        2 * α * ‖dprgtV prob net t α x₀ k‖ := by
  have hx₀_mem : ∀ i, x₀ i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hx₀).1
  have hinv := dprgt_stay_and_tracker_bound_of_bound prob net ht ht_bound ht_s hα0 hα hx₀ k
  have hxk_mem : ∀ i, dprgtX prob net t α x₀ k i ∈ ctx.manifoldSet :=
    dprgtX_mem_manifoldSet prob net t α hx₀_mem k
  have hvk : ∀ i : Fin n, ‖dprgtV prob net t α x₀ k i‖ ≤ 4 * prob.L := fun i ↦ by
    rw [dprgtV_apply]
    exact (ctx.norm_tangentProj_apply_le (hxk_mem i) _).trans (hinv.2 i)
  have hαB : α * (4 * prob.L) ≤ ctx.γ / 24 := by
    by_cases hL0 : prob.L = 0
    · simp [hL0]; linarith [ctx.γ_pos]
    · have hL_pos : 0 < prob.L := lt_of_le_of_ne prob.L_nonneg (Ne.symm hL0)
      have h96 : 0 < 96 * prob.L := by positivity
      rw [lt_div_iff₀ h96] at hα
      linarith
  have htube := (stay_neighborhood_of_bound ctx net ht hα0 (B := 4 * prob.L)
    (u := dprgtV prob net t α x₀ k) hinv.1 hvk hαB ht_bound).1
  rw [dprgtX_succ]
  have hstep := norm_generalPGStep_sub_projMean_le ctx net ht hinv.1 htube
  simpa only [abs_of_nonneg hα0] using hstep

/-- Closed-form unconditional DPRGT consensus bound for arbitrary `x₀ ∈ ctx.neighborhood`
(`Lemma \label{lemma:dpgta:consensus}`). -/
theorem dprgt_consensus_decay
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) (k : ℕ) :
    (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
      2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) *
          ((n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2) +
        (128 / (1 - 2 * net.secondLargestSV ^ t) ^ 2) * prob.L ^ 2 * α ^ 2 := by
  let ρ : ℝ := 2 * net.secondLargestSV ^ t
  let B : ℝ := 8 * Real.sqrt n * prob.L * α
  have hρ0 : 0 ≤ ρ := mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
  have hρ1 : ρ < 1 := two_mul_sv_pow_lt_one net ht_s
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg n)) prob.L_nonneg) hα0
  let a : ℕ → ℝ := fun j ↦
    ‖dprgtX prob net t α x₀ j - replicateVec (ctx.projMean (dprgtX prob net t α x₀ j))‖
  have hrec : ∀ j, a (j + 1) ≤ ρ * a j + B := fun j ↦ by
    have hr := dprgt_consensus_rec prob net ht ht_bound ht_s hα0 hα hx₀ j
    have hv := norm_dprgtV_le prob net ht ht_bound ht_s hα0 hα hx₀ j
    have h2v : 2 * α * ‖dprgtV prob net t α x₀ j‖ ≤ B := by
      dsimp only [B]
      calc 2 * α * ‖dprgtV prob net t α x₀ j‖
          ≤ 2 * α * (4 * Real.sqrt n * prob.L) :=
            mul_le_mul_of_nonneg_left (hv.1.trans hv.2) (by linarith)
        _ = 8 * Real.sqrt n * prob.L * α := by ring
    exact hr.trans (add_le_add le_rfl h2v)
  have hlin := linear_rec_bound_const hρ0 hρ1 hB0 hrec k
  have ha_nn : 0 ≤ a k := norm_nonneg _
  have hrhs1_nn : 0 ≤ ρ ^ k * a 0 := mul_nonneg (pow_nonneg hρ0 k) (norm_nonneg _)
  have hrhs2_nn : 0 ≤ B / (1 - ρ) := div_nonneg hB0 (sub_pos.mpr hρ1).le
  have hsq1 : a k ^ 2 ≤ (ρ ^ k * a 0 + B / (1 - ρ)) ^ 2 := pow_le_pow_left₀ ha_nn hlin 2
  have hsq2 : (ρ ^ k * a 0 + B / (1 - ρ)) ^ 2 ≤
      2 * (ρ ^ k * a 0) ^ 2 + 2 * (B / (1 - ρ)) ^ 2 := by
    nlinarith [sq_nonneg (ρ ^ k * a 0 - B / (1 - ρ))]
  have h1 : (ρ ^ k * a 0) ^ 2 = ρ ^ (2 * k) * a 0 ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
  have h2 : (B / (1 - ρ)) ^ 2 = B ^ 2 / (1 - ρ) ^ 2 := div_pow _ _ 2
  have hsq : a k ^ 2 ≤ 2 * ρ ^ (2 * k) * a 0 ^ 2 + 2 * B ^ 2 / (1 - ρ) ^ 2 := by
    calc a k ^ 2 ≤ 2 * (ρ ^ k * a 0) ^ 2 + 2 * (B / (1 - ρ)) ^ 2 := hsq1.trans hsq2
      _ = 2 * ρ ^ (2 * k) * a 0 ^ 2 + 2 * B ^ 2 / (1 - ρ) ^ 2 := by rw [h1, h2]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hdiv := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hn_pos.le)
  have hBsq : (n : ℝ)⁻¹ * (2 * B ^ 2 / (1 - ρ) ^ 2) =
      (128 / (1 - ρ) ^ 2) * prob.L ^ 2 * α ^ 2 := by
    dsimp only [B]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hn_pos.ne']
    ring
  have ha0 : a 0 = ‖x₀ - replicateVec (ctx.projMean x₀)‖ := by simp [a]
  calc (n : ℝ)⁻¹ * a k ^ 2
      ≤ (n : ℝ)⁻¹ * (2 * ρ ^ (2 * k) * a 0 ^ 2 + 2 * B ^ 2 / (1 - ρ) ^ 2) := hdiv
    _ = 2 * ρ ^ (2 * k) * ((n : ℝ)⁻¹ * a 0 ^ 2) +
          (128 / (1 - ρ) ^ 2) * prob.L ^ 2 * α ^ 2 := by
        rw [mul_add, hBsq]; ring
    _ = 2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) *
          ((n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2) +
        (128 / (1 - 2 * net.secondLargestSV ^ t) ^ 2) * prob.L ^ 2 * α ^ 2 := by
        rw [ha0]

/-- Consensus-initialized `D = 128 / (1 - 2 * σ₂^t)^2` consensus bound (`x₀ = replicateVec z`,
`Lemma \label{lemma:dpgta:consensus}`). -/
theorem dprgt_consensus_const_of_consensus
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < ctx.γ / (96 * prob.L))
    {z : V} (hz : z ∈ ctx.manifoldSet) (k : ℕ) :
    (n : ℝ)⁻¹ * ‖dprgtX prob net t α (replicateVec z) k -
        replicateVec (ctx.projMean (dprgtX prob net t α (replicateVec z) k))‖ ^ 2 ≤
      (128 / (1 - 2 * net.secondLargestSV ^ t) ^ 2) * prob.L ^ 2 * α ^ 2 := by
  have hx₀ : replicateVec (n := n) z ∈ ctx.neighborhood := ctx.mem_neighborhood_replicate hz
  have hdec := dprgt_consensus_decay prob net ht ht_bound ht_s hα0 hα hx₀ k
  have h0 : replicateVec (n := n) z - replicateVec (ctx.projMean (replicateVec (n :=
    n) z)) = 0 := by
    rw [ctx.projMean_replicate hz, sub_self]
  rw [h0] at hdec
  simpa using hdec

/-- Existential consensus-error bound `(n : ℝ)⁻¹ * ‖x_k - xBar_k‖^2 ≤ D * L^2 * α^2` for any
fixed `α > 0` and any `x₀ ∈ ctx.neighborhood` (`Lemma \label{lemma:dpgta:consensus}`). -/
theorem dprgt_consensus_exists_const
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ,
      (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
          replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
        D * prob.L ^ 2 * α ^ 2 := by
  let ρ : ℝ := 2 * net.secondLargestSV ^ t
  have hρ0 : 0 ≤ ρ := mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
  have hρ1 : ρ < 1 := two_mul_sv_pow_lt_one net ht_s
  let D₀ : ℝ := 128 / (1 - ρ) ^ 2
  have hD₀_pos : 0 < D₀ := div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hρ1))
  let c₀ : ℝ := (n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2
  let D : ℝ := 2 * c₀ / (prob.L ^ 2 * α ^ 2) + D₀
  have hD_pos : 0 < D := by
    have hc₀_nn : 0 ≤ c₀ := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sq_nonneg _)
    have hden_pos : 0 < prob.L ^ 2 * α ^ 2 := mul_pos (sq_pos_of_pos hL) (sq_pos_of_pos hα_pos)
    exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg zero_le_two hc₀_nn) hden_pos.le) hD₀_pos
  refine ⟨D, hD_pos, fun k ↦ ?_⟩
  have hdec := dprgt_consensus_decay prob net ht ht_bound ht_s hα_pos.le hα hx₀ k
  have hpow_le : ρ ^ (2 * k) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sq_nonneg _)
  have h1 : 2 * ρ ^ (2 * k) * c₀ ≤ 2 * c₀ := by
    calc 2 * ρ ^ (2 * k) * c₀ ≤ 2 * 1 * c₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le zero_le_two) hc₀_nn
      _ = 2 * c₀ := by ring
  have hden_ne : prob.L ^ 2 * α ^ 2 ≠ 0 :=
    (mul_pos (sq_pos_of_pos hL) (sq_pos_of_pos hα_pos)).ne'
  have h2 : 2 * c₀ + D₀ * prob.L ^ 2 * α ^ 2 = D * prob.L ^ 2 * α ^ 2 := by
    dsimp only [D]
    field_simp [hden_ne]
  have hdec' : (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
      replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
      2 * ρ ^ (2 * k) * c₀ + D₀ * prob.L ^ 2 * α ^ 2 := hdec
  linarith

end ConsensusError

end Papers.arxiv_2304_08241


