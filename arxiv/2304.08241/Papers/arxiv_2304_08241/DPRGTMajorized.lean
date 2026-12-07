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

public import Papers.arxiv_2304_08241.DPRGT

/-!
# Majorized One-Step Descent Inequalities for DPRGT

This module formalizes the majorized descent inequality (`Lemma \label{lemma:dgta:majorized}`)
and its direct unconditional variant for DPRGT (`Algorithm \label{alg:drgta}`) from Section 5.2
of Kangkang Deng and Jiang Hu, "Decentralized projected Riemannian gradient method for smooth
optimization on compact submanifolds" (`arXiv:2304.08241`), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_08241

open Filter Matrix Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

section MajorizedDescent

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

/-! ### 1. Majorized Descent Constants (`Lemma \label{lemma:dgta:majorized}`) -/

/-- Constant `\mathcal{C}_1` from `Lemma \label{lemma:dgta:majorized}`. -/
noncomputable def dprgtC1 (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (α : ℝ) : ℝ :=
  (2 * ctx.projQuadConst + 3) * prob.L +
    192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 + 3 * prob.L

theorem dprgtC1_def (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (α : ℝ) :
    dprgtC1 ctx prob α = (2 * ctx.projQuadConst + 3) * prob.L +
      192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 + 3 * prob.L := by
  rw [dprgtC1]

theorem dprgtC1_nonneg (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (α : ℝ) :
    0 ≤ dprgtC1 ctx prob α := by
  rw [dprgtC1_def]
  have hQ := ctx.projQuadConst_nonneg
  have hL := prob.L_nonneg
  positivity

/-- Constant `\mathcal{C}_2` from `Lemma \label{lemma:dgta:majorized}`. -/
noncomputable def dprgtC2 (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (n' : ℕ) (D α : ℝ) : ℝ :=
  4 * prob.L * ctx.projQuadConst + 4 * prob.L + ctx.secondDerivBound ^ 2 * D * prob.L +
    4 * D * prob.L ^ 3 *
      (8 * ctx.projQuadConst + Real.sqrt n' * ctx.tangentLipConst + ctx.secondDerivBound) ^ 2 *
      α ^ 2

theorem dprgtC2_def (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (n' : ℕ) (D α : ℝ) :
    dprgtC2 ctx prob n' D α =
      4 * prob.L * ctx.projQuadConst + 4 * prob.L + ctx.secondDerivBound ^ 2 * D * prob.L +
        4 * D * prob.L ^ 3 *
          (8 * ctx.projQuadConst + Real.sqrt n' * ctx.tangentLipConst +
            ctx.secondDerivBound) ^ 2 * α ^ 2 := by
  rw [dprgtC2]

theorem dprgtC2_nonneg (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (n' : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (α : ℝ) : 0 ≤ dprgtC2 ctx prob n' D α := by
  rw [dprgtC2_def]
  have hQ := ctx.projQuadConst_nonneg
  have hL := prob.L_nonneg
  have hM := ctx.secondDerivBound_nonneg
  positivity

/-- Constant `\mathcal{C}_3` from `Lemma \label{lemma:dgta:majorized}`. -/
noncomputable def dprgtC3 (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (D α : ℝ) : ℝ :=
  ctx.secondDerivBound ^ 2 * D * prob.L + 4 * D * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2

theorem dprgtC3_def (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (D α : ℝ) :
    dprgtC3 ctx prob D α =
      ctx.secondDerivBound ^ 2 * D * prob.L +
        4 * D * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2 := by
  rw [dprgtC3]

theorem dprgtC3_nonneg (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) {D : ℝ} (hD : 0 ≤ D)
    (α : ℝ) : 0 ≤ dprgtC3 ctx prob D α := by
  rw [dprgtC3_def]
  have hL := prob.L_nonneg
  have hM := ctx.secondDerivBound_nonneg
  positivity

/-! ### 2. Modular One-Step Inner-Product and Drift Bounds -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma am_gm_half {c d a b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c * d = 1 / 4) :
    a * b ≤ c * a ^ 2 + d * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt c * a - Real.sqrt d * b) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt c * Real.sqrt d = 1 / 2 := by
    rw [← Real.sqrt_mul hc, hcd, show (1 / 4 : ℝ) =
      (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 0 ≤ c * a ^ 2 - 2 * (Real.sqrt c * Real.sqrt d) * (a * b) + d * b ^ 2 := by
    nlinarith [Real.mul_self_sqrt hc, Real.mul_self_sqrt hd]
  rw [hprod] at h1
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma sq_sum_four_le (t1 t2 t3 t4 : ℝ) :
    (t1 + t2 + t3 + t4) ^ 2 ≤ 4 * t1 ^ 2 + 4 * t2 ^ 2 + 4 * t3 ^ 2 + 4 * t4 ^ 2 := by
  have h12 : (t1 + t2 + t3 + t4) ^ 2 ≤ 2 * (t1 + t2) ^ 2 + 2 * (t3 + t4) ^ 2 := by
    nlinarith [sq_nonneg ((t1 + t2) - (t3 + t4))]
  have h1 : (t1 + t2) ^ 2 ≤ 2 * t1 ^ 2 + 2 * t2 ^ 2 := by nlinarith [sq_nonneg (t1 - t2)]
  have h2 : (t3 + t4) ^ 2 ≤ 2 * t3 ^ 2 + 2 * t4 ^ 2 := by nlinarith [sq_nonneg (t3 - t4)]
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I 3 M] [CompactSpace M]
  [Nonempty M] in
private lemma replicateVec_eucMean_eq_kronIdMap' {n : ℕ}
    (y : PiLp 2 fun _ : Fin n ↦ V) :
    replicateVec (eucMean y) = Matrix.kronIdMap (consensusAvgMatrix n) y := by
  ext i
  simp [replicateVec_apply, eucMean_def, Matrix.kronIdMap_apply, consensusAvgMatrix_apply,
    Finset.smul_sum]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I 3 M] [CompactSpace M]
  [Nonempty M] in
private lemma norm_consensusEgrad_le_one_add_sv {n : ℕ} [NeZero n]
    (net : DoublyStochasticNetwork n) {t : ℕ} (ht : 1 ≤ t)
    (x : PiLp 2 fun _ : Fin n ↦ V) (z : V) :
    ‖consensusEgrad net t x‖ ≤ (1 + net.secondLargestSV ^ t) * ‖x - replicateVec z‖ := by
  let x' : PiLp 2 fun _ : Fin n ↦ V := x - replicateVec (eucMean x)
  have hceq : consensusEgrad net t x =
      x' - Matrix.kronIdMap (net.weights ^ t - consensusAvgMatrix n) x' := by
    rw [consensusEgrad_sub_replicate net t x (eucMean x), consensusEgrad_def]
    have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) - net.weights ^ t =
        (1 - consensusAvgMatrix n) - (net.weights ^ t - consensusAvgMatrix n) := by
      abel
    rw [hmat, Matrix.kronIdMap_sub, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
      LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply]
    have hj : Matrix.kronIdMap (consensusAvgMatrix n) x' = 0 := by
      rw [← replicateVec_eucMean_eq_kronIdMap']
      have h0 : eucMean x' = 0 := by
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        simp [x', eucMean_def, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul]
      rw [h0]
      ext i
      simp [replicateVec_apply]
    rw [hj, sub_zero]
  have h1 : ‖consensusEgrad net t x‖ ≤ (1 + net.secondLargestSV ^ t) * ‖x'‖ := by
    rw [hceq]
    calc ‖x' - Matrix.kronIdMap (net.weights ^ t - consensusAvgMatrix n) x'‖
        ≤ ‖x'‖ + ‖Matrix.kronIdMap (net.weights ^ t - consensusAvgMatrix n) x'‖ :=
          norm_sub_le _ _
      _ ≤ ‖x'‖ + net.secondLargestSV ^ t * ‖x'‖ :=
          add_le_add le_rfl (net.norm_kronIdMap_weights_pow_sub_le ht x')
      _ = (1 + net.secondLargestSV ^ t) * ‖x'‖ := by ring
  have hx' : ‖x'‖ ≤ ‖x - replicateVec z‖ :=
    CompactSubmanifoldContext.norm_sub_replicateVec_eucMean_le x z
  have hpos : 0 ≤ 1 + net.secondLargestSV ^ t :=
    add_nonneg zero_le_one (pow_nonneg net.secondLargestSV_nonneg t)
  exact h1.trans (mul_le_mul_of_nonneg_left hx' hpos)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I 3 M] [CompactSpace M]
  [Nonempty M] in
private lemma norm_consensusEgrad_sq_le_25_16 {n : ℕ} [NeZero n]
    (net : DoublyStochasticNetwork n) {t : ℕ} (ht : 1 ≤ t)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    (x : PiLp 2 fun _ : Fin n ↦ V) (z : V) :
    ‖consensusEgrad net t x‖ ^ 2 ≤ (25 / 16 : ℝ) * ‖x - replicateVec z‖ ^ 2 := by
  have h1 := norm_consensusEgrad_le_one_add_sv net ht x z
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast net.two_le_card
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hpow_le : net.secondLargestSV ^ t ≤ 1 / 4 := by
    nlinarith [pow_nonneg net.secondLargestSV_nonneg t]
  have h2 : ‖consensusEgrad net t x‖ ≤ (5 / 4 : ℝ) * ‖x - replicateVec z‖ :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith [show ((5 / 4 : ℝ) * ‖x - replicateVec z‖) ^ 2 =
    (25 / 16 : ℝ) * ‖x - replicateVec z‖ ^ 2 by ring]

private lemma norm_gHat_le {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n)
    {x : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet) :
    ‖eucMean (prob.gradVec x)‖ ≤ prob.L := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [eucMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, prob.gradVec x i‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.gradVec x i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, prob.L := by
        gcongr with i _
        rw [SmoothDecentralizedProblem.gradVec_apply]
        exact (prob.norm_riemGrad_le (hx i)).trans prob.LG_le_L
    _ = prob.L := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma norm_gHat_sq_le_avg_s {n : ℕ} [NeZero n]
    {s : PiLp 2 fun _ : Fin n ↦ V} {gHat : V} (hs : eucMean s = gHat) :
    ‖gHat‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖s‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h0 := CompactSubmanifoldContext.norm_sub_replicateVec_sq s 0
  have hrep0 : replicateVec (n := n) (0 : V) = 0 := by ext i; simp [replicateVec_apply]
  rw [hrep0, sub_zero, hs, sub_zero] at h0
  have h1 : (n : ℝ) * ‖gHat‖ ^ 2 ≤ ‖s‖ ^ 2 := by linarith [sq_nonneg ‖s - replicateVec gHat‖]
  have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
  calc ‖gHat‖ ^ 2 = (n : ℝ)⁻¹ * ((n : ℝ) * ‖gHat‖ ^ 2) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ‖s‖ ^ 2 := hm

private lemma norm_avgRiemGrad_sub_gHat_sq_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n)
    {x : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet) :
    ‖prob.avgRiemGrad (ctx.projMean x) - eucMean (prob.gradVec x)‖ ^ 2 ≤
      (prob.L ^ 2 / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn : (n : ℝ) ≠ 0 := hn_pos.ne'
  let xBar := ctx.projMean x
  let gHat := eucMean (prob.gradVec x)
  have hxBar_mem : xBar ∈ ctx.manifoldSet := ctx.projMean_mem_manifoldSet x
  have hdiff_eq : prob.avgRiemGrad xBar - gHat =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i)) := by
    rw [prob.avgRiemGrad_eq_avg, show gHat = (n : ℝ)⁻¹ • ∑ i : Fin n, prob.riemGrad i (x i) by
      simp [gHat, eucMean_def, SmoothDecentralizedProblem.gradVec_apply]]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm : ‖prob.avgRiemGrad xBar - gHat‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, prob.L * ‖xBar - x i‖ := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i))‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, prob.L * ‖xBar - x i‖ := by
          gcongr with i _; exact prob.norm_riemGrad_sub_le_L hxBar_mem (hx i)
  have hcs : ((n : ℝ)⁻¹ * ∑ i : Fin n, prob.L * ‖xBar - x i‖) ^ 2 ≤
      (prob.L ^ 2 / n) * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := by
    have hsum_eq : ∑ i : Fin n, prob.L * ‖xBar - x i‖ = prob.L * ∑ i : Fin n, ‖x i - xBar‖ := by
      rw [← Finset.mul_sum]
      exact congrArg (prob.L * ·) (Finset.sum_congr rfl fun i _ ↦ norm_sub_rev _ _)
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i - xBar‖)
    have hcs1 : (∑ i : Fin n, ‖x i - xBar‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := by
      simpa using hcs0
    rw [hsum_eq, mul_pow, mul_pow]
    have hm := mul_le_mul_of_nonneg_left hcs1
      (mul_nonneg (sq_nonneg ((n : ℝ)⁻¹)) (sq_nonneg prob.L))
    calc (n : ℝ)⁻¹ ^ 2 * (prob.L ^ 2 * (∑ i : Fin n, ‖x i - xBar‖) ^ 2)
        ≤ (n : ℝ)⁻¹ ^ 2 * (prob.L ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖x i - xBar‖ ^ 2)) := by
          linarith
      _ = (prob.L ^ 2 / n) * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := by field_simp [hn]
  have hnorm_sq : ‖x - replicateVec xBar‖ ^ 2 = ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [PiLp.sub_apply, replicateVec_apply]
  rw [hnorm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

private lemma sum_norm_normalProj_eucMean_gradVec_sq_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n)
    {x : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) (eucMean (prob.gradVec x))‖ ^ 2 ≤
      4 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn : (n : ℝ) ≠ 0 := hn_pos.ne'
  let xBar := ctx.projMean x
  have hpair : ∀ i j : Fin n,
      ‖ctx.normalProj (x i) (prob.riemGrad j (x j))‖ ≤
        prob.L * (‖x i - xBar‖ + ‖x j - xBar‖) := fun i j ↦ by
    have h0 : ctx.normalProj (x j) (prob.riemGrad j (x j)) = 0 := by
      rw [prob.riemGrad_def]; exact ctx.normalProj_tangentProj (hx j) _
    have heq : ctx.normalProj (x i) (prob.riemGrad j (x j)) =
        -(ctx.tangentProj (x i) - ctx.tangentProj (x j)) (prob.riemGrad j (x j)) := by
      rw [← sub_zero (ctx.normalProj (x i) (prob.riemGrad j (x j))), ← h0,
        ctx.normalProj_apply, ctx.normalProj_apply]
      simp only [sub_apply]; abel
    rw [heq, norm_neg]
    calc ‖(ctx.tangentProj (x i) - ctx.tangentProj (x j)) (prob.riemGrad j (x j))‖
        ≤ ‖ctx.tangentProj (x i) - ctx.tangentProj (x j)‖ * ‖prob.riemGrad j (x j)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ctx.projLipConst * ‖x i - x j‖) * prob.LG :=
          mul_le_mul (ctx.norm_tangentProj_sub_le (hx i) (hx j))
            (prob.norm_riemGrad_le (hx j)) (norm_nonneg _)
            (mul_nonneg ctx.projLipConst_nonneg (norm_nonneg _))
      _ = (prob.LG * ctx.projLipConst) * ‖x i - x j‖ := by ring
      _ ≤ prob.L * ‖x i - x j‖ :=
          mul_le_mul_of_nonneg_right
            (by linarith [prob.Lf_nonneg, prob.riemLip_le_L]) (norm_nonneg _)
      _ ≤ prob.L * (‖x i - xBar‖ + ‖x j - xBar‖) := by
          refine mul_le_mul_of_nonneg_left ?_ prob.L_nonneg
          rw [show x i - x j = (x i - xBar) - (x j - xBar) by abel]
          exact norm_sub_le _ _
  have hsingle : ∀ i : Fin n,
      ‖ctx.normalProj (x i) (eucMean (prob.gradVec x))‖ ^ 2 ≤
        2 * prob.L ^ 2 * ‖x i - xBar‖ ^ 2 +
          2 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖ ^ 2) := fun i ↦ by
    have hmean : ctx.normalProj (x i) (eucMean (prob.gradVec x)) =
        (n : ℝ)⁻¹ • ∑ j : Fin n, ctx.normalProj (x i) (prob.riemGrad j (x j)) := by
      rw [eucMean_def, map_smul, map_sum]; congr 2; ext j
      rw [SmoothDecentralizedProblem.gradVec_apply]
    have hnorm : ‖ctx.normalProj (x i) (eucMean (prob.gradVec x))‖ ≤
        prob.L * ‖x i - xBar‖ + prob.L * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖) := by
      rw [hmean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, ctx.normalProj (x i) (prob.riemGrad j (x j))‖
          ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖ctx.normalProj (x i) (prob.riemGrad j (x j))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, prob.L * (‖x i - xBar‖ + ‖x j - xBar‖) := by
            gcongr with j _; exact hpair i j
        _ = prob.L * ‖x i - xBar‖ + prob.L * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            field_simp [hn]
    have havg_sq : ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖x j - xBar‖)
      have hcs' : (∑ j : Fin n, ‖x j - xBar‖) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖x j - xBar‖ ^ 2 := by
        simpa using hcs
      rw [mul_pow]
      have hdiv := mul_le_mul_of_nonneg_left hcs' (sq_nonneg ((n : ℝ)⁻¹))
      calc (n : ℝ)⁻¹ ^ 2 * (∑ j : Fin n, ‖x j - xBar‖) ^ 2
          ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ j : Fin n, ‖x j - xBar‖ ^ 2) := hdiv
        _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖ ^ 2 := by field_simp [hn]
    have hsq1 : ‖ctx.normalProj (x i) (eucMean (prob.gradVec x))‖ ^ 2 ≤
        (prob.L * ‖x i - xBar‖ + prob.L * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsq2 : (prob.L * ‖x i - xBar‖ + prob.L * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖)) ^ 2 ≤
        2 * (prob.L * ‖x i - xBar‖) ^ 2 +
          2 * (prob.L * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖)) ^ 2 := by
      nlinarith [sq_nonneg (prob.L * ‖x i - xBar‖ -
        prob.L * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖))]
    have hsq3 : 2 * (prob.L * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖)) ^ 2 ≤
        2 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖ ^ 2) := by
      rw [mul_pow]
      have hm := mul_le_mul_of_nonneg_left havg_sq (mul_nonneg zero_le_two (sq_nonneg prob.L))
      linarith
    linarith [show 2 * (prob.L * ‖x i - xBar‖) ^ 2 = 2 * prob.L ^ 2 * ‖x i - xBar‖ ^ 2 by ring]
  have hsum : ∑ i : Fin n, ‖ctx.normalProj (x i) (eucMean (prob.gradVec x))‖ ^ 2 ≤
      4 * prob.L ^ 2 * ∑ j : Fin n, ‖x j - xBar‖ ^ 2 := by
    calc ∑ i : Fin n, ‖ctx.normalProj (x i) (eucMean (prob.gradVec x))‖ ^ 2
        ≤ ∑ i : Fin n, (2 * prob.L ^ 2 * ‖x i - xBar‖ ^ 2 +
            2 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hsingle i
      _ = 2 * prob.L ^ 2 * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 +
            (n : ℝ) * (2 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j - xBar‖ ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ = 4 * prob.L ^ 2 * ∑ j : Fin n, ‖x j - xBar‖ ^ 2 := by field_simp [hn]; ring
  have hnorm_sq : ‖x - replicateVec xBar‖ ^ 2 = ∑ j : Fin n, ‖x j - xBar‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [PiLp.sub_apply, replicateVec_apply]
  rw [hnorm_sq]
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)]

private lemma avg_normal_sv_inner_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (hL_pos : 0 < prob.L)
    {α : ℝ} (hα_pos : 0 < α) {x s v : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet) (hv : ∀ i, v i = ctx.tangentProj (x i) (s i)) :
    let gHat := eucMean (prob.gradVec x)
    ⟪gHat, (n : ℝ)⁻¹ • ∑ i : Fin n, α • (s i - v i)⟫ ≤
      (prob.L / 2) * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) +
        (2 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by
  intro gHat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnorm_sum := sum_norm_normalProj_eucMean_gradVec_sq_le prob hx
  change (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) gHat‖ ^ 2 ≤ _ at hnorm_sum
  have hterm_eq : ⟪gHat, (n : ℝ)⁻¹ • ∑ i : Fin n, α • (s i - v i)⟫ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪ctx.normalProj (x i) gHat, α • ctx.normalProj (x i) (s i)⟫ := by
    have hsv : ∀ i : Fin n, s i - v i = ctx.normalProj (x i) (s i) := fun i ↦ by
      rw [hv i, ctx.normalProj_apply]
    have horth : ∀ i : Fin n,
        ⟪gHat, ctx.normalProj (x i) (s i)⟫ =
          ⟪ctx.normalProj (x i) gHat, ctx.normalProj (x i) (s i)⟫ := fun i ↦ by
      have hgt : gHat = ctx.tangentProj (x i) gHat + ctx.normalProj (x i) gHat := by
        rw [ctx.normalProj_apply]; abel
      have h0 : ⟪ctx.tangentProj (x i) gHat, ctx.normalProj (x i) (s i)⟫ = 0 := by
        rw [real_inner_comm, ctx.normalProj_apply]
        exact ctx.inner_tangentProj_normal (hx i) (s i) ⟨gHat, rfl⟩
      conv_lhs => rw [hgt, inner_add_left, h0, zero_add]
    simp only [hsv, real_inner_smul_right, inner_sum]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [horth i]
  have hcs_i : ∀ i : Fin n,
      ⟪ctx.normalProj (x i) gHat, α • ctx.normalProj (x i) (s i)⟫ ≤
        (8 * prob.L)⁻¹ * ‖ctx.normalProj (x i) gHat‖ ^ 2 +
          (2 * prob.L) * α ^ 2 * ‖s i‖ ^ 2 := fun i ↦ by
    have h1 : ⟪ctx.normalProj (x i) gHat, α • ctx.normalProj (x i) (s i)⟫ ≤
        ‖ctx.normalProj (x i) gHat‖ * (α * ‖s i‖) := by
      have hcs := real_inner_le_norm (ctx.normalProj (x i) gHat) (α • ctx.normalProj (x i) (s i))
      have hn1 : ‖α • ctx.normalProj (x i) (s i)‖ ≤ α * ‖s i‖ := by
        rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
        exact mul_le_mul_of_nonneg_left (ctx.norm_normalProj_apply_le (hx i) (s i)) hα_pos.le
      exact hcs.trans (mul_le_mul_of_nonneg_left hn1 (norm_nonneg _))
    have ham := am_gm_half (c := (8 * prob.L)⁻¹) (d := 2 * prob.L)
      (a := ‖ctx.normalProj (x i) gHat‖) (b := α * ‖s i‖)
      (by positivity) (by positivity) (by field_simp [hL_pos.ne']; norm_num)
    have h2 : (2 * prob.L) * (α * ‖s i‖) ^ 2 = (2 * prob.L) * α ^ 2 * ‖s i‖ ^ 2 := by ring
    linarith
  have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ⟪ctx.normalProj (x i) gHat, α • ctx.normalProj (x i) (s i)⟫ ≤
      (8 * prob.L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) gHat‖ ^ 2) +
        (2 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcs_i i
    have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
    linarith
  have hterm_norm : (8 * prob.L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) gHat‖ ^ 2) ≤
      (prob.L / 2) * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hnorm_sum (show 0 ≤ (8 * prob.L)⁻¹ by positivity)
    calc (8 * prob.L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) gHat‖ ^ 2)
        ≤ (8 * prob.L)⁻¹ *
            (4 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2)) := hm
      _ = (prob.L / 2) * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) := by
          field_simp [hL_pos.ne']; ring
  rw [hterm_eq]
  linarith

private lemma avg_proj_taylor_inner_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) {x s v : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet) (hv : ∀ i, v i = ctx.tangentProj (x i) (s i)) :
    let xNext := generalPGStep ctx net t α x v
    let gHat := eucMean (prob.gradVec x)
    ⟪gHat, (n : ℝ)⁻¹ • ∑ i : Fin n, (xNext i - x i + α • v i + consensusEgrad net t x i)⟫ ≤
      (25 / 8 * prob.L * ctx.projQuadConst + 5 / 2 * prob.L) *
          ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) +
        (2 * prob.L * ctx.projQuadConst) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by
  intro xNext gHat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let d : Fin n → V := fun i ↦ -(consensusEgrad net t x i + α • v i)
  let d1 : Fin n → V := fun i ↦ ctx.tangentProj (x i) (d i)
  let d2 : Fin n → V := fun i ↦ ctx.normalProj (x i) (d i)
  have hsplit :
      ⟪gHat, (n : ℝ)⁻¹ • ∑ i : Fin n, (xNext i - x i + α • v i + consensusEgrad net t x i)⟫ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gHat, ctx.proj (x i + d i) - x i - d1 i⟫ +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ⟪ctx.normalProj (x i) gHat, ctx.normalProj (x i) (consensusEgrad net t x i)⟫ := by
    have hd_eq : ∀ i : Fin n, xNext i - x i + α • v i + consensusEgrad net t x i =
        (ctx.proj (x i + d i) - x i - d1 i) - d2 i := fun i ↦ by
      have hxNext_i : xNext i = ctx.proj (x i + d i) := by
        simp only [xNext, generalPGStep_apply, d, consensusEgrad_apply]; congr 1; abel
      have hd12 : d1 i + d2 i = d i := by dsimp only [d1, d2]; rw [ctx.normalProj_apply]; abel
      rw [hxNext_i, show d2 i = d i - d1 i by rw [← hd12]; abel]
      dsimp only [d]; abel
    have hsum_eq : ∑ i : Fin n, (xNext i - x i + α • v i + consensusEgrad net t x i) =
        ∑ i : Fin n, (ctx.proj (x i + d i) - x i - d1 i) - ∑ i : Fin n, d2 i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hd_eq i
    have hd2_eq : ∀ i : Fin n,
        d2 i = -ctx.normalProj (x i) (consensusEgrad net t x i) := fun i ↦ by
      dsimp only [d2, d]; rw [map_neg, map_add]
      have hv0 : ctx.normalProj (x i) (α • v i) = 0 := by
        rw [map_smul, hv i, ctx.normalProj_tangentProj (hx i), smul_zero]
      rw [hv0, add_zero]
    have horth2 : ∀ i : Fin n,
        ⟪gHat, d2 i⟫ =
          -⟪ctx.normalProj (x i) gHat, ctx.normalProj (x i) (consensusEgrad net t x i)⟫ :=
            fun i ↦ by
      rw [hd2_eq i, inner_neg_right]
      have hgt : gHat = ctx.tangentProj (x i) gHat + ctx.normalProj (x i) gHat := by
        rw [ctx.normalProj_apply]; abel
      have h0 : ⟪ctx.tangentProj (x i) gHat,
          ctx.normalProj (x i) (consensusEgrad net t x i)⟫ = 0 := by
        rw [real_inner_comm, ctx.normalProj_apply]
        exact ctx.inner_tangentProj_normal (hx i) _ ⟨gHat, rfl⟩
      conv_lhs => arg 1; rw [hgt, inner_add_left, h0, zero_add]
    rw [hsum_eq, real_inner_smul_right, inner_sub_right, inner_sum, inner_sum]
    simp only [horth2, Finset.sum_neg_distrib, sub_neg_eq_add]
    ring
  have hgHat_le : ‖gHat‖ ≤ prob.L := norm_gHat_le prob hx
  have hconsE_sq : ‖consensusEgrad net t x‖ ^ 2 ≤
      (25 / 16 : ℝ) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 :=
    norm_consensusEgrad_sq_le_25_16 net ht ht_s x (ctx.projMean x)
  have hnorm_sum := sum_norm_normalProj_eucMean_gradVec_sq_le prob hx
  change (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) gHat‖ ^ 2 ≤ _ at hnorm_sum
  have hq : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gHat, ctx.proj (x i + d i) - x i - d1 i⟫ ≤
      (25 / 8 * prob.L * ctx.projQuadConst) *
          ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) +
        (2 * prob.L * ctx.projQuadConst) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by
    have hterm_i : ∀ i : Fin n, ⟪gHat, ctx.proj (x i + d i) - x i - d1 i⟫ ≤
        prob.L * ctx.projQuadConst *
          (2 * ‖consensusEgrad net t x i‖ ^ 2 + 2 * α ^ 2 * ‖s i‖ ^ 2) := fun i ↦ by
      have h1 := real_inner_le_norm gHat (ctx.proj (x i + d i) - x i - d1 i)
      have h2 : ‖ctx.proj (x i + d i) - x i - d1 i‖ ≤ ctx.projQuadConst * ‖d i‖ ^ 2 :=
        ctx.norm_proj_taylor_global_le (hx i) (d i)
      have hdn : ‖d i‖ ≤ ‖consensusEgrad net t x i‖ + α * ‖s i‖ := by
        dsimp only [d]; rw [norm_neg]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
        exact mul_le_mul_of_nonneg_left
          (by rw [hv i]; exact ctx.norm_tangentProj_apply_le (hx i) (s i)) hα_pos.le
      have h3 : ‖d i‖ ^ 2 ≤ 2 * ‖consensusEgrad net t x i‖ ^ 2 + 2 * α ^ 2 * ‖s i‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hdn 2
        nlinarith [sq_nonneg (‖consensusEgrad net t x i‖ - α * ‖s i‖)]
      have h23 := h2.trans (mul_le_mul_of_nonneg_left h3 ctx.projQuadConst_nonneg)
      have h12 := mul_le_mul hgHat_le h23 (norm_nonneg _) prob.L_nonneg
      linarith
    have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gHat, ctx.proj (x i + d i) - x i - d1 i⟫ ≤
        2 * prob.L * ctx.projQuadConst * ((n : ℝ)⁻¹ * ‖consensusEgrad net t x‖ ^ 2) +
          2 * prob.L * ctx.projQuadConst * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_i i
      have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
      linarith
    have hc_le := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hconsE_sq (inv_nonneg.mpr hn_pos.le))
      (mul_nonneg (mul_nonneg zero_le_two prob.L_nonneg) ctx.projQuadConst_nonneg)
    linarith
  have hn_term : (n : ℝ)⁻¹ *
      ∑ i : Fin n, ⟪ctx.normalProj (x i) gHat, ctx.normalProj (x i) (consensusEgrad net t x i)⟫ ≤
      (5 / 2 * prob.L) * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) := by
    have hcs_i : ∀ i : Fin n,
        ⟪ctx.normalProj (x i) gHat, ctx.normalProj (x i) (consensusEgrad net t x i)⟫ ≤
          (16 / 5 * prob.L)⁻¹ * ‖ctx.normalProj (x i) gHat‖ ^ 2 +
            (4 / 5 * prob.L) * ‖consensusEgrad net t x i‖ ^ 2 := fun i ↦ by
      have h1 := (real_inner_le_norm (ctx.normalProj (x i) gHat)
        (ctx.normalProj (x i) (consensusEgrad net t x i))).trans
        (mul_le_mul_of_nonneg_left (ctx.norm_normalProj_apply_le (hx i) _) (norm_nonneg _))
      exact h1.trans (am_gm_half (c := (16 / 5 * prob.L)⁻¹) (d := 4 / 5 * prob.L)
        (by positivity) (by positivity) (by field_simp [hL_pos.ne']; norm_num))
    have hsum : (n : ℝ)⁻¹ *
        ∑ i : Fin n, ⟪ctx.normalProj (x i) gHat, ctx.normalProj (x i) (consensusEgrad net t x i)⟫ ≤
        (16 / 5 * prob.L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) gHat‖ ^ 2) +
          (4 / 5 * prob.L) * ((n : ℝ)⁻¹ * ‖consensusEgrad net t x‖ ^ 2) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcs_i i
      have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
      linarith
    have hpart1 : (16 / 5 * prob.L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) gHat‖ ^ 2) ≤
        (5 / 4 * prob.L) * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hnorm_sum (show 0 ≤ (16 / 5 * prob.L)⁻¹ by positivity)
      calc (16 / 5 * prob.L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ctx.normalProj (x i) gHat‖ ^ 2)
          ≤ (16 / 5 * prob.L)⁻¹ *
              (4 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2)) := hm
        _ = (5 / 4 * prob.L) * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) := by
            field_simp [hL_pos.ne']; ring
    have hpart2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hconsE_sq (inv_nonneg.mpr hn_pos.le))
      (show 0 ≤ 4 / 5 * prob.L by positivity)
    linarith
  rw [hsplit]
  linarith

private lemma dprgt_majorized_core
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hL_pos : 0 < prob.L)
    {x s v : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet)
    (hs : eucMean s = eucMean (prob.gradVec x))
    (hv : ∀ i, v i = ctx.tangentProj (x i) (s i)) :
    let xNext := generalPGStep ctx net t α x v
    let gHat := eucMean (prob.gradVec x)
    let xBar := ctx.projMean x
    let xBarNext := ctx.projMean xNext
    prob.obj xBarNext ≤ prob.obj xBar - α * ‖gHat‖ ^ 2 +
      (2 * prob.L * ctx.projQuadConst + 2 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      (4 * prob.L * ctx.projQuadConst + 4 * prob.L) *
          ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
      ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ +
      (3 * prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 := by
  intro xNext gHat xBar xBarNext
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hxBar_mem : xBar ∈ ctx.manifoldSet := ctx.projMean_mem_manifoldSet x
  have hxBarNext_mem : xBarNext ∈ ctx.manifoldSet := ctx.projMean_mem_manifoldSet xNext
  have hquad := prob.riemannian_obj_quad_upper hxBar_mem hxBarNext_mem
  have hquad_L : prob.obj xBarNext ≤ prob.obj xBar + ⟪prob.avgRiemGrad xBar, xBarNext - xBar⟫ +
      (prob.L / 2) * ‖xBarNext - xBar‖ ^ 2 := by
    have hle := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right prob.Lg_le_L zero_le_two) (sq_nonneg ‖xBarNext - xBar‖)
    linarith
  have hgDiff_sq := norm_avgRiemGrad_sub_gHat_sq_le prob hx
  change ‖prob.avgRiemGrad xBar - gHat‖ ^ 2 ≤
    (prob.L ^ 2 / n) * ‖x - replicateVec xBar‖ ^ 2 at hgDiff_sq
  have hcross : ⟪prob.avgRiemGrad xBar - gHat, xBarNext - xBar⟫ ≤
      (prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 + (prob.L / n) * ‖x - replicateVec xBar‖ ^ 2 := by
    have h1 := (real_inner_le_norm (prob.avgRiemGrad xBar - gHat) (xBarNext - xBar)).trans
      (am_gm_half (c := 1 / prob.L) (d := prob.L / 4)
        (by positivity) (by positivity) (by field_simp [hL_pos.ne']))
    have hterm : (1 / prob.L) * ‖prob.avgRiemGrad xBar - gHat‖ ^ 2 ≤
        (prob.L / n) * ‖x - replicateVec xBar‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hgDiff_sq (show 0 ≤ 1 / prob.L by positivity)
      calc (1 / prob.L) * ‖prob.avgRiemGrad xBar - gHat‖ ^ 2
          ≤ (1 / prob.L) * ((prob.L ^ 2 / n) * ‖x - replicateVec xBar‖ ^ 2) := hm
        _ = (prob.L / n) * ‖x - replicateVec xBar‖ ^ 2 := by
            field_simp [hL_pos.ne', hn_pos.ne']
    linarith
  have hsplit_inner : ⟪prob.avgRiemGrad xBar, xBarNext - xBar⟫ =
      ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ +
        ⟪gHat, eucMean xNext - eucMean x⟫ +
        ⟪prob.avgRiemGrad xBar - gHat, xBarNext - xBar⟫ := by
    have h1 : prob.avgRiemGrad xBar = gHat + (prob.avgRiemGrad xBar - gHat) := by abel
    have h2 : xBarNext - xBar =
        (xBarNext - eucMean xNext + (eucMean x - xBar)) + (eucMean xNext - eucMean x) := by abel
    calc ⟪prob.avgRiemGrad xBar, xBarNext - xBar⟫
        = ⟪gHat, xBarNext - xBar⟫ + ⟪prob.avgRiemGrad xBar - gHat, xBarNext - xBar⟫ := by
          conv_lhs => rw [h1, inner_add_left]
      _ = ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ +
            ⟪gHat, eucMean xNext - eucMean x⟫ +
            ⟪prob.avgRiemGrad xBar - gHat, xBarNext - xBar⟫ := by
          conv_lhs => arg 1; rw [h2, inner_add_right]
  have hb1_split : ⟪gHat, eucMean xNext - eucMean x⟫ =
      ⟪gHat, (n : ℝ)⁻¹ • ∑ i : Fin n, (xNext i - x i + α • v i + consensusEgrad net t x i)⟫ +
        ⟪gHat, (n : ℝ)⁻¹ • ∑ i : Fin n, α • (s i - v i)⟫ - α * ‖gHat‖ ^ 2 := by
    have hsum_c : ∑ i : Fin n, consensusEgrad net t x i = 0 := sum_consensusEgrad_eq_zero net t x
    have hsum_s : (n : ℝ)⁻¹ • ∑ i : Fin n, s i = gHat := by
      dsimp only [gHat]; rw [← hs, eucMean_def]
    have heq : eucMean xNext - eucMean x =
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (xNext i - x i + α • v i + consensusEgrad net t x i)) +
          ((n : ℝ)⁻¹ • ∑ i : Fin n, α • (s i - v i)) - α • gHat := by
      simp only [eucMean_def]
      have h1 : ∑ i : Fin n, (xNext i - x i + α • v i + consensusEgrad net t x i) +
          ∑ i : Fin n, α • (s i - v i) =
          (∑ i : Fin n, xNext i - ∑ i : Fin n, x i) + α • ∑ i : Fin n, s i := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin n, (xNext i - x i + α • v i + consensusEgrad net t x i + α • (s i - v i))
            = ∑ i : Fin n, ((xNext i - x i) + α • s i + consensusEgrad net t x i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_sub]; abel
          _ = (∑ i : Fin n, xNext i - ∑ i : Fin n, x i) +
                α • ∑ i : Fin n, s i + ∑ i : Fin n, consensusEgrad net t x i := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
          _ = (∑ i : Fin n, xNext i - ∑ i : Fin n, x i) + α • ∑ i : Fin n, s i := by
              rw [hsum_c, add_zero]
      rw [← smul_add, h1, smul_add, smul_sub, smul_comm (n : ℝ)⁻¹ α, hsum_s]
      abel
    rw [heq]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hb11 := avg_normal_sv_inner_le prob hL_pos hα_pos hx hv
  have hb12 := avg_proj_taylor_inner_le prob net ht hL_pos ht_s hα_pos hx hv
  have hQ_nn := ctx.projQuadConst_nonneg
  have hx_nn : 0 ≤ (n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have hxq_coeff : (25 / 8 * prob.L * ctx.projQuadConst + 5 / 2 * prob.L) +
      (prob.L / 2) + prob.L ≤ 4 * prob.L * ctx.projQuadConst + 4 * prob.L := by
    nlinarith [hL_pos]
  have hx_comb := mul_le_mul_of_nonneg_right hxq_coeff hx_nn
  change ⟪gHat, (n : ℝ)⁻¹ • ∑ i : Fin n, α • (s i - v i)⟫ ≤
    (prob.L / 2) * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
      (2 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) at hb11
  change ⟪gHat, (n : ℝ)⁻¹ • ∑ i : Fin n, (xNext i - x i + α • v i + consensusEgrad net t x i)⟫ ≤
    (25 / 8 * prob.L * ctx.projQuadConst + 5 / 2 * prob.L) *
        ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
      (2 * prob.L * ctx.projQuadConst) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) at hb12
  have hx_eq : (prob.L / n) * ‖x - replicateVec xBar‖ ^ 2 =
      prob.L * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) := by ring
  have hcomb : ⟪prob.avgRiemGrad xBar, xBarNext - xBar⟫ ≤
      ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ +
        ((25 / 8 * prob.L * ctx.projQuadConst + 5 / 2 * prob.L) + (prob.L / 2) + prob.L) *
          ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
        (2 * prob.L * ctx.projQuadConst + 2 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) -
        α * ‖gHat‖ ^ 2 + (prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 := by
    linarith
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma dprgt_v_means_le {n : ℕ} [NeZero n]
    {v s : PiLp 2 fun _ : Fin n ↦ V} (L : ℝ) (_hL : 0 ≤ L)
    (hvs : ‖v‖ ≤ ‖s‖) (hs_bd : ‖s‖ ≤ 4 * Real.sqrt n * L) :
    ‖v‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ 16 * n * L ^ 2 ∧ ‖eucMean v‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖s‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hv_le_s : ‖v‖ ^ 2 ≤ ‖s‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvs 2
  have hv_sq : ‖v‖ ^ 2 ≤ 16 * n * L ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hvs.trans hs_bd) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    linarith
  have hmean_v : ‖eucMean v‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖s‖ ^ 2 := by
    have h0 := CompactSubmanifoldContext.norm_sub_replicateVec_sq v 0
    have hrep0 : replicateVec (n := n) (0 : V) = 0 := by ext i; simp [replicateVec_apply]
    rw [hrep0, sub_zero, sub_zero] at h0
    have h1 : (n : ℝ) * ‖eucMean v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      linarith [sq_nonneg ‖v - replicateVec (eucMean v)‖]
    have hm := mul_le_mul_of_nonneg_left (h1.trans hv_le_s) (inv_nonneg.mpr hn_pos.le)
    calc ‖eucMean v‖ ^ 2 = (n : ℝ)⁻¹ * ((n : ℝ) * ‖eucMean v‖ ^ 2) := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * ‖s‖ ^ 2 := hm
  exact ⟨hv_le_s, hv_sq, hmean_v⟩

private lemma b3_t2_t3_le {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (hL_pos : 0 < prob.L)
    (α : ℝ) {v s : PiLp 2 fun _ : Fin n ↦ V}
    (hv_le_s : ‖v‖ ^ 2 ≤ ‖s‖ ^ 2) (hv_sq : ‖v‖ ^ 2 ≤ 16 * n * prob.L ^ 2)
    (hmean_v : ‖eucMean v‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖s‖ ^ 2) :
    (3 * prob.L / 4) * (4 * ((2 * ctx.projQuadConst * α ^ 2 / n) * ‖v‖ ^ 2) ^ 2) +
        (3 * prob.L / 4) * (4 * (α * ‖eucMean v‖) ^ 2) ≤
      (192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 + 3 * prob.L) * α ^ 2 *
        ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hvn : ‖v‖ ^ 2 / n ≤ 16 * prob.L ^ 2 := by rw [div_le_iff₀ hn_pos]; linarith
  have hQ := ctx.projQuadConst_nonneg
  have h1 : 12 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L * (‖v‖ ^ 2 / n) ≤
      192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 := by
    have hc_nn : 0 ≤ 12 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L := by positivity
    calc 12 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L * (‖v‖ ^ 2 / n)
        ≤ 12 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L * (16 * prob.L ^ 2) :=
          mul_le_mul_of_nonneg_left hvn hc_nn
      _ = 192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 := by ring
  have ht2 : (3 * prob.L / 4) * (4 * ((2 * ctx.projQuadConst * α ^ 2 / n) * ‖v‖ ^ 2) ^ 2) ≤
      (192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by
    have hc_nn : 0 ≤ 12 * ctx.projQuadConst ^ 2 * α ^ 4 * prob.L / n ^ 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv_le_s (sq_nonneg ‖v‖)) hc_nn
    have h2 : (3 * prob.L / 4) * (4 * ((2 * ctx.projQuadConst * α ^ 2 / n) * ‖v‖ ^ 2) ^ 2) ≤
        12 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L * (‖v‖ ^ 2 / n) *
          (α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2)) := by
      have hn : (n : ℝ) ≠ 0 := hn_pos.ne'
      have heq1 : (3 * prob.L / 4) * (4 * ((2 * ctx.projQuadConst * α ^ 2 / n) * ‖v‖ ^ 2) ^ 2) =
          (12 * ctx.projQuadConst ^ 2 * α ^ 4 * prob.L / n ^ 2) * (‖v‖ ^ 2 * ‖v‖ ^ 2) := by
        ring
      have heq2 : 12 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L * (‖v‖ ^ 2 / n) *
          (α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2)) =
          (12 * ctx.projQuadConst ^ 2 * α ^ 4 * prob.L / n ^ 2) * (‖v‖ ^ 2 * ‖s‖ ^ 2) := by
        field_simp [hn]
      rw [heq1, heq2]; exact hstep
    have hs_nn : 0 ≤ α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by positivity
    exact h2.trans (by nlinarith [mul_le_mul_of_nonneg_right h1 hs_nn])
  have ht3 : (3 * prob.L / 4) * (4 * (α * ‖eucMean v‖) ^ 2) ≤
      (3 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by
    have h1' : (3 * prob.L / 4) * (4 * (α * ‖eucMean v‖) ^ 2) =
        (3 * prob.L) * α ^ 2 * ‖eucMean v‖ ^ 2 := by ring
    rw [h1']
    exact mul_le_mul_of_nonneg_left hmean_v (by positivity)
  linarith

private lemma dprgt_b3_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    {D : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ j : ℕ, (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ j -
      replicateVec (ctx.projMean (dprgtX prob net t α x₀ j))‖ ^ 2 ≤ D * prob.L ^ 2 * α ^ 2)
    (k : ℕ) :
    let x := dprgtX prob net t α x₀ k
    let xNext := dprgtX prob net t α x₀ (k + 1)
    let s := dprgtS prob net t α x₀ k
    let xBar := ctx.projMean x
    let xBarNext := ctx.projMean xNext
    (3 * prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 ≤
      (192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 + 3 * prob.L) * α ^ 2 *
          ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
        (4 * D * prob.L ^ 3 *
          (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound) ^ 2 *
            α ^ 2) * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
        (4 * D * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2) *
          ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2) := by
  intro x xNext s xBar xBarNext
  let v := dprgtV prob net t α x₀ k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hinv := dprgt_stay_and_tracker_bound_of_bound prob net ht ht_bound ht_s hα_pos.le hα hx₀
  have hxk_nbhd : x ∈ ctx.neighborhood := (hinv k).1
  have hxNext_nbhd : xNext ∈ ctx.neighborhood := (hinv (k + 1)).1
  have hv_mem : ∀ i, v i ∈ (ctx.tangentProj (x i)).range :=
    dprgtV_mem_tangentRange prob net t α x₀ k
  have hnext_eq : generalPGStep ctx net t α x v = xNext := by
    dsimp only [xNext, x, v]; rw [dprgtX_succ]
  have hdrift := ctx.norm_projMean_generalPGStep_sub_le net t α hxk_nbhd
    (hnext_eq.symm ▸ hxNext_nbhd) hv_mem
  rw [hnext_eq] at hdrift
  change ‖xBarNext - xBar‖ ≤ _ at hdrift
  have hv_bnd := norm_dprgtV_le prob net ht ht_bound ht_s hα_pos.le hα hx₀ k
  obtain ⟨hv_le_s, hv_sq, hmean_v⟩ := dprgt_v_means_le prob.L hL_pos.le hv_bnd.1 hv_bnd.2
  let A : ℝ := 8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound
  let xk : ℝ := (n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2
  let xk1 : ℝ := (n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2
  let t1 : ℝ := (A / n) * ‖x - replicateVec xBar‖ ^ 2
  let t2 : ℝ := (2 * ctx.projQuadConst * α ^ 2 / n) * ‖v‖ ^ 2
  let t3 : ℝ := α * ‖eucMean v‖
  let t4 : ℝ := (ctx.secondDerivBound / n) * ‖xNext - replicateVec xBarNext‖ ^ 2
  have hdrift' : ‖xBarNext - xBar‖ ≤ t1 + t2 + t3 + t4 := by
    simpa only [A, t1, t2, t3, t4, abs_of_nonneg hα_pos.le] using hdrift
  have hsq4 := (pow_le_pow_left₀ (norm_nonneg _) hdrift' 2).trans (sq_sum_four_le t1 t2 t3 t4)
  have ht1 : (3 * prob.L / 4) * (4 * t1 ^ 2) ≤ (4 * D * prob.L ^ 3 * A ^ 2 * α ^ 2) * xk := by
    have hx_nn : 0 ≤ xk := mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
    have ht1_eq : (3 * prob.L / 4) * (4 * t1 ^ 2) = 3 * prob.L * A ^ 2 * xk * xk := by
      dsimp only [t1, xk]; ring
    have hA_nn : 0 ≤ 3 * prob.L * A ^ 2 := by positivity
    have h34 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD k) hA_nn) hx_nn
    have hnn : 0 ≤ D * prob.L ^ 3 * A ^ 2 * α ^ 2 * xk := by positivity
    linarith
  have ht4 : (3 * prob.L / 4) * (4 * t4 ^ 2) ≤
      (4 * D * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2) * xk1 := by
    have hx_nn : 0 ≤ xk1 := mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
    have ht4_eq : (3 * prob.L / 4) * (4 * t4 ^ 2) =
        3 * prob.L * ctx.secondDerivBound ^ 2 * xk1 * xk1 := by
      dsimp only [t4, xk1]; ring
    have hM_nn : 0 ≤ 3 * prob.L * ctx.secondDerivBound ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hL_pos.le) (sq_nonneg ctx.secondDerivBound)
    have h34 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD (k + 1)) hM_nn) hx_nn
    have hnn : 0 ≤ D * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2 * xk1 := by positivity
    linarith
  have ht23 := b3_t2_t3_le prob hL_pos α hv_le_s hv_sq hmean_v
  have hm := mul_le_mul_of_nonneg_left hsq4 (show 0 ≤ 3 * prob.L / 4 by positivity)
  change (3 * prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 ≤
    (192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 + 3 * prob.L) * α ^ 2 *
        ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      (4 * D * prob.L ^ 3 * A ^ 2 * α ^ 2) * xk +
      (4 * D * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2) * xk1
  linarith

/-! ### 3. Majorized Descent Theorem (`Lemma \label{lemma:dgta:majorized}`) -/

private lemma avg_alpha_sq_gHat_le {prob_L g_sq s_avg : ℝ} (α : ℝ) (hL_pos : 0 < prob_L)
    (hg_le : g_sq ≤ s_avg) (hg_nn : 0 ≤ g_sq) (hs_nn : 0 ≤ s_avg) :
    (α ^ 2 * prob_L / 2) * g_sq ≤
      (prob_L ^ 2 / 2 * α ^ 2) * g_sq + prob_L * α ^ 2 * s_avg := by
  by_cases hL1 : 1 ≤ prob_L
  · have h1 : (α ^ 2 * prob_L / 2) * g_sq ≤ (prob_L ^ 2 / 2 * α ^ 2) * g_sq := by
      have hll : prob_L ≤ prob_L ^ 2 := by nlinarith
      have h2 : prob_L * (α ^ 2 * g_sq / 2) ≤ prob_L ^ 2 * (α ^ 2 * g_sq / 2) :=
        mul_le_mul_of_nonneg_right hll (by positivity)
      linarith
    linarith [show 0 ≤ prob_L * α ^ 2 * s_avg by positivity]
  · push Not at hL1
    have h1 : (α ^ 2 * prob_L / 2) * g_sq ≤ prob_L * α ^ 2 * s_avg := by
      have hs1 : (α ^ 2 * prob_L / 2) * g_sq ≤ (prob_L * α ^ 2) * g_sq := by
        have hpa : 0 ≤ prob_L * α ^ 2 * g_sq := by positivity
        linarith
      have hs2 : (prob_L * α ^ 2) * g_sq ≤ prob_L * α ^ 2 * s_avg :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)
      linarith
    linarith [show 0 ≤ (prob_L ^ 2 / 2 * α ^ 2) * g_sq by positivity]

/-- Majorized one-step descent inequality (`Lemma \label{lemma:dgta:majorized}`) with the paper's
constants `dprgtC1`, `dprgtC2`, `dprgtC3` assuming a uniform consensus bound `D`. -/
theorem dprgt_majorized_of_consensus_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα : α < ctx.γ / (192 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    {D : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ j : ℕ, (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ j -
      replicateVec (ctx.projMean (dprgtX prob net t α x₀ j))‖ ^ 2 ≤ D * prob.L ^ 2 * α ^ 2)
    (k : ℕ) :
    let x := dprgtX prob net t α x₀ k
    let xNext := dprgtX prob net t α x₀ (k + 1)
    let s := dprgtS prob net t α x₀ k
    let gHat := eucMean (prob.gradVec x)
    let xBar := ctx.projMean x
    let xBarNext := ctx.projMean xNext
    prob.obj xBarNext ≤ prob.obj xBar - (α - prob.L ^ 2 / 2 * α ^ 2) * ‖gHat‖ ^ 2 +
      dprgtC1 ctx prob α * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      dprgtC2 ctx prob n D α * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
      dprgtC3 ctx prob D α * ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2) := by
  intro x xNext s gHat xBar xBarNext
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hα96 : α < ctx.γ / (96 * prob.L) := by
    have h192 : ctx.γ / (192 * prob.L) < ctx.γ / (96 * prob.L) := by
      have hpos : 0 < ctx.γ := ctx.γ_pos
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hα.trans h192
  have hx₀_mem : ∀ i, x₀ i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hx₀).1
  have hxk_mem : ∀ i, x i ∈ ctx.manifoldSet := dprgtX_mem_manifoldSet prob net t α hx₀_mem k
  have hcore := dprgt_majorized_core prob net ht ht_s hα_pos hL_pos hxk_mem
    (eucMean_dprgtS prob net t α x₀ k) (fun i ↦ dprgtV_apply prob net t α x₀ k i)
  have hxNext_eq : generalPGStep ctx net t α x (dprgtV prob net t α x₀ k) = xNext := by
    dsimp only [xNext, x]; rw [dprgtX_succ]
  rw [hxNext_eq] at hcore
  have hb3 := dprgt_b3_bound prob net ht hL_pos ht_bound ht_s hα_pos hα96 hx₀ hD_nn hD k
  have hinv := dprgt_stay_and_tracker_bound_of_bound prob net ht ht_bound ht_s hα_pos.le hα96 hx₀
  have hxk_nbhd : x ∈ ctx.neighborhood := (hinv k).1
  have hxNext_nbhd : xNext ∈ ctx.neighborhood := (hinv (k + 1)).1
  have hb2 : ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ ≤
      (prob.L ^ 2 / 2 * α ^ 2) * ‖gHat‖ ^ 2 +
        prob.L * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
        (ctx.secondDerivBound ^ 2 * D * prob.L) * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
        (ctx.secondDerivBound ^ 2 * D * prob.L) *
          ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2) := by
    have hm1 := ctx.norm_projMean_sub_eucMean_le_of_mem_neighborhood hxk_nbhd
    have hm2 := ctx.norm_projMean_sub_eucMean_le_of_mem_neighborhood hxNext_nbhd
    change ‖xBar - eucMean x‖ ≤ _ at hm1
    change ‖xBarNext - eucMean xNext‖ ≤ _ at hm2
    rw [norm_sub_rev] at hm1
    have hsum_d : ‖xBarNext - eucMean xNext + (eucMean x - xBar)‖ ≤
        ctx.secondDerivBound / n * ‖xNext - replicateVec xBarNext‖ ^ 2 +
          ctx.secondDerivBound / n * ‖x - replicateVec xBar‖ ^ 2 := by
      have htri := norm_add_le (xBarNext - eucMean xNext) (eucMean x - xBar)
      linarith [show ctx.secondDerivBound * ‖xNext - replicateVec xBarNext‖ ^ 2 / n =
          ctx.secondDerivBound / n * ‖xNext - replicateVec xBarNext‖ ^ 2 by ring,
        show ctx.secondDerivBound * ‖x - replicateVec xBar‖ ^ 2 / n =
          ctx.secondDerivBound / n * ‖x - replicateVec xBar‖ ^ 2 by ring]
    have hsq_d : ‖xBarNext - eucMean xNext + (eucMean x - xBar)‖ ^ 2 ≤
        2 * (ctx.secondDerivBound ^ 2 * D * prob.L ^ 2 * α ^ 2 *
          ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2)) +
        2 * (ctx.secondDerivBound ^ 2 * D * prob.L ^ 2 * α ^ 2 *
          ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2)) := by
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hsum_d 2
      have hsq2 : (ctx.secondDerivBound / n * ‖xNext - replicateVec xBarNext‖ ^ 2 +
            ctx.secondDerivBound / n * ‖x - replicateVec xBar‖ ^ 2) ^ 2 ≤
          2 * (ctx.secondDerivBound / n * ‖xNext - replicateVec xBarNext‖ ^ 2) ^ 2 +
            2 * (ctx.secondDerivBound / n * ‖x - replicateVec xBar‖ ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (ctx.secondDerivBound / n * ‖xNext - replicateVec xBarNext‖ ^ 2 -
          ctx.secondDerivBound / n * ‖x - replicateVec xBar‖ ^ 2)]
      have hstep : ∀ y : PiLp 2 fun _ : Fin n ↦ V, ∀ j : ℕ,
          y = dprgtX prob net t α x₀ j →
          (ctx.secondDerivBound / n * ‖y - replicateVec (ctx.projMean y)‖ ^ 2) ^ 2 ≤
            ctx.secondDerivBound ^ 2 * D * prob.L ^ 2 * α ^ 2 *
              ((n : ℝ)⁻¹ * ‖y - replicateVec (ctx.projMean y)‖ ^ 2) := fun y j hy ↦ by
        subst hy
        have hx_nn : 0 ≤ (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ j -
            replicateVec (ctx.projMean (dprgtX prob net t α x₀ j))‖ ^ 2 :=
          mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hD j) (sq_nonneg ctx.secondDerivBound)) hx_nn
        linarith [show (ctx.secondDerivBound / n * ‖dprgtX prob net t α x₀ j -
            replicateVec (ctx.projMean (dprgtX prob net t α x₀ j))‖ ^ 2) ^ 2 =
            ctx.secondDerivBound ^ 2 * ((n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ j -
              replicateVec (ctx.projMean (dprgtX prob net t α x₀ j))‖ ^ 2) *
              ((n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ j -
                replicateVec (ctx.projMean (dprgtX prob net t α x₀ j))‖ ^ 2) by ring]
      linarith [hstep xNext (k + 1) rfl, hstep x k rfl]
    have ham := (real_inner_le_norm gHat (xBarNext - eucMean xNext + (eucMean x - xBar))).trans
      (am_gm_half (c := α ^ 2 * prob.L / 2) (d := 1 / (2 * α ^ 2 * prob.L))
        (by positivity) (by positivity) (by field_simp [hα_pos.ne', hL_pos.ne']; norm_num))
    have hpart2 : (1 / (2 * α ^ 2 * prob.L)) *
          ‖xBarNext - eucMean xNext + (eucMean x - xBar)‖ ^ 2 ≤
        (ctx.secondDerivBound ^ 2 * D * prob.L) * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
          (ctx.secondDerivBound ^ 2 * D * prob.L) *
            ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hsq_d (show 0 ≤ 1 / (2 * α ^ 2 * prob.L) by positivity)
      calc (1 / (2 * α ^ 2 * prob.L)) * ‖xBarNext - eucMean xNext + (eucMean x - xBar)‖ ^ 2
          ≤ (1 / (2 * α ^ 2 * prob.L)) *
              (2 * (ctx.secondDerivBound ^ 2 * D * prob.L ^ 2 * α ^ 2 *
                ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2)) +
              2 * (ctx.secondDerivBound ^ 2 * D * prob.L ^ 2 * α ^ 2 *
                ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2))) := hm
        _ = (ctx.secondDerivBound ^ 2 * D * prob.L) * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
              (ctx.secondDerivBound ^ 2 * D * prob.L) *
                ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2) := by
            field_simp [hα_pos.ne', hL_pos.ne']; ring
    have hg_part := avg_alpha_sq_gHat_le α hL_pos
      (norm_gHat_sq_le_avg_s (eucMean_dprgtS prob net t α x₀ k)) (sq_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
    linarith
  rw [dprgtC1_def, dprgtC2_def, dprgtC3_def]
  change prob.obj xBarNext ≤ prob.obj xBar - α * ‖gHat‖ ^ 2 +
    (2 * prob.L * ctx.projQuadConst + 2 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
    (4 * prob.L * ctx.projQuadConst + 4 * prob.L) * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
    ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ +
    (3 * prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 at hcore
  change (3 * prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 ≤
    (192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 + 3 * prob.L) * α ^ 2 *
        ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      (4 * D * prob.L ^ 3 *
        (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound) ^ 2 *
          α ^ 2) * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
      (4 * D * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2) *
        ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2) at hb3
  linarith

/-! ### 4. Direct Unconditional Majorized Descent -/

private lemma consensus_nbhd_sq_le {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] {y : PiLp 2 fun _ : Fin n ↦ V} (hy : y ∈ ctx.neighborhood) :
    (n : ℝ)⁻¹ * ‖y - replicateVec (ctx.projMean y)‖ ^ 2 ≤ ctx.γ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hrad := (ctx.mem_neighborhood_iff.mp hy).2
  have hsq_sum : ‖y - replicateVec (ctx.projMean y)‖ ^ 2 ≤ (n : ℝ) * (ctx.γ / 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, replicateVec_apply]
    calc ∑ i : Fin n, ‖y i - ctx.projMean y‖ ^ 2
        ≤ ∑ _ : Fin n, (ctx.γ / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrad i) 2
      _ = (n : ℝ) * (ctx.γ / 2) ^ 2 := by simp
  have hm := mul_le_mul_of_nonneg_left hsq_sum (inv_nonneg.mpr hn_pos.le)
  have hγ : (n : ℝ)⁻¹ * ((n : ℝ) * (ctx.γ / 2) ^ 2) = ctx.γ ^ 2 / 4 := by
    field_simp [hn_pos.ne']; ring
  linarith [sq_nonneg ctx.γ]

private lemma dprgt_direct_b2
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (hL_pos : 0 < prob.L)
    {α : ℝ} (hα_pos : 0 < α) {x xNext s : PiLp 2 fun _ : Fin n ↦ V}
    (hx_nbhd : x ∈ ctx.neighborhood) (hxNext_nbhd : xNext ∈ ctx.neighborhood)
    (hs : eucMean s = eucMean (prob.gradVec x))
    {D₀ ek : ℝ} (hD₀_nn : 0 ≤ D₀) (hek_nn : 0 ≤ ek)
    (hdec0 : (n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 ≤
      ek + D₀ * prob.L ^ 2 * α ^ 2)
    (hdec1 : (n : ℝ)⁻¹ * ‖xNext - replicateVec (ctx.projMean xNext)‖ ^ 2 ≤
      ek + D₀ * prob.L ^ 2 * α ^ 2) :
    let gHat := eucMean (prob.gradVec x)
    let xBar := ctx.projMean x
    let xBarNext := ctx.projMean xNext
    ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ ≤
      (prob.L ^ 2 / 2 * α ^ 2) * ‖gHat‖ ^ 2 + prob.L * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
        (2 * prob.L * ctx.secondDerivBound) * ek +
        (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
        (ctx.secondDerivBound ^ 2 * D₀ * prob.L) *
          ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2) := by
  intro gHat xBar xBarNext
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hM_nn : 0 ≤ ctx.secondDerivBound := ctx.secondDerivBound_nonneg
  have hgHat_le : ‖gHat‖ ≤ prob.L := norm_gHat_le prob (ctx.mem_neighborhood_iff.mp hx_nbhd).1
  let xk : ℝ := (n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2
  let xk1 : ℝ := (n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2
  let tail : ℝ := D₀ * prob.L ^ 2 * α ^ 2
  have hxk_nn : 0 ≤ xk := mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have hxk1_nn : 0 ≤ xk1 := mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have htail_nn : 0 ≤ tail := by positivity
  let ek_p : ℝ := min xk ek
  let tail_p : ℝ := xk - ek_p
  let ek1_p : ℝ := min xk1 ek
  let tail1_p : ℝ := xk1 - ek1_p
  have htail_p_le_t : tail_p ≤ tail := by
    dsimp only [tail_p, ek_p]
    rcases le_total xk ek with hle | hle
    · rw [min_eq_left hle, sub_self]; exact htail_nn
    · rw [min_eq_right hle]; linarith
  have htail1_p_le_t : tail1_p ≤ tail := by
    dsimp only [tail1_p, ek1_p]
    rcases le_total xk1 ek with hle | hle
    · rw [min_eq_left hle, sub_self]; exact htail_nn
    · rw [min_eq_right hle]; linarith
  have hm1 := ctx.norm_projMean_sub_eucMean_le_of_mem_neighborhood hx_nbhd
  have hm2 := ctx.norm_projMean_sub_eucMean_le_of_mem_neighborhood hxNext_nbhd
  change ‖xBar - eucMean x‖ ≤ _ at hm1
  change ‖xBarNext - eucMean xNext‖ ≤ _ at hm2
  rw [norm_sub_rev] at hm1
  have hnorm : ‖xBarNext - eucMean xNext + (eucMean x - xBar)‖ ≤
      ctx.secondDerivBound * (ek1_p + ek_p) + ctx.secondDerivBound * (tail1_p + tail_p) := by
    have htri := norm_add_le (xBarNext - eucMean xNext) (eucMean x - xBar)
    have h1 : ctx.secondDerivBound * ‖xNext - replicateVec xBarNext‖ ^ 2 / n =
        ctx.secondDerivBound * xk1 := by dsimp only [xk1]; ring
    have h2 : ctx.secondDerivBound * ‖x - replicateVec xBar‖ ^ 2 / n =
        ctx.secondDerivBound * xk := by dsimp only [xk]; ring
    have h3 : ctx.secondDerivBound * xk1 + ctx.secondDerivBound * xk =
        ctx.secondDerivBound * (ek1_p + ek_p) + ctx.secondDerivBound * (tail1_p + tail_p) := by
      dsimp only [tail_p, tail1_p]; ring
    linarith
  have hcs := real_inner_le_norm gHat (xBarNext - eucMean xNext + (eucMean x - xBar))
  have hsplit := hcs.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg gHat))
  have h_ek : ‖gHat‖ * (ctx.secondDerivBound * (ek1_p + ek_p)) ≤
      (2 * prob.L * ctx.secondDerivBound) * ek := by
    have h1 : ek1_p + ek_p ≤ 2 * ek := by
      linarith [show ek1_p ≤ ek from min_le_right _ _, show ek_p ≤ ek from min_le_right _ _]
    have h2 : 0 ≤ ek1_p + ek_p := add_nonneg (le_min hxk1_nn hek_nn) (le_min hxk_nn hek_nn)
    have h3 := mul_le_mul hgHat_le (mul_le_mul_of_nonneg_left h1 hM_nn)
      (mul_nonneg hM_nn h2) prob.L_nonneg
    linarith
  have ham := am_gm_half (c := α ^ 2 * prob.L / 2) (d := 1 / (2 * α ^ 2 * prob.L))
    (a := ‖gHat‖) (b := ctx.secondDerivBound * (tail1_p + tail_p))
    (by positivity) (by positivity) (by field_simp [hα_pos.ne', hL_pos.ne']; norm_num)
  have hsq_p : (ctx.secondDerivBound * (tail1_p + tail_p)) ^ 2 ≤
      2 * ctx.secondDerivBound ^ 2 * (tail * xk1) + 2 * ctx.secondDerivBound ^ 2 * (tail * xk) := by
    have h1 : (tail1_p + tail_p) ^ 2 ≤ 2 * tail1_p ^ 2 + 2 * tail_p ^ 2 := by
      nlinarith [sq_nonneg (tail1_p - tail_p)]
    have ht1 : tail1_p ^ 2 ≤ tail * xk1 := by
      have h1_le : tail1_p ≤ xk1 := by
        dsimp only [tail1_p, ek1_p]; linarith [le_min hxk1_nn hek_nn]
      have hm1' : tail1_p ^ 2 ≤ tail * tail1_p := by
        rw [sq]; exact mul_le_mul_of_nonneg_right htail1_p_le_t (sub_nonneg.mpr (min_le_left _ _))
      exact hm1'.trans (mul_le_mul_of_nonneg_left h1_le htail_nn)
    have ht0 : tail_p ^ 2 ≤ tail * xk := by
      have h0_le : tail_p ≤ xk := by
        dsimp only [tail_p, ek_p]; linarith [le_min hxk_nn hek_nn]
      have hm0' : tail_p ^ 2 ≤ tail * tail_p := by
        rw [sq]; exact mul_le_mul_of_nonneg_right htail_p_le_t (sub_nonneg.mpr (min_le_left _ _))
      exact hm0'.trans (mul_le_mul_of_nonneg_left h0_le htail_nn)
    rw [mul_pow]; nlinarith [sq_nonneg ctx.secondDerivBound]
  have htail_term : (1 / (2 * α ^ 2 * prob.L)) * (ctx.secondDerivBound * (tail1_p + tail_p)) ^ 2 ≤
      (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk +
        (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk1 := by
    have hm := mul_le_mul_of_nonneg_left hsq_p (show 0 ≤ 1 / (2 * α ^ 2 * prob.L) by positivity)
    have hid : (1 / (2 * α ^ 2 * prob.L)) *
        (2 * ctx.secondDerivBound ^ 2 * (tail * xk1) +
          2 * ctx.secondDerivBound ^ 2 * (tail * xk)) =
        (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk +
          (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk1 := by
      dsimp only [tail]; field_simp [hα_pos.ne', hL_pos.ne']; ring
    linarith
  have hg_part := avg_alpha_sq_gHat_le α hL_pos (norm_gHat_sq_le_avg_s hs) (sq_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
  change ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ ≤
    (prob.L ^ 2 / 2 * α ^ 2) * ‖gHat‖ ^ 2 + prob.L * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      (2 * prob.L * ctx.secondDerivBound) * ek +
      (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk +
      (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk1
  have hsplit' : ‖gHat‖ * (ctx.secondDerivBound * (ek1_p + ek_p) +
      ctx.secondDerivBound * (tail1_p + tail_p)) =
      ‖gHat‖ * (ctx.secondDerivBound * (ek1_p + ek_p)) +
        ‖gHat‖ * (ctx.secondDerivBound * (tail1_p + tail_p)) := by ring
  linarith

private lemma direct_sq_split {xk ek D₀_tail γ : ℝ} (hx_nn : 0 ≤ xk) (hek_nn : 0 ≤ ek)
    (htail_nn : 0 ≤ D₀_tail) (hnb : xk ≤ γ ^ 2) (hdec : xk ≤ ek + D₀_tail) :
    xk * xk ≤ γ ^ 2 * ek + D₀_tail * xk := by
  let ek_p : ℝ := min xk ek
  let tail_p : ℝ := xk - ek_p
  have htail_p_le : tail_p ≤ D₀_tail := by
    dsimp only [tail_p, ek_p]
    rcases le_total xk ek with hle | hle
    · rw [min_eq_left hle, sub_self]; exact htail_nn
    · rw [min_eq_right hle]; linarith
  have hsplit_x : xk * xk = xk * ek_p + xk * tail_p := by dsimp only [tail_p]; ring
  have h1a : xk * ek_p ≤ γ ^ 2 * ek_p := mul_le_mul_of_nonneg_right hnb (le_min hx_nn hek_nn)
  have h1b : γ ^ 2 * ek_p ≤ γ ^ 2 * ek := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
  have h1c : xk * tail_p ≤ xk * D₀_tail := mul_le_mul_of_nonneg_left htail_p_le hx_nn
  linarith

/-- Direct unconditional majorized descent inequality for ANY `x₀ ∈ ctx.neighborhood` without
requiring a uniform consensus-error assumption (`D₀ = 128 / (1 - 2 * σ₂^t)^2`). -/
theorem dprgt_direct_descent
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) (k : ℕ) :
    let x := dprgtX prob net t α x₀ k
    let xNext := dprgtX prob net t α x₀ (k + 1)
    let s := dprgtS prob net t α x₀ k
    let gHat := eucMean (prob.gradVec x)
    let xBar := ctx.projMean x
    let xBarNext := ctx.projMean xNext
    let D₀ : ℝ := 128 / (1 - 2 * net.secondLargestSV ^ t) ^ 2
    prob.obj xBarNext ≤ prob.obj xBar - (α - prob.L ^ 2 / 2 * α ^ 2) * ‖gHat‖ ^ 2 +
      dprgtC1 ctx prob α * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      dprgtC2 ctx prob n D₀ α * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) +
      dprgtC3 ctx prob D₀ α * ((n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2) +
      (2 * prob.L * ctx.secondDerivBound +
        3 * prob.L * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
          ctx.secondDerivBound) ^ 2 * ctx.γ ^ 2 +
        3 * prob.L * ctx.secondDerivBound ^ 2 * ctx.γ ^ 2) *
          (2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) *
            ((n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2)) := by
  intro x xNext s gHat xBar xBarNext D₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hinv := dprgt_stay_and_tracker_bound_of_bound prob net ht ht_bound ht_s hα_pos.le hα hx₀
  have hxk_nbhd : x ∈ ctx.neighborhood := (hinv k).1
  have hxNext_nbhd : xNext ∈ ctx.neighborhood := (hinv (k + 1)).1
  have hcore := dprgt_majorized_core prob net ht ht_s hα_pos hL_pos
    (ctx.mem_neighborhood_iff.mp hxk_nbhd).1
    (eucMean_dprgtS prob net t α x₀ k) (fun i ↦ dprgtV_apply prob net t α x₀ k i)
  have hxNext_eq : generalPGStep ctx net t α x (dprgtV prob net t α x₀ k) = xNext := by
    dsimp only [xNext, x]; rw [dprgtX_succ]
  rw [hxNext_eq] at hcore
  have hρ_le : 2 * net.secondLargestSV ^ t < 1 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast net.two_le_card
    have hsqrt : (1 : ℝ) < Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith [pow_nonneg net.secondLargestSV_nonneg t]
  have hD₀_nn : 0 ≤ D₀ := div_nonneg (by norm_num) (sq_nonneg _)
  let a0 : ℝ := (n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2
  let ek : ℝ := 2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) * a0
  let ek1 : ℝ := 2 * (2 * net.secondLargestSV ^ t) ^ (2 * (k + 1)) * a0
  let tail : ℝ := D₀ * prob.L ^ 2 * α ^ 2
  let xk : ℝ := (n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2
  let xk1 : ℝ := (n : ℝ)⁻¹ * ‖xNext - replicateVec xBarNext‖ ^ 2
  have hxk_nn : 0 ≤ xk := mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have hxk1_nn : 0 ≤ xk1 := mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have hek_nn : 0 ≤ ek := mul_nonneg (mul_nonneg zero_le_two (pow_nonneg
    (mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)) _))
    (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
  have htail_nn : 0 ≤ tail := by positivity
  have hdec_k : xk ≤ ek + tail :=
    dprgt_consensus_decay prob net ht ht_bound ht_s hα_pos.le hα hx₀ k
  have hdec_k1 : xk1 ≤ ek1 + tail :=
    dprgt_consensus_decay prob net ht ht_bound ht_s hα_pos.le hα hx₀ (k + 1)
  have hek1_le : ek1 ≤ ek := by
    have h0 : 0 ≤ 2 * net.secondLargestSV ^ t :=
      mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
    have h2 : (2 * net.secondLargestSV ^ t) ^ 2 ≤ 1 := by nlinarith [hρ_le.le]
    have hpow : (2 * net.secondLargestSV ^ t) ^ (2 * (k + 1)) ≤
        (2 * net.secondLargestSV ^ t) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      calc (2 * net.secondLargestSV ^ t) ^ (2 * k) * (2 * net.secondLargestSV ^ t) ^ 2
          ≤ (2 * net.secondLargestSV ^ t) ^ (2 * k) * 1 :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 _)
        _ = (2 * net.secondLargestSV ^ t) ^ (2 * k) := mul_one _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two)
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
  have hdec_k1' : xk1 ≤ ek + tail := hdec_k1.trans (add_le_add hek1_le le_rfl)
  have hb2 := dprgt_direct_b2 prob hL_pos hα_pos hxk_nbhd hxNext_nbhd
    (eucMean_dprgtS prob net t α x₀ k) hD₀_nn hek_nn hdec_k hdec_k1'
  let v := dprgtV prob net t α x₀ k
  have hv_mem : ∀ i, v i ∈ (ctx.tangentProj (x i)).range :=
    dprgtV_mem_tangentRange prob net t α x₀ k
  have hdrift := ctx.norm_projMean_generalPGStep_sub_le net t α hxk_nbhd
    (hxNext_eq.symm ▸ hxNext_nbhd) hv_mem
  rw [hxNext_eq] at hdrift
  change ‖xBarNext - xBar‖ ≤ _ at hdrift
  have hv_bnd := norm_dprgtV_le prob net ht ht_bound ht_s hα_pos.le hα hx₀ k
  obtain ⟨hv_le_s, hv_sq, hmean_v⟩ := dprgt_v_means_le prob.L hL_pos.le hv_bnd.1 hv_bnd.2
  let A : ℝ := 8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound
  let t1 : ℝ := (A / n) * ‖x - replicateVec xBar‖ ^ 2
  let t2 : ℝ := (2 * ctx.projQuadConst * α ^ 2 / n) * ‖v‖ ^ 2
  let t3 : ℝ := α * ‖eucMean v‖
  let t4 : ℝ := (ctx.secondDerivBound / n) * ‖xNext - replicateVec xBarNext‖ ^ 2
  have hdrift' : ‖xBarNext - xBar‖ ≤ t1 + t2 + t3 + t4 := by
    simpa only [A, t1, t2, t3, t4, abs_of_nonneg hα_pos.le] using hdrift
  have hsq4 := (pow_le_pow_left₀ (norm_nonneg _) hdrift' 2).trans (sq_sum_four_le t1 t2 t3 t4)
  have ht1 : (3 * prob.L / 4) * (4 * t1 ^ 2) ≤
      (3 * prob.L * A ^ 2 * ctx.γ ^ 2) * ek + (4 * D₀ * prob.L ^ 3 * A ^ 2 * α ^ 2) * xk := by
    have hA_nn : 0 ≤ 3 * prob.L * A ^ 2 := by positivity
    have ht1_eq : (3 * prob.L / 4) * (4 * t1 ^ 2) = 3 * prob.L * A ^ 2 * (xk * xk) := by
      dsimp only [t1, xk]; ring
    have h1 := mul_le_mul_of_nonneg_left
      (direct_sq_split hxk_nn hek_nn htail_nn (consensus_nbhd_sq_le hxk_nbhd) hdec_k) hA_nn
    have h3 : 3 * D₀ * prob.L ^ 3 * A ^ 2 * α ^ 2 * xk ≤
        4 * D₀ * prob.L ^ 3 * A ^ 2 * α ^ 2 * xk := by
      have hnn : 0 ≤ D₀ * prob.L ^ 3 * A ^ 2 * α ^ 2 * xk := by positivity
      linarith
    have h2 : 3 * prob.L * A ^ 2 * (ctx.γ ^ 2 * ek + tail * xk) =
        (3 * prob.L * A ^ 2 * ctx.γ ^ 2) * ek + (3 * D₀ * prob.L ^ 3 * A ^ 2 * α ^ 2) * xk := by
      dsimp only [tail]; ring
    linarith
  have ht4 : (3 * prob.L / 4) * (4 * t4 ^ 2) ≤
      (3 * prob.L * ctx.secondDerivBound ^ 2 * ctx.γ ^ 2) * ek +
        (4 * D₀ * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2) * xk1 := by
    have hM2_nn : 0 ≤ 3 * prob.L * ctx.secondDerivBound ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hL_pos.le) (sq_nonneg _)
    have ht4_eq : (3 * prob.L / 4) * (4 * t4 ^ 2) =
        3 * prob.L * ctx.secondDerivBound ^ 2 * (xk1 * xk1) := by
      dsimp only [t4, xk1]; ring
    have h1 := mul_le_mul_of_nonneg_left
      (direct_sq_split hxk1_nn hek_nn htail_nn (consensus_nbhd_sq_le hxNext_nbhd) hdec_k1') hM2_nn
    have h3 : 3 * D₀ * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2 * xk1 ≤
        4 * D₀ * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2 * xk1 := by
      have hnn : 0 ≤ D₀ * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2 * xk1 := by positivity
      linarith
    have h2 : 3 * prob.L * ctx.secondDerivBound ^ 2 * (ctx.γ ^ 2 * ek + tail * xk1) =
        (3 * prob.L * ctx.secondDerivBound ^ 2 * ctx.γ ^ 2) * ek +
          (3 * D₀ * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2) * xk1 := by
      dsimp only [tail]; ring
    linarith
  have ht23 := b3_t2_t3_le prob hL_pos α hv_le_s hv_sq hmean_v
  have hb3_direct : (3 * prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 ≤
      (3 * prob.L / 4) * (4 * t1 ^ 2) +
        ((3 * prob.L / 4) * (4 * t2 ^ 2) + (3 * prob.L / 4) * (4 * t3 ^ 2)) +
        (3 * prob.L / 4) * (4 * t4 ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hsq4 (show 0 ≤ 3 * prob.L / 4 by positivity)
    linarith
  rw [dprgtC1_def, dprgtC2_def, dprgtC3_def]
  change prob.obj xBarNext ≤ prob.obj xBar - α * ‖gHat‖ ^ 2 +
    (2 * prob.L * ctx.projQuadConst + 2 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
    (4 * prob.L * ctx.projQuadConst + 4 * prob.L) * xk +
    ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ +
    (3 * prob.L / 4) * ‖xBarNext - xBar‖ ^ 2 at hcore
  change ⟪gHat, xBarNext - eucMean xNext + (eucMean x - xBar)⟫ ≤
    (prob.L ^ 2 / 2 * α ^ 2) * ‖gHat‖ ^ 2 + prob.L * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      (2 * prob.L * ctx.secondDerivBound) * ek +
      (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk +
      (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk1 at hb2
  have hs_id : (2 * prob.L * ctx.projQuadConst + 2 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      prob.L * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
      (192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 + 3 * prob.L) * α ^ 2 *
        ((n : ℝ)⁻¹ * ‖s‖ ^ 2) =
      ((2 * ctx.projQuadConst + 3) * prob.L + 192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 +
        3 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) := by ring
  have hxk_id : (4 * prob.L * ctx.projQuadConst + 4 * prob.L) * xk +
      (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk +
      (4 * D₀ * prob.L ^ 3 * A ^ 2 * α ^ 2) * xk =
      (4 * prob.L * ctx.projQuadConst + 4 * prob.L + ctx.secondDerivBound ^ 2 * D₀ * prob.L +
        4 * D₀ * prob.L ^ 3 * A ^ 2 * α ^ 2) * xk := by ring
  have hxk1_id : (ctx.secondDerivBound ^ 2 * D₀ * prob.L) * xk1 +
      (4 * D₀ * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2) * xk1 =
      (ctx.secondDerivBound ^ 2 * D₀ * prob.L +
        4 * D₀ * prob.L ^ 3 * ctx.secondDerivBound ^ 2 * α ^ 2) * xk1 := by ring
  have hek_id : (2 * prob.L * ctx.secondDerivBound) * ek +
      (3 * prob.L * A ^ 2 * ctx.γ ^ 2) * ek +
      (3 * prob.L * ctx.secondDerivBound ^ 2 * ctx.γ ^ 2) * ek =
      (2 * prob.L * ctx.secondDerivBound + 3 * prob.L * A ^ 2 * ctx.γ ^ 2 +
        3 * prob.L * ctx.secondDerivBound ^ 2 * ctx.γ ^ 2) * ek := by ring
  change prob.obj xBarNext ≤ prob.obj xBar - (α - prob.L ^ 2 / 2 * α ^ 2) * ‖gHat‖ ^ 2 +
    ((2 * ctx.projQuadConst + 3) * prob.L + 192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 +
      3 * prob.L) * α ^ 2 * ((n : ℝ)⁻¹ * ‖s‖ ^ 2) +
    (4 * prob.L * ctx.projQuadConst + 4 * prob.L + ctx.secondDerivBound ^ 2 * D₀ * prob.L +
      4 * D₀ * prob.L ^ 3 * A ^ 2 * α ^ 2) * xk +
    (ctx.secondDerivBound ^ 2 * D₀ * prob.L + 4 * D₀ * prob.L ^ 3 * ctx.secondDerivBound ^ 2 *
      α ^ 2) * xk1 +
    (2 * prob.L * ctx.secondDerivBound + 3 * prob.L * A ^ 2 * ctx.γ ^ 2 +
      3 * prob.L * ctx.secondDerivBound ^ 2 * ctx.γ ^ 2) * ek
  linarith

end MajorizedDescent

end Papers.arxiv_2304_08241
