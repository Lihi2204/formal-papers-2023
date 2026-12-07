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

public import Papers.arxiv_2304_08241.Defs

import PaperLib.Geometry.Euclidean.FedererReach
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Consensus Convergence over Compact Submanifolds

This module formalizes Section 3 of Kangkang Deng and Jiang Hu, "Decentralized projected
Riemannian gradient method for smooth optimization on compact submanifolds"
(`arXiv:2304.08241`), together with scalar linear-recurrence telescoping inequalities used in
the subsequent DPRGD and DPRGT analyses, using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_08241.CompactSubmanifoldContext.lipschitzOn_proj_tube`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.inner_normal_le`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_projVec_sub_le`,
  `Papers.arxiv_2304_08241.CompactSubmanifoldContext.norm_proj_sub_le_two_mul`:
  proximal-smoothness inequalities for the nearest-point projection on `ctx.manifoldSet`.
* `Papers.arxiv_2304_08241.stay_neighborhood_of_bound`,
  `Papers.arxiv_2304_08241.stay_neighborhood`:
  invariance of the local consensus neighborhood and `ctx.γ`-tube membership under
  `generalPGStep`.
* `Papers.arxiv_2304_08241.norm_generalPGStep_sub_projMean_le`:
  one-step consensus contraction bound for `generalPGStep`.
* `Papers.arxiv_2304_08241.consensusPGSeq_linear_convergence_of_bound`,
  `Papers.arxiv_2304_08241.consensusPGSeq_dist_le_pow`,
  `Papers.arxiv_2304_08241.consensusPGSeq_tendsto_zero`,
  `Papers.arxiv_2304_08241.consensusPGSeq_linear_convergence`:
  locally linear convergence of pure projected consensus gradient descent `consensusPGSeq`.
* `Papers.arxiv_2304_08241.sum_sq_le_of_linear_rec`,
  `Papers.arxiv_2304_08241.sum_sq_le_of_linear_rec_paper`,
  `Papers.arxiv_2304_08241.linear_rec_bound_const`:
  scalar linear-recurrence telescoping inequalities.

## Source correspondence

Corresponds to `arXiv-article.tex`:
* Sec. 2 (`\eqref{eq:lip-proj}`, `\eqref{proximally-0}`) & Sec. 3 (`\eqref{proximally-1}`,
  `\eqref{proximally-2}`): `CompactSubmanifoldContext.lipschitzOn_proj_tube`,
  `CompactSubmanifoldContext.inner_normal_le`, `CompactSubmanifoldContext.norm_projVec_sub_le`.
* Sec. 3 (`\label{lem:stay-neighborhood}` L439-470): `stay_neighborhood_of_bound`,
  `stay_neighborhood`.
* Sec. 3 (`\eqref{eq:wx-hatx}` L491-498) & Sec. 5 (L848-852, L1104-1106):
  `norm_generalPGStep_sub_projMean_le`.
* Sec. 3 (`\label{theo:linear-con-consensus}` L475-500):
  `consensusPGSeq_linear_convergence_of_bound`, `consensusPGSeq_dist_le_pow`,
  `consensusPGSeq_tendsto_zero`, `consensusPGSeq_linear_convergence`.
* Sec. 5 (linear-recurrence telescoping helpers): `sum_sq_le_of_linear_rec`,
  `sum_sq_le_of_linear_rec_paper`, `linear_rec_bound_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_08241

open Matrix Metric
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace

/-! ### 1. Proximal-Smoothness Wrappers on `CompactSubmanifoldContext` -/

namespace CompactSubmanifoldContext

section ProximalSmoothness

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
  (ctx : CompactSubmanifoldContext (V := V) (M := M) I)

/-- Nearest-point projection onto `ctx.manifoldSet` is `2`-Lipschitz on the closed
`ctx.γ`-tube around `ctx.manifoldSet`. -/
theorem lipschitzOn_proj_tube {x y : V}
    (hx : Metric.infDist x ctx.manifoldSet ≤ ctx.γ)
    (hy : Metric.infDist y ctx.manifoldSet ≤ ctx.γ) :
    ‖ctx.proj x - ctx.proj y‖ ≤ 2 * ‖x - y‖ := by
  have hreach : ENNReal.ofReal (2 * ctx.γ) ≤ Metric.federerReachEdist ctx.manifoldSet := by
    rw [ctx.manifoldSet_def]
    exact ctx.le_federerReachEdist
  have hlip := Metric.norm_nearestPointProj_sub_le_of_le_federerReachEdist
    ctx.manifoldSet_nonempty ctx.isClosed_manifoldSet ctx.two_mul_γ_pos hreach
    ctx.γ_lt_two_mul_γ x hx y hy
  have hconst : (2 * ctx.γ) / (2 * ctx.γ - ctx.γ) = 2 := by
    have hsub : 2 * ctx.γ - ctx.γ = ctx.γ := by ring
    rw [hsub, mul_div_cancel_right₀ _ ctx.γ_pos.ne']
  rw [hconst] at hlip
  simpa only [ctx.proj_def] using hlip

/-- Normal-cone quadratic inequality for points on `ctx.manifoldSet` with reach lower bound
`2 * ctx.γ`. -/
theorem inner_normal_le {x y v : V} (hx : x ∈ ctx.manifoldSet) (hy : y ∈ ctx.manifoldSet)
    (hv : v ∈ Metric.federerNormalCone ctx.manifoldSet x) :
    ⟪v, y - x⟫ ≤ (‖v‖ / (4 * ctx.γ)) * ‖y - x‖ ^ 2 := by
  have hreach : ENNReal.ofReal (2 * ctx.γ) ≤ Metric.federerReachEdist ctx.manifoldSet := by
    rw [ctx.manifoldSet_def]
    exact ctx.le_federerReachEdist
  have h2 := (Metric.ofReal_le_federerReachEdist_iff_inner_le ctx.two_mul_γ_pos).mp hreach
    x hx y hy v hv
  have hconst : (‖v‖ / (2 * ctx.γ)) * ‖y - x‖ ^ 2 =
      2 * ((‖v‖ / (4 * ctx.γ)) * ‖y - x‖ ^ 2) := by
    ring
  linarith

/-- Componentwise nearest-point projection `ctx.projVec` is `2`-Lipschitz on the product
`ctx.γ`-tube in `PiLp 2`. -/
theorem norm_projVec_sub_le {n : ℕ} {x y : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, Metric.infDist (x i) ctx.manifoldSet ≤ ctx.γ)
    (hy : ∀ i, Metric.infDist (y i) ctx.manifoldSet ≤ ctx.γ) :
    ‖ctx.projVec x - ctx.projVec y‖ ≤ 2 * ‖x - y‖ := by
  have hsq : ‖ctx.projVec x - ctx.projVec y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := ctx.lipschitzOn_proj_tube (hx i) (hy i)
    have hisq := pow_le_pow_left₀ (norm_nonneg _) hi 2
    simpa only [PiLp.sub_apply, projVec_apply, mul_pow] using hisq
  exact le_of_sq_le_sq hsq (mul_nonneg zero_le_two (norm_nonneg _))

/-- Distance from `ctx.proj z` to any manifold point `y ∈ ctx.manifoldSet` is at most
`2 * ‖z - y‖`. -/
theorem norm_proj_sub_le_two_mul (z : V) {y : V} (hy : y ∈ ctx.manifoldSet) :
    ‖ctx.proj z - y‖ ≤ 2 * ‖z - y‖ := by
  have htri : ‖ctx.proj z - y‖ ≤ ‖ctx.proj z - z‖ + ‖z - y‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (ctx.proj z - z) (z - y)
  have hproj : ‖ctx.proj z - z‖ ≤ ‖z - y‖ := by
    rw [norm_sub_rev]
    exact ctx.norm_sub_proj_le z hy
  linarith

end ProximalSmoothness

end CompactSubmanifoldContext

/-! ### 2. Neighborhood Invariance under `generalPGStep` -/

section StayNeighborhood

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

private lemma row_sum_weights_pow_sub_inv {n : ℕ} [NeZero n]
    (net : DoublyStochasticNetwork n) (t : ℕ) (i : Fin n) :
    ∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Finset.sum_sub_distrib,
    sum_row_of_mem_doublyStochastic (net.weights_pow_mem_doublyStochastic t) i,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn, sub_self]

private lemma weighted_sum_sub_eucMean {W : Type*} [AddCommGroup W] [Module ℝ W]
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ)
    (x : PiLp 2 fun _ : Fin n ↦ W) (i : Fin n) :
    (∑ j : Fin n, (net.weights ^ t) i j • x j) - (n : ℝ)⁻¹ • ∑ j : Fin n, x j =
      ∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) • (x j - (n : ℝ)⁻¹ • ∑ k : Fin n, x k) := by
  have hzero : ∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) •
      ((n : ℝ)⁻¹ • ∑ k : Fin n, x k) = 0 := by
    rw [← Finset.sum_smul, row_sum_weights_pow_sub_inv net t i, zero_smul]
  calc (∑ j : Fin n, (net.weights ^ t) i j • x j) - (n : ℝ)⁻¹ • ∑ j : Fin n, x j
      = (∑ j : Fin n, (net.weights ^ t) i j • x j) -
          ∑ j : Fin n, (n : ℝ)⁻¹ • x j := by rw [Finset.smul_sum]
    _ = ∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) • x j := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
    _ = ∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) • x j -
          ∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) •
            ((n : ℝ)⁻¹ • ∑ k : Fin n, x k) := by rw [hzero, sub_zero]
    _ = ∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) •
          (x j - (n : ℝ)⁻¹ • ∑ k : Fin n, x k) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]

/-- Deviation of each weighted state `∑ j, (W^t) i j • x j` from `eucMean x` is bounded by
`Real.sqrt n * net.secondLargestSV ^ t * ctx.diam`. -/
theorem norm_weights_pow_mul_sub_eucMean_le
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {x : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet) (i : Fin n) :
    ‖(∑ j : Fin n, (net.weights ^ t) i j • x j) - eucMean x‖ ≤
      Real.sqrt n * net.secondLargestSV ^ t * ctx.diam := by
  rw [eucMean_def, weighted_sum_sub_eucMean net t x i]
  calc ‖∑ j : Fin n, ((net.weights ^ t) i j - (n : ℝ)⁻¹) •
          (x j - (n : ℝ)⁻¹ • ∑ k : Fin n, x k)‖
      ≤ ∑ j : Fin n, ‖((net.weights ^ t) i j - (n : ℝ)⁻¹) •
          (x j - (n : ℝ)⁻¹ • ∑ k : Fin n, x k)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹| * ‖x j - eucMean x‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, ← eucMean_def]
    _ ≤ ∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹| * ctx.diam :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (ctx.norm_sub_eucMean_le_diam hx j) (abs_nonneg _)
    _ = (∑ j : Fin n, |(net.weights ^ t) i j - (n : ℝ)⁻¹|) * ctx.diam := by
        rw [← Finset.sum_mul]
    _ ≤ Real.sqrt n * net.secondLargestSV ^ t * ctx.diam :=
        mul_le_mul_of_nonneg_right (net.sum_abs_weights_pow_sub_inv_le ht i) ctx.diam_nonneg

/-- Invariance of `ctx.neighborhood` and `ctx.γ`-tube membership of pre-projection iterates
under `generalPGStep`, assuming explicit mixing and perturbation bounds. -/
theorem stay_neighborhood_of_bound
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {α B : ℝ} (hα : 0 ≤ α)
    {x u : PiLp 2 fun _ : Fin n ↦ V}
    (hx : x ∈ ctx.neighborhood) (hu : ∀ i, ‖u i‖ ≤ B)
    (hαB : α * B ≤ ctx.γ / 24)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24) :
    (∀ i : Fin n,
      Metric.infDist ((∑ j : Fin n, (net.weights ^ t) i j • x j) - α • u i)
        ctx.manifoldSet ≤ ctx.γ) ∧
    generalPGStep ctx net t α x u ∈ ctx.neighborhood := by
  have hx_mem : ∀ i, x i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hx).1
  let δ : ℝ := Real.sqrt n * net.secondLargestSV ^ t * ctx.diam + α * B
  have hδ_le : δ ≤ ctx.γ / 12 := by
    dsimp only [δ]
    linarith
  have hdev : ∀ i : Fin n,
      ‖(∑ j : Fin n, (net.weights ^ t) i j • x j) - α • u i - eucMean x‖ ≤ δ := by
    intro i
    have hsplit : (∑ j : Fin n, (net.weights ^ t) i j • x j) - α • u i - eucMean x =
        ((∑ j : Fin n, (net.weights ^ t) i j • x j) - eucMean x) - α • u i := by
      abel
    rw [hsplit]
    calc ‖((∑ j : Fin n, (net.weights ^ t) i j • x j) - eucMean x) - α • u i‖
        ≤ ‖(∑ j : Fin n, (net.weights ^ t) i j • x j) - eucMean x‖ + ‖α • u i‖ :=
          norm_sub_le _ _
      _ ≤ Real.sqrt n * net.secondLargestSV ^ t * ctx.diam + α * B := by
          have hu_i : ‖α • u i‖ ≤ α * B := by
            rw [norm_smul, Real.norm_of_nonneg hα]
            exact mul_le_mul_of_nonneg_left (hu i) hα
          exact add_le_add (norm_weights_pow_mul_sub_eucMean_le ctx net ht hx_mem i) hu_i
  have htube : ∀ i : Fin n,
      Metric.infDist ((∑ j : Fin n, (net.weights ^ t) i j • x j) - α • u i)
        ctx.manifoldSet ≤ ctx.γ := by
    intro i
    let z : V := (∑ j : Fin n, (net.weights ^ t) i j • x j) - α • u i
    have hinf : Metric.infDist z ctx.manifoldSet ≤ ‖z - ctx.projMean x‖ := by
      simpa only [dist_eq_norm] using
        Metric.infDist_le_dist_of_mem (ctx.projMean_mem_manifoldSet x) (x := z)
    have htri : ‖z - ctx.projMean x‖ ≤ ‖z - eucMean x‖ + ‖eucMean x - ctx.projMean x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - eucMean x) (eucMean x - ctx.projMean x)
    have hmean := ctx.norm_eucMean_sub_projMean_le_half_γ hx
    have hzi : ‖z - eucMean x‖ ≤ δ := hdev i
    linarith [ctx.γ_pos]
  refine ⟨htube, ?_⟩
  rw [ctx.mem_neighborhood_iff]
  refine ⟨generalPGStep_mem_manifoldSet ctx net t α x u, fun i ↦ ?_⟩
  let xNext := generalPGStep ctx net t α x u
  have heuc_tube : Metric.infDist (eucMean x) ctx.manifoldSet ≤ ctx.γ :=
    (ctx.infDist_eucMean_le_half_γ hx).trans (by linarith [ctx.γ_pos])
  have hstep : ∀ j : Fin n, ‖xNext j - ctx.projMean x‖ ≤ 2 * δ := by
    intro j
    rw [show xNext j = ctx.proj ((∑ m : Fin n, (net.weights ^ t) j m • x m) - α • u j) from
      generalPGStep_apply ctx net t α x u j, ctx.projMean_def]
    exact (ctx.lipschitzOn_proj_tube (htube j) heuc_tube).trans
      (mul_le_mul_of_nonneg_left (hdev j) zero_le_two)
  have havg : ‖eucMean xNext - ctx.projMean x‖ ≤ 2 * δ := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have heq : eucMean xNext - ctx.projMean x =
        (n : ℝ)⁻¹ • ∑ j : Fin n, (xNext j - ctx.projMean x) := by
      rw [eucMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ n, smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (xNext j - ctx.projMean x)‖
        ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖xNext j - ctx.projMean x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (2 * δ) := by
          gcongr with j _
          exact hstep j
      _ = 2 * δ := by simp [← mul_assoc, inv_mul_cancel₀ hn]
  have hmean_diff : ‖ctx.projMean x - ctx.projMean xNext‖ ≤ 4 * δ := by
    rw [norm_sub_rev, ctx.projMean_def]
    have h2 := ctx.norm_proj_sub_le_two_mul (eucMean xNext) (ctx.projMean_mem_manifoldSet x)
    linarith
  have htri : ‖xNext i - ctx.projMean xNext‖ ≤
      ‖xNext i - ctx.projMean x‖ + ‖ctx.projMean x - ctx.projMean xNext‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (xNext i - ctx.projMean x) (ctx.projMean x - ctx.projMean xNext)
  have hi := hstep i
  linarith

/-- Logarithmic-threshold form of neighborhood invariance and `ctx.γ`-tube membership under
`generalPGStep`. -/
theorem stay_neighborhood
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {α B : ℝ}
    (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam) (hB : 0 < B)
    (hα0 : 0 ≤ α) (hα : α ≤ ctx.γ / (24 * B))
    (ht_log : ⌈Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))⌉ ≤ (t : ℤ))
    {x u : PiLp 2 fun _ : Fin n ↦ V}
    (hx : x ∈ ctx.neighborhood) (hu : ∀ i, ‖u i‖ ≤ B) :
    (∀ i : Fin n,
      Metric.infDist ((∑ j : Fin n, (net.weights ^ t) i j • x j) - α • u i)
        ctx.manifoldSet ≤ ctx.γ) ∧
    generalPGStep ctx net t α x u ∈ ctx.neighborhood := by
  have hn_pos : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hαB : α * B ≤ ctx.γ / 24 := by
    calc α * B ≤ (ctx.γ / (24 * B)) * B := mul_le_mul_of_nonneg_right hα hB.le
      _ = ctx.γ / 24 := by field_simp [hB.ne']
  have hc_pos : 0 < ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    div_pos ctx.γ_pos (mul_pos (mul_pos (by norm_num) hn_pos) hdiam)
  have hpow : net.secondLargestSV ^ t ≤ ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    net.ceil_logb_le_imp_pow_le hσ hc_pos ht_log
  have ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24 := by
    calc Real.sqrt n * net.secondLargestSV ^ t * ctx.diam
        ≤ Real.sqrt n * (ctx.γ / (24 * Real.sqrt n * ctx.diam)) * ctx.diam := by
          gcongr
      _ = ctx.γ / 24 := by field_simp [hn_pos.ne', hdiam.ne']
  exact stay_neighborhood_of_bound ctx net ht hα0 hx hu hαB ht_bound

end StayNeighborhood

/-! ### 3. One-Step Consensus Contraction for `generalPGStep` -/

section OneStepContraction

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

omit [FiniteDimensional ℝ V] in
/-- Centered Kronecker identity `(W^t ⊗ I) x - replicateVec (eucMean x) =
((W^t - J) ⊗ I) (x - replicateVec (eucMean x))`. -/
theorem kronIdMap_weights_pow_sub_replicate_eucMean
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ)
    (x : PiLp 2 fun _ : Fin n ↦ V) :
    Matrix.kronIdMap (net.weights ^ t) x - replicateVec (eucMean x) =
      Matrix.kronIdMap (net.weights ^ t - consensusAvgMatrix n)
        (x - replicateVec (eucMean x)) := by
  ext i
  simp only [PiLp.sub_apply, Matrix.kronIdMap_apply, replicateVec_apply, Matrix.sub_apply,
    consensusAvgMatrix_apply, eucMean_def]
  exact weighted_sum_sub_eucMean net t x i

/-- One-step consensus contraction inequality for `generalPGStep`. -/
theorem norm_generalPGStep_sub_projMean_le
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {α : ℝ} {x u : PiLp 2 fun _ : Fin n ↦ V}
    (hx : x ∈ ctx.neighborhood)
    (htube : ∀ i : Fin n,
      Metric.infDist ((∑ j : Fin n, (net.weights ^ t) i j • x j) - α • u i)
        ctx.manifoldSet ≤ ctx.γ) :
    ‖generalPGStep ctx net t α x u -
        replicateVec (ctx.projMean (generalPGStep ctx net t α x u))‖ ≤
      2 * net.secondLargestSV ^ t * ‖x - replicateVec (ctx.projMean x)‖ +
        2 * |α| * ‖u‖ := by
  let xNext := generalPGStep ctx net t α x u
  let y₁ : PiLp 2 fun _ : Fin n ↦ V := Matrix.kronIdMap (net.weights ^ t) x - α • u
  let y₂ : PiLp 2 fun _ : Fin n ↦ V := replicateVec (eucMean x)
  have hy₁_tube : ∀ i : Fin n, Metric.infDist (y₁ i) ctx.manifoldSet ≤ ctx.γ := by
    intro i
    simpa only [y₁, PiLp.sub_apply, Matrix.kronIdMap_apply, PiLp.smul_apply] using htube i
  have hy₂_tube : ∀ i : Fin n, Metric.infDist (y₂ i) ctx.manifoldSet ≤ ctx.γ := fun _ ↦ by
    simpa only [y₂, replicateVec_apply] using
      (ctx.infDist_eucMean_le_half_γ hx).trans (by linarith [ctx.γ_pos])
  have hrep : replicateVec (ctx.projMean x) = ctx.projVec y₂ := by
    ext i
    simp [y₂, ctx.projMean_def]
  have hdiff : y₁ - y₂ =
      Matrix.kronIdMap (net.weights ^ t - consensusAvgMatrix n) (x - y₂) - α • u := by
    calc y₁ - y₂ = (Matrix.kronIdMap (net.weights ^ t) x - y₂) - α • u := by
          dsimp only [y₁]; abel
      _ = Matrix.kronIdMap (net.weights ^ t - consensusAvgMatrix n) (x - y₂) - α • u := by
          rw [kronIdMap_weights_pow_sub_replicate_eucMean net t x]
  have hstep1 : ‖xNext - replicateVec (ctx.projMean xNext)‖ ≤
      ‖xNext - replicateVec (ctx.projMean x)‖ :=
    ctx.norm_replicate_projMean_sub_le xNext (ctx.projMean_mem_manifoldSet x)
  have hstep2 : ‖xNext - replicateVec (ctx.projMean x)‖ ≤ 2 * ‖y₁ - y₂‖ := by
    rw [hrep]
    simpa only [xNext, generalPGStep_def, y₁] using ctx.norm_projVec_sub_le hy₁_tube hy₂_tube
  have hstep3 : ‖y₁ - y₂‖ ≤
      net.secondLargestSV ^ t * ‖x - replicateVec (ctx.projMean x)‖ + |α| * ‖u‖ := by
    rw [hdiff]
    calc ‖Matrix.kronIdMap (net.weights ^ t - consensusAvgMatrix n) (x - y₂) - α • u‖
        ≤ ‖Matrix.kronIdMap (net.weights ^ t - consensusAvgMatrix n) (x - y₂)‖ + ‖α • u‖ :=
          norm_sub_le _ _
      _ ≤ net.secondLargestSV ^ t * ‖x - y₂‖ + |α| * ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact net.norm_kronIdMap_weights_pow_sub_le ht (x - y₂)
      _ ≤ net.secondLargestSV ^ t * ‖x - replicateVec (ctx.projMean x)‖ + |α| * ‖u‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (CompactSubmanifoldContext.norm_sub_replicateVec_eucMean_le x (ctx.projMean x))
              (pow_nonneg net.secondLargestSV_nonneg t))
            le_rfl
  linarith

end OneStepContraction

/-! ### 4. Linear Convergence of Pure Projected Consensus Gradient Descent -/

section LinearConvergence

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

/-- Neighborhood invariance and linear one-step consensus contraction for `consensusPGSeq`
under the explicit mixing bound `Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24`. -/
theorem consensusPGSeq_linear_convergence_of_bound
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24) :
    (∀ k : ℕ, consensusPGSeq ctx net t x₀ k ∈ ctx.neighborhood) ∧
    (∀ k : ℕ,
      ‖consensusPGSeq ctx net t x₀ (k + 1) -
          replicateVec (ctx.projMean (consensusPGSeq ctx net t x₀ (k + 1)))‖ ≤
        (2 * net.secondLargestSV ^ t) *
          ‖consensusPGSeq ctx net t x₀ k -
            replicateVec (ctx.projMean (consensusPGSeq ctx net t x₀ k))‖) := by
  have hstay : ∀ k : ℕ,
      consensusPGSeq ctx net t x₀ k ∈ ctx.neighborhood ∧
      (∀ i : Fin n,
        Metric.infDist ((∑ j : Fin n, (net.weights ^ t) i j • consensusPGSeq ctx net t x₀ k j) -
          (0 : ℝ) • (0 : PiLp 2 fun _ : Fin n ↦ V) i) ctx.manifoldSet ≤ ctx.γ) := by
    intro k
    induction k with
    | zero =>
      have h0 := stay_neighborhood_of_bound ctx net ht (le_refl (0 : ℝ)) (B := 0) (u := 0)
        hx₀ (fun _ ↦ by simp) (by linarith [ctx.γ_pos]) ht_bound
      exact ⟨by simpa only [consensusPGSeq_zero] using hx₀,
        by simpa only [consensusPGSeq_zero] using h0.1⟩
    | succ k ih =>
      have hk := stay_neighborhood_of_bound ctx net ht (le_refl (0 : ℝ)) (B := 0) (u := 0)
        ih.1 (fun _ ↦ by simp) (by linarith [ctx.γ_pos]) ht_bound
      have hnext : consensusPGSeq ctx net t x₀ (k + 1) ∈ ctx.neighborhood := by
        simpa only [consensusPGSeq_succ] using hk.2
      have hnext_tube := (stay_neighborhood_of_bound ctx net ht (le_refl (0 : ℝ)) (B := 0) (u := 0)
        hnext (fun _ ↦ by simp) (by linarith [ctx.γ_pos]) ht_bound).1
      exact ⟨hnext, hnext_tube⟩
  refine ⟨fun k ↦ (hstay k).1, fun k ↦ ?_⟩
  rw [consensusPGSeq_succ]
  have hstep := norm_generalPGStep_sub_projMean_le ctx net ht (hstay k).1 (hstay k).2
  simpa only [abs_zero, mul_zero, norm_zero, add_zero] using hstep

/-- Iterated geometric consensus-error bound for `consensusPGSeq`. -/
theorem consensusPGSeq_dist_le_pow
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24) (k : ℕ) :
    ‖consensusPGSeq ctx net t x₀ k -
        replicateVec (ctx.projMean (consensusPGSeq ctx net t x₀ k))‖ ≤
      (2 * net.secondLargestSV ^ t) ^ k * ‖x₀ - replicateVec (ctx.projMean x₀)‖ := by
  have hstep := (consensusPGSeq_linear_convergence_of_bound ctx net ht hx₀ ht_bound).2
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖consensusPGSeq ctx net t x₀ (k + 1) -
            replicateVec (ctx.projMean (consensusPGSeq ctx net t x₀ (k + 1)))‖
        ≤ (2 * net.secondLargestSV ^ t) *
            ‖consensusPGSeq ctx net t x₀ k -
              replicateVec (ctx.projMean (consensusPGSeq ctx net t x₀ k))‖ := hstep k
      _ ≤ (2 * net.secondLargestSV ^ t) *
            ((2 * net.secondLargestSV ^ t) ^ k * ‖x₀ - replicateVec (ctx.projMean x₀)‖) :=
          mul_le_mul_of_nonneg_left ih
            (mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t))
      _ = (2 * net.secondLargestSV ^ t) ^ (k + 1) * ‖x₀ - replicateVec (ctx.projMean x₀)‖ := by
          rw [pow_succ']
          ring

/-- Under `2 * net.secondLargestSV ^ t < 1`, the consensus error of `consensusPGSeq` converges
to `0`. -/
theorem consensusPGSeq_tendsto_zero
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hρ : 2 * net.secondLargestSV ^ t < 1) :
    Filter.Tendsto
      (fun k : ℕ ↦ ‖consensusPGSeq ctx net t x₀ k -
        replicateVec (ctx.projMean (consensusPGSeq ctx net t x₀ k))‖)
      Filter.atTop (nhds 0) := by
  have hρ0 : 0 ≤ 2 * net.secondLargestSV ^ t :=
    mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
  have hpow_lim : Filter.Tendsto
      (fun k : ℕ ↦ (2 * net.secondLargestSV ^ t) ^ k * ‖x₀ - replicateVec (ctx.projMean x₀)‖)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).mul_const
        ‖x₀ - replicateVec (ctx.projMean x₀)‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (consensusPGSeq_dist_le_pow ctx net ht hx₀ ht_bound) hpow_lim

/-- Locally linear convergence of pure projected consensus gradient descent under the
logarithmic communication-round threshold. -/
theorem consensusPGSeq_linear_convergence
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t)
    (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_log :
      max ⌈Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))⌉
        ⌈Real.logb net.secondLargestSV (1 / 2)⌉ < (t : ℤ)) :
    2 * net.secondLargestSV ^ t < 1 ∧
    (∀ k : ℕ, consensusPGSeq ctx net t x₀ k ∈ ctx.neighborhood) ∧
    (∀ k : ℕ,
      ‖consensusPGSeq ctx net t x₀ (k + 1) -
          replicateVec (ctx.projMean (consensusPGSeq ctx net t x₀ (k + 1)))‖ ≤
        (2 * net.secondLargestSV ^ t) *
          ‖consensusPGSeq ctx net t x₀ k -
            replicateVec (ctx.projMean (consensusPGSeq ctx net t x₀ k))‖) := by
  have hn_pos : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hlog₁ : ⌈Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))⌉ ≤ (t : ℤ) :=
    le_of_lt ((le_max_left _ _).trans_lt ht_log)
  have hlog₂ : ⌈Real.logb net.secondLargestSV (1 / 2)⌉ < (t : ℤ) :=
    (le_max_right _ _).trans_lt ht_log
  have hρ : 2 * net.secondLargestSV ^ t < 1 := by
    have hlt_real : Real.logb net.secondLargestSV (1 / 2) < (t : ℝ) :=
      (Int.le_ceil _).trans_lt (by exact_mod_cast hlog₂)
    have hhalf := net.logb_lt_imp_pow_lt hσ (by norm_num : (0 : ℝ) < 1 / 2) hlt_real
    linarith
  have hc_pos : 0 < ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    div_pos ctx.γ_pos (mul_pos (mul_pos (by norm_num) hn_pos) hdiam)
  have hpow : net.secondLargestSV ^ t ≤ ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    net.ceil_logb_le_imp_pow_le hσ hc_pos hlog₁
  have ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24 := by
    calc Real.sqrt n * net.secondLargestSV ^ t * ctx.diam
        ≤ Real.sqrt n * (ctx.γ / (24 * Real.sqrt n * ctx.diam)) * ctx.diam := by
          gcongr
      _ = ctx.γ / 24 := by field_simp [hn_pos.ne', hdiam.ne']
  have hconv := consensusPGSeq_linear_convergence_of_bound ctx net ht hx₀ ht_bound
  exact ⟨hρ, hconv.1, hconv.2⟩

end LinearConvergence

/-! ### 5. Scalar Linear-Recurrence Telescoping Helpers -/

section LinearRecurrence

/-- Squared-sum telescoping bound for a nonnegative scalar linear contraction recurrence
`a (k + 1) ≤ ρ * a k + b k` with `0 ≤ ρ < 1`. -/
theorem sum_sq_le_of_linear_rec {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hrec : ∀ k, a (k + 1) ≤ ρ * a k + b k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), a k ^ 2 ≤
      (1 / (1 - ρ)) * a 0 ^ 2 + (1 / (1 - ρ) ^ 2) * ∑ k ∈ Finset.range K, b k ^ 2 := by
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hstep : ∀ k, a (k + 1) ^ 2 ≤ ρ * a k ^ 2 + (1 / (1 - ρ)) * b k ^ 2 := by
    intro k
    have hsq1 : a (k + 1) ^ 2 ≤ (ρ * a k + b k) ^ 2 :=
      pow_le_pow_left₀ (ha (k + 1)) (hrec k) 2
    have hsq2 : (ρ * a k + b k) ^ 2 ≤ ρ * a k ^ 2 + (1 / (1 - ρ)) * b k ^ 2 := by
      have hdiff : ρ * a k ^ 2 + (1 / (1 - ρ)) * b k ^ 2 - (ρ * a k + b k) ^ 2 =
          (ρ / (1 - ρ)) * ((1 - ρ) * a k - b k) ^ 2 := by
        field_simp [hr.ne']
        ring
      have hnn : 0 ≤ (ρ / (1 - ρ)) * ((1 - ρ) * a k - b k) ^ 2 :=
        mul_nonneg (div_nonneg hρ0 hr.le) (sq_nonneg _)
      linarith
    exact hsq1.trans hsq2
  have hsum_step : ∑ k ∈ Finset.range K, a (k + 1) ^ 2 ≤
      ρ * (∑ k ∈ Finset.range K, a k ^ 2) +
        (1 / (1 - ρ)) * ∑ k ∈ Finset.range K, b k ^ 2 := by
    calc ∑ k ∈ Finset.range K, a (k + 1) ^ 2
        ≤ ∑ k ∈ Finset.range K, (ρ * a k ^ 2 + (1 / (1 - ρ)) * b k ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ρ * (∑ k ∈ Finset.range K, a k ^ 2) +
            (1 / (1 - ρ)) * ∑ k ∈ Finset.range K, b k ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hshift : ∑ k ∈ Finset.range (K + 1), a k ^ 2 =
      a 0 ^ 2 + ∑ k ∈ Finset.range K, a (k + 1) ^ 2 :=
    (Finset.sum_range_succ' (fun k ↦ a k ^ 2) K).trans (add_comm _ _)
  have hprefix : ∑ k ∈ Finset.range K, a k ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), a k ^ 2 := by
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (a K)]
  have hcomb : (1 - ρ) * ∑ k ∈ Finset.range (K + 1), a k ^ 2 ≤
      a 0 ^ 2 + (1 / (1 - ρ)) * ∑ k ∈ Finset.range K, b k ^ 2 := by
    have hmul : ρ * ∑ k ∈ Finset.range K, a k ^ 2 ≤
        ρ * ∑ k ∈ Finset.range (K + 1), a k ^ 2 :=
      mul_le_mul_of_nonneg_left hprefix hρ0
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hr.le
  rw [mul_div_cancel_left₀ _ hr.ne'] at hdiv
  calc ∑ k ∈ Finset.range (K + 1), a k ^ 2
      ≤ (a 0 ^ 2 + (1 / (1 - ρ)) * ∑ k ∈ Finset.range K, b k ^ 2) / (1 - ρ) := hdiv
    _ = (1 / (1 - ρ)) * a 0 ^ 2 + (1 / (1 - ρ) ^ 2) * ∑ k ∈ Finset.range K, b k ^ 2 := by
        field_simp [hr.ne']

/-- Squared-sum telescoping bound with constants `2 / (1 - ρ ^ 2)` and `2 / (1 - ρ) ^ 2`. -/
theorem sum_sq_le_of_linear_rec_paper {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hrec : ∀ k, a (k + 1) ≤ ρ * a k + b k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), a k ^ 2 ≤
      (2 / (1 - ρ ^ 2)) * a 0 ^ 2 + (2 / (1 - ρ) ^ 2) * ∑ k ∈ Finset.range K, b k ^ 2 := by
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hr2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hc1 : 1 / (1 - ρ) ≤ 2 / (1 - ρ ^ 2) := by
    rw [div_le_div_iff₀ hr hr2]
    nlinarith
  have hc2 : 1 / (1 - ρ) ^ 2 ≤ 2 / (1 - ρ) ^ 2 := by
    gcongr
    norm_num
  have hbase := sum_sq_le_of_linear_rec hρ0 hρ1 ha hrec K
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, b k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact hbase.trans (add_le_add
    (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hc2 hsum_nn))

/-- Uniform bound for a scalar linear contraction recurrence `a (k + 1) ≤ ρ * a k + B` with
constant nonnegative forcing `B`. -/
theorem linear_rec_bound_const {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    {a : ℕ → ℝ} (hrec : ∀ k, a (k + 1) ≤ ρ * a k + B) (k : ℕ) :
    a k ≤ ρ ^ k * a 0 + B / (1 - ρ) := by
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    linarith [div_nonneg hB hr.le]
  | succ k ih =>
    have hstep : a (k + 1) ≤ ρ * (ρ ^ k * a 0 + B / (1 - ρ)) + B :=
      (hrec k).trans (by gcongr)
    have hident : ρ * (ρ ^ k * a 0 + B / (1 - ρ)) + B = ρ ^ (k + 1) * a 0 + B / (1 - ρ) := by
      rw [pow_succ']
      field_simp [hr.ne']
      ring
    linarith

end LinearRecurrence

end Papers.arxiv_2304_08241
