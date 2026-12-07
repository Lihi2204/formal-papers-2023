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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence Analysis of DPRGD

This module formalizes the neighborhood invariance, consensus error rates, sufficient decrease
estimate, and $O(K^{-1/2})$ stationarity convergence rate for the Decentralized Projected
Riemannian Gradient Descent (DPRGD) algorithm in Section 5.2 of Kangkang Deng and Jiang Hu,
"Decentralized projected Riemannian gradient method for smooth optimization on compact
submanifolds" (`arXiv:2304.08241`), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_08241.dprgdSeq_stay_and_consensus_of_bound`,
  `Papers.arxiv_2304_08241.dprgdSeq_stay_and_consensus_of_log`:
  neighborhood invariance and one-step consensus contraction for `dprgdSeq` (`lemma:dpg:consensus`).
* `Papers.arxiv_2304_08241.SmoothDecentralizedProblem.dprgdAlpha_div_succ_le_sqrt_two`,
  `Papers.arxiv_2304_08241.SmoothDecentralizedProblem.minAlpha_div_succ_le_sqrt_two`:
  step-size ratio bounds `α k / α (k + 1) ≤ √2`.
* `Papers.arxiv_2304_08241.dprgd_consensus_rate`,
  `Papers.arxiv_2304_08241.dprgd_consensus_rate_of_ge`,
  `Papers.arxiv_2304_08241.dprgd_consensus_rate_minAlpha`:
  $O(\alpha_k^2)$ consensus error bounds (`lem:consensus`).
* `Papers.arxiv_2304_08241.dprgdG1`, `Papers.arxiv_2304_08241.dprgdG2`,
  `Papers.arxiv_2304_08241.dprgd_descent_of_consensus`:
  sufficient decrease inequality for DPRGD (`them:dpg`).
* `Papers.arxiv_2304_08241.dprgd_convergence_of_bound`,
  `Papers.arxiv_2304_08241.dprgd_convergence`,
  `Papers.arxiv_2304_08241.dprgd_isEpsStationary_of_bound`,
  `Papers.arxiv_2304_08241.dprgd_isEpsStationary`:
  $O(1/K)$ consensus and $O(1/\sqrt{K+1})$ stationarity convergence (`thm:dprgd`).

## Source correspondence

Corresponds to `arXiv-article.tex`:
* Sec. 5.1 (`\label{thm:dprgd}` L739-746): `dprgd_convergence`, `dprgd_isEpsStationary`.
* Sec. 5.2 (`\label{lemma:dpg:consensus}` L830-855): `dprgdSeq_stay_and_consensus_of_bound`,
  `dprgdSeq_stay_and_consensus_of_log`.
* Sec. 5.2 (`\label{lem:consensus}` L861-883): `dprgd_consensus_rate`,
  `dprgd_consensus_rate_of_ge`, `dprgd_consensus_rate_minAlpha`.
* Sec. 5.2 (`\label{them:dpg}` L886-987): `dprgdG1`, `dprgdG2`, `dprgd_descent_of_consensus`.
* Sec. 5.2 (L995-1011): `dprgd_convergence_of_bound`, `dprgd_isEpsStationary_of_bound`.

## Formalization Notes

* In `\label{lem:consensus}` (L862) the step size is written
  `min {γ / (24 L), 1 / √(k + 1)}` whereas `\label{thm:dprgd}` (L740) and `\label{them:dpg}`
  (L887) write `(1 / √(k + 1)) * min {γ / (24 L), 1}`. Both step-size choices are formalized here.
* In `\label{lem:consensus}` (L866), `C` cannot be chosen independently of `L` when
  `1 < γ / (24 L)` and `x₀` is non-consensus; `dprgd_consensus_rate_of_ge` gives an explicit
  `(L, n)`-independent constant when `γ / (24 L) ≤ 1` or `x₀` is a consensus vector, while
  `dprgd_consensus_rate` proves the general `∃ C, 32 ≤ C ∧ ...` bound.
* In `\label{lem:consensus}` (L879), the inequality omits `α k / α (k + 1)` on the `a k` term;
  here the consensus rate is proved directly by unrolling the geometric recurrence for any
  `2 * σ₂ ^ t < 1` without additional restrictions on `σ₂ ^ t`.
* In `\label{them:dpg}` (L979), `α_k ≤ 1 / (4 L)` is stated in the proof although `α_0` can
  exceed `1 / (4 L)` when `1 / (4 L) < γ / (24 L)`; the descent bound holds unconditionally
  for `16 ≤ C` by absorbing the excess `2 L α_k^2 ‖gHat_k‖^2 ≤ 8 L^4 α_k^3 ≤ (C / 2) L^4 α_k^3`.
-/

public section

namespace Papers.arxiv_2304_08241

open Filter Matrix Metric Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Logarithmic Threshold & Step-Size Ratio Helpers -/

section Helpers

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

private lemma ht_bound_of_log
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) {t : ℕ}
    (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    (ht_log : ⌈Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))⌉ ≤ (t : ℤ)) :
    Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24 := by
  have hn_pos : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hc_pos : 0 < ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    div_pos ctx.γ_pos (mul_pos (mul_pos (by norm_num) hn_pos) hdiam)
  have hpow : net.secondLargestSV ^ t ≤ ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    net.ceil_logb_le_imp_pow_le hσ hc_pos ht_log
  calc Real.sqrt n * net.secondLargestSV ^ t * ctx.diam
      ≤ Real.sqrt n * (ctx.γ / (24 * Real.sqrt n * ctx.diam)) * ctx.diam := by gcongr
    _ = ctx.γ / 24 := by field_simp [hn_pos.ne', hdiam.ne']

private lemma rho_lt_one_of_log
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) {t : ℕ}
    (hσ : 0 < net.secondLargestSV)
    (ht_log : ⌈Real.logb net.secondLargestSV (1 / 2 : ℝ)⌉ < (t : ℤ)) :
    2 * net.secondLargestSV ^ t < 1 := by
  have hlt_real : Real.logb net.secondLargestSV (1 / 2) < (t : ℝ) :=
    (Int.le_ceil _).trans_lt (by exact_mod_cast ht_log)
  have hhalf := net.logb_lt_imp_pow_lt hσ (by norm_num : (0 : ℝ) < 1 / 2) hlt_real
  linarith

/-- For any `k`, `prob.dprgdAlpha k * prob.L ≤ ctx.γ / 24` (including `prob.L = 0`). -/
theorem SmoothDecentralizedProblem.dprgdAlpha_mul_L_le_div24
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (k : ℕ) :
    prob.dprgdAlpha k * prob.L ≤ ctx.γ / 24 := by
  rcases eq_or_lt_of_le prob.L_nonneg with hL0 | hLpos
  · rw [← hL0, mul_zero]
    exact div_nonneg ctx.γ_pos.le (by norm_num)
  · calc prob.dprgdAlpha k * prob.L
        ≤ (ctx.γ / (24 * prob.L)) * prob.L :=
          mul_le_mul_of_nonneg_right (prob.dprgdAlpha_le_div24 hLpos k) prob.L_nonneg
      _ = ctx.γ / 24 := by field_simp [hLpos.ne']

/-- Step-size ratio bound `prob.dprgdAlpha k / prob.dprgdAlpha (k + 1) ≤ Real.sqrt 2`. -/
theorem SmoothDecentralizedProblem.dprgdAlpha_div_succ_le_sqrt_two
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (hL : 0 < prob.L) (k : ℕ) :
    prob.dprgdAlpha k / prob.dprgdAlpha (k + 1) ≤ Real.sqrt 2 := by
  have hc_pos : 0 < min (ctx.γ / (24 * prob.L)) 1 :=
    lt_min (div_pos ctx.γ_pos (mul_pos (by norm_num) hL)) zero_lt_one
  have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  have hratio : prob.dprgdAlpha k / prob.dprgdAlpha (k + 1) =
      Real.sqrt ((k : ℝ) + 2) / Real.sqrt ((k : ℝ) + 1) := by
    rw [prob.dprgdAlpha_def, prob.dprgdAlpha_def, hcast]
    field_simp [hc_pos.ne', hs1.ne', hs2.ne']
  rw [hratio, div_le_iff₀ hs1, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Step-size ratio bound for `min (ctx.γ / (24 * prob.L)) (Real.sqrt ((k : ℝ) + 1))⁻¹`. -/
theorem SmoothDecentralizedProblem.minAlpha_div_succ_le_sqrt_two
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (hL : 0 < prob.L) (k : ℕ) :
    min (ctx.γ / (24 * prob.L)) (Real.sqrt ((k : ℝ) + 1))⁻¹ /
      min (ctx.γ / (24 * prob.L)) (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1))⁻¹ ≤ Real.sqrt 2 := by
  set c : ℝ := ctx.γ / (24 * prob.L)
  set a : ℝ := (Real.sqrt ((k : ℝ) + 1))⁻¹
  set b : ℝ := (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1))⁻¹
  have hc_pos : 0 < c := div_pos ctx.γ_pos (mul_pos (by norm_num) hL)
  have hb_pos : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hmin_pos : 0 < min c b := lt_min hc_pos hb_pos
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hab : a ≤ Real.sqrt 2 * b := by
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [a, b]
    rw [hcast, inv_eq_one_div, inv_eq_one_div, mul_one_div (Real.sqrt 2),
      div_le_div_iff₀ hs1 hs2, one_mul, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [div_le_iff₀ hmin_pos, mul_min_of_nonneg _ _ (Real.sqrt_nonneg 2)]
  exact le_min ((min_le_left c a).trans (le_mul_of_one_le_left hc_pos.le h1_le_sqrt2))
    ((min_le_right c a).trans hab)

end Helpers

/-! ### 2. Lemma `lemma:dpg:consensus`: Neighborhood Invariance and Consensus Contraction -/

section ConsensusContraction

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

/-- Neighborhood invariance and one-step consensus contraction for `dprgdSeq`
(`Lemma \label{lemma:dpg:consensus}`). -/
theorem dprgdSeq_stay_and_consensus_of_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (α : ℕ → ℝ) {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hα : ∀ k : ℕ, 0 ≤ α k ∧ α k * prob.L ≤ ctx.γ / 24) :
    (∀ k : ℕ, dprgdSeq prob net t α x₀ k ∈ ctx.neighborhood) ∧
    (∀ k : ℕ,
      ‖dprgdSeq prob net t α x₀ (k + 1) -
          replicateVec (ctx.projMean (dprgdSeq prob net t α x₀ (k + 1)))‖ ≤
        2 * net.secondLargestSV ^ t *
          ‖dprgdSeq prob net t α x₀ k -
            replicateVec (ctx.projMean (dprgdSeq prob net t α x₀ k))‖ +
          2 * Real.sqrt n * α k * prob.L) := by
  let x := dprgdSeq prob net t α x₀
  have hstay : ∀ k : ℕ, x k ∈ ctx.neighborhood ∧
      ∀ i : Fin n,
        Metric.infDist ((∑ j : Fin n, (net.weights ^ t) i j • x k j) -
          α k • prob.gradVec (x k) i) ctx.manifoldSet ≤ ctx.γ := by
    intro k
    induction k with
    | zero =>
      have hx_mem : ∀ i, x₀ i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hx₀).1
      have hu : ∀ i, ‖prob.gradVec x₀ i‖ ≤ prob.L := fun i ↦ by
        rw [prob.gradVec_apply]
        exact (prob.norm_riemGrad_le (hx_mem i)).trans prob.LG_le_L
      have h0 := stay_neighborhood_of_bound ctx net ht (hα 0).1 hx₀ hu (hα 0).2 ht_bound
      exact ⟨by simpa only [x, dprgdSeq_zero] using hx₀,
        by simpa only [x, dprgdSeq_zero] using h0.1⟩
    | succ k ih =>
      have hstep := stay_neighborhood_of_bound ctx net ht (hα k).1 ih.1
        (fun i ↦ by
          rw [prob.gradVec_apply]
          exact (prob.norm_riemGrad_le ((ctx.mem_neighborhood_iff.mp ih.1).1 i)).trans prob.LG_le_L)
        (hα k).2 ht_bound
      have hx_next : x (k + 1) ∈ ctx.neighborhood := by
        simpa only [x, dprgdSeq_succ] using hstep.2
      have hx_next_mem : ∀ i, x (k + 1) i ∈ ctx.manifoldSet :=
        (ctx.mem_neighborhood_iff.mp hx_next).1
      have htube := (stay_neighborhood_of_bound ctx net ht (hα (k + 1)).1 hx_next
        (fun i ↦ by
          rw [prob.gradVec_apply]
          exact (prob.norm_riemGrad_le (hx_next_mem i)).trans prob.LG_le_L)
        (hα (k + 1)).2 ht_bound).1
      exact ⟨hx_next, htube⟩
  refine ⟨fun k ↦ (hstay k).1, fun k ↦ ?_⟩
  have hcont := norm_generalPGStep_sub_projMean_le ctx net ht (hstay k).1 (hstay k).2
  change ‖x (k + 1) - replicateVec (ctx.projMean (x (k + 1)))‖ ≤
      2 * net.secondLargestSV ^ t * ‖x k - replicateVec (ctx.projMean (x k))‖ +
        2 * Real.sqrt n * α k * prob.L
  have hstep_eq : generalPGStep ctx net t (α k) (x k) (prob.gradVec (x k)) = x (k + 1) := by
    simp only [x, dprgdSeq_succ]
  rw [hstep_eq] at hcont
  have hgrad : ‖prob.gradVec (x k)‖ ≤ Real.sqrt n * prob.L :=
    (prob.norm_gradVec_le (ctx.mem_neighborhood_iff.mp (hstay k).1).1).trans
      (mul_le_mul_of_nonneg_left prob.LG_le_L (Real.sqrt_nonneg n))
  rw [abs_of_nonneg (hα k).1] at hcont
  have hmul : 2 * α k * ‖prob.gradVec (x k)‖ ≤ 2 * Real.sqrt n * α k * prob.L := by
    calc 2 * α k * ‖prob.gradVec (x k)‖
        ≤ 2 * α k * (Real.sqrt n * prob.L) :=
          mul_le_mul_of_nonneg_left hgrad (mul_nonneg zero_le_two (hα k).1)
      _ = 2 * Real.sqrt n * α k * prob.L := by ring
  linarith

/-- Logarithmic-threshold version of `dprgdSeq_stay_and_consensus_of_bound`
(`Lemma \label{lemma:dpg:consensus}`). -/
theorem dprgdSeq_stay_and_consensus_of_log
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (α : ℕ → ℝ)
    (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_log : ⌈Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))⌉ ≤ (t : ℤ))
    (hα : ∀ k : ℕ, 0 ≤ α k ∧ α k * prob.L ≤ ctx.γ / 24) :
    (∀ k : ℕ, dprgdSeq prob net t α x₀ k ∈ ctx.neighborhood) ∧
    (∀ k : ℕ,
      ‖dprgdSeq prob net t α x₀ (k + 1) -
          replicateVec (ctx.projMean (dprgdSeq prob net t α x₀ (k + 1)))‖ ≤
        2 * net.secondLargestSV ^ t *
          ‖dprgdSeq prob net t α x₀ k -
            replicateVec (ctx.projMean (dprgdSeq prob net t α x₀ k))‖ +
          2 * Real.sqrt n * α k * prob.L) :=
  dprgdSeq_stay_and_consensus_of_bound prob net ht α hx₀
    (ht_bound_of_log ctx net hσ hdiam ht_log) hα

/-- Instantiation of `dprgdSeq_stay_and_consensus_of_bound` for `prob.dprgdAlpha`
(valid for any `0 ≤ prob.L`, including `prob.L = 0`). -/
theorem dprgdSeq_stay_and_consensus_dprgdAlpha_of_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24) :
    (∀ k : ℕ, dprgdSeq prob net t prob.dprgdAlpha x₀ k ∈ ctx.neighborhood) ∧
    (∀ k : ℕ,
      ‖dprgdSeq prob net t prob.dprgdAlpha x₀ (k + 1) -
          replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ (k + 1)))‖ ≤
        2 * net.secondLargestSV ^ t *
          ‖dprgdSeq prob net t prob.dprgdAlpha x₀ k -
            replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ k))‖ +
          2 * Real.sqrt n * prob.dprgdAlpha k * prob.L) :=
  dprgdSeq_stay_and_consensus_of_bound prob net ht prob.dprgdAlpha hx₀ ht_bound
    fun k ↦ ⟨prob.dprgdAlpha_nonneg k, prob.dprgdAlpha_mul_L_le_div24 k⟩

end ConsensusContraction

/-! ### 3. Lemma `lem:consensus`: Scaled Consensus Rate -/

section ConsensusRate

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

private lemma sum_nat_succ_mul_pow_ident (ρ : ℝ) (M : ℕ) :
    (1 - ρ) ^ 2 * ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * ρ ^ m =
      1 - ((M : ℝ) + 1) * ρ ^ M + (M : ℝ) * ρ ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ _ (M + 1), pow_succ _ M]
    ring

private lemma sum_nat_succ_mul_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * ρ ^ m ≤ 1 / (1 - ρ) ^ 2 := by
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hr2 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos hr
  have hid := sum_nat_succ_mul_pow_ident ρ M
  have hle1 : 1 - ((M : ℝ) + 1) * ρ ^ M + (M : ℝ) * ρ ^ (M + 1) ≤ 1 := by
    have hdiff : ((M : ℝ) + 1) * ρ ^ M - (M : ℝ) * ρ ^ (M + 1) =
        ρ ^ M * ((M : ℝ) * (1 - ρ) + 1) := by rw [pow_succ]; ring
    have hnn : 0 ≤ ρ ^ M * ((M : ℝ) * (1 - ρ) + 1) :=
      mul_nonneg (pow_nonneg hρ0 M) (by positivity)
    linarith
  exact (le_div_iff₀' hr2).mpr (by linarith)

private lemma nat_succ_mul_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ((k : ℝ) + 1) * ρ ^ k ≤ 1 / (1 - ρ) ^ 2 :=
  (Finset.single_le_sum (f := fun m : ℕ ↦ ((m : ℝ) + 1) * ρ ^ m)
    (fun m _ ↦ mul_nonneg (by positivity) (pow_nonneg hρ0 m))
    (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (sum_nat_succ_mul_pow_le hρ0 hρ1 (k + 1))

private lemma linear_rec_unroll {ρ C : ℝ} (hρ0 : 0 ≤ ρ) {d α : ℕ → ℝ}
    (hrec : ∀ k, d (k + 1) ≤ ρ * d k + C * α k) (k : ℕ) :
    d k ≤ ρ ^ k * d 0 + C * ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * α l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (hrec k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hρ0) le_rfl)
    have hsum_eq : ∑ l ∈ Finset.range (k + 1), ρ ^ (k - l) * α l =
        ρ * (∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * α l) + α k := by
      rw [Finset.sum_range_succ, tsub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      have hexp : k - l = (k - 1 - l) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    calc d (k + 1)
        ≤ ρ * (ρ ^ k * d 0 + C * ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * α l) + C * α k := hstep
      _ = ρ ^ (k + 1) * d 0 + C * (ρ * ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * α l + α k) := by
          rw [pow_succ']; ring
      _ = ρ ^ (k + 1) * d 0 + C * ∑ l ∈ Finset.range (k + 1), ρ ^ (k + 1 - 1 - l) * α l := by
          simp only [Nat.add_sub_cancel]; rw [hsum_eq]

private lemma sqrt_div_succ_le_sub_add_one {l k : ℕ} (hlk : l ≤ k) :
    Real.sqrt (((k : ℝ) + 1) / ((l : ℝ) + 1)) ≤ ((k - l : ℕ) : ℝ) + 1 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hkl : (k : ℝ) + 1 ≤ ((l : ℝ) + 1) * (((k - l : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub hlk]
    nlinarith [Nat.cast_nonneg (α := ℝ) l, (Nat.cast_le (α := ℝ)).mpr hlk]
  have hdiv : ((k : ℝ) + 1) / ((l : ℝ) + 1) ≤ ((k - l : ℕ) : ℝ) + 1 :=
    (div_le_iff₀' hl_pos).mpr hkl
  have h1 : (1 : ℝ) ≤ ((k - l : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k - l)]
  have hsq : ((k - l : ℕ) : ℝ) + 1 ≤ (((k - l : ℕ) : ℝ) + 1) ^ (2 : ℕ) :=
    le_self_pow₀ h1 (by norm_num)
  exact (Real.sqrt_le_sqrt (hdiv.trans hsq)).trans (Real.sqrt_sq (by positivity)).le

private lemma thirty_two_le_div_pow_four (a : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    32 ≤ (2 * a ^ 2 + 32) / (1 - ρ) ^ 4 := by
  have hr_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hr4_le : (1 - ρ) ^ 4 ≤ 1 := pow_le_one₀ hr_pos.le (by linarith)
  have h32 : 32 ≤ 32 / (1 - ρ) ^ 4 := (le_div_iff₀ (pow_pos hr_pos 4)).mpr (by linarith)
  exact h32.trans (div_le_div_of_nonneg_right (by linarith [sq_nonneg a]) (pow_nonneg hr_pos.le 4))

private lemma dprgdAlpha_ratio_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (hL : 0 < prob.L) {l k : ℕ} :
    prob.dprgdAlpha l / prob.dprgdAlpha k ≤ Real.sqrt (((k : ℝ) + 1) / ((l : ℝ) + 1)) := by
  have hc_pos : 0 < min (ctx.γ / (24 * prob.L)) 1 :=
    lt_min (div_pos ctx.γ_pos (mul_pos (by norm_num) hL)) zero_lt_one
  have hs_l : 0 < Real.sqrt ((l : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs_k : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [prob.dprgdAlpha_def, prob.dprgdAlpha_def, Real.sqrt_div (by positivity)]
  field_simp [hc_pos.ne', hs_l.ne', hs_k.ne']
  exact le_rfl

private lemma consensus_rate_core
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (α : ℕ → ℝ) (hL : 0 < prob.L)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hρ : 2 * net.secondLargestSV ^ t < 1)
    (hα_pos : ∀ k : ℕ, 0 < α k)
    (hα_bound : ∀ k : ℕ, α k * prob.L ≤ ctx.γ / 24)
    (hα_ratio : ∀ l k : ℕ, l ≤ k → α l / α k ≤ Real.sqrt (((k : ℝ) + 1) / ((l : ℝ) + 1))) :
    ∀ k : ℕ,
      (n : ℝ)⁻¹ * ‖dprgdSeq prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgdSeq prob net t α x₀ k))‖ ^ 2 ≤
        ((2 * (‖x₀ - replicateVec (ctx.projMean x₀)‖ / (Real.sqrt n * α 0 * prob.L)) ^ 2 +
            32) / (1 - 2 * net.secondLargestSV ^ t) ^ 4) *
          prob.L ^ 2 * (α k) ^ 2 := by
  let x := dprgdSeq prob net t α x₀
  let ρ : ℝ := 2 * net.secondLargestSV ^ t
  let d : ℕ → ℝ := fun k ↦ ‖x k - replicateVec (ctx.projMean (x k))‖
  have hρ0 : 0 ≤ ρ := mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hrec := (dprgdSeq_stay_and_consensus_of_bound prob net ht α hx₀ ht_bound
    fun k ↦ ⟨(hα_pos k).le, hα_bound k⟩).2
  have hunroll := linear_rec_unroll hρ0 (d := d) (α := α) (C := 2 * Real.sqrt n * prob.L) fun k ↦ by
    have hk := hrec k; dsimp only [d, x, ρ]; linarith
  let a0 : ℝ := d 0 / (Real.sqrt n * α 0)
  intro k
  have hαk_pos : 0 < α k := hα_pos k
  have hα0_pos : 0 < α 0 := hα_pos 0
  have hdk_le : d k / (Real.sqrt n * α k) ≤ a0 / (1 - ρ) ^ 2 + 4 * prob.L / (1 - ρ) ^ 2 := by
    have h1 : ρ ^ k * d 0 / (Real.sqrt n * α k) ≤ a0 / (1 - ρ) ^ 2 := by
      have h0_eq : d 0 = Real.sqrt n * α 0 * a0 := by
        dsimp only [a0]; field_simp [hsn_pos.ne', hα0_pos.ne']
      have ha0_nn : 0 ≤ a0 := div_nonneg (norm_nonneg _) (mul_pos hsn_pos hα0_pos).le
      have hratio0 : α 0 / α k ≤ (k : ℝ) + 1 := by
        have hr0 := (hα_ratio 0 k (Nat.zero_le k)).trans
          (sqrt_div_succ_le_sub_add_one (Nat.zero_le k))
        simpa only [tsub_zero] using hr0
      calc ρ ^ k * d 0 / (Real.sqrt n * α k)
          = (ρ ^ k * (α 0 / α k)) * a0 := by
            rw [h0_eq]; field_simp [hsn_pos.ne', hαk_pos.ne']
        _ ≤ (((k : ℝ) + 1) * ρ ^ k) * a0 := by
            have hmul := mul_le_mul_of_nonneg_left hratio0 (pow_nonneg hρ0 k)
            linarith [mul_le_mul_of_nonneg_right hmul ha0_nn]
        _ ≤ (1 / (1 - ρ) ^ 2) * a0 :=
            mul_le_mul_of_nonneg_right (nat_succ_mul_pow_le hρ0 hρ k) ha0_nn
        _ = a0 / (1 - ρ) ^ 2 := by ring
    have hsum_ratio : ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * (α l / α k) ≤ 2 / (1 - ρ) ^ 2 := by
      calc ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * (α l / α k)
          ≤ ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * (((k - l : ℕ) : ℝ) + 1) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [Finset.mem_range] at hl
            exact mul_le_mul_of_nonneg_left
              ((hα_ratio l k hl.le).trans (sqrt_div_succ_le_sub_add_one hl.le)) (pow_nonneg hρ0 _)
        _ ≤ ∑ l ∈ Finset.range k, 2 * ((((k - 1 - l : ℕ) : ℝ) + 1) * ρ ^ (k - 1 - l)) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [Finset.mem_range] at hl
            have hcast : (((k - l : ℕ) : ℝ) + 1) ≤ 2 * (((k - 1 - l : ℕ) : ℝ) + 1) := by
              rw [show k - l = (k - 1 - l) + 1 by omega]; push_cast
              linarith [Nat.cast_nonneg (α := ℝ) (k - 1 - l)]
            nlinarith [pow_nonneg hρ0 (k - 1 - l)]
        _ = 2 * ∑ m ∈ Finset.range k, ((m : ℝ) + 1) * ρ ^ m := by
            rw [← Finset.mul_sum]; congr 1
            exact Finset.sum_range_reflect (fun m ↦ ((m : ℝ) + 1) * ρ ^ m) k
        _ ≤ 2 * (1 / (1 - ρ) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_nat_succ_mul_pow_le hρ0 hρ k) zero_le_two
        _ = 2 / (1 - ρ) ^ 2 := by ring
    have h2 : (2 * Real.sqrt n * prob.L * ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * α l) /
        (Real.sqrt n * α k) ≤ 4 * prob.L / (1 - ρ) ^ 2 := by
      calc (2 * Real.sqrt n * prob.L * ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * α l) /
              (Real.sqrt n * α k)
          = 2 * prob.L * ∑ l ∈ Finset.range k, ρ ^ (k - 1 - l) * (α l / α k) := by
            rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            field_simp [hsn_pos.ne', hαk_pos.ne']
        _ ≤ 2 * prob.L * (2 / (1 - ρ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_ratio (mul_nonneg zero_le_two hL.le)
        _ = 4 * prob.L / (1 - ρ) ^ 2 := by ring
    have hdiv := div_le_div_of_nonneg_right (hunroll k) (mul_pos hsn_pos hαk_pos).le
    rw [add_div] at hdiv
    exact hdiv.trans (add_le_add h1 h2)
  have hsq : (d k / (Real.sqrt n * α k)) ^ 2 ≤
      2 * (a0 / (1 - ρ) ^ 2) ^ 2 + 2 * (4 * prob.L / (1 - ρ) ^ 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (mul_pos hsn_pos hαk_pos).le) hdk_le 2
    nlinarith [sq_nonneg (a0 / (1 - ρ) ^ 2 - 4 * prob.L / (1 - ρ) ^ 2)]
  have hlhs : (d k / (Real.sqrt n * α k)) ^ 2 = ((n : ℝ)⁻¹ * d k ^ 2) / (α k) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  have hrhs : 2 * (a0 / (1 - ρ) ^ 2) ^ 2 + 2 * (4 * prob.L / (1 - ρ) ^ 2) ^ 2 =
      ((2 * (d 0 / (Real.sqrt n * α 0 * prob.L)) ^ 2 + 32) / (1 - ρ) ^ 4) * prob.L ^ 2 := by
    dsimp only [a0]; field_simp [hL.ne', hr.ne', hsn_pos.ne', hα0_pos.ne']; ring
  rw [hlhs, div_le_iff₀ (sq_pos_of_pos hαk_pos)] at hsq
  have hd0 : d 0 = ‖x₀ - replicateVec (ctx.projMean x₀)‖ := by simp only [d, x, dprgdSeq_zero]
  rw [← hd0]
  calc (n : ℝ)⁻¹ * d k ^ 2
      ≤ (2 * (a0 / (1 - ρ) ^ 2) ^ 2 + 2 * (4 * prob.L / (1 - ρ) ^ 2) ^ 2) * (α k) ^ 2 := hsq
    _ = ((2 * (d 0 / (Real.sqrt n * α 0 * prob.L)) ^ 2 + 32) / (1 - ρ) ^ 4) *
          prob.L ^ 2 * (α k) ^ 2 := by rw [hrhs, mul_assoc]

/-- `O((α k)^2)` consensus error bound for `dprgdSeq` (`Lemma \label{lem:consensus}`). -/
theorem dprgd_consensus_rate
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL : 0 < prob.L)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hρ : 2 * net.secondLargestSV ^ t < 1) :
    ∃ C : ℝ, 32 ≤ C ∧
      ∀ k : ℕ, (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ k -
        replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ k))‖ ^ 2 ≤
        C * prob.L ^ 2 * (prob.dprgdAlpha k) ^ 2 := by
  let a := ‖x₀ - replicateVec (ctx.projMean x₀)‖ / (Real.sqrt n * prob.dprgdAlpha 0 * prob.L)
  have hρ0 : 0 ≤ 2 * net.secondLargestSV ^ t :=
    mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
  exact ⟨(2 * a ^ 2 + 32) / (1 - 2 * net.secondLargestSV ^ t) ^ 4,
    thirty_two_le_div_pow_four a hρ0 hρ,
    consensus_rate_core prob net ht prob.dprgdAlpha hL hx₀ ht_bound hρ
      (prob.dprgdAlpha_pos hL) (prob.dprgdAlpha_mul_L_le_div24)
      fun _ _ _ ↦ dprgdAlpha_ratio_le prob hL⟩

/-- Explicit `(prob.L, n)`-independent consensus constant when `ctx.γ / (24 * prob.L) ≤ 1` or
`x₀` is already a consensus vector (`Lemma \label{lem:consensus}`). -/
theorem dprgd_consensus_rate_of_ge
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL : 0 < prob.L)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hρ : 2 * net.secondLargestSV ^ t < 1)
    (hL_ge : ctx.γ / (24 * prob.L) ≤ 1 ∨ ∃ z : V, x₀ = replicateVec z) :
    32 ≤ 320 / (1 - 2 * net.secondLargestSV ^ t) ^ 4 ∧
      ∀ k : ℕ, (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ k -
        replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ k))‖ ^ 2 ≤
        (320 / (1 - 2 * net.secondLargestSV ^ t) ^ 4) * prob.L ^ 2 * (prob.dprgdAlpha k) ^ 2 := by
  let ρ : ℝ := 2 * net.secondLargestSV ^ t
  have hr_pos : 0 < 1 - ρ := sub_pos.mpr hρ
  have hr4_pos : 0 < (1 - ρ) ^ 4 := pow_pos hr_pos 4
  have hr4_le : (1 - ρ) ^ 4 ≤ 1 := pow_le_one₀ hr_pos.le
    (by linarith [mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)])
  refine ⟨(le_div_iff₀ hr4_pos).mpr (by linarith), fun k ↦ ?_⟩
  have hcore := consensus_rate_core prob net ht prob.dprgdAlpha hL hx₀ ht_bound hρ
    (prob.dprgdAlpha_pos hL) (prob.dprgdAlpha_mul_L_le_div24)
    (fun _ _ _ ↦ dprgdAlpha_ratio_le prob hL) k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hα0_pos : 0 < prob.dprgdAlpha 0 := prob.dprgdAlpha_pos hL 0
  have ha0 : ‖x₀ - replicateVec (ctx.projMean x₀)‖ /
      (Real.sqrt n * prob.dprgdAlpha 0 * prob.L) ≤ 12 := by
    rcases hL_ge with hsmall | ⟨z, rfl⟩
    · have hα0 : prob.dprgdAlpha 0 = ctx.γ / (24 * prob.L) := by
        rw [prob.dprgdAlpha_def]; simp [min_eq_left hsmall]
      have hdx : ‖x₀ - replicateVec (ctx.projMean x₀)‖ ≤ Real.sqrt n * (ctx.γ / 2) := by
        have hsq : ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2 ≤ (Real.sqrt n * (ctx.γ / 2)) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hn_pos.le]
          calc ∑ i : Fin n, ‖x₀ i - replicateVec (ctx.projMean x₀) i‖ ^ 2
              ≤ ∑ _ : Fin n, (ctx.γ / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [replicateVec_apply]
                exact pow_le_pow_left₀ (norm_nonneg _) ((ctx.mem_neighborhood_iff.mp hx₀).2 i) 2
            _ = (n : ℝ) * (ctx.γ / 2) ^ 2 := by simp
        exact le_of_sq_le_sq hsq (mul_nonneg hsn_pos.le (by linarith [ctx.γ_pos]))
      rw [div_le_iff₀ (mul_pos (mul_pos hsn_pos hα0_pos) hL)]
      calc ‖x₀ - replicateVec (ctx.projMean x₀)‖ ≤ Real.sqrt n * (ctx.γ / 2) := hdx
        _ = 12 * (Real.sqrt n * prob.dprgdAlpha 0 * prob.L) := by
            rw [hα0]; field_simp [hL.ne']; ring
    · have hz : z ∈ ctx.manifoldSet := by
        have h0 := (ctx.mem_neighborhood_iff.mp hx₀).1 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
        simpa [replicateVec_apply] using h0
      simp [ctx.projMean_replicate hz]
  have hC_le : (2 * (‖x₀ - replicateVec (ctx.projMean x₀)‖ /
      (Real.sqrt n * prob.dprgdAlpha 0 * prob.L)) ^ 2 + 32) / (1 - ρ) ^ 4 ≤ 320 / (1 - ρ) ^ 4 := by
    refine div_le_div_of_nonneg_right ?_ hr4_pos.le
    have hsq12 := pow_le_pow_left₀
      (div_nonneg (norm_nonneg _) (mul_pos (mul_pos hsn_pos hα0_pos) hL).le) ha0 2
    linarith
  exact hcore.trans (by gcongr)

/-- `O((α k)^2)` consensus error bound for `α k = min (ctx.γ / (24 * prob.L)) (√(k + 1))⁻¹`
(`Lemma \label{lem:consensus}`, L862). -/
theorem dprgd_consensus_rate_minAlpha
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL : 0 < prob.L)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hρ : 2 * net.secondLargestSV ^ t < 1) :
    let α : ℕ → ℝ := fun k ↦ min (ctx.γ / (24 * prob.L)) (Real.sqrt ((k : ℝ) + 1))⁻¹
    ∃ C : ℝ, 32 ≤ C ∧
      ∀ k : ℕ, (n : ℝ)⁻¹ * ‖dprgdSeq prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgdSeq prob net t α x₀ k))‖ ^ 2 ≤
        C * prob.L ^ 2 * (α k) ^ 2 := by
  intro α
  let a := ‖x₀ - replicateVec (ctx.projMean x₀)‖ / (Real.sqrt n * α 0 * prob.L)
  have hρ0 : 0 ≤ 2 * net.secondLargestSV ^ t :=
    mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
  have hc_pos : 0 < ctx.γ / (24 * prob.L) := div_pos ctx.γ_pos (mul_pos (by norm_num) hL)
  refine ⟨(2 * a ^ 2 + 32) / (1 - 2 * net.secondLargestSV ^ t) ^ 4,
    thirty_two_le_div_pow_four a hρ0 hρ,
    consensus_rate_core prob net ht α hL hx₀ ht_bound hρ
      (fun k ↦ lt_min hc_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))))
      (fun k ↦ calc α k * prob.L
          ≤ (ctx.γ / (24 * prob.L)) * prob.L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
        _ = ctx.γ / 24 := by field_simp [hL.ne'])
      (fun l k hlk ↦ ?_)⟩
  have hsk : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsl : 0 < Real.sqrt ((l : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hinv_le : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ (Real.sqrt ((l : ℝ) + 1))⁻¹ :=
    (inv_le_inv₀ hsk hsl).mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hlk))
  dsimp only [α]
  rcases le_total (ctx.γ / (24 * prob.L)) (Real.sqrt ((k : ℝ) + 1))⁻¹ with hck | hkc
  · rw [min_eq_left hck, min_eq_left (hck.trans hinv_le), div_self hc_pos.ne']
    exact Real.one_le_sqrt.mpr
      ((one_le_div (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hlk))
  · have heq : (Real.sqrt ((l : ℝ) + 1))⁻¹ / (Real.sqrt ((k : ℝ) + 1))⁻¹ =
        Real.sqrt (((k : ℝ) + 1) / ((l : ℝ) + 1)) := by
      rw [Real.sqrt_div (by positivity)]; field_simp [hsl.ne', hsk.ne']
    rw [min_eq_right hkc, ← heq]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (inv_pos.mpr hsk).le

/-- Logarithmic-threshold version of `dprgd_consensus_rate` (`Lemma \label{lem:consensus}`). -/
theorem dprgd_consensus_rate_of_log
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL : 0 < prob.L)
    (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_log : max ⌈Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))⌉
      ⌈Real.logb net.secondLargestSV (1 / 2)⌉ < (t : ℤ)) :
    ∃ C : ℝ, 32 ≤ C ∧
      ∀ k : ℕ, (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ k -
        replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ k))‖ ^ 2 ≤
        C * prob.L ^ 2 * (prob.dprgdAlpha k) ^ 2 :=
  dprgd_consensus_rate prob net ht hL hx₀
    (ht_bound_of_log ctx net hσ hdiam (le_of_lt ((le_max_left _ _).trans_lt ht_log)))
    (rho_lt_one_of_log net hσ ((le_max_right _ _).trans_lt ht_log))

end ConsensusRate

/-! ### 4. Lemma `them:dpg`: Sufficient Decrease Estimate -/

section SufficientDecrease

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

/-- Constant `𝒢₁` in the sufficient-decrease inequality for DPRGD (`Lemma \label{them:dpg}`). -/
noncomputable def dprgdG1
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (C : ℝ) : ℝ :=
  (C + 6 * C ^ 2 * (ctx.secondDerivBound ^ 2 +
    (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) +
    24 * ctx.projQuadConst ^ 2) * prob.L ^ 4

theorem dprgdG1_def
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (C : ℝ) :
    dprgdG1 prob C =
      (C + 6 * C ^ 2 * (ctx.secondDerivBound ^ 2 +
        (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) +
        24 * ctx.projQuadConst ^ 2) * prob.L ^ 4 := by
  rw [dprgdG1]

theorem dprgdG1_nonneg
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ dprgdG1 prob C := by
  rw [dprgdG1_def]; positivity [prob.L_nonneg]

/-- Constant `𝒢₂` in the sufficient-decrease inequality for DPRGD (`Lemma \label{them:dpg}`). -/
noncomputable def dprgdG2
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (C : ℝ) : ℝ :=
  (2 * C ^ 2 * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
      ctx.secondDerivBound) ^ 2 +
    2 * C ^ 2 * ctx.secondDerivBound ^ 2 + 8 * ctx.projQuadConst ^ 2) * prob.L ^ 5

theorem dprgdG2_def
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (C : ℝ) :
    dprgdG2 prob C =
      (2 * C ^ 2 * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
          ctx.secondDerivBound) ^ 2 +
        2 * C ^ 2 * ctx.secondDerivBound ^ 2 + 8 * ctx.projQuadConst ^ 2) * prob.L ^ 5 := by
  rw [dprgdG2]

theorem dprgdG2_nonneg
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (C : ℝ) :
    0 ≤ dprgdG2 prob C := by
  rw [dprgdG2_def]; positivity [prob.L_nonneg]

private lemma sq_add_three_split_le (A B D E : ℝ) :
    (A + B + (D + E)) ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 + 6 * D ^ 2 + 6 * E ^ 2 := by
  nlinarith [sq_nonneg (A - B), sq_nonneg (A - (D + E)), sq_nonneg (B - (D + E)), sq_nonneg (D - E)]

private lemma sq_add_four_le (P1 P2 P3 P4 : ℝ) :
    (P1 + P2 + P3 + P4) ^ 2 ≤ 4 * P1 ^ 2 + 4 * P2 ^ 2 + 4 * P3 ^ 2 + 4 * P4 ^ 2 := by
  nlinarith [sq_nonneg ((P1 + P2) - (P3 + P4)), sq_nonneg (P1 - P2), sq_nonneg (P3 - P4)]

private lemma norm_eucMean_gradVec_sub_avgRiemGrad_sq
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) {x : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet) :
    ‖prob.avgRiemGrad (ctx.projMean x) - eucMean (prob.gradVec x)‖ ^ 2 ≤
      (prob.L ^ 2 / n) * ‖x - replicateVec (ctx.projMean x)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let xBar := ctx.projMean x
  have hdiff : prob.avgRiemGrad xBar - eucMean (prob.gradVec x) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i)) := by
    rw [prob.avgRiemGrad_eq_avg, eucMean_def, ← smul_sub, ← Finset.sum_sub_distrib]
    simp
  have hnorm_sum : ‖∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i))‖ ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖ ^ 2 := by
    have h1 : ‖∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i))‖ ≤
        ∑ i : Fin n, (1 : ℝ) * ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖ := by
      simpa using norm_sum_le Finset.univ fun i ↦ prob.riemGrad i xBar - prob.riemGrad i (x i)
    calc ‖∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i))‖ ^ 2
        ≤ (∑ i : Fin n, (1 : ℝ) * ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ _ : Fin n, (1 : ℝ) ^ 2) *
            ∑ i : Fin n, ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (n : ℝ) * ∑ i : Fin n, ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖ ^ 2 := by simp
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
  calc ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i))‖ ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 *
          ((n : ℝ) * ∑ i : Fin n, ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sum (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖ ^ 2 := by
        field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (prob.L * ‖xBar - x i‖) ^ 2 := by
        gcongr with i _
        exact prob.norm_riemGrad_sub_le_L (ctx.projMean_mem_manifoldSet x) (hx i)
    _ = (prob.L ^ 2 / n) * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, norm_sub_rev xBar]; ring
    _ = (prob.L ^ 2 / n) * ‖x - replicateVec xBar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [PiLp.sub_apply, replicateVec_apply]

private lemma dprgd_a2_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    (t : ℕ) (α : ℝ) {x : PiLp 2 fun _ : Fin n ↦ V}
    (hx_nbhd : x ∈ ctx.neighborhood)
    (hx1_nbhd : generalPGStep ctx net t α x (prob.gradVec x) ∈ ctx.neighborhood) :
    let x1 := generalPGStep ctx net t α x (prob.gradVec x)
    let d := ‖x - replicateVec (ctx.projMean x)‖
    let d1 := ‖x1 - replicateVec (ctx.projMean x1)‖
    ‖ctx.projMean x1 - ctx.projMean x + α • eucMean (prob.gradVec x)‖ ^ 2 ≤
      (3 * ctx.secondDerivBound ^ 2 +
          6 * (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) / (n : ℝ) ^ 2 *
          d ^ 4 +
        (3 * ctx.secondDerivBound ^ 2 / (n : ℝ) ^ 2) * d1 ^ 4 +
        (24 * ctx.projQuadConst ^ 2 * α ^ 4 / (n : ℝ) ^ 2) * ‖prob.gradVec x‖ ^ 4 := by
  intro x1 d d1
  have hx_mem : ∀ i, x i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hx_nbhd).1
  have htan : ∀ i, prob.gradVec x i ∈ (ctx.tangentProj (x i)).range := fun i ↦ by
    rw [prob.gradVec_apply]; exact prob.riemGrad_mem_tangentRange i (x i)
  have htri : ‖ctx.projMean x1 - ctx.projMean x + α • eucMean (prob.gradVec x)‖ ≤
      ‖ctx.projMean x1 - eucMean x1‖ + ‖eucMean x - ctx.projMean x‖ +
        ‖eucMean x1 - eucMean x + α • eucMean (prob.gradVec x)‖ := by
    have hsp : ctx.projMean x1 - ctx.projMean x + α • eucMean (prob.gradVec x) =
        (ctx.projMean x1 - eucMean x1) + (eucMean x - ctx.projMean x) +
          (eucMean x1 - eucMean x + α • eucMean (prob.gradVec x)) := by abel
    rw [hsp]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hm1 := ctx.norm_projMean_sub_eucMean_le_of_mem_neighborhood hx1_nbhd
  have hm0 := ctx.norm_projMean_sub_eucMean_le_of_mem_neighborhood hx_nbhd
  rw [norm_sub_rev] at hm0
  have hrem := ctx.norm_eucMean_generalPGStep_add_smul_le net t α hx_mem htan
  have hlin : ‖ctx.projMean x1 - ctx.projMean x + α • eucMean (prob.gradVec x)‖ ≤
      (ctx.secondDerivBound / n) * d1 ^ 2 + (ctx.secondDerivBound / n) * d ^ 2 +
        (((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst) / n) * d ^ 2 +
          (2 * ctx.projQuadConst * α ^ 2 / n) * ‖prob.gradVec x‖ ^ 2) := by
    have hm1' : ‖ctx.projMean x1 - eucMean x1‖ ≤ (ctx.secondDerivBound / n) * d1 ^ 2 := by
      simpa [div_mul_eq_mul_div] using hm1
    have hm0' : ‖eucMean x - ctx.projMean x‖ ≤ (ctx.secondDerivBound / n) * d ^ 2 := by
      simpa [div_mul_eq_mul_div] using hm0
    linarith
  calc ‖ctx.projMean x1 - ctx.projMean x + α • eucMean (prob.gradVec x)‖ ^ 2
      ≤ ((ctx.secondDerivBound / n) * d1 ^ 2 + (ctx.secondDerivBound / n) * d ^ 2 +
          (((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst) / n) * d ^ 2 +
            (2 * ctx.projQuadConst * α ^ 2 / n) * ‖prob.gradVec x‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlin 2
    _ ≤ 3 * ((ctx.secondDerivBound / n) * d1 ^ 2) ^ 2 +
          3 * ((ctx.secondDerivBound / n) * d ^ 2) ^ 2 +
          6 * (((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst) / n) * d ^ 2) ^ 2 +
          6 * ((2 * ctx.projQuadConst * α ^ 2 / n) * ‖prob.gradVec x‖ ^ 2) ^ 2 :=
        sq_add_three_split_le _ _ _ _
    _ = _ := by ring

private lemma dprgd_a3_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    (t : ℕ) {α : ℝ} (hα : 0 ≤ α) {x : PiLp 2 fun _ : Fin n ↦ V}
    (hx_nbhd : x ∈ ctx.neighborhood)
    (hx1_nbhd : generalPGStep ctx net t α x (prob.gradVec x) ∈ ctx.neighborhood) :
    let x1 := generalPGStep ctx net t α x (prob.gradVec x)
    let d := ‖x - replicateVec (ctx.projMean x)‖
    let d1 := ‖x1 - replicateVec (ctx.projMean x1)‖
    ‖ctx.projMean x1 - ctx.projMean x‖ ^ 2 ≤
      (4 * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
          ctx.secondDerivBound) ^ 2 / (n : ℝ) ^ 2) * d ^ 4 +
        (16 * ctx.projQuadConst ^ 2 * α ^ 4 / (n : ℝ) ^ 2) * ‖prob.gradVec x‖ ^ 4 +
        4 * α ^ 2 * ‖eucMean (prob.gradVec x)‖ ^ 2 +
        (4 * ctx.secondDerivBound ^ 2 / (n : ℝ) ^ 2) * d1 ^ 4 := by
  intro x1 d d1
  have htan : ∀ i, prob.gradVec x i ∈ (ctx.tangentProj (x i)).range := fun i ↦ by
    rw [prob.gradVec_apply]; exact prob.riemGrad_mem_tangentRange i (x i)
  have hdrift := ctx.norm_projMean_generalPGStep_sub_le net t α hx_nbhd hx1_nbhd htan
  rw [abs_of_nonneg hα] at hdrift
  calc ‖ctx.projMean x1 - ctx.projMean x‖ ^ 2
      ≤ (((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound) / n) *
            d ^ 2 + (2 * ctx.projQuadConst * α ^ 2 / n) * ‖prob.gradVec x‖ ^ 2 +
          α * ‖eucMean (prob.gradVec x)‖ + (ctx.secondDerivBound / n) * d1 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdrift 2
    _ ≤ 4 * (((8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
            ctx.secondDerivBound) / n) * d ^ 2) ^ 2 +
          4 * ((2 * ctx.projQuadConst * α ^ 2 / n) * ‖prob.gradVec x‖ ^ 2) ^ 2 +
          4 * (α * ‖eucMean (prob.gradVec x)‖) ^ 2 +
          4 * ((ctx.secondDerivBound / n) * d1 ^ 2) ^ 2 :=
        sq_add_four_le _ _ _ _
    _ = _ := by ring

private lemma dprgd_gHat_excess_le {L α gNorm C : ℝ} (hL : 0 < L) (hα : 0 ≤ α)
    (hg : gNorm ≤ L) (hgn : 0 ≤ gNorm) (hC16 : 16 ≤ C) :
    -(α / 2 - 2 * L * α ^ 2) * gNorm ^ 2 ≤ (C / 2) * L ^ 4 * α ^ 3 := by
  rcases le_or_gt α (1 / (4 * L)) with hle | hgt
  · have hcoeff : 0 ≤ α / 2 - 2 * L * α ^ 2 := by
      have hmul : 2 * L * α ≤ 1 / 2 := calc
        2 * L * α ≤ 2 * L * (1 / (4 * L)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / 2 := by field_simp [hL.ne']; norm_num
      nlinarith
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcoeff) (sq_nonneg _)).trans
      (by positivity)
  · have h1_lt : 1 < 4 * L * α := by
      have := mul_lt_mul_of_pos_left hgt (mul_pos (by norm_num : (0 : ℝ) < 4) hL)
      rwa [mul_one_div_cancel (mul_pos (by norm_num : (0 : ℝ) < 4) hL).ne'] at this
    have hsq : gNorm ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hgn hg 2
    calc -(α / 2 - 2 * L * α ^ 2) * gNorm ^ 2
        ≤ (2 * L * α ^ 2) * gNorm ^ 2 := by nlinarith [sq_nonneg gNorm]
      _ ≤ (2 * L * α ^ 2) * L ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * L ^ 3 * α ^ 2) * 1 := by ring
      _ ≤ (2 * L ^ 3 * α ^ 2) * (4 * L * α) := mul_le_mul_of_nonneg_left h1_lt.le (by positivity)
      _ = 8 * L ^ 4 * α ^ 3 := by ring
      _ ≤ (C / 2) * L ^ 4 * α ^ 3 := by gcongr; linarith

/-- Sufficient decrease inequality for DPRGD (`Lemma \label{them:dpg}`). -/
theorem dprgd_descent_of_consensus
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL : 0 < prob.L)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    {C : ℝ} (hC16 : 16 ≤ C)
    (hC : ∀ k : ℕ, (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ k -
      replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ k))‖ ^ 2 ≤
      C * prob.L ^ 2 * (prob.dprgdAlpha k) ^ 2) (k : ℕ) :
    let x := dprgdSeq prob net t prob.dprgdAlpha x₀
    prob.obj (ctx.projMean (x (k + 1))) ≤ prob.obj (ctx.projMean (x k)) -
      (prob.dprgdAlpha k / 4) * ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2 +
      dprgdG1 prob C * (prob.dprgdAlpha k) ^ 3 +
      dprgdG2 prob C * (prob.dprgdAlpha k) ^ 4 := by
  intro x
  have hstay := (dprgdSeq_stay_and_consensus_dprgdAlpha_of_bound prob net ht hx₀ ht_bound).1
  have hxk_nbhd : x k ∈ ctx.neighborhood := hstay k
  have hxk1_nbhd : x (k + 1) ∈ ctx.neighborhood := hstay (k + 1)
  have hxk_mem : ∀ i, x k i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hxk_nbhd).1
  let xBar_k := ctx.projMean (x k)
  let xBar_k1 := ctx.projMean (x (k + 1))
  let α_k := prob.dprgdAlpha k
  let g_k := prob.avgRiemGrad xBar_k
  let gHat_k := eucMean (prob.gradVec (x k))
  let G_k := prob.gradVec (x k)
  let d_k := ‖x k - replicateVec xBar_k‖
  let d_k1 := ‖x (k + 1) - replicateVec xBar_k1‖
  have hα_pos : 0 < α_k := prob.dprgdAlpha_pos hL k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hquadL : prob.obj xBar_k1 - prob.obj xBar_k ≤
      ⟪g_k, xBar_k1 - xBar_k⟫ + (prob.L / 2) * ‖xBar_k1 - xBar_k‖ ^ 2 := by
    have hq := prob.riemannian_obj_quad_upper
      (ctx.projMean_mem_manifoldSet (x k)) (ctx.projMean_mem_manifoldSet (x (k + 1)))
    have hLg : (prob.Lg / 2) * ‖xBar_k1 - xBar_k‖ ^ 2 ≤ (prob.L / 2) * ‖xBar_k1 - xBar_k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right prob.Lg_le_L zero_le_two) (sq_nonneg _)
    exact hq.trans (add_le_add le_rfl hLg)
  have hsplit_in : ⟪g_k, xBar_k1 - xBar_k⟫ =
      -α_k * ⟪g_k, gHat_k⟫ + ⟪g_k, xBar_k1 - xBar_k + α_k • gHat_k⟫ := by
    have hv : xBar_k1 - xBar_k = -(α_k • gHat_k) + (xBar_k1 - xBar_k + α_k • gHat_k) := by abel
    conv_lhs => rw [hv, inner_add_right, inner_neg_right, real_inner_smul_right]
    ring
  have hid_gg : -α_k * ⟪g_k, gHat_k⟫ =
      -(α_k / 2) * ‖g_k‖ ^ 2 - (α_k / 2) * ‖gHat_k‖ ^ 2 + (α_k / 2) * ‖g_k - gHat_k‖ ^ 2 := by
    have h2 : -2 * ⟪g_k, gHat_k⟫ = ‖g_k - gHat_k‖ ^ 2 - ‖g_k‖ ^ 2 - ‖gHat_k‖ ^ 2 := by
      linarith [norm_sub_sq_real g_k gHat_k]
    calc -α_k * ⟪g_k, gHat_k⟫ = (α_k / 2) * (-2 * ⟪g_k, gHat_k⟫) := by ring
      _ = (α_k / 2) * (‖g_k - gHat_k‖ ^ 2 - ‖g_k‖ ^ 2 - ‖gHat_k‖ ^ 2) := by rw [h2]
      _ = _ := by ring
  have hyoung : ⟪g_k, xBar_k1 - xBar_k + α_k • gHat_k⟫ ≤
      (α_k / 4) * ‖g_k‖ ^ 2 + (1 / α_k) * ‖xBar_k1 - xBar_k + α_k • gHat_k‖ ^ 2 := by
    have hmul : α_k * (‖g_k‖ * ‖xBar_k1 - xBar_k + α_k • gHat_k‖) ≤
        α_k * ((α_k / 4) * ‖g_k‖ ^ 2 + (1 / α_k) * ‖xBar_k1 - xBar_k + α_k • gHat_k‖ ^ 2) := by
      field_simp [hα_pos.ne']
      nlinarith [sq_nonneg (α_k * ‖g_k‖ - 2 * ‖xBar_k1 - xBar_k + α_k • gHat_k‖)]
    exact (real_inner_le_norm _ _).trans (le_of_mul_le_mul_left hmul hα_pos)
  have hx_succ : generalPGStep ctx net t α_k (x k) G_k = x (k + 1) := by
    simp only [x, G_k, α_k, dprgdSeq_succ]
  have ha1 := norm_eucMean_gradVec_sub_avgRiemGrad_sq prob hxk_mem
  have ha2 := dprgd_a2_le prob net t α_k hxk_nbhd (by rwa [hx_succ])
  have ha3 := dprgd_a3_le prob net t hα_pos.le hxk_nbhd (by rwa [hx_succ])
  rw [hx_succ] at ha2 ha3
  have hdk_sq : d_k ^ 2 / n ≤ C * prob.L ^ 2 * α_k ^ 2 := by
    simpa [inv_mul_eq_div] using hC k
  have hdk1_sq : d_k1 ^ 2 / n ≤ C * prob.L ^ 2 * α_k ^ 2 := by
    have h1 : d_k1 ^ 2 / n ≤ C * prob.L ^ 2 * (prob.dprgdAlpha (k + 1)) ^ 2 := by
      dsimp only [d_k1, xBar_k1, x]
      simpa only [inv_mul_eq_div] using hC (k + 1)
    have hα_sq : (prob.dprgdAlpha (k + 1)) ^ 2 ≤ α_k ^ 2 :=
      pow_le_pow_left₀ (prob.dprgdAlpha_nonneg _) (prob.dprgdAlpha_antitone (Nat.le_succ k)) 2
    exact h1.trans (mul_le_mul_of_nonneg_left hα_sq (by positivity))
  have hdk4 : d_k ^ 4 / (n : ℝ) ^ 2 ≤ C ^ 2 * prob.L ^ 4 * α_k ^ 4 := by
    rw [show d_k ^ 4 / (n : ℝ) ^ 2 = (d_k ^ 2 / n) ^ 2 by ring]
    exact (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hn_pos.le) hdk_sq 2).trans_eq (by ring)
  have hdk1_4 : d_k1 ^ 4 / (n : ℝ) ^ 2 ≤ C ^ 2 * prob.L ^ 4 * α_k ^ 4 := by
    rw [show d_k1 ^ 4 / (n : ℝ) ^ 2 = (d_k1 ^ 2 / n) ^ 2 by ring]
    exact (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hn_pos.le) hdk1_sq 2).trans_eq (by ring)
  have hGk4 : ‖G_k‖ ^ 4 / (n : ℝ) ^ 2 ≤ prob.L ^ 4 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (prob.norm_gradVec_le hxk_mem) 2
    rw [mul_pow, Real.sq_sqrt hn_pos.le] at h1
    have hLG : ‖G_k‖ ^ 2 ≤ n * prob.L ^ 2 := h1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ prob.LG_nonneg prob.LG_le_L 2) hn_pos.le)
    have hdiv : ‖G_k‖ ^ 2 / n ≤ prob.L ^ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    rw [show ‖G_k‖ ^ 4 / (n : ℝ) ^ 2 = (‖G_k‖ ^ 2 / n) ^ 2 by ring]
    exact (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hn_pos.le) hdiv 2).trans_eq (by ring)
  have hgHat_norm : ‖gHat_k‖ ≤ prob.L := by
    have h1 : ‖gHat_k‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.riemGrad i (x k i)‖ := by
      dsimp only [gHat_k]
      rw [eucMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [prob.gradVec_apply] using norm_sum_le Finset.univ fun i ↦ prob.gradVec (x k) i)
        (inv_nonneg.mpr hn_pos.le)
    calc ‖gHat_k‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.riemGrad i (x k i)‖ := h1
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, prob.L := by
          gcongr with i _; exact (prob.norm_riemGrad_le (hxk_mem i)).trans prob.LG_le_L
      _ = prob.L := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']
  have hgHat_abs := dprgd_gHat_excess_le hL hα_pos.le hgHat_norm (norm_nonneg _) hC16
  have ha1_term : (α_k / 2) * ‖g_k - gHat_k‖ ^ 2 ≤ (C / 2) * prob.L ^ 4 * α_k ^ 3 := calc
    (α_k / 2) * ‖g_k - gHat_k‖ ^ 2 ≤ (α_k / 2) * ((prob.L ^ 2 / n) * d_k ^ 2) :=
        mul_le_mul_of_nonneg_left ha1 (by positivity)
    _ = (α_k / 2) * prob.L ^ 2 * (d_k ^ 2 / n) := by ring
    _ ≤ (α_k / 2) * prob.L ^ 2 * (C * prob.L ^ 2 * α_k ^ 2) :=
        mul_le_mul_of_nonneg_left hdk_sq (by positivity)
    _ = (C / 2) * prob.L ^ 4 * α_k ^ 3 := by ring
  have ha2_term : (1 / α_k) * ‖xBar_k1 - xBar_k + α_k • gHat_k‖ ^ 2 ≤
      (6 * C ^ 2 * (ctx.secondDerivBound ^ 2 +
          (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) +
        24 * ctx.projQuadConst ^ 2) * prob.L ^ 4 * α_k ^ 3 := by
    have ht1 : (3 * ctx.secondDerivBound ^ 2 +
          6 * (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) / (n : ℝ) ^ 2 *
          d_k ^ 4 ≤
        (3 * ctx.secondDerivBound ^ 2 +
          6 * (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) *
          (C ^ 2 * prob.L ^ 4 * α_k ^ 4) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdk4 (by positivity)
    have ht2 : (3 * ctx.secondDerivBound ^ 2 / (n : ℝ) ^ 2) * d_k1 ^ 4 ≤
        (3 * ctx.secondDerivBound ^ 2) * (C ^ 2 * prob.L ^ 4 * α_k ^ 4) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdk1_4 (by positivity)
    have ht3 : (24 * ctx.projQuadConst ^ 2 * α_k ^ 4 / (n : ℝ) ^ 2) * ‖G_k‖ ^ 4 ≤
        (24 * ctx.projQuadConst ^ 2 * α_k ^ 4) * prob.L ^ 4 := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hGk4 (by positivity)
    have hcomb : ‖xBar_k1 - xBar_k + α_k • gHat_k‖ ^ 2 ≤
        (6 * C ^ 2 * (ctx.secondDerivBound ^ 2 +
            (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) +
          24 * ctx.projQuadConst ^ 2) * prob.L ^ 4 * α_k ^ 4 := by
      have hle := ha2.trans (add_le_add (add_le_add ht1 ht2) ht3)
      linarith
    calc (1 / α_k) * ‖xBar_k1 - xBar_k + α_k • gHat_k‖ ^ 2
        ≤ (1 / α_k) * ((6 * C ^ 2 * (ctx.secondDerivBound ^ 2 +
              (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) +
            24 * ctx.projQuadConst ^ 2) * prob.L ^ 4 * α_k ^ 4) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = _ := by field_simp [hα_pos.ne']
  have ha3_term : (prob.L / 2) * ‖xBar_k1 - xBar_k‖ ^ 2 ≤
      2 * prob.L * α_k ^ 2 * ‖gHat_k‖ ^ 2 + dprgdG2 prob C * α_k ^ 4 := by
    have ht1 : (4 * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
          ctx.secondDerivBound) ^ 2 / (n : ℝ) ^ 2) * d_k ^ 4 ≤
        4 * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
          ctx.secondDerivBound) ^ 2 * (C ^ 2 * prob.L ^ 4 * α_k ^ 4) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdk4 (by positivity)
    have ht2 : (16 * ctx.projQuadConst ^ 2 * α_k ^ 4 / (n : ℝ) ^ 2) * ‖G_k‖ ^ 4 ≤
        (16 * ctx.projQuadConst ^ 2 * α_k ^ 4) * prob.L ^ 4 := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hGk4 (by positivity)
    have ht4 : (4 * ctx.secondDerivBound ^ 2 / (n : ℝ) ^ 2) * d_k1 ^ 4 ≤
        4 * ctx.secondDerivBound ^ 2 * (C ^ 2 * prob.L ^ 4 * α_k ^ 4) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdk1_4 (by positivity)
    have hcomb := ha3.trans (add_le_add (add_le_add (add_le_add ht1 ht2) le_rfl) ht4)
    calc (prob.L / 2) * ‖xBar_k1 - xBar_k‖ ^ 2
        ≤ (prob.L / 2) * (4 * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
              ctx.secondDerivBound) ^ 2 * (C ^ 2 * prob.L ^ 4 * α_k ^ 4) +
            (16 * ctx.projQuadConst ^ 2 * α_k ^ 4) * prob.L ^ 4 +
            4 * α_k ^ 2 * ‖gHat_k‖ ^ 2 +
            4 * ctx.secondDerivBound ^ 2 * (C ^ 2 * prob.L ^ 4 * α_k ^ 4)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = 2 * prob.L * α_k ^ 2 * ‖gHat_k‖ ^ 2 + dprgdG2 prob C * α_k ^ 4 := by
          rw [dprgdG2_def]; ring
  have hG1_eq : dprgdG1 prob C * α_k ^ 3 =
      (C / 2) * prob.L ^ 4 * α_k ^ 3 + (C / 2) * prob.L ^ 4 * α_k ^ 3 +
        (6 * C ^ 2 * (ctx.secondDerivBound ^ 2 +
            (Real.sqrt n * ctx.tangentLipConst + 8 * ctx.projQuadConst) ^ 2) +
          24 * ctx.projQuadConst ^ 2) * prob.L ^ 4 * α_k ^ 3 := by
    rw [dprgdG1_def]; ring
  linarith

end SufficientDecrease

/-! ### 5. Theorem `thm:dprgd`: Complexity and Stationarity Convergence -/

section Convergence

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

private lemma sum_inv_sqrt_add_one_ge (K : ℕ) :
    Real.sqrt ((K : ℝ) + 1) ≤ ∑ k ∈ Finset.range (K + 1), (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
  have hK_pos : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hle : ∑ _k ∈ Finset.range (K + 1), (Real.sqrt ((K : ℝ) + 1))⁻¹ ≤
      ∑ k ∈ Finset.range (K + 1), (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
    Finset.sum_le_sum fun k hk ↦ (inv_le_inv₀ hK_pos (Real.sqrt_pos.mpr (by positivity))).mpr
      (Real.sqrt_le_sqrt
        (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have heq : ∑ _k ∈ Finset.range (K + 1), (Real.sqrt ((K : ℝ) + 1))⁻¹ =
    Real.sqrt ((K : ℝ) + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    calc ((K : ℝ) + 1) * (Real.sqrt ((K : ℝ) + 1))⁻¹
        = (Real.sqrt ((K : ℝ) + 1) * Real.sqrt ((K : ℝ) + 1)) * (Real.sqrt ((K : ℝ) + 1))⁻¹ := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = Real.sqrt ((K : ℝ) + 1) := by field_simp [hK_pos.ne']
  exact heq.symm.trans_le hle

private lemma sum_inv_sqrt_tel (K : ℕ) :
    ∑ k ∈ Finset.range K, ((Real.sqrt ((k : ℝ) + 1))⁻¹ - (Real.sqrt ((k : ℝ) + 2))⁻¹) =
      1 - (Real.sqrt ((K : ℝ) + 1))⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring_nf

private lemma sum_inv_sqrt_cube_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 ≤ 3 := by
  have hsplit : ∑ k ∈ Finset.range (K + 1), ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 =
      1 + ∑ k ∈ Finset.range K, ((Real.sqrt ((k : ℝ) + 2))⁻¹) ^ 3 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, inv_one, one_pow, add_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring_nf
  have hstep : ∀ k : ℕ, ((Real.sqrt ((k : ℝ) + 2))⁻¹) ^ 3 ≤
      2 * ((Real.sqrt ((k : ℝ) + 1))⁻¹ - (Real.sqrt ((k : ℝ) + 2))⁻¹) := fun k ↦ by
    set a := Real.sqrt ((k : ℝ) + 1)
    set b := Real.sqrt ((k : ℝ) + 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hsq : b ^ 2 - a ^ 2 = 1 := by
      dsimp only [a, b]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hid : 1 / a - 1 / b = 1 / (a * b * (b + a)) := by
      have hdiff : b - a = 1 / (b + a) := by field_simp [(add_pos hb ha).ne']; linarith
      calc 1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ha.ne', hb.ne']
        _ = (1 / (b + a)) / (a * b) := by rw [hdiff]
        _ = 1 / (a * b * (b + a)) := by field_simp [(add_pos hb ha).ne', ha.ne', hb.ne']
    have hden : a * b * (b + a) ≤ 2 * b ^ 3 := by
      have h1 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb.le
      calc a * b * (b + a) ≤ (b * b) * (2 * b) :=
            mul_le_mul h1 (by linarith) (add_pos hb ha).le (mul_nonneg hb.le hb.le)
        _ = 2 * b ^ 3 := by ring
    have hinv : 1 / (2 * b ^ 3) ≤ 1 / (a * b * (b + a)) :=
      one_div_le_one_div_of_le (mul_pos (mul_pos ha hb) (add_pos hb ha)) hden
    calc (b⁻¹) ^ 3 = 2 * (1 / (2 * b ^ 3)) := by field_simp [hb.ne']
      _ ≤ 2 * (1 / (a * b * (b + a))) := mul_le_mul_of_nonneg_left hinv zero_le_two
      _ = 2 * (1 / a - 1 / b) := by rw [hid]
      _ = 2 * (a⁻¹ - b⁻¹) := by simp [one_div]
  have hsum2 : ∑ k ∈ Finset.range K, ((Real.sqrt ((k : ℝ) + 2))⁻¹) ^ 3 ≤ 2 := by
    calc ∑ k ∈ Finset.range K, ((Real.sqrt ((k : ℝ) + 2))⁻¹) ^ 3
        ≤ ∑ k ∈ Finset.range K,
            2 * ((Real.sqrt ((k : ℝ) + 1))⁻¹ - (Real.sqrt ((k : ℝ) + 2))⁻¹) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = 2 * (1 - (Real.sqrt ((K : ℝ) + 1))⁻¹) := by rw [← Finset.mul_sum, sum_inv_sqrt_tel]
      _ ≤ 2 := by nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg ((K : ℝ) + 1))]
  linarith

private lemma sum_inv_sqrt_fourth_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 4 ≤ 3 := by
  have hle : ∑ k ∈ Finset.range (K + 1), ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 4 ≤
      ∑ k ∈ Finset.range (K + 1), ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h0 : 0 ≤ (Real.sqrt ((k : ℝ) + 1))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have h1 : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    calc ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 4
        = ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by ring
      _ ≤ ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 3)
      _ = ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 := mul_one _
  exact hle.trans (sum_inv_sqrt_cube_le K)

private lemma weighted_min_of_sum_le {w α : ℕ → ℝ} {B : ℝ} (K : ℕ)
    (hα : ∀ k ∈ Finset.range (K + 1), 0 < α k)
    (hsum : ∑ k ∈ Finset.range (K + 1), α k * w k ≤ B) :
    ∃ k ≤ K, w k ≤ B / ∑ j ∈ Finset.range (K + 1), α j := by
  have hα_sum_pos : 0 < ∑ j ∈ Finset.range (K + 1), α j :=
    Finset.sum_pos (fun j hj ↦ hα j hj) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
  by_contra h
  push Not at h
  have hlt : B < ∑ k ∈ Finset.range (K + 1), α k * w k := calc
    B = (B / ∑ j ∈ Finset.range (K + 1), α j) * ∑ j ∈ Finset.range (K + 1), α j := by
          field_simp [hα_sum_pos.ne']
      _ = ∑ k ∈ Finset.range (K + 1), α k * (B / ∑ j ∈ Finset.range (K + 1), α j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ < ∑ k ∈ Finset.range (K + 1), α k * w k :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ fun k hk ↦
            mul_lt_mul_of_pos_left (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (hα k hk)
  linarith

private lemma dprgd_sum_alpha_ge
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (K : ℕ) :
    let c₀ : ℝ := min (ctx.γ / (24 * prob.L)) 1
    (c₀ / 4) * Real.sqrt ((K : ℝ) + 1) ≤ ∑ j ∈ Finset.range (K + 1), prob.dprgdAlpha j / 4 := by
  intro c₀
  have hc₀_nn : 0 ≤ c₀ :=
    le_min (div_nonneg ctx.γ_pos.le (mul_nonneg (by norm_num) prob.L_nonneg)) zero_le_one
  calc (c₀ / 4) * Real.sqrt ((K : ℝ) + 1)
      ≤ (c₀ / 4) * ∑ j ∈ Finset.range (K + 1), (Real.sqrt ((j : ℝ) + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_add_one_ge K) (by positivity)
    _ = ∑ j ∈ Finset.range (K + 1), prob.dprgdAlpha j / 4 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [prob.dprgdAlpha_def]
        dsimp only [c₀]; ring

private lemma dprgd_sum_grad_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL : 0 < prob.L)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    {C : ℝ} (hC16 : 16 ≤ C)
    (hC : ∀ k : ℕ, (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ k -
      replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ k))‖ ^ 2 ≤
      C * prob.L ^ 2 * (prob.dprgdAlpha k) ^ 2) (K : ℕ) :
    let x := dprgdSeq prob net t prob.dprgdAlpha x₀
    let c₀ : ℝ := min (ctx.γ / (24 * prob.L)) 1
    ∑ k ∈ Finset.range (K + 1),
        (prob.dprgdAlpha k / 4) * ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2 ≤
      (prob.obj (ctx.projMean x₀) - prob.minObj) +
        3 * dprgdG1 prob C * c₀ ^ 3 + 3 * dprgdG2 prob C * c₀ ^ 4 := by
  intro x c₀
  have hC0 : 0 ≤ C := by linarith
  have hc₀_nn : 0 ≤ c₀ :=
    le_min (div_nonneg ctx.γ_pos.le (mul_nonneg (by norm_num) prob.L_nonneg)) zero_le_one
  have hdesc := dprgd_descent_of_consensus prob net ht hL hx₀ ht_bound hC16 hC
  have htel : ∑ k ∈ Finset.range (K + 1),
      (prob.obj (ctx.projMean (x k)) - prob.obj (ctx.projMean (x (k + 1)))) =
      prob.obj (ctx.projMean x₀) - prob.obj (ctx.projMean (x (K + 1))) := by
    simpa [x, dprgdSeq_zero] using
      Finset.sum_range_sub' (fun k ↦ prob.obj (ctx.projMean (x k))) (K + 1)
  have hsum_le : ∑ k ∈ Finset.range (K + 1),
      (prob.dprgdAlpha k / 4) * ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2 ≤
      ∑ k ∈ Finset.range (K + 1),
        (prob.obj (ctx.projMean (x k)) - prob.obj (ctx.projMean (x (k + 1))) +
          dprgdG1 prob C * (prob.dprgdAlpha k) ^ 3 +
          dprgdG2 prob C * (prob.dprgdAlpha k) ^ 4) :=
    Finset.sum_le_sum fun k _ ↦ by linarith [hdesc k]
  have hsum_cube : ∑ k ∈ Finset.range (K + 1), (prob.dprgdAlpha k) ^ 3 ≤ 3 * c₀ ^ 3 := calc
    ∑ k ∈ Finset.range (K + 1), (prob.dprgdAlpha k) ^ 3
        = c₀ ^ 3 * ∑ k ∈ Finset.range (K + 1), ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [prob.dprgdAlpha_def]; dsimp only [c₀]; ring
      _ ≤ c₀ ^ 3 * 3 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_cube_le K) (by positivity)
      _ = 3 * c₀ ^ 3 := by ring
  have hsum_fourth : ∑ k ∈ Finset.range (K + 1), (prob.dprgdAlpha k) ^ 4 ≤ 3 * c₀ ^ 4 := calc
    ∑ k ∈ Finset.range (K + 1), (prob.dprgdAlpha k) ^ 4
        = c₀ ^ 4 * ∑ k ∈ Finset.range (K + 1), ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 4 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [prob.dprgdAlpha_def]; dsimp only [c₀]; ring
      _ ≤ c₀ ^ 4 * 3 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_fourth_le K) (by positivity)
      _ = 3 * c₀ ^ 4 := by ring
  have hobj_min : prob.minObj ≤ prob.obj (ctx.projMean (x (K + 1))) :=
    prob.minObj_le (ctx.projMean_mem_manifoldSet (x (K + 1)))
  have hG1 := dprgdG1_nonneg prob hC0
  have hG2 := dprgdG2_nonneg prob (C := C)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htel,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  nlinarith

private lemma dprgd_L_zero_bounds
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL0 : prob.L = 0)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hρ : 2 * net.secondLargestSV ^ t < 1) :
    let x := dprgdSeq prob net t prob.dprgdAlpha x₀
    let ρ := 2 * net.secondLargestSV ^ t
    let M_c := (n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2 / (1 - ρ) ^ 2
    (∀ k : ℕ, x k ∈ ctx.neighborhood) ∧ 0 ≤ M_c ∧
    (∀ K : ℕ, (n : ℝ)⁻¹ * ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2 ≤ M_c / ((K : ℝ) + 1)) ∧
    (∀ K : ℕ, 1 ≤ K → (n : ℝ)⁻¹ * ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2 ≤ M_c / K) ∧
    (∀ y : V, y ∈ ctx.manifoldSet → ‖prob.avgRiemGrad y‖ = 0) := by
  intro x ρ M_c
  have hstay := dprgdSeq_stay_and_consensus_dprgdAlpha_of_bound prob net ht hx₀ ht_bound
  have hρ0 : 0 ≤ ρ := mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
  have hr_pos : 0 < 1 - ρ := sub_pos.mpr hρ
  have hM_nn : 0 ≤ M_c := by positivity
  have hrec : ∀ k, ‖x (k + 1) - replicateVec (ctx.projMean (x (k + 1)))‖ ≤
      ρ * ‖x k - replicateVec (ctx.projMean (x k))‖ := fun k ↦ by
    have hk := hstay.2 k; rw [hL0, mul_zero, add_zero] at hk; exact hk
  have hpow : ∀ K, ‖x K - replicateVec (ctx.projMean (x K))‖ ≤
      ρ ^ K * ‖x₀ - replicateVec (ctx.projMean x₀)‖ := fun K ↦ by
    induction K with
    | zero => simp [x]
    | succ K ih =>
      calc ‖x (K + 1) - replicateVec (ctx.projMean (x (K + 1)))‖
          ≤ ρ * ‖x K - replicateVec (ctx.projMean (x K))‖ := hrec K
        _ ≤ ρ * (ρ ^ K * ‖x₀ - replicateVec (ctx.projMean x₀)‖) :=
            mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (K + 1) * ‖x₀ - replicateVec (ctx.projMean x₀)‖ := by rw [pow_succ']; ring
  have hcons : ∀ K : ℕ, (n : ℝ)⁻¹ * ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2 ≤
      M_c / ((K : ℝ) + 1) := fun K ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hsq : ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2 ≤
        ρ ^ (2 * K) * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2 := by
      calc ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2
          ≤ (ρ ^ K * ‖x₀ - replicateVec (ctx.projMean x₀)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hpow K) 2
        _ = ρ ^ (2 * K) * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm K 2]
    have hρ2K : ρ ^ (2 * K) ≤ ρ ^ K := pow_le_pow_of_le_one hρ0 hρ.le (by omega : K ≤ 2 * K)
    have hKρ : ρ ^ K ≤ 1 / ((1 - ρ) ^ 2 * ((K : ℝ) + 1)) := by
      rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hr_pos) (by positivity))]
      have h2 := (le_div_iff₀ (sq_pos_of_pos hr_pos)).mp (nat_succ_mul_pow_le hρ0 hρ K)
      linarith
    calc (n : ℝ)⁻¹ * ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2
        ≤ (n : ℝ)⁻¹ * (ρ ^ (2 * K) * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * (ρ ^ K * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2) := by gcongr
      _ ≤ (n : ℝ)⁻¹ * ((1 / ((1 - ρ) ^ 2 * ((K : ℝ) + 1))) *
            ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2) := by gcongr
      _ = M_c / ((K : ℝ) + 1) := by dsimp only [M_c]; field_simp [hn_pos.ne', hr_pos.ne']
  have hcons_ge : ∀ K : ℕ, 1 ≤ K →
      (n : ℝ)⁻¹ * ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2 ≤ M_c / K := fun K hK ↦
    (hcons K).trans (div_le_div_of_nonneg_left hM_nn
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) (by linarith))
  have hgrad0 : ∀ y : V, y ∈ ctx.manifoldSet → ‖prob.avgRiemGrad y‖ = 0 := fun y hy ↦ by
    have hle := (prob.norm_avgRiemGrad_le hy).trans prob.LG_le_L
    rw [hL0] at hle; exact le_antisymm hle (norm_nonneg _)
  exact ⟨hstay.1, hM_nn, hcons, hcons_ge, hgrad0⟩

/-- Convergence of DPRGD (`Theorem \label{thm:dprgd}`, Eq. `\eqref{main-consensus}` and
`\eqref{main-grad}`) under the explicit mixing bound. -/
theorem dprgd_convergence_of_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hρ : 2 * net.secondLargestSV ^ t < 1) :
    (∃ M_c : ℝ, 0 ≤ M_c ∧
      (∀ K : ℕ, (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ K -
        replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ K))‖ ^ 2 ≤
        M_c / ((K : ℝ) + 1)) ∧
      (∀ K : ℕ, 1 ≤ K → (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ K -
        replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ K))‖ ^ 2 ≤
        M_c / K)) ∧
    (∃ M_g : ℝ, 0 ≤ M_g ∧
      ∀ K : ℕ, ∃ k ≤ K,
        ‖prob.avgRiemGrad (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ k))‖ ^ 2 ≤
          M_g / Real.sqrt ((K : ℝ) + 1)) := by
  let x := dprgdSeq prob net t prob.dprgdAlpha x₀
  rcases eq_or_lt_of_le prob.L_nonneg with hL0 | hLpos
  · have h0 := dprgd_L_zero_bounds prob net ht hL0.symm hx₀ ht_bound hρ
    refine ⟨⟨_, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩, ⟨0, le_rfl, fun K ↦ ⟨0, Nat.zero_le K, ?_⟩⟩⟩
    rw [h0.2.2.2.2 _ (ctx.projMean_mem_manifoldSet _)]; simp
  · obtain ⟨C, hC32, hC⟩ := dprgd_consensus_rate prob net ht hLpos hx₀ ht_bound hρ
    let c₀ : ℝ := min (ctx.γ / (24 * prob.L)) 1
    have hc₀_pos : 0 < c₀ := lt_min (div_pos ctx.γ_pos (mul_pos (by norm_num) hLpos)) zero_lt_one
    have hC0 : 0 ≤ C := by linarith
    let M_c : ℝ := C * prob.L ^ 2 * c₀ ^ 2
    have hM_c_nn : 0 ≤ M_c := by positivity
    have hcons : ∀ K : ℕ, (n : ℝ)⁻¹ * ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2 ≤
        M_c / ((K : ℝ) + 1) := fun K ↦ by
      have h1 := hC K
      have hα_sq : (prob.dprgdAlpha K) ^ 2 = c₀ ^ 2 / ((K : ℝ) + 1) := by
        rw [prob.dprgdAlpha_def]; dsimp only [c₀]; rw [mul_pow, inv_pow,
          Real.sq_sqrt (by positivity)]; ring
      rw [hα_sq] at h1; simpa only [M_c, mul_div_assoc'] using h1
    have hcons_ge : ∀ K : ℕ, 1 ≤ K →
        (n : ℝ)⁻¹ * ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2 ≤ M_c / K := fun K hK ↦
      (hcons K).trans (div_le_div_of_nonneg_left hM_c_nn
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) (by linarith))
    let B_g : ℝ := (prob.obj (ctx.projMean x₀) - prob.minObj) +
      3 * dprgdG1 prob C * c₀ ^ 3 + 3 * dprgdG2 prob C * c₀ ^ 4
    have hB_nn : 0 ≤ B_g := by
      have hmin := prob.minObj_le (ctx.projMean_mem_manifoldSet x₀)
      have hG1 := dprgdG1_nonneg prob hC0
      have hG2 := dprgdG2_nonneg prob (C := C)
      dsimp only [B_g]; positivity
    let M_g : ℝ := 4 * B_g / c₀
    refine ⟨⟨M_c, hM_c_nn, hcons, hcons_ge⟩, ⟨M_g, by positivity, fun K ↦ ?_⟩⟩
    have hsum_step := dprgd_sum_grad_le prob net ht hLpos hx₀ ht_bound (by linarith) hC K
    obtain ⟨k, hk, hwk⟩ := weighted_min_of_sum_le K
      (fun j _ ↦ div_pos (prob.dprgdAlpha_pos hLpos j) (by norm_num)) hsum_step
    have hrhs_le : B_g / ∑ j ∈ Finset.range (K + 1), prob.dprgdAlpha j / 4 ≤
        M_g / Real.sqrt ((K : ℝ) + 1) := by
      have hdenom_pos : 0 < (c₀ / 4) * Real.sqrt ((K : ℝ) + 1) :=
        mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
      exact (div_le_div_of_nonneg_left hB_nn hdenom_pos (dprgd_sum_alpha_ge prob K)).trans_eq
        (by dsimp only [M_g]; ring)
    exact ⟨k, hk, hwk.trans hrhs_le⟩

/-- Logarithmic-threshold version of `dprgd_convergence_of_bound` (`Theorem \label{thm:dprgd}`). -/
theorem dprgd_convergence
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_log : max ⌈Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))⌉
      ⌈Real.logb net.secondLargestSV (1 / 2)⌉ < (t : ℤ)) :
    (∃ M_c : ℝ, 0 ≤ M_c ∧
      (∀ K : ℕ, (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ K -
        replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ K))‖ ^ 2 ≤
        M_c / ((K : ℝ) + 1)) ∧
      (∀ K : ℕ, 1 ≤ K → (n : ℝ)⁻¹ * ‖dprgdSeq prob net t prob.dprgdAlpha x₀ K -
        replicateVec (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ K))‖ ^ 2 ≤
        M_c / K)) ∧
    (∃ M_g : ℝ, 0 ≤ M_g ∧
      ∀ K : ℕ, ∃ k ≤ K,
        ‖prob.avgRiemGrad (ctx.projMean (dprgdSeq prob net t prob.dprgdAlpha x₀ k))‖ ^ 2 ≤
          M_g / Real.sqrt ((K : ℝ) + 1)) :=
  dprgd_convergence_of_bound prob net ht hx₀
    (ht_bound_of_log ctx net hσ hdiam (le_of_lt ((le_max_left _ _).trans_lt ht_log)))
    (rho_lt_one_of_log net hσ ((le_max_right _ _).trans_lt ht_log))

/-- Joint `IsEpsStationary` convergence rate `O(1 / √(K + 1))` for DPRGD under the explicit
mixing bound (`Theorem \label{thm:dprgd}`). -/
theorem dprgd_isEpsStationary_of_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (hρ : 2 * net.secondLargestSV ^ t < 1) :
    ∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ K : ℕ, ∃ k ≤ K,
      prob.IsEpsStationary (M_s / Real.sqrt ((K : ℝ) + 1))
        (dprgdSeq prob net t prob.dprgdAlpha x₀ k) := by
  let x := dprgdSeq prob net t prob.dprgdAlpha x₀
  rcases eq_or_lt_of_le prob.L_nonneg with hL0 | hLpos
  · have h0 := dprgd_L_zero_bounds prob net ht hL0.symm hx₀ ht_bound hρ
    refine ⟨_, h0.2.1, fun K ↦ ⟨K, le_rfl, ?_⟩⟩
    have hK_mem : ∀ i, x K i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp (h0.1 K)).1
    have hsqrt_le : Real.sqrt ((K : ℝ) + 1) ≤ (K : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((K : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) K])
      calc Real.sqrt ((K : ℝ) + 1) ≤ Real.sqrt ((K : ℝ) + 1) * Real.sqrt ((K : ℝ) + 1) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) h1
        _ = (K : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    have hcons : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x K i - ctx.projMean (x K)‖ ^ 2 ≤
        ((n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2 /
          (1 - 2 * net.secondLargestSV ^ t) ^ 2) / Real.sqrt ((K : ℝ) + 1) := by
      have hnorm : ∑ i : Fin n, ‖x K i - ctx.projMean (x K)‖ ^ 2 =
          ‖x K - replicateVec (ctx.projMean (x K))‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [PiLp.sub_apply, replicateVec_apply]
      rw [hnorm]
      exact (h0.2.2.1 K).trans
        (div_le_div_of_nonneg_left h0.2.1 (Real.sqrt_pos.mpr (by positivity)) hsqrt_le)
    have hgrad : ‖prob.avgRiemGrad (ctx.projMean (x K))‖ ^ 2 ≤
        ((n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2 /
          (1 - 2 * net.secondLargestSV ^ t) ^ 2) / Real.sqrt ((K : ℝ) + 1) := by
      rw [h0.2.2.2.2 _ (ctx.projMean_mem_manifoldSet _), zero_pow (by norm_num)]
      exact div_nonneg h0.2.1 (Real.sqrt_nonneg _)
    exact prob.isEpsStationary_of_projMean hK_mem hcons hgrad
  · have hstay := (dprgdSeq_stay_and_consensus_dprgdAlpha_of_bound prob net ht hx₀ ht_bound).1
    obtain ⟨C, hC32, hC⟩ := dprgd_consensus_rate prob net ht hLpos hx₀ ht_bound hρ
    let c₀ : ℝ := min (ctx.γ / (24 * prob.L)) 1
    have hc₀_pos : 0 < c₀ := lt_min (div_pos ctx.γ_pos (mul_pos (by norm_num) hLpos)) zero_lt_one
    have hC0 : 0 ≤ C := by linarith
    let M_c : ℝ := C * prob.L ^ 2 * c₀ ^ 2
    have hcons : ∀ k : ℕ, (n : ℝ)⁻¹ * ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2 ≤
        M_c / ((k : ℝ) + 1) := fun k ↦ by
      have h1 := hC k
      have hα_sq : (prob.dprgdAlpha k) ^ 2 = c₀ ^ 2 / ((k : ℝ) + 1) := by
        rw [prob.dprgdAlpha_def]; dsimp only [c₀]; rw [mul_pow, inv_pow,
          Real.sq_sqrt (by positivity)]; ring
      rw [hα_sq] at h1; simpa only [M_c, mul_div_assoc'] using h1
    let B_s : ℝ := (prob.obj (ctx.projMean x₀) - prob.minObj) +
      3 * dprgdG1 prob C * c₀ ^ 3 + 3 * dprgdG2 prob C * c₀ ^ 4 + (3 / 4 : ℝ) * c₀ * M_c
    have hB_nn : 0 ≤ B_s := by
      have hmin := prob.minObj_le (ctx.projMean_mem_manifoldSet x₀)
      have hG1 := dprgdG1_nonneg prob hC0
      have hG2 := dprgdG2_nonneg prob (C := C)
      dsimp only [B_s]; positivity
    let M_s : ℝ := 4 * B_s / c₀
    refine ⟨M_s, by positivity, fun K ↦ ?_⟩
    let w : ℕ → ℝ := fun k ↦
      (n : ℝ)⁻¹ * ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2 +
        ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2
    have hsum_w : ∑ k ∈ Finset.range (K + 1), (prob.dprgdAlpha k / 4) * w k ≤ B_s := by
      have hsum_grad := dprgd_sum_grad_le prob net ht hLpos hx₀ ht_bound (by linarith) hC K
      have hsum_cons : ∑ k ∈ Finset.range (K + 1),
          (prob.dprgdAlpha k / 4) *
            ((n : ℝ)⁻¹ * ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2) ≤
          (3 / 4 : ℝ) * c₀ * M_c := by
        calc ∑ k ∈ Finset.range (K + 1),
              (prob.dprgdAlpha k / 4) * ((n : ℝ)⁻¹ * ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2)
            ≤ ∑ k ∈ Finset.range (K + 1), (prob.dprgdAlpha k / 4) * (M_c / ((k : ℝ) + 1)) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcons k)
                (div_nonneg (prob.dprgdAlpha_nonneg k) (by norm_num))
          _ = (c₀ * M_c / 4) *
                ∑ k ∈ Finset.range (K + 1), ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [prob.dprgdAlpha_def]; dsimp only [c₀]
              have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
              calc ((Real.sqrt ((k : ℝ) + 1))⁻¹ * c₀ / 4) * (M_c / ((k : ℝ) + 1))
                  = (c₀ * M_c / 4) *
                      ((Real.sqrt ((k : ℝ) + 1))⁻¹ / (Real.sqrt ((k : ℝ) + 1) ^ 2)) := by
                    rw [hsq]; ring
                _ = (c₀ * M_c / 4) * ((Real.sqrt ((k : ℝ) + 1))⁻¹) ^ 3 := by rw [inv_pow]; ring
          _ ≤ (c₀ * M_c / 4) * 3 :=
              mul_le_mul_of_nonneg_left (sum_inv_sqrt_cube_le K) (by positivity)
          _ = (3 / 4 : ℝ) * c₀ * M_c := by ring
      have heq : ∑ k ∈ Finset.range (K + 1), (prob.dprgdAlpha k / 4) * w k =
          (∑ k ∈ Finset.range (K + 1),
            (prob.dprgdAlpha k / 4) * ((n : ℝ)⁻¹ * ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2)) +
          (∑ k ∈ Finset.range (K + 1),
            (prob.dprgdAlpha k / 4) * ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [w]; ring
      rw [heq]; dsimp only [B_s]; linarith
    obtain ⟨k, hk, hwk⟩ := weighted_min_of_sum_le K
      (fun j _ ↦ div_pos (prob.dprgdAlpha_pos hLpos j) (by norm_num)) hsum_w
    have hw_le : w k ≤ M_s / Real.sqrt ((K : ℝ) + 1) := by
      have hdenom_pos : 0 < (c₀ / 4) * Real.sqrt ((K : ℝ) + 1) :=
        mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
      exact hwk.trans ((div_le_div_of_nonneg_left hB_nn hdenom_pos
        (dprgd_sum_alpha_ge prob K)).trans_eq (by dsimp only [M_s]; ring))
    have hnorm_sum : ∑ i : Fin n, ‖x k i - ctx.projMean (x k)‖ ^ 2 =
        ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [PiLp.sub_apply, replicateVec_apply]
    have hcons_k : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x k i - ctx.projMean (x k)‖ ^ 2 ≤
        M_s / Real.sqrt ((K : ℝ) + 1) := by
      rw [hnorm_sum]
      exact (le_add_of_nonneg_right (sq_nonneg ‖prob.avgRiemGrad (ctx.projMean (x k))‖)).trans hw_le
    have hgrad_k : ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2 ≤ M_s / Real.sqrt ((K : ℝ) + 1) :=
      (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (sq_nonneg _))).trans hw_le
    exact ⟨k, hk, prob.isEpsStationary_of_projMean
      ((ctx.mem_neighborhood_iff.mp (hstay k)).1) hcons_k hgrad_k⟩

/-- Logarithmic-threshold version of `dprgd_isEpsStationary_of_bound`
(`Theorem \label{thm:dprgd}`). -/
theorem dprgd_isEpsStationary
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
    (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood)
    (ht_log : max ⌈Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))⌉
      ⌈Real.logb net.secondLargestSV (1 / 2)⌉ < (t : ℤ)) :
    ∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ K : ℕ, ∃ k ≤ K,
      prob.IsEpsStationary (M_s / Real.sqrt ((K : ℝ) + 1))
        (dprgdSeq prob net t prob.dprgdAlpha x₀ k) :=
  dprgd_isEpsStationary_of_bound prob net ht hx₀
    (ht_bound_of_log ctx net hσ hdiam (le_of_lt ((le_max_left _ _).trans_lt ht_log)))
    (rho_lt_one_of_log net hσ ((le_max_right _ _).trans_lt ht_log))

end Convergence

end Papers.arxiv_2304_08241
