module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_02423.BregmanStability
public import Papers.arxiv_2311_02423.OnePointMartingale
public import Papers.arxiv_2311_02423.SpectralTrapping

import Papers.arxiv_2311_02423.GeneralGamesMartingale
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Local Attraction to Variationally Stable Equilibria in General Quantum Games (Theorem 4)

Formalizes Theorem 4 (`\label{thm:VS}`, `Body/GeneralGames.tex:31-60`,
`Appendix/App-General.tex:113-431`) of `arXiv:2311.02423v1` for general `N`-player quantum games
under Algorithm 1 (`(3MW)` with one-point bandit feedback `(1PE)`), under standard Lean axioms:

- `Papers.arxiv_2311_02423.onePoint_variationalStability_local_attraction_ball`: for any
  variationally stable equilibrium `Xstar`, any confidence tolerance `η ∈ (0, 1)`, and any
  step-size and sampling-radius schedules `γ, δ` satisfying `∑ γ_t = ∞`, `∑ γ_t δ_t < ∞`, and
  `∑ γ_t^2 / δ_t^2 < ∞`, there exists a Euclidean radius `r₀ > 0` such that every `(3MW)+(1PE)`
  process initialized in `Metric.ball Xstar r₀` converges to `Xstar` with probability at least
  `1 - η`.
- `Papers.arxiv_2311_02423.onePoint_variationalStability_local_attraction`: neighborhood
  formulation (`∃ U ∈ 𝓝 Xstar, ...`) deduced directly from the Euclidean ball theorem.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 3: One-Step Template, Spectral-Gap Trapping, Pathwise Drift, and Theorem 4 -/

section LocalAttraction

section LocalHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
  {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}
  {Ω : Type*} [MeasurableSpace Ω]

private abbrev IsSmoothGrad (G : QuantumGame ι d Outcomes) (L : ℝ) : Prop :=
  ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
    ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖

private abbrev IsVSBall (G : QuantumGame ι d Outcomes) (Xstar : JointMatrix d) (r : ℝ) : Prop :=
  ∀ X ∈ Metric.closedBall Xstar r ∩ jointSpectraplex d, X ≠ Xstar →
    ∑ i, RCLike.re (G.payoffGrad i X * (X i - Xstar i)).trace < 0

private abbrev HasSpecGap (G : QuantumGame ι d Outcomes) (Xstar : JointMatrix d)
    (ψstar : ∀ i, EuclideanSpace ℂ (d i)) (Δ : ℝ) : Prop :=
  ∀ i, ∀ w : EuclideanSpace ℂ (d i), ‖w‖ = 1 →
    Δ * (1 - ‖⟪ψstar i, w⟫_ℂ‖ ^ 2) ≤
      RCLike.re (star (ψstar i).ofLp ⬝ᵥ (G.payoffGrad i Xstar).mulVec (ψstar i).ofLp) -
        RCLike.re (star w.ofLp ⬝ᵥ (G.payoffGrad i Xstar).mulVec w.ofLp)

private lemma telescope_bregman_bound [Nonempty ι] (P : OnePointProcess G Ω)
    {U : JointMatrix d} (hU : U ∈ jointSpectraplex d) {B L : ℝ} (hL_nn : 0 ≤ L)
    (hB_obs : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) (hSmooth : IsSmoothGrad G L)
    (hγ_nn : ∀ t, 0 ≤ P.γ t) (T₀ : ℕ) (hγδ_sum : Summable (fun t ↦ P.γ t * P.δ t))
    (hγδ2_sum : Summable (fun t ↦ (P.γ t) ^ 2 / (P.δ t) ^ 2))
    (hT₀_bias : biasConst d L * (∑' k, P.γ (k + T₀) * P.δ (k + T₀)) < 1)
    (hT₀_err : errConst d B * (∑' k, (P.γ (k + T₀)) ^ 2 / (P.δ (k + T₀)) ^ 2) < 1)
    (k : ℕ) (ω : Ω) :
    jointRealRelativeEntropy U (P.primalSeq ω (k + T₀)) -
        jointRealRelativeEntropy U (P.primalSeq ω T₀) ≤
      (∑ j ∈ Finset.range k, P.γ (j + T₀) * ∑ i, RCLike.re (G.payoffGrad i
          (P.primalSeq ω (j + T₀)) * (P.primalSeq ω (j + T₀) i - U i)).trace) + 2 +
        ∑ j ∈ Finset.range k, P.γ (j + T₀) *
          jointReTraceCLM (stepNoise P (j + T₀) ω) (P.primalSeq ω (j + T₀) - U) := by
  have hstep (j : ℕ) (_ : j ∈ Finset.range k) :
      jointRealRelativeEntropy U (P.primalSeq ω (j + 1 + T₀)) -
        jointRealRelativeEntropy U (P.primalSeq ω (j + T₀)) ≤
        P.γ (j + T₀) * (∑ i, RCLike.re (G.payoffGrad i (P.primalSeq ω (j + T₀)) *
          (P.primalSeq ω (j + T₀) i - U i)).trace) + biasConst d L * (P.γ (j + T₀) * P.δ (j + T₀))
        + errConst d B * ((P.γ (j + T₀)) ^ 2 / (P.δ (j + T₀)) ^ 2) +
        P.γ (j + T₀) * jointReTraceCLM (stepNoise P (j + T₀) ω) (P.primalSeq ω (j + T₀) - U) := by
    set t := j + T₀; have hXt := P.primalSeq_mem_jointSpectraplex ω t
    have htmpl := jointRealRelativeEntropy_mmwPrimalSeq_succ_le (Y₀ := P.Y₀ ω) (γ := P.γ)
      (Vhat := fun s ↦ P.est s ω) hU (P.Y₀_hermitian ω) (fun s i ↦ P.est_isHermitian s ω i) t
    simp_rw [← OnePointProcess.primalSeq_def] at htmpl
    rw [show t + 1 = j + 1 + T₀ by omega] at htmpl
    have hsplit : P.est t ω = jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t)) +
        (pivotGrad G (P.δ t) (P.primalSeq ω t) -
          jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))) + stepNoise P t ω := by
      rw [stepNoise_def, pivotGrad_def]; abel
    have hmain : jointReTraceCLM (jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t)))
        (P.primalSeq ω t - U) = ∑ i : ι, RCLike.re (G.payoffGrad i (P.primalSeq ω t) *
          (P.primalSeq ω t i - U i)).trace := by
      rw [jointReTraceCLM_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [jointProjTraceless_apply, QuantumGame.jointPayoffGrad_apply, PiLp.sub_apply]
      exact re_trace_projTraceless_mul_sub_of_isDensityMatrix
        (G.payoffGrad_isHermitian i fun l ↦
          (isDensityMatrix_of_mem_jointSpectraplex hXt l).isHermitian)
        (isDensityMatrix_of_mem_jointSpectraplex hXt i)
          (isDensityMatrix_of_mem_jointSpectraplex hU i)
    have hbias : P.γ t * jointReTraceCLM (pivotGrad G (P.δ t) (P.primalSeq ω t) -
          jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))) (P.primalSeq ω t - U) ≤
          biasConst d L * (P.γ t * P.δ t) := by
      have hδ_nn : 0 ≤ P.δ t := (P.δ_pos t).le
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans <| (abs_jointReTrace_le _ _).trans <|
        mul_le_mul (norm_pivotGrad_sub_le P hL_nn hSmooth t ω)
          (norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex hXt hU)
          (norm_nonneg _) (by positivity)) (hγ_nn t)).trans_eq (by ring)
    have herr : (P.γ t ^ 2 / 2) * ‖P.est t ω‖ ^ 2 ≤ errConst d B * ((P.γ t) ^ 2 / (P.δ t) ^ 2) := by
      rw [OnePointProcess.est_def]
      exact (mul_le_mul_of_nonneg_left (norm_onePointEst_sq_le G (δ := P.δ t) (ω := P.outcome t ω)
        (card_basisIndex_le_onePointMaxTangentDim d) (fun i ↦ hB_obs i (P.outcome t ω))
        (P.dirIdx t ω)) (by positivity)).trans_eq (by ring)
    have htr : ∑ i : ι, RCLike.re (P.est t ω i * (P.primalSeq ω t i - U i)).trace =
        jointReTraceCLM (P.est t ω) (P.primalSeq ω t - U) := by
      rw [jointReTraceCLM_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply]
    have hlin : P.γ t * ∑ i : ι, RCLike.re (P.est t ω i * (P.primalSeq ω t i - U i)).trace =
        P.γ t * (∑ i : ι, RCLike.re (G.payoffGrad i (P.primalSeq ω t) *
          (P.primalSeq ω t i - U i)).trace) +
        P.γ t * jointReTraceCLM (pivotGrad G (P.δ t) (P.primalSeq ω t) -
          jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))) (P.primalSeq ω t - U) +
        P.γ t * jointReTraceCLM (stepNoise P t ω) (P.primalSeq ω t - U) := by
      rw [htr, hsplit, map_add, map_add, add_apply, add_apply, hmain]; ring
    rw [hlin] at htmpl; linarith only [htmpl, hbias, herr]
  have htel := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun j ↦ jointRealRelativeEntropy U (P.primalSeq ω (j + T₀))) k,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, show P.primalSeq ω (0 + T₀) = P.primalSeq ω T₀ by simp] at htel
  linarith [mul_sum_range_le_of_tsum_lt (by positivity)
    (fun t ↦ mul_nonneg (hγ_nn t) (P.δ_pos t).le) hγδ_sum hT₀_bias k,
    mul_sum_range_le_of_tsum_lt (by positivity) (fun _ ↦ by positivity) hγδ2_sum hT₀_err k]

private lemma norm_primalSeq_T₀_sub_lt (P : OnePointProcess G Ω) {Xstar : JointMatrix d}
    {B r₀ r₀' : ℝ} (hB_obs : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) (hγ_nn : ∀ t, 0 ≤ P.γ t) (T₀ : ℕ)
    (hr₀_pert : ∀ Y₀ W : JointMatrix d, (∀ i, (Y₀ i).IsHermitian) → (∀ i, (W i).IsHermitian) →
      ‖W‖ ≤ ∑ s ∈ Finset.range T₀, P.γ s * Real.sqrt
        ((Fintype.card ι : ℝ) * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 / (P.δ s) ^ 2) →
      ‖jointMmwMap Y₀ - Xstar‖ < r₀ → ‖jointMmwMap (Y₀ + W) - Xstar‖ < r₀')
    {ω : Ω} (hinit : P.primalSeq ω 0 ∈ Metric.ball Xstar r₀) :
    ‖P.primalSeq ω T₀ - Xstar‖ < r₀' := by
  let W₀ : JointMatrix d := ∑ s ∈ Finset.range T₀, P.γ s • P.est s ω
  have hW₀_herm (i : ι) : (W₀ i).IsHermitian := by
    rw [show W₀ i = ∑ s ∈ Finset.range T₀, P.γ s • P.est s ω i by simp [W₀, WithLp.ofLp_sum],
      Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun s _ ↦ ((P.est_isHermitian s ω i).smul (IsSelfAdjoint.all _)).eq
  have hW₀_norm : ‖W₀‖ ≤ ∑ s ∈ Finset.range T₀, P.γ s * Real.sqrt
      ((Fintype.card ι : ℝ) * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 / (P.δ s) ^ 2) :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun s _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ_nn s)]
      exact mul_le_mul_of_nonneg_left (norm_est_le_sqrt_bound P s hB_obs ω) (hγ_nn s)
  rw [Metric.mem_ball, dist_eq_norm, show P.primalSeq ω 0 = jointMmwMap (P.Y₀ ω) from PiLp.ext
    fun i ↦ by rw [OnePointProcess.primalSeq_def, mmwPrimalSeq_apply, mmwDualSeq_zero,
      jointMmwMap_apply]] at hinit
  rw [show P.primalSeq ω T₀ = jointMmwMap (P.Y₀ ω + W₀) from PiLp.ext fun i ↦ by
    rw [OnePointProcess.primalSeq_def, mmwPrimalSeq_apply, mmwDualSeq_eq_add_sum,
      jointMmwMap_apply]]
  exact hr₀_pert (P.Y₀ ω) W₀ (P.Y₀_hermitian ω) hW₀_herm hW₀_norm hinit

private lemma bregman_bound_Ustar_step [Nonempty ι] (P : OnePointProcess G Ω)
    {Xstar Ustar : JointMatrix d} (hUstar_mem : Ustar ∈ jointSpectraplex d)
    {r₁ r_ball B L M_V r₀' : ℝ} (hL_nn : 0 ≤ L) (hMV_ge : 1 ≤ M_V) (hr₁_le : r₁ ≤ r_ball)
    (hVS_ball : IsVSBall G Xstar r_ball) (hB_obs : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B)
    (hSmooth : IsSmoothGrad G L) (hMV_bdd : ∀ i, ∀ Z ∈ jointSpectraplex d, ‖G.payoffGrad i Z‖ ≤ M_V)
    (hγ_nn : ∀ t, 0 ≤ P.γ t) (T₀ k : ℕ) (hγδ_sum : Summable (fun t ↦ P.γ t * P.δ t))
    (hγδ2_sum : Summable (fun t ↦ (P.γ t) ^ 2 / (P.δ t) ^ 2))
    (hT₀_bias : biasConst d L * (∑' j, P.γ (j + T₀) * P.δ (j + T₀)) < 1)
    (hT₀_err : errConst d B * (∑' j, (P.γ (j + T₀)) ^ 2 / (P.δ (j + T₀)) ^ 2) < 1)
    {ω : Ω} (hU_dist : ∀ i, ‖Xstar i - Ustar i‖ ≤ 2 * Real.sqrt r₀')
    (hU_norm : ‖Xstar - Ustar‖ ≤ 2 * Real.sqrt (Fintype.card ι : ℝ))
    (hD_T₀ : jointRealRelativeEntropy Ustar (P.primalSeq ω T₀) ≤ 2 * (Fintype.card ι : ℝ))
    (hM_k : |partialSum (scalarNoiseStep P Xstar T₀) k ω| < 1) (hS_k : ‖vecNoiseSum P T₀ k ω‖ < 1)
    (hIH : ∀ j < k, ‖P.primalSeq ω (j + T₀) - Xstar‖ < r₁) :
    jointRealRelativeEntropy Ustar (P.primalSeq ω (k + T₀)) ≤
      (2 * (Fintype.card ι : ℝ) + 2 * Real.sqrt (Fintype.card ι : ℝ) + 3) +
        (2 * (Fintype.card ι : ℝ) * M_V * Real.sqrt r₀') *
          (∑ j ∈ Finset.range k, P.γ (j + T₀)) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have htel := telescope_bregman_bound P hUstar_mem hL_nn hB_obs hSmooth hγ_nn T₀ hγδ_sum hγδ2_sum
    hT₀_bias hT₀_err k ω
  have hdrift_le : ∑ j ∈ Finset.range k, P.γ (j + T₀) * ∑ i, RCLike.re (G.payoffGrad i
        (P.primalSeq ω (j + T₀)) * (P.primalSeq ω (j + T₀) i - Ustar i)).trace ≤
      (2 * N * M_V * Real.sqrt r₀') * ∑ j ∈ Finset.range k, P.γ (j + T₀) := by
    rw [mul_comm, Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left ?_ (hγ_nn _)
    have hXj_mem := P.primalSeq_mem_jointSpectraplex ω (j + T₀)
    have hXj_ball : P.primalSeq ω (j + T₀) ∈ Metric.closedBall Xstar r_ball := by
      rw [Metric.mem_closedBall,
        dist_eq_norm]; exact (hIH j (Finset.mem_range.mp hj)).le.trans hr₁_le
    have heq : ∑ i : ι, RCLike.re (G.payoffGrad i (P.primalSeq ω (j + T₀)) *
          (P.primalSeq ω (j + T₀) i - Ustar i)).trace =
        (∑ i : ι, RCLike.re (G.payoffGrad i (P.primalSeq ω (j + T₀)) *
          (P.primalSeq ω (j + T₀) i - Xstar i)).trace) +
        ∑ i : ι, RCLike.re (G.payoffGrad i (P.primalSeq ω (j + T₀)) *
          (Xstar i - Ustar i)).trace := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← map_add, ← Matrix.trace_add, ← mul_add]; congr 3; abel
    have hvs : ∑ i : ι, RCLike.re (G.payoffGrad i (P.primalSeq ω (j + T₀)) *
        (P.primalSeq ω (j + T₀) i - Xstar i)).trace ≤ 0 := by
      by_cases hx : P.primalSeq ω (j + T₀) = Xstar
      · simp [hx]
      · exact (hVS_ball _ ⟨hXj_ball, hXj_mem⟩ hx).le
    have hpert : ∑ i : ι, RCLike.re (G.payoffGrad i (P.primalSeq ω (j + T₀)) *
          (Xstar i - Ustar i)).trace ≤ 2 * N * M_V * Real.sqrt r₀' :=
      (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans <|
        (abs_re_trace_mul_le (G.payoffGrad_isHermitian i fun l ↦
          (isDensityMatrix_of_mem_jointSpectraplex hXj_mem l).isHermitian)).trans <|
        mul_le_mul (hMV_bdd i _ hXj_mem) (hU_dist i) (norm_nonneg _) (by linarith)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    linarith
  have hnoise_le : ∑ j ∈ Finset.range k, P.γ (j + T₀) *
        jointReTraceCLM (stepNoise P (j + T₀) ω) (P.primalSeq ω (j + T₀) - Ustar) ≤
      1 + 2 * Real.sqrt N := by
    have hsplit : ∑ j ∈ Finset.range k, P.γ (j + T₀) *
          jointReTraceCLM (stepNoise P (j + T₀) ω) (P.primalSeq ω (j + T₀) - Ustar) =
        partialSum (scalarNoiseStep P Xstar T₀) k ω +
          jointReTraceCLM (vecNoiseSum P T₀ k ω) (Xstar - Ustar) := by
      rw [partialSum_def, map_sum, FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [scalarNoiseStep_def]
        simp only [map_smul, smul_apply, smul_eq_mul, ← mul_add, ← map_add, sub_add_sub_cancel]
    have hS_pert : jointReTraceCLM (vecNoiseSum P T₀ k ω) (Xstar - Ustar) ≤ 2 * Real.sqrt N :=
      ((le_abs_self _).trans (abs_jointReTrace_le _ _)).trans <|
        (mul_le_mul hS_k.le hU_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith [le_abs_self (partialSum (scalarNoiseStep P Xstar T₀) k ω)]
  linarith

private lemma rayleigh_gap_dualSeq_step [Nonempty ι] (P : OnePointProcess G Ω)
    {Xstar : JointMatrix d} (hXstar_mem : Xstar ∈ jointSpectraplex d)
    {ψstar : ∀ i, EuclideanSpace ℂ (d i)} (hψ_norm : ∀ i, ‖ψstar i‖ = 1)
    {r₁ L M_V r₀' Δ : ℝ} (hL_nn : 0 ≤ L) (hMV_ge : 1 ≤ M_V) (hSmooth : IsSmoothGrad G L)
    (hMV_bdd : ∀ i, ∀ Z ∈ jointSpectraplex d, ‖G.payoffGrad i Z‖ ≤ M_V) (hγ_nn : ∀ t, 0 ≤ P.γ t)
    (T₀ k : ℕ) (hγδ_sum : Summable (fun t ↦ P.γ t * P.δ t)) (hΔ_pos : 0 < Δ)
    (h2Lr₁ : 2 * L * r₁ ≤ Δ / 4) (hr₀'_gap : 2 * Δ * r₀' + 2 * M_V * Real.sqrt r₀' ≤ Δ / 4)
    (hΔ_gap : HasSpecGap G Xstar ψstar Δ)
    (hT₀_bias_norm : biasNormConst d L * (∑' j, P.γ (j + T₀) * P.δ (j + T₀)) < 1)
    {ω : Ω} (hS_k : ‖vecNoiseSum P T₀ k ω‖ < 1)
    (hIH : ∀ j < k, ‖P.primalSeq ω (j + T₀) - Xstar‖ < r₁)
    (i : ι) {u₀ : EuclideanSpace ℂ (d i)} {lam₀ : ℝ} (hu₀ : ‖u₀‖ = 1)
    (hoverlap : 1 - ‖⟪ψstar i, u₀⟫_ℂ‖ ^ 2 < 2 * r₀')
    (hup_dist : ‖pureStateDensity u₀ - pureStateDensity (ψstar i)‖ < 2 * Real.sqrt r₀')
    (hray_u₀ : RCLike.re (star u₀.ofLp ⬝ᵥ (P.dualSeq ω T₀ i).mulVec u₀.ofLp) = lam₀)
    (hray_orth : ∀ w : EuclideanSpace ℂ (d i), ‖w‖ = 1 → ⟪u₀, w⟫_ℂ = 0 →
      RCLike.re (star w.ofLp ⬝ᵥ (P.dualSeq ω T₀ i).mulVec w.ofLp) ≤
        lam₀ - Real.log ((1 - r₀') / r₀')) :
    ∀ w : EuclideanSpace ℂ (d i), ‖w‖ = 1 → ⟪u₀, w⟫_ℂ = 0 →
      RCLike.re (star w.ofLp ⬝ᵥ (P.dualSeq ω (k + T₀) i).mulVec w.ofLp) ≤
        RCLike.re (star u₀.ofLp ⬝ᵥ (P.dualSeq ω (k + T₀) i).mulVec u₀.ofLp) -
          ((Real.log ((1 - r₀') / r₀') - 4) + (Δ / 2) * (∑ j ∈ Finset.range k, P.γ (j + T₀))) := by
  let biasTerm : ℕ → JointMatrix d := fun j ↦
    pivotGrad G (P.δ (j + T₀)) (P.primalSeq ω (j + T₀)) -
      jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω (j + T₀)))
  let W_tail : JointMatrix d :=
    (∑ j ∈ Finset.range k, P.γ (j + T₀) • biasTerm j) + vecNoiseSum P T₀ k ω
  have hW_tail_norm : ‖W_tail‖ ≤ 2 := by
    have hbias_le : ‖∑ j ∈ Finset.range k, P.γ (j + T₀) • biasTerm j‖ ≤ 1 :=
      ((norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ_nn _)]
        exact (mul_le_mul_of_nonneg_left (norm_pivotGrad_sub_le P hL_nn hSmooth (j + T₀) ω)
          (hγ_nn _)).trans_eq (by ring)).trans_eq (Finset.mul_sum _ _ _).symm).trans <|
        mul_sum_range_le_of_tsum_lt (by positivity)
          (fun t ↦ mul_nonneg (hγ_nn t) (P.δ_pos t).le) hγδ_sum hT₀_bias_norm k
    exact (norm_add_le _ _).trans (by linarith)
  have hH_eq : P.dualSeq ω (k + T₀) i = P.dualSeq ω T₀ i + W_tail i +
      ∑ j ∈ Finset.range k, P.γ (j + T₀) •
        projTraceless (G.payoffGrad i (P.primalSeq ω (j + T₀))) := by
    have hadd : P.dualSeq ω (k + T₀) = P.dualSeq ω T₀ +
        ∑ j ∈ Finset.range k, P.γ (j + T₀) • P.est (j + T₀) ω := by
      clear hW_tail_norm hS_k hIH; induction k with
      | zero => simp
      | succ m ih =>
        rw [show m + 1 + T₀ = (m + T₀) + 1 by omega, OnePointProcess.dualSeq_def, mmwDualSeq_succ,
          ← OnePointProcess.dualSeq_def, ih, Finset.sum_range_succ, add_assoc]
    have hsum_eq : ∑ j ∈ Finset.range k, P.γ (j + T₀) • P.est (j + T₀) ω = W_tail +
        ∑ j ∈ Finset.range k, P.γ (j + T₀) •
          jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω (j + T₀))) := by
      dsimp only [W_tail]; rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← smul_add, ← smul_add]; congr 1; dsimp only [biasTerm]; rw [stepNoise_def]; abel
    have hdual : P.dualSeq ω (k + T₀) = P.dualSeq ω T₀ + W_tail +
        ∑ j ∈ Finset.range k, P.γ (j + T₀) •
          jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω (j + T₀))) := by
      rw [hadd, hsum_eq, ← add_assoc]
    simpa [PiLp.add_apply, WithLp.ofLp_sum, jointProjTraceless_apply,
      QuantumGame.jointPayoffGrad_apply] using congrArg (fun Z : JointMatrix d ↦ Z i) hdual
  have hray_split (v : EuclideanSpace ℂ (d i)) :
      RCLike.re (star v.ofLp ⬝ᵥ (P.dualSeq ω (k + T₀) i).mulVec v.ofLp) =
        RCLike.re (star v.ofLp ⬝ᵥ (P.dualSeq ω T₀ i).mulVec v.ofLp) +
        RCLike.re (star v.ofLp ⬝ᵥ (W_tail i).mulVec v.ofLp) +
        ∑ j ∈ Finset.range k, P.γ (j + T₀) * RCLike.re (star v.ofLp ⬝ᵥ
          (projTraceless (G.payoffGrad i (P.primalSeq ω (j + T₀)))).mulVec v.ofLp) := by
    rw [hH_eq, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      map_add, map_add]
    congr 1; rw [Matrix.sum_mulVec, dotProduct_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re]
  intro w hw horth
  have hWi : ‖W_tail i‖ ≤ 2 := (PiLp.norm_apply_le W_tail i).trans hW_tail_norm
  have hW_diff : RCLike.re (star u₀.ofLp ⬝ᵥ (W_tail i).mulVec u₀.ofLp) -
      RCLike.re (star w.ofLp ⬝ᵥ (W_tail i).mulVec w.ofLp) ≥ -4 := by
    linarith [(abs_le.mp ((abs_rayleigh_le_norm (W_tail i) hu₀).trans hWi)).1,
      (abs_le.mp ((abs_rayleigh_le_norm (W_tail i) hw).trans hWi)).2]
  have hY₀_diff : RCLike.re (star u₀.ofLp ⬝ᵥ (P.dualSeq ω T₀ i).mulVec u₀.ofLp) -
      RCLike.re (star w.ofLp ⬝ᵥ (P.dualSeq ω T₀ i).mulVec w.ofLp) ≥
      Real.log ((1 - r₀') / r₀') := by rw [hray_u₀]; linarith [hray_orth w hw horth]
  have hsum_gap : (Δ / 2) * (∑ j ∈ Finset.range k, P.γ (j + T₀)) ≤
      (∑ j ∈ Finset.range k, P.γ (j + T₀) * RCLike.re (star u₀.ofLp ⬝ᵥ
        (projTraceless (G.payoffGrad i (P.primalSeq ω (j + T₀)))).mulVec u₀.ofLp)) -
      ∑ j ∈ Finset.range k, P.γ (j + T₀) * RCLike.re (star w.ofLp ⬝ᵥ
        (projTraceless (G.payoffGrad i (P.primalSeq ω (j + T₀)))).mulVec w.ofLp) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← mul_sub, mul_comm (Δ / 2)]; refine mul_le_mul_of_nonneg_left ?_ (hγ_nn _)
    have hXj_mem := P.primalSeq_mem_jointSpectraplex ω (j + T₀)
    rw [rayleigh_sub_projTraceless_eq (G.payoffGrad_isHermitian i fun l ↦
      (isDensityMatrix_of_mem_jointSpectraplex hXj_mem l).isHermitian) hu₀ hw]
    set A_j := G.payoffGrad i (P.primalSeq ω (j + T₀)); set Astar := G.payoffGrad i Xstar
    have htermA : -(2 * M_V * Real.sqrt r₀') ≤
        RCLike.re (star u₀.ofLp ⬝ᵥ Astar.mulVec u₀.ofLp) -
          RCLike.re (star (ψstar i).ofLp ⬝ᵥ Astar.mulVec (ψstar i).ofLp) := by
      rw [← trace_mul_pureStateDensity Astar u₀, ← trace_mul_pureStateDensity Astar (ψstar i),
        ← map_sub, ← Matrix.trace_sub, ← mul_sub]
      have habs : |RCLike.re (Astar *
          (pureStateDensity u₀ - pureStateDensity (ψstar i))).trace| ≤ 2 * M_V * Real.sqrt r₀' :=
        (abs_re_trace_mul_le (G.payoffGrad_isHermitian i fun l ↦
          (isDensityMatrix_of_mem_jointSpectraplex hXstar_mem l).isHermitian)).trans <|
        (mul_le_mul (hMV_bdd i Xstar hXstar_mem) hup_dist.le (norm_nonneg _)
          (by linarith)).trans_eq (by ring)
      linarith [(abs_le.mp habs).1]
    have htermB : Δ * (1 - 2 * r₀') ≤
        RCLike.re (star (ψstar i).ofLp ⬝ᵥ Astar.mulVec (ψstar i).ofLp) -
          RCLike.re (star w.ofLp ⬝ᵥ Astar.mulVec w.ofLp) := by
      have hbessel := norm_inner_sq_le_one_sub_of_orth (hψ_norm i) hu₀ hw horth
      exact (mul_le_mul_of_nonneg_left (by linarith) hΔ_pos.le).trans (hΔ_gap i w hw)
    have hdiff_norm : ‖A_j - Astar‖ ≤ L * r₁ := (hSmooth i _ hXj_mem Xstar hXstar_mem).trans
      (mul_le_mul_of_nonneg_left (hIH j (Finset.mem_range.mp hj)).le hL_nn)
    have hC1 := (abs_rayleigh_le_norm (A_j - Astar) hu₀).trans hdiff_norm
    have hC2 := (abs_rayleigh_le_norm (A_j - Astar) hw).trans hdiff_norm
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub] at hC1 hC2
    linarith [(abs_le.mp hC1).1, (abs_le.mp hC2).2]
  linarith [hray_split u₀, hray_split w]

private lemma exists_spectral_trapping_radius [Nonempty ι] (G : QuantumGame ι d Outcomes)
    {Xstar : JointMatrix d} (hXstar_mem : Xstar ∈ jointSpectraplex d)
    {ψstar : ∀ i, EuclideanSpace ℂ (d i)} (hψ_norm : ∀ i, ‖ψstar i‖ = 1)
    (hψ_eq : ∀ i, Xstar i = pureStateDensity (ψstar i))
    {r₁ r_ball B L M_V Δ : ℝ} (hL_nn : 0 ≤ L) (hMV_ge : 1 ≤ M_V) (hSmooth : IsSmoothGrad G L)
    (hMV_bdd : ∀ i, ∀ Z ∈ jointSpectraplex d, ‖G.payoffGrad i Z‖ ≤ M_V) (hΔ_pos : 0 < Δ)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r_ball) (h2Lr₁ : 2 * L * r₁ ≤ Δ / 4)
    (hVS_ball : IsVSBall G Xstar r_ball) (hΔ_gap : HasSpecGap G Xstar ψstar Δ)
    (hB_obs : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) :
    ∃ r₀' > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : OnePointProcess G Ω) (T₀ : ℕ),
      (∀ t, 0 ≤ P.γ t) → Summable (fun t ↦ P.γ t * P.δ t) →
      Summable (fun t ↦ (P.γ t) ^ 2 / (P.δ t) ^ 2) →
      biasNormConst d L * (∑' k, P.γ (k + T₀) * P.δ (k + T₀)) < 1 →
      biasConst d L * (∑' k, P.γ (k + T₀) * P.δ (k + T₀)) < 1 →
      errConst d B * (∑' k, (P.γ (k + T₀)) ^ 2 / (P.δ (k + T₀)) ^ 2) < 1 →
      ∀ ω, ‖P.primalSeq ω T₀ - Xstar‖ < r₀' →
        (∀ k, |partialSum (scalarNoiseStep P Xstar T₀) k ω| < 1) →
        (∀ k, ‖vecNoiseSum P T₀ k ω‖ < 1) →
        ∀ k : ℕ, ‖P.primalSeq ω (k + T₀) - Xstar‖ < r₁ := by
  set N : ℝ := (Fintype.card ι : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set δ_coord : ℝ := r₁ / Real.sqrt N
  have hδ_pos : 0 < δ_coord := div_pos hr₁_pos (Real.sqrt_pos.mpr hN_pos)
  set dmax : ℝ := ∑ i : ι, (Fintype.card (d i) : ℝ)
  have hdmax_ge (i : ι) : (Fintype.card (d i) : ℝ) ≤ dmax := Finset.single_le_sum
    (f := fun j : ι ↦ (Fintype.card (d j) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
  have hdmax_pos : 0 < dmax :=
    lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos) (hdmax_ge (Classical.arbitrary ι))
  set C_num : ℝ := 2 * N + 2 * Real.sqrt N + 3
  set G_req : ℝ := max 1 (max (Real.log (6 * dmax / δ_coord) + 1) (18 * C_num / δ_coord ^ 2 + 1))
  set r₀' : ℝ := min (1 / 5) <| min ((Δ / (8 * (Δ + M_V))) ^ 2) <|
    min ((1 + Real.exp (G_req + 4))⁻¹) <|
    min ((δ_coord / 7) ^ 2) ((Δ * (δ_coord / 3) ^ 2 / (16 * N * M_V)) ^ 2)
  have hr₀'_pos : 0 < r₀' := lt_min (by norm_num) <| lt_min (by positivity) <|
    lt_min (inv_pos.mpr (by positivity)) <| lt_min (by positivity) (by positivity)
  have hr₀'_lt : r₀' < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr₀'_gap : 2 * Δ * r₀' + 2 * M_V * Real.sqrt r₀' ≤ Δ / 4 := by
    have hsr : Real.sqrt r₀' ≤ Δ / (8 * (Δ + M_V)) := (Real.sqrt_le_sqrt
      ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (Real.sqrt_sq (by positivity))
    have hr_le : r₀' ≤ Real.sqrt r₀' :=
      (Real.sqrt_sq hr₀'_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    have h2 : 2 * (Δ + M_V) * Real.sqrt r₀' ≤ Δ / 4 := (mul_le_mul_of_nonneg_left hsr
      (by positivity)).trans_eq <| by field_simp [(show (0 : ℝ) < Δ + M_V by linarith).ne']; ring
    nlinarith
  set G₀ : ℝ := Real.log ((1 - r₀') / r₀')
  have hr₀'_G : G_req ≤ G₀ - 4 := by
    have hinv : 1 + Real.exp (G_req + 4) ≤ r₀'⁻¹ := by
      rw [← inv_inv (1 + Real.exp (G_req + 4))]
      exact inv_anti₀ hr₀'_pos <|
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrat : Real.exp (G_req + 4) ≤ (1 - r₀') / r₀' := by
      rw [show (1 - r₀') / r₀' = r₀'⁻¹ - 1 by field_simp [hr₀'_pos.ne']]; linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hrat; rw [Real.log_exp] at hlog; linarith
  have hr₀'_sqrt : 2 * Real.sqrt r₀' < δ_coord / 3 := by
    have hsr : Real.sqrt r₀' ≤ δ_coord / 7 := (Real.sqrt_le_sqrt ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).trans_eq
      (Real.sqrt_sq (by positivity))
    linarith
  have hr₀'_drift : 8 * N * M_V * Real.sqrt r₀' / Δ < (δ_coord / 3) ^ 2 := by
    have hsr : Real.sqrt r₀' ≤ Δ * (δ_coord / 3) ^ 2 / (16 * N * M_V) := (Real.sqrt_le_sqrt
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))).trans_eq (Real.sqrt_sq (by positivity))
    have hle : 8 * N * M_V * Real.sqrt r₀' / Δ ≤ (δ_coord / 3) ^ 2 / 2 :=
      (by gcongr : 8 * N * M_V * Real.sqrt r₀' / Δ ≤
        8 * N * M_V * (Δ * (δ_coord / 3) ^ 2 / (16 * N * M_V)) / Δ).trans_eq <| by
        field_simp [hΔ_pos.ne', hN_pos.ne', (show (0 : ℝ) < M_V by linarith).ne']; ring
    linarith [sq_pos_of_pos (show 0 < δ_coord / 3 by positivity)]
  have hG_pos : 0 < G_req := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hG_C : 18 * C_num / δ_coord ^ 2 < G_req :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  have hexp_bound : 2 * dmax * Real.exp (-G_req) < δ_coord / 3 := by
    have hG_log : Real.log (6 * dmax / δ_coord) < G_req :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
    have h1 : Real.exp (-G_req) < δ_coord / (6 * dmax) :=
      calc Real.exp (-G_req) < Real.exp (-Real.log (6 * dmax / δ_coord)) :=
            Real.exp_lt_exp.mpr (neg_lt_neg hG_log)
        _ = (Real.exp (Real.log (6 * dmax / δ_coord)))⁻¹ := Real.exp_neg _
        _ = δ_coord / (6 * dmax) := by
            rw [Real.exp_log (div_pos (mul_pos (by norm_num) hdmax_pos) hδ_pos), inv_div]
    exact (mul_lt_mul_of_pos_left h1 (show 0 < 2 * dmax by positivity)).trans_eq <| by
      field_simp [hdmax_pos.ne']; ring
  refine ⟨r₀', hr₀'_pos, fun P T₀ hγ_nn hγδ_sum hγδ2_sum hT₀_bn hT₀_b hT₀_e ω hinit_T₀
      hM_lt hS_lt ↦ ?_⟩
  have htop (i : ι) := exists_top_eigenvector_of_mmwMap_sub_pure_lt (hψ_norm i)
    (P.dualSeq_isHermitian ω T₀ i) hr₀'_pos (by linarith) (by
      have hi := lt_of_le_of_lt (PiLp.norm_apply_le (P.primalSeq ω T₀ - Xstar) i) hinit_T₀
      simpa [OnePointProcess.primalSeq_def, mmwPrimalSeq_apply, ← OnePointProcess.dualSeq_def,
        hψ_eq i] using hi)
  choose u₀ lam₀ hu₀ hoverlap hup_dist hray_u₀ hray_orth hkl_T₀ using htop
  let Ustar : JointMatrix d := WithLp.toLp 2 fun i ↦ pureStateDensity (u₀ i)
  have hUstar_mem : Ustar ∈ jointSpectraplex d := mem_jointSpectraplex_of_forall fun i ↦
    isDensityMatrix_pureStateDensity_iff.mpr (hu₀ i)
  have hU_dist (i : ι) : ‖Xstar i - Ustar i‖ ≤ 2 * Real.sqrt r₀' := by
    rw [hψ_eq i, show Ustar i =
      pureStateDensity (u₀ i) from rfl, norm_sub_rev]; exact (hup_dist i).le
  have hXstar_Ustar_norm : ‖Xstar - Ustar‖ ≤ 2 * Real.sqrt N := by
    have hsq : ‖Xstar - Ustar‖ ^ 2 ≤ (2 * Real.sqrt N) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc _ ≤ ∑ _i : ι, (2 * Real.sqrt r₀') ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hU_dist i) 2
        _ = N * (2 * Real.sqrt r₀') ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * 2 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
            have := (Real.sqrt_le_sqrt (by linarith : r₀' ≤ 1)).trans_eq Real.sqrt_one; linarith) 2)
            hN_pos.le
        _ = (2 * Real.sqrt N) ^ 2 := by rw [mul_pow, Real.sq_sqrt hN_pos.le]; ring
    nlinarith [norm_nonneg (Xstar - Ustar), Real.sqrt_nonneg N]
  have hD_Ustar_T₀ : jointRealRelativeEntropy Ustar (P.primalSeq ω T₀) ≤ 2 * N := by
    rw [jointRealRelativeEntropy_def]
    calc _ ≤ ∑ _i : ι, (2 * r₀') := Finset.sum_le_sum fun i _ ↦ by
          simpa [Ustar, OnePointProcess.primalSeq_def, mmwPrimalSeq_apply,
            ← OnePointProcess.dualSeq_def] using (hkl_T₀ i).le
      _ = N * (2 * r₀') := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 2 * N := by nlinarith
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set S_k : ℝ := ∑ j ∈ Finset.range k, P.γ (j + T₀)
    have hSk_nn : 0 ≤ S_k := Finset.sum_nonneg fun _ _ ↦ hγ_nn _
    have hD_Ustar_k := bregman_bound_Ustar_step P hUstar_mem hL_nn hMV_ge hr₁_le hVS_ball hB_obs
      hSmooth hMV_bdd hγ_nn T₀ k hγδ_sum hγδ2_sum hT₀_b hT₀_e hU_dist hXstar_Ustar_norm
      hD_Ustar_T₀ (hM_lt k) (hS_lt k) ih
    have hcoord_lt (i : ι) : ‖P.primalSeq ω (k + T₀) i - Xstar i‖ < δ_coord := by
      set H_k := P.dualSeq ω (k + T₀) i; set gap : ℝ := (G₀ - 4) + (Δ / 2) * S_k
      have hgap_ge_G : G_req ≤ gap := by dsimp only [gap]; nlinarith
      have hgap_pos : 0 < gap := lt_of_lt_of_le hG_pos hgap_ge_G
      have htrap := norm_mmwMap_sub_pure_le_of_rayleigh_gap
        (P.dualSeq_isHermitian ω (k + T₀) i) (hu₀ i)
        (α := RCLike.re (star (u₀ i).ofLp ⬝ᵥ H_k.mulVec (u₀ i).ofLp))
        (β := RCLike.re (star (u₀ i).ofLp ⬝ᵥ H_k.mulVec (u₀ i).ofLp) - gap) (by linarith) le_rfl
        (rayleigh_gap_dualSeq_step P hXstar_mem hψ_norm hL_nn hMV_ge hSmooth hMV_bdd hγ_nn T₀ k
          hγδ_sum hΔ_pos h2Lr₁ hr₀'_gap hΔ_gap hT₀_bn (hS_lt k) ih i (hu₀ i) (hoverlap i)
          (hup_dist i) (hray_u₀ i) (hray_orth i))
      rw [sub_sub_cancel] at htrap
      have hpr_eq : P.primalSeq ω (k + T₀) i = mmwMap H_k := by
        rw [OnePointProcess.primalSeq_def, mmwPrimalSeq_apply, ← OnePointProcess.dualSeq_def]
      have hDi_le : Matrix.realRelativeEntropy (pureStateDensity (u₀ i)) (mmwMap H_k) ≤
          C_num + (2 * N * M_V * Real.sqrt r₀') * S_k := by
        have hsingle : Matrix.realRelativeEntropy (Ustar i) (P.primalSeq ω (k + T₀) i) ≤
            jointRealRelativeEntropy Ustar (P.primalSeq ω (k + T₀)) := by
          rw [jointRealRelativeEntropy_def]; exact Finset.single_le_sum
            (f := fun l ↦ Matrix.realRelativeEntropy (Ustar l) (P.primalSeq ω (k + T₀) l))
            (fun l _ ↦ realRelativeEntropy_nonneg_of_posDef
              (isDensityMatrix_of_mem_jointSpectraplex hUstar_mem l)
              (isDensityMatrix_of_mem_jointSpectraplex (P.primalSeq_mem_jointSpectraplex ω _) l)
              (by rw [OnePointProcess.primalSeq_def, mmwPrimalSeq_apply,
                    ← OnePointProcess.dualSeq_def]
                  exact posDef_mmwMap (P.dualSeq_isHermitian ω (k + T₀) l))) (Finset.mem_univ i)
        exact (hpr_eq ▸ hsingle).trans hD_Ustar_k
      have hDnn := realRelativeEntropy_nonneg_of_posDef (isDensityMatrix_pureStateDensity_iff.mpr
        (hu₀ i)) (isDensityMatrix_mmwMap (P.dualSeq_isHermitian ω (k + T₀) i))
        (posDef_mmwMap (P.dualSeq_isHermitian ω (k + T₀) i))
      have hterm1 : 2 * (Fintype.card (d i) : ℝ) * Real.exp (-gap) < δ_coord / 3 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left (hdmax_ge i) zero_le_two)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (mul_nonneg zero_le_two hdmax_pos.le)).trans_lt hexp_bound
      have hterm2 : Real.sqrt (2 * Matrix.realRelativeEntropy (pureStateDensity (u₀ i))
          (mmwMap H_k) / gap) < δ_coord / 3 := by
        have hconst : 2 * C_num < (δ_coord / 3) ^ 2 * (G₀ - 4) := by
          have h1 := mul_lt_mul_of_pos_left hG_C (show 0 < (δ_coord / 3) ^ 2 by positivity)
          rw [show (δ_coord / 3) ^ 2 * (18 * C_num / δ_coord ^ 2) = 2 * C_num by
            field_simp [hδ_pos.ne']; ring] at h1
          exact h1.trans_le (mul_le_mul_of_nonneg_left hr₀'_G (sq_nonneg _))
        have hlin := mul_le_mul_of_nonneg_right
          (show 4 * N * M_V * Real.sqrt r₀' ≤ (δ_coord / 3) ^ 2 * (Δ / 2) by
            linarith [(div_lt_iff₀ hΔ_pos).mp hr₀'_drift]) hSk_nn
        exact (Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two hDnn) hgap_pos.le)
          ((div_lt_iff₀ hgap_pos).mpr (by dsimp [gap]; nlinarith))).trans_eq
          (Real.sqrt_sq (div_nonneg hδ_pos.le (by norm_num)))
      rw [hpr_eq, hψ_eq i]
      calc ‖mmwMap H_k - pureStateDensity (ψstar i)‖
          = ‖(mmwMap H_k - pureStateDensity (u₀ i)) +
              (pureStateDensity (u₀ i) - pureStateDensity (ψstar i))‖ := by abel_nf
        _ ≤ ‖mmwMap H_k - pureStateDensity (u₀ i)‖ +
              ‖pureStateDensity (u₀ i) - pureStateDensity (ψstar i)‖ := norm_add_le _ _
        _ < δ_coord := by linarith [hup_dist i]
    have hsq : ‖P.primalSeq ω (k + T₀) - Xstar‖ ^ 2 < r₁ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum_lt : ∑ i : ι, ‖(P.primalSeq ω (k + T₀) - Xstar) i‖ ^ 2 < ∑ _i : ι, δ_coord ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          pow_lt_pow_left₀ (by simpa [PiLp.sub_apply] using hcoord_lt i) (norm_nonneg _) two_ne_zero
      have hsum_eq : ∑ _i : ι, δ_coord ^ 2 = r₁ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [δ_coord, N]; rw [div_pow, Real.sq_sqrt hN_pos.le, mul_div_cancel₀ _ hN_pos.ne']
      linarith
    nlinarith [norm_nonneg (P.primalSeq ω (k + T₀) - Xstar)]

private lemma pathwise_summable_drift [Nonempty ι] (P : OnePointProcess G Ω)
    {Xstar : JointMatrix d} (hXstar_mem : Xstar ∈ jointSpectraplex d) {r_ball B L : ℝ}
    (hL_nn : 0 ≤ L) (hVS_ball : IsVSBall G Xstar r_ball)
    (hB_obs : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) (hSmooth : IsSmoothGrad G L)
    (hγ_nn : ∀ t, 0 ≤ P.γ t) (T₀ : ℕ) (hγδ_sum : Summable (fun t ↦ P.γ t * P.δ t))
    (hγδ2_sum : Summable (fun t ↦ (P.γ t) ^ 2 / (P.δ t) ^ 2))
    (hT₀_bias : biasConst d L * (∑' k, P.γ (k + T₀) * P.δ (k + T₀)) < 1)
    (hT₀_err : errConst d B * (∑' k, (P.γ (k + T₀)) ^ 2 / (P.δ (k + T₀)) ^ 2) < 1)
    {ω : Ω} (hstay : ∀ k, P.primalSeq ω (k + T₀) ∈ Metric.closedBall Xstar r_ball)
    (hM_lt : ∀ k, |partialSum (scalarNoiseStep P Xstar T₀) k ω| < 1) :
    Summable fun k ↦ P.γ (k + T₀) *
      (-∑ i, RCLike.re (G.payoffGrad i (P.primalSeq ω (k + T₀)) *
        (P.primalSeq ω (k + T₀) i - Xstar i)).trace) := by
  refine summable_of_sum_range_le (fun j ↦ mul_nonneg (hγ_nn _) <| by
      by_cases heq : P.primalSeq ω (j + T₀) = Xstar
      · simp [heq]
      · exact neg_nonneg.mpr
          (hVS_ball _ ⟨hstay j, P.primalSeq_mem_jointSpectraplex ω (j + T₀)⟩ heq).le)
    (c := jointRealRelativeEntropy Xstar (P.primalSeq ω T₀) + 3) fun n ↦ ?_
  have htel := telescope_bregman_bound P hXstar_mem hL_nn hB_obs hSmooth hγ_nn T₀ hγδ_sum hγδ2_sum
    hT₀_bias hT₀_err n ω
  have hDn_nn := jointRealRelativeEntropy_nonneg hXstar_mem
    (P.primalSeq_mem_jointSpectraplex ω (n + T₀)) fun i ↦ by
      rw [OnePointProcess.primalSeq_def, mmwPrimalSeq_apply, ← OnePointProcess.dualSeq_def]
      exact posDef_mmwMap (P.dualSeq_isHermitian ω (n + T₀) i)
  have hneg : ∑ j ∈ Finset.range n, P.γ (j + T₀) *
        (-∑ i, RCLike.re (G.payoffGrad i (P.primalSeq ω (j + T₀)) *
          (P.primalSeq ω (j + T₀) i - Xstar i)).trace) =
      -(∑ j ∈ Finset.range n, P.γ (j + T₀) * ∑ i, RCLike.re (G.payoffGrad i
        (P.primalSeq ω (j + T₀)) * (P.primalSeq ω (j + T₀) i - Xstar i)).trace) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hM_le : ∑ j ∈ Finset.range n, scalarNoiseStep P Xstar T₀ j ω ≤ 1 := by
    rw [← partialSum_def]
    exact ((le_abs_self _).trans_lt (hM_lt n)).le
  linarith

private lemma cauchy_tail_of_tendsto_stepNoise [Nonempty ι] (P : OnePointProcess G Ω)
    {L : ℝ} (hL_nn : 0 ≤ L) (hSmooth : IsSmoothGrad G L) (hγ_nn : ∀ t, 0 ≤ P.γ t) (T₀ : ℕ)
    (hγδ_sum : Summable (fun t ↦ P.γ t * P.δ t)) {ω : Ω} {S_lim : JointMatrix d}
    (hnoise : Tendsto (fun n ↦ vecNoiseSum P T₀ n ω) atTop (𝓝 S_lim)) :
    ∀ δ' > 0, ∃ N' ≥ T₀, ∀ a ≥ N', ∀ b ≥ a,
      ‖∑ s ∈ Finset.Ico a b, P.γ s • (P.est s ω -
        jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω s)))‖ < δ' := by
  intro δ' hδ'
  let biasTerm : ℕ → JointMatrix d := fun s ↦
    P.γ s • (pivotGrad G (P.δ s) (P.primalSeq ω s) -
      jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω s)))
  have hbias_sum : Summable (fun s ↦ ‖biasTerm s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ by
      dsimp only [biasTerm]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ_nn s)]
      exact (mul_le_mul_of_nonneg_left (norm_pivotGrad_sub_le P hL_nn hSmooth s ω)
        (hγ_nn s)).trans_eq (by ring)) (hγδ_sum.mul_left (biasNormConst d L))
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp hbias_sum.hasSum.tendsto_sum_nat (δ' / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hnoise (δ' / 4) (by positivity)
  refine ⟨max N₁ (N₂ + T₀), le_trans (Nat.le_add_left T₀ N₂) (le_max_right _ _),
    fun a ha b hab ↦ ?_⟩
  have hsplit : ∑ s ∈ Finset.Ico a b, P.γ s • (P.est s ω -
        jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω s))) =
      (∑ s ∈ Finset.Ico a b, biasTerm s) + ∑ s ∈ Finset.Ico a b, P.γ s • stepNoise P s ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      dsimp only [biasTerm]; rw [stepNoise_def, ← smul_add]; congr 1; abel
  have h1 : ‖∑ s ∈ Finset.Ico a b, biasTerm s‖ < δ' / 2 := by
    have htri := norm_sum_le (Finset.Ico a b) biasTerm
    have hdiff : ∑ s ∈ Finset.Ico a b, ‖biasTerm s‖ =
        (∑ s ∈ Finset.range b, ‖biasTerm s‖) - ∑ s ∈ Finset.range a, ‖biasTerm s‖ := by
      rw [← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]
    have hb1 := hN₁ b (by omega); have ha1 := hN₁ a (by omega)
    rw [Real.dist_eq] at hb1 ha1; linarith [(abs_lt.mp hb1).2, (abs_lt.mp ha1).1]
  have h2 : ‖∑ s ∈ Finset.Ico a b, P.γ s • stepNoise P s ω‖ < δ' / 2 := by
    have hshift : ∑ s ∈ Finset.Ico a b, P.γ s • stepNoise P s ω =
        vecNoiseSum P T₀ (b - T₀) ω - vecNoiseSum P T₀ (a - T₀) ω := by
      rw [vecNoiseSum_def, vecNoiseSum_def]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le_sub_right hab T₀), add_sub_cancel_left]
      simpa [Nat.sub_add_cancel (by omega : T₀ ≤ a), Nat.sub_add_cancel (by omega : T₀ ≤ b)]
        using (Finset.sum_Ico_add' (fun s ↦ P.γ s • stepNoise P s ω) (a - T₀) (b - T₀) T₀).symm
    rw [hshift, ← dist_eq_norm]
    exact (dist_triangle_right _ _ S_lim).trans_lt (by
      linarith [hN₂ (b - T₀) (by omega), hN₂ (a - T₀) (by omega)])
  rw [hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)

end LocalHelpers

/-- Local attraction with arbitrarily high probability `1 - η` to any variationally stable
equilibrium `Xstar` of a general finite-player quantum game under matrix multiplicative weights
with one-point bandit feedback, initialized in a Euclidean ball `Metric.ball Xstar r₀`. -/
theorem onePoint_variationalStability_local_attraction_ball.{u_ι, u_d, u_out, u_Ω}
    {ι : Type u_ι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ι → Type u_d} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type u_out} [Fintype Outcomes]
    (G : QuantumGame ι d Outcomes) {Xstar : JointMatrix d}
    (hVS : G.IsVariationallyStable Xstar)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {γ δ : ℕ → ℝ} (hγ_nn : ∀ t, 0 ≤ γ t) (hδ_pos : ∀ t, 0 < δ t)
    (hδ_safe : ∀ t i, δ t ≤ safetyRadius (d i))
    (hγ_div : ¬ Summable γ)
    (hγδ_sum : Summable (fun t ↦ γ t * δ t))
    (hγδ2_sum : Summable (fun t ↦ (γ t) ^ 2 / (δ t) ^ 2)) :
    ∃ r₀ > 0,
      ∀ {Ω : Type u_Ω} [MeasurableSpace Ω] (P : OnePointProcess G Ω),
        P.γ = γ → P.δ = δ →
        (∀ ω, P.primalSeq ω 0 ∈ Metric.ball Xstar r₀) →
        1 - η ≤ P.μ.real {ω | Tendsto (P.primalSeq ω) atTop (𝓝 Xstar)} := by
  let _ : Nonempty Outcomes := nonempty_outcomes_of_quantumGame G
  have hγ_zero := tendsto_zero_of_summable_sq_div_sq hγ_nn hδ_pos hδ_safe hγδ2_sum
  have hXstar_mem : Xstar ∈ jointSpectraplex d := (G.isVariationallyStable_iff.mp hVS).1
  obtain ⟨r_ball, hr_ball_pos, hVS_ball⟩ := hVS.exists_closedBall
  obtain ⟨ψstar, hψ_norm, hψ_eq, Δ, hΔ_pos, hΔ_gap⟩ := hVS.isPure_and_spectralGap
  obtain ⟨B, _, L, _, _, hL_nn, hB_obs, _, _, hSmooth⟩ := G.exists_payoff_bounds
  obtain ⟨M_V, hMV_ge, hMV_bdd⟩ := exists_payoffGrad_norm_bound G
  set r₁ : ℝ := min r_ball (Δ / (8 * (L + 1)))
  have hr₁_pos : 0 < r₁ := lt_min hr_ball_pos (by positivity)
  have hr₁_le : r₁ ≤ r_ball := min_le_left _ _
  have h2Lr₁ : 2 * L * r₁ ≤ Δ / 4 :=
    (mul_le_mul (show 2 * L ≤ 2 * (L + 1) by linarith) (min_le_right _ _) hr₁_pos.le
      (by positivity)).trans_eq <| by field_simp [(show (0 : ℝ) < L + 1 by linarith).ne']; ring
  set N : ℝ := (Fintype.card ι : ℝ); set D : ℝ := (onePointMaxTangentDim d : ℝ)
  set diam : ℝ := Real.sqrt (2 * N); set K_dim : ℕ := coordDim d
  have hK_pos : 0 < K_dim := Nat.mul_pos (by norm_num) <|
    Finset.sum_pos (fun i _ ↦ Nat.mul_pos Fintype.card_pos Fintype.card_pos) Finset.univ_nonempty
  obtain ⟨T₀, hT₀_bn, hT₀_b, hT₀_e, hT₀_m, hT₀_v⟩ :=
    ((eventually_mul_tsum_lt hγδ_sum (biasNormConst d L) one_pos).and <|
      (eventually_mul_tsum_lt hγδ_sum (biasConst d L) one_pos).and <|
      (eventually_mul_tsum_lt hγδ2_sum (errConst d B) one_pos).and <|
      (eventually_mul_tsum_lt hγδ2_sum (4 * diam ^ 2 * D ^ 2 * B ^ 2 * N)
        (show 0 < 1 ^ 2 * (η / 2) by positivity)).and
      (eventually_mul_tsum_lt hγδ2_sum (4 * D ^ 2 * B ^ 2 * N)
        (show 0 < (1 / (K_dim : ℝ)) * (η / (2 * (K_dim : ℝ))) by positivity))).exists
  obtain ⟨r₀', hr₀'_pos, htrap_rad⟩ := exists_spectral_trapping_radius G hXstar_mem hψ_norm
    hψ_eq hL_nn hMV_ge hSmooth hMV_bdd hΔ_pos hr₁_pos hr₁_le h2Lr₁ hVS_ball hΔ_gap hB_obs
  set B_init : ℝ := ∑ s ∈ Finset.range T₀, γ s * Real.sqrt (N * D ^ 2 * B ^ 2 / (δ s) ^ 2)
  obtain ⟨r₀, hr₀_pos, hr₀_pert⟩ := exists_euclidean_init_radius_for_dual_perturbation
    hψ_norm hψ_eq (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hγ_nn s) (Real.sqrt_nonneg _)) hr₀'_pos
  refine ⟨r₀, hr₀_pos, fun {Ω} mΩ P hPγ hPδ hinit ↦ ?_⟩
  let _ := P.isProbabilityMeasure
  have hPγ_nn : ∀ t, 0 ≤ P.γ t := fun t ↦ hPγ.symm ▸ hγ_nn t
  have hinit_T₀ (ω : Ω) : ‖P.primalSeq ω T₀ - Xstar‖ < r₀' := norm_primalSeq_T₀_sub_lt P hB_obs
    hPγ_nn T₀ (by simpa [B_init, hPγ, hPδ, N, D] using hr₀_pert) (hinit ω)
  let E_M_bad : Set Ω := ⋃ k : ℕ, {ω | 1 ≤ |partialSum (scalarNoiseStep P Xstar T₀) k ω|}
  let E_S_bad : Set Ω := ⋃ k : ℕ, {ω | 1 ≤ ‖vecNoiseSum P T₀ k ω‖}
  obtain ⟨hE_M_meas, hE_M_le⟩ := scalar_martingale_bad_prob_le P hXstar_mem T₀ hB_obs hPγ_nn
    (hPγ ▸ hPδ ▸ hγδ2_sum) (hPγ ▸ hPδ ▸ hT₀_m)
  obtain ⟨hE_S_meas, hE_S_le⟩ := vector_noise_bad_prob_le P T₀ hB_obs (hPγ ▸ hPδ ▸ hγδ2_sum)
    (hPγ ▸ hPδ ▸ hT₀_v)
  let E_good : Set Ω := (E_M_bad ∪ E_S_bad)ᶜ
  have hE_good_prob : 1 - η ≤ P.μ.real E_good := by
    have hbad_le : P.μ (E_M_bad ∪ E_S_bad) ≤ ENNReal.ofReal η :=
      (measure_union_le _ _).trans <| (add_le_add hE_M_le hE_S_le).trans_eq <| by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have hbad_real : P.μ.real (E_M_bad ∪ E_S_bad) ≤ η := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le
      rwa [ENNReal.toReal_ofReal hη0.le] at h1
    rw [probReal_compl_eq_one_sub (hE_M_meas.union hE_S_meas)]; linarith
  have hconv_ae : ∀ᵐ ω ∂P.μ, ω ∈ E_good → Tendsto (P.primalSeq ω) atTop (𝓝 Xstar) := by
    filter_upwards [ae_tendsto_weighted_stepNoise P T₀ (hPγ ▸ hPδ ▸ hγδ2_sum)]
      with ω ⟨S_lim, hω_noise⟩ hω_good
    have hω_M : ∀ k, |partialSum (scalarNoiseStep P Xstar T₀) k ω| < 1 := fun k ↦ by
      have h1 : ω ∉ E_M_bad := fun h ↦ hω_good (Or.inl h)
      simp only [E_M_bad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at h1; exact h1 k
    have hω_S : ∀ k, ‖vecNoiseSum P T₀ k ω‖ < 1 := fun k ↦ by
      have h1 : ω ∉ E_S_bad := fun h ↦ hω_good (Or.inr h)
      simp only [E_S_bad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at h1; exact h1 k
    have htrap_all := htrap_rad P T₀ hPγ_nn (hPγ ▸ hPδ ▸ hγδ_sum) (hPγ ▸ hPδ ▸ hγδ2_sum)
      (hPγ ▸ hPδ ▸ hT₀_bn) (hPγ ▸ hPδ ▸ hT₀_b) (hPγ ▸ hPδ ▸ hT₀_e) ω (hinit_T₀ ω) hω_M hω_S
    have hstay_k (k : ℕ) : P.primalSeq ω (k + T₀) ∈ Metric.closedBall Xstar r_ball := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (htrap_all k).le.trans hr₁_le
    have hstay (t : ℕ) (ht : T₀ ≤ t) : P.primalSeq ω t ∈ Metric.closedBall Xstar r_ball := by
      rw [show t = (t - T₀) + T₀ from (Nat.sub_add_cancel ht).symm]; exact hstay_k (t - T₀)
    have hdrift_ω : Summable fun k ↦ γ (k + T₀) *
        (-∑ i, RCLike.re (G.payoffGrad i (P.primalSeq ω (k + T₀)) *
          (P.primalSeq ω (k + T₀) i - Xstar i)).trace) := by
      simpa [hPγ] using pathwise_summable_drift P hXstar_mem hL_nn hVS_ball hB_obs hSmooth hPγ_nn
        T₀ (hPγ ▸ hPδ ▸ hγδ_sum) (hPγ ▸ hPδ ▸ hγδ2_sum) (hPγ ▸ hPδ ▸ hT₀_b) (hPγ ▸ hPδ ▸ hT₀_e)
        hstay_k hω_M
    have hcauchy_ω := cauchy_tail_of_tendsto_stepNoise P hL_nn hSmooth hPγ_nn T₀
      (hPγ ▸ hPδ ▸ hγδ_sum) hω_noise
    rw [show P.primalSeq ω = mmwPrimalSeq (P.Y₀ ω) γ (fun s ↦ P.est s ω) from
      funext fun t ↦ by rw [OnePointProcess.primalSeq_def, hPγ]]
    exact tendsto_mmwPrimalSeq_of_summable_drift_and_cauchy_err G hr_ball_pos hVS_ball
      (P.Y₀_hermitian ω) (fun s i ↦ P.est_isHermitian s ω i) hγ_nn hγ_div hγ_zero
      (T₀ := T₀) (by simpa [OnePointProcess.primalSeq_def, hPγ] using hstay)
      (by simpa [OnePointProcess.primalSeq_def, hPγ] using hdrift_ω)
      (by simpa [OnePointProcess.primalSeq_def, hPγ] using hcauchy_ω)
  have hmeas_le : ENNReal.ofReal (1 - η) ≤ P.μ {ω | Tendsto (P.primalSeq ω) atTop (𝓝 Xstar)} :=
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P.μ _)).mpr hE_good_prob).trans
      (measure_mono_ae (by filter_upwards [hconv_ae] with ω hω hmem; exact hω hmem))
  rw [← ENNReal.toReal_ofReal (sub_nonneg.mpr hη1.le)]
  exact ENNReal.toReal_mono (measure_ne_top P.μ _) hmeas_le

/-- Local attraction with arbitrarily high probability `1 - η` to any variationally stable
equilibrium `Xstar` of a general finite-player quantum game under matrix multiplicative weights
with one-point bandit feedback, initialized in an open neighborhood `U ∈ 𝓝 Xstar`. -/
theorem onePoint_variationalStability_local_attraction.{u_ι, u_d, u_out, u_Ω}
    {ι : Type u_ι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ι → Type u_d} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type u_out} [Fintype Outcomes]
    (G : QuantumGame ι d Outcomes) {Xstar : JointMatrix d}
    (hVS : G.IsVariationallyStable Xstar)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {γ δ : ℕ → ℝ} (hγ_nn : ∀ t, 0 ≤ γ t) (hδ_pos : ∀ t, 0 < δ t)
    (hδ_safe : ∀ t i, δ t ≤ safetyRadius (d i))
    (hγ_div : ¬ Summable γ)
    (hγδ_sum : Summable (fun t ↦ γ t * δ t))
    (hγδ2_sum : Summable (fun t ↦ (γ t) ^ 2 / (δ t) ^ 2)) :
    ∃ U ∈ 𝓝 Xstar,
      ∀ {Ω : Type u_Ω} [MeasurableSpace Ω] (P : OnePointProcess G Ω),
        P.γ = γ → P.δ = δ →
        (∀ ω, P.primalSeq ω 0 ∈ U) →
        1 - η ≤ P.μ.real {ω | Tendsto (P.primalSeq ω) atTop (𝓝 Xstar)} := by
  obtain ⟨r₀, hr₀, hball⟩ := onePoint_variationalStability_local_attraction_ball G hVS hη0 hη1
    hγ_nn hδ_pos hδ_safe hγ_div hγδ_sum hγδ2_sum
  exact ⟨Metric.ball Xstar r₀, Metric.ball_mem_nhds Xstar hr₀, hball⟩

end LocalAttraction

end Papers.arxiv_2311_02423
