module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuigen Liu, Sebastian Reich, and Xin T. Tong, "Dropout ensemble Kalman inversion for high
dimensional inverse problems", arXiv:2308.16784, https://arxiv.org/abs/2308.16784 (published in
SIAM J. Numer. Anal., 2025, https://doi.org/10.1137/23m159860x). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2308_16784.OneStep

import Papers.arxiv_2308_16784.LinearizationError
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Convergence and Dimension Scaling of Dropout Ensemble Kalman Inversion

Formalization of the main exponential convergence theorem (Theorem 3.1, conditional-expectation
and integrated forms), warm-up stability bound (Remark 3.1(2)), weighted supermartingale-form
one-step descent and summable perturbation bound (Remark 3.1(4)), dimension-scaling bounds
(Lemma 3.3 and Appendix A.3), and a concrete non-degenerate high-dimensional intended-domain
witness from Shuigen Liu, Sebastian Reich, and Xin T. Tong, *Dropout ensemble Kalman inversion
for high dimensional inverse problems* (`arXiv:2308.16784`, SIAM J. Numer. Anal., 2025).

## Main declarations

- Exponential convergence (Theorem 3.1), warm-up stability (Remark 3.1(2)), and weighted
  one-step descent (Remark 3.1(4)):
  `Papers.arxiv_2308_16784.rank_pos_of_pos_min_diag_projMatrix`,
  `Papers.arxiv_2308_16784.convergence_condExp`,
  `Papers.arxiv_2308_16784.convergence_expected`,
  `Papers.arxiv_2308_16784.integral_loss_dekiMeanSeq_warmup_le`,
  `Papers.arxiv_2308_16784.condExp_weighted_excess_loss_succ_le`,
  `Papers.arxiv_2308_16784.summable_weighted_error`.
- Dimension scaling (Lemma 3.3 and Appendix A.3):
  `Papers.arxiv_2308_16784.min_diag_projMatrix_le_rank_div`,
  `Papers.arxiv_2308_16784.min_diag_projMatrix_le_sub_one_div`,
  `Papers.arxiv_2308_16784.betaRate_le_scaling`,
  `Papers.arxiv_2308_16784.scaling_rate_and_warmup`,
  `Papers.arxiv_2308_16784.warmupSteps_le_log_dim`.
- Concrete high-dimensional intended-domain witness:
  `Papers.arxiv_2308_16784.intended_domain_deki_convergence_witness`.

## Source correspondence

From `DEKI.tex` (`arXiv:2308.16784`):
- Section 3.3 (`\label{thm:convergence}`, Remark 3.1(2)/(4), lines 462–555) and
  Appendix A.3 (`\label{app:scaling}`, lines 985–1012).

## Formalization Notes

- Lemma 3.2 (`\label{lem:onestep}`, lines 493–508) and Theorem 3.1 (`\label{thm:convergence}`,
  lines 462–473): both proofs rely on `M`-Lipschitzness of `H` (`∀ u, ‖fderiv ℝ H u‖ ≤ M`), while
  Assumptions 3.1 (`\label{asm:main}`, lines 262–289) impose `M` only on the truncated
  linearizations `H_n`. `not_lem_onestep_without_lipschitz` (in `OneStepCounterexample.lean`)
  shows Lemma 3.2 fails under Assumptions 3.1 alone, while `one_step_expected_loss_le` (in
  `OneStep.lean`) and `convergence_condExp` / `convergence_expected` establish the repaired
  statements under `∀ u, ‖fderiv ℝ H u‖ ≤ M`.
- Proof of Theorem 3.1 (line 544): the displayed formula `C_2 = (1 - β)^{n_0} C_1 / (1 - β - δ)`
  drops the factor `l_{\min}` present in lines 534–539; `constC2` retains `l_{\min}`
  (`(1 - β) ^ n_0 * C_1 * l_{\min} / (1 - β - δ)`), preserving the existential claim of
  Theorem 3.1 (line 472).
-/

public section

namespace Papers.arxiv_2308_16784

open Filter MeasureTheory Finset ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace unitInterval

/-! ### 1. Main Exponential Convergence Theorem -/

section Convergence

/-- Positivity of the minimum projector diagonal implies `0 < C₀.rank`. -/
theorem rank_pos_of_pos_min_diag_projMatrix {d_u : ℕ} [NeZero d_u]
    {C₀ : Matrix (Fin d_u) (Fin d_u) ℝ} (hC₀ : C₀.PosSemidef)
    (hP : 0 < Finset.univ.inf' Finset.univ_nonempty
      fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) :
    0 < C₀.rank := by
  have htr : (C₀.rank : ℝ) =
      ∑ s : Fin d_u, projMatrix (LinearMap.range C₀.toEuclideanLin) s s := by
    simpa [Matrix.trace] using (trace_projMatrix hC₀).symm
  have hpos : (0 : ℝ) <
      ∑ s : Fin d_u, projMatrix (LinearMap.range C₀.toEuclideanLin) s s := by
    refine Finset.sum_pos (fun s _ ↦ ?_) Finset.univ_nonempty
    exact lt_of_lt_of_le hP (Finset.inf'_le (fun t ↦ projMatrix _ t t) (Finset.mem_univ s))
  rw [← htr] at hpos
  exact_mod_cast hpos

private lemma deltaN_dekiDevSeq_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {Hbound γ M L μ θ : ℝ}
    (hH : 0 ≤ Hbound) (hM : 0 ≤ M) (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (hHlin : HasBoundedLinearizations Hlin γ M) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ) :
    deltaN J Hbound M L μ ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖ ≤
      constC1 J Hbound M L μ ‖empCov τ₀ τ₀‖ * (deltaCollapse γ θ) ^ n := by
  let C₀ := empCov τ₀ τ₀
  let C := empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)
  let δ := deltaCollapse γ θ
  have hδ0 : 0 ≤ δ := (deltaCollapse_pos γ hθ₀).le
  have hδn0 : 0 ≤ δ ^ n := pow_nonneg hδ0 n
  have hδn1 : δ ^ n ≤ 1 := by
    have hγne : γ ≠ 0 := hHlin.1.ne'
    rcases eq_or_lt_of_le hθ₀ with rfl | hθpos
    · simp [δ, deltaCollapse_def]
    · exact pow_le_one₀ hδ0 (deltaCollapse_lt_one hγne hθpos).le
  have hCnorm2 : ‖C‖ ≤ (δ ^ n) ^ 2 * ‖C₀‖ := by
    have h := l2_opNorm_empCov_dekiDevSeq_le hJ hHlin hθ₀ hθM τ₀ n
    have hpow : (1 + γ ^ 2 * θ)⁻¹ ^ (2 * n) = (δ ^ n) ^ 2 := by
      dsimp [δ, deltaCollapse_def]
      rw [mul_comm 2 n, pow_mul]
    rw [hpow] at h
    exact h.trans_eq (mul_comm _ _)
  have hsqrt_le : Real.sqrt ‖C‖ ≤ δ ^ n * Real.sqrt ‖C₀‖ := by
    calc Real.sqrt ‖C‖ ≤ Real.sqrt ((δ ^ n) ^ 2 * ‖C₀‖) := Real.sqrt_le_sqrt hCnorm2
      _ = Real.sqrt ((δ ^ n) ^ 2) * Real.sqrt ‖C₀‖ := Real.sqrt_mul (sq_nonneg _) _
      _ = δ ^ n * Real.sqrt ‖C₀‖ := by rw [Real.sqrt_sq hδn0]
  have hCnorm_lin : ‖C‖ ≤ δ ^ n * ‖C₀‖ :=
    hCnorm2.trans (mul_le_mul_of_nonneg_right
      (by simpa [sq] using mul_le_mul_of_nonneg_left hδn1 hδn0) (norm_nonneg C₀))
  have hJ1 : (0 : ℝ) ≤ (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  let K₁ : ℝ := 2 * (((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound) * μ * (M + L * Real.sqrt μ)
  let K₂ : ℝ := L * (((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound) ^ 2 * μ ^ 2
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  rw [deltaN_def, constC1_def, deltaN_def]
  change K₁ * Real.sqrt ‖C‖ + K₂ * ‖C‖ ≤ (K₁ * Real.sqrt ‖C₀‖ + K₂ * ‖C₀‖) * δ ^ n
  have h1 : K₁ * Real.sqrt ‖C‖ ≤ (K₁ * Real.sqrt ‖C₀‖) * δ ^ n := by
    calc K₁ * Real.sqrt ‖C‖ ≤ K₁ * (δ ^ n * Real.sqrt ‖C₀‖) :=
          mul_le_mul_of_nonneg_left hsqrt_le hK₁
      _ = (K₁ * Real.sqrt ‖C₀‖) * δ ^ n := by ring
  have h2 : K₂ * ‖C‖ ≤ (K₂ * ‖C₀‖) * δ ^ n := by
    calc K₂ * ‖C‖ ≤ K₂ * (δ ^ n * ‖C₀‖) := mul_le_mul_of_nonneg_left hCnorm_lin hK₂
      _ = (K₂ * ‖C₀‖) * δ ^ n := by ring
  linarith

private lemma condExp_loss_dekiMeanSeq_post_warmup_le {d_u d_z J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (z : EuclideanSpace ℝ (Fin d_z))
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {Hbound γ M θ μ L lMin c : ℝ}
    (hHess : HasBoundedHessian H Hbound) (hHlin : HasBoundedLinearizations Hlin γ M)
    (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M) (hL : IsLSmooth (loss H z) L)
    (hPL : SatisfiesPL (loss H z) lMin c) (hθ₀ : 0 < θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (hμ₀ : 0 < μ) (hμL : μ ≤ L⁻¹) (p : unitInterval) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hP : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s))
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {k : ℕ}
    (hk : warmupSteps
        (beta0 (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀)
          (rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self hJ τ₀) hP) γ M c μ p)
        (constC1 J Hbound M L μ ‖empCov τ₀ τ₀‖) (deltaCollapse γ θ) ≤ k) :
    (dekiMaskSpace d_u p)[fun ω ↦
        loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω (k + 1)) - lMin | dekiFiltration d_u k]
      ≤ᵐ[dekiMaskSpace d_u p]
      fun ω ↦ (1 - betaRate (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀)
          (rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self hJ τ₀) hP) γ M c θ μ p) *
        (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω k) - lMin) +
        constC1 J Hbound M L μ ‖empCov τ₀ τ₀‖ * (deltaCollapse γ θ) ^ k * lMin := by
  have hr : 0 < (empCov τ₀ τ₀).rank :=
    rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self hJ τ₀) hP
  set C₀ := empCov τ₀ τ₀
  set β₀ := beta0 C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c μ p
  set C₁ := constC1 J Hbound M L μ ‖C₀‖
  set δ := deltaCollapse γ θ
  set β := betaRate C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c θ μ p
  have hM : 0 ≤ M := (lt_of_lt_of_le hHlin.1 hHlin.2.1).le
  have hH0 : 0 ≤ Hbound := hHess.2.1.le
  have hL0 : 0 ≤ L := hL.2.1.le
  have hβ₀_pos : 0 < β₀ := beta0_pos (posSemidef_empCov_self hJ τ₀) hr γ M hPL.1 hμ₀ hp0 hp1 hP
  have hC₁_nonneg : 0 ≤ C₁ := constC1_nonneg hJ hH0 hM hL0 hμ₀.le (norm_nonneg C₀)
  have hδ_pos : 0 < δ := deltaCollapse_pos γ hθ₀.le
  have hδ_lt : δ < 1 := deltaCollapse_lt_one hHlin.1.ne' hθ₀
  have hlMin_nonneg : 0 ≤ lMin := by
    obtain ⟨uStar, huStar⟩ := hPL.2.2.1
    rw [← huStar, loss_def]
    positivity
  have h1 := condExp_loss_dekiMeanSeq_succ_le hJ z hHess hHlin hLip hL hPL hθ₀.le hθM hμ₀.le
    hμL p uBar₀ hτ₀ hr k
  have hΔ_le_C1 : deltaN J Hbound M L μ
      ‖empCov (dekiDevSeq Hlin θ τ₀ k) (dekiDevSeq Hlin θ τ₀ k)‖ ≤ C₁ * δ ^ k :=
    deltaN_dekiDevSeq_le hJ hH0 hM hL0 hμ₀.le hHlin hθ₀.le hθM τ₀ k
  have hΔ_le_β₀ : deltaN J Hbound M L μ
      ‖empCov (dekiDevSeq Hlin θ τ₀ k) (dekiDevSeq Hlin θ τ₀ k)‖ ≤ β₀ :=
    hΔ_le_C1.trans (constC1_mul_delta_pow_le_beta0 hβ₀_pos hC₁_nonneg hδ_pos hδ_lt hk)
  have hβ_le_β₀ : β ≤ β₀ := min_le_left _ _
  filter_upwards [h1] with ω hω
  have hX0 : 0 ≤ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω k) - lMin :=
    sub_nonneg.mpr (hPL.2.1 _)
  have hcoeff : 1 - 2 * β₀ +
      deltaN J Hbound M L μ ‖empCov (dekiDevSeq Hlin θ τ₀ k) (dekiDevSeq Hlin θ τ₀ k)‖ ≤
      1 - β := by linarith
  exact hω.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff hX0)
    (mul_le_mul_of_nonneg_right hΔ_le_C1 hlMin_nonneg))

/-- Conditional-expectation form of the DEKI exponential convergence bound under `M`-Lipschitz `H`:
for `n ≥ n₀ = warmupSteps β₀ C₁ δ`, the conditional excess loss satisfies
`𝔼_{n₀}[l(ū_n) - l_min] ≤ (1 - β)^{n - n₀} (l(ū_{n₀}) - l_min + C₂)` almost surely. -/
theorem convergence_condExp {d_u d_z J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (z : EuclideanSpace ℝ (Fin d_z))
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {Hbound γ M θ μ L lMin c : ℝ}
    (hHess : HasBoundedHessian H Hbound) (hHlin : HasBoundedLinearizations Hlin γ M)
    (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M) (hL : IsLSmooth (loss H z) L)
    (hPL : SatisfiesPL (loss H z) lMin c) (hθ₀ : 0 < θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (hμ₀ : 0 < μ) (hμL : μ ≤ L⁻¹) (p : unitInterval) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hP : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s))
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    let ν := dekiMaskSpace d_u p
    let C₀ := empCov τ₀ τ₀
    let hr : 0 < C₀.rank := rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self hJ τ₀) hP
    let β₀ := beta0 C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c μ p
    let C₁ := constC1 J Hbound M L μ ‖C₀‖
    let δ := deltaCollapse γ θ
    let n₀ := warmupSteps β₀ C₁ δ
    let β := betaRate C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c θ μ p
    let C₂ := constC2 β δ C₁ lMin n₀
    ∀ n : ℕ, n₀ ≤ n →
      ν[fun ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin |
          dekiFiltration d_u n₀] ≤ᵐ[ν]
        fun ω ↦ (1 - β) ^ (n - n₀) *
          (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n₀) - lMin + C₂) := by
  intro ν C₀ hr β₀ C₁ δ n₀ β C₂ n hn
  have hM : 0 ≤ M := (lt_of_lt_of_le hHlin.1 hHlin.2.1).le
  have hH0 : 0 ≤ Hbound := hHess.2.1.le
  have hL0 : 0 ≤ L := hL.2.1.le
  have hC₁_nonneg : 0 ≤ C₁ := constC1_nonneg hJ hH0 hM hL0 hμ₀.le (norm_nonneg C₀)
  have hδ_pos : 0 < δ := deltaCollapse_pos γ hθ₀.le
  have hβ_lt : β < 1 := betaRate_lt_one C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c hθ₀.le μ p
  have h1β_nonneg : 0 ≤ 1 - β := sub_nonneg.mpr hβ_lt.le
  have hgap : δ < 1 - β :=
    deltaCollapse_lt_one_sub_betaRate C₀ (posSemidef_empCov_self hJ τ₀) hr hHlin.1.ne' M c hθ₀ μ p
  have h1βδ_pos : 0 < 1 - β - δ := sub_pos.mpr hgap
  have hlMin_nonneg : 0 ≤ lMin := by
    obtain ⟨uStar, huStar⟩ := hPL.2.2.1
    rw [← huStar, loss_def]
    positivity
  let X : ℕ → (ℕ → Fin d_u → ℝ) → ℝ :=
    fun k ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω k) - lMin
  have hX_meas : ∀ k, AEStronglyMeasurable[dekiFiltration d_u k] (X k) ν :=
    fun k ↦ (loss_dekiMeanSeq_aeStrong_integrable H z Hlin θ μ uBar₀ τ₀ p lMin k).1
  have hX_int : ∀ k, Integrable (X k) ν :=
    fun k ↦ (loss_dekiMeanSeq_aeStrong_integrable H z Hlin θ μ uBar₀ τ₀ p lMin k).2
  have hstep_ae : ∀ k, n₀ ≤ k →
      ν[X (k + 1) | dekiFiltration d_u k] ≤ᵐ[ν]
        fun ω ↦ (1 - β) * X k ω + C₁ * δ ^ k * lMin := fun k hk ↦
    condExp_loss_dekiMeanSeq_post_warmup_le hJ z hHess hHlin hLip hL hPL hθ₀ hθM hμ₀ hμL p uBar₀
      hτ₀ hP hp0 hp1 hk
  have hind : ∀ m : ℕ,
      ν[X (n₀ + m) | dekiFiltration d_u n₀] ≤ᵐ[ν]
        fun ω ↦ (1 - β) ^ m * X n₀ ω +
          C₁ * lMin * ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact (condExp_of_aestronglyMeasurable' ((dekiFiltration d_u).le n₀) (hX_meas n₀)
        (hX_int n₀)).le
    | succ m ih =>
      have hfil : dekiFiltration d_u n₀ ≤ dekiFiltration d_u (n₀ + m) :=
        (dekiFiltration d_u).mono (Nat.le_add_right n₀ m)
      have htower : ν[X (n₀ + m + 1) | dekiFiltration d_u n₀] =ᵐ[ν]
          ν[ν[X (n₀ + m + 1) | dekiFiltration d_u (n₀ + m)] | dekiFiltration d_u n₀] :=
        (condExp_condExp_of_le hfil ((dekiFiltration d_u).le (n₀ + m))).symm
      have hstep_m := hstep_ae (n₀ + m) (Nat.le_add_right n₀ m)
      have hmono1 : ν[ν[X (n₀ + m + 1) | dekiFiltration d_u (n₀ + m)] | dekiFiltration d_u n₀] ≤ᵐ[ν]
          ν[fun ω ↦ (1 - β) * X (n₀ + m) ω + C₁ * δ ^ (n₀ + m) * lMin |
            dekiFiltration d_u n₀] :=
        condExp_mono integrable_condExp (((hX_int _).const_mul _).add (integrable_const _)) hstep_m
      have hlin : ν[fun ω ↦ (1 - β) * X (n₀ + m) ω + C₁ * δ ^ (n₀ + m) * lMin |
            dekiFiltration d_u n₀] =ᵐ[ν]
          fun ω ↦ (1 - β) * (ν[X (n₀ + m) | dekiFiltration d_u n₀] ω) +
            C₁ * δ ^ (n₀ + m) * lMin := by
        have hadd := condExp_add ((hX_int (n₀ + m)).const_mul (1 - β))
          (integrable_const (C₁ * δ ^ (n₀ + m) * lMin)) (dekiFiltration d_u n₀)
        have hsmul : ν[fun ω ↦ (1 - β) * X (n₀ + m) ω | dekiFiltration d_u n₀] =ᵐ[ν]
            fun ω ↦ (1 - β) * (ν[X (n₀ + m) | dekiFiltration d_u n₀] ω) :=
          condExp_smul (1 - β) (X (n₀ + m)) (dekiFiltration d_u n₀) (μ := ν)
        have hconst : ν[fun _ ↦ C₁ * δ ^ (n₀ + m) * lMin | dekiFiltration d_u n₀] =ᵐ[ν]
            fun _ ↦ C₁ * δ ^ (n₀ + m) * lMin :=
          EventuallyEq.of_eq (condExp_const ((dekiFiltration d_u).le n₀)
            (C₁ * δ ^ (n₀ + m) * lMin) (μ := ν))
        exact hadd.trans (hsmul.add hconst)
      filter_upwards [htower.le, hmono1, hlin.le, ih] with ω htw hm1 hl hih
      have h1 : ν[X (n₀ + m + 1) | dekiFiltration d_u n₀] ω ≤
          (1 - β) * (ν[X (n₀ + m) | dekiFiltration d_u n₀] ω) + C₁ * δ ^ (n₀ + m) * lMin :=
        htw.trans (hm1.trans hl)
      have hmul_ih : (1 - β) * (ν[X (n₀ + m) | dekiFiltration d_u n₀] ω) ≤
          (1 - β) * ((1 - β) ^ m * X n₀ ω +
            C₁ * lMin * ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i)) :=
        mul_le_mul_of_nonneg_left hih h1β_nonneg
      have h2 : (1 - β) * (ν[X (n₀ + m) | dekiFiltration d_u n₀] ω) + C₁ * δ ^ (n₀ + m) * lMin ≤
          (1 - β) * ((1 - β) ^ m * X n₀ ω +
            C₁ * lMin * ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i)) +
            C₁ * δ ^ (n₀ + m) * lMin :=
        add_le_add hmul_ih le_rfl
      have hsum_eq : ∑ i ∈ Finset.range (m + 1), (1 - β) ^ (m - i) * δ ^ (n₀ + i) =
          (1 - β) * (∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i)) +
            δ ^ (n₀ + m) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hexp : m - i = (m - 1 - i) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      have h_id : (1 - β) * ((1 - β) ^ m * X n₀ ω +
            C₁ * lMin * ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i)) +
            C₁ * δ ^ (n₀ + m) * lMin =
          (1 - β) ^ (m + 1) * X n₀ ω +
            C₁ * lMin * ∑ i ∈ Finset.range (m + 1), (1 - β) ^ (m - i) * δ ^ (n₀ + i) := by
        rw [hsum_eq, pow_succ']
        ring
      simpa only [Nat.add_succ, Nat.succ_sub_one] using h1.trans (h2.trans_eq h_id)
  have hgeom : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i) ≤
        (1 - β) ^ m * ((1 - β) ^ n₀ / (1 - β - δ)) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
      positivity
    · have h1β_pos : 0 < 1 - β := hδ_pos.trans hgap
      have h_rewrite : ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i) =
          (1 - β) ^ (m - 1) * δ ^ n₀ * ∑ i ∈ Finset.range m, (δ / (1 - β)) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hexp : m - 1 = (m - 1 - i) + i := by omega
        have hpow_ne : (1 - β) ^ i ≠ 0 := pow_ne_zero i h1β_pos.ne'
        calc (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i)
            = (1 - β) ^ (m - 1 - i) * (δ ^ n₀ * δ ^ i) := by rw [pow_add]
          _ = (1 - β) ^ (m - 1 - i) * (1 - β) ^ i * δ ^ n₀ * (δ / (1 - β)) ^ i := by
              rw [div_pow]; field_simp [hpow_ne]
          _ = (1 - β) ^ (m - 1) * δ ^ n₀ * (δ / (1 - β)) ^ i := by
              rw [← pow_add, ← hexp]
      have hratio_lt : δ / (1 - β) < 1 := (div_lt_one h1β_pos).mpr hgap
      have hratio_ne : δ / (1 - β) ≠ 1 := hratio_lt.ne
      have hsum_geom : ∑ i ∈ Finset.range m, (δ / (1 - β)) ^ i ≤
          (1 - β) / (1 - β - δ) := by
        rw [geom_sum_eq hratio_ne]
        rw [show ((δ / (1 - β)) ^ m - 1) / (δ / (1 - β) - 1) =
            (1 - (δ / (1 - β)) ^ m) / (1 - δ / (1 - β)) by
              rw [← neg_div_neg_eq, neg_sub, neg_sub]]
        have hle1 : 1 - (δ / (1 - β)) ^ m ≤ 1 := by
          linarith [pow_nonneg (div_nonneg hδ_pos.le h1β_pos.le) m]
        have hpos_den : 0 < 1 - δ / (1 - β) := sub_pos.mpr hratio_lt
        calc (1 - (δ / (1 - β)) ^ m) / (1 - δ / (1 - β))
            ≤ 1 / (1 - δ / (1 - β)) := div_le_div_of_nonneg_right hle1 hpos_den.le
          _ = (1 - β) / (1 - β - δ) := by field_simp [h1β_pos.ne']
      have hδ_le_1β : δ ^ n₀ ≤ (1 - β) ^ n₀ := pow_le_pow_left₀ hδ_pos.le hgap.le n₀
      calc ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i)
          = (1 - β) ^ (m - 1) * δ ^ n₀ * ∑ i ∈ Finset.range m, (δ / (1 - β)) ^ i := h_rewrite
        _ ≤ (1 - β) ^ (m - 1) * (1 - β) ^ n₀ * ((1 - β) / (1 - β - δ)) := by gcongr
        _ = (1 - β) ^ m * ((1 - β) ^ n₀ / (1 - β - δ)) := by
            have hm1 : (1 - β) ^ (m - 1) * (1 - β) = (1 - β) ^ m := by
              conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            calc (1 - β) ^ (m - 1) * (1 - β) ^ n₀ * ((1 - β) / (1 - β - δ))
                = ((1 - β) ^ (m - 1) * (1 - β)) * ((1 - β) ^ n₀ / (1 - β - δ)) := by ring
              _ = (1 - β) ^ m * ((1 - β) ^ n₀ / (1 - β - δ)) := by rw [hm1]
  let m := n - n₀
  have hnm : n₀ + m = n := Nat.add_sub_of_le hn
  have hm_spec := hind m
  rw [hnm] at hm_spec
  filter_upwards [hm_spec] with ω hω
  have hC1l : 0 ≤ C₁ * lMin := mul_nonneg hC₁_nonneg hlMin_nonneg
  have hterm : C₁ * lMin * ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i) ≤
      (1 - β) ^ m * C₂ := by
    calc C₁ * lMin * ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i)
        ≤ C₁ * lMin * ((1 - β) ^ m * ((1 - β) ^ n₀ / (1 - β - δ))) :=
          mul_le_mul_of_nonneg_left (hgeom m) hC1l
      _ = (1 - β) ^ m * C₂ := by dsimp [C₂, constC2_def]; ring
  have hadd2 := add_le_add (le_refl ((1 - β) ^ m * X n₀ ω)) hterm
  calc ν[X n | dekiFiltration d_u n₀] ω
      ≤ (1 - β) ^ m * X n₀ ω +
          C₁ * lMin * ∑ i ∈ Finset.range m, (1 - β) ^ (m - 1 - i) * δ ^ (n₀ + i) := hω
    _ ≤ (1 - β) ^ m * X n₀ ω + (1 - β) ^ m * C₂ := hadd2
    _ = (1 - β) ^ m * (X n₀ ω + C₂) := by ring

/-- Integrated expected-loss form of the DEKI exponential convergence bound under `M`-Lipschitz
`H`: for all `n ≥ n₀`,
`∫ ω, (loss H z (uBar_n ω) - lMin) ∂ν ≤`
`(1 - β)^{n - n₀} * (∫ ω, (loss H z (uBar_{n₀} ω) - lMin) ∂ν + C₂)`. -/
theorem convergence_expected {d_u d_z J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (z : EuclideanSpace ℝ (Fin d_z))
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {Hbound γ M θ μ L lMin c : ℝ}
    (hHess : HasBoundedHessian H Hbound) (hHlin : HasBoundedLinearizations Hlin γ M)
    (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M) (hL : IsLSmooth (loss H z) L)
    (hPL : SatisfiesPL (loss H z) lMin c) (hθ₀ : 0 < θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (hμ₀ : 0 < μ) (hμL : μ ≤ L⁻¹) (p : unitInterval) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hP : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s))
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    let ν := dekiMaskSpace d_u p
    let C₀ := empCov τ₀ τ₀
    let hr : 0 < C₀.rank := rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self hJ τ₀) hP
    let β₀ := beta0 C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c μ p
    let C₁ := constC1 J Hbound M L μ ‖C₀‖
    let δ := deltaCollapse γ θ
    let n₀ := warmupSteps β₀ C₁ δ
    let β := betaRate C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c θ μ p
    let C₂ := constC2 β δ C₁ lMin n₀
    ∀ n : ℕ, n₀ ≤ n →
      ∫ ω, (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin) ∂ν ≤
        (1 - β) ^ (n - n₀) *
          (∫ ω, (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n₀) - lMin) ∂ν + C₂) := by
  intro ν C₀ hr β₀ C₁ δ n₀ β C₂ n hn
  have hce := convergence_condExp hJ z hHess hHlin hLip hL hPL hθ₀ hθM hμ₀ hμL p uBar₀ hτ₀
    hP hp0 hp1 n hn
  have hXn0_int := (loss_dekiMeanSeq_aeStrong_integrable H z Hlin θ μ uBar₀ τ₀ p lMin n₀).2
  have h_ce_int : ∫ ω, ν[fun ω' ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω' n) - lMin |
        dekiFiltration d_u n₀] ω ∂ν =
      ∫ ω, (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin) ∂ν :=
    integral_condExp ((dekiFiltration d_u).le n₀)
  have h_rhs_int : Integrable (fun ω ↦ (1 - β) ^ (n - n₀) *
      (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n₀) - lMin + C₂)) ν :=
    (hXn0_int.add (integrable_const C₂)).const_mul _
  have hmono := integral_mono_ae integrable_condExp h_rhs_int hce
  rw [h_ce_int] at hmono
  have heq_rhs : ∫ ω, (1 - β) ^ (n - n₀) *
      (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n₀) - lMin + C₂) ∂ν =
      (1 - β) ^ (n - n₀) *
        (∫ ω, (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n₀) - lMin) ∂ν + C₂) := by
    rw [integral_const_mul, integral_add hXn0_int (integrable_const C₂)]
    have hconst : ∫ _, C₂ ∂ν = C₂ := by simp
    rw [hconst]
  exact hmono.trans_eq heq_rhs

/-- Warm-up stability bound on the expected loss at `n₀` for an `M`-Lipschitz forward map `H`. -/
theorem integral_loss_dekiMeanSeq_warmup_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (z : EuclideanSpace ℝ (Fin d_z))
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ : ℝ) {μ M : ℝ} (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (hLip : ∀ u v : EuclideanSpace ℝ (Fin d_u), ‖H u - H v‖ ≤ M * ‖u - v‖)
    (p : unitInterval) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n₀ : ℕ) :
    ∫ ω, loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n₀) ∂(dekiMaskSpace d_u p) ≤
      (1 + M * Real.sqrt (μ / 2)) ^ (2 * n₀) * loss H z uBar₀ := by
  let ν := dekiMaskSpace d_u p
  have hae_le : ∀ᵐ ω ∂ν, loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n₀) ≤
      (1 + M * Real.sqrt (μ / 2)) ^ (2 * n₀) * loss H z uBar₀ := by
    have hcoord : ∀ k : Fin n₀, ∀ᵐ ω ∂ν, ∀ s : Fin d_u, |ω k.1 s| ≤ 1 :=
      fun k ↦ ae_dekiMaskSpace_abs_le_one d_u p k.1
    rw [← ae_all_iff] at hcoord
    filter_upwards [hcoord] with ω hω
    have hres := norm_res_dekiMeanSeq_le hJ z Hlin θ hμ hM hLip uBar₀ τ₀
      (fun k hk s ↦ hω ⟨k, hk⟩ s)
    rw [loss_def, loss_def]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hres 2
    rw [mul_pow, ← pow_mul, mul_comm n₀ 2] at hsq
    linarith [hsq]
  have hint : Integrable (fun ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n₀)) ν := by
    have h := (loss_dekiMeanSeq_aeStrong_integrable H z Hlin θ μ uBar₀ τ₀ p 0 n₀).2
    simpa only [sub_zero] using h
  have hmono := integral_mono_ae hint (integrable_const _) hae_le
  simpa [integral_const] using hmono

/-- Weighted one-step conditional-expectation descent (Remark 3.1(4)): for
`X_n = (1 + β)^n (l(ū_n) - l_min)` and `ε_n = C₁ (1 + β)^{n + 1} δ^n l_min`, whenever `n ≥ n₀`,
`𝔼_n[X_{n + 1}] ≤ (1 - β ^ 2) X_n + ε_n` almost surely. -/
theorem condExp_weighted_excess_loss_succ_le {d_u d_z J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (z : EuclideanSpace ℝ (Fin d_z))
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {Hbound γ M θ μ L lMin c : ℝ}
    (hHess : HasBoundedHessian H Hbound) (hHlin : HasBoundedLinearizations Hlin γ M)
    (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M) (hL : IsLSmooth (loss H z) L)
    (hPL : SatisfiesPL (loss H z) lMin c) (hθ₀ : 0 < θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (hμ₀ : 0 < μ) (hμL : μ ≤ L⁻¹) (p : unitInterval) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hP : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s))
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {n : ℕ}
    (hn : warmupSteps
        (beta0 (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀)
          (rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self hJ τ₀) hP) γ M c μ p)
        (constC1 J Hbound M L μ ‖empCov τ₀ τ₀‖) (deltaCollapse γ θ) ≤ n) :
    let β := betaRate (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀)
      (rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self hJ τ₀) hP) γ M c θ μ p
    (dekiMaskSpace d_u p)[fun ω ↦
        (1 + β) ^ (n + 1) * (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω (n + 1)) - lMin) |
        dekiFiltration d_u n] ≤ᵐ[dekiMaskSpace d_u p]
      fun ω ↦ (1 - β ^ 2) *
          ((1 + β) ^ n * (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin)) +
        constC1 J Hbound M L μ ‖empCov τ₀ τ₀‖ * (1 + β) ^ (n + 1) *
          (deltaCollapse γ θ) ^ n * lMin := by
  intro β
  have hr : 0 < (empCov τ₀ τ₀).rank :=
    rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self hJ τ₀) hP
  have hβ_pos : 0 < β :=
    betaRate_pos (posSemidef_empCov_self hJ τ₀) hr hHlin.1 hPL.1 hθ₀ hμ₀ hp0 hp1 hP
  have h1β_nonneg : 0 ≤ (1 + β) ^ (n + 1) := pow_nonneg (by linarith) _
  have hstep := condExp_loss_dekiMeanSeq_post_warmup_le hJ z hHess hHlin hLip hL hPL hθ₀ hθM hμ₀
    hμL p uBar₀ hτ₀ hP hp0 hp1 hn
  have hsmul : (dekiMaskSpace d_u p)[fun ω ↦ (1 + β) ^ (n + 1) *
        (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω (n + 1)) - lMin) |
        dekiFiltration d_u n] =ᵐ[dekiMaskSpace d_u p]
      fun ω ↦ (1 + β) ^ (n + 1) *
        (dekiMaskSpace d_u p)[fun ω' ↦
          loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω' (n + 1)) - lMin |
          dekiFiltration d_u n] ω :=
    condExp_smul ((1 + β) ^ (n + 1))
      (fun ω' ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω' (n + 1)) - lMin)
      (dekiFiltration d_u n) (μ := dekiMaskSpace d_u p)
  filter_upwards [hsmul.le, hstep] with ω hsm hω
  refine hsm.trans ((mul_le_mul_of_nonneg_left hω h1β_nonneg).trans_eq ?_)
  rw [pow_succ]
  ring

/-- Summability of the weighted perturbation sequence `ε_n = C₁ (1 + β)^{n + 1} δ^n l_min` in
Remark 3.1(4): since `0 < δ < 1` and `0 ≤ β ≤ (1 - δ) / 2`, we have `(1 + β) * δ < 1`, so
`∑' n, ε_n` converges. -/
theorem summable_weighted_error {d_u : ℕ} [NeZero d_u] {C₀ : Matrix (Fin d_u) (Fin d_u) ℝ}
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) {γ M c θ μ C₁ lMin : ℝ}
    (hγ : γ ≠ 0) (hθ : 0 < θ) (hc : 0 ≤ c) (hμ : 0 ≤ μ) (p : unitInterval) :
    let β := betaRate C₀ hC₀ hr γ M c θ μ p
    let δ := deltaCollapse γ θ
    (1 + β) * δ < 1 ∧ Summable (fun n : ℕ ↦ C₁ * (1 + β) ^ (n + 1) * δ ^ n * lMin) := by
  intro β δ
  have hδ_pos : 0 < δ := deltaCollapse_pos γ hθ.le
  have hδ_lt : δ < 1 := deltaCollapse_lt_one hγ hθ
  have hhalf_eq : γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ)) = (1 - δ) / 2 := by
    have hden : 0 < 1 + γ ^ 2 * θ := by positivity
    rw [show δ = (1 + γ ^ 2 * θ)⁻¹ from deltaCollapse_def γ θ]
    field_simp [hden.ne']
    ring
  have hβ_nonneg : 0 ≤ β := by
    rw [show β = min (beta0 C₀ hC₀ hr γ M c μ p) (γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ))) from
      betaRate_def C₀ hC₀ hr γ M c θ μ p]
    exact le_min (beta0_nonneg C₀ hC₀ hr γ M hc hμ p) (by positivity)
  have hβ_le : β ≤ (1 - δ) / 2 := by
    rw [show β = min (beta0 C₀ hC₀ hr γ M c μ p) (γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ))) from
      betaRate_def C₀ hC₀ hr γ M c θ μ p, ← hhalf_eq]
    exact min_le_right _ _
  have hratio_lt : (1 + β) * δ < 1 := by
    have h1 : (1 + β) * δ ≤ (1 + (1 - δ) / 2) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    have h2 : (1 + (1 - δ) / 2) * δ < 1 := by nlinarith
    exact lt_of_le_of_lt h1 h2
  have hratio_nonneg : 0 ≤ (1 + β) * δ := by positivity
  refine ⟨hratio_lt, ?_⟩
  have hgeom : Summable (fun n : ℕ ↦ ((1 + β) * δ) ^ n) :=
    summable_geometric_of_lt_one hratio_nonneg hratio_lt
  have hrew : (fun n : ℕ ↦ C₁ * (1 + β) ^ (n + 1) * δ ^ n * lMin) =
      fun n : ℕ ↦ (C₁ * (1 + β) * lMin) * ((1 + β) * δ) ^ n := by
    ext n
    rw [mul_pow, pow_succ]
    ring
  rw [hrew]
  exact hgeom.mul_left _

end Convergence

/-! ### 2. Dimension Scaling -/

section Scaling

/-- Upper bound `min_s P(s, s) ≤ rank(C₀) / d_u` on the minimum diagonal of the orthogonal
projector onto `LinearMap.range C₀.toEuclideanLin`. -/
theorem min_diag_projMatrix_le_rank_div {d_u : ℕ} [NeZero d_u]
    {C₀ : Matrix (Fin d_u) (Fin d_u) ℝ} (hC₀ : C₀.PosSemidef) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) ≤
      (C₀.rank : ℝ) / (d_u : ℝ) := by
  let P := projMatrix (LinearMap.range C₀.toEuclideanLin)
  let m := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ P s s)
  have hsum_le : (d_u : ℝ) * m ≤ ∑ s : Fin d_u, P s s := by
    calc (d_u : ℝ) * m = ∑ _ : Fin d_u, m := by simp
      _ ≤ ∑ s : Fin d_u, P s s := Finset.sum_le_sum fun s _ ↦ Finset.inf'_le _ (Finset.mem_univ s)
  have htr : ∑ s : Fin d_u, P s s = (C₀.rank : ℝ) := by
    simpa only [Matrix.trace, Matrix.diag_apply] using trace_projMatrix hC₀
  have hdu : (0 : ℝ) < d_u := by exact_mod_cast NeZero.pos d_u
  rw [le_div_iff₀ hdu]
  linarith [hsum_le, htr]

/-- When `∑ j, τ₀ j = 0` and `2 ≤ J`, `min_s P(s, s) ≤ (J - 1) / d_u`. -/
theorem min_diag_projMatrix_le_sub_one_div {d_u J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s) ≤
      ((J : ℝ) - 1) / (d_u : ℝ) := by
  have hrank : ((empCov τ₀ τ₀).rank : ℝ) ≤ (J : ℝ) - 1 := by
    have hr := rank_empCov_self_le hJ hτ₀
    have hcast : ((empCov τ₀ τ₀).rank : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast hr
    rwa [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one] at hcast
  have hdu : (0 : ℝ) < d_u := by exact_mod_cast NeZero.pos d_u
  exact (min_diag_projMatrix_le_rank_div (posSemidef_empCov_self hJ τ₀)).trans
    (div_le_div_of_nonneg_right hrank hdu.le)

/-- Dimension-scaling upper bound on `betaRate`: under `∑ j, τ₀ j = 0` and `2 ≤ J`,
`betaRate ≤ beta0 ≤ c * p(1 - p) * κ̄⁻¹ * ((J - 1) / d_u) * (μ(1 + 2μM²) / (4(1 + μM²)²))`. -/
theorem betaRate_le_scaling {d_u J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hr : 0 < (empCov τ₀ τ₀).rank) {γ M c θ μ : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (p : unitInterval) :
    betaRate (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M c θ μ p ≤
      c * (p : ℝ) * (1 - (p : ℝ)) *
        (condUpperBound (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ *
        (((J : ℝ) - 1) / (d_u : ℝ)) *
        (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2)) := by
  have hle_b0 : betaRate (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M c θ μ p ≤
      beta0 (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M c μ p := min_le_left _ _
  refine hle_b0.trans ?_
  rw [beta0_def]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hK : 0 ≤ (condUpperBound (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ :=
    inv_nonneg.mpr (condUpperBound_pos _ _ hr γ M).le
  have hpsi : 0 ≤ μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2) := by positivity
  have hP := min_diag_projMatrix_le_sub_one_div hJ hτ₀
  gcongr

/-- Explicit dimension-scaling bounds for `β` and `n₀` in terms of `J / d_u` and `log`: under
`c ≤ α M ^ 2`, `0 < μ ≤ L⁻¹`, `0 < θ`, and `0 < γ`,
1. `β ≤ (α / 2) * (M ^ 2 / L) * (J / d_u)`, and
2. `n₀ ≤ 1 + Real.log (β₀⁻¹ * max C₁ β₀) / Real.log (1 + γ ^ 2 * θ)`. -/
theorem scaling_rate_and_warmup {d_u J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hr : 0 < (empCov τ₀ τ₀).rank) {γ M Hbound L c θ μ α : ℝ}
    (hγ : 0 < γ) (hM : 0 < M) (hH : 0 < Hbound) (hL : 0 < L)
    (hc0 : 0 < c) (hc : c ≤ α * M ^ 2) (hθ : 0 < θ) (hμ0 : 0 < μ) (hμL : μ ≤ L⁻¹)
    (p : unitInterval) :
    let C₀ := empCov τ₀ τ₀
    let β := betaRate C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c θ μ p
    let C₁ := constC1 J Hbound M L μ ‖C₀‖
    let δ := deltaCollapse γ θ
    let β₀ := beta0 C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c μ p
    let n₀ := warmupSteps β₀ C₁ δ
    β ≤ (α / 2) * (M ^ 2 / L) * ((J : ℝ) / (d_u : ℝ)) ∧
      ((n₀ : ℝ) ≤ 1 + Real.log (β₀⁻¹ * max C₁ β₀) / Real.log (1 + γ ^ 2 * θ)) := by
  intro C₀ β C₁ δ β₀ n₀
  have hβ_scale := betaRate_le_scaling hJ hτ₀ hr hc0.le hμ0.le p (γ := γ) (M := M) (θ := θ)
  have hK_ge1 : 1 ≤ condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M :=
    one_le_condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M
  have hKinv : (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hK_ge1
  have hp_le : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 := by
    nlinarith [p.2.1, p.2.2]
  have hpsi_le : μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2) ≤ μ / 2 := by
    have hden : 0 < 4 * (1 + μ * M ^ 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    nlinarith [sq_nonneg (μ * M ^ 2)]
  have hJ_le : ((J : ℝ) - 1) / (d_u : ℝ) ≤ (J : ℝ) / (d_u : ℝ) := by
    have hdu : (0 : ℝ) < d_u := by exact_mod_cast NeZero.pos d_u
    exact div_le_div_of_nonneg_right (by linarith) hdu.le
  have hα0 : 0 ≤ α := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM.ne'
    nlinarith
  have hrate : β ≤ (α / 2) * (M ^ 2 / L) * ((J : ℝ) / (d_u : ℝ)) := by
    have hμ_half : μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2) ≤ L⁻¹ / 2 :=
      hpsi_le.trans (div_le_div_of_nonneg_right hμL (by norm_num))
    have hp_prod : c * ((p : ℝ) * (1 - (p : ℝ))) *
        (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ ≤
        (α * M ^ 2) * 1 * 1 := by
      have h1' : c * ((p : ℝ) * (1 - (p : ℝ))) ≤ (α * M ^ 2) * 1 :=
        mul_le_mul hc hp_le (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) (by positivity)
      exact mul_le_mul h1' hKinv (inv_nonneg.mpr (condUpperBound_pos _ _ hr γ M).le) (by positivity)
    have hJ_nonneg : 0 ≤ ((J : ℝ) - 1) / (d_u : ℝ) := by
      have hdu : (0 : ℝ) < d_u := by exact_mod_cast NeZero.pos d_u
      have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
      exact div_nonneg (by linarith) hdu.le
    have h1 : c * (p : ℝ) * (1 - (p : ℝ)) *
          (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ *
          (((J : ℝ) - 1) / (d_u : ℝ)) *
          (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2)) ≤
        (α * M ^ 2) * 1 * 1 * ((J : ℝ) / (d_u : ℝ)) * (L⁻¹ / 2) := by
      calc c * (p : ℝ) * (1 - (p : ℝ)) *
              (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ *
              (((J : ℝ) - 1) / (d_u : ℝ)) *
              (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2))
          = (c * ((p : ℝ) * (1 - (p : ℝ))) *
              (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹) *
              (((J : ℝ) - 1) / (d_u : ℝ)) *
              (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2)) := by ring
        _ ≤ ((α * M ^ 2) * 1 * 1) * ((J : ℝ) / (d_u : ℝ)) * (L⁻¹ / 2) :=
            mul_le_mul (mul_le_mul hp_prod hJ_le hJ_nonneg (by positivity)) hμ_half
              (by positivity) (by positivity)
    refine hβ_scale.trans (h1.trans_eq ?_)
    rw [div_eq_mul_inv]
    ring
  have hlog_pos : 0 < Real.log (1 + γ ^ 2 * θ) :=
    Real.log_pos (by linarith [mul_pos (sq_pos_of_ne_zero hγ.ne') hθ])
  have hδinv : δ⁻¹ = 1 + γ ^ 2 * θ := by simp [δ, deltaCollapse_def]
  have hC1_nonneg : 0 ≤ C₁ := constC1_nonneg hJ hH.le hM.le hL.le hμ0.le (norm_nonneg C₀)
  refine ⟨hrate, ?_⟩
  by_cases hβ0_pos : 0 < β₀
  · have harg_ge : 1 ≤ β₀⁻¹ * max C₁ β₀ := by
      calc (1 : ℝ) = β₀⁻¹ * β₀ := (inv_mul_cancel₀ hβ0_pos.ne').symm
        _ ≤ β₀⁻¹ * max C₁ β₀ := mul_le_mul_of_nonneg_left (le_max_right _ _)
            (inv_nonneg.mpr hβ0_pos.le)
    have hlog_nonneg : 0 ≤ Real.log (β₀⁻¹ * max C₁ β₀) := Real.log_nonneg harg_ge
    have hratio_nonneg : 0 ≤ Real.log (β₀⁻¹ * max C₁ β₀) / Real.log (1 + γ ^ 2 * θ) :=
      div_nonneg hlog_nonneg hlog_pos.le
    have hq_le : Real.log (β₀⁻¹ * C₁) / Real.log δ⁻¹ ≤
        Real.log (β₀⁻¹ * max C₁ β₀) / Real.log (1 + γ ^ 2 * θ) := by
      rw [hδinv]
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      by_cases hC1_pos : 0 < C₁
      · exact Real.log_le_log (mul_pos (inv_pos.mpr hβ0_pos) hC1_pos)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hβ0_pos.le))
      · have hC1_zero : C₁ = 0 := le_antisymm (not_lt.mp hC1_pos) hC1_nonneg
        rw [hC1_zero] at hlog_nonneg ⊢
        rw [mul_zero, Real.log_zero]
        exact hlog_nonneg
    let q : ℝ := Real.log (β₀⁻¹ * C₁) / Real.log δ⁻¹
    have hceil_lt : (⌈q⌉ : ℝ) < q + 1 := Int.ceil_lt_add_one q
    by_cases hq0 : 0 ≤ ⌈q⌉
    · have hn0_eq : (n₀ : ℝ) = (⌈q⌉ : ℝ) := by
        dsimp [n₀, warmupSteps_def]
        exact_mod_cast Int.toNat_of_nonneg hq0
      rw [hn0_eq]
      linarith
    · have hn0_zero : n₀ = 0 := by
        dsimp [n₀, warmupSteps_def]
        exact Int.toNat_of_nonpos (le_of_not_ge hq0)
      rw [hn0_zero, Nat.cast_zero]
      linarith
  · have hβ0_zero : β₀ = 0 :=
      le_antisymm (not_lt.mp hβ0_pos) (beta0_nonneg C₀ _ hr γ M hc0.le hμ0.le p)
    have hn0_zero : n₀ = 0 := by simp [n₀, warmupSteps_def, hβ0_zero]
    have hlog0 : Real.log (β₀⁻¹ * max C₁ β₀) = 0 := by simp [hβ0_zero]
    rw [hn0_zero, Nat.cast_zero, hlog0, zero_div, add_zero]
    norm_num

/-- Explicit `O(log d_u)` dimension-scaling bound on the warm-up threshold `n₀`: when
`condUpperBound ≤ κMax`, `a * (J / d_u) ≤ min_s P(s, s)`, and `‖C₀‖ ≤ b * d_u`, the warm-up step
count `n₀` satisfies `(n₀ : ℝ) ≤ A + (2 / Real.log (1 + γ ^ 2 * θ)) * Real.log (d_u : ℝ)` with an
explicit `d_u`-independent constant `A`. -/
theorem warmupSteps_le_log_dim {d_u J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hr : 0 < (empCov τ₀ τ₀).rank) {γ M Hbound L c θ μ a b κMax : ℝ}
    (hγ : 0 < γ) (hM : 0 < M) (hH : 0 < Hbound) (hL : 0 < L)
    (hc0 : 0 < c) (hθ : 0 < θ) (hμ0 : 0 < μ) (hμL : μ ≤ L⁻¹)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ha : 0 < a) (hb : 0 < b)
    (hκ : condUpperBound (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M ≤ κMax)
    (hP_low : a * ((J : ℝ) / (d_u : ℝ)) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s))
    (hC0_le : ‖empCov τ₀ τ₀‖ ≤ b * (d_u : ℝ)) :
    let C₀ := empCov τ₀ τ₀
    let β₀ := beta0 C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c μ p
    let C₁ := constC1 J Hbound M L μ ‖C₀‖
    let δ := deltaCollapse γ θ
    let n₀ := warmupSteps β₀ C₁ δ
    let C := ((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound
    let K_C := 2 * C * μ * (M + L * Real.sqrt μ) * Real.sqrt b + L * C ^ 2 * μ ^ 2 * b
    let K_β := c * (p : ℝ) * (1 - (p : ℝ)) * κMax⁻¹ * (a * (J : ℝ)) *
      (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2))
    (n₀ : ℝ) ≤
      (1 + Real.log (max (K_C / K_β) 1) / Real.log (1 + γ ^ 2 * θ)) +
        (2 / Real.log (1 + γ ^ 2 * θ)) * Real.log (d_u : ℝ) := by
  intro C₀ β₀ C₁ δ n₀ C K_C K_β
  have hdu_ge1 : (1 : ℝ) ≤ (d_u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d_u)
  have hdu_pos : (0 : ℝ) < (d_u : ℝ) := lt_of_lt_of_le zero_lt_one hdu_ge1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJ1 : (0 : ℝ) ≤ (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have hκ_pos : 0 < κMax := lt_of_lt_of_le (condUpperBound_pos C₀ _ hr γ M) hκ
  have hKβ_pos : 0 < K_β := by
    have hp1' : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    dsimp [K_β]
    positivity
  have hP_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) :=
    lt_of_lt_of_le (mul_pos ha (div_pos hJ_pos hdu_pos)) hP_low
  have hβ₀_pos : 0 < β₀ := beta0_pos (posSemidef_empCov_self hJ τ₀) hr γ M hc0 hμ0 hp0 hp1 hP_pos
  have hβ₀_ge : K_β / (d_u : ℝ) ≤ β₀ := by
    have hκinv : κMax⁻¹ ≤ (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ :=
      inv_anti₀ (condUpperBound_pos C₀ _ hr γ M) hκ
    have hp1' : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1.le
    dsimp only [β₀]
    rw [beta0_def]
    calc K_β / (d_u : ℝ)
        = c * (p : ℝ) * (1 - (p : ℝ)) * κMax⁻¹ * (a * ((J : ℝ) / (d_u : ℝ))) *
            (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2)) := by
            dsimp [K_β]; ring
      _ ≤ c * (p : ℝ) * (1 - (p : ℝ)) *
            (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ *
            (Finset.univ.inf' Finset.univ_nonempty
              (fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s)) *
            (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2)) := by
            have hKpos : 0 < condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M :=
              condUpperBound_pos C₀ _ hr γ M
            have hleft : c * (p : ℝ) * (1 - (p : ℝ)) * κMax⁻¹ ≤
                c * (p : ℝ) * (1 - (p : ℝ)) *
                  (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ :=
              mul_le_mul_of_nonneg_left hκinv (by positivity)
            have hmid : c * (p : ℝ) * (1 - (p : ℝ)) * κMax⁻¹ * (a * ((J : ℝ) / (d_u : ℝ))) ≤
                c * (p : ℝ) * (1 - (p : ℝ)) *
                  (condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M)⁻¹ *
                  (Finset.univ.inf' Finset.univ_nonempty
                    (fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s)) :=
              mul_le_mul hleft hP_low (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hmid (by positivity)
  have hβ₀_inv_le : β₀⁻¹ ≤ (d_u : ℝ) / K_β := by
    have h := inv_anti₀ (div_pos hKβ_pos hdu_pos) hβ₀_ge
    rwa [inv_div] at h
  have hsqrt_le : Real.sqrt ‖C₀‖ ≤ Real.sqrt b * (d_u : ℝ) := by
    have hsqrt_du : Real.sqrt (d_u : ℝ) ≤ (d_u : ℝ) := by
      have hsq : (d_u : ℝ) ≤ (d_u : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt (d_u : ℝ) ≤ Real.sqrt ((d_u : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (d_u : ℝ) := Real.sqrt_sq hdu_pos.le
    calc Real.sqrt ‖C₀‖ ≤ Real.sqrt (b * (d_u : ℝ)) := Real.sqrt_le_sqrt hC0_le
      _ = Real.sqrt b * Real.sqrt (d_u : ℝ) := Real.sqrt_mul hb.le _
      _ ≤ Real.sqrt b * (d_u : ℝ) := mul_le_mul_of_nonneg_left hsqrt_du (Real.sqrt_nonneg b)
  have hC₁_le : C₁ ≤ K_C * (d_u : ℝ) := by
    rw [show C₁ = constC1 J Hbound M L μ ‖C₀‖ from rfl, constC1_def, deltaN_def]
    have h1 : 2 * C * μ * (M + L * Real.sqrt μ) * Real.sqrt ‖C₀‖ ≤
        2 * C * μ * (M + L * Real.sqrt μ) * (Real.sqrt b * (d_u : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have h2 : L * C ^ 2 * μ ^ 2 * ‖C₀‖ ≤ L * C ^ 2 * μ ^ 2 * (b * (d_u : ℝ)) :=
      mul_le_mul_of_nonneg_left hC0_le (by positivity)
    dsimp [C, K_C] at h1 h2 ⊢
    linarith
  have hC₁_nonneg : 0 ≤ C₁ := constC1_nonneg hJ hH.le hM.le hL.le hμ0.le (norm_nonneg C₀)
  have hKC_nonneg : 0 ≤ K_C := by dsimp [K_C, C]; positivity
  have harg_le : β₀⁻¹ * max C₁ β₀ ≤ max (K_C / K_β) 1 * (d_u : ℝ) ^ 2 := by
    have h1 : β₀⁻¹ * C₁ ≤ max (K_C / K_β) 1 * (d_u : ℝ) ^ 2 := by
      calc β₀⁻¹ * C₁ ≤ ((d_u : ℝ) / K_β) * (K_C * (d_u : ℝ)) :=
            mul_le_mul hβ₀_inv_le hC₁_le hC₁_nonneg (div_nonneg hdu_pos.le hKβ_pos.le)
        _ = (K_C / K_β) * (d_u : ℝ) ^ 2 := by ring
        _ ≤ max (K_C / K_β) 1 * (d_u : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : β₀⁻¹ * β₀ ≤ max (K_C / K_β) 1 * (d_u : ℝ) ^ 2 := by
      rw [inv_mul_cancel₀ hβ₀_pos.ne']
      have hdu2 : (1 : ℝ) ≤ (d_u : ℝ) ^ 2 := by nlinarith
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ max (K_C / K_β) 1 * (d_u : ℝ) ^ 2 :=
            mul_le_mul (le_max_right _ _) hdu2 zero_le_one (le_trans zero_le_one (le_max_right _ _))
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hβ₀_pos.le)]
    exact max_le h1 h2
  have harg_pos : 0 < β₀⁻¹ * max C₁ β₀ :=
    mul_pos (inv_pos.mpr hβ₀_pos) (lt_of_lt_of_le hβ₀_pos (le_max_right _ _))
  have hmax_pos : 0 < max (K_C / K_β) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog_le : Real.log (β₀⁻¹ * max C₁ β₀) ≤
      Real.log (max (K_C / K_β) 1) + 2 * Real.log (d_u : ℝ) := by
    calc Real.log (β₀⁻¹ * max C₁ β₀)
        ≤ Real.log (max (K_C / K_β) 1 * (d_u : ℝ) ^ 2) := Real.log_le_log harg_pos harg_le
      _ = Real.log (max (K_C / K_β) 1) + Real.log ((d_u : ℝ) ^ 2) :=
          Real.log_mul hmax_pos.ne' (pow_ne_zero 2 hdu_pos.ne')
      _ = Real.log (max (K_C / K_β) 1) + 2 * Real.log (d_u : ℝ) := by
          rw [Real.log_pow]; norm_num
  have hlog_den_pos : 0 < Real.log (1 + γ ^ 2 * θ) :=
    Real.log_pos (by linarith [mul_pos (sq_pos_of_ne_zero hγ.ne') hθ])
  have hbase := (scaling_rate_and_warmup hJ hτ₀ hr hγ hM hH hL hc0
    (le_of_eq (div_mul_cancel₀ c (sq_pos_of_ne_zero hM.ne').ne').symm) hθ hμ0 hμL p).2
  have hdiv_le : Real.log (β₀⁻¹ * max C₁ β₀) / Real.log (1 + γ ^ 2 * θ) ≤
      Real.log (max (K_C / K_β) 1) / Real.log (1 + γ ^ 2 * θ) +
        (2 / Real.log (1 + γ ^ 2 * θ)) * Real.log (d_u : ℝ) := by
    calc Real.log (β₀⁻¹ * max C₁ β₀) / Real.log (1 + γ ^ 2 * θ)
        ≤ (Real.log (max (K_C / K_β) 1) + 2 * Real.log (d_u : ℝ)) / Real.log (1 + γ ^ 2 * θ) :=
          div_le_div_of_nonneg_right hlog_le hlog_den_pos.le
      _ = Real.log (max (K_C / K_β) 1) / Real.log (1 + γ ^ 2 * θ) +
          (2 / Real.log (1 + γ ^ 2 * θ)) * Real.log (d_u : ℝ) := by ring
  linarith

end Scaling

/-! ### 3. Intended-Domain Non-Vacuity Witness (`d_u = 4, d_y = 2, J = 2`) -/

section Witness

private def witnessForwardMat : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]

private noncomputable def witnessForward (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (witnessForwardMat *ᵥ u.ofLp)

private noncomputable def witnessRegForward :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin (2 + 4)) :=
  regForward witnessForward (1 : Matrix (Fin 4) (Fin 4) ℝ)

private noncomputable def witnessData : EuclideanSpace ℝ (Fin (2 + 4)) :=
  regData (d_u := 4) (0 : EuclideanSpace ℝ (Fin 2))

private def witnessHlin : ℕ → Matrix (Fin (2 + 4)) (Fin 4) ℝ :=
  fun _ ↦ Matrix.of
    ![![(1 : ℝ), 0, 0, 0], ![0, 1, 0, 0],
      ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private lemma witnessRegForward_eq_clm (u : EuclideanSpace ℝ (Fin 4)) :
    witnessRegForward u =
      WithLp.toLp 2 ((witnessHlin 0) *ᵥ u.ofLp) := by
  ext s
  simp only [witnessRegForward, ofLp_regForward, Matrix.one_mulVec]
  fin_cases s <;>
    simp [witnessForward, witnessForwardMat, witnessHlin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.append, Fin.addCases]

private lemma witness_hasBoundedHessian : HasBoundedHessian witnessRegForward 1 := by
  let L0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (witnessHlin 0).toEuclideanLin.toContinuousLinearMap
  have hfn : witnessRegForward = L0 := by
    ext u s
    rw [witnessRegForward_eq_clm u]
    rfl
  refine ⟨?_, zero_lt_one, fun u ↦ ?_⟩
  · rw [hfn]; exact L0.contDiff
  · have hzero : ∀ s : Fin 6,
        fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (witnessRegForward w).ofLp s) v) u = 0 := fun s ↦ by
      let ps : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) s).comp L0
      have hcoord : (fun w : EuclideanSpace ℝ (Fin 4) ↦ (witnessRegForward w).ofLp s) = ⇑ps := by
        ext w; rw [hfn]; rfl
      have hd1 : (fun v ↦ fderiv ℝ (fun w ↦ (witnessRegForward w).ofLp s) v) = fun _ ↦ ps := by
        ext v x; rw [hcoord, ps.fderiv]
      rw [hd1]; exact (hasFDerivAt_const _ u).fderiv
    change Real.sqrt (∑ s : Fin 6,
        ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (witnessRegForward w).ofLp s) v) u‖ ^ 2) ≤ 1
    simp only [hzero, ContinuousLinearMap.opNorm_zero, zero_pow two_ne_zero,
      Finset.sum_const_zero, Real.sqrt_zero, zero_le_one]

private lemma witness_hasBoundedLinearizations :
    HasBoundedLinearizations witnessHlin 1 2 := by
  refine ⟨zero_lt_one, by norm_num, fun n ↦ ?_⟩
  have hmul : (witnessHlin n)ᵀ * witnessHlin n =
      Matrix.diagonal ![(2 : ℝ), 2, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessHlin, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
  rw [hmul, one_pow, one_smul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have hsub : Matrix.diagonal ![(2 : ℝ), 2, 1, 1] - (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.diagonal ![(1 : ℝ), 1, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hsub]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · rw [Matrix.le_iff]
    have hsub : ((2 : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        Matrix.diagonal ![(2 : ℝ), 2, 1, 1] =
        Matrix.diagonal ![(2 : ℝ), 2, 3, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hsub]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma witness_lipschitz : ∀ u, ‖fderiv ℝ witnessRegForward u‖ ≤ 2 := by
  intro u
  let L0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (witnessHlin 0).toEuclideanLin.toContinuousLinearMap
  have hfn : witnessRegForward = L0 := by
    ext v s; rw [witnessRegForward_eq_clm v]; rfl
  rw [hfn, L0.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  change Real.sqrt (∑ s : Fin 6, ‖((witnessHlin 0) *ᵥ v.ofLp) s‖ ^ 2) ≤
      2 * Real.sqrt (∑ s : Fin 4, ‖v.ofLp s‖ ^ 2)
  have hsum6 : ∑ s : Fin 6, ‖((witnessHlin 0) *ᵥ v.ofLp) s‖ ^ 2 =
      2 * v.ofLp 0 ^ 2 + 2 * v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 + v.ofLp 3 ^ 2 := by
    rw [Fin.sum_univ_six]
    simp [witnessHlin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    ring
  have hsum4 : ∑ s : Fin 4, ‖v.ofLp s‖ ^ 2 =
      v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 + v.ofLp 3 ^ 2 := by
    rw [Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum6, hsum4]
  have hle : 2 * v.ofLp 0 ^ 2 + 2 * v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 + v.ofLp 3 ^ 2 ≤
      4 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 + v.ofLp 3 ^ 2) := by
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1), sq_nonneg (v.ofLp 2),
      sq_nonneg (v.ofLp 3)]
  calc Real.sqrt (2 * v.ofLp 0 ^ 2 + 2 * v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 + v.ofLp 3 ^ 2)
      ≤ Real.sqrt (2 ^ 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 + v.ofLp 3 ^ 2)) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = 2 * Real.sqrt (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 + v.ofLp 3 ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma witnessData_eq_zero : witnessData = 0 := by
  ext s
  fin_cases s <;> simp [witnessData, ofLp_regData, Fin.append, Fin.addCases]

private lemma witness_loss_eq (u : EuclideanSpace ℝ (Fin 4)) :
    loss witnessRegForward witnessData u =
      u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + (1 / 2 : ℝ) * u.ofLp 2 ^ 2 + (1 / 2 : ℝ) * u.ofLp 3 ^ 2 := by
  rw [loss_def, EuclideanSpace.norm_sq_eq, witnessData_eq_zero, zero_sub]
  simp only [PiLp.neg_apply, norm_neg]
  change (1 / 2 : ℝ) * ∑ s : Fin 6, ‖(witnessRegForward u).ofLp s‖ ^ 2 = _
  rw [witnessRegForward_eq_clm u, Fin.sum_univ_six]
  simp [witnessHlin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  ring

private lemma witness_gradient (u : EuclideanSpace ℝ (Fin 4)) :
    gradient (loss witnessRegForward witnessData) u =
      WithLp.toLp 2 ![2 * u.ofLp 0, 2 * u.ofLp 1, u.ofLp 2, u.ofLp 3] := by
  have hdiff : Differentiable ℝ witnessRegForward :=
    witness_hasBoundedHessian.1.differentiable (by decide)
  rw [gradient_loss_eq (hdiff u), witnessData_eq_zero, sub_zero, witnessRegForward_eq_clm u]
  have hjac : jacMatrix witnessRegForward u = witnessHlin 0 := by
    let L0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
      (witnessHlin 0).toEuclideanLin.toContinuousLinearMap
    have hfn : witnessRegForward = L0 := by
      ext v s; rw [witnessRegForward_eq_clm v]; rfl
    ext i j
    rw [jacMatrix_apply, hfn, L0.fderiv]
    change (L0 (EuclideanSpace.single j 1)).ofLp i = witnessHlin 0 i j
    simp [L0, Matrix.toLpLin_apply, Matrix.mulVec_single]
  rw [hjac]
  ext i
  fin_cases i <;>
    simp [witnessHlin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_six] <;> ring

private lemma witness_isLSmooth : IsLSmooth (loss witnessRegForward witnessData) 2 := by
  have hdiff : Differentiable ℝ (loss witnessRegForward witnessData) := fun u ↦ by
    have hd : Differentiable ℝ witnessRegForward :=
      witness_hasBoundedHessian.1.differentiable (by decide)
    exact (hasGradientAt_loss (hd u) (z := witnessData)).differentiableAt
  refine ⟨hdiff, by norm_num, fun u v ↦ ?_⟩
  rw [witness_gradient u, witness_gradient v, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [PiLp.sub_apply, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  have hle : (2 * u.ofLp 0 - 2 * v.ofLp 0) ^ 2 + (2 * u.ofLp 1 - 2 * v.ofLp 1) ^ 2 +
      (u.ofLp 2 - v.ofLp 2) ^ 2 + (u.ofLp 3 - v.ofLp 3) ^ 2 ≤
      2 ^ 2 * ((u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 +
        (u.ofLp 2 - v.ofLp 2) ^ 2 + (u.ofLp 3 - v.ofLp 3) ^ 2) := by
    nlinarith [sq_nonneg (u.ofLp 2 - v.ofLp 2), sq_nonneg (u.ofLp 3 - v.ofLp 3)]
  calc Real.sqrt ((2 * u.ofLp 0 - 2 * v.ofLp 0) ^ 2 + (2 * u.ofLp 1 - 2 * v.ofLp 1) ^ 2 +
          (u.ofLp 2 - v.ofLp 2) ^ 2 + (u.ofLp 3 - v.ofLp 3) ^ 2)
      ≤ Real.sqrt (2 ^ 2 * ((u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 +
          (u.ofLp 2 - v.ofLp 2) ^ 2 + (u.ofLp 3 - v.ofLp 3) ^ 2)) := Real.sqrt_le_sqrt hle
    _ = 2 * Real.sqrt ((u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 +
          (u.ofLp 2 - v.ofLp 2) ^ 2 + (u.ofLp 3 - v.ofLp 3) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma witness_satisfiesPL : SatisfiesPL (loss witnessRegForward witnessData) 0 1 := by
  refine ⟨zero_lt_one, fun u ↦ ?_, ⟨0, ?_⟩, fun u ↦ ?_⟩
  · rw [witness_loss_eq]; positivity
  · rw [witness_loss_eq]; simp
  · rw [witness_loss_eq, witness_gradient u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs, one_mul, sub_zero]
    nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]

/-- Concrete non-degenerate high-dimensional small-ensemble intended-domain witness (`d_u = 4`,
`d_y = 2`, `J = 2 < d_u`, rank-`1` initial covariance with nonzero projector diagonal on every
coordinate) satisfying every hypothesis of `convergence_condExp` and `convergence_expected`,
and exhibiting `0 < β < 1` and explicit exponential convergence for `n ≥ n₀`. -/
theorem intended_domain_deki_convergence_witness :
    ∃ (G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2))
      (C0InvSqrt : Matrix (Fin 4) (Fin 4) ℝ) (y : EuclideanSpace ℝ (Fin 2))
      (Hlin : ℕ → Matrix (Fin (2 + 4)) (Fin 4) ℝ)
      (Hbound γ M θ μ L lMin c : ℝ) (p : unitInterval)
      (uBar₀ : EuclideanSpace ℝ (Fin 4))
      (τ₀ : Fin 2 → EuclideanSpace ℝ (Fin 4)),
      let H := regForward G C0InvSqrt
      let z := regData (d_u := 4) y
      let C₀ := empCov τ₀ τ₀
      HasBoundedHessian H Hbound ∧
      HasBoundedLinearizations Hlin γ M ∧
      (∀ u, ‖fderiv ℝ H u‖ ≤ M) ∧
      IsLSmooth (loss H z) L ∧
      SatisfiesPL (loss H z) lMin c ∧
      (0 < θ ∧ θ ≤ M⁻¹ ^ 2) ∧
      (0 < μ ∧ μ ≤ L⁻¹) ∧
      (0 < (p : ℝ) ∧ (p : ℝ) < 1) ∧
      ∑ j : Fin 2, τ₀ j = 0 ∧
      C₀.rank < 4 ∧
      (∃ hr : 0 < C₀.rank,
        0 < Finset.univ.inf' Finset.univ_nonempty
          (fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) ∧
        0 < betaRate C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c θ μ p ∧
        betaRate C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c θ μ p < 1 ∧
        ∀ n : ℕ, warmupSteps (beta0 C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c μ p)
            (constC1 2 Hbound M L μ ‖C₀‖) (deltaCollapse γ θ) ≤ n →
          ∫ ω, (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin)
              ∂(dekiMaskSpace 4 p) ≤
            (1 - betaRate C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c θ μ p) ^
              (n - warmupSteps (beta0 C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c μ p)
                (constC1 2 Hbound M L μ ‖C₀‖) (deltaCollapse γ θ)) *
              (∫ ω, (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω
                  (warmupSteps (beta0 C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c μ p)
                    (constC1 2 Hbound M L μ ‖C₀‖) (deltaCollapse γ θ))) - lMin)
                  ∂(dekiMaskSpace 4 p) +
                constC2 (betaRate C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c θ μ p)
                  (deltaCollapse γ θ) (constC1 2 Hbound M L μ ‖C₀‖) lMin
                  (warmupSteps (beta0 C₀ (posSemidef_empCov_self (by decide) τ₀) hr γ M c μ p)
                    (constC1 2 Hbound M L μ ‖C₀‖) (deltaCollapse γ θ)))) := by
  let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  let τ₀ : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![v₀, -v₀]
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let uBar₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
  have hτ₀_sum : ∑ j : Fin 2, τ₀ j = 0 := by
    ext i; fin_cases i <;> simp [τ₀, v₀, Fin.sum_univ_two]
  have hC₀_diag : ∀ s : Fin 4, 0 < empCov τ₀ τ₀ s s := fun s ↦ by
    fin_cases s <;> simp [empCov_apply, Fin.sum_univ_two, τ₀, v₀]
  have hPmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ projMatrix (LinearMap.range (empCov τ₀ τ₀).toEuclideanLin) s s) :=
    (pos_min_diag_projMatrix_iff (posSemidef_empCov_self (by decide) τ₀)).mpr hC₀_diag
  have hr : 0 < (empCov τ₀ τ₀).rank :=
    rank_pos_of_pos_min_diag_projMatrix (posSemidef_empCov_self (by decide) τ₀) hPmin_pos
  have hr_lt : (empCov τ₀ τ₀).rank < 4 := by
    have hle := rank_empCov_self_le (by decide : 2 ≤ 2) hτ₀_sum
    omega
  refine ⟨witnessForward, 1, 0, witnessHlin, 1, 1, 2, 1 / 4, 1 / 2, 2, 0, 1, p, uBar₀, τ₀,
    witness_hasBoundedHessian, witness_hasBoundedLinearizations, witness_lipschitz,
    witness_isLSmooth, witness_satisfiesPL, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hτ₀_sum, hr_lt,
    hr, hPmin_pos,
    betaRate_pos (posSemidef_empCov_self (by decide) τ₀) hr zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPmin_pos,
    betaRate_lt_one _ _ hr 1 2 1 (by norm_num) (1 / 2) p,
    fun n hn ↦ convergence_expected (by decide : 2 ≤ 2) witnessData
      witness_hasBoundedHessian witness_hasBoundedLinearizations witness_lipschitz
      witness_isLSmooth witness_satisfiesPL (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) p uBar₀ hτ₀_sum hPmin_pos (by norm_num) (by norm_num) n hn⟩

end Witness

end Papers.arxiv_2308_16784
