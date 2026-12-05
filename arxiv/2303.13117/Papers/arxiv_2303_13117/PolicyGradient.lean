module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching Pui Wan, Tung Li, and Jason Min Wang,
   "RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research",
   arXiv:2303.13117 (v1), https://arxiv.org/abs/2303.13117v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Policy Gradient, Baselines, and Step-Wise Advantage Estimators in RLOR

Formalization under standard Lean axioms of the policy gradient derivations, baseline variance
reduction and unbiasedness properties, multi-rollout POMO estimators, causal step-wise
reward-to-go gradients, temporal-difference advantages, and clipped proximal policy optimization
objectives in Section 4 and Appendices A.1–A.3 and B of Ching Pui Wan, Tung Li, and Jason Min
Wang, *RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research*
(`arXiv:2303.13117v1`).

## Main declarations

- **Autoregressive rollout factorization** (`Section 4`, `Appendix B`):
  `Papers.arxiv_2303_13117.rolloutProb`, `Papers.arxiv_2303_13117.rolloutLogProb`,
  `Papers.arxiv_2303_13117.rolloutProb_nonneg`,
  `Papers.arxiv_2303_13117.rolloutProb_pos`,
  `Papers.arxiv_2303_13117.log_rolloutProb_eq_rolloutLogProb`,
  `Papers.arxiv_2303_13117.sum_rolloutProb_eq_one`.
- **REINFORCE policy gradient, cost duality, and optimal scalar baseline**
  (`Equations (1)–(2)`, `Appendix A.1`):
  `Papers.arxiv_2303_13117.expectedReturn`, `Papers.arxiv_2303_13117.expectedCost`,
  `Papers.arxiv_2303_13117.reinforceGradEst`,
  `Papers.arxiv_2303_13117.hasFDerivAt_log_and_sum_score_eq_zero`,
  `Papers.arxiv_2303_13117.sum_smul_inv_smul_eq_zero_of_sum_eq_one`,
  `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_reinforceGrad`,
  `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_reinforceGrad_of_sum_eq_one`,
  `Papers.arxiv_2303_13117.hasDerivAt_expectedReturn_eq_reinforceGrad`,
  `Papers.arxiv_2303_13117.ascent_expectedReturn_neg_eq_descent_expectedCost`,
  `Papers.arxiv_2303_13117.ascent_empiricalBatch_neg_eq_descent_empiricalBatch`,
  `Papers.arxiv_2303_13117.reinforceEstimatorVar`,
  `Papers.arxiv_2303_13117.optimalScalarBaseline`,
  `Papers.arxiv_2303_13117.reinforceEstimatorVar_eq_centered_var`,
  `Papers.arxiv_2303_13117.reinforceEstimatorVar_eq_optimalScalarBaseline_add_sq`,
  `Papers.arxiv_2303_13117.optimalScalarBaseline_le_reinforceEstimatorVar`.
- **Critic, greedy-rollout, and POMO shared multi-rollout baselines** (`Appendix A.2–A.3`):
  `Papers.arxiv_2303_13117.greedyBaseline`, `Papers.arxiv_2303_13117.updateBaselineParams`,
  `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_criticBaseline`,
  `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_greedyBaseline`,
  `Papers.arxiv_2303_13117.pomoSharedBaseline`, `Papers.arxiv_2303_13117.pomoBatchGrad`,
  `Papers.arxiv_2303_13117.pomoBatchGrad_one`,
  `Papers.arxiv_2303_13117.sum_prod_smul_pomoBatchGrad`.
- **Causal step-wise reward-to-go gradient and uniform-step scaling** (`Equation (3)`):
  `Papers.arxiv_2303_13117.totalTrajectoryReturn`, `Papers.arxiv_2303_13117.rewardToGo`,
  `Papers.arxiv_2303_13117.rewardToGo_zero`,
  `Papers.arxiv_2303_13117.rewardToGo_castSucc_eq_add_succ`,
  `Papers.arxiv_2303_13117.stepwiseScoreSum`,
  `Papers.arxiv_2303_13117.stepwiseUniformExpectation`,
  `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_stepwiseSum`,
  `Papers.arxiv_2303_13117.smul_stepwiseUniformExpectation_eq_stepwiseScoreSum`,
  `Papers.arxiv_2303_13117.stepwiseUniformExpectation_zero`,
  `Papers.arxiv_2303_13117.twoStepSoftmaxProb`,
  `Papers.arxiv_2303_13117.twoStepReward`,
  `Papers.arxiv_2303_13117.erratum_eq3_uniformStep_ne_exactGrad`.
- **Temporal-difference advantage and PPO clipped surrogate** (`Section 4.2`):
  `Papers.arxiv_2303_13117.tdAdvantage`, `Papers.arxiv_2303_13117.sum_tdAdvantage_one`,
  `Papers.arxiv_2303_13117.sum_tdAdvantage_one_of_last_eq_zero`,
  `Papers.arxiv_2303_13117.ppoClipRatio`,
  `Papers.arxiv_2303_13117.ppoClippedTerm`, `Papers.arxiv_2303_13117.ppoClippedTerm_le_mul`,
  `Papers.arxiv_2303_13117.ppoClippedTerm_one`,
  `Papers.arxiv_2303_13117.ppoClippedTerm_eq_mul_of_mem_Icc`,
  `Papers.arxiv_2303_13117.ppoClippedTerm_of_nonneg_of_ge`,
  `Papers.arxiv_2303_13117.ppoClippedTerm_of_nonpos_of_le`,
  `Papers.arxiv_2303_13117.ppoClippedTerm_eq_min_one_add_of_nonneg`,
  `Papers.arxiv_2303_13117.ppoClippedTerm_eq_min_one_sub_of_nonpos`.

## Source correspondence

- `Section 4.1` and
  `Appendix B`: autoregressive
  rollout probability `Papers.arxiv_2303_13117.rolloutProb`, log-likelihood
  `Papers.arxiv_2303_13117.rolloutLogProb`,
  expected return `Papers.arxiv_2303_13117.expectedReturn`, REINFORCE gradient
  `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_reinforceGrad`, and variance-optimal
  scalar baseline
  `Papers.arxiv_2303_13117.reinforceEstimatorVar_eq_optimalScalarBaseline_add_sq`.
- `Appendix A.1–A.3`: cost-minimization
  gradient descent duality
  `Papers.arxiv_2303_13117.ascent_expectedReturn_neg_eq_descent_expectedCost`,
  PN+RL critic baseline `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_criticBaseline`,
  Attention Model
  greedy baseline and paired-test update `Papers.arxiv_2303_13117.updateBaselineParams`, and POMO
  shared
  baseline expectation `Papers.arxiv_2303_13117.sum_prod_smul_pomoBatchGrad`.
- `Section 4.2`: causal step-wise reward-to-go gradient
  `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_stepwiseSum`, A2C temporal-difference
  telescoping
  `Papers.arxiv_2303_13117.sum_tdAdvantage_one`, and PPO clipped objective
  `Papers.arxiv_2303_13117.ppoClippedTerm`.

## Formalization Notes

- Statement normalization note for Equation (3) in `arXiv:2303.13117v1`:
  for a finite horizon of $T + 1$ steps $\{0, \dots, T\}$, the exact Fréchet derivative of expected
  episode return $J(\theta \mid s)$ equals the **sum** over steps $t \in \{0, \dots, T\}$
  (`Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_stepwiseSum`), whereas writing an outer
  uniform step
  expectation $\mathbb{E}_{t \sim \{0, \dots, T\}}[\cdots]$ divides the exact gradient by $T + 1$
  (`Papers.arxiv_2303_13117.stepwiseUniformExpectation`). The uniform-step expression is
  positively collinear
  with the exact gradient for every $T \in \mathbb{N}$
  (`Papers.arxiv_2303_13117.smul_stepwiseUniformExpectation_eq_stepwiseScoreSum`), agrees at $T =
  0$
  (`Papers.arxiv_2303_13117.stepwiseUniformExpectation_zero`), and differs by a factor of $1/2$ on
  a concrete
  normalized two-step ($T = 1$) softmax rollout for every causal state baseline
  (`Papers.arxiv_2303_13117.erratum_eq3_uniformStep_ne_exactGrad`).
-/

@[expose] public section

namespace Papers.arxiv_2303_13117

/-! ### 1. Autoregressive Rollout Factorization -/

section AutoregressiveRollout

variable {A : Type*}

/-- Autoregressive probability $\prod_{t=0}^{T-1} p_t(\pi_t \mid \pi_{0:t-1})$ of a length-$T$
action rollout $\pi : \mathrm{Fin}\,T \to A$ under causal prefix-indexed step probabilities. -/
def rolloutProb {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ) (π : Fin T → A) : ℝ :=
  ∏ t : Fin T, stepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)

lemma rolloutProb_def {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ) :
    rolloutProb stepProb =
      fun π ↦ ∏ t : Fin T, stepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t) := rfl

@[simp, grind =]
lemma rolloutProb_apply {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (π : Fin T → A) :
    rolloutProb stepProb π =
      ∏ t : Fin T, stepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t) := rfl

/-- At horizon $T = 0$, the empty rollout has probability $1$. -/
theorem rolloutProb_zero (stepProb : (t : Fin 0) → (Fin t.val → A) → A → ℝ) (π : Fin 0 → A) :
    rolloutProb stepProb π = 1 := by simp

/-- Recursive factorization of `Papers.arxiv_2303_13117.rolloutProb` under `Fin.snoc`. -/
theorem rolloutProb_snoc {T : ℕ} (stepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → ℝ)
    (π₀ : Fin T → A) (a : A) :
    rolloutProb stepProb (Fin.snoc π₀ a) =
      rolloutProb (fun t h b ↦ stepProb t.castSucc h b) π₀ * stepProb (Fin.last T) π₀ a := by
  rw [rolloutProb_apply, Fin.prod_univ_castSucc, rolloutProb_apply]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hpref : (fun k : Fin t.castSucc.val ↦
        (Fin.snoc π₀ a : Fin (T + 1) → A) ⟨k.val, lt_trans k.isLt t.castSucc.isLt⟩) =
        fun k : Fin t.val ↦ π₀ ⟨k.val, lt_trans k.isLt t.isLt⟩ := by
      ext k; exact @Fin.snoc_castSucc T (fun _ ↦ A) a π₀ ⟨k.val, lt_trans k.isLt t.isLt⟩
    rw [hpref, @Fin.snoc_castSucc T (fun _ ↦ A) a π₀ t]
  · have hlast : (fun k : Fin (Fin.last T).val ↦
        (Fin.snoc π₀ a : Fin (T + 1) → A) ⟨k.val, lt_trans k.isLt (Fin.last T).isLt⟩) = π₀ := by
      ext k; exact @Fin.snoc_castSucc T (fun _ ↦ A) a π₀ k
    rw [hlast, Fin.snoc_last]

/-- Autoregressive log-probability $\sum_{t=0}^{T-1} \log p_t(\pi_t \mid \pi_{0:t-1})$ of a
length-$T$ rollout $\pi : \mathrm{Fin}\,T \to A$ (Appendix B). -/
noncomputable def rolloutLogProb {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (π : Fin T → A) : ℝ :=
  ∑ t : Fin T, Real.log (stepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t))

lemma rolloutLogProb_def {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ) :
    rolloutLogProb stepProb = fun π ↦ ∑ t : Fin T,
      Real.log (stepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)) := rfl

@[simp, grind =]
lemma rolloutLogProb_apply {T : ℕ} (stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ)
    (π : Fin T → A) :
    rolloutLogProb stepProb π =
      ∑ t : Fin T, Real.log (stepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)) := rfl

/-- Nonnegativity of `Papers.arxiv_2303_13117.rolloutProb` when all step probabilities are
nonnegative. -/
theorem rolloutProb_nonneg {T : ℕ} {stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ}
    (hnn : ∀ t h a, 0 ≤ stepProb t h a) (π : Fin T → A) :
    0 ≤ rolloutProb stepProb π :=
  Finset.prod_nonneg fun t _ ↦ hnn t _ (π t)

/-- Strict positivity of `Papers.arxiv_2303_13117.rolloutProb` when all step probabilities are
positive. -/
theorem rolloutProb_pos {T : ℕ} {stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ}
    (hpos : ∀ t h a, 0 < stepProb t h a) (π : Fin T → A) :
    0 < rolloutProb stepProb π :=
  Finset.prod_pos fun t _ ↦ hpos t _ (π t)

/-- When every realized step probability along $\pi$ is strictly positive, the logarithm of
`Papers.arxiv_2303_13117.rolloutProb` equals `Papers.arxiv_2303_13117.rolloutLogProb`. -/
theorem log_rolloutProb_eq_rolloutLogProb {T : ℕ}
    {stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ} {π : Fin T → A}
    (hpos : ∀ t : Fin T, 0 < stepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)) :
    Real.log (rolloutProb stepProb π) = rolloutLogProb stepProb π := by
  rw [rolloutProb_apply, rolloutLogProb_apply, Real.log_prod]
  exact fun t _ ↦ (hpos t).ne'

/-- If every causal step kernel `stepProb t h` sums to $1$ over $A$, then
`Papers.arxiv_2303_13117.rolloutProb stepProb` sums to $1$ over all length-$T$ rollouts. -/
theorem sum_rolloutProb_eq_one [Fintype A] {T : ℕ}
    {stepProb : (t : Fin T) → (Fin t.val → A) → A → ℝ}
    (hnorm : ∀ (t : Fin T) (h : Fin t.val → A), ∑ a : A, stepProb t h a = 1) :
    ∑ π : (Fin T → A), rolloutProb stepProb π = 1 := by
  induction T with
  | zero => simp [Finset.univ_unique]
  | succ T ih =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (T + 1) ↦ A) _
      (fun π ↦ rolloutProb stepProb π) (fun _ ↦ rfl), Fintype.sum_prod_type_right]
    simp_rw [Fin.snocEquiv_apply, rolloutProb_snoc, ← Finset.mul_sum, hnorm (Fin.last T), mul_one]
    exact ih fun t h ↦ hnorm t.castSucc h

end AutoregressiveRollout

/-! ### 2. REINFORCE Policy Gradient Theorem, Cost Duality, and Optimal Baseline -/

section ReinforceObjective

variable {Θ Ω : Type*} [Fintype Ω]

/-- Expected return $J(\theta) = \sum_{\omega \in \Omega} p_\theta(\omega) L(\omega)$
(Equation (1)). -/
def expectedReturn (p : Θ → Ω → ℝ) (L : Ω → ℝ) (θ : Θ) : ℝ :=
  ∑ ω : Ω, p θ ω * L ω

lemma expectedReturn_def (p : Θ → Ω → ℝ) (L : Ω → ℝ) :
    expectedReturn p L = fun θ ↦ ∑ ω : Ω, p θ ω * L ω := rfl

@[simp, grind =]
lemma expectedReturn_apply (p : Θ → Ω → ℝ) (L : Ω → ℝ) (θ : Θ) :
    expectedReturn p L θ = ∑ ω : Ω, p θ ω * L ω := rfl

/-- Expected routing cost $\mathcal{L}(\theta) = \sum_{\omega \in \Omega} p_\theta(\omega)
C(\omega)$ minimized by gradient descent in Appendix A.1. -/
def expectedCost (p : Θ → Ω → ℝ) (C : Ω → ℝ) (θ : Θ) : ℝ :=
  ∑ ω : Ω, p θ ω * C ω

lemma expectedCost_def (p : Θ → Ω → ℝ) (C : Ω → ℝ) :
    expectedCost p C = fun θ ↦ ∑ ω : Ω, p θ ω * C ω := rfl

@[simp, grind =]
lemma expectedCost_apply (p : Θ → Ω → ℝ) (C : Ω → ℝ) (θ : Θ) :
    expectedCost p C θ = ∑ ω : Ω, p θ ω * C ω := rfl

/-- Expected return with negated cost $L = -C$ equals negated
`Papers.arxiv_2303_13117.expectedCost`. -/
theorem expectedReturn_neg_eq_neg_expectedCost (p : Θ → Ω → ℝ) (C : Ω → ℝ) (θ : Θ) :
    expectedReturn p (fun ω ↦ -C ω) θ = -expectedCost p C θ := by
  simp [mul_neg, Finset.sum_neg_distrib]

end ReinforceObjective

section ReinforcePolicyGradient

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Ω]

/-- **Log-derivative trick and zero-mean score identity**: if each $p_\theta(\omega) > 0$ is
Fréchet differentiable at $\theta$ and $\sum_\omega p_{\theta'}(\omega)$ has zero Fréchet
derivative at $\theta$, then $\log p_{\theta'}(\omega)$ has derivative
$p_\theta(\omega)^{-1} \cdot dp(\omega)$ and the weighted score sum vanishes. -/
theorem hasFDerivAt_log_and_sum_score_eq_zero {p : E → Ω → ℝ} {dp : Ω → E →L[ℝ] ℝ} {θ : E}
    (hdiff : ∀ ω, HasFDerivAt (fun θ' ↦ p θ' ω) (dp ω) θ) (hpos : ∀ ω, 0 < p θ ω)
    (hsum : HasFDerivAt (fun θ' ↦ ∑ ω : Ω, p θ' ω) (0 : E →L[ℝ] ℝ) θ) :
    (∀ ω, HasFDerivAt (fun θ' ↦ Real.log (p θ' ω)) ((p θ ω)⁻¹ • dp ω) θ) ∧
      ∑ ω : Ω, p θ ω • ((p θ ω)⁻¹ • dp ω) = 0 := by
  refine ⟨fun ω ↦ (hdiff ω).log (hpos ω).ne', ?_⟩
  have hsum_dp : ∑ ω : Ω, dp ω = 0 :=
    (HasFDerivAt.fun_sum fun ω _ ↦ hdiff ω).unique hsum
  calc
    ∑ ω : Ω, p θ ω • ((p θ ω)⁻¹ • dp ω)
        = ∑ ω : Ω, (p θ ω * (p θ ω)⁻¹) • dp ω :=
          Finset.sum_congr rfl fun ω _ ↦ smul_smul _ _ _
    _ = ∑ ω : Ω, dp ω :=
          Finset.sum_congr rfl fun ω _ ↦ by rw [mul_inv_cancel₀ (hpos ω).ne', one_smul]
    _ = 0 := hsum_dp

/-- Zero-mean score identity when $\sum_\omega p_{\theta'}(\omega) = 1$ for all $\theta' \in E$. -/
theorem sum_smul_inv_smul_eq_zero_of_sum_eq_one {p : E → Ω → ℝ} {dp : Ω → E →L[ℝ] ℝ} {θ : E}
    (hdiff : ∀ ω, HasFDerivAt (fun θ' ↦ p θ' ω) (dp ω) θ) (hpos : ∀ ω, 0 < p θ ω)
    (hnorm : ∀ θ', ∑ ω : Ω, p θ' ω = 1) :
    ∑ ω : Ω, p θ ω • ((p θ ω)⁻¹ • dp ω) = 0 := by
  have hsum : HasFDerivAt (fun θ' ↦ ∑ ω : Ω, p θ' ω) (0 : E →L[ℝ] ℝ) θ :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hnorm)
  exact (hasFDerivAt_log_and_sum_score_eq_zero hdiff hpos hsum).2

/-- **REINFORCE policy gradient theorem with baseline** (Equation (2)): for every baseline
$b \in \mathbb{R}$ independent of $\omega$, `Papers.arxiv_2303_13117.expectedReturn` has Fréchet
derivative
$\sum_{\omega \in \Omega} p_\theta(\omega) (L(\omega) - b) \nabla_\theta \log p_\theta(\omega)$. -/
theorem hasFDerivAt_expectedReturn_eq_reinforceGrad {p : E → Ω → ℝ} {dp : Ω → E →L[ℝ] ℝ}
    {L : Ω → ℝ} {θ : E} (b : ℝ)
    (hdiff : ∀ ω, HasFDerivAt (fun θ' ↦ p θ' ω) (dp ω) θ) (hpos : ∀ ω, 0 < p θ ω)
    (hsum : HasFDerivAt (fun θ' ↦ ∑ ω : Ω, p θ' ω) (0 : E →L[ℝ] ℝ) θ) :
    HasFDerivAt (expectedReturn p L)
      (∑ ω : Ω, (p θ ω * (L ω - b)) • ((p θ ω)⁻¹ • dp ω)) θ := by
  have hzero := (hasFDerivAt_log_and_sum_score_eq_zero hdiff hpos hsum).2
  have hraw : HasFDerivAt (expectedReturn p L) (∑ ω : Ω, L ω • dp ω) θ := by
    rw [expectedReturn_def]
    exact HasFDerivAt.fun_sum fun ω _ ↦ (hdiff ω).mul_const (L ω)
  refine hraw.congr_fderiv ?_
  calc
    ∑ ω : Ω, L ω • dp ω
        = (∑ ω : Ω, L ω • dp ω) - b • ∑ ω : Ω, p θ ω • ((p θ ω)⁻¹ • dp ω) := by
          rw [hzero, smul_zero, sub_zero]
    _ = (∑ ω : Ω, (p θ ω * L ω) • ((p θ ω)⁻¹ • dp ω)) -
          ∑ ω : Ω, (p θ ω * b) • ((p θ ω)⁻¹ • dp ω) := by
          rw [Finset.smul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (hpos ω).ne', one_mul]
          · refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [smul_smul, smul_smul, smul_smul, mul_comm b (p θ ω)]
    _ = ∑ ω : Ω, (p θ ω * (L ω - b)) • ((p θ ω)⁻¹ • dp ω) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ω _ ↦ by rw [mul_sub, sub_smul]

/-- Specialization of `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_reinforceGrad` when
$\sum_\omega p_{\theta'}(\omega) = 1$ for all $\theta' \in E$. -/
theorem hasFDerivAt_expectedReturn_eq_reinforceGrad_of_sum_eq_one
    {p : E → Ω → ℝ} {dp : Ω → E →L[ℝ] ℝ} {L : Ω → ℝ} {θ : E} (b : ℝ)
    (hdiff : ∀ ω, HasFDerivAt (fun θ' ↦ p θ' ω) (dp ω) θ) (hpos : ∀ ω, 0 < p θ ω)
    (hnorm : ∀ θ', ∑ ω : Ω, p θ' ω = 1) :
    HasFDerivAt (expectedReturn p L)
      (∑ ω : Ω, (p θ ω * (L ω - b)) • ((p θ ω)⁻¹ • dp ω)) θ :=
  hasFDerivAt_expectedReturn_eq_reinforceGrad b hdiff hpos <|
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hnorm)

end ReinforcePolicyGradient

section ScalarReinforcePolicyGradient

variable {Ω : Type*} [Fintype Ω]

/-- Scalar-parameter (`HasDerivAt`) specialization of Equation (2). -/
theorem hasDerivAt_expectedReturn_eq_reinforceGrad {p : ℝ → Ω → ℝ} {dp L : Ω → ℝ} {θ : ℝ} (b : ℝ)
    (hdiff : ∀ ω, HasDerivAt (fun θ' ↦ p θ' ω) (dp ω) θ) (hpos : ∀ ω, 0 < p θ ω)
    (hsum : HasDerivAt (fun θ' ↦ ∑ ω : Ω, p θ' ω) 0 θ) :
    HasDerivAt (expectedReturn p L)
      (∑ ω : Ω, p θ ω * (L ω - b) * ((p θ ω)⁻¹ * dp ω)) θ := by
  have hsum' : HasFDerivAt (fun θ' ↦ ∑ ω : Ω, p θ' ω) (0 : ℝ →L[ℝ] ℝ) θ := by
    simpa using hsum.hasFDerivAt
  have hf := hasFDerivAt_expectedReturn_eq_reinforceGrad (E := ℝ) (L := L) b
    (fun ω ↦ (hdiff ω).hasFDerivAt) hpos hsum'
  refine hf.hasDerivAt.congr_deriv ?_
  simp [smul_apply, mul_assoc]

end ScalarReinforcePolicyGradient

section AscentDescentDuality

variable {Ω F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Population REINFORCE gradient vector $\sum_{\omega \in \Omega} p(\omega) (L(\omega) - b)
g(\omega)$ valued in a real module $F$. -/
def reinforceGradEst [Fintype Ω] (p L : Ω → ℝ) (b : ℝ) (g : Ω → F) : F :=
  ∑ ω : Ω, (p ω * (L ω - b)) • g ω

lemma reinforceGradEst_def [Fintype Ω] (p L : Ω → ℝ) (b : ℝ) :
    reinforceGradEst (F := F) p L b = fun g ↦ ∑ ω : Ω, (p ω * (L ω - b)) • g ω := rfl

@[simp, grind =]
lemma reinforceGradEst_apply [Fintype Ω] (p L : Ω → ℝ) (b : ℝ) (g : Ω → F) :
    reinforceGradEst p L b g = ∑ ω : Ω, (p ω * (L ω - b)) • g ω := rfl

/-- Negating return ($L = -C$) and baseline ($b = -b_{\mathrm{cost}}$) negates
`Papers.arxiv_2303_13117.reinforceGradEst`. -/
theorem reinforceGradEst_neg [Fintype Ω] (p C : Ω → ℝ) (bCost : ℝ) (g : Ω → F) :
    reinforceGradEst p (fun ω ↦ -C ω) (-bCost) g = -reinforceGradEst p C bCost g := by
  rw [reinforceGradEst_apply, reinforceGradEst_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [show p ω * (-C ω - -bCost) = -(p ω * (C ω - bCost)) by ring, neg_smul]

/-- **Section 4 maximization vs. Appendix A.1 minimization duality**: gradient ascent
$\theta + \eta \nabla J$ on $L = -C$ with baseline $-b_{\mathrm{cost}}$ equals gradient descent
$\theta - \eta \nabla \mathcal{L}$ on cost $C$ with baseline $b_{\mathrm{cost}}$. -/
theorem ascent_expectedReturn_neg_eq_descent_expectedCost [Fintype Ω]
    (θ : F) (η : ℝ) (p C : Ω → ℝ) (bCost : ℝ) (g : Ω → F) :
    θ + η • reinforceGradEst p (fun ω ↦ -C ω) (-bCost) g =
      θ - η • reinforceGradEst p C bCost g := by
  rw [reinforceGradEst_neg, smul_neg, sub_eq_add_neg]

/-- Mini-batch empirical counterpart of
`Papers.arxiv_2303_13117.ascent_expectedReturn_neg_eq_descent_expectedCost` matching Appendix A.1.
-/
theorem ascent_empiricalBatch_neg_eq_descent_empiricalBatch {B : ℕ}
    (θ : F) (η : ℝ) (C : Ω → ℝ) (bCost : Fin B → ℝ) (π : Fin B → Ω) (g : Fin B → F) :
    θ + η • ((1 / (B : ℝ)) • ∑ i : Fin B, (-C (π i) - -bCost i) • g i) =
      θ - η • ((1 / (B : ℝ)) • ∑ i : Fin B, (C (π i) - bCost i) • g i) := by
  have hsum : (∑ i : Fin B, (-C (π i) - -bCost i) • g i) =
      -∑ i : Fin B, (C (π i) - bCost i) • g i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show -C (π i) - -bCost i = -(C (π i) - bCost i) by ring, neg_smul]
  rw [hsum, smul_neg, smul_neg, sub_eq_add_neg]

end AscentDescentDuality

section OptimalScalarBaseline

variable {Ω : Type*} [Fintype Ω]

/-- Variance $\sum_{\omega \in \Omega} p(\omega) ((L(\omega) - b) g(\omega) - \mu)^2$ of the
single-sample scalar REINFORCE estimator around $\mu = \sum_{\omega'} p(\omega') L(\omega')
g(\omega')$. -/
def reinforceEstimatorVar (p L g : Ω → ℝ) (b : ℝ) : ℝ :=
  ∑ ω : Ω, p ω * ((L ω - b) * g ω - ∑ ω' : Ω, p ω' * (L ω' * g ω')) ^ 2

lemma reinforceEstimatorVar_def (p L g : Ω → ℝ) :
    reinforceEstimatorVar p L g =
      fun b ↦ ∑ ω : Ω, p ω * ((L ω - b) * g ω - ∑ ω' : Ω, p ω' * (L ω' * g ω')) ^ 2 := rfl

@[simp, grind =]
lemma reinforceEstimatorVar_apply (p L g : Ω → ℝ) (b : ℝ) :
    reinforceEstimatorVar p L g b =
      ∑ ω : Ω, p ω * ((L ω - b) * g ω - ∑ ω' : Ω, p ω' * (L ω' * g ω')) ^ 2 := rfl

/-- Variance-minimizing scalar baseline
$b^* = \frac{\sum_\omega p(\omega) L(\omega) g(\omega)^2}{\sum_\omega p(\omega) g(\omega)^2}$. -/
noncomputable def optimalScalarBaseline (p L g : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, p ω * (L ω * g ω ^ 2)) / ∑ ω : Ω, p ω * g ω ^ 2

lemma optimalScalarBaseline_def (p L : Ω → ℝ) :
    optimalScalarBaseline p L =
      fun g ↦ (∑ ω : Ω, p ω * (L ω * g ω ^ 2)) / ∑ ω : Ω, p ω * g ω ^ 2 := rfl

@[simp, grind =]
lemma optimalScalarBaseline_apply (p L g : Ω → ℝ) :
    optimalScalarBaseline p L g =
      (∑ ω : Ω, p ω * (L ω * g ω ^ 2)) / ∑ ω : Ω, p ω * g ω ^ 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2303_13117.reinforceEstimatorVar` under nonnegative weights $p
\ge 0$. -/
theorem reinforceEstimatorVar_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (L g : Ω → ℝ) (b : ℝ) :
    0 ≤ reinforceEstimatorVar p L g b :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hp ω) (sq_nonneg _)

/-- When $\sum_\omega p(\omega) g(\omega) = 0$, the baseline-shifted estimator $(L(\omega) - b)
g(\omega)$ has mean $\sum_\omega p(\omega) L(\omega) g(\omega)$. -/
theorem sum_mul_sub_baseline_mul_score_eq {p : Ω → ℝ} (L : Ω → ℝ) {g : Ω → ℝ} (b : ℝ)
    (hg : ∑ ω : Ω, p ω * g ω = 0) :
    ∑ ω : Ω, p ω * ((L ω - b) * g ω) = ∑ ω : Ω, p ω * (L ω * g ω) := by
  have hsplit : (∑ ω : Ω, p ω * ((L ω - b) * g ω)) =
      (∑ ω : Ω, p ω * (L ω * g ω)) - b * ∑ ω : Ω, p ω * g ω := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hsplit, hg, mul_zero, sub_zero]

/-- Under zero-mean score, `Papers.arxiv_2303_13117.reinforceEstimatorVar` equals the true
centered variance
of $(L(\omega) - b) g(\omega)$. -/
theorem reinforceEstimatorVar_eq_centered_var {p : Ω → ℝ} (L : Ω → ℝ) {g : Ω → ℝ} (b : ℝ)
    (hg : ∑ ω : Ω, p ω * g ω = 0) :
    reinforceEstimatorVar p L g b =
      ∑ ω : Ω, p ω * ((L ω - b) * g ω - ∑ ω' : Ω, p ω' * ((L ω' - b) * g ω')) ^ 2 := by
  rw [reinforceEstimatorVar_apply, sum_mul_sub_baseline_mul_score_eq L b hg]

/-- Second-moment identity $\mathrm{Var}((L - b) g) = \mathbb{E}[((L - b) g)^2] -
\mathbb{E}[L g]^2$ when $\sum_\omega p(\omega) = 1$ and $\sum_\omega p(\omega) g(\omega) = 0$. -/
theorem reinforceEstimatorVar_eq_second_moment_sub_sq {p : Ω → ℝ} (L : Ω → ℝ) {g : Ω → ℝ} (b : ℝ)
    (hnorm : ∑ ω : Ω, p ω = 1) (hg : ∑ ω : Ω, p ω * g ω = 0) :
    reinforceEstimatorVar p L g b =
      (∑ ω : Ω, p ω * ((L ω - b) * g ω) ^ 2) - (∑ ω : Ω, p ω * (L ω * g ω)) ^ 2 := by
  set μ := ∑ ω' : Ω, p ω' * (L ω' * g ω')
  have hexp : reinforceEstimatorVar p L g b =
      (∑ ω : Ω, p ω * ((L ω - b) * g ω) ^ 2) -
        2 * μ * (∑ ω : Ω, p ω * ((L ω - b) * g ω)) + μ ^ 2 * ∑ ω : Ω, p ω := by
    rw [reinforceEstimatorVar_apply]
    have h1 : (∑ ω : Ω, p ω * ((L ω - b) * g ω - μ) ^ 2) =
        ∑ ω : Ω, (p ω * ((L ω - b) * g ω) ^ 2 -
          2 * μ * (p ω * ((L ω - b) * g ω)) + μ ^ 2 * p ω) :=
      Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, sum_mul_sub_baseline_mul_score_eq L b hg, hnorm]; ring

private lemma reinforceEstimatorVar_quadratic_expand {p : Ω → ℝ} (L : Ω → ℝ) {g : Ω → ℝ} (b : ℝ)
    (hg : ∑ ω : Ω, p ω * g ω = 0) :
    reinforceEstimatorVar p L g b =
      reinforceEstimatorVar p L g 0 - 2 * b * (∑ ω : Ω, p ω * (L ω * g ω ^ 2)) +
        b ^ 2 * (∑ ω : Ω, p ω * g ω ^ 2) := by
  set μ := ∑ ω' : Ω, p ω' * (L ω' * g ω')
  have hpt : reinforceEstimatorVar p L g b =
      reinforceEstimatorVar p L g 0 - 2 * b * (∑ ω : Ω, p ω * (L ω * g ω ^ 2)) +
        2 * b * μ * (∑ ω : Ω, p ω * g ω) + b ^ 2 * (∑ ω : Ω, p ω * g ω ^ 2) := by
    rw [reinforceEstimatorVar_apply, reinforceEstimatorVar_apply]
    have hc : (∑ ω : Ω, p ω * ((L ω - b) * g ω - μ) ^ 2) =
        ∑ ω : Ω, ((p ω * ((L ω - 0) * g ω - μ) ^ 2 - 2 * b * (p ω * (L ω * g ω ^ 2))) +
          2 * b * μ * (p ω * g ω) + b ^ 2 * (p ω * g ω ^ 2)) :=
      Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hc, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hpt, hg, mul_zero, add_zero]

/-- **Completion-of-squares identity for the scalar REINFORCE baseline**: under zero-mean score and
$\sum_\omega p(\omega) g(\omega)^2 > 0$,
$\mathrm{Var}(b) = \mathrm{Var}(b^*) + (b - b^*)^2 \sum_\omega p(\omega) g(\omega)^2$. -/
theorem reinforceEstimatorVar_eq_optimalScalarBaseline_add_sq {p : Ω → ℝ} (L : Ω → ℝ)
    {g : Ω → ℝ} (b : ℝ) (hg : ∑ ω : Ω, p ω * g ω = 0) (hpos : 0 < ∑ ω : Ω, p ω * g ω ^ 2) :
    reinforceEstimatorVar p L g b =
      reinforceEstimatorVar p L g (optimalScalarBaseline p L g) +
        (b - optimalScalarBaseline p L g) ^ 2 * (∑ ω : Ω, p ω * g ω ^ 2) := by
  have hbStar : optimalScalarBaseline p L g * (∑ ω : Ω, p ω * g ω ^ 2) =
      ∑ ω : Ω, p ω * (L ω * g ω ^ 2) := div_mul_cancel₀ _ hpos.ne'
  rw [reinforceEstimatorVar_quadratic_expand L b hg,
    reinforceEstimatorVar_quadratic_expand L (optimalScalarBaseline p L g) hg, ← hbStar]
  ring

/-- Global optimality of `Papers.arxiv_2303_13117.optimalScalarBaseline`: $b^*$ minimizes
`Papers.arxiv_2303_13117.reinforceEstimatorVar` over all $b \in \mathbb{R}$. -/
theorem optimalScalarBaseline_le_reinforceEstimatorVar {p : Ω → ℝ} (L : Ω → ℝ) {g : Ω → ℝ} (b : ℝ)
    (hg : ∑ ω : Ω, p ω * g ω = 0) (hpos : 0 < ∑ ω : Ω, p ω * g ω ^ 2) :
    reinforceEstimatorVar p L g (optimalScalarBaseline p L g) ≤ reinforceEstimatorVar p L g b := by
  rw [reinforceEstimatorVar_eq_optimalScalarBaseline_add_sq L b hg hpos]
  linarith [mul_nonneg (sq_nonneg (b - optimalScalarBaseline p L g)) hpos.le]

/-- Strict uniqueness of `Papers.arxiv_2303_13117.optimalScalarBaseline` when
$\sum_\omega p(\omega) g(\omega)^2 > 0$. -/
theorem reinforceEstimatorVar_eq_optimalScalarBaseline_iff {p : Ω → ℝ} (L : Ω → ℝ)
    {g : Ω → ℝ} (b : ℝ) (hg : ∑ ω : Ω, p ω * g ω = 0) (hpos : 0 < ∑ ω : Ω, p ω * g ω ^ 2) :
    reinforceEstimatorVar p L g b = reinforceEstimatorVar p L g (optimalScalarBaseline p L g) ↔
      b = optimalScalarBaseline p L g := by
  rw [reinforceEstimatorVar_eq_optimalScalarBaseline_add_sq L b hg hpos]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩
  have hsq : (b - optimalScalarBaseline p L g) ^ 2 * (∑ ω : Ω, p ω * g ω ^ 2) = 0 := by linarith
  exact (mul_eq_zero.mp hsq).elim (fun h0 ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
    (fun hD ↦ absurd hD hpos.ne')

end OptimalScalarBaseline

/-! ### 3. Critic, Greedy-Rollout, and POMO Shared Multi-Rollout Baselines (Appendix A.2–A.3) -/

section GreedyBaselineDef

variable {S P Ω : Type*}

/-- Greedy-rollout baseline $b(s) = L(s, \mathrm{greedyRollout}(s, \theta^{\mathrm{BL}}))$ from the
Attention Model training loop in Appendix A.2–A.3. -/
def greedyBaseline (L : S → Ω → ℝ) (greedyRollout : S → P → Ω) (θBL : P) (s : S) : ℝ :=
  L s (greedyRollout s θBL)

lemma greedyBaseline_def (L : S → Ω → ℝ) (greedyRollout : S → P → Ω) (θBL : P) :
    greedyBaseline L greedyRollout θBL = fun s ↦ L s (greedyRollout s θBL) := rfl

@[simp, grind =]
lemma greedyBaseline_apply (L : S → Ω → ℝ) (greedyRollout : S → P → Ω) (θBL : P) (s : S) :
    greedyBaseline L greedyRollout θBL s = L s (greedyRollout s θBL) := rfl

end GreedyBaselineDef

section CriticAndGreedyUnbiasedness

variable {S E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Ω]

/-- Unbiasedness of the PN+RL state-only critic baseline $b(s) = \mathrm{critic}(s)$
(Appendix A.3). -/
theorem hasFDerivAt_expectedReturn_criticBaseline {p : E → S → Ω → ℝ} {dp : Ω → E →L[ℝ] ℝ}
    {L : S → Ω → ℝ} (critic : S → ℝ) (s : S) {θ : E}
    (hdiff : ∀ ω, HasFDerivAt (fun θ' ↦ p θ' s ω) (dp ω) θ) (hpos : ∀ ω, 0 < p θ s ω)
    (hnorm : ∀ θ', ∑ ω : Ω, p θ' s ω = 1) :
    HasFDerivAt (expectedReturn (fun θ' ↦ p θ' s) (L s))
      (∑ ω : Ω, (p θ s ω * (L s ω - critic s)) • ((p θ s ω)⁻¹ • dp ω)) θ :=
  hasFDerivAt_expectedReturn_eq_reinforceGrad_of_sum_eq_one (critic s) hdiff hpos hnorm

/-- Unbiasedness of the Attention Model greedy-rollout baseline (Appendix A.2–A.3) for frozen
$\theta^{\mathrm{BL}}$. -/
theorem hasFDerivAt_expectedReturn_greedyBaseline {p : E → S → Ω → ℝ} {dp : Ω → E →L[ℝ] ℝ}
    {L : S → Ω → ℝ} (greedyRollout : S → E → Ω) (θBL : E) (s : S) {θ : E}
    (hdiff : ∀ ω, HasFDerivAt (fun θ' ↦ p θ' s ω) (dp ω) θ) (hpos : ∀ ω, 0 < p θ s ω)
    (hnorm : ∀ θ', ∑ ω : Ω, p θ' s ω = 1) :
    HasFDerivAt (expectedReturn (fun θ' ↦ p θ' s) (L s))
      (∑ ω : Ω, (p θ s ω * (L s ω - greedyBaseline L greedyRollout θBL s)) •
        ((p θ s ω)⁻¹ • dp ω)) θ :=
  hasFDerivAt_expectedReturn_eq_reinforceGrad_of_sum_eq_one
    (greedyBaseline L greedyRollout θBL s) hdiff hpos hnorm

end CriticAndGreedyUnbiasedness

section PairedTestUpdate

variable {P : Type*}

/-- Attention Model epoch-end baseline parameter update rule via a one-sided paired significance
test (Appendix A.2): replaces $\theta^{\mathrm{BL}}$ with $\theta$ iff
$p_{\mathrm{val}} < \alpha$. -/
noncomputable def updateBaselineParams (α pVal : ℝ) (θ θBL : P) : P :=
  if pVal < α then θ else θBL

lemma updateBaselineParams_def (α pVal : ℝ) (θ θBL : P) :
    updateBaselineParams α pVal θ θBL = if pVal < α then θ else θBL := rfl

@[simp, grind =]
lemma updateBaselineParams_of_lt {α pVal : ℝ} (h : pVal < α) (θ θBL : P) :
    updateBaselineParams α pVal θ θBL = θ := by simp [updateBaselineParams_def, h]

@[simp, grind =]
lemma updateBaselineParams_of_le {α pVal : ℝ} (h : α ≤ pVal) (θ θBL : P) :
    updateBaselineParams α pVal θ θBL = θBL := by simp [updateBaselineParams_def, not_lt.mpr h]

@[simp, grind =]
lemma updateBaselineParams_self (α pVal : ℝ) (θ : P) :
    updateBaselineParams α pVal θ θ = θ := by simp [updateBaselineParams_def]

/-- `Papers.arxiv_2303_13117.updateBaselineParams` returns either $\theta$ or
$\theta^{\mathrm{BL}}$. -/
theorem updateBaselineParams_eq_or (α pVal : ℝ) (θ θBL : P) :
    updateBaselineParams α pVal θ θBL = θ ∨ updateBaselineParams α pVal θ θBL = θBL := by
  by_cases h : pVal < α
  · exact Or.inl (updateBaselineParams_of_lt h θ θBL)
  · exact Or.inr (updateBaselineParams_of_le (le_of_not_gt h) θ θBL)

end PairedTestUpdate

section PomoSharedBaseline

variable {Ω V : Type*} [AddCommGroup V] [Module ℝ V]

/-- POMO shared multi-rollout baseline $b(\pi_1, \dots, \pi_N) = \frac{1}{N} \sum_{k=1}^N L(\pi_k)$
(Appendix A.3). -/
noncomputable def pomoSharedBaseline {N : ℕ} (L : Ω → ℝ) (π : Fin N → Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, L (π k)

lemma pomoSharedBaseline_def {N : ℕ} (L : Ω → ℝ) :
    pomoSharedBaseline (N := N) L = fun π ↦ (1 / (N : ℝ)) * ∑ k : Fin N, L (π k) := rfl

@[simp, grind =]
lemma pomoSharedBaseline_apply {N : ℕ} (L : Ω → ℝ) (π : Fin N → Ω) :
    pomoSharedBaseline L π = (1 / (N : ℝ)) * ∑ k : Fin N, L (π k) := rfl

/-- POMO single-instance multi-start gradient estimator
$\frac{1}{N} \sum_{j=1}^N (L(\pi_j) - b_{\mathrm{POMO}}(\pi)) g_j(\pi_j)$ (Appendix A.2). -/
noncomputable def pomoBatchGrad {N : ℕ} (L : Ω → ℝ) (g : Fin N → Ω → V) (π : Fin N → Ω) : V :=
  (1 / (N : ℝ)) • ∑ j : Fin N, (L (π j) - pomoSharedBaseline L π) • g j (π j)

lemma pomoBatchGrad_def {N : ℕ} (L : Ω → ℝ) (g : Fin N → Ω → V) :
    pomoBatchGrad L g =
      fun π ↦ (1 / (N : ℝ)) • ∑ j : Fin N, (L (π j) - pomoSharedBaseline L π) • g j (π j) := rfl

@[simp, grind =]
lemma pomoBatchGrad_apply {N : ℕ} (L : Ω → ℝ) (g : Fin N → Ω → V) (π : Fin N → Ω) :
    pomoBatchGrad L g π =
      (1 / (N : ℝ)) • ∑ j : Fin N, (L (π j) - pomoSharedBaseline L π) • g j (π j) := rfl

/-- At $N = 1$ start node, `Papers.arxiv_2303_13117.pomoBatchGrad` vanishes identically for every
sample. -/
theorem pomoBatchGrad_one (L : Ω → ℝ) (g : Fin 1 → Ω → V) (π : Fin 1 → Ω) :
    pomoBatchGrad L g π = 0 := by simp

private lemma sum_prod_smul_coord [Fintype Ω] {N : ℕ}
    (q : Fin N → Ω → ℝ) (j : Fin N) (v : Ω → V) :
    ∑ π : (Fin N → Ω), (∏ i : Fin N, q i (π i)) • v (π j) =
      (∏ i ∈ Finset.univ.erase j, ∑ ω : Ω, q i ω) • ∑ ω : Ω, q j ω • v ω := by
  classical
  have hmem : ∀ i : Fin N, i ∈ Finset.univ.erase j ↔ i ≠ j :=
    fun i ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ i))
  rw [Fintype.sum_equiv (Equiv.funSplitAt j Ω)
    (fun π : Fin N → Ω ↦ (∏ i : Fin N, q i (π i)) • v (π j))
    (fun x : Ω × ({i : Fin N // i ≠ j} → Ω) ↦
      (∏ i : Fin N, q i ((Equiv.funSplitAt j Ω).symm x i)) • v x.1)]
  · rw [Fintype.sum_prod_type]
    have hprod_split : ∀ (ω : Ω) (π' : {i : Fin N // i ≠ j} → Ω),
        (∏ i : Fin N, q i ((Equiv.funSplitAt j Ω).symm (ω, π') i)) =
          q j ω * ∏ i : {i : Fin N // i ≠ j}, q i.val (π' i) := by
      intro ω π'
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp [Equiv.funSplitAt]
      · rw [Finset.prod_subtype (p := fun i ↦ i ≠ j) (Finset.univ.erase j) hmem]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [Equiv.funSplitAt, i.property]
    simp_rw [hprod_split, mul_comm (q j _), mul_smul, ← Finset.sum_smul, ← Fintype.prod_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Finset.prod_subtype (p := fun i ↦ i ≠ j) (Finset.univ.erase j) hmem
      (fun i ↦ ∑ ω' : Ω, q i ω')]
  · intro π
    have heq : (Equiv.funSplitAt j Ω).symm (Equiv.funSplitAt j Ω π) = π :=
      (Equiv.funSplitAt j Ω).symm_apply_apply π
    rw [heq]; rfl

/-- **POMO shared multi-rollout baseline expectation theorem**: for $N \ge 1$ independent rollouts
$\pi_j \sim p_j$ with $\sum_\omega p_j(\omega) = 1$ and $\sum_\omega p_j(\omega) g_j(\omega) = 0$,
the expected POMO batch gradient equals $\frac{N - 1}{N}$ times the mean multi-start policy
gradient $\frac{1}{N} \sum_{j=1}^N \sum_{\omega \in \Omega} p_j(\omega) L(\omega) g_j(\omega)$. -/
theorem sum_prod_smul_pomoBatchGrad [Fintype Ω] {N : ℕ}
    {p : Fin N → Ω → ℝ} (L : Ω → ℝ) {g : Fin N → Ω → V}
    (hN : 0 < N) (hnorm : ∀ j, ∑ ω : Ω, p j ω = 1) (hscore : ∀ j, ∑ ω : Ω, p j ω • g j ω = 0) :
    ∑ π : (Fin N → Ω), (∏ j : Fin N, p j (π j)) • pomoBatchGrad L g π =
      (((N : ℝ) - 1) / (N : ℝ)) •
        ((1 / (N : ℝ)) • ∑ j : Fin N, ∑ ω : Ω, (p j ω * L ω) • g j ω) := by
  classical
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ j : Fin N,
      (∑ π : (Fin N → Ω),
        (∏ i : Fin N, p i (π i)) • ((L (π j) - pomoSharedBaseline L π) • g j (π j))) =
        (((N : ℝ) - 1) / (N : ℝ)) • ∑ ω : Ω, (p j ω * L ω) • g j ω := by
    intro j
    have hdiag : (∑ π : (Fin N → Ω), (∏ i : Fin N, p i (π i)) • (L (π j) • g j (π j))) =
        ∑ ω : Ω, (p j ω * L ω) • g j ω := by
      rw [sum_prod_smul_coord p j (fun ω ↦ L ω • g j ω),
        Finset.prod_eq_one fun i _ ↦ hnorm i, one_smul]
      exact Finset.sum_congr rfl fun ω _ ↦ (mul_smul _ _ _).symm
    have hoff : ∀ k : Fin N, k ≠ j →
        (∑ π : (Fin N → Ω), ((∏ i : Fin N, p i (π i)) * L (π k)) • g j (π j)) = 0 := by
      intro k hkj
      let q : Fin N → Ω → ℝ := Function.update p k (fun ω ↦ p k ω * L ω)
      have hq_prod : ∀ π : Fin N → Ω,
          (∏ i : Fin N, p i (π i)) * L (π k) = ∏ i : Fin N, q i (π i) := by
        intro π
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ q i (π i)) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ p i (π i)) (Finset.mem_univ k)]
        have hrest : (∏ i ∈ Finset.univ.erase k, q i (π i)) =
            ∏ i ∈ Finset.univ.erase k, p i (π i) :=
          Finset.prod_congr rfl fun i hi ↦
            congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ p) (π i)
        have hqk : q k (π k) = p k (π k) * L (π k) := by simp [q]
        rw [hqk, hrest]; ring
      have hqj : q j = p j := Function.update_of_ne hkj.symm _ p
      simp_rw [hq_prod]
      rw [sum_prod_smul_coord q j (fun ω ↦ g j ω), hqj, hscore j, smul_zero]
    have hbase : (∑ π : (Fin N → Ω),
        (∏ i : Fin N, p i (π i)) • (pomoSharedBaseline L π • g j (π j))) =
        (1 / (N : ℝ)) • ∑ ω : Ω, (p j ω * L ω) • g j ω := by
      have h1 : ∀ π : Fin N → Ω,
          (∏ i : Fin N, p i (π i)) • (pomoSharedBaseline L π • g j (π j)) =
            (1 / (N : ℝ)) • ∑ k : Fin N, ((∏ i : Fin N, p i (π i)) * L (π k)) • g j (π j) := by
        intro π
        rw [pomoSharedBaseline_apply, mul_smul,
          smul_comm (∏ i : Fin N, p i (π i)) (1 / (N : ℝ)), Finset.sum_smul, Finset.smul_sum]
        exact congrArg ((1 / (N : ℝ)) • ·) (Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul])
      simp_rw [h1, ← Finset.smul_sum]
      rw [Finset.sum_comm]
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [← hdiag]
        exact Finset.sum_congr rfl fun π _ ↦ mul_smul _ _ _
      · exact fun k _ hkj ↦ hoff k hkj
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    have hsplit : (∑ π : (Fin N → Ω),
        (∏ i : Fin N, p i (π i)) • ((L (π j) - pomoSharedBaseline L π) • g j (π j))) =
        (∑ π : (Fin N → Ω), (∏ i : Fin N, p i (π i)) • (L (π j) • g j (π j))) -
          ∑ π : (Fin N → Ω),
            (∏ i : Fin N, p i (π i)) • (pomoSharedBaseline L π • g j (π j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun π _ ↦ by rw [sub_smul, smul_sub]
    rw [hsplit, hdiag, hbase]
    nth_rw 1 [← one_smul ℝ (∑ ω : Ω, (p j ω * L ω) • g j ω)]
    rw [← sub_smul, one_sub_div hN_ne]
  calc
    ∑ π : (Fin N → Ω), (∏ j : Fin N, p j (π j)) • pomoBatchGrad L g π
        = (1 / (N : ℝ)) • ∑ j : Fin N, ∑ π : (Fin N → Ω),
            (∏ i : Fin N, p i (π i)) • ((L (π j) - pomoSharedBaseline L π) • g j (π j)) := by
          have hpull : (∑ π : (Fin N → Ω), (∏ j : Fin N, p j (π j)) • pomoBatchGrad L g π) =
              (1 / (N : ℝ)) • ∑ π : (Fin N → Ω), ∑ j : Fin N,
                (∏ i : Fin N, p i (π i)) • ((L (π j) - pomoSharedBaseline L π) • g j (π j)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            rw [pomoBatchGrad_apply, smul_comm, Finset.smul_sum]
          rw [hpull, Finset.sum_comm]
    _ = (1 / (N : ℝ)) • ∑ j : Fin N,
          ((((N : ℝ) - 1) / (N : ℝ)) • ∑ ω : Ω, (p j ω * L ω) • g j ω) :=
          congrArg ((1 / (N : ℝ)) • ·) (Finset.sum_congr rfl fun j _ ↦ hterm j)
    _ = (((N : ℝ) - 1) / (N : ℝ)) •
          ((1 / (N : ℝ)) • ∑ j : Fin N, ∑ ω : Ω, (p j ω * L ω) • g j ω) := by
          rw [← Finset.smul_sum, smul_comm]

end PomoSharedBaseline

/-! ### 4. Causal Step-Wise Reward-to-Go Policy Gradient and Equation (3) Normalization -/

section RewardToGo

variable {A : Type*}

/-- Total episode return $\sum_{t=0}^T r_t(\pi_{0:t})$ decomposed into causal prefix-dependent step
rewards over horizon $T + 1$ (`Fin (T + 1)` representing $\{0, \dots, T\}$ in Section 4.2). -/
def totalTrajectoryReturn {T : ℕ}
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ) (π : Fin (T + 1) → A) : ℝ :=
  ∑ t : Fin (T + 1), stepReward t (fun k ↦ π ⟨k.val, Nat.lt_of_lt_of_le k.isLt t.isLt⟩)

lemma totalTrajectoryReturn_def {T : ℕ}
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ) :
    totalTrajectoryReturn stepReward = fun π ↦ ∑ t : Fin (T + 1),
      stepReward t (fun k ↦ π ⟨k.val, Nat.lt_of_lt_of_le k.isLt t.isLt⟩) := rfl

@[simp, grind =]
lemma totalTrajectoryReturn_apply {T : ℕ}
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ) (π : Fin (T + 1) → A) :
    totalTrajectoryReturn stepReward π =
      ∑ t : Fin (T + 1), stepReward t (fun k ↦ π ⟨k.val, Nat.lt_of_lt_of_le k.isLt t.isLt⟩) := rfl

/-- Causal reward-to-go ("sum of future rewards", Section 4.2) $L(\pi_t \mid s_t) =
\sum_{k=t}^T r_k(\pi_{0:k})$ starting from step $t \in \{0, \dots, T\}$. -/
def rewardToGo {T : ℕ} (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (π : Fin (T + 1) → A) (t : Fin (T + 1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ t ≤ k),
    stepReward k (fun j ↦ π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)

lemma rewardToGo_def {T : ℕ} (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (π : Fin (T + 1) → A) :
    rewardToGo stepReward π = fun t ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ t ≤ k),
      stepReward k (fun j ↦ π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) := rfl

@[simp, grind =]
lemma rewardToGo_apply {T : ℕ} (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (π : Fin (T + 1) → A) (t : Fin (T + 1)) :
    rewardToGo stepReward π t = ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ t ≤ k),
      stepReward k (fun j ↦ π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) := rfl

/-- At initial step $t = 0$, `Papers.arxiv_2303_13117.rewardToGo` equals
`Papers.arxiv_2303_13117.totalTrajectoryReturn`. -/
theorem rewardToGo_zero {T : ℕ} (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (π : Fin (T + 1) → A) :
    rewardToGo stepReward π 0 = totalTrajectoryReturn stepReward π := by
  rw [rewardToGo_apply, totalTrajectoryReturn_apply,
    Finset.filter_true_of_mem fun k _ ↦ Fin.zero_le k]

/-- Backward Bellman step recursion for `Papers.arxiv_2303_13117.rewardToGo`:
$G_t = r_t(\pi_{0:t}) + G_{t+1}$. -/
theorem rewardToGo_castSucc_eq_add_succ {T : ℕ}
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (π : Fin (T + 1) → A) (t : Fin T) :
    rewardToGo stepReward π t.castSucc =
      stepReward t.castSucc (fun j ↦ π ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.castSucc.isLt⟩) +
        rewardToGo stepReward π t.succ := by
  rw [rewardToGo_apply, rewardToGo_apply]
  have hset : Finset.univ.filter (fun k : Fin (T + 1) ↦ t.castSucc ≤ k) =
      insert t.castSucc (Finset.univ.filter (fun k : Fin (T + 1) ↦ t.succ ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hnotmem : t.castSucc ∉ Finset.univ.filter (fun k : Fin (T + 1) ↦ t.succ ≤ k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [hset, Finset.sum_insert hnotmem]

/-- Decomposition of `Papers.arxiv_2303_13117.totalTrajectoryReturn` at step $t$ into strictly
past rewards
($k < t$) plus future reward-to-go ($k \ge t$). -/
theorem totalTrajectoryReturn_eq_past_add_rewardToGo {T : ℕ}
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (π : Fin (T + 1) → A) (t : Fin (T + 1)) :
    totalTrajectoryReturn stepReward π =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ k < t),
        stepReward k (fun j ↦ π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)) +
        rewardToGo stepReward π t := by
  rw [totalTrajectoryReturn_apply, rewardToGo_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (T + 1) ↦ k < t)]
  congr 2; ext k; simp [not_lt]

end RewardToGo

section StepwisePolicyGradient

variable {A V : Type*} [Fintype A] [AddCommGroup V] [Module ℝ V]

/-- Causal step-wise score sum
$\sum_{t=0}^T \mathbb{E}_{\pi \sim p_\theta}[(G_t(\pi) - b_t(\pi_{0:t-1})) \nabla_\theta \log
p_t(\pi_t \mid \pi_{0:t-1})]$. -/
def stepwiseScoreSum {T : ℕ} (stepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → ℝ)
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (b : (t : Fin (T + 1)) → (Fin t.val → A) → ℝ)
    (dLogStepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → V) : V :=
  ∑ t : Fin (T + 1), ∑ π : (Fin (T + 1) → A),
    (rolloutProb stepProb π *
      (rewardToGo stepReward π t - b t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩))) •
      dLogStepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)

lemma stepwiseScoreSum_def {T : ℕ} (stepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → ℝ)
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (b : (t : Fin (T + 1)) → (Fin t.val → A) → ℝ)
    (dLogStepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → V) :
    stepwiseScoreSum stepProb stepReward b dLogStepProb =
      ∑ t : Fin (T + 1), ∑ π : (Fin (T + 1) → A),
        (rolloutProb stepProb π *
          (rewardToGo stepReward π t - b t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩))) •
          dLogStepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t) := rfl

/-- Uniform-step expectation $\frac{1}{T + 1}$ times `Papers.arxiv_2303_13117.stepwiseScoreSum`,
matching
$\mathbb{E}_{t \sim \{0, \dots, T\}}[\cdots]$ in Equation (3). -/
noncomputable def stepwiseUniformExpectation {T : ℕ}
    (stepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → ℝ)
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (b : (t : Fin (T + 1)) → (Fin t.val → A) → ℝ)
    (dLogStepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → V) : V :=
  (1 / ((T + 1 : ℕ) : ℝ)) • stepwiseScoreSum stepProb stepReward b dLogStepProb

lemma stepwiseUniformExpectation_def {T : ℕ}
    (stepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → ℝ)
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (b : (t : Fin (T + 1)) → (Fin t.val → A) → ℝ)
    (dLogStepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → V) :
    stepwiseUniformExpectation stepProb stepReward b dLogStepProb =
      (1 / ((T + 1 : ℕ) : ℝ)) • stepwiseScoreSum stepProb stepReward b dLogStepProb := rfl

/-- Positive collinearity of Equation (3)'s uniform-step expectation with the exact step-wise
gradient sum for every $T \in \mathbb{N}$. -/
theorem smul_stepwiseUniformExpectation_eq_stepwiseScoreSum {T : ℕ}
    (stepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → ℝ)
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (b : (t : Fin (T + 1)) → (Fin t.val → A) → ℝ)
    (dLogStepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → V) :
    ((T + 1 : ℕ) : ℝ) • stepwiseUniformExpectation stepProb stepReward b dLogStepProb =
      stepwiseScoreSum stepProb stepReward b dLogStepProb := by
  rw [stepwiseUniformExpectation_def, smul_smul, mul_one_div_cancel (by positivity), one_smul]

/-- At single-step horizon $T = 0$, `Papers.arxiv_2303_13117.stepwiseUniformExpectation` and
`Papers.arxiv_2303_13117.stepwiseScoreSum` coincide. -/
@[simp, grind =]
theorem stepwiseUniformExpectation_zero
    (stepProb : (t : Fin 1) → (Fin t.val → A) → A → ℝ)
    (stepReward : (t : Fin 1) → (Fin (t.val + 1) → A) → ℝ)
    (b : (t : Fin 1) → (Fin t.val → A) → ℝ)
    (dLogStepProb : (t : Fin 1) → (Fin t.val → A) → A → V) :
    stepwiseUniformExpectation (T := 0) stepProb stepReward b dLogStepProb =
      stepwiseScoreSum stepProb stepReward b dLogStepProb := by
  simp [stepwiseUniformExpectation_def]

private lemma sum_rolloutProb_smul_step_eq_zero {M : ℕ}
    {stepProb : (s : Fin M) → (Fin s.val → A) → A → ℝ}
    (hnorm : ∀ (s : Fin M) (h : Fin s.val → A), ∑ a : A, stepProb s h a = 1)
    (t : Fin M) (v : (Fin t.val → A) → A → V)
    (hv : ∀ h : Fin t.val → A, ∑ a : A, stepProb t h a • v h a = 0) :
    ∑ π : (Fin M → A),
      rolloutProb stepProb π • v (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t) = 0 := by
  induction M with
  | zero => exact Fin.elim0 t
  | succ M ih =>
    revert v hv
    refine Fin.lastCases ?_ ?_ t
    · intro v hv
      rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (M + 1) ↦ A) _
        (fun π ↦ rolloutProb stepProb π •
          v (fun k ↦ π ⟨k.val, lt_trans k.isLt (Fin.last M).isLt⟩) (π (Fin.last M)))
        (fun _ ↦ rfl), Fintype.sum_prod_type_right]
      simp_rw [Fin.snocEquiv_apply, rolloutProb_snoc]
      have hinner : ∀ π₀ : Fin M → A,
          (∑ a : A, (rolloutProb (fun s h b ↦ stepProb s.castSucc h b) π₀ *
            stepProb (Fin.last M) π₀ a) •
            v (fun k ↦ (Fin.snoc π₀ a : Fin (M + 1) → A)
              ⟨k.val, lt_trans k.isLt (Fin.last M).isLt⟩)
              ((Fin.snoc π₀ a : Fin (M + 1) → A) (Fin.last M))) = 0 := by
        intro π₀
        have hcongr : ∀ a : A,
            v (fun k ↦ (Fin.snoc π₀ a : Fin (M + 1) → A)
              ⟨k.val, lt_trans k.isLt (Fin.last M).isLt⟩)
              ((Fin.snoc π₀ a : Fin (M + 1) → A) (Fin.last M)) = v π₀ a := by
          intro a
          have hpref : (fun k : Fin (Fin.last M).val ↦ (Fin.snoc π₀ a : Fin (M + 1) → A)
              ⟨k.val, lt_trans k.isLt (Fin.last M).isLt⟩) = π₀ := by
            ext k; exact @Fin.snoc_castSucc M (fun _ ↦ A) a π₀ k
          rw [hpref, Fin.snoc_last]
        simp_rw [hcongr, mul_smul, ← Finset.smul_sum, hv π₀, smul_zero]
      simp_rw [hinner, Finset.sum_const_zero]
    · intro s v hv
      rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (M + 1) ↦ A) _
        (fun π ↦ rolloutProb stepProb π •
          v (fun k ↦ π ⟨k.val, lt_trans k.isLt s.castSucc.isLt⟩) (π s.castSucc))
        (fun _ ↦ rfl), Fintype.sum_prod_type_right]
      simp_rw [Fin.snocEquiv_apply, rolloutProb_snoc]
      have hinner : ∀ π₀ : Fin M → A,
          (∑ a : A, (rolloutProb (fun r h b ↦ stepProb r.castSucc h b) π₀ *
            stepProb (Fin.last M) π₀ a) •
            v (fun k ↦ (Fin.snoc π₀ a : Fin (M + 1) → A)
              ⟨k.val, lt_trans k.isLt s.castSucc.isLt⟩)
              ((Fin.snoc π₀ a : Fin (M + 1) → A) s.castSucc)) =
            rolloutProb (fun r h b ↦ stepProb r.castSucc h b) π₀ •
              v (fun k ↦ π₀ ⟨k.val, lt_trans k.isLt s.isLt⟩) (π₀ s) := by
        intro π₀
        have hcongr : ∀ a : A,
            v (fun k ↦ (Fin.snoc π₀ a : Fin (M + 1) → A)
              ⟨k.val, lt_trans k.isLt s.castSucc.isLt⟩)
              ((Fin.snoc π₀ a : Fin (M + 1) → A) s.castSucc) =
              v (fun k ↦ π₀ ⟨k.val, lt_trans k.isLt s.isLt⟩) (π₀ s) := by
          intro a
          have hpref : (fun k : Fin s.castSucc.val ↦ (Fin.snoc π₀ a : Fin (M + 1) → A)
              ⟨k.val, lt_trans k.isLt s.castSucc.isLt⟩) =
              fun k : Fin s.val ↦ π₀ ⟨k.val, lt_trans k.isLt s.isLt⟩ := by
            ext k; exact @Fin.snoc_castSucc M (fun _ ↦ A) a π₀ ⟨k.val, lt_trans k.isLt s.isLt⟩
          rw [hpref, @Fin.snoc_castSucc M (fun _ ↦ A) a π₀ s]; rfl
        simp_rw [hcongr, ← Finset.sum_smul, ← Finset.mul_sum, hnorm (Fin.last M) π₀, mul_one]
      simp_rw [hinner]
      exact ih (fun r h ↦ hnorm r.castSucc h) s v hv

/-- Zero rollout expectation of any causal state baseline $b_t(\pi_{0:t-1})$ against the step-$t$
score function. -/
theorem sum_rolloutProb_baseline_smul_score_eq_zero {T : ℕ}
    {stepProb : (s : Fin (T + 1)) → (Fin s.val → A) → A → ℝ}
    (hnorm : ∀ s h, ∑ a : A, stepProb s h a = 1)
    (b : (t : Fin (T + 1)) → (Fin t.val → A) → ℝ)
    {dLogStepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → V}
    (hscore : ∀ t h, ∑ a : A, stepProb t h a • dLogStepProb t h a = 0) (t : Fin (T + 1)) :
    ∑ π : (Fin (T + 1) → A),
      (rolloutProb stepProb π * b t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩)) •
        dLogStepProb t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t) = 0 := by
  simp_rw [mul_smul]
  refine sum_rolloutProb_smul_step_eq_zero hnorm t (fun h a ↦ b t h • dLogStepProb t h a)
    fun h ↦ ?_
  simp_rw [smul_comm (stepProb t h _) (b t h), ← Finset.smul_sum, hscore t h, smul_zero]

/-- Zero rollout expectation of any strictly past step reward $r_k(\pi_{0:k})$ ($k < t$) against
the step-$t$ score function. -/
theorem sum_rolloutProb_pastReward_smul_score_eq_zero {T : ℕ}
    {stepProb : (s : Fin (T + 1)) → (Fin s.val → A) → A → ℝ}
    (hnorm : ∀ s h, ∑ a : A, stepProb s h a = 1)
    (stepReward : (s : Fin (T + 1)) → (Fin (s.val + 1) → A) → ℝ)
    {dLogStepProb : (t : Fin (T + 1)) → (Fin t.val → A) → A → V}
    (hscore : ∀ t h, ∑ a : A, stepProb t h a • dLogStepProb t h a = 0)
    {k t : Fin (T + 1)} (hkt : k < t) :
    ∑ π : (Fin (T + 1) → A),
      (rolloutProb stepProb π *
        stepReward k (fun j ↦ π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)) •
        dLogStepProb t (fun j ↦ π ⟨j.val, lt_trans j.isLt t.isLt⟩) (π t) = 0 := by
  have hk_le : k.val + 1 ≤ t.val := hkt
  simp_rw [mul_smul]
  have hmeas : ∀ π : Fin (T + 1) → A,
      stepReward k (fun j ↦ π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) =
        stepReward k (fun j ↦ (fun m : Fin t.val ↦ π ⟨m.val, lt_trans m.isLt t.isLt⟩)
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk_le⟩) := fun _ ↦ rfl
  simp_rw [hmeas]
  refine sum_rolloutProb_smul_step_eq_zero hnorm t
    (fun h a ↦ stepReward k (fun j ↦ h ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk_le⟩) •
      dLogStepProb t h a) fun h ↦ ?_
  simp_rw [smul_comm (stepProb t h _) (stepReward k _), ← Finset.smul_sum, hscore t h, smul_zero]

end StepwisePolicyGradient

section StepwisePolicyGradientFDeriv

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Causal step-wise reward-to-go policy gradient theorem**: for any differentiable, strictly
positive, normalized autoregressive policy `stepProb` over horizon $T + 1$ and any causal state
baseline `b`, the Fréchet derivative of expected episode return equals
`Papers.arxiv_2303_13117.stepwiseScoreSum`. -/
theorem hasFDerivAt_expectedReturn_eq_stepwiseSum {T : ℕ}
    {stepProb : E → (t : Fin (T + 1)) → (Fin t.val → A) → A → ℝ}
    {dpStep : (t : Fin (T + 1)) → (Fin t.val → A) → A → E →L[ℝ] ℝ}
    (stepReward : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → ℝ)
    (b : (t : Fin (T + 1)) → (Fin t.val → A) → ℝ) {θ : E}
    (hdiff : ∀ t h a, HasFDerivAt (fun θ' ↦ stepProb θ' t h a) (dpStep t h a) θ)
    (hpos : ∀ t h a, 0 < stepProb θ t h a)
    (hnorm : ∀ θ' t h, ∑ a : A, stepProb θ' t h a = 1) :
    HasFDerivAt
      (expectedReturn (fun θ' ↦ rolloutProb (stepProb θ')) (totalTrajectoryReturn stepReward))
      (stepwiseScoreSum (stepProb θ) stepReward b
        (fun t h a ↦ (stepProb θ t h a)⁻¹ • dpStep t h a)) θ := by
  let dLog : (t : Fin (T + 1)) → (Fin t.val → A) → A → E →L[ℝ] ℝ :=
    fun t h a ↦ (stepProb θ t h a)⁻¹ • dpStep t h a
  have hscore : ∀ t h, ∑ a : A, stepProb θ t h a • dLog t h a = 0 := fun t h ↦
    sum_smul_inv_smul_eq_zero_of_sum_eq_one (p := fun θ' a ↦ stepProb θ' t h a)
      (dp := dpStep t h) (hdiff t h) (hpos t h) (fun θ' ↦ hnorm θ' t h)
  have hrollout : ∀ π : Fin (T + 1) → A,
      HasFDerivAt (fun θ' ↦ rolloutProb (stepProb θ') π)
        (∑ t : Fin (T + 1), rolloutProb (stepProb θ) π •
          dLog t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)) θ := by
    intro π
    have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin (T + 1))))
      (g := fun t θ' ↦ stepProb θ' t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t))
      (g' := fun t ↦ dpStep t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t))
      (x := θ) (fun t _ ↦ hdiff t _ (π t))
    refine hprod.congr_fderiv (Finset.sum_congr rfl fun t _ ↦ ?_)
    have herase := Finset.mul_prod_erase Finset.univ
      (fun s ↦ stepProb θ s (fun k ↦ π ⟨k.val, lt_trans k.isLt s.isLt⟩) (π s))
      (Finset.mem_univ t)
    have hne := (hpos t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)).ne'
    have hfac : (∏ s ∈ Finset.univ.erase t,
        stepProb θ s (fun k ↦ π ⟨k.val, lt_trans k.isLt s.isLt⟩) (π s)) =
        rolloutProb (stepProb θ) π *
          (stepProb θ t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t))⁻¹ := by
      rw [rolloutProb_apply, ← herase, mul_right_comm, mul_inv_cancel₀ hne, one_mul]
    rw [hfac, mul_smul]
  have hexp : HasFDerivAt
      (expectedReturn (fun θ' ↦ rolloutProb (stepProb θ')) (totalTrajectoryReturn stepReward))
      (∑ π : (Fin (T + 1) → A), totalTrajectoryReturn stepReward π •
        ∑ t : Fin (T + 1), rolloutProb (stepProb θ) π •
          dLog t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)) θ := by
    rw [expectedReturn_def]
    exact HasFDerivAt.fun_sum fun π _ ↦ (hrollout π).mul_const (totalTrajectoryReturn stepReward π)
  refine hexp.congr_fderiv ?_
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, stepwiseScoreSum_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hstep : (∑ π : (Fin (T + 1) → A), totalTrajectoryReturn stepReward π •
      (rolloutProb (stepProb θ) π • dLog t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t))) =
      ∑ π : (Fin (T + 1) → A), (rolloutProb (stepProb θ) π * rewardToGo stepReward π t) •
        dLog t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t) := by
    have hdecomp : ∀ π : Fin (T + 1) → A,
        totalTrajectoryReturn stepReward π •
          (rolloutProb (stepProb θ) π •
            dLog t (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t)) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ k < t),
            (rolloutProb (stepProb θ) π *
              stepReward k (fun j ↦ π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)) •
              dLog t (fun j ↦ π ⟨j.val, lt_trans j.isLt t.isLt⟩) (π t)) +
            (rolloutProb (stepProb θ) π * rewardToGo stepReward π t) •
              dLog t (fun j ↦ π ⟨j.val, lt_trans j.isLt t.isLt⟩) (π t) := fun π ↦ by
      rw [totalTrajectoryReturn_eq_past_add_rewardToGo stepReward π t, ← mul_smul,
        mul_comm _ (rolloutProb (stepProb θ) π), mul_add, add_smul, Finset.mul_sum,
        Finset.sum_smul]
    simp_rw [hdecomp]
    rw [Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_eq_zero fun k hk ↦ sum_rolloutProb_pastReward_smul_score_eq_zero (hnorm θ)
        stepReward hscore (Finset.mem_filter.mp hk).2, zero_add]
  rw [hstep, ← sub_zero (∑ π : (Fin (T + 1) → A), _),
    ← sum_rolloutProb_baseline_smul_score_eq_zero (hnorm θ) b hscore t, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [← sub_smul, mul_sub]

end StepwisePolicyGradientFDeriv

section Equation3Counterexample

/-- Concrete normalized two-step ($T = 1$, steps $\{0, 1\}$) binary softmax autoregressive policy
$p_\theta(a \mid h) = \frac{e^\theta}{e^\theta + 1}$ for `true` and $\frac{1}{e^\theta + 1}$ for
`false`. -/
noncomputable def twoStepSoftmaxProb (θ : ℝ) : (t : Fin 2) → (Fin t.val → Bool) → Bool → ℝ :=
  fun _ _ a ↦ if a then Real.exp θ / (Real.exp θ + 1) else 1 / (Real.exp θ + 1)

lemma twoStepSoftmaxProb_def (θ : ℝ) :
    twoStepSoftmaxProb θ =
      fun _ _ a ↦ if a then Real.exp θ / (Real.exp θ + 1) else 1 / (Real.exp θ + 1) := rfl

@[simp, grind =]
lemma twoStepSoftmaxProb_apply (θ : ℝ) (t : Fin 2) (h : Fin t.val → Bool) (a : Bool) :
    twoStepSoftmaxProb θ t h a =
      if a then Real.exp θ / (Real.exp θ + 1) else 1 / (Real.exp θ + 1) := rfl

/-- Step reward on two-step binary trajectories awarding $1$ when `true` is selected at step $t$
and $0$ when `false` is selected. -/
def twoStepReward : (t : Fin 2) → (Fin (t.val + 1) → Bool) → ℝ :=
  fun t inc ↦ if inc ⟨t.val, Nat.lt_succ_self t.val⟩ then 1 else 0

lemma twoStepReward_def :
    twoStepReward = fun t inc ↦ if inc ⟨t.val, Nat.lt_succ_self t.val⟩ then 1 else 0 := rfl

@[simp, grind =]
lemma twoStepReward_apply (t : Fin 2) (inc : Fin (t.val + 1) → Bool) :
    twoStepReward t inc = if inc ⟨t.val, Nat.lt_succ_self t.val⟩ then 1 else 0 := rfl

/-- Strict positivity of `Papers.arxiv_2303_13117.twoStepSoftmaxProb` for all $\theta \in
\mathbb{R}$. -/
theorem twoStepSoftmaxProb_pos (θ : ℝ) (t : Fin 2) (h : Fin t.val → Bool) (a : Bool) :
    0 < twoStepSoftmaxProb θ t h a := by
  cases a <;> dsimp only [twoStepSoftmaxProb_apply] <;> positivity

/-- Exact normalization of `Papers.arxiv_2303_13117.twoStepSoftmaxProb` over `Bool` at every step
and
prefix. -/
theorem sum_twoStepSoftmaxProb_eq_one (θ : ℝ) (t : Fin 2) (h : Fin t.val → Bool) :
    ∑ a : Bool, twoStepSoftmaxProb θ t h a = 1 := by
  rw [Fintype.sum_bool, twoStepSoftmaxProb_apply, twoStepSoftmaxProb_apply]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hden : Real.exp θ + 1 ≠ 0 := by positivity
  field_simp

private lemma totalTrajectoryReturn_twoStepReward (a b : Bool) :
    totalTrajectoryReturn twoStepReward ![a, b] = (if a then 1 else 0) + (if b then 1 else 0) := by
  rw [totalTrajectoryReturn_apply, Fin.sum_univ_two]; rfl

/-- Closed-form expected episode return $2 e^\theta / (e^\theta + 1)$ of the two-step softmax
policy under `Papers.arxiv_2303_13117.twoStepReward`. -/
theorem expectedReturn_twoStepSoftmaxProb (θ : ℝ) :
    expectedReturn (fun θ' ↦ rolloutProb (twoStepSoftmaxProb θ'))
      (totalTrajectoryReturn twoStepReward) θ =
      2 * (Real.exp θ / (Real.exp θ + 1)) := by
  rw [expectedReturn_apply,
    ← Fintype.sum_equiv (finTwoArrowEquiv Bool).symm _
      (fun π ↦ rolloutProb (twoStepSoftmaxProb θ) π * totalTrajectoryReturn twoStepReward π)
      (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Fintype.sum_bool, rolloutProb_apply, Fin.prod_univ_two,
    totalTrajectoryReturn_twoStepReward, twoStepSoftmaxProb_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, Bool.false_eq_true, ite_false]
  have hexp_sum : Real.exp θ / (Real.exp θ + 1) + 1 / (Real.exp θ + 1) = 1 := by
    have hden : Real.exp θ + 1 ≠ 0 := by positivity
    field_simp
  linear_combination 2 * (Real.exp θ / (Real.exp θ + 1)) * hexp_sum

/-- **Equation (3) uniform-step scaling discrepancy on a concrete two-step softmax rollout**:
at $T = 1$ (horizon $2$, steps $\{0, 1\}$) and $\theta = 0$, the exact policy gradient
`Papers.arxiv_2303_13117.stepwiseScoreSum` is nonzero, so for **every** causal state baseline `b`,
the
uniform-step expectation `Papers.arxiv_2303_13117.stepwiseUniformExpectation` strictly differs
from the exact
policy gradient. -/
theorem erratum_eq3_uniformStep_ne_exactGrad (b : (t : Fin 2) → (Fin t.val → Bool) → ℝ) :
    let dpStep : (t : Fin 2) → (Fin t.val → Bool) → Bool → (ℝ →L[ℝ] ℝ) :=
      fun _ _ a ↦ ContinuousLinearMap.toSpanSingleton ℝ (if a then (1 / 4 : ℝ) else (-1 / 4 : ℝ))
    let dLog : (t : Fin 2) → (Fin t.val → Bool) → Bool → (ℝ →L[ℝ] ℝ) :=
      fun t h a ↦ (twoStepSoftmaxProb 0 t h a)⁻¹ • dpStep t h a
    HasFDerivAt
      (expectedReturn (fun θ' ↦ rolloutProb (twoStepSoftmaxProb θ'))
        (totalTrajectoryReturn twoStepReward))
      (stepwiseScoreSum (twoStepSoftmaxProb 0) twoStepReward b dLog) 0 ∧
      stepwiseScoreSum (twoStepSoftmaxProb 0) twoStepReward b dLog ≠ 0 ∧
      stepwiseUniformExpectation (T := 1) (twoStepSoftmaxProb 0) twoStepReward b dLog ≠
        stepwiseScoreSum (twoStepSoftmaxProb 0) twoStepReward b dLog := by
  intro dpStep dLog
  have hexp0 : HasDerivAt Real.exp 1 0 := by simpa [Real.exp_zero] using Real.hasDerivAt_exp 0
  have hden0 : HasDerivAt (fun θ ↦ Real.exp θ + 1) 1 0 := hexp0.add_const 1
  have hne2 : Real.exp (0 : ℝ) + 1 ≠ 0 := by norm_num [Real.exp_zero]
  have htrue : HasDerivAt (fun θ ↦ Real.exp θ / (Real.exp θ + 1)) (1 / 4) 0 :=
    (hexp0.div hden0 hne2).congr_deriv (by norm_num [Real.exp_zero])
  have hfalse : HasDerivAt (fun θ ↦ 1 / (Real.exp θ + 1)) (-1 / 4) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hden0 hne2).congr_deriv (by norm_num [Real.exp_zero])
  have hdiff : ∀ t h a, HasFDerivAt (fun θ' ↦ twoStepSoftmaxProb θ' t h a) (dpStep t h a) 0 := by
    intro t h a; cases a
    · exact hfalse.hasFDerivAt
    · exact htrue.hasFDerivAt
  have hexact := hasFDerivAt_expectedReturn_eq_stepwiseSum (T := 1) twoStepReward b hdiff
    (twoStepSoftmaxProb_pos 0) sum_twoStepSoftmaxProb_eq_one
  have hdirect : HasDerivAt
      (expectedReturn (fun θ' ↦ rolloutProb (twoStepSoftmaxProb θ'))
        (totalTrajectoryReturn twoStepReward)) (1 / 2) 0 :=
    ((htrue.const_mul 2).congr_deriv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ expectedReturn_twoStepSoftmaxProb θ)
  have heq : stepwiseScoreSum (twoStepSoftmaxProb 0) twoStepReward b dLog =
      ContinuousLinearMap.toSpanSingleton ℝ (1 / 2) := hexact.unique hdirect.hasFDerivAt
  have hsum_ne : stepwiseScoreSum (twoStepSoftmaxProb 0) twoStepReward b dLog ≠ 0 := by
    intro h0
    have heval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (h0.symm.trans heq)
    simp at heval
  refine ⟨hexact, hsum_ne, fun hunif ↦ ?_⟩
  have hcol := smul_stepwiseUniformExpectation_eq_stepwiseScoreSum (T := 1)
    (twoStepSoftmaxProb 0) twoStepReward b dLog
  rw [hunif] at hcol
  have heval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hcol
  rw [heq] at heval
  simp only [smul_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at heval
  norm_num at heval

end Equation3Counterexample

/-! ### 5. A2C Temporal-Difference Advantage and Schulman PPO Clipped Surrogate -/

section TdAdvantage

/-- One-step temporal-difference advantage $\delta_t = r_t + \gamma V(s_{t+1}) - V(s_t)$
(Section 4.2). -/
def tdAdvantage (γ r vCur vNext : ℝ) : ℝ := r + γ * vNext - vCur

lemma tdAdvantage_def (γ r vCur : ℝ) :
    tdAdvantage γ r vCur = fun vNext ↦ r + γ * vNext - vCur := rfl

@[simp, grind =]
lemma tdAdvantage_apply (γ r vCur vNext : ℝ) :
    tdAdvantage γ r vCur vNext = r + γ * vNext - vCur := rfl

private lemma sum_succ_sub_castSucc {n : ℕ} (V : Fin (n + 1) → ℝ) :
    ∑ t : Fin n, (V t.succ - V t.castSucc) = V (Fin.last n) - V 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (n + 1) ↦ V k.castSucc)
    have hcast : (∑ i : Fin n, (V i.castSucc.succ - V i.castSucc.castSucc)) =
        ∑ i : Fin n, (V i.succ.castSucc - V i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcast, hprev, Fin.castSucc_zero, Fin.succ_last]; ring

/-- Multi-step undiscounted ($\gamma = 1$) telescoping identity for
`Papers.arxiv_2303_13117.tdAdvantage`:
$\sum_{t=0}^T (r_t + V_{t+1} - V_t) = (\sum_{t=0}^T r_t) + V_{T+1} - V_0$. -/
theorem sum_tdAdvantage_one {T : ℕ} (r : Fin (T + 1) → ℝ) (V : Fin (T + 2) → ℝ) :
    ∑ t : Fin (T + 1), tdAdvantage 1 (r t) (V t.castSucc) (V t.succ) =
      (∑ t : Fin (T + 1), r t) + V (Fin.last (T + 1)) - V 0 := by
  have hsplit : (∑ t : Fin (T + 1), tdAdvantage 1 (r t) (V t.castSucc) (V t.succ)) =
      (∑ t : Fin (T + 1), r t) + ∑ t : Fin (T + 1), (V t.succ - V t.castSucc) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [tdAdvantage_apply]; ring
  rw [hsplit, sum_succ_sub_castSucc V, add_sub_assoc]

/-- When terminal value vanishes ($V_{T+1} = 0$), the undiscounted TD sum equals
$(\sum_{t=0}^T r_t) - V_0$. -/
theorem sum_tdAdvantage_one_of_last_eq_zero {T : ℕ} (r : Fin (T + 1) → ℝ) (V : Fin (T + 2) → ℝ)
    (hlast : V (Fin.last (T + 1)) = 0) :
    ∑ t : Fin (T + 1), tdAdvantage 1 (r t) (V t.castSucc) (V t.succ) =
      (∑ t : Fin (T + 1), r t) - V 0 := by
  rw [sum_tdAdvantage_one, hlast, add_zero]

end TdAdvantage

section PpoClippedSurrogate

/-- Clipped probability ratio $\mathrm{clip}(r, 1 - \varepsilon, 1 + \varepsilon) =
\max(1 - \varepsilon, \min(1 + \varepsilon, r))$ in PPO (Section 4.2). -/
noncomputable def ppoClipRatio (ε r : ℝ) : ℝ := max (1 - ε) (min (1 + ε) r)

lemma ppoClipRatio_def (ε r : ℝ) : ppoClipRatio ε r = max (1 - ε) (min (1 + ε) r) := rfl

@[simp, grind =]
lemma ppoClipRatio_zero (r : ℝ) : ppoClipRatio 0 r = 1 := by
  rw [ppoClipRatio_def, sub_zero, add_zero, max_eq_left (min_le_left 1 r)]

/-- Order-independence of clamping to $[1 - \varepsilon, 1 + \varepsilon]$ for
$\varepsilon \ge 0$. -/
theorem ppoClipRatio_eq_min_max {ε r : ℝ} (hε : 0 ≤ ε) :
    ppoClipRatio ε r = min (1 + ε) (max (1 - ε) r) := by
  rw [ppoClipRatio_def]
  rcases le_total r (1 - ε) with hr | hr
  · rw [min_eq_right (by linarith), max_eq_left hr, min_eq_right (by linarith)]
  · rcases le_total r (1 + ε) with hr2 | hr2
    · rw [min_eq_right hr2, max_eq_right hr, min_eq_right hr2]
    · rw [min_eq_left hr2, max_eq_right (by linarith), max_eq_right hr, min_eq_left hr2]

/-- For $\varepsilon \ge 0$, `Papers.arxiv_2303_13117.ppoClipRatio` lies in
$[1 - \varepsilon, 1 + \varepsilon]$. -/
theorem ppoClipRatio_mem_Icc {ε r : ℝ} (hε : 0 ≤ ε) :
    ppoClipRatio ε r ∈ Set.Icc (1 - ε) (1 + ε) := by
  rw [ppoClipRatio_def]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Inside $[1 - \varepsilon, 1 + \varepsilon]$, `Papers.arxiv_2303_13117.ppoClipRatio` is the
identity. -/
theorem ppoClipRatio_eq_of_mem_Icc {ε r : ℝ} (hr : r ∈ Set.Icc (1 - ε) (1 + ε)) :
    ppoClipRatio ε r = r := by
  rw [ppoClipRatio_def, min_eq_right hr.2, max_eq_right hr.1]

/-- Schulman PPO single-step clipped surrogate objective
$L^{\mathrm{CLIP}}(\varepsilon, r, A) = \min(r A, \mathrm{clip}(r, 1 - \varepsilon, 1 + \varepsilon)
A)$ (Section 4.2). -/
noncomputable def ppoClippedTerm (ε r A : ℝ) : ℝ := min (r * A) (ppoClipRatio ε r * A)

lemma ppoClippedTerm_def (ε r A : ℝ) :
    ppoClippedTerm ε r A = min (r * A) (ppoClipRatio ε r * A) := rfl

@[simp, grind =]
lemma ppoClippedTerm_zero_right (ε r : ℝ) : ppoClippedTerm ε r 0 = 0 := by
  simp [ppoClippedTerm_def]

/-- **PPO pessimistic lower bound**: `Papers.arxiv_2303_13117.ppoClippedTerm` never exceeds the
unclipped
surrogate $r A$. -/
theorem ppoClippedTerm_le_mul (ε r A : ℝ) : ppoClippedTerm ε r A ≤ r * A := min_le_left _ _

/-- At the reference policy ($r = 1$) with $\varepsilon \ge 0$,
`Papers.arxiv_2303_13117.ppoClippedTerm`
equals $A$. -/
theorem ppoClippedTerm_one {ε : ℝ} (hε : 0 ≤ ε) (A : ℝ) : ppoClippedTerm ε 1 A = A := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 - ε) (1 + ε) := ⟨by linarith, by linarith⟩
  rw [ppoClippedTerm_def, ppoClipRatio_eq_of_mem_Icc h1, one_mul, min_self]

/-- Inside $[1 - \varepsilon, 1 + \varepsilon]$, clipping is inactive and
`Papers.arxiv_2303_13117.ppoClippedTerm` equals $r A$. -/
theorem ppoClippedTerm_eq_mul_of_mem_Icc {ε r : ℝ} (hr : r ∈ Set.Icc (1 - ε) (1 + ε)) (A : ℝ) :
    ppoClippedTerm ε r A = r * A := by
  rw [ppoClippedTerm_def, ppoClipRatio_eq_of_mem_Icc hr, min_self]

/-- Upper-saturation regime: for $\varepsilon \ge 0$, $A \ge 0$, and $r \ge 1 + \varepsilon$,
`Papers.arxiv_2303_13117.ppoClippedTerm` saturates at $(1 + \varepsilon) A$. -/
theorem ppoClippedTerm_of_nonneg_of_ge {ε r A : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A) (hr : 1 + ε ≤ r) :
    ppoClippedTerm ε r A = (1 + ε) * A := by
  have hclip : ppoClipRatio ε r = 1 + ε := by
    rw [ppoClipRatio_def, min_eq_left hr, max_eq_right (by linarith)]
  rw [ppoClippedTerm_def, hclip, min_eq_right (mul_le_mul_of_nonneg_right hr hA)]

/-- Lower-saturation regime: for $A \le 0$ and $r \le 1 - \varepsilon$,
`Papers.arxiv_2303_13117.ppoClippedTerm` saturates at $(1 - \varepsilon) A$. -/
theorem ppoClippedTerm_of_nonpos_of_le {ε r A : ℝ} (hA : A ≤ 0) (hr : r ≤ 1 - ε) :
    ppoClippedTerm ε r A = (1 - ε) * A := by
  have hclip : ppoClipRatio ε r = 1 - ε := by
    rw [ppoClipRatio_def, max_eq_left ((min_le_right (1 + ε) r).trans hr)]
  rw [ppoClippedTerm_def, hclip, min_eq_right (mul_le_mul_of_nonpos_right hr hA)]

/-- One-sided PPO simplification for $A \ge 0$ and $\varepsilon \ge 0$:
$L^{\mathrm{CLIP}}(\varepsilon, r, A) = \min(r A, (1 + \varepsilon) A)$. -/
theorem ppoClippedTerm_eq_min_one_add_of_nonneg {ε r A : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A) :
    ppoClippedTerm ε r A = min (r * A) ((1 + ε) * A) := by
  rcases le_total (1 + ε) r with hr | hr
  · rw [ppoClippedTerm_of_nonneg_of_ge hε hA hr,
      min_eq_right (mul_le_mul_of_nonneg_right hr hA)]
  · have hge : r ≤ ppoClipRatio ε r := by
      rw [ppoClipRatio_eq_min_max hε, min_eq_right (max_le (by linarith) hr)]
      exact le_max_right _ _
    rw [ppoClippedTerm_def, min_eq_left (mul_le_mul_of_nonneg_right hge hA),
      min_eq_left (mul_le_mul_of_nonneg_right hr hA)]

/-- One-sided PPO simplification for $A \le 0$:
$L^{\mathrm{CLIP}}(\varepsilon, r, A) = \min(r A, (1 - \varepsilon) A)$. -/
theorem ppoClippedTerm_eq_min_one_sub_of_nonpos {ε r A : ℝ} (hA : A ≤ 0) :
    ppoClippedTerm ε r A = min (r * A) ((1 - ε) * A) := by
  rcases le_total r (1 - ε) with hr | hr
  · rw [ppoClippedTerm_of_nonpos_of_le hA hr,
      min_eq_right (mul_le_mul_of_nonpos_right hr hA)]
  · have hclip_le : ppoClipRatio ε r ≤ r := by
      rw [ppoClipRatio_def]; exact max_le hr (min_le_right _ _)
    rw [ppoClippedTerm_def, min_eq_left (mul_le_mul_of_nonpos_right hclip_le hA),
      min_eq_left (mul_le_mul_of_nonpos_right hr hA)]

end PpoClippedSurrogate

end Papers.arxiv_2303_13117
