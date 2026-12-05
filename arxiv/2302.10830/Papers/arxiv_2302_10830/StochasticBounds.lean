module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negash Medhin, Andrew Papanicolaou, Marwen
   Zrida, "Partial-Information Q-Learning for General Two-Player Stochastic Games",
   arXiv:2302.10830 (v1), https://arxiv.org/abs/2302.10830. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Group.ZeroAtInfty
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2302_10830.PartialInfoNash
public import Papers.arxiv_2302_10830.TrajectoryLaw

import Mathlib.Analysis.PSeries
import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Sound Convergence Bounds and Subsequence Compactness (`arXiv:2302.10830v1`, Section 3.3)

This module formalizes all sound quantitative bounds, compactness statements, auxiliary
martingale-difference noise estimates, stationary-policy tracking, and Bellman residual estimates
from Section 3.3 (lines 368–473) of Negash Medhin, Andrew Papanicolaou, and Marwen Zrida,
*"Partial-Information Q-Learning for General Two-Player Stochastic Games"*, `arXiv:2302.10830v1`:

1. **Uniform boundedness, square-summable increments, and subsequence compactness**:
   supremum-norm bound $\|\overline{Q}_t^i\| \le C(\|\overline{Q}_0^i\|, M)$, step-difference and
   squared-increment bounds, square-summability and asymptotic step decay, closed-graph upper
   hemicontinuity of $\mathcal{M}^i(\overline{Q})$, compactness of the row-stochastic policy
   simplex, conditional policy subsequence convergence, and unconditional joint subsequence
   convergence.
2. **Auxiliary Bellman recursion, martingale-difference noise bounds, and stationary-limit
   tracking** (`\eqref{eq:fixed_point_t}`):
   the literal $\max_{\pi \in \mathcal{P}(A)}$ marginal Bellman operator
   `sgMaxMarginalBellmanOp` and auxiliary sequence `sgMaxAuxFixedPointSeq`, uniform bounds on
   both $\widetilde{Q}_t^i$ and $\widetilde{Q}_t^{\max}$, conditional expectation contraction and
   conditional second-moment bounds for $w_{t+1}$, and stationary-limit tracking when policies
   converge.
3. **Quantitative Bellman residual bounds and standing-hypothesis non-vacuity**
   (`\eqref{eq:proofCalc}`, lines 453–469):
   sharp $|S|$-free triangle-inequality residual bounds relating
   $\|Q_\infty - \mathcal{T}_{\pi_\infty, \pi_\infty^{\mathrm{opp}}}(Q_\infty)\|$ and
   $\|Q_\infty - \mathcal{T}^{\max}_{\pi_\infty^{\mathrm{opp}}}(Q_\infty)\|$ to iterate and
   policy approximation errors, together with a multi-state, multi-action
   `IsPartialInfoGameProcess` non-vacuity witness.

The formal refutations of the full-sequence and auxiliary-tracking claims of Lemma 3.1, Lemma 3.2,
and Theorem 3.1 under `IsPartialInfoGameProcess` live in
`Papers.arxiv_2302_10830.Counterexamples`.

## Main declarations

* `Papers.arxiv_2302_10830.sgQBoundConst`,
  `Papers.arxiv_2302_10830.norm_sgPartialInfoQSeq_le`,
  `Papers.arxiv_2302_10830.norm_sgPartialInfoQSeq_succ_sub_le`,
  `Papers.arxiv_2302_10830.sq_norm_sgPartialInfoQSeq_succ_sub_le`,
  `Papers.arxiv_2302_10830.summable_sq_norm_sgPartialInfoQSeq_succ_sub`,
  `Papers.arxiv_2302_10830.tendsto_norm_sgPartialInfoQSeq_succ_sub_zero`.
* `Papers.arxiv_2302_10830.isCompact_setOf_isProbDist`,
  `Papers.arxiv_2302_10830.isCompact_setOf_isStochasticMatrix`,
  `Papers.arxiv_2302_10830.mem_sgTableOptimalMixedStrategies_of_tendsto`,
  `Papers.arxiv_2302_10830.exists_subseq_tendsto_sgTableOptimalMixedStrategies`,
  `Papers.arxiv_2302_10830.exists_joint_subseq_tendsto_sgPartialInfoQSeq`,
  `Papers.arxiv_2302_10830.exists_simultaneous_subseq_tendsto_sgTableOptimalMixedStrategies`,
  `Papers.arxiv_2302_10830.IsPartialInfoGameProcess.ae_bounded_summable_sq_and_joint_subseq`.
* `Papers.arxiv_2302_10830.sgMaxMarginalBellmanOp`,
  `Papers.arxiv_2302_10830.sgMaxAuxFixedPointSeq`,
  `Papers.arxiv_2302_10830.norm_sgAuxFixedPointSeq_le`,
  `Papers.arxiv_2302_10830.norm_sgMaxAuxFixedPointSeq_le`,
  `Papers.arxiv_2302_10830.sgAuxNoise`,
  `Papers.arxiv_2302_10830.sgAuxNoise_target_eq_max`,
  `Papers.arxiv_2302_10830.sgAuxNoiseCondExp`,
  `Papers.arxiv_2302_10830.sgAuxNoiseCondExp_eq`,
  `Papers.arxiv_2302_10830.abs_sgAuxNoiseCondExp_le`,
  `Papers.arxiv_2302_10830.abs_sgMaxAuxNoiseCondExp_le`,
  `Papers.arxiv_2302_10830.sq_sgAuxNoise_add_le`,
  `Papers.arxiv_2302_10830.tendsto_sgAuxFixedPointSeq_of_policy_tendsto`,
  `Papers.arxiv_2302_10830.abs_sub_sgMarginalBellmanOp_le_proofCalc`,
  `Papers.arxiv_2302_10830.abs_sub_sgMaxMarginalBellmanOp_le_proofCalc`,
  `Papers.arxiv_2302_10830.exists_multiState_partial_info_qLearning_witness`.

## Source correspondence

* `main.tex` (`arXiv:2302.10830v1`):
  * `\label{lemma:partial_info_convergence1}` (Lemma 3.1, lines 371–397, sound bounds &
    subsequence compactness):
    `Papers.arxiv_2302_10830.sgQBoundConst`,
    `Papers.arxiv_2302_10830.norm_sgPartialInfoQSeq_le`,
    `Papers.arxiv_2302_10830.norm_sgPartialInfoQSeq_succ_sub_le`,
    `Papers.arxiv_2302_10830.sq_norm_sgPartialInfoQSeq_succ_sub_le`,
    `Papers.arxiv_2302_10830.summable_sq_norm_sgPartialInfoQSeq_succ_sub`,
    `Papers.arxiv_2302_10830.tendsto_norm_sgPartialInfoQSeq_succ_sub_zero`,
    `Papers.arxiv_2302_10830.mem_sgTableOptimalMixedStrategies_of_tendsto`,
    `Papers.arxiv_2302_10830.exists_subseq_tendsto_sgTableOptimalMixedStrategies`,
    `Papers.arxiv_2302_10830.exists_joint_subseq_tendsto_sgPartialInfoQSeq`,
    `Papers.arxiv_2302_10830.exists_simultaneous_subseq_tendsto_sgTableOptimalMixedStrategies`,
    `Papers.arxiv_2302_10830.IsPartialInfoGameProcess.ae_bounded_summable_sq_and_joint_subseq`.
  * `\eqref{eq:fixed_point_t}` (lines 403–411 and 441):
    `Papers.arxiv_2302_10830.sgMaxMarginalBellmanOp`,
    `Papers.arxiv_2302_10830.sgMaxAuxFixedPointSeq`,
    `Papers.arxiv_2302_10830.norm_sgAuxFixedPointSeq_le`,
    `Papers.arxiv_2302_10830.norm_sgMaxAuxFixedPointSeq_le`,
    `Papers.arxiv_2302_10830.tendsto_sgAuxFixedPointSeq_of_policy_tendsto`.
  * `\label{lemma:partial_info_convergence2}` (Lemma 3.2, lines 415–442, sound estimates):
    `Papers.arxiv_2302_10830.sgAuxNoise`,
    `Papers.arxiv_2302_10830.sgAuxNoise_target_eq_max`,
    `Papers.arxiv_2302_10830.sgAuxNoiseCondExp`,
    `Papers.arxiv_2302_10830.sgAuxNoiseCondExp_eq`,
    `Papers.arxiv_2302_10830.abs_sgAuxNoiseCondExp_le`,
    `Papers.arxiv_2302_10830.abs_sgMaxAuxNoiseCondExp_le`,
    `Papers.arxiv_2302_10830.sq_sgAuxNoise_add_le`.
  * `\eqref{eq:proofCalc}` (lines 453–471, quantitative Bellman residual bounds):
    `Papers.arxiv_2302_10830.abs_sub_sgMarginalBellmanOp_le_proofCalc`,
    `Papers.arxiv_2302_10830.abs_sub_sgMaxMarginalBellmanOp_le_proofCalc`.
  * Standing `IsPartialInfoGameProcess` non-vacuity:
    `Papers.arxiv_2302_10830.exists_multiState_partial_info_qLearning_witness`.

## Formalization Notes

See `Papers/arxiv_2302_10830/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
and `Papers/arxiv_2302_10830/Counterexamples.lean` for the formal counterexamples concerning the
full-sequence and auxiliary-tracking claims of Lemma 3.1, Lemma 3.2, and Theorem 3.1, as well as
the omitted opponent-action cardinality factor $|B|$ (and $|A|$ in the policy-evaluated variant,
with no $|S|$ dependence) in `\eqref{eq:proofCalc}`. In `\eqref{eq:fixed_point_t}`,
`sgMaxMarginalBellmanOp` and `sgMaxAuxFixedPointSeq` formalize the literal
$\max_{\pi \in \mathcal{P}(A)}$ auxiliary operator and recursion with uniform bound
`norm_sgMaxAuxFixedPointSeq_le` and residual estimate `abs_sub_sgMaxMarginalBellmanOp_le_proofCalc`.
-/

public section

namespace Papers.arxiv_2302_10830

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped Matrix.Norms.Elementwise

variable {S A₁ A₂ A B : Type*}

/-! ### 1. Supremum norm bounds, square-summable increments, and subsequence compactness -/

/-- Pointwise evaluation bound $|Q(s, a)| \le \|Q\|$ for the supremum norm on $Q$-tables. -/
lemma abs_apply_le_norm_table [Fintype S] [Fintype A] (Q : S → A → ℝ) (s : S) (a : A) :
    |Q s a| ≤ ‖Q‖ :=
  ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (Q s) a)).trans (norm_le_pi_norm Q s)

/-- Supremum norm characterization $\|Q\| \le C \iff \forall s, a,\ |Q(s, a)| \le C$ for
$C \ge 0$. -/
lemma norm_table_le_iff [Fintype S] [Fintype A] {Q : S → A → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    ‖Q‖ ≤ C ↔ ∀ s a, |Q s a| ≤ C := by
  rw [pi_norm_le_iff_of_nonneg hC]
  refine forall_congr' fun s ↦ ?_
  rw [pi_norm_le_iff_of_nonneg hC]
  exact forall_congr' fun a ↦ by rw [Real.norm_eq_abs]

/-- Uniform bounding constant $C(\|Q_0\|, M) = \max(\|Q_0\|, M / (1 - \gamma))$ for
partial-information $Q$-learning iterates. -/
noncomputable def sgQBoundConst [Fintype S] [Fintype A]
    (Q₀ : S → A → ℝ) (M γ : ℝ) : ℝ :=
  max ‖Q₀‖ (M / (1 - γ))

@[simp]
lemma sgQBoundConst_apply [Fintype S] [Fintype A] (Q₀ : S → A → ℝ) (M γ : ℝ) :
    sgQBoundConst Q₀ M γ = max ‖Q₀‖ (M / (1 - γ)) := by
  rw [sgQBoundConst]

/-- Nonnegativity of `sgQBoundConst`. -/
lemma sgQBoundConst_nonneg [Fintype S] [Fintype A] (Q₀ : S → A → ℝ) (M γ : ℝ) :
    0 ≤ sgQBoundConst Q₀ M γ := by
  rw [sgQBoundConst_apply]
  exact (norm_nonneg Q₀).trans (le_max_left _ _)

/-- The initial table norm is bounded by `sgQBoundConst`. -/
lemma norm_init_le_sgQBoundConst [Fintype S] [Fintype A] (Q₀ : S → A → ℝ) (M γ : ℝ) :
    ‖Q₀‖ ≤ sgQBoundConst Q₀ M γ := by
  rw [sgQBoundConst_apply]
  exact le_max_left _ _

/-- The discounted reward bound $M / (1 - \gamma)$ is bounded by `sgQBoundConst`. -/
lemma div_le_sgQBoundConst [Fintype S] [Fintype A] (Q₀ : S → A → ℝ) (M γ : ℝ) :
    M / (1 - γ) ≤ sgQBoundConst Q₀ M γ := by
  rw [sgQBoundConst_apply]
  exact le_max_right _ _

/-- Invariance inequality $M + \gamma C(\|Q_0\|, M) \le C(\|Q_0\|, M)$ for $\gamma < 1$. -/
lemma add_mul_sgQBoundConst_le [Fintype S] [Fintype A]
    (Q₀ : S → A → ℝ) (M : ℝ) {γ : ℝ} (hγ₁ : γ < 1) :
    M + γ * sgQBoundConst Q₀ M γ ≤ sgQBoundConst Q₀ M γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hM := (div_le_iff₀ h1γ).mp (div_le_sgQBoundConst Q₀ M γ)
  linarith

/-- Uniform supremum-norm bound for partial-information $Q$-learning iterates: if
$|r(s, a, b)| \le M$, $\gamma \in [0, 1)$, $\alpha_t(s, a) \in [0, 1]$, and $\pi_t$ is
row-stochastic for every $t \in \mathbb{N}$, then
$\|\overline{Q}_t\| \le C(\|Q_0\|, M) = \max(\|Q_0\|, M / (1 - \gamma))$ for all
$t \in \mathbb{N}$. -/
theorem norm_sgPartialInfoQSeq_le [Fintype S] [Fintype A]
    {r : S → A → B → ℝ} {M : ℝ} (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {α_seq : ℕ → S → A → ℝ} (hα₀ : ∀ t s a, 0 ≤ α_seq t s a) (hα₁ : ∀ t s a, α_seq t s a ≤ 1)
    (s_traj : ℕ → S) (b_traj : ℕ → B)
    {π_seq : ℕ → Matrix S A ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    (Q₀ : S → A → ℝ) (t : ℕ) :
    ‖sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t‖ ≤ sgQBoundConst Q₀ M γ := by
  induction t with
  | zero => exact norm_init_le_sgQBoundConst Q₀ M γ
  | succ t ih =>
    let C := sgQBoundConst Q₀ M γ
    rw [norm_table_le_iff (sgQBoundConst_nonneg Q₀ M γ)]
    intro s a
    rw [sgPartialInfoQSeq_succ, sgPartialInfoQUpdate_apply]
    let Q_t := sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t
    have hQt : |Q_t s a| ≤ C := (abs_apply_le_norm_table Q_t s a).trans ih
    have hmv : |sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1)))| ≤ C :=
      (abs_sgMarginalValue_le_norm ((hπ t).isProbDist _) _).trans
        ((norm_le_pi_norm Q_t _).trans ih)
    have htarget : |r s a (b_traj t) + γ *
        sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1)))| ≤ C := by
      calc
        |r s a (b_traj t) + γ *
            sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1)))|
          ≤ |r s a (b_traj t)| + |γ *
              sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1)))| :=
          abs_add_le _ _
        _ ≤ M + γ * C := by
          rw [abs_mul, abs_of_nonneg hγ₀]
          exact add_le_add (hr s a (b_traj t)) (mul_le_mul_of_nonneg_left hmv hγ₀)
        _ ≤ C := add_mul_sgQBoundConst_le Q₀ M hγ₁
    have h1α : 0 ≤ 1 - α_seq t s a := sub_nonneg.mpr (hα₁ t s a)
    have hα : 0 ≤ α_seq t s a := hα₀ t s a
    calc
      |(1 - α_seq t s a) * Q_t s a +
          α_seq t s a * (r s a (b_traj t) +
            γ * sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1))))|
        ≤ |(1 - α_seq t s a) * Q_t s a| +
            |α_seq t s a * (r s a (b_traj t) +
              γ * sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1))))| :=
        abs_add_le _ _
      _ = (1 - α_seq t s a) * |Q_t s a| +
            α_seq t s a * |r s a (b_traj t) +
              γ * sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1)))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg hα]
      _ ≤ (1 - α_seq t s a) * C + α_seq t s a * C :=
        add_le_add (mul_le_mul_of_nonneg_left hQt h1α) (mul_le_mul_of_nonneg_left htarget hα)
      _ = C := by ring

/-- Supremum-norm step-difference bound for partial-information $Q$-learning iterates:
$\|\overline{Q}_{t+1} - \overline{Q}_t\| \le c_t (M + (1 + \gamma) C(\|Q_0\|, M))$ whenever
$\alpha_t(s, a) \le c_t$. -/
theorem norm_sgPartialInfoQSeq_succ_sub_le [Fintype S] [Fintype A]
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {α_seq : ℕ → S → A → ℝ} (hα₀ : ∀ t s a, 0 ≤ α_seq t s a)
    (hα₁ : ∀ t s a, α_seq t s a ≤ 1) (hαc : ∀ t s a, α_seq t s a ≤ c t)
    (s_traj : ℕ → S) (b_traj : ℕ → B)
    {π_seq : ℕ → Matrix S A ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    (Q₀ : S → A → ℝ) (t : ℕ) :
    ‖sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ (t + 1) -
      sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t‖ ≤
      c t * (M + (1 + γ) * sgQBoundConst Q₀ M γ) := by
  let C := sgQBoundConst Q₀ M γ
  have hC₀ : 0 ≤ C := sgQBoundConst_nonneg Q₀ M γ
  have hbound_nonneg : 0 ≤ c t * (M + (1 + γ) * C) :=
    mul_nonneg (hc t) (add_nonneg hM (mul_nonneg (by linarith) hC₀))
  rw [norm_table_le_iff hbound_nonneg]
  intro s a
  let Q_t := sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t
  have hnorm_t : ‖Q_t‖ ≤ C :=
    norm_sgPartialInfoQSeq_le hr hγ₀ hγ₁ hα₀ hα₁ s_traj b_traj hπ Q₀ t
  have hQt : |Q_t s a| ≤ C := (abs_apply_le_norm_table Q_t s a).trans hnorm_t
  have hmv : |sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1)))| ≤ C :=
    (abs_sgMarginalValue_le_norm ((hπ t).isProbDist _) _).trans
      ((norm_le_pi_norm Q_t _).trans hnorm_t)
  have hdiff :
      (sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ (t + 1) - Q_t) s a =
        α_seq t s a * (r s a (b_traj t) +
          γ * sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1))) - Q_t s a) := by
    simp only [Pi.sub_apply, sgPartialInfoQSeq_succ, sgPartialInfoQUpdate_apply]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (hα₀ t s a)]
  have hinner :
      |r s a (b_traj t) +
          γ * sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1))) - Q_t s a| ≤
        M + (1 + γ) * C := by
    calc
      |r s a (b_traj t) +
          γ * sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1))) - Q_t s a|
        ≤ |r s a (b_traj t) +
            γ * sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1)))| + |Q_t s a| :=
        abs_sub _ _
      _ ≤ (|r s a (b_traj t)| +
            |γ * sgMarginalValue (π_seq t (s_traj (t + 1))) (Q_t (s_traj (t + 1)))|) +
            |Q_t s a| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (M + γ * C) + C := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add
          (add_le_add (hr s a (b_traj t)) (mul_le_mul_of_nonneg_left hmv hγ₀)) hQt
      _ = M + (1 + γ) * C := by ring
  exact mul_le_mul (hαc t s a) hinner (abs_nonneg _) (hc t)

/-- Squared supremum-norm step-difference bound for partial-information $Q$-learning iterates:
$\|\overline{Q}_{t+1} - \overline{Q}_t\|^2 \le 3 c_t^2 (2 C(\|Q_0\|, M)^2 + M^2)$. -/
theorem sq_norm_sgPartialInfoQSeq_succ_sub_le [Fintype S] [Fintype A]
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {α_seq : ℕ → S → A → ℝ} (hα₀ : ∀ t s a, 0 ≤ α_seq t s a)
    (hα₁ : ∀ t s a, α_seq t s a ≤ 1) (hαc : ∀ t s a, α_seq t s a ≤ c t)
    (s_traj : ℕ → S) (b_traj : ℕ → B)
    {π_seq : ℕ → Matrix S A ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    (Q₀ : S → A → ℝ) (t : ℕ) :
    ‖sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ (t + 1) -
      sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t‖ ^ 2 ≤
      3 * c t ^ 2 * (2 * sgQBoundConst Q₀ M γ ^ 2 + M ^ 2) := by
  let C := sgQBoundConst Q₀ M γ
  have hC₀ : 0 ≤ C := sgQBoundConst_nonneg Q₀ M γ
  have hstep := norm_sgPartialInfoQSeq_succ_sub_le hM hr hγ₀ hγ₁ hc hα₀ hα₁ hαc
    s_traj b_traj hπ Q₀ t
  have h1 : c t * (M + (1 + γ) * C) ≤ c t * (M + 2 * C) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (hc t)
  have h2 := hstep.trans h1
  have hsq : (c t * (M + 2 * C)) ^ 2 ≤ 3 * c t ^ 2 * (2 * C ^ 2 + M ^ 2) := by
    have hcs : 0 ≤ c t ^ 2 * ((M - C) ^ 2 + (M - C) ^ 2 + 0) := by positivity
    nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans hsq

/-- When the step-size upper bounds satisfy $\sum_{t=0}^\infty c_t^2 < \infty$, the squared
supremum-norm increments of partial-information $Q$-learning iterates are summable:
$\sum_{t=0}^\infty \|\overline{Q}_{t+1} - \overline{Q}_t\|^2 < \infty$. -/
theorem summable_sq_norm_sgPartialInfoQSeq_succ_sub [Fintype S] [Fintype A]
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (hc_sq : Summable (fun t ↦ c t ^ 2))
    {α_seq : ℕ → S → A → ℝ} (hα₀ : ∀ t s a, 0 ≤ α_seq t s a)
    (hα₁ : ∀ t s a, α_seq t s a ≤ 1) (hαc : ∀ t s a, α_seq t s a ≤ c t)
    (s_traj : ℕ → S) (b_traj : ℕ → B)
    {π_seq : ℕ → Matrix S A ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    (Q₀ : S → A → ℝ) :
    Summable (fun t ↦
      ‖sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ (t + 1) -
        sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t‖ ^ 2) := by
  let K := 3 * (2 * sgQBoundConst Q₀ M γ ^ 2 + M ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) (hc_sq.mul_left K)
  have h := sq_norm_sgPartialInfoQSeq_succ_sub_le hM hr hγ₀ hγ₁ hc hα₀ hα₁ hαc
    s_traj b_traj hπ Q₀ t
  linarith

/-- When $\sum_{t=0}^\infty c_t^2 < \infty$, the supremum-norm step differences of
partial-information $Q$-learning iterates converge to zero:
$\lim_{t \to \infty} \|\overline{Q}_{t+1} - \overline{Q}_t\| = 0$. -/
theorem tendsto_norm_sgPartialInfoQSeq_succ_sub_zero [Fintype S] [Fintype A]
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (hc_sq : Summable (fun t ↦ c t ^ 2))
    {α_seq : ℕ → S → A → ℝ} (hα₀ : ∀ t s a, 0 ≤ α_seq t s a)
    (hα₁ : ∀ t s a, α_seq t s a ≤ 1) (hαc : ∀ t s a, α_seq t s a ≤ c t)
    (s_traj : ℕ → S) (b_traj : ℕ → B)
    {π_seq : ℕ → Matrix S A ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    (Q₀ : S → A → ℝ) :
    Tendsto (fun t ↦
      ‖sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ (t + 1) -
        sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t‖) atTop (nhds 0) := by
  have hsum := summable_sq_norm_sgPartialInfoQSeq_succ_sub hM hr hγ₀ hγ₁ hc hc_sq
    hα₀ hα₁ hαc s_traj b_traj hπ Q₀
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

/-- Continuity of `sgMarginalValue` on `(A → ℝ) × (A → ℝ)`. -/
theorem continuous_sgMarginalValue [Fintype A] :
    Continuous (fun pq : (A → ℝ) × (A → ℝ) ↦ sgMarginalValue pq.1 pq.2) := by
  simp_rw [sgMarginalValue_apply]
  fun_prop

/-- Closedness of `{p : A → ℝ | IsProbDist p}`. -/
theorem isClosed_setOf_isProbDist [Fintype A] :
    IsClosed {p : A → ℝ | IsProbDist p} := by
  have hEq : {p : A → ℝ | IsProbDist p} =
      (⋂ a : A, {p : A → ℝ | 0 ≤ p a}) ∩ {p : A → ℝ | ∑ a : A, p a = 1} := by
    ext p; simp [isProbDist_iff]
  rw [hEq]
  refine IsClosed.inter
    (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)) ?_
  exact isClosed_eq (by fun_prop) continuous_const

/-- Compactness of the probability simplex `{p : A → ℝ | IsProbDist p}`. -/
theorem isCompact_setOf_isProbDist [Fintype A] :
    IsCompact {p : A → ℝ | IsProbDist p} := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_setOf_isProbDist ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun p hp ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg a)]
  exact hp.le_one a

/-- Closedness of the row-stochastic policy set `{π : Matrix S A ℝ | IsStochasticMatrix π}`. -/
theorem isClosed_setOf_isStochasticMatrix [Fintype A] :
    IsClosed {π : Matrix S A ℝ | IsStochasticMatrix π} := by
  have hEq : {π : Matrix S A ℝ | IsStochasticMatrix π} =
      ⋂ s : S, {π : Matrix S A ℝ | IsProbDist (π s)} := by
    ext π
    rw [Set.mem_ofPred_eq, isStochasticMatrix_iff_forall_isProbDist, Set.mem_iInter]
    rfl
  rw [hEq]
  exact isClosed_iInter fun s ↦ isClosed_setOf_isProbDist.preimage (by fun_prop)

/-- Compactness of the row-stochastic policy set `{π : Matrix S A ℝ | IsStochasticMatrix π}`
on finite state and action spaces. -/
theorem isCompact_setOf_isStochasticMatrix [Finite S] [Fintype A] :
    IsCompact {π : Matrix S A ℝ | IsStochasticMatrix π} := by
  let _ : Fintype S := Fintype.ofFinite S
  refine Metric.isCompact_of_isClosed_isBounded isClosed_setOf_isStochasticMatrix ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun π hπ ↦ ?_⟩
  refine (norm_table_le_iff (Q := fun s a ↦ π s a) zero_le_one).mpr fun s a ↦ ?_
  rw [abs_of_nonneg (hπ.nonneg s a)]
  exact (hπ.isProbDist s).le_one a

local instance [Countable S] [Countable A] : FirstCountableTopology (Matrix S A ℝ) :=
  inferInstanceAs (FirstCountableTopology (S → A → ℝ))

/-- Closed-graph property (upper hemicontinuity) of the optimal mixed-strategy correspondence:
if $Q_\ell \to Q_\infty$ and $\pi_\ell \to \pi_\infty$ with $\pi_\ell \in \mathcal{M}(Q_\ell)$ for
all $\ell \in \mathbb{N}$, then $\pi_\infty \in \mathcal{M}(Q_\infty)$. -/
theorem mem_sgTableOptimalMixedStrategies_of_tendsto [Fintype A]
    {Q_seq : ℕ → S → A → ℝ} {Q_inf : S → A → ℝ}
    {π_seq : ℕ → Matrix S A ℝ} {π_inf : Matrix S A ℝ}
    (hQ : Tendsto Q_seq atTop (nhds Q_inf))
    (hπ : Tendsto π_seq atTop (nhds π_inf))
    (hopt : ∀ ℓ, π_seq ℓ ∈ sgTableOptimalMixedStrategies (Q_seq ℓ)) :
    π_inf ∈ sgTableOptimalMixedStrategies Q_inf := by
  intro s
  rw [mem_sgOptimalMixedStrategies_iff]
  have hQs : Tendsto (fun ℓ ↦ Q_seq ℓ s) atTop (nhds (Q_inf s)) :=
    (continuous_apply s).tendsto _ |>.comp hQ
  have hπs : Tendsto (fun ℓ ↦ π_seq ℓ s) atTop (nhds (π_inf s)) :=
    (continuous_apply s).tendsto _ |>.comp hπ
  have hprob_inf : IsProbDist (π_inf s) :=
    isClosed_setOf_isProbDist.mem_of_tendsto hπs (Eventually.of_forall fun ℓ ↦ (hopt ℓ s).1)
  refine ⟨hprob_inf, fun p hp ↦ ?_⟩
  have h_lhs : Tendsto (fun ℓ ↦ sgMarginalValue p (Q_seq ℓ s)) atTop
      (nhds (sgMarginalValue p (Q_inf s))) :=
    (continuous_sgMarginalValue.tendsto (p, Q_inf s)).comp (tendsto_const_nhds.prodMk_nhds hQs)
  have h_rhs : Tendsto (fun ℓ ↦ sgMarginalValue (π_seq ℓ s) (Q_seq ℓ s)) atTop
      (nhds (sgMarginalValue (π_inf s) (Q_inf s))) :=
    (continuous_sgMarginalValue.tendsto (π_inf s, Q_inf s)).comp (hπs.prodMk_nhds hQs)
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun ℓ ↦ (hopt ℓ s).2 p hp)

/-- Sequential compactness of optimal mixed-strategy selections: if $Q_t \to Q_\infty$ and
$\pi_t \in \mathcal{M}(Q_t)$ for every $t \in \mathbb{N}$, then there exist a strictly increasing
subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and a limit policy
$\pi_\infty \in \mathcal{M}(Q_\infty)$ such that $\pi_{\varphi(\ell)} \to \pi_\infty$ as
$\ell \to \infty$. -/
theorem exists_subseq_tendsto_sgTableOptimalMixedStrategies [Finite S] [Fintype A]
    {Q_seq : ℕ → S → A → ℝ} {Q_inf : S → A → ℝ}
    {π_seq : ℕ → Matrix S A ℝ}
    (hQ : Tendsto Q_seq atTop (nhds Q_inf))
    (hopt : ∀ t, π_seq t ∈ sgTableOptimalMixedStrategies (Q_seq t)) :
    ∃ (π_inf : Matrix S A ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (π_seq ∘ φ) atTop (nhds π_inf) ∧
      π_inf ∈ sgTableOptimalMixedStrategies Q_inf := by
  have hmem : ∀ t, π_seq t ∈ {π : Matrix S A ℝ | IsStochasticMatrix π} :=
    fun t ↦ isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies (hopt t)
  obtain ⟨π_inf, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_setOf_isStochasticMatrix.tendsto_subseq hmem
  refine ⟨π_inf, φ, hφ_mono, hφ_lim, ?_⟩
  exact mem_sgTableOptimalMixedStrategies_of_tendsto
    (hQ.comp hφ_mono.tendsto_atTop) hφ_lim (fun ℓ ↦ hopt (φ ℓ))

/-- Unconditional joint subsequence convergence for partial-information $Q$-learning iterates:
if $|r(s, a, b)| \le M$, $\gamma \in [0, 1)$, $0 \le \alpha_t(s, a) \le \min(1, c_t)$ with
$\sum_{t=0}^\infty c_t^2 < \infty$, and $\pi_t \in \mathcal{M}(\overline{Q}_t)$ for all
$t \in \mathbb{N}$, then there exist a strictly increasing subsequence
$\varphi : \mathbb{N} \to \mathbb{N}$ and a limit pair $(Q_\infty, \pi_\infty)$ with
$\|Q_\infty\| \le C(\|Q_0\|, M)$ and $\pi_\infty \in \mathcal{M}(Q_\infty)$ such that
$\overline{Q}_{\varphi(\ell)} \to Q_\infty$, $\overline{Q}_{\varphi(\ell)+1} \to Q_\infty$, and
$\pi_{\varphi(\ell)} \to \pi_\infty$ as $\ell \to \infty$. -/
theorem exists_joint_subseq_tendsto_sgPartialInfoQSeq [Fintype S] [Fintype A]
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (hc_sq : Summable (fun t ↦ c t ^ 2))
    {α_seq : ℕ → S → A → ℝ} (hα₀ : ∀ t s a, 0 ≤ α_seq t s a)
    (hα₁ : ∀ t s a, α_seq t s a ≤ 1) (hαc : ∀ t s a, α_seq t s a ≤ c t)
    (s_traj : ℕ → S) (b_traj : ℕ → B)
    {π_seq : ℕ → Matrix S A ℝ} (Q₀ : S → A → ℝ)
    (hopt : ∀ t, π_seq t ∈
      sgTableOptimalMixedStrategies (sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t)) :
    let Q_seq := sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀
    ∃ (Q_inf : S → A → ℝ) (π_inf : Matrix S A ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ‖Q_inf‖ ≤ sgQBoundConst Q₀ M γ ∧
      Tendsto (Q_seq ∘ φ) atTop (nhds Q_inf) ∧
      Tendsto (fun ℓ ↦ Q_seq (φ ℓ + 1)) atTop (nhds Q_inf) ∧
      Tendsto (π_seq ∘ φ) atTop (nhds π_inf) ∧
      π_inf ∈ sgTableOptimalMixedStrategies Q_inf := by
  intro Q_seq
  have hπ : ∀ t, IsStochasticMatrix (π_seq t) :=
    fun t ↦ isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies (hopt t)
  let C := sgQBoundConst Q₀ M γ
  let K : Set ((S → A → ℝ) × Matrix S A ℝ) :=
    Metric.closedBall 0 C ×ˢ {π : Matrix S A ℝ | IsStochasticMatrix π}
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : S → A → ℝ) C).prod isCompact_setOf_isStochasticMatrix
  have hmem : ∀ t, (Q_seq t, π_seq t) ∈ K := fun t ↦ ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_sgPartialInfoQSeq_le hr hγ₀ hγ₁ hα₀ hα₁ s_traj b_traj hπ Q₀ t, hπ t⟩
  obtain ⟨⟨Q_inf, π_inf⟩, hQP_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hmem
  have hQ_lim : Tendsto (Q_seq ∘ φ) atTop (nhds Q_inf) := continuous_fst.tendsto _ |>.comp hφ_lim
  have hπ_lim : Tendsto (π_seq ∘ φ) atTop (nhds π_inf) := continuous_snd.tendsto _ |>.comp hφ_lim
  have hQ_norm : ‖Q_inf‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hQP_mem.1
  have hstep_zero := (tendsto_norm_sgPartialInfoQSeq_succ_sub_zero hM hr hγ₀ hγ₁ hc hc_sq
    hα₀ hα₁ hαc s_traj b_traj hπ Q₀).comp hφ_mono.tendsto_atTop
  have hdiff_zero : Tendsto (fun ℓ ↦ Q_seq (φ ℓ + 1) - Q_seq (φ ℓ)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hstep_zero
  have hQ_succ_lim : Tendsto (fun ℓ ↦ Q_seq (φ ℓ + 1)) atTop (nhds Q_inf) := by
    simpa [Function.comp_def, sub_add_cancel] using hdiff_zero.add hQ_lim
  refine ⟨Q_inf, π_inf, φ, hφ_mono, hQ_norm, hQ_lim, hQ_succ_lim, hπ_lim, ?_⟩
  exact mem_sgTableOptimalMixedStrategies_of_tendsto hQ_lim hπ_lim (fun ℓ ↦ hopt (φ ℓ))

/-- Simultaneous subsequence compactness for a pair of $Q$-sequences and optimal mixed-strategy
sequences (`\label{lemma:partial_info_convergence1}`, Part 2, `main.tex` line 377): if
$\|Q_t^i\| \le C_i$, $\|Q_{t+1}^i - Q_t^i\| \to 0$, and $\pi_t^i \in \mathcal{M}(Q_t^i)$ for
$i \in \{1, 2\}$, then a single strictly increasing subsequence $\varphi : \mathbb{N} \to
\mathbb{N}$ yields limits $(Q_\infty^1, Q_\infty^2, \pi_\infty^1, \pi_\infty^2)$ with
$\|Q_\infty^i\| \le C_i$, $Q_{\varphi(\ell)}^i \to Q_\infty^i$,
$Q_{\varphi(\ell)+1}^i \to Q_\infty^i$, $\pi_{\varphi(\ell)}^i \to \pi_\infty^i$, and
$\pi_\infty^i \in \mathcal{M}(Q_\infty^i)$ simultaneously for both $i = 1, 2$. -/
theorem exists_simultaneous_subseq_tendsto_sgTableOptimalMixedStrategies
    [Fintype S] [Fintype A₁] [Fintype A₂]
    {Q₁_seq : ℕ → S → A₁ → ℝ} {Q₂_seq : ℕ → S → A₂ → ℝ}
    {π₁_seq : ℕ → Matrix S A₁ ℝ} {π₂_seq : ℕ → Matrix S A₂ ℝ}
    {C₁ C₂ : ℝ} (hbd₁ : ∀ t, ‖Q₁_seq t‖ ≤ C₁) (hbd₂ : ∀ t, ‖Q₂_seq t‖ ≤ C₂)
    (hstep₁ : Tendsto (fun t ↦ ‖Q₁_seq (t + 1) - Q₁_seq t‖) atTop (nhds 0))
    (hstep₂ : Tendsto (fun t ↦ ‖Q₂_seq (t + 1) - Q₂_seq t‖) atTop (nhds 0))
    (hopt₁ : ∀ t, π₁_seq t ∈ sgTableOptimalMixedStrategies (Q₁_seq t))
    (hopt₂ : ∀ t, π₂_seq t ∈ sgTableOptimalMixedStrategies (Q₂_seq t)) :
    ∃ (Q_inf₁ : S → A₁ → ℝ) (Q_inf₂ : S → A₂ → ℝ)
      (π_inf₁ : Matrix S A₁ ℝ) (π_inf₂ : Matrix S A₂ ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ‖Q_inf₁‖ ≤ C₁ ∧ ‖Q_inf₂‖ ≤ C₂ ∧
      Tendsto (Q₁_seq ∘ φ) atTop (nhds Q_inf₁) ∧
      Tendsto (fun ℓ ↦ Q₁_seq (φ ℓ + 1)) atTop (nhds Q_inf₁) ∧
      Tendsto (π₁_seq ∘ φ) atTop (nhds π_inf₁) ∧
      π_inf₁ ∈ sgTableOptimalMixedStrategies Q_inf₁ ∧
      Tendsto (Q₂_seq ∘ φ) atTop (nhds Q_inf₂) ∧
      Tendsto (fun ℓ ↦ Q₂_seq (φ ℓ + 1)) atTop (nhds Q_inf₂) ∧
      Tendsto (π₂_seq ∘ φ) atTop (nhds π_inf₂) ∧
      π_inf₂ ∈ sgTableOptimalMixedStrategies Q_inf₂ := by
  let K₁ : Set ((S → A₁ → ℝ) × Matrix S A₁ ℝ) :=
    Metric.closedBall 0 C₁ ×ˢ {π₁ : Matrix S A₁ ℝ | IsStochasticMatrix π₁}
  let K₂ : Set ((S → A₂ → ℝ) × Matrix S A₂ ℝ) :=
    Metric.closedBall 0 C₂ ×ˢ {π₂ : Matrix S A₂ ℝ | IsStochasticMatrix π₂}
  have hK_compact : IsCompact (K₁ ×ˢ K₂) :=
    ((isCompact_closedBall (0 : S → A₁ → ℝ) C₁).prod isCompact_setOf_isStochasticMatrix).prod
      ((isCompact_closedBall (0 : S → A₂ → ℝ) C₂).prod isCompact_setOf_isStochasticMatrix)
  have hmem : ∀ t, ((Q₁_seq t, π₁_seq t), (Q₂_seq t, π₂_seq t)) ∈ K₁ ×ˢ K₂ := fun t ↦
    ⟨⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hbd₁ t,
        isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies (hopt₁ t)⟩,
     ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hbd₂ t,
        isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies (hopt₂ t)⟩⟩
  obtain ⟨⟨⟨Q_inf₁, π_inf₁⟩, ⟨Q_inf₂, π_inf₂⟩⟩, hmem_inf, φ, hφ_mono, hφ_lim⟩ :=
    hK_compact.tendsto_subseq hmem
  have hQ₁_lim := ((continuous_fst.comp continuous_fst).tendsto _).comp hφ_lim
  have hπ₁_lim := ((continuous_snd.comp continuous_fst).tendsto _).comp hφ_lim
  have hQ₂_lim := ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
  have hπ₂_lim := ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_lim
  have hQ₁_succ : Tendsto (fun ℓ ↦ Q₁_seq (φ ℓ + 1)) atTop (nhds Q_inf₁) := by
    simpa [Function.comp_def, sub_add_cancel] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hstep₁.comp hφ_mono.tendsto_atTop)).add hQ₁_lim
  have hQ₂_succ : Tendsto (fun ℓ ↦ Q₂_seq (φ ℓ + 1)) atTop (nhds Q_inf₂) := by
    simpa [Function.comp_def, sub_add_cancel] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hstep₂.comp hφ_mono.tendsto_atTop)).add hQ₂_lim
  exact ⟨Q_inf₁, Q_inf₂, π_inf₁, π_inf₂, φ, hφ_mono,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hmem_inf.1.1,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hmem_inf.2.1,
    hQ₁_lim, hQ₁_succ, hπ₁_lim,
    mem_sgTableOptimalMixedStrategies_of_tendsto hQ₁_lim hπ₁_lim (fun ℓ ↦ hopt₁ (φ ℓ)),
    hQ₂_lim, hQ₂_succ, hπ₂_lim,
    mem_sgTableOptimalMixedStrategies_of_tendsto hQ₂_lim hπ₂_lim (fun ℓ ↦ hopt₂ (φ ℓ))⟩

/-- End-to-end Lemma 3.1 (`\label{lemma:partial_info_convergence1}`, Parts 1–2,
`main.tex` lines 371–397) for an `IsPartialInfoGameProcess`: almost surely under $\mu$, both
players' partial-information $Q$-sequences satisfy uniform supremum-norm bounds, square-summable
increments, asymptotic step decay $\|\overline{Q}_{t+1}^i - \overline{Q}_t^i\| \to 0$, and
simultaneous convergence along a single strictly increasing subsequence $\varphi$ to limits
$(Q_\infty^1, Q_\infty^2, \pi_\infty^1, \pi_\infty^2)$ with $\pi_\infty^i \in
\mathcal{M}^i(Q_\infty^i)$. -/
theorem IsPartialInfoGameProcess.ae_bounded_summable_sq_and_joint_subseq
    {Ω : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} {μ : Measure Ω}
    {s_traj : ℕ → Ω → S} {a₁_traj : ℕ → Ω → A₁} {a₂_traj : ℕ → Ω → A₂}
    {π₁_seq : ℕ → Ω → Matrix S A₁ ℝ} {π₂_seq : ℕ → Ω → Matrix S A₂ ℝ}
    {c : ℕ → ℝ} {Q₁_0 : S → A₁ → ℝ} {Q₂_0 : S → A₂ → ℝ}
    (hproc : IsPartialInfoGameProcess G μ s_traj a₁_traj a₂_traj π₁_seq π₂_seq c Q₁_0 Q₂_0)
    {M : ℝ} (hM : 0 ≤ M)
    (hr₁ : ∀ s a₁ a₂, |G.r₁ s a₁ a₂| ≤ M) (hr₂ : ∀ s a₁ a₂, |G.r₂ s a₁ a₂| ≤ M) :
    ∀ᵐ ω ∂μ,
      let Q₁ := sgPartialInfoQSeq G.r₁ G.γ₁
        (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) u)
        (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) (fun u ↦ π₁_seq u ω) Q₁_0
      let Q₂ := sgPartialInfoQSeq G.swap.r₁ G.γ₂
        (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) u)
        (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) (fun u ↦ π₂_seq u ω) Q₂_0
      (∀ t, ‖Q₁ t‖ ≤ sgQBoundConst Q₁_0 M G.γ₁ ∧ ‖Q₂ t‖ ≤ sgQBoundConst Q₂_0 M G.γ₂) ∧
      (Summable (fun t ↦ ‖Q₁ (t + 1) - Q₁ t‖ ^ 2) ∧
        Summable (fun t ↦ ‖Q₂ (t + 1) - Q₂ t‖ ^ 2)) ∧
      (Tendsto (fun t ↦ ‖Q₁ (t + 1) - Q₁ t‖) atTop (nhds 0) ∧
        Tendsto (fun t ↦ ‖Q₂ (t + 1) - Q₂ t‖) atTop (nhds 0)) ∧
      (∃ (Q_inf₁ : S → A₁ → ℝ) (Q_inf₂ : S → A₂ → ℝ)
        (π_inf₁ : Matrix S A₁ ℝ) (π_inf₂ : Matrix S A₂ ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧
        ‖Q_inf₁‖ ≤ sgQBoundConst Q₁_0 M G.γ₁ ∧ ‖Q_inf₂‖ ≤ sgQBoundConst Q₂_0 M G.γ₂ ∧
        Tendsto (Q₁ ∘ φ) atTop (nhds Q_inf₁) ∧
        Tendsto (fun ℓ ↦ Q₁ (φ ℓ + 1)) atTop (nhds Q_inf₁) ∧
        Tendsto ((fun u ↦ π₁_seq u ω) ∘ φ) atTop (nhds π_inf₁) ∧
        π_inf₁ ∈ sgTableOptimalMixedStrategies Q_inf₁ ∧
        Tendsto (Q₂ ∘ φ) atTop (nhds Q_inf₂) ∧
        Tendsto (fun ℓ ↦ Q₂ (φ ℓ + 1)) atTop (nhds Q_inf₂) ∧
        Tendsto ((fun u ↦ π₂_seq u ω) ∘ φ) atTop (nhds π_inf₂) ∧
        π_inf₂ ∈ sgTableOptimalMixedStrategies Q_inf₂) := by
  rw [isPartialInfoGameProcess_iff] at hproc
  rcases hproc with ⟨_, _, hγ₁₀, hγ₁₁, hγ₂₀, hγ₂₁, hc_bd, hc_sq, _, _, _, hopt, _⟩
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp only
  have hc₀ : ∀ t, 0 ≤ c t := fun t ↦ (hc_bd t).1.le
  let α₁ := fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) u
  let α₂ := fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) u
  have hα₁₀ : ∀ t s a₁, 0 ≤ α₁ t s a₁ := fun t s a₁ ↦ sgStepSize_nonneg hc₀ _ _ t s a₁
  have hα₁c : ∀ t s a₁, α₁ t s a₁ ≤ c t := fun t s a₁ ↦ sgStepSize_le hc₀ _ _ t s a₁
  have hα₁₁ : ∀ t s a₁, α₁ t s a₁ ≤ 1 := fun t s a₁ ↦ (hα₁c t s a₁).trans (hc_bd t).2.le
  have hα₂₀ : ∀ t s a₂, 0 ≤ α₂ t s a₂ := fun t s a₂ ↦ sgStepSize_nonneg hc₀ _ _ t s a₂
  have hα₂c : ∀ t s a₂, α₂ t s a₂ ≤ c t := fun t s a₂ ↦ sgStepSize_le hc₀ _ _ t s a₂
  have hα₂₁ : ∀ t s a₂, α₂ t s a₂ ≤ 1 := fun t s a₂ ↦ (hα₂c t s a₂).trans (hc_bd t).2.le
  have hr₂' : ∀ s a₂ a₁, |G.swap.r₁ s a₂ a₁| ≤ M := fun s a₂ a₁ ↦ hr₂ s a₁ a₂
  have hπ₁ : ∀ t, IsStochasticMatrix (π₁_seq t ω) :=
    fun t ↦ isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies (hopt t ω).1
  have hπ₂ : ∀ t, IsStochasticMatrix (π₂_seq t ω) :=
    fun t ↦ isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies (hopt t ω).2
  have hbd₁ := norm_sgPartialInfoQSeq_le hr₁ hγ₁₀.le hγ₁₁ hα₁₀ hα₁₁
    (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) hπ₁ Q₁_0
  have hbd₂ := norm_sgPartialInfoQSeq_le hr₂' hγ₂₀.le hγ₂₁ hα₂₀ hα₂₁
    (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) hπ₂ Q₂_0
  have hsq₁ := summable_sq_norm_sgPartialInfoQSeq_succ_sub hM hr₁ hγ₁₀.le hγ₁₁ hc₀ hc_sq
    hα₁₀ hα₁₁ hα₁c (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) hπ₁ Q₁_0
  have hsq₂ := summable_sq_norm_sgPartialInfoQSeq_succ_sub hM hr₂' hγ₂₀.le hγ₂₁ hc₀ hc_sq
    hα₂₀ hα₂₁ hα₂c (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) hπ₂ Q₂_0
  have hstep₁ := tendsto_norm_sgPartialInfoQSeq_succ_sub_zero hM hr₁ hγ₁₀.le hγ₁₁ hc₀ hc_sq
    hα₁₀ hα₁₁ hα₁c (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) hπ₁ Q₁_0
  have hstep₂ := tendsto_norm_sgPartialInfoQSeq_succ_sub_zero hM hr₂' hγ₂₀.le hγ₂₁ hc₀ hc_sq
    hα₂₀ hα₂₁ hα₂c (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) hπ₂ Q₂_0
  exact ⟨fun t ↦ ⟨hbd₁ t, hbd₂ t⟩, ⟨hsq₁, hsq₂⟩, ⟨hstep₁, hstep₂⟩,
    exists_simultaneous_subseq_tendsto_sgTableOptimalMixedStrategies
      hbd₁ hbd₂ hstep₁ hstep₂ (fun t ↦ (hopt t ω).1) (fun t ↦ (hopt t ω).2)⟩

/-! ### 2. Auxiliary Bellman sequence, martingale-difference noise, and tracking -/

/-- Literal $\max_{\pi \in \mathcal{P}(A)}$ marginal Bellman operator from
`\eqref{eq:fixed_point_t}`:
$$(\mathcal{T}^{\max}_{\pi_{\mathrm{opp}}}(Q))(s, a) =
\overline{r}(s, a) + \gamma \sum_{s' \in S} \left(\max_{\pi \in \mathcal{P}(A)} \pi Q(s')\right)
\overline{p}(s' \mid s, a).$$ -/
@[expose]
def sgMaxMarginalBellmanOp {S A B : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_opp : Matrix S B ℝ) (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  sgMarginalReward r π_opp s a +
    γ * ∑ s', sgMaxMarginalValue (Q s') * sgMarginalTransition P π_opp s a s'

@[simp]
lemma sgMaxMarginalBellmanOp_apply {S A B : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_opp : Matrix S B ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    sgMaxMarginalBellmanOp P r γ π_opp Q s a =
      sgMarginalReward r π_opp s a +
        γ * ∑ s', sgMaxMarginalValue (Q s') * sgMarginalTransition P π_opp s a s' := by
  rfl

private lemma sgMaxMarginalBellmanOp_eq_sum {S A B : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_opp : Matrix S B ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    sgMaxMarginalBellmanOp P r γ π_opp Q s a =
      ∑ b, (r s a b + γ * ∑ s', P s a b s' * sgMaxMarginalValue (Q s')) * π_opp s b := by
  simp only [sgMaxMarginalBellmanOp_apply, sgMarginalReward_apply, sgMarginalTransition_apply,
    add_mul, sum_add_distrib]
  refine congrArg (∑ b, r s a b * π_opp s b + ·) ?_
  simp only [mul_sum, sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s' _ ↦ sum_congr rfl fun b _ ↦ by ring

/-- Literal auxiliary Bellman sequence $\widetilde{Q}_t^{\max}$ from `\eqref{eq:fixed_point_t}`,
evolving via `sgMaxMarginalBellmanOp` driven by the opponent policy sequence `π_opp_seq`. -/
@[expose]
def sgMaxAuxFixedPointSeq {S A B : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_opp_seq : ℕ → Matrix S B ℝ) (Q₀ : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => Q₀
  | t + 1 =>
    sgMaxMarginalBellmanOp P r γ (π_opp_seq t)
      (sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ t)

@[simp]
lemma sgMaxAuxFixedPointSeq_zero {S A B : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_opp_seq : ℕ → Matrix S B ℝ) (Q₀ : S → A → ℝ) :
    sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ 0 = Q₀ := by
  rfl

@[simp]
lemma sgMaxAuxFixedPointSeq_succ {S A B : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_opp_seq : ℕ → Matrix S B ℝ) (Q₀ : S → A → ℝ) (t : ℕ) :
    sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ (t + 1) =
      sgMaxMarginalBellmanOp P r γ (π_opp_seq t)
        (sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ t) := by
  rfl

private lemma abs_sgMaxMarginalValue_le_norm [Fintype A] [Nonempty A] (q : A → ℝ) :
    |sgMaxMarginalValue q| ≤ ‖q‖ := by
  have h0 : sgMaxMarginalValue (0 : A → ℝ) = 0 := by
    refine le_antisymm ?_ (le_sgMaxMarginalValue 0 (Classical.arbitrary A))
    rw [sgMaxMarginalValue_apply]
    exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
  simpa [h0] using abs_sgMaxMarginalValue_sub_le q 0

private lemma abs_kernel_sum_le [Fintype S]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {q : S → ℝ} {C : ℝ} (hq : ∀ s', |q s'| ≤ C) (s : S) (a : A) (b : B) :
    |∑ s', P s a b s' * q s'| ≤ C := by
  calc
    |∑ s', P s a b s' * q s'|
      ≤ ∑ s', P s a b s' * |q s'| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.nonneg s a b s')])
    _ ≤ ∑ s', P s a b s' * C :=
      sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hq s') (hP.nonneg s a b s')
    _ = C := by rw [← sum_mul, hP.sum_eq_one s a b, one_mul]

private lemma abs_stoch_row_sum_le [Fintype B] {π : Matrix S B ℝ} (hπ : IsStochasticMatrix π)
    {f : B → ℝ} {C : ℝ} (hf : ∀ b, |f b| ≤ C) (s : S) :
    |∑ b, f b * π s b| ≤ C := by
  have heq : (∑ b, f b * π s b) = sgMarginalValue (π s) f := by
    rw [sgMarginalValue_apply]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact heq ▸ abs_sgMarginalValue_le (hπ.isProbDist s) hf

private lemma abs_stage_add_kernel_sum_le [Fintype S]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {r : S → A → B → ℝ} {M : ℝ} (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {q : S → ℝ} {C : ℝ} (hq : ∀ s', |q s'| ≤ C)
    (s : S) (a : A) (b : B) :
    |r s a b + γ * ∑ s', P s a b s' * q s'| ≤ M + γ * C := by
  calc
    |r s a b + γ * ∑ s', P s a b s' * q s'|
      ≤ |r s a b| + |γ * ∑ s', P s a b s' * q s'| := abs_add_le _ _
    _ ≤ M + γ * C := by
      rw [abs_mul, abs_of_nonneg hγ₀]
      exact add_le_add (hr s a b) (mul_le_mul_of_nonneg_left (abs_kernel_sum_le hP hq s a b) hγ₀)

/-- Uniform supremum-norm bounds for the auxiliary Bellman sequence $\widetilde{Q}_t$:
for all $t \in \mathbb{N}$,
$\|\widetilde{Q}_t\| \le C(\|Q_0\|, M) \le M / (1 - \gamma) + \|Q_0\|$. -/
theorem norm_sgAuxFixedPointSeq_le [Fintype S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π_seq : ℕ → Matrix S A ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    {π_opp_seq : ℕ → Matrix S B ℝ} (hπ_opp : ∀ t, IsStochasticMatrix (π_opp_seq t))
    (Q₀ : S → A → ℝ) (t : ℕ) :
    ‖sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ t‖ ≤ sgQBoundConst Q₀ M γ ∧
    ‖sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ t‖ ≤ M / (1 - γ) + ‖Q₀‖ := by
  have h1 : ‖sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ t‖ ≤ sgQBoundConst Q₀ M γ := by
    induction t with
    | zero => exact norm_init_le_sgQBoundConst Q₀ M γ
    | succ t ih =>
      rw [norm_table_le_iff (sgQBoundConst_nonneg Q₀ M γ)]
      intro s a
      rw [sgAuxFixedPointSeq_succ, sgMarginalBellmanOp_apply]
      let Q_t := sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ t
      refine abs_stoch_row_sum_le (hπ_opp t) (fun b ↦ ?_) s
      exact (abs_stage_add_kernel_sum_le hP hr hγ₀
        (fun s' ↦ (abs_sgMarginalValue_le_norm ((hπ t).isProbDist s') _).trans
          ((norm_le_pi_norm Q_t s').trans ih)) s a b).trans (add_mul_sgQBoundConst_le Q₀ M hγ₁)
  refine ⟨h1, h1.trans ?_⟩
  rw [sgQBoundConst_apply]
  have h1γ : 0 ≤ M / (1 - γ) := div_nonneg hM (sub_pos.mpr hγ₁).le
  exact max_le (by linarith) (by linarith [norm_nonneg Q₀])

/-- Uniform supremum-norm bounds for the literal $\max_{\pi \in \mathcal{P}(A)}$ auxiliary Bellman
sequence `sgMaxAuxFixedPointSeq` (`\eqref{eq:fixed_point_t}`, `main.tex:441`): for all
$t \in \mathbb{N}$,
$\|\widetilde{Q}_t^{\max}\| \le C(\|Q_0\|, M) \le M / (1 - \gamma) + \|Q_0\|$. -/
theorem norm_sgMaxAuxFixedPointSeq_le [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π_opp_seq : ℕ → Matrix S B ℝ} (hπ_opp : ∀ t, IsStochasticMatrix (π_opp_seq t))
    (Q₀ : S → A → ℝ) (t : ℕ) :
    ‖sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ t‖ ≤ sgQBoundConst Q₀ M γ ∧
    ‖sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ t‖ ≤ M / (1 - γ) + ‖Q₀‖ := by
  have h1 : ‖sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ t‖ ≤ sgQBoundConst Q₀ M γ := by
    induction t with
    | zero => exact norm_init_le_sgQBoundConst Q₀ M γ
    | succ t ih =>
      rw [norm_table_le_iff (sgQBoundConst_nonneg Q₀ M γ)]
      intro s a
      rw [sgMaxAuxFixedPointSeq_succ, sgMaxMarginalBellmanOp_eq_sum]
      let Q_t := sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ t
      refine abs_stoch_row_sum_le (hπ_opp t) (fun b ↦ ?_) s
      exact (abs_stage_add_kernel_sum_le hP hr hγ₀
        (fun s' ↦ (abs_sgMaxMarginalValue_le_norm (Q_t s')).trans
          ((norm_le_pi_norm Q_t s').trans ih)) s a b).trans (add_mul_sgQBoundConst_le Q₀ M hγ₁)
  refine ⟨h1, h1.trans ?_⟩
  rw [sgQBoundConst_apply]
  have h1γ : 0 ≤ M / (1 - γ) := div_nonneg hM (sub_pos.mpr hγ₁).le
  exact max_le (by linarith) (by linarith [norm_nonneg Q₀])

/-- Martingale-difference noise perturbation term
$w_{t+1}(s, a, b_t, s_{t+1}) = r(s, a, b_t) + \gamma \pi_t(s_{t+1}) \overline{Q}_t(s_{t+1}) -
\mathcal{T}_{\pi_t, \pi_t^{\mathrm{opp}}}(\widetilde{Q}_t)(s, a)$ comparing the stochastic
partial-information update target against the marginal Bellman image of $\widetilde{Q}_t$. -/
def sgAuxNoise [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_t : Matrix S A ℝ) (π_opp_t : Matrix S B ℝ)
    (Q_bar_t Q_tilde_t : S → A → ℝ)
    (s : S) (a : A) (b_t : B) (s_next : S) : ℝ :=
  r s a b_t + γ * sgMarginalValue (π_t s_next) (Q_bar_t s_next) -
    sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a

@[simp]
lemma sgAuxNoise_apply [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_t : Matrix S A ℝ) (π_opp_t : Matrix S B ℝ)
    (Q_bar_t Q_tilde_t : S → A → ℝ)
    (s : S) (a : A) (b_t : B) (s_next : S) :
    sgAuxNoise P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a b_t s_next =
      r s a b_t + γ * sgMarginalValue (π_t s_next) (Q_bar_t s_next) -
        sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a := by
  rw [sgAuxNoise]

/-- Under an optimal mixed-strategy selection $\pi_t \in \mathcal{M}(\overline{Q}_t)$, the
stochastic update target inside `sgAuxNoise` equals the maximum-marginal-value target of
`main.tex` line 430: $r(s, a, b_t) + \gamma \max_{\pi \in \mathcal{P}(A)} \pi
\overline{Q}_t(s_{t+1})$. -/
theorem sgAuxNoise_target_eq_max [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    {π_t : Matrix S A ℝ} (π_opp_t : Matrix S B ℝ)
    {Q_bar_t : S → A → ℝ} (hπ_t : π_t ∈ sgTableOptimalMixedStrategies Q_bar_t)
    (Q_tilde_t : S → A → ℝ) (s : S) (a : A) (b_t : B) (s_next : S) :
    sgAuxNoise P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a b_t s_next =
      r s a b_t + γ * sgMaxMarginalValue (Q_bar_t s_next) -
        sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a := by
  have hmax : sgMarginalValue (π_t s_next) (Q_bar_t s_next) =
      sgMaxMarginalValue (Q_bar_t s_next) :=
    (mem_sgOptimalMixedStrategies_iff_eq_sgMaxMarginalValue.mp (hπ_t s_next)).2
  rw [sgAuxNoise_apply, hmax]

/-- Conditional expectation $\mathbb{E}[w_{t+1} \mid \mathcal{G}_t](s, a)$ of `sgAuxNoise`
averaging the opponent action $b_t \sim \pi_t^{\mathrm{opp}}(s, \cdot)$ and next state
$s' \sim P(s, a, b_t, \cdot)$. -/
def sgAuxNoiseCondExp [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_t : Matrix S A ℝ) (π_opp_t : Matrix S B ℝ)
    (Q_bar_t Q_tilde_t : S → A → ℝ) (s : S) (a : A) : ℝ :=
  ∑ b, ∑ s', P s a b s' * π_opp_t s b *
    sgAuxNoise P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a b s'

@[simp]
lemma sgAuxNoiseCondExp_apply [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_t : Matrix S A ℝ) (π_opp_t : Matrix S B ℝ)
    (Q_bar_t Q_tilde_t : S → A → ℝ) (s : S) (a : A) :
    sgAuxNoiseCondExp P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a =
      ∑ b, ∑ s', P s a b s' * π_opp_t s b *
        sgAuxNoise P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a b s' := by
  rw [sgAuxNoiseCondExp]

/-- Exact identity for the conditional expectation `sgAuxNoiseCondExp`: averaging $w_{t+1}$ over
$b_t \sim \pi_t^{\mathrm{opp}}(s, \cdot)$ and $s' \sim P(s, a, b_t, \cdot)$ cancels the stage
reward and leaves the discounted expected marginal-value difference between $\overline{Q}_t$ and
$\widetilde{Q}_t$. -/
theorem sgAuxNoiseCondExp_eq [Fintype S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) (γ : ℝ)
    (π_t : Matrix S A ℝ) {π_opp_t : Matrix S B ℝ} (hπ_opp : IsStochasticMatrix π_opp_t)
    (Q_bar_t Q_tilde_t : S → A → ℝ) (s : S) (a : A) :
    sgAuxNoiseCondExp P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a =
      γ * ∑ b, (∑ s', P s a b s' *
        (sgMarginalValue (π_t s') (Q_bar_t s') - sgMarginalValue (π_t s') (Q_tilde_t s'))) *
        π_opp_t s b := by
  have h1 : sgAuxNoiseCondExp P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a =
      sgMarginalBellmanOp P r γ π_t π_opp_t Q_bar_t s a -
        sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a := by
    simp only [sgAuxNoiseCondExp_apply, sgAuxNoise_apply]
    have hinner : ∀ b : B,
        ∑ s', P s a b s' * π_opp_t s b *
          (r s a b + γ * sgMarginalValue (π_t s') (Q_bar_t s') -
            sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a) =
        (r s a b + γ * ∑ s', P s a b s' * sgMarginalValue (π_t s') (Q_bar_t s')) * π_opp_t s b -
          sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a * π_opp_t s b := by
      intro b
      have hsplit : ∀ s' : S,
          P s a b s' * π_opp_t s b *
            (r s a b + γ * sgMarginalValue (π_t s') (Q_bar_t s') -
              sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a) =
          P s a b s' * ((r s a b - sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a) *
            π_opp_t s b) +
          γ * (P s a b s' * sgMarginalValue (π_t s') (Q_bar_t s')) * π_opp_t s b :=
        fun _ ↦ by ring
      simp_rw [hsplit, sum_add_distrib, ← sum_mul, hP.sum_eq_one s a b, one_mul, ← mul_sum]
      ring
    simp_rw [hinner, sum_sub_distrib, ← mul_sum, hπ_opp.row_sum s, mul_one,
      sgMarginalBellmanOp_apply]
  rw [h1, sgMarginalBellmanOp_apply, sgMarginalBellmanOp_apply, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← sub_mul, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
  simp only [← mul_sub, mul_assoc]

/-- Contraction bound for the conditional expectation of the martingale-difference noise:
$|\mathbb{E}[w_{t+1} \mid \mathcal{G}_t](s, a)| \le
\gamma \|\overline{Q}_t - \widetilde{Q}_t\|$. -/
theorem abs_sgAuxNoiseCondExp_le [Fintype S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {π_t : Matrix S A ℝ} (hπ : IsStochasticMatrix π_t)
    {π_opp_t : Matrix S B ℝ} (hπ_opp : IsStochasticMatrix π_opp_t)
    (Q_bar_t Q_tilde_t : S → A → ℝ) (s : S) (a : A) :
    |sgAuxNoiseCondExp P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a| ≤
      γ * ‖Q_bar_t - Q_tilde_t‖ := by
  have h1 : sgAuxNoiseCondExp P r γ π_t π_opp_t Q_bar_t Q_tilde_t s a =
      (sgMarginalBellmanOp P r γ π_t π_opp_t Q_bar_t -
        sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t) s a := by
    rw [Pi.sub_apply, Pi.sub_apply, sgAuxNoiseCondExp_eq hP r γ π_t hπ_opp Q_bar_t Q_tilde_t s a,
      sgMarginalBellmanOp_apply, sgMarginalBellmanOp_apply, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← sub_mul, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
    simp only [← mul_sub, mul_assoc]
  rw [h1]
  exact (abs_apply_le_norm_table _ s a).trans
    (norm_sgMarginalBellmanOp_sub_le hP r hγ₀ hπ hπ_opp Q_bar_t Q_tilde_t)

/-- Contraction bound for the literal $\max_{\pi \in \mathcal{P}(A)}$ marginal Bellman operator
`sgMaxMarginalBellmanOp` of `\eqref{eq:fixed_point_t}` (`main.tex` line 430):
$|\mathcal{T}^{\max}_{\pi_t^{\mathrm{opp}}}(\overline{Q}_t)(s, a) -
\mathcal{T}^{\max}_{\pi_t^{\mathrm{opp}}}(\widetilde{Q}_t)(s, a)| \le
\gamma \|\overline{Q}_t - \widetilde{Q}_t\|$. -/
theorem abs_sgMaxAuxNoiseCondExp_le [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {π_opp_t : Matrix S B ℝ} (hπ_opp : IsStochasticMatrix π_opp_t)
    (Q_bar_t Q_tilde_t : S → A → ℝ) (s : S) (a : A) :
    |sgMaxMarginalBellmanOp P r γ π_opp_t Q_bar_t s a -
      sgMaxMarginalBellmanOp P r γ π_opp_t Q_tilde_t s a| ≤
      γ * ‖Q_bar_t - Q_tilde_t‖ := by
  have hdiff : sgMaxMarginalBellmanOp P r γ π_opp_t Q_bar_t s a -
      sgMaxMarginalBellmanOp P r γ π_opp_t Q_tilde_t s a =
      γ * sgMarginalValue (sgMarginalTransition P π_opp_t s a)
        (fun s' ↦ sgMaxMarginalValue (Q_bar_t s') - sgMaxMarginalValue (Q_tilde_t s')) := by
    simp only [sgMaxMarginalBellmanOp_apply, sgMarginalValue_apply, add_sub_add_left_eq_sub,
      ← mul_sub, ← sum_sub_distrib]
    congr 1; exact sum_congr rfl fun s' _ ↦ by ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left
    (abs_sgMarginalValue_le (isProbDist_sgMarginalTransition hP hπ_opp s a) fun s' ↦ ?_) hγ₀
  exact (abs_sgMaxMarginalValue_sub_le _ _).trans (norm_le_pi_norm (Q_bar_t - Q_tilde_t) s')

/-- Pointwise second-moment bound for the uncentered stochastic target
$w_{t+1} + \widetilde{Q}_{t+1}(s, a)$:
$(w_{t+1} + \widetilde{Q}_{t+1}(s, a))^2 \le 3 (M^2 + \gamma^2 (M / (1 - \gamma) + \|Q_0\|)^2) +
3 \gamma^2 \|\overline{Q}_t - \widetilde{Q}_t\|^2$. -/
theorem sq_sgAuxNoise_add_le [Fintype S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π_seq : ℕ → Matrix S A ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    {π_opp_seq : ℕ → Matrix S B ℝ} (hπ_opp : ∀ t, IsStochasticMatrix (π_opp_seq t))
    (Q₀ : S → A → ℝ) (t : ℕ) (Q_bar_t : S → A → ℝ)
    (s : S) (a : A) (b_t : B) (s_next : S) :
    let Q_tilde_t := sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ t
    (sgAuxNoise P r γ (π_seq t) (π_opp_seq t) Q_bar_t Q_tilde_t s a b_t s_next +
      sgMarginalBellmanOp P r γ (π_seq t) (π_opp_seq t) Q_tilde_t s a) ^ 2 ≤
      3 * (M ^ 2 + γ ^ 2 * (M / (1 - γ) + ‖Q₀‖) ^ 2) +
        3 * γ ^ 2 * ‖Q_bar_t - Q_tilde_t‖ ^ 2 := by
  intro Q_tilde_t
  have hdecomp :
      sgAuxNoise P r γ (π_seq t) (π_opp_seq t) Q_bar_t Q_tilde_t s a b_t s_next +
        sgMarginalBellmanOp P r γ (π_seq t) (π_opp_seq t) Q_tilde_t s a =
      r s a b_t + γ * sgMarginalValue (π_seq t s_next) (Q_tilde_t s_next) +
        γ * sgMarginalValue (π_seq t s_next) ((Q_bar_t - Q_tilde_t) s_next) := by
    simp only [sgAuxNoise_apply, sub_add_cancel, sgMarginalValue_apply, Pi.sub_apply,
      mul_sub, sum_sub_distrib]
    ring
  rw [hdecomp]
  let x := r s a b_t
  let y := γ * sgMarginalValue (π_seq t s_next) (Q_tilde_t s_next)
  let z := γ * sgMarginalValue (π_seq t s_next) ((Q_bar_t - Q_tilde_t) s_next)
  have hxyz : (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
    have h0 : 0 ≤ (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2 := by positivity
    linarith
  have hx : x ^ 2 ≤ M ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hM]
    exact hr s a b_t
  have hQ_tilde_bd : ‖Q_tilde_t‖ ≤ M / (1 - γ) + ‖Q₀‖ :=
    (norm_sgAuxFixedPointSeq_le hP hM hr hγ₀ hγ₁ hπ hπ_opp Q₀ t).2
  have hy_abs : |y| ≤ γ * (M / (1 - γ) + ‖Q₀‖) := by
    dsimp [y]; rw [abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left
      ((abs_sgMarginalValue_le_norm ((hπ t).isProbDist s_next) _).trans
        ((norm_le_pi_norm Q_tilde_t s_next).trans hQ_tilde_bd)) hγ₀
  have hy : y ^ 2 ≤ γ ^ 2 * (M / (1 - γ) + ‖Q₀‖) ^ 2 := by
    have hpos : 0 ≤ γ * (M / (1 - γ) + ‖Q₀‖) :=
      mul_nonneg hγ₀ (add_nonneg (div_nonneg hM (sub_pos.mpr hγ₁).le) (norm_nonneg Q₀))
    rw [← mul_pow, sq_le_sq, abs_of_nonneg hpos]
    exact hy_abs
  have hz_abs : |z| ≤ γ * ‖Q_bar_t - Q_tilde_t‖ := by
    dsimp [z]; rw [abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left
      ((abs_sgMarginalValue_le_norm ((hπ t).isProbDist s_next) _).trans
        (norm_le_pi_norm (Q_bar_t - Q_tilde_t) s_next)) hγ₀
  have hz : z ^ 2 ≤ γ ^ 2 * ‖Q_bar_t - Q_tilde_t‖ ^ 2 := by
    have hpos : 0 ≤ γ * ‖Q_bar_t - Q_tilde_t‖ := mul_nonneg hγ₀ (norm_nonneg _)
    rw [← mul_pow, sq_le_sq, abs_of_nonneg hpos]
    exact hz_abs
  linarith

/-- Stationary-limit tracking for the auxiliary Bellman sequence: if the policy pair
$(\pi_t, \pi_t^{\mathrm{opp}})$ converges to $(\pi_\infty, \pi_\infty^{\mathrm{opp}})$ and $Q_*$
is a fixed point of the limit marginal Bellman operator
$\mathcal{T}_{\pi_\infty, \pi_\infty^{\mathrm{opp}}}$, then $\widetilde{Q}_t \to Q_*$ as
$t \to \infty$. -/
theorem tendsto_sgAuxFixedPointSeq_of_policy_tendsto [Fintype S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π_seq : ℕ → Matrix S A ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    {π_opp_seq : ℕ → Matrix S B ℝ} (hπ_opp : ∀ t, IsStochasticMatrix (π_opp_seq t))
    {π_inf : Matrix S A ℝ} {π_opp_inf : Matrix S B ℝ}
    (hπ_lim : Tendsto π_seq atTop (nhds π_inf))
    (hπ_opp_lim : Tendsto π_opp_seq atTop (nhds π_opp_inf))
    {Q_star : S → A → ℝ}
    (hQ_star : sgMarginalBellmanOp P r γ π_inf π_opp_inf Q_star = Q_star)
    (Q₀ : S → A → ℝ) :
    Tendsto (sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀) atTop (nhds Q_star) := by
  let Q_tilde := sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀
  let e : ℕ → ℝ := fun t ↦
    ‖sgMarginalBellmanOp P r γ (π_seq t) (π_opp_seq t) Q_star -
      sgMarginalBellmanOp P r γ π_inf π_opp_inf Q_star‖
  have he_zero : Tendsto e atTop (nhds 0) := by
    have hcont : Continuous (fun p : Matrix S A ℝ × Matrix S B ℝ ↦
        sgMarginalBellmanOp P r γ p.1 p.2 Q_star) := by
      refine continuous_pi fun s ↦ continuous_pi fun a ↦ ?_
      simp_rw [sgMarginalBellmanOp_apply, sgMarginalValue_apply]
      fun_prop
    have hlim := (hcont.tendsto (π_inf, π_opp_inf)).comp (hπ_lim.prodMk_nhds hπ_opp_lim)
    exact tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hrec : ∀ t, ‖Q_tilde (t + 1) - Q_star‖ ≤ γ * ‖Q_tilde t - Q_star‖ + e t := by
    intro t
    have hdecomp : Q_tilde (t + 1) - Q_star =
        (sgMarginalBellmanOp P r γ (π_seq t) (π_opp_seq t) (Q_tilde t) -
          sgMarginalBellmanOp P r γ (π_seq t) (π_opp_seq t) Q_star) +
        (sgMarginalBellmanOp P r γ (π_seq t) (π_opp_seq t) Q_star -
          sgMarginalBellmanOp P r γ π_inf π_opp_inf Q_star) := by
      simp only [Q_tilde, sgAuxFixedPointSeq_succ]
      rw [sub_add_sub_cancel, hQ_star]
    rw [hdecomp]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_sgMarginalBellmanOp_sub_le hP r hγ₀ (hπ t) (hπ_opp t) (Q_tilde t) Q_star)
        le_rfl)
  have hnorm_zero : Tendsto (fun t ↦ ‖Q_tilde t - Q_star‖) atTop (nhds 0) := by
    by_cases hγ_pos : 0 < γ
    · let c_const : ℕ → ℝ := fun _ ↦ 1 - γ
      have hc₀ : ∀ n, 0 ≤ c_const n := fun _ ↦ (sub_pos.mpr hγ₁).le
      have hc₁ : ∀ n, c_const n ≤ 1 := fun _ ↦ by linarith
      have hc_div : ¬ Summable c_const := fun hsum ↦
        (sub_pos.mpr hγ₁).ne' (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
      have hrec' : ∀ n, ‖Q_tilde (n + 1) - Q_star‖ ≤
          (1 - c_const n) * ‖Q_tilde n - Q_star‖ + c_const n * (e n / (1 - γ)) := by
        intro n
        have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
        dsimp [c_const]; rw [sub_sub_cancel, mul_div_cancel₀ _ h1γ]
        exact hrec n
      refine tendsto_zero_of_contraction_perturbation
        (fun n ↦ norm_nonneg _) hc₀ (fun _ ↦ le_rfl) hc_div
        (Eventually.of_forall hc₁) (by simpa using he_zero.div_const (1 - γ)) summable_zero
        (Eventually.of_forall fun n ↦ by simpa only [add_zero] using hrec' n)
    · have hγ0 : γ = 0 := le_antisymm (not_lt.mp hγ_pos) hγ₀
      have hle_e : ∀ t, ‖Q_tilde (t + 1) - Q_star‖ ≤ e t := fun t ↦ by
        simpa [hγ0] using hrec t
      exact (tendsto_add_atTop_iff_nat 1).mp
        (squeeze_zero (fun _ ↦ norm_nonneg _) hle_e he_zero)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

/-! ### 3. Quantitative Bellman residual estimates (`\eqref{eq:proofCalc}`) -/

private lemma abs_sum_mul_matrix_sub_le [Fintype S] [Fintype B]
    {f : B → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ b, |f b| ≤ C)
    (π₁ π₂ : Matrix S B ℝ) (s : S) :
    |∑ b, f b * (π₁ s b - π₂ s b)| ≤ (Fintype.card B : ℝ) * C * ‖π₁ - π₂‖ := by
  calc
    |∑ b, f b * (π₁ s b - π₂ s b)|
      ≤ ∑ b, |f b| * |π₁ s b - π₂ s b| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ _b : B, C * ‖π₁ - π₂‖ :=
      sum_le_sum fun b _ ↦ mul_le_mul (hf b)
        (abs_apply_le_norm_table (π₁ - π₂) s b) (abs_nonneg _) hC
    _ = (Fintype.card B : ℝ) * C * ‖π₁ - π₂‖ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]; ring

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
    abs_add_le (a + b) c, abs_add_le a b]

/-- Quantitative residual bound for the distance between a limit table $Q_\infty$ and its image
under the limit marginal Bellman operator $\mathcal{T}_{\pi_\infty, \pi_\infty^{\mathrm{opp}}}$ in
terms of the approximation errors $\|Q_\infty - Q_{t+1}\|$,
$\|Q_{t+1} - \mathcal{T}_{\pi_t, \pi_t^{\mathrm{opp}}}(\widetilde{Q}_t)\|$,
$\|Q_\infty - Q_t\|$, $\|Q_t - \widetilde{Q}_t\|$, and the policy distances
$\|\pi_t^{\mathrm{opp}} - \pi_\infty^{\mathrm{opp}}\|$ and $\|\pi_t - \pi_\infty\|$. -/
theorem abs_sub_sgMarginalBellmanOp_le_proofCalc [Fintype S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {π_t π_inf : Matrix S A ℝ} (hπ_t : IsStochasticMatrix π_t) (hπ_inf : IsStochasticMatrix π_inf)
    {π_opp_t π_opp_inf : Matrix S B ℝ} (hπ_opp_t : IsStochasticMatrix π_opp_t)
    (Q_t Q_next Q_tilde_t Q_inf : S → A → ℝ) (s : S) (a : A) :
    let Q_tilde_next := sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t
    |Q_inf s a - sgMarginalBellmanOp P r γ π_inf π_opp_inf Q_inf s a| ≤
      ‖Q_inf - Q_next‖ + ‖Q_next - Q_tilde_next‖ +
        (Fintype.card B : ℝ) * (M + γ * ‖Q_inf‖) * ‖π_opp_t - π_opp_inf‖ +
        γ * (Fintype.card A : ℝ) * ‖Q_inf‖ * ‖π_t - π_inf‖ +
        γ * (‖Q_inf - Q_t‖ + ‖Q_t - Q_tilde_t‖) := by
  intro Q_tilde_next
  let T_tilde := sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t s a
  let T₁ := sgMarginalBellmanOp P r γ π_t π_opp_t Q_inf s a
  let T₂ := sgMarginalBellmanOp P r γ π_inf π_opp_t Q_inf s a
  let T_inf := sgMarginalBellmanOp P r γ π_inf π_opp_inf Q_inf s a
  have hterm1 : |Q_inf s a - Q_next s a| ≤ ‖Q_inf - Q_next‖ :=
    abs_apply_le_norm_table (Q_inf - Q_next) s a
  have hterm2 : |Q_next s a - T_tilde| ≤ ‖Q_next - Q_tilde_next‖ :=
    abs_apply_le_norm_table (Q_next - Q_tilde_next) s a
  have hterm5 : |T_tilde - T₁| ≤ γ * (‖Q_inf - Q_t‖ + ‖Q_t - Q_tilde_t‖) := by
    have hcontr : |T_tilde - T₁| ≤ γ * ‖Q_tilde_t - Q_inf‖ :=
      (abs_apply_le_norm_table
        (sgMarginalBellmanOp P r γ π_t π_opp_t Q_tilde_t -
          sgMarginalBellmanOp P r γ π_t π_opp_t Q_inf) s a).trans
        (norm_sgMarginalBellmanOp_sub_le hP r hγ₀ hπ_t hπ_opp_t Q_tilde_t Q_inf)
    have htri : ‖Q_tilde_t - Q_inf‖ ≤ ‖Q_inf - Q_t‖ + ‖Q_t - Q_tilde_t‖ := by
      rw [norm_sub_rev Q_tilde_t Q_inf]
      simpa [sub_add_sub_cancel] using norm_add_le (Q_inf - Q_t) (Q_t - Q_tilde_t)
    exact hcontr.trans (mul_le_mul_of_nonneg_left htri hγ₀)
  have hterm4 : |T₁ - T₂| ≤ γ * (Fintype.card A : ℝ) * ‖Q_inf‖ * ‖π_t - π_inf‖ := by
    dsimp only [T₁, T₂]
    simp only [sgMarginalBellmanOp_apply, ← sum_sub_distrib, ← sub_mul,
      add_sub_add_left_eq_sub, ← mul_sub]
    have hmv_diff : ∀ s' : S,
        |sgMarginalValue (π_t s') (Q_inf s') - sgMarginalValue (π_inf s') (Q_inf s')| ≤
          (Fintype.card A : ℝ) * ‖Q_inf‖ * ‖π_t - π_inf‖ := fun s' ↦ by
      simp only [sgMarginalValue_apply, ← sum_sub_distrib, ← sub_mul]
      rw [show ∑ a', (π_t s' a' - π_inf s' a') * Q_inf s' a' =
          ∑ a', Q_inf s' a' * (π_t s' a' - π_inf s' a') from sum_congr rfl fun _ _ ↦ mul_comm _ _]
      exact abs_sum_mul_matrix_sub_le (norm_nonneg Q_inf)
        (fun a' ↦ abs_apply_le_norm_table Q_inf s' a') π_t π_inf s'
    have hbd : |∑ b, (γ * ∑ s', P s a b s' *
        (sgMarginalValue (π_t s') (Q_inf s') - sgMarginalValue (π_inf s') (Q_inf s'))) *
        π_opp_t s b| ≤ γ * ((Fintype.card A : ℝ) * ‖Q_inf‖ * ‖π_t - π_inf‖) := by
      refine abs_stoch_row_sum_le hπ_opp_t (fun b ↦ ?_) s
      rw [abs_mul, abs_of_nonneg hγ₀]
      exact mul_le_mul_of_nonneg_left (abs_kernel_sum_le hP hmv_diff s a b) hγ₀
    simpa only [mul_assoc] using hbd
  have hterm3 : |T₂ - T_inf| ≤
      (Fintype.card B : ℝ) * (M + γ * ‖Q_inf‖) * ‖π_opp_t - π_opp_inf‖ := by
    dsimp only [T₂, T_inf]
    simp only [sgMarginalBellmanOp_apply, ← sum_sub_distrib, ← mul_sub]
    exact abs_sum_mul_matrix_sub_le (add_nonneg hM (mul_nonneg hγ₀ (norm_nonneg _)))
      (fun b ↦ abs_stage_add_kernel_sum_le hP hr hγ₀
        (fun s' ↦ (abs_sgMarginalValue_le_norm (hπ_inf.isProbDist s') _).trans
          (norm_le_pi_norm Q_inf s'))
        s a b)
      π_opp_t π_opp_inf s
  have h_abs : |Q_inf s a - T_inf| ≤
      |Q_inf s a - Q_next s a| + |Q_next s a - T_tilde| +
        |T_tilde - T₁| + |T₁ - T₂| + |T₂ - T_inf| := by
    rw [show Q_inf s a - T_inf = (Q_inf s a - Q_next s a) + (Q_next s a - T_tilde) +
      (T_tilde - T₁) + (T₁ - T₂) + (T₂ - T_inf) by ring]
    exact abs_add5_le _ _ _ _ _
  linarith

/-- Sharp $|S|$-free quantitative residual bound (`\eqref{eq:proofCalc}`, `main.tex` lines
453–469) for the literal $\max_{\pi \in \mathcal{P}(A)}$ marginal Bellman operator
`sgMaxMarginalBellmanOp`:
$|Q_\infty(s, a) - \mathcal{T}^{\max}_{\pi_\infty^{\mathrm{opp}}}(Q_\infty)(s, a)| \le
\|Q_\infty - Q_{t+1}\| + \|Q_{t+1} - \mathcal{T}^{\max}_{\pi_t^{\mathrm{opp}}}(\widetilde{Q}_t)\| +
|B|(M + \gamma \|Q_\infty\|)\|\pi_t^{\mathrm{opp}} - \pi_\infty^{\mathrm{opp}}\| +
\gamma(\|Q_\infty - Q_t\| + \|Q_t - \widetilde{Q}_t\|)$. -/
theorem abs_sub_sgMaxMarginalBellmanOp_le_proofCalc
    [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {r : S → A → B → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ s a b, |r s a b| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {π_opp_t π_opp_inf : Matrix S B ℝ} (hπ_opp_t : IsStochasticMatrix π_opp_t)
    (Q_t Q_next Q_tilde_t Q_inf : S → A → ℝ) (s : S) (a : A) :
    let Q_tilde_next := sgMaxMarginalBellmanOp P r γ π_opp_t Q_tilde_t
    |Q_inf s a - sgMaxMarginalBellmanOp P r γ π_opp_inf Q_inf s a| ≤
      ‖Q_inf - Q_next‖ + ‖Q_next - Q_tilde_next‖ +
        (Fintype.card B : ℝ) * (M + γ * ‖Q_inf‖) * ‖π_opp_t - π_opp_inf‖ +
        γ * (‖Q_inf - Q_t‖ + ‖Q_t - Q_tilde_t‖) := by
  intro Q_tilde_next
  let T_tilde := sgMaxMarginalBellmanOp P r γ π_opp_t Q_tilde_t s a
  let T₁ := sgMaxMarginalBellmanOp P r γ π_opp_t Q_inf s a
  let T_inf := sgMaxMarginalBellmanOp P r γ π_opp_inf Q_inf s a
  have hterm1 : |Q_inf s a - Q_next s a| ≤ ‖Q_inf - Q_next‖ :=
    abs_apply_le_norm_table (Q_inf - Q_next) s a
  have hterm2 : |Q_next s a - T_tilde| ≤ ‖Q_next - Q_tilde_next‖ :=
    abs_apply_le_norm_table (Q_next - Q_tilde_next) s a
  have hterm3 : |T_tilde - T₁| ≤ γ * (‖Q_inf - Q_t‖ + ‖Q_t - Q_tilde_t‖) := by
    have hcontr : |T_tilde - T₁| ≤ γ * ‖Q_tilde_t - Q_inf‖ :=
      abs_sgMaxAuxNoiseCondExp_le hP r hγ₀ hπ_opp_t Q_tilde_t Q_inf s a
    have htri : ‖Q_tilde_t - Q_inf‖ ≤ ‖Q_inf - Q_t‖ + ‖Q_t - Q_tilde_t‖ := by
      rw [norm_sub_rev Q_tilde_t Q_inf]
      simpa [sub_add_sub_cancel] using norm_add_le (Q_inf - Q_t) (Q_t - Q_tilde_t)
    exact hcontr.trans (mul_le_mul_of_nonneg_left htri hγ₀)
  have hterm4 : |T₁ - T_inf| ≤
      (Fintype.card B : ℝ) * (M + γ * ‖Q_inf‖) * ‖π_opp_t - π_opp_inf‖ := by
    dsimp only [T₁, T_inf]
    rw [sgMaxMarginalBellmanOp_eq_sum, sgMaxMarginalBellmanOp_eq_sum, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    exact abs_sum_mul_matrix_sub_le (add_nonneg hM (mul_nonneg hγ₀ (norm_nonneg _)))
      (fun b ↦ abs_stage_add_kernel_sum_le hP hr hγ₀
        (fun s' ↦ (abs_sgMaxMarginalValue_le_norm (Q_inf s')).trans (norm_le_pi_norm Q_inf s'))
        s a b)
      π_opp_t π_opp_inf s
  have h_abs : |Q_inf s a - T_inf| ≤
      |Q_inf s a - Q_next s a| + |Q_next s a - T_tilde| + |T_tilde - T₁| + |T₁ - T_inf| := by
    rw [show Q_inf s a - T_inf = (Q_inf s a - Q_next s a) + (Q_next s a - T_tilde) +
      (T_tilde - T₁) + (T₁ - T_inf) + 0 by ring]
    simpa using abs_add5_le (Q_inf s a - Q_next s a) (Q_next s a - T_tilde)
      (T_tilde - T₁) (T₁ - T_inf) 0
  linarith

/-! ### 4. Standing-hypothesis non-vacuity for `IsPartialInfoGameProcess` -/

/-- Non-vacuity witness for `IsPartialInfoGameProcess` on a non-degenerate two-state, two-action
discounted stochastic game ($S = A_1 = A_2 = \mathrm{Bool}$, $\gamma_1 = \gamma_2 = 1/2$) with
state-dependent stage rewards and periodic exhaustive exploration over all $(s, a^1, a^2)$
triples, showing that all standing probabilistic hypotheses (including almost-sure divergence
of every state-action step-size series and square-summability of $c_t = 1 / (t + 2)$) hold
jointly. -/
theorem exists_multiState_partial_info_qLearning_witness :
    ∃ (G : TwoPlayerStochasticGame Bool Bool Bool)
      (s_traj : ℕ → Unit → Bool) (a₁_traj : ℕ → Unit → Bool) (a₂_traj : ℕ → Unit → Bool)
      (π₁_seq : ℕ → Unit → Matrix Bool Bool ℝ) (π₂_seq : ℕ → Unit → Matrix Bool Bool ℝ)
      (c : ℕ → ℝ) (Q₁_0 : Bool → Bool → ℝ) (Q₂_0 : Bool → Bool → ℝ),
      Fintype.card Bool = 2 ∧
      G.r₁ false true true ≠ G.r₁ true false false ∧
      G.r₂ true false false ≠ G.r₂ false true true ∧
      (∀ s a₁ a₂, |G.r₁ s a₁ a₂| ≤ 1 ∧ |G.r₂ s a₁ a₂| ≤ 1) ∧
      IsPartialInfoGameProcess G (Measure.dirac ())
        s_traj a₁_traj a₂_traj π₁_seq π₂_seq c Q₁_0 Q₂_0 := by
  let G : TwoPlayerStochasticGame Bool Bool Bool :=
    { r₁ := fun s _ _ ↦ if s = false then 1 else 0
      r₂ := fun s _ _ ↦ if s = true then 1 else 0
      P := fun s _ _ s' ↦ if s' = !s then 1 else 0
      γ₁ := 1 / 2
      γ₂ := 1 / 2 }
  let s_traj : ℕ → Unit → Bool := fun t _ ↦ decide (t % 2 = 1)
  let a₁_traj : ℕ → Unit → Bool := fun t _ ↦ decide ((t / 2) % 2 = 1)
  let a₂_traj : ℕ → Unit → Bool := fun t _ ↦ decide ((t / 4) % 2 = 1)
  let π₁_seq : ℕ → Unit → Matrix Bool Bool ℝ := fun t _ ↦ sgPurePolicy (fun _ ↦ a₁_traj t ())
  let π₂_seq : ℕ → Unit → Matrix Bool Bool ℝ := fun t _ ↦ sgPurePolicy (fun _ ↦ a₂_traj t ())
  let c : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 2)
  let Q₁_0 : Bool → Bool → ℝ := fun s _ ↦ if s = false then 4 / 3 else 2 / 3
  let Q₂_0 : Bool → Bool → ℝ := fun s _ ↦ if s = true then 4 / 3 else 2 / 3
  have hP : IsMarkovGameKernel G.P := by
    rw [isMarkovGameKernel_iff]; intro a₁ a₂
    refine ⟨fun s s' ↦ by dsimp [G]; split_ifs <;> norm_num, fun s ↦ by cases s <;> simp [G]⟩
  have hc_bd : ∀ t, 0 < c t ∧ c t < 1 := fun t ↦ by
    have ht : (1 : ℝ) < (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    exact ⟨by dsimp [c]; positivity, by dsimp [c]; exact div_lt_one (by positivity) |>.mpr ht⟩
  have hc_sq : Summable (fun t ↦ c t ^ 2) := by
    have hpow : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hshift : Summable (fun t : ℕ ↦ 1 / ((t + 2 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 2).mpr hpow
    exact hshift.congr fun t ↦ by simp [c, one_div, inv_pow, Nat.cast_add]
  have hs_succ : ∀ t, s_traj (t + 1) () = !(s_traj t ()) := fun t ↦ by
    dsimp [s_traj]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [Nat.add_mod, h]
  have hQ₁_inv : ∀ t (ω : Unit),
      sgPartialInfoQSeq G.r₁ G.γ₁
        (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) u)
        (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) (fun u ↦ π₁_seq u ω) Q₁_0 t = Q₁_0 := by
    intro t ⟨⟩
    induction t with
    | zero => rw [sgPartialInfoQSeq_zero]
    | succ t ih =>
      ext s a₁
      rw [sgPartialInfoQSeq_succ, sgPartialInfoQUpdate_apply, ih, sgStepSize_apply]
      split_ifs with hhit
      · rw [show s_traj (t + 1) () = !s by rw [hs_succ t, ← hhit.1]]
        have hmv : sgMarginalValue (π₁_seq t () !s) (Q₁_0 !s) = Q₁_0 (!s) true := by
          rw [sgMarginalValue_apply, Fintype.sum_bool]
          dsimp only [π₁_seq, Q₁_0]; simp only [sgPurePolicy_apply]
          cases a₁_traj t () <;> cases s <;> norm_num
        rw [hmv]; cases s <;> cases a₁ <;> (norm_num [G, Q₁_0]; ring_nf)
      · ring
  have hQ₂_inv : ∀ t (ω : Unit),
      sgPartialInfoQSeq G.swap.r₁ G.γ₂
        (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) u)
        (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) (fun u ↦ π₂_seq u ω) Q₂_0 t = Q₂_0 := by
    intro t ⟨⟩
    induction t with
    | zero => rw [sgPartialInfoQSeq_zero]
    | succ t ih =>
      ext s a₂
      rw [sgPartialInfoQSeq_succ, sgPartialInfoQUpdate_apply, ih, sgStepSize_apply]
      split_ifs with hhit
      · rw [show s_traj (t + 1) () = !s by rw [hs_succ t, ← hhit.1]]
        have hmv : sgMarginalValue (π₂_seq t () !s) (Q₂_0 !s) = Q₂_0 (!s) true := by
          rw [sgMarginalValue_apply, Fintype.sum_bool]
          dsimp only [π₂_seq, Q₂_0]; simp only [sgPurePolicy_apply]
          cases a₂_traj t () <;> cases s <;> norm_num
        rw [hmv]
        cases s <;> cases a₂ <;> (norm_num [TwoPlayerStochasticGame.swap_r₁, G, Q₂_0]; ring_nf)
      · ring
  have hnot_harm : ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    have h := (summable_nat_add_iff 1).not.mpr Real.not_summable_one_div_natCast
    exact fun hs ↦ h (hs.congr fun k ↦ by simp [Nat.cast_add])
  have hdiv₁ : ∀ s a₁,
      ¬ Summable (fun t ↦ sgStepSize c (fun k ↦ s_traj k ()) (fun k ↦ a₁_traj k ()) t s a₁) := by
    intro s a₁ hsum
    let r0 : ℕ := (if s then 1 else 0) + 2 * (if a₁ then 1 else 0)
    have hr0_bd : r0 < 4 := by cases s <;> cases a₁ <;> decide
    have hsub : Summable (fun k : ℕ ↦
        sgStepSize c (fun m ↦ s_traj m ()) (fun m ↦ a₁_traj m ()) (4 * k + r0) s a₁) :=
      hsum.comp_injective fun _ _ hab ↦ by omega
    have hhit : ∀ k : ℕ, s_traj (4 * k + r0) () = s ∧ a₁_traj (4 * k + r0) () = a₁ := fun k ↦ by
      dsimp only [s_traj, a₁_traj]; cases s <;> cases a₁
      · exact ⟨decide_eq_false (by dsimp [r0]; omega), decide_eq_false (by dsimp [r0]; omega)⟩
      · exact ⟨decide_eq_false (by dsimp [r0]; omega), decide_eq_true (by dsimp [r0]; omega)⟩
      · exact ⟨decide_eq_true (by dsimp [r0]; omega), decide_eq_false (by dsimp [r0]; omega)⟩
      · exact ⟨decide_eq_true (by dsimp [r0]; omega), decide_eq_true (by dsimp [r0]; omega)⟩
    have hle : ∀ k : ℕ, (1 / 8 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
        sgStepSize c (fun m ↦ s_traj m ()) (fun m ↦ a₁_traj m ()) (4 * k + r0) s a₁ := fun k ↦ by
      obtain ⟨hs1, ha1⟩ := hhit k
      rw [sgStepSize_apply, ite_eq_left ⟨hs1.symm, ha1.symm⟩]; dsimp [c]
      have hden_pos : (0 : ℝ) < (4 * k + r0 : ℕ) + 2 := by positivity
      have hden_le : ((4 * k + r0 : ℕ) : ℝ) + 2 ≤ 8 * ((k : ℝ) + 1) := by
        have hr_le : (r0 : ℝ) ≤ 3 := by exact_mod_cast (by omega : r0 ≤ 3)
        push_cast; linarith
      rw [one_div_mul_one_div, one_div_le_one_div (by positivity) hden_pos]; exact hden_le
    exact hnot_harm
      (by simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsub).mul_left 8)
  have hdiv₂ : ∀ s a₂,
      ¬ Summable (fun t ↦ sgStepSize c (fun k ↦ s_traj k ()) (fun k ↦ a₂_traj k ()) t s a₂) := by
    intro s a₂ hsum
    let r0 : ℕ := (if s then 1 else 0) + 4 * (if a₂ then 1 else 0)
    have hr0_bd : r0 < 8 := by cases s <;> cases a₂ <;> decide
    have hsub : Summable (fun k : ℕ ↦
        sgStepSize c (fun m ↦ s_traj m ()) (fun m ↦ a₂_traj m ()) (8 * k + r0) s a₂) :=
      hsum.comp_injective fun _ _ hab ↦ by omega
    have hhit : ∀ k : ℕ, s_traj (8 * k + r0) () = s ∧ a₂_traj (8 * k + r0) () = a₂ := fun k ↦ by
      dsimp only [s_traj, a₂_traj]; cases s <;> cases a₂
      · exact ⟨decide_eq_false (by dsimp [r0]; omega), decide_eq_false (by dsimp [r0]; omega)⟩
      · exact ⟨decide_eq_false (by dsimp [r0]; omega), decide_eq_true (by dsimp [r0]; omega)⟩
      · exact ⟨decide_eq_true (by dsimp [r0]; omega), decide_eq_false (by dsimp [r0]; omega)⟩
      · exact ⟨decide_eq_true (by dsimp [r0]; omega), decide_eq_true (by dsimp [r0]; omega)⟩
    have hle : ∀ k : ℕ, (1 / 16 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
        sgStepSize c (fun m ↦ s_traj m ()) (fun m ↦ a₂_traj m ()) (8 * k + r0) s a₂ := fun k ↦ by
      obtain ⟨hs1, ha1⟩ := hhit k
      rw [sgStepSize_apply, ite_eq_left ⟨hs1.symm, ha1.symm⟩]; dsimp [c]
      have hden_pos : (0 : ℝ) < (8 * k + r0 : ℕ) + 2 := by positivity
      have hden_le : ((8 * k + r0 : ℕ) : ℝ) + 2 ≤ 16 * ((k : ℝ) + 1) := by
        have hr_le : (r0 : ℝ) ≤ 7 := by exact_mod_cast (by omega : r0 ≤ 7)
        push_cast; linarith
      rw [one_div_mul_one_div, one_div_le_one_div (by positivity) hden_pos]; exact hden_le
    exact hnot_harm
      (by simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsub).mul_left 16)
  refine ⟨G, s_traj, a₁_traj, a₂_traj, π₁_seq, π₂_seq, c, Q₁_0, Q₂_0,
    by decide, by norm_num [G], by norm_num [G],
    fun s _ _ ↦ ⟨by cases s <;> norm_num [G], by cases s <;> norm_num [G]⟩, ?_⟩
  rw [isPartialInfoGameProcess_iff]
  refine ⟨inferInstance, hP, by norm_num [G], by norm_num [G], by norm_num [G], by norm_num [G],
    hc_bd, hc_sq, fun _ _ ↦ .of_discrete, fun _ _ ↦ .of_discrete, fun _ _ ↦ .of_discrete,
    ?_, Filter.Eventually.of_forall fun _ ↦ ⟨hdiv₁, hdiv₂⟩,
    fun _ _ _ _ ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro t ω; dsimp only; rw [hQ₁_inv t ω, hQ₂_inv t ω]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row _ s, fun a ↦ ?_⟩
      cases s <;> cases a <;> simp [π₁_seq, Q₁_0, sgMarginalValue_apply, sgPurePolicy_apply]
    · rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row _ s, fun a ↦ ?_⟩
      cases s <;> cases a <;> simp [π₂_seq, Q₂_0, sgMarginalValue_apply, sgPurePolicy_apply]
  · intro t ω₀ a₁ a₂; dsimp only
    have hE : {ω : Unit | sgHistPrefix s_traj a₁_traj a₂_traj t ω =
        sgHistPrefix s_traj a₁_traj a₂_traj t ω₀} = Set.univ := by ext ⟨⟩; cases ω₀; simp
    rw [hE]
    by_cases ha : a₁_traj t () = a₁ ∧ a₂_traj t () = a₂
    · have hA : {ω : Unit | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂} = Set.univ := by
        ext ⟨⟩; simp [ha]
      rw [hA, Set.univ_inter, Measure.dirac_apply_of_mem (Set.mem_univ ())]
      simp [π₁_seq, π₂_seq, sgPurePolicy_apply, ha.1, ha.2]
    · have hA : {ω : Unit | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂} = ∅ := by ext ⟨⟩; simp [ha]
      rw [hA, Set.inter_empty, measure_empty, Measure.dirac_apply_of_mem (Set.mem_univ ())]
      have h0 : π₁_seq t ω₀ (s_traj t ω₀) a₁ * π₂_seq t ω₀ (s_traj t ω₀) a₂ = 0 := by
        rw [not_and_or] at ha; rcases ha with h1 | h2
        · simp [π₁_seq, sgPurePolicy_apply, Ne.symm h1]
        · simp [π₂_seq, sgPurePolicy_apply, Ne.symm h2]
      simp [h0]
  · intro t ω₀ a₁ a₂ s'; dsimp only
    have hE : {ω : Unit | sgHistPrefix s_traj a₁_traj a₂_traj t ω =
        sgHistPrefix s_traj a₁_traj a₂_traj t ω₀} = Set.univ := by ext ⟨⟩; cases ω₀; simp
    rw [hE]
    by_cases ha : a₁_traj t () = a₁ ∧ a₂_traj t () = a₂
    · have hA : {ω : Unit | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂} = Set.univ := by
        ext ⟨⟩; simp [ha]
      by_cases hs' : s_traj (t + 1) () = s'
      · have hAS : {ω : Unit | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂ ∧ s_traj (t + 1) ω = s'} =
            Set.univ := by ext ⟨⟩; simp [ha, hs']
        rw [hA, hAS, Set.univ_inter, Measure.dirac_apply_of_mem (Set.mem_univ ())]
        have hP1 : G.P (s_traj t ω₀) a₁ a₂ s' = 1 := by
          have hs_eq : s' = !(s_traj t ()) := by rw [← hs', hs_succ t]
          dsimp [G]; simp [hs_eq]
        simp [hP1]
      · have hAS : {ω : Unit | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂ ∧ s_traj (t + 1) ω = s'} =
            ∅ := by ext ⟨⟩; simp [hs']
        rw [hA, hAS, Set.inter_empty, measure_empty, Set.univ_inter,
          Measure.dirac_apply_of_mem (Set.mem_univ ())]
        have hP0 : G.P (s_traj t ω₀) a₁ a₂ s' = 0 := by
          have hs_ne : s' ≠ !(s_traj t ()) := fun h ↦ hs' (by rw [hs_succ t, h])
          dsimp [G]; simp [hs_ne]
        simp [hP0]
    · have hA : {ω : Unit | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂} = ∅ := by ext ⟨⟩; simp [ha]
      have hAS : {ω : Unit | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂ ∧ s_traj (t + 1) ω = s'} =
          ∅ := by
        ext ⟨⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ ha ⟨h.1, h.2.1⟩
      rw [hA, hAS, Set.inter_empty, measure_empty, zero_mul]

end Papers.arxiv_2302_10830
