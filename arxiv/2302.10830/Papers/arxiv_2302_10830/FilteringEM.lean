module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negash Medhin, Andrew Papanicolaou, Marwen
   Zrida, "Partial-Information Q-Learning for General Two-Player Stochastic Games",
   arXiv:2302.10830 (v1), https://arxiv.org/abs/2302.10830. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2302_10830.PartialInfoNash
public import Papers.arxiv_2302_10830.TrajectoryLaw

/-!
# Bayesian Filtering, EM Policy Estimation, and Fictitious Play (`arXiv:2302.10830v1`, Sec. 3.2)

This module formalizes Section 3.2 (lines 325–364) of Negash Medhin, Andrew Papanicolaou, and
Marwen Zrida, *"Partial-Information Q-Learning for General Two-Player Stochastic Games"*,
`arXiv:2302.10830v1`:

1. **Bayesian action filtering and iterative EM policy estimator**:
   the Bayes posterior distribution over the opponent's unobserved action given observed state
   transitions and a candidate opponent policy (linked directly to the Markov-chain conditional law
   `sgCondProb_action_eq_bayes` and conditional expected complete log-likelihood
   `sgCondIntegral_completeLogLik_eq`), state visitation counts, accumulated posterior action
   weights, nonnegativity, and the iterative Expectation-Maximization (EM) opponent policy
   estimator (`\eqref{eq:estimatedPi2}`).
2. **Expected log-likelihood, Lagrangian calculus, and EM convergence**:
   the expected complete-data log-likelihood, its state-grouped decomposition, the constrained
   Lagrangian functional, its analytic partial derivative via `HasDerivAt`, first-order stationarity
   characterization of the EM policy update (Proposition 3.2), global maximization of the expected
   complete-data log-likelihood, generalized visited-state Dempster–Laird–Rubin monotonic ascent of
   the observed-data log-likelihood (`\cite{dempster1977maximum}`), propagation of visited-state
   stochasticity and positivity invariants along `sgEMPolicyIter`, nonpositivity under Markov
   transition kernels, and existence of a finite observed log-likelihood limit.
3. **Inference-based $Q$-learning and Fictitious Play**:
   posterior-weighted step sizes, the inference-based full-information $Q$-learning update
   maximizing over Player 1's simplex (`\eqref{eq:Qhat}`), its specialization to rewards
   depending only on state and own action (`r₁_own s a₁`), empirical state-action counts, the
   fictitious-play empirical policy $\phi_t^2$ over $t' \in \{0, \dots, t\}$, and coincidence of the
   EM policy update with fictitious play under identifiable state transitions.

## Main declarations

* `Papers.arxiv_2302_10830.sgActionPosteriorDenom`,
  `Papers.arxiv_2302_10830.sgActionPosterior`,
  `Papers.arxiv_2302_10830.isProbDist_sgActionPosterior`,
  `Papers.arxiv_2302_10830.sgCondProb_action_eq_sgActionPosterior`,
  `Papers.arxiv_2302_10830.sgCondIntegral_completeLogLik_eq_sgEMExpectedLogLikelihood`.
* `Papers.arxiv_2302_10830.sgStateVisitCount`, `Papers.arxiv_2302_10830.sgEMPosteriorSum`,
  `Papers.arxiv_2302_10830.sum_sgEMPosteriorSum_eq_sgStateVisitCount`,
  `Papers.arxiv_2302_10830.sgEMPolicyUpdate`,
  `Papers.arxiv_2302_10830.sgEMPolicyUpdate_nonneg`,
  `Papers.arxiv_2302_10830.sgEMPolicyIter`,
  `Papers.arxiv_2302_10830.isProbDist_sgEMPolicyUpdate`.
* `Papers.arxiv_2302_10830.sgEMExpectedLogLikelihood`,
  `Papers.arxiv_2302_10830.sgEMTransitionLogLikelihood`,
  `Papers.arxiv_2302_10830.sgEMObservedLogLikelihood`,
  `Papers.arxiv_2302_10830.sgEMExpectedLogLikelihood_eq_add_sum`,
  `Papers.arxiv_2302_10830.sgEMLagrangian`,
  `Papers.arxiv_2302_10830.sgEMLagrangianPartialDeriv`,
  `Papers.arxiv_2302_10830.hasDerivAt_sgEMLagrangian`,
  `Papers.arxiv_2302_10830.sgEMPolicyUpdate_iff_lagrangian_stationary`,
  `Papers.arxiv_2302_10830.sgEMExpectedLogLikelihood_le_of_isProbDist`,
  `Papers.arxiv_2302_10830.sgEMObservedLogLikelihood_le_update_of_visited`,
  `Papers.arxiv_2302_10830.sgEMObservedLogLikelihood_le_update`,
  `Papers.arxiv_2302_10830.sgEMPolicyIter_visited_invariants`,
  `Papers.arxiv_2302_10830.monotone_sgEMObservedLogLikelihood_sgEMPolicyIter`,
  `Papers.arxiv_2302_10830.sgEMObservedLogLikelihood_le_zero`,
  `Papers.arxiv_2302_10830.exists_tendsto_sgEMObservedLogLikelihood_sgEMPolicyIter`.
* `Papers.arxiv_2302_10830.sgInferredStepSize`,
  `Papers.arxiv_2302_10830.sgInferredFullInfoQUpdate`,
  `Papers.arxiv_2302_10830.sgInferredFullInfoQUpdate_eq_fullInfoQLearningUpdate`,
  `Papers.arxiv_2302_10830.sgInferredFullInfoQUpdate_of_indep_opp`,
  `Papers.arxiv_2302_10830.sgFictitiousPlayCount`,
  `Papers.arxiv_2302_10830.sgFictitiousPlayPolicy`,
  `Papers.arxiv_2302_10830.isProbDist_sgFictitiousPlayPolicy`,
  `Papers.arxiv_2302_10830.sgEMPolicyUpdate_eq_sgFictitiousPlayPolicy_of_identifiable`.

## Source correspondence

* `main.tex` (`arXiv:2302.10830v1`):
  * `\eqref{eq:estimatedPi2}` (Section 3.2 and Proposition 3.2, lines 325–352):
    `Papers.arxiv_2302_10830.sgActionPosteriorDenom`,
    `Papers.arxiv_2302_10830.sgActionPosterior`,
    `Papers.arxiv_2302_10830.isProbDist_sgActionPosterior`,
    `Papers.arxiv_2302_10830.sgCondProb_action_eq_sgActionPosterior`,
    `Papers.arxiv_2302_10830.sgCondIntegral_completeLogLik_eq_sgEMExpectedLogLikelihood`,
    `Papers.arxiv_2302_10830.sgStateVisitCount`,
    `Papers.arxiv_2302_10830.sgEMPosteriorSum`,
    `Papers.arxiv_2302_10830.sum_sgEMPosteriorSum_eq_sgStateVisitCount`,
    `Papers.arxiv_2302_10830.sgEMPolicyUpdate`,
    `Papers.arxiv_2302_10830.sgEMPolicyUpdate_nonneg`,
    `Papers.arxiv_2302_10830.sgEMPolicyIter`,
    `Papers.arxiv_2302_10830.isProbDist_sgEMPolicyUpdate`,
    `Papers.arxiv_2302_10830.sgEMExpectedLogLikelihood`,
    `Papers.arxiv_2302_10830.sgEMTransitionLogLikelihood`,
    `Papers.arxiv_2302_10830.sgEMObservedLogLikelihood`,
    `Papers.arxiv_2302_10830.sgEMExpectedLogLikelihood_eq_add_sum`,
    `Papers.arxiv_2302_10830.sgEMLagrangian`,
    `Papers.arxiv_2302_10830.sgEMLagrangianPartialDeriv`,
    `Papers.arxiv_2302_10830.hasDerivAt_sgEMLagrangian`,
    `Papers.arxiv_2302_10830.sgEMPolicyUpdate_iff_lagrangian_stationary`,
    `Papers.arxiv_2302_10830.sgEMExpectedLogLikelihood_le_of_isProbDist`.
  * EM observed log-likelihood ascent and convergence (`\cite{dempster1977maximum}`,
    Section 3.2, line 337):
    `Papers.arxiv_2302_10830.sgEMObservedLogLikelihood_le_update_of_visited`,
    `Papers.arxiv_2302_10830.sgEMObservedLogLikelihood_le_update`,
    `Papers.arxiv_2302_10830.sgEMPolicyIter_visited_invariants`,
    `Papers.arxiv_2302_10830.monotone_sgEMObservedLogLikelihood_sgEMPolicyIter`,
    `Papers.arxiv_2302_10830.sgEMObservedLogLikelihood_le_zero`,
    `Papers.arxiv_2302_10830.exists_tendsto_sgEMObservedLogLikelihood_sgEMPolicyIter`.
  * `\eqref{eq:Qhat}` (Section 3.2, lines 326 and 354–364):
    `Papers.arxiv_2302_10830.sgInferredStepSize`,
    `Papers.arxiv_2302_10830.sgInferredFullInfoQUpdate`,
    `Papers.arxiv_2302_10830.sgInferredFullInfoQUpdate_eq_fullInfoQLearningUpdate`,
    `Papers.arxiv_2302_10830.sgInferredFullInfoQUpdate_of_indep_opp`,
    `Papers.arxiv_2302_10830.sgFictitiousPlayCount`,
    `Papers.arxiv_2302_10830.sgFictitiousPlayPolicy`,
    `Papers.arxiv_2302_10830.isProbDist_sgFictitiousPlayPolicy`,
    `Papers.arxiv_2302_10830.sgEMPolicyUpdate_eq_sgFictitiousPlayPolicy_of_identifiable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_10830

open Filter Finset Matrix ProbabilityTheory

variable {S A₁ A₂ : Type*}

/-! ### 1. Bayesian action filtering and iterative EM policy estimator -/

/-- Marginal state-transition likelihood denominator
$\sum_{a' \in A^2} p(s_{t'+1} \mid s_{t'}, a_{t'}^1, a')\, \pi^2(s_{t'}, a')$
for the Bayes posterior distribution over opponent actions. -/
def sgActionPosteriorDenom [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (π₂ : Matrix S A₂ ℝ)
    (s s_next : S) (a₁ : A₁) : ℝ :=
  ∑ a₂', P s a₁ a₂' s_next * π₂ s a₂'

@[simp]
lemma sgActionPosteriorDenom_apply [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (π₂ : Matrix S A₂ ℝ)
    (s s_next : S) (a₁ : A₁) :
    sgActionPosteriorDenom P π₂ s s_next a₁ = ∑ a₂', P s a₁ a₂' s_next * π₂ s a₂' := by
  rw [sgActionPosteriorDenom]

/-- Bayes posterior distribution over Player 2's unobserved action $a_{t'}^2 \in A^2$ given an
observed state transition $(s_{t'}, a_{t'}^1, s_{t'+1})$ and opponent policy prior $\pi^2$:
$$\mathbb{P}(a_{t'}^2 = a \mid \mathcal{F}_t^1 \vee \pi^2) =
\frac{p(s_{t'+1} \mid s_{t'}, a_{t'}^1, a)\, \pi^2(s_{t'}, a)}
{\sum_{a' \in A^2} p(s_{t'+1} \mid s_{t'}, a_{t'}^1, a')\, \pi^2(s_{t'}, a')}.$$ -/
noncomputable def sgActionPosterior [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (π₂ : Matrix S A₂ ℝ)
    (s s_next : S) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  (P s a₁ a₂ s_next * π₂ s a₂) / sgActionPosteriorDenom P π₂ s s_next a₁

@[simp]
lemma sgActionPosterior_apply [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (π₂ : Matrix S A₂ ℝ)
    (s s_next : S) (a₁ : A₁) (a₂ : A₂) :
    sgActionPosterior P π₂ s s_next a₁ a₂ =
      (P s a₁ a₂ s_next * π₂ s a₂) / sgActionPosteriorDenom P π₂ s s_next a₁ := by
  rw [sgActionPosterior]

lemma sgActionPosterior_nonneg [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} {π₂ : Matrix S A₂ ℝ}
    {s s_next : S} {a₁ : A₁}
    (hP : ∀ a₂, 0 ≤ P s a₁ a₂ s_next) (hπ₂ : ∀ a₂, 0 ≤ π₂ s a₂) (a₂ : A₂) :
    0 ≤ sgActionPosterior P π₂ s s_next a₁ a₂ := by
  rw [sgActionPosterior_apply]
  refine div_nonneg (mul_nonneg (hP a₂) (hπ₂ a₂)) ?_
  exact sum_nonneg fun a₂' _ ↦ mul_nonneg (hP a₂') (hπ₂ a₂')

/-- Whenever the transition probabilities and policy weights at $(s, a_1, s_{\mathrm{next}})$ are
nonnegative and the marginal transition likelihood denominator
`sgActionPosteriorDenom P π₂ s s_next a₁` is strictly positive,
`sgActionPosterior P π₂ s s_next a₁` is a valid probability distribution on $A^2$. -/
theorem isProbDist_sgActionPosterior [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} {π₂ : Matrix S A₂ ℝ}
    {s s_next : S} {a₁ : A₁}
    (hP : ∀ a₂, 0 ≤ P s a₁ a₂ s_next) (hπ₂ : ∀ a₂, 0 ≤ π₂ s a₂)
    (hdenom : 0 < sgActionPosteriorDenom P π₂ s s_next a₁) :
    IsProbDist (sgActionPosterior P π₂ s s_next a₁) := by
  rw [isProbDist_iff]
  refine ⟨sgActionPosterior_nonneg hP hπ₂, ?_⟩
  simp only [sgActionPosterior_apply, ← sum_div]
  exact div_self hdenom.ne'

/-- Link between the Markov-chain path law `sgGamePathLaw` conditional probability of Player 2's
action given Player 1's observation event `sgPlayer1ObsEvent` and `sgActionPosterior`. -/
theorem sgCondProb_action_eq_sgActionPosterior
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A₁] [DiscreteMeasurableSpace A₁]
    [MeasurableSpace A₂] [DiscreteMeasurableSpace A₂]
    (P : S → A₁ → A₂ → S → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁)
    (hobs : 0 < (sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀) (sgPlayer1ObsEvent t s_obs a₁_obs))
    (k : Fin t) (a : A₂) :
    (sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀)[{ω | (ω ↑k.castSucc).2.2 = a} |
      sgPlayer1ObsEvent t s_obs a₁_obs].toReal =
      sgActionPosterior P π₂ (s_obs k.castSucc) (s_obs k.succ) (a₁_obs k) a := by
  rw [sgCondProb_action_eq_bayes P π₁ π₂ hP hπ₁ hπ₂ s₀ t s_obs a₁_obs hobs k a,
    sgActionPosterior_apply, sgActionPosteriorDenom_apply]

/-- State visitation count $N_t(s) = \sum_{t'=0}^{t-1} \mathbf{1}_{\{s_{t'} = s\}}$ along a state
trajectory `s_traj` up to time horizon $t$. -/
def sgStateVisitCount [DecidableEq S] (s_traj : ℕ → S) (t : ℕ) (s : S) : ℝ :=
  ∑ t' ∈ range t, if s_traj t' = s then (1 : ℝ) else 0

@[simp]
lemma sgStateVisitCount_apply [DecidableEq S] (s_traj : ℕ → S) (t : ℕ) (s : S) :
    sgStateVisitCount s_traj t s =
      ∑ t' ∈ range t, if s_traj t' = s then (1 : ℝ) else 0 := by
  rw [sgStateVisitCount]

lemma sgStateVisitCount_nonneg [DecidableEq S] (s_traj : ℕ → S) (t : ℕ) (s : S) :
    0 ≤ sgStateVisitCount s_traj t s := by
  rw [sgStateVisitCount_apply]
  refine sum_nonneg fun t' _ ↦ ?_
  split_ifs <;> norm_num

/-- Accumulated posterior action weight
$$W_t(s, a; \widehat{\pi}_t^{2,\ell}) = \sum_{t'=0}^{t-1}
\mathbb{P}(a_{t'}^2 = a \mid \mathcal{F}_t^1 \vee \widehat{\pi}_t^{2,\ell})\,
\mathbf{1}_{\{s_{t'} = s\}}$$
at state $s$ and opponent action $a$ up to time horizon $t$. -/
noncomputable def sgEMPosteriorSum [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr : Matrix S A₂ ℝ) (s : S) (a₂ : A₂) : ℝ :=
  ∑ t' ∈ range t,
    if s_traj t' = s then
      sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂
    else 0

@[simp]
lemma sgEMPosteriorSum_apply [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr : Matrix S A₂ ℝ) (s : S) (a₂ : A₂) :
    sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ =
      ∑ t' ∈ range t,
        if s_traj t' = s then
          sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂
        else 0 := by
  rw [sgEMPosteriorSum]

lemma sgEMPosteriorSum_nonneg [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s')
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_curr : Matrix S A₂ ℝ} (hπ₂ : ∀ s a₂, 0 ≤ π₂_curr s a₂) (s : S) (a₂ : A₂) :
    0 ≤ sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ := by
  rw [sgEMPosteriorSum_apply]
  refine sum_nonneg fun t' _ ↦ ?_
  split_ifs
  · exact sgActionPosterior_nonneg (fun a ↦ hP _ _ a _) (fun a ↦ hπ₂ _ a) a₂
  · exact le_rfl

/-- Summing the accumulated posterior weights $W_t(s, a; \widehat{\pi}_t^{2,\ell})$ over $a \in A^2$
yields the state visitation count $N_t(s)$ whenever the transition probabilities and policy weights
are nonnegative and the marginal transition likelihood denominators at visits to $s$ are strictly
positive. -/
theorem sum_sgEMPosteriorSum_eq_sgStateVisitCount [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} {s_traj : ℕ → S} {a₁_traj : ℕ → A₁}
    {t : ℕ} {π₂_curr : Matrix S A₂ ℝ} {s : S}
    (hP : ∀ t' ∈ range t, s_traj t' = s →
      ∀ a₂, 0 ≤ P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1)))
    (hπ₂ : ∀ a₂, 0 ≤ π₂_curr s a₂)
    (hdenom : ∀ t' ∈ range t, s_traj t' = s →
      0 < sgActionPosteriorDenom P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) :
    ∑ a₂, sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ =
      sgStateVisitCount s_traj t s := by
  simp only [sgEMPosteriorSum_apply, sgStateVisitCount_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t' ht' ↦ ?_
  by_cases hs : s_traj t' = s
  · have hprob := isProbDist_sgActionPosterior (hP t' ht' hs)
      (fun a₂ ↦ by simpa [hs] using hπ₂ a₂) (hdenom t' ht' hs)
    simpa only [hs, ↓reduceIte] using hprob.sum_eq_one
  · simp [hs]

/-- One-step Expectation-Maximization (EM) opponent policy update:
$$\widehat{\pi}_t^{2, \ell+1}(s, a) =
\frac{1}{\sum_{t'=0}^{t-1} \mathbf{1}_{\{s_{t'} = s\}}}
\sum_{t'=0}^{t-1} \mathbb{P}(a_{t'}^2 = a \mid \mathcal{F}_t^1 \vee \widehat{\pi}_t^{2,\ell})\,
\mathbf{1}_{\{s_{t'} = s\}}.$$ -/
noncomputable def sgEMPolicyUpdate [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr : Matrix S A₂ ℝ) : Matrix S A₂ ℝ :=
  Matrix.of fun s a₂ ↦
    sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ / sgStateVisitCount s_traj t s

@[simp]
lemma sgEMPolicyUpdate_apply [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr : Matrix S A₂ ℝ) (s : S) (a₂ : A₂) :
    sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr s a₂ =
      sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ / sgStateVisitCount s_traj t s := by
  rw [sgEMPolicyUpdate, Matrix.of_apply]

/-- For every state $s \in S$ (visited or unvisited) and opponent action $a^2 \in A^2$, the EM
policy update $\widehat{\pi}_t^{2,\ell+1}(s, a^2)$ is nonnegative whenever $P \ge 0$ and
$\pi^2 \ge 0$. -/
lemma sgEMPolicyUpdate_nonneg [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : ∀ s' a₁ a₂ s'', 0 ≤ P s' a₁ a₂ s'')
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_curr : Matrix S A₂ ℝ} (hπ₂ : ∀ s' a₂, 0 ≤ π₂_curr s' a₂) (s : S) (a₂ : A₂) :
    0 ≤ sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr s a₂ := by
  rw [sgEMPolicyUpdate_apply]
  exact div_nonneg (sgEMPosteriorSum_nonneg hP s_traj a₁_traj t hπ₂ s a₂)
    (sgStateVisitCount_nonneg s_traj t s)

/-- Multi-step Expectation-Maximization (EM) policy iteration
$\ell \mapsto \widehat{\pi}_t^{2,\ell}$ at fixed time horizon $t$ starting from an initial policy
estimate `π₂_init`. -/
noncomputable def sgEMPolicyIter [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_init : Matrix S A₂ ℝ) : ℕ → Matrix S A₂ ℝ
  | 0 => π₂_init
  | ℓ + 1 => sgEMPolicyUpdate P s_traj a₁_traj t (sgEMPolicyIter P s_traj a₁_traj t π₂_init ℓ)

@[simp]
lemma sgEMPolicyIter_zero [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_init : Matrix S A₂ ℝ) :
    sgEMPolicyIter P s_traj a₁_traj t π₂_init 0 = π₂_init := by
  rw [sgEMPolicyIter]

@[simp]
lemma sgEMPolicyIter_succ [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_init : Matrix S A₂ ℝ) (ℓ : ℕ) :
    sgEMPolicyIter P s_traj a₁_traj t π₂_init (ℓ + 1) =
      sgEMPolicyUpdate P s_traj a₁_traj t (sgEMPolicyIter P s_traj a₁_traj t π₂_init ℓ) := by
  rw [sgEMPolicyIter]

/-- At any visited state $s \in S$ ($N_t(s) > 0$) with nonnegative transition probabilities,
nonnegative current policy weights, and strictly positive marginal transition likelihood
denominators, the EM update row $\widehat{\pi}_t^{2,\ell+1}(s)$ is a valid probability distribution
on $A^2$. -/
theorem isProbDist_sgEMPolicyUpdate [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} {s_traj : ℕ → S} {a₁_traj : ℕ → A₁}
    {t : ℕ} {π₂_curr : Matrix S A₂ ℝ} {s : S}
    (hP : ∀ s' a₁ a₂ s'', 0 ≤ P s' a₁ a₂ s'')
    (hπ₂ : ∀ s' a₂, 0 ≤ π₂_curr s' a₂)
    (hvisit : 0 < sgStateVisitCount s_traj t s)
    (hdenom : ∀ t' ∈ range t, s_traj t' = s →
      0 < sgActionPosteriorDenom P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) :
    IsProbDist (sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr s) := by
  rw [isProbDist_iff]
  refine ⟨fun a₂ ↦ div_nonneg (sgEMPosteriorSum_nonneg hP s_traj a₁_traj t hπ₂ s a₂) hvisit.le, ?_⟩
  simp only [sgEMPolicyUpdate_apply, ← sum_div]
  rw [sum_sgEMPosteriorSum_eq_sgStateVisitCount
    (fun _ _ _ a₂ ↦ hP _ _ a₂ _) (fun a₂ ↦ hπ₂ s a₂) hdenom]
  exact div_self hvisit.ne'

/-! ### 2. Expected log-likelihood, Lagrangian calculus, and monotonic ascent -/

/-- Expected complete-data log-likelihood $L(\widehat{\pi}_t^{2,\ell}, \pi^2)$ of a candidate
opponent policy $\pi^2$ under the posterior action distribution induced by
$\widehat{\pi}_t^{2,\ell}$:
$$L(\widehat{\pi}_t^{2,\ell}, \pi^2) =
\sum_{t'=0}^{t-1} \sum_{a \in A^2}
\left(\log p(s_{t'+1} \mid s_{t'}, a_{t'}^1, a) + \log \pi^2(s_{t'}, a)\right)
\mathbb{P}(a_{t'}^2 = a \mid \mathcal{F}_t^1 \vee \widehat{\pi}_t^{2,\ell}).$$ -/
noncomputable def sgEMExpectedLogLikelihood [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr π₂ : Matrix S A₂ ℝ) : ℝ :=
  ∑ t' ∈ range t, ∑ a₂ : A₂,
    (Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) +
      Real.log (π₂ (s_traj t') a₂)) *
    sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂

@[simp]
lemma sgEMExpectedLogLikelihood_apply [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr π₂ : Matrix S A₂ ℝ) :
    sgEMExpectedLogLikelihood P s_traj a₁_traj t π₂_curr π₂ =
      ∑ t' ∈ range t, ∑ a₂ : A₂,
        (Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) +
          Real.log (π₂ (s_traj t') a₂)) *
        sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂ := by
  rw [sgEMExpectedLogLikelihood]

/-- Link between the Markov-chain conditional integral of the complete-data log-likelihood
`sgCondIntegral_completeLogLik_eq` and `sgEMExpectedLogLikelihood`. -/
theorem sgCondIntegral_completeLogLik_eq_sgEMExpectedLogLikelihood
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A₁] [DiscreteMeasurableSpace A₁]
    [MeasurableSpace A₂] [DiscreteMeasurableSpace A₂]
    (P : S → A₁ → A₂ → S → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ π₂' : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (hobs : 0 < (sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀)
      (sgPlayer1ObsEvent t (fun i : Fin (t + 1) ↦ s_traj i.1) (fun k : Fin t ↦ a₁_traj k.1))) :
    let s_obs : Fin (t + 1) → S := fun i ↦ s_traj i.1
    let a₁_obs : Fin t → A₁ := fun k ↦ a₁_traj k.1
    let μ := sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀
    let E := sgPlayer1ObsEvent t s_obs a₁_obs
    ∫ ω : ℕ → S × A₁ × A₂,
        (∑ k : Fin t,
          (Real.log (P (s_obs k.castSucc) (a₁_obs k) (ω ↑k.castSucc).2.2 (s_obs k.succ)) +
            Real.log (π₂' (s_obs k.castSucc) (ω ↑k.castSucc).2.2))) ∂μ[|E] =
      sgEMExpectedLogLikelihood P s_traj a₁_traj t π₂ π₂' := by
  intro s_obs a₁_obs μ E
  rw [sgCondIntegral_completeLogLik_eq P π₁ π₂ π₂' hP hπ₁ hπ₂ s₀ t s_obs a₁_obs]
  simp_rw [sgCondProb_action_eq_sgActionPosterior P π₁ π₂ hP hπ₁ hπ₂ s₀ t s_obs a₁_obs hobs]
  rw [sgEMExpectedLogLikelihood_apply]
  dsimp only [s_obs, a₁_obs]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [← Fin.sum_univ_eq_sum_range]

/-- Transition-kernel component of the expected complete-data log-likelihood (independent of the
candidate policy $\pi^2$). -/
noncomputable def sgEMTransitionLogLikelihood [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr : Matrix S A₂ ℝ) : ℝ :=
  ∑ t' ∈ range t, ∑ a₂ : A₂,
    Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) *
    sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂

@[simp]
lemma sgEMTransitionLogLikelihood_apply [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr : Matrix S A₂ ℝ) :
    sgEMTransitionLogLikelihood P s_traj a₁_traj t π₂_curr =
      ∑ t' ∈ range t, ∑ a₂ : A₂,
        Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) *
        sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂ := by
  rw [sgEMTransitionLogLikelihood]

/-- Observed-data log-likelihood of a candidate opponent policy $\pi^2$ along the observed sequence
$(s_{t'}, a_{t'}^1, s_{t'+1})_{t'=0}^{t-1}$:
$$L_{\mathrm{obs}}(\pi^2) = \sum_{t'=0}^{t-1} \log \sum_{a \in A^2}
p(s_{t'+1} \mid s_{t'}, a_{t'}^1, a)\, \pi^2(s_{t'}, a).$$ -/
noncomputable def sgEMObservedLogLikelihood [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂ : Matrix S A₂ ℝ) : ℝ :=
  ∑ t' ∈ range t,
    Real.log (sgActionPosteriorDenom P π₂ (s_traj t') (s_traj (t' + 1)) (a₁_traj t'))

@[simp]
lemma sgEMObservedLogLikelihood_apply [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂ : Matrix S A₂ ℝ) :
    sgEMObservedLogLikelihood P s_traj a₁_traj t π₂ =
      ∑ t' ∈ range t,
        Real.log (sgActionPosteriorDenom P π₂ (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) := by
  rw [sgEMObservedLogLikelihood]

/-- Exact state-grouped decomposition of the expected complete-data log-likelihood into the
transition-kernel log-likelihood plus the state-action sum weighted by the accumulated posterior
weights:
$$L(\widehat{\pi}_t^{2,\ell}, \pi^2) = L_{\mathrm{trans}}(\widehat{\pi}_t^{2,\ell}) +
\sum_{s \in S} \sum_{a \in A^2} W_t(s, a; \widehat{\pi}_t^{2,\ell}) \log \pi^2(s, a).$$ -/
theorem sgEMExpectedLogLikelihood_eq_add_sum [Fintype S] [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr π₂ : Matrix S A₂ ℝ) :
    sgEMExpectedLogLikelihood P s_traj a₁_traj t π₂_curr π₂ =
      sgEMTransitionLogLikelihood P s_traj a₁_traj t π₂_curr +
        ∑ s : S, ∑ a₂ : A₂,
          sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ * Real.log (π₂ s a₂) := by
  simp only [sgEMExpectedLogLikelihood_apply, sgEMTransitionLogLikelihood_apply,
    add_mul, sum_add_distrib]
  refine congrArg (sgEMTransitionLogLikelihood P s_traj a₁_traj t π₂_curr + ·) ?_
  have h1 :
      (∑ s : S, ∑ a₂ : A₂,
          sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ * Real.log (π₂ s a₂)) =
        ∑ t' ∈ range t, ∑ a₂ : A₂, ∑ s : S,
          (if s_traj t' = s then
            sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂ *
              Real.log (π₂ s a₂)
          else 0) := by
    simp only [sgEMPosteriorSum_apply, sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [h1]
  refine sum_congr rfl fun t' _ ↦ sum_congr rfl fun a₂ _ ↦ ?_
  simp [mul_comm]

/-- Lagrangian functional $\mathcal{L}(\pi^2, \lambda)$ for constrained maximization of
$L(\widehat{\pi}_t^{2,\ell}, \pi^2)$ subject to $\sum_{a \in A^2} \pi^2(s, a) = 1$ for each
$s \in S$:
$$\mathcal{L}(\pi^2, \lambda) = L(\widehat{\pi}_t^{2,\ell}, \pi^2) +
\sum_{s \in S} \lambda(s)\left(\sum_{a \in A^2} \pi^2(s, a) - 1\right).$$ -/
noncomputable def sgEMLagrangian [Fintype S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr π₂ : Matrix S A₂ ℝ) (lam : S → ℝ) : ℝ :=
  sgEMExpectedLogLikelihood P s_traj a₁_traj t π₂_curr π₂ +
    ∑ s : S, lam s * ((∑ a₂ : A₂, π₂ s a₂) - 1)

@[simp]
lemma sgEMLagrangian_apply [Fintype S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr π₂ : Matrix S A₂ ℝ) (lam : S → ℝ) :
    sgEMLagrangian P s_traj a₁_traj t π₂_curr π₂ lam =
      sgEMExpectedLogLikelihood P s_traj a₁_traj t π₂_curr π₂ +
        ∑ s : S, lam s * ((∑ a₂ : A₂, π₂ s a₂) - 1) := by
  rw [sgEMLagrangian]

/-- Partial derivative of the Lagrangian functional with respect to $\pi^2(s, a)$:
$$\frac{\partial}{\partial \pi^2(s, a)} \mathcal{L}(\pi^2, \lambda) =
\frac{W_t(s, a; \widehat{\pi}_t^{2,\ell})}{\pi^2(s, a)} + \lambda(s).$$ -/
noncomputable def sgEMLagrangianPartialDeriv [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr π₂ : Matrix S A₂ ℝ) (lam : S → ℝ) (s : S) (a₂ : A₂) : ℝ :=
  sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ / π₂ s a₂ + lam s

@[simp]
lemma sgEMLagrangianPartialDeriv_apply [DecidableEq S] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (t : ℕ) (π₂_curr π₂ : Matrix S A₂ ℝ) (lam : S → ℝ) (s : S) (a₂ : A₂) :
    sgEMLagrangianPartialDeriv P s_traj a₁_traj t π₂_curr π₂ lam s a₂ =
      sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ / π₂ s a₂ + lam s := by
  rw [sgEMLagrangianPartialDeriv]

/-- Coordinate derivative of the EM Lagrangian functional `sgEMLagrangian` with respect to
the single entry $\pi^2(s, a^2)$ at any strictly positive value $\pi^2(s, a^2) > 0$. -/
theorem hasDerivAt_sgEMLagrangian [Fintype S] [DecidableEq S] [Fintype A₂] [DecidableEq A₂]
    (P : S → A₁ → A₂ → S → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    (π₂_curr π₂ : Matrix S A₂ ℝ) (lam : S → ℝ) (s : S) (a₂ : A₂)
    (hpos : 0 < π₂ s a₂) :
    HasDerivAt
      (fun x : ℝ ↦ sgEMLagrangian P s_traj a₁_traj t π₂_curr
        (Matrix.of (Function.update π₂ s (Function.update (π₂ s) a₂ x))) lam)
      (sgEMLagrangianPartialDeriv P s_traj a₁_traj t π₂_curr π₂ lam s a₂)
      (π₂ s a₂) := by
  let W := sgEMPosteriorSum P s_traj a₁_traj t π₂_curr
  let C_log : ℝ :=
    sgEMTransitionLogLikelihood P s_traj a₁_traj t π₂_curr +
      (∑ s' ∈ univ.erase s, ∑ a₂' : A₂, W s' a₂' * Real.log (π₂ s' a₂')) +
      ∑ a₂' ∈ univ.erase a₂, W s a₂' * Real.log (π₂ s a₂')
  let C_con : ℝ :=
    lam s * ((∑ a₂' ∈ univ.erase a₂, π₂ s a₂') - 1) +
      ∑ s' ∈ univ.erase s, lam s' * ((∑ a₂' : A₂, π₂ s' a₂') - 1)
  have hfun_eq : ∀ x : ℝ,
      sgEMLagrangian P s_traj a₁_traj t π₂_curr
        (Matrix.of (Function.update π₂ s (Function.update (π₂ s) a₂ x))) lam =
        (C_log + C_con) + W s a₂ * Real.log x + lam s * x := by
    intro x
    let π_x : Matrix S A₂ ℝ :=
      Matrix.of (Function.update π₂ s (Function.update (π₂ s) a₂ x))
    have hx_self : π_x s a₂ = x := by
      dsimp only [π_x]
      exact (congr_fun (Function.update_self (f := (π₂ : S → A₂ → ℝ)) s _) a₂).trans
        (Function.update_self a₂ x (π₂ s))
    have hx_same : ∀ a₂' ≠ a₂, π_x s a₂' = π₂ s a₂' := by
      intro a₂' hne
      dsimp only [π_x]
      exact (congr_fun (Function.update_self (f := (π₂ : S → A₂ → ℝ)) s _) a₂').trans
        (Function.update_of_ne hne x (π₂ s))
    have hx_other : ∀ s' ≠ s, ∀ a₂', π_x s' a₂' = π₂ s' a₂' := by
      intro s' hne a₂'
      dsimp only [π_x]
      exact congr_fun (Function.update_of_ne (f := (π₂ : S → A₂ → ℝ)) hne _) a₂'
    rw [sgEMLagrangian_apply, sgEMExpectedLogLikelihood_eq_add_sum]
    have hsum1 :
        (∑ s' : S, ∑ a₂' : A₂, W s' a₂' * Real.log (π_x s' a₂')) =
          W s a₂ * Real.log x +
            (∑ s' ∈ univ.erase s, ∑ a₂' : A₂, W s' a₂' * Real.log (π₂ s' a₂')) +
            ∑ a₂' ∈ univ.erase a₂, W s a₂' * Real.log (π₂ s a₂') := by
      rw [← Finset.add_sum_erase univ _ (mem_univ s)]
      have hother1 :
          (∑ s' ∈ univ.erase s, ∑ a₂' : A₂, W s' a₂' * Real.log (π_x s' a₂')) =
            ∑ s' ∈ univ.erase s, ∑ a₂' : A₂, W s' a₂' * Real.log (π₂ s' a₂') := by
        refine sum_congr rfl fun s' hs' ↦ sum_congr rfl fun a₂' _ ↦ ?_
        rw [hx_other s' (mem_erase.mp hs').1 a₂']
      have hsame1 :
          (∑ a₂' : A₂, W s a₂' * Real.log (π_x s a₂')) =
            W s a₂ * Real.log x + ∑ a₂' ∈ univ.erase a₂, W s a₂' * Real.log (π₂ s a₂') := by
        rw [← Finset.add_sum_erase univ _ (mem_univ a₂), hx_self]
        refine congrArg (W s a₂ * Real.log x + ·) (sum_congr rfl fun a₂' ha₂' ↦ ?_)
        rw [hx_same a₂' (mem_erase.mp ha₂').1]
      rw [hother1, hsame1]; ring
    have hsum2 :
        (∑ s' : S, lam s' * ((∑ a₂' : A₂, π_x s' a₂') - 1)) = lam s * x + C_con := by
      rw [← Finset.add_sum_erase univ _ (mem_univ s)]
      have hother2 :
          (∑ s' ∈ univ.erase s, lam s' * ((∑ a₂' : A₂, π_x s' a₂') - 1)) =
            ∑ s' ∈ univ.erase s, lam s' * ((∑ a₂' : A₂, π₂ s' a₂') - 1) := by
        refine sum_congr rfl fun s' hs' ↦ congrArg (fun z ↦ lam s' * (z - 1)) ?_
        exact sum_congr rfl fun a₂' _ ↦ hx_other s' (mem_erase.mp hs').1 a₂'
      have hsame2 :
          (∑ a₂' : A₂, π_x s a₂') = x + ∑ a₂' ∈ univ.erase a₂, π₂ s a₂' := by
        rw [← Finset.add_sum_erase univ _ (mem_univ a₂), hx_self]
        exact congrArg (x + ·) (sum_congr rfl fun a₂' ha₂' ↦ hx_same a₂' (mem_erase.mp ha₂').1)
      rw [hother2, hsame2]; dsimp only [C_con]; ring
    rw [hsum1, hsum2]; dsimp only [C_log]; ring
  simp_rw [hfun_eq]
  have hd_log : HasDerivAt (fun x : ℝ ↦ W s a₂ * Real.log x) (W s a₂ * (π₂ s a₂)⁻¹) (π₂ s a₂) :=
    (Real.hasDerivAt_log hpos.ne').const_mul (W s a₂)
  have hd_lin : HasDerivAt (fun x : ℝ ↦ lam s * x) (lam s * 1) (π₂ s a₂) :=
    (hasDerivAt_id (π₂ s a₂)).const_mul (lam s)
  have hd_tot := ((hasDerivAt_const (π₂ s a₂) (C_log + C_con)).add hd_log).add hd_lin
  convert hd_tot using 1
  rw [sgEMLagrangianPartialDeriv_apply, div_eq_mul_inv]
  ring

/-- At any visited state $s \in S$ ($N_t(s) > 0$), a strictly positive probability distribution
$\pi^2(s) \in \mathcal{P}(A^2)$ satisfies the first-order Lagrangian stationarity condition
$\frac{\partial}{\partial \pi^2(s, a)} \mathcal{L}(\pi^2, \lambda) = 0$ for all $a \in A^2$
if and only if $\lambda(s) = -N_t(s)$ and $\pi^2(s, a) = \widehat{\pi}_t^{2,\ell+1}(s, a)$
is given by the EM policy update for all $a \in A^2$. -/
theorem sgEMPolicyUpdate_iff_lagrangian_stationary [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} {s_traj : ℕ → S} {a₁_traj : ℕ → A₁}
    {t : ℕ} {π₂_curr π₂ : Matrix S A₂ ℝ} {lam : S → ℝ} {s : S}
    (hP : ∀ t' ∈ range t, s_traj t' = s →
      ∀ a₂, 0 ≤ P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1)))
    (hπ₂_curr : ∀ a₂, 0 ≤ π₂_curr s a₂)
    (hvisit : 0 < sgStateVisitCount s_traj t s)
    (hdenom : ∀ t' ∈ range t, s_traj t' = s →
      0 < sgActionPosteriorDenom P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t'))
    (hprob : IsProbDist (π₂ s))
    (hpos : ∀ a₂, 0 < π₂ s a₂) :
    (∀ a₂, sgEMLagrangianPartialDeriv P s_traj a₁_traj t π₂_curr π₂ lam s a₂ = 0) ↔
      lam s = -sgStateVisitCount s_traj t s ∧
        ∀ a₂, π₂ s a₂ = sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr s a₂ := by
  have hsumW := sum_sgEMPosteriorSum_eq_sgStateVisitCount hP hπ₂_curr hdenom
  constructor
  · intro hstat
    have hmul : ∀ a₂,
        sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ = -lam s * π₂ s a₂ := by
      intro a₂
      have ha := hstat a₂
      rw [sgEMLagrangianPartialDeriv_apply] at ha
      have hne : π₂ s a₂ ≠ 0 := (hpos a₂).ne'
      have hdiv : sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ / π₂ s a₂ = -lam s := by
        linarith
      exact (div_eq_iff hne).mp hdiv
    have hlam : lam s = -sgStateVisitCount s_traj t s := by
      have hsum_eq :
          ∑ a₂, sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ =
            ∑ a₂, (-lam s * π₂ s a₂) :=
        sum_congr rfl fun a₂ _ ↦ hmul a₂
      rw [hsumW, ← mul_sum, hprob.sum_eq_one, mul_one] at hsum_eq
      linarith
    refine ⟨hlam, fun a₂ ↦ ?_⟩
    have ha := hmul a₂
    rw [hlam, neg_neg] at ha
    rw [sgEMPolicyUpdate_apply, ha, mul_div_cancel_left₀ _ hvisit.ne']
  · rintro ⟨hlam, hπ_eq⟩ a₂
    rw [sgEMLagrangianPartialDeriv_apply, hπ_eq a₂, sgEMPolicyUpdate_apply, hlam]
    have hW_pos : 0 < sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ := by
      have hπa := hpos a₂
      rw [hπ_eq a₂, sgEMPolicyUpdate_apply] at hπa
      exact (div_pos_iff_of_pos_right hvisit).mp hπa
    rw [div_div_cancel₀ hW_pos.ne']
    ring

/-- For every candidate opponent policy $\pi^2$ whose rows at visited states are probability
distributions in $\mathcal{P}(A^2)$ assigning positive probability wherever the accumulated
posterior weight is positive, the EM policy update $\widehat{\pi}_t^{2,\ell+1}$ maximizes the
expected complete-data log-likelihood:
$$L(\widehat{\pi}_t^{2,\ell}, \pi^2) \le
L(\widehat{\pi}_t^{2,\ell}, \widehat{\pi}_t^{2,\ell+1}).$$ -/
theorem sgEMExpectedLogLikelihood_le_of_isProbDist [Finite S] [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s')
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_curr π₂ : Matrix S A₂ ℝ} (hπ₂_curr : ∀ s a₂, 0 ≤ π₂_curr s a₂)
    (hdenom : ∀ t' ∈ range t,
      0 < sgActionPosteriorDenom P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t'))
    (hprob : ∀ s, 0 < sgStateVisitCount s_traj t s → IsProbDist (π₂ s))
    (hpos : ∀ s a₂, 0 < sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ → 0 < π₂ s a₂) :
    sgEMExpectedLogLikelihood P s_traj a₁_traj t π₂_curr π₂ ≤
      sgEMExpectedLogLikelihood P s_traj a₁_traj t π₂_curr
        (sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr) := by
  let _ : Fintype S := Fintype.ofFinite S
  let π_em := sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr
  rw [sgEMExpectedLogLikelihood_eq_add_sum, sgEMExpectedLogLikelihood_eq_add_sum]
  have hsum :
      ∑ s : S, ∑ a₂ : A₂, sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ * Real.log (π₂ s a₂) ≤
        ∑ s : S, ∑ a₂ : A₂,
          sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ * Real.log (π_em s a₂) := by
    refine sum_le_sum fun s _ ↦ ?_
    by_cases hvisit : 0 < sgStateVisitCount s_traj t s
    · have hW_nonneg : ∀ a₂, 0 ≤ sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ :=
        sgEMPosteriorSum_nonneg hP s_traj a₁_traj t hπ₂_curr s
      have hsumW : ∑ a₂, sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ =
          sgStateVisitCount s_traj t s :=
        sum_sgEMPosteriorSum_eq_sgStateVisitCount
          (fun _ _ _ a₂ ↦ hP _ _ a₂ _) (fun a₂ ↦ hπ₂_curr s a₂) (fun t' ht' _ ↦ hdenom t' ht')
      have hterm_le : ∀ a₂ : A₂,
          sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ * Real.log (π₂ s a₂) -
            sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ * Real.log (π_em s a₂) ≤
          sgStateVisitCount s_traj t s * π₂ s a₂ -
            sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ := by
        intro a₂
        rcases (hW_nonneg a₂).eq_or_lt with hW0 | hW_pos
        · rw [← hW0]
          simp only [zero_mul, sub_zero]
          exact mul_nonneg hvisit.le ((hprob s hvisit).nonneg a₂)
        · have hπ_em_pos : 0 < π_em s a₂ := div_pos hW_pos hvisit
          have hπ_pos : 0 < π₂ s a₂ := hpos s a₂ hW_pos
          have hratio_pos : 0 < π₂ s a₂ / π_em s a₂ := div_pos hπ_pos hπ_em_pos
          have hlog : Real.log (π₂ s a₂) - Real.log (π_em s a₂) ≤ π₂ s a₂ / π_em s a₂ - 1 := by
            rw [← Real.log_div hπ_pos.ne' hπ_em_pos.ne']
            exact Real.log_le_sub_one_of_pos hratio_pos
          have hmul := mul_le_mul_of_nonneg_left hlog hW_pos.le
          have hrhs :
              sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ * (π₂ s a₂ / π_em s a₂ - 1) =
                sgStateVisitCount s_traj t s * π₂ s a₂ -
                  sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ := by
            simp only [π_em, sgEMPolicyUpdate_apply]
            have hW_ne : sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ ≠ 0 := hW_pos.ne'
            have hV_ne : sgStateVisitCount s_traj t s ≠ 0 := hvisit.ne'
            field_simp [hW_ne, hV_ne]
          linarith
      have hsum_le := sum_le_sum fun a₂ (_ : a₂ ∈ Finset.univ) ↦ hterm_le a₂
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, (hprob s hvisit).sum_eq_one, mul_one,
        hsumW, sub_self] at hsum_le
      linarith
    · have hvisit0 : sgStateVisitCount s_traj t s = 0 :=
        le_antisymm (not_lt.mp hvisit) (sgStateVisitCount_nonneg s_traj t s)
      have hW0 : ∀ a₂, sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ = 0 := by
        intro a₂
        have hW_nonneg : 0 ≤ sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ :=
          sgEMPosteriorSum_nonneg hP s_traj a₁_traj t hπ₂_curr s a₂
        have hsumW := sum_sgEMPosteriorSum_eq_sgStateVisitCount
          (fun _ _ _ a₂' ↦ hP _ _ a₂' _) (fun a₂' ↦ hπ₂_curr s a₂') (fun t' ht' _ ↦ hdenom t' ht')
        rw [hvisit0] at hsumW
        exact le_antisymm
          ((single_le_sum
            (fun a₂' _ ↦ sgEMPosteriorSum_nonneg hP s_traj a₁_traj t hπ₂_curr s a₂')
            (mem_univ a₂)).trans hsumW.le)
          hW_nonneg
      simp only [hW0, zero_mul, sum_const_zero, le_rfl]
  linarith

private lemma sgStateVisitCount_pos_of_mem_range [DecidableEq S]
    (s_traj : ℕ → S) {t t' : ℕ} (ht' : t' ∈ range t) :
    0 < sgStateVisitCount s_traj t (s_traj t') := by
  rw [sgStateVisitCount_apply]
  have h1 : (1 : ℝ) ≤ ∑ k ∈ range t, if s_traj k = s_traj t' then (1 : ℝ) else 0 := by
    calc
      (1 : ℝ) = if s_traj t' = s_traj t' then (1 : ℝ) else 0 := by simp
      _ ≤ ∑ k ∈ range t, if s_traj k = s_traj t' then (1 : ℝ) else 0 :=
        single_le_sum (f := fun k ↦ if s_traj k = s_traj t' then (1 : ℝ) else 0)
          (fun k _ ↦ by split_ifs <;> norm_num) ht'
  linarith

private lemma sgActionPosteriorDenom_pos_sgEMPolicyUpdate [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s')
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_curr : Matrix S A₂ ℝ} (hπ₂_nonneg : ∀ s a₂, 0 ≤ π₂_curr s a₂)
    (hdenom : ∀ k ∈ range t,
      0 < sgActionPosteriorDenom P π₂_curr (s_traj k) (s_traj (k + 1)) (a₁_traj k))
    {t' : ℕ} (ht' : t' ∈ range t) :
    0 < sgActionPosteriorDenom P (sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr)
      (s_traj t') (s_traj (t' + 1)) (a₁_traj t') := by
  let p_curr := sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t')
  let π_new := sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr
  have hvisit : 0 < sgStateVisitCount s_traj t (s_traj t') :=
    sgStateVisitCount_pos_of_mem_range s_traj ht'
  have hp_curr : IsProbDist p_curr :=
    isProbDist_sgActionPosterior (fun a₂ ↦ hP _ _ a₂ _) (fun a₂ ↦ hπ₂_nonneg _ a₂)
      (hdenom t' ht')
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A₂, 0 < p_curr a₀ := by
    by_contra! hle
    have h0 : ∑ a₂ : A₂, p_curr a₂ = 0 :=
      sum_eq_zero fun a₂ _ ↦ le_antisymm (hle a₂) (hp_curr.nonneg a₂)
    linarith [hp_curr.sum_eq_one]
  have hmul_pos :
      0 < P (s_traj t') (a₁_traj t') a₀ (s_traj (t' + 1)) * π₂_curr (s_traj t') a₀ := by
    dsimp only [p_curr] at ha₀
    rw [sgActionPosterior_apply] at ha₀
    exact (div_pos_iff_of_pos_right (hdenom t' ht')).mp ha₀
  have hP_pos : 0 < P (s_traj t') (a₁_traj t') a₀ (s_traj (t' + 1)) := by
    by_contra! hle
    have hP0 := le_antisymm hle (hP _ _ _ _)
    rw [hP0, zero_mul] at hmul_pos
    exact lt_irrefl _ hmul_pos
  have hW_ge : p_curr a₀ ≤ sgEMPosteriorSum P s_traj a₁_traj t π₂_curr (s_traj t') a₀ := by
    rw [sgEMPosteriorSum_apply]
    have hterm : (if s_traj t' = s_traj t' then
        sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₀ else 0) =
        p_curr a₀ := by simp [p_curr]
    rw [← hterm]
    exact single_le_sum (f := fun k ↦ if s_traj k = s_traj t' then
        sgActionPosterior P π₂_curr (s_traj k) (s_traj (k + 1)) (a₁_traj k) a₀ else 0)
      (fun k _ ↦ by
        split_ifs
        · exact sgActionPosterior_nonneg (fun a ↦ hP _ _ a _) (fun a ↦ hπ₂_nonneg _ a) a₀
        · exact le_rfl) ht'
  have hπn_pos : 0 < π_new (s_traj t') a₀ := div_pos (ha₀.trans_le hW_ge) hvisit
  have hπn_nonneg : ∀ a₂, 0 ≤ π_new (s_traj t') a₂ :=
    sgEMPolicyUpdate_nonneg hP s_traj a₁_traj t hπ₂_nonneg (s_traj t')
  have hterm0 : 0 < P (s_traj t') (a₁_traj t') a₀ (s_traj (t' + 1)) * π_new (s_traj t') a₀ :=
    mul_pos hP_pos hπn_pos
  have hle_sum := single_le_sum (f := fun a₂ ↦
    P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1)) * π_new (s_traj t') a₂)
    (fun a₂ _ ↦ mul_nonneg (hP _ _ a₂ _) (hπn_nonneg a₂)) (mem_univ a₀)
  rw [sgActionPosteriorDenom_apply]
  exact hterm0.trans_le hle_sum

/-- Generalized visited-state Dempster–Laird–Rubin monotonic observed-data log-likelihood ascent
under the EM policy update: whenever $P \ge 0$, $\widehat{\pi}_t^{2,\ell} \ge 0$, every visited
state row $\widehat{\pi}_t^{2,\ell}(s)$ ($N_t(s) > 0$) is a probability distribution, and every
observed transition denominator up to horizon $t$ is strictly positive,
$$L_{\mathrm{obs}}(\widehat{\pi}_t^{2,\ell}) \le
L_{\mathrm{obs}}(\widehat{\pi}_t^{2,\ell+1}),$$
and strict positivity of the observed transition denominators propagates to
$\widehat{\pi}_t^{2,\ell+1}$. -/
theorem sgEMObservedLogLikelihood_le_update_of_visited [Finite S] [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s')
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_curr : Matrix S A₂ ℝ} (hπ₂_nonneg : ∀ s a₂, 0 ≤ π₂_curr s a₂)
    (hπ₂_visited : ∀ s, 0 < sgStateVisitCount s_traj t s → IsProbDist (π₂_curr s))
    (hdenom : ∀ t' ∈ range t,
      0 < sgActionPosteriorDenom P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) :
    sgEMObservedLogLikelihood P s_traj a₁_traj t π₂_curr ≤
      sgEMObservedLogLikelihood P s_traj a₁_traj t
        (sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr) ∧
      ∀ t' ∈ range t,
        0 < sgActionPosteriorDenom P (sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr)
          (s_traj t') (s_traj (t' + 1)) (a₁_traj t') := by
  let _ : Fintype S := Fintype.ofFinite S
  let π_new := sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr
  have hd_new_pos_all : ∀ t' ∈ range t,
      0 < sgActionPosteriorDenom P π_new (s_traj t') (s_traj (t' + 1)) (a₁_traj t') :=
    fun t' ht' ↦
      sgActionPosteriorDenom_pos_sgEMPolicyUpdate hP s_traj a₁_traj t hπ₂_nonneg hdenom ht'
  have hpos_curr : ∀ s a₂,
      0 < sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ → 0 < π₂_curr s a₂ := by
    intro s a₂ hW_pos
    by_contra! hle
    have hzero : π₂_curr s a₂ = 0 := le_antisymm hle (hπ₂_nonneg s a₂)
    have hW0 : sgEMPosteriorSum P s_traj a₁_traj t π₂_curr s a₂ = 0 := by
      rw [sgEMPosteriorSum_apply]
      refine sum_eq_zero fun t' _ ↦ ?_
      split_ifs with hs
      · simp [sgActionPosterior_apply, hs, hzero]
      · rfl
    linarith
  have hEM := sgEMExpectedLogLikelihood_le_of_isProbDist hP s_traj a₁_traj t
    hπ₂_nonneg hdenom hπ₂_visited hpos_curr
  have hstep : ∀ t' ∈ range t,
      ∑ a₂ : A₂,
        (Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) +
          Real.log (π_new (s_traj t') a₂)) *
          sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂ -
      ∑ a₂ : A₂,
        (Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) +
          Real.log (π₂_curr (s_traj t') a₂)) *
          sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂ ≤
      Real.log (sgActionPosteriorDenom P π_new (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) -
      Real.log (sgActionPosteriorDenom P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) := by
    intro t' ht'
    let p_curr := sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t')
    let p_new := sgActionPosterior P π_new (s_traj t') (s_traj (t' + 1)) (a₁_traj t')
    let d_curr := sgActionPosteriorDenom P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t')
    let d_new := sgActionPosteriorDenom P π_new (s_traj t') (s_traj (t' + 1)) (a₁_traj t')
    have hvisit : 0 < sgStateVisitCount s_traj t (s_traj t') :=
      sgStateVisitCount_pos_of_mem_range s_traj ht'
    have hp_curr : IsProbDist p_curr :=
      isProbDist_sgActionPosterior (fun a₂ ↦ hP _ _ a₂ _) (fun a₂ ↦ hπ₂_nonneg _ a₂)
        (hdenom t' ht')
    have hπ_new_prob : IsProbDist (π_new (s_traj t')) :=
      isProbDist_sgEMPolicyUpdate hP hπ₂_nonneg hvisit (fun k hk _ ↦ hdenom k hk)
    have hpos_imp : ∀ a₂ : A₂, 0 < p_curr a₂ →
        0 < P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1)) ∧
        0 < π₂_curr (s_traj t') a₂ ∧
        0 < π_new (s_traj t') a₂ := by
      intro a₂ ha₂
      have hmul_pos : 0 < P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1)) *
          π₂_curr (s_traj t') a₂ := by
        dsimp only [p_curr] at ha₂
        rw [sgActionPosterior_apply] at ha₂
        exact (div_pos_iff_of_pos_right (hdenom t' ht')).mp ha₂
      have hP_pos : 0 < P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1)) := by
        by_contra! hle
        have hP0 := le_antisymm hle (hP _ _ _ _)
        rw [hP0, zero_mul] at hmul_pos
        exact lt_irrefl _ hmul_pos
      have hπc_pos : 0 < π₂_curr (s_traj t') a₂ := by
        by_contra! hle
        have h0 := le_antisymm hle (hπ₂_nonneg _ a₂)
        rw [h0, mul_zero] at hmul_pos
        exact lt_irrefl _ hmul_pos
      have hW_ge : p_curr a₂ ≤ sgEMPosteriorSum P s_traj a₁_traj t π₂_curr (s_traj t') a₂ := by
        rw [sgEMPosteriorSum_apply]
        have hterm : (if s_traj t' = s_traj t' then
            sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂
            else 0) = p_curr a₂ := by simp [p_curr]
        rw [← hterm]
        exact single_le_sum (f := fun k ↦ if s_traj k = s_traj t' then
            sgActionPosterior P π₂_curr (s_traj k) (s_traj (k + 1)) (a₁_traj k) a₂ else 0)
          (fun k _ ↦ by
            split_ifs
            · exact sgActionPosterior_nonneg
                (fun a ↦ hP _ _ a _) (fun a ↦ hπ₂_nonneg _ a) a₂
            · exact le_rfl) ht'
      have hW_pos : 0 < sgEMPosteriorSum P s_traj a₁_traj t π₂_curr (s_traj t') a₂ :=
        ha₂.trans_le hW_ge
      have hπn_pos : 0 < π_new (s_traj t') a₂ := div_pos hW_pos hvisit
      exact ⟨hP_pos, hπc_pos, hπn_pos⟩
    have hd_new_pos : 0 < d_new := hd_new_pos_all t' ht'
    have hp_new : IsProbDist p_new :=
      isProbDist_sgActionPosterior (fun a₂ ↦ hP _ _ a₂ _) hπ_new_prob.nonneg hd_new_pos
    have hterm_le : ∀ a₂ : A₂,
        (Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) +
          Real.log (π_new (s_traj t') a₂)) * p_curr a₂ -
        (Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) +
          Real.log (π₂_curr (s_traj t') a₂)) * p_curr a₂ ≤
        (Real.log d_new - Real.log d_curr) * p_curr a₂ + (p_new a₂ - p_curr a₂) := by
      intro a₂
      rcases (hp_curr.nonneg a₂).eq_or_lt with hpc0 | hpc_pos
      · rw [← hpc0]
        simp only [mul_zero, sub_zero, zero_add]
        exact hp_new.nonneg a₂
      · obtain ⟨hP_pos, hπc_pos, hπn_pos⟩ := hpos_imp a₂ hpc_pos
        have hpn_pos : 0 < p_new a₂ := by
          dsimp only [p_new]; rw [sgActionPosterior_apply]
          exact div_pos (mul_pos hP_pos hπn_pos) hd_new_pos
        have hlog_curr :
            Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) +
              Real.log (π₂_curr (s_traj t') a₂) = Real.log (p_curr a₂) + Real.log d_curr := by
          rw [← Real.log_mul hP_pos.ne' hπc_pos.ne', ← Real.log_mul hpc_pos.ne' (hdenom t' ht').ne']
          congr 1
          dsimp only [p_curr]; rw [sgActionPosterior_apply]
          exact (div_mul_cancel₀ _ (hdenom t' ht').ne').symm
        have hlog_new :
            Real.log (P (s_traj t') (a₁_traj t') a₂ (s_traj (t' + 1))) +
              Real.log (π_new (s_traj t') a₂) = Real.log (p_new a₂) + Real.log d_new := by
          rw [← Real.log_mul hP_pos.ne' hπn_pos.ne', ← Real.log_mul hpn_pos.ne' hd_new_pos.ne']
          congr 1
          dsimp only [p_new, d_new]; rw [sgActionPosterior_apply]
          exact (div_mul_cancel₀ _ hd_new_pos.ne').symm
        have hkl : Real.log (p_new a₂) - Real.log (p_curr a₂) ≤ p_new a₂ / p_curr a₂ - 1 := by
          rw [← Real.log_div hpn_pos.ne' hpc_pos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hpn_pos hpc_pos)
        have hmul_kl := mul_le_mul_of_nonneg_left hkl hpc_pos.le
        have hmul_rhs : p_curr a₂ * (p_new a₂ / p_curr a₂ - 1) = p_new a₂ - p_curr a₂ := by
          field_simp [hpc_pos.ne']
        rw [hlog_new, hlog_curr]
        linarith
    have hsum := sum_le_sum fun a₂ (_ : a₂ ∈ Finset.univ) ↦ hterm_le a₂
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hp_curr.sum_eq_one, mul_one,
      sum_sub_distrib, hp_new.sum_eq_one, hp_curr.sum_eq_one, sub_self, add_zero] at hsum
    exact hsum
  have htot := sum_le_sum fun t' ht' ↦ hstep t' ht'
  rw [sum_sub_distrib, sum_sub_distrib] at htot
  simp only [sgEMObservedLogLikelihood_apply, sgEMExpectedLogLikelihood_apply] at hEM htot ⊢
  exact ⟨by linarith, hd_new_pos_all⟩

/-- Dempster–Laird–Rubin monotonic observed-data log-likelihood ascent under the EM policy update:
whenever $P \ge 0$, $\widehat{\pi}_t^{2,\ell}$ is row-stochastic, and every observed transition
likelihood denominator up to horizon $t$ is strictly positive under $\widehat{\pi}_t^{2,\ell}$,
$$L_{\mathrm{obs}}(\widehat{\pi}_t^{2,\ell}) \le
L_{\mathrm{obs}}(\widehat{\pi}_t^{2,\ell+1}).$$ -/
theorem sgEMObservedLogLikelihood_le_update [Finite S] [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s')
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_curr : Matrix S A₂ ℝ} (hπ₂_curr : IsStochasticMatrix π₂_curr)
    (hdenom : ∀ t' ∈ range t,
      0 < sgActionPosteriorDenom P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) :
    sgEMObservedLogLikelihood P s_traj a₁_traj t π₂_curr ≤
      sgEMObservedLogLikelihood P s_traj a₁_traj t
        (sgEMPolicyUpdate P s_traj a₁_traj t π₂_curr) :=
  (sgEMObservedLogLikelihood_le_update_of_visited hP s_traj a₁_traj t
    hπ₂_curr.nonneg (fun s _ ↦ hπ₂_curr.isProbDist s) hdenom).1

/-- Along the EM policy iteration sequence $\ell \mapsto \widehat{\pi}_t^{2,\ell}$, global
nonnegativity, probability-distribution rows at visited states ($N_t(s) > 0$), and strict
positivity of all observed transition denominators up to horizon $t$ are preserved for every
$\ell \in \mathbb{N}$. -/
theorem sgEMPolicyIter_visited_invariants [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s')
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_init : Matrix S A₂ ℝ} (hπ₂_nonneg : ∀ s a₂, 0 ≤ π₂_init s a₂)
    (hπ₂_visited : ∀ s, 0 < sgStateVisitCount s_traj t s → IsProbDist (π₂_init s))
    (hdenom : ∀ t' ∈ range t,
      0 < sgActionPosteriorDenom P π₂_init (s_traj t') (s_traj (t' + 1)) (a₁_traj t'))
    (ℓ : ℕ) :
    (∀ s a₂, 0 ≤ sgEMPolicyIter P s_traj a₁_traj t π₂_init ℓ s a₂) ∧
      (∀ s, 0 < sgStateVisitCount s_traj t s →
        IsProbDist (sgEMPolicyIter P s_traj a₁_traj t π₂_init ℓ s)) ∧
      (∀ t' ∈ range t,
        0 < sgActionPosteriorDenom P (sgEMPolicyIter P s_traj a₁_traj t π₂_init ℓ)
          (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) := by
  induction ℓ with
  | zero => exact ⟨hπ₂_nonneg, hπ₂_visited, hdenom⟩
  | succ ℓ ih =>
    rw [sgEMPolicyIter_succ]
    refine ⟨sgEMPolicyUpdate_nonneg hP s_traj a₁_traj t ih.1, fun s hvisit ↦ ?_, fun t' ht' ↦ ?_⟩
    · exact isProbDist_sgEMPolicyUpdate hP ih.1 hvisit (fun k hk _ ↦ ih.2.2 k hk)
    · exact sgActionPosteriorDenom_pos_sgEMPolicyUpdate hP s_traj a₁_traj t ih.1 ih.2.2 ht'

/-- Monotonicity of the observed-data log-likelihood sequence
$\ell \mapsto L_{\mathrm{obs}}(\widehat{\pi}_t^{2,\ell})$ along the EM policy iteration
(`main.tex:337`, `\cite{dempster1977maximum}`). -/
theorem monotone_sgEMObservedLogLikelihood_sgEMPolicyIter
    [Finite S] [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s')
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_init : Matrix S A₂ ℝ} (hπ₂_nonneg : ∀ s a₂, 0 ≤ π₂_init s a₂)
    (hπ₂_visited : ∀ s, 0 < sgStateVisitCount s_traj t s → IsProbDist (π₂_init s))
    (hdenom : ∀ t' ∈ range t,
      0 < sgActionPosteriorDenom P π₂_init (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) :
    Monotone (fun ℓ ↦
      sgEMObservedLogLikelihood P s_traj a₁_traj t
        (sgEMPolicyIter P s_traj a₁_traj t π₂_init ℓ)) := by
  refine monotone_nat_of_le_succ fun ℓ ↦ ?_
  obtain ⟨hnonneg, hvis, hden⟩ :=
    sgEMPolicyIter_visited_invariants hP s_traj a₁_traj t hπ₂_nonneg hπ₂_visited hdenom ℓ
  rw [sgEMPolicyIter_succ]
  exact (sgEMObservedLogLikelihood_le_update_of_visited hP s_traj a₁_traj t
    hnonneg hvis hden).1

/-- Whenever transition probabilities lie in $[0, 1]$, visited rows $\pi^2(s)$ are probability
distributions, and all observed transition denominators up to horizon $t$ are strictly positive,
the observed-data log-likelihood is nonpositive: $L_{\mathrm{obs}}(\pi^2) \le 0$. -/
theorem sgEMObservedLogLikelihood_le_zero [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ}
    (hP : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s' ∧ P s a₁ a₂ s' ≤ 1)
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂ : Matrix S A₂ ℝ}
    (hπ₂_visited : ∀ s, 0 < sgStateVisitCount s_traj t s → IsProbDist (π₂ s))
    (hdenom : ∀ t' ∈ range t,
      0 < sgActionPosteriorDenom P π₂ (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) :
    sgEMObservedLogLikelihood P s_traj a₁_traj t π₂ ≤ 0 := by
  rw [sgEMObservedLogLikelihood_apply]
  refine sum_nonpos fun t' ht' ↦ ?_
  have hprob : IsProbDist (π₂ (s_traj t')) :=
    hπ₂_visited (s_traj t') (sgStateVisitCount_pos_of_mem_range s_traj ht')
  have hd_le_one :
      sgActionPosteriorDenom P π₂ (s_traj t') (s_traj (t' + 1)) (a₁_traj t') ≤ 1 := by
    rw [sgActionPosteriorDenom_apply]
    calc
      ∑ a₂', P (s_traj t') (a₁_traj t') a₂' (s_traj (t' + 1)) * π₂ (s_traj t') a₂'
          ≤ ∑ a₂', (1 : ℝ) * π₂ (s_traj t') a₂' :=
        sum_le_sum fun a₂' _ ↦
          mul_le_mul_of_nonneg_right (hP _ _ _ _).2 (hprob.nonneg a₂')
      _ = 1 := by simp [hprob.sum_eq_one]
  exact Real.log_nonpos (hdenom t' ht').le hd_le_one

/-- For any Markov game kernel $P$ and initial policy estimate $\widehat{\pi}_t^{2,0} \ge 0$
that is a probability distribution at visited states with strictly positive observed transition
denominators, the monotonically increasing observed log-likelihood sequence
$L_{\mathrm{obs}}(\widehat{\pi}_t^{2,\ell})$ converges to a finite limit $L \le 0$ as
$\ell \to \infty$ (`main.tex:337`, `\cite{dempster1977maximum}`). -/
theorem exists_tendsto_sgEMObservedLogLikelihood_sgEMPolicyIter
    [Fintype S] [DecidableEq S] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P)
    (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (t : ℕ)
    {π₂_init : Matrix S A₂ ℝ} (hπ₂_nonneg : ∀ s a₂, 0 ≤ π₂_init s a₂)
    (hπ₂_visited : ∀ s, 0 < sgStateVisitCount s_traj t s → IsProbDist (π₂_init s))
    (hdenom : ∀ t' ∈ range t,
      0 < sgActionPosteriorDenom P π₂_init (s_traj t') (s_traj (t' + 1)) (a₁_traj t')) :
    ∃ L : ℝ, L ≤ 0 ∧
      Tendsto
        (fun ℓ ↦ sgEMObservedLogLikelihood P s_traj a₁_traj t
          (sgEMPolicyIter P s_traj a₁_traj t π₂_init ℓ))
        atTop (nhds L) := by
  have hP_bounds : ∀ s a₁ a₂ s', 0 ≤ P s a₁ a₂ s' ∧ P s a₁ a₂ s' ≤ 1 := fun s a₁ a₂ s' ↦
    ⟨hP.nonneg s a₁ a₂ s',
      (single_le_sum (f := fun s'' ↦ P s a₁ a₂ s'')
        (fun s'' _ ↦ hP.nonneg s a₁ a₂ s'') (mem_univ s')).trans_eq
        (hP.sum_eq_one s a₁ a₂)⟩
  let f : ℕ → ℝ := fun ℓ ↦
    sgEMObservedLogLikelihood P s_traj a₁_traj t (sgEMPolicyIter P s_traj a₁_traj t π₂_init ℓ)
  have hmono : Monotone f :=
    monotone_sgEMObservedLogLikelihood_sgEMPolicyIter
      (fun s a₁ a₂ s' ↦ (hP_bounds s a₁ a₂ s').1) s_traj a₁_traj t hπ₂_nonneg hπ₂_visited hdenom
  have hle0 : ∀ ℓ, f ℓ ≤ 0 := fun ℓ ↦ by
    obtain ⟨_, hvis, hden⟩ :=
      sgEMPolicyIter_visited_invariants (fun s a₁ a₂ s' ↦ (hP_bounds s a₁ a₂ s').1)
        s_traj a₁_traj t hπ₂_nonneg hπ₂_visited hdenom ℓ
    exact sgEMObservedLogLikelihood_le_zero hP_bounds s_traj a₁_traj t hvis hden
  have hbdd : BddAbove (Set.range f) := ⟨0, Set.forall_mem_range.mpr hle0⟩
  exact ⟨⨆ ℓ, f ℓ, ciSup_le hle0, tendsto_atTop_ciSup hmono hbdd⟩

/-! ### 3. Inference-based $Q$-learning and Fictitious Play -/

/-- Posterior-weighted step-size schedule for inference-based full-information $Q$-learning:
$$\alpha_t^1(s, a^1, a^2) =
c_t\, \mathbb{P}(a_t^2 = a^2 \mid \mathcal{F}_t^1 \vee \widehat{\pi}_t^2)\,
\mathbf{1}_{\{(s_t, a_t^1) = (s, a^1)\}}.$$ -/
noncomputable def sgInferredStepSize [DecidableEq S] [DecidableEq A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (c : ℕ → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (π₂_hat : Matrix S A₂ ℝ) (t : ℕ) (s : S) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  if s = s_traj t ∧ a₁ = a₁_traj t then
    c t * sgActionPosterior P π₂_hat (s_traj t) (s_traj (t + 1)) (a₁_traj t) a₂
  else 0

@[simp]
lemma sgInferredStepSize_apply [DecidableEq S] [DecidableEq A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (c : ℕ → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (π₂_hat : Matrix S A₂ ℝ) (t : ℕ) (s : S) (a₁ : A₁) (a₂ : A₂) :
    sgInferredStepSize P c s_traj a₁_traj π₂_hat t s a₁ a₂ =
      if s = s_traj t ∧ a₁ = a₁_traj t then
        c t * sgActionPosterior P π₂_hat (s_traj t) (s_traj (t + 1)) (a₁_traj t) a₂
      else 0 := by
  rw [sgInferredStepSize]

/-- Inference-based full-information $Q$-learning update (`\eqref{eq:Qhat}`) weighted by the Bayes
action posterior and maximizing over Player 1's simplex $\mathcal{P}(A^1)$ at $s_{t+1}$:
$$\widehat{Q}_{t+1}^1(s, a^1, a^2) =
(1 - \alpha_t^1(s, a^1, a^2)) \widehat{Q}_t^1(s, a^1, a^2) +
\alpha_t^1(s, a^1, a^2)\Bigl(r^1(s, a^1, a^2) +
\gamma_1 \max_{\pi \in \mathcal{P}(A^1)} \pi\, \widehat{\pi}_t^2(s_{t+1})\,
\widehat{Q}_t^1(s_{t+1})\Bigr).$$ -/
noncomputable def sgInferredFullInfoQUpdate [DecidableEq S] [Fintype A₁] [DecidableEq A₁]
    [Nonempty A₁] [Fintype A₂] (P : S → A₁ → A₂ → S → ℝ) (r₁ : S → A₁ → A₂ → ℝ) (γ₁ : ℝ)
    (c : ℕ → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (π₂_hat : Matrix S A₂ ℝ) (t : ℕ) (Q_hat : S → A₁ → A₂ → ℝ)
    (s : S) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  let α := sgInferredStepSize P c s_traj a₁_traj π₂_hat t s a₁ a₂
  (1 - α) * Q_hat s a₁ a₂ +
    α * (r₁ s a₁ a₂ + γ₁ * sgMaxMarginalValue (sgMarginalizeQ Q_hat π₂_hat (s_traj (t + 1))))

@[simp]
lemma sgInferredFullInfoQUpdate_apply [DecidableEq S] [Fintype A₁] [DecidableEq A₁]
    [Nonempty A₁] [Fintype A₂] (P : S → A₁ → A₂ → S → ℝ) (r₁ : S → A₁ → A₂ → ℝ) (γ₁ : ℝ)
    (c : ℕ → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (π₂_hat : Matrix S A₂ ℝ) (t : ℕ) (Q_hat : S → A₁ → A₂ → ℝ)
    (s : S) (a₁ : A₁) (a₂ : A₂) :
    sgInferredFullInfoQUpdate P r₁ γ₁ c s_traj a₁_traj π₂_hat t Q_hat s a₁ a₂ =
      (1 - sgInferredStepSize P c s_traj a₁_traj π₂_hat t s a₁ a₂) * Q_hat s a₁ a₂ +
        sgInferredStepSize P c s_traj a₁_traj π₂_hat t s a₁ a₂ *
          (r₁ s a₁ a₂ +
            γ₁ * sgMaxMarginalValue (sgMarginalizeQ Q_hat π₂_hat (s_traj (t + 1)))) := by
  rw [sgInferredFullInfoQUpdate]

/-- Whenever a candidate Player 1 policy $\widehat{\pi}_t^1(s_{t+1})$ maximizes the marginalized
value $\pi\, (\widehat{Q}_t^1 \widehat{\pi}_t^2)(s_{t+1})$ over $\mathcal{P}(A^1)$, the
inference-based update `sgInferredFullInfoQUpdate` agrees with `fullInfoQLearningUpdate`. -/
theorem sgInferredFullInfoQUpdate_eq_fullInfoQLearningUpdate
    [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Nonempty A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r₁ : S → A₁ → A₂ → ℝ) (γ₁ : ℝ)
    (c : ℕ → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    {π₁_hat : Matrix S A₁ ℝ} (π₂_hat : Matrix S A₂ ℝ)
    (t : ℕ) (Q_hat : S → A₁ → A₂ → ℝ)
    (hopt : π₁_hat (s_traj (t + 1)) ∈
      sgOptimalMixedStrategies (sgMarginalizeQ Q_hat π₂_hat (s_traj (t + 1)))) :
    sgInferredFullInfoQUpdate P r₁ γ₁ c s_traj a₁_traj π₂_hat t Q_hat =
      fullInfoQLearningUpdate r₁ γ₁
        (sgInferredStepSize P c s_traj a₁_traj π₂_hat t)
        (s_traj (t + 1)) π₁_hat π₂_hat Q_hat := by
  ext s a₁ a₂
  rw [sgInferredFullInfoQUpdate_apply, fullInfoQLearningUpdate_apply]
  have hmax :
      sgMaxMarginalValue (sgMarginalizeQ Q_hat π₂_hat (s_traj (t + 1))) =
        sgDistVecMul (π₁_hat (s_traj (t + 1))) (π₂_hat (s_traj (t + 1)))
          (sgStateQMatrix Q_hat (s_traj (t + 1))) := by
    rw [← (mem_sgOptimalMixedStrategies_iff_eq_sgMaxMarginalValue.mp hopt).2,
      sgMarginalValue_sgMarginalizeQ]
  rw [hmax]

/-- Specialization of `sgInferredFullInfoQUpdate` to the independent-opponent-reward setting
$r^1(s, a^1, a^2) = r^1_{\mathrm{own}}(s, a^1)$ (`\eqref{eq:Qhat}`, `main.tex:326, 357`). -/
theorem sgInferredFullInfoQUpdate_of_indep_opp
    [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Nonempty A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r₁ : S → A₁ → A₂ → ℝ) (γ₁ : ℝ)
    (c : ℕ → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁)
    (π₂_hat : Matrix S A₂ ℝ) (t : ℕ) (Q_hat : S → A₁ → A₂ → ℝ)
    (s : S) (a₁ : A₁) (a₂ : A₂) {r₁_own : S → A₁ → ℝ}
    (hr_indep : ∀ s a₁ a₂, r₁ s a₁ a₂ = r₁_own s a₁) :
    sgInferredFullInfoQUpdate P r₁ γ₁ c s_traj a₁_traj π₂_hat t Q_hat s a₁ a₂ =
      (1 - sgInferredStepSize P c s_traj a₁_traj π₂_hat t s a₁ a₂) * Q_hat s a₁ a₂ +
        sgInferredStepSize P c s_traj a₁_traj π₂_hat t s a₁ a₂ *
          (r₁_own s a₁ +
            γ₁ * sgMaxMarginalValue (sgMarginalizeQ Q_hat π₂_hat (s_traj (t + 1)))) := by
  rw [sgInferredFullInfoQUpdate_apply, hr_indep s a₁ a₂]

/-- Empirical state-action visitation count
$\sum_{t'=0}^{t} \mathbf{1}_{\{(s_{t'}, a_{t'}^2) = (s, a)\}}$ up to time index $t$
for fictitious play (`range (t + 1)`). -/
def sgFictitiousPlayCount [DecidableEq S] [DecidableEq A₂]
    (s_traj : ℕ → S) (a₂_traj : ℕ → A₂) (t : ℕ) (s : S) (a₂ : A₂) : ℝ :=
  ∑ t' ∈ range (t + 1), if s_traj t' = s ∧ a₂_traj t' = a₂ then (1 : ℝ) else 0

@[simp]
lemma sgFictitiousPlayCount_apply [DecidableEq S] [DecidableEq A₂]
    (s_traj : ℕ → S) (a₂_traj : ℕ → A₂) (t : ℕ) (s : S) (a₂ : A₂) :
    sgFictitiousPlayCount s_traj a₂_traj t s a₂ =
      ∑ t' ∈ range (t + 1), if s_traj t' = s ∧ a₂_traj t' = a₂ then (1 : ℝ) else 0 := by
  rw [sgFictitiousPlayCount]

/-- Fictitious-play empirical opponent policy at time index $t$:
$$\phi_t^2(s, a) =
\frac{\sum_{t'=0}^{t} \mathbf{1}_{\{(s_{t'}, a_{t'}^2) = (s, a)\}}}
{\sum_{t'=0}^{t} \mathbf{1}_{\{s_{t'} = s\}}}.$$ -/
noncomputable def sgFictitiousPlayPolicy [DecidableEq S] [DecidableEq A₂]
    (s_traj : ℕ → S) (a₂_traj : ℕ → A₂) (t : ℕ) : Matrix S A₂ ℝ :=
  Matrix.of fun s a₂ ↦
    sgFictitiousPlayCount s_traj a₂_traj t s a₂ / sgStateVisitCount s_traj (t + 1) s

@[simp]
lemma sgFictitiousPlayPolicy_apply [DecidableEq S] [DecidableEq A₂]
    (s_traj : ℕ → S) (a₂_traj : ℕ → A₂) (t : ℕ) (s : S) (a₂ : A₂) :
    sgFictitiousPlayPolicy s_traj a₂_traj t s a₂ =
      sgFictitiousPlayCount s_traj a₂_traj t s a₂ / sgStateVisitCount s_traj (t + 1) s := by
  rw [sgFictitiousPlayPolicy, Matrix.of_apply]

/-- At every visited state $s \in S$ ($N_{t+1}(s) > 0$), the fictitious-play empirical policy row
$\phi_t^2(s)$ is a valid probability distribution in $\mathcal{P}(A^2)$. -/
theorem isProbDist_sgFictitiousPlayPolicy [DecidableEq S] [Fintype A₂] [DecidableEq A₂]
    (s_traj : ℕ → S) (a₂_traj : ℕ → A₂) (t : ℕ) {s : S}
    (hvisit : 0 < sgStateVisitCount s_traj (t + 1) s) :
    IsProbDist (sgFictitiousPlayPolicy s_traj a₂_traj t s) := by
  rw [isProbDist_iff]
  refine ⟨fun a₂ ↦ div_nonneg
    (by rw [sgFictitiousPlayCount_apply]; exact sum_nonneg fun t' _ ↦ by split_ifs <;> norm_num)
    hvisit.le, ?_⟩
  simp only [sgFictitiousPlayPolicy_apply, ← sum_div, sgFictitiousPlayCount_apply]
  rw [Finset.sum_comm]
  have hsum :
      (∑ x ∈ range (t + 1), ∑ y : A₂, if s_traj x = s ∧ a₂_traj x = y then (1 : ℝ) else 0) =
        sgStateVisitCount s_traj (t + 1) s := by
    rw [sgStateVisitCount_apply]
    refine sum_congr rfl fun t' _ ↦ ?_
    by_cases hs : s_traj t' = s <;> simp [hs]
  rw [hsum]
  exact div_self hvisit.ne'

/-- When each observed state transition $(s_{t'}, a_{t'}^1, s_{t'+1})$ for $t' \le t$ uniquely
identifies Player 2's action $a_{t'}^2$ (so the Bayes posterior concentrates on $a_{t'}^2$), the EM
policy update at horizon $t + 1$ coincides with the fictitious-play empirical distribution
$\phi_t^2$. -/
theorem sgEMPolicyUpdate_eq_sgFictitiousPlayPolicy_of_identifiable
    [DecidableEq S] [Fintype A₂] [DecidableEq A₂]
    {P : S → A₁ → A₂ → S → ℝ} {s_traj : ℕ → S} {a₁_traj : ℕ → A₁} {a₂_traj : ℕ → A₂}
    {t : ℕ} {π₂_curr : Matrix S A₂ ℝ}
    (hident : ∀ t' ∈ range (t + 1), ∀ a₂ : A₂,
      sgActionPosterior P π₂_curr (s_traj t') (s_traj (t' + 1)) (a₁_traj t') a₂ =
        if a₂_traj t' = a₂ then 1 else 0) :
    sgEMPolicyUpdate P s_traj a₁_traj (t + 1) π₂_curr =
      sgFictitiousPlayPolicy s_traj a₂_traj t := by
  ext s a₂
  simp only [sgEMPolicyUpdate_apply, sgFictitiousPlayPolicy_apply, sgEMPosteriorSum_apply,
    sgFictitiousPlayCount_apply]
  congr 1
  refine sum_congr rfl fun t' ht' ↦ ?_
  rw [hident t' ht' a₂]
  by_cases hs : s_traj t' = s <;> by_cases ha : a₂_traj t' = a₂ <;> simp [hs, ha]

end Papers.arxiv_2302_10830
