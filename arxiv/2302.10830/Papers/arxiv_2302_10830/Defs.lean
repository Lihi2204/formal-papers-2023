module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negash Medhin, Andrew Papanicolaou, Marwen
   Zrida, "Partial-Information Q-Learning for General Two-Player Stochastic Games",
   arXiv:2302.10830 (v1), https://arxiv.org/abs/2302.10830. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Kakutani
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Probability.MarkovGame.Basic

/-!
# Formulations and Core Carriers for Two-Player Stochastic Games (`arXiv:2302.10830v1`, Secs. 2–3)

This module formalizes Section 2 and the core
Section 3 objects of Negash Medhin, Andrew Papanicolaou, and Marwen
Zrida, *"Partial-Information Q-Learning for General Two-Player Stochastic Games"*,
`arXiv:2302.10830v1`:

1. **Two-player discounted stochastic games and value functions**:
   finite-state two-player general-sum discounted stochastic games, point-mass action
   distributions, deterministic stationary policies, infinite-horizon discounted policy value
   functions, Neumann-series trajectory expansions, Bellman characterizations, and value-function
   Nash equilibria.
2. **Full-information game, $Q$-matrices, $3 \times 4$ bimatrix game, and mixed-strategy Nash
   equilibrium**:
   full-information Nash $Q$-functions, state $Q$-matrices, pure- and mixed-strategy bimatrix Nash
   equilibria (bridged to `GameTheory.IsMixedNashEquilibrium` with Nash's existence theorem), the
   $3 \times 4$ expectation expansion of Example 2.1, full-information Nash $Q$-systems, and the
   full-information Nash $Q$-learning step size and update.
3. **Partial-information marginal operators and stochastic $Q$-learning recursions**:
   expected marginal $Q$-values, marginal stage rewards, marginal transition probabilities, the
   single-player marginal Bellman operator, optimal mixed-strategy correspondences, the
   partial-information stochastic $Q$-learning recursion, and the auxiliary Bellman fixed-point
   sequence.

## Main declarations

* `Papers.arxiv_2302_10830.TwoPlayerStochasticGame`,
  `Papers.arxiv_2302_10830.TwoPlayerStochasticGame.swap`,
  `Papers.arxiv_2302_10830.sgDiracDist`, `Papers.arxiv_2302_10830.sgPurePolicy`.
* `Papers.arxiv_2302_10830.sgPolicyValue`,
  `Papers.arxiv_2302_10830.sgPolicyValue_eq_tsum`,
  `Papers.arxiv_2302_10830.sgPolicyValue_bellman_eq`,
  `Papers.arxiv_2302_10830.eq_sgPolicyValue_of_bellman_eq`,
  `Papers.arxiv_2302_10830.sgPolicyValue_le_of_bellman_ge`,
  `Papers.arxiv_2302_10830.sgPlayerOneValue`, `Papers.arxiv_2302_10830.sgPlayerTwoValue`,
  `Papers.arxiv_2302_10830.IsValueNashEquilibrium`,
  `Papers.arxiv_2302_10830.sgFullInfoPolicyQ`.
* `Papers.arxiv_2302_10830.sgStateQMatrix`, `Papers.arxiv_2302_10830.IsPureBimatrixNash`,
  `Papers.arxiv_2302_10830.IsFullInfoPureNashQ`,
  `Papers.arxiv_2302_10830.example21_threeByFour_expansion`.
* `Papers.arxiv_2302_10830.sgDistVecMul`,
  `Papers.arxiv_2302_10830.sgDistVecMul_eq_vecMul_dotProduct`,
  `Papers.arxiv_2302_10830.IsStateMixedNashEquilibrium`,
  `Papers.arxiv_2302_10830.isStateMixedNashEquilibrium_iff_isMixedNashEquilibrium`,
  `Papers.arxiv_2302_10830.exists_isStateMixedNashEquilibrium`,
  `Papers.arxiv_2302_10830.IsFullInfoMixedNashQ`,
  `Papers.arxiv_2302_10830.isFullInfoPureNashQ_iff_isFullInfoMixedNashQ`,
  `Papers.arxiv_2302_10830.fullInfoStepSize`,
  `Papers.arxiv_2302_10830.fullInfoQLearningUpdate`,
  `Papers.arxiv_2302_10830.exists_statewise_isStateMixedNashEquilibrium`.
* `Papers.arxiv_2302_10830.sgMarginalValue`, `Papers.arxiv_2302_10830.sgMarginalReward`,
  `Papers.arxiv_2302_10830.sgMarginalTransition`,
  `Papers.arxiv_2302_10830.sgMarginalBellmanOp`,
  `Papers.arxiv_2302_10830.sgOptimalMixedStrategies`,
  `Papers.arxiv_2302_10830.sgTableOptimalMixedStrategies`,
  `Papers.arxiv_2302_10830.IsMarginalQFixedPoint`,
  `Papers.arxiv_2302_10830.sgStepSize`, `Papers.arxiv_2302_10830.sgPartialInfoQUpdate`,
  `Papers.arxiv_2302_10830.sgPartialInfoQSeq`,
  `Papers.arxiv_2302_10830.sgAuxFixedPointSeq`.

## Source correspondence

* `main.tex` (`arXiv:2302.10830v1`):
  * `\label{sec:main}`, `\label{def:twoPlayerGame}` (Definition 2.1, lines 86–95):
    `Papers.arxiv_2302_10830.TwoPlayerStochasticGame`,
    `Papers.arxiv_2302_10830.TwoPlayerStochasticGame.swap`,
    `Papers.arxiv_2302_10830.isMarkovGameKernel_swap`.
  * `\label{def:dist_vectors}` (Definition 2.2, lines 97–108):
    `Papers.arxiv_2302_10830.sgDiracDist`,
    `Papers.arxiv_2302_10830.isProbDist_sgDiracDist`,
    `Papers.arxiv_2302_10830.sgPurePolicy`,
    `Papers.arxiv_2302_10830.isStochasticMatrix_sgPurePolicy`.
  * `\eqref{eq:vi}` (lines 109–122):
    `Papers.arxiv_2302_10830.sgPolicyValue`,
    `Papers.arxiv_2302_10830.sgPolicyValue_eq_mgRegPolicyValue`,
    `Papers.arxiv_2302_10830.sgPolicyValue_eq_tsum`,
    `Papers.arxiv_2302_10830.sgPolicyValue_bellman_eq`,
    `Papers.arxiv_2302_10830.sgPolicyValue_sub_vec_eq`,
    `Papers.arxiv_2302_10830.eq_sgPolicyValue_of_bellman_eq`,
    `Papers.arxiv_2302_10830.sgPolicyValue_le_of_bellman_ge`,
    `Papers.arxiv_2302_10830.sgPlayerOneValue`, `Papers.arxiv_2302_10830.sgPlayerTwoValue`.
  * `\label{sec:nashEquibriaDefs}`, `\eqref{eq:NashEquilibrium}`
    (Definition 2.3, lines 123–139):
    `Papers.arxiv_2302_10830.IsValueNashEquilibrium`.
  * `\label{def:Qfunc}`, `\eqref{eq:Qi}`, `\eqref{eq:Qmatrices}`
    (Definitions 2.4–2.5 and Example 2.1, lines 142–198):
    `Papers.arxiv_2302_10830.sgFullInfoPolicyQ`, `Papers.arxiv_2302_10830.sgStateQMatrix`,
    `Papers.arxiv_2302_10830.IsPureBimatrixNash`,
    `Papers.arxiv_2302_10830.IsFullInfoPureNashQ`,
    `Papers.arxiv_2302_10830.example21_threeByFour_expansion`.
  * `\label{def:distMultiplication}`, `\label{def:mixedNash}` (Notation 2.1 and Definition 2.6,
    lines 195–224):
    `Papers.arxiv_2302_10830.sgDistVecMul`,
    `Papers.arxiv_2302_10830.sgDistVecMul_eq_vecMul_dotProduct`,
    `Papers.arxiv_2302_10830.sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost`,
    `Papers.arxiv_2302_10830.IsStateMixedNashEquilibrium`,
    `Papers.arxiv_2302_10830.isStateMixedNashEquilibrium_iff_isMixedNashEquilibrium`,
    `Papers.arxiv_2302_10830.exists_isStateMixedNashEquilibrium`,
    `Papers.arxiv_2302_10830.isStateMixedNashEquilibrium_sgDiracDist_iff`,
    `Papers.arxiv_2302_10830.IsFullInfoMixedNashQ`,
    `Papers.arxiv_2302_10830.isFullInfoPureNashQ_iff_isFullInfoMixedNashQ`.
  * `\eqref{eq:Qi_stoch_iteration}` (lines 228–243):
    `Papers.arxiv_2302_10830.fullInfoStepSize`,
    `Papers.arxiv_2302_10830.fullInfoQLearningUpdate`,
    `Papers.arxiv_2302_10830.exists_statewise_isStateMixedNashEquilibrium`.
  * `\label{sec:partialInfo}`, `\eqref{eq:marginal_Qi_equation}` (lines 245–260):
    `Papers.arxiv_2302_10830.sgMarginalValue`,
    `Papers.arxiv_2302_10830.abs_sgMarginalValue_le_norm`,
    `Papers.arxiv_2302_10830.abs_sgMarginalValue_le`,
    `Papers.arxiv_2302_10830.sgMarginalReward`, `Papers.arxiv_2302_10830.sgMarginalTransition`,
    `Papers.arxiv_2302_10830.isProbDist_sgMarginalTransition`,
    `Papers.arxiv_2302_10830.sgMarginalBellmanOp`,
    `Papers.arxiv_2302_10830.sgMarginalBellmanOp_eq_sgMarginalReward_add`,
    `Papers.arxiv_2302_10830.IsMarginalQFixedPoint`.
  * `\label{def:setMixedNash}` (Definition 3.1, lines 280–285):
    `Papers.arxiv_2302_10830.sgOptimalMixedStrategies`,
    `Papers.arxiv_2302_10830.sgOptimalMixedStrategies_eq_argmaxOn`,
    `Papers.arxiv_2302_10830.sgTableOptimalMixedStrategies`,
    `Papers.arxiv_2302_10830.isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies`.
  * `\eqref{eq:marginal_Qi_stoch_iteration}`, `\eqref{eq:alpha_i}` (lines 286–303):
    `Papers.arxiv_2302_10830.sgStepSize`,
    `Papers.arxiv_2302_10830.sgPartialInfoQUpdate`,
    `Papers.arxiv_2302_10830.sgPartialInfoQSeq`.
  * `\eqref{eq:fixed_point_t}` (lines 400–412):
    `Papers.arxiv_2302_10830.sgAuxFixedPointSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_10830

open Finset Matrix ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {S A₁ A₂ A B : Type*}

/-! ### 1. Two-player stochastic games, pure policies, and discounted value functions -/

/-- Data of a two-player general-sum discounted stochastic game
$\mathcal{G} = (S, A^1, A^2, r^1, r^2, p, \gamma_1, \gamma_2)$. -/
@[ext]
structure TwoPlayerStochasticGame (S A₁ A₂ : Type*) where
  /-- Stage reward function $r^1 : S \times A^1 \times A^2 \to \mathbb{R}$ for Player 1. -/
  r₁ : S → A₁ → A₂ → ℝ
  /-- Stage reward function $r^2 : S \times A^1 \times A^2 \to \mathbb{R}$ for Player 2. -/
  r₂ : S → A₁ → A₂ → ℝ
  /-- State transition probability kernel $p(s' \mid s, a^1, a^2) = P(s, a^1, a^2, s')$. -/
  P : S → A₁ → A₂ → S → ℝ
  /-- Discount factor $\gamma_1 \in (0, 1)$ for Player 1. -/
  γ₁ : ℝ
  /-- Discount factor $\gamma_2 \in (0, 1)$ for Player 2. -/
  γ₂ : ℝ

/-- Swapped two-player stochastic game exchanging the roles of Player 1 and Player 2. -/
@[expose]
def TwoPlayerStochasticGame.swap (G : TwoPlayerStochasticGame S A₁ A₂) :
    TwoPlayerStochasticGame S A₂ A₁ where
  r₁ s a₂ a₁ := G.r₂ s a₁ a₂
  r₂ s a₂ a₁ := G.r₁ s a₁ a₂
  P s a₂ a₁ s' := G.P s a₁ a₂ s'
  γ₁ := G.γ₂
  γ₂ := G.γ₁

@[simp]
lemma TwoPlayerStochasticGame.swap_r₁ (G : TwoPlayerStochasticGame S A₁ A₂)
    (s : S) (a₂ : A₂) (a₁ : A₁) : G.swap.r₁ s a₂ a₁ = G.r₂ s a₁ a₂ := by rfl

@[simp]
lemma TwoPlayerStochasticGame.swap_r₂ (G : TwoPlayerStochasticGame S A₁ A₂)
    (s : S) (a₂ : A₂) (a₁ : A₁) : G.swap.r₂ s a₂ a₁ = G.r₁ s a₁ a₂ := by rfl

@[simp]
lemma TwoPlayerStochasticGame.swap_P (G : TwoPlayerStochasticGame S A₁ A₂)
    (s : S) (a₂ : A₂) (a₁ : A₁) (s' : S) : G.swap.P s a₂ a₁ s' = G.P s a₁ a₂ s' := by rfl

@[simp]
lemma TwoPlayerStochasticGame.swap_γ₁ (G : TwoPlayerStochasticGame S A₁ A₂) :
    G.swap.γ₁ = G.γ₂ := by rfl

@[simp]
lemma TwoPlayerStochasticGame.swap_γ₂ (G : TwoPlayerStochasticGame S A₁ A₂) :
    G.swap.γ₂ = G.γ₁ := by rfl

/-- If $P$ is a Markov game transition kernel, then so is the action-swapped kernel
$(s, a^2, a^1, s') \mapsto P(s, a^1, a^2, s')$. -/
theorem isMarkovGameKernel_swap [Fintype S] {P : S → A₁ → A₂ → S → ℝ}
    (hP : IsMarkovGameKernel P) :
    IsMarkovGameKernel (fun s a₂ a₁ s' ↦ P s a₁ a₂ s') :=
  fun a₂ a₁ ↦ hP a₁ a₂

/-- Point-mass (Dirac delta) probability distribution $\delta_a \in \mathcal{P}(A)$ concentrated at
action $a \in A$. -/
def sgDiracDist [DecidableEq A] (a : A) : A → ℝ :=
  fun a' ↦ if a' = a then 1 else 0

@[simp]
lemma sgDiracDist_apply [DecidableEq A] (a a' : A) :
    sgDiracDist a a' = if a' = a then 1 else 0 := by rfl

lemma sgDiracDist_self [DecidableEq A] (a : A) : sgDiracDist a a = 1 := by
  simp

lemma sgDiracDist_ne [DecidableEq A] {a a' : A} (h : a' ≠ a) : sgDiracDist a a' = 0 := by
  simp [h]

lemma sgDiracDist_nonneg [DecidableEq A] (a a' : A) : 0 ≤ sgDiracDist a a' := by
  rw [sgDiracDist_apply]
  split_ifs <;> norm_num

/-- Any point-mass vector `sgDiracDist a` is a probability distribution in $\mathcal{P}(A)$. -/
theorem isProbDist_sgDiracDist [Fintype A] [DecidableEq A] (a : A) :
    IsProbDist (sgDiracDist a) :=
  isProbDist_ite_eq a

lemma sum_sgDiracDist_mul [Fintype A] [DecidableEq A] (a : A) (f : A → ℝ) :
    ∑ a', sgDiracDist a a' * f a' = f a := by
  simp

lemma sum_mul_sgDiracDist [Fintype A] [DecidableEq A] (a : A) (f : A → ℝ) :
    ∑ a', f a' * sgDiracDist a a' = f a := by
  simp

/-- Deterministic stationary policy $a : S \to A$ embedded as a row-stochastic policy matrix
$\pi_a(s, a') = \mathbf{1}_{\{a' = a(s)\}}$. -/
def sgPurePolicy [DecidableEq A] (a : S → A) : Matrix S A ℝ :=
  Matrix.of fun s a' ↦ sgDiracDist (a s) a'

@[simp]
lemma sgPurePolicy_apply [DecidableEq A] (a : S → A) (s : S) (a' : A) :
    sgPurePolicy a s a' = if a' = a s then 1 else 0 := by rfl

lemma sgPurePolicy_row [DecidableEq A] (a : S → A) (s : S) :
    sgPurePolicy a s = sgDiracDist (a s) := by rfl

theorem isProbDist_sgPurePolicy_row [Fintype A] [DecidableEq A] (a : S → A) (s : S) :
    IsProbDist (sgPurePolicy a s) :=
  isProbDist_sgDiracDist (a s)

/-- Deterministic stationary policies yield row-stochastic policy matrices. -/
theorem isStochasticMatrix_sgPurePolicy [Fintype A] [DecidableEq A] (a : S → A) :
    IsStochasticMatrix (sgPurePolicy a) :=
  isStochasticMatrix_iff_forall_isProbDist.mpr (isProbDist_sgPurePolicy_row a)

lemma mgPolicyCost_sgPurePolicy [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    (r : S → A₁ → A₂ → ℝ) (a₁ : S → A₁) (a₂ : S → A₂) (s : S) :
    mgPolicyCost r (sgPurePolicy a₁) (sgPurePolicy a₂) s = r s (a₁ s) (a₂ s) := by
  simp [mgPolicyCost_apply]

lemma mgPolicyTransitionMatrix_sgPurePolicy [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] (P : S → A₁ → A₂ → S → ℝ) (a₁ : S → A₁) (a₂ : S → A₂)
    (s s' : S) :
    mgPolicyTransitionMatrix P (sgPurePolicy a₁) (sgPurePolicy a₂) s s' =
      P s (a₁ s) (a₂ s) s' := by
  simp [mgPolicyTransitionMatrix_apply]

/-- Infinite-horizon discounted policy value function
$v(s, \pi^1, \pi^2) = ((1 - \gamma P_{\pi^1, \pi^2})^{-1} r_{\pi^1, \pi^2})(s)$. -/
noncomputable def sgPolicyValue [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) : S → ℝ :=
  (1 - γ • mgPolicyTransitionMatrix P π₁ π₂)⁻¹ *ᵥ mgPolicyCost r π₁ π₂

lemma sgPolicyValue_def [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) :
    sgPolicyValue P r γ π₁ π₂ =
      (1 - γ • mgPolicyTransitionMatrix P π₁ π₂)⁻¹ *ᵥ mgPolicyCost r π₁ π₂ := by rfl

/-- Bridge from `sgPolicyValue` to `mgRegPolicyValue` at regularization weight $\tau = 0$. -/
theorem sgPolicyValue_eq_mgRegPolicyValue [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) :
    sgPolicyValue P r γ π₁ π₂ =
      mgRegPolicyValue P r (fun _ ↦ 0) (fun _ ↦ 0) γ 0 π₁ π₂ := by
  simp [sgPolicyValue_def, mgRegPolicyValue_def]

/-- Infinite-horizon discounted trajectory series representation
$v(s, \pi^1, \pi^2) = \sum_{t=0}^\infty \gamma^t ((P_{\pi^1, \pi^2}^t) r_{\pi^1, \pi^2})(s)$
for a Markov game transition kernel $P$, discount factor $\gamma \in [0, 1)$, and row-stochastic
policies $(\pi^1, \pi^2)$. -/
theorem sgPolicyValue_eq_tsum [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) (s : S) :
    sgPolicyValue P r γ π₁ π₂ s =
      ∑' t : ℕ, γ ^ t *
        (((mgPolicyTransitionMatrix P π₁ π₂) ^ t) *ᵥ mgPolicyCost r π₁ π₂) s :=
  one_sub_smul_inv_mulVec_eq_tsum
    (isStochasticMatrix_mgPolicyTransitionMatrix hP hπ₁ hπ₂) hγ₀ hγ₁ _ s

/-- Bellman policy evaluation equation for `sgPolicyValue`:
$v(s, \pi^1, \pi^2) = r_{\pi^1, \pi^2}(s) + \gamma \sum_{s' \in S} P_{\pi^1, \pi^2}(s, s')
v(s', \pi^1, \pi^2)$. -/
theorem sgPolicyValue_bellman_eq [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) (s : S) :
    sgPolicyValue P r γ π₁ π₂ s = mgPolicyCost r π₁ π₂ s +
      γ * ∑ s', mgPolicyTransitionMatrix P π₁ π₂ s s' * sgPolicyValue P r γ π₁ π₂ s' := by
  simpa [sgPolicyValue_eq_mgRegPolicyValue] using
    mgRegPolicyValue_bellman_eq hP r (fun _ ↦ 0) (fun _ ↦ 0) hγ₀ hγ₁ 0 hπ₁ hπ₂ s

/-- Resolvent difference identity between `sgPolicyValue P r γ π₁ π₂` and any state vector $v$. -/
theorem sgPolicyValue_sub_vec_eq [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) (v : S → ℝ) :
    sgPolicyValue P r γ π₁ π₂ - v =
      (1 - γ • mgPolicyTransitionMatrix P π₁ π₂)⁻¹ *ᵥ
        (mgPolicyCost r π₁ π₂ + γ • (mgPolicyTransitionMatrix P π₁ π₂ *ᵥ v) - v) := by
  let M := mgPolicyTransitionMatrix P π₁ π₂
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix
      (isStochasticMatrix_mgPolicyTransitionMatrix hP hπ₁ hπ₂) hγ₀ hγ₁)
  have hv : (1 - γ • M)⁻¹ *ᵥ ((1 - γ • M) *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have hsub : mgPolicyCost r π₁ π₂ + γ • (M *ᵥ v) - v =
      mgPolicyCost r π₁ π₂ - (1 - γ • M) *ᵥ v := by
    ext s
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply]
    ring
  rw [hsub, mulVec_sub, hv, sgPolicyValue_def]

/-- Uniqueness of the Bellman policy value fixed point: if $v$ satisfies the Bellman equation for
$(\pi^1, \pi^2)$, then $v = v(\cdot, \pi^1, \pi^2)$. -/
theorem eq_sgPolicyValue_of_bellman_eq [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) {v : S → ℝ}
    (hv : ∀ s, v s = mgPolicyCost r π₁ π₂ s +
      γ * ∑ s', mgPolicyTransitionMatrix P π₁ π₂ s s' * v s') :
    v = sgPolicyValue P r γ π₁ π₂ := by
  have hdiff := sgPolicyValue_sub_vec_eq hP r hγ₀ hγ₁ hπ₁ hπ₂ v
  have hzero : mgPolicyCost r π₁ π₂ + γ • (mgPolicyTransitionMatrix P π₁ π₂ *ᵥ v) - v = 0 := by
    ext s
    have hvs := hv s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Pi.zero_apply]
    linarith
  rw [hzero, mulVec_zero] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- Bellman superharmonic comparison: if
$v(s) \ge r_{\pi^1, \pi^2}(s) + \gamma (P_{\pi^1, \pi^2} v)(s)$ for every $s \in S$, then
$v(s) \ge v(s, \pi^1, \pi^2)$ for every $s \in S$. -/
theorem sgPolicyValue_le_of_bellman_ge [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) {v : S → ℝ}
    (hv : ∀ s, mgPolicyCost r π₁ π₂ s +
      γ * ∑ s', mgPolicyTransitionMatrix P π₁ π₂ s s' * v s' ≤ v s) (s : S) :
    sgPolicyValue P r γ π₁ π₂ s ≤ v s := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hπ₁ hπ₂
  have hdiff := congr_fun (sgPolicyValue_sub_vec_eq hP r hγ₀ hγ₁ hπ₁ hπ₂ v) s
  rw [Pi.sub_apply] at hdiff
  have hle : mgPolicyCost r π₁ π₂ + γ • (mgPolicyTransitionMatrix P π₁ π₂ *ᵥ v) - v ≤ 0 := by
    intro s'
    have hvs := hv s'
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Pi.zero_apply]
    linarith
  have hmono := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hle s
  rw [mulVec_zero, Pi.zero_apply] at hmono
  linarith

/-- Player 1's infinite-horizon discounted value function $v^1(s, \pi^1, \pi^2)$ in a two-player
stochastic game $G$. -/
noncomputable def sgPlayerOneValue [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) : S → ℝ :=
  sgPolicyValue G.P G.r₁ G.γ₁ π₁ π₂

/-- Player 2's infinite-horizon discounted value function $v^2(s, \pi^1, \pi^2)$ in a two-player
stochastic game $G$. -/
noncomputable def sgPlayerTwoValue [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) : S → ℝ :=
  sgPolicyValue G.P G.r₂ G.γ₂ π₁ π₂

@[simp]
lemma sgPlayerOneValue_def [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) :
    sgPlayerOneValue G π₁ π₂ = sgPolicyValue G.P G.r₁ G.γ₁ π₁ π₂ := by rfl

@[simp]
lemma sgPlayerTwoValue_def [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) :
    sgPlayerTwoValue G π₁ π₂ = sgPolicyValue G.P G.r₂ G.γ₂ π₁ π₂ := by rfl

/-- A pair of stationary mixed strategies $(\pi_*^1, \pi_*^2)$ is a discounted value-function Nash
equilibrium of $G$ if both policies are row-stochastic and neither player can increase their
discounted value function $v^i(s, \pi^1, \pi^2)$ at any state $s \in S$ by unilateral deviation to
another row-stochastic stationary policy. -/
@[expose]
def IsValueNashEquilibrium [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) : Prop :=
  IsStochasticMatrix π₁ ∧ IsStochasticMatrix π₂ ∧
    (∀ π₁' : Matrix S A₁ ℝ, IsStochasticMatrix π₁' →
      ∀ s : S, sgPlayerOneValue G π₁' π₂ s ≤ sgPlayerOneValue G π₁ π₂ s) ∧
    (∀ π₂' : Matrix S A₂ ℝ, IsStochasticMatrix π₂' →
      ∀ s : S, sgPlayerTwoValue G π₁ π₂' s ≤ sgPlayerTwoValue G π₁ π₂ s)

lemma isValueNashEquilibrium_iff [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ} :
    IsValueNashEquilibrium G π₁ π₂ ↔
      IsStochasticMatrix π₁ ∧ IsStochasticMatrix π₂ ∧
        (∀ π₁' : Matrix S A₁ ℝ, IsStochasticMatrix π₁' →
          ∀ s : S, sgPlayerOneValue G π₁' π₂ s ≤ sgPlayerOneValue G π₁ π₂ s) ∧
        (∀ π₂' : Matrix S A₂ ℝ, IsStochasticMatrix π₂' →
          ∀ s : S, sgPlayerTwoValue G π₁ π₂' s ≤ sgPlayerTwoValue G π₁ π₂ s) :=
  Iff.rfl

/-! ### 2. Full-information $Q$-functions, Example 2.1, and mixed-strategy Nash equilibrium -/

/-- Closed-form full-information policy $Q$-function
$$Q^i(s, a^1, a^2) = r^i(s, a^1, a^2) +
\gamma_i \sum_{s' \in S} p(s' \mid s, a^1, a^2)\, v^i(s', \pi^1, \pi^2)$$
associated with a stationary policy pair $(\pi^1, \pi^2)$. When $(\pi^1, \pi^2)$ is a Nash
equilibrium, this yields the Nash $Q$-functions $Q_*^i$ of Definition 2.4. -/
noncomputable def sgFullInfoPolicyQ [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) (s : S) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  mgQValue P r γ (sgPolicyValue P r γ π₁ π₂) s a₁ a₂

@[simp]
lemma sgFullInfoPolicyQ_apply [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) (s : S) (a₁ : A₁) (a₂ : A₂) :
    sgFullInfoPolicyQ P r γ π₁ π₂ s a₁ a₂ =
      r s a₁ a₂ + γ * ∑ s', P s a₁ a₂ s' * sgPolicyValue P r γ π₁ π₂ s' := by rfl

/-- State $Q$-matrix $Q(s) \in \mathbb{R}^{A^1 \times A^2}$ extracted from a joint state-action
function $Q : S \to A^1 \to A^2 \to \mathbb{R}$ at state $s \in S$, with entries
$(Q(s))_{a^1, a^2} = Q(s, a^1, a^2)$. -/
def sgStateQMatrix (Q : S → A₁ → A₂ → ℝ) (s : S) : Matrix A₁ A₂ ℝ :=
  Matrix.of fun a₁ a₂ ↦ Q s a₁ a₂

@[simp]
lemma sgStateQMatrix_apply (Q : S → A₁ → A₂ → ℝ) (s : S) (a₁ : A₁) (a₂ : A₂) :
    sgStateQMatrix Q s a₁ a₂ = Q s a₁ a₂ := by rfl

/-- A pure action pair $(a_*^1, a_*^2) \in A^1 \times A^2$ is a pure-strategy Nash equilibrium of
the bimatrix game $(Q_1, Q_2)$ if $Q_1(a_*^1, a_*^2) \ge Q_1(a^1, a_*^2)$ for all $a^1 \in A^1$
and $Q_2(a_*^1, a_*^2) \ge Q_2(a_*^1, a^2)$ for all $a^2 \in A^2$. -/
def IsPureBimatrixNash (Q₁ Q₂ : Matrix A₁ A₂ ℝ) (a₁ : A₁) (a₂ : A₂) : Prop :=
  (∀ a₁' : A₁, Q₁ a₁' a₂ ≤ Q₁ a₁ a₂) ∧ (∀ a₂' : A₂, Q₂ a₁ a₂' ≤ Q₂ a₁ a₂)

lemma isPureBimatrixNash_iff {Q₁ Q₂ : Matrix A₁ A₂ ℝ} {a₁ : A₁} {a₂ : A₂} :
    IsPureBimatrixNash Q₁ Q₂ a₁ a₂ ↔
      (∀ a₁' : A₁, Q₁ a₁' a₂ ≤ Q₁ a₁ a₂) ∧ (∀ a₂' : A₂, Q₂ a₁ a₂' ≤ Q₂ a₁ a₂) :=
  Iff.rfl

/-- A tuple $(Q_*^1, Q_*^2, a_*^1, a_*^2)$ satisfies the full-information pure-strategy Nash
$Q$-equations of $G$ if
$Q_*^i(s, a^1, a^2) = r^i(s, a^1, a^2) + \gamma_i \sum_{s' \in S} p(s' \mid s, a^1, a^2)
Q_*^i(s', a_*^1(s'), a_*^2(s'))$ for $i \in \{1, 2\}$ and $(a_*^1(s), a_*^2(s))$ is a
pure-strategy Nash equilibrium of $(Q_*^1(s), Q_*^2(s))$ at every state $s \in S$. -/
def IsFullInfoPureNashQ [Fintype S] (G : TwoPlayerStochasticGame S A₁ A₂)
    (Q₁ Q₂ : S → A₁ → A₂ → ℝ) (a₁ : S → A₁) (a₂ : S → A₂) : Prop :=
  (∀ s a₁' a₂', Q₁ s a₁' a₂' = G.r₁ s a₁' a₂' +
    G.γ₁ * ∑ s', G.P s a₁' a₂' s' * Q₁ s' (a₁ s') (a₂ s')) ∧
  (∀ s a₁' a₂', Q₂ s a₁' a₂' = G.r₂ s a₁' a₂' +
    G.γ₂ * ∑ s', G.P s a₁' a₂' s' * Q₂ s' (a₁ s') (a₂ s')) ∧
  (∀ s, IsPureBimatrixNash (sgStateQMatrix Q₁ s) (sgStateQMatrix Q₂ s) (a₁ s) (a₂ s))

lemma isFullInfoPureNashQ_iff [Fintype S] {G : TwoPlayerStochasticGame S A₁ A₂}
    {Q₁ Q₂ : S → A₁ → A₂ → ℝ} {a₁ : S → A₁} {a₂ : S → A₂} :
    IsFullInfoPureNashQ G Q₁ Q₂ a₁ a₂ ↔
      (∀ s a₁' a₂', Q₁ s a₁' a₂' = G.r₁ s a₁' a₂' +
        G.γ₁ * ∑ s', G.P s a₁' a₂' s' * Q₁ s' (a₁ s') (a₂ s')) ∧
      (∀ s a₁' a₂', Q₂ s a₁' a₂' = G.r₂ s a₁' a₂' +
        G.γ₂ * ∑ s', G.P s a₁' a₂' s' * Q₂ s' (a₁ s') (a₂ s')) ∧
      (∀ s, IsPureBimatrixNash (sgStateQMatrix Q₁ s) (sgStateQMatrix Q₂ s) (a₁ s) (a₂ s)) :=
  Iff.rfl

/-- Bilinear distribution vector multiplication for $\pi^1 : A^1 \to \mathbb{R}$,
$\pi^2 : A^2 \to \mathbb{R}$, and $Q \in \mathbb{R}^{A^1 \times A^2}$:
$$\pi^1 \pi^2 Q = \sum_{a^1 \in A^1} \sum_{a^2 \in A^2} \pi^1(a^1)\, Q_{a^1, a^2}\, \pi^2(a^2).$$ -/
def sgDistVecMul [Fintype A₁] [Fintype A₂]
    (π₁ : A₁ → ℝ) (π₂ : A₂ → ℝ) (Q : Matrix A₁ A₂ ℝ) : ℝ :=
  ∑ a₁, ∑ a₂, π₁ a₁ * Q a₁ a₂ * π₂ a₂

@[simp]
lemma sgDistVecMul_apply [Fintype A₁] [Fintype A₂]
    (π₁ : A₁ → ℝ) (π₂ : A₂ → ℝ) (Q : Matrix A₁ A₂ ℝ) :
    sgDistVecMul π₁ π₂ Q = ∑ a₁, ∑ a₂, π₁ a₁ * Q a₁ a₂ * π₂ a₂ := by rfl

/-- Matrix-vector bilinear representation of distribution vector multiplication:
$\pi^1 \pi^2 Q = (\pi^1)^\top Q \pi^2 = (\pi^1 \mathbin{{}_v*} Q) \cdot \pi^2$. -/
theorem sgDistVecMul_eq_vecMul_dotProduct [Fintype A₁] [Fintype A₂]
    (π₁ : A₁ → ℝ) (π₂ : A₂ → ℝ) (Q : Matrix A₁ A₂ ℝ) :
    sgDistVecMul π₁ π₂ Q = (π₁ ᵥ* Q) ⬝ᵥ π₂ := by
  simp only [sgDistVecMul_apply, dotProduct, vecMul, sum_mul]
  rw [Finset.sum_comm]

/-- Evaluation of `sgDistVecMul` on state rows of policies $(\pi^1, \pi^2)$ and the state
$Q$-matrix `sgStateQMatrix Q s` equals `mgPolicyCost Q π₁ π₂ s`. -/
theorem sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost [Fintype A₁] [Fintype A₂]
    (Q : S → A₁ → A₂ → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) (s : S) :
    sgDistVecMul (π₁ s) (π₂ s) (sgStateQMatrix Q s) = mgPolicyCost Q π₁ π₂ s := by
  simp only [sgDistVecMul_apply, sgStateQMatrix_apply, mgPolicyCost_apply]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem sgDistVecMul_sgDiracDist [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    (a₁ : A₁) (a₂ : A₂) (Q : Matrix A₁ A₂ ℝ) :
    sgDistVecMul (sgDiracDist a₁) (sgDiracDist a₂) Q = Q a₁ a₂ := by
  simp [sgDistVecMul_apply]

/-- Explicit $3 \times 4$ bilinear expectation expansion for action spaces
$A^1 = \mathrm{Fin}\, 3$ and $A^2 = \mathrm{Fin}\, 4$:
$$\pi^1(s)^\top Q^i(s)\, \pi^2(s) =
\sum_{\ell = 0}^2 \sum_{k = 0}^3 Q^i(s, \ell, k)\, \pi^1(s, \ell)\, \pi^2(s, k).$$ -/
theorem example21_threeByFour_expansion
    (Q : Matrix (Fin 3) (Fin 4) ℝ) (π₁ : Fin 3 → ℝ) (π₂ : Fin 4 → ℝ) :
    (π₁ ᵥ* Q) ⬝ᵥ π₂ = ∑ ℓ : Fin 3, ∑ k : Fin 4, Q ℓ k * π₁ ℓ * π₂ k ∧
      (π₁ ᵥ* Q) ⬝ᵥ π₂ =
        (Q 0 0 * π₁ 0 * π₂ 0 + Q 0 1 * π₁ 0 * π₂ 1 +
          Q 0 2 * π₁ 0 * π₂ 2 + Q 0 3 * π₁ 0 * π₂ 3) +
        (Q 1 0 * π₁ 1 * π₂ 0 + Q 1 1 * π₁ 1 * π₂ 1 +
          Q 1 2 * π₁ 1 * π₂ 2 + Q 1 3 * π₁ 1 * π₂ 3) +
        (Q 2 0 * π₁ 2 * π₂ 0 + Q 2 1 * π₁ 2 * π₂ 1 +
          Q 2 2 * π₁ 2 * π₂ 2 + Q 2 3 * π₁ 2 * π₂ 3) := by
  have h1 : (π₁ ᵥ* Q) ⬝ᵥ π₂ = ∑ ℓ : Fin 3, ∑ k : Fin 4, Q ℓ k * π₁ ℓ * π₂ k := by
    rw [← sgDistVecMul_eq_vecMul_dotProduct, sgDistVecMul_apply]
    exact sum_congr rfl fun ℓ _ ↦ sum_congr rfl fun k _ ↦ by ring
  refine ⟨h1, ?_⟩
  rw [h1, Fin.sum_univ_three]
  simp only [Fin.sum_univ_four]

/-- A pair of distribution vectors $(\pi_*^1, \pi_*^2) \in \mathcal{P}(A^1) \times \mathcal{P}(A^2)$
is a mixed-strategy Nash equilibrium of the bimatrix game $(Q_1, Q_2)$ if
$\pi_*^1 \pi_*^2 Q_1 \ge p_1 \pi_*^2 Q_1$ for all $p_1 \in \mathcal{P}(A^1)$ and
$\pi_*^1 \pi_*^2 Q_2 \ge \pi_*^1 p_2 Q_2$ for all $p_2 \in \mathcal{P}(A^2)$. -/
@[expose]
def IsStateMixedNashEquilibrium [Fintype A₁] [Fintype A₂]
    (Q₁ Q₂ : Matrix A₁ A₂ ℝ) (π₁ : A₁ → ℝ) (π₂ : A₂ → ℝ) : Prop :=
  IsProbDist π₁ ∧ IsProbDist π₂ ∧
    (∀ p₁ : A₁ → ℝ, IsProbDist p₁ → sgDistVecMul p₁ π₂ Q₁ ≤ sgDistVecMul π₁ π₂ Q₁) ∧
    (∀ p₂ : A₂ → ℝ, IsProbDist p₂ → sgDistVecMul π₁ p₂ Q₂ ≤ sgDistVecMul π₁ π₂ Q₂)

lemma isStateMixedNashEquilibrium_iff [Fintype A₁] [Fintype A₂]
    {Q₁ Q₂ : Matrix A₁ A₂ ℝ} {π₁ : A₁ → ℝ} {π₂ : A₂ → ℝ} :
    IsStateMixedNashEquilibrium Q₁ Q₂ π₁ π₂ ↔
      IsProbDist π₁ ∧ IsProbDist π₂ ∧
        (∀ p₁ : A₁ → ℝ, IsProbDist p₁ → sgDistVecMul p₁ π₂ Q₁ ≤ sgDistVecMul π₁ π₂ Q₁) ∧
        (∀ p₂ : A₂ → ℝ, IsProbDist p₂ → sgDistVecMul π₁ p₂ Q₂ ≤ sgDistVecMul π₁ π₂ Q₂) :=
  Iff.rfl

section BimatrixBridge

universe u v

/-- Two-player action-type family indexed by `Fin 2`, lifting `A₁` and `A₂` to a common
universe so `GameTheory.IsMixedNashEquilibrium` applies directly across arbitrary universes. -/
abbrev sgBimatrixAct (A₁ : Type u) (A₂ : Type v) : Fin 2 → Type (max u v)
  | ⟨0, _⟩ => ULift.{v} A₁
  | ⟨1, _⟩ => ULift.{u} A₂

/-- `Fintype` instance on `sgBimatrixAct A₁ A₂ i` inherited from `[Fintype A₁]` and
`[Fintype A₂]`. -/
instance instFintypeSgBimatrixAct {A₁ : Type u} {A₂ : Type v}
    [Fintype A₁] [Fintype A₂] : ∀ i : Fin 2, Fintype (sgBimatrixAct A₁ A₂ i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (ULift.{v} A₁))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (ULift.{u} A₂))

/-- Normal-form two-player payoff map associated with state $Q$-matrices $(Q_1, Q_2)$. -/
def sgBimatrixPayoff {A₁ : Type u} {A₂ : Type v}
    (Q₁ Q₂ : Matrix A₁ A₂ ℝ) (i : Fin 2)
    (a : ∀ j, sgBimatrixAct A₁ A₂ j) : ℝ :=
  if i = 0 then Q₁ (a 0).down (a 1).down else Q₂ (a 0).down (a 1).down

/-- Canonical embedding of a discrete probability distribution `IsProbDist p` into
`Convexity.StdSimplex ℝ X`. -/
noncomputable def sgProbDistToStdSimplex {X : Type*} [Fintype X]
    {p : X → ℝ} (hp : IsProbDist p) : Convexity.StdSimplex ℝ X :=
  (isProbDist_iff_mem_stdSimplex.mp hp).choose

private lemma sgProbDistToStdSimplex_weights {X : Type*} [Fintype X]
    {p : X → ℝ} (hp : IsProbDist p) :
    ((sgProbDistToStdSimplex hp).weights : X → ℝ) = p :=
  (isProbDist_iff_mem_stdSimplex.mp hp).choose_spec

/-- Canonical pair of `Convexity.StdSimplex` strategies for the lifted bimatrix game
`sgBimatrixAct A₁ A₂` induced by `(π₁, π₂)`. -/
noncomputable def sgBimatrixStrategy {A₁ : Type u} {A₂ : Type v}
    [Fintype A₁] [Fintype A₂] {π₁ : A₁ → ℝ} {π₂ : A₂ → ℝ}
    (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂) :
    ∀ j : Fin 2, Convexity.StdSimplex ℝ (sgBimatrixAct A₁ A₂ j)
  | ⟨0, _⟩ => sgProbDistToStdSimplex (hπ₁.comp_equiv Equiv.ulift)
  | ⟨1, _⟩ => sgProbDistToStdSimplex (hπ₂.comp_equiv Equiv.ulift)

private lemma sgBimatrixStrategy_zero_weights {A₁ : Type u} {A₂ : Type v}
    [Fintype A₁] [Fintype A₂] {π₁ : A₁ → ℝ} {π₂ : A₂ → ℝ}
    (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂) (a₁ : A₁) :
    (sgBimatrixStrategy hπ₁ hπ₂ 0).weights ⟨a₁⟩ = π₁ a₁ :=
  congr_fun (sgProbDistToStdSimplex_weights (hπ₁.comp_equiv Equiv.ulift)) ⟨a₁⟩

private lemma sgBimatrixStrategy_one_weights {A₁ : Type u} {A₂ : Type v}
    [Fintype A₁] [Fintype A₂] {π₁ : A₁ → ℝ} {π₂ : A₂ → ℝ}
    (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂) (a₂ : A₂) :
    (sgBimatrixStrategy hπ₁ hπ₂ 1).weights ⟨a₂⟩ = π₂ a₂ :=
  congr_fun (sgProbDistToStdSimplex_weights (hπ₂.comp_equiv Equiv.ulift)) ⟨a₂⟩

private lemma mixedPayoff_sgBimatrixPayoff_zero {A₁ : Type u} {A₂ : Type v}
    [Fintype A₁] [Fintype A₂] (Q₁ Q₂ : Matrix A₁ A₂ ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (sgBimatrixAct A₁ A₂ j)) :
    GameTheory.mixedPayoff (sgBimatrixPayoff Q₁ Q₂) 0 σ =
      sgDistVecMul (fun a₁ ↦ (σ 0).weights ⟨a₁⟩) (fun a₂ ↦ (σ 1).weights ⟨a₂⟩) Q₁ := by
  classical
  rw [GameTheory.mixedPayoff_apply, sgDistVecMul_apply]
  have hprod :
      (∑ a : (∀ j, sgBimatrixAct A₁ A₂ j),
        (∏ j : Fin 2, (σ j).weights (a j)) * sgBimatrixPayoff Q₁ Q₂ 0 a) =
        ∑ a₁ : ULift.{v} A₁, ∑ a₂ : ULift.{u} A₂,
          (σ 0).weights a₁ * Q₁ a₁.down a₂.down * (σ 1).weights a₂ := by
    let e : (∀ j, sgBimatrixAct A₁ A₂ j) ≃ ULift.{v} A₁ × ULift.{u} A₂ :=
      { toFun := fun a ↦ (a 0, a 1)
        invFun := fun p j ↦ match j with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2
        left_inv := fun a ↦ funext fun j ↦ by fin_cases j <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun a₁ _ ↦ sum_congr rfl fun a₂ _ ↦ ?_
    simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_two, sgBimatrixPayoff, ↓reduceIte]
    ring
  rw [hprod, ← Equiv.sum_comp (Equiv.ulift.symm : A₁ ≃ ULift.{v} A₁)]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.ulift.symm : A₂ ≃ ULift.{u} A₂)]
  rfl

private lemma mixedPayoff_sgBimatrixPayoff_one {A₁ : Type u} {A₂ : Type v}
    [Fintype A₁] [Fintype A₂] (Q₁ Q₂ : Matrix A₁ A₂ ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (sgBimatrixAct A₁ A₂ j)) :
    GameTheory.mixedPayoff (sgBimatrixPayoff Q₁ Q₂) 1 σ =
      sgDistVecMul (fun a₁ ↦ (σ 0).weights ⟨a₁⟩) (fun a₂ ↦ (σ 1).weights ⟨a₂⟩) Q₂ := by
  classical
  rw [GameTheory.mixedPayoff_apply, sgDistVecMul_apply]
  have hprod :
      (∑ a : (∀ j, sgBimatrixAct A₁ A₂ j),
        (∏ j : Fin 2, (σ j).weights (a j)) * sgBimatrixPayoff Q₁ Q₂ 1 a) =
        ∑ a₁ : ULift.{v} A₁, ∑ a₂ : ULift.{u} A₂,
          (σ 0).weights a₁ * Q₂ a₁.down a₂.down * (σ 1).weights a₂ := by
    let e : (∀ j, sgBimatrixAct A₁ A₂ j) ≃ ULift.{v} A₁ × ULift.{u} A₂ :=
      { toFun := fun a ↦ (a 0, a 1)
        invFun := fun p j ↦ match j with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2
        left_inv := fun a ↦ funext fun j ↦ by fin_cases j <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun a₁ _ ↦ sum_congr rfl fun a₂ _ ↦ ?_
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_two, sgBimatrixPayoff, h10, ↓reduceIte]
    ring
  rw [hprod, ← Equiv.sum_comp (Equiv.ulift.symm : A₁ ≃ ULift.{v} A₁)]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.ulift.symm : A₂ ≃ ULift.{u} A₂)]
  rfl

/-- Bridge between `IsStateMixedNashEquilibrium` and `GameTheory.IsMixedNashEquilibrium` on
canonical standard simplices. -/
theorem isStateMixedNashEquilibrium_iff_isMixedNashEquilibrium {A₁ : Type u} {A₂ : Type v}
    [Fintype A₁] [Fintype A₂] (Q₁ Q₂ : Matrix A₁ A₂ ℝ)
    {π₁ : A₁ → ℝ} {π₂ : A₂ → ℝ} (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂) :
    IsStateMixedNashEquilibrium Q₁ Q₂ π₁ π₂ ↔
      GameTheory.IsMixedNashEquilibrium (sgBimatrixPayoff Q₁ Q₂)
        (sgBimatrixStrategy hπ₁ hπ₂) := by
  classical
  have hσ₀ : ∀ a₁, (sgBimatrixStrategy hπ₁ hπ₂ 0).weights ⟨a₁⟩ = π₁ a₁ :=
    sgBimatrixStrategy_zero_weights hπ₁ hπ₂
  have hσ₁ : ∀ a₂, (sgBimatrixStrategy hπ₁ hπ₂ 1).weights ⟨a₂⟩ = π₂ a₂ :=
    sgBimatrixStrategy_one_weights hπ₁ hπ₂
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [isStateMixedNashEquilibrium_iff, GameTheory.isMixedNashEquilibrium_iff]
  simp only [hπ₁, hπ₂, true_and]
  constructor
  · rintro ⟨hopt₁, hopt₂⟩
    rw [Fin.forall_fin_two]
    refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
    · have hτ : IsProbDist (fun a₁ ↦ τ.weights ⟨a₁⟩) :=
        (isProbDist_weights τ).comp_equiv Equiv.ulift.symm
      rw [mixedPayoff_sgBimatrixPayoff_zero, mixedPayoff_sgBimatrixPayoff_zero]
      have h00 : Function.update (sgBimatrixStrategy hπ₁ hπ₂) 0 τ 0 = τ :=
        Function.update_self 0 τ (sgBimatrixStrategy hπ₁ hπ₂)
      have h01' : Function.update (sgBimatrixStrategy hπ₁ hπ₂) 0 τ 1 =
          sgBimatrixStrategy hπ₁ hπ₂ 1 :=
        Function.update_of_ne h10 τ (sgBimatrixStrategy hπ₁ hπ₂)
      simp only [h00, h01', hσ₀, hσ₁]
      exact hopt₁ (fun a₁ ↦ τ.weights ⟨a₁⟩) hτ
    · have hτ : IsProbDist (fun a₂ ↦ τ.weights ⟨a₂⟩) :=
        (isProbDist_weights τ).comp_equiv Equiv.ulift.symm
      rw [mixedPayoff_sgBimatrixPayoff_one, mixedPayoff_sgBimatrixPayoff_one]
      have h10' : Function.update (sgBimatrixStrategy hπ₁ hπ₂) 1 τ 0 =
          sgBimatrixStrategy hπ₁ hπ₂ 0 :=
        Function.update_of_ne h01 τ (sgBimatrixStrategy hπ₁ hπ₂)
      have h11 : Function.update (sgBimatrixStrategy hπ₁ hπ₂) 1 τ 1 = τ :=
        Function.update_self 1 τ (sgBimatrixStrategy hπ₁ hπ₂)
      simp only [h10', h11, hσ₀, hσ₁]
      exact hopt₂ (fun a₂ ↦ τ.weights ⟨a₂⟩) hτ
  · intro hNash
    refine ⟨fun p₁ hp₁ ↦ ?_, fun p₂ hp₂ ↦ ?_⟩
    · let τ : Convexity.StdSimplex ℝ (sgBimatrixAct A₁ A₂ 0) :=
        sgProbDistToStdSimplex (hp₁.comp_equiv Equiv.ulift)
      have hτ : ∀ a₁, τ.weights ⟨a₁⟩ = p₁ a₁ := fun a₁ ↦
        congr_fun (sgProbDistToStdSimplex_weights (hp₁.comp_equiv Equiv.ulift)) ⟨a₁⟩
      have h0 := hNash 0 τ
      rw [mixedPayoff_sgBimatrixPayoff_zero, mixedPayoff_sgBimatrixPayoff_zero] at h0
      have h00 : Function.update (sgBimatrixStrategy hπ₁ hπ₂) 0 τ 0 = τ :=
        Function.update_self 0 τ (sgBimatrixStrategy hπ₁ hπ₂)
      have h01' : Function.update (sgBimatrixStrategy hπ₁ hπ₂) 0 τ 1 =
          sgBimatrixStrategy hπ₁ hπ₂ 1 :=
        Function.update_of_ne h10 τ (sgBimatrixStrategy hπ₁ hπ₂)
      simp only [h00, h01', hσ₀, hσ₁, hτ] at h0
      exact h0
    · let τ : Convexity.StdSimplex ℝ (sgBimatrixAct A₁ A₂ 1) :=
        sgProbDistToStdSimplex (hp₂.comp_equiv Equiv.ulift)
      have hτ : ∀ a₂, τ.weights ⟨a₂⟩ = p₂ a₂ := fun a₂ ↦
        congr_fun (sgProbDistToStdSimplex_weights (hp₂.comp_equiv Equiv.ulift)) ⟨a₂⟩
      have h1 := hNash 1 τ
      rw [mixedPayoff_sgBimatrixPayoff_one, mixedPayoff_sgBimatrixPayoff_one] at h1
      have h10' : Function.update (sgBimatrixStrategy hπ₁ hπ₂) 1 τ 0 =
          sgBimatrixStrategy hπ₁ hπ₂ 0 :=
        Function.update_of_ne h01 τ (sgBimatrixStrategy hπ₁ hπ₂)
      have h11 : Function.update (sgBimatrixStrategy hπ₁ hπ₂) 1 τ 1 = τ :=
        Function.update_self 1 τ (sgBimatrixStrategy hπ₁ hπ₂)
      simp only [h10', h11, hσ₀, hσ₁, hτ] at h1
      exact h1

/-- Nash's theorem specialized to two-player bimatrix games: for any finite nonempty action spaces
$A^1, A^2$ and matrices $Q_1, Q_2 \in \mathbb{R}^{A^1 \times A^2}$, there exists a mixed-strategy
Nash equilibrium $(\pi_*^1, \pi_*^2) \in \mathcal{P}(A^1) \times \mathcal{P}(A^2)$. -/
theorem exists_isStateMixedNashEquilibrium {A₁ : Type u} {A₂ : Type v}
    [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] (Q₁ Q₂ : Matrix A₁ A₂ ℝ) :
    ∃ (π₁ : A₁ → ℝ) (π₂ : A₂ → ℝ), IsStateMixedNashEquilibrium Q₁ Q₂ π₁ π₂ := by
  classical
  have : ∀ i : Fin 2, Nonempty (sgBimatrixAct A₁ A₂ i) := fun i ↦ by
    fin_cases i
    · exact ⟨⟨Classical.arbitrary A₁⟩⟩
    · exact ⟨⟨Classical.arbitrary A₂⟩⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨σ, hσ⟩ := GameTheory.exists_isMixedNashEquilibrium (sgBimatrixPayoff Q₁ Q₂)
  let π₁ : A₁ → ℝ := fun a₁ ↦ (σ 0).weights ⟨a₁⟩
  let π₂ : A₂ → ℝ := fun a₂ ↦ (σ 1).weights ⟨a₂⟩
  have hπ₁ : IsProbDist π₁ := (isProbDist_weights (σ 0)).comp_equiv Equiv.ulift.symm
  have hπ₂ : IsProbDist π₂ := (isProbDist_weights (σ 1)).comp_equiv Equiv.ulift.symm
  refine ⟨π₁, π₂, ?_⟩
  rw [isStateMixedNashEquilibrium_iff]
  refine ⟨hπ₁, hπ₂, fun p₁ hp₁ ↦ ?_, fun p₂ hp₂ ↦ ?_⟩
  · let τ : Convexity.StdSimplex ℝ (sgBimatrixAct A₁ A₂ 0) :=
      sgProbDistToStdSimplex (hp₁.comp_equiv Equiv.ulift)
    have hτ : ∀ a₁, τ.weights ⟨a₁⟩ = p₁ a₁ := fun a₁ ↦
      congr_fun (sgProbDistToStdSimplex_weights (hp₁.comp_equiv Equiv.ulift)) ⟨a₁⟩
    have h0 := (GameTheory.isMixedNashEquilibrium_iff.mp hσ) 0 τ
    rw [mixedPayoff_sgBimatrixPayoff_zero, mixedPayoff_sgBimatrixPayoff_zero] at h0
    have h00 : Function.update σ 0 τ 0 = τ := Function.update_self 0 τ σ
    have h01' : Function.update σ 0 τ 1 = σ 1 := Function.update_of_ne h10 τ σ
    simp only [h00, h01', hτ] at h0
    exact h0
  · let τ : Convexity.StdSimplex ℝ (sgBimatrixAct A₁ A₂ 1) :=
      sgProbDistToStdSimplex (hp₂.comp_equiv Equiv.ulift)
    have hτ : ∀ a₂, τ.weights ⟨a₂⟩ = p₂ a₂ := fun a₂ ↦
      congr_fun (sgProbDistToStdSimplex_weights (hp₂.comp_equiv Equiv.ulift)) ⟨a₂⟩
    have h1 := (GameTheory.isMixedNashEquilibrium_iff.mp hσ) 1 τ
    rw [mixedPayoff_sgBimatrixPayoff_one, mixedPayoff_sgBimatrixPayoff_one] at h1
    have h10' : Function.update σ 1 τ 0 = σ 0 := Function.update_of_ne h01 τ σ
    have h11 : Function.update σ 1 τ 1 = τ := Function.update_self 1 τ σ
    simp only [h10', h11, hτ] at h1
    exact h1

end BimatrixBridge

/-- Equivalence between pure-strategy bimatrix Nash equilibrium and mixed-strategy bimatrix Nash
equilibrium for point-mass strategies $(\delta_{a_1}, \delta_{a_2})$. -/
theorem isStateMixedNashEquilibrium_sgDiracDist_iff [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] (Q₁ Q₂ : Matrix A₁ A₂ ℝ) (a₁ : A₁) (a₂ : A₂) :
    IsStateMixedNashEquilibrium Q₁ Q₂ (sgDiracDist a₁) (sgDiracDist a₂) ↔
      IsPureBimatrixNash Q₁ Q₂ a₁ a₂ := by
  rw [isStateMixedNashEquilibrium_iff, isPureBimatrixNash_iff]
  simp only [isProbDist_sgDiracDist, true_and, sgDistVecMul_sgDiracDist]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun a₁' ↦ ?_, fun a₂' ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun p₁ hp₁ ↦ ?_, fun p₂ hp₂ ↦ ?_⟩⟩
  · simpa [sgDistVecMul_sgDiracDist] using h₁ (sgDiracDist a₁') (isProbDist_sgDiracDist a₁')
  · simpa [sgDistVecMul_sgDiracDist] using h₂ (sgDiracDist a₂') (isProbDist_sgDiracDist a₂')
  · simp only [sgDistVecMul_apply, sum_mul_sgDiracDist]
    calc
      ∑ a₁', p₁ a₁' * Q₁ a₁' a₂ ≤ ∑ a₁', p₁ a₁' * Q₁ a₁ a₂ :=
        sum_le_sum fun a₁' _ ↦ mul_le_mul_of_nonneg_left (h₁ a₁') (hp₁.nonneg a₁')
      _ = Q₁ a₁ a₂ := by rw [← sum_mul, hp₁.sum_eq_one, one_mul]
  · simp only [sgDistVecMul_apply, sgDiracDist_apply]
    have hsum : (∑ a₁', ∑ a₂', (if a₁' = a₁ then 1 else 0) * Q₂ a₁' a₂' * p₂ a₂') =
        ∑ a₂', Q₂ a₁ a₂' * p₂ a₂' := by simp
    rw [hsum]
    calc
      ∑ a₂', Q₂ a₁ a₂' * p₂ a₂' ≤ ∑ a₂', Q₂ a₁ a₂ * p₂ a₂' :=
        sum_le_sum fun a₂' _ ↦ mul_le_mul_of_nonneg_right (h₂ a₂') (hp₂.nonneg a₂')
      _ = Q₂ a₁ a₂ := by rw [← mul_sum, hp₂.sum_eq_one, mul_one]

/-- A tuple $(Q_*^1, Q_*^2, \pi_*^1, \pi_*^2)$ satisfies the full-information mixed-strategy Nash
$Q$-system of $G$ if
$Q_*^i(s, a^1, a^2) = r^i(s, a^1, a^2) + \gamma_i \sum_{s' \in S} p(s' \mid s, a^1, a^2)
\pi_*^1(s') \pi_*^2(s') Q_*^i(s')$ for $i \in \{1, 2\}$ and $(\pi_*^1(s), \pi_*^2(s))$ is a
mixed-strategy Nash equilibrium of $(Q_*^1(s), Q_*^2(s))$ at every state $s \in S$. -/
@[expose]
def IsFullInfoMixedNashQ [Fintype S] [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (Q₁ Q₂ : S → A₁ → A₂ → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) : Prop :=
  (∀ s a₁ a₂, Q₁ s a₁ a₂ = G.r₁ s a₁ a₂ +
    G.γ₁ * ∑ s', G.P s a₁ a₂ s' * sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q₁ s')) ∧
  (∀ s a₁ a₂, Q₂ s a₁ a₂ = G.r₂ s a₁ a₂ +
    G.γ₂ * ∑ s', G.P s a₁ a₂ s' * sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q₂ s')) ∧
  (∀ s, IsStateMixedNashEquilibrium (sgStateQMatrix Q₁ s) (sgStateQMatrix Q₂ s) (π₁ s) (π₂ s))

lemma isFullInfoMixedNashQ_iff [Fintype S] [Fintype A₁] [Fintype A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} {Q₁ Q₂ : S → A₁ → A₂ → ℝ}
    {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ} :
    IsFullInfoMixedNashQ G Q₁ Q₂ π₁ π₂ ↔
      (∀ s a₁ a₂, Q₁ s a₁ a₂ = G.r₁ s a₁ a₂ +
        G.γ₁ * ∑ s', G.P s a₁ a₂ s' * sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q₁ s')) ∧
      (∀ s a₁ a₂, Q₂ s a₁ a₂ = G.r₂ s a₁ a₂ +
        G.γ₂ * ∑ s', G.P s a₁ a₂ s' * sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q₂ s')) ∧
      (∀ s, IsStateMixedNashEquilibrium
        (sgStateQMatrix Q₁ s) (sgStateQMatrix Q₂ s) (π₁ s) (π₂ s)) :=
  Iff.rfl

/-- Equivalence between the pure-strategy full-information Nash $Q$-equations and the
mixed-strategy full-information Nash $Q$-system evaluated at deterministic policies
`(sgPurePolicy a₁, sgPurePolicy a₂)`. -/
theorem isFullInfoPureNashQ_iff_isFullInfoMixedNashQ [Fintype S] [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] {G : TwoPlayerStochasticGame S A₁ A₂}
    {Q₁ Q₂ : S → A₁ → A₂ → ℝ} {a₁ : S → A₁} {a₂ : S → A₂} :
    IsFullInfoPureNashQ G Q₁ Q₂ a₁ a₂ ↔
      IsFullInfoMixedNashQ G Q₁ Q₂ (sgPurePolicy a₁) (sgPurePolicy a₂) := by
  simp only [isFullInfoPureNashQ_iff, isFullInfoMixedNashQ_iff, sgPurePolicy_row,
    sgDistVecMul_sgDiracDist, sgStateQMatrix_apply, isStateMixedNashEquilibrium_sgDiracDist_iff]

/-- State-action-pair step-size schedule for full-information Nash $Q$-learning:
$$\alpha_t(s, a^1, a^2) = c_t \mathbf{1}_{\{(s, a^1, a^2) = (s_t, a_t^1, a_t^2)\}}.$$ -/
def fullInfoStepSize [DecidableEq S] [DecidableEq A₁] [DecidableEq A₂]
    (c : ℕ → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (a₂_traj : ℕ → A₂)
    (t : ℕ) (s : S) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  if s = s_traj t ∧ a₁ = a₁_traj t ∧ a₂ = a₂_traj t then c t else 0

@[simp]
lemma fullInfoStepSize_apply [DecidableEq S] [DecidableEq A₁] [DecidableEq A₂]
    (c : ℕ → ℝ) (s_traj : ℕ → S) (a₁_traj : ℕ → A₁) (a₂_traj : ℕ → A₂)
    (t : ℕ) (s : S) (a₁ : A₁) (a₂ : A₂) :
    fullInfoStepSize c s_traj a₁_traj a₂_traj t s a₁ a₂ =
      if s = s_traj t ∧ a₁ = a₁_traj t ∧ a₂ = a₂_traj t then c t else 0 := by rfl

/-- One-step full-information Nash $Q$-learning update:
$$Q_{t+1}^i(s, a^1, a^2) = (1 - \alpha_t(s, a^1, a^2)) Q_t^i(s, a^1, a^2) +
\alpha_t(s, a^1, a^2)\bigl(r^i(s, a^1, a^2) +
\gamma_i \pi_t^1(s_{t+1}) \pi_t^2(s_{t+1}) Q_t^i(s_{t+1})\bigr).$$ -/
def fullInfoQLearningUpdate [Fintype A₁] [Fintype A₂]
    (r : S → A₁ → A₂ → ℝ) (γ : ℝ) (α : S → A₁ → A₂ → ℝ) (s_next : S)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) (Q : S → A₁ → A₂ → ℝ)
    (s : S) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  (1 - α s a₁ a₂) * Q s a₁ a₂ +
    α s a₁ a₂ * (r s a₁ a₂ + γ * sgDistVecMul (π₁ s_next) (π₂ s_next) (sgStateQMatrix Q s_next))

@[simp]
lemma fullInfoQLearningUpdate_apply [Fintype A₁] [Fintype A₂]
    (r : S → A₁ → A₂ → ℝ) (γ : ℝ) (α : S → A₁ → A₂ → ℝ) (s_next : S)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) (Q : S → A₁ → A₂ → ℝ)
    (s : S) (a₁ : A₁) (a₂ : A₂) :
    fullInfoQLearningUpdate r γ α s_next π₁ π₂ Q s a₁ a₂ =
      (1 - α s a₁ a₂) * Q s a₁ a₂ +
        α s a₁ a₂ *
          (r s a₁ a₂ + γ * sgDistVecMul (π₁ s_next) (π₂ s_next) (sgStateQMatrix Q s_next)) := by
  rfl

/-- Existence of a statewise mixed-strategy Nash equilibrium pair of row-stochastic policy
matrices $(\pi_t^1, \pi_t^2)$ for any pair of state-action $Q$-tables $(Q_1, Q_2)$, justifying the
$\mathrm{Nash} Q_t^i(s)$ selection step in `fullInfoQLearningUpdate`. -/
theorem exists_statewise_isStateMixedNashEquilibrium [Fintype A₁] [Nonempty A₁]
    [Fintype A₂] [Nonempty A₂] (Q₁ Q₂ : S → A₁ → A₂ → ℝ) :
    ∃ (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ),
      IsStochasticMatrix π₁ ∧ IsStochasticMatrix π₂ ∧
        ∀ s, IsStateMixedNashEquilibrium
          (sgStateQMatrix Q₁ s) (sgStateQMatrix Q₂ s) (π₁ s) (π₂ s) := by
  choose π₁ π₂ hπ using fun s ↦
    exists_isStateMixedNashEquilibrium (sgStateQMatrix Q₁ s) (sgStateQMatrix Q₂ s)
  refine ⟨Matrix.of π₁, Matrix.of π₂, ?_, ?_, hπ⟩
  · exact isStochasticMatrix_iff_forall_isProbDist.mpr fun s ↦
      (isStateMixedNashEquilibrium_iff.mp (hπ s)).1
  · exact isStochasticMatrix_iff_forall_isProbDist.mpr fun s ↦
      (isStateMixedNashEquilibrium_iff.mp (hπ s)).2.1

/-! ### 3. Partial-information marginal operators and stochastic $Q$-learning recursions -/

/-- Expected marginal $Q$-value $\overline{\pi}^i(s) \overline{Q}^i(s) =
\sum_{a \in A^i} \overline{\pi}^i(s, a) \overline{Q}^i(s, a)$ under a state action distribution
$\overline{\pi}^i(s)$. -/
def sgMarginalValue [Fintype A] (π : A → ℝ) (q : A → ℝ) : ℝ :=
  ∑ a, π a * q a

@[simp]
lemma sgMarginalValue_apply [Fintype A] (π : A → ℝ) (q : A → ℝ) :
    sgMarginalValue π q = ∑ a, π a * q a := by rfl

lemma sgMarginalValue_sgDiracDist [Fintype A] [DecidableEq A] (a : A) (q : A → ℝ) :
    sgMarginalValue (sgDiracDist a) q = q a :=
  sum_sgDiracDist_mul a q

/-- Under a probability distribution $\pi \in \mathcal{P}(A)$,
$|\sum_{a \in A} \pi(a) q(a)| \le \|q\|_\infty$. -/
theorem abs_sgMarginalValue_le_norm [Fintype A] {π : A → ℝ} (hπ : IsProbDist π) (q : A → ℝ) :
    |sgMarginalValue π q| ≤ ‖q‖ := by
  calc
    |∑ a, π a * q a| ≤ ∑ a, |π a * q a| := abs_sum_le_sum_abs _ _
    _ = ∑ a, π a * |q a| := sum_congr rfl fun a _ ↦ by
      rw [abs_mul, abs_of_nonneg (hπ.nonneg a)]
    _ ≤ ∑ a, π a * ‖q‖ := sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (Real.norm_eq_abs (q a) ▸ norm_le_pi_norm q a) (hπ.nonneg a)
    _ = ‖q‖ := by rw [← sum_mul, hπ.sum_eq_one, one_mul]

/-- Under a probability distribution $\pi \in \mathcal{P}(A)$ and pointwise bound $|q(a)| \le C$,
$|\sum_{a \in A} \pi(a) q(a)| \le C$. -/
theorem abs_sgMarginalValue_le [Fintype A] {π : A → ℝ} (hπ : IsProbDist π) {q : A → ℝ} {C : ℝ}
    (hq : ∀ a, |q a| ≤ C) : |sgMarginalValue π q| ≤ C := by
  calc
    |∑ a, π a * q a| ≤ ∑ a, |π a * q a| := abs_sum_le_sum_abs _ _
    _ = ∑ a, π a * |q a| := sum_congr rfl fun a _ ↦ by
      rw [abs_mul, abs_of_nonneg (hπ.nonneg a)]
    _ ≤ ∑ a, π a * C := sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hq a) (hπ.nonneg a)
    _ = C := by rw [← sum_mul, hπ.sum_eq_one, one_mul]

/-- Single-player marginal stage reward
$\overline{r}^i(s, a) = \sum_{b \in B} r(s, a, b) \overline{\pi}^{\mathrm{opp}}(s, b)$ obtained by
averaging the joint reward $r(s, a, b)$ against the opponent's state action distribution
$\overline{\pi}^{\mathrm{opp}}(s)$. -/
def sgMarginalReward [Fintype B]
    (r : S → A → B → ℝ) (π_opp : Matrix S B ℝ) (s : S) (a : A) : ℝ :=
  ∑ b, r s a b * π_opp s b

@[simp]
lemma sgMarginalReward_apply [Fintype B]
    (r : S → A → B → ℝ) (π_opp : Matrix S B ℝ) (s : S) (a : A) :
    sgMarginalReward r π_opp s a = ∑ b, r s a b * π_opp s b := by rfl

/-- Single-player marginal state-transition probability
$\overline{p}^i(s' \mid s, a) = \sum_{b \in B} P(s, a, b, s') \overline{\pi}^{\mathrm{opp}}(s, b)$
obtained by averaging the joint transition kernel $P(s, a, b, s')$ against the opponent's state
action distribution $\overline{\pi}^{\mathrm{opp}}(s)$. -/
def sgMarginalTransition [Fintype B]
    (P : S → A → B → S → ℝ) (π_opp : Matrix S B ℝ) (s : S) (a : A) (s' : S) : ℝ :=
  ∑ b, P s a b s' * π_opp s b

@[simp]
lemma sgMarginalTransition_apply [Fintype B]
    (P : S → A → B → S → ℝ) (π_opp : Matrix S B ℝ) (s : S) (a : A) (s' : S) :
    sgMarginalTransition P π_opp s a s' = ∑ b, P s a b s' * π_opp s b := by rfl

/-- When $P$ is a Markov game transition kernel and $\overline{\pi}^{\mathrm{opp}}$ is a
row-stochastic policy matrix, the marginal state-transition distribution
$\overline{p}^i(\cdot \mid s, a)$ is a probability distribution on $S$ for every $(s, a)$. -/
theorem isProbDist_sgMarginalTransition [Fintype S] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {π_opp : Matrix S B ℝ} (hπ : IsStochasticMatrix π_opp) (s : S) (a : A) :
    IsProbDist (sgMarginalTransition P π_opp s a) := by
  rw [isProbDist_iff]
  refine ⟨fun s' ↦ sum_nonneg fun b _ ↦ mul_nonneg (hP.nonneg s a b s') (hπ.nonneg s b), ?_⟩
  simp only [sgMarginalTransition_apply]
  rw [Finset.sum_comm]
  have hsum :
      (∑ b : B, ∑ s' : S, P s a b s' * π_opp s b) = ∑ b : B, π_opp s b := by
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← sum_mul, hP.sum_eq_one s a b, one_mul]
  rw [hsum]
  exact hπ.row_sum s

/-- Single-player marginal Bellman operator:
$$\mathcal{T}_{\overline{\pi}^i, \overline{\pi}^j}(\overline{Q}^i)(s, a^i) =
\sum_{a^j \in A^j} \left(r^i(s, a^1, a^2) +
\gamma_i \sum_{s' \in S} p(s' \mid s, a^1, a^2)\,
\overline{\pi}^i(s') \overline{Q}^i(s')\right) \overline{\pi}^j(s, a^j).$$ -/
@[expose]
def sgMarginalBellmanOp [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (π_opp : Matrix S B ℝ) (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  ∑ b, (r s a b + γ * ∑ s', P s a b s' * sgMarginalValue (π s') (Q s')) * π_opp s b

@[simp]
lemma sgMarginalBellmanOp_apply [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (π_opp : Matrix S B ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    sgMarginalBellmanOp P r γ π π_opp Q s a =
      ∑ b, (r s a b + γ * ∑ s', P s a b s' * sgMarginalValue (π s') (Q s')) * π_opp s b := by rfl

/-- Decomposition of the single-player marginal Bellman operator into the marginal stage reward
plus the discounted expected continuation value under the marginal state-transition distribution:
$$\mathcal{T}_{\overline{\pi}^i, \overline{\pi}^j}(\overline{Q}^i)(s, a^i) =
\overline{r}^i(s, a^i) + \gamma_i \sum_{s' \in S}
\overline{\pi}^i(s') \overline{Q}^i(s')\, \overline{p}^i(s' \mid s, a^i).$$ -/
theorem sgMarginalBellmanOp_eq_sgMarginalReward_add [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (π_opp : Matrix S B ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    sgMarginalBellmanOp P r γ π π_opp Q s a =
      sgMarginalReward r π_opp s a +
        γ * ∑ s', sgMarginalValue (π s') (Q s') * sgMarginalTransition P π_opp s a s' := by
  simp only [sgMarginalBellmanOp_apply, sgMarginalReward_apply, sgMarginalTransition_apply,
    add_mul, sum_add_distrib]
  refine congrArg (∑ b, r s a b * π_opp s b + ·) ?_
  simp only [mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s' _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

/-- Set of partial-information optimal mixed strategies for a state marginal $Q$-vector
$q : A^i \to \mathbb{R}$:
$$\mathcal{M}^i(q) = \left\{\overline{\pi}^i \in \mathcal{P}(A^i) \;\middle|\;
\overline{\pi}^i q \ge \pi^i q\ \forall \pi^i \in \mathcal{P}(A^i)\right\}.$$ -/
@[expose]
def sgOptimalMixedStrategies [Fintype A] (q : A → ℝ) : Set (A → ℝ) :=
  {π | IsProbDist π ∧ ∀ p : A → ℝ, IsProbDist p → sgMarginalValue p q ≤ sgMarginalValue π q}

@[simp]
theorem mem_sgOptimalMixedStrategies_iff [Fintype A] {q : A → ℝ} {π : A → ℝ} :
    π ∈ sgOptimalMixedStrategies q ↔
      IsProbDist π ∧ ∀ p : A → ℝ, IsProbDist p → sgMarginalValue p q ≤ sgMarginalValue π q :=
  Iff.rfl

/-- Bridge from `sgOptimalMixedStrategies` to `GameTheory.argmaxOn` on `{p | IsProbDist p}`. -/
theorem sgOptimalMixedStrategies_eq_argmaxOn [Fintype A] (q : A → ℝ) :
    sgOptimalMixedStrategies q =
      GameTheory.argmaxOn {p : A → ℝ | IsProbDist p} (fun q' p ↦ sgMarginalValue p q') q := by
  rfl

/-- Statewise lifting of $\mathcal{M}^i(\overline{Q})$ to full marginal $Q$-tables
$\overline{Q} : S \to A^i \to \mathbb{R}$. -/
@[expose]
def sgTableOptimalMixedStrategies [Fintype A] (Q : S → A → ℝ) : Set (Matrix S A ℝ) :=
  {π | ∀ s, π s ∈ sgOptimalMixedStrategies (Q s)}

@[simp]
theorem mem_sgTableOptimalMixedStrategies_iff [Fintype A] {Q : S → A → ℝ} {π : Matrix S A ℝ} :
    π ∈ sgTableOptimalMixedStrategies Q ↔ ∀ s, π s ∈ sgOptimalMixedStrategies (Q s) :=
  Iff.rfl

/-- Any policy matrix belonging to `sgTableOptimalMixedStrategies Q` is row-stochastic. -/
theorem isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies [Fintype A]
    {Q : S → A → ℝ} {π : Matrix S A ℝ} (hπ : π ∈ sgTableOptimalMixedStrategies Q) :
    IsStochasticMatrix π :=
  isStochasticMatrix_iff_forall_isProbDist.mpr fun s ↦
    (mem_sgOptimalMixedStrategies_iff.mp (hπ s)).1

/-- A 4-tuple $\langle \overline{Q}_*^1, \overline{Q}_*^2, \overline{\pi}_*^1,
\overline{\pi}_*^2 \rangle$ solves the partial-information marginal $Q$-function system of $G$ if
both marginal Bellman fixed-point equations hold and
$\overline{\pi}_*^i(s) \in \mathcal{M}^i(\overline{Q}_*^i(s))$ for every $s \in S$ and
$i \in \{1, 2\}$. -/
@[expose]
def IsMarginalQFixedPoint [Fintype S] [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂)
    (Q₁ : S → A₁ → ℝ) (Q₂ : S → A₂ → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) : Prop :=
  (∀ s a₁, Q₁ s a₁ = sgMarginalBellmanOp G.P G.r₁ G.γ₁ π₁ π₂ Q₁ s a₁) ∧
  (∀ s a₂, Q₂ s a₂ = sgMarginalBellmanOp G.swap.P G.swap.r₁ G.γ₂ π₂ π₁ Q₂ s a₂) ∧
  π₁ ∈ sgTableOptimalMixedStrategies Q₁ ∧
  π₂ ∈ sgTableOptimalMixedStrategies Q₂

lemma isMarginalQFixedPoint_iff [Fintype S] [Fintype A₁] [Fintype A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂}
    {Q₁ : S → A₁ → ℝ} {Q₂ : S → A₂ → ℝ} {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ} :
    IsMarginalQFixedPoint G Q₁ Q₂ π₁ π₂ ↔
      (∀ s a₁, Q₁ s a₁ = sgMarginalBellmanOp G.P G.r₁ G.γ₁ π₁ π₂ Q₁ s a₁) ∧
      (∀ s a₂, Q₂ s a₂ = sgMarginalBellmanOp G.swap.P G.swap.r₁ G.γ₂ π₂ π₁ Q₂ s a₂) ∧
      π₁ ∈ sgTableOptimalMixedStrategies Q₁ ∧
      π₂ ∈ sgTableOptimalMixedStrategies Q₂ :=
  Iff.rfl

/-- State-action step-size schedule gated by the visited state-action pair $(s_t, a_t^i)$:
$$\alpha_t^i(s, a^i) = c_t \mathbf{1}_{\{(s_t, a_t^i) = (s, a^i)\}}.$$ -/
def sgStepSize [DecidableEq S] [DecidableEq A]
    (c : ℕ → ℝ) (s_traj : ℕ → S) (a_traj : ℕ → A) (t : ℕ) (s : S) (a : A) : ℝ :=
  if s = s_traj t ∧ a = a_traj t then c t else 0

@[simp]
lemma sgStepSize_apply [DecidableEq S] [DecidableEq A]
    (c : ℕ → ℝ) (s_traj : ℕ → S) (a_traj : ℕ → A) (t : ℕ) (s : S) (a : A) :
    sgStepSize c s_traj a_traj t s a = if s = s_traj t ∧ a = a_traj t then c t else 0 := by rfl

lemma sgStepSize_nonneg [DecidableEq S] [DecidableEq A]
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (s_traj : ℕ → S) (a_traj : ℕ → A)
    (t : ℕ) (s : S) (a : A) :
    0 ≤ sgStepSize c s_traj a_traj t s a := by
  rw [sgStepSize_apply]
  split_ifs
  · exact hc t
  · exact le_rfl

lemma sgStepSize_le [DecidableEq S] [DecidableEq A]
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (s_traj : ℕ → S) (a_traj : ℕ → A)
    (t : ℕ) (s : S) (a : A) :
    sgStepSize c s_traj a_traj t s a ≤ c t := by
  rw [sgStepSize_apply]
  split_ifs
  · exact le_rfl
  · exact hc t

/-- One-step partial-information stochastic $Q$-learning update:
$$\overline{Q}_{t+1}^i(s, a^i) = (1 - \alpha_t^i(s, a^i)) \overline{Q}_t^i(s, a^i) +
\alpha_t^i(s, a^i)\bigl(r^i(s, a^1, a^2) + \gamma_i \overline{\pi}_t^i(s_{t+1})
\overline{Q}_t^i(s_{t+1})\bigr).$$ -/
def sgPartialInfoQUpdate [Fintype A]
    (r : S → A → B → ℝ) (γ : ℝ) (α : S → A → ℝ)
    (b_t : B) (s_next : S) (π_t : Matrix S A ℝ) (Q_t : S → A → ℝ)
    (s : S) (a : A) : ℝ :=
  (1 - α s a) * Q_t s a +
    α s a * (r s a b_t + γ * sgMarginalValue (π_t s_next) (Q_t s_next))

@[simp]
lemma sgPartialInfoQUpdate_apply [Fintype A]
    (r : S → A → B → ℝ) (γ : ℝ) (α : S → A → ℝ)
    (b_t : B) (s_next : S) (π_t : Matrix S A ℝ) (Q_t : S → A → ℝ)
    (s : S) (a : A) :
    sgPartialInfoQUpdate r γ α b_t s_next π_t Q_t s a =
      (1 - α s a) * Q_t s a +
        α s a * (r s a b_t + γ * sgMarginalValue (π_t s_next) (Q_t s_next)) := by rfl

/-- Trajectory recursion for the partial-information $Q$-learning iterates $\overline{Q}_t^i$. -/
@[expose]
def sgPartialInfoQSeq [Fintype A]
    (r : S → A → B → ℝ) (γ : ℝ) (α_seq : ℕ → S → A → ℝ)
    (s_traj : ℕ → S) (b_traj : ℕ → B) (π_seq : ℕ → Matrix S A ℝ)
    (Q₀ : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => Q₀
  | t + 1 =>
    sgPartialInfoQUpdate r γ (α_seq t) (b_traj t) (s_traj (t + 1)) (π_seq t)
      (sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t)

@[simp]
lemma sgPartialInfoQSeq_zero [Fintype A]
    (r : S → A → B → ℝ) (γ : ℝ) (α_seq : ℕ → S → A → ℝ)
    (s_traj : ℕ → S) (b_traj : ℕ → B) (π_seq : ℕ → Matrix S A ℝ)
    (Q₀ : S → A → ℝ) :
    sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ 0 = Q₀ := by rfl

@[simp]
lemma sgPartialInfoQSeq_succ [Fintype A]
    (r : S → A → B → ℝ) (γ : ℝ) (α_seq : ℕ → S → A → ℝ)
    (s_traj : ℕ → S) (b_traj : ℕ → B) (π_seq : ℕ → Matrix S A ℝ)
    (Q₀ : S → A → ℝ) (t : ℕ) :
    sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ (t + 1) =
      sgPartialInfoQUpdate r γ (α_seq t) (b_traj t) (s_traj (t + 1)) (π_seq t)
        (sgPartialInfoQSeq r γ α_seq s_traj b_traj π_seq Q₀ t) := by rfl

/-- Auxiliary Bellman fixed-point iteration $\widetilde{Q}_{t+1}^i$ driven by the policy sequences
$(\overline{\pi}_t^i, \overline{\pi}_t^j)$:
$$\widetilde{Q}_{t+1}^i(s, a^i) = \sum_{a^j \in A^j} \left(r^i(s, a^1, a^2) +
\gamma_i \sum_{s' \in S} p(s' \mid s, a^1, a^2)\,
\overline{\pi}_t^i(s') \widetilde{Q}_t^i(s')\right) \overline{\pi}_t^j(s, a^j).$$ -/
@[expose]
def sgAuxFixedPointSeq [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_seq : ℕ → Matrix S A ℝ) (π_opp_seq : ℕ → Matrix S B ℝ)
    (Q₀ : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => Q₀
  | t + 1 =>
    sgMarginalBellmanOp P r γ (π_seq t) (π_opp_seq t)
      (sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ t)

@[simp]
lemma sgAuxFixedPointSeq_zero [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_seq : ℕ → Matrix S A ℝ) (π_opp_seq : ℕ → Matrix S B ℝ)
    (Q₀ : S → A → ℝ) :
    sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ 0 = Q₀ := by rfl

@[simp]
lemma sgAuxFixedPointSeq_succ [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π_seq : ℕ → Matrix S A ℝ) (π_opp_seq : ℕ → Matrix S B ℝ)
    (Q₀ : S → A → ℝ) (t : ℕ) :
    sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ (t + 1) =
      sgMarginalBellmanOp P r γ (π_seq t) (π_opp_seq t)
        (sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ t) := by rfl

end Papers.arxiv_2302_10830
