module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negash Medhin, Andrew Papanicolaou, Marwen
   Zrida, "Partial-Information Q-Learning for General Two-Player Stochastic Games",
   arXiv:2302.10830 (v1), https://arxiv.org/abs/2302.10830. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovGame.DiscountedNash
public import Papers.arxiv_2302_10830.Defs

/-!
# Partial-Information Nash Equilibrium and Marginal Fixed Points (`arXiv:2302.10830v1`, Section 3)

This module formalizes Section 3 and Section 3.1 of Negash Medhin, Andrew Papanicolaou, and
Marwen Zrida,
*"Partial-Information Q-Learning for General Two-Player Stochastic Games"*, `arXiv:2302.10830v1`:

1. **Full-information and marginal Bellman contractions** (`\label{sec:partialInfo}`,
   `\eqref{eq:marginal_Qi_equation}`):
   full-information policy Bellman operator, closed-form policy $Q$-function
   $\widetilde{Q}^i(s, a^1, a^2)$, supremum-norm $\gamma$-contraction and fixed-point uniqueness,
   opponent-policy marginalization
   $\sum_{a^j} \widetilde{Q}^i(s, a^1, a^2) \overline{\pi}_*^j(s, a^j)$, and marginal Bellman
   $\gamma$-contraction and uniqueness.
2. **Equivalence and existence for partial-information fixed points and full-information Nash
   equilibria** (`\label{prop:converge_to_full_info_nash}`, `\cite{fink1964equilibrium}`, and
   Remark 1):
   bidirectional equivalence between `IsValueNashEquilibrium` and `IsFullInfoMixedNashQ`, Fink's
   (1964) stationary mixed-strategy Nash equilibrium existence theorem instantiated for
   `TwoPlayerStochasticGame` (`exists_isValueNashEquilibrium`, `exists_isFullInfoMixedNashQ`,
   `exists_isMarginalQFixedPoint`), Proposition 3.1 (each `IsMarginalQFixedPoint` uniquely induces
   a full-information Nash $Q$-equilibrium and discounted value-function Nash equilibrium, and
   conversely), and Remark 1 (pure-strategy Nash equivalences linking `IsFullInfoPureNashQ`,
   `IsPureMarginalQFixedPoint`, `IsPureValueNashEquilibrium`, and `IsValueNashEquilibrium`, while
   finite games such as Matching Pennies need not admit pure Nash equilibria).
3. **Optimal mixed strategies, maximum marginal value, and spurious state dependence**
   (`\label{def:setMixedNash}`, `\eqref{eq:fixed_point_t}`):
   pure-action and maximum-value characterizations of $\mathcal{M}^i(q)$, nonemptiness via Dirac
   point-mass strategies, the supremum-norm Lipschitz bound for
   $\max_{\pi \in \mathcal{P}(A^i)} \pi q$, state-independent marginal $Q$-solutions induced by
   bimatrix Nash equilibria, a Grim Trigger Prisoner's Dilemma witness with state-independent
   rewards whose state-dependent fixed point is not a stage bimatrix Nash equilibrium, and a
   completely state-independent coordination witness.

## Main declarations

* `Papers.arxiv_2302_10830.sgFullInfoBellmanOp`,
  `Papers.arxiv_2302_10830.sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue`,
  `Papers.arxiv_2302_10830.sgFullInfoBellmanOp_sgFullInfoPolicyQ`,
  `Papers.arxiv_2302_10830.norm_sgFullInfoBellmanOp_sub_le`,
  `Papers.arxiv_2302_10830.eq_sgFullInfoPolicyQ_of_fixedPt`.
* `Papers.arxiv_2302_10830.sgMarginalizeQ`, `Papers.arxiv_2302_10830.sgMarginalizeP2`,
  `Papers.arxiv_2302_10830.sgMarginalValue_sgMarginalizeQ`,
  `Papers.arxiv_2302_10830.sgMarginalValue_sgMarginalizeP2`,
  `Papers.arxiv_2302_10830.sgMarginalBellmanOp_sgMarginalizeQ_of_fixedPt`,
  `Papers.arxiv_2302_10830.norm_sgMarginalBellmanOp_sub_le`,
  `Papers.arxiv_2302_10830.eq_sgMarginalizeQ_of_fixedPt`.
* `Papers.arxiv_2302_10830.sgPolicyValue_eq_mgDiscPolicyValue`,
  `Papers.arxiv_2302_10830.IsFullInfoMixedNashQ.isValueNashEquilibrium`,
  `Papers.arxiv_2302_10830.isValueNashEquilibrium_iff_isFullInfoMixedNashQ`,
  `Papers.arxiv_2302_10830.exists_isValueNashEquilibrium`,
  `Papers.arxiv_2302_10830.exists_isFullInfoMixedNashQ`,
  `Papers.arxiv_2302_10830.exists_isMarginalQFixedPoint`,
  `Papers.arxiv_2302_10830.IsMarginalQFixedPoint.existsUnique_fullInfoNashQ`,
  `Papers.arxiv_2302_10830.IsFullInfoMixedNashQ.isMarginalQFixedPoint`.
* `Papers.arxiv_2302_10830.IsPureMarginalQFixedPoint`,
  `Papers.arxiv_2302_10830.IsPureValueNashEquilibrium`,
  `Papers.arxiv_2302_10830.IsPureMarginalQFixedPoint.isMarginalQFixedPoint_and_valueNash`,
  `Papers.arxiv_2302_10830.IsFullInfoPureNashQ.isPureMarginalQFixedPoint_and_valueNash`,
  `Papers.arxiv_2302_10830.IsPureValueNashEquilibrium.isValueNashEquilibrium`,
  `Papers.arxiv_2302_10830.isPureValueNashEquilibrium_iff_isValueNashEquilibrium`,
  `Papers.arxiv_2302_10830.isPureValueNashEquilibrium_iff_exists_isFullInfoPureNashQ`,
  `Papers.arxiv_2302_10830.isPureValueNashEquilibrium_iff_exists_isPureMarginalQFixedPoint`,
  `Papers.arxiv_2302_10830.exists_game_no_pure_nash`.
* `Papers.arxiv_2302_10830.mem_sgOptimalMixedStrategies_iff_forall_pure`,
  `Papers.arxiv_2302_10830.exists_sgDiracDist_mem_sgOptimalMixedStrategies`,
  `Papers.arxiv_2302_10830.sgMaxMarginalValue`,
  `Papers.arxiv_2302_10830.le_sgMaxMarginalValue`,
  `Papers.arxiv_2302_10830.sgMarginalValue_le_sgMaxMarginalValue`,
  `Papers.arxiv_2302_10830.mem_sgOptimalMixedStrategies_iff_eq_sgMaxMarginalValue`,
  `Papers.arxiv_2302_10830.abs_sgMaxMarginalValue_sub_le`.
* `Papers.arxiv_2302_10830.isMarginalQFixedPoint_of_stateIndependent_bimatrixNash`,
  `Papers.arxiv_2302_10830.exists_nonBimatrixNash_stateDependent_isMarginalQFixedPoint`,
  `Papers.arxiv_2302_10830.exists_stateDependent_isMarginalQFixedPoint_of_stateIndependent`.

## Source correspondence

* `main.tex` (`arXiv:2302.10830v1`):
  * `\eqref{eq:vi}` and Fink (1964) (`\cite{fink1964equilibrium}`, Section 2–2.1, lines 109–122
    and 223):
    `Papers.arxiv_2302_10830.sgPolicyValue_eq_mgDiscPolicyValue`,
    `Papers.arxiv_2302_10830.exists_isValueNashEquilibrium`,
    `Papers.arxiv_2302_10830.exists_isFullInfoMixedNashQ`,
    `Papers.arxiv_2302_10830.exists_isMarginalQFixedPoint`.
  * `\label{sec:partialInfo}`, `\eqref{eq:marginal_Qi_equation}` (Section 3, lines 245–277):
    `Papers.arxiv_2302_10830.sgFullInfoBellmanOp`,
    `Papers.arxiv_2302_10830.sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue`,
    `Papers.arxiv_2302_10830.sgFullInfoBellmanOp_sgFullInfoPolicyQ`,
    `Papers.arxiv_2302_10830.norm_sgFullInfoBellmanOp_sub_le`,
    `Papers.arxiv_2302_10830.eq_sgFullInfoPolicyQ_of_fixedPt`,
    `Papers.arxiv_2302_10830.sgMarginalizeQ`, `Papers.arxiv_2302_10830.sgMarginalizeP2`,
    `Papers.arxiv_2302_10830.sgMarginalValue_sgMarginalizeQ`,
    `Papers.arxiv_2302_10830.sgMarginalValue_sgMarginalizeP2`,
    `Papers.arxiv_2302_10830.sgMarginalBellmanOp_sgMarginalizeQ_of_fixedPt`,
    `Papers.arxiv_2302_10830.norm_sgMarginalBellmanOp_sub_le`,
    `Papers.arxiv_2302_10830.eq_sgMarginalizeQ_of_fixedPt`.
  * `\label{prop:converge_to_full_info_nash}` (Proposition 3.1, lines 261–277),
    `\label{def:pureNash}` (Definition 2.5, lines 156–166), and Remark 1 (lines 304–306):
    `Papers.arxiv_2302_10830.isValueNashEquilibrium_iff_isFullInfoMixedNashQ`,
    `Papers.arxiv_2302_10830.IsMarginalQFixedPoint.existsUnique_fullInfoNashQ`,
    `Papers.arxiv_2302_10830.IsFullInfoMixedNashQ.isMarginalQFixedPoint`,
    `Papers.arxiv_2302_10830.IsPureMarginalQFixedPoint.isMarginalQFixedPoint_and_valueNash`,
    `Papers.arxiv_2302_10830.IsFullInfoPureNashQ.isPureMarginalQFixedPoint_and_valueNash`,
    `Papers.arxiv_2302_10830.IsPureValueNashEquilibrium.isValueNashEquilibrium`,
    `Papers.arxiv_2302_10830.isPureValueNashEquilibrium_iff_isValueNashEquilibrium`,
    `Papers.arxiv_2302_10830.isPureValueNashEquilibrium_iff_exists_isFullInfoPureNashQ`,
    `Papers.arxiv_2302_10830.isPureValueNashEquilibrium_iff_exists_isPureMarginalQFixedPoint`,
    `Papers.arxiv_2302_10830.exists_game_no_pure_nash`.
  * `\label{def:setMixedNash}`, `\eqref{eq:fixed_point_t}` (Definition 3.1 and Lemma 3.2 proof,
    lines 280–285 and 400–442):
    `Papers.arxiv_2302_10830.mem_sgOptimalMixedStrategies_iff_forall_pure`,
    `Papers.arxiv_2302_10830.exists_sgDiracDist_mem_sgOptimalMixedStrategies`,
    `Papers.arxiv_2302_10830.sgMaxMarginalValue`,
    `Papers.arxiv_2302_10830.le_sgMaxMarginalValue`,
    `Papers.arxiv_2302_10830.sgMarginalValue_le_sgMaxMarginalValue`,
    `Papers.arxiv_2302_10830.mem_sgOptimalMixedStrategies_iff_eq_sgMaxMarginalValue`,
    `Papers.arxiv_2302_10830.abs_sgMaxMarginalValue_sub_le`.
  * `\label{sec:uncertainty}` (Section 3.1, lines 309–321):
    `Papers.arxiv_2302_10830.isMarginalQFixedPoint_of_stateIndependent_bimatrixNash`,
    `Papers.arxiv_2302_10830.exists_nonBimatrixNash_stateDependent_isMarginalQFixedPoint`,
    `Papers.arxiv_2302_10830.exists_stateDependent_isMarginalQFixedPoint_of_stateIndependent`.

## Formalization Notes

* **Remark 1 (`main.tex` lines 304–306)**: Remark 1 states that if pure-strategy $Q$-learning is
  compared against mixed strategies, a limiting pure strategy may admit an improved value function
  under a unilateral deviation to a mixed strategy. In fact, because maximizing a linear payoff
  over $\mathcal{P}(A^i)$ is governed by extreme pure actions, every pure marginal $Q$-fixed point
  satisfies `IsMarginalQFixedPoint` for the induced Dirac strategies and therefore yields a full
  `IsValueNashEquilibrium` robust to arbitrary mixed deviations
  (`IsPureMarginalQFixedPoint.isMarginalQFixedPoint_and_valueNash`). The genuine limitation of pure
  $Q$-learning is non-existence of pure Nash fixed points in games such as Matching Pennies
  (`exists_game_no_pure_nash`).
-/

public section

namespace Papers.arxiv_2302_10830

open Finset Matrix ProbabilityTheory

variable {S A₁ A₂ A B : Type*}

/-! ### 1. Full-information and marginal Bellman operators and contraction uniqueness -/

/-- Full-information policy Bellman operator for a focal player with reward $r$, kernel $P$,
discount factor $\gamma$, and stationary policy pair $(\pi_1, \pi_2)$:
$$\mathcal{F}_{\pi_1, \pi_2}(Q)(s, a_1, a_2) =
r(s, a_1, a_2) + \gamma \sum_{s' \in S} P(s, a_1, a_2, s')\,
\pi_1(s') \pi_2(s') Q(s').$$ -/
def sgFullInfoBellmanOp [Fintype S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (Q : S → A₁ → A₂ → ℝ) (s : S) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  r s a₁ a₂ + γ * ∑ s', P s a₁ a₂ s' * sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q s')

@[simp]
lemma sgFullInfoBellmanOp_apply [Fintype S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (Q : S → A₁ → A₂ → ℝ) (s : S) (a₁ : A₁) (a₂ : A₂) :
    sgFullInfoBellmanOp P r γ π₁ π₂ Q s a₁ a₂ =
      r s a₁ a₂ + γ * ∑ s', P s a₁ a₂ s' * sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q s') := by
  rw [sgFullInfoBellmanOp]


/-- Evaluating $\pi_1(s) \pi_2(s) \widetilde{Q}(s)$ recovers the discounted policy value
$v(s, \pi_1, \pi_2)$. -/
theorem sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) (s : S) :
    sgDistVecMul (π₁ s) (π₂ s) (sgStateQMatrix (sgFullInfoPolicyQ P r γ π₁ π₂) s) =
      sgPolicyValue P r γ π₁ π₂ s := by
  rw [sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost]
  have hbell := sgPolicyValue_bellman_eq hP r hγ₀ hγ₁ hπ₁ hπ₂ s
  rw [hbell]
  simp only [mgPolicyCost_apply, sgFullInfoPolicyQ_apply, mul_add, sum_add_distrib,
    mgPolicyTransitionMatrix_apply]
  congr 1
  have h1 :
      ∑ a₁, ∑ a₂, π₁ s a₁ * π₂ s a₂ *
          (γ * ∑ s', P s a₁ a₂ s' * sgPolicyValue P r γ π₁ π₂ s') =
        ∑ a₁, ∑ a₂, ∑ s',
          γ * (π₁ s a₁ * π₂ s a₂ * P s a₁ a₂ s' * sgPolicyValue P r γ π₁ π₂ s') :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1, (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun s' _ ↦ ?_
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun a₁ _ ↦ by rw [sum_mul, mul_sum]

/-- `sgFullInfoPolicyQ` is a fixed point of `sgFullInfoBellmanOp`. -/
theorem sgFullInfoBellmanOp_sgFullInfoPolicyQ
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) :
    sgFullInfoBellmanOp P r γ π₁ π₂ (sgFullInfoPolicyQ P r γ π₁ π₂) =
      sgFullInfoPolicyQ P r γ π₁ π₂ := by
  ext s a₁ a₂
  simp only [sgFullInfoBellmanOp_apply, sgFullInfoPolicyQ_apply,
    sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue hP r hγ₀ hγ₁ hπ₁ hπ₂]

/-- Supremum-norm $\gamma$-contraction bound for `sgFullInfoBellmanOp` under row-stochastic
policies $(\pi_1, \pi_2)$. -/
theorem norm_sgFullInfoBellmanOp_sub_le [Fintype S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (Q Q' : S → A₁ → A₂ → ℝ) :
    ‖sgFullInfoBellmanOp P r γ π₁ π₂ Q - sgFullInfoBellmanOp P r γ π₁ π₂ Q'‖ ≤
      γ * ‖Q - Q'‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q - Q')))]
  intro s
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q - Q')))]
  intro a₁
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q - Q')))]
  intro a₂
  simp only [Pi.sub_apply, sgFullInfoBellmanOp_apply, add_sub_add_left_eq_sub, ← mul_sub,
    ← sum_sub_distrib, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  have hdist : ∀ s' : S,
      |sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q s') -
        sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q' s')| ≤ ‖Q - Q'‖ := by
    intro s'
    rw [sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost, sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost]
    have hsub : mgPolicyCost Q π₁ π₂ s' - mgPolicyCost Q' π₁ π₂ s' =
        mgPolicyCost (Q - Q') π₁ π₂ s' := by
      simp only [mgPolicyCost_apply, Pi.sub_apply, ← sum_sub_distrib, ← mul_sub]
    rw [hsub]
    refine abs_mgPolicyCost_le hπ₁ hπ₂ (fun s'' a₁' a₂' ↦ ?_) s'
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm ((Q - Q') s'' a₁') a₂')).trans
      ((norm_le_pi_norm ((Q - Q') s'') a₁').trans (norm_le_pi_norm (Q - Q') s''))
  calc
    |∑ s', P s a₁ a₂ s' *
        (sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q s') -
          sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q' s'))|
      ≤ ∑ s', P s a₁ a₂ s' *
          |sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q s') -
            sgDistVecMul (π₁ s') (π₂ s') (sgStateQMatrix Q' s')| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.nonneg s a₁ a₂ s')])
    _ ≤ ∑ s', P s a₁ a₂ s' * ‖Q - Q'‖ :=
      sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hdist s') (hP.nonneg s a₁ a₂ s')
    _ = ‖Q - Q'‖ := by rw [← sum_mul, hP.sum_eq_one s a₁ a₂, one_mul]

/-- Uniqueness of the full-information Bellman fixed point for $\gamma \in [0, 1)$. -/
theorem eq_sgFullInfoPolicyQ_of_fixedPt
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    {Q : S → A₁ → A₂ → ℝ} (hQ : sgFullInfoBellmanOp P r γ π₁ π₂ Q = Q) :
    Q = sgFullInfoPolicyQ P r γ π₁ π₂ := by
  have hle := norm_sgFullInfoBellmanOp_sub_le hP r hγ₀ hπ₁ hπ₂ Q (sgFullInfoPolicyQ P r γ π₁ π₂)
  rw [hQ, sgFullInfoBellmanOp_sgFullInfoPolicyQ hP r hγ₀ hγ₁ hπ₁ hπ₂] at hle
  have hnorm0 : ‖Q - sgFullInfoPolicyQ P r γ π₁ π₂‖ ≤ 0 := by
    nlinarith [norm_nonneg (Q - sgFullInfoPolicyQ P r γ π₁ π₂)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

/-- Marginalization of a full-information $Q$-function $Q : S \to A \to B \to \mathbb{R}$ against
an opponent policy $\pi_{\mathrm{opp}} : S \to B \to \mathbb{R}$:
$$\overline{Q}(s, a) = \sum_{b \in B} Q(s, a, b)\, \pi_{\mathrm{opp}}(s, b).$$ -/
def sgMarginalizeQ [Fintype B] (Q : S → A → B → ℝ) (π_opp : Matrix S B ℝ) (s : S) (a : A) : ℝ :=
  ∑ b, Q s a b * π_opp s b

@[simp]
lemma sgMarginalizeQ_apply [Fintype B] (Q : S → A → B → ℝ) (π_opp : Matrix S B ℝ)
    (s : S) (a : A) :
    sgMarginalizeQ Q π_opp s a = ∑ b, Q s a b * π_opp s b := by
  rw [sgMarginalizeQ]

/-- Marginalization of Player 2's full-information $Q$-function
$Q_2 : S \to A^1 \to A^2 \to \mathbb{R}$ against Player 1's policy
$\pi_1 : S \to A^1 \to \mathbb{R}$:
$$\overline{Q}^2(s, a^2) = \sum_{a^1 \in A^1} Q_2(s, a^1, a^2)\, \pi_1(s, a^1).$$ -/
def sgMarginalizeP2 [Fintype A₁] (Q₂ : S → A₁ → A₂ → ℝ) (π₁ : Matrix S A₁ ℝ)
    (s : S) (a₂ : A₂) : ℝ :=
  ∑ a₁, Q₂ s a₁ a₂ * π₁ s a₁

@[simp]
lemma sgMarginalizeP2_apply [Fintype A₁] (Q₂ : S → A₁ → A₂ → ℝ) (π₁ : Matrix S A₁ ℝ)
    (s : S) (a₂ : A₂) :
    sgMarginalizeP2 Q₂ π₁ s a₂ = ∑ a₁, Q₂ s a₁ a₂ * π₁ s a₁ := by
  rw [sgMarginalizeP2]

lemma sgMarginalizeP2_eq_sgMarginalizeQ_swap [Fintype A₁]
    (Q₂ : S → A₁ → A₂ → ℝ) (π₁ : Matrix S A₁ ℝ) :
    sgMarginalizeP2 Q₂ π₁ = sgMarginalizeQ (fun s a₂ a₁ ↦ Q₂ s a₁ a₂) π₁ := by
  ext s a₂
  simp only [sgMarginalizeP2_apply, sgMarginalizeQ_apply]

/-- Inner product identity: $\pi(s) (\mathrm{sgMarginalizeQ}\ Q\ \pi_{\mathrm{opp}}(s)) =
\pi(s) \pi_{\mathrm{opp}}(s) Q(s)$. -/
theorem sgMarginalValue_sgMarginalizeQ [Fintype A] [Fintype B]
    (Q : S → A → B → ℝ) (p : A → ℝ) (π_opp : Matrix S B ℝ) (s : S) :
    sgMarginalValue p (sgMarginalizeQ Q π_opp s) =
      sgDistVecMul p (π_opp s) (sgStateQMatrix Q s) := by
  simp only [sgMarginalValue_apply, sgMarginalizeQ_apply, sgDistVecMul_apply, sgStateQMatrix_apply,
    mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Inner product identity for Player 2:
$p_2 (\mathrm{sgMarginalizeP2}\ Q_2\ \pi_1(s)) = \pi_1(s) p_2 Q_2(s)$. -/
theorem sgMarginalValue_sgMarginalizeP2 [Fintype A₁] [Fintype A₂]
    (Q₂ : S → A₁ → A₂ → ℝ) (π₁ : Matrix S A₁ ℝ) (p₂ : A₂ → ℝ) (s : S) :
    sgMarginalValue p₂ (sgMarginalizeP2 Q₂ π₁ s) =
      sgDistVecMul (π₁ s) p₂ (sgStateQMatrix Q₂ s) := by
  simp only [sgMarginalValue_apply, sgMarginalizeP2_apply, sgDistVecMul_apply,
    sgStateQMatrix_apply, mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- If $Q$ is a fixed point of `sgFullInfoBellmanOp P r γ π π_opp`, then its marginalization
`sgMarginalizeQ Q π_opp` is a fixed point of `sgMarginalBellmanOp P r γ π π_opp`. -/
theorem sgMarginalBellmanOp_sgMarginalizeQ_of_fixedPt [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (π_opp : Matrix S B ℝ) {Q : S → A → B → ℝ}
    (hQ : sgFullInfoBellmanOp P r γ π π_opp Q = Q) :
    sgMarginalBellmanOp P r γ π π_opp (sgMarginalizeQ Q π_opp) = sgMarginalizeQ Q π_opp := by
  ext s a
  have hQa : ∀ b, Q s a b = sgFullInfoBellmanOp P r γ π π_opp Q s a b :=
    fun b ↦ (congr_fun (congr_fun (congr_fun hQ s) a) b).symm
  simp only [sgMarginalBellmanOp_apply, sgMarginalizeQ_apply, sgMarginalValue_sgMarginalizeQ]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [hQa b, sgFullInfoBellmanOp_apply]

/-- Supremum-norm $\gamma$-contraction bound for `sgMarginalBellmanOp` under row-stochastic
policies $(\pi, \pi_{\mathrm{opp}})$. -/
theorem norm_sgMarginalBellmanOp_sub_le [Fintype S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : Matrix S A ℝ} {π_opp : Matrix S B ℝ}
    (hπ : IsStochasticMatrix π) (hπ_opp : IsStochasticMatrix π_opp)
    (Q Q' : S → A → ℝ) :
    ‖sgMarginalBellmanOp P r γ π π_opp Q - sgMarginalBellmanOp P r γ π π_opp Q'‖ ≤
      γ * ‖Q - Q'‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q - Q')))]
  intro s
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q - Q')))]
  intro a
  simp only [Pi.sub_apply, sgMarginalBellmanOp_apply, ← sum_sub_distrib, ← sub_mul,
    add_sub_add_left_eq_sub, ← mul_sub, Real.norm_eq_abs]
  have hval : ∀ s' : S,
      |sgMarginalValue (π s') (Q s') - sgMarginalValue (π s') (Q' s')| ≤ ‖Q - Q'‖ := by
    intro s'
    have hsub : sgMarginalValue (π s') (Q s') - sgMarginalValue (π s') (Q' s') =
        sgMarginalValue (π s') ((Q - Q') s') := by
      simp only [sgMarginalValue_apply, Pi.sub_apply, ← sum_sub_distrib, ← mul_sub]
    rw [hsub]
    exact (abs_sgMarginalValue_le_norm (hπ.isProbDist s') ((Q - Q') s')).trans
      (norm_le_pi_norm (Q - Q') s')
  have hinner : ∀ b : B,
      |γ * ∑ s', P s a b s' *
        (sgMarginalValue (π s') (Q s') - sgMarginalValue (π s') (Q' s'))| ≤ γ * ‖Q - Q'‖ := by
    intro b
    rw [abs_mul, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ?_ hγ₀
    calc
      |∑ s', P s a b s' *
          (sgMarginalValue (π s') (Q s') - sgMarginalValue (π s') (Q' s'))|
        ≤ ∑ s', P s a b s' *
            |sgMarginalValue (π s') (Q s') - sgMarginalValue (π s') (Q' s')| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hP.nonneg s a b s')])
      _ ≤ ∑ s', P s a b s' * ‖Q - Q'‖ :=
        sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hval s') (hP.nonneg s a b s')
      _ = ‖Q - Q'‖ := by rw [← sum_mul, hP.sum_eq_one s a b, one_mul]
  calc
    |∑ b, (γ * ∑ s', P s a b s' *
        (sgMarginalValue (π s') (Q s') - sgMarginalValue (π s') (Q' s'))) * π_opp s b|
      ≤ ∑ b, |γ * ∑ s', P s a b s' *
          (sgMarginalValue (π s') (Q s') - sgMarginalValue (π s') (Q' s'))| * π_opp s b :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun b _ ↦ by
        rw [abs_mul, abs_of_nonneg (hπ_opp.nonneg s b)])
    _ ≤ ∑ b, (γ * ‖Q - Q'‖) * π_opp s b :=
      sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hinner b) (hπ_opp.nonneg s b)
    _ = γ * ‖Q - Q'‖ := by rw [← mul_sum, hπ_opp.row_sum s, mul_one]

/-- Uniqueness of the marginal Bellman fixed point for $\gamma \in [0, 1)$: if $\overline{Q}$
solves $\overline{Q} = \mathcal{T}_{\pi, \pi_{\mathrm{opp}}}(\overline{Q})$ under row-stochastic
policies $(\pi, \pi_{\mathrm{opp}})$, then $\overline{Q}$ equals the marginalization of
`sgFullInfoPolicyQ P r γ π π_opp` against $\pi_{\mathrm{opp}}$. -/
theorem eq_sgMarginalizeQ_of_fixedPt
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ} {π_opp : Matrix S B ℝ}
    (hπ : IsStochasticMatrix π) (hπ_opp : IsStochasticMatrix π_opp)
    {Q : S → A → ℝ} (hQ : sgMarginalBellmanOp P r γ π π_opp Q = Q) :
    Q = sgMarginalizeQ (sgFullInfoPolicyQ P r γ π π_opp) π_opp := by
  let Q_full := sgFullInfoPolicyQ P r γ π π_opp
  have hfixed_marg := sgMarginalBellmanOp_sgMarginalizeQ_of_fixedPt P r γ π π_opp
    (sgFullInfoBellmanOp_sgFullInfoPolicyQ hP r hγ₀ hγ₁ hπ hπ_opp)
  have hle := norm_sgMarginalBellmanOp_sub_le hP r hγ₀ hπ hπ_opp Q (sgMarginalizeQ Q_full π_opp)
  rw [hQ, hfixed_marg] at hle
  have hnorm0 : ‖Q - sgMarginalizeQ Q_full π_opp‖ ≤ 0 := by
    nlinarith [norm_nonneg (Q - sgMarginalizeQ Q_full π_opp)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

/-! ### 2. Partial-information fixed points and full-information Nash equilibria -/

/-- If $\langle \overline{Q}_*^1, \overline{Q}_*^2, \overline{\pi}_*^1, \overline{\pi}_*^2 \rangle$
is a 4-tuple solving the partial-information marginal $Q$-function system of a discounted
stochastic game $G$ with $\gamma_1, \gamma_2 \in [0, 1)$, then:
1. There exists a unique pair of full-information $Q$-functions $(Q_*^1, Q_*^2)$ satisfying the
   full-information Bellman equations for $(\overline{\pi}_*^1, \overline{\pi}_*^2)$.
2. The marginal $Q$-functions are the opponent-policy expectations of $(Q_*^1, Q_*^2)$:
   $\overline{Q}_*^1(s, a^1) = \sum_{a^2} Q_*^1(s, a^1, a^2) \overline{\pi}_*^2(s, a^2)$ and
   $\overline{Q}_*^2(s, a^2) = \sum_{a^1} Q_*^2(s, a^1, a^2) \overline{\pi}_*^1(s, a^1)$.
3. $(Q_*^1, Q_*^2, \overline{\pi}_*^1, \overline{\pi}_*^2)$ satisfies the full-information
   mixed-strategy Nash $Q$-system `IsFullInfoMixedNashQ`.
4. $(\overline{\pi}_*^1, \overline{\pi}_*^2)$ is a discounted value-function Nash equilibrium of
   the stochastic game `IsValueNashEquilibrium`. -/
theorem IsMarginalQFixedPoint.existsUnique_fullInfoNashQ
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    {Q₁ : S → A₁ → ℝ} {Q₂ : S → A₂ → ℝ}
    {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hM : IsMarginalQFixedPoint G Q₁ Q₂ π₁ π₂) :
    (∃! Q : (S → A₁ → A₂ → ℝ) × (S → A₁ → A₂ → ℝ),
      sgFullInfoBellmanOp G.P G.r₁ G.γ₁ π₁ π₂ Q.1 = Q.1 ∧
      sgFullInfoBellmanOp G.P G.r₂ G.γ₂ π₁ π₂ Q.2 = Q.2) ∧
    Q₁ = sgMarginalizeQ (sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂) π₂ ∧
    Q₂ = sgMarginalizeP2 (sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂) π₁ ∧
    IsFullInfoMixedNashQ G
      (sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂)
      (sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂) π₁ π₂ ∧
    IsValueNashEquilibrium G π₁ π₂ := by
  rcases hM with ⟨hQ₁_eq, hQ₂_eq, hπ₁_opt, hπ₂_opt⟩
  have hπ₁ : IsStochasticMatrix π₁ :=
    isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies hπ₁_opt
  have hπ₂ : IsStochasticMatrix π₂ :=
    isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies hπ₂_opt
  let QFull₁ := sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂
  let QFull₂ := sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂
  have hQFull₁_fp : sgFullInfoBellmanOp G.P G.r₁ G.γ₁ π₁ π₂ QFull₁ = QFull₁ :=
    sgFullInfoBellmanOp_sgFullInfoPolicyQ hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂
  have hQFull₂_fp : sgFullInfoBellmanOp G.P G.r₂ G.γ₂ π₁ π₂ QFull₂ = QFull₂ :=
    sgFullInfoBellmanOp_sgFullInfoPolicyQ hP G.r₂ hγ₂₀ hγ₂₁ hπ₁ hπ₂
  have hQ₁_fun : sgMarginalBellmanOp G.P G.r₁ G.γ₁ π₁ π₂ Q₁ = Q₁ := by
    ext s a₁; exact (hQ₁_eq s a₁).symm
  have hQ₁_marg : Q₁ = sgMarginalizeQ QFull₁ π₂ :=
    eq_sgMarginalizeQ_of_fixedPt hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂ hQ₁_fun
  have hQFull₂_swap_eq : ∀ s a₂ a₁,
      sgFullInfoPolicyQ G.swap.P G.swap.r₁ G.γ₂ π₂ π₁ s a₂ a₁ = QFull₂ s a₁ a₂ := by
    intro s a₂ a₁
    simp only [QFull₂, sgFullInfoPolicyQ_apply, TwoPlayerStochasticGame.swap_r₁,
      TwoPlayerStochasticGame.swap_P]
    congr 2
    have hcost : mgPolicyCost G.swap.r₁ π₂ π₁ = mgPolicyCost G.r₂ π₁ π₂ := by
      ext s'
      simp only [mgPolicyCost_apply, TwoPlayerStochasticGame.swap_r₁]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    have htrans : mgPolicyTransitionMatrix G.swap.P π₂ π₁ =
        mgPolicyTransitionMatrix G.P π₁ π₂ := by
      ext s' s''
      simp only [mgPolicyTransitionMatrix_apply, TwoPlayerStochasticGame.swap_P]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    simp only [sgPolicyValue_def, hcost, htrans]
  have hQ₂_fun : sgMarginalBellmanOp G.swap.P G.swap.r₁ G.γ₂ π₂ π₁ Q₂ = Q₂ := by
    ext s a₂; exact (hQ₂_eq s a₂).symm
  have hQ₂_marg_swap : Q₂ =
      sgMarginalizeQ (sgFullInfoPolicyQ G.swap.P G.swap.r₁ G.γ₂ π₂ π₁) π₁ :=
    eq_sgMarginalizeQ_of_fixedPt (isMarkovGameKernel_swap hP)
      G.swap.r₁ hγ₂₀ hγ₂₁ hπ₂ hπ₁ hQ₂_fun
  have hQ₂_marg : Q₂ = sgMarginalizeP2 QFull₂ π₁ := by
    ext s a₂
    rw [hQ₂_marg_swap, sgMarginalizeQ_apply, sgMarginalizeP2_apply]
    exact sum_congr rfl fun a₁ _ ↦ by rw [hQFull₂_swap_eq s a₂ a₁]
  have hStateNash : ∀ s,
      IsStateMixedNashEquilibrium
        (sgStateQMatrix QFull₁ s) (sgStateQMatrix QFull₂ s) (π₁ s) (π₂ s) := by
    intro s
    rw [isStateMixedNashEquilibrium_iff]
    refine ⟨(mem_sgOptimalMixedStrategies_iff.mp (hπ₁_opt s)).1,
      (mem_sgOptimalMixedStrategies_iff.mp (hπ₂_opt s)).1, ?_, ?_⟩
    · intro p₁ hp₁
      have hopt1 := (mem_sgOptimalMixedStrategies_iff.mp (hπ₁_opt s)).2 p₁ hp₁
      rw [hQ₁_marg, sgMarginalValue_sgMarginalizeQ, sgMarginalValue_sgMarginalizeQ] at hopt1
      exact hopt1
    · intro p₂ hp₂
      have hopt2 := (mem_sgOptimalMixedStrategies_iff.mp (hπ₂_opt s)).2 p₂ hp₂
      rw [hQ₂_marg, sgMarginalValue_sgMarginalizeP2, sgMarginalValue_sgMarginalizeP2] at hopt2
      exact hopt2
  have hFullInfoNash : IsFullInfoMixedNashQ G QFull₁ QFull₂ π₁ π₂ := by
    refine ⟨?_, ?_, hStateNash⟩
    · intro s a₁ a₂
      exact (congr_fun (congr_fun (congr_fun hQFull₁_fp s) a₁) a₂).symm
    · intro s a₁ a₂
      exact (congr_fun (congr_fun (congr_fun hQFull₂_fp s) a₁) a₂).symm
  have hValNash : IsValueNashEquilibrium G π₁ π₂ := by
    refine ⟨hπ₁, hπ₂, ?_, ?_⟩
    · intro π₁' hπ₁' s
      rw [sgPlayerOneValue_def, sgPlayerOneValue_def]
      refine sgPolicyValue_le_of_bellman_ge hP G.r₁ hγ₁₀ hγ₁₁ hπ₁' hπ₂ (fun s' ↦ ?_) s
      have hopt := (hStateNash s').2.2.1 (π₁' s') (hπ₁'.isProbDist s')
      rw [sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂ s'] at hopt
      have hstage : sgDistVecMul (π₁' s') (π₂ s') (sgStateQMatrix QFull₁ s') =
          mgPolicyCost G.r₁ π₁' π₂ s' +
            G.γ₁ * ∑ s'', mgPolicyTransitionMatrix G.P π₁' π₂ s' s'' *
              sgPolicyValue G.P G.r₁ G.γ₁ π₁ π₂ s'' := by
        rw [sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost]
        simp only [QFull₁, mgPolicyCost_apply, sgFullInfoPolicyQ_apply, mul_add, sum_add_distrib,
          mgPolicyTransitionMatrix_apply]
        congr 1
        have h1 :
            ∑ a₁, ∑ a₂, π₁' s' a₁ * π₂ s' a₂ *
                (G.γ₁ * ∑ s'', G.P s' a₁ a₂ s'' * sgPolicyValue G.P G.r₁ G.γ₁ π₁ π₂ s'') =
              ∑ a₁, ∑ a₂, ∑ s'', G.γ₁ *
                (π₁' s' a₁ * π₂ s' a₂ * G.P s' a₁ a₂ s'' *
                  sgPolicyValue G.P G.r₁ G.γ₁ π₁ π₂ s'') :=
          sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [h1, (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun s'' _ ↦ ?_
        rw [sum_mul, mul_sum]; exact sum_congr rfl fun a₁ _ ↦ by rw [sum_mul, mul_sum]
      rw [← hstage]
      exact hopt
    · intro π₂' hπ₂' s
      rw [sgPlayerTwoValue_def, sgPlayerTwoValue_def]
      refine sgPolicyValue_le_of_bellman_ge hP G.r₂ hγ₂₀ hγ₂₁ hπ₁ hπ₂' (fun s' ↦ ?_) s
      have hopt := (hStateNash s').2.2.2 (π₂' s') (hπ₂'.isProbDist s')
      rw [sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue hP G.r₂ hγ₂₀ hγ₂₁ hπ₁ hπ₂ s'] at hopt
      have hstage : sgDistVecMul (π₁ s') (π₂' s') (sgStateQMatrix QFull₂ s') =
          mgPolicyCost G.r₂ π₁ π₂' s' +
            G.γ₂ * ∑ s'', mgPolicyTransitionMatrix G.P π₁ π₂' s' s'' *
              sgPolicyValue G.P G.r₂ G.γ₂ π₁ π₂ s'' := by
        rw [sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost]
        simp only [QFull₂, mgPolicyCost_apply, sgFullInfoPolicyQ_apply, mul_add, sum_add_distrib,
          mgPolicyTransitionMatrix_apply]
        congr 1
        have h1 :
            ∑ a₁, ∑ a₂, π₁ s' a₁ * π₂' s' a₂ *
                (G.γ₂ * ∑ s'', G.P s' a₁ a₂ s'' * sgPolicyValue G.P G.r₂ G.γ₂ π₁ π₂ s'') =
              ∑ a₁, ∑ a₂, ∑ s'', G.γ₂ *
                (π₁ s' a₁ * π₂' s' a₂ * G.P s' a₁ a₂ s'' *
                  sgPolicyValue G.P G.r₂ G.γ₂ π₁ π₂ s'') :=
          sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [h1, (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun s'' _ ↦ ?_
        rw [sum_mul, mul_sum]; exact sum_congr rfl fun a₁ _ ↦ by rw [sum_mul, mul_sum]
      rw [← hstage]
      exact hopt
  refine ⟨⟨(QFull₁, QFull₂), ⟨hQFull₁_fp, hQFull₂_fp⟩, ?_⟩,
    hQ₁_marg, hQ₂_marg, hFullInfoNash, hValNash⟩
  rintro ⟨Q₁', Q₂'⟩ ⟨hQ₁', hQ₂'⟩
  exact Prod.ext
    (eq_sgFullInfoPolicyQ_of_fixedPt hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂ hQ₁')
    (eq_sgFullInfoPolicyQ_of_fixedPt hP G.r₂ hγ₂₀ hγ₂₁ hπ₁ hπ₂ hQ₂')

/-- Every full-information mixed-strategy Nash $Q$-solution
$(Q_*^1, Q_*^2, \overline{\pi}_*^1, \overline{\pi}_*^2)$ marginalizes via
$\overline{Q}_*^1(s, a^1) = \sum_{a^2} Q_*^1(s, a^1, a^2) \overline{\pi}_*^2(s, a^2)$ and
$\overline{Q}_*^2(s, a^2) = \sum_{a^1} Q_*^2(s, a^1, a^2) \overline{\pi}_*^1(s, a^1)$ to a
partial-information marginal $Q$-fixed point `IsMarginalQFixedPoint`. -/
theorem IsFullInfoMixedNashQ.isMarginalQFixedPoint
    [Fintype S] [Fintype A₁] [Fintype A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂}
    {Q₁ Q₂ : S → A₁ → A₂ → ℝ} {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hFull : IsFullInfoMixedNashQ G Q₁ Q₂ π₁ π₂) :
    IsMarginalQFixedPoint G (sgMarginalizeQ Q₁ π₂) (sgMarginalizeP2 Q₂ π₁) π₁ π₂ := by
  rcases hFull with ⟨hQ₁, hQ₂, hNash⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s a₁
    simp only [sgMarginalBellmanOp_apply, sgMarginalizeQ_apply, sgMarginalValue_sgMarginalizeQ]
    exact sum_congr rfl fun a₂ _ ↦ by rw [hQ₁ s a₁ a₂]
  · intro s a₂
    simp only [sgMarginalBellmanOp_apply, sgMarginalizeP2_apply, sgMarginalValue_sgMarginalizeP2,
      TwoPlayerStochasticGame.swap_r₁, TwoPlayerStochasticGame.swap_P]
    exact sum_congr rfl fun a₁ _ ↦ by rw [hQ₂ s a₁ a₂]
  · intro s
    rw [mem_sgOptimalMixedStrategies_iff]
    refine ⟨(hNash s).1, fun p₁ hp₁ ↦ ?_⟩
    rw [sgMarginalValue_sgMarginalizeQ, sgMarginalValue_sgMarginalizeQ]
    exact (hNash s).2.2.1 p₁ hp₁
  · intro s
    rw [mem_sgOptimalMixedStrategies_iff]
    refine ⟨(hNash s).2.1, fun p₂ hp₂ ↦ ?_⟩
    rw [sgMarginalValue_sgMarginalizeP2, sgMarginalValue_sgMarginalizeP2]
    exact (hNash s).2.2.2 p₂ hp₂

/-! ### 3. Optimal mixed strategies, maximum marginal value, and spurious state dependence -/

/-- A probability distribution $\pi \in \mathcal{P}(A)$ belongs to the partial-information optimal
mixed-strategy set $\mathcal{M}^i(q)$ if and only if $\pi q \ge q(a)$ for every pure action
$a \in A$. -/
theorem mem_sgOptimalMixedStrategies_iff_forall_pure [Fintype A]
    {q : A → ℝ} {π : A → ℝ} :
    π ∈ sgOptimalMixedStrategies q ↔ IsProbDist π ∧ ∀ a : A, q a ≤ sgMarginalValue π q := by
  classical
  rw [mem_sgOptimalMixedStrategies_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h p hp ↦ ?_⟩
  · simpa [sgMarginalValue_sgDiracDist] using h (sgDiracDist a) (isProbDist_sgDiracDist a)
  · calc
      sgMarginalValue p q = ∑ a, p a * q a := by rw [sgMarginalValue_apply]
      _ ≤ ∑ a, p a * sgMarginalValue π q :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (hp.nonneg a)
      _ = sgMarginalValue π q := by rw [← sum_mul, hp.sum_eq_one, one_mul]

/-- For every marginal $Q$-vector $q : A \to \mathbb{R}$ on a nonempty finite action space $A$,
there exists a pure action $a_0 \in A$ whose Dirac delta policy $\delta_{a_0}$ belongs to
$\mathcal{M}^i(q)$. -/
theorem exists_sgDiracDist_mem_sgOptimalMixedStrategies [Fintype A] [DecidableEq A] [Nonempty A]
    (q : A → ℝ) :
    ∃ a₀ : A, sgDiracDist a₀ ∈ sgOptimalMixedStrategies q := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  refine ⟨a₀, ?_⟩
  rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
  refine ⟨isProbDist_sgDiracDist a₀, fun a ↦ ?_⟩
  rw [sgMarginalValue_sgDiracDist]
  exact ha₀ a (Finset.mem_univ a)

/-- Maximum expected marginal $Q$-value $\max_{\pi \in \mathcal{P}(A)} \pi q = \max_{a \in A} q(a)$
for a marginal $Q$-vector $q : A \to \mathbb{R}$ over a nonempty finite action space $A$. -/
def sgMaxMarginalValue [Fintype A] [Nonempty A] (q : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty q

@[simp]
lemma sgMaxMarginalValue_apply [Fintype A] [Nonempty A] (q : A → ℝ) :
    sgMaxMarginalValue q = Finset.univ.sup' Finset.univ_nonempty q := by
  rw [sgMaxMarginalValue]

/-- Every pure action payoff $q(a)$ is bounded above by `sgMaxMarginalValue q`. -/
theorem le_sgMaxMarginalValue [Fintype A] [Nonempty A] (q : A → ℝ) (a : A) :
    q a ≤ sgMaxMarginalValue q :=
  Finset.le_sup' q (Finset.mem_univ a)

/-- For any probability distribution $\pi \in \mathcal{P}(A)$, the expected marginal $Q$-value
$\pi q$ is bounded above by `sgMaxMarginalValue q`. -/
theorem sgMarginalValue_le_sgMaxMarginalValue [Fintype A] [Nonempty A]
    {π : A → ℝ} (hπ : IsProbDist π) (q : A → ℝ) :
    sgMarginalValue π q ≤ sgMaxMarginalValue q := by
  calc
    sgMarginalValue π q = ∑ a, π a * q a := by rw [sgMarginalValue_apply]
    _ ≤ ∑ a, π a * sgMaxMarginalValue q :=
      sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (le_sgMaxMarginalValue q a) (hπ.nonneg a)
    _ = sgMaxMarginalValue q := by rw [← sum_mul, hπ.sum_eq_one, one_mul]

/-- A distribution vector $\pi$ belongs to $\mathcal{M}^i(q)$ if and only if $\pi$ is a probability
distribution and $\pi q = \max_{a \in A} q(a)$. -/
theorem mem_sgOptimalMixedStrategies_iff_eq_sgMaxMarginalValue [Fintype A] [Nonempty A]
    {q : A → ℝ} {π : A → ℝ} :
    π ∈ sgOptimalMixedStrategies q ↔
      IsProbDist π ∧ sgMarginalValue π q = sgMaxMarginalValue q := by
  rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
  refine and_congr_right fun hπ ↦ ⟨fun h ↦ ?_, fun h a ↦ h ▸ le_sgMaxMarginalValue q a⟩
  exact le_antisymm (sgMarginalValue_le_sgMaxMarginalValue hπ q)
    (Finset.sup'_le Finset.univ_nonempty q fun a _ ↦ h a)

/-- Supremum-norm Lipschitz bound for `sgMaxMarginalValue`:
$|\max_{a \in A} q_1(a) - \max_{a \in A} q_2(a)| \le \|q_1 - q_2\|_\infty$. -/
theorem abs_sgMaxMarginalValue_sub_le [Fintype A] [Nonempty A] (q₁ q₂ : A → ℝ) :
    |sgMaxMarginalValue q₁ - sgMaxMarginalValue q₂| ≤ ‖q₁ - q₂‖ := by
  have hpt : ∀ a : A, |q₁ a - q₂ a| ≤ ‖q₁ - q₂‖ := fun a ↦
    Real.norm_eq_abs ((q₁ - q₂) a) ▸ norm_le_pi_norm (q₁ - q₂) a
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr ?_, sub_le_iff_le_add'.mpr ?_⟩
  · refine Finset.sup'_le Finset.univ_nonempty q₁ fun a _ ↦ ?_
    linarith [le_sgMaxMarginalValue q₂ a, (abs_sub_le_iff.mp (hpt a)).1]
  · refine Finset.sup'_le Finset.univ_nonempty q₂ fun a _ ↦ ?_
    linarith [le_sgMaxMarginalValue q₁ a, (abs_sub_le_iff.mp (hpt a)).2]

/-- In a stochastic game whose stage rewards $r^1(s, a^1, a^2) = R_1(a^1, a^2)$ and
$r^2(s, a^1, a^2) = R_2(a^1, a^2)$ are independent of the state $s \in S$, any mixed-strategy
Nash equilibrium $(p_1, p_2)$ of the bimatrix $(R_1, R_2)$ induces a state-independent
partial-information marginal $Q$-fixed point for discount factors $\gamma_1, \gamma_2 \ne 1$. -/
theorem isMarginalQFixedPoint_of_stateIndependent_bimatrixNash
    [Fintype S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P)
    (R₁ R₂ : Matrix A₁ A₂ ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ≠ 1) (hγ₂ : γ₂ ≠ 1)
    {p₁ : A₁ → ℝ} {p₂ : A₂ → ℝ} (hNash : IsStateMixedNashEquilibrium R₁ R₂ p₁ p₂) :
    let G : TwoPlayerStochasticGame S A₁ A₂ :=
      { r₁ := fun _ a₁ a₂ ↦ R₁ a₁ a₂
        r₂ := fun _ a₁ a₂ ↦ R₂ a₁ a₂
        P := P
        γ₁ := γ₁
        γ₂ := γ₂ }
    let u₁ := sgDistVecMul p₁ p₂ R₁
    let u₂ := sgDistVecMul p₁ p₂ R₂
    let Q₁ : S → A₁ → ℝ := fun _ a₁ ↦ (∑ a₂, R₁ a₁ a₂ * p₂ a₂) + γ₁ / (1 - γ₁) * u₁
    let Q₂ : S → A₂ → ℝ := fun _ a₂ ↦ (∑ a₁, R₂ a₁ a₂ * p₁ a₁) + γ₂ / (1 - γ₂) * u₂
    let π₁ : Matrix S A₁ ℝ := Matrix.of fun _ a₁ ↦ p₁ a₁
    let π₂ : Matrix S A₂ ℝ := Matrix.of fun _ a₂ ↦ p₂ a₂
    IsMarginalQFixedPoint G Q₁ Q₂ π₁ π₂ := by
  intro G u₁ u₂ Q₁ Q₂ π₁ π₂
  rw [isStateMixedNashEquilibrium_iff] at hNash
  rcases hNash with ⟨hp₁, hp₂, hopt₁, hopt₂⟩
  have hval₁ : ∀ q₁ : A₁ → ℝ, IsProbDist q₁ →
      sgMarginalValue q₁ (fun a₁ ↦ (∑ a₂, R₁ a₁ a₂ * p₂ a₂) + γ₁ / (1 - γ₁) * u₁) =
        sgDistVecMul q₁ p₂ R₁ + γ₁ / (1 - γ₁) * u₁ := by
    intro q₁ hq₁
    simp only [sgMarginalValue_apply, mul_add, sum_add_distrib, ← sum_mul, hq₁.sum_eq_one,
      one_mul, sgDistVecMul_apply, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hval₂ : ∀ q₂ : A₂ → ℝ, IsProbDist q₂ →
      sgMarginalValue q₂ (fun a₂ ↦ (∑ a₁, R₂ a₁ a₂ * p₁ a₁) + γ₂ / (1 - γ₂) * u₂) =
        sgDistVecMul p₁ q₂ R₂ + γ₂ / (1 - γ₂) * u₂ := by
    intro q₂ hq₂
    simp only [sgMarginalValue_apply, mul_add, sum_add_distrib, ← sum_mul, hq₂.sum_eq_one,
      one_mul, sgDistVecMul_apply, mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have h1γ₁ : 1 - γ₁ ≠ 0 := sub_ne_zero.mpr hγ₁.symm
  have h1γ₂ : 1 - γ₂ ≠ 0 := sub_ne_zero.mpr hγ₂.symm
  have hπ₁_row : ∀ s', π₁ s' = p₁ := fun _ ↦ rfl
  have hπ₂_row : ∀ s', π₂ s' = p₂ := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s a₁
    change (∑ a₂, R₁ a₁ a₂ * p₂ a₂) + γ₁ / (1 - γ₁) * u₁ =
      ∑ b, (R₁ a₁ b + γ₁ * ∑ s', P s a₁ b s' * sgMarginalValue p₁ (Q₁ s')) * p₂ b
    have hmv₁ : ∀ s', sgMarginalValue p₁ (Q₁ s') = u₁ + γ₁ / (1 - γ₁) * u₁ :=
      fun _ ↦ hval₁ p₁ hp₁
    simp_rw [hmv₁, ← sum_mul, hP.sum_eq_one, one_mul, add_mul, sum_add_distrib, ← mul_sum,
      hp₂.sum_eq_one, mul_one]
    congr 1
    field_simp [h1γ₁]
    ring
  · intro s a₂
    change (∑ a₁, R₂ a₁ a₂ * p₁ a₁) + γ₂ / (1 - γ₂) * u₂ =
      ∑ b, (R₂ b a₂ + γ₂ * ∑ s', P s b a₂ s' * sgMarginalValue p₂ (Q₂ s')) * p₁ b
    have hmv₂ : ∀ s', sgMarginalValue p₂ (Q₂ s') = u₂ + γ₂ / (1 - γ₂) * u₂ :=
      fun _ ↦ hval₂ p₂ hp₂
    simp_rw [hmv₂, ← sum_mul, hP.sum_eq_one, one_mul, add_mul, sum_add_distrib, ← mul_sum,
      hp₁.sum_eq_one, mul_one]
    congr 1
    field_simp [h1γ₂]
    ring
  · intro s
    rw [mem_sgOptimalMixedStrategies_iff, hπ₁_row s]
    refine ⟨hp₁, fun q₁ hq₁ ↦ ?_⟩
    rw [hval₁ q₁ hq₁, hval₁ p₁ hp₁]
    linarith [hopt₁ q₁ hq₁]
  · intro s
    rw [mem_sgOptimalMixedStrategies_iff, hπ₂_row s]
    refine ⟨hp₂, fun q₂ hq₂ ↦ ?_⟩
    rw [hval₂ q₂ hq₂, hval₂ p₂ hp₂]
    linarith [hopt₂ q₂ hq₂]

/-- There exists a two-state stochastic game $G$ on $S = \mathrm{Bool}$, $A^1 = A^2 = \mathrm{Bool}$
whose stage rewards $r^1, r^2$ and transition probabilities $p(s' \mid s, a^1, a^2)$ are
completely independent of $(s, a^1, a^2)$, yet $G$ admits a partial-information marginal $Q$-fixed
point $\langle \overline{Q}_*^1, \overline{Q}_*^2, \overline{\pi}_*^1, \overline{\pi}_*^2 \rangle$
in which both the equilibrium policies $\overline{\pi}_*^i(s)$ and the marginal $Q$-functions
$\overline{Q}_*^i(s)$ depend nontrivially on the state $s \in S$. -/
theorem exists_stateDependent_isMarginalQFixedPoint_of_stateIndependent :
    ∃ (G : TwoPlayerStochasticGame Bool Bool Bool)
      (Q₁ Q₂ : Bool → Bool → ℝ) (π₁ π₂ : Matrix Bool Bool ℝ),
      IsMarkovGameKernel G.P ∧ G.γ₁ = 1 / 2 ∧ G.γ₂ = 1 / 2 ∧
      (∀ s₁ s₂ a₁ a₂, G.r₁ s₁ a₁ a₂ = G.r₁ s₂ a₁ a₂ ∧ G.r₂ s₁ a₁ a₂ = G.r₂ s₂ a₁ a₂) ∧
      (∀ s₁ s₂ a₁ a₂ a₁' a₂' s', G.P s₁ a₁ a₂ s' = G.P s₂ a₁' a₂' s') ∧
      IsMarginalQFixedPoint G Q₁ Q₂ π₁ π₂ ∧
      π₁ false ≠ π₁ true ∧ Q₁ false ≠ Q₁ true := by
  let R : Bool → Bool → ℝ := fun a₁ a₂ ↦ if a₁ = a₂ then 1 else 0
  let G : TwoPlayerStochasticGame Bool Bool Bool :=
    { r₁ := fun _ a₁ a₂ ↦ R a₁ a₂
      r₂ := fun _ a₁ a₂ ↦ R a₁ a₂
      P := fun _ _ _ _ ↦ 1 / 2
      γ₁ := 1 / 2
      γ₂ := 1 / 2 }
  let Q : Bool → Bool → ℝ := fun s a ↦ (if a = s then 1 else 0) + 1
  let π : Matrix Bool Bool ℝ := sgPurePolicy id
  refine ⟨G, Q, Q, π, π, ?_, rfl, rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩,
    fun _ _ _ _ _ _ _ ↦ rfl, ?_, ?_, ?_⟩
  · rw [isMarkovGameKernel_iff]
    intro a₁ a₂
    refine ⟨fun _ _ ↦ by norm_num [G], fun _ ↦ by simp [G]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro s a₁
      cases s <;> cases a₁ <;>
        simp [G, R, Q, π, sgMarginalBellmanOp_apply, sgMarginalValue_apply, sgPurePolicy_apply] <;>
        norm_num
    · intro s a₂
      cases s <;> cases a₂ <;>
        simp [G, R, Q, π, sgMarginalBellmanOp_apply, sgMarginalValue_apply, sgPurePolicy_apply] <;>
        norm_num
    · intro s
      rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row id s, fun a ↦ ?_⟩
      cases s <;> cases a <;>
        simp [Q, π, sgMarginalValue_apply, sgPurePolicy_apply]
    · intro s
      rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row id s, fun a ↦ ?_⟩
      cases s <;> cases a <;>
        simp [Q, π, sgMarginalValue_apply, sgPurePolicy_apply]
  · intro h
    have hfalse := congr_fun h false
    simp [π, sgPurePolicy_apply] at hfalse
  · intro h
    have hfalse := congr_fun h false
    norm_num [Q] at hfalse

/-! ### 4. Full-information Nash equivalence, Remark 1, and Grim Trigger state dependence -/

private lemma isStochasticMatrix_pow [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (n : ℕ) : IsStochasticMatrix (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isStochasticMatrix_one
  | succ _ ih => rw [pow_succ]; exact ih.mul hM

private lemma sgPolicyValue_swap [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) :
    sgPolicyValue G.swap.P G.swap.r₁ G.γ₂ π₂ π₁ = sgPlayerTwoValue G π₁ π₂ := by
  have hcost : mgPolicyCost G.swap.r₁ π₂ π₁ = mgPolicyCost G.r₂ π₁ π₂ := by
    ext s
    simp only [mgPolicyCost_apply, TwoPlayerStochasticGame.swap_r₁]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have htrans : mgPolicyTransitionMatrix G.swap.P π₂ π₁ =
      mgPolicyTransitionMatrix G.P π₁ π₂ := by
    ext s s'
    simp only [mgPolicyTransitionMatrix_apply, TwoPlayerStochasticGame.swap_P]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [sgPlayerTwoValue_def, sgPolicyValue_def, sgPolicyValue_def, hcost, htrans]

private lemma sgDistVecMul_sgFullInfoPolicyQ_stage [Fintype S] [DecidableEq S]
    [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ π₁' : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) (s : S) :
    sgDistVecMul (π₁' s) (π₂ s) (sgStateQMatrix (sgFullInfoPolicyQ P r γ π₁ π₂) s) =
      mgPolicyCost r π₁' π₂ s +
        γ * ∑ s', mgPolicyTransitionMatrix P π₁' π₂ s s' * sgPolicyValue P r γ π₁ π₂ s' := by
  rw [sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost]
  simp only [mgPolicyCost_apply, sgFullInfoPolicyQ_apply, mul_add, sum_add_distrib,
    mgPolicyTransitionMatrix_apply]
  congr 1
  have h1 :
      ∑ a₁, ∑ a₂, π₁' s a₁ * π₂ s a₂ *
          (γ * ∑ s', P s a₁ a₂ s' * sgPolicyValue P r γ π₁ π₂ s') =
        ∑ a₁, ∑ a₂, ∑ s', γ *
          (π₁' s a₁ * π₂ s a₂ * P s a₁ a₂ s' * sgPolicyValue P r γ π₁ π₂ s') :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1, (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun s' _ ↦ ?_
  rw [sum_mul, mul_sum]; exact sum_congr rfl fun a₁ _ ↦ by rw [sum_mul, mul_sum]

/-- Every full-information mixed-strategy Nash $Q$-solution yields a discounted value-function Nash
equilibrium `IsValueNashEquilibrium`. -/
theorem IsFullInfoMixedNashQ.isValueNashEquilibrium
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    {Q₁ Q₂ : S → A₁ → A₂ → ℝ} {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hFull : IsFullInfoMixedNashQ G Q₁ Q₂ π₁ π₂) :
    IsValueNashEquilibrium G π₁ π₂ := by
  rcases hFull with ⟨hQ₁_eq, hQ₂_eq, hStateNash⟩
  have hπ₁ : IsStochasticMatrix π₁ :=
    isStochasticMatrix_iff_forall_isProbDist.mpr fun s ↦ (hStateNash s).1
  have hπ₂ : IsStochasticMatrix π₂ :=
    isStochasticMatrix_iff_forall_isProbDist.mpr fun s ↦ (hStateNash s).2.1
  have hQ₁_fp : sgFullInfoBellmanOp G.P G.r₁ G.γ₁ π₁ π₂ Q₁ = Q₁ := by
    ext s a₁ a₂; exact (hQ₁_eq s a₁ a₂).symm
  have hQ₂_fp : sgFullInfoBellmanOp G.P G.r₂ G.γ₂ π₁ π₂ Q₂ = Q₂ := by
    ext s a₁ a₂; exact (hQ₂_eq s a₁ a₂).symm
  have hQ₁_is : Q₁ = sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂ :=
    eq_sgFullInfoPolicyQ_of_fixedPt hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂ hQ₁_fp
  have hQ₂_is : Q₂ = sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂ :=
    eq_sgFullInfoPolicyQ_of_fixedPt hP G.r₂ hγ₂₀ hγ₂₁ hπ₁ hπ₂ hQ₂_fp
  refine ⟨hπ₁, hπ₂, ?_, ?_⟩
  · intro π₁' hπ₁' s
    rw [sgPlayerOneValue_def, sgPlayerOneValue_def]
    refine sgPolicyValue_le_of_bellman_ge hP G.r₁ hγ₁₀ hγ₁₁ hπ₁' hπ₂ (fun s' ↦ ?_) s
    have hopt := (hStateNash s').2.2.1 (π₁' s') (hπ₁'.isProbDist s')
    rw [hQ₁_is, sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂ s',
      sgDistVecMul_sgFullInfoPolicyQ_stage] at hopt
    exact hopt
  · intro π₂' hπ₂' s
    rw [sgPlayerTwoValue_def, sgPlayerTwoValue_def]
    refine sgPolicyValue_le_of_bellman_ge hP G.r₂ hγ₂₀ hγ₂₁ hπ₁ hπ₂' (fun s' ↦ ?_) s
    have hopt := (hStateNash s').2.2.2 (π₂' s') (hπ₂'.isProbDist s')
    rw [hQ₂_is, sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue
      hP G.r₂ hγ₂₀ hγ₂₁ hπ₁ hπ₂ s'] at hopt
    have hstage : sgDistVecMul (π₁ s') (π₂' s')
        (sgStateQMatrix (sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂) s') =
        mgPolicyCost G.r₂ π₁ π₂' s' +
          G.γ₂ * ∑ s'', mgPolicyTransitionMatrix G.P π₁ π₂' s' s'' *
            sgPolicyValue G.P G.r₂ G.γ₂ π₁ π₂ s'' := by
      rw [sgDistVecMul_sgStateQMatrix_eq_mgPolicyCost]
      simp only [mgPolicyCost_apply, sgFullInfoPolicyQ_apply, mul_add, sum_add_distrib,
        mgPolicyTransitionMatrix_apply]
      congr 1
      have h1 :
          ∑ a₁, ∑ a₂, π₁ s' a₁ * π₂' s' a₂ *
              (G.γ₂ * ∑ s'', G.P s' a₁ a₂ s'' * sgPolicyValue G.P G.r₂ G.γ₂ π₁ π₂ s'') =
            ∑ a₁, ∑ a₂, ∑ s'', G.γ₂ *
              (π₁ s' a₁ * π₂' s' a₂ * G.P s' a₁ a₂ s'' *
                sgPolicyValue G.P G.r₂ G.γ₂ π₁ π₂ s'') :=
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [h1, (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, mul_sum]
      refine sum_congr rfl fun s'' _ ↦ ?_
      rw [sum_mul, mul_sum]; exact sum_congr rfl fun a₁ _ ↦ by rw [sum_mul, mul_sum]
    rw [← hstage]
    exact hopt

private lemma stateMixedOptimal_of_valueOptimal
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1)
    {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (hVal : ∀ π₁' : Matrix S A₁ ℝ, IsStochasticMatrix π₁' →
      ∀ s : S, sgPlayerOneValue G π₁' π₂ s ≤ sgPlayerOneValue G π₁ π₂ s)
    (s₀ : S) (p₁ : A₁ → ℝ) (hp₁ : IsProbDist p₁) :
    sgDistVecMul p₁ (π₂ s₀) (sgStateQMatrix (sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂) s₀) ≤
      sgDistVecMul (π₁ s₀) (π₂ s₀) (sgStateQMatrix (sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂) s₀) := by
  let π₁' : Matrix S A₁ ℝ := Matrix.of fun s a₁ ↦ if s = s₀ then p₁ a₁ else π₁ s a₁
  have hp₁' : π₁' s₀ = p₁ := by ext a₁; simp [π₁']
  have hrow : ∀ s ≠ s₀, π₁' s = π₁ s := by intro s hs; ext a₁; simp [π₁', hs]
  have hπ₁' : IsStochasticMatrix π₁' := by
    rw [isStochasticMatrix_iff_forall_isProbDist]
    intro s
    by_cases hs : s = s₀
    · rw [hs, hp₁']; exact hp₁
    · rw [hrow s hs]; exact hπ₁.isProbDist s
  let M' := mgPolicyTransitionMatrix G.P π₁' π₂
  have hM' : IsStochasticMatrix M' := isStochasticMatrix_mgPolicyTransitionMatrix hP hπ₁' hπ₂
  let v := sgPolicyValue G.P G.r₁ G.γ₁ π₁ π₂
  let v' := sgPolicyValue G.P G.r₁ G.γ₁ π₁' π₂
  let w : S → ℝ := mgPolicyCost G.r₁ π₁' π₂ + G.γ₁ • (M' *ᵥ v) - v
  have hdiff : v' - v = (1 - G.γ₁ • M')⁻¹ *ᵥ w :=
    sgPolicyValue_sub_vec_eq hP G.r₁ hγ₁₀ hγ₁₁ hπ₁' hπ₂ v
  have hw_zero : ∀ s ≠ s₀, w s = 0 := by
    intro s hs
    have hcost : mgPolicyCost G.r₁ π₁' π₂ s = mgPolicyCost G.r₁ π₁ π₂ s := by
      simp [mgPolicyCost_apply, hrow s hs]
    have htrans : ∀ s', M' s s' = mgPolicyTransitionMatrix G.P π₁ π₂ s s' := fun s' ↦ by
      simp [M', mgPolicyTransitionMatrix_apply, hrow s hs]
    have hbell := sgPolicyValue_bellman_eq hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂ s
    simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      hcost]
    simp_rw [htrans]
    change mgPolicyCost G.r₁ π₁ π₂ s +
        G.γ₁ * ∑ s', mgPolicyTransitionMatrix G.P π₁ π₂ s s' * v s' - v s = 0
    linarith [hbell]
  have hseries : (v' - v) s₀ =
      (∑' t : ℕ, G.γ₁ ^ t * (M' ^ t) s₀ s₀) * w s₀ := by
    have hts := one_sub_smul_inv_mulVec_eq_tsum hM' hγ₁₀ hγ₁₁ w s₀
    have hcongr : v' s₀ - v s₀ = ∑' t : ℕ, (G.γ₁ ^ t * (M' ^ t) s₀ s₀) * w s₀ := by
      calc
        v' s₀ - v s₀ = ((1 - G.γ₁ • M')⁻¹ *ᵥ w) s₀ := congr_fun hdiff s₀
        _ = ∑' t : ℕ, G.γ₁ ^ t * (((M' ^ t) *ᵥ w) s₀) := hts
        _ = ∑' t : ℕ, (G.γ₁ ^ t * (M' ^ t) s₀ s₀) * w s₀ := by
          refine tsum_congr fun t ↦ ?_
          have hmv : ((M' ^ t) *ᵥ w) s₀ = (M' ^ t) s₀ s₀ * w s₀ := by
            rw [mulVec, dotProduct, Finset.sum_eq_single s₀]
            · intro s _ hs; simp [hw_zero s hs]
            · intro hmem; exact absurd (Finset.mem_univ s₀) hmem
          rw [hmv, mul_assoc]
    rw [Pi.sub_apply, hcongr, tsum_mul_right]
  have hM'_pow : ∀ t, IsStochasticMatrix (M' ^ t) := isStochasticMatrix_pow hM'
  have hcoeff_nn : ∀ t, 0 ≤ G.γ₁ ^ t * (M' ^ t) s₀ s₀ :=
    fun t ↦ mul_nonneg (pow_nonneg hγ₁₀ t) ((hM'_pow t).nonneg s₀ s₀)
  have hsumm : Summable (fun t : ℕ ↦ G.γ₁ ^ t * (M' ^ t) s₀ s₀) := by
    refine Summable.of_nonneg_of_le hcoeff_nn (fun t ↦ ?_)
      (summable_geometric_of_lt_one hγ₁₀ hγ₁₁)
    exact mul_le_of_le_one_right (pow_nonneg hγ₁₀ t) (((hM'_pow t).isProbDist s₀).le_one s₀)
  have hcoeff_pos : 0 < ∑' t : ℕ, G.γ₁ ^ t * (M' ^ t) s₀ s₀ := by
    have h0 : G.γ₁ ^ 0 * (M' ^ 0) s₀ s₀ ≤ ∑' t : ℕ, G.γ₁ ^ t * (M' ^ t) s₀ s₀ :=
      hsumm.le_tsum 0 fun t _ ↦ hcoeff_nn t
    have h01 : G.γ₁ ^ 0 * (M' ^ 0) s₀ s₀ = 1 := by simp
    linarith
  have hv_le : (v' - v) s₀ ≤ 0 := by
    have h := hVal π₁' hπ₁' s₀
    simp only [sgPlayerOneValue_def] at h
    exact sub_nonpos.mpr h
  have hw_le : w s₀ ≤ 0 := by
    rw [hseries] at hv_le
    nlinarith [hv_le, hcoeff_pos]
  have hstage := sgDistVecMul_sgFullInfoPolicyQ_stage G.P G.r₁ G.γ₁ π₁ π₁' π₂ s₀
  rw [hp₁'] at hstage
  have hcur := sgDistVecMul_sgFullInfoPolicyQ_eq_sgPolicyValue hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂ s₀
  have hw_eq : w s₀ =
      sgDistVecMul p₁ (π₂ s₀) (sgStateQMatrix (sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂) s₀) -
        v s₀ := by
    simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, M']
    linarith [hstage]
  linarith [hw_le, hw_eq, hcur]

/-- Bidirectional equivalence between discounted value-function Nash equilibria
`IsValueNashEquilibrium` and full-information mixed-strategy Nash $Q$-equilibria
`IsFullInfoMixedNashQ` associated with the induced `sgFullInfoPolicyQ` functions. -/
theorem isValueNashEquilibrium_iff_isFullInfoMixedNashQ
    [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) :
    IsValueNashEquilibrium G π₁ π₂ ↔
      IsFullInfoMixedNashQ G
        (sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂)
        (sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂) π₁ π₂ := by
  constructor
  · rintro ⟨hπ₁, hπ₂, hopt₁, hopt₂⟩
    have hfp₁ := sgFullInfoBellmanOp_sgFullInfoPolicyQ hP G.r₁ hγ₁₀ hγ₁₁ hπ₁ hπ₂
    have hfp₂ := sgFullInfoBellmanOp_sgFullInfoPolicyQ hP G.r₂ hγ₂₀ hγ₂₁ hπ₁ hπ₂
    refine ⟨fun s a₁ a₂ ↦ (congr_fun (congr_fun (congr_fun hfp₁ s) a₁) a₂).symm,
      fun s a₁ a₂ ↦ (congr_fun (congr_fun (congr_fun hfp₂ s) a₁) a₂).symm, fun s₀ ↦ ?_⟩
    rw [isStateMixedNashEquilibrium_iff]
    refine ⟨hπ₁.isProbDist s₀, hπ₂.isProbDist s₀,
      fun p₁ hp₁ ↦ stateMixedOptimal_of_valueOptimal hP hγ₁₀ hγ₁₁ hπ₁ hπ₂ hopt₁ s₀ p₁ hp₁,
      fun p₂ hp₂ ↦ ?_⟩
    have hopt₂_swap : ∀ π₂' : Matrix S A₂ ℝ, IsStochasticMatrix π₂' →
        ∀ s : S, sgPlayerOneValue G.swap π₂' π₁ s ≤ sgPlayerOneValue G.swap π₂ π₁ s := by
      intro π₂' hπ₂' s
      have h1 := congr_fun (sgPolicyValue_swap G π₁ π₂') s
      have h2 := congr_fun (sgPolicyValue_swap G π₁ π₂) s
      simp only [sgPlayerOneValue_def, TwoPlayerStochasticGame.swap_γ₁] at h1 h2 ⊢
      rw [h1, h2]
      exact hopt₂ π₂' hπ₂' s
    have hswap :=
      stateMixedOptimal_of_valueOptimal (isMarkovGameKernel_swap hP) hγ₂₀ hγ₂₁ hπ₂ hπ₁
        hopt₂_swap s₀ p₂ hp₂
    have hQ₂_swap_eq : ∀ s a₂ a₁,
        sgFullInfoPolicyQ G.swap.P G.swap.r₁ G.γ₂ π₂ π₁ s a₂ a₁ =
          sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂ s a₁ a₂ := by
      intro s a₂ a₁
      have hval := sgPolicyValue_swap G π₁ π₂
      simp only [sgPlayerTwoValue_def] at hval
      simp only [sgFullInfoPolicyQ_apply, TwoPlayerStochasticGame.swap_r₁,
        TwoPlayerStochasticGame.swap_P, hval]
    have hmul_eq : ∀ (q₂ : A₂ → ℝ),
        sgDistVecMul q₂ (π₁ s₀)
          (sgStateQMatrix (sgFullInfoPolicyQ G.swap.P G.swap.r₁ G.γ₂ π₂ π₁) s₀) =
        sgDistVecMul (π₁ s₀) q₂ (sgStateQMatrix (sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂) s₀) := by
      intro q₂
      simp only [sgDistVecMul_apply, sgStateQMatrix_apply, hQ₂_swap_eq]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    simpa only [TwoPlayerStochasticGame.swap_γ₁, hmul_eq] using hswap
  · exact IsFullInfoMixedNashQ.isValueNashEquilibrium hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁

/-- Bridge between the paper-local discounted policy value `sgPolicyValue` and the general Markov
game discounted policy value `ProbabilityTheory.mgDiscPolicyValue`. -/
theorem sgPolicyValue_eq_mgDiscPolicyValue [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ) (γ : ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) :
    sgPolicyValue P r γ π₁ π₂ = mgDiscPolicyValue P r γ π₁ π₂ := by
  rw [sgPolicyValue_def, mgDiscPolicyValue_def]

/-- Fink's (1964) equilibrium existence theorem (`main.tex`, line 223): every finite discounted
two-player stochastic game with $\gamma_1, \gamma_2 \in [0, 1)$ admits a stationary mixed-strategy
value-function Nash equilibrium `IsValueNashEquilibrium`. -/
theorem exists_isValueNashEquilibrium
    [Fintype S] [DecidableEq S] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1) :
    ∃ (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ), IsValueNashEquilibrium G π₁ π₂ := by
  obtain ⟨π₁, π₂, hπ₁, hπ₂, hopt₁, hopt₂⟩ :=
    exists_stationary_mixed_nash_discounted_markov_game hP G.r₁ G.r₂ hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁
  refine ⟨π₁, π₂, isValueNashEquilibrium_iff.mpr ⟨hπ₁, hπ₂, ?_, ?_⟩⟩
  · intro π₁' hπ₁' s
    simpa only [sgPlayerOneValue_def, sgPolicyValue_eq_mgDiscPolicyValue] using hopt₁ π₁' hπ₁' s
  · intro π₂' hπ₂' s
    simpa only [sgPlayerTwoValue_def, sgPolicyValue_eq_mgDiscPolicyValue] using hopt₂ π₂' hπ₂' s

/-- Existence of a full-information mixed-strategy Nash $Q$-equilibrium `IsFullInfoMixedNashQ`
together with its discounted value-function Nash equilibrium `IsValueNashEquilibrium` for every
finite discounted two-player stochastic game with $\gamma_1, \gamma_2 \in [0, 1)$. -/
theorem exists_isFullInfoMixedNashQ
    [Fintype S] [DecidableEq S] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1) :
    ∃ (Q₁ Q₂ : S → A₁ → A₂ → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ),
      IsFullInfoMixedNashQ G Q₁ Q₂ π₁ π₂ ∧ IsValueNashEquilibrium G π₁ π₂ := by
  obtain ⟨π₁, π₂, hVal⟩ := exists_isValueNashEquilibrium hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁
  exact ⟨sgFullInfoPolicyQ G.P G.r₁ G.γ₁ π₁ π₂, sgFullInfoPolicyQ G.P G.r₂ G.γ₂ π₁ π₂,
    π₁, π₂,
    (isValueNashEquilibrium_iff_isFullInfoMixedNashQ hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁ π₁ π₂).mp hVal,
    hVal⟩

/-- Existence of a partial-information marginal $Q$-fixed point `IsMarginalQFixedPoint` for every
finite discounted two-player stochastic game with $\gamma_1, \gamma_2 \in [0, 1)$. -/
theorem exists_isMarginalQFixedPoint
    [Fintype S] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1) :
    ∃ (Q₁ : S → A₁ → ℝ) (Q₂ : S → A₂ → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ),
      IsMarginalQFixedPoint G Q₁ Q₂ π₁ π₂ := by
  classical
  obtain ⟨Q₁, Q₂, π₁, π₂, hFull, _⟩ := exists_isFullInfoMixedNashQ hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁
  exact ⟨sgMarginalizeQ Q₁ π₂, sgMarginalizeP2 Q₂ π₁, π₁, π₂, hFull.isMarginalQFixedPoint⟩

/-- A pure-strategy partial-information marginal $Q$-fixed point consists of marginal tables
$(Q_1, Q_2)$ and deterministic stationary action maps $(a_1, a_2)$ solving the marginal Bellman
equations and achieving the pointwise pure maximum at every state. -/
def IsPureMarginalQFixedPoint [Fintype S] [DecidableEq A₁] [DecidableEq A₂]
    [Fintype A₁] [Fintype A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂)
    (Q₁ : S → A₁ → ℝ) (Q₂ : S → A₂ → ℝ) (a₁ : S → A₁) (a₂ : S → A₂) : Prop :=
  (∀ s a₁', Q₁ s a₁' =
    sgMarginalBellmanOp G.P G.r₁ G.γ₁ (sgPurePolicy a₁) (sgPurePolicy a₂) Q₁ s a₁') ∧
  (∀ s a₂', Q₂ s a₂' =
    sgMarginalBellmanOp G.swap.P G.swap.r₁ G.γ₂ (sgPurePolicy a₂) (sgPurePolicy a₁) Q₂ s a₂') ∧
  (∀ s a₁', Q₁ s a₁' ≤ Q₁ s (a₁ s)) ∧
  (∀ s a₂', Q₂ s a₂' ≤ Q₂ s (a₂ s))

lemma isPureMarginalQFixedPoint_iff [Fintype S] [DecidableEq A₁] [DecidableEq A₂]
    [Fintype A₁] [Fintype A₂] {G : TwoPlayerStochasticGame S A₁ A₂}
    {Q₁ : S → A₁ → ℝ} {Q₂ : S → A₂ → ℝ} {a₁ : S → A₁} {a₂ : S → A₂} :
    IsPureMarginalQFixedPoint G Q₁ Q₂ a₁ a₂ ↔
      (∀ s a₁', Q₁ s a₁' =
        sgMarginalBellmanOp G.P G.r₁ G.γ₁ (sgPurePolicy a₁) (sgPurePolicy a₂) Q₁ s a₁') ∧
      (∀ s a₂', Q₂ s a₂' =
        sgMarginalBellmanOp G.swap.P G.swap.r₁ G.γ₂
          (sgPurePolicy a₂) (sgPurePolicy a₁) Q₂ s a₂') ∧
      (∀ s a₁', Q₁ s a₁' ≤ Q₁ s (a₁ s)) ∧
      (∀ s a₂', Q₂ s a₂' ≤ Q₂ s (a₂ s)) := by
  rw [IsPureMarginalQFixedPoint]

/-- Pure-strategy discounted value-function Nash equilibrium under unilateral pure-policy
deviations (`main.tex`, Remark 1). -/
def IsPureValueNashEquilibrium [Fintype S] [DecidableEq S]
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (a₁ : S → A₁) (a₂ : S → A₂) : Prop :=
  (∀ a₁' : S → A₁, ∀ s : S,
    sgPlayerOneValue G (sgPurePolicy a₁') (sgPurePolicy a₂) s ≤
      sgPlayerOneValue G (sgPurePolicy a₁) (sgPurePolicy a₂) s) ∧
  (∀ a₂' : S → A₂, ∀ s : S,
    sgPlayerTwoValue G (sgPurePolicy a₁) (sgPurePolicy a₂') s ≤
      sgPlayerTwoValue G (sgPurePolicy a₁) (sgPurePolicy a₂) s)

lemma isPureValueNashEquilibrium_iff [Fintype S] [DecidableEq S]
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} {a₁ : S → A₁} {a₂ : S → A₂} :
    IsPureValueNashEquilibrium G a₁ a₂ ↔
      (∀ a₁' : S → A₁, ∀ s : S,
        sgPlayerOneValue G (sgPurePolicy a₁') (sgPurePolicy a₂) s ≤
          sgPlayerOneValue G (sgPurePolicy a₁) (sgPurePolicy a₂) s) ∧
      (∀ a₂' : S → A₂, ∀ s : S,
        sgPlayerTwoValue G (sgPurePolicy a₁) (sgPurePolicy a₂') s ≤
          sgPlayerTwoValue G (sgPurePolicy a₁) (sgPurePolicy a₂) s) := by
  rw [IsPureValueNashEquilibrium]

/-- Clarifying Remark 1 (`main.tex` lines 304–306): every pure marginal $Q$-fixed point
`IsPureMarginalQFixedPoint` induces a full mixed marginal $Q$-fixed point `IsMarginalQFixedPoint`
for `(sgPurePolicy a₁, sgPurePolicy a₂)`, and hence is already a full `IsValueNashEquilibrium`
against **all** mixed unilateral deviations (not merely pure deviations). -/
theorem IsPureMarginalQFixedPoint.isMarginalQFixedPoint_and_valueNash
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    {Q₁ : S → A₁ → ℝ} {Q₂ : S → A₂ → ℝ} {a₁ : S → A₁} {a₂ : S → A₂}
    (hPure : IsPureMarginalQFixedPoint G Q₁ Q₂ a₁ a₂) :
    IsMarginalQFixedPoint G Q₁ Q₂ (sgPurePolicy a₁) (sgPurePolicy a₂) ∧
      IsValueNashEquilibrium G (sgPurePolicy a₁) (sgPurePolicy a₂) ∧
      IsPureValueNashEquilibrium G a₁ a₂ := by
  rcases hPure with ⟨hQ₁, hQ₂, hopt₁, hopt₂⟩
  have hMarg : IsMarginalQFixedPoint G Q₁ Q₂ (sgPurePolicy a₁) (sgPurePolicy a₂) := by
    refine ⟨hQ₁, hQ₂, fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row a₁ s, fun a ↦ ?_⟩
      rw [sgPurePolicy_row, sgMarginalValue_sgDiracDist]
      exact hopt₁ s a
    · rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row a₂ s, fun a ↦ ?_⟩
      rw [sgPurePolicy_row, sgMarginalValue_sgDiracDist]
      exact hopt₂ s a
  have hVal := (hMarg.existsUnique_fullInfoNashQ hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁).2.2.2.2
  have hPureVal : IsPureValueNashEquilibrium G a₁ a₂ :=
    ⟨fun a₁' s ↦ hVal.2.2.1 (sgPurePolicy a₁') (isStochasticMatrix_sgPurePolicy a₁') s,
      fun a₂' s ↦ hVal.2.2.2 (sgPurePolicy a₂') (isStochasticMatrix_sgPurePolicy a₂') s⟩
  exact ⟨hMarg, hVal, hPureVal⟩

/-- Every full-information pure-strategy Nash $Q$-solution `IsFullInfoPureNashQ G Q₁ Q₂ a₁ a₂`
marginalizes to a pure-strategy marginal $Q$-fixed point `IsPureMarginalQFixedPoint`, and hence
yields both a mixed value-function Nash equilibrium `IsValueNashEquilibrium` and a pure
value-function Nash equilibrium `IsPureValueNashEquilibrium`. -/
theorem IsFullInfoPureNashQ.isPureMarginalQFixedPoint_and_valueNash
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    {Q₁ Q₂ : S → A₁ → A₂ → ℝ} {a₁ : S → A₁} {a₂ : S → A₂}
    (hPure : IsFullInfoPureNashQ G Q₁ Q₂ a₁ a₂) :
    IsPureMarginalQFixedPoint G
        (sgMarginalizeQ Q₁ (sgPurePolicy a₂))
        (sgMarginalizeP2 Q₂ (sgPurePolicy a₁)) a₁ a₂ ∧
      IsValueNashEquilibrium G (sgPurePolicy a₁) (sgPurePolicy a₂) ∧
      IsPureValueNashEquilibrium G a₁ a₂ := by
  have hMarg := (isFullInfoPureNashQ_iff_isFullInfoMixedNashQ.mp hPure).isMarginalQFixedPoint
  have hMargSpec := isMarginalQFixedPoint_iff.mp hMarg
  have hPureSpec := isFullInfoPureNashQ_iff.mp hPure
  have hPureMarg :
      IsPureMarginalQFixedPoint G
        (sgMarginalizeQ Q₁ (sgPurePolicy a₂))
        (sgMarginalizeP2 Q₂ (sgPurePolicy a₁)) a₁ a₂ := by
    rw [isPureMarginalQFixedPoint_iff]
    refine ⟨hMargSpec.1, hMargSpec.2.1, fun s a₁' ↦ ?_, fun s a₂' ↦ ?_⟩
    · simp only [sgMarginalizeQ_apply, sgPurePolicy_row, sum_mul_sgDiracDist]
      simpa only [sgStateQMatrix_apply] using (isPureBimatrixNash_iff.mp (hPureSpec.2.2 s)).1 a₁'
    · simp only [sgMarginalizeP2_apply, sgPurePolicy_row, sum_mul_sgDiracDist]
      simpa only [sgStateQMatrix_apply] using (isPureBimatrixNash_iff.mp (hPureSpec.2.2 s)).2 a₂'
  exact ⟨hPureMarg, (hPureMarg.isMarginalQFixedPoint_and_valueNash hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁).2⟩

private lemma forall_sgPlayerOneValue_le_of_pure
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) {a₁ : S → A₁} {a₂ : S → A₂}
    (hPure₁ : ∀ a₁' : S → A₁, ∀ s : S,
      sgPlayerOneValue G (sgPurePolicy a₁') (sgPurePolicy a₂) s ≤
        sgPlayerOneValue G (sgPurePolicy a₁) (sgPurePolicy a₂) s) :
    ∀ π₁' : Matrix S A₁ ℝ, IsStochasticMatrix π₁' → ∀ s : S,
      sgPlayerOneValue G π₁' (sgPurePolicy a₂) s ≤
        sgPlayerOneValue G (sgPurePolicy a₁) (sgPurePolicy a₂) s := by
  intro π₁' hπ₁' s
  have : Nonempty A₁ := ⟨a₁ s⟩
  have hmax : ∀ s' : S, ∃ aOpt : A₁, ∀ a : A₁,
      mgBestResponseQ G.P G.r₁ G.γ₁ (sgPurePolicy a₂) s' a ≤
        mgBestResponseQ G.P G.r₁ G.γ₁ (sgPurePolicy a₂) s' aOpt := fun s' ↦ by
    obtain ⟨aOpt, _, haOpt⟩ := Finset.exists_max_image Finset.univ
      (mgBestResponseQ G.P G.r₁ G.γ₁ (sgPurePolicy a₂) s') Finset.univ_nonempty
    exact ⟨aOpt, fun a ↦ haOpt a (Finset.mem_univ a)⟩
  choose a₁Opt ha₁Opt using hmax
  have hmem : Matrix.of.symm (sgPurePolicy a₁Opt) ∈
      mgBestResponseSet G.P G.r₁ G.γ₁ (sgPurePolicy a₂) := by
    rw [mem_mgBestResponseSet_iff]
    refine ⟨isStochasticMatrix_sgPurePolicy a₁Opt, fun s' a ↦ ?_⟩
    have hsum :
        ∑ a', Matrix.of.symm (sgPurePolicy a₁Opt) s' a' *
            mgBestResponseQ G.P G.r₁ G.γ₁ (sgPurePolicy a₂) s' a' =
          mgBestResponseQ G.P G.r₁ G.γ₁ (sgPurePolicy a₂) s' (a₁Opt s') := by
      change ∑ a', sgPurePolicy a₁Opt s' a' *
          mgBestResponseQ G.P G.r₁ G.γ₁ (sgPurePolicy a₂) s' a' =
        mgBestResponseQ G.P G.r₁ G.γ₁ (sgPurePolicy a₂) s' (a₁Opt s')
      simp_rw [sgPurePolicy_row]
      exact sum_sgDiracDist_mul (a₁Opt s') _
    rw [hsum]
    exact ha₁Opt s' a
  have hbr :=
    (mgDiscPolicyValue_eq_mgBestResponseValue_iff_mem_mgBestResponseSet hP G.r₁ hγ₁₀ hγ₁₁
      (isStochasticMatrix_sgPurePolicy a₁Opt) (isStochasticMatrix_sgPurePolicy a₂)).mpr hmem
  calc
    sgPlayerOneValue G π₁' (sgPurePolicy a₂) s
      = mgDiscPolicyValue G.P G.r₁ G.γ₁ π₁' (sgPurePolicy a₂) s := by
        rw [sgPlayerOneValue_def, sgPolicyValue_eq_mgDiscPolicyValue]
    _ ≤ mgBestResponseValue G.P G.r₁ G.γ₁ (sgPurePolicy a₂) s :=
        mgDiscPolicyValue_le_mgBestResponseValue hP G.r₁ hγ₁₀ hγ₁₁ hπ₁'
          (isStochasticMatrix_sgPurePolicy a₂) s
    _ = sgPlayerOneValue G (sgPurePolicy a₁Opt) (sgPurePolicy a₂) s := by
        rw [← hbr, sgPlayerOneValue_def, sgPolicyValue_eq_mgDiscPolicyValue]
    _ ≤ sgPlayerOneValue G (sgPurePolicy a₁) (sgPurePolicy a₂) s := hPure₁ a₁Opt s

/-- Every pure-strategy discounted value-function Nash equilibrium
`IsPureValueNashEquilibrium G a₁ a₂` is already a full mixed-strategy value-function Nash
equilibrium `IsValueNashEquilibrium G (sgPurePolicy a₁) (sgPurePolicy a₂)` resistant to all
unilateral mixed-strategy deviations (Section 2.1 / Remark 1). -/
theorem IsPureValueNashEquilibrium.isValueNashEquilibrium
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    {a₁ : S → A₁} {a₂ : S → A₂}
    (hPure : IsPureValueNashEquilibrium G a₁ a₂) :
    IsValueNashEquilibrium G (sgPurePolicy a₁) (sgPurePolicy a₂) := by
  rw [isPureValueNashEquilibrium_iff] at hPure
  rw [isValueNashEquilibrium_iff]
  refine ⟨isStochasticMatrix_sgPurePolicy a₁, isStochasticMatrix_sgPurePolicy a₂,
    forall_sgPlayerOneValue_le_of_pure hP hγ₁₀ hγ₁₁ hPure.1, fun π₂' hπ₂' s ↦ ?_⟩
  have hPure₂_swap : ∀ a₂' : S → A₂, ∀ s' : S,
      sgPlayerOneValue G.swap (sgPurePolicy a₂') (sgPurePolicy a₁) s' ≤
        sgPlayerOneValue G.swap (sgPurePolicy a₂) (sgPurePolicy a₁) s' := by
    intro a₂' s'
    simpa only [sgPlayerOneValue_def, TwoPlayerStochasticGame.swap_γ₁, sgPolicyValue_swap] using
      hPure.2 a₂' s'
  have hmixed :=
    forall_sgPlayerOneValue_le_of_pure (isMarkovGameKernel_swap hP)
      hγ₂₀ hγ₂₁ hPure₂_swap π₂' hπ₂' s
  simpa only [sgPlayerOneValue_def, TwoPlayerStochasticGame.swap_γ₁, sgPolicyValue_swap] using
    hmixed

/-- A deterministic strategy profile `(a₁, a₂)` is a pure-strategy value-function Nash equilibrium
`IsPureValueNashEquilibrium G a₁ a₂` if and only if `(sgPurePolicy a₁, sgPurePolicy a₂)` is a full
mixed-strategy value-function Nash equilibrium `IsValueNashEquilibrium`. -/
theorem isPureValueNashEquilibrium_iff_isValueNashEquilibrium
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    (a₁ : S → A₁) (a₂ : S → A₂) :
    IsPureValueNashEquilibrium G a₁ a₂ ↔
      IsValueNashEquilibrium G (sgPurePolicy a₁) (sgPurePolicy a₂) := by
  refine ⟨fun h ↦ h.isValueNashEquilibrium hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁, fun h ↦ ?_⟩
  rw [isValueNashEquilibrium_iff] at h
  rw [isPureValueNashEquilibrium_iff]
  exact ⟨fun a₁' s ↦ h.2.2.1 (sgPurePolicy a₁') (isStochasticMatrix_sgPurePolicy a₁') s,
    fun a₂' s ↦ h.2.2.2 (sgPurePolicy a₂') (isStochasticMatrix_sgPurePolicy a₂') s⟩

/-- Characterization of pure-strategy value-function Nash equilibria in terms of full-information
pure-strategy Nash $Q$-solutions (`main.tex`, Definitions 2.3 and 2.5, Remark 1): `(a₁, a₂)` is a
pure value-function Nash equilibrium if and only if there exist full-information $Q$-functions
`(Q₁, Q₂)` satisfying `IsFullInfoPureNashQ G Q₁ Q₂ a₁ a₂`. -/
theorem isPureValueNashEquilibrium_iff_exists_isFullInfoPureNashQ
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    (a₁ : S → A₁) (a₂ : S → A₂) :
    IsPureValueNashEquilibrium G a₁ a₂ ↔ ∃ Q₁ Q₂, IsFullInfoPureNashQ G Q₁ Q₂ a₁ a₂ := by
  constructor
  · intro hPure
    have hVal := hPure.isValueNashEquilibrium hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁
    have hMixed :=
      (isValueNashEquilibrium_iff_isFullInfoMixedNashQ hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁
        (sgPurePolicy a₁) (sgPurePolicy a₂)).mp hVal
    exact ⟨_, _, isFullInfoPureNashQ_iff_isFullInfoMixedNashQ.mpr hMixed⟩
  · rintro ⟨Q₁, Q₂, hFull⟩
    exact (hFull.isPureMarginalQFixedPoint_and_valueNash hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁).2.2

/-- Characterization of pure-strategy value-function Nash equilibria in terms of partial-information
pure-strategy marginal $Q$-fixed points: `(a₁, a₂)` is a pure value-function Nash equilibrium if and
only if there exist marginal $Q$-tables `(Q₁, Q₂)` satisfying `IsPureMarginalQFixedPoint`. -/
theorem isPureValueNashEquilibrium_iff_exists_isPureMarginalQFixedPoint
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {G : TwoPlayerStochasticGame S A₁ A₂} (hP : IsMarkovGameKernel G.P)
    (hγ₁₀ : 0 ≤ G.γ₁) (hγ₁₁ : G.γ₁ < 1) (hγ₂₀ : 0 ≤ G.γ₂) (hγ₂₁ : G.γ₂ < 1)
    (a₁ : S → A₁) (a₂ : S → A₂) :
    IsPureValueNashEquilibrium G a₁ a₂ ↔ ∃ Q₁ Q₂, IsPureMarginalQFixedPoint G Q₁ Q₂ a₁ a₂ := by
  constructor
  · intro hPure
    obtain ⟨Q₁, Q₂, hFull⟩ :=
      (isPureValueNashEquilibrium_iff_exists_isFullInfoPureNashQ
        hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁ a₁ a₂).mp hPure
    exact ⟨_, _, (hFull.isPureMarginalQFixedPoint_and_valueNash hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁).1⟩
  · rintro ⟨Q₁, Q₂, hPureMarg⟩
    exact (hPureMarg.isMarginalQFixedPoint_and_valueNash hP hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁).2.2

/-- Matching Pennies has no pure-strategy Nash equilibrium (explaining why mixed strategies are
needed for existence in general two-player games). -/
theorem exists_game_no_pure_nash :
    ∃ (G : TwoPlayerStochasticGame Unit Bool Bool),
      IsMarkovGameKernel G.P ∧ 0 < G.γ₁ ∧ G.γ₁ < 1 ∧ 0 < G.γ₂ ∧ G.γ₂ < 1 ∧
      ∀ (a₁ a₂ : Unit → Bool), ¬ IsPureValueNashEquilibrium G a₁ a₂ := by
  let G : TwoPlayerStochasticGame Unit Bool Bool :=
    { r₁ := fun _ a₁ a₂ ↦ if a₁ = a₂ then 1 else -1
      r₂ := fun _ a₁ a₂ ↦ if a₁ = a₂ then -1 else 1
      P := fun _ _ _ _ ↦ 1
      γ₁ := 1 / 2
      γ₂ := 1 / 2 }
  have hP : IsMarkovGameKernel G.P := by
    rw [isMarkovGameKernel_iff]; intro _ _
    exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [G]⟩
  refine ⟨G, hP, by norm_num [G], by norm_num [G], by norm_num [G], by norm_num [G],
    fun a₁ a₂ hPure ↦ ?_⟩
  have hval : ∀ (f₁ f₂ : Unit → Bool),
      sgPlayerOneValue G (sgPurePolicy f₁) (sgPurePolicy f₂) () =
        (if f₁ () = f₂ () then 2 else -2) ∧
      sgPlayerTwoValue G (sgPurePolicy f₁) (sgPurePolicy f₂) () =
        (if f₁ () = f₂ () then -2 else 2) := by
    intro f₁ f₂
    have h1 := (sgPolicyValue_bellman_eq hP G.r₁ (γ := G.γ₁) (by norm_num [G]) (by norm_num [G])
      (isStochasticMatrix_sgPurePolicy f₁) (isStochasticMatrix_sgPurePolicy f₂) ()).symm
    have h2 := (sgPolicyValue_bellman_eq hP G.r₂ (γ := G.γ₂) (by norm_num [G]) (by norm_num [G])
      (isStochasticMatrix_sgPurePolicy f₁) (isStochasticMatrix_sgPurePolicy f₂) ()).symm
    simp only [mgPolicyCost_sgPurePolicy, mgPolicyTransitionMatrix_sgPurePolicy,
      Fintype.sum_unique, PUnit.default_eq_unit, G] at h1 h2
    rw [sgPlayerOneValue_def, sgPlayerTwoValue_def]
    constructor <;> split_ifs at h1 h2 ⊢ <;> linarith
  have h1 := hPure.1 (fun _ ↦ !(a₁ ())) ()
  have h2 := hPure.2 (fun _ ↦ !(a₂ ())) ()
  rw [(hval (fun _ ↦ !(a₁ ())) a₂).1, (hval a₁ a₂).1] at h1
  rw [(hval a₁ (fun _ ↦ !(a₂ ()))).2, (hval a₁ a₂).2] at h2
  cases ha₁ : a₁ () <;> cases ha₂ : a₂ () <;> simp [ha₁, ha₂] at h1 h2 <;> linarith

/-- Section 3.1 (`\label{sec:uncertainty}`, `main.tex` line 313) Grim Trigger witness:
there exists a two-state discounted Prisoner's Dilemma game $G$ whose stage rewards $r^1, r^2$ are
completely independent of the state $s \in \mathrm{Bool}$, yet $G$ admits a state-dependent
partial-information marginal $Q$-fixed point $(\overline{Q}_*^1, \overline{Q}_*^2,
\overline{\pi}_*^1, \overline{\pi}_*^2)$ in which $(\overline{\pi}_*^1(\mathrm{false}),
\overline{\pi}_*^2(\mathrm{false}))$ is **not** a mixed Nash equilibrium of the stage bimatrix
game $(r^1, r^2)$. -/
theorem exists_nonBimatrixNash_stateDependent_isMarginalQFixedPoint :
    ∃ (G : TwoPlayerStochasticGame Bool Bool Bool)
      (R₁ R₂ : Matrix Bool Bool ℝ)
      (Q₁ Q₂ : Bool → Bool → ℝ) (π₁ π₂ : Matrix Bool Bool ℝ),
      IsMarkovGameKernel G.P ∧ 0 < G.γ₁ ∧ G.γ₁ < 1 ∧ 0 < G.γ₂ ∧ G.γ₂ < 1 ∧
      (∀ s a₁ a₂, G.r₁ s a₁ a₂ = R₁ a₁ a₂ ∧ G.r₂ s a₁ a₂ = R₂ a₁ a₂) ∧
      IsMarginalQFixedPoint G Q₁ Q₂ π₁ π₂ ∧
      π₁ false ≠ π₁ true ∧ Q₁ false ≠ Q₁ true ∧
      ¬ IsStateMixedNashEquilibrium R₁ R₂ (π₁ false) (π₂ false) := by
  let R₁ : Matrix Bool Bool ℝ := Matrix.of fun a₁ a₂ ↦
    if a₁ then (if a₂ then 1 else 3) else (if a₂ then 0 else 2)
  let R₂ : Matrix Bool Bool ℝ := Matrix.of fun a₁ a₂ ↦ R₁ a₂ a₁
  let G : TwoPlayerStochasticGame Bool Bool Bool :=
    { r₁ := fun _ a₁ a₂ ↦ R₁ a₁ a₂
      r₂ := fun _ a₁ a₂ ↦ R₂ a₁ a₂
      P := fun s a₁ a₂ s' ↦
        if s' = (if s = false ∧ a₁ = false ∧ a₂ = false then false else true) then 1 else 0
      γ₁ := 3 / 4
      γ₂ := 3 / 4 }
  let Q : Bool → Bool → ℝ := fun s a ↦
    if s = false then (if a = false then 8 else 6) else (if a = false then 3 else 4)
  let π : Matrix Bool Bool ℝ := sgPurePolicy id
  have hP : IsMarkovGameKernel G.P := by
    rw [isMarkovGameKernel_iff]; intro a₁ a₂
    refine ⟨fun s s' ↦ by dsimp [G]; split_ifs <;> norm_num, fun s ↦ ?_⟩
    cases s <;> cases a₁ <;> cases a₂ <;> simp [G]
  have hMarg : IsMarginalQFixedPoint G Q Q π π := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s a₁
      cases s <;> cases a₁ <;>
        norm_num [G, R₁, Q, π, sgMarginalBellmanOp_apply, sgMarginalValue_apply,
          sgPurePolicy_apply, Fintype.sum_bool]
    · intro s a₂
      cases s <;> cases a₂ <;>
        norm_num [G, R₁, R₂, Q, π, sgMarginalBellmanOp_apply, sgMarginalValue_apply,
          sgPurePolicy_apply, Fintype.sum_bool]
    · intro s
      rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row id s, fun a ↦ ?_⟩
      cases s <;> cases a <;>
        norm_num [Q, π, sgMarginalValue_apply, sgPurePolicy_apply, Fintype.sum_bool]
    · intro s
      rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row id s, fun a ↦ ?_⟩
      cases s <;> cases a <;>
        norm_num [Q, π, sgMarginalValue_apply, sgPurePolicy_apply, Fintype.sum_bool]
  refine ⟨G, R₁, R₂, Q, Q, π, π, hP, by norm_num [G], by norm_num [G], by norm_num [G],
    by norm_num [G], fun _ _ _ ↦ ⟨rfl, rfl⟩, hMarg, ?_, ?_, ?_⟩
  · intro h; have hf := congr_fun h false; simp [π, sgPurePolicy_apply] at hf
  · intro h; have hf := congr_fun h false; norm_num [Q] at hf
  · intro hNash
    have hdev := hNash.2.2.1 (sgDiracDist true) (isProbDist_sgDiracDist true)
    simp only [π, sgPurePolicy_row, sgDistVecMul_sgDiracDist] at hdev
    norm_num [R₁] at hdev

/-- Unconditional multi-state, multi-action non-vacuity witness for pure-strategy Nash predicates
(`IsFullInfoPureNashQ`, `IsPureBimatrixNash`, `IsPureMarginalQFixedPoint`, and
`IsPureValueNashEquilibrium`) jointly with `IsMarkovGameKernel G.P` and `0 < G.γ₁, G.γ₂ < 1`. -/
theorem exists_multiState_pureNash_witness :
    ∃ (G : TwoPlayerStochasticGame Bool Bool Bool) (Q₁m Q₂m : Bool → Bool → ℝ)
      (Q₁f Q₂f : Bool → Bool → Bool → ℝ) (a₁ a₂ : Bool → Bool),
      IsMarkovGameKernel G.P ∧ 0 < G.γ₁ ∧ G.γ₁ < 1 ∧ 0 < G.γ₂ ∧ G.γ₂ < 1 ∧
      G.γ₁ ≠ G.γ₂ ∧ G.r₁ false ≠ G.r₁ true ∧ G.r₂ false ≠ G.r₂ true ∧
      0 < G.P false false false false ∧ G.P false false false false < 1 ∧
      a₁ false ≠ a₁ true ∧ a₂ false ≠ a₂ true ∧ IsFullInfoPureNashQ G Q₁f Q₂f a₁ a₂ ∧
      (∀ s, IsPureBimatrixNash (sgStateQMatrix Q₁f s) (sgStateQMatrix Q₂f s) (a₁ s) (a₂ s)) ∧
      IsPureMarginalQFixedPoint G Q₁m Q₂m a₁ a₂ ∧ IsPureValueNashEquilibrium G a₁ a₂ := by
  let P : Bool → Bool → Bool → Bool → ℝ := fun s a₁ a₂ s' ↦
    let p := if !s then (if !a₁ then 3 / 4 else 1 / 4) else (if a₂ then 1 / 4 else 3 / 4)
    if !s' then p else 1 - p
  let G : TwoPlayerStochasticGame Bool Bool Bool :=
    { r₁ := fun s a₁ a₂ ↦
        (if s then 9 / 4 else 3 / 4) - (if a₁ = s then 0 else 1) - (if a₂ = s then 0 else 1 / 2)
      r₂ := fun s a₁ a₂ ↦
        (if s then 17 / 4 else 7 / 4) - (if a₂ = s then 0 else 2) - (if a₁ = s then 0 else 1 / 2)
      P := P, γ₁ := 1 / 2, γ₂ := 1 / 3 }
  let Q₁ s a₁ a₂ := G.r₁ s a₁ a₂ + G.γ₁ * ∑ s', G.P s a₁ a₂ s' * (if s' then 4 else 2)
  let Q₂ s a₁ a₂ := G.r₂ s a₁ a₂ + G.γ₂ * ∑ s', G.P s a₁ a₂ s' * (if s' then 6 else 3)
  have hP : IsMarkovGameKernel G.P := by
    rw [isMarkovGameKernel_iff]; intro a₁ a₂
    refine ⟨fun s s' ↦ by cases s <;> cases a₁ <;> cases a₂ <;> cases s' <;> norm_num [G, P],
      fun s ↦ by cases s <;> cases a₁ <;> cases a₂ <;> norm_num [G, P, Fintype.sum_bool]⟩
  have hFull : IsFullInfoPureNashQ G Q₁ Q₂ id id := by
    rw [isFullInfoPureNashQ_iff]; simp_rw [isPureBimatrixNash_iff]
    refine ⟨fun s a₁' a₂' ↦ ?_, fun s a₁' a₂' ↦ ?_, fun s ↦ ⟨fun a₁' ↦ ?_, fun a₂' ↦ ?_⟩⟩ <;>
      cases s <;> (try cases a₁') <;> (try cases a₂') <;>
        norm_num [G, P, Q₁, Q₂, sgStateQMatrix_apply, Fintype.sum_bool]
  have hRest := hFull.isPureMarginalQFixedPoint_and_valueNash hP
    (by norm_num [G]) (by norm_num [G]) (by norm_num [G]) (by norm_num [G])
  refine ⟨G, _, _, Q₁, Q₂, id, id, hP, by norm_num [G], by norm_num [G], by norm_num [G],
    by norm_num [G], by norm_num [G], ?_, ?_, by norm_num [G, P], by norm_num [G, P],
    by decide, by decide, hFull, (isFullInfoPureNashQ_iff.mp hFull).2.2, hRest.1, hRest.2.2⟩
  · intro h; have hf := congr_fun (congr_fun h true) true; norm_num [G] at hf
  · intro h; have hf := congr_fun (congr_fun h true) true; norm_num [G] at hf

end Papers.arxiv_2302_10830
