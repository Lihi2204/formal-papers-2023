module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negash Medhin, Andrew Papanicolaou, Marwen
   Zrida, "Partial-Information Q-Learning for General Two-Player Stochastic Games",
   arXiv:2302.10830 (v1), https://arxiv.org/abs/2302.10830. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2302_10830.Defs
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Markov Chain Path Laws, Discounted Value Expectations, and Bayes Posteriors (`arXiv:2302.10830v1`)

This module realizes the probabilistic trajectory process of Negash Medhin, Andrew Papanicolaou,
and Marwen Zrida, *"Partial-Information Q-Learning for General Two-Player Stochastic Games"*,
`arXiv:2302.10830v1` on `TauCeti.Probability.markovChainLaw`, linking the algebraic policy value
and filtering definitions to genuine measure-theoretic path laws:

1. **Joint state-action Markov kernel and path measure (`\eqref{eq:vi}`, lines 109–122)**:
   constructs the initial and one-step state-action probability distributions
   `sgInitDistVec` / `sgStepDistVec`, their `PMF` and `ProbabilityTheory.Kernel` lifts
   `sgGameKernel`, and the path measure `sgGamePathLaw` on `ℕ → S × A₁ × A₂` via
   `TauCeti.Probability.markovChainLaw`.
2. **Expectation series realization of discounted values (`\eqref{eq:vi}`)**:
   computes the time-`t` marginal law of `sgGamePathLaw` and proves
   `sgPolicyValue_eq_tsum_integral`, equating `sgPolicyValue` to the discounted sum of trajectory
   Bochner expectations.
3. **Finite-horizon observation conditioning, Bayes action posterior, and EM likelihood
   (lines 327, 344–345)**:
   computes finite-prefix cylinder masses under `sgGamePathLaw`, proves that conditioning on
   Player 1's observed history `(s_{0:t}, a^1_{0:t-1})` factors across time into the Bayes action
   posterior (`sgCondProb_action_eq_bayes`), and identifies the conditional integral of the
   complete-data log-likelihood.
4. **Partial-information learning stochastic process predicate (lines 114–121, 287–303)**:
   defines `IsPartialInfoGameProcess` encoding the adapted conditional action and state transition
   laws, optimal mixed-strategy selections, and almost-sure step-size divergence.

## Main declarations

* `Papers.arxiv_2302_10830.sgInitDistVec`, `Papers.arxiv_2302_10830.sgInitPMF`,
  `Papers.arxiv_2302_10830.sgStepDistVec`, `Papers.arxiv_2302_10830.sgStepPMF`,
  `Papers.arxiv_2302_10830.sgGameKernel`, `Papers.arxiv_2302_10830.sgGamePathLaw`.
* `Papers.arxiv_2302_10830.sgGamePathLaw_map_eval_singleton`,
  `Papers.arxiv_2302_10830.integral_sgGamePathLaw_eval`,
  `Papers.arxiv_2302_10830.sgPolicyValue_eq_tsum_integral`.
* `Papers.arxiv_2302_10830.sgGamePathLaw_prefix_singleton`,
  `Papers.arxiv_2302_10830.sgPlayer1ObsEvent`,
  `Papers.arxiv_2302_10830.sgGamePathLaw_player1ObsEvent`,
  `Papers.arxiv_2302_10830.sgGamePathLaw_player1ObsEvent_inter_actions`,
  `Papers.arxiv_2302_10830.sgCondProb_action_eq_bayes`,
  `Papers.arxiv_2302_10830.sgCondIntegral_completeLogLik_eq`.
* `Papers.arxiv_2302_10830.sgHistPrefix`,
  `Papers.arxiv_2302_10830.IsPartialInfoGameProcess`.

## Source correspondence

* `main.tex` (`arXiv:2302.10830v1`):
  * `\eqref{eq:vi}` and probabilistic flow (Section 2, lines 105–122):
    `Papers.arxiv_2302_10830.sgInitPMF`, `Papers.arxiv_2302_10830.sgGameKernel`,
    `Papers.arxiv_2302_10830.sgGamePathLaw`,
    `Papers.arxiv_2302_10830.sgPolicyValue_eq_tsum_integral`.
  * Bayes action posterior and EM expected log-likelihood (Section 3.2, lines 327, 344–345):
    `Papers.arxiv_2302_10830.sgPlayer1ObsEvent`,
    `Papers.arxiv_2302_10830.sgCondProb_action_eq_bayes`,
    `Papers.arxiv_2302_10830.sgCondIntegral_completeLogLik_eq`.
  * Stochastic approximation process flow and step-size conditions (Section 3, lines 287–303):
    `Papers.arxiv_2302_10830.IsPartialInfoGameProcess`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_10830

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

variable {S A₁ A₂ : Type*}

/-! ### 1. Joint state-action Markov kernel and `markovChainLaw` path measure -/

/-- Initial joint probability weight on `S × A₁ × A₂` starting from state `s₀` with independent
action draws `a₁ ~ π₁(s₀, ·)` and `a₂ ~ π₂(s₀, ·)`. -/
def sgInitDistVec [DecidableEq S] (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (s₀ : S) (p : S × A₁ × A₂) : ℝ :=
  sgDiracDist s₀ p.1 * π₁ s₀ p.2.1 * π₂ s₀ p.2.2

@[simp]
lemma sgInitDistVec_apply [DecidableEq S] (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (s₀ : S) (p : S × A₁ × A₂) :
    sgInitDistVec π₁ π₂ s₀ p = sgDiracDist s₀ p.1 * π₁ s₀ p.2.1 * π₂ s₀ p.2.2 := by
  rw [sgInitDistVec]

/-- `sgInitDistVec` is a probability distribution on `S × A₁ × A₂` for row-stochastic policies
`(π₁, π₂)`. -/
theorem isProbDist_sgInitDistVec [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) (s₀ : S) :
    IsProbDist (sgInitDistVec π₁ π₂ s₀) := by
  rw [isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (mul_nonneg (sgDiracDist_nonneg s₀ p.1) (hπ₁.nonneg s₀ p.2.1))
    (hπ₂.nonneg s₀ p.2.2), ?_⟩
  simp only [sgInitDistVec_apply, Fintype.sum_prod_type]
  calc
    ∑ s : S, ∑ a₁ : A₁, ∑ a₂ : A₂, sgDiracDist s₀ s * π₁ s₀ a₁ * π₂ s₀ a₂
      = ∑ s : S, sgDiracDist s₀ s * ((∑ a₁ : A₁, π₁ s₀ a₁) * ∑ a₂ : A₂, π₂ s₀ a₂) := by
        refine sum_congr rfl fun s _ ↦ ?_
        calc
          ∑ a₁ : A₁, ∑ a₂ : A₂, sgDiracDist s₀ s * π₁ s₀ a₁ * π₂ s₀ a₂
            = ∑ a₁ : A₁, (sgDiracDist s₀ s * π₁ s₀ a₁) * ∑ a₂ : A₂, π₂ s₀ a₂ :=
              sum_congr rfl fun a₁ _ ↦ (mul_sum _ _ _).symm
          _ = (∑ a₁ : A₁, sgDiracDist s₀ s * π₁ s₀ a₁) * ∑ a₂ : A₂, π₂ s₀ a₂ :=
              (sum_mul _ _ _).symm
          _ = sgDiracDist s₀ s * ((∑ a₁ : A₁, π₁ s₀ a₁) * ∑ a₂ : A₂, π₂ s₀ a₂) := by
              rw [← mul_sum, mul_assoc]
    _ = ∑ s : S, sgDiracDist s₀ s * (1 * 1) := by simp [hπ₁.row_sum s₀, hπ₂.row_sum s₀]
    _ = 1 := by simp

/-- Initial state-action probability mass function `PMF (S × A₁ × A₂)` started at `s₀`. -/
noncomputable def sgInitPMF [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) (s₀ : S) :
    PMF (S × A₁ × A₂) :=
  (isProbDist_sgInitDistVec hπ₁ hπ₂ s₀).toPMF

@[simp]
lemma sgInitPMF_apply [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (p : S × A₁ × A₂) :
    sgInitPMF π₁ π₂ hπ₁ hπ₂ s₀ p = ENNReal.ofReal (sgInitDistVec π₁ π₂ s₀ p) := by
  rw [sgInitPMF, IsProbDist.toPMF_apply]

/-- One-step state-action transition weight from `(s, a₁, a₂)` to `(s', a₁', a₂')`:
`P(s, a₁, a₂, s') * π₁(s', a₁') * π₂(s', a₂')`. -/
def sgStepDistVec (P : S → A₁ → A₂ → S → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (p p' : S × A₁ × A₂) : ℝ :=
  P p.1 p.2.1 p.2.2 p'.1 * π₁ p'.1 p'.2.1 * π₂ p'.1 p'.2.2

@[simp]
lemma sgStepDistVec_apply (P : S → A₁ → A₂ → S → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (p p' : S × A₁ × A₂) :
    sgStepDistVec P π₁ π₂ p p' =
      P p.1 p.2.1 p.2.2 p'.1 * π₁ p'.1 p'.2.1 * π₂ p'.1 p'.2.2 := by
  rw [sgStepDistVec]

/-- `sgStepDistVec P π₁ π₂ p` is a probability distribution on `S × A₁ × A₂` when `P` is a
Markov game kernel and `(π₁, π₂)` are row-stochastic. -/
theorem isProbDist_sgStepDistVec [Fintype S] [Fintype A₁] [Fintype A₂]
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P)
    {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) (p : S × A₁ × A₂) :
    IsProbDist (sgStepDistVec P π₁ π₂ p) := by
  rw [isProbDist_iff]
  refine ⟨fun p' ↦ mul_nonneg
    (mul_nonneg (hP.nonneg p.1 p.2.1 p.2.2 p'.1) (hπ₁.nonneg p'.1 p'.2.1))
    (hπ₂.nonneg p'.1 p'.2.2), ?_⟩
  simp only [sgStepDistVec_apply, Fintype.sum_prod_type]
  calc
    ∑ s' : S, ∑ a₁' : A₁, ∑ a₂' : A₂,
        P p.1 p.2.1 p.2.2 s' * π₁ s' a₁' * π₂ s' a₂'
      = ∑ s' : S, P p.1 p.2.1 p.2.2 s' * ((∑ a₁' : A₁, π₁ s' a₁') * ∑ a₂' : A₂, π₂ s' a₂') := by
        refine sum_congr rfl fun s' _ ↦ ?_
        calc
          ∑ a₁' : A₁, ∑ a₂' : A₂, P p.1 p.2.1 p.2.2 s' * π₁ s' a₁' * π₂ s' a₂'
            = ∑ a₁' : A₁, (P p.1 p.2.1 p.2.2 s' * π₁ s' a₁') * ∑ a₂' : A₂, π₂ s' a₂' :=
              sum_congr rfl fun a₁' _ ↦ (mul_sum _ _ _).symm
          _ = (∑ a₁' : A₁, P p.1 p.2.1 p.2.2 s' * π₁ s' a₁') * ∑ a₂' : A₂, π₂ s' a₂' :=
              (sum_mul _ _ _).symm
          _ = P p.1 p.2.1 p.2.2 s' * ((∑ a₁' : A₁, π₁ s' a₁') * ∑ a₂' : A₂, π₂ s' a₂') := by
              rw [← mul_sum, mul_assoc]
    _ = ∑ s' : S, P p.1 p.2.1 p.2.2 s' * (1 * 1) := by
        refine sum_congr rfl fun s' _ ↦ ?_
        simp [hπ₁.row_sum s', hπ₂.row_sum s']
    _ = 1 := by simp [hP.sum_eq_one p.1 p.2.1 p.2.2]

/-- One-step transition `PMF (S × A₁ × A₂)` induced by kernel `P` and policies `(π₁, π₂)`. -/
noncomputable def sgStepPMF [Fintype S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (p : S × A₁ × A₂) : PMF (S × A₁ × A₂) :=
  (isProbDist_sgStepDistVec hP hπ₁ hπ₂ p).toPMF

@[simp]
lemma sgStepPMF_apply [Fintype S] [Fintype A₁] [Fintype A₂]
    (P : S → A₁ → A₂ → S → ℝ) (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (p p' : S × A₁ × A₂) :
    sgStepPMF P π₁ π₂ hP hπ₁ hπ₂ p p' = ENNReal.ofReal (sgStepDistVec P π₁ π₂ p p') := by
  rw [sgStepPMF, IsProbDist.toPMF_apply]

section KernelDef

variable [Fintype S] [Fintype A₁] [Fintype A₂]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A₁] [DiscreteMeasurableSpace A₁]
  [MeasurableSpace A₂] [DiscreteMeasurableSpace A₂]

/-- Transition kernel `ProbabilityTheory.Kernel (S × A₁ × A₂) (S × A₁ × A₂)` generated by `P`
and stationary policies `(π₁, π₂)`. -/
noncomputable def sgGameKernel (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) :
    Kernel (S × A₁ × A₂) (S × A₁ × A₂) :=
  Kernel.ofPMF (sgStepPMF P π₁ π₂ hP hπ₁ hπ₂)

instance instIsMarkovKernelSgGameKernel (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) :
    IsMarkovKernel (sgGameKernel P π₁ π₂ hP hπ₁ hπ₂) := by
  rw [sgGameKernel]
  infer_instance

@[simp]
lemma sgGameKernel_apply_singleton (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (p p' : S × A₁ × A₂) :
    sgGameKernel P π₁ π₂ hP hπ₁ hπ₂ p {p'} = ENNReal.ofReal (sgStepDistVec P π₁ π₂ p p') := by
  rw [sgGameKernel, Kernel.ofPMF_apply_singleton, sgStepPMF_apply]

end KernelDef

section PathMeasure

variable [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A₁] [DiscreteMeasurableSpace A₁]
  [MeasurableSpace A₂] [DiscreteMeasurableSpace A₂]

/-- Path law on `ℕ → S × A₁ × A₂` of the stochastic game started at state `s₀` under stationary
policies `(π₁, π₂)`, constructed via `TauCeti.Probability.markovChainLaw`. -/
noncomputable def sgGamePathLaw (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) : Measure (ℕ → S × A₁ × A₂) :=
  markovChainLaw (sgInitPMF π₁ π₂ hπ₁ hπ₂ s₀).toMeasure (sgGameKernel P π₁ π₂ hP hπ₁ hπ₂)

lemma sgGamePathLaw_def (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) :
    sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀ =
      markovChainLaw (sgInitPMF π₁ π₂ hπ₁ hπ₂ s₀).toMeasure (sgGameKernel P π₁ π₂ hP hπ₁ hπ₂) := by
  rw [sgGamePathLaw]

instance instIsProbabilityMeasureSgGamePathLaw (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) :
    IsProbabilityMeasure (sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀) := by
  rw [sgGamePathLaw_def]
  infer_instance

/-! ### 2. Expectation series representation of `sgPolicyValue` -/

omit [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A₁] [DiscreteMeasurableSpace A₁]
  [MeasurableSpace A₂] [DiscreteMeasurableSpace A₂] in
private lemma isStochasticMatrix_mgPolicyTransitionMatrix_pow
    {P : S → A₁ → A₂ → S → ℝ} (hP : IsMarkovGameKernel P)
    {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) (n : ℕ) :
    IsStochasticMatrix (mgPolicyTransitionMatrix P π₁ π₂ ^ n) := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hπ₁ hπ₂
  induction n with
  | zero => rw [pow_zero]; exact isStochasticMatrix_one
  | succ _ ihM => rw [pow_succ]; exact ihM.mul hM

/-- Exact time-`t` marginal distribution of `(s_t, a₁_t, a₂_t)` under `sgGamePathLaw`:
`(P_{π₁,π₂}^t)(s₀, s') * π₁(s', a₁') * π₂(s', a₂')`. -/
theorem sgGamePathLaw_map_eval_singleton (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (p : S × A₁ × A₂) :
    ((sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀).map (fun ω ↦ ω t)) {p} =
      ENNReal.ofReal
        (((mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ p.1) * π₁ p.1 p.2.1 * π₂ p.1 p.2.2) := by
  induction t generalizing p with
  | zero =>
    rw [sgGamePathLaw_def, markovChainLaw_map_eval_zero,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), sgInitPMF_apply,
      sgInitDistVec_apply, pow_zero]
    by_cases hs : p.1 = s₀
    · subst hs
      simp [sgDiracDist_apply]
    · have hs' : s₀ ≠ p.1 := fun h ↦ hs h.symm
      simp [sgDiracDist_apply, hs, hs']
  | succ t ih =>
    rw [sgGamePathLaw_def, markovChainLaw_map_eval_succ,
      Measure.bind_apply (measurableSet_singleton p) (Kernel.aemeasurable _), lintegral_fintype]
    have ih' : ∀ q : S × A₁ × A₂,
        ((markovChainLaw (sgInitPMF π₁ π₂ hπ₁ hπ₂ s₀).toMeasure
          (sgGameKernel P π₁ π₂ hP hπ₁ hπ₂)).map (fun ω ↦ ω t)) {q} =
          ENNReal.ofReal
            (((mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ q.1) * π₁ q.1 q.2.1 * π₂ q.1 q.2.2) :=
      fun q ↦ by simpa only [← sgGamePathLaw_def] using ih q
    simp_rw [sgGameKernel_apply_singleton, ih', sgStepDistVec_apply]
    have hpow_nn : ∀ s', 0 ≤ (mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ s' :=
      (isStochasticMatrix_mgPolicyTransitionMatrix_pow hP hπ₁ hπ₂ t).nonneg s₀
    have hprod_eq : ∀ q : S × A₁ × A₂,
        ENNReal.ofReal (P q.1 q.2.1 q.2.2 p.1 * π₁ p.1 p.2.1 * π₂ p.1 p.2.2) *
          ENNReal.ofReal
            (((mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ q.1) * π₁ q.1 q.2.1 * π₂ q.1 q.2.2) =
        ENNReal.ofReal
          (((mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ q.1) *
            (π₁ q.1 q.2.1 * π₂ q.1 q.2.2 * P q.1 q.2.1 q.2.2 p.1) *
            π₁ p.1 p.2.1 * π₂ p.1 p.2.2) := by
      intro q
      have ha : 0 ≤ P q.1 q.2.1 q.2.2 p.1 * π₁ p.1 p.2.1 * π₂ p.1 p.2.2 :=
        mul_nonneg (mul_nonneg (hP.nonneg q.1 q.2.1 q.2.2 p.1) (hπ₁.nonneg p.1 p.2.1))
          (hπ₂.nonneg p.1 p.2.2)
      rw [← ENNReal.ofReal_mul ha]
      congr 1
      ring
    simp_rw [hprod_eq]
    have hnn : ∀ q ∈ (Finset.univ : Finset (S × A₁ × A₂)),
        0 ≤ ((mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ q.1) *
          (π₁ q.1 q.2.1 * π₂ q.1 q.2.2 * P q.1 q.2.1 q.2.2 p.1) *
          π₁ p.1 p.2.1 * π₂ p.1 p.2.2 := fun q _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hpow_nn q.1)
        (mul_nonneg (mul_nonneg (hπ₁.nonneg q.1 q.2.1) (hπ₂.nonneg q.1 q.2.2))
          (hP.nonneg q.1 q.2.1 q.2.2 p.1)))
        (hπ₁.nonneg p.1 p.2.1)) (hπ₂.nonneg p.1 p.2.2)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    congr 1
    rw [Fintype.sum_prod_type]
    have hsum_s :
        (∑ s' : S, ∑ x : A₁ × A₂,
          (mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ s' *
            (π₁ s' x.1 * π₂ s' x.2 * P s' x.1 x.2 p.1) * π₁ p.1 p.2.1 * π₂ p.1 p.2.2) =
        (∑ s' : S, (mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ s' *
          mgPolicyTransitionMatrix P π₁ π₂ s' p.1) * π₁ p.1 p.2.1 * π₂ p.1 p.2.2 := by
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun s' _ ↦ ?_
      rw [Fintype.sum_prod_type, mgPolicyTransitionMatrix_apply]
      have hsub : ∀ x : A₁, ∀ y : A₂,
          (mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ s' *
            (π₁ s' x * π₂ s' y * P s' x y p.1) * π₁ p.1 p.2.1 * π₂ p.1 p.2.2 =
          ((mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ s' *
            (π₁ s' x * π₂ s' y * P s' x y p.1)) * (π₁ p.1 p.2.1 * π₂ p.1 p.2.2) :=
        fun _ _ ↦ by ring
      simp_rw [hsub, ← sum_mul, ← mul_sum]
      ring
    rw [hsum_s, pow_succ, Matrix.mul_apply]

/-- Expected stage reward at time `t` under `sgGamePathLaw` equals the `t`-step matrix vector
product `((P_{π₁,π₂}^t) *ᵥ r_{π₁,π₂})(s₀)`. -/
theorem integral_sgGamePathLaw_eval (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) :
    (∫ ω, r (ω t).1 (ω t).2.1 (ω t).2.2 ∂(sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀)) =
      (((mgPolicyTransitionMatrix P π₁ π₂ ^ t) *ᵥ mgPolicyCost r π₁ π₂) s₀) := by
  have hmeas : Measurable (fun ω : ℕ → S × A₁ × A₂ ↦ ω t) := measurable_pi_apply t
  have hint : Integrable (fun p : S × A₁ × A₂ ↦ r p.1 p.2.1 p.2.2)
      ((sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀).map (fun ω ↦ ω t)) :=
    Integrable.of_finite
  rw [← integral_map hmeas.aemeasurable hint.aestronglyMeasurable, integral_fintype hint]
  simp only [Measure.real, sgGamePathLaw_map_eval_singleton, smul_eq_mul]
  have hpow_nn : ∀ s', 0 ≤ (mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ s' :=
    (isStochasticMatrix_mgPolicyTransitionMatrix_pow hP hπ₁ hπ₂ t).nonneg s₀
  have htoReal : ∀ p : S × A₁ × A₂,
      (ENNReal.ofReal (((mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ p.1) *
        π₁ p.1 p.2.1 * π₂ p.1 p.2.2)).toReal =
      ((mgPolicyTransitionMatrix P π₁ π₂ ^ t) s₀ p.1) * π₁ p.1 p.2.1 * π₂ p.1 p.2.2 :=
    fun p ↦ ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg (hpow_nn p.1) (hπ₁.nonneg p.1 p.2.1)) (hπ₂.nonneg p.1 p.2.2))
  simp_rw [htoReal, Fintype.sum_prod_type, mulVec, dotProduct, mgPolicyCost_apply]
  refine sum_congr rfl fun s' _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun a₁ _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun a₂ _ ↦ by ring

/-- Trajectory expectation series realization of `\eqref{eq:vi}`:
`sgPolicyValue P r γ π₁ π₂ s₀ = ∑' t : ℕ, γ ^ t * ∫ ω, r (ω t).1 (ω t).2.1 (ω t).2.2 ∂μ`. -/
theorem sgPolicyValue_eq_tsum_integral (P : S → A₁ → A₂ → S → ℝ) (r : S → A₁ → A₂ → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) :
    sgPolicyValue P r γ π₁ π₂ s₀ =
      ∑' t : ℕ, γ ^ t *
        ∫ ω, r (ω t).1 (ω t).2.1 (ω t).2.2 ∂(sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀) := by
  rw [sgPolicyValue_eq_tsum hP r hγ₀ hγ₁ hπ₁ hπ₂ s₀]
  refine tsum_congr fun t ↦ ?_
  rw [integral_sgGamePathLaw_eval]

/-! ### 3. Finite-horizon prefix laws, Bayes action posterior, and EM likelihood -/

private lemma ofReal_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi),
      ENNReal.ofReal_mul (hf a (Finset.mem_cons_self a s))]

/-- Exact finite-horizon cylinder probability formula for `sgGamePathLaw` along any prefix
trajectory `w : Fin (t + 1) → S × A₁ × A₂`. -/
theorem sgGamePathLaw_prefix_singleton (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (w : Fin (t + 1) → S × A₁ × A₂) :
    sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀ {ω | ∀ j : Fin (t + 1), ω j = w j} =
      ENNReal.ofReal
        (sgInitDistVec π₁ π₂ s₀ (w 0) *
          ∏ j : Fin t, sgStepDistVec P π₁ π₂ (w j.castSucc) (w j.succ)) := by
  let proj : (ℕ → S × A₁ × A₂) → (Fin (t + 1) → S × A₁ × A₂) := fun ω j ↦ ω j.1
  have hproj : Measurable proj := by fun_prop
  have hpre : {ω : ℕ → S × A₁ × A₂ | ∀ j : Fin (t + 1), ω j = w j} = proj ⁻¹' {w} := by
    ext ω
    simp [proj, funext_iff]
  rw [hpre, sgGamePathLaw_def, ← Measure.map_apply hproj (measurableSet_singleton w),
    markovChainLaw_map_prefix_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), sgInitPMF_apply]
  simp_rw [sgGameKernel_apply_singleton]
  have hstep_nn : ∀ j ∈ (Finset.univ : Finset (Fin t)),
      0 ≤ sgStepDistVec P π₁ π₂ (w j.castSucc) (w j.succ) := fun j _ ↦
    mul_nonneg (mul_nonneg (hP.nonneg _ _ _ _) (hπ₁.nonneg _ _)) (hπ₂.nonneg _ _)
  have hinit_nn : 0 ≤ sgInitDistVec π₁ π₂ s₀ (w 0) :=
    mul_nonneg (mul_nonneg (sgDiracDist_nonneg _ _) (hπ₁.nonneg _ _)) (hπ₂.nonneg _ _)
  rw [ofReal_prod Finset.univ _ hstep_nn, ENNReal.ofReal_mul hinit_nn]

/-- Event of all paths matching Player 1's observed history `(s_{0:t}, a¹_{0:t-1})` up to time
`t`. -/
def sgPlayer1ObsEvent (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁) :
    Set (ℕ → S × A₁ × A₂) :=
  {ω | (∀ j : Fin (t + 1), (ω j).1 = s_obs j) ∧ (∀ j : Fin t, (ω j.castSucc).2.1 = a₁_obs j)}

omit [Fintype S] [DecidableEq S] [Fintype A₁] [Fintype A₂] [DiscreteMeasurableSpace A₂] in
lemma measurableSet_sgPlayer1ObsEvent (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁) :
    MeasurableSet (sgPlayer1ObsEvent (A₂ := A₂) t s_obs a₁_obs) := by
  have h1 : MeasurableSet {ω : ℕ → S × A₁ × A₂ | ∀ j : Fin (t + 1), (ω j).1 = s_obs j} := by
    rw [show {ω : ℕ → S × A₁ × A₂ | ∀ j : Fin (t + 1), (ω j).1 = s_obs j} =
        ⋂ j : Fin (t + 1), (fun ω ↦ (ω j.1).1) ⁻¹' {s_obs j} by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton _).preimage (measurable_fst.comp (measurable_pi_apply j.1))
  have h2 :
      MeasurableSet {ω : ℕ → S × A₁ × A₂ | ∀ j : Fin t, (ω j.castSucc).2.1 = a₁_obs j} := by
    rw [show {ω : ℕ → S × A₁ × A₂ | ∀ j : Fin t, (ω j.castSucc).2.1 = a₁_obs j} =
        ⋂ j : Fin t, (fun ω ↦ (ω j.castSucc.1).2.1) ⁻¹' {a₁_obs j} by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton _).preimage
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j.castSucc.1)))
  exact h1.inter h2

omit [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A₁] [DiscreteMeasurableSpace A₁]
  [MeasurableSpace A₂] [DiscreteMeasurableSpace A₂] in
private noncomputable def obsJointWeight (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ) (s₀ : S) (t : ℕ)
    (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁) (a₂_obs : Fin t → A₂) : ℝ :=
  sgDiracDist s₀ (s_obs 0) *
    (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
    (∏ j : Fin t, P (s_obs j.castSucc) (a₁_obs j) (a₂_obs j) (s_obs j.succ) *
      π₂ (s_obs j.castSucc) (a₂_obs j))

omit [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A₁] [DiscreteMeasurableSpace A₁]
  [MeasurableSpace A₂] [DiscreteMeasurableSpace A₂] in
private lemma obsJointWeight_nonneg {P : S → A₁ → A₂ → S → ℝ}
    {π₁ : Matrix S A₁ ℝ} {π₂ : Matrix S A₂ ℝ}
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁) (a₂_obs : Fin t → A₂) :
    0 ≤ obsJointWeight P π₁ π₂ s₀ t s_obs a₁_obs a₂_obs :=
  mul_nonneg
    (mul_nonneg (sgDiracDist_nonneg _ _) (Finset.prod_nonneg fun _ _ ↦ hπ₁.nonneg _ _))
    (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (hP.nonneg _ _ _ _) (hπ₂.nonneg _ _))

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A₁] [DiscreteMeasurableSpace A₁]
  [MeasurableSpace A₂] [DiscreteMeasurableSpace A₂] in
private lemma sum_prefix_over_terminal_actions (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁) (a₂_obs : Fin t → A₂) :
    (∑ a₁_last : A₁, ∑ a₂_last : A₂,
      let w : Fin (t + 1) → S × A₁ × A₂ := fun j ↦
        (s_obs j,
          (if hj : j.1 < t then a₁_obs ⟨j.1, hj⟩ else a₁_last),
          (if hj : j.1 < t then a₂_obs ⟨j.1, hj⟩ else a₂_last))
      sgInitDistVec π₁ π₂ s₀ (w 0) *
        ∏ j : Fin t, sgStepDistVec P π₁ π₂ (w j.castSucc) (w j.succ)) =
      obsJointWeight P π₁ π₂ s₀ t s_obs a₁_obs a₂_obs := by
  induction t with
  | zero =>
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.not_lt_zero, ↓reduceDIte, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, sgInitDistVec_apply]
    calc
      ∑ a₁_last : A₁, ∑ a₂_last : A₂, sgDiracDist s₀ (s_obs 0) * π₁ s₀ a₁_last * π₂ s₀ a₂_last
        = ∑ a₁_last : A₁, (sgDiracDist s₀ (s_obs 0) * π₁ s₀ a₁_last) *
            ∑ a₂_last : A₂, π₂ s₀ a₂_last :=
          sum_congr rfl fun a₁_last _ ↦ (mul_sum _ _ _).symm
      _ = sgDiracDist s₀ (s_obs 0) * ((∑ a₁_last : A₁, π₁ s₀ a₁_last) *
            ∑ a₂_last : A₂, π₂ s₀ a₂_last) := by
          rw [← sum_mul, ← mul_sum, mul_assoc]
      _ = sgDiracDist s₀ (s_obs 0) * (1 * 1) := by
          rw [hπ₁.row_sum s₀, hπ₂.row_sum s₀]
      _ = obsJointWeight P π₁ π₂ s₀ 0 s_obs a₁_obs a₂_obs := by
          simp [obsJointWeight]
  | succ t _ =>
    have hfactor : ∀ a₁_last : A₁, ∀ a₂_last : A₂,
        (let w : Fin (t + 2) → S × A₁ × A₂ := fun j ↦
          (s_obs j,
            (if hj : j.1 < t + 1 then a₁_obs ⟨j.1, hj⟩ else a₁_last),
            (if hj : j.1 < t + 1 then a₂_obs ⟨j.1, hj⟩ else a₂_last))
        sgInitDistVec π₁ π₂ s₀ (w 0) *
          ∏ j : Fin (t + 1), sgStepDistVec P π₁ π₂ (w j.castSucc) (w j.succ)) =
        obsJointWeight P π₁ π₂ s₀ (t + 1) s_obs a₁_obs a₂_obs *
          (π₁ (s_obs (Fin.last (t + 1))) a₁_last * π₂ (s_obs (Fin.last (t + 1))) a₂_last) := by
      intro a₁_last a₂_last
      dsimp only
      have h0_lt : (0 : Fin (t + 2)).1 < t + 1 := Nat.zero_lt_succ t
      have hprod_split :
          (∏ j : Fin (t + 1), sgStepDistVec P π₁ π₂
            (s_obs j.castSucc,
              (if hj : j.castSucc.1 < t + 1 then a₁_obs ⟨j.castSucc.1, hj⟩ else a₁_last),
              (if hj : j.castSucc.1 < t + 1 then a₂_obs ⟨j.castSucc.1, hj⟩ else a₂_last))
            (s_obs j.succ,
              (if hj : j.succ.1 < t + 1 then a₁_obs ⟨j.succ.1, hj⟩ else a₁_last),
              (if hj : j.succ.1 < t + 1 then a₂_obs ⟨j.succ.1, hj⟩ else a₂_last))) =
          (∏ j : Fin (t + 1),
            P (s_obs j.castSucc) (a₁_obs j) (a₂_obs j) (s_obs j.succ)) *
          (∏ j : Fin t, π₁ (s_obs j.succ.castSucc) (a₁_obs ⟨j.succ.1, j.succ.2⟩) *
            π₂ (s_obs j.succ.castSucc) (a₂_obs ⟨j.succ.1, j.succ.2⟩)) *
          (π₁ (s_obs (Fin.last (t + 1))) a₁_last * π₂ (s_obs (Fin.last (t + 1))) a₂_last) := by
        have hstep_eq : ∀ j : Fin (t + 1),
            sgStepDistVec P π₁ π₂
              (s_obs j.castSucc,
                (if hj : j.castSucc.1 < t + 1 then a₁_obs ⟨j.castSucc.1, hj⟩ else a₁_last),
                (if hj : j.castSucc.1 < t + 1 then a₂_obs ⟨j.castSucc.1, hj⟩ else a₂_last))
              (s_obs j.succ,
                (if hj : j.succ.1 < t + 1 then a₁_obs ⟨j.succ.1, hj⟩ else a₁_last),
                (if hj : j.succ.1 < t + 1 then a₂_obs ⟨j.succ.1, hj⟩ else a₂_last)) =
            P (s_obs j.castSucc) (a₁_obs j) (a₂_obs j) (s_obs j.succ) *
              (if hj : j.succ.1 < t + 1 then
                π₁ (s_obs j.succ) (a₁_obs ⟨j.succ.1, hj⟩) *
                  π₂ (s_obs j.succ) (a₂_obs ⟨j.succ.1, hj⟩)
              else π₁ (s_obs j.succ) a₁_last * π₂ (s_obs j.succ) a₂_last) := by
          intro j
          have hj_lt : j.castSucc.1 < t + 1 := j.2
          simp only [sgStepDistVec_apply, hj_lt, ↓reduceDIte]
          split_ifs with hjs <;> simp only [mul_assoc] <;> rfl
        have hstep_split :
            (∏ j : Fin (t + 1),
              if hj : j.succ.1 < t + 1 then
                π₁ (s_obs j.succ) (a₁_obs ⟨j.succ.1, hj⟩) *
                  π₂ (s_obs j.succ) (a₂_obs ⟨j.succ.1, hj⟩)
              else π₁ (s_obs j.succ) a₁_last * π₂ (s_obs j.succ) a₂_last) =
            (∏ j : Fin t, π₁ (s_obs j.succ.castSucc) (a₁_obs ⟨j.succ.1, j.succ.2⟩) *
              π₂ (s_obs j.succ.castSucc) (a₂_obs ⟨j.succ.1, j.succ.2⟩)) *
            (π₁ (s_obs (Fin.last (t + 1))) a₁_last * π₂ (s_obs (Fin.last (t + 1))) a₂_last) := by
          rw [Fin.prod_univ_castSucc]
          have hlast_eq : (Fin.last t).succ = Fin.last (t + 1) := Fin.succ_last t
          simp only [hlast_eq, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hcast_lt : j.castSucc.succ.1 < t + 1 := by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega
          simp only [hcast_lt, ↓reduceDIte]
          rfl
        rw [Finset.prod_congr rfl (fun j _ ↦ hstep_eq j), Finset.prod_mul_distrib,
          hstep_split, mul_assoc]
      have h0_eq : sgInitDistVec π₁ π₂ s₀
          (s_obs 0,
            (if hj : (0 : Fin (t + 2)).1 < t + 1 then a₁_obs ⟨(0 : Fin (t + 2)).1, hj⟩
              else a₁_last),
            (if hj : (0 : Fin (t + 2)).1 < t + 1 then a₂_obs ⟨(0 : Fin (t + 2)).1, hj⟩
              else a₂_last)) =
          sgDiracDist s₀ (s_obs 0) * π₁ s₀ (a₁_obs 0) * π₂ s₀ (a₂_obs 0) := by
        simp only [sgInitDistVec_apply, h0_lt, ↓reduceDIte]
        rfl
      rw [h0_eq, hprod_split]
      have hpi₁_split :
          (∏ j : Fin (t + 1), π₁ (s_obs j.castSucc) (a₁_obs j)) =
          π₁ (s_obs 0) (a₁_obs 0) *
            ∏ j : Fin t, π₁ (s_obs j.succ.castSucc) (a₁_obs ⟨j.succ.1, j.succ.2⟩) := by
        rw [Fin.prod_univ_succ]
        rfl
      have hpi₂_split :
          (∏ j : Fin (t + 1), π₂ (s_obs j.castSucc) (a₂_obs j)) =
          π₂ (s_obs 0) (a₂_obs 0) *
            ∏ j : Fin t, π₂ (s_obs j.succ.castSucc) (a₂_obs ⟨j.succ.1, j.succ.2⟩) := by
        rw [Fin.prod_univ_succ]
        rfl
      by_cases hs : s_obs 0 = s₀
      · rw [obsJointWeight, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          hpi₁_split, hpi₂_split, hs]
        ring
      · simp only [sgDiracDist_ne hs, zero_mul, obsJointWeight]
    simp_rw [hfactor]
    calc
      (∑ a₁_last : A₁, ∑ a₂_last : A₂,
          obsJointWeight P π₁ π₂ s₀ (t + 1) s_obs a₁_obs a₂_obs *
            (π₁ (s_obs (Fin.last (t + 1))) a₁_last * π₂ (s_obs (Fin.last (t + 1))) a₂_last))
        = obsJointWeight P π₁ π₂ s₀ (t + 1) s_obs a₁_obs a₂_obs *
            ∑ a₁_last : A₁, π₁ (s_obs (Fin.last (t + 1))) a₁_last *
              ∑ a₂_last : A₂, π₂ (s_obs (Fin.last (t + 1))) a₂_last := by
          simp only [← mul_sum]
      _ = obsJointWeight P π₁ π₂ s₀ (t + 1) s_obs a₁_obs a₂_obs := by
          simp only [hπ₂.row_sum, mul_one, hπ₁.row_sum]

/-- Joint probability of Player 1's observed history `(s_{0:t}, a¹_{0:t-1})` and Player 2's
action trajectory `a²_{0:t-1}` under `sgGamePathLaw`. -/
theorem sgGamePathLaw_player1ObsEvent_inter_actions (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁) (a₂_obs : Fin t → A₂) :
    sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀
        (sgPlayer1ObsEvent t s_obs a₁_obs ∩ {ω | ∀ j : Fin t, (ω j.castSucc).2.2 = a₂_obs j}) =
      ENNReal.ofReal
        (sgDiracDist s₀ (s_obs 0) *
          (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
          (∏ j : Fin t, P (s_obs j.castSucc) (a₁_obs j) (a₂_obs j) (s_obs j.succ) *
            π₂ (s_obs j.castSucc) (a₂_obs j))) := by
  let w : A₁ × A₂ → (Fin (t + 1) → S × A₁ × A₂) := fun p j ↦
    (s_obs j,
      (if hj : j.1 < t then a₁_obs ⟨j.1, hj⟩ else p.1),
      (if hj : j.1 < t then a₂_obs ⟨j.1, hj⟩ else p.2))
  let cyl : A₁ × A₂ → Set (ℕ → S × A₁ × A₂) := fun p ↦ {ω | ∀ j : Fin (t + 1), ω j = w p j}
  have hpart :
      sgPlayer1ObsEvent t s_obs a₁_obs ∩ {ω | ∀ j : Fin t, (ω j.castSucc).2.2 = a₂_obs j} =
        ⋃ p : A₁ × A₂, cyl p := by
    ext ω
    constructor
    · rintro ⟨⟨hs, ha₁⟩, ha₂⟩
      refine Set.mem_iUnion.mpr ⟨((ω t).2.1, (ω t).2.2), fun j ↦ ?_⟩
      apply Prod.ext
      · exact hs j
      apply Prod.ext
      · dsimp [w]
        split_ifs with hj
        · exact ha₁ ⟨j.1, hj⟩
        · have hj_eq : j.1 = t := by omega
          have hjt : j = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hj_eq
          subst hjt; rfl
      · dsimp [w]
        split_ifs with hj
        · exact ha₂ ⟨j.1, hj⟩
        · have hj_eq : j.1 = t := by omega
          have hjt : j = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hj_eq
          subst hjt; rfl
    · intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨p, hp⟩
      refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_⟩
      · exact congrArg Prod.fst (hp j)
      · have h2 := congrArg (fun x ↦ x.2.1) (hp j.castSucc)
        simp only [w, Fin.val_castSucc, j.2, ↓reduceDIte] at h2
        exact h2
      · have h3 := congrArg (fun x ↦ x.2.2) (hp j.castSucc)
        simp only [w, Fin.val_castSucc, j.2, ↓reduceDIte] at h3
        exact h3
  have hdisj : Pairwise (Function.onFun Disjoint cyl) := by
    intro p q hpq
    change Disjoint (cyl p) (cyl q)
    rw [Set.disjoint_left]
    intro ω hωp hωq
    apply hpq
    have hp_t := hωp (Fin.last t)
    have hq_t := hωq (Fin.last t)
    have h1 := congrArg (fun x ↦ x.2.1) (hp_t.symm.trans hq_t)
    have h2 := congrArg (fun x ↦ x.2.2) (hp_t.symm.trans hq_t)
    simp only [w, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at h1 h2
    exact Prod.ext h1 h2
  have hmeas_cyl : ∀ p : A₁ × A₂, MeasurableSet (cyl p) := fun p ↦ by
    rw [show cyl p = ⋂ j : Fin (t + 1), (fun ω ↦ ω j.1) ⁻¹' {w p j} by ext ω; simp [cyl]]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply j.1)
  rw [hpart, measure_iUnion hdisj hmeas_cyl, tsum_fintype]
  have hcyl_val : ∀ p : A₁ × A₂,
      sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀ (cyl p) =
        ENNReal.ofReal (sgInitDistVec π₁ π₂ s₀ (w p 0) *
          ∏ j : Fin t, sgStepDistVec P π₁ π₂ (w p j.castSucc) (w p j.succ)) :=
    fun p ↦ sgGamePathLaw_prefix_singleton P π₁ π₂ hP hπ₁ hπ₂ s₀ t (w p)
  simp_rw [hcyl_val]
  have hnn : ∀ p ∈ (Finset.univ : Finset (A₁ × A₂)),
      0 ≤ sgInitDistVec π₁ π₂ s₀ (w p 0) *
        ∏ j : Fin t, sgStepDistVec P π₁ π₂ (w p j.castSucc) (w p j.succ) := fun p _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (sgDiracDist_nonneg _ _) (hπ₁.nonneg _ _))
      (hπ₂.nonneg _ _))
      (Finset.prod_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hP.nonneg _ _ _ _)
        (hπ₁.nonneg _ _)) (hπ₂.nonneg _ _))
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  rw [Fintype.sum_prod_type]
  exact sum_prefix_over_terminal_actions P π₁ π₂ hπ₁ hπ₂ s₀ t s_obs a₁_obs a₂_obs

/-- Marginal probability of Player 1's observed history `(s_{0:t}, a¹_{0:t-1})` under
`sgGamePathLaw`. -/
theorem sgGamePathLaw_player1ObsEvent (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁) :
    sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀ (sgPlayer1ObsEvent t s_obs a₁_obs) =
      ENNReal.ofReal
        (sgDiracDist s₀ (s_obs 0) *
          (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
          (∏ j : Fin t, ∑ a₂ : A₂,
            P (s_obs j.castSucc) (a₁_obs j) a₂ (s_obs j.succ) * π₂ (s_obs j.castSucc) a₂)) := by
  let slice : (Fin t → A₂) → Set (ℕ → S × A₁ × A₂) := fun a₂_obs ↦
    sgPlayer1ObsEvent t s_obs a₁_obs ∩ {ω | ∀ j : Fin t, (ω j.castSucc).2.2 = a₂_obs j}
  have hpart : sgPlayer1ObsEvent t s_obs a₁_obs = ⋃ a₂_obs : Fin t → A₂, slice a₂_obs := by
    ext ω
    constructor
    · intro hω
      exact Set.mem_iUnion.mpr ⟨fun j ↦ (ω j.castSucc).2.2, hω, fun _ ↦ rfl⟩
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨_, h, _⟩
      exact h
  have hdisj : Pairwise (Function.onFun Disjoint slice) := by
    intro u v huv
    change Disjoint (slice u) (slice v)
    rw [Set.disjoint_left]
    intro ω hωu hωv
    apply huv
    ext j
    exact (hωu.2 j).symm.trans (hωv.2 j)
  have hmeas : ∀ a₂_obs : Fin t → A₂, MeasurableSet (slice a₂_obs) := fun a₂_obs ↦ by
    refine (measurableSet_sgPlayer1ObsEvent t s_obs a₁_obs).inter ?_
    rw [show {ω : ℕ → S × A₁ × A₂ | ∀ j : Fin t, (ω j.castSucc).2.2 = a₂_obs j} =
        ⋂ j : Fin t, (fun ω ↦ (ω j.castSucc.1).2.2) ⁻¹' {a₂_obs j} by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton _).preimage
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j.castSucc.1)))
  rw [hpart, measure_iUnion hdisj hmeas, tsum_fintype]
  have hslice : ∀ a₂_obs : Fin t → A₂,
      sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀ (slice a₂_obs) =
        ENNReal.ofReal (obsJointWeight P π₁ π₂ s₀ t s_obs a₁_obs a₂_obs) :=
    fun a₂_obs ↦ sgGamePathLaw_player1ObsEvent_inter_actions
      P π₁ π₂ hP hπ₁ hπ₂ s₀ t s_obs a₁_obs a₂_obs
  simp_rw [hslice]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a₂_obs _ ↦
    obsJointWeight_nonneg hP hπ₁ hπ₂ s₀ t s_obs a₁_obs a₂_obs]
  congr 1
  simp only [obsJointWeight, ← mul_sum]
  congr 1
  exact (Fintype.prod_sum (fun j a₂ ↦
    P (s_obs j.castSucc) (a₁_obs j) a₂ (s_obs j.succ) * π₂ (s_obs j.castSucc) a₂)).symm

/-- Exact Bayes posterior probability formula (`main.tex` line 327): conditioning the Markov game
path law on Player 1's observed history `(s_{0:t}, a¹_{0:t-1})` yields
$$\mathbb{P}(a_k^2 = a \mid \mathcal{F}_t^1 \vee \pi^2) =
\frac{p(s_{k+1} \mid s_k, a_k^1, a)\, \pi^2(s_k, a)}
{\sum_{a' \in A^2} p(s_{k+1} \mid s_k, a_k^1, a')\, \pi^2(s_k, a')}.$$ -/
theorem sgCondProb_action_eq_bayes (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁)
    (hobs : 0 < sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀ (sgPlayer1ObsEvent t s_obs a₁_obs))
    (k : Fin t) (a : A₂) :
    let μ := sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀
    let E := sgPlayer1ObsEvent t s_obs a₁_obs
    (μ[{ω | (ω k.castSucc).2.2 = a} | E]).toReal =
      (P (s_obs k.castSucc) (a₁_obs k) a (s_obs k.succ) * π₂ (s_obs k.castSucc) a) /
        ∑ a' : A₂,
          P (s_obs k.castSucc) (a₁_obs k) a' (s_obs k.succ) * π₂ (s_obs k.castSucc) a' := by
  classical
  intro μ E
  have hE_meas : MeasurableSet E := measurableSet_sgPlayer1ObsEvent t s_obs a₁_obs
  rw [cond_apply hE_meas]
  let slice : (Fin t → A₂) → Set (ℕ → S × A₁ × A₂) := fun a₂_obs ↦
    E ∩ {ω | ∀ j : Fin t, (ω j.castSucc).2.2 = a₂_obs j}
  let F : Finset (Fin t → A₂) := Finset.univ.filter fun u : Fin t → A₂ ↦ u k = a
  have hpart : E ∩ {ω | (ω k.castSucc).2.2 = a} = ⋃ a₂_obs ∈ F, slice a₂_obs := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, F,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨hωE, hωk⟩
      exact ⟨fun j ↦ (ω j.castSucc).2.2, hωk, hωE, fun _ ↦ rfl⟩
    · rintro ⟨u, huk, hωE, hωu⟩
      exact ⟨hωE, (hωu k).trans huk⟩
  have hdisj : (F : Set (Fin t → A₂)).PairwiseDisjoint slice := by
    intro u _ v _ huv
    change Disjoint (slice u) (slice v)
    rw [Set.disjoint_left]
    intro ω hωu hωv
    apply huv
    ext j
    exact (hωu.2 j).symm.trans (hωv.2 j)
  have hmeas_slice : ∀ u : Fin t → A₂, MeasurableSet (slice u) := fun u ↦ by
    refine hE_meas.inter ?_
    rw [show {ω : ℕ → S × A₁ × A₂ | ∀ j : Fin t, (ω j.castSucc).2.2 = u j} =
        ⋂ j : Fin t, (fun ω ↦ (ω j.castSucc.1).2.2) ⁻¹' {u j} by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton _).preimage
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j.castSucc.1)))
  have hnum_eq :
      μ (E ∩ {ω | (ω k.castSucc).2.2 = a}) =
        ∑ u ∈ F, ENNReal.ofReal (obsJointWeight P π₁ π₂ s₀ t s_obs a₁_obs u) := by
    rw [hpart, measure_biUnion_finset hdisj (fun u _ ↦ hmeas_slice u)]
    refine sum_congr rfl fun u _ ↦ ?_
    exact sgGamePathLaw_player1ObsEvent_inter_actions
      P π₁ π₂ hP hπ₁ hπ₂ s₀ t s_obs a₁_obs u
  have hden_eq :
      μ E = ENNReal.ofReal
        (sgDiracDist s₀ (s_obs 0) *
          (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
          (∏ j : Fin t, ∑ a' : A₂,
            P (s_obs j.castSucc) (a₁_obs j) a' (s_obs j.succ) * π₂ (s_obs j.castSucc) a')) :=
    sgGamePathLaw_player1ObsEvent P π₁ π₂ hP hπ₁ hπ₂ s₀ t s_obs a₁_obs
  have hden_pos :
      0 < sgDiracDist s₀ (s_obs 0) *
        (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
        (∏ j : Fin t, ∑ a' : A₂,
          P (s_obs j.castSucc) (a₁_obs j) a' (s_obs j.succ) * π₂ (s_obs j.castSucc) a') := by
    rw [hden_eq, ENNReal.ofReal_pos] at hobs
    exact hobs
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, hnum_eq,
    ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦
      obsJointWeight_nonneg hP hπ₁ hπ₂ s₀ t s_obs a₁_obs u,
    hden_eq, ENNReal.toReal_ofReal (sum_nonneg fun u _ ↦
      obsJointWeight_nonneg hP hπ₁ hπ₂ s₀ t s_obs a₁_obs u),
    ENNReal.toReal_ofReal hden_pos.le, inv_mul_eq_div]
  let w : Fin t → A₂ → ℝ := fun j a' ↦
    P (s_obs j.castSucc) (a₁_obs j) a' (s_obs j.succ) * π₂ (s_obs j.castSucc) a'
  have hnum_prod :
      (∑ u ∈ F, obsJointWeight P π₁ π₂ s₀ t s_obs a₁_obs u) =
      sgDiracDist s₀ (s_obs 0) *
        (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
        (w k a * ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a') := by
    simp only [obsJointWeight, ← mul_sum]
    congr 1
    let g : Fin t → A₂ → ℝ := fun j a' ↦ if j = k then (if a' = a then w k a else 0) else w j a'
    have hsum_g :
        (∑ u : Fin t → A₂, ∏ j : Fin t, g j (u j)) =
          w k a * ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a' := by
      rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · simp [g]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [g, hjk]
    rw [← hsum_g]
    dsimp only [F]
    rw [Finset.sum_filter]
    refine sum_congr rfl fun u _ ↦ ?_
    split_ifs with hu
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [g, hu, w]
      · simp [g, hjk, w]
    · have hk0 : g k (u k) = 0 := by simp [g, hu]
      exact (Finset.prod_eq_zero (Finset.mem_univ k) hk0).symm
  have hden_prod :
      (∏ j : Fin t, ∑ a' : A₂, w j a') =
        (∑ a' : A₂, w k a') * ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a' :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ a' : A₂, w j a') (Finset.mem_univ k)).symm
  rw [hnum_prod]
  have hfac_ne :
      sgDiracDist s₀ (s_obs 0) * (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hden_pos
    exact lt_irrefl _ hden_pos
  have hprod_ne : (∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a') ≠ 0 := by
    intro hz
    have h0 : sgDiracDist s₀ (s_obs 0) * (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
        ((∑ a' : A₂, w k a') * ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a') = 0 := by
      rw [hz, mul_zero, mul_zero]
    rw [← hden_prod] at h0
    change _ = 0 at h0
    linarith [hden_pos]
  rw [show (sgDiracDist s₀ (s_obs 0) * (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
      (∏ j : Fin t, ∑ a' : A₂, w j a')) =
      sgDiracDist s₀ (s_obs 0) * (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
      ((∑ a' : A₂, w k a') * ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a') by
    rw [← hden_prod]]
  have hnum_re :
      sgDiracDist s₀ (s_obs 0) * (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
          (w k a * ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a') =
        w k a * ((sgDiracDist s₀ (s_obs 0) * (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j))) *
          ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a') := by
    ring
  have hden_re :
      sgDiracDist s₀ (s_obs 0) * (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j)) *
          ((∑ a' : A₂, w k a') * ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a') =
        (∑ a' : A₂, w k a') *
          ((sgDiracDist s₀ (s_obs 0) * (∏ j : Fin t, π₁ (s_obs j.castSucc) (a₁_obs j))) *
            ∏ j ∈ Finset.univ.erase k, ∑ a' : A₂, w j a') := by
    ring
  rw [hnum_re, hden_re, mul_div_mul_right _ _ (mul_ne_zero hfac_ne hprod_ne)]

/-- Conditional expectation identity (`main.tex` line 345) under the conditional probability
measure `μ[|sgPlayer1ObsEvent t s_obs a₁_obs]`. -/
theorem sgCondIntegral_completeLogLik_eq (P : S → A₁ → A₂ → S → ℝ)
    (π₁ : Matrix S A₁ ℝ) (π₂ π₂' : Matrix S A₂ ℝ)
    (hP : IsMarkovGameKernel P) (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (s₀ : S) (t : ℕ) (s_obs : Fin (t + 1) → S) (a₁_obs : Fin t → A₁) :
    let μ := sgGamePathLaw P π₁ π₂ hP hπ₁ hπ₂ s₀
    let E := sgPlayer1ObsEvent t s_obs a₁_obs
    (∫ ω, (∑ k : Fin t,
      (Real.log (P (s_obs k.castSucc) (a₁_obs k) (ω k.castSucc).2.2 (s_obs k.succ)) +
        Real.log (π₂' (s_obs k.castSucc) (ω k.castSucc).2.2))) ∂(μ[|E])) =
      ∑ k : Fin t, ∑ a : A₂,
        (Real.log (P (s_obs k.castSucc) (a₁_obs k) a (s_obs k.succ)) +
          Real.log (π₂' (s_obs k.castSucc) a)) *
        (μ[{ω | (ω k.castSucc).2.2 = a} | E]).toReal := by
  intro μ E
  let f : Fin t → (ℕ → S × A₁ × A₂) → ℝ := fun k ω ↦
    Real.log (P (s_obs k.castSucc) (a₁_obs k) (ω k.castSucc).2.2 (s_obs k.succ)) +
      Real.log (π₂' (s_obs k.castSucc) (ω k.castSucc).2.2)
  have hfin : IsFiniteMeasure (μ[|E]) := inferInstance
  have hmeas_f : ∀ k : Fin t,
      Measurable (fun a : A₂ ↦
        Real.log (P (s_obs k.castSucc) (a₁_obs k) a (s_obs k.succ)) +
          Real.log (π₂' (s_obs k.castSucc) a)) :=
    fun _ ↦ Measurable.of_discrete
  have hint_k : ∀ k : Fin t, Integrable (f k) (μ[|E]) := fun k ↦ by
    have h_m : Measurable (fun ω : ℕ → S × A₁ × A₂ ↦ (ω k.castSucc.1).2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k.castSucc.1))
    have hcomp : Integrable
        ((fun a : A₂ ↦ Real.log (P (s_obs k.castSucc) (a₁_obs k) a (s_obs k.succ)) +
          Real.log (π₂' (s_obs k.castSucc) a)) ∘
          (fun ω : ℕ → S × A₁ × A₂ ↦ (ω k.castSucc.1).2.2)) (μ[|E]) := by
      rw [← integrable_map_measure (hmeas_f k).aestronglyMeasurable h_m.aemeasurable]
      exact Integrable.of_finite
    exact hcomp
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hint_k k)]
  refine sum_congr rfl fun k _ ↦ ?_
  have h_m : Measurable (fun ω : ℕ → S × A₁ × A₂ ↦ (ω k.castSucc.1).2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k.castSucc.1))
  let g : A₂ → ℝ := fun a ↦
    Real.log (P (s_obs k.castSucc) (a₁_obs k) a (s_obs k.succ)) +
      Real.log (π₂' (s_obs k.castSucc) a)
  have hint_g : Integrable g ((μ[|E]).map (fun ω ↦ (ω k.castSucc.1).2.2)) :=
    Integrable.of_finite
  change (∫ ω, g ((ω k.castSucc.1).2.2) ∂(μ[|E])) = _
  rw [← integral_map h_m.aemeasurable hint_g.aestronglyMeasurable, integral_fintype hint_g]
  refine sum_congr rfl fun a _ ↦ ?_
  have hpre : (fun ω : ℕ → S × A₁ × A₂ ↦ (ω k.castSucc.1).2.2) ⁻¹' {a} =
      {ω | (ω k.castSucc).2.2 = a} := by ext ω; rfl
  rw [Measure.real, Measure.map_apply h_m (measurableSet_singleton a), hpre, smul_eq_mul, mul_comm]

end PathMeasure

/-! ### 4. Partial-information learning stochastic process predicate -/

/-- Prefix trajectory history `(s_{0:t}, a¹_{0:t-1}, a²_{0:t-1})` observed up to the state `s_t` at
time `t`. -/
def sgHistPrefix {Ω : Type*} (s_traj : ℕ → Ω → S) (a₁_traj : ℕ → Ω → A₁)
    (a₂_traj : ℕ → Ω → A₂) (t : ℕ) (ω : Ω) :
    (Fin (t + 1) → S) × (Fin t → A₁) × (Fin t → A₂) :=
  (fun i : Fin (t + 1) ↦ s_traj i ω, fun i : Fin t ↦ a₁_traj i ω, fun i : Fin t ↦ a₂_traj i ω)

@[simp]
lemma sgHistPrefix_apply {Ω : Type*} (s_traj : ℕ → Ω → S) (a₁_traj : ℕ → Ω → A₁)
    (a₂_traj : ℕ → Ω → A₂) (t : ℕ) (ω : Ω) :
    sgHistPrefix s_traj a₁_traj a₂_traj t ω =
      (fun i : Fin (t + 1) ↦ s_traj i ω, fun i : Fin t ↦ a₁_traj i ω,
        fun i : Fin t ↦ a₂_traj i ω) := by
  rw [sgHistPrefix]

/-- Standing probabilistic realization of the partial-information $Q$-learning algorithm
(`\eqref{eq:marginal_Qi_stoch_iteration}`, `\eqref{eq:alpha_i}`, lines 114–121, 287–303) for a
two-player discounted stochastic game `G` on a probability space `(Ω, mΩ, μ)`:
* `G` has Markov game kernel `G.P` and discount factors `γ₁, γ₂ ∈ (0, 1)`;
* `c_t ∈ (0, 1)` satisfies `∑_{t=0}^\infty c_t^2 < ∞`, and the induced state-action step sizes
  `α_t^i(s, a) = sgStepSize c s_traj a_i_traj t s a` satisfy `∑_{t=0}^\infty α_t^i(s, a) = ∞`
  almost surely for every `(s, a)`;
* policies `π_t^i` are adapted to the prefix history up to `s_t` and belong to
  `sgTableOptimalMixedStrategies (Q_t^i)` at every `(t, ω)`;
* at every step `t`, conditional on the history up to `s_t`, `(a_t^1, a_t^2)` are independent
  draws from `π_t^1(s_t, ·)` and `π_t^2(s_t, ·)`, and `s_{t+1}` is drawn from
  `G.P(s_t, a_t^1, a_t^2, ·)`. -/
def IsPartialInfoGameProcess {Ω : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (μ : Measure Ω)
    (s_traj : ℕ → Ω → S) (a₁_traj : ℕ → Ω → A₁) (a₂_traj : ℕ → Ω → A₂)
    (π₁_seq : ℕ → Ω → Matrix S A₁ ℝ) (π₂_seq : ℕ → Ω → Matrix S A₂ ℝ)
    (c : ℕ → ℝ) (Q₁_0 : S → A₁ → ℝ) (Q₂_0 : S → A₂ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  IsMarkovGameKernel G.P ∧
  0 < G.γ₁ ∧ G.γ₁ < 1 ∧ 0 < G.γ₂ ∧ G.γ₂ < 1 ∧
  (∀ t, 0 < c t ∧ c t < 1) ∧
  Summable (fun t ↦ c t ^ 2) ∧
  (∀ t s, MeasurableSet {ω | s_traj t ω = s}) ∧
  (∀ t a₁, MeasurableSet {ω | a₁_traj t ω = a₁}) ∧
  (∀ t a₂, MeasurableSet {ω | a₂_traj t ω = a₂}) ∧
  (∀ t ω,
    let Q₁ := sgPartialInfoQSeq G.r₁ G.γ₁
      (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) u)
      (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) (fun u ↦ π₁_seq u ω) Q₁_0
    let Q₂ := sgPartialInfoQSeq G.swap.r₁ G.γ₂
      (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) u)
      (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) (fun u ↦ π₂_seq u ω) Q₂_0
    π₁_seq t ω ∈ sgTableOptimalMixedStrategies (Q₁ t) ∧
    π₂_seq t ω ∈ sgTableOptimalMixedStrategies (Q₂ t)) ∧
  (∀ᵐ ω ∂μ,
    (∀ s a₁, ¬ Summable (fun t ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) t s a₁)) ∧
    (∀ s a₂, ¬ Summable (fun t ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) t s a₂))) ∧
  (∀ t ω₁ ω₂,
    sgHistPrefix s_traj a₁_traj a₂_traj t ω₁ = sgHistPrefix s_traj a₁_traj a₂_traj t ω₂ →
    π₁_seq t ω₁ = π₁_seq t ω₂ ∧ π₂_seq t ω₁ = π₂_seq t ω₂) ∧
  (∀ t ω₀ a₁ a₂,
    let E := {ω | sgHistPrefix s_traj a₁_traj a₂_traj t ω =
      sgHistPrefix s_traj a₁_traj a₂_traj t ω₀}
    μ (E ∩ {ω | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂}) =
      μ E * ENNReal.ofReal (π₁_seq t ω₀ (s_traj t ω₀) a₁ * π₂_seq t ω₀ (s_traj t ω₀) a₂)) ∧
  (∀ t ω₀ a₁ a₂ s',
    let E := {ω | sgHistPrefix s_traj a₁_traj a₂_traj t ω =
      sgHistPrefix s_traj a₁_traj a₂_traj t ω₀}
    μ (E ∩ {ω | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂ ∧ s_traj (t + 1) ω = s'}) =
      μ (E ∩ {ω | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂}) *
        ENNReal.ofReal (G.P (s_traj t ω₀) a₁ a₂ s'))

lemma isPartialInfoGameProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    (G : TwoPlayerStochasticGame S A₁ A₂) (μ : Measure Ω)
    (s_traj : ℕ → Ω → S) (a₁_traj : ℕ → Ω → A₁) (a₂_traj : ℕ → Ω → A₂)
    (π₁_seq : ℕ → Ω → Matrix S A₁ ℝ) (π₂_seq : ℕ → Ω → Matrix S A₂ ℝ)
    (c : ℕ → ℝ) (Q₁_0 : S → A₁ → ℝ) (Q₂_0 : S → A₂ → ℝ) :
    IsPartialInfoGameProcess G μ s_traj a₁_traj a₂_traj π₁_seq π₂_seq c Q₁_0 Q₂_0 ↔
      IsProbabilityMeasure μ ∧
      IsMarkovGameKernel G.P ∧
      0 < G.γ₁ ∧ G.γ₁ < 1 ∧ 0 < G.γ₂ ∧ G.γ₂ < 1 ∧
      (∀ t, 0 < c t ∧ c t < 1) ∧
      Summable (fun t ↦ c t ^ 2) ∧
      (∀ t s, MeasurableSet {ω | s_traj t ω = s}) ∧
      (∀ t a₁, MeasurableSet {ω | a₁_traj t ω = a₁}) ∧
      (∀ t a₂, MeasurableSet {ω | a₂_traj t ω = a₂}) ∧
      (∀ t ω,
        let Q₁ := sgPartialInfoQSeq G.r₁ G.γ₁
          (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) u)
          (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) (fun u ↦ π₁_seq u ω) Q₁_0
        let Q₂ := sgPartialInfoQSeq G.swap.r₁ G.γ₂
          (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) u)
          (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) (fun u ↦ π₂_seq u ω) Q₂_0
        π₁_seq t ω ∈ sgTableOptimalMixedStrategies (Q₁ t) ∧
        π₂_seq t ω ∈ sgTableOptimalMixedStrategies (Q₂ t)) ∧
      (∀ᵐ ω ∂μ,
        (∀ s a₁, ¬ Summable
          (fun t ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) t s a₁)) ∧
        (∀ s a₂, ¬ Summable
          (fun t ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) t s a₂))) ∧
      (∀ t ω₁ ω₂,
        sgHistPrefix s_traj a₁_traj a₂_traj t ω₁ = sgHistPrefix s_traj a₁_traj a₂_traj t ω₂ →
        π₁_seq t ω₁ = π₁_seq t ω₂ ∧ π₂_seq t ω₁ = π₂_seq t ω₂) ∧
      (∀ t ω₀ a₁ a₂,
        let E := {ω | sgHistPrefix s_traj a₁_traj a₂_traj t ω =
          sgHistPrefix s_traj a₁_traj a₂_traj t ω₀}
        μ (E ∩ {ω | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂}) =
          μ E * ENNReal.ofReal (π₁_seq t ω₀ (s_traj t ω₀) a₁ * π₂_seq t ω₀ (s_traj t ω₀) a₂)) ∧
      (∀ t ω₀ a₁ a₂ s',
        let E := {ω | sgHistPrefix s_traj a₁_traj a₂_traj t ω =
          sgHistPrefix s_traj a₁_traj a₂_traj t ω₀}
        μ (E ∩ {ω | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂ ∧ s_traj (t + 1) ω = s'}) =
          μ (E ∩ {ω | a₁_traj t ω = a₁ ∧ a₂_traj t ω = a₂}) *
            ENNReal.ofReal (G.P (s_traj t ω₀) a₁ a₂ s')) := by
  rw [IsPartialInfoGameProcess]

end Papers.arxiv_2302_10830
