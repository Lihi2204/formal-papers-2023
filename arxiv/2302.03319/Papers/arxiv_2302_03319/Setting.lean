module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v4), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Problem Setting, Expert Competence, and Informed Thompson Sampling

Formalizes Section 2 (`setting.tex`) and Section 3 (`algorithm.tex`) of Botao Hao, Rahul Jain,
Tor Lattimore, Benjamin Van Roy, and Zheng Wen, *"Leveraging Demonstrations to Improve Online
Learning: Quality Matters"* (`arXiv:2302.03319v4`), together with the information-ratio and
Kullback--Leibler variational inequalities used in Section 4.1 (`theory.tex`).

## Main declarations

- `Papers.«arxiv-2302.03319».bayesianRegret`: Bayesian regret $\mathfrak{BR}_T(\pi)$ of a bandit
  policy over horizon $T$.
- `Papers.«arxiv-2302.03319».softmaxExpertProb`: softmax expert demonstration policy
  $\phi_{\beta,\lambda}(\bar{A}_n = a \mid \vartheta)$ parameterized by deliberateness $\beta$ and
  knowledgeability $\lambda$.
- `Papers.«arxiv-2302.03319».softmaxExpertProb_realizes_pos_simplex`: Remark 1 of `setting.tex`,
  showing that for standard basis actions in a $K$-armed bandit, softmax policies realize every
  strictly positive probability distribution on the simplex.
- `Papers.«arxiv-2302.03319».epsGreedyExpertProb`: $\epsilon$-greedy expert policy of Remark 2
  (`remark_epsilon_greedy` in `setting.tex`) corresponding to $\lambda = \infty$.
- `Papers.«arxiv-2302.03319».itsJointPosteriorWeight`: unnormalized Bayes posterior weight
  (Eq. `eqn:posterior_update` in `algorithm.tex`) combining initial prior, action likelihood, and
  Gaussian reward likelihood.
- `Papers.«arxiv-2302.03319».subset_cauchy_schwarz_info_ratio_bound`: subset Cauchy--Schwarz
  information-ratio inequality (`eqn:standard_bound` in `theory.tex` and Appendix A) bounding the
  squared expected regret on $S \subseteq \mathcal{A}$ by $|S|$ times the conditional mutual
  information.

## Source correspondence

- `setting.tex` (Section 2, Eq. `eq:softmaxactions`, Remarks 1 and `remark_epsilon_greedy`).
- `algorithm.tex` (Section 3, Eq. `eqn:posterior_update`, Remark 1).
- `theory.tex` (Section 4.1, Eq. `eqn:standard_bound`) and `appendix.tex` (Section A).

## Formalization notes

None in this module; see `Papers/arxiv-2302.03319/README.md` (`## Formalization Notes`) for
discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

section LinearBandit

variable {Ω A : Type*} {d : ℕ}

/-- Inner-product expected reward $\langle a, \theta \rangle$ of action $a$ under parameter
$\theta \in \mathbb{R}^d$. -/
@[expose] noncomputable def actionMeanReward (armVec : A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  inner ℝ (armVec a) θ

lemma actionMeanReward_def (armVec : A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (a : A) :
    actionMeanReward armVec θ a = inner ℝ (armVec a) θ := rfl

/-- Standard basis action embedding $e_i \in \mathbb{R}^K$ for a $K$-armed multi-armed bandit
(`setting.tex`, Remark 1, and Section 4.3). -/
@[expose] noncomputable def stdBasisArm (K : ℕ) (i : Fin K) : EuclideanSpace ℝ (Fin K) :=
  EuclideanSpace.single i 1

lemma stdBasisArm_def (K : ℕ) (i : Fin K) :
    stdBasisArm K i = EuclideanSpace.single i 1 := rfl

@[simp]
lemma actionMeanReward_stdBasisArm {K : ℕ} (θ : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    actionMeanReward (stdBasisArm K) θ i = θ.ofLp i := by
  simp [actionMeanReward_def, stdBasisArm_def, EuclideanSpace.inner_single_left]

/-- Predicate asserting that $A^*(\omega) \in \mathcal{A}$ is an optimal action maximizing
$\langle a, \theta(\omega) \rangle$ pointwise (`setting.tex`, Section 2). -/
@[expose] def IsOptimalArm (armVec : A → EuclideanSpace ℝ (Fin d))
    (θ : Ω → EuclideanSpace ℝ (Fin d)) (optimalArm : Ω → A) : Prop :=
  ∀ ω a, actionMeanReward armVec (θ ω) a ≤ actionMeanReward armVec (θ ω) (optimalArm ω)

lemma isOptimalArm_iff (armVec : A → EuclideanSpace ℝ (Fin d))
    (θ : Ω → EuclideanSpace ℝ (Fin d)) (optimalArm : Ω → A) :
    IsOptimalArm armVec θ optimalArm ↔
      ∀ ω a, actionMeanReward armVec (θ ω) a ≤ actionMeanReward armVec (θ ω) (optimalArm ω) :=
  Iff.rfl

/-- Bayesian regret $\mathfrak{BR}_T(\pi) = \mathbb{E}[\sum_{t=1}^T \langle A^*, \theta \rangle
- \sum_{t=1}^T R_t]$ over horizon $T$ (`setting.tex`, Section 2). -/
@[expose] noncomputable def bayesianRegret [MeasurableSpace Ω] (T : ℕ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (θ : Ω → EuclideanSpace ℝ (Fin d)) (optimalArm : Ω → A)
    (rewardSeq : Fin T → Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, (∑ _t : Fin T, actionMeanReward armVec (θ ω) (optimalArm ω) -
    ∑ t : Fin T, rewardSeq t ω) ∂P

lemma bayesianRegret_def [MeasurableSpace Ω] (T : ℕ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (θ : Ω → EuclideanSpace ℝ (Fin d)) (optimalArm : Ω → A)
    (rewardSeq : Fin T → Ω → ℝ) (P : Measure Ω) :
    bayesianRegret T armVec θ optimalArm rewardSeq P =
      ∫ ω, (∑ _t : Fin T, actionMeanReward armVec (θ ω) (optimalArm ω) -
        ∑ t : Fin T, rewardSeq t ω) ∂P := rfl

lemma bayesianRegret_zero [MeasurableSpace Ω]
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (θ : Ω → EuclideanSpace ℝ (Fin d)) (optimalArm : Ω → A)
    (rewardSeq : Fin 0 → Ω → ℝ) (P : Measure Ω) :
    bayesianRegret 0 armVec θ optimalArm rewardSeq P = 0 := by
  simp [bayesianRegret_def]

lemma bayesianRegret_eq_sum [MeasurableSpace Ω] (T : ℕ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (θ : Ω → EuclideanSpace ℝ (Fin d)) (optimalArm : Ω → A)
    (rewardSeq : Fin T → Ω → ℝ) (P : Measure Ω)
    (hint : ∀ t : Fin T,
      Integrable (fun ω ↦ actionMeanReward armVec (θ ω) (optimalArm ω) - rewardSeq t ω) P) :
    bayesianRegret T armVec θ optimalArm rewardSeq P =
      ∑ t : Fin T,
        ∫ ω, (actionMeanReward armVec (θ ω) (optimalArm ω) - rewardSeq t ω) ∂P := by
  rw [bayesianRegret_def]
  have hrew : (fun ω ↦ ∑ _t : Fin T, actionMeanReward armVec (θ ω) (optimalArm ω) -
      ∑ t : Fin T, rewardSeq t ω) =
      fun ω ↦ ∑ t ∈ Finset.univ,
        (actionMeanReward armVec (θ ω) (optimalArm ω) - rewardSeq t ω) := by
    ext ω
    simp [Finset.sum_sub_distrib]
  rw [hrew]
  have hlin : ∀ s : Finset (Fin T),
      Integrable (fun ω ↦ ∑ t ∈ s,
        (actionMeanReward armVec (θ ω) (optimalArm ω) - rewardSeq t ω)) P ∧
      ∫ ω, ∑ t ∈ s,
        (actionMeanReward armVec (θ ω) (optimalArm ω) - rewardSeq t ω) ∂P =
      ∑ t ∈ s, ∫ ω, (actionMeanReward armVec (θ ω) (optimalArm ω) - rewardSeq t ω) ∂P := by
    intro s
    refine Finset.induction_on s ⟨by simp, by simp⟩ fun a s' ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  exact (hlin Finset.univ).2

end LinearBandit

section ExpertCompetence

variable {A : Type*} [Fintype A] {d : ℕ}

/-- Softmax expert action probability $\phi_{\beta, \lambda}(\bar{A}_n = a \mid \vartheta) =
\exp(\beta a^\top \vartheta) / \sum_{b \in \mathcal{A}} \exp(\beta b^\top \vartheta)$
(`setting.tex`, Eq. `eq:softmaxactions`). -/
@[expose] noncomputable def softmaxExpertProb (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (ϑ : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  Real.exp (β * actionMeanReward armVec ϑ a) /
    ∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b)

lemma softmaxExpertProb_def (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (ϑ : EuclideanSpace ℝ (Fin d)) (a : A) :
    softmaxExpertProb β armVec ϑ a =
      Real.exp (β * actionMeanReward armVec ϑ a) /
        ∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b) := rfl

lemma softmaxExpertProb_denom_pos [Nonempty A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b) :=
  Finset.sum_pos (fun _b _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma softmaxExpertProb_pos [Nonempty A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (ϑ : EuclideanSpace ℝ (Fin d)) (a : A) :
    0 < softmaxExpertProb β armVec ϑ a :=
  div_pos (Real.exp_pos _) (softmaxExpertProb_denom_pos β armVec ϑ)

lemma softmaxExpertProb_nonneg [Nonempty A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (ϑ : EuclideanSpace ℝ (Fin d)) (a : A) :
    0 ≤ softmaxExpertProb β armVec ϑ a :=
  le_of_lt (softmaxExpertProb_pos β armVec ϑ a)

lemma softmaxExpertProb_sum_eq_one [Nonempty A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    ∑ a : A, softmaxExpertProb β armVec ϑ a = 1 := by
  simp only [softmaxExpertProb_def, ← Finset.sum_div]
  exact div_self (ne_of_gt (softmaxExpertProb_denom_pos β armVec ϑ))

lemma softmaxExpertProb_le_one [Nonempty A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (ϑ : EuclideanSpace ℝ (Fin d)) (a : A) :
    softmaxExpertProb β armVec ϑ a ≤ 1 := by
  rw [← softmaxExpertProb_sum_eq_one β armVec ϑ]
  exact Finset.single_le_sum (fun b _ ↦ softmaxExpertProb_nonneg β armVec ϑ b) (Finset.mem_univ a)

/-- Remark 1 (`setting.tex`): in a $K$-armed bandit with standard basis actions, for any
$\beta \neq 0$ and any strictly positive probability vector $p$ on the simplex, the softmax expert
policy realizes $p$ via $\vartheta_i = \beta^{-1} \log p_i$. -/
theorem softmaxExpertProb_realizes_pos_simplex {K : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (p : Fin K → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin K, p i = 1) :
    ∃ ϑ : EuclideanSpace ℝ (Fin K),
      ∀ i : Fin K, softmaxExpertProb β (stdBasisArm K) ϑ i = p i := by
  refine ⟨WithLp.toLp 2 (fun i ↦ Real.log (p i) / β), fun i ↦ ?_⟩
  have hterm : ∀ b : Fin K,
      Real.exp (β * actionMeanReward (stdBasisArm K)
        (WithLp.toLp 2 (fun j ↦ Real.log (p j) / β)) b) = p b := by
    intro b
    rw [actionMeanReward_stdBasisArm]
    change Real.exp (β * (Real.log (p b) / β)) = p b
    rw [mul_div_cancel₀ _ hβ, Real.exp_log (hp_pos b)]
  simp only [softmaxExpertProb_def, hterm, hp_sum, div_one]

/-- The $\epsilon$-greedy expert policy $\pi_\beta(\bar{A}_n = a \mid \theta) =
\beta \mathbb{I}(a = a^*) + (1 - \beta)/K$ (`setting.tex`, Remark `remark_epsilon_greedy`),
modeling perfect knowledgeability ($\lambda = \infty$). -/
@[expose] noncomputable def epsGreedyExpertProb {K : ℕ} [DecidableEq (Fin K)] (β : ℝ)
    (optimalArm : Fin K) (a : Fin K) : ℝ :=
  (if a = optimalArm then β else 0) + (1 - β) / (K : ℝ)

lemma epsGreedyExpertProb_def {K : ℕ} [DecidableEq (Fin K)] (β : ℝ)
    (optimalArm : Fin K) (a : Fin K) :
    epsGreedyExpertProb β optimalArm a =
      (if a = optimalArm then β else 0) + (1 - β) / (K : ℝ) := rfl

lemma epsGreedyExpertProb_nonneg {K : ℕ} [DecidableEq (Fin K)] {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (optimalArm : Fin K) (a : Fin K) :
    0 ≤ epsGreedyExpertProb β optimalArm a := by
  rw [epsGreedyExpertProb_def]
  have h1 : 0 ≤ (if a = optimalArm then β else 0) := by
    split_ifs <;> linarith
  have h2 : 0 ≤ (1 - β) / (K : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg K)
  linarith

lemma epsGreedyExpertProb_sum_eq_one {K : ℕ} [NeZero K] [DecidableEq (Fin K)] (β : ℝ)
    (optimalArm : Fin K) :
    ∑ a : Fin K, epsGreedyExpertProb β optimalArm a = 1 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp only [epsGreedyExpertProb_def, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hK]
  ring

end ExpertCompetence

section InformedTSPosterior

variable {A : Type*} [Fintype A] {d : ℕ}

/-- Unnormalized Bayes posterior weight (Eq. `eqn:posterior_update` in `algorithm.tex`) for
parameter pair $(\theta, \vartheta)$ given initial prior density $\nu_0(\theta)$, latent knowledge
density $p(\vartheta \mid \theta)$, and offline demonstration dataset
$\mathcal{D}_0 = \{(\bar{A}_n, \bar{R}_n)\}_{n=1}^N$. -/
@[expose] noncomputable def itsJointPosteriorWeight (ν₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (β lam : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ν₀ θ *
    (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2) *
      ∏ n : Fin N,
        softmaxExpertProb β armVec ϑ (demoActions n) *
          gaussianPDFReal (actionMeanReward armVec θ (demoActions n)) 1 (demoRewards n))

lemma itsJointPosteriorWeight_def (ν₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (β lam : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    itsJointPosteriorWeight ν₀ β lam armVec demoActions demoRewards θ ϑ =
      ν₀ θ *
        (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2) *
          ∏ n : Fin N,
            softmaxExpertProb β armVec ϑ (demoActions n) *
              gaussianPDFReal (actionMeanReward armVec θ (demoActions n)) 1 (demoRewards n)) :=
  rfl

lemma itsJointPosteriorWeight_nonneg [Nonempty A] {ν₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν₀ : ∀ θ, 0 ≤ ν₀ θ) (β lam : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ itsJointPosteriorWeight ν₀ β lam armVec demoActions demoRewards θ ϑ := by
  rw [itsJointPosteriorWeight_def]
  refine mul_nonneg (hν₀ θ) (mul_nonneg (le_of_lt (Real.exp_pos _)) ?_)
  refine Finset.prod_nonneg fun n _ ↦ mul_nonneg ?_ ?_
  · exact softmaxExpertProb_nonneg β armVec ϑ (demoActions n)
  · exact gaussianPDFReal_nonneg _ _ _

/-- Action-reward factorization of the offline dataset likelihood in Eq. `eqn:posterior_update`
(`algorithm.tex`): separating the action likelihood $\prod_n \phi_{\beta,\lambda}(\bar{A}_n \mid
\vartheta)$ from the reward likelihood $\prod_n \mathcal{N}(\bar{R}_n; \langle \bar{A}_n, \theta
\rangle, 1)$. -/
theorem itsJointPosteriorWeight_factorizes (ν₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (β lam : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    itsJointPosteriorWeight ν₀ β lam armVec demoActions demoRewards θ ϑ =
      ν₀ θ * Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2) *
        (∏ n : Fin N, softmaxExpertProb β armVec ϑ (demoActions n)) *
        (∏ n : Fin N,
          gaussianPDFReal (actionMeanReward armVec θ (demoActions n)) 1 (demoRewards n)) := by
  rw [itsJointPosteriorWeight_def, Finset.prod_mul_distrib]
  ring

end InformedTSPosterior

section InformationRatioAndKL

/-- Variational KL lower bound via Donsker--Varadhan (`TauCeti`): for probability measures
$\mu, \nu$ and a test function $f$ with $\nu$-sub-Gaussian moment generating function bound
$\int e^{t(f - \mu[f])} \, d\nu \le \exp(v t^2 / 2)$ for $v > 0$, we have
$\frac{(\mu[f] - \nu[f])^2}{2v} \le (\mathrm{klDiv}\ \mu\ \nu).\mathrm{toReal}$. -/
theorem mean_diff_sq_div_two_mul_le_toReal_klDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hfμ : Integrable f μ)
    {v : ℝ} (hv : 0 < v)
    (hmgf : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂ν))) ν ∧
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂ν)) ∂ν ≤ Real.exp (v * t ^ 2 / 2))
    (hfin : klDiv μ ν ≠ ∞) :
    (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 / (2 * v) ≤ (klDiv μ ν).toReal := by
  set mμ := ∫ x, f x ∂μ
  set mν := ∫ x, f x ∂ν
  set t := (mμ - mν) / v
  have hint_g : Integrable (fun x ↦ t * (f x - mν)) μ :=
    (hfμ.sub (integrable_const mν)).const_mul t
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := μ) (ν := ν) hint_g (hmgf t).1
  have hdv_real : ∫ x, t * (f x - mν) ∂μ - Real.log (∫ x, Real.exp (t * (f x - mν)) ∂ν) ≤
      (klDiv μ ν).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hdv
  have hint_eval : ∫ x, t * (f x - mν) ∂μ = t * (mμ - mν) := by
    rw [integral_const_mul, integral_sub hfμ (integrable_const mν), integral_const]
    simp [mμ, Measure.real_def]
  have hpos_int : 0 < ∫ x, Real.exp (t * (f x - mν)) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ le_of_lt (Real.exp_pos _)) (hmgf t).1]
    have hsupp : Function.support (fun x ↦ Real.exp (t * (f x - mν))) = Set.univ := by
      ext x
      simp [ne_of_gt (Real.exp_pos _)]
    rw [hsupp]
    simp
  have hlog_le : Real.log (∫ x, Real.exp (t * (f x - mν)) ∂ν) ≤ v * t ^ 2 / 2 := by
    calc Real.log (∫ x, Real.exp (t * (f x - mν)) ∂ν)
        ≤ Real.log (Real.exp (v * t ^ 2 / 2)) := Real.log_le_log hpos_int (hmgf t).2
      _ = v * t ^ 2 / 2 := Real.log_exp _
  have hcalc : t * (mμ - mν) - v * t ^ 2 / 2 = (mμ - mν) ^ 2 / (2 * v) := by
    dsimp only [t]
    field_simp [ne_of_gt hv]
    ring
  linarith

/-- Subset Cauchy--Schwarz information-ratio inequality (`theory.tex`, Eq. `eqn:standard_bound`,
and `appendix.tex`, Section A): if $p(a) \ge 0$, $\Delta(a)^2 \le 2 \, \mathrm{kl}(a, a)$ whenever
$p(a) > 0$, $\mathrm{kl}(a^*, a) \ge 0$, and $\sum_{a^*, a} p(a^*) p(a) \mathrm{kl}(a^*, a) \le I$,
then for any subset $S \subseteq \mathcal{A}$,
$$\left(\sum_{a \in S} p(a) \Delta(a)\right)^2 \le 2 |S| \, I.$$ -/
theorem subset_cauchy_schwarz_info_ratio_bound {A : Type*} [Fintype A]
    (S : Finset A) (p Δ : A → ℝ) (kl : A → A → ℝ) (I : ℝ)
    (hp : ∀ a, 0 ≤ p a)
    (hkl_nonneg : ∀ a₁ a₂, 0 ≤ kl a₁ a₂)
    (hdiag : ∀ a ∈ S, 0 < p a → Δ a ^ 2 ≤ 2 * kl a a)
    (hmi : ∑ a₁ : A, ∑ a₂ : A, p a₁ * p a₂ * kl a₁ a₂ ≤ I) :
    (∑ a ∈ S, p a * Δ a) ^ 2 ≤ 2 * (S.card : ℝ) * I := by
  have hcs : (∑ a ∈ S, p a * Δ a) ^ 2 ≤ (S.card : ℝ) * ∑ a ∈ S, (p a * Δ a) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun a ↦ p a * Δ a)
    simpa [mul_comm] using h
  have hterm : ∀ a ∈ S, (p a * Δ a) ^ 2 ≤ 2 * (p a * p a * kl a a) := by
    intro a ha
    rcases eq_or_lt_of_le (hp a) with hp0 | hp_pos
    · simp [← hp0]
    · have hd := hdiag a ha hp_pos
      calc (p a * Δ a) ^ 2 = p a ^ 2 * Δ a ^ 2 := by ring
        _ ≤ p a ^ 2 * (2 * kl a a) := by gcongr
        _ = 2 * (p a * p a * kl a a) := by ring
  have hsum_diag : ∑ a ∈ S, (p a * Δ a) ^ 2 ≤ 2 * ∑ a ∈ S, p a * p a * kl a a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hdiag_le_full : ∑ a ∈ S, p a * p a * kl a a ≤
      ∑ a₁ : A, ∑ a₂ : A, p a₁ * p a₂ * kl a₁ a₂ := by
    calc ∑ a ∈ S, p a * p a * kl a a
        ≤ ∑ a : A, p a * p a * kl a a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun a _ _ ↦ mul_nonneg (mul_nonneg (hp a) (hp a)) (hkl_nonneg a a))
      _ ≤ ∑ a₁ : A, ∑ a₂ : A, p a₁ * p a₂ * kl a₁ a₂ := by
          refine Finset.sum_le_sum fun a₁ _ ↦ ?_
          exact Finset.single_le_sum
            (fun a₂ _ ↦ mul_nonneg (mul_nonneg (hp a₁) (hp a₂)) (hkl_nonneg a₁ a₂))
            (Finset.mem_univ a₁)
  calc (∑ a ∈ S, p a * Δ a) ^ 2
      ≤ (S.card : ℝ) * ∑ a ∈ S, (p a * Δ a) ^ 2 := hcs
    _ ≤ (S.card : ℝ) * (2 * ∑ a ∈ S, p a * p a * kl a a) := by gcongr
    _ ≤ (S.card : ℝ) * (2 * ∑ a₁ : A, ∑ a₂ : A, p a₁ * p a₂ * kl a₁ a₂) := by gcongr
    _ ≤ (S.card : ℝ) * (2 * I) := by gcongr
    _ = 2 * (S.card : ℝ) * I := by ring

end InformationRatioAndKL

end Papers.arxiv_2302_03319
