module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v1), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.Setting
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Bayesian Bootstrapping and Approximate Informed Thompson Sampling

Formalizes Section 5 (`computation.tex`) and Appendix D (`appendix.tex`) of Botao Hao, Rahul
Jain, Tor Lattimore, Benjamin Van Roy, and Zheng Wen, *"Leveraging Demonstrations to Improve
Online Learning: Quality Matters"* (`arXiv:2302.03319v1`).

## Main declarations

- `Papers.«arxiv-2302.03319».mapActionLoss`, `Papers.«arxiv-2302.03319».mapRewardLoss`,
  `Papers.«arxiv-2302.03319».mapPriorLoss`, `Papers.«arxiv-2302.03319».mapObjective`: offline/online
  MAP losses $\mathcal{L}_1, \mathcal{L}_2, \mathcal{L}_3$ and their sum.
- `Papers.«arxiv-2302.03319».jointPosteriorDensity`,
  `Papers.«arxiv-2302.03319».log_jointPosteriorDensity_eq_jointLogPosterior`,
  `Papers.«arxiv-2302.03319».jointLogPosterior_eq_const_sub_half_mapObjective`,
  `Papers.«arxiv-2302.03319».mapObjective_isMinOn_iff_jointLogPosterior_isMaxOn`,
  `Papers.«arxiv-2302.03319».mapObjective_isMinOn_iff_jointPosteriorDensity_isMaxOn`: Lemma 5.1
  (`lemma:MAP`, Appendix D), deriving $\log f_{\mathrm{post}} = C - \frac{1}{2}(\mathcal{L}_1 +
  \mathcal{L}_2 + \mathcal{L}_3)$ from Gaussian/softmax densities and `IsMinOn ↔ IsMaxOn`.
- `Papers.«arxiv-2302.03319».mapObjective_lam_zero_separates`,
  `Papers.«arxiv-2302.03319».mapObjective_lam_zero_isMinOn_prod_iff`: Remark 1 ($\lambda = 0$).
- `Papers.«arxiv-2302.03319».perturbedTotalLoss`,
  `Papers.«arxiv-2302.03319».perturbedTotalLoss_convexOn`,
  `Papers.«arxiv-2302.03319».perturbedTotalLoss_lower_bound_of_posDef`,
  `Papers.«arxiv-2302.03319».perturbedTotalLoss_strictConvexOn`,
  `Papers.«arxiv-2302.03319».perturbedTotalLoss_continuous`,
  `Papers.«arxiv-2302.03319».existsUnique_isMinOn_perturbedTotalLoss`: perturbed loss (Eq.
  `eqn:perturb_loss`), convexity, coercivity, strict convexity, continuity, and existence and
  uniqueness of the global minimizer ($\lambda \ne 0$, $\Sigma_0^{-1} \succ 0$).
- `Papers.«arxiv-2302.03319».multiExpertPerturbedLoss`,
  `Papers.«arxiv-2302.03319».multiExpertPerturbedLoss_convexOn`: Remark 2 ($J$-expert extension).
- `Papers.«arxiv-2302.03319».betaMLENegLogLik`,
  `Papers.«arxiv-2302.03319».betaMLENegLogLik_convexOn`,
  `Papers.«arxiv-2302.03319».betaEntropyEstimate`,
  `Papers.«arxiv-2302.03319».empiricalActionDist`,
  `Papers.«arxiv-2302.03319».empiricalActionDist_entropy_pos`,
  `Papers.«arxiv-2302.03319».betaEntropyEstimate_empiricalActionDist_pos`,
  `Papers.«arxiv-2302.03319».approxITSStep`, `Papers.«arxiv-2302.03319».approxITSRun`,
  `Papers.«arxiv-2302.03319».perturbedTotalLossSolver`,
  `Papers.«arxiv-2302.03319».approxITSRun_perturbedTotalLoss_spec`: Section 5.2 estimators and
  Algorithm 1 instantiated with the unique perturbed-loss minimizer.

## Source correspondence & formalization notes

- `computation.tex` (Section 5) and `appendix.tex` (Section D, Eqs. `eqn:prior_function` to
  `eqn:likelihood2`; note: Eq. (9) prints $\arg\max$ where negative log-posterior requires
  $\arg\min$).
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators Matrix
open ProbabilityTheory

section MAPLossAndLemma

variable {A : Type*} {d N t : ℕ}

/-- Offline action negative log-likelihood loss $\mathcal{L}_1(\theta, \vartheta)$
(`computation.tex`, Section 5.1). -/
@[expose] noncomputable def mapActionLoss [Fintype A] (β : ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d)) (demoActions : Fin N → A)
    (ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * ∑ n : Fin N, (β * actionMeanReward armVec ϑ (demoActions n) -
    Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b)))

lemma mapActionLoss_def [Fintype A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (ϑ : EuclideanSpace ℝ (Fin d)) :
    mapActionLoss β armVec demoActions ϑ = -2 * ∑ n : Fin N,
      (β * actionMeanReward armVec ϑ (demoActions n) -
        Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) := rfl

@[simp]
lemma mapActionLoss_zero_demos [Fintype A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin 0 → A) (ϑ : EuclideanSpace ℝ (Fin d)) :
    mapActionLoss β armVec demoActions ϑ = 0 := by simp [mapActionLoss_def]

/-- Offline and online reward squared-error loss $\mathcal{L}_2(\theta, \vartheta)$
(`computation.tex`, Section 5.1). -/
@[expose] noncomputable def mapRewardLoss (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n : Fin N, (demoRewards n - actionMeanReward armVec θ (demoActions n)) ^ 2 +
    ∑ τ : Fin t, (onlineRewards τ - actionMeanReward armVec θ (onlineActions τ)) ^ 2

lemma mapRewardLoss_def (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    mapRewardLoss armVec demoActions demoRewards onlineActions onlineRewards θ =
      ∑ n : Fin N, (demoRewards n - actionMeanReward armVec θ (demoActions n)) ^ 2 +
        ∑ τ : Fin t, (onlineRewards τ - actionMeanReward armVec θ (onlineActions τ)) ^ 2 := rfl

/-- Gaussian prior quadratic penalty $\mathcal{L}_3(\theta, \vartheta) =
\lambda^2 \|\vartheta - \theta\|_2^2 + \theta^\top \Sigma_0^{-1} \theta$
(`computation.tex`, Section 5.1). -/
@[expose] noncomputable def mapPriorLoss (lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam ^ 2 * ‖ϑ - θ‖ ^ 2 + dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp)

lemma mapPriorLoss_def (lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    mapPriorLoss lam invSigma0 θ ϑ =
      lam ^ 2 * ‖ϑ - θ‖ ^ 2 + dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp) := rfl

section JointObjective

variable [Fintype A] (β lam : ℝ) (Sigma0 invSigma0 : Matrix (Fin d) (Fin d) ℝ) (cOnline : ℝ)
  (armVec : A → EuclideanSpace ℝ (Fin d))
  (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
  (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)

/-- Total MAP loss $\mathcal{L}_1(\theta, \vartheta) + \mathcal{L}_2(\theta, \vartheta) +
\mathcal{L}_3(\theta, \vartheta)$ (`computation.tex`, Lemma 5.1). -/
@[expose] noncomputable def mapObjective (θ ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mapActionLoss β armVec demoActions ϑ +
    mapRewardLoss armVec demoActions demoRewards onlineActions onlineRewards θ +
    mapPriorLoss lam invSigma0 θ ϑ

lemma mapObjective_def (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    mapObjective β lam invSigma0 armVec demoActions demoRewards onlineActions onlineRewards θ ϑ =
      mapActionLoss β armVec demoActions ϑ +
        mapRewardLoss armVec demoActions demoRewards onlineActions onlineRewards θ +
        mapPriorLoss lam invSigma0 θ ϑ := rfl

/-- Joint log-posterior $\log P(\mathcal{D}_t \mid \theta, \vartheta) + \log f(\theta, \vartheta)$
at time $t$ (`appendix.tex`, Eqs. `eqn:prior_function`--`eqn:likelihood2`), including the
parameter-independent normalization constants and online policy log-probabilities `cOnline`. -/
@[expose] noncomputable def jointLogPosterior (θ ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (-(d : ℝ) / 2 * Real.log (2 * Real.pi / lam ^ 2) - lam ^ 2 / 2 * ‖ϑ - θ‖ ^ 2 -
    1 / 2 * Real.log (((2 * Real.pi) • Sigma0).det) -
    1 / 2 * dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp)) +
  (∑ n : Fin N, (β * actionMeanReward armVec ϑ (demoActions n) -
      Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) -
    1 / 2 * ∑ n : Fin N, (demoRewards n - actionMeanReward armVec θ (demoActions n)) ^ 2 -
    (N : ℝ) / 2 * Real.log (2 * Real.pi)) +
  (-1 / 2 * ∑ τ : Fin t, (onlineRewards τ - actionMeanReward armVec θ (onlineActions τ)) ^ 2 -
    (t : ℝ) / 2 * Real.log (2 * Real.pi) + cOnline)

lemma jointLogPosterior_def (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    jointLogPosterior β lam Sigma0 invSigma0 cOnline armVec demoActions demoRewards
      onlineActions onlineRewards θ ϑ =
      (-(d : ℝ) / 2 * Real.log (2 * Real.pi / lam ^ 2) - lam ^ 2 / 2 * ‖ϑ - θ‖ ^ 2 -
        1 / 2 * Real.log (((2 * Real.pi) • Sigma0).det) -
        1 / 2 * dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp)) +
      (∑ n : Fin N, (β * actionMeanReward armVec ϑ (demoActions n) -
          Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) -
        1 / 2 * ∑ n : Fin N, (demoRewards n - actionMeanReward armVec θ (demoActions n)) ^ 2 -
        (N : ℝ) / 2 * Real.log (2 * Real.pi)) +
      (-1 / 2 * ∑ τ : Fin t, (onlineRewards τ - actionMeanReward armVec θ (onlineActions τ)) ^ 2 -
        (t : ℝ) / 2 * Real.log (2 * Real.pi) + cOnline) := rfl

/-- Exact algebraic identity relating the joint log-posterior to the MAP objective (`appendix.tex`,
Section D): $\log P(\mathcal{D}_t \mid \theta, \vartheta) + \log f(\theta, \vartheta) =
C - \frac{1}{2}(\mathcal{L}_1 + \mathcal{L}_2 + \mathcal{L}_3)$. -/
theorem jointLogPosterior_eq_const_sub_half_mapObjective (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    jointLogPosterior β lam Sigma0 invSigma0 cOnline armVec demoActions demoRewards
      onlineActions onlineRewards θ ϑ =
      (-(d : ℝ) / 2 * Real.log (2 * Real.pi / lam ^ 2) -
        1 / 2 * Real.log (((2 * Real.pi) • Sigma0).det) -
        ((N : ℝ) + (t : ℝ)) / 2 * Real.log (2 * Real.pi) + cOnline) -
      1 / 2 * mapObjective β lam invSigma0 armVec demoActions demoRewards
        onlineActions onlineRewards θ ϑ := by
  simp only [jointLogPosterior_def, mapObjective_def, mapActionLoss_def, mapRewardLoss_def,
    mapPriorLoss_def]; ring

/-- Lemma 5.1 (`computation.tex`, `lemma:MAP`): minimizing $\mathcal{L}_1 + \mathcal{L}_2 +
\mathcal{L}_3$ over any feasible set $S$ is equivalent to maximizing the joint log-posterior. -/
theorem mapObjective_isMinOn_iff_jointLogPosterior_isMaxOn
    (S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun p ↦ mapObjective β lam invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards p.1 p.2) S p₀ ↔
    IsMaxOn (fun p ↦ jointLogPosterior β lam Sigma0 invSigma0 cOnline armVec demoActions demoRewards
      onlineActions onlineRewards p.1 p.2) S p₀ := by
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, Filter.eventually_principal,
    jointLogPosterior_eq_const_sub_half_mapObjective]
  constructor <;> intro h p hp <;> have h0 := h p hp <;> linarith

end JointObjective

section JointDensity

/-- Explicit joint posterior density $f_{\mathrm{post}}(\theta, \vartheta)$ (`appendix.tex`,
Section D, Eqs. `eqn:prior_function`--`eqn:likelihood2`). -/
@[expose] noncomputable def jointPosteriorDensity [Fintype A] (β lam : ℝ)
    (Sigma0 invSigma0 : Matrix (Fin d) (Fin d) ℝ) (pOnline : ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((2 * Real.pi / lam ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-lam ^ 2 / 2 * ‖ϑ - θ‖ ^ 2)) *
  ((((2 * Real.pi) • Sigma0).det) ^ (-(1 : ℝ) / 2) *
    Real.exp (-1 / 2 * dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp))) *
  (∏ n : Fin N, softmaxExpertProb β armVec ϑ (demoActions n) *
    gaussianPDFReal (actionMeanReward armVec θ (demoActions n)) 1 (demoRewards n)) *
  (pOnline * ∏ τ : Fin t,
    gaussianPDFReal (actionMeanReward armVec θ (onlineActions τ)) 1 (onlineRewards τ))

lemma jointPosteriorDensity_def [Fintype A] (β lam : ℝ)
    (Sigma0 invSigma0 : Matrix (Fin d) (Fin d) ℝ) (pOnline : ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    jointPosteriorDensity β lam Sigma0 invSigma0 pOnline armVec demoActions demoRewards
      onlineActions onlineRewards θ ϑ =
      ((2 * Real.pi / lam ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-lam ^ 2 / 2 * ‖ϑ - θ‖ ^ 2)) *
      ((((2 * Real.pi) • Sigma0).det) ^ (-(1 : ℝ) / 2) *
        Real.exp (-1 / 2 * dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp))) *
      (∏ n : Fin N, softmaxExpertProb β armVec ϑ (demoActions n) *
        gaussianPDFReal (actionMeanReward armVec θ (demoActions n)) 1 (demoRewards n)) *
      (pOnline * ∏ τ : Fin t,
        gaussianPDFReal (actionMeanReward armVec θ (onlineActions τ)) 1 (onlineRewards τ)) := rfl

private lemma log_gaussianPDFReal_var_one (μ y : ℝ) :
    Real.log (gaussianPDFReal μ 1 y) = -(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 * (y - μ) ^ 2 := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]; ring

private lemma log_softmaxExpertProb [Fintype A] [Nonempty A] (β : ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d)) (ϑ : EuclideanSpace ℝ (Fin d)) (a : A) :
    Real.log (softmaxExpertProb β armVec ϑ a) = β * actionMeanReward armVec ϑ a -
      Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b)) := by
  rw [softmaxExpertProb_def, Real.log_div (Real.exp_pos _).ne'
    (softmaxExpertProb_denom_pos β armVec ϑ).ne', Real.log_exp]

section JointDensityTheorems

variable [Fintype A] (β : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
  (armVec : A → EuclideanSpace ℝ (Fin d))
  (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
  (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)

/-- Strict positivity of `jointPosteriorDensity` when $\lambda > 0$, $\det(2\pi \Sigma_0) > 0$,
and `pOnline > 0`. -/
theorem jointPosteriorDensity_pos [Nonempty A] {lam : ℝ} (hlam : 0 < lam)
    {Sigma0 : Matrix (Fin d) (Fin d) ℝ} (hSigma : 0 < ((2 * Real.pi) • Sigma0).det)
    {pOnline : ℝ} (hpOnline : 0 < pOnline) (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    0 < jointPosteriorDensity β lam Sigma0 invSigma0 pOnline armVec demoActions demoRewards
      onlineActions onlineRewards θ ϑ := by
  rw [jointPosteriorDensity_def]
  have hdiv : 0 < 2 * Real.pi / lam ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero hlam.ne')
  exact mul_pos (mul_pos (mul_pos
    (mul_pos (Real.rpow_pos_of_pos hdiv _) (Real.exp_pos _))
    (mul_pos (Real.rpow_pos_of_pos hSigma _) (Real.exp_pos _)))
    (Finset.prod_pos fun n _ ↦ mul_pos (softmaxExpertProb_pos β armVec ϑ (demoActions n))
      (gaussianPDFReal_pos _ 1 _ one_ne_zero)))
    (mul_pos hpOnline (Finset.prod_pos fun _ _ ↦ gaussianPDFReal_pos _ 1 _ one_ne_zero))

/-- Bayes-rule derivation (`appendix.tex`, Section D, Eqs. `eqn:prior_function`--`eqn:likelihood2`):
taking the logarithm of `jointPosteriorDensity` yields `jointLogPosterior`. -/
theorem log_jointPosteriorDensity_eq_jointLogPosterior [Nonempty A] {lam : ℝ} (hlam : 0 < lam)
    {Sigma0 : Matrix (Fin d) (Fin d) ℝ} (hSigma : 0 < ((2 * Real.pi) • Sigma0).det)
    {pOnline : ℝ} (hpOnline : 0 < pOnline) (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    Real.log (jointPosteriorDensity β lam Sigma0 invSigma0 pOnline armVec demoActions demoRewards
      onlineActions onlineRewards θ ϑ) =
      jointLogPosterior β lam Sigma0 invSigma0 (Real.log pOnline) armVec demoActions demoRewards
        onlineActions onlineRewards θ ϑ := by
  rw [jointPosteriorDensity_def, jointLogPosterior_def]
  have hdiv : 0 < 2 * Real.pi / lam ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero hlam.ne')
  have hf1 := mul_pos (Real.rpow_pos_of_pos hdiv (-(d : ℝ) / 2))
    (Real.exp_pos (-lam ^ 2 / 2 * ‖ϑ - θ‖ ^ 2))
  have hf2 := mul_pos (Real.rpow_pos_of_pos hSigma (-(1 : ℝ) / 2))
    (Real.exp_pos (-1 / 2 * dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp)))
  have hp1 : 0 < ∏ n : Fin N, softmaxExpertProb β armVec ϑ (demoActions n) *
      gaussianPDFReal (actionMeanReward armVec θ (demoActions n)) 1 (demoRewards n) :=
    Finset.prod_pos fun n _ ↦ mul_pos (softmaxExpertProb_pos β armVec ϑ (demoActions n))
      (gaussianPDFReal_pos _ 1 _ one_ne_zero)
  have hp2 : 0 < ∏ τ : Fin t,
      gaussianPDFReal (actionMeanReward armVec θ (onlineActions τ)) 1 (onlineRewards τ) :=
    Finset.prod_pos fun _ _ ↦ gaussianPDFReal_pos _ 1 _ one_ne_zero
  rw [Real.log_mul (mul_pos (mul_pos hf1 hf2) hp1).ne' (mul_pos hpOnline hp2).ne',
    Real.log_mul (mul_pos hf1 hf2).ne' hp1.ne', Real.log_mul hf1.ne' hf2.ne',
    Real.log_mul (Real.rpow_pos_of_pos hdiv _).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hSigma _).ne' (Real.exp_pos _).ne',
    Real.log_mul hpOnline.ne' hp2.ne', Real.log_rpow hdiv, Real.log_rpow hSigma,
    Real.log_exp, Real.log_exp,
    Real.log_prod fun n _ ↦ (mul_pos (softmaxExpertProb_pos β armVec ϑ (demoActions n))
      (gaussianPDFReal_pos _ 1 _ one_ne_zero)).ne',
    Real.log_prod fun _ _ ↦ (gaussianPDFReal_pos _ 1 _ one_ne_zero).ne']
  have hterm (n : Fin N) : Real.log (softmaxExpertProb β armVec ϑ (demoActions n) *
      gaussianPDFReal (actionMeanReward armVec θ (demoActions n)) 1 (demoRewards n)) =
      (β * actionMeanReward armVec ϑ (demoActions n) -
        Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) +
      (-(1 / 2) * Real.log (2 * Real.pi) -
        1 / 2 * (demoRewards n - actionMeanReward armVec θ (demoActions n)) ^ 2) := by
    rw [Real.log_mul (softmaxExpertProb_pos β armVec ϑ (demoActions n)).ne'
      (gaussianPDFReal_pos _ 1 _ one_ne_zero).ne', log_softmaxExpertProb,
      log_gaussianPDFReal_var_one]
  simp_rw [hterm, log_gaussianPDFReal_var_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Lemma 5.1 (`computation.tex`, `lemma:MAP`): minimizing $\mathcal{L}_1 + \mathcal{L}_2 +
\mathcal{L}_3$ over $S$ is equivalent to maximizing `jointPosteriorDensity`. -/
theorem mapObjective_isMinOn_iff_jointPosteriorDensity_isMaxOn [Nonempty A] {lam : ℝ}
    (hlam : 0 < lam) {Sigma0 : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : 0 < ((2 * Real.pi) • Sigma0).det) {pOnline : ℝ} (hpOnline : 0 < pOnline)
    (S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun p ↦ mapObjective β lam invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards p.1 p.2) S p₀ ↔
    IsMaxOn (fun p ↦ jointPosteriorDensity β lam Sigma0 invSigma0 pOnline armVec
      demoActions demoRewards onlineActions onlineRewards p.1 p.2) S p₀ := by
  rw [mapObjective_isMinOn_iff_jointLogPosterior_isMaxOn β lam Sigma0 invSigma0 (Real.log pOnline)
    armVec demoActions demoRewards onlineActions onlineRewards S p₀]
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  have hlog (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    log_jointPosteriorDensity_eq_jointLogPosterior β invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards hlam hSigma hpOnline p.1 p.2
  have hpos (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    jointPosteriorDensity_pos β invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards hlam hSigma hpOnline p.1 p.2
  refine ⟨fun h p hp ↦ (Real.log_le_log_iff (hpos p) (hpos p₀)).mp ?_,
    fun h p hp ↦ by simpa only [← hlog] using Real.log_le_log (hpos p) (h p hp)⟩
  simpa only [hlog] using h p hp

/-- Remark 1 (`computation.tex`): when $\lambda = 0$, `mapObjective` separates into
`mapActionLoss` (in $\vartheta$ alone) plus `mapRewardLoss + θᵀ Σ₀⁻¹ θ` (in $\theta$ alone). -/
theorem mapObjective_lam_zero_separates (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    mapObjective β 0 invSigma0 armVec demoActions demoRewards onlineActions onlineRewards θ ϑ =
      mapActionLoss β armVec demoActions ϑ +
        (mapRewardLoss armVec demoActions demoRewards onlineActions onlineRewards θ +
          dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp)) := by
  simp only [mapObjective_def, mapPriorLoss_def]; ring

/-- Remark 1 (`computation.tex`): at $\lambda = 0$, minimizing `mapObjective` over $S_\theta \times
S_\vartheta$ decouples into independent minimizations over $\vartheta \in S_\vartheta$ and
$\theta \in S_\theta$. -/
theorem mapObjective_lam_zero_isMinOn_prod_iff (Sθ Sϑ : Set (EuclideanSpace ℝ (Fin d)))
    {θ₀ ϑ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ Sθ) (hϑ₀ : ϑ₀ ∈ Sϑ) :
    IsMinOn (fun p ↦ mapObjective β 0 invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards p.1 p.2) (Sθ ×ˢ Sϑ) (θ₀, ϑ₀) ↔
    IsMinOn (mapActionLoss β armVec demoActions) Sϑ ϑ₀ ∧
      IsMinOn (fun θ ↦ mapRewardLoss armVec demoActions demoRewards onlineActions onlineRewards θ +
        dotProduct θ.ofLp (invSigma0.mulVec θ.ofLp)) Sθ θ₀ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mapObjective_lam_zero_separates]
  refine ⟨fun h ↦ ⟨fun ϑ hϑ ↦ ?_, fun θ hθ ↦ ?_⟩, fun ⟨h1, h2⟩ ⟨θ, ϑ⟩ ⟨hθ, hϑ⟩ ↦
    add_le_add (h1 ϑ hϑ) (h2 θ hθ)⟩
  · linarith [h (θ₀, ϑ) ⟨hθ₀, hϑ⟩]
  · linarith [h (θ, ϑ₀) ⟨hθ, hϑ₀⟩]

end JointDensityTheorems

end JointDensity

end MAPLossAndLemma

section PerturbedLossAndConvexity

variable {A : Type*} {d N t : ℕ}

/-- Perturbed offline action loss $\tilde{\mathcal{L}}_1(\theta, \vartheta)$ with multiplicative
Bayesian bootstrap weights $w_n$ (`computation.tex`, Section 5.1). -/
@[expose] noncomputable def perturbedActionLoss [Fintype A] (β : ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d)) (demoActions : Fin N → A)
    (weights : Fin N → ℝ) (ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * ∑ n : Fin N, weights n * (β * actionMeanReward armVec ϑ (demoActions n) -
    Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b)))

lemma perturbedActionLoss_def [Fintype A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (weights : Fin N → ℝ) (ϑ : EuclideanSpace ℝ (Fin d)) :
    perturbedActionLoss β armVec demoActions weights ϑ = -2 * ∑ n : Fin N, weights n *
      (β * actionMeanReward armVec ϑ (demoActions n) -
        Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) := rfl

@[simp]
lemma perturbedActionLoss_one [Fintype A] (β : ℝ) (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (ϑ : EuclideanSpace ℝ (Fin d)) :
    perturbedActionLoss β armVec demoActions (fun _ ↦ 1) ϑ =
      mapActionLoss β armVec demoActions ϑ := by simp [perturbedActionLoss_def, mapActionLoss_def]

/-- Perturbed reward squared-error loss $\tilde{\mathcal{L}}_2(\theta, \vartheta)$ with additive
noise perturbations $\xi_n^1, \xi_\tau^2$ (`computation.tex`, Section 5.1). -/
@[expose] noncomputable def perturbedRewardLoss (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
    (xi1 : Fin N → ℝ) (xi2 : Fin t → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n : Fin N, (demoRewards n + xi1 n - actionMeanReward armVec θ (demoActions n)) ^ 2 +
    ∑ τ : Fin t, (onlineRewards τ + xi2 τ - actionMeanReward armVec θ (onlineActions τ)) ^ 2

lemma perturbedRewardLoss_def (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
    (xi1 : Fin N → ℝ) (xi2 : Fin t → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    perturbedRewardLoss armVec demoActions demoRewards onlineActions onlineRewards xi1 xi2 θ =
      ∑ n : Fin N, (demoRewards n + xi1 n - actionMeanReward armVec θ (demoActions n)) ^ 2 +
        ∑ τ : Fin t, (onlineRewards τ + xi2 τ - actionMeanReward armVec θ (onlineActions τ)) ^ 2 :=
  rfl

@[simp]
lemma perturbedRewardLoss_zero (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    perturbedRewardLoss armVec demoActions demoRewards onlineActions onlineRewards 0 0 θ =
      mapRewardLoss armVec demoActions demoRewards onlineActions onlineRewards θ := by
  simp [perturbedRewardLoss_def, mapRewardLoss_def]

/-- Perturbed prior penalty $\tilde{\mathcal{L}}_3(\theta, \vartheta)$ centered at prior samples
$(\tilde{\theta}_0, \tilde{\vartheta})$ (`computation.tex`, Section 5.1). -/
@[expose] noncomputable def perturbedPriorLoss (lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (thetaTilde0 varthetaTilde θ ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam ^ 2 * ‖ϑ - θ - varthetaTilde‖ ^ 2 +
    dotProduct (θ - thetaTilde0).ofLp (invSigma0.mulVec (θ - thetaTilde0).ofLp)

lemma perturbedPriorLoss_def (lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (thetaTilde0 varthetaTilde θ ϑ : EuclideanSpace ℝ (Fin d)) :
    perturbedPriorLoss lam invSigma0 thetaTilde0 varthetaTilde θ ϑ =
      lam ^ 2 * ‖ϑ - θ - varthetaTilde‖ ^ 2 +
        dotProduct (θ - thetaTilde0).ofLp (invSigma0.mulVec (θ - thetaTilde0).ofLp) := rfl

@[simp]
lemma perturbedPriorLoss_zero (lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    perturbedPriorLoss lam invSigma0 0 0 θ ϑ = mapPriorLoss lam invSigma0 θ ϑ := by
  simp [perturbedPriorLoss_def, mapPriorLoss_def]

/-- Convexity of the log-sum-exp softmax normalizer $\vartheta \mapsto \log \sum_{b \in \mathcal{A}}
\exp(\beta b^\top \vartheta)$ on $\mathbb{R}^d$. -/
theorem logSumExp_convexOn [Fintype A] [Nonempty A] (β : ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun ϑ : EuclideanSpace ℝ (Fin d) ↦
      Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun ϑ b ↦ β * actionMeanReward armVec ϑ b
      map_add' := fun ϑ₁ ϑ₂ ↦ by ext b; simp [actionMeanReward_def, inner_add_right, mul_add]
      map_smul' := fun c ϑ ↦ by ext b; simp [actionMeanReward_def, inner_smul_right]; ring }
  simpa [Function.comp_def, Finset.logSumExp_def, L] using
    (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := A))).comp_linearMap L

private lemma convexOn_sum_fin {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (f : Fin n → E → ℝ) (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i : Fin n, f i x) := by
  have h : ∀ s : Finset (Fin n), ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦
    Finset.induction_on s (convexOn_const 0 convex_univ) fun a s' ha ih ↦ by
      simpa [Finset.sum_insert ha, Pi.add_def] using (hf a).add ih
  exact h Finset.univ

private lemma convexOn_sq_rewardTerm {F : Type*} [AddCommGroup F] [Module ℝ F]
    (armVec : A → EuclideanSpace ℝ (Fin d)) (r : ℝ) (act : A) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin d) × F ↦ (r - actionMeanReward armVec p.1 act) ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, actionMeanReward_def, Prod.smul_fst, Prod.fst_add,
    inner_add_right, inner_smul_right]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hnonneg : 0 ≤ a * (1 - a) *
      ((r - inner ℝ (armVec act) p.1) - (r - inner ℝ (armVec act) q.1)) ^ 2 := by positivity
  linarith [show (r - (a * inner ℝ (armVec act) p.1 + (1 - a) * inner ℝ (armVec act) q.1)) ^ 2 =
      a * (r - inner ℝ (armVec act) p.1) ^ 2 + (1 - a) * (r - inner ℝ (armVec act) q.1) ^ 2 -
        a * (1 - a) *
          ((r - inner ℝ (armVec act) p.1) - (r - inner ℝ (armVec act) q.1)) ^ 2 by ring]

private lemma quadForm_combo_diff (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef)
    (u v : Fin d → ℝ) (a : ℝ) :
    a * dotProduct u (M.mulVec u) + (1 - a) * dotProduct v (M.mulVec v) -
      dotProduct (a • u + (1 - a) • v) (M.mulVec (a • u + (1 - a) • v)) =
      a * (1 - a) * dotProduct (u - v) (M.mulVec (u - v)) := by
  have hH : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hsym : dotProduct v (M.mulVec u) = dotProduct u (M.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_sub, dotProduct_smul, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hsym]; ring

private lemma convexOn_psd_quadForm {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin d) × F ↦
      dotProduct (p.1 - x₀).ofLp (M.mulVec (p.1 - x₀).ofLp)) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  set u := (p.1 - x₀).ofLp; set v := (q.1 - x₀).ofLp
  rw [show ((a • p + (1 - a) • q).1 - x₀).ofLp = a • u + (1 - a) • v by ext i; simp [u, v]; ring]
  have hpsd : 0 ≤ dotProduct (u - v) (M.mulVec (u - v)) := by
    simpa using hM.dotProduct_mulVec_nonneg (u - v)
  linarith [quadForm_combo_diff M hM u v a, mul_nonneg (mul_nonneg ha hb) hpsd]

private lemma convexOn_priorDiffNormSq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (lam : ℝ) (lin : (EuclideanSpace ℝ (Fin d) × F) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin d) × F ↦ lam ^ 2 * ‖lin p - v₀‖ ^ 2) := by
  let aff : (EuclideanSpace ℝ (Fin d) × F) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun p ↦ lin p - v₀, linear := lin
      map_vadd' := fun p v ↦ by simp [sub_eq_add_neg]; abel }
  have hnormSq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
    simpa using TauCeti.convexOn_norm_rpow (E := EuclideanSpace ℝ (Fin d)) one_le_two
  simpa [Function.comp_def, aff, smul_eq_mul] using
    (hnormSq.comp_affineMap aff).smul (sq_nonneg lam)

/-- Convexity of the perturbed action loss $\tilde{\mathcal{L}}_1(\vartheta)$ when $w_n \ge 0$. -/
theorem perturbedActionLoss_convexOn [Fintype A] [Nonempty A] (β : ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) {weights : Fin N → ℝ} (hw : ∀ n, 0 ≤ weights n) :
    ConvexOn ℝ Set.univ (perturbedActionLoss β armVec demoActions weights) := by
  rw [show perturbedActionLoss β armVec demoActions weights = fun ϑ ↦ ∑ n : Fin N,
      ((2 * weights n) * Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b)) +
        (-2 * weights n * β) * actionMeanReward armVec ϑ (demoActions n)) from by
    ext ϑ; simp only [perturbedActionLoss_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring]
  refine convexOn_sum_fin _ fun n ↦ ?_
  have h1 : ConvexOn ℝ Set.univ (fun ϑ : EuclideanSpace ℝ (Fin d) ↦
      (2 * weights n) * Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) := by
    simpa [smul_eq_mul] using (logSumExp_convexOn β armVec).smul (mul_nonneg (by norm_num) (hw n))
  let linN : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun ϑ ↦ (-2 * weights n * β) * actionMeanReward armVec ϑ (demoActions n)
      map_add' := fun ϑ₁ ϑ₂ ↦ by simp [actionMeanReward_def, inner_add_right, mul_add]
      map_smul' := fun c ϑ ↦ by simp [actionMeanReward_def, inner_smul_right]; ring }
  exact h1.add (linN.convexOn convex_univ)

/-- Nonnegativity of $\tilde{\mathcal{L}}_1(\vartheta)$ when $w_n \ge 0$. -/
theorem perturbedActionLoss_nonneg [Fintype A] [Nonempty A] (β : ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d)) (demoActions : Fin N → A)
    {weights : Fin N → ℝ} (hw : ∀ n, 0 ≤ weights n) (ϑ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ perturbedActionLoss β armVec demoActions weights ϑ := by
  rw [perturbedActionLoss_def]
  have hsum : ∑ n : Fin N, weights n * (β * actionMeanReward armVec ϑ (demoActions n) -
      Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) ≤ 0 := by
    refine Finset.sum_nonpos fun n _ ↦ ?_
    rw [← log_softmaxExpertProb β armVec ϑ (demoActions n)]
    exact mul_nonpos_of_nonneg_of_nonpos (hw n)
      (Real.log_nonpos (softmaxExpertProb_nonneg _ _ _ _) (softmaxExpertProb_le_one _ _ _ _))
  linarith

/-- Nonnegativity of $\tilde{\mathcal{L}}_2(\theta)$. -/
theorem perturbedRewardLoss_nonneg (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
    (xi1 : Fin N → ℝ) (xi2 : Fin t → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ perturbedRewardLoss armVec demoActions demoRewards onlineActions onlineRewards xi1 xi2 θ :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of $\tilde{\mathcal{L}}_3(\theta, \vartheta)$ when $\Sigma_0^{-1} \succeq 0$. -/
theorem perturbedPriorLoss_nonneg {lam : ℝ} {invSigma0 : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : invSigma0.PosSemidef) (thetaTilde0 varthetaTilde θ ϑ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ perturbedPriorLoss lam invSigma0 thetaTilde0 varthetaTilde θ ϑ :=
  add_nonneg (mul_nonneg (sq_nonneg lam) (sq_nonneg _))
    (by simpa using hSigma.dotProduct_mulVec_nonneg (θ - thetaTilde0).ofLp)

private lemma continuous_actionMeanReward {A : Type*} {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ actionMeanReward armVec θ a) := by
  simp only [actionMeanReward_def]
  exact continuous_const.inner continuous_id

section SingleExpert

variable [Fintype A] (β lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
  (armVec : A → EuclideanSpace ℝ (Fin d))
  (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
  (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
  (weights : Fin N → ℝ) (xi1 : Fin N → ℝ) (xi2 : Fin t → ℝ)
  (thetaTilde0 varthetaTilde : EuclideanSpace ℝ (Fin d))

/-- Total Bayesian bootstrap perturbed objective $\tilde{\mathcal{L}}_1 + \tilde{\mathcal{L}}_2 +
\tilde{\mathcal{L}}_3$ (`computation.tex`, Eq. `eqn:perturb_loss`). -/
@[expose] noncomputable def perturbedTotalLoss (θ ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  perturbedActionLoss β armVec demoActions weights ϑ +
    perturbedRewardLoss armVec demoActions demoRewards onlineActions onlineRewards xi1 xi2 θ +
    perturbedPriorLoss lam invSigma0 thetaTilde0 varthetaTilde θ ϑ

lemma perturbedTotalLoss_def (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards onlineActions onlineRewards
      weights xi1 xi2 thetaTilde0 varthetaTilde θ ϑ =
      perturbedActionLoss β armVec demoActions weights ϑ +
        perturbedRewardLoss armVec demoActions demoRewards onlineActions onlineRewards xi1 xi2 θ +
        perturbedPriorLoss lam invSigma0 thetaTilde0 varthetaTilde θ ϑ := rfl

private lemma perturbedActionAndReward_convexOn [Nonempty A] (hw : ∀ n, 0 ≤ weights n) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      perturbedActionLoss β armVec demoActions weights p.2 +
        perturbedRewardLoss armVec demoActions demoRewards onlineActions onlineRewards
          xi1 xi2 p.1) := by
  have hact : ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedActionLoss β armVec demoActions weights p.2) := by
    simpa [Function.comp_def] using
      (perturbedActionLoss_convexOn β armVec demoActions hw).comp_linearMap
        (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
  have hrew1 := convexOn_sum_fin _ fun n ↦
    convexOn_sq_rewardTerm (F := EuclideanSpace ℝ (Fin d))
      armVec (demoRewards n + xi1 n) (demoActions n)
  have hrew2 := convexOn_sum_fin _ fun τ ↦
    convexOn_sq_rewardTerm (F := EuclideanSpace ℝ (Fin d))
      armVec (onlineRewards τ + xi2 τ) (onlineActions τ)
  exact hact.add (hrew1.add hrew2)

/-- Joint convexity of the Bayesian bootstrap perturbed objective $\tilde{\mathcal{L}}_1 +
\tilde{\mathcal{L}}_2 + \tilde{\mathcal{L}}_3$ in $(\theta, \vartheta)$ (`computation.tex`,
Section 5.1, Eq. `eqn:perturb_loss`) whenever $w_n \ge 0$ and $\Sigma_0^{-1} \succeq 0$. -/
theorem perturbedTotalLoss_convexOn [Nonempty A]
    (hSigma : invSigma0.PosSemidef) (hw : ∀ n, 0 ≤ weights n) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
          onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde p.1 p.2) :=
  (perturbedActionAndReward_convexOn β armVec demoActions demoRewards onlineActions
    onlineRewards weights xi1 xi2 hw).add
    ((convexOn_priorDiffNormSq lam
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) -
        LinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      varthetaTilde).add
      (convexOn_psd_quadForm (F := EuclideanSpace ℝ (Fin d)) invSigma0 hSigma thetaTilde0))

/-- Nonnegativity of `perturbedTotalLoss` when $w_n \ge 0$ and $\Sigma_0^{-1} \succeq 0$. -/
theorem perturbedTotalLoss_nonneg [Nonempty A]
    (hSigma : invSigma0.PosSemidef) (hw : ∀ n, 0 ≤ weights n)
    (θ ϑ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde θ ϑ :=
  add_nonneg (add_nonneg (perturbedActionLoss_nonneg β armVec demoActions hw ϑ)
    (perturbedRewardLoss_nonneg armVec demoActions demoRewards
      onlineActions onlineRewards xi1 xi2 θ))
    (perturbedPriorLoss_nonneg hSigma thetaTilde0 varthetaTilde θ ϑ)

private lemma posDef_quadForm_lower_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      c * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M.mulVec x.ofLp) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.eq_zero x]⟩
  · let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ dotProduct x.ofLp (M.mulVec x.ofLp)
    have hq_cont : Continuous q := (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ).dotProduct
      (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ))
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
        ⟨x₀, mem_sphere_zero_iff_norm.mpr (by simp [x₀, PiLp.norm_single])⟩ hq_cont.continuousOn
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      have hnorm := mem_sphere_zero_iff_norm.mp hu₀_mem
      have : u₀ = 0 := PiLp.ext fun i ↦ congrFun h0 i
      simp [this] at hnorm
    refine ⟨q u₀, by simpa [q] using hM.dotProduct_mulVec_pos hu₀_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmin : q u₀ ≤ q ((‖x‖⁻¹ : ℝ) • x) := hu₀_min (mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']))
      have hscale : q ((‖x‖⁻¹ : ℝ) • x) = (‖x‖⁻¹) ^ 2 * q x := by
        simp only [q, show ((‖x‖⁻¹ : ℝ) • x).ofLp = ‖x‖⁻¹ • x.ofLp from rfl,
          Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      linarith [mul_le_mul_of_nonneg_right (hscale ▸ hmin) (sq_nonneg ‖x‖),
        show (‖x‖⁻¹) ^ 2 * q x * ‖x‖ ^ 2 = q x by field_simp [hnx.ne']]

/-- Quadratic coercivity lower bound for `perturbedTotalLoss` when $\lambda \ne 0$,
$\Sigma_0^{-1} \succ 0$, and $w_n \ge 0$. -/
theorem perturbedTotalLoss_lower_bound_of_posDef [Nonempty A]
    (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) (hw : ∀ n, 0 ≤ weights n) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ ϑ : EuclideanSpace ℝ (Fin d),
      c * (‖θ - thetaTilde0‖ ^ 2 + ‖ϑ - θ - varthetaTilde‖ ^ 2) ≤
        perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
          onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde θ ϑ := by
  obtain ⟨c₀, hc₀, hquad⟩ := posDef_quadForm_lower_bound invSigma0 hSigma
  refine ⟨min c₀ (lam ^ 2), lt_min hc₀ (sq_pos_of_ne_zero hlam), fun θ ϑ ↦ ?_⟩
  have hact := perturbedActionLoss_nonneg β armVec demoActions hw ϑ
  have hrew := perturbedRewardLoss_nonneg armVec demoActions demoRewards
    onlineActions onlineRewards xi1 xi2 θ
  have h1 : min c₀ (lam ^ 2) * ‖θ - thetaTilde0‖ ^ 2 ≤
      dotProduct (θ - thetaTilde0).ofLp (invSigma0.mulVec (θ - thetaTilde0).ofLp) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hquad (θ - thetaTilde0))
  have h2 : min c₀ (lam ^ 2) * ‖ϑ - θ - varthetaTilde‖ ^ 2 ≤
      lam ^ 2 * ‖ϑ - θ - varthetaTilde‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [perturbedTotalLoss_def, perturbedPriorLoss_def]; linarith

private lemma inner_combo_sq_diff (u v : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 - ‖a • u + (1 - a) • v‖ ^ 2 =
      a * (1 - a) * ‖u - v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm v u]; ring

private lemma strictConvexOn_priorLoss (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) :
    StrictConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      perturbedPriorLoss lam invSigma0 thetaTilde0 varthetaTilde p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, perturbedPriorLoss_def]
  have hb' : b = 1 - a := by linarith
  subst hb'
  set u := p.2 - p.1 - varthetaTilde; set v := q.2 - q.1 - varthetaTilde
  set u' := (p.1 - thetaTilde0).ofLp; set v' := (q.1 - thetaTilde0).ofLp
  rw [show (a • p + (1 - a) • q).2 - (a • p + (1 - a) • q).1 - varthetaTilde =
      a • u + (1 - a) • v by ext i; simp [u, v]; ring,
    show ((a • p + (1 - a) • q).1 - thetaTilde0).ofLp = a • u' + (1 - a) • v' by
      ext i; simp [u', v']; ring]
  have hid1 : a * (lam ^ 2 * ‖u‖ ^ 2) + (1 - a) * (lam ^ 2 * ‖v‖ ^ 2) -
      lam ^ 2 * ‖a • u + (1 - a) • v‖ ^ 2 = lam ^ 2 * (a * (1 - a) * ‖u - v‖ ^ 2) := by
    linear_combination lam ^ 2 * inner_combo_sq_diff u v a
  have hid2 := quadForm_combo_diff invSigma0 hSigma.posSemidef u' v' a
  have hqnn : 0 ≤ dotProduct (u' - v') (invSigma0.mulVec (u' - v')) := by
    simpa using hSigma.posSemidef.dotProduct_mulVec_nonneg (u' - v')
  have hpos : 0 < lam ^ 2 * (a * (1 - a) * ‖u - v‖ ^ 2) +
      a * (1 - a) * dotProduct (u' - v') (invSigma0.mulVec (u' - v')) := by
    by_cases h1 : p.1 = q.1
    · have huv : u - v ≠ 0 := fun h0 ↦ hpq (Prod.ext h1
        (sub_eq_zero.mp (by simpa [u, v, h1] using h0)))
      have hpos1 : 0 < lam ^ 2 * (a * (1 - a) * ‖u - v‖ ^ 2) :=
        mul_pos (sq_pos_of_ne_zero hlam)
          (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr huv)))
      linarith [mul_nonneg (mul_nonneg ha.le hb.le) hqnn]
    · have hu' : u' - v' ≠ 0 := fun h0 ↦ h1 (by
        ext i; have hi := congrFun h0 i
        simp only [u', v', Pi.sub_apply, PiLp.sub_apply, Pi.zero_apply] at hi; linarith)
      have hpos2 : 0 < a * (1 - a) * dotProduct (u' - v') (invSigma0.mulVec (u' - v')) :=
        mul_pos (mul_pos ha hb) (by simpa using hSigma.dotProduct_mulVec_pos hu')
      linarith [show 0 ≤ lam ^ 2 * (a * (1 - a) * ‖u - v‖ ^ 2) by positivity]
  linarith

/-- Strict joint convexity of `perturbedTotalLoss` in $(\theta, \vartheta)$ (`computation.tex`,
Eq. `eqn:perturb_loss`) when $\lambda \ne 0$, $\Sigma_0^{-1} \succ 0$, and $w_n \ge 0$. -/
theorem perturbedTotalLoss_strictConvexOn [Nonempty A]
    (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) (hw : ∀ n, 0 ≤ weights n) :
    StrictConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
          onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde p.1 p.2) :=
  (perturbedActionAndReward_convexOn β armVec demoActions demoRewards onlineActions
    onlineRewards weights xi1 xi2 hw).add_strictConvexOn
    (strictConvexOn_priorLoss lam invSigma0 thetaTilde0 varthetaTilde hlam hSigma)

/-- Continuity of the joint Bayesian bootstrap perturbed objective `perturbedTotalLoss` on
$\mathbb{R}^d \times \mathbb{R}^d$ (`computation.tex`, Eq. `eqn:perturb_loss`). -/
theorem perturbedTotalLoss_continuous :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
          onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde p.1 p.2) := by
  have hmean := continuous_actionMeanReward armVec
  have hlog : Continuous (fun ϑ : EuclideanSpace ℝ (Fin d) ↦
      Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b))) := by
    rcases isEmpty_or_nonempty A with hA | hA
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact continuous_const
    · have hexp : Continuous (fun ϑ : EuclideanSpace ℝ (Fin d) ↦
          ∑ b : A, Real.exp (β * actionMeanReward armVec ϑ b)) := by
        fun_prop
      refine Continuous.log hexp ?_
      intro ϑ
      exact (softmaxExpertProb_denom_pos β armVec ϑ).ne'
  have hact : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedActionLoss β armVec demoActions weights p.2) := by
    simp only [perturbedActionLoss_def]
    have hlog2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec p.2 b))) :=
      hlog.comp continuous_snd
    fun_prop
  have hrew : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedRewardLoss armVec demoActions demoRewards onlineActions onlineRewards
          xi1 xi2 p.1) := by
    simp only [perturbedRewardLoss_def]
    fun_prop
  have hprior : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedPriorLoss lam invSigma0 thetaTilde0 varthetaTilde p.1 p.2) := by
    simp only [perturbedPriorLoss_def]
    have hdiff1 : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (p.1 - thetaTilde0).ofLp) :=
      (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ).comp (continuous_fst.sub continuous_const)
    have hdiff2 : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.2 - p.1 - varthetaTilde) :=
      (continuous_snd.sub continuous_fst).sub continuous_const
    exact (continuous_const.mul (hdiff2.norm.pow 2)).add
      (hdiff1.dotProduct (continuous_const.matrix_mulVec hdiff1))
  simp only [perturbedTotalLoss_def]
  exact (hact.add hrew).add hprior

/-- Existence and uniqueness of the global minimizer of `perturbedTotalLoss`
(`computation.tex`, Eq. `eqn:perturb_loss`) when $\lambda \ne 0$, $\Sigma_0^{-1} \succ 0$, and
$w_n \ge 0$. -/
theorem existsUnique_isMinOn_perturbedTotalLoss [Nonempty A]
    (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) (hw : ∀ n, 0 ≤ weights n) :
    ∃! p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      IsMinOn (fun q ↦ perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
        onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde q.1 q.2)
        Set.univ p := by
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde q.1 q.2
  obtain ⟨c, hc, hbound⟩ := perturbedTotalLoss_lower_bound_of_posDef β lam invSigma0 armVec
    demoActions demoRewards onlineActions onlineRewards weights xi1 xi2
    thetaTilde0 varthetaTilde hlam hSigma hw
  let p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (thetaTilde0, thetaTilde0 + varthetaTilde)
  let M : ℝ := f p₀
  let R : ℝ := max 1 ((M + 1) / c)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hcR2 : M < c * R ^ 2 := by
    have hR_le_sq : R ≤ R ^ 2 := by nlinarith
    have hMc : (M + 1) / c ≤ R := le_max_right 1 _
    have hM1 : M + 1 ≤ c * R := (div_le_iff₀' hc).mp hMc
    have hcR : c * R ≤ c * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_sq hc.le
    linarith
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall thetaTilde0 R ×ˢ
      Metric.closedBall (thetaTilde0 + varthetaTilde) (2 * R)
  have hp₀_mem : p₀ ∈ S := by
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · simpa [p₀] using hR_pos.le
    · simpa [p₀] using mul_nonneg zero_le_two hR_pos.le
  have hS_compact : IsCompact S :=
    (isCompact_closedBall thetaTilde0 R).prod
      (isCompact_closedBall (thetaTilde0 + varthetaTilde) (2 * R))
  have hcont : Continuous f :=
    perturbedTotalLoss_continuous β lam invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    hS_compact.exists_isMinOn ⟨p₀, hp₀_mem⟩ hcont.continuousOn
  have hpStar_le_M : f pStar ≤ M := hpStar_min hp₀_mem
  have hpStar_global : IsMinOn f Set.univ pStar := by
    intro q _
    by_cases hq : q ∈ S
    · exact hpStar_min hq
    · have hnorm_gt : R < ‖q.1 - thetaTilde0‖ ∨ R < ‖q.2 - q.1 - varthetaTilde‖ := by
        by_contra hle
        push Not at hle
        apply hq
        refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
        · simpa [dist_eq_norm] using hle.1
        · rw [dist_eq_norm, show q.2 - (thetaTilde0 + varthetaTilde) =
              (q.2 - q.1 - varthetaTilde) + (q.1 - thetaTilde0) by abel]
          exact (norm_add_le _ _).trans (by linarith [hle.1, hle.2])
      have hR2_lt : R ^ 2 < ‖q.1 - thetaTilde0‖ ^ 2 + ‖q.2 - q.1 - varthetaTilde‖ ^ 2 := by
        rcases hnorm_gt with h1 | h2
        · have hsq : R ^ 2 < ‖q.1 - thetaTilde0‖ ^ 2 := by
            nlinarith [norm_nonneg (q.1 - thetaTilde0)]
          linarith [sq_nonneg ‖q.2 - q.1 - varthetaTilde‖]
        · have hsq : R ^ 2 < ‖q.2 - q.1 - varthetaTilde‖ ^ 2 := by
            nlinarith [norm_nonneg (q.2 - q.1 - varthetaTilde)]
          linarith [sq_nonneg ‖q.1 - thetaTilde0‖]
      have hM_lt_fq : M < f q := by
        have h1 : c * R ^ 2 <
            c * (‖q.1 - thetaTilde0‖ ^ 2 + ‖q.2 - q.1 - varthetaTilde‖ ^ 2) :=
          mul_lt_mul_of_pos_left hR2_lt hc
        exact hcR2.trans (h1.trans_le (hbound q.1 q.2))
      exact hpStar_le_M.trans hM_lt_fq.le
  refine ⟨pStar, hpStar_global, fun q hq ↦ ?_⟩
  by_contra hne
  have hstrict := perturbedTotalLoss_strictConvexOn β lam invSigma0 armVec demoActions demoRewards
    onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde hlam hSigma hw
  have hmid := hstrict.2 (Set.mem_univ q) (Set.mem_univ pStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hq_le_pStar : f q ≤ f pStar := hq (Set.mem_univ pStar)
  have hpStar_le_q : f pStar ≤ f q := hpStar_global (Set.mem_univ q)
  have hpStar_le_mid : f pStar ≤ f ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pStar) :=
    hpStar_global (Set.mem_univ _)
  simp only [smul_eq_mul] at hmid
  linarith

end SingleExpert

section MultiExpert

variable [Fintype A] {J : ℕ} {N : Fin J → ℕ}
  (β lam : Fin J → ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
  (armVec : A → EuclideanSpace ℝ (Fin d))
  (demoActions : ∀ j : Fin J, Fin (N j) → A) (demoRewards : ∀ j : Fin J, Fin (N j) → ℝ)
  (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
  (weights : ∀ j : Fin J, Fin (N j) → ℝ) (xi1 : ∀ j : Fin J, Fin (N j) → ℝ) (xi2 : Fin t → ℝ)
  (thetaTilde0 : EuclideanSpace ℝ (Fin d)) (varthetaTilde : Fin J → EuclideanSpace ℝ (Fin d))

/-- Multi-expert perturbed Bayesian bootstrap loss (`computation.tex`, Section 5.1, Remark 2) for
$J$ experts with competence parameters $(\beta_j, \lambda_j)$, knowledge parameters $\vartheta_j$,
and dataset sizes $N_j$. -/
@[expose] noncomputable def multiExpertPerturbedLoss
    (θ : EuclideanSpace ℝ (Fin d)) (ϑ : Fin J → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin J, perturbedActionLoss (β j) armVec (demoActions j) (weights j) (ϑ j)) +
    ((∑ j : Fin J, ∑ n : Fin (N j),
        (demoRewards j n + xi1 j n - actionMeanReward armVec θ (demoActions j n)) ^ 2) +
      ∑ τ : Fin t, (onlineRewards τ + xi2 τ - actionMeanReward armVec θ (onlineActions τ)) ^ 2) +
    ((∑ j : Fin J, (lam j) ^ 2 * ‖ϑ j - θ - varthetaTilde j‖ ^ 2) +
      dotProduct (θ - thetaTilde0).ofLp (invSigma0.mulVec (θ - thetaTilde0).ofLp))

lemma multiExpertPerturbedLoss_def
    (θ : EuclideanSpace ℝ (Fin d)) (ϑ : Fin J → EuclideanSpace ℝ (Fin d)) :
    multiExpertPerturbedLoss β lam invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde θ ϑ =
      (∑ j : Fin J, perturbedActionLoss (β j) armVec (demoActions j) (weights j) (ϑ j)) +
        ((∑ j : Fin J, ∑ n : Fin (N j),
            (demoRewards j n + xi1 j n - actionMeanReward armVec θ (demoActions j n)) ^ 2) +
          ∑ τ : Fin t,
            (onlineRewards τ + xi2 τ - actionMeanReward armVec θ (onlineActions τ)) ^ 2) +
        ((∑ j : Fin J, (lam j) ^ 2 * ‖ϑ j - θ - varthetaTilde j‖ ^ 2) +
          dotProduct (θ - thetaTilde0).ofLp (invSigma0.mulVec (θ - thetaTilde0).ofLp)) := rfl

/-- Joint convexity of the multi-expert perturbed loss in $(\theta, (\vartheta_j)_{j=1}^J)$
(`computation.tex`, Section 5.1, Remark 2) when $w_{j,n} \ge 0$ and $\Sigma_0^{-1} \succeq 0$. -/
theorem multiExpertPerturbedLoss_convexOn [Nonempty A]
    (hSigma : invSigma0.PosSemidef) (hw : ∀ j n, 0 ≤ weights j n) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin J → EuclideanSpace ℝ (Fin d)) ↦
        multiExpertPerturbedLoss β lam invSigma0 armVec demoActions demoRewards
          onlineActions onlineRewards weights xi1 xi2 thetaTilde0 varthetaTilde p.1 p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hact := convexOn_sum_fin _ fun j ↦ by
    let projJ : (E × (Fin J → E)) →ₗ[ℝ] E :=
      (LinearMap.proj j).comp (LinearMap.snd ℝ E (Fin J → E))
    simpa [Function.comp_def, projJ] using
      (perturbedActionLoss_convexOn (β j) armVec (demoActions j) (hw j)).comp_linearMap projJ
  have hrew1 := convexOn_sum_fin _ fun j ↦ convexOn_sum_fin _ fun n ↦
    convexOn_sq_rewardTerm (F := Fin J → E) armVec (demoRewards j n + xi1 j n) (demoActions j n)
  have hrew2 := convexOn_sum_fin _ fun τ ↦
    convexOn_sq_rewardTerm (F := Fin J → E) armVec (onlineRewards τ + xi2 τ) (onlineActions τ)
  have hprior1 := convexOn_sum_fin _ fun j ↦ convexOn_priorDiffNormSq (lam j)
    ((LinearMap.proj j).comp (LinearMap.snd ℝ E (Fin J → E)) - LinearMap.fst ℝ E (Fin J → E))
    (varthetaTilde j)
  exact (hact.add (hrew1.add hrew2)).add
    (hprior1.add (convexOn_psd_quadForm (F := Fin J → E) invSigma0 hSigma thetaTilde0))

end MultiExpert

end PerturbedLossAndConvexity

section CompetenceAndApproxITS

variable {A : Type*} [Fintype A] {d N : ℕ}

/-- Maximum likelihood negative log-likelihood objective for estimating deliberateness $\beta$
given the regularized least-squares estimate $\hat{\vartheta}^{\mathrm{LS}}$ (`computation.tex`,
Section 5.2, Method 1). -/
@[expose] noncomputable def betaMLENegLogLik (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (varthetaLS : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℝ :=
  -∑ n : Fin N, (β * actionMeanReward armVec varthetaLS (demoActions n) -
    Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec varthetaLS b)))

lemma betaMLENegLogLik_def (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (varthetaLS : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    betaMLENegLogLik armVec demoActions varthetaLS β =
      -∑ n : Fin N, (β * actionMeanReward armVec varthetaLS (demoActions n) -
        Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec varthetaLS b))) := rfl

/-- Convexity in $\beta$ of the MLE negative log-likelihood objective (`computation.tex`,
Section 5.2, Method 1). -/
theorem betaMLENegLogLik_convexOn [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (varthetaLS : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (betaMLENegLogLik armVec demoActions varthetaLS) := by
  rw [show betaMLENegLogLik armVec demoActions varthetaLS = fun β ↦ ∑ n : Fin N,
      (Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec varthetaLS b)) +
        (-actionMeanReward armVec varthetaLS (demoActions n)) * β) from by
    ext β; simp only [betaMLENegLogLik_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring]
  refine convexOn_sum_fin _ fun n ↦ ?_
  let ray := LinearMap.toSpanSingleton ℝ (A → ℝ) (fun b ↦ actionMeanReward armVec varthetaLS b)
  let linN := LinearMap.toSpanSingleton ℝ ℝ (-actionMeanReward armVec varthetaLS (demoActions n))
  have hlog : ConvexOn ℝ Set.univ
      (fun β : ℝ ↦ Real.log (∑ b : A, Real.exp (β * actionMeanReward armVec varthetaLS b))) := by
    simpa [Function.comp_def, Finset.logSumExp_def, ray, smul_eq_mul] using
      (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := A))).comp_linearMap ray
  have hlin : ConvexOn ℝ Set.univ
      (fun β : ℝ ↦ (-actionMeanReward armVec varthetaLS (demoActions n)) * β) := by
    convert linN.convexOn convex_univ using 1
    ext β
    simp [linN, mul_comm]
  exact hlog.add hlin

/-- Entropy-based estimator $\hat{\beta} = c_0 / \mathcal{H}(\mu_A)$ for deliberateness
(`computation.tex`, Section 5.2, Method 2), where $\mathcal{H}(\mu_A) = -\sum_{a \in \mathcal{A}}
\mu_A(a) \log \mu_A(a)$. -/
@[expose] noncomputable def betaEntropyEstimate (c0 : ℝ) (muA : A → ℝ) : ℝ :=
  c0 / (-∑ a : A, muA a * Real.log (muA a))

lemma betaEntropyEstimate_def (c0 : ℝ) (muA : A → ℝ) :
    betaEntropyEstimate c0 muA = c0 / (-∑ a : A, muA a * Real.log (muA a)) := rfl

/-- Positivity of the entropy-based $\beta$ estimator when $c_0 > 0$ and
$\mathcal{H}(\mu_A) > 0$. -/
theorem betaEntropyEstimate_pos {c0 : ℝ} {muA : A → ℝ} (hc0 : 0 < c0)
    (hH : 0 < -∑ a : A, muA a * Real.log (muA a)) :
    0 < betaEntropyEstimate c0 muA := div_pos hc0 hH

section EmpiricalActionDist

/-- Empirical action distribution $\mu_A(a) = \frac{1}{N} \sum_{n=1}^N \mathbf{1}\{\bar{A}_n = a\}$
of the offline demonstration dataset (`computation.tex`, Section 5.2, Method 2). -/
@[expose] noncomputable def empiricalActionDist {A : Type*} {N : ℕ} [DecidableEq A]
    (demoActions : Fin N → A) (a : A) : ℝ :=
  ((Finset.univ.filter fun n ↦ demoActions n = a).card : ℝ) / (N : ℝ)

omit [Fintype A] in
lemma empiricalActionDist_def [DecidableEq A] (demoActions : Fin N → A) (a : A) :
    empiricalActionDist demoActions a =
      ((Finset.univ.filter fun n ↦ demoActions n = a).card : ℝ) / (N : ℝ) := rfl

omit [Fintype A] in
/-- Nonnegativity of the empirical action distribution $\mu_A$. -/
theorem empiricalActionDist_nonneg [DecidableEq A] (demoActions : Fin N → A) (a : A) :
    0 ≤ empiricalActionDist demoActions a := by
  rw [empiricalActionDist_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Fintype A] in
/-- Upper bound $\mu_A(a) \le 1$ on the empirical action distribution. -/
theorem empiricalActionDist_le_one [DecidableEq A] (demoActions : Fin N → A) (a : A) :
    empiricalActionDist demoActions a ≤ 1 := by
  rw [empiricalActionDist_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact Nat.cast_le.mpr
      ((Finset.card_le_univ _).trans_eq (by simp))

/-- Normalization $\sum_{a \in \mathcal{A}} \mu_A(a) = 1$ of the empirical action distribution
when $N > 0$ (`computation.tex`, Section 5.2, Method 2). -/
theorem empiricalActionDist_sum_eq_one [DecidableEq A] (hN : 0 < N) (demoActions : Fin N → A) :
    ∑ a : A, empiricalActionDist demoActions a = 1 := by
  simp only [empiricalActionDist_def, ← Finset.sum_div]
  have hcard : ∑ a : A, ((Finset.univ.filter fun n : Fin N ↦ demoActions n = a).card : ℝ) =
      (N : ℝ) := by
    have hnat : ∑ a : A, (Finset.univ.filter fun n : Fin N ↦ demoActions n = a).card = N := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    exact_mod_cast hnat
  rw [hcard]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

/-- Strict positivity of the Shannon entropy $\mathcal{H}(\mu_A) > 0$ of the empirical action
distribution whenever at least two distinct demonstration actions appear (`computation.tex`,
Section 5.2, Method 2). -/
theorem empiricalActionDist_entropy_pos [DecidableEq A] (demoActions : Fin N → A)
    (hdiff : ∃ n₁ n₂, demoActions n₁ ≠ demoActions n₂) :
    0 < -∑ a : A,
      empiricalActionDist demoActions a * Real.log (empiricalActionDist demoActions a) := by
  obtain ⟨n₁, n₂, hne⟩ := hdiff
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) n₁.isLt
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a₁ : A := demoActions n₁
  have hterm_nonpos : ∀ a : A,
      empiricalActionDist demoActions a * Real.log (empiricalActionDist demoActions a) ≤ 0 := by
    intro a
    rcases eq_or_lt_of_le (empiricalActionDist_nonneg demoActions a) with ha0 | ha_pos
    · simp [← ha0]
    · exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le
        (Real.log_nonpos ha_pos.le (empiricalActionDist_le_one demoActions a))
  have ha₁_pos : 0 < empiricalActionDist demoActions a₁ := by
    rw [empiricalActionDist_def]
    refine div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨n₁, ?_⟩)) hNR
    simp [a₁]
  have ha₁_lt_one : empiricalActionDist demoActions a₁ < 1 := by
    rw [empiricalActionDist_def, div_lt_one hNR]
    have hssub : (Finset.univ.filter fun n : Fin N ↦ demoActions n = a₁) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have hmem : n₂ ∈ Finset.univ.filter fun n : Fin N ↦ demoActions n = a₁ := by
        rw [heq]; exact Finset.mem_univ n₂
      exact hne ((Finset.mem_filter.mp hmem).2.symm)
    have hcard_lt : (Finset.univ.filter fun n : Fin N ↦ demoActions n = a₁).card < N := by
      simpa using Finset.card_lt_card hssub
    exact Nat.cast_lt.mpr hcard_lt
  have ha₁_neg :
      empiricalActionDist demoActions a₁ * Real.log (empiricalActionDist demoActions a₁) < 0 :=
    mul_neg_of_pos_of_neg ha₁_pos (Real.log_neg ha₁_pos ha₁_lt_one)
  have hsum_neg :
      ∑ a : A, empiricalActionDist demoActions a * Real.log (empiricalActionDist demoActions a) <
        0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a ↦ empiricalActionDist demoActions a * Real.log (empiricalActionDist demoActions a))
      (Finset.mem_univ a₁)
    have hrest :
        ∑ a ∈ Finset.univ.erase a₁,
          empiricalActionDist demoActions a * Real.log (empiricalActionDist demoActions a) ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ hterm_nonpos a
    linarith
  exact neg_pos.mpr hsum_neg

/-- Positivity of the entropy-based deliberateness estimate
`betaEntropyEstimate c0 (empiricalActionDist demoActions)` when $c_0 > 0$ and the offline
demonstrations contain at least two distinct actions (`computation.tex`, Section 5.2, Method 2). -/
theorem betaEntropyEstimate_empiricalActionDist_pos [DecidableEq A] {c0 : ℝ} (hc0 : 0 < c0)
    (demoActions : Fin N → A) (hdiff : ∃ n₁ n₂, demoActions n₁ ≠ demoActions n₂) :
    0 < betaEntropyEstimate c0 (empiricalActionDist demoActions) :=
  betaEntropyEstimate_pos hc0 (empiricalActionDist_entropy_pos demoActions hdiff)

end EmpiricalActionDist

/-- Greedy action selection $A_t = \arg\max_{a \in \mathcal{A}} a^\top \hat{\theta}_t$ in
Algorithm 1 (`computation.tex`, `alg:uncertainty`, Line 6). -/
@[expose] noncomputable def approxITSStep [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (hatTheta : EuclideanSpace ℝ (Fin d)) : A :=
  (Finset.exists_max_image Finset.univ (actionMeanReward armVec hatTheta)
    Finset.univ_nonempty).choose

lemma approxITSStep_def [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (hatTheta : EuclideanSpace ℝ (Fin d)) :
    approxITSStep armVec hatTheta = (Finset.exists_max_image Finset.univ
      (actionMeanReward armVec hatTheta) Finset.univ_nonempty).choose := rfl

/-- Optimality of the greedy action chosen at each step of Algorithm 1 (`computation.tex`,
`alg:uncertainty`, Line 6). -/
theorem approxITSStep_optimal [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (hatTheta : EuclideanSpace ℝ (Fin d)) (a : A) :
    actionMeanReward armVec hatTheta a ≤
      actionMeanReward armVec hatTheta (approxITSStep armVec hatTheta) :=
  (Finset.exists_max_image Finset.univ (actionMeanReward armVec hatTheta)
    Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

/-- Horizon-$T$ rollout of Approximate iTS (`computation.tex`, Algorithm 1, `alg:uncertainty`),
iteratively solving Eq. `eqn:perturb_loss` via `solvePerturbed`, selecting greedy actions via
`approxITSStep`, and recording realized rewards via `observeReward`. -/
@[expose] noncomputable def approxITSRun [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (solvePerturbed : ∀ t : ℕ, (Fin t → A) → (Fin t → ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (observeReward : ℕ → A → ℝ) : (T : ℕ) → (Fin T → A) × (Fin T → ℝ)
  | 0 => (Fin.elim0, Fin.elim0)
  | T + 1 =>
      let prev := approxITSRun armVec solvePerturbed observeReward T
      let aNext := approxITSStep armVec (solvePerturbed T prev.1 prev.2).1
      (Fin.snoc prev.1 aNext, Fin.snoc prev.2 (observeReward T aNext))

@[simp] lemma approxITSRun_zero [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (solvePerturbed : ∀ t : ℕ, (Fin t → A) → (Fin t → ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (observeReward : ℕ → A → ℝ) :
    approxITSRun armVec solvePerturbed observeReward 0 = (Fin.elim0, Fin.elim0) := rfl

lemma approxITSRun_succ [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (solvePerturbed : ∀ t : ℕ, (Fin t → A) → (Fin t → ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (observeReward : ℕ → A → ℝ) (T : ℕ) :
    approxITSRun armVec solvePerturbed observeReward (T + 1) =
      let prev := approxITSRun armVec solvePerturbed observeReward T
      let aNext := approxITSStep armVec (solvePerturbed T prev.1 prev.2).1
      (Fin.snoc prev.1 aNext, Fin.snoc prev.2 (observeReward T aNext)) := rfl

private lemma approxITSRun_prefix [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (solvePerturbed : ∀ t : ℕ, (Fin t → A) → (Fin t → ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (observeReward : ℕ → A → ℝ) :
    ∀ {t T : ℕ} (ht : t ≤ T) (i : Fin t),
      (approxITSRun armVec solvePerturbed observeReward T).1 ⟨i.1, i.2.trans_le ht⟩ =
        (approxITSRun armVec solvePerturbed observeReward t).1 i ∧
      (approxITSRun armVec solvePerturbed observeReward T).2 ⟨i.1, i.2.trans_le ht⟩ =
        (approxITSRun armVec solvePerturbed observeReward t).2 i := by
  intro t T
  induction T with
  | zero =>
    intro ht i
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    exact Fin.elim0 i
  | succ T ih =>
    intro ht i
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · have htT : t ≤ T := Nat.lt_succ_iff.mp hlt
      let j : Fin T := ⟨i.1, i.2.trans_le htT⟩
      have hj : j.castSucc = ⟨i.1, i.2.trans_le ht⟩ := Fin.ext rfl
      rw [← hj, approxITSRun_succ]
      dsimp only
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ih htT i

private lemma approxITSRun_step_eq [Nonempty A] (armVec : A → EuclideanSpace ℝ (Fin d))
    (solvePerturbed : ∀ t : ℕ, (Fin t → A) → (Fin t → ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (observeReward : ℕ → A → ℝ) {t T : ℕ} (ht : t < T) :
    (approxITSRun armVec solvePerturbed observeReward T).1 ⟨t, ht⟩ =
      approxITSStep armVec (solvePerturbed t
        (approxITSRun armVec solvePerturbed observeReward t).1
        (approxITSRun armVec solvePerturbed observeReward t).2).1 ∧
    (approxITSRun armVec solvePerturbed observeReward T).2 ⟨t, ht⟩ =
      observeReward t ((approxITSRun armVec solvePerturbed observeReward T).1 ⟨t, ht⟩) := by
  have hpre := approxITSRun_prefix armVec solvePerturbed observeReward
    (Nat.succ_le_of_lt ht) (Fin.last t)
  have hidx : (⟨(Fin.last t).1, (Fin.last t).2.trans_le (Nat.succ_le_of_lt ht)⟩ : Fin T) =
      ⟨t, ht⟩ := Fin.ext rfl
  rw [hidx] at hpre
  rw [hpre.1, hpre.2, approxITSRun_succ]
  dsimp only
  rw [Fin.snoc_last, Fin.snoc_last]
  exact ⟨rfl, rfl⟩

/-- Unique global minimizer of `perturbedTotalLoss` at round `t` (`computation.tex`, Eq.
`eqn:perturb_loss`, Algorithm 1 Line 5), obtained by `Classical.choose` on
`existsUnique_isMinOn_perturbedTotalLoss`. -/
@[expose] noncomputable def perturbedTotalLossSolver [Nonempty A]
    (β lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (weights : ℕ → Fin N → ℝ) (xi1 : ℕ → Fin N → ℝ) (xi2 : ∀ t : ℕ, Fin t → ℝ)
    (thetaTilde0 varthetaTilde : ℕ → EuclideanSpace ℝ (Fin d))
    (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) (hw : ∀ t n, 0 ≤ weights t n)
    (t : ℕ) (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  Classical.choose
    (existsUnique_isMinOn_perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards (weights t) (xi1 t) (xi2 t)
      (thetaTilde0 t) (varthetaTilde t) hlam hSigma (hw t)).exists

lemma perturbedTotalLossSolver_def [Nonempty A]
    (β lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (weights : ℕ → Fin N → ℝ) (xi1 : ℕ → Fin N → ℝ) (xi2 : ∀ t : ℕ, Fin t → ℝ)
    (thetaTilde0 varthetaTilde : ℕ → EuclideanSpace ℝ (Fin d))
    (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) (hw : ∀ t n, 0 ≤ weights t n)
    (t : ℕ) (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ) :
    perturbedTotalLossSolver β lam invSigma0 armVec demoActions demoRewards
      weights xi1 xi2 thetaTilde0 varthetaTilde hlam hSigma hw t onlineActions onlineRewards =
      Classical.choose
        (existsUnique_isMinOn_perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
          onlineActions onlineRewards (weights t) (xi1 t) (xi2 t)
          (thetaTilde0 t) (varthetaTilde t) hlam hSigma (hw t)).exists := rfl

/-- Optimality of `perturbedTotalLossSolver` as a global minimizer of `perturbedTotalLoss`
on `Set.univ` (`computation.tex`, Eq. `eqn:perturb_loss`). -/
theorem perturbedTotalLossSolver_isMinOn [Nonempty A]
    (β lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (weights : ℕ → Fin N → ℝ) (xi1 : ℕ → Fin N → ℝ) (xi2 : ∀ t : ℕ, Fin t → ℝ)
    (thetaTilde0 varthetaTilde : ℕ → EuclideanSpace ℝ (Fin d))
    (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) (hw : ∀ t n, 0 ≤ weights t n)
    (t : ℕ) (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ) :
    IsMinOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
          onlineActions onlineRewards (weights t) (xi1 t) (xi2 t)
          (thetaTilde0 t) (varthetaTilde t) q.1 q.2)
      Set.univ
      (perturbedTotalLossSolver β lam invSigma0 armVec demoActions demoRewards
        weights xi1 xi2 thetaTilde0 varthetaTilde hlam hSigma hw
        t onlineActions onlineRewards) :=
  Classical.choose_spec
    (existsUnique_isMinOn_perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
      onlineActions onlineRewards (weights t) (xi1 t) (xi2 t)
      (thetaTilde0 t) (varthetaTilde t) hlam hSigma (hw t)).exists

/-- Uniqueness of the global minimizer returned by `perturbedTotalLossSolver`
(`computation.tex`, Eq. `eqn:perturb_loss`). -/
theorem perturbedTotalLossSolver_unique [Nonempty A]
    (β lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (weights : ℕ → Fin N → ℝ) (xi1 : ℕ → Fin N → ℝ) (xi2 : ∀ t : ℕ, Fin t → ℝ)
    (thetaTilde0 varthetaTilde : ℕ → EuclideanSpace ℝ (Fin d))
    (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) (hw : ∀ t n, 0 ≤ weights t n)
    (t : ℕ) (onlineActions : Fin t → A) (onlineRewards : Fin t → ℝ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hq : IsMinOn
      (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
          onlineActions onlineRewards (weights t) (xi1 t) (xi2 t)
          (thetaTilde0 t) (varthetaTilde t) r.1 r.2)
      Set.univ q) :
    q = perturbedTotalLossSolver β lam invSigma0 armVec demoActions demoRewards
      weights xi1 xi2 thetaTilde0 varthetaTilde hlam hSigma hw
      t onlineActions onlineRewards :=
  (existsUnique_isMinOn_perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
    onlineActions onlineRewards (weights t) (xi1 t) (xi2 t)
    (thetaTilde0 t) (varthetaTilde t) hlam hSigma (hw t)).unique
    hq (perturbedTotalLossSolver_isMinOn β lam invSigma0 armVec demoActions demoRewards
      weights xi1 xi2 thetaTilde0 varthetaTilde hlam hSigma hw
      t onlineActions onlineRewards)

/-- Specification of `approxITSRun` instantiated with `perturbedTotalLossSolver`
(`computation.tex`, Algorithm 1, `alg:uncertainty`): at every step `t < T`, using the length-`t`
online history prefix `(actions, rewards)` produced by the rollout, the iterate
$(\hat{\theta}_t, \hat{\vartheta}_t)$ is the unique global minimizer of `perturbedTotalLoss` on
`Set.univ`, the selected action $A_t$ attains $\max_{a \in \mathcal{A}} a^\top \hat{\theta}_t$,
and the recorded reward equals `observeReward t A_t`. -/
theorem approxITSRun_perturbedTotalLoss_spec [Nonempty A]
    (β lam : ℝ) (invSigma0 : Matrix (Fin d) (Fin d) ℝ)
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (demoActions : Fin N → A) (demoRewards : Fin N → ℝ)
    (weights : ℕ → Fin N → ℝ) (xi1 : ℕ → Fin N → ℝ) (xi2 : ∀ t : ℕ, Fin t → ℝ)
    (thetaTilde0 varthetaTilde : ℕ → EuclideanSpace ℝ (Fin d))
    (hlam : lam ≠ 0) (hSigma : invSigma0.PosDef) (hw : ∀ t n, 0 ≤ weights t n)
    (observeReward : ℕ → A → ℝ) (T : ℕ) :
    let solver := perturbedTotalLossSolver β lam invSigma0 armVec demoActions demoRewards
      weights xi1 xi2 thetaTilde0 varthetaTilde hlam hSigma hw
    let run := approxITSRun armVec solver observeReward T
    ∀ (t : ℕ) (ht : t < T),
      let histActions : Fin t → A := fun i ↦ run.1 ⟨i.1, i.2.trans ht⟩
      let histRewards : Fin t → ℝ := fun i ↦ run.2 ⟨i.1, i.2.trans ht⟩
      let iterate := solver t histActions histRewards
      IsMinOn
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
            histActions histRewards (weights t) (xi1 t) (xi2 t)
            (thetaTilde0 t) (varthetaTilde t) q.1 q.2)
        Set.univ iterate ∧
      (∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        IsMinOn
          (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            perturbedTotalLoss β lam invSigma0 armVec demoActions demoRewards
              histActions histRewards (weights t) (xi1 t) (xi2 t)
              (thetaTilde0 t) (varthetaTilde t) r.1 r.2)
          Set.univ q → q = iterate) ∧
      (∀ a : A, actionMeanReward armVec iterate.1 a ≤
        actionMeanReward armVec iterate.1 (run.1 ⟨t, ht⟩)) ∧
      run.2 ⟨t, ht⟩ = observeReward t (run.1 ⟨t, ht⟩) := by
  intro solver run t ht histActions histRewards iterate
  have hhist1 : histActions = (approxITSRun armVec solver observeReward t).1 := by
    ext i
    exact (approxITSRun_prefix armVec solver observeReward ht.le i).1
  have hhist2 : histRewards = (approxITSRun armVec solver observeReward t).2 := by
    ext i
    exact (approxITSRun_prefix armVec solver observeReward ht.le i).2
  have hstep := approxITSRun_step_eq armVec solver observeReward ht
  refine ⟨perturbedTotalLossSolver_isMinOn β lam invSigma0 armVec demoActions demoRewards
      weights xi1 xi2 thetaTilde0 varthetaTilde hlam hSigma hw t histActions histRewards,
    fun q hq ↦ perturbedTotalLossSolver_unique β lam invSigma0 armVec demoActions demoRewards
      weights xi1 xi2 thetaTilde0 varthetaTilde hlam hSigma hw t histActions histRewards q hq,
    fun a ↦ ?_, hstep.2⟩
  rw [hstep.1, ← hhist1, ← hhist2]
  exact approxITSStep_optimal armVec iterate.1 a

end CompetenceAndApproxITS

end Papers.arxiv_2302_03319
