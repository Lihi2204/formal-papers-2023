module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipankar Das, "A Model of Competitive
   Assortment Planning Algorithm", arXiv:2307.09479 (v1), https://arxiv.org/abs/2307.09479.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Pairwise
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Competitive Assortment Planning (`arXiv:2307.09479v1`)

This module defines the shared mathematical objects, predicates, and APIs for Dipankar Das,
*A Model of Competitive Assortment Planning Algorithm* (`arXiv:2307.09479v1`), under standard
Lean axioms.

## Main declarations

* Outside option and search costs: `outsideQuality`, `outsidePrice`, `outsideSearchCost`,
  `IsSearchCost`, `IsSearchCostOneIndexed`, `linearSearchCost`.
* Customer valuation and logit choice: `customerValuation`, `normalizedValuation`,
  `expectedUtility`, `optionExpectedUtility`, `IsOptimalChoice`, `logitDemand`,
  `productLogitDemand`, `randomizedProductDemand`.
* Review dynamics and conjugate Gaussian updating: `ReviewState`, `varianceRatio`, `priorWeight`,
  `sampleWeight`, `posteriorMean`, `posteriorVariance`, `gaussianPosterior`, `gaussianBayesLoss`.
* Two-stage thresholds, shortlists, and rankings: `stageOneThreshold`, `stageTwoThreshold`,
  `stageOneShortlist`, `stageTwoShortlist`, `IsStageOneRanked`, `IsStageTwoRanked`.
* Sequential cascade catalog and revenue: `ProductCatalog`, `viewingProb`, `slotPurchaseProb`,
  `cascadeRevenueFixed`, `attentionTailProb`, `cascadeRevenueExpected`, `cascadeRevenueTailSum`,
  `swapSlots`, `thirdSlotPurchaseProb`, `threeSlotRevenue`.

## Source correspondence

* Section 3.2.1 (`manuscript.tex:128–196`): search costs,
  $\Gamma^K = \mathrm{Perm}(\mathrm{Fin}\,K)$, $\triangle(\Gamma^K)$, logit choice Eqs. (1) & (3),
  review state `\label{3}`, posterior Eq. (2), Definitions 1 & 2, Stage 1 & 2 rules `\label{6}`
  & `\label{7}`, and cascade probabilities.
* Section 3.2.2 (`manuscript.tex:198–218`): fixed- and random-attention revenues Eqs. (4) & (5).
* Section 3.3 (`manuscript.tex:277–290`): three-slot purchase probability and revenue expressions.
-/

public section

namespace Papers.arxiv_2307_09479

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Outside Option and Position Search Costs -/

/-- Intrinsic quality $q_0 = 0$ of the no-purchase outside option ($k = 0$). -/
def outsideQuality : ℝ := 0

/-- Price $p_0 = 0$ of the no-purchase outside option ($k = 0$). -/
def outsidePrice : ℝ := 0

/-- Search cost $g(\gamma_0) = 0$ of the no-purchase outside option ($k = 0$). -/
def outsideSearchCost : ℝ := 0

@[simp]
theorem outsideQuality_def : outsideQuality = 0 := by rfl

@[simp]
theorem outsidePrice_def : outsidePrice = 0 := by rfl

@[simp]
theorem outsideSearchCost_def : outsideSearchCost = 0 := by rfl

/-- A 0-indexed position search cost function $g : \mathbb{N} \to \mathbb{R}$ is normalized to
$g(0) = 0$ at the top rank and strictly increasing in the rank index. -/
def IsSearchCost (g : ℕ → ℝ) : Prop :=
  g 0 = 0 ∧ StrictMono g

/-- Unfolding characterization for `IsSearchCost`. -/
theorem isSearchCost_def (g : ℕ → ℝ) :
    IsSearchCost g ↔ g 0 = 0 ∧ StrictMono g :=
  Iff.rfl

/-- A 1-indexed position search cost function $g : \mathbb{N} \to \mathbb{R}$ is normalized to
$g(1) = 0$ at the highest display position $j = 1$ and strictly increasing on $\{1, 2, \dots\}$. -/
def IsSearchCostOneIndexed (g : ℕ → ℝ) : Prop :=
  g 1 = 0 ∧ ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → g i < g j

/-- Unfolding characterization for `IsSearchCostOneIndexed`. -/
theorem isSearchCostOneIndexed_def (g : ℕ → ℝ) :
    IsSearchCostOneIndexed g ↔ g 1 = 0 ∧ ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → g i < g j :=
  Iff.rfl

/-- Canonical linear position search cost $g(k) = c \cdot k$ for per-slot search cost $c > 0$. -/
def linearSearchCost (c : ℝ) (k : ℕ) : ℝ :=
  c * (k : ℝ)

/-- Evaluation lemma for `linearSearchCost`. -/
@[simp, grind =]
theorem linearSearchCost_apply (c : ℝ) (k : ℕ) : linearSearchCost c k = c * (k : ℝ) := by rfl

/-! ### Customer Valuation, Choice Set, and Logit Demand -/

/-- Customer valuation $x_{n,k,t} = \beta - \alpha p_{n,k,t} + q_{n,k,t} - g(\gamma_k)$ with common
intercept $\beta$, price sensitivity $\alpha$, price $p$, experienced quality $q$, and search cost
`cost`. -/
def customerValuation (β α p q cost : ℝ) : ℝ :=
  β - α * p + q - cost

/-- Evaluation lemma for `customerValuation`. -/
theorem customerValuation_def (β α p q cost : ℝ) :
    customerValuation β α p q cost = β - α * p + q - cost := by rfl

/-- Normalized customer valuation $x_{n,k,t} = q_{n,k,t} - p_{n,k,t} - g(\gamma_k)$ under the
normalization $(\alpha, \beta) = (1, 0)$. -/
def normalizedValuation (p q cost : ℝ) : ℝ :=
  q - p - cost

/-- Evaluation lemma for `normalizedValuation`. -/
theorem normalizedValuation_def (p q cost : ℝ) :
    normalizedValuation p q cost = q - p - cost := by rfl

@[simp]
theorem customerValuation_zero_one (p q cost : ℝ) :
    customerValuation 0 1 p q cost = normalizedValuation p q cost := by
  simp only [customerValuation, normalizedValuation]
  ring

@[simp]
theorem normalizedValuation_zero : normalizedValuation 0 0 0 = 0 := by
  simp [normalizedValuation]

/-- Conditional expected utility $\chi_{n,k,t} = \mathbb{E}[\mu \mid \Phi_{n,k,t}] - p_{n,k,t}
- g(\gamma_k)$ given posterior quality expectation `μPost`, price `p`, and rank search cost
`cost`. -/
def expectedUtility (μPost p cost : ℝ) : ℝ :=
  μPost - p - cost

/-- Evaluation lemma for `expectedUtility`. -/
theorem expectedUtility_def (μPost p cost : ℝ) :
    expectedUtility μPost p cost = μPost - p - cost := by rfl

@[simp]
theorem expectedUtility_zero : expectedUtility 0 0 0 = 0 := by
  simp [expectedUtility]

/-- Expected utility across the customer's full choice set $\{0, 1, \dots, K\}$ encoded as
`Option (Fin K)` (`none` for outside option $k = 0$ with utility `0`, `some k` for product `k`
at rank `γ k`). -/
def optionExpectedUtility {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ : Equiv.Perm (Fin K)) : Option (Fin K) → ℝ
  | none => 0
  | some k => expectedUtility (μPost k) (p k) (g (γ k))

@[simp, grind =]
theorem optionExpectedUtility_none {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ : Equiv.Perm (Fin K)) :
    optionExpectedUtility μPost p g γ none = 0 := by rfl

@[simp, grind =]
theorem optionExpectedUtility_some {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ : Equiv.Perm (Fin K)) (k : Fin K) :
    optionExpectedUtility μPost p g γ (some k) = expectedUtility (μPost k) (p k) (g (γ k)) := by rfl

/-- An option `opt : Option (Fin K)` maximizes the customer's expected utility
$\arg\max_{k=0,1,\dots,K} \mathbb{E}[\hat{q}_{n,k,t} - p_k - g(\gamma_k)]$ under ranking
`γ : Equiv.Perm (Fin K)`. -/
def IsOptimalChoice {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ : Equiv.Perm (Fin K)) (opt : Option (Fin K)) : Prop :=
  ∀ alt : Option (Fin K),
    optionExpectedUtility μPost p g γ alt ≤ optionExpectedUtility μPost p g γ opt

/-- Unfolding characterization for `IsOptimalChoice`. -/
theorem isOptimalChoice_def {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ : Equiv.Perm (Fin K)) (opt : Option (Fin K)) :
    IsOptimalChoice μPost p g γ opt ↔
      ∀ alt : Option (Fin K),
        optionExpectedUtility μPost p g γ alt ≤ optionExpectedUtility μPost p g γ opt :=
  Iff.rfl

/-- The logit purchase probability (demand function)
$\lambda(\chi) = \frac{\exp(\chi)}{1 + \exp(\chi)}$ mapping expected utility $\chi \in \mathbb{R}$
to $(0, 1)$. -/
noncomputable def logitDemand (χ : ℝ) : ℝ :=
  Real.exp χ / (1 + Real.exp χ)

/-- Definition lemma for `logitDemand`. -/
theorem logitDemand_def (χ : ℝ) :
    logitDemand χ = Real.exp χ / (1 + Real.exp χ) := by rfl

/-- Canonical bridge equating `logitDemand` to Mathlib's `Real.sigmoid`. -/
@[simp, grind =]
theorem logitDemand_eq_sigmoid (χ : ℝ) : logitDemand χ = Real.sigmoid χ := by
  rw [logitDemand, Real.sigmoid_def, Real.exp_neg]
  have hexp : Real.exp χ ≠ 0 := Real.exp_ne_zero χ
  have h1 : 1 + Real.exp χ ≠ 0 := (by positivity : 0 < 1 + Real.exp χ).ne'
  have h2 : 1 + (Real.exp χ)⁻¹ ≠ 0 := (by positivity : 0 < 1 + (Real.exp χ)⁻¹).ne'
  field_simp
  ring

/-- Product purchase probability $\lambda(\mu_{\mathrm{post}}, p, \mathrm{cost})$ as a function of
posterior quality expectation, price, and position search cost. -/
noncomputable def productLogitDemand (μPost p cost : ℝ) : ℝ :=
  logitDemand (expectedUtility μPost p cost)

/-- Definition lemma for `productLogitDemand`. -/
theorem productLogitDemand_def (μPost p cost : ℝ) :
    productLogitDemand μPost p cost = logitDemand (expectedUtility μPost p cost) := by rfl

/-- Expected logit purchase probability of product `k` under a randomized ranking distribution
$\nu \in \triangle(\Gamma^K)$ (`PMF (Equiv.Perm (Fin K))`). -/
noncomputable def randomizedProductDemand {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (ν : PMF (Equiv.Perm (Fin K))) (k : Fin K) : ℝ :=
  ∑ γ : Equiv.Perm (Fin K), (ν γ).toReal * productLogitDemand (μPost k) (p k) (g (γ k))

/-- Definition lemma for `randomizedProductDemand`. -/
theorem randomizedProductDemand_def {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (ν : PMF (Equiv.Perm (Fin K))) (k : Fin K) :
    randomizedProductDemand μPost p g ν k =
      ∑ γ : Equiv.Perm (Fin K), (ν γ).toReal * productLogitDemand (μPost k) (p k) (g (γ k)) := by
  rfl

/-! ### Review Platform State and Conjugate Normal-Normal Updating -/

/-- Public review state $\Phi_t = (n_t, \bar{q}_t)$ for a product, consisting of the cumulative
number of reviews `reviewCount` ($n_t$) and the average review rating `avgRating` ($\bar{q}_t$). -/
@[ext]
structure ReviewState where
  /-- Cumulative number of reviews $n_t$. -/
  reviewCount : ℕ
  /-- Average review rating $\bar{q}_t$. -/
  avgRating : ℝ

/-- Initial review state $(n_1, \bar{q}_1) = (0, 0)$ at $t = 1$ prior to any customer purchases. -/
def ReviewState.initial : ReviewState :=
  ⟨0, 0⟩

@[simp]
theorem ReviewState.initial_reviewCount : ReviewState.initial.reviewCount = 0 := by rfl

@[simp]
theorem ReviewState.initial_avgRating : ReviewState.initial.avgRating = 0 := by rfl

/-- Cumulative sum of reported ratings $n_t \bar{q}_t$ stored implicitly in a review state. -/
def ReviewState.totalRating (s : ReviewState) : ℝ :=
  (s.reviewCount : ℝ) * s.avgRating

/-- Definition lemma for `ReviewState.totalRating`. -/
theorem ReviewState.totalRating_def (s : ReviewState) :
    s.totalRating = (s.reviewCount : ℝ) * s.avgRating := by rfl

@[simp]
theorem ReviewState.totalRating_initial : ReviewState.initial.totalRating = 0 := by
  simp [ReviewState.totalRating]

/-- Update the review state $(n_t, \bar{q}_t)$ when a customer purchases the product and reports a
post-purchase review rating `q`, yielding $(n_t + 1, \frac{n_t \bar{q}_t + q}{n_t + 1})$. -/
noncomputable def ReviewState.updatePurchase (s : ReviewState) (q : ℝ) : ReviewState :=
  ⟨s.reviewCount + 1, ((s.reviewCount : ℝ) * s.avgRating + q) / ((s.reviewCount : ℝ) + 1)⟩

@[simp]
theorem ReviewState.updatePurchase_reviewCount (s : ReviewState) (q : ℝ) :
    (s.updatePurchase q).reviewCount = s.reviewCount + 1 := by rfl

@[simp]
theorem ReviewState.updatePurchase_avgRating (s : ReviewState) (q : ℝ) :
    (s.updatePurchase q).avgRating =
      ((s.reviewCount : ℝ) * s.avgRating + q) / ((s.reviewCount : ℝ) + 1) := by rfl

@[simp]
theorem ReviewState.totalRating_updatePurchase (s : ReviewState) (q : ℝ) :
    (s.updatePurchase q).totalRating = s.totalRating + q := by
  simp only [ReviewState.totalRating, ReviewState.updatePurchase, Nat.cast_add, Nat.cast_one]
  have hne : (s.reviewCount : ℝ) + 1 ≠ 0 := by positivity
  exact mul_div_cancel₀ ((s.reviewCount : ℝ) * s.avgRating + q) hne

/-- Single-period transition of the review platform state: updates via `updatePurchase` on
`some q`, and leaves the state unchanged on no-purchase (`none`). -/
noncomputable def ReviewState.updateStep (s : ReviewState) (obs : Option ℝ) : ReviewState :=
  match obs with
  | none => s
  | some q => s.updatePurchase q

@[simp]
theorem ReviewState.updateStep_none (s : ReviewState) : s.updateStep none = s := by rfl

@[simp]
theorem ReviewState.updateStep_some (s : ReviewState) (q : ℝ) :
    s.updateStep (some q) = s.updatePurchase q := by rfl

/-- Review platform state generated from a sequential history of customer arrival outcomes,
starting from `ReviewState.initial`. -/
noncomputable def ReviewState.fromHistory (hist : List (Option ℝ)) : ReviewState :=
  hist.foldl ReviewState.updateStep ReviewState.initial

/-- Definition lemma for `ReviewState.fromHistory`. -/
theorem ReviewState.fromHistory_def (hist : List (Option ℝ)) :
    ReviewState.fromHistory hist = hist.foldl ReviewState.updateStep ReviewState.initial := by rfl

@[simp]
theorem ReviewState.fromHistory_nil : ReviewState.fromHistory [] = ReviewState.initial := by rfl

@[simp]
theorem ReviewState.fromHistory_append (hist₁ hist₂ : List (Option ℝ)) :
    ReviewState.fromHistory (hist₁ ++ hist₂) =
      hist₂.foldl ReviewState.updateStep (ReviewState.fromHistory hist₁) :=
  List.foldl_append

/-- Prior-to-observation variance ratio $\rho = \sigma_0^2 / \sigma^2$. -/
noncomputable def varianceRatio (σ₀ σ : ℝ) : ℝ :=
  σ₀ ^ 2 / σ ^ 2

/-- Definition lemma for `varianceRatio`. -/
theorem varianceRatio_def (σ₀ σ : ℝ) :
    varianceRatio σ₀ σ = σ₀ ^ 2 / σ ^ 2 := by rfl

/-- Prior weight $\frac{1}{\rho n_t + 1}$ in the Bayesian posterior mean. -/
noncomputable def priorWeight (ρ : ℝ) (s : ReviewState) : ℝ :=
  1 / (ρ * (s.reviewCount : ℝ) + 1)

/-- Definition lemma for `priorWeight`. -/
theorem priorWeight_def (ρ : ℝ) (s : ReviewState) :
    priorWeight ρ s = 1 / (ρ * (s.reviewCount : ℝ) + 1) := by rfl

/-- Sample-mean weight $\frac{\rho n_t}{\rho n_t + 1}$ in the Bayesian posterior mean. -/
noncomputable def sampleWeight (ρ : ℝ) (s : ReviewState) : ℝ :=
  ρ * (s.reviewCount : ℝ) / (ρ * (s.reviewCount : ℝ) + 1)

/-- Definition lemma for `sampleWeight`. -/
theorem sampleWeight_def (ρ : ℝ) (s : ReviewState) :
    sampleWeight ρ s = ρ * (s.reviewCount : ℝ) / (ρ * (s.reviewCount : ℝ) + 1) := by rfl

/-- Bayesian posterior mean belief
$\mu_t = \frac{1}{\rho n_t + 1} \mu_0 + \frac{\rho n_t}{\rho n_t + 1} \bar{q}_t$ for prior mean
$\mu_0$, variance ratio $\rho = \sigma_0^2 / \sigma^2$, and review state $s = (n_t, \bar{q}_t)$. -/
noncomputable def posteriorMean (μ₀ ρ : ℝ) (s : ReviewState) : ℝ :=
  (1 / (ρ * (s.reviewCount : ℝ) + 1)) * μ₀ +
    (ρ * (s.reviewCount : ℝ) / (ρ * (s.reviewCount : ℝ) + 1)) * s.avgRating

/-- Definition lemma for `posteriorMean`. -/
theorem posteriorMean_def (μ₀ ρ : ℝ) (s : ReviewState) :
    posteriorMean μ₀ ρ s =
      (1 / (ρ * (s.reviewCount : ℝ) + 1)) * μ₀ +
        (ρ * (s.reviewCount : ℝ) / (ρ * (s.reviewCount : ℝ) + 1)) * s.avgRating := by rfl

/-- Conjugate normal-normal posterior variance
$v_{\mathrm{post}} = \frac{v_0}{1 + (v_0 / v) n}$ for prior variance $v_0 = \sigma_0^2$ and
observation variance $v = \sigma^2 > 0$. -/
noncomputable def posteriorVariance (v₀ v : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  v₀ / (1 + (v₀ : ℝ) / (v : ℝ) * (n : ℝ)).toNNReal

/-- Definition lemma for `posteriorVariance`. -/
theorem posteriorVariance_def (v₀ v : ℝ≥0) (n : ℕ) :
    posteriorVariance v₀ v n = v₀ / (1 + (v₀ : ℝ) / (v : ℝ) * (n : ℝ)).toNNReal := by rfl

@[simp]
theorem posteriorVariance_zero (v₀ v : ℝ≥0) :
    posteriorVariance v₀ v 0 = v₀ := by
  simp [posteriorVariance]

/-- Conjugate Bayesian posterior measure on the unknown product quality mean $\mu$ given normal
prior $\mathcal{N}(\mu_0, v_0)$ (`gaussianReal μ₀ v₀`) and independent rating observations
`qs` drawn from $\mathcal{N}(\mu, v)$. -/
noncomputable def gaussianPosterior (μ₀ : ℝ) (v₀ v : ℝ≥0) (qs : List ℝ) : Measure ℝ :=
  (gaussianReal μ₀ v₀).tilted
    (fun μ ↦ -(qs.map (fun q ↦ (q - μ) ^ 2)).sum / (2 * (v : ℝ)))

/-- Definition lemma for `gaussianPosterior`. -/
theorem gaussianPosterior_def (μ₀ : ℝ) (v₀ v : ℝ≥0) (qs : List ℝ) :
    gaussianPosterior μ₀ v₀ v qs =
      (gaussianReal μ₀ v₀).tilted
        (fun μ ↦ -(qs.map (fun q ↦ (q - μ) ^ 2)).sum / (2 * (v : ℝ))) := by rfl

/-- Scaled negative log-posterior quadratic objective
$L(\mu) = \frac{(\mu - \mu_0)^2}{\sigma_0^2} + \frac{1}{\sigma^2} \sum_{i=1}^n (q_i - \mu)^2$.
-/
noncomputable def gaussianBayesLoss (μ₀ σ₀ σ : ℝ) (qs : List ℝ) (μ : ℝ) : ℝ :=
  (μ - μ₀) ^ 2 / σ₀ ^ 2 + (qs.map (fun q ↦ (q - μ) ^ 2)).sum / σ ^ 2

/-- Definition lemma for `gaussianBayesLoss`. -/
theorem gaussianBayesLoss_def (μ₀ σ₀ σ : ℝ) (qs : List ℝ) (μ : ℝ) :
    gaussianBayesLoss μ₀ σ₀ σ qs μ =
      (μ - μ₀) ^ 2 / σ₀ ^ 2 + (qs.map (fun q ↦ (q - μ) ^ 2)).sum / σ ^ 2 := by rfl

/-! ### Stage 1 and Stage 2 Review-Count Thresholds, Shortlists, and Ranking Orders -/

section StageThresholds

variable {ι : Type*}

/-- Stage 1 quality-weighted average review count threshold
$\tilde{n} = \frac{\sum_{k \in S} \bar{q}_k n_k}{\sum_{k \in S} \bar{q}_k}$. -/
noncomputable def stageOneThreshold (S : Finset ι) (qBar : ι → ℝ) (n : ι → ℕ) : ℝ :=
  (∑ k ∈ S, qBar k * (n k : ℝ)) / (∑ k ∈ S, qBar k)

/-- Definition lemma for `stageOneThreshold`. -/
theorem stageOneThreshold_def (S : Finset ι) (qBar : ι → ℝ) (n : ι → ℕ) :
    stageOneThreshold S qBar n = (∑ k ∈ S, qBar k * (n k : ℝ)) / (∑ k ∈ S, qBar k) := by rfl

/-- Stage 2 price-weighted average review count threshold
$\breve{n} = \frac{\sum_{k \in S} p_k n_k}{\sum_{k \in S} p_k}$. -/
noncomputable def stageTwoThreshold (S : Finset ι) (p : ι → ℝ) (n : ι → ℕ) : ℝ :=
  (∑ k ∈ S, p k * (n k : ℝ)) / (∑ k ∈ S, p k)

/-- Definition lemma for `stageTwoThreshold`. -/
theorem stageTwoThreshold_def (S : Finset ι) (p : ι → ℝ) (n : ι → ℕ) :
    stageTwoThreshold S p n = (∑ k ∈ S, p k * (n k : ℝ)) / (∑ k ∈ S, p k) := by rfl

/-- Stage 1 shortlisted assortment $S_1 = \{k \in S \mid n_k \ge \tilde{n}\}$. -/
noncomputable def stageOneShortlist (S : Finset ι) (qBar : ι → ℝ) (n : ι → ℕ) : Finset ι :=
  @Finset.filter ι (fun k ↦ stageOneThreshold S qBar n ≤ (n k : ℝ)) (Classical.decPred _) S

@[simp]
theorem mem_stageOneShortlist {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ} {k : ι} :
    k ∈ stageOneShortlist S qBar n ↔ k ∈ S ∧ stageOneThreshold S qBar n ≤ (n k : ℝ) := by
  unfold stageOneShortlist
  exact Finset.mem_filter

/-- Stage 2 shortlisted assortment $S_2 = \{k \in S \mid n_k \ge \breve{n}\}$. -/
noncomputable def stageTwoShortlist (S : Finset ι) (p : ι → ℝ) (n : ι → ℕ) : Finset ι :=
  @Finset.filter ι (fun k ↦ stageTwoThreshold S p n ≤ (n k : ℝ)) (Classical.decPred _) S

@[simp]
theorem mem_stageTwoShortlist {S : Finset ι} {p : ι → ℝ} {n : ι → ℕ} {k : ι} :
    k ∈ stageTwoShortlist S p n ↔ k ∈ S ∧ stageTwoThreshold S p n ≤ (n k : ℝ) := by
  unfold stageTwoShortlist
  exact Finset.mem_filter

/-- A display list $L$ is Stage 1 ranked on `S` if its elements are exactly the Stage 1
shortlist `stageOneShortlist S qBar n` (without duplicates), ordered in descending order of average
review rating $\bar{q}$. -/
def IsStageOneRanked (S : Finset ι) (qBar : ι → ℝ) (n : ι → ℕ) (L : List ι) : Prop :=
  (∀ k, k ∈ L ↔ k ∈ stageOneShortlist S qBar n) ∧
    L.Nodup ∧
    L.Pairwise (fun a b ↦ qBar b ≤ qBar a)

/-- Unfolding characterization for `IsStageOneRanked`. -/
theorem isStageOneRanked_def (S : Finset ι) (qBar : ι → ℝ) (n : ι → ℕ) (L : List ι) :
    IsStageOneRanked S qBar n L ↔
      (∀ k, k ∈ L ↔ k ∈ stageOneShortlist S qBar n) ∧
        L.Nodup ∧
        L.Pairwise (fun a b ↦ qBar b ≤ qBar a) :=
  Iff.rfl

/-- A display list $L$ is Stage 2 ranked over the candidate pool $S_1$ if its elements are
exactly `stageTwoShortlist S₁ p n` (without duplicates), ordered in descending order of price $p$
with ties broken in descending order of conditional purchase probability $\lambda$. -/
def IsStageTwoRanked (S₁ : Finset ι) (p lam : ι → ℝ) (n : ι → ℕ) (L : List ι) : Prop :=
  (∀ k, k ∈ L ↔ k ∈ stageTwoShortlist S₁ p n) ∧
    L.Nodup ∧
    L.Pairwise (fun a b ↦ p b ≤ p a ∧ (p a = p b → lam b ≤ lam a))

/-- Unfolding characterization for `IsStageTwoRanked`. -/
theorem isStageTwoRanked_def (S₁ : Finset ι) (p lam : ι → ℝ) (n : ι → ℕ) (L : List ι) :
    IsStageTwoRanked S₁ p lam n L ↔
      (∀ k, k ∈ L ↔ k ∈ stageTwoShortlist S₁ p n) ∧
        L.Nodup ∧
        L.Pairwise (fun a b ↦ p b ≤ p a ∧ (p a = p b → lam b ≤ lam a)) :=
  Iff.rfl

end StageThresholds

/-! ### Sequential Cascade Catalog, Viewing/Purchase Probabilities, and Revenue -/

/-- A catalog of `K` products offered on the retail platform, storing for each product `k : Fin K`
its number of customer reviews $n_k$, average review rating $\bar{q}_k$, retail price $p_k$,
conditional purchase probability $\lambda_k$, and platform commission share $\omega_k$. -/
@[ext]
structure ProductCatalog (K : ℕ) where
  /-- Number of past customer reviews $n_k$ for product `k`. -/
  reviewCount : Fin K → ℕ
  /-- Average customer review rating $\bar{q}_k$ for product `k`. -/
  avgRating : Fin K → ℝ
  /-- Retail price $p_k$ of product `k`. -/
  price : Fin K → ℝ
  /-- Conditional purchase probability $\lambda_k$ of product `k` when inspected. -/
  purchaseProb : Fin K → ℝ
  /-- Platform commission share $\omega_k \in (0, 1]$ realized on each sale of product `k`. -/
  commissionShare : Fin K → ℝ

/-- The probability $\Pr_{\sigma(k)}(\sigma) = \prod_{i < k} (1 - \lambda_i)$ that a customer
reaches and inspects 0-indexed slot `k` in the sequential cascade model. -/
def viewingProb (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 - lam i)

/-- Definition lemma for `viewingProb`. -/
theorem viewingProb_def (lam : ℕ → ℝ) (k : ℕ) :
    viewingProb lam k = ∏ i ∈ Finset.range k, (1 - lam i) := by rfl

@[simp, grind =]
theorem viewingProb_zero (lam : ℕ → ℝ) : viewingProb lam 0 = 1 :=
  Finset.prod_range_zero _

/-- Unconditional probability $\left(\prod_{i < k} (1 - \lambda_i)\right) \lambda_k$ that a
customer inspects and purchases the product at 0-indexed slot `k`. -/
def slotPurchaseProb (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  viewingProb lam k * lam k

/-- Definition lemma for `slotPurchaseProb`. -/
theorem slotPurchaseProb_def (lam : ℕ → ℝ) (k : ℕ) :
    slotPurchaseProb lam k = viewingProb lam k * lam k := by rfl

@[simp, grind =]
theorem slotPurchaseProb_zero (lam : ℕ → ℝ) : slotPurchaseProb lam 0 = lam 0 := by
  simp [slotPurchaseProb]

/-- Expected platform revenue $\mathcal{R}(\sigma, y)$ from a customer with fixed attention span `y`
when at most `M` product slots are displayed. -/
def cascadeRevenueFixed (lam p ω : ℕ → ℝ) (M y : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (min y M), viewingProb lam k * lam k * p k * ω k

/-- Definition lemma for `cascadeRevenueFixed`. -/
theorem cascadeRevenueFixed_def (lam p ω : ℕ → ℝ) (M y : ℕ) :
    cascadeRevenueFixed lam p ω M y =
      ∑ k ∈ Finset.range (min y M), viewingProb lam k * lam k * p k * ω k := by rfl

@[simp, grind =]
theorem cascadeRevenueFixed_zero_right (lam p ω : ℕ → ℝ) (M : ℕ) :
    cascadeRevenueFixed lam p ω M 0 = 0 := by
  simp [cascadeRevenueFixed]

@[simp, grind =]
theorem cascadeRevenueFixed_zero_left (lam p ω : ℕ → ℝ) (y : ℕ) :
    cascadeRevenueFixed lam p ω 0 y = 0 := by
  simp [cascadeRevenueFixed]

/-- Tail probability $H_{k+1} = \sum_{y = k+1}^M h_y = \Pr(Y \ge k + 1)$ that a random customer
attention span $Y \in \{1, \dots, M\}$ reaches 0-indexed slot `k`. -/
def attentionTailProb (h : ℕ → ℝ) (M k : ℕ) : ℝ :=
  ∑ y ∈ Finset.Ico (k + 1) (M + 1), h y

/-- Definition lemma for `attentionTailProb`. -/
theorem attentionTailProb_def (h : ℕ → ℝ) (M k : ℕ) :
    attentionTailProb h M k = ∑ y ∈ Finset.Ico (k + 1) (M + 1), h y := by rfl

/-- Expected platform revenue $\mathbb{E}[\mathcal{R}(\sigma, Y)] = \sum_{y=1}^M h_y
\mathcal{R}(\sigma, y)$ over a random customer attention span $Y \in \{1, \dots, M\}$. -/
def cascadeRevenueExpected (lam p ω h : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ y ∈ Finset.Ico 1 (M + 1), h y * cascadeRevenueFixed lam p ω M y

/-- Definition lemma for `cascadeRevenueExpected`. -/
theorem cascadeRevenueExpected_def (lam p ω h : ℕ → ℝ) (M : ℕ) :
    cascadeRevenueExpected lam p ω h M =
      ∑ y ∈ Finset.Ico 1 (M + 1), h y * cascadeRevenueFixed lam p ω M y := by rfl

/-- Tail-weighted slot revenue sum
$\sum_{k < M} \left(\prod_{i < k} (1 - \lambda_i)\right) \lambda_k p_k \omega_k H_{k+1}$. -/
def cascadeRevenueTailSum (lam p ω h : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, viewingProb lam k * lam k * p k * ω k * attentionTailProb h M k

/-- Definition lemma for `cascadeRevenueTailSum`. -/
theorem cascadeRevenueTailSum_def (lam p ω h : ℕ → ℝ) (M : ℕ) :
    cascadeRevenueTailSum lam p ω h M =
      ∑ k ∈ Finset.range M, viewingProb lam k * lam k * p k * ω k * attentionTailProb h M k := by
  rfl

/-- The sequence obtained from `f : ℕ → α` by swapping values at adjacent slots `i` and
`i + 1`. -/
def swapSlots {α : Type*} (i : ℕ) (f : ℕ → α) : ℕ → α :=
  fun k ↦ f (Equiv.swap i (i + 1) k)

/-- Definition lemma for `swapSlots`. -/
theorem swapSlots_def {α : Type*} (i : ℕ) (f : ℕ → α) (k : ℕ) :
    swapSlots i f k = f (Equiv.swap i (i + 1) k) := by rfl

@[simp, grind =]
theorem swapSlots_self {α : Type*} (i : ℕ) (f : ℕ → α) :
    swapSlots i f i = f (i + 1) := by
  simp [swapSlots_def]

@[simp, grind =]
theorem swapSlots_succ {α : Type*} (i : ℕ) (f : ℕ → α) :
    swapSlots i f (i + 1) = f i := by
  simp [swapSlots_def]

@[simp]
theorem swapSlots_swapSlots {α : Type*} (i : ℕ) (f : ℕ → α) :
    swapSlots i (swapSlots i f) = f := by
  ext k
  simp [swapSlots_def]

/-- Unconditional purchase probability $(1 - \lambda_1)(1 - \lambda_2)\lambda_3$ of the third
displayed product (0-indexed slot `2`) in a three-product sequential cascade list. -/
def thirdSlotPurchaseProb (lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  (1 - lam₁) * (1 - lam₂) * lam₃

/-- Unfolding lemma for `thirdSlotPurchaseProb`. -/
@[simp, grind =]
theorem thirdSlotPurchaseProb_def (lam₁ lam₂ lam₃ : ℝ) :
    thirdSlotPurchaseProb lam₁ lam₂ lam₃ = (1 - lam₁) * (1 - lam₂) * lam₃ := by rfl

/-- Expected platform revenue across three slots under a fixed customer attention span $y = 3$. -/
def threeSlotRevenue (lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  (1 - lam₁) * (1 - lam₂) * lam₃ * p₃ * ω₃ + (1 - lam₁) * lam₂ * p₂ * ω₂ + lam₁ * p₁ * ω₁

/-- Definition lemma for `threeSlotRevenue`. -/
theorem threeSlotRevenue_def (lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ : ℝ) :
    threeSlotRevenue lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ =
      (1 - lam₁) * (1 - lam₂) * lam₃ * p₃ * ω₃ +
        (1 - lam₁) * lam₂ * p₂ * ω₂ + lam₁ * p₁ * ω₁ := by rfl

section CatalogOperations

variable {K : ℕ}

/-- The per-sale revenue $p_k \omega_k$ realized by the platform whenever product `k` is sold. -/
def ProductCatalog.unitPlatformRevenue (C : ProductCatalog K) (k : Fin K) : ℝ :=
  C.price k * C.commissionShare k

@[simp, grind =]
theorem ProductCatalog.unitPlatformRevenue_def (C : ProductCatalog K) (k : Fin K) :
    C.unitPlatformRevenue k = C.price k * C.commissionShare k := by rfl

/-- The expected single-slot platform revenue $\lambda_k p_k \omega_k$ generated by product `k`
conditioned on a customer inspecting its slot. -/
def ProductCatalog.expectedSlotRevenue (C : ProductCatalog K) (k : Fin K) : ℝ :=
  C.purchaseProb k * C.price k * C.commissionShare k

@[simp, grind =]
theorem ProductCatalog.expectedSlotRevenue_def (C : ProductCatalog K) (k : Fin K) :
    C.expectedSlotRevenue k = C.purchaseProb k * C.price k * C.commissionShare k := by rfl

/-- Viewing probability $\Pr_{\sigma(k)}(\sigma)$ of 0-indexed slot `k` under ranking `σ`. -/
def ProductCatalog.viewingProb (C : ProductCatalog K) (σ : ℕ → Fin K) (k : ℕ) : ℝ :=
  Papers.arxiv_2307_09479.viewingProb (fun i ↦ C.purchaseProb (σ i)) k

@[simp, grind =]
theorem ProductCatalog.viewingProb_def (C : ProductCatalog K) (σ : ℕ → Fin K) (k : ℕ) :
    C.viewingProb σ k =
      Papers.arxiv_2307_09479.viewingProb (fun i ↦ C.purchaseProb (σ i)) k := by rfl

/-- Unconditional purchase probability at 0-indexed slot `k` under ranking `σ`. -/
def ProductCatalog.slotPurchaseProb (C : ProductCatalog K) (σ : ℕ → Fin K) (k : ℕ) : ℝ :=
  Papers.arxiv_2307_09479.slotPurchaseProb (fun i ↦ C.purchaseProb (σ i)) k

@[simp, grind =]
theorem ProductCatalog.slotPurchaseProb_def (C : ProductCatalog K) (σ : ℕ → Fin K) (k : ℕ) :
    C.slotPurchaseProb σ k =
      Papers.arxiv_2307_09479.slotPurchaseProb (fun i ↦ C.purchaseProb (σ i)) k := by rfl

/-- Expected platform revenue $\mathcal{R}(\sigma, y)$ under fixed attention span `y` and `M`
slots. -/
def ProductCatalog.expectedRevenueFixed
    (C : ProductCatalog K) (σ : ℕ → Fin K) (M y : ℕ) : ℝ :=
  cascadeRevenueFixed
    (fun i ↦ C.purchaseProb (σ i))
    (fun i ↦ C.price (σ i))
    (fun i ↦ C.commissionShare (σ i))
    M y

@[simp, grind =]
theorem ProductCatalog.expectedRevenueFixed_def
    (C : ProductCatalog K) (σ : ℕ → Fin K) (M y : ℕ) :
    C.expectedRevenueFixed σ M y =
      cascadeRevenueFixed
        (fun i ↦ C.purchaseProb (σ i))
        (fun i ↦ C.price (σ i))
        (fun i ↦ C.commissionShare (σ i))
        M y := by rfl

/-- Expected platform revenue $\mathbb{E}[\mathcal{R}(\sigma, Y)]$ over random attention span
probabilities `h`. -/
def ProductCatalog.expectedRevenueRandom
    (C : ProductCatalog K) (σ : ℕ → Fin K) (h : ℕ → ℝ) (M : ℕ) : ℝ :=
  cascadeRevenueExpected
    (fun i ↦ C.purchaseProb (σ i))
    (fun i ↦ C.price (σ i))
    (fun i ↦ C.commissionShare (σ i))
    h M

/-- Definition lemma for `ProductCatalog.expectedRevenueRandom`. -/
theorem ProductCatalog.expectedRevenueRandom_def
    (C : ProductCatalog K) (σ : ℕ → Fin K) (h : ℕ → ℝ) (M : ℕ) :
    C.expectedRevenueRandom σ h M =
      cascadeRevenueExpected
        (fun i ↦ C.purchaseProb (σ i))
        (fun i ↦ C.price (σ i))
        (fun i ↦ C.commissionShare (σ i))
        h M := by rfl

/-- Tail-probability formulation of expected platform revenue for ranking `σ` in catalog `C`. -/
def ProductCatalog.expectedRevenueTailSum
    (C : ProductCatalog K) (σ : ℕ → Fin K) (h : ℕ → ℝ) (M : ℕ) : ℝ :=
  cascadeRevenueTailSum
    (fun i ↦ C.purchaseProb (σ i))
    (fun i ↦ C.price (σ i))
    (fun i ↦ C.commissionShare (σ i))
    h M

/-- Definition lemma for `ProductCatalog.expectedRevenueTailSum`. -/
theorem ProductCatalog.expectedRevenueTailSum_def
    (C : ProductCatalog K) (σ : ℕ → Fin K) (h : ℕ → ℝ) (M : ℕ) :
    C.expectedRevenueTailSum σ h M =
      cascadeRevenueTailSum
        (fun i ↦ C.purchaseProb (σ i))
        (fun i ↦ C.price (σ i))
        (fun i ↦ C.commissionShare (σ i))
        h M := by rfl

/-- Catalog-level Stage 1 quality-weighted average review-count threshold. -/
noncomputable def ProductCatalog.stageOneThreshold
    (C : ProductCatalog K) (S : Finset (Fin K)) : ℝ :=
  Papers.arxiv_2307_09479.stageOneThreshold S C.avgRating C.reviewCount

@[simp, grind =]
theorem ProductCatalog.stageOneThreshold_def
    (C : ProductCatalog K) (S : Finset (Fin K)) :
    C.stageOneThreshold S =
      Papers.arxiv_2307_09479.stageOneThreshold S C.avgRating C.reviewCount := by rfl

/-- Catalog-level Stage 2 price-weighted average review-count threshold. -/
noncomputable def ProductCatalog.stageTwoThreshold
    (C : ProductCatalog K) (S : Finset (Fin K)) : ℝ :=
  Papers.arxiv_2307_09479.stageTwoThreshold S C.price C.reviewCount

@[simp, grind =]
theorem ProductCatalog.stageTwoThreshold_def
    (C : ProductCatalog K) (S : Finset (Fin K)) :
    C.stageTwoThreshold S =
      Papers.arxiv_2307_09479.stageTwoThreshold S C.price C.reviewCount := by rfl

/-- Catalog-level Stage 1 shortlisted assortment $S_1 = \{k \in S \mid n_k \ge \tilde{n}(S)\}$. -/
noncomputable def ProductCatalog.stageOneShortlist
    (C : ProductCatalog K) (S : Finset (Fin K)) : Finset (Fin K) :=
  Papers.arxiv_2307_09479.stageOneShortlist S C.avgRating C.reviewCount

/-- Definition lemma for `ProductCatalog.stageOneShortlist`. -/
theorem ProductCatalog.stageOneShortlist_def
    (C : ProductCatalog K) (S : Finset (Fin K)) :
    C.stageOneShortlist S =
      Papers.arxiv_2307_09479.stageOneShortlist S C.avgRating C.reviewCount := by rfl

@[simp, grind =]
theorem ProductCatalog.mem_stageOneShortlist
    (C : ProductCatalog K) {S : Finset (Fin K)} {k : Fin K} :
    k ∈ C.stageOneShortlist S ↔
      k ∈ S ∧ C.stageOneThreshold S ≤ (C.reviewCount k : ℝ) := by
  rw [ProductCatalog.stageOneShortlist_def, ProductCatalog.stageOneThreshold_def,
    Papers.arxiv_2307_09479.mem_stageOneShortlist]

/-- Catalog-level Stage 2 shortlisted assortment $S_2 = \{k \in S \mid n_k \ge \breve{n}(S)\}$. -/
noncomputable def ProductCatalog.stageTwoShortlist
    (C : ProductCatalog K) (S : Finset (Fin K)) : Finset (Fin K) :=
  Papers.arxiv_2307_09479.stageTwoShortlist S C.price C.reviewCount

/-- Definition lemma for `ProductCatalog.stageTwoShortlist`. -/
theorem ProductCatalog.stageTwoShortlist_def
    (C : ProductCatalog K) (S : Finset (Fin K)) :
    C.stageTwoShortlist S =
      Papers.arxiv_2307_09479.stageTwoShortlist S C.price C.reviewCount := by rfl

@[simp, grind =]
theorem ProductCatalog.mem_stageTwoShortlist
    (C : ProductCatalog K) {S : Finset (Fin K)} {k : Fin K} :
    k ∈ C.stageTwoShortlist S ↔
      k ∈ S ∧ C.stageTwoThreshold S ≤ (C.reviewCount k : ℝ) := by
  rw [ProductCatalog.stageTwoShortlist_def, ProductCatalog.stageTwoThreshold_def,
    Papers.arxiv_2307_09479.mem_stageTwoShortlist]

/-- A product `k` in catalog `C` meets the two-stage review-count thresholds with respect to
Stage 1 candidate pool `S₀` and Stage 2 candidate pool `S₁`. -/
def ProductCatalog.MeetsTwoStageThresholds
    (C : ProductCatalog K) (S₀ S₁ : Finset (Fin K)) (k : Fin K) : Prop :=
  k ∈ C.stageOneShortlist S₀ ∧ k ∈ C.stageTwoShortlist S₁

/-- Definition lemma for `ProductCatalog.MeetsTwoStageThresholds`. -/
theorem ProductCatalog.meetsTwoStageThresholds_def
    (C : ProductCatalog K) (S₀ S₁ : Finset (Fin K)) (k : Fin K) :
    C.MeetsTwoStageThresholds S₀ S₁ k ↔
      k ∈ C.stageOneShortlist S₀ ∧ k ∈ C.stageTwoShortlist S₁ :=
  Iff.rfl

@[simp, grind =]
theorem ProductCatalog.meetsTwoStageThresholds_iff
    (C : ProductCatalog K) {S₀ S₁ : Finset (Fin K)} {k : Fin K} :
    C.MeetsTwoStageThresholds S₀ S₁ k ↔
      (k ∈ S₀ ∧ C.stageOneThreshold S₀ ≤ (C.reviewCount k : ℝ)) ∧
        (k ∈ S₁ ∧ C.stageTwoThreshold S₁ ≤ (C.reviewCount k : ℝ)) := by
  rw [ProductCatalog.meetsTwoStageThresholds_def, ProductCatalog.mem_stageOneShortlist,
    ProductCatalog.mem_stageTwoShortlist]

end CatalogOperations

end Papers.arxiv_2307_09479
