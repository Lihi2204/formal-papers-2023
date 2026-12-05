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

public import PaperLib.Statistics.Bayesian.MismatchedGaussianChannel
public import PaperLib.Statistics.Bayesian.TiltedChannel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2307_09479.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Customer Choice, Logit Demand, and Conjugate Gaussian Updating

This module formalizes the customer choice model, logit demand (via `Real.sigmoid`), randomized
ranking expectations on `PMF (Equiv.Perm (Fin K))`, sequential online review updating, and the
normal-normal conjugate Bayesian posterior on `ProbabilityTheory.gaussianReal` via
`ProbabilityTheory.gaussianChannelPosterior` from Section 3.2.1 of Dipankar Das,
*A Model of Competitive Assortment Planning Algorithm* (`arXiv:2307.09479v1`), under standard
Lean axioms.

## Main declarations

* Search costs (`IsSearchCost`, `IsSearchCostOneIndexed`, `linearSearchCost`): monotonicity,
  injectivity, positivity, and zero- vs. one-indexed conversion bridges.
* Expected utility and discrete choice (`optionExpectedUtility`, `IsOptimalChoice`): price
  interval bounds, outside-option optimality, and existence of utility-maximizing choice.
* Logit demand (`logitDemand`, `productLogitDemand`, `randomizedProductDemand`): bounds on $(0, 1)$,
  surjectivity onto `Set.Ioo 0 1`, derivative `HasDerivAt`, log-odds inversion, and strict
  monotone/antitone comparative statics across posterior quality, price, and rank search cost.
* Review dynamics (`ReviewState.fromHistory`, `ReviewState.avgRating_fromHistory`): proof that
  sequential review updating maintains the exact arithmetic mean of past ratings.
* Conjugate Gaussian updating (`posteriorMean`, `posteriorVariance`, `gaussianPosterior`,
  `gaussianBayesLoss`): proof that tilting the normal prior $\mathcal{N}(\mu_0, \sigma_0^2)$ by
  the Gaussian log-likelihood yields `gaussianReal (posteriorMean ...) (posteriorVariance ...)`
  with exact posterior expectation and quadratic loss minimization.

## Source correspondence

* Section 3.2.1, paragraph *Product rankings and search costs* (`manuscript.tex:128–129`):
  `IsSearchCost`, `IsSearchCostOneIndexed`, `randomizedProductDemand`.
* Section 3.2.1, paragraphs *Customers' valuation* and *Customers' purchase decisions*
  (`manuscript.tex:131–141`, Eq. (1)): `expectedUtility`,
  `exists_isOptimalChoice`, `logitDemand`, `productLogitDemand`.
* Section 3.2.1, paragraph *Customers' belief updating rules* (`manuscript.tex:142–159`,
  Eq. (2), Eq. (3)): `ReviewState.avgRating_fromHistory`,
  `posteriorMean`, `gaussianBayesLoss_eq_add_sq`, `gaussianPosterior_eq_gaussianReal`,
  `integral_id_gaussianPosterior`, `variance_id_gaussianPosterior`.
-/

public section

namespace Papers.arxiv_2307_09479

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Position Search Costs -/

theorem IsSearchCost.apply_zero {g : ℕ → ℝ} (hg : IsSearchCost g) : g 0 = 0 :=
  (isSearchCost_def g).mp hg |>.1

theorem IsSearchCost.strictMono {g : ℕ → ℝ} (hg : IsSearchCost g) : StrictMono g :=
  (isSearchCost_def g).mp hg |>.2

theorem IsSearchCost.monotone {g : ℕ → ℝ} (hg : IsSearchCost g) : Monotone g :=
  hg.strictMono.monotone

theorem IsSearchCost.injective {g : ℕ → ℝ} (hg : IsSearchCost g) : Function.Injective g :=
  hg.strictMono.injective

theorem IsSearchCost.lt_iff {g : ℕ → ℝ} (hg : IsSearchCost g) {i j : ℕ} :
    g i < g j ↔ i < j :=
  hg.strictMono.lt_iff_lt

theorem IsSearchCost.le_iff {g : ℕ → ℝ} (hg : IsSearchCost g) {i j : ℕ} :
    g i ≤ g j ↔ i ≤ j :=
  hg.strictMono.le_iff_le

/-- Every rank $k \in \mathbb{N}$ incurs a non-negative search cost $g(k) \geq 0$. -/
theorem IsSearchCost.nonneg {g : ℕ → ℝ} (hg : IsSearchCost g) (k : ℕ) : 0 ≤ g k := by
  rw [← hg.apply_zero]
  exact hg.monotone (Nat.zero_le k)

/-- Every non-top rank $k > 0$ incurs a strictly positive search cost $g(k) > 0$. -/
theorem IsSearchCost.pos {g : ℕ → ℝ} (hg : IsSearchCost g) {k : ℕ} (hk : 0 < k) : 0 < g k := by
  rw [← hg.apply_zero]
  exact hg.strictMono hk

theorem IsSearchCost.eq_zero_iff {g : ℕ → ℝ} (hg : IsSearchCost g) {k : ℕ} :
    g k = 0 ↔ k = 0 := by
  rw [← hg.apply_zero, hg.injective.eq_iff]

/-- Shifting a 1-indexed search cost by $k \mapsto g(k + 1)$ produces a 0-indexed search cost. -/
theorem IsSearchCostOneIndexed.toZeroIndexed {g : ℕ → ℝ} (hg : IsSearchCostOneIndexed g) :
    IsSearchCost (fun k ↦ g (k + 1)) := by
  rw [isSearchCostOneIndexed_def] at hg
  rw [isSearchCost_def]
  refine ⟨hg.1, fun i j hij ↦ ?_⟩
  exact hg.2 (Nat.le_add_left 1 i) (Nat.add_lt_add_right hij 1)

/-- Shifting a 0-indexed search cost by $j \mapsto g(j - 1)$ produces a 1-indexed search cost. -/
theorem IsSearchCost.toOneIndexed {g : ℕ → ℝ} (hg : IsSearchCost g) :
    IsSearchCostOneIndexed (fun j ↦ g (j - 1)) := by
  rw [isSearchCostOneIndexed_def]
  refine ⟨hg.apply_zero, fun i j hi hij ↦ ?_⟩
  exact hg.strictMono (Nat.sub_lt_sub_right hi hij)

theorem IsSearchCostOneIndexed.nonneg {g : ℕ → ℝ} (hg : IsSearchCostOneIndexed g)
    {j : ℕ} (hj : 1 ≤ j) : 0 ≤ g j := by
  rw [isSearchCostOneIndexed_def] at hg
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact le_of_eq hg.1.symm
  · rw [← hg.1]
    exact le_of_lt (hg.2 le_rfl hlt)

theorem IsSearchCostOneIndexed.pos {g : ℕ → ℝ} (hg : IsSearchCostOneIndexed g)
    {j : ℕ} (hj : 1 < j) : 0 < g j := by
  rw [isSearchCostOneIndexed_def] at hg
  rw [← hg.1]
  exact hg.2 le_rfl hj

theorem isSearchCost_linearSearchCost {c : ℝ} (hc : 0 < c) :
    IsSearchCost (linearSearchCost c) := by
  rw [isSearchCost_def]
  refine ⟨by simp [linearSearchCost_apply], fun i j hij ↦ ?_⟩
  simp only [linearSearchCost_apply]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hc

theorem isSearchCostOneIndexed_linearSearchCost {c : ℝ} (hc : 0 < c) :
    IsSearchCostOneIndexed (fun j ↦ linearSearchCost c (j - 1)) :=
  (isSearchCost_linearSearchCost hc).toOneIndexed

/-! ### Customer Valuation, Choice Set, and Expected Utility Maximization -/

/-- The normalized customer valuation of the outside no-purchase option ($k = 0$) equals `0`. -/
theorem normalizedValuation_outside :
    normalizedValuation outsidePrice outsideQuality outsideSearchCost = 0 := by
  simp [normalizedValuation_def]

theorem expectedUtility_eq_normalizedValuation (μPost p cost : ℝ) :
    expectedUtility μPost p cost = normalizedValuation p μPost cost := by
  rw [expectedUtility_def, normalizedValuation_def]

/-- Expected utility is strictly increasing in the posterior mean quality $\mu_{\mathrm{post}}$. -/
theorem expectedUtility_strictMono_posterior (p cost : ℝ) :
    StrictMono (fun μPost ↦ expectedUtility μPost p cost) := by
  intro μ₁ μ₂ hμ
  simp only [expectedUtility_def]
  linarith

/-- Expected utility is strictly decreasing in the quoted price $p$. -/
theorem expectedUtility_strictAnti_price (μPost cost : ℝ) :
    StrictAnti (fun p ↦ expectedUtility μPost p cost) := by
  intro p₁ p₂ hp
  simp only [expectedUtility_def]
  linarith

/-- Expected utility is strictly decreasing in the position search cost. -/
theorem expectedUtility_strictAnti_cost (μPost p : ℝ) :
    StrictAnti (fun cost ↦ expectedUtility μPost p cost) := by
  intro c₁ c₂ hc
  simp only [expectedUtility_def]
  linarith

/-- Expected utility is strictly decreasing in the display rank $k$ under any search cost $g$. -/
theorem expectedUtility_strictAnti_rank {g : ℕ → ℝ} (hg : IsSearchCost g) (μPost p : ℝ) :
    StrictAnti (fun k ↦ expectedUtility μPost p (g k)) :=
  (expectedUtility_strictAnti_cost μPost p).comp_strictMono hg.strictMono

/-- When quoted prices lie in a non-degenerate price interval $[\underline{p}, \bar{p}]$ with
$\underline{p} < \bar{p}$, expected utility lies in the reversed closed interval. -/
theorem expectedUtility_mem_Icc_of_price_mem_Icc
    {pMin pMax p : ℝ} (hp : p ∈ Set.Icc pMin pMax) (μPost cost : ℝ) :
    expectedUtility μPost p cost ∈
      Set.Icc (expectedUtility μPost pMax cost) (expectedUtility μPost pMin cost) := by
  simp only [Set.mem_Icc, expectedUtility_def] at hp ⊢
  exact ⟨by linarith, by linarith⟩

/-- Expected utility monotonicity across display positions under ranking `γ : Equiv.Perm (Fin K)`
for products sharing identical posterior mean quality and price. -/
theorem expectedUtility_lt_of_rank_lt {K : ℕ} {g : ℕ → ℝ} (hg : IsSearchCost g)
    (μPost p : ℝ) (γ : Equiv.Perm (Fin K)) {k₁ k₂ : Fin K} (hγ : (γ k₁ : ℕ) < (γ k₂ : ℕ)) :
    expectedUtility μPost p (g (γ k₂)) < expectedUtility μPost p (g (γ k₁)) :=
  expectedUtility_strictAnti_rank hg μPost p hγ

/-- For any finite assortment of `K` products and any ranking `γ : Equiv.Perm (Fin K)`, there
exists an option `opt : Option (Fin K)` achieving the maximum expected utility
$\arg\max_{k=0,1,\dots,K} \mathbb{E}[\hat{q}_{n,k,t} - p_k - g(\gamma_k)]$. -/
theorem exists_isOptimalChoice {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ : Equiv.Perm (Fin K)) :
    ∃ opt : Option (Fin K), IsOptimalChoice μPost p g γ opt := by
  let S : Finset (Option (Fin K)) := Finset.univ
  have hS : S.Nonempty := ⟨none, Finset.mem_univ none⟩
  obtain ⟨opt, _, hopt⟩ := S.exists_max_image (optionExpectedUtility μPost p g γ) hS
  exact ⟨opt, (isOptimalChoice_def μPost p g γ opt).mpr fun alt ↦ hopt alt (Finset.mem_univ alt)⟩

/-- Characterization of choosing the outside no-purchase option (`none`). -/
theorem isOptimalChoice_none_iff {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ : Equiv.Perm (Fin K)) :
    IsOptimalChoice μPost p g γ none ↔
      ∀ k : Fin K, expectedUtility (μPost k) (p k) (g (γ k)) ≤ 0 := by
  rw [isOptimalChoice_def]
  constructor
  · intro h k
    simpa [optionExpectedUtility_some, optionExpectedUtility_none] using h (some k)
  · intro h alt
    cases alt with
    | none => simp
    | some k => simpa [optionExpectedUtility_some, optionExpectedUtility_none] using h k

/-- Characterization of choosing product `some k` over all competing products and the outside
option. -/
theorem isOptimalChoice_some_iff {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ : Equiv.Perm (Fin K)) (k : Fin K) :
    IsOptimalChoice μPost p g γ (some k) ↔
      0 ≤ expectedUtility (μPost k) (p k) (g (γ k)) ∧
        ∀ j : Fin K,
          expectedUtility (μPost j) (p j) (g (γ j)) ≤
            expectedUtility (μPost k) (p k) (g (γ k)) := by
  rw [isOptimalChoice_def]
  constructor
  · intro h
    refine ⟨?_, fun j ↦ ?_⟩
    · simpa [optionExpectedUtility_some, optionExpectedUtility_none] using h none
    · simpa [optionExpectedUtility_some] using h (some j)
  · rintro ⟨h0, hj⟩ alt
    cases alt with
    | none => simpa [optionExpectedUtility_some, optionExpectedUtility_none] using h0
    | some j => simpa [optionExpectedUtility_some] using hj j

/-! ### Logit Demand via `Real.sigmoid` and Randomized Ranking Expectations -/

/-- The logit purchase probability is strictly positive for every $\chi \in \mathbb{R}$. -/
theorem logitDemand_pos (χ : ℝ) : 0 < logitDemand χ := by
  rw [logitDemand_eq_sigmoid]
  exact Real.sigmoid_pos χ

theorem logitDemand_nonneg (χ : ℝ) : 0 ≤ logitDemand χ :=
  (logitDemand_pos χ).le

/-- Complementary no-purchase probability $1 - \lambda(\chi) = \frac{1}{1 + \exp(\chi)}$. -/
theorem one_sub_logitDemand (χ : ℝ) :
    1 - logitDemand χ = 1 / (1 + Real.exp χ) := by
  rw [logitDemand_def]
  have hne : 1 + Real.exp χ ≠ 0 := (by positivity : 0 < 1 + Real.exp χ).ne'
  field_simp
  ring

/-- The complementary no-purchase probability $1 - \lambda(\chi)$ is strictly positive. -/
theorem one_sub_logitDemand_pos (χ : ℝ) : 0 < 1 - logitDemand χ := by
  rw [one_sub_logitDemand]
  positivity

/-- The logit purchase probability is strictly less than $1$ for every $\chi \in \mathbb{R}$. -/
theorem logitDemand_lt_one (χ : ℝ) : logitDemand χ < 1 := by
  rw [logitDemand_eq_sigmoid]
  exact Real.sigmoid_lt_one χ

theorem logitDemand_le_one (χ : ℝ) : logitDemand χ ≤ 1 :=
  (logitDemand_lt_one χ).le

theorem logitDemand_mem_Ioo (χ : ℝ) : logitDemand χ ∈ Set.Ioo 0 1 :=
  ⟨logitDemand_pos χ, logitDemand_lt_one χ⟩

/-- Reflection symmetry of the logit demand function: $\lambda(-\chi) = 1 - \lambda(\chi)$. -/
theorem logitDemand_neg (χ : ℝ) : logitDemand (-χ) = 1 - logitDemand χ := by
  rw [logitDemand_eq_sigmoid, logitDemand_eq_sigmoid, Real.sigmoid_neg]

theorem logitDemand_zero : logitDemand 0 = 1 / 2 := by
  rw [logitDemand_eq_sigmoid, Real.sigmoid_zero, one_div]

/-- The odds ratio $\frac{\lambda(\chi)}{1 - \lambda(\chi)}$ equals $\exp(\chi)$. -/
theorem logitDemand_div_one_sub (χ : ℝ) :
    logitDemand χ / (1 - logitDemand χ) = Real.exp χ := by
  rw [one_sub_logitDemand, logitDemand_def]
  have hne : 1 + Real.exp χ ≠ 0 := (by positivity : 0 < 1 + Real.exp χ).ne'
  field_simp

/-- Log-odds inversion identity:
$\ln\left(\frac{\lambda(\chi)}{1 - \lambda(\chi)}\right) = \chi$. -/
theorem log_logitDemand_div_one_sub (χ : ℝ) :
    Real.log (logitDemand χ / (1 - logitDemand χ)) = χ := by
  rw [logitDemand_div_one_sub, Real.log_exp]

/-- The logit demand function is strictly increasing on $\mathbb{R}$. -/
theorem logitDemand_strictMono : StrictMono logitDemand := by
  intro χ₁ χ₂ hχ
  rw [logitDemand_eq_sigmoid, logitDemand_eq_sigmoid]
  exact Real.sigmoid_strictMono hχ

theorem logitDemand_lt_logitDemand_iff {χ₁ χ₂ : ℝ} :
    logitDemand χ₁ < logitDemand χ₂ ↔ χ₁ < χ₂ :=
  logitDemand_strictMono.lt_iff_lt

theorem logitDemand_le_logitDemand_iff {χ₁ χ₂ : ℝ} :
    logitDemand χ₁ ≤ logitDemand χ₂ ↔ χ₁ ≤ χ₂ :=
  logitDemand_strictMono.le_iff_le

theorem logitDemand_injective : Function.Injective logitDemand :=
  logitDemand_strictMono.injective

theorem logitDemand_eq_logitDemand_iff {χ₁ χ₂ : ℝ} :
    logitDemand χ₁ = logitDemand χ₂ ↔ χ₁ = χ₂ :=
  logitDemand_injective.eq_iff

/-- Exact range of the logit demand function over $\mathbb{R}$ is the open interval $(0, 1)$. -/
theorem range_logitDemand : Set.range logitDemand = Set.Ioo 0 1 := by
  have hfun : logitDemand = Real.sigmoid := funext logitDemand_eq_sigmoid
  rw [hfun]
  exact Real.range_sigmoid

/-- The derivative of `logitDemand` at `χ` is $\lambda(\chi)(1 - \lambda(\chi))$. -/
theorem hasDerivAt_logitDemand (χ : ℝ) :
    HasDerivAt logitDemand (logitDemand χ * (1 - logitDemand χ)) χ := by
  have hfun : logitDemand = Real.sigmoid := funext logitDemand_eq_sigmoid
  simpa [hfun] using Real.hasDerivAt_sigmoid χ

/-- Purchasing has probability at least $1/2$ iff expected utility beats the outside option
($0$). -/
theorem logitDemand_ge_half_iff {χ : ℝ} : 1 / 2 ≤ logitDemand χ ↔ 0 ≤ χ := by
  rw [← logitDemand_zero, logitDemand_le_logitDemand_iff]

theorem productLogitDemand_eq_exp_div (μPost p cost : ℝ) :
    productLogitDemand μPost p cost =
      Real.exp (μPost - p - cost) / (1 + Real.exp (μPost - p - cost)) := by
  rw [productLogitDemand_def, logitDemand_def, expectedUtility_def]

theorem productLogitDemand_pos (μPost p cost : ℝ) : 0 < productLogitDemand μPost p cost := by
  rw [productLogitDemand_def]
  exact logitDemand_pos _

theorem productLogitDemand_lt_one (μPost p cost : ℝ) : productLogitDemand μPost p cost < 1 := by
  rw [productLogitDemand_def]
  exact logitDemand_lt_one _

theorem one_sub_productLogitDemand_pos (μPost p cost : ℝ) :
    0 < 1 - productLogitDemand μPost p cost := by
  rw [productLogitDemand_def]
  exact one_sub_logitDemand_pos _

/-- Product demand is strictly increasing in the posterior mean quality $\mu_{\mathrm{post}}$. -/
theorem productLogitDemand_strictMono_posterior (p cost : ℝ) :
    StrictMono (fun μPost ↦ productLogitDemand μPost p cost) := by
  intro μ₁ μ₂ hμ
  simp only [productLogitDemand_def]
  exact logitDemand_strictMono (expectedUtility_strictMono_posterior p cost hμ)

/-- Product demand is strictly decreasing in the price $p$. -/
theorem productLogitDemand_strictAnti_price (μPost cost : ℝ) :
    StrictAnti (fun p ↦ productLogitDemand μPost p cost) := by
  intro p₁ p₂ hp
  simp only [productLogitDemand_def]
  exact logitDemand_strictMono (expectedUtility_strictAnti_price μPost cost hp)

/-- Product demand is strictly decreasing in the position search cost. -/
theorem productLogitDemand_strictAnti_cost (μPost p : ℝ) :
    StrictAnti (fun cost ↦ productLogitDemand μPost p cost) := by
  intro c₁ c₂ hc
  simp only [productLogitDemand_def]
  exact logitDemand_strictMono (expectedUtility_strictAnti_cost μPost p hc)

/-- Product demand is strictly decreasing in display rank `k` under any search cost `g`. -/
theorem productLogitDemand_strictAnti_rank {g : ℕ → ℝ} (hg : IsSearchCost g) (μPost p : ℝ) :
    StrictAnti (fun k ↦ productLogitDemand μPost p (g k)) :=
  (productLogitDemand_strictAnti_cost μPost p).comp_strictMono hg.strictMono

private theorem sum_pmf_toReal {α : Type*} [Fintype α] (ν : PMF α) :
    ∑ a : α, (ν a).toReal = 1 := by
  have htsum : ∑ a : α, ν a = 1 := by
    simpa [tsum_fintype] using ν.tsum_coe
  have hfin : ∀ a ∈ (Finset.univ : Finset α), ν a ≠ ⊤ := fun a _ ↦ ν.apply_ne_top a
  rw [← ENNReal.toReal_sum hfin, htsum, ENNReal.toReal_one]

/-- Under a deterministic ranking `PMF.pure γ₀`, randomized demand reduces to point demand. -/
@[simp]
theorem randomizedProductDemand_pure {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (γ₀ : Equiv.Perm (Fin K)) (k : Fin K) :
    randomizedProductDemand μPost p g (PMF.pure γ₀) k =
      productLogitDemand (μPost k) (p k) (g (γ₀ k)) := by
  rw [randomizedProductDemand_def]
  rw [Finset.sum_eq_single γ₀]
  · simp
  · intro γ _ hne
    simp [PMF.pure_apply, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ γ₀))

/-- Expected logit purchase probability under any randomized ranking $\nu \in \triangle(\Gamma^K)$
lies strictly in $(0, 1)$. -/
theorem randomizedProductDemand_mem_Ioo {K : ℕ} (μPost p : Fin K → ℝ) (g : ℕ → ℝ)
    (ν : PMF (Equiv.Perm (Fin K))) (k : Fin K) :
    randomizedProductDemand μPost p g ν k ∈ Set.Ioo 0 1 := by
  rw [randomizedProductDemand_def]
  have hsum : ∑ γ : Equiv.Perm (Fin K), (ν γ).toReal = 1 := sum_pmf_toReal ν
  obtain ⟨γ₀, hγ₀⟩ := ν.support_nonempty
  have hγ₀_pos : 0 < (ν γ₀).toReal :=
    ENNReal.toReal_pos ((ν.mem_support_iff γ₀).mp hγ₀) (ν.apply_ne_top γ₀)
  have hpos : 0 < ∑ γ : Equiv.Perm (Fin K),
      (ν γ).toReal * productLogitDemand (μPost k) (p k) (g (γ k)) := by
    have hle :
        (ν γ₀).toReal * productLogitDemand (μPost k) (p k) (g (γ₀ k)) ≤
          ∑ γ : Equiv.Perm (Fin K),
            (ν γ).toReal * productLogitDemand (μPost k) (p k) (g (γ k)) :=
      Finset.single_le_sum
        (f := fun γ : Equiv.Perm (Fin K) ↦
          (ν γ).toReal * productLogitDemand (μPost k) (p k) (g (γ k)))
        (fun γ _ ↦ mul_nonneg ENNReal.toReal_nonneg (productLogitDemand_pos _ _ _).le)
        (Finset.mem_univ γ₀)
    exact lt_of_lt_of_le (mul_pos hγ₀_pos (productLogitDemand_pos _ _ _)) hle
  have hlt : ∑ γ : Equiv.Perm (Fin K),
      (ν γ).toReal * productLogitDemand (μPost k) (p k) (g (γ k)) < 1 := by
    have hsplit :
        ∑ γ : Equiv.Perm (Fin K),
            (ν γ).toReal * productLogitDemand (μPost k) (p k) (g (γ k)) ≤
          (ν γ₀).toReal * productLogitDemand (μPost k) (p k) (g (γ₀ k)) +
            ∑ γ ∈ Finset.univ.erase γ₀, (ν γ).toReal := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun γ : Equiv.Perm (Fin K) ↦
          (ν γ).toReal * productLogitDemand (μPost k) (p k) (g (γ k)))
        (Finset.mem_univ γ₀)]
      refine add_le_add le_rfl (Finset.sum_le_sum fun γ _ ↦ ?_)
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (productLogitDemand_lt_one _ _ _).le
    have hsum_split :
        (ν γ₀).toReal + ∑ γ ∈ Finset.univ.erase γ₀, (ν γ).toReal = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun γ ↦ (ν γ).toReal) (Finset.mem_univ γ₀), hsum]
    have hstrict :
        (ν γ₀).toReal * productLogitDemand (μPost k) (p k) (g (γ₀ k)) < (ν γ₀).toReal :=
      mul_lt_of_lt_one_right hγ₀_pos (productLogitDemand_lt_one _ _ _)
    linarith
  exact ⟨hpos, hlt⟩

theorem randomizedProductDemand_strictMono_posterior {K : ℕ} (p : Fin K → ℝ) (g : ℕ → ℝ)
    (ν : PMF (Equiv.Perm (Fin K))) (k : Fin K) :
    StrictMono (fun μPost_k ↦
      randomizedProductDemand (Function.update (fun _ ↦ 0) k μPost_k) p g ν k) := by
  intro μ₁ μ₂ hμ
  simp only [randomizedProductDemand_def, Function.update_self]
  obtain ⟨γ₀, hγ₀⟩ := ν.support_nonempty
  have hγ₀_pos : 0 < (ν γ₀).toReal :=
    ENNReal.toReal_pos ((ν.mem_support_iff γ₀).mp hγ₀) (ν.apply_ne_top γ₀)
  refine Finset.sum_lt_sum (fun γ _ ↦ ?_) ⟨γ₀, Finset.mem_univ γ₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (productLogitDemand_strictMono_posterior (p k) (g (γ k)) hμ).le ENNReal.toReal_nonneg
  · exact mul_lt_mul_of_pos_left
      (productLogitDemand_strictMono_posterior (p k) (g (γ₀ k)) hμ) hγ₀_pos

/-! ### Review Platform State and Sequential Updating -/

/-- Appending a single step observation `obs` updates `ReviewState.fromHistory`. -/
theorem ReviewState.fromHistory_concat (hist : List (Option ℝ)) (obs : Option ℝ) :
    ReviewState.fromHistory (hist ++ [obs]) = (ReviewState.fromHistory hist).updateStep obs := by
  simp [ReviewState.fromHistory_append]

private theorem reviewCount_foldl_updateStep (hist : List (Option ℝ)) (s : ReviewState) :
    (hist.foldl ReviewState.updateStep s).reviewCount =
      s.reviewCount + (hist.filterMap id).length := by
  induction hist generalizing s with
  | nil => simp
  | cons obs tl ih =>
    cases obs with
    | none =>
      simp only [List.foldl_cons, ReviewState.updateStep_none, List.filterMap, id_eq]
      exact ih s
    | some q =>
      simp only [List.foldl_cons, ReviewState.updateStep_some, List.filterMap, id_eq,
        List.length_cons, ih, ReviewState.updatePurchase_reviewCount]
      omega

private theorem totalRating_foldl_updateStep (hist : List (Option ℝ)) (s : ReviewState) :
    (hist.foldl ReviewState.updateStep s).totalRating =
      s.totalRating + (hist.filterMap id).sum := by
  induction hist generalizing s with
  | nil => simp
  | cons obs tl ih =>
    cases obs with
    | none =>
      simp only [List.foldl_cons, ReviewState.updateStep_none, List.filterMap, id_eq]
      exact ih s
    | some q =>
      simp only [List.foldl_cons, ReviewState.updateStep_some, List.filterMap, id_eq,
        List.sum_cons, ih, ReviewState.totalRating_updatePurchase]
      ring

/-- The review count after processing `hist` equals the number of purchasing customers. -/
@[simp]
theorem ReviewState.reviewCount_fromHistory (hist : List (Option ℝ)) :
    (ReviewState.fromHistory hist).reviewCount = (hist.filterMap id).length := by
  rw [ReviewState.fromHistory_def, reviewCount_foldl_updateStep, ReviewState.initial_reviewCount,
    zero_add]

/-- The cumulative rating sum after processing `hist` equals the sum of all reported ratings. -/
@[simp]
theorem ReviewState.totalRating_fromHistory (hist : List (Option ℝ)) :
    (ReviewState.fromHistory hist).totalRating = (hist.filterMap id).sum := by
  rw [ReviewState.fromHistory_def, totalRating_foldl_updateStep, ReviewState.totalRating_initial,
    zero_add]

/-- When at least one purchase has occurred, the recursive platform state update computes the
exact sample mean $\bar{q}_t = \frac{1}{n_t} \sum_{i=1}^{n_t} q_{t(i)}$ of reported ratings. -/
theorem ReviewState.avgRating_fromHistory (hist : List (Option ℝ))
    (h : (hist.filterMap id).length ≠ 0) :
    (ReviewState.fromHistory hist).avgRating =
      (hist.filterMap id).sum / ((hist.filterMap id).length : ℝ) := by
  have htot := ReviewState.totalRating_fromHistory hist
  rw [ReviewState.totalRating_def, ReviewState.reviewCount_fromHistory] at htot
  have hne : ((hist.filterMap id).length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  rw [← htot, mul_div_cancel_left₀ _ hne]

/-! ### Bayesian Posterior Mean, Quadratic Objective, and Gaussian Updating -/

theorem varianceRatio_nonneg (σ₀ σ : ℝ) : 0 ≤ varianceRatio σ₀ σ := by
  rw [varianceRatio_def]
  positivity

theorem varianceRatio_pos {σ₀ σ : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) :
    0 < varianceRatio σ₀ σ := by
  rw [varianceRatio_def]
  positivity

theorem posteriorMean_eq_weights (μ₀ ρ : ℝ) (s : ReviewState) :
    posteriorMean μ₀ ρ s = priorWeight ρ s * μ₀ + sampleWeight ρ s * s.avgRating := by
  rw [posteriorMean_def, priorWeight_def, sampleWeight_def]

private theorem mul_reviewCount_add_one_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ReviewState) :
    0 < ρ * (s.reviewCount : ℝ) + 1 := by
  positivity

private theorem mul_reviewCount_add_one_ne_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ReviewState) :
    ρ * (s.reviewCount : ℝ) + 1 ≠ 0 :=
  (mul_reviewCount_add_one_pos hρ s).ne'

theorem priorWeight_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ReviewState) : 0 < priorWeight ρ s := by
  rw [priorWeight_def]
  have := mul_reviewCount_add_one_pos hρ s
  positivity

theorem priorWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ReviewState) : 0 ≤ priorWeight ρ s :=
  (priorWeight_pos hρ s).le

theorem sampleWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ReviewState) : 0 ≤ sampleWeight ρ s := by
  rw [sampleWeight_def]
  have := mul_reviewCount_add_one_pos hρ s
  positivity

theorem sampleWeight_pos {ρ : ℝ} (hρ : 0 < ρ) {s : ReviewState} (hs : 0 < s.reviewCount) :
    0 < sampleWeight ρ s := by
  rw [sampleWeight_def]
  have hnum : 0 < ρ * (s.reviewCount : ℝ) := mul_pos hρ (Nat.cast_pos.mpr hs)
  have hden : 0 < ρ * (s.reviewCount : ℝ) + 1 := by linarith
  exact div_pos hnum hden

/-- The prior weight and sample-mean weight sum to $1$, forming a convex combination when
$\rho \geq 0$. -/
@[simp]
theorem priorWeight_add_sampleWeight {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ReviewState) :
    priorWeight ρ s + sampleWeight ρ s = 1 := by
  rw [priorWeight_def, sampleWeight_def]
  have hne := mul_reviewCount_add_one_ne_zero hρ s
  field_simp
  ring

/-- At the initial state $(0, 0)$ with zero reviews, the posterior mean equals $\mu_0$. -/
@[simp]
theorem posteriorMean_initial (μ₀ ρ : ℝ) :
    posteriorMean μ₀ ρ ReviewState.initial = μ₀ := by
  simp [posteriorMean_def]

theorem posteriorMean_of_reviewCount_eq_zero (μ₀ ρ : ℝ) {s : ReviewState}
    (hs : s.reviewCount = 0) : posteriorMean μ₀ ρ s = μ₀ := by
  simp [posteriorMean_def, hs]

theorem posteriorMean_eq_div (μ₀ ρ : ℝ) (s : ReviewState) :
    posteriorMean μ₀ ρ s =
      (μ₀ + ρ * s.totalRating) / (ρ * (s.reviewCount : ℝ) + 1) := by
  rw [posteriorMean_def, ReviewState.totalRating_def]
  ring

/-- The Bayesian posterior mean lies above $\min(\mu_0, \bar{q}_t)$. -/
theorem min_le_posteriorMean {ρ : ℝ} (hρ : 0 ≤ ρ) (μ₀ : ℝ) (s : ReviewState) :
    min μ₀ s.avgRating ≤ posteriorMean μ₀ ρ s := by
  rw [posteriorMean_eq_weights]
  have hw₀ : 0 ≤ priorWeight ρ s := priorWeight_nonneg hρ s
  have hw₁ : 0 ≤ sampleWeight ρ s := sampleWeight_nonneg hρ s
  have hsum : priorWeight ρ s + sampleWeight ρ s = 1 := priorWeight_add_sampleWeight hρ s
  have h1 : priorWeight ρ s * min μ₀ s.avgRating ≤ priorWeight ρ s * μ₀ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hw₀
  have h2 : sampleWeight ρ s * min μ₀ s.avgRating ≤ sampleWeight ρ s * s.avgRating :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hw₁
  calc
    min μ₀ s.avgRating = (priorWeight ρ s + sampleWeight ρ s) * min μ₀ s.avgRating := by
      rw [hsum, one_mul]
    _ = priorWeight ρ s * min μ₀ s.avgRating + sampleWeight ρ s * min μ₀ s.avgRating := by ring
    _ ≤ priorWeight ρ s * μ₀ + sampleWeight ρ s * s.avgRating := add_le_add h1 h2

/-- The Bayesian posterior mean lies below $\max(\mu_0, \bar{q}_t)$. -/
theorem posteriorMean_le_max {ρ : ℝ} (hρ : 0 ≤ ρ) (μ₀ : ℝ) (s : ReviewState) :
    posteriorMean μ₀ ρ s ≤ max μ₀ s.avgRating := by
  rw [posteriorMean_eq_weights]
  have hw₀ : 0 ≤ priorWeight ρ s := priorWeight_nonneg hρ s
  have hw₁ : 0 ≤ sampleWeight ρ s := sampleWeight_nonneg hρ s
  have hsum : priorWeight ρ s + sampleWeight ρ s = 1 := priorWeight_add_sampleWeight hρ s
  have h1 : priorWeight ρ s * μ₀ ≤ priorWeight ρ s * max μ₀ s.avgRating :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hw₀
  have h2 : sampleWeight ρ s * s.avgRating ≤ sampleWeight ρ s * max μ₀ s.avgRating :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hw₁
  calc
    priorWeight ρ s * μ₀ + sampleWeight ρ s * s.avgRating
      ≤ priorWeight ρ s * max μ₀ s.avgRating + sampleWeight ρ s * max μ₀ s.avgRating :=
      add_le_add h1 h2
    _ = (priorWeight ρ s + sampleWeight ρ s) * max μ₀ s.avgRating := by ring
    _ = max μ₀ s.avgRating := by rw [hsum, one_mul]

/-- For $\rho \geq 0$, the posterior mean lies between $\mu_0$ and $\bar{q}_t$. -/
theorem posteriorMean_mem_Icc {ρ : ℝ} (hρ : 0 ≤ ρ) (μ₀ : ℝ) (s : ReviewState) :
    posteriorMean μ₀ ρ s ∈ Set.Icc (min μ₀ s.avgRating) (max μ₀ s.avgRating) :=
  ⟨min_le_posteriorMean hρ μ₀ s, posteriorMean_le_max hρ μ₀ s⟩

/-- The posterior mean is strictly increasing in the prior mean $\mu_0$ for $\rho \geq 0$. -/
theorem posteriorMean_strictMono_prior {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ReviewState) :
    StrictMono (fun μ₀ ↦ posteriorMean μ₀ ρ s) := by
  intro μ₁ μ₂ hμ
  simp only [posteriorMean_eq_weights]
  have hw₀ : 0 < priorWeight ρ s := priorWeight_pos hρ s
  linarith [mul_lt_mul_of_pos_left hμ hw₀]

/-- When $\rho > 0$ and $n > 0$, the posterior mean is strictly increasing in $\bar{q}_t$. -/
theorem posteriorMean_strictMono_avgRating (μ₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) :
    StrictMono (fun qBar ↦ posteriorMean μ₀ ρ ⟨n, qBar⟩) := by
  intro q₁ q₂ hq
  simp only [posteriorMean_def]
  have hnum : 0 < ρ * (n : ℝ) := mul_pos hρ (Nat.cast_pos.mpr hn)
  have hden : 0 < ρ * (n : ℝ) + 1 := by linarith
  have hw₁ : 0 < ρ * (n : ℝ) / (ρ * (n : ℝ) + 1) := div_pos hnum hden
  linarith [mul_lt_mul_of_pos_left hq hw₁]

/-- Deviation of the posterior mean from the sample mean:
$\mu_t - \bar{q}_t = \frac{\mu_0 - \bar{q}_t}{\rho n_t + 1}$. -/
theorem posteriorMean_sub_avgRating {ρ : ℝ} (hρ : 0 ≤ ρ) (μ₀ : ℝ) (s : ReviewState) :
    posteriorMean μ₀ ρ s - s.avgRating =
      (μ₀ - s.avgRating) / (ρ * (s.reviewCount : ℝ) + 1) := by
  rw [posteriorMean_def]
  have hne := mul_reviewCount_add_one_ne_zero hρ s
  field_simp
  ring

/-- Absolute shrinkage of the posterior mean toward the sample mean:
$|\mu_t - \bar{q}_t| = \frac{|\mu_0 - \bar{q}_t|}{\rho n_t + 1}$. -/
theorem abs_posteriorMean_sub_avgRating {ρ : ℝ} (hρ : 0 ≤ ρ) (μ₀ : ℝ) (s : ReviewState) :
    |posteriorMean μ₀ ρ s - s.avgRating| =
      |μ₀ - s.avgRating| / (ρ * (s.reviewCount : ℝ) + 1) := by
  rw [posteriorMean_sub_avgRating hρ, abs_div,
    abs_of_pos (mul_reviewCount_add_one_pos hρ s)]

private theorem sum_map_sub_sq (qs : List ℝ) (μ : ℝ) :
    (qs.map (fun q ↦ (q - μ) ^ 2)).sum =
      (qs.map (fun q ↦ q ^ 2)).sum - 2 * μ * qs.sum + (qs.length : ℝ) * μ ^ 2 := by
  induction qs with
  | nil => simp
  | cons q tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- Completion-of-the-square identity for the normal-normal conjugate Bayesian objective. -/
theorem gaussianBayesLoss_eq_add_sq {σ₀ σ : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0)
    (μ₀ : ℝ) (qs : List ℝ) (s : ReviewState)
    (hlen : s.reviewCount = qs.length) (htot : s.totalRating = qs.sum) (μ : ℝ) :
    gaussianBayesLoss μ₀ σ₀ σ qs μ =
      ((1 + varianceRatio σ₀ σ * (s.reviewCount : ℝ)) / σ₀ ^ 2) *
        (μ - posteriorMean μ₀ (varianceRatio σ₀ σ) s) ^ 2 +
      gaussianBayesLoss μ₀ σ₀ σ qs (posteriorMean μ₀ (varianceRatio σ₀ σ) s) := by
  have hlen' : (qs.length : ℝ) = (s.reviewCount : ℝ) := by exact_mod_cast hlen.symm
  rw [gaussianBayesLoss_def, gaussianBayesLoss_def, sum_map_sub_sq qs μ,
    sum_map_sub_sq qs (posteriorMean μ₀ (varianceRatio σ₀ σ) s), hlen', ← htot]
  rw [posteriorMean_def, varianceRatio_def, ReviewState.totalRating_def]
  have hσ₀2 : σ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₀
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hden : σ₀ ^ 2 / σ ^ 2 * (s.reviewCount : ℝ) + 1 ≠ 0 :=
    (by positivity : 0 < σ₀ ^ 2 / σ ^ 2 * (s.reviewCount : ℝ) + 1).ne'
  field_simp
  ring

/-- The Bayesian posterior mean globally minimizes `gaussianBayesLoss`. -/
theorem gaussianBayesLoss_posteriorMean_le {σ₀ σ : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0)
    (μ₀ : ℝ) (qs : List ℝ) (s : ReviewState)
    (hlen : s.reviewCount = qs.length) (htot : s.totalRating = qs.sum) (μ : ℝ) :
    gaussianBayesLoss μ₀ σ₀ σ qs (posteriorMean μ₀ (varianceRatio σ₀ σ) s) ≤
      gaussianBayesLoss μ₀ σ₀ σ qs μ := by
  rw [gaussianBayesLoss_eq_add_sq hσ₀ hσ μ₀ qs s hlen htot μ]
  have hρ : 0 ≤ varianceRatio σ₀ σ := varianceRatio_nonneg σ₀ σ
  have hterm : 0 ≤ ((1 + varianceRatio σ₀ σ * (s.reviewCount : ℝ)) / σ₀ ^ 2) *
      (μ - posteriorMean μ₀ (varianceRatio σ₀ σ) s) ^ 2 := by
    positivity
  linarith

/-- The Bayesian posterior mean is the unique global minimizer of `gaussianBayesLoss`. -/
theorem gaussianBayesLoss_eq_min_iff {σ₀ σ : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0)
    (μ₀ : ℝ) (qs : List ℝ) (s : ReviewState)
    (hlen : s.reviewCount = qs.length) (htot : s.totalRating = qs.sum) (μ : ℝ) :
    gaussianBayesLoss μ₀ σ₀ σ qs μ =
      gaussianBayesLoss μ₀ σ₀ σ qs (posteriorMean μ₀ (varianceRatio σ₀ σ) s) ↔
      μ = posteriorMean μ₀ (varianceRatio σ₀ σ) s := by
  constructor
  · intro heq
    rw [gaussianBayesLoss_eq_add_sq hσ₀ hσ μ₀ qs s hlen htot μ] at heq
    have hzero : ((1 + varianceRatio σ₀ σ * (s.reviewCount : ℝ)) / σ₀ ^ 2) *
        (μ - posteriorMean μ₀ (varianceRatio σ₀ σ) s) ^ 2 = 0 := by linarith
    have hρ : 0 ≤ varianceRatio σ₀ σ := varianceRatio_nonneg σ₀ σ
    have hcoeff : 0 < (1 + varianceRatio σ₀ σ * (s.reviewCount : ℝ)) / σ₀ ^ 2 := by
      have : 0 < σ₀ ^ 2 := by positivity
      positivity
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exfalso; exact hcoeff.ne' h1
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro rfl; rfl

/-! ### Measure-Theoretic Conjugate Gaussian Posterior via `MismatchedGaussianChannel` -/

private theorem tilted_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable (fun x ↦ Real.exp (f x)) μ) (c : ℝ) :
    μ.tilted (fun x ↦ f x + c) = μ.tilted f := by
  have hZ_pos : 0 < ∫ x, Real.exp (f x) ∂μ := MeasureTheory.integral_exp_pos hf
  have heq : (fun y ↦ Real.exp (f y + c)) = fun y ↦ Real.exp c * Real.exp (f y) := by
    ext y
    rw [Real.exp_add, mul_comm]
  have hZ_add : ∫ y, Real.exp (f y + c) ∂μ = Real.exp c * ∫ y, Real.exp (f y) ∂μ := by
    rw [heq, integral_const_mul]
  ext s hs
  rw [MeasureTheory.tilted_apply' _ _ hs, MeasureTheory.tilted_apply' _ _ hs]
  congr 1
  ext x
  rw [Real.exp_add, hZ_add]
  have hexpc : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  congr 1
  field_simp [hexpc, hZ_pos.ne']

private theorem measurable_sum_map_sq (qs : List ℝ) :
    Measurable (fun μ : ℝ ↦ (qs.map (fun q ↦ (q - μ) ^ 2)).sum) := by
  induction qs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact measurable_const
  | cons q tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((measurable_const.sub measurable_id).pow_const 2).add ih

private theorem integrable_exp_neg_sum_map_sq
    (μ₀ : ℝ) (v₀ v : ℝ≥0) (qs : List ℝ) :
    Integrable (fun μ ↦ Real.exp (-(qs.map (fun q ↦ (q - μ) ^ 2)).sum / (2 * (v : ℝ))))
      (gaussianReal μ₀ v₀) := by
  refine Integrable.of_bound
    (((measurable_sum_map_sq qs).neg.div_const (2 * (v : ℝ))).exp.aestronglyMeasurable) 1
    (ae_of_all _ fun μ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hsum : 0 ≤ (qs.map (fun q ↦ (q - μ) ^ 2)).sum :=
    List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
      exact sq_nonneg (q - μ)
  have hv : 0 ≤ 2 * (v : ℝ) := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum) hv

/-- With zero observed ratings (`qs = []`), the conjugate posterior equals the Gaussian prior. -/
@[simp]
theorem gaussianPosterior_nil (μ₀ : ℝ) (v₀ v : ℝ≥0) :
    gaussianPosterior μ₀ v₀ v [] = gaussianReal μ₀ v₀ := by
  rw [gaussianPosterior_def]
  simp only [List.map_nil, List.sum_nil, neg_zero, zero_div]
  exact MeasureTheory.tilted_zero (gaussianReal μ₀ v₀)

/-- Equivalence between tilting by the sum of normal Gaussian log-densities
$\sum_{i=1}^n \log f(q_i \mid \mu, v)$ and `gaussianPosterior μ₀ v₀ v qs`. -/
theorem gaussianPosterior_eq_tilted_log_pdf
    (μ₀ : ℝ) (v₀ : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) (qs : List ℝ) :
    (gaussianReal μ₀ v₀).tilted
        (fun μ ↦ (qs.map (fun q ↦ Real.log (gaussianPDFReal μ v q))).sum) =
      gaussianPosterior μ₀ v₀ v qs := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcpos : 0 < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    positivity [Real.pi_pos]
  let c : ℝ := Real.log ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
  have hlog : ∀ q μ : ℝ,
      Real.log (gaussianPDFReal μ v q) = -(q - μ) ^ 2 / (2 * (v : ℝ)) + c := by
    intro q μ
    rw [gaussianPDFReal_def, Real.log_mul hcpos.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
  have hfun :
      (fun μ : ℝ ↦ (qs.map (fun q ↦ Real.log (gaussianPDFReal μ v q))).sum) =
        fun μ : ℝ ↦ -(qs.map (fun q ↦ (q - μ) ^ 2)).sum / (2 * (v : ℝ)) +
          (qs.length : ℝ) * c := by
    ext μ
    induction qs with
    | nil => simp
    | cons q tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih,
        hlog q μ]
      ring
  rw [hfun, gaussianPosterior_def]
  exact tilted_add_const (gaussianReal μ₀ v₀)
    (integrable_exp_neg_sum_map_sq μ₀ v₀ v qs) ((qs.length : ℝ) * c)

/-- When at least one rating has been observed (`qs ≠ []`), `gaussianPosterior` equals
`gaussianChannelPosterior (gaussianReal μ₀ v₀) (n / v) qBar` from `MismatchedGaussianChannel`. -/
theorem gaussianPosterior_eq_gaussianChannelPosterior
    (μ₀ : ℝ) (v₀ : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) {qs : List ℝ} (hqs : qs ≠ []) :
    gaussianPosterior μ₀ v₀ v qs =
      gaussianChannelPosterior (gaussianReal μ₀ v₀)
        ((qs.length : ℝ) / (v : ℝ)) (qs.sum / (qs.length : ℝ)) := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlenpos : 0 < (qs.length : ℝ) :=
    Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hqs)
  have hωpos : 0 < (qs.length : ℝ) / (v : ℝ) := div_pos hlenpos hvpos
  let ω : ℝ := (qs.length : ℝ) / (v : ℝ)
  let y : ℝ := qs.sum / (qs.length : ℝ)
  let c : ℝ := -(qs.map (fun q ↦ q ^ 2)).sum / (2 * (v : ℝ))
  have hfun :
      (fun μ ↦ -(qs.map (fun q ↦ (q - μ) ^ 2)).sum / (2 * (v : ℝ))) =
        fun μ ↦ (ω * y) * μ - ω * μ ^ 2 / 2 + c := by
    ext μ
    rw [sum_map_sub_sq qs μ]
    dsimp only [ω, y, c]
    field_simp [hvpos.ne', hlenpos.ne']
    ring
  rw [gaussianPosterior_def, hfun, gaussianChannelPosterior_def, tiltedPosterior_def]
  exact tilted_add_const (gaussianReal μ₀ v₀)
    (integrable_exp_tilted (gaussianReal μ₀ v₀) hωpos (ω * y)) c

/-- **Conjugate normal-normal posterior law**: for prior $\mathcal{N}(\mu_0, v_0)$, observation
variance $v = \sigma^2 > 0$, and observed review ratings `qs` summarized by `s = (n, qBar)`, the
Bayesian posterior measure is Gaussian with mean `posteriorMean μ₀ (v₀ / v) s` and variance
`posteriorVariance v₀ v s.reviewCount`. -/
theorem gaussianPosterior_eq_gaussianReal
    (μ₀ : ℝ) (v₀ : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) (qs : List ℝ) (s : ReviewState)
    (hlen : s.reviewCount = qs.length) (htot : s.totalRating = qs.sum) :
    gaussianPosterior μ₀ v₀ v qs =
      gaussianReal (posteriorMean μ₀ ((v₀ : ℝ) / (v : ℝ)) s)
        (posteriorVariance v₀ v s.reviewCount) := by
  by_cases hqs : qs = []
  · subst hqs
    have hzero : s.reviewCount = 0 := by simpa using hlen
    rw [gaussianPosterior_nil, posteriorMean_of_reviewCount_eq_zero _ _ hzero,
      hzero, posteriorVariance_zero]
  · have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hlenpos : 0 < (qs.length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hqs)
    have hωpos : 0 < (qs.length : ℝ) / (v : ℝ) := div_pos hlenpos hvpos
    rw [gaussianPosterior_eq_gaussianChannelPosterior μ₀ v₀ hv hqs,
      gaussianChannelPosterior_gaussianReal μ₀ v₀ hωpos]
    congr 1
    · rw [posteriorMean_eq_div, hlen, htot]
      field_simp [hvpos.ne', hlenpos.ne']
      ring
    · rw [posteriorVariance_def, hlen]
      congr 2
      ring

/-- Exact Bayesian posterior expectation identity Eq. (2):
$\mathbb{E}[\mu \mid \Phi_t] = \mu_t = \frac{1}{\rho n_t + 1} \mu_0 +
\frac{\rho n_t}{\rho n_t + 1} \bar{q}_t$. -/
theorem integral_id_gaussianPosterior
    (μ₀ : ℝ) (v₀ : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) (qs : List ℝ) (s : ReviewState)
    (hlen : s.reviewCount = qs.length) (htot : s.totalRating = qs.sum) :
    ∫ μ, μ ∂gaussianPosterior μ₀ v₀ v qs = posteriorMean μ₀ ((v₀ : ℝ) / (v : ℝ)) s := by
  rw [gaussianPosterior_eq_gaussianReal μ₀ v₀ hv qs s hlen htot, integral_id_gaussianReal]

/-- Conjugate Bayesian posterior variance equals `posteriorVariance v₀ v s.reviewCount`. -/
theorem variance_id_gaussianPosterior
    (μ₀ : ℝ) (v₀ : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) (qs : List ℝ) (s : ReviewState)
    (hlen : s.reviewCount = qs.length) (htot : s.totalRating = qs.sum) :
    Var[id; gaussianPosterior μ₀ v₀ v qs] = (posteriorVariance v₀ v s.reviewCount : ℝ) := by
  rw [gaussianPosterior_eq_gaussianReal μ₀ v₀ hv qs s hlen htot, variance_id_gaussianReal]

/-- Sequential Bayesian updating invariant: observing an additional rating `q` after `qs` tilts
the posterior `gaussianPosterior μ₀ v₀ v qs` by the single-observation log-likelihood. -/
theorem gaussianPosterior_append_singleton
    (μ₀ : ℝ) (v₀ v : ℝ≥0) (qs : List ℝ) (q : ℝ) :
    gaussianPosterior μ₀ v₀ v (qs ++ [q]) =
      (gaussianPosterior μ₀ v₀ v qs).tilted (fun μ ↦ -(q - μ) ^ 2 / (2 * (v : ℝ))) := by
  rw [gaussianPosterior_def, gaussianPosterior_def,
    MeasureTheory.tilted_tilted (integrable_exp_neg_sum_map_sq μ₀ v₀ v qs)]
  congr 1
  ext μ
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Pi.add_apply]
  ring

end Papers.arxiv_2307_09479
