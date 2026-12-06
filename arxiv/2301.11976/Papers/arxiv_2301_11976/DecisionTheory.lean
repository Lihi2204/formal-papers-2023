module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Philip Dawid, Stephen Senn,
   "Personalised Decision-Making without Counterfactuals", arXiv:2301.11976 (v2),
   https://arxiv.org/abs/2301.11976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Statistics.Causal.PotentialOutcome

/-!
# Decision-Theoretic Personalised Treatment Selection and Potential Outcomes

This module formalizes Sections 1, 2, 3, 5.5, and 8.1 of A. Philip Dawid and Stephen Senn,
*Personalised Decision-Making without Counterfactuals* (`arXiv:2301.11976v2`):

- **Section 1 & Section 3.1**: Interventional recovery
  probabilities $\Pr(Y = 1 \mid L = l, X \leftarrow x)$, conditional average treatment effect
  $\mathrm{CATE}(l) = p - q$, reduction of expected-utility maximization
  $\mathbb{E}[U(Y) \mid L = l, X \leftarrow 1] > \mathbb{E}[U(Y) \mid L = l, X \leftarrow 0]$ to
  $\mathrm{CATE}(l) > 0$ whenever $U(1) > U(0)$, optimality of the $\mathrm{CATE}(l) > 0$ decision
  rule over arbitrary deterministic or randomized rules depending on $L$, and Example 1.
- **Section 3.3**: Missing covariate information for the target patient;
  averaging $\Pr(Y = 1 \mid L = l, X \leftarrow x)$ over an intervention-invariant marginal
  distribution of $L$ recovers the unconditional recovery probability
  $\Pr(Y = 1 \mid X \leftarrow x)$ and the unconditional average treatment effect.
- **Section 3.2**: Unit selection for a finite collection $G$ of patients:
  $\sum_{i \in S} p_i + \sum_{i \in G \setminus S} q_i
    = \sum_{i \in G} q_i + \sum_{i \in S} \mathrm{CATE}_i$,
  and optimality of prioritizing patients in decreasing order of $\mathrm{CATE}_i$ while excluding
  $\mathrm{CATE}_i < 0$.
- **Section 2.1, Section 2.2, Section 3.3.1, Section 5.5, and Section 8.1**: Potential-outcome pair
  $(Y(1), Y(0))$, consistency link (Eq. (4)), individual treatment effect
  $\mathrm{ITE} = Y(1) - Y(0) \in \{-1, 0, 1\}$ (`ProbabilityTheory.individualEffect`),
  $\mathrm{CATE}(l) = \mathbb{E}[\mathrm{ITE} \mid L = l]$, deterministic prediction limit,
  probability of benefit $\mathrm{PB} = \Pr(Y(1) = 1, Y(0) = 0) = \Pr(\mathrm{ITE} = 1)$ and
  probability of harm $\mathrm{PH} = \Pr(Y(1) = 0, Y(0) = 1) = \Pr(\mathrm{ITE} = -1)$, strict
  expected-recovery loss of any decision rule deviating from the decision-theoretic rule, and
  invariance of optimal decisions under external-validity sign and order preservation.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Papers.arxiv_2301_11976

public section

/-! ### 1. Interventional probabilities, CATE, and single-patient decision theory -/

section SinglePatientDecision

variable {Ω α β : Type*} [MeasurableSpace Ω]

/-- Unconditional interventional probability $\Pr(Y = y \mid X \leftarrow x)$ under the
interventional measure `μ_int x` for treatment decision `x : Bool` (`true` for treat
$X \leftarrow 1$, `false` for don't treat $X \leftarrow 0$). -/
@[nolint defsWithUnderscore]
noncomputable def interventionalProb (μ_int : Bool → Measure Ω) (Y : Ω → β) (x : Bool)
    (y : β) : ℝ :=
  (μ_int x).real {ω | Y ω = y}

theorem interventionalProb_def (μ_int : Bool → Measure Ω) (Y : Ω → β) (x : Bool) (y : β) :
    interventionalProb μ_int Y x y = (μ_int x).real {ω | Y ω = y} := by rfl

/-- Conditional interventional probability $\Pr(Y = y \mid L = l, X \leftarrow x)$ defined via the
canonical conditional probability measure `(μ_int x)[|{ω | L ω = l}]`. -/
@[nolint defsWithUnderscore]
noncomputable def condInterventionalProb (μ_int : Bool → Measure Ω) (Y : Ω → β) (L : Ω → α)
    (l : α) (x : Bool) (y : β) : ℝ :=
  ((μ_int x)[|{ω | L ω = l}]).real {ω | Y ω = y}

theorem condInterventionalProb_def (μ_int : Bool → Measure Ω) (Y : Ω → β) (L : Ω → α)
    (l : α) (x : Bool) (y : β) :
    condInterventionalProb μ_int Y L l x y = ((μ_int x)[|{ω | L ω = l}]).real {ω | Y ω = y} :=
  by rfl

/-- Conditional recovery probability $\Pr(Y = 1 \mid L = l, X \leftarrow x)$ for a binary response
`Y : Ω → Bool` (`true` = recovery, `false` = no recovery). In Section 3.1,
$p := \Pr(Y = 1 \mid L = l, X \leftarrow 1)$ and $q := \Pr(Y = 1 \mid L = l, X \leftarrow 0)$. -/
@[nolint defsWithUnderscore]
noncomputable def condRecoveryProb (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (L : Ω → α)
    (l : α) (x : Bool) : ℝ :=
  condInterventionalProb μ_int Y L l x true

theorem condRecoveryProb_def (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (L : Ω → α)
    (l : α) (x : Bool) :
    condRecoveryProb μ_int Y L l x = ((μ_int x)[|{ω | L ω = l}]).real {ω | Y ω = true} := by rfl

/-- Conditional average treatment effect
$\mathrm{CATE}(l) := \Pr(Y = 1 \mid L = l, X \leftarrow 1) - \Pr(Y = 1 \mid L = l, X \leftarrow 0)$
(Section 3.1). -/
@[nolint defsWithUnderscore]
noncomputable def cate (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (L : Ω → α) (l : α) : ℝ :=
  condRecoveryProb μ_int Y L l true - condRecoveryProb μ_int Y L l false

theorem cate_def (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (L : Ω → α) (l : α) :
    cate μ_int Y L l =
      condRecoveryProb μ_int Y L l true - condRecoveryProb μ_int Y L l false := by rfl

/-- Unconditional average treatment effect
$\mathrm{ATE} := \Pr(Y = 1 \mid X \leftarrow 1) - \Pr(Y = 1 \mid X \leftarrow 0)$. -/
@[nolint defsWithUnderscore]
noncomputable def ate (μ_int : Bool → Measure Ω) (Y : Ω → Bool) : ℝ :=
  interventionalProb μ_int Y true true - interventionalProb μ_int Y false true

theorem ate_def (μ_int : Bool → Measure Ω) (Y : Ω → Bool) :
    ate μ_int Y =
      interventionalProb μ_int Y true true - interventionalProb μ_int Y false true := by rfl

/-- Section 3.1: treating the patient yields a strictly higher conditional
probability of recovery than not treating if and only if $\mathrm{CATE}(l) > 0$. -/
theorem treat_iff_cate_pos (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (L : Ω → α) (l : α) :
    condRecoveryProb μ_int Y L l true > condRecoveryProb μ_int Y L l false ↔
      cate μ_int Y L l > 0 := by
  rw [cate_def, gt_iff_lt, gt_iff_lt, sub_pos]

/-- Conditional expected utility $\mathbb{E}[U(Y) \mid L = l, X \leftarrow x]$ for a general
outcome `Y : Ω → β` and utility function `U : β → ℝ` (Section 3.1, `DT2.tex:15-26`). -/
@[nolint defsWithUnderscore]
noncomputable def condExpectedUtility (μ_int : Bool → Measure Ω) (Y : Ω → β) (U : β → ℝ)
    (L : Ω → α) (l : α) (x : Bool) : ℝ :=
  ∫ ω, U (Y ω) ∂((μ_int x)[|{ω | L ω = l}])

theorem condExpectedUtility_def (μ_int : Bool → Measure Ω) (Y : Ω → β) (U : β → ℝ)
    (L : Ω → α) (l : α) (x : Bool) :
    condExpectedUtility μ_int Y U L l x = ∫ ω, U (Y ω) ∂((μ_int x)[|{ω | L ω = l}]) := by rfl

/-- For a binary outcome `Y : Ω → Bool`, the conditional expected utility decomposes as
$\mathbb{E}[U(Y) \mid L = l, X \leftarrow x]
  = U(0) + (U(1) - U(0))\Pr(Y = 1 \mid L = l, X \leftarrow x)$
whenever `(μ_int x) {ω | L ω = l} ≠ 0`. -/
theorem condExpectedUtility_binary_eq (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (U : Bool → ℝ)
    (L : Ω → α) (l : α) (x : Bool) [IsFiniteMeasure (μ_int x)]
    (hY : MeasurableSet {ω | Y ω = true}) (hL : (μ_int x) {ω | L ω = l} ≠ 0) :
    condExpectedUtility μ_int Y U L l x =
      U false + (U true - U false) * condRecoveryProb μ_int Y L l x := by
  let ν := (μ_int x)[|{ω | L ω = l}]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hL
  have hfun : (fun ω ↦ U (Y ω)) =
      fun ω ↦ U false +
        (U true - U false) * ({ω' | Y ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    cases h : Y ω <;> simp [h]
  have hind : Integrable ({ω' | Y ω' = true}.indicator (fun _ ↦ (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator hY
  rw [condExpectedUtility_def, condRecoveryProb_def, hfun,
    integral_add (integrable_const _) (hind.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_indicator_const _ hY, smul_eq_mul, mul_one]

/-- Section 3.1 (`DT2.tex:15-26`): for a binary response $Y$ and any utility function $U$ with
$U(1) > U(0)$, the expected-utility treatment rule
$\mathbb{E}[U(Y) \mid L = l, X \leftarrow 1] > \mathbb{E}[U(Y) \mid L = l, X \leftarrow 0]$
reduces to $\mathrm{CATE}(l) > 0$. -/
theorem condExpectedUtility_gt_iff_cate_pos (μ_int : Bool → Measure Ω) (Y : Ω → Bool)
    (U : Bool → ℝ) (L : Ω → α) (l : α)
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (hY : MeasurableSet {ω | Y ω = true})
    (hL₁ : (μ_int true) {ω | L ω = l} ≠ 0) (hL₀ : (μ_int false) {ω | L ω = l} ≠ 0)
    (hU : U true > U false) :
    condExpectedUtility μ_int Y U L l true > condExpectedUtility μ_int Y U L l false ↔
      cate μ_int Y L l > 0 := by
  rw [condExpectedUtility_binary_eq μ_int Y U L l true hY hL₁,
    condExpectedUtility_binary_eq μ_int Y U L l false hY hL₀, cate_def]
  have hU_sub : 0 < U true - U false := sub_pos.mpr hU
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- Conditional recovery probability achieved at covariate value `l` by a (deterministic or
randomized) decision rule `π : α → ℝ`, where `π l ∈ [0, 1]` is the probability of assigning active
treatment $X \leftarrow 1$ given $L = l$, and `p l`, `q l` are the treated and untreated conditional
recovery probabilities. -/
@[nolint defsWithUnderscore]
def policyCondRecovery (p q π : α → ℝ) (l : α) : ℝ :=
  π l * p l + (1 - π l) * q l

theorem policyCondRecovery_def (p q π : α → ℝ) (l : α) :
    policyCondRecovery p q π l = π l * p l + (1 - π l) * q l := by rfl

/-- Decomposition of a randomized decision rule's conditional recovery rate as baseline recovery
plus treatment probability times $\mathrm{CATE}(l) = p(l) - q(l)$. -/
theorem policyCondRecovery_eq_add_mul_sub (p q π : α → ℝ) (l : α) :
    policyCondRecovery p q π l = q l + π l * (p l - q l) := by
  unfold policyCondRecovery; ring

/-- The decision-theoretic (DT) treatment policy: treat (`1`) when
$\mathrm{CATE}(l) = p(l) - q(l) > 0$, and do not treat (`0`) otherwise
(Section 3.1). -/
@[nolint defsWithUnderscore]
noncomputable def dtPolicy (p q : α → ℝ) (l : α) : ℝ :=
  if p l - q l > 0 then 1 else 0

theorem dtPolicy_def (p q : α → ℝ) (l : α) :
    dtPolicy p q l = if p l - q l > 0 then 1 else 0 := by rfl

theorem dtPolicy_nonneg (p q : α → ℝ) (l : α) : 0 ≤ dtPolicy p q l := by
  unfold dtPolicy; split_ifs <;> norm_num

theorem dtPolicy_le_one (p q : α → ℝ) (l : α) : dtPolicy p q l ≤ 1 := by
  unfold dtPolicy; split_ifs <;> norm_num

/-- Under the DT treatment policy, the conditional recovery probability at `l` equals
$\max(p(l), q(l))$. -/
theorem policyCondRecovery_dtPolicy (p q : α → ℝ) (l : α) :
    policyCondRecovery p q (dtPolicy p q) l = max (p l) (q l) := by
  rw [policyCondRecovery_eq_add_mul_sub, dtPolicy]
  split_ifs with h
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

/-- Section 3.1 (`DT2.tex:28-33`): for every covariate value `l`, the DT decision rule maximizes the
conditional probability of recovery over all deterministic or randomized decision rules
`π l ∈ [0, 1]`. -/
theorem policyCondRecovery_le_dtPolicy (p q π : α → ℝ) (l : α)
    (h₀ : 0 ≤ π l) (h₁ : π l ≤ 1) :
    policyCondRecovery p q π l ≤ policyCondRecovery p q (dtPolicy p q) l := by
  rw [policyCondRecovery_eq_add_mul_sub, policyCondRecovery_eq_add_mul_sub, dtPolicy]
  split_ifs with h
  · nlinarith
  · nlinarith

/-- Strict pointwise suboptimality: at any covariate stratum `l` with $p(l) - q(l) \neq 0$, any
valid randomized rule `π l ∈ [0, 1]` that differs from `dtPolicy p q l` achieves a strictly smaller
conditional recovery probability. -/
theorem policyCondRecovery_lt_dtPolicy_of_ne (p q π : α → ℝ) (l : α)
    (h₀ : 0 ≤ π l) (h₁ : π l ≤ 1) (hcate : p l - q l ≠ 0) (hne : π l ≠ dtPolicy p q l) :
    policyCondRecovery p q π l < policyCondRecovery p q (dtPolicy p q) l := by
  rw [policyCondRecovery_eq_add_mul_sub, policyCondRecovery_eq_add_mul_sub, dtPolicy]
  rw [dtPolicy] at hne
  split_ifs at hne ⊢ with h
  · have hlt : π l < 1 := lt_of_le_of_ne h₁ hne
    nlinarith
  · have hneg : p l - q l < 0 := lt_of_le_of_ne (not_lt.mp h) hcate
    have hgt : 0 < π l := lt_of_le_of_ne h₀ hne.symm
    nlinarith

/-- Population expected recovery rate across a discrete covariate distribution `w : α → ℝ` under a
decision rule `π : α → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def populationRecoveryRate (w p q π : α → ℝ) : ℝ :=
  ∑' l, w l * policyCondRecovery p q π l

theorem populationRecoveryRate_def (w p q π : α → ℝ) :
    populationRecoveryRate w p q π = ∑' l, w l * policyCondRecovery p q π l := by rfl

/-- Section 3.1 (`DT2.tex:28-33`) & Section 5.5 (`comments2.tex:82-88`): across a population with
covariate weights `w l ≥ 0`, the DT policy maximizes the overall expected recovery rate over all
deterministic or randomized decision rules `π : α → [0, 1]` depending only on $L$. -/
theorem populationRecoveryRate_le_dtPolicy (w p q π : α → ℝ)
    (hw : ∀ l, 0 ≤ w l) (h₀ : ∀ l, 0 ≤ π l) (h₁ : ∀ l, π l ≤ 1)
    (hsum_π : Summable (fun l ↦ w l * policyCondRecovery p q π l))
    (hsum_dt : Summable (fun l ↦ w l * policyCondRecovery p q (dtPolicy p q) l)) :
    populationRecoveryRate w p q π ≤ populationRecoveryRate w p q (dtPolicy p q) := by
  unfold populationRecoveryRate
  exact hsum_π.tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_left
    (policyCondRecovery_le_dtPolicy p q π l (h₀ l) (h₁ l)) (hw l)) hsum_dt

/-- Section 5.5 (`comments2.tex:82-88`): whenever an alternative decision rule `π` (such as the MP
rule) differs from the DT rule on at least one positive-probability stratum `l₀` where
$\mathrm{CATE}(l_0) \neq 0$, it produces a strict decrease in the expected proportion of recoveries
in the population. -/
theorem populationRecoveryRate_lt_dtPolicy_of_ne (w p q π : α → ℝ)
    (hw : ∀ l, 0 ≤ w l) (h₀ : ∀ l, 0 ≤ π l) (h₁ : ∀ l, π l ≤ 1)
    (hsum_π : Summable (fun l ↦ w l * policyCondRecovery p q π l))
    (hsum_dt : Summable (fun l ↦ w l * policyCondRecovery p q (dtPolicy p q) l))
    {l₀ : α} (hw₀ : 0 < w l₀) (hcate₀ : p l₀ - q l₀ ≠ 0) (hne₀ : π l₀ ≠ dtPolicy p q l₀) :
    populationRecoveryRate w p q π < populationRecoveryRate w p q (dtPolicy p q) := by
  unfold populationRecoveryRate
  exact hsum_π.tsum_lt_tsum (fun l ↦ mul_le_mul_of_nonneg_left
    (policyCondRecovery_le_dtPolicy p q π l (h₀ l) (h₁ l)) (hw l))
    (mul_lt_mul_of_pos_left
      (policyCondRecovery_lt_dtPolicy_of_ne p q π l₀ (h₀ l₀) (h₁ l₀) hcate₀ hne₀) hw₀)
    hsum_dt

/-- **Example 1 (`DT2.tex:35-51`)**: when
$\Pr(Y = 1 \mid L = l, X \leftarrow 1) = 0.49$ and $\Pr(Y = 1 \mid L = l, X \leftarrow 0) = 0.21$,
the conditional average treatment effect is $\mathrm{CATE}(l) = 0.28 > 0$, the optimal action is to
treat ($\mathrm{dtPolicy} = 1$), achieving an overall recovery proportion of $49\%$, which is the
maximum achievable by any treatment strategy $\pi \in [0, 1]$, and strictly larger than any
strategy treating only a fraction $\pi() < 1$. -/
theorem example1_simple_cate_and_optimality :
    let p : Unit → ℝ := fun _ ↦ 49 / 100
    let q : Unit → ℝ := fun _ ↦ 21 / 100
    p () - q () = 28 / 100 ∧
      p () - q () > 0 ∧
      dtPolicy p q () = 1 ∧
      policyCondRecovery p q (dtPolicy p q) () = 49 / 100 ∧
      (∀ π : Unit → ℝ, 0 ≤ π () → π () ≤ 1 →
        policyCondRecovery p q π () ≤ 49 / 100) ∧
      ∀ π : Unit → ℝ, 0 ≤ π () → π () < 1 →
        policyCondRecovery p q π () < 49 / 100 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold dtPolicy; split_ifs with h <;> linarith
  · rw [policyCondRecovery_dtPolicy]; norm_num
  · intro π h₀ h₁
    have hle := policyCondRecovery_le_dtPolicy (fun _ : Unit ↦ (49 : ℝ) / 100)
      (fun _ : Unit ↦ (21 : ℝ) / 100) π () h₀ h₁
    rw [policyCondRecovery_dtPolicy] at hle
    exact hle.trans (by norm_num)
  · intro π h₀ hlt
    have hlt' := policyCondRecovery_lt_dtPolicy_of_ne (fun _ : Unit ↦ (49 : ℝ) / 100)
      (fun _ : Unit ↦ (21 : ℝ) / 100) π () h₀ (le_of_lt hlt) (by norm_num)
      (by unfold dtPolicy; split_ifs with h <;> linarith)
    rw [policyCondRecovery_dtPolicy] at hlt'
    exact hlt'.trans_le (by norm_num)

end SinglePatientDecision

/-! ### 2. Missing covariate information for the target patient (Section 3.3) -/

section MissingInformation

variable {Ω α β : Type*} [MeasurableSpace Ω] [Countable α]

private theorem summable_condInterventionalProb_mul_marginal (μ_int : Bool → Measure Ω)
    (Y : Ω → β) (L : Ω → α) (x : Bool) (y : β) [IsFiniteMeasure (μ_int x)]
    (hL : ∀ l, MeasurableSet {ω | L ω = l}) (hY : MeasurableSet {ω | Y ω = y}) :
    Summable (fun l : α ↦
      condInterventionalProb μ_int Y L l x y * (μ_int x).real {ω | L ω = l}) := by
  have hmul : ∀ l : α,
      condInterventionalProb μ_int Y L l x y * (μ_int x).real {ω | L ω = l} =
        (μ_int x).real ({ω | L ω = l} ∩ {ω | Y ω = y}) := by
    intro l
    rw [condInterventionalProb_def, Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_mul, cond_mul_eq_inter (hL l)]
  simp_rw [hmul]
  have hdisj : Pairwise fun l₁ l₂ : α ↦
      Disjoint ({ω | L ω = l₁} ∩ {ω | Y ω = y}) ({ω | L ω = l₂} ∩ {ω | Y ω = y}) := by
    intro l₁ l₂ hne
    exact Disjoint.mono inf_le_left inf_le_left
      (Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂))
  have hsum_ne_top : (∑' l : α, (μ_int x) ({ω | L ω = l} ∩ {ω | Y ω = y})) ≠ ⊤ := by
    rw [← measure_iUnion hdisj fun l ↦ (hL l).inter hY]
    exact measure_ne_top _ _
  exact ENNReal.summable_toReal hsum_ne_top

/-- Law of total probability for conditional interventional probabilities across a countable
partition of discrete covariate values `L : Ω → α`. -/
theorem sum_condInterventionalProb_mul_marginal (μ_int : Bool → Measure Ω) (Y : Ω → β)
    (L : Ω → α) (x : Bool) (y : β) [IsFiniteMeasure (μ_int x)]
    (hL : ∀ l, MeasurableSet {ω | L ω = l}) (hY : MeasurableSet {ω | Y ω = y}) :
    ∑' l : α, condInterventionalProb μ_int Y L l x y * (μ_int x).real {ω | L ω = l} =
      interventionalProb μ_int Y x y := by
  simp only [condInterventionalProb_def, interventionalProb_def]
  have hmul : ∀ l : α,
      ((μ_int x)[|{ω | L ω = l}]).real {ω | Y ω = y} * (μ_int x).real {ω | L ω = l} =
        (μ_int x).real ({ω | L ω = l} ∩ {ω | Y ω = y}) := by
    intro l
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
      cond_mul_eq_inter (hL l)]
  simp_rw [hmul]
  have hdisj : Pairwise fun l₁ l₂ : α ↦
      Disjoint ({ω | L ω = l₁} ∩ {ω | Y ω = y}) ({ω | L ω = l₂} ∩ {ω | Y ω = y}) := by
    intro l₁ l₂ hne
    exact Disjoint.mono inf_le_left inf_le_left
      (Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂))
  have hunion : (⋃ l : α, ({ω | L ω = l} ∩ {ω | Y ω = y})) = {ω | Y ω = y} := by
    ext ω; simp
  change (∑' l : α, ((μ_int x) ({ω | L ω = l} ∩ {ω | Y ω = y})).toReal) =
    ((μ_int x) {ω | Y ω = y}).toReal
  rw [← ENNReal.tsum_toReal_eq (fun l ↦ measure_ne_top _ _),
    ← measure_iUnion hdisj fun l ↦ (hL l).inter hY, hunion]

/-- Section 3.3 (`DT2.tex:97-116`): when the target patient's value of $L$
is unobserved, taking the expectation of the conditional recovery probability
$\Pr(Y = 1 \mid L = l, X \leftarrow x)$ over the known marginal distribution of $L$ (unaffected by
the intervention) yields the unconditional interventional recovery probability
$\Pr(Y = 1 \mid X \leftarrow x)$. -/
theorem sum_condRecoveryProb_mul_marginal_eq_unconditional (μ_int : Bool → Measure Ω)
    (Y : Ω → Bool) (L : Ω → α) (w : α → ℝ) (x : Bool) [IsFiniteMeasure (μ_int x)]
    (hL : ∀ l, MeasurableSet {ω | L ω = l}) (hY : MeasurableSet {ω | Y ω = true})
    (hw : ∀ l, (μ_int x).real {ω | L ω = l} = w l) :
    ∑' l : α, condRecoveryProb μ_int Y L l x * w l = interventionalProb μ_int Y x true := by
  simp_rw [← hw]
  exact sum_condInterventionalProb_mul_marginal μ_int Y L x true hL hY

/-- Section 3.3: when $L$ is unaffected by intervention so that
$\Pr(L = l \mid X \leftarrow 1) = \Pr(L = l \mid X \leftarrow 0) = w(l)$, the marginal expectation
of $\mathrm{CATE}(L)$ over $L$ equals the unconditional average treatment effect $\mathrm{ATE}$. -/
theorem sum_cate_mul_marginal_eq_ate (μ_int : Bool → Measure Ω) (Y : Ω → Bool)
    (L : Ω → α) (w : α → ℝ)
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (hL : ∀ l, MeasurableSet {ω | L ω = l}) (hY : MeasurableSet {ω | Y ω = true})
    (hw₁ : ∀ l, (μ_int true).real {ω | L ω = l} = w l)
    (hw₀ : ∀ l, (μ_int false).real {ω | L ω = l} = w l) :
    ∑' l : α, cate μ_int Y L l * w l = ate μ_int Y := by
  have hs₁ : Summable (fun l : α ↦ condRecoveryProb μ_int Y L l true * w l) := by
    simp_rw [← hw₁]
    exact summable_condInterventionalProb_mul_marginal μ_int Y L true true hL hY
  have hs₀ : Summable (fun l : α ↦ condRecoveryProb μ_int Y L l false * w l) := by
    simp_rw [← hw₀]
    exact summable_condInterventionalProb_mul_marginal μ_int Y L false true hL hY
  simp_rw [cate_def, sub_mul]
  rw [hs₁.tsum_sub hs₀,
    sum_condRecoveryProb_mul_marginal_eq_unconditional μ_int Y L w true hL hY hw₁,
    sum_condRecoveryProb_mul_marginal_eq_unconditional μ_int Y L w false hL hY hw₀,
    ate_def]

end MissingInformation

/-! ### 3. Unit selection and dose-constrained CATE prioritization (Section 3.2) -/

section UnitSelection

variable {ι : Type*} [DecidableEq ι]

/-- Expected number of recoveries when treating the subset $S \subseteq G$ of patients and leaving
$G \setminus S$ untreated, where $p_i$ and $q_i$ are the treated and untreated recovery
probabilities of patient $i$ (Section 3.2, `DT2.tex:79-89`). -/
@[nolint defsWithUnderscore]
def expectedRecoveries (G S : Finset ι) (p q : ι → ℝ) : ℝ :=
  (∑ i ∈ S, p i) + (∑ i ∈ G \ S, q i)

/-- **Unit-selection decomposition (`DT2.tex:84-89`)**: for any treated subset $S \subseteq G$,
$\sum_{i \in S} p_i + \sum_{i \in G \setminus S} q_i
  = \sum_{i \in G} q_i + \sum_{i \in S} (p_i - q_i)$. -/
theorem expectedRecoveries_eq_sum_add_sum_cate {G S : Finset ι} (hSG : S ⊆ G) (p q : ι → ℝ) :
    expectedRecoveries G S p q = (∑ i ∈ G, q i) + (∑ i ∈ S, (p i - q i)) := by
  unfold expectedRecoveries
  have hq : ∑ i ∈ G, q i = (∑ i ∈ G \ S, q i) + (∑ i ∈ S, q i) :=
    (sum_sdiff hSG).symm
  rw [hq, sum_sub_distrib]
  ring

/-- Section 3.2 (`DT2.tex:88-90`): for any two candidate subsets $S_1, S_2 \subseteq G$, $S_2$
yields at least as many expected recoveries as $S_1$ if and only if
$\sum_{i \in S_1} \mathrm{CATE}_i \le \sum_{i \in S_2} \mathrm{CATE}_i$. -/
theorem expectedRecoveries_le_iff_sum_cate_le {G S₁ S₂ : Finset ι}
    (hS₁ : S₁ ⊆ G) (hS₂ : S₂ ⊆ G) (p q : ι → ℝ) :
    expectedRecoveries G S₁ p q ≤ expectedRecoveries G S₂ p q ↔
      (∑ i ∈ S₁, (p i - q i)) ≤ (∑ i ∈ S₂, (p i - q i)) := by
  rw [expectedRecoveries_eq_sum_add_sum_cate hS₁, expectedRecoveries_eq_sum_add_sum_cate hS₂,
    add_le_add_iff_left]

/-- Unconstrained unit selection (`DT2.tex:90-94`): treating the subset
$\{i \in G \mid p_i - q_i > 0\}$ maximizes the expected number of recoveries over all subsets
$S \subseteq G$. -/
theorem expectedRecoveries_le_filter_cate_pos {G S : Finset ι} (hSG : S ⊆ G) (p q : ι → ℝ) :
    expectedRecoveries G S p q ≤
      expectedRecoveries G (G.filter fun i ↦ p i - q i > 0) p q := by
  rw [expectedRecoveries_le_iff_sum_cate_le hSG (filter_subset _ G)]
  calc
    ∑ i ∈ S, (p i - q i) ≤ ∑ i ∈ S.filter (fun i ↦ p i - q i > 0), (p i - q i) := by
      rw [← sum_filter_add_sum_filter_not S (fun i ↦ p i - q i > 0)]
      have hneg : ∑ i ∈ S.filter (fun i ↦ ¬(p i - q i > 0)), (p i - q i) ≤ 0 :=
        sum_nonpos fun i hi ↦ not_lt.mp (mem_filter.mp hi).2
      linarith
    _ ≤ ∑ i ∈ G.filter (fun i ↦ p i - q i > 0), (p i - q i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hSG)
        fun i hi _ ↦ le_of_lt (mem_filter.mp hi).2

/-- **Dose-constrained CATE prioritization (`DT2.tex:90-94`)**: when at most $k$ treatment doses
are available, prioritizing patients in decreasing order of $\mathrm{CATE}_i = p_i - q_i$ while not
treating anyone with $\mathrm{CATE}_i < 0$ maximizes expected recoveries over all subsets
$S \subseteq G$ with $|S| \le k$. -/
theorem expectedRecoveries_le_of_cate_priority {G S S_opt : Finset ι} {k : ℕ} (p q : ι → ℝ)
    (hSG : S ⊆ G) (hS_optG : S_opt ⊆ G) (hSk : S.card ≤ k)
    (h_nonneg : ∀ i ∈ S_opt, 0 ≤ p i - q i)
    (h_order : ∀ i ∈ S_opt, ∀ j ∈ G \ S_opt, p j - q j ≤ p i - q i)
    (h_full_or_exhausted : S_opt.card = k ∨ ∀ j ∈ G \ S_opt, p j - q j ≤ 0) :
    expectedRecoveries G S p q ≤ expectedRecoveries G S_opt p q := by
  rw [expectedRecoveries_le_iff_sum_cate_le hSG hS_optG]
  let c : ι → ℝ := fun i ↦ p i - q i
  have hS_split : ∑ i ∈ S, c i = (∑ i ∈ S ∩ S_opt, c i) + (∑ i ∈ S \ S_opt, c i) := by
    conv_lhs => rw [← sdiff_union_inter S S_opt]
    rw [sum_union (disjoint_sdiff_inter S S_opt), add_comm]
  have hOpt_split : ∑ i ∈ S_opt, c i = (∑ i ∈ S ∩ S_opt, c i) + (∑ i ∈ S_opt \ S, c i) := by
    conv_lhs => rw [← sdiff_union_inter S_opt S]
    rw [sum_union (disjoint_sdiff_inter S_opt S), inter_comm, add_comm]
  rw [hS_split, hOpt_split, add_le_add_iff_left]
  rcases h_full_or_exhausted with hcard | hexh
  · have hcard_le : (S \ S_opt).card ≤ (S_opt \ S).card := by
      have h1 := card_inter_add_card_sdiff S S_opt
      have h2 := card_inter_add_card_sdiff S_opt S
      rw [inter_comm] at h2
      omega
    by_cases h_zero : (S_opt \ S).card = 0
    · have hA_zero : S \ S_opt = ∅ := card_eq_zero.mp (by omega)
      have hB_zero : S_opt \ S = ∅ := card_eq_zero.mp h_zero
      rw [hA_zero, hB_zero]
    · have hB_pos : (0 : ℝ) < ((S_opt \ S).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h_zero)
      have h_pair : ∀ i ∈ S_opt \ S, ∀ j ∈ S \ S_opt, c j ≤ c i := fun i hi j hj ↦
        h_order i (sdiff_subset hi) j (mem_sdiff.mpr ⟨hSG (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩)
      have h_double :
          ∑ _i ∈ S_opt \ S, (∑ j ∈ S \ S_opt, c j) ≤
            ∑ i ∈ S_opt \ S, (∑ _j ∈ S \ S_opt, c i) :=
        sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ h_pair i hi j hj
      rw [sum_const, nsmul_eq_mul] at h_double
      simp_rw [sum_const, nsmul_eq_mul, ← mul_sum] at h_double
      have h_sumB_nonneg : 0 ≤ ∑ i ∈ S_opt \ S, c i :=
        sum_nonneg fun i hi ↦ h_nonneg i (sdiff_subset hi)
      have h_cast_le : ((S \ S_opt).card : ℝ) ≤ ((S_opt \ S).card : ℝ) :=
        Nat.cast_le.mpr hcard_le
      have h_prod :
          ((S_opt \ S).card : ℝ) * (∑ j ∈ S \ S_opt, c j) ≤
            ((S_opt \ S).card : ℝ) * (∑ i ∈ S_opt \ S, c i) :=
        h_double.trans (mul_le_mul_of_nonneg_right h_cast_le h_sumB_nonneg)
      exact le_of_mul_le_mul_left h_prod hB_pos
  · calc
      ∑ j ∈ S \ S_opt, c j ≤ 0 :=
        sum_nonpos fun j hj ↦
          hexh j (mem_sdiff.mpr ⟨hSG (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩)
      _ ≤ ∑ i ∈ S_opt \ S, c i :=
        sum_nonneg fun i hi ↦ h_nonneg i (sdiff_subset hi)

end UnitSelection

/-! ### 4. Potential outcomes, ITE, PB, PH, and external validity
    (Sections 2.1, 2.2, 3.3.1, and 8.1) -/

section PotentialOutcomesAndCounterfactuals

variable {Ω α : Type*}

/-- Real-valued coding (`1` for recovery `true`, `0` for no recovery `false`) of a binary
potential-outcome pair `Y_pot : Bool → Ω → Bool` (`Y(1) = Y_pot true`, `Y(0) = Y_pot false`,
Section 2.1, `approach2.tex:6-29`). -/
@[nolint defsWithUnderscore]
def potentialOutcomeReal (Y_pot : Bool → Ω → Bool) (x : Bool) (ω : Ω) : ℝ :=
  if Y_pot x ω then 1 else 0

@[simp]
theorem potentialOutcomeReal_true (Y_pot : Bool → Ω → Bool) (x : Bool) {ω : Ω}
    (h : Y_pot x ω = true) : potentialOutcomeReal Y_pot x ω = 1 := by
  simp [potentialOutcomeReal, h]

@[simp]
theorem potentialOutcomeReal_false (Y_pot : Bool → Ω → Bool) (x : Bool) {ω : Ω}
    (h : Y_pot x ω = false) : potentialOutcomeReal Y_pot x ω = 0 := by
  simp [potentialOutcomeReal, h]

/-- `potentialOutcomeReal Y_pot x` equals the `{ω | Y_pot x ω = true}` indicator of `1`. -/
theorem potentialOutcomeReal_eq_indicator (Y_pot : Bool → Ω → Bool) (x : Bool) :
    potentialOutcomeReal Y_pot x = {ω | Y_pot x ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  cases h : Y_pot x ω <;> simp [potentialOutcomeReal, h]

/-- The individual treatment effect $\mathrm{ITE}(\omega) := Y(1)(\omega) - Y(0)(\omega)$
(Section 2.1, `approach2.tex:24-29`, Eq. (6)), defined via the canonical
`ProbabilityTheory.individualEffect` on `potentialOutcomeReal Y_pot`. -/
@[nolint defsWithUnderscore]
def iteEffect (Y_pot : Bool → Ω → Bool) (ω : Ω) : ℝ :=
  ProbabilityTheory.individualEffect (potentialOutcomeReal Y_pot) ω

theorem iteEffect_def (Y_pot : Bool → Ω → Bool) (ω : Ω) :
    iteEffect Y_pot ω =
      ProbabilityTheory.individualEffect (potentialOutcomeReal Y_pot) ω := by rfl

/-- Section 2.1 (`approach2.tex:29-32`): $\mathrm{ITE}$ takes values in $\{-1, 0, +1\}$. -/
theorem iteEffect_mem_three_values (Y_pot : Bool → Ω → Bool) (ω : Ω) :
    iteEffect Y_pot ω = 1 ∨ iteEffect Y_pot ω = 0 ∨ iteEffect Y_pot ω = -1 := by
  rw [iteEffect_def, ProbabilityTheory.individualEffect_apply]
  unfold potentialOutcomeReal
  cases Y_pot true ω <;> cases Y_pot false ω <;> norm_num

/-- $\mathrm{ITE}(\omega) = 1$ (treatment benefits the patient) if and only if
$Y(1)(\omega) = 1$ and $Y(0)(\omega) = 0$ (Section 2.1 & 2.2, `approach2.tex:30-31, 85`). -/
theorem iteEffect_eq_one_iff (Y_pot : Bool → Ω → Bool) (ω : Ω) :
    iteEffect Y_pot ω = 1 ↔ Y_pot true ω = true ∧ Y_pot false ω = false := by
  rw [iteEffect_def, ProbabilityTheory.individualEffect_apply]
  unfold potentialOutcomeReal
  cases Y_pot true ω <;> cases Y_pot false ω <;> norm_num

/-- $\mathrm{ITE}(\omega) = -1$ (treatment harms the patient) if and only if
$Y(1)(\omega) = 0$ and $Y(0)(\omega) = 1$ (Section 2.1 & 2.2, `approach2.tex:31-32, 87`). -/
theorem iteEffect_eq_neg_one_iff (Y_pot : Bool → Ω → Bool) (ω : Ω) :
    iteEffect Y_pot ω = -1 ↔ Y_pot true ω = false ∧ Y_pot false ω = true := by
  rw [iteEffect_def, ProbabilityTheory.individualEffect_apply]
  unfold potentialOutcomeReal
  cases Y_pot true ω <;> cases Y_pot false ω <;> norm_num

/-- $\mathrm{ITE}(\omega) = 0$ (treatment makes no difference) if and only if
$Y(1)(\omega) = Y(0)(\omega)$ (Section 2.1, `approach2.tex:32`). -/
theorem iteEffect_eq_zero_iff (Y_pot : Bool → Ω → Bool) (ω : Ω) :
    iteEffect Y_pot ω = 0 ↔ Y_pot true ω = Y_pot false ω := by
  rw [iteEffect_def, ProbabilityTheory.individualEffect_apply]
  unfold potentialOutcomeReal
  cases Y_pot true ω <;> cases Y_pot false ω <;> norm_num

/-- Section 8.1 (`prag2.tex:37-42`): external-validity invariance for single
patient decision making. Even when the study recovery probabilities $(p_{\mathrm{study}},
q_{\mathrm{study}})$ are not numerically equal to the target patient's recovery probabilities
$(p_{\mathrm{target}}, q_{\mathrm{target}})$, if the study and target $\mathrm{CATE}(l)$ share the
same sign, the DT policy learned from the study coincides with the optimal DT policy for the
target patient. -/
theorem dtPolicy_eq_of_cate_sign_equiv (p_study q_study p_target q_target : α → ℝ) (l : α)
    (hsign : p_study l - q_study l > 0 ↔ p_target l - q_target l > 0) :
    dtPolicy p_study q_study l = dtPolicy p_target q_target l := by
  unfold dtPolicy
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; exact h₂ (hsign.mp h₁)
  · exfalso; exact h₁ (hsign.mpr h₂)
  · rfl

/-- Section 8.1 (`prag2.tex:41-42`): external-validity invariance for unit
selection. If the study CATE estimates preserve the non-negativity and relative ordering of the
target patients' CATEs, then any dose-constrained subset $S_{\mathrm{opt}}$ prioritized by the
study CATEs also maximizes expected recoveries for the target patients. -/
theorem expectedRecoveries_le_of_study_cate_order_equiv {ι : Type*} [DecidableEq ι]
    {G S S_opt : Finset ι} {k : ℕ} (p_study q_study p_target q_target : ι → ℝ)
    (hSG : S ⊆ G) (hS_optG : S_opt ⊆ G) (hSk : S.card ≤ k)
    (h_sign : ∀ i ∈ G, (0 ≤ p_study i - q_study i ↔ 0 ≤ p_target i - q_target i) ∧
      (p_study i - q_study i ≤ 0 ↔ p_target i - q_target i ≤ 0))
    (h_ord : ∀ i ∈ G, ∀ j ∈ G,
      p_study j - q_study j ≤ p_study i - q_study i →
        p_target j - q_target j ≤ p_target i - q_target i)
    (h_study_nonneg : ∀ i ∈ S_opt, 0 ≤ p_study i - q_study i)
    (h_study_order : ∀ i ∈ S_opt, ∀ j ∈ G \ S_opt,
      p_study j - q_study j ≤ p_study i - q_study i)
    (h_study_full_or_exhausted : S_opt.card = k ∨ ∀ j ∈ G \ S_opt, p_study j - q_study j ≤ 0) :
    expectedRecoveries G S p_target q_target ≤
      expectedRecoveries G S_opt p_target q_target := by
  refine expectedRecoveries_le_of_cate_priority p_target q_target hSG hS_optG hSk
    (fun i hi ↦ (h_sign i (hS_optG hi)).1.mp (h_study_nonneg i hi))
    (fun i hi j hj ↦ h_ord i (hS_optG hi) j (sdiff_subset hj) (h_study_order i hi j hj)) ?_
  rcases h_study_full_or_exhausted with hcard | hexh
  · exact Or.inl hcard
  · exact Or.inr fun j hj ↦ (h_sign j (sdiff_subset hj)).2.mp (hexh j hj)

variable [MeasurableSpace Ω]

/-- Equation (4) (`approach2.tex:13-16`): consistency linking interventional
probabilities $\Pr(Y = y, L = l \mid X \leftarrow x)$ under `μ_int x` to the pretreatment joint
distribution $\Pr(Y(x) = y, L = l)$ under `μ`. -/
@[nolint defsWithUnderscore]
def IsPotentialOutcomeConsistent (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (L : Ω → α)
    (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) : Prop :=
  ∀ x y l, (μ_int x) ({ω | L ω = l} ∩ {ω | Y ω = y}) =
    μ ({ω | L ω = l} ∩ {ω | Y_pot x ω = y}) ∧
    (μ_int x) {ω | L ω = l} = μ {ω | L ω = l}

/-- Under Equation (4) (`approach2.tex:13-22`), the conditional recovery
probabilities satisfy $p = \mathbb{E}[Y(1) \mid L = l]$ and $q = \mathbb{E}[Y(0) \mid L = l]$. -/
theorem condRecoveryProb_eq_integral_potentialOutcomeReal (μ_int : Bool → Measure Ω)
    (Y : Ω → Bool) (L : Ω → α) (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) (l : α) (x : Bool)
    (hL : MeasurableSet {ω | L ω = l}) (hYx : MeasurableSet {ω | Y_pot x ω = true})
    (hcons : IsPotentialOutcomeConsistent μ_int Y L μ Y_pot) :
    condRecoveryProb μ_int Y L l x =
      ∫ ω, potentialOutcomeReal Y_pot x ω ∂(μ[|{ω | L ω = l}]) := by
  rw [condRecoveryProb_def, potentialOutcomeReal_eq_indicator,
    integral_indicator_const _ hYx, smul_eq_mul, mul_one,
    Measure.real, Measure.real, cond_apply hL, cond_apply hL,
    (hcons x true l).1, (hcons x true l).2]

/-- Section 2.1 (`approach2.tex:50-58`): under Equation (4),
$\mathrm{CATE}(l) = \mathbb{E}[\mathrm{ITE} \mid L = l]$. -/
theorem cate_eq_integral_iteEffect (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (L : Ω → α)
    (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) (l : α)
    (hL : MeasurableSet {ω | L ω = l})
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true})
    (hcons : IsPotentialOutcomeConsistent μ_int Y L μ Y_pot) :
    cate μ_int Y L l = ∫ ω, iteEffect Y_pot ω ∂(μ[|{ω | L ω = l}]) := by
  rw [cate_def,
    condRecoveryProb_eq_integral_potentialOutcomeReal μ_int Y L μ Y_pot l true hL hY₁ hcons,
    condRecoveryProb_eq_integral_potentialOutcomeReal μ_int Y L μ Y_pot l false hL hY₀ hcons]
  have hint₁ : Integrable (potentialOutcomeReal Y_pot true) (μ[|{ω | L ω = l}]) := by
    rw [potentialOutcomeReal_eq_indicator]
    exact (integrable_const (1 : ℝ)).indicator hY₁
  have hint₀ : Integrable (potentialOutcomeReal Y_pot false) (μ[|{ω | L ω = l}]) := by
    rw [potentialOutcomeReal_eq_indicator]
    exact (integrable_const (1 : ℝ)).indicator hY₀
  rw [← integral_sub hint₁ hint₀]
  rfl

/-- Section 2.1 (`approach2.tex:60-67`): in a deterministic system where background knowledge
$L = l$ determines both potential outcomes $Y(1)$ and $Y(0)$ on `{ω | L ω = l}` (with
`μ {ω | L ω = l} ≠ 0`), we have $p = Y(1)$, $q = Y(0)$, and
$\mathrm{CATE}(l) = \mathrm{ITE}(\omega_0)$ for every $\omega_0$ with $L(\omega_0) = l$. -/
theorem deterministic_potentialOutcome_cate_eq_iteEffect (μ_int : Bool → Measure Ω)
    (Y : Ω → Bool) (L : Ω → α) (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y_pot : Bool → Ω → Bool) (l : α) {ω₀ : Ω}
    (hL : MeasurableSet {ω | L ω = l})
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true})
    (hL_ne : μ {ω | L ω = l} ≠ 0)
    (hcons : IsPotentialOutcomeConsistent μ_int Y L μ Y_pot)
    (hdet : ∀ x ω, L ω = l → Y_pot x ω = Y_pot x ω₀) :
    condRecoveryProb μ_int Y L l true = potentialOutcomeReal Y_pot true ω₀ ∧
      condRecoveryProb μ_int Y L l false = potentialOutcomeReal Y_pot false ω₀ ∧
      cate μ_int Y L l = iteEffect Y_pot ω₀ := by
  let ν := μ[|{ω | L ω = l}]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hL_ne
  have h_arm : ∀ x : Bool, MeasurableSet {ω | Y_pot x ω = true} →
      condRecoveryProb μ_int Y L l x = potentialOutcomeReal Y_pot x ω₀ := by
    intro x hYx
    rw [condRecoveryProb_eq_integral_potentialOutcomeReal μ_int Y L μ Y_pot l x hL hYx hcons]
    have hae : potentialOutcomeReal Y_pot x =ᵐ[ν] fun _ ↦ potentialOutcomeReal Y_pot x ω₀ := by
      have hcompl : ν {ω | L ω = l}ᶜ = 0 := by
        rw [cond_apply hL, Set.inter_compl_self, measure_empty, mul_zero]
      filter_upwards [compl_mem_ae_iff.mpr hcompl] with ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hω
      simp only [potentialOutcomeReal, hdet x ω hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine ⟨h_arm true hY₁, h_arm false hY₀, ?_⟩
  rw [cate_def, h_arm true hY₁, h_arm false hY₀]
  rfl

/-- **Probability of benefit** $\mathrm{PB} := \Pr(Y(1) = 1, Y(0) = 0)$
(Section 2.2, `approach2.tex:85`). -/
@[nolint defsWithUnderscore]
noncomputable def probBenefit (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) : ℝ :=
  μ.real {ω | Y_pot true ω = true ∧ Y_pot false ω = false}

theorem probBenefit_def (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) :
    probBenefit μ Y_pot = μ.real {ω | Y_pot true ω = true ∧ Y_pot false ω = false} := by rfl

/-- **Probability of harm** $\mathrm{PH} := \Pr(Y(1) = 0, Y(0) = 1)$
(Section 2.2, `approach2.tex:86-87`). -/
@[nolint defsWithUnderscore]
noncomputable def probHarm (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) : ℝ :=
  μ.real {ω | Y_pot true ω = false ∧ Y_pot false ω = true}

theorem probHarm_def (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) :
    probHarm μ Y_pot = μ.real {ω | Y_pot true ω = false ∧ Y_pot false ω = true} := by rfl

/-- Section 2.2 (`approach2.tex:85`):
$\mathrm{PB} = \Pr(Y(1) = 1, Y(0) = 0) = \Pr(\mathrm{ITE} = 1)$. -/
theorem probBenefit_eq_measureReal_iteEffect_eq_one (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) :
    probBenefit μ Y_pot = μ.real {ω | iteEffect Y_pot ω = 1} := by
  unfold probBenefit
  congr 1
  ext ω
  exact (iteEffect_eq_one_iff Y_pot ω).symm

/-- Section 2.2 (`approach2.tex:86-87`):
$\mathrm{PH} = \Pr(Y(1) = 0, Y(0) = 1) = \Pr(\mathrm{ITE} = -1)$. -/
theorem probHarm_eq_measureReal_iteEffect_eq_neg_one (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) :
    probHarm μ Y_pot = μ.real {ω | iteEffect Y_pot ω = -1} := by
  unfold probHarm
  congr 1
  ext ω
  exact (iteEffect_eq_neg_one_iff Y_pot ω).symm

/-- The difference $\mathrm{PB} - \mathrm{PH}$ between the probability of benefit and the
probability of harm equals the canonical average treatment effect
`ProbabilityTheory.avgTreatmentEffect (potentialOutcomeReal Y_pot) μ`
($= \Pr(Y(1) = 1) - \Pr(Y(0) = 1)$). -/
theorem probBenefit_sub_probHarm_eq_avgTreatmentEffect (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y_pot : Bool → Ω → Bool)
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true}) :
    probBenefit μ Y_pot - probHarm μ Y_pot =
      ProbabilityTheory.avgTreatmentEffect (potentialOutcomeReal Y_pot) μ := by
  have hint₁ : Integrable (potentialOutcomeReal Y_pot true) μ := by
    rw [potentialOutcomeReal_eq_indicator]
    exact (integrable_const (1 : ℝ)).indicator hY₁
  have hint₀ : Integrable (potentialOutcomeReal Y_pot false) μ := by
    rw [potentialOutcomeReal_eq_indicator]
    exact (integrable_const (1 : ℝ)).indicator hY₀
  rw [ProbabilityTheory.avgTreatmentEffect_eq_sub hint₀ hint₁,
    potentialOutcomeReal_eq_indicator, potentialOutcomeReal_eq_indicator,
    integral_indicator_const _ hY₁, integral_indicator_const _ hY₀,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hY₁_part : {ω | Y_pot true ω = true} =
      {ω | Y_pot true ω = true ∧ Y_pot false ω = false} ∪
        {ω | Y_pot true ω = true ∧ Y_pot false ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases Y_pot false ω <;> simp
  have hY₀_part : {ω | Y_pot false ω = true} =
      {ω | Y_pot true ω = false ∧ Y_pot false ω = true} ∪
        {ω | Y_pot true ω = true ∧ Y_pot false ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases Y_pot true ω <;> simp
  have hdisj₁ : Disjoint {ω | Y_pot true ω = true ∧ Y_pot false ω = false}
      {ω | Y_pot true ω = true ∧ Y_pot false ω = true} :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      rw [h₁.2] at h₂
      exact Bool.false_ne_true h₂.2
  have hdisj₀ : Disjoint {ω | Y_pot true ω = false ∧ Y_pot false ω = true}
      {ω | Y_pot true ω = true ∧ Y_pot false ω = true} :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      rw [h₁.1] at h₂
      exact Bool.false_ne_true h₂.1
  have hm₁₁ : MeasurableSet {ω | Y_pot true ω = true ∧ Y_pot false ω = true} := hY₁.inter hY₀
  rw [hY₁_part, measureReal_union hdisj₁ hm₁₁,
    hY₀_part, measureReal_union hdisj₀ hm₁₁, probBenefit_def, probHarm_def]
  ring

/-- Section 3.3.1 (`DT2.tex:118-132`): taking the unobserved variable to be
the potential-outcome pair $\mathbf{Y} = (Y(1), Y(0))$, imputing $\mathbf{Y}$ by averaging its
individual treatment effect $(y_1 - y_0)$ over the joint distribution of $(Y(1), Y(0))$
(marginally or conditioned on $L = l$) simply recovers
$\Pr(Y(1) = 1) - \Pr(Y(0) = 1) = p - q = \mathrm{CATE}$, depending only on the marginal
distributions of $Y(1)$ and $Y(0)$. -/
theorem sum_potentialOutcome_strata_ite_eq_sub (ν : Measure Ω) [IsFiniteMeasure ν]
    (Y_pot : Bool → Ω → Bool)
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true}) :
    ∑ y : Bool × Bool,
      ((if y.1 then (1 : ℝ) else 0) - (if y.2 then (1 : ℝ) else 0)) *
        ν.real {ω | Y_pot true ω = y.1 ∧ Y_pot false ω = y.2} =
      ν.real {ω | Y_pot true ω = true} - ν.real {ω | Y_pot false ω = true} := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, sub_zero, one_mul, sub_self,
    zero_mul, add_zero, zero_sub, neg_mul, zero_add]
  have hY₁_part : {ω | Y_pot true ω = true} =
      {ω | Y_pot true ω = true ∧ Y_pot false ω = false} ∪
        {ω | Y_pot true ω = true ∧ Y_pot false ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases Y_pot false ω <;> simp
  have hY₀_part : {ω | Y_pot false ω = true} =
      {ω | Y_pot true ω = false ∧ Y_pot false ω = true} ∪
        {ω | Y_pot true ω = true ∧ Y_pot false ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases Y_pot true ω <;> simp
  have hdisj₁ : Disjoint {ω | Y_pot true ω = true ∧ Y_pot false ω = false}
      {ω | Y_pot true ω = true ∧ Y_pot false ω = true} :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      rw [h₁.2] at h₂
      exact Bool.false_ne_true h₂.2
  have hdisj₀ : Disjoint {ω | Y_pot true ω = false ∧ Y_pot false ω = true}
      {ω | Y_pot true ω = true ∧ Y_pot false ω = true} :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      rw [h₁.1] at h₂
      exact Bool.false_ne_true h₂.1
  have hm₁₁ : MeasurableSet {ω | Y_pot true ω = true ∧ Y_pot false ω = true} := hY₁.inter hY₀
  rw [hY₁_part, measureReal_union hdisj₁ hm₁₁, hY₀_part, measureReal_union hdisj₀ hm₁₁]
  ring

/-- Non-vacuity witness for `IsPotentialOutcomeConsistent` (Equation (4)) and
the standing hypotheses of `condRecoveryProb_eq_integral_potentialOutcomeReal`,
`cate_eq_integral_iteEffect`, and `deterministic_potentialOutcome_cate_eq_iteEffect` on the
non-degenerate finite product probability space `Bool × Bool × Bool`, exhibiting positive
probability of benefit and harm on stratum `L = true` and deterministic potential outcomes on
stratum `L = false`. -/
theorem exists_isPotentialOutcomeConsistent_witness :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (μ_int : Bool → Measure (Bool × Bool × Bool))
      (_ : IsProbabilityMeasure (μ_int true)) (_ : IsProbabilityMeasure (μ_int false))
      (Y L : Bool × Bool × Bool → Bool) (Y_pot : Bool → Bool × Bool × Bool → Bool),
      IsPotentialOutcomeConsistent μ_int Y L μ Y_pot ∧
        (∀ l, MeasurableSet {ω | L ω = l}) ∧
        (∀ x, MeasurableSet {ω | Y_pot x ω = true}) ∧
        (∀ l, μ {ω | L ω = l} ≠ 0) ∧
        (∀ x ω, L ω = false → Y_pot x ω = Y_pot x (false, true, true)) ∧
        probBenefit μ Y_pot = 1 / 8 ∧
        probHarm μ Y_pot = 1 / 8 := by
  let μ : Measure (Bool × Bool × Bool) :=
    (1 / 8 : ℝ≥0∞) •
      (Measure.dirac (true, true, true) + Measure.dirac (true, true, false) +
       Measure.dirac (true, false, true) + Measure.dirac (true, false, false) +
       Measure.dirac (false, true, true) + Measure.dirac (false, true, false) +
       Measure.dirac (false, false, true) + Measure.dirac (false, false, false))
  have h8 : (8 : ℝ≥0∞)⁻¹ * 8 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
    calc
      (8 : ℝ≥0∞)⁻¹ * (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = (8 : ℝ≥0∞)⁻¹ * 8 := by norm_num
      _ = 1 := h8
  let Y : Bool × Bool × Bool → Bool := fun ω ↦ if ω.1 then ω.2.1 else true
  let L : Bool × Bool × Bool → Bool := Prod.fst
  let Y_pot : Bool → Bool × Bool × Bool → Bool :=
    fun x ω ↦ if ω.1 then (if x then ω.2.1 else ω.2.2) else true
  refine ⟨μ, hprob, fun _ ↦ μ, hprob, hprob, Y, L, Y_pot, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y l
    refine ⟨?_, rfl⟩
    cases x <;> cases y <;> cases l <;>
      simp only [μ, Y, L, Y_pot, smul_apply, add_apply, Measure.dirac_apply, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply,
        Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, and_self, and_false,
        false_and, ↓reduceIte, add_zero, zero_add]
  · intro _; exact MeasurableSet.of_discrete
  · intro _; exact MeasurableSet.of_discrete
  · intro l
    cases l <;>
      simp only [μ, L, smul_apply, add_apply, Measure.dirac_apply, Set.mem_ofPred_eq,
        Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply, Bool.true_eq_false,
        Bool.false_eq_true, not_false_eq_true, add_zero, zero_add, smul_eq_mul, one_div]
    all_goals simp
  · intro x ω hω
    simp [Y_pot, L, hω]
  · simp only [probBenefit_def, Measure.real, μ, Y_pot, smul_apply, add_apply, Measure.dirac_apply,
      Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply,
      Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, and_self, and_false,
      false_and, add_zero, zero_add]
    norm_num
  · simp only [probHarm_def, Measure.real, μ, Y_pot, smul_apply, add_apply, Measure.dirac_apply,
      Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply,
      Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, and_self, and_false,
      false_and, add_zero, zero_add]
    norm_num

end PotentialOutcomesAndCounterfactuals

end
end Papers.arxiv_2301_11976
