module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacai Liu, Wenye Li, Dachao Lin, Ke Wei,
   Zhihua Zhang, "On the Convergence of Projected Policy Gradient for Any Constant Step Sizes",
   arXiv:2311.01104 (v6), https://arxiv.org/abs/2311.01104v6. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Decision Process Foundations, Value Bounds, and Performance Difference

Foundational definitions and preliminary lemmas for finite tabular discounted Markov decision
processes from Sections 1 and 2.1 of `arXiv:2311.01104v6`, formulated directly on the canonical
`ProbabilityTheory` MDP carriers (`PMF`, `bellmanActionVal`, `randPolicyValue`, `optValue`, and
`stateOccupancy`): expected stage rewards, state and state-action value functions, advantage
functions, discounted state visitation distributions, optimal action sets, non-optimal action mass
`b^π_s`, the optimal advantage gap `Δ`, uniform bounds on `V`, `Q`, and `A`, perturbation bounds,
the Kakade–Langford performance difference lemma, and the two-sided error bounds relating
`V*(ρ) - V^π(ρ)` and `b^π`.

## Main declarations

- `Papers.arxiv_2311_01104.expectedReward`, `Papers.arxiv_2311_01104.stateVal`,
  `Papers.arxiv_2311_01104.optStateVal`, `Papers.arxiv_2311_01104.actionVal`,
  `Papers.arxiv_2311_01104.optActionVal`, `Papers.arxiv_2311_01104.advantage`,
  `Papers.arxiv_2311_01104.optAdvantage`: state values, Q-values, and advantage functions.
- `Papers.arxiv_2311_01104.weightedVal`, `Papers.arxiv_2311_01104.stateVisitation`,
  `Papers.arxiv_2311_01104.stateVisitation_ge`: weighted state values and normalized discounted
  visitation distributions with the traversal lower bound `(1 - γ) * μ(s) ≤ d^π_μ(s)`.
- `Papers.arxiv_2311_01104.optActions`, `Papers.arxiv_2311_01104.policyOptActions`,
  `Papers.arxiv_2311_01104.nonOptProb`, `Papers.arxiv_2311_01104.suboptStates`,
  `Papers.arxiv_2311_01104.optAdvantageGap`, `Papers.arxiv_2311_01104.IsOptimalPolicy`:
  optimal action sets, non-optimal probability mass, advantage gap, and policy optimality.
- `Papers.arxiv_2311_01104.stateVal_mem_Icc`, `Papers.arxiv_2311_01104.actionVal_mem_Icc`,
  `Papers.arxiv_2311_01104.advantage_mem_Icc`,
  `Papers.arxiv_2311_01104.norm_optActionVal_sub_actionVal_le`,
  `Papers.arxiv_2311_01104.norm_optAdvantage_sub_advantage_le`,
  `Papers.arxiv_2311_01104.norm_optStateVal_sub_stateVal_le_div`,
  `Papers.arxiv_2311_01104.weightedVal_sub_weightedVal_eq_visitation`,
  `Papers.arxiv_2311_01104.weightedVal_opt_sub_le_visitation_nonOptProb`,
  `Papers.arxiv_2311_01104.sum_mul_nonOptProb_le_weightedVal_opt_sub_div`: Section 2.1 lemmas.

## Source correspondence

Corresponds to `1.Introduction.tex` (`\eqref{V}`, `\eqref{Q}`,
`\eqref{objective}`, `\eqref{eq:visitation}`, Definition `\ref{optimal gap}`, Assumptions
`\ref{bounded reward}` and `\ref{traversal initial distribution}`, `\eqref{bound of d}`) and
`2.Preliminary.tex` (Lemmas `\ref{bounds of V Q A}`,
`\ref{lemma: advantage_Lemma}`, `\ref{performanceDifferenceLemma}`, `\ref{lemma: V error le b}`,
and `\ref{lemma: b le V error}`).

## Formalization Notes

None in Section 1 or Section 2.1.
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2311_01104

section ExpectedRewardDefs

variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → S → ℝ)

/-- Expected immediate reward `∑ s', P(s' | s, a) * r(s, a, s')` bridging three-argument
rewards to `ProbabilityTheory.bellmanActionVal`. -/
def expectedReward (s : S) (a : A) : ℝ :=
  ∑ s' : S, (P s a s').toReal * r s a s'

lemma expectedReward_def (s : S) (a : A) :
    expectedReward P r s a = ∑ s' : S, (P s a s').toReal * r s a s' := by rfl

@[simp, grind =]
lemma expectedReward_apply (s : S) (a : A) :
    expectedReward P r s a = ∑ s' : S, (P s a s').toReal * r s a s' := by rfl

lemma expectedReward_mem_Icc (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) (s : S) (a : A) :
    expectedReward P r s a ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hr s a s').1, ?_⟩
  calc
    expectedReward P r s a
      = ∑ s' : S, (P s a s').toReal * r s a s' := by rfl
    _ ≤ ∑ s' : S, (P s a s').toReal * 1 :=
        Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hr s a s').2 ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

end ExpectedRewardDefs

section CoreMDPDefs

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- State value function `V^π : S → ℝ` of a stationary randomized policy `π : S → PMF A`. -/
def stateVal (π : S → PMF A) : S → ℝ :=
  ProbabilityTheory.randPolicyValue P (expectedReward P r) hγ₀ hγ₁ π

lemma stateVal_def (π : S → PMF A) :
    stateVal P r hγ₀ hγ₁ π =
      ProbabilityTheory.randPolicyValue P (expectedReward P r) hγ₀ hγ₁ π := by rfl

@[simp, grind =]
lemma stateVal_apply (π : S → PMF A) (s : S) :
    stateVal P r hγ₀ hγ₁ π s =
      ProbabilityTheory.randPolicyValue P (expectedReward P r) hγ₀ hγ₁ π s := by rfl

/-- Optimal state value function `V^* : S → ℝ`. -/
def optStateVal [Nonempty A] : S → ℝ :=
  ProbabilityTheory.optValue P (expectedReward P r) hγ₀ hγ₁

lemma optStateVal_def [Nonempty A] :
    optStateVal P r hγ₀ hγ₁ =
      ProbabilityTheory.optValue P (expectedReward P r) hγ₀ hγ₁ := by rfl

@[simp, grind =]
lemma optStateVal_apply [Nonempty A] (s : S) :
    optStateVal P r hγ₀ hγ₁ s =
      ProbabilityTheory.optValue P (expectedReward P r) hγ₀ hγ₁ s := by rfl

/-- State-action value function `Q^π(s, a)` of a stationary policy `π`. -/
def actionVal (π : S → PMF A) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π) s a

lemma actionVal_def (π : S → PMF A) (s : S) (a : A) :
    actionVal P r hγ₀ hγ₁ π s a =
      ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
        (stateVal P r hγ₀ hγ₁ π) s a := by rfl

lemma actionVal_eq (π : S → PMF A) (s : S) (a : A) :
    actionVal P r hγ₀ hγ₁ π s a =
      ∑ s' : S, (P s a s').toReal * (r s a s' + γ * stateVal P r hγ₀ hγ₁ π s') := by
  rw [actionVal_def, ProbabilityTheory.bellmanActionVal_def, expectedReward_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Optimal state-action value function `Q^*(s, a)`. -/
def optActionVal [Nonempty A] (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ (optStateVal P r hγ₀ hγ₁) s a

lemma optActionVal_def [Nonempty A] (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a =
      ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
        (optStateVal P r hγ₀ hγ₁) s a := by rfl

lemma optActionVal_eq [Nonempty A] (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a =
      ∑ s' : S, (P s a s').toReal * (r s a s' + γ * optStateVal P r hγ₀ hγ₁ s') := by
  rw [optActionVal_def, ProbabilityTheory.bellmanActionVal_def, expectedReward_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Advantage function `A^π(s, a) = Q^π(s, a) - V^π(s)` of policy `π`. -/
def advantage (π : S → PMF A) (s : S) (a : A) : ℝ :=
  actionVal P r hγ₀ hγ₁ π s a - stateVal P r hγ₀ hγ₁ π s

lemma advantage_def (π : S → PMF A) (s : S) (a : A) :
    advantage P r hγ₀ hγ₁ π s a =
      actionVal P r hγ₀ hγ₁ π s a - stateVal P r hγ₀ hγ₁ π s := by rfl

@[simp, grind =]
lemma advantage_apply (π : S → PMF A) (s : S) (a : A) :
    advantage P r hγ₀ hγ₁ π s a =
      actionVal P r hγ₀ hγ₁ π s a - stateVal P r hγ₀ hγ₁ π s := by rfl

/-- Optimal advantage function `A^*(s, a) = Q^*(s, a) - V^*(s)`. -/
def optAdvantage [Nonempty A] (s : S) (a : A) : ℝ :=
  optActionVal P r hγ₀ hγ₁ s a - optStateVal P r hγ₀ hγ₁ s

lemma optAdvantage_def [Nonempty A] (s : S) (a : A) :
    optAdvantage P r hγ₀ hγ₁ s a =
      optActionVal P r hγ₀ hγ₁ s a - optStateVal P r hγ₀ hγ₁ s := by rfl

@[simp, grind =]
lemma optAdvantage_apply [Nonempty A] (s : S) (a : A) :
    optAdvantage P r hγ₀ hγ₁ s a =
      optActionVal P r hγ₀ hγ₁ s a - optStateVal P r hγ₀ hγ₁ s := by rfl

/-- Weighted average value `V(ρ) = ∑ s, ρ(s) * v(s)` under a state distribution `ρ : PMF S`. -/
def weightedVal (v : S → ℝ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * v s

lemma weightedVal_def (v : S → ℝ) (ρ : PMF S) :
    weightedVal v ρ = ∑ s : S, (ρ s).toReal * v s := by rfl

@[simp, grind =]
lemma weightedVal_apply (v : S → ℝ) (ρ : PMF S) :
    weightedVal v ρ = ∑ s : S, (ρ s).toReal * v s := by rfl

lemma weightedVal_pure (v : S → ℝ) (s : S) :
    weightedVal v (PMF.pure s) = v s := by
  classical
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Normalized discounted state visitation distribution
`d^π_μ(s) = (1 - γ) * stateOccupancy P μ π s`. -/
def stateVisitation (μ : PMF S) (π : S → PMF A) (s : S) : ℝ :=
  (1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π s

lemma stateVisitation_def (μ : PMF S) (π : S → PMF A) :
    stateVisitation P hγ₀ hγ₁ μ π = fun s ↦
      (1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π s := by
  rfl

@[simp, grind =]
lemma stateVisitation_apply (μ : PMF S) (π : S → PMF A) (s : S) :
    stateVisitation P hγ₀ hγ₁ μ π s =
      (1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π s := by
  rfl

end CoreMDPDefs

section CoreMDPLemmas

variable {S A : Type*} [Fintype S] [Fintype A]
variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

lemma sum_toReal_mul_actionVal (π : S → PMF A) (s : S) :
    ∑ a : A, (π s a).toReal * actionVal P r hγ₀ hγ₁ π s a =
      stateVal P r hγ₀ hγ₁ π s := by
  have hv := congr_fun (ProbabilityTheory.randPolicyBellmanOp_randPolicyValue
    P (expectedReward P r) hγ₀ hγ₁ π) s
  rw [ProbabilityTheory.randPolicyBellmanOp_apply] at hv
  simpa [actionVal_def, stateVal_def] using hv

lemma sum_toReal_mul_advantage (π : S → PMF A) (s : S) :
    ∑ a : A, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a = 0 := by
  simp only [advantage_apply, mul_sub, Finset.sum_sub_distrib,
    sum_toReal_mul_actionVal, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, sub_self]

lemma stateVal_le_optStateVal [Nonempty A] (π : S → PMF A) (s : S) :
    stateVal P r hγ₀ hγ₁ π s ≤ optStateVal P r hγ₀ hγ₁ s :=
  ProbabilityTheory.randPolicyValue_le_optValue P (expectedReward P r) hγ₀ hγ₁ π s

lemma actionVal_le_optActionVal [Nonempty A] (π : S → PMF A) (s : S) (a : A) :
    actionVal P r hγ₀ hγ₁ π s a ≤ optActionVal P r hγ₀ hγ₁ s a :=
  ProbabilityTheory.bellmanActionVal_mono P (expectedReward P r) hγ₀
    (stateVal_le_optStateVal π) s a

lemma optStateVal_eq_sup'_optActionVal [Nonempty A] (s : S) :
    optStateVal P r hγ₀ hγ₁ s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optActionVal P r hγ₀ hγ₁ s a) := by
  have hv := congr_fun (ProbabilityTheory.optBellmanOp_optValue
    P (expectedReward P r) hγ₀ hγ₁) s
  rw [ProbabilityTheory.optBellmanOp_apply] at hv
  simpa [optStateVal_def, optActionVal_def] using hv.symm

lemma optActionVal_le_optStateVal [Nonempty A] (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a ≤ optStateVal P r hγ₀ hγ₁ s := by
  rw [optStateVal_eq_sup'_optActionVal]
  exact Finset.le_sup' (fun b ↦ optActionVal P r hγ₀ hγ₁ s b) (Finset.mem_univ a)

lemma optAdvantage_nonpos [Nonempty A] (s : S) (a : A) :
    optAdvantage P r hγ₀ hγ₁ s a ≤ 0 := by
  rw [optAdvantage_apply]
  linarith [optActionVal_le_optStateVal (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) s a]

lemma max_advantage_nonneg [Nonempty A] (π : S → PMF A) (s : S) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ advantage P r hγ₀ hγ₁ π s a) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ advantage P r hγ₀ hγ₁ π s a)
  calc
    (0 : ℝ) = ∑ a : A, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a :=
      (sum_toReal_mul_advantage π s).symm
    _ ≤ ∑ a : A, (π s a).toReal * M :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun b ↦ advantage P r hγ₀ hγ₁ π s b) (Finset.mem_univ a))
        ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

lemma stateVisitation_nonneg (μ : PMF S) (π : S → PMF A) (s : S) :
    0 ≤ stateVisitation P hγ₀ hγ₁ μ π s :=
  mul_nonneg (sub_nonneg.mpr hγ₁.le)
    (ProbabilityTheory.stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s)

lemma sum_stateVisitation_eq_one (μ : PMF S) (π : S → PMF A) :
    ∑ s : S, stateVisitation P hγ₀ hγ₁ μ π s = 1 := by
  have hflow := ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow
    P hγ₀ hγ₁ (μ := fun s' ↦ (μ s').toReal) (fun _ ↦ ENNReal.toReal_nonneg) π
  have hmass := hflow.one_sub_mul_sum_eq
  have hnu : ∑ s : S, ∑ a : A,
      ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π (s, a) =
      ∑ s : S, ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [ProbabilityTheory.policyOccupancyFlow_apply, ← Finset.mul_sum,
      PMF.sum_toReal_eq_one, mul_one]
  calc
    ∑ s : S, stateVisitation P hγ₀ hγ₁ μ π s
      = (1 - γ) * ∑ s : S,
          ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π s := by
          simp [stateVisitation_apply, Finset.mul_sum]
    _ = (1 - γ) * ∑ s : S, ∑ a : A,
          ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π (s, a) :=
          congrArg ((1 - γ) * ·) hnu.symm
    _ = ∑ s : S, (μ s).toReal := hmass
    _ = 1 := PMF.sum_toReal_eq_one μ

lemma isProbDist_stateVisitation (μ : PMF S) (π : S → PMF A) :
    ProbabilityTheory.IsProbDist (stateVisitation P hγ₀ hγ₁ μ π) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨stateVisitation_nonneg μ π, sum_stateVisitation_eq_one μ π⟩

lemma stateVisitation_ge (μ : PMF S) (π : S → PMF A) (s : S) :
    (1 - γ) * (μ s).toReal ≤ stateVisitation P hγ₀ hγ₁ μ π s := by
  rw [stateVisitation_apply]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hγ₁.le)
  have hflow := ProbabilityTheory.stateOccupancy_flow_eq
    P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π s
  have hocc : ∀ s', 0 ≤ ProbabilityTheory.stateOccupancy
      P hγ₀ hγ₁ (fun x ↦ (μ x).toReal) π s' :=
    ProbabilityTheory.stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π
  have hsum_nonneg : 0 ≤ γ * ∑ s' : S, ∑ a : A,
      ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun x ↦ (μ x).toReal) π s' *
        (π s' a).toReal * (P s' a s).toReal :=
    mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (mul_nonneg (hocc s') ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  linarith

lemma stateVisitation_ge_of_min (μ : PMF S) {μMin : ℝ}
    (hμ : ∀ s', μMin ≤ (μ s').toReal) (π : S → PMF A) (s : S) :
    (1 - γ) * μMin ≤ stateVisitation P hγ₀ hγ₁ μ π s :=
  (mul_le_mul_of_nonneg_left (hμ s) (sub_nonneg.mpr hγ₁.le)).trans (stateVisitation_ge μ π s)

lemma weightedVal_opt_sub_stateVal_nonneg [Nonempty A] (ρ : PMF S) (π : S → PMF A) :
    0 ≤ weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ := by
  rw [weightedVal_def, weightedVal_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [← mul_sub]
  exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (stateVal_le_optStateVal π s))

end CoreMDPLemmas

section OptimalSetsAndGap

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Set `𝒜*_s = argmax_a Q^*(s, a)` of globally optimal actions at state `s`. -/
def optActions [Nonempty A] (s : S) : Finset A :=
  @Finset.filter A (fun a ↦ optActionVal P r hγ₀ hγ₁ s a = optStateVal P r hγ₀ hγ₁ s)
    (Classical.decPred _) Finset.univ

lemma optActions_def [Nonempty A] (s : S) :
    optActions P r hγ₀ hγ₁ s = @Finset.filter A
      (fun a ↦ optActionVal P r hγ₀ hγ₁ s a = optStateVal P r hγ₀ hγ₁ s)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_optActions_iff [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {s : S} {a : A} :
    a ∈ optActions P r hγ₀ hγ₁ s ↔
      optActionVal P r hγ₀ hγ₁ s a = optStateVal P r hγ₀ hγ₁ s := by
  rw [optActions_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ a, h⟩⟩

lemma mem_optActions_iff_optAdvantage [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {s : S} {a : A} :
    a ∈ optActions P r hγ₀ hγ₁ s ↔ optAdvantage P r hγ₀ hγ₁ s a = 0 := by
  rw [mem_optActions_iff, optAdvantage_apply, sub_eq_zero]

lemma optActions_nonempty [Nonempty A] (s : S) :
    (optActions P r hγ₀ hγ₁ s).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ optActionVal P r hγ₀ hγ₁ s a)
  refine ⟨a, mem_optActions_iff.mpr ?_⟩
  rw [optStateVal_eq_sup'_optActionVal, ha]

lemma optAdvantage_lt_zero_of_not_mem [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {s : S} {a : A}
    (ha : a ∉ optActions P r hγ₀ hγ₁ s) :
    optAdvantage P r hγ₀ hγ₁ s a < 0 := by
  rw [mem_optActions_iff_optAdvantage] at ha
  exact lt_of_le_of_ne (optAdvantage_nonpos s a) ha

/-- Set `𝒜^π_s = argmax_a A^π(s, a)` of `π`-optimal actions at state `s`. -/
def policyOptActions [Nonempty A] (π : S → PMF A) (s : S) : Finset A :=
  @Finset.filter A (fun a ↦ advantage P r hγ₀ hγ₁ π s a =
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b))
    (Classical.decPred _) Finset.univ

lemma policyOptActions_def [Nonempty A] (π : S → PMF A) (s : S) :
    policyOptActions P r hγ₀ hγ₁ π s = @Finset.filter A
      (fun a ↦ advantage P r hγ₀ hγ₁ π s a =
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b))
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_policyOptActions_iff [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} {s : S} {a : A} :
    a ∈ policyOptActions P r hγ₀ hγ₁ π s ↔
      advantage P r hγ₀ hγ₁ π s a =
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) := by
  rw [policyOptActions_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ a, h⟩⟩

lemma mem_policyOptActions_iff_actionVal [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} {s : S} {a : A} :
    a ∈ policyOptActions P r hγ₀ hγ₁ π s ↔
      actionVal P r hγ₀ hγ₁ π s a =
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) := by
  rw [mem_policyOptActions_iff]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) =
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) -
        stateVal P r hγ₀ hγ₁ π s := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_
      rw [advantage_apply]
      exact sub_le_sub_right
        (Finset.le_sup' (fun c ↦ actionVal P r hγ₀ hγ₁ π s c) (Finset.mem_univ b)) _
    · obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun b ↦ actionVal P r hγ₀ hγ₁ π s b)
      rw [hb]
      have hle : advantage P r hγ₀ hγ₁ π s b ≤
          Finset.univ.sup' Finset.univ_nonempty (fun c ↦ advantage P r hγ₀ hγ₁ π s c) :=
        Finset.le_sup' (fun c ↦ advantage P r hγ₀ hγ₁ π s c) (Finset.mem_univ b)
      rw [advantage_apply] at hle
      linarith
  rw [hsup, advantage_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma policyOptActions_nonempty [Nonempty A] (π : S → PMF A) (s : S) :
    (policyOptActions P r hγ₀ hγ₁ π s).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ advantage P r hγ₀ hγ₁ π s a)
  exact ⟨a, mem_policyOptActions_iff.mpr ha.symm⟩

lemma advantage_lt_sup'_of_not_mem [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} {s : S} {a : A}
    (ha : a ∉ policyOptActions P r hγ₀ hγ₁ π s) :
    advantage P r hγ₀ hγ₁ π s a <
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) := by
  rw [mem_policyOptActions_iff] at ha
  exact lt_of_le_of_ne
    (Finset.le_sup' (fun b ↦ advantage P r hγ₀ hγ₁ π s b) (Finset.mem_univ a)) ha

/-- Probability mass `b^π_s = π_s(𝒜 \ 𝒜^*_s)` placed on non-optimal actions at state `s`. -/
def nonOptProb [Nonempty A] (π : S → PMF A) (s : S) : ℝ :=
  @Finset.sum A ℝ _ (@Finset.filter A (fun a ↦ a ∉ optActions P r hγ₀ hγ₁ s)
    (Classical.decPred _) Finset.univ) (fun a ↦ (π s a).toReal)

lemma nonOptProb_def [Nonempty A] (π : S → PMF A) (s : S) :
    nonOptProb P r hγ₀ hγ₁ π s =
      @Finset.sum A ℝ _ (@Finset.filter A (fun a ↦ a ∉ optActions P r hγ₀ hγ₁ s)
        (Classical.decPred _) Finset.univ) (fun a ↦ (π s a).toReal) := by rfl

lemma nonOptProb_eq_sum_sdiff [Nonempty A] [DecidableEq A] (π : S → PMF A) (s : S) :
    nonOptProb P r hγ₀ hγ₁ π s =
      ∑ a ∈ Finset.univ \ optActions P r hγ₀ hγ₁ s, (π s a).toReal := by
  rw [nonOptProb_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_sdiff]

lemma nonOptProb_nonneg [Nonempty A] (π : S → PMF A) (s : S) :
    0 ≤ nonOptProb P r hγ₀ hγ₁ π s := by
  classical
  rw [nonOptProb_eq_sum_sdiff]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

lemma nonOptProb_le_one [Nonempty A] (π : S → PMF A) (s : S) :
    nonOptProb P r hγ₀ hγ₁ π s ≤ 1 := by
  classical
  rw [nonOptProb_eq_sum_sdiff, ← PMF.sum_toReal_eq_one (π s)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    fun _ _ _ ↦ ENNReal.toReal_nonneg

lemma one_sub_nonOptProb_eq [Nonempty A] (π : S → PMF A) (s : S) :
    1 - nonOptProb P r hγ₀ hγ₁ π s =
      ∑ a ∈ optActions P r hγ₀ hγ₁ s, (π s a).toReal := by
  classical
  rw [nonOptProb_eq_sum_sdiff]
  have hsum : ∑ a ∈ optActions P r hγ₀ hγ₁ s, (π s a).toReal +
      ∑ a ∈ Finset.univ \ optActions P r hγ₀ hγ₁ s, (π s a).toReal = 1 := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ _), PMF.sum_toReal_eq_one]
  linarith

/-- Set `S̃ = {s ∈ S | 𝒜^*_s ≠ 𝒜}` of states admitting at least one non-optimal action. -/
def suboptStates [Nonempty A] : Finset S :=
  @Finset.filter S (fun s ↦ optActions P r hγ₀ hγ₁ s ≠ Finset.univ)
    (Classical.decPred _) Finset.univ

lemma suboptStates_def [Nonempty A] :
    suboptStates P r hγ₀ hγ₁ = @Finset.filter S
      (fun s ↦ optActions P r hγ₀ hγ₁ s ≠ Finset.univ)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_suboptStates_iff [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {s : S} :
    s ∈ suboptStates P r hγ₀ hγ₁ ↔ optActions P r hγ₀ hγ₁ s ≠ Finset.univ := by
  rw [suboptStates_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ s, h⟩⟩

lemma nonOptProb_eq_zero_of_not_mem_suboptStates [Nonempty A] {π : S → PMF A} {s : S}
    (hs : s ∉ suboptStates P r hγ₀ hγ₁) :
    nonOptProb P r hγ₀ hγ₁ π s = 0 := by
  classical
  rw [mem_suboptStates_iff, not_not] at hs
  rw [nonOptProb_eq_sum_sdiff, hs, Finset.sdiff_self, Finset.sum_empty]

private lemma stateGapNonempty [Nonempty A] {s : S}
    (hs : s ∈ suboptStates P r hγ₀ hγ₁) :
    ∃ a : A, a ∉ optActions P r hγ₀ hγ₁ s := by
  classical
  rw [mem_suboptStates_iff] at hs
  by_contra hnone
  push Not at hnone
  exact hs (Finset.eq_univ_iff_forall.mpr hnone)

/-- Set of suboptimal state-action pairs `(s, a)` with `a ∉ 𝒜^*_s`. -/
def suboptPairs [Nonempty A] : Finset (S × A) :=
  @Finset.filter (S × A) (fun sa ↦ sa.2 ∉ optActions P r hγ₀ hγ₁ sa.1)
    (Classical.decPred _) Finset.univ

lemma suboptPairs_def [Nonempty A] :
    suboptPairs P r hγ₀ hγ₁ = @Finset.filter (S × A)
      (fun sa ↦ sa.2 ∉ optActions P r hγ₀ hγ₁ sa.1) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_suboptPairs_iff [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {sa : S × A} :
    sa ∈ suboptPairs P r hγ₀ hγ₁ ↔ sa.2 ∉ optActions P r hγ₀ hγ₁ sa.1 := by
  rw [suboptPairs_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ sa, h⟩⟩

lemma suboptPairs_nonempty_iff [Nonempty A] :
    (suboptPairs P r hγ₀ hγ₁).Nonempty ↔ (suboptStates P r hγ₀ hγ₁).Nonempty := by
  classical
  simp only [Finset.Nonempty, mem_suboptPairs_iff, mem_suboptStates_iff, ne_eq,
    Finset.eq_univ_iff_forall, not_forall]
  exact ⟨fun ⟨⟨s, a⟩, ha⟩ ↦ ⟨s, a, ha⟩, fun ⟨s, a, ha⟩ ↦ ⟨⟨s, a⟩, ha⟩⟩

/-- Optimal advantage gap `Δ = min_{s ∈ S̃, a ∉ 𝒜^*_s} |A^*(s, a)|`, guarded to `0` when
`S̃ = ∅`. -/
def optAdvantageGap [Nonempty A] : ℝ :=
  @dite ℝ (suboptPairs P r hγ₀ hγ₁).Nonempty (Classical.propDecidable _)
    (fun h ↦ (suboptPairs P r hγ₀ hγ₁).inf' h fun sa ↦ |optAdvantage P r hγ₀ hγ₁ sa.1 sa.2|)
    (fun _ ↦ 0)

lemma optAdvantageGap_def [Nonempty A] :
    optAdvantageGap P r hγ₀ hγ₁ =
      @dite ℝ (suboptPairs P r hγ₀ hγ₁).Nonempty (Classical.propDecidable _)
        (fun h ↦ (suboptPairs P r hγ₀ hγ₁).inf' h fun sa ↦ |optAdvantage P r hγ₀ hγ₁ sa.1 sa.2|)
        (fun _ ↦ 0) := by rfl

lemma optAdvantageGap_le [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {s : S} {a : A}
    (ha : a ∉ optActions P r hγ₀ hγ₁ s) :
    optAdvantageGap P r hγ₀ hγ₁ ≤ |optAdvantage P r hγ₀ hγ₁ s a| := by
  have hmem : (s, a) ∈ suboptPairs P r hγ₀ hγ₁ := mem_suboptPairs_iff.mpr ha
  have hne : (suboptPairs P r hγ₀ hγ₁).Nonempty := ⟨(s, a), hmem⟩
  rw [optAdvantageGap_def]
  split_ifs
  exact Finset.inf'_le (fun sa ↦ |optAdvantage P r hγ₀ hγ₁ sa.1 sa.2|) hmem

lemma optAdvantageGap_pos [Nonempty A]
    (hS : (suboptStates P r hγ₀ hγ₁).Nonempty) :
    0 < optAdvantageGap P r hγ₀ hγ₁ := by
  have hne : (suboptPairs P r hγ₀ hγ₁).Nonempty :=
    (suboptPairs_nonempty_iff P r hγ₀ hγ₁).mpr hS
  rw [optAdvantageGap_def]
  split_ifs
  rw [Finset.lt_inf'_iff]
  intro sa hsa
  rw [mem_suboptPairs_iff] at hsa
  exact abs_pos.mpr (optAdvantage_lt_zero_of_not_mem hsa).ne

lemma optAdvantageGap_nonneg [Nonempty A] :
    0 ≤ optAdvantageGap P r hγ₀ hγ₁ := by
  by_cases hS : (suboptStates P r hγ₀ hγ₁).Nonempty
  · exact (optAdvantageGap_pos P r hγ₀ hγ₁ hS).le
  · have hne : ¬ (suboptPairs P r hγ₀ hγ₁).Nonempty := by
      rwa [suboptPairs_nonempty_iff]
    rw [optAdvantageGap_def]
    split_ifs
    exact le_rfl

/-- Policy optimality predicate `V^π = V^*`. -/
def IsOptimalPolicy [Nonempty A] (π : S → PMF A) : Prop :=
  stateVal P r hγ₀ hγ₁ π = optStateVal P r hγ₀ hγ₁

lemma isOptimalPolicy_def [Nonempty A] (π : S → PMF A) :
    IsOptimalPolicy P r hγ₀ hγ₁ π =
      (stateVal P r hγ₀ hγ₁ π = optStateVal P r hγ₀ hγ₁) := by rfl

@[simp, grind =]
lemma isOptimalPolicy_iff [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔
      stateVal P r hγ₀ hγ₁ π = optStateVal P r hγ₀ hγ₁ := by rfl

end OptimalSetsAndGap

section PreliminaryLemmas

variable {S A : Type*} [Fintype S] [Fintype A]
variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

/-- Under bounded stage rewards `r ∈ [0, 1]`, the state value function satisfies
`V^π(s) ∈ [0, 1 / (1 - γ)]`. -/
lemma stateVal_mem_Icc (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (π : S → PMF A) (s : S) :
    stateVal P r hγ₀ hγ₁ π s ∈ Set.Icc 0 (1 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlo : 0 ≤ stateVal P r hγ₀ hγ₁ π := by
    refine ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp
      P (expectedReward P r) hγ₀ hγ₁ π fun s' ↦ ?_
    rw [ProbabilityTheory.randPolicyBellmanOp_apply]
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    rw [ProbabilityTheory.bellmanActionVal_zero_val]
    exact (expectedReward_mem_Icc P r hr s' a).1
  have hhi : stateVal P r hγ₀ hγ₁ π ≤ fun _ ↦ 1 / (1 - γ) := by
    refine ProbabilityTheory.randPolicyValue_le_of_randPolicyBellmanOp_le
      P (expectedReward P r) hγ₀ hγ₁ π fun s' ↦ ?_
    rw [ProbabilityTheory.randPolicyBellmanOp_apply]
    calc
      ∑ a : A, (π s' a).toReal *
          ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
            (fun _ ↦ 1 / (1 - γ)) s' a
        = ∑ a : A, (π s' a).toReal * (expectedReward P r s' a + γ * (1 / (1 - γ))) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [ProbabilityTheory.bellmanActionVal_def]
            simp only [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a : A, (π s' a).toReal * (1 + γ * (1 / (1 - γ))) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (add_le_add_left (expectedReward_mem_Icc P r hr s' a).2 _)
              ENNReal.toReal_nonneg
      _ = 1 + γ * (1 / (1 - γ)) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ = 1 / (1 - γ) := by field_simp [h1γ.ne']; ring
  exact ⟨hlo s, hhi s⟩

/-- Under bounded stage rewards `r ∈ [0, 1]`, the state-action value function satisfies
`Q^π(s, a) ∈ [0, 1 / (1 - γ)]`. -/
lemma actionVal_mem_Icc (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (π : S → PMF A) (s : S) (a : A) :
    actionVal P r hγ₀ hγ₁ π s a ∈ Set.Icc 0 (1 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [actionVal_def, ProbabilityTheory.bellmanActionVal_def]
  have hr_mem := expectedReward_mem_Icc P r hr s a
  have hV := fun s' ↦ stateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr π s'
  refine ⟨add_nonneg hr_mem.1 (mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hV s').1)), ?_⟩
  calc
    expectedReward P r s a + γ * ∑ s' : S, (P s a s').toReal * stateVal P r hγ₀ hγ₁ π s'
      ≤ 1 + γ * ∑ s' : S, (P s a s').toReal * (1 / (1 - γ)) :=
          add_le_add hr_mem.2 (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hV s').2 ENNReal.toReal_nonneg) hγ₀)
    _ = 1 + γ * (1 / (1 - γ)) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    _ = 1 / (1 - γ) := by field_simp [h1γ.ne']; ring

/-- Under bounded stage rewards `r ∈ [0, 1]`, the advantage function satisfies
`A^π(s, a) ∈ [-1 / (1 - γ), 1 / (1 - γ)]`. -/
lemma advantage_mem_Icc (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (π : S → PMF A) (s : S) (a : A) :
    advantage P r hγ₀ hγ₁ π s a ∈ Set.Icc (- (1 / (1 - γ))) (1 / (1 - γ)) := by
  have hV := stateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr π s
  have hQ := actionVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr π s a
  rw [advantage_apply]
  exact ⟨by linarith [hQ.1, hV.2], by linarith [hQ.2, hV.1]⟩

/-- Optimal state value bounds `V^*(s) ∈ [0, 1 / (1 - γ)]`. -/
lemma optStateVal_mem_Icc [Nonempty A] (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) (s : S) :
    optStateVal P r hγ₀ hγ₁ s ∈ Set.Icc 0 (1 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let a₀ : A := Classical.arbitrary A
  have hlo : 0 ≤ optStateVal P r hγ₀ hγ₁ s :=
    (stateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr
      (fun _ ↦ PMF.pure a₀) s).1.trans (stateVal_le_optStateVal _ s)
  have hhi : optStateVal P r hγ₀ hγ₁ ≤ fun _ ↦ 1 / (1 - γ) := by
    refine ProbabilityTheory.optValue_le_of_optBellmanOp_le
      P (expectedReward P r) hγ₀ hγ₁ fun s' ↦ ?_
    rw [ProbabilityTheory.optBellmanOp_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [ProbabilityTheory.bellmanActionVal_def]
    simp only [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hr_le := (expectedReward_mem_Icc P r hr s' a).2
    have heq : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [h1γ.ne']; ring
    linarith
  exact ⟨hlo, hhi s⟩

/-- Optimal state-action value bounds `Q^*(s, a) ∈ [0, 1 / (1 - γ)]`. -/
lemma optActionVal_mem_Icc [Nonempty A] (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (s : S) (a : A) :
    optActionVal P r hγ₀ hγ₁ s a ∈ Set.Icc 0 (1 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [optActionVal_def, ProbabilityTheory.bellmanActionVal_def]
  have hr_mem := expectedReward_mem_Icc P r hr s a
  have hV := fun s' ↦ optStateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr s'
  refine ⟨add_nonneg hr_mem.1 (mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hV s').1)), ?_⟩
  calc
    expectedReward P r s a + γ * ∑ s' : S, (P s a s').toReal * optStateVal P r hγ₀ hγ₁ s'
      ≤ 1 + γ * ∑ s' : S, (P s a s').toReal * (1 / (1 - γ)) :=
          add_le_add hr_mem.2 (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hV s').2 ENNReal.toReal_nonneg) hγ₀)
    _ = 1 + γ * (1 / (1 - γ)) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    _ = 1 / (1 - γ) := by field_simp [h1γ.ne']; ring

/-- Optimal advantage bounds `A^*(s, a) ∈ [-1 / (1 - γ), 1 / (1 - γ)]`. -/
lemma optAdvantage_mem_Icc [Nonempty A] (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (s : S) (a : A) :
    optAdvantage P r hγ₀ hγ₁ s a ∈ Set.Icc (- (1 / (1 - γ))) (1 / (1 - γ)) := by
  have hV := optStateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr s
  have hQ := optActionVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr s a
  rw [optAdvantage_apply]
  exact ⟨by linarith [hQ.1, hV.2], by linarith [hQ.2, hV.1]⟩

/-- Upper bound `optAdvantageGap ≤ 1 / (1 - γ)` under bounded rewards when `S̃` is nonempty. -/
lemma optAdvantageGap_le_one_div [Nonempty A] (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    (hS : (suboptStates P r hγ₀ hγ₁).Nonempty) :
    optAdvantageGap P r hγ₀ hγ₁ ≤ 1 / (1 - γ) := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨a, ha⟩ := stateGapNonempty P r hγ₀ hγ₁ hs
  have hmem := optAdvantage_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr s a
  exact (optAdvantageGap_le ha).trans (abs_le.mpr ⟨hmem.1, hmem.2⟩)

/-- Pointwise action-value perturbation bound `|Q^*(s, a) - Q^π(s, a)| ≤ γ * ‖V^* - V^π‖_∞`. -/
lemma abs_optActionVal_sub_actionVal_le [Nonempty A] (π : S → PMF A) (s : S) (a : A) :
    |optActionVal P r hγ₀ hγ₁ s a - actionVal P r hγ₀ hγ₁ π s a| ≤
      γ * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
  rw [optActionVal_def, actionVal_def, ProbabilityTheory.bellmanActionVal_def,
    ProbabilityTheory.bellmanActionVal_def]
  have hdiff :
      (expectedReward P r s a + γ * ∑ s' : S, (P s a s').toReal * optStateVal P r hγ₀ hγ₁ s') -
        (expectedReward P r s a + γ * ∑ s' : S, (P s a s').toReal * stateVal P r hγ₀ hγ₁ π s') =
        γ * ∑ s' : S, (P s a s').toReal *
          (optStateVal P r hγ₀ hγ₁ s' - stateVal P r hγ₀ hγ₁ π s') := by
    have hcongr : ∑ s' : S, (P s a s').toReal *
        (optStateVal P r hγ₀ hγ₁ s' - stateVal P r hγ₀ hγ₁ π s') =
        ∑ s' : S, ((P s a s').toReal * optStateVal P r hγ₀ hγ₁ s' -
          (P s a s').toReal * stateVal P r hγ₀ hγ₁ π s') :=
      Finset.sum_congr rfl fun s' _ ↦ mul_sub _ _ _
    rw [hcongr, Finset.sum_sub_distrib]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ s' : S, (P s a s').toReal * (optStateVal P r hγ₀ hγ₁ s' - stateVal P r hγ₀ hγ₁ π s')|
      ≤ ∑ s' : S, |(P s a s').toReal *
          (optStateVal P r hγ₀ hγ₁ s' - stateVal P r hγ₀ hγ₁ π s')| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, (P s a s').toReal * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hn := norm_le_pi_norm (optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π) s'
          rw [Pi.sub_apply, Real.norm_eq_abs] at hn
          exact hn
    _ = ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Uniform action-value perturbation bound `‖Q^* - Q^π‖_∞ ≤ γ * ‖V^* - V^π‖_∞`. -/
lemma norm_optActionVal_sub_actionVal_le [Nonempty A] (π : S → PMF A) :
    ‖fun sa : S × A ↦
        optActionVal P r hγ₀ hγ₁ sa.1 sa.2 - actionVal P r hγ₀ hγ₁ π sa.1 sa.2‖ ≤
      γ * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun sa ↦ by
    rw [Real.norm_eq_abs]
    exact abs_optActionVal_sub_actionVal_le π sa.1 sa.2

/-- Pointwise advantage perturbation bound `|A^*(s, a) - A^π(s, a)| ≤ ‖V^* - V^π‖_∞`. -/
lemma abs_optAdvantage_sub_advantage_le [Nonempty A] (π : S → PMF A) (s : S) (a : A) :
    |optAdvantage P r hγ₀ hγ₁ s a - advantage P r hγ₀ hγ₁ π s a| ≤
      ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
  have hQdiff : 0 ≤ optActionVal P r hγ₀ hγ₁ s a - actionVal P r hγ₀ hγ₁ π s a :=
    sub_nonneg.mpr (actionVal_le_optActionVal π s a)
  have hVdiff : 0 ≤ optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s :=
    sub_nonneg.mpr (stateVal_le_optStateVal π s)
  have hQle : optActionVal P r hγ₀ hγ₁ s a - actionVal P r hγ₀ hγ₁ π s a ≤
      γ * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
    have h := abs_optActionVal_sub_actionVal_le
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π s a
    rwa [abs_of_nonneg hQdiff] at h
  have hQle1 : optActionVal P r hγ₀ hγ₁ s a - actionVal P r hγ₀ hγ₁ π s a ≤
      ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ :=
    hQle.trans (mul_le_of_le_one_left (norm_nonneg _) hγ₁.le)
  have hVle : optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s ≤
      ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
    have hn := norm_le_pi_norm (optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π) s
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hVdiff] at hn
    exact hn
  rw [optAdvantage_apply, advantage_apply]
  have heq : (optActionVal P r hγ₀ hγ₁ s a - optStateVal P r hγ₀ hγ₁ s) -
      (actionVal P r hγ₀ hγ₁ π s a - stateVal P r hγ₀ hγ₁ π s) =
      (optActionVal P r hγ₀ hγ₁ s a - actionVal P r hγ₀ hγ₁ π s a) -
      (optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s) := by ring
  rw [heq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform advantage perturbation bound `‖A^* - A^π‖_∞ ≤ ‖V^* - V^π‖_∞`. -/
lemma norm_optAdvantage_sub_advantage_le [Nonempty A] (π : S → PMF A) :
    ‖fun sa : S × A ↦
        optAdvantage P r hγ₀ hγ₁ sa.1 sa.2 - advantage P r hγ₀ hγ₁ π sa.1 sa.2‖ ≤
      ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun sa ↦ by
    rw [Real.norm_eq_abs]
    exact abs_optAdvantage_sub_advantage_le π sa.1 sa.2

/-- If `0 < ρMin ≤ ρ(s)` for every state `s`, then `‖V^* - V^π‖_∞ ≤ (V^*(ρ) - V^π(ρ)) / ρMin`. -/
lemma norm_optStateVal_sub_stateVal_le_div [Nonempty A] (ρ : PMF S) {ρMin : ℝ}
    (hρPos : 0 < ρMin) (hρ : ∀ s, ρMin ≤ (ρ s).toReal) (π : S → PMF A) :
    ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ ≤
      (weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ) /
        ρMin := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (weightedVal_opt_sub_stateVal_nonneg ρ π)
    hρPos.le)).mpr fun s ↦ ?_
  have hdiff_nn : 0 ≤ optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s :=
    sub_nonneg.mpr (stateVal_le_optStateVal π s)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hdiff_nn, le_div_iff₀ hρPos]
  calc
    (optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s) * ρMin
      ≤ (optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s) * (ρ s).toReal :=
          mul_le_mul_of_nonneg_left (hρ s) hdiff_nn
    _ = (ρ s).toReal * (optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s) := mul_comm _ _
    _ ≤ ∑ s' : S, (ρ s').toReal * (optStateVal P r hγ₀ hγ₁ s' - stateVal P r hγ₀ hγ₁ π s') :=
          Finset.single_le_sum (fun s' _ ↦
            mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (stateVal_le_optStateVal π s')))
            (Finset.mem_univ s)
    _ = weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ := by
          simp only [weightedVal_def, mul_sub, Finset.sum_sub_distrib]

/-- Performance difference identity (Kakade–Langford 2002):
`V^{π₁}(ρ) - V^{π₂}(ρ) = (1 - γ)⁻¹ ∑ s, d^{π₁}_ρ(s) ∑ a, π₁(a | s) A^{π₂}(s, a)`. -/
lemma weightedVal_sub_weightedVal_eq_visitation (ρ : PMF S) (π₁ π₂ : S → PMF A) :
    weightedVal (stateVal P r hγ₀ hγ₁ π₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π₂) ρ =
      (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π₁ s *
        ∑ a : A, (π₁ s a).toReal * advantage P r hγ₀ hγ₁ π₂ s a := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  set ρ₁ := ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π₁
  set ν₁ := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π₁
  have hrew : ∑ s : S, ∑ a : A, ν₁ (s, a) * expectedReward P r s a =
      weightedVal (stateVal P r hγ₀ hγ₁ π₁) ρ :=
    ProbabilityTheory.sum_policyOccupancyFlow_mul_reward P (expectedReward P r) hγ₀ hγ₁
      (fun s' ↦ (ρ s').toReal) π₁
  have hflow_sum : ∑ s : S, ∑ a : A, ν₁ (s, a) *
      (stateVal P r hγ₀ hγ₁ π₂ s -
        γ * ∑ s' : S, (P s a s').toReal * stateVal P r hγ₀ hγ₁ π₂ s') =
      weightedVal (stateVal P r hγ₀ hγ₁ π₂) ρ := by
    have hsplit : ∀ s a, ν₁ (s, a) *
        (stateVal P r hγ₀ hγ₁ π₂ s -
          γ * ∑ s' : S, (P s a s').toReal * stateVal P r hγ₀ hγ₁ π₂ s') =
        ν₁ (s, a) * stateVal P r hγ₀ hγ₁ π₂ s -
          ∑ s' : S, γ * (ν₁ (s, a) * (P s a s').toReal) * stateVal P r hγ₀ hγ₁ π₂ s' :=
      fun s a ↦ by
        rw [mul_sub, ← mul_assoc, Finset.mul_sum]
        exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ s : S, ∑ a : A, ν₁ (s, a) * stateVal P r hγ₀ hγ₁ π₂ s =
        ∑ s' : S, ρ₁ s' * stateVal P r hγ₀ hγ₁ π₂ s' := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [ν₁, ProbabilityTheory.policyOccupancyFlow_apply, mul_assoc]
      have ha : ∑ a : A, (π₁ s a).toReal * stateVal P r hγ₀ hγ₁ π₂ s =
          stateVal P r hγ₀ hγ₁ π₂ s := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [← Finset.mul_sum, ha]
    have h2 : ∑ s : S, ∑ a : A, ∑ s' : S,
          γ * (ν₁ (s, a) * (P s a s').toReal) * stateVal P r hγ₀ hγ₁ π₂ s' =
        ∑ s' : S, (γ * ∑ s : S, ∑ a : A, ρ₁ s * (π₁ s a).toReal * (P s a s').toReal) *
          stateVal P r hγ₀ hγ₁ π₂ s' := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [ν₁, ProbabilityTheory.policyOccupancyFlow_apply]; ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [← sub_mul, ProbabilityTheory.stateOccupancy_flow_eq P hγ₀ hγ₁ (fun x ↦ (ρ x).toReal) π₁ s']
  calc
    weightedVal (stateVal P r hγ₀ hγ₁ π₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π₂) ρ
      = (∑ s : S, ∑ a : A, ν₁ (s, a) * expectedReward P r s a) -
          (∑ s : S, ∑ a : A, ν₁ (s, a) * (stateVal P r hγ₀ hγ₁ π₂ s -
            γ * ∑ s' : S, (P s a s').toReal * stateVal P r hγ₀ hγ₁ π₂ s')) := by
          rw [hrew, hflow_sum]
    _ = ∑ s : S, ∑ a : A, ν₁ (s, a) * advantage P r hγ₀ hγ₁ π₂ s a := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [advantage_apply, actionVal_def, ProbabilityTheory.bellmanActionVal_def]
          ring
    _ = ∑ s : S, ρ₁ s * ∑ a : A, (π₁ s a).toReal * advantage P r hγ₀ hγ₁ π₂ s a := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [ν₁, ProbabilityTheory.policyOccupancyFlow_apply]; ring
    _ = (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π₁ s *
          ∑ a : A, (π₁ s a).toReal * advantage P r hγ₀ hγ₁ π₂ s a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [stateVisitation_apply, ρ₁]
          field_simp [h1γ]

/-- Existence of a deterministic optimal policy `πStar : S → PMF A` realizing `V^*`. -/
lemma exists_isOptimalPolicy [Nonempty A] :
    ∃ πStar : S → PMF A, IsOptimalPolicy P r hγ₀ hγ₁ πStar := by
  obtain ⟨d, hd⟩ := ProbabilityTheory.exists_policyValue_eq_optValue P (expectedReward P r) hγ₀ hγ₁
  refine ⟨fun s ↦ PMF.pure (d s), ?_⟩
  rw [isOptimalPolicy_iff, stateVal_def, optStateVal_def,
    ProbabilityTheory.randPolicyValue_pure, hd]

/-- Policy optimality characterization: `π` is optimal iff it puts zero mass on actions
outside `optActions`. -/
lemma isOptimalPolicy_iff_support_subset_optActions [Nonempty A] {π : S → PMF A} :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔
      ∀ s a, a ∉ optActions P r hγ₀ hγ₁ s → (π s a).toReal = 0 := by
  classical
  constructor
  · intro hopt s a ha
    have hneg : 0 < - optAdvantage P r hγ₀ hγ₁ s a :=
      neg_pos.mpr (optAdvantage_lt_zero_of_not_mem ha)
    obtain ⟨πStar, hStar⟩ := exists_isOptimalPolicy (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁)
    have hpd := weightedVal_sub_weightedVal_eq_visitation
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) (PMF.pure s) π πStar
    have hopt_eq : stateVal P r hγ₀ hγ₁ π = optStateVal P r hγ₀ hγ₁ :=
      isOptimalPolicy_iff.mp hopt
    have hStar_eq : stateVal P r hγ₀ hγ₁ πStar = optStateVal P r hγ₀ hγ₁ :=
      isOptimalPolicy_iff.mp hStar
    have hzero : weightedVal (stateVal P r hγ₀ hγ₁ π) (PMF.pure s) -
        weightedVal (stateVal P r hγ₀ hγ₁ πStar) (PMF.pure s) = 0 := by
      simp [hopt_eq, hStar_eq]
    have hadv_eq : ∀ s' a', advantage P r hγ₀ hγ₁ πStar s' a' = optAdvantage P r hγ₀ hγ₁ s' a' :=
      fun s' a' ↦ by
        rw [advantage_apply, actionVal_def, hStar_eq, ← optActionVal_def, ← optAdvantage_apply]
    have hsum0 : ∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) π s' *
        ∑ a' : A, (π s' a').toReal * (- optAdvantage P r hγ₀ hγ₁ s' a') = 0 := by
      have hinv : (1 - γ)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hγ₁).ne'
      have hmul : (1 - γ)⁻¹ * ∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) π s' *
          ∑ a' : A, (π s' a').toReal * optAdvantage P r hγ₀ hγ₁ s' a' = 0 := by
        have h := hpd.symm.trans hzero
        simp_rw [hadv_eq] at h
        exact h
      have hneg_sum : - ∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) π s' *
          ∑ a' : A, (π s' a').toReal * optAdvantage P r hγ₀ hγ₁ s' a' = 0 :=
        neg_eq_zero.mpr ((mul_eq_zero.mp hmul).resolve_left hinv)
      calc
        ∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) π s' *
            ∑ a' : A, (π s' a').toReal * (- optAdvantage P r hγ₀ hγ₁ s' a')
          = - ∑ s' : S, stateVisitation P hγ₀ hγ₁ (PMF.pure s) π s' *
              ∑ a' : A, (π s' a').toReal * optAdvantage P r hγ₀ hγ₁ s' a' := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [← mul_neg, ← Finset.sum_neg_distrib]
              congr 1
              exact Finset.sum_congr rfl fun a' _ ↦ by ring
        _ = 0 := hneg_sum
    have hterms : ∀ s' ∈ (Finset.univ : Finset S),
        0 ≤ stateVisitation P hγ₀ hγ₁ (PMF.pure s) π s' *
          ∑ a' : A, (π s' a').toReal * (- optAdvantage P r hγ₀ hγ₁ s' a') := fun s' _ ↦
      mul_nonneg (stateVisitation_nonneg _ _ _)
        (Finset.sum_nonneg fun a' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (neg_nonneg.mpr (optAdvantage_nonpos s' a')))
    have hs_eq := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum0 s (Finset.mem_univ s)
    have hvis_pos : 0 < stateVisitation P hγ₀ hγ₁ (PMF.pure s) π s := by
      have hge := stateVisitation_ge (P := P) (hγ₀ := hγ₀) (hγ₁ := hγ₁) (PMF.pure s) π s
      have hpure : ((PMF.pure s : PMF S) s).toReal = 1 := by simp [PMF.pure_apply]
      rw [hpure, mul_one] at hge
      exact lt_of_lt_of_le (sub_pos.mpr hγ₁) hge
    have ha_sum : ∑ a' : A, (π s a').toReal * (- optAdvantage P r hγ₀ hγ₁ s a') = 0 :=
      (mul_eq_zero.mp hs_eq).resolve_left hvis_pos.ne'
    have ha_terms : ∀ a' ∈ (Finset.univ : Finset A),
        0 ≤ (π s a').toReal * (- optAdvantage P r hγ₀ hγ₁ s a') := fun a' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (neg_nonneg.mpr (optAdvantage_nonpos s a'))
    have ha_eq := (Finset.sum_eq_zero_iff_of_nonneg ha_terms).mp ha_sum a (Finset.mem_univ a)
    exact (mul_eq_zero.mp ha_eq).resolve_right hneg.ne'
  · intro hsupp
    rw [isOptimalPolicy_iff, stateVal_def, optStateVal_def]
    symm
    apply ProbabilityTheory.randPolicyValue_unique
    ext s
    rw [ProbabilityTheory.randPolicyBellmanOp_apply]
    have hsum_split : ∑ a : A, (π s a).toReal *
        ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
          (ProbabilityTheory.optValue P (expectedReward P r) hγ₀ hγ₁) s a =
        ∑ a ∈ optActions P r hγ₀ hγ₁ s, (π s a).toReal * optStateVal P r hγ₀ hγ₁ s := by
      rw [← Finset.sum_subset (Finset.subset_univ (optActions P r hγ₀ hγ₁ s))]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [mem_optActions_iff] at ha
        rw [← optStateVal_def, ← optActionVal_def, ha]
      · intro a _ ha
        rw [hsupp s a ha, zero_mul]
    have hprob_opt : ∑ a ∈ optActions P r hγ₀ hγ₁ s, (π s a).toReal = 1 := by
      have h1 := one_sub_nonOptProb_eq P r hγ₀ hγ₁ π s
      have hb0 : nonOptProb P r hγ₀ hγ₁ π s = 0 := by
        rw [nonOptProb_eq_sum_sdiff]
        exact Finset.sum_eq_zero fun a ha ↦ hsupp s a (Finset.mem_sdiff.mp ha).2
      linarith
    rw [hsum_split, ← Finset.sum_mul, hprob_opt, one_mul, optStateVal_def]

lemma isOptimalPolicy_iff_nonOptProb_eq_zero [Nonempty A] {π : S → PMF A} :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔ ∀ s, nonOptProb P r hγ₀ hγ₁ π s = 0 := by
  classical
  rw [isOptimalPolicy_iff_support_subset_optActions]
  constructor
  · intro h s
    rw [nonOptProb_eq_sum_sdiff]
    exact Finset.sum_eq_zero fun a ha ↦ h s a (Finset.mem_sdiff.mp ha).2
  · intro h s a ha
    have hs := h s
    rw [nonOptProb_eq_sum_sdiff] at hs
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs a
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)

lemma isOptimalPolicy_iff_weightedVal [Nonempty A] {μ : PMF S}
    (hμ : ∀ s, 0 < (μ s).toReal) {π : S → PMF A} :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔
      weightedVal (stateVal P r hγ₀ hγ₁ π) μ = weightedVal (optStateVal P r hγ₀ hγ₁) μ := by
  rw [isOptimalPolicy_iff]
  constructor
  · intro h; rw [h]
  · intro h
    have hdiff : ∑ s : S, (μ s).toReal *
        (optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← weightedVal_def, h, sub_self]
    have hnn : ∀ s ∈ (Finset.univ : Finset S),
        0 ≤ (μ s).toReal * (optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ π s) :=
      fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (stateVal_le_optStateVal π s))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff
    ext s
    have hzero := (mul_eq_zero.mp (hall s (Finset.mem_univ s))).resolve_left (hμ s).ne'
    linarith

/-- Specialization of the performance difference lemma to `V^*(ρ) - V^π(ρ)` in terms of `-A^*`. -/
lemma weightedVal_opt_sub_stateVal_eq_visitation_neg_optAdvantage [Nonempty A]
    (ρ : PMF S) (π : S → PMF A) :
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ =
      (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
        ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) := by
  obtain ⟨πStar, hStar⟩ := exists_isOptimalPolicy (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁)
  have hpd := weightedVal_sub_weightedVal_eq_visitation
    (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) ρ π πStar
  have hopt : stateVal P r hγ₀ hγ₁ πStar = optStateVal P r hγ₀ hγ₁ := isOptimalPolicy_iff.mp hStar
  have hadv : ∀ s a, advantage P r hγ₀ hγ₁ πStar s a = optAdvantage P r hγ₀ hγ₁ s a :=
    fun s a ↦ by rw [advantage_apply, actionVal_def, hopt, ← optActionVal_def, ← optAdvantage_apply]
  calc
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ
      = - (weightedVal (stateVal P r hγ₀ hγ₁ π) ρ -
            weightedVal (stateVal P r hγ₀ hγ₁ πStar) ρ) := by
          rw [hopt]; ring
    _ = - ((1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
          ∑ a : A, (π s a).toReal * optAdvantage P r hγ₀ hγ₁ s a) := by
          simp_rw [hpd, hadv]
    _ = (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
          ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) := by
          rw [← mul_neg]; congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← mul_neg, ← Finset.sum_neg_distrib]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Under bounded stage rewards `r ∈ [0, 1]`, the value suboptimality satisfies
`V^*(ρ) - V^π(ρ) ≤ (1 - γ)⁻² * 𝔼_{s ~ d^π_ρ}[b^π_s]` (Khodadadian et al. 2021). -/
lemma weightedVal_opt_sub_le_visitation_nonOptProb [Nonempty A]
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) (ρ : PMF S) (π : S → PMF A) :
    weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ ≤
      ((1 - γ) ^ 2)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
        nonOptProb P r hγ₀ hγ₁ π s := by
  classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [weightedVal_opt_sub_stateVal_eq_visitation_neg_optAdvantage]
  have hpt : ∀ s, ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) ≤
      (1 - γ)⁻¹ * nonOptProb P r hγ₀ hγ₁ π s := fun s ↦ by
    have hsplit : ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) =
        ∑ a ∈ Finset.univ \ optActions P r hγ₀ hγ₁ s,
          (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) := by
      rw [← Finset.sum_subset Finset.sdiff_subset]
      intro a _ ha
      rw [Finset.mem_sdiff, not_and, not_not] at ha
      have hmem := ha (Finset.mem_univ a)
      rw [mem_optActions_iff_optAdvantage] at hmem
      rw [hmem, neg_zero, mul_zero]
    rw [hsplit, nonOptProb_eq_sum_sdiff, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hbd : - optAdvantage P r hγ₀ hγ₁ s a ≤ 1 / (1 - γ) := by
      have hmem := optAdvantage_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr s a
      linarith [hmem.1]
    rw [one_div] at hbd
    rw [mul_comm (1 - γ)⁻¹ (π s a).toReal]
    exact mul_le_mul_of_nonneg_left hbd ENNReal.toReal_nonneg
  calc
    (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
        ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a)
      ≤ (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
          ((1 - γ)⁻¹ * nonOptProb P r hγ₀ hγ₁ π s) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hpt s) (stateVisitation_nonneg ρ π s))
            (inv_nonneg.mpr h1γ.le)
    _ = ((1 - γ) ^ 2)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
          nonOptProb P r hγ₀ hγ₁ π s := by
          have hpull : ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
              ((1 - γ)⁻¹ * nonOptProb P r hγ₀ hγ₁ π s) =
              (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
                nonOptProb P r hγ₀ hγ₁ π s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          rw [hpull, ← mul_assoc, ← mul_inv, ← sq]

/-- When `S̃` is nonempty, the weighted non-optimal action probability satisfies
`𝔼_{s ~ ρ}[b^π_s] ≤ (V^*(ρ) - V^π(ρ)) / Δ`. -/
lemma sum_mul_nonOptProb_le_weightedVal_opt_sub_div [Nonempty A]
    (hS : (suboptStates P r hγ₀ hγ₁).Nonempty) (ρ : PMF S) (π : S → PMF A) :
    ∑ s : S, (ρ s).toReal * nonOptProb P r hγ₀ hγ₁ π s ≤
      (weightedVal (optStateVal P r hγ₀ hγ₁) ρ - weightedVal (stateVal P r hγ₀ hγ₁ π) ρ) /
        optAdvantageGap P r hγ₀ hγ₁ := by
  classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hΔ : 0 < optAdvantageGap P r hγ₀ hγ₁ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
  rw [le_div_iff₀ hΔ, weightedVal_opt_sub_stateVal_eq_visitation_neg_optAdvantage]
  have hpt : ∀ s, optAdvantageGap P r hγ₀ hγ₁ * nonOptProb P r hγ₀ hγ₁ π s ≤
      ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) := fun s ↦ by
    rw [nonOptProb_eq_sum_sdiff, Finset.mul_sum]
    calc
      ∑ a ∈ Finset.univ \ optActions P r hγ₀ hγ₁ s,
          optAdvantageGap P r hγ₀ hγ₁ * (π s a).toReal
        ≤ ∑ a ∈ Finset.univ \ optActions P r hγ₀ hγ₁ s,
            (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have ha_not : a ∉ optActions P r hγ₀ hγ₁ s := (Finset.mem_sdiff.mp ha).2
            have hneg : optAdvantage P r hγ₀ hγ₁ s a < 0 :=
              optAdvantage_lt_zero_of_not_mem ha_not
            have hle : optAdvantageGap P r hγ₀ hγ₁ ≤ - optAdvantage P r hγ₀ hγ₁ s a := by
              have h := optAdvantageGap_le ha_not
              rwa [abs_of_neg hneg] at h
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
      _ ≤ ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg (neg_nonneg.mpr (optAdvantage_nonpos s a))
  calc
    (∑ s : S, (ρ s).toReal * nonOptProb P r hγ₀ hγ₁ π s) * optAdvantageGap P r hγ₀ hγ₁
      = ∑ s : S, (ρ s).toReal * (optAdvantageGap P r hγ₀ hγ₁ * nonOptProb P r hγ₀ hγ₁ π s) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ ∑ s : S, ((1 - γ)⁻¹ * stateVisitation P hγ₀ hγ₁ ρ π s) *
          ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hρ_le : (ρ s).toReal ≤ (1 - γ)⁻¹ * stateVisitation P hγ₀ hγ₁ ρ π s := by
            have hge := stateVisitation_ge (P := P) (hγ₀ := hγ₀) (hγ₁ := hγ₁) ρ π s
            have h1 := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr h1γ.le)
            rwa [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul] at h1
          exact mul_le_mul hρ_le (hpt s)
            (mul_nonneg hΔ.le (nonOptProb_nonneg P r hγ₀ hγ₁ π s))
            (mul_nonneg (inv_nonneg.mpr h1γ.le) (stateVisitation_nonneg ρ π s))
    _ = (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ ρ π s *
          ∑ a : A, (π s a).toReal * (- optAdvantage P r hγ₀ hγ₁ s a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring

end PreliminaryLemmas

end Papers.arxiv_2311_01104

end
end
