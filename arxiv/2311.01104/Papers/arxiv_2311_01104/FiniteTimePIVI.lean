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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2311_01104.SimplexUpdate

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dimension-Free Finite-Iteration Convergence of Policy Iteration and Value Iteration

Dimension-free finite-iteration optimality bounds for policy iteration (PI) and value iteration
(VI) in terms of the optimal advantage gap `Δ` from Section 4.2 of `arXiv:2311.01104v6`, proved
under standard Lean axioms on canonical `ProbabilityTheory` MDP carriers.

## Main declarations

- `Papers.arxiv_2311_01104.greedyActions_subset_optActions_of_norm_le`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_of_greedy_of_norm_le`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_pure_of_isGreedyPolicy_of_norm_le`: greedy policies
  extracted from any vector `V` within `Δ / (3 γ)` of `V^*` are globally optimal.
- `Papers.arxiv_2311_01104.IsPolicyIterationStep`,
  `Papers.arxiv_2311_01104.IsPolicyIterationSeq`,
  `Papers.arxiv_2311_01104.greedyPolicyIterationSeq`,
  `Papers.arxiv_2311_01104.piFiniteTimeBound`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_of_isPolicyIterationSeq`: randomized and
  deterministic policy iteration, supremum-norm contraction, and finite-iteration convergence.
- `Papers.arxiv_2311_01104.valueIterationSeq`,
  `Papers.arxiv_2311_01104.viFiniteTimeBound`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_of_valueIterationSeq`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_pure_of_valueIterationSeq`: value iteration and
  finite-iteration optimality of extracted greedy policies.

## Source correspondence

Corresponds to `4.FiniteTime.tex` lines 259–340 (Section 4.2:
Lemma `\ref{lemma: A^k_s = A^*_s}`, Theorem `\ref{theorem: upper bound of PI iteration}`,
`\eqref{termination condition of PI}`, and Theorem `\ref{theorem: upper bound of VI}`).

## Formalization Notes

None in Section 4.2.
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2311_01104

/-! ### Finite-Iteration Convergence of Policy Iteration and Value Iteration -/

section FiniteIterationPIAndVI

variable {S A : Type*} [Fintype S] [Fintype A]
variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

omit [Fintype A] in
/-- State-action Bellman evaluation with three-argument stage rewards equals
`∑ s', P(s' | s, a) * (r(s, a, s') + γ * V(s'))`. -/
lemma bellmanActionVal_expectedReward_eq (P : S → A → PMF S) (r : S → A → S → ℝ)
    (γ : ℝ) (V : S → ℝ) (s : S) (a : A) :
    ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s a =
      ∑ s' : S, (P s a s').toReal * (r s a s' + γ * V s') := by
  rw [ProbabilityTheory.bellmanActionVal_def, expectedReward_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Pointwise perturbation bound `|Q^*(s, a) - Q^V(s, a)| ≤ γ * ‖V^* - V‖` for an arbitrary
state-value vector `V : S → ℝ`. -/
lemma abs_optActionVal_sub_bellmanActionVal_le [Nonempty A] (V : S → ℝ) (s : S) (a : A) :
    |optActionVal P r hγ₀ hγ₁ s a -
        ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s a| ≤
      γ * ‖optStateVal P r hγ₀ hγ₁ - V‖ := by
  rw [optActionVal_def, ProbabilityTheory.bellmanActionVal_def,
    ProbabilityTheory.bellmanActionVal_def]
  have hdiff :
      (expectedReward P r s a + γ * ∑ s' : S, (P s a s').toReal * optStateVal P r hγ₀ hγ₁ s') -
        (expectedReward P r s a + γ * ∑ s' : S, (P s a s').toReal * V s') =
        γ * ∑ s' : S, (P s a s').toReal * (optStateVal P r hγ₀ hγ₁ s' - V s') := by
    have hcongr : ∑ s' : S, (P s a s').toReal * (optStateVal P r hγ₀ hγ₁ s' - V s') =
        ∑ s' : S, ((P s a s').toReal * optStateVal P r hγ₀ hγ₁ s' -
          (P s a s').toReal * V s') := Finset.sum_congr rfl fun s' _ ↦ mul_sub _ _ _
    rw [hcongr, Finset.sum_sub_distrib]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ s' : S, (P s a s').toReal * (optStateVal P r hγ₀ hγ₁ s' - V s')|
      ≤ ∑ s' : S, |(P s a s').toReal * (optStateVal P r hγ₀ hγ₁ s' - V s')| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, (P s a s').toReal * ‖optStateVal P r hγ₀ hγ₁ - V‖ := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hn := norm_le_pi_norm (optStateVal P r hγ₀ hγ₁ - V) s'
          rwa [Pi.sub_apply, Real.norm_eq_abs] at hn
    _ = ‖optStateVal P r hγ₀ hγ₁ - V‖ := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- If `γ * ‖V^* - V‖ ≤ Δ / 3`, then every action maximizing `Q^V(s, ·)` at state `s` belongs to
the globally optimal action set `optActions`. -/
theorem greedyActions_subset_optActions_of_norm_le [Nonempty A]
    {V : S → ℝ} (hV : γ * ‖optStateVal P r hγ₀ hγ₁ - V‖ ≤ optAdvantageGap P r hγ₀ hγ₁ / 3)
    (s : S) (a : A)
    (ha : ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s a =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s b)) :
    a ∈ optActions P r hγ₀ hγ₁ s := by
  by_contra ha_not
  have hs : s ∈ suboptStates P r hγ₀ hγ₁ :=
    mem_suboptStates_iff.mpr fun huniv ↦ ha_not (huniv ▸ Finset.mem_univ a)
  have hΔ_pos : 0 < optAdvantageGap P r hγ₀ hγ₁ := optAdvantageGap_pos P r hγ₀ hγ₁ ⟨s, hs⟩
  obtain ⟨aStar, haStar⟩ := optActions_nonempty P r hγ₀ hγ₁ s
  have hQStar_eq : optActionVal P r hγ₀ hγ₁ s aStar = optStateVal P r hγ₀ hγ₁ s :=
    mem_optActions_iff.mp haStar
  have hgap_a : optAdvantageGap P r hγ₀ hγ₁ ≤
      optActionVal P r hγ₀ hγ₁ s aStar - optActionVal P r hγ₀ hγ₁ s a := by
    have hle := optAdvantageGap_le ha_not
    rw [abs_of_neg (optAdvantage_lt_zero_of_not_mem ha_not), optAdvantage_apply, ← hQStar_eq] at hle
    linarith
  have hpert_star := abs_optActionVal_sub_bellmanActionVal_le
    (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) V s aStar
  have hpert_a := abs_optActionVal_sub_bellmanActionVal_le
    (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) V s a
  have hle_sup : ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s aStar ≤
      ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s a := by
    rw [ha]
    exact Finset.le_sup'
      (fun b ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s b)
      (Finset.mem_univ aStar)
  linarith [(abs_le.mp hpert_star).2, (abs_le.mp hpert_a).1]

/-- Under `γ * ‖V^* - V‖ ≤ Δ / 3`, any stationary randomized policy `π` placing zero mass outside
`argmax_a Q^V(s, a)` is globally optimal. -/
theorem isOptimalPolicy_of_greedy_of_norm_le [Nonempty A]
    {V : S → ℝ} (hV : γ * ‖optStateVal P r hγ₀ hγ₁ - V‖ ≤ optAdvantageGap P r hγ₀ hγ₁ / 3)
    {π : S → PMF A}
    (hπ : ∀ s a,
      ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s a ≠
        Finset.univ.sup' Finset.univ_nonempty
          (fun b ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s b) →
      (π s a).toReal = 0) :
    IsOptimalPolicy P r hγ₀ hγ₁ π := by
  rw [isOptimalPolicy_iff_support_subset_optActions]
  intro s a ha_not
  exact hπ s a fun hmax ↦ ha_not (greedyActions_subset_optActions_of_norm_le hV s a hmax)

/-- Under `γ * ‖V^* - V‖ ≤ Δ / 3`, any deterministic policy `d : S → A` greedy with respect to `V`
induces a globally optimal policy. -/
theorem isOptimalPolicy_pure_of_isGreedyPolicy_of_norm_le [Nonempty A]
    {V : S → ℝ} (hV : γ * ‖optStateVal P r hγ₀ hγ₁ - V‖ ≤ optAdvantageGap P r hγ₀ hγ₁ / 3)
    {d : S → A} (hd : ProbabilityTheory.IsGreedyPolicy P (expectedReward P r) γ V d) :
    IsOptimalPolicy P r hγ₀ hγ₁ (fun s ↦ PMF.pure (d s)) := by
  classical
  refine isOptimalPolicy_of_greedy_of_norm_le hV fun s a hne ↦ ?_
  have hd_eq : ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s (d s) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ V s b) := by
    have h := congr_fun (ProbabilityTheory.isGreedyPolicy_iff.mp hd) s
    simpa only [ProbabilityTheory.policyBellmanOp_apply,
      ProbabilityTheory.optBellmanOp_apply] using h
  have had : a ≠ d s := fun heq ↦ hne (heq ▸ hd_eq)
  simp [PMF.pure_apply, had]

/-- Predicate stating that `πNext` is a one-step policy-iteration improvement of `π`, placing all
probability mass on the `π`-optimal action set `policyOptActions` at every state. -/
def IsPolicyIterationStep [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π πNext : S → PMF A) : Prop :=
  ∀ s a, a ∉ policyOptActions P r hγ₀ hγ₁ π s → (πNext s a).toReal = 0

lemma isPolicyIterationStep_def [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π πNext : S → PMF A) :
    IsPolicyIterationStep P r hγ₀ hγ₁ π πNext =
      (∀ s a, a ∉ policyOptActions P r hγ₀ hγ₁ π s → (πNext s a).toReal = 0) := by rfl

@[simp, grind =]
lemma isPolicyIterationStep_iff [Nonempty A] {π πNext : S → PMF A} :
    IsPolicyIterationStep P r hγ₀ hγ₁ π πNext ↔
      ∀ s a, a ∉ policyOptActions P r hγ₀ hγ₁ π s → (πNext s a).toReal = 0 := by rfl

/-- A randomized policy `πNext` is a policy-iteration step from `π` if and only if its Bellman
operator agrees with the optimal Bellman operator at `V^π`. -/
lemma isPolicyIterationStep_iff_randPolicyBellmanOp_eq_optBellmanOp [Nonempty A]
    {π πNext : S → PMF A} :
    IsPolicyIterationStep P r hγ₀ hγ₁ π πNext ↔
      ProbabilityTheory.randPolicyBellmanOp P (expectedReward P r) γ πNext
          (stateVal P r hγ₀ hγ₁ π) =
        ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π) := by
  classical
  rw [isPolicyIterationStep_iff, funext_iff]
  constructor
  · intro h s
    rw [ProbabilityTheory.randPolicyBellmanOp_apply, ProbabilityTheory.optBellmanOp_apply]
    set M := Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
        (stateVal P r hγ₀ hγ₁ π) s a)
    have hsplit : ∑ a : A, (πNext s a).toReal *
          ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
            (stateVal P r hγ₀ hγ₁ π) s a =
        ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (πNext s a).toReal * M := by
      rw [← Finset.sum_subset (Finset.subset_univ (policyOptActions P r hγ₀ hγ₁ π s))]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_eq := mem_policyOptActions_iff_actionVal.mp ha
        simp only [actionVal_def] at ha_eq
        rw [ha_eq]
      · intro a _ ha; rw [h s a ha, zero_mul]
    have hmass : ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (πNext s a).toReal = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ h s a ha, PMF.sum_toReal_eq_one]
    rw [hsplit, ← Finset.sum_mul, hmass, one_mul]
  · intro h s a ha_not
    have hs := h s
    rw [ProbabilityTheory.randPolicyBellmanOp_apply, ProbabilityTheory.optBellmanOp_apply] at hs
    set M := Finset.univ.sup' Finset.univ_nonempty
      (fun b ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
        (stateVal P r hγ₀ hγ₁ π) s b)
    have hdiff0 : ∑ b : A, (πNext s b).toReal *
        (M - ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
          (stateVal P r hγ₀ hγ₁ π) s b) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hs, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one, one_mul, sub_self]
    have hnn : ∀ b ∈ (Finset.univ : Finset A),
        0 ≤ (πNext s b).toReal *
          (M - ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
            (stateVal P r hγ₀ hγ₁ π) s b) := fun b _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (Finset.le_sup'
        (fun c ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
          (stateVal P r hγ₀ hγ₁ π) s c) (Finset.mem_univ b)))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 a (Finset.mem_univ a)
    refine (mul_eq_zero.mp hterm).resolve_right fun hsub ↦ ha_not ?_
    rw [mem_policyOptActions_iff_actionVal]
    simp only [actionVal_def]
    linarith

/-- A deterministic policy `d : S → A` defines a policy-iteration step from `π` if and only if
`d` is greedy with respect to `V^π`. -/
lemma isPolicyIterationStep_pure_iff_isGreedyPolicy [Nonempty A] {π : S → PMF A} {d : S → A} :
    IsPolicyIterationStep P r hγ₀ hγ₁ π (fun s ↦ PMF.pure (d s)) ↔
      ProbabilityTheory.IsGreedyPolicy P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π) d := by
  rw [isPolicyIterationStep_iff_randPolicyBellmanOp_eq_optBellmanOp,
    ProbabilityTheory.randPolicyBellmanOp_pure, ProbabilityTheory.isGreedyPolicy_iff]

/-- Predicate characterizing a sequence `πSeq : ℕ → S → PMF A` generated by policy iteration. -/
def IsPolicyIterationSeq [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (πSeq : ℕ → S → PMF A) : Prop :=
  ∀ k, IsPolicyIterationStep P r hγ₀ hγ₁ (πSeq k) (πSeq (k + 1))

lemma isPolicyIterationSeq_def [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (πSeq : ℕ → S → PMF A) :
    IsPolicyIterationSeq P r hγ₀ hγ₁ πSeq =
      (∀ k, IsPolicyIterationStep P r hγ₀ hγ₁ (πSeq k) (πSeq (k + 1))) := by rfl

@[simp, grind =]
lemma isPolicyIterationSeq_iff [Nonempty A] {πSeq : ℕ → S → PMF A} :
    IsPolicyIterationSeq P r hγ₀ hγ₁ πSeq ↔
      ∀ k, IsPolicyIterationStep P r hγ₀ hγ₁ (πSeq k) (πSeq (k + 1)) := by rfl

/-- Canonical deterministic policy-iteration sequence obtained by iteratively selecting
`ProbabilityTheory.greedyPolicy` from `π₀`. -/
def greedyPolicyIterationSeq [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) : ℕ → S → PMF A
  | 0 => π₀
  | k + 1 => fun s ↦ PMF.pure (ProbabilityTheory.greedyPolicy P (expectedReward P r) γ
      (stateVal P r hγ₀ hγ₁ (greedyPolicyIterationSeq P r hγ₀ hγ₁ π₀ k)) s)

@[simp, grind =]
lemma greedyPolicyIterationSeq_zero [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) :
    greedyPolicyIterationSeq P r hγ₀ hγ₁ π₀ 0 = π₀ := by rfl

@[simp, grind =]
lemma greedyPolicyIterationSeq_succ [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) (k : ℕ) :
    greedyPolicyIterationSeq P r hγ₀ hγ₁ π₀ (k + 1) =
      fun s ↦ PMF.pure (ProbabilityTheory.greedyPolicy P (expectedReward P r) γ
        (stateVal P r hγ₀ hγ₁ (greedyPolicyIterationSeq P r hγ₀ hγ₁ π₀ k)) s) := by rfl

/-- The canonical greedy policy-iteration sequence satisfies `IsPolicyIterationSeq`. -/
lemma isPolicyIterationSeq_greedyPolicyIterationSeq [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₀ : S → PMF A) :
    IsPolicyIterationSeq P r hγ₀ hγ₁ (greedyPolicyIterationSeq P r hγ₀ hγ₁ π₀) := fun k ↦ by
  rw [greedyPolicyIterationSeq_succ, isPolicyIterationStep_pure_iff_isGreedyPolicy]
  exact ProbabilityTheory.isGreedyPolicy_greedyPolicy _ _ _ _

/-- One-step supremum-norm contraction of policy iteration:
`‖V^* - V^{πNext}‖ ≤ γ * ‖V^* - V^π‖`. -/
lemma policyIterationStep_norm_sub_le [Nonempty A]
    {π πNext : S → PMF A} (hstep : IsPolicyIterationStep P r hγ₀ hγ₁ π πNext) :
    ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ πNext‖ ≤
      γ * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ := by
  have heq := isPolicyIterationStep_iff_randPolicyBellmanOp_eq_optBellmanOp.mp hstep
  have hle_op : stateVal P r hγ₀ hγ₁ π ≤
      ProbabilityTheory.randPolicyBellmanOp P (expectedReward P r) γ πNext
        (stateVal P r hγ₀ hγ₁ π) := by
    rw [heq]
    calc
      stateVal P r hγ₀ hγ₁ π
        = ProbabilityTheory.randPolicyBellmanOp P (expectedReward P r) γ π
            (stateVal P r hγ₀ hγ₁ π) := by
            rw [stateVal_def, ProbabilityTheory.randPolicyBellmanOp_randPolicyValue]
      _ ≤ ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π) :=
            ProbabilityTheory.randPolicyBellmanOp_le_optBellmanOp _ _ _ _ _
  have hv_le : stateVal P r hγ₀ hγ₁ π ≤ stateVal P r hγ₀ hγ₁ πNext := by
    rw [stateVal_def, stateVal_def]
    exact ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp
      P (expectedReward P r) hγ₀ hγ₁ πNext (by simpa only [← stateVal_def] using hle_op)
  have hopt_le_next : ProbabilityTheory.optBellmanOp P (expectedReward P r) γ
        (stateVal P r hγ₀ hγ₁ π) ≤ stateVal P r hγ₀ hγ₁ πNext := by
    calc
      ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π)
        = ProbabilityTheory.randPolicyBellmanOp P (expectedReward P r) γ πNext
            (stateVal P r hγ₀ hγ₁ π) := heq.symm
      _ ≤ ProbabilityTheory.randPolicyBellmanOp P (expectedReward P r) γ πNext
            (stateVal P r hγ₀ hγ₁ πNext) :=
            ProbabilityTheory.randPolicyBellmanOp_mono P (expectedReward P r) hγ₀ πNext hv_le
      _ = stateVal P r hγ₀ hγ₁ πNext := by
            rw [stateVal_def, ProbabilityTheory.randPolicyBellmanOp_randPolicyValue]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (stateVal_le_optStateVal πNext s))]
  have hfixed := congr_fun (ProbabilityTheory.optBellmanOp_optValue
    P (expectedReward P r) hγ₀ hγ₁) s
  rw [← optStateVal_def] at hfixed
  have hn := norm_le_pi_norm
    (ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (optStateVal P r hγ₀ hγ₁) -
      ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π)) s
  rw [Pi.sub_apply, Real.norm_eq_abs] at hn
  have hcontr := ProbabilityTheory.norm_optBellmanOp_sub_le P (expectedReward P r) hγ₀
    (optStateVal P r hγ₀ hγ₁) (stateVal P r hγ₀ hγ₁ π)
  have hpt : optStateVal P r hγ₀ hγ₁ s - stateVal P r hγ₀ hγ₁ πNext s ≤
      ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (optStateVal P r hγ₀ hγ₁) s -
        ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π) s := by
    linarith [hopt_le_next s, hfixed]
  exact hpt.trans ((le_abs_self _).trans (hn.trans hcontr))

/-- Multi-step supremum-norm contraction of policy iteration:
`‖V^* - V^{π^k}‖ ≤ γ ^ k * ‖V^* - V^{π^0}‖`. -/
theorem policyIterationSeq_norm_sub_le [Nonempty A]
    {πSeq : ℕ → S → PMF A} (hPI : IsPolicyIterationSeq P r hγ₀ hγ₁ πSeq) (k : ℕ) :
    ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq k)‖ ≤
      γ ^ k * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq 0)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq (k + 1))‖
          ≤ γ * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq k)‖ :=
              policyIterationStep_norm_sub_le (hPI k)
        _ ≤ γ * (γ ^ k * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq 0)‖) :=
              mul_le_mul_of_nonneg_left ih hγ₀
        _ = γ ^ (k + 1) * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq 0)‖ := by
              rw [pow_succ', mul_assoc]

private lemma norm_optStateVal_sub_stateVal_le_one_div [Nonempty A]
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) (π : S → PMF A) :
    ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ ≤ 1 / (1 - γ) := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one (sub_pos.mpr hγ₁).le)).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (stateVal_le_optStateVal π s))]
  linarith [(optStateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr s).2,
    (stateVal_mem_Icc (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr π s).1]

private lemma isOptimalPolicy_of_not_suboptStates_nonempty [Nonempty A]
    (hS : ¬ (suboptStates P r hγ₀ hγ₁).Nonempty) (π : S → PMF A) :
    IsOptimalPolicy P r hγ₀ hγ₁ π := by
  rw [isOptimalPolicy_iff_support_subset_optActions]
  intro s a ha_not
  exfalso
  exact hS ⟨s, mem_suboptStates_iff.mpr fun huniv ↦ ha_not (huniv ▸ Finset.mem_univ a)⟩

private lemma pow_le_of_ceil_log_le {M : ℝ} (hγPos : 0 < γ) (hγ₁ : γ < 1)
    (hM : 0 < M) {k : ℕ} (hk : ⌈(1 / (1 - γ)) * Real.log M⌉₊ ≤ k) :
    γ ^ k ≤ 1 / M := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hk_real : (1 / (1 - γ)) * Real.log M ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hlog_M : Real.log M ≤ (k : ℝ) * (1 - γ) := by
    have h := mul_le_mul_of_nonneg_left hk_real h1γ.le
    rwa [← mul_assoc, mul_one_div_cancel h1γ.ne', one_mul, mul_comm] at h
  have hlog_γ : Real.log γ ≤ -(1 - γ) := by
    rw [Real.log_le_iff_le_exp hγPos]
    have hexp := Real.add_one_le_exp (γ - 1)
    rw [show γ - 1 = -(1 - γ) by ring] at hexp
    linarith
  have hlog_pow : Real.log (γ ^ k) ≤ Real.log (1 / M) := by
    rw [Real.log_pow, one_div, Real.log_inv]
    linarith [mul_le_mul_of_nonneg_left hlog_γ (Nat.cast_nonneg k)]
  exact (Real.log_le_log_iff (pow_pos hγPos k) (one_div_pos.mpr hM)).mp hlog_pow

/-- Dimension-free iteration bound `⌈(1 / (1 - γ)) * log (3 / ((1 - γ) * Δ))⌉₊` for policy
iteration. -/
def piFiniteTimeBound (γ Δ : ℝ) : ℕ :=
  ⌈(1 / (1 - γ)) * Real.log (3 / ((1 - γ) * Δ))⌉₊

lemma piFiniteTimeBound_def (γ Δ : ℝ) :
    piFiniteTimeBound γ Δ = ⌈(1 / (1 - γ)) * Real.log (3 / ((1 - γ) * Δ))⌉₊ := by rfl

/-- Under stage rewards `r ∈ [0, 1]`, any policy-iteration sequence outputs a globally optimal
policy at every iteration `k ≥ piFiniteTimeBound γ Δ`. -/
theorem isOptimalPolicy_of_isPolicyIterationSeq [Nonempty A]
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1)
    {πSeq : ℕ → S → PMF A} (hPI : IsPolicyIterationSeq P r hγ₀ hγ₁ πSeq)
    {k : ℕ} (hk : piFiniteTimeBound γ (optAdvantageGap P r hγ₀ hγ₁) ≤ k) :
    IsOptimalPolicy P r hγ₀ hγ₁ (πSeq k) := by
  by_cases hS : (suboptStates P r hγ₀ hγ₁).Nonempty
  · set Δ := optAdvantageGap P r hγ₀ hγ₁
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hΔ_pos : 0 < Δ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
    have hprod_pos : 0 < (1 - γ) * Δ := mul_pos h1γ hΔ_pos
    have hprod_le : (1 - γ) * Δ ≤ 1 := by
      calc
        (1 - γ) * Δ ≤ (1 - γ) * (1 / (1 - γ)) :=
            mul_le_mul_of_nonneg_left (optAdvantageGap_le_one_div hr hS) h1γ.le
        _ = 1 := mul_one_div_cancel h1γ.ne'
    have h3_le : 3 ≤ 3 / ((1 - γ) * Δ) := (le_div_iff₀ hprod_pos).mpr (by linarith)
    have hexp_lt : Real.exp 1 < 3 / ((1 - γ) * Δ) :=
      Real.exp_one_lt_d9.trans_le (by linarith)
    have hlog_gt_one : 1 < Real.log (3 / ((1 - γ) * Δ)) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
    have hinv_ge_one : 1 ≤ 1 / (1 - γ) := (le_div_iff₀ h1γ).mpr (by linarith)
    have hprod_gt_one : 1 < (1 / (1 - γ)) * Real.log (3 / ((1 - γ) * Δ)) := by nlinarith
    have hk_ge_two : 2 ≤ k := by
      have hceil : 1 < piFiniteTimeBound γ Δ :=
        Nat.lt_ceil.mpr (by exact_mod_cast hprod_gt_one)
      omega
    have hk_eq : (k - 1) + 1 = k := by omega
    have hstep : IsPolicyIterationStep P r hγ₀ hγ₁ (πSeq (k - 1)) (πSeq k) := by
      simpa only [hk_eq] using hPI (k - 1)
    have hnorm_prev :
        γ * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq (k - 1))‖ ≤ Δ / 3 := by
      rcases hγ₀.eq_or_lt with rfl | hγPos
      · simp only [zero_mul]; positivity
      · have hpow := pow_le_of_ceil_log_le hγPos hγ₁ (by positivity) hk
        have hpow_div : γ ^ k / (1 - γ) ≤ Δ / 3 := by
          rw [show 1 / (3 / ((1 - γ) * Δ)) = ((1 - γ) * Δ) / 3 by field_simp] at hpow
          rw [div_le_iff₀ h1γ]
          linarith
        have hp : γ * γ ^ (k - 1) = γ ^ k := by conv_rhs => rw [← hk_eq, pow_succ']
        calc
          γ * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq (k - 1))‖
            ≤ γ * (γ ^ (k - 1) *
                ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq 0)‖) :=
                mul_le_mul_of_nonneg_left (policyIterationSeq_norm_sub_le hPI (k - 1)) hγPos.le
          _ ≤ γ * (γ ^ (k - 1) * (1 / (1 - γ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (norm_optStateVal_sub_stateVal_le_one_div hr (πSeq 0))
                  (pow_nonneg hγPos.le _)) hγPos.le
          _ = γ ^ k / (1 - γ) := by rw [← mul_assoc, hp, mul_one_div]
          _ ≤ Δ / 3 := hpow_div
    refine isOptimalPolicy_of_greedy_of_norm_le hnorm_prev fun s a hne ↦ ?_
    refine hstep s a fun hmem ↦ hne ?_
    simpa only [actionVal_def] using mem_policyOptActions_iff_actionVal.mp hmem
  · exact isOptimalPolicy_of_not_suboptStates_nonempty hS (πSeq k)

/-- Value-iteration sequence `V^k = (T^*)^[k] V_0` generated by iterating the optimal Bellman
operator from `V₀`. -/
def valueIterationSeq [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    (γ : ℝ) (V₀ : S → ℝ) (k : ℕ) : S → ℝ :=
  (ProbabilityTheory.optBellmanOp P (expectedReward P r) γ)^[k] V₀

lemma valueIterationSeq_def [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    (γ : ℝ) (V₀ : S → ℝ) (k : ℕ) :
    valueIterationSeq P r γ V₀ k =
      (ProbabilityTheory.optBellmanOp P (expectedReward P r) γ)^[k] V₀ := by rfl

@[simp, grind =]
lemma valueIterationSeq_zero [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    (γ : ℝ) (V₀ : S → ℝ) :
    valueIterationSeq P r γ V₀ 0 = V₀ := by rfl

@[simp, grind =]
lemma valueIterationSeq_succ [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    (γ : ℝ) (V₀ : S → ℝ) (k : ℕ) :
    valueIterationSeq P r γ V₀ (k + 1) =
      ProbabilityTheory.optBellmanOp P (expectedReward P r) γ
        (valueIterationSeq P r γ V₀ k) :=
  Function.iterate_succ_apply' _ k V₀

/-- Supremum-norm contraction of value iteration: `‖V^* - V^k‖ ≤ γ ^ k * ‖V^* - V_0‖`. -/
theorem valueIterationSeq_norm_sub_le [Nonempty A]
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (V₀ : S → ℝ) (k : ℕ) :
    ‖optStateVal P r hγ₀ hγ₁ - valueIterationSeq P r γ V₀ k‖ ≤
      γ ^ k * ‖optStateVal P r hγ₀ hγ₁ - V₀‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hfixed : optStateVal P r hγ₀ hγ₁ =
          ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (optStateVal P r hγ₀ hγ₁) := by
        rw [optStateVal_def, ProbabilityTheory.optBellmanOp_optValue]
      calc
        ‖optStateVal P r hγ₀ hγ₁ - valueIterationSeq P r γ V₀ (k + 1)‖
          = ‖ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (optStateVal P r hγ₀ hγ₁) -
              ProbabilityTheory.optBellmanOp P (expectedReward P r) γ
                (valueIterationSeq P r γ V₀ k)‖ := by rw [← hfixed, valueIterationSeq_succ]
        _ ≤ γ * ‖optStateVal P r hγ₀ hγ₁ - valueIterationSeq P r γ V₀ k‖ :=
              ProbabilityTheory.norm_optBellmanOp_sub_le P (expectedReward P r) hγ₀ _ _
        _ ≤ γ * (γ ^ k * ‖optStateVal P r hγ₀ hγ₁ - V₀‖) := mul_le_mul_of_nonneg_left ih hγ₀
        _ = γ ^ (k + 1) * ‖optStateVal P r hγ₀ hγ₁ - V₀‖ := by rw [pow_succ', mul_assoc]

/-- Dimension-free iteration bound `⌈(1 / (1 - γ)) * log (3 * err₀ / Δ)⌉₊` for value iteration. -/
def viFiniteTimeBound (γ err₀ Δ : ℝ) : ℕ :=
  ⌈(1 / (1 - γ)) * Real.log (3 * err₀ / Δ)⌉₊

lemma viFiniteTimeBound_def (γ err₀ Δ : ℝ) :
    viFiniteTimeBound γ err₀ Δ = ⌈(1 / (1 - γ)) * Real.log (3 * err₀ / Δ)⌉₊ := by rfl

/-- For any initial vector `V₀ : S → ℝ` and any iteration `k ≥ viFiniteTimeBound γ ‖V^* - V₀‖ Δ`,
every stationary randomized policy supported on `argmax_a Q^{V^k}(s, a)` is globally optimal. -/
theorem isOptimalPolicy_of_valueIterationSeq [Nonempty A]
    (V₀ : S → ℝ) {k : ℕ}
    (hk : viFiniteTimeBound γ ‖optStateVal P r hγ₀ hγ₁ - V₀‖
        (optAdvantageGap P r hγ₀ hγ₁) ≤ k)
    {πk : S → PMF A}
    (hπk : ∀ s a,
      ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
          (valueIterationSeq P r γ V₀ k) s a ≠
        Finset.univ.sup' Finset.univ_nonempty
          (fun b ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
            (valueIterationSeq P r γ V₀ k) s b) →
      (πk s a).toReal = 0) :
    IsOptimalPolicy P r hγ₀ hγ₁ πk := by
  by_cases hS : (suboptStates P r hγ₀ hγ₁).Nonempty
  · set Δ := optAdvantageGap P r hγ₀ hγ₁
    set err₀ := ‖optStateVal P r hγ₀ hγ₁ - V₀‖
    have hΔ_pos : 0 < Δ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
    have hbound : γ * ‖optStateVal P r hγ₀ hγ₁ - valueIterationSeq P r γ V₀ k‖ ≤ Δ / 3 := by
      rcases hγ₀.eq_or_lt with rfl | hγPos
      · simp only [zero_mul]; positivity
      · by_cases hsmall : 3 * err₀ ≤ Δ
        · have hvk : ‖optStateVal P r hγ₀ hγ₁ - valueIterationSeq P r γ V₀ k‖ ≤ err₀ :=
            (valueIterationSeq_norm_sub_le hγPos.le hγ₁ V₀ k).trans
              (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hγPos.le hγ₁.le))
          have hγ_le : γ * ‖optStateVal P r hγ₀ hγ₁ - valueIterationSeq P r γ V₀ k‖ ≤ err₀ :=
            (mul_le_of_le_one_left (norm_nonneg _) hγ₁.le).trans hvk
          linarith
        · push Not at hsmall
          have herr_pos : 0 < err₀ := by linarith
          have hpow := pow_le_of_ceil_log_le hγPos hγ₁ (by positivity) hk
          rw [one_div_div] at hpow
          calc
            γ * ‖optStateVal P r hγ₀ hγ₁ - valueIterationSeq P r γ V₀ k‖
              ≤ ‖optStateVal P r hγ₀ hγ₁ - valueIterationSeq P r γ V₀ k‖ :=
                  mul_le_of_le_one_left (norm_nonneg _) hγ₁.le
            _ ≤ γ ^ k * err₀ := valueIterationSeq_norm_sub_le hγPos.le hγ₁ V₀ k
            _ ≤ (Δ / (3 * err₀)) * err₀ := mul_le_mul_of_nonneg_right hpow herr_pos.le
            _ = Δ / 3 := by field_simp [herr_pos.ne']
    exact isOptimalPolicy_of_greedy_of_norm_le hbound hπk
  · exact isOptimalPolicy_of_not_suboptStates_nonempty hS πk

/-- Deterministic specialization for value iteration: for `k ≥ viFiniteTimeBound γ ‖V^* - V₀‖ Δ`,
any deterministic policy `d` greedy with respect to `V^k` is globally optimal. -/
theorem isOptimalPolicy_pure_of_valueIterationSeq [Nonempty A]
    (V₀ : S → ℝ) {k : ℕ}
    (hk : viFiniteTimeBound γ ‖optStateVal P r hγ₀ hγ₁ - V₀‖
        (optAdvantageGap P r hγ₀ hγ₁) ≤ k)
    {d : S → A}
    (hd : ProbabilityTheory.IsGreedyPolicy P (expectedReward P r) γ
      (valueIterationSeq P r γ V₀ k) d) :
    IsOptimalPolicy P r hγ₀ hγ₁ (fun s ↦ PMF.pure (d s)) := by
  classical
  refine isOptimalPolicy_of_valueIterationSeq V₀ hk fun s a hne ↦ ?_
  have hd_eq : ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
        (valueIterationSeq P r γ V₀ k) s (d s) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b ↦ ProbabilityTheory.bellmanActionVal P (expectedReward P r) γ
          (valueIterationSeq P r γ V₀ k) s b) := by
    have h := congr_fun (ProbabilityTheory.isGreedyPolicy_iff.mp hd) s
    simpa only [ProbabilityTheory.policyBellmanOp_apply,
      ProbabilityTheory.optBellmanOp_apply] using h
  have had : a ≠ d s := fun heq ↦ hne (heq ▸ hd_eq)
  simp [PMF.pure_apply, had]

end FiniteIterationPIAndVI

end Papers.arxiv_2311_01104

end
end
