module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2311_00123.FiniteMemoryPOMDP

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Integral
import Papers.arxiv_2311_00123.FilterContraction

/-!
# Finite-Window Memory POMDP Suboptimality Bound

This module formalizes the exact belief-window POMDP policy evaluation, the Bellman optimality
principle on the exact belief-MDP, the filter stability sequence `L_t`,
the pointwise and initial-window-averaged finite-memory POMDP suboptimality bounds, and a
non-degenerate `Bool` witness from Section 3.3 of Kara and
Yüksel (`arXiv:2311.00123`).

## Main declarations

* `Papers.arxiv_2311_00123.liftWindowPolicy`, `Papers.arxiv_2311_00123.liftBeliefPolicy`:
  policy lifts to time-indexed belief-window policies.
* `Papers.arxiv_2311_00123.pomdpStepOp`, `Papers.arxiv_2311_00123.pomdpExpectation`,
  `Papers.arxiv_2311_00123.pomdpExpectation_succ_right`,
  `Papers.arxiv_2311_00123.pomdpPolicyValue`, `Papers.arxiv_2311_00123.pomdp_telescope_eq`:
  exact POMDP trajectory expectation and discounted policy value.
* `Papers.arxiv_2311_00123.beliefBellmanFun`, `Papers.arxiv_2311_00123.beliefBellmanOp`,
  `Papers.arxiv_2311_00123.pomdpOptValue`,
  `Papers.arxiv_2311_00123.pomdpOptValue_le_pomdpPolicyValue`,
  `Papers.arxiv_2311_00123.pomdpOptimalBeliefPolicy`,
  `Papers.arxiv_2311_00123.exists_stationary_optimal_policy`:
  exact belief-MDP Bellman fixed point and stationary greedy optimal policy.
* `Papers.arxiv_2311_00123.filterStabilityTermAt`,
  `Papers.arxiv_2311_00123.filterStabilityTerm`: pointwise and initial-window-averaged filter
  stability sequence `L_t`.
* `Papers.arxiv_2311_00123.finiteWindow_policy_suboptimality_pointwise`,
  `Papers.arxiv_2311_00123.finiteWindow_policy_suboptimality_expected`,
  `Papers.arxiv_2311_00123.finiteWindow_nonvacuity_bool`:
  pointwise and expected finite-memory POMDP suboptimality bounds and
  `Bool` non-vacuity witness.

## Source correspondence

* `NonMarkov_arxiv2.tex` (`arXiv:2311.00123`, Section 3.3,
  lines 694–719): `\label{definitionLFilterS}` (`filterStabilityTerm`) and
  `\label{thmFiniteMemory}` (`finiteWindow_policy_suboptimality_pointwise`,
  `finiteWindow_policy_suboptimality_expected`).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2311_00123

@[expose] public section

section LocalHelpers

private lemma abs_integral_le_mul_real_univ {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M * μ.real Set.univ := by
  simpa [Real.norm_eq_abs, mul_comm] using
    norm_integral_le_of_norm_le_const (C := M) (μ := μ) (f := f)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

private lemma abs_inf'_sub_inf'_le {U : Type*} [Fintype U] [Nonempty U] (f g : U → ℝ) {B : ℝ}
    (hB : ∀ u, |f u - g u| ≤ B) :
    |Finset.univ.inf' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty g| ≤ B := by
  rw [abs_le]; constructor
  · have : Finset.univ.inf' Finset.univ_nonempty g - B ≤
        Finset.univ.inf' Finset.univ_nonempty f := by
      rw [Finset.le_inf'_iff]; intro u _
      have := Finset.inf'_le g (Finset.mem_univ u); have := (abs_le.mp (hB u)).1; linarith
    linarith
  · have : Finset.univ.inf' Finset.univ_nonempty f - B ≤
        Finset.univ.inf' Finset.univ_nonempty g := by
      rw [Finset.le_inf'_iff]; intro u _
      have := Finset.inf'_le f (Finset.mem_univ u); have := (abs_le.mp (hB u)).2; linarith
    linarith

end LocalHelpers

section PolicyLifts

/-- Lift a stationary finite-window policy to a time-indexed belief-window policy. -/
def liftWindowPolicy {X Y U : Type*} [MeasurableSpace X] {N : ℕ}
    (γN : FiniteWindow Y U N → U) : BeliefWindowPolicy X Y U N := fun _ p ↦ γN p.2

@[simp, grind =]
lemma liftWindowPolicy_apply {X Y U : Type*} [MeasurableSpace X] {N : ℕ}
    (γN : FiniteWindow Y U N → U) (t : ℕ) (p : ProbabilityMeasure X × FiniteWindow Y U N) :
    liftWindowPolicy γN t p = γN p.2 := rfl

/-- Lift a stationary belief policy to a time-indexed belief-window policy. -/
def liftBeliefPolicy {X Y U : Type*} [MeasurableSpace X] {N : ℕ}
    (γ : ProbabilityMeasure X → U) : BeliefWindowPolicy X Y U N := fun _ p ↦ γ p.1

@[simp, grind =]
lemma liftBeliefPolicy_apply {X Y U : Type*} [MeasurableSpace X] {N : ℕ}
    (γ : ProbabilityMeasure X → U) (t : ℕ) (p : ProbabilityMeasure X × FiniteWindow Y U N) :
    liftBeliefPolicy γ t p = γ p.1 := rfl

private lemma summable_discounted_of_abs_le {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ B) : Summable (fun t : ℕ ↦ β ^ t * g t) := by
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ B * β ^ t)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left B) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm B]
  exact mul_le_mul_of_nonneg_left (hg t) (pow_nonneg hβ0 t)

end PolicyLifts

section ExactTraj

variable {X Y U : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y]
variable (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]

/-- One-step exact POMDP expectation operator at step `t` under belief-window policy `γhat`. -/
noncomputable def pomdpStepOp {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (t : ℕ)
    (f : ProbabilityMeasure X × FiniteWindow Y U N → ℝ)
    (p : ProbabilityMeasure X × FiniteWindow Y U N) : ℝ :=
  ∑ y : Y, pomdpObsProb T O p.1 (γhat t p) y *
    f (pomdpBayesUpdate T O p.1 (γhat t p) y, windowShift p.2 (γhat t p) y)

lemma pomdpStepOp_def {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (t : ℕ)
    (f : ProbabilityMeasure X × FiniteWindow Y U N → ℝ)
    (p : ProbabilityMeasure X × FiniteWindow Y U N) : pomdpStepOp T O γhat t f p =
      ∑ y : Y, pomdpObsProb T O p.1 (γhat t p) y *
        f (pomdpBayesUpdate T O p.1 (γhat t p) y, windowShift p.2 (γhat t p) y) := rfl

private lemma pomdpStepOp_mono {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (t : ℕ)
    {f g : ProbabilityMeasure X × FiniteWindow Y U N → ℝ} (hfg : ∀ p, f p ≤ g p) (p) :
    pomdpStepOp T O γhat t f p ≤ pomdpStepOp T O γhat t g p :=
  Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (hfg _) (pomdpObsProb_nonneg _ _ _ _ _)

private lemma pomdpStepOp_sub {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (t : ℕ) (f g) (p) :
    pomdpStepOp T O γhat t (fun q ↦ f q - g q) p =
      pomdpStepOp T O γhat t f p - pomdpStepOp T O γhat t g p := by
  simp only [pomdpStepOp_def, mul_sub, Finset.sum_sub_distrib]

private lemma pomdpStepOp_const_mul {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (t : ℕ) (a : ℝ)
    (f) (p) : pomdpStepOp T O γhat t (fun q ↦ a * f q) p = a * pomdpStepOp T O γhat t f p := by
  simp only [pomdpStepOp_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_pomdpStepOp_le {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (t : ℕ)
    {f : ProbabilityMeasure X × FiniteWindow Y U N → ℝ} {B : ℝ} (hf : ∀ p, |f p| ≤ B) (p) :
    |pomdpStepOp T O γhat t f p| ≤ B := by
  rw [pomdpStepOp_def]
  calc _ ≤ ∑ y : Y, pomdpObsProb T O p.1 (γhat t p) y * B :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
          rw [abs_mul, abs_of_nonneg (pomdpObsProb_nonneg _ _ _ _ _)]
          exact mul_le_mul_of_nonneg_left (hf _) (pomdpObsProb_nonneg _ _ _ _ _))
    _ = B := by rw [← Finset.sum_mul, sum_pomdpObsProb, one_mul]

/-- `t`-step exact POMDP expectation under time-indexed policy `γhat`. -/
noncomputable def pomdpExpectation {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) :
    ℕ → (ProbabilityMeasure X × FiniteWindow Y U N → ℝ) →
      ProbabilityMeasure X × FiniteWindow Y U N → ℝ
  | 0, f, p => f p
  | t + 1, f, p => pomdpStepOp T O γhat 0 (pomdpExpectation (fun k ↦ γhat (k + 1)) t f) p

@[simp, grind =]
lemma pomdpExpectation_zero {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (f) (p) :
    pomdpExpectation T O γhat 0 f p = f p := rfl

lemma pomdpExpectation_succ {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (t : ℕ) (f) (p) :
    pomdpExpectation T O γhat (t + 1) f p =
      pomdpStepOp T O γhat 0 (pomdpExpectation T O (fun k ↦ γhat (k + 1)) t f) p := rfl

/-- Right-step recursion: `pomdpExpectation (t + 1) f = pomdpExpectation t (pomdpStepOp t f)`. -/
theorem pomdpExpectation_succ_right {N : ℕ} :
    ∀ (t : ℕ) (γhat : BeliefWindowPolicy X Y U N) (f) (p),
      pomdpExpectation T O γhat (t + 1) f p =
        pomdpExpectation T O γhat t (pomdpStepOp T O γhat t f) p
  | 0, _, _, _ => rfl
  | t + 1, γhat, f, p => by
      rw [pomdpExpectation_succ, pomdpExpectation_succ]
      congr 1; ext q; exact pomdpExpectation_succ_right t (fun k ↦ γhat (k + 1)) f q

private lemma pomdpExpectation_mono {N : ℕ} :
    ∀ (t : ℕ) (γhat : BeliefWindowPolicy X Y U N)
      {f g : ProbabilityMeasure X × FiniteWindow Y U N → ℝ},
      (∀ p, f p ≤ g p) → ∀ p, pomdpExpectation T O γhat t f p ≤ pomdpExpectation T O γhat t g p
  | 0, _, _, _, hfg, p => hfg p
  | t + 1, γhat, _, _, hfg, p =>
      pomdpStepOp_mono T O γhat 0 (pomdpExpectation_mono t (fun k ↦ γhat (k + 1)) hfg) p

private lemma pomdpExpectation_nonneg {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (t : ℕ)
    {f : ProbabilityMeasure X × FiniteWindow Y U N → ℝ} (hf : ∀ p, 0 ≤ f p) (p) :
    0 ≤ pomdpExpectation T O γhat t f p := by
  induction t generalizing γhat p with
  | zero => exact hf p
  | succ t ih =>
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pomdpObsProb_nonneg _ _ _ _ _) (ih (fun k ↦ γhat (k + 1)) _)

private lemma pomdpExpectation_sub {N : ℕ} :
    ∀ (t : ℕ) (γhat : BeliefWindowPolicy X Y U N) (f g) (p),
      pomdpExpectation T O γhat t (fun q ↦ f q - g q) p =
        pomdpExpectation T O γhat t f p - pomdpExpectation T O γhat t g p
  | 0, _, _, _, _ => rfl
  | t + 1, γhat, f, g, p => by
      rw [pomdpExpectation_succ, pomdpExpectation_succ, pomdpExpectation_succ, ← pomdpStepOp_sub]
      congr 1; ext q; exact pomdpExpectation_sub t (fun k ↦ γhat (k + 1)) f g q

private lemma pomdpExpectation_const_mul {N : ℕ} :
    ∀ (t : ℕ) (γhat : BeliefWindowPolicy X Y U N) (a : ℝ) (f) (p),
      pomdpExpectation T O γhat t (fun q ↦ a * f q) p = a * pomdpExpectation T O γhat t f p
  | 0, _, _, _, _ => rfl
  | t + 1, γhat, a, f, p => by
      rw [pomdpExpectation_succ, pomdpExpectation_succ, ← pomdpStepOp_const_mul]
      congr 1; ext q; exact pomdpExpectation_const_mul t (fun k ↦ γhat (k + 1)) a f q

private lemma abs_pomdpExpectation_le {N : ℕ} :
    ∀ (t : ℕ) (γhat : BeliefWindowPolicy X Y U N)
      {f : ProbabilityMeasure X × FiniteWindow Y U N → ℝ} {B : ℝ},
      (∀ p, |f p| ≤ B) → ∀ p, |pomdpExpectation T O γhat t f p| ≤ B
  | 0, _, _, _, hf, p => hf p
  | t + 1, γhat, _, _, hf, p =>
      abs_pomdpStepOp_le T O γhat 0 (abs_pomdpExpectation_le t (fun k ↦ γhat (k + 1)) hf) p

/-- Total discounted exact POMDP value `J_β(z₀, γhat)` starting from belief-window pair `p₀`. -/
noncomputable def pomdpPolicyValue (c : X → U → ℝ) (β : ℝ) {N : ℕ}
    (γhat : BeliefWindowPolicy X Y U N) (p₀ : ProbabilityMeasure X × FiniteWindow Y U N) : ℝ :=
  ∑' t : ℕ, β ^ t * pomdpExpectation T O γhat t (fun p ↦ ∫ x, c x (γhat t p) ∂(p.1 : Measure X)) p₀

lemma pomdpPolicyValue_def (c : X → U → ℝ) (β : ℝ) {N : ℕ} (γhat : BeliefWindowPolicy X Y U N)
    (p₀ : ProbabilityMeasure X × FiniteWindow Y U N) : pomdpPolicyValue T O c β γhat p₀ =
      ∑' t : ℕ, β ^ t *
        pomdpExpectation T O γhat t (fun p ↦ ∫ x, c x (γhat t p) ∂(p.1 : Measure X)) p₀ := rfl

lemma summable_pomdpPolicyValue {c : X → U → ℝ} {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (p₀) :
    Summable (fun t : ℕ ↦ β ^ t *
      pomdpExpectation T O γhat t (fun p ↦ ∫ x, c x (γhat t p) ∂(p.1 : Measure X)) p₀) :=
  summable_discounted_of_abs_le hβ0 hβ1 fun t ↦
    abs_pomdpExpectation_le T O t γhat (fun p ↦ by
      simpa using abs_integral_le_mul_real_univ (μ := (p.1 : Measure X))
        (f := fun x ↦ c x (γhat t p)) (fun x ↦ hc_bound x _)) p₀

private lemma summable_pomdp_telescope {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ}
    (γhat : BeliefWindowPolicy X Y U N) {V : ProbabilityMeasure X × FiniteWindow Y U N → ℝ}
    (hV : ∀ p, |V p| ≤ B) (p₀) :
    Summable (fun t : ℕ ↦ β ^ t *
      pomdpExpectation T O γhat t (fun q ↦ V q - β * pomdpStepOp T O γhat t V q) p₀) :=
  summable_discounted_of_abs_le hβ0 hβ1 fun t ↦
    abs_pomdpExpectation_le T O t γhat (fun q ↦ calc
      |V q - β * pomdpStepOp T O γhat t V q| ≤ |V q| + |β * pomdpStepOp T O γhat t V q| :=
          abs_sub _ _
      _ ≤ B + β * B := by
          rw [abs_mul, abs_of_nonneg hβ0]
          exact add_le_add (hV q)
            (mul_le_mul_of_nonneg_left (abs_pomdpStepOp_le T O γhat t hV q) hβ0)
      _ = (1 + β) * B := by ring) p₀

/-- Telescoping identity along a POMDP trajectory for any uniformly bounded `V`. -/
theorem pomdp_telescope_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ}
    (γhat : BeliefWindowPolicy X Y U N) {V : ProbabilityMeasure X × FiniteWindow Y U N → ℝ}
    {B : ℝ} (hV : ∀ p, |V p| ≤ B) (p₀) :
    V p₀ = ∑' t : ℕ, β ^ t *
      pomdpExpectation T O γhat t (fun q ↦ V q - β * pomdpStepOp T O γhat t V q) p₀ := by
  let a : ℕ → ℝ := fun t ↦ β ^ t * pomdpExpectation T O γhat t V p₀
  have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_)
      (by simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul (max B 0))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left
      ((abs_pomdpExpectation_le T O t γhat hV p₀).trans (le_max_left _ _)) (pow_nonneg hβ0 t)
  have hterm : ∀ t : ℕ,
      β ^ t * pomdpExpectation T O γhat t (fun q ↦ V q - β * pomdpStepOp T O γhat t V q) p₀ =
        a t - a (t + 1) := fun t ↦ by
    rw [pomdpExpectation_sub, pomdpExpectation_const_mul,
      ← pomdpExpectation_succ_right T O t γhat V p₀]
    dsimp only [a]; rw [pow_succ]; ring
  have hpart : ∀ n : ℕ, ∑ t ∈ Finset.range n,
      β ^ t * pomdpExpectation T O γhat t (fun q ↦ V q - β * pomdpStepOp T O γhat t V q) p₀ =
        a 0 - a n := fun n ↦ by
    simp_rw [hterm]
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hhasSum : HasSum (fun t : ℕ ↦ β ^ t *
      pomdpExpectation T O γhat t (fun q ↦ V q - β * pomdpStepOp T O γhat t V q) p₀) (a 0) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simp_rw [hpart]; simpa [sub_zero] using tendsto_const_nhds.sub ha_tendsto
    · exact (summable_pomdp_telescope T O hβ0 hβ1 γhat hV p₀).norm
  simpa [a] using hhasSum.tsum_eq.symm

private lemma summable_discounted_filterMismatch (πstar : ProbabilityMeasure X) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ} (γhat : BeliefWindowPolicy X Y U N) (p₀) :
    Summable (fun t : ℕ ↦ β ^ t * pomdpExpectation T O γhat t (filterMismatch T O πstar N) p₀) :=
  summable_discounted_of_abs_le hβ0 hβ1 fun t ↦
    abs_pomdpExpectation_le T O t γhat (fun p ↦ by
      rw [abs_of_nonneg (filterMismatch_nonneg T O πstar N p)]
      exact filterMismatch_le_two T O πstar N p) p₀

/-- Pointwise-in-initial-state filter stability discrepancy at time `t`. -/
noncomputable def filterStabilityTermAt (πstar : ProbabilityMeasure X) (N : ℕ)
    (p₀ : ProbabilityMeasure X × FiniteWindow Y U N) (t : ℕ) : ℝ :=
  ⨆ γhat : BeliefWindowPolicy X Y U N, pomdpExpectation T O γhat t (filterMismatch T O πstar N) p₀

lemma filterStabilityTermAt_def (πstar : ProbabilityMeasure X) (N : ℕ) (p₀) (t : ℕ) :
    filterStabilityTermAt T O πstar N p₀ t =
      ⨆ γhat : BeliefWindowPolicy X Y U N,
        pomdpExpectation T O γhat t (filterMismatch T O πstar N) p₀ := rfl

private lemma bddAbove_filterStabilityAt (πstar : ProbabilityMeasure X) (N : ℕ) (p₀) (t : ℕ) :
    BddAbove (Set.range fun γhat : BeliefWindowPolicy X Y U N ↦
      pomdpExpectation T O γhat t (filterMismatch T O πstar N) p₀) := by
  refine ⟨2, ?_⟩; rintro _ ⟨γhat, rfl⟩
  exact (le_abs_self _).trans (abs_pomdpExpectation_le T O t γhat (fun p ↦ by
    rw [abs_of_nonneg (filterMismatch_nonneg T O πstar N p)]
    exact filterMismatch_le_two T O πstar N p) p₀)

lemma filterStabilityTermAt_nonneg [Nonempty U] (πstar : ProbabilityMeasure X) (N : ℕ) (p₀)
    (t : ℕ) : 0 ≤ filterStabilityTermAt T O πstar N p₀ t :=
  (pomdpExpectation_nonneg T O (fun _ _ ↦ Classical.arbitrary U) t
    (filterMismatch_nonneg T O πstar N) p₀).trans
      (le_ciSup (bddAbove_filterStabilityAt T O πstar N p₀ t) _)

lemma filterStabilityTermAt_le_two [Nonempty U] (πstar : ProbabilityMeasure X) (N : ℕ) (p₀)
    (t : ℕ) : filterStabilityTermAt T O πstar N p₀ t ≤ 2 := by
  have : Nonempty (BeliefWindowPolicy X Y U N) := ⟨fun _ _ ↦ Classical.arbitrary U⟩
  exact ciSup_le fun γhat ↦ (le_abs_self _).trans (abs_pomdpExpectation_le T O t γhat (fun p ↦ by
    rw [abs_of_nonneg (filterMismatch_nonneg T O πstar N p)]
    exact filterMismatch_le_two T O πstar N p) p₀)

end ExactTraj

section ExactBeliefMDP

variable {X Y U : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] [Fintype U] [Nonempty U]
variable (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]

/-- Raw belief-MDP Bellman operator on real-valued functions over beliefs. -/
noncomputable def beliefBellmanFun (c : X → U → ℝ) (β : ℝ) (V : ProbabilityMeasure X → ℝ)
    (z : ProbabilityMeasure X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ ∫ x, c x u ∂(z : Measure X) +
    β * ∑ y : Y, pomdpObsProb T O z u y * V (pomdpBayesUpdate T O z u y))

private lemma abs_beliefBellmanFun_le {c : X → U → ℝ} {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c)
    {β : ℝ} (hβ0 : 0 ≤ β) (V : lp (fun _ : ProbabilityMeasure X ↦ ℝ) ∞) (z : ProbabilityMeasure X) :
    |beliefBellmanFun T O c β (fun z' ↦ V z') z| ≤ M_c + β * ‖V‖ := by
  dsimp only [beliefBellmanFun]
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦
    ∫ x, c x u ∂(z : Measure X) +
      β * ∑ y : Y, pomdpObsProb T O z u y * V (pomdpBayesUpdate T O z u y))
  rw [hu]
  have hc_int : |∫ x, c x u ∂(z : Measure X)| ≤ M_c := by
    simpa using abs_integral_le_mul_real_univ (μ := (z : Measure X))
      (f := fun x ↦ c x u) (fun x ↦ hc_bound x u)
  have hsum_le : |∑ y : Y, pomdpObsProb T O z u y * V (pomdpBayesUpdate T O z u y)| ≤ ‖V‖ := by
    calc _ ≤ ∑ y : Y, pomdpObsProb T O z u y * ‖V‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
            rw [abs_mul, abs_of_nonneg (pomdpObsProb_nonneg _ _ _ _ _)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero V _)
              (pomdpObsProb_nonneg _ _ _ _ _))
      _ = ‖V‖ := by rw [← Finset.sum_mul, sum_pomdpObsProb, one_mul]
  calc _ ≤ |∫ x, c x u ∂(z : Measure X)| +
          |β * ∑ y : Y, pomdpObsProb T O z u y * V (pomdpBayesUpdate T O z u y)| := abs_add_le _ _
    _ ≤ M_c + β * ‖V‖ := by
        rw [abs_mul, abs_of_nonneg hβ0]
        exact add_le_add hc_int (mul_le_mul_of_nonneg_left hsum_le hβ0)

/-- Exact belief-MDP Bellman operator on `lp (fun _ : ProbabilityMeasure X ↦ ℝ) ∞`. -/
noncomputable def beliefBellmanOp {c : X → U → ℝ} {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c)
    (β : ℝ) (hβ0 : 0 ≤ β) :
    lp (fun _ : ProbabilityMeasure X ↦ ℝ) ∞ → lp (fun _ : ProbabilityMeasure X ↦ ℝ) ∞ :=
  fun V ↦ ⟨beliefBellmanFun T O c β (fun z ↦ V z), memℓp_infty ⟨M_c + β * ‖V‖, by
    rintro _ ⟨z, rfl⟩; exact abs_beliefBellmanFun_le T O hc_bound hβ0 V z⟩⟩

lemma beliefBellmanOp_apply {c : X → U → ℝ} {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c) (β : ℝ)
    (hβ0 : 0 ≤ β) (V : lp (fun _ : ProbabilityMeasure X ↦ ℝ) ∞) (z : ProbabilityMeasure X) :
    beliefBellmanOp T O hc_bound β hβ0 V z = Finset.univ.inf' Finset.univ_nonempty (fun u ↦
      ∫ x, c x u ∂(z : Measure X) +
        β * ∑ y : Y, pomdpObsProb T O z u y * V (pomdpBayesUpdate T O z u y)) := rfl

/-- The belief-MDP Bellman operator is a `β`-contraction. -/
theorem beliefBellmanOp_contracting {c : X → U → ℝ} {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (beliefBellmanOp T O hc_bound β hβ0) := by
  refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  rw [dist_eq_norm]; refine lp.norm_le_of_forall_le (mul_nonneg hβ0 dist_nonneg) fun z ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, beliefBellmanOp_apply, beliefBellmanOp_apply]
  refine abs_inf'_sub_inf'_le _ _ fun u ↦ ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hβ0]
  calc _ ≤ β * ∑ y : Y, pomdpObsProb T O z u y * dist V₁ V₂ := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun y _ ↦ ?_)) hβ0
        rw [← mul_sub, abs_mul, abs_of_nonneg (pomdpObsProb_nonneg _ _ _ _ _)]
        refine mul_le_mul_of_nonneg_left ?_ (pomdpObsProb_nonneg _ _ _ _ _)
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs, lp.coeFn_sub] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (V₁ - V₂) (pomdpBayesUpdate T O z u y)
    _ = β * dist V₁ V₂ := by rw [← Finset.sum_mul, sum_pomdpObsProb, one_mul]

/-- Unique bounded fixed point of the exact belief-MDP Bellman operator. -/
noncomputable def pomdpOptValueLp {c : X → U → ℝ} {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : lp (fun _ : ProbabilityMeasure X ↦ ℝ) ∞ :=
  (beliefBellmanOp_contracting T O hc_bound hβ0 hβ1).fixedPoint
    (beliefBellmanOp T O hc_bound β hβ0)

/-- Optimal discounted value `J_β^*(z)` of the exact POMDP starting from belief `z`. -/
noncomputable def pomdpOptValue {c : X → U → ℝ} {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : ProbabilityMeasure X) : ℝ :=
  pomdpOptValueLp T O hc_bound hβ0 hβ1 z

/-- Bellman fixed-point equation for `pomdpOptValue`. -/
theorem pomdpOptValue_eq {c : X → U → ℝ} {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : ProbabilityMeasure X) :
    pomdpOptValue T O hc_bound hβ0 hβ1 z = Finset.univ.inf' Finset.univ_nonempty (fun u ↦
      ∫ x, c x u ∂(z : Measure X) + β * ∑ y : Y, pomdpObsProb T O z u y *
        pomdpOptValue T O hc_bound hβ0 hβ1 (pomdpBayesUpdate T O z u y)) := by
  have hfix : beliefBellmanOp T O hc_bound β hβ0 (pomdpOptValueLp T O hc_bound hβ0 hβ1) =
      pomdpOptValueLp T O hc_bound hβ0 hβ1 :=
    (beliefBellmanOp_contracting T O hc_bound hβ0 hβ1).fixedPoint_isFixedPt
  have hval := congrArg (fun f : lp (fun _ : ProbabilityMeasure X ↦ ℝ) ∞ ↦ f z) hfix
  rw [beliefBellmanOp_apply] at hval; exact hval.symm

/-- Uniform bound on `pomdpOptValue`: `|J_β^*(z)| ≤ M_c / (1 - β)`. -/
theorem abs_pomdpOptValue_le {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_bound : ∀ x u, |c x u| ≤ M_c) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (z : ProbabilityMeasure X) : |pomdpOptValue T O hc_bound hβ0 hβ1 z| ≤ M_c / (1 - β) := by
  let V0 : lp (fun _ : ProbabilityMeasure X ↦ ℝ) ∞ := 0
  have hcontr := beliefBellmanOp_contracting T O hc_bound hβ0 hβ1
  have hdist0 : dist V0 (beliefBellmanOp T O hc_bound β hβ0 V0) ≤ M_c := by
    rw [dist_zero_left]; refine lp.norm_le_of_forall_le hM_c fun z' ↦ ?_
    rw [Real.norm_eq_abs, beliefBellmanOp_apply]
    have h0 : ∀ u : U, ∫ x, c x u ∂(z' : Measure X) +
        β * ∑ y : Y, pomdpObsProb T O z' u y * V0 (pomdpBayesUpdate T O z' u y) =
        ∫ x, c x u ∂(z' : Measure X) := fun _ ↦ by simp [V0]
    simp_rw [h0]
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u ↦ ∫ x, c x u ∂(z' : Measure X))
    rw [hu]; simpa using abs_integral_le_mul_real_univ (μ := (z' : Measure X))
      (f := fun x ↦ c x u) (fun x ↦ hc_bound x u)
  have hle : dist V0 (pomdpOptValueLp T O hc_bound hβ0 hβ1) ≤
      dist V0 (beliefBellmanOp T O hc_bound β hβ0 V0) / (1 - β) := hcontr.dist_fixedPoint_le V0
  calc |pomdpOptValue T O hc_bound hβ0 hβ1 z| ≤ ‖pomdpOptValueLp T O hc_bound hβ0 hβ1‖ := by
        simpa [Real.norm_eq_abs, pomdpOptValue] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (pomdpOptValueLp T O hc_bound hβ0 hβ1) z
    _ = dist V0 (pomdpOptValueLp T O hc_bound hβ0 hβ1) := (dist_zero_left _).symm
    _ ≤ M_c / (1 - β) := hle.trans (div_le_div_of_nonneg_right hdist0 (sub_pos.mpr hβ1).le)

/-- Bellman optimality: `pomdpOptValue` is a lower bound on the value of every policy `γhat`. -/
theorem pomdpOptValue_le_pomdpPolicyValue {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_bound : ∀ x u, |c x u| ≤ M_c) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ}
    (γhat : BeliefWindowPolicy X Y U N) (p₀ : ProbabilityMeasure X × FiniteWindow Y U N) :
    pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1 ≤ pomdpPolicyValue T O c β γhat p₀ := by
  let V : ProbabilityMeasure X × FiniteWindow Y U N → ℝ :=
    fun p ↦ pomdpOptValue T O hc_bound hβ0 hβ1 p.1
  have hV : ∀ p, |V p| ≤ M_c / (1 - β) := fun p ↦ abs_pomdpOptValue_le T O hM_c hc_bound hβ0 hβ1 p.1
  have hstep_le : ∀ t q,
      V q - β * pomdpStepOp T O γhat t V q ≤ ∫ x, c x (γhat t q) ∂(q.1 : Measure X) := fun t q ↦ by
    have hle : V q ≤ ∫ x, c x (γhat t q) ∂(q.1 : Measure X) + β * pomdpStepOp T O γhat t V q := by
      dsimp only [V, pomdpStepOp]; rw [pomdpOptValue_eq T O hc_bound hβ0 hβ1 q.1]
      exact Finset.inf'_le _ (Finset.mem_univ (γhat t q))
    linarith
  rw [show pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1 = V p₀ from rfl,
    pomdp_telescope_eq T O hβ0 hβ1 γhat hV p₀, pomdpPolicyValue_def]
  exact Summable.tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left (pomdpExpectation_mono T O t γhat (hstep_le t) p₀)
      (pow_nonneg hβ0 t))
    (summable_pomdp_telescope T O hβ0 hβ1 γhat hV p₀)
    (summable_pomdpPolicyValue T O hc_bound hβ0 hβ1 γhat p₀)

/-- Stationary greedy belief policy attaining `pomdpOptValue`. -/
noncomputable def pomdpOptimalBeliefPolicy {c : X → U → ℝ} {M_c : ℝ}
    (hc_bound : ∀ x u, |c x u| ≤ M_c) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (z : ProbabilityMeasure X) : U :=
  argminFin (fun u ↦ ∫ x, c x u ∂(z : Measure X) +
    β * ∑ y : Y, pomdpObsProb T O z u y *
      pomdpOptValue T O hc_bound hβ0 hβ1 (pomdpBayesUpdate T O z u y))

/-- The stationary belief policy `pomdpOptimalBeliefPolicy` attains `pomdpOptValue`. -/
theorem pomdpPolicyValue_optimalBeliefPolicy {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_bound : ∀ x u, |c x u| ≤ M_c) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ}
    (p₀ : ProbabilityMeasure X × FiniteWindow Y U N) :
    pomdpPolicyValue T O c β
      (liftBeliefPolicy (Y := Y) (N := N) (pomdpOptimalBeliefPolicy T O hc_bound hβ0 hβ1)) p₀ =
        pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1 := by
  let γstar : BeliefWindowPolicy X Y U N :=
    liftBeliefPolicy (pomdpOptimalBeliefPolicy T O hc_bound hβ0 hβ1)
  let V : ProbabilityMeasure X × FiniteWindow Y U N → ℝ :=
    fun p ↦ pomdpOptValue T O hc_bound hβ0 hβ1 p.1
  have hV : ∀ p, |V p| ≤ M_c / (1 - β) := fun p ↦ abs_pomdpOptValue_le T O hM_c hc_bound hβ0 hβ1 p.1
  have hstep_eq : ∀ t q,
      ∫ x, c x (γstar t q) ∂(q.1 : Measure X) = V q - β * pomdpStepOp T O γstar t V q := by
    intro t q
    let phi : U → ℝ := fun u ↦ ∫ x, c x u ∂(q.1 : Measure X) +
      β * ∑ y : Y, pomdpObsProb T O q.1 u y *
        pomdpOptValue T O hc_bound hβ0 hβ1 (pomdpBayesUpdate T O q.1 u y)
    have hEq : V q = ∫ x, c x (γstar t q) ∂(q.1 : Measure X) + β * pomdpStepOp T O γstar t V q := by
      simpa [V, γstar, liftBeliefPolicy, pomdpStepOp, pomdpOptimalBeliefPolicy, phi,
        pomdpOptValue_eq T O hc_bound hβ0 hβ1 q.1] using (argminFin_spec phi).symm
    linarith
  rw [show pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1 = V p₀ from rfl,
    pomdp_telescope_eq T O hβ0 hβ1 γstar hV p₀, pomdpPolicyValue_def]
  refine tsum_congr fun t ↦ ?_
  congr 1; exact congrArg (fun fn ↦ pomdpExpectation T O γstar t fn p₀) (funext (hstep_eq t))

/-- Existence of a stationary belief policy attaining `pomdpOptValue`. -/
theorem exists_stationary_optimal_policy {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_bound : ∀ x u, |c x u| ≤ M_c) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ} :
    ∃ γstar : ProbabilityMeasure X → U, ∀ p₀ : ProbabilityMeasure X × FiniteWindow Y U N,
      pomdpPolicyValue T O c β (liftBeliefPolicy γstar) p₀ =
        pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1 :=
  ⟨pomdpOptimalBeliefPolicy T O hc_bound hβ0 hβ1,
    fun p₀ ↦ pomdpPolicyValue_optimalBeliefPolicy T O hM_c hc_bound hβ0 hβ1 p₀⟩

end ExactBeliefMDP

section FilterStabilityAvg

variable {X Y U : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] [Fintype U]
variable (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]

/-- Initial-window-averaged filter stability discrepancy `L_t`. -/
noncomputable def filterStabilityTerm (πstar π₀ : ProbabilityMeasure X) (N : ℕ)
    (initLaw : PMF (FiniteWindow Y U N)) (t : ℕ) : ℝ :=
  ⨆ γhat : BeliefWindowPolicy X Y U N, ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
    pomdpExpectation T O γhat t (filterMismatch T O πstar N) (windowPosterior T O π₀ N w₀, w₀)

lemma filterStabilityTerm_def (πstar π₀ : ProbabilityMeasure X) (N : ℕ)
    (initLaw : PMF (FiniteWindow Y U N)) (t : ℕ) :
    filterStabilityTerm T O πstar π₀ N initLaw t =
      ⨆ γhat : BeliefWindowPolicy X Y U N, ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
        pomdpExpectation T O γhat t (filterMismatch T O πstar N)
          (windowPosterior T O π₀ N w₀, w₀) := rfl

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), htsum, ENNReal.toReal_one]

private lemma avg_filterMismatch_le_two (πstar π₀ : ProbabilityMeasure X) (N : ℕ)
    (initLaw : PMF (FiniteWindow Y U N)) (t : ℕ) (γhat : BeliefWindowPolicy X Y U N) :
    ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
      pomdpExpectation T O γhat t (filterMismatch T O πstar N)
        (windowPosterior T O π₀ N w₀, w₀) ≤ 2 := by
  calc _ ≤ ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal * 2 :=
        Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_pomdpExpectation_le T O t γhat (fun p ↦ by
            rw [abs_of_nonneg (filterMismatch_nonneg T O πstar N p)]
            exact filterMismatch_le_two T O πstar N p) _)) ENNReal.toReal_nonneg
    _ = 2 := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

private lemma bddAbove_filterStabilityTerm (πstar π₀ : ProbabilityMeasure X) (N : ℕ)
    (initLaw : PMF (FiniteWindow Y U N)) (t : ℕ) :
    BddAbove (Set.range fun γhat : BeliefWindowPolicy X Y U N ↦
      ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
        pomdpExpectation T O γhat t (filterMismatch T O πstar N)
          (windowPosterior T O π₀ N w₀, w₀)) :=
  ⟨2, by rintro _ ⟨γhat, rfl⟩; exact avg_filterMismatch_le_two T O πstar π₀ N initLaw t γhat⟩

lemma filterStabilityTerm_nonneg [Nonempty U] (πstar π₀ : ProbabilityMeasure X) (N : ℕ)
    (initLaw : PMF (FiniteWindow Y U N)) (t : ℕ) :
    0 ≤ filterStabilityTerm T O πstar π₀ N initLaw t :=
  (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (pomdpExpectation_nonneg T O (fun _ _ ↦ Classical.arbitrary U) t
      (filterMismatch_nonneg T O πstar N) _)).trans
    (le_ciSup (bddAbove_filterStabilityTerm T O πstar π₀ N initLaw t) _)

lemma filterStabilityTerm_le_two [Nonempty U] (πstar π₀ : ProbabilityMeasure X) (N : ℕ)
    (initLaw : PMF (FiniteWindow Y U N)) (t : ℕ) :
    filterStabilityTerm T O πstar π₀ N initLaw t ≤ 2 := by
  have : Nonempty (BeliefWindowPolicy X Y U N) := ⟨fun _ _ ↦ Classical.arbitrary U⟩
  exact ciSup_le fun γhat ↦ avg_filterMismatch_le_two T O πstar π₀ N initLaw t γhat

end FilterStabilityAvg

section FiniteMemoryBound

variable {X Y U : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] [Fintype U] [Nonempty U]
variable (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]

private lemma oneStep_bellman_mismatch_le {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_meas : ∀ u, Measurable (fun x ↦ c x u)) (hc_bound : ∀ x u, |c x u| ≤ M_c)
    (πstar : ProbabilityMeasure X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ)
    (z : ProbabilityMeasure X) (w : FiniteWindow Y U N) (u : U) :
    |(∫ x, c x u ∂(z : Measure X) + β * ∑ y : Y, pomdpObsProb T O z u y *
          approxWindowVStar T O c πstar hβ0 hβ1 N (windowShift w u y)) -
      (approxWindowCost T O c πstar N w u +
        β * ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N w) u y *
          approxWindowVStar T O c πstar hβ0 hβ1 N (windowShift w u y))| ≤
      (M_c / (1 - β)) * filterMismatch T O πstar N (z, w) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let VN := approxWindowVStar T O c πstar hβ0 hβ1 N
  let p1 := pomdpObsProb T O z u
  let p2 := pomdpObsProb T O (windowPosterior T O πstar N w) u
  have hcost : |∫ x, c x u ∂(z : Measure X) - approxWindowCost T O c πstar N w u| ≤
      M_c * filterMismatch T O πstar N (z, w) := by
    rw [approxWindowCost_def, filterMismatch_def]
    exact abs_integral_sub_integral_le_mul_tvDist (hc_meas u).aestronglyMeasurable
      (hc_meas u).aestronglyMeasurable (fun x ↦ hc_bound x u)
  have hcont : |∑ y : Y, p1 y * VN (windowShift w u y) - ∑ y : Y, p2 y * VN (windowShift w u y)| ≤
      (M_c / (1 - β)) * filterMismatch T O πstar N (z, w) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← sub_mul]
    calc _ ≤ (∑ y : Y, |p1 y - p2 y|) * (M_c / (1 - β)) := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs
            (fun y : Y ↦ (p1 y - p2 y) * VN (windowShift w u y)) Finset.univ).trans
            (Finset.sum_le_sum fun _ _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_approxWindowVStar_le T O hM_c hc_bound πstar hβ0 hβ1 N _) (abs_nonneg _)
      _ ≤ (M_c / (1 - β)) * filterMismatch T O πstar N (z, w) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left
            (sum_abs_pomdpObsProb_sub_le_tvDist T O z (windowPosterior T O πstar N w) u)
            (div_nonneg hM_c h1β.le)
  have hrearr : (∫ x, c x u ∂(z : Measure X) + β * ∑ y : Y, p1 y * VN (windowShift w u y)) -
      (approxWindowCost T O c πstar N w u + β * ∑ y : Y, p2 y * VN (windowShift w u y)) =
      (∫ x, c x u ∂(z : Measure X) - approxWindowCost T O c πstar N w u) +
        β * (∑ y : Y, p1 y * VN (windowShift w u y) - ∑ y : Y, p2 y * VN (windowShift w u y)) := by
    ring
  change |(∫ x, c x u ∂(z : Measure X) + β * ∑ y : Y, p1 y * VN (windowShift w u y)) -
      (approxWindowCost T O c πstar N w u + β * ∑ y : Y, p2 y * VN (windowShift w u y))| ≤ _
  rw [hrearr]
  calc _ ≤ |∫ x, c x u ∂(z : Measure X) - approxWindowCost T O c πstar N w u| +
          β * |∑ y : Y, p1 y * VN (windowShift w u y) -
            ∑ y : Y, p2 y * VN (windowShift w u y)| := by
        simpa [abs_mul, abs_of_nonneg hβ0] using abs_add_le
          (∫ x, c x u ∂(z : Measure X) - approxWindowCost T O c πstar N w u)
          (β * (∑ y : Y, p1 y * VN (windowShift w u y) - ∑ y : Y, p2 y * VN (windowShift w u y)))
    _ ≤ M_c * filterMismatch T O πstar N (z, w) +
          β * ((M_c / (1 - β)) * filterMismatch T O πstar N (z, w)) :=
        add_le_add hcost (mul_le_mul_of_nonneg_left hcont hβ0)
    _ = (M_c / (1 - β)) * filterMismatch T O πstar N (z, w) := by field_simp [h1β.ne']; ring

omit [Fintype U] [Nonempty U] in
private lemma tsum_policy_sub_bound (πstar : ProbabilityMeasure X) {M_c β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {N : ℕ} (γhat : BeliefWindowPolicy X Y U N)
    (p₀ : ProbabilityMeasure X × FiniteWindow Y U N)
    {f g : ℕ → ProbabilityMeasure X × FiniteWindow Y U N → ℝ}
    (hf : Summable (fun t : ℕ ↦ β ^ t * pomdpExpectation T O γhat t (f t) p₀))
    (hg : Summable (fun t : ℕ ↦ β ^ t * pomdpExpectation T O γhat t (g t) p₀))
    (hpoint : ∀ t q, f t q - g t q ≤ (M_c / (1 - β)) * filterMismatch T O πstar N q) :
    (∑' t : ℕ, β ^ t * pomdpExpectation T O γhat t (f t) p₀) -
      (∑' t : ℕ, β ^ t * pomdpExpectation T O γhat t (g t) p₀) ≤
      (M_c / (1 - β)) * ∑' t : ℕ, β ^ t *
        pomdpExpectation T O γhat t (filterMismatch T O πstar N) p₀ := by
  rw [← hf.tsum_sub hg, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun t ↦ ?_) (hf.sub hg)
    ((summable_discounted_filterMismatch T O πstar hβ0 hβ1 γhat p₀).mul_left _)
  rw [← mul_sub, ← pomdpExpectation_sub, ← mul_assoc, mul_comm (M_c / (1 - β)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 t)
  rw [← pomdpExpectation_const_mul]; exact pomdpExpectation_mono T O t γhat (hpoint t) p₀

private lemma greedyValue_sub_approxVStar_le {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_meas : ∀ u, Measurable (fun x ↦ c x u)) (hc_bound : ∀ x u, |c x u| ≤ M_c)
    (πstar : ProbabilityMeasure X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ)
    (p₀ : ProbabilityMeasure X × FiniteWindow Y U N) :
    pomdpPolicyValue T O c β
        (liftWindowPolicy (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N)) p₀ -
      approxWindowVStar T O c πstar hβ0 hβ1 N p₀.2 ≤
        (M_c / (1 - β)) * ∑' t : ℕ, β ^ t *
          pomdpExpectation T O
            (liftWindowPolicy (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N)) t
            (filterMismatch T O πstar N) p₀ := by
  let γN := approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N
  let γhat : BeliefWindowPolicy X Y U N := liftWindowPolicy γN
  let VN : ProbabilityMeasure X × FiniteWindow Y U N → ℝ :=
    fun p ↦ approxWindowVStar T O c πstar hβ0 hβ1 N p.2
  have hVN : ∀ p, |VN p| ≤ M_c / (1 - β) := fun p ↦
    abs_approxWindowVStar_le T O hM_c hc_bound πstar hβ0 hβ1 N p.2
  rw [show approxWindowVStar T O c πstar hβ0 hβ1 N p₀.2 = VN p₀ from rfl,
    pomdp_telescope_eq T O hβ0 hβ1 γhat hVN p₀, pomdpPolicyValue_def]
  refine tsum_policy_sub_bound T O πstar hβ0 hβ1 γhat p₀
    (summable_pomdpPolicyValue T O hc_bound hβ0 hβ1 γhat p₀)
    (summable_pomdp_telescope T O hβ0 hβ1 γhat hVN p₀) fun t q ↦ ?_
  have h1 := oneStep_bellman_mismatch_le T O hM_c hc_meas hc_bound πstar hβ0 hβ1 N q.1 q.2 (γN q.2)
  have hVN_eq := approxWindowVStar_eq_greedy T O c πstar hβ0 hβ1 N q.2
  have hbound := (le_abs_self _).trans h1
  have hγ : liftWindowPolicy (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N) t q = γN q.2 := rfl
  have hVNq : VN q = approxWindowVStar T O c πstar hβ0 hβ1 N q.2 := rfl
  have hstep : pomdpStepOp T O γhat t VN q =
      ∑ y : Y, pomdpObsProb T O q.1 (γN q.2) y *
        approxWindowVStar T O c πstar hβ0 hβ1 N (windowShift q.2 (γN q.2) y) := rfl
  rw [hVNq, hstep, hγ]; linarith

private lemma approxVStar_sub_optValue_le {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_meas : ∀ u, Measurable (fun x ↦ c x u)) (hc_bound : ∀ x u, |c x u| ≤ M_c)
    (πstar : ProbabilityMeasure X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ)
    (p₀ : ProbabilityMeasure X × FiniteWindow Y U N) :
    approxWindowVStar T O c πstar hβ0 hβ1 N p₀.2 - pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1 ≤
      (M_c / (1 - β)) * ∑' t : ℕ, β ^ t *
        pomdpExpectation T O
          (liftBeliefPolicy (Y := Y) (N := N) (pomdpOptimalBeliefPolicy T O hc_bound hβ0 hβ1)) t
          (filterMismatch T O πstar N) p₀ := by
  let γstar : BeliefWindowPolicy X Y U N :=
    liftBeliefPolicy (pomdpOptimalBeliefPolicy T O hc_bound hβ0 hβ1)
  let VN : ProbabilityMeasure X × FiniteWindow Y U N → ℝ :=
    fun p ↦ approxWindowVStar T O c πstar hβ0 hβ1 N p.2
  have hVN : ∀ p, |VN p| ≤ M_c / (1 - β) := fun p ↦
    abs_approxWindowVStar_le T O hM_c hc_bound πstar hβ0 hβ1 N p.2
  rw [show approxWindowVStar T O c πstar hβ0 hβ1 N p₀.2 = VN p₀ from rfl,
    pomdp_telescope_eq T O hβ0 hβ1 γstar hVN p₀,
    ← pomdpPolicyValue_optimalBeliefPolicy T O hM_c hc_bound hβ0 hβ1 p₀, pomdpPolicyValue_def]
  refine tsum_policy_sub_bound T O πstar hβ0 hβ1 γstar p₀
    (summable_pomdp_telescope T O hβ0 hβ1 γstar hVN p₀)
    (summable_pomdpPolicyValue T O hc_bound hβ0 hβ1 γstar p₀) fun t q ↦ ?_
  have hVN_le := approxWindowVStar_le T O c πstar hβ0 hβ1 N q.2 (γstar t q)
  have h1 := oneStep_bellman_mismatch_le T O hM_c hc_meas hc_bound πstar hβ0 hβ1 N q.1 q.2
    (γstar t q)
  rw [abs_sub_comm] at h1; have hbound := (le_abs_self _).trans h1
  have hVNq : VN q = approxWindowVStar T O c πstar hβ0 hβ1 N q.2 := rfl
  have hstep : pomdpStepOp T O γstar t VN q =
      ∑ y : Y, pomdpObsProb T O q.1 (γstar t q) y *
        approxWindowVStar T O c πstar hβ0 hβ1 N (windowShift q.2 (γstar t q) y) := rfl
  rw [hVNq, hstep]; linarith

/-- Pointwise finite-memory POMDP suboptimality bound: starting from any belief-window pair
`p₀ = (z₀, w₀)`, applying the finite-window greedy policy `γ^N` incurs an optimality gap bounded
by `(2 * M_c / (1 - β)) * ∑' t, β^t * filterStabilityTermAt T O πstar N p₀ t`. -/
theorem finiteWindow_policy_suboptimality_pointwise {c : X → U → ℝ} {M_c : ℝ}
    (hM_c : 0 ≤ M_c) (hc_meas : ∀ u, Measurable (fun x ↦ c x u)) (hc_bound : ∀ x u, |c x u| ≤ M_c)
    (πstar : ProbabilityMeasure X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ)
    (p₀ : ProbabilityMeasure X × FiniteWindow Y U N) :
    pomdpPolicyValue T O c β
        (liftWindowPolicy (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N)) p₀ -
      pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1 ≤
        (2 * M_c / (1 - β)) * ∑' t : ℕ, β ^ t * filterStabilityTermAt T O πstar N p₀ t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsum_term : Summable (fun t : ℕ ↦ β ^ t * filterStabilityTermAt T O πstar N p₀ t) :=
    summable_discounted_of_abs_le hβ0 hβ1 fun t ↦ by
      rw [abs_of_nonneg (filterStabilityTermAt_nonneg T O πstar N p₀ t)]
      exact filterStabilityTermAt_le_two T O πstar N p₀ t
  have htsum_le : ∀ γhat : BeliefWindowPolicy X Y U N,
      ∑' t : ℕ, β ^ t * pomdpExpectation T O γhat t (filterMismatch T O πstar N) p₀ ≤
        ∑' t : ℕ, β ^ t * filterStabilityTermAt T O πstar N p₀ t := fun γhat ↦
    Summable.tsum_le_tsum
      (fun t ↦ mul_le_mul_of_nonneg_left
        (le_ciSup (bddAbove_filterStabilityAt T O πstar N p₀ t) γhat) (pow_nonneg hβ0 t))
      (summable_discounted_filterMismatch T O πstar hβ0 hβ1 γhat p₀) hsum_term
  have h1' := (greedyValue_sub_approxVStar_le T O hM_c hc_meas hc_bound πstar hβ0 hβ1 N p₀).trans
    (mul_le_mul_of_nonneg_left (htsum_le _) (div_nonneg hM_c h1β.le))
  have h2' := (approxVStar_sub_optValue_le T O hM_c hc_meas hc_bound πstar hβ0 hβ1 N p₀).trans
    (mul_le_mul_of_nonneg_left (htsum_le _) (div_nonneg hM_c h1β.le))
  calc pomdpPolicyValue T O c β
          (liftWindowPolicy (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N)) p₀ -
        pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1
      = (pomdpPolicyValue T O c β
            (liftWindowPolicy (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N)) p₀ -
          approxWindowVStar T O c πstar hβ0 hβ1 N p₀.2) +
        (approxWindowVStar T O c πstar hβ0 hβ1 N p₀.2 -
          pomdpOptValue T O hc_bound hβ0 hβ1 p₀.1) := by ring
    _ ≤ _ := add_le_add h1' h2'
    _ = (2 * M_c / (1 - β)) * ∑' t : ℕ, β ^ t * filterStabilityTermAt T O πstar N p₀ t := by ring

private lemma avg_discounted_filterMismatch_le (πstar π₀ : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (initLaw : PMF (FiniteWindow Y U N))
    (γhat : BeliefWindowPolicy X Y U N) :
    ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
        (∑' t : ℕ, β ^ t * pomdpExpectation T O γhat t (filterMismatch T O πstar N)
          (windowPosterior T O π₀ N w₀, w₀)) ≤
      ∑' t : ℕ, β ^ t * filterStabilityTerm T O πstar π₀ N initLaw t := by
  have hsum_term : Summable (fun t : ℕ ↦ β ^ t * filterStabilityTerm T O πstar π₀ N initLaw t) :=
    summable_discounted_of_abs_le hβ0 hβ1 fun t ↦ by
      rw [abs_of_nonneg (filterStabilityTerm_nonneg T O πstar π₀ N initLaw t)]
      exact filterStabilityTerm_le_two T O πstar π₀ N initLaw t
  have hsum_w : ∀ w₀ : FiniteWindow Y U N,
      Summable (fun t : ℕ ↦ (initLaw w₀).toReal * (β ^ t *
        pomdpExpectation T O γhat t (filterMismatch T O πstar N)
          (windowPosterior T O π₀ N w₀, w₀))) := fun w₀ ↦
    (summable_discounted_filterMismatch T O πstar hβ0 hβ1 γhat _).mul_left _
  have hsum_avg : Summable (fun t : ℕ ↦ β ^ t *
      ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
        pomdpExpectation T O γhat t (filterMismatch T O πstar N)
          (windowPosterior T O π₀ N w₀, w₀)) :=
    summable_discounted_of_abs_le hβ0 hβ1 fun t ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (pomdpExpectation_nonneg T O γhat t (filterMismatch_nonneg T O πstar N) _))]
      exact avg_filterMismatch_le_two T O πstar π₀ N initLaw t γhat
  have hswap : ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
        (∑' t : ℕ, β ^ t * pomdpExpectation T O γhat t (filterMismatch T O πstar N)
          (windowPosterior T O π₀ N w₀, w₀)) =
      ∑' t : ℕ, β ^ t * (∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
        pomdpExpectation T O γhat t (filterMismatch T O πstar N)
          (windowPosterior T O π₀ N w₀, w₀)) := by
    simp_rw [← tsum_mul_left]; rw [← Summable.tsum_finsetSum (fun w₀ _ ↦ hsum_w w₀)]
    refine tsum_congr fun t ↦ ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  exact Summable.tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_filterStabilityTerm T O πstar π₀ N initLaw t) γhat) (pow_nonneg hβ0 t))
    hsum_avg hsum_term

private lemma weighted_sum_bound_of_pointwise {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (f g : α → ℝ) (C B : ℝ) (hC : 0 ≤ C)
    (hfg : ∀ a, f a ≤ C * g a) (hgB : ∑ a, w a * g a ≤ B) : ∑ a, w a * f a ≤ C * B := by
  calc ∑ a, w a * f a ≤ ∑ a, w a * (C * g a) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hfg a) (hw a)
    _ = C * ∑ a, w a * g a := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left hgB hC

/-- Expected finite-memory POMDP suboptimality bound averaged over the initial window `I_0^N`
drawn from `initLaw`:
`E_{I_0^N}[J_β(π_N^-, γ^N) - J_β^*(π_N^-)] ≤ (2 * M_c / (1 - β)) * ∑' t, β^t * L_t`. -/
theorem finiteWindow_policy_suboptimality_expected {c : X → U → ℝ} {M_c : ℝ}
    (hM_c : 0 ≤ M_c) (hc_meas : ∀ u, Measurable (fun x ↦ c x u)) (hc_bound : ∀ x u, |c x u| ≤ M_c)
    (πstar π₀ : ProbabilityMeasure X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ)
    (initLaw : PMF (FiniteWindow Y U N)) :
    ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
      (pomdpPolicyValue T O c β
          (liftWindowPolicy (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N))
          (windowPosterior T O π₀ N w₀, w₀) -
        pomdpOptValue T O hc_bound hβ0 hβ1 (windowPosterior T O π₀ N w₀)) ≤
      (2 * M_c / (1 - β)) *
        ∑' t : ℕ, β ^ t * filterStabilityTerm T O πstar π₀ N initLaw t := by
  let γN : BeliefWindowPolicy X Y U N :=
    liftWindowPolicy (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N)
  let γstar : BeliefWindowPolicy X Y U N :=
    liftBeliefPolicy (pomdpOptimalBeliefPolicy T O hc_bound hβ0 hβ1)
  have hcoeff : 0 ≤ M_c / (1 - β) := div_nonneg hM_c (sub_pos.mpr hβ1).le
  let S : ℝ := ∑' t : ℕ, β ^ t * filterStabilityTerm T O πstar π₀ N initLaw t
  have h1 : ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
      (pomdpPolicyValue T O c β γN (windowPosterior T O π₀ N w₀, w₀) -
        approxWindowVStar T O c πstar hβ0 hβ1 N w₀) ≤ (M_c / (1 - β)) * S :=
    weighted_sum_bound_of_pointwise (fun w₀ ↦ (initLaw w₀).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) _ _ (M_c / (1 - β)) S hcoeff
      (fun w₀ ↦ greedyValue_sub_approxVStar_le T O hM_c hc_meas hc_bound πstar hβ0 hβ1 N
        (windowPosterior T O π₀ N w₀, w₀))
      (avg_discounted_filterMismatch_le T O πstar π₀ hβ0 hβ1 N initLaw γN)
  have h2 : ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
      (approxWindowVStar T O c πstar hβ0 hβ1 N w₀ -
        pomdpOptValue T O hc_bound hβ0 hβ1 (windowPosterior T O π₀ N w₀)) ≤ (M_c / (1 - β)) * S :=
    weighted_sum_bound_of_pointwise (fun w₀ ↦ (initLaw w₀).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) _ _ (M_c / (1 - β)) S hcoeff
      (fun w₀ ↦ approxVStar_sub_optValue_le T O hM_c hc_meas hc_bound πstar hβ0 hβ1 N
        (windowPosterior T O π₀ N w₀, w₀))
      (avg_discounted_filterMismatch_le T O πstar π₀ hβ0 hβ1 N initLaw γstar)
  have hsplit : ∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
      (pomdpPolicyValue T O c β γN (windowPosterior T O π₀ N w₀, w₀) -
        pomdpOptValue T O hc_bound hβ0 hβ1 (windowPosterior T O π₀ N w₀)) =
      (∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
        (pomdpPolicyValue T O c β γN (windowPosterior T O π₀ N w₀, w₀) -
          approxWindowVStar T O c πstar hβ0 hβ1 N w₀)) +
      (∑ w₀ : FiniteWindow Y U N, (initLaw w₀).toReal *
        (approxWindowVStar T O c πstar hβ0 hβ1 N w₀ -
          pomdpOptValue T O hc_bound hβ0 hβ1 (windowPosterior T O π₀ N w₀))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  calc _ ≤ (M_c / (1 - β)) * S + (M_c / (1 - β)) * S := add_le_add h1 h2
    _ = (2 * M_c / (1 - β)) * S := by ring

end FiniteMemoryBound

section NonVacuityWitness

private lemma dirac_combo_univ (a b : ℝ≥0∞) (h : a + b = 1) :
    (a • (Measure.dirac false : Measure Bool) + b • (Measure.dirac true : Measure Bool))
      Set.univ = 1 := by
  have h1 : (Measure.dirac false : Measure Bool) Set.univ = 1 := measure_univ
  have h2 : (Measure.dirac true : Measure Bool) Set.univ = 1 := measure_univ
  change a * (Measure.dirac false : Measure Bool) Set.univ +
    b * (Measure.dirac true : Measure Bool) Set.univ = 1
  rw [h1, h2, mul_one, mul_one, h]

private lemma three_quarters_add_quarter : (3 : ℝ≥0∞) / 4 + 1 / 4 = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma quarter_add_three_quarters : (1 : ℝ≥0∞) / 4 + 3 / 4 = 1 := by
  rw [add_comm]; exact three_quarters_add_quarter

private noncomputable def boolUniformProb : ProbabilityMeasure Bool :=
  ⟨((1 : ℝ≥0∞) / 2) • Measure.dirac false + ((1 : ℝ≥0∞) / 2) • Measure.dirac true,
    ⟨dirac_combo_univ (1 / 2) (1 / 2) (ENNReal.add_halves 1)⟩⟩

private noncomputable def boolChannelKernel : Kernel Bool Bool :=
  Kernel.boolKernel
    (((3 : ℝ≥0∞) / 4) • Measure.dirac false + ((1 : ℝ≥0∞) / 4) • Measure.dirac true)
    (((1 : ℝ≥0∞) / 4) • Measure.dirac false + ((3 : ℝ≥0∞) / 4) • Measure.dirac true)

private lemma boolChannelKernel_isMarkov : IsMarkovKernel boolChannelKernel := by
  refine ⟨fun b ↦ ⟨?_⟩⟩; cases b
  · simpa [boolChannelKernel, Kernel.boolKernel_apply] using
      dirac_combo_univ (3 / 4) (1 / 4) three_quarters_add_quarter
  · simpa [boolChannelKernel, Kernel.boolKernel_apply] using
      dirac_combo_univ (1 / 4) (3 / 4) quarter_add_three_quarters

private lemma boolChannelKernel_pos (x y : Bool) : 0 < boolChannelKernel x {y} := by
  cases x <;> cases y <;> simp [boolChannelKernel, Kernel.boolKernel_apply]

private noncomputable def boolTransKernel (u : Bool) : Kernel Bool Bool :=
  match u with
  | false => boolChannelKernel
  | true => Kernel.boolKernel
      (((1 : ℝ≥0∞) / 4) • Measure.dirac false + ((3 : ℝ≥0∞) / 4) • Measure.dirac true)
      (((3 : ℝ≥0∞) / 4) • Measure.dirac false + ((1 : ℝ≥0∞) / 4) • Measure.dirac true)

private lemma boolTransKernel_isMarkov (u : Bool) : IsMarkovKernel (boolTransKernel u) := by
  cases u
  · exact boolChannelKernel_isMarkov
  · refine ⟨fun b ↦ ⟨?_⟩⟩; cases b
    · simpa [boolTransKernel, Kernel.boolKernel_apply] using
        dirac_combo_univ (1 / 4) (3 / 4) quarter_add_three_quarters
    · simpa [boolTransKernel, Kernel.boolKernel_apply] using
        dirac_combo_univ (3 / 4) (1 / 4) three_quarters_add_quarter

private def boolCost (x u : Bool) : ℝ := if x = u then 0 else 1

private lemma boolCost_bound (x u : Bool) : |boolCost x u| ≤ 1 := by
  cases x <;> cases u <;> norm_num [boolCost]

/-- Non-vacuity witness instantiating the finite-window POMDP model, strictly positive window
likelihoods, and the expected finite-memory suboptimality bound on `X = Y = U = Bool`, `N = 1`,
`β = 1 / 2`, with non-degenerate stochastic transition and observation kernels. -/
theorem finiteWindow_nonvacuity_bool :
    ∃ (T : Bool → Kernel Bool Bool) (_ : ∀ u, IsMarkovKernel (T u))
      (O : Kernel Bool Bool) (_ : IsMarkovKernel O)
      (c : Bool → Bool → ℝ) (hc_bound : ∀ x u, |c x u| ≤ 1)
      (πstar π₀ : ProbabilityMeasure Bool) (γExp : PMF Bool),
      (∀ x y, 0 < O x {y}) ∧
      (∀ w : FiniteWindow Bool Bool 1, 0 < windowLikelihood T O π₀ 1 w) ∧
      ∑ w₀ : FiniteWindow Bool Bool 1, (initWindowLaw T O π₀ γExp 1 w₀).toReal *
        (pomdpPolicyValue T O c (1 / 2)
            (liftWindowPolicy (approxWindowGreedyPolicy T O c πstar
              (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) 1))
            (windowPosterior T O π₀ 1 w₀, w₀) -
          pomdpOptValue T O hc_bound
            (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
            (windowPosterior T O π₀ 1 w₀)) ≤
        (2 * 1 / (1 - (1 / 2 : ℝ))) *
          ∑' t : ℕ, (1 / 2 : ℝ) ^ t *
            filterStabilityTerm T O πstar π₀ 1 (initWindowLaw T O π₀ γExp 1) t := by
  have : ∀ u, IsMarkovKernel (boolTransKernel u) := boolTransKernel_isMarkov
  have : IsMarkovKernel boolChannelKernel := boolChannelKernel_isMarkov
  let γExp : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (1 : ℝ≥0∞) / 2)
    (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)
  refine ⟨boolTransKernel, boolTransKernel_isMarkov, boolChannelKernel, boolChannelKernel_isMarkov,
    boolCost, boolCost_bound, boolUniformProb, boolUniformProb, γExp, boolChannelKernel_pos,
    fun w ↦ windowLikelihood_pos boolTransKernel boolChannelKernel boolChannelKernel_pos
      boolUniformProb 1 w,
    finiteWindow_policy_suboptimality_expected boolTransKernel boolChannelKernel zero_le_one
      (fun _ ↦ measurable_of_finite _) boolCost_bound boolUniformProb boolUniformProb
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) 1
      (initWindowLaw boolTransKernel boolChannelKernel boolUniformProb γExp 1)⟩

end NonVacuityWitness

end

end Papers.arxiv_2311_00123
