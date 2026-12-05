module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Sargent, John Stachurski,
   "Dynamic Programs on Partially Ordered Sets", arXiv:2308.02148,
   https://arxiv.org/abs/2308.02148, DOI: https://doi.org/10.1137/24m1696159. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2308_02148.Basic
public import TauCeti.Probability.StochasticOrder

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Finite MDPs, Risk-Sensitive Q-Learning, and Distributional Dynamic Programming

This module formalizes the finite Markov decision process, risk-sensitive Q-learning, and
distributional dynamic programming instantiations and Section 4 structural examples from
John Stachurski and Thomas J. Sargent, *Dynamic Programs on Partially Ordered Sets*
(`arXiv:2308.02148`, `adps_3.tex`, Subsections 3.1–3.3 and
Section 4 examples), proved under standard Lean axioms.

## Main declarations

- **Finite MDPs**: `Papers.arxiv_2308_02148.FeasiblePair`,
  `Papers.arxiv_2308_02148.MDPPolicy`, `Papers.arxiv_2308_02148.mdpPolicyOp`,
  `Papers.arxiv_2308_02148.policyValue_mdpPolicyOp_apply`,
  `Papers.arxiv_2308_02148.fundamentalOptimalityHolds_mdpPolicyOp`,
  `Papers.arxiv_2308_02148.bellmanOptimalityPrinciple_mdpPolicyOp`.
- **Risk-Sensitive Q-Learning**: `Papers.arxiv_2308_02148.riskSensitiveExpSum_pos`,
  `Papers.arxiv_2308_02148.entropicExpectation_mono`,
  `Papers.arxiv_2308_02148.riskSensitiveQOp`,
  `Papers.arxiv_2308_02148.isRegular_riskSensitiveQOp`,
  `Papers.arxiv_2308_02148.satisfiesBellman_riskSensitiveQOp_iff`.
- **Distributional Dynamic Programming**: `Papers.arxiv_2308_02148.StochDomLaw`,
  `Papers.arxiv_2308_02148.stochDomLaw_pi_le_iff_forall_integral_le`,
  `Papers.arxiv_2308_02148.isProbabilityMeasure_distributionalMixture`,
  `Papers.arxiv_2308_02148.distributionalPolicyOp`,
  `Papers.arxiv_2308_02148.integral_distributionalPolicyOp`,
  `Papers.arxiv_2308_02148.isWellPosed_distributionalPolicyOp`.

## Source correspondence

Corresponds to `adps_3.tex` (`arXiv:2308.02148`):

- Subsection 3.1 and Section 4 MDP examples (`\label{eg:mdpos}`,
  lines 916–936, 984–990, 1001–1005): `FeasiblePair`, `MDPPolicy`, `mdpPolicyReward`,
  `mdpPolicyTrans`, `summable_mdpNeumannSeries`, `mdpPolicyOp`, `isGreedy_mdpPolicyOp_iff`,
  `isADPOmegaContinuous_mdpPolicyOp`, `contractingWith_mdpPolicyOp`,
  `isADPOrderStable_mdpPolicyOp`, `isWellPosed_mdpPolicyOp`, `mdpPolicyOp_const_div_one_sub_le`,
  `policyValue_mdpPolicyOp_apply`, `isFiniteADP_mdpPolicyOp`, `isADPBoundedAbove_mdpPolicyOp`,
  `isRegular_mdpPolicyOp`, `isGreatest_bellmanOp_mdpPolicyOp`, `bellmanOp_mdpPolicyOp_apply`,
  `satisfiesBellman_mdpPolicyOp_iff`, `contractingWith_bellmanOp_mdpPolicyOp`,
  `isOptimalPolicy_mdpPolicyOp_iff`, `fundamentalOptimalityHolds_mdpPolicyOp`,
  `bellmanOptimalityPrinciple_mdpPolicyOp`.
- Subsection 3.2:
  `riskSensitiveExpSum_pos`, `entropicExpectation_mono`, `riskSensitiveQOp`,
  `isRegular_riskSensitiveQOp`, `satisfiesBellman_riskSensitiveQOp_iff`.
- Subsection 3.3 and Example 4.1 (lines 908–914):
  `StochDomLaw`, `stochDomLaw_pi_le_iff_forall_integral_le`,
  `isProbabilityMeasure_distributionalMixture`, `distributionalPolicyOp`,
  `integral_distributionalPolicyOp`, `isWellPosed_distributionalPolicyOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02148

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma csSup_range_eq_of_forall_le {α : Type*} {f : α → ℝ} (a : α) (h : ∀ b, f b ≤ f a) :
    sSup (Set.range f) = f a := IsGreatest.csSup_eq ⟨⟨a, rfl⟩, Set.forall_mem_range.mpr h⟩
private lemma satisfiesBellman_iff_of_isGreedy {σ V : Type*} [PartialOrder V] {T : σ → V →o V}
    {v : V} {s : σ} (hReg : IsRegular T) (hs : IsGreedy T v s) :
    SatisfiesBellman T v ↔ v = T s v := by
  rw [satisfiesBellman_iff_bellmanOp_eq hReg.hasBellmanSup,
    ← (apply_eq_bellmanOp_iff_isGreedy hReg.hasBellmanSup v s).mpr hs, eq_comm]
private lemma abs_sum_mul_pmf_le {ι : Type*} [Fintype ι] {f p : ι → ℝ} {C : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hf : ∀ i, |f i| ≤ C) : |∑ i, f i * p i| ≤ C := by
  calc |∑ i, f i * p i|
      ≤ ∑ i, C * p i := (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hp0 i)]; exact mul_le_mul_of_nonneg_right (hf i) (hp0 i)
    _ = C := by rw [← Finset.mul_sum, hp1, mul_one]
private lemma isOrderStable_of_contractingWith {P : Type*} [PartialOrder P] [MetricSpace P]
    [CompleteSpace P] [OrderClosedTopology P] [Nonempty P] {K : ℝ≥0} {f : P →o P}
    (hc : ContractingWith K f) : Order.IsOrderStable f :=
  Order.isOrderStable_of_tendsto_iterate f.monotone hc.fixedPoint_isFixedPt
    hc.tendsto_iterate_fixedPoint

/-! ### 1. Finite Markov Decision Processes -/

/-- State-action pairs `(x, a)` satisfying `a ∈ Γ x`. -/
abbrev FeasiblePair {X A : Type*} (Γ : X → Set A) : Type _ := {p : X × A // p.2 ∈ Γ p.1}
/-- Stationary policies selecting a feasible action `s x ∈ Γ x` at every state `x`. -/
abbrev MDPPolicy {X A : Type*} (Γ : X → Set A) : Type _ := (x : X) → Γ x

private lemma exists_argmax_mdpPolicy {X A : Type*} [Finite A] {Γ : X → Set A}
    (hΓ : ∀ x, (Γ x).Nonempty) (obj : (x : X) → Γ x → ℝ) :
    ∃ s : MDPPolicy Γ, ∀ (x : X) (b : Γ x), obj x b ≤ obj x (s x) := by
  classical
  have hmax : ∀ x : X, ∃ a : Γ x, ∀ b : Γ x, obj x b ≤ obj x a := fun x ↦ by
    let _ : Fintype (Γ x) := Fintype.ofFinite (Γ x); have : Nonempty (Γ x) := (hΓ x).to_subtype
    exact Finset.exists_max_image Finset.univ (obj x) Finset.univ_nonempty |>.imp
      fun a ha b ↦ ha.2 b (Finset.mem_univ b)
  choose s hs using hmax; exact ⟨s, hs⟩

section FiniteMDP
variable {X A : Type*} {Γ : X → Set A}

/-- One-period reward $r_\sigma(x) = r(x, \sigma(x))$ induced by policy `s`. -/
def mdpPolicyReward (r : FeasiblePair Γ → ℝ) (s : MDPPolicy Γ) (x : X) : ℝ :=
  r ⟨(x, (s x).1), (s x).2⟩
theorem mdpPolicyReward_def (r : FeasiblePair Γ → ℝ) (s : MDPPolicy Γ) :
    mdpPolicyReward r s = fun x ↦ r ⟨(x, (s x).1), (s x).2⟩ := rfl
@[simp, grind =] theorem mdpPolicyReward_apply (r : FeasiblePair Γ → ℝ) (s : MDPPolicy Γ)
    (x : X) : mdpPolicyReward r s x = r ⟨(x, (s x).1), (s x).2⟩ := rfl

variable [Fintype X]

/-- One-step Markov expectation $(P_\sigma u)(x) = \sum_{x'} u(x') P(x, \sigma(x), x')$. -/
def mdpPolicyTrans (P : FeasiblePair Γ → X → ℝ) (s : MDPPolicy Γ) (u : X → ℝ) (x : X) : ℝ :=
  ∑ x', u x' * P ⟨(x, (s x).1), (s x).2⟩ x'
theorem mdpPolicyTrans_def (P : FeasiblePair Γ → X → ℝ) (s : MDPPolicy Γ) (u : X → ℝ) :
    mdpPolicyTrans P s u = fun x ↦ ∑ x', u x' * P ⟨(x, (s x).1), (s x).2⟩ x' := rfl
@[simp, grind =] theorem mdpPolicyTrans_apply (P : FeasiblePair Γ → X → ℝ) (s : MDPPolicy Γ)
    (u : X → ℝ) (x : X) :
    mdpPolicyTrans P s u x = ∑ x', u x' * P ⟨(x, (s x).1), (s x).2⟩ x' := rfl

/-- Summability of the discounted Neumann transition series for a finite discounted MDP. -/
theorem summable_mdpNeumannSeries (r : FeasiblePair Γ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x') (hP1 : ∀ g, ∑ x', P g x' = 1)
    (s : MDPPolicy Γ) (x : X) :
    Summable fun t : ℕ ↦ β ^ t * (mdpPolicyTrans P s)^[t] (mdpPolicyReward r s) x := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun y ↦ |mdpPolicyReward r s y|).bddAbove
  have hiter : ∀ (t : ℕ) (y : X), |(mdpPolicyTrans P s)^[t] (mdpPolicyReward r s) y| ≤ max C 0 :=
    Nat.rec (fun y ↦ (hC ⟨y, rfl⟩).trans (le_max_left C 0)) fun _ ih _ ↦ by
      rw [Function.iterate_succ_apply', mdpPolicyTrans_apply]
      exact abs_sum_mul_pmf_le (hP0 _) (hP1 _) ih
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_left (max C 0))
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hiter t x) (pow_nonneg hβ0 t)

/-- Finite MDP policy operator $(T_\sigma v)(x) = r_\sigma(x) + \beta (P_\sigma v)(x)$. -/
def mdpPolicyOp (r : FeasiblePair Γ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x') :
    MDPPolicy Γ → (X → ℝ) →o (X → ℝ) := fun s ↦
  { toFun := fun v x ↦
      r ⟨(x, (s x).1), (s x).2⟩ + β * ∑ x', v x' * P ⟨(x, (s x).1), (s x).2⟩ x'
    monotone' := fun _ _ huw _ ↦ by
      dsimp only; exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right (huw x') (hP0 _ x')) hβ0) _ }

variable (r : FeasiblePair Γ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
  {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x')
theorem mdpPolicyOp_def (s : MDPPolicy Γ) (v : X → ℝ) : mdpPolicyOp r hβ0 hP0 s v =
    fun x ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * ∑ x', v x' * P ⟨(x, (s x).1), (s x).2⟩ x' := rfl
@[simp, grind =] theorem mdpPolicyOp_apply (s : MDPPolicy Γ) (v : X → ℝ) (x : X) :
    mdpPolicyOp r hβ0 hP0 s v x =
      r ⟨(x, (s x).1), (s x).2⟩ + β * ∑ x', v x' * P ⟨(x, (s x).1), (s x).2⟩ x' := rfl

/-- Pointwise argmax characterization of `$v$-greedy` policies in a finite MDP. -/
theorem isGreedy_mdpPolicyOp_iff (v : X → ℝ) (s : MDPPolicy Γ) :
    IsGreedy (mdpPolicyOp r hβ0 hP0) v s ↔ ∀ (x : X) (a : Γ x),
      r ⟨(x, a.1), a.2⟩ + β * ∑ x', v x' * P ⟨(x, a.1), a.2⟩ x' ≤
        r ⟨(x, (s x).1), (s x).2⟩ + β * ∑ x', v x' * P ⟨(x, (s x).1), (s x).2⟩ x' := by
  classical
  rw [isGreedy_iff]; refine ⟨fun hs x a ↦ ?_, fun hs t x ↦ hs x (t x)⟩
  simpa only [mdpPolicyOp_apply, Function.update_self] using hs (Function.update s x a) x

/-- Every finite MDP is $\omega$-order continuous (`IsADPOmegaContinuous`). -/
theorem isADPOmegaContinuous_mdpPolicyOp : IsADPOmegaContinuous (mdpPolicyOp r hβ0 hP0) := by
  refine isADPOmegaContinuous_iff.mpr fun s ↦
    Order.isOmegaContinuous_iff_isLUB.mpr fun u v hu hv ↦ ?_
  have htend : ∀ x' : X, Tendsto (fun n ↦ u n x') atTop (𝓝 (v x')) := fun x' ↦
    tendsto_atTop_isLUB (fun _ _ hmn ↦ hu hmn x')
      (by convert isLUB_pi.mp hv x' using 1; ext y; simp)
  rw [isLUB_pi]; intro x
  have htend_x : Tendsto (fun n ↦ mdpPolicyOp r hβ0 hP0 s (u n) x) atTop
      (𝓝 (mdpPolicyOp r hβ0 hP0 s v x)) := by
    simp only [mdpPolicyOp_apply]; exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun x' _ ↦ (htend x').mul_const _))
  convert isLUB_of_tendsto_atTop (fun _ _ hmn ↦ (mdpPolicyOp r hβ0 hP0 s).monotone (hu hmn) x)
    htend_x using 1; ext y; simp

/-- Each policy operator of a finite discounted MDP (`0 ≤ β < 1`) is `β`-contractive in the
supremum norm. -/
theorem contractingWith_mdpPolicyOp (hβ1 : β < 1) (hP1 : ∀ g, ∑ x', P g x' = 1)
    (s : MDPPolicy Γ) : ContractingWith ⟨β, hβ0⟩ (mdpPolicyOp r hβ0 hP0 s) := by
  refine ⟨Subtype.mk_lt_mk.mpr hβ1, LipschitzWith.of_dist_le_mul fun u w ↦ ?_⟩
  change dist (mdpPolicyOp r hβ0 hP0 s u) (mdpPolicyOp r hβ0 hP0 s w) ≤ β * dist u w
  rw [dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)]; intro x
  rw [Real.dist_eq, mdpPolicyOp_apply, mdpPolicyOp_apply, add_sub_add_left_eq_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hβ0]; simp_rw [← sub_mul]
  exact mul_le_mul_of_nonneg_left (abs_sum_mul_pmf_le (hP0 _) (hP1 _) fun x' ↦
    Real.dist_eq (u x') (w x') ▸ dist_le_pi_dist u w x') hβ0

/-- Every finite discounted MDP with `0 ≤ β < 1` is order stable (`IsADPOrderStable`). -/
theorem isADPOrderStable_mdpPolicyOp (hβ1 : β < 1) (hP1 : ∀ g, ∑ x', P g x' = 1) :
    IsADPOrderStable (mdpPolicyOp r hβ0 hP0) := isADPOrderStable_iff.mpr fun s ↦
  isOrderStable_of_contractingWith (contractingWith_mdpPolicyOp r hβ0 hP0 hβ1 hP1 s)

/-- Every finite discounted MDP with `0 ≤ β < 1` is well-posed (`IsWellPosed`). -/
theorem isWellPosed_mdpPolicyOp (hβ1 : β < 1) (hP1 : ∀ g, ∑ x', P g x' = 1) :
    IsWellPosed (mdpPolicyOp r hβ0 hP0) :=
  (isADPOrderStable_mdpPolicyOp r hβ0 hP0 hβ1 hP1).isWellPosed

/-- Explicit constant pre-fixed upper bound $u \equiv M / (1 - \beta)$ for `mdpPolicyOp`. -/
theorem mdpPolicyOp_const_div_one_sub_le {M : ℝ} (hM : ∀ g, r g ≤ M) (hβ1 : β < 1)
    (hP1 : ∀ g, ∑ x', P g x' = 1) (s : MDPPolicy Γ) :
    mdpPolicyOp r hβ0 hP0 s (fun _ ↦ M / (1 - β)) ≤ fun _ ↦ M / (1 - β) := fun x ↦ by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; have hr : r ⟨(x, (s x).1), (s x).2⟩ ≤ M := hM _
  simp only [mdpPolicyOp_apply, ← Finset.mul_sum, hP1, mul_one]
  calc r ⟨(x, (s x).1), (s x).2⟩ + β * (M / (1 - β))
      ≤ M + β * (M / (1 - β)) := by linarith
    _ = M / (1 - β) := by field_simp [h1β.ne']; ring

/-- Neumann series lifetime value formula $v_\sigma(x) = \sum_{t=0}^\infty \beta^t (P_\sigma^t
r_\sigma)(x)$ for the unique policy fixed point of a finite discounted MDP. -/
theorem policyValue_mdpPolicyOp_apply (hβ1 : β < 1) (hP1 : ∀ g, ∑ x', P g x' = 1)
    (s : MDPPolicy Γ) (x : X) :
    policyValue (mdpPolicyOp r hβ0 hP0) (isWellPosed_mdpPolicyOp r hβ0 hP0 hβ1 hP1) s x =
      ∑' t : ℕ, β ^ t * (mdpPolicyTrans P s)^[t] (mdpPolicyReward r s) x := by
  let w : X → ℝ := fun y ↦ ∑' t : ℕ, β ^ t * (mdpPolicyTrans P s)^[t] (mdpPolicyReward r s) y
  have hsum := summable_mdpNeumannSeries r hβ0 hβ1 hP0 hP1 s
  have hfix : mdpPolicyOp r hβ0 hP0 s w = w := by
    ext y; let g : FeasiblePair Γ := ⟨(y, (s y).1), (s y).2⟩
    have hmul : ∑ x', w x' * P g x' =
        ∑' t : ℕ, β ^ t * (mdpPolicyTrans P s)^[t + 1] (mdpPolicyReward r s) y :=
      ((Finset.sum_congr rfl fun _ _ ↦ tsum_mul_right.symm).trans
        (Summable.tsum_finsetSum fun x' _ ↦ (hsum x').mul_right (P g x')).symm).trans
        (tsum_congr fun t ↦ by
          rw [Function.iterate_succ_apply', mdpPolicyTrans_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)
    rw [mdpPolicyOp_apply, hmul, ← tsum_mul_left, tsum_congr (fun t ↦ by
      rw [pow_succ', mul_assoc] :
      ∀ t : ℕ, β * (β ^ t * (mdpPolicyTrans P s)^[t + 1] (mdpPolicyReward r s) y) =
        β ^ (t + 1) * (mdpPolicyTrans P s)^[t + 1] (mdpPolicyReward r s) y)]
    simpa only [w, pow_zero, one_mul, Function.iterate_zero_apply, mdpPolicyReward_apply] using
      (hsum y).tsum_eq_zero_add.symm
  exact congrFun (eq_policyValue_of_fixed (isWellPosed_mdpPolicyOp r hβ0 hP0 hβ1 hP1) hfix).symm x

section FiniteActions
variable [Finite A]

/-- Every finite MDP is a finite ADP (`IsFiniteADP`). -/
theorem isFiniteADP_mdpPolicyOp : IsFiniteADP (mdpPolicyOp r hβ0 hP0) := IsFiniteADP.of_finite _

/-- Every finite discounted MDP with `0 ≤ β < 1` is bounded above (`IsADPBoundedAbove`). -/
theorem isADPBoundedAbove_mdpPolicyOp (hβ1 : β < 1) (hP1 : ∀ g, ∑ x', P g x' = 1) :
    IsADPBoundedAbove (mdpPolicyOp r hβ0 hP0) :=
  let ⟨M, hM⟩ := (Set.finite_range r).bddAbove
  isADPBoundedAbove_iff.mpr ⟨fun _ ↦ M / (1 - β), fun s ↦
    mdpPolicyOp_const_div_one_sub_le r hβ0 hP0 (fun g ↦ hM ⟨g, rfl⟩) hβ1 hP1 s⟩

/-- Every finite MDP with nonempty feasible correspondence `Γ` is regular. -/
theorem isRegular_mdpPolicyOp (hΓ : ∀ x, (Γ x).Nonempty) : IsRegular (mdpPolicyOp r hβ0 hP0) :=
  isRegular_iff.mpr fun v ↦
    let ⟨s, hs⟩ := exists_argmax_mdpPolicy hΓ
      (fun x a ↦ r ⟨(x, a.1), a.2⟩ + β * ∑ x', v x' * P ⟨(x, a.1), a.2⟩ x')
    ⟨s, (isGreedy_mdpPolicyOp_iff r hβ0 hP0 v s).mpr hs⟩

/-- At every state `x`, `bellmanOp` of a finite MDP attains the greatest one-step action value. -/
theorem isGreatest_bellmanOp_mdpPolicyOp (hΓ : ∀ x, (Γ x).Nonempty) (v : X → ℝ) (x : X) :
    IsGreatest (Set.range fun a : Γ x ↦ r ⟨(x, a.1), a.2⟩ + β * ∑ x', v x' * P ⟨(x, a.1), a.2⟩ x')
      (bellmanOp (mdpPolicyOp r hβ0 hP0)
        (isRegular_mdpPolicyOp r hβ0 hP0 hΓ).hasBellmanSup v x) :=
  let hReg := isRegular_mdpPolicyOp r hβ0 hP0 hΓ; let ⟨s, hs⟩ := isRegular_iff.mp hReg v
  (apply_eq_bellmanOp_iff_isGreedy hReg.hasBellmanSup v s).mpr hs ▸
    ⟨⟨s x, rfl⟩, Set.forall_mem_range.mpr ((isGreedy_mdpPolicyOp_iff r hβ0 hP0 v s).mp hs x)⟩

/-- Pointwise formula for the ADP Bellman operator of a finite MDP. -/
theorem bellmanOp_mdpPolicyOp_apply (hΓ : ∀ x, (Γ x).Nonempty) (v : X → ℝ) (x : X) :
    bellmanOp (mdpPolicyOp r hβ0 hP0) (isRegular_mdpPolicyOp r hβ0 hP0 hΓ).hasBellmanSup v x =
      sSup (Set.range fun a : Γ x ↦
        r ⟨(x, a.1), a.2⟩ + β * ∑ x', v x' * P ⟨(x, a.1), a.2⟩ x') :=
  (isGreatest_bellmanOp_mdpPolicyOp r hβ0 hP0 hΓ v x).csSup_eq.symm

/-- Equivalence between `SatisfiesBellman` and the classical MDP Bellman optimality equation. -/
theorem satisfiesBellman_mdpPolicyOp_iff (hΓ : ∀ x, (Γ x).Nonempty) (v : X → ℝ) :
    SatisfiesBellman (mdpPolicyOp r hβ0 hP0) v ↔ ∀ x : X, v x = sSup (Set.range fun a : Γ x ↦
      r ⟨(x, a.1), a.2⟩ + β * ∑ x', v x' * P ⟨(x, a.1), a.2⟩ x') := by
  rw [satisfiesBellman_iff_bellmanOp_eq (isRegular_mdpPolicyOp r hβ0 hP0 hΓ).hasBellmanSup,
    funext_iff]
  exact forall_congr' fun x ↦ by rw [bellmanOp_mdpPolicyOp_apply r hβ0 hP0 hΓ v x, eq_comm]

/-- Contraction property of the MDP Bellman operator in the supremum metric on `X → ℝ`. -/
theorem contractingWith_bellmanOp_mdpPolicyOp (hΓ : ∀ x, (Γ x).Nonempty) (hβ1 : β < 1)
    (hP1 : ∀ g, ∑ x', P g x' = 1) : ContractingWith ⟨β, hβ0⟩
      (bellmanOp (mdpPolicyOp r hβ0 hP0) (isRegular_mdpPolicyOp r hβ0 hP0 hΓ).hasBellmanSup) := by
  have hReg := isRegular_mdpPolicyOp r hβ0 hP0 hΓ
  let B := bellmanOp (mdpPolicyOp r hβ0 hP0) hReg.hasBellmanSup
  have hsub : ∀ u w : X → ℝ, ∀ x : X, B u x - B w x ≤ β * dist u w := fun u w x ↦ by
    obtain ⟨s, hs⟩ := isRegular_iff.mp hReg u
    have hlip : dist (mdpPolicyOp r hβ0 hP0 s u) (mdpPolicyOp r hβ0 hP0 s w) ≤ β * dist u w :=
      (contractingWith_mdpPolicyOp r hβ0 hP0 hβ1 hP1 s).2.dist_le_mul u w
    have hpt : |mdpPolicyOp r hβ0 hP0 s u x - mdpPolicyOp r hβ0 hP0 s w x| ≤ β * dist u w := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ x).trans hlip
    have hBw := le_bellmanOp (mdpPolicyOp r hβ0 hP0) hReg.hasBellmanSup w s x
    rw [← (apply_eq_bellmanOp_iff_isGreedy hReg.hasBellmanSup u s).mpr hs]
    linarith [(le_abs_self _).trans hpt]
  refine ⟨Subtype.mk_lt_mk.mpr hβ1, LipschitzWith.of_dist_le_mul fun u w ↦ ?_⟩
  change dist (B u) (B w) ≤ β * dist u w
  rw [dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)]; intro x
  have hwu := hsub w u x; rw [dist_comm] at hwu; rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, hsub u w x⟩

/-- Pointwise statewise maximization characterization of policy optimality in a finite MDP. -/
theorem isOptimalPolicy_mdpPolicyOp_iff (hβ1 : β < 1) (hP1 : ∀ g, ∑ x', P g x' = 1)
    (s : MDPPolicy Γ) :
    IsOptimalPolicy (mdpPolicyOp r hβ0 hP0) (isWellPosed_mdpPolicyOp r hβ0 hP0 hβ1 hP1) s ↔
      ∀ x : X,
        policyValue (mdpPolicyOp r hβ0 hP0) (isWellPosed_mdpPolicyOp r hβ0 hP0 hβ1 hP1) s x =
          sSup (Set.range fun t : MDPPolicy Γ ↦ policyValue (mdpPolicyOp r hβ0 hP0)
            (isWellPosed_mdpPolicyOp r hβ0 hP0 hβ1 hP1) t x) := by
  rw [isOptimalPolicy_iff_forall_le]
  exact ⟨fun hs x ↦ (csSup_range_eq_of_forall_le s fun t ↦ hs t x).symm,
    fun hs t x ↦ hs x ▸ le_csSup (Set.finite_range _).bddAbove ⟨t, rfl⟩⟩

/-- Every finite discounted MDP (`0 ≤ β < 1`) satisfies the fundamental ADP optimality
properties. -/
theorem fundamentalOptimalityHolds_mdpPolicyOp (hΓ : ∀ x, (Γ x).Nonempty) (hβ1 : β < 1)
    (hP1 : ∀ g, ∑ x', P g x' = 1) : FundamentalOptimalityHolds (mdpPolicyOp r hβ0 hP0)
      (isWellPosed_mdpPolicyOp r hβ0 hP0 hβ1 hP1) := by
  have hReg := isRegular_mdpPolicyOp r hβ0 hP0 hΓ
  have hOS := isADPOrderStable_mdpPolicyOp r hβ0 hP0 hβ1 hP1
  have hWP := isWellPosed_mdpPolicyOp r hβ0 hP0 hβ1 hP1
  have hB_con := contractingWith_bellmanOp_mdpPolicyOp r hβ0 hP0 hΓ hβ1 hP1
  let vStar : X → ℝ := ContractingWith.fixedPoint _ hB_con
  have hvStar_fix : bellmanOp (mdpPolicyOp r hβ0 hP0) hReg.hasBellmanSup vStar = vStar :=
    hB_con.fixedPoint_isFixedPt
  obtain ⟨sStar, hsStar⟩ := isRegular_iff.mp hReg vStar
  refine fundamentalOptimalityHolds_of_isGreatest_of_satisfiesBellman_iff hWP
    ⟨mem_lifetimeValues_iff.mpr ⟨sStar, ((apply_eq_bellmanOp_iff_isGreedy hReg.hasBellmanSup
        vStar sStar).mpr hsStar).trans hvStar_fix⟩, fun v hv ↦ by
      obtain ⟨t, htv⟩ := mem_lifetimeValues_iff.mp hv
      exact (eq_policyValue_of_fixed hWP htv).trans_le (hOS.isDownwardStable.policyValue_le hWP
        ((le_bellmanOp (mdpPolicyOp r hβ0 hP0) hReg.hasBellmanSup vStar t).trans_eq hvStar_fix))⟩
    fun v ↦ (satisfiesBellman_iff_bellmanOp_eq hReg.hasBellmanSup).trans
      ⟨fun hv ↦ hB_con.fixedPoint_unique hv, fun hv ↦ hv ▸ hvStar_fix⟩

/-- Every finite discounted MDP (`0 ≤ β < 1`) satisfies Bellman's principle of optimality. -/
theorem bellmanOptimalityPrinciple_mdpPolicyOp (hΓ : ∀ x, (Γ x).Nonempty) (hβ1 : β < 1)
    (hP1 : ∀ g, ∑ x', P g x' = 1) : BellmanOptimalityPrinciple (mdpPolicyOp r hβ0 hP0)
      (isWellPosed_mdpPolicyOp r hβ0 hP0 hβ1 hP1) :=
  (fundamentalOptimalityHolds_mdpPolicyOp r hβ0 hP0 hΓ hβ1 hP1).bellmanOptimalityPrinciple
end FiniteActions
end FiniteMDP

/-! ### 2. Risk-Sensitive Q-Learning -/

section RiskSensitiveQ
variable {X A : Type*} [Fintype X] {Γ : X → Set A}

/-- Strict positivity of $\sum_{x'} \exp(\theta u(x')) P(g, x')$ for any transition PMF `P`. -/
theorem riskSensitiveExpSum_pos {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x')
    (hP1 : ∀ g, ∑ x', P g x' = 1) (θ : ℝ) (u : X → ℝ) (g : FeasiblePair Γ) :
    0 < ∑ x', Real.exp (θ * u x') * P g x' := by
  have hex : ∃ x' : X, 0 < P g x' := by
    by_contra h; push Not at h; have h1 := hP1 g
    simp only [fun x' ↦ le_antisymm (h x') (hP0 g x'), Finset.sum_const_zero] at h1
    norm_num at h1
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x' _ ↦ mul_nonneg (Real.exp_pos _).le (hP0 g x'))
    ⟨x₀, Finset.mem_univ x₀, mul_pos (Real.exp_pos _) hx₀⟩

/-- Monotonicity of the entropic operator for all `θ ≠ 0` (both `θ > 0` and `θ < 0`). -/
theorem entropicExpectation_mono {β : ℝ} (hβ0 : 0 ≤ β) {θ : ℝ} (hθ : θ ≠ 0)
    {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x') (hP1 : ∀ g, ∑ x', P g x' = 1)
    {u₁ u₂ : X → ℝ} (hu : u₁ ≤ u₂) (g : FeasiblePair Γ) :
    (β / θ) * Real.log (∑ x', Real.exp (θ * u₁ x') * P g x') ≤
      (β / θ) * Real.log (∑ x', Real.exp (θ * u₂ x') * P g x') := by
  rcases hθ.lt_or_gt with hθ_neg | hθ_pos
  · exact mul_le_mul_of_nonpos_left (Real.log_le_log (riskSensitiveExpSum_pos hP0 hP1 θ u₂ g) <|
      Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hu x') hθ_neg.le)) (hP0 g x'))
      (div_nonpos_of_nonneg_of_nonpos hβ0 hθ_neg.le)
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (riskSensitiveExpSum_pos hP0 hP1 θ u₁ g) <|
      Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu x') hθ_pos.le)) (hP0 g x'))
      (div_nonneg hβ0 hθ_pos.le)

/-- Risk-sensitive Q-factor policy operator on `FeasiblePair Γ → ℝ` for `θ ≠ 0` and `0 ≤ β`. -/
noncomputable def riskSensitiveQOp (r : FeasiblePair Γ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    {θ : ℝ} (hθ : θ ≠ 0) {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x')
    (hP1 : ∀ g, ∑ x', P g x' = 1) : MDPPolicy Γ → (FeasiblePair Γ → ℝ) →o (FeasiblePair Γ → ℝ) :=
  fun s ↦
    { toFun := fun f g ↦
        r g + (β / θ) * Real.log (∑ x', Real.exp (θ * f ⟨(x', (s x').1), (s x').2⟩) * P g x')
      monotone' := fun _ _ hf g ↦ by
        dsimp only; exact add_le_add_right
          (entropicExpectation_mono hβ0 hθ hP0 hP1 (fun x' ↦ hf ⟨(x', (s x').1), (s x').2⟩) g) _ }

variable (r : FeasiblePair Γ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) {θ : ℝ} (hθ : θ ≠ 0)
  {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x') (hP1 : ∀ g, ∑ x', P g x' = 1)
theorem riskSensitiveQOp_def (s : MDPPolicy Γ) (f : FeasiblePair Γ → ℝ) :
    riskSensitiveQOp r hβ0 hθ hP0 hP1 s f = fun g ↦
      r g + (β / θ) * Real.log (∑ x', Real.exp (θ * f ⟨(x', (s x').1), (s x').2⟩) * P g x') := rfl
@[simp, grind =] theorem riskSensitiveQOp_apply (s : MDPPolicy Γ) (f : FeasiblePair Γ → ℝ)
    (g : FeasiblePair Γ) : riskSensitiveQOp r hβ0 hθ hP0 hP1 s f g =
      r g + (β / θ) * Real.log (∑ x', Real.exp (θ * f ⟨(x', (s x').1), (s x').2⟩) * P g x') := rfl

/-- Regularity of the risk-sensitive Q-learning ADP on `FeasiblePair Γ → ℝ` for all `θ ≠ 0`. -/
theorem isRegular_riskSensitiveQOp [Finite A] (hΓ : ∀ x, (Γ x).Nonempty) :
    IsRegular (riskSensitiveQOp r hβ0 hθ hP0 hP1) := isRegular_iff.mpr fun f ↦
  let ⟨s, hs⟩ := exists_argmax_mdpPolicy hΓ (fun x' a' ↦ f ⟨(x', a'.1), a'.2⟩)
  ⟨s, isGreedy_iff.mpr fun t g ↦ add_le_add_right
    (entropicExpectation_mono hβ0 hθ hP0 hP1 (fun x' ↦ hs x' (t x')) g) _⟩

/-- Equivalence between `SatisfiesBellman` for `riskSensitiveQOp` and the risk-sensitive Q-factor
Bellman equation for all `θ ≠ 0`. -/
theorem satisfiesBellman_riskSensitiveQOp_iff [Finite A] (hΓ : ∀ x, (Γ x).Nonempty)
    (f : FeasiblePair Γ → ℝ) : SatisfiesBellman (riskSensitiveQOp r hβ0 hθ hP0 hP1) f ↔
      ∀ g : FeasiblePair Γ, f g = r g + (β / θ) * Real.log (∑ x',
        Real.exp (θ * sSup (Set.range fun a' : Γ x' ↦ f ⟨(x', a'.1), a'.2⟩)) * P g x') := by
  obtain ⟨s, hs⟩ := exists_argmax_mdpPolicy hΓ (fun x' a' ↦ f ⟨(x', a'.1), a'.2⟩)
  rw [satisfiesBellman_iff_of_isGreedy (isRegular_riskSensitiveQOp r hβ0 hθ hP0 hP1 hΓ)
    (isGreedy_iff.mpr fun t g ↦ add_le_add_right
      (entropicExpectation_mono hβ0 hθ hP0 hP1 (fun x' ↦ hs x' (t x')) g) _), funext_iff]
  exact forall_congr' fun g ↦ by
    rw [riskSensitiveQOp_apply]
    simp only [fun x' ↦ (csSup_range_eq_of_forall_le (s x') (hs x')).symm]
end RiskSensitiveQ

/-! ### 3. Distributional Dynamic Programming and Well-Posedness -/

/-- Borel probability distributions on `ℝ` ordered by first-order stochastic dominance. -/
def StochDomLaw : Type := MeasureTheory.ProbabilityMeasure ℝ

namespace StochDomLaw
/-- Coercion from `StochDomLaw` to the underlying Borel `Measure ℝ`. -/
@[coe] def toMeasure (μ : StochDomLaw) : Measure ℝ := MeasureTheory.ProbabilityMeasure.toMeasure μ
/-- Coercion instance from `StochDomLaw` to `Measure ℝ`. -/
instance instCoeMeasure : Coe StochDomLaw (Measure ℝ) := ⟨toMeasure⟩
/-- Every `StochDomLaw` coerces to a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasure (μ : StochDomLaw) : IsProbabilityMeasure (μ : Measure ℝ) :=
  μ.prop
/-- Construct a `StochDomLaw` from `μ : Measure ℝ` with `[IsProbabilityMeasure μ]`. -/
def mk (μ : Measure ℝ) [IsProbabilityMeasure μ] : StochDomLaw := ⟨μ, inferInstance⟩
theorem mk_def (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    mk μ = (⟨μ, inferInstance⟩ : MeasureTheory.ProbabilityMeasure ℝ) := rfl
@[simp, grind =] theorem coe_mk (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((mk μ : StochDomLaw) : Measure ℝ) = μ := rfl
@[ext] theorem ext {μ ν : StochDomLaw} (h : (μ : Measure ℝ) = (ν : Measure ℝ)) : μ = ν :=
  MeasureTheory.ProbabilityMeasure.toMeasure_injective h

/-- First-order stochastic dominance partial order on `StochDomLaw`. -/
instance instPartialOrder : PartialOrder StochDomLaw where
  le μ ν := IsStochasticallyDominated (μ : Measure ℝ) (ν : Measure ℝ)
  le_refl μ := IsStochasticallyDominated.refl (μ : Measure ℝ)
  le_trans _ _ _ := IsStochasticallyDominated.trans
  le_antisymm μ ν hμν hνμ := ext <| Measure.eq_of_cdf_le_cdf_le _ _
    ((isStochasticallyDominated_iff_cdf_le _ _).mp hμν)
    ((isStochasticallyDominated_iff_cdf_le _ _).mp hνμ)

@[simp, grind =] theorem le_iff {μ ν : StochDomLaw} :
    μ ≤ ν ↔ IsStochasticallyDominated (μ : Measure ℝ) (ν : Measure ℝ) := Iff.rfl

/-- `StochDomLaw` is nontrivial (witnessed by Dirac masses at `0` and `1`). -/
instance instNontrivial : Nontrivial StochDomLaw :=
  ⟨mk (Measure.dirac 0), mk (Measure.dirac 1), fun h ↦ by
    have h0 := congrArg (fun μ : StochDomLaw ↦ (μ : Measure ℝ) {(0 : ℝ)}) h; simp at h0⟩

/-- Dirac mass ordering witness: `δ_0 ≤ δ_1` in `StochDomLaw`. -/
theorem mk_dirac_zero_le_one : mk (Measure.dirac 0) ≤ mk (Measure.dirac 1) :=
  le_iff.mpr (isStochasticallyDominated_dirac_of_le zero_le_one)

/-- Strictness witness for first-order stochastic dominance: `¬ (δ_1 ≤ δ_0)` in `StochDomLaw`. -/
theorem not_mk_dirac_one_le_zero : ¬ (mk (Measure.dirac 1) ≤ mk (Measure.dirac 0)) := fun h ↦ by
  have h0 := congrArg (fun μ : StochDomLaw ↦ (μ : Measure ℝ) {(0 : ℝ)})
    (le_antisymm h mk_dirac_zero_le_one); simp at h0
end StochDomLaw

section DistributionalDP
private lemma integrable_of_measurable_bddAbove_abs {μ : Measure ℝ} [IsFiniteMeasure μ]
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_bdd : BddAbove (Set.range fun g ↦ |h g|)) :
    Integrable h μ :=
  let ⟨C, hC⟩ := hh_bdd
  (integrable_const C).mono' hh_meas.aestronglyMeasurable
    (.of_forall fun g ↦ Real.norm_eq_abs (h g) ▸ hC ⟨g, rfl⟩)

/-- Increasing-bounded-measurable (`ibℝ`) characterization of the order on `X → StochDomLaw`. -/
theorem stochDomLaw_pi_le_iff_forall_integral_le {X : Type*} {η η' : X → StochDomLaw} :
    η ≤ η' ↔ ∀ (x : X) (h : ℝ → ℝ), Monotone h → Measurable h →
      BddAbove (Set.range fun g ↦ |h g|) →
        ∫ g, h g ∂(η x : Measure ℝ) ≤ ∫ g, h g ∂(η' x : Measure ℝ) := by
  refine ⟨fun hle x h hh_mono hh_meas hh_bdd ↦
    (StochDomLaw.le_iff.mp (hle x)).integral_le_of_monotone hh_mono hh_meas
      (integrable_of_measurable_bddAbove_abs hh_meas hh_bdd)
      (integrable_of_measurable_bddAbove_abs hh_meas hh_bdd),
    fun hint x ↦ StochDomLaw.le_iff.mpr <| isStochasticallyDominated_iff.mpr ⟨by simp, ?_⟩⟩
  intro U hU_meas hU_upper
  have hh_mono : Monotone (U.indicator (1 : ℝ → ℝ)) := fun g₁ g₂ hg ↦ by
    by_cases hg₁ : g₁ ∈ U
    · simp [hg₁, hU_upper hg hg₁]
    · by_cases hg₂ : g₂ ∈ U <;> simp [hg₁, hg₂]
  have hle := hint x (U.indicator 1) hh_mono (measurable_const.indicator hU_meas)
    ⟨1, Set.forall_mem_range.mpr fun g ↦ by by_cases hg : g ∈ U <;> simp [hg]⟩
  rw [integral_indicator_one hU_meas, integral_indicator_one hU_meas, measureReal_def,
    measureReal_def] at hle
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ U) (measure_ne_top _ U)).mp hle

variable {X A : Type*} [Fintype X] {Γ : X → Set A}

/-- Finite transition mixture of affine pushforwards of probability laws is a probability
measure. -/
theorem isProbabilityMeasure_distributionalMixture (r : FeasiblePair Γ → ℝ) (β : ℝ)
    {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x') (hP1 : ∀ g, ∑ x', P g x' = 1)
    (s : MDPPolicy Γ) (η : X → StochDomLaw) (x : X) :
    IsProbabilityMeasure (∑ x' : X, ENNReal.ofReal (P ⟨(x, (s x).1), (s x).2⟩ x') •
      (η x' : Measure ℝ).map (fun g ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g)) := by
  refine ⟨?_⟩
  have hf_meas : Measurable (fun g : ℝ ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g) := by fun_prop
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x' _ ↦ hP0 _ x'), hP1, ENNReal.ofReal_one]

/-- Distributional dynamic programming policy operator $D_\sigma : \mathcal{P}(\mathbb{R})^X \to
\mathcal{P}(\mathbb{R})^X$, bundled as an order-preserving map under stochastic dominance. -/
noncomputable def distributionalPolicyOp (r : FeasiblePair Γ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x') (hP1 : ∀ g, ∑ x', P g x' = 1) :
    MDPPolicy Γ → (X → StochDomLaw) →o (X → StochDomLaw) := fun s ↦
  { toFun := fun η x ↦
      let _ := isProbabilityMeasure_distributionalMixture r β hP0 hP1 s η x
      StochDomLaw.mk (∑ x' : X, ENNReal.ofReal (P ⟨(x, (s x).1), (s x).2⟩ x') •
        (η x' : Measure ℝ).map (fun g ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g))
    monotone' := fun η₁ η₂ hη x ↦ by
      classical
      rw [StochDomLaw.le_iff]; dsimp only; rw [StochDomLaw.coe_mk, StochDomLaw.coe_mk]
      suffices ∀ S : Finset X, IsStochasticallyDominated
          (∑ x' ∈ S, ENNReal.ofReal (P ⟨(x, (s x).1), (s x).2⟩ x') •
            (η₁ x' : Measure ℝ).map (fun g ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g))
          (∑ x' ∈ S, ENNReal.ofReal (P ⟨(x, (s x).1), (s x).2⟩ x') •
            (η₂ x' : Measure ℝ).map (fun g ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g)) from
        this Finset.univ
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (((StochDomLaw.le_iff.mp (hη a)).map
          (fun _ _ hg ↦ add_le_add_right (mul_le_mul_of_nonneg_left hg hβ0) _)
          (by fun_prop)).smul _).add ih }

variable (r : FeasiblePair Γ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
  {P : FeasiblePair Γ → X → ℝ} (hP0 : ∀ g x', 0 ≤ P g x') (hP1 : ∀ g, ∑ x', P g x' = 1)
theorem distributionalPolicyOp_def (s : MDPPolicy Γ) (η : X → StochDomLaw) (x : X) :
    (distributionalPolicyOp r hβ0 hP0 hP1 s η x : Measure ℝ) =
      ∑ x' : X, ENNReal.ofReal (P ⟨(x, (s x).1), (s x).2⟩ x') •
        (η x' : Measure ℝ).map (fun g ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g) := rfl
@[simp, grind =] theorem coe_distributionalPolicyOp_apply
    (s : MDPPolicy Γ) (η : X → StochDomLaw) (x : X) :
    (distributionalPolicyOp r hβ0 hP0 hP1 s η x : Measure ℝ) =
      ∑ x' : X, ENNReal.ofReal (P ⟨(x, (s x).1), (s x).2⟩ x') •
        (η x' : Measure ℝ).map (fun g ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g) := rfl

private lemma integral_distributionalMixture_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : MDPPolicy Γ) (η : X → StochDomLaw) (x : X) {f : ℝ → E} (C : ℝ)
    (hf_sm : ∀ μ : Measure ℝ, AEStronglyMeasurable f μ) (hf_bdd : ∀ g, ‖f g‖ ≤ C) :
    ∫ g, f g ∂(distributionalPolicyOp r hβ0 hP0 hP1 s η x : Measure ℝ) =
      ∑ x', P ⟨(x, (s x).1), (s x).2⟩ x' •
        ∫ g, f (r ⟨(x, (s x).1), (s x).2⟩ + β * g) ∂(η x' : Measure ℝ) := by
  have hf_meas : Measurable (fun g : ℝ ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g) := by fun_prop
  let μ : X → Measure ℝ := fun x' ↦
    (η x' : Measure ℝ).map (fun g ↦ r ⟨(x, (s x).1), (s x).2⟩ + β * g)
  let _ : ∀ x' : X, IsFiniteMeasure (μ x') := fun x' ↦ by
    have := (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable
      (μ := (η x' : Measure ℝ))).mpr inferInstance; infer_instance
  rw [coe_distributionalPolicyOp_apply, integral_finsetSum_measure fun x' _ ↦
    ((integrable_const C).mono' (hf_sm (μ x')) (.of_forall hf_bdd)).smul_measure
      ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hP0 _ x'),
    integral_map hf_meas.aemeasurable (hf_sm _)]

/-- Expectation identity for `distributionalPolicyOp` over bounded measurable `h : ℝ → ℝ`. -/
theorem integral_distributionalPolicyOp (s : MDPPolicy Γ) (η : X → StochDomLaw) (x : X)
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_bdd : BddAbove (Set.range fun g ↦ |h g|)) :
    ∫ g, h g ∂(distributionalPolicyOp r hβ0 hP0 hP1 s η x : Measure ℝ) =
      ∑ x', (∫ g, h (r ⟨(x, (s x).1), (s x).2⟩ + β * g) ∂(η x' : Measure ℝ)) *
        P ⟨(x, (s x).1), (s x).2⟩ x' := by
  obtain ⟨C, hC⟩ := hh_bdd
  rw [integral_distributionalMixture_aux r hβ0 hP0 hP1 s η x C
    (fun _ ↦ hh_meas.aestronglyMeasurable) (fun g ↦ Real.norm_eq_abs (h g) ▸ hC ⟨g, rfl⟩)]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma charFun_distributionalPolicyOp (s : MDPPolicy Γ) (η : X → StochDomLaw) (x : X)
    (t : ℝ) : charFun (distributionalPolicyOp r hβ0 hP0 hP1 s η x : Measure ℝ) t =
      Complex.exp (((t * r ⟨(x, (s x).1), (s x).2⟩ : ℝ) : ℂ) * Complex.I) *
        ∑ x' : X, (P ⟨(x, (s x).1), (s x).2⟩ x' : ℂ) * charFun (η x' : Measure ℝ) (β * t) := by
  have hexp_cont : Continuous (fun g : ℝ ↦ Complex.exp ((t : ℂ) * (g : ℂ) * Complex.I)) := by
    fun_prop
  rw [charFun_apply_real, integral_distributionalMixture_aux r hβ0 hP0 hP1 s η x 1
    (fun _ ↦ hexp_cont.aestronglyMeasurable) (fun g ↦ by
      rw [show (t : ℂ) * (g : ℂ) * Complex.I = ((t * g : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_; rw [Complex.real_smul, charFun_apply_real]
  simp_rw [show ∀ g : ℝ,
      Complex.exp ((t : ℂ) * ((r ⟨(x, (s x).1), (s x).2⟩ + β * g : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t * r ⟨(x, (s x).1), (s x).2⟩ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((β * t : ℝ) : ℂ) * (g : ℂ) * Complex.I) from fun g ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast; ring, integral_const_mul]; ring

private lemma distributionalPolicyOp_fixed_unique (hβ1 : β < 1) (s : MDPPolicy Γ)
    {η₁ η₂ : X → StochDomLaw} (h₁ : distributionalPolicyOp r hβ0 hP0 hP1 s η₁ = η₁)
    (h₂ : distributionalPolicyOp r hβ0 hP0 hP1 s η₂ = η₂) : η₁ = η₂ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Subsingleton.elim η₁ η₂
  · let d (y : X) (u : ℝ) : ℝ := ‖charFun (η₁ y : Measure ℝ) u - charFun (η₂ y : Measure ℝ) u‖
    let Δ (t : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x ↦ d x t
    have hΔ_step : ∀ t : ℝ, Δ t ≤ Δ (β * t) := fun t ↦
      Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ by
        let g : FeasiblePair Γ := ⟨(x, (s x).1), (s x).2⟩
        change ‖charFun (η₁ x : Measure ℝ) t - charFun (η₂ x : Measure ℝ) t‖ ≤ Δ (β * t)
        rw [← h₁, ← h₂, charFun_distributionalPolicyOp, charFun_distributionalPolicyOp,
          ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Finset.sum_sub_distrib]
        refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun x' _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, hP1 g, one_mul]))
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP0 g x')]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun y ↦ d y (β * t)) (Finset.mem_univ x')) (hP0 g x')
    have hΔ_iter : ∀ (t : ℝ) (k : ℕ), Δ t ≤ Δ (β ^ k * t) := fun t k ↦
      Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ', mul_assoc]; exact ih.trans (hΔ_step _)) k
    have hΔ_cont : Continuous Δ := Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦
      (continuous_charFun.sub continuous_charFun).norm
    have hΔ_zero : Δ 0 = 0 := le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by simp [d, charFun_zero])
      (let ⟨x₀⟩ := hX; (norm_nonneg _).trans <|
        Finset.le_sup' (f := fun y ↦ d y 0) (Finset.mem_univ x₀))
    ext x : 1; apply StochDomLaw.ext
    refine Measure.ext_of_charFun <| funext fun t ↦ sub_eq_zero.mp <| norm_eq_zero.mp ?_
    have hpow : Tendsto (fun k : ℕ ↦ β ^ k * t) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const t
    exact le_antisymm ((Finset.le_sup' (f := fun y ↦ d y t) (Finset.mem_univ x)).trans
      (ge_of_tendsto' (hΔ_zero ▸ (hΔ_cont.tendsto 0).comp hpow) (hΔ_iter t))) (norm_nonneg _)

private lemma exists_fixed_distributionalPolicyOp (hβ1 : β < 1) (s : MDPPolicy Γ) :
    ∃ η : X → StochDomLaw, distributionalPolicyOp r hβ0 hP0 hP1 s η = η := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨isEmptyElim, Subsingleton.elim _ _⟩
  · have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩; let K : ℝ≥0 := ⟨β, hβ0⟩
    have : Nonempty (TauCeti.WassersteinSpace 1 ℝ) :=
      ⟨TauCeti.WassersteinSpace.mk ⟨Measure.dirac (0 : ℝ), inferInstance⟩
        (TauCeti.hasFiniteMoment_dirac 1 (0 : ℝ))⟩
    let aff (x : X) (g : ℝ) : ℝ := r ⟨(x, (s x).1), (s x).2⟩ + β * g
    have haff_meas (x : X) : Measurable (aff x) := by dsimp only [aff]; fun_prop
    have haff_lip (x : X) : LipschitzWith K (aff x) := LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
      change dist (aff x g₁) (aff x g₂) ≤ β * dist g₁ g₂; dsimp only [aff]
      rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
        abs_of_nonneg hβ0]
    let wt (x x' : X) : ℝ≥0∞ := ENNReal.ofReal (P ⟨(x, (s x).1), (s x).2⟩ x')
    have hwt_sum (x : X) : ∑ x', wt x x' = 1 := by
      dsimp only [wt]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x' _ ↦ hP0 _ x'), hP1, ENNReal.ofReal_one]
    have hW_sum (x : X) (μ₁ μ₂ : X → Measure ℝ) :
        TauCeti.wassersteinEDist 1 (∑ x', wt x x' • μ₁ x') (∑ x', wt x x' • μ₂ x') ≤
          ∑ x', wt x x' * TauCeti.wassersteinEDist 1 (μ₁ x') (μ₂ x') := by
      simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using
        TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (p := 1) measurable_edist one_ne_zero
          ENNReal.one_ne_top Finset.univ (a := wt x) (fun _ _ ↦ ENNReal.ofReal_ne_top) μ₁ μ₂
    let M (w : X → TauCeti.WassersteinSpace 1 ℝ) (x' : X) : Measure ℝ :=
      (w x' : ProbabilityMeasure ℝ)
    let mixMeas (w : X → TauCeti.WassersteinSpace 1 ℝ) (x : X) : Measure ℝ :=
      ∑ x' : X, wt x x' • (M w x').map (aff x)
    have hmix_prob (w : X → TauCeti.WassersteinSpace 1 ℝ) (x : X) :
        IsProbabilityMeasure (mixMeas w x) :=
      isProbabilityMeasure_distributionalMixture r β hP0 hP1 s
        (fun x' ↦ StochDomLaw.mk (M w x')) x
    have hmix_mom (w : X → TauCeti.WassersteinSpace 1 ℝ) (x : X) :
        TauCeti.HasFiniteMoment 1 (mixMeas w x) := by
      let _ := hmix_prob w x
      rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist (0 : ℝ)]
      refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun x' _ ↦ ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top ?_) (by
          rw [show Measure.dirac (0 : ℝ) = ∑ x', wt x x' • Measure.dirac 0 by
            rw [← Finset.sum_smul, hwt_sum x, one_smul]]; exact hW_sum x _ _)
      let _ : IsProbabilityMeasure ((M w x').map (aff x)) :=
        (Measure.isProbabilityMeasure_map_iff (haff_meas x).aemeasurable).mpr inferInstance
      exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top
        measurable_edist (0 : ℝ) _).mp ((TauCeti.WassersteinSpace.hasFiniteMoment (w x')).map
          (fun _ ↦ measurable_edist_right) (haff_meas x) (haff_lip x))
    let WOp (w : X → TauCeti.WassersteinSpace 1 ℝ) (x : X) : TauCeti.WassersteinSpace 1 ℝ :=
      TauCeti.WassersteinSpace.mk ⟨mixMeas w x, hmix_prob w x⟩ (hmix_mom w x)
    have hWOp_meas (w : X → TauCeti.WassersteinSpace 1 ℝ) (x : X) :
        ((WOp w x : ProbabilityMeasure ℝ) : Measure ℝ) = mixMeas w x :=
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
    have hWOp_con : ContractingWith K WOp := ⟨Subtype.mk_lt_mk.mpr hβ1, fun w₁ w₂ ↦ by
      rw [edist_pi_def]; refine Finset.sup_le fun x _ ↦ ?_
      rw [TauCeti.WassersteinSpace.edist_def, hWOp_meas w₁ x, hWOp_meas w₂ x]
      refine (hW_sum x _ _).trans ((Finset.sum_le_sum fun x' _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, hwt_sum x, one_mul]))
      have hm := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist (haff_meas x)
        (haff_lip x) (M w₁ x') (M w₂ x')
      have hp : TauCeti.wassersteinEDist 1 (M w₁ x') (M w₂ x') ≤ edist w₁ w₂ :=
        TauCeti.WassersteinSpace.edist_def (w₁ x') (w₂ x') ▸ edist_le_pi_edist w₁ w₂ x'
      gcongr; exact hm.trans (by gcongr)⟩
    let wStar := ContractingWith.fixedPoint WOp hWOp_con
    refine ⟨fun x ↦ StochDomLaw.mk (M wStar x), ?_⟩; ext x : 1; apply StochDomLaw.ext
    have hx := (hWOp_meas wStar x).symm.trans
      (congrArg (fun w ↦ M w x) hWOp_con.fixedPoint_isFixedPt)
    simpa only [M, mixMeas, wt, aff, coe_distributionalPolicyOp_apply,
      StochDomLaw.coe_mk] using hx

/-- Well-posedness of `distributionalPolicyOp` on `X → StochDomLaw` across all Borel probability
laws on `ℝ` for `[Fintype X]` and `0 ≤ β < 1`. -/
theorem isWellPosed_distributionalPolicyOp (hβ1 : β < 1) :
    IsWellPosed (distributionalPolicyOp r hβ0 hP0 hP1) := isWellPosed_iff.mpr fun s ↦
  let ⟨η, hη⟩ := exists_fixed_distributionalPolicyOp r hβ0 hP0 hP1 hβ1 s
  ⟨η, hη, fun _ hη' ↦ distributionalPolicyOp_fixed_unique r hβ0 hP0 hP1 hβ1 s hη' hη⟩
end DistributionalDP

end Papers.arxiv_2308_02148
