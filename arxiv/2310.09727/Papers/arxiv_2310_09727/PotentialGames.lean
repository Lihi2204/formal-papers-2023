module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, Ruida Zhou, P. R.
   Kumar, Shahin Shahrampour, "Provably Fast Convergence of Independent Natural Policy Gradient
   for Markov Potential Games", arXiv:2310.09727 (v2), https://arxiv.org/abs/2310.09727v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2310_09727.Defs
public import Papers.arxiv_2310_09727.RatioBounds

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Independent Natural Policy Gradient for Static Potential Games

This module formalizes the convergence theory and structural characterizations for static
potential games in `arXiv:2310.09727v2`:

* Static product policy profiles (`StaticPolicy`), multilinear expected rewards
  (`staticExpectedReward`), expected potentials (`staticExpectedPotential`), marginalized
  rewards (`staticMarginalReward`), static Nash-equilibrium gaps (`staticNeGap`), and the
  embedding into single-state discounted stochastic games (`staticToStochasticGame`).
* Total-variation Lipschitz continuity of marginalized rewards
  (`abs_staticMarginalReward_sub_le_two_mul_pmfTvDist`,
  `norm_staticMarginalReward_sub_le_two_mul_pmfTvDist`).
* Independent natural policy gradient updates (`pgNpgStep`, `pgNpgTrajectory`) and the
  one-step potential ascent lower bound (`staticExpectedPotential_pgNpgStep_sub_ge`) via hybrid
  strategy telescoping, AM-GM, Pinsker's inequality, product KL tensorization, and the Jeffreys
  identity.
* The step-size improvement function (`pgF`), its infinite-step limit (`pgFInfty`,
  `tendsto_pgF_atTop`), the multiplicative-weights contraction bound (`pgF_ge_pgFInfty_mul`),
  and the ergodic $O(1 / K)$ Nash-equilibrium gap bound (`pg_thm`).
* Linear-algebraic characterization and `Module.finrank` dimension formulas for the exact
  potential game reward function class (`potentialRewardClass`, `dummyRewardSubspace`,
  `finrank_dummyRewardSubspace`, `finrank_quotient_dummyRewardSubspace`).
* Parameterized $2 \times 2$ potential game payoffs (`appendixEMatrixPayoff`) with tunable
  suboptimality gap $\delta^*$ and a strictly interior non-equilibrium joint witness for
  `pg_thm` (`nonvacuity_pg_thm`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_09727

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ## Section 1: Static Games, Static Potential Games, and Stochastic Game Bridge -/

/-- Decentralized mixed-strategy profile $\pi = (\pi_i)_{i \in \iota} \in \prod_i \Delta(A_i)$
in a static normal-form game. -/
abbrev StaticPolicy (ι : Type*) (A : ι → Type*) : Type _ := ∀ i : ι, PMF (A i)

section StaticSetup

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Expected immediate reward $r_i(\pi) = \mathbb{E}_{\boldsymbol{a} \sim \pi}[r_i(\boldsymbol{a})]$
of agent $i$ under product policy $\pi$. -/
noncomputable def staticExpectedReward (r : ι → JointAction A → ℝ) (i : ι)
    (π : StaticPolicy ι A) : ℝ :=
  GameTheory.multilinearPayoff r i (fun j a ↦ (π j a).toReal)

/-- Definitional unfolding of `staticExpectedReward`. -/
theorem staticExpectedReward_def (r : ι → JointAction A → ℝ) (i : ι) (π : StaticPolicy ι A) :
    staticExpectedReward r i π =
      GameTheory.multilinearPayoff r i (fun j a ↦ (π j a).toReal) := by rfl

/-- Product-`PMF` summation formula for `staticExpectedReward`. -/
theorem staticExpectedReward_eq_sum [DecidableEq ι] (r : ι → JointAction A → ℝ) (i : ι)
    (π : StaticPolicy ι A) :
    staticExpectedReward r i π = ∑ a : JointAction A, (PMF.pi π a).toReal * r i a := by
  rw [staticExpectedReward_def, GameTheory.multilinearPayoff_def]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [PMF.pi_apply, ENNReal.toReal_prod]

/-- Expected potential $\phi(\pi) = \mathbb{E}_{\boldsymbol{a} \sim \pi}[\phi(\boldsymbol{a})]$
under a static product policy $\pi$. -/
noncomputable def staticExpectedPotential (φ : JointAction A → ℝ) (π : StaticPolicy ι A) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∑ a : JointAction A, (PMF.pi π a).toReal * φ a

/-- Explicit summation formula for `staticExpectedPotential`. -/
theorem staticExpectedPotential_def [DecidableEq ι] (φ : JointAction A → ℝ)
    (π : StaticPolicy ι A) :
    staticExpectedPotential φ π = ∑ a : JointAction A, (PMF.pi π a).toReal * φ a := by
  dsimp only [staticExpectedPotential]
  exact congrArg (fun inst : Fintype (JointAction A) ↦
    @Finset.sum (JointAction A) ℝ _ (@Finset.univ _ inst)
      (fun a ↦ (PMF.pi π a).toReal * φ a)) (Subsingleton.elim _ _)

/-- Nonnegativity of `staticExpectedPotential` when $\phi \ge 0$ pointwise. -/
theorem staticExpectedPotential_nonneg {φ : JointAction A → ℝ} (hφ : ∀ a, 0 ≤ φ a)
    (π : StaticPolicy ι A) : 0 ≤ staticExpectedPotential φ π := by
  classical
  rw [staticExpectedPotential_def]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hφ a)

/-- Upper bound `staticExpectedPotential φ π ≤ φ_max` when $\phi \le \phi_{\max}$ pointwise. -/
theorem staticExpectedPotential_le {φ : JointAction A → ℝ} {φ_max : ℝ}
    (hφ : ∀ a, φ a ≤ φ_max) (π : StaticPolicy ι A) : staticExpectedPotential φ π ≤ φ_max := by
  classical
  rw [staticExpectedPotential_def]
  calc ∑ a : JointAction A, (PMF.pi π a).toReal * φ a
      ≤ ∑ a : JointAction A, (PMF.pi π a).toReal * φ_max :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hφ a) ENNReal.toReal_nonneg
    _ = (∑ a : JointAction A, (PMF.pi π a).toReal) * φ_max := (Finset.sum_mul _ _ _).symm
    _ = φ_max := by rw [PMF.sum_toReal_eq_one, one_mul]

/-- Unilateral mixed-strategy deviations preserve exact potential differences in expectation. -/
theorem IsExactPotential.staticExpectedReward_update_sub_eq [DecidableEq ι]
    {r : ι → JointAction A → ℝ} {φ : JointAction A → ℝ} (hpot : GameTheory.IsExactPotential r φ)
    (π : StaticPolicy ι A) (i : ι) (p : PMF (A i)) :
    staticExpectedReward r i (Function.update π i p) - staticExpectedReward r i π =
      staticExpectedPotential φ (Function.update π i p) - staticExpectedPotential φ π := by
  rw [staticExpectedReward_eq_sum, staticExpectedReward_eq_sum, staticExpectedPotential_def,
    staticExpectedPotential_def, sum_jointAction_pi_mul (Function.update π i p) i,
    sum_jointAction_pi_mul π i, sum_jointAction_pi_mul (Function.update π i p) i,
    sum_jointAction_pi_mul π i]
  simp only [Function.update_self, otherPMF_update_self, ← Finset.sum_sub_distrib, ← sub_mul]
  rcases isEmpty_or_nonempty (A i) with hE | ⟨⟨a₀⟩⟩
  · simp
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hconst : ∀ (ai : A i) (a_neg : OtherAction A i),
        (otherPMF π i a_neg).toReal * r i (insertAction ai a_neg) -
          (otherPMF π i a_neg).toReal * φ (insertAction ai a_neg) =
        (otherPMF π i a_neg).toReal *
          (r i (insertAction a₀ a_neg) - φ (insertAction a₀ a_neg)) := fun ai a_neg ↦ by
      have hup : insertAction ai a_neg = Function.update (insertAction a₀ a_neg) i ai := by
        rw [← insertAction_otherAction_eq_update, otherAction_insertAction]
      have hp := GameTheory.isExactPotential_iff.mp hpot (insertAction a₀ a_neg) i ai
      rw [← hup] at hp
      linarith [mul_sub (otherPMF π i a_neg).toReal (r i (insertAction ai a_neg))
          (r i (insertAction a₀ a_neg)),
        mul_sub (otherPMF π i a_neg).toReal (φ (insertAction ai a_neg))
          (φ (insertAction a₀ a_neg)), congrArg ((otherPMF π i a_neg).toReal * ·) hp]
    simp_rw [hconst]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
      PMF.sum_toReal_eq_one, sub_self, zero_mul]

/-- Marginalized reward $\bar{r}_i^\pi(a_i) = \mathbb{E}_{a_{-i} \sim \pi_{-i}}[r_i(a_i, a_{-i})]$
of agent $i$ at local action $a_i$. -/
noncomputable def staticMarginalReward [DecidableEq ι] (r : ι → JointAction A → ℝ) (i : ι)
    (π : StaticPolicy ι A) (ai : A i) : ℝ :=
  ∑ a_neg : OtherAction A i, (otherPMF π i a_neg).toReal * r i (insertAction ai a_neg)

/-- Definitional unfolding of `staticMarginalReward`. -/
theorem staticMarginalReward_def [DecidableEq ι] (r : ι → JointAction A → ℝ) (i : ι)
    (π : StaticPolicy ι A) (ai : A i) :
    staticMarginalReward r i π ai =
      ∑ a_neg : OtherAction A i, (otherPMF π i a_neg).toReal * r i (insertAction ai a_neg) := by
  rfl

/-- Updating agent $i$'s own policy leaves `staticMarginalReward r i` unchanged. -/
@[simp] theorem staticMarginalReward_update_self [DecidableEq ι] (r : ι → JointAction A → ℝ)
    (i : ι) (π : StaticPolicy ι A) (p : PMF (A i)) :
    staticMarginalReward r i (Function.update π i p) = staticMarginalReward r i π := by
  ext ai; simp [staticMarginalReward_def]

/-- Decomposition $r_i(\pi) = \langle \pi_i, \bar{r}_i^\pi \rangle$ via marginalized reward. -/
theorem staticExpectedReward_eq_sum_staticMarginalReward [DecidableEq ι]
    (r : ι → JointAction A → ℝ) (i : ι) (π : StaticPolicy ι A) :
    staticExpectedReward r i π =
      ∑ ai : A i, (π i ai).toReal * staticMarginalReward r i π ai := by
  rw [staticExpectedReward_eq_sum, sum_jointAction_pi_mul]; rfl

/-- Unilateral expected reward $r_i(p, \pi_{-i}) = \langle p, \bar{r}_i^\pi \rangle$. -/
theorem staticExpectedReward_update_eq_sum_staticMarginalReward [DecidableEq ι]
    (r : ι → JointAction A → ℝ) (i : ι) (π : StaticPolicy ι A) (p : PMF (A i)) :
    staticExpectedReward r i (Function.update π i p) =
      ∑ ai : A i, (p ai).toReal * staticMarginalReward r i π ai := by
  rw [staticExpectedReward_eq_sum_staticMarginalReward, Function.update_self,
    staticMarginalReward_update_self]

/-- Static Nash-equilibrium gap $\max_{i \in \iota} (\max_{a_i} \bar{r}_i^\pi(a_i) - r_i(\pi))$. -/
noncomputable def staticNeGap [DecidableEq ι] [Nonempty ι] [∀ i, Nonempty (A i)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι ↦ maxActionVal (staticMarginalReward r i π) - staticExpectedReward r i π)

/-- Definitional unfolding of `staticNeGap`. -/
theorem staticNeGap_def [DecidableEq ι] [Nonempty ι] [∀ i, Nonempty (A i)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) :
    staticNeGap r π = Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι ↦ maxActionVal (staticMarginalReward r i π) - staticExpectedReward r i π) := by
  rfl

/-- Every unilateral policy deviation gain is bounded above by `staticNeGap`. -/
theorem staticExpectedReward_update_sub_le_staticNeGap [DecidableEq ι] [Nonempty ι]
    [∀ i, Nonempty (A i)] (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) (i : ι)
    (p : PMF (A i)) :
    staticExpectedReward r i (Function.update π i p) - staticExpectedReward r i π ≤
      staticNeGap r π := by
  rw [staticExpectedReward_update_eq_sum_staticMarginalReward, staticNeGap_def]
  exact (sub_le_sub_right (sum_pmf_mul_le_maxActionVal p (staticMarginalReward r i π)) _).trans
    (Finset.le_sup' (fun j : ι ↦ maxActionVal (staticMarginalReward r j π) -
      staticExpectedReward r j π) (Finset.mem_univ i))

/-- Nonnegativity $0 \le \mathrm{NE\text{-}gap}(\pi)$ of the static Nash-equilibrium gap. -/
theorem staticNeGap_nonneg [DecidableEq ι] [Nonempty ι] [∀ i, Nonempty (A i)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) : 0 ≤ staticNeGap r π := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [Function.update_eq_self, sub_self] using
    staticExpectedReward_update_sub_le_staticNeGap r π i₀ (π i₀)

/-- `staticNeGap r π = 0` if and only if `π` is a Nash equilibrium of `staticExpectedReward r`. -/
theorem staticNeGap_eq_zero_iff_isNashEquilibrium [DecidableEq ι] [Nonempty ι]
    [∀ i, Nonempty (A i)] {r : ι → JointAction A → ℝ} {π : StaticPolicy ι A} :
    staticNeGap r π = 0 ↔ GameTheory.IsNashEquilibrium (staticExpectedReward r) π := by
  rw [GameTheory.isNashEquilibrium_iff]
  refine ⟨fun h0 i p ↦ by linarith [staticExpectedReward_update_sub_le_staticNeGap r π i p],
    fun hne ↦ le_antisymm ?_ (staticNeGap_nonneg r π)⟩
  rw [staticNeGap_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  obtain ⟨a_star, ha_star⟩ := exists_eq_maxActionVal (staticMarginalReward r i π)
  have hle := hne i (PMF.pure a_star)
  rw [staticExpectedReward_update_eq_sum_staticMarginalReward] at hle
  have hpure : ∑ ai : A i, (PMF.pure a_star ai).toReal * staticMarginalReward r i π ai =
      maxActionVal (staticMarginalReward r i π) := by
    classical simp [PMF.pure_apply, apply_ite ENNReal.toReal, ha_star]
  linarith

end StaticSetup

section StochasticBridge

/-- Embedding of a static normal-form game with rewards in $[0, 1]$ into a single-state
$\gamma$-discounted `StochasticGame` over `Unit`. -/
noncomputable def staticToStochasticGame {ι : Type*} {A : ι → Type*}
    (r : ι → JointAction A → ℝ) (hr_nonneg : ∀ i a, 0 ≤ r i a)
    (hr_le_one : ∀ i a, r i a ≤ 1) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1) :
    StochasticGame ι Unit A where
  P _ _ := PMF.pure ()
  r i _ a := r i a
  hr_nonneg i _ a := hr_nonneg i a
  hr_le_one i _ a := hr_le_one i a
  γ := γ
  hγ_pos := hγ_pos
  hγ_lt_one := hγ_lt_one
  ρ := PMF.pure ()

/-- Constant-state decentralized policy induced on `Unit` by a `StaticPolicy`. -/
def staticToDecentralizedPolicy {ι : Type*} {A : ι → Type*} (π : StaticPolicy ι A) :
    DecentralizedPolicy ι Unit A := fun i _ ↦ π i

/-- Definitional unfolding of `staticToDecentralizedPolicy`. -/
theorem staticToDecentralizedPolicy_def {ι : Type*} {A : ι → Type*} (π : StaticPolicy ι A) :
    staticToDecentralizedPolicy π = fun i _ ↦ π i := by rfl

/-- Evaluation of `staticToDecentralizedPolicy` at agent $i$ and state `u : Unit`. -/
@[simp] theorem staticToDecentralizedPolicy_apply {ι : Type*} {A : ι → Type*}
    (π : StaticPolicy ι A) (i : ι) (u : Unit) : staticToDecentralizedPolicy π i u = π i := by rfl

private theorem one_sub_mul_staticToStochasticGame_evalValueFn {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → JointAction A → ℝ)
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le_one : ∀ i a, r i a ≤ 1) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1) (g : JointAction A → ℝ)
    (π : DecentralizedPolicy ι Unit A) (u : Unit) :
    (1 - γ) * (staticToStochasticGame r hr_nonneg hr_le_one hγ_pos hγ_lt_one).evalValueFn
        (fun _ a ↦ g a) π u =
      ∑ a : JointAction A, (PMF.pi (fun i ↦ π i ()) a).toReal * g a := by
  cases u
  set M := staticToStochasticGame r hr_nonneg hr_le_one hγ_pos hγ_lt_one
  have hbell := M.evalValueFn_eq_bellman (fun _ a ↦ g a) π ()
  have hpure : ∀ a : JointAction A,
      ∑ s' : Unit, (M.P () a s').toReal * M.evalValueFn (fun _ a ↦ g a) π s' =
        M.evalValueFn (fun _ a ↦ g a) π () := fun _ ↦ by simp [M, staticToStochasticGame]
  simp_rw [hpure, mul_add] at hbell
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, jointPolicy_def, PMF.sum_toReal_eq_one,
    one_mul] at hbell
  change (1 - M.γ) * M.evalValueFn (fun _ a ↦ g a) π () = _
  linarith

/-- Rescaling `(staticToStochasticGame ...).expectedValueFn` by `1 - γ` recovers
`staticExpectedReward`. -/
theorem one_sub_mul_expectedValueFn_staticToStochasticGame {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → JointAction A → ℝ)
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le_one : ∀ i a, r i a ≤ 1) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1) (i : ι) (π : StaticPolicy ι A) :
    (1 - γ) * (staticToStochasticGame r hr_nonneg hr_le_one hγ_pos hγ_lt_one).expectedValueFn i
        (staticToDecentralizedPolicy π) =
      staticExpectedReward r i π := by
  classical
  set M := staticToStochasticGame r hr_nonneg hr_le_one hγ_pos hγ_lt_one
  have hρ : M.expectedValueFn i (staticToDecentralizedPolicy π) =
      M.evalValueFn (fun _ a ↦ r i a) (staticToDecentralizedPolicy π) () := by
    rw [StochasticGame.expectedValueFn_def]
    exact M.expectedEvalValueFn_pure (M.r i) () (staticToDecentralizedPolicy π)
  rw [hρ, staticExpectedReward_eq_sum]
  exact one_sub_mul_staticToStochasticGame_evalValueFn r hr_nonneg hr_le_one hγ_pos hγ_lt_one
    (r i) (staticToDecentralizedPolicy π) ()

/-- Every static exact potential game embeds as an `IsMarkovPotentialGame` via
`staticToStochasticGame`. -/
theorem IsExactPotential.isMarkovPotentialGame_staticToStochasticGame {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {r : ι → JointAction A → ℝ}
    {φ : JointAction A → ℝ} (hpot : GameTheory.IsExactPotential r φ)
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le_one : ∀ i a, r i a ≤ 1) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1) :
    (staticToStochasticGame r hr_nonneg hr_le_one hγ_pos hγ_lt_one).IsMarkovPotentialGame
      (fun _ a ↦ φ a) := by
  set M := staticToStochasticGame r hr_nonneg hr_le_one hγ_pos hγ_lt_one
  rw [StochasticGame.isMarkovPotentialGame_iff]
  intro i s π π'_i; cases s
  apply mul_left_cancel₀ (sub_pos.mpr hγ_lt_one).ne'
  have hrM : M.r i = fun _ a ↦ r i a := rfl
  rw [mul_sub, mul_sub, StochasticGame.valueFn_def, StochasticGame.valueFn_def,
    StochasticGame.potentialValue_def, StochasticGame.potentialValue_def, hrM,
    one_sub_mul_staticToStochasticGame_evalValueFn r hr_nonneg hr_le_one hγ_pos hγ_lt_one (r i),
    one_sub_mul_staticToStochasticGame_evalValueFn r hr_nonneg hr_le_one hγ_pos hγ_lt_one (r i),
    one_sub_mul_staticToStochasticGame_evalValueFn r hr_nonneg hr_le_one hγ_pos hγ_lt_one φ,
    one_sub_mul_staticToStochasticGame_evalValueFn r hr_nonneg hr_le_one hγ_pos hγ_lt_one φ]
  have hup : (fun j ↦ Function.update π i π'_i j ()) =
      Function.update (fun j ↦ π j ()) i (π'_i ()) := by
    ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  rw [hup, ← staticExpectedReward_eq_sum, ← staticExpectedReward_eq_sum,
    ← staticExpectedPotential_def, ← staticExpectedPotential_def]
  exact IsExactPotential.staticExpectedReward_update_sub_eq hpot (fun j ↦ π j ()) i (π'_i ())

end StochasticBridge

/-! ## Section 2: Total-Variation Lipschitz Smoothness of Marginalized Rewards -/

section TvSmoothness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)]

/-- Pointwise total-variation bound on the difference of marginalized rewards for bounded
payoffs $|r_i(\boldsymbol{a})| \le 1$. -/
theorem abs_staticMarginalReward_sub_le_two_mul_pmfTvDist {r : ι → JointAction A → ℝ}
    {i : ι} (hr : ∀ a, |r i a| ≤ 1) (π π' : StaticPolicy ι A) (ai : A i) :
    |staticMarginalReward r i π ai - staticMarginalReward r i π' ai| ≤
      2 * pmfTvDist (otherPMF π i) (otherPMF π' i) := by
  rw [staticMarginalReward_def, staticMarginalReward_def, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc |∑ a_neg : OtherAction A i,
          ((otherPMF π i a_neg).toReal - (otherPMF π' i a_neg).toReal) *
            r i (insertAction ai a_neg)|
      ≤ ∑ a_neg : OtherAction A i,
          |((otherPMF π i a_neg).toReal - (otherPMF π' i a_neg).toReal) *
            r i (insertAction ai a_neg)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a_neg : OtherAction A i,
          |(otherPMF π i a_neg).toReal - (otherPMF π' i a_neg).toReal| := by
        refine Finset.sum_le_sum fun a_neg _ ↦ ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hr (insertAction ai a_neg))
    _ = pmfL1Dist (otherPMF π i) (otherPMF π' i) := (pmfL1Dist_def _ _).symm
    _ = 2 * pmfTvDist (otherPMF π i) (otherPMF π' i) :=
        pmfL1Dist_eq_two_mul_pmfTvDist (otherPMF π i) (otherPMF π' i)

/-- Supremum-norm total-variation bound $\|\bar{r}_i^\pi - \bar{r}_i^{\pi'}\|_\infty \le
2\,\mathrm{TV}(\pi_{-i}, \pi'_{-i})$ for rewards in $[0, 1]$. -/
theorem norm_staticMarginalReward_sub_le_two_mul_pmfTvDist {r : ι → JointAction A → ℝ}
    {i : ι} (hr_nonneg : ∀ a, 0 ≤ r i a) (hr_le_one : ∀ a, r i a ≤ 1)
    (π π' : StaticPolicy ι A) :
    ‖staticMarginalReward r i π - staticMarginalReward r i π'‖ ≤
      2 * pmfTvDist (otherPMF π i) (otherPMF π' i) := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (pmfTvDist_nonneg _ _))]
  intro ai
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    abs_staticMarginalReward_sub_le_two_mul_pmfTvDist
      (fun a ↦ abs_le.mpr ⟨by linarith [hr_nonneg a], hr_le_one a⟩) π π' ai

end TvSmoothness

/-! ## Section 3: Independent Natural Policy Gradient Update and Potential Ascent -/

section NpgUpdate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)]

/-- One-step independent natural policy gradient (multiplicative-weights) update
$\pi_i^{k+1}(a_i) \propto \pi_i^k(a_i) \exp(\eta \bar{r}_i^k(a_i))$ for a static game. -/
noncomputable def pgNpgStep (r : ι → JointAction A → ℝ) (η : ℝ)
    (π : StaticPolicy ι A) : StaticPolicy ι A :=
  fun i ↦ expTiltPMF (π i) (staticMarginalReward r i π) η

/-- Definitional unfolding of `pgNpgStep`. -/
theorem pgNpgStep_def (r : ι → JointAction A → ℝ) (η : ℝ) (π : StaticPolicy ι A) :
    pgNpgStep r η π = fun i ↦ expTiltPMF (π i) (staticMarginalReward r i π) η := by rfl

/-- Agent-wise evaluation of `pgNpgStep`. -/
@[simp] theorem pgNpgStep_apply (r : ι → JointAction A → ℝ) (η : ℝ) (π : StaticPolicy ι A)
    (i : ι) : pgNpgStep r η π i = expTiltPMF (π i) (staticMarginalReward r i π) η := by rfl

/-- Trajectory $(\pi^k)_{k \in \mathbb{N}}$ generated by iterating `pgNpgStep` from initial
policy $\pi^0$ with learning rate $\eta$. -/
noncomputable def pgNpgTrajectory (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A)
    (η : ℝ) : ℕ → StaticPolicy ι A
  | 0 => π₀
  | k + 1 => pgNpgStep r η (pgNpgTrajectory r π₀ η k)

/-- Initial iterate of `pgNpgTrajectory` equals `π₀`. -/
@[simp] theorem pgNpgTrajectory_zero (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A)
    (η : ℝ) : pgNpgTrajectory r π₀ η 0 = π₀ := by rfl

/-- Successor iterate of `pgNpgTrajectory` applies `pgNpgStep`. -/
@[simp] theorem pgNpgTrajectory_succ (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A)
    (η : ℝ) (k : ℕ) :
    pgNpgTrajectory r π₀ η (k + 1) = pgNpgStep r η (pgNpgTrajectory r π₀ η k) := by rfl

/-- One-step potential improvement lower bound for independent natural policy gradient in a
static exact potential game:
$$\phi(\pi^{k+1}) - \phi(\pi^k) \ge (1 - \sqrt{n}\,\eta) \sum_{i \in \iota}
  \langle \pi_i^{k+1} - \pi_i^k, \bar{r}_i^k \rangle.$$ -/
theorem staticExpectedPotential_pgNpgStep_sub_ge [Nonempty ι] [∀ j, Nonempty (A j)]
    {r : ι → JointAction A → ℝ} {φ : JointAction A → ℝ}
    (hpot : GameTheory.IsExactPotential r φ)
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le_one : ∀ i a, r i a ≤ 1)
    (π : StaticPolicy ι A) {η : ℝ} (hη : 0 ≤ η) :
    (1 - Real.sqrt (Fintype.card ι : ℝ) * η) *
        ∑ i : ι, ∑ ai : A i,
          ((pgNpgStep r η π i ai).toReal - (π i ai).toReal) *
            staticMarginalReward r i π ai ≤
      staticExpectedPotential φ (pgNpgStep r η π) - staticExpectedPotential φ π := by
  set n := Fintype.card ι
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set s := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set π' := pgNpgStep r η π
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let hybrid : ℕ → StaticPolicy ι A := fun m j ↦ if (e j : ℕ) < m then π j else π' j
  have hhyb_zero : hybrid 0 = π' := by ext j a; simp [hybrid]
  have hhyb_n : hybrid n = π := by
    ext j a; have hj : (e j : ℕ) < n := (e j).isLt; simp [hybrid, hj]
  let π_tilde : ι → StaticPolicy ι A := fun i ↦ hybrid ((e i : ℕ) + 1)
  have hπ_tilde_self : ∀ i : ι, π_tilde i i = π i := fun i ↦ by simp [π_tilde, hybrid]
  have hhyb_upd : ∀ i : ι, hybrid (e i : ℕ) = Function.update (π_tilde i) i (π' i) := fun i ↦ by
    ext j a
    by_cases hji : j = i
    · subst hji; simp [hybrid]
    · have hne_val : (e j : ℕ) ≠ (e i : ℕ) := fun hval ↦ hji (e.injective (Fin.ext hval))
      have hlt_iff : (e j : ℕ) < (e i : ℕ) ↔ (e j : ℕ) < (e i : ℕ) + 1 := by omega
      simp [π_tilde, hybrid, Function.update_of_ne hji, hlt_iff]
  have htele : staticExpectedPotential φ π' - staticExpectedPotential φ π =
      ∑ i : ι, (staticExpectedPotential φ (Function.update (π_tilde i) i (π' i)) -
        staticExpectedPotential φ (π_tilde i)) := by
    have hrange := Finset.sum_range_sub' (fun m ↦ staticExpectedPotential φ (hybrid m)) n
    rw [hhyb_zero, hhyb_n] at hrange
    rw [← hrange, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hhyb_upd i]
  have hstep_eq : ∀ i : ι,
      staticExpectedPotential φ (Function.update (π_tilde i) i (π' i)) -
        staticExpectedPotential φ (π_tilde i) =
      (∑ ai : A i, ((π' i ai).toReal - (π i ai).toReal) *
          (staticMarginalReward r i (π_tilde i) ai - staticMarginalReward r i π ai)) +
        ∑ ai : A i, ((π' i ai).toReal - (π i ai).toReal) * staticMarginalReward r i π ai :=
    fun i ↦ by
      rw [← IsExactPotential.staticExpectedReward_update_sub_eq hpot,
        staticExpectedReward_update_eq_sum_staticMarginalReward,
        staticExpectedReward_eq_sum_staticMarginalReward (π := π_tilde i), hπ_tilde_self i,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htele]; simp_rw [hstep_eq]; rw [Finset.sum_add_distrib]
  set E : ι → ℝ := fun i ↦ ∑ ai : A i, ((π' i ai).toReal - (π i ai).toReal) *
    (staticMarginalReward r i (π_tilde i) ai - staticMarginalReward r i π ai)
  set S : ℝ := ∑ i : ι, ∑ ai : A i,
    ((π' i ai).toReal - (π i ai).toReal) * staticMarginalReward r i π ai
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ expTiltPMF_expectation_sub_nonneg hη
  have hE_amgm : ∀ i : ι, |E i| ≤
      (2 / s) * pmfTvDist (otherPMF π i) (otherPMF (π_tilde i) i) ^ 2 +
        (s / 2) * pmfL1Dist (π' i) (π i) ^ 2 := fun i ↦ by
    have habs_r : ∀ a, |r i a| ≤ 1 := fun a ↦
      abs_le.mpr ⟨by linarith [hr_nonneg i a], hr_le_one i a⟩
    set tv := pmfTvDist (otherPMF π i) (otherPMF (π_tilde i) i)
    set l1 := pmfL1Dist (π' i) (π i)
    have htv_comm : 2 * tv = 2 * pmfTvDist (otherPMF (π_tilde i) i) (otherPMF π i) := by
      dsimp only [tv]; rw [pmfTvDist_comm]
    have htv : |E i| ≤ 2 * tv * l1 := by
      calc |E i|
          ≤ ∑ ai : A i, |((π' i ai).toReal - (π i ai).toReal) *
              (staticMarginalReward r i (π_tilde i) ai - staticMarginalReward r i π ai)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ai : A i, |(π' i ai).toReal - (π i ai).toReal| * (2 * tv) := by
            refine Finset.sum_le_sum fun ai _ ↦ ?_
            rw [abs_mul, htv_comm]
            exact mul_le_mul_of_nonneg_left
              (abs_staticMarginalReward_sub_le_two_mul_pmfTvDist habs_r (π_tilde i) π ai)
              (abs_nonneg _)
        _ = 2 * tv * l1 := by rw [← Finset.sum_mul, ← pmfL1Dist_def]; ring
    have hamgm : 2 * tv * l1 ≤ (2 / s) * tv ^ 2 + (s / 2) * l1 ^ 2 := by
      have hsq : 0 ≤ ((2 / s) * tv ^ 2 + (s / 2) * l1 ^ 2 - 2 * tv * l1) * (2 * s) := by
        have hid : ((2 / s) * tv ^ 2 + (s / 2) * l1 ^ 2 - 2 * tv * l1) * (2 * s) =
            (2 * tv - s * l1) ^ 2 := by field_simp [hs_pos.ne']; ring
        rw [hid]; exact sq_nonneg _
      have h2s : 0 < 2 * s := by positivity
      nlinarith
    exact htv.trans hamgm
  have hkl_other : ∀ i : ι,
      (2 / s) * pmfTvDist (otherPMF π i) (otherPMF (π_tilde i) i) ^ 2 ≤
        (1 / s) * ∑ j : ι, (pmfKlDiv (π j) (π' j)).toReal := fun i ↦ by
    rw [otherPMF_def, otherPMF_def]
    have hsub := toReal_pmfKlDiv_pi_subset_le
      (fun j : {j : ι // j ≠ i} ↦ π j.1) (fun j ↦ π' j.1) (fun j ↦ π_tilde i j.1)
      (fun j ↦ by dsimp only [π_tilde, hybrid]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])
      (fun j ↦ pmfKlDiv_expTiltPMF_symm_ne_top (π j.1) (staticMarginalReward r j.1 π) η)
    have hpinsk := pmfTvDist_sq_le_half_pmfKlDiv hsub.1
    have hsum_le : (∑ j : {j : ι // j ≠ i}, (pmfKlDiv (π j.1) (π' j.1)).toReal) ≤
        ∑ j : ι, (pmfKlDiv (π j) (π' j)).toReal := by
      rw [← Finset.sum_image (f := fun j : ι ↦ (pmfKlDiv (π j) (π' j)).toReal)
        (fun _ _ _ _ h ↦ Subtype.val_injective h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    have h2 : 2 * pmfTvDist (PMF.pi fun j : {j : ι // j ≠ i} ↦ π j.1)
          (PMF.pi fun j : {j : ι // j ≠ i} ↦ π_tilde i j.1) ^ 2 ≤
        ∑ j : ι, (pmfKlDiv (π j) (π' j)).toReal := by linarith [hsub.2]
    have hmul := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hs_pos).le
    linarith [show (1 / s) * (2 * pmfTvDist (PMF.pi fun j : {j : ι // j ≠ i} ↦ π j.1)
        (PMF.pi fun j : {j : ι // j ≠ i} ↦ π_tilde i j.1) ^ 2) =
      (2 / s) * pmfTvDist (PMF.pi fun j : {j : ι // j ≠ i} ↦ π j.1)
        (PMF.pi fun j : {j : ι // j ≠ i} ↦ π_tilde i j.1) ^ 2 by ring]
  have hkl_self : ∀ i : ι,
      (s / 2) * pmfL1Dist (π' i) (π i) ^ 2 ≤ s * (pmfKlDiv (π' i) (π i)).toReal := fun i ↦ by
    have hπ'i : π' i = expTiltPMF (π i) (staticMarginalReward r i π) η := pgNpgStep_apply r η π i
    rw [hπ'i]
    have hp := pmfL1Dist_sq_le_two_mul_pmfKlDiv
      (pmfKlDiv_expTiltPMF_ne_top (π i) (staticMarginalReward r i π) η)
    have hm := mul_le_mul_of_nonneg_left hp (half_pos hs_pos).le
    linarith
  have hE_sum : |∑ i : ι, E i| ≤ |η| * s * |S| := by
    have hns : (n : ℝ) * (1 / s) = s := by rw [← hs_sq]; field_simp [hs_pos.ne']
    have hjeff : (∑ j : ι, (pmfKlDiv (π j) (π' j)).toReal) +
        (∑ i : ι, (pmfKlDiv (π' i) (π i)).toReal) = η * S := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_comm]
      exact toReal_pmfKlDiv_expTiltPMF_add_symm (π i) (staticMarginalReward r i π) η
    calc |∑ i : ι, E i|
        ≤ ∑ i : ι, |E i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ((1 / s) * (∑ j : ι, (pmfKlDiv (π j) (π' j)).toReal) +
            s * (pmfKlDiv (π' i) (π i)).toReal) :=
          Finset.sum_le_sum fun i _ ↦ (hE_amgm i).trans (add_le_add (hkl_other i) (hkl_self i))
      _ = s * ((∑ j : ι, (pmfKlDiv (π j) (π' j)).toReal) +
            ∑ i : ι, (pmfKlDiv (π' i) (π i)).toReal) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← mul_assoc, hns, ← Finset.mul_sum, mul_add]
      _ = s * (η * S) := by rw [hjeff]
      _ ≤ |η| * s * |S| := by
          have habs := le_abs_self (s * (η * S))
          rw [abs_mul, abs_mul, abs_of_pos hs_pos] at habs
          linarith
  rw [abs_of_nonneg hη, abs_of_nonneg hS_nonneg] at hE_sum
  linarith [(abs_le.mp hE_sum).1]

/-- Monotonicity of `staticExpectedPotential` along `pgNpgStep` whenever
$0 \le \eta < 1 / \sqrt{n}$. -/
theorem staticExpectedPotential_le_pgNpgStep [Nonempty ι] [∀ j, Nonempty (A j)]
    {r : ι → JointAction A → ℝ} {φ : JointAction A → ℝ}
    (hpot : GameTheory.IsExactPotential r φ)
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le_one : ∀ i a, r i a ≤ 1)
    (π : StaticPolicy ι A) {η : ℝ} (hη : 0 ≤ η)
    (hη_lt : η < 1 / Real.sqrt (Fintype.card ι : ℝ)) :
    staticExpectedPotential φ π ≤ staticExpectedPotential φ (pgNpgStep r η π) := by
  have hs_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hcoef : 0 < 1 - Real.sqrt (Fintype.card ι : ℝ) * η := by
    have hmul : Real.sqrt (Fintype.card ι : ℝ) * η < 1 := by
      have := mul_lt_mul_of_pos_left hη_lt hs_pos
      rwa [mul_one_div_cancel hs_pos.ne'] at this
    linarith
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ ai : A i,
      ((pgNpgStep r η π i ai).toReal - (π i ai).toReal) * staticMarginalReward r i π ai :=
    Finset.sum_nonneg fun i _ ↦ expTiltPMF_expectation_sub_nonneg hη
  have hge := staticExpectedPotential_pgNpgStep_sub_ge hpot hr_nonneg hr_le_one π hη
  linarith [mul_nonneg hcoef.le hsum_nn]

end NpgUpdate

/-! ## Section 4: Auxiliary Improvement Function $f^k(\alpha)$ and $O(1 / K)$ Convergence -/

section Convergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)]

/-- Step-size improvement function
$f^\pi(\alpha) = \sum_{i \in \iota} \langle \pi_{i, \alpha} - \pi_i, \bar{r}_i^\pi \rangle$ for
tilted local policies $\pi_{i, \alpha} = \mathrm{expTiltPMF}(\pi_i, \bar{r}_i^\pi, \alpha)$. -/
noncomputable def pgF (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) (α : ℝ) : ℝ :=
  ∑ i : ι, ∑ ai : A i,
    ((expTiltPMF (π i) (staticMarginalReward r i π) α ai).toReal - (π i ai).toReal) *
      staticMarginalReward r i π ai

/-- Definitional unfolding of `pgF`. -/
theorem pgF_def (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) (α : ℝ) :
    pgF r π α = ∑ i : ι, ∑ ai : A i,
      ((expTiltPMF (π i) (staticMarginalReward r i π) α ai).toReal - (π i ai).toReal) *
        staticMarginalReward r i π ai := by rfl

/-- At zero step size $\alpha = 0$, `pgF r π 0 = 0`. -/
@[simp] theorem pgF_zero (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) : pgF r π 0 = 0 := by
  simp [pgF_def]

/-- For any nonnegative step size $\alpha \ge 0$, `0 ≤ pgF r π α`. -/
theorem pgF_nonneg [∀ j, Nonempty (A j)] (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A)
    {α : ℝ} (hα : 0 ≤ α) : 0 ≤ pgF r π α :=
  Finset.sum_nonneg fun _ _ ↦ expTiltPMF_expectation_sub_nonneg hα

/-- Infinite-step limit value
$f^\pi(\infty) = \sum_{i \in \iota} (\max_{a_i} \bar{r}_i^\pi(a_i) - r_i(\pi))$. -/
noncomputable def pgFInfty [∀ j, Nonempty (A j)] (r : ι → JointAction A → ℝ)
    (π : StaticPolicy ι A) : ℝ :=
  ∑ i : ι, (maxActionVal (staticMarginalReward r i π) - staticExpectedReward r i π)

/-- Definitional unfolding of `pgFInfty`. -/
theorem pgFInfty_def [∀ j, Nonempty (A j)] (r : ι → JointAction A → ℝ)
    (π : StaticPolicy ι A) :
    pgFInfty r π =
      ∑ i : ι, (maxActionVal (staticMarginalReward r i π) - staticExpectedReward r i π) := by rfl

/-- Nonnegativity $0 \le f^\pi(\infty)$ of `pgFInfty`. -/
theorem pgFInfty_nonneg [∀ j, Nonempty (A j)] (r : ι → JointAction A → ℝ)
    (π : StaticPolicy ι A) : 0 ≤ pgFInfty r π := by
  rw [pgFInfty_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [staticExpectedReward_eq_sum_staticMarginalReward]
  exact maxActionVal_sub_expectation_nonneg (π i) (staticMarginalReward r i π)

/-- Upper bound $\mathrm{NE\text{-}gap}(\pi) \le f^\pi(\infty)$ bounding the maximum player regret
by the sum of player regrets. -/
theorem staticNeGap_le_pgFInfty [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) :
    staticNeGap r π ≤ pgFInfty r π := by
  rw [staticNeGap_def, pgFInfty_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  refine Finset.single_le_sum
    (f := fun j : ι ↦ maxActionVal (staticMarginalReward r j π) - staticExpectedReward r j π)
    (fun j _ ↦ ?_) (Finset.mem_univ i)
  rw [staticExpectedReward_eq_sum_staticMarginalReward]
  exact maxActionVal_sub_expectation_nonneg (π j) (staticMarginalReward r j π)

/-- Minimum optimal-action probability mass across all agents at policy $\pi$. -/
noncomputable def pgBestActionMass [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i : ι ↦ bestActionMass (π i) (staticMarginalReward r i π))

/-- Definitional unfolding of `pgBestActionMass`. -/
theorem pgBestActionMass_def [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) :
    pgBestActionMass r π = Finset.univ.inf' Finset.univ_nonempty
      (fun i : ι ↦ bestActionMass (π i) (staticMarginalReward r i π)) := by rfl

/-- Agent-wise lower bound on `bestActionMass` by `pgBestActionMass`. -/
theorem pgBestActionMass_le [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) (i : ι) :
    pgBestActionMass r π ≤ bestActionMass (π i) (staticMarginalReward r i π) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Nonnegativity of `pgBestActionMass`. -/
theorem pgBestActionMass_nonneg [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) : 0 ≤ pgBestActionMass r π :=
  (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦
    bestActionMass_nonneg (π i) (staticMarginalReward r i π)

/-- Upper bound `pgBestActionMass r π ≤ 1`. -/
theorem pgBestActionMass_le_one [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) : pgBestActionMass r π ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (pgBestActionMass_le r π i₀).trans (bestActionMass_le_one (π i₀) _)

private lemma tendsto_sum_finset {X : Type*} (s : Finset X) {f : X → ℝ → ℝ} {g : X → ℝ}
    (h : ∀ x ∈ s, Filter.Tendsto (f x) Filter.atTop (nhds (g x))) :
    Filter.Tendsto (fun α : ℝ ↦ ∑ x ∈ s, f x α) Filter.atTop (nhds (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy))

/-- As $\alpha \to +\infty$, `pgF r π α` converges to `pgFInfty r π` whenever every agent puts
positive probability mass on its optimal action set (`0 < pgBestActionMass r π`). -/
theorem tendsto_pgF_atTop [Nonempty ι] [∀ j, Nonempty (A j)]
    {r : ι → JointAction A → ℝ} {π : StaticPolicy ι A} (hc : 0 < pgBestActionMass r π) :
    Filter.Tendsto (pgF r π) Filter.atTop (nhds (pgFInfty r π)) := by
  have hfun : pgF r π = fun α : ℝ ↦ ∑ i : ι,
      ((∑ ai : A i, (expTiltPMF (π i) (staticMarginalReward r i π) α ai).toReal *
          staticMarginalReward r i π ai) - staticExpectedReward r i π) := by
    ext α; rw [pgF_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [staticExpectedReward_eq_sum_staticMarginalReward, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  rw [hfun, pgFInfty_def]
  exact tendsto_sum_finset Finset.univ fun i _ ↦
    (tendsto_expTiltPMF_expectation_atTop (lt_of_lt_of_le hc (pgBestActionMass_le r π i))).sub
      tendsto_const_nhds

/-- Horizon-$K$ minimum optimal-action probability mass $c_K = \min_{0 \le k < K} c^k$ along
`pgNpgTrajectory` (equal to `0` when $K = 0$). -/
noncomputable def pgMinBestActionMass [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) (K : ℕ) : ℝ :=
  if hK : (Finset.range K).Nonempty then
    (Finset.range K).inf' hK (fun k ↦ pgBestActionMass r (pgNpgTrajectory r π₀ η k))
  else 0

/-- Definitional unfolding of `pgMinBestActionMass`. -/
theorem pgMinBestActionMass_def [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) (K : ℕ) :
    pgMinBestActionMass r π₀ η K =
      if hK : (Finset.range K).Nonempty then
        (Finset.range K).inf' hK (fun k ↦ pgBestActionMass r (pgNpgTrajectory r π₀ η k))
      else 0 := by rfl

/-- Trajectory-wide infimum optimal-action probability mass $c = \inf_{k \in \mathbb{N}} c^k$. -/
noncomputable def pgInfBestActionMass [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) : ℝ :=
  ⨅ k : ℕ, pgBestActionMass r (pgNpgTrajectory r π₀ η k)

/-- Definitional unfolding of `pgInfBestActionMass`. -/
theorem pgInfBestActionMass_def [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) :
    pgInfBestActionMass r π₀ η = ⨅ k : ℕ, pgBestActionMass r (pgNpgTrajectory r π₀ η k) := by rfl

private theorem bddBelow_range_pgBestActionMass [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) :
    BddBelow (Set.range fun k : ℕ ↦ pgBestActionMass r (pgNpgTrajectory r π₀ η k)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact pgBestActionMass_nonneg r _⟩

/-- Nonnegativity $0 \le c$ of `pgInfBestActionMass`. -/
theorem pgInfBestActionMass_nonneg [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) :
    0 ≤ pgInfBestActionMass r π₀ η :=
  le_ciInf fun k ↦ pgBestActionMass_nonneg r (pgNpgTrajectory r π₀ η k)

/-- Every iterate $c^k$ is bounded below by `pgInfBestActionMass`. -/
theorem pgInfBestActionMass_le_pgBestActionMass [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) (k : ℕ) :
    pgInfBestActionMass r π₀ η ≤ pgBestActionMass r (pgNpgTrajectory r π₀ η k) :=
  ciInf_le (bddBelow_range_pgBestActionMass r π₀ η) k

/-- Equivalence $c = \inf_{K \ge 1} c_K$ between `pgInfBestActionMass` and the infimum of
finite-horizon minima `pgMinBestActionMass`. -/
theorem pgInfBestActionMass_eq_iInf_pgMinBestActionMass [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) :
    pgInfBestActionMass r π₀ η =
      ⨅ K : {K : ℕ // 1 ≤ K}, pgMinBestActionMass r π₀ η K.1 := by
  let _ : Nonempty {K : ℕ // 1 ≤ K} := ⟨⟨1, le_rfl⟩⟩
  have hbdd : BddBelow (Set.range fun K : {K : ℕ // 1 ≤ K} ↦
      pgMinBestActionMass r π₀ η K.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨K, _⟩, rfl⟩; dsimp only; rw [pgMinBestActionMass_def]
    split_ifs with hne
    · exact (Finset.le_inf'_iff hne _).mpr fun _ _ ↦ pgBestActionMass_nonneg r _
    · exact le_rfl
  apply le_antisymm
  · refine le_ciInf fun ⟨K, hK⟩ ↦ ?_
    have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    dsimp only; rw [pgMinBestActionMass_def]; split_ifs
    exact (Finset.le_inf'_iff hne _).mpr fun k _ ↦
      pgInfBestActionMass_le_pgBestActionMass r π₀ η k
  · refine le_ciInf fun k ↦ ?_
    have hle := ciInf_le hbdd ⟨k + 1, by omega⟩
    have hne : (Finset.range (k + 1)).Nonempty := ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩
    refine hle.trans ?_
    dsimp only; rw [pgMinBestActionMass_def]; split_ifs
    exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- System-wide action suboptimality gap $\delta^\pi = \min_{i \in \iota} \delta_i^\pi$ across
all agents at policy $\pi$. -/
noncomputable def pgSuboptGap [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i : ι ↦ actionSuboptGap (staticMarginalReward r i π))

/-- Definitional unfolding of `pgSuboptGap`. -/
theorem pgSuboptGap_def [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) :
    pgSuboptGap r π = Finset.univ.inf' Finset.univ_nonempty
      (fun i : ι ↦ actionSuboptGap (staticMarginalReward r i π)) := by rfl

/-- Agent-wise lower bound on `actionSuboptGap` by `pgSuboptGap`. -/
theorem pgSuboptGap_le [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) (i : ι) :
    pgSuboptGap r π ≤ actionSuboptGap (staticMarginalReward r i π) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Nonnegativity of `pgSuboptGap`. -/
theorem pgSuboptGap_nonneg [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π : StaticPolicy ι A) : 0 ≤ pgSuboptGap r π :=
  (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦
    actionSuboptGap_nonneg (staticMarginalReward r i π)

/-- Minimal suboptimality gap $\delta_K = \min_{0 \le k < K} \delta^k$ over the first $K$
iterations of `pgNpgTrajectory` (equal to `0` when $K = 0$). -/
noncomputable def pgMinSuboptGap [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) (K : ℕ) : ℝ :=
  if hK : (Finset.range K).Nonempty then
    (Finset.range K).inf' hK (fun k ↦ pgSuboptGap r (pgNpgTrajectory r π₀ η k))
  else 0

/-- Definitional unfolding of `pgMinSuboptGap`. -/
theorem pgMinSuboptGap_def [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) (K : ℕ) :
    pgMinSuboptGap r π₀ η K =
      if hK : (Finset.range K).Nonempty then
        (Finset.range K).inf' hK (fun k ↦ pgSuboptGap r (pgNpgTrajectory r π₀ η k))
      else 0 := by rfl

/-- Nonnegativity of `pgMinSuboptGap`. -/
theorem pgMinSuboptGap_nonneg [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) (K : ℕ) :
    0 ≤ pgMinSuboptGap r π₀ η K := by
  rw [pgMinSuboptGap_def]
  split_ifs with hK
  · exact (Finset.le_inf'_iff hK _).mpr fun _ _ ↦ pgSuboptGap_nonneg r _
  · exact le_rfl

/-- Iterate lower bound `pgMinSuboptGap r π₀ η K ≤ pgSuboptGap r (pgNpgTrajectory r π₀ η k)`
for $k < K$. -/
theorem pgMinSuboptGap_le_of_lt [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) {K k : ℕ} (hk : k < K) :
    pgMinSuboptGap r π₀ η K ≤ pgSuboptGap r (pgNpgTrajectory r π₀ η k) := by
  have hmem : k ∈ Finset.range K := Finset.mem_range.mpr hk
  have hne : (Finset.range K).Nonempty := ⟨k, hmem⟩
  rw [pgMinSuboptGap_def]; split_ifs
  exact Finset.inf'_le _ hmem

/-- Lower bound relating `pgF` at step $k < K$ to its infinite-step limit `pgFInfty` via
`pgInfBestActionMass` ($c$) and `pgMinSuboptGap` ($\delta_K$):
$$f^k(\alpha) \ge f^k(\infty)\left(1 - \frac{1}{c(\exp(\alpha \delta_K) - 1) + 1}\right).$$ -/
theorem pgF_ge_pgFInfty_mul [Nonempty ι] [∀ j, Nonempty (A j)]
    (r : ι → JointAction A → ℝ) (π₀ : StaticPolicy ι A) (η : ℝ) {K k : ℕ}
    (hk : k < K) {α : ℝ} (hα : 0 < α) :
    pgFInfty r (pgNpgTrajectory r π₀ η k) *
        (1 - 1 / (pgInfBestActionMass r π₀ η *
          (Real.exp (α * pgMinSuboptGap r π₀ η K) - 1) + 1)) ≤
      pgF r (pgNpgTrajectory r π₀ η k) α := by
  set π_k := pgNpgTrajectory r π₀ η k
  rw [pgFInfty_def, Finset.sum_mul, pgF_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [staticExpectedReward_eq_sum_staticMarginalReward]
  exact expTiltPMF_expectation_sub_ge (π_k i) (staticMarginalReward r i π_k) hα.le
    (pgInfBestActionMass_nonneg r π₀ η)
    ((pgInfBestActionMass_le_pgBestActionMass r π₀ η k).trans (pgBestActionMass_le r π_k i))
    (pgMinSuboptGap_nonneg r π₀ η K)
    ((pgMinSuboptGap_le_of_lt r π₀ η hk).trans (pgSuboptGap_le r π_k i))

/-- Ergodic $O(1 / K)$ Nash-equilibrium gap convergence bound for independent natural policy
gradient in static exact potential games with learning rate $\eta = 1 / (2\sqrt{n})$:
$$\frac{1}{K}\sum_{k=0}^{K-1} \mathrm{NE\text{-}gap}(\pi^k) \le
  \frac{2\phi_{\max}}{K}\left(1 + \frac{2\sqrt{n}}{c\,\delta_K}\right).$$ -/
theorem pg_thm [Nonempty ι] [∀ j, Nonempty (A j)]
    {r : ι → JointAction A → ℝ} {φ : JointAction A → ℝ} {φ_max : ℝ}
    (hpot : GameTheory.IsExactPotential r φ)
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le_one : ∀ i a, r i a ≤ 1)
    (hφ_nonneg : ∀ a, 0 ≤ φ a) (hφ_le : ∀ a, φ a ≤ φ_max)
    (π₀ : StaticPolicy ι A) {K : ℕ} (hK : 1 ≤ K)
    {η : ℝ} (hη : η = 1 / (2 * Real.sqrt (Fintype.card ι : ℝ)))
    (hc : 0 < pgInfBestActionMass r π₀ η)
    (hδ : 0 < pgMinSuboptGap r π₀ η K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, staticNeGap r (pgNpgTrajectory r π₀ η k) ≤
      (2 * φ_max / (K : ℝ)) *
        (1 + 2 * Real.sqrt (Fintype.card ι : ℝ) /
          (pgInfBestActionMass r π₀ η * pgMinSuboptGap r π₀ η K)) := by
  set s := Real.sqrt (Fintype.card ι : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hη_pos : 0 < η := by rw [hη]; positivity
  set c := pgInfBestActionMass r π₀ η
  set δ_K := pgMinSuboptGap r π₀ η K
  set M_exp := 1 - 1 / (c * (Real.exp (η * δ_K) - 1) + 1)
  have hM_pos : 0 < M_exp := one_sub_inv_exp_pos hc (mul_pos hη_pos hδ)
  have hinv_le : 1 / M_exp ≤ 1 + 2 * s / (c * δ_K) := by
    have h1 := inv_one_sub_inv_exp_le hc (mul_pos hη_pos hδ)
    have h2 : 1 / (c * (η * δ_K)) = 2 * s / (c * δ_K) := by
      rw [hη]; field_simp [hc.ne', hδ.ne', hs_pos.ne']
    rwa [h2] at h1
  have hsη : 1 - s * η = 1 / 2 := by
    rw [hη]; field_simp [hs_pos.ne']; ring
  have hiter : ∀ k ∈ Finset.range K,
      staticNeGap r (pgNpgTrajectory r π₀ η k) ≤
        2 * (1 + 2 * s / (c * δ_K)) *
          (staticExpectedPotential φ (pgNpgTrajectory r π₀ η (k + 1)) -
            staticExpectedPotential φ (pgNpgTrajectory r π₀ η k)) := by
    intro k hk
    set π_k := pgNpgTrajectory r π₀ η k
    have h1 : staticNeGap r π_k ≤ pgFInfty r π_k := staticNeGap_le_pgFInfty r π_k
    have h2 : pgFInfty r π_k * M_exp ≤ pgF r π_k η :=
      pgF_ge_pgFInfty_mul r π₀ η (Finset.mem_range.mp hk) hη_pos
    have h3 : pgFInfty r π_k ≤ (1 / M_exp) * pgF r π_k η := by
      have := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hM_pos).le
      have hcancel : (1 / M_exp) * (pgFInfty r π_k * M_exp) = pgFInfty r π_k := by
        field_simp [hM_pos.ne']
      rwa [hcancel] at this
    have h4 : (1 / M_exp) * pgF r π_k η ≤ (1 + 2 * s / (c * δ_K)) * pgF r π_k η :=
      mul_le_mul_of_nonneg_right hinv_le (pgF_nonneg r π_k hη_pos.le)
    have h5 : (1 / 2 : ℝ) * pgF r π_k η ≤
        staticExpectedPotential φ (pgNpgTrajectory r π₀ η (k + 1)) -
          staticExpectedPotential φ π_k := by
      have hp := staticExpectedPotential_pgNpgStep_sub_ge hpot hr_nonneg hr_le_one π_k hη_pos.le
      simpa only [s, hsη, pgNpgTrajectory_succ, pgF_def, pgNpgStep_apply] using hp
    have hfactor_pos : 0 < 1 + 2 * s / (c * δ_K) := by positivity
    have h6 : (1 + 2 * s / (c * δ_K)) * pgF r π_k η ≤
        2 * (1 + 2 * s / (c * δ_K)) *
          (staticExpectedPotential φ (pgNpgTrajectory r π₀ η (k + 1)) -
            staticExpectedPotential φ π_k) := by
      have := mul_le_mul_of_nonneg_left h5 (mul_pos zero_lt_two hfactor_pos).le
      linarith
    exact h1.trans (h3.trans (h4.trans h6))
  have hsum_le : ∑ k ∈ Finset.range K, staticNeGap r (pgNpgTrajectory r π₀ η k) ≤
      2 * (1 + 2 * s / (c * δ_K)) * φ_max := by
    calc ∑ k ∈ Finset.range K, staticNeGap r (pgNpgTrajectory r π₀ η k)
        ≤ ∑ k ∈ Finset.range K, 2 * (1 + 2 * s / (c * δ_K)) *
            (staticExpectedPotential φ (pgNpgTrajectory r π₀ η (k + 1)) -
              staticExpectedPotential φ (pgNpgTrajectory r π₀ η k)) :=
          Finset.sum_le_sum hiter
      _ = 2 * (1 + 2 * s / (c * δ_K)) *
            (staticExpectedPotential φ (pgNpgTrajectory r π₀ η K) -
              staticExpectedPotential φ π₀) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub
            (fun k ↦ staticExpectedPotential φ (pgNpgTrajectory r π₀ η k)),
            pgNpgTrajectory_zero]
      _ ≤ 2 * (1 + 2 * s / (c * δ_K)) * φ_max := by
          have hdiff : staticExpectedPotential φ (pgNpgTrajectory r π₀ η K) -
              staticExpectedPotential φ π₀ ≤ φ_max := by
            linarith [staticExpectedPotential_le hφ_le (pgNpgTrajectory r π₀ η K),
              staticExpectedPotential_nonneg hφ_nonneg π₀]
          exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, staticNeGap r (pgNpgTrajectory r π₀ η k)
      ≤ (1 / (K : ℝ)) * (2 * (1 + 2 * s / (c * δ_K)) * φ_max) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hK_pos).le
    _ = (2 * φ_max / (K : ℝ)) * (1 + 2 * s / (c * δ_K)) := by ring

end Convergence

/-! ## Section 5: Linear-Algebraic Structure of the Potential Game Reward Class -/

section PotentialFunctionClass

/-- Affine class $\mathcal{R}_i(\phi) = \{\phi + g_i \circ \mathrm{otherAction}_i :
g_i : \mathcal{A}_{-i} \to \mathbb{R}\}$ of valid agent-$i$ reward functions compatible with
potential $\phi$. -/
def potentialRewardClass {ι : Type*} {A : ι → Type*} (φ : JointAction A → ℝ) (i : ι) :
    Set (JointAction A → ℝ) :=
  {r_i | ∃ g_i : OtherAction A i → ℝ, ∀ a, r_i a = φ a + g_i (otherAction a i)}

/-- Definitional unfolding of `potentialRewardClass`. -/
theorem potentialRewardClass_def {ι : Type*} {A : ι → Type*} (φ : JointAction A → ℝ) (i : ι) :
    potentialRewardClass φ i =
      {r_i | ∃ g_i : OtherAction A i → ℝ, ∀ a, r_i a = φ a + g_i (otherAction a i)} := by
  rfl

/-- Membership characterization of `potentialRewardClass`. -/
@[simp]
theorem mem_potentialRewardClass_iff {ι : Type*} {A : ι → Type*} {φ : JointAction A → ℝ}
    {i : ι} {r_i : JointAction A → ℝ} :
    r_i ∈ potentialRewardClass φ i ↔
      ∃ g_i : OtherAction A i → ℝ, ∀ a, r_i a = φ a + g_i (otherAction a i) :=
  Iff.rfl

/-- Exact potential characterization: $\phi$ is an exact potential for $r$ if and only if each
agent's reward $r_i$ belongs to `potentialRewardClass φ i`. -/
theorem isExactPotential_iff_forall_mem_potentialRewardClass {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ i, Nonempty (A i)] {r : ι → JointAction A → ℝ}
    {φ : JointAction A → ℝ} :
    GameTheory.IsExactPotential r φ ↔ ∀ i, r i ∈ potentialRewardClass φ i := by
  rw [GameTheory.isExactPotential_iff]
  constructor
  · intro hpot i
    let a₀ : A i := Classical.arbitrary (A i)
    refine ⟨fun a_neg ↦ r i (insertAction a₀ a_neg) - φ (insertAction a₀ a_neg), fun a ↦ ?_⟩
    have hup : Function.update (insertAction a₀ (otherAction a i)) i (a i) = a := by
      rw [← insertAction_otherAction_eq_update, otherAction_insertAction,
        insertAction_otherAction]
    have h := hpot (insertAction a₀ (otherAction a i)) i (a i)
    rw [hup] at h
    linarith
  · intro h a i ai
    obtain ⟨g_i, hg_i⟩ := h i
    have hother : otherAction (Function.update a i ai) i = otherAction a i := by
      rw [← insertAction_otherAction_eq_update, otherAction_insertAction]
    rw [hg_i (Function.update a i ai), hg_i a, hother]
    ring

/-- Linear subspace of dummy reward functions for agent $i$ (functions on `JointAction A`
invariant under unilateral action updates of agent $i$). -/
def dummyRewardSubspace {ι : Type*} [DecidableEq ι] (A : ι → Type*) (i : ι) :
    Submodule ℝ (JointAction A → ℝ) where
  carrier := {f | ∀ (a : JointAction A) (ai : A i), f (Function.update a i ai) = f a}
  add_mem' hf hg a ai := by simp [hf a ai, hg a ai]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hf a ai := by simp [hf a ai]

/-- Membership characterization of `dummyRewardSubspace`. -/
@[simp]
theorem mem_dummyRewardSubspace_iff {ι : Type*} [DecidableEq ι] {A : ι → Type*} {i : ι}
    {f : JointAction A → ℝ} :
    f ∈ dummyRewardSubspace A i ↔
      ∀ (a : JointAction A) (ai : A i), f (Function.update a i ai) = f a :=
  Iff.rfl

/-- `r_i` belongs to `potentialRewardClass φ i` if and only if `r_i - φ` lies in
`dummyRewardSubspace A i`. -/
theorem mem_potentialRewardClass_iff_sub_mem_dummyRewardSubspace {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ j, Nonempty (A j)] {φ : JointAction A → ℝ} {i : ι}
    {r_i : JointAction A → ℝ} :
    r_i ∈ potentialRewardClass φ i ↔ r_i - φ ∈ dummyRewardSubspace A i := by
  rw [mem_potentialRewardClass_iff, mem_dummyRewardSubspace_iff]
  constructor
  · rintro ⟨g_i, hg_i⟩ a ai
    have hother : otherAction (Function.update a i ai) i = otherAction a i := by
      rw [← insertAction_otherAction_eq_update, otherAction_insertAction]
    simp [Pi.sub_apply, hg_i, hother]
  · intro hinv
    let a₀ : A i := Classical.arbitrary (A i)
    refine ⟨fun a_neg ↦ (r_i - φ) (insertAction a₀ a_neg), fun a ↦ ?_⟩
    have hup : Function.update (insertAction a₀ (otherAction a i)) i (a i) = a := by
      rw [← insertAction_otherAction_eq_update, otherAction_insertAction,
        insertAction_otherAction]
    have h := hinv (insertAction a₀ (otherAction a i)) (a i)
    rw [hup] at h
    simp only [Pi.sub_apply] at h ⊢
    linarith

/-- Linear isomorphism between `dummyRewardSubspace A i` and functions `OtherAction A i → ℝ`. -/
noncomputable def dummyRewardSubspaceEquiv {ι : Type*} [DecidableEq ι]
    (A : ι → Type*) [∀ j, Nonempty (A j)] (i : ι) :
    dummyRewardSubspace A i ≃ₗ[ℝ] (OtherAction A i → ℝ) where
  toFun f a_neg := f.1 (insertAction (Classical.arbitrary (A i)) a_neg)
  invFun g := ⟨fun a ↦ g (otherAction a i), fun a ai ↦ by
    have hother : otherAction (Function.update a i ai) i = otherAction a i := by
      rw [← insertAction_otherAction_eq_update, otherAction_insertAction]
    simp [hother]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext a
    have hup : Function.update (insertAction (Classical.arbitrary (A i)) (otherAction a i))
        i (a i) = a := by
      rw [← insertAction_otherAction_eq_update, otherAction_insertAction,
        insertAction_otherAction]
    simpa only [hup] using
      (f.2 (insertAction (Classical.arbitrary (A i)) (otherAction a i)) (a i)).symm
  right_inv g := by ext a_neg; simp

/-- Dimension formula $\dim_{\mathbb{R}} \mathrm{dummyRewardSubspace}(A, i) =
\prod_{j \neq i} |A_j|$. -/
theorem finrank_dummyRewardSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] (i : ι) :
    Module.finrank ℝ (dummyRewardSubspace A i) =
      ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) := by
  rw [(dummyRewardSubspaceEquiv A i).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_pi]
  exact Finset.prod_bij (fun (j : {j : ι // j ≠ i}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Codimension formula $\dim_{\mathbb{R}} (\mathbb{R}^{\mathcal{A}} /
\mathrm{dummyRewardSubspace}(A, i)) = (|A_i| - 1) \prod_{j \neq i} |A_j|$ counting the
independent linear constraints defining exact potentiality for agent $i$. -/
theorem finrank_quotient_dummyRewardSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] (i : ι) :
    Module.finrank ℝ ((JointAction A → ℝ) ⧸ dummyRewardSubspace A i) =
      (Fintype.card (A i) - 1) * ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) := by
  rw [Submodule.finrank_quotient, Module.finrank_fintype_fun_eq_card, Fintype.card_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ Fintype.card (A j)) (Finset.mem_univ i),
    finrank_dummyRewardSubspace, Nat.sub_one_mul]

end PotentialFunctionClass

/-! ## Section 6: Parameterized $2 \times 2$ Potential Game and Joint Non-Vacuity Witness -/

section TwoByTwoWitness

/-- Exact potential function for the $2 \times 2$ matrix game
$\begin{bmatrix} 1 & 2 \\ 3 + \delta^* & 3 \end{bmatrix}$ with tunable gap parameter $\delta^*$. -/
def appendixEPotential (δ_star : ℝ) (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  if a 0 = 0 then (if a 1 = 0 then 1 else 2) else (if a 1 = 0 then 3 + δ_star else 3)

/-- Definitional unfolding of `appendixEPotential`. -/
theorem appendixEPotential_def (δ_star : ℝ) (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    appendixEPotential δ_star a =
      if a 0 = 0 then (if a 1 = 0 then 1 else 2)
      else (if a 1 = 0 then 3 + δ_star else 3) := by
  rfl

/-- Parameterized $2 \times 2$ potential game payoff `[[1, 2], [3 + δ_star, 3]]` shared by both
players. -/
def appendixEMatrixPayoff (δ_star : ℝ) (_i : Fin 2)
    (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  appendixEPotential δ_star a

/-- Definitional unfolding of `appendixEMatrixPayoff`. -/
theorem appendixEMatrixPayoff_def (δ_star : ℝ) (i : Fin 2)
    (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    appendixEMatrixPayoff δ_star i a = appendixEPotential δ_star a := by
  rfl

/-- `appendixEPotential δ_star` is an exact potential for `appendixEMatrixPayoff δ_star`. -/
theorem isExactPotential_appendixEMatrixPayoff (δ_star : ℝ) :
    GameTheory.IsExactPotential (appendixEMatrixPayoff δ_star) (appendixEPotential δ_star) :=
  GameTheory.isExactPotential_iff.mpr fun _ _ _ ↦ rfl

/-- Pure Nash-equilibrium action profile $(1, 0)$ (row $2$, column $1$) of
`appendixEMatrixPayoff`. -/
def appendixENashAction : JointAction (fun _ : Fin 2 ↦ Fin 2) :=
  fun i ↦ if i = 0 then 1 else 0

/-- Pure `StaticPolicy` concentrated on `appendixENashAction`. -/
noncomputable def appendixENashPolicy : StaticPolicy (Fin 2) (fun _ : Fin 2 ↦ Fin 2) :=
  fun i ↦ PMF.pure (appendixENashAction i)

private lemma forall_fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  fun i ↦ by fin_cases i <;> [exact h0; exact h1]

private lemma inf'_univ_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))
  · exact (Finset.le_inf'_iff Finset.univ_nonempty f).mpr fun i _ ↦
      forall_fin2 (fun i ↦ min (f 0) (f 1) ≤ f i) (min_le_left _ _) (min_le_right _ _) i

private lemma sup'_univ_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty f fun i _ ↦
      forall_fin2 (fun i ↦ f i ≤ max (f 0) (f 1)) (le_max_left _ _) (le_max_right _ _) i
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

private lemma otherPMF_fin2_zero (π : StaticPolicy (Fin 2) (fun _ : Fin 2 ↦ Fin 2))
    (a_neg : OtherAction (fun _ : Fin 2 ↦ Fin 2) 0) :
    (otherPMF π 0 a_neg).toReal = (π 1 (a_neg ⟨1, by decide⟩)).toReal := by
  have huniv : (Finset.univ : Finset {j : Fin 2 // j ≠ 0}) = {⟨1, by decide⟩} := by
    ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
  rw [otherPMF_apply, ENNReal.toReal_prod, huniv, Finset.prod_singleton]

private lemma otherPMF_fin2_one (π : StaticPolicy (Fin 2) (fun _ : Fin 2 ↦ Fin 2))
    (a_neg : OtherAction (fun _ : Fin 2 ↦ Fin 2) 1) :
    (otherPMF π 1 a_neg).toReal = (π 0 (a_neg ⟨0, by decide⟩)).toReal := by
  have huniv : (Finset.univ : Finset {j : Fin 2 // j ≠ 1}) = {⟨0, by decide⟩} := by
    ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
  rw [otherPMF_apply, ENNReal.toReal_prod, huniv, Finset.prod_singleton]

private lemma sum_otherAction_fin2_zero (f : OtherAction (fun _ : Fin 2 ↦ Fin 2) 0 → ℝ) :
    ∑ a_neg : OtherAction (fun _ : Fin 2 ↦ Fin 2) 0, f a_neg =
      f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : Fin 2 ≃ OtherAction (fun _ : Fin 2 ↦ Fin 2) 0 :=
    { toFun := fun b _ ↦ b
      invFun := fun a_neg ↦ a_neg ⟨1, by decide⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun a_neg ↦ by ext ⟨j, hj⟩; fin_cases j <;> [contradiction; rfl] }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private lemma sum_otherAction_fin2_one (f : OtherAction (fun _ : Fin 2 ↦ Fin 2) 1 → ℝ) :
    ∑ a_neg : OtherAction (fun _ : Fin 2 ↦ Fin 2) 1, f a_neg =
      f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : Fin 2 ≃ OtherAction (fun _ : Fin 2 ↦ Fin 2) 1 :=
    { toFun := fun b _ ↦ b
      invFun := fun a_neg ↦ a_neg ⟨0, by decide⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun a_neg ↦ by ext ⟨j, hj⟩; fin_cases j <;> [rfl; contradiction] }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private lemma maxActionVal_fin2 (q : Fin 2 → ℝ) : maxActionVal q = max (q 0) (q 1) := by
  rw [maxActionVal_def, sup'_univ_fin2]

private lemma argmaxActions_fin2_eq_singleton_zero {q : Fin 2 → ℝ} (h : q 1 < q 0) :
    argmaxActions q = {0} := by
  have hm : maxActionVal q = q 0 := by rw [maxActionVal_fin2]; exact max_eq_left h.le
  ext a; rw [mem_argmaxActions_iff, hm, Finset.mem_singleton]
  exact forall_fin2 (fun a ↦ q a = q 0 ↔ a = 0) (by simp)
    ⟨fun heq ↦ absurd heq h.ne, fun h10 ↦ absurd h10 (by decide)⟩ a

private lemma argmaxActions_fin2_eq_singleton_one {q : Fin 2 → ℝ} (h : q 0 < q 1) :
    argmaxActions q = {1} := by
  have hm : maxActionVal q = q 1 := by rw [maxActionVal_fin2]; exact max_eq_right h.le
  ext a; rw [mem_argmaxActions_iff, hm, Finset.mem_singleton]
  exact forall_fin2 (fun a ↦ q a = q 1 ↔ a = 1)
    ⟨fun heq ↦ absurd heq h.ne, fun h01 ↦ absurd h01 (by decide)⟩ (by simp) a

private lemma actionSuboptGap_fin2_of_lt_zero {q : Fin 2 → ℝ} (h : q 1 < q 0) :
    actionSuboptGap q = q 0 - q 1 := by
  have harg := argmaxActions_fin2_eq_singleton_zero h
  rw [actionSuboptGap_def]
  let _ := Classical.decEq (Fin 2)
  have hmem1 : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) \ argmaxActions q :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ 1, by rw [harg]; simp⟩
  split_ifs with h'
  · rw [maxActionVal_fin2, max_eq_left h.le]
    congr 1
    refine le_antisymm (Finset.sup'_le h' q fun a ha ↦ ?_) (Finset.le_sup' q hmem1)
    have ha_ne : a ≠ 0 := by
      have ha' := (Finset.mem_sdiff.mp ha).2
      rw [harg, Finset.mem_singleton] at ha'
      exact ha'
    fin_cases a
    · exact absurd rfl ha_ne
    · exact le_rfl
  · exact absurd ⟨1, hmem1⟩ h'

private lemma actionSuboptGap_fin2_of_lt_one {q : Fin 2 → ℝ} (h : q 0 < q 1) :
    actionSuboptGap q = q 1 - q 0 := by
  have harg := argmaxActions_fin2_eq_singleton_one h
  rw [actionSuboptGap_def]
  let _ := Classical.decEq (Fin 2)
  have hmem0 : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) \ argmaxActions q :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, by rw [harg]; simp⟩
  split_ifs with h'
  · rw [maxActionVal_fin2, max_eq_right h.le]
    congr 1
    refine le_antisymm (Finset.sup'_le h' q fun a ha ↦ ?_) (Finset.le_sup' q hmem0)
    have ha_ne : a ≠ 1 := by
      have ha' := (Finset.mem_sdiff.mp ha).2
      rw [harg, Finset.mem_singleton] at ha'
      exact ha'
    fin_cases a
    · exact le_rfl
    · exact absurd rfl ha_ne
  · exact absurd ⟨0, hmem0⟩ h'

/-- For any $\delta^* > 0$, the pure profile `appendixENashPolicy` at `(1, 0)` is a Nash
equilibrium of `appendixEMatrixPayoff δ_star` whose suboptimality gap `pgSuboptGap` equals
$\delta^*$. -/
theorem isNashEquilibrium_and_pgSuboptGap_appendixEMatrixPayoff {δ_star : ℝ}
    (hδ : 0 < δ_star) :
    GameTheory.IsNashEquilibrium (staticExpectedReward (appendixEMatrixPayoff δ_star))
        appendixENashPolicy ∧
      pgSuboptGap (appendixEMatrixPayoff δ_star) appendixENashPolicy = δ_star := by
  have hmarg0 : staticMarginalReward (appendixEMatrixPayoff δ_star) 0 appendixENashPolicy =
      fun a ↦ if a = 0 then 1 else 3 + δ_star := by
    ext a
    fin_cases a <;>
      (rw [staticMarginalReward_def, sum_otherAction_fin2_zero, otherPMF_fin2_zero,
        otherPMF_fin2_zero]
       simp [appendixENashPolicy, appendixENashAction, appendixEMatrixPayoff_def,
        appendixEPotential_def, insertAction_def])
  have hmarg1 : staticMarginalReward (appendixEMatrixPayoff δ_star) 1 appendixENashPolicy =
      fun a ↦ if a = 0 then 3 + δ_star else 3 := by
    ext a
    fin_cases a <;>
      (rw [staticMarginalReward_def, sum_otherAction_fin2_one, otherPMF_fin2_one,
        otherPMF_fin2_one]
       simp [appendixENashPolicy, appendixENashAction, appendixEMatrixPayoff_def,
        appendixEPotential_def, insertAction_def])
  have hgap : staticNeGap (appendixEMatrixPayoff δ_star) appendixENashPolicy = 0 := by
    apply le_antisymm _ (staticNeGap_nonneg _ _)
    rw [staticNeGap_def, sup'_univ_fin2]
    refine max_le ?_ ?_
    · rw [staticExpectedReward_eq_sum_staticMarginalReward, hmarg0, maxActionVal_fin2,
        Fin.sum_univ_two]
      simp only [appendixENashPolicy, appendixENashAction, ↓reduceIte, PMF.pure_apply,
        Fin.isValue, one_ne_zero, zero_ne_one, ENNReal.toReal_zero, ENNReal.toReal_one]
      rw [max_eq_right (by linarith)]; linarith
    · rw [staticExpectedReward_eq_sum_staticMarginalReward, hmarg1, maxActionVal_fin2,
        Fin.sum_univ_two]
      simp only [appendixENashPolicy, appendixENashAction, one_ne_zero, ↓reduceIte,
        PMF.pure_apply, Fin.isValue, ENNReal.toReal_one, ENNReal.toReal_zero]
      rw [max_eq_left (by linarith)]; linarith
  refine ⟨staticNeGap_eq_zero_iff_isNashEquilibrium.mp hgap, ?_⟩
  have hsub0 : actionSuboptGap
      (staticMarginalReward (appendixEMatrixPayoff δ_star) 0 appendixENashPolicy) =
      2 + δ_star := by
    rw [hmarg0, actionSuboptGap_fin2_of_lt_one (by norm_num; linarith)]
    norm_num; ring
  have hsub1 : actionSuboptGap
      (staticMarginalReward (appendixEMatrixPayoff δ_star) 1 appendixENashPolicy) =
      δ_star := by
    rw [hmarg1, actionSuboptGap_fin2_of_lt_zero (by norm_num; linarith)]
    norm_num
  rw [pgSuboptGap_def, inf'_univ_fin2, hsub0, hsub1]
  exact min_eq_right (by linarith)

/-- `[0, 1]`-normalized $2 \times 2$ potential game potential `[[1/4, 1/2], [1, 3/4]]` obtained
by scaling `appendixEPotential 1` by $1/4$. -/
noncomputable def scaledAppendixEPotential (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * appendixEPotential 1 a

/-- Definitional unfolding of `scaledAppendixEPotential`. -/
theorem scaledAppendixEPotential_def (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    scaledAppendixEPotential a = (1 / 4 : ℝ) * appendixEPotential 1 a := (rfl)

/-- `[0, 1]`-normalized $2 \times 2$ potential game payoff `[[1/4, 1/2], [1, 3/4]]`. -/
noncomputable def scaledAppendixEPayoff (_i : Fin 2)
    (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  scaledAppendixEPotential a

/-- `scaledAppendixEPotential` is an exact potential for `scaledAppendixEPayoff`. -/
theorem isExactPotential_scaledAppendixEPayoff :
    GameTheory.IsExactPotential scaledAppendixEPayoff scaledAppendixEPotential :=
  GameTheory.isExactPotential_iff.mpr fun _ _ _ ↦ rfl

/-- Strictly interior non-equilibrium initial policy $\pi^0$ on `Fin 2 × Fin 2` placing weights
$(1/3, 2/3)$ on Player $0$ and $(1/2, 1/2)$ on Player $1$. -/
noncomputable def scaledAppendixEInitPolicy : StaticPolicy (Fin 2) (fun _ : Fin 2 ↦ Fin 2)
  | 0 => PMF.ofFintype (fun a : Fin 2 ↦ if a = 0 then ENNReal.ofReal (1 / 3)
      else ENNReal.ofReal (2 / 3)) (by
        rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num)
  | 1 => PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
      rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num)

private lemma toReal_expTiltPMF_ge_self_of_max {A : Type*} [Fintype A] (p : PMF A) (q : A → ℝ)
    {η : ℝ} (hη : 0 ≤ η) {a_star : A} (hmax : ∀ a, q a ≤ q a_star) :
    (p a_star).toReal ≤ (expTiltPMF p q η a_star).toReal := by
  have hZ_pos := expTiltNorm_pos p q η
  have hZ_le : expTiltNorm p q η ≤ Real.exp (η * q a_star) := by
    rw [expTiltNorm_def]
    calc ∑ a : A, (p a).toReal * Real.exp (η * q a)
        ≤ ∑ a : A, (p a).toReal * Real.exp (η * q a_star) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax a) hη)) ENNReal.toReal_nonneg
      _ = (∑ a : A, (p a).toReal) * Real.exp (η * q a_star) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (η * q a_star) := by rw [PMF.sum_toReal_eq_one, one_mul]
  rw [toReal_expTiltPMF_apply, expTiltWeight_def, le_div_iff₀ hZ_pos]
  exact mul_le_mul_of_nonneg_left hZ_le ENNReal.toReal_nonneg

private lemma scaledAppendixE_marginal_zero (π : StaticPolicy (Fin 2) (fun _ : Fin 2 ↦ Fin 2)) :
    staticMarginalReward scaledAppendixEPayoff 0 π 0 = (2 - (π 1 0).toReal) / 4 ∧
      staticMarginalReward scaledAppendixEPayoff 0 π 1 = (3 + (π 1 0).toReal) / 4 := by
  have hsum1 : (π 1 0).toReal + (π 1 1).toReal = 1 := by
    simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π 1)
  constructor
  · rw [staticMarginalReward_def, sum_otherAction_fin2_zero, otherPMF_fin2_zero,
      otherPMF_fin2_zero]
    simp only [scaledAppendixEPayoff, scaledAppendixEPotential, appendixEPotential_def,
      insertAction_def, Fin.isValue, ↓reduceDIte, ↓reduceIte, one_ne_zero]
    linarith
  · rw [staticMarginalReward_def, sum_otherAction_fin2_zero, otherPMF_fin2_zero,
      otherPMF_fin2_zero]
    simp only [scaledAppendixEPayoff, scaledAppendixEPotential, appendixEPotential_def,
      insertAction_def, Fin.isValue, ↓reduceDIte, one_ne_zero, ↓reduceIte]
    linarith

private lemma scaledAppendixE_marginal_one (π : StaticPolicy (Fin 2) (fun _ : Fin 2 ↦ Fin 2)) :
    staticMarginalReward scaledAppendixEPayoff 1 π 0 = (1 + 3 * (π 0 1).toReal) / 4 ∧
      staticMarginalReward scaledAppendixEPayoff 1 π 1 = (2 + (π 0 1).toReal) / 4 := by
  have hsum0 : (π 0 0).toReal + (π 0 1).toReal = 1 := by
    simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π 0)
  constructor
  · rw [staticMarginalReward_def, sum_otherAction_fin2_one, otherPMF_fin2_one, otherPMF_fin2_one]
    simp only [scaledAppendixEPayoff, scaledAppendixEPotential, appendixEPotential_def,
      insertAction_def, Fin.isValue, ↓reduceDIte, zero_ne_one, ↓reduceIte, one_ne_zero]
    linarith
  · rw [staticMarginalReward_def, sum_otherAction_fin2_one, otherPMF_fin2_one, otherPMF_fin2_one]
    simp only [scaledAppendixEPayoff, scaledAppendixEPotential, appendixEPotential_def,
      insertAction_def, Fin.isValue, ↓reduceDIte, zero_ne_one, ↓reduceIte, one_ne_zero]
    linarith

private lemma scaledAppendixE_trajectory_invariant {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    2 / 3 ≤ (pgNpgTrajectory scaledAppendixEPayoff scaledAppendixEInitPolicy η k 0 1).toReal ∧
      1 / 2 ≤ (pgNpgTrajectory scaledAppendixEPayoff scaledAppendixEInitPolicy η k 1 0).toReal := by
  induction k with
  | zero =>
    simp only [pgNpgTrajectory_zero, scaledAppendixEInitPolicy, PMF.ofFintype_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    set π_k := pgNpgTrajectory scaledAppendixEPayoff scaledAppendixEInitPolicy η k
    obtain ⟨hm00, hm01⟩ := scaledAppendixE_marginal_zero π_k
    obtain ⟨hm10, hm11⟩ := scaledAppendixE_marginal_one π_k
    have hq0_nn : 0 ≤ (π_k 1 0).toReal := ENNReal.toReal_nonneg
    have hmax0 : ∀ a : Fin 2, staticMarginalReward scaledAppendixEPayoff 0 π_k a ≤
        staticMarginalReward scaledAppendixEPayoff 0 π_k 1 :=
      forall_fin2 (fun a ↦ staticMarginalReward scaledAppendixEPayoff 0 π_k a ≤
        staticMarginalReward scaledAppendixEPayoff 0 π_k 1) (by linarith) le_rfl
    have hmax1 : ∀ a : Fin 2, staticMarginalReward scaledAppendixEPayoff 1 π_k a ≤
        staticMarginalReward scaledAppendixEPayoff 1 π_k 0 :=
      forall_fin2 (fun a ↦ staticMarginalReward scaledAppendixEPayoff 1 π_k a ≤
        staticMarginalReward scaledAppendixEPayoff 1 π_k 0) le_rfl (by linarith [ih.1])
    simp only [pgNpgTrajectory_succ, pgNpgStep_apply]
    exact ⟨ih.1.trans (toReal_expTiltPMF_ge_self_of_max (π_k 0) _ hη hmax0),
      ih.2.trans (toReal_expTiltPMF_ge_self_of_max (π_k 1) _ hη hmax1)⟩

/-- Joint intended-domain non-vacuity witness for `pg_thm`: on the $2$-player, $2$-action
potential game `scaledAppendixEPayoff` starting from the strictly interior non-equilibrium
policy `scaledAppendixEInitPolicy`, all hypotheses of `pg_thm` hold simultaneously for every
horizon $K \ge 1$ and yield the $O(1 / K)$ ergodic Nash-equilibrium gap bound. -/
theorem nonvacuity_pg_thm {K : ℕ} (hK : 1 ≤ K) :
    let η := 1 / (2 * Real.sqrt (Fintype.card (Fin 2) : ℝ))
    GameTheory.IsExactPotential scaledAppendixEPayoff scaledAppendixEPotential ∧
      (∀ i a, 0 ≤ scaledAppendixEPayoff i a ∧ scaledAppendixEPayoff i a ≤ 1) ∧
      (∀ a, 0 ≤ scaledAppendixEPotential a ∧ scaledAppendixEPotential a ≤ 1) ∧
      0 < staticNeGap scaledAppendixEPayoff scaledAppendixEInitPolicy ∧
      1 / 2 ≤ pgInfBestActionMass scaledAppendixEPayoff scaledAppendixEInitPolicy η ∧
      1 / 12 ≤ pgMinSuboptGap scaledAppendixEPayoff scaledAppendixEInitPolicy η K ∧
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          staticNeGap scaledAppendixEPayoff
            (pgNpgTrajectory scaledAppendixEPayoff scaledAppendixEInitPolicy η k) ≤
        (2 * 1 / (K : ℝ)) *
          (1 + 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) /
            (pgInfBestActionMass scaledAppendixEPayoff scaledAppendixEInitPolicy η *
              pgMinSuboptGap scaledAppendixEPayoff scaledAppendixEInitPolicy η K)) := by
  intro η
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  have hφ_bounds : ∀ a, 0 ≤ scaledAppendixEPotential a ∧ scaledAppendixEPotential a ≤ 1 := by
    intro a
    by_cases h0 : a 0 = 0 <;> by_cases h1 : a 1 = 0 <;>
      simp [scaledAppendixEPotential, appendixEPotential_def, h0, h1] <;> norm_num
  have hr_bounds : ∀ i a, 0 ≤ scaledAppendixEPayoff i a ∧ scaledAppendixEPayoff i a ≤ 1 :=
    fun _ a ↦ hφ_bounds a
  have hgap_pos : 0 < staticNeGap scaledAppendixEPayoff scaledAppendixEInitPolicy := by
    obtain ⟨hm00, hm01⟩ := scaledAppendixE_marginal_zero scaledAppendixEInitPolicy
    have hq0 : (scaledAppendixEInitPolicy 1 0).toReal = 1 / 2 := by
      simp only [scaledAppendixEInitPolicy, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (by positivity)
    have hp00 : (scaledAppendixEInitPolicy 0 0).toReal = 1 / 3 := by
      simp only [scaledAppendixEInitPolicy, PMF.ofFintype_apply, Fin.isValue, ↓reduceIte]
      exact ENNReal.toReal_ofReal (by positivity)
    have hp01 : (scaledAppendixEInitPolicy 0 1).toReal = 2 / 3 := by
      simp only [scaledAppendixEInitPolicy, PMF.ofFintype_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte]
      exact ENNReal.toReal_ofReal (by positivity)
    have hexp0 : staticExpectedReward scaledAppendixEPayoff 0 scaledAppendixEInitPolicy =
        17 / 24 := by
      rw [staticExpectedReward_eq_sum_staticMarginalReward, Fin.sum_univ_two,
        hm00, hm01, hq0, hp00, hp01]
      norm_num
    have hmax0 : maxActionVal
        (staticMarginalReward scaledAppendixEPayoff 0 scaledAppendixEInitPolicy) = 7 / 8 := by
      rw [maxActionVal_fin2, hm00, hm01, hq0]; norm_num
    have hle := Finset.le_sup' (f := fun i : Fin 2 ↦
      maxActionVal (staticMarginalReward scaledAppendixEPayoff i scaledAppendixEInitPolicy) -
        staticExpectedReward scaledAppendixEPayoff i scaledAppendixEInitPolicy)
      (Finset.mem_univ (0 : Fin 2))
    rw [← staticNeGap_def, hmax0, hexp0] at hle
    linarith
  have hc_ge : 1 / 2 ≤ pgInfBestActionMass scaledAppendixEPayoff scaledAppendixEInitPolicy η := by
    refine le_ciInf fun k ↦ ?_
    set π_k := pgNpgTrajectory scaledAppendixEPayoff scaledAppendixEInitPolicy η k
    obtain ⟨hp1, hq0⟩ := scaledAppendixE_trajectory_invariant hη_nn k
    have hp1' : 2 / 3 ≤ (π_k 0 1).toReal := hp1
    have hq0' : 1 / 2 ≤ (π_k 1 0).toReal := hq0
    obtain ⟨hm00, hm01⟩ := scaledAppendixE_marginal_zero π_k
    obtain ⟨hm10, hm11⟩ := scaledAppendixE_marginal_one π_k
    have harg0 : argmaxActions (staticMarginalReward scaledAppendixEPayoff 0 π_k) = {1} :=
      argmaxActions_fin2_eq_singleton_one (by linarith)
    have harg1 : argmaxActions (staticMarginalReward scaledAppendixEPayoff 1 π_k) = {0} :=
      argmaxActions_fin2_eq_singleton_zero (by linarith)
    rw [pgBestActionMass_def, inf'_univ_fin2, bestActionMass_def, bestActionMass_def,
      harg0, harg1, Finset.sum_singleton, Finset.sum_singleton]
    exact le_min (by linarith) hq0'
  have hδ_ge : 1 / 12 ≤ pgMinSuboptGap scaledAppendixEPayoff scaledAppendixEInitPolicy η K := by
    have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    rw [pgMinSuboptGap_def]
    split_ifs
    refine (Finset.le_inf'_iff hne _).mpr fun k _ ↦ ?_
    set π_k := pgNpgTrajectory scaledAppendixEPayoff scaledAppendixEInitPolicy η k
    obtain ⟨hp1, hq0⟩ := scaledAppendixE_trajectory_invariant hη_nn k
    have hp1' : 2 / 3 ≤ (π_k 0 1).toReal := hp1
    have hq0' : 1 / 2 ≤ (π_k 1 0).toReal := hq0
    obtain ⟨hm00, hm01⟩ := scaledAppendixE_marginal_zero π_k
    obtain ⟨hm10, hm11⟩ := scaledAppendixE_marginal_one π_k
    rw [pgSuboptGap_def, inf'_univ_fin2,
      actionSuboptGap_fin2_of_lt_one (by linarith),
      actionSuboptGap_fin2_of_lt_zero (by linarith)]
    exact le_min (by linarith) (by linarith)
  refine ⟨isExactPotential_scaledAppendixEPayoff, hr_bounds, hφ_bounds, hgap_pos, hc_ge, hδ_ge,
    pg_thm isExactPotential_scaledAppendixEPayoff (fun i a ↦ (hr_bounds i a).1)
      (fun i a ↦ (hr_bounds i a).2) (fun a ↦ (hφ_bounds a).1) (fun a ↦ (hφ_bounds a).2)
      scaledAppendixEInitPolicy hK rfl (by linarith) (by linarith)⟩

end TwoByTwoWitness

end Papers.arxiv_2310_09727
