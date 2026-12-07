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

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.PotentialGame
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Formulation and Optimality Conditions for Markov Potential Games

This module formalizes multi-agent stochastic games, decentralized product policies, softmax
policy parameterization, value/action-value/advantage and marginalized value functions, state
visitation distributions, infinite-horizon trajectory series, performance difference lemmas,
Markov potential games, Nash and $\varepsilon$-Nash optimality conditions, NE-gap bounds, and
exploration/distribution mismatch bounds for `arXiv:2310.09727v2`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_09727

private theorem sum_pmf_mul_le {X : Type*} [Fintype X] (p : PMF X) {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, f x ≤ C) : ∑ x : X, (p x).toReal * f x ≤ C :=
  (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])

/-! ## Joint and Other-Agent Action Profiles and Product Distributions -/

/-- Joint action profile $\boldsymbol{a} = (a_i)_{i \in \iota}$ across all agents. -/
abbrev JointAction {ι : Type*} (A : ι → Type*) : Type _ := ∀ i : ι, A i

/-- Action profile $a_{-i} = (a_j)_{j \neq i}$ of all agents other than $i$. -/
abbrev OtherAction {ι : Type*} (A : ι → Type*) (i : ι) : Type _ := ∀ j : {j : ι // j ≠ i}, A j

/-- Restriction of a joint action profile $a$ to the subprofile $a_{-i}$ of agents $j \neq i$. -/
def otherAction {ι : Type*} {A : ι → Type*} (a : JointAction A) (i : ι) : OtherAction A i :=
  fun j ↦ a j.1

/-- Definitional unfolding of `otherAction`. -/
theorem otherAction_def {ι : Type*} {A : ι → Type*} (a : JointAction A) (i : ι) :
    otherAction a i = fun (j : {j : ι // j ≠ i}) ↦ a j.1 := (rfl)

/-- Evaluation of `otherAction` at an agent $j \neq i$. -/
@[simp] theorem otherAction_apply {ι : Type*} {A : ι → Type*} (a : JointAction A) (i : ι)
    (j : {j : ι // j ≠ i}) : otherAction a i j = a j.1 := (rfl)

/-- Reconstruction $(a_i, a_{-i})$ of a joint action profile from $a_i$ and $a_{-i}$. -/
def insertAction {ι : Type*} [DecidableEq ι] {A : ι → Type*} {i : ι} (ai : A i)
    (a_neg : OtherAction A i) : JointAction A := fun j ↦ if h : j = i then h ▸ ai else a_neg ⟨j, h⟩

/-- Definitional unfolding of `insertAction`. -/
theorem insertAction_def {ι : Type*} [DecidableEq ι] {A : ι → Type*} {i : ι} (ai : A i)
    (a_neg : OtherAction A i) :
    insertAction ai a_neg = fun j ↦ if h : j = i then h ▸ ai else a_neg ⟨j, h⟩ := (rfl)

/-- Evaluating `insertAction ai a_neg` at agent $i$ returns `ai`. -/
@[simp] theorem insertAction_self {ι : Type*} [DecidableEq ι] {A : ι → Type*} {i : ι}
    (ai : A i) (a_neg : OtherAction A i) : insertAction ai a_neg i = ai := by simp [insertAction]

/-- Evaluating `insertAction ai a_neg` at an agent $j \neq i$ returns `a_neg ⟨j, hj⟩`. -/
@[simp] theorem insertAction_ne {ι : Type*} [DecidableEq ι] {A : ι → Type*} {i : ι}
    (ai : A i) (a_neg : OtherAction A i) {j : ι} (hj : j ≠ i) :
    insertAction ai a_neg j = a_neg ⟨j, hj⟩ := by simp [insertAction, hj]

/-- Projecting `insertAction ai a_neg` onto agents $j \neq i$ recovers `a_neg`. -/
@[simp] theorem otherAction_insertAction {ι : Type*} [DecidableEq ι] {A : ι → Type*} {i : ι}
    (ai : A i) (a_neg : OtherAction A i) : otherAction (insertAction ai a_neg) i = a_neg := by
  ext j; simp [j.2]

/-- Reinserting `a i` into `otherAction a i` recovers the joint action profile `a`. -/
@[simp] theorem insertAction_otherAction {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (a : JointAction A) (i : ι) : insertAction (a i) (otherAction a i) = a := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- Replacing agent $i$'s component via `insertAction` agrees with `Function.update`. -/
theorem insertAction_otherAction_eq_update {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (a : JointAction A) (i : ι) (ai : A i) :
    insertAction ai (otherAction a i) = Function.update a i ai := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- Decomposition equivalence $\mathcal{A} \simeq \mathcal{A}_i \times \mathcal{A}_{-i}$. -/
def jointActionEquiv {ι : Type*} [DecidableEq ι] (A : ι → Type*) (i : ι) :
    JointAction A ≃ A i × OtherAction A i where
  toFun a := (a i, otherAction a i)
  invFun p := insertAction p.1 p.2
  left_inv a := insertAction_otherAction a i
  right_inv p := Prod.ext (insertAction_self p.1 p.2) (otherAction_insertAction p.1 p.2)

/-- Forward evaluation of `jointActionEquiv`. -/
@[simp] theorem jointActionEquiv_apply {ι : Type*} [DecidableEq ι] (A : ι → Type*) (i : ι)
    (a : JointAction A) : jointActionEquiv A i a = (a i, otherAction a i) := (rfl)

/-- Inverse evaluation of `jointActionEquiv`. -/
@[simp] theorem jointActionEquiv_symm_apply {ι : Type*} [DecidableEq ι] (A : ι → Type*) (i : ι)
    (p : A i × OtherAction A i) : (jointActionEquiv A i).symm p = insertAction p.1 p.2 := (rfl)

/-- Complementary product distribution $\pi_{-i} = \prod_{j \neq i} \pi_j$. -/
noncomputable def otherPMF {ι : Type*} [Fintype ι] {A : ι → Type*} (π : ∀ j, PMF (A j))
    (i : ι) : PMF (OtherAction A i) := by
  classical exact PMF.pi (fun j : {j : ι // j ≠ i} ↦ π j.1)

/-- Definitional unfolding of `otherPMF`. -/
theorem otherPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    (π : ∀ j, PMF (A j)) (i : ι) : otherPMF π i = PMF.pi (fun j : {j : ι // j ≠ i} ↦ π j.1) :=
  congrArg (fun inst : Fintype {j : ι // j ≠ i} ↦ @PMF.pi _ inst _ fun j ↦ π j.1)
    (Subsingleton.elim _ _)

/-- Evaluation of `otherPMF` as a finite product over agents $j \neq i$. -/
@[simp] theorem otherPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    (π : ∀ j, PMF (A j)) (i : ι) (a_neg : OtherAction A i) :
    otherPMF π i a_neg = ∏ j : {j : ι // j ≠ i}, π j.1 (a_neg j) := by
  rw [otherPMF_def, PMF.pi_apply]

/-- Updating agent $i$'s distribution leaves `otherPMF π i` unchanged. -/
@[simp] theorem otherPMF_update_self {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    (π : ∀ j, PMF (A j)) (i : ι) (p : PMF (A i)) :
    otherPMF (Function.update π i p) i = otherPMF π i := by
  ext a_neg; simp only [otherPMF_apply]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2]

/-- Factorization $\pi(a_i, a_{-i}) = \pi_i(a_i)\,\pi_{-i}(a_{-i})$ of a product PMF in `ℝ`. -/
theorem toReal_pi_insertAction {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    (π : ∀ j, PMF (A j)) {i : ι} (ai : A i) (a_neg : OtherAction A i) :
    (PMF.pi π (insertAction ai a_neg)).toReal =
      (π i ai).toReal * (otherPMF π i a_neg).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod, otherPMF_def, PMF.pi_apply, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1; · simp
  exact Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
    fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

/-- Fubini factorization of an expectation under a product PMF at agent $i$. -/
theorem sum_jointAction_pi_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (π : ∀ j, PMF (A j)) (i : ι) (f : JointAction A → ℝ) :
    ∑ a : JointAction A, (PMF.pi π a).toReal * f a =
      ∑ ai : A i, (π i ai).toReal *
        ∑ a_neg : OtherAction A i, (otherPMF π i a_neg).toReal * f (insertAction ai a_neg) := by
  rw [← Equiv.sum_comp (jointActionEquiv A i).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ai _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [jointActionEquiv_symm_apply, toReal_pi_insertAction, mul_assoc]

/-! ## Multi-Agent Stochastic Games, Decentralized Policies, and Softmax Parameterization -/

/-- Infinite-horizon $\gamma$-discounted multi-agent stochastic game with rewards in $[0, 1]$. -/
@[ext] structure StochasticGame (ι S : Type*) (A : ι → Type*) [Fintype S] where
  /-- Markovian state transition kernel. -/
  P : S → JointAction A → PMF S
  /-- Per-agent immediate reward functions $r_i : \mathcal{S} \times \mathcal{A} \to [0, 1]$. -/
  r : ι → S → JointAction A → ℝ
  /-- Immediate rewards are nonnegative. -/
  hr_nonneg : ∀ i s a, 0 ≤ r i s a
  /-- Immediate rewards are bounded above by $1$. -/
  hr_le_one : ∀ i s a, r i s a ≤ 1
  /-- Discount factor $\gamma \in (0, 1)$. -/
  γ : ℝ
  /-- Discount factor positivity $0 < \gamma$. -/
  hγ_pos : 0 < γ
  /-- Discount factor strict sub-unity $\gamma < 1$. -/
  hγ_lt_one : γ < 1
  /-- Initial state distribution $\rho \in \Delta(\mathcal{S})$. -/
  ρ : PMF S

/-- Decentralized stochastic policy profile $\pi = (\pi_i)_{i \in \iota}$. -/
abbrev DecentralizedPolicy (ι S : Type*) (A : ι → Type*) : Type _ := ∀ i : ι, S → PMF (A i)

/-- Induced joint state-conditional product policy $\prod_{i \in \iota} \pi_i(a_i \mid s)$. -/
noncomputable def jointPolicy {ι S : Type*} [Fintype ι] {A : ι → Type*}
    (π : DecentralizedPolicy ι S A) (s : S) : PMF (JointAction A) := PMF.pi (fun i ↦ π i s)

/-- Definitional unfolding of `jointPolicy`. -/
theorem jointPolicy_def {ι S : Type*} [Fintype ι] {A : ι → Type*}
    (π : DecentralizedPolicy ι S A) (s : S) : jointPolicy π s = PMF.pi (fun i ↦ π i s) := (rfl)

/-- Evaluation of `jointPolicy` at a joint action profile $\boldsymbol{a}$. -/
@[simp] theorem jointPolicy_apply {ι S : Type*} [Fintype ι] {A : ι → Type*}
    (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    jointPolicy π s a = ∏ i : ι, π i s (a i) := PMF.pi_apply _ _

private theorem jointPolicy_pure {ι : Type*} [Fintype ι] {A : ι → Type*} (a : JointAction A) :
    PMF.pi (fun i ↦ PMF.pure (a i)) = PMF.pure a := by
  ext a'; classical
  rw [PMF.pi_apply, PMF.pure_apply]; by_cases h : a' = a
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, a' i ≠ a i := not_forall.mp (mt funext h)
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])

/-- Tabular softmax policy $\pi_i(a_i \mid s) \propto \exp(\theta_i(s, a_i))$. -/
noncomputable def softmaxPolicy {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (θ : ∀ i : ι, S → A i → ℝ) : DecentralizedPolicy ι S A :=
  fun i s ↦ ProbabilityTheory.gibbsPMF 1 (θ i s)

/-- Definitional unfolding of `softmaxPolicy`. -/
theorem softmaxPolicy_def {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (θ : ∀ i : ι, S → A i → ℝ) :
    softmaxPolicy θ = fun i s ↦ ProbabilityTheory.gibbsPMF 1 (θ i s) := (rfl)

/-- Real probability formula for `softmaxPolicy` at agent $i$, state $s$, and action $a_i$. -/
@[simp] theorem toReal_softmaxPolicy_apply {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (θ : ∀ i : ι, S → A i → ℝ) (i : ι) (s : S) (ai : A i) :
    (softmaxPolicy θ i s ai).toReal =
      Real.exp (θ i s ai) / ∑ a' : A i, Real.exp (θ i s a') := by
  simp [softmaxPolicy, ProbabilityTheory.gibbsWeight_def]

/-- Strict interiority of a decentralized policy: every local action has positive probability. -/
def IsInteriorPolicy {ι S : Type*} {A : ι → Type*} (π : DecentralizedPolicy ι S A) : Prop :=
  ∀ i s a, 0 < (π i s a).toReal

/-- Definitional unfolding of `IsInteriorPolicy`. -/
theorem isInteriorPolicy_def {ι S : Type*} {A : ι → Type*} (π : DecentralizedPolicy ι S A) :
    IsInteriorPolicy π = ∀ i s a, 0 < (π i s a).toReal := (rfl)

/-- Characterization of `IsInteriorPolicy`. -/
@[simp] theorem isInteriorPolicy_iff {ι S : Type*} {A : ι → Type*}
    {π : DecentralizedPolicy ι S A} : IsInteriorPolicy π ↔ ∀ i s a, 0 < (π i s a).toReal := Iff.rfl

/-- Every softmax-parameterized policy lies in the strict interior of the policy simplex. -/
theorem isInteriorPolicy_softmaxPolicy {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (θ : ∀ i : ι, S → A i → ℝ) : IsInteriorPolicy (softmaxPolicy θ) :=
  fun i s a ↦ by
    rw [toReal_softmaxPolicy_apply]
    exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

namespace StochasticGame

section DiscountHelpers
variable {ι S : Type*} {A : ι → Type*} [Fintype S]

/-- Positivity $0 < 1 - \gamma$ of the effective horizon factor. -/
theorem one_sub_γ_pos (M : StochasticGame ι S A) : 0 < 1 - M.γ := sub_pos.mpr M.hγ_lt_one

/-- Nonvanishing $1 - \gamma \neq 0$ of the effective horizon factor. -/
theorem one_sub_γ_ne_zero (M : StochasticGame ι S A) : 1 - M.γ ≠ 0 := M.one_sub_γ_pos.ne'

/-- Expected general potential $\Phi^\pi(\rho) = \sum_{s \in \mathcal{S}} \rho(s)\,\Phi^\pi(s)$. -/
noncomputable def expectedGeneralPotential (M : StochasticGame ι S A)
    (Φ : DecentralizedPolicy ι S A → S → ℝ) (π : DecentralizedPolicy ι S A) : ℝ :=
  ∑ s : S, (M.ρ s).toReal * Φ π s

/-- Definitional unfolding of `expectedGeneralPotential`. -/
theorem expectedGeneralPotential_def (M : StochasticGame ι S A)
    (Φ : DecentralizedPolicy ι S A → S → ℝ) (π : DecentralizedPolicy ι S A) :
    M.expectedGeneralPotential Φ π = ∑ s : S, (M.ρ s).toReal * Φ π s := (rfl)

end DiscountHelpers

section ValueAndVisitation
variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [Fintype S] [∀ i, Fintype (A i)]

/-! ### Value, Q, Advantage, Marginalized Functions, Visitation, and Trajectory Sums -/

/-- State value function $V_g^\pi(s)$ evaluating reward $g$ under policy $\pi$. -/
noncomputable def evalValueFn (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) : S → ℝ := by
  classical exact ProbabilityTheory.randPolicyValue M.P g M.hγ_pos.le M.hγ_lt_one (jointPolicy π)

/-- Definitional unfolding of `evalValueFn`. -/
theorem evalValueFn_def [DecidableEq ι] (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) : M.evalValueFn g π =
      ProbabilityTheory.randPolicyValue M.P g M.hγ_pos.le M.hγ_lt_one (jointPolicy π) :=
  congrArg (fun inst : Fintype (JointAction A) ↦
    @ProbabilityTheory.randPolicyValue S (JointAction A) _ inst M.P g M.γ M.hγ_pos.le
      M.hγ_lt_one (jointPolicy π)) (Subsingleton.elim _ _)

/-- Pointwise Bellman fixed-point equation for `evalValueFn`. -/
theorem evalValueFn_eq_bellman [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (π : DecentralizedPolicy ι S A) (s : S) :
    M.evalValueFn g π s = ∑ a : JointAction A, (jointPolicy π s a).toReal *
      (g s a + M.γ * ∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s') := by
  have h := congr_fun (ProbabilityTheory.randPolicyBellmanOp_randPolicyValue M.P g
    M.hγ_pos.le M.hγ_lt_one (jointPolicy π)) s
  simpa only [ProbabilityTheory.randPolicyBellmanOp_apply,
    ProbabilityTheory.bellmanActionVal_def, ← evalValueFn_def] using h.symm

/-- Additivity of `evalValueFn` in the reward function $g$. -/
theorem evalValueFn_add (M : StochasticGame ι S A) (g₁ g₂ : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s : S) :
    M.evalValueFn (fun s' a ↦ g₁ s' a + g₂ s' a) π s =
      M.evalValueFn g₁ π s + M.evalValueFn g₂ π s := by
  classical
  have huniq := ProbabilityTheory.randPolicyValue_unique M.P (fun s' a ↦ g₁ s' a + g₂ s' a)
    M.hγ_pos.le M.hγ_lt_one (jointPolicy π)
    (v := fun s' ↦ M.evalValueFn g₁ π s' + M.evalValueFn g₂ π s') (by
      ext s'; rw [ProbabilityTheory.randPolicyBellmanOp_apply, M.evalValueFn_eq_bellman g₁ π s',
        M.evalValueFn_eq_bellman g₂ π s', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [ProbabilityTheory.bellmanActionVal_def, mul_add, Finset.mul_sum,
          Finset.sum_add_distrib]; ring)
  rw [← evalValueFn_def] at huniq; exact (congr_fun huniq s).symm

/-- Subtraction linearity of `evalValueFn` in the reward function $g$. -/
theorem evalValueFn_sub (M : StochasticGame ι S A) (g₁ g₂ : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s : S) :
    M.evalValueFn (fun s' a ↦ g₁ s' a - g₂ s' a) π s =
      M.evalValueFn g₁ π s - M.evalValueFn g₂ π s := by
  classical
  have huniq := ProbabilityTheory.randPolicyValue_unique M.P (fun s' a ↦ g₁ s' a - g₂ s' a)
    M.hγ_pos.le M.hγ_lt_one (jointPolicy π)
    (v := fun s' ↦ M.evalValueFn g₁ π s' - M.evalValueFn g₂ π s') (by
      ext s'; rw [ProbabilityTheory.randPolicyBellmanOp_apply, M.evalValueFn_eq_bellman g₁ π s',
        M.evalValueFn_eq_bellman g₂ π s', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [ProbabilityTheory.bellmanActionVal_def, mul_add, mul_sub, Finset.mul_sum,
          Finset.sum_sub_distrib]; ring)
  rw [← evalValueFn_def] at huniq; exact (congr_fun huniq s).symm

/-- Nonnegativity of `evalValueFn` when the reward function $g$ is nonnegative. -/
theorem evalValueFn_nonneg (M : StochasticGame ι S A) {g : S → JointAction A → ℝ}
    (hg : ∀ s a, 0 ≤ g s a) (π : DecentralizedPolicy ι S A) (s : S) :
    0 ≤ M.evalValueFn g π s := by
  classical
  rw [evalValueFn_def]
  refine ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp M.P g M.hγ_pos.le
    M.hγ_lt_one (jointPolicy π) (v := 0) (fun s' ↦ ?_) s
  rw [Pi.zero_apply, ProbabilityTheory.randPolicyBellmanOp_apply]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  rw [ProbabilityTheory.bellmanActionVal_zero_val]; exact hg s' a

/-- Upper bound $V_g^\pi(s) \le B / (1 - \gamma)$ when $g(s, a) \le B$ everywhere. -/
theorem evalValueFn_le (M : StochasticGame ι S A) {g : S → JointAction A → ℝ} {B : ℝ}
    (hg : ∀ s a, g s a ≤ B) (π : DecentralizedPolicy ι S A) (s : S) :
    M.evalValueFn g π s ≤ B / (1 - M.γ) := by
  classical
  rw [evalValueFn_def]
  refine ProbabilityTheory.randPolicyValue_le_of_randPolicyBellmanOp_le M.P g M.hγ_pos.le
    M.hγ_lt_one (jointPolicy π) (v := Function.const S (B / (1 - M.γ))) (fun s' ↦ ?_) s
  rw [Function.const_apply, ProbabilityTheory.randPolicyBellmanOp_apply]
  refine sum_pmf_mul_le (jointPolicy π s') fun a ↦ ?_
  rw [ProbabilityTheory.bellmanActionVal_def]
  simp only [Function.const_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hB : B + M.γ * (B / (1 - M.γ)) = B / (1 - M.γ) := by
    have := M.one_sub_γ_ne_zero; field_simp; ring
  linarith [hg s' a]

/-- Expected state value $V_g^\pi(\mu) = \mathbb{E}_{s \sim \mu}[V_g^\pi(s)]$. -/
noncomputable def expectedEvalValueFn (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (μ : PMF S) (π : DecentralizedPolicy ι S A) : ℝ := ∑ s : S, (μ s).toReal * M.evalValueFn g π s

/-- Definitional unfolding of `expectedEvalValueFn`. -/
theorem expectedEvalValueFn_def (M : StochasticGame ι S A) (g : S → JointAction A → ℝ) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) :
    M.expectedEvalValueFn g μ π = ∑ s : S, (μ s).toReal * M.evalValueFn g π s := (rfl)

/-- Evaluating `expectedEvalValueFn` at `PMF.pure s₀` recovers `evalValueFn` at `s₀`. -/
@[simp] theorem expectedEvalValueFn_pure (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (s₀ : S) (π : DecentralizedPolicy ι S A) :
    M.expectedEvalValueFn g (PMF.pure s₀) π = M.evalValueFn g π s₀ := by
  classical
  rw [expectedEvalValueFn_def]; simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Subtraction linearity of `expectedEvalValueFn` in the reward function $g$. -/
theorem expectedEvalValueFn_sub (M : StochasticGame ι S A) (g₁ g₂ : S → JointAction A → ℝ)
    (μ : PMF S) (π : DecentralizedPolicy ι S A) :
    M.expectedEvalValueFn (fun s a ↦ g₁ s a - g₂ s a) μ π =
      M.expectedEvalValueFn g₁ μ π - M.expectedEvalValueFn g₂ μ π := by
  simp only [expectedEvalValueFn_def, M.evalValueFn_sub, mul_sub, Finset.sum_sub_distrib]

/-- Nonnegativity of `expectedEvalValueFn` when $g \ge 0$. -/
theorem expectedEvalValueFn_nonneg (M : StochasticGame ι S A) {g : S → JointAction A → ℝ}
    (hg : ∀ s a, 0 ≤ g s a) (μ : PMF S) (π : DecentralizedPolicy ι S A) :
    0 ≤ M.expectedEvalValueFn g μ π :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.evalValueFn_nonneg hg π s)

/-- Upper bound $V_g^\pi(\mu) \le B / (1 - \gamma)$ when $g(s, a) \le B$ everywhere. -/
theorem expectedEvalValueFn_le (M : StochasticGame ι S A) {g : S → JointAction A → ℝ} {B : ℝ}
    (hg : ∀ s a, g s a ≤ B) (μ : PMF S) (π : DecentralizedPolicy ι S A) :
    M.expectedEvalValueFn g μ π ≤ B / (1 - M.γ) := sum_pmf_mul_le μ (M.evalValueFn_le hg π)

/-- State-action value function $Q_g^\pi(s, \boldsymbol{a})$ for reward function $g$. -/
noncomputable def evalQFn (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) : ℝ :=
  ProbabilityTheory.bellmanActionVal M.P g M.γ (M.evalValueFn g π) s a

/-- Definitional unfolding of `evalQFn`. -/
theorem evalQFn_def (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) :
    M.evalQFn g π = ProbabilityTheory.bellmanActionVal M.P g M.γ (M.evalValueFn g π) := (rfl)

/-- Explicit Bellman evaluation formula for `evalQFn`. -/
@[simp] theorem evalQFn_apply (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    M.evalQFn g π s a = g s a + M.γ * ∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s' :=
  ProbabilityTheory.bellmanActionVal_def M.P g M.γ (M.evalValueFn g π) s a

/-- Expectation of `evalQFn` under `jointPolicy π s` recovers `evalValueFn`. -/
theorem sum_jointPolicy_mul_evalQFn [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (π : DecentralizedPolicy ι S A) (s : S) :
    ∑ a : JointAction A, (jointPolicy π s a).toReal * M.evalQFn g π s a = M.evalValueFn g π s := by
  simpa only [evalQFn_apply] using (M.evalValueFn_eq_bellman g π s).symm

/-- Subtraction linearity of `evalQFn` in the reward function $g$. -/
theorem evalQFn_sub (M : StochasticGame ι S A) (g₁ g₂ : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    M.evalQFn (fun s' a' ↦ g₁ s' a' - g₂ s' a') π s a =
      M.evalQFn g₁ π s a - M.evalQFn g₂ π s a := by
  simp only [evalQFn_apply, M.evalValueFn_sub, mul_sub, Finset.sum_sub_distrib]; ring

/-- Nonnegativity of `evalQFn` when $g \ge 0$. -/
theorem evalQFn_nonneg (M : StochasticGame ι S A) {g : S → JointAction A → ℝ}
    (hg : ∀ s a, 0 ≤ g s a) (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    0 ≤ M.evalQFn g π s a := by
  rw [evalQFn_apply]; exact add_nonneg (hg s a) (mul_nonneg M.hγ_pos.le
    (Finset.sum_nonneg fun t _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.evalValueFn_nonneg hg π t)))

/-- Upper bound $Q_g^\pi(s, a) \le B / (1 - \gamma)$ when $g(s, a) \le B$ everywhere. -/
theorem evalQFn_le (M : StochasticGame ι S A) {g : S → JointAction A → ℝ} {B : ℝ}
    (hg : ∀ s a, g s a ≤ B) (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    M.evalQFn g π s a ≤ B / (1 - M.γ) := by
  rw [evalQFn_apply]; have hsum := sum_pmf_mul_le (M.P s a) (M.evalValueFn_le hg π)
  have hB : B + M.γ * (B / (1 - M.γ)) = B / (1 - M.γ) := by
    have := M.one_sub_γ_ne_zero; field_simp; ring
  linarith [hg s a, mul_le_mul_of_nonneg_left hsum M.hγ_pos.le]

/-- Advantage function $A_g^\pi(s, \boldsymbol{a}) = Q_g^\pi(s, \boldsymbol{a}) - V_g^\pi(s)$. -/
noncomputable def evalAdvFn (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) : ℝ :=
  M.evalQFn g π s a - M.evalValueFn g π s

/-- Definitional unfolding of `evalAdvFn`. -/
theorem evalAdvFn_def (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) :
    M.evalAdvFn g π = fun s a ↦ M.evalQFn g π s a - M.evalValueFn g π s := (rfl)

/-- Evaluation formula for `evalAdvFn`. -/
@[simp] theorem evalAdvFn_apply (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    M.evalAdvFn g π s a = M.evalQFn g π s a - M.evalValueFn g π s := (rfl)

/-- The joint-policy expectation of `evalAdvFn` vanishes at every state. -/
theorem sum_jointPolicy_mul_evalAdvFn_eq_zero [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (π : DecentralizedPolicy ι S A) (s : S) :
    ∑ a : JointAction A, (jointPolicy π s a).toReal * M.evalAdvFn g π s a = 0 := by
  simp only [evalAdvFn_apply, mul_sub, Finset.sum_sub_distrib, M.sum_jointPolicy_mul_evalQFn,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, sub_self]

/-- Uniform magnitude bound $|A_g^\pi(s, a)| \le B / (1 - \gamma)$ when $0 \le g(s, a) \le B$. -/
theorem abs_evalAdvFn_le (M : StochasticGame ι S A) {g : S → JointAction A → ℝ} {B : ℝ}
    (hg₀ : ∀ s a, 0 ≤ g s a) (hgB : ∀ s a, g s a ≤ B)
    (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    |M.evalAdvFn g π s a| ≤ B / (1 - M.γ) := by
  rw [evalAdvFn_apply, abs_sub_le_iff]; constructor <;> linarith [M.evalQFn_nonneg hg₀ π s a,
    M.evalQFn_le hgB π s a, M.evalValueFn_nonneg hg₀ π s, M.evalValueFn_le hgB π s]

/-- Subtraction linearity of `evalAdvFn` in the reward function $g$. -/
theorem evalAdvFn_sub (M : StochasticGame ι S A) (g₁ g₂ : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s : S) (a : JointAction A) :
    M.evalAdvFn (fun s' a' ↦ g₁ s' a' - g₂ s' a') π s a =
      M.evalAdvFn g₁ π s a - M.evalAdvFn g₂ π s a := by
  simp only [evalAdvFn_apply, M.evalQFn_sub, M.evalValueFn_sub]; ring

/-- Marginalized Q-function $\bar{Q}_{g, i}^\pi(s, a_i)$ with respect to reward $g$. -/
noncomputable def evalMarginalQFn [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) : ℝ :=
  ∑ a_neg, (otherPMF (fun j ↦ π j s) i a_neg).toReal * M.evalQFn g π s (insertAction ai a_neg)

/-- Definitional unfolding of `evalMarginalQFn`. -/
theorem evalMarginalQFn_def [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) :
    M.evalMarginalQFn g i π s ai = ∑ a_neg : OtherAction A i,
      (otherPMF (fun j ↦ π j s) i a_neg).toReal * M.evalQFn g π s (insertAction ai a_neg) := (rfl)

/-- Subtraction linearity of `evalMarginalQFn` in the reward function $g$. -/
theorem evalMarginalQFn_sub [DecidableEq ι] (M : StochasticGame ι S A)
    (g₁ g₂ : S → JointAction A → ℝ) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) :
    M.evalMarginalQFn (fun s' a' ↦ g₁ s' a' - g₂ s' a') i π s ai =
      M.evalMarginalQFn g₁ i π s ai - M.evalMarginalQFn g₂ i π s ai := by
  simp only [evalMarginalQFn_def, M.evalQFn_sub, mul_sub, Finset.sum_sub_distrib]

/-- Marginalized advantage function $\bar{A}_{g, i}^\pi(s, a_i)$ with respect to reward $g$. -/
noncomputable def evalMarginalAdvFn [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) : ℝ :=
  ∑ a_neg, (otherPMF (fun j ↦ π j s) i a_neg).toReal * M.evalAdvFn g π s (insertAction ai a_neg)

/-- Definitional unfolding of `evalMarginalAdvFn`. -/
theorem evalMarginalAdvFn_def [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) :
    M.evalMarginalAdvFn g i π s ai = ∑ a_neg : OtherAction A i,
      (otherPMF (fun j ↦ π j s) i a_neg).toReal * M.evalAdvFn g π s (insertAction ai a_neg) :=
  (rfl)

/-- Decomposition $\bar{A}_{g, i}^\pi(s, a_i) = \bar{Q}_{g, i}^\pi(s, a_i) - V_g^\pi(s)$. -/
theorem evalMarginalAdvFn_eq_sub_evalValueFn [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) :
    M.evalMarginalAdvFn g i π s ai = M.evalMarginalQFn g i π s ai - M.evalValueFn g π s := by
  simp only [evalMarginalAdvFn_def, evalMarginalQFn_def, evalAdvFn_apply, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Local-policy expectation $\sum_{a_i} \pi_i(a_i \mid s)\,\bar{A}_{g, i}^\pi(s, a_i) = 0$. -/
theorem sum_policy_mul_evalMarginalAdvFn_eq_zero [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) :
    ∑ ai : A i, (π i s ai).toReal * M.evalMarginalAdvFn g i π s ai = 0 := by
  rw [← M.sum_jointPolicy_mul_evalAdvFn_eq_zero g π s, jointPolicy_def,
    sum_jointAction_pi_mul (fun j ↦ π j s) i (M.evalAdvFn g π s)]
  rfl

/-- Subtraction linearity of `evalMarginalAdvFn` in the reward function $g$. -/
theorem evalMarginalAdvFn_sub [DecidableEq ι] (M : StochasticGame ι S A)
    (g₁ g₂ : S → JointAction A → ℝ) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) :
    M.evalMarginalAdvFn (fun s' a' ↦ g₁ s' a' - g₂ s' a') i π s ai =
      M.evalMarginalAdvFn g₁ i π s ai - M.evalMarginalAdvFn g₂ i π s ai := by
  simp only [evalMarginalAdvFn_def, M.evalAdvFn_sub, mul_sub, Finset.sum_sub_distrib]

/-! ### Agent-Indexed Value, Q, Advantage, and Marginalized Functions -/

/-- Agent $i$'s state value function $V_i^\pi(s)$. -/
noncomputable def valueFn (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) :
    S → ℝ := M.evalValueFn (M.r i) π

/-- Definitional unfolding of `valueFn`. -/
theorem valueFn_def (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) :
    M.valueFn i π = M.evalValueFn (M.r i) π := (rfl)

/-- Nonnegativity $0 \le V_i^\pi(s)$ of agent $i$'s state value function. -/
theorem valueFn_nonneg (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A)
    (s : S) : 0 ≤ M.valueFn i π s := M.evalValueFn_nonneg (M.hr_nonneg i) π s

/-- Upper bound $V_i^\pi(s) \le 1 / (1 - \gamma)$ on agent $i$'s state value function. -/
theorem valueFn_le (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (s : S) :
    M.valueFn i π s ≤ 1 / (1 - M.γ) := M.evalValueFn_le (M.hr_le_one i) π s

/-- Agent $i$'s expected value $V_i^\pi(\rho) = \mathbb{E}_{s \sim \rho}[V_i^\pi(s)]$. -/
noncomputable def expectedValueFn (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) : ℝ := M.expectedEvalValueFn (M.r i) M.ρ π

/-- Definitional unfolding of `expectedValueFn`. -/
theorem expectedValueFn_def (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) :
    M.expectedValueFn i π = M.expectedEvalValueFn (M.r i) M.ρ π := (rfl)

/-- Nonnegativity $0 \le V_i^\pi(\rho)$ of agent $i$'s expected value. -/
theorem expectedValueFn_nonneg (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) :
    0 ≤ M.expectedValueFn i π := M.expectedEvalValueFn_nonneg (M.hr_nonneg i) M.ρ π

/-- Upper bound $V_i^\pi(\rho) \le 1 / (1 - \gamma)$ on agent $i$'s expected value. -/
theorem expectedValueFn_le (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) :
    M.expectedValueFn i π ≤ 1 / (1 - M.γ) := M.expectedEvalValueFn_le (M.hr_le_one i) M.ρ π

/-- Agent $i$'s state-action value function $Q_i^\pi(s, \boldsymbol{a})$. -/
noncomputable def qFn (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (s : S)
    (a : JointAction A) : ℝ := M.evalQFn (M.r i) π s a

/-- Definitional unfolding of `qFn`. -/
theorem qFn_def (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) :
    M.qFn i π = M.evalQFn (M.r i) π := (rfl)

/-- Nonnegativity $0 \le Q_i^\pi(s, \boldsymbol{a})$. -/
theorem qFn_nonneg (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (s : S)
    (a : JointAction A) : 0 ≤ M.qFn i π s a := M.evalQFn_nonneg (M.hr_nonneg i) π s a

/-- Upper bound $Q_i^\pi(s, \boldsymbol{a}) \le 1 / (1 - \gamma)$. -/
theorem qFn_le (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (s : S)
    (a : JointAction A) : M.qFn i π s a ≤ 1 / (1 - M.γ) := M.evalQFn_le (M.hr_le_one i) π s a

/-- Agent $i$'s advantage function $A_i^\pi(s, \boldsymbol{a}) = Q_i^\pi - V_i^\pi$. -/
noncomputable def advFn (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (s : S)
    (a : JointAction A) : ℝ := M.evalAdvFn (M.r i) π s a

/-- Definitional unfolding of `advFn`. -/
theorem advFn_def (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) :
    M.advFn i π = M.evalAdvFn (M.r i) π := (rfl)

/-- Evaluation formula `A_i^\pi(s, a) = Q_i^\pi(s, a) - V_i^\pi(s)`. -/
@[simp] theorem advFn_apply (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A)
    (s : S) (a : JointAction A) : M.advFn i π s a = M.qFn i π s a - M.valueFn i π s := (rfl)

/-- Uniform magnitude bound $|A_i^\pi(s, \boldsymbol{a})| \le 1 / (1 - \gamma)$. -/
theorem abs_advFn_le (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (s : S)
    (a : JointAction A) : |M.advFn i π s a| ≤ 1 / (1 - M.γ) :=
  M.abs_evalAdvFn_le (M.hr_nonneg i) (M.hr_le_one i) π s a

/-- Agent $i$'s marginalized Q-function $\bar{Q}_i^\pi(s, a_i)$. -/
noncomputable def marginalQFn [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) : ℝ := M.evalMarginalQFn (M.r i) i π s ai

/-- Definitional unfolding of `marginalQFn`. -/
theorem marginalQFn_def [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) : M.marginalQFn i π = M.evalMarginalQFn (M.r i) i π := (rfl)

/-- Nonnegativity $0 \le \bar{Q}_i^\pi(s, a_i)$. -/
theorem marginalQFn_nonneg [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) : 0 ≤ M.marginalQFn i π s ai :=
  Finset.sum_nonneg fun a_neg _ ↦
    mul_nonneg ENNReal.toReal_nonneg (M.qFn_nonneg i π s (insertAction ai a_neg))

/-- Upper bound $\bar{Q}_i^\pi(s, a_i) \le 1 / (1 - \gamma)$. -/
theorem marginalQFn_le [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) : M.marginalQFn i π s ai ≤ 1 / (1 - M.γ) :=
  sum_pmf_mul_le (otherPMF (fun j ↦ π j s) i) fun a_neg ↦ M.qFn_le i π s (insertAction ai a_neg)

/-- Agent $i$'s marginalized advantage function $\bar{A}_i^\pi(s, a_i)$. -/
noncomputable def marginalAdvFn [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) : ℝ := M.evalMarginalAdvFn (M.r i) i π s ai

/-- Definitional unfolding of `marginalAdvFn`. -/
theorem marginalAdvFn_def [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) :
    M.marginalAdvFn i π = M.evalMarginalAdvFn (M.r i) i π := (rfl)

/-- Decomposition $\bar{A}_i^\pi(s, a_i) = \bar{Q}_i^\pi(s, a_i) - V_i^\pi(s)$. -/
theorem marginalAdvFn_eq_sub_valueFn [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) :
    M.marginalAdvFn i π s ai = M.marginalQFn i π s ai - M.valueFn i π s :=
  M.evalMarginalAdvFn_eq_sub_evalValueFn (M.r i) i π s ai

/-- Local-policy expectation $\sum_{a_i} \pi_i(a_i \mid s)\,\bar{A}_i^\pi(s, a_i) = 0$. -/
theorem sum_policy_mul_marginalAdvFn_eq_zero [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) :
    ∑ ai : A i, (π i s ai).toReal * M.marginalAdvFn i π s ai = 0 :=
  M.sum_policy_mul_evalMarginalAdvFn_eq_zero (M.r i) i π s

/-! ### Discounted State Visitation Distribution and Trajectory Series -/

/-- Normalized discounted state visitation distribution $d_\mu^\pi(s)$ from $\mu$. -/
noncomputable def stateVisitationFrom (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s : S) : ℝ := by
  classical
  exact (1 - M.γ) * ProbabilityTheory.stateOccupancy M.P M.hγ_pos.le M.hγ_lt_one
    (fun s' ↦ (μ s').toReal) (jointPolicy π) s

/-- Definitional unfolding of `stateVisitationFrom`. -/
theorem stateVisitationFrom_def [DecidableEq ι] (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s : S) :
    M.stateVisitationFrom μ π s = (1 - M.γ) * ProbabilityTheory.stateOccupancy M.P M.hγ_pos.le
      M.hγ_lt_one (fun s' ↦ (μ s').toReal) (jointPolicy π) s :=
  congrArg (fun inst : Fintype (JointAction A) ↦
    (1 - M.γ) * @ProbabilityTheory.stateOccupancy S (JointAction A) _ inst M.P M.γ M.hγ_pos.le
      M.hγ_lt_one (fun s' ↦ (μ s').toReal) (jointPolicy π) s) (Subsingleton.elim _ _)

/-- Normalized discounted state visitation distribution $d_\rho^\pi(s)$ under $\rho$. -/
noncomputable def stateVisitation (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : S → ℝ := M.stateVisitationFrom M.ρ π

/-- Definitional unfolding of `stateVisitation`. -/
theorem stateVisitation_def (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) :
    M.stateVisitation π = M.stateVisitationFrom M.ρ π := (rfl)

/-- Nonnegativity $0 \le d_\mu^\pi(s)$ of the state visitation distribution. -/
theorem stateVisitationFrom_nonneg (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s : S) : 0 ≤ M.stateVisitationFrom μ π s := by
  classical
  rw [stateVisitationFrom_def]
  exact mul_nonneg M.one_sub_γ_pos.le (ProbabilityTheory.stateOccupancy_nonneg M.P M.hγ_pos.le
    M.hγ_lt_one (fun _ ↦ ENNReal.toReal_nonneg) (jointPolicy π) s)

/-- Nonnegativity $0 \le d_\rho^\pi(s)$ under the initial distribution $\rho$. -/
theorem stateVisitation_nonneg (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A)
    (s : S) : 0 ≤ M.stateVisitation π s := M.stateVisitationFrom_nonneg M.ρ π s

/-- Bellman flow balance equation for `stateVisitationFrom`. -/
theorem stateVisitationFrom_flow_eq [DecidableEq ι] (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s' : S) :
    M.stateVisitationFrom μ π s' - M.γ * ∑ s : S, ∑ a : JointAction A,
      M.stateVisitationFrom μ π s * (jointPolicy π s a).toReal * (M.P s a s').toReal =
      (1 - M.γ) * (μ s').toReal := by
  have hmul := congr_arg ((1 - M.γ) * ·) (ProbabilityTheory.stateOccupancy_flow_eq M.P
    M.hγ_pos.le M.hγ_lt_one (fun s ↦ (μ s).toReal) (jointPolicy π) s')
  simp only [mul_sub] at hmul; rw [← hmul, stateVisitationFrom_def]; congr 1
  simp only [stateVisitationFrom_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Normalization $\sum_{s \in \mathcal{S}} d_\mu^\pi(s) = 1$ of `stateVisitationFrom`. -/
@[simp] theorem sum_stateVisitationFrom_eq_one (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) : ∑ s : S, M.stateVisitationFrom μ π s = 1 := by
  classical
  have hsum := (ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow M.P M.hγ_pos.le
    M.hγ_lt_one (μ := fun s ↦ (μ s).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (jointPolicy π)).one_sub_mul_sum_eq
  simp only [ProbabilityTheory.policyOccupancyFlow_apply, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one] at hsum
  simp only [stateVisitationFrom_def, ← Finset.mul_sum, hsum]

/-- Normalization $\sum_{s \in \mathcal{S}} d_\rho^\pi(s) = 1$ of `stateVisitation`. -/
@[simp] theorem sum_stateVisitation_eq_one (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : ∑ s : S, M.stateVisitation π s = 1 :=
  M.sum_stateVisitationFrom_eq_one M.ρ π

/-- Upper bound $d_\mu^\pi(s) \le 1$ on the state visitation probability of any state. -/
theorem stateVisitationFrom_le_one (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s : S) : M.stateVisitationFrom μ π s ≤ 1 := by
  rw [← M.sum_stateVisitationFrom_eq_one μ π]
  exact Finset.single_le_sum (fun s' _ ↦ M.stateVisitationFrom_nonneg μ π s') (Finset.mem_univ s)

/-- Initial-measure lower bound $(1 - \gamma)\,\mu(s) \le d_\mu^\pi(s)$. -/
theorem mul_init_le_stateVisitationFrom (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s : S) :
    (1 - M.γ) * (μ s).toReal ≤ M.stateVisitationFrom μ π s := by
  classical
  rw [← M.stateVisitationFrom_flow_eq μ π s]
  exact sub_le_self _ (mul_nonneg M.hγ_pos.le (Finset.sum_nonneg fun s' _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (mul_nonneg (M.stateVisitationFrom_nonneg μ π s') ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg))

/-- Occupancy formula $V_g^\pi(\mu) = \frac{1}{1-\gamma}\sum_{s, a} d_\mu^\pi(s)\pi(a\mid s)g$. -/
theorem expectedEvalValueFn_eq_sum_stateVisitationFrom [DecidableEq ι]
    (M : StochasticGame ι S A) (g : S → JointAction A → ℝ) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) :
    M.expectedEvalValueFn g μ π = 1 / (1 - M.γ) * ∑ s : S, M.stateVisitationFrom μ π s *
      ∑ a : JointAction A, (jointPolicy π s a).toReal * g s a := by
  have hocc := ProbabilityTheory.sum_policyOccupancyFlow_mul_reward M.P g M.hγ_pos.le
    M.hγ_lt_one (fun s ↦ (μ s).toReal) (jointPolicy π)
  rw [expectedEvalValueFn_def]; simp_rw [M.evalValueFn_def g π]; rw [← hocc, Finset.mul_sum]
  have := M.one_sub_γ_ne_zero; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stateVisitationFrom_def, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ProbabilityTheory.policyOccupancyFlow_apply]; field_simp

/-- $t$-step trajectory state distribution $\mathbb{P}^\pi(s_t = s \mid s_0 \sim \mu)$. -/
noncomputable def trajStateProb (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) : ℕ → S → ℝ
  | 0 => fun s ↦ (μ s).toReal
  | t + 1 => fun s' ↦ by
      classical
      exact ∑ s : S, ∑ a : JointAction A,
        M.trajStateProb μ π t s * (jointPolicy π s a).toReal * (M.P s a s').toReal

/-- Time-$0$ trajectory state distribution equals $\mu$. -/
@[simp] theorem trajStateProb_zero (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s : S) : M.trajStateProb μ π 0 s = (μ s).toReal := (rfl)

/-- One-step Chapman–Kolmogorov recursion for `trajStateProb`. -/
@[simp] theorem trajStateProb_succ [DecidableEq ι] (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (t : ℕ) (s' : S) :
    M.trajStateProb μ π (t + 1) s' = ∑ s : S, ∑ a : JointAction A,
      M.trajStateProb μ π t s * (jointPolicy π s a).toReal * (M.P s a s').toReal := by
  conv_lhs => unfold trajStateProb
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg
    (fun inst : Fintype (JointAction A) ↦ @Finset.sum _ _ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ _)

private theorem trajStateProb_nonneg (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) : ∀ (t : ℕ) (s : S), 0 ≤ M.trajStateProb μ π t s
  | 0, _ => ENNReal.toReal_nonneg
  | t + 1, s' => by
      classical
      rw [trajStateProb_succ]
      exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (mul_nonneg (M.trajStateProb_nonneg μ π t s) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

private theorem sum_trajStateProb_eq_one (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) : ∀ t : ℕ, ∑ s : S, M.trajStateProb μ π t s = 1
  | 0 => PMF.sum_toReal_eq_one μ
  | t + 1 => by
      classical
      simp only [trajStateProb_succ]; rw [Finset.sum_comm]
      have h1 : ∀ s : S, ∑ s' : S, ∑ a : JointAction A,
            M.trajStateProb μ π t s * (jointPolicy π s a).toReal * (M.P s a s').toReal =
          M.trajStateProb μ π t s := fun s ↦ by
        rw [Finset.sum_comm]; simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      simp_rw [h1]; exact M.sum_trajStateProb_eq_one μ π t

private theorem hasSum_stateOccupancy [DecidableEq ι] (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s : S) :
    HasSum (fun t : ℕ ↦ M.γ ^ t * M.trajStateProb μ π t s)
      (ProbabilityTheory.stateOccupancy M.P M.hγ_pos.le M.hγ_lt_one
        (fun s' ↦ (μ s').toReal) (jointPolicy π) s) := by
  let B := ProbabilityTheory.occupancyAdjointLp M.P M.γ (fun s' ↦ (μ s').toReal) (jointPolicy π)
  have hB := ProbabilityTheory.contractingWith_occupancyAdjointLp M.P M.hγ_pos.le M.hγ_lt_one
    (fun s' ↦ (μ s').toReal) (jointPolicy π)
  have hiter : ∀ (n : ℕ) (s' : S),
      (B^[n] 0).ofLp s' = ∑ t ∈ Finset.range n, M.γ ^ t * M.trajStateProb μ π t s' := by
    intro n; induction n with
    | zero => intro s'; simp
    | succ n ih =>
      intro s'; rw [Function.iterate_succ_apply' B n 0, ProbabilityTheory.ofLp_occupancyAdjointLp,
        ProbabilityTheory.occupancyAdjointOp_apply, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, trajStateProb_zero, add_comm ((μ s').toReal)]; congr 1
      rw [Finset.mul_sum]
      have hstep : ∀ s₀ : S, M.γ * ∑ a : JointAction A,
            (B^[n] 0).ofLp s₀ * (jointPolicy π s₀ a).toReal * (M.P s₀ a s').toReal =
          ∑ t ∈ Finset.range n, ∑ a : JointAction A, M.γ ^ (t + 1) *
            (M.trajStateProb μ π t s₀ * (jointPolicy π s₀ a).toReal * (M.P s₀ a s').toReal) :=
        fun s₀ ↦ by
          rw [Finset.mul_sum, ← Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [ih s₀, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']; ring
      simp_rw [hstep]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ by simp only [trajStateProb_succ, Finset.mul_sum]
  have htend : Filter.Tendsto (fun n ↦ ∑ t ∈ Finset.range n, M.γ ^ t * M.trajStateProb μ π t s)
      Filter.atTop (nhds (ProbabilityTheory.stateOccupancy M.P M.hγ_pos.le M.hγ_lt_one
        (fun s' ↦ (μ s').toReal) (jointPolicy π) s)) := by
    simp_rw [← hiter _ s]; rw [ProbabilityTheory.stateOccupancy_def]
    exact ((continuous_apply s).comp (PiLp.continuous_ofLp 1 (fun _ : S ↦ ℝ))).tendsto _ |>.comp
      (hB.tendsto_iterate_fixedPoint 0)
  refine (Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg M.hγ_pos.le t)
      (M.trajStateProb_nonneg μ π t s))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg M.hγ_pos.le t) ?_)
    (summable_geometric_of_lt_one M.hγ_pos.le M.hγ_lt_one)).hasSum_iff_tendsto_nat.mpr htend
  rw [← M.sum_trajStateProb_eq_one μ π t]
  exact Finset.single_le_sum (fun s' _ ↦ M.trajStateProb_nonneg μ π t s') (Finset.mem_univ s)

/-- Infinite-horizon trajectory series identity for `stateVisitationFrom`. -/
theorem hasSum_stateVisitationFrom (M : StochasticGame ι S A) (μ : PMF S)
    (π : DecentralizedPolicy ι S A) (s : S) :
    HasSum (fun t : ℕ ↦ (1 - M.γ) * M.γ ^ t * M.trajStateProb μ π t s)
      (M.stateVisitationFrom μ π s) := by
  classical
  simpa only [mul_assoc, stateVisitationFrom_def] using
    (M.hasSum_stateOccupancy μ π s).mul_left (1 - M.γ)

/-- Expected step-$t$ immediate reward $\mathbb{E}^\pi[g(s_t, \boldsymbol{a}_t) \mid s_0]$. -/
noncomputable def trajStepReward (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (t : ℕ) (s₀ : S) : ℝ := by
  classical
  exact ∑ s : S, ∑ a : JointAction A,
    M.trajStateProb (PMF.pure s₀) π t s * (jointPolicy π s a).toReal * g s a

/-- Definitional unfolding of `trajStepReward`. -/
theorem trajStepReward_def [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (π : DecentralizedPolicy ι S A) (t : ℕ) (s₀ : S) :
    M.trajStepReward g π t s₀ = ∑ s : S, ∑ a : JointAction A,
      M.trajStateProb (PMF.pure s₀) π t s * (jointPolicy π s a).toReal * g s a :=
  Finset.sum_congr rfl fun _ _ ↦ congrArg
    (fun inst : Fintype (JointAction A) ↦ @Finset.sum _ _ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ _)

/-- Infinite-horizon discounted trajectory series identity for `evalValueFn`. -/
theorem hasSum_evalValueFn (M : StochasticGame ι S A) (g : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) (s₀ : S) :
    HasSum (fun t : ℕ ↦ M.γ ^ t * M.trajStepReward g π t s₀) (M.evalValueFn g π s₀) := by
  classical
  have hterm : ∀ (s : S) (a : JointAction A),
      HasSum (fun t : ℕ ↦
          M.γ ^ t * (M.trajStateProb (PMF.pure s₀) π t s * (jointPolicy π s a).toReal * g s a))
        (ProbabilityTheory.policyOccupancyFlow M.P M.hγ_pos.le M.hγ_lt_one
          (fun s' ↦ (PMF.pure s₀ s').toReal) (jointPolicy π) (s, a) * g s a) := fun s a ↦ by
    simpa only [ProbabilityTheory.policyOccupancyFlow_apply, mul_assoc] using
      (M.hasSum_stateOccupancy (PMF.pure s₀) π s).mul_right ((jointPolicy π s a).toReal * g s a)
  have hsum := hasSum_sum (s := Finset.univ) fun s _ ↦
    hasSum_sum (s := Finset.univ) fun a _ ↦ hterm s a
  have hlim : ∑ s : S, ∑ a : JointAction A,
      ProbabilityTheory.policyOccupancyFlow M.P M.hγ_pos.le M.hγ_lt_one
        (fun s' ↦ (PMF.pure s₀ s').toReal) (jointPolicy π) (s, a) * g s a =
      M.evalValueFn g π s₀ := by
    rw [ProbabilityTheory.sum_policyOccupancyFlow_mul_reward]
    simp_rw [← M.evalValueFn_def g π]; rw [← expectedEvalValueFn_def, expectedEvalValueFn_pure]
  rw [← hlim]; exact hsum.congr_fun fun t ↦ by simp only [trajStepReward_def, Finset.mul_sum]

/-- Infinite-horizon discounted trajectory series identity for `valueFn`. -/
theorem hasSum_valueFn (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A)
    (s : S) : HasSum (fun t : ℕ ↦ M.γ ^ t * M.trajStepReward (M.r i) π t s) (M.valueFn i π s) :=
  M.hasSum_evalValueFn (M.r i) π s

/-- Infinite-horizon discounted trajectory series identity for `qFn`. -/
theorem hasSum_qFn (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (s : S)
    (a : JointAction A) :
    HasSum (fun t : ℕ ↦ if t = 0 then M.r i s a
        else M.γ ^ t * ∑ s₁ : S, (M.P s a s₁).toReal * M.trajStepReward (M.r i) π (t - 1) s₁)
      (M.qFn i π s a) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  have h1 := (hasSum_sum (s := Finset.univ) fun s₁ _ ↦
    (M.hasSum_valueFn i π s₁).mul_left (M.P s a s₁).toReal).mul_left M.γ
  have hlim : M.γ * ∑ s₁ : S, (M.P s a s₁).toReal * M.valueFn i π s₁ = M.qFn i π s a -
      ∑ t ∈ Finset.range 1, (if t = 0 then M.r i s a else M.γ ^ t *
        ∑ s₁ : S, (M.P s a s₁).toReal * M.trajStepReward (M.r i) π (t - 1) s₁) := by
    simp [qFn_def, evalQFn_apply, valueFn_def]
  rw [← hlim]; refine h1.congr_fun fun t ↦ ?_
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ## Performance Difference Lemma, Markov Potential Games, Nash Gap, and Exploration -/

/-- Expected performance difference lemma for reward $g$ and initial distribution $\mu$. -/
theorem expectedEvalValueFn_sub_eq [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (μ : PMF S) (π π' : DecentralizedPolicy ι S A) :
    M.expectedEvalValueFn g μ π' - M.expectedEvalValueFn g μ π =
      1 / (1 - M.γ) * ∑ s : S, M.stateVisitationFrom μ π' s * ∑ a : JointAction A,
        ((jointPolicy π' s a).toReal - (jointPolicy π s a).toReal) * M.evalAdvFn g π s a := by
  let d' := ProbabilityTheory.stateOccupancy M.P M.hγ_pos.le M.hγ_lt_one
    (fun s ↦ (μ s).toReal) (jointPolicy π')
  have hzero : ∀ s : S, ∑ a : JointAction A,
        ((jointPolicy π' s a).toReal - (jointPolicy π s a).toReal) * M.evalAdvFn g π s a =
      ∑ a : JointAction A, (jointPolicy π' s a).toReal * M.evalAdvFn g π s a := fun s ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib, M.sum_jointPolicy_mul_evalAdvFn_eq_zero, sub_zero]
  simp_rw [hzero]; have hne := M.one_sub_γ_ne_zero
  have hscale : 1 / (1 - M.γ) * ∑ s : S, M.stateVisitationFrom μ π' s *
        ∑ a : JointAction A, (jointPolicy π' s a).toReal * M.evalAdvFn g π s a =
      ∑ s : S, d' s * ∑ a : JointAction A, (jointPolicy π' s a).toReal * M.evalAdvFn g π s a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [stateVisitationFrom_def]
    change 1 / (1 - M.γ) * ((1 - M.γ) * d' s * _) = d' s * _; field_simp
  rw [hscale]
  have h1 : ∑ s : S, ∑ a : JointAction A, d' s * (jointPolicy π' s a).toReal * g s a =
      M.expectedEvalValueFn g μ π' := by
    have hocc := ProbabilityTheory.sum_policyOccupancyFlow_mul_reward M.P g M.hγ_pos.le
      M.hγ_lt_one (fun s ↦ (μ s).toReal) (jointPolicy π')
    rw [expectedEvalValueFn_def]; simp_rw [M.evalValueFn_def g π']
    simpa only [ProbabilityTheory.policyOccupancyFlow_apply] using hocc
  have hswap : ∑ s : S, d' s * (M.γ * ∑ a : JointAction A, (jointPolicy π' s a).toReal *
        ∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s') =
      ∑ s' : S, (M.γ * ∑ s : S, ∑ a : JointAction A,
        d' s * (jointPolicy π' s a).toReal * (M.P s a s').toReal) * M.evalValueFn g π s' := by
    have hinner : ∀ s : S, d' s * (M.γ * ∑ a : JointAction A, (jointPolicy π' s a).toReal *
          ∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s') =
        ∑ s' : S, ∑ a : JointAction A, M.γ * (d' s * (jointPolicy π' s a).toReal *
          (M.P s a s').toReal) * M.evalValueFn g π s' := fun s ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [← Finset.sum_mul, Finset.mul_sum]
  have h2 : ∑ s : S, d' s * (M.γ * ∑ a : JointAction A, (jointPolicy π' s a).toReal *
        ∑ s' : S, (M.P s a s').toReal * M.evalValueFn g π s' - M.evalValueFn g π s) =
      -M.expectedEvalValueFn g μ π := by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [hswap, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    have hflow : ∀ s' : S, M.γ * (∑ s : S, ∑ a : JointAction A,
          d' s * (jointPolicy π' s a).toReal * (M.P s a s').toReal) - d' s' =
        -(μ s').toReal := fun s' ↦ by
      linarith [ProbabilityTheory.stateOccupancy_flow_eq M.P M.hγ_pos.le M.hγ_lt_one
        (fun s ↦ (μ s).toReal) (jointPolicy π') s']
    simp_rw [hflow, neg_mul]; rw [Finset.sum_neg_distrib, expectedEvalValueFn_def]
  rw [← h1, sub_eq_add_neg, ← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hV : d' s * M.evalValueFn g π s =
      ∑ a : JointAction A, d' s * ((jointPolicy π' s a).toReal * M.evalValueFn g π s) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp only [evalAdvFn_apply, evalQFn_apply, mul_sub]
  rw [hV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Statewise performance difference lemma starting from $s_0 \in \mathcal{S}$. -/
theorem evalValueFn_sub_eq [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (π π' : DecentralizedPolicy ι S A) (s₀ : S) :
    M.evalValueFn g π' s₀ - M.evalValueFn g π s₀ =
      1 / (1 - M.γ) * ∑ s : S, M.stateVisitationFrom (PMF.pure s₀) π' s * ∑ a : JointAction A,
        ((jointPolicy π' s a).toReal - (jointPolicy π s a).toReal) * M.evalAdvFn g π s a := by
  simpa only [expectedEvalValueFn_pure] using M.expectedEvalValueFn_sub_eq g (PMF.pure s₀) π π'

/-- Unilateral single-agent performance difference lemma in terms of $\bar{A}_{g, i}^\pi$. -/
theorem expectedEvalValueFn_update_sub_eq [DecidableEq ι] (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (μ : PMF S) (i : ι) (π : DecentralizedPolicy ι S A)
    (π'_i : S → PMF (A i)) :
    M.expectedEvalValueFn g μ (Function.update π i π'_i) - M.expectedEvalValueFn g μ π =
      1 / (1 - M.γ) * ∑ s : S, M.stateVisitationFrom μ (Function.update π i π'_i) s *
        ∑ ai : A i, ((π'_i s ai).toReal - (π i s ai).toReal) * M.evalMarginalAdvFn g i π s ai := by
  rw [M.expectedEvalValueFn_sub_eq]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; simp only [sub_mul, Finset.sum_sub_distrib, jointPolicy_def]
  have hup : (fun j ↦ Function.update π i π'_i j s) =
      Function.update (fun j ↦ π j s) i (π'_i s) := by
    ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  rw [hup, sum_jointAction_pi_mul _ i, sum_jointAction_pi_mul _ i]
  simp only [Function.update_self, otherPMF_update_self, ← evalMarginalAdvFn_def,
    ← Finset.sum_sub_distrib]

/-! ### Markov Potential Game Formulations -/

/-- Potential value function $\Phi^\pi(s) = V_\phi^\pi(s)$ generated by reward potential $\phi$. -/
noncomputable def potentialValue (M : StochasticGame ι S A) (φ : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) : S → ℝ := M.evalValueFn φ π

/-- Definitional unfolding of `potentialValue`. -/
theorem potentialValue_def (M : StochasticGame ι S A) (φ : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) : M.potentialValue φ π = M.evalValueFn φ π := (rfl)

/-- Nonnegativity $0 \le \Phi^\pi(s)$ when $0 \le \phi(s, \boldsymbol{a})$. -/
theorem potentialValue_nonneg (M : StochasticGame ι S A) {φ : S → JointAction A → ℝ}
    (hφ : ∀ s a, 0 ≤ φ s a) (π : DecentralizedPolicy ι S A) (s : S) :
    0 ≤ M.potentialValue φ π s := M.evalValueFn_nonneg hφ π s

/-- Upper bound $\Phi^\pi(s) \le \phi_{\max} / (1 - \gamma)$ when $\phi \le \phi_{\max}$. -/
theorem potentialValue_le (M : StochasticGame ι S A) {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hφ : ∀ s a, φ s a ≤ φ_max) (π : DecentralizedPolicy ι S A) (s : S) :
    M.potentialValue φ π s ≤ φ_max / (1 - M.γ) := M.evalValueFn_le hφ π s

/-- Expected potential $\Phi^\pi(\rho) = \mathbb{E}_{s \sim \rho}[\Phi^\pi(s)]$. -/
noncomputable def expectedPotential (M : StochasticGame ι S A) (φ : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) : ℝ := M.expectedEvalValueFn φ M.ρ π

/-- Definitional unfolding of `expectedPotential`. -/
theorem expectedPotential_def (M : StochasticGame ι S A) (φ : S → JointAction A → ℝ)
    (π : DecentralizedPolicy ι S A) : M.expectedPotential φ π = M.expectedEvalValueFn φ M.ρ π :=
  (rfl)

/-- Nonnegativity $0 \le \Phi^\pi(\rho)$ when $0 \le \phi$. -/
theorem expectedPotential_nonneg (M : StochasticGame ι S A) {φ : S → JointAction A → ℝ}
    (hφ : ∀ s a, 0 ≤ φ s a) (π : DecentralizedPolicy ι S A) : 0 ≤ M.expectedPotential φ π :=
  M.expectedEvalValueFn_nonneg hφ M.ρ π

/-- Upper bound $\Phi^\pi(\rho) \le \phi_{\max} / (1 - \gamma)$ when $\phi \le \phi_{\max}$. -/
theorem expectedPotential_le (M : StochasticGame ι S A) {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hφ : ∀ s a, φ s a ≤ φ_max) (π : DecentralizedPolicy ι S A) :
    M.expectedPotential φ π ≤ φ_max / (1 - M.γ) := M.expectedEvalValueFn_le hφ M.ρ π

/-- Markov potential game property with state-action reward potential $\phi$. -/
def IsMarkovPotentialGame [DecidableEq ι] (M : StochasticGame ι S A)
    (φ : S → JointAction A → ℝ) : Prop :=
  ∀ (i : ι) (s : S) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)),
    M.valueFn i (Function.update π i π'_i) s - M.valueFn i π s =
      M.potentialValue φ (Function.update π i π'_i) s - M.potentialValue φ π s

/-- Definitional unfolding of `IsMarkovPotentialGame`. -/
theorem isMarkovPotentialGame_def [DecidableEq ι] (M : StochasticGame ι S A)
    (φ : S → JointAction A → ℝ) : M.IsMarkovPotentialGame φ =
      ∀ (i : ι) (s : S) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)),
        M.valueFn i (Function.update π i π'_i) s - M.valueFn i π s =
          M.potentialValue φ (Function.update π i π'_i) s - M.potentialValue φ π s := (rfl)

/-- Characterization of `IsMarkovPotentialGame`. -/
@[simp] theorem isMarkovPotentialGame_iff [DecidableEq ι] {M : StochasticGame ι S A}
    {φ : S → JointAction A → ℝ} : M.IsMarkovPotentialGame φ ↔
      ∀ (i : ι) (s : S) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)),
        M.valueFn i (Function.update π i π'_i) s - M.valueFn i π s =
          M.potentialValue φ (Function.update π i π'_i) s - M.potentialValue φ π s := Iff.rfl

/-- General Markov potential game property with state-dependent policy potential $\Phi$. -/
def IsGeneralMarkovPotentialGame [DecidableEq ι] (M : StochasticGame ι S A)
    (Φ : DecentralizedPolicy ι S A → S → ℝ) : Prop :=
  ∀ (i : ι) (s : S) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)),
    M.valueFn i (Function.update π i π'_i) s - M.valueFn i π s =
      Φ (Function.update π i π'_i) s - Φ π s

/-- Definitional unfolding of `IsGeneralMarkovPotentialGame`. -/
theorem isGeneralMarkovPotentialGame_def [DecidableEq ι] (M : StochasticGame ι S A)
    (Φ : DecentralizedPolicy ι S A → S → ℝ) : M.IsGeneralMarkovPotentialGame Φ =
      ∀ (i : ι) (s : S) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)),
        M.valueFn i (Function.update π i π'_i) s - M.valueFn i π s =
          Φ (Function.update π i π'_i) s - Φ π s := (rfl)

/-- Characterization of `IsGeneralMarkovPotentialGame`. -/
@[simp] theorem isGeneralMarkovPotentialGame_iff [DecidableEq ι] {M : StochasticGame ι S A}
    {Φ : DecentralizedPolicy ι S A → S → ℝ} : M.IsGeneralMarkovPotentialGame Φ ↔
      ∀ (i : ι) (s : S) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)),
        M.valueFn i (Function.update π i π'_i) s - M.valueFn i π s =
          Φ (Function.update π i π'_i) s - Φ π s := Iff.rfl

/-- Every reward-potential MPG is a general MPG with state potential `M.potentialValue φ`. -/
theorem IsMarkovPotentialGame.isGeneralMarkovPotentialGame [DecidableEq ι]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} (h : M.IsMarkovPotentialGame φ) :
    M.IsGeneralMarkovPotentialGame (M.potentialValue φ) := h

/-- Unilateral expected-value difference equals the expected general potential difference. -/
theorem expectedValueFn_update_sub_eq_expectedGeneralPotential_sub [DecidableEq ι]
    {M : StochasticGame ι S A} {Φ : DecentralizedPolicy ι S A → S → ℝ}
    (h : M.IsGeneralMarkovPotentialGame Φ) (i : ι) (π : DecentralizedPolicy ι S A)
    (sg : S → PMF (A i)) : M.expectedValueFn i (Function.update π i sg) - M.expectedValueFn i π =
      M.expectedGeneralPotential Φ (Function.update π i sg) - M.expectedGeneralPotential Φ π := by
  simp only [expectedValueFn_def, expectedEvalValueFn_def, ← valueFn_def,
    expectedGeneralPotential_def, ← Finset.sum_sub_distrib, ← mul_sub, h i _ π sg]

/-- Unilateral expected-value difference equals the expected potential difference in an MPG. -/
theorem expectedValueFn_update_sub_eq_expectedPotential_sub [DecidableEq ι]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} (h : M.IsMarkovPotentialGame φ)
    (i : ι) (π : DecentralizedPolicy ι S A) (sg : S → PMF (A i)) :
    M.expectedValueFn i (Function.update π i sg) - M.expectedValueFn i π =
      M.expectedPotential φ (Function.update π i sg) - M.expectedPotential φ π :=
  expectedValueFn_update_sub_eq_expectedGeneralPotential_sub h.isGeneralMarkovPotentialGame i π sg

/-- Expected general potential induces an exact strategic-form potential on policies. -/
theorem IsGeneralMarkovPotentialGame.isExactPotential [DecidableEq ι]
    {M : StochasticGame ι S A} {Φ : DecentralizedPolicy ι S A → S → ℝ}
    (h : M.IsGeneralMarkovPotentialGame Φ) :
    GameTheory.IsExactPotential (fun i π ↦ M.expectedValueFn i π) (M.expectedGeneralPotential Φ) :=
  GameTheory.isExactPotential_iff.mpr fun π i π'_i ↦
    expectedValueFn_update_sub_eq_expectedGeneralPotential_sub h i π π'_i

/-! ### Nash Equilibrium, Induced Single-Agent Best Response, and NE-Gap -/

/-- Decentralized Nash equilibrium policy: no agent can strictly improve $V_i^\pi(\rho)$. -/
def IsNashPolicy [DecidableEq ι] (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) :
    Prop := ∀ (i : ι) (π'_i : S → PMF (A i)),
      M.expectedValueFn i (Function.update π i π'_i) ≤ M.expectedValueFn i π

/-- Definitional unfolding of `IsNashPolicy`. -/
theorem isNashPolicy_def [DecidableEq ι] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : M.IsNashPolicy π = ∀ (i : ι) (π'_i : S → PMF (A i)),
      M.expectedValueFn i (Function.update π i π'_i) ≤ M.expectedValueFn i π := (rfl)

/-- Characterization of `IsNashPolicy`. -/
@[simp] theorem isNashPolicy_iff [DecidableEq ι] {M : StochasticGame ι S A}
    {π : DecentralizedPolicy ι S A} : M.IsNashPolicy π ↔ ∀ (i : ι) (π'_i : S → PMF (A i)),
      M.expectedValueFn i (Function.update π i π'_i) ≤ M.expectedValueFn i π := Iff.rfl

/-- Equivalence between `IsNashPolicy` and `GameTheory.IsNashEquilibrium`. -/
theorem isNashPolicy_iff_isNashEquilibrium [DecidableEq ι] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) :
    M.IsNashPolicy π ↔ GameTheory.IsNashEquilibrium (fun i σ ↦ M.expectedValueFn i σ) π := by
  rw [isNashPolicy_iff, GameTheory.isNashEquilibrium_iff]

/-- Single-agent Markov transition kernel faced by agent $i$ when others play $\pi_{-i}$. -/
noncomputable def inducedTransition [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) : PMF S :=
  (otherPMF (fun j ↦ π j s) i).bind fun a_neg ↦ M.P s (insertAction ai a_neg)

/-- Single-agent immediate reward faced by agent $i$ when others play $\pi_{-i}$. -/
noncomputable def inducedReward [DecidableEq ι] (M : StochasticGame ι S A) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) : ℝ :=
  ∑ a_neg : OtherAction A i,
    (otherPMF (fun j ↦ π j s) i a_neg).toReal * M.r i s (insertAction ai a_neg)

private theorem toReal_inducedTransition_apply [DecidableEq ι] (M : StochasticGame ι S A)
    (i : ι) (π : DecentralizedPolicy ι S A) (s : S) (ai : A i) (s' : S) :
    (M.inducedTransition i π s ai s').toReal = ∑ a_neg : OtherAction A i,
      (otherPMF (fun j ↦ π j s) i a_neg).toReal * (M.P s (insertAction ai a_neg) s').toReal := by
  rw [inducedTransition, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  · exact fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem valueFn_update_eq_induced_randPolicyValue [DecidableEq ι]
    (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)) :
    M.valueFn i (Function.update π i π'_i) =
      ProbabilityTheory.randPolicyValue (M.inducedTransition i π) (M.inducedReward i π)
        M.hγ_pos.le M.hγ_lt_one π'_i := by
  apply ProbabilityTheory.randPolicyValue_unique (M.inducedTransition i π) (M.inducedReward i π)
    M.hγ_pos.le M.hγ_lt_one π'_i
  ext s; rw [ProbabilityTheory.randPolicyBellmanOp_apply, valueFn_def,
    M.evalValueFn_eq_bellman (M.r i) (Function.update π i π'_i) s]
  have hup : jointPolicy (Function.update π i π'_i) s =
      PMF.pi (Function.update (fun j ↦ π j s) i (π'_i s)) := by
    rw [jointPolicy_def]; congr 1; ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  rw [hup, sum_jointAction_pi_mul _ i]; simp only [Function.update_self, otherPMF_update_self]
  refine Finset.sum_congr rfl fun ai _ ↦ ?_; congr 1
  simp only [ProbabilityTheory.bellmanActionVal_def, inducedReward, toReal_inducedTransition_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a_neg _ ↦ ?_
  rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Deterministic stationary best-response policy $\pi_i^*$ for agent $i$ against $\pi_{-i}$. -/
noncomputable def bestResponsePolicy [DecidableEq ι] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) : S → PMF (A i) :=
  fun s ↦ PMF.pure (ProbabilityTheory.greedyPolicy (M.inducedTransition i π)
    (M.inducedReward i π) M.γ (ProbabilityTheory.optValue (M.inducedTransition i π)
      (M.inducedReward i π) M.hγ_pos.le M.hγ_lt_one) s)

/-- Definitional unfolding of `bestResponsePolicy`. -/
theorem bestResponsePolicy_def [DecidableEq ι] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) :
    M.bestResponsePolicy i π = fun s ↦ PMF.pure (ProbabilityTheory.greedyPolicy
      (M.inducedTransition i π) (M.inducedReward i π) M.γ (ProbabilityTheory.optValue
        (M.inducedTransition i π) (M.inducedReward i π) M.hγ_pos.le M.hγ_lt_one) s) := (rfl)

/-- Statewise optimality of `bestResponsePolicy` among all unilateral deviations of agent $i$. -/
theorem valueFn_update_le_bestResponsePolicy [DecidableEq ι] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A)
    (π'_i : S → PMF (A i)) (s : S) :
    M.valueFn i (Function.update π i π'_i) s ≤
      M.valueFn i (Function.update π i (M.bestResponsePolicy i π)) s := by
  rw [M.valueFn_update_eq_induced_randPolicyValue i π π'_i,
    M.valueFn_update_eq_induced_randPolicyValue i π (M.bestResponsePolicy i π),
    bestResponsePolicy_def, ProbabilityTheory.randPolicyValue_pure,
    ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy _ _ M.hγ_pos.le M.hγ_lt_one
      (ProbabilityTheory.isGreedyPolicy_greedyPolicy _ _ M.γ _)]
  exact ProbabilityTheory.randPolicyValue_le_optValue _ _ M.hγ_pos.le M.hγ_lt_one π'_i s

/-- Expected-value optimality of `bestResponsePolicy` among all unilateral deviations. -/
theorem expectedValueFn_update_le_bestResponsePolicy [DecidableEq ι] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (i : ι) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)) :
    M.expectedValueFn i (Function.update π i π'_i) ≤
      M.expectedValueFn i (Function.update π i (M.bestResponsePolicy i π)) :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (M.valueFn_update_le_bestResponsePolicy i π π'_i s) ENNReal.toReal_nonneg

/-- Nash equilibrium gap $\sup_{i, \pi'_i} (V_i^{\pi'_i, \pi_{-i}}(\rho) - V_i^\pi(\rho))$. -/
noncomputable def neGap [DecidableEq ι] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : ℝ :=
  sSup (Set.range fun p : Σ i : ι, (S → PMF (A i)) ↦
    M.expectedValueFn p.1 (Function.update π p.1 p.2) - M.expectedValueFn p.1 π)

/-- Definitional unfolding of `neGap`. -/
theorem neGap_def [DecidableEq ι] (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) :
    M.neGap π = sSup (Set.range fun p : Σ i : ι, (S → PMF (A i)) ↦
      M.expectedValueFn p.1 (Function.update π p.1 p.2) - M.expectedValueFn p.1 π) := (rfl)

private theorem bddAbove_neGap_range [DecidableEq ι] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : BddAbove (Set.range fun p : Σ i : ι, (S → PMF (A i)) ↦
      M.expectedValueFn p.1 (Function.update π p.1 p.2) - M.expectedValueFn p.1 π) :=
  ⟨1 / (1 - M.γ), by rintro _ ⟨p, rfl⟩; linarith [M.expectedValueFn_le p.1 (Function.update π p.1
    p.2), M.expectedValueFn_nonneg p.1 π]⟩

/-- Any unilateral policy deviation gain is bounded above by `neGap`. -/
theorem expectedValueFn_update_sub_le_neGap [DecidableEq ι] (M : StochasticGame ι S A)
    (i : ι) (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)) :
    M.expectedValueFn i (Function.update π i π'_i) - M.expectedValueFn i π ≤ M.neGap π :=
  le_csSup (M.bddAbove_neGap_range π) ⟨⟨i, π'_i⟩, rfl⟩

/-- Attainment of `neGap` as the finite maximum over agents $i$ using `bestResponsePolicy`. -/
theorem neGap_eq_sup_bestResponsePolicy [DecidableEq ι] [Nonempty ι] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) :
    M.neGap π = Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦
      M.expectedValueFn i (Function.update π i (M.bestResponsePolicy i π)) -
        M.expectedValueFn i π) := by
  apply le_antisymm
  · rw [neGap_def]; obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine csSup_le ⟨_, ⟨⟨i₀, π i₀⟩, rfl⟩⟩ ?_; rintro _ ⟨⟨i, π'_i⟩, rfl⟩
    exact le_trans (sub_le_sub_right (M.expectedValueFn_update_le_bestResponsePolicy i π π'_i) _)
      (Finset.le_sup' (fun j : ι ↦
        M.expectedValueFn j (Function.update π j (M.bestResponsePolicy j π)) -
          M.expectedValueFn j π) (Finset.mem_univ i))
  · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      M.expectedValueFn_update_sub_le_neGap i π (M.bestResponsePolicy i π)

/-- Nonnegativity $0 \le \mathrm{NE\text{-}gap}(\pi)$ when the agent set is nonempty. -/
theorem neGap_nonneg [DecidableEq ι] [Nonempty ι] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : 0 ≤ M.neGap π := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [Function.update_eq_self, sub_self] using
    M.expectedValueFn_update_sub_le_neGap i₀ π (π i₀)

/-- $\varepsilon$-Nash policy condition $\mathrm{NE\text{-}gap}(\pi) \le \varepsilon$. -/
def IsEpsNashPolicy [DecidableEq ι] (M : StochasticGame ι S A) (ε : ℝ)
    (π : DecentralizedPolicy ι S A) : Prop := M.neGap π ≤ ε

/-- Definitional unfolding of `IsEpsNashPolicy`. -/
theorem isEpsNashPolicy_def [DecidableEq ι] (M : StochasticGame ι S A) (ε : ℝ)
    (π : DecentralizedPolicy ι S A) : M.IsEpsNashPolicy ε π = (M.neGap π ≤ ε) := (rfl)

/-- Characterization of `IsEpsNashPolicy`. -/
@[simp] theorem isEpsNashPolicy_iff [DecidableEq ι] {M : StochasticGame ι S A} {ε : ℝ}
    {π : DecentralizedPolicy ι S A} : M.IsEpsNashPolicy ε π ↔ M.neGap π ≤ ε := Iff.rfl

/-- Equivalence between `IsEpsNashPolicy` and `GameTheory.IsEpsNashEquilibriumOn` on `Set.univ`. -/
theorem isEpsNashPolicy_iff_isEpsNashEquilibriumOn [DecidableEq ι] [Nonempty ι]
    (M : StochasticGame ι S A) (ε : ℝ) (π : DecentralizedPolicy ι S A) :
    M.IsEpsNashPolicy ε π ↔ GameTheory.IsEpsNashEquilibriumOn (fun _ ↦ Set.univ)
      (fun i σ ↦ M.expectedValueFn i σ) ε π := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [isEpsNashPolicy_iff, neGap_def,
    csSup_le_iff (M.bddAbove_neGap_range π) ⟨_, ⟨⟨i₀, π i₀⟩, rfl⟩⟩,
    GameTheory.isEpsNashEquilibriumOn_iff]
  exact ⟨fun h ↦ ⟨fun _ ↦ Set.mem_univ _, fun i π'_i _ ↦ by linarith [h _ ⟨⟨i, π'_i⟩, rfl⟩]⟩,
    by rintro ⟨_, h⟩ _ ⟨⟨i, π'_i⟩, rfl⟩; dsimp only; linarith [h i π'_i (Set.mem_univ _)]⟩

/-- A decentralized policy is a Nash equilibrium if and only if its NE-gap is zero. -/
theorem isNashPolicy_iff_neGap_eq_zero [DecidableEq ι] [Nonempty ι]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) :
    M.IsNashPolicy π ↔ M.neGap π = 0 := by
  rw [M.isNashPolicy_iff_isNashEquilibrium, ← GameTheory.isNashEquilibriumOn_univ_iff,
    ← GameTheory.isEpsNashEquilibriumOn_zero_iff, ← M.isEpsNashPolicy_iff_isEpsNashEquilibriumOn,
    isEpsNashPolicy_iff]
  exact ⟨fun h ↦ le_antisymm h (M.neGap_nonneg π), fun h ↦ h.le⟩

/-- Upper bound on `neGap` via the performance difference lemma under `bestResponsePolicy`. -/
theorem neGap_le_sum_bestResponse [DecidableEq ι] [Nonempty ι] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) :
    M.neGap π ≤ 1 / (1 - M.γ) * ∑ i : ι, ∑ s : S, ∑ ai : A i,
      M.stateVisitation (Function.update π i (M.bestResponsePolicy i π)) s *
        (M.bestResponsePolicy i π s ai).toReal * M.marginalAdvFn i π s ai := by
  have hterm : ∀ i : ι, M.expectedValueFn i (Function.update π i (M.bestResponsePolicy i π)) -
      M.expectedValueFn i π = 1 / (1 - M.γ) * ∑ s : S, ∑ ai : A i,
        M.stateVisitation (Function.update π i (M.bestResponsePolicy i π)) s *
          (M.bestResponsePolicy i π s ai).toReal * M.marginalAdvFn i π s ai := fun i ↦ by
    simp only [expectedValueFn_def]; rw [M.expectedEvalValueFn_update_sub_eq]; congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, ← marginalAdvFn_def,
        M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero, stateVisitation_def, Finset.mul_sum,
        mul_assoc]
  have hnn : ∀ i : ι, 0 ≤ M.expectedValueFn i (Function.update π i (M.bestResponsePolicy i π)) -
      M.expectedValueFn i π := fun i ↦ by
    have hle := M.expectedValueFn_update_le_bestResponsePolicy i π (π i)
    rw [Function.update_eq_self] at hle; linarith
  rw [M.neGap_eq_sup_bestResponsePolicy π]
  refine (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans_eq ?_
  simp_rw [hterm, ← Finset.mul_sum]

/-- Upper bound on `neGap` by visitation-weighted sums of $\max_{a_i} \bar{A}_i^\pi(s, a_i)$. -/
theorem neGap_le_sum_max_marginalAdvFn [DecidableEq ι] [Nonempty ι] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) :
    M.neGap π ≤ 1 / (1 - M.γ) * ∑ i : ι, ∑ s : S,
      M.stateVisitation (Function.update π i (M.bestResponsePolicy i π)) s *
        Finset.univ.sup' Finset.univ_nonempty (M.marginalAdvFn i π s) := by
  refine (M.neGap_le_sum_bestResponse π).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ ?_)
    (div_nonneg zero_le_one M.one_sub_γ_pos.le))
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pmf_mul_le (M.bestResponsePolicy i π s) fun ai ↦
    Finset.le_sup' (M.marginalAdvFn i π s) (Finset.mem_univ ai)) (M.stateVisitation_nonneg _ s)

/-- Uniform bound $\mathrm{NE\text{-}gap}(\pi) \le \phi_{\max} / (1 - \gamma)$ for general MPGs. -/
theorem neGap_le_general_potential_bound [DecidableEq ι] [Nonempty ι]
    {M : StochasticGame ι S A} {Φ : DecentralizedPolicy ι S A → S → ℝ} {φ_max : ℝ}
    (hΦ : M.IsGeneralMarkovPotentialGame Φ) (h0 : ∀ π' s, 0 ≤ Φ π' s)
    (hle : ∀ π' s, Φ π' s ≤ φ_max / (1 - M.γ)) (π : DecentralizedPolicy ι S A) :
    M.neGap π ≤ φ_max / (1 - M.γ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [neGap_def]
  refine csSup_le ⟨_, ⟨⟨i₀, π i₀⟩, rfl⟩⟩ ?_; rintro _ ⟨⟨i, π'_i⟩, rfl⟩; dsimp only
  rw [expectedValueFn_update_sub_eq_expectedGeneralPotential_sub hΦ i π π'_i]
  have hlow : 0 ≤ M.expectedGeneralPotential Φ π :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (h0 π s)
  have hhi : M.expectedGeneralPotential Φ (Function.update π i π'_i) ≤ φ_max / (1 - M.γ) :=
    sum_pmf_mul_le M.ρ (hle (Function.update π i π'_i))
  linarith

/-- Uniform bound $\mathrm{NE\text{-}gap}(\pi) \le \phi_{\max} / (1 - \gamma)$ for an MPG. -/
theorem neGap_le_potential_bound [DecidableEq ι] [Nonempty ι]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hφ : M.IsMarkovPotentialGame φ) (h0 : ∀ s a, 0 ≤ φ s a) (hle : ∀ s a, φ s a ≤ φ_max)
    (π : DecentralizedPolicy ι S A) : M.neGap π ≤ φ_max / (1 - M.γ) :=
  neGap_le_general_potential_bound hφ.isGeneralMarkovPotentialGame
    (fun π' s ↦ M.potentialValue_nonneg h0 π' s) (fun π' s ↦ M.potentialValue_le hle π' s) π

/-! ### Exploration Assumption and Distribution Mismatch Coefficient -/

/-- Uniform exploration condition $\inf_{\pi, s} d_\mu^\pi(s) > 0$ from initial measure $\mu$. -/
def HasExplorationFrom (M : StochasticGame ι S A) (μ : PMF S) : Prop :=
  0 < sInf (Set.range fun p : DecentralizedPolicy ι S A × S ↦ M.stateVisitationFrom μ p.1 p.2)

/-- Definitional unfolding of `HasExplorationFrom`. -/
theorem hasExplorationFrom_def (M : StochasticGame ι S A) (μ : PMF S) :
    M.HasExplorationFrom μ = (0 < sInf (Set.range fun p : DecentralizedPolicy ι S A × S ↦
      M.stateVisitationFrom μ p.1 p.2)) := (rfl)

/-- Uniform exploration condition $\inf_{\pi, s} d_\rho^\pi(s) > 0$ under $\rho$. -/
def HasExploration (M : StochasticGame ι S A) : Prop := M.HasExplorationFrom M.ρ

/-- Definitional unfolding of `HasExploration`. -/
theorem hasExploration_def (M : StochasticGame ι S A) :
    M.HasExploration = M.HasExplorationFrom M.ρ := (rfl)

private theorem bddBelow_stateVisitationFrom_range (M : StochasticGame ι S A) (μ : PMF S) :
    BddBelow (Set.range fun p : DecentralizedPolicy ι S A × S ↦ M.stateVisitationFrom μ p.1 p.2) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact M.stateVisitationFrom_nonneg μ p.1 p.2⟩

/-- Pointwise lower bound by the infimum state visitation under `HasExplorationFrom`. -/
theorem HasExplorationFrom.le_stateVisitationFrom {M : StochasticGame ι S A} {μ : PMF S}
    (_h : M.HasExplorationFrom μ) (π : DecentralizedPolicy ι S A) (s : S) :
    sInf (Set.range fun p : DecentralizedPolicy ι S A × S ↦ M.stateVisitationFrom μ p.1 p.2) ≤
      M.stateVisitationFrom μ π s :=
  csInf_le (M.bddBelow_stateVisitationFrom_range μ) ⟨(π, s), rfl⟩

/-- Strict positivity $0 < d_\mu^\pi(s)$ under `HasExplorationFrom`. -/
theorem HasExplorationFrom.stateVisitationFrom_pos {M : StochasticGame ι S A} {μ : PMF S}
    (h : M.HasExplorationFrom μ) (π : DecentralizedPolicy ι S A) (s : S) :
    0 < M.stateVisitationFrom μ π s := lt_of_lt_of_le h (h.le_stateVisitationFrom π s)

/-- Equivalence of `HasExplorationFrom` with existence of $\delta > 0$ bounding $d_\mu^\pi$. -/
theorem hasExplorationFrom_iff_exists_pos_le [∀ i, Nonempty (A i)]
    (M : StochasticGame ι S A) (μ : PMF S) :
    M.HasExplorationFrom μ ↔ ∃ δ > 0, ∀ π s, δ ≤ M.stateVisitationFrom μ π s := by
  refine ⟨fun h ↦ ⟨_, h, fun π s ↦ h.le_stateVisitationFrom π s⟩, ?_⟩
  rintro ⟨δ, hδ, hle⟩; obtain ⟨s₀, _⟩ := μ.support_nonempty
  let π₀ : DecentralizedPolicy ι S A := fun i _ ↦ PMF.pure (Classical.arbitrary (A i))
  rw [hasExplorationFrom_def]
  refine lt_of_lt_of_le hδ (le_csInf ⟨M.stateVisitationFrom μ π₀ s₀, ⟨(π₀, s₀), rfl⟩⟩ ?_)
  rintro _ ⟨⟨π, s⟩, rfl⟩; exact hle π s

/-- Equivalence of `HasExploration` with existence of $\delta > 0$ lower-bounding $d_\rho^\pi$. -/
theorem hasExploration_iff_exists_pos_le [∀ i, Nonempty (A i)] (M : StochasticGame ι S A) :
    M.HasExploration ↔ ∃ δ > 0, ∀ π s, δ ≤ M.stateVisitation π s :=
  M.hasExplorationFrom_iff_exists_pos_le M.ρ

/-- Distribution mismatch coefficient $M_\mu = \sup_{\pi, s} (d_\mu^\pi(s))^{-1}$. -/
noncomputable def mismatchCoeffFrom (M : StochasticGame ι S A) (μ : PMF S) : ℝ :=
  sSup (Set.range fun p : DecentralizedPolicy ι S A × S ↦ (M.stateVisitationFrom μ p.1 p.2)⁻¹)

/-- Definitional unfolding of `mismatchCoeffFrom`. -/
theorem mismatchCoeffFrom_def (M : StochasticGame ι S A) (μ : PMF S) :
    M.mismatchCoeffFrom μ = sSup (Set.range fun p : DecentralizedPolicy ι S A × S ↦
      (M.stateVisitationFrom μ p.1 p.2)⁻¹) := (rfl)

/-- Distribution mismatch coefficient $M = \sup_{\pi, s} (d_\rho^\pi(s))^{-1}$ under $\rho$. -/
noncomputable def mismatchCoeff (M : StochasticGame ι S A) : ℝ := M.mismatchCoeffFrom M.ρ

/-- Definitional unfolding of `mismatchCoeff`. -/
theorem mismatchCoeff_def (M : StochasticGame ι S A) :
    M.mismatchCoeff = M.mismatchCoeffFrom M.ρ := (rfl)

/-- Inverse-visitation product bound $1 \le M_\mu\,d_\mu^\pi(s)$ under `HasExplorationFrom`. -/
theorem one_le_mismatchCoeffFrom_mul_stateVisitationFrom {M : StochasticGame ι S A} {μ : PMF S}
    (h : M.HasExplorationFrom μ) (π : DecentralizedPolicy ι S A) (s : S) :
    1 ≤ M.mismatchCoeffFrom μ * M.stateVisitationFrom μ π s := by
  have hpos := h.stateVisitationFrom_pos π s
  have hbdd : BddAbove (Set.range fun p : DecentralizedPolicy ι S A × S ↦
      (M.stateVisitationFrom μ p.1 p.2)⁻¹) := ⟨(sInf (Set.range fun p :
        DecentralizedPolicy ι S A × S ↦ M.stateVisitationFrom μ p.1 p.2))⁻¹,
      by rintro _ ⟨p, rfl⟩; exact inv_anti₀ h (h.le_stateVisitationFrom p.1 p.2)⟩
  calc 1 = (M.stateVisitationFrom μ π s)⁻¹ * M.stateVisitationFrom μ π s :=
        (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ M.mismatchCoeffFrom μ * M.stateVisitationFrom μ π s :=
        mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨(π, s), rfl⟩) hpos.le

/-- Lower bound $1 \le M_\mu$ on `mismatchCoeffFrom` under `HasExplorationFrom`. -/
theorem one_le_mismatchCoeffFrom {M : StochasticGame ι S A} {μ : PMF S}
    (h : M.HasExplorationFrom μ) : 1 ≤ M.mismatchCoeffFrom μ := by
  have hne : (Set.range fun p : DecentralizedPolicy ι S A × S ↦
      M.stateVisitationFrom μ p.1 p.2).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact lt_irrefl (0 : ℝ) (by simpa only [hasExplorationFrom_def, hemp, Real.sInf_empty] using h)
  obtain ⟨_, ⟨⟨π₀, s₀⟩, rfl⟩⟩ := hne
  have hmul := one_le_mismatchCoeffFrom_mul_stateVisitationFrom h π₀ s₀
  have hpos := h.stateVisitationFrom_pos π₀ s₀
  have hm_pos : 0 < M.mismatchCoeffFrom μ := by
    by_contra hm; push Not at hm; linarith [mul_nonpos_of_nonpos_of_nonneg hm hpos.le]
  nlinarith [M.stateVisitationFrom_le_one μ π₀ s₀]

/-- Strict positivity $0 < M_\mu$ under `HasExplorationFrom`. -/
theorem mismatchCoeffFrom_pos {M : StochasticGame ι S A} {μ : PMF S}
    (h : M.HasExplorationFrom μ) : 0 < M.mismatchCoeffFrom μ :=
  lt_of_lt_of_le zero_lt_one (one_le_mismatchCoeffFrom h)

/-- Lower bound $1 \le M$ on `mismatchCoeff` under `HasExploration`. -/
theorem one_le_mismatchCoeff {M : StochasticGame ι S A} (h : M.HasExploration) :
    1 ≤ M.mismatchCoeff := one_le_mismatchCoeffFrom h

/-- Strict positivity $0 < M$ of `mismatchCoeff` under `HasExploration`. -/
theorem mismatchCoeff_pos {M : StochasticGame ι S A} (h : M.HasExploration) :
    0 < M.mismatchCoeff := mismatchCoeffFrom_pos h

/-- Inverse-visitation product bound $1 \le M\,d_\rho^\pi(s)$ under `HasExploration`. -/
theorem one_le_mismatchCoeff_mul_stateVisitation {M : StochasticGame ι S A} (h : M.HasExploration)
    (π : DecentralizedPolicy ι S A) (s : S) : 1 ≤ M.mismatchCoeff * M.stateVisitation π s :=
  one_le_mismatchCoeffFrom_mul_stateVisitationFrom h π s

/-- Pointwise bound $|A_i^\pi(s_0, \boldsymbol{a})| \le M_\mu$ under `HasExplorationFrom`. -/
theorem abs_advFn_le_mismatchCoeffFrom {M : StochasticGame ι S A} {μ : PMF S}
    (h : M.HasExplorationFrom μ) (i : ι) (π : DecentralizedPolicy ι S A) (s₀ : S)
    (a : JointAction A) : |M.advFn i π s₀ a| ≤ M.mismatchCoeffFrom μ := by
  classical
  let π' : DecentralizedPolicy ι S A := fun j s ↦ if s = s₀ then PMF.pure (a j) else π j s
  have hpdl := M.expectedEvalValueFn_sub_eq (M.r i) μ π π'
  have hsum : ∑ s : S, M.stateVisitationFrom μ π' s * ∑ a' : JointAction A,
        ((jointPolicy π' s a').toReal - (jointPolicy π s a').toReal) *
          M.evalAdvFn (M.r i) π s a' =
      M.stateVisitationFrom μ π' s₀ * M.advFn i π s₀ a := by
    rw [Finset.sum_eq_single s₀]
    · congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, sum_jointPolicy_mul_evalAdvFn_eq_zero, sub_zero]
      have hjp : jointPolicy π' s₀ = PMF.pure a := by
        simp only [jointPolicy_def, π', ↓reduceIte]; exact jointPolicy_pure a
      rw [hjp, ← advFn_def]
      simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro s _ hs
      have hjp : jointPolicy π' s = jointPolicy π s := by
        simp only [jointPolicy_def, π', hs, ↓reduceIte]
      simp [hjp]
    · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
  rw [hsum] at hpdl
  have habs : |M.expectedEvalValueFn (M.r i) μ π' - M.expectedEvalValueFn (M.r i) μ π| ≤
      1 / (1 - M.γ) := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [M.expectedEvalValueFn_nonneg (M.hr_nonneg i) μ π',
      M.expectedEvalValueFn_le (M.hr_le_one i) μ π',
      M.expectedEvalValueFn_nonneg (M.hr_nonneg i) μ π,
      M.expectedEvalValueFn_le (M.hr_le_one i) μ π]
  rw [hpdl, abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_one M.one_sub_γ_pos),
    abs_of_nonneg (M.stateVisitationFrom_nonneg μ π' s₀)] at habs
  have hp := div_pos zero_lt_one M.one_sub_γ_pos
  have hprod : M.stateVisitationFrom μ π' s₀ * |M.advFn i π s₀ a| ≤ 1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using habs) hp
  nlinarith [one_le_mismatchCoeffFrom_mul_stateVisitationFrom h π' s₀,
    abs_nonneg (M.advFn i π s₀ a), mismatchCoeffFrom_pos h]

/-- Pointwise advantage bound $|A_i^\pi(s_0, \boldsymbol{a})| \le M$ under `HasExploration`. -/
theorem abs_advFn_le_mismatchCoeff {M : StochasticGame ι S A} (h : M.HasExploration)
    (i : ι) (π : DecentralizedPolicy ι S A) (s₀ : S) (a : JointAction A) :
    |M.advFn i π s₀ a| ≤ M.mismatchCoeff := abs_advFn_le_mismatchCoeffFrom h i π s₀ a

/-- Marginalized bound $|\bar{A}_i^\pi(s_0, a_i)| \le M_\mu$ under `HasExplorationFrom`. -/
theorem abs_marginalAdvFn_le_mismatchCoeffFrom [DecidableEq ι] {M : StochasticGame ι S A}
    {μ : PMF S} (h : M.HasExplorationFrom μ) (i : ι) (π : DecentralizedPolicy ι S A)
    (s₀ : S) (ai : A i) : |M.marginalAdvFn i π s₀ ai| ≤ M.mismatchCoeffFrom μ := by
  rw [marginalAdvFn_def, evalMarginalAdvFn_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← advFn_def]
  exact sum_pmf_mul_le (otherPMF (fun j ↦ π j s₀) i) fun a_neg ↦
    abs_advFn_le_mismatchCoeffFrom h i π s₀ (insertAction ai a_neg)

/-- Marginalized advantage bound $|\bar{A}_i^\pi(s_0, a_i)| \le M$ under `HasExploration`. -/
theorem abs_marginalAdvFn_le_mismatchCoeff [DecidableEq ι] {M : StochasticGame ι S A}
    (h : M.HasExploration) (i : ι) (π : DecentralizedPolicy ι S A) (s₀ : S) (ai : A i) :
    |M.marginalAdvFn i π s₀ ai| ≤ M.mismatchCoeff :=
  abs_marginalAdvFn_le_mismatchCoeffFrom h i π s₀ ai

end ValueAndVisitation

end StochasticGame

end Papers.arxiv_2310_09727
