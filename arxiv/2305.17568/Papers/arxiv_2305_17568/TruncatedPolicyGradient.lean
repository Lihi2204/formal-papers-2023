module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_17568.ParameterizedPolicy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linter.Style
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Spatial Correlation Decay, $\kappa$-Hop Policies, and Truncated Policy Gradients

Formalization of Section 3.1, Section 3.2, and Appendix E of Donghao Ying, Yunkai Zhang, Yuhao
Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent
RL with General Utilities* (`arXiv:2305.17568v1`):

* **Assumptions 3.2 and 3.3**: transition spatial correlation decay `HasTransitionDecay`,
  guarding disconnected pairs via `G.Reachable`, and
  $\kappa$-hop policies `IsKHopPolicy`, `IsKHopParamPolicy`, and `inducedKHopPolicy`.
* **Proposition 3.4**: occupancy approximation bound `prop_khop_policy`.
* **Truncated Q-functions and policy gradients**: `truncatedLocalRewardQValue`,
  `truncatedShadowQValue`, `truncatedPolicyGrad`, its infinite
  discounted trajectory expansion, exact complement
  cancellation ($\mathcal{T}_2 = 0$), and the repaired truncation error bound (Lemma 3.5) under
  explicit shadow-Q decay `HasShadowQDecay`.

## Main declarations

* `Papers.arxiv_2305_17568.transitionInfluenceEntry`,
  `Papers.arxiv_2305_17568.HasTransitionDecay`
* `Papers.arxiv_2305_17568.IsKHopPolicy`, `Papers.arxiv_2305_17568.IsKHopParamPolicy`,
  `Papers.arxiv_2305_17568.inducedKHopPolicy`, `Papers.arxiv_2305_17568.prop_khop_policy`
* `Papers.arxiv_2305_17568.truncatedLocalRewardQValue`,
  `Papers.arxiv_2305_17568.truncatedShadowQValue`,
  `Papers.arxiv_2305_17568.truncatedPolicyGrad`,
  `Papers.arxiv_2305_17568.hasSum_truncatedPolicyGrad_trajectory`,
  `Papers.arxiv_2305_17568.sum_kHopComplement_truncatedQ_smul_score_eq_zero`,
  `Papers.arxiv_2305_17568.HasShadowQDecay`,
  `Papers.arxiv_2305_17568.norm_truncatedPolicyGrad_sub_le_of_decay`

## Source correspondence

Corresponds to `arXiv:2305.17568v1`:
- Section 3.1 and Appendix E.1.
- Section 3.2 and Appendix E.2.

## Formalization Notes

- In `file/3_algorithm.tex`, the bound is written with $\phi^k$ as
  a typographical slip for $\phi^\kappa$ (consistent with `app/appendix2.tex`).
- In `file/3_algorithm.tex`, Assumptions 3.2 and 3.3 alone are
  claimed to yield exponential shadow-Q decay and the $O(\phi_0^\kappa)$ policy-gradient bound for
  general $\kappa$. When $\kappa \ge 1$, decoupled transitions ($M_{ij} = 0$ for $i \ne j$) satisfy
  Assumption 3.2 for all $\omega > 0$, yet $\kappa$-hop policy coupling causes $Q$-functions to
  depend on states outside $\mathcal{N}_i^\kappa$. `norm_truncatedPolicyGrad_sub_le_of_decay`
  proves the repaired bound under explicit `HasShadowQDecay`; the $0$-hop unconditional case and
  the $\kappa = 1$ counterexample are formalized in `ZeroHopDecayAndErratum.lean`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section AssumptionsAndKHopPolicy

variable {n : ℕ} {S A : Fin n → Type*}

/-- Influence entry $M_{ij}$ from Assumption 3.2:
supremum of $\|\mathbb{P}_i(\cdot \mid s, a) - \mathbb{P}_i(\cdot \mid s', a')\|_1$ over pairs
$(s, a)$ and $(s', a')$ agreeing on all coordinates $k \neq j$. -/
def transitionInfluenceEntry [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (i j : Fin n) : ℝ :=
  sSup { v : ℝ | ∃ (s s' : GlobalState S) (a a' : GlobalAction A),
    (∀ k, k ≠ j → s k = s' k) ∧ (∀ k, k ≠ j → a k = a' k) ∧
    v = ∑ si : S i, |(mdp.localTransition i s a si).toReal -
      (mdp.localTransition i s' a' si).toReal| }

/-- Definitional unfolding of `transitionInfluenceEntry`. -/
theorem transitionInfluenceEntry_def [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (i j : Fin n) :
    transitionInfluenceEntry mdp i j =
      sSup { v : ℝ | ∃ (s s' : GlobalState S) (a a' : GlobalAction A),
        (∀ k, k ≠ j → s k = s' k) ∧ (∀ k, k ≠ j → a k = a' k) ∧
        v = ∑ si : S i, |(mdp.localTransition i s a si).toReal -
          (mdp.localTransition i s' a' si).toReal| } := by rfl

private theorem sum_abs_pmf_sub_le_two {X : Type*} [Fintype X] (p q : PMF X) :
    ∑ x : X, |(p x).toReal - (q x).toReal| ≤ 2 := by
  calc
    ∑ x : X, |(p x).toReal - (q x).toReal|
        ≤ ∑ x : X, ((p x).toReal + (q x).toReal) :=
          Finset.sum_le_sum fun x _ ↦
            (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
    _ = ∑ x : X, (p x).toReal + ∑ x : X, (q x).toReal := Finset.sum_add_distrib
    _ = 2 := by rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]; norm_num

private theorem bddAbove_transitionInfluenceSet [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (i j : Fin n) :
    BddAbove { v : ℝ | ∃ (s s' : GlobalState S) (a a' : GlobalAction A),
      (∀ k, k ≠ j → s k = s' k) ∧ (∀ k, k ≠ j → a k = a' k) ∧
      v = ∑ si : S i, |(mdp.localTransition i s a si).toReal -
        (mdp.localTransition i s' a' si).toReal| } :=
  ⟨2, by
    rintro _ ⟨s, s', a, a', _, _, rfl⟩
    exact sum_abs_pmf_sub_le_two _ _⟩

/-- Nonnegativity of `transitionInfluenceEntry`. -/
theorem transitionInfluenceEntry_nonneg [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (i j : Fin n) :
    0 ≤ transitionInfluenceEntry mdp i j := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Upper bound $M_{ij} \le 2$ for `transitionInfluenceEntry`. -/
theorem transitionInfluenceEntry_le_two [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (i j : Fin n) :
    transitionInfluenceEntry mdp i j ≤ 2 := by
  rcases isEmpty_or_nonempty (GlobalState S × GlobalAction A) with hEmp | ⟨⟨s0, a0⟩⟩
  · have hEmpty : { v : ℝ | ∃ (s s' : GlobalState S) (a a' : GlobalAction A),
        (∀ k, k ≠ j → s k = s' k) ∧ (∀ k, k ≠ j → a k = a' k) ∧
        v = ∑ si : S i, |(mdp.localTransition i s a si).toReal -
          (mdp.localTransition i s' a' si).toReal| } = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, _, a, _⟩
      exact hEmp.false (s, a)
    rw [transitionInfluenceEntry_def, hEmpty, Real.sSup_empty]
    norm_num
  · refine csSup_le ⟨0, s0, s0, a0, a0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp⟩ ?_
    rintro _ ⟨s, s', a, a', _, _, rfl⟩
    exact sum_abs_pmf_sub_le_two _ _

/-- Any pair $(s, a), (s', a')$ agreeing away from agent $j$ has transition $\ell_1$ difference
bounded by `transitionInfluenceEntry mdp i j`. -/
theorem sum_abs_localTransition_sub_le_entry [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (i j : Fin n) {s s' : GlobalState S} {a a' : GlobalAction A}
    (hs : ∀ k, k ≠ j → s k = s' k) (ha : ∀ k, k ≠ j → a k = a' k) :
    ∑ si : S i, |(mdp.localTransition i s a si).toReal -
        (mdp.localTransition i s' a' si).toReal| ≤
      transitionInfluenceEntry mdp i j :=
  le_csSup (bddAbove_transitionInfluenceSet mdp i j) ⟨s, s', a, a', hs, ha, rfl⟩

/-- Assumption 3.2: spatial correlation decay of local
transition probabilities across the graph `mdp.graph` with rate $\omega > 0$ and bound
$\gamma \chi < 2$ (equivalently $\chi < 2 / \gamma$ when $\gamma > 0$), guarding disconnected
agent pairs (`¬ mdp.graph.Reachable i j → M_{ij} = 0`). -/
def HasTransitionDecay [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (ω χ : ℝ) : Prop :=
  0 < ω ∧ 0 ≤ χ ∧ mdp.discount * χ < 2 ∧
    (∀ i j, ¬ mdp.graph.Reachable i j → transitionInfluenceEntry mdp i j = 0) ∧
    ∀ i : Fin n,
      ∑ j ∈ @Finset.filter (Fin n) (fun j ↦ mdp.graph.Reachable i j)
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
        Real.exp (ω * (mdp.graph.dist i j : ℝ)) * transitionInfluenceEntry mdp i j ≤ χ

/-- Definitional unfolding of `HasTransitionDecay`. -/
theorem hasTransitionDecay_def [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (ω χ : ℝ) :
    HasTransitionDecay mdp ω χ =
      (0 < ω ∧ 0 ≤ χ ∧ mdp.discount * χ < 2 ∧
        (∀ i j, ¬ mdp.graph.Reachable i j → transitionInfluenceEntry mdp i j = 0) ∧
        ∀ i : Fin n,
          ∑ j ∈ @Finset.filter (Fin n) (fun j ↦ mdp.graph.Reachable i j)
              (fun _ ↦ Classical.propDecidable _) Finset.univ,
            Real.exp (ω * (mdp.graph.dist i j : ℝ)) * transitionInfluenceEntry mdp i j ≤ χ) :=
  by rfl

/-- Equivalence between `HasTransitionDecay`'s guard `mdp.discount * χ < 2` and `χ < 2 / γ`
whenever `0 < mdp.discount`. -/
theorem hasTransitionDecay_iff_lt_two_div [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) {ω χ : ℝ} (hγ : 0 < mdp.discount) :
    HasTransitionDecay mdp ω χ ↔
      0 < ω ∧ 0 ≤ χ ∧ χ < 2 / mdp.discount ∧
        (∀ i j, ¬ mdp.graph.Reachable i j → transitionInfluenceEntry mdp i j = 0) ∧
        ∀ i : Fin n,
          ∑ j ∈ @Finset.filter (Fin n) (fun j ↦ mdp.graph.Reachable i j)
              (fun _ ↦ Classical.propDecidable _) Finset.univ,
            Real.exp (ω * (mdp.graph.dist i j : ℝ)) * transitionInfluenceEntry mdp i j ≤ χ := by
  simp only [hasTransitionDecay_def, lt_div_iff₀ hγ, mul_comm χ mdp.discount]

/-- Row sum bound $\sum_j M_{ij} \le \chi$ under `HasTransitionDecay`. -/
theorem sum_transitionInfluenceEntry_le_of_decay [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    {mdp : MultiAgentCMDP n S A} {ω χ : ℝ} (hdec : HasTransitionDecay mdp ω χ) (i : Fin n) :
    ∑ j : Fin n, transitionInfluenceEntry mdp i j ≤ χ := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j ↦ mdp.graph.Reachable i j) (f := fun j ↦ transitionInfluenceEntry mdp i j)
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ mdp.graph.Reachable i j),
      transitionInfluenceEntry mdp i j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hdec.2.2.2.1 i j (Finset.mem_filter.mp hj).2
  rw [hzero, add_zero] at hpart
  rw [← hpart, Finset.filter_congr_decidable]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hdec.2.2.2.2 i)
  refine le_mul_of_one_le_left (transitionInfluenceEntry_nonneg mdp i j) ?_
  exact Real.one_le_exp (mul_nonneg hdec.1.le (Nat.cast_nonneg _))

/-- Assumption 3.3: each agent $i$'s local policy $\pi^i(\cdot
\mid s)$ depends only on the $\kappa$-hop neighborhood state $s_{\mathcal{N}_i^\kappa}$. -/
def IsKHopPolicy [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (mdp : MultiAgentCMDP n S A)
    (κ : ℕ) (π : FactorizedPolicy S A) : Prop :=
  ∀ (i : Fin n) (s s' : GlobalState S),
    projState (kHopNeighbors mdp.graph κ i) s = projState (kHopNeighbors mdp.graph κ i) s' →
      π i s = π i s'

/-- Definitional unfolding of `IsKHopPolicy`. -/
theorem isKHopPolicy_def [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (mdp : MultiAgentCMDP n S A)
    (κ : ℕ) (π : FactorizedPolicy S A) :
    IsKHopPolicy mdp κ π =
      (∀ (i : Fin n) (s s' : GlobalState S),
        projState (kHopNeighbors mdp.graph κ i) s =
          projState (kHopNeighbors mdp.graph κ i) s' → π i s = π i s') := by rfl

/-- Membership characterization of `IsKHopPolicy`. -/
@[simp]
theorem isKHopPolicy_iff [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (mdp : MultiAgentCMDP n S A)
    (κ : ℕ) (π : FactorizedPolicy S A) :
    IsKHopPolicy mdp κ π ↔
      ∀ (i : Fin n) (s s' : GlobalState S),
        projState (kHopNeighbors mdp.graph κ i) s =
          projState (kHopNeighbors mdp.graph κ i) s' → π i s = π i s' := by
  rw [isKHopPolicy_def mdp]

/-- Parameterized $\kappa$-hop policy condition: `evalParamPolicy π θ` is a $\kappa$-hop policy
for every global parameter $\theta \in \Theta$. -/
def IsKHopParamPolicy {Θ : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (π : ParamFactorizedPolicy Θ S A) : Prop :=
  ∀ θ : GlobalParam Θ, IsKHopPolicy mdp κ (evalParamPolicy π θ)

/-- Definitional unfolding of `IsKHopParamPolicy`. -/
theorem isKHopParamPolicy_def {Θ : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (π : ParamFactorizedPolicy Θ S A) :
    IsKHopParamPolicy mdp κ π =
      ∀ θ : GlobalParam Θ, IsKHopPolicy mdp κ (evalParamPolicy π θ) := by rfl

/-- Induced $\kappa$-hop policy $\hat{\pi}(\cdot \mid s_{\mathcal{N}_i^\kappa})$ obtained by
fixing the complement coordinates $s_{\mathcal{N}_{-i}^\kappa}$ to a reference global state
`sBar`. -/
def inducedKHopPolicy [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (mdp : MultiAgentCMDP n S A)
    (κ : ℕ) (sBar : GlobalState S) (π : FactorizedPolicy S A) : FactorizedPolicy S A :=
  fun i s ↦ π i (spliceState (kHopNeighbors mdp.graph κ i)
    (projState (kHopNeighbors mdp.graph κ i) s) (fun j ↦ sBar j.1))

/-- Definitional unfolding of `inducedKHopPolicy`. -/
theorem inducedKHopPolicy_def [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (sBar : GlobalState S) (π : FactorizedPolicy S A) :
    inducedKHopPolicy mdp κ sBar π =
      fun i s ↦ π i (spliceState (kHopNeighbors mdp.graph κ i)
        (projState (kHopNeighbors mdp.graph κ i) s) (fun j ↦ sBar j.1)) := by rfl

/-- Pointwise evaluation of `inducedKHopPolicy`. -/
@[simp]
theorem inducedKHopPolicy_apply [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (sBar : GlobalState S) (π : FactorizedPolicy S A)
    (i : Fin n) (s : GlobalState S) :
    inducedKHopPolicy mdp κ sBar π i s =
      π i (spliceState (kHopNeighbors mdp.graph κ i)
        (projState (kHopNeighbors mdp.graph κ i) s) (fun j ↦ sBar j.1)) := by rfl

/-- `inducedKHopPolicy mdp κ sBar π` satisfies `IsKHopPolicy mdp κ`. -/
theorem isKHopPolicy_inducedKHopPolicy [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (sBar : GlobalState S) (π : FactorizedPolicy S A) :
    IsKHopPolicy mdp κ (inducedKHopPolicy mdp κ sBar π) := by
  intro i s s' hproj
  simp only [inducedKHopPolicy_apply mdp, hproj]

/-- A parameterized $\kappa$-hop policy's local score depends only on $s_{\mathcal{N}_i^\kappa}$.
-/
theorem localScore_eq_of_projState_eq {Θ : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] (mdp : MultiAgentCMDP n S A) {κ : ℕ}
    {π : ParamFactorizedPolicy Θ S A} (hkhop : IsKHopParamPolicy mdp κ π)
    (i : Fin n) (θi : Θ i) {s s' : GlobalState S}
    (hs : projState (kHopNeighbors mdp.graph κ i) s =
      projState (kHopNeighbors mdp.graph κ i) s')
    (ai : A i) :
    localScore π i θi s ai = localScore π i θi s' ai := by
  have heq : (fun θi' : Θ i ↦ Real.log (π i θi' s ai).toReal) =
      fun θi' : Θ i ↦ Real.log (π i θi' s' ai).toReal := by
    ext θi'
    have hpi := (isKHopParamPolicy_def mdp κ π).mp hkhop (paramSingle i θi') i s s' hs
    simp only [evalParamPolicy_apply, paramSingle_self] at hpi
    rw [hpi]
  rw [localScore_def, localScore_def, heq]

end AssumptionsAndKHopPolicy

section Proposition3_4

variable {n : ℕ} {S A : Fin n → Type*}

private lemma sum_abs_prod_pmf_sub_le :
    ∀ {m : ℕ} {B : Fin m → Type*} [∀ i, Fintype (B i)] (p q : ∀ i : Fin m, PMF (B i)),
      ∑ a : (∀ i : Fin m, B i),
        |∏ i : Fin m, (p i (a i)).toReal - ∏ i : Fin m, (q i (a i)).toReal| ≤
        ∑ i : Fin m, ∑ b : B i, |(p i b).toReal - (q i b).toReal|
  | 0, _, _, _, _ => by simp
  | m + 1, B, _, p, q => by
    let e : (∀ i : Fin (m + 1), B i) ≃ B 0 × (∀ i : Fin m, B i.succ) :=
      { toFun := fun a ↦ (a 0, fun i ↦ a i.succ)
        invFun := fun ba ↦ Fin.cons ba.1 ba.2
        left_inv := fun a ↦ by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨b, a⟩ ↦ Prod.ext rfl (by ext i; rfl) }
    have hprod : ∀ (r : ∀ i : Fin (m + 1), PMF (B i))
        (ba : B 0 × (∀ i : Fin m, B i.succ)),
        ∏ i : Fin (m + 1), (r i (e.symm ba i)).toReal =
          (r 0 ba.1).toReal * ∏ i : Fin m, (r i.succ (ba.2 i)).toReal := fun r ⟨b, a⟩ ↦ by
      rw [Fin.prod_univ_succ]
      rfl
    have hrew : ∑ a : (∀ i : Fin (m + 1), B i),
          |∏ i : Fin (m + 1), (p i (a i)).toReal -
            ∏ i : Fin (m + 1), (q i (a i)).toReal| =
        ∑ ba : B 0 × (∀ i : Fin m, B i.succ),
          |(p 0 ba.1).toReal * ∏ i : Fin m, (p i.succ (ba.2 i)).toReal -
            (q 0 ba.1).toReal * ∏ i : Fin m, (q i.succ (ba.2 i)).toReal| := by
      rw [← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun ba _ ↦ by rw [hprod p ba, hprod q ba]
    rw [hrew, Fintype.sum_prod_type]
    have hpt : ∀ (b : B 0) (a : ∀ i : Fin m, B i.succ),
        |(p 0 b).toReal * ∏ i : Fin m, (p i.succ (a i)).toReal -
            (q 0 b).toReal * ∏ i : Fin m, (q i.succ (a i)).toReal| ≤
          (p 0 b).toReal *
              |∏ i : Fin m, (p i.succ (a i)).toReal - ∏ i : Fin m, (q i.succ (a i)).toReal| +
            |(p 0 b).toReal - (q 0 b).toReal| *
              ∏ i : Fin m, (q i.succ (a i)).toReal := fun b a ↦ by
      have hdecomp : (p 0 b).toReal * ∏ i : Fin m, (p i.succ (a i)).toReal -
            (q 0 b).toReal * ∏ i : Fin m, (q i.succ (a i)).toReal =
          (p 0 b).toReal *
              (∏ i : Fin m, (p i.succ (a i)).toReal - ∏ i : Fin m, (q i.succ (a i)).toReal) +
            ((p 0 b).toReal - (q 0 b).toReal) *
              ∏ i : Fin m, (q i.succ (a i)).toReal := by ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
    have hprod_sum_q : ∑ a : (∀ i : Fin m, B i.succ),
        ∏ i : Fin m, (q i.succ (a i)).toReal = 1 := by
      rw [← Fintype.prod_sum (fun i : Fin m ↦ fun b : B i.succ ↦ (q i.succ b).toReal)]
      exact Finset.prod_eq_one fun i _ ↦ PMF.sum_toReal_eq_one (q i.succ)
    have ih := sum_abs_prod_pmf_sub_le (fun i : Fin m ↦ p i.succ) (fun i : Fin m ↦ q i.succ)
    calc
      ∑ b : B 0, ∑ a : (∀ i : Fin m, B i.succ),
          |(p 0 b).toReal * ∏ i : Fin m, (p i.succ (a i)).toReal -
            (q 0 b).toReal * ∏ i : Fin m, (q i.succ (a i)).toReal|
        ≤ ∑ b : B 0, ∑ a : (∀ i : Fin m, B i.succ),
            ((p 0 b).toReal *
                |∏ i : Fin m, (p i.succ (a i)).toReal - ∏ i : Fin m, (q i.succ (a i)).toReal| +
              |(p 0 b).toReal - (q 0 b).toReal| * ∏ i : Fin m, (q i.succ (a i)).toReal) :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ hpt b a
      _ = (∑ b : B 0, (p 0 b).toReal) *
            (∑ a : (∀ i : Fin m, B i.succ),
              |∏ i : Fin m, (p i.succ (a i)).toReal - ∏ i : Fin m, (q i.succ (a i)).toReal|) +
            (∑ b : B 0, |(p 0 b).toReal - (q 0 b).toReal|) *
              (∑ a : (∀ i : Fin m, B i.succ), ∏ i : Fin m, (q i.succ (a i)).toReal) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
      _ ≤ (∑ i : Fin m, ∑ b : B i.succ, |(p i.succ b).toReal - (q i.succ b).toReal|) +
            ∑ b : B 0, |(p 0 b).toReal - (q 0 b).toReal| := by
          rw [PMF.sum_toReal_eq_one, one_mul, hprod_sum_q, mul_one]
          exact add_le_add ih le_rfl
      _ = ∑ i : Fin (m + 1), ∑ b : B i, |(p i b).toReal - (q i b).toReal| := by
          rw [Fin.sum_univ_succ]; ring

/-- Policy factorization $\ell_1$-telescoping bound: for any two factorized policies $\pi_1, \pi_2$
and global state $s$, $\|\pi_1(\cdot \mid s) - \pi_2(\cdot \mid s)\|_1 \le \sum_{i \in \mathcal{N}}
\|\pi_1^i(\cdot \mid s) - \pi_2^i(\cdot \mid s)\|_1$. -/
theorem sum_abs_globalPolicy_sub_le [∀ i, Fintype (A i)]
    (π₁ π₂ : FactorizedPolicy S A) (s : GlobalState S) :
    ∑ a : GlobalAction A, |(globalPolicy π₁ s a).toReal - (globalPolicy π₂ s a).toReal| ≤
      ∑ i : Fin n, ∑ ai : A i, |(π₁ i s ai).toReal - (π₂ i s ai).toReal| := by
  have hlhs : ∑ a : GlobalAction A,
        |(globalPolicy π₁ s a).toReal - (globalPolicy π₂ s a).toReal| =
      ∑ a : GlobalAction A,
        |∏ i : Fin n, (π₁ i s (a i)).toReal - ∏ i : Fin n, (π₂ i s (a i)).toReal| :=
    Finset.sum_congr rfl fun a _ ↦ by simp only [globalPolicy_apply, ENNReal.toReal_prod]
  rw [hlhs]
  exact sum_abs_prod_pmf_sub_le (fun i ↦ π₁ i s) (fun i ↦ π₂ i s)

/-- Proposition 3.4:
if every local policy $\pi^i$ varies in $\ell_1$ by at most $c \phi^\kappa$ when states outside
$\mathcal{N}_i^\kappa$ are altered ($c \ge 0$, $\phi \in [0, 1)$), then the induced $\kappa$-hop
policy $\hat{\pi}$ satisfies
$\|\lambda_i^{\hat{\pi}} - \lambda_i^\pi\|_1 \le \frac{n c \phi^\kappa}{(1 - \gamma)^2}$
for every agent $i \in \mathcal{N}$. -/
theorem prop_khop_policy [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) {κ : ℕ} {c φ : ℝ}
    (π : FactorizedPolicy S A) (sBar : GlobalState S)
    (hdec : ∀ (i : Fin n) (s s' : GlobalState S),
      projState (kHopNeighbors mdp.graph κ i) s = projState (kHopNeighbors mdp.graph κ i) s' →
        ∑ ai : A i, |(π i s ai).toReal - (π i s' ai).toReal| ≤ c * φ ^ κ)
    (i : Fin n) :
    ∑ p : S i × A i,
      |localOccupancy mdp (inducedKHopPolicy mdp κ sBar π) i p.1 p.2 -
        localOccupancy mdp π i p.1 p.2| ≤
      (n : ℝ) * c * φ ^ κ / (1 - mdp.discount) ^ 2 := by
  let πHat := inducedKHopPolicy mdp κ sBar π
  have hpi : ∀ s : GlobalState S,
      ∑ a : GlobalAction A, |(globalPolicy πHat s a).toReal - (globalPolicy π s a).toReal| ≤
        (n : ℝ) * c * φ ^ κ := fun s ↦ by
    refine (sum_abs_globalPolicy_sub_le πHat π s).trans ?_
    calc
      ∑ j : Fin n, ∑ aj : A j, |(πHat j s aj).toReal - (π j s aj).toReal|
          ≤ ∑ _j : Fin n, c * φ ^ κ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine hdec j _ s ?_
            exact projState_spliceState _ _ _
      _ = (n : ℝ) * c * φ ^ κ := by simp [mul_assoc]
  have hglobal := ProbabilityTheory.sum_abs_policyOccupancyFlow_sub_le mdp.globalTransition
    mdp.discount_nonneg mdp.discount_lt_one (μ := fun s ↦ (mdp.initDist s).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) hpi
  rw [PMF.sum_toReal_eq_one, one_mul] at hglobal
  calc
    ∑ p : S i × A i, |localOccupancy mdp πHat i p.1 p.2 - localOccupancy mdp π i p.1 p.2|
        = ∑ p : S i × A i,
            |marginalizeOccupancy i (globalOccupancy mdp πHat) p -
              marginalizeOccupancy i (globalOccupancy mdp π) p| := by
          simp_rw [localOccupancy_eq_marginalizeOccupancy]
    _ ≤ ∑ sa : GlobalState S × GlobalAction A,
          |globalOccupancy mdp πHat sa - globalOccupancy mdp π sa| :=
        sum_abs_marginalizeOccupancy_sub_le i (globalOccupancy mdp πHat) (globalOccupancy mdp π)
    _ ≤ (n : ℝ) * c * φ ^ κ / (1 - mdp.discount) ^ 2 := by
        simpa only [globalOccupancy_def] using hglobal

end Proposition3_4

section TruncatedPG

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- $\kappa$-hop truncated Q-function $\widehat{Q}^\pi(r_i; s_{\mathcal{N}_i^\kappa},
a_{\mathcal{N}_i^\kappa})$ evaluated by fixing complement coordinates to $(\bar{s}, \bar{a})$. -/
def truncatedLocalRewardQValue (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (κ : ℕ) (r : S i × A i → ℝ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (sκ : SubState S (kHopNeighbors mdp.graph κ i))
    (aκ : SubAction A (kHopNeighbors mdp.graph κ i)) : ℝ :=
  localRewardQValue mdp π i r
    (spliceState (kHopNeighbors mdp.graph κ i) sκ (fun j ↦ sBar j.1))
    (spliceAction (kHopNeighbors mdp.graph κ i) aκ (fun j ↦ aBar j.1))

/-- Definitional unfolding of `truncatedLocalRewardQValue`. -/
theorem truncatedLocalRewardQValue_def (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (κ : ℕ) (r : S i × A i → ℝ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (sκ : SubState S (kHopNeighbors mdp.graph κ i))
    (aκ : SubAction A (kHopNeighbors mdp.graph κ i)) :
    truncatedLocalRewardQValue mdp π i κ r sBar aBar sκ aκ =
      localRewardQValue mdp π i r
        (spliceState (kHopNeighbors mdp.graph κ i) sκ (fun j ↦ sBar j.1))
        (spliceAction (kHopNeighbors mdp.graph κ i) aκ (fun j ↦ aBar j.1)) := by rfl

/-- Uniform bound on `truncatedLocalRewardQValue`. -/
theorem abs_truncatedLocalRewardQValue_le (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (κ : ℕ) (r : S i × A i → ℝ) {M : ℝ} (hr : ∀ p, |r p| ≤ M)
    (sBar : GlobalState S) (aBar : GlobalAction A)
    (sκ : SubState S (kHopNeighbors mdp.graph κ i))
    (aκ : SubAction A (kHopNeighbors mdp.graph κ i)) :
    |truncatedLocalRewardQValue mdp π i κ r sBar aBar sκ aκ| ≤ M / (1 - mdp.discount) :=
  abs_localRewardQValue_le mdp π i r hr _ _

/-- $\kappa$-hop truncated shadow Q-function $\widehat{Q}_{u_i}^\pi(s_{\mathcal{N}_i^\kappa},
a_{\mathcal{N}_i^\kappa})$ for local utility $u_i$. -/
def truncatedShadowQValue (i : Fin n) (u : (S i × A i → ℝ) → ℝ) (mdp : MultiAgentCMDP n S A)
    (κ : ℕ) (π : FactorizedPolicy S A) (sBar : GlobalState S) (aBar : GlobalAction A)
    (sκ : SubState S (kHopNeighbors mdp.graph κ i))
    (aκ : SubAction A (kHopNeighbors mdp.graph κ i)) : ℝ :=
  truncatedLocalRewardQValue mdp π i κ (shadowReward i u mdp π) sBar aBar sκ aκ

/-- Definitional unfolding of `truncatedShadowQValue`. -/
theorem truncatedShadowQValue_def (i : Fin n) (u : (S i × A i → ℝ) → ℝ)
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (π : FactorizedPolicy S A)
    (sBar : GlobalState S) (aBar : GlobalAction A)
    (sκ : SubState S (kHopNeighbors mdp.graph κ i))
    (aκ : SubAction A (kHopNeighbors mdp.graph κ i)) :
    truncatedShadowQValue i u mdp κ π sBar aBar sκ aκ =
      shadowQValue i u mdp π
        (spliceState (kHopNeighbors mdp.graph κ i) sκ (fun j ↦ sBar j.1))
        (spliceAction (kHopNeighbors mdp.graph κ i) aκ (fun j ↦ aBar j.1)) := by
  rw [truncatedShadowQValue, truncatedLocalRewardQValue_def mdp, shadowQValue_def]

/-- Uniform bound on `truncatedShadowQValue` when the shadow reward is bounded by $M_r$. -/
theorem abs_truncatedShadowQValue_le (i : Fin n) (u : (S i × A i → ℝ) → ℝ)
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (π : FactorizedPolicy S A)
    (sBar : GlobalState S) (aBar : GlobalAction A) {M_r : ℝ}
    (hr : ∀ p, |shadowReward i u mdp π p| ≤ M_r)
    (sκ : SubState S (kHopNeighbors mdp.graph κ i))
    (aκ : SubAction A (kHopNeighbors mdp.graph κ i)) :
    |truncatedShadowQValue i u mdp κ π sBar aBar sκ aκ| ≤ M_r / (1 - mdp.discount) :=
  abs_truncatedLocalRewardQValue_le mdp π i κ (shadowReward i u mdp π) hr sBar aBar sκ aκ

section PolicyGradientEstimator

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Truncated policy gradient estimator $\widehat{\nabla}_{\theta_i} \mathcal{L}(\theta, \mu)$:
$\frac{1}{1 - \gamma} \sum_{s, a} d^{\pi_\theta}(s) \pi_\theta(a \mid s)
\bigl(\frac{1}{n} \sum_{j \in \mathcal{N}_i^\kappa}
(\widehat{Q}_{f_j}^{\pi_\theta}(s_{\mathcal{N}_j^\kappa}, a_{\mathcal{N}_j^\kappa}) +
\mu_j \widehat{Q}_{g_j}^{\pi_\theta}(s_{\mathcal{N}_j^\kappa}, a_{\mathcal{N}_j^\kappa}))\bigr)
\nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s)$. -/
def truncatedPolicyGrad (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (i : Fin n) : Θ i :=
  (1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
    discountedStateOccupancy mdp (evalParamPolicy π θ) s •
      ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
        (((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
          (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
            (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a) +
          μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
            (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a))) •
          localScore π i (θ i) s (a i))

/-- Definitional unfolding of `truncatedPolicyGrad`. -/
theorem truncatedPolicyGrad_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (i : Fin n) :
    truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i =
      (1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            (((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
              (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
                (projState (kHopNeighbors mdp.graph κ j) s)
                (projAction (kHopNeighbors mdp.graph κ j) a) +
              μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
                (projState (kHopNeighbors mdp.graph κ j) s)
                (projAction (kHopNeighbors mdp.graph κ j) a))) •
              localScore π i (θ i) s (a i)) := by rfl

/-- Infinite discounted trajectory series representation
for `truncatedPolicyGrad`:
$\sum_{k=0}^\infty \gamma^k \mathbb{E}\bigl[\nabla_{\theta_i}\log \pi_{\theta_i}^i(a_i^k \mid
s^k) \cdot \frac{1}{n}\sum_{j \in \mathcal{N}_i^\kappa}(\widehat{Q}_{f_j} + \mu_j
\widehat{Q}_{g_j})\bigr] = \widehat{\nabla}_{\theta_i} \mathcal{L}(\theta, \mu)$. -/
theorem hasSum_truncatedPolicyGrad_trajectory (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (θ : GlobalParam Θ) (μ : Fin n → ℝ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (i : Fin n) :
    HasSum
      (fun k : ℕ ↦ mdp.discount ^ k •
        ∑ sa : GlobalState S × GlobalAction A,
          (ProbabilityTheory.stepStateActionPMF mdp.globalTransition mdp.initDist
            (globalPolicy (evalParamPolicy π θ)) k sa).toReal •
            (((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
              (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
                (projState (kHopNeighbors mdp.graph κ j) sa.1)
                (projAction (kHopNeighbors mdp.graph κ j) sa.2) +
              μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
                (projState (kHopNeighbors mdp.graph κ j) sa.1)
                (projAction (kHopNeighbors mdp.graph κ j) sa.2))) •
              localScore π i (θ i) sa.1 (sa.2 i)))
      (truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i) := by
  let vec : GlobalState S × GlobalAction A → Θ i := fun sa ↦
    ((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
      (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
        (projState (kHopNeighbors mdp.graph κ j) sa.1)
        (projAction (kHopNeighbors mdp.graph κ j) sa.2) +
      μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
        (projState (kHopNeighbors mdp.graph κ j) sa.1)
        (projAction (kHopNeighbors mdp.graph κ j) sa.2))) •
      localScore π i (θ i) sa.1 (sa.2 i)
  have hs : HasSum
      (fun k : ℕ ↦ ∑ sa : GlobalState S × GlobalAction A,
        (mdp.discount ^ k *
          (ProbabilityTheory.stepStateActionPMF mdp.globalTransition mdp.initDist
            (globalPolicy (evalParamPolicy π θ)) k sa).toReal) • vec sa)
      (∑ sa : GlobalState S × GlobalAction A,
        globalOccupancy mdp (evalParamPolicy π θ) sa • vec sa) :=
    hasSum_sum fun sa _ ↦ by
      rw [globalOccupancy_def]
      exact (ProbabilityTheory.hasSum_pow_mul_stepStateActionPMF mdp.globalTransition
        mdp.initDist mdp.discount_nonneg mdp.discount_lt_one
        (globalPolicy (evalParamPolicy π θ)) sa).smul_const (vec sa)
  have hterm : ∀ k : ℕ,
      (mdp.discount ^ k • ∑ sa : GlobalState S × GlobalAction A,
        (ProbabilityTheory.stepStateActionPMF mdp.globalTransition mdp.initDist
          (globalPolicy (evalParamPolicy π θ)) k sa).toReal • vec sa) =
      ∑ sa : GlobalState S × GlobalAction A,
        (mdp.discount ^ k *
          (ProbabilityTheory.stepStateActionPMF mdp.globalTransition mdp.initDist
            (globalPolicy (evalParamPolicy π θ)) k sa).toReal) • vec sa := fun k ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
  have hlim : (∑ sa : GlobalState S × GlobalAction A,
        globalOccupancy mdp (evalParamPolicy π θ) sa • vec sa) =
      truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i := by
    rw [truncatedPolicyGrad_def, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1γ : 1 - mdp.discount ≠ 0 := (sub_pos.mpr mdp.discount_lt_one).ne'
    have hoc := globalOccupancy_eq_discountedStateOccupancy_mul mdp (evalParamPolicy π θ) (s, a)
    have hocc : globalOccupancy mdp (evalParamPolicy π θ) (s, a) =
        (1 - mdp.discount)⁻¹ *
          (discountedStateOccupancy mdp (evalParamPolicy π θ) s *
            (globalPolicy (evalParamPolicy π θ) s a).toReal) := by
      have hmul := congrArg ((1 - mdp.discount)⁻¹ * ·) hoc
      dsimp at hmul
      rwa [← mul_assoc, inv_mul_cancel₀ h1γ, one_mul] at hmul
    dsimp only [vec]
    simp only [smul_smul]
    congr 1
    rw [hocc]
    ring
  have hs' : HasSum
      (fun k : ℕ ↦ mdp.discount ^ k • ∑ sa : GlobalState S × GlobalAction A,
        (ProbabilityTheory.stepStateActionPMF mdp.globalTransition mdp.initDist
          (globalPolicy (evalParamPolicy π θ)) k sa).toReal • vec sa)
      (∑ sa : GlobalState S × GlobalAction A,
        globalOccupancy mdp (evalParamPolicy π θ) sa • vec sa) := by
    simpa only [← hterm] using hs
  exact hlim ▸ hs'

/-- Uniform norm bound on `truncatedPolicyGrad`:
$\|\widehat{\nabla}_{\theta_i} \mathcal{L}(\theta, \mu)\|_2 \le
\frac{|\mathcal{N}_i^\kappa| (1 + \mu_{\max}) M_r M_\pi}{n (1 - \gamma)^2}$. -/
theorem norm_truncatedPolicyGrad_le (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (i : Fin n)
    {M_r M_π μMax : ℝ} (hMr : 0 ≤ M_r) (hμMax : 0 ≤ μMax)
    (hf : ∀ j p, |shadowReward j (prob.f j) mdp (evalParamPolicy π θ) p| ≤ M_r)
    (hg : ∀ j p, |shadowReward j (prob.g j) mdp (evalParamPolicy π θ) p| ≤ M_r)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π)
    (hμ : ∀ j, |μ j| ≤ μMax) :
    ‖truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i‖ ≤
      ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μMax) * M_r * M_π /
        ((n : ℝ) * (1 - mdp.discount) ^ 2) := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hq_bdd : ∀ (s : GlobalState S) (a : GlobalAction A),
      |(1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
        (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
          (projState (kHopNeighbors mdp.graph κ j) s)
          (projAction (kHopNeighbors mdp.graph κ j) a) +
        μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
          (projState (kHopNeighbors mdp.graph κ j) s)
          (projAction (kHopNeighbors mdp.graph κ j) a))| ≤
        ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μMax) * M_r /
          ((n : ℝ) * (1 - mdp.discount)) := fun s a ↦ by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |∑ j ∈ kHopNeighbors mdp.graph κ i,
        (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
          (projState (kHopNeighbors mdp.graph κ j) s)
          (projAction (kHopNeighbors mdp.graph κ j) a) +
        μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
          (projState (kHopNeighbors mdp.graph κ j) s)
          (projAction (kHopNeighbors mdp.graph κ j) a))| ≤
        ((kHopNeighbors mdp.graph κ i).card : ℝ) *
          ((1 + μMax) * (M_r / (1 - mdp.discount))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have hf' := abs_truncatedShadowQValue_le j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
        (hf j) (projState (kHopNeighbors mdp.graph κ j) s)
        (projAction (kHopNeighbors mdp.graph κ j) a)
      have hg' := abs_truncatedShadowQValue_le j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
        (hg j) (projState (kHopNeighbors mdp.graph κ j) s)
        (projAction (kHopNeighbors mdp.graph κ j) a)
      have hmul : |μ j| * |truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
            (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a)| ≤
          μMax * (M_r / (1 - mdp.discount)) :=
        mul_le_mul (hμ j) hg' (abs_nonneg _) hμMax
      linarith
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    field_simp [hn, h1γ.ne']
  rw [truncatedPolicyGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1γ.le)]
  let B : ℝ :=
    ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μMax) * M_r * M_π /
      ((n : ℝ) * (1 - mdp.discount))
  have hsum_s : ‖∑ s : GlobalState S,
      discountedStateOccupancy mdp (evalParamPolicy π θ) s •
        ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
          (((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
            (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
              (projState (kHopNeighbors mdp.graph κ j) s)
              (projAction (kHopNeighbors mdp.graph κ j) a) +
            μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
              (projState (kHopNeighbors mdp.graph κ j) s)
              (projAction (kHopNeighbors mdp.graph κ j) a))) •
            localScore π i (θ i) s (a i))‖ ≤ B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ s : GlobalState S,
          ‖discountedStateOccupancy mdp (evalParamPolicy π θ) s •
            ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
              (((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
                (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
                  (projState (kHopNeighbors mdp.graph κ j) s)
                  (projAction (kHopNeighbors mdp.graph κ j) a) +
                μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
                  (projState (kHopNeighbors mdp.graph κ j) s)
                  (projAction (kHopNeighbors mdp.graph κ j) a))) •
                localScore π i (θ i) s (a i))‖
        ≤ ∑ s : GlobalState S, discountedStateOccupancy mdp (evalParamPolicy π θ) s * B := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (discountedStateOccupancy_nonneg _ _ s)]
          refine mul_le_mul_of_nonneg_left ?_ (discountedStateOccupancy_nonneg _ _ s)
          calc
            ‖∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
                (((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
                  (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
                    (projState (kHopNeighbors mdp.graph κ j) s)
                    (projAction (kHopNeighbors mdp.graph κ j) a) +
                  μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
                    (projState (kHopNeighbors mdp.graph κ j) s)
                    (projAction (kHopNeighbors mdp.graph κ j) a))) •
                  localScore π i (θ i) s (a i))‖
              ≤ ∑ a : GlobalAction A, ‖(globalPolicy (evalParamPolicy π θ) s a).toReal •
                  (((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
                    (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
                      (projState (kHopNeighbors mdp.graph κ j) s)
                      (projAction (kHopNeighbors mdp.graph κ j) a) +
                    μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
                      (projState (kHopNeighbors mdp.graph κ j) s)
                      (projAction (kHopNeighbors mdp.graph κ j) a))) •
                    localScore π i (θ i) s (a i))‖ := norm_sum_le _ _
            _ ≤ ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal * B := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
                  Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                refine (mul_le_mul (hq_bdd s a) (hscore s (a i)) (norm_nonneg _)
                  (by positivity)).trans_eq ?_
                dsimp only [B]
                ring
            _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ = B := by rw [← Finset.sum_mul, sum_discountedStateOccupancy, one_mul]
  refine (mul_le_mul_of_nonneg_left hsum_s (inv_nonneg.mpr h1γ.le)).trans_eq ?_
  dsimp only [B]
  field_simp [hn, h1γ.ne']

omit [∀ i, Fintype (S i)] in
private theorem sum_globalAction_split_single (i : Fin n)
    {E : Type*} [AddCommMonoid E]
    (f : A i → (∀ k : {k : Fin n // k ≠ i}, A k.1) → E) :
    (∑ a : GlobalAction A, f (a i) (fun k ↦ a k.1)) =
      ∑ ai : A i, ∑ aRest : (∀ k : {k : Fin n // k ≠ i}, A k.1), f ai aRest := by
  classical
  let e : GlobalAction A ≃ A i × (∀ k : {k : Fin n // k ≠ i}, A k.1) :=
    { toFun := fun a ↦ (a i, fun k ↦ a k.1)
      invFun := fun ba k ↦ if hk : k = i then hk ▸ ba.1 else ba.2 ⟨k, hk⟩
      left_inv := fun a ↦ by
        ext k
        dsimp
        split_ifs with hk
        · subst hk; rfl
        · rfl
      right_inv := fun ⟨b, a⟩ ↦ Prod.ext (by simp) (by ext k; simp [k.2]) }
  rw [Fintype.sum_equiv e (fun a ↦ f (a i) (fun k ↦ a k.1)) (fun ba ↦ f ba.1 ba.2) (fun _ ↦ rfl),
    Fintype.sum_prod_type]

omit [∀ i, Fintype (S i)] in
private theorem prod_globalPolicy_split_single
    (π : FactorizedPolicy S A) (i : Fin n) (s : GlobalState S) (a : GlobalAction A) :
    (globalPolicy π s a).toReal =
      (π i s (a i)).toReal * ∏ k : {k : Fin n // k ≠ i}, (π k.1 s (a k.1)).toReal := by
  classical
  rw [globalPolicy_apply, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact complement cancellation ($\mathcal{T}_2 = 0$ in the proof of Lemma 3.5,
`app/appendix2.tex` line 323): for every $j \in \mathcal{N}_{-i}^\kappa$, since $i \notin
\mathcal{N}_j^\kappa$, the truncated shadow Q-function $\widehat{Q}_{u_j}^\pi$ is independent of
$a_i$, so its score-weighted expectation vanishes identically whenever local policies are positive
and differentiable. -/
theorem sum_kHopComplement_truncatedQ_smul_score_eq_zero (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (i j : Fin n)
    (hj : j ∈ kHopComplement mdp.graph κ i) (u : (S j × A j → ℝ) → ℝ)
    (hpos : ∀ s ai, 0 < (π i (θ i) s ai).toReal)
    (hdiff : ∀ s ai, DifferentiableAt ℝ (fun θi' ↦ (π i θi' s ai).toReal) (θ i))
    (s : GlobalState S) :
    ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
      (truncatedShadowQValue j u mdp κ (evalParamPolicy π θ) sBar aBar
        (projState (kHopNeighbors mdp.graph κ j) s)
        (projAction (kHopNeighbors mdp.graph κ j) a) •
        localScore π i (θ i) s (a i)) = 0 := by
  have hi_not : i ∉ kHopNeighbors mdp.graph κ j :=
    mem_kHopComplement_iff_not_mem_kHopNeighbors.mp hj
  let Qrest : (∀ k : {k : Fin n // k ≠ i}, A k.1) → ℝ := fun aRest ↦
    truncatedShadowQValue j u mdp κ (evalParamPolicy π θ) sBar aBar
      (projState (kHopNeighbors mdp.graph κ j) s)
      (fun k ↦ aRest ⟨k.1, fun hki ↦ hi_not (hki ▸ k.2)⟩)
  have hrew : ∀ a : GlobalAction A,
      (globalPolicy (evalParamPolicy π θ) s a).toReal •
        (truncatedShadowQValue j u mdp κ (evalParamPolicy π θ) sBar aBar
          (projState (kHopNeighbors mdp.graph κ j) s)
          (projAction (kHopNeighbors mdp.graph κ j) a) •
          localScore π i (θ i) s (a i)) =
      (Qrest (fun k ↦ a k.1) * ∏ k : {k : Fin n // k ≠ i},
          (π k.1 (θ k.1) s (a k.1)).toReal) •
        ((π i (θ i) s (a i)).toReal • localScore π i (θ i) s (a i)) := fun a ↦ by
    have hqeq : truncatedShadowQValue j u mdp κ (evalParamPolicy π θ) sBar aBar
          (projState (kHopNeighbors mdp.graph κ j) s)
          (projAction (kHopNeighbors mdp.graph κ j) a) = Qrest (fun k ↦ a k.1) := by
      dsimp only [Qrest]
      rw [truncatedShadowQValue_def, truncatedShadowQValue_def]
      congr 2
      ext k
      rw [projAction_apply]
    rw [hqeq, prod_globalPolicy_split_single (evalParamPolicy π θ) i s a, evalParamPolicy_apply]
    simp only [smul_smul, evalParamPolicy_apply]
    congr 1
    ring
  simp_rw [hrew]
  rw [sum_globalAction_split_single i
    (fun ai aRest ↦ (Qrest aRest * ∏ k : {k : Fin n // k ≠ i},
        (π k.1 (θ k.1) s (aRest k)).toReal) •
      ((π i (θ i) s ai).toReal • localScore π i (θ i) s ai))]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun aRest _ ↦ ?_
  rw [← Finset.smul_sum, sum_toReal_smul_localScore_eq_zero π i (θ i) s (hpos s) (hdiff s),
    smul_zero]

/-- Explicit shadow-Q spatial decay property for agent $j$ at hop radius $\kappa$: varying $(s, a)$
outside $\mathcal{N}_j^\kappa$ changes $Q_{u_j}^\pi(s, a)$ by at most `qErr`. -/
def HasShadowQDecay (mdp : MultiAgentCMDP n S A) (κ : ℕ) (π : FactorizedPolicy S A)
    (j : Fin n) (u : (S j × A j → ℝ) → ℝ) (qErr : ℝ) : Prop :=
  ∀ (s s' : GlobalState S) (a a' : GlobalAction A),
    projState (kHopNeighbors mdp.graph κ j) s = projState (kHopNeighbors mdp.graph κ j) s' →
    projAction (kHopNeighbors mdp.graph κ j) a = projAction (kHopNeighbors mdp.graph κ j) a' →
    |shadowQValue j u mdp π s a - shadowQValue j u mdp π s' a'| ≤ qErr

/-- Definitional unfolding of `HasShadowQDecay`. -/
theorem hasShadowQDecay_def (mdp : MultiAgentCMDP n S A) (κ : ℕ) (π : FactorizedPolicy S A)
    (j : Fin n) (u : (S j × A j → ℝ) → ℝ) (qErr : ℝ) :
    HasShadowQDecay mdp κ π j u qErr =
      (∀ (s s' : GlobalState S) (a a' : GlobalAction A),
        projState (kHopNeighbors mdp.graph κ j) s = projState (kHopNeighbors mdp.graph κ j) s' →
        projAction (kHopNeighbors mdp.graph κ j) a = projAction (kHopNeighbors mdp.graph κ j) a' →
        |shadowQValue j u mdp π s a - shadowQValue j u mdp π s' a'| ≤ qErr) := by rfl

/-- Every `HasShadowQDecay` bound immediately yields the truncation error bound
$|\widehat{Q}_{u_j}^\pi(s_{\mathcal{N}_j^\kappa}, a_{\mathcal{N}_j^\kappa}) - Q_{u_j}^\pi(s, a)|
\le \mathrm{qErr}$. -/
theorem abs_truncatedShadowQValue_sub_shadowQValue_le {mdp : MultiAgentCMDP n S A} {κ : ℕ}
    {π : FactorizedPolicy S A} {j : Fin n} {u : (S j × A j → ℝ) → ℝ} {qErr : ℝ}
    (hdec : HasShadowQDecay mdp κ π j u qErr)
    (sBar s : GlobalState S) (aBar a : GlobalAction A) :
    |truncatedShadowQValue j u mdp κ π sBar aBar
        (projState (kHopNeighbors mdp.graph κ j) s)
        (projAction (kHopNeighbors mdp.graph κ j) a) - shadowQValue j u mdp π s a| ≤ qErr := by
  rw [truncatedShadowQValue_def]
  exact hdec _ s _ a (projState_spliceState _ _ _) (projAction_spliceAction _ _ _)

/-- **Repaired Lemma 3.5**:
when local policies are positive and differentiable with score bounded by $M_\pi$, and the shadow
Q-functions satisfy spatial decay `HasShadowQDecay` with error `qErr` (taking
$qErr = c_0 \phi_0^\kappa$ in particular), the truncated policy gradient estimator satisfies
$\|\widehat{\nabla}_{\theta_i}\mathcal{L}(\theta, \mu) -
\nabla_{\theta_i}\mathcal{L}(\theta, \mu)\|_2
\le \frac{(1 + \|\mu\|_\infty) M_\pi \cdot \mathrm{qErr}}{1 - \gamma}$. -/
theorem norm_truncatedPolicyGrad_sub_le_of_decay (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (θ : GlobalParam Θ) (μ : Fin n → ℝ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (i : Fin n) {M_π μMax qErr : ℝ} (hμMax : 0 ≤ μMax) (hqErr : 0 ≤ qErr)
    (hpos : ∀ j s aj, 0 < (π j (θ j) s aj).toReal)
    (hdiff : ∀ j s aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s aj).toReal) (θ j))
    (hf_diff : ∀ j : Fin n, DifferentiableAt ℝ (prob.f j)
      (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (hg_diff : ∀ j : Fin n, DifferentiableAt ℝ (prob.g j)
      (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π)
    (hμ : ∀ j, |μ j| ≤ μMax)
    (hq_f : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.f j) qErr)
    (hq_g : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.g j) qErr) :
    ‖truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i -
        gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ) θ i‖ ≤
      (1 + μMax) * M_π * qErr / (1 - mdp.discount) := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  rw [gradient_lagrangianParam_apply mdp prob π θ μ hpos hdiff hf_diff hg_diff i]
  rw [truncatedPolicyGrad_def]
  let Qhat_sum : GlobalState S → GlobalAction A → ℝ := fun s a ↦
    (1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
      (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
        (projState (kHopNeighbors mdp.graph κ j) s)
        (projAction (kHopNeighbors mdp.graph κ j) a) +
      μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
        (projState (kHopNeighbors mdp.graph κ j) s)
        (projAction (kHopNeighbors mdp.graph κ j) a))
  let Qfull_sum : GlobalState S → GlobalAction A → ℝ := fun s a ↦
    (1 / (n : ℝ)) * ∑ j : Fin n,
      (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
      μ j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a)
  let Qhat_all : GlobalState S → GlobalAction A → ℝ := fun s a ↦
    (1 / (n : ℝ)) * ∑ j : Fin n,
      (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
        (projState (kHopNeighbors mdp.graph κ j) s)
        (projAction (kHopNeighbors mdp.graph κ j) a) +
      μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
        (projState (kHopNeighbors mdp.graph κ j) s)
        (projAction (kHopNeighbors mdp.graph κ j) a))
  have hcomp_zero : ∀ s : GlobalState S,
      ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
        ((Qhat_all s a - Qhat_sum s a) • localScore π i (θ i) s (a i)) = 0 := fun s ↦ by
    have hsplit : ∀ a : GlobalAction A,
        Qhat_all s a - Qhat_sum s a =
          (1 / (n : ℝ)) * ∑ j ∈ kHopComplement mdp.graph κ i,
            (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
              (projState (kHopNeighbors mdp.graph κ j) s)
              (projAction (kHopNeighbors mdp.graph κ j) a) +
            μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
              (projState (kHopNeighbors mdp.graph κ j) s)
              (projAction (kHopNeighbors mdp.graph κ j) a)) := fun a ↦ by
      dsimp only [Qhat_all, Qhat_sum]
      rw [← mul_sub]
      congr 1
      have hunion := kHopNeighbors_union_kHopComplement mdp.graph κ i
      have hdisj := disjoint_kHopNeighbors_kHopComplement mdp.graph κ i
      rw [← hunion, Finset.sum_union hdisj]
      ring
    simp_rw [hsplit, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hf0 := sum_kHopComplement_truncatedQ_smul_score_eq_zero mdp π κ θ sBar aBar i j hj
      (prob.f j) (hpos i) (hdiff i) s
    have hg0 := sum_kHopComplement_truncatedQ_smul_score_eq_zero mdp π κ θ sBar aBar i j hj
      (prob.g j) (hpos i) (hdiff i) s
    have hadd : ∀ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
        (((1 / (n : ℝ)) * (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ)
            sBar aBar (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a) +
          μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
            (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a))) •
          localScore π i (θ i) s (a i)) =
        (1 / (n : ℝ)) • ((globalPolicy (evalParamPolicy π θ) s a).toReal •
          (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
            (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a) • localScore π i (θ i) s (a i))) +
        ((1 / (n : ℝ)) * μ j) • ((globalPolicy (evalParamPolicy π θ) s a).toReal •
          (truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
            (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a) • localScore π i (θ i) s (a i))) :=
      fun a ↦ by
        rw [mul_add, add_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          smul_smul, smul_smul]
        congr 2 <;> ring
    simp_rw [hadd, Finset.sum_add_distrib, ← Finset.smul_sum, hf0, hg0, smul_zero, add_zero]
  have hdiff_eq :
      (1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
          discountedStateOccupancy mdp (evalParamPolicy π θ) s •
            ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
              (Qhat_sum s a • localScore π i (θ i) s (a i)) -
        (1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
          discountedStateOccupancy mdp (evalParamPolicy π θ) s •
            ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
              (Qfull_sum s a • localScore π i (θ i) s (a i)) =
      (1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            ((Qhat_all s a - Qfull_sum s a) • localScore π i (θ i) s (a i)) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← smul_sub]
    congr 1
    have hc := hcomp_zero s
    rw [← Finset.sum_sub_distrib]
    have hadd : (∑ a : GlobalAction A, ((globalPolicy (evalParamPolicy π θ) s a).toReal •
          (Qhat_sum s a • localScore π i (θ i) s (a i)) -
          (globalPolicy (evalParamPolicy π θ) s a).toReal •
          (Qfull_sum s a • localScore π i (θ i) s (a i)))) +
        ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
          ((Qhat_all s a - Qhat_sum s a) • localScore π i (θ i) s (a i)) =
      ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
        ((Qhat_all s a - Qfull_sum s a) • localScore π i (θ i) s (a i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [← smul_sub, ← sub_smul, ← add_smul, ← smul_add]
      congr 2
      ring
    rw [← hadd, hc, add_zero]
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1γ.le)]
  have hqdiff_le : ∀ s a, |Qhat_all s a - Qfull_sum s a| ≤ (1 + μMax) * qErr := fun s a ↦ by
    dsimp only [Qhat_all, Qfull_sum]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    have hterm_j : ∀ j : Fin n,
        |(truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
            (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a) +
          μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
            (projState (kHopNeighbors mdp.graph κ j) s)
            (projAction (kHopNeighbors mdp.graph κ j) a)) -
        (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
          μ j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a)| ≤
        (1 + μMax) * qErr := fun j ↦ by
      have hsp :
          (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
              (projState (kHopNeighbors mdp.graph κ j) s)
              (projAction (kHopNeighbors mdp.graph κ j) a) +
            μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
              (projState (kHopNeighbors mdp.graph κ j) s)
              (projAction (kHopNeighbors mdp.graph κ j) a)) -
          (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
            μ j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a) =
          (truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
              (projState (kHopNeighbors mdp.graph κ j) s)
              (projAction (kHopNeighbors mdp.graph κ j) a) -
            shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a) +
          μ j * (truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
              (projState (kHopNeighbors mdp.graph κ j) s)
              (projAction (kHopNeighbors mdp.graph κ j) a) -
            shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a) := by ring
      rw [hsp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have hf' := abs_truncatedShadowQValue_sub_shadowQValue_le (hq_f j) sBar s aBar a
      have hg' := abs_truncatedShadowQValue_sub_shadowQValue_le (hq_g j) sBar s aBar a
      nlinarith [hμ j, abs_nonneg (μ j)]
    calc
      1 / (n : ℝ) *
          |∑ j : Fin n,
            ((truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar
                (projState (kHopNeighbors mdp.graph κ j) s)
                (projAction (kHopNeighbors mdp.graph κ j) a) +
              μ j * truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar
                (projState (kHopNeighbors mdp.graph κ j) s)
                (projAction (kHopNeighbors mdp.graph κ j) a)) -
            (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
              μ j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a))|
        ≤ 1 / (n : ℝ) * ∑ _j : Fin n, (1 + μMax) * qErr :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_j j))
            (by positivity)
      _ = (1 + μMax) * qErr := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hsum_le : ‖∑ s : GlobalState S,
      discountedStateOccupancy mdp (evalParamPolicy π θ) s •
        ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
          ((Qhat_all s a - Qfull_sum s a) • localScore π i (θ i) s (a i))‖ ≤
      (1 + μMax) * M_π * qErr := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ s : GlobalState S,
          ‖discountedStateOccupancy mdp (evalParamPolicy π θ) s •
            ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
              ((Qhat_all s a - Qfull_sum s a) • localScore π i (θ i) s (a i))‖
        ≤ ∑ s : GlobalState S, discountedStateOccupancy mdp (evalParamPolicy π θ) s *
            ((1 + μMax) * M_π * qErr) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (discountedStateOccupancy_nonneg _ _ s)]
          refine mul_le_mul_of_nonneg_left ?_ (discountedStateOccupancy_nonneg _ _ s)
          calc
            ‖∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
                ((Qhat_all s a - Qfull_sum s a) • localScore π i (θ i) s (a i))‖
              ≤ ∑ a : GlobalAction A, ‖(globalPolicy (evalParamPolicy π θ) s a).toReal •
                  ((Qhat_all s a - Qfull_sum s a) • localScore π i (θ i) s (a i))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal *
                  ((1 + μMax) * M_π * qErr) := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
                  Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                exact (mul_le_mul (hqdiff_le s a) (hscore s (a i)) (norm_nonneg _)
                  (by positivity)).trans_eq (by ring)
            _ = (1 + μMax) * M_π * qErr := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ = (1 + μMax) * M_π * qErr := by
          rw [← Finset.sum_mul, sum_discountedStateOccupancy, one_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1γ.le)).trans_eq (by ring)

end PolicyGradientEstimator

end TruncatedPG

attribute [nolint defsWithUnderscore] HasShadowQDecay HasTransitionDecay IsKHopParamPolicy
  IsKHopPolicy inducedKHopPolicy transitionInfluenceEntry truncatedLocalRewardQValue
  truncatedPolicyGrad truncatedShadowQValue

end Papers.arxiv_2305_17568
