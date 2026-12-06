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

public import Papers.arxiv_2305_17568.TruncatedPolicyGradient
public import PaperLib.Probability.Decision.MarkovDecisionProcess.TemporalDifference

import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linter.Style

/-!
# Temporal-Difference Evaluation Subroutine, Sample Complexity, and Accuracy Assumption

Formalization of Algorithm 2, Proposition F.4, and Assumption 4.5 from Donghao Ying, Yunkai
Zhang, Yuhao Ding, Alec Koppel, and
Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General
Utilities* (`arXiv:2305.17568v1`), together with a concrete 2-agent $\kappa = 0$ counterexample
refuting the omitted state-aggregation oscillation term in Proposition F.4.

## Main declarations

* `Papers.arxiv_2305_17568.mdpStateActionKernel`,
  `Papers.arxiv_2305_17568.localStateActionProj`,
  `Papers.arxiv_2305_17568.tdEvalSubroutine`: joint state-action Markov kernel, $\kappa$-hop
  state-action projection, and Algorithm 2 asynchronous tabular TD(0) iterates.
* `Papers.arxiv_2305_17568.prop_subroutine_complexity_repaired`,
  `Papers.arxiv_2305_17568.prop_subroutine_complexity_shadow`,
  `Papers.arxiv_2305_17568.prop_subroutine_complexity_exact`: repaired high-probability sample
  complexity of Algorithm 2 under geometric exploration with
  explicit aggregation-oscillation term
  $\frac{1 + \gamma}{1 - \sqrt{\gamma}} \varepsilon_{\mathrm{osc}}$ and exact specialization when
  $\varepsilon_{\mathrm{osc}} = 0$.
* `Papers.arxiv_2305_17568.prop_subroutine_complexity_erratum_counterexample`: 2-agent binary
  $\kappa = 0$ counterexample satisfying Eq. (46) with $k_0 = 2$ and
  $\sigma = 1 / 8$ for both agents, where $\widehat{Q}_0^\pi(0, 0) = 1 / 8 \ne 1 / 4 =
  Q_{\mathrm{proj}}^\star(0, 0)$ refutes the paper's $\varepsilon_{\mathrm{osc}} = 0$ bound in
  Eq. (47).
* `Papers.arxiv_2305_17568.HasQEstimationAccuracy`: Assumption 4.5 on
  $\mathcal{O}(\epsilon_0^{-2})$ truncated Q-function estimation accuracy.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`:
- Appendix D.1: `mdpStateActionKernel`,
  `localStateActionProj`, `tdEvalSubroutine`.
- Appendix F.1 (`Proposition F.4`): `prop_subroutine_complexity_repaired`,
  `prop_subroutine_complexity_exact`, `prop_subroutine_complexity_erratum_counterexample`.
- Section 4:
  `HasQEstimationAccuracy`.

## Formalization Notes

- In `app/appendix3.tex` (`Proposition F.4`),
  the TD(0) sample complexity bound claims
  $\|\widetilde{Q}_i^K - \widehat{Q}_i^{\pi_\theta}\|_\infty \le C_i / \sqrt{K + k_1} +
  C'_i / (K + k_1)$ under the geometric exploration condition (Eq. (46))
  alone, omitting the state-aggregation oscillation error
  $\frac{1 + \gamma}{1 - \sqrt{\gamma}} \varepsilon_{\mathrm{osc}}$. Moreover, for heterogeneous
  local spaces the neighborhood cardinality term is $\log |\mathcal{S}_{\mathcal{N}_i^\kappa}
  \times \mathcal{A}_{\mathcal{N}_i^\kappa}|$ rather than
  $|\mathcal{N}_i^\kappa| \log(|\mathcal{S}_i| |\mathcal{A}_i|)$.
  `prop_subroutine_complexity_repaired` proves the repaired bound, and
  `prop_subroutine_complexity_erratum_counterexample` constructs a 2-agent binary CMDP with
  $\kappa = 0$ refuting the $\varepsilon_{\mathrm{osc}} = 0$ claim.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_17568

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

section TDSubroutine

variable {n : ℕ} {S A : Fin n → Type*}
variable [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]

/-- Joint state-action Markov transition kernel on `GlobalState S × GlobalAction A` induced by
`mdp.globalTransition` and factorized policy `π`: given `(s, a)`, sample `s' ~ P(· | s, a)`
followed by `a' ~ π(· | s')`. -/
def mdpStateActionKernel (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (sa : GlobalState S × GlobalAction A) : PMF (GlobalState S × GlobalAction A) :=
  (mdp.globalTransition sa.1 sa.2).bind fun s' ↦ (globalPolicy π s').map fun a' ↦ (s', a')

/-- Definitional unfolding of `mdpStateActionKernel`. -/
theorem mdpStateActionKernel_def (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) :
    mdpStateActionKernel mdp π =
      fun sa ↦ (mdp.globalTransition sa.1 sa.2).bind fun s' ↦
        (globalPolicy π s').map fun a' ↦ (s', a') := by rfl

/-- Transition probability formula for `mdpStateActionKernel`. -/
@[simp]
theorem mdpStateActionKernel_apply (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (sa sa' : GlobalState S × GlobalAction A) :
    mdpStateActionKernel mdp π sa sa' =
      mdp.globalTransition sa.1 sa.2 sa'.1 * globalPolicy π sa'.1 sa'.2 := by
  classical
  simp only [mdpStateActionKernel_def mdp, PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Finset.mul_sum, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_eq_single sa' (fun p _ hp ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ sa') h)).trans ?_
  · exact ite_eq_right_iff.mpr fun h ↦ absurd (h.symm.trans Prod.mk.eta) hp
  · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Real-valued transition probability formula for `mdpStateActionKernel`. -/
theorem toReal_mdpStateActionKernel_apply (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (sa sa' : GlobalState S × GlobalAction A) :
    (mdpStateActionKernel mdp π sa sa').toReal =
      (mdp.globalTransition sa.1 sa.2 sa'.1).toReal * (globalPolicy π sa'.1 sa'.2).toReal := by
  rw [mdpStateActionKernel_apply mdp, ENNReal.toReal_mul]

/-- Bellman fixed-point equation for `localRewardQValue` with respect to
`mdpStateActionKernel`. -/
theorem localRewardQValue_bellman_eq_mdpStateActionKernel (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) (i : Fin n) (r : S i × A i → ℝ)
    (sa : GlobalState S × GlobalAction A) :
    localRewardQValue mdp π i r sa.1 sa.2 =
      r (sa.1 i, sa.2 i) +
        mdp.discount * ∑ sa' : GlobalState S × GlobalAction A,
          (mdpStateActionKernel mdp π sa sa').toReal *
            localRewardQValue mdp π i r sa'.1 sa'.2 := by
  rw [localRewardQValue_def mdp]
  dsimp only
  rw [ProbabilityTheory.randPolicyQValue_bellman_eq, liftLocalReward_apply, Fintype.sum_prod_type]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [toReal_mdpStateActionKernel_apply]

/-- Projection of a global state-action pair `(s, a)` onto agent `i`'s $\kappa$-hop neighborhood
state-action space $\mathcal{S}_{\mathcal{N}_i^\kappa} \times \mathcal{A}_{\mathcal{N}_i^\kappa}$.
-/
def localStateActionProj (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n)
    (sa : GlobalState S × GlobalAction A) :
    SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) :=
  (projState (kHopNeighbors mdp.graph κ i) sa.1, projAction (kHopNeighbors mdp.graph κ i) sa.2)

/-- Definitional unfolding of `localStateActionProj`. -/
theorem localStateActionProj_def (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n) :
    localStateActionProj mdp κ i =
      fun sa ↦ (projState (kHopNeighbors mdp.graph κ i) sa.1,
        projAction (kHopNeighbors mdp.graph κ i) sa.2) := by rfl

/-- Pointwise evaluation formula for `localStateActionProj`. -/
@[simp]
theorem localStateActionProj_apply (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n)
    (sa : GlobalState S × GlobalAction A) :
    localStateActionProj mdp κ i sa =
      (projState (kHopNeighbors mdp.graph κ i) sa.1,
        projAction (kHopNeighbors mdp.graph κ i) sa.2) := by rfl

/-- Asynchronous tabular TD(0) evaluation subroutine along a trajectory `z : ℕ → GlobalState S ×
GlobalAction A` starting
from the zero vector on $\mathcal{S}_{\mathcal{N}_i^\kappa} \times
\mathcal{A}_{\mathcal{N}_i^\kappa}$. -/
def tdEvalSubroutine [∀ j, DecidableEq (S j)] [∀ j, DecidableEq (A j)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n) (r : S i × A i → ℝ) (η : ℕ → ℝ)
    (z : ℕ → GlobalState S × GlobalAction A) (k : ℕ) :
    SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) → ℝ :=
  tdIterates (localStateActionProj mdp κ i) (fun sa ↦ r (sa.1 i, sa.2 i)) mdp.discount η 0 z k

/-- Definitional unfolding of `tdEvalSubroutine`. -/
theorem tdEvalSubroutine_def [∀ j, DecidableEq (S j)] [∀ j, DecidableEq (A j)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n) (r : S i × A i → ℝ) (η : ℕ → ℝ)
    (z : ℕ → GlobalState S × GlobalAction A) (k : ℕ) :
    tdEvalSubroutine mdp κ i r η z k =
      tdIterates (localStateActionProj mdp κ i)
        (fun sa ↦ r (sa.1 i, sa.2 i)) mdp.discount η 0 z k := by rfl

/-- Initial iterate $\widetilde{Q}_i^0 = 0$ of `tdEvalSubroutine`. -/
@[simp]
theorem tdEvalSubroutine_zero [∀ j, DecidableEq (S j)] [∀ j, DecidableEq (A j)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n) (r : S i × A i → ℝ) (η : ℕ → ℝ)
    (z : ℕ → GlobalState S × GlobalAction A) :
    tdEvalSubroutine mdp κ i r η z 0 = 0 :=
  tdIterates_zero (localStateActionProj mdp κ i) _ _ _ _ _

/-- One-step asynchronous TD(0) update of `tdEvalSubroutine`. -/
@[simp]
theorem tdEvalSubroutine_succ [∀ j, DecidableEq (S j)] [∀ j, DecidableEq (A j)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n) (r : S i × A i → ℝ) (η : ℕ → ℝ)
    (z : ℕ → GlobalState S × GlobalAction A) (k : ℕ) :
    tdEvalSubroutine mdp κ i r η z (k + 1) =
      tdStep (localStateActionProj mdp κ i) (fun sa ↦ r (sa.1 i, sa.2 i)) mdp.discount (η k)
        (tdEvalSubroutine mdp κ i r η z k) (z k) (z (k + 1)) :=
  tdIterates_succ (localStateActionProj mdp κ i) _ mdp.discount _ _ _ k

/-- Coordinatewise evaluation of one TD(0) update step of `tdEvalSubroutine`. -/
theorem tdEvalSubroutine_succ_apply [∀ j, DecidableEq (S j)] [∀ j, DecidableEq (A j)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n) (r : S i × A i → ℝ) (η : ℕ → ℝ)
    (z : ℕ → GlobalState S × GlobalAction A) (k : ℕ)
    (p : SubState S (kHopNeighbors mdp.graph κ i) ×
      SubAction A (kHopNeighbors mdp.graph κ i)) :
    tdEvalSubroutine mdp κ i r η z (k + 1) p =
      if p = localStateActionProj mdp κ i (z k) then
        tdEvalSubroutine mdp κ i r η z k p + η k *
          (r ((z k).1 i, (z k).2 i) +
            mdp.discount * tdEvalSubroutine mdp κ i r η z k
              (localStateActionProj mdp κ i (z (k + 1))) -
            tdEvalSubroutine mdp κ i r η z k p)
      else tdEvalSubroutine mdp κ i r η z k p := by
  rw [tdEvalSubroutine_succ mdp, tdStep_apply]

end TDSubroutine

section PropositionC4

variable {n : ℕ} {S A : Fin n → Type*}
variable [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]

/-- Subleading $O(1 / (K + k_1))$ complexity constant $C'_i$ in Proposition F.4. -/
def tdSubroutineConstC' (mdp : MultiAgentCMDP n S A) (M_r σ h k₁ : ℝ) (k₀ : ℕ) : ℝ :=
  2 / (1 - Real.sqrt mdp.discount) *
    max (16 * (4 * M_r / (1 - mdp.discount) + 2 * M_r) * h * k₀ / σ)
      (2 * M_r / (1 - mdp.discount) * (k₀ + k₁))

/-- Definitional unfolding of `tdSubroutineConstC'`. -/
theorem tdSubroutineConstC'_def (mdp : MultiAgentCMDP n S A) (M_r σ h k₁ : ℝ) (k₀ : ℕ) :
    tdSubroutineConstC' mdp M_r σ h k₁ k₀ =
      2 / (1 - Real.sqrt mdp.discount) *
        max (16 * (4 * M_r / (1 - mdp.discount) + 2 * M_r) * h * k₀ / σ)
          (2 * M_r / (1 - mdp.discount) * (k₀ + k₁)) := by rfl

/-- Leading $O(1 / \sqrt{K + k_1})$ complexity constant $C_i$ in Proposition F.4. -/
def tdSubroutineConstC (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n)
    (M_r σ h δ : ℝ) (k₀ K : ℕ) : ℝ :=
  let Y := SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i)
  6 * (4 * M_r / (1 - mdp.discount) + 2 * M_r) / (1 - Real.sqrt mdp.discount) *
    Real.sqrt (h * k₀ / σ * (Real.log (2 * k₀ * (K : ℝ) ^ 2 / δ) + Real.log (Fintype.card Y)))

/-- Definitional unfolding of `tdSubroutineConstC`. -/
theorem tdSubroutineConstC_def (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n)
    (M_r σ h δ : ℝ) (k₀ K : ℕ) :
    tdSubroutineConstC mdp κ i M_r σ h δ k₀ K =
      6 * (4 * M_r / (1 - mdp.discount) + 2 * M_r) / (1 - Real.sqrt mdp.discount) *
        Real.sqrt (h * k₀ / σ * (Real.log (2 * k₀ * (K : ℝ) ^ 2 / δ) +
          Real.log (Fintype.card (SubState S (kHopNeighbors mdp.graph κ i) ×
            SubAction A (kHopNeighbors mdp.graph κ i))))) := by rfl

variable [∀ j, DecidableEq (S j)] [∀ j, DecidableEq (A j)]

/-- **Repaired Proposition F.4**: under $k_0$-step geometric
exploration across $\kappa$-hop fibers with probability $\sigma > 0$, polynomial step sizes
$\eta_Q^k = h / (k + k_1)$, and aggregation oscillation bound
$|\widehat{Q}_i^\pi(r_i; s_{\mathcal{N}_i^\kappa}, a_{\mathcal{N}_i^\kappa}) -
Q_i^\pi(r_i; s, a)| \le \varepsilon_{\mathrm{osc}}$, the Algorithm 2 iterates concentrate
around $\widehat{Q}_i^\pi$ up to $C_i / \sqrt{K + k_1} + C'_i / (K + k_1) +
\frac{1 + \gamma}{1 - \sqrt{\gamma}} \varepsilon_{\mathrm{osc}}$ with probability at least
$1 - \delta$. -/
theorem prop_subroutine_complexity_repaired {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace (GlobalState S × GlobalAction A)]
    [DiscreteMeasurableSpace (GlobalState S × GlobalAction A)]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → GlobalState S × GlobalAction A}
    (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (κ : ℕ) (i : Fin n)
    (r : S i × A i → ℝ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : GlobalState S × GlobalAction A → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ sa' : GlobalState S × GlobalAction A,
          (mdpStateActionKernel mdp π (Z k ω) sa').toReal * f sa')
    {M_r : ℝ} (hMr0 : 0 ≤ M_r) (hr : ∀ p, |r p| ≤ M_r)
    {ε_osc : ℝ} (hε_osc0 : 0 ≤ ε_osc)
    (hosc : ∀ sa : GlobalState S × GlobalAction A,
      |truncatedLocalRewardQValue mdp π i κ r sBar aBar
          (projState (kHopNeighbors mdp.graph κ i) sa.1)
          (projAction (kHopNeighbors mdp.graph κ i) sa.2) -
        localRewardQValue mdp π i r sa.1 sa.2| ≤ ε_osc)
    {k₀ : ℕ} {σ : ℝ} (hk₀ : 0 < k₀) (hσ0 : 0 < σ)
    (hexp : ∀ (sa : GlobalState S × GlobalAction A)
      (p' : SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i)),
      σ ≤ ∑ sa' : GlobalState S × GlobalAction A,
        if localStateActionProj mdp κ i sa' = p' then
          (markovPow (mdpStateActionKernel mdp π) k₀ sa sa').toReal
        else 0)
    {h k₁ : ℝ} (hh : 1 / σ * max 2 (1 / (1 - Real.sqrt mdp.discount)) ≤ h)
    (hk₁ : max (max (2 * h) (4 * σ * h)) (k₀ : ℝ) ≤ k₁)
    {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let εBar : ℝ := 4 * M_r / (1 - mdp.discount) + 2 * M_r
    let C_i : ℝ := 6 * εBar / (1 - Real.sqrt mdp.discount) *
      Real.sqrt (h * k₀ / σ *
        (Real.log (2 * k₀ * (K : ℝ) ^ 2 / δ) +
          Real.log (Fintype.card
            (SubState S (kHopNeighbors mdp.graph κ i) ×
              SubAction A (kHopNeighbors mdp.graph κ i)))))
    let C'_i : ℝ := 2 / (1 - Real.sqrt mdp.discount) *
      max (16 * εBar * h * k₀ / σ) (2 * M_r / (1 - mdp.discount) * (k₀ + k₁))
    1 - δ ≤ P.real {ω | ∀ p,
      |tdEvalSubroutine mdp κ i r (fun k ↦ h / ((k : ℝ) + k₁)) (fun m ↦ Z m ω) K p -
        truncatedLocalRewardQValue mdp π i κ r sBar aBar p.1 p.2| ≤
        C_i / Real.sqrt ((K : ℝ) + k₁) + C'_i / ((K : ℝ) + k₁) +
          (1 + mdp.discount) / (1 - Real.sqrt mdp.discount) * ε_osc} := by
  have hY : Nonempty (SubState S (kHopNeighbors mdp.graph κ i) ×
      SubAction A (kHopNeighbors mdp.graph κ i)) :=
    ⟨localStateActionProj mdp κ i (sBar, aBar)⟩
  exact tabular_td_error_bound (P := P) (ℱ := ℱ) (Z := Z) (mdpStateActionKernel mdp π)
    hZ hMarkov (localStateActionProj mdp κ i) (fun sa ↦ r (sa.1 i, sa.2 i))
    mdp.discount_nonneg mdp.discount_lt_one hMr0 (fun sa ↦ hr (sa.1 i, sa.2 i))
    (localRewardQValue_bellman_eq_mdpStateActionKernel mdp π i r)
    (fun p ↦ abs_truncatedLocalRewardQValue_le mdp π i κ r hr sBar aBar p.1 p.2)
    hε_osc0 hosc hk₀ hσ0 hexp hh hk₁ hK hδ0 hδ1


/-- Shadow-reward specialization of `prop_subroutine_complexity_repaired` deriving the oscillation
bound $\varepsilon_{\mathrm{osc}}$ directly from `HasShadowQDecay`. -/
theorem prop_subroutine_complexity_shadow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace (GlobalState S × GlobalAction A)]
    [DiscreteMeasurableSpace (GlobalState S × GlobalAction A)]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → GlobalState S × GlobalAction A}
    (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (κ : ℕ) (i : Fin n)
    (u : (S i × A i → ℝ) → ℝ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : GlobalState S × GlobalAction A → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ sa' : GlobalState S × GlobalAction A,
          (mdpStateActionKernel mdp π (Z k ω) sa').toReal * f sa')
    {M_r : ℝ} (hMr0 : 0 ≤ M_r) (hr : ∀ p, |shadowReward i u mdp π p| ≤ M_r)
    {ε_osc : ℝ} (hε_osc0 : 0 ≤ ε_osc) (hdec : HasShadowQDecay mdp κ π i u ε_osc)
    {k₀ : ℕ} {σ : ℝ} (hk₀ : 0 < k₀) (hσ0 : 0 < σ)
    (hexp : ∀ (sa : GlobalState S × GlobalAction A)
      (p' : SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i)),
      σ ≤ ∑ sa' : GlobalState S × GlobalAction A,
        if localStateActionProj mdp κ i sa' = p' then
          (markovPow (mdpStateActionKernel mdp π) k₀ sa sa').toReal
        else 0)
    {h k₁ : ℝ} (hh : 1 / σ * max 2 (1 / (1 - Real.sqrt mdp.discount)) ≤ h)
    (hk₁ : max (max (2 * h) (4 * σ * h)) (k₀ : ℝ) ≤ k₁)
    {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ∀ p,
      |tdEvalSubroutine mdp κ i (shadowReward i u mdp π) (fun k ↦ h / ((k : ℝ) + k₁))
          (fun m ↦ Z m ω) K p -
        truncatedShadowQValue i u mdp κ π sBar aBar p.1 p.2| ≤
        tdSubroutineConstC mdp κ i M_r σ h δ k₀ K / Real.sqrt ((K : ℝ) + k₁) +
          tdSubroutineConstC' mdp M_r σ h k₁ k₀ / ((K : ℝ) + k₁) +
          (1 + mdp.discount) / (1 - Real.sqrt mdp.discount) * ε_osc} := by
  have hts : ∀ (sκ : SubState S (kHopNeighbors mdp.graph κ i))
      (aκ : SubAction A (kHopNeighbors mdp.graph κ i)),
      truncatedShadowQValue i u mdp κ π sBar aBar sκ aκ =
        truncatedLocalRewardQValue mdp π i κ (shadowReward i u mdp π) sBar aBar sκ aκ :=
    fun _ _ ↦ by
      rw [truncatedShadowQValue_def, shadowQValue_def, ← truncatedLocalRewardQValue_def]
  have hrep := prop_subroutine_complexity_repaired mdp π κ i (shadowReward i u mdp π) sBar aBar
    hZ hMarkov hMr0 hr hε_osc0
    (fun sa ↦ by
      have h := abs_truncatedShadowQValue_sub_shadowQValue_le hdec sBar sa.1 aBar sa.2
      rwa [hts, shadowQValue_def] at h)
    hk₀ hσ0 hexp hh hk₁ hK hδ0 hδ1
  dsimp only at hrep
  simp_rw [← hts] at hrep
  rwa [tdSubroutineConstC_def, tdSubroutineConstC'_def]

/-- Exact ($\varepsilon_{\mathrm{osc}} = 0$) specialization of
`prop_subroutine_complexity_repaired`: when
$\widehat{Q}_i^\pi(s_{\mathcal{N}_i^\kappa}, a_{\mathcal{N}_i^\kappa}) = Q_i^\pi(s, a)$
holds identically across all global states and actions, the bound Eq. (47)
holds without the oscillation error term. -/
theorem prop_subroutine_complexity_exact {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace (GlobalState S × GlobalAction A)]
    [DiscreteMeasurableSpace (GlobalState S × GlobalAction A)]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → GlobalState S × GlobalAction A}
    (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (κ : ℕ) (i : Fin n)
    (r : S i × A i → ℝ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : GlobalState S × GlobalAction A → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ sa' : GlobalState S × GlobalAction A,
          (mdpStateActionKernel mdp π (Z k ω) sa').toReal * f sa')
    {M_r : ℝ} (hMr0 : 0 ≤ M_r) (hr : ∀ p, |r p| ≤ M_r)
    (hosc : ∀ sa : GlobalState S × GlobalAction A,
      truncatedLocalRewardQValue mdp π i κ r sBar aBar
        (projState (kHopNeighbors mdp.graph κ i) sa.1)
        (projAction (kHopNeighbors mdp.graph κ i) sa.2) =
      localRewardQValue mdp π i r sa.1 sa.2)
    {k₀ : ℕ} {σ : ℝ} (hk₀ : 0 < k₀) (hσ0 : 0 < σ)
    (hexp : ∀ (sa : GlobalState S × GlobalAction A)
      (p' : SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i)),
      σ ≤ ∑ sa' : GlobalState S × GlobalAction A,
        if localStateActionProj mdp κ i sa' = p' then
          (markovPow (mdpStateActionKernel mdp π) k₀ sa sa').toReal
        else 0)
    {h k₁ : ℝ} (hh : 1 / σ * max 2 (1 / (1 - Real.sqrt mdp.discount)) ≤ h)
    (hk₁ : max (max (2 * h) (4 * σ * h)) (k₀ : ℝ) ≤ k₁)
    {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let εBar : ℝ := 4 * M_r / (1 - mdp.discount) + 2 * M_r
    let C_i : ℝ := 6 * εBar / (1 - Real.sqrt mdp.discount) *
      Real.sqrt (h * k₀ / σ *
        (Real.log (2 * k₀ * (K : ℝ) ^ 2 / δ) +
          Real.log (Fintype.card
            (SubState S (kHopNeighbors mdp.graph κ i) ×
              SubAction A (kHopNeighbors mdp.graph κ i)))))
    let C'_i : ℝ := 2 / (1 - Real.sqrt mdp.discount) *
      max (16 * εBar * h * k₀ / σ) (2 * M_r / (1 - mdp.discount) * (k₀ + k₁))
    1 - δ ≤ P.real {ω | ∀ p,
      |tdEvalSubroutine mdp κ i r (fun k ↦ h / ((k : ℝ) + k₁)) (fun m ↦ Z m ω) K p -
        truncatedLocalRewardQValue mdp π i κ r sBar aBar p.1 p.2| ≤
        C_i / Real.sqrt ((K : ℝ) + k₁) + C'_i / ((K : ℝ) + k₁)} := by
  have hrep := prop_subroutine_complexity_repaired mdp π κ i r sBar aBar hZ hMarkov hMr0 hr
    (ε_osc := 0) le_rfl (fun sa ↦ by simp [hosc sa]) hk₀ hσ0 hexp hh hk₁ hK hδ0 hδ1
  simpa only [mul_zero, add_zero] using hrep

end PropositionC4

section ErratumCounterexample

private def uniformFinPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]

@[simp]
private theorem uniformFinPMF_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    uniformFinPMF α x = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

private abbrev ceSA : Fin 2 → Type := fun _ ↦ Fin 2
private abbrev ceX : Type := GlobalState ceSA × GlobalAction ceSA

private def ceFin2Equiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := Prod.ext rfl rfl

private theorem ceFin2Equiv_symm_zero (a b : Fin 2) : ceFin2Equiv.symm (a, b) 0 = a := by
  simp [ceFin2Equiv]

private theorem ceFin2Equiv_symm_one (a b : Fin 2) : ceFin2Equiv.symm (a, b) 1 = b := by
  simp [ceFin2Equiv]

private theorem ce_fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private def ceLocalTransition (i : Fin 2) (s : GlobalState ceSA) (_a : GlobalAction ceSA) :
    PMF (Fin 2) :=
  if i = 0 then (if s 1 = 1 then uniformFinPMF (Fin 2) else PMF.pure 0)
  else uniformFinPMF (Fin 2)

private def ceMDP : MultiAgentCMDP 2 ceSA ceSA where
  localTransition := ceLocalTransition
  initDist := uniformFinPMF (GlobalState ceSA)
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  graph := lineGraph 2

private def cePolicy : FactorizedPolicy ceSA ceSA := fun _ _ ↦ uniformFinPMF (Fin 2)

private def ceInitSA : PMF ceX :=
  ceMDP.initDist.bind fun s ↦ (globalPolicy cePolicy s).map fun a ↦ (s, a)

private abbrev ceY : Type :=
  SubState ceSA (kHopNeighbors ceMDP.graph 0 0) ×
    SubAction ceSA (kHopNeighbors ceMDP.graph 0 0)

private theorem ce_zero_mem : (0 : Fin 2) ∈ kHopNeighbors ceMDP.graph 0 0 :=
  self_mem_kHopNeighbors ceMDP.graph 0 0

private def ceYEquiv : ceY ≃ Fin 2 × Fin 2 where
  toFun y := (y.1 ⟨0, ce_zero_mem⟩, y.2 ⟨0, ce_zero_mem⟩)
  invFun p := (fun _ ↦ p.1, fun _ ↦ p.2)
  left_inv y := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · have hj : j.1 = 0 := by simpa using j.2
      exact congrArg y.1 (Subtype.ext hj.symm)
    · have hj : j.1 = 0 := by simpa using j.2
      exact congrArg y.2 (Subtype.ext hj.symm)
  right_inv _ := rfl

private theorem ce_card_Y : Fintype.card ceY = 4 := by
  rw [Fintype.card_congr ceYEquiv]
  simp

private def ceReward : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.1 = 1 then 1 else 0

private theorem cePolicy_isKHop : IsKHopPolicy ceMDP 0 cePolicy := by
  rw [isKHopPolicy_iff]
  intro _ _ _ _
  rfl

private theorem ceInitSA_apply (sa : ceX) : ceInitSA sa = (16 : ℝ≥0∞)⁻¹ := by
  classical
  have hg : ∀ s : GlobalState ceSA, globalPolicy cePolicy s sa.2 = (4 : ℝ≥0∞)⁻¹ := fun s ↦ by
    rw [globalPolicy_apply, Fin.prod_univ_two]
    simp only [cePolicy, uniformFinPMF_apply, Fintype.card_fin]
    exact (ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))).symm.trans
      (by norm_num)
  simp only [ceInitSA, PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Finset.mul_sum, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type']
  have hsum : (∑ p : ceX, if sa = (p.1, p.2) then
      ceMDP.initDist p.1 * globalPolicy cePolicy p.1 p.2 else 0) =
      ceMDP.initDist sa.1 * globalPolicy cePolicy sa.1 sa.2 := by
    refine (Finset.sum_eq_single sa (fun p _ hp ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ sa) h)).trans ?_
    · exact ite_eq_right_iff.mpr fun h ↦ absurd (h.symm.trans Prod.mk.eta) hp
    · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hsum, hg sa.1]
  have hi : ceMDP.initDist sa.1 = (4 : ℝ≥0∞)⁻¹ := by
    change uniformFinPMF (GlobalState ceSA) sa.1 = _
    rw [uniformFinPMF_apply]
    have hc : Fintype.card (GlobalState ceSA) = 4 := by
      rw [Fintype.card_congr ceFin2Equiv]; simp
    rw [hc]
    norm_num
  rw [hi]
  exact (ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))).symm.trans (by norm_num)

private theorem ceKernel_apply (sa sa' : ceX) :
    mdpStateActionKernel ceMDP cePolicy sa sa' =
      if sa.1 1 = 1 then (16 : ℝ≥0∞)⁻¹
      else if sa'.1 0 = 0 then (8 : ℝ≥0∞)⁻¹ else 0 := by
  rw [mdpStateActionKernel_apply, MultiAgentCMDP.globalTransition_apply, globalPolicy_apply,
    Fin.prod_univ_two, Fin.prod_univ_two]
  have hp0 : cePolicy 0 sa'.1 (sa'.2 0) = (2 : ℝ≥0∞)⁻¹ := by
    simp [cePolicy, uniformFinPMF_apply]
  have hp1 : cePolicy 1 sa'.1 (sa'.2 1) = (2 : ℝ≥0∞)⁻¹ := by
    simp [cePolicy, uniformFinPMF_apply]
  have ht1 : ceMDP.localTransition 1 sa.1 sa.2 (sa'.1 1) = (2 : ℝ≥0∞)⁻¹ := by
    change ceLocalTransition 1 sa.1 sa.2 (sa'.1 1) = _
    simp [ceLocalTransition, uniformFinPMF_apply]
  have ht0 : ceMDP.localTransition 0 sa.1 sa.2 (sa'.1 0) =
      if sa.1 1 = 1 then (2 : ℝ≥0∞)⁻¹ else if sa'.1 0 = 0 then 1 else 0 := by
    change ceLocalTransition 0 sa.1 sa.2 (sa'.1 0) = _
    simp only [ceLocalTransition, ↓reduceIte]
    split_ifs with h1 h0
    · simp [uniformFinPMF_apply]
    · simp [PMF.pure_apply, h0]
    · simp [PMF.pure_apply, h0]
  rw [ht0, ht1, hp0, hp1]
  have h22 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ :=
    (ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))).symm.trans (by norm_num)
  have h44 : (4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ = (16 : ℝ≥0∞)⁻¹ :=
    (ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))).symm.trans (by norm_num)
  have h24 : (2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ :=
    (ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))).symm.trans (by norm_num)
  by_cases h1 : sa.1 1 = 1
  · simp [h1, h22, h44]
  · by_cases h0 : sa'.1 0 = 0 <;> simp [h1, h0, h22, h24]

private theorem toReal_ceKernel_apply (sa sa' : ceX) :
    (mdpStateActionKernel ceMDP cePolicy sa sa').toReal =
      if sa.1 1 = 1 then (1 / 16 : ℝ)
      else if sa'.1 0 = 0 then (1 / 8 : ℝ) else 0 := by
  rw [ceKernel_apply]
  split_ifs <;> norm_num

private theorem ceKernel_two_step (sa sa'' : ceX) :
    (markovPow (mdpStateActionKernel ceMDP cePolicy) 2 sa sa'').toReal =
      if sa''.1 0 = 0 then (3 / 32 : ℝ) else (1 / 32 : ℝ) := by
  rw [toReal_markovPow_succ]
  have h1 : ∀ sa' : ceX, (markovPow (mdpStateActionKernel ceMDP cePolicy) 1 sa' sa'').toReal =
      (mdpStateActionKernel ceMDP cePolicy sa' sa'').toReal := fun sa' ↦ by
    rw [toReal_markovPow_succ]
    simp only [markovPow_zero, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
      ENNReal.toReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  simp_rw [h1, toReal_ceKernel_apply]
  rw [Fintype.sum_prod_type, ← ceFin2Equiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ceFin2Equiv_symm_zero, ceFin2Equiv_symm_one]
  have hsum_a : ∀ s'0 s'1 : Fin 2,
      (∑ _a' : GlobalAction ceSA,
        (if sa.1 1 = 1 then (1 / 16 : ℝ) else if s'0 = 0 then 1 / 8 else 0) *
          (if s'1 = 1 then (1 / 16 : ℝ) else if sa''.1 0 = 0 then 1 / 8 else 0)) =
        4 * ((if sa.1 1 = 1 then (1 / 16 : ℝ) else if s'0 = 0 then 1 / 8 else 0) *
          (if s'1 = 1 then (1 / 16 : ℝ) else if sa''.1 0 = 0 then 1 / 8 else 0)) := fun _ _ ↦ by
    rw [Finset.sum_const]
    have hc : Fintype.card (GlobalAction ceSA) = 4 := by
      rw [Fintype.card_congr ceFin2Equiv]; simp
    rw [Finset.card_univ, hc, nsmul_eq_mul]
    norm_num
  simp only [hsum_a]
  by_cases h11 : sa.1 1 = 1 <;> by_cases h00 : sa''.1 0 = 0 <;> simp [h11, h00] <;> norm_num

private theorem ce_exploration (i : Fin 2) (sa : ceX)
    (p' : SubState ceSA (kHopNeighbors ceMDP.graph 0 i) ×
      SubAction ceSA (kHopNeighbors ceMDP.graph 0 i)) :
    (1 / 8 : ℝ) ≤ ∑ sa' : ceX,
      if localStateActionProj ceMDP 0 i sa' = p' then
        (markovPow (mdpStateActionKernel ceMDP cePolicy) 2 sa sa').toReal
      else 0 := by
  have hi_mem : i ∈ kHopNeighbors ceMDP.graph 0 i := self_mem_kHopNeighbors _ 0 i
  let j : Fin 2 := 1 - i
  have hji : j ≠ i := by fin_cases i <;> decide
  let witness : Fin 2 × Fin 2 → ceX := fun uv ↦
    (fun k ↦ if k = i then p'.1 ⟨i, hi_mem⟩ else uv.1,
     fun k ↦ if k = i then p'.2 ⟨i, hi_mem⟩ else uv.2)
  have hwit_inj : Function.Injective witness := by
    intro u v huv
    have h1 := congrFun (congrArg Prod.fst huv) j
    have h2 := congrFun (congrArg Prod.snd huv) j
    simp only [witness, hji, ↓reduceIte] at h1 h2
    exact Prod.ext h1 h2
  have hwit_mem : ∀ uv : Fin 2 × Fin 2, localStateActionProj ceMDP 0 i (witness uv) = p' := by
    intro uv
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · have hk : k.1 = i := by simpa using k.2
      simp only [localStateActionProj_apply, projState_apply, witness, hk, ↓reduceIte]
      exact congrArg p'.1 (Subtype.ext hk.symm)
    · have hk : k.1 = i := by simpa using k.2
      simp only [localStateActionProj_apply, projAction_apply, witness, hk, ↓reduceIte]
      exact congrArg p'.2 (Subtype.ext hk.symm)
  let S_sub : Finset ceX := Finset.univ.image witness
  have hS_sub : S_sub ⊆ Finset.univ := Finset.subset_univ _
  have hnonneg : ∀ sa' : ceX, 0 ≤
      if localStateActionProj ceMDP 0 i sa' = p' then
        (markovPow (mdpStateActionKernel ceMDP cePolicy) 2 sa sa').toReal
      else 0 := fun _ ↦ by
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  calc
    (1 / 8 : ℝ) = ∑ _uv : Fin 2 × Fin 2, (1 / 32 : ℝ) := by norm_num
    _ = ∑ _sa' ∈ S_sub, (1 / 32 : ℝ) := by
        rw [Finset.sum_image (fun u _ v _ h ↦ hwit_inj h)]
    _ ≤ ∑ sa' ∈ S_sub,
          if localStateActionProj ceMDP 0 i sa' = p' then
            (markovPow (mdpStateActionKernel ceMDP cePolicy) 2 sa sa').toReal
          else 0 := by
        refine Finset.sum_le_sum fun sa' hsa' ↦ ?_
        rcases Finset.mem_image.mp hsa' with ⟨uv, _, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hwit_mem uv) h), ceKernel_two_step]
        split_ifs <;> norm_num
    _ ≤ ∑ sa' : ceX,
          if localStateActionProj ceMDP 0 i sa' = p' then
            (markovPow (mdpStateActionKernel ceMDP cePolicy) 2 sa sa').toReal
          else 0 := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ hnonneg _

private theorem eq_of_bellman_fixed_point {X : Type*} [Fintype X] [Nonempty X]
    {K : X → PMF X} {r : X → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q₁ Q₂ : X → ℝ}
    (h1 : ∀ x, Q₁ x = r x + γ * ∑ x', (K x x').toReal * Q₁ x')
    (h2 : ∀ x, Q₂ x = r x + γ * ∑ x', (K x x').toReal * Q₂ x') :
    Q₁ = Q₂ := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |Q₁ x - Q₂ x|)
  have hM : ∀ x, |Q₁ x - Q₂ x| ≤ M :=
    fun x ↦ Finset.le_sup' (fun y ↦ |Q₁ y - Q₂ y|) (Finset.mem_univ x)
  have hM_le : M ≤ γ * M := by
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have hdiff : Q₁ x - Q₂ x = γ * ∑ x', (K x x').toReal * (Q₁ x' - Q₂ x') := by
      rw [h1 x, h2 x]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    calc
      |∑ x', (K x x').toReal * (Q₁ x' - Q₂ x')|
          ≤ ∑ x', |(K x x').toReal * (Q₁ x' - Q₂ x')| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x', (K x x').toReal * M := by
          refine Finset.sum_le_sum fun x' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hM x') ENNReal.toReal_nonneg
      _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hM_zero : M ≤ 0 := by nlinarith
  ext x
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hM x).trans hM_zero))

private theorem ce_Qhat_zero :
    truncatedLocalRewardQValue ceMDP cePolicy 0 0 ceReward (fun _ ↦ 0) (fun _ ↦ 0)
      (projState (kHopNeighbors ceMDP.graph 0 0) (fun _ ↦ 0))
      (projAction (kHopNeighbors ceMDP.graph 0 0) (fun _ ↦ 0)) = 1 / 8 := by
  let Qclosed : ceX → ℝ := fun sa ↦
    (if sa.1 0 = 1 then (1 : ℝ) else 0) + (if sa.1 1 = 0 then (1 / 8 : ℝ) else 3 / 8)
  have hQclosed : ∀ sa : ceX, Qclosed sa = ceReward (sa.1 0, sa.2 0) +
      ceMDP.discount * ∑ sa' : ceX,
        (mdpStateActionKernel ceMDP cePolicy sa sa').toReal * Qclosed sa' := by
    intro sa
    have hdisc : ceMDP.discount = 1 / 2 := rfl
    rw [hdisc, Fintype.sum_prod_type, ← ceFin2Equiv.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [toReal_ceKernel_apply]
    simp only [Fin.sum_univ_two, ceFin2Equiv_symm_zero, Qclosed]
    have hsum_c : ∀ c : ℝ, (∑ _a' : GlobalAction ceSA, c) = 4 * c := fun c ↦ by
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card (GlobalAction ceSA) = 4 by
        rw [Fintype.card_congr ceFin2Equiv]; simp, nsmul_eq_mul]
      norm_num
    simp only [hsum_c, ceFin2Equiv_symm_one]
    rcases ce_fin2_cases (sa.1 0) with h0 | h0 <;>
      rcases ce_fin2_cases (sa.1 1) with h1 | h1 <;>
      simp [ceReward, h0, h1] <;> norm_num
  have hQeq := eq_of_bellman_fixed_point ceMDP.discount_nonneg ceMDP.discount_lt_one
    (localRewardQValue_bellman_eq_mdpStateActionKernel ceMDP cePolicy 0 ceReward) hQclosed
  have hzero : localRewardQValue ceMDP cePolicy 0 ceReward (fun _ ↦ 0) (fun _ ↦ 0) = 1 / 8 := by
    have h := congrFun hQeq ((fun _ ↦ 0), (fun _ ↦ 0))
    simpa [Qclosed] using h
  rw [truncatedLocalRewardQValue_def, spliceState_projState, spliceAction_projAction]
  exact hzero

private def ceProjNu : PMF ceY := ceInitSA.map (localStateActionProj ceMDP 0 0)

private def ceProjDist : PMF ceY :=
  PMF.ofFintype (fun y : ceY ↦
    ENNReal.ofReal (if y.1 ⟨0, ce_zero_mem⟩ = 0 then (3 / 8 : ℝ) else 1 / 8)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by split_ifs <;> norm_num,
      ← ceYEquiv.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ceYEquiv, Equiv.coe_fn_symm_mk]
    norm_num

private theorem toReal_ceProjDist (y : ceY) :
    (ceProjDist y).toReal = if y.1 ⟨0, ce_zero_mem⟩ = 0 then (3 / 8 : ℝ) else 1 / 8 := by
  change (ENNReal.ofReal (if y.1 ⟨0, ce_zero_mem⟩ = 0 then (3 / 8 : ℝ) else 1 / 8)).toReal = _
  rw [ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

private def ceProjKernel : ceY → PMF ceY := fun _ ↦ ceProjDist

private def ceFlipS1 (sa : ceX) : ceX :=
  (fun k ↦ if k = 1 then 1 - sa.1 1 else sa.1 k, sa.2)

private theorem ceFlipS1_invol (sa : ceX) : ceFlipS1 (ceFlipS1 sa) = sa := by
  refine Prod.ext (funext fun k ↦ ?_) rfl
  fin_cases k
  · rfl
  · simp only [ceFlipS1, ↓reduceIte]
    rcases ce_fin2_cases (sa.1 1) with h | h <;> simp [h]

private theorem ceLocalProj_ceFlipS1 (sa : ceX) :
    localStateActionProj ceMDP 0 0 (ceFlipS1 sa) = localStateActionProj ceMDP 0 0 sa := by
  refine Prod.ext (funext fun k ↦ ?_) rfl
  have hk : k.1 = 0 := by simpa using k.2
  simp [ceFlipS1, hk]

private theorem ceKernel_ceFlipS1_right (sa sa' : ceX) :
    mdpStateActionKernel ceMDP cePolicy sa (ceFlipS1 sa') =
      mdpStateActionKernel ceMDP cePolicy sa sa' := by
  simp only [ceKernel_apply, ceFlipS1]
  rfl

private theorem ceInitSA_ceFlipS1 (sa : ceX) : ceInitSA (ceFlipS1 sa) = ceInitSA sa := by
  rw [ceInitSA_apply, ceInitSA_apply]

private theorem ceProj_fiber_pair_sum (sa : ceX) (y : ceY) :
    (∑ sa' ∈ Finset.univ.filter (fun sa' : ceX ↦ localStateActionProj ceMDP 0 0 sa' = y),
        mdpStateActionKernel ceMDP cePolicy sa sa') +
      (∑ sa' ∈ Finset.univ.filter (fun sa' : ceX ↦ localStateActionProj ceMDP 0 0 sa' = y),
        mdpStateActionKernel ceMDP cePolicy (ceFlipS1 sa) sa') =
      2 * ceProjDist y := by
  let witness : Fin 2 × Fin 2 → ceX := fun uv ↦
    (fun k ↦ if k = 0 then y.1 ⟨0, ce_zero_mem⟩ else uv.1,
     fun k ↦ if k = 0 then y.2 ⟨0, ce_zero_mem⟩ else uv.2)
  have hfib : Finset.univ.filter (fun sa' : ceX ↦ localStateActionProj ceMDP 0 0 sa' = y) =
      Finset.univ.image witness := by
    ext sa'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, witness]
    constructor
    · intro h
      refine ⟨(sa'.1 1, sa'.2 1), Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)⟩
      · fin_cases k
        · have h0 := congrFun (congrArg Prod.fst h) ⟨0, ce_zero_mem⟩
          simp only [localStateActionProj_apply, projState_apply] at h0
          simpa using h0.symm
        · simp
      · fin_cases k
        · have h0 := congrFun (congrArg Prod.snd h) ⟨0, ce_zero_mem⟩
          simp only [localStateActionProj_apply, projAction_apply] at h0
          simpa using h0.symm
        · simp
    · rintro ⟨uv, rfl⟩
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · have hk : k.1 = 0 := by simpa using k.2
        simp only [localStateActionProj_apply, projState_apply, hk, ↓reduceIte]
        exact congrArg y.1 (Subtype.ext hk.symm)
      · have hk : k.1 = 0 := by simpa using k.2
        simp only [localStateActionProj_apply, projAction_apply, hk, ↓reduceIte]
        exact congrArg y.2 (Subtype.ext hk.symm)
  have hwit_inj : Function.Injective witness := by
    intro u v huv
    have h1 := congrFun (congrArg Prod.fst huv) 1
    have h2 := congrFun (congrArg Prod.snd huv) 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [witness, h10, ↓reduceIte] at h1 h2
    exact Prod.ext h1 h2
  rw [hfib, Finset.sum_image (fun u _ v _ h ↦ hwit_inj h),
    Finset.sum_image (fun u _ v _ h ↦ hwit_inj h)]
  have h416 : (4 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [show (16 : ℝ≥0∞) = 4 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h48 : (4 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hval : ∀ x : ceX,
      (∑ uv : Fin 2 × Fin 2, mdpStateActionKernel ceMDP cePolicy x (witness uv)) =
        if x.1 1 = 1 then (4 : ℝ≥0∞)⁻¹
        else if y.1 ⟨0, ce_zero_mem⟩ = 0 then (2 : ℝ≥0∞)⁻¹ else 0 := fun x ↦ by
    simp only [ceKernel_apply, witness, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> simp [h416, h48]
  rw [hval sa, hval (ceFlipS1 sa)]
  have hflip1 : (ceFlipS1 sa).1 1 = 1 - sa.1 1 := rfl
  rw [hflip1]
  change (if sa.1 1 = 1 then (4 : ℝ≥0∞)⁻¹
      else if y.1 ⟨0, ce_zero_mem⟩ = 0 then (2 : ℝ≥0∞)⁻¹ else 0) +
    (if 1 - sa.1 1 = 1 then (4 : ℝ≥0∞)⁻¹
      else if y.1 ⟨0, ce_zero_mem⟩ = 0 then (2 : ℝ≥0∞)⁻¹ else 0) =
    2 * ENNReal.ofReal (if y.1 ⟨0, ce_zero_mem⟩ = 0 then (3 / 8 : ℝ) else 1 / 8)
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hsum24 : (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 2 * ENNReal.ofReal (3 / 8 : ℝ) := by
    rw [h2, h4, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have h14 : (4 : ℝ≥0∞)⁻¹ = 2 * ENNReal.ofReal (1 / 8 : ℝ) := by
    rw [h4, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 - 0 : Fin 2) = 1 := by decide
  have h11 : (1 - 1 : Fin 2) ≠ 1 := by decide
  rcases ce_fin2_cases (sa.1 1) with hs1 | hs1 <;>
    by_cases hy0 : y.1 ⟨0, ce_zero_mem⟩ = 0 <;>
    simp only [hs1, hy0, h01, h10, h11, ↓reduceIte, zero_add, add_zero]
  · exact hsum24
  · exact h14
  · rw [add_comm]; exact hsum24
  · exact h14

private theorem ce_map_law_eq :
    (TauCeti.Probability.markovChainLaw ceInitSA.toMeasure
        (Kernel.ofPMF (mdpStateActionKernel ceMDP cePolicy))).map
      (fun ω k ↦ localStateActionProj ceMDP 0 0 (ω k)) =
      TauCeti.Probability.markovChainLaw ceProjNu.toMeasure (Kernel.ofPMF ceProjKernel) := by
  classical
  let P : Measure (ℕ → ceX) :=
    TauCeti.Probability.markovChainLaw ceInitSA.toMeasure
      (Kernel.ofPMF (mdpStateActionKernel ceMDP cePolicy))
  let φ : ceX → ceY := localStateActionProj ceMDP 0 0
  let Φ : (ℕ → ceX) → (ℕ → ceY) := fun ω k ↦ φ (ω k)
  have hφ_meas : Measurable φ := fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun k ↦ hφ_meas.comp (measurable_pi_apply k)
  refine Measure.eq_markovChainLaw (μ := P.map Φ) (ν := ceProjNu.toMeasure)
    (κ := Kernel.ofPMF ceProjKernel) ?_ ?_
  · have hcomp : (fun y : ℕ → ceY ↦ y 0) ∘ Φ = φ ∘ (fun ω : ℕ → ceX ↦ ω 0) := rfl
    rw [Measure.map_map (measurable_pi_apply 0) hΦ_meas, hcomp,
      ← Measure.map_map hφ_meas (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero, PMF.toMeasure_map _ _ hφ_meas]
    rfl
  · intro m
    refine Measure.ext_of_singleton fun ⟨w, y_next⟩ ↦ ?_
    let μ_pre : Measure (Fin (m + 1) → ceY) :=
      (P.map Φ).map fun y (i : Fin (m + 1)) ↦ y i.1
    have hpre_meas : Measurable fun y : ℕ → ceY ↦ (fun i : Fin (m + 1) ↦ y i.1) := by fun_prop
    have hpair_meas : Measurable fun y : ℕ → ceY ↦
        ((fun i : Fin (m + 1) ↦ y i.1), y (m + 1)) := by fun_prop
    have h_rhs :
        (μ_pre ⊗ₘ (Kernel.ofPMF ceProjKernel).comap
          (fun w' : Fin (m + 1) → ceY ↦ w' (Fin.last m))
          (measurable_pi_apply (Fin.last m))) {(w, y_next)} =
          μ_pre {w} * ceProjDist y_next := by
      rw [Measure.compProd_apply (measurableSet_singleton (w, y_next))]
      have hsec : ∀ v : Fin (m + 1) → ceY,
          ((Kernel.ofPMF ceProjKernel).comap
            (fun w' : Fin (m + 1) → ceY ↦ w' (Fin.last m))
            (measurable_pi_apply (Fin.last m))) v
            (Prod.mk v ⁻¹' {(w, y_next)}) =
            ({w} : Set (Fin (m + 1) → ceY)).indicator (fun _ ↦ ceProjDist y_next) v := by
        intro v
        by_cases hv : v = w
        · subst hv
          have hfib : Prod.mk v ⁻¹' {(v, y_next)} = {y_next} := by ext c; simp
          rw [hfib, Kernel.comap_apply, Kernel.ofPMF_apply_singleton]
          simp [ceProjKernel]
        · have hfib : Prod.mk v ⁻¹' {(w, y_next)} = ∅ := by ext c; simp [hv]
          rw [hfib]
          simp [hv]
      rw [lintegral_congr hsec, lintegral_indicator (measurableSet_singleton w), setLIntegral_const,
        mul_comm]
    let F_u : Finset (Fin (m + 1) → ceX) :=
      Finset.univ.filter (fun u : Fin (m + 1) → ceX ↦ (fun i ↦ φ (u i)) = w)
    let F_x : Finset ceX := Finset.univ.filter (fun x : ceX ↦ φ x = y_next)
    have h_pre_sum : μ_pre {w} =
        ∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} := by
      have hcomp_pre : (fun y : ℕ → ceY ↦ fun i : Fin (m + 1) ↦ y i.1) ∘ Φ =
          (fun u : Fin (m + 1) → ceX ↦ fun i ↦ φ (u i)) ∘
            (fun ω : ℕ → ceX ↦ fun i : Fin (m + 1) ↦ ω i.1) := rfl
      have hmap_u : Measurable fun u : Fin (m + 1) → ceX ↦ fun i ↦ φ (u i) := by fun_prop
      have hpre_u : Measurable fun ω : ℕ → ceX ↦ fun i : Fin (m + 1) ↦ ω i.1 := by fun_prop
      rw [show μ_pre = ((P.map Φ).map fun y i ↦ y i.1) from rfl,
        Measure.map_map hpre_meas hΦ_meas, hcomp_pre, ← Measure.map_map hmap_u hpre_u,
        Measure.map_apply hmap_u (measurableSet_singleton w)]
      have hset : (fun u : Fin (m + 1) → ceX ↦ fun i ↦ φ (u i)) ⁻¹' {w} = ↑F_u := by
        ext u; simp [F_u]
      rw [hset, ← MeasureTheory.sum_measure_singleton]
    have h_lhs_sum :
        ((P.map Φ).map fun y ↦ ((fun i : Fin (m + 1) ↦ y i.1), y (m + 1))) {(w, y_next)} =
          ∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} *
            ∑ x_next ∈ F_x, mdpStateActionKernel ceMDP cePolicy (u (Fin.last m)) x_next := by
      have hcomp_pair : (fun y : ℕ → ceY ↦ ((fun i : Fin (m + 1) ↦ y i.1), y (m + 1))) ∘ Φ =
          (fun ux : Fin (m + 2) → ceX ↦ ((fun i : Fin (m + 1) ↦ φ (ux i.castSucc)),
            φ (ux (Fin.last (m + 1))))) ∘
            (fun ω : ℕ → ceX ↦ fun i : Fin (m + 2) ↦ ω i.1) := rfl
      have hf1 : Measurable fun ux : Fin (m + 2) → ceX ↦
          ((fun i : Fin (m + 1) ↦ φ (ux i.castSucc)), φ (ux (Fin.last (m + 1)))) := by fun_prop
      have hf2 : Measurable fun ω : ℕ → ceX ↦ fun i : Fin (m + 2) ↦ ω i.1 := by fun_prop
      rw [Measure.map_map hpair_meas hΦ_meas, hcomp_pair, ← Measure.map_map hf1 hf2,
        Measure.map_apply hf1 (measurableSet_singleton (w, y_next))]
      have hset : (fun ux : Fin (m + 2) → ceX ↦
            ((fun i : Fin (m + 1) ↦ φ (ux i.castSucc)), φ (ux (Fin.last (m + 1))))) ⁻¹'
            {(w, y_next)} =
          ↑((F_u ×ˢ F_x).image fun p ↦ Fin.snoc (α := fun _ ↦ ceX) p.1 p.2) := by
        ext ux
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Finset.mem_coe,
          Finset.mem_image, Finset.mem_product, F_u, F_x, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hw, hx⟩
          refine ⟨(Fin.init ux, ux (Fin.last (m + 1))), ⟨hw, hx⟩, ?_⟩
          exact Fin.snoc_init_self ux
        · rintro ⟨⟨u, x⟩, ⟨hw, hx⟩, rfl⟩
          exact ⟨by simp [hw], by simp [hx]⟩
      have hsnoc_inj : ∀ p ∈ F_u ×ˢ F_x, ∀ q ∈ F_u ×ˢ F_x,
          Fin.snoc (α := fun _ ↦ ceX) p.1 p.2 =
            Fin.snoc (α := fun _ ↦ ceX) q.1 q.2 → p = q := by
        intro ⟨u₁, x₁⟩ _ ⟨u₂, x₂⟩ _ h
        have h1 : u₁ = u₂ := funext fun i ↦ by simpa using congrFun h i.castSucc
        have h2 : x₁ = x₂ := by simpa using congrFun h (Fin.last (m + 1))
        exact Prod.ext h1 h2
      rw [hset, ← MeasureTheory.sum_measure_singleton,
        Finset.sum_image (fun p hp q hq h ↦ hsnoc_inj p hp q hq h), Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_next _ ↦ ?_
      rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
        TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
        Fin.prod_univ_castSucc, mul_assoc]
      have h0 : Fin.snoc (α := fun _ ↦ ceX) u x_next 0 = u 0 := by simp
      rw [h0]
      congr 1
      have hprod : (∏ i : Fin m, (Kernel.ofPMF (mdpStateActionKernel ceMDP cePolicy))
            (Fin.snoc (α := fun _ ↦ ceX) u x_next i.castSucc.castSucc)
            {Fin.snoc (α := fun _ ↦ ceX) u x_next i.castSucc.succ}) =
          ∏ i : Fin m, (Kernel.ofPMF (mdpStateActionKernel ceMDP cePolicy))
            (u i.castSucc) {u i.succ} := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have ha : Fin.snoc (α := fun _ ↦ ceX) u x_next i.castSucc.castSucc = u i.castSucc := by
          simp
        have hb : Fin.snoc (α := fun _ ↦ ceX) u x_next i.castSucc.succ = u i.succ := by
          rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        rw [ha, hb]
      have hlast1 :
          Fin.snoc (α := fun _ ↦ ceX) u x_next (Fin.last m).castSucc = u (Fin.last m) := by
        simp
      have hlast2 : Fin.snoc (α := fun _ ↦ ceX) u x_next (Fin.last m).succ = x_next := by
        simp [Fin.succ_last]
      rw [hprod, hlast1, hlast2, Kernel.ofPMF_apply_singleton]
    rw [h_lhs_sum, h_rhs, h_pre_sum]
    let flipLast : (Fin (m + 1) → ceX) → (Fin (m + 1) → ceX) := fun u i ↦
      if i = Fin.last m then ceFlipS1 (u (Fin.last m)) else u i
    have hflip_invol : ∀ u, flipLast (flipLast u) = u := fun u ↦ by
      refine funext fun i ↦ ?_
      by_cases hi : i = Fin.last m
      · subst hi; simp [flipLast, ceFlipS1_invol]
      · simp [flipLast, hi]
    have hflip_mem : ∀ u ∈ F_u, flipLast u ∈ F_u := fun u hu ↦ by
      simp only [F_u, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine funext fun i ↦ ?_
      by_cases hi : i = Fin.last m
      · subst hi
        simp only [flipLast, ↓reduceIte]
        dsimp only [φ]
        rw [ceLocalProj_ceFlipS1]
        exact congrFun hu (Fin.last m)
      · simp only [flipLast, hi, ↓reduceIte]
        exact congrFun hu i
    have hflip_law : ∀ u : Fin (m + 1) → ceX,
        (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {flipLast u} =
          (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} := fun u ↦ by
      rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
        TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
      by_cases hm : m = 0
      · subst hm
        have hfl : flipLast u 0 = ceFlipS1 (u 0) := by simp [flipLast]
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hfl]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ceInitSA_ceFlipS1]
      · have h0ne : (0 : Fin (m + 1)) ≠ Fin.last m := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          exact hm hv.symm
        have hinit : ceInitSA.toMeasure {flipLast u 0} = ceInitSA.toMeasure {u 0} := by
          simp [flipLast, h0ne]
        rw [hinit]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcast : i.castSucc ≠ Fin.last m := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        have h1 : flipLast u i.castSucc = u i.castSucc := by simp [flipLast, hcast]
        rw [h1, Kernel.ofPMF_apply_singleton, Kernel.ofPMF_apply_singleton]
        by_cases hsuc : i.succ = Fin.last m
        · have h2 : flipLast u i.succ = ceFlipS1 (u (Fin.last m)) := by simp [flipLast, hsuc]
          rw [h2, hsuc, ceKernel_ceFlipS1_right]
        · have h2 : flipLast u i.succ = u i.succ := by simp [flipLast, hsuc]
          rw [h2]
    let g : (Fin (m + 1) → ceX) → ℝ≥0∞ := fun u ↦
      ∑ x_next ∈ F_x, mdpStateActionKernel ceMDP cePolicy (u (Fin.last m)) x_next
    have h2 : (2 : ℝ≥0∞) * ∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} * g u =
        (2 : ℝ≥0∞) * ((∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u}) *
          ceProjDist y_next) := by
      have hswap : ∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} * g u =
          ∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} * g (flipLast u) := by
        refine Finset.sum_bij (fun u _ ↦ flipLast u) hflip_mem
          (fun u₁ _ u₂ _ h ↦ by simpa [hflip_invol] using congrArg flipLast h)
          (fun u hu ↦ ⟨flipLast u, hflip_mem u hu, hflip_invol u⟩)
          (fun u _ ↦ by rw [hflip_law, hflip_invol])
      calc
        (2 : ℝ≥0∞) * ∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} * g u
            = (∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} * g u) +
                (∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} * g u) := two_mul _
        _ = (∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} * g u) +
              (∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} *
                g (flipLast u)) := by nth_rw 2 [hswap]
        _ = ∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} *
              (g u + g (flipLast u)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ by rw [mul_add]
        _ = ∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u} * (2 * ceProjDist y_next) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hfl : (flipLast u) (Fin.last m) = ceFlipS1 (u (Fin.last m)) := by
              simp [flipLast]
            have hpair : g u + g (flipLast u) = 2 * ceProjDist y_next := by
              dsimp [g]
              rw [hfl]
              exact ceProj_fiber_pair_sum (u (Fin.last m)) y_next
            rw [hpair]
        _ = (2 : ℝ≥0∞) * ((∑ u ∈ F_u, (P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) {u}) *
              ceProjDist y_next) := by
            rw [← Finset.sum_mul, mul_left_comm]
    rw [mul_comm (2 : ℝ≥0∞) _, mul_comm (2 : ℝ≥0∞) _] at h2
    exact (ENNReal.mul_left_inj (by norm_num) (by norm_num)).mp h2

private def ceRewardY (y : ceY) : ℝ :=
  ceReward (y.1 ⟨0, ce_zero_mem⟩, y.2 ⟨0, ce_zero_mem⟩)

private def ceQProjStar (y : ceY) : ℝ := ceRewardY y + 1 / 4

private theorem ceQProjStar_bellman (y : ceY) :
    ceQProjStar y = ceRewardY y + (1 / 2 : ℝ) * ∑ y' : ceY,
      (ceProjKernel y y').toReal * ceQProjStar y' := by
  conv_lhs => rw [ceQProjStar]
  congr 1
  rw [← ceYEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ceProjKernel, toReal_ceProjDist, ceQProjStar, ceRewardY, ceReward,
    ceYEquiv, Equiv.coe_fn_symm_mk]
  norm_num

private theorem ceProjKernel_exploration (y₀ y' : ceY) :
    (1 / 8 : ℝ) ≤ ∑ x' : ceY,
      if id x' = y' then (markovPow ceProjKernel 1 y₀ x').toReal else 0 := by
  simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, toReal_markovPow_succ,
    markovPow_zero, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ceProjKernel,
    toReal_ceProjDist]
  split_ifs <;> norm_num

private theorem ce_tdIterates_proj_eq (η : ℕ → ℝ) (ω : ℕ → ceX) (k : ℕ) :
    tdEvalSubroutine ceMDP 0 0 ceReward η ω k =
      tdIterates id ceRewardY (1 / 2) η 0 (fun m ↦ localStateActionProj ceMDP 0 0 (ω m)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tdEvalSubroutine_succ, tdIterates_succ, ih]
    ext y
    simp only [tdStep_apply, id_eq]
    have hr : ceReward ((ω k).1 0, (ω k).2 0) =
        ceRewardY (localStateActionProj ceMDP 0 0 (ω k)) := by
      simp only [ceRewardY, localStateActionProj_apply, projState_apply, projAction_apply]
    have hd : ceMDP.discount = 1 / 2 := rfl
    rw [hr, hd]

private theorem ce_card_Y_log_eq :
    ((kHopNeighbors ceMDP.graph 0 0).card : ℝ) *
        Real.log ((Fintype.card (ceSA 0) : ℝ) * Fintype.card (ceSA 0)) =
      Real.log (Fintype.card ceY) := by
  rw [ce_card_Y, kHopNeighbors_zero, Finset.card_singleton]
  norm_num

/-- **Erratum counterexample for Proposition F.4** (`app/appendix3.tex:97–115`):
there exists a 2-agent binary CMDP with
$\kappa = 0$ and a factorized $0$-hop policy satisfying the geometric exploration condition
Eq. (46) with $k_0 = 2$ and $\sigma = 1 / 8$ for both agents, where
$\widehat{Q}_0^\pi(0, 0) = 1 / 8 \ne 1 / 4 = Q_{\mathrm{proj}}^\star(0, 0)$, so the paper's
$\varepsilon_{\mathrm{osc}} = 0$ bound in Eq. (47) fails for some $K \ge 1$
with $\delta = 1 / 4$. -/
theorem prop_subroutine_complexity_erratum_counterexample :
    ∃ (S A : Fin 2 → Type)
      (_ : ∀ i, Fintype (S i)) (_ : ∀ i, Nontrivial (S i)) (_ : ∀ i, DecidableEq (S i))
      (_ : ∀ i, Fintype (A i)) (_ : ∀ i, Nontrivial (A i)) (_ : ∀ i, DecidableEq (A i))
      (_ : MeasurableSpace (GlobalState S × GlobalAction A))
      (_ : DiscreteMeasurableSpace (GlobalState S × GlobalAction A))
      (mdp : MultiAgentCMDP 2 S A) (π : FactorizedPolicy S A)
      (r : S 0 × A 0 → ℝ) (sBar : GlobalState S) (aBar : GlobalAction A)
      (k₀ : ℕ) (σ M_r h k₁ δ : ℝ) (K : ℕ),
      0 < mdp.discount ∧ IsKHopPolicy mdp 0 π ∧
      0 < k₀ ∧ 0 < σ ∧ σ < 1 ∧ 0 < M_r ∧ (∀ p, |r p| ≤ M_r) ∧
      1 / σ * max 2 (1 / (1 - Real.sqrt mdp.discount)) ≤ h ∧
      max (max (2 * h) (4 * σ * h)) (k₀ : ℝ) ≤ k₁ ∧
      1 ≤ K ∧ 0 < δ ∧ δ < 1 ∧
      (∀ (i : Fin 2) (sa : GlobalState S × GlobalAction A)
        (p' : SubState S (kHopNeighbors mdp.graph 0 i) ×
          SubAction A (kHopNeighbors mdp.graph 0 i)),
        σ ≤ ∑ sa' : GlobalState S × GlobalAction A,
          if localStateActionProj mdp 0 i sa' = p' then
            (markovPow (mdpStateActionKernel mdp π) k₀ sa sa').toReal
          else 0) ∧
      truncatedLocalRewardQValue mdp π 0 0 r sBar aBar
        (projState (kHopNeighbors mdp.graph 0 0) sBar)
        (projAction (kHopNeighbors mdp.graph 0 0) aBar) = 1 / 8 ∧
      ((kHopNeighbors mdp.graph 0 0).card : ℝ) *
          Real.log ((Fintype.card (S 0) : ℝ) * Fintype.card (A 0)) =
        Real.log (Fintype.card
          (SubState S (kHopNeighbors mdp.graph 0 0) ×
            SubAction A (kHopNeighbors mdp.graph 0 0))) ∧
      let P : Measure (ℕ → GlobalState S × GlobalAction A) :=
        TauCeti.Probability.markovChainLaw
          (mdp.initDist.bind fun s ↦ (globalPolicy π s).map fun a ↦ (s, a)).toMeasure
          (Kernel.ofPMF (mdpStateActionKernel mdp π))
      let εBar : ℝ := 4 * M_r / (1 - mdp.discount) + 2 * M_r
      let C₀ : ℝ := 6 * εBar / (1 - Real.sqrt mdp.discount) *
        Real.sqrt (h * k₀ / σ *
          (Real.log (2 * k₀ * (K : ℝ) ^ 2 / δ) +
            ((kHopNeighbors mdp.graph 0 0).card : ℝ) *
              Real.log ((Fintype.card (S 0) : ℝ) * Fintype.card (A 0))))
      let C'₀ : ℝ := 2 / (1 - Real.sqrt mdp.discount) *
        max (16 * εBar * h * k₀ / σ) (2 * M_r / (1 - mdp.discount) * (k₀ + k₁))
      ¬ (1 - δ ≤ P.real {ω : ℕ → GlobalState S × GlobalAction A | ∀ p,
          |tdEvalSubroutine mdp 0 0 r (fun k ↦ h / ((k : ℝ) + k₁)) ω K p -
            truncatedLocalRewardQValue mdp π 0 0 r sBar aBar p.1 p.2| ≤
            C₀ / Real.sqrt ((K : ℝ) + k₁) + C'₀ / ((K : ℝ) + k₁)}) := by
  let m : ℕ := 20000000
  let K : ℕ := m ^ 4
  have hK1 : 1 ≤ K := Nat.one_le_pow 4 m (by norm_num)
  have hsqrt2_lt : Real.sqrt (1 / 2 : ℝ) < 3 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1s_pos : 0 < 1 - Real.sqrt (1 / 2 : ℝ) := by linarith
  have h1s_gt : (1 / 4 : ℝ) < 1 - Real.sqrt (1 / 2 : ℝ) := by linarith
  have hinv_le : 1 / (1 - Real.sqrt (1 / 2 : ℝ)) ≤ 4 := by
    rw [div_le_iff₀ h1s_pos]; linarith
  refine ⟨ceSA, ceSA, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ceMDP, cePolicy, ceReward, (fun _ ↦ 0), (fun _ ↦ 0),
    2, 1 / 8, 1, 32, 64, 1 / 4, K,
    by norm_num [ceMDP], cePolicy_isKHop,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, hK1, by norm_num, by norm_num,
    ce_exploration, ce_Qhat_zero, ce_card_Y_log_eq, ?_⟩
  · intro p; dsimp [ceReward]; split_ifs <;> norm_num
  · have hdisc : ceMDP.discount = 1 / 2 := rfl
    rw [hdisc]
    have hmax : max (2 : ℝ) (1 / (1 - Real.sqrt (1 / 2 : ℝ))) ≤ 4 := max_le (by norm_num) hinv_le
    linarith
  · norm_num
  · intro P εBar C₀ C'₀ hpaper
    let P_Y : Measure (ℕ → ceY) :=
      TauCeti.Probability.markovChainLaw ceProjNu.toMeasure (Kernel.ofPMF ceProjKernel)
    let εBar_proj : ℝ := 4 * (1 : ℝ) / (1 - (1 / 2 : ℝ)) + 2 * 1
    let C_proj : ℝ := 6 * εBar_proj / (1 - Real.sqrt (1 / 2 : ℝ)) *
      Real.sqrt ((32 : ℝ) * (1 : ℕ) / (1 / 8) *
        (Real.log (2 * (1 : ℕ) * (K : ℝ) ^ 2 / (1 / 4)) + Real.log (Fintype.card ceY)))
    let C'_proj : ℝ := 2 / (1 - Real.sqrt (1 / 2 : ℝ)) *
      max (16 * εBar_proj * 32 * (1 : ℕ) / (1 / 8))
        (2 * 1 / (1 - (1 / 2 : ℝ)) * ((1 : ℕ) + 64))
    let B_proj : ℝ := C_proj / Real.sqrt ((K : ℝ) + 64) + C'_proj / ((K : ℝ) + 64)
    let B_paper : ℝ := C₀ / Real.sqrt ((K : ℝ) + 64) + C'₀ / ((K : ℝ) + 64)
    have hproj_bound := tabular_td_error_bound
      (P := P_Y) (ℱ := Filtration.piLE) (Z := fun n ψ ↦ ψ n) ceProjKernel
      (fun k ↦ Filtration.adapted_piLE (X := fun _ : ℕ ↦ ceY) k)
      (condExp_eval_succ_markovChainLaw_ofPMF ceProjNu.toMeasure ceProjKernel)
      id ceRewardY (γ := 1 / 2) (M_r := 1) (by norm_num) (by norm_num) zero_le_one
      (fun y ↦ by dsimp [ceRewardY, ceReward]; split_ifs <;> norm_num)
      ceQProjStar_bellman
      (Qhat := ceQProjStar)
      (fun y ↦ by dsimp [ceQProjStar, ceRewardY, ceReward]; split_ifs <;> norm_num)
      (ε_osc := 0) le_rfl (fun y ↦ by simp)
      (k₀ := 1) (σ := 1 / 8) Nat.one_pos (by norm_num) ceProjKernel_exploration
      (h := 32) (k₁ := 64) (by
        have hmax : max (2 : ℝ) (1 / (1 - Real.sqrt (1 / 2 : ℝ))) ≤ 4 :=
          max_le (by norm_num) hinv_le
        linarith)
      (by norm_num) (T := K) hK1 (δ := 1 / 4) (by norm_num) (by norm_num)
    simp only [mul_zero, add_zero] at hproj_bound
    let S_Y : Set (ℕ → ceY) := {ψ | ∀ p : ceY,
      |tdIterates id ceRewardY (1 / 2) (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) 0 ψ K p -
        ceQProjStar p| ≤ B_proj}
    have hS_Y_meas : MeasurableSet S_Y := by
      have hS_eq : S_Y = ⋂ p : ceY, {ψ |
          |tdIterates id ceRewardY (1 / 2) (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) 0 ψ K p -
            ceQProjStar p| ≤ B_proj} := by
        ext ψ; simp [S_Y]
      rw [hS_eq]
      refine MeasurableSet.iInter fun p ↦ ?_
      have htd : Measurable fun ψ : ℕ → ceY ↦
          tdIterates id ceRewardY (1 / 2) (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) 0 ψ K p :=
        (measurable_tdIterates (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ceY))
          id ceRewardY (1 / 2) _ 0 K p).mono (Filtration.le _ K) le_rfl
      have hsub : Measurable fun ψ : ℕ → ceY ↦
          tdIterates id ceRewardY (1 / 2) (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) 0 ψ K p -
            ceQProjStar p := htd.sub measurable_const
      exact (continuous_abs.measurable.comp hsub) measurableSet_Iic
    let Φ : (ℕ → ceX) → (ℕ → ceY) := fun ω k ↦ localStateActionProj ceMDP 0 0 (ω k)
    have hφ_meas : Measurable (localStateActionProj ceMDP 0 0) :=
      fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
    have hΦ_meas : Measurable Φ :=
      measurable_pi_iff.mpr fun k ↦ hφ_meas.comp (measurable_pi_apply k)
    have hP_eq : P.map Φ = P_Y := ce_map_law_eq
    let E₁ : Set (ℕ → ceX) := {ω | ∀ p : ceY,
      |tdEvalSubroutine ceMDP 0 0 ceReward (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) ω K p -
        ceQProjStar p| ≤ B_proj}
    have hpre_E₁ : Φ ⁻¹' S_Y = E₁ := by
      ext ω
      simp only [Set.mem_preimage, S_Y, E₁, Set.mem_ofPred_eq, Φ]
      refine forall_congr' fun p ↦ ?_
      rw [ce_tdIterates_proj_eq]
    have hE₁_prob : 1 - (1 / 4 : ℝ) ≤ P.real E₁ := by
      rw [← hpre_E₁, MeasureTheory.measureReal_def, ← Measure.map_apply hΦ_meas hS_Y_meas,
        hP_eq, ← MeasureTheory.measureReal_def]
      exact hproj_bound
    let E₂ : Set (ℕ → ceX) := {ω | ∀ p : ceY,
      |tdEvalSubroutine ceMDP 0 0 ceReward (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) ω K p -
        truncatedLocalRewardQValue ceMDP cePolicy 0 0 ceReward (fun _ ↦ 0) (fun _ ↦ 0)
          p.1 p.2| ≤ B_paper}
    have hE₂_meas : MeasurableSet E₂ := by
      have hE_eq : E₂ = ⋂ p : ceY, {ω |
          |tdEvalSubroutine ceMDP 0 0 ceReward (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) ω K p -
            truncatedLocalRewardQValue ceMDP cePolicy 0 0 ceReward (fun _ ↦ 0) (fun _ ↦ 0)
              p.1 p.2| ≤ B_paper} := by
        ext ω; simp [E₂]
      rw [hE_eq]
      refine MeasurableSet.iInter fun p ↦ ?_
      have htd : Measurable fun ω : ℕ → ceX ↦
          tdEvalSubroutine ceMDP 0 0 ceReward (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) ω K p := by
        simpa only [tdEvalSubroutine_def] using
          (measurable_tdIterates (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ceX))
            (localStateActionProj ceMDP 0 0) (fun sa ↦ ceReward (sa.1 0, sa.2 0))
            ceMDP.discount _ 0 K p).mono (Filtration.le _ K) le_rfl
      have hsub : Measurable fun ω : ℕ → ceX ↦
          tdEvalSubroutine ceMDP 0 0 ceReward (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) ω K p -
            truncatedLocalRewardQValue ceMDP cePolicy 0 0 ceReward (fun _ ↦ 0) (fun _ ↦ 0)
              p.1 p.2 := htd.sub measurable_const
      exact (continuous_abs.measurable.comp hsub) measurableSet_Iic
    have hE₂_prob : 1 - (1 / 4 : ℝ) ≤ P.real E₂ := hpaper
    have hinter_pos : 0 < P.real (E₁ ∩ E₂) := by
      have hunion_le : P.real (E₁ ∪ E₂) ≤ 1 := MeasureTheory.measureReal_le_one
      have hadd := MeasureTheory.measureReal_union_add_inter (μ := P) (s := E₁) hE₂_meas
      linarith
    have hinter_ne : (E₁ ∩ E₂).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, MeasureTheory.measureReal_empty] at hinter_pos
      exact lt_irrefl (0 : ℝ) hinter_pos
    rcases hinter_ne with ⟨ω, hω₁, hω₂⟩
    have hC_le : C_proj ≤ C₀ := by
      dsimp only [C_proj, C₀, εBar_proj, εBar]
      have hdisc : ceMDP.discount = 1 / 2 := rfl
      rw [ce_card_Y_log_eq, hdisc]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul (by norm_num) ?_ ?_
        (by norm_num))) (div_nonneg (by norm_num) h1s_pos.le)
      · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK1)
        refine add_le_add (Real.log_le_log ?_ ?_) le_rfl
        · push_cast; positivity
        · nlinarith [sq_nonneg (K : ℝ)]
      · have hK1_r : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
        refine add_nonneg (Real.log_nonneg ?_)
          (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
        rw [le_div_iff₀ (by norm_num)]
        nlinarith
    have hC'_le : C'_proj ≤ C'₀ := by
      dsimp only [C'_proj, C'₀, εBar_proj, εBar]
      have hdisc : ceMDP.discount = 1 / 2 := rfl
      rw [hdisc]
      gcongr <;> norm_num
    have hB_proj_le : B_proj ≤ B_paper := by
      dsimp only [B_proj, B_paper]
      gcongr
    have hB_paper_lt : B_paper < 1 / 16 := by
      have hm_r : (m : ℝ) = 20000000 := by norm_num [m]
      have hK_r : (K : ℝ) = (m : ℝ) ^ 4 := by push_cast [K]; rfl
      have hm_pos : (0 : ℝ) < m := by norm_num [m]
      have hm_ge1 : (1 : ℝ) ≤ m := by norm_num [m]
      have hC'0_le : C'₀ ≤ 655360 := by
        dsimp only [C'₀, εBar]
        have hdisc : ceMDP.discount = 1 / 2 := rfl
        have hinv' : (1 - Real.sqrt (1 / 2 : ℝ))⁻¹ ≤ 4 := by rwa [← one_div]
        have hmax_le : max (16 * (4 * 1 / (1 - (1 / 2 : ℝ)) + 2 * 1) * 32 * ↑(2 : ℕ) / (1 / 8))
            (2 * 1 / (1 - (1 / 2 : ℝ)) * (↑(2 : ℕ) + 64)) ≤ 81920 := by norm_num
        rw [hdisc, div_eq_mul_inv]
        calc
          2 * (1 - Real.sqrt (1 / 2 : ℝ))⁻¹ * _ ≤ (2 * 4) * 81920 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv' (by norm_num)) hmax_le
              (by positivity) (by norm_num)
          _ = 655360 := by norm_num
      have hlog_le : Real.log (2 * ↑(2 : ℕ) * (K : ℝ) ^ 2 / (1 / 4)) +
          ((kHopNeighbors ceMDP.graph 0 0).card : ℝ) *
            Real.log ((Fintype.card (ceSA 0) : ℝ) * Fintype.card (ceSA 0)) ≤
          16 * (m : ℝ) := by
        rw [ce_card_Y_log_eq, ce_card_Y]
        have harg : 2 * ↑(2 : ℕ) * (K : ℝ) ^ 2 / (1 / 4) = 16 * (K : ℝ) ^ 2 := by norm_num
        rw [harg, ← Real.log_mul (by positivity) (by norm_num)]
        rw [show 16 * (K : ℝ) ^ 2 * (4 : ℕ) = 64 * (m : ℝ) ^ 8 by rw [hK_r]; ring]
        calc
          Real.log (64 * (m : ℝ) ^ 8) ≤ Real.log ((2 * (m : ℝ)) ^ 8) := by
            refine Real.log_le_log (by positivity) ?_
            rw [show (2 * (m : ℝ)) ^ 8 = 256 * (m : ℝ) ^ 8 by ring]
            nlinarith [pow_pos hm_pos 8]
          _ = 8 * Real.log (2 * (m : ℝ)) := by rw [Real.log_pow]; norm_num
          _ ≤ 8 * (2 * (m : ℝ) - 1) := by
            gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ 16 * (m : ℝ) := by linarith
      have hsqrt_le : Real.sqrt ((32 : ℝ) * ↑(2 : ℕ) / (1 / 8) *
          (Real.log (2 * ↑(2 : ℕ) * (K : ℝ) ^ 2 / (1 / 4)) +
            ((kHopNeighbors ceMDP.graph 0 0).card : ℝ) *
              Real.log ((Fintype.card (ceSA 0) : ℝ) * Fintype.card (ceSA 0)))) ≤
          96 * (m : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [show (32 : ℝ) * ↑(2 : ℕ) / (1 / 8) = 512 by norm_num]
        nlinarith [hm_ge1, mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 512)]
      have hC0_le : C₀ ≤ 23040 * (m : ℝ) := by
        dsimp only [C₀, εBar]
        have hdisc : ceMDP.discount = 1 / 2 := rfl
        rw [hdisc]
        have hcoef : 6 * (4 * 1 / (1 - (1 / 2 : ℝ)) + 2 * 1) / (1 - Real.sqrt (1 / 2 : ℝ)) ≤
            240 := by
          have hinv' : (1 - Real.sqrt (1 / 2 : ℝ))⁻¹ ≤ 4 := by rwa [← one_div]
          rw [show 6 * (4 * 1 / (1 - (1 / 2 : ℝ)) + 2 * 1) = (60 : ℝ) by norm_num, div_eq_mul_inv]
          linarith [mul_le_mul_of_nonneg_left hinv' (by norm_num : (0 : ℝ) ≤ 60)]
        calc
          6 * (4 * 1 / (1 - (1 / 2 : ℝ)) + 2 * 1) / (1 - Real.sqrt (1 / 2 : ℝ)) * Real.sqrt _
              ≤ 240 * (96 * (m : ℝ)) :=
                mul_le_mul hcoef hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
          _ = 23040 * (m : ℝ) := by ring
      have hden_sqrt : (m : ℝ) ^ 2 ≤ Real.sqrt ((K : ℝ) + 64) :=
        calc
          (m : ℝ) ^ 2 = Real.sqrt (((m : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((K : ℝ) + 64) :=
            Real.sqrt_le_sqrt (by rw [hK_r]; nlinarith [pow_pos hm_pos 4])
      have hden_lin : (m : ℝ) ^ 4 ≤ (K : ℝ) + 64 := by rw [hK_r]; linarith
      have hm_le_m4 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
        have hsq : 1 ≤ (m : ℝ) ^ 2 := by nlinarith [hm_ge1]
        nlinarith [hm_ge1, hsq]
      have hterm1 : C₀ / Real.sqrt ((K : ℝ) + 64) ≤ 23040 / (m : ℝ) := by
        calc
          C₀ / Real.sqrt ((K : ℝ) + 64) ≤ (23040 * (m : ℝ)) / (m : ℝ) ^ 2 :=
            div_le_div₀ (by positivity) hC0_le (by positivity) hden_sqrt
          _ = 23040 / (m : ℝ) := by rw [sq, ← div_div, mul_div_cancel_right₀ _ hm_pos.ne']
      have hterm2 : C'₀ / ((K : ℝ) + 64) ≤ 655360 / (m : ℝ) :=
        (div_le_div₀ (by positivity) hC'0_le (by positivity) hden_lin).trans
          (div_le_div_of_nonneg_left (by norm_num) hm_pos hm_le_m4)
      calc
        B_paper = C₀ / Real.sqrt ((K : ℝ) + 64) + C'₀ / ((K : ℝ) + 64) := rfl
        _ ≤ 23040 / (m : ℝ) + 655360 / (m : ℝ) := add_le_add hterm1 hterm2
        _ < 1 / 16 := by rw [hm_r]; norm_num
    let p₀ : ceY := localStateActionProj ceMDP 0 0 ((fun _ ↦ 0), (fun _ ↦ 0))
    have h1 := hω₁ p₀
    have h2 := hω₂ p₀
    have hQp0 : ceQProjStar p₀ = 1 / 4 := by
      dsimp only [ceQProjStar, ceRewardY, p₀, ceReward]
      simp only [localStateActionProj_apply, projState_apply]
      norm_num
    have hQh0 : truncatedLocalRewardQValue ceMDP cePolicy 0 0 ceReward (fun _ ↦ 0) (fun _ ↦ 0)
        p₀.1 p₀.2 = 1 / 8 := by
      simpa [p₀, localStateActionProj_apply] using ce_Qhat_zero
    rw [hQp0] at h1
    rw [hQh0] at h2
    have htri := abs_sub_le (1 / 4 : ℝ)
      (tdEvalSubroutine ceMDP 0 0 ceReward (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) ω K p₀) (1 / 8)
    rw [abs_sub_comm (1 / 4 : ℝ) (tdEvalSubroutine ceMDP 0 0 ceReward
      (fun k ↦ (32 : ℝ) / ((k : ℝ) + 64)) ω K p₀)] at htri
    have hcontra : |(1 / 4 : ℝ) - 1 / 8| < 1 / 8 := by linarith
    norm_num at hcontra

end ErratumCounterexample

section Assumption4_5

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- **Assumption 4.5**:
the truncated Q-function evaluation subroutine achieves $\ell_\infty$ accuracy
$\|\widetilde{Q}_i^{\pi_\theta}(r_i; \cdot, \cdot) -
\widehat{Q}_i^{\pi_\theta}(r_i; \cdot, \cdot)\|_\infty \le \|r_i\|_\infty \epsilon_0$
almost surely with $\mathcal{O}(\epsilon_0^{-2})$ samples uniformly over all $\theta \in \Theta$,
$i \in \mathcal{N}$, and local reward functions $r_i$. -/
def HasQEstimationAccuracy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (ThetaSet : Set (GlobalParam Θ))
    (evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) →
        ℝ) : Prop :=
  ∃ C_Q : ℝ, 0 < C_Q ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ K_eval : ℕ,
    1 ≤ K_eval ∧ (K_eval : ℝ) ≤ C_Q / ε₀ ^ 2 + 1 ∧
      ∀ᵐ ω ∂P, ∀ θ ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ),
        ‖evalQ ω i θ r K_eval -
          fun p ↦ truncatedLocalRewardQValue mdp (evalParamPolicy π θ) i κ r sBar aBar p.1 p.2‖ ≤
          ‖r‖ * ε₀

/-- Definitional unfolding of `HasQEstimationAccuracy`. -/
theorem hasQEstimationAccuracy_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (ThetaSet : Set (GlobalParam Θ))
    (evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) →
        ℝ) :
    HasQEstimationAccuracy P mdp π κ sBar aBar ThetaSet evalQ =
      (∃ C_Q : ℝ, 0 < C_Q ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ K_eval : ℕ,
        1 ≤ K_eval ∧ (K_eval : ℝ) ≤ C_Q / ε₀ ^ 2 + 1 ∧
          ∀ᵐ ω ∂P, ∀ θ ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ),
            ‖evalQ ω i θ r K_eval -
              fun p ↦ truncatedLocalRewardQValue mdp (evalParamPolicy π θ)
                i κ r sBar aBar p.1 p.2‖ ≤ ‖r‖ * ε₀) := by rfl

/-- Pointwise $\ell_\infty$ projection from `HasQEstimationAccuracy`. -/
theorem HasQEstimationAccuracy.exists_pointwise_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mdp : MultiAgentCMDP n S A} {π : ParamFactorizedPolicy Θ S A} {κ : ℕ}
    {sBar : GlobalState S} {aBar : GlobalAction A} {ThetaSet : Set (GlobalParam Θ)}
    {evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) → ℝ}
    (hacc : HasQEstimationAccuracy P mdp π κ sBar aBar ThetaSet evalQ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C_Q : ℝ, 0 < C_Q ∧ ∃ K_eval : ℕ,
      1 ≤ K_eval ∧ (K_eval : ℝ) ≤ C_Q / ε₀ ^ 2 + 1 ∧
        ∀ᵐ ω ∂P, ∀ θ ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ)
          (p : SubState S (kHopNeighbors mdp.graph κ i) ×
            SubAction A (kHopNeighbors mdp.graph κ i)),
          |evalQ ω i θ r K_eval p -
            truncatedLocalRewardQValue mdp (evalParamPolicy π θ) i κ r sBar aBar p.1 p.2| ≤
            ‖r‖ * ε₀ := by
  rcases hacc with ⟨C_Q, hCQ, hK⟩
  rcases hK ε₀ hε₀ with ⟨K_eval, hK1, hK_le, hae⟩
  refine ⟨C_Q, hCQ, K_eval, hK1, hK_le, ?_⟩
  filter_upwards [hae] with ω hω θ hθ i r p
  have hnorm := norm_le_pi_norm (evalQ ω i θ r K_eval -
    fun q ↦ truncatedLocalRewardQValue mdp (evalParamPolicy π θ) i κ r sBar aBar q.1 q.2) p
  rw [Pi.sub_apply, Real.norm_eq_abs] at hnorm
  exact hnorm.trans (hω θ hθ i r)

/-- Bounded local reward implies norm bound `‖r‖ ≤ M_r`. -/
theorem norm_localReward_le {i : Fin n} (r : S i × A i → ℝ) {M_r : ℝ}
    (hMr0 : 0 ≤ M_r) (hr : ∀ p, |r p| ≤ M_r) :
    ‖r‖ ≤ M_r :=
  (pi_norm_le_iff_of_nonneg hMr0).mpr fun p ↦ (Real.norm_eq_abs _).le.trans (hr p)

/-- Construct `HasQEstimationAccuracy` from pointwise $\ell_\infty$ bounds relative to any
pointwise bound `‖r‖ * ε₀`. -/
theorem hasQEstimationAccuracy_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mdp : MultiAgentCMDP n S A} {π : ParamFactorizedPolicy Θ S A} {κ : ℕ}
    {sBar : GlobalState S} {aBar : GlobalAction A} {ThetaSet : Set (GlobalParam Θ)}
    {evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) → ℝ}
    (C_Q : ℝ) (hCQ : 0 < C_Q)
    (hbound : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ K_eval : ℕ, 1 ≤ K_eval ∧ (K_eval : ℝ) ≤ C_Q / ε₀ ^ 2 + 1 ∧
      ∀ᵐ ω ∂P, ∀ θ ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ)
        (p : SubState S (kHopNeighbors mdp.graph κ i) ×
          SubAction A (kHopNeighbors mdp.graph κ i)),
        |evalQ ω i θ r K_eval p -
          truncatedLocalRewardQValue mdp (evalParamPolicy π θ) i κ r sBar aBar p.1 p.2| ≤
          ‖r‖ * ε₀) :
    HasQEstimationAccuracy P mdp π κ sBar aBar ThetaSet evalQ := by
  refine ⟨C_Q, hCQ, fun ε₀ hε₀ ↦ ?_⟩
  rcases hbound ε₀ hε₀ with ⟨K_eval, hK1, hK_le, hae⟩
  refine ⟨K_eval, hK1, hK_le, ?_⟩
  filter_upwards [hae] with ω hω θ hθ i r
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg r) hε₀.le)).mpr fun p ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact hω θ hθ i r p

end Assumption4_5

attribute [nolint defsWithUnderscore] HasQEstimationAccuracy localStateActionProj
  mdpStateActionKernel tdEvalSubroutine tdSubroutineConstC tdSubroutineConstC'

end Papers.arxiv_2305_17568
