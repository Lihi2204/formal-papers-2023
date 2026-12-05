module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, Ruida Zhou, P. R.
   Kumar, Shahin Shahrampour, "Provably Fast Convergence of Independent Natural Policy Gradient
   for Markov Potential Games", arXiv:2310.09727 (v1), https://arxiv.org/abs/2310.09727v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09727.Defs
public import Papers.arxiv_2310_09727.RatioBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Independent Natural Policy Gradient Convergence for Markov Potential Games

This module formalizes the independent natural policy gradient (multiplicative-weights) update
for infinite-horizon $\gamma$-discounted Markov potential games and proves its $O(1/K)$ ergodic
Nash-equilibrium gap convergence rate for `arXiv:2310.09727v1`, under standard Lean axioms:

* The decentralized independent NPG update (`StochasticGame.mpgNpgStep`), its equivalence with
  additive softmax parameter ascent (`StochasticGame.mpgNpgStep_softmaxPolicy`), trajectory
  iterates (`StochasticGame.mpgNpgTrajectory`), optimal-action probability mass bounds
  (`StochasticGame.mpgBestActionMass`, `StochasticGame.mpgInfBestActionMass`), suboptimality
  gaps (`StochasticGame.mpgSuboptGap`, `StochasticGame.mpgMinSuboptGap`), policy stationarity
  (`StochasticGame.IsStationaryPolicy`), isolated stationarity
  (`StochasticGame.HasIsolatedStationaryPolicies`), and positive asymptotic suboptimality gap
  (`StochasticGame.HasAsymptoticSuboptGap`).
* Decomposition of agent rewards into the potential function and residual (`residualReward`),
  vanishing of unilateral policy differences against the marginalized residual advantage
  (`StochasticGame.sum_sub_mul_residual_marginalAdvFn_eq_zero`), and equality of marginalized
  agent and potential advantages (`StochasticGame.marginalAdvFn_eq_potential_marginalAdvFn`).
* The multi-agent potential ascent lower bound
  (`StochasticGame.expectedPotential_mpgNpgStep_sub_ge`) via hybrid product-policy telescoping,
  Pinsker's inequality, KL tensorization, and the symmetrized KL identity for multiplicative
  weights.
* Statewise auxiliary tilted-advantage improvement (`StochasticGame.mpgF_ge_mpgFInfty_mul`),
  single-step NE-gap control (`StochasticGame.neGap_mpgNpgTrajectory_le_potential_diff`), and
  the main ergodic convergence bound (`StochasticGame.npg_thm`).
-/

public section

namespace Papers.arxiv_2310_09727

open Filter
open scoped BigOperators Topology

/-! ## Real Coordinate Representation of Decentralized Policies -/

/-- Real probability table `(i, s, a) ↦ (π i s a).toReal` of a decentralized policy. -/
noncomputable def policyToReal {ι S : Type*} {A : ι → Type*} (π : DecentralizedPolicy ι S A)
    (i : ι) (s : S) (a : A i) : ℝ :=
  (π i s a).toReal

/-- Definitional unfolding of `policyToReal`. -/
theorem policyToReal_def {ι S : Type*} {A : ι → Type*} (π : DecentralizedPolicy ι S A) :
    policyToReal π = fun i s a ↦ (π i s a).toReal := (rfl)

/-- Coordinate evaluation of `policyToReal`. -/
@[simp] theorem policyToReal_apply {ι S : Type*} {A : ι → Type*}
    (π : DecentralizedPolicy ι S A) (i : ι) (s : S) (a : A i) :
    policyToReal π i s a = (π i s a).toReal := (rfl)

/-- Two decentralized policies with identical real action probabilities are equal. -/
theorem policyToReal_injective {ι S : Type*} {A : ι → Type*} :
    Function.Injective (@policyToReal ι S A) := by
  intro π₁ π₂ h
  funext i s; ext a
  have ha := congr_fun (congr_fun (congr_fun h i) s) a
  simp only [policyToReal_apply] at ha
  rw [← ENNReal.ofReal_toReal ((π₁ i s).apply_ne_top a),
    ← ENNReal.ofReal_toReal ((π₂ i s).apply_ne_top a), ha]

namespace StochasticGame

variable {ι S : Type*} {A : ι → Type*} [Fintype S]

/-! ## Independent NPG Update, Trajectory Parameters, and Stationarity -/

/-- One step of independent natural policy gradient for a Markov potential game:
$\pi_i'(a_i \mid s) \propto \pi_i(a_i \mid s) \exp(\eta \bar{A}_i^\pi(s, a_i) / (1 - \gamma))$. -/
noncomputable def mpgNpgStep [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (η : ℝ) (π : DecentralizedPolicy ι S A) :
    DecentralizedPolicy ι S A :=
  fun i s ↦ expTiltPMF (π i s) (M.marginalAdvFn i π s) (η / (1 - M.γ))

/-- Definitional unfolding of `mpgNpgStep`. -/
theorem mpgNpgStep_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (η : ℝ) (π : DecentralizedPolicy ι S A) :
    M.mpgNpgStep η π =
      fun i s ↦ expTiltPMF (π i s) (M.marginalAdvFn i π s) (η / (1 - M.γ)) := (rfl)

/-- Evaluation of `mpgNpgStep` at agent $i$ and state $s$. -/
@[simp] theorem mpgNpgStep_apply [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (η : ℝ) (π : DecentralizedPolicy ι S A) (i : ι) (s : S) :
    M.mpgNpgStep η π i s =
      expTiltPMF (π i s) (M.marginalAdvFn i π s) (η / (1 - M.γ)) := (rfl)

/-- `mpgNpgStep` preserves strict interiority of decentralized policies. -/
theorem isInteriorPolicy_mpgNpgStep [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (η : ℝ) {π : DecentralizedPolicy ι S A}
    (hπ : IsInteriorPolicy π) : IsInteriorPolicy (M.mpgNpgStep η π) := by
  rw [isInteriorPolicy_iff] at hπ ⊢
  intro i s a
  rw [mpgNpgStep_apply, toReal_expTiltPMF_pos_iff]
  exact hπ i s a

/-- On tabular softmax policies, `mpgNpgStep` coincides with additive natural gradient ascent
on the log-linear parameters $\theta_i(s, a_i)$. -/
theorem mpgNpgStep_softmaxPolicy [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : StochasticGame ι S A) (η : ℝ) (θ : ∀ i : ι, S → A i → ℝ) :
    M.mpgNpgStep η (softmaxPolicy θ) =
      softmaxPolicy (fun i s a ↦
        θ i s a + η / (1 - M.γ) * M.marginalAdvFn i (softmaxPolicy θ) s a) := by
  funext i s
  rw [mpgNpgStep_apply, softmaxPolicy_def, softmaxPolicy_def, expTiltPMF_gibbsPMF]

/-- Policy trajectory $(\pi^k)_{k \in \mathbb{N}}$ generated by iterating `mpgNpgStep` from
initial policy $\pi^0 = \pi_0$ with step size $\eta$. -/
noncomputable def mpgNpgTrajectory [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (π₀ : DecentralizedPolicy ι S A) (η : ℝ) :
    ℕ → DecentralizedPolicy ι S A
  | 0 => π₀
  | k + 1 => M.mpgNpgStep η (M.mpgNpgTrajectory π₀ η k)

/-- Initial iterate of `mpgNpgTrajectory`. -/
@[simp] theorem mpgNpgTrajectory_zero [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (π₀ : DecentralizedPolicy ι S A) (η : ℝ) :
    M.mpgNpgTrajectory π₀ η 0 = π₀ := (rfl)

/-- One-step recursion of `mpgNpgTrajectory`. -/
@[simp] theorem mpgNpgTrajectory_succ [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (π₀ : DecentralizedPolicy ι S A) (η : ℝ) (k : ℕ) :
    M.mpgNpgTrajectory π₀ η (k + 1) =
      M.mpgNpgStep η (M.mpgNpgTrajectory π₀ η k) := (rfl)

/-- Every iterate of `mpgNpgTrajectory` stays in the strict interior when $\pi_0$ is interior. -/
theorem isInteriorPolicy_mpgNpgTrajectory [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) {π₀ : DecentralizedPolicy ι S A} (hπ₀ : IsInteriorPolicy π₀)
    (η : ℝ) : ∀ k : ℕ, IsInteriorPolicy (M.mpgNpgTrajectory π₀ η k)
  | 0 => hπ₀
  | k + 1 => M.isInteriorPolicy_mpgNpgStep η (M.isInteriorPolicy_mpgNpgTrajectory hπ₀ η k)

/-- Minimum probability mass $\min_{i, s} \sum_{a_i \in \arg\max \bar{A}_i^\pi(s, \cdot)}
\pi_i(a_i \mid s)$ placed on locally optimal actions across all agents and states. -/
noncomputable def mpgBestActionMass [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : ι × S ↦ bestActionMass (π p.1 p.2) (M.marginalAdvFn p.1 π p.2))

/-- Definitional unfolding of `mpgBestActionMass`. -/
theorem mpgBestActionMass_def [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) :
    M.mpgBestActionMass π = Finset.univ.inf' Finset.univ_nonempty
      (fun p : ι × S ↦ bestActionMass (π p.1 p.2) (M.marginalAdvFn p.1 π p.2)) := (rfl)

/-- Pointwise bound of `mpgBestActionMass` by `bestActionMass` at any agent $i$ and state $s$. -/
theorem mpgBestActionMass_le [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) (i : ι) (s : S) :
    M.mpgBestActionMass π ≤ bestActionMass (π i s) (M.marginalAdvFn i π s) :=
  Finset.inf'_le (fun p : ι × S ↦ bestActionMass (π p.1 p.2) (M.marginalAdvFn p.1 π p.2))
    (Finset.mem_univ (i, s))

/-- Nonnegativity of `mpgBestActionMass`. -/
theorem mpgBestActionMass_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : 0 ≤ M.mpgBestActionMass π :=
  Finset.le_inf' Finset.univ_nonempty _ fun p _ ↦
    bestActionMass_nonneg (π p.1 p.2) (M.marginalAdvFn p.1 π p.2)

/-- Upper bound `mpgBestActionMass ≤ 1`. -/
theorem mpgBestActionMass_le_one [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : M.mpgBestActionMass π ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact (M.mpgBestActionMass_le π i₀ s₀).trans
    (bestActionMass_le_one (π i₀ s₀) (M.marginalAdvFn i₀ π s₀))

/-- Strict positivity of `mpgBestActionMass` for any interior decentralized policy. -/
theorem mpgBestActionMass_pos_of_isInteriorPolicy [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    {π : DecentralizedPolicy ι S A} (hπ : IsInteriorPolicy π) :
    0 < M.mpgBestActionMass π :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦
    bestActionMass_pos_of_forall_pos (isInteriorPolicy_iff.mp hπ p.1 p.2)
      (M.marginalAdvFn p.1 π p.2)

/-- Trajectory-wide infimum $c = \inf_{k \ge 0} c^k$ of optimal-action probability mass along
the NPG trajectory. -/
noncomputable def mpgInfBestActionMass [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ M.mpgBestActionMass (M.mpgNpgTrajectory π₀ η k))

/-- Definitional unfolding of `mpgInfBestActionMass`. -/
theorem mpgInfBestActionMass_def [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) :
    M.mpgInfBestActionMass π₀ η =
      sInf (Set.range fun k : ℕ ↦ M.mpgBestActionMass (M.mpgNpgTrajectory π₀ η k)) := (rfl)

private theorem bddBelow_mpgBestActionMass_range [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) :
    BddBelow (Set.range fun k : ℕ ↦ M.mpgBestActionMass (M.mpgNpgTrajectory π₀ η k)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact M.mpgBestActionMass_nonneg _⟩

/-- `mpgInfBestActionMass` lower-bounds `mpgBestActionMass` at every iterate $k$. -/
theorem mpgInfBestActionMass_le_mpgBestActionMass [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) (k : ℕ) :
    M.mpgInfBestActionMass π₀ η ≤ M.mpgBestActionMass (M.mpgNpgTrajectory π₀ η k) :=
  csInf_le (M.bddBelow_mpgBestActionMass_range π₀ η) ⟨k, rfl⟩

/-- `mpgInfBestActionMass` lower-bounds `bestActionMass` at every iterate $k$, agent $i$,
and state $s$. -/
theorem mpgInfBestActionMass_le_bestActionMass [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) (k : ℕ) (i : ι) (s : S) :
    M.mpgInfBestActionMass π₀ η ≤
      bestActionMass (M.mpgNpgTrajectory π₀ η k i s)
        (M.marginalAdvFn i (M.mpgNpgTrajectory π₀ η k) s) :=
  (M.mpgInfBestActionMass_le_mpgBestActionMass π₀ η k).trans
    (M.mpgBestActionMass_le (M.mpgNpgTrajectory π₀ η k) i s)

/-- Nonnegativity of `mpgInfBestActionMass`. -/
theorem mpgInfBestActionMass_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) : 0 ≤ M.mpgInfBestActionMass π₀ η :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact M.mpgBestActionMass_nonneg _)

/-- Upper bound `mpgInfBestActionMass ≤ 1`. -/
theorem mpgInfBestActionMass_le_one [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) : M.mpgInfBestActionMass π₀ η ≤ 1 :=
  (M.mpgInfBestActionMass_le_mpgBestActionMass π₀ η 0).trans (M.mpgBestActionMass_le_one _)

/-- Minimum action suboptimality gap
$\delta(\pi) = \min_{i, s} \mathrm{gap}(\bar{A}_i^\pi(s, \cdot))$ across all agents and states. -/
noncomputable def mpgSuboptGap [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : ι × S ↦ actionSuboptGap (M.marginalAdvFn p.1 π p.2))

/-- Definitional unfolding of `mpgSuboptGap`. -/
theorem mpgSuboptGap_def [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) :
    M.mpgSuboptGap π = Finset.univ.inf' Finset.univ_nonempty
      (fun p : ι × S ↦ actionSuboptGap (M.marginalAdvFn p.1 π p.2)) := (rfl)

/-- Pointwise bound of `mpgSuboptGap` by `actionSuboptGap` at any agent $i$ and state $s$. -/
theorem mpgSuboptGap_le_actionSuboptGap [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) (i : ι) (s : S) :
    M.mpgSuboptGap π ≤ actionSuboptGap (M.marginalAdvFn i π s) :=
  Finset.inf'_le (fun p : ι × S ↦ actionSuboptGap (M.marginalAdvFn p.1 π p.2))
    (Finset.mem_univ (i, s))

/-- Nonnegativity of `mpgSuboptGap`. -/
theorem mpgSuboptGap_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) : 0 ≤ M.mpgSuboptGap π :=
  Finset.le_inf' Finset.univ_nonempty _ fun p _ ↦
    actionSuboptGap_nonneg (M.marginalAdvFn p.1 π p.2)

/-- Minimum suboptimality gap $\delta_K = \min_{0 \le k < K} \delta^k$ over the first $K$
iterates of `mpgNpgTrajectory` (equal to $0$ when $K = 0$). -/
noncomputable def mpgMinSuboptGap [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) (K : ℕ) : ℝ :=
  if hK : 0 < K then
    (Finset.range K).inf' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hK))
      (fun k ↦ M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k))
  else 0

/-- Definitional unfolding of `mpgMinSuboptGap`. -/
theorem mpgMinSuboptGap_def [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) (K : ℕ) :
    M.mpgMinSuboptGap π₀ η K =
      if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hK))
          (fun k ↦ M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k))
      else 0 := (rfl)

/-- `mpgMinSuboptGap` lower-bounds `mpgSuboptGap` at every iterate $k < K$. -/
theorem mpgMinSuboptGap_le_mpgSuboptGap [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) {K k : ℕ} (hk : k < K) :
    M.mpgMinSuboptGap π₀ η K ≤ M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k) := by
  rw [mpgMinSuboptGap_def]
  split_ifs with hK
  · exact Finset.inf'_le _ (Finset.mem_range.mpr hk)
  · exact absurd (Nat.zero_lt_of_lt hk) hK

/-- `mpgMinSuboptGap` lower-bounds `actionSuboptGap` at every iterate $k < K$, agent $i$,
and state $s$. -/
theorem mpgMinSuboptGap_le_actionSuboptGap [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) {K k : ℕ} (hk : k < K) (i : ι) (s : S) :
    M.mpgMinSuboptGap π₀ η K ≤
      actionSuboptGap (M.marginalAdvFn i (M.mpgNpgTrajectory π₀ η k) s) :=
  (M.mpgMinSuboptGap_le_mpgSuboptGap π₀ η hk).trans
    (M.mpgSuboptGap_le_actionSuboptGap (M.mpgNpgTrajectory π₀ η k) i s)

/-- Nonnegativity of `mpgMinSuboptGap`. -/
theorem mpgMinSuboptGap_nonneg [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) (K : ℕ) :
    0 ≤ M.mpgMinSuboptGap π₀ η K := by
  rw [mpgMinSuboptGap_def]
  split_ifs with hK
  · exact Finset.le_inf' _ _ fun k _ ↦ M.mpgSuboptGap_nonneg _
  · exact le_rfl

/-- Policy stationarity under softmax/NPG parameterization: for every agent $i$, state $s$, and
action $a_i$, $\pi_i(a_i \mid s)\,\bar{A}_i^\pi(s, a_i) = 0$. -/
def IsStationaryPolicy [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) : Prop :=
  ∀ i s a, (π i s a).toReal * M.marginalAdvFn i π s a = 0

/-- Definitional unfolding of `IsStationaryPolicy`. -/
theorem isStationaryPolicy_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) :
    M.IsStationaryPolicy π = ∀ i s a, (π i s a).toReal * M.marginalAdvFn i π s a = 0 := (rfl)

/-- Characterization of `IsStationaryPolicy`. -/
@[simp] theorem isStationaryPolicy_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {M : StochasticGame ι S A} {π : DecentralizedPolicy ι S A} :
    M.IsStationaryPolicy π ↔ ∀ i s a, (π i s a).toReal * M.marginalAdvFn i π s a = 0 :=
  Iff.rfl

/-- For any nonzero step size $\eta \neq 0$, a decentralized policy is stationary if and only
if it is a fixed point of `mpgNpgStep`. -/
theorem isStationaryPolicy_iff_mpgNpgStep_eq_self [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A)
    {η : ℝ} (hη : η ≠ 0) :
    M.IsStationaryPolicy π ↔ M.mpgNpgStep η π = π := by
  have hα : η / (1 - M.γ) ≠ 0 := div_ne_zero hη M.one_sub_γ_ne_zero
  rw [isStationaryPolicy_iff, funext_iff]
  simp_rw [funext_iff, mpgNpgStep_apply, expTiltPMF_eq_self_iff hα,
    M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero]

/-- Under uniform exploration, every Nash equilibrium policy is stationary (first-order
stable). -/
theorem IsNashPolicy.isStationaryPolicy [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {M : StochasticGame ι S A} {π : DecentralizedPolicy ι S A}
    (hExplor : M.HasExploration) (hNash : M.IsNashPolicy π) :
    M.IsStationaryPolicy π := by
  classical
  rw [hasExploration_def] at hExplor
  rw [isStationaryPolicy_iff]
  intro i s₀ a
  have hle_zero : ∀ a₀ : A i, M.marginalAdvFn i π s₀ a₀ ≤ 0 := fun a₀ ↦ by
    let π'_i : S → PMF (A i) := fun s ↦ if s = s₀ then PMF.pure a₀ else π i s
    have hdiff_le : M.expectedValueFn i (Function.update π i π'_i) - M.expectedValueFn i π ≤ 0 :=
      sub_nonpos.mpr (isNashPolicy_iff.mp hNash i π'_i)
    have hpdl := M.expectedEvalValueFn_update_sub_eq (M.r i) M.ρ i π π'_i
    rw [← expectedValueFn_def, ← expectedValueFn_def] at hpdl
    have hsum_eq : ∑ s : S, M.stateVisitationFrom M.ρ (Function.update π i π'_i) s *
          ∑ ai : A i, ((π'_i s ai).toReal - (π i s ai).toReal) *
            M.evalMarginalAdvFn (M.r i) i π s ai =
        M.stateVisitationFrom M.ρ (Function.update π i π'_i) s₀ *
          M.marginalAdvFn i π s₀ a₀ := by
      rw [Finset.sum_eq_single s₀]
      · congr 1
        simp only [π'_i, ↓reduceIte, sub_mul, Finset.sum_sub_distrib,
          ← marginalAdvFn_def, M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero]
        simp [PMF.pure_apply, apply_ite ENNReal.toReal]
      · intro s _ hs
        simp [π'_i, hs]
      · intro hs₀
        exact (hs₀ (Finset.mem_univ s₀)).elim
    rw [hpdl, hsum_eq] at hdiff_le
    have hpos : 0 < 1 / (1 - M.γ) *
        M.stateVisitationFrom M.ρ (Function.update π i π'_i) s₀ :=
      mul_pos (div_pos zero_lt_one M.one_sub_γ_pos)
        (hExplor.stateVisitationFrom_pos (Function.update π i π'_i) s₀)
    by_contra hgt
    push Not at hgt
    linarith [mul_pos hpos hgt]
  have hterm_nonneg : ∀ ai : A i,
      0 ≤ -((π i s₀ ai).toReal * M.marginalAdvFn i π s₀ ai) := fun ai ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (hle_zero ai))
  have hsum_zero : ∑ ai : A i, -((π i s₀ ai).toReal * M.marginalAdvFn i π s₀ ai) = 0 := by
    rw [Finset.sum_neg_distrib, M.sum_policy_mul_marginalAdvFn_eq_zero, neg_zero]
  exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun ai _ ↦ hterm_nonneg ai).mp
    hsum_zero a (Finset.mem_univ a))

/-- Isolated stationary policies condition: every stationary policy admits an $\ell_\infty$
neighborhood in real action-probability coordinates containing no other stationary policy. -/
def HasIsolatedStationaryPolicies [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) : Prop :=
  ∀ π, M.IsStationaryPolicy π → ∃ ε > 0, ∀ π', M.IsStationaryPolicy π' →
    (∀ i s a, |(π' i s a).toReal - (π i s a).toReal| < ε) → π' = π

/-- Definitional unfolding of `HasIsolatedStationaryPolicies`. -/
theorem hasIsolatedStationaryPolicies_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (M : StochasticGame ι S A) :
    M.HasIsolatedStationaryPolicies =
      (∀ π, M.IsStationaryPolicy π → ∃ ε > 0, ∀ π', M.IsStationaryPolicy π' →
        (∀ i s a, |(π' i s a).toReal - (π i s a).toReal| < ε) → π' = π) := (rfl)

/-- Characterization of `HasIsolatedStationaryPolicies`. -/
@[simp] theorem hasIsolatedStationaryPolicies_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {M : StochasticGame ι S A} :
    M.HasIsolatedStationaryPolicies ↔
      ∀ π, M.IsStationaryPolicy π → ∃ ε > 0, ∀ π', M.IsStationaryPolicy π' →
        (∀ i s a, |(π' i s a).toReal - (π i s a).toReal| < ε) → π' = π :=
  Iff.rfl

/-- Asymptotic suboptimality-gap assumption: the trajectory suboptimality gaps $\delta^k$
converge to a strictly positive limit $\delta^* > 0$. -/
def HasAsymptoticSuboptGap [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η δ_star : ℝ) : Prop :=
  0 < δ_star ∧
    Filter.Tendsto (fun k : ℕ ↦ M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k))
      Filter.atTop (nhds δ_star)

/-- Definitional unfolding of `HasAsymptoticSuboptGap`. -/
theorem hasAsymptoticSuboptGap_def [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η δ_star : ℝ) :
    M.HasAsymptoticSuboptGap π₀ η δ_star =
      (0 < δ_star ∧
        Filter.Tendsto (fun k : ℕ ↦ M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k))
          Filter.atTop (nhds δ_star)) := (rfl)

/-- Characterization of `HasAsymptoticSuboptGap`. -/
@[simp] theorem hasAsymptoticSuboptGap_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : StochasticGame ι S A}
    {π₀ : DecentralizedPolicy ι S A} {η δ_star : ℝ} :
    M.HasAsymptoticSuboptGap π₀ η δ_star ↔
      0 < δ_star ∧
        Filter.Tendsto (fun k : ℕ ↦ M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k))
          Filter.atTop (nhds δ_star) :=
  Iff.rfl

/-- Under `HasAsymptoticSuboptGap`, there exists a finite threshold $K'$ beyond which every
iterate has suboptimality gap at least $\delta^* / 2$. -/
theorem HasAsymptoticSuboptGap.exists_threshold_ge_half [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {M : StochasticGame ι S A} {π₀ : DecentralizedPolicy ι S A} {η δ_star : ℝ}
    (h : M.HasAsymptoticSuboptGap π₀ η δ_star) :
    ∃ K' : ℕ, ∀ k ≥ K', δ_star / 2 ≤ M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k) := by
  rcases h with ⟨hpos, htend⟩
  obtain ⟨K', hK'⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Ioi_mem_nhds (half_lt_self hpos)))
  exact ⟨K', fun k hk ↦ (hK' k hk).le⟩

/-! ## Residual Reward Decomposition and Marginalized Advantage Alignment -/

/-- Agent $i$'s residual immediate reward $h_i(s, \boldsymbol{a}) = r_i(s, \boldsymbol{a}) -
\phi(s, \boldsymbol{a})$ relative to potential reward $\phi$. -/
def residualReward (M : StochasticGame ι S A) (φ : S → JointAction A → ℝ) (i : ι) (s : S)
    (a : JointAction A) : ℝ :=
  M.r i s a - φ s a

/-- Definitional unfolding of `residualReward`. -/
theorem residualReward_def (M : StochasticGame ι S A) (φ : S → JointAction A → ℝ) (i : ι) :
    M.residualReward φ i = fun s a ↦ M.r i s a - φ s a := (rfl)

/-- Evaluation of `residualReward` at state $s$ and joint action $\boldsymbol{a}$. -/
@[simp] theorem residualReward_apply (M : StochasticGame ι S A) (φ : S → JointAction A → ℝ)
    (i : ι) (s : S) (a : JointAction A) :
    M.residualReward φ i s a = M.r i s a - φ s a := (rfl)

/-- State-value decomposition $V_i^\pi(s) = \Phi^\pi(s) + V_{h_i}^\pi(s)$. -/
theorem valueFn_eq_potentialValue_add_residual [Fintype ι] [∀ j, Fintype (A j)]
    (M : StochasticGame ι S A) (φ : S → JointAction A → ℝ) (i : ι)
    (π : DecentralizedPolicy ι S A) (s : S) :
    M.valueFn i π s = M.potentialValue φ π s + M.evalValueFn (M.residualReward φ i) π s := by
  rw [residualReward_def, M.evalValueFn_sub, ← valueFn_def, ← potentialValue_def]
  ring

/-- In any Markov potential game, every unilateral local policy deviation has zero inner
product with the marginalized advantage function of `residualReward` at every state. -/
theorem sum_sub_mul_residual_marginalAdvFn_eq_zero [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ}
    (hMPG : M.IsMarkovPotentialGame φ) (s : S) (i : ι)
    (π : DecentralizedPolicy ι S A) (π'_i : S → PMF (A i)) :
    ∑ ai : A i, ((π'_i s ai).toReal - (π i s ai).toReal) *
      M.evalMarginalAdvFn (M.residualReward φ i) i π s ai = 0 := by
  set π' := Function.update π i π'_i
  let f : S → ℝ := fun s' ↦ ∑ ai : A i, ((π'_i s' ai).toReal - (π i s' ai).toReal) *
    M.evalMarginalAdvFn (M.residualReward φ i) i π s' ai
  have hval_diff : ∀ s' : S,
      M.evalValueFn (M.residualReward φ i) π' s' -
        M.evalValueFn (M.residualReward φ i) π s' = 0 := fun s' ↦ by
    rw [residualReward_def, M.evalValueFn_sub, M.evalValueFn_sub]
    simp_rw [← valueFn_def, ← potentialValue_def]
    linarith [isMarkovPotentialGame_iff.mp hMPG i s' π π'_i]
  have hvis_zero : ∀ μ : PMF S,
      1 / (1 - M.γ) * ∑ s' : S, M.stateVisitationFrom μ π' s' * f s' = 0 := fun μ ↦ by
    rw [← M.expectedEvalValueFn_update_sub_eq (M.residualReward φ i) μ i π π'_i,
      expectedEvalValueFn_def, expectedEvalValueFn_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun s' _ ↦ by rw [← mul_sub, hval_diff s', mul_zero]
  have hf_val_zero : ∀ s₀ : S, M.evalValueFn (fun s' _ ↦ f s') π' s₀ = 0 := fun s₀ ↦ by
    rw [← M.expectedEvalValueFn_pure (fun s' _ ↦ f s') s₀ π',
      M.expectedEvalValueFn_eq_sum_stateVisitationFrom]
    have hinner : ∀ s' : S,
        (∑ a : JointAction A, (jointPolicy π' s' a).toReal * f s') = f s' := fun s' ↦ by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    simp_rw [hinner]
    exact hvis_zero (PMF.pure s₀)
  have hbell := M.evalValueFn_eq_bellman (fun s' _ ↦ f s') π' s
  simp only [hf_val_zero, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul] at hbell
  exact hbell.symm

/-- The marginalized advantage of `residualReward` vanishes identically in an MPG. -/
theorem residual_marginalAdvFn_eq_zero [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ}
    (hMPG : M.IsMarkovPotentialGame φ) (i : ι) (π : DecentralizedPolicy ι S A)
    (s : S) (ai : A i) :
    M.evalMarginalAdvFn (M.residualReward φ i) i π s ai = 0 := by
  classical
  have h := M.sum_sub_mul_residual_marginalAdvFn_eq_zero hMPG s i π (fun _ ↦ PMF.pure ai)
  simp only [sub_mul, Finset.sum_sub_distrib,
    M.sum_policy_mul_evalMarginalAdvFn_eq_zero, sub_zero] at h
  simpa [PMF.pure_apply, apply_ite ENNReal.toReal] using h

/-- In a Markov potential game, every agent's marginalized advantage equals the marginalized
advantage of the potential reward $\phi$. -/
theorem marginalAdvFn_eq_potential_marginalAdvFn [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ}
    (hMPG : M.IsMarkovPotentialGame φ) (i : ι) (π : DecentralizedPolicy ι S A)
    (s : S) (ai : A i) :
    M.marginalAdvFn i π s ai = M.evalMarginalAdvFn φ i π s ai := by
  have hsub := M.evalMarginalAdvFn_sub (M.r i) φ i π s ai
  rw [← residualReward_def, M.residual_marginalAdvFn_eq_zero hMPG i π s ai,
    ← marginalAdvFn_def] at hsub
  linarith

/-! ## Multi-Agent Potential Ascent Lower Bound -/

private noncomputable def hybridProfile {ι : Type*} {A : ι → Type*}
    (p q : ∀ j : ι, PMF (A j)) {n : ℕ} (e : Fin n ≃ ι) (m : ℕ) (j : ι) : PMF (A j) :=
  if (e.symm j).1 < m then q j else p j

private lemma hybridProfile_zero {ι : Type*} {A : ι → Type*}
    (p q : ∀ j : ι, PMF (A j)) {n : ℕ} (e : Fin n ≃ ι) :
    hybridProfile p q e 0 = p := by
  ext j; simp [hybridProfile]

private lemma hybridProfile_full {ι : Type*} {A : ι → Type*}
    (p q : ∀ j : ι, PMF (A j)) {n : ℕ} (e : Fin n ≃ ι) :
    hybridProfile p q e n = q := by
  ext j; simp [hybridProfile, (e.symm j).isLt]

private lemma hybridProfile_succ_eq_update {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (p q : ∀ j : ι, PMF (A j)) {n : ℕ} (e : Fin n ≃ ι) (k : Fin n) :
    hybridProfile p q e (k.1 + 1) =
      Function.update (hybridProfile p q e k.1) (e k) (q (e k)) := by
  funext j
  by_cases hj : j = e k
  · subst hj
    simp [hybridProfile]
  · rw [Function.update_of_ne hj]
    have hne : (e.symm j).1 ≠ k.1 := fun hval ↦
      hj (by simpa using congrArg e (Fin.ext hval))
    have hiff : ((e.symm j).1 < k.1 + 1) ↔ ((e.symm j).1 < k.1) := by
      omega
    simp only [hybridProfile, hiff]

private lemma sum_pi_sub_eq_sum_hybrid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] (p q : ∀ j : ι, PMF (A j))
    (e : Fin (Fintype.card ι) ≃ ι) (f : JointAction A → ℝ) :
    ∑ a : JointAction A, ((PMF.pi q a).toReal - (PMF.pi p a).toReal) * f a =
      ∑ k : Fin (Fintype.card ι), ∑ ai : A (e k),
        ((q (e k) ai).toReal - (p (e k) ai).toReal) *
          ∑ a_neg : OtherAction A (e k),
            (otherPMF (hybridProfile p q e k.1) (e k) a_neg).toReal *
              f (insertAction ai a_neg) := by
  let g : ℕ → ℝ := fun m ↦ ∑ a : JointAction A, (PMF.pi (hybridProfile p q e m) a).toReal * f a
  have htel : g (Fintype.card ι) - g 0 =
      ∑ k : Fin (Fintype.card ι), (g (k.1 + 1) - g k.1) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m) (Fintype.card ι)]
    exact (Finset.sum_range_sub g (Fintype.card ι)).symm
  have hlhs : ∑ a : JointAction A, ((PMF.pi q a).toReal - (PMF.pi p a).toReal) * f a =
      g (Fintype.card ι) - g 0 := by
    simp only [g, hybridProfile_full, hybridProfile_zero, sub_mul, Finset.sum_sub_distrib]
  rw [hlhs, htel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [g]
  have hpk : hybridProfile p q e k.1 (e k) = p (e k) := by simp [hybridProfile]
  rw [hybridProfile_succ_eq_update p q e k,
    sum_jointAction_pi_mul _ (e k) f, sum_jointAction_pi_mul _ (e k) f]
  simp only [Function.update_self, otherPMF_update_self, hpk, ← Finset.sum_sub_distrib, sub_mul]

private lemma sum_subtype_ne_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {g : ι → ℝ} (hg : ∀ j, 0 ≤ g j) :
    ∑ j : {j : ι // j ≠ i}, g j.1 ≤ ∑ j : ι, g j := by
  have heq : ∑ j : {j : ι // j ≠ i}, g j.1 =
      ∑ j ∈ Finset.univ.map (Function.Embedding.subtype fun j ↦ j ≠ i), g j :=
    (Finset.sum_map Finset.univ (Function.Embedding.subtype fun j ↦ j ≠ i) g).symm
  rw [heq]
  exact Finset.sum_le_univ_sum_of_nonneg hg

/-- Nonnegativity of agent $i$'s tilted advantage inner product under `mpgNpgStep` for
nonnegative step size $\eta \ge 0$. -/
theorem sum_mpgNpgStep_mul_marginalAdvFn_nonneg [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A)
    {η : ℝ} (hη : 0 ≤ η) (i : ι) (s : S) :
    0 ≤ ∑ ai : A i, (M.mpgNpgStep η π i s ai).toReal * M.marginalAdvFn i π s ai := by
  let _ : Nonempty (A i) := ⟨(π i s).support_nonempty.choose⟩
  have h := expTiltPMF_expectation_sub_nonneg (p := π i s) (q := M.marginalAdvFn i π s)
    (div_nonneg hη M.one_sub_γ_pos.le)
  simpa only [sub_mul, Finset.sum_sub_distrib, M.sum_policy_mul_marginalAdvFn_eq_zero,
    sub_zero, mpgNpgStep_apply] using h

/-- One-step expected potential improvement lower bound for independent NPG in a Markov
potential game. -/
theorem expectedPotential_mpgNpgStep_sub_ge [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [∀ j, Fintype (A j)] {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ}
    {φ_max : ℝ} (hMPG : M.IsMarkovPotentialGame φ)
    (hφ_nonneg : ∀ s a, 0 ≤ φ s a) (hφ_le : ∀ s a, φ s a ≤ φ_max)
    (π : DecentralizedPolicy ι S A) {η : ℝ} (hη : 0 ≤ η) :
    (1 / (1 - M.γ) -
        Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 3) *
      ∑ s : S, M.stateVisitation (M.mpgNpgStep η π) s *
        ∑ i : ι, ∑ ai : A i,
          (M.mpgNpgStep η π i s ai).toReal * M.marginalAdvFn i π s ai ≤
      M.expectedPotential φ (M.mpgNpgStep η π) - M.expectedPotential φ π := by
  set π' := M.mpgNpgStep η π
  obtain ⟨s₀, _⟩ := M.ρ.support_nonempty
  let a₀ : JointAction A := fun j ↦ (π j s₀).support_nonempty.choose
  have hφ_max_nn : 0 ≤ φ_max := (hφ_nonneg s₀ a₀).trans (hφ_le s₀ a₀)
  have hγ_pos := M.one_sub_γ_pos
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [expectedPotential_def, expectedPotential_def, M.expectedEvalValueFn_sub_eq φ M.ρ π π']
  simp_rw [← stateVisitation_def]
  by_cases hsub : Subsingleton ι
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hup : π' = Function.update π i₀ (π' i₀) := by
      funext j; rw [Subsingleton.elim j i₀, Function.update_self]
    have hpdl := M.expectedEvalValueFn_update_sub_eq φ M.ρ i₀ π (π' i₀)
    have hrhs_eq : 1 / (1 - M.γ) * ∑ s : S, M.stateVisitation π' s * ∑ a : JointAction A,
          ((jointPolicy π' s a).toReal - (jointPolicy π s a).toReal) * M.evalAdvFn φ π s a =
        1 / (1 - M.γ) * ∑ s : S, M.stateVisitation π' s *
          ∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai := by
      simp_rw [stateVisitation_def]
      rw [← M.expectedEvalValueFn_sub_eq φ M.ρ π π', hup, hpdl]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      rw [Fintype.sum_subsingleton _ i₀]
      simp_rw [← M.marginalAdvFn_eq_potential_marginalAdvFn hMPG i₀ π s, sub_mul,
        Finset.sum_sub_distrib, M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero,
        Function.update_self]
    rw [hrhs_eq, sub_mul]
    have hpen_nn : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 3 *
        ∑ s : S, M.stateVisitation π' s *
          ∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hsqrt_pos.le hφ_max_nn) hη)
        (pow_nonneg hγ_pos.le 3))
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (M.stateVisitation_nonneg π' s)
          (Finset.sum_nonneg fun i _ ↦ M.sum_mpgNpgStep_mul_marginalAdvFn_nonneg π hη i s))
    linarith
  · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hstate : ∀ s : S,
        (1 - Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 2) *
          (∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai) ≤
        ∑ a : JointAction A,
          ((jointPolicy π' s a).toReal - (jointPolicy π s a).toReal) * M.evalAdvFn φ π s a := by
      intro s
      let p : ∀ j : ι, PMF (A j) := fun j ↦ π j s
      let q : ∀ j : ι, PMF (A j) := fun j ↦ π' j s
      rw [jointPolicy_def, jointPolicy_def, sum_pi_sub_eq_sum_hybrid p q e (M.evalAdvFn φ π s)]
      let errTerm : Fin (Fintype.card ι) → ℝ := fun k ↦
        ∑ ai : A (e k), ((q (e k) ai).toReal - (p (e k) ai).toReal) *
          (∑ a_neg : OtherAction A (e k),
            ((otherPMF (hybridProfile p q e k.1) (e k) a_neg).toReal -
              (otherPMF p (e k) a_neg).toReal) *
              M.evalAdvFn φ π s (insertAction ai a_neg))
      have hdecomp : (∑ k : Fin (Fintype.card ι), ∑ ai : A (e k),
            ((q (e k) ai).toReal - (p (e k) ai).toReal) *
              ∑ a_neg : OtherAction A (e k),
                (otherPMF (hybridProfile p q e k.1) (e k) a_neg).toReal *
                  M.evalAdvFn φ π s (insertAction ai a_neg)) =
          (∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai) +
            ∑ k : Fin (Fintype.card ι), errTerm k := by
        have hmain : (∑ k : Fin (Fintype.card ι), ∑ ai : A (e k),
              ((q (e k) ai).toReal - (p (e k) ai).toReal) *
                M.evalMarginalAdvFn φ (e k) π s ai) =
            ∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai := by
          rw [Equiv.sum_comp e (fun i ↦ ∑ ai : A i,
            ((q i ai).toReal - (p i ai).toReal) * M.evalMarginalAdvFn φ i π s ai)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [← M.marginalAdvFn_eq_potential_marginalAdvFn hMPG i π s, sub_mul,
            Finset.sum_sub_distrib, p, q, M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero]
        rw [← hmain, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [errTerm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ai _ ↦ ?_
        rw [← mul_add, M.evalMarginalAdvFn_def]
        congr 1
        simp only [p, sub_mul, Finset.sum_sub_distrib, add_sub_cancel]
      rw [hdecomp]
      let u : Fin (Fintype.card ι) → ℝ := fun k ↦ pmfL1Dist (q (e k)) (p (e k))
      let v : Fin (Fintype.card ι) → ℝ := fun k ↦
        pmfL1Dist (otherPMF p (e k)) (otherPMF (hybridProfile p q e k.1) (e k))
      have herr_k : ∀ k : Fin (Fintype.card ι),
          |errTerm k| ≤ (φ_max / (1 - M.γ)) * (u k * v k) := fun k ↦ by
        have hinner : ∀ ai : A (e k),
            |∑ a_neg : OtherAction A (e k),
              ((otherPMF (hybridProfile p q e k.1) (e k) a_neg).toReal -
                (otherPMF p (e k) a_neg).toReal) *
                M.evalAdvFn φ π s (insertAction ai a_neg)| ≤
              (φ_max / (1 - M.γ)) * v k := fun ai ↦ by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ a_neg : OtherAction A (e k),
                |((otherPMF (hybridProfile p q e k.1) (e k) a_neg).toReal -
                  (otherPMF p (e k) a_neg).toReal) *
                  M.evalAdvFn φ π s (insertAction ai a_neg)|
              ≤ ∑ a_neg : OtherAction A (e k),
                  |(otherPMF (hybridProfile p q e k.1) (e k) a_neg).toReal -
                    (otherPMF p (e k) a_neg).toReal| * (φ_max / (1 - M.γ)) := by
                refine Finset.sum_le_sum fun a_neg _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (M.abs_evalAdvFn_le hφ_nonneg hφ_le π s _) (abs_nonneg _)
            _ = (φ_max / (1 - M.γ)) *
                  pmfL1Dist (otherPMF (hybridProfile p q e k.1) (e k)) (otherPMF p (e k)) := by
                rw [← Finset.sum_mul, pmfL1Dist_def, mul_comm]
            _ = (φ_max / (1 - M.γ)) * v k := by rw [pmfL1Dist_comm]
        calc |errTerm k|
            ≤ ∑ ai : A (e k),
                |(q (e k) ai).toReal - (p (e k) ai).toReal| *
                  |∑ a_neg : OtherAction A (e k),
                    ((otherPMF (hybridProfile p q e k.1) (e k) a_neg).toReal -
                      (otherPMF p (e k) a_neg).toReal) *
                      M.evalAdvFn φ π s (insertAction ai a_neg)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ai _ ↦ ?_)
              rw [abs_mul]
          _ ≤ ∑ ai : A (e k),
                |(q (e k) ai).toReal - (p (e k) ai).toReal| * ((φ_max / (1 - M.γ)) * v k) :=
              Finset.sum_le_sum fun ai _ ↦ mul_le_mul_of_nonneg_left (hinner ai) (abs_nonneg _)
          _ = (φ_max / (1 - M.γ)) * (u k * v k) := by
              rw [← Finset.sum_mul, ← pmfL1Dist_def]; ring
      have huv_sum : ∑ k : Fin (Fintype.card ι), u k * v k ≤
          Real.sqrt (Fintype.card ι : ℝ) * (η / (1 - M.γ)) *
            ∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai := by
        set sqn := Real.sqrt (Fintype.card ι : ℝ)
        have hsqn_sq : sqn ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hn_pos.le
        have hamgm : ∀ k : Fin (Fintype.card ι),
            u k * v k ≤ (sqn / 2) * u k ^ 2 + (1 / (2 * sqn)) * v k ^ 2 := fun k ↦ by
          have hsq_nn : 0 ≤ (sqn * u k - v k) ^ 2 := sq_nonneg _
          have hid : (sqn / 2) * u k ^ 2 + (1 / (2 * sqn)) * v k ^ 2 - u k * v k =
              (sqn * u k - v k) ^ 2 / (2 * sqn) := by
            field_simp [hsqrt_pos.ne']; ring
          linarith [div_nonneg hsq_nn (by positivity : (0 : ℝ) ≤ 2 * sqn)]
        have hu_kl : ∀ k : Fin (Fintype.card ι),
            u k ^ 2 ≤ 2 * (pmfKlDiv (q (e k)) (p (e k))).toReal := fun k ↦
          pmfL1Dist_sq_le_two_mul_pmfKlDiv
            (pmfKlDiv_expTiltPMF_ne_top (π (e k) s) (M.marginalAdvFn (e k) π s) (η / (1 - M.γ)))
        have hv_kl : ∀ k : Fin (Fintype.card ι),
            v k ^ 2 ≤ 2 * ∑ j : ι, (pmfKlDiv (p j) (q j)).toReal := fun k ↦ by
          have hsub_kl := toReal_pmfKlDiv_pi_subset_le
            (fun j : {j : ι // j ≠ e k} ↦ p j.1)
            (fun j : {j : ι // j ≠ e k} ↦ q j.1)
            (fun j : {j : ι // j ≠ e k} ↦ hybridProfile p q e k.1 j.1)
            (fun j ↦ by
              dsimp only [hybridProfile]
              split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl)
            (fun j ↦ pmfKlDiv_expTiltPMF_symm_ne_top (π j.1 s)
              (M.marginalAdvFn j.1 π s) (η / (1 - M.γ)))
          have hv_pinsker : v k ^ 2 ≤
              2 * (pmfKlDiv (otherPMF p (e k))
                (otherPMF (hybridProfile p q e k.1) (e k))).toReal := by
            dsimp only [v]
            rw [otherPMF_def, otherPMF_def]
            exact pmfL1Dist_sq_le_two_mul_pmfKlDiv hsub_kl.1
          have hle1 : (pmfKlDiv (otherPMF p (e k))
                (otherPMF (hybridProfile p q e k.1) (e k))).toReal ≤
              ∑ j : ι, (pmfKlDiv (p j) (q j)).toReal := by
            rw [otherPMF_def, otherPMF_def]
            exact hsub_kl.2.trans (sum_subtype_ne_le_sum (e k)
              (g := fun j ↦ (pmfKlDiv (p j) (q j)).toReal) fun _ ↦ ENNReal.toReal_nonneg)
          linarith
        have hsum_u : (sqn / 2) * ∑ k : Fin (Fintype.card ι), u k ^ 2 ≤
            sqn * ∑ i : ι, (pmfKlDiv (q i) (p i)).toReal := by
          calc (sqn / 2) * ∑ k : Fin (Fintype.card ι), u k ^ 2
              ≤ (sqn / 2) * ∑ k : Fin (Fintype.card ι),
                  2 * (pmfKlDiv (q (e k)) (p (e k))).toReal :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hu_kl k)
                  (div_nonneg hsqrt_pos.le zero_le_two)
            _ = sqn * ∑ k : Fin (Fintype.card ι), (pmfKlDiv (q (e k)) (p (e k))).toReal := by
                rw [← Finset.mul_sum]; ring
            _ = sqn * ∑ i : ι, (pmfKlDiv (q i) (p i)).toReal := by
                rw [Equiv.sum_comp e (fun i ↦ (pmfKlDiv (q i) (p i)).toReal)]
        have hsum_v : (1 / (2 * sqn)) * ∑ k : Fin (Fintype.card ι), v k ^ 2 ≤
            sqn * ∑ i : ι, (pmfKlDiv (p i) (q i)).toReal := by
          calc (1 / (2 * sqn)) * ∑ k : Fin (Fintype.card ι), v k ^ 2
              ≤ (1 / (2 * sqn)) * ∑ _k : Fin (Fintype.card ι),
                  (2 * ∑ i : ι, (pmfKlDiv (p i) (q i)).toReal) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hv_kl k)
                  (div_nonneg zero_le_one (by positivity))
            _ = ((Fintype.card ι : ℝ) / sqn) * ∑ i : ι, (pmfKlDiv (p i) (q i)).toReal := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hsqrt_pos.ne']
            _ = sqn * ∑ i : ι, (pmfKlDiv (p i) (q i)).toReal := by
                rw [← hsqn_sq]; field_simp [hsqrt_pos.ne']
        have hjeff : ∀ i : ι,
            (pmfKlDiv (q i) (p i)).toReal + (pmfKlDiv (p i) (q i)).toReal =
              (η / (1 - M.γ)) * ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai := by
          intro i
          have hj := toReal_pmfKlDiv_expTiltPMF_add_symm (π i s) (M.marginalAdvFn i π s)
            (η / (1 - M.γ))
          simpa only [p, q, π', mpgNpgStep_apply, sub_mul, Finset.sum_sub_distrib,
            M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero] using hj
        calc ∑ k : Fin (Fintype.card ι), u k * v k
            ≤ ∑ k : Fin (Fintype.card ι), ((sqn / 2) * u k ^ 2 + (1 / (2 * sqn)) * v k ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ hamgm k
          _ = (sqn / 2) * (∑ k, u k ^ 2) + (1 / (2 * sqn)) * ∑ k, v k ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ sqn * (∑ i : ι, (pmfKlDiv (q i) (p i)).toReal) +
                sqn * ∑ i : ι, (pmfKlDiv (p i) (q i)).toReal := add_le_add hsum_u hsum_v
          _ = sqn * ∑ i : ι, ((pmfKlDiv (q i) (p i)).toReal + (pmfKlDiv (p i) (q i)).toReal) := by
              rw [← mul_add, ← Finset.sum_add_distrib]
          _ = sqn * (η / (1 - M.γ)) *
                ∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai := by
              simp_rw [hjeff, ← Finset.mul_sum, mul_assoc]
      have herr_tot : |∑ k : Fin (Fintype.card ι), errTerm k| ≤
          (Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 2) *
            ∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai := by
        calc |∑ k : Fin (Fintype.card ι), errTerm k|
            ≤ ∑ k : Fin (Fintype.card ι), |errTerm k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin (Fintype.card ι), (φ_max / (1 - M.γ)) * (u k * v k) :=
              Finset.sum_le_sum fun k _ ↦ herr_k k
          _ = (φ_max / (1 - M.γ)) * ∑ k : Fin (Fintype.card ι), u k * v k :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (φ_max / (1 - M.γ)) * (Real.sqrt (Fintype.card ι : ℝ) * (η / (1 - M.γ)) *
                ∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai) :=
              mul_le_mul_of_nonneg_left huv_sum (div_nonneg hφ_max_nn hγ_pos.le)
          _ = (Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 2) *
                ∑ i : ι, ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai := by
              have := M.one_sub_γ_ne_zero; field_simp
      have hneg := neg_abs_le (∑ k : Fin (Fintype.card ι), errTerm k)
      have habs := herr_tot
      linarith
    have hcoeff : 1 / (1 - M.γ) -
        Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 3 =
        (1 / (1 - M.γ)) *
          (1 - Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 2) := by
      have := M.one_sub_γ_ne_zero; field_simp
    rw [hcoeff, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hγ_pos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hstate s) (M.stateVisitation_nonneg π' s)

/-- Monotonicity of the expected potential along an `mpgNpgStep` whenever
$0 \le \eta \le (1 - \gamma)^2 / (\sqrt{n}\,\phi_{\max})$. -/
theorem expectedPotential_mpgNpgStep_ge [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [∀ j, Fintype (A j)] {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ}
    {φ_max : ℝ} (hMPG : M.IsMarkovPotentialGame φ)
    (hφ_nonneg : ∀ s a, 0 ≤ φ s a) (hφ_le : ∀ s a, φ s a ≤ φ_max)
    (π : DecentralizedPolicy ι S A) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη_le : Real.sqrt (Fintype.card ι : ℝ) * φ_max * η ≤ (1 - M.γ) ^ 2) :
    M.expectedPotential φ π ≤ M.expectedPotential φ (M.mpgNpgStep η π) := by
  have hγ_pos := M.one_sub_γ_pos
  have hstep := M.expectedPotential_mpgNpgStep_sub_ge hMPG hφ_nonneg hφ_le π hη₀
  have hfactor : 0 ≤ 1 / (1 - M.γ) -
      Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 3 := by
    have hdiv : Real.sqrt (Fintype.card ι : ℝ) * φ_max * η / (1 - M.γ) ^ 3 ≤
        (1 - M.γ) ^ 2 / (1 - M.γ) ^ 3 :=
      div_le_div_of_nonneg_right hη_le (pow_nonneg hγ_pos.le 3)
    have hid : (1 - M.γ) ^ 2 / (1 - M.γ) ^ 3 = 1 / (1 - M.γ) := by
      have := M.one_sub_γ_ne_zero; field_simp
    linarith
  have hsum_nn : 0 ≤ ∑ s : S, M.stateVisitation (M.mpgNpgStep η π) s *
      ∑ i : ι, ∑ ai : A i,
        (M.mpgNpgStep η π i s ai).toReal * M.marginalAdvFn i π s ai :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (M.stateVisitation_nonneg _ s)
      (Finset.sum_nonneg fun i _ ↦ M.sum_mpgNpgStep_mul_marginalAdvFn_nonneg π hη₀ i s)
  linarith [mul_nonneg hfactor hsum_nn]

/-! ## Auxiliary Statewise Tilted-Advantage Function and Convergence Rate -/

/-- Statewise tilted-advantage sum $f(\pi, s, \alpha) = \sum_{i, a_i} \pi_{i, \alpha}(a_i \mid s)
\bar{A}_i^\pi(s, a_i)$ with tilt parameter $\alpha / (1 - \gamma)$. -/
noncomputable def mpgF [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (s : S) (α : ℝ) : ℝ :=
  ∑ i : ι, ∑ ai : A i,
    (expTiltPMF (π i s) (M.marginalAdvFn i π s) (α / (1 - M.γ)) ai).toReal *
      M.marginalAdvFn i π s ai

/-- Definitional unfolding of `mpgF`. -/
theorem mpgF_def [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (s : S) :
    M.mpgF π s = fun α ↦ ∑ i : ι, ∑ ai : A i,
      (expTiltPMF (π i s) (M.marginalAdvFn i π s) (α / (1 - M.γ)) ai).toReal *
        M.marginalAdvFn i π s ai := (rfl)

/-- Evaluation of `mpgF` at tilt parameter $\alpha$. -/
theorem mpgF_apply [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (s : S) (α : ℝ) :
    M.mpgF π s α = ∑ i : ι, ∑ ai : A i,
      (expTiltPMF (π i s) (M.marginalAdvFn i π s) (α / (1 - M.γ)) ai).toReal *
        M.marginalAdvFn i π s ai := (rfl)

/-- Agreement of `mpgF π s α` with the advantage inner product of `mpgNpgStep α π`. -/
theorem mpgF_eq_sum_mpgNpgStep [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (s : S) (α : ℝ) :
    M.mpgF π s α = ∑ i : ι, ∑ ai : A i,
      (M.mpgNpgStep α π i s ai).toReal * M.marginalAdvFn i π s ai := (rfl)

/-- Infinite-tilt limit $f_\infty(\pi, s) = \sum_{i \in \iota} \max_{a_i} \bar{A}_i^\pi(s, a_i)$
of `mpgF`. -/
noncomputable def mpgFInfty [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, Nonempty (A j)] (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A)
    (s : S) : ℝ :=
  ∑ i : ι, maxActionVal (M.marginalAdvFn i π s)

/-- Definitional unfolding of `mpgFInfty`. -/
theorem mpgFInfty_def [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, Nonempty (A j)] (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A)
    (s : S) :
    M.mpgFInfty π s = ∑ i : ι, maxActionVal (M.marginalAdvFn i π s) := (rfl)

/-- At zero tilt $\alpha = 0$, `mpgF` vanishes because local advantage expectations are zero. -/
@[simp] theorem mpgF_zero [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (s : S) :
    M.mpgF π s 0 = 0 := by
  simp [mpgF_apply, M.sum_policy_mul_marginalAdvFn_eq_zero]

/-- Nonnegativity of `mpgF` for nonnegative tilt $\alpha \ge 0$. -/
theorem mpgF_nonneg [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (s : S) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ M.mpgF π s α :=
  Finset.sum_nonneg fun i _ ↦ M.sum_mpgNpgStep_mul_marginalAdvFn_nonneg π hα i s

private theorem maxActionVal_marginalAdvFn_nonneg [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] (M : StochasticGame ι S A)
    (π : DecentralizedPolicy ι S A) (i : ι) (s : S) :
    0 ≤ maxActionVal (M.marginalAdvFn i π s) := by
  have h := sum_pmf_mul_le_maxActionVal (π i s) (M.marginalAdvFn i π s)
  rwa [M.sum_policy_mul_marginalAdvFn_eq_zero] at h

/-- Nonnegativity of `mpgFInfty`. -/
theorem mpgFInfty_nonneg [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, Nonempty (A j)] (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (s : S) :
    0 ≤ M.mpgFInfty π s :=
  Finset.sum_nonneg fun i _ ↦ M.maxActionVal_marginalAdvFn_nonneg π i s

private lemma tendsto_sum_finset {α β γ : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (I : Finset γ) {f : γ → α → β} {g : γ → β}
    (hf : ∀ i ∈ I, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ I, f i x) l (nhds (∑ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i I hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i I)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- As $\alpha \to +\infty$, `mpgF π s α` converges to `mpgFInfty π s` whenever every agent
places positive probability mass on at least one optimal action at state $s$. -/
theorem tendsto_mpgF_atTop [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, Nonempty (A j)] (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (s : S)
    (hc : ∀ i : ι, 0 < bestActionMass (π i s) (M.marginalAdvFn i π s)) :
    Filter.Tendsto (M.mpgF π s) Filter.atTop (nhds (M.mpgFInfty π s)) := by
  rw [mpgF_def, mpgFInfty_def]
  refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
  have hscale : Filter.Tendsto (fun α : ℝ ↦ α / (1 - M.γ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const M.one_sub_γ_pos
  exact (tendsto_expTiltPMF_expectation_atTop (hc i)).comp hscale

/-- Contraction lower bound relating `mpgF` along `mpgNpgTrajectory` at step size $\alpha > 0$
to `mpgFInfty` in terms of `mpgInfBestActionMass` and `mpgSuboptGap`. -/
theorem mpgF_ge_mpgFInfty_mul [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S]
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] (M : StochasticGame ι S A)
    (π₀ : DecentralizedPolicy ι S A) (η : ℝ) (k : ℕ) (s : S) {α : ℝ} (hα : 0 < α) :
    M.mpgFInfty (M.mpgNpgTrajectory π₀ η k) s *
        (1 - 1 / (M.mpgInfBestActionMass π₀ η *
          (Real.exp (M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k) * α / (1 - M.γ)) - 1) + 1)) ≤
      M.mpgF (M.mpgNpgTrajectory π₀ η k) s α := by
  set π_k := M.mpgNpgTrajectory π₀ η k
  have hα' : 0 < α / (1 - M.γ) := div_pos hα M.one_sub_γ_pos
  rw [mpgFInfty_def, Finset.sum_mul, mpgF_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hstep := expTiltPMF_expectation_sub_ge (π_k i s) (M.marginalAdvFn i π_k s)
    hα'.le (M.mpgInfBestActionMass_nonneg π₀ η)
    (M.mpgInfBestActionMass_le_bestActionMass π₀ η k i s)
    (M.mpgSuboptGap_nonneg π_k) (M.mpgSuboptGap_le_actionSuboptGap π_k i s)
  have hexp_arg : (α / (1 - M.γ)) * M.mpgSuboptGap π_k =
      M.mpgSuboptGap π_k * α / (1 - M.γ) := by ring
  simpa only [M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero, sub_mul,
    Finset.sum_sub_distrib, hexp_arg] using hstep

/-- Single-step bound on `neGap` at iterate $k$ in terms of the one-step expected potential
increase $\Phi^{\pi^{k+1}}(\rho) - \Phi^{\pi^k}(\rho)$, distribution mismatch $M$, optimal
action mass $c$, and iterate suboptimality gap $\delta^k$. -/
theorem neGap_mpgNpgTrajectory_le_potential_diff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hMPG : M.IsMarkovPotentialGame φ)
    (hφ_nonneg : ∀ s a, 0 ≤ φ s a) (hφ_le : ∀ s a, φ s a ≤ φ_max)
    (hφ_max : 0 < φ_max) (hExplor : M.HasExploration)
    (π₀ : DecentralizedPolicy ι S A) {η : ℝ}
    (hη : η = (1 - M.γ) ^ 2 / (2 * Real.sqrt (Fintype.card ι : ℝ) * φ_max))
    (hc : 0 < M.mpgInfBestActionMass π₀ η) {k : ℕ}
    (hδ : 0 < M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k)) :
    M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
      (M.expectedPotential φ (M.mpgNpgTrajectory π₀ η (k + 1)) -
        M.expectedPotential φ (M.mpgNpgTrajectory π₀ η k)) *
        (2 * M.mismatchCoeff *
          (1 + 2 * Real.sqrt (Fintype.card ι : ℝ) * φ_max /
            (M.mpgInfBestActionMass π₀ η *
              M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k) * (1 - M.γ)))) := by
  set π_k := M.mpgNpgTrajectory π₀ η k
  set π_next := M.mpgNpgStep η π_k
  set c := M.mpgInfBestActionMass π₀ η
  set δ_k := M.mpgSuboptGap π_k
  set sqn := Real.sqrt (Fintype.card ι : ℝ)
  have hγ_pos := M.one_sub_γ_pos
  have hγ_ne := M.one_sub_γ_ne_zero
  have hsqn_pos : 0 < sqn := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hm_pos : 0 < M.mismatchCoeff := M.mismatchCoeff_pos hExplor
  have hne_step1 : M.neGap π_k ≤
      1 / (1 - M.γ) * M.mismatchCoeff *
        ∑ s : S, M.stateVisitation π_next s * M.mpgFInfty π_k s := by
    have h1 := M.neGap_le_sum_max_marginalAdvFn π_k
    simp_rw [← maxActionVal_def] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hγ_pos.le)
    rw [Finset.mul_sum, ← Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← mul_assoc, mpgFInfty_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd_le : M.stateVisitation (Function.update π_k i (M.bestResponsePolicy i π_k)) s ≤
        M.mismatchCoeff * M.stateVisitation π_next s := by
      rw [stateVisitation_def]
      exact (M.stateVisitationFrom_le_one M.ρ _ s).trans
        (M.one_le_mismatchCoeff_mul_stateVisitation hExplor π_next s)
    exact mul_le_mul_of_nonneg_right hd_le (M.maxActionVal_marginalAdvFn_nonneg π_k i s)
  set x := δ_k * η / (1 - M.γ)
  have hx_pos : 0 < x := div_pos (mul_pos hδ hη_pos) hγ_pos
  set β := 1 - 1 / (c * (Real.exp x - 1) + 1)
  have hβ_pos : 0 < β := one_sub_inv_exp_pos hc hx_pos
  set K_fac := 1 + 2 * sqn * φ_max / (c * δ_k * (1 - M.γ))
  have hK_fac_nn : 0 ≤ K_fac := by positivity
  have hinv_β_le : 1 / β ≤ K_fac := by
    refine (inv_one_sub_inv_exp_le hc hx_pos).trans_eq ?_
    dsimp only [x, K_fac]
    rw [hη]
    field_simp [hc.ne', hδ.ne', hγ_ne, hsqn_pos.ne', hφ_max.ne']
  have hf_bound : ∀ s : S, M.mpgFInfty π_k s ≤ M.mpgF π_k s η * K_fac := fun s ↦ by
    have hlem := M.mpgF_ge_mpgFInfty_mul π₀ η k s hη_pos
    have hdiv : M.mpgFInfty π_k s ≤ M.mpgF π_k s η * (1 / β) := by
      rw [mul_one_div, le_div_iff₀ hβ_pos]
      exact hlem
    exact hdiv.trans (mul_le_mul_of_nonneg_left hinv_β_le (M.mpgF_nonneg π_k s hη_pos.le))
  have hpot := M.expectedPotential_mpgNpgStep_sub_ge hMPG hφ_nonneg hφ_le π_k hη_pos.le
  have hpref : 1 / (1 - M.γ) - sqn * φ_max * η / (1 - M.γ) ^ 3 = 1 / (2 * (1 - M.γ)) := by
    rw [hη]; field_simp [hγ_ne, hsqn_pos.ne', hφ_max.ne']; ring
  rw [hpref] at hpot
  have hsum_f_le : 1 / (1 - M.γ) * ∑ s : S, M.stateVisitation π_next s * M.mpgF π_k s η ≤
      2 * (M.expectedPotential φ π_next - M.expectedPotential φ π_k) := by
    have htwo : 2 * (1 / (2 * (1 - M.γ))) = 1 / (1 - M.γ) := by
      field_simp [hγ_ne]
    have hmul := mul_le_mul_of_nonneg_left hpot zero_le_two
    rwa [← mul_assoc, htwo] at hmul
  calc M.neGap π_k
      ≤ 1 / (1 - M.γ) * M.mismatchCoeff *
          ∑ s : S, M.stateVisitation π_next s * M.mpgFInfty π_k s := hne_step1
    _ ≤ 1 / (1 - M.γ) * M.mismatchCoeff *
          ∑ s : S, M.stateVisitation π_next s * (M.mpgF π_k s η * K_fac) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hf_bound s) (M.stateVisitation_nonneg π_next s)) ?_
        exact mul_nonneg (div_nonneg zero_le_one hγ_pos.le) hm_pos.le
    _ = (1 / (1 - M.γ) * ∑ s : S, M.stateVisitation π_next s * M.mpgF π_k s η) *
          (M.mismatchCoeff * K_fac) := by
        have hpull : (∑ s : S, M.stateVisitation π_next s * (M.mpgF π_k s η * K_fac)) =
            (∑ s : S, M.stateVisitation π_next s * M.mpgF π_k s η) * K_fac := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull]; ring
    _ ≤ (2 * (M.expectedPotential φ π_next - M.expectedPotential φ π_k)) *
          (M.mismatchCoeff * K_fac) :=
        mul_le_mul_of_nonneg_right hsum_f_le (mul_nonneg hm_pos.le hK_fac_nn)
    _ = (M.expectedPotential φ (M.mpgNpgTrajectory π₀ η (k + 1)) -
          M.expectedPotential φ π_k) * (2 * M.mismatchCoeff * K_fac) := by
        rw [mpgNpgTrajectory_succ]; ring

/-- Ergodic $O(1/K)$ Nash-equilibrium gap convergence bound for independent natural policy
gradient in a Markov potential game. -/
theorem npg_thm [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {M : StochasticGame ι S A} {φ : S → JointAction A → ℝ} {φ_max : ℝ}
    (hMPG : M.IsMarkovPotentialGame φ)
    (hφ_nonneg : ∀ s a, 0 ≤ φ s a) (hφ_le : ∀ s a, φ s a ≤ φ_max)
    (hφ_max : 0 < φ_max) (hExplor : M.HasExploration)
    (π₀ : DecentralizedPolicy ι S A) {K : ℕ} (hK : 1 ≤ K) {η : ℝ}
    (hη : η = (1 - M.γ) ^ 2 / (2 * Real.sqrt (Fintype.card ι : ℝ) * φ_max))
    (hc : 0 < M.mpgInfBestActionMass π₀ η)
    (hδ : 0 < M.mpgMinSuboptGap π₀ η K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
      (2 * M.mismatchCoeff * φ_max / ((K : ℝ) * (1 - M.γ))) *
        (1 + 2 * Real.sqrt (Fintype.card ι : ℝ) * φ_max /
          (M.mpgInfBestActionMass π₀ η * M.mpgMinSuboptGap π₀ η K * (1 - M.γ))) := by
  set c := M.mpgInfBestActionMass π₀ η
  set δ_K := M.mpgMinSuboptGap π₀ η K
  set sqn := Real.sqrt (Fintype.card ι : ℝ)
  set C := 2 * M.mismatchCoeff * (1 + 2 * sqn * φ_max / (c * δ_K * (1 - M.γ)))
  have hγ_pos := M.one_sub_γ_pos
  have hsqn_pos : 0 < sqn := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hm_pos : 0 < M.mismatchCoeff := M.mismatchCoeff_pos hExplor
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hη_le : sqn * φ_max * η ≤ (1 - M.γ) ^ 2 := by
    rw [hη]
    have h1 : sqn * φ_max * ((1 - M.γ) ^ 2 / (2 * sqn * φ_max)) = (1 - M.γ) ^ 2 / 2 := by
      field_simp [hsqn_pos.ne', hφ_max.ne']
    rw [h1]; linarith [sq_nonneg (1 - M.γ)]
  have hC_nn : 0 ≤ C := by positivity
  have hstep_K : ∀ k ∈ Finset.range K,
      M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
        (M.expectedPotential φ (M.mpgNpgTrajectory π₀ η (k + 1)) -
          M.expectedPotential φ (M.mpgNpgTrajectory π₀ η k)) * C := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hδ_le : δ_K ≤ M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k) :=
      M.mpgMinSuboptGap_le_mpgSuboptGap π₀ η hk_lt
    have hδ_k_pos : 0 < M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k) := lt_of_lt_of_le hδ hδ_le
    have hstep := M.neGap_mpgNpgTrajectory_le_potential_diff hMPG hφ_nonneg hφ_le hφ_max
      hExplor π₀ hη hc hδ_k_pos
    have hpot_nn : 0 ≤ M.expectedPotential φ (M.mpgNpgTrajectory π₀ η (k + 1)) -
        M.expectedPotential φ (M.mpgNpgTrajectory π₀ η k) := by
      rw [mpgNpgTrajectory_succ]
      exact sub_nonneg.mpr (M.expectedPotential_mpgNpgStep_ge hMPG hφ_nonneg hφ_le
        (M.mpgNpgTrajectory π₀ η k) hη_pos.le hη_le)
    have hfrac_le : 2 * sqn * φ_max /
          (c * M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k) * (1 - M.γ)) ≤
        2 * sqn * φ_max / (c * δ_K * (1 - M.γ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hc hδ) hγ_pos) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le hc.le) hγ_pos.le
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hpot_nn)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum_le : ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
      (φ_max / (1 - M.γ)) * C := by
    calc ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k)
        ≤ ∑ k ∈ Finset.range K,
            (M.expectedPotential φ (M.mpgNpgTrajectory π₀ η (k + 1)) -
              M.expectedPotential φ (M.mpgNpgTrajectory π₀ η k)) * C :=
          Finset.sum_le_sum hstep_K
      _ = (∑ k ∈ Finset.range K,
            (M.expectedPotential φ (M.mpgNpgTrajectory π₀ η (k + 1)) -
              M.expectedPotential φ (M.mpgNpgTrajectory π₀ η k))) * C :=
          (Finset.sum_mul _ _ _).symm
      _ = (M.expectedPotential φ (M.mpgNpgTrajectory π₀ η K) -
            M.expectedPotential φ (M.mpgNpgTrajectory π₀ η 0)) * C := by
          rw [Finset.sum_range_sub (fun k ↦ M.expectedPotential φ (M.mpgNpgTrajectory π₀ η k)) K]
      _ ≤ (φ_max / (1 - M.γ)) * C := by
          refine mul_le_mul_of_nonneg_right ?_ hC_nn
          linarith [M.expectedPotential_le hφ_le (M.mpgNpgTrajectory π₀ η K),
            M.expectedPotential_nonneg hφ_nonneg (M.mpgNpgTrajectory π₀ η 0)]
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k)
      ≤ (1 / (K : ℝ)) * ((φ_max / (1 - M.γ)) * C) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hK_pos.le)
    _ = (2 * M.mismatchCoeff * φ_max / ((K : ℝ) * (1 - M.γ))) *
          (1 + 2 * sqn * φ_max / (c * δ_K * (1 - M.γ))) := by
        dsimp only [C]
        field_simp [hK_pos.ne', M.one_sub_γ_ne_zero]

end StochasticGame

end Papers.arxiv_2310_09727
