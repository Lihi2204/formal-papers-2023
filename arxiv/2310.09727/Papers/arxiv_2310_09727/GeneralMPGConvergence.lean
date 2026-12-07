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

public import Papers.arxiv_2310_09727.GeneralMPG

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Convergence of Independent Natural Policy Gradient for General Markov Potential Games

This module establishes the asymptotic Nash convergence, single-step potential ascent, ergodic
$O(1 / K)$ Nash-equilibrium gap rate, and $O(1 / \varepsilon)$ iteration complexity of independent
natural policy gradient for general Markov potential games (`thm:gen-mpg`, Appendix C of
`arXiv:2310.09727v2`), under standard Lean axioms:

* Single-step NE-gap bound via expected general potential ascent
  (`StochasticGame.neGap_mpgNpgTrajectory_le_generalPotential_diff`).
* Unconditional asymptotic Nash convergence of `StochasticGame.mpgNpgTrajectory` under
  `IsGeneralMarkovPotentialGame`, uniform exploration, isolated stationary policies, and interior
  initialization (`StochasticGame.exists_nash_tendsto_mpgNpgTrajectory_of_generalMPG`).
* Ergodic $O(1 / K)$ Nash-equilibrium gap guarantee (`StochasticGame.thm_gen_mpg`,
  `StochasticGame.thm_gen_mpg_of_isolated`) and explicit $O(1 / \varepsilon)$ complexity corollary
  (`StochasticGame.exists_isEpsNashPolicy_of_thm_gen_mpg`).
-/

public section

namespace Papers.arxiv_2310_09727

open Filter
open scoped BigOperators Topology

namespace StochasticGame

/-! ## Section 1: Local Helper Lemmas -/

private lemma maxActionVal_marginalAdvFn_nonneg {ι S : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (π : DecentralizedPolicy ι S A) (i : ι) (s : S) :
    0 ≤ maxActionVal (M.marginalAdvFn i π s) := by
  have h := sum_pmf_mul_le_maxActionVal (π i s) (M.marginalAdvFn i π s)
  rwa [M.sum_policy_mul_marginalAdvFn_eq_zero] at h

private lemma abs_policyToReal_sub_le_norm {ι S : Type*} {A : ι → Type*} [Fintype ι] [Fintype S]
    [∀ j, Fintype (A j)] (π₁ π₂ : DecentralizedPolicy ι S A) (i : ι) (s : S) (a : A i) :
    |(π₁ i s a).toReal - (π₂ i s a).toReal| ≤ ‖policyToReal π₁ - policyToReal π₂‖ := by
  have h1 := norm_le_pi_norm ((policyToReal π₁ - policyToReal π₂) i s) a
  have h2 := norm_le_pi_norm ((policyToReal π₁ - policyToReal π₂) i) s
  have h3 := norm_le_pi_norm (policyToReal π₁ - policyToReal π₂) i
  simpa only [Pi.sub_apply, policyToReal_apply, Real.norm_eq_abs] using h1.trans (h2.trans h3)

private lemma expectedGeneralPotential_nonneg {ι S : Type*} {A : ι → Type*} [Fintype S]
    (M : StochasticGame ι S A) {Φ : DecentralizedPolicy ι S A → S → ℝ}
    (h0 : ∀ π' s, 0 ≤ Φ π' s) (π : DecentralizedPolicy ι S A) :
    0 ≤ M.expectedGeneralPotential Φ π := by
  rw [expectedGeneralPotential_def]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (h0 π s)

private lemma expectedGeneralPotential_le {ι S : Type*} {A : ι → Type*} [Fintype S]
    (M : StochasticGame ι S A) {Φ : DecentralizedPolicy ι S A → S → ℝ} {φ_max : ℝ}
    (hle : ∀ π' s, Φ π' s ≤ φ_max / (1 - M.γ)) (π : DecentralizedPolicy ι S A) :
    M.expectedGeneralPotential Φ π ≤ φ_max / (1 - M.γ) := by
  rw [expectedGeneralPotential_def]
  refine (Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (hle π s) ENNReal.toReal_nonneg).trans_eq ?_
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma general_mpg_params_pos {ι S : Type*} {A : ι → Type*} [Fintype ι] [Nonempty ι]
    [Fintype S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (hExplor : M.HasExploration) :
    0 < 1 - M.γ ∧ 1 - M.γ ≠ 0 ∧ 0 < M.mismatchCoeff ∧ 0 < (Fintype.card ι : ℝ) ∧
      0 < (maxActionCard ι A : ℝ) :=
  ⟨M.one_sub_γ_pos, M.one_sub_γ_ne_zero, M.mismatchCoeff_pos hExplor,
    Nat.cast_pos.mpr Fintype.card_pos, by exact_mod_cast one_le_maxActionCard ι A⟩

private theorem isNashPolicy_marginalAdvFn_nonpos {ι S : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] [∀ j, Fintype (A j)]
    {M : StochasticGame ι S A} {π : DecentralizedPolicy ι S A} (hExplor : M.HasExploration)
    (hNash : M.IsNashPolicy π) (i : ι) (s₀ : S) (a₀ : A i) :
    M.marginalAdvFn i π s₀ a₀ ≤ 0 := by
  classical
  rw [hasExploration_def] at hExplor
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
      simp only [π'_i, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ← marginalAdvFn_def,
        M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero]
      simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    · intro s _ hs; simp [π'_i, hs]
    · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
  rw [hpdl, hsum_eq] at hdiff_le
  have hpos : 0 < 1 / (1 - M.γ) * M.stateVisitationFrom M.ρ (Function.update π i π'_i) s₀ :=
    mul_pos (div_pos zero_lt_one M.one_sub_γ_pos)
      (hExplor.stateVisitationFrom_pos (Function.update π i π'_i) s₀)
  by_contra hgt
  push Not at hgt
  linarith [mul_pos hpos hgt]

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

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype S] [Nonempty S] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]

/-! ## Section 2: Single-Step NE-Gap Bound via General Potential Ascent -/

/-- Single-step bound on `neGap` at iterate $k$ in a general Markov potential game in terms of
the one-step expected potential increase $\Phi^{\pi^{k+1}}(\rho) - \Phi^{\pi^k}(\rho)$,
distribution mismatch $M$, number of agents $n$, maximum action cardinality
$\max_i |\mathcal{A}_i|$, optimal action mass $c$, and iterate suboptimality gap $\delta^k$. -/
theorem neGap_mpgNpgTrajectory_le_generalPotential_diff {M : StochasticGame ι S A}
    {Φ : DecentralizedPolicy ι S A → S → ℝ} (hMPG : M.IsGeneralMarkovPotentialGame Φ)
    (hExplor : M.HasExploration) (π₀ : DecentralizedPolicy ι S A) {η : ℝ}
    (hη : η = (1 - M.γ) ^ 2 /
      (4 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ)))
    (hc : 0 < M.mpgInfBestActionMass π₀ η) {k : ℕ}
    (hδ : 0 < M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k)) :
    M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
      (M.expectedGeneralPotential Φ (M.mpgNpgTrajectory π₀ η (k + 1)) -
        M.expectedGeneralPotential Φ (M.mpgNpgTrajectory π₀ η k)) *
        (2 * M.mismatchCoeff *
          (1 + 4 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) /
            (M.mpgInfBestActionMass π₀ η *
              M.mpgSuboptGap (M.mpgNpgTrajectory π₀ η k) * (1 - M.γ)))) := by
  set π_k := M.mpgNpgTrajectory π₀ η k
  set π_next := M.mpgNpgStep η π_k
  set c := M.mpgInfBestActionMass π₀ η
  set δ_k := M.mpgSuboptGap π_k
  obtain ⟨hγ_pos, hγ_ne, hm_pos, hn_pos, hamax_pos⟩ := M.general_mpg_params_pos hExplor
  set n : ℝ := (Fintype.card ι : ℝ)
  set amax : ℝ := (maxActionCard ι A : ℝ)
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hpot := M.expectedGeneralPotential_mpgNpgStep_sub_ge hMPG hExplor π_k hη_pos.le
  have hpref : 1 / (1 - M.γ) -
      2 * M.mismatchCoeff ^ 3 * amax * n * η / (1 - M.γ) ^ 3 = 1 / (2 * (1 - M.γ)) := by
    rw [hη]
    field_simp [hγ_ne, hm_pos.ne', hn_pos.ne', hamax_pos.ne']
    ring
  change (1 / (1 - M.γ) - 2 * M.mismatchCoeff ^ 3 * amax * n * η / (1 - M.γ) ^ 3) *
      ∑ i : ι, ∑ s : S,
        M.stateVisitation (Function.update π_k i (π_next i)) s *
          ∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai ≤
      M.expectedGeneralPotential Φ π_next - M.expectedGeneralPotential Φ π_k at hpot
  rw [hpref] at hpot
  have hsum_f_le : 1 / (1 - M.γ) * ∑ i : ι, ∑ s : S,
        M.stateVisitation (Function.update π_k i (π_next i)) s *
          ∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai ≤
      2 * (M.expectedGeneralPotential Φ π_next - M.expectedGeneralPotential Φ π_k) := by
    have htwo : 2 * (1 / (2 * (1 - M.γ))) = 1 / (1 - M.γ) := by field_simp [hγ_ne]
    have hmul := mul_le_mul_of_nonneg_left hpot zero_le_two
    rwa [← mul_assoc, htwo] at hmul
  set x := δ_k * η / (1 - M.γ)
  have hx_pos : 0 < x := div_pos (mul_pos hδ hη_pos) hγ_pos
  set β := 1 - 1 / (c * (Real.exp x - 1) + 1)
  have hβ_pos : 0 < β := one_sub_inv_exp_pos hc hx_pos
  set K_fac := 1 + 4 * n * M.mismatchCoeff ^ 3 * amax / (c * δ_k * (1 - M.γ))
  have hK_fac_nn : 0 ≤ K_fac := by positivity
  have hinv_β_le : 1 / β ≤ K_fac := by
    refine (inv_one_sub_inv_exp_le hc hx_pos).trans_eq ?_
    dsimp only [x, K_fac]
    rw [hη]
    field_simp [hc.ne', hδ.ne', hγ_ne, hm_pos.ne', hn_pos.ne', hamax_pos.ne']
  have hloc_bound : ∀ (i : ι) (s : S),
      maxActionVal (M.marginalAdvFn i π_k s) ≤
        (∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai) * K_fac := fun i s ↦ by
    have hstep := expTiltPMF_expectation_sub_ge (π_k i s) (M.marginalAdvFn i π_k s)
      (div_pos hη_pos hγ_pos).le (M.mpgInfBestActionMass_nonneg π₀ η)
      (M.mpgInfBestActionMass_le_bestActionMass π₀ η k i s) (M.mpgSuboptGap_nonneg π_k)
      (M.mpgSuboptGap_le_actionSuboptGap π_k i s)
    have hexp_arg : (η / (1 - M.γ)) * δ_k = x := by dsimp [x]; ring
    have hmul_β : maxActionVal (M.marginalAdvFn i π_k s) * β ≤
        ∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai := by
      simpa only [M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero, sub_mul,
        Finset.sum_sub_distrib, hexp_arg, π_next, mpgNpgStep_apply, c, δ_k] using hstep
    have hdiv : maxActionVal (M.marginalAdvFn i π_k s) ≤
        (∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai) * (1 / β) := by
      rw [mul_one_div, le_div_iff₀ hβ_pos]
      exact hmul_β
    exact hdiv.trans (mul_le_mul_of_nonneg_left hinv_β_le
      (M.sum_mpgNpgStep_mul_marginalAdvFn_nonneg π_k hη_pos.le i s))
  calc M.neGap π_k
      ≤ 1 / (1 - M.γ) * ∑ i : ι, ∑ s : S,
          M.stateVisitation (Function.update π_k i (M.bestResponsePolicy i π_k)) s *
            maxActionVal (M.marginalAdvFn i π_k s) := by
        simpa only [maxActionVal_def] using M.neGap_le_sum_max_marginalAdvFn π_k
    _ ≤ 1 / (1 - M.γ) * ∑ i : ι, ∑ s : S,
          (M.mismatchCoeff * M.stateVisitation (Function.update π_k i (π_next i)) s) *
            ((∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai) * K_fac) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦
          ?_) (div_nonneg zero_le_one hγ_pos.le)
        have hd_le : M.stateVisitation (Function.update π_k i (M.bestResponsePolicy i π_k)) s ≤
            M.mismatchCoeff * M.stateVisitation (Function.update π_k i (π_next i)) s := by
          rw [stateVisitation_def]
          exact (M.stateVisitationFrom_le_one M.ρ _ s).trans
            (M.one_le_mismatchCoeff_mul_stateVisitation hExplor _ s)
        exact mul_le_mul hd_le (hloc_bound i s) (M.maxActionVal_marginalAdvFn_nonneg π_k i s)
          (mul_nonneg hm_pos.le (M.stateVisitation_nonneg _ s))
    _ = (1 / (1 - M.γ) * ∑ i : ι, ∑ s : S,
          M.stateVisitation (Function.update π_k i (π_next i)) s *
            ∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai) *
          (M.mismatchCoeff * K_fac) := by
        have hpull : (∑ i : ι, ∑ s : S,
              (M.mismatchCoeff * M.stateVisitation (Function.update π_k i (π_next i)) s) *
                ((∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai) * K_fac)) =
            (∑ i : ι, ∑ s : S,
              M.stateVisitation (Function.update π_k i (π_next i)) s *
                ∑ ai : A i, (π_next i s ai).toReal * M.marginalAdvFn i π_k s ai) *
              (M.mismatchCoeff * K_fac) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull]; ring
    _ ≤ (2 * (M.expectedGeneralPotential Φ π_next - M.expectedGeneralPotential Φ π_k)) *
          (M.mismatchCoeff * K_fac) :=
        mul_le_mul_of_nonneg_right hsum_f_le (mul_nonneg hm_pos.le hK_fac_nn)
    _ = (M.expectedGeneralPotential Φ (M.mpgNpgTrajectory π₀ η (k + 1)) -
          M.expectedGeneralPotential Φ π_k) * (2 * M.mismatchCoeff * K_fac) := by
        rw [mpgNpgTrajectory_succ]; ring

/-! ## Section 3: Unconditional Asymptotic Nash Convergence for General MPGs -/

/-- Unconditional asymptotic convergence of `mpgNpgTrajectory` to a Nash equilibrium policy in a
general Markov potential game under uniform exploration, isolated stationary policies, interior
initialization, and learning rate
$0 < \eta \le (1 - \gamma)^2 / (4 n M^3 \max_i |\mathcal{A}_i|)$. -/
theorem exists_nash_tendsto_mpgNpgTrajectory_of_generalMPG {M : StochasticGame ι S A}
    {Φ : DecentralizedPolicy ι S A → S → ℝ} {φ_max : ℝ}
    (hMPG : M.IsGeneralMarkovPotentialGame Φ)
    (hΦ_le : ∀ π' s, Φ π' s ≤ φ_max / (1 - M.γ)) (hExplor : M.HasExploration)
    (hIso : M.HasIsolatedStationaryPolicies) {π₀ : DecentralizedPolicy ι S A}
    (hπ₀ : IsInteriorPolicy π₀) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ (1 - M.γ) ^ 2 /
      (4 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ))) :
    ∃ π_inf : DecentralizedPolicy ι S A,
      M.IsNashPolicy π_inf ∧
        Filter.Tendsto (fun k : ℕ ↦ policyToReal (M.mpgNpgTrajectory π₀ η k))
          Filter.atTop (nhds (policyToReal π_inf)) := by
  set π_seq : ℕ → DecentralizedPolicy ι S A := M.mpgNpgTrajectory π₀ η
  set x : ℕ → ∀ i : ι, S → A i → ℝ := fun k ↦ policyToReal (π_seq k)
  obtain ⟨hγ_pos, hγ_ne, hm_pos, hn_pos, hamax_pos⟩ := M.general_mpg_params_pos hExplor
  set n : ℝ := (Fintype.card ι : ℝ)
  set amax : ℝ := (maxActionCard ι A : ℝ)
  -- Step 1: Potential ascent, convergence of expected potential, and vanishing advantage inner
  -- products along the trajectory.
  have hη_prod_le : 2 * M.mismatchCoeff ^ 3 * amax * n * η ≤ (1 - M.γ) ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hη_le
      (by positivity : 0 ≤ 2 * M.mismatchCoeff ^ 3 * amax * n)
    have hrhs : 2 * M.mismatchCoeff ^ 3 * amax * n *
        ((1 - M.γ) ^ 2 / (4 * n * M.mismatchCoeff ^ 3 * amax)) = (1 - M.γ) ^ 2 / 2 := by
      field_simp [hm_pos.ne', hn_pos.ne', hamax_pos.ne']
      ring
    linarith
  have hpref_ge : 1 / (2 * (1 - M.γ)) ≤
      1 / (1 - M.γ) - 2 * M.mismatchCoeff ^ 3 * amax * n * η / (1 - M.γ) ^ 3 := by
    have hdiv : 2 * M.mismatchCoeff ^ 3 * amax * n * η / (1 - M.γ) ^ 3 ≤
        ((1 - M.γ) ^ 2 / 2) / (1 - M.γ) ^ 3 :=
      div_le_div_of_nonneg_right hη_prod_le (pow_nonneg hγ_pos.le 3)
    have hid : 1 / (1 - M.γ) - ((1 - M.γ) ^ 2 / 2) / (1 - M.γ) ^ 3 = 1 / (2 * (1 - M.γ)) := by
      field_simp [hγ_ne]; ring
    linarith
  let imp : ℕ → ι → S → ℝ := fun k i s ↦
    ∑ ai : A i, (π_seq (k + 1) i s ai).toReal * M.marginalAdvFn i (π_seq k) s ai
  have himp_nn : ∀ k i s, 0 ≤ imp k i s := fun k i s ↦ by
    dsimp only [imp, π_seq]; rw [mpgNpgTrajectory_succ]
    exact M.sum_mpgNpgStep_mul_marginalAdvFn_nonneg (π_seq k) hη_pos.le i s
  have hpot_step : ∀ k : ℕ, ∀ (i : ι) (s : S),
      imp k i s ≤ (2 * (1 - M.γ) * M.mismatchCoeff) *
        (M.expectedGeneralPotential Φ (π_seq (k + 1)) -
          M.expectedGeneralPotential Φ (π_seq k)) := by
    intro k i s
    have hasc := M.expectedGeneralPotential_mpgNpgStep_sub_ge hMPG hExplor (π_seq k) hη_pos.le
    have hasc_imp :
        (1 / (1 - M.γ) - 2 * M.mismatchCoeff ^ 3 * amax * n * η / (1 - M.γ) ^ 3) *
          ∑ j : ι, ∑ s' : S,
            M.stateVisitation (Function.update (π_seq k) j (π_seq (k + 1) j)) s' * imp k j s' ≤
        M.expectedGeneralPotential Φ (π_seq (k + 1)) -
          M.expectedGeneralPotential Φ (π_seq k) := by
      simpa only [π_seq, mpgNpgTrajectory_succ, imp, amax, n] using hasc
    have hsum_nn : 0 ≤ ∑ j : ι, ∑ s' : S,
        M.stateVisitation (Function.update (π_seq k) j (π_seq (k + 1) j)) s' * imp k j s' :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s' _ ↦
        mul_nonneg (M.stateVisitation_nonneg _ s') (himp_nn k j s')
    have hasc' : (1 / (2 * (1 - M.γ))) *
        ∑ j : ι, ∑ s' : S,
          M.stateVisitation (Function.update (π_seq k) j (π_seq (k + 1) j)) s' * imp k j s' ≤
        M.expectedGeneralPotential Φ (π_seq (k + 1)) -
          M.expectedGeneralPotential Φ (π_seq k) :=
      (mul_le_mul_of_nonneg_right hpref_ge hsum_nn).trans hasc_imp
    have hvis_ge : (1 / M.mismatchCoeff) * imp k i s ≤
        ∑ j : ι, ∑ s' : S,
          M.stateVisitation (Function.update (π_seq k) j (π_seq (k + 1) j)) s' * imp k j s' := by
      have hsingle_s : M.stateVisitation (Function.update (π_seq k) i (π_seq (k + 1) i)) s *
            imp k i s ≤
          ∑ s' : S,
            M.stateVisitation (Function.update (π_seq k) i (π_seq (k + 1) i)) s' * imp k i s' :=
        Finset.single_le_sum (fun s' _ ↦ mul_nonneg (M.stateVisitation_nonneg _ s')
          (himp_nn k i s')) (Finset.mem_univ s)
      have hsingle_i : (∑ s' : S,
            M.stateVisitation (Function.update (π_seq k) i (π_seq (k + 1) i)) s' * imp k i s') ≤
          ∑ j : ι, ∑ s' : S,
            M.stateVisitation (Function.update (π_seq k) j (π_seq (k + 1) j)) s' * imp k j s' :=
        Finset.single_le_sum
          (f := fun j : ι ↦ ∑ s' : S,
            M.stateVisitation (Function.update (π_seq k) j (π_seq (k + 1) j)) s' * imp k j s')
          (fun j _ ↦ Finset.sum_nonneg fun s' _ ↦
            mul_nonneg (M.stateVisitation_nonneg _ s') (himp_nn k j s')) (Finset.mem_univ i)
      have hd_lb : 1 / M.mismatchCoeff ≤
          M.stateVisitation (Function.update (π_seq k) i (π_seq (k + 1) i)) s :=
        (div_le_iff₀' hm_pos).mpr (M.one_le_mismatchCoeff_mul_stateVisitation hExplor _ s)
      exact ((mul_le_mul_of_nonneg_right hd_lb (himp_nn k i s)).trans hsingle_s).trans hsingle_i
    have hcomb : (1 / (2 * (1 - M.γ) * M.mismatchCoeff)) * imp k i s ≤
        M.expectedGeneralPotential Φ (π_seq (k + 1)) -
          M.expectedGeneralPotential Φ (π_seq k) := by
      have hmul := mul_le_mul_of_nonneg_left hvis_ge
        (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 - M.γ)))
      have hid : (1 / (2 * (1 - M.γ))) * ((1 / M.mismatchCoeff) * imp k i s) =
          (1 / (2 * (1 - M.γ) * M.mismatchCoeff)) * imp k i s := by
        field_simp [hγ_ne, hm_pos.ne']
      exact (hid ▸ hmul).trans hasc'
    have hmul2 := mul_le_mul_of_nonneg_left hcomb
      (by positivity : 0 ≤ 2 * (1 - M.γ) * M.mismatchCoeff)
    have hcancel : (2 * (1 - M.γ) * M.mismatchCoeff) *
        ((1 / (2 * (1 - M.γ) * M.mismatchCoeff)) * imp k i s) = imp k i s := by
      field_simp [hγ_ne, hm_pos.ne']
    rwa [hcancel] at hmul2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hpot_mono : Monotone (fun k ↦ M.expectedGeneralPotential Φ (π_seq k)) :=
    monotone_nat_of_le_succ fun k ↦ by
      have h0 : 0 ≤ (2 * (1 - M.γ) * M.mismatchCoeff) *
          (M.expectedGeneralPotential Φ (π_seq (k + 1)) -
            M.expectedGeneralPotential Φ (π_seq k)) :=
        (himp_nn k i₀ s₀).trans (hpot_step k i₀ s₀)
      have hpos_c : 0 < 2 * (1 - M.γ) * M.mismatchCoeff := by positivity
      nlinarith
  have hpot_bdd : BddAbove (Set.range fun k ↦ M.expectedGeneralPotential Φ (π_seq k)) :=
    ⟨φ_max / (1 - M.γ), by
      rintro _ ⟨k, rfl⟩; exact M.expectedGeneralPotential_le hΦ_le (π_seq k)⟩
  have hpot_tend : Filter.Tendsto (fun k ↦ M.expectedGeneralPotential Φ (π_seq k)) Filter.atTop
      (nhds (⨆ k, M.expectedGeneralPotential Φ (π_seq k))) :=
    tendsto_atTop_ciSup hpot_mono hpot_bdd
  have hpot_diff_zero : Filter.Tendsto
      (fun k ↦ M.expectedGeneralPotential Φ (π_seq (k + 1)) -
        M.expectedGeneralPotential Φ (π_seq k)) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hpot_tend).sub hpot_tend
  have himp_zero : ∀ i s, Filter.Tendsto (fun k ↦ imp k i s) Filter.atTop (nhds 0) :=
    fun i s ↦ squeeze_zero (fun k ↦ himp_nn k i s) (fun k ↦ hpot_step k i s)
      (by simpa using hpot_diff_zero.const_mul (2 * (1 - M.γ) * M.mismatchCoeff))
  -- Step 2: Consecutive policy iterates satisfy dist(x_{k+1}, x_k) → 0.
  have hstep_dist : Filter.Tendsto (fun k ↦ dist (x (k + 1)) (x k)) Filter.atTop (nhds 0) := by
    have hcoord_diff : Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun s ↦
        tendsto_pi_nhds.mpr fun ai ↦ ?_
      rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ k : ℕ, ‖(x (k + 1) - x k) i s ai - 0‖ ≤
          Real.sqrt ((η / (1 - M.γ)) * imp k i s) := fun k ↦ by
        simp only [sub_zero, Pi.sub_apply, x, policyToReal_apply, Real.norm_eq_abs]
        have h1 : |(π_seq (k + 1) i s ai).toReal - (π_seq k i s ai).toReal| ≤
            pmfL1Dist (π_seq (k + 1) i s) (π_seq k i s) := by
          rw [pmfL1Dist_def]
          exact Finset.single_le_sum
            (f := fun a : A i ↦ |(π_seq (k + 1) i s a).toReal - (π_seq k i s a).toReal|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ai)
        have h2 : pmfL1Dist (π_seq (k + 1) i s) (π_seq k i s) ^ 2 ≤
            (η / (1 - M.γ)) * imp k i s := by
          have hp := pmfL1Dist_expTiltPMF_sq_le (π_seq k i s)
            (M.marginalAdvFn i (π_seq k) s) (η / (1 - M.γ))
          simpa only [π_seq, mpgNpgTrajectory_succ, mpgNpgStep_apply, sub_mul,
            Finset.sum_sub_distrib, M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero, imp] using hp
        exact h1.trans (Real.le_sqrt_of_sq_le h2)
      have hsqrt_zero : Filter.Tendsto (fun k ↦ Real.sqrt ((η / (1 - M.γ)) * imp k i s))
          Filter.atTop (nhds 0) := by
        have hmul_zero : Filter.Tendsto (fun k ↦ (η / (1 - M.γ)) * imp k i s)
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using (himp_zero i s).const_mul (η / (1 - M.γ))
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp hmul_zero
        simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsqrt_zero
    have hnorm_zero : Filter.Tendsto (fun k ↦ ‖x (k + 1) - x k‖) Filter.atTop (nhds 0) := by
      have hcomp := (continuous_norm.tendsto (0 : ∀ i : ι, S → A i → ℝ)).comp hcoord_diff
      simpa only [Function.comp_def, norm_zero] using hcomp
    simpa only [dist_eq_norm] using hnorm_zero
  -- Step 3: Ostrowski ω-limit connectedness and isolated stationarity give convergence to π_inf.
  let K_simp : Set (∀ i : ι, S → A i → ℝ) := Set.range (@policyToReal ι S A)
  have hxK : ∀ k : ℕ, x k ∈ K_simp := fun k ↦ ⟨π_seq k, rfl⟩
  have hK_comp : IsCompact K_simp := isCompact_range_policyToReal
  have hΩ_sub : omegaLimitSet x ⊆ K_simp :=
    (isCompact_and_nonempty_omegaLimitSet hK_comp hxK).1
  have hΩ_stat : ∀ y ∈ omegaLimitSet x,
      ∃ π_star : DecentralizedPolicy ι S A,
        policyToReal π_star = y ∧ M.IsStationaryPolicy π_star := by
    intro y hy
    obtain ⟨π_star, rfl⟩ := hΩ_sub hy
    obtain ⟨ψ, hψ_mono, hψ_tend⟩ := (mem_omegaLimitSet_iff.mp hy).tendsto_subseq
    have hstep_sub : Filter.Tendsto (fun m ↦ dist (x (ψ m + 1)) (x (ψ m)))
        Filter.atTop (nhds 0) := hstep_dist.comp hψ_mono.tendsto_atTop
    have hnext_tend1 : Filter.Tendsto (fun m ↦ x (ψ m + 1)) Filter.atTop
        (nhds (policyToReal π_star)) := by
      rw [tendsto_iff_dist_tendsto_zero] at hψ_tend ⊢
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun m ↦ dist_triangle (x (ψ m + 1)) (x (ψ m)) (policyToReal π_star)) ?_
      simpa using hstep_sub.add hψ_tend
    have hnext_tend2 : Filter.Tendsto (fun m ↦ x (ψ m + 1)) Filter.atTop
        (nhds (policyToReal (M.mpgNpgStep η π_star))) := by
      simpa only [x, π_seq, mpgNpgTrajectory_succ] using
        M.tendsto_mpgNpgStep_of_tendsto_policyToReal η hψ_tend
    have heq_real : policyToReal (M.mpgNpgStep η π_star) = policyToReal π_star :=
      tendsto_nhds_unique hnext_tend2 hnext_tend1
    exact ⟨π_star, rfl, (M.isStationaryPolicy_iff_mpgNpgStep_eq_self π_star hη_pos.ne').mpr
      (policyToReal_injective heq_real)⟩
  have hΩ_iso : ∀ y ∈ omegaLimitSet x,
      ∃ ε > 0, ∀ z ∈ omegaLimitSet x, dist z y < ε → z = y := by
    intro y hy
    obtain ⟨π_y, rfl, hstat_y⟩ := hΩ_stat y hy
    obtain ⟨ε, hε, hiso_y⟩ := hasIsolatedStationaryPolicies_iff.mp hIso π_y hstat_y
    refine ⟨ε, hε, fun z hz hdist ↦ ?_⟩
    obtain ⟨π_z, rfl, hstat_z⟩ := hΩ_stat z hz
    congr 1
    refine hiso_y π_z hstat_z fun i s a ↦ ?_
    refine (abs_policyToReal_sub_le_norm π_z π_y i s a).trans_lt ?_
    rwa [← dist_eq_norm]
  obtain ⟨y_inf, hy_inf_K, hTendsto⟩ :=
    exists_tendsto_of_isolated_omegaLimitSet hK_comp hxK hstep_dist hΩ_iso
  obtain ⟨π_inf, rfl⟩ := hy_inf_K
  have hStat_inf : M.IsStationaryPolicy π_inf := by
    have hnext1 : Filter.Tendsto (fun k ↦ x (k + 1)) Filter.atTop (nhds (policyToReal π_inf)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hTendsto
    have hnext2 : Filter.Tendsto (fun k ↦ x (k + 1)) Filter.atTop
        (nhds (policyToReal (M.mpgNpgStep η π_inf))) := by
      simpa only [x, π_seq, mpgNpgTrajectory_succ] using
        M.tendsto_mpgNpgStep_of_tendsto_policyToReal η hTendsto
    exact (M.isStationaryPolicy_iff_mpgNpgStep_eq_self π_inf hη_pos.ne').mpr
      (policyToReal_injective (tendsto_nhds_unique hnext2 hnext1))
  -- Step 4: Nash optimality of π_inf via exponential amplification of any positive advantage.
  refine ⟨π_inf, ?_, hTendsto⟩
  by_contra hNotNash
  have hneGap_pos : 0 < M.neGap π_inf := lt_of_le_of_ne (M.neGap_nonneg π_inf)
    (Ne.symm (mt (M.isNashPolicy_iff_neGap_eq_zero π_inf).mpr hNotNash))
  have hex_pos_adv : ∃ (i : ι) (s : S) (a_star : A i), 0 < M.marginalAdvFn i π_inf s a_star := by
    by_contra! hall_le
    have hle := M.neGap_le_sum_max_marginalAdvFn π_inf
    have hsum_np : ∑ i : ι, ∑ s : S,
        M.stateVisitation (Function.update π_inf i (M.bestResponsePolicy i π_inf)) s *
          Finset.univ.sup' Finset.univ_nonempty (M.marginalAdvFn i π_inf s) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun s _ ↦
        mul_nonpos_of_nonneg_of_nonpos (M.stateVisitation_nonneg _ s)
          ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun a _ ↦ hall_le i s a)
    have hrhs_np : 1 / (1 - M.γ) * ∑ i : ι, ∑ s : S,
        M.stateVisitation (Function.update π_inf i (M.bestResponsePolicy i π_inf)) s *
          Finset.univ.sup' Finset.univ_nonempty (M.marginalAdvFn i π_inf s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hγ_pos.le) hsum_np
    linarith
  obtain ⟨i, s, a_star, ha_star_pos⟩ := hex_pos_adv
  set ε : ℝ := M.marginalAdvFn i π_inf s a_star / 2
  have hε_pos : 0 < ε := half_pos ha_star_pos
  set α : ℝ := η / (1 - M.γ)
  have hα_pos : 0 < α := div_pos hη_pos hγ_pos
  have hev_adv : ∀ᶠ k in Filter.atTop, ε ≤ M.marginalAdvFn i (π_seq k) s a_star := by
    have ht := M.tendsto_marginalAdvFn_of_tendsto_policyToReal i hTendsto s a_star
    exact (ht.eventually (Ioi_mem_nhds (half_lt_self ha_star_pos))).mono fun _ hk ↦ hk.le
  have hZ_lim : Filter.Tendsto
      (fun k ↦ expTiltNorm (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α)
      Filter.atTop (nhds 1) := by
    have hterm_lim : ∀ a : A i,
        (π_inf i s a).toReal * Real.exp (α * M.marginalAdvFn i π_inf s a) =
          (π_inf i s a).toReal := fun a ↦ by
      rcases mul_eq_zero.mp (isStationaryPolicy_iff.mp hStat_inf i s a) with hpa | hqa
      · simp [hpa]
      · simp [hqa]
    have hsum1 : ∑ a : A i,
        (π_inf i s a).toReal * Real.exp (α * M.marginalAdvFn i π_inf s a) = 1 := by
      simp_rw [hterm_lim]; exact PMF.sum_toReal_eq_one (π_inf i s)
    rw [← hsum1]
    simp_rw [expTiltNorm_def]
    refine tendsto_finsetSum Finset.univ fun a _ ↦ ?_
    have hp_a : Filter.Tendsto (fun k ↦ (π_seq k i s a).toReal) Filter.atTop
        (nhds (π_inf i s a).toReal) := by
      have ht1 := ((continuous_apply i).tendsto (policyToReal π_inf)).comp hTendsto
      have ht2 := ((continuous_apply s).tendsto (policyToReal π_inf i)).comp ht1
      have ht3 := ((continuous_apply a).tendsto (policyToReal π_inf i s)).comp ht2
      simpa only [Function.comp_def, x, policyToReal_apply] using ht3
    exact hp_a.mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul (M.tendsto_marginalAdvFn_of_tendsto_policyToReal i hTendsto s a)))
  set r : ℝ := Real.exp (α * (ε / 2))
  have hr_gt_one : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  have hev_Z : ∀ᶠ k in Filter.atTop,
      expTiltNorm (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α ≤ r :=
    (hZ_lim.eventually (Iio_mem_nhds hr_gt_one)).mono fun _ hk ↦ hk.le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_adv.and hev_Z)
  have hratio_step : ∀ k ≥ N,
      (π_seq k i s a_star).toReal * r ≤ (π_seq (k + 1) i s a_star).toReal := by
    intro k hk
    obtain ⟨hadv_k, hZ_k⟩ := hN k hk
    have hZ_pos := expTiltNorm_pos (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α
    have hexp_ge : r * r ≤ Real.exp (α * M.marginalAdvFn i (π_seq k) s a_star) := by
      have hrr : r * r = Real.exp (α * ε) := by
        dsimp [r]; rw [← Real.exp_add]; congr 1; ring
      rw [hrr]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hadv_k hα_pos.le)
    have hstep_eq : (π_seq (k + 1) i s a_star).toReal =
        (π_seq k i s a_star).toReal *
          Real.exp (α * M.marginalAdvFn i (π_seq k) s a_star) /
          expTiltNorm (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α := by
      dsimp only [π_seq, α]
      rw [mpgNpgTrajectory_succ, mpgNpgStep_apply, toReal_expTiltPMF_apply, expTiltWeight_def]
    rw [hstep_eq, le_div_iff₀ hZ_pos]
    have h1 : (π_seq k i s a_star).toReal * r *
        expTiltNorm (π_seq k i s) (M.marginalAdvFn i (π_seq k) s) α ≤
        (π_seq k i s a_star).toReal * r * r :=
      mul_le_mul_of_nonneg_left hZ_k (mul_nonneg ENNReal.toReal_nonneg (by positivity))
    have h2 : (π_seq k i s a_star).toReal * (r * r) ≤
        (π_seq k i s a_star).toReal * Real.exp (α * M.marginalAdvFn i (π_seq k) s a_star) :=
      mul_le_mul_of_nonneg_left hexp_ge ENNReal.toReal_nonneg
    linarith
  have hpow_ge : ∀ m : ℕ,
      (π_seq N i s a_star).toReal * r ^ m ≤ (π_seq (N + m) i s a_star).toReal := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (π_seq N i s a_star).toReal * r ^ (m + 1)
          = ((π_seq N i s a_star).toReal * r ^ m) * r := by rw [pow_succ, mul_assoc]
        _ ≤ (π_seq (N + m) i s a_star).toReal * r :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ (π_seq (N + (m + 1)) i s a_star).toReal := by
            simpa only [Nat.add_assoc] using hratio_step (N + m) (Nat.le_add_right N m)
  have hpN_pos : 0 < (π_seq N i s a_star).toReal :=
    isInteriorPolicy_iff.mp (M.isInteriorPolicy_mpgNpgTrajectory hπ₀ η N) i s a_star
  have hgrow : Filter.Tendsto (fun m : ℕ ↦ (π_seq N i s a_star).toReal * r ^ m)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hpN_pos (tendsto_pow_atTop_atTop_of_one_lt hr_gt_one)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hgrow.eventually_gt_atTop 1)
  have hgt1 : 1 < (π_seq (N + m) i s a_star).toReal := (hm m le_rfl).trans_le (hpow_ge m)
  have hle1 : (π_seq (N + m) i s a_star).toReal ≤ 1 :=
    (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a_star)).trans_eq
      (PMF.sum_toReal_eq_one (π_seq (N + m) i s))
  linarith

/-! ## Section 4: Ergodic $O(1/K)$ Rate and $O(1/\varepsilon)$ Complexity (`thm:gen-mpg`) -/

/-- Ergodic $O(1 / K)$ Nash-equilibrium gap convergence bound (`thm:gen-mpg`) for independent
natural policy gradient in a general Markov potential game under `HasAsymptoticSuboptGap`,
replacing $\sqrt{n}$ by $4 n M^3 \max_i |\mathcal{A}_i|$. -/
theorem thm_gen_mpg {M : StochasticGame ι S A} {Φ : DecentralizedPolicy ι S A → S → ℝ}
    {φ_max : ℝ} (hMPG : M.IsGeneralMarkovPotentialGame Φ)
    (hΦ_nonneg : ∀ π' s, 0 ≤ Φ π' s) (hΦ_le : ∀ π' s, Φ π' s ≤ φ_max / (1 - M.γ))
    (hExplor : M.HasExploration) {π₀ : DecentralizedPolicy ι S A} {η δ_star : ℝ}
    (hη : η = (1 - M.γ) ^ 2 /
      (4 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ)))
    (hc : 0 < M.mpgInfBestActionMass π₀ η) (hLim : M.HasAsymptoticSuboptGap π₀ η δ_star) :
    ∃ K' : ℕ, ∀ {K : ℕ}, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
        (2 * M.mismatchCoeff * φ_max / ((K : ℝ) * (1 - M.γ))) *
          (1 + 8 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) /
            (M.mpgInfBestActionMass π₀ η * δ_star * (1 - M.γ)) +
            (K' : ℝ) / (2 * M.mismatchCoeff)) := by
  have hδ_star : 0 < δ_star := (hasAsymptoticSuboptGap_iff.mp hLim).1
  obtain ⟨K', hK'⟩ := hLim.exists_threshold_ge_half
  refine ⟨K', ?_⟩
  intro K hK
  set π_seq : ℕ → DecentralizedPolicy ι S A := M.mpgNpgTrajectory π₀ η
  set c : ℝ := M.mpgInfBestActionMass π₀ η
  obtain ⟨hγ_pos, hγ_ne, hm_pos, hn_pos, hamax_pos⟩ := M.general_mpg_params_pos hExplor
  set n : ℝ := (Fintype.card ι : ℝ)
  set amax : ℝ := (maxActionCard ι A : ℝ)
  set C : ℝ := 2 * M.mismatchCoeff *
    (1 + 8 * n * M.mismatchCoeff ^ 3 * amax / (c * δ_star * (1 - M.γ)))
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hφ_max_nn : 0 ≤ φ_max := by
    have h0le : 0 ≤ φ_max / (1 - M.γ) := (hΦ_nonneg π₀ s₀).trans (hΦ_le π₀ s₀)
    simpa only [div_mul_cancel₀ _ hγ_ne] using mul_nonneg h0le hγ_pos.le
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hη_le : 2 * M.mismatchCoeff ^ 3 * amax * n * η ≤ (1 - M.γ) ^ 2 := by
    rw [hη]
    have h1 : 2 * M.mismatchCoeff ^ 3 * amax * n *
        ((1 - M.γ) ^ 2 / (4 * n * M.mismatchCoeff ^ 3 * amax)) = (1 - M.γ) ^ 2 / 2 := by
      field_simp [hm_pos.ne', hn_pos.ne', hamax_pos.ne']
      ring
    rw [h1]; linarith [sq_nonneg (1 - M.γ)]
  have hC_nn : 0 ≤ C := by positivity
  have hsum_bound : ∑ k ∈ Finset.range K, M.neGap (π_seq k) ≤
      (φ_max / (1 - M.γ)) * C + (K' : ℝ) * (φ_max / (1 - M.γ)) := by
    by_cases hKK' : K ≤ K'
    · have h1 : ∑ k ∈ Finset.range K, M.neGap (π_seq k) ≤ (K : ℝ) * (φ_max / (1 - M.γ)) := by
        calc ∑ k ∈ Finset.range K, M.neGap (π_seq k)
            ≤ ∑ _k ∈ Finset.range K, (φ_max / (1 - M.γ)) :=
              Finset.sum_le_sum fun k _ ↦
                M.neGap_le_general_potential_bound hMPG hΦ_nonneg hΦ_le (π_seq k)
          _ = (K : ℝ) * (φ_max / (1 - M.γ)) := by simp
      have h2 : (K : ℝ) * (φ_max / (1 - M.γ)) ≤ (K' : ℝ) * (φ_max / (1 - M.γ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKK') (div_nonneg hφ_max_nn hγ_pos.le)
      have h3 : 0 ≤ (φ_max / (1 - M.γ)) * C :=
        mul_nonneg (div_nonneg hφ_max_nn hγ_pos.le) hC_nn
      linarith
    · have hK'_le : K' ≤ K := Nat.le_of_not_le hKK'
      have hsplit : K = K' + (K - K') := (Nat.add_sub_of_le hK'_le).symm
      rw [hsplit, Finset.sum_range_add]
      have hhead : ∑ k ∈ Finset.range K', M.neGap (π_seq k) ≤
          (K' : ℝ) * (φ_max / (1 - M.γ)) := by
        calc ∑ k ∈ Finset.range K', M.neGap (π_seq k)
            ≤ ∑ _k ∈ Finset.range K', (φ_max / (1 - M.γ)) :=
              Finset.sum_le_sum fun k _ ↦
                M.neGap_le_general_potential_bound hMPG hΦ_nonneg hΦ_le (π_seq k)
          _ = (K' : ℝ) * (φ_max / (1 - M.γ)) := by simp
      have htail_term : ∀ m ∈ Finset.range (K - K'),
          M.neGap (π_seq (K' + m)) ≤
            (M.expectedGeneralPotential Φ (π_seq (K' + m + 1)) -
              M.expectedGeneralPotential Φ (π_seq (K' + m))) * C := by
        intro m _
        set k := K' + m
        have hk_ge : K' ≤ k := Nat.le_add_right K' m
        have hδ_half : δ_star / 2 ≤ M.mpgSuboptGap (π_seq k) := hK' k hk_ge
        have hδ_k_pos : 0 < M.mpgSuboptGap (π_seq k) :=
          lt_of_lt_of_le (half_pos hδ_star) hδ_half
        have hstep := M.neGap_mpgNpgTrajectory_le_generalPotential_diff hMPG hExplor π₀ hη hc
          hδ_k_pos
        have hpot_nn : 0 ≤ M.expectedGeneralPotential Φ (π_seq (k + 1)) -
            M.expectedGeneralPotential Φ (π_seq k) := by
          dsimp only [π_seq]; rw [mpgNpgTrajectory_succ]
          exact sub_nonneg.mpr (M.expectedGeneralPotential_mpgNpgStep_ge hMPG hExplor
            (π_seq k) hη_pos.le (by simpa only [amax, n] using hη_le))
        have hfrac_le :
            4 * n * M.mismatchCoeff ^ 3 * amax / (c * M.mpgSuboptGap (π_seq k) * (1 - M.γ)) ≤
              8 * n * M.mismatchCoeff ^ 3 * amax / (c * δ_star * (1 - M.γ)) := by
          have h1 :
              4 * n * M.mismatchCoeff ^ 3 * amax / (c * M.mpgSuboptGap (π_seq k) * (1 - M.γ)) ≤
                4 * n * M.mismatchCoeff ^ 3 * amax / (c * (δ_star / 2) * (1 - M.γ)) := by
            refine div_le_div_of_nonneg_left (by positivity)
              (mul_pos (mul_pos hc (half_pos hδ_star)) hγ_pos) ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ_half hc.le) hγ_pos.le
          refine h1.trans_eq ?_
          field_simp [hc.ne', hδ_star.ne', hγ_ne]; ring
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hpot_nn)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have htail : ∑ m ∈ Finset.range (K - K'), M.neGap (π_seq (K' + m)) ≤
          (φ_max / (1 - M.γ)) * C := by
        have hassoc : (∑ m ∈ Finset.range (K - K'),
              (M.expectedGeneralPotential Φ (π_seq (K' + m + 1)) -
                M.expectedGeneralPotential Φ (π_seq (K' + m)))) =
            M.expectedGeneralPotential Φ (π_seq (K' + (K - K'))) -
              M.expectedGeneralPotential Φ (π_seq K') := by
          have hcongr : (∑ m ∈ Finset.range (K - K'),
                (M.expectedGeneralPotential Φ (π_seq (K' + m + 1)) -
                  M.expectedGeneralPotential Φ (π_seq (K' + m)))) =
              ∑ m ∈ Finset.range (K - K'),
                (M.expectedGeneralPotential Φ (π_seq (K' + (m + 1))) -
                  M.expectedGeneralPotential Φ (π_seq (K' + m))) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_assoc]
          rw [hcongr,
            Finset.sum_range_sub (fun m ↦ M.expectedGeneralPotential Φ (π_seq (K' + m)))
              (K - K'), Nat.add_zero]
        calc ∑ m ∈ Finset.range (K - K'), M.neGap (π_seq (K' + m))
            ≤ ∑ m ∈ Finset.range (K - K'),
                (M.expectedGeneralPotential Φ (π_seq (K' + m + 1)) -
                  M.expectedGeneralPotential Φ (π_seq (K' + m))) * C :=
              Finset.sum_le_sum htail_term
          _ = (∑ m ∈ Finset.range (K - K'),
                (M.expectedGeneralPotential Φ (π_seq (K' + m + 1)) -
                  M.expectedGeneralPotential Φ (π_seq (K' + m)))) * C :=
              (Finset.sum_mul _ _ _).symm
          _ = (M.expectedGeneralPotential Φ (π_seq (K' + (K - K'))) -
                M.expectedGeneralPotential Φ (π_seq K')) * C := by rw [hassoc]
          _ ≤ (φ_max / (1 - M.γ)) * C := by
              refine mul_le_mul_of_nonneg_right ?_ hC_nn
              linarith [M.expectedGeneralPotential_le hΦ_le (π_seq (K' + (K - K'))),
                M.expectedGeneralPotential_nonneg hΦ_nonneg (π_seq K')]
      linarith
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (π_seq k)
      ≤ (1 / (K : ℝ)) * ((φ_max / (1 - M.γ)) * C + (K' : ℝ) * (φ_max / (1 - M.γ))) :=
        mul_le_mul_of_nonneg_left hsum_bound (div_nonneg zero_le_one hK_pos.le)
    _ = (2 * M.mismatchCoeff * φ_max / ((K : ℝ) * (1 - M.γ))) *
          (1 + 8 * n * M.mismatchCoeff ^ 3 * amax / (c * δ_star * (1 - M.γ)) +
            (K' : ℝ) / (2 * M.mismatchCoeff)) := by
        dsimp only [C]
        field_simp [hK_pos.ne', hγ_ne, hm_pos.ne']

/-- Self-contained version of `thm_gen_mpg` under isolated stationary policies and interior
initialization, proving $c = \inf_{k \ge 0} c^k > 0$ automatically via
`exists_nash_tendsto_mpgNpgTrajectory_of_generalMPG` and
`tendsto_mpgBestActionMass_one_and_mpgInfBestActionMass_pos`. -/
theorem thm_gen_mpg_of_isolated {M : StochasticGame ι S A}
    {Φ : DecentralizedPolicy ι S A → S → ℝ} {φ_max : ℝ}
    (hMPG : M.IsGeneralMarkovPotentialGame Φ) (hΦ_nonneg : ∀ π' s, 0 ≤ Φ π' s)
    (hΦ_le : ∀ π' s, Φ π' s ≤ φ_max / (1 - M.γ)) (hExplor : M.HasExploration)
    (hIso : M.HasIsolatedStationaryPolicies) {π₀ : DecentralizedPolicy ι S A}
    (hπ₀ : IsInteriorPolicy π₀) {η δ_star : ℝ}
    (hη : η = (1 - M.γ) ^ 2 /
      (4 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ)))
    (hLim : M.HasAsymptoticSuboptGap π₀ η δ_star) :
    0 < M.mpgInfBestActionMass π₀ η ∧
      ∃ K' : ℕ, ∀ {K : ℕ}, 1 ≤ K →
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤
          (2 * M.mismatchCoeff * φ_max / ((K : ℝ) * (1 - M.γ))) *
            (1 + 8 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) /
              (M.mpgInfBestActionMass π₀ η * δ_star * (1 - M.γ)) +
              (K' : ℝ) / (2 * M.mismatchCoeff)) := by
  have hγ_pos := M.one_sub_γ_pos
  have hm_pos : 0 < M.mismatchCoeff := M.mismatchCoeff_pos hExplor
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hamax_pos : 0 < (maxActionCard ι A : ℝ) := by exact_mod_cast one_le_maxActionCard ι A
  have hη_pos : 0 < η := by rw [hη]; positivity
  obtain ⟨π_inf, hNash, hTendsto⟩ := M.exists_nash_tendsto_mpgNpgTrajectory_of_generalMPG
    hMPG hΦ_le hExplor hIso hπ₀ hη_pos hη.le
  have hc := (M.tendsto_mpgBestActionMass_one_and_mpgInfBestActionMass_pos
    hExplor hπ₀ hNash hTendsto hLim).2
  exact ⟨hc, M.thm_gen_mpg hMPG hΦ_nonneg hΦ_le hExplor hη hc hLim⟩

/-- Explicit $O(1 / \varepsilon)$ iteration-complexity guarantee for general Markov potential
games: there exists a finite threshold $K'$ such that for any accuracy $\varepsilon > 0$ and any
horizon $K$ exceeding the explicit $O(1 / \varepsilon)$ bound, both the ergodic average NE-gap
is at most $\varepsilon$ and at least one iterate $\pi^k$ ($k < K$) is an $\varepsilon$-Nash
equilibrium policy. -/
theorem exists_isEpsNashPolicy_of_thm_gen_mpg {M : StochasticGame ι S A}
    {Φ : DecentralizedPolicy ι S A → S → ℝ} {φ_max : ℝ}
    (hMPG : M.IsGeneralMarkovPotentialGame Φ) (hΦ_nonneg : ∀ π' s, 0 ≤ Φ π' s)
    (hΦ_le : ∀ π' s, Φ π' s ≤ φ_max / (1 - M.γ)) (hφ_max : 0 < φ_max)
    (hExplor : M.HasExploration) {π₀ : DecentralizedPolicy ι S A} {η δ_star : ℝ}
    (hη : η = (1 - M.γ) ^ 2 /
      (4 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ)))
    (hc : 0 < M.mpgInfBestActionMass π₀ η) (hLim : M.HasAsymptoticSuboptGap π₀ η δ_star) :
    ∃ K' : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ {K : ℕ},
      (2 * M.mismatchCoeff * φ_max / ((1 - M.γ) * ε)) *
          (1 + 8 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) /
            (M.mpgInfBestActionMass π₀ η * δ_star * (1 - M.γ)) +
            (K' : ℝ) / (2 * M.mismatchCoeff)) ≤ (K : ℝ) →
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤ ε ∧
          ∃ k < K, M.IsEpsNashPolicy ε (M.mpgNpgTrajectory π₀ η k) := by
  obtain ⟨K', hK'⟩ := M.thm_gen_mpg hMPG hΦ_nonneg hΦ_le hExplor hη hc hLim
  refine ⟨K', ?_⟩
  intro ε hε K hK_ge
  have hγ_pos := M.one_sub_γ_pos
  have hm_pos : 0 < M.mismatchCoeff := M.mismatchCoeff_pos hExplor
  have hδ_star : 0 < δ_star := (hasAsymptoticSuboptGap_iff.mp hLim).1
  set fac : ℝ := 1 + 8 * (Fintype.card ι : ℝ) * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) /
      (M.mpgInfBestActionMass π₀ η * δ_star * (1 - M.γ)) +
      (K' : ℝ) / (2 * M.mismatchCoeff)
  have hfac_pos : 0 < fac := by positivity
  have hlhs_pos : 0 < (2 * M.mismatchCoeff * φ_max / ((1 - M.γ) * ε)) * fac := by positivity
  have hK_real_pos : 0 < (K : ℝ) := hlhs_pos.trans_le hK_ge
  have hK_one : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hK_real_pos)
  have herg_le : (1 / (K : ℝ)) *
      ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) ≤ ε := by
    refine (hK' hK_one).trans ?_
    have hmul := mul_le_mul_of_nonneg_right hK_ge hε.le
    rw [← div_le_iff₀' hK_real_pos] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    field_simp [hK_real_pos.ne', M.one_sub_γ_ne_zero, hε.ne']
  refine ⟨herg_le, ?_⟩
  by_contra! hall
  simp_rw [isEpsNashPolicy_iff] at hall
  have hne_range : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum_gt : ∑ _k ∈ Finset.range K, ε <
      ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) :=
    Finset.sum_lt_sum_of_nonempty hne_range fun k hk ↦
      lt_of_not_ge (hall k (Finset.mem_range.mp hk))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
  have hmul := mul_le_mul_of_nonneg_left herg_le hK_real_pos.le
  have hcancel : (K : ℝ) * ((1 / (K : ℝ)) *
      ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k)) =
      ∑ k ∈ Finset.range K, M.neGap (M.mpgNpgTrajectory π₀ η k) := by
    field_simp [hK_real_pos.ne']
  rw [hcancel] at hmul
  linarith

end StochasticGame

end Papers.arxiv_2310_09727
