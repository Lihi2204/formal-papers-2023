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

public import Papers.arxiv_2311_01104.FiniteTimePIVI

import PaperLib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear Convergence of PPG, Equivalence to Policy Iteration, and Joint Non-Vacuity Witness

Global $\gamma$-rate linear convergence and exact finite-iteration convergence of projected policy
gradient (PPG) under non-adaptive geometrically increasing step sizes, exact equivalence of the
prototype update, PPG, and projected Q-ascent (PQA) to policy iteration above an adaptive
policy-dependent step-size threshold, and a concrete two-state two-action Markov decision process
verifying joint satisfiability of all hypotheses from Section 5 of `arXiv:2311.01104v6` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_01104.prototypeSeq_linear_convergence`,
  `Papers.arxiv_2311_01104.ppgSeq_linear_convergence`,
  `Papers.arxiv_2311_01104.ppgIncreasingFiniteTimeBound`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_ppgSeq_increasing_of_ge`: global $\gamma$-rate linear
  convergence of prototype updates and non-adaptive increasing-step-size PPG, together with exact
  finite-iteration convergence.
- `Papers.arxiv_2311_01104.policyAdvantageGap`, `Papers.arxiv_2311_01104.piThreshold`,
  `Papers.arxiv_2311_01104.isPolicyIterationStep_prototypeUpdate_of_ge`,
  `Papers.arxiv_2311_01104.isPolicyIterationStep_prototypeUpdate_of_gt`,
  `Papers.arxiv_2311_01104.isPolicyIterationStep_ppgSeq_of_ge`,
  `Papers.arxiv_2311_01104.isPolicyIterationStep_pqaSeq_of_ge`: policy advantage gap `Δ^π`,
  threshold `ℱ^π`, and exact equivalence of prototype, PPG, and PQA updates to policy iteration.
- `Papers.arxiv_2311_01104.exists_fin_two_joint_mdp_witness`: concrete non-degenerate two-state
  two-action Markov decision process witnessing joint satisfiability of all standing and local
  hypotheses.

## Source correspondence

Corresponds to `5.LinearPI.tex` (`arXiv:2311.01104v6`):
- Section 5.1: Theorem `\ref{thm:ketmp02}`, Proposition
  `\ref{proposition: non-adaptive PPG recover gamma-rate}`, and Remark 5.1 / `\eqref{RHS lb}`;
- Section 5.2: Theorem `\ref{theorem: PPG and PQD are PI}`, Corollary `\ref{corollary: PPG is PI}`,
  and the PQA adaptive threshold corollary.

## Formalization Notes

None in Section 5.
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2311_01104

/-! ### Global Linear Convergence and Exact Finite-Iteration Convergence under Increasing Steps -/

section LinearConvergenceIncreasingSteps

variable {S A : Type*} [Fintype S] [Fintype A]
variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}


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


private lemma prototypeStep_zero_eq [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    prototypeStep P r hγ₀ hγ₁ π 0 s = π s := by
  rw [prototypeStep_def]
  symm
  refine eq_projSimplexPMF_of_eq_max_add (lam := 0) fun a ↦ ?_
  simp only [zero_mul, add_zero]
  exact (max_eq_right ENNReal.toReal_nonneg).symm

private lemma sup'_advantage_add_stateVal_eq [Nonempty A] (π : S → PMF A) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) +
        stateVal P r hγ₀ hγ₁ π s =
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) := by
  apply le_antisymm
  · obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun b ↦ advantage P r hγ₀ hγ₁ π s b)
    rw [hb, advantage_apply, sub_add_cancel]
    exact Finset.le_sup' (fun c ↦ actionVal P r hγ₀ hγ₁ π s c) (Finset.mem_univ b)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_
    have hle := Finset.le_sup' (fun c ↦ advantage P r hγ₀ hγ₁ π s c) (Finset.mem_univ b)
    rw [advantage_apply] at hle
    linarith

private lemma prototypeUpdate_norm_sub_le_add [Nonempty A]
    (π : S → PMF A) {η : S → ℝ} (hη_nn : ∀ s, 0 ≤ η s) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep_err : ∀ s, 2 * nonPolicyOptProb P r hγ₀ hγ₁ π s ≤ ε * η s) :
    ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η)‖ ≤
      γ * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ + ε := by
  classical
  let πNext := prototypeUpdate P r hγ₀ hγ₁ π η
  have hQ_sum : ∀ s : S,
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) - ε ≤
        ∑ a : A, (πNext s a).toReal * actionVal P r hγ₀ hγ₁ π s a := fun s ↦ by
    rcases (hη_nn s).eq_or_lt with h0 | hpos
    · have hb0 : nonPolicyOptProb P r hγ₀ hγ₁ π s = 0 := by
        have hle := hstep_err s
        rw [← h0, mul_zero] at hle
        linarith [nonPolicyOptProb_nonneg P r hγ₀ hγ₁ π s]
      have hπ_eq : πNext s = π s := by
        dsimp only [πNext]
        rw [prototypeUpdate_def, ← h0, prototypeStep_zero_eq]
      rw [hπ_eq]
      have hsplit : ∑ a : A, (π s a).toReal * actionVal P r hγ₀ hγ₁ π s a =
          ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal *
            Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) := by
        rw [← Finset.sum_subset (Finset.subset_univ (policyOptActions P r hγ₀ hγ₁ π s))]
        · exact Finset.sum_congr rfl fun a ha ↦ by rw [mem_policyOptActions_iff_actionVal.mp ha]
        · intro a _ ha_not
          rw [nonPolicyOptProb_eq_sum_sdiff] at hb0
          have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hb0 a
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_not⟩)
          rw [hz, zero_mul]
      have hmass : ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal = 1 := by
        linarith [one_sub_nonPolicyOptProb_eq P r hγ₀ hγ₁ π s, hb0]
      rw [hsplit, ← Finset.sum_mul, hmass, one_mul]
      linarith
    · have hdiv_le : 2 * nonPolicyOptProb P r hγ₀ hγ₁ π s / η s ≤ ε :=
        (div_le_iff₀ hpos).mpr (hstep_err s)
      have hsupp_lb : ∀ a ∈ supportSet P r hγ₀ hγ₁ π (η s) s,
          Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) - ε ≤
            actionVal P r hγ₀ hγ₁ π s a := fun a ha ↦ by
        have hadv := advantage_ge_max_sub_of_mem_supportSet π hpos ha
        have hsup_eq := sup'_advantage_add_stateVal_eq
          (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π s
        rw [advantage_apply] at hadv
        linarith
      calc
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) - ε
          = (∑ a ∈ supportSet P r hγ₀ hγ₁ π (η s) s, (πNext s a).toReal) *
              (Finset.univ.sup' Finset.univ_nonempty
                (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) - ε) := by
              dsimp only [πNext]
              rw [prototypeUpdate_def, sum_supportSet_toReal_eq_one, one_mul]
        _ = ∑ a ∈ supportSet P r hγ₀ hγ₁ π (η s) s, (πNext s a).toReal *
              (Finset.univ.sup' Finset.univ_nonempty
                (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) - ε) := Finset.sum_mul _ _ _
        _ ≤ ∑ a ∈ supportSet P r hγ₀ hγ₁ π (η s) s,
              (πNext s a).toReal * actionVal P r hγ₀ hγ₁ π s a :=
              Finset.sum_le_sum fun a ha ↦
                mul_le_mul_of_nonneg_left (hsupp_lb a ha) ENNReal.toReal_nonneg
        _ = ∑ a : A, (πNext s a).toReal * actionVal P r hγ₀ hγ₁ π s a := by
              refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
              have hz : (πNext s a).toReal = 0 := by
                dsimp only [πNext]
                rw [prototypeUpdate_def]
                exact not_mem_supportSet_iff.mp ha
              rw [hz, zero_mul]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hγ₀ (norm_nonneg _)) hε)).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (stateVal_le_optStateVal πNext s))]
  have hV_next_ge : Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) -
      ε ≤ stateVal P r hγ₀ hγ₁ πNext s :=
    (hQ_sum s).trans ((Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (actionVal_le_actionVal_prototypeUpdate π hη_nn s a) ENNReal.toReal_nonneg).trans_eq
      (sum_toReal_mul_actionVal πNext s))
  have hfixed := congr_fun (ProbabilityTheory.optBellmanOp_optValue
    P (expectedReward P r) hγ₀ hγ₁) s
  rw [← optStateVal_def] at hfixed
  have hT_eq : Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionVal P r hγ₀ hγ₁ π s b) =
      ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π) s := by
    simp only [ProbabilityTheory.optBellmanOp_apply, actionVal_def]
  have hn := norm_le_pi_norm
    (ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (optStateVal P r hγ₀ hγ₁) -
      ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π)) s
  rw [Pi.sub_apply, Real.norm_eq_abs] at hn
  have hcontr := ProbabilityTheory.norm_optBellmanOp_sub_le P (expectedReward P r) hγ₀
    (optStateVal P r hγ₀ hγ₁) (stateVal P r hγ₀ hγ₁ π)
  linarith [le_abs_self (ProbabilityTheory.optBellmanOp P (expectedReward P r) γ
      (optStateVal P r hγ₀ hγ₁) s -
    ProbabilityTheory.optBellmanOp P (expectedReward P r) γ (stateVal P r hγ₀ hγ₁ π) s)]

/-- Global $\gamma$-rate linear convergence of the prototype policy update when step sizes grow at
least as `2 * π^k_s(𝒜 \ 𝒜^k_s) / (γ ^ (2 * k + 1) * c₀)`. -/
theorem prototypeSeq_linear_convergence [Nonempty A]
    (hγPos : 0 < γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {πSeq : ℕ → S → PMF A} {ηSeq : ℕ → S → ℝ}
    (hstep : ∀ k, πSeq (k + 1) = prototypeUpdate P r hγ₀ hγ₁ (πSeq k) (ηSeq k))
    (hη : ∀ k s,
      2 * nonPolicyOptProb P r hγ₀ hγ₁ (πSeq k) s / (γ ^ (2 * k + 1) * c₀) ≤ ηSeq k s)
    (k : ℕ) :
    ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq k)‖ <
      γ ^ k * (‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq 0)‖ + c₀ / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hind : ∀ n : ℕ,
      ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq n)‖ ≤
        γ ^ n * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq 0)‖ +
          c₀ * γ ^ n * ∑ i ∈ Finset.range n, γ ^ i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hpow_pos : 0 < γ ^ (2 * n + 1) * c₀ := mul_pos (pow_pos hγPos _) hc₀
        have hη_nn : ∀ s, 0 ≤ ηSeq n s := fun s ↦
          (div_nonneg (mul_nonneg (by norm_num)
            (nonPolicyOptProb_nonneg P r hγ₀ hγ₁ (πSeq n) s)) hpow_pos.le).trans (hη n s)
        have herr : ∀ s, 2 * nonPolicyOptProb P r hγ₀ hγ₁ (πSeq n) s ≤
            (c₀ * γ ^ (2 * n + 1)) * ηSeq n s := fun s ↦ by
          have h := (div_le_iff₀ hpow_pos).mp (hη n s)
          linarith [show (γ ^ (2 * n + 1) * c₀) * ηSeq n s =
            (c₀ * γ ^ (2 * n + 1)) * ηSeq n s by ring]
        have hone := prototypeUpdate_norm_sub_le_add (πSeq n) hη_nn
          (mul_nonneg hc₀.le (pow_nonneg hγPos.le _)) herr
        rw [← hstep n] at hone
        have hp2 : γ ^ (2 * n + 1) = γ ^ (n + 1) * γ ^ n := by
          rw [show 2 * n + 1 = (n + 1) + n by omega, pow_add]
        have hstep_alg :
            γ * (γ ^ n * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq 0)‖ +
                c₀ * γ ^ n * ∑ i ∈ Finset.range n, γ ^ i) + c₀ * γ ^ (2 * n + 1) =
              γ ^ (n + 1) * ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (πSeq 0)‖ +
                c₀ * γ ^ (n + 1) * ∑ i ∈ Finset.range (n + 1), γ ^ i := by
          rw [Finset.sum_range_succ, hp2, pow_succ']
          ring
        linarith [mul_le_mul_of_nonneg_left ih hγPos.le]
  have hgeom : (1 - γ) * ∑ i ∈ Finset.range k, γ ^ i = 1 - γ ^ k := by
    induction k with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ']; ring
  have hsum_lt : ∑ i ∈ Finset.range k, γ ^ i < 1 / (1 - γ) := by
    rw [lt_div_iff₀ h1γ, mul_comm, hgeom]
    linarith [pow_pos hγPos k]
  have hterm_lt : c₀ * γ ^ k * ∑ i ∈ Finset.range k, γ ^ i < γ ^ k * (c₀ / (1 - γ)) := by
    calc
      c₀ * γ ^ k * ∑ i ∈ Finset.range k, γ ^ i
        < c₀ * γ ^ k * (1 / (1 - γ)) :=
            mul_lt_mul_of_pos_left hsum_lt (mul_pos hc₀ (pow_pos hγPos k))
      _ = γ ^ k * (c₀ / (1 - γ)) := by ring
  linarith [hind k]

/-- Global $\gamma$-rate linear convergence of projected policy gradient (PPG) under non-adaptive
geometrically increasing step sizes `η_k ≥ (1 / μMin) * (1 / c₀) * (2 / γ ^ (2 * k + 1))`. -/
theorem ppgSeq_linear_convergence [Nonempty A]
    (hγPos : 0 < γ) {μ : PMF S} {μMin : ℝ} (hμPos : 0 < μMin)
    (hμ : ∀ s, μMin ≤ (μ s).toReal) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {η : ℕ → ℝ} (hη : ∀ k, (1 / μMin) * (1 / c₀) * (2 / γ ^ (2 * k + 1)) ≤ η k)
    (π₀ : S → PMF A) (k : ℕ) :
    ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ k)‖ <
      γ ^ k * (‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π₀‖ + c₀ / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let ηSeq : ℕ → S → ℝ := fun n s ↦
    η n * stateVisitation P hγ₀ hγ₁ μ (ppgSeq P r hγ₀ hγ₁ μ η π₀ n) s / (1 - γ)
  have hstep : ∀ n, ppgSeq P r hγ₀ hγ₁ μ η π₀ (n + 1) =
      prototypeUpdate P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ n) (ηSeq n) := fun n ↦ by
    ext s a
    rw [ppgSeq_succ, ppgStep_def, prototypeUpdate_def]
  have hηSeq : ∀ n s,
      2 * nonPolicyOptProb P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ n) s /
        (γ ^ (2 * n + 1) * c₀) ≤ ηSeq n s := fun n s ↦ by
    have hpow_pos : 0 < γ ^ (2 * n + 1) := pow_pos hγPos _
    have hη_pos : 0 < η n := lt_of_lt_of_le (by positivity) (hη n)
    have hvis : μMin ≤ stateVisitation P hγ₀ hγ₁ μ (ppgSeq P r hγ₀ hγ₁ μ η π₀ n) s / (1 - γ) :=
      (le_div_iff₀ h1γ).mpr (by rw [mul_comm]; exact stateVisitation_ge_of_min μ hμ _ s)
    have hμ_η : η n * μMin ≤ ηSeq n s := by
      dsimp only [ηSeq]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hvis hη_pos.le
    have hbase : 2 / (γ ^ (2 * n + 1) * c₀) ≤ η n * μMin := by
      have hmul := mul_le_mul_of_nonneg_right (hη n) hμPos.le
      rwa [show (1 / μMin) * (1 / c₀) * (2 / γ ^ (2 * n + 1)) * μMin =
        2 / (γ ^ (2 * n + 1) * c₀) by field_simp [hμPos.ne', hc₀.ne', hpow_pos.ne']] at hmul
    have hb_le : 2 * nonPolicyOptProb P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ n) s /
        (γ ^ (2 * n + 1) * c₀) ≤ 2 / (γ ^ (2 * n + 1) * c₀) :=
      div_le_div_of_nonneg_right
        (by linarith [nonPolicyOptProb_le_one P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ n) s])
        (mul_pos hpow_pos hc₀).le
    exact hb_le.trans (hbase.trans hμ_η)
  have hmain := prototypeSeq_linear_convergence hγPos hc₀ hstep hηSeq k
  rwa [ppgSeq_zero] at hmain

private lemma isOptimalPolicy_prototypeUpdate_of_norm_le_private [Nonempty A]
    (hS : (suboptStates P r hγ₀ hγ₁).Nonempty)
    {π : S → PMF A} {η : S → ℝ} (hη : ∀ s, 0 ≤ η s)
    (hV : ∀ s, ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖ ≤
      (optAdvantageGap P r hγ₀ hγ₁ / 2) *
        (η s * optAdvantageGap P r hγ₀ hγ₁ / (1 + η s * optAdvantageGap P r hγ₀ hγ₁))) :
    IsOptimalPolicy P r hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η) := by
  classical
  set Δ := optAdvantageGap P r hγ₀ hγ₁
  set E := ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π‖
  have hΔ_pos : 0 < Δ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
  rw [isOptimalPolicy_iff_support_subset_optActions]
  intro s a' ha'_not
  set B := optActions P r hγ₀ hγ₁ s
  set C := Finset.univ \ B
  have hC_ne : C.Nonempty := ⟨a', Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', ha'_not⟩⟩
  have hcover : ∀ a : A, a ∈ B ∨ a ∈ C := fun a ↦
    if ha : a ∈ B then Or.inl ha else Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
  let v : A → ℝ := fun a ↦ (π s a).toReal + η s * advantage P r hγ₀ hγ₁ π s a
  suffices hzero : ∀ b ∈ C, (projSimplexPMF v b).toReal = 0 by
    rw [prototypeUpdate_def, prototypeStep_def]
    exact hzero a' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', ha'_not⟩)
  rw [projSimplexPMF_eq_zero_on_iff_gap v disjoint_sdiff_self_right hcover hC_ne]
  obtain ⟨aTilde, haTilde_mem, haTilde_eq⟩ := Finset.exists_mem_eq_sup' hC_ne v
  have haTilde_not : aTilde ∉ optActions P r hγ₀ hγ₁ s := (Finset.mem_sdiff.mp haTilde_mem).2
  have hb_le : nonOptProb P r hγ₀ hγ₁ π s ≤ E / Δ := by
    have hsum := sum_mul_nonOptProb_le_weightedVal_opt_sub_div
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hS (PMF.pure s) π
    have hlhs : ∑ s' : S, ((PMF.pure s : PMF S) s').toReal * nonOptProb P r hγ₀ hγ₁ π s' =
        nonOptProb P r hγ₀ hγ₁ π s := by simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    rw [hlhs, weightedVal_pure, weightedVal_pure] at hsum
    have hn := norm_le_pi_norm (optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π) s
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    exact hsum.trans (div_le_div_of_nonneg_right ((le_abs_self _).trans hn) hΔ_pos.le)
  have hadv_tilde : advantage P r hγ₀ hγ₁ π s aTilde ≤ -Δ + E := by
    have hpert := abs_optAdvantage_sub_advantage_le
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π s aTilde
    have hgap := optAdvantageGap_le haTilde_not
    rw [abs_of_neg (optAdvantage_lt_zero_of_not_mem haTilde_not)] at hgap
    linarith [(abs_le.mp hpert).1]
  have hpi_tilde : (π s aTilde).toReal ≤ nonOptProb P r hγ₀ hγ₁ π s := by
    rw [nonOptProb_eq_sum_sdiff]
    exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) haTilde_mem
  have hpt_lb : ∀ a ∈ B,
      (π s a).toReal + (η s * Δ - nonOptProb P r hγ₀ hγ₁ π s - 2 * (η s * E)) ≤
        v a - C.sup' hC_ne v := fun a ha ↦ by
    rw [haTilde_eq]
    have hpert := abs_optAdvantage_sub_advantage_le
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π s a
    rw [mem_optActions_iff_optAdvantage.mp ha, zero_sub, abs_neg] at hpert
    have hadv_a : -E ≤ advantage P r hγ₀ hγ₁ π s a := by linarith [(abs_le.mp hpert).1]
    have hmul : η s * (Δ - 2 * E) ≤
        η s * (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s aTilde) :=
      mul_le_mul_of_nonneg_left (by linarith) (hη s)
    dsimp only [v]
    linarith
  have hcard_ge_one : (1 : ℝ) ≤ (B.card : ℝ) :=
    Nat.one_le_cast.mpr (optActions_nonempty P r hγ₀ hγ₁ s).card_pos
  have hdenom_pos : 0 < 1 + η s * Δ := by nlinarith [hη s]
  have hmargin_nn : 0 ≤ η s * Δ - 2 * (nonOptProb P r hγ₀ hγ₁ π s + η s * E) := by
    have h1 : nonOptProb P r hγ₀ hγ₁ π s + η s * E ≤ E * ((1 + η s * Δ) / Δ) := by
      have heq : E / Δ + η s * E = E * ((1 + η s * Δ) / Δ) := by field_simp [hΔ_pos.ne']
      linarith
    have h2 : E * ((1 + η s * Δ) / Δ) ≤ η s * Δ / 2 := by
      calc
        E * ((1 + η s * Δ) / Δ)
          ≤ ((Δ / 2) * (η s * Δ / (1 + η s * Δ))) * ((1 + η s * Δ) / Δ) :=
              mul_le_mul_of_nonneg_right (hV s) (div_nonneg hdenom_pos.le hΔ_pos.le)
        _ = (η s * Δ / 2) * ((1 + η s * Δ) / (1 + η s * Δ)) * (Δ / Δ) := by ring
        _ = η s * Δ / 2 := by rw [div_self hdenom_pos.ne', div_self hΔ_pos.ne', mul_one, mul_one]
    linarith
  calc
    (1 : ℝ) ≤ 1 + (B.card : ℝ) * (η s * Δ - 2 * (nonOptProb P r hγ₀ hγ₁ π s + η s * E)) := by
          nlinarith
    _ ≤ (1 - nonOptProb P r hγ₀ hγ₁ π s) +
          (B.card : ℝ) * (η s * Δ - nonOptProb P r hγ₀ hγ₁ π s - 2 * (η s * E)) := by
          nlinarith [nonOptProb_nonneg P r hγ₀ hγ₁ π s]
    _ = ∑ a ∈ B, ((π s a).toReal +
          (η s * Δ - nonOptProb P r hγ₀ hγ₁ π s - 2 * (η s * E))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← one_sub_nonOptProb_eq P r hγ₀ hγ₁ π s]
    _ ≤ ∑ a ∈ B, (v a - C.sup' hC_ne v) := Finset.sum_le_sum hpt_lb
    _ ≤ ∑ a ∈ B, max 0 (v a - C.sup' hC_ne v) := Finset.sum_le_sum fun _ _ ↦ le_max_right _ _

/-- Iteration bound `⌈(1 / (1 - γ)) * log (((c₀ + 1) * (c₀ + 2)) / ((1 - γ) * Δ))⌉₊` for exact
convergence of PPG with non-adaptive increasing step sizes. -/
def ppgIncreasingFiniteTimeBound (γ c₀ Δ : ℝ) : ℕ :=
  ⌈(1 / (1 - γ)) * Real.log (((c₀ + 1) * (c₀ + 2)) / ((1 - γ) * Δ))⌉₊

lemma ppgIncreasingFiniteTimeBound_def (γ c₀ Δ : ℝ) :
    ppgIncreasingFiniteTimeBound γ c₀ Δ =
      ⌈(1 / (1 - γ)) * Real.log (((c₀ + 1) * (c₀ + 2)) / ((1 - γ) * Δ))⌉₊ := by rfl

/-- Under stage rewards `r ∈ [0, 1]` and geometrically increasing step sizes
`η_k ≥ (1 / μMin) * (1 / c₀) * (2 / γ ^ (2 * k + 1))`, PPG outputs an optimal policy at
iteration `k + 1` for every `k ≥ ppgIncreasingFiniteTimeBound γ c₀ Δ`. -/
theorem isOptimalPolicy_ppgSeq_increasing_of_ge [Nonempty A]
    (hr : ∀ s a s', r s a s' ∈ Set.Icc 0 1) (hγPos : 0 < γ)
    {μ : PMF S} {μMin : ℝ} (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    {η : ℕ → ℝ} (hη : ∀ k, (1 / μMin) * (1 / c₀) * (2 / γ ^ (2 * k + 1)) ≤ η k)
    (π₀ : S → PMF A) {k : ℕ}
    (hk : ppgIncreasingFiniteTimeBound γ c₀ (optAdvantageGap P r hγ₀ hγ₁) ≤ k) :
    IsOptimalPolicy P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ (k + 1)) := by
  by_cases hS : (suboptStates P r hγ₀ hγ₁).Nonempty
  · set Δ := optAdvantageGap P r hγ₀ hγ₁
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hΔ_pos : 0 < Δ := optAdvantageGap_pos P r hγ₀ hγ₁ hS
    have hpow := pow_le_of_ceil_log_le hγPos hγ₁ (by positivity) hk
    rw [one_div_div] at hpow
    have hlin := ppgSeq_linear_convergence
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hγPos hμPos hμ hc₀ hη π₀ k
    have hV0 : ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π₀‖ + c₀ / (1 - γ) ≤
        (c₀ + 1) / (1 - γ) := by
      have h0 := norm_optStateVal_sub_stateVal_le_one_div
        (P := P) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hr π₀
      linarith [show 1 / (1 - γ) + c₀ / (1 - γ) = (c₀ + 1) / (1 - γ) by ring]
    have hc1 : 0 < c₀ + 1 := by linarith
    have hc2 : 0 < c₀ + 2 := by linarith
    have hVk_le :
        ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ k)‖ ≤
          Δ / (c₀ + 2) := by
      calc
        ‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ k)‖
          ≤ γ ^ k * (‖optStateVal P r hγ₀ hγ₁ - stateVal P r hγ₀ hγ₁ π₀‖ + c₀ / (1 - γ)) :=
              hlin.le
        _ ≤ (((1 - γ) * Δ) / ((c₀ + 1) * (c₀ + 2))) * ((c₀ + 1) / (1 - γ)) :=
              mul_le_mul hpow hV0 (by positivity) (by positivity)
        _ = Δ / (c₀ + 2) := by field_simp [h1γ.ne', hc1.ne', hc2.ne']
    have hpow2k_le_Δ : γ ^ (2 * k + 1) ≤ Δ := by
      have hgk_le_Δ : γ ^ k ≤ Δ := by
        calc
          γ ^ k ≤ ((1 - γ) * Δ) / ((c₀ + 1) * (c₀ + 2)) := hpow
          _ ≤ (1 * Δ) / 2 := div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right (by linarith) hΔ_pos.le) (by norm_num) (by nlinarith)
          _ ≤ Δ := by linarith
      calc
        γ ^ (2 * k + 1) = γ ^ (k + 1) * γ ^ k := by
              rw [show 2 * k + 1 = (k + 1) + k by omega, pow_add]
        _ ≤ 1 * γ ^ k :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hγPos.le hγ₁.le) (pow_nonneg hγPos.le k)
        _ ≤ Δ := by linarith
    let ηs : S → ℝ := fun s ↦
      η k * stateVisitation P hγ₀ hγ₁ μ (ppgSeq P r hγ₀ hγ₁ μ η π₀ k) s / (1 - γ)
    have hpow2k_pos : 0 < γ ^ (2 * k + 1) := pow_pos hγPos _
    have hη_pos : 0 < η k := lt_of_lt_of_le (by positivity) (hη k)
    have hηs_nn : ∀ s, 0 ≤ ηs s := fun s ↦
      div_nonneg (mul_nonneg hη_pos.le (stateVisitation_nonneg μ _ s)) h1γ.le
    have hrhs_lb : ∀ s, Δ / (c₀ + 2) ≤ (Δ / 2) * (ηs s * Δ / (1 + ηs s * Δ)) := fun s ↦ by
      have hvis : μMin ≤ stateVisitation P hγ₀ hγ₁ μ (ppgSeq P r hγ₀ hγ₁ μ η π₀ k) s / (1 - γ) :=
        (le_div_iff₀ h1γ).mpr (by rw [mul_comm]; exact stateVisitation_ge_of_min μ hμ _ s)
      have hμ_le : η k * μMin ≤ ηs s := by
        dsimp only [ηs]; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hvis hη_pos.le
      have hdiv_Δ : 2 / Δ ≤ 2 / γ ^ (2 * k + 1) :=
        div_le_div_of_nonneg_left (by norm_num) hpow2k_pos hpow2k_le_Δ
      have hη_lb : (1 / μMin) * (1 / c₀) * (2 / Δ) ≤ η k :=
        (mul_le_mul_of_nonneg_left hdiv_Δ (by positivity)).trans (hη k)
      have hprod_lb : 2 / c₀ ≤ ηs s * Δ := by
        calc
          2 / c₀ = ((1 / μMin) * (1 / c₀) * (2 / Δ)) * (μMin * Δ) := by
                field_simp [hμPos.ne', hc₀.ne', hΔ_pos.ne']
          _ ≤ η k * (μMin * Δ) := mul_le_mul_of_nonneg_right hη_lb (by positivity)
          _ = (η k * μMin) * Δ := by ring
          _ ≤ ηs s * Δ := mul_le_mul_of_nonneg_right hμ_le hΔ_pos.le
      have h1_pos : 0 < 1 + ηs s * Δ := by linarith [mul_nonneg (hηs_nn s) hΔ_pos.le]
      have hfrac : 2 / (c₀ + 2) ≤ ηs s * Δ / (1 + ηs s * Δ) := by
        rw [div_le_div_iff₀ hc2 h1_pos]
        linarith [(div_le_iff₀ hc₀).mp hprod_lb]
      calc
        Δ / (c₀ + 2) = (Δ / 2) * (2 / (c₀ + 2)) := by field_simp [hc2.ne']
        _ ≤ (Δ / 2) * (ηs s * Δ / (1 + ηs s * Δ)) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
    have hstep_eq : ppgSeq P r hγ₀ hγ₁ μ η π₀ (k + 1) =
        prototypeUpdate P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ k) ηs := by
      ext s a; rw [ppgSeq_succ, ppgStep_def, prototypeUpdate_def]
    rw [hstep_eq]
    exact isOptimalPolicy_prototypeUpdate_of_norm_le_private hS hηs_nn
      fun s ↦ hVk_le.trans (hrhs_lb s)
  · exact isOptimalPolicy_of_not_suboptStates_nonempty hS _

end LinearConvergenceIncreasingSteps

/-! ### Equivalence to Policy Iteration under Adaptive Step Sizes -/

section AdaptivePIEquivalence

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Set `S̃^π = {s ∈ S | 𝒜^π_s ≠ 𝒜}` of states admitting at least one `π`-suboptimal action. -/
def policySuboptStates [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : Finset S :=
  @Finset.filter S (fun s ↦ policyOptActions P r hγ₀ hγ₁ π s ≠ Finset.univ)
    (Classical.decPred _) Finset.univ

lemma policySuboptStates_def [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    policySuboptStates P r hγ₀ hγ₁ π =
      @Finset.filter S (fun s ↦ policyOptActions P r hγ₀ hγ₁ π s ≠ Finset.univ)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_policySuboptStates_iff [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} {s : S} :
    s ∈ policySuboptStates P r hγ₀ hγ₁ π ↔
      policyOptActions P r hγ₀ hγ₁ π s ≠ Finset.univ := by
  rw [policySuboptStates_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ s, h⟩⟩

/-- Set of state-action pairs `(s, a)` with `a ∉ 𝒜^π_s`. -/
def policySuboptPairs [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : Finset (S × A) :=
  @Finset.filter (S × A) (fun sa ↦ sa.2 ∉ policyOptActions P r hγ₀ hγ₁ π sa.1)
    (Classical.decPred _) Finset.univ

lemma policySuboptPairs_def [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    policySuboptPairs P r hγ₀ hγ₁ π =
      @Finset.filter (S × A) (fun sa ↦ sa.2 ∉ policyOptActions P r hγ₀ hγ₁ π sa.1)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_policySuboptPairs_iff [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} {sa : S × A} :
    sa ∈ policySuboptPairs P r hγ₀ hγ₁ π ↔
      sa.2 ∉ policyOptActions P r hγ₀ hγ₁ π sa.1 := by
  rw [policySuboptPairs_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ sa, h⟩⟩

lemma policySuboptPairs_nonempty_iff [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    (policySuboptPairs P r hγ₀ hγ₁ π).Nonempty ↔
      (policySuboptStates P r hγ₀ hγ₁ π).Nonempty := by
  classical
  simp only [Finset.Nonempty, mem_policySuboptPairs_iff, mem_policySuboptStates_iff, ne_eq,
    Finset.eq_univ_iff_forall, not_forall]
  exact ⟨fun ⟨⟨s, a⟩, ha⟩ ↦ ⟨s, a, ha⟩, fun ⟨s, a, ha⟩ ↦ ⟨⟨s, a⟩, ha⟩⟩

/-- Policy advantage gap `Δ^π = min_{s ∈ S̃^π, a ∉ 𝒜^π_s} (max_b A^π_{s,b} - A^π_{s,a})`,
guarded to `0` when `S̃^π = ∅`. -/
def policyAdvantageGap [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : ℝ :=
  @dite ℝ (policySuboptPairs P r hγ₀ hγ₁ π).Nonempty (Classical.propDecidable _)
    (fun h ↦ (policySuboptPairs P r hγ₀ hγ₁ π).inf' h fun sa ↦
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π sa.1 b) -
        advantage P r hγ₀ hγ₁ π sa.1 sa.2)
    (fun _ ↦ 0)

lemma policyAdvantageGap_def [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    policyAdvantageGap P r hγ₀ hγ₁ π =
      @dite ℝ (policySuboptPairs P r hγ₀ hγ₁ π).Nonempty (Classical.propDecidable _)
        (fun h ↦ (policySuboptPairs P r hγ₀ hγ₁ π).inf' h fun sa ↦
          Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π sa.1 b) -
            advantage P r hγ₀ hγ₁ π sa.1 sa.2)
        (fun _ ↦ 0) := by rfl

lemma policyAdvantageGap_le [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} {s : S} {a : A}
    (ha : a ∉ policyOptActions P r hγ₀ hγ₁ π s) :
    policyAdvantageGap P r hγ₀ hγ₁ π ≤
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) -
        advantage P r hγ₀ hγ₁ π s a := by
  have hmem : (s, a) ∈ policySuboptPairs P r hγ₀ hγ₁ π := mem_policySuboptPairs_iff.mpr ha
  have hne : (policySuboptPairs P r hγ₀ hγ₁ π).Nonempty := ⟨(s, a), hmem⟩
  rw [policyAdvantageGap_def]
  split_ifs
  by_contra hlt
  rw [not_le, Finset.lt_inf'_iff] at hlt
  exact (lt_irrefl _) (hlt (s, a) hmem)

lemma policyAdvantageGap_pos [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A}
    (hS : (policySuboptStates P r hγ₀ hγ₁ π).Nonempty) :
    0 < policyAdvantageGap P r hγ₀ hγ₁ π := by
  have hne : (policySuboptPairs P r hγ₀ hγ₁ π).Nonempty :=
    (policySuboptPairs_nonempty_iff P r hγ₀ hγ₁ π).mpr hS
  rw [policyAdvantageGap_def]
  split_ifs
  rw [Finset.lt_inf'_iff]
  intro sa hsa
  exact sub_pos.mpr (advantage_lt_sup'_of_not_mem (mem_policySuboptPairs_iff.mp hsa))

lemma policyAdvantageGap_nonneg [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    0 ≤ policyAdvantageGap P r hγ₀ hγ₁ π := by
  by_cases hS : (policySuboptStates P r hγ₀ hγ₁ π).Nonempty
  · exact (policyAdvantageGap_pos hS).le
  · have hne : ¬ (policySuboptPairs P r hγ₀ hγ₁ π).Nonempty := by
      rwa [policySuboptPairs_nonempty_iff]
    rw [policyAdvantageGap_def]
    split_ifs
    exact le_rfl

lemma sdiff_policyOptActions_nonempty_of_mem [Nonempty A] [DecidableEq A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : S → PMF A} {s : S} (hs : s ∈ policySuboptStates P r hγ₀ hγ₁ π) :
    (Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s).Nonempty := by
  rw [mem_policySuboptStates_iff] at hs
  by_contra hnone
  rw [Finset.not_nonempty_iff_eq_empty] at hnone
  apply hs
  refine Finset.eq_univ_iff_forall.mpr fun a ↦ ?_
  by_contra ha
  have hm : a ∈ Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
  rw [hnone] at hm
  exact Finset.notMem_empty a hm

/-- At any state `s ∈ S̃^π`, the minimum advantage gap over `a ∉ 𝒜^π_s` equals
`|max_{b ∈ 𝒜} A^π_{s,b} - max_{a' ∉ 𝒜^π_s} A^π_{s,a'}|`. -/
lemma inf'_sub_advantage_eq_abs_sub_sup' [Nonempty A] [DecidableEq A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : S → PMF A} {s : S} (hs : s ∈ policySuboptStates P r hγ₀ hγ₁ π) :
    (Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s).inf'
        (sdiff_policyOptActions_nonempty_of_mem hs)
        (fun a ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun b ↦ advantage P r hγ₀ hγ₁ π s b) - advantage P r hγ₀ hγ₁ π s a) =
      |Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) -
        (Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s).sup'
          (sdiff_policyOptActions_nonempty_of_mem hs)
          (fun a' ↦ advantage P r hγ₀ hγ₁ π s a')| := by
  let hne := sdiff_policyOptActions_nonempty_of_mem hs
  let M := Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b)
  let N := (Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s).sup' hne
    (fun a' ↦ advantage P r hγ₀ hγ₁ π s a')
  obtain ⟨a', ha'_mem, ha'_eq⟩ := Finset.exists_mem_eq_sup' hne
    (fun a' ↦ advantage P r hγ₀ hγ₁ π s a')
  have hN_eq : N = advantage P r hγ₀ hγ₁ π s a' := ha'_eq
  have hN_lt_M : N < M := by
    rw [hN_eq]
    exact advantage_lt_sup'_of_not_mem (Finset.mem_sdiff.mp ha'_mem).2
  change (Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s).inf' hne
      (fun a ↦ M - advantage P r hγ₀ hγ₁ π s a) = |M - N|
  rw [abs_of_pos (sub_pos.mpr hN_lt_M)]
  apply le_antisymm
  · by_contra hlt
    rw [not_le, Finset.lt_inf'_iff] at hlt
    have h := hlt a' ha'_mem
    linarith [hN_eq]
  · by_contra hlt
    rw [not_le, Finset.inf'_lt_iff] at hlt
    obtain ⟨a, ha, hfa⟩ := hlt
    have hle : advantage P r hγ₀ hγ₁ π s a ≤ N :=
      Finset.le_sup' (fun b ↦ advantage P r hγ₀ hγ₁ π s b) ha
    linarith

/-- Equivalence of `policyAdvantageGap` with
`min_{s ∈ S̃^π} |max_{a'} A^π_{s,a'} - max_{a' ∉ 𝒜^π_s} A^π_{s,a'}|` when `S̃^π` is nonempty. -/
lemma policyAdvantageGap_eq_inf'_abs_sub_sup' [Nonempty A] [DecidableEq A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : S → PMF A} (hS : (policySuboptStates P r hγ₀ hγ₁ π).Nonempty) :
    policyAdvantageGap P r hγ₀ hγ₁ π =
      (policySuboptStates P r hγ₀ hγ₁ π).attach.inf' hS.attach fun s ↦
        |Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s.1 b) -
          (Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s.1).sup'
            (sdiff_policyOptActions_nonempty_of_mem s.2)
            (fun a' ↦ advantage P r hγ₀ hγ₁ π s.1 a')| := by
  have hne : (policySuboptPairs P r hγ₀ hγ₁ π).Nonempty :=
    (policySuboptPairs_nonempty_iff P r hγ₀ hγ₁ π).mpr hS
  rw [policyAdvantageGap_def]
  split_ifs
  apply le_antisymm
  · by_contra hlt
    rw [not_le, Finset.inf'_lt_iff] at hlt
    obtain ⟨s, _, hs_lt⟩ := hlt
    rw [← inf'_sub_advantage_eq_abs_sub_sup' s.2, Finset.inf'_lt_iff] at hs_lt
    obtain ⟨a, ha_mem, ha_lt⟩ := hs_lt
    rw [Finset.lt_inf'_iff] at ha_lt
    exact (lt_irrefl _) (ha_lt (s.1, a)
      (mem_policySuboptPairs_iff.mpr (Finset.mem_sdiff.mp ha_mem).2))
  · by_contra hlt
    rw [not_le, Finset.inf'_lt_iff] at hlt
    obtain ⟨sa, hsa, hsa_lt⟩ := hlt
    have ha_not : sa.2 ∉ policyOptActions P r hγ₀ hγ₁ π sa.1 := mem_policySuboptPairs_iff.mp hsa
    have hs_mem : sa.1 ∈ policySuboptStates P r hγ₀ hγ₁ π :=
      mem_policySuboptStates_iff.mpr fun huniv ↦ ha_not (huniv ▸ Finset.mem_univ sa.2)
    rw [Finset.lt_inf'_iff] at hsa_lt
    have h1 := hsa_lt ⟨sa.1, hs_mem⟩ (Finset.mem_attach _ _)
    rw [← inf'_sub_advantage_eq_abs_sub_sup' hs_mem, Finset.lt_inf'_iff] at h1
    exact (lt_irrefl _) (h1 sa.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ sa.2, ha_not⟩))

/-- Step-size threshold `ℱ^π = (2 / Δ^π) * max_{s ∈ S} π_s(𝒜 \ 𝒜^π_s)` above which the
prototype update reduces to policy iteration. -/
def piThreshold [Nonempty S] [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : ℝ :=
  (2 / policyAdvantageGap P r hγ₀ hγ₁ π) *
    Finset.univ.sup' Finset.univ_nonempty (fun s ↦ nonPolicyOptProb P r hγ₀ hγ₁ π s)

lemma piThreshold_def [Nonempty S] [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    piThreshold P r hγ₀ hγ₁ π =
      (2 / policyAdvantageGap P r hγ₀ hγ₁ π) *
        Finset.univ.sup' Finset.univ_nonempty (fun s ↦ nonPolicyOptProb P r hγ₀ hγ₁ π s) := by
  rfl

lemma piThreshold_nonneg [Nonempty S] [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    0 ≤ piThreshold P r hγ₀ hγ₁ π := by
  rw [piThreshold_def]
  refine mul_nonneg (div_nonneg (by norm_num) (policyAdvantageGap_nonneg P r hγ₀ hγ₁ π)) ?_
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact (nonPolicyOptProb_nonneg P r hγ₀ hγ₁ π s₀).trans
    (Finset.le_sup' (fun s ↦ nonPolicyOptProb P r hγ₀ hγ₁ π s) (Finset.mem_univ s₀))

/-- When `0 ≤ η s` and `piThreshold P r hγ₀ hγ₁ π ≤ η s` for every state `s`, the prototype
policy update is supported on `policyOptActions` and hence is a policy-iteration step. -/
theorem isPolicyIterationStep_prototypeUpdate_of_ge [Nonempty S] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : S → PMF A} {η : S → ℝ} (hη_nn : ∀ s, 0 ≤ η s)
    (hη : ∀ s, piThreshold P r hγ₀ hγ₁ π ≤ η s) :
    IsPolicyIterationStep P r hγ₀ hγ₁ π (prototypeUpdate P r hγ₀ hγ₁ π η) := by
  classical
  rw [isPolicyIterationStep_iff]
  intro s a ha_not
  have hs : s ∈ policySuboptStates P r hγ₀ hγ₁ π :=
    mem_policySuboptStates_iff.mpr fun huniv ↦ ha_not (huniv ▸ Finset.mem_univ a)
  have hΔ_pos : 0 < policyAdvantageGap P r hγ₀ hγ₁ π := policyAdvantageGap_pos ⟨s, hs⟩
  have hb_sup : nonPolicyOptProb P r hγ₀ hγ₁ π s ≤
      Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ nonPolicyOptProb P r hγ₀ hγ₁ π s') :=
    Finset.le_sup' (fun s' ↦ nonPolicyOptProb P r hγ₀ hγ₁ π s') (Finset.mem_univ s)
  rcases (hη_nn s).eq_or_lt with h0 | hpos
  · have hb0 : nonPolicyOptProb P r hγ₀ hγ₁ π s = 0 := by
      have hth := hη s
      rw [← h0, piThreshold_def] at hth
      have hsup_le : Finset.univ.sup' Finset.univ_nonempty
          (fun s' ↦ nonPolicyOptProb P r hγ₀ hγ₁ π s') ≤ 0 :=
        nonpos_of_mul_nonpos_right hth (div_pos (by norm_num) hΔ_pos)
      linarith [nonPolicyOptProb_nonneg P r hγ₀ hγ₁ π s, hb_sup]
    rw [prototypeUpdate_def, ← h0, prototypeStep_zero_eq]
    rw [nonPolicyOptProb_eq_sum_sdiff] at hb0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hb0 a
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_not⟩)
  · rw [prototypeUpdate_def, ← not_mem_supportSet_iff]
    intro ha_supp
    have hlt := max_sub_lt_advantage_of_mem_supportSet_of_not_mem π hpos ha_supp ha_not
    have hgap := policyAdvantageGap_le ha_not
    have hth := hη s
    rw [piThreshold_def] at hth
    have hmul := mul_le_mul_of_nonneg_left hth hΔ_pos.le
    rw [show policyAdvantageGap P r hγ₀ hγ₁ π *
        ((2 / policyAdvantageGap P r hγ₀ hγ₁ π) *
          Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ nonPolicyOptProb P r hγ₀ hγ₁ π s')) =
        2 * Finset.univ.sup' Finset.univ_nonempty
          (fun s' ↦ nonPolicyOptProb P r hγ₀ hγ₁ π s') by field_simp [hΔ_pos.ne']] at hmul
    have hdiv_le : 2 * nonPolicyOptProb P r hγ₀ hγ₁ π s / η s ≤
        policyAdvantageGap P r hγ₀ hγ₁ π := (div_le_iff₀ hpos).mpr (by linarith)
    linarith

/-- When `piThreshold P r hγ₀ hγ₁ π < min_{s ∈ S} η_s`, the prototype policy update reduces to
a policy-iteration step. -/
theorem isPolicyIterationStep_prototypeUpdate_of_gt [Nonempty S] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : S → PMF A} {η : S → ℝ}
    (hη : piThreshold P r hγ₀ hγ₁ π < Finset.univ.inf' Finset.univ_nonempty η) :
    IsPolicyIterationStep P r hγ₀ hγ₁ π (prototypeUpdate P r hγ₀ hγ₁ π η) := by
  have hle : ∀ s, piThreshold P r hγ₀ hγ₁ π ≤ η s := fun s ↦ by
    have hinf_lt := hη
    rw [Finset.lt_inf'_iff] at hinf_lt
    exact (hinf_lt s (Finset.mem_univ s)).le
  exact isPolicyIterationStep_prototypeUpdate_of_ge
    (fun s ↦ (piThreshold_nonneg P r hγ₀ hγ₁ π).trans (hle s)) hle

/-- If the adaptive step size satisfies `(1 / μMin) * ℱ^{π^k} ≤ η_k`, then step `k` of
projected policy gradient (PPG) is a policy-iteration step. -/
theorem isPolicyIterationStep_ppgSeq_of_ge [Nonempty S] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {μ : PMF S} {μMin : ℝ} (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    {η : ℕ → ℝ} {π₀ : S → PMF A} {k : ℕ}
    (hη : (1 / μMin) * piThreshold P r hγ₀ hγ₁ (ppgSeq P r hγ₀ hγ₁ μ η π₀ k) ≤ η k) :
    IsPolicyIterationStep P r hγ₀ hγ₁
      (ppgSeq P r hγ₀ hγ₁ μ η π₀ k) (ppgSeq P r hγ₀ hγ₁ μ η π₀ (k + 1)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let πk := ppgSeq P r hγ₀ hγ₁ μ η π₀ k
  have hη_nn : 0 ≤ η k :=
    (mul_nonneg (one_div_nonneg.mpr hμPos.le) (piThreshold_nonneg P r hγ₀ hγ₁ πk)).trans hη
  let ηs : S → ℝ := fun s ↦ η k * stateVisitation P hγ₀ hγ₁ μ πk s / (1 - γ)
  have hηs_nn : ∀ s, 0 ≤ ηs s := fun s ↦
    div_nonneg (mul_nonneg hη_nn (stateVisitation_nonneg μ πk s)) h1γ.le
  have hηs_ge : ∀ s, piThreshold P r hγ₀ hγ₁ πk ≤ ηs s := fun s ↦ by
    have hvis : μMin ≤ stateVisitation P hγ₀ hγ₁ μ πk s / (1 - γ) :=
      (le_div_iff₀ h1γ).mpr (by rw [mul_comm]; exact stateVisitation_ge_of_min μ hμ πk s)
    calc
      piThreshold P r hγ₀ hγ₁ πk
        = ((1 / μMin) * piThreshold P r hγ₀ hγ₁ πk) * μMin := by field_simp [hμPos.ne']
      _ ≤ η k * μMin := mul_le_mul_of_nonneg_right hη hμPos.le
      _ ≤ η k * (stateVisitation P hγ₀ hγ₁ μ πk s / (1 - γ)) :=
            mul_le_mul_of_nonneg_left hvis hη_nn
      _ = ηs s := (mul_div_assoc _ _ _).symm
  have hstep_eq : ppgSeq P r hγ₀ hγ₁ μ η π₀ (k + 1) = prototypeUpdate P r hγ₀ hγ₁ πk ηs := by
    ext s a; rw [ppgSeq_succ, ppgStep_def, prototypeUpdate_def]
  rw [hstep_eq]
  exact isPolicyIterationStep_prototypeUpdate_of_ge hηs_nn hηs_ge

/-- If the adaptive step size satisfies `ℱ^{π^k} ≤ η_k`, then step `k` of projected Q-ascent
(PQA) is a policy-iteration step. -/
theorem isPolicyIterationStep_pqaSeq_of_ge [Nonempty S] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {η : ℕ → ℝ} {π₀ : S → PMF A} {k : ℕ}
    (hη : piThreshold P r hγ₀ hγ₁ (pqaSeq P r hγ₀ hγ₁ η π₀ k) ≤ η k) :
    IsPolicyIterationStep P r hγ₀ hγ₁
      (pqaSeq P r hγ₀ hγ₁ η π₀ k) (pqaSeq P r hγ₀ hγ₁ η π₀ (k + 1)) := by
  let πk := pqaSeq P r hγ₀ hγ₁ η π₀ k
  have hη_nn : 0 ≤ η k := (piThreshold_nonneg P r hγ₀ hγ₁ πk).trans hη
  have hstep_eq : pqaSeq P r hγ₀ hγ₁ η π₀ (k + 1) =
      prototypeUpdate P r hγ₀ hγ₁ πk (fun _ ↦ η k) := by
    ext s a; rw [pqaSeq_succ, pqaStep_def, prototypeUpdate_def]
  rw [hstep_eq]
  exact isPolicyIterationStep_prototypeUpdate_of_ge (fun _ ↦ hη_nn) (fun _ ↦ hη)

end AdaptivePIEquivalence

/-! ### Concrete Two-State Two-Action Non-Vacuity Witness -/

section JointNonVacuityWitness

private def probDistVecFin2 (p₀ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then p₀ else 1 - p₀

private lemma isProbDist_probDistVecFin2 {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    ProbabilityTheory.IsProbDist (probDistVecFin2 p₀) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> dsimp [probDistVecFin2] <;> norm_num <;> linarith
  · rw [Fin.sum_univ_two]; dsimp [probDistVecFin2]; ring

private def probDistFin2 (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) : PMF (Fin 2) :=
  (isProbDist_probDistVecFin2 hp₀ hp₁).toPMF

private lemma probDistFin2_toReal (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) (i : Fin 2) :
    (probDistFin2 p₀ hp₀ hp₁ i).toReal = if i = 0 then p₀ else 1 - p₀ :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_probDistVecFin2 hp₀ hp₁) i

private lemma sup'_univ_fin_two (g : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty g = max (g 0) (g 1) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' g (Finset.mem_univ 0))
      (Finset.le_sup' g (Finset.mem_univ 1))

/-- Uniform distribution `(1 / 2, 1 / 2)` on `Fin 2`. -/
def witnessUnifFin2 : PMF (Fin 2) :=
  probDistFin2 (1 / 2) (by norm_num) (by norm_num)

lemma witnessUnifFin2_toReal (i : Fin 2) : (witnessUnifFin2 i).toReal = 1 / 2 := by
  rw [witnessUnifFin2, probDistFin2_toReal]
  fin_cases i <;> norm_num

/-- Nontrivial stochastic transition kernel on `Fin 2 × Fin 2`. -/
def witnessTransition : Fin 2 → Fin 2 → PMF (Fin 2)
  | 0, 0 => probDistFin2 (3 / 4) (by norm_num) (by norm_num)
  | 0, 1 => probDistFin2 (1 / 4) (by norm_num) (by norm_num)
  | 1, _ => witnessUnifFin2

/-- Bounded stage reward function on `Fin 2 × Fin 2 × Fin 2` with values in `[0, 1]`. -/
def witnessReward (s a _ : Fin 2) : ℝ :=
  if a = 0 then (if s = 0 then 1 else 1 / 2) else 0

/-- Joint inhabitation witness on `S = Fin 2`, `A = Fin 2`, `γ = 1 / 2` verifying that all
standing and local hypotheses across finite-iteration PI/VI, geometrically increasing PPG, and
adaptive PI equivalence hold simultaneously on a stochastic multi-state multi-action MDP with
distinct state values, positive advantage gaps, and a strictly suboptimal initial policy. -/
theorem exists_fin_two_joint_mdp_witness :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (hγ₀ : (0 : ℝ) ≤ 1 / 2) (hγ₁ : (1 / 2 : ℝ) < 1)
      (μ : PMF (Fin 2)) (π₀ : Fin 2 → PMF (Fin 2)),
      (∀ s a s', r s a s' ∈ Set.Icc 0 1) ∧
      (∀ s, (1 / 2 : ℝ) ≤ (μ s).toReal) ∧
      P 0 0 ≠ P 0 1 ∧
      optStateVal P r hγ₀ hγ₁ 0 ≠ optStateVal P r hγ₀ hγ₁ 1 ∧
      (suboptStates P r hγ₀ hγ₁).Nonempty ∧
      0 < optAdvantageGap P r hγ₀ hγ₁ ∧
      ¬ IsOptimalPolicy P r hγ₀ hγ₁ π₀ ∧
      (policySuboptStates P r hγ₀ hγ₁ π₀).Nonempty ∧
      0 < policyAdvantageGap P r hγ₀ hγ₁ π₀ ∧
      0 < piThreshold P r hγ₀ hγ₁ π₀ := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let π₀ : Fin 2 → PMF (Fin 2) := fun _ ↦ witnessUnifFin2
  let vStar : Fin 2 → ℝ := fun s ↦ if s = 0 then 13 / 7 else 9 / 7
  have hvStar_eq : optStateVal witnessTransition witnessReward hγ₀ hγ₁ = vStar := by
    rw [optStateVal_def]; symm; apply ProbabilityTheory.optValue_unique; ext s
    rw [ProbabilityTheory.optBellmanOp_apply, sup'_univ_fin_two]
    fin_cases s <;>
      simp [ProbabilityTheory.bellmanActionVal_def, Fin.sum_univ_two, witnessReward,
        witnessTransition, probDistFin2_toReal, witnessUnifFin2_toReal, vStar] <;> norm_num
  have h1_not_opt : (1 : Fin 2) ∉ optActions witnessTransition witnessReward hγ₀ hγ₁ 0 := by
    rw [mem_optActions_iff, optActionVal_def, hvStar_eq,
      ProbabilityTheory.bellmanActionVal_def, Fin.sum_univ_two]
    simp [witnessReward, witnessTransition, probDistFin2_toReal, vStar]; norm_num
  have hS_opt : (suboptStates witnessTransition witnessReward hγ₀ hγ₁).Nonempty :=
    ⟨0, mem_suboptStates_iff.mpr fun huniv ↦ h1_not_opt (huniv ▸ Finset.mem_univ 1)⟩
  let v0 : Fin 2 → ℝ := fun s ↦ if s = 0 then 7 / 8 else 5 / 8
  have hv0_eq : stateVal witnessTransition witnessReward hγ₀ hγ₁ π₀ = v0 := by
    rw [stateVal_def]; symm; apply ProbabilityTheory.randPolicyValue_unique; ext s
    rw [ProbabilityTheory.randPolicyBellmanOp_apply, Fin.sum_univ_two]
    fin_cases s <;>
      simp [ProbabilityTheory.bellmanActionVal_def, Fin.sum_univ_two, witnessReward,
        witnessTransition, probDistFin2_toReal, witnessUnifFin2_toReal, π₀, v0] <;> norm_num
  have h1_not_pol :
      (1 : Fin 2) ∉ policyOptActions witnessTransition witnessReward hγ₀ hγ₁ π₀ 0 := by
    rw [mem_policyOptActions_iff_actionVal, sup'_univ_fin_two]
    simp only [actionVal_def, hv0_eq]
    simp [ProbabilityTheory.bellmanActionVal_def, Fin.sum_univ_two, witnessReward,
      witnessTransition, probDistFin2_toReal, v0]; norm_num
  have hS_pol : (policySuboptStates witnessTransition witnessReward hγ₀ hγ₁ π₀).Nonempty :=
    ⟨0, mem_policySuboptStates_iff.mpr fun huniv ↦ h1_not_pol (huniv ▸ Finset.mem_univ 1)⟩
  have hgap_pol : 0 < policyAdvantageGap witnessTransition witnessReward hγ₀ hγ₁ π₀ :=
    policyAdvantageGap_pos hS_pol
  refine ⟨witnessTransition, witnessReward, hγ₀, hγ₁, witnessUnifFin2, π₀,
    ?_, ?_, ?_, ?_, hS_opt, optAdvantageGap_pos _ _ _ _ hS_opt, ?_, hS_pol, hgap_pol, ?_⟩
  · intro s a s'; fin_cases s <;> fin_cases a <;> simp [witnessReward]; norm_num
  · intro s; rw [witnessUnifFin2_toReal]
  · intro hP
    have h0 := congrArg (fun p ↦ (p 0).toReal) hP
    simp [witnessTransition, probDistFin2_toReal] at h0; norm_num at h0
  · rw [hvStar_eq]; norm_num [vStar]
  · rw [isOptimalPolicy_iff_support_subset_optActions]; push Not
    exact ⟨0, 1, h1_not_opt, by simp [π₀, witnessUnifFin2_toReal]⟩
  · have hb_ge : (1 / 2 : ℝ) ≤ nonPolicyOptProb witnessTransition witnessReward hγ₀ hγ₁ π₀ 0 := by
      rw [nonPolicyOptProb_eq_sum_sdiff]
      have hle := Finset.single_le_sum (f := fun a ↦ (π₀ 0 a).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ (1 : Fin 2), h1_not_pol⟩)
      simpa only [π₀, witnessUnifFin2_toReal] using hle
    have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ nonPolicyOptProb witnessTransition witnessReward hγ₀ hγ₁ π₀ s) :=
      lt_of_lt_of_le (by norm_num) (hb_ge.trans (Finset.le_sup'
        (fun s ↦ nonPolicyOptProb witnessTransition witnessReward hγ₀ hγ₁ π₀ s)
        (Finset.mem_univ 0)))
    rw [piThreshold_def]
    exact mul_pos (div_pos (by norm_num) hgap_pol) hsup_pos

end JointNonVacuityWitness

end Papers.arxiv_2311_01104

end
end
