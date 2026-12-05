module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18895.Defs
public import Papers.arxiv_2310_18895.RenewalReward
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.Order.LiminfLimsup

import Papers.arxiv_2310_18895.ConvexKKT
import Mathlib.Probability.Independence.Integration

/-! # Lower Bound of the AoI Penalty (`2-Bound.tex` §2.1 & `Appendix.tex` §A)

Formalizes the lower-bound derivation for the edge-assisted status-update scheduling problem:

1. Literal Equation (1) off-by-one erratum witness (`1-System.tex` vs `2-Bound.tex` /
   `Figure/AoI.pdf`).
2. Deterministic finite-horizon update-round decomposition (`Appendix.tex` §A), round-shift
   identity, and sandwich bounds on completed round lengths.
3. Renewal-reward proofs of `Lemma \ref{thm_0}` and `Lemma \ref{thm_0_1}` via
   `tendsto_integral_sandwiched_renewal_sum_div` (on `TauCeti.Probability.renewalCountNat`),
   together with a non-updating policy residual counterexample explaining the residual-vanishing
   hypothesis `R(K) / K → 0`.
4. Monotone continuous penalty extension `extCumPenalty`, Jensen's inequality for peak ages,
   exact optimality of `singleOptAge` for **P3**, and the multi-device **P4** lower bound.

All results are proved under standard Lean axioms (`0 sorry`, `0 axiom`, `0 megatheorem`).

## Main declarations

* `Papers.«arxiv-2310.18895».eq1_literal_off_by_one_counterexample`: off-by-one counterexample
  comparing `aoiStepLiteral` and `aoiStep`.
* `Papers.«arxiv-2310.18895».completedRounds`, `trailingResidual`, `finite_horizon_round_decomp`,
  `round_shift_identity`, `horizon_sandwich_round_lengths`: deterministic round decomposition.
* `Papers.«arxiv-2310.18895».lemma_thm_0`, `lemma_thm_0_limsup`, `lemma_thm_0_1`, `p1SingleVals`,
  `p2_inf_le_p1_inf`, `nonupdating_policy_residual_witness`: renewal-reward formulas for **P1**
  and **P2**.
* `Papers.«arxiv-2310.18895».extCumPenalty_le_discreteCumPenalty`, `continuous_extCumPenalty`,
  `jensen_peak_age`, `p3_optimal_solution`, `p4_lower_bound`: convex relaxation **P3** and
  multi-device lower bound **P4**.
-/

namespace Papers.arxiv_2310_18895

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

public section
noncomputable section

/-! ## 1. Literal Equation (1) Off-by-One Erratum Witness -/

/-- Trajectory produced by iterating `aoiStepLiteral` with unit delay `D = 1` and immediate
completion in every slot, starting from `h(0) = 1`. -/
def unitLiteralTraj : ℕ → ℕ
  | 0 => 1
  | k + 1 => aoiStepLiteral (unitLiteralTraj k) 1 true

/-- Trajectory produced by iterating `aoiStep` with unit delay `D = 1` and immediate completion
in every slot, starting from `h(0) = 1`. -/
def unitConsistentTraj : ℕ → ℕ
  | 0 => 1
  | k + 1 => aoiStep (unitConsistentTraj k) 1 true

@[simp]
theorem unitLiteralTraj_zero : unitLiteralTraj 0 = 1 := by rfl

@[simp]
theorem unitLiteralTraj_succ (k : ℕ) : unitLiteralTraj (k + 1) = 2 := by
  simp [unitLiteralTraj, aoiStepLiteral_true]

@[simp]
theorem unitConsistentTraj_zero : unitConsistentTraj 0 = 1 := by rfl

@[simp]
theorem unitConsistentTraj_succ (k : ℕ) : unitConsistentTraj (k + 1) = 1 := by
  simp [unitConsistentTraj, aoiStep_true]

/-- **Literal Equation (1) off-by-one erratum witness (`1-System.tex:24-35`).**
For unit delay `D = 1` and linear penalty `f(x) = x`, `aoiStepLiteral 1 1 true = 2` yields
constant trajectory `2` with average penalty `2 ≠ 3 = (F(2) - F(0)) / 1`, whereas
`aoiStep 1 1 true = 1` matches `Figure/AoI.pdf` and `(F(1) - F(0)) / 1 = 1`. -/
theorem eq1_literal_off_by_one_counterexample :
    let f : ℕ → ℝ := fun x ↦ (x : ℝ)
    aoiStepLiteral 1 1 true = 2 ∧ aoiStep 1 1 true = 1 ∧
    (∀ K : ℕ, 1 ≤ K → (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, f (unitLiteralTraj k) = 2) ∧
    (∀ K : ℕ, 1 ≤ K → (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, f (unitConsistentTraj k) = 1) ∧
    (discreteCumPenalty f 2 - discreteCumPenalty f (1 - 1)) / 1 = 3 ∧
    (discreteCumPenalty f 2 - discreteCumPenalty f (1 - 1)) / 1 ≠ 2 ∧
    (discreteCumPenalty f 1 - discreteCumPenalty f (1 - 1)) / 1 = 1 := by
  intro f
  have havg : ∀ (u : ℕ → ℕ) (c : ℝ), (∀ m, (u (m + 1) : ℝ) = c) → ∀ K : ℕ, 1 ≤ K →
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (u k : ℝ) = c := by
    intro u c hu K hK
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hcon : ∑ k ∈ Finset.Icc 1 K, (u k : ℝ) = ∑ _k ∈ Finset.Icc 1 K, c := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      exact hu m
    rw [hcon, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, one_div,
      inv_mul_cancel_left₀ hK0]
  have hF0 : discreteCumPenalty f 0 = 0 := by simp [f]
  have hF1 : discreteCumPenalty f 1 = 1 := by simp [f, hF0]
  have hF2 : discreteCumPenalty f 2 = 3 := by rw [discreteCumPenalty_succ, hF1]; norm_num [f]
  refine ⟨by simp, by simp,
    havg unitLiteralTraj 2 (fun m ↦ by simp [unitLiteralTraj_succ]),
    havg unitConsistentTraj 1 (fun m ↦ by simp [unitConsistentTraj_succ]),
    ?_, ?_, ?_⟩
  · rw [Nat.sub_self, hF0, hF2]; norm_num
  · rw [Nat.sub_self, hF0, hF2]; norm_num
  · rw [Nat.sub_self, hF0, hF1]; norm_num

/-! ## 2. Deterministic Finite-Horizon Round Decomposition (`Appendix.tex` §A) -/

/-- Number of update rounds `C(K)` completed by the end of time slot `K`. -/
def completedRounds (rounds : ℕ → RoundRecord) (K : ℕ) : ℕ :=
  ((Finset.range (K + 1)).filter fun c ↦ roundStart rounds (c + 1) ≤ K + 1).card

theorem completedRounds_def (rounds : ℕ → RoundRecord) (K : ℕ) :
    completedRounds rounds K =
      ((Finset.range (K + 1)).filter fun c ↦ roundStart rounds (c + 1) ≤ K + 1).card := by rfl

private lemma filter_roundStart_eq_range (rounds : ℕ → RoundRecord) (K : ℕ) :
    ∃ C : ℕ, ((Finset.range (K + 1)).filter fun c ↦ roundStart rounds (c + 1) ≤ K + 1) =
      Finset.range C ∧ roundStart rounds C ≤ K + 1 ∧ K + 1 < roundStart rounds (C + 1) := by
  have hmem : ∃ n : ℕ, K + 1 < roundStart rounds (n + 1) :=
    ⟨K, by have := succ_le_roundStart rounds (K + 1); omega⟩
  classical
  let C := Nat.find hmem
  have hC_gt : K + 1 < roundStart rounds (C + 1) := Nat.find_spec hmem
  have hC_le : roundStart rounds C ≤ K + 1 := by
    rcases Nat.eq_zero_or_pos C with h0 | hpos
    · simp [h0]
    · have hmin := Nat.find_min hmem (m := C - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at hmin
      exact not_lt.1 hmin
  refine ⟨C, ?_, hC_le, hC_gt⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hc⟩
    by_contra hnot
    have := (strictMono_roundStart rounds).monotone (Nat.add_le_add_right (not_lt.1 hnot) 1)
    omega
  · intro hc
    have hsc : roundStart rounds (c + 1) ≤ roundStart rounds C :=
      (strictMono_roundStart rounds).monotone hc
    have hbc := succ_le_roundStart rounds (c + 1)
    exact ⟨by omega, by omega⟩

theorem completedRounds_eq_iff (rounds : ℕ → RoundRecord) (K C : ℕ) :
    completedRounds rounds K = C ↔
      roundStart rounds C ≤ K + 1 ∧ K + 1 < roundStart rounds (C + 1) := by
  obtain ⟨C₀, hfilt, hle, hgt⟩ := filter_roundStart_eq_range rounds K
  rw [completedRounds_def, hfilt, Finset.card_range]
  constructor
  · rintro rfl; exact ⟨hle, hgt⟩
  · rintro ⟨hle', hgt'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmono := (strictMono_roundStart rounds).monotone (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one] at hmono
      omega
    · have hmono := (strictMono_roundStart rounds).monotone (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one] at hmono
      omega

theorem roundStart_completedRounds_le (rounds : ℕ → RoundRecord) (K : ℕ) :
    roundStart rounds (completedRounds rounds K) ≤ K + 1 :=
  ((completedRounds_eq_iff rounds K _).1 rfl).1

theorem lt_roundStart_completedRounds_succ (rounds : ℕ → RoundRecord) (K : ℕ) :
    K + 1 < roundStart rounds (completedRounds rounds K + 1) :=
  ((completedRounds_eq_iff rounds K _).1 rfl).2

/-- Trailing incomplete round residual `R(K)` from `Appendix.tex:20`. -/
def trailingResidual (rounds : ℕ → RoundRecord) (f : ℕ → ℝ) (K : ℕ) : ℝ :=
  let C := completedRounds rounds K
  ∑ x ∈ Finset.Icc (rounds C).startAge (K + (rounds C).startAge - roundStart rounds C), f x

theorem trailingResidual_def (rounds : ℕ → RoundRecord) (f : ℕ → ℝ) (K : ℕ) :
    trailingResidual rounds f K =
      ∑ x ∈ Finset.Icc (rounds (completedRounds rounds K)).startAge
        (K + (rounds (completedRounds rounds K)).startAge -
          roundStart rounds (completedRounds rounds K)), f x := by rfl

theorem trailingResidual_nonneg (rounds : ℕ → RoundRecord) {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (K : ℕ) : 0 ≤ trailingResidual rounds f K :=
  Finset.sum_nonneg fun x _ ↦ hf x

theorem trailingResidual_le_roundPenalty (rounds : ℕ → RoundRecord) {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (K : ℕ)
    (hpos : 1 ≤ (rounds (completedRounds rounds K)).startAge)
    (hle : (rounds (completedRounds rounds K)).startAge ≤
      (rounds (completedRounds rounds K)).peakAge) :
    trailingResidual rounds f K ≤
      discreteCumPenalty f (rounds (completedRounds rounds K)).peakAge -
        discreteCumPenalty f ((rounds (completedRounds rounds K)).startAge - 1) := by
  have hZ_lt : K + 1 < roundStart rounds (completedRounds rounds K) +
      roundLen (rounds (completedRounds rounds K)) := by
    simpa [roundStart_succ] using lt_roundStart_completedRounds_succ rounds K
  rw [roundLen_def] at hZ_lt
  rw [trailingResidual_def, discreteCumPenalty_sub_eq_sum_Icc f hpos hle]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ ↦ hf x
  intro x hx
  simp only [Finset.mem_Icc] at hx ⊢
  exact ⟨hx.1, by omega⟩

private lemma sum_Icc_roundStart_eq (rounds : ℕ → RoundRecord) (h : ℕ → ℕ)
    (htraj : IsRoundTraj rounds h) (f : ℕ → ℝ) (c : ℕ) :
    ∑ k ∈ Finset.Icc 1 (roundStart rounds c - 1), f (h k) =
      ∑ i ∈ Finset.range c,
        (discreteCumPenalty f (rounds i).peakAge -
          discreteCumPenalty f ((rounds i).startAge - 1)) := by
  rcases (isRoundTraj_iff rounds h).1 htraj with ⟨hpos, hle, heq⟩
  induction c with
  | zero => simp
  | succ c ih =>
    have hZ_pos := succ_le_roundStart rounds c
    have hlen_pos := roundLen_pos (rounds c)
    have hcp := hpos c
    have hcl := hle c
    have hsplit : Finset.Icc 1 (roundStart rounds (c + 1) - 1) =
        Finset.Icc 1 (roundStart rounds c - 1) ∪
          Finset.Icc (roundStart rounds c) (roundStart rounds (c + 1) - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc, roundStart_succ]; omega
    have hdisj : Disjoint (Finset.Icc 1 (roundStart rounds c - 1))
        (Finset.Icc (roundStart rounds c) (roundStart rounds (c + 1) - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
    congr 1
    rw [discreteCumPenalty_sub_eq_sum_Icc f hcp hcl]
    refine Finset.sum_bij (fun k _ ↦ (rounds c).startAge + (k - roundStart rounds c))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq' ↦ ?_) (fun x hx ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_Icc, roundStart_succ, roundLen_def] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · simp only [Finset.mem_Icc] at hx
      exact ⟨roundStart rounds c + (x - (rounds c).startAge),
        by simp only [Finset.mem_Icc, roundStart_succ, roundLen_def]; omega, by omega⟩
    · simp only [Finset.mem_Icc, roundStart_succ] at hk
      have harg : roundStart rounds c + (k - roundStart rounds c) = k := by omega
      rw [← harg, heq c (k - roundStart rounds c) (by omega), harg]

/-- **Finite-horizon deterministic round decomposition (`Appendix.tex:10-21`).** -/
theorem finite_horizon_round_decomp (rounds : ℕ → RoundRecord) (h : ℕ → ℕ)
    (htraj : IsRoundTraj rounds h) (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, f (h k) =
      ∑ c ∈ Finset.range (completedRounds rounds K),
        (discreteCumPenalty f (rounds c).peakAge -
          discreteCumPenalty f ((rounds c).startAge - 1)) +
      trailingResidual rounds f K := by
  set C := completedRounds rounds K
  have hZ_le : roundStart rounds C ≤ K + 1 := roundStart_completedRounds_le rounds K
  have hZ_lt : K + 1 < roundStart rounds (C + 1) := lt_roundStart_completedRounds_succ rounds K
  have hZ_pos : 1 ≤ roundStart rounds C := le_trans (by omega) (succ_le_roundStart rounds C)
  have hsplit : Finset.Icc 1 K =
      Finset.Icc 1 (roundStart rounds C - 1) ∪ Finset.Icc (roundStart rounds C) K := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (roundStart rounds C - 1))
      (Finset.Icc (roundStart rounds C) K) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj, sum_Icc_roundStart_eq rounds h htraj f C]
  congr 1
  rw [trailingResidual_def, show completedRounds rounds K = C from rfl]
  rcases (isRoundTraj_iff rounds h).1 htraj with ⟨hpos, hle, heq⟩
  have hCpos := hpos C
  have hCle := hle C
  by_cases hZK : roundStart rounds C = K + 1
  · have hI1 : Finset.Icc (roundStart rounds C) K = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hI2 : Finset.Icc (rounds C).startAge
        (K + (rounds C).startAge - roundStart rounds C) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hI1, hI2, Finset.sum_empty, Finset.sum_empty]
  · have hZK_le : roundStart rounds C ≤ K := by omega
    refine Finset.sum_bij (fun k _ ↦ (rounds C).startAge + (k - roundStart rounds C))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq' ↦ ?_) (fun x hx ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · simp only [Finset.mem_Icc] at hx
      exact ⟨roundStart rounds C + (x - (rounds C).startAge),
        by simp only [Finset.mem_Icc]; omega, by omega⟩
    · simp only [Finset.mem_Icc] at hk
      rw [roundStart_succ, roundLen_def] at hZ_lt
      have hkt : k - roundStart rounds C < roundLen (rounds C) := by
        rw [roundLen_def]; omega
      have harg : roundStart rounds C + (k - roundStart rounds C) = k := by omega
      rw [← harg, heq C (k - roundStart rounds C) hkt, harg]

/-- **Round-shift identity (`Appendix.tex:23-33`).**
When `h⁻_{c+1} = D_c`, shifting `h⁻` separates local and edge rounds up to the boundary terms
`F(D_{C-1} - 1) - F(h⁻_0 - 1)`. -/
theorem round_shift_identity (rounds : ℕ → RoundRecord) (f : ℕ → ℝ)
    (hshift : ∀ c, (rounds (c + 1)).startAge = roundLatency (rounds c))
    {C : ℕ} (hC : 1 ≤ C) :
    ∑ c ∈ Finset.range C,
        (discreteCumPenalty f (rounds c).peakAge -
          discreteCumPenalty f ((rounds c).startAge - 1)) =
      ∑ c ∈ (Finset.range C).filter (fun c ↦ !(rounds c).isEdge),
        (discreteCumPenalty f (rounds c).peakAge - discreteCumPenalty f ((rounds c).durL - 1)) +
      ∑ c ∈ (Finset.range C).filter (fun c ↦ (rounds c).isEdge),
        (discreteCumPenalty f (rounds c).peakAge -
          discreteCumPenalty f ((rounds c).durT + (rounds c).durE - 1)) +
      (discreteCumPenalty f (roundLatency (rounds (C - 1)) - 1) -
        discreteCumPenalty f ((rounds 0).startAge - 1)) := by
  have hCsplit : C = (C - 1) + 1 := (Nat.sub_add_cancel hC).symm
  have hsum_shift :
      ∑ c ∈ Finset.range C, discreteCumPenalty f ((rounds c).startAge - 1) =
        ∑ c ∈ Finset.range C, discreteCumPenalty f (roundLatency (rounds c) - 1) +
          discreteCumPenalty f ((rounds 0).startAge - 1) -
          discreteCumPenalty f (roundLatency (rounds (C - 1)) - 1) := by
    have hL : ∑ c ∈ Finset.range C, discreteCumPenalty f ((rounds c).startAge - 1) =
        discreteCumPenalty f ((rounds 0).startAge - 1) +
          ∑ c ∈ Finset.range (C - 1), discreteCumPenalty f (roundLatency (rounds c) - 1) := by
      conv_lhs => rw [hCsplit, Finset.sum_range_succ']
      rw [add_comm]
      exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ by rw [hshift c])
    have hR : ∑ c ∈ Finset.range C, discreteCumPenalty f (roundLatency (rounds c) - 1) =
        (∑ c ∈ Finset.range (C - 1), discreteCumPenalty f (roundLatency (rounds c) - 1)) +
          discreteCumPenalty f (roundLatency (rounds (C - 1)) - 1) := by
      conv_lhs => rw [hCsplit, Finset.sum_range_succ]
    linarith
  have hsplit_peak :
      ∑ c ∈ Finset.range C, discreteCumPenalty f (rounds c).peakAge =
        (∑ c ∈ (Finset.range C).filter (fun c ↦ !(rounds c).isEdge),
            discreteCumPenalty f (rounds c).peakAge) +
          ∑ c ∈ (Finset.range C).filter (fun c ↦ (rounds c).isEdge),
            discreteCumPenalty f (rounds c).peakAge := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range C)
      (fun c ↦ (rounds c).isEdge) fun c ↦ discreteCumPenalty f (rounds c).peakAge).symm
  have hsplit_lat :
      ∑ c ∈ Finset.range C, discreteCumPenalty f (roundLatency (rounds c) - 1) =
        (∑ c ∈ (Finset.range C).filter (fun c ↦ !(rounds c).isEdge),
            discreteCumPenalty f ((rounds c).durL - 1)) +
          ∑ c ∈ (Finset.range C).filter (fun c ↦ (rounds c).isEdge),
            discreteCumPenalty f ((rounds c).durT + (rounds c).durE - 1) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range C)
      (fun c ↦ (rounds c).isEdge) fun c ↦ discreteCumPenalty f (roundLatency (rounds c) - 1)).symm
    rw [hpart, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun c hc ↦ by
        rw [roundLatency_of_not_isEdge (by simpa using (Finset.mem_filter.1 hc).2)]
    · exact Finset.sum_congr rfl fun c hc ↦ by
        rw [roundLatency_of_isEdge (Finset.mem_filter.1 hc).2]
  simp only [Finset.sum_sub_distrib]
  linarith

/-- **Horizon sandwich bounds on completed round lengths (`Appendix.tex:63-64`).** -/
theorem horizon_sandwich_round_lengths (rounds : ℕ → RoundRecord) (K : ℕ) :
    (∑ c ∈ Finset.range (completedRounds rounds K),
        ((rounds c).peakAge - (rounds c).startAge + 1)) ≤ K ∧
      K ≤ ∑ c ∈ Finset.range (completedRounds rounds K + 1),
        ((rounds c).peakAge - (rounds c).startAge + 1) := by
  have h1 := roundStart_completedRounds_le rounds K
  have h2 := lt_roundStart_completedRounds_succ rounds K
  rw [roundStart_eq_one_add_sum] at h1 h2
  simp only [roundLen_def] at h1 h2
  omega

/-! ## 3. Renewal-Reward Proofs of Lemma 1 (`thm_0`) and Lemma 2 (`thm_0_1`) -/

private lemma completedRounds_eq_renewalCountNat {Ω' : Type*} (rounds : ℕ → Ω' → RoundRecord)
    (ω : Ω') (t : ℝ≥0) :
    let T_round : ℕ → Ω' → ℝ≥0 := fun c ω' ↦ (roundLen (rounds c ω') : ℝ≥0)
    TauCeti.Probability.renewalCountNat T_round t ω =
      completedRounds (fun c ↦ rounds c ω) ⌊(t : ℝ)⌋₊ := by
  intro T_round
  have hnonexp : Tendsto (fun n ↦ TauCeti.Probability.arrival T_round n ω) atTop atTop := by
    apply NNReal.tendsto_coe_atTop.1
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    rw [TauCeti.Probability.arrival_def, NNReal.coe_sum]
    calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range n, ((roundLen (rounds i ω) : ℝ≥0) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by exact_mod_cast roundLen_pos (rounds i ω)
  refine (TauCeti.Probability.renewalCountNat_eq_iff hnonexp).2 ?_
  have harr (n : ℕ) :
      (TauCeti.Probability.arrival T_round n ω : ℝ) =
        ((roundStart (fun c ↦ rounds c ω) n - 1 : ℕ) : ℝ) := by
    rw [TauCeti.Probability.arrival_def, roundStart_eq_one_add_sum]
    simp only [Nat.add_sub_cancel_left, NNReal.coe_sum, Nat.cast_sum]
    rfl
  have hle :
      roundStart (fun c ↦ rounds c ω) (completedRounds (fun c ↦ rounds c ω) ⌊(t : ℝ)⌋₊) - 1 ≤
        ⌊(t : ℝ)⌋₊ := by
    have := roundStart_completedRounds_le (fun c ↦ rounds c ω) ⌊(t : ℝ)⌋₊
    omega
  have hgt :
      ⌊(t : ℝ)⌋₊ + 1 ≤
        roundStart (fun c ↦ rounds c ω)
          (completedRounds (fun c ↦ rounds c ω) ⌊(t : ℝ)⌋₊ + 1) - 1 := by
    have := lt_roundStart_completedRounds_succ (fun c ↦ rounds c ω) ⌊(t : ℝ)⌋₊
    omega
  constructor
  · change (TauCeti.Probability.arrival T_round _ ω : ℝ) ≤ (t : ℝ)
    rw [harr]; exact (Nat.cast_le.2 hle).trans (Nat.floor_le t.coe_nonneg)
  · change (t : ℝ) < (TauCeti.Probability.arrival T_round _ ω : ℝ)
    rw [harr]; exact (Nat.lt_floor_add_one (t : ℝ)).trans_le (by exact_mod_cast hgt)

private lemma nat_cast_roundLen_eq {r : RoundRecord} (hle : r.startAge ≤ r.peakAge) :
    (roundLen r : ℝ) = (r.peakAge : ℝ) - (r.startAge : ℝ) + 1 := by
  rw [roundLen_def, Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]

private lemma integrable_if_bool {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {isEdge : Ω → Bool} (hmeas_e : Measurable isEdge) {g_t g_l : Ω → ℝ}
    (ht : Integrable g_t P) (hl : Integrable g_l P) :
    Integrable (fun ω ↦ if isEdge ω then g_t ω else g_l ω) P := by
  have hset : MeasurableSet {ω | isEdge ω = true} := hmeas_e (measurableSet_singleton true)
  have heq : (fun ω ↦ if isEdge ω then g_t ω else g_l ω) =
      fun ω ↦ {ω | isEdge ω = true}.indicator g_t ω +
        {ω | isEdge ω = true}ᶜ.indicator g_l ω := by
    ext ω; by_cases h : isEdge ω <;> simp [h]
  rw [heq]
  exact (ht.indicator hset).add (hl.indicator hset.compl)

private lemma prob_true_add_false_eq_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {isEdge : Ω → Bool} (hmeas_e : Measurable isEdge) :
    (P {ω | isEdge ω = true}).toReal + (P {ω | isEdge ω = false}).toReal = 1 := by
  have hset : MeasurableSet {ω | isEdge ω = true} := hmeas_e (measurableSet_singleton true)
  have hcompl : {ω | isEdge ω = false} = {ω | isEdge ω = true}ᶜ := by
    ext ω; cases isEdge ω <;> simp
  have hsum : P {ω | isEdge ω = true} + P {ω | isEdge ω = true}ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hset.compl, Set.union_compl_self, measure_univ]
  rw [hcompl, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), hsum,
    ENNReal.toReal_one]

private lemma integral_mode_split_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {isEdge : Ω → Bool} (hmeas_e : Measurable isEdge)
    {g_t g_l : Ω → ℝ} (hint_t : Integrable g_t P) (hint_l : Integrable g_l P)
    (hindep_t : IndepFun isEdge g_t P) (hindep_l : IndepFun isEdge g_l P) :
    ∫ ω, (if isEdge ω then g_t ω else g_l ω) ∂P =
      (P {ω | isEdge ω = true}).toReal * (∫ ω, g_t ω ∂P) +
      (P {ω | isEdge ω = false}).toReal * (∫ ω, g_l ω ∂P) := by
  let ind : Bool → Ω → ℝ := fun b ↦ {ω | isEdge ω = b}.indicator (1 : Ω → ℝ)
  have hbranch (b : Bool) (g : Ω → ℝ) (hg : Integrable g P) (hind : IndepFun isEdge g P) :
      Integrable (fun ω ↦ ind b ω * g ω) P ∧
        ∫ ω, ind b ω * g ω ∂P = (P {ω | isEdge ω = b}).toReal * ∫ ω, g ω ∂P := by
    have hs : MeasurableSet {ω | isEdge ω = b} := hmeas_e (measurableSet_singleton b)
    have hm : Measurable (ind b) := measurable_const.indicator hs
    have hi : Integrable (ind b) P := (integrable_const (1 : ℝ)).indicator hs
    have hind_eq : ind b = (fun x : Bool ↦ if x = b then (1 : ℝ) else 0) ∘ isEdge := by
      ext ω; by_cases h : isEdge ω = b <;> simp [ind, h]
    have hind' : IndepFun (ind b) g P :=
      hind_eq ▸ hind.comp (measurable_of_countable _) measurable_id
    exact ⟨hind'.integrable_mul hi hg, by
      rw [hind'.integral_fun_mul_eq_mul_integral hm.aestronglyMeasurable hg.aestronglyMeasurable,
        integral_indicator_one hs, Measure.real_def]⟩
  obtain ⟨hmul_t, h1⟩ := hbranch true g_t hint_t hindep_t
  obtain ⟨hmul_l, h2⟩ := hbranch false g_l hint_l hindep_l
  have hpt (ω : Ω) :
      (if isEdge ω then g_t ω else g_l ω) = ind true ω * g_t ω + ind false ω * g_l ω := by
    cases h : isEdge ω <;> simp [ind, h]
  simp_rw [hpt]
  rw [integral_add hmul_t hmul_l, h1, h2]

private lemma integral_roundReward_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → ℝ} {rounds : ℕ → Ω → RoundRecord}
    {isEdge : Ω → Bool} {D_l D_t D_e h_l_plus h_t_plus : Ω → ℕ}
    (h_isEdge : ∀ ω, (rounds 0 ω).isEdge = isEdge ω)
    (h_Dl : ∀ ω, (rounds 0 ω).durL = D_l ω) (h_Dt : ∀ ω, (rounds 0 ω).durT = D_t ω)
    (h_De : ∀ ω, (rounds 0 ω).durE = D_e ω)
    (h_peak : ∀ ω, (rounds 0 ω).peakAge = if isEdge ω then h_t_plus ω else h_l_plus ω)
    (hid_start : IdentDistrib (fun ω ↦ (rounds 0 ω).startAge)
      (fun ω ↦ roundLatency (rounds 0 ω)) P P)
    (hmeas_e : Measurable isEdge)
    (hint_ht : Integrable (fun ω ↦ discreteCumPenalty f (h_t_plus ω)) P)
    (hint_hl : Integrable (fun ω ↦ discreteCumPenalty f (h_l_plus ω)) P)
    (hint_DtDe : Integrable (fun ω ↦ discreteCumPenalty f (D_t ω + D_e ω - 1)) P)
    (hint_Dl : Integrable (fun ω ↦ discreteCumPenalty f (D_l ω - 1)) P)
    (hindep_ht : IndepFun isEdge h_t_plus P) (hindep_hl : IndepFun isEdge h_l_plus P)
    (hindep_DtDe : IndepFun isEdge (fun ω ↦ D_t ω + D_e ω) P) (hindep_Dl : IndepFun isEdge D_l P) :
    ∫ ω, (discreteCumPenalty f (rounds 0 ω).peakAge -
        discreteCumPenalty f ((rounds 0 ω).startAge - 1)) ∂P =
      (P {ω | isEdge ω = true}).toReal *
        (∫ ω, discreteCumPenalty f (h_t_plus ω) - discreteCumPenalty f (D_t ω + D_e ω - 1) ∂P) +
      (P {ω | isEdge ω = false}).toReal *
        (∫ ω, discreteCumPenalty f (h_l_plus ω) - discreteCumPenalty f (D_l ω - 1) ∂P) := by
  have hpeak_eq : (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge) =
      fun ω ↦ if isEdge ω then discreteCumPenalty f (h_t_plus ω)
        else discreteCumPenalty f (h_l_plus ω) := by
    ext ω; rw [h_peak ω]; split_ifs <;> rfl
  have hlat_eq : (fun ω ↦ discreteCumPenalty f (roundLatency (rounds 0 ω) - 1)) =
      fun ω ↦ if isEdge ω then discreteCumPenalty f (D_t ω + D_e ω - 1)
        else discreteCumPenalty f (D_l ω - 1) := by
    ext ω; rw [roundLatency_def, h_isEdge ω, h_Dt ω, h_De ω, h_Dl ω]; split_ifs <;> rfl
  have hpeak_int : Integrable (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge) P := by
    rw [hpeak_eq]; exact integrable_if_bool hmeas_e hint_ht hint_hl
  have hlat_int : Integrable (fun ω ↦ discreteCumPenalty f (roundLatency (rounds 0 ω) - 1)) P := by
    rw [hlat_eq]; exact integrable_if_bool hmeas_e hint_DtDe hint_Dl
  have hid_F : IdentDistrib (fun ω ↦ discreteCumPenalty f ((rounds 0 ω).startAge - 1))
      (fun ω ↦ discreteCumPenalty f (roundLatency (rounds 0 ω) - 1)) P P :=
    hid_start.comp (measurable_of_countable fun n : ℕ ↦ discreteCumPenalty f (n - 1))
  have hstart_int := (hid_F.integrable_iff).2 hlat_int
  let gF : ℕ → ℝ := fun n ↦ discreteCumPenalty f (n - 1)
  have hpeak_split : ∫ ω, discreteCumPenalty f (rounds 0 ω).peakAge ∂P =
      (P {ω | isEdge ω = true}).toReal * (∫ ω, discreteCumPenalty f (h_t_plus ω) ∂P) +
      (P {ω | isEdge ω = false}).toReal * (∫ ω, discreteCumPenalty f (h_l_plus ω) ∂P) := by
    rw [hpeak_eq]
    exact integral_mode_split_eq hmeas_e hint_ht hint_hl
      (hindep_ht.comp measurable_id (measurable_of_countable (discreteCumPenalty f)))
      (hindep_hl.comp measurable_id (measurable_of_countable (discreteCumPenalty f)))
  have hlat_split : ∫ ω, discreteCumPenalty f (roundLatency (rounds 0 ω) - 1) ∂P =
      (P {ω | isEdge ω = true}).toReal * (∫ ω, discreteCumPenalty f (D_t ω + D_e ω - 1) ∂P) +
      (P {ω | isEdge ω = false}).toReal * (∫ ω, discreteCumPenalty f (D_l ω - 1) ∂P) := by
    rw [hlat_eq]
    exact integral_mode_split_eq hmeas_e hint_DtDe hint_Dl
      (hindep_DtDe.comp measurable_id (measurable_of_countable gF))
      (hindep_Dl.comp measurable_id (measurable_of_countable gF))
  rw [integral_sub hpeak_int hstart_int, hid_F.integral_eq, hpeak_split, hlat_split,
    integral_sub hint_ht hint_DtDe, integral_sub hint_hl hint_Dl]
  ring

private lemma integral_roundLen_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rounds : ℕ → Ω → RoundRecord}
    {isEdge : Ω → Bool} {D_l D_t D_e h_l_plus h_t_plus : Ω → ℕ}
    (h_le : ∀ ω, (rounds 0 ω).startAge ≤ (rounds 0 ω).peakAge)
    (h_isEdge : ∀ ω, (rounds 0 ω).isEdge = isEdge ω)
    (h_Dl : ∀ ω, (rounds 0 ω).durL = D_l ω) (h_Dt : ∀ ω, (rounds 0 ω).durT = D_t ω)
    (h_De : ∀ ω, (rounds 0 ω).durE = D_e ω)
    (h_peak : ∀ ω, (rounds 0 ω).peakAge = if isEdge ω then h_t_plus ω else h_l_plus ω)
    (hid_start : IdentDistrib (fun ω ↦ (rounds 0 ω).startAge)
      (fun ω ↦ roundLatency (rounds 0 ω)) P P)
    (hmeas_e : Measurable isEdge)
    (hint_ht : Integrable (fun ω ↦ (h_t_plus ω : ℝ)) P)
    (hint_hl : Integrable (fun ω ↦ (h_l_plus ω : ℝ)) P)
    (hint_Dt : Integrable (fun ω ↦ (D_t ω : ℝ)) P)
    (hint_De : Integrable (fun ω ↦ (D_e ω : ℝ)) P)
    (hint_Dl : Integrable (fun ω ↦ (D_l ω : ℝ)) P)
    (hindep_ht : IndepFun isEdge h_t_plus P) (hindep_hl : IndepFun isEdge h_l_plus P)
    (hindep_DtDe : IndepFun isEdge (fun ω ↦ D_t ω + D_e ω) P) (hindep_Dl : IndepFun isEdge D_l P) :
    ∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P =
      (P {ω | isEdge ω = true}).toReal *
        ((∫ ω, (h_t_plus ω : ℝ) ∂P) - ((∫ ω, (D_t ω : ℝ) ∂P) + (∫ ω, (D_e ω : ℝ) ∂P) - 1)) +
      (P {ω | isEdge ω = false}).toReal *
        ((∫ ω, (h_l_plus ω : ℝ) ∂P) - ((∫ ω, (D_l ω : ℝ) ∂P) - 1)) := by
  have hlen_eq : (fun ω ↦ (roundLen (rounds 0 ω) : ℝ)) =
      fun ω ↦ ((rounds 0 ω).peakAge : ℝ) - ((rounds 0 ω).startAge : ℝ) + 1 := by
    ext ω; exact nat_cast_roundLen_eq (h_le ω)
  have hpeak_eq : (fun ω ↦ ((rounds 0 ω).peakAge : ℝ)) =
      fun ω ↦ if isEdge ω then (h_t_plus ω : ℝ) else (h_l_plus ω : ℝ) := by
    ext ω; rw [h_peak ω]; split_ifs <;> rfl
  have hlat_eq : (fun ω ↦ (roundLatency (rounds 0 ω) : ℝ)) =
      fun ω ↦ if isEdge ω then ((D_t ω : ℝ) + (D_e ω : ℝ)) else (D_l ω : ℝ) := by
    ext ω; rw [roundLatency_def, h_isEdge ω, h_Dt ω, h_De ω, h_Dl ω]; split_ifs <;> simp
  have hpeak_int : Integrable (fun ω ↦ ((rounds 0 ω).peakAge : ℝ)) P := by
    rw [hpeak_eq]; exact integrable_if_bool hmeas_e hint_ht hint_hl
  have hint_DtDe : Integrable (fun ω ↦ (D_t ω : ℝ) + (D_e ω : ℝ)) P := hint_Dt.add hint_De
  have hlat_int : Integrable (fun ω ↦ (roundLatency (rounds 0 ω) : ℝ)) P := by
    rw [hlat_eq]; exact integrable_if_bool hmeas_e hint_DtDe hint_Dl
  have hid_cast : IdentDistrib (fun ω ↦ ((rounds 0 ω).startAge : ℝ))
      (fun ω ↦ (roundLatency (rounds 0 ω) : ℝ)) P P :=
    hid_start.comp (measurable_of_countable fun n : ℕ ↦ (n : ℝ))
  have hstart_int := (hid_cast.integrable_iff).2 hlat_int
  have hpeak_split : ∫ ω, ((rounds 0 ω).peakAge : ℝ) ∂P =
      (P {ω | isEdge ω = true}).toReal * (∫ ω, (h_t_plus ω : ℝ) ∂P) +
      (P {ω | isEdge ω = false}).toReal * (∫ ω, (h_l_plus ω : ℝ) ∂P) := by
    rw [hpeak_eq]
    exact integral_mode_split_eq hmeas_e hint_ht hint_hl
      (hindep_ht.comp measurable_id (measurable_of_countable (Nat.cast : ℕ → ℝ)))
      (hindep_hl.comp measurable_id (measurable_of_countable (Nat.cast : ℕ → ℝ)))
  have hind_DtDe_real : IndepFun isEdge (fun ω ↦ (D_t ω : ℝ) + (D_e ω : ℝ)) P := by
    have hsum_eq : (fun ω ↦ (D_t ω : ℝ) + (D_e ω : ℝ)) =
        fun ω ↦ ((D_t ω + D_e ω : ℕ) : ℝ) := by ext ω; push_cast; rfl
    rw [hsum_eq]
    exact hindep_DtDe.comp measurable_id (measurable_of_countable (Nat.cast : ℕ → ℝ))
  have hlat_split : ∫ ω, (roundLatency (rounds 0 ω) : ℝ) ∂P =
      (P {ω | isEdge ω = true}).toReal * ((∫ ω, (D_t ω : ℝ) ∂P) + (∫ ω, (D_e ω : ℝ) ∂P)) +
      (P {ω | isEdge ω = false}).toReal * (∫ ω, (D_l ω : ℝ) ∂P) := by
    rw [hlat_eq]
    have hsp := integral_mode_split_eq hmeas_e hint_DtDe hint_Dl hind_DtDe_real
      (hindep_Dl.comp measurable_id (measurable_of_countable (Nat.cast : ℕ → ℝ)))
    rwa [integral_add hint_Dt hint_De] at hsp
  have hprob_sum := prob_true_add_false_eq_one P hmeas_e
  rw [hlen_eq, integral_add (f := fun ω ↦ ((rounds 0 ω).peakAge : ℝ) -
        ((rounds 0 ω).startAge : ℝ)) (g := fun _ ↦ (1 : ℝ)) (hpeak_int.sub hstart_int)
      (integrable_const (1 : ℝ)),
    integral_sub (f := fun ω ↦ ((rounds 0 ω).peakAge : ℝ))
      (g := fun ω ↦ ((rounds 0 ω).startAge : ℝ)) hpeak_int hstart_int,
    hid_cast.integral_eq, hpeak_split, hlat_split, integral_const, probReal_univ, smul_eq_mul,
    mul_one]
  calc (P {ω | isEdge ω = true}).toReal * (∫ ω, (h_t_plus ω : ℝ) ∂P) +
        (P {ω | isEdge ω = false}).toReal * (∫ ω, (h_l_plus ω : ℝ) ∂P) -
        ((P {ω | isEdge ω = true}).toReal * ((∫ ω, (D_t ω : ℝ) ∂P) + (∫ ω, (D_e ω : ℝ) ∂P)) +
          (P {ω | isEdge ω = false}).toReal * (∫ ω, (D_l ω : ℝ) ∂P)) + 1
      = (P {ω | isEdge ω = true}).toReal *
          ((∫ ω, (h_t_plus ω : ℝ) ∂P) - ((∫ ω, (D_t ω : ℝ) ∂P) + (∫ ω, (D_e ω : ℝ) ∂P) - 1)) +
        (P {ω | isEdge ω = false}).toReal *
          ((∫ ω, (h_l_plus ω : ℝ) ∂P) - ((∫ ω, (D_l ω : ℝ) ∂P) - 1)) -
        ((P {ω | isEdge ω = true}).toReal + (P {ω | isEdge ω = false}).toReal) + 1 := by ring
    _ = _ := by rw [hprob_sum]; ring

/-- **Lemma 1 (`2-Bound.tex` Lemma `thm_0`, `Appendix.tex:36-59`).**
For an i.i.d. regenerative single-device update-round process with nonnegative penalty `f`,
the expected time-average AoI penalty `(1 / K) * ∫ ω, ∑ k ∈ Icc 1 K, f (h k ω) ∂P` converges to
the weighted sum of expected per-round local and edge penalties. -/
theorem lemma_thm_0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : ℕ → ℝ) (hf_nonneg : ∀ x, 0 ≤ f x)
    (rounds : ℕ → Ω → RoundRecord) (h : ℕ → Ω → ℕ)
    (h_traj : ∀ ω, IsRoundTraj (fun c ↦ rounds c ω) (fun k ↦ h k ω))
    (h_meas_h : ∀ k, Measurable (fun ω ↦ h k ω))
    (h_meas_T : ∀ c, Measurable (fun ω ↦ (roundLen (rounds c ω) : ℝ≥0)))
    (h_meas_R : ∀ c, Measurable (fun ω ↦
      discreteCumPenalty f (rounds c ω).peakAge -
        discreteCumPenalty f ((rounds c ω).startAge - 1)))
    (hindep : iIndepFun (fun c ω ↦ ((roundLen (rounds c ω) : ℝ≥0),
       discreteCumPenalty f (rounds c ω).peakAge -
         discreteCumPenalty f ((rounds c ω).startAge - 1))) P)
    (hidT : ∀ c, IdentDistrib (fun ω ↦ (roundLen (rounds c ω) : ℝ≥0))
      (fun ω ↦ (roundLen (rounds 0 ω) : ℝ≥0)) P P)
    (hidR : ∀ c, IdentDistrib
      (fun ω ↦ discreteCumPenalty f (rounds c ω).peakAge -
        discreteCumPenalty f ((rounds c ω).startAge - 1))
      (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge -
        discreteCumPenalty f ((rounds 0 ω).startAge - 1)) P P)
    (hintT : Integrable (fun ω ↦ (roundLen (rounds 0 ω) : ℝ)) P)
    (hintR : Integrable (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge -
      discreteCumPenalty f ((rounds 0 ω).startAge - 1)) P)
    (isEdge : Ω → Bool) (D_l D_t D_e h_l_plus h_t_plus : Ω → ℕ)
    (h_isEdge : ∀ ω, (rounds 0 ω).isEdge = isEdge ω)
    (h_Dl : ∀ ω, (rounds 0 ω).durL = D_l ω) (h_Dt : ∀ ω, (rounds 0 ω).durT = D_t ω)
    (h_De : ∀ ω, (rounds 0 ω).durE = D_e ω)
    (h_peak : ∀ ω, (rounds 0 ω).peakAge = if isEdge ω then h_t_plus ω else h_l_plus ω)
    (hid_start : IdentDistrib (fun ω ↦ (rounds 0 ω).startAge)
      (fun ω ↦ roundLatency (rounds 0 ω)) P P)
    (hmeas_e : Measurable isEdge)
    (hint_ht : Integrable (fun ω ↦ discreteCumPenalty f (h_t_plus ω)) P)
    (hint_hl : Integrable (fun ω ↦ discreteCumPenalty f (h_l_plus ω)) P)
    (hint_DtDe : Integrable (fun ω ↦ discreteCumPenalty f (D_t ω + D_e ω - 1)) P)
    (hint_Dl : Integrable (fun ω ↦ discreteCumPenalty f (D_l ω - 1)) P)
    (hindep_ht : IndepFun isEdge h_t_plus P) (hindep_hl : IndepFun isEdge h_l_plus P)
    (hindep_DtDe : IndepFun isEdge (fun ω ↦ D_t ω + D_e ω) P) (hindep_Dl : IndepFun isEdge D_l P)
    (E_l E_t E_bar D_bar_l D_bar_t ρ_l ρ_t : ℝ)
    (hρ_t : (P {ω | isEdge ω = true}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
      (ρ_t * E_bar) / (E_t * D_bar_t))
    (hρ_l : (P {ω | isEdge ω = false}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
      (ρ_l * E_bar) / (E_l * D_bar_l)) :
    Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, f (h k ω) ∂P) atTop
      (𝓝 (((ρ_t * E_bar) / (E_t * D_bar_t)) *
            (∫ ω, discreteCumPenalty f (h_t_plus ω) -
              discreteCumPenalty f (D_t ω + D_e ω - 1) ∂P) +
          ((ρ_l * E_bar) / (E_l * D_bar_l)) *
            (∫ ω, discreteCumPenalty f (h_l_plus ω) -
              discreteCumPenalty f (D_l ω - 1) ∂P))) := by
  let T_round : ℕ → Ω → ℝ≥0 := fun c ω ↦ (roundLen (rounds c ω) : ℝ≥0)
  let R_round : ℕ → Ω → ℝ := fun c ω ↦
    discreteCumPenalty f (rounds c ω).peakAge - discreteCumPenalty f ((rounds c ω).startAge - 1)
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ k ∈ Finset.Icc 1 ⌊(t : ℝ)⌋₊, f (h k ω)
  have hzero : P {ω | T_round 0 ω = 0} < 1 := by
    have hempty : {ω | T_round 0 ω = 0} = ∅ := by
      ext ω
      have := roundLen_pos (rounds 0 ω)
      simp [T_round]
      omega
    rw [hempty, measure_empty]; exact zero_lt_one
  have hnonnegR : ∀ c ω, 0 ≤ R_round c ω := fun c ω ↦ by
    rcases (isRoundTraj_iff _ _).1 (h_traj ω) with ⟨hpos, hle, _⟩
    dsimp [R_round]
    rw [discreteCumPenalty_sub_eq_sum_Icc f (hpos c) (hle c)]
    exact Finset.sum_nonneg fun x _ ↦ hf_nonneg x
  have hWm : ∀ t : ℝ≥0, AEStronglyMeasurable (W t) P := fun t ↦
    (Finset.measurable_sum (Finset.Icc 1 ⌊(t : ℝ)⌋₊) fun k _ ↦
      (measurable_of_countable f).comp (h_meas_h k)).aestronglyMeasurable
  have hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat T_round t ω), R_round k ω) ≤
          W t ω ∧
        W t ω ≤ ∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat T_round t ω + 1),
          R_round k ω := by
    refine Eventually.of_forall fun ω t ↦ ?_
    have hdecomp := finite_horizon_round_decomp (fun c ↦ rounds c ω) (fun k ↦ h k ω)
      (h_traj ω) f ⌊(t : ℝ)⌋₊
    have hcount : TauCeti.Probability.renewalCountNat T_round t ω =
        completedRounds (fun c ↦ rounds c ω) ⌊(t : ℝ)⌋₊ :=
      completedRounds_eq_renewalCountNat rounds ω t
    rcases (isRoundTraj_iff _ _).1 (h_traj ω) with ⟨hpos, hle, _⟩
    have hres_nonneg := trailingResidual_nonneg (fun c ↦ rounds c ω) hf_nonneg ⌊(t : ℝ)⌋₊
    have hres_le := trailingResidual_le_roundPenalty (fun c ↦ rounds c ω) hf_nonneg ⌊(t : ℝ)⌋₊
      (hpos _) (hle _)
    rw [hcount, Finset.sum_range_succ]
    change _ ≤ W t ω ∧ W t ω ≤ _
    rw [show W t ω = ∑ k ∈ Finset.Icc 1 ⌊(t : ℝ)⌋₊, f (h k ω) from rfl, hdecomp]
    exact ⟨by linarith, by linarith⟩
  have hconv := tendsto_integral_sandwiched_renewal_sum_div
    h_meas_T h_meas_R hindep hidT hidR hzero (by simpa [T_round] using hintT) hintR
    hnonnegR hWm hW
  have hnat : Tendsto (fun K : ℕ ↦ (K : ℝ≥0)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; obtain ⟨N, hN⟩ := exists_nat_ge (b : ℝ)
    exact ⟨N, fun n hn ↦ by exact_mod_cast hN.trans (Nat.cast_le.2 hn)⟩
  have hseq := hconv.comp hnat
  have hlim_eq :
      (∫ ω, R_round 0 ω ∂P) / (∫ ω, (T_round 0 ω : ℝ) ∂P) =
        ((ρ_t * E_bar) / (E_t * D_bar_t)) *
          (∫ ω, discreteCumPenalty f (h_t_plus ω) - discreteCumPenalty f (D_t ω + D_e ω - 1) ∂P) +
        ((ρ_l * E_bar) / (E_l * D_bar_l)) *
          (∫ ω, discreteCumPenalty f (h_l_plus ω) - discreteCumPenalty f (D_l ω - 1) ∂P) := by
    have hrew := integral_roundReward_eq h_isEdge h_Dl h_Dt h_De h_peak hid_start hmeas_e
      hint_ht hint_hl hint_DtDe hint_Dl hindep_ht hindep_hl hindep_DtDe hindep_Dl
    change (∫ ω, discreteCumPenalty f (rounds 0 ω).peakAge -
        discreteCumPenalty f ((rounds 0 ω).startAge - 1) ∂P) /
      (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) = _
    rw [hrew, add_div, mul_div_right_comm, mul_div_right_comm, hρ_t, hρ_l]
  rw [hlim_eq] at hseq
  refine hseq.congr fun K ↦ ?_
  dsimp only [Function.comp_apply, W]
  simp only [NNReal.coe_natCast, Nat.floor_natCast]
  ring

/-- `limsup` equality corollary of `lemma_thm_0` via `Filter.Tendsto.limsup_eq`. -/
theorem lemma_thm_0_limsup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : ℕ → ℝ) (hf_nonneg : ∀ x, 0 ≤ f x)
    (rounds : ℕ → Ω → RoundRecord) (h : ℕ → Ω → ℕ)
    (h_traj : ∀ ω, IsRoundTraj (fun c ↦ rounds c ω) (fun k ↦ h k ω))
    (h_meas_h : ∀ k, Measurable (fun ω ↦ h k ω))
    (h_meas_T : ∀ c, Measurable (fun ω ↦ (roundLen (rounds c ω) : ℝ≥0)))
    (h_meas_R : ∀ c, Measurable (fun ω ↦
      discreteCumPenalty f (rounds c ω).peakAge -
        discreteCumPenalty f ((rounds c ω).startAge - 1)))
    (hindep : iIndepFun (fun c ω ↦ ((roundLen (rounds c ω) : ℝ≥0),
       discreteCumPenalty f (rounds c ω).peakAge -
         discreteCumPenalty f ((rounds c ω).startAge - 1))) P)
    (hidT : ∀ c, IdentDistrib (fun ω ↦ (roundLen (rounds c ω) : ℝ≥0))
      (fun ω ↦ (roundLen (rounds 0 ω) : ℝ≥0)) P P)
    (hidR : ∀ c, IdentDistrib
      (fun ω ↦ discreteCumPenalty f (rounds c ω).peakAge -
        discreteCumPenalty f ((rounds c ω).startAge - 1))
      (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge -
        discreteCumPenalty f ((rounds 0 ω).startAge - 1)) P P)
    (hintT : Integrable (fun ω ↦ (roundLen (rounds 0 ω) : ℝ)) P)
    (hintR : Integrable (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge -
      discreteCumPenalty f ((rounds 0 ω).startAge - 1)) P)
    (isEdge : Ω → Bool) (D_l D_t D_e h_l_plus h_t_plus : Ω → ℕ)
    (h_isEdge : ∀ ω, (rounds 0 ω).isEdge = isEdge ω)
    (h_Dl : ∀ ω, (rounds 0 ω).durL = D_l ω) (h_Dt : ∀ ω, (rounds 0 ω).durT = D_t ω)
    (h_De : ∀ ω, (rounds 0 ω).durE = D_e ω)
    (h_peak : ∀ ω, (rounds 0 ω).peakAge = if isEdge ω then h_t_plus ω else h_l_plus ω)
    (hid_start : IdentDistrib (fun ω ↦ (rounds 0 ω).startAge)
      (fun ω ↦ roundLatency (rounds 0 ω)) P P)
    (hmeas_e : Measurable isEdge)
    (hint_ht : Integrable (fun ω ↦ discreteCumPenalty f (h_t_plus ω)) P)
    (hint_hl : Integrable (fun ω ↦ discreteCumPenalty f (h_l_plus ω)) P)
    (hint_DtDe : Integrable (fun ω ↦ discreteCumPenalty f (D_t ω + D_e ω - 1)) P)
    (hint_Dl : Integrable (fun ω ↦ discreteCumPenalty f (D_l ω - 1)) P)
    (hindep_ht : IndepFun isEdge h_t_plus P) (hindep_hl : IndepFun isEdge h_l_plus P)
    (hindep_DtDe : IndepFun isEdge (fun ω ↦ D_t ω + D_e ω) P) (hindep_Dl : IndepFun isEdge D_l P)
    (E_l E_t E_bar D_bar_l D_bar_t ρ_l ρ_t : ℝ)
    (hρ_t : (P {ω | isEdge ω = true}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
      (ρ_t * E_bar) / (E_t * D_bar_t))
    (hρ_l : (P {ω | isEdge ω = false}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
      (ρ_l * E_bar) / (E_l * D_bar_l)) :
    limsup (fun K : ℕ ↦ (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, f (h k ω) ∂P) atTop =
      ((ρ_t * E_bar) / (E_t * D_bar_t)) *
        (∫ ω, discreteCumPenalty f (h_t_plus ω) - discreteCumPenalty f (D_t ω + D_e ω - 1) ∂P) +
      ((ρ_l * E_bar) / (E_l * D_bar_l)) *
        (∫ ω, discreteCumPenalty f (h_l_plus ω) - discreteCumPenalty f (D_l ω - 1) ∂P) :=
  (lemma_thm_0 f hf_nonneg rounds h h_traj h_meas_h h_meas_T h_meas_R hindep hidT hidR
    hintT hintR isEdge D_l D_t D_e h_l_plus h_t_plus h_isEdge h_Dl h_Dt h_De h_peak hid_start
    hmeas_e hint_ht hint_hl hint_DtDe hint_Dl hindep_ht hindep_hl hindep_DtDe hindep_Dl
    E_l E_t E_bar D_bar_l D_bar_t ρ_l ρ_t hρ_t hρ_l).limsup_eq

private lemma integral_roundLen_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rounds : ℕ → Ω → RoundRecord}
    (hintT : Integrable (fun ω ↦ (roundLen (rounds 0 ω) : ℝ)) P) :
    0 < ∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P := by
  calc (0 : ℝ) < 1 := zero_lt_one
    _ = ∫ _ω, (1 : ℝ) ∂P := by simp
    _ ≤ ∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P := integral_mono (integrable_const 1) hintT
      fun ω ↦ by exact_mod_cast roundLen_pos (rounds 0 ω)

private lemma nonneg_of_rate_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} {T ρ E_bar E D_bar : ℝ} (hT : 0 < T) (hEbar : 0 < E_bar) (hE : 0 < E)
    (hD : 0 < D_bar) (heq : (P s).toReal / T = (ρ * E_bar) / (E * D_bar)) : 0 ≤ ρ :=
  nonneg_of_mul_nonneg_left ((div_nonneg_iff.1 (heq ▸ div_nonneg ENNReal.toReal_nonneg
    hT.le)).elim (·.1) fun b ↦ absurd (mul_pos hE hD) (not_lt.2 b.2)) hEbar

/-- **Lemma 2 (`2-Bound.tex` Lemma `thm_0_1`, `Appendix.tex:61-85`): renewal round-length
normalization.** -/
theorem lemma_thm_0_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (rounds : ℕ → Ω → RoundRecord)
    (h_le : ∀ ω, (rounds 0 ω).startAge ≤ (rounds 0 ω).peakAge)
    (hintT : Integrable (fun ω ↦ (roundLen (rounds 0 ω) : ℝ)) P)
    (isEdge : Ω → Bool) (D_l D_t D_e h_l_plus h_t_plus : Ω → ℕ)
    (h_isEdge : ∀ ω, (rounds 0 ω).isEdge = isEdge ω)
    (h_Dl : ∀ ω, (rounds 0 ω).durL = D_l ω) (h_Dt : ∀ ω, (rounds 0 ω).durT = D_t ω)
    (h_De : ∀ ω, (rounds 0 ω).durE = D_e ω)
    (h_peak : ∀ ω, (rounds 0 ω).peakAge = if isEdge ω then h_t_plus ω else h_l_plus ω)
    (hid_start : IdentDistrib (fun ω ↦ (rounds 0 ω).startAge)
      (fun ω ↦ roundLatency (rounds 0 ω)) P P)
    (hmeas_e : Measurable isEdge)
    (hint_ht : Integrable (fun ω ↦ (h_t_plus ω : ℝ)) P)
    (hint_hl : Integrable (fun ω ↦ (h_l_plus ω : ℝ)) P)
    (hint_Dt : Integrable (fun ω ↦ (D_t ω : ℝ)) P)
    (hint_De : Integrable (fun ω ↦ (D_e ω : ℝ)) P)
    (hint_Dl : Integrable (fun ω ↦ (D_l ω : ℝ)) P)
    (hindep_ht : IndepFun isEdge h_t_plus P) (hindep_hl : IndepFun isEdge h_l_plus P)
    (hindep_DtDe : IndepFun isEdge (fun ω ↦ D_t ω + D_e ω) P) (hindep_Dl : IndepFun isEdge D_l P)
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e ρ_l ρ_t : ℝ)
    (hDl_bar : D_bar_l = ∫ ω, (D_l ω : ℝ) ∂P)
    (hDt_bar : D_bar_t = ∫ ω, (D_t ω : ℝ) ∂P)
    (hDe_bar : D_bar_e = ∫ ω, (D_e ω : ℝ) ∂P)
    (hρ_t : (P {ω | isEdge ω = true}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
      (ρ_t * E_bar) / (E_t * D_bar_t))
    (hρ_l : (P {ω | isEdge ω = false}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
      (ρ_l * E_bar) / (E_l * D_bar_l)) :
    ((ρ_t * E_bar) / (E_t * D_bar_t)) * ((∫ ω, (h_t_plus ω : ℝ) ∂P) - (D_bar_t + D_bar_e - 1)) +
      ((ρ_l * E_bar) / (E_l * D_bar_l)) * ((∫ ω, (h_l_plus ω : ℝ) ∂P) - (D_bar_l - 1)) = 1 := by
  have hT_pos := integral_roundLen_pos hintT
  have hlen := integral_roundLen_eq h_le h_isEdge h_Dl h_Dt h_De h_peak hid_start hmeas_e
    hint_ht hint_hl hint_Dt hint_De hint_Dl hindep_ht hindep_hl hindep_DtDe hindep_Dl
  rw [← hDt_bar, ← hDe_bar, ← hDl_bar] at hlen
  calc ((ρ_t * E_bar) / (E_t * D_bar_t)) *
        ((∫ ω, (h_t_plus ω : ℝ) ∂P) - (D_bar_t + D_bar_e - 1)) +
        ((ρ_l * E_bar) / (E_l * D_bar_l)) *
        ((∫ ω, (h_l_plus ω : ℝ) ∂P) - (D_bar_l - 1))
      = ((P {ω | isEdge ω = true}).toReal *
            ((∫ ω, (h_t_plus ω : ℝ) ∂P) - (D_bar_t + D_bar_e - 1)) +
          (P {ω | isEdge ω = false}).toReal *
            ((∫ ω, (h_l_plus ω : ℝ) ∂P) - (D_bar_l - 1))) /
          (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) := by
        rw [← hρ_t, ← hρ_l, add_div, mul_div_right_comm, mul_div_right_comm]
    _ = (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) := by
        rw [hlen]
    _ = 1 := div_self hT_pos.ne'

/-- Achievable single-device **P1** `limsup` objective values over i.i.d. regenerative round
policies (`1-System.tex:53-69`, `2-Bound.tex:10-24`). -/
def p1SingleVals {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → ℝ)
    (E_l E_t E_bar D_bar_l D_bar_t : ℝ) (D_l D_t D_e : Ω → ℕ) : Set ℝ :=
  {y | ∃ (rounds : ℕ → Ω → RoundRecord) (h : ℕ → Ω → ℕ) (isEdge : Ω → Bool)
      (h_l_plus h_t_plus : Ω → ℕ) (ρ_l ρ_t : ℝ),
    (∀ ω, IsRoundTraj (fun c ↦ rounds c ω) (fun k ↦ h k ω)) ∧
    (∀ k, Measurable (fun ω ↦ h k ω)) ∧
    (∀ c, Measurable (fun ω ↦ (roundLen (rounds c ω) : ℝ≥0))) ∧
    (∀ c, Measurable (fun ω ↦ discreteCumPenalty f (rounds c ω).peakAge -
      discreteCumPenalty f ((rounds c ω).startAge - 1))) ∧
    iIndepFun (fun c ω ↦ ((roundLen (rounds c ω) : ℝ≥0), discreteCumPenalty f
      (rounds c ω).peakAge - discreteCumPenalty f ((rounds c ω).startAge - 1))) P ∧
    (∀ c, IdentDistrib (fun ω ↦ (roundLen (rounds c ω) : ℝ≥0))
      (fun ω ↦ (roundLen (rounds 0 ω) : ℝ≥0)) P P) ∧
    (∀ c, IdentDistrib
      (fun ω ↦ discreteCumPenalty f (rounds c ω).peakAge -
        discreteCumPenalty f ((rounds c ω).startAge - 1))
      (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge -
        discreteCumPenalty f ((rounds 0 ω).startAge - 1)) P P) ∧
    Integrable (fun ω ↦ (roundLen (rounds 0 ω) : ℝ)) P ∧
    Integrable (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge -
      discreteCumPenalty f ((rounds 0 ω).startAge - 1)) P ∧
    (∀ ω, (rounds 0 ω).isEdge = isEdge ω) ∧ (∀ ω, (rounds 0 ω).durL = D_l ω) ∧
    (∀ ω, (rounds 0 ω).durT = D_t ω) ∧ (∀ ω, (rounds 0 ω).durE = D_e ω) ∧
    (∀ ω, (rounds 0 ω).peakAge = if isEdge ω then h_t_plus ω else h_l_plus ω) ∧
    IdentDistrib (fun ω ↦ (rounds 0 ω).startAge) (fun ω ↦ roundLatency (rounds 0 ω)) P P ∧
    Measurable isEdge ∧ Integrable (fun ω ↦ discreteCumPenalty f (h_t_plus ω)) P ∧
    Integrable (fun ω ↦ discreteCumPenalty f (h_l_plus ω)) P ∧
    Integrable (fun ω ↦ (h_t_plus ω : ℝ)) P ∧ Integrable (fun ω ↦ (h_l_plus ω : ℝ)) P ∧
    IndepFun isEdge h_t_plus P ∧ IndepFun isEdge h_l_plus P ∧
    IndepFun isEdge (fun ω ↦ D_t ω + D_e ω) P ∧ IndepFun isEdge D_l P ∧
    (P {ω | isEdge ω = true}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
      (ρ_t * E_bar) / (E_t * D_bar_t) ∧
    (P {ω | isEdge ω = false}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
      (ρ_l * E_bar) / (E_l * D_bar_l) ∧ ρ_l + ρ_t ≤ 1 ∧
    y = limsup (fun K : ℕ ↦ (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, f (h k ω) ∂P) atTop}

/-- Membership characterization for `p1SingleVals`. -/
@[simp]
theorem mem_p1SingleVals_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → ℝ}
    {E_l E_t E_bar D_bar_l D_bar_t : ℝ} {D_l D_t D_e : Ω → ℕ} {y : ℝ} :
    y ∈ p1SingleVals P f E_l E_t E_bar D_bar_l D_bar_t D_l D_t D_e ↔
      ∃ (rounds : ℕ → Ω → RoundRecord) (h : ℕ → Ω → ℕ) (isEdge : Ω → Bool)
          (h_l_plus h_t_plus : Ω → ℕ) (ρ_l ρ_t : ℝ),
        (∀ ω, IsRoundTraj (fun c ↦ rounds c ω) (fun k ↦ h k ω)) ∧
        (∀ k, Measurable (fun ω ↦ h k ω)) ∧
        (∀ c, Measurable (fun ω ↦ (roundLen (rounds c ω) : ℝ≥0))) ∧
        (∀ c, Measurable (fun ω ↦ discreteCumPenalty f (rounds c ω).peakAge -
          discreteCumPenalty f ((rounds c ω).startAge - 1))) ∧
        iIndepFun (fun c ω ↦ ((roundLen (rounds c ω) : ℝ≥0), discreteCumPenalty f
          (rounds c ω).peakAge - discreteCumPenalty f ((rounds c ω).startAge - 1))) P ∧
        (∀ c, IdentDistrib (fun ω ↦ (roundLen (rounds c ω) : ℝ≥0))
          (fun ω ↦ (roundLen (rounds 0 ω) : ℝ≥0)) P P) ∧
        (∀ c, IdentDistrib (fun ω ↦ discreteCumPenalty f (rounds c ω).peakAge -
            discreteCumPenalty f ((rounds c ω).startAge - 1))
          (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge -
            discreteCumPenalty f ((rounds 0 ω).startAge - 1)) P P) ∧
        Integrable (fun ω ↦ (roundLen (rounds 0 ω) : ℝ)) P ∧
        Integrable (fun ω ↦ discreteCumPenalty f (rounds 0 ω).peakAge -
          discreteCumPenalty f ((rounds 0 ω).startAge - 1)) P ∧
        (∀ ω, (rounds 0 ω).isEdge = isEdge ω) ∧ (∀ ω, (rounds 0 ω).durL = D_l ω) ∧
        (∀ ω, (rounds 0 ω).durT = D_t ω) ∧ (∀ ω, (rounds 0 ω).durE = D_e ω) ∧
        (∀ ω, (rounds 0 ω).peakAge = if isEdge ω then h_t_plus ω else h_l_plus ω) ∧
        IdentDistrib (fun ω ↦ (rounds 0 ω).startAge) (fun ω ↦ roundLatency (rounds 0 ω)) P P ∧
        Measurable isEdge ∧ Integrable (fun ω ↦ discreteCumPenalty f (h_t_plus ω)) P ∧
        Integrable (fun ω ↦ discreteCumPenalty f (h_l_plus ω)) P ∧
        Integrable (fun ω ↦ (h_t_plus ω : ℝ)) P ∧ Integrable (fun ω ↦ (h_l_plus ω : ℝ)) P ∧
        IndepFun isEdge h_t_plus P ∧ IndepFun isEdge h_l_plus P ∧
        IndepFun isEdge (fun ω ↦ D_t ω + D_e ω) P ∧ IndepFun isEdge D_l P ∧
        (P {ω | isEdge ω = true}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
          (ρ_t * E_bar) / (E_t * D_bar_t) ∧
        (P {ω | isEdge ω = false}).toReal / (∫ ω, (roundLen (rounds 0 ω) : ℝ) ∂P) =
          (ρ_l * E_bar) / (E_l * D_bar_l) ∧ ρ_l + ρ_t ≤ 1 ∧
        y = limsup (fun K : ℕ ↦ (1 / (K : ℝ)) *
          ∫ ω, ∑ k ∈ Finset.Icc 1 K, f (h k ω) ∂P) atTop := Iff.rfl

/-- **Lemma 2 (`2-Bound.tex` Lemma `thm_0_1`, `Appendix.tex:61-85`)**: the infimum of the
single-device relaxation **P2** (`p2SingleVals`) is no larger than that of **P1**
(`p1SingleVals`). -/
theorem p2_inf_le_p1_inf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e : ℝ}
    (hEl : 0 < E_l) (hEt : 0 < E_t) (hEbar : 0 < E_bar)
    (hDl_pos : 0 < D_bar_l) (hDt_pos : 0 < D_bar_t)
    {D_l D_t D_e : Ω → ℕ}
    (hint_DtDe : Integrable (fun ω ↦ discreteCumPenalty f (D_t ω + D_e ω - 1)) P)
    (hint_FDl : Integrable (fun ω ↦ discreteCumPenalty f (D_l ω - 1)) P)
    (hint_Dt : Integrable (fun ω ↦ (D_t ω : ℝ)) P)
    (hint_De : Integrable (fun ω ↦ (D_e ω : ℝ)) P)
    (hint_Dl : Integrable (fun ω ↦ (D_l ω : ℝ)) P)
    (hDl_bar : D_bar_l = ∫ ω, (D_l ω : ℝ) ∂P)
    (hDt_bar : D_bar_t = ∫ ω, (D_t ω : ℝ) ∂P)
    (hDe_bar : D_bar_e = ∫ ω, (D_e ω : ℝ) ∂P)
    (hne : (p1SingleVals P f E_l E_t E_bar D_bar_l D_bar_t D_l D_t D_e).Nonempty) :
    sInf (p2SingleVals P f E_l E_t E_bar D_bar_l D_bar_t D_bar_e D_l D_t D_e) ≤
      sInf (p1SingleVals P f E_l E_t E_bar D_bar_l D_bar_t D_l D_t D_e) := by
  have hbdd : BddBelow (p2SingleVals P f E_l E_t E_bar D_bar_l D_bar_t D_bar_e D_l D_t D_e) := by
    refine ⟨-((E_bar / (E_t * D_bar_t)) *
        ∫ ω, discreteCumPenalty f (D_t ω + D_e ω - 1) ∂P +
      (E_bar / (E_l * D_bar_l)) * ∫ ω, discreteCumPenalty f (D_l ω - 1) ∂P), fun y hy ↦ ?_⟩
    rw [mem_p2SingleVals_iff] at hy
    rcases hy with ⟨h_l_plus, h_t_plus, ρ_l, ρ_t, hρl0, hρt0, hρsum, hintFht, hintFhl, _, _, _, rfl⟩
    rw [p2SingleObj_def, integral_sub hintFht hint_DtDe, integral_sub hintFhl hint_FDl]
    have hnn (g : Ω → ℕ) : 0 ≤ ∫ ω, discreteCumPenalty f (g ω) ∂P :=
      integral_nonneg fun _ ↦ discreteCumPenalty_nonneg hf_nonneg _
    have hmul {E D ρ : ℝ} (hE : 0 < E) (hD : 0 < D) (hρ : ρ ≤ 1) (g : Ω → ℕ) :
        ((ρ * E_bar) / (E * D)) * ∫ ω, discreteCumPenalty f (g ω) ∂P ≤
          (E_bar / (E * D)) * ∫ ω, discreteCumPenalty f (g ω) ∂P :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hρ hEbar.le).trans_eq (one_mul _)) (by positivity)) (hnn _)
    linarith [mul_nonneg (by positivity : 0 ≤ (ρ_t * E_bar) / (E_t * D_bar_t)) (hnn h_t_plus),
      mul_nonneg (by positivity : 0 ≤ (ρ_l * E_bar) / (E_l * D_bar_l)) (hnn h_l_plus),
      hmul hEt hDt_pos (by linarith : ρ_t ≤ 1) (fun ω ↦ D_t ω + D_e ω - 1),
      hmul hEl hDl_pos (by linarith : ρ_l ≤ 1) (fun ω ↦ D_l ω - 1)]
  refine csInf_le_csInf hbdd hne fun y hy ↦ ?_
  rw [mem_p1SingleVals_iff] at hy
  rcases hy with ⟨rounds, h, isEdge, h_l_plus, h_t_plus, ρ_l, ρ_t, htraj, hm_h, hm_T, hm_R, hindep,
    hidT, hidR, hintT, hintR, hisE, hDl, hDt, hDe, hpeak, hid_s, hme, hintFht, hintFhl, hintht,
    hinthl, hind_ht, hind_hl, hind_DtDe, hind_Dl, hρ_t, hρ_l, hρsum, rfl⟩
  have hT_pos := integral_roundLen_pos hintT
  have hρl0 := nonneg_of_rate_eq hT_pos hEbar hEl hDl_pos hρ_l
  have hρt0 := nonneg_of_rate_eq hT_pos hEbar hEt hDt_pos hρ_t
  have hnorm := lemma_thm_0_1 rounds (fun ω ↦ ((isRoundTraj_iff _ _).1 (htraj ω)).2.1 0) hintT
    isEdge D_l D_t D_e h_l_plus h_t_plus hisE hDl hDt hDe hpeak hid_s hme hintht hinthl hint_Dt
    hint_De hint_Dl hind_ht hind_hl hind_DtDe hind_Dl E_l E_t E_bar D_bar_l D_bar_t D_bar_e ρ_l ρ_t
    hDl_bar hDt_bar hDe_bar hρ_t hρ_l
  have hobj := lemma_thm_0_limsup f hf_nonneg rounds h htraj hm_h hm_T hm_R hindep hidT hidR hintT
    hintR isEdge D_l D_t D_e h_l_plus h_t_plus hisE hDl hDt hDe hpeak hid_s hme hintFht hintFhl
    hint_DtDe hint_FDl hind_ht hind_hl hind_DtDe hind_Dl E_l E_t E_bar D_bar_l D_bar_t ρ_l ρ_t
    hρ_t hρ_l
  rw [mem_p2SingleVals_iff]
  exact ⟨h_l_plus, h_t_plus, ρ_l, ρ_t, hρl0, hρt0, hρsum, hintFht, hintFhl, hintht, hinthl, hnorm,
    hobj.trans (p2SingleObj_def P f E_l E_t E_bar D_bar_l D_bar_t D_l D_t D_e h_l_plus h_t_plus
      ρ_l ρ_t).symm⟩

/-- **Non-updating policy residual witness (`Appendix.tex:45-48`).**
For `f(x) = 1 - 1 / (x + 1)` and the never-updating `aoiStep` trajectory (`h(0) = 0`,
`h(k + 1) = aoiStep (h k) 1 false = k + 1`, `ρ_l = ρ_t = 0`), the time-average penalty has
limit (and `limsup`) `1` while the renewal RHS vanishes (`0 ≠ 1`). -/
theorem nonupdating_policy_residual_witness :
    let f : ℕ → ℝ := fun x ↦ 1 - 1 / ((x : ℝ) + 1)
    let h : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ aoiStep prev 1 false)
    (∀ k, h k = k) ∧ Monotone f ∧ (∀ x, 0 ≤ f x) ∧
    Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, f (h k)) atTop (𝓝 1) ∧
    limsup (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, f (h k)) atTop = 1 ∧
    (0 : ℝ) ≠ 1 := by
  intro f h
  have hh : ∀ k, h k = k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => change aoiStep (h k) 1 false = k + 1; rw [aoiStep_false, ih]
  have hmono : Monotone f := fun a b hab ↦ by
    have : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by gcongr
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (a : ℝ) + 1) this]
  have hnonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    have : (1 : ℝ) ≤ (x : ℝ) + 1 := by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
    linarith [div_le_one_of_le₀ this (by positivity : (0 : ℝ) ≤ (x : ℝ) + 1)]
  have htend : Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, f k) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * (N : ℝ) / ε)
    refine ⟨max 1 (max N M), fun K hK ↦ ?_⟩
    have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
    have hKM : M ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hsum_eq : ∑ k ∈ Finset.Icc 1 K, f k =
        (K : ℝ) - ∑ k ∈ Finset.Icc 1 K, (1 / ((k : ℝ) + 1)) := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have havg : (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, f k =
        1 - (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 / ((k : ℝ) + 1)) := by
      rw [hsum_eq, mul_sub, one_div, inv_mul_cancel₀ hKpos.ne']
    rw [Real.dist_eq, havg, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))]
    have hhead : ∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) + 1)) ≤ (N : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ div_le_one_of_le₀
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)).trans_eq
        (by simp [Nat.card_Icc])
    have htail : ∑ k ∈ Finset.Icc (N + 1) K, (1 / ((k : ℝ) + 1)) ≤ (K : ℝ) * (ε / 2) := by
      refine (Finset.sum_le_sum (s := Finset.Icc (N + 1) K) (g := fun _ ↦ 1 / ((N : ℝ) + 1))
        fun k hk ↦ one_div_le_one_div_of_le (by positivity)
          (by have := Nat.le_of_succ_le (Finset.mem_Icc.1 hk).1; gcongr)).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast (by omega : K + 1 - (N + 1) ≤ K))
        hN.le (by positivity) (by positivity)
    have hbound : ∑ k ∈ Finset.Icc 1 K, (1 / ((k : ℝ) + 1)) ≤ (N : ℝ) + (K : ℝ) * (ε / 2) := by
      rw [show Finset.Icc 1 K = Finset.Icc 1 N ∪ Finset.Icc (N + 1) K by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
          simp only [Finset.mem_Icc] at hk1 hk2; omega)]
      exact add_le_add hhead htail
    have hNK : (N : ℝ) / (K : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hKpos]; linarith [(div_lt_iff₀ hε).1 (hM.trans_le (Nat.cast_le.2 hKM))]
    calc (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 / ((k : ℝ) + 1))
        ≤ (1 / (K : ℝ)) * ((N : ℝ) + (K : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (N : ℝ) / (K : ℝ) + ε / 2 := by
          rw [mul_add, one_div, ← div_eq_inv_mul, ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
      _ < ε := by linarith
  have htend_h :
      Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, f (h k)) atTop (𝓝 1) := by
    simpa only [hh] using htend
  exact ⟨hh, hmono, hnonneg, htend_h, htend_h.limsup_eq, zero_ne_one⟩

/-! ## 4. Continuous Extension, Jensen, Problem P3, and Problem P4 Lower Bound -/

/-- **Integral dominance (`2-Bound.tex:50`).**
If `f_tilde` is monotone, agrees with `f` on `ℕ`, and `0 ≤ f 0`, then `F̃(h) ≤ F(h)`. -/
theorem extCumPenalty_le_discreteCumPenalty {f : ℕ → ℝ} {f_tilde : ℝ → ℝ}
    (hmono : Monotone f_tilde) (hagree : ∀ n : ℕ, f_tilde n = f n) (h0 : 0 ≤ f 0) (h : ℕ) :
    extCumPenalty f_tilde h ≤ discreteCumPenalty f h := by
  induction h with
  | zero => rw [Nat.cast_zero, extCumPenalty_zero, discreteCumPenalty_zero]; exact h0
  | @succ h ih =>
    rw [extCumPenalty_def, Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hmono.intervalIntegrable (a := 0) (b := h))
        (hmono.intervalIntegrable (a := h) (b := (h : ℝ) + 1)),
      ← extCumPenalty_def, discreteCumPenalty_succ]
    have hstep : ∫ x in (h : ℝ)..((h : ℝ) + 1), f_tilde x ≤ f (h + 1) := by
      have hint : ∫ _x in (h : ℝ)..((h : ℝ) + 1), f (h + 1) = f (h + 1) := by
        simp [intervalIntegral.integral_const]
      rw [← hint]
      refine intervalIntegral.integral_mono_on (by linarith)
        hmono.intervalIntegrable intervalIntegrable_const fun x hx ↦ ?_
      exact (hmono (by simpa using hx.2 : x ≤ ((h + 1 : ℕ) : ℝ))).trans_eq (hagree (h + 1))
    linarith

/-- Continuity of `extCumPenalty f_tilde` for any monotone function `f_tilde`. -/
theorem continuous_extCumPenalty {f_tilde : ℝ → ℝ} (hmono : Monotone f_tilde) :
    Continuous (extCumPenalty f_tilde) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := max |f_tilde (x₀ - 1)| |f_tilde (x₀ + 1)| + 1
  have hC : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min one_pos (div_pos hε hC), fun {x} hx ↦ ?_⟩
  have hx1 : |x - x₀| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hx) (min_le_left _ _)
  have hx2 : |x - x₀| < ε / C :=
    lt_of_lt_of_le (by simpa [Real.dist_eq] using hx) (min_le_right _ _)
  have hdiff : extCumPenalty f_tilde x - extCumPenalty f_tilde x₀ =
      ∫ t in x₀..x, f_tilde t := by
    rw [extCumPenalty_def, extCumPenalty_def]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hmono.intervalIntegrable (μ := volume) (a := 0) (b := x₀))
      (hmono.intervalIntegrable (μ := volume) (a := x₀) (b := x))
    linarith
  have hbound : ∀ t ∈ Set.uIoc x₀ x, ‖f_tilde t‖ ≤ C := fun t ht ↦ by
    have hlo : x₀ - 1 ≤ t := by rcases Set.mem_uIoc.1 ht with h | h <;> linarith [(abs_lt.1 hx1).1]
    have hhi : t ≤ x₀ + 1 := by rcases Set.mem_uIoc.1 ht with h | h <;> linarith [(abs_lt.1 hx1).2]
    rw [Real.norm_eq_abs]
    linarith [abs_le_max_abs_abs (hmono hlo) (hmono hhi)]
  rw [Real.dist_eq, ← Real.norm_eq_abs, hdiff]
  calc ‖∫ t in x₀..x, f_tilde t‖ ≤ C * |x - x₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx2 hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- **Jensen's inequality for peak ages (`2-Bound.tex:53-56`).** -/
theorem jensen_peak_age {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → ℝ} {f_tilde : ℝ → ℝ}
    (hmono : Monotone f_tilde) (hagree : ∀ n : ℕ, f_tilde n = f n) (h0 : 0 ≤ f 0)
    {h_plus : Ω → ℕ}
    (hint_h : Integrable (fun ω ↦ (h_plus ω : ℝ)) P)
    (hint_F : Integrable (fun ω ↦ discreteCumPenalty f (h_plus ω)) P) :
    extCumPenalty f_tilde (∫ ω, (h_plus ω : ℝ) ∂P) ≤
      ∫ ω, discreteCumPenalty f (h_plus ω) ∂P := by
  have hnonneg_ext (n : ℕ) : 0 ≤ extCumPenalty f_tilde n := by
    rw [extCumPenalty_def]
    refine intervalIntegral.integral_nonneg (Nat.cast_nonneg n) fun x hx ↦ ?_
    have hft0 : f_tilde (0 : ℕ) = f 0 := hagree 0
    rw [Nat.cast_zero] at hft0
    linarith [hmono hx.1]
  have hint_ext : Integrable (fun ω ↦ extCumPenalty f_tilde (h_plus ω : ℝ)) P :=
    hint_F.mono'
      ((continuous_extCumPenalty hmono).comp_aestronglyMeasurable hint_h.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnonneg_ext (h_plus ω))]
        exact extCumPenalty_le_discreteCumPenalty hmono hagree h0 (h_plus ω))
  have hjensen := (convexOn_extCumPenalty_Ici (hmono.monotoneOn _)).map_integral_le
    (continuous_extCumPenalty hmono).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ Nat.cast_nonneg (h_plus ω)) hint_h hint_ext
  have hdom := integral_mono hint_ext hint_F fun ω ↦
    extCumPenalty_le_discreteCumPenalty hmono hagree h0 (h_plus ω)
  exact hjensen.trans hdom

/-- **Optimal solution of single-device relaxation P3 (`2-Bound.tex:60-72`).** -/
theorem p3_optimal_solution {f_tilde : ℝ → ℝ} (hmono : Monotone f_tilde)
    {a b c d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcon : b * (y - d) + a * (x - c) = 1) :
    let G := (1 + a * c + b * d) / (a + b)
    0 ≤ G ∧ b * (G - d) + a * (G - c) = 1 ∧
    (a + b) * extCumPenalty f_tilde G ≤ a * extCumPenalty f_tilde x + b * extCumPenalty f_tilde y ∧
    (a + b) * extCumPenalty f_tilde G =
      a * extCumPenalty f_tilde G + b * extCumPenalty f_tilde G := by
  intro G
  have hG_feas : b * (G - d) + a * (G - c) = 1 := by
    dsimp [G]; field_simp [hab.ne']; ring
  have hG_comb : G = (a / (a + b)) • x + (b / (a + b)) • y := by
    dsimp [G, smul_eq_mul]
    rw [← (by linarith : a * x + b * y = 1 + a * c + b * d)]
    field_simp [hab.ne']
  have hconv := (convexOn_extCumPenalty_Ici (hmono.monotoneOn _)).2 hx hy
    (div_nonneg ha hab.le) (div_nonneg hb hab.le) (by field_simp [hab.ne'])
  rw [← hG_comb] at hconv
  have hmul : (a + b) * extCumPenalty f_tilde G ≤
      (a + b) * ((a / (a + b)) * extCumPenalty f_tilde x +
        (b / (a + b)) * extCumPenalty f_tilde y) :=
    mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hconv) hab.le
  have hrhs : (a + b) * ((a / (a + b)) * extCumPenalty f_tilde x +
      (b / (a + b)) * extCumPenalty f_tilde y) =
      a * extCumPenalty f_tilde x + b * extCumPenalty f_tilde y := by
    field_simp [hab.ne']
  exact ⟨by dsimp [G]; positivity, hG_feas, hmul.trans_eq hrhs, by ring⟩

/-- Identification of the P3 optimizer `G` with `singleOptAge`. -/
theorem p3_opt_eq_singleOptAge (E_l E_t E_bar D_bar_l D_bar_t D_bar_e ρ_l ρ_t : ℝ) :
    let a := (E_bar / (E_l * D_bar_l)) * ρ_l
    let b := (E_bar / (E_t * D_bar_t)) * ρ_t
    let c := D_bar_l - 1
    let d := D_bar_t + D_bar_e - 1
    (1 + a * c + b * d) / (a + b) =
      singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e ρ_l ρ_t := by
  rw [singleOptAge_def]; ring

/-- **Multi-device Problem P4 lower bound (`2-Bound.tex:82-100`).**
Combines `lemma_thm_0_limsup`, `lemma_thm_0_1`, `jensen_peak_age`, `p3_optimal_solution`,
and the relaxed channel and energy constraints across devices `n : ι` to prove both
`(ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar` and that `p4Obj ... ρ_l ρ_t` lower-bounds the sum
of time-average AoI penalties. -/
theorem p4_lower_bound {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ)
    (f : ι → ℕ → ℝ) (f_tilde : ι → ℝ → ℝ)
    (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (hmono : ∀ n, Monotone (f_tilde n)) (hagree : ∀ n (m : ℕ), f_tilde n m = f n m)
    (rounds : ι → ℕ → Ω → RoundRecord) (h : ι → ℕ → Ω → ℕ)
    (h_traj : ∀ n ω, IsRoundTraj (fun c ↦ rounds n c ω) (fun k ↦ h n k ω))
    (h_meas_h : ∀ n k, Measurable (fun ω ↦ h n k ω))
    (h_meas_T : ∀ n c, Measurable (fun ω ↦ (roundLen (rounds n c ω) : ℝ≥0)))
    (h_meas_R : ∀ n c, Measurable (fun ω ↦
      discreteCumPenalty (f n) (rounds n c ω).peakAge -
        discreteCumPenalty (f n) ((rounds n c ω).startAge - 1)))
    (hindep : ∀ n, iIndepFun (fun c ω ↦ ((roundLen (rounds n c ω) : ℝ≥0),
      discreteCumPenalty (f n) (rounds n c ω).peakAge -
        discreteCumPenalty (f n) ((rounds n c ω).startAge - 1))) P)
    (hidT : ∀ n c, IdentDistrib (fun ω ↦ (roundLen (rounds n c ω) : ℝ≥0))
      (fun ω ↦ (roundLen (rounds n 0 ω) : ℝ≥0)) P P)
    (hidR : ∀ n c, IdentDistrib
      (fun ω ↦ discreteCumPenalty (f n) (rounds n c ω).peakAge -
        discreteCumPenalty (f n) ((rounds n c ω).startAge - 1))
      (fun ω ↦ discreteCumPenalty (f n) (rounds n 0 ω).peakAge -
        discreteCumPenalty (f n) ((rounds n 0 ω).startAge - 1)) P P)
    (hintT : ∀ n, Integrable (fun ω ↦ (roundLen (rounds n 0 ω) : ℝ)) P)
    (hintR : ∀ n, Integrable (fun ω ↦ discreteCumPenalty (f n) (rounds n 0 ω).peakAge -
      discreteCumPenalty (f n) ((rounds n 0 ω).startAge - 1)) P)
    (isEdge : ι → Ω → Bool) (D_l D_t D_e h_l_plus h_t_plus : ι → Ω → ℕ)
    (h_isEdge : ∀ n ω, (rounds n 0 ω).isEdge = isEdge n ω)
    (h_Dl : ∀ n ω, (rounds n 0 ω).durL = D_l n ω)
    (h_Dt : ∀ n ω, (rounds n 0 ω).durT = D_t n ω)
    (h_De : ∀ n ω, (rounds n 0 ω).durE = D_e n ω)
    (h_Dl_pos : ∀ n ω, 1 ≤ D_l n ω) (h_Dt_pos : ∀ n ω, 1 ≤ D_t n ω)
    (h_peak : ∀ n ω, (rounds n 0 ω).peakAge = if isEdge n ω then h_t_plus n ω else h_l_plus n ω)
    (hid_start : ∀ n, IdentDistrib (fun ω ↦ (rounds n 0 ω).startAge)
      (fun ω ↦ roundLatency (rounds n 0 ω)) P P)
    (hmeas_e : ∀ n, Measurable (isEdge n))
    (hint_Fht : ∀ n, Integrable (fun ω ↦ discreteCumPenalty (f n) (h_t_plus n ω)) P)
    (hint_Fhl : ∀ n, Integrable (fun ω ↦ discreteCumPenalty (f n) (h_l_plus n ω)) P)
    (hint_DtDe : ∀ n, Integrable (fun ω ↦ discreteCumPenalty (f n) (D_t n ω + D_e n ω - 1)) P)
    (hint_FDl : ∀ n, Integrable (fun ω ↦ discreteCumPenalty (f n) (D_l n ω - 1)) P)
    (hint_ht : ∀ n, Integrable (fun ω ↦ (h_t_plus n ω : ℝ)) P)
    (hint_hl : ∀ n, Integrable (fun ω ↦ (h_l_plus n ω : ℝ)) P)
    (hint_Dt : ∀ n, Integrable (fun ω ↦ (D_t n ω : ℝ)) P)
    (hint_De : ∀ n, Integrable (fun ω ↦ (D_e n ω : ℝ)) P)
    (hint_Dl : ∀ n, Integrable (fun ω ↦ (D_l n ω : ℝ)) P)
    (hindep_ht : ∀ n, IndepFun (isEdge n) (h_t_plus n) P)
    (hindep_hl : ∀ n, IndepFun (isEdge n) (h_l_plus n) P)
    (hindep_DtDe : ∀ n, IndepFun (isEdge n) (fun ω ↦ D_t n ω + D_e n ω) P)
    (hindep_Dl : ∀ n, IndepFun (isEdge n) (D_l n) P)
    (E_l E_t E_bar ρ_l ρ_t : ι → ℝ)
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n)
    (hρ_t : ∀ n, (P {ω | isEdge n ω = true}).toReal /
        (∫ ω, (roundLen (rounds n 0 ω) : ℝ) ∂P) =
      (ρ_t n * E_bar n) / (E_t n * ∫ ω, (D_t n ω : ℝ) ∂P))
    (hρ_l : ∀ n, (P {ω | isEdge n ω = false}).toReal /
        (∫ ω, (roundLen (rounds n 0 ω) : ℝ) ∂P) =
      (ρ_l n * E_bar n) / (E_l n * ∫ ω, (D_l n ω : ℝ) ∂P))
    (h_energy : ∀ n, ρ_l n + ρ_t n ≤ 1)
    (h_channel : ∑ n : ι, ρ_t n * E_bar n / E_t n ≤ (M : ℝ)) :
    let D_bar_l := fun n ↦ ∫ ω, (D_l n ω : ℝ) ∂P
    let D_bar_t := fun n ↦ ∫ ω, (D_t n ω : ℝ) ∂P
    let D_bar_e := fun n ↦ ∫ ω, (D_e n ω : ℝ) ∂P
    let v := fun n ↦ ∫ ω, discreteCumPenalty (f n) (D_l n ω - 1) ∂P
    let w := fun n ↦ ∫ ω, discreteCumPenalty (f n) (D_t n ω + D_e n ω - 1) ∂P
    (ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar ∧
      p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ_l ρ_t ≤
        ∑ n : ι, limsup (fun K : ℕ ↦
          (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, f n (h n k ω) ∂P) atTop := by
  intro D_bar_l D_bar_t D_bar_e v w
  have hDl_ge : ∀ n, 1 ≤ D_bar_l n := fun n ↦
    (show (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P by simp) ▸
      integral_mono (integrable_const 1) (hint_Dl n) fun ω ↦ by exact_mod_cast h_Dl_pos n ω
  have hDt_ge : ∀ n, 1 ≤ D_bar_t n := fun n ↦
    (show (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P by simp) ▸
      integral_mono (integrable_const 1) (hint_Dt n) fun ω ↦ by exact_mod_cast h_Dt_pos n ω
  have hDe_nonneg : ∀ n, 0 ≤ D_bar_e n := fun n ↦
    integral_nonneg fun ω ↦ Nat.cast_nonneg (D_e n ω)
  have hT_pos : ∀ n, 0 < ∫ ω, (roundLen (rounds n 0 ω) : ℝ) ∂P :=
    fun n ↦ integral_roundLen_pos (hintT n)
  have hρ_l_nn : ∀ n, 0 ≤ ρ_l n := fun n ↦ nonneg_of_rate_eq (hT_pos n) (hEbar n) (hEl n)
    (lt_of_lt_of_le zero_lt_one (hDl_ge n)) (hρ_l n)
  have hρ_t_nn : ∀ n, 0 ≤ ρ_t n := fun n ↦ nonneg_of_rate_eq (hT_pos n) (hEbar n) (hEt n)
    (lt_of_lt_of_le zero_lt_one (hDt_ge n)) (hρ_t n)
  have hrate_pos : ∀ n, 0 < (E_bar n / (E_l n * D_bar_l n)) * ρ_l n +
      (E_bar n / (E_t n * D_bar_t n)) * ρ_t n := fun n ↦ by
    have hprob := prob_true_add_false_eq_one P (hmeas_e n)
    have hsum_eq : (E_bar n / (E_l n * D_bar_l n)) * ρ_l n +
        (E_bar n / (E_t n * D_bar_t n)) * ρ_t n = 1 / ∫ ω, (roundLen (rounds n 0 ω) : ℝ) ∂P := by
      rw [show (E_bar n / (E_l n * D_bar_l n)) * ρ_l n = (ρ_l n * E_bar n) / (E_l n * D_bar_l n)
          by ring,
        show (E_bar n / (E_t n * D_bar_t n)) * ρ_t n = (ρ_t n * E_bar n) / (E_t n * D_bar_t n)
          by ring,
        ← hρ_l n, ← hρ_t n, ← add_div, add_comm, hprob]
    rw [hsum_eq]; exact one_div_pos.2 (hT_pos n)
  have hρ_pos : ∀ n, 0 < ρ_l n + ρ_t n := fun n ↦ by
    by_contra hnot
    have := hrate_pos n
    simp [show ρ_l n = 0 by linarith [not_lt.1 hnot, hρ_l_nn n, hρ_t_nn n],
      show ρ_t n = 0 by linarith [not_lt.1 hnot, hρ_l_nn n, hρ_t_nn n]] at this
  refine ⟨(mem_p4ActiveFeasible_iff.2 ⟨mem_p4Feasible_iff.2 ⟨h_channel, h_energy, hρ_l_nn,
    hρ_t_nn⟩, hρ_pos⟩), ?_⟩
  rw [p4Obj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hlim := lemma_thm_0_limsup (f n) (hf_nonneg n) (rounds n) (h n) (h_traj n)
    (h_meas_h n) (h_meas_T n) (h_meas_R n) (hindep n) (hidT n) (hidR n) (hintT n) (hintR n)
    (isEdge n) (D_l n) (D_t n) (D_e n) (h_l_plus n) (h_t_plus n) (h_isEdge n)
    (h_Dl n) (h_Dt n) (h_De n) (h_peak n) (hid_start n) (hmeas_e n) (hint_Fht n) (hint_Fhl n)
    (hint_DtDe n) (hint_FDl n) (hindep_ht n) (hindep_hl n) (hindep_DtDe n) (hindep_Dl n)
    (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (ρ_l n) (ρ_t n) (hρ_t n) (hρ_l n)
  have hnorm := lemma_thm_0_1 (rounds n)
    (fun ω ↦ ((isRoundTraj_iff _ _).1 (h_traj n ω)).2.1 0)
    (hintT n) (isEdge n) (D_l n) (D_t n) (D_e n) (h_l_plus n) (h_t_plus n)
    (h_isEdge n) (h_Dl n) (h_Dt n) (h_De n) (h_peak n) (hid_start n) (hmeas_e n)
    (hint_ht n) (hint_hl n) (hint_Dt n) (hint_De n) (hint_Dl n)
    (hindep_ht n) (hindep_hl n) (hindep_DtDe n) (hindep_Dl n)
    (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (D_bar_e n) (ρ_l n) (ρ_t n)
    rfl rfl rfl (hρ_t n) (hρ_l n)
  have hjl := jensen_peak_age (hmono n) (hagree n) (hf_nonneg n 0) (hint_hl n) (hint_Fhl n)
  have hjt := jensen_peak_age (hmono n) (hagree n) (hf_nonneg n 0) (hint_ht n) (hint_Fht n)
  let a := (E_bar n / (E_l n * D_bar_l n)) * ρ_l n
  let b := (E_bar n / (E_t n * D_bar_t n)) * ρ_t n
  have ha : 0 ≤ a := mul_nonneg
    (div_nonneg (hEbar n).le (mul_pos (hEl n) (lt_of_lt_of_le zero_lt_one (hDl_ge n))).le)
    (hρ_l_nn n)
  have hb : 0 ≤ b := mul_nonneg
    (div_nonneg (hEbar n).le (mul_pos (hEt n) (lt_of_lt_of_le zero_lt_one (hDt_ge n))).le)
    (hρ_t_nn n)
  have hcon' : b * ((∫ ω, (h_t_plus n ω : ℝ) ∂P) - (D_bar_t n + D_bar_e n - 1)) +
      a * ((∫ ω, (h_l_plus n ω : ℝ) ∂P) - (D_bar_l n - 1)) = 1 := by
    calc b * ((∫ ω, (h_t_plus n ω : ℝ) ∂P) - (D_bar_t n + D_bar_e n - 1)) +
          a * ((∫ ω, (h_l_plus n ω : ℝ) ∂P) - (D_bar_l n - 1))
        = ((ρ_t n * E_bar n) / (E_t n * D_bar_t n)) *
            ((∫ ω, (h_t_plus n ω : ℝ) ∂P) - (D_bar_t n + D_bar_e n - 1)) +
          ((ρ_l n * E_bar n) / (E_l n * D_bar_l n)) *
            ((∫ ω, (h_l_plus n ω : ℝ) ∂P) - (D_bar_l n - 1)) := by dsimp [a, b]; ring
      _ = 1 := hnorm
  have hp3 := (p3_optimal_solution (hmono n) ha hb (hrate_pos n) (sub_nonneg.2 (hDl_ge n))
    (by linarith [hDt_ge n, hDe_nonneg n])
    (integral_nonneg fun ω ↦ Nat.cast_nonneg (h_l_plus n ω))
    (integral_nonneg fun ω ↦ Nat.cast_nonneg (h_t_plus n ω)) hcon').2.2.1
  rw [p3_opt_eq_singleOptAge (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (D_bar_e n)
    (ρ_l n) (ρ_t n)] at hp3
  have hcalc := hp3.trans (add_le_add (mul_le_mul_of_nonneg_left hjl ha)
    (mul_le_mul_of_nonneg_left hjt hb))
  rw [hlim, integral_sub (hint_Fht n) (hint_DtDe n), integral_sub (hint_Fhl n) (hint_FDl n)]
  have hrw2 : (ρ_t n * E_bar n) / (E_t n * D_bar_t n) *
        ((∫ ω, discreteCumPenalty (f n) (h_t_plus n ω) ∂P) - w n) +
      (ρ_l n * E_bar n) / (E_l n * D_bar_l n) *
        ((∫ ω, discreteCumPenalty (f n) (h_l_plus n ω) ∂P) - v n) =
      (a * ∫ ω, discreteCumPenalty (f n) (h_l_plus n ω) ∂P +
        b * ∫ ω, discreteCumPenalty (f n) (h_t_plus n ω) ∂P) -
      (E_bar n / (E_l n * D_bar_l n) * v n * ρ_l n +
        E_bar n / (E_t n * D_bar_t n) * w n * ρ_t n) := by dsimp [a, b]; ring
  rw [hrw2]
  exact sub_le_sub_right hcalc _

/-- Non-vacuity witness showing all hypotheses of `p4_lower_bound` and `p2_inf_le_p1_inf` (and
hence `lemma_thm_0`, `lemma_thm_0_limsup`, and `lemma_thm_0_1`) are jointly satisfiable on a
non-degenerate two-device (`Fin 2`), single-channel (`M = 1`) system with both modes active. -/
theorem exists_nondegenerate_p4_lower_bound_witness :
    let E_l : Fin 2 → ℝ := fun _ ↦ 1
    let E_t : Fin 2 → ℝ := fun _ ↦ 1
    let E_bar : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ρ_l : Fin 2 → ℝ := fun n ↦ if n = 0 then 1 else 0
    let ρ_t : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else 1
    let D_bar_l : Fin 2 → ℝ := fun n ↦ if n = 0 then 1 else 2
    let D_bar_t : Fin 2 → ℝ := fun _ ↦ 1
    let D_bar_e : Fin 2 → ℝ := fun _ ↦ 0
    let v : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else 1
    let w : Fin 2 → ℝ := fun _ ↦ 0
    let f_tilde : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    (ρ_l, ρ_t) ∈ p4ActiveFeasible 1 E_t E_bar ∧
    p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ_l ρ_t ≤ 3 ∧
    sInf (p2SingleVals (Measure.dirac ()) (fun x ↦ (x : ℝ)) 1 1 (1 / 2) 1 1 0
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)) ≤
      sInf (p1SingleVals (Measure.dirac ()) (fun x ↦ (x : ℝ)) 1 1 (1 / 2) 1 1
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)) := by
  intro E_l E_t E_bar ρ_l ρ_t D_bar_l D_bar_t D_bar_e v w f_tilde
  let f : Fin 2 → ℕ → ℝ := fun _ x ↦ (x : ℝ)
  let rounds : Fin 2 → ℕ → Unit → RoundRecord := fun n _ _ ↦
    if n = 0 then ⟨false, 1, 1, 0, 1, 2⟩ else ⟨true, 2, 1, 0, 1, 2⟩
  let h : Fin 2 → ℕ → Unit → ℕ := fun _ k _ ↦ if k % 2 = 1 then 1 else 2
  have h_traj : ∀ n ω, IsRoundTraj (fun c ↦ rounds n c ω) (fun k ↦ h n k ω) := fun n ω ↦ by
    rw [isRoundTraj_iff]
    refine ⟨fun c ↦ by fin_cases n <;> simp [rounds],
      fun c ↦ by fin_cases n <;> simp [rounds], fun c t ht ↦ ?_⟩
    have hlen : ∀ m, roundLen (rounds n m ω) = 2 := fun _ ↦ by
      fin_cases n <;> simp [rounds, roundLen_def]
    have hZ_all : ∀ k, roundStart (fun c ↦ rounds n c ω) k = 1 + 2 * k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [roundStart_succ, ih, hlen k]; omega
    have hst : (rounds n c ω).startAge = 1 := by fin_cases n <;> simp [rounds]
    rw [hZ_all c, hst]; rw [hlen c] at ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
      simp [h, show (1 + 2 * c) % 2 = 1 by omega, show (1 + 2 * c + 1) % 2 = 0 by omega]
  let isEdge : Fin 2 → Unit → Bool := fun n _ ↦ !(n == 0)
  let D_l : Fin 2 → Unit → ℕ := fun n _ ↦ if n = 0 then 1 else 2
  let D_t : Fin 2 → Unit → ℕ := fun _ _ ↦ 1
  let D_e : Fin 2 → Unit → ℕ := fun _ _ ↦ 0
  let h_plus : Fin 2 → Unit → ℕ := fun _ _ ↦ 2
  have hci {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (g : Unit → α) (k : Unit → β) : IndepFun g k (Measure.dirac ()) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    by_cases hs : () ∈ g ⁻¹' s <;> by_cases ht : () ∈ k ⁻¹' t <;>
      simp [Measure.dirac_apply', hs, ht]
  have hcii {α : Type} [MeasurableSpace α] (g : ℕ → Unit → α) :
      iIndepFun g (Measure.dirac ()) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S f' _
    by_cases hall : ∀ i ∈ S, () ∈ g i ⁻¹' f' i
    · have hinter : (⋂ i ∈ S, g i ⁻¹' f' i) = Set.univ := by
        ext ⟨⟩; simp only [Set.mem_iInter, Set.mem_univ, iff_true]; exact hall
      rw [hinter, measure_univ]
      exact (Finset.prod_eq_one fun i hi ↦ by simp [Measure.dirac_apply', hall i hi]).symm
    · push Not at hall
      obtain ⟨i₀, hi₀, hnot⟩ := hall
      have hinter : (⋂ i ∈ S, g i ⁻¹' f' i) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hnot (hmem i₀ hi₀)
      rw [hinter, measure_empty]
      exact (Finset.prod_eq_zero hi₀ (by simp [Measure.dirac_apply', hnot])).symm
  have hm {α : Type} [MeasurableSpace α] (g : Unit → α) : Measurable g :=
    (show g = fun _ ↦ g () by ext ⟨⟩; rfl) ▸ measurable_const
  have hi (g : Unit → ℝ) : Integrable g (Measure.dirac ()) :=
    (show g = fun _ ↦ g () by ext ⟨⟩; rfl) ▸ integrable_const _
  have hres := p4_lower_bound (P := Measure.dirac ()) 1 f f_tilde
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ ↦ monotone_id) (fun _ _ ↦ rfl) rounds h h_traj
    (fun _ _ ↦ hm _) (fun _ _ ↦ hm _) (fun _ _ ↦ hm _) (fun _ ↦ hcii _)
    (fun _ _ ↦ IdentDistrib.refl (hm _).aemeasurable)
    (fun _ _ ↦ IdentDistrib.refl (hm _).aemeasurable) (fun _ ↦ hi _) (fun _ ↦ hi _)
    isEdge D_l D_t D_e h_plus h_plus
    (fun n _ ↦ by fin_cases n <;> rfl) (fun n _ ↦ by fin_cases n <;> rfl)
    (fun n _ ↦ by fin_cases n <;> rfl) (fun n _ ↦ by fin_cases n <;> rfl)
    (fun n _ ↦ by fin_cases n <;> decide) (fun _ _ ↦ le_rfl)
    (fun n _ ↦ by fin_cases n <;> rfl)
    (fun n ↦ (show (fun ω ↦ (rounds n 0 ω).startAge) = fun ω ↦ roundLatency (rounds n 0 ω) by
      ext ω; fin_cases n <;> simp [rounds]) ▸ IdentDistrib.refl (hm _).aemeasurable)
    (fun _ ↦ hm _) (fun _ ↦ hi _) (fun _ ↦ hi _) (fun _ ↦ hi _) (fun _ ↦ hi _)
    (fun _ ↦ hi _) (fun _ ↦ hi _) (fun _ ↦ hi _) (fun _ ↦ hi _) (fun _ ↦ hi _)
    (fun _ ↦ hci _ _) (fun _ ↦ hci _ _) (fun _ ↦ hci _ _) (fun _ ↦ hci _ _)
    E_l E_t E_bar ρ_l ρ_t (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ by norm_num)
    (fun n ↦ by fin_cases n <;> simp [isEdge, rounds, roundLen_def, D_t, ρ_t, E_t, E_bar])
    (fun n ↦ by fin_cases n <;> simp [isEdge, rounds, roundLen_def, D_l, ρ_l, E_l, E_bar])
    (fun n ↦ by fin_cases n <;> simp [ρ_l, ρ_t])
    (by simp [ρ_t, E_t, E_bar, Fin.sum_univ_two]; norm_num)
  have hDl_eq : (fun n ↦ ∫ ω, (D_l n ω : ℝ) ∂Measure.dirac ()) = D_bar_l := by
    ext n; fin_cases n <;> simp [D_l, D_bar_l]
  have hDt_eq : (fun n ↦ ∫ ω, (D_t n ω : ℝ) ∂Measure.dirac ()) = D_bar_t := by
    ext n; simp [D_t, D_bar_t]
  have hDe_eq : (fun n ↦ ∫ ω, (D_e n ω : ℝ) ∂Measure.dirac ()) = D_bar_e := by
    ext n; simp [D_e, D_bar_e]
  have hv_eq : (fun n ↦ ∫ ω, discreteCumPenalty (f n) (D_l n ω - 1) ∂Measure.dirac ()) = v := by
    ext n; fin_cases n <;> simp [D_l, v, f]
  have hw_eq : (fun n ↦ ∫ ω, discreteCumPenalty (f n) (D_t n ω + D_e n ω - 1)
      ∂Measure.dirac ()) = w := by ext n; simp [D_t, D_e, w, f]
  rw [hDl_eq, hDt_eq, hDe_eq, hv_eq, hw_eq] at hres
  have hp1_ne : (p1SingleVals (Measure.dirac ()) (fun x ↦ (x : ℝ)) 1 1 (1 / 2) 1 1
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)).Nonempty := by
    refine ⟨_, rounds 0, h 0, isEdge 0, h_plus 0, h_plus 0, 1, 0, h_traj 0,
      fun _ ↦ hm _, fun _ ↦ hm _, fun _ ↦ hm _, hcii _,
      fun _ ↦ IdentDistrib.refl (hm _).aemeasurable,
      fun _ ↦ IdentDistrib.refl (hm _).aemeasurable, hi _, hi _, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      (show (fun ω ↦ (rounds 0 0 ω).startAge) = fun ω ↦ roundLatency (rounds 0 0 ω) by
        ext ω; simp [rounds]) ▸ IdentDistrib.refl (hm _).aemeasurable,
      hm _, hi _, hi _, hi _, hi _, hci _ _, hci _ _, hci _ _, hci _ _,
      by simp [isEdge, rounds, roundLen_def], by norm_num [isEdge, rounds, roundLen_def],
      by norm_num, rfl⟩
  have hp2_le := p2_inf_le_p1_inf (P := Measure.dirac ()) (f := fun x ↦ (x : ℝ)) (D_bar_e := 0)
    (fun _ ↦ Nat.cast_nonneg _) one_pos one_pos (by norm_num) one_pos one_pos
    (hi _) (hi _) (hi _) (hi _) (hi _) (by simp) (by simp) (by simp) hp1_ne
  refine ⟨hres.1, hres.2.trans ?_, hp2_le⟩
  have hlim_le : ∀ n : Fin 2, limsup (fun K : ℕ ↦
      (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, f n (h n k ω) ∂Measure.dirac ()) atTop ≤
      (3 / 2 : ℝ) := fun n ↦ by
    have hsum_eq : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, f n (h n k ()) =
        (3 * (M : ℝ) - ((M % 2 : ℕ) : ℝ)) / 2 := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by ext x; simp; omega,
          Finset.sum_insert (by simp), ih]
        rcases Nat.mod_two_eq_zero_or_one M with hm | hm
        · simp [f, h, hm, show (M + 1) % 2 = 1 by omega]; ring
        · simp [f, h, hm, show (M + 1) % 2 = 0 by omega]; ring
    refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      (Eventually.of_forall fun K ↦ by
        simp only [integral_dirac]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity [f])))
      (eventually_atTop.2 ⟨1, fun K hK ↦ by
        simp only [integral_dirac, hsum_eq K]
        have hKpos : (0 : ℝ) < K := by positivity
        have hmod0 : (0 : ℝ) ≤ ((K % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hKpos]; linarith⟩)
  rw [Fin.sum_univ_two]; linarith [hlim_le 0, hlim_le 1]

end
end

end Papers.arxiv_2310_18895
