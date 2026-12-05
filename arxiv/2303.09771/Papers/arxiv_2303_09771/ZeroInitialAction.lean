module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "The spread of an epidemic: a game-theoretic approach",
   arXiv:2303.09771 (v1), https://arxiv.org/abs/2303.09771v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2303_09771.DistributionBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.1: Zero Initial Action (`a = 0`)

Formalization of Section 3.1 (`a = 0`) of `arXiv:2303.09771v1`: thresholds `alpha` and `beta`,
the deterministic infected-set classification
`dvspLimInfected_initialAction_zero`, Theorem `prob_limInfected_initialAction_zero`, and Theorem
`prob_limAction_initialAction_zero_*`.

## Main declarations

- `Papers.arxiv_2303_09771.alpha`, `beta`: thresholds `\label{alpha}` and `\label{beta}`.
- `Papers.arxiv_2303_09771.dvspLimInfected_initialAction_zero`: deterministic limiting infected
  set classification when initial actions equal `0`.
- `Papers.arxiv_2303_09771.prob_limInfected_initialAction_zero`: `\label{theo_1}`.
- `Papers.arxiv_2303_09771.prob_limAction_initialAction_zero_ge`,
  `prob_limAction_initialAction_zero_lt`: `\label{thm_ac_1}` for $\tau \ge (n - 1)^{-1}$ and
  $\tau < (n - 1)^{-1}$.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:409-547, 1374-1425, 2072-2225`: `alpha`, `beta`,
  `dvspLimInfected_initialAction_zero`,
  `prob_limInfected_initialAction_zero`, `prob_limAction_initialAction_zero_ge`,
  `prob_limAction_initialAction_zero_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section ZeroInitialAction

/-- Section 3.1 threshold $\alpha = \min(\lceil 1 / \tau \rceil, n)$. -/
noncomputable def alpha (n : ℕ) (τ : ℝ) : ℕ := min ⌈1 / τ⌉₊ n

theorem alpha_def (n : ℕ) (τ : ℝ) : alpha n τ = min ⌈1 / τ⌉₊ n := rfl

theorem alpha_le_n (n : ℕ) (τ : ℝ) : alpha n τ ≤ n := min_le_right _ _

theorem one_le_alpha (n : ℕ) [NeZero n] {τ : ℝ} (hτ : 0 < τ) : 1 ≤ alpha n τ := by
  exact le_min (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (one_div_pos.mpr hτ)).ne')
    (NeZero.pos n)

theorem alpha_sub_one_mul_lt {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    ((alpha n τ : ℝ) - 1) * τ < 1 := by
  have hle : (alpha n τ : ℝ) ≤ (⌈1 / τ⌉₊ : ℝ) := by exact_mod_cast min_le_left ⌈1 / τ⌉₊ n
  have hceil : (⌈1 / τ⌉₊ : ℝ) < 1 / τ + 1 := Nat.ceil_lt_add_one (one_div_pos.mpr hτ).le
  have hlt : (alpha n τ : ℝ) - 1 < 1 / τ := by linarith
  exact (mul_lt_mul_of_pos_right hlt hτ).trans_eq (one_div_mul_cancel hτ.ne')

theorem one_le_alpha_mul_of_lt {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (h : alpha n τ < n) :
    1 ≤ (alpha n τ : ℝ) * τ := by
  have heq : alpha n τ = ⌈1 / τ⌉₊ := by
    rw [alpha_def, min_eq_left]
    by_contra hgt
    have hn : alpha n τ = n := by rw [alpha_def]; exact min_eq_right (le_of_not_ge hgt)
    omega
  rw [heq]
  exact (one_div_mul_cancel hτ.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hτ.le)

/-- Section 3.1 threshold $\beta = \min(\lfloor (n - 1)\tau \rfloor + 1, \alpha + 1)$. -/
noncomputable def beta (n : ℕ) (τ : ℝ) : ℕ :=
  min (Nat.floor (((n : ℝ) - 1) * τ) + 1) (alpha n τ + 1)

theorem beta_def (n : ℕ) (τ : ℝ) :
    beta n τ = min (Nat.floor (((n : ℝ) - 1) * τ) + 1) (alpha n τ + 1) := rfl

private lemma action_dvsp_initialAction_zero_prior {n : ℕ} [NeZero n] {τ : ℝ} (hτ : 0 < τ)
    (v : ℕ → Fin n) (hv : v ∈ infiniteSchedules n) :
    ∀ t ≤ firstMoveTime v 0,
      (∀ i : Fin n, firstMoveTime v i < t →
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v t).action i = 1) ∧
      (∀ i : Fin n, t ≤ firstMoveTime v i →
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v t).action i = 0) := by
  have hg : ∀ p q : Fin n, p ≠ q → 0 ≤ completeGraph n p q := fun p q _ ↦ completeGraph_nonneg p q
  have hτc : ∀ i : Fin n, 0 ≤ constImmunity n τ i := fun _ ↦ hτ.le
  have ha0 : ∀ i : Fin n, ((initialState n (0 : unitInterval)).action i : ℝ) ≤
      constImmunity n τ i := fun _ ↦ by simp [hτ.le]
  have hI0 : (initialState n (0 : unitInterval)).infected = {0} := rfl
  intro t ht
  induction t with
  | zero =>
    refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ rfl⟩
  | succ s ih =>
    have hs_lt : s < firstMoveTime v 0 := Nat.lt_of_succ_le ht
    have hs_ih := ih hs_lt.le
    have hIs : (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v s).infected =
        {0} :=
      infected_eq_singleton_zero_of_lt_move hI0 ha0 (fun _ hk ↦ ne_of_lt_firstMoveTime hk) hg hτc
        s hs_lt.le
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hvs : v s = i
      · have hr0 : viralExposure (completeGraph n)
            (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v s) i = 0 := by
          rw [viralExposure_completeGraph, hIs]
          have hi0 : i ≠ 0 := hvs ▸ ne_of_lt_firstMoveTime hs_lt
          have h0_le : s < firstMoveTime v 0 := hs_lt
          have ha0_s :
              (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v s).action 0 = 0 :=
            hs_ih.2 0 h0_le.le
          rw [Finset.erase_eq_of_notMem (by simp [Finset.mem_singleton, hi0]),
            Finset.sum_singleton, ha0_s]
          simp
        rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hvs, Function.update_self,
          bestResponse_of_viralExposure_eq_zero hr0]
      · rw [(action_dvsp_eq_of_ne hvs).2]
        have hlt : firstMoveTime v i < s := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun heq ↦
          hvs (heq ▸ firstMoveTime_spec hv i)
        exact hs_ih.1 i hlt
    · exact action_dvsp_eq_initial_of_le_firstMoveTime hi

/-- Deterministic classification of `dvspLimInfected` when initial actions are `0`:
`I(S_∞) = {0}` if `|N₁(v)| ≥ α`, and `I(S_∞) = N₁(v) ∪ {0}` if `|N₁(v)| < α`. -/
theorem dvspLimInfected_initialAction_zero {n : ℕ} [NeZero n] {τ : ℝ} (hτ : 0 < τ)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) :
    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v =
      if alpha n τ ≤ #(priorAgents v) then {0} else insert 0 (priorAgents v) := by
  have hg : ∀ p q : Fin n, p ≠ q → 0 ≤ completeGraph n p q := fun p q _ ↦ completeGraph_nonneg p q
  have hτc : ∀ i : Fin n, 0 ≤ constImmunity n τ i := fun _ ↦ hτ.le
  have ha0 : ∀ i : Fin n, ((initialState n (0 : unitInterval)).action i : ℝ) ≤
      constImmunity n τ i := fun _ ↦ by simp [hτ.le]
  let k₁ := firstMoveTime v 0
  have hIk₁ : (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v k₁).infected =
      {0} :=
    infected_firstMoveTime_zero_eq_singleton rfl ha0 hg hτc
  have hact_k₁ := action_dvsp_initialAction_zero_prior hτ v hv k₁ le_rfl
  have hvk₁ : v k₁ = 0 := firstMoveTime_spec hv 0
  have hmid_0 :
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 0) v k₁).action 0 = 1 := by
    rw [action_dvspMidAt, hvk₁, Function.update_self,
      bestResponse_of_mem_infected (by rw [hIk₁]; exact Finset.mem_singleton_self 0)]
  have hmid_prior : ∀ i ∈ priorAgents v,
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 0) v k₁).action i = 1 := by
    intro i hi
    have hi0 : 0 ≠ i := fun h ↦ zero_notMem_priorAgents v (h ▸ hi)
    rw [action_dvspMidAt, hvk₁, Function.update_of_ne hi0.symm]
    exact hact_k₁.1 i (mem_priorAgents_iff.mp hi)
  have hmid_out : ∀ j ∉ insert (0 : Fin n) (priorAgents v),
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 0) v k₁).action j = 0 := by
    intro j hj
    rw [Finset.mem_insert, not_or] at hj
    rw [action_dvspMidAt, hvk₁, Function.update_of_ne hj.1]
    exact hact_k₁.2 j (not_lt.mp fun hlt ↦ hj.2 (mem_priorAgents_iff.mpr hlt))
  have hexp_prior : ∀ i ∈ priorAgents v,
      viralExposure (completeGraph n)
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 0) v k₁) i =
        1 / (#(priorAgents v) : ℝ) := by
    intro i hi
    have hi0 : i ≠ 0 := fun h ↦ zero_notMem_priorAgents v (h ▸ hi)
    rw [viralExposure_completeGraph, infected_dvspMidAt, hIk₁,
      Finset.erase_eq_of_notMem (by simp [Finset.mem_singleton, hi0]), Finset.sum_singleton, hmid_0]
    have huniv : Finset.univ.erase i =
        (insert (0 : Fin n) (priorAgents v)).erase i ∪
          (Finset.univ.erase i \ insert (0 : Fin n) (priorAgents v)) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, Finset.mem_sdiff,
        Finset.mem_insert]
      tauto
    have hdisj : Disjoint ((insert (0 : Fin n) (priorAgents v)).erase i)
        (Finset.univ.erase i \ insert (0 : Fin n) (priorAgents v)) :=
      Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ (Finset.mem_sdiff.mp hj₂).2
        (Finset.mem_of_mem_erase hj₁)
    have hsum_out : ∑ j ∈ Finset.univ.erase i \ insert (0 : Fin n) (priorAgents v),
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 0) v k₁).action j : ℝ) =
        0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hmid_out j (Finset.mem_sdiff.mp hj).2]
      rfl
    have hsum_in : ∑ j ∈ (insert (0 : Fin n) (priorAgents v)).erase i,
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 0) v k₁).action j : ℝ) =
        (#(priorAgents v) : ℝ) := by
      have h1 : ∀ j ∈ (insert (0 : Fin n) (priorAgents v)).erase i,
          ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 0) v k₁).action j :
            ℝ) = 1 := by
        intro j hj
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hj) with rfl | hjP
        · simp [hmid_0]
        · simp [hmid_prior j hjP]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_insert_of_mem hi),
        Finset.card_insert_of_notMem (zero_notMem_priorAgents v), Nat.add_sub_cancel]
    rw [huniv, Finset.sum_union hdisj, hsum_in, hsum_out, add_zero]
    simp
  split_ifs with hle
  · have hα_lt : alpha n τ < n := lt_of_le_of_lt hle (card_priorAgents_lt v)
    have hα_mul : 1 ≤ (alpha n τ : ℝ) * τ := one_le_alpha_mul_of_lt hτ hα_lt
    have hN1_pos : (0 : ℝ) < (#(priorAgents v) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (one_le_alpha n hτ) hle
    have hN1_mul : 1 ≤ (#(priorAgents v) : ℝ) * τ :=
      hα_mul.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hτ.le)
    have hIk₁_succ :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v (k₁ + 1)).infected =
          {0} := by
      refine Finset.Subset.antisymm (fun j hj ↦ ?_)
        (by rw [← hIk₁]; exact infected_subset_infected_succ _ _ _ _ _)
      rw [infected_dvsp_succ, hIk₁, Finset.mem_union, Finset.mem_filter] at hj
      refine hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj0 ↦ ?_
      by_cases hjP : j ∈ priorAgents v
      · rw [hmid_prior j hjP, hexp_prior j hjP] at hlt
        have hr_le : ((1 : unitInterval) : ℝ) * (1 / (#(priorAgents v) : ℝ)) ≤ τ := by
          simp only [Set.Icc.coe_one, one_mul]
          exact (div_le_iff₀ hN1_pos).mpr (hN1_mul.trans_eq (mul_comm _ _))
        exact (not_lt.mpr hr_le) hlt
      · have hjnot : j ∉ insert (0 : Fin n) (priorAgents v) := by
          simp [Finset.notMem_singleton.mp hj0, hjP]
        rw [hmid_out j hjnot] at hlt
        simp only [Set.Icc.coe_zero, zero_mul, constImmunity_apply] at hlt
        exact hlt.not_ge hτ.le
    have habs : IsInfectedAbsorbing (completeGraph n) (constImmunity n τ)
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v (k₁ + 1)) := by
      refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hIk₁_succ, Finset.mem_singleton] at hk
        subst hk
        simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_0
      · rw [hIk₁_succ] at hj
        have hj0 : j ≠ 0 := by simpa using hj
        have hmid_eq := dvspMidAt_eq_dvsp_succ_of_infected_eq (hIk₁.trans hIk₁_succ.symm)
        rw [hmid_eq] at hmid_prior
        rw [hmid_eq] at hmid_out
        rw [hmid_eq] at hexp_prior
        by_cases hjP : j ∈ priorAgents v
        · rw [hmid_prior j hjP, hexp_prior j hjP, constImmunity_apply]
          simp only [Set.Icc.coe_one, one_mul]
          exact (div_le_iff₀ hN1_pos).mpr (hN1_mul.trans_eq (mul_comm _ _))
        · have hjnot : j ∉ insert (0 : Fin n) (priorAgents v) := by simp [hj0, hjP]
          rw [hmid_out j hjnot, constImmunity_apply]
          simp [hτ.le]
    exact (dvspLimInfected_eq_of_isInfectedAbsorbing habs hg hτc).2.trans hIk₁_succ
  · push Not at hle
    have hα_mul_lt : ((alpha n τ : ℝ) - 1) * τ < 1 := alpha_sub_one_mul_lt hτ
    have hIk₁_succ :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v (k₁ + 1)).infected =
          insert 0 (priorAgents v) := by
      ext j
      rw [infected_dvsp_succ, hIk₁, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun hj ↦ hj.elim (fun h ↦ Or.inl (Finset.mem_singleton.mp h)) fun ⟨_, hlt⟩ ↦ ?_,
        fun hj ↦ ?_⟩
      · by_cases hj0 : j = 0
        · exact Or.inl hj0
        · by_cases hjP : j ∈ priorAgents v
          · exact Or.inr hjP
          · have hjnot : j ∉ insert (0 : Fin n) (priorAgents v) := by simp [hj0, hjP]
            rw [hmid_out j hjnot] at hlt
            simp only [Set.Icc.coe_zero, zero_mul, constImmunity_apply] at hlt
            exact absurd hlt (not_lt.mpr hτ.le)
      · rcases hj with rfl | hjP
        · exact Or.inl (Finset.mem_singleton_self 0)
        · right
          refine ⟨Finset.mem_univ j, ?_⟩
          have hN1_pos : (0 : ℝ) < (#(priorAgents v) : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hjP⟩)
          have hN1_le : (#(priorAgents v) : ℝ) ≤ (alpha n τ : ℝ) - 1 := by
            have h1 : 1 ≤ alpha n τ := one_le_alpha n hτ
            have h2 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_sub_one_of_lt hle)
            rwa [Nat.cast_sub h1, Nat.cast_one] at h2
          have hN1_mul_lt : (#(priorAgents v) : ℝ) * τ < 1 :=
            (mul_le_mul_of_nonneg_right hN1_le hτ.le).trans_lt hα_mul_lt
          rw [hmid_prior j hjP, hexp_prior j hjP, constImmunity_apply]
          simp only [Set.Icc.coe_one, one_mul]
          exact (lt_div_iff₀ hN1_pos).mpr (hN1_mul_lt.trans_eq' (mul_comm _ _))
    have hone : ∀ k ∈ (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v
        (k₁ + 1)).infected,
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v (k₁ + 1)).action k =
          1 := by
      intro k hk
      rw [hIk₁_succ, Finset.mem_insert] at hk
      rw [action_dvsp_succ_eq_dvspMidAt]
      exact hk.elim (fun h ↦ h ▸ hmid_0) (hmid_prior k)
    have hle_tau : ∀ j ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v
        (k₁ + 1)).infected,
        ((dvsp (completeGraph n) (constImmunity n τ) (initialState n 0) v (k₁ + 1)).action j : ℝ) ≤
          constImmunity n τ j := by
      intro j hj
      rw [hIk₁_succ] at hj
      rw [action_dvsp_succ_eq_dvspMidAt, hmid_out j hj, constImmunity_apply]
      simp [hτ.le]
    exact (dvspLimInfected_eq_of_action_one_and_le_tau hone hle_tau hg hτc).trans hIk₁_succ

/-- Limiting distribution of the infected set when initial actions are `0`. -/
theorem prob_limInfected_initialAction_zero {n : ℕ} [NeZero n] {τ : ℝ} (hτ : 0 < τ)
    (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = J} =
      if J = {0} then 1 - ((alpha n τ : ℝ) - 1) / (n : ℝ)
      else if (0 : Fin n) ∈ J ∧ #J ∈ Finset.Icc 2 (alpha n τ) then
        1 / ((n : ℝ) * ((n - 1).choose (#J - 1) : ℝ))
      else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hα1 : 1 ≤ alpha n τ := one_le_alpha n hτ
  have hαn : alpha n τ ≤ n := alpha_le_n n τ
  split_ifs with hJ0 hJmem
  · subst hJ0
    have hev :
        {v : infiniteSchedules n |
            dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 =
              ({0} : Finset (Fin n))} =
          {v : infiniteSchedules n |
            #(priorAgents v.1) ∈ insert 0 (Finset.Ico (alpha n τ) n)} := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_Ico]
      rw [dvspLimInfected_initialAction_zero hτ v.2]
      split_ifs with hle
      · refine iff_of_true rfl (Or.inr ⟨hle, card_priorAgents_lt v.1⟩)
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · left
          have hc := congrArg Finset.card h
          rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1), Finset.card_singleton]
            at hc
          omega
        · rcases h with h0 | ⟨hle', _⟩
          · rw [Finset.card_eq_zero.mp h0]
            simp
          · exact absurd hle' hle
    have hS_lt : ∀ l ∈ insert 0 (Finset.Ico (alpha n τ) n), l < n := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact NeZero.pos n
      · exact (Finset.mem_Ico.mp hl').2
    have h0_not : 0 ∉ Finset.Ico (alpha n τ) n := fun h ↦ by
      have := (Finset.mem_Ico.mp h).1
      omega
    have hcardS : (#(insert 0 (Finset.Ico (alpha n τ) n)) : ℝ) =
        (n : ℝ) - ((alpha n τ : ℝ) - 1) := by
      rw [Finset.card_insert_of_notMem h0_not, Nat.card_Ico, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hαn]
      ring
    rw [hev, infiniteSchedulesMeasure_real_card_priorAgents_mem _ hS_lt, hcardS, sub_div,
      div_self hn_pos.ne']
  · obtain ⟨h0J, hJicc⟩ := hJmem
    obtain ⟨h2J, hJα⟩ := Finset.mem_Icc.mp hJicc
    have hev :
        {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1) =
              #J} =
          {v : infiniteSchedules n | #(priorAgents v.1) = #J - 1} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [dvspLimInfected_initialAction_zero hτ v.2]
      split_ifs with hle
      · rw [Finset.card_singleton]
        refine ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]
        omega
    rw [infiniteSchedulesMeasure_real_limInfected_eq_div_choose τ 0 h0J, hev,
      infiniteSchedulesMeasure_real_card_priorAgents_eq (by omega), div_div]
  · by_cases h0J : (0 : Fin n) ∈ J
    · have hnot : ¬ (2 ≤ #J ∧ #J ≤ alpha n τ) := by
        simpa [Finset.mem_Icc, h0J] using hJmem
      have h1J : 1 ≤ #J := Finset.card_pos.mpr ⟨0, h0J⟩
      have hα_lt : alpha n τ < #J := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le h1J with hJ1 | hJ2
        · have hsub : ({0} : Finset (Fin n)) ⊆ J := Finset.singleton_subset_iff.mpr h0J
          exact hJ0 (Finset.eq_of_subset_of_card_le hsub (by simp [← hJ1])).symm
        · exact hnot ⟨hJ2, hle⟩
      have hemp :
          {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = J} =
            ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv
        have hc := congrArg Finset.card hv
        rw [dvspLimInfected_initialAction_zero hτ v.2] at hc
        split_ifs at hc with hle
        · rw [Finset.card_singleton] at hc
          omega
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)] at hc
          omega
      rw [hemp, measureReal_empty]
    · exact infiniteSchedulesMeasure_real_limInfected_eq_zero_of_notMem τ 0 h0J

/-- Limiting action-profile distribution when `a = 0` and `τ ≥ 1 / (n - 1)` (`\label{thm_ac_1}`
part 1). -/
theorem prob_limAction_initialAction_zero_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) :
    ((infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = 1} =
        1 - ((alpha n τ : ℝ) - (beta n τ : ℝ) + 1) / (n : ℝ)) ∧
      (∀ m ∈ Finset.Icc (beta n τ) (alpha n τ), ∀ x ∈ actionProfileClass n τ m,
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = x} =
          1 / ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) ∧
      (∀ x : Fin n → unitInterval, x ≠ 1 →
        (∀ m ∈ Finset.Icc (beta n τ) (alpha n τ), x ∉ actionProfileClass n τ m) →
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = x} =
          0) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have hprod_ge : 1 ≤ ((n : ℝ) - 1) * τ := by
    linarith [(div_le_iff₀ hn1_pos).mp hτ]
  have hfloor1 : 1 ≤ Nat.floor (((n : ℝ) - 1) * τ) :=
    Nat.le_floor (by simpa using hprod_ge)
  have hα1 : 1 ≤ alpha n τ := one_le_alpha n hτ_pos
  have hα_le_sub : alpha n τ ≤ n - 1 := by
    rw [alpha_def]
    refine (min_le_left _ _).trans ?_
    rw [Nat.ceil_le]
    have h1τ : 1 / τ ≤ (n : ℝ) - 1 := (div_le_iff₀ hτ_pos).mpr (by linarith)
    have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have hβ2 : 2 ≤ beta n τ := by
    rw [beta_def]
    exact le_min (by omega) (by omega)
  have hβα1 : beta n τ ≤ alpha n τ + 1 := min_le_right _ _
  have hlt_iff : ∀ m : ℕ, ((n : ℝ) - 1) * τ < (m : ℝ) ↔
      Nat.floor (((n : ℝ) - 1) * τ) + 1 ≤ m := by
    intro m
    rw [← Nat.lt_iff_add_one_le]
    exact Nat.floor_lt (by positivity) |>.symm
  have hm_prop : ∀ {m : ℕ}, m ∈ Finset.Icc (beta n τ) (alpha n τ) →
      2 ≤ m ∧ m < n ∧ ((n : ℝ) - 1) * τ < (m : ℝ) := by
    intro m hm
    obtain ⟨hβm, hmα⟩ := Finset.mem_Icc.mp hm
    have hfl_m : Nat.floor (((n : ℝ) - 1) * τ) + 1 ≤ m := by
      rw [beta_def] at hβm; omega
    refine ⟨hβ2.trans hβm, lt_of_le_of_lt hmα (lt_of_le_of_lt hα_le_sub (by omega)), ?_⟩
    exact (hlt_iff m).mpr hfl_m
  refine ⟨?_, ?_, ?_⟩
  · have hev :
        {v : infiniteSchedules n |
            (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1) :
                ℝ) ≤ ((n : ℝ) - 1) * τ ∨
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1) =
                n} =
          {v : infiniteSchedules n |
            #(priorAgents v.1) ∈ insert 0 (Finset.Ico 1 (beta n τ - 1)) ∪
              Finset.Ico (alpha n τ) n} := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
      rw [dvspLimInfected_initialAction_zero hτ_pos v.2]
      split_ifs with hα_le
      · rw [Finset.card_singleton]
        refine iff_of_true (Or.inl (by simpa using hprod_ge))
          (Or.inr ⟨hα_le, card_priorAgents_lt v.1⟩)
      · push Not at hα_le
        rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]
        have hlt_n : #(priorAgents v.1) + 1 ≠ n := by omega
        simp only [hlt_n, or_false]
        by_cases hN0 : #(priorAgents v.1) = 0
        · refine iff_of_true ?_ (Or.inl (Or.inl hN0))
          simpa [hN0] using hprod_ge
        · have h1N : 1 ≤ #(priorAgents v.1) := Nat.pos_of_ne_zero hN0
          have hnot : ¬ (alpha n τ ≤ #(priorAgents v.1) ∧ #(priorAgents v.1) < n) := by omega
          simp only [hnot, or_false, hN0, false_or]
          rw [← not_lt, hlt_iff]
          constructor
          · intro hnot'
            refine ⟨h1N, ?_⟩
            have hlt_fl : #(priorAgents v.1) + 1 < Nat.floor (((n : ℝ) - 1) * τ) + 1 := by omega
            have hlt_α : #(priorAgents v.1) + 1 < alpha n τ + 1 := by omega
            have hlt_β : #(priorAgents v.1) + 1 < beta n τ := lt_min hlt_fl hlt_α
            omega
          · rintro ⟨_, hlt_β⟩
            have hβ_le_fl : beta n τ ≤ Nat.floor (((n : ℝ) - 1) * τ) + 1 := min_le_left _ _
            omega
    let S : Finset ℕ := insert 0 (Finset.Ico 1 (beta n τ - 1)) ∪ Finset.Ico (alpha n τ) n
    have hS_lt : ∀ l ∈ S, l < n := by
      intro l hl
      rcases Finset.mem_union.mp hl with hl1 | hl2
      · rcases Finset.mem_insert.mp hl1 with rfl | hl1'
        · exact NeZero.pos n
        · exact lt_of_lt_of_le (Finset.mem_Ico.mp hl1').2 (by omega)
      · exact (Finset.mem_Ico.mp hl2).2
    have hdisj : Disjoint (insert 0 (Finset.Ico 1 (beta n τ - 1))) (Finset.Ico (alpha n τ) n) := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      have hα_ge : alpha n τ ≤ l := (Finset.mem_Ico.mp hl2).1
      rcases Finset.mem_insert.mp hl1 with rfl | hl1'
      · omega
      · have := (Finset.mem_Ico.mp hl1').2
        omega
    have h0_not : 0 ∉ Finset.Ico 1 (beta n τ - 1) := fun h ↦ by
      have := (Finset.mem_Ico.mp h).1; omega
    have hcardS : (#S : ℝ) = (n : ℝ) - ((alpha n τ : ℝ) - (beta n τ : ℝ) + 1) := by
      have hS1 : #(insert 0 (Finset.Ico 1 (beta n τ - 1))) = 1 + (beta n τ - 2) := by
        rw [Finset.card_insert_of_notMem h0_not, Nat.card_Ico]; omega
      have hS2 : #(Finset.Ico (alpha n τ) n) = n - alpha n τ := Nat.card_Ico _ _
      have hc : #S = 1 + (beta n τ - 2) + (n - alpha n τ) := by
        dsimp only [S]; rw [Finset.card_union_of_disjoint hdisj, hS1, hS2]
      rw [hc]
      have h1 : ((beta n τ - 2 : ℕ) : ℝ) = (beta n τ : ℝ) - 2 := by
        rw [Nat.cast_sub hβ2]; norm_num
      have h2 : ((n - alpha n τ : ℕ) : ℝ) = (n : ℝ) - (alpha n τ : ℝ) :=
        Nat.cast_sub (hα_le_sub.trans (Nat.sub_le n 1))
      push_cast
      rw [h1, h2]
      ring
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [infiniteSchedulesMeasure_real_limAction_eq_one hτ_pos 0, hev,
      infiniteSchedulesMeasure_real_card_priorAgents_mem S hS_lt, hcardS, sub_div, div_self hn_ne]
  · intro m hm x hx
    obtain ⟨_, hmα⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hm2, hmn, hm_gt⟩ := hm_prop hm
    have hm_le_n : m - 1 < n := by omega
    have hev :
        {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1) =
              m} =
          {v : infiniteSchedules n | #(priorAgents v.1) = m - 1} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [dvspLimInfected_initialAction_zero hτ_pos v.2]
      split_ifs with hle
      · rw [Finset.card_singleton]; omega
      · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
    rw [infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass hτ_pos 0
      (by omega) hmn hm_gt hx, hev, infiniteSchedulesMeasure_real_card_priorAgents_eq hm_le_n,
      div_div]
  · intro x hx1 hxA
    have hemp :
        {v : infiniteSchedules n |
          dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = x} =
          ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hact
      let I := dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1
      have hI_le : #I ≤ alpha n τ := by
        dsimp only [I]
        rw [dvspLimInfected_initialAction_zero hτ_pos v.2]
        split_ifs with hle
        · simp [hα1]
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]
          omega
      by_cases hI_sub : (#I : ℝ) ≤ ((n : ℝ) - 1) * τ
      · exact hx1 (hact.symm.trans (dvspLimAction_eq_one_of_card_limInfected_le hτ_pos v.2 hI_sub))
      · push Not at hI_sub
        have h0I : (0 : Fin n) ∈ I := zero_mem_dvspLimInfected_initial (completeGraph n) τ 0 v.1
        have hβ_le : beta n τ ≤ #I := (min_le_left _ _).trans ((hlt_iff #I).mp hI_sub)
        have hmem := dvspLimAction_mem_actionProfileClass_of_lt hτ_pos v.2 h0I hI_sub
        rw [hact] at hmem
        exact hxA #I (Finset.mem_Icc.mpr ⟨hβ_le, hI_le⟩) hmem
    rw [hemp, measureReal_empty]

/-- Limiting action-profile distribution when `a = 0` and `τ < 1 / (n - 1)` (`\label{thm_ac_1}`
part 2). -/
theorem prob_limAction_initialAction_zero_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ : τ < 1 / ((n : ℝ) - 1)) :
    (∀ m ∈ Finset.Icc 1 n, ∀ x ∈ actionProfileClass n τ m,
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = x} =
          1 / ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) ∧
      (∀ x : Fin n → unitInterval,
        (∀ m ∈ Finset.Icc 1 n, x ∉ actionProfileClass n τ m) →
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = x} =
          0) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hprod_lt : ((n : ℝ) - 1) * τ < 1 := (lt_div_iff₀' hn1_pos).mp hτ |>.trans_eq (by ring)
  have hα_eq : alpha n τ = n := by
    rw [alpha_def, min_eq_right]
    have hlt_ceil : (n : ℝ) - 1 < 1 / τ := (lt_div_iff₀ hτ0).mpr (by linarith)
    have hsub_lt : n - 1 < ⌈1 / τ⌉₊ := by
      by_contra hle
      push Not at hle
      have hle' : (⌈1 / τ⌉₊ : ℝ) ≤ (n : ℝ) - 1 := by
        have := (Nat.cast_le (α := ℝ)).mpr hle
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      exact hlt_ceil.not_ge ((Nat.le_ceil (1 / τ)).trans hle')
    omega
  have hI_eq : ∀ v ∈ infiniteSchedules n,
      dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v =
        insert 0 (priorAgents v) := by
    intro v hv
    rw [dvspLimInfected_initialAction_zero hτ0 hv, hα_eq,
      ite_eq_right (not_le_of_gt (card_priorAgents_lt v))]
  refine ⟨?_, ?_⟩
  · intro m hm x hx
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    rcases eq_or_lt_of_le hmn with hm_eq | hmn_lt
    · rw [hm_eq] at hx ⊢
      rw [actionProfileClass_self, Set.mem_singleton_iff] at hx
      subst hx
      have hev :
          {v : infiniteSchedules n |
              (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1) :
                  ℝ) ≤ ((n : ℝ) - 1) * τ ∨
                #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1) =
                  n} =
            {v : infiniteSchedules n | #(priorAgents v.1) = n - 1} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        rw [hI_eq v.1 v.2, Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]
        have hnot : ¬ ((#(priorAgents v.1) + 1 : ℕ) : ℝ) ≤ ((n : ℝ) - 1) * τ := by
          push Not
          refine hprod_lt.trans_le ?_
          exact_mod_cast (by omega : 1 ≤ #(priorAgents v.1) + 1)
        simp only [hnot, false_or]
        omega
      rw [infiniteSchedulesMeasure_real_limAction_eq_one hτ0 0, hev,
        infiniteSchedulesMeasure_real_card_priorAgents_eq (Nat.sub_lt (NeZero.pos n) Nat.one_pos)]
      simp [Nat.choose_self]
    · have hm_gt : ((n : ℝ) - 1) * τ < (m : ℝ) :=
        hprod_lt.trans_le (by exact_mod_cast hm1)
      have hev :
          {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1) =
                m} =
            {v : infiniteSchedules n | #(priorAgents v.1) = m - 1} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        rw [hI_eq v.1 v.2, Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]
        omega
      rw [infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass hτ0 0
        hm1 hmn_lt hm_gt hx, hev, infiniteSchedulesMeasure_real_card_priorAgents_eq (by omega),
        div_div]
  · intro x hxA
    have hx1 : x ≠ 1 := by
      intro h1
      subst h1
      exact hxA n (Finset.mem_Icc.mpr ⟨NeZero.pos n, le_rfl⟩)
        (by rw [actionProfileClass_self]; exact Set.mem_singleton 1)
    refine infiniteSchedulesMeasure_real_limAction_eq_zero_of_not_mem hτ0 0 hx1 ?_
    intro m hm1 hmn _ hxm
    exact hxA m (Finset.mem_Icc.mpr ⟨hm1, hmn.le⟩) hxm

end ZeroInitialAction

end Papers.arxiv_2303_09771
