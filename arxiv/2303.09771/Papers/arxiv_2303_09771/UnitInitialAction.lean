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

public import Papers.arxiv_2303_09771.DistributionBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.2: Unit Initial Action (`a = 1`)

Formalization of Section 3.2 (`a = 1`) of `arXiv:2303.09771v1`: deterministic classification
`dvspLimInfected_initialAction_one`, general `2 ≤ n` repaired limiting distributions
`prob_limInfected_initialAction_one_repaired` and `prob_limAction_initialAction_one_repaired`,
`3 ≤ n` corollaries `prob_limInfected_initialAction_one` and
`prob_limAction_initialAction_one`, and explicit `n = 2` counterexamples.

## Main declarations

- `Papers.arxiv_2303_09771.dvspLimInfected_initialAction_one`: deterministic limiting
  infected set for `initialState n 1`.
- `Papers.arxiv_2303_09771.prob_limInfected_initialAction_one_repaired`,
  `prob_limInfected_initialAction_one`: repaired (`2 ≤ n`) and `3 ≤ n` statements of
  `\label{theo_1.5}`.
- `Papers.arxiv_2303_09771.prob_limAction_initialAction_one_repaired`,
  `prob_limAction_initialAction_one`: repaired (`2 ≤ n`) and `3 ≤ n` statements of
  `\label{thm_ac_1.5}`.
- `Papers.arxiv_2303_09771.counterexample_theo_1_5_n2`,
  `counterexample_thm_ac_1_5_n2`: explicit `n = 2, τ = 1 / 2` counterexamples to the unconditioned
  `n = 2` formulas.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:582-621, 1427-1509, 2229-2258`.

## Formalization Notes

In Theorems `\label{theo_1.5}` (`diseasepaper.tex:590-599`) and `\label{thm_ac_1.5}`
(`diseasepaper.tex:611-620`) for `a = 1` and `τ < 1 / (n - 1)`, Case 2.2 of the proof
(`diseasepaper.tex:1473`) uses `(n - 1) * τ > τ`, which fails at `n = 2` (`(2 - 1) * τ = τ`).
For `n = 2` and `0 < τ < 1`, both `I(S_∞) = {0}` and `I(S_∞) = Finset.univ` (resp.
`a_N(S_∞) ∈ A_1` and `a_N(S_∞) = 1`) have probability `1 / 2` rather than `1 / 4` and `3 / 4`
(`counterexample_theo_1_5_n2`, `counterexample_thm_ac_1_5_n2`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section UnitInitialAction

private lemma viralExposure_initial_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i : Fin n} (hi0 : i ≠ 0) :
    viralExposure (completeGraph n) (initialState n 1) i = 1 / ((n : ℝ) - 1) := by
  rw [viralExposure_completeGraph, infected_initialState]
  have hden : ∑ j ∈ Finset.univ.erase i, ((initialState n (1 : unitInterval)).action j : ℝ) =
      (n : ℝ) - 1 := by
    simp only [action_initialState, Set.Icc.coe_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hi0), Finset.sum_singleton, hden]
  rfl

private lemma step_one_initial_one_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hge : τ < 1 / ((n : ℝ) - 1)) {v : ℕ → Fin n} (hv0 : v 0 ≠ 0) :
    ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action (v 0) :
        ℝ) = ((n : ℝ) - 1) * τ ∧
      (∀ j ≠ v 0,
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action j = 1) ∧
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).infected =
        Finset.univ.erase (v 0) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hprod_lt : ((n : ℝ) - 1) * τ < 1 := (lt_div_iff₀' hn1_pos).mp hge |>.trans_eq (by ring)
  set i := v 0 with hi_def
  have hr0 : viralExposure (completeGraph n) (initialState n 1) i = 1 / ((n : ℝ) - 1) :=
    viralExposure_initial_one hn hv0
  have hmid0_i :
      ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action i : ℝ) =
        ((n : ℝ) - 1) * τ := by
    rw [action_dvspMidAt, dvsp_zero, ← hi_def, Function.update_self,
      coe_bestResponse_of_notMem_of_pos (by simp [hv0]) (by rw [hr0]; positivity) hτ.le, hr0,
      constImmunity_apply, div_div_eq_mul_div, div_one, mul_comm, min_eq_right hprod_lt.le]
  have hmid0_ne : ∀ j ≠ i,
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action j = 1 := by
    intro j hj
    rw [action_dvspMidAt, dvsp_zero, ← hi_def, Function.update_of_ne hj]; rfl
  refine ⟨hmid0_i, hmid0_ne, ?_⟩
  ext j
  rw [infected_dvsp_succ, dvsp_zero, infected_initialState, Finset.mem_union,
    Finset.mem_filter, Finset.mem_erase]
  refine ⟨fun hj ↦ hj.elim (fun h0 ↦ ?_) fun ⟨_, hlt⟩ ↦ ?_, fun ⟨hji, _⟩ ↦ ?_⟩
  · rw [Finset.mem_singleton.mp h0]; exact ⟨hv0.symm, Finset.mem_univ _⟩
  · refine ⟨fun hji ↦ ?_, Finset.mem_univ _⟩
    subst hji
    have hnot := notMem_infected_succ_of_move
      (show i ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).infected by
        simp [dvsp_zero, infected_initialState, hv0])
      hi_def.symm (fun _ _ ↦ completeGraph_nonneg _ _) hτ.le
    rw [infected_dvsp_succ, dvsp_zero, infected_initialState, Finset.mem_union,
      Finset.mem_filter] at hnot
    exact hnot (Or.inr ⟨Finset.mem_univ _, hlt⟩)
  · by_cases hj0 : j = 0
    · subst hj0; exact Or.inl (Finset.mem_singleton_self 0)
    · right
      refine ⟨Finset.mem_univ j, ?_⟩
      have hden :
          ∑ k ∈ Finset.univ.erase j,
              ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action
                k : ℝ) =
            ((n : ℝ) - 2) + ((n : ℝ) - 1) * τ := by
        have hi_in : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
        have hc_er : #((Finset.univ.erase j).erase i) = n - 2 := by
          rw [Finset.card_erase_of_mem hi_in, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hrest :
            ∑ k ∈ (Finset.univ.erase j).erase i,
              ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action
                k : ℝ) = (n : ℝ) - 2 := by
          have h1 : ∀ k ∈ (Finset.univ.erase j).erase i,
              ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action
                k : ℝ) = 1 := fun k hk ↦ by
            rw [hmid0_ne k (Finset.mem_erase.mp hk).1, Set.Icc.coe_one]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hc_er,
            Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
        rw [← Finset.add_sum_erase _ _ hi_in, hmid0_i, hrest]
        ring
      have hden_pos : 0 < ((n : ℝ) - 2) + ((n : ℝ) - 1) * τ := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [mul_pos hn1_pos hτ]
      have hden_lt : ((n : ℝ) - 2) + ((n : ℝ) - 1) * τ < (n : ℝ) - 1 := by linarith
      have hrj : viralExposure (completeGraph n)
          (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0) j =
          1 / (((n : ℝ) - 2) + ((n : ℝ) - 1) * τ) := by
        rw [viralExposure_completeGraph, infected_dvspMidAt, dvsp_zero, infected_initialState,
          Finset.erase_eq_of_notMem (by simp [hj0]), Finset.sum_singleton,
          hmid0_ne 0 hv0.symm, hden]
        simp
      rw [hmid0_ne j hji, hrj, constImmunity_apply]
      simp only [Set.Icc.coe_one, one_mul]
      exact hge.trans ((one_div_lt_one_div hn1_pos hden_pos).mpr hden_lt)

/-- Deterministic classification of `dvspLimInfected` when initial actions equal `1` (`2 ≤ n`,
`0 < τ`). -/
theorem dvspLimInfected_initialAction_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (v : ℕ → Fin n) :
    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v =
      if 1 / ((n : ℝ) - 1) ≤ τ then {0}
      else if v 0 = 0 then Finset.univ
      else if n = 2 ∨ v 1 = v 0 then Finset.univ.erase (v 0)
      else Finset.univ := by
  have hg : ∀ p q : Fin n, p ≠ q → 0 ≤ completeGraph n p q := fun p q _ ↦ completeGraph_nonneg p q
  have hτc : ∀ i : Fin n, 0 ≤ constImmunity n τ i := fun _ ↦ hτ.le
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  split_ifs with hge hv0 hsub
  · have hmid0_act :
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action =
          fun _ ↦ 1 := by
      rw [action_dvspMidAt, dvsp_zero]
      funext j
      by_cases hj : j = v 0
      · rw [hj, Function.update_self]
        by_cases hj0 : v 0 = 0
        · rw [hj0]; exact bestResponse_of_mem_infected (by simp [infected_initialState])
        · have hr : viralExposure (completeGraph n) (initialState n 1) (v 0) = 1 / ((n : ℝ) - 1) :=
            viralExposure_initial_one hn hj0
          ext
          rw [coe_bestResponse_of_notMem_of_pos (by simp [hj0]) (by rw [hr]; positivity) hτ.le, hr,
            constImmunity_apply]
          exact min_eq_left ((le_div_iff₀ (one_div_pos.mpr hn1_pos)).mpr (by linarith))
      · rw [Function.update_of_ne hj]; rfl
    have hI1 :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).infected = {0} := by
      refine Finset.Subset.antisymm (fun j hj ↦ ?_)
        ((by simp : ({0} : Finset (Fin n)) =
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).infected) ▸
          infected_subset_infected_succ _ _ _ _ _)
      rw [infected_dvsp_succ, dvsp_zero, infected_initialState, Finset.mem_union,
        Finset.mem_filter] at hj
      refine hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj0 ↦ ?_
      have hmid_eq : dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0 =
          initialState n 1 := EpidemicState.ext rfl hmid0_act
      rw [hmid_eq, viralExposure_initial_one hn (Finset.notMem_singleton.mp hj0),
        action_initialState, Set.Icc.coe_one, one_mul, constImmunity_apply] at hlt
      exact hlt.not_ge hge
    have habs : IsInfectedAbsorbing (completeGraph n) (constImmunity n τ)
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1) := by
      refine ⟨fun k _ ↦ by rw [action_dvsp_succ_eq_dvspMidAt, hmid0_act], fun j hj ↦ ?_⟩
      have hj0 : j ≠ 0 := fun h0 ↦ hj (by rw [hI1, h0, Finset.mem_singleton])
      have hS1 : dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1 =
          initialState n 1 :=
        EpidemicState.ext hI1 (by rw [action_dvsp_succ_eq_dvspMidAt, hmid0_act]; rfl)
      rw [hS1, viralExposure_initial_one hn hj0, action_initialState]
      simpa using hge
    exact (dvspLimInfected_eq_of_isInfectedAbsorbing habs hg hτc).2.trans hI1
  · push Not at hge
    have hmid0_act :
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0).action =
          fun _ ↦ 1 := by
      rw [action_dvspMidAt, dvsp_zero, hv0]
      funext j
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, bestResponse_of_mem_infected (by simp [infected_initialState])]
      · rw [Function.update_of_ne hj]; rfl
    have hI1 :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).infected =
          Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0; exact infected_subset_infected_succ _ _ _ _ _ (by simp [infected_initialState])
      · rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter]
        right
        refine ⟨Finset.mem_univ j, ?_⟩
        have hmid_eq : dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 0 =
            initialState n 1 := EpidemicState.ext rfl hmid0_act
        rw [hmid_eq, viralExposure_initial_one hn hj0, action_initialState]
        simpa using hge
    exact Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_dvspLimInfected_iff.mpr ⟨1, hI1 ▸ Finset.mem_univ j⟩
  · push Not at hge
    obtain ⟨hmid0_i, hmid0_ne, hI1⟩ := step_one_initial_one_ne hn hτ hge hv0
    set i := v 0 with hi_def
    rcases hsub with hn2 | hv1
    · have h2r : (n : ℝ) - 1 = 1 := by rw [hn2]; norm_num
      have hone : ∀ k ∈
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).infected,
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).action k = 1 := by
        intro k hk
        rw [hI1, Finset.mem_erase] at hk
        rw [action_dvsp_succ_eq_dvspMidAt, hmid0_ne k hk.1]
      have hle : ∀ j ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).infected,
          ((dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).action j : ℝ) ≤
            constImmunity n τ j := by
        intro j hj
        have hji : j = i := by
          by_contra hne
          exact hj (hI1 ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst hji
        rw [action_dvsp_succ_eq_dvspMidAt, hmid0_i, h2r, one_mul, constImmunity_apply]
      exact (dvspLimInfected_eq_of_action_one_and_le_tau hone hle hg hτc).trans hI1
    · have hI2 :
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 2).infected =
            Finset.univ.erase i := by
        refine Finset.Subset.antisymm (fun j hj ↦ ?_)
          (by rw [← hI1]; exact infected_subset_infected_succ _ _ _ _ _)
        by_cases hji : j = i
        · subst hji
          exact absurd hj (notMem_infected_succ_of_move (by rw [hI1]; simp) hv1
            (fun _ _ ↦ completeGraph_nonneg _ _) (by simp [hτ.le]))
        · exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
      have hone : ∀ k ∈
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 2).infected,
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 2).action k = 1 := by
        intro k hk
        rw [hI2, Finset.mem_erase] at hk
        rw [action_dvsp_succ_eq_dvspMidAt, (action_dvsp_eq_of_ne (hv1.symm ▸ hk.1).symm).1,
          action_dvsp_succ_eq_dvspMidAt, hmid0_ne k hk.1]
      have hr_i : viralExposure (completeGraph n)
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1) i = 1 := by
        rw [viralExposure_completeGraph, hI1]
        have hsum1 : ∑ j ∈ Finset.univ.erase i,
            ((dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).action j : ℝ) =
            (n : ℝ) - 1 := by
          have hc : ∀ j ∈ Finset.univ.erase i,
              ((dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).action j : ℝ) =
                1 := by
            intro j hj
            rw [action_dvsp_succ_eq_dvspMidAt, hmid0_ne j (Finset.mem_erase.mp hj).1]; rfl
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [Finset.erase_eq_of_notMem (by simp), hsum1, div_self hn1_pos.ne']
      have hle : ∀ j ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 2).infected,
          ((dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 2).action j : ℝ) ≤
            constImmunity n τ j := by
        intro j hj
        have hji : j = i := by
          by_contra hne
          exact hj (hI2 ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst hji
        rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hv1, Function.update_self,
          coe_bestResponse_of_notMem_of_pos (by rw [hI1]; simp) (by rw [hr_i]; positivity) hτ.le,
          hr_i, constImmunity_apply, div_one, min_eq_right]
        have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        exact hge.le.trans (div_le_self zero_le_one hn1_ge1)
      exact (dvspLimInfected_eq_of_action_one_and_le_tau hone hle hg hτc).trans hI2
  · push Not at hge hsub
    obtain ⟨hn2, hv1⟩ := hsub
    have hn3 : 3 ≤ n := by omega
    obtain ⟨hmid0_i, hmid0_ne, hI1⟩ := step_one_initial_one_ne hn hτ hge hv0
    set i := v 0 with hi_def
    have hmid1_i :
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).action i :
          ℝ) = ((n : ℝ) - 1) * τ := by
      rw [(action_dvsp_eq_of_ne hv1).1, action_dvsp_succ_eq_dvspMidAt, hmid0_i]
    have hmid1_ne : ∀ j ≠ i,
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).action j = 1 := by
      intro j hj
      by_cases hvp : v 1 = j
      · rw [action_dvspMidAt, hvp, Function.update_self,
          bestResponse_of_mem_infected
            (by rw [hI1]; exact Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)]
      · rw [(action_dvsp_eq_of_ne hvp).1, action_dvsp_succ_eq_dvspMidAt, hmid0_ne j hj]
    have hri1 : viralExposure (completeGraph n)
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 1) i = 1 := by
      rw [viralExposure_completeGraph, infected_dvspMidAt, hI1, Finset.erase_eq_of_notMem (by simp)]
      have hsum1 : ∑ j ∈ Finset.univ.erase i,
          ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n 1) v 1).action j : ℝ) =
          (n : ℝ) - 1 := by
        rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [hmid1_ne j (Finset.mem_erase.mp hj).1, Set.Icc.coe_one]]
        simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
      rw [hsum1, div_self hn1_pos.ne']
    have hi_in2 :
        i ∈ (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 2).infected := by
      rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter]
      right
      refine ⟨Finset.mem_univ i, ?_⟩
      rw [hmid1_i, hri1, mul_one, constImmunity_apply]
      have hn1_gt1 : (1 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      nlinarith
    have hI2 :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n 1) v 2).infected =
          Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
      by_cases hji : j = i
      · exact hji ▸ hi_in2
      · exact infected_subset_infected_succ _ _ _ _ _
          (hI1 ▸ Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
    exact Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_dvspLimInfected_iff.mpr ⟨2, hI2 ▸ Finset.mem_univ j⟩

/-- Repaired Theorem `\label{theo_1.5}` for all `2 ≤ n` (`a = 1`, `0 < τ`). -/
theorem prob_limInfected_initialAction_one_repaired {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = J} =
      if 1 / ((n : ℝ) - 1) ≤ τ then (if J = {0} then 1 else 0)
      else if (0 : Fin n) ∈ J ∧ #J = n - 1 then
        (if n = 2 then 1 / 2 else 1 / (n : ℝ) ^ 2)
      else if J = Finset.univ then
        (if n = 2 then 1 / 2 else 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2)
      else 0 := by
  by_cases hge : 1 / ((n : ℝ) - 1) ≤ τ
  · simp only [hge, ↓reduceIte]
    have hdet : ∀ v : infiniteSchedules n,
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = {0} := by
      intro v
      rw [dvspLimInfected_initialAction_one hn hτ v.1, ite_eq_left hge]
    split_ifs with hJ0
    · subst hJ0
      have huniv :
          {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                ({0} : Finset (Fin n))} =
            Set.univ := Set.eq_univ_iff_forall.mpr hdet
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    · have hemp :
          {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = J} =
            ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv; exact hJ0 (hv.symm.trans (hdet v))
      rw [hemp, measureReal_empty]
  · simp only [hge, ↓reduceIte]
    have hlt : τ < 1 / ((n : ℝ) - 1) := lt_of_not_ge hge
    by_cases hn2 : n = 2
    · subst hn2
      simp only [↓reduceIte]
      have hdet : ∀ v : ℕ → Fin 2,
          dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v =
            if v 0 = 0 then Finset.univ else {0} := by
        intro v
        rw [dvspLimInfected_initialAction_one (by omega) hτ v, ite_eq_right hge]
        simp only [true_or, ↓reduceIte]
        split_ifs with hv0
        · rfl
        · have hv0_1 : v 0 = 1 := by omega
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true, hv0_1]
          omega
      have hU0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := fun h ↦ by
        have := (Finset.ext_iff.mp h 1).mp (Finset.mem_univ 1)
        simp at this
      split_ifs with hsub hU
      · have hJ0 : J = {0} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hsub.1)
            (by rw [hsub.2]; norm_num)).symm
        subst hJ0
        have hev :
            {v : infiniteSchedules 2 |
                dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
                  {0}} =
              Subtype.val ⁻¹' {v : ℕ → Fin 2 | v 0 = 1} := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdet v.1]
          rcases (by omega : v.1 0 = 0 ∨ v.1 0 = 1) with h0 | h0 <;> simp [h0, hU0]
        have hm : MeasurableSet {v : ℕ → Fin 2 | v 0 = 1} := by
          change MeasurableSet ((fun v : ℕ → Fin 2 ↦ v 0) ⁻¹' ({1} : Set (Fin 2)))
          exact (measurable_pi_apply 0) (measurableSet_singleton 1)
        rw [hev, infiniteSchedulesMeasure_real_preimage hm, agentSeqMeasure_real_apply_zero_eq]
        norm_num
      · subst hU
        have hev :
            {v : infiniteSchedules 2 |
                dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
                  Finset.univ} =
              Subtype.val ⁻¹' {v : ℕ → Fin 2 | v 0 = 0} := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdet v.1]
          rcases (by omega : v.1 0 = 0 ∨ v.1 0 = 1) with h0 | h0 <;> simp [h0, hU0.symm]
        have hm : MeasurableSet {v : ℕ → Fin 2 | v 0 = 0} := by
          change MeasurableSet ((fun v : ℕ → Fin 2 ↦ v 0) ⁻¹' ({0} : Set (Fin 2)))
          exact (measurable_pi_apply 0) (measurableSet_singleton 0)
        rw [hev, infiniteSchedulesMeasure_real_preimage hm, agentSeqMeasure_real_apply_zero_eq]
        norm_num
      · have hemp :
            {v : infiniteSchedules 2 |
                dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
                  J} =
              ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hdet v.1]
          split_ifs
          · exact fun h ↦ hU h.symm
          · intro h0; subst h0; exact hsub ⟨Finset.mem_singleton_self 0, by norm_num⟩
        rw [hemp, measureReal_empty]
    · simp only [hn2, ↓reduceIte]
      have hn3 : 3 ≤ n := by omega
      have hcard_er : ∀ i : Fin n, #(Finset.univ.erase i) = n - 1 := fun i ↦ by
        simp [Finset.card_erase_of_mem]
      have hdet : ∀ v : ℕ → Fin n,
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v =
            if v 0 ≠ 0 ∧ v 1 = v 0 then Finset.univ.erase (v 0) else Finset.univ := by
        intro v
        rw [dvspLimInfected_initialAction_one hn hτ v, ite_eq_right hge]
        by_cases hv0 : v 0 = 0
        · simp [hv0]
        · by_cases hv1 : v 1 = v 0
          · simp [hv0, hv1]
          · simp [hv0, hv1, hn2]
      split_ifs with hsub hU
      · obtain ⟨h0J, hJc⟩ := hsub
        have hc_comp : #Jᶜ = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hJc]; omega
        obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hc_comp
        have hJi : J = Finset.univ.erase i := by
          ext x
          have hxc : x ∈ Jᶜ ↔ x = i := by rw [hi_eq, Finset.mem_singleton]
          simpa [Finset.mem_compl, Finset.mem_erase] using not_iff_not.mpr hxc
        have hi0 : i ≠ 0 := by
          intro rfl; exact (hJi ▸ h0J |> Finset.mem_erase.mp).1 rfl
        have hev :
            {v : infiniteSchedules n |
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                  J} =
              Subtype.val ⁻¹' {v : ℕ → Fin n | v 0 = i ∧ v 1 = i} := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdet v.1]
          split_ifs with hcond
          · refine ⟨fun h ↦ ?_, fun ⟨h0, _⟩ ↦ h0 ▸ hJi.symm⟩
            have hcomp : (Finset.univ.erase (v.1 0))ᶜ = Jᶜ := congrArg compl h
            have h1 : (Finset.univ.erase (v.1 0))ᶜ = {v.1 0} := by ext x; simp
            rw [h1, hi_eq, Finset.singleton_inj] at hcomp
            exact ⟨hcomp, hcond.2.trans hcomp⟩
          · refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ absurd ⟨h0 ▸ hi0, h1.trans h0.symm⟩ hcond⟩
            have hc := congrArg Finset.card h
            rw [Finset.card_univ, Fintype.card_fin, hJc] at hc
            omega
        have hm : MeasurableSet {v : ℕ → Fin n | v 0 = i ∧ v 1 = i} := by
          change MeasurableSet
            ((fun v : ℕ → Fin n ↦ v 0) ⁻¹' {i} ∩ (fun v : ℕ → Fin n ↦ v 1) ⁻¹' {i})
          exact ((measurable_pi_apply 0) (measurableSet_singleton i)).inter
            ((measurable_pi_apply 1) (measurableSet_singleton i))
        rw [hev, infiniteSchedulesMeasure_real_preimage hm,
          agentSeqMeasure_real_apply_zero_and_one_eq]
      · subst hU
        let E : Fin n → Set (infiniteSchedules n) :=
          fun i ↦ Subtype.val ⁻¹' {v : ℕ → Fin n | v 0 = i ∧ v 1 = i}
        have hcompl :
            ({v : infiniteSchedules n |
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                  Finset.univ})ᶜ =
              ⋃ i ∈ Finset.univ.erase (0 : Fin n), E i := by
          ext v; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
            Finset.mem_erase, Finset.mem_univ, and_true, E, hdet v.1]
          split_ifs with hcond
          · have hne : Finset.univ.erase (v.1 0) ≠ Finset.univ := fun h ↦ by
              have := congrArg Finset.card h
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin] at this
              omega
            exact iff_of_true hne ⟨v.1 0, hcond.1, rfl, hcond.2⟩
          · exact iff_of_false (fun h ↦ h rfl)
              fun ⟨i, hi0, h0, h1⟩ ↦ hcond ⟨h0 ▸ hi0, h1.trans h0.symm⟩
        have hdisj : Set.PairwiseDisjoint (Finset.univ.erase (0 : Fin n) : Set (Fin n)) E := by
          intro i₁ _ i₂ _ hne
          exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.1.symm.trans hv₂.1)
        have hmeasE : ∀ i : Fin n, MeasurableSet (E i) := fun i ↦ by
          change MeasurableSet (Subtype.val ⁻¹'
            ((fun v : ℕ → Fin n ↦ v 0) ⁻¹' {i} ∩ (fun v : ℕ → Fin n ↦ v 1) ⁻¹' {i}))
          exact (((measurable_pi_apply 0) (measurableSet_singleton i)).inter
            ((measurable_pi_apply 1) (measurableSet_singleton i))).preimage measurable_subtype_coe
        have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin n),
            (infiniteSchedulesMeasure n).real (E i) = 1 / (n : ℝ) ^ 2 := fun i _ ↦ by
          have hm : MeasurableSet {v : ℕ → Fin n | v 0 = i ∧ v 1 = i} := by
            change MeasurableSet
              ((fun v : ℕ → Fin n ↦ v 0) ⁻¹' {i} ∩ (fun v : ℕ → Fin n ↦ v 1) ⁻¹' {i})
            exact ((measurable_pi_apply 0) (measurableSet_singleton i)).inter
              ((measurable_pi_apply 1) (measurableSet_singleton i))
          rw [infiniteSchedulesMeasure_real_preimage hm, agentSeqMeasure_real_apply_zero_and_one_eq]
        have hcompl_val :
            (infiniteSchedulesMeasure n).real
                ({v : infiniteSchedules n |
                    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                      Finset.univ})ᶜ =
              ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
          rw [hcompl, measureReal_biUnion_finset hdisj fun i _ ↦ hmeasE i,
            Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hmeas_U : MeasurableSet
            {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                Finset.univ} :=
          (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
        have hadd := measureReal_add_measureReal_compl (μ := infiniteSchedulesMeasure n) hmeas_U
        rw [hcompl_val, show (infiniteSchedulesMeasure n).real Set.univ = 1 from by
          rw [measureReal_def, measure_univ, ENNReal.toReal_one]] at hadd
        linarith
      · have hemp :
            {v : infiniteSchedules n |
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                  J} =
              ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hdet v.1]
          split_ifs with hcond
          · intro hJ; subst hJ
            exact hsub ⟨Finset.mem_erase.mpr ⟨hcond.1.symm, Finset.mem_univ _⟩, hcard_er (v.1 0)⟩
          · exact fun hJ ↦ hU hJ.symm
        rw [hemp, measureReal_empty]

/-- Limiting distribution of the infected set when `a = 1` and `3 ≤ n`. -/
theorem prob_limInfected_initialAction_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = J} =
      if 1 / ((n : ℝ) - 1) ≤ τ then (if J = {0} then 1 else 0)
      else if (0 : Fin n) ∈ J ∧ #J = n - 1 then 1 / (n : ℝ) ^ 2
      else if J = Finset.univ then 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2
      else 0 := by
  rw [prob_limInfected_initialAction_one_repaired (by omega) hτ J]
  have hne2 : n ≠ 2 := by omega
  simp [hne2]

/-- Explicit `n = 2`, `τ = 1 / 2` counterexample showing `\label{theo_1.5}` fails at `n = 2`. -/
theorem counterexample_theo_1_5_n2 :
    let τ : ℝ := 1 / 2
    τ < 1 / ((2 : ℝ) - 1) ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
              ({0} : Finset (Fin 2))} = 1 / 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
              ({0} : Finset (Fin 2))} ≠ 1 / (2 : ℝ) ^ 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
              Finset.univ} = 1 / 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
              Finset.univ} ≠ 1 - ((2 : ℝ) - 1) / (2 : ℝ) ^ 2 := by
  intro τ
  have h0 := prob_limInfected_initialAction_one_repaired (n := 2) (by decide) (τ := τ)
    (by norm_num [τ]) ({0} : Finset (Fin 2))
  have hU := prob_limInfected_initialAction_one_repaired (n := 2) (by decide) (τ := τ)
    (by norm_num [τ]) (Finset.univ : Finset (Fin 2))
  have h0_val :
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
              ({0} : Finset (Fin 2))} = 1 / 2 := by
    rw [h0]; norm_num [τ]
  have hU_val :
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 =
              Finset.univ} = 1 / 2 := by
    rw [hU]; norm_num [τ]
  refine ⟨by norm_num [τ], h0_val, ?_, hU_val, ?_⟩ <;> [rw [h0_val]; rw [hU_val]] <;> norm_num

/-- Repaired Theorem `\label{thm_ac_1.5}` for all `2 ≤ n` (`a = 1`, `0 < τ`). -/
theorem prob_limAction_initialAction_one_repaired {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) :
    if 1 / ((n : ℝ) - 1) ≤ τ then
      ∀ x : Fin n → unitInterval,
        (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = x} =
          if x = 1 then 1 else 0
    else
      ((infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = 1} =
          if n = 2 then 1 / 2 else 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2) ∧
        (∀ x ∈ actionProfileClass n τ (n - 1),
          (infiniteSchedulesMeasure n).real
              {v : infiniteSchedules n |
                dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = x} =
            if n = 2 then 1 / 2 else 1 / (n : ℝ) ^ 2) ∧
        (∀ x : Fin n → unitInterval, x ≠ 1 → x ∉ actionProfileClass n τ (n - 1) →
          (infiniteSchedulesMeasure n).real
              {v : infiniteSchedules n |
                dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = x} =
            0) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  by_cases hge : 1 / ((n : ℝ) - 1) ≤ τ
  · simp only [hge, ↓reduceIte]
    have hprod_ge : 1 ≤ ((n : ℝ) - 1) * τ := by
      linarith [(div_le_iff₀ hn1_pos).mp hge]
    have hact1 : ∀ v : infiniteSchedules n,
        dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = 1 := by
      intro v
      refine dvspLimAction_eq_one_of_card_limInfected_le hτ v.2 ?_
      rw [dvspLimInfected_initialAction_one hn hτ v.1, ite_eq_left hge, Finset.card_singleton]
      simpa using hprod_ge
    intro x
    split_ifs with hx1
    · subst hx1
      have huniv :
          {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = 1} =
            Set.univ := Set.eq_univ_iff_forall.mpr hact1
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    · have hemp :
          {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = x} =
            ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv; exact hx1 (hv.symm.trans (hact1 v))
      rw [hemp, measureReal_empty]
  · simp only [hge, ↓reduceIte]
    have hlt : τ < 1 / ((n : ℝ) - 1) := lt_of_not_ge hge
    have hprod_lt : ((n : ℝ) - 1) * τ < 1 := (lt_div_iff₀' hn1_pos).mp hlt |>.trans_eq (by ring)
    have hnm1_gt : ((n : ℝ) - 1) * τ < ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h1_le_nm1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact hprod_lt.trans_le h1_le_nm1
    have hU :
        (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                Finset.univ} =
          if n = 2 then 1 / 2 else 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
      rw [prob_limInfected_initialAction_one_repaired hn hτ Finset.univ, ite_eq_right hge]
      have hcard_U : #(Finset.univ : Finset (Fin n)) = n := by simp
      have hne_sub : ¬ ((0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) ∧
          #(Finset.univ : Finset (Fin n)) = n - 1) := by omega
      rw [ite_eq_right (fun h ↦ absurd h hne_sub), ite_eq_left rfl]
    have hcard_n1 :
        (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1) =
                n - 1} =
          if n = 2 then 1 / 2 else ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
      have hmeas_c : MeasurableSet
          {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1) =
              n - 1} := by
        let S := (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ #J = n - 1)
        have hu :
            {v : infiniteSchedules n |
                #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1) =
                  n - 1} =
              ⋃ J ∈ S,
                {v : infiniteSchedules n |
                  dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                    J} := by
          ext v; simp [S]
        rw [hu]
        exact MeasurableSet.biUnion (Finset.countable_toSet S) fun J _ ↦
          (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
      have hpart :
          ({v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                Finset.univ})ᶜ =
            {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1) =
                n - 1} := by
        ext v
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
          dvspLimInfected_initialAction_one hn hτ v.1, ite_eq_right hge]
        by_cases hv0 : v.1 0 = 0
        · simp only [hv0, ↓reduceIte, not_true_eq_false, false_iff]
          rw [Finset.card_univ, Fintype.card_fin]; omega
        · simp only [hv0, ↓reduceIte]
          by_cases hsub : n = 2 ∨ v.1 1 = v.1 0
          · simp only [hsub, ↓reduceIte]
            have hneU : Finset.univ.erase (v.1 0) ≠ Finset.univ := fun h ↦ by
              have := congrArg Finset.card h
              simp [Finset.card_erase_of_mem] at this; omega
            exact iff_of_true hneU (by simp [Finset.card_erase_of_mem])
          · simp only [hsub, ↓reduceIte]
            exact iff_of_false (fun h ↦ h trivial) fun h ↦ by
              simp [Finset.card_univ, Fintype.card_fin] at h; omega
      have hmeas_U : MeasurableSet
          {v : infiniteSchedules n |
            dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
              Finset.univ} :=
        (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
      have hadd := measureReal_add_measureReal_compl (μ := infiniteSchedulesMeasure n) hmeas_U
      rw [hpart, hU, show (infiniteSchedulesMeasure n).real Set.univ = 1 from by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]] at hadd
      split_ifs at hadd ⊢ <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · have hev :
          {v : infiniteSchedules n |
              (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1) :
                  ℝ) ≤ ((n : ℝ) - 1) * τ ∨
                #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1) =
                  n} =
            {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
                Finset.univ} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        have h1_le : 1 ≤ #(dvspLimInfected (completeGraph n) (constImmunity n τ)
            (initialState n 1) v.1) :=
          Finset.card_pos.mpr ⟨0, zero_mem_dvspLimInfected_initial (completeGraph n) τ 1 v.1⟩
        have hnot : ¬ (#(dvspLimInfected (completeGraph n) (constImmunity n τ)
            (initialState n 1) v.1) : ℝ) ≤ ((n : ℝ) - 1) * τ := by
          push Not
          exact hprod_lt.trans_le (by exact_mod_cast h1_le)
        simp only [hnot, false_or]
        exact ⟨fun h ↦ Finset.eq_univ_of_card _ (by simpa using h), fun h ↦ by simp [h]⟩
      rw [infiniteSchedulesMeasure_real_limAction_eq_one hτ 1, hev, hU]
    · intro x hx
      rw [infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass hτ 1
        (by omega) (by omega) hnm1_gt hx, hcard_n1]
      have hch : ((n - 1).choose (n - 1 - 1) : ℝ) = (n : ℝ) - 1 := by
        have h1 : n - 1 - 1 = n - 2 := by omega
        have h2 : n - 1 = (n - 2) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ n),
          Nat.cast_ofNat]
        ring
      rw [hch]
      split_ifs with hn2
      · subst hn2; norm_num
      · have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
        field_simp [hn1_ne]
    · intro x hx1 hxA
      have hemp :
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = x} =
            ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hact
        let I := dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 1) v.1
        have hcard_cases : #I = n - 1 ∨ #I = n := by
          dsimp only [I]
          rw [dvspLimInfected_initialAction_one hn hτ v.1, ite_eq_right hge]
          split_ifs
          · right; simp
          · left; simp [Finset.card_erase_of_mem]
          · right; simp
        rcases hcard_cases with hI_n1 | hI_n
        · have h0I : (0 : Fin n) ∈ I := zero_mem_dvspLimInfected_initial (completeGraph n) τ 1 v.1
          have hmem := dvspLimAction_mem_actionProfileClass_of_lt hτ v.2 h0I (hI_n1 ▸ hnm1_gt)
          rw [hI_n1, hact] at hmem
          exact hxA hmem
        · have huniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI_n)
          have h1 : dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 =
              1 := by
            funext i
            exact dvspLimAction_eq_one_of_mem_limInfected v.2
              (by rw [show dvspLimInfected (completeGraph n) (constImmunity n τ)
                (initialState n 1) v.1 = Finset.univ from huniv]; exact Finset.mem_univ i)
          exact hx1 (hact.symm.trans h1)
      rw [hemp, measureReal_empty]

/-- Limiting distribution of the action profile when `a = 1` and `3 ≤ n`. -/
theorem prob_limAction_initialAction_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) :
    if 1 / ((n : ℝ) - 1) ≤ τ then
      ∀ x : Fin n → unitInterval,
        (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = x} =
          if x = 1 then 1 else 0
    else
      ((infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = 1} =
          1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2) ∧
        (∀ x ∈ actionProfileClass n τ (n - 1),
          (infiniteSchedulesMeasure n).real
              {v : infiniteSchedules n |
                dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = x} =
            1 / (n : ℝ) ^ 2) ∧
        (∀ x : Fin n → unitInterval, x ≠ 1 → x ∉ actionProfileClass n τ (n - 1) →
          (infiniteSchedulesMeasure n).real
              {v : infiniteSchedules n |
                dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 1) v.1 = x} =
            0) := by
  have hrep := prob_limAction_initialAction_one_repaired (by omega : 2 ≤ n) hτ
  have hne2 : n ≠ 2 := by omega
  by_cases hge : 1 / ((n : ℝ) - 1) ≤ τ
  · rw [ite_eq_left hge] at hrep ⊢; exact hrep
  · rw [ite_eq_right hge] at hrep ⊢
    simp only [hne2, ↓reduceIte] at hrep
    exact hrep

/-- Explicit `n = 2`, `τ = 1 / 2` counterexample showing `\label{thm_ac_1.5}` fails at `n = 2`. -/
theorem counterexample_thm_ac_1_5_n2 :
    let τ : ℝ := 1 / 2
    let x₀ : Fin 2 → unitInterval := profileOfInfected τ ({0} : Finset (Fin 2))
    τ < 1 / ((2 : ℝ) - 1) ∧
      x₀ ∈ actionProfileClass 2 τ 1 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 = 1} =
        1 / 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 = 1} ≠
        1 - ((2 : ℝ) - 1) / (2 : ℝ) ^ 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 = x₀} =
        1 / 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 = x₀} ≠
        1 / (2 : ℝ) ^ 2 := by
  intro τ x₀
  have hlt : τ < 1 / ((2 : ℝ) - 1) := by norm_num [τ]
  have hx₀ : x₀ ∈ actionProfileClass 2 τ 1 := by
    rw [mem_actionProfileClass_iff_exists_finset (by norm_num [τ]) (by norm_num [τ]) le_rfl]
    exact ⟨{0}, Finset.mem_singleton_self 0, Finset.card_singleton 0, rfl⟩
  have hrep := prob_limAction_initialAction_one_repaired (n := 2) (by decide) (τ := τ)
    (by norm_num [τ])
  have hnot : ¬ (1 / (((2 : ℕ) : ℝ) - 1) ≤ τ) := by simpa using not_le.mpr hlt
  rw [ite_eq_right hnot] at hrep
  have h1_val :
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 = 1} =
        1 / 2 := by
    simpa only [↓reduceIte] using hrep.1
  have hx₀_val :
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 1) v.1 = x₀} =
        1 / 2 := by
    simpa only [↓reduceIte] using hrep.2.1 x₀ hx₀
  refine ⟨hlt, hx₀, h1_val, ?_, hx₀_val, ?_⟩ <;> [rw [h1_val]; rw [hx₀_val]] <;> norm_num

end UnitInitialAction

end Papers.arxiv_2303_09771
