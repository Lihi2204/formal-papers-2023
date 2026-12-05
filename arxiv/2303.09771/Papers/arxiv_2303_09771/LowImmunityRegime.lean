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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.4 (Part 2): Low Immunity Regime (`τ < a < 1` and `τ ≤ a / (n - 1)`)

Formalization of the second part of Section 3.4 (`τ < a < 1` with `0 < τ ≤ a / (n - 1)`) of
`arXiv:2303.09771v1`: deterministic classification `dvspLimInfected_lowImmunity`, general `2 ≤ n`
repaired limiting distributions `prob_limInfected_lowImmunity_repaired` and
`prob_limAction_lowImmunity_repaired`, `3 ≤ n` corollaries `prob_limInfected_lowImmunity` and
`prob_limAction_lowImmunity`, and explicit `n = 2`
counterexamples at `(a, τ) = (3 / 4, 1 / 2)`.

## Main declarations

- `Papers.arxiv_2303_09771.dvspLimInfected_lowImmunity`: deterministic limiting infected set when
  `0 < τ < a < 1` and `τ ≤ a / (n - 1)`.
- `Papers.arxiv_2303_09771.prob_limInfected_lowImmunity_repaired`,
  `prob_limInfected_lowImmunity`: repaired (`2 ≤ n`) and `3 ≤ n` statements of `\label{theo_4}`.
- `Papers.arxiv_2303_09771.prob_limAction_lowImmunity_repaired`,
  `prob_limAction_lowImmunity`: repaired (`2 ≤ n`) and `3 ≤ n` statements of `\label{thm_ac_5}`.
- `Papers.arxiv_2303_09771.counterexample_theo_4_n2`,
  `counterexample_thm_ac_5_n2`: explicit `n = 2, a = 3 / 4, τ = 1 / 2` counterexamples to the
  unconditioned `n = 2` formulas.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:920-960, 1900-1986, 2492-2521`.

## Formalization Notes

In Theorems `\label{theo_4}` (`diseasepaper.tex:924-939`) and `\label{thm_ac_5}`
(`diseasepaper.tex:944-960`) for `0 < τ < a < 1` and `τ < a / (n - 1)`, Case 2.2 of the proof
(`diseasepaper.tex:1949`) uses `(n - 1) * τ > τ`, which fails at `n = 2` (`(2 - 1) * τ = τ`).
For `n = 2` and `0 < τ < a < 1`, both `I(S_∞) = {0}` and `I(S_∞) = Finset.univ` (resp.
`a_N(S_∞) ∈ A_1` and `a_N(S_∞) = 1`) have probability `1 / 2` rather than `1 / 4` and `3 / 4`
(`counterexample_theo_4_n2`, `counterexample_thm_ac_5_n2`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section LowImmunityRegime

private lemma infected_univ_of_zero_move_lowImmunity {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ0 : 0 < τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    (hlt : τ < (a : ℝ) / ((n : ℝ) - 1)) {v : ℕ → Fin n} (hv0 : v 0 = 0) :
    (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 1).infected =
      Finset.univ := by
  have ha_pos : 0 < (a : ℝ) := hτ0.trans haτ
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hmid0_act :
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action =
        Function.update (fun _ ↦ a) 0 1 := by
    rw [action_dvspMidAt, dvsp_zero, hv0,
      bestResponse_of_mem_infected (by simp [infected_initialState])]
    rfl
  refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0
    exact infected_subset_infected_succ _ _ _ _ _ (by simp [infected_initialState])
  · rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter]
    right
    refine ⟨Finset.mem_univ j, ?_⟩
    have hact_j :
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action j : ℝ) =
          (a : ℝ) := by
      rw [hmid0_act, Function.update_of_ne hj0]
    have hden_eq :
        ∑ k ∈ Finset.univ.erase j,
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action k :
              ℝ) =
          ((n : ℝ) - 2) * (a : ℝ) + 1 := by
      have h0_mem : (0 : Fin n) ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hj0, Finset.mem_univ _⟩
      have hrest :
          ∑ k ∈ (Finset.univ.erase j).erase 0,
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action k :
              ℝ) = ((n : ℝ) - 2) * (a : ℝ) := by
        have hka : ∀ k ∈ (Finset.univ.erase j).erase 0,
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action k :
              ℝ) = (a : ℝ) := by
          intro k hk
          rw [hmid0_act, Function.update_of_ne (Finset.mem_erase.mp hk).1]
        have hcard : #((Finset.univ.erase j).erase 0) = n - 2 := by
          rw [Finset.card_erase_of_mem h0_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
          omega
        rw [Finset.sum_congr rfl hka, Finset.sum_const, nsmul_eq_mul, hcard,
          Nat.cast_sub hn, Nat.cast_ofNat]
      rw [← Finset.add_sum_erase _ _ h0_mem, hrest, hmid0_act, Function.update_self,
        Set.Icc.coe_one]
      ring
    have hden_pos : 0 < ((n : ℝ) - 2) * (a : ℝ) + 1 := by
      have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    have hden_le : ((n : ℝ) - 2) * (a : ℝ) + 1 ≤ (n : ℝ) - 1 := by
      have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith [a.2.2]
    have hrj : viralExposure (completeGraph n)
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0) j =
        1 / (((n : ℝ) - 2) * (a : ℝ) + 1) := by
      rw [viralExposure_completeGraph, infected_dvspMidAt, dvsp_zero, infected_initialState,
        Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hj0), Finset.sum_singleton,
        hden_eq, hmid0_act, Function.update_self, Set.Icc.coe_one]
    rw [hact_j, hrj, constImmunity_apply, mul_one_div]
    exact hlt.trans_le (div_le_div_of_nonneg_left ha_pos.le hden_pos hden_le)

private lemma state_eq_before_zero_of_eq_div {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ0 : 0 < τ) {a : unitInterval} (haτ : τ < (a : ℝ))
    (heq : τ = (a : ℝ) / ((n : ℝ) - 1)) (v : ℕ → Fin n) :
    ∀ t ≤ firstMoveTime v 0,
      dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v t = initialState n a := by
  have ha_pos : 0 < (a : ℝ) := hτ0.trans haτ
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hprod_eq : ((n : ℝ) - 1) * τ = (a : ℝ) := by
    rw [heq]; field_simp [hn1_pos.ne']
  intro t ht
  induction t with
  | zero => rfl
  | succ s ih =>
    have hs_lt : s < firstMoveTime v 0 := Nat.lt_of_succ_le ht
    have hSs := ih hs_lt.le
    have hvs : v s ≠ 0 := ne_of_lt_firstMoveTime hs_lt
    have hr_s : viralExposure (completeGraph n) (initialState n a) (v s) = 1 / ((n : ℝ) - 1) := by
      rw [viralExposure_completeGraph, infected_initialState,
        Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hvs), Finset.sum_singleton]
      have hden : ∑ j ∈ Finset.univ.erase (v s), ((initialState n a).action j : ℝ) =
          ((n : ℝ) - 1) * (a : ℝ) := by
        simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
      rw [action_initialState, hden, div_mul_eq_div_div, div_right_comm, div_self ha_pos.ne']
    have hbr_s : bestResponse (completeGraph n) (constImmunity n τ) (initialState n a) (v s) =
        a := by
      ext
      rw [coe_bestResponse_of_notMem_of_pos (by simp [hvs]) (by rw [hr_s]; positivity) hτ0.le,
        hr_s, constImmunity_apply, div_div_eq_mul_div, div_one, mul_comm, hprod_eq,
        min_eq_right a.2.2]
    have hmid_eq : dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v s =
        initialState n a := by
      refine EpidemicState.ext (by simp [hSs, infected_initialState]) ?_
      rw [action_dvspMidAt, hSs, hbr_s]
      funext j
      by_cases hj : j = v s
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    refine EpidemicState.ext ?_ (by rw [action_dvsp_succ_eq_dvspMidAt, hmid_eq])
    refine Finset.Subset.antisymm (fun j hj ↦ ?_)
      ((congrArg EpidemicState.infected hSs) ▸
        infected_subset_infected_succ (completeGraph n) (constImmunity n τ)
          (initialState n a) v s)
    rw [infected_dvsp_succ, hmid_eq, hSs, infected_initialState, Finset.mem_union,
      Finset.mem_filter] at hj
    refine hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj0 ↦ ?_
    have hj_ne0 : j ≠ 0 := Finset.notMem_singleton.mp hj0
    have hrj : viralExposure (completeGraph n) (initialState n a) j = 1 / ((n : ℝ) - 1) := by
      rw [viralExposure_completeGraph, infected_initialState,
        Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hj_ne0), Finset.sum_singleton]
      have hden : ∑ k ∈ Finset.univ.erase j, ((initialState n a).action k : ℝ) =
          ((n : ℝ) - 1) * (a : ℝ) := by
        simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
      rw [action_initialState, hden, div_mul_eq_div_div, div_right_comm, div_self ha_pos.ne']
    rw [action_initialState, hrj, constImmunity_apply, mul_one_div, ← heq] at hlt
    exact lt_irrefl τ hlt

/-- Deterministic classification of `dvspLimInfected` when `0 < τ < a < 1` and
`τ ≤ a / (n - 1)` (`2 ≤ n`). -/
theorem dvspLimInfected_lowImmunity {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ} (hτ0 : 0 < τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) (hle : τ ≤ (a : ℝ) / ((n : ℝ) - 1))
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) :
    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v =
      if τ = (a : ℝ) / ((n : ℝ) - 1) then Finset.univ
      else if v 0 = 0 then Finset.univ
      else if n = 2 ∨ v 1 = v 0 then Finset.univ.erase (v 0)
      else Finset.univ := by
  have ha_pos : 0 < (a : ℝ) := hτ0.trans haτ
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  split_ifs with heq hv0 hsub
  · have hn3 : 3 ≤ n := by
      by_contra hlt
      have hn2 : n = 2 := by omega
      rw [hn2] at heq
      norm_num at heq
      exact haτ.ne heq
    let k₁ := firstMoveTime v 0
    have hSk₁ := state_eq_before_zero_of_eq_div hn hτ0 haτ heq v k₁ le_rfl
    have hvk₁ : v k₁ = 0 := firstMoveTime_spec hv 0
    have hmid_act :
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action =
          Function.update (fun _ ↦ a) 0 1 := by
      rw [action_dvspMidAt, hSk₁, hvk₁,
        bestResponse_of_mem_infected (by simp [infected_initialState])]
      rfl
    have hI_succ :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)).infected =
          Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0
        exact infected_subset_infected_succ _ _ _ _ _ (by simp [hSk₁, infected_initialState])
      · rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter]
        right
        refine ⟨Finset.mem_univ j, ?_⟩
        have hact_j :
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j :
              ℝ) = (a : ℝ) := by
          rw [hmid_act, Function.update_of_ne hj0]
        have hden_eq :
            ∑ k ∈ Finset.univ.erase j,
                ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action
                  k : ℝ) = ((n : ℝ) - 2) * (a : ℝ) + 1 := by
          have h0_mem : (0 : Fin n) ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨Ne.symm hj0, Finset.mem_univ _⟩
          have hrest :
              ∑ k ∈ (Finset.univ.erase j).erase 0,
                ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action
                  k : ℝ) = ((n : ℝ) - 2) * (a : ℝ) := by
            have hka : ∀ k ∈ (Finset.univ.erase j).erase 0,
                ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action
                  k : ℝ) = (a : ℝ) := by
              intro k hk
              rw [hmid_act, Function.update_of_ne (Finset.mem_erase.mp hk).1]
            have hcard : #((Finset.univ.erase j).erase 0) = n - 2 := by
              rw [Finset.card_erase_of_mem h0_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin]
              omega
            rw [Finset.sum_congr rfl hka, Finset.sum_const, nsmul_eq_mul, hcard,
              Nat.cast_sub hn, Nat.cast_ofNat]
          rw [← Finset.add_sum_erase _ _ h0_mem, hrest, hmid_act, Function.update_self,
            Set.Icc.coe_one]
          ring
        have hden_pos : 0 < ((n : ℝ) - 2) * (a : ℝ) + 1 := by
          have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          nlinarith
        have hden_lt : ((n : ℝ) - 2) * (a : ℝ) + 1 < (n : ℝ) - 1 := by
          have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
            have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
            linarith
          nlinarith [a.2.2]
        have hrj : viralExposure (completeGraph n)
            (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁) j =
            1 / (((n : ℝ) - 2) * (a : ℝ) + 1) := by
          rw [viralExposure_completeGraph, infected_dvspMidAt, hSk₁, infected_initialState,
            Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hj0), Finset.sum_singleton,
            hden_eq, hmid_act, Function.update_self, Set.Icc.coe_one]
        rw [hact_j, hrj, constImmunity_apply, mul_one_div, heq]
        exact div_lt_div_of_pos_left ha_pos hden_pos hden_lt
    exact Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_dvspLimInfected_iff.mpr ⟨k₁ + 1, hI_succ ▸ Finset.mem_univ j⟩
  · have hlt : τ < (a : ℝ) / ((n : ℝ) - 1) := lt_of_le_of_ne hle heq
    have hI1 := infected_univ_of_zero_move_lowImmunity hn hτ0 haτ ha1 hlt hv0
    exact Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_dvspLimInfected_iff.mpr ⟨1, hI1 ▸ Finset.mem_univ j⟩
  · have hlt : τ < (a : ℝ) / ((n : ℝ) - 1) := lt_of_le_of_ne hle heq
    have hprod_lt_a : ((n : ℝ) - 1) * τ < (a : ℝ) := by
      linarith [(lt_div_iff₀' hn1_pos).mp hlt]
    have hprod_lt1 : ((n : ℝ) - 1) * τ < 1 := hprod_lt_a.trans ha_lt1
    set i := v 0 with hi_def
    have hr0 : viralExposure (completeGraph n) (initialState n a) i = 1 / ((n : ℝ) - 1) := by
      rw [viralExposure_completeGraph, infected_initialState,
        Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hv0), Finset.sum_singleton]
      have hden : ∑ j ∈ Finset.univ.erase i, ((initialState n a).action j : ℝ) =
          ((n : ℝ) - 1) * (a : ℝ) := by
        simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
      rw [action_initialState, hden, div_mul_eq_div_div, div_right_comm, div_self ha_pos.ne']
    have hmid0_i :
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action i : ℝ) =
          ((n : ℝ) - 1) * τ := by
      rw [action_dvspMidAt, dvsp_zero, ← hi_def, Function.update_self,
        coe_bestResponse_of_notMem_of_pos (by simp [hv0]) (by rw [hr0]; positivity) hτ0.le, hr0,
        constImmunity_apply, div_div_eq_mul_div, div_one, mul_comm, min_eq_right hprod_lt1.le]
    have hmid0_ne : ∀ j ≠ i,
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action j = a := by
      intro j hj
      rw [action_dvspMidAt, dvsp_zero, ← hi_def, Function.update_of_ne hj]; rfl
    have hI1 :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 1).infected =
          Finset.univ.erase i := by
      ext j
      rw [infected_dvsp_succ, dvsp_zero, infected_initialState, Finset.mem_union,
        Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun hj ↦ hj.elim (fun h0 ↦ ?_) fun ⟨_, hlt_j⟩ ↦ ?_, fun ⟨hji, _⟩ ↦ ?_⟩
      · rw [Finset.mem_singleton.mp h0]; exact ⟨Ne.symm hv0, Finset.mem_univ _⟩
      · refine ⟨fun hji ↦ ?_, Finset.mem_univ _⟩
        subst hji
        have hnot := notMem_infected_succ_of_move
          (show i ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 0).infected by
            simp [dvsp_zero, infected_initialState, hv0])
          hi_def.symm (fun _ _ ↦ completeGraph_nonneg _ _) hτ0.le
        rw [infected_dvsp_succ, dvsp_zero, infected_initialState, Finset.mem_union,
          Finset.mem_filter] at hnot
        exact hnot (Or.inr ⟨Finset.mem_univ _, hlt_j⟩)
      · by_cases hj0 : j = 0
        · subst hj0; exact Or.inl (Finset.mem_singleton_self 0)
        · right
          refine ⟨Finset.mem_univ j, ?_⟩
          have hi_in : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
          have hc_er : #((Finset.univ.erase j).erase i) = n - 2 := by
            rw [Finset.card_erase_of_mem hi_in, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin]
            omega
          have hden :
              ∑ k ∈ Finset.univ.erase j,
                  ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action
                    k : ℝ) = ((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ := by
            have hrest :
                ∑ k ∈ (Finset.univ.erase j).erase i,
                  ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action
                    k : ℝ) = ((n : ℝ) - 2) * (a : ℝ) := by
              have h1 : ∀ k ∈ (Finset.univ.erase j).erase i,
                  ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action
                    k : ℝ) = (a : ℝ) := fun k hk ↦ by
                rw [hmid0_ne k (Finset.mem_erase.mp hk).1]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hc_er,
                Nat.cast_sub hn, Nat.cast_ofNat]
            rw [← Finset.add_sum_erase _ _ hi_in, hmid0_i, hrest]
            ring
          have hden_pos : 0 < ((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ := by
            have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn
              linarith
            nlinarith [mul_pos hn1_pos hτ0]
          have hden_lt : ((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ < ((n : ℝ) - 1) * (a : ℝ) := by
            linarith
          have hrj : viralExposure (completeGraph n)
              (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0) j =
              (a : ℝ) / (((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ) := by
            rw [viralExposure_completeGraph, infected_dvspMidAt, dvsp_zero, infected_initialState,
              Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hj0), Finset.sum_singleton,
              hmid0_ne 0 (Ne.symm hv0), hden]
          rw [hmid0_ne j hji, hrj, constImmunity_apply]
          have hrisk_gt : (a : ℝ) / ((n : ℝ) - 1) <
              (a : ℝ) * ((a : ℝ) / (((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ)) := by
            have h1 : (a : ℝ) / ((n : ℝ) - 1) =
                (a : ℝ) * ((a : ℝ) / (((n : ℝ) - 1) * (a : ℝ))) := by
              field_simp [hn1_pos.ne', ha_pos.ne']
            rw [h1]
            exact mul_lt_mul_of_pos_left
              (div_lt_div_of_pos_left ha_pos hden_pos hden_lt) ha_pos
          exact hlt.trans hrisk_gt
    rcases hsub with hn2 | hv1
    · have ha1_i : ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 1).action
          i : ℝ) = τ := by
        rw [action_dvsp_succ_eq_dvspMidAt, hmid0_i, hn2]
        norm_num
      have hpos1 : ∀ k ≠ i, 0 < ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
          1).action k : ℝ) := by
        intro k hk
        rw [action_dvsp_succ_eq_dvspMidAt, hmid0_ne k hk]
        exact ha_pos
      exact (dvspLimInfected_eq_erase_of_action_tau_and_pos hn hτ0 (haτ.le.trans a.2.2)
        hI1 ha1_i hpos1).2
    · have hri1 : viralExposure (completeGraph n)
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 1) i = 1 := by
        rw [viralExposure_completeGraph, hI1, Finset.erase_eq_of_notMem (Finset.notMem_erase i _)]
        have hden : ∑ j ∈ Finset.univ.erase i,
            ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 1).action j : ℝ) =
            ((n : ℝ) - 1) * (a : ℝ) := by
          have hc : ∀ j ∈ Finset.univ.erase i,
              ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 1).action j :
                ℝ) = (a : ℝ) := fun j hj ↦ by
            rw [action_dvsp_succ_eq_dvspMidAt, hmid0_ne j (Finset.mem_erase.mp hj).1]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hden, div_self (mul_pos hn1_pos ha_pos).ne']
      have hI2 :
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 2).infected =
            Finset.univ.erase i := by
        refine Finset.Subset.antisymm (fun j hj ↦ ?_)
          (by rw [← hI1]; exact infected_subset_infected_succ _ _ _ _ _)
        by_cases hji : j = i
        · subst hji
          exact absurd hj (notMem_infected_succ_of_move (t := 1)
            (by rw [hI1]; exact Finset.notMem_erase i _) hv1
            (fun _ _ ↦ completeGraph_nonneg _ _) hτ0.le)
        · exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
      have ha2_i : ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 2).action
          i : ℝ) = τ := by
        rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hv1, Function.update_self,
          coe_bestResponse_of_notMem_of_pos (by rw [hI1]; exact Finset.notMem_erase i _)
            (by rw [hri1]; exact zero_lt_one) hτ0.le,
          hri1, constImmunity_apply, div_one, min_eq_right (haτ.le.trans a.2.2)]
      have hpos2 : ∀ k ≠ i, 0 < ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
          2).action k : ℝ) := by
        intro k hk
        rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hv1, Function.update_of_ne hk,
          action_dvsp_succ_eq_dvspMidAt, hmid0_ne k hk]
        exact ha_pos
      exact (dvspLimInfected_eq_erase_of_action_tau_and_pos hn hτ0 (haτ.le.trans a.2.2)
        hI2 ha2_i hpos2).2
  · push Not at hsub
    obtain ⟨hn2, hv1⟩ := hsub
    have hn3 : 3 ≤ n := by omega
    have hlt : τ < (a : ℝ) / ((n : ℝ) - 1) := lt_of_le_of_ne hle heq
    have hprod_lt_a : ((n : ℝ) - 1) * τ < (a : ℝ) := by
      linarith [(lt_div_iff₀' hn1_pos).mp hlt]
    have hprod_lt1 : ((n : ℝ) - 1) * τ < 1 := hprod_lt_a.trans ha_lt1
    set i := v 0 with hi_def
    have hr0 : viralExposure (completeGraph n) (initialState n a) i = 1 / ((n : ℝ) - 1) := by
      rw [viralExposure_completeGraph, infected_initialState,
        Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hv0), Finset.sum_singleton]
      have hden : ∑ j ∈ Finset.univ.erase i, ((initialState n a).action j : ℝ) =
          ((n : ℝ) - 1) * (a : ℝ) := by
        simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
      rw [action_initialState, hden, div_mul_eq_div_div, div_right_comm, div_self ha_pos.ne']
    have hmid0_i :
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action i : ℝ) =
          ((n : ℝ) - 1) * τ := by
      rw [action_dvspMidAt, dvsp_zero, ← hi_def, Function.update_self,
        coe_bestResponse_of_notMem_of_pos (by simp [hv0]) (by rw [hr0]; positivity) hτ0.le, hr0,
        constImmunity_apply, div_div_eq_mul_div, div_one, mul_comm, min_eq_right hprod_lt1.le]
    have hmid0_ne : ∀ j ≠ i,
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action j = a := by
      intro j hj
      rw [action_dvspMidAt, dvsp_zero, ← hi_def, Function.update_of_ne hj]; rfl
    have hI1 :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 1).infected =
          Finset.univ.erase i := by
      ext j
      rw [infected_dvsp_succ, dvsp_zero, infected_initialState, Finset.mem_union,
        Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun hj ↦ hj.elim (fun h0 ↦ ?_) fun ⟨_, hlt_j⟩ ↦ ?_, fun ⟨hji, _⟩ ↦ ?_⟩
      · rw [Finset.mem_singleton.mp h0]; exact ⟨Ne.symm hv0, Finset.mem_univ _⟩
      · refine ⟨fun hji ↦ ?_, Finset.mem_univ _⟩
        subst hji
        have hnot := notMem_infected_succ_of_move
          (show i ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 0).infected by
            simp [dvsp_zero, infected_initialState, hv0])
          hi_def.symm (fun _ _ ↦ completeGraph_nonneg _ _) hτ0.le
        rw [infected_dvsp_succ, dvsp_zero, infected_initialState, Finset.mem_union,
          Finset.mem_filter] at hnot
        exact hnot (Or.inr ⟨Finset.mem_univ _, hlt_j⟩)
      · by_cases hj0 : j = 0
        · subst hj0; exact Or.inl (Finset.mem_singleton_self 0)
        · right
          refine ⟨Finset.mem_univ j, ?_⟩
          have hi_in : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
          have hc_er : #((Finset.univ.erase j).erase i) = n - 2 := by
            rw [Finset.card_erase_of_mem hi_in, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin]
            omega
          have hden :
              ∑ k ∈ Finset.univ.erase j,
                  ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action
                    k : ℝ) = ((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ := by
            have hrest :
                ∑ k ∈ (Finset.univ.erase j).erase i,
                  ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action
                    k : ℝ) = ((n : ℝ) - 2) * (a : ℝ) := by
              have h1 : ∀ k ∈ (Finset.univ.erase j).erase i,
                  ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action
                    k : ℝ) = (a : ℝ) := fun k hk ↦ by
                rw [hmid0_ne k (Finset.mem_erase.mp hk).1]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hc_er,
                Nat.cast_sub hn, Nat.cast_ofNat]
            rw [← Finset.add_sum_erase _ _ hi_in, hmid0_i, hrest]
            ring
          have hden_pos : 0 < ((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ := by
            have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn
              linarith
            nlinarith [mul_pos hn1_pos hτ0]
          have hden_lt : ((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ < ((n : ℝ) - 1) * (a : ℝ) := by
            linarith
          have hrj : viralExposure (completeGraph n)
              (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0) j =
              (a : ℝ) / (((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ) := by
            rw [viralExposure_completeGraph, infected_dvspMidAt, dvsp_zero, infected_initialState,
              Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hj0), Finset.sum_singleton,
              hmid0_ne 0 (Ne.symm hv0), hden]
          rw [hmid0_ne j hji, hrj, constImmunity_apply]
          have hrisk_gt : (a : ℝ) / ((n : ℝ) - 1) <
              (a : ℝ) * ((a : ℝ) / (((n : ℝ) - 2) * (a : ℝ) + ((n : ℝ) - 1) * τ)) := by
            have h1 : (a : ℝ) / ((n : ℝ) - 1) =
                (a : ℝ) * ((a : ℝ) / (((n : ℝ) - 1) * (a : ℝ))) := by
              field_simp [hn1_pos.ne', ha_pos.ne']
            rw [h1]
            exact mul_lt_mul_of_pos_left
              (div_lt_div_of_pos_left ha_pos hden_pos hden_lt) ha_pos
          exact hlt.trans hrisk_gt
    have hmid1_i :
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 1).action i : ℝ) =
          ((n : ℝ) - 1) * τ := by
      rw [(action_dvsp_eq_of_ne hv1).1, action_dvsp_succ_eq_dvspMidAt, hmid0_i]
    have hmid1_pos : ∀ k ≠ i,
        0 < ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 1).action k :
          ℝ) := by
      intro k hk
      rw [action_dvspMidAt]
      by_cases hvp : v 1 = k
      · rw [hvp, Function.update_self, bestResponse_of_mem_infected
          (by rw [hI1]; exact Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩), Set.Icc.coe_one]
        exact zero_lt_one
      · rw [Function.update_of_ne (Ne.symm hvp), action_dvsp_succ_eq_dvspMidAt, hmid0_ne k hk]
        exact ha_pos
    have hri1 : viralExposure (completeGraph n)
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 1) i = 1 := by
      rw [viralExposure_completeGraph, infected_dvspMidAt, hI1,
        Finset.erase_eq_of_notMem (Finset.notMem_erase i _)]
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega : 0 < #(Finset.univ.erase i))
      have hden_pos : 0 < ∑ k ∈ Finset.univ.erase i,
          ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 1).action k :
            ℝ) :=
        Finset.sum_pos' (fun k _ ↦
          ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 1).action k).2.1)
          ⟨k₀, hk₀, hmid1_pos k₀ (Finset.mem_erase.mp hk₀).1⟩
      exact div_self hden_pos.ne'
    have hi_in2 :
        i ∈ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 2).infected := by
      rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter]
      right
      refine ⟨Finset.mem_univ i, ?_⟩
      rw [hmid1_i, hri1, mul_one, constImmunity_apply]
      have hn1_gt1 : (1 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      nlinarith
    have hI2 :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 2).infected =
          Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
      by_cases hji : j = i
      · exact hji ▸ hi_in2
      · exact infected_subset_infected_succ _ _ _ _ _
          (hI1 ▸ Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
    exact Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_dvspLimInfected_iff.mpr ⟨2, hI2 ▸ Finset.mem_univ j⟩

/-- Repaired Theorem `\label{theo_4}` for all `2 ≤ n` (`0 < τ < a < 1`, `τ ≤ a / (n - 1)`). -/
theorem prob_limInfected_lowImmunity_repaired {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ0 : 0 < τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    (hle : τ ≤ (a : ℝ) / ((n : ℝ) - 1)) (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
      if τ = (a : ℝ) / ((n : ℝ) - 1) then (if J = Finset.univ then 1 else 0)
      else if (0 : Fin n) ∈ J ∧ #J = n - 1 then
        (if n = 2 then 1 / 2 else 1 / (n : ℝ) ^ 2)
      else if J = Finset.univ then
        (if n = 2 then 1 / 2 else 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2)
      else 0 := by
  by_cases heq : τ = (a : ℝ) / ((n : ℝ) - 1)
  · rw [ite_eq_left heq]
    have hdet : ∀ v : infiniteSchedules n,
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
          Finset.univ := fun v ↦ by
      rw [dvspLimInfected_lowImmunity hn hτ0 haτ ha1 hle v.2, ite_eq_left heq]
    split_ifs with hJU
    · subst hJU
      have huniv :
          {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                Finset.univ} = Set.univ := Set.eq_univ_iff_forall.mpr hdet
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    · have hemp :
          {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
            ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv; exact hJU (hv.symm.trans (hdet v))
      rw [hemp, measureReal_empty]
  · rw [ite_eq_right heq]
    by_cases hn2 : n = 2
    · subst hn2
      simp only [↓reduceIte]
      have hdet : ∀ v : ℕ → Fin 2, v ∈ infiniteSchedules 2 →
          dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v =
            if v 0 = 0 then Finset.univ else {0} := by
        intro v hv
        rw [dvspLimInfected_lowImmunity (by omega) hτ0 haτ ha1 hle hv, ite_eq_right heq]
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
                dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
                  {0}} =
              Subtype.val ⁻¹' {v : ℕ → Fin 2 | v 0 = 1} := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdet v.1 v.2]
          rcases (by omega : v.1 0 = 0 ∨ v.1 0 = 1) with h0 | h0 <;> simp [h0, hU0]
        have hm : MeasurableSet {v : ℕ → Fin 2 | v 0 = 1} := by
          change MeasurableSet ((fun v : ℕ → Fin 2 ↦ v 0) ⁻¹' ({1} : Set (Fin 2)))
          exact (measurable_pi_apply 0) (measurableSet_singleton 1)
        rw [hev, infiniteSchedulesMeasure_real_preimage hm, agentSeqMeasure_real_apply_zero_eq]
        norm_num
      · subst hU
        have hev :
            {v : infiniteSchedules 2 |
                dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
                  Finset.univ} =
              Subtype.val ⁻¹' {v : ℕ → Fin 2 | v 0 = 0} := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdet v.1 v.2]
          rcases (by omega : v.1 0 = 0 ∨ v.1 0 = 1) with h0 | h0 <;> simp [h0, hU0.symm]
        have hm : MeasurableSet {v : ℕ → Fin 2 | v 0 = 0} := by
          change MeasurableSet ((fun v : ℕ → Fin 2 ↦ v 0) ⁻¹' ({0} : Set (Fin 2)))
          exact (measurable_pi_apply 0) (measurableSet_singleton 0)
        rw [hev, infiniteSchedulesMeasure_real_preimage hm, agentSeqMeasure_real_apply_zero_eq]
        norm_num
      · have hemp :
            {v : infiniteSchedules 2 |
                dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
                  J} = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hdet v.1 v.2]
          split_ifs
          · exact fun h ↦ hU h.symm
          · intro h0; subst h0; exact hsub ⟨Finset.mem_singleton_self 0, by norm_num⟩
        rw [hemp, measureReal_empty]
    · simp only [hn2, ↓reduceIte]
      have hn3 : 3 ≤ n := by omega
      have hcard_er : ∀ i : Fin n, #(Finset.univ.erase i) = n - 1 := fun i ↦ by
        simp [Finset.card_erase_of_mem]
      have hdet : ∀ v : ℕ → Fin n, v ∈ infiniteSchedules n →
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v =
            if v 0 ≠ 0 ∧ v 1 = v 0 then Finset.univ.erase (v 0) else Finset.univ := by
        intro v hv
        rw [dvspLimInfected_lowImmunity hn hτ0 haτ ha1 hle hv, ite_eq_right heq]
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
          intro rfl; exact (Finset.mem_erase.mp (hJi ▸ h0J)).1 rfl
        have hev :
            {v : infiniteSchedules n |
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                  J} =
              Subtype.val ⁻¹' {v : ℕ → Fin n | v 0 = i ∧ v 1 = i} := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdet v.1 v.2]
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
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                  Finset.univ})ᶜ =
              ⋃ i ∈ Finset.univ.erase (0 : Fin n), E i := by
          ext v; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
            Finset.mem_erase, Finset.mem_univ, and_true, E, hdet v.1 v.2]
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
                    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                      Finset.univ})ᶜ =
              ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
          rw [hcompl, measureReal_biUnion_finset hdisj fun i _ ↦ hmeasE i,
            Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hmeas_U : MeasurableSet
            {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                Finset.univ} :=
          (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
        have hadd := measureReal_add_measureReal_compl (μ := infiniteSchedulesMeasure n) hmeas_U
        rw [hcompl_val, show (infiniteSchedulesMeasure n).real Set.univ = 1 from by
          rw [measureReal_def, measure_univ, ENNReal.toReal_one]] at hadd
        linarith
      · have hemp :
            {v : infiniteSchedules n |
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                  J} = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hdet v.1 v.2]
          split_ifs with hcond
          · intro hJ; subst hJ
            exact hsub ⟨Finset.mem_erase.mpr ⟨hcond.1.symm, Finset.mem_univ _⟩, hcard_er (v.1 0)⟩
          · exact fun hJ ↦ hU hJ.symm
        rw [hemp, measureReal_empty]

/-- Limiting distribution of the infected set for `0 < τ < a < 1`, `τ ≤ a / (n - 1)`, and
`3 ≤ n`. -/
theorem prob_limInfected_lowImmunity {n : ℕ} [NeZero n] (hn : 3 ≤ n) {τ : ℝ} (hτ0 : 0 < τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) (hle : τ ≤ (a : ℝ) / ((n : ℝ) - 1))
    (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
      if τ = (a : ℝ) / ((n : ℝ) - 1) then (if J = Finset.univ then 1 else 0)
      else if (0 : Fin n) ∈ J ∧ #J = n - 1 then 1 / (n : ℝ) ^ 2
      else if J = Finset.univ then 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2
      else 0 := by
  rw [prob_limInfected_lowImmunity_repaired (by omega) hτ0 haτ ha1 hle J]
  have hne2 : n ≠ 2 := by omega
  simp [hne2]

/-- Explicit `n = 2, a = 3 / 4, τ = 1 / 2` counterexample showing `\label{theo_4}` fails at
`n = 2`. -/
theorem counterexample_theo_4_n2 :
    let τ : ℝ := 1 / 2
    let a : unitInterval := ⟨3 / 4, by norm_num⟩
    τ < (a : ℝ) ∧ a ≠ 1 ∧ τ < (a : ℝ) / ((2 : ℝ) - 1) ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
              ({0} : Finset (Fin 2))} = 1 / 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
              ({0} : Finset (Fin 2))} ≠ 1 / (2 : ℝ) ^ 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
              Finset.univ} = 1 / 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
              Finset.univ} ≠ 1 - ((2 : ℝ) - 1) / (2 : ℝ) ^ 2 := by
  intro τ a
  have hτa : τ < (a : ℝ) := by norm_num [τ, a]
  have ha1 : a ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [a] at this
  have hlt : τ < (a : ℝ) / ((2 : ℝ) - 1) := by norm_num [τ, a]
  have h0 := prob_limInfected_lowImmunity_repaired (n := 2) (by decide) (by norm_num [τ]) hτa ha1
    hlt.le ({0} : Finset (Fin 2))
  have hU := prob_limInfected_lowImmunity_repaired (n := 2) (by decide) (by norm_num [τ]) hτa ha1
    hlt.le (Finset.univ : Finset (Fin 2))
  have hne : τ ≠ (a : ℝ) / (((2 : ℕ) : ℝ) - 1) := by norm_num [τ, a]
  have h0_val :
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
              ({0} : Finset (Fin 2))} = 1 / 2 := by
    rw [h0, ite_eq_right hne]
    norm_num
  have hU_val :
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimInfected (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 =
              Finset.univ} = 1 / 2 := by
    rw [hU, ite_eq_right hne]
    norm_num
  refine ⟨hτa, ha1, hlt, h0_val, ?_, hU_val, ?_⟩ <;> [rw [h0_val]; rw [hU_val]] <;> norm_num

/-- Repaired Theorem `\label{thm_ac_5}` for all `2 ≤ n` (`0 < τ < a < 1`, `τ ≤ a / (n - 1)`). -/
theorem prob_limAction_lowImmunity_repaired {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ0 : 0 < τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    (hle : τ ≤ (a : ℝ) / ((n : ℝ) - 1)) :
    if τ = (a : ℝ) / ((n : ℝ) - 1) then
      ∀ x : Fin n → unitInterval,
        (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
          if x = 1 then 1 else 0
    else
      ((infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
          if n = 2 then 1 / 2 else 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2) ∧
        (∀ x ∈ actionProfileClass n τ (n - 1),
          (infiniteSchedulesMeasure n).real
              {v : infiniteSchedules n |
                dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            if n = 2 then 1 / 2 else 1 / (n : ℝ) ^ 2) ∧
        (∀ x : Fin n → unitInterval, x ≠ 1 → x ∉ actionProfileClass n τ (n - 1) →
          (infiniteSchedulesMeasure n).real
              {v : infiniteSchedules n |
                dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            0) := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  by_cases heq : τ = (a : ℝ) / ((n : ℝ) - 1)
  · rw [ite_eq_left heq]
    have hact1 : ∀ v : infiniteSchedules n,
        dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1 := by
      intro v
      have huniv :
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
            Finset.univ := by
        rw [dvspLimInfected_lowImmunity hn hτ0 haτ ha1 hle v.2, ite_eq_left heq]
      funext i
      exact dvspLimAction_eq_one_of_mem_limInfected v.2 (by rw [huniv]; exact Finset.mem_univ i)
    intro x
    split_ifs with hx1
    · subst hx1
      have huniv :
          {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
            Set.univ := Set.eq_univ_iff_forall.mpr hact1
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    · have hemp :
          {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv; exact hx1 (hv.symm.trans (hact1 v))
      rw [hemp, measureReal_empty]
  · rw [ite_eq_right heq]
    have hlt : τ < (a : ℝ) / ((n : ℝ) - 1) := lt_of_le_of_ne hle heq
    have hprod_lt_a : ((n : ℝ) - 1) * τ < (a : ℝ) := by
      linarith [(lt_div_iff₀' hn1_pos).mp hlt]
    have hprod_lt1 : ((n : ℝ) - 1) * τ < 1 := hprod_lt_a.trans ha_lt1
    have hnm1_gt : ((n : ℝ) - 1) * τ < ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h1_le_nm1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact hprod_lt1.trans_le h1_le_nm1
    have hU :
        (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                Finset.univ} =
          if n = 2 then 1 / 2 else 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
      rw [prob_limInfected_lowImmunity_repaired hn hτ0 haτ ha1 hle Finset.univ, ite_eq_right heq]
      have hne_sub : ¬ ((0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) ∧
          #(Finset.univ : Finset (Fin n)) = n - 1) := by simp; omega
      rw [ite_eq_right (fun h ↦ absurd h hne_sub), ite_eq_left rfl]
    have hcard_n1 :
        (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                n - 1} =
          if n = 2 then 1 / 2 else ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
      have hmeas_c : MeasurableSet
          {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
              n - 1} := by
        let S := (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ #J = n - 1)
        have hu :
            {v : infiniteSchedules n |
                #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                  n - 1} =
              ⋃ J ∈ S,
                {v : infiniteSchedules n |
                  dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                    J} := by
          ext v; simp [S]
        rw [hu]
        exact MeasurableSet.biUnion (Finset.countable_toSet S) fun J _ ↦
          (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
      have hpart :
          ({v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                Finset.univ})ᶜ =
            {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                n - 1} := by
        ext v
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
          dvspLimInfected_lowImmunity hn hτ0 haτ ha1 hle v.2, ite_eq_right heq]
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
            dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
              Finset.univ} :=
        (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
      have hadd := measureReal_add_measureReal_compl (μ := infiniteSchedulesMeasure n) hmeas_U
      rw [hpart, hU, show (infiniteSchedulesMeasure n).real Set.univ = 1 from by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]] at hadd
      split_ifs at hadd ⊢ <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · have hev :
          {v : infiniteSchedules n |
              (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) :
                  ℝ) ≤ ((n : ℝ) - 1) * τ ∨
                #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                  n} =
            {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                Finset.univ} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        have h1_le : 1 ≤ #(dvspLimInfected (completeGraph n) (constImmunity n τ)
            (initialState n a) v.1) :=
          Finset.card_pos.mpr ⟨0, zero_mem_dvspLimInfected_initial (completeGraph n) τ a v.1⟩
        have hnot : ¬ (#(dvspLimInfected (completeGraph n) (constImmunity n τ)
            (initialState n a) v.1) : ℝ) ≤ ((n : ℝ) - 1) * τ := by
          push Not
          exact hprod_lt1.trans_le (by exact_mod_cast h1_le)
        simp only [hnot, false_or]
        exact ⟨fun h ↦ Finset.eq_univ_of_card _ (by simpa using h), fun h ↦ by simp [h]⟩
      rw [infiniteSchedulesMeasure_real_limAction_eq_one hτ0 a, hev, hU]
    · intro x hx
      rw [infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass hτ0 a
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
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hact
        let I := dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1
        have hcard_cases : #I = n - 1 ∨ #I = n := by
          dsimp only [I]
          rw [dvspLimInfected_lowImmunity hn hτ0 haτ ha1 hle v.2, ite_eq_right heq]
          split_ifs
          · right; simp
          · left; simp [Finset.card_erase_of_mem]
          · right; simp
        rcases hcard_cases with hI_n1 | hI_n
        · have h0I : (0 : Fin n) ∈ I := zero_mem_dvspLimInfected_initial (completeGraph n) τ a v.1
          have hmem := dvspLimAction_mem_actionProfileClass_of_lt hτ0 v.2 h0I (hI_n1 ▸ hnm1_gt)
          rw [hI_n1, hact] at hmem
          exact hxA hmem
        · have huniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI_n)
          have h1 : dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
              1 := by
            funext i
            exact dvspLimAction_eq_one_of_mem_limInfected v.2
              (by rw [show dvspLimInfected (completeGraph n) (constImmunity n τ)
                (initialState n a) v.1 = Finset.univ from huniv]; exact Finset.mem_univ i)
          exact hx1 (hact.symm.trans h1)
      rw [hemp, measureReal_empty]

/-- Limiting distribution of the action profile for `0 < τ < a < 1`, `τ ≤ a / (n - 1)`, and
`3 ≤ n`. -/
theorem prob_limAction_lowImmunity {n : ℕ} [NeZero n] (hn : 3 ≤ n) {τ : ℝ} (hτ0 : 0 < τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) (hle : τ ≤ (a : ℝ) / ((n : ℝ) - 1)) :
    if τ = (a : ℝ) / ((n : ℝ) - 1) then
      ∀ x : Fin n → unitInterval,
        (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
          if x = 1 then 1 else 0
    else
      ((infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
          1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2) ∧
        (∀ x ∈ actionProfileClass n τ (n - 1),
          (infiniteSchedulesMeasure n).real
              {v : infiniteSchedules n |
                dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            1 / (n : ℝ) ^ 2) ∧
        (∀ x : Fin n → unitInterval, x ≠ 1 → x ∉ actionProfileClass n τ (n - 1) →
          (infiniteSchedulesMeasure n).real
              {v : infiniteSchedules n |
                dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            0) := by
  have hrep := prob_limAction_lowImmunity_repaired (by omega : 2 ≤ n) hτ0 haτ ha1 hle
  have hne2 : n ≠ 2 := by omega
  by_cases heq : τ = (a : ℝ) / ((n : ℝ) - 1)
  · rw [ite_eq_left heq] at hrep ⊢; exact hrep
  · rw [ite_eq_right heq] at hrep ⊢
    simp only [hne2, ↓reduceIte] at hrep
    exact hrep

/-- Explicit `n = 2, a = 3 / 4, τ = 1 / 2` counterexample showing `\label{thm_ac_5}` fails at
`n = 2`. -/
theorem counterexample_thm_ac_5_n2 :
    let τ : ℝ := 1 / 2
    let a : unitInterval := ⟨3 / 4, by norm_num⟩
    let x₀ : Fin 2 → unitInterval := profileOfInfected τ ({0} : Finset (Fin 2))
    τ < (a : ℝ) ∧ a ≠ 1 ∧ τ < (a : ℝ) / ((2 : ℝ) - 1) ∧
      x₀ ∈ actionProfileClass 2 τ 1 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 = 1} =
        1 / 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 = 1} ≠
        1 - ((2 : ℝ) - 1) / (2 : ℝ) ^ 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 = x₀} =
        1 / 2 ∧
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 = x₀} ≠
        1 / (2 : ℝ) ^ 2 := by
  intro τ a x₀
  have hτa : τ < (a : ℝ) := by norm_num [τ, a]
  have ha1 : a ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [a] at this
  have hlt : τ < (a : ℝ) / ((2 : ℝ) - 1) := by norm_num [τ, a]
  have hx₀ : x₀ ∈ actionProfileClass 2 τ 1 := by
    rw [mem_actionProfileClass_iff_exists_finset (by norm_num [τ]) (by norm_num [τ]) le_rfl]
    exact ⟨{0}, Finset.mem_singleton_self 0, Finset.card_singleton 0, rfl⟩
  have hrep := prob_limAction_lowImmunity_repaired (n := 2) (by decide) (by norm_num [τ])
    hτa ha1 hlt.le
  have hne : τ ≠ (a : ℝ) / (((2 : ℕ) : ℝ) - 1) := by norm_num [τ, a]
  rw [ite_eq_right hne] at hrep
  have h1_val :
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 = 1} =
        1 / 2 := by
    simpa only [↓reduceIte] using hrep.1
  have hx₀_val :
      (infiniteSchedulesMeasure 2).real
          {v : infiniteSchedules 2 |
            dvspLimAction (completeGraph 2) (constImmunity 2 τ) (initialState 2 a) v.1 = x₀} =
        1 / 2 := by
    simpa only [↓reduceIte] using hrep.2.1 x₀ hx₀
  refine ⟨hτa, ha1, hlt, hx₀, h1_val, ?_, hx₀_val, ?_⟩ <;> [rw [h1_val]; rw [hx₀_val]] <;> norm_num

end LowImmunityRegime

end Papers.arxiv_2303_09771
