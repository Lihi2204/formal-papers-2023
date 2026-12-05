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

public import Papers.arxiv_2303_09771.ZeroInitialAction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.3: Subcritical Initial Action (`0 < a ≤ τ`, `a ≠ 1`, `τ ≥ 1 / (n - 1)`)

Formalization of Section 3.3 of `arXiv:2303.09771v1`: thresholds `hatAlpha`
and `hatBeta`, deterministic classification
`dvspLimInfected_initialAction_le_tau`,
Theorem `prob_limInfected_initialAction_le_tau`, Theorem
`prob_limAction_initialAction_le_tau`, and the `a = 0` specialization remark
(`diseasepaper.tex:731-736`).

## Main declarations

- `Papers.arxiv_2303_09771.hatAlpha`, `hatBeta`: Section 3.3 thresholds `\label{halpha}` and
  `\label{hbeta}`.
- `Papers.arxiv_2303_09771.dvspLimInfected_initialAction_le_tau`: deterministic limiting
  infected set for `0 < a ≤ τ`, `a < 1`, `1 / (n - 1) ≤ τ`.
- `Papers.arxiv_2303_09771.prob_limInfected_initialAction_le_tau`: `\label{theo_2}`.
- `Papers.arxiv_2303_09771.prob_limAction_initialAction_le_tau`: `\label{thm_ac_3}`.
- `Papers.arxiv_2303_09771.hatAlpha_zero`, `hatBeta_zero`, `theo_2_at_zero_eq_theo_1`,
  `thm_ac_3_at_zero_eq_thm_ac_1`: Section 3.3 remark (`diseasepaper.tex:731-736`).

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:629-736, 1512-1604, 2263-2341`: `\label{halpha}`, and the `a = 0`
  specialization remark.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section SubcriticalAction

/-- Section 3.3 threshold
$\hat{\alpha} = \max\{1, \lceil (1/\tau - (n - 1)a)/(1 - a) \rceil\}$. -/
noncomputable def hatAlpha (n : ℕ) (τ : ℝ) (a : unitInterval) : ℕ :=
  max 1 ⌈(1 / τ - ((n : ℝ) - 1) * (a : ℝ)) / (1 - (a : ℝ))⌉₊

theorem hatAlpha_def (n : ℕ) (τ : ℝ) (a : unitInterval) :
    hatAlpha n τ a = max 1 ⌈(1 / τ - ((n : ℝ) - 1) * (a : ℝ)) / (1 - (a : ℝ))⌉₊ := rfl

/-- Section 3.3 threshold
$\hat{\beta} = \min\{\lfloor (n - 1)\tau \rfloor + 1, \hat{\alpha} + 1\}$. -/
noncomputable def hatBeta (n : ℕ) (τ : ℝ) (a : unitInterval) : ℕ :=
  min (Nat.floor (((n : ℝ) - 1) * τ) + 1) (hatAlpha n τ a + 1)

theorem hatBeta_def (n : ℕ) (τ : ℝ) (a : unitInterval) :
    hatBeta n τ a = min (Nat.floor (((n : ℝ) - 1) * τ) + 1) (hatAlpha n τ a + 1) := rfl

theorem one_le_hatAlpha (n : ℕ) (τ : ℝ) (a : unitInterval) : 1 ≤ hatAlpha n τ a :=
  le_max_left _ _

theorem hatAlpha_le_sub {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 / ((n : ℝ) - 1) ≤ τ)
    {a : unitInterval} (ha1 : a ≠ 1) : hatAlpha n τ a ≤ n - 1 := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have h1a_pos : 0 < 1 - (a : ℝ) := sub_pos.mpr ha_lt1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have h1τ : 1 / τ ≤ (n : ℝ) - 1 :=
    (div_le_iff₀ hτ_pos).mpr (by linarith [(div_le_iff₀ hn1_pos).mp hτ])
  have hfrac_le : (1 / τ - ((n : ℝ) - 1) * (a : ℝ)) / (1 - (a : ℝ)) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_le_iff₀ h1a_pos]
    nlinarith
  exact max_le (by omega) (Nat.ceil_le.mpr hfrac_le)

private lemma hatAlpha_denom_pos {n : ℕ} (hn : 2 ≤ n) {a : unitInterval}
    (ha0 : 0 < (a : ℝ)) (ha1 : a ≠ 1) (w : ℕ) :
    0 < (w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) w]

private lemma inv_le_tau_of_hatAlpha_le {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {a : unitInterval} (ha0 : 0 < (a : ℝ)) (ha1 : a ≠ 1) {w : ℕ} (hw : hatAlpha n τ a ≤ w) :
    1 / ((w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) ≤ τ := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have h1a_pos : 0 < 1 - (a : ℝ) := sub_pos.mpr ha_lt1
  have hden_pos := hatAlpha_denom_pos hn ha0 ha1 w
  have hceil_le : ⌈(1 / τ - ((n : ℝ) - 1) * (a : ℝ)) / (1 - (a : ℝ))⌉₊ ≤ w :=
    (le_max_right _ _).trans hw
  have hfrac_le : (1 / τ - ((n : ℝ) - 1) * (a : ℝ)) / (1 - (a : ℝ)) ≤ (w : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
  have h1τ_le : 1 / τ ≤ (w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) := by
    linarith [(div_le_iff₀ h1a_pos).mp hfrac_le]
  exact (div_le_iff₀ hden_pos).mpr (by
    have hmul := mul_le_mul_of_nonneg_right h1τ_le hτ.le
    rwa [one_div_mul_cancel hτ.ne', mul_comm] at hmul)

private lemma tau_lt_inv_of_lt_hatAlpha {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {a : unitInterval} (ha0 : 0 < (a : ℝ)) (ha1 : a ≠ 1) {w : ℕ} (hw1 : 1 ≤ w)
    (hw : w < hatAlpha n τ a) :
    τ < 1 / ((w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have h1a_pos : 0 < 1 - (a : ℝ) := sub_pos.mpr ha_lt1
  have hden_pos := hatAlpha_denom_pos hn ha0 ha1 w
  have hgt1 : 1 < hatAlpha n τ a := lt_of_le_of_lt hw1 hw
  have hceil_eq : hatAlpha n τ a = ⌈(1 / τ - ((n : ℝ) - 1) * (a : ℝ)) / (1 - (a : ℝ))⌉₊ := by
    rw [hatAlpha_def, max_eq_right]
    by_contra hlt
    have h1 : hatAlpha n τ a = 1 := by rw [hatAlpha_def]; exact max_eq_left (le_of_not_ge hlt)
    omega
  have hw_ceil : w < ⌈(1 / τ - ((n : ℝ) - 1) * (a : ℝ)) / (1 - (a : ℝ))⌉₊ := hceil_eq ▸ hw
  have hw_lt_frac : (w : ℝ) < (1 / τ - ((n : ℝ) - 1) * (a : ℝ)) / (1 - (a : ℝ)) :=
    Nat.lt_ceil.mp hw_ceil
  have hden_lt_1τ : (w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) < 1 / τ := by
    linarith [(lt_div_iff₀ h1a_pos).mp hw_lt_frac]
  exact (lt_div_iff₀ hden_pos).mpr (by
    have hmul := mul_lt_mul_of_pos_right hden_lt_1τ hτ
    rwa [one_div_mul_cancel hτ.ne', mul_comm] at hmul)

private lemma action_dvsp_initialAction_le_tau_prior {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (ha0 : 0 < (a : ℝ)) (haτ : (a : ℝ) ≤ τ)
    (v : ℕ → Fin n) (hv : v ∈ infiniteSchedules n) :
    ∀ t ≤ firstMoveTime v 0,
      (∀ i : Fin n, firstMoveTime v i < t →
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v t).action i = 1) ∧
      (∀ i : Fin n, t ≤ firstMoveTime v i →
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v t).action i = a) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have hg : ∀ p q : Fin n, p ≠ q → 0 ≤ completeGraph n p q := fun p q _ ↦ completeGraph_nonneg p q
  have hτc : ∀ i : Fin n, 0 ≤ constImmunity n τ i := fun _ ↦ hτ_pos.le
  have ha_le_τ : ∀ i : Fin n, ((initialState n a).action i : ℝ) ≤ constImmunity n τ i :=
    fun _ ↦ haτ
  intro t ht
  induction t with
  | zero => exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ rfl⟩
  | succ s ih =>
    have hs_lt : s < firstMoveTime v 0 := Nat.lt_of_succ_le ht
    have hs_ih := ih hs_lt.le
    have hIs : (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s).infected =
        {0} :=
      infected_eq_singleton_zero_of_lt_move rfl ha_le_τ (fun _ hk ↦ ne_of_lt_firstMoveTime hk)
        hg hτc s hs_lt.le
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hvs : v s = i
      · have hi0 : i ≠ 0 := hvs ▸ ne_of_lt_firstMoveTime hs_lt
        have ha0_s :
            (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s).action 0 = a :=
          hs_ih.2 0 hs_lt.le
        have hge_a : ∀ j : Fin n,
            (a : ℝ) ≤
              ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s).action j :
                ℝ) := by
          intro j
          rcases lt_or_ge (firstMoveTime v j) s with hlt | hge_j
          · rw [hs_ih.1 j hlt]; exact a.2.2
          · rw [hs_ih.2 j hge_j]
        have hden_ge : ((n : ℝ) - 1) * (a : ℝ) ≤
            ∑ j ∈ Finset.univ.erase i,
              ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s).action j :
                ℝ) := by
          have hs_eq : ∑ _j ∈ Finset.univ.erase i, (a : ℝ) = ((n : ℝ) - 1) * (a : ℝ) := by
            simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
          exact hs_eq ▸ Finset.sum_le_sum fun j _ ↦ hge_a j
        have hden_pos : 0 <
            ∑ j ∈ Finset.univ.erase i,
              ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s).action j :
                ℝ) :=
          lt_of_lt_of_le (mul_pos hn1_pos ha0) hden_ge
        have hrs : viralExposure (completeGraph n)
            (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s) i ≤ τ := by
          rw [viralExposure_completeGraph, hIs,
            Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hi0), Finset.sum_singleton,
            ha0_s]
          refine (div_le_div_of_nonneg_left ha0.le (mul_pos hn1_pos ha0) hden_ge).trans ?_
          rw [mul_comm, div_mul_eq_div_div, div_self ha0.ne']
          exact hτ
        have hrs_pos : 0 < viralExposure (completeGraph n)
            (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s) i := by
          rw [viralExposure_completeGraph, hIs,
            Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hi0), Finset.sum_singleton,
            ha0_s]
          exact div_pos ha0 hden_pos
        rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hvs, Function.update_self]
        ext
        rw [coe_bestResponse_of_notMem_of_pos (by rw [hIs]; simp [hi0]) hrs_pos hτ_pos.le,
          constImmunity_apply, min_eq_left ((one_le_div hrs_pos).mpr hrs)]
        rfl
      · rw [(action_dvsp_eq_of_ne hvs).2]
        have hlt : firstMoveTime v i < s := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun heq ↦
          hvs (heq ▸ firstMoveTime_spec hv i)
        exact hs_ih.1 i hlt
    · exact action_dvsp_eq_initial_of_le_firstMoveTime hi

/-- Deterministic classification of `dvspLimInfected` when `0 < a ≤ τ`, `a ≠ 1`, and
`1 / (n - 1) ≤ τ`. -/
theorem dvspLimInfected_initialAction_le_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (ha0 : 0 < (a : ℝ)) (haτ : (a : ℝ) ≤ τ)
    (ha1 : a ≠ 1) {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) :
    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v =
      if hatAlpha n τ a ≤ #(priorAgents v) then {0} else insert 0 (priorAgents v) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have hg : ∀ p q : Fin n, p ≠ q → 0 ≤ completeGraph n p q := fun p q _ ↦ completeGraph_nonneg p q
  have hτc : ∀ i : Fin n, 0 ≤ constImmunity n τ i := fun _ ↦ hτ_pos.le
  have ha_le_τ : ∀ i : Fin n, ((initialState n a).action i : ℝ) ≤ constImmunity n τ i :=
    fun _ ↦ haτ
  let k₁ := firstMoveTime v 0
  have hIk₁ : (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).infected =
      {0} :=
    infected_firstMoveTime_zero_eq_singleton rfl ha_le_τ hg hτc
  have hact_k₁ := action_dvsp_initialAction_le_tau_prior hn hτ ha0 haτ v hv k₁ le_rfl
  have hvk₁ : v k₁ = 0 := firstMoveTime_spec hv 0
  have hmid_0 :
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action 0 = 1 := by
    rw [action_dvspMidAt, hvk₁, Function.update_self,
      bestResponse_of_mem_infected (by rw [hIk₁]; exact Finset.mem_singleton_self 0)]
  have hmid_prior : ∀ i ∈ priorAgents v,
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action i = 1 := by
    intro i hi
    have hi0 : 0 ≠ i := fun h ↦ zero_notMem_priorAgents v (h ▸ hi)
    rw [action_dvspMidAt, hvk₁, Function.update_of_ne hi0.symm]
    exact hact_k₁.1 i (mem_priorAgents_iff.mp hi)
  have hmid_out : ∀ j ∉ insert (0 : Fin n) (priorAgents v),
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j = a := by
    intro j hj
    rw [Finset.mem_insert, not_or] at hj
    rw [action_dvspMidAt, hvk₁, Function.update_of_ne hj.1]
    exact hact_k₁.2 j (not_lt.mp fun hlt ↦ hj.2 (mem_priorAgents_iff.mpr hlt))
  have hexp_prior : ∀ i ∈ priorAgents v,
      viralExposure (completeGraph n)
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁) i =
        1 / ((#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) := by
    intro i hi
    have hi0 : i ≠ 0 := fun h ↦ zero_notMem_priorAgents v (h ▸ hi)
    rw [viralExposure_completeGraph, infected_dvspMidAt, hIk₁,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hi0), Finset.sum_singleton, hmid_0,
      Set.Icc.coe_one]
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
    have hsum_in : ∑ j ∈ (insert (0 : Fin n) (priorAgents v)).erase i,
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j : ℝ) =
        (#(priorAgents v) : ℝ) := by
      have h1 : ∀ j ∈ (insert (0 : Fin n) (priorAgents v)).erase i,
          ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j :
            ℝ) = 1 := by
        intro j hj
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hj) with rfl | hjP
        · simp [hmid_0]
        · simp [hmid_prior j hjP]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_insert_of_mem hi),
        Finset.card_insert_of_notMem (zero_notMem_priorAgents v), Nat.add_sub_cancel]
    have hsub_ins : insert (0 : Fin n) (priorAgents v) ⊆ Finset.univ.erase i → False :=
      fun h ↦ (Finset.mem_erase.mp (h (Finset.mem_insert_of_mem hi))).1 rfl
    have hcard_out : #(Finset.univ.erase i \ insert (0 : Fin n) (priorAgents v)) =
        n - 1 - #(priorAgents v) := by
      have hsub_erase : (insert (0 : Fin n) (priorAgents v)).erase i ⊆ Finset.univ.erase i :=
        Finset.erase_subset_erase i (Finset.subset_univ _)
      have hc := Finset.card_sdiff_add_card_inter (Finset.univ.erase i)
        (insert (0 : Fin n) (priorAgents v))
      have hint : Finset.univ.erase i ∩ insert (0 : Fin n) (priorAgents v) =
          (insert (0 : Fin n) (priorAgents v)).erase i := by
        ext j; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ]; tauto
      rw [hint, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hi),
        Finset.card_insert_of_notMem (zero_notMem_priorAgents v), Nat.add_sub_cancel,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hsum_out : ∑ j ∈ Finset.univ.erase i \ insert (0 : Fin n) (priorAgents v),
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j : ℝ) =
        ((n : ℝ) - 1 - (#(priorAgents v) : ℝ)) * (a : ℝ) := by
      have ha_eq : ∀ j ∈ Finset.univ.erase i \ insert (0 : Fin n) (priorAgents v),
          ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j :
            ℝ) = (a : ℝ) := fun j hj ↦ by rw [hmid_out j (Finset.mem_sdiff.mp hj).2]
      rw [Finset.sum_congr rfl ha_eq, Finset.sum_const, nsmul_eq_mul, hcard_out]
      have hle_sub : #(priorAgents v) ≤ n - 1 := Nat.le_sub_one_of_lt (card_priorAgents_lt v)
      rw [Nat.cast_sub hle_sub, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [huniv, Finset.sum_union hdisj, hsum_in, hsum_out]
    congr 1; ring
  split_ifs with hle
  · have hinv_le := inv_le_tau_of_hatAlpha_le hn hτ_pos ha0 ha1 hle
    have hIk₁_succ :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)).infected =
          {0} := by
      refine Finset.Subset.antisymm (fun j hj ↦ ?_)
        ((by simp [hIk₁] : {0} =
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).infected) ▸
          infected_subset_infected_succ _ _ _ _ _)
      rw [infected_dvsp_succ, hIk₁, Finset.mem_union, Finset.mem_filter] at hj
      refine hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj0 ↦ ?_
      by_cases hjP : j ∈ priorAgents v
      · rw [hmid_prior j hjP, Set.Icc.coe_one, one_mul, hexp_prior j hjP,
          constImmunity_apply] at hlt
        exact hlt.not_ge hinv_le
      · have hjnot : j ∉ insert (0 : Fin n) (priorAgents v) := by
          simp [Finset.notMem_singleton.mp hj0, hjP]
        rw [hmid_out j hjnot, constImmunity_apply] at hlt
        have hr_le1 : viralExposure (completeGraph n)
            (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁) j ≤ 1 :=
          viralExposure_le_one fun q _ ↦ completeGraph_nonneg _ _
        exact hlt.not_ge ((mul_le_of_le_one_right a.2.1 hr_le1).trans haτ)
    have habs : IsInfectedAbsorbing (completeGraph n) (constImmunity n τ)
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)) := by
      refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hIk₁_succ, Finset.mem_singleton] at hk
        subst hk
        simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_0
      · have hj0 : j ≠ 0 := fun h0 ↦ hj (by rw [hIk₁_succ, h0, Finset.mem_singleton])
        have hmid_eq := dvspMidAt_eq_dvsp_succ_of_infected_eq (hIk₁.trans hIk₁_succ.symm)
        rw [hmid_eq] at hmid_prior
        rw [hmid_eq] at hmid_out
        rw [hmid_eq] at hexp_prior
        by_cases hjP : j ∈ priorAgents v
        · rw [hmid_prior j hjP, Set.Icc.coe_one, one_mul, hexp_prior j hjP,
            constImmunity_apply]
          exact hinv_le
        · have hjnot : j ∉ insert (0 : Fin n) (priorAgents v) := by simp [hj0, hjP]
          rw [hmid_out j hjnot, constImmunity_apply]
          exact (mul_le_of_le_one_right a.2.1
            (viralExposure_le_one fun q _ ↦ completeGraph_nonneg _ _)).trans haτ
    exact (dvspLimInfected_eq_of_isInfectedAbsorbing habs hg hτc).2.trans hIk₁_succ
  · push Not at hle
    have hIk₁_succ :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)).infected =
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
            rw [hmid_out j hjnot, constImmunity_apply] at hlt
            have hr_le1 : viralExposure (completeGraph n)
                (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁) j ≤ 1 :=
              viralExposure_le_one fun q _ ↦ completeGraph_nonneg _ _
            exact absurd hlt (not_lt.mpr ((mul_le_of_le_one_right a.2.1 hr_le1).trans haτ))
      · rcases hj with rfl | hjP
        · exact Or.inl (Finset.mem_singleton_self 0)
        · right
          refine ⟨Finset.mem_univ j, ?_⟩
          have hw1 : 1 ≤ #(priorAgents v) := Finset.card_pos.mpr ⟨j, hjP⟩
          rw [hmid_prior j hjP, Set.Icc.coe_one, one_mul, hexp_prior j hjP,
            constImmunity_apply]
          exact tau_lt_inv_of_lt_hatAlpha hn hτ_pos ha0 ha1 hw1 hle
    have hone : ∀ k ∈ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
        (k₁ + 1)).infected,
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)).action k =
          1 := by
      intro k hk
      rw [hIk₁_succ, Finset.mem_insert] at hk
      rw [action_dvsp_succ_eq_dvspMidAt]
      exact hk.elim (fun h ↦ h ▸ hmid_0) (hmid_prior k)
    have hle_tau : ∀ j ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
        (k₁ + 1)).infected,
        ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)).action j : ℝ) ≤
          constImmunity n τ j := by
      intro j hj
      rw [hIk₁_succ] at hj
      rw [action_dvsp_succ_eq_dvspMidAt, hmid_out j hj, constImmunity_apply]
      exact haτ
    exact (dvspLimInfected_eq_of_action_one_and_le_tau hone hle_tau hg hτc).trans hIk₁_succ

/-- Limiting distribution of the infected set when `0 < a ≤ τ`, `a ≠ 1`, and
`τ ≥ 1 / (n - 1)`. -/
theorem prob_limInfected_initialAction_le_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (ha0 : 0 < (a : ℝ)) (haτ : (a : ℝ) ≤ τ)
    (ha1 : a ≠ 1) (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
      if J = {0} then 1 - ((hatAlpha n τ a : ℝ) - 1) / (n : ℝ)
      else if (0 : Fin n) ∈ J ∧ #J ∈ Finset.Icc 2 (hatAlpha n τ a) then
        1 / ((n : ℝ) * ((n - 1).choose (#J - 1) : ℝ))
      else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hα1 : 1 ≤ hatAlpha n τ a := one_le_hatAlpha n τ a
  have hαn : hatAlpha n τ a ≤ n := (hatAlpha_le_sub hn hτ ha1).trans (Nat.sub_le n 1)
  split_ifs with hJ0 hJmem
  · subst hJ0
    have hev :
        {v : infiniteSchedules n |
            dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
              ({0} : Finset (Fin n))} =
          {v : infiniteSchedules n |
            #(priorAgents v.1) ∈ insert 0 (Finset.Ico (hatAlpha n τ a) n)} := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_Ico]
      rw [dvspLimInfected_initialAction_le_tau hn hτ ha0 haτ ha1 v.2]
      split_ifs with hle
      · refine iff_of_true rfl (Or.inr ⟨hle, card_priorAgents_lt v.1⟩)
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · left
          have hc := congrArg Finset.card h
          rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1), Finset.card_singleton]
            at hc
          omega
        · rcases h with h0 | ⟨hle', _⟩
          · rw [Finset.card_eq_zero.mp h0]; simp
          · exact absurd hle' hle
    have hS_lt : ∀ l ∈ insert 0 (Finset.Ico (hatAlpha n τ a) n), l < n := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact NeZero.pos n
      · exact (Finset.mem_Ico.mp hl').2
    have h0_not : 0 ∉ Finset.Ico (hatAlpha n τ a) n := fun h ↦ by
      have := (Finset.mem_Ico.mp h).1; omega
    have hcardS : (#(insert 0 (Finset.Ico (hatAlpha n τ a) n)) : ℝ) =
        (n : ℝ) - ((hatAlpha n τ a : ℝ) - 1) := by
      rw [Finset.card_insert_of_notMem h0_not, Nat.card_Ico, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hαn]
      ring
    rw [hev, infiniteSchedulesMeasure_real_card_priorAgents_mem _ hS_lt, hcardS, sub_div,
      div_self hn_pos.ne']
  · obtain ⟨h0J, hJicc⟩ := hJmem
    obtain ⟨h2J, hJα⟩ := Finset.mem_Icc.mp hJicc
    have hev :
        {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
              #J} =
          {v : infiniteSchedules n | #(priorAgents v.1) = #J - 1} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [dvspLimInfected_initialAction_le_tau hn hτ ha0 haτ ha1 v.2]
      split_ifs with hle
      · rw [Finset.card_singleton]; refine ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
    rw [infiniteSchedulesMeasure_real_limInfected_eq_div_choose τ a h0J, hev,
      infiniteSchedulesMeasure_real_card_priorAgents_eq (by omega), div_div]
  · by_cases h0J : (0 : Fin n) ∈ J
    · have hnot : ¬ (2 ≤ #J ∧ #J ≤ hatAlpha n τ a) := by
        simpa [Finset.mem_Icc, h0J] using hJmem
      have h1J : 1 ≤ #J := Finset.card_pos.mpr ⟨0, h0J⟩
      have hα_lt : hatAlpha n τ a < #J := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le h1J with hJ1 | hJ2
        · have hsub : ({0} : Finset (Fin n)) ⊆ J := Finset.singleton_subset_iff.mpr h0J
          exact hJ0 (Finset.eq_of_subset_of_card_le hsub (by simp [← hJ1])).symm
        · exact hnot ⟨hJ2, hle⟩
      have hemp :
          {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
            ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv
        have hc := congrArg Finset.card hv
        rw [dvspLimInfected_initialAction_le_tau hn hτ ha0 haτ ha1 v.2] at hc
        split_ifs at hc with hle
        · rw [Finset.card_singleton] at hc; omega
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)] at hc; omega
      rw [hemp, measureReal_empty]
    · exact infiniteSchedulesMeasure_real_limInfected_eq_zero_of_notMem τ a h0J

/-- Limiting action-profile distribution when `0 < a ≤ τ`, `a ≠ 1`, and
`τ ≥ 1 / (n - 1)`. -/
theorem prob_limAction_initialAction_le_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (ha0 : 0 < (a : ℝ)) (haτ : (a : ℝ) ≤ τ)
    (ha1 : a ≠ 1) :
    ((infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
        1 - ((hatAlpha n τ a : ℝ) - (hatBeta n τ a : ℝ) + 1) / (n : ℝ)) ∧
      (∀ m ∈ Finset.Icc (hatBeta n τ a) (hatAlpha n τ a), ∀ x ∈ actionProfileClass n τ m,
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
          1 / ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) ∧
      (∀ x : Fin n → unitInterval, x ≠ 1 →
        (∀ m ∈ Finset.Icc (hatBeta n τ a) (hatAlpha n τ a), x ∉ actionProfileClass n τ m) →
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
          0) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have hprod_ge : 1 ≤ ((n : ℝ) - 1) * τ := by
    linarith [(div_le_iff₀ hn1_pos).mp hτ]
  have hfloor1 : 1 ≤ Nat.floor (((n : ℝ) - 1) * τ) :=
    Nat.le_floor (by simpa using hprod_ge)
  have hα1 : 1 ≤ hatAlpha n τ a := one_le_hatAlpha n τ a
  have hα_le_sub : hatAlpha n τ a ≤ n - 1 := hatAlpha_le_sub hn hτ ha1
  have hβ2 : 2 ≤ hatBeta n τ a := by
    rw [hatBeta_def]; exact le_min (by omega) (by omega)
  have hlt_iff : ∀ m : ℕ, ((n : ℝ) - 1) * τ < (m : ℝ) ↔
      Nat.floor (((n : ℝ) - 1) * τ) + 1 ≤ m := by
    intro m
    rw [← Nat.lt_iff_add_one_le]
    exact Nat.floor_lt (by positivity) |>.symm
  have hm_prop : ∀ {m : ℕ}, m ∈ Finset.Icc (hatBeta n τ a) (hatAlpha n τ a) →
      2 ≤ m ∧ m < n ∧ ((n : ℝ) - 1) * τ < (m : ℝ) := by
    intro m hm
    obtain ⟨hβm, hmα⟩ := Finset.mem_Icc.mp hm
    have hfl_m : Nat.floor (((n : ℝ) - 1) * τ) + 1 ≤ m := by
      rw [hatBeta_def] at hβm; omega
    refine ⟨hβ2.trans hβm, lt_of_le_of_lt hmα (lt_of_le_of_lt hα_le_sub (by omega)), ?_⟩
    exact (hlt_iff m).mpr hfl_m
  refine ⟨?_, ?_, ?_⟩
  · have hev :
        {v : infiniteSchedules n |
            (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) :
                ℝ) ≤ ((n : ℝ) - 1) * τ ∨
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                n} =
          {v : infiniteSchedules n |
            #(priorAgents v.1) ∈ insert 0 (Finset.Ico 1 (hatBeta n τ a - 1)) ∪
              Finset.Ico (hatAlpha n τ a) n} := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
      rw [dvspLimInfected_initialAction_le_tau hn hτ ha0 haτ ha1 v.2]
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
          have hnot : ¬ (hatAlpha n τ a ≤ #(priorAgents v.1) ∧ #(priorAgents v.1) < n) := by omega
          simp only [hnot, or_false, hN0, false_or]
          rw [← not_lt, hlt_iff]
          constructor
          · intro hnot'
            refine ⟨h1N, ?_⟩
            have hlt_fl : #(priorAgents v.1) + 1 < Nat.floor (((n : ℝ) - 1) * τ) + 1 := by omega
            have hlt_α : #(priorAgents v.1) + 1 < hatAlpha n τ a + 1 := by omega
            have hlt_β : #(priorAgents v.1) + 1 < hatBeta n τ a := lt_min hlt_fl hlt_α
            omega
          · rintro ⟨_, hlt_β⟩
            have hβ_le_fl : hatBeta n τ a ≤ Nat.floor (((n : ℝ) - 1) * τ) + 1 := min_le_left _ _
            omega
    have hβα1 : hatBeta n τ a ≤ hatAlpha n τ a + 1 := min_le_right _ _
    let S : Finset ℕ := insert 0 (Finset.Ico 1 (hatBeta n τ a - 1)) ∪ Finset.Ico (hatAlpha n τ a) n
    have hS_lt : ∀ l ∈ S, l < n := by
      intro l hl
      rcases Finset.mem_union.mp hl with hl1 | hl2
      · rcases Finset.mem_insert.mp hl1 with rfl | hl1'
        · exact NeZero.pos n
        · exact lt_of_lt_of_le (Finset.mem_Ico.mp hl1').2 (by omega)
      · exact (Finset.mem_Ico.mp hl2).2
    have hdisj : Disjoint (insert 0 (Finset.Ico 1 (hatBeta n τ a - 1)))
        (Finset.Ico (hatAlpha n τ a) n) := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      have hα_ge : hatAlpha n τ a ≤ l := (Finset.mem_Ico.mp hl2).1
      rcases Finset.mem_insert.mp hl1 with rfl | hl1'
      · omega
      · have := (Finset.mem_Ico.mp hl1').2; omega
    have h0_not : 0 ∉ Finset.Ico 1 (hatBeta n τ a - 1) := fun h ↦ by
      have := (Finset.mem_Ico.mp h).1; omega
    have hcardS : (#S : ℝ) = (n : ℝ) - ((hatAlpha n τ a : ℝ) - (hatBeta n τ a : ℝ) + 1) := by
      have hS1 : #(insert 0 (Finset.Ico 1 (hatBeta n τ a - 1))) = 1 + (hatBeta n τ a - 2) := by
        rw [Finset.card_insert_of_notMem h0_not, Nat.card_Ico]; omega
      have hS2 : #(Finset.Ico (hatAlpha n τ a) n) = n - hatAlpha n τ a := Nat.card_Ico _ _
      have hc : #S = 1 + (hatBeta n τ a - 2) + (n - hatAlpha n τ a) := by
        dsimp only [S]; rw [Finset.card_union_of_disjoint hdisj, hS1, hS2]
      rw [hc]
      have h1 : ((hatBeta n τ a - 2 : ℕ) : ℝ) = (hatBeta n τ a : ℝ) - 2 := by
        rw [Nat.cast_sub hβ2]; norm_num
      have h2 : ((n - hatAlpha n τ a : ℕ) : ℝ) = (n : ℝ) - (hatAlpha n τ a : ℝ) :=
        Nat.cast_sub (hα_le_sub.trans (Nat.sub_le n 1))
      push_cast; rw [h1, h2]; ring
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [infiniteSchedulesMeasure_real_limAction_eq_one hτ_pos a, hev,
      infiniteSchedulesMeasure_real_card_priorAgents_mem S hS_lt, hcardS, sub_div, div_self hn_ne]
  · intro m hm x hx
    obtain ⟨_, hmα⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hm2, hmn, hm_gt⟩ := hm_prop hm
    have hm_le_n : m - 1 < n := by omega
    have hev :
        {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
              m} =
          {v : infiniteSchedules n | #(priorAgents v.1) = m - 1} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [dvspLimInfected_initialAction_le_tau hn hτ ha0 haτ ha1 v.2]
      split_ifs with hle
      · rw [Finset.card_singleton]; omega
      · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
    rw [infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass hτ_pos a
      (by omega) hmn hm_gt hx, hev, infiniteSchedulesMeasure_real_card_priorAgents_eq hm_le_n,
      div_div]
  · intro x hx1 hxA
    have hemp :
        {v : infiniteSchedules n |
          dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
          ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hact
      let I := dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1
      have hI_le : #I ≤ hatAlpha n τ a := by
        dsimp only [I]
        rw [dvspLimInfected_initialAction_le_tau hn hτ ha0 haτ ha1 v.2]
        split_ifs with hle
        · simp [hα1]
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
      by_cases hI_sub : (#I : ℝ) ≤ ((n : ℝ) - 1) * τ
      · exact hx1 (hact.symm.trans (dvspLimAction_eq_one_of_card_limInfected_le hτ_pos v.2 hI_sub))
      · push Not at hI_sub
        have h0I : (0 : Fin n) ∈ I := zero_mem_dvspLimInfected_initial (completeGraph n) τ a v.1
        have hβ_le : hatBeta n τ a ≤ #I := (min_le_left _ _).trans ((hlt_iff #I).mp hI_sub)
        have hmem := dvspLimAction_mem_actionProfileClass_of_lt hτ_pos v.2 h0I hI_sub
        rw [hact] at hmem
        exact hxA #I (Finset.mem_Icc.mpr ⟨hβ_le, hI_le⟩) hmem
    rw [hemp, measureReal_empty]

/-- Specialization remark (`diseasepaper.tex:731-736`): at `a = 0` with `1 / (n - 1) ≤ τ`,
`hatAlpha n τ 0 = alpha n τ`. -/
theorem hatAlpha_zero {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 / ((n : ℝ) - 1) ≤ τ) :
    hatAlpha n τ 0 = alpha n τ := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have h1τ : 1 / τ ≤ (n : ℝ) - 1 :=
    (div_le_iff₀ hτ_pos).mpr (by linarith [(div_le_iff₀ hn1_pos).mp hτ])
  have hceil_le : ⌈1 / τ⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
  have h1_le : 1 ≤ ⌈1 / τ⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (one_div_pos.mpr hτ_pos)).ne'
  rw [hatAlpha_def, alpha_def, min_eq_left hceil_le]
  simp only [Set.Icc.coe_zero, mul_zero, sub_zero, div_one]
  exact max_eq_right h1_le

/-- Specialization remark (`diseasepaper.tex:731-736`): at `a = 0` with `1 / (n - 1) ≤ τ`,
`hatBeta n τ 0 = beta n τ`. -/
theorem hatBeta_zero {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 / ((n : ℝ) - 1) ≤ τ) :
    hatBeta n τ 0 = beta n τ := by
  rw [hatBeta_def, beta_def, hatAlpha_zero hn hτ]

/-- Specialization remark (`diseasepaper.tex:731-736`): setting `a = 0` in the formula of
Theorem `\ref{theo_2}` yields the formula of Theorem `\ref{theo_1}` when `1 / (n - 1) ≤ τ`. -/
theorem theo_2_at_zero_eq_theo_1 {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = J} =
      if J = {0} then 1 - ((hatAlpha n τ 0 : ℝ) - 1) / (n : ℝ)
      else if (0 : Fin n) ∈ J ∧ #J ∈ Finset.Icc 2 (hatAlpha n τ 0) then
        1 / ((n : ℝ) * ((n - 1).choose (#J - 1) : ℝ))
      else 0 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  rw [hatAlpha_zero hn hτ]
  exact prob_limInfected_initialAction_zero hτ_pos J

/-- Specialization remark (`diseasepaper.tex:731-736`): setting `a = 0` in the formula of
Theorem `\ref{thm_ac_3}` yields the formula of Theorem `\ref{thm_ac_1}` when `1 / (n - 1) ≤ τ`. -/
theorem thm_ac_3_at_zero_eq_thm_ac_1 {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) :
    ((infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = 1} =
        1 - ((hatAlpha n τ 0 : ℝ) - (hatBeta n τ 0 : ℝ) + 1) / (n : ℝ)) ∧
      (∀ m ∈ Finset.Icc (hatBeta n τ 0) (hatAlpha n τ 0), ∀ x ∈ actionProfileClass n τ m,
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = x} =
          1 / ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) ∧
      (∀ x : Fin n → unitInterval, x ≠ 1 →
        (∀ m ∈ Finset.Icc (hatBeta n τ 0) (hatAlpha n τ 0), x ∉ actionProfileClass n τ m) →
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n 0) v.1 = x} =
          0) := by
  rw [hatAlpha_zero hn hτ, hatBeta_zero hn hτ]
  exact prob_limAction_initialAction_zero_ge hn hτ

end SubcriticalAction

end Papers.arxiv_2303_09771
