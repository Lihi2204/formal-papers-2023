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
# Section 3.4 (Part 1): Supercritical Trajectory Analysis (`1 / (n - 1) ≤ τ < a < 1`)

Thresholds and deterministic trajectory analysis for the first regime of Section 3.4
(`1 / (n - 1) ≤ τ < a < 1`) in `arXiv:2303.09771v1`:
- Thresholds `talpha`, `balpha`, `tbeta`, `bbeta`.
- Lemma `\label{lem_6}` (`infected_eq_singleton_zero_of_lt_move_super`).
- Claims `:1678`, and the repaired Claim `\label{cl_2}` (requiring `w < n - 2`),
  together with an explicit boundary counterexample at `(n, a, τ) = (5, 1 / 2, 1 / 4)` where
  `w = n - 2 = 3` gives `a_i(Ŝ_{k₁+1}) = τ` (`counterexample_cl_2_boundary`).
- Complete deterministic classification `dvspLimInfected_initialAction_gt_tau`.

## Main declarations

- `Papers.arxiv_2303_09771.talpha`, `balpha`, `tbeta`, `bbeta`
- `Papers.arxiv_2303_09771.infected_eq_singleton_zero_of_lt_move_super`
- `Papers.arxiv_2303_09771.action_dvspMidAt_k1_succ_ge_of_lt_balpha`
- `Papers.arxiv_2303_09771.action_dvspMidAt_k1_succ_between_of_lt_sub` (repaired `\label{cl_2}`)
- `Papers.arxiv_2303_09771.counterexample_cl_2_boundary`
- `Papers.arxiv_2303_09771.dvspLimInfected_initialAction_gt_tau`

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:740-748, 861-865, 1606-1788`: `\label{talpha_balpha}`, Claim `:1678`, and
  Step 1 of `\label{theo_3}`.

## Formalization Notes

In Claim `\label{cl_2}` (`diseasepaper.tex:1755-1766`), when `balpha ≤ talpha = n - 1` and
`|N₁(v)| = n - 2`, there is only one uninfected agent `i` at `k₁ + 1`, giving `r_i(S_{k₁+1}) = 1`
and `a_i(Ŝ_{k₁+1}) = τ` rather than `τ < a_i(Ŝ_{k₁+1}) < a` (`counterexample_cl_2_boundary`).
The repaired claim adds `#(priorAgents v) < n - 2` (`action_dvspMidAt_k1_succ_between_of_lt_sub`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section SupercriticalDynamics

/-- Section 3.4 threshold
$\tilde{\alpha} = \max\{1, \lceil (1 - (n - 1)a\tau)/(\tau(1 - a)) \rceil\}$. -/
noncomputable def talpha (n : ℕ) (τ : ℝ) (a : unitInterval) : ℕ :=
  max 1 ⌈(1 - ((n : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ)))⌉₊

theorem talpha_def (n : ℕ) (τ : ℝ) (a : unitInterval) :
    talpha n τ a = max 1 ⌈(1 - ((n : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ)))⌉₊ := rfl

/-- Section 3.4 threshold
$\bar{\alpha} = \lfloor (n - 1)a\tau / (a - \tau(1 - a)) \rfloor + 1$. -/
noncomputable def balpha (n : ℕ) (τ : ℝ) (a : unitInterval) : ℕ :=
  Nat.floor (((n : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ)))) + 1

theorem balpha_def (n : ℕ) (τ : ℝ) (a : unitInterval) :
    balpha n τ a =
      Nat.floor (((n : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ)))) + 1 := rfl

/-- Section 3.4 threshold
$\tilde{\beta} = \min\{\lfloor (n - 1)\tau \rfloor + 1, \tilde{\alpha} + 1\}$. -/
noncomputable def tbeta (n : ℕ) (τ : ℝ) (a : unitInterval) : ℕ :=
  min (Nat.floor (((n : ℝ) - 1) * τ) + 1) (talpha n τ a + 1)

theorem tbeta_def (n : ℕ) (τ : ℝ) (a : unitInterval) :
    tbeta n τ a = min (Nat.floor (((n : ℝ) - 1) * τ) + 1) (talpha n τ a + 1) := rfl

/-- Section 3.4 threshold $\bar{\beta} = \min\{\lfloor (n - 1)\tau \rfloor + 1, \bar{\alpha}\}$. -/
noncomputable def bbeta (n : ℕ) (τ : ℝ) (a : unitInterval) : ℕ :=
  min (Nat.floor (((n : ℝ) - 1) * τ) + 1) (balpha n τ a)

theorem bbeta_def (n : ℕ) (τ : ℝ) (a : unitInterval) :
    bbeta n τ a = min (Nat.floor (((n : ℝ) - 1) * τ) + 1) (balpha n τ a) := rfl

theorem one_le_talpha (n : ℕ) (τ : ℝ) (a : unitInterval) : 1 ≤ talpha n τ a :=
  le_max_left _ _

theorem talpha_le_sub {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 / ((n : ℝ) - 1) ≤ τ)
    {a : unitInterval} (ha1 : a ≠ 1) : talpha n τ a ≤ n - 1 := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have h1a_pos : 0 < 1 - (a : ℝ) := sub_pos.mpr ha_lt1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have hprod_ge : 1 ≤ ((n : ℝ) - 1) * τ := (div_le_iff₀' hn1_pos).mp hτ
  have hden_pos : 0 < τ * (1 - (a : ℝ)) := mul_pos hτ_pos h1a_pos
  have hfrac_le : (1 - ((n : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ))) ≤
      ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_le_iff₀ hden_pos]
    nlinarith [a.2.1]
  exact max_le (by omega) (Nat.ceil_le.mpr hfrac_le)

theorem two_le_balpha {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 / ((n : ℝ) - 1) ≤ τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) : 2 ≤ balpha n τ a := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have hprod_ge : 1 ≤ ((n : ℝ) - 1) * τ := (div_le_iff₀' hn1_pos).mp hτ
  have ha_pos : 0 < (a : ℝ) := hτ_pos.trans haτ
  have hden_pos : 0 < (a : ℝ) - τ * (1 - (a : ℝ)) := by nlinarith
  have h1_le : (1 : ℝ) ≤ ((n : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ))) := by
    rw [one_le_div hden_pos]
    nlinarith [mul_pos hτ_pos (sub_pos.mpr ha_lt1)]
  exact Nat.succ_le_succ (Nat.le_floor (by simpa using h1_le))

private lemma super_denom_pos {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) (w : ℕ) :
    0 < (w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have ha_pos : 0 < (a : ℝ) := hτ.trans haτ
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) w]

private lemma inv_le_tau_of_talpha_le {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) {w : ℕ} (hw : talpha n τ a ≤ w) :
    1 / ((w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) ≤ τ := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hden_pos := super_denom_pos hn hτ haτ ha1 w
  have hτa_pos : 0 < τ * (1 - (a : ℝ)) := mul_pos hτ (sub_pos.mpr ha_lt1)
  have hceil_le : ⌈(1 - ((n : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ)))⌉₊ ≤ w :=
    (le_max_right _ _).trans hw
  have hfrac_le : (1 - ((n : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ))) ≤ (w : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
  have hmul : 1 ≤ ((w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) * τ := by
    linarith [(div_le_iff₀ hτa_pos).mp hfrac_le]
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

private lemma tau_lt_inv_of_lt_talpha {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) {w : ℕ} (hw1 : 1 ≤ w)
    (hw : w < talpha n τ a) :
    τ < 1 / ((w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hden_pos := super_denom_pos hn hτ haτ ha1 w
  have hτa_pos : 0 < τ * (1 - (a : ℝ)) := mul_pos hτ (sub_pos.mpr ha_lt1)
  have hgt1 : 1 < talpha n τ a := lt_of_le_of_lt hw1 hw
  have hceil_eq : talpha n τ a =
      ⌈(1 - ((n : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ)))⌉₊ := by
    rw [talpha_def, max_eq_right]
    by_contra hlt
    have h1 : talpha n τ a = 1 := by rw [talpha_def]; exact max_eq_left (le_of_not_ge hlt)
    omega
  have hw_lt_frac : (w : ℝ) < (1 - ((n : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ))) :=
    Nat.lt_ceil.mp (hceil_eq ▸ hw)
  have hmul : ((w : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) * τ < 1 := by
    linarith [(lt_div_iff₀ hτa_pos).mp hw_lt_frac]
  exact (lt_div_iff₀ hden_pos).mpr (by linarith)

private lemma risk_le_tau_of_lt_balpha {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) {w : ℕ}
    (hw : w + 1 < balpha n τ a) :
    (a : ℝ) * ((w : ℝ) + 1) / (((w : ℝ) + 1) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) ≤ τ := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have ha_pos : 0 < (a : ℝ) := hτ.trans haτ
  have hden_b_pos : 0 < (a : ℝ) - τ * (1 - (a : ℝ)) := by nlinarith
  have hden_pos : 0 < ((w : ℝ) + 1) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) := by
    have := super_denom_pos hn hτ haτ ha1 (w + 1)
    push_cast at this; exact this
  have hle_fl : w + 1 ≤
      Nat.floor (((n : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ)))) := by
    rw [balpha_def] at hw; omega
  have hle_frac : (w : ℝ) + 1 ≤
      ((n : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ))) := by
    have := (Nat.cast_le (α := ℝ)).mpr hle_fl
    push_cast at this
    exact this.trans (Nat.floor_le (div_nonneg (by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      positivity) hden_b_pos.le))
  have hmul : ((w : ℝ) + 1) * ((a : ℝ) - τ * (1 - (a : ℝ))) ≤ ((n : ℝ) - 1) * (a : ℝ) * τ :=
    (le_div_iff₀ hden_b_pos).mp hle_frac
  rw [div_le_iff₀ hden_pos]
  nlinarith

private lemma tau_lt_risk_of_balpha_le {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) {w : ℕ}
    (hw : balpha n τ a ≤ w + 1) :
    τ < (a : ℝ) * ((w : ℝ) + 1) / (((w : ℝ) + 1) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ)) := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have ha_pos : 0 < (a : ℝ) := hτ.trans haτ
  have hden_b_pos : 0 < (a : ℝ) - τ * (1 - (a : ℝ)) := by nlinarith
  have hden_pos : 0 < ((w : ℝ) + 1) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) := by
    have := super_denom_pos hn hτ haτ ha1 (w + 1)
    push_cast at this; exact this
  have hfl_lt :
      Nat.floor (((n : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ)))) < w + 1 := by
    rw [balpha_def] at hw; omega
  have hfrac_lt :
      ((n : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ))) < (w : ℝ) + 1 := by
    have := (Nat.floor_lt (div_nonneg (by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      positivity) hden_b_pos.le)).mp hfl_lt
    push_cast at this; exact this
  have hmul : ((n : ℝ) - 1) * (a : ℝ) * τ < ((w : ℝ) + 1) * ((a : ℝ) - τ * (1 - (a : ℝ))) :=
    (div_lt_iff₀ hden_b_pos).mp hfrac_lt
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Lemma `\label{lem_6}`: when `1 / (n - 1) ≤ τ < a < 1` and `v s ≠ 0` for all `s < t_hat`,
the infected set remains `{0}` for all `t ≤ t_hat`. -/
theorem infected_eq_singleton_zero_of_lt_move_super {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    {v : ℕ → Fin n} {t_hat : ℕ} (hv0 : ∀ s < t_hat, v s ≠ 0) :
    ∀ t ≤ t_hat,
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v t).infected = {0} := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have ha_pos : 0 < (a : ℝ) := hτ_pos.trans haτ
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hg : ∀ p q : Fin n, p ≠ q → 0 ≤ completeGraph n p q := fun p q _ ↦ completeGraph_nonneg p q
  have hτc : ∀ i : Fin n, 0 ≤ constImmunity n τ i := fun _ ↦ hτ_pos.le
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    rcases t with _ | _ | m
    · rfl
    · have hv00 : v 0 ≠ 0 := hv0 0 (by omega)
      set i := v 0 with hi_def
      have hr0 : viralExposure (completeGraph n) (initialState n a) i = 1 / ((n : ℝ) - 1) := by
        rw [viralExposure_completeGraph, infected_initialState,
          Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hv00), Finset.sum_singleton]
        have hden : ∑ j ∈ Finset.univ.erase i, ((initialState n a).action j : ℝ) =
            ((n : ℝ) - 1) * (a : ℝ) := by
          simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
        rw [action_initialState, hden, div_mul_eq_div_div, div_right_comm, div_self ha_pos.ne']
      have hbr0 : bestResponse (completeGraph n) (constImmunity n τ) (initialState n a) i = 1 := by
        ext
        rw [coe_bestResponse_of_notMem_of_pos (by simp [hv00]) (by rw [hr0]; positivity) hτ_pos.le,
          hr0, constImmunity_apply, min_eq_left ((one_le_div (by positivity)).mpr hτ)]
        rfl
      have hmid_act : ∀ j : Fin n,
          ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action j : ℝ) =
            if j = i then 1 else (a : ℝ) := by
        intro j
        rw [action_dvspMidAt, dvsp_zero, ← hi_def]
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, hbr0, Set.Icc.coe_one, ite_eq_left rfl]
        · rw [Function.update_of_ne hj, ite_eq_right hj]; rfl
      refine Finset.Subset.antisymm (fun j hj ↦ ?_)
        ((by rfl : ({0} : Finset (Fin n)) =
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 0).infected) ▸
          infected_subset_infected_succ (completeGraph n) (constImmunity n τ)
            (initialState n a) v 0)
      rw [infected_dvsp_succ, dvsp_zero, infected_initialState, Finset.mem_union,
        Finset.mem_filter] at hj
      refine hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj0 ↦ ?_
      have hj_ne0 : j ≠ 0 := Finset.notMem_singleton.mp hj0
      by_cases hji : j = i
      · subst hji
        have hnot := notMem_infected_succ_of_move
          (show i ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v 0).infected by
            simp [dvsp_zero, infected_initialState, hv00])
          hi_def.symm (fun _ _ ↦ completeGraph_nonneg _ _) hτ_pos.le
        rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter] at hnot
        exact hnot (Or.inr ⟨Finset.mem_univ _, hlt⟩)
      · have hden_ge : ((n : ℝ) - 1) * (a : ℝ) ≤
            ∑ k ∈ Finset.univ.erase j,
              ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0).action k :
                ℝ) := by
          have hs_eq : ∑ _k ∈ Finset.univ.erase j, (a : ℝ) = ((n : ℝ) - 1) * (a : ℝ) := by
            simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
          refine hs_eq ▸ Finset.sum_le_sum fun k _ ↦ ?_
          rw [hmid_act k]
          split_ifs
          · exact a.2.2
          · exact le_rfl
        have hrj_le : viralExposure (completeGraph n)
            (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v 0) j ≤
            1 / ((n : ℝ) - 1) := by
          rw [viralExposure_completeGraph, infected_dvspMidAt, dvsp_zero, infected_initialState,
            Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hj_ne0), Finset.sum_singleton,
            hmid_act 0, ite_eq_right (Ne.symm hv00)]
          refine (div_le_div_of_nonneg_left ha_pos.le (mul_pos hn1_pos ha_pos) hden_ge).trans ?_
          rw [mul_comm, div_mul_eq_div_div, div_self ha_pos.ne']
        rw [hmid_act j, ite_eq_right hji, constImmunity_apply] at hlt
        exact hlt.not_ge ((mul_le_of_le_one_left
          (viralExposure_nonneg fun _ _ ↦ completeGraph_nonneg _ _) a.2.2).trans
            (hrj_le.trans hτ))
    · have hm_lt : m + 1 < t_hat := by omega
      have hIm : (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v m).infected =
          {0} := ih m (by omega) (by omega)
      have hIm1 :
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (m + 1)).infected =
            {0} := ih (m + 1) (by omega) (by omega)
      have hv_not : v (m + 1) ∉
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (m + 1)).infected := by
        rw [hIm1, Finset.mem_singleton]
        exact hv0 (m + 1) hm_lt
      exact (infected_succ_eq_of_notMem_of_prev_eq (Nat.succ_pos m)
        (by simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, hIm, hIm1])
        hv_not hg hτc).symm.trans hIm1

private lemma action_dvsp_initialAction_gt_tau_prior {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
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
  have ha_pos : 0 < (a : ℝ) := hτ_pos.trans haτ
  intro t ht
  induction t with
  | zero => exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ rfl⟩
  | succ s ih =>
    have hs_lt : s < firstMoveTime v 0 := Nat.lt_of_succ_le ht
    have hs_ih := ih hs_lt.le
    have hIs : (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s).infected =
        {0} :=
      infected_eq_singleton_zero_of_lt_move_super hn hτ haτ ha1
        (fun _ hk ↦ ne_of_lt_firstMoveTime hk) s hs_lt.le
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
          lt_of_lt_of_le (mul_pos hn1_pos ha_pos) hden_ge
        have hrs : viralExposure (completeGraph n)
            (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s) i ≤ τ := by
          rw [viralExposure_completeGraph, hIs,
            Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hi0), Finset.sum_singleton,
            ha0_s]
          refine (div_le_div_of_nonneg_left ha_pos.le (mul_pos hn1_pos ha_pos) hden_ge).trans ?_
          rw [mul_comm, div_mul_eq_div_div, div_self ha_pos.ne']
          exact hτ
        have hrs_pos : 0 < viralExposure (completeGraph n)
            (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v s) i := by
          rw [viralExposure_completeGraph, hIs,
            Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hi0), Finset.sum_singleton,
            ha0_s]
          exact div_pos ha_pos hden_pos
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

private lemma sum_univ_of_insert_prior {n : ℕ} [NeZero n] (a : unitInterval)
    (v : ℕ → Fin n) (S : EpidemicState n)
    (h0 : S.action 0 = 1) (hP : ∀ i ∈ priorAgents v, S.action i = 1)
    (hO : ∀ j ∉ insert (0 : Fin n) (priorAgents v), S.action j = a) :
    ∑ j : Fin n, (S.action j : ℝ) =
      (#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) + 1 := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert 0 (priorAgents v) ∪ (Finset.univ \ insert (0 : Fin n) (priorAgents v)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (insert (0 : Fin n) (priorAgents v))
      (Finset.univ \ insert (0 : Fin n) (priorAgents v)) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ (Finset.mem_sdiff.mp hj₂).2 hj₁
  have hin : ∑ j ∈ insert (0 : Fin n) (priorAgents v), (S.action j : ℝ) =
      (#(priorAgents v) : ℝ) + 1 := by
    have h1 : ∀ j ∈ insert (0 : Fin n) (priorAgents v), (S.action j : ℝ) = 1 := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjP
      · simp [h0]
      · simp [hP j hjP]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_insert_of_notMem (zero_notMem_priorAgents v), Nat.cast_add, Nat.cast_one]
  have hout : ∑ j ∈ Finset.univ \ insert (0 : Fin n) (priorAgents v), (S.action j : ℝ) =
      ((n : ℝ) - 1 - (#(priorAgents v) : ℝ)) * (a : ℝ) := by
    have ha_eq : ∀ j ∈ Finset.univ \ insert (0 : Fin n) (priorAgents v), (S.action j : ℝ) = a :=
      fun j hj ↦ by rw [hO j (Finset.mem_sdiff.mp hj).2]
    have hcard : #(Finset.univ \ insert (0 : Fin n) (priorAgents v)) =
        n - 1 - #(priorAgents v) := by
      have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n))
        (insert (0 : Fin n) (priorAgents v))
      have hint : (Finset.univ : Finset (Fin n)) ∩ insert 0 (priorAgents v) =
          insert 0 (priorAgents v) := Finset.univ_inter _
      rw [hint, Finset.card_insert_of_notMem (zero_notMem_priorAgents v), Finset.card_univ,
        Fintype.card_fin] at hc
      omega
    rw [Finset.sum_congr rfl ha_eq, Finset.sum_const, nsmul_eq_mul, hcard]
    have hle : #(priorAgents v) ≤ n - 1 := Nat.le_sub_one_of_lt (card_priorAgents_lt v)
    rw [Nat.cast_sub hle, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)), Nat.cast_one]
  rw [huniv, Finset.sum_union hdisj, hin, hout]; ring

private lemma step_k1_state_gt_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) :
    let k₁ := firstMoveTime v 0
    (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).infected = {0} ∧
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action 0 = 1 ∧
      (∀ i ∈ priorAgents v,
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action i = 1) ∧
      (∀ j ∉ insert (0 : Fin n) (priorAgents v),
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j = a) ∧
      (∀ i ∈ priorAgents v,
        viralExposure (completeGraph n)
          (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁) i =
          1 / ((#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ))) ∧
      (∀ j ∉ insert (0 : Fin n) (priorAgents v),
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j : ℝ) *
          viralExposure (completeGraph n)
            (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁) j ≤ τ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have ha_pos : 0 < (a : ℝ) := hτ_pos.trans haτ
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  let k₁ := firstMoveTime v 0
  have hIk₁ : (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).infected =
      {0} :=
    infected_eq_singleton_zero_of_lt_move_super hn hτ haτ ha1
      (fun _ hk ↦ ne_of_lt_firstMoveTime hk) k₁ le_rfl
  have hact_k₁ := action_dvsp_initialAction_gt_tau_prior hn hτ haτ ha1 v hv k₁ le_rfl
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
  have hsum_all := sum_univ_of_insert_prior a v
    (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁)
    hmid_0 hmid_prior hmid_out
  refine ⟨hIk₁, hmid_0, hmid_prior, hmid_out, ?_, ?_⟩
  · intro i hi
    have hi0 : i ≠ 0 := fun h ↦ zero_notMem_priorAgents v (h ▸ hi)
    rw [viralExposure_completeGraph, infected_dvspMidAt, hIk₁,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hi0), Finset.sum_singleton, hmid_0,
      Set.Icc.coe_one]
    have hden_sub : ∑ j ∈ Finset.univ.erase i,
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action j : ℝ) =
        (∑ j : Fin n, ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
          k₁).action j : ℝ)) - 1 := by
      have hs := Finset.add_sum_erase Finset.univ
        (fun j ↦ ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
          k₁).action j : ℝ))
        (Finset.mem_univ i)
      rw [hmid_prior i hi, Set.Icc.coe_one] at hs
      linarith
    rw [hden_sub, hsum_all]
    congr 1; ring
  · intro j hj
    have hj0 : j ≠ 0 := fun h ↦ hj (by rw [h]; exact Finset.mem_insert_self 0 _)
    rw [hmid_out j hj, viralExposure_completeGraph, infected_dvspMidAt, hIk₁,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hj0), Finset.sum_singleton, hmid_0,
      Set.Icc.coe_one]
    have hden_sub : ∑ k ∈ Finset.univ.erase j,
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v k₁).action k : ℝ) =
        (#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 2) * (a : ℝ) + 1 := by
      have hs := Finset.add_sum_erase Finset.univ
        (fun k ↦ ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
          k₁).action k : ℝ))
        (Finset.mem_univ j)
      rw [hmid_out j hj] at hs
      linarith [hsum_all]
    rw [hden_sub]
    have hden_ge : ((n : ℝ) - 1) * (a : ℝ) ≤
        (#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 2) * (a : ℝ) + 1 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) #(priorAgents v), sub_pos.mpr ha_lt1]
    rw [mul_one_div]
    refine (div_le_div_of_nonneg_left ha_pos.le (mul_pos hn1_pos ha_pos) hden_ge).trans ?_
    rw [mul_comm, div_mul_eq_div_div, div_self ha_pos.ne']
    exact hτ

/-- Claim at `diseasepaper.tex:1678`: when `#(priorAgents v) < talpha n τ a`,
`I(S_{k₁+1}) = insert 0 (priorAgents v)`. -/
theorem infected_k1_succ_eq_insert_of_lt_talpha {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n)
    (hlt : #(priorAgents v) < talpha n τ a) :
    (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
      (firstMoveTime v 0 + 1)).infected = insert 0 (priorAgents v) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  obtain ⟨hIk₁, _, hmid_prior, _, hexp_prior, hrisk_out⟩ := step_k1_state_gt_tau hn hτ haτ ha1 hv
  ext j
  rw [infected_dvsp_succ, hIk₁, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
  refine ⟨fun hj ↦ hj.elim (fun h ↦ Or.inl (Finset.mem_singleton.mp h)) fun ⟨_, hlt_j⟩ ↦ ?_,
    fun hj ↦ ?_⟩
  · by_cases hj0 : j = 0
    · exact Or.inl hj0
    · by_cases hjP : j ∈ priorAgents v
      · exact Or.inr hjP
      · exact absurd hlt_j (not_lt.mpr (by
          simpa using hrisk_out j (by simp [hj0, hjP])))
  · rcases hj with rfl | hjP
    · exact Or.inl (Finset.mem_singleton_self 0)
    · right
      refine ⟨Finset.mem_univ j, ?_⟩
      have hw1 : 1 ≤ #(priorAgents v) := Finset.card_pos.mpr ⟨j, hjP⟩
      rw [hmid_prior j hjP, Set.Icc.coe_one, one_mul, hexp_prior j hjP,
        constImmunity_apply]
      exact tau_lt_inv_of_lt_talpha hn hτ_pos haτ ha1 hw1 hlt

/-- Exposure formula for an uninfected agent `i ∉ insert 0 (priorAgents v)` at `S_{k₁+1}` when
`#(priorAgents v) < talpha n τ a`. -/
private lemma viralExposure_k1_succ_uninfected {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n)
    (hlt : #(priorAgents v) < talpha n τ a) {i : Fin n}
    (hi : i ∉ insert (0 : Fin n) (priorAgents v)) :
    let k₁ := firstMoveTime v 0
    let S₁ := dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)
    viralExposure (completeGraph n) S₁ i =
      ((#(priorAgents v) : ℝ) + 1) /
        ((#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 2) * (a : ℝ) + 1) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr (by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith)) hτ
  obtain ⟨_, hmid_0, hmid_prior, hmid_out, _, _⟩ := step_k1_state_gt_tau hn hτ haτ ha1 hv
  have hI1 := infected_k1_succ_eq_insert_of_lt_talpha hn hτ haτ ha1 hv hlt
  have hsum_all := sum_univ_of_insert_prior a v
    (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (firstMoveTime v 0 + 1))
    (by simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_0)
    (fun k hk ↦ by simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_prior k hk)
    (fun j hj ↦ by simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_out j hj)
  dsimp only
  rw [viralExposure_completeGraph, hI1, Finset.erase_eq_of_notMem hi]
  have hnum : ∑ k ∈ insert (0 : Fin n) (priorAgents v),
      ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
        (firstMoveTime v 0 + 1)).action k : ℝ) = (#(priorAgents v) : ℝ) + 1 := by
    have h1 : ∀ k ∈ insert (0 : Fin n) (priorAgents v),
        ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
          (firstMoveTime v 0 + 1)).action k : ℝ) = 1 := fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hkP
      · rw [action_dvsp_succ_eq_dvspMidAt, hmid_0, Set.Icc.coe_one]
      · rw [action_dvsp_succ_eq_dvspMidAt, hmid_prior k hkP, Set.Icc.coe_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_insert_of_notMem (zero_notMem_priorAgents v), Nat.cast_add, Nat.cast_one]
  have hden : ∑ j ∈ Finset.univ.erase i,
      ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
        (firstMoveTime v 0 + 1)).action j : ℝ) =
      (#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 2) * (a : ℝ) + 1 := by
    have hs := Finset.add_sum_erase Finset.univ
      (fun j ↦ ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
        (firstMoveTime v 0 + 1)).action j : ℝ))
      (Finset.mem_univ i)
    have hi_act : ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
        (firstMoveTime v 0 + 1)).action i : ℝ) = (a : ℝ) := by
      rw [action_dvsp_succ_eq_dvspMidAt, hmid_out i hi]
    rw [hi_act] at hs
    linarith [hsum_all]
  rw [hnum, hden]

/-- Claim `\label{cl_1}` (`diseasepaper.tex:1708-1721`): when `#(priorAgents v) + 1 < balpha`
and `v (k₁ + 1) = i ∉ I(S_{k₁+1})`, agent `i` updates to `a_i(Ŝ_{k₁+1}) ≥ a`. -/
theorem action_dvspMidAt_k1_succ_ge_of_lt_balpha {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n)
    (hlt_α : #(priorAgents v) < talpha n τ a) (hlt_β : #(priorAgents v) + 1 < balpha n τ a)
    {i : Fin n} (hi : i ∉ insert (0 : Fin n) (priorAgents v))
    (hvi : v (firstMoveTime v 0 + 1) = i) :
    (a : ℝ) ≤
      ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
        (firstMoveTime v 0 + 1)).action i : ℝ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hI1 := infected_k1_succ_eq_insert_of_lt_talpha hn hτ haτ ha1 hv hlt_α
  have hri := viralExposure_k1_succ_uninfected hn hτ haτ ha1 hv hlt_α hi
  have hden_pos : 0 <
      (#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 2) * (a : ℝ) + 1 := by
    have h1 := super_denom_pos hn hτ_pos haτ ha1 (#(priorAgents v) + 1)
    push_cast at h1; linarith
  have hr_pos : 0 < viralExposure (completeGraph n)
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (firstMoveTime v 0 + 1))
        i := by
    rw [hri]; exact div_pos (by positivity) hden_pos
  have hrisk := risk_le_tau_of_lt_balpha hn hτ_pos haτ ha1 hlt_β
  have hle_div : (a : ℝ) ≤ τ / viralExposure (completeGraph n)
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (firstMoveTime v 0 + 1))
        i := by
    rw [le_div_iff₀ hr_pos, hri]
    refine hrisk.trans_eq' ?_
    ring
  rw [action_dvspMidAt, hvi, Function.update_self,
    coe_bestResponse_of_notMem_of_pos (hI1 ▸ hi) hr_pos hτ_pos.le, constImmunity_apply]
  exact le_min a.2.2 hle_div

/-- Repaired Claim `\label{cl_2}` (`diseasepaper.tex:1755-1766`):
when `balpha ≤ #(priorAgents v) + 1`, `#(priorAgents v) < n - 2`, and
`v (k₁ + 1) = i ∉ I(S_{k₁+1})`, `τ < a_i(Ŝ_{k₁+1}) < a`. -/
theorem action_dvspMidAt_k1_succ_between_of_lt_sub {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n)
    (hlt_α : #(priorAgents v) < talpha n τ a) (hle_β : balpha n τ a ≤ #(priorAgents v) + 1)
    (hw_lt : #(priorAgents v) < n - 2) {i : Fin n} (hi : i ∉ insert (0 : Fin n) (priorAgents v))
    (hvi : v (firstMoveTime v 0 + 1) = i) :
    τ < ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
          (firstMoveTime v 0 + 1)).action i : ℝ) ∧
      ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
          (firstMoveTime v 0 + 1)).action i : ℝ) < (a : ℝ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have ha_pos : 0 < (a : ℝ) := hτ_pos.trans haτ
  have hI1 := infected_k1_succ_eq_insert_of_lt_talpha hn hτ haτ ha1 hv hlt_α
  have hri := viralExposure_k1_succ_uninfected hn hτ haτ ha1 hv hlt_α hi
  have hden_pos : 0 <
      (#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 2) * (a : ℝ) + 1 := by
    have h1 := super_denom_pos hn hτ_pos haτ ha1 (#(priorAgents v) + 1)
    push_cast at h1; linarith
  have hr_pos : 0 < viralExposure (completeGraph n)
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (firstMoveTime v 0 + 1))
        i := by
    rw [hri]; exact div_pos (by positivity) hden_pos
  have hr_lt1 : viralExposure (completeGraph n)
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (firstMoveTime v 0 + 1)) i <
      1 := by
    rw [hri, div_lt_one hden_pos]
    have hw_le : ((#(priorAgents v) : ℝ) + 1) ≤ (n : ℝ) - 2 := by
      exact_mod_cast (by omega : #(priorAgents v) + 1 ≤ n - 2)
    nlinarith [mul_pos (sub_pos.mpr ha_lt1) ha_pos]
  have htau_lt : τ < τ / viralExposure (completeGraph n)
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (firstMoveTime v 0 + 1)) i :=
    (lt_div_iff₀ hr_pos).mpr (by nlinarith)
  have hdiv_lt_a : τ / viralExposure (completeGraph n)
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (firstMoveTime v 0 + 1)) i <
      (a : ℝ) := by
    rw [div_lt_iff₀ hr_pos, hri]
    have hlt := tau_lt_risk_of_balpha_le hn hτ_pos haτ ha1 hle_β
    refine hlt.trans_eq ?_
    ring
  rw [action_dvspMidAt, hvi, Function.update_self,
    coe_bestResponse_of_notMem_of_pos (hI1 ▸ hi) hr_pos hτ_pos.le, constImmunity_apply,
    min_eq_right (hdiv_lt_a.le.trans a.2.2)]
  exact ⟨htau_lt, hdiv_lt_a⟩

/-- Boundary counterexample to the unconditioned Claim `\label{cl_2}`
(`diseasepaper.tex:1755-1766`): at `(n, a, τ) = (5, 1 / 2, 1 / 4)`, `balpha = 2 ≤ 4 ≤ talpha = 4`,
and for any schedule with `#(priorAgents v) = 3 = n - 2` and `v (k₁ + 1) = i ∉ insert 0
(priorAgents v)`, we obtain `a_i(Ŝ_{k₁+1}) = τ` rather than `τ < a_i(Ŝ_{k₁+1}) < a`. -/
theorem counterexample_cl_2_boundary :
    let τ : ℝ := 1 / 4
    let a : unitInterval := ⟨1 / 2, by norm_num⟩
    let v : ℕ → Fin 5 := fun t ↦
      match t with
      | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 4
      | _ => ⟨t % 5, Nat.mod_lt _ (by decide)⟩
    v ∈ infiniteSchedules 5 ∧
      1 / ((5 : ℝ) - 1) ≤ τ ∧ τ < (a : ℝ) ∧ a ≠ 1 ∧
      talpha 5 τ a = 4 ∧ balpha 5 τ a = 2 ∧
      #(priorAgents v) = 3 ∧ balpha 5 τ a ≤ #(priorAgents v) + 1 ∧
      #(priorAgents v) < talpha 5 τ a ∧
      (4 : Fin 5) ∉ insert (0 : Fin 5) (priorAgents v) ∧
      v (firstMoveTime v 0 + 1) = 4 ∧
      ((dvspMidAt (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v
        (firstMoveTime v 0 + 1)).action 4 : ℝ) = τ := by
  intro τ a v
  have hv : v ∈ infiniteSchedules 5 := by
    rw [mem_infiniteSchedules_iff_forall_ge]; intro i t₀
    refine ⟨5 * (t₀ + 1) + i.1, by omega, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, 5 * (t₀ + 1) + i.1 = m + 5 := ⟨5 * (t₀ + 1) + i.1 - 5, by omega⟩
    rw [hm, show v (m + 5) = ⟨(m + 5) % 5, Nat.mod_lt _ (by decide)⟩ from rfl]
    ext; dsimp only; omega
  have h14 : (1 : ℝ) / ((5 : ℝ) - 1) ≤ τ := by norm_num [τ]
  have hτa : τ < (a : ℝ) := by norm_num [τ, a]
  have ha1 : a ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [a] at this
  have htα : talpha 5 τ a = 4 := by
    rw [talpha_def]
    have hv_calc : (1 - (((5 : ℕ) : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ))) = 4 := by
      norm_num [τ, a]
    rw [hv_calc]
    norm_num
  have hbα : balpha 5 τ a = 2 := by
    rw [balpha_def]
    have hv_calc : (((5 : ℕ) : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ))) = 4 / 3 := by
      norm_num [τ, a]
    rw [hv_calc]
    have hfl : Nat.floor (4 / 3 : ℝ) = 1 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
    rw [hfl]
  have hk1 : firstMoveTime v 0 = 3 := by
    rw [firstMoveTime_eq_iff hv]
    refine ⟨rfl, fun s hs ↦ ?_⟩
    interval_cases s <;> decide
  have hP : priorAgents v = ({1, 2, 3} : Finset (Fin 5)) := by
    rw [priorAgents_eq_image_Iio hv, hk1]
    decide
  have hcardP : #(priorAgents v) = 3 := by rw [hP]; decide
  have h4_not : (4 : Fin 5) ∉ insert (0 : Fin 5) (priorAgents v) := by rw [hP]; decide
  have hv4 : v (firstMoveTime v 0 + 1) = 4 := by rw [hk1]; rfl
  have hI1 :=
    infected_k1_succ_eq_insert_of_lt_talpha (by decide) h14 hτa ha1 hv (by rw [htα]; omega)
  have hr4 :=
    viralExposure_k1_succ_uninfected (by decide) h14 hτa ha1 hv (by rw [htα]; omega) h4_not
  have hr4_eq : viralExposure (completeGraph 5)
      (dvsp (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v (firstMoveTime v 0 + 1)) 4 =
      1 := by
    rw [hr4, hcardP]; norm_num [a]
  have hact4 : ((dvspMidAt (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v
      (firstMoveTime v 0 + 1)).action 4 : ℝ) = τ := by
    rw [action_dvspMidAt, hv4, Function.update_self,
      coe_bestResponse_of_notMem_of_pos (hI1 ▸ h4_not) (by rw [hr4_eq]; norm_num)
        (by norm_num [τ]),
      hr4_eq, constImmunity_apply, div_one, min_eq_right (by norm_num [τ])]
  refine ⟨hv, h14, hτa, ha1, htα, hbα, hcardP, by omega, by omega, h4_not, hv4, hact4⟩

private lemma step_k1_add_two_of_lt_sub {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n)
    (htα : #(priorAgents v) < talpha n τ a)
    (hbα : balpha n τ a ≤ #(priorAgents v) + 1)
    (hw_lt : #(priorAgents v) < n - 2)
    (hv1 : v (firstMoveTime v 0 + 1) ∉ insert (0 : Fin n) (priorAgents v)) :
    let k₁ := firstMoveTime v 0
    let i := v (k₁ + 1)
    (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)).infected =
      Finset.univ.erase i ∧
      τ < ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)).action i :
        ℝ) ∧
      (∀ k ≠ i, 0 < ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
        (k₁ + 2)).action k : ℝ)) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have ha_pos : 0 < (a : ℝ) := hτ_pos.trans haτ
  let k₁ := firstMoveTime v 0
  set i := v (k₁ + 1) with hi_def
  obtain ⟨_, hmid_0, hmid_prior, hmid_out, _, _⟩ := step_k1_state_gt_tau hn hτ haτ ha1 hv
  have hI1 := infected_k1_succ_eq_insert_of_lt_talpha hn hτ haτ ha1 hv htα
  have hmid1_in : ∀ k ∈ insert (0 : Fin n) (priorAgents v),
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)).action k =
        1 := by
    intro k hk
    have hki : k ≠ i := fun h ↦ hv1 (h ▸ hk)
    rw [action_dvspMidAt, ← hi_def, Function.update_of_ne hki, action_dvsp_succ_eq_dvspMidAt]
    exact (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ hmid_0) (hmid_prior k)
  obtain ⟨htau_lt, hact_lt⟩ :=
    action_dvspMidAt_k1_succ_between_of_lt_sub hn hτ haτ ha1 hv htα hbα hw_lt hv1 rfl
  have hmid1_out : ∀ j ∉ insert (0 : Fin n) (priorAgents v), j ≠ i →
      (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)).action j =
        a := by
    intro j hj hji
    rw [action_dvspMidAt, ← hi_def, Function.update_of_ne hji, action_dvsp_succ_eq_dvspMidAt,
      hmid_out j hj]
  have hsum_mid1 : ∑ m : Fin n,
      ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
        (k₁ + 1)).action m : ℝ) ≤
      (#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) + 1 := by
    have hle_pt : ∀ m : Fin n,
        ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
          (k₁ + 1)).action m : ℝ) ≤
        ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
          (k₁ + 1)).action m : ℝ) := by
      intro m
      by_cases hmi : m = i
      · subst hmi
        rw [action_dvsp_succ_eq_dvspMidAt, hmid_out i hv1]
        exact hact_lt.le
      · rw [action_dvspMidAt, ← hi_def, Function.update_of_ne hmi]
    refine (Finset.sum_le_sum fun m _ ↦ hle_pt m).trans_eq ?_
    exact sum_univ_of_insert_prior a v _
      (by simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_0)
      (fun k hk ↦ by simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_prior k hk)
      (fun j hj ↦ by simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_out j hj)
  have hI2 :
      (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)).infected =
        Finset.univ.erase i := by
    ext j
    rw [infected_dvsp_succ, hI1, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun hj ↦ hj.elim (fun hj1 ↦ ⟨fun h ↦ hv1 (h ▸ hj1), Finset.mem_univ _⟩)
      fun ⟨_, hlt⟩ ↦ ⟨fun hji ↦ ?_, Finset.mem_univ _⟩, fun ⟨hji, _⟩ ↦ ?_⟩
    · subst hji
      have hnot := notMem_infected_succ_of_move (t := k₁ + 1) (hI1 ▸ hv1) hi_def.symm
        (fun _ _ ↦ completeGraph_nonneg _ _) hτ_pos.le
      rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter] at hnot
      exact hnot (Or.inr ⟨Finset.mem_univ _, hlt⟩)
    · by_cases hj1 : j ∈ insert (0 : Fin n) (priorAgents v)
      · exact Or.inl hj1
      · right
        refine ⟨Finset.mem_univ j, ?_⟩
        rw [hmid1_out j hj1 hji, viralExposure_completeGraph, infected_dvspMidAt, hI1]
        have h1 : ∀ k ∈ insert (0 : Fin n) (priorAgents v),
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
              (k₁ + 1)).action k : ℝ) = 1 := fun k hk ↦ by
          rw [hmid1_in k hk, Set.Icc.coe_one]
        have hnum : ∑ k ∈ (insert (0 : Fin n) (priorAgents v)).erase j,
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
              (k₁ + 1)).action k : ℝ) = (#(priorAgents v) : ℝ) + 1 := by
          rw [Finset.erase_eq_of_notMem hj1, Finset.sum_congr rfl h1, Finset.sum_const,
            nsmul_eq_mul, mul_one, Finset.card_insert_of_notMem (zero_notMem_priorAgents v),
            Nat.cast_add, Nat.cast_one]
        have hden_pos : 0 < ∑ m ∈ Finset.univ.erase j,
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
              (k₁ + 1)).action m : ℝ) := by
          have h0_mem : (0 : Fin n) ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨fun h ↦ hj1 (h ▸ Finset.mem_insert_self 0 _), Finset.mem_univ _⟩
          exact lt_of_lt_of_le zero_lt_one (Finset.single_le_sum (fun m _ ↦
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
              (k₁ + 1)).action m).2.1) h0_mem |>.trans_eq' (by simp [hmid1_in 0
                (Finset.mem_insert_self 0 _)]))
        have hden_le : ∑ m ∈ Finset.univ.erase j,
            ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
              (k₁ + 1)).action m : ℝ) ≤
            ((#(priorAgents v) : ℝ) + 1) * (1 - (a : ℝ)) + ((n : ℝ) - 1) * (a : ℝ) := by
          have hs := Finset.add_sum_erase Finset.univ
            (fun m ↦ ((dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
              (k₁ + 1)).action m : ℝ))
            (Finset.mem_univ j)
          rw [hmid1_out j hj1 hji] at hs
          linarith
        rw [hnum, constImmunity_apply, mul_div_assoc']
        exact (tau_lt_risk_of_balpha_le hn hτ_pos haτ ha1 hbα).trans_le
          (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
  refine ⟨hI2, ?_, fun k hk ↦ ?_⟩
  · rw [action_dvsp_succ_eq_dvspMidAt]
    exact htau_lt
  rw [action_dvsp_succ_eq_dvspMidAt]
  by_cases hk1 : k ∈ insert (0 : Fin n) (priorAgents v)
  · rw [hmid1_in k hk1, Set.Icc.coe_one]; exact zero_lt_one
  · rw [hmid1_out k hk1 hk]; exact ha_pos

/-- Complete deterministic classification of `dvspLimInfected` in the regime
`1 / (n - 1) ≤ τ < a < 1`. -/
theorem dvspLimInfected_initialAction_gt_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) :
    let k₁ := firstMoveTime v 0
    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v =
      if talpha n τ a ≤ #(priorAgents v) then {0}
      else if #(priorAgents v) + 1 < balpha n τ a then insert 0 (priorAgents v)
      else if v (k₁ + 1) ∈ insert (0 : Fin n) (priorAgents v) then Finset.univ
      else if #(priorAgents v) = n - 2 ∨ v (k₁ + 2) = v (k₁ + 1) then
        Finset.univ.erase (v (k₁ + 1))
      else Finset.univ := by
  intro k₁
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hg : ∀ p q : Fin n, p ≠ q → 0 ≤ completeGraph n p q := fun p q _ ↦ completeGraph_nonneg p q
  have hτc : ∀ i : Fin n, 0 ≤ constImmunity n τ i := fun _ ↦ hτ_pos.le
  obtain ⟨hIk₁, hmid_0, hmid_prior, hmid_out, hexp_prior, hrisk_out⟩ :=
    step_k1_state_gt_tau hn hτ haτ ha1 hv
  split_ifs with htα hbα hv1 hsub
  · have hinv_le := inv_le_tau_of_talpha_le hn hτ_pos haτ ha1 htα
    have hIk₁_succ :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)).infected =
          {0} := by
      refine Finset.Subset.antisymm (fun j hj ↦ ?_)
        (hIk₁.symm ▸ infected_subset_infected_succ (completeGraph n) (constImmunity n τ)
          (initialState n a) v k₁)
      rw [infected_dvsp_succ, hIk₁, Finset.mem_union, Finset.mem_filter] at hj
      refine hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj0 ↦ ?_
      by_cases hjP : j ∈ priorAgents v
      · rw [hmid_prior j hjP, Set.Icc.coe_one, one_mul, hexp_prior j hjP,
          constImmunity_apply] at hlt
        exact hlt.not_ge hinv_le
      · exact hlt.not_ge
          (by simpa using hrisk_out j (by simp [Finset.notMem_singleton.mp hj0, hjP]))
    have habs : IsInfectedAbsorbing (completeGraph n) (constImmunity n τ)
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)) := by
      refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hIk₁_succ, Finset.mem_singleton] at hk; subst hk
        simpa [action_dvsp_succ_eq_dvspMidAt] using hmid_0
      · have hj0 : j ≠ 0 := fun h0 ↦ hj (by rw [hIk₁_succ, h0, Finset.mem_singleton])
        have hmid_eq := dvspMidAt_eq_dvsp_succ_of_infected_eq (hIk₁.trans hIk₁_succ.symm)
        rw [hmid_eq] at hmid_prior
        rw [hmid_eq] at hexp_prior
        rw [hmid_eq] at hrisk_out
        by_cases hjP : j ∈ priorAgents v
        · rw [hmid_prior j hjP, Set.Icc.coe_one, one_mul, hexp_prior j hjP,
            constImmunity_apply]
          exact hinv_le
        · exact hrisk_out j (by simp [hj0, hjP])
    exact (dvspLimInfected_eq_of_isInfectedAbsorbing habs hg hτc).2.trans hIk₁_succ
  · push Not at htα
    have hI1 := infected_k1_succ_eq_insert_of_lt_talpha hn hτ haτ ha1 hv htα
    have hden_pos : 0 <
        (#(priorAgents v) : ℝ) * (1 - (a : ℝ)) + ((n : ℝ) - 2) * (a : ℝ) + 1 := by
      have h1 := super_denom_pos hn hτ_pos haτ ha1 (#(priorAgents v) + 1)
      push_cast at h1; linarith
    have habs : IsInfectedAbsorbing (completeGraph n) (constImmunity n τ)
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)) := by
      refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hI1, Finset.mem_insert] at hk
        rw [action_dvsp_succ_eq_dvspMidAt]
        exact hk.elim (fun h ↦ h ▸ hmid_0) (hmid_prior k)
      · rw [hI1] at hj
        rw [action_dvsp_succ_eq_dvspMidAt, hmid_out j hj,
          viralExposure_k1_succ_uninfected hn hτ haτ ha1 hv htα hj, constImmunity_apply]
        have hrisk := risk_le_tau_of_lt_balpha hn hτ_pos haτ ha1 hbα
        refine hrisk.trans_eq' ?_; ring
    exact (dvspLimInfected_eq_of_isInfectedAbsorbing habs hg hτc).2.trans hI1
  · push Not at htα hbα
    have hI1 := infected_k1_succ_eq_insert_of_lt_talpha hn hτ haτ ha1 hv htα
    have hI2 :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)).infected =
          Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
      by_cases hj1 : j ∈ insert (0 : Fin n) (priorAgents v)
      · exact infected_subset_infected_succ _ _ _ _ _ (hI1 ▸ hj1)
      · rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter]
        right; refine ⟨Finset.mem_univ j, ?_⟩
        have hmid1_eq : dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
            (k₁ + 1) =
            dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1) := by
          refine EpidemicState.ext rfl ?_
          rw [action_dvspMidAt]
          have h1 : (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
              (k₁ + 1)).action (v (k₁ + 1)) = 1 := by
            rw [action_dvsp_succ_eq_dvspMidAt]
            rcases Finset.mem_insert.mp hv1 with h0 | hP
            · rw [h0, hmid_0]
            · exact hmid_prior _ hP
          rw [bestResponse_of_mem_infected (hI1 ▸ hv1), ← h1, Function.update_eq_self]
        rw [hmid1_eq, action_dvsp_succ_eq_dvspMidAt, hmid_out j hj1,
          viralExposure_k1_succ_uninfected hn hτ haτ ha1 hv htα hj1, constImmunity_apply]
        have hrisk := tau_lt_risk_of_balpha_le hn hτ_pos haτ ha1 hbα
        refine hrisk.trans_eq ?_; ring
    exact Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_dvspLimInfected_iff.mpr ⟨k₁ + 2, hI2 ▸ Finset.mem_univ j⟩
  · push Not at htα hbα
    have htα_le := talpha_le_sub hn hτ ha1
    have hw_le : #(priorAgents v) ≤ n - 2 := by omega
    have hI1 := infected_k1_succ_eq_insert_of_lt_talpha hn hτ haτ ha1 hv htα
    set i := v (k₁ + 1) with hi_def
    have hi_not : i ∉ insert (0 : Fin n) (priorAgents v) := hv1
    have hmid1_in : ∀ k ∈ insert (0 : Fin n) (priorAgents v),
        (dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v
          (k₁ + 1)).action k = 1 := by
      intro k hk
      have hki : k ≠ i := fun h ↦ hi_not (h ▸ hk)
      rw [action_dvspMidAt, ← hi_def, Function.update_of_ne hki, action_dvsp_succ_eq_dvspMidAt]
      exact (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ hmid_0) (hmid_prior k)
    by_cases hw_eq : #(priorAgents v) = n - 2
    · have huniv_er : insert (0 : Fin n) (priorAgents v) = Finset.univ.erase i := by
        refine Finset.eq_of_subset_of_card_le (fun k hk ↦ Finset.mem_erase.mpr
          ⟨fun hki ↦ hi_not (hki ▸ hk), Finset.mem_univ k⟩) ?_
        rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      have hI2 :
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)).infected =
            Finset.univ.erase i := by
        refine Finset.Subset.antisymm (fun j hj ↦ ?_)
          (by rw [← huniv_er, ← hI1]; exact infected_subset_infected_succ _ _ _ _ _)
        by_cases hji : j = i
        · subst hji
          exact absurd hj (notMem_infected_succ_of_move (t := k₁ + 1) (hI1 ▸ hi_not) hi_def.symm
            (fun _ _ ↦ completeGraph_nonneg _ _) hτ_pos.le)
        · exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hri1 : viralExposure (completeGraph n)
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 1)) i = 1 := by
        rw [viralExposure_k1_succ_uninfected hn hτ haτ ha1 hv htα hi_not, hw_eq,
          Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
        have hden : (((n : ℝ) - 2) * (1 - (a : ℝ)) + ((n : ℝ) - 2) * (a : ℝ) + 1) =
            (n : ℝ) - 1 := by ring
        have hnum : ((n : ℝ) - 2) + 1 = (n : ℝ) - 1 := by ring
        rw [hden, hnum, div_self hn1_pos.ne']
      have hone : ∀ k ∈ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
          (k₁ + 2)).infected,
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)).action k =
            1 := by
        intro k hk
        rw [hI2, Finset.mem_erase] at hk
        rw [action_dvsp_succ_eq_dvspMidAt]
        exact hmid1_in k (huniv_er ▸ Finset.mem_erase.mpr hk)
      have hle_tau : ∀ j ∉ (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
          (k₁ + 2)).infected,
          ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)).action j :
            ℝ) ≤ constImmunity n τ j := by
        intro j hj
        have hji : j = i := by
          by_contra hne; exact hj (hI2 ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst hji
        rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, ← hi_def, Function.update_self,
          coe_bestResponse_of_notMem_of_pos (hI1 ▸ hi_not) (by rw [hri1]; norm_num) hτ_pos.le,
          hri1, constImmunity_apply, div_one, min_eq_right (ha_lt1.le.trans' haτ.le)]
      exact (dvspLimInfected_eq_of_action_one_and_le_tau hone hle_tau hg hτc).trans hI2
    · have hv2 : v (k₁ + 2) = i := hsub.resolve_left hw_eq
      have hw_lt : #(priorAgents v) < n - 2 := lt_of_le_of_ne hw_le hw_eq
      obtain ⟨hI2, htau_lt, hpos2⟩ :=
        step_k1_add_two_of_lt_sub hn hτ haτ ha1 hv htα hbα hw_lt hi_not
      let S2 := dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)
      have hr2_i : viralExposure (completeGraph n) S2 i = 1 := by
        rw [viralExposure_completeGraph, hI2, Finset.erase_eq_of_notMem (Finset.notMem_erase i _)]
        obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega : 0 < #(Finset.univ.erase i))
        have hden_pos : 0 < ∑ k ∈ Finset.univ.erase i, (S2.action k : ℝ) :=
          Finset.sum_pos' (fun k _ ↦ (S2.action k).2.1)
            ⟨k₀, hk₀, hpos2 k₀ (Finset.mem_erase.mp hk₀).1⟩
        exact div_self hden_pos.ne'
      have hI3 :
          (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 3)).infected =
            Finset.univ.erase i := by
        refine Finset.Subset.antisymm (fun j hj ↦ ?_)
          (by rw [← hI2]; exact infected_subset_infected_succ _ _ _ _ _)
        by_cases hji : j = i
        · subst hji
          exact absurd hj (notMem_infected_succ_of_move (t := k₁ + 2)
            (by rw [hI2]; exact Finset.notMem_erase i _) hv2
            (fun _ _ ↦ completeGraph_nonneg _ _) hτ_pos.le)
        · exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
      have ha3_i : ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
          (k₁ + 3)).action i : ℝ) = τ := by
        rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hv2, Function.update_self,
          coe_bestResponse_of_notMem_of_pos (by rw [hI2]; exact Finset.notMem_erase i _)
            (by rw [hr2_i]; exact zero_lt_one) hτ_pos.le,
          hr2_i, constImmunity_apply, div_one, min_eq_right (haτ.le.trans a.2.2)]
      have hpos3 : ∀ k ≠ i, 0 < ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v
          (k₁ + 3)).action k : ℝ) := by
        intro k hk
        rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hv2, Function.update_of_ne hk]
        exact hpos2 k hk
      exact (dvspLimInfected_eq_erase_of_action_tau_and_pos hn hτ_pos (haτ.le.trans a.2.2)
        hI3 ha3_i hpos3).2
  · push Not at htα hbα hsub
    obtain ⟨hw_ne, hv2⟩ := hsub
    have htα_le := talpha_le_sub hn hτ ha1
    have hw_lt : #(priorAgents v) < n - 2 := by omega
    obtain ⟨hI2, htau_lt, hpos2⟩ :=
      step_k1_add_two_of_lt_sub hn hτ haτ ha1 hv htα hbα hw_lt hv1
    let Smid2 := dvspMidAt (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)
    let i := v (k₁ + 1)
    have hSmid2_i : (Smid2.action i : ℝ) =
        ((dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 2)).action i :
          ℝ) := by
      dsimp only [Smid2]
      rw [action_dvspMidAt, Function.update_of_ne (Ne.symm hv2)]
    have hSmid2_pos : ∀ k ≠ i, 0 < (Smid2.action k : ℝ) := by
      intro k hk
      dsimp only [Smid2]
      rw [action_dvspMidAt]
      by_cases hvk : v (k₁ + 2) = k
      · rw [hvk, Function.update_self, bestResponse_of_mem_infected
          (by rw [hI2]; exact Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩), Set.Icc.coe_one]
        exact zero_lt_one
      · rw [Function.update_of_ne (Ne.symm hvk)]
        exact hpos2 k hk
    have hrSmid2 : viralExposure (completeGraph n) Smid2 i = 1 := by
      rw [viralExposure_completeGraph, infected_dvspMidAt, hI2,
        Finset.erase_eq_of_notMem (Finset.notMem_erase i _)]
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega : 0 < #(Finset.univ.erase i))
      have hden_pos : 0 < ∑ k ∈ Finset.univ.erase i, (Smid2.action k : ℝ) :=
        Finset.sum_pos' (fun k _ ↦ (Smid2.action k).2.1)
          ⟨k₀, hk₀, hSmid2_pos k₀ (Finset.mem_erase.mp hk₀).1⟩
      exact div_self hden_pos.ne'
    have hi_in3 : i ∈
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 3)).infected := by
      rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter]
      right
      refine ⟨Finset.mem_univ i, ?_⟩
      change constImmunity n τ i < (Smid2.action i : ℝ) * viralExposure (completeGraph n) Smid2 i
      rw [hSmid2_i, hrSmid2, mul_one, constImmunity_apply]
      exact htau_lt
    have hI3 :
        (dvsp (completeGraph n) (constImmunity n τ) (initialState n a) v (k₁ + 3)).infected =
          Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
      by_cases hji : j = i
      · exact hji ▸ hi_in3
      · exact infected_subset_infected_succ _ _ _ _ _
          (hI2 ▸ Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    exact Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_dvspLimInfected_iff.mpr ⟨k₁ + 3, hI3 ▸ Finset.mem_univ j⟩

end SupercriticalDynamics

end Papers.arxiv_2303_09771
