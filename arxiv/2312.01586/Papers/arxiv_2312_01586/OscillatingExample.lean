module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Zhihui Yu, Peter W. Glynn, "On the
   Maximization of Long-Run Reward CVaR for Markov Decision Processes", arXiv:2312.01586,
   https://arxiv.org/abs/2312.01586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01586.Defs

import PaperLib.Order.Filter.LiminfLimsup

/-!
# Oscillating Markov Policy Without Well-Defined Long-Run CVaR

Formalizes the two-state, two-action oscillating Markov policy example of Xia–Yu–Glynn (*On the
Maximization of Long-Run Reward CVaR for Markov Decision Processes*, `arXiv:2312.01586v1`),
demonstrating under standard Lean axioms that the finite-horizon Cesàro CVaR limit need not exist
for non-stationary Markov (and hence history-dependent) policies, motivating `cvarUpper` and
`cvarLower`.

## Main declarations

* `Papers.«arxiv-2312.01586».exam1MDP`, `Papers.«arxiv-2312.01586».exam1Epoch`,
  `Papers.«arxiv-2312.01586».exam1EpochIdx`, `Papers.«arxiv-2312.01586».exam1State`,
  `Papers.«arxiv-2312.01586».exam1Policy`, `Papers.«arxiv-2312.01586».stepDist_exam1_apply`,
  `Papers.«arxiv-2312.01586».sum_stepDist_exam1_even_epoch`,
  `Papers.«arxiv-2312.01586».sum_stepDist_exam1_odd_epoch`.
* `Papers.«arxiv-2312.01586».cvarStep_exam1_even_epoch`,
  `Papers.«arxiv-2312.01586».cvarStep_exam1_odd_epoch`,
  `Papers.«arxiv-2312.01586».sum_cvarStep_exam1Epoch`,
  `Papers.«arxiv-2312.01586».cesaroCVaR_exam1Epoch_even`,
  `Papers.«arxiv-2312.01586».cesaroCVaR_exam1Epoch_odd`,
  `Papers.«arxiv-2312.01586».monotoneOn_cesaroCVaR_exam1_even_epoch`,
  `Papers.«arxiv-2312.01586».antitoneOn_cesaroCVaR_exam1_odd_epoch`.
* `Papers.«arxiv-2312.01586».cvarUpper_exam1`, `Papers.«arxiv-2312.01586».cvarUpper_exam1_ne_two`,
  `Papers.«arxiv-2312.01586».cvarLower_exam1`,
  `Papers.«arxiv-2312.01586».cvarLower_exam1_ne_neg_two`,
  `Papers.«arxiv-2312.01586».not_hasLongRunCVaR_exam1`.

## Source correspondence

* Section 6 (`\label{sec:exp}`), Example 1 (`\label{exam1}`): `exam1MDP`, `exam1Epoch`,
  `exam1Policy`, `cvarStep_exam1_even_epoch`, `cvarStep_exam1_odd_epoch`, `cvarUpper_exam1`,
  `cvarLower_exam1`, `not_hasLongRunCVaR_exam1`.
* Section 2.3 (`\label{sec:lr_cvr}`), Remark 1: existence of Markov/history-dependent policies
  outside $\hat{\mathbb{U}}$ (`not_hasLongRunCVaR_exam1`).

## Formalization notes

In `arXiv:2312.01586v1` (`Max_CVaR_v17.tex`, Section 6, Example 1 `\label{exam1}`, lines
1430–1451), for the Markov policy $u$ remaining in $s_1$ (reward $+2$) and $s_2$ (reward $-2$)
for alternating durations $1, 3, 3^2, 3^3, \dots$, the cumulative step-CVaR partial sum at epoch
boundary $T_m = (3^m - 1) / 2$ equals $\sum_{k=0}^{m-1} 2(-3)^k = (1 - (-3)^m) / 2$. Consequently,
$S_{2n} / T_{2n} = -1$ for all $n \ge 1$ and $S_{2n+1} / T_{2n+1} = (3^{2n+1} + 1) /
(3^{2n+1} - 1) \to 1$, with monotone interpolation across each epoch, giving
$\mathrm{CVaR}_+^u(s_1) = 1$ and $\mathrm{CVaR}_-^u(s_1) = -1$ (`cvarUpper_exam1`,
`cvarLower_exam1`, `cvarUpper_exam1_ne_two`, `cvarLower_exam1_ne_neg_two`) rather than the
displayed values $2$ and $-2$ in line 1450 (compare Puterman 1994, Example 8.1.1, where $\pm 1$
rewards with $3^k$ epochs yield $\pm 1/2$). Because $1 \neq -1$, the qualitative conclusion of
Example 1 that the Cesàro CVaR limit fails to exist (`not_hasLongRunCVaR_exam1`) holds unchanged.
-/

public section

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_01586

/-- Two-state, two-action finite MDP on `Fin 2` where state `0` yields reward `2`, state `1`
yields reward `-2`, action `0` transitions deterministically to state `0`, and action `1`
transitions deterministically to state `1`. -/
def exam1MDP : FiniteAdmMDP (Fin 2) (Fin 2) where
  adm _ := Finset.univ
  adm_nonempty _ := ⟨0, Finset.mem_univ 0⟩
  P _ a s' := if s' = a then 1 else 0
  P_nonneg _ _ _ _ := by split_ifs <;> norm_num
  P_sum_eq_one _ a _ := by rw [Fin.sum_univ_two]; fin_cases a <;> simp
  r s _ := if s = 0 then 2 else -2

/-- Every action in `Fin 2` is admissible at every state of `exam1MDP`. -/
@[simp, grind =] lemma exam1MDP_adm (s : Fin 2) : exam1MDP.adm s = Finset.univ := by rfl

/-- Transition probability formula for `exam1MDP`. -/
@[simp, grind =] lemma exam1MDP_P (s a s' : Fin 2) :
    exam1MDP.P s a s' = if s' = a then 1 else 0 := by rfl

/-- One-step reward formula for `exam1MDP`. -/
@[simp, grind =] lemma exam1MDP_r (s a : Fin 2) : exam1MDP.r s a = if s = 0 then 2 else -2 := by
  rfl

/-- Extended transition kernel of `exam1MDP`. -/
lemma exam1MDP_extKernel (s a s' : Fin 2) :
    exam1MDP.extKernel s a s' = if s' = a then 1 else 0 := by
  rw [exam1MDP.extKernel_of_mem (by simp), exam1MDP_P]

/-- Cumulative epoch boundary `(3 ^ n - 1) / 2` of the alternating `3 ^ k`-duration schedule. -/
def exam1Epoch (n : ℕ) : ℕ := (3 ^ n - 1) / 2

/-- Definitional formula for `exam1Epoch`. -/
lemma exam1Epoch_def (n : ℕ) : exam1Epoch n = (3 ^ n - 1) / 2 := by rfl

/-- Initial epoch boundary `exam1Epoch 0 = 0`. -/
@[simp, grind =] lemma exam1Epoch_zero : exam1Epoch 0 = 0 := by rfl

/-- Exact integer identity `2 * exam1Epoch n + 1 = 3 ^ n`. -/
theorem two_mul_exam1Epoch_add_one (n : ℕ) : 2 * exam1Epoch n + 1 = 3 ^ n := by
  rw [exam1Epoch_def]
  have hodd : (3 ^ n - 1) % 2 = 0 := by
    induction n with
    | zero => rfl
    | succ k ih => have := Nat.one_le_pow k 3 (by decide); rw [pow_succ]; omega
  have := Nat.one_le_pow n 3 (by decide); omega

/-- Recurrence `exam1Epoch (n + 1) = exam1Epoch n + 3 ^ n` showing duration `3 ^ n`. -/
theorem exam1Epoch_succ (n : ℕ) : exam1Epoch (n + 1) = exam1Epoch n + 3 ^ n := by
  have := two_mul_exam1Epoch_add_one n; have h2 := two_mul_exam1Epoch_add_one (n + 1)
  rw [pow_succ] at h2; omega

/-- The epoch boundary sequence `exam1Epoch` is strictly increasing. -/
theorem strictMono_exam1Epoch : StrictMono exam1Epoch :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [exam1Epoch_succ]; exact Nat.lt_add_of_pos_right (by positivity)

/-- Positive epoch index implies positive epoch boundary `0 < exam1Epoch n`. -/
lemma exam1Epoch_pos {n : ℕ} (hn : 1 ≤ n) : 0 < exam1Epoch n := by
  simpa using strictMono_exam1Epoch hn

/-- Real-cast closed form `(exam1Epoch n : ℝ) = ((3 : ℝ) ^ n - 1) / 2`. -/
lemma cast_exam1Epoch (n : ℕ) : (exam1Epoch n : ℝ) = ((3 : ℝ) ^ n - 1) / 2 := by
  have h : (2 * exam1Epoch n + 1 : ℝ) = (3 : ℝ) ^ n := by
    exact_mod_cast two_mul_exam1Epoch_add_one n
  linarith

private lemma exists_lt_exam1Epoch_succ (t : ℕ) : ∃ m : ℕ, t < exam1Epoch (m + 1) :=
  ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (strictMono_exam1Epoch.id_le (t + 1))⟩

/-- Unique epoch index `m` such that `exam1Epoch m ≤ t < exam1Epoch (m + 1)`. -/
def exam1EpochIdx (t : ℕ) : ℕ := Nat.find (exists_lt_exam1Epoch_succ t)

/-- Lower epoch bound `exam1Epoch (exam1EpochIdx t) ≤ t`. -/
lemma exam1Epoch_exam1EpochIdx_le (t : ℕ) : exam1Epoch (exam1EpochIdx t) ≤ t := by
  rcases eq_zero_or_pos (exam1EpochIdx t) with h0 | hpos
  · simp [h0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : k < exam1EpochIdx t := by omega
    rw [hk]; exact Nat.not_lt.mp (Nat.find_min (exists_lt_exam1Epoch_succ t) hlt)

/-- Upper epoch bound `t < exam1Epoch (exam1EpochIdx t + 1)`. -/
lemma lt_exam1Epoch_exam1EpochIdx_succ (t : ℕ) : t < exam1Epoch (exam1EpochIdx t + 1) :=
  Nat.find_spec (exists_lt_exam1Epoch_succ t)

/-- Characterization of `exam1EpochIdx t` as the unique epoch interval containing `t`. -/
theorem exam1EpochIdx_eq_iff {t m : ℕ} :
    exam1EpochIdx t = m ↔ exam1Epoch m ≤ t ∧ t < exam1Epoch (m + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨exam1Epoch_exam1EpochIdx_le t, lt_exam1Epoch_exam1EpochIdx_succ t⟩, ?_⟩
  rintro ⟨hlo, hhi⟩
  rcases lt_or_eq_of_le (show exam1EpochIdx t ≤ m from Nat.find_le hhi) with hlt | heq
  · exact absurd (lt_of_lt_of_le (lt_exam1Epoch_exam1EpochIdx_succ t)
      (strictMono_exam1Epoch.monotone (Nat.succ_le_of_lt hlt))) (not_lt.mpr hlo)
  · exact heq

/-- Target state at stage `t` (`0` on even epochs, `1` on odd epochs). -/
def exam1State (t : ℕ) : Fin 2 := if exam1EpochIdx t % 2 = 0 then 0 else 1

/-- Definitional equality for `exam1State`. -/
lemma exam1State_def (t : ℕ) : exam1State t = if exam1EpochIdx t % 2 = 0 then 0 else 1 := by rfl

/-- At stage `0`, the scheduled state is `0`. -/
@[simp, grind =] lemma exam1State_zero : exam1State 0 = 0 := by
  have h0 : exam1EpochIdx 0 = 0 := exam1EpochIdx_eq_iff.mpr ⟨by simp, by simp [exam1Epoch_def]⟩
  simp [exam1State_def, h0]

/-- Value of `exam1State t` when `t` lies in `[exam1Epoch m, exam1Epoch (m + 1))`. -/
lemma exam1State_of_mem_epoch {m t : ℕ} (hlo : exam1Epoch m ≤ t) (hhi : t < exam1Epoch (m + 1)) :
    exam1State t = if m % 2 = 0 then 0 else 1 := by
  rw [exam1State_def, exam1EpochIdx_eq_iff.mpr ⟨hlo, hhi⟩]

/-- Oscillating Markov policy on `exam1MDP` transitioning to `exam1State (t + 1)` at stage `t`,
remaining in state `0` for `1` period, moving to state `1` for `3` periods, returning to state
`0` for `3 ^ 2` periods, and alternating for `3 ^ k` periods thereafter. -/
def exam1Policy : MarkovPolicy exam1MDP where
  act t _ a := if a = exam1State (t + 1) then 1 else 0
  nonneg _ _ _ := by split_ifs <;> norm_num
  zero_of_notMem _ _ _ ha := absurd (by simp) ha
  sum_eq_one t _ := by
    rw [exam1MDP_adm, Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨exam1State (t + 1), rfl⟩ with h | h <;> simp [h]

/-- Action probability formula for `exam1Policy`. -/
@[simp, grind =] lemma exam1Policy_act (t : ℕ) (s a : Fin 2) :
    exam1Policy.act t s a = if a = exam1State (t + 1) then 1 else 0 := by rfl

private lemma stepDist_exam1_factor (t : ℕ) (i a : Fin 2) :
    stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t (i, a) =
      (∑ b : Fin 2, stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t (i, b)) *
        exam1Policy.act t i a := by
  cases t with
  | zero =>
    by_cases hi : i = 0
    · subst hi
      have h1 : ∑ b : Fin 2, stepDist exam1MDP 0 exam1Policy.toHistoryPolicy 0 (0, b) = 1 := by
        have := exam1Policy.sum_univ_eq_one 0 0
        simp_rw [stepDist_zero, exam1Policy.toHistoryPolicy_act]
        simpa only [↓reduceIte] using this
      rw [h1, one_mul, stepDist_zero, exam1Policy.toHistoryPolicy_act]; simp
    · have h0 : ∑ b : Fin 2, stepDist exam1MDP 0 exam1Policy.toHistoryPolicy 0 (i, b) = 0 := by
        simp [stepDist_zero, hi]
      rw [h0, zero_mul, stepDist_zero]; simp [hi]
  | succ m => exact stepDist_succ_of_markov exam1MDP 0 exam1Policy m i a

/-- Exact marginal state occupancy of `exam1Policy` starting from state `0` at every stage `t`. -/
theorem sum_stepDist_exam1_eq (t : ℕ) (j : Fin 2) :
    ∑ a : Fin 2, stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t (j, a) =
      if j = exam1State t then 1 else 0 := by
  cases t with
  | zero =>
    simp_rw [stepDist_zero, exam1Policy.toHistoryPolicy_act]; rw [exam1State_zero]
    by_cases hj : j = 0
    · subst hj; have := exam1Policy.sum_univ_eq_one 0 0; simp only [exam1Policy_act] at this ⊢
      exact this
    · simp [hj]
  | succ k =>
    rw [stepDist_fst_succ]
    have hterm : ∀ p : Fin 2 × Fin 2,
        stepDist exam1MDP 0 exam1Policy.toHistoryPolicy k p * exam1MDP.extKernel p.1 p.2 j =
          stepDist exam1MDP 0 exam1Policy.toHistoryPolicy k p *
            (if j = exam1State (k + 1) then 1 else 0) := by
      rintro ⟨i, a⟩; rw [exam1MDP_extKernel]
      by_cases ha : a = exam1State (k + 1)
      · rw [ha]
      · rw [stepDist_exam1_factor k i a, exam1Policy_act,
          ite_eq_right_iff.mpr fun h ↦ absurd h ha, mul_zero, zero_mul, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul,
      (isProbDist_stepDist exam1MDP 0 exam1Policy.toHistoryPolicy k).sum_eq_one, one_mul]

/-- Exact `stepDist` of `exam1Policy` starting from `0`: point mass at
`(exam1State t, exam1State (t + 1))`. -/
theorem stepDist_exam1_apply (t : ℕ) (j a : Fin 2) :
    stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t (j, a) =
      if j = exam1State t ∧ a = exam1State (t + 1) then 1 else 0 := by
  rw [stepDist_exam1_factor t j a, sum_stepDist_exam1_eq, exam1Policy_act]
  by_cases hj : j = exam1State t <;> by_cases ha : a = exam1State (t + 1) <;> simp [hj, ha]

/-- Even-epoch state occupancy starting from `0`: probability `1` at `0` and `0` at `1`. -/
theorem sum_stepDist_exam1_even_epoch {n t : ℕ}
    (hlo : exam1Epoch (2 * n) ≤ t) (hhi : t < exam1Epoch (2 * n + 1)) :
    (∑ a : Fin 2, stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t (0, a) = 1) ∧
      (∑ a : Fin 2, stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t (1, a) = 0) := by
  have hs : exam1State t = 0 := by rw [exam1State_of_mem_epoch hlo hhi]; simp
  rw [sum_stepDist_exam1_eq, sum_stepDist_exam1_eq, hs]; simp

/-- Odd-epoch state occupancy starting from `0`: probability `1` at `1` and `0` at `0`. -/
theorem sum_stepDist_exam1_odd_epoch {n t : ℕ}
    (hlo : exam1Epoch (2 * n + 1) ≤ t) (hhi : t < exam1Epoch (2 * n + 2)) :
    (∑ a : Fin 2, stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t (1, a) = 1) ∧
      (∑ a : Fin 2, stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t (0, a) = 0) := by
  have hs : exam1State t = 1 := by rw [exam1State_of_mem_epoch hlo hhi]; simp
  rw [sum_stepDist_exam1_eq, sum_stepDist_exam1_eq, hs]; simp

private lemma finCVaR_eq_of_const_on_support {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {α : ℝ} (hα : α < 1) {Z : Ω → ℝ} {c : ℝ}
    (hconst : ∀ ω : Ω, q ω ≠ 0 → Z ω = c) : finCVaR q α Z = c := by
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [finCVaR_of_nonpos q hα0]
    have hterm : ∀ ω : Ω, q ω * Z ω = q ω * c := fun ω ↦ by
      by_cases hq0 : q ω = 0 <;> simp [hq0, hconst]
    simp_rw [hterm, ← Finset.sum_mul, hq.sum_eq_one, one_mul]
  · obtain ⟨ω₀, hqpos, hvar⟩ := exists_pos_eq_finVaR hq ⟨hα0, hα.le⟩ Z
    rw [finCVaR_of_mem_Ioo q ⟨hα0, hα⟩ Z, hvar.symm.trans (hconst ω₀ hqpos.ne')]
    have hzero : ∀ ω : Ω, q ω * max (Z ω - c) 0 = 0 := fun ω ↦ by
      by_cases hq0 : q ω = 0
      · rw [hq0, zero_mul]
      · rw [hconst ω hq0, sub_self, max_self, mul_zero]
    simp [hzero]

/-- Instantaneous step-CVaR on `[exam1Epoch m, exam1Epoch (m + 1))` equals `2 * (-1) ^ m` for
`α < 1`. -/
theorem cvarStep_exam1_of_mem_epoch {α : ℝ} (hα : α < 1) {m t : ℕ}
    (hlo : exam1Epoch m ≤ t) (hhi : t < exam1Epoch (m + 1)) :
    cvarStep exam1MDP α 0 exam1Policy.toHistoryPolicy t = 2 * (-1 : ℝ) ^ m := by
  rw [cvarStep_eq_finCVaR_r exam1MDP hα]
  refine finCVaR_eq_of_const_on_support
    (isProbDist_stepDist exam1MDP 0 exam1Policy.toHistoryPolicy t) hα ?_
  rintro ⟨j, a⟩ hne; rw [stepDist_exam1_apply] at hne
  have hj : j = exam1State t := by by_contra h; exact hne (by simp [h])
  rw [Function.uncurry_apply_pair, exam1MDP_r, hj, exam1State_of_mem_epoch hlo hhi]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    simp [pow_mul]
  · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
    simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.one_mod, one_ne_zero, ↓reduceIte,
      pow_add, pow_mul]; norm_num

/-- Even-epoch step-CVaR at `α = 1 / 2` starting from state `0` equals `2`. -/
theorem cvarStep_exam1_even_epoch {n t : ℕ}
    (hlo : exam1Epoch (2 * n) ≤ t) (hhi : t < exam1Epoch (2 * n + 1)) :
    cvarStep exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy t = 2 := by
  rw [cvarStep_exam1_of_mem_epoch (by norm_num) hlo hhi, pow_mul]; norm_num

/-- Odd-epoch step-CVaR at `α = 1 / 2` starting from state `0` equals `-2`. -/
theorem cvarStep_exam1_odd_epoch {n t : ℕ}
    (hlo : exam1Epoch (2 * n + 1) ≤ t) (hhi : t < exam1Epoch (2 * n + 2)) :
    cvarStep exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy t = -2 := by
  rw [cvarStep_exam1_of_mem_epoch (by norm_num) hlo hhi, pow_add, pow_mul]; norm_num

private lemma sum_range_cvarStep_exam1_shift (m : ℕ) {k : ℕ} (hk : k ≤ 3 ^ m) :
    ∑ j ∈ Finset.range k,
      cvarStep exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy (exam1Epoch m + j) =
        2 * (-1 : ℝ) ^ m * (k : ℝ) := by
  have hconst : ∀ j ∈ Finset.range k,
      cvarStep exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy (exam1Epoch m + j) =
        2 * (-1 : ℝ) ^ m := fun j hj ↦
    cvarStep_exam1_of_mem_epoch (by norm_num) (Nat.le_add_right _ _)
      (by rw [Finset.mem_range] at hj; rw [exam1Epoch_succ]; omega)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Cumulative step-CVaR partial sum at `α = 1 / 2` up to `exam1Epoch m` equals
`(1 - (-3) ^ m) / 2`. -/
theorem sum_cvarStep_exam1Epoch (m : ℕ) :
    ∑ t ∈ Finset.range (exam1Epoch m),
      cvarStep exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy t = (1 - (-3 : ℝ) ^ m) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [exam1Epoch_succ, Finset.sum_range_add, ih, sum_range_cvarStep_exam1_shift m le_rfl,
      Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (-1 : ℝ) ^ m * (3 : ℝ) ^ m = (-3 : ℝ) ^ m := by rw [← mul_pow]; ring
    calc (1 - (-3 : ℝ) ^ m) / 2 + 2 * (-1 : ℝ) ^ m * (3 : ℝ) ^ m
        = (1 - (-3 : ℝ) ^ m) / 2 + 2 * ((-1 : ℝ) ^ m * (3 : ℝ) ^ m) := by ring
      _ = (1 - (-3 : ℝ) ^ (m + 1)) / 2 := by rw [hpow, pow_succ]; ring

private lemma cesaroCVaR_exam1_even_epoch_eq {n N : ℕ} (hNpos : 0 < N)
    (hlo : exam1Epoch (2 * n) ≤ N) (hhi : N ≤ exam1Epoch (2 * n + 1)) :
    cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy N =
      2 - 3 * (exam1Epoch (2 * n) : ℝ) / (N : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hk : k ≤ 3 ^ (2 * n) := by rw [exam1Epoch_succ] at hhi; omega
  have hNne : ((exam1Epoch (2 * n) + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [cesaroCVaR_def, Finset.sum_range_add, sum_cvarStep_exam1Epoch (2 * n),
    sum_range_cvarStep_exam1_shift (2 * n) hk]
  have hp1 : (-3 : ℝ) ^ (2 * n) = (3 : ℝ) ^ (2 * n) := by
    rw [pow_mul, show (-3 : ℝ) ^ 2 = (3 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hp2 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [hp1, hp2]; have := cast_exam1Epoch (2 * n); push_cast at hNne ⊢; field_simp [hNne]; linarith

private lemma cesaroCVaR_exam1_odd_epoch_eq {n N : ℕ}
    (hlo : exam1Epoch (2 * n + 1) ≤ N) (hhi : N ≤ exam1Epoch (2 * n + 2)) :
    cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy N =
      -2 + (3 * (exam1Epoch (2 * n + 1) : ℝ) + 1) / (N : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le (exam1Epoch_pos (by omega)) hlo
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hk : k ≤ 3 ^ (2 * n + 1) := by
    have hsucc := exam1Epoch_succ (2 * n + 1)
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, hsucc] at hhi; omega
  have hNne : ((exam1Epoch (2 * n + 1) + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [cesaroCVaR_def, Finset.sum_range_add, sum_cvarStep_exam1Epoch (2 * n + 1),
    sum_range_cvarStep_exam1_shift (2 * n + 1) hk]
  have hp1 : (-3 : ℝ) ^ (2 * n + 1) = -(3 : ℝ) ^ (2 * n + 1) := by
    rw [pow_succ, pow_mul, show (-3 : ℝ) ^ 2 = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, pow_succ]; ring
  have hp2 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [hp1, hp2]; have := cast_exam1Epoch (2 * n + 1)
  push_cast at hNne ⊢; field_simp [hNne]; linarith

/-- At positive even epoch boundary `exam1Epoch (2 * n)` (`1 ≤ n`), `cesaroCVaR` equals `-1`. -/
theorem cesaroCVaR_exam1Epoch_even {n : ℕ} (hn : 1 ≤ n) :
    cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy (exam1Epoch (2 * n)) = -1 := by
  have hpos : 0 < exam1Epoch (2 * n) := exam1Epoch_pos (by omega)
  have hne : (exam1Epoch (2 * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [cesaroCVaR_exam1_even_epoch_eq hpos le_rfl (strictMono_exam1Epoch.monotone (by omega))]
  field_simp [hne]; ring

/-- At odd epoch boundary `exam1Epoch (2 * n + 1)`, `cesaroCVaR` equals
`1 + (exam1Epoch (2 * n + 1))⁻¹`. -/
theorem cesaroCVaR_exam1Epoch_odd (n : ℕ) :
    cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy (exam1Epoch (2 * n + 1)) =
      1 + (exam1Epoch (2 * n + 1) : ℝ)⁻¹ := by
  have hpos : 0 < exam1Epoch (2 * n + 1) := exam1Epoch_pos (by omega)
  have hne : (exam1Epoch (2 * n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [cesaroCVaR_exam1_odd_epoch_eq le_rfl (strictMono_exam1Epoch.monotone (by omega))]
  field_simp [hne]; ring

/-- Monotonicity of `cesaroCVaR` across each positive even epoch
`[exam1Epoch (2 * n), exam1Epoch (2 * n + 1)]`. -/
theorem monotoneOn_cesaroCVaR_exam1_even_epoch {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOn (cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy)
      (Set.Icc (exam1Epoch (2 * n)) (exam1Epoch (2 * n + 1))) := by
  intro N₁ hN₁ N₂ hN₂ hle
  have hpos₁ : 0 < N₁ := lt_of_lt_of_le (exam1Epoch_pos (by omega)) hN₁.1
  rw [cesaroCVaR_exam1_even_epoch_eq hpos₁ hN₁.1 hN₁.2,
    cesaroCVaR_exam1_even_epoch_eq (lt_of_lt_of_le hpos₁ hle) hN₂.1 hN₂.2]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 * exam1Epoch (2 * n) by positivity)
    (Nat.cast_pos.mpr hpos₁) (Nat.cast_le.mpr hle)
  linarith

/-- Antitonicity of `cesaroCVaR` across each odd epoch
`[exam1Epoch (2 * n + 1), exam1Epoch (2 * n + 2)]`. -/
theorem antitoneOn_cesaroCVaR_exam1_odd_epoch (n : ℕ) :
    AntitoneOn (cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy)
      (Set.Icc (exam1Epoch (2 * n + 1)) (exam1Epoch (2 * n + 2))) := by
  intro N₁ hN₁ N₂ hN₂ hle
  have hpos₁ : 0 < N₁ := lt_of_lt_of_le (exam1Epoch_pos (by omega)) hN₁.1
  rw [cesaroCVaR_exam1_odd_epoch_eq hN₁.1 hN₁.2, cesaroCVaR_exam1_odd_epoch_eq hN₂.1 hN₂.2]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 * exam1Epoch (2 * n + 1) + 1 by positivity)
    (Nat.cast_pos.mpr hpos₁) (Nat.cast_le.mpr hle)
  linarith

private lemma cesaroCVaR_exam1_bounds {N : ℕ} (hN : 1 ≤ N) :
    -1 ≤ cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy N ∧
      cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy N ≤ 1 + (N : ℝ)⁻¹ := by
  let m := exam1EpochIdx N
  have hlo : exam1Epoch m ≤ N := exam1Epoch_exam1EpochIdx_le N
  have hhi : N ≤ exam1Epoch (m + 1) := (lt_exam1Epoch_exam1EpochIdx_succ N).le
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · obtain ⟨n, hmn⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    rw [hmn] at hlo hhi; rw [cesaroCVaR_exam1_even_epoch_eq hN hlo hhi]
    have := Nat.cast_le (α := ℝ).mpr hlo; have := Nat.cast_le (α := ℝ).mpr hhi
    have : (exam1Epoch (2 * n + 1) : ℝ) = 3 * (exam1Epoch (2 * n) : ℝ) + 1 := by
      have := cast_exam1Epoch (2 * n); have h2 := cast_exam1Epoch (2 * n + 1)
      rw [pow_succ] at h2; linarith
    refine ⟨?_, ?_⟩ <;> · rw [← mul_le_mul_iff_of_pos_right hNR]; field_simp [hNR.ne']; linarith
  · obtain ⟨n, hmn⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
    rw [hmn] at hlo hhi; rw [cesaroCVaR_exam1_odd_epoch_eq hlo hhi]
    have := Nat.cast_le (α := ℝ).mpr hlo; have := Nat.cast_le (α := ℝ).mpr hhi
    have : (exam1Epoch (2 * n + 2) : ℝ) = 3 * (exam1Epoch (2 * n + 1) : ℝ) + 1 := by
      have := cast_exam1Epoch (2 * n + 1); have h2 := cast_exam1Epoch (2 * n + 2)
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ] at h2; linarith
    refine ⟨?_, ?_⟩ <;> · rw [← mul_le_mul_iff_of_pos_right hNR]; field_simp [hNR.ne']; linarith

private lemma eventually_cesaroCVaR_exam1_mem_Icc :
    ∀ᶠ N in atTop,
      cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy N ∈ Set.Icc (-1 : ℝ) 2 := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨h1, h2⟩ := cesaroCVaR_exam1_bounds hN
  have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN)
  exact ⟨h1, by linarith⟩

/-- Upper long-run CVaR of `exam1Policy` at `α = 1 / 2` starting from state `0` equals `1`. -/
theorem cvarUpper_exam1 : cvarUpper exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy = 1 := by
  rw [cvarUpper_def]
  let g : ℕ → ℝ := fun N ↦ 1 + (N : ℝ)⁻¹
  have hg_tendsto : Tendsto g atTop (𝓝 1) := by
    simpa only [g, Function.comp_def, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hf_mem := eventually_cesaroCVaR_exam1_mem_Icc
  have hg_mem : ∀ᶠ N in atTop, g N ∈ Set.Icc (1 : ℝ) 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN)
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hle_fg : cesaroCVaR exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy ≤ᶠ[atTop] g := by
    filter_upwards [eventually_ge_atTop 1] with N hN; exact (cesaroCVaR_exam1_bounds hN).2
  refine le_antisymm
    ((Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc hf_mem hg_mem hle_fg).trans_eq
      hg_tendsto.limsup_eq)
    (le_limsup_of_frequently_le (frequently_atTop.mpr fun M ↦ ?_)
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hf_mem))
  refine ⟨exam1Epoch (2 * M + 1),
    (by omega : M ≤ 2 * M + 1).trans (strictMono_exam1Epoch.id_le _), ?_⟩
  rw [cesaroCVaR_exam1Epoch_odd M]
  have : 0 ≤ (exam1Epoch (2 * M + 1) : ℝ)⁻¹ := by positivity
  linarith

/-- Upper long-run CVaR of `exam1Policy` at `α = 1 / 2` starting from `0` is not `2`. -/
theorem cvarUpper_exam1_ne_two :
    cvarUpper exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy ≠ 2 := by
  rw [cvarUpper_exam1]; norm_num

/-- Lower long-run CVaR of `exam1Policy` at `α = 1 / 2` starting from state `0` equals `-1`. -/
theorem cvarLower_exam1 : cvarLower exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy = -1 := by
  rw [cvarLower_def]
  have hf_mem := eventually_cesaroCVaR_exam1_mem_Icc
  refine le_antisymm (liminf_le_of_frequently_le (frequently_atTop.mpr fun M ↦ ?_)
    (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hf_mem))
    (Filter.le_liminf_of_eventually_mem_Icc hf_mem)
  refine ⟨exam1Epoch (2 * (M + 1)),
    (by omega : M ≤ 2 * (M + 1)).trans (strictMono_exam1Epoch.id_le _), ?_⟩
  rw [cesaroCVaR_exam1Epoch_even (Nat.succ_pos M)]

/-- Lower long-run CVaR of `exam1Policy` at `α = 1 / 2` starting from `0` is not `-2`. -/
theorem cvarLower_exam1_ne_neg_two :
    cvarLower exam1MDP (1 / 2) 0 exam1Policy.toHistoryPolicy ≠ -2 := by
  rw [cvarLower_exam1]; norm_num

/-- The long-run CVaR limit at `α = 1 / 2` does not exist under `exam1Policy`. -/
theorem not_hasLongRunCVaR_exam1 :
    ¬ HasLongRunCVaR exam1MDP (1 / 2) exam1Policy.toHistoryPolicy := by
  rw [hasLongRunCVaR_iff]
  intro h; have h0 := h 0; rw [cvarUpper_exam1, cvarLower_exam1] at h0; norm_num at h0

end Papers.arxiv_2312_01586
