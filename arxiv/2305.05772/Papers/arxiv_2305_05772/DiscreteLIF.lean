module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard A. Moser, Michael Lunglmayr,
   "Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error
   Bounds", arXiv:2305.05772 (v1), https://arxiv.org/abs/2305.05772v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Continuum
public import Papers.arxiv_2305_05772.LIF

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Discrete-Time Leaky Integrate-and-Fire Neuron Models

Formalizes the discrete-time leaky integrate-and-fire (LIF) model from Section 2
(Algorithm 1, Eq. (8), `AlexSNN.tex:291-321`) of Moser & Lunglmayr
(`arXiv:2305.05772v1`), contrasting the literal Step 1–3 recurrence of Algorithm 1 with the
post-reset exponential decay recurrence.

## Main declarations

* `Papers.arxiv_2305_05772.discreteLifPaperDischarge`: literal threshold-gated discharge rule of
  Algorithm 1, Eq. (8) (`AlexSNN.tex:308-318`).
* `Papers.arxiv_2305_05772.discreteLifPaperStep`, `Papers.arxiv_2305_05772.discreteLifPaper`:
  literal Step 0–3 recurrence `u_{n+1} = β * u_n + a n - b_n` of Algorithm 1.
* `Papers.arxiv_2305_05772.discreteLifPaper_quantization_counterexample`: exact witness
  (`ϑ = 1`, `β = 9/10`, `a = 20 δ_0`, `b = 20 δ_1 - 2 δ_2`, `b_shifted = 20 δ_0 - 2 δ_1`)
  showing that `discreteLifPaper .resetToMod 1 (9/10) a n = b n` for all `n : ℕ` while both
  `‖b - a‖_{A, 9/10} > 1` and the 1-step-shifted discrepancy `‖b_shifted - a‖_{A, 9/10} > 1`.
* `Papers.arxiv_2305_05772.discreteLifStep`, `Papers.arxiv_2305_05772.discreteLif`,
  `Papers.arxiv_2305_05772.discreteLif_resetToMod_quantization`,
  `Papers.arxiv_2305_05772.discreteLif_nonvacuity_witness`,
  `Papers.arxiv_2305_05772.discreteLif_resetBySubtraction_delayed_witness`: repaired discrete-time
  LIF recurrence `u_{n+1} = β * Δ_n + a (n + 1)` across all three reset modes (preserving delayed
  discharges outside `a.support` under `resetBySubtraction`), its strict quantization bound `< ϑ`,
  and concrete multi-step witnesses.

## Source correspondence

* `AlexSNN.tex` (Section 2, Algorithm 1, Eq. (8), lines 291–321; Section 3.2, line 470):
  `discreteLifPaperDischarge`, `discreteLifPaperStep`, `discreteLifPaper`,
  `discreteLifPaper_quantization_counterexample`, `discreteLifStep`, `discreteLif`,
  `discreteLif_resetToMod_quantization`, `discreteLif_nonvacuity_witness`,
  `discreteLif_resetBySubtraction_delayed_witness`.

## Formalization notes

* In Algorithm 1 (`AlexSNN.tex:291-321`), Step 1 updates `u_{n+1} := β u_n + a_n - b_n`
  (subtracting `b_n` after decaying `u_n` by `β`), which violates the quantization bound of
  Theorem 5 claimed at line 470 even under 1-step output alignment
  (`discreteLifPaper_quantization_counterexample`). Under the post-reset decay recurrence
  `u_{n+1} := β (u_n - b_n) + a_{n+1}` (`discreteLif`),
  `alexiewiczSeqNorm β (discreteLif .resetToMod ϑ β a - a) < ϑ` holds for all `ϑ > 0`, `β ∈ [0, 1]`,
  and finitely supported `a` (`discreteLif_resetToMod_quantization`).
-/

public section

open Finset Function Set Filter Topology MeasureTheory PaperLib PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_05772

private lemma finsupp_finset_sum_apply {ι β M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (β →₀ M)) (a : β) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private lemma dampedSeqPartialSum_zero_index (β : ℝ) (u : ℕ →₀ ℝ) :
    dampedSeqPartialSum β u 0 = u 0 := by
  rw [dampedSeqPartialSum_eq_sum_finset β (Finset.subset_insert 0 u.support) 0]
  have hfilt : (insert (0 : ℕ) u.support).filter (· ≤ 0) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]

/-! ### Literal Algorithm 1 Discrete-Time LIF -/

/-- Literal discharge rule from Step 2–3 and Eq. (8) of Algorithm 1 (`AlexSNN.tex:302-318`):
returns `0` when `|u| < ϑ`, and otherwise `u` (`resetToZero`), `sgn(u) ϑ` (`resetBySubtraction`), or
`truncZero (u / ϑ) * ϑ` (`resetToMod`). -/
@[nolint defsWithUnderscore]
noncomputable def discreteLifPaperDischarge (mode : ResetMode) (ϑ u : ℝ) : ℝ :=
  if |u| < ϑ then 0
  else
    match mode with
    | .resetToZero => u
    | .resetBySubtraction => if 0 ≤ u then ϑ else -ϑ
    | .resetToMod => Real.truncZero (u / ϑ) * ϑ

theorem discreteLifPaperDischarge_def (mode : ResetMode) (ϑ u : ℝ) :
    discreteLifPaperDischarge mode ϑ u =
      if |u| < ϑ then 0
      else
        match mode with
        | .resetToZero => u
        | .resetBySubtraction => if 0 ≤ u then ϑ else -ϑ
        | .resetToMod => Real.truncZero (u / ϑ) * ϑ := by
  rfl

/-- Under `resetToMod` with `ϑ > 0`, `discreteLifPaperDischarge` simplifies uniformly to
`Real.truncZero (u / ϑ) * ϑ`. -/
theorem discreteLifPaperDischarge_resetToMod_eq {ϑ : ℝ} (hϑ : 0 < ϑ) (u : ℝ) :
    discreteLifPaperDischarge .resetToMod ϑ u = Real.truncZero (u / ϑ) * ϑ := by
  rw [discreteLifPaperDischarge_def]
  dsimp only
  split_ifs with hlt
  · have hdiv : |u / ϑ| < 1 := by
      rw [abs_div, abs_of_pos hϑ, div_lt_one hϑ]
      exact hlt
    have htr : Real.truncZero (u / ϑ) = 0 := by
      simp [Real.truncZero_eq_sign_mul_floor_abs, Int.floor_eq_zero_iff.mpr ⟨abs_nonneg _, hdiv⟩]
    simp [htr]
  · rfl

/-- Literal Step 0–3 state recurrence from Algorithm 1 (`AlexSNN.tex:291-321`): `u_0 = 0`,
`b_0 = 0`, `u_{n+1} = β * u_n + a n - b_n`, and
`b_{n+1} = discreteLifPaperDischarge mode ϑ u_{n+1}`, returning `(u_n, b_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteLifPaperStep (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    let prev := discreteLifPaperStep mode ϑ β a n
    let u := β * prev.1 + a n - prev.2
    (u, discreteLifPaperDischarge mode ϑ u)

@[simp]
theorem discreteLifPaperStep_zero (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) :
    discreteLifPaperStep mode ϑ β a 0 = (0, 0) := by
  rfl

@[simp]
theorem discreteLifPaperStep_succ (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) (n : ℕ) :
    discreteLifPaperStep mode ϑ β a (n + 1) =
      let prev := discreteLifPaperStep mode ϑ β a n
      let u := β * prev.1 + a n - prev.2
      (u, discreteLifPaperDischarge mode ϑ u) := by
  rfl

/-- Output spike sequence `(b_n)_{n ∈ ℕ}` of the literal Algorithm 1 recurrence. -/
@[nolint defsWithUnderscore]
noncomputable def discreteLifPaper (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) (n : ℕ) : ℝ :=
  (discreteLifPaperStep mode ϑ β a n).2

theorem discreteLifPaper_def (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) (n : ℕ) :
    discreteLifPaper mode ϑ β a n = (discreteLifPaperStep mode ϑ β a n).2 := by
  rfl

@[simp]
theorem discreteLifPaper_zero (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) :
    discreteLifPaper mode ϑ β a 0 = 0 := by
  rfl

/-- Strengthened counterexample showing that the literal Algorithm 1 recurrence
(`u_{n+1} = β u_n + a_n - b_n`) violates the discrete quantization bound `< ϑ` claimed in
`AlexSNN.tex:470`: for `ϑ = 1`, `β = 9/10` (`Δt / α = 1/10`), and `a = 20 δ_0`, Algorithm 1
produces `b = 20 δ_1 - 2 δ_2` identically at every `n : ℕ` (with `u_{k+3} = (9/10)^k / 5 < 1`),
and both `‖b - a‖_{A, 9/10} > 1` (attaining `20` at `n = 0`) and the 1-step-shifted discrepancy
`‖b_shifted - a‖_{A, 9/10} > 1` (attaining `2` at `n = 1` for `b_shifted = 20 δ_0 - 2 δ_1`). -/
theorem discreteLifPaper_quantization_counterexample :
    let a : ℕ →₀ ℝ := Finsupp.single 0 (20 : ℝ)
    let b : ℕ →₀ ℝ := Finsupp.single 1 (20 : ℝ) - Finsupp.single 2 2
    let b_shifted : ℕ →₀ ℝ := Finsupp.single 0 (20 : ℝ) - Finsupp.single 1 2
    (∀ n : ℕ, discreteLifPaper .resetToMod 1 (9 / 10) a n = b n) ∧
      (1 : ℝ) < alexiewiczSeqNorm (9 / 10) (b - a) ∧
      (1 : ℝ) < alexiewiczSeqNorm (9 / 10) (b_shifted - a) := by
  intro a b b_shifted
  have hstep0 : discreteLifPaperStep .resetToMod 1 (9 / 10) a 0 = (0, 0) := by
    rfl
  have hstep1 : discreteLifPaperStep .resetToMod 1 (9 / 10) a 1 = (20, 20) := by
    rw [discreteLifPaperStep_succ, hstep0]
    dsimp only
    have hu1 : (9 / 10 : ℝ) * 0 + a 0 - 0 = 20 := by simp [a]
    rw [hu1, discreteLifPaperDischarge_resetToMod_eq zero_lt_one]
    have htr : Real.truncZero ((20 : ℝ) / 1) = 20 := by
      rw [div_one, show (20 : ℝ) = ((20 : ℤ) : ℝ) by norm_num, Real.truncZero_intCast]
    rw [htr]
    norm_num
  have hstep2 : discreteLifPaperStep .resetToMod 1 (9 / 10) a 2 = (-2, -2) := by
    rw [discreteLifPaperStep_succ, hstep1]
    dsimp only
    have ha1 : a 1 = 0 := Finsupp.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0)
    have hu2 : (9 / 10 : ℝ) * 20 + a 1 - 20 = -2 := by
      rw [ha1]
      norm_num
    rw [hu2, discreteLifPaperDischarge_resetToMod_eq zero_lt_one]
    have htr : Real.truncZero ((-2 : ℝ) / 1) = -2 := by
      rw [div_one, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.truncZero_intCast]
    rw [htr]
    norm_num
  have hstep_tail : ∀ k : ℕ,
      discreteLifPaperStep .resetToMod 1 (9 / 10) a (k + 3) =
        ((9 / 10 : ℝ) ^ k * (1 / 5), 0) := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, discreteLifPaperStep_succ, hstep2]
      dsimp only
      have ha2 : a 2 = 0 := Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 0)
      have hu3 : (9 / 10 : ℝ) * (-2) + a 2 - (-2) = 1 / 5 := by
        rw [ha2]
        norm_num
      rw [hu3, pow_zero, one_mul, discreteLifPaperDischarge_def]
      dsimp only
      split_ifs with hlt
      · rfl
      · exact False.elim (hlt (by norm_num))
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, discreteLifPaperStep_succ, ih]
      dsimp only
      have hak : a (k + 3) = 0 := Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 0)
      have hu : (9 / 10 : ℝ) * ((9 / 10 : ℝ) ^ k * (1 / 5)) + a (k + 3) - 0 =
          (9 / 10 : ℝ) ^ (k + 1) * (1 / 5) := by
        rw [hak, pow_succ']
        ring
      rw [hu, discreteLifPaperDischarge_def]
      dsimp only
      have hnonneg : 0 ≤ (9 / 10 : ℝ) ^ (k + 1) * (1 / 5) := by positivity
      have hpow_le : (9 / 10 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      split_ifs with hlt
      · rfl
      · exact False.elim (hlt (by rw [abs_of_nonneg hnonneg]; linarith))
  have hb_eq : ∀ n : ℕ, discreteLifPaper .resetToMod 1 (9 / 10) a n = b n := by
    intro n
    rcases n with _ | _ | _ | k
    · rw [discreteLifPaper_def, hstep0]
      simp [b]
    · rw [discreteLifPaper_def, hstep1]
      simp [b]
    · rw [discreteLifPaper_def, hstep2]
      simp [b]
    · rw [discreteLifPaper_def, hstep_tail k]
      simp [b, Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 1),
        Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 2)]
  have hnorm : (1 : ℝ) < alexiewiczSeqNorm (9 / 10) (b - a) := by
    have hps0 : dampedSeqPartialSum (9 / 10) (b - a) 0 = -20 := by
      rw [dampedSeqPartialSum_zero_index]
      simp [b, a]
    calc
      (1 : ℝ) < |dampedSeqPartialSum (9 / 10) (b - a) 0| := by rw [hps0]; norm_num
      _ ≤ alexiewiczSeqNorm (9 / 10) (b - a) :=
        abs_dampedSeqPartialSum_le_alexiewiczSeqNorm (by norm_num) (by norm_num) (b - a) 0
  have hnorm_shift : (1 : ℝ) < alexiewiczSeqNorm (9 / 10) (b_shifted - a) := by
    have hps1 : dampedSeqPartialSum (9 / 10) (b_shifted - a) 1 = -2 := by
      dsimp only [b_shifted, a]
      rw [dampedSeqPartialSum_sub, dampedSeqPartialSum_sub,
        dampedSeqPartialSum_single, dampedSeqPartialSum_single]
      norm_num
    calc
      (1 : ℝ) < |dampedSeqPartialSum (9 / 10) (b_shifted - a) 1| := by rw [hps1]; norm_num
      _ ≤ alexiewiczSeqNorm (9 / 10) (b_shifted - a) :=
        abs_dampedSeqPartialSum_le_alexiewiczSeqNorm
          (by norm_num) (by norm_num) (b_shifted - a) 1
  exact ⟨hb_eq, hnorm, hnorm_shift⟩

/-! ### Repaired Discrete-Time LIF Operator with Post-Reset Decay -/

/-- Repaired discrete-time LIF state recurrence with post-reset exponential decay:
`u_0 = a 0`, `(b_n, Δ_n) = fireSpike mode ϑ u_n`, and `u_{n+1} = β * Δ_n + a (n + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteLifStep (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) : ℕ → ℝ × ℝ
  | 0 => fireSpike mode ϑ (a 0)
  | n + 1 => fireSpike mode ϑ (β * (discreteLifStep mode ϑ β a n).2 + a (n + 1))

@[simp]
theorem discreteLifStep_zero (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) :
    discreteLifStep mode ϑ β a 0 = fireSpike mode ϑ (a 0) := by
  rfl

@[simp]
theorem discreteLifStep_succ (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) (n : ℕ) :
    discreteLifStep mode ϑ β a (n + 1) =
      fireSpike mode ϑ (β * (discreteLifStep mode ϑ β a n).2 + a (n + 1)) := by
  rfl

private lemma abs_fireSpike_resetToZero_snd_lt {ϑ : ℝ} (hϑ : 0 < ϑ) (u : ℝ) :
    |(fireSpike .resetToZero ϑ u).2| < ϑ := by
  by_cases hlt : |u| < ϑ
  · rw [fireSpike_def, ite_eq_left hlt]
    exact hlt
  · rw [fireSpike_def, ite_eq_right hlt]
    dsimp only
    simpa using hϑ

private lemma abs_fireSpike_resetBySubtraction_snd_of_ge {ϑ u : ℝ} (hu : ¬|u| < ϑ) :
    |(fireSpike .resetBySubtraction ϑ u).2| = |u| - ϑ := by
  rw [fireSpike_def, ite_eq_right hu]
  dsimp only
  have hle : ϑ ≤ |u| := le_of_not_gt hu
  split_ifs with h0
  · rw [abs_of_nonneg h0] at hle ⊢
    exact abs_of_nonneg (sub_nonneg.mpr hle)
  · have hneg : u < 0 := lt_of_not_ge h0
    rw [abs_of_neg hneg] at hle ⊢
    rw [sub_neg_eq_add, abs_of_nonpos (by linarith)]
    ring

/-- For every reset mode, `0 < ϑ`, and `0 ≤ β ≤ 1`, the repaired discrete-time LIF recurrence
`discreteLifStep mode ϑ β a` emits only finitely many nonzero spikes. -/
theorem discreteLifStep_finite_support (mode : ResetMode) {ϑ β : ℝ} (hϑ : 0 < ϑ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (a : ℕ →₀ ℝ) :
    (Function.support fun n ↦ (discreteLifStep mode ϑ β a n).1).Finite := by
  let N : ℕ := if h : a.support.Nonempty then a.support.max' h + 1 else 0
  have ha_van : ∀ n, N ≤ n → a n = 0 := by
    intro n hn
    by_contra hne
    have hmem : n ∈ a.support := Finsupp.mem_support_iff.mpr hne
    have hne_supp : a.support.Nonempty := ⟨n, hmem⟩
    have hmax : n ≤ a.support.max' hne_supp := Finset.le_max' a.support n hmem
    have hN : N = a.support.max' hne_supp + 1 := dite_eq_left hne_supp
    omega
  cases mode with
  | resetToZero =>
    have hres_lt : ∀ n, |(discreteLifStep .resetToZero ϑ β a n).2| < ϑ := by
      intro n
      cases n <;> exact abs_fireSpike_resetToZero_snd_lt hϑ _
    refine (Finset.range N).finite_toSet.subset ?_
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hNn : N ≤ n := Nat.le_of_not_lt hge
    cases n with
    | zero =>
      have ha0 : a 0 = 0 := ha_van 0 hNn
      rw [discreteLifStep_zero, ha0, fireSpike_zero_potential _ hϑ] at hn
      exact hn rfl
    | succ k =>
      have hak : a (k + 1) = 0 := ha_van (k + 1) hNn
      have hmul_lt : |β * (discreteLifStep .resetToZero ϑ β a k).2 + a (k + 1)| < ϑ := by
        rw [hak, add_zero, abs_mul, abs_of_nonneg hβ0]
        calc
          β * |(discreteLifStep .resetToZero ϑ β a k).2|
            ≤ 1 * |(discreteLifStep .resetToZero ϑ β a k).2| :=
              mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
          _ = |(discreteLifStep .resetToZero ϑ β a k).2| := one_mul _
          _ < ϑ := hres_lt k
      rw [discreteLifStep_succ, fireSpike_def, ite_eq_left hmul_lt] at hn
      exact hn rfl
  | resetToMod =>
    have hres_lt : ∀ n, |(discreteLifStep .resetToMod ϑ β a n).2| < ϑ := by
      intro n
      cases n <;> exact abs_fireSpike_resetToMod_snd_lt hϑ _
    refine (Finset.range N).finite_toSet.subset ?_
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hNn : N ≤ n := Nat.le_of_not_lt hge
    cases n with
    | zero =>
      have ha0 : a 0 = 0 := ha_van 0 hNn
      rw [discreteLifStep_zero, ha0, fireSpike_zero_potential _ hϑ] at hn
      exact hn rfl
    | succ k =>
      have hak : a (k + 1) = 0 := ha_van (k + 1) hNn
      have hmul_lt : |β * (discreteLifStep .resetToMod ϑ β a k).2 + a (k + 1)| < ϑ := by
        rw [hak, add_zero, abs_mul, abs_of_nonneg hβ0]
        calc
          β * |(discreteLifStep .resetToMod ϑ β a k).2|
            ≤ 1 * |(discreteLifStep .resetToMod ϑ β a k).2| :=
              mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
          _ = |(discreteLifStep .resetToMod ϑ β a k).2| := one_mul _
          _ < ϑ := hres_lt k
      rw [discreteLifStep_succ, fireSpike_def, ite_eq_left hmul_lt] at hn
      exact hn rfl
  | resetBySubtraction =>
    let r : ℕ → ℝ := fun k ↦ |(discreteLifStep .resetBySubtraction ϑ β a (N + k)).2|
    have hr_bound : ∀ k : ℕ, r k < ϑ ∨ r k ≤ r 0 - (k : ℝ) * ϑ := by
      intro k
      induction k with
      | zero =>
        refine Or.inr ?_
        simp
      | succ k ih =>
        have ha_succ : a (N + k + 1) = 0 := ha_van (N + k + 1) (by omega)
        let u : ℝ := β * (discreteLifStep .resetBySubtraction ϑ β a (N + k)).2 + a (N + k + 1)
        have hu_le : |u| ≤ r k := by
          dsimp only [u, r]
          rw [ha_succ, add_zero, abs_mul, abs_of_nonneg hβ0]
          calc
            β * |(discreteLifStep .resetBySubtraction ϑ β a (N + k)).2|
              ≤ 1 * |(discreteLifStep .resetBySubtraction ϑ β a (N + k)).2| :=
                mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
            _ = |(discreteLifStep .resetBySubtraction ϑ β a (N + k)).2| := one_mul _
        by_cases hlt : |u| < ϑ
        · left
          dsimp only [r]
          rw [show N + (k + 1) = (N + k) + 1 by omega, discreteLifStep_succ]
          change |(fireSpike .resetBySubtraction ϑ u).2| < ϑ
          rw [fireSpike_def, ite_eq_left hlt]
          exact hlt
        · right
          have hrk_ge : ϑ ≤ r k := (le_of_not_gt hlt).trans hu_le
          rcases ih with hlt_k | hle_k
          · exact False.elim (not_lt_of_ge hrk_ge hlt_k)
          · have hr_succ : r (k + 1) = |u| - ϑ := by
              dsimp only [r]
              rw [show N + (k + 1) = (N + k) + 1 by omega, discreteLifStep_succ]
              exact abs_fireSpike_resetBySubtraction_snd_of_ge hlt
            rw [hr_succ, Nat.cast_succ]
            linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (r 0 / ϑ)
    have hM_lt : r 0 - (M : ℝ) * ϑ < 0 := by
      have hM' : r 0 < (M : ℝ) * ϑ := (div_lt_iff₀ hϑ).mp hM
      linarith
    have hrM_lt : r M < ϑ := by
      rcases hr_bound M with hlt | hle
      · exact hlt
      · have hrM_nonneg : 0 ≤ r M := abs_nonneg _
        linarith
    have htail_zero : ∀ j : ℕ,
        r (M + j) < ϑ ∧ (discreteLifStep .resetBySubtraction ϑ β a (N + M + j + 1)).1 = 0 := by
      intro j
      induction j with
      | zero =>
        have ha_succ : a (N + M + 0 + 1) = 0 := ha_van (N + M + 0 + 1) (by omega)
        have hu_lt : |β * (discreteLifStep .resetBySubtraction ϑ β a (N + M)).2 +
            a (N + M + 0 + 1)| < ϑ := by
          rw [ha_succ, add_zero, abs_mul, abs_of_nonneg hβ0]
          have h1 : β * |(discreteLifStep .resetBySubtraction ϑ β a (N + M)).2| ≤
              1 * |(discreteLifStep .resetBySubtraction ϑ β a (N + M)).2| :=
            mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
          rw [one_mul] at h1
          exact h1.trans_lt (by simpa [r] using hrM_lt)
        refine ⟨by simpa using hrM_lt, ?_⟩
        rw [show N + M + 0 + 1 = (N + M) + 1 by omega, discreteLifStep_succ,
          fireSpike_def, ite_eq_left hu_lt]
      | succ j ih =>
        have ha_j1 : a (N + M + j + 1) = 0 := ha_van (N + M + j + 1) (by omega)
        have hu1_lt : |β * (discreteLifStep .resetBySubtraction ϑ β a (N + M + j)).2 +
            a (N + M + j + 1)| < ϑ := by
          rw [ha_j1, add_zero, abs_mul, abs_of_nonneg hβ0]
          have h1 : β * |(discreteLifStep .resetBySubtraction ϑ β a (N + M + j)).2| ≤
              1 * |(discreteLifStep .resetBySubtraction ϑ β a (N + M + j)).2| :=
            mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
          rw [one_mul] at h1
          exact h1.trans_lt (by
            have h := ih.1; dsimp only [r] at h; rwa [← Nat.add_assoc] at h)
        have hr_next : r (M + (j + 1)) < ϑ := by
          dsimp only [r]
          rw [show N + (M + (j + 1)) = (N + M + j) + 1 by omega, discreteLifStep_succ,
            fireSpike_def, ite_eq_left hu1_lt]
          exact hu1_lt
        have ha_j2 : a (N + M + (j + 1) + 1) = 0 := ha_van (N + M + (j + 1) + 1) (by omega)
        have hu2_lt : |β * (discreteLifStep .resetBySubtraction ϑ β a (N + M + (j + 1))).2 +
            a (N + M + (j + 1) + 1)| < ϑ := by
          rw [ha_j2, add_zero, abs_mul, abs_of_nonneg hβ0]
          have h1 : β * |(discreteLifStep .resetBySubtraction ϑ β a (N + M + (j + 1))).2| ≤
              1 * |(discreteLifStep .resetBySubtraction ϑ β a (N + M + (j + 1))).2| :=
            mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
          rw [one_mul] at h1
          exact h1.trans_lt (by
            have h := hr_next; dsimp only [r] at h; rwa [← Nat.add_assoc] at h)
        refine ⟨hr_next, ?_⟩
        rw [show N + M + (j + 1) + 1 = (N + M + (j + 1)) + 1 by omega, discreteLifStep_succ,
          fireSpike_def, ite_eq_left hu2_lt]
    refine (Finset.range (N + M + 1)).finite_toSet.subset ?_
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hge' : N + M + 1 ≤ n := Nat.le_of_not_lt hge
    obtain ⟨j, rfl⟩ : ∃ j, n = N + M + j + 1 := ⟨n - (N + M + 1), by omega⟩
    exact hn (htail_zero j).2

/-- Discrete-time LIF operator `(ℕ →₀ ℝ) → (ℕ →₀ ℝ)` with post-reset exponential decay. -/
@[nolint defsWithUnderscore]
noncomputable def discreteLif (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  let _ := Classical.propDecidable
    (Function.support fun n ↦ (discreteLifStep mode ϑ β a n).1).Finite
  if hfin : (Function.support fun n ↦ (discreteLifStep mode ϑ β a n).1).Finite then
    Finsupp.ofSupportFinite (fun n ↦ (discreteLifStep mode ϑ β a n).1) hfin
  else 0

theorem discreteLif_def (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) :
    discreteLif mode ϑ β a =
      @dite (ℕ →₀ ℝ)
        (Function.support fun n ↦ (discreteLifStep mode ϑ β a n).1).Finite
        (Classical.propDecidable _)
        (fun hfin ↦ Finsupp.ofSupportFinite (fun n ↦ (discreteLifStep mode ϑ β a n).1) hfin)
        (fun _ ↦ 0) := by
  rfl

/-- Exact pointwise evaluation of `discreteLif mode ϑ β a` at every step `n : ℕ` for all reset
modes when `0 < ϑ` and `0 ≤ β ≤ 1`. -/
@[simp]
theorem discreteLif_apply (mode : ResetMode) {ϑ β : ℝ} (hϑ : 0 < ϑ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (a : ℕ →₀ ℝ) (n : ℕ) :
    discreteLif mode ϑ β a n = (discreteLifStep mode ϑ β a n).1 := by
  rw [discreteLif_def, dite_eq_left (discreteLifStep_finite_support mode hϑ hβ0 hβ1 a)]
  rfl

/-- Output spikes of `discreteLif mode ϑ β a` under `resetToMod` or `resetToZero` (`0 < ϑ`,
`0 ≤ β ≤ 1`) occur only at support indices of `a`. -/
theorem discreteLif_support_subset {mode : ResetMode}
    (hmode : mode = .resetToMod ∨ mode = .resetToZero) {ϑ β : ℝ} (hϑ : 0 < ϑ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (a : ℕ →₀ ℝ) :
    (discreteLif mode ϑ β a).support ⊆ a.support := by
  have hres_lt : ∀ m, |(discreteLifStep mode ϑ β a m).2| < ϑ := by
    intro m
    rcases hmode with rfl | rfl
    · cases m <;> exact abs_fireSpike_resetToMod_snd_lt hϑ _
    · cases m <;> exact abs_fireSpike_resetToZero_snd_lt hϑ _
  intro n hn
  rw [Finsupp.mem_support_iff, discreteLif_apply mode hϑ hβ0 hβ1] at hn
  by_contra hnot
  have han : a n = 0 := Finsupp.notMem_support_iff.mp hnot
  cases n with
  | zero =>
    rw [discreteLifStep_zero, han, fireSpike_zero_potential _ hϑ] at hn
    exact hn rfl
  | succ k =>
    have hmul_lt : |β * (discreteLifStep mode ϑ β a k).2 + a (k + 1)| < ϑ := by
      rw [han, add_zero, abs_mul, abs_of_nonneg hβ0]
      calc
        β * |(discreteLifStep mode ϑ β a k).2|
          ≤ 1 * |(discreteLifStep mode ϑ β a k).2| :=
            mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
        _ = |(discreteLifStep mode ϑ β a k).2| := one_mul _
        _ < ϑ := hres_lt k
    rw [discreteLifStep_succ, fireSpike_def, ite_eq_left hmul_lt] at hn
    exact hn rfl

/-- Evaluation of `discreteLif mode ϑ β a` at a support index `n ∈ a.support` (`0 < ϑ`,
`0 ≤ β ≤ 1`). -/
theorem discreteLif_apply_of_mem_support (mode : ResetMode) {ϑ β : ℝ} (hϑ : 0 < ϑ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (a : ℕ →₀ ℝ) {n : ℕ} (_hn : n ∈ a.support) :
    discreteLif mode ϑ β a n = (discreteLifStep mode ϑ β a n).1 :=
  discreteLif_apply mode hϑ hβ0 hβ1 a n

/-- Evaluation of `discreteLif mode ϑ β a` at an index outside `a.support` under `resetToMod` or
`resetToZero` (`0 < ϑ`, `0 ≤ β ≤ 1`). -/
theorem discreteLif_apply_of_notMem_support {mode : ResetMode}
    (hmode : mode = .resetToMod ∨ mode = .resetToZero) {ϑ β : ℝ} (hϑ : 0 < ϑ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (a : ℕ →₀ ℝ) {n : ℕ} (hn : n ∉ a.support) :
    discreteLif mode ϑ β a n = 0 :=
  Finsupp.notMem_support_iff.mp fun hm ↦
    hn (discreteLif_support_subset hmode hϑ hβ0 hβ1 a hm)

/-- Under `resetToMod` with `0 < ϑ` and `0 ≤ β ≤ 1`, the repaired discrete-time LIF operator
satisfies the strict quantization bound `‖discreteLif .resetToMod ϑ β a - a‖_{A, β} < ϑ`. -/
theorem discreteLif_resetToMod_quantization {ϑ β : ℝ} (hϑ : 0 < ϑ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (a : ℕ →₀ ℝ) :
    alexiewiczSeqNorm β (discreteLif .resetToMod ϑ β a - a) < ϑ := by
  have hstep_eq : ∀ n : ℕ,
      dampedSeqPartialSum β (a - discreteLif .resetToMod ϑ β a) n =
        (discreteLifStep .resetToMod ϑ β a n).2 := by
    intro n
    induction n with
    | zero =>
      rw [dampedSeqPartialSum_zero_index, Finsupp.sub_apply,
        discreteLif_apply .resetToMod hϑ hβ0 hβ1, discreteLifStep_zero,
        fireSpike_resetToMod_eq hϑ]
    | succ n ih =>
      rw [dampedSeqPartialSum_step, ih, Finsupp.sub_apply,
        discreteLif_apply .resetToMod hϑ hβ0 hβ1, discreteLifStep_succ,
        fireSpike_resetToMod_eq hϑ]
      ring
  rw [← alexiewiczSeqNorm_neg, neg_sub]
  refine (alexiewiczSeqNorm_lt_iff hβ0 hβ1).mpr fun n ↦ ?_
  rw [hstep_eq n]
  cases n <;> exact abs_fireSpike_resetToMod_snd_lt hϑ _

/-- Concrete two-step non-vacuity witness for `discreteLif` under `resetToMod` with `ϑ = 1`,
`β = 1 / 2`, and `a = (5 / 2) δ_0 + δ_1`: the operator emits `2 δ_0 + δ_1` (carrying residual
`1 / 2` from step `0` to step `1`, leaving residual `1 / 4` at step `1`), with quantization
discrepancy `‖discreteLif .resetToMod 1 (1 / 2) a - a‖_{A, 1 / 2} = 1 / 2 < 1`. -/
theorem discreteLif_nonvacuity_witness :
    let a : ℕ →₀ ℝ := Finsupp.single 0 (5 / 2 : ℝ) + Finsupp.single 1 1
    let b : ℕ →₀ ℝ := Finsupp.single 0 (2 : ℝ) + Finsupp.single 1 1
    discreteLif .resetToMod 1 (1 / 2) a = b ∧
      (discreteLifStep .resetToMod 1 (1 / 2) a 1).2 = 1 / 4 ∧
      alexiewiczSeqNorm (1 / 2) (discreteLif .resetToMod 1 (1 / 2) a - a) = 1 / 2 ∧
      alexiewiczSeqNorm (1 / 2) (discreteLif .resetToMod 1 (1 / 2) a - a) < 1 := by
  intro a b
  have ha0 : a 0 = 5 / 2 := by simp [a]
  have ha1 : a 1 = 1 := by simp [a]
  have hstep0 : discreteLifStep .resetToMod 1 (1 / 2) a 0 = (2, 1 / 2) := by
    rw [discreteLifStep_zero, ha0, fireSpike_resetToMod_eq zero_lt_one]
    have htr : Real.truncZero ((5 / 2 : ℝ) / 1) = 2 := by
      rw [div_one, Real.truncZero_of_nonneg (by norm_num)]
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [htr]; ext <;> norm_num
  have hstep1 : discreteLifStep .resetToMod 1 (1 / 2) a 1 = (1, 1 / 4) := by
    rw [discreteLifStep_succ, hstep0, ha1, fireSpike_resetToMod_eq zero_lt_one]
    dsimp only
    have htr : Real.truncZero (((1 / 2 : ℝ) * (1 / 2) + 1) / 1) = 1 := by
      rw [div_one, Real.truncZero_of_nonneg (by norm_num)]
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [htr]; ext <;> norm_num
  have hlif : discreteLif .resetToMod 1 (1 / 2) a = b := by
    ext n
    rcases n with _ | _ | n
    · rw [discreteLif_apply .resetToMod zero_lt_one (by norm_num) (by norm_num), hstep0]
      simp [b]
    · rw [discreteLif_apply .resetToMod zero_lt_one (by norm_num) (by norm_num), hstep1]
      simp [b]
    · have hnot : n + 2 ∉ a.support := by simp [a]
      rw [discreteLif_apply_of_notMem_support (Or.inl rfl) zero_lt_one (by norm_num)
        (by norm_num) a hnot]
      simp [b]
  have hsub : b - a = Finsupp.single 0 (-(1 / 2) : ℝ) := by
    ext n
    rcases n with _ | _ | n
    · simp [a, b]; norm_num
    · simp [a, b]
    · simp [a, b]
  have hnorm : alexiewiczSeqNorm (1 / 2) (discreteLif .resetToMod 1 (1 / 2) a - a) = 1 / 2 := by
    rw [hlif, hsub, alexiewiczSeqNorm_single]; norm_num
  exact ⟨hlif, by rw [hstep1], hnorm, by rw [hnorm]; norm_num⟩

/-- Delayed-discharge witness for `discreteLif` under `resetBySubtraction`: for `ϑ = 1`, `β = 1`,
and `a = 3 δ_0`, `discreteLif .resetBySubtraction 1 1 a = δ_0 + δ_1 + δ_2`, capturing the delayed
unit discharges at indices `1, 2 ∉ a.support`. -/
theorem discreteLif_resetBySubtraction_delayed_witness :
    let a : ℕ →₀ ℝ := Finsupp.single 0 (3 : ℝ)
    let b : ℕ →₀ ℝ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    discreteLif .resetBySubtraction 1 1 a = b := by
  intro a b
  have h0 : discreteLifStep .resetBySubtraction 1 1 a 0 = (1, 2) := by
    rw [discreteLifStep_zero, fireSpike_def]
    have ha0 : a 0 = 3 := by simp [a]
    rw [ha0, ite_eq_right (by norm_num)]
    dsimp only
    rw [ite_eq_left (by norm_num)]
    norm_num
  have h1 : discreteLifStep .resetBySubtraction 1 1 a 1 = (1, 1) := by
    rw [discreteLifStep_succ, h0, fireSpike_def]
    have ha1 : a 1 = 0 := Finsupp.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0)
    rw [ha1, ite_eq_right (by norm_num)]
    dsimp only
    rw [ite_eq_left (by norm_num)]
    norm_num
  have h2 : discreteLifStep .resetBySubtraction 1 1 a 2 = (1, 0) := by
    rw [discreteLifStep_succ, h1, fireSpike_def]
    have ha2 : a 2 = 0 := Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 0)
    rw [ha2, ite_eq_right (by norm_num)]
    dsimp only
    rw [ite_eq_left (by norm_num)]
    norm_num
  have htail : ∀ k : ℕ, discreteLifStep .resetBySubtraction 1 1 a (k + 3) = (0, 0) := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, discreteLifStep_succ, h2]
      have ha3 : a 3 = 0 := Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 0)
      rw [ha3, mul_zero, add_zero, fireSpike_zero_potential _ zero_lt_one]
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, discreteLifStep_succ, ih]
      have hak : a (k + 3 + 1) = 0 := Finsupp.single_eq_of_ne (by omega : k + 3 + 1 ≠ 0)
      rw [hak, mul_zero, add_zero, fireSpike_zero_potential _ zero_lt_one]
  ext n
  rw [discreteLif_apply .resetBySubtraction zero_lt_one zero_le_one le_rfl]
  rcases n with _ | _ | _ | k
  · rw [h0]; simp [b]
  · rw [h1]; simp [b]
  · rw [h2]; simp [b]
  · rw [htail k]
    simp [b, Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 0),
      Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 1),
      Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 2)]

end Papers.arxiv_2305_05772
