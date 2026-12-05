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
(, , `AlexSNN.tex:291-321`) of Moser & Lunglmayr
(`arXiv:2305.05772v1`), contrasting the literal Step 1–3 recurrence of Algorithm 1 with the
post-reset exponential decay recurrence.

## Main declarations

* `Papers.arxiv_2305_05772.discreteLifPaperDischarge`: literal threshold-gated discharge rule of
  Eq. `(\ref{eq:DisReset})` (`AlexSNN.tex:309-318`).
* `Papers.arxiv_2305_05772.discreteLifPaperStep`, `Papers.arxiv_2305_05772.discreteLifPaper`:
  literal Step 0–3 recurrence `u_{n+1} = β * u_n + a n - b_n` of Algorithm 1.
* `Papers.arxiv_2305_05772.discreteLifPaper_quantization_counterexample`: exact witness
  (`ϑ = 1`, `β = 9/10`, `a = 20 δ_0`, `b = 20 δ_1 - 2 δ_2`, `b_shifted = 20 δ_0 - 2 δ_1`)
  showing that `discreteLifPaper .resetToMod 1 (9/10) a n = b n` for all `n : ℕ` while both
  `‖b - a‖_{A, 9/10} > 1` and the 1-step-shifted discrepancy `‖b_shifted - a‖_{A, 9/10} > 1`.
* `Papers.arxiv_2305_05772.discreteLifStep`, `Papers.arxiv_2305_05772.discreteLif`,
  `Papers.arxiv_2305_05772.discreteLif_resetToMod_quantization`,
  `Papers.arxiv_2305_05772.discreteLif_nonvacuity_witness`: repaired discrete-time LIF
  recurrence `u_{n+1} = β * (u_n - b_n) + a (n + 1)`, its strict quantization bound `< ϑ`, and a
  multi-step non-vacuity witness.

## Source correspondence

* `AlexSNN.tex` (, ,
  lines 291–321; Section 3.2, line 470): `discreteLifPaperDischarge`, `discreteLifPaperStep`,
  `discreteLifPaper`, `discreteLifPaper_quantization_counterexample`, `discreteLifStep`,
  `discreteLif`, `discreteLif_resetToMod_quantization`, `discreteLif_nonvacuity_witness`.

## Formalization notes

* In  (`AlexSNN.tex:291-321`), Step 1 updates
  `u_{n+1} := β u_n + a_n - b_n` (subtracting `b_n` after decaying `u_n` by `β`), which violates
  the quantization bound of  claimed at line 470 even under 1-step
  output alignment (`discreteLifPaper_quantization_counterexample`). Under the post-reset decay
  recurrence `u_{n+1} := β (u_n - b_n) + a_{n+1}` (`discreteLif`),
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

/-- Literal discharge rule from Step 2–3 and Eq. `(\ref{eq:DisReset})` of Algorithm 1
(, `AlexSNN.tex:302-318`): returns `0` when `|u| < ϑ`, and otherwise
`u` (`resetToZero`), `sgn(u) ϑ` (`resetBySubtraction`), or `truncZero (u / ϑ) * ϑ`
(`resetToMod`). -/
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

/-- Literal Step 0–3 state recurrence from Algorithm 1 (,
`AlexSNN.tex:291-321`): `u_0 = 0`, `b_0 = 0`, `u_{n+1} = β * u_n + a n - b_n`, and
`b_{n+1} = discreteLifPaperDischarge mode ϑ u_{n+1}`, returning `(u_n, b_n)`. -/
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

/-- Discrete-time LIF operator `ℕ →₀ ℝ → ℕ →₀ ℝ` with post-reset exponential decay. -/
noncomputable def discreteLif (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  ∑ n ∈ a.support, Finsupp.single n ((discreteLifStep mode ϑ β a n).1)

theorem discreteLif_def (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) :
    discreteLif mode ϑ β a =
      ∑ n ∈ a.support, Finsupp.single n ((discreteLifStep mode ϑ β a n).1) := by
  rfl

/-- Output spikes of `discreteLif mode ϑ β a` occur only at support indices of `a`. -/
theorem discreteLif_support_subset (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ) :
    (discreteLif mode ϑ β a).support ⊆ a.support := by
  intro n hn
  rw [discreteLif_def, Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hn
  obtain ⟨k, hk, hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  by_cases h : k = n
  · exact h ▸ hk
  · exact False.elim (hkn (Finsupp.single_eq_of_ne fun heq ↦ h heq.symm))

/-- Evaluation of `discreteLif mode ϑ β a` at a support index `n ∈ a.support`. -/
@[simp]
theorem discreteLif_apply_of_mem_support (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ)
    {n : ℕ} (hn : n ∈ a.support) :
    discreteLif mode ϑ β a n = (discreteLifStep mode ϑ β a n).1 := by
  rw [discreteLif_def, finsupp_finset_sum_apply]
  refine (Finset.sum_eq_single n ?_ ?_).trans (Finsupp.single_eq_same)
  · intro k _ hkn
    exact Finsupp.single_eq_of_ne hkn.symm
  · intro h
    exact absurd hn h

/-- Evaluation of `discreteLif mode ϑ β a` at an index outside `a.support`. -/
theorem discreteLif_apply_of_notMem_support (mode : ResetMode) (ϑ β : ℝ) (a : ℕ →₀ ℝ)
    {n : ℕ} (hn : n ∉ a.support) : discreteLif mode ϑ β a n = 0 :=
  Finsupp.notMem_support_iff.mp fun hm ↦ hn (discreteLif_support_subset mode ϑ β a hm)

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
      rw [dampedSeqPartialSum_zero_index, Finsupp.sub_apply]
      by_cases h0 : 0 ∈ a.support
      · rw [discreteLif_apply_of_mem_support _ _ _ _ h0, discreteLifStep_zero,
          fireSpike_resetToMod_eq hϑ]
      · have ha0 : a 0 = 0 := Finsupp.notMem_support_iff.mp h0
        rw [discreteLif_apply_of_notMem_support _ _ _ _ h0, discreteLifStep_zero, ha0, sub_zero,
          fireSpike_zero_potential _ hϑ]
    | succ n ih =>
      rw [dampedSeqPartialSum_step, ih, Finsupp.sub_apply]
      by_cases hn : n + 1 ∈ a.support
      · rw [discreteLif_apply_of_mem_support _ _ _ _ hn, discreteLifStep_succ,
          fireSpike_resetToMod_eq hϑ]
        ring
      · have han : a (n + 1) = 0 := Finsupp.notMem_support_iff.mp hn
        rw [discreteLif_apply_of_notMem_support _ _ _ _ hn, discreteLifStep_succ, han, sub_zero,
          fireSpike_resetToMod_eq hϑ]
        have hres_lt : |(discreteLifStep .resetToMod ϑ β a n).2| < ϑ := by
          cases n <;> exact abs_fireSpike_resetToMod_snd_lt hϑ _
        have hmul_lt : |β * (discreteLifStep .resetToMod ϑ β a n).2 + 0| < ϑ := by
          rw [add_zero, abs_mul, abs_of_nonneg hβ0]
          calc
            β * |(discreteLifStep .resetToMod ϑ β a n).2|
              ≤ 1 * |(discreteLifStep .resetToMod ϑ β a n).2| :=
                mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
            _ = |(discreteLifStep .resetToMod ϑ β a n).2| := one_mul _
            _ < ϑ := hres_lt
        have htr : Real.truncZero ((β * (discreteLifStep .resetToMod ϑ β a n).2 + 0) / ϑ) = 0 := by
          rw [Real.truncZero_eq_sign_mul_floor_abs]
          have hfl0 : ⌊|(β * (discreteLifStep .resetToMod ϑ β a n).2 + 0) / ϑ|⌋ = 0 :=
            Int.floor_eq_zero_iff.mpr ⟨abs_nonneg _, by
              rwa [abs_div, abs_of_pos hϑ, div_lt_one hϑ]⟩
          rw [hfl0]
          simp
        rw [htr]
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
  have hsupp : a.support = {0, 1} := by
    ext n
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases n with _ | _ | n
    · simp [ha0]
    · simp [ha1]
    · simp [a]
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
    rw [discreteLif_def, hsupp, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hstep0, hstep1]
  have hsub : b - a = Finsupp.single 0 (-(1 / 2) : ℝ) := by
    ext n
    rcases n with _ | _ | n
    · simp [a, b]; norm_num
    · simp [a, b]
    · simp [a, b]
  have hnorm : alexiewiczSeqNorm (1 / 2) (discreteLif .resetToMod 1 (1 / 2) a - a) = 1 / 2 := by
    rw [hlif, hsub, alexiewiczSeqNorm_single]; norm_num
  exact ⟨hlif, by rw [hstep1], hnorm, by rw [hnorm]; norm_num⟩

end Papers.arxiv_2305_05772
