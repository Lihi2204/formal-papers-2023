module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2310_16657/README.md.
-/

public import Papers.arxiv_2310_16657.PathLaw
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

import PaperLib.Probability.Independence.BorelCantelli
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-!
# Hitting Times, Bachelier–Lévy Tail Bound, and Stopping-Time Growth Rate

This module develops hitting-time and unit-step path API on canonical integer path space,
proves the Bachelier–Lévy hitting-time tail bound under the canonical simple symmetric random
walk law, and establishes the almost-sure growth rate of first hitting times
`σ_n = inf {k ≥ 0 : S_k = n}`, formalizing Lemma 3.5 of Ze-Chun Hu,
Xue Peng, Renming Song, and Yuan Tan, *The asymptotic behavior of rarely visited edges of the
simple random walk* (`arXiv:2310.16657v2`).

## Main definitions

- `Papers.arxiv_2310_16657.hitTime`: first hitting time of `z : ℤ` from time `0` on `ℕ → ℤ`.
- `Papers.arxiv_2310_16657.IsUnitStepUpTo`: unit-step path predicate up to a finite horizon.
- `Papers.arxiv_2310_16657.IsUnitStepPath`: unit-step path predicate for all times.
- `Papers.arxiv_2310_16657.canonLaw`: canonical path law of the simple symmetric random walk on
  `ℤ` started at `0`.

## Main results

- `Papers.arxiv_2310_16657.real_hitTime_gt_le`: Bachelier–Lévy tail bound
  `P(hitTime m > T) ≤ 3 (2m + 1) / √T`.
- `Papers.arxiv_2310_16657.ae_hitTime_nat_ne_top`: almost-sure finiteness of `hitTime m`.
- `Papers.arxiv_2310_16657.lem_stopping_time` and
  `Papers.arxiv_2310_16657.lem_stopping_time_ae`: for every `q > 2`, almost surely all hitting
  times `σ_n` are finite and `σ_n / n^q → 0` as `n → ∞` (sharp repair of Lemma 3.5).
- `Papers.arxiv_2310_16657.lem_stopping_time_literal_disproof`: disproof of the literal display
  in Lemma 3.5 with limit `1` instead of `0`.
- `Papers.arxiv_2310_16657.lem_stopping_time_witness`: non-vacuity witness instantiating
  `IsSimpleSymmRandomWalk`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, Lemma 3.5 (`\label{lem: stopping time}`, lines 749–752) and Appendix proof
  (lines 1070–1096): `lem_stopping_time`, `lem_stopping_time_ae`,
  `lem_stopping_time_literal_disproof`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Hitting times and unit-step path properties on canonical path space -/

section HittingTimes

/-- First hitting time of `z : ℤ` from time `0` for a path `w : ℕ → ℤ`. -/
@[expose] noncomputable def hitTime (z : ℤ) (w : ℕ → ℤ) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun k u ↦ u k) {z} 0 w

/-- The first hitting time `hitTime z` is a stopping time for the coordinate filtration. -/
theorem isStoppingTime_hitTime (z : ℤ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) (hitTime z) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter MeasurableSet.of_discrete

/-- The first hitting time `hitTime z` is measurable on integer path space. -/
theorem measurable_hitTime (z : ℤ) : Measurable (hitTime z) :=
  (isStoppingTime_hitTime z).measurable'

/-- On finite `WithTop ℕ` values, `untopD 0` agrees with `untopA`. -/
theorem untopD_eq_untopA_of_ne_top {x : WithTop ℕ} (hx : x ≠ ⊤) :
    x.untopD 0 = x.untopA := by
  cases x with
  | top => exact (hx rfl).elim
  | coe n => rfl

/-- Whenever `hitTime z w ≠ ⊤`, the path `w` hits `z` at time `(hitTime z w).untopD 0`. -/
theorem hitTime_untopD_eq {z : ℤ} {w : ℕ → ℤ} (hw : hitTime z w ≠ ⊤) :
    w ((hitTime z w).untopD 0) = z := by
  rw [untopD_eq_untopA_of_ne_top hw]
  exact MeasureTheory.hittingAfter_mem_set_of_ne_top hw

/-- Whenever `hitTime z w ≠ ⊤`, coercing `(hitTime z w).untopD 0` back to `WithTop ℕ` recovers
`hitTime z w`. -/
theorem coe_untopD_hitTime {z : ℤ} {w : ℕ → ℤ} (hw : hitTime z w ≠ ⊤) :
    (((hitTime z w).untopD 0 : ℕ) : WithTop ℕ) = hitTime z w := by
  cases h : hitTime z w with
  | top => exact (hw h).elim
  | coe n => rfl

/-- Predicate asserting that `w 0 = 0` and all steps `w (m + 1) - w m` for `m < N` lie in
`{1, -1}`. -/
@[expose] def IsUnitStepUpTo (N : ℕ) (w : ℕ → ℤ) : Prop :=
  w 0 = 0 ∧ ∀ m < N, w (m + 1) - w m = 1 ∨ w (m + 1) - w m = -1

/-- Predicate asserting that `w 0 = 0` and every step `w (m + 1) - w m` lies in `{1, -1}`. -/
@[expose] def IsUnitStepPath (w : ℕ → ℤ) : Prop :=
  w 0 = 0 ∧ ∀ m : ℕ, w (m + 1) - w m = 1 ∨ w (m + 1) - w m = -1

/-- Any unit-step path satisfies `IsUnitStepUpTo N` for every horizon `N`. -/
theorem IsUnitStepPath.to_upTo {w : ℕ → ℤ} (hw : IsUnitStepPath w) (N : ℕ) :
    IsUnitStepUpTo N w :=
  ⟨hw.1, fun m _ ↦ hw.2 m⟩

/-- Discrete intermediate value theorem for unit-step paths up to time `t`. -/
theorem exists_eq_of_isUnitStepUpTo {t : ℕ} {w : ℕ → ℤ} (hw : IsUnitStepUpTo t w)
    {z : ℤ} (hz0 : 0 ≤ z) (hzt : z ≤ w t) : ∃ s ≤ t, w s = z := by
  induction t with
  | zero =>
    rw [hw.1] at hzt
    exact ⟨0, le_rfl, by rw [hw.1]; omega⟩
  | succ t ih =>
    have hw' : IsUnitStepUpTo t w := ⟨hw.1, fun m hm ↦ hw.2 m (Nat.lt_succ_of_lt hm)⟩
    rcases le_or_gt z (w t) with hle | hgt
    · rcases ih hw' hle with ⟨s, hst, hsz⟩
      exact ⟨s, Nat.le_succ_of_le hst, hsz⟩
    · have hstep := hw.2 t (Nat.lt_succ_self t)
      exact ⟨t + 1, le_rfl, by omega⟩

/-- Before hitting `z ≥ 0`, a unit-step path stays strictly below `z`. -/
theorem lt_of_lt_hitTime_of_isUnitStepUpTo {t : ℕ} {w : ℕ → ℤ} (hw : IsUnitStepUpTo t w)
    {z : ℤ} (hz0 : 0 ≤ z) (ht : (t : WithTop ℕ) < hitTime z w) : w t < z := by
  by_contra hle
  push Not at hle
  rcases exists_eq_of_isUnitStepUpTo hw hz0 hle with ⟨s, hst, hsz⟩
  have hle' : hitTime z w ≤ (t : WithTop ℕ) :=
    (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le s) hsz).trans (WithTop.coe_le_coe.mpr hst)
  exact not_lt_of_ge hle' ht

end HittingTimes

/-! ### Bachelier–Lévy hitting-time tail bound and almost-sure finiteness -/

section HittingTailBound

/-- Canonical path law of the simple symmetric random walk on `ℤ` started at `0`. -/
@[expose] noncomputable def canonLaw : Measure (ℕ → ℤ) :=
  markovChainLaw (Measure.dirac 0) (integerWalk fairProb)

/-- The canonical random-walk path law `canonLaw` is a probability measure. -/
instance instIsProbabilityMeasure_canonLaw : IsProbabilityMeasure canonLaw := by
  unfold canonLaw; infer_instance

private lemma centralBinom_mul_half_pow_le_three_div_sqrt (T : ℕ) (hT : 1 ≤ T) (k : ℕ)
    (hk : k ≤ T) : (T.choose k : ℝ) * (1 / 2 : ℝ) ^ T ≤ 3 / Real.sqrt T := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  rcases Nat.even_or_odd T with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hm1 : 1 ≤ m := by omega
    have hchoose : (m + m).choose k ≤ m.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, ← two_mul]
      convert Nat.choose_le_middle k (2 * m) using 2
      omega
    have hcb_sq := TauCeti.centralBinom_div_four_pow_sq_le m
    have hpow : (1 / 2 : ℝ) ^ (m + m) = 1 / (4 : ℝ) ^ m := by
      rw [← two_mul, pow_mul]
      norm_num
      rw [one_div, inv_pow]
    have hval : ((m + m).choose k : ℝ) * (1 / 2 : ℝ) ^ (m + m) ≤ (m.centralBinom : ℝ) / 4 ^ m := by
      rw [hpow]
      have hc : (((m + m).choose k : ℝ)) ≤ (m.centralBinom : ℝ) := by exact_mod_cast hchoose
      have hpos4 : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ m := by positivity
      calc
        ((m + m).choose k : ℝ) * (1 / (4 : ℝ) ^ m)
          ≤ (m.centralBinom : ℝ) * (1 / (4 : ℝ) ^ m) := by gcongr
        _ = (m.centralBinom : ℝ) / 4 ^ m := by ring
    have hsq_le : ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 ≤ (3 / Real.sqrt (m + m : ℕ)) ^ 2 := by
      have h1 : ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 ≤ 3 ^ 2 / ((m + m : ℕ) : ℝ) := by
        refine hcb_sq.trans ?_
        rw [div_le_div_iff₀ (by positivity) hT_pos]
        have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        push_cast
        nlinarith
      rw [div_pow (3 : ℝ) (Real.sqrt (m + m : ℕ)), Real.sq_sqrt hT_pos.le]
      exact h1
    have hsqrt_le : (m.centralBinom : ℝ) / 4 ^ m ≤ 3 / Real.sqrt (m + m : ℕ) := by
      calc
        (m.centralBinom : ℝ) / 4 ^ m ≤ Real.sqrt (((m.centralBinom : ℝ) / 4 ^ m) ^ 2) :=
          Real.le_sqrt_of_sq_le le_rfl
        _ ≤ Real.sqrt ((3 / Real.sqrt (m + m : ℕ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = 3 / Real.sqrt (m + m : ℕ) := Real.sqrt_sq (by positivity)
    exact hval.trans hsqrt_le
  · subst hm
    have hchoose1 : (2 * m + 1).choose k ≤ (2 * m + 1).choose m := by
      convert Nat.choose_le_middle k (2 * m + 1) using 2
      omega
    have hchoose2 : (2 * m + 1).choose m ≤ (m + 1).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Nat.choose_succ_succ]
      omega
    have hcb_sq := TauCeti.centralBinom_div_four_pow_sq_le (m + 1)
    have hpow : (1 / 2 : ℝ) ^ (2 * m + 1) = 2 * (1 / (4 : ℝ) ^ (m + 1)) := by
      have h2 : (1 / 2 : ℝ) ^ (2 * m + 1) * (4 : ℝ) ^ (m + 1) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
        calc
          (1 / 2 : ℝ) ^ (2 * m + 1) * (2 ^ (2 * m + 1) * 2)
            = ((1 / 2 : ℝ) * 2) ^ (2 * m + 1) * 2 := by rw [← mul_assoc, ← mul_pow]
          _ = 2 := by norm_num
      rw [mul_one_div, eq_div_iff (by positivity)]
      exact h2
    have hval : ((2 * m + 1).choose k : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) ≤
        2 * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1)) := by
      rw [hpow]
      have hc : (((2 * m + 1).choose k : ℝ)) ≤ ((m + 1).centralBinom : ℝ) := by
        exact_mod_cast hchoose1.trans hchoose2
      have hpos4 : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ (m + 1) := by positivity
      calc
        ((2 * m + 1).choose k : ℝ) * (2 * (1 / (4 : ℝ) ^ (m + 1)))
          ≤ ((m + 1).centralBinom : ℝ) * (2 * (1 / (4 : ℝ) ^ (m + 1))) := by gcongr
        _ = 2 * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1)) := by ring
    have hsq_le : (2 * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1))) ^ 2 ≤
        (3 / Real.sqrt (2 * m + 1 : ℕ)) ^ 2 := by
      have h4 :
          (2 * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1))) ^ 2 ≤
            4 * (1 / ((m + 1 : ℕ) + 1)) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        gcongr
      rw [div_pow, Real.sq_sqrt hT_pos.le]
      refine h4.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hT_pos]
      have hm_real : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      nlinarith
    have hsqrt_le : 2 * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1)) ≤
        3 / Real.sqrt (2 * m + 1 : ℕ) := by
      calc
        2 * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1))
          ≤ Real.sqrt ((2 * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1))) ^ 2) :=
            Real.le_sqrt_of_sq_le le_rfl
        _ ≤ Real.sqrt ((3 / Real.sqrt (2 * m + 1 : ℕ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = 3 / Real.sqrt (2 * m + 1 : ℕ) := Real.sqrt_sq (by positivity)
    exact hval.trans hsqrt_le

private lemma singleton_prob_le_three_div_sqrt (T : ℕ) (hT : 1 ≤ T) (z : ℤ) :
    canonLaw.real {w | w T = z} ≤ 3 / Real.sqrt T := by
  have heval : canonLaw.map (fun w : ℕ → ℤ ↦ w T) =
      (binomial T fairProb).map (fun k : ℕ ↦ 0 + 2 * (k : ℤ) - T) :=
    integerWalk_markovChainLaw_map_eval fairProb T 0
  have hmeas_eval : Measurable (fun w : ℕ → ℤ ↦ w T) := measurable_pi_apply T
  have hmeas_lin : Measurable (fun k : ℕ ↦ 0 + 2 * (k : ℤ) - T) := Measurable.of_discrete
  have hm : canonLaw {w | w T = z} =
      (binomial T fairProb) ((fun k : ℕ ↦ 0 + 2 * (k : ℤ) - T) ⁻¹' {z}) := by
    change canonLaw ((fun w : ℕ → ℤ ↦ w T) ⁻¹' {z}) = _
    rw [← Measure.map_apply hmeas_eval (measurableSet_singleton z), heval,
      Measure.map_apply hmeas_lin (measurableSet_singleton z)]
  by_cases hex : ∃ k ≤ T, z = 0 + 2 * (k : ℤ) - T
  · rcases hex with ⟨k, hkT, hzk⟩
    have hpre : ((fun k : ℕ ↦ 0 + 2 * (k : ℤ) - T) ⁻¹' {z}) = {k} := by
      ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
    rw [measureReal_def, hm, hpre, binomial_singleton, coe_fairProb]
    have hsub : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have hpow : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (T - k) = (1 / 2 : ℝ) ^ T := by
      rw [← pow_add, Nat.add_sub_of_le hkT]
    rw [hsub, mul_assoc, hpow, ENNReal.toReal_ofReal (by positivity)]
    exact centralBinom_mul_half_pow_le_three_div_sqrt T hT k hkT
  · have hnull : (binomial T fairProb) ((fun k : ℕ ↦ 0 + 2 * (k : ℤ) - T) ⁻¹' {z}) = 0 := by
      refine measure_mono_null (t := {k : ℕ | T < k}) ?_ ?_
      · intro k hk
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
        exact lt_of_not_ge fun hkT ↦ hex ⟨k, hkT, hk.symm⟩
      · have h := ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial T fairProb))
        simpa only [ae_iff, Set.compl_ofPred, id_eq, not_le] using h
    rw [measureReal_def, hm, hnull, ENNReal.toReal_zero]
    positivity

/-- Bachelier–Lévy tail bound for the hitting time of `m : ℕ` under `canonLaw`:
`P(hitTime m > T) ≤ 3 (2m + 1) / √T` for all `T ≥ 1`. -/
theorem real_hitTime_gt_le (m T : ℕ) (hT : 1 ≤ T) :
    canonLaw.real {w | (T : WithTop ℕ) < hitTime (m : ℤ) w} ≤
      3 * (2 * (m : ℝ) + 1) / Real.sqrt T := by
  have hmeas_le : MeasurableSet {w : ℕ → ℤ | hitTime (m : ℤ) w ≤ (T : WithTop ℕ)} :=
    (measurable_hitTime (m : ℤ)) measurableSet_Iic
  have hcompl : {w : ℕ → ℤ | (T : WithTop ℕ) < hitTime (m : ℤ) w} =
      {w : ℕ → ℤ | hitTime (m : ℤ) w ≤ (T : WithTop ℕ)}ᶜ := by
    ext w; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas_le]
  simp only [canonLaw, hitTime]
  rw [TauCeti.Probability.integerWalk_markovChainLaw_real_hittingAfter_le coe_fairProb
    (Nat.cast_nonneg m) T]
  let _ : IsSimpleSymmRandomWalk canonLaw coordWalk := instIsSimpleSymmRandomWalkAt_markovChainLaw 0
  let _ : IsSimpleSymmRandomWalk canonLaw (fun n (w : ℕ → ℤ) ↦ -w n) :=
    IsSimpleSymmRandomWalk.neg (P := canonLaw) (S := coordWalk)
  have hsymm : canonLaw.real {w : ℕ → ℤ | w T < -(m : ℤ)} =
      canonLaw.real {w : ℕ → ℤ | (m : ℤ) < w T} := by
    have hpre1 : {w : ℕ → ℤ | w T < -(m : ℤ)} =
        (fun w n ↦ -w n) ⁻¹' {u : ℕ → ℤ | (m : ℤ) < u T} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; omega
    have hpre2 : {w : ℕ → ℤ | (m : ℤ) < w T} =
        (fun w n ↦ w n) ⁻¹' {u : ℕ → ℤ | (m : ℤ) < u T} := rfl
    have hm_gt : MeasurableSet {u : ℕ → ℤ | (m : ℤ) < u T} :=
      measurableSet_lt measurable_const (measurable_pi_apply T)
    rw [hpre1, hpre2]
    exact measureReal_preimage_path_eq (P := canonLaw) (P' := canonLaw)
      (S := fun n w ↦ -w n) (S' := coordWalk) (x := 0) hm_gt
  have hpart : (1 : ℝ) = canonLaw.real {w : ℕ → ℤ | w T < -(m : ℤ)} +
      canonLaw.real {w : ℕ → ℤ | -(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ)} +
      canonLaw.real {w : ℕ → ℤ | (m : ℤ) < w T} := by
    have hmeas1 : MeasurableSet {w : ℕ → ℤ | w T < -(m : ℤ)} :=
      measurableSet_lt (measurable_pi_apply T) measurable_const
    have hmeas2 : MeasurableSet {w : ℕ → ℤ | -(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ)} :=
      (measurableSet_le measurable_const (measurable_pi_apply T)).inter
        (measurableSet_le (measurable_pi_apply T) measurable_const)
    have hmeas3 : MeasurableSet {w : ℕ → ℤ | (m : ℤ) < w T} :=
      measurableSet_lt measurable_const (measurable_pi_apply T)
    have hdisj12 : Disjoint {w : ℕ → ℤ | w T < -(m : ℤ)}
        {w : ℕ → ℤ | -(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ)} :=
      Set.disjoint_left.mpr fun w h1 h2 ↦ by
        change w T < -(m : ℤ) at h1; change -(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ) at h2; omega
    have hdisj123 : Disjoint ({w : ℕ → ℤ | w T < -(m : ℤ)} ∪
        {w : ℕ → ℤ | -(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ)}) {w : ℕ → ℤ | (m : ℤ) < w T} :=
      Set.disjoint_left.mpr fun w h12 h3 ↦ by
        change (w T < -(m : ℤ) ∨ (-(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ))) at h12
        change (m : ℤ) < w T at h3
        omega
    have huniv : {w : ℕ → ℤ | w T < -(m : ℤ)} ∪
        {w : ℕ → ℤ | -(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ)} ∪
        {w : ℕ → ℤ | (m : ℤ) < w T} = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [← probReal_univ (μ := canonLaw), ← huniv,
      measureReal_union hdisj123 hmeas3, measureReal_union hdisj12 hmeas2]
  have hmid : canonLaw.real {w : ℕ → ℤ | -(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ)} ≤
      3 * (2 * (m : ℝ) + 1) / Real.sqrt T := by
    have heq_biUnion : {w : ℕ → ℤ | -(m : ℤ) ≤ w T ∧ w T ≤ (m : ℤ)} =
        ⋃ z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), {w : ℕ → ℤ | w T = z} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨w T, h, rfl⟩, fun ⟨z, hz, hwz⟩ ↦ hwz ▸ hz⟩
    rw [heq_biUnion]
    refine (measureReal_biUnion_finset_le (Finset.Icc (-(m : ℤ)) (m : ℤ))
      (fun z ↦ {w : ℕ → ℤ | w T = z})).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.Icc (-(m : ℤ)) (m : ℤ))
      fun z _ ↦ singleton_prob_le_three_div_sqrt T hT z
    refine hsum.trans_eq ?_
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have heq_nonneg : 0 ≤ canonLaw.real {w : ℕ → ℤ | w T = (m : ℤ)} := measureReal_nonneg
  change 1 - (2 * canonLaw.real {w | (m : ℤ) < w T} + canonLaw.real {w | w T = (m : ℤ)}) ≤
    3 * (2 * (m : ℝ) + 1) / Real.sqrt T
  linarith

/-- Almost surely under `canonLaw`, the walk hits every nonnegative integer `m : ℕ` in finite
time. -/
theorem ae_hitTime_nat_ne_top (m : ℕ) : ∀ᵐ w ∂canonLaw, hitTime (m : ℤ) w ≠ ⊤ := by
  have hnull : canonLaw.real {w : ℕ → ℤ | hitTime (m : ℤ) w = ⊤} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have htend : Tendsto (fun T : ℕ ↦ 3 * (2 * (m : ℝ) + 1) / Real.sqrt T) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun T : ℕ ↦ Real.sqrt T) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := 3 * (2 * (m : ℝ) + 1))).div_atTop hsqrt
    have hle_zero : ∀ T : ℕ, 1 ≤ T → canonLaw.real {w : ℕ → ℤ | hitTime (m : ℤ) w = ⊤} ≤
        3 * (2 * (m : ℝ) + 1) / Real.sqrt T := by
      intro T hT
      refine (measureReal_mono (fun w hw ↦ ?_) (measure_ne_top _ _)).trans
        (real_hitTime_gt_le m T hT)
      change hitTime (m : ℤ) w = ⊤ at hw
      change (T : WithTop ℕ) < hitTime (m : ℤ) w
      rw [hw]; exact WithTop.coe_lt_top T
    exact ge_of_tendsto htend ((eventually_ge_atTop 1).mono hle_zero)
  rw [measureReal_eq_zero_iff] at hnull
  exact ae_iff.mpr (by simpa [ne_eq, not_not] using hnull)

end HittingTailBound

/-! ### Stopping-time growth rate (Lemma 3.5) -/

section StoppingTimeLemma

private lemma hitTime_mono_of_isUnitStepPath {w : ℕ → ℤ} (hw : IsUnitStepPath w)
    {n m : ℕ} (hnm : n ≤ m) (hm : hitTime (m : ℤ) w ≠ ⊤) :
    hitTime (n : ℤ) w ≤ hitTime (m : ℤ) w := by
  set t := (hitTime (m : ℤ) w).untopD 0
  have hwt : w t = (m : ℤ) := hitTime_untopD_eq hm
  have hle_wt : (n : ℤ) ≤ w t := by rw [hwt]; exact_mod_cast hnm
  rcases exists_eq_of_isUnitStepUpTo (hw.to_upTo t) (Nat.cast_nonneg n) hle_wt with ⟨s, hst, hws⟩
  calc
    hitTime (n : ℤ) w ≤ (s : WithTop ℕ) :=
      MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le s) hws
    _ ≤ (t : WithTop ℕ) := WithTop.coe_le_coe.mpr hst
    _ = hitTime (m : ℤ) w := coe_untopD_hitTime hm

private lemma ae_dyadic_hitTime_le {p : ℝ} (hp : 2 < p) :
    ∀ᵐ w ∂canonLaw, ∀ᶠ (j : ℕ) in Filter.atTop,
      hitTime ((2 ^ j : ℕ) : ℤ) w ≤ ((⌊(2 : ℝ) ^ ((j : ℝ) * p)⌋₊ : ℕ) : WithTop ℕ) := by
  let T : ℕ → ℕ := fun j ↦ ⌊(2 : ℝ) ^ ((j : ℝ) * p)⌋₊
  let B : ℕ → Set (ℕ → ℤ) := fun j ↦
    {w | ((T j : ℕ) : WithTop ℕ) < hitTime ((2 ^ j : ℕ) : ℤ) w}
  let r : ℝ := (2 : ℝ) ^ (-(p / 2 - 1))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB_bound : ∀ j ≥ 1, canonLaw.real (B j) ≤ 18 * r ^ j := fun j hj ↦ by
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * p) := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((j : ℝ) * p) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hT_ge4 : 4 ≤ T j := Nat.le_floor hpow_ge4
    have hT1 : 1 ≤ T j := by omega
    have hT_pos : (0 : ℝ) < (T j : ℝ) := by exact_mod_cast hT1
    have hT_real : (1 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) * p) ≤ (T j : ℝ) := by
      have hlt : (2 : ℝ) ^ ((j : ℝ) * p) - 1 < (T j : ℝ) := by
        linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ ((j : ℝ) * p))]
      linarith
    set a : ℝ := (2 : ℝ) ^ ((j : ℝ) * (p / 2))
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have ha_sq : a ^ 2 = (2 : ℝ) ^ ((j : ℝ) * p) := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hsqrt_ge : a / 2 ≤ Real.sqrt (T j : ℝ) := by
      have hsq : (a / 2) ^ 2 ≤ (T j : ℝ) := by
        calc
          (a / 2) ^ 2 = (1 / 4 : ℝ) * a ^ 2 := by ring
          _ = (1 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) * p) := by rw [ha_sq]
          _ ≤ (T j : ℝ) := hT_real
      calc
        a / 2 = Real.sqrt ((a / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (T j : ℝ) := Real.sqrt_le_sqrt hsq
    have hnum : 3 * (2 * ((2 ^ j : ℕ) : ℝ) + 1) ≤ 9 * (2 : ℝ) ^ j := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      push_cast; linarith
    have hratio : (2 : ℝ) ^ j / a = r ^ j := by
      dsimp [a, r]
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      have hexp : (j : ℝ) - (j : ℝ) * (p / 2) = (-(p / 2 - 1)) * (j : ℝ) := by ring
      rw [hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    refine (real_hitTime_gt_le (2 ^ j) (T j) hT1).trans ?_
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hT_pos)]
    calc
      3 * (2 * ((2 ^ j : ℕ) : ℝ) + 1) ≤ 9 * (2 : ℝ) ^ j := hnum
      _ = (18 * ((2 : ℝ) ^ j / a)) * (a / 2) := by field_simp [ha_pos.ne']; ring
      _ = (18 * r ^ j) * (a / 2) := by rw [hratio]
      _ ≤ (18 * r ^ j) * Real.sqrt (T j : ℝ) := by gcongr
  have hsum : Summable (fun j : ℕ ↦ canonLaw.real (B j)) := by
    have hgeom : Summable (fun j : ℕ ↦ 18 * r ^ j) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left 18
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun j ↦ hB_bound (j + 1) (by omega)) ((summable_nat_add_iff 1).mpr hgeom)
  have hlim_zero := ProbabilityTheory.measureReal_limsup_eq_zero_of_summable hsum
  rw [measureReal_eq_zero_iff (measure_ne_top canonLaw _)] at hlim_zero
  have hcompl : ∀ᵐ w ∂canonLaw, w ∉ Filter.limsup B Filter.atTop :=
    ae_iff.mpr (by simpa using hlim_zero)
  refine hcompl.mono fun w hw ↦ ?_
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hw
  have hnot : ¬ (w ∈ ⨅ n, ⨆ i, ⨆ (_ : i ≥ n), B i) := hw
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_forall, not_exists, not_lt, B] at hnot
  rcases hnot with ⟨J, hJ⟩
  exact eventually_atTop.mpr ⟨J, fun j hj ↦ hJ j hj⟩

private def stoppingTimeEvent (q : ℝ) : Set (ℕ → ℤ) :=
  {w | (∀ n : ℕ, hitTime (n : ℤ) w ≠ ⊤) ∧
    Filter.Tendsto (fun n : ℕ ↦ (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q)
      Filter.atTop (𝓝 0)}

private lemma measurableSet_stoppingTimeEvent (q : ℝ) : MeasurableSet (stoppingTimeEvent q) := by
  have hmeas_fin : MeasurableSet {w : ℕ → ℤ | ∀ n : ℕ, hitTime (n : ℤ) w ≠ ⊤} := by
    have heq : {w : ℕ → ℤ | ∀ n : ℕ, hitTime (n : ℤ) w ≠ ⊤} =
        ⋂ n : ℕ, {w : ℕ → ℤ | hitTime (n : ℤ) w ≠ ⊤} := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      (measurable_hitTime (n : ℤ)) (measurableSet_singleton ⊤).compl
  have hmeas_f : ∀ n : ℕ,
      Measurable (fun w : ℕ → ℤ ↦ (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q) :=
    fun n ↦
    (measurable_of_countable (fun x : WithTop ℕ ↦ ((x.untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q)).comp
      (measurable_hitTime (n : ℤ))
  have hmeas_tend : MeasurableSet {w : ℕ → ℤ | Filter.Tendsto
      (fun n : ℕ ↦ (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q)
        Filter.atTop (𝓝 0)} := by
    have heq : {w : ℕ → ℤ | Filter.Tendsto
        (fun n : ℕ ↦ (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q)
          Filter.atTop (𝓝 0)} =
        ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
          {w : ℕ → ℤ |
            (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q < 1 / ((m : ℝ) + 1)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
        Real.dist_eq, sub_zero]
      have habs : ∀ n : ℕ, |(((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q| =
          (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q :=
        fun n ↦ abs_of_nonneg (by positivity)
      simp_rw [habs]
      constructor
      · intro h m
        exact h (1 / ((m : ℝ) + 1)) (by positivity)
      · intro h ε hε
        rcases exists_nat_one_div_lt hε with ⟨m, hm⟩
        rcases h m with ⟨N, hN⟩
        exact ⟨N, fun n hn ↦ (hN n hn).trans hm⟩
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hmeas_f n) measurable_const
  exact hmeas_fin.inter hmeas_tend

private lemma ae_mem_stoppingTimeEvent_canonLaw {q : ℝ} (hq : 2 < q) :
    ∀ᵐ w ∂canonLaw, w ∈ stoppingTimeEvent q := by
  let _ : IsSimpleSymmRandomWalk canonLaw coordWalk := instIsSimpleSymmRandomWalkAt_markovChainLaw 0
  set p : ℝ := (2 + q) / 2
  have hp2 : 2 < p := by dsimp [p]; linarith
  have hpq : p < q := by dsimp [p]; linarith
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hae_ev := ae_dyadic_hitTime_le hp2
  have hae_fin : ∀ᵐ w ∂canonLaw, ∀ n : ℕ, hitTime (n : ℤ) w ≠ ⊤ :=
    ae_all_iff.mpr ae_hitTime_nat_ne_top
  have hae_unit : ∀ᵐ w ∂canonLaw, IsUnitStepPath w :=
    ae_unit_steps (P := canonLaw) (S := coordWalk) (x := 0)
  filter_upwards [hae_ev, hae_fin, hae_unit] with w hw_ev hw_fin hw_unit
  refine ⟨hw_fin, ?_⟩
  rcases eventually_atTop.mp hw_ev with ⟨J, hJ⟩
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q ≤
        (2 : ℝ) ^ p * (n : ℝ) ^ (-(q - p)) := by
    filter_upwards [eventually_ge_atTop (max (2 ^ J) 1)] with n hn
    have hnJ : 2 ^ J ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    set j : ℕ := Nat.log 2 n + 1
    have hJj : J ≤ j := (Nat.le_log_of_pow_le (by norm_num) hnJ).trans (Nat.le_succ _)
    have hn_lt : n < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2j_le : 2 ^ j ≤ 2 * n := by
      have hlog_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      calc
        2 ^ j = 2 ^ Nat.log 2 n * 2 := by rw [pow_succ]
        _ ≤ n * 2 := Nat.mul_le_mul_right 2 hlog_le
        _ = 2 * n := Nat.mul_comm n 2
    have hhit_le : hitTime (n : ℤ) w ≤ ((⌊(2 : ℝ) ^ ((j : ℝ) * p)⌋₊ : ℕ) : WithTop ℕ) :=
      (hitTime_mono_of_isUnitStepPath hw_unit hn_lt.le (hw_fin (2 ^ j))).trans (hJ j hJj)
    have huntop_le : (hitTime (n : ℤ) w).untopD 0 ≤ ⌊(2 : ℝ) ^ ((j : ℝ) * p)⌋₊ :=
      WithTop.coe_le_coe.mp ((coe_untopD_hitTime (hw_fin n)).symm ▸ hhit_le)
    have huntop_real : (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p * (n : ℝ) ^ p := by
      have h1 : (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) ≤
          (⌊(2 : ℝ) ^ ((j : ℝ) * p)⌋₊ : ℝ) := by
        exact_mod_cast huntop_le
      have h2 : (⌊(2 : ℝ) ^ ((j : ℝ) * p)⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * p) :=
        Nat.floor_le (by positivity)
      have h3 : (2 : ℝ) ^ ((j : ℝ) * p) = ((2 : ℝ) ^ j) ^ p := by
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h4 : ((2 : ℝ) ^ j) ^ p ≤ (2 * (n : ℝ)) ^ p := by
        refine Real.rpow_le_rpow (by positivity) ?_ hp0
        exact_mod_cast h2j_le
      have h5 : (2 * (n : ℝ)) ^ p = (2 : ℝ) ^ p * (n : ℝ) ^ p :=
        Real.mul_rpow (by norm_num) hn_pos.le
      linarith
    have hdiv_eq : ((2 : ℝ) ^ p * (n : ℝ) ^ p) / (n : ℝ) ^ q =
        (2 : ℝ) ^ p * (n : ℝ) ^ (-(q - p)) := by
      rw [mul_div_assoc, ← Real.rpow_sub hn_pos]
      congr 2; ring
    calc
      (((hitTime (n : ℤ) w).untopD 0 : ℕ) : ℝ) / (n : ℝ) ^ q
        ≤ ((2 : ℝ) ^ p * (n : ℝ) ^ p) / (n : ℝ) ^ q := by gcongr
      _ = (2 : ℝ) ^ p * (n : ℝ) ^ (-(q - p)) := hdiv_eq
  have htend_rhs : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ p * (n : ℝ) ^ (-(q - p))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(q - p))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < q - p by linarith)).comp tendsto_natCast_atTop_atTop
    simpa using hneg.const_mul ((2 : ℝ) ^ p)
  exact squeeze_zero'
    (Filter.Eventually.of_forall fun n ↦ by positivity) hbound htend_rhs

/-- **Stopping-time growth rate** (Lemma 3.5 of Hu, Peng, Song, and Tan, sharp repair): for any
simple symmetric random walk `S` on `ℤ` started at `0` and any `q > 2`, with probability `1`
every first hitting time `σ_n = inf {k ≥ 0 : S_k = n}` is finite and `σ_n / n^q → 0` as
`n → ∞`. -/
theorem lem_stopping_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {q : ℝ} (hq : 2 < q) :
    P.real {ω | (∀ n : ℕ, MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω ≠ ⊤) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
            (n : ℝ) ^ q)
        Filter.atTop (𝓝 0)} = 1 := by
  have hmeas := measurableSet_stoppingTimeEvent q
  have hcanon : canonLaw.real (stoppingTimeEvent q) = 1 := by
    have hcompl : canonLaw.real (stoppingTimeEvent q)ᶜ = 0 := by
      rw [measureReal_eq_zero_iff (measure_ne_top canonLaw _)]
      exact ae_iff.mp (ae_mem_stoppingTimeEvent_canonLaw hq)
    rw [probReal_compl_eq_one_sub hmeas] at hcompl
    linarith
  have hpre : {ω | (∀ n : ℕ, MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω ≠ ⊤) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
            (n : ℝ) ^ q)
        Filter.atTop (𝓝 0)} = (fun ω k ↦ S k ω) ⁻¹' stoppingTimeEvent q := rfl
  rw [hpre]
  exact (measureReal_preimage_path_eq_markovChainLaw (P := P) (S := S) (x := 0) hmeas).trans hcanon

/-- Almost-sure formulation of `lem_stopping_time`: for every `q > 2`, almost surely all hitting
times `σ_n` are finite and `σ_n / n^q → 0` as `n → ∞`. -/
theorem lem_stopping_time_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {q : ℝ} (hq : 2 < q) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω ≠ ⊤) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
            (n : ℝ) ^ q)
        Filter.atTop (𝓝 0) := by
  have hΦ : Measurable (fun ω k ↦ S k ω) :=
    measurable_pi_iff.mpr (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0))
  have hpre : {ω | (∀ n : ℕ, MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω ≠ ⊤) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
            (n : ℝ) ^ q)
        Filter.atTop (𝓝 0)} = (fun ω k ↦ S k ω) ⁻¹' stoppingTimeEvent q := rfl
  have hmeas : MeasurableSet {ω |
      (∀ n : ℕ, MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω ≠ ⊤) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
            (n : ℝ) ^ q)
        Filter.atTop (𝓝 0)} := by
    rw [hpre]
    exact (measurableSet_stoppingTimeEvent q).preimage hΦ
  have hP_one : P {ω |
      (∀ n : ℕ, MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω ≠ ⊤) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
            (n : ℝ) ^ q)
        Filter.atTop (𝓝 0)} = 1 := by
    rw [← ofReal_measureReal (h := measure_ne_top P _), lem_stopping_time (P := P) (S := S) hq,
      ENNReal.ofReal_one]
  exact ae_iff.mpr ((prob_compl_eq_zero_iff hmeas).mpr hP_one)

/-- Disproof of the literal printed display in Lemma 3.5 with limit `1` instead of `0`: for any
`q > 2`, the event `σ_n / n^q → 1` has probability `0`, and in particular does not have
probability `1`. -/
theorem lem_stopping_time_literal_disproof {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {q : ℝ} (hq : 2 < q) :
    P.real {ω | Filter.Tendsto
        (fun n : ℕ ↦
          (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
            (n : ℝ) ^ q)
        Filter.atTop (𝓝 1)} = 0 ∧
    ¬ P.real {ω | Filter.Tendsto
        (fun n : ℕ ↦
          (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
            (n : ℝ) ^ q)
        Filter.atTop (𝓝 1)} = 1 := by
  have hnull : P {ω | Filter.Tendsto
      (fun n : ℕ ↦
        (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
          (n : ℝ) ^ q)
      Filter.atTop (𝓝 1)} = 0 := by
    refine measure_mono_null ?_
      (ae_iff.mp (lem_stopping_time_ae (P := P) (S := S) hq))
    intro ω hω1 hω0
    exact one_ne_zero (tendsto_nhds_unique hω1 hω0.2)
  have hreal : P.real {ω | Filter.Tendsto
      (fun n : ℕ ↦
        (((MeasureTheory.hittingAfter (fun k ω' ↦ S k ω') {(n : ℤ)} 0 ω).untopD 0 : ℕ) : ℝ) /
          (n : ℝ) ^ q)
      Filter.atTop (𝓝 1)} = 0 := by
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  exact ⟨hreal, by rw [hreal]; norm_num⟩

/-- Non-vacuity witness: there exists a probability space supporting a simple symmetric random walk
on `ℤ` started at `0`. -/
theorem lem_stopping_time_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : ℕ → Ω → ℤ), IsSimpleSymmRandomWalk P S :=
  ⟨ℕ → ℤ, inferInstance, canonLaw, inferInstance, coordWalk,
    instIsSimpleSymmRandomWalkAt_markovChainLaw 0⟩

end StoppingTimeLemma

end Papers.arxiv_2310_16657
