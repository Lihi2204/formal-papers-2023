module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2302_00143.Defs
public import Papers.arxiv_2302_00143.SymbolicRecurrence

import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.NormNum.Prime

/-!
# Probabilistic Bridge for Truncated Bivariate Dice Generating Functions (`arXiv:2302.00143v1`)

Bridge connecting the symbolic polynomial recurrences of `SymbolicRecurrence.lean` with the
Markov-chain path-space laws, hitting rounds, and dynamic-programming recurrences of `Defs.lean`,
together with conditional path laws, conditional moments, standardized skewness, Pearson kurtosis,
and Pearson correlation via `PaperLib.Probability.Moments.Central` and
`PaperLib.Statistics.Dependence.Correlation`, following Lucy Martinez and Doron Zeilberger,
*"How many Dice Rolls Would It Take to Reach Your Favorite Kind of Number?"*
(`arXiv:2302.00143v1`).

## Main declarations

- **Symbolic-to-probabilistic bridge**:
  - `coeff_survivePoly_eq_dpRecurrence`, `coeff_survivePoly_eq_surviveProb`,
    `coeff_inducteePoly_eq_hitProb`, `coeff_survivePoly_eq_zero_of_not_mem_Icc`,
    `coeff_inducteePoly_eq_zero_of_not_mem_Icc`, `eval_derivative_one_eq_sum_of_coeff_eq_zero`,
    `eval_derivative_two_one_eq_sum_of_coeff_eq_zero`, `eval_one_survivePoly_eq_roundSurviveProb`,
    `truncExitProb_eq_prob_hittingRound_le`, `truncExitProb_add_roundSurviveProb`,
    `truncExitProb_nonneg`, `truncExitProb_le_one`, `truncExitProb_mono`,
    `roundSurviveProb_antitone`.
- **Path-space observables and bivariate PGF integral**:
  - `exitRoundVal`, `exitLocation`, `eval_truncBivariatePGF_eq_setIntegral`,
    `dpTruncExpectation_eq_truncExitProb_mul_duration_add`,
    `truncExitProb_mul_truncCondDuration_le_dpTruncExpectation`.
- **Conditional path law and moments**:
  - `condDiceLaw`, `isProbabilityMeasure_condDiceLaw`, `isFiniteMeasure_condDiceLaw`,
    `ae_bounds_condDiceLaw`, `memLp_exitRoundVal_condDiceLaw`, `memLp_exitLocation_condDiceLaw`,
    `integral_condDiceLaw_eq_div`, `truncCondDuration_eq_cond_integral`,
    `truncCondLocation_eq_cond_integral`, `truncCondDurationMoment`, `truncCondLocationMoment`,
    `truncCondDurationMoment_one`, `truncCondLocationMoment_one`,
    `truncCondDurationMoment_map`, `truncCondLocationMoment_map`,
    `truncCondDurationMoment_eq_cond_moment`, `truncCondLocationMoment_eq_cond_moment`.

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`), lines 148–266 and 345–382:
  probabilistic meaning of $S_R$, $N_R$, $F_R(t, x)$, $a_R$, $\overline{F}_R(t, x)$, $M_R$, $L_R$,
  and conditional moments.

## Formalization Notes

`truncCondLocation_eq_cond_integral` identifies $L_R = \partial_x \overline{F}_R(1, 1)$ (`main.tex`
line 379) with the conditional expectation of the absolute exiting location $\omega(T)$, which
exceeds the conditional expected displacement relative to `init` (`main.tex` line 349) by `init`
when `init > 0` and $a_R > 0$; see `README.md#formalization-notes` and `Applications.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section SymbolicToProbBridge

private lemma loadedDiePMF_le (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (i : ℕ) (hi : loadedDiePMF n w hw_nonneg hw_sum i ≠ 0) : i ≤ n := by
  by_contra hgt
  rw [loadedDiePMF_apply, ite_eq_right (by omega)] at hi
  exact hi rfl

private lemma sum_Iic_loadedDiePMF_eq_sum_Icc (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Iic m, (loadedDiePMF n w hw_nonneg hw_sum i).toReal * f i =
      ∑ i ∈ Finset.Icc 1 (min n m), w i * f i := by
  have hsub : Finset.Icc 1 (min n m) ⊆ Finset.Iic m := by
    intro i hi
    rw [Finset.mem_Icc, le_min_iff] at hi
    exact Finset.mem_Iic.mpr hi.2.2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc, le_min_iff] at hi
    rw [loadedDiePMF_toReal_apply, ite_eq_left ⟨hi.1, hi.2.1⟩]
  · intro i hi hni
    rw [Finset.mem_Iic] at hi
    rw [Finset.mem_Icc, le_min_iff] at hni
    have hnot : ¬ (1 ≤ i ∧ i ≤ n) := fun h ↦ hni ⟨h.1, h.2, hi⟩
    rw [loadedDiePMF_toReal_apply, ite_eq_right hnot, zero_mul]

/-- The coefficients of `survivePoly` agree with the dynamic-programming recurrence
`dpRecurrence` for arbitrary face weights `w : ℕ → ℝ`. -/
theorem coeff_survivePoly_eq_dpRecurrence (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r m : ℕ) :
    (survivePoly n w init P r).coeff m = dpRecurrence n w init P r m := by
  induction r generalizing m with
  | zero =>
    rw [survivePoly_zero, dpRecurrence_zero, Polynomial.coeff_X_pow]
  | succ r ih =>
    rw [coeff_survivePoly_succ, dpRecurrence_succ]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have h0 : ¬ (1 ≤ (0 : ℕ) ∧ P 0) := fun h ↦ by omega
      rw [ite_eq_right h0, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      symm
      split_ifs with hP
      · rfl
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hnot : ¬ (i ≤ 0 ∧ (r = 0 ∨ ¬ P (0 - i))) := fun h ↦ by omega
        exact ite_eq_right hnot
    · have hiff : (1 ≤ m ∧ P m) ↔ P m := and_iff_right hm1
      by_cases hPm : P m
      · have hPm' : 1 ≤ m ∧ P m := hiff.mpr hPm
        rw [ite_eq_left hPm', ite_eq_left hPm]
      · have hPm' : ¬ (1 ≤ m ∧ P m) := fun h ↦ hPm (hiff.mp h)
        rw [ite_eq_right hPm', ite_eq_right hPm]
        have hsub : Finset.Icc 1 (min n m) ⊆ Finset.Icc 1 n :=
          Finset.Icc_subset_Icc_right (min_le_left n m)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc, le_min_iff] at hi
          rw [ih (m - i)]
          rcases eq_or_ne r 0 with rfl | hr0
          · rw [ite_eq_left ⟨hi.2.2, Or.inl rfl⟩]
          · by_cases hPmi : P (m - i)
            · have hzero : dpRecurrence n w init P r (m - i) = 0 := by
                obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
                rw [dpRecurrence_succ, ite_eq_left hPmi]
              rw [hzero, mul_zero]
              split_ifs <;> rfl
            · rw [ite_eq_left ⟨hi.2.2, Or.inr hPmi⟩]
        · intro i hi hni
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_Icc, le_min_iff] at hni
          have him : ¬ i ≤ m := fun h ↦ hni ⟨hi.1, hi.2, h⟩
          have hnot : ¬ (i ≤ m ∧ (r = 0 ∨ ¬ P (m - i))) := fun h ↦ him h.1
          change (if i ≤ m ∧ (r = 0 ∨ ¬ P (m - i)) then w i * dpRecurrence n w init P r (m - i)
            else 0) = 0
          rw [ite_eq_right hnot]

/-- For any loaded die, the `m`-th coefficient of `survivePoly n w init P r` equals
`surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P r m`. -/
theorem coeff_survivePoly_eq_surviveProb (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r m : ℕ) :
    (survivePoly n w init P r).coeff m =
      surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P r m := by
  rw [coeff_survivePoly_eq_dpRecurrence, dpRecurrence_eq_surviveProb]

/-- For any loaded die, the `m`-th coefficient of `inducteePoly n w init P r` equals
`hitProb (loadedDiePMF n w hw_nonneg hw_sum) init P r m`. -/
theorem coeff_inducteePoly_eq_hitProb (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r m : ℕ) :
    (inducteePoly n w init P r).coeff m =
      hitProb (loadedDiePMF n w hw_nonneg hw_sum) init P r m := by
  cases r with
  | zero =>
    rw [inducteePoly_zero, Polynomial.coeff_zero, hitProb_zero]
  | succ k =>
    rw [coeff_inducteePoly_succ, hitProb_succ]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have h0 : ¬ (1 ≤ (0 : ℕ) ∧ P 0) := fun h ↦ by omega
      rw [ite_eq_right h0]
      symm
      split_ifs with hP
      · rw [show Finset.Iic 0 = {0} from rfl, Finset.sum_singleton,
          loadedDiePMF_toReal_apply, ite_eq_right (by omega), zero_mul]
      · rfl
    · have hiff : (1 ≤ m ∧ P m) ↔ P m := and_iff_right hm1
      by_cases hPm : P m
      · rw [ite_eq_left (hiff.mpr hPm), ite_eq_left hPm,
          sum_Iic_loadedDiePMF_eq_sum_Icc n w hw_nonneg hw_sum _ m]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeff_survivePoly_eq_surviveProb]
      · rw [ite_eq_right (fun h ↦ hPm (hiff.mp h)), ite_eq_right hPm]

/-- Coefficients of `survivePoly n w init P r` vanish outside `[init + r, init + n * r]`. -/
theorem coeff_survivePoly_eq_zero_of_not_mem_Icc {R : Type*} [CommRing R]
    (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] {r m : ℕ}
    (hm : m ∉ Finset.Icc (init + r) (init + n * r)) :
    (survivePoly n w init P r).coeff m = 0 := by
  induction r generalizing m with
  | zero =>
    rw [survivePoly_zero, Polynomial.coeff_X_pow]
    rw [Finset.mem_Icc, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at hm
    exact ite_eq_right (fun h ↦ hm ⟨h.ge, h.le⟩)
  | succ r ih =>
    rw [coeff_survivePoly_succ]
    split_ifs with hPm
    · rfl
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc, le_min_iff] at hi
      have hmi : m - i ∉ Finset.Icc (init + r) (init + n * r) := by
        intro hmem
        rw [Finset.mem_Icc] at hmem
        apply hm
        rw [Finset.mem_Icc]
        have hn_pos : 1 ≤ n := by omega
        have hnr : n * (r + 1) = n * r + n := by ring
        omega
      rw [ih hmi, mul_zero]

/-- Coefficients of `inducteePoly n w init P r` vanish outside `[init + r, init + n * r]`. -/
theorem coeff_inducteePoly_eq_zero_of_not_mem_Icc {R : Type*} [CommRing R]
    (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] {r m : ℕ}
    (hm : m ∉ Finset.Icc (init + r) (init + n * r)) :
    (inducteePoly n w init P r).coeff m = 0 := by
  cases r with
  | zero =>
    rw [inducteePoly_zero, Polynomial.coeff_zero]
  | succ k =>
    rw [coeff_inducteePoly_succ]
    split_ifs with hPm
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc, le_min_iff] at hi
      have hmi : m - i ∉ Finset.Icc (init + k) (init + n * k) := by
        intro hmem
        rw [Finset.mem_Icc] at hmem
        apply hm
        rw [Finset.mem_Icc]
        have hnk : n * (k + 1) = n * k + n := by ring
        omega
      rw [coeff_survivePoly_eq_zero_of_not_mem_Icc n w init P hmi, mul_zero]
    · rfl

private lemma eval_eq_sum_of_coeff_eq_zero {R : Type*} [CommSemiring R] (p : Polynomial R)
    (S : Finset ℕ) (hp : ∀ m ∉ S, p.coeff m = 0) (x : R) :
    p.eval x = ∑ m ∈ S, p.coeff m * x ^ m := by
  rw [Polynomial.eval_eq_sum]
  refine Finset.sum_subset ?_ fun m _ hm ↦ ?_
  · intro m hm
    by_contra hnot
    exact (Polynomial.mem_support_iff.mp hm) (hp m hnot)
  · simp [Polynomial.notMem_support_iff.mp hm]

private lemma polynomial_eq_sum_of_coeff_eq_zero {R : Type*} [CommRing R] (p : Polynomial R)
    (S : Finset ℕ) (hp : ∀ m ∉ S, p.coeff m = 0) :
    p = ∑ m ∈ S, Polynomial.C (p.coeff m) * Polynomial.X ^ m := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun m _ hne ↦ ite_eq_right (fun h ↦ hne h.symm))
      (fun hnot ↦ absurd hk hnot), ite_eq_left rfl]
  · rw [hp k hk]
    symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hne : k ≠ m := fun h ↦ hk (h ▸ hm)
    simp [hne]

/-- If all coefficients of `p` outside `S` vanish, then `p'(1) = ∑ m ∈ S, m * p.coeff m`. -/
theorem eval_derivative_one_eq_sum_of_coeff_eq_zero {R : Type*} [CommRing R]
    (p : Polynomial R) (S : Finset ℕ) (hp : ∀ m ∉ S, p.coeff m = 0) :
    p.derivative.eval 1 = ∑ m ∈ S, (m : R) * p.coeff m := by
  conv_lhs => rw [polynomial_eq_sum_of_coeff_eq_zero p S hp]
  rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  exact mul_comm _ _

/-- If all coefficients of `p` outside `S` vanish, then
`p''(1) = ∑ m ∈ S, (m ^ 2 - m) * p.coeff m`. -/
theorem eval_derivative_two_one_eq_sum_of_coeff_eq_zero {R : Type*} [CommRing R]
    (p : Polynomial R) (S : Finset ℕ) (hp : ∀ m ∉ S, p.coeff m = 0) :
    p.derivative.derivative.eval 1 = ∑ m ∈ S, ((m : R) ^ 2 - (m : R)) * p.coeff m := by
  conv_lhs => rw [polynomial_eq_sum_of_coeff_eq_zero p S hp]
  rw [Polynomial.derivative_sum, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  cases m with
  | zero => simp
  | succ m =>
    push_cast
    ring

/-- Evaluating `survivePoly n w init P r` at `1` equals the round survival probability at
horizon `r + 1`. -/
theorem eval_one_survivePoly_eq_roundSurviveProb (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    (survivePoly n w init P r).eval 1 =
      roundSurviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P (r + 1) := by
  rw [eval_eq_sum_of_coeff_eq_zero _ (Finset.Icc (init + r) (init + n * r))
      (fun m hm ↦ coeff_survivePoly_eq_zero_of_not_mem_Icc n w init P hm)]
  simp only [one_pow, mul_one]
  simp_rw [coeff_survivePoly_eq_surviveProb n w hw_nonneg hw_sum]
  exact (roundSurviveProb_succ_eq_sum_surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init n P
    (loadedDiePMF_zero n w hw_nonneg hw_sum) (loadedDiePMF_le n w hw_nonneg hw_sum) r).symm

private lemma eval_one_inducteePoly_eq_prob_hittingRound (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    (inducteePoly n w init P k).eval 1 =
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init).real
        {ω | hittingRound P ω = k} := by
  rw [eval_eq_sum_of_coeff_eq_zero _ (Finset.Icc (init + k) (init + n * k))
      (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm)]
  simp only [one_pow, mul_one]
  simp_rw [coeff_inducteePoly_eq_hitProb n w hw_nonneg hw_sum]
  exact sum_hitProb_eq_prob_hittingRound (loadedDiePMF n w hw_nonneg hw_sum) init n P
    (loadedDiePMF_zero n w hw_nonneg hw_sum) (loadedDiePMF_le n w hw_nonneg hw_sum) k

/-- The symbolic truncated exit probability `truncExitProb n w init P r` equals the path-space
probability that `hittingRound P ω ≤ r`. -/
theorem truncExitProb_eq_prob_hittingRound_le (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncExitProb n w init P r =
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init).real
        {ω | hittingRound P ω ≤ r} := by
  rw [truncExitProb_eq_sum]
  simp_rw [eval_one_inducteePoly_eq_prob_hittingRound n w hw_nonneg hw_sum init P]
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  have hmeas : ∀ k ∈ Finset.Icc 1 r,
      MeasurableSet {ω : ℕ → ℕ | hittingRound P ω = (k : WithTop ℕ)} := fun k _ ↦
    ℱ.le k _ ((isStoppingTime_hittingRound P).measurableSet_eq k)
  have hdisj : (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint
      fun k ↦ {ω : ℕ → ℕ | hittingRound P ω = (k : WithTop ℕ)} := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact hne (WithTop.coe_injective (h1.symm.trans h2))
  rw [← measureReal_biUnion_finset hdisj hmeas]
  congr 1
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, exists_prop]
  constructor
  · rintro ⟨k, hk, heq⟩
    exact heq ▸ WithTop.coe_le_coe.mpr hk.2
  · intro hle
    have hne : hittingRound P ω ≠ ⊤ := fun htop ↦ by simp [htop] at hle
    have h1 : (1 : WithTop ℕ) ≤ hittingRound P ω := one_le_hittingRound P ω
    lift hittingRound P ω to ℕ using hne with k hk
    exact ⟨k, ⟨WithTop.coe_le_coe.mp h1, WithTop.coe_le_coe.mp hle⟩, rfl⟩

/-- Conservation of total probability: `truncExitProb` up to `r` plus `roundSurviveProb` at
`r + 1` equals `1`. -/
theorem truncExitProb_add_roundSurviveProb (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncExitProb n w init P r +
        roundSurviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P (r + 1) =
      1 := by
  rw [← eval_one_survivePoly_eq_roundSurviveProb n w hw_nonneg hw_sum init P r, add_comm]
  exact eval_one_survivePoly_add_truncExitProb n w init P (by simp [hw_sum]) r

private lemma coeff_survivePoly_nonneg (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r m : ℕ) :
    0 ≤ (survivePoly n w init P r).coeff m := by
  induction r generalizing m with
  | zero =>
    rw [survivePoly_zero, Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  | succ r ih =>
    rw [coeff_survivePoly_succ]
    split_ifs
    · exact le_rfl
    · refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_Icc, le_min_iff] at hi
      exact mul_nonneg (hw_nonneg i (Finset.mem_Icc.mpr ⟨hi.1, hi.2.1⟩)) (ih (m - i))

private lemma coeff_inducteePoly_nonneg (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r m : ℕ) :
    0 ≤ (inducteePoly n w init P r).coeff m := by
  cases r with
  | zero =>
    rw [inducteePoly_zero, Polynomial.coeff_zero]
  | succ k =>
    rw [coeff_inducteePoly_succ]
    split_ifs
    · refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_Icc, le_min_iff] at hi
      exact mul_nonneg (hw_nonneg i (Finset.mem_Icc.mpr ⟨hi.1, hi.2.1⟩))
        (coeff_survivePoly_nonneg n w hw_nonneg init P k (m - i))
    · exact le_rfl

private lemma eval_one_inducteePoly_nonneg (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (k : ℕ) :
    0 ≤ (inducteePoly n w init P k).eval 1 := by
  rw [Polynomial.eval_eq_sum]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  dsimp only
  rw [one_pow, mul_one]
  exact coeff_inducteePoly_nonneg n w hw_nonneg init P k m

/-- `truncExitProb` is nonnegative whenever the die weights are nonnegative. -/
theorem truncExitProb_nonneg (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) :
    0 ≤ truncExitProb n w init P r := by
  rw [truncExitProb_eq_sum]
  exact Finset.sum_nonneg fun k _ ↦ eval_one_inducteePoly_nonneg n w hw_nonneg init P k

/-- `truncExitProb` is at most `1` for any loaded die. -/
theorem truncExitProb_le_one (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncExitProb n w init P r ≤ 1 := by
  have h := truncExitProb_add_roundSurviveProb n w hw_nonneg hw_sum init P r
  have hsurv : 0 ≤ roundSurviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P (r + 1) := by
    rw [roundSurviveProb_def]
    exact measureReal_nonneg
  linarith

/-- `truncExitProb` is monotone nondecreasing in the horizon `r` whenever `w` is nonnegative. -/
theorem truncExitProb_mono (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Monotone (truncExitProb n w init P) := by
  intro r₁ r₂ hr
  rw [truncExitProb_eq_sum, truncExitProb_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hr)
    fun k _ _ ↦ eval_one_inducteePoly_nonneg n w hw_nonneg init P k

/-- `roundSurviveProb` is antitone in the horizon `k`. -/
theorem roundSurviveProb_antitone (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    Antitone (roundSurviveProb w init P) := by
  intro k₁ k₂ hk
  rw [roundSurviveProb_def, roundSurviveProb_def]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_trans (WithTop.coe_le_coe.mpr hk) hω

end SymbolicToProbBridge

section PathObservables

/-- Totalized finite hitting round `(hittingRound P ω).untopD 0` on path space `ℕ → ℕ`. -/
def exitRoundVal (P : ℕ → Prop) (ω : ℕ → ℕ) : ℕ :=
  (hittingRound P ω).untopD 0

/-- Defining equation of `exitRoundVal`. -/
theorem exitRoundVal_def (P : ℕ → Prop) (ω : ℕ → ℕ) :
    exitRoundVal P ω = (hittingRound P ω).untopD 0 := rfl

/-- `exitRoundVal P` is measurable on path space. -/
theorem measurable_exitRoundVal (P : ℕ → Prop) : Measurable (exitRoundVal P) :=
  (measurable_hittingRound P).untopD 0

/-- When `hittingRound P ω = k`, `exitRoundVal P ω = k`. -/
theorem exitRoundVal_eq_of_hittingRound_eq {P : ℕ → Prop} {ω : ℕ → ℕ} {k : ℕ}
    (hk : hittingRound P ω = k) : exitRoundVal P ω = k := by
  rw [exitRoundVal_def, hk]
  rfl

/-- Whenever `hittingRound P ω ≠ ⊤`, `1 ≤ exitRoundVal P ω`. -/
theorem one_le_exitRoundVal_of_ne_top {P : ℕ → Prop} {ω : ℕ → ℕ}
    (hne : hittingRound P ω ≠ ⊤) : 1 ≤ exitRoundVal P ω := by
  have h1 := one_le_hittingRound P ω
  lift hittingRound P ω to ℕ using hne with k hk
  rw [exitRoundVal_eq_of_hittingRound_eq hk.symm]
  exact WithTop.coe_le_coe.mp h1

/-- Location `ω (exitRoundVal P ω)` at the hitting round (totalized at `ω 0` if never hit). -/
def exitLocation (P : ℕ → Prop) (ω : ℕ → ℕ) : ℕ :=
  ω (exitRoundVal P ω)

/-- Defining equation of `exitLocation`. -/
theorem exitLocation_def (P : ℕ → Prop) (ω : ℕ → ℕ) :
    exitLocation P ω = ω (exitRoundVal P ω) := rfl

/-- `exitLocation P` is measurable on path space. -/
theorem measurable_exitLocation (P : ℕ → Prop) : Measurable (exitLocation P) := by
  intro s _
  have hpre : exitLocation P ⁻¹' s =
      ⋃ m ∈ s, ⋃ k : ℕ, {ω : ℕ → ℕ | exitRoundVal P ω = k} ∩ {ω : ℕ → ℕ | ω k = m} := by
    ext ω
    simp only [Set.mem_preimage, exitLocation_def, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hs
      exact ⟨ω (exitRoundVal P ω), hs, exitRoundVal P ω, rfl, rfl⟩
    · rintro ⟨m, hm, k, rfl, hkm⟩
      exact hkm ▸ hm
  rw [hpre]
  refine MeasurableSet.biUnion s.to_countable fun m _ ↦ MeasurableSet.iUnion fun k ↦ ?_
  have hkm : MeasurableSet {ω : ℕ → ℕ | ω k = m} :=
    (measurableSet_singleton m).preimage (measurable_pi_apply k)
  exact ((measurable_exitRoundVal P) (measurableSet_singleton k)).inter hkm

/-- When `hittingRound P ω = k`, `exitLocation P ω = ω k`. -/
theorem exitLocation_eq_of_hittingRound_eq {P : ℕ → Prop} {ω : ℕ → ℕ} {k : ℕ}
    (hk : hittingRound P ω = k) : exitLocation P ω = ω k := by
  rw [exitLocation_def, exitRoundVal_eq_of_hittingRound_eq hk]

private lemma ae_hittingRound_le_partition (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) (r : ℕ) :
    {ω : ℕ → ℕ | hittingRound P ω ≤ r} =ᵐ[diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init]
      ⋃ k ∈ Finset.Icc 1 r, ⋃ m ∈ Finset.Icc (init + k) (init + n * k),
        {ω : ℕ → ℕ | hittingRound P ω = k ∧ ω k = m} := by
  filter_upwards [diceWalkLaw_ae_le_add_mul (loadedDiePMF n w hw_nonneg hw_sum) init n
    (loadedDiePMF_zero n w hw_nonneg hw_sum) (loadedDiePMF_le n w hw_nonneg hw_sum)] with ω hω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, exists_prop]
  constructor
  · intro hle
    have hne : hittingRound P ω ≠ ⊤ := fun htop ↦ by simp [htop] at hle
    have h1 := one_le_hittingRound P ω
    lift hittingRound P ω to ℕ using hne with k hk
    exact ⟨k, ⟨WithTop.coe_le_coe.mp h1, WithTop.coe_le_coe.mp hle⟩,
      ω k, hω k, rfl, rfl⟩
  · rintro ⟨k, hk, _, _, hhit, _⟩
    exact hhit ▸ WithTop.coe_le_coe.mpr hk.2

private lemma setIntegral_hittingRound_le_eq_sum (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) (r : ℕ) (g : ℕ → ℕ → ℝ) :
    ∫ ω in {ω | hittingRound P ω ≤ r}, g (exitRoundVal P ω) (exitLocation P ω)
        ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init =
      ∑ k ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Icc (init + k) (init + n * k),
        g k m * hitProb (loadedDiePMF n w hw_nonneg hw_sum) init P k m := by
  let μ := diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  let A : ℕ → ℕ → Set (ℕ → ℕ) := fun k m ↦ {ω | hittingRound P ω = k ∧ ω k = m}
  have hAmeas : ∀ k m, MeasurableSet (A k m) := fun k m ↦
    (ℱ.le k _ ((isStoppingTime_hittingRound P).measurableSet_eq k)).inter
      ((measurableSet_singleton m).preimage (measurable_pi_apply k))
  have hdisj_k : (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint
      fun k ↦ ⋃ m ∈ Finset.Icc (init + k) (init + n * k), A k m := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_iUnion, exists_prop, A, Set.mem_ofPred_eq] at h1 h2
    obtain ⟨_, _, h1', _⟩ := h1
    obtain ⟨_, _, h2', _⟩ := h2
    exact hne (WithTop.coe_injective (h1'.symm.trans h2'))
  have hmeas_k : ∀ k ∈ Finset.Icc 1 r,
      MeasurableSet (⋃ m ∈ Finset.Icc (init + k) (init + n * k), A k m) := fun k _ ↦
    MeasurableSet.biUnion (Finset.Icc _ _).countable_toSet fun m _ ↦ hAmeas k m
  have hint_km : ∀ k ∈ Finset.Icc 1 r, ∀ m ∈ Finset.Icc (init + k) (init + n * k),
      IntegrableOn (fun ω ↦ g (exitRoundVal P ω) (exitLocation P ω)) (A k m) μ := by
    intro k _ m _
    have hconst : IntegrableOn (fun _ : ℕ → ℕ ↦ g k m) (A k m) μ := integrableOn_const
    refine hconst.congr_fun (fun ω hω ↦ ?_) (hAmeas k m)
    rw [exitRoundVal_eq_of_hittingRound_eq hω.1, exitLocation_eq_of_hittingRound_eq hω.1, hω.2]
  have hint_k : ∀ k ∈ Finset.Icc 1 r,
      IntegrableOn (fun ω ↦ g (exitRoundVal P ω) (exitLocation P ω))
        (⋃ m ∈ Finset.Icc (init + k) (init + n * k), A k m) μ := fun k hk ↦
    integrableOn_finset_iUnion.mpr fun m hm ↦ hint_km k hk m hm
  rw [setIntegral_congr_set (ae_hittingRound_le_partition n w hw_nonneg hw_sum init P r),
    integral_biUnion_finset (Finset.Icc 1 r) hmeas_k hdisj_k hint_k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hdisj_m : (Finset.Icc (init + k) (init + n * k) : Set ℕ).PairwiseDisjoint (A k) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [integral_biUnion_finset _ (fun m _ ↦ hAmeas k m) hdisj_m (hint_km k hk)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hcongr : Set.EqOn (fun ω ↦ g (exitRoundVal P ω) (exitLocation P ω)) (fun _ ↦ g k m)
      (A k m) := fun ω hω ↦ by
    dsimp only
    rw [exitRoundVal_eq_of_hittingRound_eq hω.1, exitLocation_eq_of_hittingRound_eq hω.1, hω.2]
  rw [setIntegral_congr_fun (hAmeas k m) hcongr, setIntegral_const, smul_eq_mul, mul_comm,
    hitProb_def]

/-- The truncated bivariate generating function evaluated at `(t, x)` equals the path-space
expectation of `t ^ exitRoundVal P ω * x ^ exitLocation P ω` over `{ω | hittingRound P ω ≤ r}`. -/
theorem eval_truncBivariatePGF_eq_setIntegral (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (t x : ℝ) :
    MvPolynomial.eval ![t, x] (truncBivariatePGF n w init P r) =
      ∫ ω in {ω | hittingRound P ω ≤ r},
        t ^ exitRoundVal P ω * x ^ exitLocation P ω
          ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init := by
  rw [eval_truncBivariatePGF,
    setIntegral_hittingRound_le_eq_sum n w hw_nonneg hw_sum init P r (fun k m ↦ t ^ k * x ^ m)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_eq_sum_of_coeff_eq_zero _ (Finset.Icc (init + k) (init + n * k))
      (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_inducteePoly_eq_hitProb n w hw_nonneg hw_sum]
  ring

/-- Decomposition of the dynamic-programming truncated expectation `dpTruncExpectation` into
`truncExitProb * truncCondDuration` plus the tail survival term `r * S_r(1)`. -/
theorem dpTruncExpectation_eq_truncExitProb_mul_duration_add (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    dpTruncExpectation (loadedDiePMF n w hw_nonneg hw_sum) init P r =
      truncExitProb n w init P r * truncCondDuration n w init P r +
        (r : ℝ) * (survivePoly n w init P r).eval 1 := by
  rw [dpTruncExpectation_eq_sum_hitProb_add _ init n P
      (loadedDiePMF_zero n w hw_nonneg hw_sum) (loadedDiePMF_le n w hw_nonneg hw_sum) r,
    ← eval_one_survivePoly_eq_roundSurviveProb n w hw_nonneg hw_sum init P r]
  congr 1
  have hsum_eq : ∑ k ∈ Finset.Icc 1 r,
      (k : ℝ) * ∑ m ∈ Finset.Icc (init + k) (init + n * k),
        hitProb (loadedDiePMF n w hw_nonneg hw_sum) init P k m =
      ∑ k ∈ Finset.Icc 1 r, (k : ℝ) * (inducteePoly n w init P k).eval 1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [eval_eq_sum_of_coeff_eq_zero _ (Finset.Icc (init + k) (init + n * k))
      (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm)]
    simp only [one_pow, mul_one]
    simp_rw [coeff_inducteePoly_eq_hitProb n w hw_nonneg hw_sum]
  rw [hsum_eq, truncCondDuration_eq_sum_div]
  by_cases ha : truncExitProb n w init P r = 0
  · rw [ha, zero_mul]
    rw [truncExitProb_eq_sum] at ha
    have hzero : ∀ k ∈ Finset.Icc 1 r, (inducteePoly n w init P k).eval 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ eval_one_inducteePoly_nonneg n w hw_nonneg init P k)).mp ha
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, mul_zero]
  · rw [mul_div_cancel₀ _ ha]

/-- `truncExitProb * truncCondDuration` is a lower bound for `dpTruncExpectation`. -/
theorem truncExitProb_mul_truncCondDuration_le_dpTruncExpectation (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncExitProb n w init P r * truncCondDuration n w init P r ≤
      dpTruncExpectation (loadedDiePMF n w hw_nonneg hw_sum) init P r := by
  rw [dpTruncExpectation_eq_truncExitProb_mul_duration_add n w hw_nonneg hw_sum init P r]
  have hsurv : 0 ≤ (survivePoly n w init P r).eval 1 := by
    rw [eval_one_survivePoly_eq_roundSurviveProb n w hw_nonneg hw_sum init P r,
      roundSurviveProb_def]
    exact measureReal_nonneg
  have htail : 0 ≤ (r : ℝ) * (survivePoly n w init P r).eval 1 :=
    mul_nonneg (Nat.cast_nonneg r) hsurv
  linarith

end PathObservables

section StandardizedMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Standardized skewness $\gamma_1(X) = \mathbb{E}[(X - \mathbb{E}[X])^3] / \mathrm{Var}(X)^{3/2}$
(totalized to `0` when the variance is `0` or infinite). -/
def standardizedSkewness (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  centralMoment X 3 μ / (√Var[X; μ]) ^ 3

/-- Defining equation of `standardizedSkewness`. -/
theorem standardizedSkewness_def (X : Ω → ℝ) (μ : Measure Ω) :
    standardizedSkewness X μ = centralMoment X 3 μ / (√Var[X; μ]) ^ 3 := rfl

/-- Pearson kurtosis $\beta_2(X) = \mathbb{E}[(X - \mathbb{E}[X])^4] / \mathrm{Var}(X)^2$
(totalized to `0` when the variance is `0` or infinite). -/
def pearsonKurtosis (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  centralMoment X 4 μ / Var[X; μ] ^ 2

/-- Defining equation of `pearsonKurtosis`. -/
theorem pearsonKurtosis_def (X : Ω → ℝ) (μ : Measure Ω) :
    pearsonKurtosis X μ = centralMoment X 4 μ / Var[X; μ] ^ 2 := rfl

/-- Standardized skewness is invariant under orientation-preserving affine transformations
`X ↦ a * X + c` (`0 < a`). -/
theorem standardizedSkewness_const_mul_add_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    standardizedSkewness (fun ω ↦ a * X ω + c) μ = standardizedSkewness X μ := by
  have hm : AEMeasurable X μ := hX.aemeasurable
  have hm' : AEMeasurable (fun ω ↦ a * X ω + c) μ := (hm.const_mul a).add_const c
  rw [standardizedSkewness_def, standardizedSkewness_def,
    ← centralMoment_two_eq_variance hm, ← centralMoment_two_eq_variance hm']
  exact centralMoment_three_div_sqrt_pow_const_mul_add_const hX ha c

/-- Pearson kurtosis is invariant under any nonzero affine transformation `X ↦ a * X + c`. -/
theorem pearsonKurtosis_const_mul_add_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    pearsonKurtosis (fun ω ↦ a * X ω + c) μ = pearsonKurtosis X μ := by
  have hm : AEMeasurable X μ := hX.aemeasurable
  have hm' : AEMeasurable (fun ω ↦ a * X ω + c) μ := (hm.const_mul a).add_const c
  rw [pearsonKurtosis_def, pearsonKurtosis_def,
    ← centralMoment_two_eq_variance hm, ← centralMoment_two_eq_variance hm']
  exact centralMoment_four_div_sq_const_mul_add_const hX ha c

/-- Pearson's skewness--kurtosis inequality `γ₁² + 1 ≤ β₂` for any $L^4$ random variable with
strictly positive variance under a probability measure. -/
theorem sq_standardizedSkewness_add_one_le_pearsonKurtosis {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) (hVX : 0 < Var[X; μ]) :
    standardizedSkewness X μ ^ 2 + 1 ≤ pearsonKurtosis X μ := by
  set s := √Var[X; μ]
  have hs : 0 < s := Real.sqrt_pos.mpr hVX
  have hs2 : s ^ 2 = Var[X; μ] := Real.sq_sqrt hVX.le
  have hX1 : Integrable X μ := integrable_of_memLp_four hX
  let Z : Ω → ℝ := fun ω ↦ s⁻¹ * (X ω - μ[X])
  have hZ4 : MemLp Z 4 μ := (hX.sub (memLp_const _)).const_mul s⁻¹
  have hZ1 : Integrable Z μ := integrable_of_memLp_four hZ4
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ := integrable_sq_of_memLp_four hZ4
  have hZ3 : Integrable (fun ω ↦ Z ω ^ 3) μ := integrable_pow_three_of_memLp_four hZ4
  have hZ4_int : Integrable (fun ω ↦ Z ω ^ 4) μ := integrable_pow_four_of_memLp_four hZ4
  have hEZ1 : ∫ ω, Z ω ∂μ = 0 := by
    simp only [Z]
    rw [integral_const_mul, integral_sub hX1 (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  have hEZ2 : ∫ ω, Z ω ^ 2 ∂μ = 1 := by
    have hpow : (fun ω ↦ Z ω ^ 2) = fun ω ↦ (s ^ 2)⁻¹ * (X ω - μ[X]) ^ 2 := by
      ext ω
      simp [Z]
      ring
    rw [hpow, integral_const_mul, ← variance_eq_integral hX.aemeasurable, hs2,
      inv_mul_cancel₀ hVX.ne']
  have hEZ3 : ∫ ω, Z ω ^ 3 ∂μ = standardizedSkewness X μ := by
    have hpow : (fun ω ↦ Z ω ^ 3) = fun ω ↦ (s ^ 3)⁻¹ * (X ω - μ[X]) ^ 3 := by
      ext ω
      simp [Z]
      ring
    rw [hpow, integral_const_mul, standardizedSkewness_def, div_eq_inv_mul]
    rfl
  have hEZ4 : ∫ ω, Z ω ^ 4 ∂μ = pearsonKurtosis X μ := by
    have hpow : (fun ω ↦ Z ω ^ 4) = fun ω ↦ (Var[X; μ] ^ 2)⁻¹ * (X ω - μ[X]) ^ 4 := by
      ext ω
      dsimp only [Z]
      rw [mul_pow, inv_pow, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
    rw [hpow, integral_const_mul, pearsonKurtosis_def, div_eq_inv_mul]
    rfl
  set γ : ℝ := standardizedSkewness X μ
  have h_nn : 0 ≤ ∫ ω, (Z ω ^ 2 - γ * Z ω - 1) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have h_id : (fun ω ↦ (Z ω ^ 2 - γ * Z ω - 1) ^ 2) =
      fun ω ↦ Z ω ^ 4 - 2 * γ * Z ω ^ 3 + (γ ^ 2 - 2) * Z ω ^ 2 + 2 * γ * Z ω + 1 := by
    ext ω
    ring
  have h01 : Integrable (fun ω ↦ Z ω ^ 4 - 2 * γ * Z ω ^ 3) μ :=
    hZ4_int.sub (hZ3.const_mul (2 * γ))
  have h02 : Integrable (fun ω ↦ (Z ω ^ 4 - 2 * γ * Z ω ^ 3) + (γ ^ 2 - 2) * Z ω ^ 2) μ :=
    h01.add (hZ2.const_mul (γ ^ 2 - 2))
  have h03 : Integrable
      (fun ω ↦ ((Z ω ^ 4 - 2 * γ * Z ω ^ 3) + (γ ^ 2 - 2) * Z ω ^ 2) + 2 * γ * Z ω) μ :=
    h02.add (hZ1.const_mul (2 * γ))
  rw [h_id, integral_add h03 (integrable_const 1), integral_add h02 (hZ1.const_mul (2 * γ)),
    integral_add h01 (hZ2.const_mul (γ ^ 2 - 2)), integral_sub hZ4_int (hZ3.const_mul (2 * γ)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul, hEZ1, hEZ2, hEZ3, hEZ4] at h_nn
  change 0 ≤ pearsonKurtosis X μ - 2 * γ * γ + (γ ^ 2 - 2) * 1 + 2 * γ * 0 + 1 at h_nn
  dsimp only [γ] at h_nn
  linarith

end StandardizedMoments

section ConditionalLawAndMoments

/-- Conditioned path law given that `P` is hit in at most `r` rounds. -/
def condDiceLaw (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (r : ℕ) : Measure (ℕ → ℕ) :=
  (diceWalkLaw w init)[|{ω | hittingRound P ω ≤ r}]

/-- Defining equation of `condDiceLaw`. -/
theorem condDiceLaw_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (r : ℕ) :
    condDiceLaw w init P r = (diceWalkLaw w init)[|{ω | hittingRound P ω ≤ r}] := rfl

/-- When the hitting event `{ω | hittingRound P ω ≤ r}` has positive probability, `condDiceLaw`
is a probability measure. -/
theorem isProbabilityMeasure_condDiceLaw (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (r : ℕ)
    (hc : 0 < (diceWalkLaw w init).real {ω | hittingRound P ω ≤ r}) :
    IsProbabilityMeasure (condDiceLaw w init P r) := by
  rw [condDiceLaw_def]
  have hne : diceWalkLaw w init {ω | hittingRound P ω ≤ r} ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hc
    exact lt_irrefl 0 hc
  exact cond_isProbabilityMeasure hne

/-- `condDiceLaw` is always a finite measure (probability measure if positive, zero measure
otherwise). -/
theorem isFiniteMeasure_condDiceLaw (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (r : ℕ) :
    IsFiniteMeasure (condDiceLaw w init P r) := by
  rw [condDiceLaw_def]
  by_cases h0 : diceWalkLaw w init {ω | hittingRound P ω ≤ r} = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    infer_instance
  · have : IsProbabilityMeasure
        ((diceWalkLaw w init)[|{ω | hittingRound P ω ≤ r}]) :=
      cond_isProbabilityMeasure h0
    infer_instance

private lemma measurableSet_hittingRound_le (P : ℕ → Prop) (r : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | hittingRound P ω ≤ r} :=
  (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)).le r _ (isStoppingTime_hittingRound P r)

/-- Almost every path under `condDiceLaw` has bounded exit round `[0, r]` and bounded exit
location `[0, init + n * r]`. -/
theorem ae_bounds_condDiceLaw (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) (r : ℕ) :
    ∀ᵐ ω ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r,
      (exitRoundVal P ω : ℝ) ∈ Set.Icc (0 : ℝ) r ∧
        (exitLocation P ω : ℝ) ∈ Set.Icc (0 : ℝ) (init + n * r) := by
  have hae1 : ∀ᵐ ω ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r,
      hittingRound P ω ≤ r :=
    ae_cond_mem (measurableSet_hittingRound_le P r)
  have hae2 : ∀ᵐ ω ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r,
      ∀ k, init + k ≤ ω k ∧ ω k ≤ init + n * k :=
    cond_absolutelyContinuous
      (diceWalkLaw_ae_le_add_mul (loadedDiePMF n w hw_nonneg hw_sum) init n
        (loadedDiePMF_zero n w hw_nonneg hw_sum) (loadedDiePMF_le n w hw_nonneg hw_sum))
  filter_upwards [hae1, hae2] with ω hle hbound
  have hne : hittingRound P ω ≠ ⊤ := fun htop ↦ by simp [htop] at hle
  lift hittingRound P ω to ℕ using hne with k hk
  have hk_le : k ≤ r := WithTop.coe_le_coe.mp hle
  have hk_eq : exitRoundVal P ω = k := exitRoundVal_eq_of_hittingRound_eq hk.symm
  have hloc_eq : exitLocation P ω = ω k := exitLocation_eq_of_hittingRound_eq hk.symm
  rw [hk_eq, hloc_eq]
  refine ⟨⟨Nat.cast_nonneg k, by exact_mod_cast hk_le⟩, ⟨Nat.cast_nonneg _, ?_⟩⟩
  have hup : ω k ≤ init + n * r :=
    (hbound k).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n hk_le) init)
  exact_mod_cast hup

/-- Under `condDiceLaw`, `(exitRoundVal P · : ℝ)` lies in `L^p` for all `p : ℝ≥0∞`. -/
theorem memLp_exitRoundVal_condDiceLaw (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) (r : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) p
      (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  have := isFiniteMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
  have hm : AEStronglyMeasurable (fun ω ↦ (exitRoundVal P ω : ℝ))
      (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) :=
    (measurable_from_top.comp (measurable_exitRoundVal P)).aestronglyMeasurable
  exact memLp_of_bounded
    ((ae_bounds_condDiceLaw n w hw_nonneg hw_sum init P r).mono fun _ h ↦ h.1) hm p

/-- Under `condDiceLaw`, `(exitLocation P · : ℝ)` lies in `L^p` for all `p : ℝ≥0∞`. -/
theorem memLp_exitLocation_condDiceLaw (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) (r : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ (exitLocation P ω : ℝ)) p
      (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  have := isFiniteMeasure_condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
  have hm : AEStronglyMeasurable (fun ω ↦ (exitLocation P ω : ℝ))
      (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) :=
    (measurable_from_top.comp (measurable_exitLocation P)).aestronglyMeasurable
  exact memLp_of_bounded
    ((ae_bounds_condDiceLaw n w hw_nonneg hw_sum init P r).mono fun _ h ↦ h.2) hm p

/-- Expectation of any observable `g (exitRoundVal P ω) (exitLocation P ω)` under `condDiceLaw`
equals the finite hitting-probability sum divided by `truncExitProb`. -/
theorem integral_condDiceLaw_eq_div (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (g : ℕ → ℕ → ℝ) :
    ∫ ω, g (exitRoundVal P ω) (exitLocation P ω)
        ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r =
      (∑ k ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Icc (init + k) (init + n * k),
          g k m * hitProb (loadedDiePMF n w hw_nonneg hw_sum) init P k m) /
        truncExitProb n w init P r := by
  rw [condDiceLaw_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ← setIntegral_hittingRound_le_eq_sum n w hw_nonneg hw_sum init P r g,
    ENNReal.toReal_inv, ← measureReal_def,
    ← truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r, inv_mul_eq_div]

/-- Algebraic `k`-th conditional moment of exit duration
$\mathbb{E}[T^k \mid T \le r]$ over a field `K`. -/
def truncCondDurationMoment {K : Type*} [Field K] (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r k : ℕ) : K :=
  (∑ j ∈ Finset.Icc 1 r, (j : K) ^ k * (inducteePoly n w init P j).eval 1) /
    truncExitProb n w init P r

/-- Defining equation of `truncCondDurationMoment`. -/
theorem truncCondDurationMoment_def {K : Type*} [Field K] (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r k : ℕ) :
    truncCondDurationMoment n w init P r k =
      (∑ j ∈ Finset.Icc 1 r, (j : K) ^ k * (inducteePoly n w init P j).eval 1) /
        truncExitProb n w init P r := rfl

/-- At `k = 1`, `truncCondDurationMoment` coincides with `truncCondDuration`. -/
theorem truncCondDurationMoment_one {K : Type*} [Field K] (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondDurationMoment n w init P r 1 = truncCondDuration n w init P r := by
  simp [truncCondDurationMoment_def, truncCondDuration_eq_sum_div]

/-- Field-homomorphism transfer for `truncCondDurationMoment`. -/
theorem truncCondDurationMoment_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r k : ℕ) :
    φ (truncCondDurationMoment n w init P r k) =
      truncCondDurationMoment n (φ ∘ w) init P r k := by
  rw [truncCondDurationMoment_def, truncCondDurationMoment_def, map_div₀, map_sum,
    truncExitProb_map]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, map_natCast, ← inducteePoly_map, ← Polynomial.eval_map_apply, map_one]

/-- Algebraic `k`-th conditional moment of exiting location
$\mathbb{E}[X_T^k \mid T \le r]$ over a field `K`. -/
def truncCondLocationMoment {K : Type*} [Field K] (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r k : ℕ) : K :=
  (∑ j ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Icc (init + j) (init + n * j),
      (m : K) ^ k * (inducteePoly n w init P j).coeff m) /
    truncExitProb n w init P r

/-- Defining equation of `truncCondLocationMoment`. -/
theorem truncCondLocationMoment_def {K : Type*} [Field K] (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r k : ℕ) :
    truncCondLocationMoment n w init P r k =
      (∑ j ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Icc (init + j) (init + n * j),
          (m : K) ^ k * (inducteePoly n w init P j).coeff m) /
        truncExitProb n w init P r := rfl

/-- At `k = 1`, `truncCondLocationMoment` coincides with `truncCondLocation`. -/
theorem truncCondLocationMoment_one {K : Type*} [Field K] (n : ℕ) (w : ℕ → K) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondLocationMoment n w init P r 1 = truncCondLocation n w init P r := by
  rw [truncCondLocationMoment_def, truncCondLocation_eq_sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [pow_one]
  exact (eval_derivative_one_eq_sum_of_coeff_eq_zero _ _
    (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm)).symm

/-- Field-homomorphism transfer for `truncCondLocationMoment`. -/
theorem truncCondLocationMoment_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r k : ℕ) :
    φ (truncCondLocationMoment n w init P r k) =
      truncCondLocationMoment n (φ ∘ w) init P r k := by
  rw [truncCondLocationMoment_def, truncCondLocationMoment_def, map_div₀, map_sum,
    truncExitProb_map]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_pow, map_natCast, ← inducteePoly_map, Polynomial.coeff_map]

/-- Conditional expected duration `M_r` equals the expectation of `exitRoundVal P` under
`condDiceLaw`. -/
theorem truncCondDuration_eq_cond_integral (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondDuration n w init P r =
      ∫ ω, (exitRoundVal P ω : ℝ)
        ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r := by
  rw [truncCondDuration_eq_sum_div,
    integral_condDiceLaw_eq_div n w hw_nonneg hw_sum init P r (fun k _ ↦ (k : ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, eval_eq_sum_of_coeff_eq_zero _ (Finset.Icc (init + k) (init + n * k))
    (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm)]
  simp only [one_pow, mul_one]
  simp_rw [coeff_inducteePoly_eq_hitProb n w hw_nonneg hw_sum]

/-- Conditional expected exiting location `L_r` equals the expectation of `exitLocation P` under
`condDiceLaw`. -/
theorem truncCondLocation_eq_cond_integral (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    truncCondLocation n w init P r =
      ∫ ω, (exitLocation P ω : ℝ)
        ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r := by
  rw [truncCondLocation_eq_sum_div,
    integral_condDiceLaw_eq_div n w hw_nonneg hw_sum init P r (fun _ m ↦ (m : ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_derivative_one_eq_sum_of_coeff_eq_zero _ (Finset.Icc (init + k) (init + n * k))
    (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_inducteePoly_eq_hitProb n w hw_nonneg hw_sum]

/-- `truncCondDurationMoment` coincides with the `k`-th moment of `exitRoundVal P` under
`condDiceLaw`. -/
theorem truncCondDurationMoment_eq_cond_moment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r k : ℕ) :
    truncCondDurationMoment n w init P r k =
      moment (fun ω ↦ (exitRoundVal P ω : ℝ)) k
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  rw [truncCondDurationMoment_def, moment_def]
  change _ = ∫ ω, (exitRoundVal P ω : ℝ) ^ k
    ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
  rw [integral_condDiceLaw_eq_div n w hw_nonneg hw_sum init P r (fun j _ ↦ (j : ℝ) ^ k)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, eval_eq_sum_of_coeff_eq_zero _ (Finset.Icc (init + j) (init + n * j))
    (fun m hm ↦ coeff_inducteePoly_eq_zero_of_not_mem_Icc n w init P hm)]
  simp only [one_pow, mul_one]
  simp_rw [coeff_inducteePoly_eq_hitProb n w hw_nonneg hw_sum]

/-- `truncCondLocationMoment` coincides with the `k`-th moment of `exitLocation P` under
`condDiceLaw`. -/
theorem truncCondLocationMoment_eq_cond_moment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r k : ℕ) :
    truncCondLocationMoment n w init P r k =
      moment (fun ω ↦ (exitLocation P ω : ℝ)) k
        (condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r) := by
  rw [truncCondLocationMoment_def, moment_def]
  change _ = ∫ ω, (exitLocation P ω : ℝ) ^ k
    ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r
  rw [integral_condDiceLaw_eq_div n w hw_nonneg hw_sum init P r (fun _ m ↦ (m : ℝ) ^ k)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_inducteePoly_eq_hitProb n w hw_nonneg hw_sum]

end ConditionalLawAndMoments

end

end Papers.arxiv_2302_00143
