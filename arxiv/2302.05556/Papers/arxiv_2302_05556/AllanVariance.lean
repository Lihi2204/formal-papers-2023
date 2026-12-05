module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Ishizaki, Taichi Ichimura,
   Takahiro Kawaguchi, Yuichiro Yano, Yuko Hanado, "Higher-Order Allan Variance for Atomic
   Clocks of Arbitrary Order: Mathematical Foundation", arXiv:2302.05556 (v1),
   https://arxiv.org/abs/2302.05556, DOI: https://doi.org/10.1088/1681-7575/ad02fe. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05556.ClockProcess

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Polynomial.Basic

/-!
# Higher-Order Allan Variance, Analytical Expression, and Time-Independence Criterion

Formalization of Section IV (`\label{sec:highallan}`) of `arXiv:2302.05556v1`
(`manuscript4.0.tex`, lines 669–1249) under standard Lean axioms.

## Main declarations

- **Higher-order Allan variance (`\label{def:hoaver}`)**:
  - `Papers.«arxiv-2302.05556».higherOrderAllanVar`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_def`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_two`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_three`.
- **Analytical expression (`\label{thm:highallan}`)**:
  - `Papers.«arxiv-2302.05556».higherOrderAllanVar_eq`.
- **Polynomial representation and time-independence criterion**:
  - `Papers.«arxiv-2302.05556».higherOrderAllanPoly`,
    `Papers.«arxiv-2302.05556».higherOrderAllanPoly_def`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_eq_eval_poly`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_eq_const_of_le`,
    `Papers.«arxiv-2302.05556».coeff_higherOrderAllanPoly_eq_zero_of_lt`,
    `Papers.«arxiv-2302.05556».coeff_higherOrderAllanPoly_top`,
    `Papers.«arxiv-2302.05556».natDegree_higherOrderAllanPoly`,
    `Papers.«arxiv-2302.05556».tendsto_higherOrderAllanVar_atTop`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_timeIndependent_iff`.
- **Section IV.D examples and joint non-vacuity witness**:
  - `Papers.«arxiv-2302.05556».higherOrderAllanVar_eq_sum_of_eq`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_orderThree_two`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_orderThree_three`,
    `Papers.«arxiv-2302.05556».exists_nontrivial_higherOrderAllanVar`.
- **Proof-step asymptotic remainder repair and counterexample**:
  - `Papers.«arxiv-2302.05556».higherOrderAllanVar_sub_leading_isBigO`,
    `Papers.«arxiv-2302.05556».higherOrderAllanVar_sub_leading_isLittleO`,
    `Papers.«arxiv-2302.05556».not_higherOrderAllanVar_sub_leading_isLittleO`.

## Source correspondence

Corresponds to `arXiv:2302.05556v1` (`manuscript4.0.tex`,
Section IV, lines 669–1249):
- Section IV.A (`\label{def:hoaver}`, `\eqref{eq:hoallan}`, lines 697–745):
  `higherOrderAllanVar`, `higherOrderAllanVar_two`, `higherOrderAllanVar_three`.
- Section IV.B (`\label{thm:highallan}`, `\eqref{eq:highallan}`, lines 762–964):
  `higherOrderAllanVar_eq`.
- Section IV.C (lines 1168–1195):
  `higherOrderAllanPoly`, `higherOrderAllanVar_eq_eval_poly`,
  `higherOrderAllanVar_eq_const_of_le`, `coeff_higherOrderAllanPoly_eq_zero_of_lt`,
  `coeff_higherOrderAllanPoly_top`, `higherOrderAllanVar_timeIndependent_iff`.
- Section IV.D (`\eqref{eq:suballan}`, `\eqref{eq:subhad}`, line 1233):
  `higherOrderAllanVar_eq_sum_of_eq`, `higherOrderAllanVar_orderThree_two`,
  `higherOrderAllanVar_orderThree_three`.

## Formalization notes

In the proof of Theorem 3 (`manuscript4.0.tex:1191`), the asymptotic expansion writes the
subleading remainder as $o(t^{2n - 2N - 2})$ instead of $O(t^{2n - 2N - 2})$ (equivalently
$o(t^{2n - 2N - 1})$). See `README.md#formalization-notes`,
`higherOrderAllanVar_sub_leading_isBigO`, and `not_higherOrderAllanVar_sub_leading_isLittleO`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05556

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

/-! ### 1. Definition of higher-order Allan variance and low-order cases -/

/-- The $N$-th order Allan variance $\sigma_N^2(\tau; t)$ of an $n$-th order atomic clock model
with initial state $c$, noise amplitudes $q$, driving Brownian motions $W$, sampling
period $\tau$, and evaluation time $t$. -/
def higherOrderAllanVar {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (N : ℕ) (τ t : ℝ) : ℝ :=
  (allanNormConst N * τ ^ 2)⁻¹ *
    ∫ ω, ((fwdDiff τ)^[N] (fun s ↦ clockReading c q W s ω) t) ^ 2 ∂P

theorem higherOrderAllanVar_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (N : ℕ) (τ t : ℝ) :
    higherOrderAllanVar c q W P N τ t =
      (allanNormConst N * τ ^ 2)⁻¹ *
        ∫ ω, ((fwdDiff τ)^[N] (fun s ↦ clockReading c q W s ω) t) ^ 2 ∂P := by
  rfl

/-- For $N = 2$, the higher-order Allan variance coincides with the standard Allan variance. -/
theorem higherOrderAllanVar_two {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ t : ℝ) :
    higherOrderAllanVar c q W P 2 τ t =
      (2 * τ ^ 2)⁻¹ *
        ∫ ω, (clockReading c q W (t + 2 * τ) ω -
          2 * clockReading c q W (t + τ) ω + clockReading c q W t ω) ^ 2 ∂P := by
  simp only [higherOrderAllanVar_def, allanNormConst_two, fwdDiff_two_apply, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- For $N = 3$, the higher-order Allan variance coincides with the Hadamard variance. -/
theorem higherOrderAllanVar_three {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ t : ℝ) :
    higherOrderAllanVar c q W P 3 τ t =
      (6 * τ ^ 2)⁻¹ *
        ∫ ω, (clockReading c q W (t + 3 * τ) ω -
          3 * clockReading c q W (t + 2 * τ) ω +
          3 * clockReading c q W (t + τ) ω - clockReading c q W t ω) ^ 2 ∂P := by
  simp only [higherOrderAllanVar_def, allanNormConst_three, fwdDiff_three_apply, nsmul_eq_mul,
    Nat.cast_ofNat]

/-! ### 2. Analytical expression of higher-order Allan variance -/

private def stepNoiseWeights {n : ℕ} (N : ℕ) (τ : ℝ) (i : Fin N) (m : Fin n) : ℝ :=
  ∑ j ∈ Finset.range (i.1 + 1),
    binomialAggWeights N ⟨min j N, Nat.lt_succ_of_le (min_le_right j N)⟩ *
      (clockOutputMatrix n * clockTransitionMatrix n τ ^ (i.1 - j)) 0 m

private lemma fwdDiff_clockReading_ae_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (c q : Fin n → ℝ) {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsIndepBrownian W P) (N : ℕ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P,
      (fwdDiff τ)^[N] (fun s ↦ clockReading c q W s ω) t =
        (τ * ∑ m : Fin n, allanGamma N τ (m.1 + 1) * clockState c q W t ω m) +
          ∑ i : Fin N,
            stepNoiseWeights N τ i ⬝ᵥ
              clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω := by
  filter_upwards [clockState_add_nat_mul_ae hW c q] with ω hω
  rw [fwdDiff_iter_eq_sum_binomialAggWeights]
  have hterm :
      ∀ j : Fin (N + 1),
        binomialAggWeights N j * clockReading c q W (t + (N - j.1) • τ) ω =
          binomialAggWeights N j *
            ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1)) *ᵥ
              clockState c q W t ω) 0 +
          binomialAggWeights N j *
            ∑ r : Fin (N - j.1),
              ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1 - 1 - r.1)) *ᵥ
                clockStepNoise q W (t + (r.1 : ℝ) * τ) τ ω) 0 := by
    intro j
    rw [nsmul_eq_mul, clockReading_apply, hω t τ ht hτ.le (N - j.1), Matrix.mulVec_add,
      Pi.add_apply, Matrix.mulVec_mulVec, Matrix.mulVec_sum, Finset.sum_apply, mul_add]
    congr 2
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mulVec_mulVec]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · have hmul :
        ∀ j : Fin (N + 1),
          binomialAggWeights N j *
            ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1)) *ᵥ
              clockState c q W t ω) 0 =
            ∑ m : Fin n,
              (binomialAggWeights N j *
                (clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1)) 0 m) *
                clockState c q W t ω m := by
      intro j
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hmul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    have hpow :
        (∑ j : Fin (N + 1),
          binomialAggWeights N j *
            (clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1)) 0 m) =
          ∑ j : Fin (N + 1),
            binomialAggWeights N j * (((N - j.1 : ℕ) : ℝ) * τ) ^ m.1 /
              (m.1.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [clockOutputMatrix_mul_clockTransitionMatrix_pow_apply, mul_comm τ, mul_div_assoc]
    rw [hpow]
    simpa only [Nat.add_sub_cancel] using
      sum_binomialAggWeights_pow_eq_mul_allanGamma (N := N) (m := m.1 + 1) (by omega) hτ.ne'
  · have hcast :
        (∑ j : Fin (N + 1),
          binomialAggWeights N j *
            ∑ r : Fin (N - j.1),
              ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1 - 1 - r.1)) *ᵥ
                clockStepNoise q W (t + (r.1 : ℝ) * τ) τ ω) 0) =
          ∑ j : Fin N,
            ∑ r : Fin (N - j.1),
              binomialAggWeights N j.castSucc *
                ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1 - 1 - r.1)) *ᵥ
                  clockStepNoise q W (t + (r.1 : ℝ) * τ) τ ω) 0 := by
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (∑ r : Fin (N - (Fin.last N).1),
            ((clockOutputMatrix n *
              clockTransitionMatrix n τ ^ (N - (Fin.last N).1 - 1 - r.1)) *ᵥ
              clockStepNoise q W (t + (r.1 : ℝ) * τ) τ ω) 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦
          False.elim (Nat.not_lt_zero r.1 (by simpa only [Fin.val_last, Nat.sub_self] using r.2))
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc, Finset.mul_sum]
    rw [hcast]
    let G : Fin N → Fin N → ℝ := fun j i ↦
      binomialAggWeights N j.castSucc *
        ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (i.1 - j.1)) *ᵥ
          clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω) 0
    have hreidx :
        ∀ j : Fin N,
          (∑ r : Fin (N - j.1),
            binomialAggWeights N j.castSucc *
              ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1 - 1 - r.1)) *ᵥ
                clockStepNoise q W (t + (r.1 : ℝ) * τ) τ ω) 0) =
            ∑ i : Fin N, if j ≤ i then G j i else 0 := by
      intro j
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun i hi ↦ ⟨N - 1 - i.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
          omega⟩) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi₁ hi₂
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext (by omega)
      · intro r _
        refine ⟨⟨N - 1 - r.1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          omega
        · ext
          dsimp only
          omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
        dsimp only [G]
        have h2 : N - j.1 - 1 - (N - 1 - i.1) = i.1 - j.1 := by omega
        rw [h2]
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hj_sum :
        (∑ j : Fin N, if j ≤ i then G j i else 0) =
          ∑ j ∈ Finset.range (i.1 + 1),
            binomialAggWeights N ⟨min j N, Nat.lt_succ_of_le (min_le_right j N)⟩ *
              ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (i.1 - j)) *ᵥ
                clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω) 0 := by
      let f : ℕ → ℝ := fun k ↦
        if h : k < N then if (⟨k, h⟩ : Fin N) ≤ i then G ⟨k, h⟩ i else 0 else 0
      have hsum_f : (∑ j : Fin N, if j ≤ i then G j i else 0) = ∑ k ∈ Finset.range N, f k := by
        rw [← Fin.sum_univ_eq_sum_range f N]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true j.2)]
      rw [hsum_f]
      symm
      refine Finset.sum_subset_zero_on_sdiff
        (Finset.range_mono (Nat.succ_le_of_lt i.2)) ?_ ?_
      · intro j hj
        obtain ⟨hj_range, hnot⟩ := Finset.mem_sdiff.mp hj
        have hj_lt : j < N := Finset.mem_range.mp hj_range
        have hnot_le : ¬ (⟨j, hj_lt⟩ : Fin N) ≤ i := by
          simp only [Fin.le_def]
          intro hle
          exact hnot (Finset.mem_range.mpr (by omega))
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hj_lt),
          ite_eq_right_of_eq_false _ _ (eq_false hnot_le)]
      · intro j hj
        have hj_le : j ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj_lt : j < N := lt_of_le_of_lt hj_le i.2
        have hle : (⟨j, hj_lt⟩ : Fin N) ≤ i := Fin.le_def.mpr hj_le
        have hidx : (⟨min j N, Nat.lt_succ_of_le (min_le_right j N)⟩ : Fin (N + 1)) =
            (⟨j, hj_lt⟩ : Fin N).castSucc := by
          ext
          exact min_eq_left hj_lt.le
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hj_lt),
          ite_eq_left_of_eq_true _ _ (eq_true hle)]
        simp only [G, hidx]
    rw [hj_sum]
    simp only [stepNoiseWeights, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private lemma sum_stepNoiseWeights_dotProduct_cov {n : ℕ} (q : Fin n → ℝ) (N : ℕ) (τ : ℝ) :
    ∑ i : Fin N, stepNoiseWeights N τ i ⬝ᵥ (clockDiscreteNoiseCov q τ *ᵥ stepNoiseWeights N τ i) =
      ∑ m : Fin n, (q m) ^ 2 * (allanCoeff N m.1 * τ ^ (2 * m.1 + 1)) := by
  simp_rw [dotProduct_mulVec_clockDiscreteNoiseCov]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hinner :
      ∀ (i : Fin N) (s : ℝ),
        (∑ r : Fin n,
          if r ≤ m then
            stepNoiseWeights N τ i r * s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ)
          else 0) =
          (m.1.factorial : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (i.1 + 1),
              (-1 : ℝ) ^ j * (N.choose j : ℝ) * (((i.1 - j : ℕ) : ℝ) * τ + s) ^ m.1 := by
    intro i s
    have hexpand :
        ∀ r : Fin n,
          (if r ≤ m then
            stepNoiseWeights N τ i r * s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ)
          else 0) =
            ∑ j ∈ Finset.range (i.1 + 1),
              if r ≤ m then
                binomialAggWeights N ⟨min j N, Nat.lt_succ_of_le (min_le_right j N)⟩ *
                  (((((i.1 - j : ℕ) : ℝ) * τ) ^ r.1 / (r.1.factorial : ℝ)) *
                    (s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ)))
              else 0 := by
      intro r
      split_ifs with hrm
      · dsimp only [stepNoiseWeights]
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [clockOutputMatrix_mul_clockTransitionMatrix_pow_apply, mul_comm τ]
        ring
      · simp
    simp_rw [hexpand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmin : min j N = j := min_eq_left (le_trans hj_le i.2.le)
    have hsplit :
        (∑ r : Fin n,
          if r ≤ m then
            binomialAggWeights N ⟨min j N, Nat.lt_succ_of_le (min_le_right j N)⟩ *
              (((((i.1 - j : ℕ) : ℝ) * τ) ^ r.1 / (r.1.factorial : ℝ)) *
                (s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ)))
          else 0) =
          binomialAggWeights N ⟨min j N, Nat.lt_succ_of_le (min_le_right j N)⟩ *
            ∑ r ∈ Finset.range (m.1 + 1),
              ((((i.1 - j : ℕ) : ℝ) * τ) ^ r / (r.factorial : ℝ)) *
                (s ^ (m.1 - r) / ((m.1 - r).factorial : ℝ)) := by
      have hfactor :
          (∑ r : Fin n,
            if r ≤ m then
              binomialAggWeights N ⟨min j N, Nat.lt_succ_of_le (min_le_right j N)⟩ *
                (((((i.1 - j : ℕ) : ℝ) * τ) ^ r.1 / (r.1.factorial : ℝ)) *
                  (s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ)))
            else 0) =
            binomialAggWeights N ⟨min j N, Nat.lt_succ_of_le (min_le_right j N)⟩ *
              ∑ r : Fin n,
                if r ≤ m then
                  ((((i.1 - j : ℕ) : ℝ) * τ) ^ r.1 / (r.1.factorial : ℝ)) *
                    (s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ))
                else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring
      rw [hfactor]
      congr 1
      let f : ℕ → ℝ := fun k ↦
        if h : k < n then
          if (⟨k, h⟩ : Fin n) ≤ m then
            ((((i.1 - j : ℕ) : ℝ) * τ) ^ k / (k.factorial : ℝ)) *
              (s ^ (m.1 - k) / ((m.1 - k).factorial : ℝ))
          else 0
        else 0
      have hsum_f :
          (∑ r : Fin n,
            if r ≤ m then
              ((((i.1 - j : ℕ) : ℝ) * τ) ^ r.1 / (r.1.factorial : ℝ)) *
                (s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ))
            else 0) = ∑ k ∈ Finset.range n, f k := by
        rw [← Fin.sum_univ_eq_sum_range f n]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true r.2)]
      rw [hsum_f]
      symm
      refine Finset.sum_subset_zero_on_sdiff
        (Finset.range_mono (Nat.succ_le_of_lt m.2)) ?_ ?_
      · intro r hr
        obtain ⟨hr_range, hnot⟩ := Finset.mem_sdiff.mp hr
        have hr_lt : r < n := Finset.mem_range.mp hr_range
        have hnot_le : ¬ (⟨r, hr_lt⟩ : Fin n) ≤ m := by
          simp only [Fin.le_def]
          intro hle
          exact hnot (Finset.mem_range.mpr (by omega))
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hr_lt),
          ite_eq_right_of_eq_false _ _ (eq_false hnot_le)]
      · intro r hr
        have hr_le : r ≤ m.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hr_lt : r < n := lt_of_le_of_lt hr_le m.2
        have hle : (⟨r, hr_lt⟩ : Fin n) ≤ m := Fin.le_def.mpr hr_le
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hr_lt),
          ite_eq_left_of_eq_true _ _ (eq_true hle)]
    rw [hsplit]
    have hbin :
        (∑ r ∈ Finset.range (m.1 + 1),
          ((((i.1 - j : ℕ) : ℝ) * τ) ^ r / (r.factorial : ℝ)) *
            (s ^ (m.1 - r) / ((m.1 - r).factorial : ℝ))) =
          (m.1.factorial : ℝ)⁻¹ * (((i.1 - j : ℕ) : ℝ) * τ + s) ^ m.1 := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ m.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfac_m : (m.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_r : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_mr : ((m.1 - r).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch :
          (m.1.choose r : ℝ) * (r.factorial : ℝ) * ((m.1 - r).factorial : ℝ) =
            (m.1.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr_le
      field_simp [hfac_m, hfac_r, hfac_mr]
      rw [← hch]
      ring
    rw [hbin, binomialAggWeights_apply]
    dsimp only
    rw [hmin]
    ring
  have hsq :
      ∀ i : Fin N,
        (∫ s in (0 : ℝ)..τ,
          (∑ r : Fin n,
            if r ≤ m then
              stepNoiseWeights N τ i r * s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ)
            else 0) ^ 2) =
          ((m.1.factorial : ℝ)⁻¹) ^ 2 *
            ∫ s in (0 : ℝ)..τ,
              (∑ j ∈ Finset.range (i.1 + 1),
                (-1 : ℝ) ^ j * (N.choose j : ℝ) * (((i.1 - j : ℕ) : ℝ) * τ + s) ^ m.1) ^ 2 := by
    intro i
    have hfun :
        (fun s : ℝ ↦
          (∑ r : Fin n,
            if r ≤ m then
              stepNoiseWeights N τ i r * s ^ (m.1 - r.1) / ((m.1 - r.1).factorial : ℝ)
            else 0) ^ 2) =
          fun s : ℝ ↦
            ((m.1.factorial : ℝ)⁻¹) ^ 2 *
              (∑ j ∈ Finset.range (i.1 + 1),
                (-1 : ℝ) ^ j * (N.choose j : ℝ) * (((i.1 - j : ℕ) : ℝ) * τ + s) ^ m.1) ^ 2 := by
      ext s
      rw [hinner i s, mul_pow]
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hsq]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    ∫ s in (0 : ℝ)..τ,
      (∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ j * (N.choose j : ℝ) * (((i - j : ℕ) : ℝ) * τ + s) ^ m.1) ^ 2) N]
  exact sum_integral_binomial_shift_pow_sq N m.1 τ

/-- Analytical expression for the $N$-th order Allan variance of an $n$-th order atomic clock
model for any $t \ge 0$, $N \ge 1$, and $\tau > 0$. -/
theorem higherOrderAllanVar_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) {N : ℕ} (hN : 1 ≤ N) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    higherOrderAllanVar c q W P N τ t =
      (∑ i : Fin n, ∑ j : Fin n,
        allanGamma N τ (i.1 + 1) * allanGamma N τ (j.1 + 1) / allanNormConst N *
          ∫ ω, clockState c q W t ω i * clockState c q W t ω j ∂P) +
      ∑ m : Fin n,
        allanCoeff N m.1 / allanNormConst N * (q m) ^ 2 * τ ^ (2 * (m.1 : ℤ) - 1) := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦
    τ * ∑ m : Fin n, allanGamma N τ (m.1 + 1) * clockState c q W t ω m
  let V : Ω → ℝ := fun ω ↦
    ∑ i : Fin N,
      stepNoiseWeights N τ i ⬝ᵥ clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω
  have hX_sum :
      MemLp (∑ m : Fin n, fun ω ↦ allanGamma N τ (m.1 + 1) * clockState c q W t ω m) 2 P :=
    memLp_finsetSum' Finset.univ fun m _ ↦ (memLp_clockState_coord hW c q ht m).const_mul _
  have hX_lp : MemLp X 2 P := by
    simpa only [X, Finset.sum_apply] using hX_sum.const_mul τ
  have hV_sum :
      MemLp
        (∑ i : Fin N, ∑ m : Fin n, fun ω ↦
          stepNoiseWeights N τ i m *
            clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω m)
        2 P :=
    memLp_finsetSum' Finset.univ fun i _ ↦
      memLp_finsetSum' Finset.univ fun m _ ↦
        (memLp_clockStepNoise_coord hW q _ hτ.le m).const_mul _
  have hV_eq :
      V = ∑ i : Fin N, ∑ m : Fin n, fun ω ↦
        stepNoiseWeights N τ i m *
          clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω m := by
    ext ω
    simp only [V, dotProduct, Finset.sum_apply]
  have hV_lp : MemLp V 2 P := hV_eq ▸ hV_sum
  have hXV_int : Integrable (fun ω ↦ X ω * V ω) P := hX_lp.integrable_mul hV_lp
  have hXX_int : Integrable (fun ω ↦ X ω ^ 2) P := by
    have hXX_eq_mul : (fun ω ↦ X ω ^ 2) = X * X := by
      ext ω
      simp only [Pi.mul_apply, sq]
    exact hXX_eq_mul ▸ hX_lp.integrable_mul hX_lp
  have hVV_int : Integrable (fun ω ↦ V ω ^ 2) P := by
    have hVV_eq_mul : (fun ω ↦ V ω ^ 2) = V * V := by
      ext ω
      simp only [Pi.mul_apply, sq]
    exact hVV_eq_mul ▸ hV_lp.integrable_mul hV_lp
  have hae_sq :
      (fun ω ↦ ((fwdDiff τ)^[N] (fun s ↦ clockReading c q W s ω) t) ^ 2) =ᵐ[P]
        fun ω ↦ (X ω ^ 2 + 2 * (X ω * V ω)) + V ω ^ 2 := by
    filter_upwards [fwdDiff_clockReading_ae_eq c q hW N hτ ht] with ω hω
    rw [hω]
    ring
  have hsplit :
      (∫ ω, ((fwdDiff τ)^[N] (fun s ↦ clockReading c q W s ω) t) ^ 2 ∂P) =
        (∫ ω, X ω ^ 2 ∂P) + 2 * (∫ ω, X ω * V ω ∂P) + (∫ ω, V ω ^ 2 ∂P) := by
    have h12 : Integrable (fun ω ↦ X ω ^ 2 + 2 * (X ω * V ω)) P :=
      hXX_int.add (hXV_int.const_mul 2)
    rw [integral_congr_ae hae_sq, integral_add h12 hVV_int,
      integral_add hXX_int (hXV_int.const_mul 2), integral_const_mul]
  have hXV_zero : ∫ ω, X ω * V ω ∂P = 0 := by
    have hexp :
        (fun ω ↦ X ω * V ω) = fun ω ↦
          ∑ m : Fin n, ∑ i : Fin N, ∑ r : Fin n,
            (τ * allanGamma N τ (m.1 + 1) * stepNoiseWeights N τ i r) *
              (clockState c q W t ω m *
                clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω r) := by
      ext ω
      dsimp only [X, V]
      have hX :
          (τ * ∑ m : Fin n, allanGamma N τ (m.1 + 1) * clockState c q W t ω m) =
            ∑ m : Fin n, τ * (allanGamma N τ (m.1 + 1) * clockState c q W t ω m) :=
        Finset.mul_sum _ _ _
      rw [hX, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hint_term :
        ∀ (m : Fin n) (i : Fin N) (r : Fin n),
          Integrable (fun ω ↦
            (τ * allanGamma N τ (m.1 + 1) * stepNoiseWeights N τ i r) *
              (clockState c q W t ω m *
                clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω r)) P := by
      intro m i r
      exact ((memLp_clockState_coord hW c q ht m).integrable_mul
        (memLp_clockStepNoise_coord hW q _ hτ.le r)).const_mul _
    rw [hexp, integral_finsetSum _ fun m _ ↦
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun r _ ↦ hint_term m i r]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun r _ ↦ hint_term m i r]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun r _ ↦ hint_term m i r]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_const_mul, integral_clockState_mul_clockStepNoise_eq_zero hW c q ht
      (le_add_of_nonneg_right (by positivity)) hτ.le m r, mul_zero]
  have hXX_eq :
      (∫ ω, X ω ^ 2 ∂P) =
        τ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          allanGamma N τ (i.1 + 1) * allanGamma N τ (j.1 + 1) *
            ∫ ω, clockState c q W t ω i * clockState c q W t ω j ∂P := by
    have hexp :
        (fun ω ↦ X ω ^ 2) = fun ω ↦
          ∑ i : Fin n, ∑ j : Fin n,
            (τ ^ 2 * (allanGamma N τ (i.1 + 1) * allanGamma N τ (j.1 + 1))) *
              (clockState c q W t ω i * clockState c q W t ω j) := by
      ext ω
      dsimp only [X]
      rw [mul_pow,
        sq (∑ m : Fin n, allanGamma N τ (m.1 + 1) * clockState c q W t ω m),
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_clockState_mul hW c q ht i j).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (integrable_clockState_mul hW c q ht i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    ring
  have hVV_eq :
      (∫ ω, V ω ^ 2 ∂P) =
        ∑ i : Fin N,
          stepNoiseWeights N τ i ⬝ᵥ (clockDiscreteNoiseCov q τ *ᵥ stepNoiseWeights N τ i) := by
    have hexp :
        (fun ω ↦ V ω ^ 2) = fun ω ↦
          ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin n, ∑ s : Fin n,
            (stepNoiseWeights N τ i r * stepNoiseWeights N τ j s) *
              (clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω r *
                clockStepNoise q W (t + ((N - 1 - j.1 : ℕ) : ℝ) * τ) τ ω s) := by
      ext ω
      simp only [V, sq, Finset.sum_mul_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hint_term :
        ∀ (i j : Fin N) (r s : Fin n),
          Integrable (fun ω ↦
            (stepNoiseWeights N τ i r * stepNoiseWeights N τ j s) *
              (clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω r *
                clockStepNoise q W (t + ((N - 1 - j.1 : ℕ) : ℝ) * τ) τ ω s)) P := by
      intro i j r s
      exact ((memLp_clockStepNoise_coord hW q _ hτ.le r).integrable_mul
        (memLp_clockStepNoise_coord hW q _ hτ.le s)).const_mul _
    rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint_term i j r s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ hint_term i j r s]
    rw [Finset.sum_eq_single i]
    · rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint_term i i r s]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum _ fun s _ ↦ hint_term i i r s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_const_mul, integral_clockStepNoise_mul_eq hW q _ hτ.le r s]
      ring
    · intro j _ hji
      rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint_term i j r s]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [integral_finsetSum _ fun s _ ↦ hint_term i j r s]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [integral_const_mul]
      rcases lt_or_gt_of_ne hji with hj_lt_i | hi_lt_j
      · have hle :
            (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) + τ ≤
              t + ((N - 1 - j.1 : ℕ) : ℝ) * τ := by
          have hsub : ((N - 1 - i.1 : ℕ) : ℝ) + 1 ≤ ((N - 1 - j.1 : ℕ) : ℝ) := by
            exact_mod_cast (show N - 1 - i.1 + 1 ≤ N - 1 - j.1 by omega)
          nlinarith
        rw [integral_clockStepNoise_mul_eq_zero_of_le hW q (by positivity) hτ.le hτ.le hle r s,
          mul_zero]
      · have hcomm :
            (fun ω ↦
              clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω r *
                clockStepNoise q W (t + ((N - 1 - j.1 : ℕ) : ℝ) * τ) τ ω s) =
              fun ω ↦
                clockStepNoise q W (t + ((N - 1 - j.1 : ℕ) : ℝ) * τ) τ ω s *
                  clockStepNoise q W (t + ((N - 1 - i.1 : ℕ) : ℝ) * τ) τ ω r := by
          ext ω
          ring
        have hle :
            (t + ((N - 1 - j.1 : ℕ) : ℝ) * τ) + τ ≤
              t + ((N - 1 - i.1 : ℕ) : ℝ) * τ := by
          have hsub : ((N - 1 - j.1 : ℕ) : ℝ) + 1 ≤ ((N - 1 - i.1 : ℕ) : ℝ) := by
            exact_mod_cast (show N - 1 - j.1 + 1 ≤ N - 1 - i.1 by omega)
          nlinarith
        rw [hcomm,
          integral_clockStepNoise_mul_eq_zero_of_le hW q (by positivity) hτ.le hτ.le hle s r,
          mul_zero]
    · intro hi_not
      exact False.elim (hi_not (Finset.mem_univ i))
  rw [higherOrderAllanVar_def, hsplit, hXV_zero, mul_zero, add_zero, hXX_eq, hVV_eq,
    sum_stepNoiseWeights_dotProduct_cov, mul_add]
  have hnorm : allanNormConst N ≠ 0 := allanNormConst_ne_zero hN
  have hτ_ne : τ ≠ 0 := hτ.ne'
  congr 1
  · rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hnorm, hτ_ne]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hzpow : (τ ^ 2)⁻¹ * τ ^ (2 * m.1 + 1) = τ ^ (2 * (m.1 : ℤ) - 1) := by
      calc
        (τ ^ 2)⁻¹ * τ ^ (2 * m.1 + 1)
          = τ ^ (-(2 : ℤ)) * τ ^ ((2 * m.1 + 1 : ℕ) : ℤ) := by
            rw [← zpow_natCast τ 2, ← zpow_neg, ← zpow_natCast τ (2 * m.1 + 1)]
            norm_cast
        _ = τ ^ (-(2 : ℤ) + ((2 * m.1 + 1 : ℕ) : ℤ)) := (zpow_add₀ hτ_ne _ _).symm
        _ = τ ^ (2 * (m.1 : ℤ) - 1) := by
            congr 1
            omega
    calc
      (allanNormConst N * τ ^ 2)⁻¹ * ((q m) ^ 2 * (allanCoeff N m.1 * τ ^ (2 * m.1 + 1)))
        = allanCoeff N m.1 / allanNormConst N * (q m) ^ 2 *
            ((τ ^ 2)⁻¹ * τ ^ (2 * m.1 + 1)) := by
          rw [mul_inv, div_eq_mul_inv]
          ring
      _ = allanCoeff N m.1 / allanNormConst N * (q m) ^ 2 * τ ^ (2 * (m.1 : ℤ) - 1) := by
          rw [hzpow]

/-! ### 3. Polynomial form and time-independence criterion -/

/-- The polynomial in evaluation time $t$ giving the $N$-th order Allan variance of an $n$-th
order atomic clock model for $t \ge 0$. -/
def higherOrderAllanPoly {n : ℕ} (c q : Fin n → ℝ) (N : ℕ) (τ : ℝ) : Polynomial ℝ :=
  (∑ i : Fin n, ∑ j : Fin n,
    Polynomial.C (allanGamma N τ (i.1 + 1) * allanGamma N τ (j.1 + 1) / allanNormConst N) *
      ((∑ m : Fin n, if i ≤ m then
          Polynomial.monomial (m.1 - i.1) (c m / ((m.1 - i.1).factorial : ℝ)) else 0) *
        (∑ m : Fin n, if j ≤ m then
          Polynomial.monomial (m.1 - j.1) (c m / ((m.1 - j.1).factorial : ℝ)) else 0) +
      ∑ m : Fin n, if max i.1 j.1 ≤ m.1 then
        Polynomial.monomial ((m.1 - i.1) + (m.1 - j.1) + 1)
          (allanStateCovCoeff i.1 j.1 m.1 * (q m) ^ 2) else 0)) +
  Polynomial.C (∑ m : Fin n,
    allanCoeff N m.1 / allanNormConst N * (q m) ^ 2 * τ ^ (2 * (m.1 : ℤ) - 1))

theorem higherOrderAllanPoly_def {n : ℕ} (c q : Fin n → ℝ) (N : ℕ) (τ : ℝ) :
    higherOrderAllanPoly c q N τ =
      (∑ i : Fin n, ∑ j : Fin n,
        Polynomial.C (allanGamma N τ (i.1 + 1) * allanGamma N τ (j.1 + 1) / allanNormConst N) *
          ((∑ m : Fin n, if i ≤ m then
              Polynomial.monomial (m.1 - i.1) (c m / ((m.1 - i.1).factorial : ℝ)) else 0) *
            (∑ m : Fin n, if j ≤ m then
              Polynomial.monomial (m.1 - j.1) (c m / ((m.1 - j.1).factorial : ℝ)) else 0) +
          ∑ m : Fin n, if max i.1 j.1 ≤ m.1 then
            Polynomial.monomial ((m.1 - i.1) + (m.1 - j.1) + 1)
              (allanStateCovCoeff i.1 j.1 m.1 * (q m) ^ 2) else 0)) +
      Polynomial.C (∑ m : Fin n,
        allanCoeff N m.1 / allanNormConst N * (q m) ^ 2 * τ ^ (2 * (m.1 : ℤ) - 1)) := by
  rfl

/-- For $t \ge 0$, $N \ge 1$, and $\tau > 0$, the higher-order Allan variance equals the
evaluation of `higherOrderAllanPoly c q N τ` at $t$. -/
theorem higherOrderAllanVar_eq_eval_poly {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) {N : ℕ} (hN : 1 ≤ N) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    higherOrderAllanVar c q W P N τ t = (higherOrderAllanPoly c q N τ).eval t := by
  rw [higherOrderAllanVar_eq c q W hW hN hτ ht, higherOrderAllanPoly_def,
    Polynomial.eval_add, Polynomial.eval_C]
  congr 1
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    integral_clockState_mul_eq_sum hW c q ht i j]
  congr 1
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ ↦ ?_)
  · refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      (Finset.sum_congr rfl fun m _ ↦ ?_) <;>
    · split_ifs
      · rw [Polynomial.eval_monomial]
        ring
      · rw [Polynomial.eval_zero]
  · split_ifs
    · rw [Polynomial.eval_monomial]
    · rw [Polynomial.eval_zero]

/-- Whenever $n \le N$, the higher-order Allan variance reduces to the time-independent noise
sum for every $t \ge 0$. -/
theorem higherOrderAllanVar_eq_const_of_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) {N : ℕ} (hN : 1 ≤ N) (h : n ≤ N)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    higherOrderAllanVar c q W P N τ t =
      ∑ m : Fin n, allanCoeff N m.1 / allanNormConst N * (q m) ^ 2 * τ ^ (2 * (m.1 : ℤ) - 1) := by
  rw [higherOrderAllanVar_eq c q W hW hN hτ ht]
  have hzero :
      (∑ i : Fin n, ∑ j : Fin n,
        allanGamma N τ (i.1 + 1) * allanGamma N τ (j.1 + 1) / allanNormConst N *
          ∫ ω, clockState c q W t ω i * clockState c q W t ω j ∂P) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [allanGamma_eq_zero_of_le (by omega) (by omega) τ, zero_mul, zero_div, zero_mul]
  rw [hzero, zero_add]

private lemma coeff_meanPoly_eq_zero_of_lt {n : ℕ} (c : Fin n → ℝ) {N : ℕ}
    {i : Fin n} (hi : N ≤ i.1) {k : ℕ} (hk : n - 1 - N < k) :
    (∑ m : Fin n,
      if i ≤ m then Polynomial.monomial (m.1 - i.1) (c m / ((m.1 - i.1).factorial : ℝ))
      else 0).coeff k = 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  split_ifs
  · have hm_lt : m.1 < n := m.2
    exact Polynomial.coeff_monomial_of_ne _ (by omega)
  · exact Polynomial.coeff_zero k

private lemma coeff_meanPoly_mul_eq_zero {n : ℕ} (c : Fin n → ℝ) {N : ℕ}
    {i j : Fin n} (hi : N ≤ i.1) (hj : N ≤ j.1) {d : ℕ} (hd : 2 * n - 2 * N - 1 ≤ d) :
    ((∑ m : Fin n,
        if i ≤ m then Polynomial.monomial (m.1 - i.1) (c m / ((m.1 - i.1).factorial : ℝ))
        else 0) *
      (∑ m : Fin n,
        if j ≤ m then Polynomial.monomial (m.1 - j.1) (c m / ((m.1 - j.1).factorial : ℝ))
        else 0)).coeff d = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  rcases le_or_gt x.1 (n - 1 - N) with h1 | h1
  · have h2 : n - 1 - N < x.2 := by omega
    rw [coeff_meanPoly_eq_zero_of_lt c hj h2, mul_zero]
  · rw [coeff_meanPoly_eq_zero_of_lt c hi h1, zero_mul]

/-- Every polynomial coefficient of `higherOrderAllanPoly c q N τ` strictly above degree
$2n - 2N - 1$ vanishes when $N < n$. -/
theorem coeff_higherOrderAllanPoly_eq_zero_of_lt {n N : ℕ} (c q : Fin n → ℝ) (τ : ℝ)
    (hNn : N < n) {d : ℕ} (hd : 2 * n - 2 * N - 1 < d) :
    (higherOrderAllanPoly c q N τ).coeff d = 0 := by
  rw [higherOrderAllanPoly_def, Polynomial.coeff_add, Polynomial.coeff_C,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul]
  by_cases hi : i.1 < N
  · rw [allanGamma_eq_zero_of_le (m := i.1 + 1) (by omega) (by omega) τ,
      zero_mul, zero_div, zero_mul]
  · by_cases hj : j.1 < N
    · rw [allanGamma_eq_zero_of_le (m := j.1 + 1) (by omega) (by omega) τ,
        mul_zero, zero_div, zero_mul]
    · have hiN : N ≤ i.1 := Nat.le_of_not_lt hi
      have hjN : N ≤ j.1 := Nat.le_of_not_lt hj
      rw [Polynomial.coeff_add, coeff_meanPoly_mul_eq_zero c hiN hjN (by omega), zero_add,
        Polynomial.finsetSum_coeff]
      have hstoch :
          (∑ m : Fin n,
            (if max i.1 j.1 ≤ m.1 then
              Polynomial.monomial ((m.1 - i.1) + (m.1 - j.1) + 1)
                (allanStateCovCoeff i.1 j.1 m.1 * (q m) ^ 2)
            else 0).coeff d) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        split_ifs
        · have hm_lt : m.1 < n := m.2
          exact Polynomial.coeff_monomial_of_ne _ (by omega)
        · exact Polynomial.coeff_zero d
      rw [hstoch, mul_zero]

/-- Leading polynomial coefficient of `higherOrderAllanPoly c q N τ` at degree $2n - 2N - 1$
when $N < n$. -/
theorem coeff_higherOrderAllanPoly_top {n N : ℕ} (c q : Fin n → ℝ) (τ : ℝ) (hNn : N < n) :
    (higherOrderAllanPoly c q N τ).coeff (2 * n - 2 * N - 1) =
      (allanGamma N τ (N + 1)) ^ 2 / allanNormConst N *
        allanStateCovCoeff N N (n - 1) * (q ⟨n - 1, by omega⟩) ^ 2 := by
  let D : ℕ := 2 * n - 2 * N - 1
  have hD_pos : D ≠ 0 := by
    dsimp only [D]
    omega
  rw [higherOrderAllanPoly_def, Polynomial.coeff_add, Polynomial.coeff_C,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hD_pos), add_zero, Polynomial.finsetSum_coeff]
  let i₀ : Fin n := ⟨N, hNn⟩
  let m₀ : Fin n := ⟨n - 1, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_add,
        coeff_meanPoly_mul_eq_zero c (le_refl N) (le_refl N) (le_refl D), zero_add,
        Polynomial.finsetSum_coeff, Finset.sum_eq_single m₀]
      · have hle : max i₀.1 i₀.1 ≤ m₀.1 := by
          dsimp only [i₀, m₀]
          omega
        have hdeg : (m₀.1 - i₀.1) + (m₀.1 - i₀.1) + 1 = D := by
          dsimp only [i₀, m₀, D]
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), Polynomial.coeff_monomial,
          show (m₀.1 - i₀.1) + (m₀.1 - i₀.1) + 1 = 2 * n - 2 * N - 1 from hdeg,
          Finsupp.single_eq_same]
        dsimp only [i₀, m₀]
        ring
      · intro m _ hm
        split_ifs with hmle
        · have hm_lt : m.1 < n := m.2
          have hne : (m.1 - i₀.1) + (m.1 - i₀.1) + 1 ≠ D := by
            have hm_ne : m.1 ≠ n - 1 := fun h ↦ hm (Fin.ext h)
            have hi₀ : i₀.1 = N := rfl
            have hD : D = 2 * n - 2 * N - 1 := rfl
            omega
          exact Polynomial.coeff_monomial_of_ne _ hne.symm
        · exact Polynomial.coeff_zero D
      · intro hm_not
        exact False.elim (hm_not (Finset.mem_univ m₀))
    · intro j _ hj
      rw [Polynomial.coeff_C_mul]
      by_cases hjN : j.1 < N
      · rw [allanGamma_eq_zero_of_le (m := j.1 + 1) (by omega) (by omega) τ,
          mul_zero, zero_div, zero_mul]
      · have hNj : N < j.1 := lt_of_le_of_ne (Nat.le_of_not_lt hjN) fun h ↦
          hj (Fin.ext h.symm)
        rw [Polynomial.coeff_add,
          coeff_meanPoly_mul_eq_zero c (le_refl N) hNj.le (le_refl D), zero_add,
          Polynomial.finsetSum_coeff]
        have hstoch :
            (∑ m : Fin n,
              (if max i₀.1 j.1 ≤ m.1 then
                Polynomial.monomial ((m.1 - i₀.1) + (m.1 - j.1) + 1)
                  (allanStateCovCoeff i₀.1 j.1 m.1 * (q m) ^ 2)
              else 0).coeff D) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          split_ifs
          · have hm_lt : m.1 < n := m.2
            have hj_lt : j.1 < n := j.2
            have hi₀ : i₀.1 = N := rfl
            have hD : D = 2 * n - 2 * N - 1 := rfl
            exact Polynomial.coeff_monomial_of_ne _ (by omega)
          · exact Polynomial.coeff_zero D
        rw [hstoch, mul_zero]
    · intro hj_not
      exact False.elim (hj_not (Finset.mem_univ i₀))
  · intro i _ hi
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
    by_cases hiN : i.1 < N
    · rw [allanGamma_eq_zero_of_le (m := i.1 + 1) (by omega) (by omega) τ,
        zero_mul, zero_div, zero_mul]
    · by_cases hjN : j.1 < N
      · rw [allanGamma_eq_zero_of_le (m := j.1 + 1) (by omega) (by omega) τ,
          mul_zero, zero_div, zero_mul]
      · have hNi : N < i.1 := lt_of_le_of_ne (Nat.le_of_not_lt hiN) fun h ↦
          hi (Fin.ext h.symm)
        have hNj : N ≤ j.1 := Nat.le_of_not_lt hjN
        rw [Polynomial.coeff_add,
          coeff_meanPoly_mul_eq_zero c hNi.le hNj (le_refl D), zero_add,
          Polynomial.finsetSum_coeff]
        have hstoch :
            (∑ m : Fin n,
              (if max i.1 j.1 ≤ m.1 then
                Polynomial.monomial ((m.1 - i.1) + (m.1 - j.1) + 1)
                  (allanStateCovCoeff i.1 j.1 m.1 * (q m) ^ 2)
              else 0).coeff D) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          split_ifs
          · have hm_lt : m.1 < n := m.2
            have hi_lt : i.1 < n := i.2
            have hj_lt : j.1 < n := j.2
            dsimp only [D]
            exact Polynomial.coeff_monomial_of_ne _ (by omega)
          · exact Polynomial.coeff_zero D
        rw [hstoch, mul_zero]
  · intro hi_not
    exact False.elim (hi_not (Finset.mem_univ i₀))

/-- When $1 \le N < n$, $0 < \tau$, and $q_{n - 1} \ne 0$, the polynomial
`higherOrderAllanPoly c q N τ` has degree $2n - 2N - 1 \ge 1$. -/
theorem natDegree_higherOrderAllanPoly {n N : ℕ} (c q : Fin n → ℝ) (τ : ℝ)
    (hN : 1 ≤ N) (hNn : N < n) (hτ : 0 < τ) (hq : q ⟨n - 1, by omega⟩ ≠ 0) :
    (higherOrderAllanPoly c q N τ).natDegree = 2 * n - 2 * N - 1 := by
  have htop_pos : 0 < (higherOrderAllanPoly c q N τ).coeff (2 * n - 2 * N - 1) := by
    rw [coeff_higherOrderAllanPoly_top c q τ hNn, allanGamma_succ hN τ]
    have h1 : 0 < (τ ^ (N - 1)) ^ 2 := sq_pos_of_pos (pow_pos hτ _)
    have h2 : 0 < allanNormConst N := allanNormConst_pos hN
    have h3 : 0 < allanStateCovCoeff N N (n - 1) := allanStateCovCoeff_pos _ _ _
    have h4 : 0 < (q ⟨n - 1, by omega⟩) ^ 2 := sq_pos_of_ne_zero hq
    positivity
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero htop_pos.ne')
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦
    coeff_higherOrderAllanPoly_eq_zero_of_lt c q τ hNn hd

/-- When $1 \le N < n$, $0 < \tau$, and $q_{n - 1} \ne 0$, the higher-order Allan variance
diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_higherOrderAllanVar_atTop {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) (hN : 1 ≤ N) (hNn : N < n)
    {τ : ℝ} (hτ : 0 < τ) (hq : q ⟨n - 1, by omega⟩ ≠ 0) :
    Tendsto (higherOrderAllanVar c q W P N τ) atTop atTop := by
  have hnat : (higherOrderAllanPoly c q N τ).natDegree = 2 * n - 2 * N - 1 :=
    natDegree_higherOrderAllanPoly c q τ hN hNn hτ hq
  have hdeg_pos : 0 < (higherOrderAllanPoly c q N τ).degree :=
    (Polynomial.coe_lt_degree (n := 0)).mpr
      (show (0 : ℕ) < (higherOrderAllanPoly c q N τ).natDegree by rw [hnat]; omega)
  have hlc_nonneg : 0 ≤ (higherOrderAllanPoly c q N τ).leadingCoeff := by
    rw [← Polynomial.coeff_natDegree, hnat, coeff_higherOrderAllanPoly_top c q τ hNn,
      allanGamma_succ hN τ]
    have h2 : 0 < allanNormConst N := allanNormConst_pos hN
    have h3 : 0 < allanStateCovCoeff N N (n - 1) := allanStateCovCoeff_pos _ _ _
    positivity
  have hpoly : Tendsto (fun t ↦ (higherOrderAllanPoly c q N τ).eval t) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlc_nonneg
  refine hpoly.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (higherOrderAllanVar_eq_eval_poly c q W hW hN hτ ht).symm

/-- Time-independence criterion for higher-order Allan variance: for $1 \le n$, $1 \le N$,
$\tau > 0$, and $q_{n - 1} \ne 0$, the higher-order Allan variance is independent of $t \ge 0$
if and only if $n \le N$. -/
theorem higherOrderAllanVar_timeIndependent_iff {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {τ : ℝ} (hτ : 0 < τ) (hq : q ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≠ 0) :
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
        higherOrderAllanVar c q W P N τ t₁ = higherOrderAllanVar c q W P N τ t₂) ↔
      n ≤ N := by
  constructor
  · intro hconst
    by_contra hnot
    have hNn : N < n := Nat.lt_of_not_ge hnot
    have htend := tendsto_higherOrderAllanVar_atTop c q W hW hN hNn hτ hq
    obtain ⟨b, hb⟩ :=
      eventually_atTop.mp
        (Filter.tendsto_atTop.mp htend (higherOrderAllanVar c q W P N τ 0 + 1))
    have hle := hb (max b 0) (le_max_left b 0)
    have heq := hconst (max b 0) 0 (le_max_right b 0) le_rfl
    linarith
  · intro hle t₁ t₂ ht₁ ht₂
    rw [higherOrderAllanVar_eq_const_of_le c q W hW hN hle hτ ht₁,
      higherOrderAllanVar_eq_const_of_le c q W hW hN hle hτ ht₂]

/-! ### 4. Examples for $N = n$ and third-order atomic clocks, plus joint non-vacuity -/

/-- When the difference order $N$ matches the clock order ($N = n \ge 1$), the higher-order Allan
variance equals the time-independent noise polynomial in $\tau$. -/
theorem higherOrderAllanVar_eq_sum_of_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (c q : Fin N → ℝ) (W : Fin N → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) (hN : 1 ≤ N) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    higherOrderAllanVar c q W P N τ t =
      ∑ m : Fin N, allanCoeff N m.1 / allanNormConst N * (q m) ^ 2 * τ ^ (2 * (m.1 : ℤ) - 1) :=
  higherOrderAllanVar_eq_const_of_le c q W hW hN le_rfl hτ ht

/-- Closed-form Allan variance ($N = 2$) of a third-order ($n = 3$) atomic clock model,
exhibiting explicit linear growth in evaluation time $t$. -/
theorem higherOrderAllanVar_orderThree_two {Ω : Type*} [MeasurableSpace Ω]
    (c q : Fin 3 → ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    higherOrderAllanVar c q W P 2 τ t =
      1 / 2 * ((c 2) ^ 2 + (q 2) ^ 2 * t) * τ ^ 2 +
        (q 0) ^ 2 * τ⁻¹ + 1 / 3 * (q 1) ^ 2 * τ + 23 / 60 * (q 2) ^ 2 * τ ^ 3 := by
  rw [higherOrderAllanVar_eq c q W hW (by omega) hτ ht]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    allanGamma_two_one, allanGamma_two_two, allanGamma_two_three, allanNormConst_two,
    allanCoeff_zero, allanCoeff_two_one, allanCoeff_two_two, zero_mul, mul_zero, zero_div,
    add_zero, zero_add]
  rw [integral_clockState_mul_eq_sum hW c q ht 2 2]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ¬ ((2 : Fin 3) ≤ 0) from by decide, show ¬ ((2 : Fin 3) ≤ 1) from by decide,
    show (2 : Fin 3) ≤ 2 from le_rfl, show ¬ (max 2 2 ≤ 0) from by omega,
    show ¬ (max 2 2 ≤ 1) from by omega, show max 2 2 ≤ 2 from by omega,
    ↓reduceIte, zero_add, add_zero, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul, pow_one, show allanStateCovCoeff 2 2 2 = 1 by
      norm_num [allanStateCovCoeff_def]]
  have hz_neg : τ ^ ((0 : ℤ) - 1) = τ⁻¹ := by
    rw [zero_sub, zpow_neg_one]
  have hz_one : τ ^ (2 * (1 : ℤ) - 1) = τ := by
    rw [show (2 * (1 : ℤ) - 1 : ℤ) = 1 by ring, zpow_one]
  have hz_three : τ ^ (2 * (2 : ℤ) - 1) = τ ^ 3 := by
    rw [show (2 * (2 : ℤ) - 1 : ℤ) = (3 : ℕ) by ring, zpow_natCast]
  rw [hz_neg, hz_one, hz_three]
  ring

/-- Closed-form Hadamard variance ($N = 3$) of a third-order ($n = 3$) atomic clock model,
independent of evaluation time $t$. -/
theorem higherOrderAllanVar_orderThree_three {Ω : Type*} [MeasurableSpace Ω]
    (c q : Fin 3 → ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    higherOrderAllanVar c q W P 3 τ t =
      (q 0) ^ 2 * τ⁻¹ + 1 / 6 * (q 1) ^ 2 * τ + 11 / 120 * (q 2) ^ 2 * τ ^ 3 := by
  rw [higherOrderAllanVar_eq_sum_of_eq c q W hW (by omega) hτ ht]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    allanCoeff_zero, allanNormConst_three, allanCoeff_three_one, allanCoeff_three_two]
  have hz_neg : τ ^ (2 * (0 : ℤ) - 1) = τ⁻¹ := by
    rw [show (2 * (0 : ℤ) - 1 : ℤ) = -1 by ring, zpow_neg_one]
  have hz_one : τ ^ (2 * (1 : ℤ) - 1) = τ := by
    rw [show (2 * (1 : ℤ) - 1 : ℤ) = 1 by ring, zpow_one]
  have hz_three : τ ^ (2 * (2 : ℤ) - 1) = τ ^ 3 := by
    rw [show (2 * (2 : ℤ) - 1 : ℤ) = (3 : ℕ) by ring, zpow_natCast]
  rw [hz_neg, hz_one, hz_three]
  ring

/-- Joint non-vacuity witness on a canonical 3-dimensional glued Wiener space: for
$c = (1, 2, 3)$, $q = (1, 1, 1)$, and $\tau = 1$, the second-order Allan variance strictly
increases with $t$ ($\sigma_2^2(1; 0) = 373/60 \ne 433/60 = \sigma_2^2(1; 2)$) while the
third-order Hadamard variance is constant ($\sigma_3^2(1; t) = 151/120$) for all $t \ge 0$. -/
theorem exists_nontrivial_higherOrderAllanVar :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Fin 3 → ℝ≥0 → Ω → ℝ)
      (c q : Fin 3 → ℝ),
      IsIndepBrownian W P ∧
        q ⟨2, by omega⟩ ≠ 0 ∧
        higherOrderAllanVar c q W P 2 1 0 = 373 / 60 ∧
        higherOrderAllanVar c q W P 2 1 2 = 433 / 60 ∧
        higherOrderAllanVar c q W P 2 1 0 ≠ higherOrderAllanVar c q W P 2 1 2 ∧
        ∀ t : ℝ, 0 ≤ t → higherOrderAllanVar c q W P 3 1 t = 151 / 120 := by
  let c : Fin 3 → ℝ := ![1, 2, 3]
  let q : Fin 3 → ℝ := ![1, 1, 1]
  have hW : IsIndepBrownian (piGluedWienerProcess (Fin 3)) (piGluedWienerMeasure (Fin 3)) :=
    isIndepBrownian_piGluedWienerProcess (Fin 3)
  refine ⟨Fin 3 → ℕ → C(unitInterval, ℝ), inferInstance, piGluedWienerMeasure (Fin 3),
    piGluedWienerProcess (Fin 3), c, q, hW, ?_, ?_, ?_, ?_, ?_⟩
  · simp [q]
  · rw [higherOrderAllanVar_orderThree_two c q _ hW zero_lt_one le_rfl]
    simp only [c, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  · rw [higherOrderAllanVar_orderThree_two c q _ hW zero_lt_one (by norm_num)]
    simp only [c, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  · rw [higherOrderAllanVar_orderThree_two c q _ hW zero_lt_one le_rfl,
      higherOrderAllanVar_orderThree_two c q _ hW zero_lt_one (by norm_num)]
    simp only [c, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  · intro t ht
    rw [higherOrderAllanVar_orderThree_three c q _ hW zero_lt_one ht]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-! ### 5. Proof-step asymptotic remainder repair and counterexample (`manuscript4.0.tex:1191`) -/

/-- Sharp asymptotic remainder for the proof of Theorem 3 (`manuscript4.0.tex:1191`): when
$1 \le N < n$ and $\tau > 0$, subtracting the leading $t^{2n - 2N - 1}$ term from
`higherOrderAllanVar` yields $O(t^{2n - 2N - 2})$. -/
theorem higherOrderAllanVar_sub_leading_isBigO {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) (hN : 1 ≤ N) (hNn : N < n) {τ : ℝ} (hτ : 0 < τ) :
    (fun t ↦ higherOrderAllanVar c q W P N τ t -
        (allanGamma N τ (N + 1)) ^ 2 / allanNormConst N *
          allanStateCovCoeff N N (n - 1) * (q ⟨n - 1, by omega⟩) ^ 2 *
          t ^ (2 * n - 2 * N - 1)) =O[atTop]
      fun t ↦ t ^ (2 * n - 2 * N - 2) := by
  let D : ℕ := 2 * n - 2 * N - 1
  let M : ℕ := 2 * n - 2 * N - 2
  let Ppoly := higherOrderAllanPoly c q N τ
  let cTop : ℝ := (allanGamma N τ (N + 1)) ^ 2 / allanNormConst N *
    allanStateCovCoeff N N (n - 1) * (q ⟨n - 1, by omega⟩) ^ 2
  let R : Polynomial ℝ := Ppoly - Polynomial.C cTop * Polynomial.X ^ D
  have hR_deg : R.natDegree ≤ M := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    dsimp only [R]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    rcases eq_or_ne k D with rfl | hkD
    · simp only [↓reduceIte, Ppoly, D, coeff_higherOrderAllanPoly_top c q τ hNn, cTop, sub_self]
    · have hkD_gt : D < k := by dsimp only [D, M] at hk hkD ⊢; omega
      simp only [hkD, ↓reduceIte, Ppoly, coeff_higherOrderAllanPoly_eq_zero_of_lt c q τ hNn hkD_gt,
        sub_zero]
  have hR_O : (fun t : ℝ ↦ R.eval t) =O[atTop] fun t ↦ t ^ M := by
    have hev : ∀ t : ℝ, R.eval t = ∑ k ∈ Finset.range (M + 1), R.coeff k * t ^ k := fun t ↦
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR_deg) t
    have hsum_fn : (fun t : ℝ ↦ R.eval t) =
        ∑ k ∈ Finset.range (M + 1), fun t : ℝ ↦ R.coeff k * t ^ k := by
      ext t
      rw [hev t, Finset.sum_apply]
    rw [hsum_fn]
    refine Asymptotics.IsBigO.sum fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Asymptotics.isBigO_iff.mpr ⟨|R.coeff k|, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hkM) (abs_nonneg _)
  refine hR_O.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [higherOrderAllanVar_eq_eval_poly c q W hW hN hτ ht]
  simp only [R, Ppoly, cTop, D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Consequently, under the assumptions of `higherOrderAllanVar_sub_leading_isBigO`, the
subleading remainder is $o(t^{2n - 2N - 1})$. -/
theorem higherOrderAllanVar_sub_leading_isLittleO {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) {P : Measure Ω}
    (hW : IsIndepBrownian W P) (hN : 1 ≤ N) (hNn : N < n) {τ : ℝ} (hτ : 0 < τ) :
    (fun t ↦ higherOrderAllanVar c q W P N τ t -
        (allanGamma N τ (N + 1)) ^ 2 / allanNormConst N *
          allanStateCovCoeff N N (n - 1) * (q ⟨n - 1, by omega⟩) ^ 2 *
          t ^ (2 * n - 2 * N - 1)) =o[atTop]
      fun t ↦ t ^ (2 * n - 2 * N - 1) :=
  (higherOrderAllanVar_sub_leading_isBigO c q W hW hN hNn hτ).trans_isLittleO
    (Asymptotics.isLittleO_pow_pow_atTop_of_lt (by omega : 2 * n - 2 * N - 2 < 2 * n - 2 * N - 1))

/-- Counterexample to the proof-step asymptotic claim $o(t^{2n - 2N - 2})$ at
`manuscript4.0.tex:1191` under all standing assumptions ($q_i \ne 0$ for all $i$, $\tau > 0$,
$1 \le N < n$): on the canonical $3$-dimensional glued Wiener space at $n = 3$, $N = 2$,
$\tau = 1$, $c = (1, 2, 3)$, $q = (1, 1, 1)$, subtracting the leading linear term leaves the
nonzero constant $373 / 60 \ne o(1)$. -/
theorem not_higherOrderAllanVar_sub_leading_isLittleO :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Fin 3 → ℝ≥0 → Ω → ℝ)
      (c q : Fin 3 → ℝ) (τ : ℝ),
      IsIndepBrownian W P ∧
        0 < τ ∧
        (∀ i : Fin 3, q i ≠ 0) ∧
        ¬ ((fun t ↦ higherOrderAllanVar c q W P 2 τ t -
              (allanGamma 2 τ (2 + 1)) ^ 2 / allanNormConst 2 *
                allanStateCovCoeff 2 2 (3 - 1) * (q ⟨3 - 1, by omega⟩) ^ 2 *
                t ^ (2 * 3 - 2 * 2 - 1)) =o[atTop]
            fun t ↦ t ^ (2 * 3 - 2 * 2 - 2)) := by
  let c : Fin 3 → ℝ := ![1, 2, 3]
  let q : Fin 3 → ℝ := ![1, 1, 1]
  have hW : IsIndepBrownian (piGluedWienerProcess (Fin 3)) (piGluedWienerMeasure (Fin 3)) :=
    isIndepBrownian_piGluedWienerProcess (Fin 3)
  refine ⟨Fin 3 → ℕ → C(unitInterval, ℝ), inferInstance, piGluedWienerMeasure (Fin 3),
    piGluedWienerProcess (Fin 3), c, q, 1, hW, zero_lt_one, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [q]
  · intro ho
    have hcoeff :
        (allanGamma 2 (1 : ℝ) (2 + 1)) ^ 2 / allanNormConst 2 *
          allanStateCovCoeff 2 2 (3 - 1) * (q ⟨3 - 1, by omega⟩) ^ 2 = 1 / 2 := by
      have hsc : allanStateCovCoeff 2 2 2 = 1 := by norm_num [allanStateCovCoeff_def]
      have hidx : (⟨3 - 1, by omega⟩ : Fin 3) = (2 : Fin 3) := rfl
      rw [hidx]
      simp only [Nat.reduceAdd, allanGamma_two_three, allanNormConst_two, Nat.reduceSub, hsc, q,
        Matrix.cons_val_two]
      norm_num
    have heq :
        (fun t ↦ higherOrderAllanVar c q (piGluedWienerProcess (Fin 3))
            (piGluedWienerMeasure (Fin 3)) 2 1 t -
            (allanGamma 2 (1 : ℝ) (2 + 1)) ^ 2 / allanNormConst 2 *
              allanStateCovCoeff 2 2 (3 - 1) * (q ⟨3 - 1, by omega⟩) ^ 2 *
              t ^ (2 * 3 - 2 * 2 - 1)) =ᶠ[atTop]
          fun _ ↦ (373 / 60 : ℝ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [higherOrderAllanVar_orderThree_two c q _ hW zero_lt_one ht, hcoeff]
      simp only [c, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
      ring
    have hconst : (fun _ : ℝ ↦ (373 / 60 : ℝ)) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
      ho.congr' heq (EventuallyEq.of_eq (by ext t; simp))
    rcases Asymptotics.isLittleO_const_left.mp hconst with h0 | htend
    · norm_num at h0
    · simp only [Function.comp_def, norm_one] at htend
      exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds htend

end Papers.arxiv_2302_05556

end
