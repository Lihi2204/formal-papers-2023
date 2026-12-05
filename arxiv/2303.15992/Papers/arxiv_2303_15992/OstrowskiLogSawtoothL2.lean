module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.OstrowskiComboDensity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Log-Weighted Sawtooth Prefix Bad Events via Abel Summation and Kesten `L²` Bounds

This module proves `exists_badLogSawtoothSet_bounds`: for any rational shift `q : ℚ`, there exists
a `digitSigmaAlgebra (K - 1)`-measurable exceptional event `Bad B K` of Gauss measure `O(1 / B)`
outside which the `Real.log (convDen α ℓ)`-weighted Ostrowski sawtooth sum
`∑_{ℓ < K-1} log q_ℓ · S_{b_ℓ(N') q_ℓ}(shiftedSawtooth q, α, P(ℓ+1) α)` is bounded by
`O(K * (log q_{K-1} + K))` on `(1 - ε) * q_{K-1}` remainders `N' < q_{K-1}` uniformly for all
`b ≤ a_K`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Log-weighted Ostrowski-remainder `L²` ingredient replacing the WLOG super-`K log K` reduction at
    line 1298 in Theorem 3(i) (`\label{logthm}`) and Remark 1.3(1).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15992

open Dynamics Filter Function GenContFract MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section LogWeightedBadSets

/-- Uniform second-moment bound `∫ (log (sawtoothTruncDigit M x k + 2))^2 dP ≤ 260` for `1 ≤ k`. -/
private lemma integral_log_sawtoothTruncDigit_sq_P_le {M k : ℕ} (hk : 1 ≤ k) :
    ∫ x, (Real.log (sawtoothTruncDigit M x k + 2)) ^ 2
      ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) ≤ 260 := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico
  let L_sq : ℝ → ℝ := fun x ↦ (Real.log (sawtoothTruncDigit M x k + 2)) ^ 2
  have hL_meas : Measurable L_sq :=
    (((measurable_sawtoothTruncDigit_digit M (m := k) hk le_rfl).mono
      (digitSigmaAlgebra_le k) le_rfl).add_const 2).log.pow_const 2
  have hL_int : Integrable L_sq P :=
    Integrable.of_bound hL_meas.aestronglyMeasurable ((Real.log ((M : ℝ) + 2)) ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnn : 0 ≤ Real.log (sawtoothTruncDigit M x k + 2) :=
          Real.log_nonneg (by linarith [sawtoothTruncDigit_nonneg M x k])
        have hle : Real.log (sawtoothTruncDigit M x k + 2) ≤ Real.log ((M : ℝ) + 2) :=
          Real.log_le_log (by linarith [sawtoothTruncDigit_nonneg M x k])
            (by linarith [sawtoothTruncDigit_le M x k])
        exact pow_le_pow_left₀ hnn hle 2)
  have hpt : ∀ x : ℝ, L_sq x ≤ 1 + ∑ d ∈ Finset.Icc 1 M,
      ({y : ℝ | cfDigit y k = d}).indicator (fun _ ↦ (Real.log ((d : ℝ) + 2)) ^ 2) x := fun x ↦ by
    dsimp only [L_sq]; rw [sawtoothTruncDigit_def]
    split_ifs with h
    · rw [Finset.sum_eq_single (cfDigit x k)]
      · have hm : x ∈ {y : ℝ | cfDigit y k = cfDigit x k} := rfl
        rw [indicator_of_mem hm]; linarith
      · intro d _ hne
        have hnm : x ∉ {y : ℝ | cfDigit y k = d} := fun hd : cfDigit x k = d ↦ hne hd.symm
        exact indicator_of_notMem hnm _
      · intro hnot; exact absurd (Finset.mem_Icc.mpr h) hnot
    · have h0 : ∑ d ∈ Finset.Icc 1 M,
          ({y : ℝ | cfDigit y k = d}).indicator (fun _ ↦ (Real.log ((d : ℝ) + 2)) ^ 2) x = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by
          have hnm : x ∉ {y : ℝ | cfDigit y k = d} :=
            fun hm : cfDigit x k = d ↦ h (hm ▸ Finset.mem_Icc.mp hd)
          exact indicator_of_notMem hnm _
      rw [h0, zero_add, add_zero]
      have hlog2_le : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
      have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      exact (pow_le_pow_left₀ hlog2_nn hlog2_le 2).trans_eq (one_pow 2)
  have hint_rhs : Integrable (fun x : ℝ ↦ (1 : ℝ) + ∑ d ∈ Finset.Icc 1 M,
      ({y : ℝ | cfDigit y k = d}).indicator (fun _ ↦ (Real.log ((d : ℝ) + 2)) ^ 2) x) P :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum (Finset.Icc 1 M) fun d _ ↦
      (integrable_const _).indicator (measurableSet_cfDigit_eq_nat hk d))
  have hint_le : ∫ x, L_sq x ∂P ≤ 1 + ∑ d ∈ Finset.Icc 1 M,
      P.real {y : ℝ | cfDigit y k = d} * (Real.log ((d : ℝ) + 2)) ^ 2 := by
    refine (integral_mono hL_int hint_rhs hpt).trans_eq ?_
    rw [integral_add (integrable_const _) (integrable_finsetSum (Finset.Icc 1 M) fun d _ ↦
      (integrable_const _).indicator (measurableSet_cfDigit_eq_nat hk d)),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum (Finset.Icc 1 M) fun d _ ↦
        (integrable_const _).indicator (measurableSet_cfDigit_eq_nat hk d)]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_cfDigit_eq_nat hk d), smul_eq_mul]
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      P.real {y : ℝ | cfDigit y k = d} * (Real.log ((d : ℝ) + 2)) ^ 2 ≤
        256 * (1 / Real.sqrt (d : ℝ) - 1 / Real.sqrt ((d : ℝ) + 1)) := fun d hd ↦ by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    set u : ℝ := (d : ℝ) + 2
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hlog_sq : (Real.log u) ^ 2 ≤ 16 * Real.sqrt u := by
      have hs1 : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt hu_pos.le
      have hs2 : Real.log (Real.sqrt (Real.sqrt u)) = Real.log (Real.sqrt u) / 2 :=
        Real.log_sqrt (Real.sqrt_nonneg u)
      have hs_pos : 0 < Real.sqrt (Real.sqrt u) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
      have hs_ub := Real.log_le_sub_one_of_pos hs_pos
      have hlog_ub : Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by linarith
      have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by dsimp only [u]; linarith)
      calc (Real.log u) ^ 2
          ≤ (4 * Real.sqrt (Real.sqrt u)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_ub 2
        _ = 16 * Real.sqrt u := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg u)]; ring
    have hP_d : P.real {y : ℝ | cfDigit y k = d} ≤ 4 / ((d : ℝ) * u) := by
      have hm := measurableSet_cfDigit_eq_nat hk d
      have h1 := (restrict_Ico_gaussMeasure_real_bounds hm).1
      have h2 := gaussMeasure_real_cfDigit_le_two_div_sq hk hd1
      dsimp only [P, u]
      linarith [show 2 * (2 / ((d : ℝ) * ((d : ℝ) + 2))) =
        4 / ((d : ℝ) * ((d : ℝ) + 2)) by ring]
    have hprod_le : P.real {y : ℝ | cfDigit y k = d} * (Real.log u) ^ 2 ≤
        64 / ((d : ℝ) * Real.sqrt u) := by
      have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      calc P.real {y : ℝ | cfDigit y k = d} * (Real.log u) ^ 2
          ≤ (4 / ((d : ℝ) * u)) * (16 * Real.sqrt u) :=
            mul_le_mul hP_d hlog_sq (sq_nonneg _) (by positivity)
        _ = (4 / ((d : ℝ) * (Real.sqrt u) ^ 2)) * (16 * Real.sqrt u) := by
            rw [Real.sq_sqrt hu_pos.le]
        _ = 64 / ((d : ℝ) * Real.sqrt u) := by
            field_simp [hd_pos.ne', hsu_pos.ne']; norm_num
    set s0 : ℝ := Real.sqrt (d : ℝ)
    set s1 : ℝ := Real.sqrt ((d : ℝ) + 1)
    set s2 : ℝ := Real.sqrt u
    have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hd_pos
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by positivity)
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hu_pos
    have hs1_le : s1 ≤ 2 * s0 := by
      have h4 : (d : ℝ) + 1 ≤ 4 * (d : ℝ) := by linarith
      calc s1 ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt h4
        _ = Real.sqrt 4 * s0 := Real.sqrt_mul (by norm_num) (d : ℝ)
        _ = 2 * s0 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsum_s : s1 + s0 ≤ 2 * s2 := by
      have h02 : s0 ≤ s2 := Real.sqrt_le_sqrt (by dsimp only [u]; linarith)
      have h12 : s1 ≤ s2 := Real.sqrt_le_sqrt (by dsimp only [u]; linarith)
      linarith
    have hprod_s : s0 * s1 * (s1 + s0) ≤ 4 * (d : ℝ) * s2 := by
      have hm1 : s0 * s1 ≤ 2 * (d : ℝ) := by
        calc s0 * s1 ≤ s0 * (2 * s0) := mul_le_mul_of_nonneg_left hs1_le hs0_pos.le
          _ = 2 * (s0 * s0) := by ring
          _ = 2 * (d : ℝ) := by dsimp only [s0]; rw [Real.mul_self_sqrt hd_pos.le]
      calc s0 * s1 * (s1 + s0)
          ≤ (2 * (d : ℝ)) * (2 * s2) :=
            mul_le_mul hm1 hsum_s (by positivity) (by positivity)
        _ = 4 * (d : ℝ) * s2 := by ring
    have hdiff_id : (1 / s0 - 1 / s1) * (s0 * s1 * (s1 + s0)) = 1 := by
      have hsq : s1 ^ 2 - s0 ^ 2 = 1 := by
        dsimp only [s0, s1]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]
        ring
      field_simp [hs0_pos.ne', hs1_pos.ne']
      linarith
    have hdiff_nn : 0 ≤ 1 / s0 - 1 / s1 :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hs0_pos (Real.sqrt_le_sqrt (by linarith)))
    have htel : 1 / ((d : ℝ) * s2) ≤ 4 * (1 / s0 - 1 / s1) := by
      rw [div_le_iff₀ (mul_pos hd_pos hs2_pos)]
      have hm := mul_le_mul_of_nonneg_left hprod_s hdiff_nn
      linarith
    calc P.real {y : ℝ | cfDigit y k = d} * (Real.log u) ^ 2
        ≤ 64 * (1 / ((d : ℝ) * s2)) := by rw [mul_one_div]; exact hprod_le
      _ ≤ 64 * (4 * (1 / s0 - 1 / s1)) := mul_le_mul_of_nonneg_left htel (by norm_num)
      _ = 256 * (1 / s0 - 1 / s1) := by ring
  have hbij : ∑ d ∈ Finset.Icc 1 M, 256 * (1 / Real.sqrt (d : ℝ) - 1 / Real.sqrt ((d : ℝ) + 1)) =
      256 * ∑ j ∈ Finset.range M,
        (1 / Real.sqrt (((j + 1 : ℕ) : ℝ)) - 1 / Real.sqrt (((j + 1 + 1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_bij (fun d _ ↦ d - 1)
      (fun d hd ↦ by rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by rw [Finset.mem_Icc] at hd₁ hd₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun d hd ↦ by
        rw [Finset.mem_Icc] at hd
        rw [Nat.sub_add_cancel hd.1]; push_cast; ring_nf)
  have hsum_le : ∑ d ∈ Finset.Icc 1 M,
      P.real {y : ℝ | cfDigit y k = d} * (Real.log ((d : ℝ) + 2)) ^ 2 ≤ 256 := by
    refine (Finset.sum_le_sum (s := Finset.Icc 1 M) hterm).trans ?_
    rw [hbij,
      Finset.sum_range_sub' (fun j : ℕ ↦ 1 / Real.sqrt (((j + 1 : ℕ) : ℝ))) M]
    simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one]
    have hnn : 0 ≤ 1 / Real.sqrt (((M + 1 : ℕ) : ℝ)) := by positivity
    linarith
  linarith

private lemma sum_range_abel_diff (L S : ℕ → ℝ) (r : ℕ) :
    ∑ ℓ ∈ Finset.range (r + 1), L ℓ * (S (ℓ + 1) - S ℓ) =
      L r * S (r + 1) - L 0 * S 0 -
        ∑ ℓ ∈ Finset.range r, (L (ℓ + 1) - L ℓ) * S (ℓ + 1) := by
  induction r with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Prefix-measurable `Bad` event for `log (convDen α ℓ)`-weighted sawtooth sums**: for any
`q : ℚ`, produces `Bad B K ∈ digitSigmaAlgebra (K - 1)` of Gauss measure `≤ C_bad / B` outside
which the `log q_ℓ`-weighted Ostrowski sum of `shiftedSawtooth q` is bounded by
`O(K * (log q_{K-1} + K))` on `(1 - ε) * q_{K-1}` remainders `N' < q_{K-1}` uniformly for all
`b ≤ a_K`. -/
theorem exists_badLogSawtoothSet_bounds (q : ℚ) :
    ∃ C_bad > 0, ∃ Bad : ℕ → ℕ → Set ℝ,
      (∀ B K, MeasurableSet[digitSigmaAlgebra (K - 1)] (Bad B K)) ∧
      (∀ {B : ℕ}, 1 ≤ B → ∀ K : ℕ, gaussMeasure.real (Bad B K) ≤ C_bad / (B : ℝ)) ∧
      (∀ {B K : ℕ}, 1 ≤ B → 1 ≤ K →
        ∀ {α : ℝ}, α ∈ Set.Ico (0 : ℝ) 1 → Irrational α → α ∉ Bad B K →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∃ BadN' : Finset ℕ,
              (BadN'.card : ℝ) ≤ ε * (convDen α (K - 1) : ℝ) ∧
              ∀ N' ∈ Finset.range (convDen α (K - 1)) \ BadN',
                ∀ {b : ℕ}, b ≤ cfPartQuotNat α K →
                  |∑ ℓ ∈ Finset.range (K - 1),
                      Real.log (convDen α ℓ : ℝ) *
                        periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
                          (((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α)
                          (ostrowskiDigit α N' ℓ * convDen α ℓ)| ≤
                    (48 + 2 * ((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) *
                      (Real.log (convDen α (K - 1) : ℝ) + (K : ℝ))) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico
  obtain ⟨C_q, hC_q_pos, hC_q⟩ := exists_integral_sq_sum_sawtoothDriftTrunc_le q
  let C_bad : ℝ := 527 + 4 * C_q
  have hC_bad_pos : 0 < C_bad := by dsimp only [C_bad]; positivity
  let Bad : ℕ → ℕ → Set ℝ := fun B K ↦
    if B = 0 ∨ K ≤ 1 then ∅
    else
      let M : ℕ := B ^ 2 * K
      (⋃ i ∈ Finset.Icc 1 (K - 1), {x : ℝ | M + 1 ≤ cfDigit x i}) ∪
      {x : ℝ | ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤
        ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2} ∪
      {x : ℝ | (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 ≤
        (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc q M ℓ x) ^ 2} ∪
      {x : ℝ | ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤
        ∑ ℓ ∈ Finset.range (K - 2),
          Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2) *
            |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x|}
  have hBad_meas : ∀ B K, MeasurableSet[digitSigmaAlgebra (K - 1)] (Bad B K) := fun B K ↦ by
    dsimp only [Bad]
    split_ifs with hBK
    · exact @MeasurableSet.empty ℝ (digitSigmaAlgebra (K - 1))
    · set M : ℕ := B ^ 2 * K
      have hm1 : MeasurableSet[digitSigmaAlgebra (K - 1)]
          (⋃ i ∈ Finset.Icc 1 (K - 1), {x : ℝ | M + 1 ≤ cfDigit x i}) :=
        @Finset.measurableSet_biUnion _ _ (digitSigmaAlgebra (K - 1)) _ (Finset.Icc 1 (K - 1))
          fun i hi ↦ (MeasurableSet.of_discrete (s := {d : ℕ | M + 1 ≤ d})).preimage
            (measurable_cfDigit_digitSigmaAlgebra (Finset.mem_Icc.mp hi).1
              (Finset.mem_Icc.mp hi).2)
      have hm2 : MeasurableSet[digitSigmaAlgebra (K - 1)]
          {x : ℝ | ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤
            ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2} :=
        measurableSet_Ici.preimage <| Finset.measurable_sum (Finset.Icc 1 (K - 1)) fun i hi ↦
          (measurable_sawtoothTruncDigit_digit M (Finset.mem_Icc.mp hi).1
            (Finset.mem_Icc.mp hi).2).pow_const 2
      have hm3 : MeasurableSet[digitSigmaAlgebra (K - 1)]
          {x : ℝ | (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 ≤
            (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc q M ℓ x) ^ 2} :=
        measurableSet_Ici.preimage <|
          (Finset.measurable_sum (Finset.range (K - 1)) fun ℓ hℓ ↦
            measurable_sawtoothDriftTrunc_digit q M
              (Nat.succ_le_of_lt (Finset.mem_range.mp hℓ))).pow_const 2
      have hm4 : MeasurableSet[digitSigmaAlgebra (K - 1)]
          {x : ℝ | ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤
            ∑ ℓ ∈ Finset.range (K - 2),
              Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2) *
                |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x|} :=
        measurableSet_Ici.preimage <| Finset.measurable_sum (Finset.range (K - 2)) fun ℓ hℓ ↦ by
          have hℓ_lt := Finset.mem_range.mp hℓ
          have hlog_m : Measurable[digitSigmaAlgebra (K - 1)]
              (fun x : ℝ ↦ Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2)) :=
            ((measurable_sawtoothTruncDigit_digit M (by omega) (by omega)).add_const 2).log
          have hsum_m : Measurable[digitSigmaAlgebra (K - 1)]
              (fun x : ℝ ↦ |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x|) :=
            continuous_abs.measurable.comp
              (Finset.measurable_sum (Finset.range (ℓ + 1)) fun j hj ↦
                measurable_sawtoothDriftTrunc_digit q M (m := K - 1)
                  (by have := Finset.mem_range.mp hj; omega))
          exact hlog_m.mul hsum_m
      exact @MeasurableSet.union _ (digitSigmaAlgebra (K - 1)) _ _
        (@MeasurableSet.union _ (digitSigmaAlgebra (K - 1)) _ _
          (@MeasurableSet.union _ (digitSigmaAlgebra (K - 1)) _ _ hm1 hm2) hm3) hm4
  have hBad_prob : ∀ {B : ℕ}, 1 ≤ B → ∀ K : ℕ, gaussMeasure.real (Bad B K) ≤ C_bad / (B : ℝ) := by
    intro B hB K
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
    dsimp only [Bad]
    split_ifs with hBK
    · simp only [measureReal_empty]; positivity
    · push Not at hBK
      obtain ⟨_, hK_gt1⟩ := hBK
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      set M : ℕ := B ^ 2 * K
      have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos hB) (by omega)
      let S₁ := ⋃ i ∈ Finset.Icc 1 (K - 1), {x : ℝ | M + 1 ≤ cfDigit x i}
      let S₂ := {x : ℝ | ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤
        ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2}
      let S₃ := {x : ℝ | (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 ≤
        (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc q M ℓ x) ^ 2}
      let S₄ := {x : ℝ | ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤
        ∑ ℓ ∈ Finset.range (K - 2),
          Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2) *
            |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x|}
      have hp1 : gaussMeasure.real S₁ ≤ 4 / (B : ℝ) := by
        refine (measureReal_biUnion_finset_le (Finset.Icc 1 (K - 1)) _).trans ?_
        refine (Finset.sum_le_sum (s := Finset.Icc 1 (K - 1))
          (g := fun (_ : ℕ) ↦ 4 / (M : ℝ)) fun i hi ↦ ?_).trans ?_
        · exact (gaussMeasure_real_cfDigit_ge_le (Finset.mem_Icc.mp hi).1 (by omega)).trans
            (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hM_pos)
              (by exact_mod_cast Nat.le_succ M))
        · rw [Finset.sum_const, Nat.card_Icc, show K - 1 + 1 - 1 = K - 1 by omega, nsmul_eq_mul]
          have hMR : (M : ℝ) = (B : ℝ) ^ 2 * (K : ℝ) := by dsimp only [M]; push_cast; ring
          rw [hMR]
          have hkm1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
          calc ((K - 1 : ℕ) : ℝ) * (4 / ((B : ℝ) ^ 2 * (K : ℝ)))
              ≤ (K : ℝ) * (4 / ((B : ℝ) ^ 2 * (K : ℝ))) :=
                mul_le_mul_of_nonneg_right hkm1 (by positivity)
            _ = 4 / (B : ℝ) ^ 2 := by field_simp [hB_pos.ne', hK_pos.ne']
            _ ≤ 4 / (B : ℝ) := div_le_div_of_nonneg_left (by norm_num) hB_pos (by nlinarith)
      have hp2 : gaussMeasure.real S₂ ≤ 2 / (B : ℝ) := by
        have hm_fn : Measurable (fun x : ℝ ↦
            ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2) :=
          Finset.measurable_sum _ fun i hi ↦
            ((measurable_sawtoothTruncDigit_digit M (m := i) (Finset.mem_Icc.mp hi).1
              le_rfl).mono (digitSigmaAlgebra_le i) le_rfl).pow_const 2
        have hint_fn : Integrable (fun x : ℝ ↦
            ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2) gaussMeasure :=
          integrable_finsetSum _ fun i hi ↦
            integrable_sawtoothTruncDigit_sq gaussMeasure M (Finset.mem_Icc.mp hi).1
        have hmk := measureReal_markov_nonneg (μ := gaussMeasure) hm_fn hint_fn
          (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (show 0 < ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 by positivity)
        have hint_le : ∫ x, (∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2)
            ∂gaussMeasure ≤ 2 * (B : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
          rw [integral_finsetSum _ fun i hi ↦
            integrable_sawtoothTruncDigit_sq gaussMeasure M (Finset.mem_Icc.mp hi).1]
          refine (Finset.sum_le_sum (s := Finset.Icc 1 (K - 1))
            (g := fun (_ : ℕ) ↦ 2 * (M : ℝ)) fun i hi ↦
              integral_sawtoothTruncDigit_sq_gaussMeasure_le (Finset.mem_Icc.mp hi).1).trans ?_
          rw [Finset.sum_const, Nat.card_Icc, show K - 1 + 1 - 1 = K - 1 by omega, nsmul_eq_mul]
          have hMR : (M : ℝ) = (B : ℝ) ^ 2 * (K : ℝ) := by dsimp only [M]; push_cast; ring
          have hkm1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
          rw [hMR]; nlinarith
        have hB3 : ((B ^ 3 : ℕ) : ℝ) = (B : ℝ) ^ 3 := by push_cast; rfl
        refine hmk.trans ?_
        rw [hB3]
        calc (∫ x, (∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2) ∂gaussMeasure) /
              ((B : ℝ) ^ 3 * (K : ℝ) ^ 2)
            ≤ (2 * (B : ℝ) ^ 2 * (K : ℝ) ^ 2) / ((B : ℝ) ^ 3 * (K : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hint_le (by positivity)
          _ = 2 / (B : ℝ) := by field_simp [hB_pos.ne', hK_pos.ne']
      have hp3 : gaussMeasure.real S₃ ≤ (2 * C_q) / (B : ℝ) := by
        have hm_fn : Measurable (fun x : ℝ ↦
            (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc q M ℓ x) ^ 2) :=
          (Finset.measurable_sum _ fun ℓ _ ↦
            (measurable_sawtoothDriftTrunc_digit q M (m := ℓ + 1) le_rfl).mono
              (digitSigmaAlgebra_le (ℓ + 1)) le_rfl).pow_const 2
        have hS3_meas : MeasurableSet S₃ := measurableSet_Ici.preimage hm_fn
        have hint_fn : Integrable (fun x : ℝ ↦
            (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc q M ℓ x) ^ 2) P :=
          Integrable.of_bound hm_fn.aestronglyMeasurable (((K - 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) ^ 2)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
              have hsum_le : |∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc q M ℓ x| ≤
                  ((K - 1 : ℕ) : ℝ) * (M : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum (s := Finset.range (K - 1))
                    (g := fun (_ : ℕ) ↦ (M : ℝ)) fun ℓ _ ↦
                      (abs_sawtoothDriftTrunc_le q M ℓ x).trans
                        (sawtoothTruncDigit_le M x _)).trans_eq
                    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
              exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsum_le 2))
        have hmk := measureReal_markov_nonneg (μ := P) hm_fn hint_fn (fun _ ↦ sq_nonneg _)
          (show 0 < (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 by positivity)
        have hsec := hC_q hM_pos (K - 1)
        rw [show K - 1 + 1 = K by omega] at hsec
        have hMR : (M : ℝ) = (B : ℝ) ^ 2 * (K : ℝ) := by dsimp only [M]; push_cast; ring
        have hB2 : ((B ^ 2 : ℕ) : ℝ) = (B : ℝ) ^ 2 := by push_cast; rfl
        have hP_le : P.real S₃ ≤ C_q / (B : ℝ) := by
          calc P.real S₃
              ≤ (C_q * (K : ℝ) * (M : ℝ)) / (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 :=
                hmk.trans (div_le_div_of_nonneg_right hsec (by positivity))
            _ = C_q / (B : ℝ) ^ 2 := by rw [hMR, hB2]; field_simp [hB_pos.ne', hK_pos.ne']
            _ ≤ C_q / (B : ℝ) := div_le_div_of_nonneg_left hC_q_pos.le hB_pos (by nlinarith)
        calc gaussMeasure.real S₃
            ≤ 2 * P.real S₃ := (restrict_Ico_gaussMeasure_real_bounds hS3_meas).2
          _ ≤ 2 * (C_q / (B : ℝ)) := mul_le_mul_of_nonneg_left hP_le zero_le_two
          _ = (2 * C_q) / (B : ℝ) := by ring
      have hp4 : gaussMeasure.real S₄ ≤ (520 + 2 * C_q) / (B : ℝ) := by
        let F_term : ℕ → ℝ → ℝ := fun ℓ x ↦
          Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2) *
            |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x|
        have hF_meas : ∀ ℓ, Measurable (F_term ℓ) := fun ℓ ↦ by
          have hm1 : Measurable (fun x : ℝ ↦ Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2)) :=
            (((measurable_sawtoothTruncDigit_digit M (m := ℓ + 1) (Nat.succ_pos ℓ) le_rfl).mono
              (digitSigmaAlgebra_le (ℓ + 1)) le_rfl).add_const 2).log
          have hm2 : Measurable
              (fun x : ℝ ↦ |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x|) :=
            continuous_abs.measurable.comp
              (Finset.measurable_sum _ fun j _ ↦
                (measurable_sawtoothDriftTrunc_digit q M (m := j + 1) le_rfl).mono
                  (digitSigmaAlgebra_le (j + 1)) le_rfl)
          exact hm1.mul hm2
        have hF_int : ∀ ℓ, Integrable (F_term ℓ) P := fun ℓ ↦
          Integrable.of_bound (hF_meas ℓ).aestronglyMeasurable
            (Real.log ((M : ℝ) + 2) * (((ℓ + 1 : ℕ) : ℝ) * (M : ℝ)))
            (Eventually.of_forall fun x ↦ by
              dsimp only [F_term]
              have hlog_nn : 0 ≤ Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2) :=
                Real.log_nonneg (by linarith [sawtoothTruncDigit_nonneg M x (ℓ + 1)])
              have hlog_le : Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2) ≤
                  Real.log ((M : ℝ) + 2) :=
                Real.log_le_log (by linarith [sawtoothTruncDigit_nonneg M x (ℓ + 1)])
                  (by linarith [sawtoothTruncDigit_le M x (ℓ + 1)])
              have hsum_le : |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x| ≤
                  ((ℓ + 1 : ℕ) : ℝ) * (M : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum (s := Finset.range (ℓ + 1))
                    (g := fun (_ : ℕ) ↦ (M : ℝ)) fun j _ ↦
                      (abs_sawtoothDriftTrunc_le q M j x).trans
                        (sawtoothTruncDigit_le M x _)).trans_eq
                    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog_nn (abs_nonneg _))]
              exact mul_le_mul hlog_le hsum_le (abs_nonneg _)
                (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])))
        have hF_int_le : ∀ ℓ < K - 2,
            ∫ x, F_term ℓ x ∂P ≤ (260 + C_q) * (B : ℝ) * (K : ℝ) := fun ℓ _ ↦ by
          have hBK_pos : 0 < (B : ℝ) * (K : ℝ) := mul_pos hB_pos hK_pos
          let G_rhs : ℝ → ℝ := fun x ↦
            (B : ℝ) * (K : ℝ) * (Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2)) ^ 2 +
              (∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x) ^ 2 / ((B : ℝ) * (K : ℝ))
          have hpt_amgm : ∀ x : ℝ, F_term ℓ x ≤ G_rhs x := fun x ↦ by
            dsimp only [F_term, G_rhs]
            set u := Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2)
            set v := |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x|
            have hv_sq : v ^ 2 = (∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x) ^ 2 :=
              sq_abs _
            rw [← hv_sq]
            have hsq := sq_nonneg ((B : ℝ) * (K : ℝ) * u - v)
            have hmul : (B : ℝ) * (K : ℝ) * (u * v) ≤
                (B : ℝ) * (K : ℝ) *
                  ((B : ℝ) * (K : ℝ) * u ^ 2 + v ^ 2 / ((B : ℝ) * (K : ℝ))) := by
              have hexp : (B : ℝ) * (K : ℝ) *
                    ((B : ℝ) * (K : ℝ) * u ^ 2 + v ^ 2 / ((B : ℝ) * (K : ℝ))) =
                  ((B : ℝ) * (K : ℝ) * u) ^ 2 + v ^ 2 := by
                field_simp [hB_pos.ne', hK_pos.ne']
              rw [hexp]; nlinarith
            exact le_of_mul_le_mul_left hmul hBK_pos
          have hint_log_sq : Integrable
              (fun x : ℝ ↦ (Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2)) ^ 2) P :=
            Integrable.of_bound
              ((((measurable_sawtoothTruncDigit_digit M (m := ℓ + 1) (Nat.succ_pos ℓ) le_rfl).mono
                (digitSigmaAlgebra_le (ℓ + 1)) le_rfl).add_const 2).log.pow_const 2
                |>.aestronglyMeasurable)
              ((Real.log ((M : ℝ) + 2)) ^ 2)
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have h0 := sawtoothTruncDigit_nonneg M x (ℓ + 1)
                have hM := sawtoothTruncDigit_le M x (ℓ + 1)
                have hnn : 0 ≤ Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2) :=
                  Real.log_nonneg (by linarith)
                exact pow_le_pow_left₀ hnn
                  (Real.log_le_log (by linarith) (by linarith)) 2)
          have hint_drift_sq : Integrable
              (fun x : ℝ ↦ (∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x) ^ 2) P :=
            Integrable.of_bound
              (((Finset.measurable_sum _ fun j _ ↦
                (measurable_sawtoothDriftTrunc_digit q M (m := j + 1) le_rfl).mono
                  (digitSigmaAlgebra_le (j + 1)) le_rfl).pow_const 2).aestronglyMeasurable)
              ((((ℓ + 1 : ℕ) : ℝ) * (M : ℝ)) ^ 2)
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have hs : |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x| ≤
                    ((ℓ + 1 : ℕ) : ℝ) * (M : ℝ) :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    ((Finset.sum_le_sum (s := Finset.range (ℓ + 1))
                      (g := fun (_ : ℕ) ↦ (M : ℝ)) fun j _ ↦
                        (abs_sawtoothDriftTrunc_le q M j x).trans
                          (sawtoothTruncDigit_le M x _)).trans_eq
                      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
                exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hs 2))
          have hG_int : Integrable G_rhs P :=
            (hint_log_sq.const_mul ((B : ℝ) * (K : ℝ))).add
              (hint_drift_sq.div_const ((B : ℝ) * (K : ℝ)))
          refine (integral_mono (hF_int ℓ) hG_int hpt_amgm).trans ?_
          dsimp only [G_rhs]
          rw [integral_add (hint_log_sq.const_mul _) (hint_drift_sq.div_const _),
            integral_const_mul, integral_div]
          have h1 := integral_log_sawtoothTruncDigit_sq_P_le (M := M) (Nat.succ_pos ℓ)
          have h2 := hC_q hM_pos (ℓ + 1)
          have hℓ2_le : ((ℓ + 1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
          have hMR : (M : ℝ) = (B : ℝ) ^ 2 * (K : ℝ) := by dsimp only [M]; push_cast; ring
          have hd_ub : (∫ x, (∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j x) ^ 2 ∂P) /
              ((B : ℝ) * (K : ℝ)) ≤ C_q * (B : ℝ) * (K : ℝ) := by
            rw [div_le_iff₀ hBK_pos]
            have h2' : C_q * ((ℓ + 1 + 1 : ℕ) : ℝ) * (M : ℝ) ≤
                C_q * (K : ℝ) * ((B : ℝ) ^ 2 * (K : ℝ)) := by
              rw [← hMR]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hℓ2_le hC_q_pos.le) (Nat.cast_nonneg M)
            linarith [h2.trans h2', show C_q * (K : ℝ) * ((B : ℝ) ^ 2 * (K : ℝ)) =
              C_q * (B : ℝ) * (K : ℝ) * ((B : ℝ) * (K : ℝ)) by ring]
          have hl_ub : (B : ℝ) * (K : ℝ) *
              ∫ x, (Real.log (sawtoothTruncDigit M x (ℓ + 1) + 2)) ^ 2 ∂P ≤
              260 * (B : ℝ) * (K : ℝ) := by
            nlinarith
          linarith
        have hm_sum : Measurable (fun x : ℝ ↦ ∑ ℓ ∈ Finset.range (K - 2), F_term ℓ x) :=
          Finset.measurable_sum _ fun ℓ _ ↦ hF_meas ℓ
        have hS4_meas : MeasurableSet S₄ := measurableSet_Ici.preimage hm_sum
        have hint_sum : Integrable (fun x : ℝ ↦ ∑ ℓ ∈ Finset.range (K - 2), F_term ℓ x) P :=
          integrable_finsetSum _ fun ℓ _ ↦ hF_int ℓ
        have hnn_sum : ∀ x, 0 ≤ ∑ ℓ ∈ Finset.range (K - 2), F_term ℓ x := fun x ↦
          Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg
            (Real.log_nonneg (by linarith [sawtoothTruncDigit_nonneg M x (ℓ + 1)])) (abs_nonneg _)
        have hmk := measureReal_markov_nonneg (μ := P) hm_sum hint_sum hnn_sum
          (show 0 < ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) ^ 2 by positivity)
        have hint_tot : ∫ x, (∑ ℓ ∈ Finset.range (K - 2), F_term ℓ x) ∂P ≤
            (260 + C_q) * (B : ℝ) * (K : ℝ) ^ 2 := by
          rw [integral_finsetSum _ fun ℓ _ ↦ hF_int ℓ]
          refine (Finset.sum_le_sum (s := Finset.range (K - 2))
            (g := fun (_ : ℕ) ↦ (260 + C_q) * (B : ℝ) * (K : ℝ))
            fun ℓ hℓ ↦ hF_int_le ℓ (Finset.mem_range.mp hℓ)).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hkm2 : ((K - 2 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 2)
          calc ((K - 2 : ℕ) : ℝ) * ((260 + C_q) * (B : ℝ) * (K : ℝ))
              ≤ (K : ℝ) * ((260 + C_q) * (B : ℝ) * (K : ℝ)) :=
                mul_le_mul_of_nonneg_right hkm2 (by positivity)
            _ = (260 + C_q) * (B : ℝ) * (K : ℝ) ^ 2 := by ring
        have hB2 : ((B ^ 2 : ℕ) : ℝ) = (B : ℝ) ^ 2 := by push_cast; rfl
        have hP4 : P.real S₄ ≤ (260 + C_q) / (B : ℝ) := by
          calc P.real S₄
              ≤ ((260 + C_q) * (B : ℝ) * (K : ℝ) ^ 2) / (((B ^ 2 : ℕ) : ℝ) * (K : ℝ) ^ 2) :=
                hmk.trans (div_le_div_of_nonneg_right hint_tot (by positivity))
            _ = (260 + C_q) / (B : ℝ) := by rw [hB2]; field_simp [hB_pos.ne', hK_pos.ne']
        calc gaussMeasure.real S₄
            ≤ 2 * P.real S₄ := (restrict_Ico_gaussMeasure_real_bounds hS4_meas).2
          _ ≤ 2 * ((260 + C_q) / (B : ℝ)) := mul_le_mul_of_nonneg_left hP4 zero_le_two
          _ = (520 + 2 * C_q) / (B : ℝ) := by ring
      calc gaussMeasure.real (((S₁ ∪ S₂) ∪ S₃) ∪ S₄)
          ≤ gaussMeasure.real ((S₁ ∪ S₂) ∪ S₃) + gaussMeasure.real S₄ := measureReal_union_le _ _
        _ ≤ gaussMeasure.real (S₁ ∪ S₂) + gaussMeasure.real S₃ + gaussMeasure.real S₄ :=
            add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ gaussMeasure.real S₁ + gaussMeasure.real S₂ + gaussMeasure.real S₃ +
              gaussMeasure.real S₄ :=
            add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
        _ ≤ 4 / (B : ℝ) + 2 / (B : ℝ) + (2 * C_q) / (B : ℝ) + (520 + 2 * C_q) / (B : ℝ) :=
            add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4
        _ ≤ C_bad / (B : ℝ) := by
            dsimp only [C_bad]
            rw [← add_div, ← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hB_pos.le
  refine ⟨C_bad, hC_bad_pos, Bad, hBad_meas, hBad_prob,
    fun {B K} hB hK {α} hα01 hα hnBad {ε} hε0 hε1 ↦ ?_⟩
  rcases eq_or_lt_of_le hK with rfl | hK_gt1
  · refine ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; positivity, fun N' _ {b} _ ↦ ?_⟩
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, abs_zero]
    positivity
  · have hK2 : 2 ≤ K := hK_gt1
    have hBK_false : ¬ (B = 0 ∨ K ≤ 1) := by omega
    dsimp only [Bad] at hnBad
    rw [ite_eq_right hBK_false] at hnBad
    set M : ℕ := B ^ 2 * K
    have hdig_le : ∀ i ∈ Finset.Icc 1 (K - 1), cfDigit α i ≤ M := fun i hi ↦ by
      by_contra hgt
      exact hnBad <| Or.inl <| Or.inl <| Or.inl <|
        mem_iUnion₂.mpr ⟨i, hi, Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)⟩
    have hsq_le : ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M α i) ^ 2 <
        ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 :=
      not_le.mp fun hle ↦ hnBad (Or.inl (Or.inl (Or.inr hle)))
    have hdrift_le : |∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc q M ℓ α| ≤
        ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) := by
      have hlt : (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc q M ℓ α) ^ 2 <
          (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 :=
        not_le.mp fun hle ↦ hnBad (Or.inl (Or.inr hle))
      rw [← sq_abs] at hlt
      exact le_of_not_gt fun hgt ↦ hlt.not_ge (pow_le_pow_left₀ (by positivity) hgt.le 2)
    have habel_le : ∑ ℓ ∈ Finset.range (K - 2),
        Real.log (sawtoothTruncDigit M α (ℓ + 1) + 2) *
          |∑ j ∈ Finset.range (ℓ + 1), sawtoothDriftTrunc q M j α| <
        ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) ^ 2 :=
      not_le.mp fun hle ↦ hnBad (Or.inr hle)
    have htrunc_eq : ∀ ℓ < K - 1, sawtoothTruncDigit M α (ℓ + 1) =
        (cfPartQuotNat α (ℓ + 1) : ℝ) := fun ℓ hℓ ↦ by
      have h1 : cfDigit α (ℓ + 1) = cfPartQuotNat α (ℓ + 1) := cfDigit_eq_cfPartQuotNat hα01 ℓ
      have hpos : 1 ≤ cfDigit α (ℓ + 1) := h1 ▸ one_le_cfPartQuotNat_succ hα ℓ
      have hle : cfDigit α (ℓ + 1) ≤ M :=
        hdig_le (ℓ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [sawtoothTruncDigit_def, ite_eq_left ⟨hpos, hle⟩, h1]
    set L_Q : ℝ := Real.log (convDen α (K - 1) : ℝ)
    have hL_mono : ∀ {i j : ℕ}, i ≤ j →
        Real.log (convDen α i : ℝ) ≤ Real.log (convDen α j : ℝ) := fun {i j} hij ↦ by
      have hj_len : (j : ℕ∞) ≤ cfLength α := by
        rw [cfLength_eq_top_iff.mpr hα]; exact le_top
      exact Real.log_le_log (Nat.cast_pos.mpr (one_le_convDen hα i))
        (Nat.cast_le.mpr (convDen_mono_of_le_cfLength hij hj_len))
    have hLQ_nn : 0 ≤ L_Q := by
      have h0 := hL_mono (Nat.zero_le (K - 1))
      rwa [convDen_zero, Nat.cast_one, Real.log_one] at h0
    have hL_step : ∀ ℓ < K - 1,
        Real.log (convDen α (ℓ + 1) : ℝ) - Real.log (convDen α ℓ : ℝ) ≤
          Real.log (sawtoothTruncDigit M α (ℓ + 1) + 2) := fun ℓ hℓ ↦ by
      rw [htrunc_eq ℓ hℓ]
      have hq_pos : (0 : ℝ) < (convDen α ℓ : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα ℓ)
      have hpred_le : (convDenPred α ℓ : ℝ) ≤ (convDen α ℓ : ℝ) := by
        cases ℓ with
        | zero => simp
        | succ m =>
          rw [convDenPred_succ]
          have hlt : (m : ℕ∞) < cfLength α := by
            rw [cfLength_eq_top_iff.mpr hα]; exact WithTop.coe_lt_top m
          exact Nat.cast_le.mpr (convDen_le_succ_of_lt_cfLength hlt)
      have hq1_le : (convDen α (ℓ + 1) : ℝ) ≤
          ((cfPartQuotNat α (ℓ + 1) : ℝ) + 2) * (convDen α ℓ : ℝ) := by
        rw [convDen_succ_eq]; push_cast; nlinarith
      have hlog_prod : Real.log (convDen α (ℓ + 1) : ℝ) ≤
          Real.log ((cfPartQuotNat α (ℓ + 1) : ℝ) + 2) + Real.log (convDen α ℓ : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr (one_le_convDen hα (ℓ + 1))) hq1_le).trans_eq
          (Real.log_mul (by positivity) hq_pos.ne')
      linarith
    let D_log : ℝ := ∑ ℓ ∈ Finset.range (K - 1),
      Real.log (convDen α ℓ : ℝ) *
        ((-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * (q : ℝ)) *
          (cfPartQuotNat α (ℓ + 1) : ℝ))
    have hD_log_bd : |D_log| ≤ ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) * (L_Q + (K : ℝ)) := by
      let S_dr : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, sawtoothDriftTrunc q M j α
      let L_seq : ℕ → ℝ := fun ℓ ↦ Real.log (convDen α ℓ : ℝ)
      have hD_eq : D_log = ∑ ℓ ∈ Finset.range ((K - 2) + 1),
          L_seq ℓ * (S_dr (ℓ + 1) - S_dr ℓ) := by
        dsimp only [D_log, L_seq, S_dr]
        rw [show (K - 2) + 1 = K - 1 by omega]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.sum_range_succ, add_sub_cancel_left, sawtoothDriftTrunc_def,
          bernoulliModCoeff_eq_half_perBernoulli2 hα01 q ℓ,
          htrunc_eq ℓ (Finset.mem_range.mp hℓ)]
        ring
      rw [hD_eq, sum_range_abel_diff L_seq S_dr (K - 2)]
      have hS0 : S_dr 0 = 0 := by simp [S_dr]
      rw [hS0, mul_zero, sub_zero, show (K - 2) + 1 = K - 1 by omega]
      have htop_bd : |L_seq (K - 2) * S_dr (K - 1)| ≤ L_Q * (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) := by
        rw [abs_mul]
        have hL_nn : 0 ≤ L_seq (K - 2) := by
          have := hL_mono (Nat.zero_le (K - 2))
          rwa [convDen_zero, Nat.cast_one, Real.log_one] at this
        have hL_le : L_seq (K - 2) ≤ L_Q := hL_mono (by omega)
        rw [abs_of_nonneg hL_nn]
        exact mul_le_mul hL_le hdrift_le (abs_nonneg _) hLQ_nn
      have hsum_bd : |∑ ℓ ∈ Finset.range (K - 2), (L_seq (ℓ + 1) - L_seq ℓ) * S_dr (ℓ + 1)| ≤
          ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (s := Finset.range (K - 2))
          (g := fun (ℓ : ℕ) ↦ Real.log (sawtoothTruncDigit M α (ℓ + 1) + 2) * |S_dr (ℓ + 1)|)
          fun ℓ hℓ ↦ ?_).trans habel_le.le
        rw [abs_mul]
        have hdiff_nn : 0 ≤ L_seq (ℓ + 1) - L_seq ℓ :=
          sub_nonneg.mpr (hL_mono (Nat.le_succ ℓ))
        rw [abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right
          (hL_step ℓ (by have := Finset.mem_range.mp hℓ; omega)) (abs_nonneg _)
      have htri := abs_sub (L_seq (K - 2) * S_dr (K - 1))
        (∑ ℓ ∈ Finset.range (K - 2), (L_seq (ℓ + 1) - L_seq ℓ) * S_dr (ℓ + 1))
      nlinarith
    let U_log : ℕ → ℕ → ℝ := fun ℓ u ↦
      Real.log (convDen α ℓ : ℝ) * sawtoothOstrowskiZeroMean (q : ℝ) α ℓ u
    have hKL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    have hU_zero : ∀ ℓ < K - 1, ∑ u ∈ Finset.range (cfPartQuotNat α (ℓ + 1)), U_log ℓ u = 0 :=
      fun ℓ _ ↦ by
        dsimp only [U_log]; rw [← Finset.mul_sum, sum_range_sawtoothOstrowskiZeroMean_eq_zero hα,
          mul_zero]
    have hU_bd : ∀ ℓ < K - 1, ∀ u ≤ cfPartQuotNat α (ℓ + 1),
        |U_log ℓ u| ≤ ((L_Q + 1) / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ) := fun ℓ hℓ u _ ↦ by
      dsimp only [U_log]
      rw [abs_mul]
      have hL_nn : 0 ≤ Real.log (convDen α ℓ : ℝ) := by
        have := hL_mono (Nat.zero_le ℓ)
        rwa [convDen_zero, Nat.cast_one, Real.log_one] at this
      have hL_le : Real.log (convDen α ℓ : ℝ) ≤ L_Q + 1 :=
        (hL_mono (Nat.le_of_lt hℓ)).trans (by linarith)
      rw [abs_of_nonneg hL_nn]
      calc Real.log (convDen α ℓ : ℝ) * |sawtoothOstrowskiZeroMean (q : ℝ) α ℓ u|
          ≤ (L_Q + 1) * ((1 / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ)) :=
            mul_le_mul hL_le (abs_sawtoothOstrowskiZeroMean_le hα (q : ℝ) ℓ u)
              (abs_nonneg _) (by positivity)
        _ = ((L_Q + 1) / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ) := by ring
    have hsq_orth := sum_sq_sum_ostrowski_zeroMean_le hKL
      (B := fun _ ↦ (L_Q + 1) / 3) (fun _ _ ↦ by positivity) hU_zero hU_bd
    have ha_sq_sum : ∑ ℓ ∈ Finset.range (K - 1),
          (((L_Q + 1) / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 +
        4 * (∑ _ℓ ∈ Finset.range (K - 1), ((L_Q + 1) / 3)) ^ 2 ≤
        (L_Q + 1) ^ 2 * ((B ^ 4 : ℕ) : ℝ) * (K : ℝ) ^ 2 := by
      have hbij : ∑ ℓ ∈ Finset.range (K - 1), (cfPartQuotNat α (ℓ + 1) : ℝ) ^ 2 =
          ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M α i) ^ 2 :=
        Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
          (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hℓ; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
            by rw [Finset.mem_Icc] at hi; omega⟩)
          (fun ℓ hℓ ↦ by rw [htrunc_eq ℓ (Finset.mem_range.mp hℓ)])
      have h1 : ∑ ℓ ∈ Finset.range (K - 1),
            (((L_Q + 1) / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 =
          ((L_Q + 1) ^ 2 / 9) * ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M α i) ^ 2 := by
        rw [← hbij, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hkm1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
      have hkm1_sq : ((K - 1 : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hkm1 2
      have hB34 : ((B ^ 3 : ℕ) : ℝ) + 4 ≤ 9 * ((B ^ 4 : ℕ) : ℝ) := by
        have hB1 : 1 ≤ B ^ 3 := Nat.pow_pos hB
        have hB3_le : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by omega)
        have h1R : (1 : ℝ) ≤ ((B ^ 4 : ℕ) : ℝ) := Nat.one_le_cast.mpr (hB1.trans hB3_le)
        have h34R : ((B ^ 3 : ℕ) : ℝ) ≤ ((B ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hB3_le
        linarith
      have ht1 : ((L_Q + 1) ^ 2 / 9) * ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M α i) ^ 2 ≤
          ((L_Q + 1) ^ 2 / 9) * (((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le.le (by positivity)
      have ht2 : 4 * (((K - 1 : ℕ) : ℝ) * ((L_Q + 1) / 3)) ^ 2 ≤
          ((L_Q + 1) ^ 2 / 9) * (4 * (K : ℝ) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hkm1_sq (sq_nonneg (L_Q + 1))
        linarith [show 4 * (((K - 1 : ℕ) : ℝ) * ((L_Q + 1) / 3)) ^ 2 =
          (4 / 9) * ((L_Q + 1) ^ 2 * ((K - 1 : ℕ) : ℝ) ^ 2) by ring,
          show ((L_Q + 1) ^ 2 / 9) * (4 * (K : ℝ) ^ 2) =
            (4 / 9) * ((L_Q + 1) ^ 2 * (K : ℝ) ^ 2) by ring]
      have ht3 : ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 + 4 * (K : ℝ) ^ 2 ≤
          9 * (((B ^ 4 : ℕ) : ℝ) * (K : ℝ) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hB34 (sq_nonneg (K : ℝ))
        linarith
      have ht4 := mul_le_mul_of_nonneg_left ht3 (show 0 ≤ (L_Q + 1) ^ 2 / 9 by positivity)
      linarith
    set Z_log : ℕ → ℝ := fun N' ↦ ∑ ℓ ∈ Finset.range (K - 1), U_log ℓ (ostrowskiDigit α N' ℓ)
    have hZ_l2 : ∑ N' ∈ Finset.range (convDen α (K - 1)), (Z_log N') ^ 2 ≤
        (convDen α (K - 1) : ℝ) * ((L_Q + 1) ^ 2 * ((B ^ 4 : ℕ) : ℝ) * (K : ℝ) ^ 2) :=
      hsq_orth.trans (mul_le_mul_of_nonneg_left ha_sq_sum (Nat.cast_nonneg _))
    have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hLQ1_pos : 0 < L_Q + 1 := by linarith
    let L_thr : ℝ := (L_Q + 1) * ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) / Real.sqrt ε
    have hL_pos : 0 < L_thr := by dsimp only [L_thr]; positivity
    let BadN' : Finset ℕ :=
      (Finset.range (convDen α (K - 1))).filter fun N' ↦ L_thr ≤ |Z_log N'|
    have hcard_bad := card_filter_abs_ge_le_of_sum_sq hL_pos hZ_l2
    have hratio_eq : (convDen α (K - 1) : ℝ) *
        ((L_Q + 1) ^ 2 * ((B ^ 4 : ℕ) : ℝ) * (K : ℝ) ^ 2) / L_thr ^ 2 =
        ε * (convDen α (K - 1) : ℝ) := by
      dsimp only [L_thr]
      rw [div_pow, Real.sq_sqrt hε0.le]
      have hB24 : ((B ^ 4 : ℕ) : ℝ) = ((B ^ 2 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hB2_ne : ((B ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos hB).ne'
      rw [hB24]; field_simp [hLQ1_pos.ne', hB2_ne, hK_ne, hε0.ne']
    rw [hratio_eq] at hcard_bad
    refine ⟨BadN', hcard_bad, fun N' hN' {b} hb ↦ ?_⟩
    obtain ⟨hN'_range, hnBadN'⟩ := Finset.mem_sdiff.mp hN'
    have hN'_lt : N' < convDen α (K - 1) := Finset.mem_range.mp hN'_range
    have hZ_lt : |Z_log N'| < L_thr := not_le.mp fun hge ↦
      hnBadN' (Finset.mem_filter.mpr ⟨hN'_range, hge⟩)
    have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN'_lt
    set S_tot : ℝ := ∑ ℓ ∈ Finset.range (K - 1),
      Real.log (convDen α ℓ : ℝ) *
        periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
          (((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α)
          (ostrowskiDigit α N' ℓ * convDen α ℓ)
    have hdet : |S_tot - (Z_log N' + D_log)| ≤ 47 * (K : ℝ) * L_Q := by
      dsimp only [S_tot, Z_log, D_log, U_log]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (s := Finset.range (K - 1))
        (g := fun (_ : ℕ) ↦ 47 * L_Q) fun ℓ hℓ ↦ ?_).trans ?_
      · have hℓ_lt : ℓ < K - 1 := Finset.mem_range.mp hℓ
        have hu_le : ostrowskiDigit α N' ℓ ≤ cfPartQuotNat α (ℓ + 1) := hadm.2.1 ℓ hℓ_lt
        obtain ⟨p_hi, hp_hi⟩ := exists_int_abs_ostrowskiUpperTail_mul_sub_lt hα hK hb hN'_lt hℓ_lt
        set ph : ℝ := ((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α
        set len : ℕ := ostrowskiDigit α N' ℓ * convDen α ℓ
        have h1 := abs_periodicBirkhoffSum_shiftedSawtooth_phase_sub_zero_le hα (q : ℝ) ph ℓ
          hu_le hp_hi
        have h2 := abs_periodicBirkhoffSum_shiftedSawtooth_zero_sub_term_le hα (q : ℝ) ℓ hu_le
        have h3 := abs_sawtoothOstrowskiMean_sub_le hα (q : ℝ) ℓ
        have hsplit : Real.log (convDen α ℓ : ℝ) *
              periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α ph len -
            (Real.log (convDen α ℓ : ℝ) *
                sawtoothOstrowskiZeroMean (q : ℝ) α ℓ (ostrowskiDigit α N' ℓ) +
              Real.log (convDen α ℓ : ℝ) *
                ((-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * (q : ℝ)) *
                  (cfPartQuotNat α (ℓ + 1) : ℝ))) =
            Real.log (convDen α ℓ : ℝ) *
              ((periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α ph len -
                  periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α 0 len) +
                (periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α 0 len -
                  sawtoothOstrowskiTerm (q : ℝ) α ℓ (ostrowskiDigit α N' ℓ)) +
                (sawtoothOstrowskiMean (q : ℝ) α ℓ -
                  (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * (q : ℝ)) *
                    (cfPartQuotNat α (ℓ + 1) : ℝ))) := by
          rw [sawtoothOstrowskiZeroMean_def]; ring
        rw [hsplit, abs_mul]
        have hL_nn : 0 ≤ Real.log (convDen α ℓ : ℝ) := by
          have := hL_mono (Nat.zero_le ℓ)
          rwa [convDen_zero, Nat.cast_one, Real.log_one] at this
        have hL_le : Real.log (convDen α ℓ : ℝ) ≤ L_Q := hL_mono (Nat.le_of_lt hℓ_lt)
        rw [abs_of_nonneg hL_nn]
        have herr : |(periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α ph len -
                periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α 0 len) +
              (periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α 0 len -
                sawtoothOstrowskiTerm (q : ℝ) α ℓ (ostrowskiDigit α N' ℓ)) +
              (sawtoothOstrowskiMean (q : ℝ) α ℓ -
                (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * (q : ℝ)) *
                  (cfPartQuotNat α (ℓ + 1) : ℝ))| ≤ 47 :=
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
        calc Real.log (convDen α ℓ : ℝ) * _
            ≤ L_Q * 47 := mul_le_mul hL_le herr (abs_nonneg _) hLQ_nn
          _ = 47 * L_Q := mul_comm _ _
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hkm1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
        nlinarith
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    have hLQ1_le : L_Q + 1 ≤ L_Q + (K : ℝ) := by linarith
    have hsqε_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
    have hB2_div : ((B ^ 2 : ℕ) : ℝ) ≤ ((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε :=
      (le_div_iff₀ hsqε_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (B ^ 2)])
    have hZ_ub : |Z_log N'| ≤
        (((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) * (L_Q + (K : ℝ)) := by
      have hL_eq : L_thr = (((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) * (L_Q + 1) := by
        dsimp only [L_thr]; ring
      exact hZ_lt.le.trans (hL_eq.trans_le
        (mul_le_mul_of_nonneg_left hLQ1_le (by positivity)))
    have hD_ub : |D_log| ≤ (((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) * (L_Q + (K : ℝ)) :=
      hD_log_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB2_div (Nat.cast_nonneg K)) (by positivity))
    have h47_ub : 47 * (K : ℝ) * L_Q ≤ 48 * (K : ℝ) * (L_Q + (K : ℝ)) := by
      have h1 : 0 ≤ (K : ℝ) * L_Q := mul_nonneg (Nat.cast_nonneg K) hLQ_nn
      have h2 : 0 ≤ (K : ℝ) ^ 2 := sq_nonneg (K : ℝ)
      have h3 : 48 * (K : ℝ) * (L_Q + (K : ℝ)) - 47 * (K : ℝ) * L_Q =
          (K : ℝ) * L_Q + 48 * (K : ℝ) ^ 2 := by ring
      linarith only [h1, h2, h3]
    have htri1 : |S_tot| ≤ |S_tot - (Z_log N' + D_log)| + |Z_log N' + D_log| := by
      simpa only [sub_zero] using abs_sub_le S_tot (Z_log N' + D_log) 0
    have htri2 := abs_add_le (Z_log N') D_log
    have hexp : 48 * (K : ℝ) * (L_Q + (K : ℝ)) +
        2 * ((((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) * (L_Q + (K : ℝ))) =
        (48 + 2 * ((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) * (L_Q + (K : ℝ)) := by ring
    linarith only [hdet, hZ_ub, hD_ub, h47_ub, htri1, htri2, hexp]

end LogWeightedBadSets

end Papers.arxiv_2303_15992
