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

public import Papers.arxiv_2303_15992.DensityWindows
public import Papers.arxiv_2303_15992.OstrowskiSawtoothL2

import PaperLib.Algebra.GeneralisedGaussKuzmin.KhintchineLevy
import Papers.arxiv_2303_15992.GrowthReduction

/-!
# Prefix-Measurable Sawtooth Remainder Events and Unconditional Upper-Density Engines

This module combines the Kesten second-moment drift bound of `OstrowskiSawtoothL2`, the
deterministic Bernoulli-2 Ostrowski remainder formula of `SawtoothRemainderDet`, the zero-mean
Ostrowski-digit `L²` orthogonality of `OstrowskiCounting`, and the quantitative avoidance
Borel–Bernstein theorem of `BorelCantelliQuant` to construct:

- **Prefix-measurable `Bad` events for rational-sawtooth combinations
  (`exists_badSawtoothComboSet_bounds`)**: `digitSigmaAlgebra (K - 1)`-measurable events of Gauss
  measure `O(1 / B)` outside which `∑ j, w_j * shiftedSawtooth (x_j)` has `O(K)` Ostrowski
  remainder on `(1 - ε) * q_{K-1}` remainders `N' < q_{K-1}`.
- **Unconditional upper-density engines (`ae_restrict_Ico_sawtooth_closedWindow_density_ge`,
  `ae_restrict_Ico_posGe_eq_one_of_sawtooth_block`,
  `ae_restrict_Ico_posGe_pos_of_sawtooth_block`)**: prove positive upper natural density and upper
  natural density `1` under ONLY `Monotone ψ`, `∀ u > 0, 0 < ψ u`, and
  `¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))`, with no extra majorant hypothesis.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Unconditional Ostrowski-remainder `L²` replacement for the WLOG super-`K log K` reduction at
    line 857 across Theorem 1, Corollary 2, Theorem 7, and Proposition 3.4.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15992

open Dynamics Filter Function GenContFract MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Prefix-Measurable `Bad` Sets for Finite Rational-Sawtooth Combinations -/

section PrefixBadSets

lemma measureReal_markov_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x) {L : ℝ}
    (hL : 0 < L) :
    μ.real {x : ℝ | L ≤ f x} ≤ (∫ x, f x ∂μ) / L := by
  let S : Set ℝ := {x : ℝ | L ≤ f x}
  have hSm : MeasurableSet S := measurableSet_Ici.preimage hf_meas
  have h1 : L * μ.real S ≤ ∫ x in S, f x ∂μ := by
    have hc := setIntegral_mono_on (integrableOn_const (measure_ne_top μ S)) hf_int.integrableOn
      hSm fun _ hx ↦ hx
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at hc
  have h2 : ∫ x in S, f x ∂μ ≤ ∫ x, f x ∂μ :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
  exact (le_div_iff₀ hL).mpr (by rw [mul_comm]; exact h1.trans h2)

lemma gaussMeasure_real_cfDigit_ge_le {j M : ℕ} (hj : 1 ≤ j) (hM : 1 ≤ M) :
    gaussMeasure.real {x : ℝ | M ≤ cfDigit x j} ≤ 4 / (M : ℝ) := by
  rw [← gaussMeasure_real_inter_Ico_eq]
  have hset : {x : ℝ | M ≤ cfDigit x j} ∩ Ico 0 1 =
      {x ∈ Ico (0 : ℝ) 1 | (M : ℝ) ≤ (cfDigit x j : ℝ)} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, Nat.cast_le, and_comm]
  rw [hset]
  exact gaussMeasure_real_cfDigit_ge_le_four hj (Nat.cast_pos.mpr hM)

lemma periodicBirkhoffSum_fin_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ j ∈ s, IntegrableOn (g j) (Set.Ico (0 : ℝ) 1))
    (α phase : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun t ↦ ∑ j ∈ s, w j * g j t) α phase N =
      ∑ j ∈ s, w j * periodicBirkhoffSum (g j) α phase N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' hna ih =>
    have hg_a : IntegrableOn (fun t ↦ w a * g a t) (Set.Ico 0 1) :=
      (hg a (Finset.mem_insert_self a s')).const_mul (w a)
    have hg_s' : IntegrableOn (fun t ↦ ∑ j ∈ s', w j * g j t) (Set.Ico 0 1) :=
      integrable_finsetSum s' fun j hj ↦ (hg j (Finset.mem_insert_of_mem hj)).const_mul (w j)
    have hfun : (fun t ↦ ∑ j ∈ insert a s', w j * g j t) =
        fun t ↦ (w a * g a t) + ∑ j ∈ s', w j * g j t :=
      funext fun t ↦ Finset.sum_insert hna
    rw [hfun, periodicBirkhoffSum_add_fun hg_a hg_s', periodicBirkhoffSum_smul_fun,
      Finset.sum_insert hna, ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))]

/-- **Prefix-measurable `Bad` event for finite rational-sawtooth combinations**: for any finite
tuple `x_pts : Fin ν → ℚ`, produces `Bad B K ∈ digitSigmaAlgebra (K - 1)` of Gauss measure
`≤ C_bad / B` outside which the Ostrowski remainder of `∑ j, w_j * shiftedSawtooth (x_pts j)` is
`O(K)` on `(1 - ε) * q_{K-1}` remainders `N' < q_{K-1}` uniformly for all `b ≤ a_K`. -/
theorem exists_badSawtoothComboSet_bounds {ν : ℕ} (x_pts : Fin ν → ℚ) :
    ∃ C_bad > 0, ∃ Bad : ℕ → ℕ → Set ℝ,
      (∀ B K, MeasurableSet[digitSigmaAlgebra (K - 1)] (Bad B K)) ∧
      (∀ {B : ℕ}, 1 ≤ B → ∀ K : ℕ, gaussMeasure.real (Bad B K) ≤ C_bad / (B : ℝ)) ∧
      (∀ (w : Fin ν → ℝ) {B K : ℕ}, 1 ≤ B → 1 ≤ K →
        ∀ {α : ℝ}, α ∈ Set.Ico (0 : ℝ) 1 → Irrational α → α ∉ Bad B K →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∃ BadN' : Finset ℕ,
              (BadN'.card : ℝ) ≤ ε * (convDen α (K - 1) : ℝ) ∧
              ∀ N' ∈ Finset.range (convDen α (K - 1)) \ BadN',
                ∀ {b : ℕ}, b ≤ cfPartQuotNat α K →
                  |periodicBirkhoffSum
                      (fun t ↦ ∑ j : Fin ν, w j * shiftedSawtooth (x_pts j : ℝ) t)
                      α (((b * convDen α (K - 1) : ℕ) : ℝ) * α) N'| ≤
                    (∑ j : Fin ν, |w j|) *
                      (48 + 2 * ((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ)) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico
  let C_j : Fin ν → ℝ := fun j ↦
    Classical.choose (exists_integral_sq_sum_sawtoothDriftTrunc_le (x_pts j))
  have hC_j : ∀ j : Fin ν, 0 < C_j j ∧ ∀ {M : ℕ}, 1 ≤ M → ∀ m : ℕ,
      ∫ x, (∑ ℓ ∈ Finset.range m, sawtoothDriftTrunc (x_pts j) M ℓ x) ^ 2 ∂P ≤
        C_j j * ((m + 1 : ℕ) : ℝ) * (M : ℝ) := fun j ↦
    Classical.choose_spec (exists_integral_sq_sum_sawtoothDriftTrunc_le (x_pts j))
  let C_bad : ℝ := 7 + 2 * ∑ j : Fin ν, C_j j
  have hC_bad_pos : 0 < C_bad := by
    have hnn : 0 ≤ ∑ j : Fin ν, C_j j := Finset.sum_nonneg fun j _ ↦ (hC_j j).1.le
    dsimp only [C_bad]; linarith
  let Bad : ℕ → ℕ → Set ℝ := fun B K ↦
    if B = 0 ∨ K ≤ 1 then ∅
    else
      let M : ℕ := B ^ 2 * K
      (⋃ i ∈ Finset.Icc 1 (K - 1), {x : ℝ | M + 1 ≤ cfDigit x i}) ∪
      {x : ℝ | ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤
        ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2} ∪
      (⋃ j : Fin ν, {x : ℝ | (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 ≤
        (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ x) ^ 2})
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
      have hm2_fn : Measurable[digitSigmaAlgebra (K - 1)]
          (fun x : ℝ ↦ ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2) :=
        Finset.measurable_sum (Finset.Icc 1 (K - 1)) fun i hi ↦
          (measurable_sawtoothTruncDigit_digit M (Finset.mem_Icc.mp hi).1
            (Finset.mem_Icc.mp hi).2).pow_const 2
      have hm2 : MeasurableSet[digitSigmaAlgebra (K - 1)]
          {x : ℝ | ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤
            ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2} :=
        measurableSet_Ici.preimage hm2_fn
      have hm3 : MeasurableSet[digitSigmaAlgebra (K - 1)]
          (⋃ j : Fin ν, {x : ℝ | (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 ≤
            (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ x) ^ 2}) :=
        @MeasurableSet.iUnion _ _ (digitSigmaAlgebra (K - 1)) _ _ fun j ↦
          measurableSet_Ici.preimage <|
            (Finset.measurable_sum (Finset.range (K - 1)) fun ℓ hℓ ↦
              measurable_sawtoothDriftTrunc_digit (x_pts j) M
                (Nat.succ_le_of_lt (Finset.mem_range.mp hℓ))).pow_const 2
      exact @MeasurableSet.union _ (digitSigmaAlgebra (K - 1)) _ _
        (@MeasurableSet.union _ (digitSigmaAlgebra (K - 1)) _ _ hm1 hm2) hm3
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
      let S₃ : Fin ν → Set ℝ := fun j ↦ {x : ℝ | (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 ≤
        (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ x) ^ 2}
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
        refine hmk.trans ?_
        have hB3 : ((B ^ 3 : ℕ) : ℝ) = (B : ℝ) ^ 3 := by push_cast; rfl
        rw [hB3]
        calc (∫ x, (∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M x i) ^ 2) ∂gaussMeasure) /
              ((B : ℝ) ^ 3 * (K : ℝ) ^ 2)
            ≤ (2 * (B : ℝ) ^ 2 * (K : ℝ) ^ 2) / ((B : ℝ) ^ 3 * (K : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hint_le (by positivity)
          _ = 2 / (B : ℝ) := by field_simp [hB_pos.ne', hK_pos.ne']
      have hp3 : ∀ j : Fin ν, gaussMeasure.real (S₃ j) ≤ (2 * C_j j) / (B : ℝ) := fun j ↦ by
        have hm_fn : Measurable (fun x : ℝ ↦
            (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ x) ^ 2) :=
          (Finset.measurable_sum _ fun ℓ _ ↦
            (measurable_sawtoothDriftTrunc_digit (x_pts j) M (m := ℓ + 1) le_rfl).mono
              (digitSigmaAlgebra_le (ℓ + 1)) le_rfl).pow_const 2
        have hS3_meas : MeasurableSet (S₃ j) := measurableSet_Ici.preimage hm_fn
        have hint_fn : Integrable (fun x : ℝ ↦
            (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ x) ^ 2) P :=
          Integrable.of_bound hm_fn.aestronglyMeasurable (((K - 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) ^ 2)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
              have hsum_le : |∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ x| ≤
                  ((K - 1 : ℕ) : ℝ) * (M : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum (s := Finset.range (K - 1))
                    (g := fun (_ : ℕ) ↦ (M : ℝ)) fun ℓ _ ↦
                      (abs_sawtoothDriftTrunc_le _ M ℓ x).trans
                        (sawtoothTruncDigit_le M x _)).trans_eq
                    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
              exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsum_le 2))
        have hmk := measureReal_markov_nonneg (μ := P) hm_fn hint_fn (fun _ ↦ sq_nonneg _)
          (show 0 < (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 by positivity)
        have hsec := (hC_j j).2 hM_pos (K - 1)
        rw [show K - 1 + 1 = K by omega] at hsec
        have hMR : (M : ℝ) = (B : ℝ) ^ 2 * (K : ℝ) := by dsimp only [M]; push_cast; ring
        have hB2 : ((B ^ 2 : ℕ) : ℝ) = (B : ℝ) ^ 2 := by push_cast; rfl
        have hP_le : P.real (S₃ j) ≤ C_j j / (B : ℝ) := by
          calc P.real (S₃ j)
              ≤ (C_j j * (K : ℝ) * (M : ℝ)) / (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 :=
                hmk.trans (div_le_div_of_nonneg_right hsec (by positivity))
            _ = C_j j / (B : ℝ) ^ 2 := by
                rw [hMR, hB2]; field_simp [hB_pos.ne', hK_pos.ne']
            _ ≤ C_j j / (B : ℝ) :=
                div_le_div_of_nonneg_left (hC_j j).1.le hB_pos (by nlinarith)
        calc gaussMeasure.real (S₃ j)
            ≤ 2 * P.real (S₃ j) := (restrict_Ico_gaussMeasure_real_bounds hS3_meas).2
          _ ≤ 2 * (C_j j / (B : ℝ)) := mul_le_mul_of_nonneg_left hP_le zero_le_two
          _ = (2 * C_j j) / (B : ℝ) := by ring
      have hp3_u : gaussMeasure.real (⋃ j : Fin ν, S₃ j) ≤
          (2 * ∑ j : Fin ν, C_j j) / (B : ℝ) := by
        have h_eq : (⋃ j : Fin ν, S₃ j) = ⋃ j ∈ (Finset.univ : Finset (Fin ν)), S₃ j := by simp
        rw [h_eq]
        refine (measureReal_biUnion_finset_le Finset.univ S₃).trans ?_
        refine (Finset.sum_le_sum fun j _ ↦ hp3 j).trans_eq ?_
        rw [← Finset.sum_div, Finset.mul_sum]
      calc gaussMeasure.real ((S₁ ∪ S₂) ∪ ⋃ j : Fin ν, S₃ j)
          ≤ gaussMeasure.real (S₁ ∪ S₂) + gaussMeasure.real (⋃ j : Fin ν, S₃ j) :=
            measureReal_union_le _ _
        _ ≤ gaussMeasure.real S₁ + gaussMeasure.real S₂ + gaussMeasure.real (⋃ j : Fin ν, S₃ j) :=
            add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 4 / (B : ℝ) + 2 / (B : ℝ) + (2 * ∑ j : Fin ν, C_j j) / (B : ℝ) :=
            add_le_add (add_le_add hp1 hp2) hp3_u
        _ ≤ C_bad / (B : ℝ) := by
            dsimp only [C_bad]
            rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hB_pos.le
  refine ⟨C_bad, hC_bad_pos, Bad, hBad_meas, hBad_prob,
    fun w {B K} hB hK {α} hα01 hα hnBad {ε} hε0 hε1 ↦ ?_⟩
  rcases eq_or_lt_of_le hK with rfl | hK_gt1
  · refine ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; positivity, fun N' hN' {b} _ ↦ ?_⟩
    have hN'0 : N' = 0 := by
      have hlt := Finset.mem_range.mp (Finset.mem_sdiff.mp hN').1
      rw [Nat.sub_self, convDen_zero] at hlt; omega
    subst hN'0
    rw [periodicBirkhoffSum_zero, abs_zero]
    positivity
  · have hBK_false : ¬ (B = 0 ∨ K ≤ 1) := by omega
    dsimp only [Bad] at hnBad
    rw [ite_eq_right hBK_false] at hnBad
    set M : ℕ := B ^ 2 * K
    have hdig_le : ∀ i ∈ Finset.Icc 1 (K - 1), cfDigit α i ≤ M := fun i hi ↦ by
      by_contra hgt
      exact hnBad <| Or.inl <| Or.inl <|
        mem_iUnion₂.mpr ⟨i, hi, Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)⟩
    have hsq_le : ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M α i) ^ 2 <
        ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 :=
      not_le.mp fun hle ↦ hnBad (Or.inl (Or.inr hle))
    have hdrift_le : ∀ j : Fin ν,
        |∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ α| ≤
          ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) := fun j ↦ by
      have hlt : (∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ α) ^ 2 <
          (((B ^ 2 : ℕ) : ℝ) * (K : ℝ)) ^ 2 :=
        not_le.mp fun hle ↦ hnBad (Or.inr (mem_iUnion.mpr ⟨j, hle⟩))
      rw [← sq_abs] at hlt
      exact le_of_not_gt fun hgt ↦ hlt.not_ge (pow_le_pow_left₀ (by positivity) hgt.le 2)
    have htrunc_eq : ∀ ℓ < K - 1, sawtoothTruncDigit M α (ℓ + 1) =
        (cfPartQuotNat α (ℓ + 1) : ℝ) := fun ℓ hℓ ↦ by
      have h1 : cfDigit α (ℓ + 1) = cfPartQuotNat α (ℓ + 1) :=
        cfDigit_eq_cfPartQuotNat hα01 ℓ
      have hpos : 1 ≤ cfDigit α (ℓ + 1) := h1 ▸ one_le_cfPartQuotNat_succ hα ℓ
      have hle : cfDigit α (ℓ + 1) ≤ M :=
        hdig_le (ℓ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [sawtoothTruncDigit_def, ite_eq_left ⟨hpos, hle⟩, h1]
    have hdrift_true : ∀ j : Fin ν,
        |∑ ℓ ∈ Finset.range (K - 1),
          (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * (x_pts j : ℝ)) *
            (cfPartQuotNat α (ℓ + 1) : ℝ)| ≤ ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) := fun j ↦ by
      have heq : (∑ ℓ ∈ Finset.range (K - 1),
            (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * (x_pts j : ℝ)) *
              (cfPartQuotNat α (ℓ + 1) : ℝ)) =
          ∑ ℓ ∈ Finset.range (K - 1), sawtoothDriftTrunc (x_pts j) M ℓ α :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by
          rw [sawtoothDriftTrunc_def, bernoulliModCoeff_eq_half_perBernoulli2 hα01 (x_pts j) ℓ,
            htrunc_eq ℓ (Finset.mem_range.mp hℓ)]
          ring
      rw [heq]; exact hdrift_le j
    set W_sum : ℝ := ∑ j : Fin ν, |w j|
    have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let U_tot : ℕ → ℕ → ℝ := fun ℓ u ↦
      ∑ j : Fin ν, w j * sawtoothOstrowskiZeroMean (x_pts j : ℝ) α ℓ u
    have hKL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    have hU_zero : ∀ ℓ < K - 1, ∑ u ∈ Finset.range (cfPartQuotNat α (ℓ + 1)), U_tot ℓ u = 0 :=
      fun ℓ _ ↦ by
        dsimp only [U_tot]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [← Finset.mul_sum, sum_range_sawtoothOstrowskiZeroMean_eq_zero hα, mul_zero]
    have hU_bd : ∀ ℓ < K - 1, ∀ u ≤ cfPartQuotNat α (ℓ + 1),
        |U_tot ℓ u| ≤ (W_sum / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ) := fun ℓ _ u _ ↦ by
      dsimp only [U_tot]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (s := Finset.univ)
        (g := fun (j : Fin ν) ↦ |w j| * ((1 / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ)))
        fun j _ ↦ ?_).trans ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sawtoothOstrowskiZeroMean_le hα _ ℓ u) (abs_nonneg _)
      · rw [← Finset.sum_mul]; dsimp only [W_sum]; ring_nf; exact le_rfl
    have hsq_orth := sum_sq_sum_ostrowski_zeroMean_le hKL
      (B := fun _ ↦ W_sum / 3) (fun _ _ ↦ by positivity) hU_zero hU_bd
    have ha_sq_sum : ∑ ℓ ∈ Finset.range (K - 1),
          ((W_sum / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 +
        4 * (∑ _ℓ ∈ Finset.range (K - 1), (W_sum / 3)) ^ 2 ≤
        W_sum ^ 2 * ((B ^ 4 : ℕ) : ℝ) * (K : ℝ) ^ 2 := by
      have hbij : ∑ ℓ ∈ Finset.range (K - 1), (cfPartQuotNat α (ℓ + 1) : ℝ) ^ 2 =
          ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M α i) ^ 2 :=
        Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
          (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hℓ; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
            by rw [Finset.mem_Icc] at hi; omega⟩)
          (fun ℓ hℓ ↦ by rw [htrunc_eq ℓ (Finset.mem_range.mp hℓ)])
      have h1 : ∑ ℓ ∈ Finset.range (K - 1),
            ((W_sum / 3) * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 =
          (W_sum ^ 2 / 9) * ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M α i) ^ 2 := by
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
      have ht1 : (W_sum ^ 2 / 9) * ∑ i ∈ Finset.Icc 1 (K - 1), (sawtoothTruncDigit M α i) ^ 2 ≤
          (W_sum ^ 2 / 9) * (((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le.le (by positivity)
      have ht2 : 4 * (((K - 1 : ℕ) : ℝ) * (W_sum / 3)) ^ 2 ≤
          (W_sum ^ 2 / 9) * (4 * (K : ℝ) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hkm1_sq (sq_nonneg W_sum)
        linarith [show 4 * (((K - 1 : ℕ) : ℝ) * (W_sum / 3)) ^ 2 =
          (4 / 9) * (W_sum ^ 2 * ((K - 1 : ℕ) : ℝ) ^ 2) by ring,
          show (W_sum ^ 2 / 9) * (4 * (K : ℝ) ^ 2) = (4 / 9) * (W_sum ^ 2 * (K : ℝ) ^ 2) by ring]
      have ht3 : ((B ^ 3 : ℕ) : ℝ) * (K : ℝ) ^ 2 + 4 * (K : ℝ) ^ 2 ≤
          9 * (((B ^ 4 : ℕ) : ℝ) * (K : ℝ) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hB34 (sq_nonneg (K : ℝ))
        linarith
      have ht4 := mul_le_mul_of_nonneg_left ht3 (show 0 ≤ W_sum ^ 2 / 9 by positivity)
      linarith
    set Z_fn : ℕ → ℝ := fun N' ↦ ∑ ℓ ∈ Finset.range (K - 1), U_tot ℓ (ostrowskiDigit α N' ℓ)
    have hZ_l2 : ∑ N' ∈ Finset.range (convDen α (K - 1)), (Z_fn N') ^ 2 ≤
        (convDen α (K - 1) : ℝ) * (W_sum ^ 2 * ((B ^ 4 : ℕ) : ℝ) * (K : ℝ) ^ 2) :=
      hsq_orth.trans (mul_le_mul_of_nonneg_left ha_sq_sum (Nat.cast_nonneg _))
    by_cases hW0 : W_sum = 0
    · have hw0 : ∀ j : Fin ν, w j = 0 := fun j ↦ by
        have hle : |w j| ≤ W_sum :=
          Finset.single_le_sum (f := fun k ↦ |w k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        exact abs_eq_zero.mp (le_antisymm (hle.trans_eq hW0) (abs_nonneg _))
      refine ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; positivity, fun N' _ {b} _ ↦ ?_⟩
      simp [hw0, hW0]
    · have hW_pos : 0 < W_sum := lt_of_le_of_ne hW_nn (Ne.symm hW0)
      have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
      let L_thr : ℝ := W_sum * ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) / Real.sqrt ε
      have hL_pos : 0 < L_thr := by dsimp only [L_thr]; positivity
      let BadN' : Finset ℕ :=
        (Finset.range (convDen α (K - 1))).filter fun N' ↦ L_thr ≤ |Z_fn N'|
      have hcard_bad := card_filter_abs_ge_le_of_sum_sq hL_pos hZ_l2
      have hratio_eq : (convDen α (K - 1) : ℝ) *
          (W_sum ^ 2 * ((B ^ 4 : ℕ) : ℝ) * (K : ℝ) ^ 2) / L_thr ^ 2 =
          ε * (convDen α (K - 1) : ℝ) := by
        dsimp only [L_thr]
        rw [div_pow, Real.sq_sqrt hε0.le]
        have hB24 : ((B ^ 4 : ℕ) : ℝ) = ((B ^ 2 : ℕ) : ℝ) ^ 2 := by push_cast; ring
        have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hB2_ne : ((B ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos hB).ne'
        rw [hB24]; field_simp [hW_pos.ne', hB2_ne, hK_ne, hε0.ne']
      rw [hratio_eq] at hcard_bad
      refine ⟨BadN', hcard_bad, fun N' hN' {b} hb ↦ ?_⟩
      obtain ⟨hN'_range, hnBadN'⟩ := Finset.mem_sdiff.mp hN'
      have hN'_lt : N' < convDen α (K - 1) := Finset.mem_range.mp hN'_range
      have hZ_lt : |Z_fn N'| < L_thr := not_le.mp fun hge ↦
        hnBadN' (Finset.mem_filter.mpr ⟨hN'_range, hge⟩)
      rw [periodicBirkhoffSum_fin_sum Finset.univ w (fun j ↦ shiftedSawtooth (x_pts j : ℝ))
        (fun _ _ ↦ integrableOn_shiftedSawtooth_Ico _)]
      have hsum_Z : Z_fn N' = ∑ j : Fin ν, w j *
          (∑ ℓ ∈ Finset.range (K - 1),
            sawtoothOstrowskiZeroMean (x_pts j : ℝ) α ℓ (ostrowskiDigit α N' ℓ)) := by
        dsimp only [Z_fn, U_tot]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      let D_tot : ℝ := ∑ j : Fin ν, w j *
        (∑ ℓ ∈ Finset.range (K - 1),
          (-1 : ℝ) ^ (ℓ + 1) * (1 / 2) * perBernoulli2 ((convDen α ℓ : ℝ) * (x_pts j : ℝ)) *
            (cfPartQuotNat α (ℓ + 1) : ℝ))
      have hdet : |(∑ j : Fin ν, w j * periodicBirkhoffSum (shiftedSawtooth (x_pts j : ℝ)) α
            (((b * convDen α (K - 1) : ℕ) : ℝ) * α) N') - (Z_fn N' + D_tot)| ≤
          W_sum * 47 * (K : ℝ) := by
        rw [hsum_Z, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (s := Finset.univ)
          (g := fun (j : Fin ν) ↦ |w j| * (47 * (K : ℝ))) fun j _ ↦ ?_).trans ?_
        · rw [← mul_add, ← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_shiftedSawtooth_ostrowski_rem_sub_le hα (x_pts j : ℝ) hK hb hN'_lt) (abs_nonneg _)
        · rw [← Finset.sum_mul]; dsimp only [W_sum]; ring_nf; exact le_rfl
      have hD_bd : |D_tot| ≤ W_sum * ((B ^ 2 : ℕ) : ℝ) * (K : ℝ) := by
        dsimp only [D_tot]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (s := Finset.univ)
          (g := fun (j : Fin ν) ↦ |w j| * (((B ^ 2 : ℕ) : ℝ) * (K : ℝ))) fun j _ ↦ ?_).trans ?_
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdrift_true j) (abs_nonneg _)
        · rw [← Finset.sum_mul]; dsimp only [W_sum]; ring_nf; exact le_rfl
      have hsqε_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
      have hB2_div : ((B ^ 2 : ℕ) : ℝ) ≤ ((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε :=
        (le_div_iff₀ hsqε_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (B ^ 2)])
      have htri1 := abs_sub_le
        (∑ j : Fin ν, w j * periodicBirkhoffSum (shiftedSawtooth (x_pts j : ℝ)) α
          (((b * convDen α (K - 1) : ℕ) : ℝ) * α) N')
        (Z_fn N' + D_tot) 0
      rw [sub_zero, sub_zero] at htri1
      have htri2 := abs_add_le (Z_fn N') D_tot
      have hL_eq : L_thr = W_sum * (((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) := by
        dsimp only [L_thr]; ring
      rw [hL_eq] at hZ_lt
      have hmul_b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB2_div hW_pos.le) (Nat.cast_nonneg (α := ℝ) K)
      have hexp : W_sum * 47 * (K : ℝ) +
            2 * (W_sum * (((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ)) ≤
          W_sum * (48 + 2 * ((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) := by
        have hWK_nn : 0 ≤ W_sum * (K : ℝ) := by positivity
        linarith [show W_sum * (48 + 2 * ((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ) -
          (W_sum * 47 * (K : ℝ) + 2 * (W_sum * (((B ^ 2 : ℕ) : ℝ) / Real.sqrt ε) * (K : ℝ))) =
          W_sum * (K : ℝ) by ring]
      linarith

end PrefixBadSets

/-! ### 2. Unconditional Sawtooth Upper-Density Engines -/

section UnconditionalSawtoothDensityEngines

private lemma ae_restrict_Ico_irrational_combo :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
  refine ae_restrict_of_ae ?_; rw [ae_iff]
  have hset : {a : ℝ | ¬ Irrational a} = Set.range ((↑) : ℚ → ℝ) := by ext a; simp [Irrational]
  rw [hset]; exact (Set.countable_range _).measure_zero volume

private lemma exists_strictMono_mem_of_infinite_combo {S : Set ℕ} (hS : S.Infinite) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, k j ∈ S := by
  have hex : ∀ n : ℕ, ∃ m ∈ S, n < m := fun n ↦ by
    obtain ⟨m, hm_ge, hmS⟩ :=
      Filter.frequently_atTop.mp (Nat.frequently_atTop_iff_infinite.mpr hS) (n + 1)
    exact ⟨m, hmS, by omega⟩
  let k : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev ↦ (hex prev).choose)
  refine ⟨k, strictMono_nat_of_lt_succ fun j ↦ (hex (k j)).choose_spec.2, fun j ↦ ?_⟩
  cases j with
  | zero => exact (hex 0).choose_spec.1
  | succ j => exact (hex (k j)).choose_spec.1

/-- **Quantitative closed-window upper-density engine for rational-sawtooth models**: if `f` at
phase `q_phase` is within `O_α(1)` of `g_saw = ∑ j : Fin ν, w_j * shiftedSawtooth (x_pts j)`, and
`g_saw` satisfies `d_slope * a_K - C₀ ≤ S_{b q_{K-1}}(g_saw, α, 0)` on the Ostrowski window
`c' * a_K ≤ b ≤ c * a_K` along residue classes `K ≡ α_mod [MOD β_mod]` and
`q_{K-1} ≡ γ_mod [MOD δ_mod]`, then for EVERY monotone positive `ψ` with
`¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))` and every `ε ∈ (0, 1)`, the exceedance set has upper
natural density at least `((c - c') / c) * (1 - ε)` almost everywhere on `[0, 1)`. -/
theorem ae_restrict_Ico_sawtooth_closedWindow_density_ge {f : ℝ → ℝ} (q_phase : ℝ)
    {ν : ℕ} (x_pts : Fin ν → ℚ) (w : Fin ν → ℝ)
    (hae_diff : ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ N : ℕ,
        |periodicBirkhoffSum f α q_phase N -
          periodicBirkhoffSum
            (fun t ↦ ∑ j : Fin ν, w j * shiftedSawtooth (x_pts j : ℝ) t) α 0 N| ≤ C_α)
    {c' c d_slope C₀ : ℝ} (hc'_pos : 0 < c') (hcc' : c' < c) (hc_lt1 : c < 1)
    (hd_pos : 0 < d_slope) (_hC₀_nn : 0 ≤ C₀) (A_min : ℕ)
    {α_mod β_mod γ_mod δ_mod : ℕ} (hβ1 : 1 ≤ β_mod) (hδ1 : 1 ≤ δ_mod)
    (hαm : α_mod < β_mod) (hγm : γ_mod < δ_mod)
    (hblk : ∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K → A_min ≤ cfPartQuotNat α K →
      K % β_mod = α_mod → convDen α (K - 1) % δ_mod = γ_mod →
      c' * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
      d_slope * (cfPartQuotNat α K : ℝ) - C₀ ≤
        periodicBirkhoffSum
          (fun t ↦ ∑ j : Fin ν, w j * shiftedSawtooth (x_pts j : ℝ) t)
          α 0 (b * convDen α (K - 1)))
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ((c - c') / c) * (1 - ε) ≤ upperNaturalDensity
        (birkhoffPosGeSet f α q_phase (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico
  have hc_pos : 0 < c := hc'_pos.trans hcc'
  let g_saw : ℝ → ℝ := fun t ↦ ∑ j : Fin ν, w j * shiftedSawtooth (x_pts j : ℝ) t
  obtain ⟨C_bad, hC_bad_pos, Bad, hBad_meas, hBad_prob, hBad_rem⟩ :=
    exists_badSawtoothComboSet_bounds x_pts
  let C₁ : ℝ := 2 / d_slope
  have hC₁_pos : 0 < C₁ := div_pos two_pos hd_pos
  let C₂ : ℝ := GenContFract.khintchineLevyConst + 3
  have hC₂_pos : 0 < C₂ := by
    dsimp only [C₂]; linarith [GenContFract.khintchineLevyConst_pos]
  let φ₀ : ℕ → ℝ := fun K ↦ if K = 0 then 0 else C₁ * ψ (C₂ * (K : ℝ))
  have hφ₀_nn : ∀ k, 0 ≤ φ₀ k := fun k ↦ by
    rcases k with _ | k
    · simp [φ₀]
    · simp only [φ₀, Nat.succ_ne_zero, ↓reduceIte]
      exact mul_nonneg hC₁_pos.le (hψ_pos _ (by positivity)).le
  have hφ₀_mono : Monotone φ₀ := fun i j hij ↦ by
    rcases i with _ | i <;> rcases j with _ | j
    · simp [φ₀]
    · exact hφ₀_nn (j + 1)
    · omega
    · simp only [φ₀, Nat.succ_ne_zero, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (hψ_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hC₂_pos.le)) hC₁_pos.le
  have hφ₀_div : ¬ Summable (fun k : ℕ ↦ 1 / φ₀ (k + 1)) := by
    simpa only [φ₀, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one] using
      not_summable_inv_comp_mul_of_monotone hψ_mono hψ_pos hψ_div hC₁_pos hC₂_pos
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hη0 : ∀ n, 0 < η n := fun n ↦ by dsimp only [η]; positivity
  have hη1 : ∀ n, η n ≤ 1 / 2 := fun n ↦ by
    dsimp only [η]
    exact one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let B_seq : ℕ → ℕ := fun n ↦
    Nat.ceil (C_bad * 208 * ((max 2 δ_mod : ℕ) : ℝ) ^ 2 / η n) + 1
  have hB_pos : ∀ n, 1 ≤ B_seq n := fun n ↦ Nat.succ_pos _
  let W_rem : ℕ → ℝ := fun n ↦
    (∑ j : Fin ν, |w j|) * (48 + 2 * (((B_seq n) ^ 2 : ℕ) : ℝ) / Real.sqrt ε)
  have hW_nn : ∀ n, 0 ≤ W_rem n := fun n ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  let M_lin : ℕ → ℝ := fun n ↦ 2 * (W_rem n + 1) / d_slope
  have hM_pos : ∀ n, 0 < M_lin n := fun n ↦ div_pos (by linarith [hW_nn n]) hd_pos
  let g_seq : ℕ → ℕ → ℝ := fun n k ↦
    if k = 0 then 0 else max (φ₀ k) (M_lin n * (k : ℝ))
  have h_avoid : ∀ n : ℕ, ∃ S : Set ℝ, MeasurableSet S ∧
      (1 - η n) ^ 2 ≤ P.real S ∧
      ∀ᵐ α ∂P, α ∈ S →
        {K : ℕ | 1 ≤ K ∧ K % β_mod = α_mod ∧ convDen α (K - 1) % δ_mod = γ_mod ∧
          g_seq n K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
          ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
            2 * (K : ℝ) * Real.log (K : ℝ) ∧ α ∉ Bad (B_seq n) K}.Infinite := fun n ↦ by
    obtain ⟨hg_mono, hg_nn, hg_div⟩ :=
      not_summable_max_linear hφ₀_mono hφ₀_nn hφ₀_div (hM_pos n)
    refine ae_restrict_Ico_infinite_mod_avoidBad hg_mono hg_nn hg_div hβ1 hδ1 hαm hγm
      (hη0 n) (hη1 n) (hBad_meas (B_seq n)) ⟨0, fun K _ ↦ ?_⟩
    have hBn_ge : C_bad * 208 * ((max 2 δ_mod : ℕ) : ℝ) ^ 2 / η n ≤ (B_seq n : ℝ) := by
      dsimp only [B_seq]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    have hden_pos : 0 < 208 * ((max 2 δ_mod : ℕ) : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ ((max 2 δ_mod : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 δ_mod
      positivity
    calc gaussMeasure.real (Bad (B_seq n) K)
        ≤ C_bad / (B_seq n : ℝ) := hBad_prob (hB_pos n) K
      _ ≤ C_bad / (C_bad * 208 * ((max 2 δ_mod : ℕ) : ℝ) ^ 2 / η n) :=
          div_le_div_of_nonneg_left hC_bad_pos.le (div_pos (by positivity) (hη0 n)) hBn_ge
      _ = η n / (208 * ((max 2 δ_mod : ℕ) : ℝ) ^ 2) := by
          field_simp [hC_bad_pos.ne', (hη0 n).ne', hden_pos.ne']
  let S_n : ℕ → Set ℝ := fun n ↦ (h_avoid n).choose
  have hSn_meas : ∀ n, MeasurableSet (S_n n) := fun n ↦ (h_avoid n).choose_spec.1
  have hSn_prob : ∀ n, (1 - η n) ^ 2 ≤ P.real (S_n n) := fun n ↦ (h_avoid n).choose_spec.2.1
  have hae_Sn : ∀ᵐ α ∂P, ∀ n : ℕ, α ∈ S_n n →
      {K : ℕ | 1 ≤ K ∧ K % β_mod = α_mod ∧ convDen α (K - 1) % δ_mod = γ_mod ∧
        g_seq n K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
        ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
          2 * (K : ℝ) * Real.log (K : ℝ) ∧ α ∉ Bad (B_seq n) K}.Infinite :=
    MeasureTheory.ae_all_iff.mpr fun n ↦ (h_avoid n).choose_spec.2.2
  have hc_lim : Tendsto (fun n : ℕ ↦ (1 - η n) ^ 2) atTop (𝓝 1) := by
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      dsimp only [η]
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - η n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hη_lim
    simpa using h1.pow 2
  let R : ℝ → Prop := fun α ↦ α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
    Tendsto (fun k : ℕ ↦ Real.log (convDen α k : ℝ) / (k : ℝ)) atTop
      (𝓝 GenContFract.khintchineLevyConst) ∧
    (∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ N : ℕ,
      |periodicBirkhoffSum f α q_phase N - periodicBirkhoffSum g_saw α 0 N| ≤ C_α) ∧
    (∀ n : ℕ, α ∈ S_n n →
      {K : ℕ | 1 ≤ K ∧ K % β_mod = α_mod ∧ convDen α (K - 1) % δ_mod = γ_mod ∧
        g_seq n K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
        ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
          2 * (K : ℝ) * Real.log (K : ℝ) ∧ α ∉ Bad (B_seq n) K}.Infinite)
  have hR_ae : ∀ᵐ α ∂P, R α := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_Ico_irrational_combo,
      GenContFract.ae_restrict_Ico_tendsto_log_convDen_div, hae_diff, hae_Sn]
      with α h01 hirr hkl hdiff hsn
    exact ⟨h01, hirr, hkl, hdiff, hsn⟩
  refine ae_of_measurable_subset_lim_one hR_ae hSn_meas hc_lim hSn_prob fun n α hR hαSn ↦ ?_
  obtain ⟨hα01, hα, hkl, ⟨C_α, hC_α_nn, hC_α⟩, hsn_all⟩ := hR
  have hkl_ev : ∀ᶠ k : ℕ in atTop,
      Real.log (convDen α k : ℝ) ≤ (GenContFract.khintchineLevyConst + 1) * (k : ℝ) := by
    filter_upwards [hkl.eventually
      (gt_mem_nhds (lt_add_one GenContFract.khintchineLevyConst)), eventually_ge_atTop 1]
      with k hk hk1
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hk1)).mp hk).le
  obtain ⟨k_KL, hk_KL⟩ := eventually_atTop.mp hkl_ev
  obtain ⟨k, hk_mono, hk_mem⟩ := exists_strictMono_mem_of_infinite_combo (hsn_all n hαSn)
  have hk_top : Tendsto k atTop atTop := hk_mono.tendsto_atTop
  let A : ℕ → ℝ := fun j ↦ (cfPartQuotNat α (k j) : ℝ)
  let q_j : ℕ → ℕ := fun j ↦ convDen α (k j - 1)
  let M_win : ℕ → ℕ := fun j ↦ Nat.floor (c * A j * (q_j j : ℝ))
  have hA_lin : ∀ j, M_lin n * (k j : ℝ) < A j := fun j ↦ by
    have hk1 := (hk_mem j).1
    have hlt := (hk_mem j).2.2.2.1
    dsimp only [g_seq] at hlt
    rw [ite_eq_right (by omega)] at hlt
    exact (le_max_right _ _).trans_lt hlt
  have hA_ψ : ∀ j, C₁ * ψ (C₂ * (k j : ℝ)) < A j := fun j ↦ by
    have hk1 := (hk_mem j).1
    have hlt := (hk_mem j).2.2.2.1
    dsimp only [g_seq, φ₀] at hlt
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hlt
    exact (le_max_left _ _).trans_lt hlt
  have hA_top : Tendsto A atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun j ↦ (hA_lin j).le)
      (Tendsto.const_mul_atTop (hM_pos n) (tendsto_natCast_atTop_atTop.comp hk_top))
  have hM_top : Tendsto M_win atTop atTop := by
    rw [tendsto_atTop_atTop]; intro R_tgt
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hA_top.eventually_ge_atTop (((R_tgt : ℝ) + 1) / c))
    refine ⟨J₀, fun j hj ↦ Nat.le_floor ?_⟩
    have hq1 : (1 : ℝ) ≤ (q_j j : ℝ) := Nat.one_le_cast.mpr (one_le_convDen hα (k j - 1))
    have ha1 : (R_tgt : ℝ) + 1 ≤ c * A j := by
      have := (div_le_iff₀ hc_pos).mp (hJ₀ j hj); linarith
    nlinarith
  have hex_rem : ∀ j, ∃ BadN' : Finset ℕ,
      (BadN'.card : ℝ) ≤ ε * (q_j j : ℝ) ∧
      ∀ N' ∈ Finset.range (q_j j) \ BadN', ∀ {b : ℕ}, b ≤ cfPartQuotNat α (k j) →
        |periodicBirkhoffSum g_saw α (((b * q_j j : ℕ) : ℝ) * α) N'| ≤
          W_rem n * (k j : ℝ) := fun j ↦ by
    obtain ⟨hk1, _, _, _, _, _, hnBad⟩ := hk_mem j
    exact hBad_rem w (hB_pos n) hk1 hα01 hα hnBad hε0 hε1.le
  let BadN' : ℕ → Finset ℕ := fun j ↦ (hex_rem j).choose
  have hBadN'_card : ∀ j, ((BadN' j).card : ℝ) ≤ ε * (q_j j : ℝ) :=
    fun j ↦ (hex_rem j).choose_spec.1
  have hBadN'_rem : ∀ j, ∀ N' ∈ Finset.range (q_j j) \ BadN' j,
      ∀ {b : ℕ}, b ≤ cfPartQuotNat α (k j) →
        |periodicBirkhoffSum g_saw α (((b * q_j j : ℕ) : ℝ) * α) N'| ≤
          W_rem n * (k j : ℝ) :=
    fun j ↦ (hex_rem j).choose_spec.2
  obtain ⟨J_A, hJ_A⟩ := eventually_atTop.mp (hA_top.eventually_ge_atTop (max (1 / c) (A_min : ℝ)))
  have hex_win : ∀ j, ∃ B : Finset ℕ,
      (j ≥ J_A → B ⊆ Finset.Icc 1 (M_win j) ∧
        (∀ N ∈ B, 1 ≤ N ∧ N ≤ M_win j ∧ q_j j ≤ N ∧
          c' * A j ≤ ((N / q_j j : ℕ) : ℝ) ∧ ((N / q_j j : ℕ) : ℝ) ≤ c * A j ∧
          N % q_j j ∈ Finset.range (q_j j) \ BadN' j) ∧
        ((c - c') / c - 3 / (c * A j)) * (1 - ε) ≤ (B.card : ℝ) / (M_win j : ℝ)) := fun j ↦ by
    by_cases hj : J_A ≤ j
    · have h1c : 1 / c ≤ A j := (le_max_left _ _).trans (hJ_A j hj)
      obtain ⟨_, B, hsub, hprop, hcard⟩ := ostrowskiClosedWindow_avoidBad_card_div_ge
        hc'_pos.le hcc' h1c (one_le_convDen hα (k j - 1)) (BadN' j) hε0.le hε1.le (hBadN'_card j)
      exact ⟨B, fun _ ↦ ⟨hsub, hprop, hcard⟩⟩
    · exact ⟨∅, fun hge ↦ absurd hge hj⟩
  let B_win : ℕ → Finset ℕ := fun j ↦ (hex_win j).choose
  have hB_card : ∀ᶠ j in atTop,
      ((c - c') / c - 3 / (c * A j)) * (1 - ε) ≤ ((B_win j).card : ℝ) / (M_win j : ℝ) := by
    filter_upwards [eventually_ge_atTop J_A] with j hj
    exact ((hex_win j).choose_spec hj).2.2
  have hL_lim : Tendsto (fun j ↦ ((c - c') / c - 3 / (c * A j)) * (1 - ε)) atTop
      (𝓝 (((c - c') / c) * (1 - ε))) := by
    have h0 : Tendsto (fun j ↦ 3 / (c * A j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc_pos hA_top)
    simpa only [sub_zero] using (tendsto_const_nhds.sub h0).mul_const (1 - ε)
  have hB_sub : ∀ᶠ j in atTop, ∀ N ∈ B_win j, N ∈ Set.Icc 1 (M_win j) ∧
      N ∈ birkhoffPosGeSet f α q_phase (fun N ↦ ψ (Real.log (N : ℝ))) := by
    let K_min : ℕ := max (max 3 (k_KL + 1)) (Nat.ceil (C₀ + C_α) + 1)
    filter_upwards [eventually_ge_atTop J_A, hk_top.eventually_ge_atTop K_min]
      with j hj_JA hj_K N hN
    obtain ⟨_, hprop, _⟩ := (hex_win j).choose_spec hj_JA
    obtain ⟨hN1, hNM, hqN, hb_lo, hb_hi, hN'_good⟩ := hprop N hN
    refine ⟨⟨hN1, hNM⟩, hN1, ?_⟩
    set K : ℕ := k j
    have hk_kl_le : k_KL ≤ K - 1 := by
      have : k_KL + 1 ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hj_K
      omega
    have hK_const : C₀ + C_α ≤ (K : ℝ) := by
      have hnat : Nat.ceil (C₀ + C_α) + 1 ≤ K := (le_max_right _ _).trans hj_K
      exact (Nat.le_ceil _).trans ((by exact_mod_cast hnat : (Nat.ceil (C₀ + C_α) : ℝ) + 1 ≤ K)
        |>.trans' (by linarith))
    obtain ⟨hk1, hk_mod, hq_mod, _, ha_sq, _, _⟩ := hk_mem j
    have hAmin_le : A_min ≤ cfPartQuotNat α K :=
      Nat.cast_le.mp ((le_max_right _ _).trans (hJ_A j hj_JA))
    set qm : ℕ := q_j j
    set b : ℕ := N / qm
    set N' : ℕ := N % qm
    have hN_split : N = b * qm + N' := by
      have h := (Nat.div_add_mod N qm).symm; rwa [mul_comm] at h
    have hb_le_aK : b ≤ cfPartQuotNat α K := by
      have haK_nn : (0 : ℝ) ≤ (cfPartQuotNat α K : ℝ) := Nat.cast_nonneg _
      have hb_le_R : (b : ℝ) ≤ (cfPartQuotNat α K : ℝ) :=
        hb_hi.trans ((mul_le_mul_of_nonneg_right hc_lt1.le haK_nn).trans_eq (one_mul _))
      exact Nat.cast_le.mp hb_le_R
    have hS_blk := hblk hα hk1 hAmin_le hk_mod hq_mod hb_lo hb_hi
    have hS_rem := hBadN'_rem j N' hN'_good hb_le_aK
    have hS_add : periodicBirkhoffSum g_saw α 0 N =
        periodicBirkhoffSum g_saw α 0 (b * qm) +
          periodicBirkhoffSum g_saw α (((b * qm : ℕ) : ℝ) * α) N' := by
      conv_lhs => rw [hN_split]
      simpa only [zero_add] using periodicBirkhoffSum_add g_saw α 0 (b * qm) N'
    have hdiff_f := (abs_le.mp (hC_α N)).1
    have hrem_lo := (abs_le.mp hS_rem).1
    have hlog_le : Real.log (N : ℝ) ≤ C₂ * (K : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hk1
      have hqm_pos : (0 : ℝ) < (qm : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα (K - 1))
      have haK_sqR : (cfPartQuotNat α K : ℝ) ≤ (K : ℝ) ^ 2 := by
        have : (cfPartQuotNat α K : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr ha_sq.le
        simpa [Nat.cast_pow] using this
      have hN_ub : (N : ℝ) ≤ (K : ℝ) ^ 2 * (qm : ℝ) := by
        calc (N : ℝ) ≤ (M_win j : ℝ) := Nat.cast_le.mpr hNM
          _ ≤ c * (cfPartQuotNat α K : ℝ) * (qm : ℝ) := Nat.floor_le (by positivity)
          _ ≤ 1 * (K : ℝ) ^ 2 * (qm : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hc_lt1.le haK_sqR (Nat.cast_nonneg _) zero_le_one) hqm_pos.le
          _ = (K : ℝ) ^ 2 * (qm : ℝ) := by ring
      have hlp : Real.log (N : ℝ) ≤ 2 * Real.log (K : ℝ) + Real.log (qm : ℝ) := by
        calc Real.log (N : ℝ)
            ≤ Real.log ((K : ℝ) ^ 2 * (qm : ℝ)) := Real.log_le_log hN_pos hN_ub
          _ = Real.log ((K : ℝ) ^ 2) + Real.log (qm : ℝ) :=
              Real.log_mul (pow_pos hK_pos 2).ne' hqm_pos.ne'
          _ = 2 * Real.log (K : ℝ) + Real.log (qm : ℝ) := by rw [Real.log_pow, Nat.cast_two]
      have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) :=
        (Real.log_le_sub_one_of_pos hK_pos).trans (by linarith)
      have hkm1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
      have hkl_qm : Real.log (qm : ℝ) ≤ (GenContFract.khintchineLevyConst + 1) * (K : ℝ) :=
        (hk_KL (K - 1) hk_kl_le).trans (mul_le_mul_of_nonneg_left hkm1_le
          (by linarith [GenContFract.khintchineLevyConst_pos]))
      dsimp only [C₂]; linarith
    have hψ_le : ψ (Real.log (N : ℝ)) ≤ ψ (C₂ * (K : ℝ)) := hψ_mono hlog_le
    have half1 : ψ (C₂ * (K : ℝ)) ≤ (1 / 2) * d_slope * A j := by
      have h1 := mul_le_mul_of_nonneg_left (hA_ψ j).le (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
        hd_pos).le
      have h2 : (1 / 2 : ℝ) * d_slope * (C₁ * ψ (C₂ * (K : ℝ))) = ψ (C₂ * (K : ℝ)) := by
        dsimp only [C₁]; field_simp [hd_pos.ne']
      linarith
    have half2 : (W_rem n + 1) * (K : ℝ) ≤ (1 / 2) * d_slope * A j := by
      have h1 := mul_le_mul_of_nonneg_left (hA_lin j).le
        (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hd_pos).le
      have h2 : (1 / 2 : ℝ) * d_slope * (M_lin n * (K : ℝ)) = (W_rem n + 1) * (K : ℝ) := by
        dsimp only [M_lin]; field_simp [hd_pos.ne']
      linarith
    linarith
  exact le_upperNaturalDensity_of_card_filter_subseq hM_top hB_sub hL_lim hB_card

/-- **Unconditional upper-density-`1` engine for rational-sawtooth models**: requires ONLY
`Monotone ψ`, `∀ u > 0, 0 < ψ u`, and `¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))`. -/
theorem ae_restrict_Ico_posGe_eq_one_of_sawtooth_block {f : ℝ → ℝ} (q_phase : ℝ)
    {ν : ℕ} (x_pts : Fin ν → ℚ) (w : Fin ν → ℝ)
    (hae_diff : ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ N : ℕ,
        |periodicBirkhoffSum f α q_phase N -
          periodicBirkhoffSum
            (fun t ↦ ∑ j : Fin ν, w j * shiftedSawtooth (x_pts j : ℝ) t) α 0 N| ≤ C_α)
    {c c₀ C₀ : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1) (hc₀_pos : 0 < c₀) (hC₀_nn : 0 ≤ C₀)
    {α_mod β_mod γ_mod δ_mod : ℕ} (hβ1 : 1 ≤ β_mod) (hδ1 : 1 ≤ δ_mod)
    (hαm : α_mod < β_mod) (hγm : γ_mod < δ_mod)
    (hblk : ∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K →
      K % β_mod = α_mod → convDen α (K - 1) % δ_mod = γ_mod →
      (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
      (b : ℝ) * c₀ - C₀ ≤
        periodicBirkhoffSum
          (fun t ↦ ∑ j : Fin ν, w j * shiftedSawtooth (x_pts j : ℝ) t)
          α 0 (b * convDen α (K - 1)))
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α q_phase (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  have hae_m : ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ∀ m : ℕ,
      (1 - 1 / (2 * ((m : ℝ) + 2))) ^ 2 ≤ upperNaturalDensity
        (birkhoffPosGeSet f α q_phase (fun N ↦ ψ (Real.log (N : ℝ)))) := by
    rw [MeasureTheory.ae_all_iff]
    intro m
    let ε_m : ℝ := 1 / (2 * ((m : ℝ) + 2))
    let c'_m : ℝ := c * ε_m
    have hε0 : 0 < ε_m := by dsimp only [ε_m]; positivity
    have hε1 : ε_m < 1 := by
      dsimp only [ε_m]
      exact div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hc'_pos : 0 < c'_m := mul_pos hc_pos hε0
    have hcc' : c'_m < c := by dsimp only [c'_m]; nlinarith
    have hratio : ((c - c'_m) / c) * (1 - ε_m) = (1 - ε_m) ^ 2 := by
      dsimp only [c'_m]; field_simp [hc_pos.ne']
    rw [← hratio]
    exact ae_restrict_Ico_sawtooth_closedWindow_density_ge q_phase x_pts w hae_diff
      hc'_pos hcc' hc_lt1 (mul_pos hc'_pos hc₀_pos) hC₀_nn 0 hβ1 hδ1 hαm hγm
      (fun {α} hα {K b} hk1 _ hkm hqm hblo hbhi ↦ by
        have hmul : (c'_m * c₀) * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) * c₀ := by
          have := mul_le_mul_of_nonneg_right hblo hc₀_pos.le
          linarith
        exact (sub_le_sub_right hmul C₀).trans (hblk hα hk1 hkm hqm hbhi))
      hψ_mono hψ_pos hψ_div hε0 hε1
  filter_upwards [hae_m] with α hα
  refine upperNaturalDensity_eq_one_of_forall_one_sub_le fun δ hδ ↦ ?_
  let m : ℕ := Nat.ceil (1 / δ)
  have hm_lt : 1 / ((m : ℝ) + 2) < δ := by
    have h1 : 1 / δ < (m : ℝ) + 2 := (Nat.le_ceil (1 / δ)).trans_lt (by linarith)
    exact (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp h1)
  have hsq : 1 - 1 / ((m : ℝ) + 2) ≤ (1 - 1 / (2 * ((m : ℝ) + 2))) ^ 2 := by
    set t : ℝ := 1 / (2 * ((m : ℝ) + 2))
    have ht : 1 / ((m : ℝ) + 2) = 2 * t := by dsimp only [t]; field_simp
    rw [ht]; nlinarith [sq_nonneg t]
  exact (by linarith : 1 - δ ≤ 1 - 1 / ((m : ℝ) + 2)).trans (hsq.trans (hα m))

/-- **Unconditional positive-upper-density engine for rational-sawtooth models**: requires ONLY
`Monotone ψ`, `∀ u > 0, 0 < ψ u`, and `¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))`. -/
theorem ae_restrict_Ico_posGe_pos_of_sawtooth_block {f : ℝ → ℝ} (q_phase : ℝ)
    {ν : ℕ} (x_pts : Fin ν → ℚ) (w : Fin ν → ℝ)
    (hae_diff : ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ N : ℕ,
        |periodicBirkhoffSum f α q_phase N -
          periodicBirkhoffSum
            (fun t ↦ ∑ j : Fin ν, w j * shiftedSawtooth (x_pts j : ℝ) t) α 0 N| ≤ C_α)
    {c' c d_slope : ℝ} (hc'_pos : 0 < c') (hcc' : c' < c) (hc_lt1 : c < 1)
    (hd_pos : 0 < d_slope) (A_min : ℕ)
    {α_mod β_mod γ_mod δ_mod : ℕ} (hβ1 : 1 ≤ β_mod) (hδ1 : 1 ≤ δ_mod)
    (hαm : α_mod < β_mod) (hγm : γ_mod < δ_mod)
    (hblk : ∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K → A_min ≤ cfPartQuotNat α K →
      K % β_mod = α_mod → convDen α (K - 1) % δ_mod = γ_mod →
      c' * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
      d_slope * (cfPartQuotNat α K : ℝ) ≤
        periodicBirkhoffSum
          (fun t ↦ ∑ j : Fin ν, w j * shiftedSawtooth (x_pts j : ℝ) t)
          α 0 (b * convDen α (K - 1)))
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α q_phase (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  have hc_pos : 0 < c := hc'_pos.trans hcc'
  have hr_pos : 0 < ((c - c') / c) * (1 - (1 / 2 : ℝ)) :=
    mul_pos (div_pos (sub_pos.mpr hcc') hc_pos) (by norm_num)
  filter_upwards [ae_restrict_Ico_sawtooth_closedWindow_density_ge q_phase x_pts w hae_diff
    hc'_pos hcc' hc_lt1 hd_pos le_rfl A_min hβ1 hδ1 hαm hγm
    (fun {_} hα {_ _} hk1 hAm hkm hqm hblo hbhi ↦
      (sub_zero _).le.trans (hblk hα hk1 hAm hkm hqm hblo hbhi))
    hψ_mono hψ_pos hψ_div (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    with α hα
  exact hr_pos.trans_le hα

end UnconditionalSawtoothDensityEngines

end Papers.arxiv_2303_15992
