module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "On optimal
   recovering high order partial derivatives of bivariate functions", arXiv:2309.05425,
   https://arxiv.org/abs/2309.05425v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05425/README.md.
-/

public import Papers.arxiv_2309_05425.GalerkinLowerBounds

import Papers.arxiv_2309_05425.UniformErrorBounds

/-!
# Counterexamples for Theorems 5.1 and 5.3 Without `r ≤ N`

Constructs explicit compiling counterexamples (`r = 5, N = 1, s = 2, μ₁ = μ₂ = 400, p = 2,
δ = 1 / 2`) demonstrating that Theorems 5.1 and 5.3 in
`arXiv:2309.05425v1` fail as stated when `1 ≤ N < r`, thereby proving necessity of the repaired
hypothesis `r ≤ N` in `le_minGalerkinRadiusC_of_le` and `le_minGalerkinRadiusL2_of_le`.

## Main declarations

* `not_th5_1_without_r_le_N`: counterexample showing Theorem 5.1 fails when
  `1 ≤ N < r`.
* `not_th5_4_without_r_le_N`: counterexample showing Theorem 5.3 fails when
  `1 ≤ N < r`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`): Section 5,
  Theorem 5.1 (`\label{Th5.1}`, L1098–1105) and Theorem 5.3 (`\label{Th5.4}`, L1165–1172),
  whose proofs implicitly assume `r ≤ N` in L999–1000 (`3N + r ≤ 4N`).

## Formalization Notes

* Logged in `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped ENNReal Nat
namespace Papers.arxiv_2309_05425

private lemma counterexample_params_ok :
    (((1 / 2 : ℝ) / cTilde 2 400) ^ (-1 / (400 + 1 / (2 : ℝ) - invExponent 2)) ≤ ((1 : ℕ) : ℝ)) ∧
      ((1 / 2 : ℝ) * (4 : ℝ) ^ (-400 : ℝ) ≤ cTilde 2 400) ∧
      ((2 : ℝ) ^ 100 * (4 : ℝ) ^ (400 : ℕ) ≤ (5 : ℝ) ^ (400 : ℕ)) := by
  have hinv : invExponent (2 : ℝ≥0∞) = 1 / 2 := by
    rw [invExponent_of_ne_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]; norm_num
  have hc_hi : cTilde 2 400 ≤ (4 : ℝ) ^ (-400 : ℝ) := by
    rw [cTilde_def]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by
      linarith : (4 : ℝ) ^ ((2 : ℝ) * 400) ≤ 1 + (4 : ℝ) ^ ((2 : ℝ) * 400))
      (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hc_lt : cTilde 2 400 < 1 / 2 := hc_hi.trans_lt (by
    rw [Real.rpow_neg (by norm_num), show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_lt_comm₀ (by positivity) (by norm_num)]
    have h4 : (2 : ℝ) < (4 : ℝ) ^ (400 : ℕ) :=
      lt_of_lt_of_le (by norm_num : (2 : ℝ) < (4 : ℝ) ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ 400))
    exact lt_of_eq_of_lt (by norm_num) h4)
  have hc_lo : (1 / 2 : ℝ) * (4 : ℝ) ^ (-400 : ℝ) ≤ cTilde 2 400 := by
    rw [cTilde_def]
    have h1_le : (1 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) * 400) := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ 800 := one_le_pow₀ (by norm_num)
      rwa [show ((2 : ℝ) * 400) = ((800 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hmul := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith : 1 + (4 : ℝ) ^ ((2 : ℝ) * 400) ≤ 4 * (4 : ℝ) ^ ((2 : ℝ) * 400))
      (by norm_num : -1 / (2 : ℝ) ≤ 0)
    refine hmul.trans_eq' ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
      show (4 : ℝ) ^ (-1 / (2 : ℝ)) = 1 / 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num]
    norm_num
  have h5_4 : (2 : ℝ) ^ 100 * (4 : ℝ) ^ (400 : ℕ) ≤ (5 : ℝ) ^ (400 : ℕ) := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ 4)
      (by norm_num : (2 : ℝ) * 4 ^ 4 ≤ 5 ^ 4) 100
    rwa [mul_pow, ← pow_mul, ← pow_mul] at hpow
  refine ⟨?_, hc_lo, h5_4⟩
  rw [hinv, Nat.cast_one]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    ((one_le_div (cTilde_pos 2 400)).mpr hc_lt.le) (by norm_num)

/-- Compiling counterexample showing Theorem 5.1 fails when `1 ≤ N < r`. -/
theorem not_th5_1_without_r_le_N :
    ∃ (r N : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ),
      1 ≤ r ∧ 1 ≤ N ∧ N < r ∧ 1 ≤ s ∧ 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁ ∧
      0 < μ₂ ∧ μ₁ - 2 * (r : ℝ) < μ₂ ∧ 1 ≤ p ∧ 0 < δ ∧ δ < 1 ∧
      (δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)) ≤ (N : ℝ) ∧
      minGalerkinRadiusC r N δ s μ₁ μ₂ p <
        ENNReal.ofReal
          ((overlineC r s μ₁ / 2) * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2)) := by
  obtain ⟨hN_thresh, hc_lo, h5_4⟩ := counterexample_params_ok
  refine ⟨5, 1, 2, 400, 400, 2, 1 / 2, by omega, by omega, by omega, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hN_thresh, ?_⟩
  have hzero_ub : minGalerkinRadiusC 5 1 (1 / 2) 2 400 400 2 ≤
      ENNReal.ofReal (8 * (5 : ℝ) ^ (-389 : ℝ)) := by
    refine (minGalerkinRadiusC_le_algoErrorC (Ω := ∅) (ψ := fun _ ↦ 0) (by simp)).trans
      (algoErrorC_le_ofReal fun f hf g hg _ _ ↦ ?_)
    rw [sub_zero]
    rcases (inSmoothnessUnitBall_iff 2 400 400 f).mp hf with ⟨hf_mem, hf_norm⟩
    have hnorm_sum := summable_norm_partialDerivTermC (r := 5) (by omega) (s := 2) (by norm_num)
      (by norm_num) (by norm_num) hf_mem
    have hg_eq : g = partialDerivC 5 f :=
      hg.unique (hasPartialDerivC_partialDerivC (by omega) (by norm_num) (by norm_num)
        (by norm_num) hf_mem)
    let u : ℕ × ℕ → ℝ := fun q ↦ ‖partialDerivTermC 5 f (q.2, q.1)‖
    have hu_sum : Summable u := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hnorm_sum
    have hrow : ∀ j : ℕ, ∑' k : ℕ, u (j, k) ≤
        4 * (5 : ℝ) ^ (-389 : ℝ) *
          (underlineNat j ^ (-799 / 2 : ℝ) * smoothnessSlice 2 400 400 f j) := fun j ↦ by
      obtain ⟨ht_sum, ht_le⟩ := tsum_tail_flCoeff_mul_rpow_le (r := 6) (s := 2) (μ₁ := 400)
        (μ₂ := 400) (by norm_num) (by norm_num) hf_mem j (M := 5) (by omega)
      have hexp6 : 2 * ((6 : ℕ) : ℝ) - 3 / 2 = (21 / 2 : ℝ) := by norm_num
      have hexp5 : ((5 : ℕ) : ℝ) ^ (-(400 - 2 * ((6 : ℕ) : ℝ) + 1 / (2 : ℝ) + 1 / 2)) =
          (5 : ℝ) ^ (-389 : ℝ) := by norm_num
      simp_rw [hexp6] at ht_sum ht_le
      rw [hexp5] at ht_le
      have hterm : ∀ k : ℕ, u (j, k) ≤ 2 * underlineNat j ^ (1 / 2 : ℝ) *
          (if 5 ≤ k then |flCoeff f k j| * (k : ℝ) ^ (21 / 2 : ℝ) else 0) := fun k ↦ by
        dsimp only [u]; rw [partialDerivTermC_def]; dsimp only; split_ifs with hk
        · rw [norm_smul, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_left (norm_legendreDerivTensorC_le (by omega) k j)
            (abs_nonneg _)).trans_eq ?_
          rw [show (21 / 2 : ℝ) = 2 * ((5 : ℕ) : ℝ) + 1 / 2 by norm_num]; ring
        · rw [norm_zero, mul_zero]
      have hsum_dom := ht_sum.mul_left (2 * underlineNat j ^ (1 / 2 : ℝ))
      refine ((hu_sum.prod_factor j).tsum_le_tsum hterm hsum_dom |>.trans_eq tsum_mul_left).trans
        ((mul_le_mul_of_nonneg_left ht_le
          (mul_nonneg zero_le_two (underlineNat_rpow_nonneg j _))).trans ?_)
      have htc : tailHolderConst 6 2 400 ≤ 2 :=
        tailHolderConst_le_two (r := 6) (s := 2) (μ₁ := 400) (by norm_num) (by norm_num)
      have hj_exp : underlineNat j ^ (1 / 2 : ℝ) * underlineNat j ^ (-400 : ℝ) =
          underlineNat j ^ (-799 / 2 : ℝ) := by
        rw [← Real.rpow_add (underlineNat_pos j)]; congr 1; norm_num
      have hmid : tailHolderConst 6 2 400 * underlineNat j ^ (-400 : ℝ) *
            smoothnessSlice 2 400 400 f j * (5 : ℝ) ^ (-389 : ℝ) ≤
          2 * underlineNat j ^ (-400 : ℝ) *
            smoothnessSlice 2 400 400 f j * (5 : ℝ) ^ (-389 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right htc (underlineNat_rpow_nonneg j _))
          (smoothnessSlice_nonneg _ _ _ _ _)) (Real.rpow_nonneg (by norm_num) _)
      exact (mul_le_mul_of_nonneg_left hmid
        (mul_nonneg zero_le_two (underlineNat_rpow_nonneg j _))).trans_eq
        (by rw [← hj_exp]; ring)
    have ha_sum : Summable fun j : ℕ ↦ (underlineNat j ^ (-799 / 2 : ℝ)) ^ (2 : ℝ) :=
      (summable_underlineNat_rpow_neg (by norm_num : (1 : ℝ) < 799)).congr fun j ↦ by
        rw [← Real.rpow_mul (underlineNat_pos j).le]; congr 1; norm_num
    have hb_sum : Summable fun j : ℕ ↦ smoothnessSlice 2 400 400 f j ^ (2 : ℝ) :=
      summable_smoothnessSlice_rpow zero_lt_two hf_mem
    have hb_sum' : Summable fun j : ℕ ↦
        smoothnessSlice 2 400 400 f j ^ ((2 : ℝ) / (2 - 1)) := by
      simpa only [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using hb_sum
    obtain ⟨hj_sum, hj_le⟩ := tsum_mul_le_tsum_rpow_mul
      (fun j ↦ underlineNat_rpow_nonneg j _) (fun j ↦ smoothnessSlice_nonneg _ _ _ _ j)
      (one_lt_two : (1 : ℝ) < 2) ha_sum hb_sum'
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num]
      at hj_le
    have hA : (∑' j : ℕ, (underlineNat j ^ (-799 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ 2 := by
      have h1 : ∑' j : ℕ, (underlineNat j ^ (-799 / 2 : ℝ)) ^ (2 : ℝ) ≤ 4 := by
        calc ∑' j : ℕ, (underlineNat j ^ (-799 / 2 : ℝ)) ^ (2 : ℝ)
            = ∑' j : ℕ, underlineNat j ^ (-799 : ℝ) := tsum_congr fun j ↦ by
              rw [← Real.rpow_mul (underlineNat_pos j).le]; congr 1; norm_num
          _ ≤ 1 + (799 : ℝ) / (799 - 1) := tsum_underlineNat_rpow_neg_le (by norm_num)
          _ ≤ 4 := by norm_num
      exact (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg
        (underlineNat_rpow_nonneg _ _) _) h1 (by norm_num)).trans_eq (by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num)
    have hB : (∑' j : ℕ, smoothnessSlice 2 400 400 f j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ 1 :=
      (rpow_tsum_smoothnessSlice_rpow zero_lt_two hf_mem).le.trans hf_norm
    rw [hg_eq, partialDerivC_def]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    change (∑' q : ℕ × ℕ, u q) ≤ _
    rw [hu_sum.tsum_prod' hu_sum.prod_factor]
    refine (hu_sum.prod.tsum_le_tsum hrow (hj_sum.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (hj_le.trans (mul_le_mul hA hB
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg
        (smoothnessSlice_nonneg _ _ _ _ _) _) _) (by norm_num))) (by positivity)).trans_eq
      (by ring)
  have hlt : 8 * (5 : ℝ) ^ (-389 : ℝ) <
      (overlineC 5 2 400 / 2) * ((1 : ℕ) : ℝ) ^ (-400 + 2 * (5 : ℝ) - 1 / (2 : ℝ) + 3 / 2) := by
    have h_ov : (1 / 2 ^ 14 : ℝ) * (4 : ℝ) ^ (-400 : ℝ) ≤ overlineC 5 2 400 / 2 := by
      rw [overlineC_def]
      have hsq : (1 : ℝ) ≤ Real.sqrt (3 / 2) := Real.one_le_sqrt.mpr (by norm_num)
      have hden : (2 : ℝ) ^ 5 * ((5 ! : ℕ) : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num [Nat.factorial]
      have hfrac : (1 : ℝ) / (2 : ℝ) ^ 12 ≤
          Real.sqrt (3 / 2) / ((2 : ℝ) ^ 5 * ((5 ! : ℕ) : ℝ)) :=
        div_le_div₀ (Real.sqrt_nonneg _) hsq (by positivity) hden
      have hmul := mul_le_mul hfrac hc_lo (by positivity) (by positivity)
      exact (div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)).trans_eq' (by ring)
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    refine lt_of_lt_of_le ?_ h_ov
    rw [show (5 : ℝ) ^ (-389 : ℝ) = (5 : ℝ) ^ (11 : ℝ) * (5 : ℝ) ^ (-400 : ℝ) by
        rw [← Real.rpow_add (by norm_num)]; norm_num,
      show (-400 : ℝ) = -((400 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast,
      show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnum : (8 : ℝ) * 5 ^ 11 * 2 ^ 14 < 2 ^ 100 := by norm_num
    have hlt_pow : (8 : ℝ) * 5 ^ 11 * 2 ^ 14 * 4 ^ 400 < 5 ^ 400 :=
      (mul_lt_mul_of_pos_right hnum (by positivity : (0 : ℝ) < 4 ^ 400)).trans_le h5_4
    have hmul_div : (8 : ℝ) * 5 ^ 11 * 4 ^ 400 < (1 / 2 ^ 14 : ℝ) * 5 ^ 400 := by
      rw [one_div, mul_comm ((2 : ℝ) ^ 14)⁻¹, ← div_eq_mul_inv, lt_div_iff₀ (by positivity),
        mul_right_comm ((8 : ℝ) * 5 ^ 11) ((4 : ℝ) ^ 400) ((2 : ℝ) ^ 14)]
      exact hlt_pow
    have hlhs : (8 : ℝ) * ((5 : ℝ) ^ 11 * ((5 : ℝ) ^ 400)⁻¹) =
        ((8 : ℝ) * 5 ^ 11 * 4 ^ 400) / (4 ^ 400 * 5 ^ 400) := by field_simp
    have hrhs : (1 / 2 ^ 14 : ℝ) * ((4 : ℝ) ^ 400)⁻¹ =
        ((1 / 2 ^ 14 : ℝ) * 5 ^ 400) / (4 ^ 400 * 5 ^ 400) := by field_simp
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right hmul_div (by positivity)
  exact hzero_ub.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (mul_pos (half_pos (overlineC_pos 5 2 400)) (by norm_num))).mpr hlt)

/-- Compiling counterexample showing Theorem 5.3 fails when `1 ≤ N < r`. -/
theorem not_th5_4_without_r_le_N :
    ∃ (r N : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ),
      1 ≤ r ∧ 1 ≤ N ∧ N < r ∧ 1 ≤ s ∧ 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁ ∧
      0 < μ₂ ∧ μ₁ - 2 * (r : ℝ) < μ₂ ∧ 1 ≤ p ∧ 0 < δ ∧ δ < 1 ∧
      (δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)) ≤ (N : ℝ) ∧
      minGalerkinRadiusL2 r N δ s μ₁ μ₂ p <
        ENNReal.ofReal (overlineC2 r s μ₁ * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) := by
  obtain ⟨hN_thresh, hc_lo, h5_4⟩ := counterexample_params_ok
  refine ⟨5, 1, 2, 400, 400, 2, 1 / 2, by omega, by omega, by omega, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hN_thresh, ?_⟩
  have hzero_ub : minGalerkinRadiusL2 5 1 (1 / 2) 2 400 400 2 ≤
      ENNReal.ofReal ((2 : ℝ) ^ 7 * (5 : ℝ) ^ (-390 : ℝ)) := by
    refine (minGalerkinRadiusL2_le_algoErrorL2 (Ω := ∅) (ψ := fun _ ↦ 0) (by simp)).trans
      (algoErrorL2_le_ofReal fun f hf g hg _ _ ↦ ?_)
    rw [sub_zero]
    rcases (inSmoothnessUnitBall_iff 2 400 400 f).mp hf with ⟨hf_mem, hf_norm⟩
    have hprod := (memSmoothnessClass_iff 2 400 400 f).mp hf_mem
    let S : ℕ → ℝ := fun k ↦ ∑' j : ℕ, underlineNat j ^ ((2 : ℝ) * 400) * |flCoeff f k j| ^ (2 : ℝ)
    have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ tsum_nonneg fun j ↦
      mul_nonneg (underlineNat_rpow_nonneg j _) (Real.rpow_nonneg (abs_nonneg _) _)
    let a : ℕ → ℝ := fun k ↦ if 5 ≤ k then (k : ℝ) ^ (400 : ℝ) * Real.sqrt (S k) else 0
    let b : ℕ → ℝ := fun k ↦ if 5 ≤ k then (k : ℝ) ^ (-781 / 2 : ℝ) else 0
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by dsimp only [a]; split_ifs <;> positivity
    have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by dsimp only [b]; split_ifs <;> positivity
    have ha_sum : Summable fun k : ℕ ↦ a k ^ (2 : ℝ) := by
      have ha_le : ∀ k : ℕ, a k ^ (2 : ℝ) ≤
          ∑' j : ℕ, underlineNat k ^ ((2 : ℝ) * 400) *
            underlineNat j ^ ((2 : ℝ) * 400) * |flCoeff f k j| ^ (2 : ℝ) := fun k ↦ by
        dsimp only [a]; split_ifs with hk
        · rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hS_nn k),
            ← Real.rpow_natCast ((k : ℝ) ^ (400 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg k),
            underlineNat_eq_of_one_le (by omega : 1 ≤ k),
            show (400 : ℝ) * ((2 : ℕ) : ℝ) = 2 * 400 by norm_num]
          simp_rw [mul_assoc]; rw [tsum_mul_left]
        · rw [Real.zero_rpow two_ne_zero]
          exact tsum_nonneg fun j ↦ mul_nonneg (mul_nonneg (underlineNat_rpow_nonneg k _)
            (underlineNat_rpow_nonneg j _)) (Real.rpow_nonneg (abs_nonneg _) _)
      exact hprod.prod.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (ha_nn k) _) ha_le
    have hb_sum : Summable fun k : ℕ ↦ b k ^ (2 : ℝ) :=
      (summable_nat_rpow_neg (by norm_num : (1 : ℝ) < 781)).of_nonneg_of_le
        (fun k ↦ Real.rpow_nonneg (hb_nn k) _) fun k ↦ by
        dsimp only [b]; split_ifs; · rw [← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
        · rw [Real.zero_rpow two_ne_zero]; positivity
    have hb_sum' : Summable fun k : ℕ ↦ b k ^ ((2 : ℝ) / (2 - 1)) := by
      simpa only [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using hb_sum
    obtain ⟨hab_sum, hab_le⟩ := tsum_mul_le_tsum_rpow_mul
      ha_nn hb_nn (one_lt_two : (1 : ℝ) < 2) ha_sum hb_sum'
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num]
      at hab_le
    have hA : (∑' k : ℕ, a k ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ 1 := by
      have ha_le : ∑' k : ℕ, a k ^ (2 : ℝ) ≤ smoothnessNorm 2 400 400 f ^ (2 : ℝ) := by
        rw [smoothnessNorm_rpow zero_lt_two, hprod.tsum_prod' hprod.prod_factor]
        exact ha_sum.tsum_le_tsum (fun k ↦ by
          dsimp only [a]; split_ifs with hk
          · rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hS_nn k),
              ← Real.rpow_natCast ((k : ℝ) ^ (400 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg k),
              underlineNat_eq_of_one_le (by omega : 1 ≤ k),
              show (400 : ℝ) * ((2 : ℕ) : ℝ) = 2 * 400 by norm_num]
            simp_rw [mul_assoc]; rw [tsum_mul_left]
          · rw [Real.zero_rpow two_ne_zero]
            exact tsum_nonneg fun j ↦ mul_nonneg (mul_nonneg (underlineNat_rpow_nonneg k _)
              (underlineNat_rpow_nonneg j _)) (Real.rpow_nonneg (abs_nonneg _) _)) hprod.prod
      exact (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (ha_nn _) _) ha_le
        (by norm_num)).trans (by
          rw [← Real.rpow_mul (smoothnessNorm_nonneg _ _ _ _), mul_one_div_cancel two_ne_zero,
            Real.rpow_one]; exact hf_norm)
    have hB : (∑' k : ℕ, b k ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        Real.sqrt 2 * (5 : ℝ) ^ (-390 : ℝ) := by
      have hbt : ∑' k : ℕ, b k ^ (2 : ℝ) ≤ (2 : ℝ) * (5 : ℝ) ^ (-780 : ℝ) := by
        have hb_eq : ∀ k : ℕ,
            b k ^ (2 : ℝ) = if 5 ≤ k then (k : ℝ) ^ (-781 : ℝ) else 0 := fun k ↦ by
          dsimp only [b]; split_ifs; · rw [← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
          · exact Real.zero_rpow two_ne_zero
        simp_rw [hb_eq]
        refine (tsum_from_rpow_neg_le (α := 781) (by norm_num) (N := 5) (by omega)).trans ?_
        rw [show (1 - 781 : ℝ) = -780 by norm_num, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      exact (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hb_nn _) _)
        hbt (by norm_num)).trans_eq (by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
            Real.sqrt_eq_rpow]; norm_num)
    have hrow_k : ∀ k : ℕ, ‖partialDerivRowL2 5 f k‖ ≤ (2 : ℝ) ^ 6 * (a k * b k) := fun k ↦ by
      refine (norm_partialDerivRowL2_le (r := 5) (by omega) f k).trans ?_
      dsimp only [a, b]; split_ifs with hk
      · have hfl_le : ∑' j : ℕ, (flCoeff f k j) ^ 2 ≤ S k := by
          have hsj : Summable fun j : ℕ ↦
              underlineNat j ^ ((2 : ℝ) * 400) * |flCoeff f k j| ^ (2 : ℝ) :=
            ((hprod.prod_factor k).mul_left (underlineNat k ^ ((2 : ℝ) * 400))⁻¹).congr fun j ↦ by
              have hne : underlineNat k ^ ((2 : ℝ) * 400) ≠ 0 :=
                (underlineNat_rpow_pos k _).ne'
              dsimp only; field_simp [hne]
          exact ((summable_flCoeff_sq f).prod_factor k).tsum_le_tsum (fun j ↦ by
            rw [Real.rpow_two, sq_abs]
            exact le_mul_of_one_le_left (sq_nonneg _)
              (one_le_underlineNat_rpow j (by norm_num))) hsj
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_exp : (k : ℝ) ^ (2 * ((5 : ℕ) : ℝ) - 1 / 2) =
            (k : ℝ) ^ (400 : ℝ) * (k : ℝ) ^ (-781 / 2 : ℝ) := by
          rw [← Real.rpow_add hk_pos]; congr 1; norm_num
        rw [hk_exp]
        refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfl_le) (by positivity)).trans_eq ?_
        ring
      · rw [mul_zero, mul_zero]
    have hnorm_sum : Summable fun k : ℕ ↦ ‖partialDerivRowL2 5 f k‖ :=
      (hab_sum.mul_left ((2 : ℝ) ^ 6)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrow_k
    have hg_eq : g = ∑' k : ℕ, partialDerivRowL2 5 f k := hg.tsum_eq.symm
    rw [hg_eq]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    refine ((hnorm_sum.tsum_le_tsum hrow_k (hab_sum.mul_left _)).trans_eq tsum_mul_left).trans ?_
    have hsq2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
    calc (2 : ℝ) ^ 6 * ∑' k : ℕ, a k * b k
        ≤ (2 : ℝ) ^ 6 * (Real.sqrt 2 * (5 : ℝ) ^ (-390 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hab_le.trans ((mul_le_mul hA hB
            (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hb_nn _) _) _)
            (by norm_num)).trans_eq (one_mul _))) (by positivity)
      _ ≤ (2 : ℝ) ^ 6 * (2 * (5 : ℝ) ^ (-390 : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ 7 * (5 : ℝ) ^ (-390 : ℝ) := by ring
  have hlt : (2 : ℝ) ^ 7 * (5 : ℝ) ^ (-390 : ℝ) <
      overlineC2 5 2 400 * ((1 : ℕ) : ℝ) ^ (-400 + 2 * (5 : ℝ) - 1 / (2 : ℝ) + 1 / 2) := by
    have h_ov : (1 / 2 ^ 20 : ℝ) * (4 : ℝ) ^ (-400 : ℝ) ≤ overlineC2 5 2 400 := by
      rw [overlineC2_def]
      have hden : (2 : ℝ) ^ (3 * 5 - 1) * (((5 - 1)! : ℕ) : ℝ) ≤ (2 : ℝ) ^ 19 := by
        norm_num [Nat.factorial]
      exact (div_le_div₀ (cTilde_pos 2 400).le hc_lo (by positivity) hden).trans_eq' (by ring)
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    refine lt_of_lt_of_le ?_ h_ov
    rw [show (5 : ℝ) ^ (-390 : ℝ) = (5 : ℝ) ^ (10 : ℝ) * (5 : ℝ) ^ (-400 : ℝ) by
        rw [← Real.rpow_add (by norm_num)]; norm_num,
      show (-400 : ℝ) = -((400 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnum : (2 : ℝ) ^ 7 * 5 ^ 10 * 2 ^ 20 < 2 ^ 100 := by norm_num
    have hlt_pow : (2 : ℝ) ^ 7 * 5 ^ 10 * 2 ^ 20 * 4 ^ 400 < 5 ^ 400 :=
      (mul_lt_mul_of_pos_right hnum (by positivity : (0 : ℝ) < 4 ^ 400)).trans_le h5_4
    have hmul_div : (2 : ℝ) ^ 7 * 5 ^ 10 * 4 ^ 400 < (1 / 2 ^ 20 : ℝ) * 5 ^ 400 := by
      rw [one_div, mul_comm ((2 : ℝ) ^ 20)⁻¹, ← div_eq_mul_inv, lt_div_iff₀ (by positivity),
        mul_right_comm ((2 : ℝ) ^ 7 * 5 ^ 10) ((4 : ℝ) ^ 400) ((2 : ℝ) ^ 20)]
      exact hlt_pow
    have hlhs : (2 : ℝ) ^ 7 * ((5 : ℝ) ^ 10 * ((5 : ℝ) ^ 400)⁻¹) =
        ((2 : ℝ) ^ 7 * 5 ^ 10 * 4 ^ 400) / (4 ^ 400 * 5 ^ 400) := by field_simp
    have hrhs : (1 / 2 ^ 20 : ℝ) * ((4 : ℝ) ^ 400)⁻¹ =
        ((1 / 2 ^ 20 : ℝ) * 5 ^ 400) / (4 ^ 400 * 5 ^ 400) := by field_simp
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right hmul_div (by positivity)
  exact hzero_ub.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (mul_pos (overlineC2_pos 5 2 400) (by norm_num))).mpr hlt)

end Papers.arxiv_2309_05425
