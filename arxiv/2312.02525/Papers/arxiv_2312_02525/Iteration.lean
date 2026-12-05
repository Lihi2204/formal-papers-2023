module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing", arXiv:2312.02525 (v1),
https://arxiv.org/abs/2312.02525. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_02525.SingleStep

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Iterated Finite-Field van der Corput Differencing

This module develops the two-step and `k`-step iterated finite-field van der Corput differencing
inequalities in Section 3 of Ikuya Kaneko, "On a Finite Field Analogue of van der Corput
Differencing" (`arXiv:2312.02525v1`):

1. Lower bound `1 ≤ dyadicPoissonConst c N` and monotonicity of the accumulated Poisson prefactor
   `iterPoissonConst c M N k` in the step count `k`.
2. Prefix restriction `takeShift` on shift tuples `ℓ : Fin k → ℤ`.
3. Two-step finite-field van der Corput differencing (`two_step_bilinear_exists_coprime` and
   `two_step_bilinear_exists_full`), expanding the second iterate `Λ_{ℓ₁} Λ_{ℓ₀} K`.
4. General `k`-step iteration (`iteration_bilinear_exists_coprime` and
   `iteration_bilinear_exists_full`) for `1 ≤ k`, bounding `S_K(M, N; c)` by the geometric-exponent
   sum of iterated row `(2, ∞)` norms plus the `2⁻ᵏ`-power remainder
   `S_{Λ_{ℓ_{k-1}}⋯Λ_{ℓ₀} K}(M, M; c)`.

## Main declarations

- `Papers.arxiv_2312_02525.iterPoissonConst`: accumulated Poisson prefactor across `k`
  differencing steps.
- `Papers.arxiv_2312_02525.one_le_dyadicPoissonConst` and
  `Papers.arxiv_2312_02525.iterPoissonConst_le_of_le`: lower bound and step monotonicity of
  Poisson prefactors.
- `Papers.arxiv_2312_02525.takeShift`: restriction of a `k`-tuple of shifts to its first `j`
  coordinates (`j ≤ k`).
- `Papers.arxiv_2312_02525.two_step_bilinear_exists_coprime` and
  `Papers.arxiv_2312_02525.two_step_bilinear_exists_full`: two-step differencing inequalities.
- `Papers.arxiv_2312_02525.iteration_bilinear_exists_coprime` and
  `Papers.arxiv_2312_02525.iteration_bilinear_exists_full`: `k`-step iterated differencing
  inequalities.

## Source correspondence

- `main.tex` (`arXiv:2312.02525v1`), Section 3 (lines 170–175):
  `two_step_bilinear_exists_coprime` and `two_step_bilinear_exists_full`.
- Section 3, `\label{iteration}` (lines 177–183): `iteration_bilinear_exists_coprime` and
  `iteration_bilinear_exists_full`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level discrepancies.
-/

public section

open scoped FourierTransform SchwartzMap

namespace Papers.arxiv_2312_02525

/-! ### 1. Fractional-power helpers, prefix shifts, and accumulated Poisson constants -/

/-- Restriction of a `k`-tuple of shifts `ℓ : Fin k → ℤ` to its first `j` coordinates (`j ≤ k`). -/
def takeShift {k : ℕ} (j : ℕ) (hj : j ≤ k) (ℓ : Fin k → ℤ) : Fin j → ℤ :=
  fun i ↦ ℓ (Fin.castLE hj i)

/-- Definitional equality for `takeShift`. -/
theorem takeShift_def {k : ℕ} (j : ℕ) (hj : j ≤ k) (ℓ : Fin k → ℤ) (i : Fin j) :
    takeShift j hj ℓ i = ℓ (Fin.castLE hj i) := by
  rfl

/-- Zero-length prefix of `iterShiftCorr` reduces to the original kernel `K`. -/
theorem iterShiftCorr_takeShift_zero (c k : ℕ) (ℓ : Fin k → ℤ) (K : ℤ → ℤ → ℂ) :
    iterShiftCorr c (takeShift 0 (Nat.zero_le k) ℓ) K = K :=
  iterShiftCorr_zero c _ K

@[simp]
theorem takeShift_self {k : ℕ} (ℓ : Fin k → ℤ) :
    takeShift k le_rfl ℓ = ℓ := by
  rfl

private lemma two_le_dyadicBandFourierBound : (2 : ℝ) ≤ SchwartzMap.dyadicBandFourierBound := by
  rw [SchwartzMap.dyadicBandFourierBound_def]
  have hnorm0 : ‖𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) 0‖ ≤
      SchwartzMap.seminorm ℝ 0 0 (𝓕 SchwartzMap.dyadicBandMajorant) := by
    have h := SchwartzMap.norm_le_seminorm ℝ (𝓕 SchwartzMap.dyadicBandMajorant) 0
    rwa [SchwartzMap.fourier_coe] at h
  have hf0 : 𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) 0 =
      ∫ x : ℝ, (SchwartzMap.dyadicBandMajorant x : ℂ) := by
    rw [Real.fourier_eq]
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x ↦ ?_)
    simp
  have hre0 : (𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) 0).re =
      ∫ x : ℝ, (SchwartzMap.dyadicBandMajorant x).re := by
    rw [hf0]
    exact (Complex.reCLM.integral_comp_comm SchwartzMap.dyadicBandMajorant.integrable).symm
  have h_int_re : MeasureTheory.Integrable
      (fun x : ℝ ↦ (SchwartzMap.dyadicBandMajorant x).re) MeasureTheory.volume :=
    Complex.reCLM.integrable_comp SchwartzMap.dyadicBandMajorant.integrable
  have hset : (1 : ℝ) ≤ ∫ x in Set.Icc (1 : ℝ) 2, (SchwartzMap.dyadicBandMajorant x).re := by
    have hconst : ∫ _x in Set.Icc (1 : ℝ) 2, (1 : ℝ) = (1 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    refine hconst.symm.trans_le (MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      h_int_re.integrableOn measurableSet_Icc fun x hx ↦ ?_)
    exact SchwartzMap.one_le_dyadicBandMajorant_re hx
  have hint1 : (1 : ℝ) ≤ ∫ x : ℝ, (SchwartzMap.dyadicBandMajorant x).re :=
    hset.trans (MeasureTheory.setIntegral_le_integral h_int_re
      (MeasureTheory.ae_of_all _ fun x ↦ SchwartzMap.dyadicBandMajorant_re_nonneg x))
  have hle : (1 : ℝ) ≤ ‖𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) 0‖ :=
    hint1.trans (hre0.symm.trans_le (Complex.re_le_norm _))
  linarith

/-- Lower bound `1 ≤ dyadicPoissonConst c N` for all `c, N : ℕ`. -/
theorem one_le_dyadicPoissonConst (c N : ℕ) : 1 ≤ dyadicPoissonConst c N := by
  rw [dyadicPoissonConst_def, Real.one_le_sqrt]
  have hFB : (2 : ℝ) ≤ SchwartzMap.dyadicBandFourierBound := two_le_dyadicBandFourierBound
  have hhalf : (1 / 2 : ℝ) ≤ 1 / 2 + (N : ℝ) / (c : ℝ) :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg c))
  nlinarith

private lemma sqrt_add_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma rpow_one_div_two_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ x ^ ((1 / 2 : ℝ) ^ k) :=
  Real.rpow_nonneg hx _

private lemma rpow_one_div_two_pow_succ {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ ((1 / 2 : ℝ) ^ (k + 1)) = (x ^ ((1 / 2 : ℝ) ^ k)) ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_mul hx, pow_succ]

private lemma rpow_one_div_two_pow_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (x + y) ^ ((1 / 2 : ℝ) ^ k) ≤ x ^ ((1 / 2 : ℝ) ^ k) + y ^ ((1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : (x + y) ^ ((1 / 2 : ℝ) ^ k) ≤
        x ^ ((1 / 2 : ℝ) ^ k) + y ^ ((1 / 2 : ℝ) ^ k) := ih
    calc
      (x + y) ^ ((1 / 2 : ℝ) ^ (k + 1)) =
          ((x + y) ^ ((1 / 2 : ℝ) ^ k)) ^ (1 / 2 : ℝ) :=
        rpow_one_div_two_pow_succ (add_nonneg hx hy) k
      _ ≤ (x ^ ((1 / 2 : ℝ) ^ k) + y ^ ((1 / 2 : ℝ) ^ k)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (rpow_one_div_two_pow_nonneg (add_nonneg hx hy) k) hmono (by norm_num)
      _ = Real.sqrt (x ^ ((1 / 2 : ℝ) ^ k) + y ^ ((1 / 2 : ℝ) ^ k)) :=
        (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt (x ^ ((1 / 2 : ℝ) ^ k)) + Real.sqrt (y ^ ((1 / 2 : ℝ) ^ k)) :=
        sqrt_add_le_of_nonneg (rpow_one_div_two_pow_nonneg hx k) (rpow_one_div_two_pow_nonneg hy k)
      _ = x ^ ((1 / 2 : ℝ) ^ (k + 1)) + y ^ ((1 / 2 : ℝ) ^ (k + 1)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← rpow_one_div_two_pow_succ hx k, ← rpow_one_div_two_pow_succ hy k]

private lemma two_rpow_one_div_two_pow_le_two (k : ℕ) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 2 := Real.rpow_one 2

/-- Accumulated Poisson prefactor across `k` finite-field van der Corput differencing steps:
`dyadicPoissonConst c N * ∏ i ∈ Finset.Ico 1 k, dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ i)`. -/
noncomputable def iterPoissonConst (c M N k : ℕ) : ℝ :=
  dyadicPoissonConst c N *
    ∏ i ∈ Finset.Ico 1 k, dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ i)

/-- Definitional equality for `iterPoissonConst`. -/
theorem iterPoissonConst_def (c M N k : ℕ) :
    iterPoissonConst c M N k =
      dyadicPoissonConst c N *
        ∏ i ∈ Finset.Ico 1 k, dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ i) := by
  rfl

/-- Strict positivity of `iterPoissonConst`. -/
theorem iterPoissonConst_pos (c M N k : ℕ) : 0 < iterPoissonConst c M N k := by
  rw [iterPoissonConst_def]
  refine mul_pos (dyadicPoissonConst_pos c N) (Finset.prod_pos fun i _ ↦ ?_)
  exact Real.rpow_pos_of_pos (dyadicPoissonConst_pos c M) _

/-- Nonnegativity of `iterPoissonConst`. -/
theorem iterPoissonConst_nonneg (c M N k : ℕ) : 0 ≤ iterPoissonConst c M N k :=
  (iterPoissonConst_pos c M N k).le

@[simp]
theorem iterPoissonConst_zero (c M N : ℕ) :
    iterPoissonConst c M N 0 = dyadicPoissonConst c N := by
  simp [iterPoissonConst]

@[simp]
theorem iterPoissonConst_one (c M N : ℕ) :
    iterPoissonConst c M N 1 = dyadicPoissonConst c N := by
  simp [iterPoissonConst]

/-- Step recurrence for `iterPoissonConst` when `1 ≤ k`. -/
theorem iterPoissonConst_succ_of_one_le {c M N k : ℕ} (hk : 1 ≤ k) :
    iterPoissonConst c M N (k + 1) =
      iterPoissonConst c M N k * dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) := by
  rw [iterPoissonConst_def, iterPoissonConst_def, Finset.prod_Ico_succ_top hk, mul_assoc]

/-- Monotonicity of `iterPoissonConst c M N` in the step count `j ≤ k`. -/
theorem iterPoissonConst_le_of_le {c M N j k : ℕ} (hjk : j ≤ k) :
    iterPoissonConst c M N j ≤ iterPoissonConst c M N k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m hm ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using ih
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [iterPoissonConst_succ_of_one_le hm1]
      have hpow : 1 ≤ dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ m) :=
        Real.one_le_rpow (one_le_dyadicPoissonConst c M) (by positivity)
      exact ih.trans (le_mul_of_one_le_right (iterPoissonConst_nonneg c M N m) hpow)

/-- Uniform upper bound on `iterPoissonConst c M N k` independent of `k`. -/
theorem iterPoissonConst_le_one_add (c M N k : ℕ) :
    iterPoissonConst c M N k ≤
      dyadicPoissonConst c N * (1 + dyadicPoissonConst c M) := by
  have hprod_le :
      (∏ i ∈ Finset.Ico 1 k, dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ i)) ≤
        1 + dyadicPoissonConst c M := by
    have hPpos : 0 < dyadicPoissonConst c M := dyadicPoissonConst_pos c M
    have hprod_eq :
        (∏ i ∈ Finset.Ico 1 k, dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ i)) =
          dyadicPoissonConst c M ^ (∑ i ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ i) := by
      rw [← Real.rpow_sum_of_pos hPpos]
    rw [hprod_eq]
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ i :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_le_one : (∑ i ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ i) ≤ 1 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hgeom : (∑ i ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ i) =
            1 - (1 / 2 : ℝ) ^ (k - 1) := by
          have hshift : (∑ i ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ i) =
              ∑ j ∈ Finset.range (k - 1), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [add_comm 1 j, pow_succ']
          rw [hshift, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          ring
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1) by positivity]
    by_cases hP1 : dyadicPoissonConst c M ≤ 1
    · calc
        dyadicPoissonConst c M ^ (∑ i ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ i) ≤
            (1 : ℝ) ^ (∑ i ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ i) :=
          Real.rpow_le_rpow hPpos.le hP1 hsum_nonneg
        _ = 1 := Real.one_rpow _
        _ ≤ 1 + dyadicPoissonConst c M := le_add_of_nonneg_right hPpos.le
    · push Not at hP1
      calc
        dyadicPoissonConst c M ^ (∑ i ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ i) ≤
            dyadicPoissonConst c M ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1.le hsum_le_one
        _ = dyadicPoissonConst c M := Real.rpow_one _
        _ ≤ 1 + dyadicPoissonConst c M := le_add_of_nonneg_left zero_le_one
  rw [iterPoissonConst_def]
  exact mul_le_mul_of_nonneg_left hprod_le (dyadicPoissonConst_nonneg c N)

/-! ### 2. Two-step differencing inequality -/

private lemma two_step_prefactor_diag (c M N : ℕ) (α β : ℤ → ℂ) (R₁ : ℝ) :
    dyadicPoissonConst c N *
        ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
          Real.sqrt (dyadicPoissonConst c M *
            (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α *
              dyadicL2Norm M α * R₁)))) =
      Real.sqrt 2 * iterPoissonConst c M N 2 *
        (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
          R₁ ^ (1 / 2 : ℝ)) := by
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hPM0 : 0 ≤ dyadicPoissonConst c M := dyadicPoissonConst_nonneg c M
  have hsqrt_cMM : Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) =
      Real.sqrt (c : ℝ) * (M : ℝ) := by
    rw [mul_assoc, Real.sqrt_mul hc0, Real.sqrt_mul_self hM0]
  have hinside :
      dyadicPoissonConst c M *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α *
            dyadicL2Norm M α * R₁)) =
        (2 * dyadicPoissonConst c M) *
          (Real.sqrt (c : ℝ) * ((M : ℝ) * dyadicL2Norm M α ^ 2 * R₁)) := by
    rw [hsqrt_cMM]
    ring
  have hsqrt_inside :
      Real.sqrt (dyadicPoissonConst c M *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α *
            dyadicL2Norm M α * R₁))) =
        Real.sqrt 2 * Real.sqrt (dyadicPoissonConst c M) *
          ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
            Real.sqrt R₁) := by
    rw [hinside, Real.sqrt_mul (mul_nonneg (by norm_num) hPM0),
      Real.sqrt_mul (by norm_num),
      Real.sqrt_mul (Real.sqrt_nonneg _),
      Real.sqrt_mul (mul_nonneg hM0 (sq_nonneg _)),
      Real.sqrt_mul hM0, Real.sqrt_sq (dyadicL2Norm_nonneg M α)]
    have hc_quarter : Real.sqrt (Real.sqrt (c : ℝ)) = (c : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hc0]
      norm_num
    rw [hc_quarter]
    ring
  have hc_half : (c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (c : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hc0 (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have hcMN : Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) =
      Real.sqrt (c : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg hc0 hM0), Real.sqrt_mul hc0]
  have hiter2 : iterPoissonConst c M N 2 =
      dyadicPoissonConst c N * Real.sqrt (dyadicPoissonConst c M) := by
    rw [iterPoissonConst_succ_of_one_le le_rfl, iterPoissonConst_one, Real.sqrt_eq_rpow]
    norm_num
  rw [hsqrt_inside, hiter2, hcMN, Real.sqrt_eq_rpow R₁]
  calc
    dyadicPoissonConst c N *
        ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
          (Real.sqrt 2 * Real.sqrt (dyadicPoissonConst c M) *
            ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
              R₁ ^ (1 / 2 : ℝ)))) =
        Real.sqrt 2 * (dyadicPoissonConst c N * Real.sqrt (dyadicPoissonConst c M)) *
          (((c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (M : ℝ) *
            Real.sqrt (N : ℝ) * dyadicL2Norm M α * dyadicL2Norm N β * R₁ ^ (1 / 2 : ℝ)) := by
      ring
    _ = _ := by rw [hc_half]

private lemma two_step_prefactor_rem (c M N : ℕ) (α β : ℤ → ℂ) (S₂ : ℝ) (hS₂ : 0 ≤ S₂) :
    dyadicPoissonConst c N *
        ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
          Real.sqrt (dyadicPoissonConst c M *
            ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
              Real.sqrt S₂))) =
      iterPoissonConst c M N 2 *
        ((c : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (N : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) *
          dyadicL2Norm M α ^ (1 / 2 : ℝ) * dyadicL2Norm N β * S₂ ^ (1 / 4 : ℝ)) := by
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hPM0 : 0 ≤ dyadicPoissonConst c M := dyadicPoissonConst_nonneg c M
  have hα0 : 0 ≤ dyadicL2Norm M α := dyadicL2Norm_nonneg M α
  have hsqrt_inside :
      Real.sqrt (dyadicPoissonConst c M *
          ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
            Real.sqrt S₂)) =
        Real.sqrt (dyadicPoissonConst c M) *
          ((c : ℝ) ^ (1 / 8 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) *
            dyadicL2Norm M α ^ (1 / 2 : ℝ) * S₂ ^ (1 / 4 : ℝ)) := by
    rw [Real.sqrt_mul hPM0,
      Real.sqrt_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc0 _) (Real.sqrt_nonneg _)) hα0),
      Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg hc0 _) (Real.sqrt_nonneg _)),
      Real.sqrt_mul (Real.rpow_nonneg hc0 _)]
    have hc_eighth : Real.sqrt ((c : ℝ) ^ (1 / 4 : ℝ)) = (c : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc0]
      norm_num
    have hM_quarter : Real.sqrt (Real.sqrt (M : ℝ)) = (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM0]
      norm_num
    have hS_quarter : Real.sqrt (Real.sqrt S₂) = S₂ ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hS₂]
      norm_num
    rw [hc_eighth, hM_quarter, Real.sqrt_eq_rpow (dyadicL2Norm M α), hS_quarter]
  have hc_three_eighths :
      (c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 8 : ℝ) = (c : ℝ) ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hc0 (by norm_num) (by norm_num)]
    norm_num
  have hiter2 : iterPoissonConst c M N 2 =
      dyadicPoissonConst c N * Real.sqrt (dyadicPoissonConst c M) := by
    rw [iterPoissonConst_succ_of_one_le le_rfl, iterPoissonConst_one, Real.sqrt_eq_rpow]
    norm_num
  rw [hsqrt_inside, hiter2]
  calc
    dyadicPoissonConst c N *
        ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
          (Real.sqrt (dyadicPoissonConst c M) *
            ((c : ℝ) ^ (1 / 8 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) *
              dyadicL2Norm M α ^ (1 / 2 : ℝ) * S₂ ^ (1 / 4 : ℝ)))) =
        (dyadicPoissonConst c N * Real.sqrt (dyadicPoissonConst c M)) *
          (((c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 8 : ℝ)) * Real.sqrt (N : ℝ) *
            (M : ℝ) ^ (1 / 4 : ℝ) * dyadicL2Norm M α ^ (1 / 2 : ℝ) *
            dyadicL2Norm N β * S₂ ^ (1 / 4 : ℝ)) := by
      ring
    _ = _ := by rw [hc_three_eighths]

private lemma two_step_combine {c M N : ℕ} (α β : ℤ → ℂ) {R₀ R₁ S₂ : ℝ} (hR₀ : 0 ≤ R₀)
    (hR₁ : 0 ≤ R₁) (hS₂ : 0 ≤ S₂) {T : ℝ}
    (hstep0 :
      T ≤ dyadicPoissonConst c N *
        (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
            R₀) +
          (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            Real.sqrt (dyadicPoissonConst c M *
              (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α *
                  dyadicL2Norm M α * R₁) +
                (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
                  Real.sqrt S₂)))) :
    T ≤ iterPoissonConst c M N 2 *
      (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
          R₀ +
        Real.sqrt 2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α *
          dyadicL2Norm N β * R₁ ^ (1 / 2 : ℝ) +
        (c : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (N : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) *
          dyadicL2Norm M α ^ (1 / 2 : ℝ) * dyadicL2Norm N β * S₂ ^ (1 / 4 : ℝ)) := by
  let A₁ : ℝ := 2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α *
    dyadicL2Norm M α * R₁)
  let B₁ : ℝ := (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α * Real.sqrt S₂
  have hA₁ : 0 ≤ A₁ := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.sqrt_nonneg _) (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg M α)) hR₁)
  have hB₁ : 0 ≤ B₁ := mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)
    (Real.sqrt_nonneg _)) (dyadicL2Norm_nonneg M α)) (Real.sqrt_nonneg S₂)
  have hPM0 : 0 ≤ dyadicPoissonConst c M := dyadicPoissonConst_nonneg c M
  have hpre0 : 0 ≤ (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _) (Real.sqrt_nonneg _))
      (dyadicL2Norm_nonneg N β)
  have hsqrt_split :
      Real.sqrt (dyadicPoissonConst c M * (A₁ + B₁)) ≤
        Real.sqrt (dyadicPoissonConst c M * A₁) + Real.sqrt (dyadicPoissonConst c M * B₁) := by
    rw [mul_add]
    exact sqrt_add_le_of_nonneg (mul_nonneg hPM0 hA₁) (mul_nonneg hPM0 hB₁)
  have hdiag0 :
      dyadicPoissonConst c N *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R₀)) ≤
        iterPoissonConst c M N 2 *
          (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R₀) := by
    have hiter : dyadicPoissonConst c N ≤ iterPoissonConst c M N 2 := by
      simpa using iterPoissonConst_le_of_le (c := c) (M := M) (N := N) (j := 1) (k := 2) (by decide)
    have hnonneg : 0 ≤ 2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α *
        dyadicL2Norm N β * R₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg N β)) hR₀
    calc
      dyadicPoissonConst c N *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R₀)) =
          dyadicPoissonConst c N *
            (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R₀) := by ring
      _ ≤ iterPoissonConst c M N 2 *
            (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R₀) := mul_le_mul_of_nonneg_right hiter hnonneg
  refine hstep0.trans ?_
  calc
    dyadicPoissonConst c N *
        (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
            R₀) +
          (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            Real.sqrt (dyadicPoissonConst c M * (A₁ + B₁))) ≤
        dyadicPoissonConst c N *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R₀) +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              (Real.sqrt (dyadicPoissonConst c M * A₁) +
                Real.sqrt (dyadicPoissonConst c M * B₁))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hsqrt_split hpre0) _)
        (dyadicPoissonConst_nonneg c N)
    _ = dyadicPoissonConst c N *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R₀)) +
        dyadicPoissonConst c N *
          ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            Real.sqrt (dyadicPoissonConst c M * A₁)) +
        dyadicPoissonConst c N *
          ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            Real.sqrt (dyadicPoissonConst c M * B₁)) := by ring
    _ ≤ iterPoissonConst c M N 2 *
          (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R₀) +
        Real.sqrt 2 * iterPoissonConst c M N 2 *
          (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
            R₁ ^ (1 / 2 : ℝ)) +
        iterPoissonConst c M N 2 *
          ((c : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (N : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) *
            dyadicL2Norm M α ^ (1 / 2 : ℝ) * dyadicL2Norm N β * S₂ ^ (1 / 4 : ℝ)) := by
      rw [two_step_prefactor_diag, two_step_prefactor_rem c M N α β S₂ hS₂]
      exact add_le_add_left (add_le_add_left hdiag0 _) _
    _ = _ := by ring

/-- Two-step finite-field van der Corput differencing bound for coprime-supported `α`, matching
Section 3 (lines 170–175) of `arXiv:2312.02525v1`. -/
theorem two_step_bilinear_exists_coprime {c M N : ℕ} (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) :
    ∃ ℓ : Fin 2 → ℤ,
      |(ℓ 0 : ℝ)| ≤ (c : ℝ) / (4 * (N : ℝ)) ∧
      |(ℓ 1 : ℝ)| ≤ (c : ℝ) / (4 * (M : ℝ)) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        iterPoissonConst c M N 2 *
          (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              coprimeRowNorm c K +
            Real.sqrt 2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α *
              dyadicL2Norm N β *
              coprimeRowNorm c (iterShiftCorr c (takeShift 1 (by decide) ℓ) K) ^ (1 / 2 : ℝ) +
            (c : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (N : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) *
              dyadicL2Norm M α ^ (1 / 2 : ℝ) * dyadicL2Norm N β *
              ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (iterShiftCorr c ℓ K)‖ ^ (1 / 4 : ℝ)) := by
  obtain ⟨ℓ₀, hℓ₀, hstep0⟩ := single_step_bilinear_exists_coprime hc hN α β hK hα
  obtain ⟨ℓ₁, hℓ₁, hstep1⟩ := single_step_bilinear_exists_coprime hc hM α
    (fun m ↦ starRingEnd ℂ (α m)) (hK.shiftCorr ℓ₀) hα
  rw [dyadicL2Norm_conj] at hstep1
  refine ⟨![ℓ₀, ℓ₁], hℓ₀, hℓ₁, ?_⟩
  have htake1 : iterShiftCorr c (takeShift 1 (by decide) (![ℓ₀, ℓ₁] : Fin 2 → ℤ)) K =
      shiftCorr c ℓ₀ K := iterShiftCorr_one c _ K
  have hiter2 : iterShiftCorr c (![ℓ₀, ℓ₁] : Fin 2 → ℤ) K =
      shiftCorr c ℓ₁ (shiftCorr c ℓ₀ K) := by
    rw [iterShiftCorr_succ_eq_shiftCorr_init, iterShiftCorr_one]
    rfl
  rw [htake1, hiter2]
  refine two_step_combine α β (coprimeRowNorm_nonneg c K)
    (coprimeRowNorm_nonneg c (shiftCorr c ℓ₀ K)) (norm_nonneg _) ?_
  refine hstep0.trans ?_
  have hpre0 : 0 ≤ (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _) (Real.sqrt_nonneg _))
      (dyadicL2Norm_nonneg N β)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hstep1) hpre0) _)
    (dyadicPoissonConst_nonneg c N)

/-- Two-step finite-field van der Corput differencing bound (unconditional on `α`, using
`fullRowNorm`), matching Section 3 (lines 170–175) of `arXiv:2312.02525v1`. -/
theorem two_step_bilinear_exists_full {c M N : ℕ} (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    ∃ ℓ : Fin 2 → ℤ,
      |(ℓ 0 : ℝ)| ≤ (c : ℝ) / (4 * (N : ℝ)) ∧
      |(ℓ 1 : ℝ)| ≤ (c : ℝ) / (4 * (M : ℝ)) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        iterPoissonConst c M N 2 *
          (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              fullRowNorm c K +
            Real.sqrt 2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α *
              dyadicL2Norm N β *
              fullRowNorm c (iterShiftCorr c (takeShift 1 (by decide) ℓ) K) ^ (1 / 2 : ℝ) +
            (c : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (N : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) *
              dyadicL2Norm M α ^ (1 / 2 : ℝ) * dyadicL2Norm N β *
              ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (iterShiftCorr c ℓ K)‖ ^ (1 / 4 : ℝ)) := by
  obtain ⟨ℓ₀, hℓ₀, hstep0⟩ := single_step_bilinear_exists_full hc hN α β hK
  obtain ⟨ℓ₁, hℓ₁, hstep1⟩ := single_step_bilinear_exists_full hc hM α
    (fun m ↦ starRingEnd ℂ (α m)) (hK.shiftCorr ℓ₀)
  rw [dyadicL2Norm_conj] at hstep1
  refine ⟨![ℓ₀, ℓ₁], hℓ₀, hℓ₁, ?_⟩
  have htake1 : iterShiftCorr c (takeShift 1 (by decide) (![ℓ₀, ℓ₁] : Fin 2 → ℤ)) K =
      shiftCorr c ℓ₀ K := iterShiftCorr_one c _ K
  have hiter2 : iterShiftCorr c (![ℓ₀, ℓ₁] : Fin 2 → ℤ) K =
      shiftCorr c ℓ₁ (shiftCorr c ℓ₀ K) := by
    rw [iterShiftCorr_succ_eq_shiftCorr_init, iterShiftCorr_one]
    rfl
  rw [htake1, hiter2]
  refine two_step_combine α β (fullRowNorm_nonneg c K)
    (fullRowNorm_nonneg c (shiftCorr c ℓ₀ K)) (norm_nonneg _) ?_
  refine hstep0.trans ?_
  have hpre0 : 0 ≤ (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _) (Real.sqrt_nonneg _))
      (dyadicL2Norm_nonneg N β)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hstep1) hpre0) _)
    (dyadicPoissonConst_nonneg c N)

/-! ### 3. General `k`-step iterated differencing inequality -/

private lemma iter_step_diag_term {c M N k : ℕ} (hc : 0 < c) (hM : 0 < M) (hk : 1 ≤ k)
    (α β : ℤ → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    iterPoissonConst c M N k *
        ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
          dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
          (dyadicPoissonConst c M *
            (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α *
              dyadicL2Norm M α * R))) ^ ((1 / 2 : ℝ) ^ k)) ≤
      iterPoissonConst c M N (k + 1) *
        (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
          R ^ ((1 / 2 : ℝ) ^ k)) := by
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hPM0 : 0 ≤ dyadicPoissonConst c M := dyadicPoissonConst_nonneg c M
  have hα0 : 0 ≤ dyadicL2Norm M α := dyadicL2Norm_nonneg M α
  have hβ0 : 0 ≤ dyadicL2Norm N β := dyadicL2Norm_nonneg N β
  have hsqrt_cMM : Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) = Real.sqrt (c : ℝ) * (M : ℝ) := by
    rw [mul_assoc, Real.sqrt_mul hcpos.le, Real.sqrt_mul_self hMpos.le]
  have hbase :
      dyadicPoissonConst c M *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α *
            dyadicL2Norm M α * R)) =
        dyadicPoissonConst c M * (2 * (Real.sqrt (c : ℝ) * ((M : ℝ) *
          (dyadicL2Norm M α ^ 2 * R)))) := by
    rw [hsqrt_cMM]
    ring
  have hrpow_split :
      (dyadicPoissonConst c M *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α *
            dyadicL2Norm M α * R))) ^ ((1 / 2 : ℝ) ^ k) =
        dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          Real.sqrt (c : ℝ) ^ ((1 / 2 : ℝ) ^ k) * (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k) * R ^ ((1 / 2 : ℝ) ^ k) := by
    rw [hbase,
      Real.mul_rpow hPM0 (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
      Real.mul_rpow hMpos.le (by positivity),
      Real.mul_rpow (sq_nonneg _) hR]
    ring
  have hc_comb :
      (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) * Real.sqrt (c : ℝ) ^ ((1 / 2 : ℝ) ^ k) =
        Real.sqrt (c : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hcpos.le, ← Real.rpow_add hcpos]
    congr 1
    rw [pow_succ']
    ring
  have hM_comb :
      (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) * (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) =
        Real.sqrt (M : ℝ) := by
    rw [← Real.rpow_add hMpos, Real.sqrt_eq_rpow]
    congr 1
    ring
  have hα_comb :
      dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) *
          (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k) =
        dyadicL2Norm M α := by
    rcases eq_or_lt_of_le hα0 with hαz | hαpos
    · have hexp_ne : ((1 / 2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      rw [← hαz, zero_pow two_ne_zero, Real.zero_rpow hexp_ne, mul_zero]
    · have hsq : (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k) =
          dyadicL2Norm M α ^ ((2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
        rw [← Real.rpow_natCast (dyadicL2Norm M α) 2, ← Real.rpow_mul hαpos.le]
        norm_num
      rw [hsq, ← Real.rpow_add hαpos]
      have hexp : (1 - (1 / 2 : ℝ) ^ (k - 1)) + 2 * (1 / 2 : ℝ) ^ k = 1 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        rw [Nat.succ_sub_one, pow_succ']
        ring
      rw [hexp, Real.rpow_one]
  have hcMN : Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) =
      Real.sqrt (c : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg hcpos.le hMpos.le), Real.sqrt_mul hcpos.le]
  rw [hrpow_split, iterPoissonConst_succ_of_one_le hk, hcMN]
  have hid :
      iterPoissonConst c M N k *
          ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
            Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
            dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
            (dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
              Real.sqrt (c : ℝ) ^ ((1 / 2 : ℝ) ^ k) * (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
              (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k) * R ^ ((1 / 2 : ℝ) ^ k))) =
        (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          (iterPoissonConst c M N k * dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
            (((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
                Real.sqrt (c : ℝ) ^ ((1 / 2 : ℝ) ^ k)) *
              ((M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) * (M : ℝ) ^ ((1 / 2 : ℝ) ^ k)) *
              Real.sqrt (N : ℝ) *
              (dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) *
                (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k)) *
              dyadicL2Norm N β * R ^ ((1 / 2 : ℝ) ^ k))) := by
    ring
  rw [hid, hc_comb, hM_comb, hα_comb]
  have hnonneg :
      0 ≤ iterPoissonConst c M N k * dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
        (Real.sqrt (c : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) *
          dyadicL2Norm M α * dyadicL2Norm N β * R ^ ((1 / 2 : ℝ) ^ k)) :=
    mul_nonneg (mul_nonneg (iterPoissonConst_nonneg c M N k) (Real.rpow_nonneg hPM0 _))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hα0) hβ0)
        (Real.rpow_nonneg hR _))
  calc
    (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
        (iterPoissonConst c M N k * dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
          (Real.sqrt (c : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) *
            dyadicL2Norm M α * dyadicL2Norm N β * R ^ ((1 / 2 : ℝ) ^ k))) ≤
        2 * (iterPoissonConst c M N k * dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
          (Real.sqrt (c : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) *
            dyadicL2Norm M α * dyadicL2Norm N β * R ^ ((1 / 2 : ℝ) ^ k))) :=
      mul_le_mul_of_nonneg_right (two_rpow_one_div_two_pow_le_two k) hnonneg
    _ = iterPoissonConst c M N k * dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
          (2 * (Real.sqrt (c : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ)) *
            dyadicL2Norm M α * dyadicL2Norm N β * R ^ ((1 / 2 : ℝ) ^ k)) := by
      ring

private lemma iter_step_rem_term {c M N k : ℕ} (hc : 0 < c) (hM : 0 < M) (hk : 1 ≤ k)
    (α β : ℤ → ℂ) {S : ℝ} (hS : 0 ≤ S) :
    iterPoissonConst c M N k *
        ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
          dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
          (dyadicPoissonConst c M *
            ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
              Real.sqrt S)) ^ ((1 / 2 : ℝ) ^ k)) =
      iterPoissonConst c M N (k + 1) *
        ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 2)) *
          Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ k) * dyadicL2Norm N β *
          S ^ ((1 / 2 : ℝ) ^ (k + 1))) := by
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hPM0 : 0 ≤ dyadicPoissonConst c M := dyadicPoissonConst_nonneg c M
  have hα0 : 0 ≤ dyadicL2Norm M α := dyadicL2Norm_nonneg M α
  have hbase :
      dyadicPoissonConst c M *
          ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α * Real.sqrt S) =
        dyadicPoissonConst c M * ((c : ℝ) ^ (1 / 4 : ℝ) *
          (Real.sqrt (M : ℝ) * (dyadicL2Norm M α * Real.sqrt S))) := by
    ring
  have hrpow_split :
      (dyadicPoissonConst c M *
          ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
            Real.sqrt S)) ^ ((1 / 2 : ℝ) ^ k) =
        dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
          ((c : ℝ) ^ (1 / 4 : ℝ)) ^ ((1 / 2 : ℝ) ^ k) *
          Real.sqrt (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          dyadicL2Norm M α ^ ((1 / 2 : ℝ) ^ k) *
          Real.sqrt S ^ ((1 / 2 : ℝ) ^ k) := by
    rw [hbase,
      Real.mul_rpow hPM0 (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hcpos.le _) (by positivity),
      Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
      Real.mul_rpow hα0 (Real.sqrt_nonneg S)]
    ring
  have hc_comb :
      (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          ((c : ℝ) ^ (1 / 4 : ℝ)) ^ ((1 / 2 : ℝ) ^ k) =
        (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 2)) := by
    rw [← Real.rpow_mul hcpos.le, ← Real.rpow_add hcpos]
    congr 1
    rw [pow_succ', pow_succ']
    ring
  have hM_comb :
      (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) * Real.sqrt (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) =
        (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hMpos.le, ← Real.rpow_add hMpos]
    congr 1
    rw [pow_succ']
    ring
  have hα_comb :
      dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) *
          dyadicL2Norm M α ^ ((1 / 2 : ℝ) ^ k) =
        dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ k) := by
    rcases eq_or_lt_of_le hα0 with hαz | hαpos
    · have hexp1_ne : ((1 / 2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      have hexp2_pos : 0 < 1 - (1 / 2 : ℝ) ^ k := by
        have hlt : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hk)
        linarith
      rw [← hαz, Real.zero_rpow hexp1_ne, mul_zero, Real.zero_rpow hexp2_pos.ne']
    · rw [← Real.rpow_add hαpos]
      have hexp : (1 - (1 / 2 : ℝ) ^ (k - 1)) + (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        rw [Nat.succ_sub_one, pow_succ']
        ring
      rw [hexp]
  have hS_comb : Real.sqrt S ^ ((1 / 2 : ℝ) ^ k) = S ^ ((1 / 2 : ℝ) ^ (k + 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS, pow_succ']
  rw [hrpow_split, iterPoissonConst_succ_of_one_le hk]
  calc
    iterPoissonConst c M N k *
        ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
          dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
          (dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
            ((c : ℝ) ^ (1 / 4 : ℝ)) ^ ((1 / 2 : ℝ) ^ k) *
            Real.sqrt (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
            dyadicL2Norm M α ^ ((1 / 2 : ℝ) ^ k) *
            Real.sqrt S ^ ((1 / 2 : ℝ) ^ k))) =
        iterPoissonConst c M N k * dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
          (((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
              ((c : ℝ) ^ (1 / 4 : ℝ)) ^ ((1 / 2 : ℝ) ^ k)) *
            Real.sqrt (N : ℝ) *
            ((M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) * Real.sqrt (M : ℝ) ^ ((1 / 2 : ℝ) ^ k)) *
            (dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) *
              dyadicL2Norm M α ^ ((1 / 2 : ℝ) ^ k)) *
            dyadicL2Norm N β * (Real.sqrt S ^ ((1 / 2 : ℝ) ^ k))) := by
      ring
    _ = _ := by rw [hc_comb, hM_comb, hα_comb, hS_comb]

private lemma iter_sum_snoc_eq {c k : ℕ} (ℓ : Fin k → ℤ) (t : ℤ) (K : ℤ → ℤ → ℂ)
    (R : (ℤ → ℤ → ℂ) → ℝ) :
    (∑ j : Fin (k + 1),
        R (iterShiftCorr c (takeShift j.1 j.2.le (Fin.snoc ℓ t)) K) ^ ((1 / 2 : ℝ) ^ j.1)) =
      (∑ j : Fin k,
        R (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^ ((1 / 2 : ℝ) ^ j.1)) +
        R (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast : takeShift k (Fin.last k).2.le (Fin.snoc (α := fun _ ↦ ℤ) ℓ t) = ℓ := by
    ext i
    simp only [takeShift_def, Fin.snoc, Fin.val_castLE, i.2, ↓reduceDIte]
    rfl
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htake : takeShift j.1 (Nat.le_succ_of_le j.2.le) (Fin.snoc (α := fun _ ↦ ℤ) ℓ t) =
      takeShift j.1 j.2.le ℓ := by
    ext i
    simp only [takeShift_def, Fin.snoc, Fin.val_castLE]
    have hlt : i.1 < k := Nat.lt_trans i.2 j.2
    simp only [hlt, ↓reduceDIte]
    rfl
  rw [htake]

/-- General `k`-step iterated finite-field van der Corput differencing bound (`1 ≤ k`) for
coprime-supported `α`, matching `\label{iteration}` (lines 177–183) of `arXiv:2312.02525v1`. -/
theorem iteration_bilinear_exists_coprime {c M N k : ℕ} (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    (hk : 1 ≤ k) (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) :
    ∃ ℓ : Fin k → ℤ,
      (∀ i : Fin k, |(ℓ i : ℝ)| ≤ (c : ℝ) / (if i.1 = 0 then 4 * (N : ℝ) else 4 * (M : ℝ))) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        iterPoissonConst c M N k *
          (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              (∑ j : Fin k,
                coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                  ((1 / 2 : ℝ) ^ j.1)) +
            (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
              Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
              dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
              ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨ℓ₀, hℓ₀, hstep⟩ := single_step_bilinear_exists_coprime (M := M) hc hN α β hK hα
    refine ⟨![ℓ₀], fun i ↦ ?_, ?_⟩
    · fin_cases i
      simpa using hℓ₀
    · rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, Real.rpow_one, iterPoissonConst_one]
      have htake0 : iterShiftCorr c (takeShift 0 (0 : Fin 1).2.le (![ℓ₀] : Fin 1 → ℤ)) K = K :=
        iterShiftCorr_zero c _ K
      have hiter1 : iterShiftCorr c (![ℓ₀] : Fin 1 → ℤ) K = shiftCorr c ℓ₀ K :=
        iterShiftCorr_one c _ K
      have hc_exp : ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (1 + 1)) = 1 / 4 := by norm_num
      have hM_exp : ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (1 : ℕ)) = 0 := by norm_num
      have hα_exp : (1 - (1 / 2 : ℝ) ^ (1 - 1)) = 0 := by norm_num
      rw [htake0, hiter1, hc_exp, hM_exp, hα_exp, Real.rpow_zero, Real.rpow_zero,
        mul_one, mul_one, pow_one, ← Real.sqrt_eq_rpow]
      exact hstep.trans_eq (by ring)
  | succ k hk ih =>
    obtain ⟨ℓ, hℓ, hbound⟩ := ih
    obtain ⟨t, ht, hstep⟩ := single_step_bilinear_exists_coprime hc hM α
      (fun m ↦ starRingEnd ℂ (α m)) (hK.iterShiftCorr ℓ) hα
    rw [dyadicL2Norm_conj] at hstep
    refine ⟨Fin.snoc ℓ t, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hne : (Fin.last k).1 ≠ 0 := Nat.ne_of_gt hk
        simp only [Fin.snoc_last, hne, ↓reduceIte]
        exact ht
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hℓ j
    · let X : ℝ := dyadicPoissonConst c M *
        (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α * dyadicL2Norm M α *
          coprimeRowNorm c (iterShiftCorr c ℓ K)))
      let Y : ℝ := dyadicPoissonConst c M *
        ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
          Real.sqrt ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
            (shiftCorr c t (iterShiftCorr c ℓ K))‖)
      have hX : 0 ≤ X := mul_nonneg (dyadicPoissonConst_nonneg c M)
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg M α)) (coprimeRowNorm_nonneg c _)))
      have hY : 0 ≤ Y := mul_nonneg (dyadicPoissonConst_nonneg c M)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)
          (Real.sqrt_nonneg _)) (dyadicL2Norm_nonneg M α)) (Real.sqrt_nonneg _))
      have hrpow_step :
          ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
              (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k) ≤
            X ^ ((1 / 2 : ℝ) ^ k) + Y ^ ((1 / 2 : ℝ) ^ k) := by
        have h1 : ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
              (iterShiftCorr c ℓ K)‖ ≤ X + Y := by
          simpa only [X, Y, mul_add] using hstep
        exact (Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)).trans
          (rpow_one_div_two_pow_add_le hX hY k)
      let P_rem : ℝ := iterPoissonConst c M N k *
        ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
          dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β)
      have hP_rem : 0 ≤ P_rem := mul_nonneg (iterPoissonConst_nonneg c M N k)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)
          (Real.sqrt_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg M) _))
          (Real.rpow_nonneg (dyadicL2Norm_nonneg M α) _)) (dyadicL2Norm_nonneg N β))
      have hmono_sum :
          iterPoissonConst c M N k *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))) ≤
            iterPoissonConst c M N (k + 1) *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))) := by
        refine mul_le_mul_of_nonneg_right (iterPoissonConst_le_of_le (Nat.le_succ k)) ?_
        refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg N β))
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (coprimeRowNorm_nonneg c _) _)
      have hdiag := iter_step_diag_term (N := N) hc hM hk α β
        (coprimeRowNorm_nonneg c (iterShiftCorr c ℓ K))
      have hrem := iter_step_rem_term (N := N) hc hM hk α β
        (norm_nonneg (dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
          (shiftCorr c t (iterShiftCorr c ℓ K))))
      rw [iterShiftCorr_snoc, iter_sum_snoc_eq]
      refine hbound.trans ?_
      calc
        iterPoissonConst c M N k *
            (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1)) +
              (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
                Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
                dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
                ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                  (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k)) ≤
            iterPoissonConst c M N k *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))) +
            P_rem * X ^ ((1 / 2 : ℝ) ^ k) + P_rem * Y ^ ((1 / 2 : ℝ) ^ k) := by
          have h1 := add_le_add_left (mul_le_mul_of_nonneg_left hrpow_step hP_rem)
            (iterPoissonConst c M N k *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))))
          calc
            _ = _ := by dsimp only [P_rem]; ring
            _ ≤ _ := h1
            _ = _ := by ring
        _ ≤ iterPoissonConst c M N (k + 1) *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))) +
            iterPoissonConst c M N (k + 1) *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                coprimeRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) +
            iterPoissonConst c M N (k + 1) *
              ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 2)) *
                Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
                dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ k) * dyadicL2Norm N β *
                ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                  (shiftCorr c t (iterShiftCorr c ℓ K))‖ ^ ((1 / 2 : ℝ) ^ (k + 1))) := by
          have hPX : P_rem * X ^ ((1 / 2 : ℝ) ^ k) ≤
              iterPoissonConst c M N (k + 1) *
                (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                  coprimeRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) := by
            simpa only [P_rem, X, mul_assoc] using hdiag
          have hPY : P_rem * Y ^ ((1 / 2 : ℝ) ^ k) =
              iterPoissonConst c M N (k + 1) *
                ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 2)) *
                  Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
                  dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ k) * dyadicL2Norm N β *
                  ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                    (shiftCorr c t (iterShiftCorr c ℓ K))‖ ^ ((1 / 2 : ℝ) ^ (k + 1))) := by
            simpa only [P_rem, Y, mul_assoc] using hrem
          rw [hPY]
          exact add_le_add_left (add_le_add hmono_sum hPX) _
        _ = _ := by
          simp only [Nat.add_sub_cancel]
          ring

/-- General `k`-step iterated finite-field van der Corput differencing bound (`1 ≤ k`,
unconditional on `α`, using `fullRowNorm`), matching `\label{iteration}` (lines 177–183) of
`arXiv:2312.02525v1`. -/
theorem iteration_bilinear_exists_full {c M N k : ℕ} (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    (hk : 1 ≤ k) (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    ∃ ℓ : Fin k → ℤ,
      (∀ i : Fin k, |(ℓ i : ℝ)| ≤ (c : ℝ) / (if i.1 = 0 then 4 * (N : ℝ) else 4 * (M : ℝ))) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        iterPoissonConst c M N k *
          (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              (∑ j : Fin k,
                fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                  ((1 / 2 : ℝ) ^ j.1)) +
            (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
              Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
              dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
              ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨ℓ₀, hℓ₀, hstep⟩ := single_step_bilinear_exists_full (M := M) hc hN α β hK
    refine ⟨![ℓ₀], fun i ↦ ?_, ?_⟩
    · fin_cases i
      simpa using hℓ₀
    · rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, Real.rpow_one, iterPoissonConst_one]
      have htake0 : iterShiftCorr c (takeShift 0 (0 : Fin 1).2.le (![ℓ₀] : Fin 1 → ℤ)) K = K :=
        iterShiftCorr_zero c _ K
      have hiter1 : iterShiftCorr c (![ℓ₀] : Fin 1 → ℤ) K = shiftCorr c ℓ₀ K :=
        iterShiftCorr_one c _ K
      have hc_exp : ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (1 + 1)) = 1 / 4 := by norm_num
      have hM_exp : ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (1 : ℕ)) = 0 := by norm_num
      have hα_exp : (1 - (1 / 2 : ℝ) ^ (1 - 1)) = 0 := by norm_num
      rw [htake0, hiter1, hc_exp, hM_exp, hα_exp, Real.rpow_zero, Real.rpow_zero,
        mul_one, mul_one, pow_one, ← Real.sqrt_eq_rpow]
      exact hstep.trans_eq (by ring)
  | succ k hk ih =>
    obtain ⟨ℓ, hℓ, hbound⟩ := ih
    obtain ⟨t, ht, hstep⟩ := single_step_bilinear_exists_full hc hM α
      (fun m ↦ starRingEnd ℂ (α m)) (hK.iterShiftCorr ℓ)
    rw [dyadicL2Norm_conj] at hstep
    refine ⟨Fin.snoc ℓ t, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hne : (Fin.last k).1 ≠ 0 := Nat.ne_of_gt hk
        simp only [Fin.snoc_last, hne, ↓reduceIte]
        exact ht
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hℓ j
    · let X : ℝ := dyadicPoissonConst c M *
        (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) * dyadicL2Norm M α * dyadicL2Norm M α *
          fullRowNorm c (iterShiftCorr c ℓ K)))
      let Y : ℝ := dyadicPoissonConst c M *
        ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α *
          Real.sqrt ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
            (shiftCorr c t (iterShiftCorr c ℓ K))‖)
      have hX : 0 ≤ X := mul_nonneg (dyadicPoissonConst_nonneg c M)
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg M α)) (fullRowNorm_nonneg c _)))
      have hY : 0 ≤ Y := mul_nonneg (dyadicPoissonConst_nonneg c M)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)
          (Real.sqrt_nonneg _)) (dyadicL2Norm_nonneg M α)) (Real.sqrt_nonneg _))
      have hrpow_step :
          ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
              (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k) ≤
            X ^ ((1 / 2 : ℝ) ^ k) + Y ^ ((1 / 2 : ℝ) ^ k) := by
        have h1 : ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
              (iterShiftCorr c ℓ K)‖ ≤ X + Y := by
          simpa only [X, Y, mul_add] using hstep
        exact (Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)).trans
          (rpow_one_div_two_pow_add_le hX hY k)
      let P_rem : ℝ := iterPoissonConst c M N k *
        ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
          dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β)
      have hP_rem : 0 ≤ P_rem := mul_nonneg (iterPoissonConst_nonneg c M N k)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)
          (Real.sqrt_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg M) _))
          (Real.rpow_nonneg (dyadicL2Norm_nonneg M α) _)) (dyadicL2Norm_nonneg N β))
      have hmono_sum :
          iterPoissonConst c M N k *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))) ≤
            iterPoissonConst c M N (k + 1) *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))) := by
        refine mul_le_mul_of_nonneg_right (iterPoissonConst_le_of_le (Nat.le_succ k)) ?_
        refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg N β))
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (fullRowNorm_nonneg c _) _)
      have hdiag := iter_step_diag_term (N := N) hc hM hk α β
        (fullRowNorm_nonneg c (iterShiftCorr c ℓ K))
      have hrem := iter_step_rem_term (N := N) hc hM hk α β
        (norm_nonneg (dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
          (shiftCorr c t (iterShiftCorr c ℓ K))))
      rw [iterShiftCorr_snoc, iter_sum_snoc_eq]
      refine hbound.trans ?_
      calc
        iterPoissonConst c M N k *
            (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1)) +
              (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
                Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
                dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
                ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                  (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k)) ≤
            iterPoissonConst c M N k *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))) +
            P_rem * X ^ ((1 / 2 : ℝ) ^ k) + P_rem * Y ^ ((1 / 2 : ℝ) ^ k) := by
          have h1 := add_le_add_left (mul_le_mul_of_nonneg_left hrpow_step hP_rem)
            (iterPoissonConst c M N k *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))))
          calc
            _ = _ := by dsimp only [P_rem]; ring
            _ ≤ _ := h1
            _ = _ := by ring
        _ ≤ iterPoissonConst c M N (k + 1) *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                (∑ j : Fin k,
                  fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                    ((1 / 2 : ℝ) ^ j.1))) +
            iterPoissonConst c M N (k + 1) *
              (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                fullRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) +
            iterPoissonConst c M N (k + 1) *
              ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 2)) *
                Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
                dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ k) * dyadicL2Norm N β *
                ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                  (shiftCorr c t (iterShiftCorr c ℓ K))‖ ^ ((1 / 2 : ℝ) ^ (k + 1))) := by
          have hPX : P_rem * X ^ ((1 / 2 : ℝ) ^ k) ≤
              iterPoissonConst c M N (k + 1) *
                (2 * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
                  fullRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) := by
            simpa only [P_rem, X, mul_assoc] using hdiag
          have hPY : P_rem * Y ^ ((1 / 2 : ℝ) ^ k) =
              iterPoissonConst c M N (k + 1) *
                ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 2)) *
                  Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
                  dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ k) * dyadicL2Norm N β *
                  ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                    (shiftCorr c t (iterShiftCorr c ℓ K))‖ ^ ((1 / 2 : ℝ) ^ (k + 1))) := by
            simpa only [P_rem, Y, mul_assoc] using hrem
          rw [hPY]
          exact add_le_add_left (add_le_add hmono_sum hPX) _
        _ = _ := by
          simp only [Nat.add_sub_cancel]
          ring

end Papers.arxiv_2312_02525

end
