module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02194.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Classical Orthonormal Systems and Efficiency Bounds

This module formalizes Section 4 of Vakhtang Tsagareishvili, Giorgi Tutberidze, and Giorgi
Cagareishvili, *Unconditional convergence of general Fourier series* (`arXiv:2310.02194`),
under standard Lean axioms on canonical `Mathlib` and `Papers.«arxiv-2310.02194».Defs` carriers.

## Main declarations

* `Papers.«arxiv-2310.02194».theorem7_of_lp2`, `Papers.«arxiv-2310.02194».theorem7`: uniform
  boundedness of `meanAntiderivativeNorm φ a n` (Theorem 4.1) for any system `φ : ℕ → L2Unit` whose
  antiderivatives satisfy `|∫₀ˣ φ_n(u) du| ≤ C / (n + 1)` and any `a ∈ ℓ_{2 - ε}` (`ε ∈ (0, 1)`).
* `Papers.«arxiv-2310.02194».trigSystem`, `Papers.«arxiv-2310.02194».orthonormal_trigSystem`,
  `Papers.«arxiv-2310.02194».trigSystem_antiderivative_bound`,
  `Papers.«arxiv-2310.02194».trigSystem_meanAntiderivativeNorm_bounded`: instantiation to the
  real orthonormal trigonometric system on `[0, 1]`.
* `Papers.«arxiv-2310.02194».haarSystem`, `Papers.«arxiv-2310.02194».orthonormal_haarSystem`,
  `Papers.«arxiv-2310.02194».haar_dyadic_block_antiderivative_le`,
  `Papers.«arxiv-2310.02194».theorem8_of_lp2`, `Papers.«arxiv-2310.02194».theorem8`:
  instantiation to the canonical orthonormal Haar system on `[0, 1]` and Theorem 4.2.

## Source correspondence

* Section 4, `\label{theorem7}` (`\eqref{eq35}`): `theorem7_of_lp2`, `theorem7`.
* Section 4, trigonometric system remark: `trigSystem`, `orthonormal_trigSystem`,
  `trigSystem_antiderivative_bound`, `trigSystem_meanAntiderivativeNorm_bounded`.
* Section 4, `\label{theorem8}`: `haarSystem`, `orthonormal_haarSystem`,
  `haar_dyadic_block_antiderivative_le`, `theorem8_of_lp2`, `theorem8`.
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal

/-! ### Auxiliary sequence, series, and integral lemmas -/

private lemma partial_sum_sq_le_lpSeq_two_norm_sq (a : lpSeq 2) (s : Finset ℕ) :
    ∑ k ∈ s, (a k) ^ 2 ≤ ‖a‖ ^ 2 := by
  have hnorm : ‖a‖ = (∑' k, |a k| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (ENNReal.ofReal (2 : ℝ)).toReal) a]
    simp [Real.norm_eq_abs]
  have htsum : ∑' k, |a k| ^ (2 : ℝ) = ‖a‖ ^ 2 := by
    rw [hnorm, ← Real.rpow_natCast ((∑' k, |a k| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) 2,
      ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity)]; norm_num
  calc ∑ k ∈ s, (a k) ^ 2 = ∑ k ∈ s, |a k| ^ (2 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_two, sq_abs]
    _ ≤ ∑' k, |a k| ^ (2 : ℝ) :=
        (summable_rpow_norm_lpSeq zero_lt_two a).sum_le_tsum s fun _ _ ↦ by positivity
    _ = ‖a‖ ^ 2 := htsum

private lemma sum_inv_succ_sq_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) ^ 2 ≤ 2 := by
  have hstep : ∀ s : ℕ, (1 / (((s + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
      1 / ((s : ℝ) + 1) - 1 / (((s + 1 : ℕ) : ℝ) + 1) := fun s ↦ by
    have hd1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [div_sub_div _ _ hd1.ne' hd2.ne', sq, div_mul_div_comm,
      show 1 * (((s + 1 : ℕ) : ℝ) + 1) - ((s : ℝ) + 1) * 1 = 1 by push_cast; ring, one_mul]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hd1 hd2) (by push_cast; nlinarith)
  have htel : ∀ r : ℕ,
      ∑ k ∈ Finset.range (r + 1), (1 / ((k : ℝ) + 1)) ^ 2 ≤ 2 - 1 / ((r : ℝ) + 1) := by
    intro r; induction r with
    | zero => norm_num
    | succ s ih => rw [Finset.sum_range_succ]; linarith [hstep s]
  cases n with
  | zero => simp
  | succ r =>
    have h1 := htel r; have h2 : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) := by positivity
    linarith

private lemma sum_half_pow_le_two (p : ℕ) : ∑ m ∈ Finset.range p, (1 / 2 : ℝ) ^ m ≤ 2 := by
  have hexact : ∀ r : ℕ, ∑ m ∈ Finset.range r, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ r := by
    intro r; induction r with
    | zero => norm_num
    | succ s ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hexact p]; have h2 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ p := by positivity
  linarith

private lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
        fun x _ ↦ (Finset.sum_insert hi).symm

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self _ _))
      (intervalIntegrable_sum s f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_subinterval_eq_of_ae {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hae : f =ᵐ[unitMeasure] g) : ∫ u in (0 : ℝ)..x, f u = ∫ u in (0 : ℝ)..x, g u := by
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  have hsub : MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) x) ≤ unitMeasure := by
    rw [unitMeasure_eq_Ioc]
    exact MeasureTheory.Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl
  exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_mono hsub hae)

private lemma meanAntiderivativeNorm_le_of_pointwise {p : ℝ} (φ : ℕ → L2Unit) (a : lpSeq p)
    {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n)
    (hpt : ∀ i ∈ Finset.Icc 1 (n - 1),
      |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum φ a n x| ≤ B) :
    meanAntiderivativeNorm φ a n ≤ B := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [meanAntiderivativeNorm_def]
  have hsum_le : ∑ i ∈ Finset.Icc 1 (n - 1),
      |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum φ a n x| ≤ (n : ℝ) * B :=
    (Finset.sum_le_sum hpt).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hB)
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

private lemma bounded_lpSeq_of_lpSeq_two {φ : ℕ → L2Unit} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a : lpSeq (conjP ε))
    (h2 : ∀ b : lpSeq 2, ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm φ b n ≤ M) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm φ a n ≤ M := by
  let b : lpSeq 2 :=
    ⟨a, (lp.memℓp a).of_exponent_ge (ENNReal.ofReal_le_ofReal (conjP_lt_two hε.1).le)⟩
  obtain ⟨M, hM⟩ := h2 b; exact ⟨M, fun n hn ↦ by
    have heq : meanAntiderivativeNorm φ a n = meanAntiderivativeNorm φ b n := by
      simp only [meanAntiderivativeNorm_def, partialSystemSum_def]; rfl
    rw [heq]; exact hM n hn⟩

/-! ### Theorem 4.1 (`\label{theorem7}`) -/

/-- **Theorem 4.1 (`ℓ₂` case)**: If `φ : ℕ → L2Unit` satisfies `|∫₀ˣ φ_n(u) du| ≤ C / (n + 1)`
uniformly in `x ∈ [0, 1]`, then `meanAntiderivativeNorm φ a n` is uniformly bounded in `n ≥ 1` for
every `a ∈ ℓ₂`. -/
theorem theorem7_of_lp2 {φ : ℕ → L2Unit}
    (hbound : ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∫ u in (0 : ℝ)..x, (φ n : ℝ → ℝ) u| ≤ C / ((n : ℝ) + 1)) (a : lpSeq 2) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm φ a n ≤ M := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  obtain ⟨C, hC⟩ := hbound
  have hC_nonneg : 0 ≤ C := by
    have h0 := (abs_nonneg _).trans (hC 0 0 ⟨le_rfl, zero_le_one⟩)
    rw [Nat.cast_zero, zero_add, div_one] at h0; exact h0
  refine ⟨C * ‖a‖ * Real.sqrt 2, fun n hn ↦
    meanAntiderivativeNorm_le_of_pointwise φ a (by positivity) hn fun i hi ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx_mem : (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hi).2; omega))⟩
  have hcs : ∑ k ∈ Finset.range n, |a k| * (1 / ((k : ℝ) + 1)) ≤ ‖a‖ * Real.sqrt 2 := by
    have hsqrt_a : Real.sqrt (∑ k ∈ Finset.range n, |a k| ^ 2) ≤ ‖a‖ := by
      rw [← Real.sqrt_sq (norm_nonneg a), Finset.sum_congr rfl fun k _ ↦ sq_abs (a k)]
      exact Real.sqrt_le_sqrt (partial_sum_sq_le_lpSeq_two_norm_sq a (Finset.range n))
    exact (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
      (fun k ↦ |a k|) (fun k ↦ 1 / ((k : ℝ) + 1))).trans
      (mul_le_mul hsqrt_a (Real.sqrt_le_sqrt (sum_inv_succ_sq_le_two n))
        (Real.sqrt_nonneg _) (norm_nonneg a))
  have hint_sum : ∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum φ a n x =
      ∑ k ∈ Finset.range n, a k * ∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), (φ k : ℝ → ℝ) x := by
    simp_rw [partialSystemSum_def]; rw [intervalIntegral_sum]
    · exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    · intro k _; refine ((intervalIntegrable_of_L2Unit (φ k)).const_mul (a k)).mono_set ?_
      rw [Set.uIcc_of_le hx_mem.1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right hx_mem.2
  rw [hint_sum]
  calc |∑ k ∈ Finset.range n, a k * ∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), (φ k : ℝ → ℝ) x|
      ≤ ∑ k ∈ Finset.range n,
          |a k * ∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), (φ k : ℝ → ℝ) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, |a k| * (C / ((k : ℝ) + 1)) := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC k _ hx_mem) (abs_nonneg _)
    _ = C * ∑ k ∈ Finset.range n, |a k| * (1 / ((k : ℝ) + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ C * ‖a‖ * Real.sqrt 2 := by
        linarith [mul_le_mul_of_nonneg_left hcs hC_nonneg,
          show C * (‖a‖ * Real.sqrt 2) = C * ‖a‖ * Real.sqrt 2 by ring]

/-- **Theorem 4.1** (`\label{theorem7}`, `\eqref{eq35}`): Under the hypothesis of `theorem7_of_lp2`,
`meanAntiderivativeNorm φ a n` is uniformly bounded in `n ≥ 1` for every `ε ∈ (0, 1)` and every
`a ∈ ℓ_{2 - ε}`. -/
theorem theorem7 {φ : ℕ → L2Unit}
    (hbound : ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∫ u in (0 : ℝ)..x, (φ n : ℝ → ℝ) u| ≤ C / ((n : ℝ) + 1))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a : lpSeq (conjP ε)) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm φ a n ≤ M :=
  bounded_lpSeq_of_lpSeq_two hε a (theorem7_of_lp2 hbound)

/-! ### Trigonometric system instantiation -/

private noncomputable def trigFun (n : ℕ) (x : ℝ) : ℝ := if n = 0 then 1
  else if Odd n then Real.sqrt 2 * Real.cos (2 * Real.pi * (((n / 2 : ℕ) : ℝ) + 1) * x)
  else Real.sqrt 2 * Real.sin (2 * Real.pi * ((((n - 1) / 2 : ℕ) : ℝ) + 1) * x)

private lemma trigFun_zero (x : ℝ) : trigFun 0 x = 1 := by simp [trigFun]

private lemma trigFun_two_mul_add_one (m : ℕ) (x : ℝ) :
    trigFun (2 * m + 1) x = Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * x) := by
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  simp [trigFun, hodd, show (2 * m + 1) / 2 = m by omega]

private lemma trigFun_two_mul_add_two (m : ℕ) (x : ℝ) :
    trigFun (2 * m + 2) x = Real.sqrt 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) := by
  have hnot_odd : ¬Odd (2 * m + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨m + 1, by omega⟩
  simp [trigFun, hnot_odd, show (2 * m + 1) / 2 = m by omega]

private lemma memLp_trigFun (n : ℕ) : MemLp (trigFun n) 2 unitMeasure := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hcont : Continuous (trigFun n) := by
    unfold trigFun; split_ifs
    · exact continuous_const
    · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    · exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  refine (memLp_top_of_bound hcont.aestronglyMeasurable (Real.sqrt 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
  rw [Real.norm_eq_abs]; unfold trigFun; split_ifs
  · rw [abs_one, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-- The classical real orthonormal trigonometric system on `[0, 1]`:
`trigSystem 0 = 1`, `trigSystem (2 * m + 1) x = √2 cos(2π (m + 1) x)`, and
`trigSystem (2 * m + 2) x = √2 sin(2π (m + 1) x)`. -/
noncomputable def trigSystem (n : ℕ) : L2Unit := (memLp_trigFun n).toLp (trigFun n)

private lemma trigSystem_coeFn_ae (n : ℕ) : (trigSystem n : ℝ → ℝ) =ᵐ[unitMeasure] trigFun n :=
  (memLp_trigFun n).coeFn_toLp

lemma trigSystem_zero_ae : (trigSystem 0 : ℝ → ℝ) =ᵐ[unitMeasure] fun _ ↦ 1 := by
  filter_upwards [trigSystem_coeFn_ae 0] with x hx; rw [hx, trigFun_zero]

lemma trigSystem_two_mul_add_one_ae (m : ℕ) :
    (trigSystem (2 * m + 1) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * x) := by
  filter_upwards [trigSystem_coeFn_ae (2 * m + 1)] with x hx; rw [hx, trigFun_two_mul_add_one]

lemma trigSystem_two_mul_add_two_ae (m : ℕ) :
    (trigSystem (2 * m + 2) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) := by
  filter_upwards [trigSystem_coeFn_ae (2 * m + 2)] with x hx; rw [hx, trigFun_two_mul_add_two]

private lemma integral_cos_two_pi_int_mul (N : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (N : ℝ) * x) = if N = 0 then 1 else 0 := by
  split_ifs with hN
  · subst hN; simp
  · set c : ℝ := 2 * Real.pi * (N : ℝ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hN)
    have hcomp :=
      intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) hc (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero] at hcomp
    have hsin : Real.sin c = 0 := by
      rw [show c = (N : ℝ) * (2 * Real.pi) by dsimp [c]; ring]
      simpa using Real.sin_int_mul_two_pi_sub 0 N
    change ∫ x in (0 : ℝ)..1, Real.cos (c * x) = 0; rw [hcomp, hsin]; simp

private lemma integral_sin_two_pi_int_mul (N : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (N : ℝ) * x) = 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · set c : ℝ := 2 * Real.pi * (N : ℝ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hN)
    have hcomp :=
      intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t) hc (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, integral_sin, Real.cos_zero] at hcomp
    have hcos : Real.cos c = 1 := by
      rw [show c = (N : ℝ) * (2 * Real.pi) by dsimp [c]; ring]; exact Real.cos_int_mul_two_pi N
    change ∫ x in (0 : ℝ)..1, Real.sin (c * x) = 0; rw [hcomp, hcos]; simp

private lemma integral_trigFun_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, trigFun m x * trigFun n x = if m = n then 1 else 0 := by
  have hdecomp : ∀ k : ℕ, k = 0 ∨ (∃ j : ℕ, k = 2 * j + 1) ∨ (∃ j : ℕ, k = 2 * j + 2) := fun k ↦ by
    rcases k with _ | k'; · exact Or.inl rfl
    rcases Nat.even_or_odd k' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    exacts [Or.inr (Or.inl ⟨j, by omega⟩), Or.inr (Or.inr ⟨j, by omega⟩)]
  have h2mul : ∀ u v : ℝ, (Real.sqrt 2 * u) * (Real.sqrt 2 * v) = 2 * (u * v) := fun u v ↦ by
    calc _ = (Real.sqrt 2 * Real.sqrt 2) * (u * v) := by ring
      _ = 2 * (u * v) := by rw [Real.mul_self_sqrt (by norm_num)]
  have hcont_cos : ∀ N : ℤ, IntervalIntegrable (fun x ↦ Real.cos (2 * Real.pi * (N : ℝ) * x))
      MeasureTheory.volume 0 1 := fun _ ↦
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hcont_sin : ∀ N : ℤ, IntervalIntegrable (fun x ↦ Real.sin (2 * Real.pi * (N : ℝ) * x))
      MeasureTheory.volume 0 1 := fun _ ↦
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have ha_sub : ∀ (j k : ℕ) (x : ℝ), 2 * Real.pi * ((j : ℝ) + 1) * x -
      2 * Real.pi * ((k : ℝ) + 1) * x = 2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * x :=
    fun _ _ _ ↦ by push_cast; ring
  have ha_add : ∀ (j k : ℕ) (x : ℝ), 2 * Real.pi * ((j : ℝ) + 1) * x +
      2 * Real.pi * ((k : ℝ) + 1) * x = 2 * Real.pi * (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * x :=
    fun _ _ _ ↦ by push_cast; ring
  have hcos_int : ∀ j : ℕ,
      ∫ x in (0 : ℝ)..1, Real.sqrt 2 * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * x) = 0 := fun j ↦ by
    rw [intervalIntegral.integral_const_mul,
      show (fun x ↦ Real.cos (2 * Real.pi * ((j : ℝ) + 1) * x)) =
        fun x ↦ Real.cos (2 * Real.pi * (((j : ℤ) + 1 : ℤ) : ℝ) * x) by ext x; push_cast; ring,
      integral_cos_two_pi_int_mul]; simp [show ((j : ℤ) + 1) ≠ 0 by omega]
  have hsin_int : ∀ j : ℕ,
      ∫ x in (0 : ℝ)..1, Real.sqrt 2 * Real.sin (2 * Real.pi * ((j : ℝ) + 1) * x) = 0 := fun j ↦ by
    rw [intervalIntegral.integral_const_mul,
      show (fun x ↦ Real.sin (2 * Real.pi * ((j : ℝ) + 1) * x)) =
        fun x ↦ Real.sin (2 * Real.pi * (((j : ℤ) + 1 : ℤ) : ℝ) * x) by ext x; push_cast; ring,
      integral_sin_two_pi_int_mul, mul_zero]
  have hcc_ss : ∀ (sgn : ℝ) (f : ℝ → ℝ),
      (∀ α β, 2 * (f α * f β) = Real.cos (α - β) + sgn * Real.cos (α + β)) →
      ∀ j k : ℕ, ∫ x in (0 : ℝ)..1, (Real.sqrt 2 * f (2 * Real.pi * ((j : ℝ) + 1) * x)) *
        (Real.sqrt 2 * f (2 * Real.pi * ((k : ℝ) + 1) * x)) = if j = k then 1 else 0 := by
    intro sgn f hf j k
    simp_rw [show ∀ x : ℝ, (Real.sqrt 2 * f (2 * Real.pi * ((j : ℝ) + 1) * x)) *
        (Real.sqrt 2 * f (2 * Real.pi * ((k : ℝ) + 1) * x)) =
        Real.cos (2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * x) +
        sgn * Real.cos (2 * Real.pi * (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * x) by
      intro x; rw [h2mul, hf, ha_sub, ha_add]]
    rw [intervalIntegral.integral_add (hcont_cos _) ((hcont_cos _).const_mul sgn),
      intervalIntegral.integral_const_mul, integral_cos_two_pi_int_mul,
      integral_cos_two_pi_int_mul]
    simp [show (j : ℤ) + (k : ℤ) + 2 ≠ 0 by omega, show ((j : ℤ) - (k : ℤ) = 0) ↔ j = k by omega]
  have hcs_prod : ∀ j k : ℕ,
      ∫ x in (0 : ℝ)..1, (Real.sqrt 2 * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * x)) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((k : ℝ) + 1) * x)) = 0 := by
    intro j k
    have hprod : ∀ x : ℝ, (Real.sqrt 2 * Real.cos (2 * Real.pi * ((j : ℝ) + 1) * x)) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((k : ℝ) + 1) * x)) =
        Real.sin (2 * Real.pi * (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * x) -
        Real.sin (2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * x) := fun x ↦ by
      have h1 := Real.sin_add (2 * Real.pi * ((j : ℝ) + 1) * x) (2 * Real.pi * ((k : ℝ) + 1) * x)
      have h2 := Real.sin_sub (2 * Real.pi * ((j : ℝ) + 1) * x) (2 * Real.pi * ((k : ℝ) + 1) * x)
      rw [ha_add] at h1; rw [ha_sub] at h2; rw [h2mul]; linarith
    simp_rw [hprod]; rw [intervalIntegral.integral_sub (hcont_sin _) (hcont_sin _),
      integral_sin_two_pi_int_mul, integral_sin_two_pi_int_mul, sub_self]
  rcases hdecomp m with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases hdecomp n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [trigFun_zero]
  · simp [trigFun_zero, trigFun_two_mul_add_one, hcos_int k]
  · simp [trigFun_zero, trigFun_two_mul_add_two, hsin_int k]
  · simp [trigFun_zero, trigFun_two_mul_add_one, hcos_int j]
  · simp [trigFun_two_mul_add_one, hcc_ss 1 Real.cos (fun α β ↦ by
      linarith [Real.cos_sub α β, Real.cos_add α β])]
  · simp [trigFun_two_mul_add_one, trigFun_two_mul_add_two, hcs_prod]; omega
  · simp [trigFun_zero, trigFun_two_mul_add_two, hsin_int j]
  · simp_rw [trigFun_two_mul_add_two, trigFun_two_mul_add_one, mul_comm (Real.sqrt 2 * Real.sin _)]
    simp [hcs_prod]; omega
  · simp [trigFun_two_mul_add_two, hcc_ss (-1) Real.sin (fun α β ↦ by
      linarith [Real.cos_sub α β, Real.cos_add α β])]

/-- Orthonormality of `trigSystem` in `L²([0, 1])`. -/
theorem orthonormal_trigSystem : Orthonormal ℝ trigSystem := by
  have hinner : ∀ m n : ℕ, inner ℝ (trigSystem m) (trigSystem n) = if m = n then 1 else 0 := by
    intro m n; rw [MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((trigSystem m : ℝ → ℝ) x) ((trigSystem n : ℝ → ℝ) x))
        =ᵐ[unitMeasure] fun x ↦ trigFun m x * trigFun n x := by
      filter_upwards [trigSystem_coeFn_ae m, trigSystem_coeFn_ae n] with x hm hn
      rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [MeasureTheory.integral_congr_ae hae, unitMeasure_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]; exact integral_trigFun_mul m n
  refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
  · have h1 := hinner n n; simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (trigSystem n)]
  · exact (hinner m n).trans (ite_eq_right_iff.mpr (fun h ↦ absurd h hmn))

/-- Uniform antiderivative decay `|∫₀ˣ trigSystem n(u) du| ≤ C / (n + 1)` on `[0, 1]`. -/
theorem trigSystem_antiderivative_bound :
    ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∫ u in (0 : ℝ)..x, (trigSystem n : ℝ → ℝ) u| ≤ C / ((n : ℝ) + 1) := by
  refine ⟨4, fun n x hx ↦ ?_⟩
  rw [integral_subinterval_eq_of_ae hx (trigSystem_coeFn_ae n)]
  have hsqrt2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
  rcases n with _ | n'
  · simp only [trigFun_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      Nat.cast_zero, zero_add, div_one]; rw [abs_of_nonneg hx.1]; exact hx.2.trans (by norm_num)
  · rcases Nat.even_or_odd n' with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 1 = 2 * m + 1 by omega]; simp_rw [trigFun_two_mul_add_one]
      rw [intervalIntegral.integral_const_mul]
      set ω : ℝ := 2 * Real.pi * ((m : ℝ) + 1); have hω_pos : 0 < ω := by positivity
      have hcomp := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) hω_pos.ne'
        (a := (0 : ℝ)) (b := x)
      simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hcomp
      change |Real.sqrt 2 * ∫ u in (0 : ℝ)..x, Real.cos (ω * u)| ≤ _
      rw [hcomp, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (inv_nonneg.mpr hω_pos.le)]
      have hdenom : ((2 * m + 1 : ℕ) : ℝ) + 1 ≤ ω := by
        dsimp [ω]; push_cast; have := Real.two_le_pi; nlinarith
      calc Real.sqrt 2 * (ω⁻¹ * |Real.sin (ω * x)|) ≤ 2 * (ω⁻¹ * 1) := mul_le_mul hsqrt2
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (inv_nonneg.mpr hω_pos.le))
              (by positivity) zero_le_two
        _ = 2 / ω := by ring
        _ ≤ 4 / (((2 * m + 1 : ℕ) : ℝ) + 1) :=
            (div_le_div_of_nonneg_left zero_le_two (by positivity) hdenom).trans
              (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]; simp_rw [trigFun_two_mul_add_two]
      rw [intervalIntegral.integral_const_mul]
      set ω : ℝ := 2 * Real.pi * ((m : ℝ) + 1); have hω_pos : 0 < ω := by positivity
      have hcomp := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t) hω_pos.ne'
        (a := (0 : ℝ)) (b := x)
      simp only [mul_zero, integral_sin, Real.cos_zero, smul_eq_mul] at hcomp
      change |Real.sqrt 2 * ∫ u in (0 : ℝ)..x, Real.sin (ω * u)| ≤ _
      rw [hcomp, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (inv_nonneg.mpr hω_pos.le)]
      have h1 : |(1 : ℝ)| = 1 := by norm_num
      have hcos_le : |1 - Real.cos (ω * x)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (ω * x)])
      have hdenom : ((2 * m + 2 : ℕ) : ℝ) + 1 ≤ ω := by
        dsimp [ω]; push_cast; have := Real.two_le_pi; nlinarith
      calc Real.sqrt 2 * (ω⁻¹ * |1 - Real.cos (ω * x)|) ≤ 2 * (ω⁻¹ * 2) :=
            mul_le_mul hsqrt2 (mul_le_mul_of_nonneg_left hcos_le (inv_nonneg.mpr hω_pos.le))
              (by positivity) zero_le_two
        _ = 4 / ω := by ring
        _ ≤ 4 / (((2 * m + 2 : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom

/-- Uniform boundedness of `meanAntiderivativeNorm trigSystem a n` for `a ∈ ℓ_{2 - ε}`
(`ε ∈ (0, 1)`), obtained by applying Theorem 4.1 (`theorem7`). -/
theorem trigSystem_meanAntiderivativeNorm_bounded {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (a : lpSeq (conjP ε)) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm trigSystem a n ≤ M :=
  theorem7 trigSystem_antiderivative_bound hε a

/-! ### Haar system instantiation and Theorem 4.2 (`\label{theorem8}`) -/

private noncomputable def haarFun (n : ℕ) (x : ℝ) : ℝ := if n = 0 then 1
  else
    let m := Nat.log 2 n; let j := n - 2 ^ m
    if x ∈ Set.Ico ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) then
      (2 : ℝ) ^ ((m : ℝ) / 2)
    else if x ∈ Set.Ico (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) then
      -((2 : ℝ) ^ ((m : ℝ) / 2))
    else 0

private lemma haarFun_zero (x : ℝ) : haarFun 0 x = 1 := by simp [haarFun]

private lemma haarFun_dyadic {m j : ℕ} (hj : j < 2 ^ m) (x : ℝ) :
    haarFun (2 ^ m + j) x =
      if x ∈ Set.Ico ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) then
        (2 : ℝ) ^ ((m : ℝ) / 2)
      else if x ∈ Set.Ico (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) then
        -((2 : ℝ) ^ ((m : ℝ) / 2))
      else 0 := by
  have hne : 2 ^ m + j ≠ 0 := by have := Nat.two_pow_pos m; omega
  have hlog : Nat.log 2 (2 ^ m + j) = m :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) hne).mpr
      (by rw [pow_succ']; omega))) (Nat.le_log_of_pow_le (by norm_num) (by omega))
  simp [haarFun, hlog]

private lemma memLp_haarFun (n : ℕ) : MemLp (haarFun n) 2 unitMeasure := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hmeas : Measurable (haarFun n) := by
    unfold haarFun; split_ifs
    · exact measurable_const
    · exact Measurable.ite measurableSet_Ico measurable_const
        (Measurable.ite measurableSet_Ico measurable_const measurable_const)
  let B : ℝ := max 1 ((2 : ℝ) ^ (((Nat.log 2 n : ℕ) : ℝ) / 2))
  refine (memLp_top_of_bound hmeas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ ?_)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
  rw [Real.norm_eq_abs]; unfold haarFun; split_ifs
  · rw [abs_one]; exact le_max_left _ _
  · dsimp only; split_ifs
    · rw [abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]; exact le_max_right _ _
    · rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]; exact le_max_right _ _
    · rw [abs_zero]; exact le_trans zero_le_one (le_max_left _ _)

/-- The canonical real orthonormal Haar system on `[0, 1]`:
`haarSystem 0 = 1`, and for `n = 2^m + j` (`0 ≤ j < 2^m`), `haarSystem n` takes values
`2^{m/2}` on `[j / 2^m, (j + 1/2) / 2^m)`, `-2^{m/2}` on `[(j + 1/2) / 2^m, (j + 1) / 2^m)`,
and `0` elsewhere. -/
noncomputable def haarSystem (n : ℕ) : L2Unit := (memLp_haarFun n).toLp (haarFun n)

private lemma haarSystem_coeFn_ae (n : ℕ) : (haarSystem n : ℝ → ℝ) =ᵐ[unitMeasure] haarFun n :=
  (memLp_haarFun n).coeFn_toLp

lemma haarSystem_zero_ae : (haarSystem 0 : ℝ → ℝ) =ᵐ[unitMeasure] fun _ ↦ 1 := by
  filter_upwards [haarSystem_coeFn_ae 0] with x hx; rw [hx, haarFun_zero]

lemma haarSystem_dyadic_ae {m j : ℕ} (hj : j < 2 ^ m) :
    (haarSystem (2 ^ m + j) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ if x ∈ Set.Ico ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) then
          (2 : ℝ) ^ ((m : ℝ) / 2)
        else if x ∈ Set.Ico (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) then
          -((2 : ℝ) ^ ((m : ℝ) / 2))
        else 0 := by
  filter_upwards [haarSystem_coeFn_ae (2 ^ m + j)] with x hx; rw [hx, haarFun_dyadic hj]

private lemma integral_Ico_of_le_left {u v a b : ℝ} (c : ℝ) (huv : u ≤ v) (hva : v ≤ a) :
    ∫ x in u..v, (if x ∈ Set.Ico a b then c else 0) = 0 := by
  rw [intervalIntegral.integral_of_le huv]
  have hae : (fun x ↦ if x ∈ Set.Ico a b then c else (0 : ℝ))
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioc u v)] fun _ ↦ 0 := by
    have hne : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc u v), x ∈ ({a} : Set ℝ)ᶜ :=
      MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self
        (compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton a))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, hne] with x hx hxa
    rw [Set.mem_Ioc] at hx; rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hxa
    exact ite_eq_right_iff.mpr fun hmem ↦
      absurd (le_antisymm (hx.2.trans hva) (Set.mem_Ico.mp hmem).1) hxa
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]

private lemma integral_Ico_of_subset {u v a b : ℝ} (c : ℝ)
    (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v) :
    ∫ x in u..v, (if x ∈ Set.Ico a b then c else 0) = c * (b - a) := by
  rw [intervalIntegral.integral_of_le (hua.trans (hab.trans hbv)),
    show (fun x ↦ if x ∈ Set.Ico a b then c else (0 : ℝ)) = (Set.Ico a b).indicator (fun _ ↦ c) by
      ext x; simp [Set.indicator],
    MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.integral_const,
    Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.restrict_apply measurableSet_Ico]
  have hinter : Set.Ico a b ∩ Set.Ioc u v = Set.Ico a b \ {u} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h3, _⟩ ↦ ⟨h1, ne_of_gt h3⟩,
      fun ⟨h1, hne⟩ ↦ ⟨h1, lt_of_le_of_ne (hua.trans h1.1) (Ne.symm hne), h1.2.le.trans hbv⟩⟩
  rw [hinter, MeasureTheory.measure_sdiff_null (MeasureTheory.measure_singleton u),
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]

private lemma integral_Ico_of_superset {u v a b : ℝ} (c : ℝ)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    ∫ x in u..v, (if x ∈ Set.Ico a b then c else 0) = c * (v - u) := by
  rw [intervalIntegral.integral_of_le huv]
  have hae : (fun x ↦ if x ∈ Set.Ico a b then c else 0)
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioc u v)] fun _ ↦ c := by
    have hne : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc u v), x ∈ ({v} : Set ℝ)ᶜ :=
      MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self
        (compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton v))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, hne] with x hx hxv
    simp only [Set.mem_Ioc, Set.mem_compl_iff, Set.mem_singleton_iff] at hx hxv
    exact ite_eq_left_iff.mpr fun hnot ↦
      absurd ⟨hau.trans hx.1.le, (lt_of_le_of_ne hx.2 hxv).trans_le hvb⟩ hnot
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv),
    smul_eq_mul, mul_comm]

private lemma intervalIntegrable_const_Ico (u v a b c : ℝ) :
    IntervalIntegrable (fun x ↦ if x ∈ Set.Ico a b then c else 0) MeasureTheory.volume u v := by
  rw [show (fun x ↦ if x ∈ Set.Ico a b then c else 0) = (Set.Ico a b).indicator (fun _ ↦ c) by
    ext x; simp [Set.indicator]]
  exact ((integrableOn_const (μ := MeasureTheory.volume) (C := c)
    (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico).intervalIntegrable

private lemma integral_zero_to_Ico_mid {x a b c : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    ∫ u in (0 : ℝ)..x, (if u ∈ Set.Ico a b then c else 0) = c * (x - a) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const_Ico 0 a a b c) (intervalIntegrable_const_Ico a x a b c),
    integral_Ico_of_le_left c ha le_rfl, integral_Ico_of_superset c le_rfl hax hxb, zero_add]

private lemma haarFun_dyadic_split {m j : ℕ} (hj : j < 2 ^ m) (x : ℝ) :
    haarFun (2 ^ m + j) x =
      (if x ∈ Set.Ico ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) then
        (2 : ℝ) ^ ((m : ℝ) / 2) else 0) +
      (if x ∈ Set.Ico (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) then
        -((2 : ℝ) ^ ((m : ℝ) / 2)) else 0) := by
  rw [haarFun_dyadic hj]; split_ifs with h1 h2; · exfalso; linarith [h1.2, h2.1]
  all_goals ring

private lemma integral_haarFun_dyadic {m j : ℕ} (hj : j < 2 ^ m) :
    ∫ x in (0 : ℝ)..1, haarFun (2 ^ m + j) x = 0 := by
  let a : ℝ := (j : ℝ) / (2 : ℝ) ^ m; let mid : ℝ := ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m
  let b : ℝ := ((j : ℝ) + 1) / (2 : ℝ) ^ m; let h : ℝ := (2 : ℝ) ^ ((m : ℝ) / 2)
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ham : a ≤ mid := by dsimp [a, mid]; exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  have hmb : mid ≤ b := by dsimp [mid, b]; exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  have hb1 : b ≤ 1 := by
    dsimp [b]; rw [div_le_one hp_pos]; exact_mod_cast (by omega : j + 1 ≤ 2 ^ m)
  simp_rw [haarFun_dyadic_split hj]
  rw [intervalIntegral.integral_add (intervalIntegrable_const_Ico _ _ _ _ _)
    (intervalIntegrable_const_Ico _ _ _ _ _), integral_Ico_of_subset h ha0 ham (hmb.trans hb1),
    integral_Ico_of_subset (-h) (ha0.trans ham) hmb hb1]
  dsimp [a, mid, b, h]; ring

private lemma haarFun_supp_subset {m j : ℕ} (hj : j < 2 ^ m) {x : ℝ}
    (hx : haarFun (2 ^ m + j) x ≠ 0) :
    x ∈ Set.Ico ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) := by
  rw [haarFun_dyadic hj] at hx; have hp_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  split_ifs at hx with h1 h2
  · exact ⟨h1.1, lt_trans h1.2 (div_lt_div_of_pos_right (by linarith) hp_pos)⟩
  · exact ⟨le_trans (div_le_div_of_nonneg_right (by linarith) hp_pos.le) h2.1, h2.2⟩
  · exact absurd rfl hx

private lemma integral_haarFun_mul (n₁ n₂ : ℕ) :
    ∫ x in (0 : ℝ)..1, haarFun n₁ x * haarFun n₂ x = if n₁ = n₂ then 1 else 0 := by
  have hdecomp : ∀ n : ℕ, n = 0 ∨ ∃ m j : ℕ, j < 2 ^ m ∧ n = 2 ^ m + j := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hne; · exact Or.inl rfl
    refine Or.inr ⟨Nat.log 2 n, n - 2 ^ Nat.log 2 n, ?_,
      (Nat.add_sub_of_le (Nat.pow_log_le_self 2 hne)).symm⟩
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ'] at hlt; have := Nat.pow_log_le_self 2 hne; omega
  have horth_diff : ∀ {m₁ j₁ m₂ j₂ : ℕ}, j₁ < 2 ^ m₁ → j₂ < 2 ^ m₂ → m₁ < m₂ →
      ∫ x in (0 : ℝ)..1, haarFun (2 ^ m₁ + j₁) x * haarFun (2 ^ m₂ + j₂) x = 0 := by
    intro m₁ j₁ m₂ j₂ hj₁ hj₂ hm12
    let u : ℝ := (j₂ : ℝ) / (2 : ℝ) ^ m₂; let v : ℝ := ((j₂ : ℝ) + 1) / (2 : ℝ) ^ m₂
    have hno_jump : ∀ k : ℕ,
        ¬(u < (k : ℝ) / (2 : ℝ) ^ (m₁ + 1) ∧ (k : ℝ) / (2 : ℝ) ^ (m₁ + 1) < v) := by
      intro k ⟨hlo, hhi⟩; let d : ℕ := 2 ^ (m₂ - (m₁ + 1))
      have h2m2 : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ (m₁ + 1) * (d : ℝ) := by
        exact_mod_cast (show 2 ^ m₂ = 2 ^ (m₁ + 1) * d by
          dsimp [d]; rw [← pow_add, Nat.add_sub_of_le (by omega)])
      dsimp [u, v] at hlo hhi; rw [h2m2, div_lt_div_iff₀ (by positivity) (by positivity)] at hlo hhi
      have hp : (0 : ℝ) < (2 : ℝ) ^ (m₁ + 1) := by positivity
      have h1 : (j₂ : ℝ) < ((k * d : ℕ) : ℝ) := by push_cast; nlinarith
      have h2 : ((k * d : ℕ) : ℝ) < ((j₂ + 1 : ℕ) : ℝ) := by push_cast; nlinarith
      have := Nat.cast_lt.mp h1; have := Nat.cast_lt.mp h2; omega
    have hconst : ∀ x : ℝ, haarFun (2 ^ m₁ + j₁) x * haarFun (2 ^ m₂ + j₂) x =
        haarFun (2 ^ m₁ + j₁) u * haarFun (2 ^ m₂ + j₂) x := fun x ↦ by
      by_cases hxu : x ∈ Set.Ico u v
      · congr 1; rw [haarFun_dyadic hj₁, haarFun_dyadic hj₁]
        have hpow : (2 : ℝ) ^ (m₁ + 1) = (2 : ℝ) ^ m₁ * 2 := by ring
        have h_lt : ∀ k : ℕ,
            ((x < (k : ℝ) / (2 : ℝ) ^ (m₁ + 1)) ↔ (u < (k : ℝ) / (2 : ℝ) ^ (m₁ + 1))) := fun k ↦ by
          rcases hxu with ⟨hux, hxv⟩
          constructor <;> intro h <;> by_contra hnot <;> push Not at hnot <;>
            exact hno_jump k ⟨by linarith, by linarith⟩
        have h_le : ∀ k : ℕ,
            (((k : ℝ) / (2 : ℝ) ^ (m₁ + 1) ≤ x) ↔ ((k : ℝ) / (2 : ℝ) ^ (m₁ + 1) ≤ u)) :=
          fun k ↦ by rw [← not_lt, ← not_lt, h_lt k]
        rw [show (j₁ : ℝ) / (2 : ℝ) ^ m₁ = ((2 * j₁ : ℕ) : ℝ) / (2 : ℝ) ^ (m₁ + 1) by
              rw [hpow]; push_cast; ring,
          show ((j₁ : ℝ) + 1 / 2) / (2 : ℝ) ^ m₁ = ((2 * j₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m₁ + 1) by
              rw [hpow]; push_cast; field_simp,
          show ((j₁ : ℝ) + 1) / (2 : ℝ) ^ m₁ = ((2 * j₁ + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m₁ + 1) by
              rw [hpow]; push_cast; field_simp]
        simp only [Set.mem_Ico, h_le (2 * j₁), h_lt (2 * j₁ + 1), h_le (2 * j₁ + 1),
          h_lt (2 * j₁ + 2)]
      · have h0 : haarFun (2 ^ m₂ + j₂) x = 0 := by
          by_contra hne; exact hxu (haarFun_supp_subset hj₂ hne)
        rw [h0, mul_zero, mul_zero]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const_mul, integral_haarFun_dyadic hj₂, mul_zero]
  rcases hdecomp n₁ with rfl | ⟨m₁, j₁, hj₁, rfl⟩ <;>
    rcases hdecomp n₂ with rfl | ⟨m₂, j₂, hj₂, rfl⟩
  · simp [haarFun_zero]
  · simp only [haarFun_zero, one_mul, integral_haarFun_dyadic hj₂]
    rw [ite_eq_right_iff.mpr (by have := Nat.two_pow_pos m₂; omega)]
  · simp only [haarFun_zero, mul_one, integral_haarFun_dyadic hj₁]
    rw [ite_eq_right_iff.mpr (by have := Nat.two_pow_pos m₁; omega)]
  · rcases lt_trichotomy m₁ m₂ with hm12 | rfl | hm21
    · have hne : 2 ^ m₁ + j₁ ≠ 2 ^ m₂ + j₂ := by
        have h1 : 2 ^ m₁ + j₁ < 2 ^ (m₁ + 1) := by rw [pow_succ']; omega
        have h2 : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.two_pow_pos m₁; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; exact horth_diff hj₁ hj₂ hm12
    · by_cases hjk : j₁ = j₂
      · subst hjk; simp only [↓reduceIte]; have hp_pos : (0 : ℝ) < (2 : ℝ) ^ m₁ := by positivity
        have hpow_sq : ((2 : ℝ) ^ ((m₁ : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ m₁ := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m₁ : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
            show (m₁ : ℝ) / 2 * (2 : ℕ) = (m₁ : ℝ) by push_cast; ring, Real.rpow_natCast]
        have hsq : ∀ x : ℝ, haarFun (2 ^ m₁ + j₁) x * haarFun (2 ^ m₁ + j₁) x =
            if x ∈ Set.Ico ((j₁ : ℝ) / (2 : ℝ) ^ m₁) (((j₁ : ℝ) + 1) / (2 : ℝ) ^ m₁) then
              (2 : ℝ) ^ m₁ else 0 := fun x ↦ by
          rw [haarFun_dyadic hj₁]
          by_cases h1 : x ∈ Set.Ico ((j₁ : ℝ) / (2 : ℝ) ^ m₁) (((j₁ : ℝ) + 1 / 2) / (2 : ℝ) ^ m₁)
          · have h1' : x ∈ Set.Ico ((j₁ : ℝ) / (2 : ℝ) ^ m₁) (((j₁ : ℝ) + 1) / (2 : ℝ) ^ m₁) :=
              ⟨h1.1, lt_trans h1.2 (div_lt_div_of_pos_right (by linarith) hp_pos)⟩
            simp only [h1, h1', ↓reduceIte, ← sq, hpow_sq]
          · by_cases h2 :
                x ∈ Set.Ico (((j₁ : ℝ) + 1 / 2) / (2 : ℝ) ^ m₁) (((j₁ : ℝ) + 1) / (2 : ℝ) ^ m₁)
            · have h2' : x ∈ Set.Ico ((j₁ : ℝ) / (2 : ℝ) ^ m₁) (((j₁ : ℝ) + 1) / (2 : ℝ) ^ m₁) :=
                ⟨le_trans (div_le_div_of_nonneg_right (by linarith) hp_pos.le) h2.1, h2.2⟩
              simp only [h1, h2, h2', ↓reduceIte, ← sq, neg_sq, hpow_sq]
            · have hnot :
                  x ∉ Set.Ico ((j₁ : ℝ) / (2 : ℝ) ^ m₁) (((j₁ : ℝ) + 1) / (2 : ℝ) ^ m₁) :=
                fun h3 ↦ (lt_or_ge x (((j₁ : ℝ) + 1 / 2) / (2 : ℝ) ^ m₁)).elim
                  (fun hlt ↦ h1 ⟨h3.1, hlt⟩) (fun hge ↦ h2 ⟨hge, h3.2⟩)
              simp only [h1, h2, hnot, ↓reduceIte, mul_zero]
        simp_rw [hsq]; rw [integral_Ico_of_subset ((2 : ℝ) ^ m₁) (by positivity)
              (div_le_div_of_nonneg_right (by linarith) hp_pos.le)
              (by rw [div_le_one hp_pos]; exact_mod_cast (by omega : j₁ + 1 ≤ 2 ^ m₁)),
          show ((j₁ : ℝ) + 1) / (2 : ℝ) ^ m₁ - (j₁ : ℝ) / (2 : ℝ) ^ m₁ = ((2 : ℝ) ^ m₁)⁻¹ by
            rw [← sub_div, add_sub_cancel_left, one_div],
          mul_inv_cancel₀ hp_pos.ne']
      · rw [ite_eq_right_iff.mpr (by intro h; omega)]
        have hzero : ∀ x : ℝ, haarFun (2 ^ m₁ + j₁) x * haarFun (2 ^ m₁ + j₂) x = 0 := fun x ↦ by
          by_cases hx1 : haarFun (2 ^ m₁ + j₁) x = 0; · rw [hx1, zero_mul]
          by_cases hx2 : haarFun (2 ^ m₁ + j₂) x = 0; · rw [hx2, mul_zero]
          exfalso; have hi1 := haarFun_supp_subset hj₁ hx1; have hi2 := haarFun_supp_subset hj₂ hx2
          have hp_pos : (0 : ℝ) < (2 : ℝ) ^ m₁ := by positivity
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hj12 : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at hj12; linarith [hi1.2, hi2.1, div_le_div_of_nonneg_right hj12 hp_pos.le]
          · have hj21 : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at hj21; linarith [hi2.2, hi1.1, div_le_div_of_nonneg_right hj21 hp_pos.le]
        simp [hzero]
    · have hne : 2 ^ m₁ + j₁ ≠ 2 ^ m₂ + j₂ := by
        have h1 : 2 ^ m₂ + j₂ < 2 ^ (m₂ + 1) := by rw [pow_succ']; omega
        have h2 : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.two_pow_pos m₂; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      simp_rw [mul_comm (haarFun (2 ^ m₁ + j₁) _)]; exact horth_diff hj₂ hj₁ hm21

/-- Orthonormality of `haarSystem` in `L²([0, 1])`. -/
theorem orthonormal_haarSystem : Orthonormal ℝ haarSystem := by
  have hinner :
      ∀ n₁ n₂ : ℕ, inner ℝ (haarSystem n₁) (haarSystem n₂) = if n₁ = n₂ then 1 else 0 := by
    intro n₁ n₂; rw [MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((haarSystem n₁ : ℝ → ℝ) x) ((haarSystem n₂ : ℝ → ℝ) x))
        =ᵐ[unitMeasure] fun x ↦ haarFun n₁ x * haarFun n₂ x := by
      filter_upwards [haarSystem_coeFn_ae n₁, haarSystem_coeFn_ae n₂] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [MeasureTheory.integral_congr_ae hae, unitMeasure_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]; exact integral_haarFun_mul n₁ n₂
  refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
  · have h1 := hinner n n; simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (haarSystem n)]
  · exact (hinner m n).trans (ite_eq_right_iff.mpr (fun h ↦ absurd h hmn))

private lemma haarFun_dyadic_antiderivative_bound {m j : ℕ} (hj : j < 2 ^ m)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (x ∉ Set.Ioo ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) →
      ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u = 0) ∧
    |∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u| ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  let a : ℝ := (j : ℝ) / (2 : ℝ) ^ m; let mid : ℝ := ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m
  let b : ℝ := ((j : ℝ) + 1) / (2 : ℝ) ^ m; let h : ℝ := (2 : ℝ) ^ ((m : ℝ) / 2)
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ham : a ≤ mid := by dsimp [a, mid]; exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  have hmb : mid ≤ b := by dsimp [mid, b]; exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  have hint_0x : ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u =
      (∫ u in (0 : ℝ)..x, if u ∈ Set.Ico a mid then h else 0) +
      (∫ u in (0 : ℝ)..x, if u ∈ Set.Ico mid b then -h else 0) := by
    simp_rw [haarFun_dyadic_split hj]
    exact intervalIntegral.integral_add (intervalIntegrable_const_Ico _ _ _ _ _)
      (intervalIntegrable_const_Ico _ _ _ _ _)
  have h_seg : ∀ u v : ℝ, u ≤ v → v - u ≤ (1 / 2) / (2 : ℝ) ^ m →
      |h * (v - u)| ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) := fun u v huv hdiff ↦ by
    have hstep1 : (1 / 2 : ℝ) / (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div]
      exact div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) hp_pos.le
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (sub_nonneg.mpr huv))]
    calc h * (v - u) ≤ h * ((1 / 2) / (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg zero_le_two _)
      _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (-(m : ℝ) / 2) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have h_le_a : x ≤ a → ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u = 0 := fun hxa ↦ by
    rw [hint_0x, integral_Ico_of_le_left h hx.1 hxa,
      integral_Ico_of_le_left (-h) hx.1 (hxa.trans ham), add_zero]
  have h_ge_b : b ≤ x → ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u = 0 := fun hbx ↦ by
    rw [hint_0x, integral_Ico_of_subset h ha0 ham (hmb.trans hbx),
      integral_Ico_of_subset (-h) (ha0.trans ham) hmb hbx]; dsimp [a, mid, b, h]; ring
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hxa | hbx; exacts [h_le_a hxa, h_ge_b hbx]
  · rcases le_total x a with hxa | hax
    · rw [h_le_a hxa, abs_zero]; exact Real.rpow_nonneg zero_le_two _
    · rcases le_total x mid with hxm | hmx
      · rw [hint_0x, integral_zero_to_Ico_mid ha0 hax hxm,
          integral_Ico_of_le_left (-h) hx.1 hxm, add_zero]
        have hma : mid - a = (1 / 2) / (2 : ℝ) ^ m := by dsimp [a, mid]; ring
        exact h_seg a x hax (by linarith)
      · rcases le_total x b with hxb | hbx
        · have hint_x : ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u = h * (b - x) := by
            rw [hint_0x, integral_Ico_of_subset h ha0 ham hmx,
              integral_zero_to_Ico_mid (ha0.trans ham) hmx hxb]; dsimp [a, mid, b, h]; ring
          have hbm : b - mid = (1 / 2) / (2 : ℝ) ^ m := by dsimp [mid, b]; ring
          rw [hint_x]; exact h_seg x b hxb (by linarith)
        · rw [h_ge_b hbx, abs_zero]; exact Real.rpow_nonneg zero_le_two _

/-- **Dyadic block antiderivative bound** (Alexits, Ch. I, §6, p. 54): for every `m : ℕ`,
`a : ℕ → ℝ`, and `x ∈ [0, 1]`,
`|∫₀ˣ ∑_{k = 2^m}^{2^{m+1}-1} a_k χ_k(u) du| ≤ 2^{-m/2} (∑_{k = 2^m}^{2^{m+1}-1} a_k²)^{1/2}`. -/
theorem haar_dyadic_block_antiderivative_le (m : ℕ) (a : ℕ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u| ≤
      (2 : ℝ) ^ (-(m : ℝ) / 2) *
        Real.sqrt (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (a k) ^ 2) := by
  have hico_eq : Finset.Ico (2 ^ m) (2 ^ (m + 1)) =
      (Finset.range (2 ^ m)).image (fun j ↦ 2 ^ m + j) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 2 ^ m, by rw [pow_succ'] at h2; omega, by omega⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨by omega, by rw [pow_succ']; omega⟩⟩
  have hsum_reidx : ∀ g : ℕ → ℝ, ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g k =
      ∑ j ∈ Finset.range (2 ^ m), g (2 ^ m + j) := fun g ↦ by
    rw [hico_eq, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
  rw [hsum_reidx (fun k ↦ (a k) ^ 2)]
  have hint_eq : (∫ u in (0 : ℝ)..x,
        ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u) =
      ∑ j ∈ Finset.range (2 ^ m), a (2 ^ m + j) * ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u := by
    simp_rw [hsum_reidx (fun k ↦ a k * (haarSystem k : ℝ → ℝ) _)]; rw [intervalIntegral_sum]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [intervalIntegral.integral_const_mul,
          integral_subinterval_eq_of_ae hx (haarSystem_coeFn_ae (2 ^ m + j))]
    · intro j _
      refine ((intervalIntegrable_of_L2Unit (haarSystem (2 ^ m + j))).const_mul _).mono_set ?_
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hx.2
  rw [hint_eq]
  by_cases hex : ∃ j₀ ∈ Finset.range (2 ^ m),
      x ∈ Set.Ioo ((j₀ : ℝ) / (2 : ℝ) ^ m) (((j₀ : ℝ) + 1) / (2 : ℝ) ^ m)
  · obtain ⟨j₀, hj₀_mem, hj₀_in⟩ := hex
    have hsingle :
        ∑ j ∈ Finset.range (2 ^ m), a (2 ^ m + j) * ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u =
          a (2 ^ m + j₀) * ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j₀) u := by
      refine Finset.sum_eq_single j₀ (fun j hj_mem hjj₀ ↦ ?_) (fun hnot ↦ absurd hj₀_mem hnot)
      have hnot_in : x ∉ Set.Ioo ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) := by
        intro hx_j; have hp_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        rcases lt_or_gt_of_ne hjj₀ with hlt | hgt
        · have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (j₀ : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hj1; linarith [hx_j.2, hj₀_in.1, div_le_div_of_nonneg_right hj1 hp_pos.le]
        · have hj1 : ((j₀ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hj1; linarith [hj₀_in.2, hx_j.1, div_le_div_of_nonneg_right hj1 hp_pos.le]
      rw [(haarFun_dyadic_antiderivative_bound (Finset.mem_range.mp hj_mem) hx).1 hnot_in, mul_zero]
    rw [hsingle, abs_mul, mul_comm]
    have hcoeff_le : |a (2 ^ m + j₀)| ≤
        Real.sqrt (∑ j ∈ Finset.range (2 ^ m), (a (2 ^ m + j)) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun j ↦ (a (2 ^ m + j)) ^ 2) (fun _ _ ↦ sq_nonneg _) hj₀_mem)
    exact mul_le_mul (haarFun_dyadic_antiderivative_bound (Finset.mem_range.mp hj₀_mem) hx).2
      hcoeff_le (abs_nonneg _) (Real.rpow_nonneg zero_le_two _)
  · push Not at hex
    have hzero :
        ∑ j ∈ Finset.range (2 ^ m), a (2 ^ m + j) * ∫ u in (0 : ℝ)..x, haarFun (2 ^ m + j) u = 0 :=
      Finset.sum_eq_zero fun j hj_mem ↦ by
        rw [(haarFun_dyadic_antiderivative_bound (Finset.mem_range.mp hj_mem) hx).1 (hex j hj_mem),
          mul_zero]
    rw [hzero, abs_zero]; exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg _)

/-- **Theorem 4.2** (`\label{theorem8}`): For the Haar system,
`meanAntiderivativeNorm haarSystem a n` is uniformly bounded in `n ≥ 1` for every `a ∈ ℓ₂`. -/
theorem theorem8_of_lp2 (a : lpSeq 2) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm haarSystem a n ≤ M := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hdyadic_split : ∀ (g : ℕ → ℝ) (p : ℕ), ∑ k ∈ Finset.range (2 ^ p), g k =
      g 0 + ∑ m ∈ Finset.range p, ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g k := by
    intro g p; induction p with
    | zero => simp
    | succ s ih =>
      have hsplit : Finset.range (2 ^ (s + 1)) =
          Finset.range (2 ^ s) ∪ Finset.Ico (2 ^ s) (2 ^ (s + 1)) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
            (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ s))]
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega),
        ih, Finset.sum_range_succ, add_assoc]
  refine ⟨(2 + Real.sqrt 2) * ‖a‖, fun n hn ↦
    meanAntiderivativeNorm_le_of_pointwise haarSystem a (by positivity) hn fun i hi ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx_mem : (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hi).2; omega))⟩
  set x : ℝ := (i : ℝ) / (n : ℝ); let p : ℕ := Nat.log 2 n
  have hp_le : 2 ^ p ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hp_lt : n < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hint_term : ∀ k : ℕ,
      IntervalIntegrable (fun u ↦ a k * (haarSystem k : ℝ → ℝ) u) MeasureTheory.volume 0 x := by
    intro k; refine ((intervalIntegrable_of_L2Unit (haarSystem k)).const_mul (a k)).mono_set ?_
    rw [Set.uIcc_of_le hx_mem.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hx_mem.2
  have hint_blk : ∀ m ∈ Finset.range p, IntervalIntegrable
        (fun u ↦ ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u)
        MeasureTheory.volume 0 x :=
    fun m _ ↦ intervalIntegrable_sum _ _ 0 x fun k _ ↦ hint_term k
  have hint_decom : ∫ u in (0 : ℝ)..x, partialSystemSum haarSystem a n u =
      (a 0 * ∫ u in (0 : ℝ)..x, (haarSystem 0 : ℝ → ℝ) u) +
      (∑ m ∈ Finset.range p, ∫ u in (0 : ℝ)..x,
        ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u) +
      ∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.Ico (2 ^ p) n, a k * (haarSystem k : ℝ → ℝ) u := by
    have hpt_split : ∀ u : ℝ, partialSystemSum haarSystem a n u =
        a 0 * (haarSystem 0 : ℝ → ℝ) u +
        (∑ m ∈ Finset.range p,
          ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u) +
        ∑ k ∈ Finset.Ico (2 ^ p) n, a k * (haarSystem k : ℝ → ℝ) u := fun u ↦ by
      have hsplit : Finset.range n = Finset.range (2 ^ p) ∪ Finset.Ico (2 ^ p) n := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hp_le]
      rw [partialSystemSum_def, hsplit,
        Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega),
        hdyadic_split (fun k ↦ a k * (haarSystem k : ℝ → ℝ) u) p]
    simp_rw [hpt_split]
    rw [intervalIntegral.integral_add ((hint_term 0).add (intervalIntegrable_sum _ _ 0 x hint_blk))
        (intervalIntegrable_sum _ _ 0 x fun k _ ↦ hint_term k),
      intervalIntegral.integral_add (hint_term 0) (intervalIntegrable_sum _ _ 0 x hint_blk),
      intervalIntegral.integral_const_mul, intervalIntegral_sum _ _ 0 x hint_blk]
  have h0_bound : |a 0 * ∫ u in (0 : ℝ)..x, (haarSystem 0 : ℝ → ℝ) u| ≤ ‖a‖ := by
    rw [integral_subinterval_eq_of_ae hx_mem haarSystem_zero_ae,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      abs_mul, abs_of_nonneg hx_mem.1]
    have ha0_le : |a 0| ≤ ‖a‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg a)]
      exact Real.sqrt_le_sqrt (by simpa using partial_sum_sq_le_lpSeq_two_norm_sq a {0})
    exact (mul_le_mul_of_nonneg_left hx_mem.2 (abs_nonneg _)).trans ((mul_one _).trans_le ha0_le)
  have hblocks_bound : |∑ m ∈ Finset.range p, ∫ u in (0 : ℝ)..x,
        ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u| ≤
      Real.sqrt 2 * ‖a‖ := by
    calc |∑ m ∈ Finset.range p, ∫ u in (0 : ℝ)..x,
          ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u|
        ≤ ∑ m ∈ Finset.range p, |∫ u in (0 : ℝ)..x,
            ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range p, (2 : ℝ) ^ (-(m : ℝ) / 2) *
            Real.sqrt (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (a k) ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ haar_dyadic_block_antiderivative_le m a hx_mem
      _ ≤ Real.sqrt (∑ m ∈ Finset.range p, ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2) *
            Real.sqrt (∑ m ∈ Finset.range p,
              (Real.sqrt (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (a k) ^ 2)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt 2 * ‖a‖ := by
          have h1 : Real.sqrt (∑ m ∈ Finset.range p, ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2) ≤
              Real.sqrt 2 := by
            refine Real.sqrt_le_sqrt ?_
            have hsq_m : ∀ m ∈ Finset.range p,
                ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = (1 / 2 : ℝ) ^ m := fun m _ ↦ by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(m : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
                show -(m : ℝ) / 2 * (2 : ℕ) = -(m : ℝ) by push_cast; ring,
                Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
            rw [Finset.sum_congr rfl hsq_m]; exact sum_half_pow_le_two p
          have h2 : Real.sqrt (∑ m ∈ Finset.range p,
              (Real.sqrt (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (a k) ^ 2)) ^ 2) ≤ ‖a‖ := by
            rw [← Real.sqrt_sq (norm_nonneg a)]; refine Real.sqrt_le_sqrt ?_
            rw [Finset.sum_congr rfl fun m _ ↦
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            have hle_range :
                ∑ m ∈ Finset.range p, ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (a k) ^ 2 ≤
                  ∑ k ∈ Finset.range (2 ^ p), (a k) ^ 2 := by
              rw [hdyadic_split (fun k ↦ (a k) ^ 2) p]; linarith [sq_nonneg (a 0)]
            exact hle_range.trans (partial_sum_sq_le_lpSeq_two_norm_sq a (Finset.range (2 ^ p)))
          exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrem_bound :
      |∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.Ico (2 ^ p) n, a k * (haarSystem k : ℝ → ℝ) u| ≤ ‖a‖ := by
    let aRem : ℕ → ℝ := fun k ↦ if k < n then a k else 0
    have hpad : ∀ f : ℕ → ℝ, (∀ k, aRem k = 0 → f k = 0) →
        ∑ k ∈ Finset.Ico (2 ^ p) n, f k = ∑ k ∈ Finset.Ico (2 ^ p) (2 ^ (p + 1)), f k := fun f hf0 ↦
      Finset.sum_subset_zero_on_sdiff (Finset.Ico_subset_Ico_right hp_lt.le)
        (fun k hk ↦ hf0 k (ite_eq_right_iff.mpr fun h ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hk; omega)) (fun _ _ ↦ rfl)
    simp_rw [show ∀ u : ℝ, ∑ k ∈ Finset.Ico (2 ^ p) n, a k * (haarSystem k : ℝ → ℝ) u =
        ∑ k ∈ Finset.Ico (2 ^ p) (2 ^ (p + 1)), aRem k * (haarSystem k : ℝ → ℝ) u from fun u ↦
      (Finset.sum_congr rfl fun k hk ↦ by
        simp [aRem, (Finset.mem_Ico.mp hk).2]).trans (hpad _ (fun k hk ↦ by rw [hk, zero_mul]))]
    have hpow_le : (2 : ℝ) ^ (-(p : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (by have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith)
    have hsqrt_le :
        Real.sqrt (∑ k ∈ Finset.Ico (2 ^ p) (2 ^ (p + 1)), (aRem k) ^ 2) ≤ ‖a‖ := by
      rw [← Real.sqrt_sq (norm_nonneg a)]; refine Real.sqrt_le_sqrt ?_
      have hsub_sum : ∑ k ∈ Finset.Ico (2 ^ p) n, (a k) ^ 2 =
          ∑ k ∈ Finset.Ico (2 ^ p) (2 ^ (p + 1)), (aRem k) ^ 2 :=
        (Finset.sum_congr rfl fun k hk ↦ by simp [aRem, (Finset.mem_Ico.mp hk).2]).trans
          (hpad _ (fun k hk ↦ by rw [hk, sq, mul_zero]))
      rw [← hsub_sum]; exact partial_sum_sq_le_lpSeq_two_norm_sq a (Finset.Ico (2 ^ p) n)
    exact (haar_dyadic_block_antiderivative_le p aRem hx_mem).trans
      ((mul_le_mul hpow_le hsqrt_le (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [hint_decom]
  calc |((a 0 * ∫ u in (0 : ℝ)..x, (haarSystem 0 : ℝ → ℝ) u) +
          ∑ m ∈ Finset.range p, ∫ u in (0 : ℝ)..x,
            ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u) +
        ∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.Ico (2 ^ p) n, a k * (haarSystem k : ℝ → ℝ) u|
      ≤ |(a 0 * ∫ u in (0 : ℝ)..x, (haarSystem 0 : ℝ → ℝ) u) +
          ∑ m ∈ Finset.range p, ∫ u in (0 : ℝ)..x,
            ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u| +
        |∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.Ico (2 ^ p) n, a k * (haarSystem k : ℝ → ℝ) u| :=
        abs_add_le _ _
    _ ≤ |a 0 * ∫ u in (0 : ℝ)..x, (haarSystem 0 : ℝ → ℝ) u| +
        |∑ m ∈ Finset.range p, ∫ u in (0 : ℝ)..x,
          ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u| +
        |∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.Ico (2 ^ p) n, a k * (haarSystem k : ℝ → ℝ) u| := by
        linarith [abs_add_le (a 0 * ∫ u in (0 : ℝ)..x, (haarSystem 0 : ℝ → ℝ) u)
          (∑ m ∈ Finset.range p, ∫ u in (0 : ℝ)..x,
            ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a k * (haarSystem k : ℝ → ℝ) u)]
    _ ≤ (2 + Real.sqrt 2) * ‖a‖ := by linarith [h0_bound, hblocks_bound, hrem_bound]

/-- **Theorem 4.2** (`\label{theorem8}`): For the Haar system,
`meanAntiderivativeNorm haarSystem a n` is uniformly bounded in `n ≥ 1` for every `ε ∈ (0, 1)`
and every `a ∈ ℓ_{2 - ε}`. -/
theorem theorem8 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a : lpSeq (conjP ε)) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm haarSystem a n ≤ M :=
  bounded_lpSeq_of_lpSeq_two hε a theorem8_of_lp2

end Papers.arxiv_2310_02194
