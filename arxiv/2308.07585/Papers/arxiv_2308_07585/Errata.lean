/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07585.SmallFreq

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Formalization Notes Counterexamples (`arXiv:2308.07585v1`)

Genuine-carrier counterexample `halfIntSeq : ℤ → ℝ := fun n ↦ (n : ℝ) + 1 / 2` verifying all
standing assumptions of Section 3 of S. Yu. Favorov, *"Generalized Fourier quasicrystals and
almost periodic sets"* (`arXiv:2308.07585v1`):

1. `halfIntSeq` is strictly monotone, vanishes nowhere (`∀ n : ℤ, halfIntSeq n ≠ 0`), and is an
   almost periodic multiset (`IsAlmostPeriodicMultiset halfIntSeq`).
2. Its counting measure `μ_A = ∑_{n ∈ ℤ} δ_{n + 1/2}` is locally finite of temperate growth, and by
   Poisson summation on `ℝ` (`SchwartzMap.tsum_eq_tsum_fourier`), its distributional Fourier
   transform is `∑_{m ∈ ℤ} (-1)^m δ_m`, giving `IsPurePointTemperedFourier halfIntSeq halfIntFreq
   halfIntCoeff` with `halfIntCoeff 0 = 1 ≠ 0`.
3. This single witness simultaneously refutes the missing-`b₀` forms of:
   - Equation (10) (`main.tex:370`, `prop4_logDeriv_upper_uncorrected_false`, missing `-π i b₀` on
     `z.im > 0`),
   - Equation (11) (`main.tex:374`, `prop4_logDeriv_lower_uncorrected_false`, missing `+π i b₀` on
     `z.im < 0`),
   - Equation (21) (`main.tex:473`, `theorem2_pr_uncorrected_false`, missing `-π i b₀ x` in the
     horizontal logarithmic integral), and
   - Equation (22) (`main.tex:481`, `theorem2_c_uncorrected_false`, where `smallFreqExponent = 0`
     yet `‖horizLogIntegral halfIntSeq 1 x‖` is unbounded as `|x| → ∞`).

## Main declarations

* `Papers.arxiv_2308_07585.halfIntSeq`,
  `Papers.arxiv_2308_07585.halfIntFreq`,
  `Papers.arxiv_2308_07585.halfIntCoeff`.
* `Papers.arxiv_2308_07585.halfIntSeq_monotone`,
  `Papers.arxiv_2308_07585.halfIntSeq_ne_zero`,
  `Papers.arxiv_2308_07585.halfIntSeq_isAlmostPeriodicMultiset`,
  `Papers.arxiv_2308_07585.halfIntSeq_isPurePointTemperedFourier`,
  `Papers.arxiv_2308_07585.halfIntCoeff_zero`.
* `Papers.arxiv_2308_07585.prop4_logDeriv_upper_uncorrected_false`,
  `Papers.arxiv_2308_07585.prop4_logDeriv_lower_uncorrected_false`,
  `Papers.arxiv_2308_07585.theorem2_pr_uncorrected_false`,
  `Papers.arxiv_2308_07585.theorem2_c_uncorrected_false`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, Equations (10), (11), (13), (21), (22),
  `main.tex:370,374,390,473,481`).

## Formalization Notes

* Proposition 4 (Equations (10)–(11), (13), `main.tex:367-390`) and Theorem 2 intermediate
  Equations (21)–(22) (`main.tex:473,481`) omit the `γ = 0` atom contribution (`-π i b₀` in
  Eq. (10), `+π i b₀` in Eq. (11), `-π i b₀ x` in Eqs. (21) and (22)).
-/

open Filter MeasureTheory Metric Set
open scoped Topology SchwartzMap FourierTransform

namespace Papers.arxiv_2308_07585

public section

/-- The half-integer sequence `n ↦ n + 1 / 2`. -/
@[expose] noncomputable def halfIntSeq (n : ℤ) : ℝ :=
  (n : ℝ) + 1 / 2

/-- Definitional unfolding of `halfIntSeq`. -/
lemma halfIntSeq_def (n : ℤ) : halfIntSeq n = (n : ℝ) + 1 / 2 :=
  rfl

/-- The integer frequency support `ℤ ⊂ ℝ` of the Fourier transform of `∑ δ_{n + 1/2}`. -/
@[expose] def halfIntFreq : Set ℝ :=
  Set.range (Int.cast : ℤ → ℝ)

/-- Definitional unfolding of `halfIntFreq`. -/
lemma halfIntFreq_def : halfIntFreq = Set.range (Int.cast : ℤ → ℝ) :=
  rfl

/-- Spectral coefficients `b_m = (-1)^m` for `m ∈ ℤ` and `0` outside `ℤ`. -/
@[expose] noncomputable def halfIntCoeff (γ : ℝ) : ℂ :=
  by
    classical
    exact if h : ∃ m : ℤ, (m : ℝ) = γ then (-1 : ℂ) ^ h.choose else 0

/-- Definitional unfolding of `halfIntCoeff`. -/
lemma halfIntCoeff_def (γ : ℝ) :
    halfIntCoeff γ = by
      classical
      exact if h : ∃ m : ℤ, (m : ℝ) = γ then (-1 : ℂ) ^ h.choose else 0 :=
  rfl

end

public section

/-- Evaluation of `halfIntCoeff` at an integer frequency `m : ℤ`. -/
@[simp] theorem halfIntCoeff_intCast (m : ℤ) : halfIntCoeff (m : ℝ) = (-1 : ℂ) ^ m := by
  classical
  have h : ∃ k : ℤ, (k : ℝ) = (m : ℝ) := ⟨m, rfl⟩
  simp only [halfIntCoeff_def, h, ↓reduceDIte]
  have hk : h.choose = m := Int.cast_injective h.choose_spec
  rw [hk]

/-- Evaluation of `halfIntCoeff` at `0`: `b₀ = 1`. -/
@[simp] theorem halfIntCoeff_zero : halfIntCoeff 0 = 1 := by
  simpa using halfIntCoeff_intCast 0

/-- Monotonicity of `halfIntSeq`. -/
theorem halfIntSeq_monotone : Monotone halfIntSeq := by
  intro m n hmn
  dsimp only [halfIntSeq]
  have hmnR : (m : ℝ) ≤ (n : ℝ) := Int.cast_le.2 hmn
  linarith

/-- Nonvanishing of `halfIntSeq` (`0 ∉ A`). -/
theorem halfIntSeq_ne_zero : ∀ n : ℤ, halfIntSeq n ≠ 0 := by
  intro n h
  have h1 : (2 : ℝ) * (n : ℝ) + 1 = 0 := by
    dsimp only [halfIntSeq] at h
    linarith
  have h2 : (2 : ℤ) * n + 1 = 0 := by exact_mod_cast h1
  omega

/-- Krein–Levin almost periodicity of `halfIntSeq`. -/
theorem halfIntSeq_isAlmostPeriodicMultiset : IsAlmostPeriodicMultiset halfIntSeq := by
  refine ⟨fun u v ↦ ?_, fun ε hε ↦ ?_⟩
  · refine (Set.finite_Icc (⌈u - 1 / 2⌉) (⌊v - 1 / 2⌋)).subset fun n hn ↦ ?_
    simp only [mem_ofPred_eq, mem_Icc, halfIntSeq] at hn ⊢
    exact ⟨Int.ceil_le.2 (by linarith [hn.1]), Int.le_floor.2 (by linarith [hn.2])⟩
  · refine (isRelativelyDense_zmultiples one_pos).mono ?_
    rintro τ ⟨k, rfl⟩
    refine ⟨Equiv.addRight k, 0, hε, fun n ↦ ?_⟩
    have hadd : (Equiv.addRight k) n = n + k := rfl
    rw [hadd]
    dsimp only [halfIntSeq]
    push_cast
    rw [show (n : ℝ) + 1 / 2 + (k : ℝ) * 1 - (((n : ℝ) + (k : ℝ)) + 1 / 2) = 0 by ring, abs_zero]

end

private lemma halfIntSeq_abs_ge (n : ℤ) :
    (1 / 2 : ℝ) * |(n : ℝ)| ≤ |halfIntSeq n| := by
  dsimp only [halfIntSeq]
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have habs1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast Int.one_le_abs hn
    have htri := abs_sub_abs_le_abs_sub (n : ℝ) (-1 / 2 : ℝ)
    have heq : (n : ℝ) - (-1 / 2 : ℝ) = (n : ℝ) + 1 / 2 := by ring
    rw [heq, abs_div, abs_neg, abs_one, abs_two] at htri
    linarith

private lemma halfIntSeq_isLocallyFiniteMeasure :
    IsLocallyFiniteMeasure (multisetMeasure halfIntSeq) := by
  refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [multisetMeasure_def, Measure.sum_apply _ measurableSet_Ioo]
  have hfin : {n : ℤ | halfIntSeq n ∈ Ioo (x - 1) (x + 1)}.Finite :=
    halfIntSeq_isAlmostPeriodicMultiset.1.finite_preimage_of_subset_Icc Ioo_subset_Icc_self
  have heq : (∑' n : ℤ, Measure.dirac (halfIntSeq n) (Ioo (x - 1) (x + 1))) =
      ∑ n ∈ hfin.toFinset, Measure.dirac (halfIntSeq n) (Ioo (x - 1) (x + 1)) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    have hnot : halfIntSeq n ∉ Ioo (x - 1) (x + 1) := by
      intro hmem
      exact hn ((Set.Finite.mem_toFinset hfin).2 hmem)
    rw [Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_of_notMem hnot]
  rw [heq]
  exact ENNReal.sum_lt_top.2 fun n _ ↦ by
    rw [Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_apply]
    split_ifs <;> simp

private lemma halfIntSeq_hasTemperateGrowth :
    (multisetMeasure halfIntSeq).HasTemperateGrowth := by
  refine ⟨⟨2, ?_⟩⟩
  rw [multisetMeasure_def]
  have hcont : Continuous (fun x : ℝ ↦ (1 + ‖x‖) ^ (-(2 : ℝ))) := by
    refine Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl ?_
    have : 0 ≤ ‖x‖ := norm_nonneg x
    linarith
  have hint_n : ∀ n : ℤ,
      Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (-(2 : ℝ))) (Measure.dirac (halfIntSeq n)) :=
    fun n ↦ integrable_dirac (by simp)
  have hint_sum :
      Summable (fun n : ℤ ↦ ∫ x : ℝ, ‖(1 + ‖x‖) ^ (-(2 : ℝ))‖ ∂(Measure.dirac (halfIntSeq n))) := by
    have hbase : Summable (fun n : ℤ ↦ 4 / ((n : ℝ) ^ 2 + 1)) := by
      have h0 : Summable (fun n : ℤ ↦ if n = 0 then (4 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.1 hn]
      have hp :
          Summable (fun n : ℤ ↦ (if n = 0 then (4 : ℝ) else 0) + 4 * |(n : ℝ)| ^ (-(2 : ℝ))) :=
        h0.add ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left 4)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · have hpos : 0 < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
        have hsq : |(n : ℝ)| ^ (2 : ℝ) = (n : ℝ) ^ 2 := by
          rw [Real.rpow_two, sq_abs]
        have hrpow : |(n : ℝ)| ^ (-(2 : ℝ)) = 1 / (n : ℝ) ^ 2 := by
          rw [Real.rpow_neg hpos.le, hsq, one_div]
        have hdiv : 4 / ((n : ℝ) ^ 2 + 1) ≤ 4 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn))
            (by linarith)
        rw [show (if n = 0 then (4 : ℝ) else 0) = 0 from by simp [hn], zero_add, hrpow]
        linarith [show (4 : ℝ) * (1 / (n : ℝ) ^ 2) = 4 / (n : ℝ) ^ 2 by ring]
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hbase
    rw [integral_dirac]
    have hpos1 : 0 < 1 + |halfIntSeq n| := by positivity
    rw [Real.norm_eq_abs (halfIntSeq n), Real.norm_of_nonneg (Real.rpow_nonneg hpos1.le _),
      Real.rpow_neg hpos1.le, Real.rpow_two]
    have hden : ((n : ℝ) ^ 2 + 1) / 4 ≤ (1 + |halfIntSeq n|) ^ 2 := by
      have hge := halfIntSeq_abs_ge n
      have hsq : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ |halfIntSeq n| ^ 2 := by
        have hmul := mul_self_le_mul_self (by positivity) hge
        nlinarith [sq_abs (n : ℝ)]
      have h1 : (1 / 4 : ℝ) ≤ 1 + 2 * |halfIntSeq n| := by
        have := abs_nonneg (halfIntSeq n)
        linarith
      nlinarith
    rw [inv_eq_one_div]
    calc 1 / (1 + |halfIntSeq n|) ^ 2
        ≤ 1 / (((n : ℝ) ^ 2 + 1) / 4) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = 4 / ((n : ℝ) ^ 2 + 1) := one_div_div _ _
  exact integrable_sum_measure hint_n (by simpa using hint_sum)

public section

/-- The counting measure of `halfIntSeq` has pure-point tempered distributional Fourier transform
`∑_{m ∈ ℤ} (-1)^m δ_m` (`halfIntCoeff 0 = 1 ≠ 0`). -/
theorem halfIntSeq_isPurePointTemperedFourier :
    IsPurePointTemperedFourier halfIntSeq halfIntFreq halfIntCoeff := by
  refine ⟨halfIntSeq_isLocallyFiniteMeasure, halfIntSeq_hasTemperateGrowth, ?_, ?_, ?_, ?_⟩
  · rw [halfIntFreq_def]
    exact Set.countable_range Int.cast
  · classical
    intro γ hγ
    rw [Function.mem_support, halfIntCoeff_def] at hγ
    split_ifs at hγ with h
    · exact h.choose_spec ▸ Set.mem_range_self h.choose
    · exact False.elim (hγ rfl)
  · refine ⟨⟨2, ?_⟩⟩
    have : Countable halfIntFreq := (Set.countable_range Int.cast).to_subtype
    rw [spectralTotalVariation_def]
    refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
    let e : ℤ ≃ halfIntFreq :=
      { toFun := fun m ↦ ⟨(m : ℝ), Set.mem_range_self m⟩
        invFun := fun γ ↦ γ.2.choose
        left_inv := fun m ↦ Int.cast_injective (Set.mem_range_self m).choose_spec
        right_inv := fun γ ↦ Subtype.ext γ.2.choose_spec }
    have hsum_int_tv : Summable (fun m : ℤ ↦ ‖(1 + ‖(m : ℝ)‖) ^ (-(2 : ℝ))‖) := by
      have h0 : Summable (fun m : ℤ ↦ if m = 0 then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp [Finset.mem_singleton.not.1 hm]
      have hp :
          Summable (fun m : ℤ ↦ (if m = 0 then (1 : ℝ) else 0) + |(m : ℝ)| ^ (-(2 : ℝ))) :=
        h0.add (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hp
      have hpos1 : 0 < 1 + ‖(m : ℝ)‖ := by positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos1.le _), Real.rpow_neg hpos1.le, Real.rpow_two]
      rcases eq_or_ne m 0 with rfl | hm
      · norm_num
      · have hposm : 0 < |(m : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
        have hsq : |(m : ℝ)| ^ (-(2 : ℝ)) = ((m : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hposm.le, Real.rpow_two, sq_abs]
        have hle : ((m : ℝ) ^ 2) ≤ (1 + ‖(m : ℝ)‖) ^ 2 := by
          rw [Real.norm_eq_abs]
          nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
        have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.2 hm)
        rw [ite_eq_right hm, zero_add, hsq]
        exact inv_anti₀ hm2_pos hle
    rw [← e.summable_iff]
    refine hsum_int_tv.congr fun m ↦ ?_
    change ‖(1 + ‖(m : ℝ)‖) ^ (-(2 : ℝ))‖ =
      (ENNReal.ofReal ‖halfIntCoeff (m : ℝ)‖).toReal * ‖(1 + ‖(m : ℝ)‖) ^ (-(2 : ℝ))‖
    have hnorm_b : ‖halfIntCoeff (m : ℝ)‖ = 1 := by
      rw [halfIntCoeff_intCast, norm_zpow, norm_neg, norm_one, one_zpow]
    rw [ENNReal.toReal_ofReal (norm_nonneg _), hnorm_b, one_mul]
  · intro ψ
    have hμ : (multisetMeasure halfIntSeq).HasTemperateGrowth := halfIntSeq_hasTemperateGrowth
    let e : ℤ ≃ halfIntFreq :=
      { toFun := fun m ↦ ⟨(m : ℝ), Set.mem_range_self m⟩
        invFun := fun γ ↦ γ.2.choose
        left_inv := fun m ↦ Int.cast_injective (Set.mem_range_self m).choose_spec
        right_inv := fun γ ↦ Subtype.ext γ.2.choose_spec }
    have hsum_int : Summable (fun m : ℤ ↦ halfIntCoeff (m : ℝ) * ψ (m : ℝ)) := by
      have hψ_sum : Summable (fun m : ℤ ↦ ψ (m : ℝ)) := by
        refine summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) ?_
        exact (ψ.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
      refine Summable.of_norm_bounded hψ_sum.norm fun m ↦ ?_
      rw [halfIntCoeff_intCast, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have hsum_γ : Summable (fun γ : halfIntFreq ↦ halfIntCoeff γ.1 * ψ γ.1) := by
      rw [← e.summable_iff]
      exact hsum_int.congr fun m ↦ rfl
    refine ⟨hsum_γ, ?_⟩
    rw [TemperedDistribution.fourier_apply,
      Measure.toTemperedDistribution_apply (μ := multisetMeasure halfIntSeq) (hμ := hμ)]
    change ∫ x : ℝ, (𝓕 ψ) x ∂(multisetMeasure halfIntSeq) = _
    have hint : Integrable (fun x : ℝ ↦ (𝓕 ψ) x)
        (Measure.sum fun n : ℤ ↦ Measure.dirac (halfIntSeq n)) := by
      simpa only [multisetMeasure_def] using (𝓕 ψ).integrable (μ := multisetMeasure halfIntSeq)
    rw [multisetMeasure_def, integral_sum_measure hint]
    have hdirac : (∑' n : ℤ, ∫ x : ℝ, (𝓕 ψ) x ∂(Measure.dirac (halfIntSeq n))) =
        ∑' n : ℤ, (𝓕 ψ) ((1 / 2 : ℝ) + (n : ℝ)) := by
      refine tsum_congr fun n ↦ ?_
      rw [integral_dirac]
      congr 1
      dsimp only [halfIntSeq]
      ring
    rw [hdirac, SchwartzMap.tsum_eq_tsum_fourier (𝓕 ψ) (1 / 2)]
    have hff : ∀ m : ℤ, (𝓕 (𝓕 ψ)) (m : ℝ) = ψ (-(m : ℝ)) := by
      intro m
      have h1 : (𝓕 (𝓕 ψ)) (m : ℝ) = (𝓕⁻ (𝓕 ψ)) (-(m : ℝ)) := by
        rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg,
          neg_neg]
      rw [h1, FourierTransform.fourierInv_fourier_eq]
    have hfour : ∀ m : ℤ, fourier m ((1 / 2 : ℝ) : UnitAddCircle) = (-1 : ℂ) ^ m := by
      intro m
      rw [fourier_coe_apply]
      have harg :
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
            (m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have htrans : (∑' m : ℤ, (𝓕 (𝓕 ψ)) (m : ℝ) * fourier m ((1 / 2 : ℝ) : UnitAddCircle)) =
        ∑' m : ℤ, halfIntCoeff (m : ℝ) * ψ (m : ℝ) := by
      calc (∑' m : ℤ, (𝓕 (𝓕 ψ)) (m : ℝ) * fourier m ((1 / 2 : ℝ) : UnitAddCircle))
          = ∑' m : ℤ, ψ (-(m : ℝ)) * (-1 : ℂ) ^ m := by
              refine tsum_congr fun m ↦ by rw [hff m, hfour m]
        _ = ∑' m : ℤ, ψ (-((-m : ℤ) : ℝ)) * (-1 : ℂ) ^ (-m) :=
              ((Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ ψ (-(m : ℝ)) * (-1 : ℂ) ^ m)).symm
        _ = ∑' m : ℤ, halfIntCoeff (m : ℝ) * ψ (m : ℝ) := by
              refine tsum_congr fun m ↦ ?_
              have hpow : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
                rw [zpow_neg, ← inv_zpow, inv_neg_one]
              rw [Int.cast_neg, neg_neg, hpow, halfIntCoeff_intCast, mul_comm]
    rw [htrans]
    exact e.tsum_eq (fun γ : halfIntFreq ↦ halfIntCoeff γ.1 * ψ γ.1)

/-- Refutation of the uncorrected upper half-plane formula Equation (10) (`main.tex:370`,
`arXiv:2308.07585v1`), which omits `-π i b_0`: `halfIntSeq` satisfies all hypotheses of
Proposition 4 with `halfIntCoeff 0 = 1 ≠ 0`, refuting Equation (10) at `z = Complex.I`. -/
theorem prop4_logDeriv_upper_uncorrected_false :
    ¬ ∀ (a : ℤ → ℝ) (Γ : Set ℝ) (b : ℝ → ℂ),
      IsAlmostPeriodicMultiset a → Monotone a → (∀ n : ℤ, a n ≠ 0) →
      IsPurePointTemperedFourier a Γ b →
      ∀ z : ℂ, 0 < z.im →
        deriv (canonicalProduct a) z / canonicalProduct a z =
          -2 * Real.pi * Complex.I *
            ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
              b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) := by
  intro hfalse
  have hunc := hfalse halfIntSeq halfIntFreq halfIntCoeff
    halfIntSeq_isAlmostPeriodicMultiset halfIntSeq_monotone halfIntSeq_ne_zero
    halfIntSeq_isPurePointTemperedFourier Complex.I (by simp)
  have hcor := prop4_logDeriv_upper halfIntSeq_monotone
    halfIntSeq_ne_zero halfIntSeq_isPurePointTemperedFourier (z := Complex.I) (by simp)
  rw [hunc, halfIntCoeff_zero, mul_one] at hcor
  have hzero : (-Real.pi * Complex.I : ℂ) = 0 := by linear_combination -hcor
  have him := congrArg Complex.im hzero
  simp [Real.pi_ne_zero] at him

/-- Refutation of the uncorrected lower half-plane formula Equation (11) (`main.tex:374`,
`arXiv:2308.07585v1`), which omits `+π i b_0`: `halfIntSeq` satisfies all hypotheses of
Proposition 4 with `halfIntCoeff 0 = 1 ≠ 0`, refuting Equation (11) at `z = -Complex.I`. -/
theorem prop4_logDeriv_lower_uncorrected_false :
    ¬ ∀ (a : ℤ → ℝ) (Γ : Set ℝ) (b : ℝ → ℂ),
      IsAlmostPeriodicMultiset a → Monotone a → (∀ n : ℤ, a n ≠ 0) →
      IsPurePointTemperedFourier a Γ b →
      ∀ z : ℂ, z.im < 0 →
        deriv (canonicalProduct a) z / canonicalProduct a z =
          2 * Real.pi * Complex.I *
            ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0},
              b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) := by
  intro hfalse
  have hunc := hfalse halfIntSeq halfIntFreq halfIntCoeff
    halfIntSeq_isAlmostPeriodicMultiset halfIntSeq_monotone halfIntSeq_ne_zero
    halfIntSeq_isPurePointTemperedFourier (-Complex.I) (by simp)
  have hcor := prop4_logDeriv_lower halfIntSeq_monotone
    halfIntSeq_ne_zero halfIntSeq_isPurePointTemperedFourier (z := -Complex.I) (by simp)
  rw [hunc, halfIntCoeff_zero, mul_one] at hcor
  have hzero : (Real.pi * Complex.I : ℂ) = 0 := by linear_combination -hcor
  have him := congrArg Complex.im hzero
  simp [Real.pi_ne_zero] at him

/-- Refutation of the uncorrected horizontal logarithmic integral identity Equation (21)
(`main.tex:473`, `arXiv:2308.07585v1`), which omits `-π i b_0 x`: refuted by `halfIntSeq` at
`y = 1`, `x = 1`. -/
theorem theorem2_pr_uncorrected_false :
    ¬ ∀ (a : ℤ → ℝ) (Γ : Set ℝ) (b : ℝ → ℂ),
      IsAlmostPeriodicMultiset a → Monotone a → (∀ n : ℤ, a n ≠ 0) →
      IsPurePointTemperedFourier a Γ b →
      ∀ y : ℝ, 0 < y → ∀ x : ℝ,
        horizLogIntegral a y x =
          -(∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
            b γ.1 * Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) *
              ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1) /
                (γ.1 : ℂ))) := by
  intro hfalse
  have hunc := hfalse halfIntSeq halfIntFreq halfIntCoeff
    halfIntSeq_isAlmostPeriodicMultiset halfIntSeq_monotone halfIntSeq_ne_zero
    halfIntSeq_isPurePointTemperedFourier 1 zero_lt_one 1
  have hcor := horizLogIntegral_upper_formula
    halfIntSeq_monotone halfIntSeq_ne_zero halfIntSeq_isPurePointTemperedFourier zero_lt_one 1
  rw [hunc, halfIntCoeff_zero, mul_one, Complex.ofReal_one, mul_one] at hcor
  have hzero : (-Real.pi * Complex.I : ℂ) = 0 := by linear_combination -hcor
  have him := congrArg Complex.im hzero
  simp [Real.pi_ne_zero] at him

/-- Refutation of the uncorrected complex-logarithm strip estimate Equation (22) (`main.tex:481`,
`arXiv:2308.07585v1`), which omits `-π i b_0 x`: for `halfIntSeq`, `smallFreqExponent = 0` while
`horizLogIntegral halfIntSeq 1 x` has unbounded imaginary linear drift `-π i x`. -/
theorem theorem2_c_uncorrected_false :
    ¬ ∀ (a : ℤ → ℝ) (Γ : Set ℝ) (b : ℝ → ℂ),
      IsAlmostPeriodicMultiset a → Monotone a → (∀ n : ℤ, a n ≠ 0) →
      IsPurePointTemperedFourier a Γ b →
      ∀ α β : ℝ, 0 < α → α ≤ β →
        ∃ B : ℝ, ∀ x y : ℝ, y ∈ Icc α β →
          ‖smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) +
            horizLogIntegral a y x‖ ≤ B := by
  intro hfalse
  obtain ⟨B, hB⟩ := hfalse halfIntSeq halfIntFreq halfIntCoeff
    halfIntSeq_isAlmostPeriodicMultiset halfIntSeq_monotone halfIntSeq_ne_zero
    halfIntSeq_isPurePointTemperedFourier 1 1 zero_lt_one le_rfl
  obtain ⟨B₀, hB₀, hbound⟩ := smallFreqExponent_add_horizLogIntegral_upper_bound
    halfIntSeq_monotone halfIntSeq_ne_zero
    halfIntSeq_isPurePointTemperedFourier (α := 1) (β := 1) zero_lt_one le_rfl
  have hg0 : ∀ z : ℂ, smallFreqExponent halfIntFreq halfIntCoeff z = 0 := by
    intro z
    have hempty : IsEmpty {γ : ℝ // γ ∈ halfIntFreq ∩ Ioo 0 1} := by
      refine ⟨fun γ ↦ ?_⟩
      obtain ⟨⟨m, hm⟩, h0, h1⟩ := γ.2
      rw [← hm] at h0 h1
      have h0Z : (0 : ℤ) < m := Int.cast_pos.1 h0
      have h1Z : m < (1 : ℤ) := by exact_mod_cast h1
      omega
    rw [smallFreqExponent_def, tsum_empty]
  let x : ℝ := (max B 0 + B₀ + 1) / Real.pi
  have hx_pos : 0 < x := by positivity
  have h1 := hB x 1 (left_mem_Icc.2 le_rfl)
  have h2 := hbound x 1 (left_mem_Icc.2 le_rfl)
  rw [hg0, zero_add] at h1
  rw [halfIntCoeff_zero, mul_one] at h2
  have hlin : ‖Real.pi * Complex.I * (x : ℂ)‖ ≤
      ‖smallFreqExponent halfIntFreq halfIntCoeff ((x : ℂ) + (1 : ℂ) * Complex.I) +
        horizLogIntegral halfIntSeq 1 x + Real.pi * Complex.I * (x : ℂ)‖ +
      ‖horizLogIntegral halfIntSeq 1 x‖ := by
    have heq : Real.pi * Complex.I * (x : ℂ) =
        (smallFreqExponent halfIntFreq halfIntCoeff ((x : ℂ) + (1 : ℂ) * Complex.I) +
          horizLogIntegral halfIntSeq 1 x + Real.pi * Complex.I * (x : ℂ)) -
          horizLogIntegral halfIntSeq 1 x := by
      rw [hg0 ((x : ℂ) + (1 : ℂ) * Complex.I)]; ring
    calc ‖Real.pi * Complex.I * (x : ℂ)‖
        = ‖(smallFreqExponent halfIntFreq halfIntCoeff ((x : ℂ) + (1 : ℂ) * Complex.I) +
            horizLogIntegral halfIntSeq 1 x + Real.pi * Complex.I * (x : ℂ)) -
            horizLogIntegral halfIntSeq 1 x‖ := congrArg norm heq
      _ ≤ ‖smallFreqExponent halfIntFreq halfIntCoeff ((x : ℂ) + (1 : ℂ) * Complex.I) +
            horizLogIntegral halfIntSeq 1 x + Real.pi * Complex.I * (x : ℂ)‖ +
            ‖horizLogIntegral halfIntSeq 1 x‖ :=
          norm_sub_le _ (horizLogIntegral halfIntSeq 1 x)
  have hnorm_lin : ‖Real.pi * Complex.I * (x : ℂ)‖ = max B 0 + B₀ + 1 := by
    have hnormx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, hnormx]
    dsimp only [x]
    exact mul_div_cancel₀ _ Real.pi_pos.ne'
  rw [hnorm_lin] at hlin
  simp only [Complex.ofReal_one, one_mul] at hlin h2
  linarith [le_max_left B 0]

end

end Papers.arxiv_2308_07585
