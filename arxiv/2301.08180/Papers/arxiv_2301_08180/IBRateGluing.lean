module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2301_08180.IBRateEquivalence
public import Papers.arxiv_2301_08180.LocalLDP

import PaperLib.Probability.LargeDeviations.Cramer
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2301_08180.PoissonCoupling
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Rate-Function Equivalence and Cramér LDP Ingredients for Protocol `(L, IB)`

Complete gluing of the variational relative-entropy rate function `alohaRateLIB`
(`\eqref{Idefmicro}`) with the Cramér–Legendre rate function `alohaRateLIBAlt`
(`\eqref{ratefctalternate}`) across all parameters `0 < b`, `0 < p`, and `κ : ℕ`, together with
the supporting Section 2.3 alternate-proof ingredients (Stirling binomial coefficient asymptotics,
conditional Poisson Cramér LDPs, and conditional Binomial-to-Poisson total-variation convergence)
under standard Lean axioms.

## Main declarations

- **Feasibility and global rate equivalence (`Remark 1.6` & `§2.3`)**:
  `hasAlohaIBMoments_imp_isFeasibleAlohaIB`, `alohaRateLIB_eq_alohaRateLIBAlt_of_not_feasible`,
  `alohaRateLIB_eq_alohaRateLIBAlt_of_r_eq_zero`, `alohaRateLIB_eq_alohaRateLIBAlt_of_r_eq_one`,
  `alohaRateLIB_eq_alohaRateLIBAlt_of_interior`, `alohaRateLIBAlt_eq_alohaRateLIB`,
  `isGoodRateFunction_alohaRateLIBAlt`, `hasLDP_alohaLocalIB_alt`.
- **Supporting `§2.3` alternate-proof ingredients**: `tendsto_neg_one_div_mul_log_choose`,
  `hasLDP_alohaCondPoissonLower`, `hasLDP_alohaCondPoissonUpper`,
  `tendsto_tvDist_cond_binomial_lower`, `tendsto_tvDist_cond_binomial_upper`.

## Source correspondence

- `main.tex`, `Remark 1.6` (`\label{rem-altratefct}`,
  lines 391–394) and `Section 2.3` (`\label{sec-ProofThm1}`, `\eqref{d1}`,
  `\eqref{ratefctalternate}`, lines 635–674): global rate identity `\widetilde{I}_{L,IB} = I_{L,IB}`
  (`main.tex:673`), Stirling binomial asymptotics (`main.tex:657`), conditional Poisson Cramér LDPs
  (`main.tex:652–656`), and conditional Binomial-to-Poisson TV convergence (`main.tex:652`).

## Formalization Notes

None. -/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2301_08180

/-! ### 1. Feasibility and global equality `alohaRateLIBAlt = alohaRateLIB` -/

section RateGluing

/-- Any probability measure on `ℕ` realizing `HasAlohaIBMoments κ μ x` forces
`IsFeasibleAlohaIB κ x`. -/
theorem hasAlohaIBMoments_imp_isFeasibleAlohaIB {κ : ℕ} {μ : ProbabilityMeasure ℕ}
    {x : ℝ × ℝ × ℝ} (hμ : HasAlohaIBMoments κ μ x) : IsFeasibleAlohaIB κ x := by
  rw [hasAlohaIBMoments_iff] at hμ
  rcases hμ with ⟨hint, ha, hs, hr⟩
  have hr_set : (μ : Measure ℕ).real (Set.Iic κ) = x.2.2 := by
    rw [← Finset.coe_Iic, ← nat_sum_measureReal_singleton, hr]
  have hsum_x : Summable fun k : ℕ ↦ (k : ℝ) * (μ : Measure ℕ).real {k} :=
    nat_summable_mul_real_singleton _ hint
  have hsum_1 : Summable fun k : ℕ ↦ (μ : Measure ℕ).real {k} :=
    (nat_summable_mul_real_singleton (μ : Measure ℕ) (integrable_const (1 : ℝ))).congr
      fun _ ↦ one_mul _
  have hsplit_x := hsum_x.sum_add_tsum_compl (s := Finset.Iic κ)
  rw [hs, ← nat_integral_eq_tsum _ hint, ha] at hsplit_x
  have hsplit_1 := hsum_1.sum_add_tsum_compl (s := Finset.Iic κ)
  rw [hr, probMeasure_real_tsum_one] at hsplit_1
  have htail_1 :
      (∑' k : ↑((Finset.Iic κ : Set ℕ)ᶜ), (μ : Measure ℕ).real {k.1}) = 1 - x.2.2 := by
    linarith
  have htail_x :
      (∑' k : ↑((Finset.Iic κ : Set ℕ)ᶜ), (k.1 : ℝ) * (μ : Measure ℕ).real {k.1}) =
        x.1 - x.2.1 := by
    linarith
  rw [isFeasibleAlohaIB_iff]
  refine ⟨hr_set ▸ measureReal_nonneg, hr_set ▸ nat_probReal_le_one (μ : Measure ℕ) (Set.Iic κ),
    hs ▸ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg, ?_, ?_, ?_⟩
  · rw [← hs, ← hr, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Iic.mp hk)) measureReal_nonneg
  · rw [← htail_x, ← htail_1, ← tsum_mul_left]
    refine ((hsum_1.subtype _).mul_left ((κ : ℝ) + 1)).tsum_le_tsum (fun k ↦ ?_)
      (hsum_x.subtype _)
    have hk : κ + 1 ≤ k.1 := by
      have hk_mem := k.2
      simp only [Finset.coe_Iic, Set.mem_compl_iff, Set.mem_Iic, not_le] at hk_mem
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) measureReal_nonneg
  · intro hr1
    have hcompl_real : (μ : Measure ℕ).real (Set.Iic κ)ᶜ = 0 := by
      rw [nat_probReal_compl, hr_set, hr1, sub_self]
    have hcompl_zero : (μ : Measure ℕ) (Set.Iic κ)ᶜ = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hcompl_real
      exact hcompl_real.resolve_right (measure_ne_top _ _)
    have hzero_terms :
        ∀ k : ↑((Finset.Iic κ : Set ℕ)ᶜ), (k.1 : ℝ) * (μ : Measure ℕ).real {k.1} = 0 := by
      intro k
      have hk_mem : k.1 ∈ (Set.Iic κ)ᶜ := by
        have hk' := k.2
        simpa [Finset.coe_Iic] using hk'
      have hk_null : (μ : Measure ℕ) {k.1} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hk_mem) hcompl_zero
      simp [Measure.real, hk_null]
    have hdiff : x.1 - x.2.1 = 0 := by
      rw [← htail_x, tsum_congr hzero_terms, tsum_zero]
    linarith

private lemma klDiv_dirac_of_singleton_ne_zero (m : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : ν {m} ≠ 0) :
    klDiv (Measure.dirac m) ν = ENNReal.ofReal (-Real.log (ν.real {m})) := by
  have hac : Measure.dirac m ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    by_cases hm : m ∈ s
    · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hm) hs0) hν
    · simp [hm]
  have hint : Integrable (llr (Measure.dirac m) ν) (Measure.dirac m) := integrable_dirac (by simp)
  have hdir_univ : (Measure.dirac m).real univ = 1 := probReal_univ
  have h1 : (Measure.dirac m).real {m} = 1 := by simp [Measure.real]
  rw [klDiv_of_ac_of_integrable hac hint, integral_dirac, probReal_univ, hdir_univ,
    add_sub_cancel_right,
    MeasureTheory.Measure.llr_eq_log_real_div_real_singleton _ _ m hν (measure_ne_top ν {m}),
    h1, one_div, Real.log_inv]

private lemma exists_cond_lower_minimizer {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {x₁ : ℝ} (hx₀ : 0 ≤ x₁) (hxκ : x₁ ≤ (κ : ℝ)) :
    ∃ μ₁ : ProbabilityMeasure ℕ, (μ₁ : Measure ℕ) (Set.Iic κ)ᶜ = 0 ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) (μ₁ : Measure ℕ) ∧
      (∫ k : ℕ, (k : ℝ) ∂(μ₁ : Measure ℕ)) = x₁ ∧
      klDiv (μ₁ : Measure ℕ) (alohaCondPoissonLower b p κ) ≤ alohaCramerRateIBLower b p κ x₁ := by
  have hα : 0 < b * p := mul_pos hb hp
  have _ : IsProbabilityMeasure (alohaCondPoissonLower b p κ) :=
    isProbabilityMeasure_alohaCondPoissonLower hb hp κ
  let π := poissonMeasure (Real.toNNReal (b * p))
  have hZ₁_pos : 0 < π.real (Set.Iic κ) := poissonMeasure_real_Iic_pos hα.le κ
  rcases hx₀.eq_or_lt with rfl | hx₁_pos
  · refine ⟨(Measure.dirac 0).toProbabilityMeasure, ?_, ?_, ?_, ?_⟩
    · rw [Measure.coe_toProbabilityMeasure]
      simp
    · rw [Measure.coe_toProbabilityMeasure]; exact integrable_dirac (by simp)
    · rw [Measure.coe_toProbabilityMeasure, integral_dirac, Nat.cast_zero]
    · have hsing_pos : 0 < (alohaCondPoissonLower b p κ).real {0} := by
        rw [alohaCondPoissonLower_real_singleton,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le κ) h),
          poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le]
        exact div_pos (by positivity) hZ₁_pos
      have hsing_ne : alohaCondPoissonLower b p κ {0} ≠ 0 := fun h0 ↦ by
        simp [Measure.real, h0] at hsing_pos
      rw [Measure.coe_toProbabilityMeasure, klDiv_dirac_of_singleton_ne_zero 0 _ hsing_ne,
        alohaCramerRateIBLower_eq_ofReal_shift hb hp κ le_rfl (Nat.cast_nonneg κ),
        alohaRateIBLower_zero κ]
      simp only [EReal.toReal_zero, zero_mul, sub_zero, add_zero]
      rw [alohaCondPoissonLower_real_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le κ) h),
        poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one,
        Real.log_div (Real.exp_pos _).ne' hZ₁_pos.ne', Real.log_exp]
      refine le_of_eq (congrArg ENNReal.ofReal ?_); ring
  rcases hxκ.eq_or_lt with rfl | hx₁_lt
  · refine ⟨(Measure.dirac κ).toProbabilityMeasure, ?_, ?_, ?_, ?_⟩
    · rw [Measure.coe_toProbabilityMeasure]
      simp
    · rw [Measure.coe_toProbabilityMeasure]; exact integrable_dirac (by simp)
    · rw [Measure.coe_toProbabilityMeasure, integral_dirac]
    · have hsing_pos : 0 < (alohaCondPoissonLower b p κ).real {κ} := by
        rw [alohaCondPoissonLower_real_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
          poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le]
        exact div_pos (by positivity) hZ₁_pos
      have hsing_ne : alohaCondPoissonLower b p κ {κ} ≠ 0 := fun h0 ↦ by
        simp [Measure.real, h0] at hsing_pos
      rw [Measure.coe_toProbabilityMeasure, klDiv_dirac_of_singleton_ne_zero κ _ hsing_ne,
        alohaCramerRateIBLower_eq_ofReal_shift hb hp κ hx₀ le_rfl, alohaRateIBLower_coe κ,
        EReal.toReal_coe, alohaCondPoissonLower_real_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), poissonMeasure_real_singleton,
        Real.coe_toNNReal _ hα.le,
        Real.log_div (div_pos (mul_pos (Real.exp_pos _) (pow_pos hα κ))
          (Nat.cast_pos.mpr (Nat.factorial_pos κ))).ne' hZ₁_pos.ne',
        Real.log_div (mul_pos (Real.exp_pos _) (pow_pos hα κ)).ne'
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)),
        Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero κ hα.ne'), Real.log_exp, Real.log_pow]
      refine le_of_eq (congrArg ENNReal.ofReal ?_); ring
  · obtain ⟨z, hz⟩ := exists_tilt_lower κ hx₁_pos hx₁_lt
    let D := ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)
    have hD : 0 < D := sum_exp_mul_div_factorial_Iic_pos κ z
    let w : ℕ → ℝ := fun k ↦ if k ≤ κ then (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)) / D else 0
    have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by
      dsimp only [w]; split_ifs <;> positivity
    have hwsum : HasSum w 1 := by
      have hsum_fin :
          (∑ k ∈ Finset.Iic κ, w k) =
            (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)) / D := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [w]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Iic.mp hk) h)]
      rw [div_self hD.ne'] at hsum_fin
      rw [← hsum_fin]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        dsimp only [w]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Iic.mpr h) hk)
    have hint_x : Summable fun k : ℕ ↦ (k : ℝ) * w k :=
      summable_of_ne_finset_zero (s := Finset.Iic κ) fun k hk ↦ by
        dsimp only [w]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Iic.mpr h) hk), mul_zero]
    have hx_eq : (∑' k : ℕ, (k : ℝ) * w k) = x₁ := by
      rw [tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ by
        dsimp only [w]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Iic.mpr h) hk), mul_zero]]
      have hsum :
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * w k) =
            (∑ i ∈ Finset.Iic κ, (i : ℝ) * (Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))) / D := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [w]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Iic.mp hk) h), mul_div_assoc']
      rw [hsum]; exact hz
    have hInt := integral_exp_alohaCondPoissonLower hb hp κ z
    rw [alohaCondPoissonLower_def] at hInt
    obtain ⟨hsupp, hint, hmean, hkl⟩ := klDiv_tilted_cond_poisson_eq hb hp (Set.Iic κ)
      measurableSet_Iic hZ₁_pos z x₁ D hD w hw0 hwsum
      (fun k hk ↦ by dsimp only [w]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h)
      (fun k hk ↦ by dsimp only [w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk)
      hint_x hx_eq hInt
    refine ⟨discreteProbMeasure w hw0 hwsum, hsupp, hint, hmean, ?_⟩
    rw [← alohaCondPoissonLower_def] at hkl
    rw [hkl, alohaCramerRateIBLower_def]
    exact le_sSup ⟨z - Real.log (b * p), trivial, rfl⟩

private lemma exists_cond_upper_minimizer {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {x₂ : ℝ} (hx : (κ : ℝ) + 1 ≤ x₂) :
    ∃ μ₂ : ProbabilityMeasure ℕ, (μ₂ : Measure ℕ) (Set.Ioi κ)ᶜ = 0 ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) (μ₂ : Measure ℕ) ∧
      (∫ k : ℕ, (k : ℝ) ∂(μ₂ : Measure ℕ)) = x₂ ∧
      klDiv (μ₂ : Measure ℕ) (alohaCondPoissonUpper b p κ) ≤ alohaCramerRateIBUpper b p κ x₂ := by
  have hα : 0 < b * p := mul_pos hb hp
  have _ : IsProbabilityMeasure (alohaCondPoissonUpper b p κ) :=
    isProbabilityMeasure_alohaCondPoissonUpper hb hp κ
  let π := poissonMeasure (Real.toNNReal (b * p))
  have hZ₂_pos : 0 < π.real (Set.Ioi κ) := poissonMeasure_real_Ioi_pos hα κ
  rcases hx.eq_or_lt with rfl | hx_lt
  · refine ⟨(Measure.dirac (κ + 1)).toProbabilityMeasure, ?_, ?_, ?_, ?_⟩
    · rw [Measure.coe_toProbabilityMeasure]
      simp
    · rw [Measure.coe_toProbabilityMeasure]; exact integrable_dirac (by simp)
    · rw [Measure.coe_toProbabilityMeasure, integral_dirac, Nat.cast_add, Nat.cast_one]
    · have hsing_pos : 0 < (alohaCondPoissonUpper b p κ).real {κ + 1} := by
        rw [alohaCondPoissonUpper_real_singleton,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self κ) h),
          poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le]
        exact div_pos (by positivity) hZ₂_pos
      have hsing_ne : alohaCondPoissonUpper b p κ {κ + 1} ≠ 0 := fun h0 ↦ by
        simp [Measure.real, h0] at hsing_pos
      rw [Measure.coe_toProbabilityMeasure, klDiv_dirac_of_singleton_ne_zero (κ + 1) _ hsing_ne,
        alohaCramerRateIBUpper_eq_ofReal_shift hb hp κ le_rfl, alohaRateIBUpper_add_one κ,
        EReal.toReal_coe, alohaCondPoissonUpper_real_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self κ) h),
        poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le,
        Real.log_div (div_pos (mul_pos (Real.exp_pos _) (pow_pos hα (κ + 1)))
          (Nat.cast_pos.mpr (Nat.factorial_pos (κ + 1)))).ne' hZ₂_pos.ne',
        Real.log_div (mul_pos (Real.exp_pos _) (pow_pos hα (κ + 1))).ne'
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (κ + 1))),
        Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero (κ + 1) hα.ne'), Real.log_exp,
        Real.log_pow, Nat.cast_add, Nat.cast_one]
      refine le_of_eq (congrArg ENNReal.ofReal ?_); ring
  · obtain ⟨z, hz⟩ := exists_tilt_upper κ hx_lt
    let D := ∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)
    have hD : 0 < D := tsum_exp_mul_div_factorial_Ioi_pos κ z
    let w : ℕ → ℝ := fun k ↦ if κ < k then (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)) / D else 0
    have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by dsimp only [w]; split_ifs <;> positivity
    have hw_ind : w = (Set.Ioi κ).indicator
        (fun k ↦ (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)) / D) := by
      ext k; dsimp only [w]
      by_cases hk : κ < k <;> [simp [hk]; simp [hk]]
    have hw_sub : HasSum (fun i : {i : ℕ // κ < i} ↦
        (Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) / D) 1 := by
      have h := ((summable_exp_mul_div_factorial_Ioi κ z).hasSum.div_const D)
      rwa [div_self hD.ne'] at h
    have hwsum : HasSum w 1 := by
      rw [hw_ind]; exact hasSum_subtype_iff_indicator.mp hw_sub
    have hmul_sub : Summable fun i : {i : ℕ // κ < i} ↦
        ((i.1 : ℝ) * (Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ))) / D :=
      ((summable_nat_mul_exp_div_factorial z).subtype _).div_const D
    have hmul_ind : (fun k : ℕ ↦ (k : ℝ) * w k) = (Set.Ioi κ).indicator
        (fun k : ℕ ↦ ((k : ℝ) * (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ))) / D) := by
      ext k; dsimp only [w]
      by_cases hk : κ < k <;> [simp [hk, mul_div_assoc']; simp [hk]]
    have hint_x : Summable fun k : ℕ ↦ (k : ℝ) * w k := by
      rw [hmul_ind]; exact summable_subtype_iff_indicator.mp hmul_sub
    have hx_eq : (∑' k : ℕ, (k : ℝ) * w k) = x₂ := by
      rw [hmul_ind, ← tsum_subtype_eq_of_support_subset (s := Set.Ioi κ)
        (fun k hk ↦ by_contra fun hnk ↦ by simp [hnk] at hk)]
      have htsum : (∑' i : ↑(Set.Ioi κ),
          (Set.Ioi κ).indicator
            (fun k ↦ (k : ℝ) * (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)) / D) i.1) =
          ∑' i : {i : ℕ // κ < i},
            (i.1 : ℝ) * (Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) / D :=
        tsum_congr fun i ↦ Set.indicator_of_mem i.2 _
      rw [htsum, tsum_div_const]; exact hz
    have hInt := integral_exp_alohaCondPoissonUpper hb hp κ z
    rw [alohaCondPoissonUpper_def] at hInt
    obtain ⟨hsupp, hint, hmean, hkl⟩ := klDiv_tilted_cond_poisson_eq hb hp (Set.Ioi κ)
      measurableSet_Ioi hZ₂_pos z x₂ D hD w hw0 hwsum
      (fun k hk ↦ by dsimp only [w]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h)
      (fun k hk ↦ by dsimp only [w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk)
      hint_x hx_eq hInt
    refine ⟨discreteProbMeasure w hw0 hwsum, hsupp, hint, hmean, ?_⟩
    rw [← alohaCondPoissonUpper_def] at hkl
    rw [hkl, alohaCramerRateIBUpper_def]
    exact le_sSup ⟨z - Real.log (b * p), trivial, rfl⟩

/-- Equality of `alohaRateLIB` and `alohaRateLIBAlt` outside the feasible region (both are `∞`). -/
theorem alohaRateLIB_eq_alohaRateLIBAlt_of_not_feasible (b p : ℝ) {κ : ℕ} {x : ℝ × ℝ × ℝ}
    (hx : ¬ IsFeasibleAlohaIB κ x) :
    alohaRateLIB b p κ x = alohaRateLIBAlt b p κ x := by
  rw [alohaRateLIBAlt_of_not_feasible hx, alohaRateLIB_def]
  exact eq_top_iff.mpr (le_iInf₂ fun _ hμ ↦ absurd (hasAlohaIBMoments_imp_isFeasibleAlohaIB hμ) hx)

/-- Equality of `alohaRateLIB` and `alohaRateLIBAlt` on `r = 0` (`s = 0, a ≥ κ + 1`). -/
theorem alohaRateLIB_eq_alohaRateLIBAlt_of_r_eq_zero {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    {x : ℝ × ℝ × ℝ} (hfeas : IsFeasibleAlohaIB κ x) (hr : x.2.2 = 0) :
    alohaRateLIB b p κ x = alohaRateLIBAlt b p κ x := by
  rw [isFeasibleAlohaIB_iff] at hfeas
  have hα : 0 < b * p := mul_pos hb hp
  have hs0 : x.2.1 = 0 := by
    have hs_ge := hfeas.2.2.1
    have hs_le := hfeas.2.2.2.1
    rw [hr, mul_zero] at hs_le
    linarith
  have ha : (κ : ℝ) + 1 ≤ x.1 := by
    have ha_le := hfeas.2.2.2.2.1
    rw [hr, hs0, sub_zero, mul_one, sub_zero] at ha_le
    exact ha_le
  have hx_eq : x = (x.1, 0, 0) := Prod.ext rfl (Prod.ext hs0 hr)
  let π := poissonMeasure (Real.toNNReal (b * p))
  have hZ₂_pos : 0 < π.real (Set.Ioi κ) := poissonMeasure_real_Ioi_pos hα κ
  have hZ₂_le1 : π.real (Set.Ioi κ) ≤ 1 := nat_probReal_le_one π (Set.Ioi κ)
  have hlogZ₂_nonneg : 0 ≤ -Real.log (π.real (Set.Ioi κ)) :=
    neg_nonneg.mpr (Real.log_nonpos hZ₂_pos.le hZ₂_le1)
  have hJ_eq : ENNReal.ofReal (alohaCramerRateIBUpper b p κ x.1).toReal =
      alohaCramerRateIBUpper b p κ x.1 :=
    ENNReal.ofReal_toReal (by
      rw [alohaCramerRateIBUpper_eq_ofReal_shift hb hp κ ha]
      exact ENNReal.ofReal_ne_top)
  have halt_eq : alohaRateLIBAlt b p κ x =
      alohaCramerRateIBUpper b p κ x.1 + ENNReal.ofReal (-Real.log (π.real (Set.Ioi κ))) := by
    rw [hx_eq, alohaRateLIBAlt_eq_cramer_r_eq_zero hb hp κ ha, sub_eq_add_neg,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hlogZ₂_nonneg, hJ_eq]
  rw [halt_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨μ₂, hsupp, hint, hmean, hkl_le⟩ := exists_cond_upper_minimizer hb hp κ ha
    have hμ₂_mom : HasAlohaIBMoments κ μ₂ x := by
      rw [hasAlohaIBMoments_iff]
      have hzero : ∀ k ∈ Finset.Iic κ, (μ₂ : Measure ℕ).real {k} = 0 := fun k hk ↦ by
        have hk_mem : k ∈ (Set.Ioi κ)ᶜ := by simpa using Finset.mem_Iic.mp hk
        have hk_null := measure_mono_null (Set.singleton_subset_iff.mpr hk_mem) hsupp
        simp [Measure.real, hk_null]
      refine ⟨hint, hmean, ?_, ?_⟩
      · rw [hs0]; exact Finset.sum_eq_zero fun k hk ↦ by simp [hzero k hk]
      · rw [hr]; exact Finset.sum_eq_zero fun k hk ↦ hzero k hk
    have hkl_full := klDiv_poisson_eq_of_support hb hp μ₂ (Set.Ioi κ) measurableSet_Ioi hsupp
    dsimp only at hkl_full
    rw [← alohaCondPoissonUpper_def] at hkl_full
    refine (by rw [alohaRateLIB_def]; exact iInf₂_le μ₂ hμ₂_mom :
      alohaRateLIB b p κ x ≤ klDiv (μ₂ : Measure ℕ) π).trans ?_
    rw [hkl_full]
    exact add_le_add hkl_le le_rfl
  · rw [alohaRateLIB_def]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [hasAlohaIBMoments_iff_integral] at hμ
    rcases hμ with ⟨hint, hmean, _, hr_eq⟩
    have hr_zero : (μ : Measure ℕ).real (Set.Iic κ) = 0 := hr_eq.trans hr
    have hsupp : (μ : Measure ℕ) (Set.Ioi κ)ᶜ = 0 := by
      rw [Set.compl_Ioi]
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr_zero
      exact hr_zero.resolve_right (measure_ne_top _ _)
    have hkl_full := klDiv_poisson_eq_of_support hb hp μ (Set.Ioi κ) measurableSet_Ioi hsupp
    dsimp only at hkl_full
    rw [← alohaCondPoissonUpper_def] at hkl_full
    rw [hkl_full]
    exact add_le_add (alohaCramerRateIBUpper_le_klDiv hb hp κ μ hint hmean) le_rfl

/-- Equality of `alohaRateLIB` and `alohaRateLIBAlt` on the boundary `r = 1`
(`a = s, 0 ≤ s ≤ κ`). -/
theorem alohaRateLIB_eq_alohaRateLIBAlt_of_r_eq_one {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    {x : ℝ × ℝ × ℝ} (hfeas : IsFeasibleAlohaIB κ x) (hr : x.2.2 = 1) :
    alohaRateLIB b p κ x = alohaRateLIBAlt b p κ x := by
  rw [isFeasibleAlohaIB_iff] at hfeas
  have hα : 0 < b * p := mul_pos hb hp
  have hs₀ : 0 ≤ x.2.1 := hfeas.2.2.1
  have hsκ : x.2.1 ≤ (κ : ℝ) := by simpa [hr] using hfeas.2.2.2.1
  have ha_eq : x.1 = x.2.1 := hfeas.2.2.2.2.2 hr
  have hx_eq : x = (x.2.1, x.2.1, 1) := Prod.ext ha_eq (Prod.ext rfl hr)
  let π := poissonMeasure (Real.toNNReal (b * p))
  have hZ₁_pos : 0 < π.real (Set.Iic κ) := poissonMeasure_real_Iic_pos hα.le κ
  have hZ₁_le1 : π.real (Set.Iic κ) ≤ 1 := nat_probReal_le_one π (Set.Iic κ)
  have hlogZ₁_nonneg : 0 ≤ -Real.log (π.real (Set.Iic κ)) :=
    neg_nonneg.mpr (Real.log_nonpos hZ₁_pos.le hZ₁_le1)
  have hJ_eq : ENNReal.ofReal (alohaCramerRateIBLower b p κ x.2.1).toReal =
      alohaCramerRateIBLower b p κ x.2.1 :=
    ENNReal.ofReal_toReal (by
      rw [alohaCramerRateIBLower_eq_ofReal_shift hb hp κ hs₀ hsκ]
      exact ENNReal.ofReal_ne_top)
  have halt_eq : alohaRateLIBAlt b p κ x =
      alohaCramerRateIBLower b p κ x.2.1 + ENNReal.ofReal (-Real.log (π.real (Set.Iic κ))) := by
    rw [hx_eq, alohaRateLIBAlt_eq_cramer_r_eq_one hb hp κ hs₀ hsκ, sub_eq_add_neg,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hlogZ₁_nonneg, hJ_eq]
  rw [halt_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨μ₁, hsupp, hint, hmean, hkl_le⟩ := exists_cond_lower_minimizer hb hp κ hs₀ hsκ
    have hzero : ∀ k ∉ Finset.Iic κ, (μ₁ : Measure ℕ).real {k} = 0 := fun k hk ↦ by
      have hk_mem : k ∈ (Set.Iic κ)ᶜ := by simpa using hk
      have hk_null := measure_mono_null (Set.singleton_subset_iff.mpr hk_mem) hsupp
      simp [Measure.real, hk_null]
    have htsum_x :
        (∑' k : ℕ, (k : ℝ) * (μ₁ : Measure ℕ).real {k}) =
          ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ₁ : Measure ℕ).real {k} :=
      tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ by rw [hzero k hk, mul_zero]
    have htsum_1 :
        (∑' k : ℕ, (μ₁ : Measure ℕ).real {k}) = ∑ k ∈ Finset.Iic κ, (μ₁ : Measure ℕ).real {k} :=
      tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ hzero k hk
    have hμ₁_mom : HasAlohaIBMoments κ μ₁ x := by
      rw [hasAlohaIBMoments_iff]
      refine ⟨hint, hmean.trans ha_eq.symm, ?_, ?_⟩
      · rw [← htsum_x, ← nat_integral_eq_tsum _ hint]; exact hmean
      · rw [← htsum_1, probMeasure_real_tsum_one, hr]
    have hkl_full := klDiv_poisson_eq_of_support hb hp μ₁ (Set.Iic κ) measurableSet_Iic hsupp
    dsimp only at hkl_full
    rw [← alohaCondPoissonLower_def] at hkl_full
    refine (by rw [alohaRateLIB_def]; exact iInf₂_le μ₁ hμ₁_mom :
      alohaRateLIB b p κ x ≤ klDiv (μ₁ : Measure ℕ) π).trans ?_
    rw [hkl_full]
    exact add_le_add hkl_le le_rfl
  · rw [alohaRateLIB_def]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [hasAlohaIBMoments_iff] at hμ
    rcases hμ with ⟨_, _, hs_eq, hr_eq⟩
    have hr_one : (μ : Measure ℕ).real (Set.Iic κ) = 1 := by
      rw [← Finset.coe_Iic, ← nat_sum_measureReal_singleton, hr_eq, hr]
    have hsupp : (μ : Measure ℕ) (Set.Iic κ)ᶜ = 0 := by
      have hc : (μ : Measure ℕ).real (Set.Iic κ)ᶜ = 0 := by
        rw [nat_probReal_compl, hr_one, sub_self]
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hc
      exact hc.resolve_right (measure_ne_top _ _)
    have hkl_full := klDiv_poisson_eq_of_support hb hp μ (Set.Iic κ) measurableSet_Iic hsupp
    dsimp only at hkl_full
    rw [← alohaCondPoissonLower_def] at hkl_full
    rw [hkl_full]
    exact add_le_add (alohaCramerRateIBLower_le_klDiv hb hp κ μ hsupp hs_eq) le_rfl

/-- Equality of `alohaRateLIB` and `alohaRateLIBAlt` on the interior `(0 < r < 1)` feasible
region. -/
theorem alohaRateLIB_eq_alohaRateLIBAlt_of_interior {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    {x : ℝ × ℝ × ℝ} (hfeas : IsFeasibleAlohaIB κ x) (hr₀ : 0 < x.2.2) (hr₁ : x.2.2 < 1) :
    alohaRateLIB b p κ x = alohaRateLIBAlt b p κ x := by
  rw [isFeasibleAlohaIB_iff] at hfeas
  have hα : 0 < b * p := mul_pos hb hp
  let a := x.1; let s := x.2.1; let r := x.2.2
  have hs₀ : 0 ≤ s := hfeas.2.2.1
  have hsκ : s ≤ (κ : ℝ) * r := hfeas.2.2.2.1
  have ha : ((κ : ℝ) + 1) * (1 - r) ≤ a - s := hfeas.2.2.2.2.1
  have hr₂ : 0 < 1 - r := sub_pos.mpr hr₁
  let x₁ := s / r
  let x₂ := (a - s) / (1 - r)
  have hx₁₀ : 0 ≤ x₁ := div_nonneg hs₀ hr₀.le
  have hx₁κ : x₁ ≤ (κ : ℝ) := (div_le_iff₀ hr₀).mpr hsκ
  have hx₂ : (κ : ℝ) + 1 ≤ x₂ := (le_div_iff₀ hr₂).mpr ha
  let π := poissonMeasure (Real.toNNReal (b * p))
  let Z₁ := π.real (Set.Iic κ)
  let Z₂ := π.real (Set.Ioi κ)
  have hZ₁_pos : 0 < Z₁ := poissonMeasure_real_Iic_pos hα.le κ
  have hZ₂_pos : 0 < Z₂ := poissonMeasure_real_Ioi_pos hα κ
  let J₁ := (alohaCramerRateIBLower b p κ x₁).toReal
  let J₂ := (alohaCramerRateIBUpper b p κ x₂).toReal
  have hJ₁_eq : ENNReal.ofReal J₁ = alohaCramerRateIBLower b p κ x₁ :=
    ENNReal.ofReal_toReal (by
      rw [alohaCramerRateIBLower_eq_ofReal_shift hb hp κ hx₁₀ hx₁κ]
      exact ENNReal.ofReal_ne_top)
  have hJ₂_eq : ENNReal.ofReal J₂ = alohaCramerRateIBUpper b p κ x₂ :=
    ENNReal.ofReal_toReal (by
      rw [alohaCramerRateIBUpper_eq_ofReal_shift hb hp κ hx₂]
      exact ENNReal.ofReal_ne_top)
  let C := r * Real.log (r / Z₁) + (1 - r) * Real.log ((1 - r) / Z₂)
  have hC_nonneg : 0 ≤ C := by
    have hZ_sum : Z₁ + Z₂ = 1 := by
      dsimp only [Z₁, Z₂]; rw [← Set.compl_Iic, nat_probReal_compl]; ring
    have h1 := mul_log_div_add_sub_nonneg hr₀ hZ₁_pos
    have h2 := mul_log_div_add_sub_nonneg hr₂ hZ₂_pos
    dsimp only [C]; linarith
  have hcomb_eq :
      ENNReal.ofReal r * alohaCramerRateIBLower b p κ x₁ +
        ENNReal.ofReal (1 - r) * alohaCramerRateIBUpper b p κ x₂ + ENNReal.ofReal C =
        alohaRateLIBAlt b p κ x := by
    rw [← hJ₁_eq, ← hJ₂_eq, ← ENNReal.ofReal_mul hr₀.le, ← ENNReal.ofReal_mul hr₂.le,
      ← ENNReal.ofReal_add (mul_nonneg hr₀.le ENNReal.toReal_nonneg)
        (mul_nonneg hr₂.le ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hr₀.le ENNReal.toReal_nonneg)
        (mul_nonneg hr₂.le ENNReal.toReal_nonneg)) hC_nonneg]
    have hx_eq : x = (a, s, r) := Prod.ext rfl (Prod.ext rfl rfl)
    rw [hx_eq, alohaRateLIBAlt_eq_cramer hb hp κ hr₀ hr₁ hs₀ hsκ ha]
    dsimp only [C, J₁, J₂, x₁, x₂, Z₁, Z₂, π]
    rw [Real.log_div hr₀.ne' hZ₁_pos.ne', Real.log_div hr₂.ne' hZ₂_pos.ne']
    refine congrArg ENNReal.ofReal ?_; ring
  rw [← hcomb_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨μ₁, hsupp₁, hint₁, hmean₁, hkl₁⟩ := exists_cond_lower_minimizer hb hp κ hx₁₀ hx₁κ
    obtain ⟨μ₂, hsupp₂, hint₂, hmean₂, hkl₂⟩ := exists_cond_upper_minimizer hb hp κ hx₂
    let w : ℕ → ℝ := fun k ↦ r * (μ₁ : Measure ℕ).real {k} + (1 - r) * (μ₂ : Measure ℕ).real {k}
    have hw0 : ∀ k, 0 ≤ w k := fun k ↦
      add_nonneg (mul_nonneg hr₀.le measureReal_nonneg) (mul_nonneg hr₂.le measureReal_nonneg)
    have hwsum : HasSum w 1 := by
      have h1 := ((probMeasure_real_hasSum_one (μ₁ : Measure ℕ)).mul_left r).add
        ((probMeasure_real_hasSum_one (μ₂ : Measure ℕ)).mul_left (1 - r))
      simpa [w] using h1
    let μ := discreteProbMeasure w hw0 hwsum
    have hμ_sing : ∀ k : ℕ, (μ : Measure ℕ).real {k} = w k :=
      fun k ↦ discreteProbMeasure_real_singleton w hw0 hwsum k
    have hμ₁_zero : ∀ k : ℕ, κ < k → (μ₁ : Measure ℕ).real {k} = 0 := fun k hk ↦ by
      have hk_null := measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hk)) hsupp₁
      simp [Measure.real, hk_null]
    have hμ₂_zero : ∀ k : ℕ, k ≤ κ → (μ₂ : Measure ℕ).real {k} = 0 := fun k hk ↦ by
      have hk_null := measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hk)) hsupp₂
      simp [Measure.real, hk_null]
    have hμ₁_sum_Iic : (∑ k ∈ Finset.Iic κ, (μ₁ : Measure ℕ).real {k}) = 1 := by
      have htsum_1 :
          (∑' k : ℕ, (μ₁ : Measure ℕ).real {k}) = ∑ k ∈ Finset.Iic κ, (μ₁ : Measure ℕ).real {k} :=
        tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ hμ₁_zero k (by simpa using hk)
      rw [← htsum_1, probMeasure_real_tsum_one]
    have hμ_Iic : (μ : Measure ℕ).real (Set.Iic κ) = r := by
      rw [← Finset.coe_Iic, ← nat_sum_measureReal_singleton]
      calc ∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}
          = ∑ k ∈ Finset.Iic κ, (r * (μ₁ : Measure ℕ).real {k} + 0) :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [hμ_sing k]; dsimp only [w]
                rw [hμ₂_zero k (Finset.mem_Iic.mp hk), mul_zero]
        _ = r * ∑ k ∈ Finset.Iic κ, (μ₁ : Measure ℕ).real {k} := by
              simp only [add_zero, ← Finset.mul_sum]
        _ = r := by rw [hμ₁_sum_Iic, mul_one]
    have hμ_Ioi : (μ : Measure ℕ).real (Set.Ioi κ) = 1 - r := by
      rw [← Set.compl_Iic, nat_probReal_compl, hμ_Iic]
    have hsum_k1 := nat_summable_mul_real_singleton (μ₁ : Measure ℕ) hint₁
    have hsum_k2 := nat_summable_mul_real_singleton (μ₂ : Measure ℕ) hint₂
    have hint_μ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) := by
      refine nat_integrable_of_nonneg _ (fun _ ↦ Nat.cast_nonneg _) ?_
      simp_rw [hμ_sing]
      have heq : (fun k : ℕ ↦ (k : ℝ) * w k) = fun k : ℕ ↦
          r * ((k : ℝ) * (μ₁ : Measure ℕ).real {k}) +
            (1 - r) * ((k : ℝ) * (μ₂ : Measure ℕ).real {k}) := by
        ext k; dsimp only [w]; ring
      rw [heq]; exact (hsum_k1.mul_left r).add (hsum_k2.mul_left (1 - r))
    have ha_μ : ∫ k : ℕ, (k : ℝ) ∂(μ : Measure ℕ) = a := by
      rw [nat_integral_eq_tsum _ hint_μ]
      simp_rw [hμ_sing]
      have heq : (fun k : ℕ ↦ (k : ℝ) * w k) = fun k : ℕ ↦
          r * ((k : ℝ) * (μ₁ : Measure ℕ).real {k}) +
            (1 - r) * ((k : ℝ) * (μ₂ : Measure ℕ).real {k}) := by
        ext k; dsimp only [w]; ring
      rw [heq, (hsum_k1.mul_left r).tsum_add (hsum_k2.mul_left (1 - r)), tsum_mul_left,
        tsum_mul_left, ← nat_integral_eq_tsum _ hint₁, ← nat_integral_eq_tsum _ hint₂,
        hmean₁, hmean₂]
      dsimp only [x₁, x₂]
      rw [mul_div_cancel₀ _ hr₀.ne', mul_div_cancel₀ _ hr₂.ne']; ring
    have hs_μ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s := by
      have htsum_x :
          (∑' k : ℕ, (k : ℝ) * (μ₁ : Measure ℕ).real {k}) =
            ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ₁ : Measure ℕ).real {k} :=
        tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ by rw [hμ₁_zero k (by simpa using hk), mul_zero]
      have h1 : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ₁ : Measure ℕ).real {k}) = x₁ := by
        rw [← htsum_x, ← nat_integral_eq_tsum _ hint₁, hmean₁]
      calc ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}
          = ∑ k ∈ Finset.Iic κ, r * ((k : ℝ) * (μ₁ : Measure ℕ).real {k}) :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [hμ_sing k]; dsimp only [w]
                rw [hμ₂_zero k (Finset.mem_Iic.mp hk), mul_zero, add_zero]; ring
        _ = r * ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ₁ : Measure ℕ).real {k} :=
              (Finset.mul_sum _ _ _).symm
        _ = r * x₁ := by rw [h1]
        _ = s := mul_div_cancel₀ _ hr₀.ne'
    have hr_μ : (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = r := by
      rw [nat_sum_measureReal_singleton, Finset.coe_Iic, hμ_Iic]
    have hμ_mom : HasAlohaIBMoments κ μ x :=
      hasAlohaIBMoments_iff.mpr ⟨hint_μ, ha_μ, hs_μ, hr_μ⟩
    have _ : IsProbabilityMeasure ((μ : Measure ℕ)[|Set.Iic κ]) :=
      ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
        have : (μ : Measure ℕ).real (Set.Iic κ) = 0 := by simp [Measure.real, h0]
        linarith
    have _ : IsProbabilityMeasure ((μ : Measure ℕ)[|Set.Ioi κ]) :=
      ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
        have : (μ : Measure ℕ).real (Set.Ioi κ) = 0 := by simp [Measure.real, h0]
        linarith
    have hcond₁_eq : (μ : Measure ℕ)[|Set.Iic κ] = (μ₁ : Measure ℕ) := by
      refine measure_eq_of_real_singleton_eq fun k ↦ ?_
      by_cases hk : k ≤ κ
      · rw [cond_real_singleton_of_mem hk, hμ_Iic, hμ_sing k]
        dsimp only [w]; rw [hμ₂_zero k hk, mul_zero, add_zero, mul_div_cancel_left₀ _ hr₀.ne']
      · rw [cond_real_singleton_of_notMem hk, hμ₁_zero k (lt_of_not_ge hk)]
    have hcond₂_eq : (μ : Measure ℕ)[|Set.Ioi κ] = (μ₂ : Measure ℕ) := by
      refine measure_eq_of_real_singleton_eq fun k ↦ ?_
      by_cases hk : κ < k
      · rw [cond_real_singleton_of_mem hk, hμ_Ioi, hμ_sing k]
        dsimp only [w]; rw [hμ₁_zero k hk, mul_zero, zero_add, mul_div_cancel_left₀ _ hr₂.ne']
      · rw [cond_real_singleton_of_notMem hk, hμ₂_zero k (not_lt.mp hk)]
    have hdecomp := klDiv_poisson_decomp hb hp κ μ (hμ_Iic.symm ▸ hr₀) (hμ_Iic.symm ▸ hr₁)
    dsimp only at hdecomp
    rw [hμ_Iic, hcond₁_eq, hcond₂_eq] at hdecomp
    refine (by rw [alohaRateLIB_def]; exact iInf₂_le μ hμ_mom :
      alohaRateLIB b p κ x ≤ klDiv (μ : Measure ℕ) π).trans ?_
    rw [hdecomp]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hkl₁ bot_le) (mul_le_mul_of_nonneg_left hkl₂ bot_le))
      le_rfl
  · rw [alohaRateLIB_def]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [hasAlohaIBMoments_iff] at hμ
    rcases hμ with ⟨hint, ha_μ, hs_μ, hr_μ⟩
    have hr_set : (μ : Measure ℕ).real (Set.Iic κ) = r := by
      rw [← Finset.coe_Iic, ← nat_sum_measureReal_singleton, hr_μ]
    have hr_Ioi : (μ : Measure ℕ).real (Set.Ioi κ) = 1 - r := by
      rw [← Set.compl_Iic, nat_probReal_compl, hr_set]
    have _ : IsProbabilityMeasure ((μ : Measure ℕ)[|Set.Iic κ]) :=
      ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
        have : (μ : Measure ℕ).real (Set.Iic κ) = 0 := by simp [Measure.real, h0]
        linarith
    have _ : IsProbabilityMeasure ((μ : Measure ℕ)[|Set.Ioi κ]) :=
      ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
        have : (μ : Measure ℕ).real (Set.Ioi κ) = 0 := by simp [Measure.real, h0]
        linarith
    let μ₁ := ((μ : Measure ℕ)[|Set.Iic κ]).toProbabilityMeasure
    let μ₂ := ((μ : Measure ℕ)[|Set.Ioi κ]).toProbabilityMeasure
    have hsupp₁ : (μ₁ : Measure ℕ) (Set.Iic κ)ᶜ = 0 := by
      rw [Measure.coe_toProbabilityMeasure, ProbabilityTheory.cond, smul_apply,
        Measure.restrict_apply measurableSet_Iic.compl, Set.compl_inter_self, measure_empty,
        smul_zero]
    have hmean₁ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ₁ : Measure ℕ).real {k}) = x₁ := by
      have hsum :
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ₁ : Measure ℕ).real {k}) =
            (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) / r := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Measure.coe_toProbabilityMeasure, cond_real_singleton_of_mem (Finset.mem_Iic.mp hk),
          hr_set, mul_div_assoc']
      rw [hsum, hs_μ]
    have hsum_x : Summable fun k : ℕ ↦ (k : ℝ) * (μ : Measure ℕ).real {k} :=
      nat_summable_mul_real_singleton _ hint
    have hsum_μ₂ : Summable fun k : ℕ ↦ (k : ℝ) * (μ₂ : Measure ℕ).real {k} := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
        (fun k ↦ ?_) (hsum_x.mul_left (1 - r)⁻¹)
      dsimp only [μ₂]
      rw [Measure.coe_toProbabilityMeasure]
      by_cases hk : κ < k
      · rw [cond_real_singleton_of_mem hk, hr_Ioi, div_eq_inv_mul]; ring_nf; rfl
      · rw [cond_real_singleton_of_notMem hk, mul_zero]
        exact mul_nonneg (inv_nonneg.mpr hr₂.le) (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    have hint₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ₂ : Measure ℕ) :=
      nat_integrable_of_nonneg _ (fun _ ↦ Nat.cast_nonneg _) hsum_μ₂
    have hmean₂ : (∫ k : ℕ, (k : ℝ) ∂(μ₂ : Measure ℕ)) = x₂ := by
      rw [nat_integral_eq_tsum _ hint₂]
      have hsplit := hsum_x.sum_add_tsum_compl (s := Finset.Iic κ)
      rw [hs_μ, ← nat_integral_eq_tsum _ hint, ha_μ] at hsplit
      have htail :
          (∑' k : ↑((Finset.Iic κ : Set ℕ)ᶜ), (k.1 : ℝ) * (μ : Measure ℕ).real {k.1}) = a - s := by
        linarith
      have htsum_eq :
          (∑' k : ℕ, (k : ℝ) * (μ₂ : Measure ℕ).real {k}) =
            (∑' k : ↑((Finset.Iic κ : Set ℕ)ᶜ),
              (k.1 : ℝ) * (μ₂ : Measure ℕ).real {k.1}) := by
        refine (tsum_subtype_eq_of_support_subset (s := (Finset.Iic κ : Set ℕ)ᶜ) fun k hk ↦ ?_).symm
        by_contra hnk
        have hk_le : k ≤ κ := by simpa using hnk
        dsimp only [μ₂] at hk
        simp only [Function.mem_support, ne_eq] at hk
        rw [Measure.coe_toProbabilityMeasure, cond_real_singleton_of_notMem (not_lt.mpr hk_le),
          mul_zero] at hk
        exact hk rfl
      have hterm :
          (∑' k : ↑((Finset.Iic κ : Set ℕ)ᶜ), (k.1 : ℝ) * (μ₂ : Measure ℕ).real {k.1}) =
            (∑' k : ↑((Finset.Iic κ : Set ℕ)ᶜ), (k.1 : ℝ) * (μ : Measure ℕ).real {k.1}) /
              (1 - r) := by
        rw [← tsum_div_const]
        refine tsum_congr fun k ↦ ?_
        have hk_gt : κ < k.1 := by have := k.2; simpa using this
        dsimp only [μ₂]
        rw [Measure.coe_toProbabilityMeasure, cond_real_singleton_of_mem hk_gt, hr_Ioi,
          mul_div_assoc']
      rw [htsum_eq, hterm, htail]
    have hlow := alohaCramerRateIBLower_le_klDiv hb hp κ μ₁ hsupp₁ hmean₁
    have hhigh := alohaCramerRateIBUpper_le_klDiv hb hp κ μ₂ hint₂ hmean₂
    dsimp only [μ₁, μ₂] at hlow hhigh
    rw [Measure.coe_toProbabilityMeasure] at hlow hhigh
    have hdecomp := klDiv_poisson_decomp hb hp κ μ (hr_set.symm ▸ hr₀) (hr_set.symm ▸ hr₁)
    dsimp only at hdecomp
    rw [hr_set] at hdecomp
    rw [hdecomp]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hlow bot_le) (mul_le_mul_of_nonneg_left hhigh bot_le))
      le_rfl

/-- Global equality of the Cramér–Legendre rate function `alohaRateLIBAlt` and the variational
relative-entropy rate function `alohaRateLIB` for all `0 < b`, `0 < p`, and `κ : ℕ`. -/
theorem alohaRateLIBAlt_eq_alohaRateLIB {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    alohaRateLIBAlt b p κ = alohaRateLIB b p κ := by
  funext x
  symm
  by_cases hfeas : IsFeasibleAlohaIB κ x
  · by_cases hr0 : x.2.2 = 0
    · exact alohaRateLIB_eq_alohaRateLIBAlt_of_r_eq_zero hb hp hfeas hr0
    · by_cases hr1 : x.2.2 = 1
      · exact alohaRateLIB_eq_alohaRateLIBAlt_of_r_eq_one hb hp hfeas hr1
      · have hfeas' := (isFeasibleAlohaIB_iff).mp hfeas
        exact alohaRateLIB_eq_alohaRateLIBAlt_of_interior hb hp hfeas
          (lt_of_le_of_ne hfeas'.1 (Ne.symm hr0)) (lt_of_le_of_ne hfeas'.2.1 hr1)
  · exact alohaRateLIB_eq_alohaRateLIBAlt_of_not_feasible b p hfeas

/-- For `0 < b` and `0 < p`, `alohaRateLIBAlt b p κ` is a good rate function on `ℝ × ℝ × ℝ`. -/
theorem isGoodRateFunction_alohaRateLIBAlt {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    IsGoodRateFunction (alohaRateLIBAlt b p κ) := by
  rw [alohaRateLIBAlt_eq_alohaRateLIB hb hp κ]
  exact isGoodRateFunction_alohaRateLIB b p κ

/-- Large deviation principle for `(A_N, S_N, R_N) / N` under rule `(L)` in scenario `(IB)` with
the Cramér–Legendre rate function `alohaRateLIBAlt b p κ`. -/
theorem hasLDP_alohaLocalIB_alt {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaLocalIBLaw b p κ) (alohaRateLIBAlt b p κ) := by
  rw [alohaRateLIBAlt_eq_alohaRateLIB hb hp κ]
  exact hasLDP_alohaLocalIB hb.le hp.le κ

end RateGluing

/-! ### 2. Supporting Section 2.3 alternate-proof ingredients -/

section AlternateIngredients

private def stirlingLogErr (m : ℕ) : ℝ :=
  if m = 0 then 0 else Real.log (Stirling.stirlingSeq m) + (1 / 2 : ℝ) * Real.log (2 * (m : ℝ))

private lemma log_factorial_eq_mul_log_sub_add_err (m : ℕ) :
    Real.log (m.factorial : ℝ) = (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + stirlingLogErr m := by
  rcases m with _ | m
  · simp [stirlingLogErr]
  · have h := Stirling.log_stirlingSeq_formula (m + 1)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    dsimp only [stirlingLogErr]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero m))]
    linarith

private lemma abs_stirlingLogErr_le {m N : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    |stirlingLogErr m| ≤
      max |Real.log (Real.sqrt Real.pi)| |Real.log (Real.exp 1 / Real.sqrt 2)| +
        (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (N : ℝ) := by
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [stirlingLogErr, ↓reduceIte, abs_zero]
    positivity
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
    have hlow : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq (n + 1)) :=
      Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos)
        (Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero n))
    have hhigh : Real.log (Stirling.stirlingSeq (n + 1)) ≤
        Real.log (Real.exp 1 / Real.sqrt 2) := by
      rw [← Stirling.stirlingSeq_one]
      exact Real.log_le_log (Stirling.stirlingSeq'_pos n)
        (Stirling.stirlingSeq'_antitone (Nat.zero_le n))
    have hseq_abs : |Real.log (Stirling.stirlingSeq (n + 1))| ≤
        max |Real.log (Real.sqrt Real.pi)| |Real.log (Real.exp 1 / Real.sqrt 2)| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log (Real.sqrt Real.pi)),
          le_max_left |Real.log (Real.sqrt Real.pi)| |Real.log (Real.exp 1 / Real.sqrt 2)|],
        by linarith [le_abs_self (Real.log (Real.exp 1 / Real.sqrt 2)),
          le_max_right |Real.log (Real.sqrt Real.pi)| |Real.log (Real.exp 1 / Real.sqrt 2)|]⟩
    have h2m_nonneg : 0 ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (n + 1)))
    have h2m_le : Real.log (2 * ((n + 1 : ℕ) : ℝ)) ≤ Real.log 2 + Real.log (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [← Real.log_mul (by norm_num) hNpos.ne']
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast (by omega : 2 * (n + 1) ≤ 2 * N)
    dsimp only [stirlingLogErr]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero n))]
    calc |Real.log (Stirling.stirlingSeq (n + 1)) +
          (1 / 2 : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ))|
        ≤ |Real.log (Stirling.stirlingSeq (n + 1))| +
            |(1 / 2 : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ))| := abs_add_le _ _
      _ = |Real.log (Stirling.stirlingSeq (n + 1))| +
            (1 / 2 : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ)) := by
            rw [abs_of_nonneg (mul_nonneg (by positivity) h2m_nonneg)]
      _ ≤ max |Real.log (Real.sqrt Real.pi)| |Real.log (Real.exp 1 / Real.sqrt 2)| +
            (1 / 2 : ℝ) * (Real.log 2 + Real.log (N : ℝ)) := add_le_add hseq_abs (by linarith)
      _ = max |Real.log (Real.sqrt Real.pi)| |Real.log (Real.exp 1 / Real.sqrt 2)| +
            (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (N : ℝ) := by ring

private lemma nat_mul_log_nat_eq (m N : ℕ) (hN : 1 ≤ N) :
    (m : ℝ) * Real.log (m : ℝ) =
      (N : ℝ) * (((m : ℝ) / (N : ℝ)) * Real.log ((m : ℝ) / (N : ℝ))) +
        (m : ℝ) * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [Real.log_div hm_pos.ne' hNpos.ne']
    field_simp; ring

/-- Stirling combinatorial asymptotics for binomial coefficients: if `k N ≤ N` eventually and
`(k N : ℝ) / N → r`, then `-(1 / N) * log (N.choose (k N)) → r log r + (1 - r) log (1 - r)`. -/
theorem tendsto_neg_one_div_mul_log_choose {r : ℝ} {k : ℕ → ℕ}
    (hk_le : ∀ᶠ N in atTop, k N ≤ N)
    (hk_lim : Tendsto (fun N : ℕ ↦ (k N : ℝ) / (N : ℝ)) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ ↦ -(1 / (N : ℝ)) * Real.log (N.choose (k N) : ℝ)) atTop
      (𝓝 (r * Real.log r + (1 - r) * Real.log (1 - r))) := by
  let C₀ : ℝ := max |Real.log (Real.sqrt Real.pi)| |Real.log (Real.exp 1 / Real.sqrt 2)| +
    (1 / 2 : ℝ) * Real.log 2
  let bound : ℕ → ℝ := fun N ↦ 3 * (C₀ + (1 / 2 : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
  have hlog_div : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hinv_div : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hbound : Tendsto bound atTop (𝓝 0) := by
    have heq : bound = fun N : ℕ ↦
        (3 * C₀) * ((1 : ℝ) / (N : ℝ)) + (3 / 2 : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) := by
      ext N; dsimp only [bound]; ring
    rw [heq]
    simpa using (tendsto_const_nhds.mul hinv_div).add (tendsto_const_nhds.mul hlog_div)
  let main : ℕ → ℝ := fun N ↦
    ((k N : ℝ) / (N : ℝ)) * Real.log ((k N : ℝ) / (N : ℝ)) +
      (1 - (k N : ℝ) / (N : ℝ)) * Real.log (1 - (k N : ℝ) / (N : ℝ))
  have hmain : Tendsto main atTop (𝓝 (r * Real.log r + (1 - r) * Real.log (1 - r))) := by
    have h1 := Real.continuous_mul_log.continuousAt.tendsto.comp hk_lim
    have h2 := Real.continuous_mul_log.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hk_lim)
    exact h1.add h2
  have hev_diff : ∀ᶠ N : ℕ in atTop,
      |(-(1 / (N : ℝ)) * Real.log (N.choose (k N) : ℝ)) - main N| ≤ bound N := by
    filter_upwards [hk_le, eventually_ge_atTop (1 : ℕ)] with N hkN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hchoose : (N.choose (k N) : ℝ) =
        (N.factorial : ℝ) / (((k N).factorial : ℝ) * ((N - k N).factorial : ℝ)) :=
      Nat.cast_choose (K := ℝ) hkN
    have hlog_choose : Real.log (N.choose (k N) : ℝ) =
        Real.log (N.factorial : ℝ) - Real.log ((k N).factorial : ℝ) -
          Real.log ((N - k N).factorial : ℝ) := by
      rw [hchoose, Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
        Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      ring
    have hsub_cast : ((N - k N : ℕ) : ℝ) = (N : ℝ) - (k N : ℝ) := Nat.cast_sub hkN
    have hsub_div : ((N - k N : ℕ) : ℝ) / (N : ℝ) = 1 - (k N : ℝ) / (N : ℝ) := by
      rw [hsub_cast, sub_div, div_self hNpos.ne']
    rw [hlog_choose, log_factorial_eq_mul_log_sub_add_err N,
      log_factorial_eq_mul_log_sub_add_err (k N), log_factorial_eq_mul_log_sub_add_err (N - k N),
      nat_mul_log_nat_eq (k N) N hN1, nat_mul_log_nat_eq (N - k N) N hN1, hsub_div, hsub_cast]
    have hlog_eq :
        -(1 / (N : ℝ)) *
            ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + stirlingLogErr N -
              ((N : ℝ) * ((k N : ℝ) / (N : ℝ) * Real.log ((k N : ℝ) / (N : ℝ))) +
                (k N : ℝ) * Real.log (N : ℝ) - (k N : ℝ) + stirlingLogErr (k N)) -
              ((N : ℝ) * ((1 - (k N : ℝ) / (N : ℝ)) * Real.log (1 - (k N : ℝ) / (N : ℝ))) +
                ((N : ℝ) - (k N : ℝ)) * Real.log (N : ℝ) - ((N : ℝ) - (k N : ℝ)) +
                stirlingLogErr (N - k N))) - main N =
          -(stirlingLogErr N - stirlingLogErr (k N) - stirlingLogErr (N - k N)) / (N : ℝ) := by
      dsimp only [main]; field_simp; ring
    rw [hlog_eq, abs_div, abs_neg, abs_of_pos hNpos]
    have h1 := abs_stirlingLogErr_le (m := N) hN1 le_rfl
    have h2 := abs_stirlingLogErr_le (m := k N) hN1 hkN
    have h3 := abs_stirlingLogErr_le (m := N - k N) hN1 (Nat.sub_le N (k N))
    have htri : |stirlingLogErr N - stirlingLogErr (k N) - stirlingLogErr (N - k N)| ≤
        |stirlingLogErr N| + |stirlingLogErr (k N)| + |stirlingLogErr (N - k N)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    dsimp only [C₀] at h1 h2 h3 ⊢; linarith
  have hdiff_lim :
      Tendsto (fun N : ℕ ↦ (-(1 / (N : ℝ)) * Real.log (N.choose (k N) : ℝ)) - main N)
        atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbound (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hev_diff.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h))
  simpa [sub_add_cancel] using hdiff_lim.add hmain

private lemma hasLDP_empiricalMean_measure_nat (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hexp : ∀ t : ℝ, Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) μ)
    {rate : ℝ → ℝ≥0∞}
    (hrate : ∀ x : ℝ, rate x =
      sSup ((fun y : ℝ ↦
        ENNReal.ofReal (x * y - Real.log (∫ k : ℕ, Real.exp (y * (k : ℝ)) ∂μ))) '' Set.univ)) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ μ).map
        (fun x : Fin N → ℕ ↦ (∑ j : Fin N, (x j : ℝ)) / (N : ℝ)))
      rate := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℕ) → ℝ := fun k ω ↦ (ω k : ℝ)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ k ↦ (k : ℝ))
      (fun _ ↦ measurable_of_countable _)
  have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℕ ↦ ω k) P μ :=
    fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
  have hlaw_k : ∀ k : ℕ, HasLaw (X k) (μ.map Nat.cast) P := fun k ↦
    (HasLaw.mk (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable rfl).comp
      (hmp k).hasLaw
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hlaw_k k).identDistrib (hlaw_k 0)
  have hexp0 : ∀ t : ℝ, Integrable (fun ω : ℕ → ℕ ↦ Real.exp (t * X 0 ω)) P := fun t ↦ by
    have hmap : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
        (P.map (fun ω : ℕ → ℕ ↦ ω 0)) := by
      rw [(hmp 0).map_eq]; exact hexp t
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (hmp 0).measurable.aemeasurable).mp hmap
  have hldp := hasLDP_empiricalMean_of_forall_integrable_exp hindep hident hexp0
  have hrate_eq : cramerRate (X 0) P = rate := by
    funext x
    rw [cramerRate_def, hrate x]
    have huniv : integrableExpSet (X 0) P = Set.univ :=
      eq_univ_of_forall fun t ↦ hexp0 t
    rw [huniv]
    congr 1; ext w; simp only [Set.mem_image, Set.mem_univ, true_and]
    have hcgf : ∀ y : ℝ, cgf (X 0) P y = Real.log (∫ k : ℕ, Real.exp (y * (k : ℝ)) ∂μ) := by
      intro y
      rw [cgf, mgf]
      dsimp only [X]
      have hint_eq :
          ∫ ω : ℕ → ℕ, Real.exp (y * (ω 0 : ℝ)) ∂P =
            ∫ k : ℕ, Real.exp (y * (k : ℝ)) ∂μ := by
        rw [← (hmp 0).map_eq,
          integral_map (hmp 0).measurable.aemeasurable
            (measurable_of_countable (fun k : ℕ ↦ Real.exp (y * (k : ℝ)))).aestronglyMeasurable]
      rw [hint_eq]
    exact exists_congr fun y ↦ by rw [hcgf y, mul_comm y x]
  have hmap_eq : ∀ n : ℕ,
      P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) =
        (Measure.pi fun _ : Fin (n + 1) ↦ μ).map
          (fun x : Fin (n + 1) → ℕ ↦ (∑ j : Fin (n + 1), (x j : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hpi_ind : iIndepFun (fun (j : Fin (n + 1)) (ω : ℕ → ℕ) ↦ ω j.1) P :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ k ↦ k)
        (fun _ ↦ measurable_of_countable _)).precomp Fin.val_injective
    have hpi_law : P.map (fun (ω : ℕ → ℕ) (j : Fin (n + 1)) ↦ ω j.1) =
        Measure.pi fun _ : Fin (n + 1) ↦ μ :=
      (hpi_ind.hasLaw_pi fun j : Fin (n + 1) ↦ (hmp j.1).hasLaw).map_eq
    let avg : (Fin (n + 1) → ℕ) → ℝ :=
      fun x ↦ (∑ j : Fin (n + 1), (x j : ℝ)) / ((n + 1 : ℕ) : ℝ)
    have havg : Measurable avg := by fun_prop
    have hcomp : (fun ω : ℕ → ℕ ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) =
        avg ∘ fun (ω : ℕ → ℕ) (j : Fin (n + 1)) ↦ ω j.1 := by
      ext ω
      simp only [Function.comp_apply, avg, X]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (ω k : ℝ)) (n + 1), div_eq_inv_mul]
      push_cast; rfl
    rw [hcomp, ← Measure.map_map havg (by fun_prop), hpi_law]
  rw [hrate_eq] at hldp
  simp_rw [hmap_eq] at hldp
  exact hasLDP_nat_of_add_one hldp

/-- Conditional Poisson Cramér LDP on `[0, κ]`: empirical averages of i.i.d.
`alohaCondPoissonLower b p κ` variables satisfy `HasLDP` with good rate function
`alohaCramerRateIBLower b p κ`. -/
theorem hasLDP_alohaCondPoissonLower {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ alohaCondPoissonLower b p κ).map
        (fun x : Fin N → ℕ ↦ (∑ j : Fin N, (x j : ℝ)) / (N : ℝ)))
      (alohaCramerRateIBLower b p κ) := by
  have _ : IsProbabilityMeasure (alohaCondPoissonLower b p κ) :=
    isProbabilityMeasure_alohaCondPoissonLower hb hp κ
  refine hasLDP_empiricalMean_measure_nat (alohaCondPoissonLower b p κ) ?_
    (fun x ↦ alohaCramerRateIBLower_def)
  intro t
  have hpi : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
      (poissonMeasure (Real.toNNReal (b * p))) :=
    (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure
      (Real.toNNReal (b * p)) t).comp_measurable (measurable_of_countable (Nat.cast : ℕ → ℝ))
  have hZ : poissonMeasure (Real.toNNReal (b * p)) (Set.Iic κ) ≠ 0 := fun h0 ↦ by
    have hpos := poissonMeasure_real_Iic_pos (mul_pos hb hp).le κ
    simp [Measure.real, h0] at hpos
  rw [alohaCondPoissonLower_def, ProbabilityTheory.cond]
  exact hpi.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hZ)

/-- Conditional Poisson Cramér LDP on `(κ, ∞)`: empirical averages of i.i.d.
`alohaCondPoissonUpper b p κ` variables satisfy `HasLDP` with good rate function
`alohaCramerRateIBUpper b p κ`. -/
theorem hasLDP_alohaCondPoissonUpper {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ alohaCondPoissonUpper b p κ).map
        (fun x : Fin N → ℕ ↦ (∑ j : Fin N, (x j : ℝ)) / (N : ℝ)))
      (alohaCramerRateIBUpper b p κ) := by
  have _ : IsProbabilityMeasure (alohaCondPoissonUpper b p κ) :=
    isProbabilityMeasure_alohaCondPoissonUpper hb hp κ
  refine hasLDP_empiricalMean_measure_nat (alohaCondPoissonUpper b p κ) ?_
    (fun x ↦ alohaCramerRateIBUpper_def)
  intro t
  have hpi : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
      (poissonMeasure (Real.toNNReal (b * p))) :=
    (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure
      (Real.toNNReal (b * p)) t).comp_measurable (measurable_of_countable (Nat.cast : ℕ → ℝ))
  have hZ : poissonMeasure (Real.toNNReal (b * p)) (Set.Ioi κ) ≠ 0 := fun h0 ↦ by
    have hpos := poissonMeasure_real_Ioi_pos (mul_pos hb hp) κ
    simp [Measure.real, h0] at hpos
  rw [alohaCondPoissonUpper_def, ProbabilityTheory.cond]
  exact hpi.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hZ)

private lemma tvDist_cond_le_of_tvDist {α : Type*} [MeasurableSpace α]
    (μ π : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    {S : Set α} (hS : MeasurableSet S) (hμS : 0 < μ.real S) (hπS : 0 < π.real S) :
    tvDist (μ[|S]) (π[|S]) ≤ 4 * tvDist μ π / π.real S := by
  have hμ_prob : IsProbabilityMeasure (μ[|S]) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
      have : μ.real S = 0 := by simp [Measure.real, h0]
      linarith
  have hπ_prob : IsProbabilityMeasure (π[|S]) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
      have : π.real S = 0 := by simp [Measure.real, h0]
      linarith
  have hbd : ∀ A : Set α, MeasurableSet A →
      (μ[|S]).real A ≤ (π[|S]).real A + 2 * tvDist μ π / π.real S := fun A hA ↦ by
    have hμA : (μ[|S]).real A = μ.real (A ∩ S) / μ.real S := by
      rw [Measure.real, Measure.real, Measure.real, ProbabilityTheory.cond, smul_apply,
        Measure.restrict_apply hA, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        inv_mul_eq_div]
    have hπA : (π[|S]).real A = π.real (A ∩ S) / π.real S := by
      rw [Measure.real, Measure.real, Measure.real, ProbabilityTheory.cond, smul_apply,
        Measure.restrict_apply hA, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        inv_mul_eq_div]
    have h1 : |μ.real (A ∩ S) - π.real (A ∩ S)| ≤ tvDist μ π :=
      MeasureTheory.abs_measureReal_sub_le_tvDist (hA.inter hS)
    have h2 : |π.real S - μ.real S| ≤ tvDist μ π := by
      rw [abs_sub_comm]; exact MeasureTheory.abs_measureReal_sub_le_tvDist hS
    have hfrac_le : μ.real (A ∩ S) / μ.real S ≤ 1 :=
      (div_le_one hμS).mpr (measureReal_mono Set.inter_subset_right)
    have hfrac_nonneg : 0 ≤ μ.real (A ∩ S) / μ.real S :=
      div_nonneg measureReal_nonneg hμS.le
    have hid : μ.real (A ∩ S) / μ.real S - π.real (A ∩ S) / π.real S =
        (μ.real (A ∩ S) - π.real (A ∩ S)) / π.real S +
          (μ.real (A ∩ S) / μ.real S) * ((π.real S - μ.real S) / π.real S) := by
      field_simp; ring
    have hle1 : (μ.real (A ∩ S) - π.real (A ∩ S)) / π.real S ≤ tvDist μ π / π.real S :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans h1) hπS.le
    have hle2 : (μ.real (A ∩ S) / μ.real S) * ((π.real S - μ.real S) / π.real S) ≤
        tvDist μ π / π.real S := by
      calc (μ.real (A ∩ S) / μ.real S) * ((π.real S - μ.real S) / π.real S)
          ≤ (μ.real (A ∩ S) / μ.real S) * (tvDist μ π / π.real S) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right ((le_abs_self _).trans h2) hπS.le) hfrac_nonneg
        _ ≤ 1 * (tvDist μ π / π.real S) :=
              mul_le_mul_of_nonneg_right hfrac_le (div_nonneg tvDist_nonneg hπS.le)
        _ = tvDist μ π / π.real S := one_mul _
    rw [hμA, hπA]
    linarith [show 2 * tvDist μ π / π.real S = tvDist μ π / π.real S + tvDist μ π / π.real S by
      ring]
  have hetd := (etvDist_le_two_mul_iff (by simp : (μ[|S]) univ = (π[|S]) univ)
    (c := ENNReal.ofReal (2 * tvDist μ π / π.real S))).mpr fun A hA ↦ by
    have hA_le := hbd A hA
    have he := ENNReal.ofReal_le_ofReal hA_le
    rw [ENNReal.ofReal_add measureReal_nonneg (div_nonneg (mul_nonneg (by positivity) tvDist_nonneg)
        hπS.le),
      Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ A),
      ENNReal.ofReal_toReal (measure_ne_top _ A)] at he
    exact he
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetd
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by positivity) tvDist_nonneg) hπS.le)] at hto
  change tvDist (μ[|S]) (π[|S]) ≤ _ at hto
  linarith [show 4 * tvDist μ π / π.real S = 2 * (2 * tvDist μ π / π.real S) by ring]

private lemma tendsto_tvDist_cond_of_tendsto_tvDist {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) [∀ N, IsProbabilityMeasure (μ N)] (π : Measure α) [IsProbabilityMeasure π]
    (htv : Tendsto (fun N : ℕ ↦ tvDist (μ N) π) atTop (𝓝 0))
    {S : Set α} (hS : MeasurableSet S) (hπS : 0 < π.real S) :
    Tendsto (fun N : ℕ ↦ tvDist ((μ N)[|S]) (π[|S])) atTop (𝓝 0) := by
  have hev_pos : ∀ᶠ N : ℕ in atTop, 0 < (μ N).real S := by
    filter_upwards [(tendsto_order.mp htv).2 (π.real S) hπS] with N hN
    have hdiff := MeasureTheory.abs_measureReal_sub_le_tvDist (μ := μ N) (ν := π) hS
    rw [abs_le] at hdiff
    linarith
  have hev_le : ∀ᶠ N : ℕ in atTop, tvDist ((μ N)[|S]) (π[|S]) ≤ 4 * tvDist (μ N) π / π.real S :=
    hev_pos.mono fun N hN ↦ tvDist_cond_le_of_tvDist (μ N) π hS hN hπS
  have hlim : Tendsto (fun N : ℕ ↦ 4 * tvDist (μ N) π / π.real S) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul htv).div_const (π.real S)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ tvDist_nonneg) hev_le

/-- Conditional Binomial-to-Poisson total variation convergence on `[0, κ]`:
`tvDist (Bin(⌊b N⌋₊, p / N)[|[0, κ]]) (Poi(b p)[|[0, κ]]) → 0` as `N → ∞`. -/
theorem tendsto_tvDist_cond_binomial_lower {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    Tendsto (fun N : ℕ ↦
      tvDist ((binomial (alohaParticipants b N) (alohaLocalSlotProb p N))[|Set.Iic κ])
        (alohaCondPoissonLower b p κ)) atTop (𝓝 0) := by
  rw [alohaCondPoissonLower_def]
  exact tendsto_tvDist_cond_of_tendsto_tvDist
    (fun N ↦ binomial (alohaParticipants b N) (alohaLocalSlotProb p N))
    (poissonMeasure (Real.toNNReal (b * p)))
    (tendsto_tvDist_binomial_alohaLocalSlotProb_poissonMeasure hb hp)
    measurableSet_Iic (poissonMeasure_real_Iic_pos (mul_nonneg hb hp) κ)

/-- Conditional Binomial-to-Poisson total variation convergence on `(κ, ∞)`:
`tvDist (Bin(⌊b N⌋₊, p / N)[|(κ, ∞)]) (Poi(b p)[|(κ, ∞)]) → 0` as `N → ∞`. -/
theorem tendsto_tvDist_cond_binomial_upper {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    Tendsto (fun N : ℕ ↦
      tvDist ((binomial (alohaParticipants b N) (alohaLocalSlotProb p N))[|Set.Ioi κ])
        (alohaCondPoissonUpper b p κ)) atTop (𝓝 0) := by
  rw [alohaCondPoissonUpper_def]
  exact tendsto_tvDist_cond_of_tendsto_tvDist
    (fun N ↦ binomial (alohaParticipants b N) (alohaLocalSlotProb p N))
    (poissonMeasure (Real.toNNReal (b * p)))
    (tendsto_tvDist_binomial_alohaLocalSlotProb_poissonMeasure hb.le hp.le)
    measurableSet_Ioi (poissonMeasure_real_Ioi_pos (mul_pos hb hp) κ)

end AlternateIngredients

end Papers.arxiv_2301_08180
