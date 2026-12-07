module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Bennedsen, Eric Hillebrand, Siem Jan
   Koopman, "A Regression-Based Approach to the CO2 Airborne Fraction: Enhancing Statistical
   Precision and Tackling Zero Emissions", arXiv:2311.01053 (v4),
   https://arxiv.org/abs/2311.01053v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.SkorokhodSpace.Convergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_01053.LaggedWalkLimit
public import Papers.arxiv_2311_01053.TrendFunctionalLimit

import PaperLib.Probability.FunctionalLimit.ConvergenceModes
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Asymptotic Normality and Studentization for Regression-Based Airborne Fraction

This module builds on `Papers.arxiv_2311_01053.LaggedWalkLimit` and
`Papers.arxiv_2311_01053.TrendFunctionalLimit` to formalize under standard Lean axioms the
super-efficient $T^{3/2}$ central limit theorem for the regression-based airborne fraction
estimator $\hat{\alpha}_2$ (Proposition S1, ), the consistency of the
least-squares variance estimator $T^3 \widehat{\mathrm{Var}}(\hat{\alpha}_2)$, and its standard
normal Studentization (Remark S1). For the explicit bivariate Donsker realization witness
(Remark S2), see `Papers.arxiv_2311_01053.DonskerWitness`.

## Main declarations

- **Proposition S1**: `tendstoInDistribution_regressionEstimator_sub`.
- **Remark S1 (least-squares variance consistency and Studentization)**:
  `tendstoInMeasure_mul_pow_regressionVarianceEstimate`,
  `tendstoInDistribution_studentized_regressionEstimator`, and
  `tendstoInDistribution_studentized_regressionEstimator_of_iIndepFun`.

## Source correspondence

All references point to `AF_analysis_NCC_v50_joint_R2_arxiv.tex`
(`arXiv:2311.01053v4`, strictly before `\end{document}`):
- Section S1, Proposition S1  (lines 650–660):
  `tendstoInDistribution_regressionEstimator_sub`.
- Section S1, Remark S1 (lines 662–668):
  `tendstoInMeasure_mul_pow_regressionVarianceEstimate`,
  `tendstoInDistribution_studentized_regressionEstimator`, and
  `tendstoInDistribution_studentized_regressionEstimator_of_iIndepFun`.

## Formalization Notes

See `README.md#formalization-notes` for line 641 (logged in `Model.lean`).
-/

public section

namespace Papers.arxiv_2311_01053

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology unitInterval

/-! ### Regression Estimator CLT (Proposition S1) and Studentization (Remark S1) -/

section RegressionEstimatorCLT

private lemma aemeasurable_coord_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u ξ : ℕ → Ω → ℝ}
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (i : Fin 2) {t : ℕ} (ht : 1 ≤ t) :
    AEMeasurable (fun ω ↦ (![u t ω, ξ t ω] : Fin 2 → ℝ) i) P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simpa only [add_comm 1 k] using (hν_erg.aemeasurable k).eval i

private lemma aemeasurable_driftEmissionLevel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u ξ : ℕ → Ω → ℝ}
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (z₀ b : ℝ) (t : ℕ) :
    AEMeasurable (fun ω ↦ driftEmissionLevel z₀ b ξ t ω) P := by
  have hsum : AEMeasurable (fun ω ↦ randomWalkLevel ξ t ω) P := by
    simp_rw [randomWalkLevel_def]
    exact Finset.aemeasurable_fun_sum (Finset.Icc 1 t) fun τ hτ ↦ by
      simpa using aemeasurable_coord_of_pos hν_erg 1 (Finset.mem_Icc.mp hτ).1
  simpa only [driftEmissionLevel_def] using hsum.const_add (z₀ + b * (t : ℝ))

private lemma aemeasurable_regressionEstimator_drift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u ξ : ℕ → Ω → ℝ}
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (α z₀ b : ℝ) (T : ℕ) :
    AEMeasurable (fun ω ↦ regressionEstimator
      (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
      (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T) P := by
  simp_rw [regressionEstimator_def]
  have hz : ∀ t ∈ Finset.Icc 1 T, AEMeasurable (fun ω ↦ driftEmissionLevel z₀ b ξ t ω) P :=
    fun t _ ↦ aemeasurable_driftEmissionLevel hν_erg z₀ b t
  have hy : ∀ t ∈ Finset.Icc 1 T,
      AEMeasurable (fun ω ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω) P := fun t ht ↦
    ((hz t ht).const_mul α).add
      (by simpa using aemeasurable_coord_of_pos hν_erg 0 (Finset.mem_Icc.mp ht).1)
  have hden : AEMeasurable
      (fun ω ↦ (∑ t ∈ Finset.Icc 1 T, (driftEmissionLevel z₀ b ξ t ω) ^ 2)⁻¹) P :=
    (Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t ht ↦ (hz t ht).pow_const 2).inv
  have hnum : AEMeasurable
      (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
        driftEmissionLevel z₀ b ξ t ω * (α * driftEmissionLevel z₀ b ξ t ω + u t ω)) P :=
    Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t ht ↦ (hz t ht).mul (hy t ht)
  exact hden.mul hnum

private lemma tendsto_measureReal_add_three_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ X₃ : ℕ → Ω → ℝ}
    (h1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |X₁ n ω|}) atTop (𝓝 0))
    (h2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |X₂ n ω|}) atTop (𝓝 0))
    (h3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |X₃ n ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |X₁ n ω + X₂ n ω + X₃ n ω|}) atTop (𝓝 0) := by
  intro ε hε
  have hsub : ∀ n : ℕ, {ω | ε ≤ |X₁ n ω + X₂ n ω + X₃ n ω|} ⊆
      {ω | ε / 3 ≤ |X₁ n ω|} ∪ {ω | ε / 3 ≤ |X₂ n ω|} ∪ {ω | ε / 3 ≤ |X₃ n ω|} := by
    intro n ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have htri : |X₁ n ω + X₂ n ω + X₃ n ω| ≤ |X₁ n ω| + |X₂ n ω| + |X₃ n ω| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [show ε ≤ |X₁ n ω + X₂ n ω + X₃ n ω| from hω]
  have hlim_sum : Tendsto (fun n ↦ P.real {ω | ε / 3 ≤ |X₁ n ω|} +
      P.real {ω | ε / 3 ≤ |X₂ n ω|} + P.real {ω | ε / 3 ≤ |X₃ n ω|}) atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((h1 (ε / 3) (by positivity)).add (h2 (ε / 3) (by positivity))).add
        (h3 (ε / 3) (by positivity))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim_sum
  exact (measureReal_mono (hsub n)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

private lemma tendsto_measureReal_mul_zero_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : ℕ → Ω → ℝ} {c : ℝ}
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |A n ω|}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |B n ω - c|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |A n ω * B n ω|}) atTop (𝓝 0) := by
  intro ε hε
  let M : ℝ := |c| + 1
  have hM : 0 < M := by positivity
  have hsub : ∀ n : ℕ, {ω | ε ≤ |A n ω * B n ω|} ⊆
      {ω | ε / M ≤ |A n ω|} ∪ {ω | 1 ≤ |B n ω - c|} := by
    intro n ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have hB_lt : |B n ω| < M := by
      have htri := abs_sub_le (B n ω) c 0
      simp only [sub_zero] at htri
      linarith
    have hmul_lt : |A n ω * B n ω| < ε := by
      rw [abs_mul]
      calc |A n ω| * |B n ω|
          ≤ (ε / M) * |B n ω| := mul_le_mul_of_nonneg_right hnot.1.le (abs_nonneg _)
        _ < (ε / M) * M := by
            rcases eq_or_lt_of_le (abs_nonneg (B n ω)) with h0 | hpos
            · rw [← h0, mul_zero]; positivity
            · gcongr
        _ = ε := div_mul_cancel₀ ε hM.ne'
    exact not_lt_of_ge hω hmul_lt
  have hlim_sum : Tendsto (fun n ↦ P.real {ω | ε / M ≤ |A n ω|} +
      P.real {ω | 1 ≤ |B n ω - c|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hA (ε / M) (by positivity)).add (hB 1 one_pos)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim_sum
  exact (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)

private lemma tendsto_measureReal_inv_sub_of_nonzero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hD : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |D n ω - c|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |(D n ω)⁻¹ - c⁻¹|}) atTop (𝓝 0) := by
  intro ε hε
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hsub : ∀ n : ℕ, {ω | ε ≤ |(D n ω)⁻¹ - c⁻¹|} ⊆
      {ω | |c| / 2 ≤ |D n ω - c|} ∪ {ω | c ^ 2 / 2 * ε ≤ |D n ω - c|} := by
    intro n ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have hD_low : |c| / 2 < |D n ω| := by
      have htri := abs_sub_abs_le_abs_sub c (D n ω)
      rw [abs_sub_comm] at htri
      linarith
    have hD_ne : D n ω ≠ 0 := abs_pos.mp (by linarith)
    have hinv_eq : (D n ω)⁻¹ - c⁻¹ = (c - D n ω) / (D n ω * c) := by
      field_simp [hD_ne, hc]
    have hinv_le : |(D n ω)⁻¹ - c⁻¹| < ε := by
      rw [hinv_eq, abs_div, abs_mul, abs_sub_comm c (D n ω)]
      have hden_pos : c ^ 2 / 2 < |D n ω| * |c| := by
        rw [← sq_abs c]
        nlinarith
      calc |D n ω - c| / (|D n ω| * |c|)
          < (c ^ 2 / 2 * ε) / (c ^ 2 / 2) := by
            gcongr
            · exact hnot.2
        _ = ε := by
            have h2 : c ^ 2 / 2 ≠ 0 := by positivity
            field_simp [h2]
    exact not_lt_of_ge hω hinv_le
  have hlim_sum : Tendsto (fun n ↦ P.real {ω | |c| / 2 ≤ |D n ω - c|} +
      P.real {ω | c ^ 2 / 2 * ε ≤ |D n ω - c|}) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (hD (|c| / 2) (by positivity)).add (hD (c ^ 2 / 2 * ε) (by positivity))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim_sum
  exact (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)

private lemma tendsto_measureReal_mul_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : ℕ → Ω → ℝ} {a c : ℝ}
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |A n ω - a|}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |B n ω - c|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |A n ω * B n ω - a * c|}) atTop (𝓝 0) := by
  intro ε hε
  have h1 := tendsto_measureReal_mul_zero_of_tendsto_zero (A := fun n ω ↦ A n ω - a) (B := B) hA hB
  have h2 : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ |a * (B n ω - c)|}) atTop (𝓝 0) := by
    intro δ hδ
    by_cases ha0 : a = 0
    · simp only [ha0, zero_mul, abs_zero]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hemp : {ω : Ω | δ ≤ (0 : ℝ)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ (h : δ ≤ (0 : ℝ)) ↦ by linarith
      rw [hemp, measureReal_empty]
    · refine (hB (δ / |a|) (div_pos hδ (abs_pos.mpr ha0))).congr fun n ↦ ?_
      congr 1; ext ω; simp only [mem_ofPred_eq, abs_mul]
      rw [div_le_iff₀' (abs_pos.mpr ha0)]
  have hsub : ∀ n : ℕ, {ω | ε ≤ |A n ω * B n ω - a * c|} ⊆
      {ω | ε / 2 ≤ |(A n ω - a) * B n ω|} ∪ {ω | ε / 2 ≤ |a * (B n ω - c)|} := by
    intro n ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have hid : A n ω * B n ω - a * c = (A n ω - a) * B n ω + a * (B n ω - c) := by ring
    have htri := (hid ▸ abs_add_le ((A n ω - a) * B n ω) (a * (B n ω - c)))
    linarith [show ε ≤ |A n ω * B n ω - a * c| from hω]
  have hlim_sum : Tendsto (fun n ↦ P.real {ω | ε / 2 ≤ |(A n ω - a) * B n ω|} +
      P.real {ω | ε / 2 ≤ |a * (B n ω - c)|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (h1 (ε / 2) (half_pos hε)).add (h2 (ε / 2) (half_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim_sum
  exact (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)

private lemma regressionEstimator_drift_sub_eq {Ω : Type*} {u ξ : ℕ → Ω → ℝ}
    {α z₀ b : ℝ} {T : ℕ} (hT : 1 ≤ T) (ω : Ω)
    (hD0 : ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (driftEmissionLevel z₀ b ξ t ω) ^ 2 ≠ 0) :
    (T : ℝ) ^ ((3 : ℝ) / 2) *
      (regressionEstimator (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
        (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T - α) =
      (b * trendFunctionalSeq T (cadlagPartialSum u T ω) +
        ((T : ℝ) ^ (-(1 / 2 : ℝ)) * z₀ * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, u t ω) +
          ((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
            ∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω +
          (T : ℝ) ^ (-(1 / 2 : ℝ)) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ξ t ω * u t ω))) /
        (((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (driftEmissionLevel z₀ b ξ t ω) ^ 2) := by
  let z : ℕ → Ω → ℝ := driftEmissionLevel z₀ b ξ
  let y : ℕ → Ω → ℝ := fun t ω' ↦ α * z t ω' + u t ω'
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_z2_ne : ∑ t ∈ Finset.Icc 1 T, (z t ω) ^ 2 ≠ 0 := by
    intro h0; apply hD0; simp only [z, h0, mul_zero]
  have hsub := regressionEstimator_sub_eq
    (G := fun t ↦ y t ω) (E := fun t ↦ z t ω) hsum_z2_ne α
  have hres : ∑ t ∈ Finset.Icc 1 T,
      z t ω * regressionResidual (fun t ↦ y t ω) (fun t ↦ z t ω) α t =
      ∑ t ∈ Finset.Icc 1 T, z t ω * u t ω :=
    Finset.sum_congr rfl fun t _ ↦ by simp [y, regressionResidual_def]
  have hnum_split : ((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ∑ t ∈ Finset.Icc 1 T, z t ω * u t ω =
      b * trendFunctionalSeq T (cadlagPartialSum u T ω) +
        ((T : ℝ) ^ (-(1 / 2 : ℝ)) * z₀ * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, u t ω) +
          ((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
            ∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω +
          (T : ℝ) ^ (-(1 / 2 : ℝ)) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ξ t ω * u t ω)) := by
    have hz_sum : ∑ t ∈ Finset.Icc 1 T, z t ω * u t ω =
        b * (∑ t ∈ Finset.Icc 1 T, (t : ℝ) * u t ω) +
        z₀ * (∑ t ∈ Finset.Icc 1 T, u t ω) +
        ∑ t ∈ Finset.Icc 1 T, randomWalkLevel ξ t ω * u t ω := by
      simp only [z, driftEmissionLevel_def, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]; ring
    have hx_sum : ∑ t ∈ Finset.Icc 1 T, randomWalkLevel ξ t ω * u t ω =
        (∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω) +
        ∑ t ∈ Finset.Icc 1 T, ξ t ω * u t ω := by
      rw [sum_Icc_one_eq_sum_range (fun t ↦ randomWalkLevel ξ t ω * u t ω) T,
        sum_Icc_one_eq_sum_range (fun t ↦ ξ t ω * u t ω) T, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [randomWalkLevel_succ]; ring
    rw [hz_sum, hx_sum, mul_add, mul_add, ← mul_assoc, mul_comm _ b, mul_assoc,
      trendFunctionalSeq_cadlagPartialSum u hT ω]
    have hT_inv := inv_rpow_three_halves_eq hT
    have h0_eq : ((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * (z₀ * ∑ t ∈ Finset.Icc 1 T, u t ω) =
        (T : ℝ) ^ (-(1 / 2 : ℝ)) * z₀ * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, u t ω) := by
      rw [hT_inv]; ring
    have h3_eq : ((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ∑ t ∈ Finset.Icc 1 T, ξ t ω * u t ω =
        (T : ℝ) ^ (-(1 / 2 : ℝ)) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ξ t ω * u t ω) := by
      rw [hT_inv]; ring
    rw [mul_add, h3_eq, h0_eq]; ring
  rw [hres] at hsub
  change (T : ℝ) ^ ((3 : ℝ) / 2) * (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T - α) = _
  rw [hsub, ← hnum_split]
  have hrpow_ne : (T : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  have hT3_ne : (T : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hT0
  change _ = _ / (((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (z t ω) ^ 2)
  field_simp [hsum_z2_ne, hrpow_ne, hT3_ne]
  rw [rpow_three_halves_sq, mul_comm]

/-- **Proposition S1 (, asymptotic normality of $\hat{\alpha}_2$)**: under the
cointegrated system $y_t = \alpha z_t + u_t$, $z_t = z_0 + b t + x_t$ with $b \neq 0$, if
$\nu_t = (u_t, \xi_t)'$ ($t \ge 1$) is stationary, ergodic, square-integrable, and zero-mean, and
$B_n(r) = n^{-1/2} \sum_{i=1}^{\lfloor n r \rfloor} \nu_i \stackrel{d}{\to} B$ where $B$ is a
centered bivariate Brownian motion on $\mathcal{D}[0, 1]^2$ with $\mathrm{Var}(B_1)$ positive
definite, then $T^{3/2}(\hat{\alpha}_2 - \alpha) \stackrel{d}{\to}
\mathcal{N}(0, \sigma_2^2)$ with $\sigma_2^2 = 3 \mathrm{Var}(B_1)_{0, 0} / b^2 > 0$. -/
theorem tendstoInDistribution_regressionEstimator_sub
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {u ξ : ℕ → Ω → ℝ} {α z₀ b : ℝ} {B : Ω' → SkorokhodD01 × SkorokhodD01}
    (hb : b ≠ 0)
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (hu_L2 : MemLp (u 1) 2 P) (hξ_L2 : MemLp (ξ 1) 2 P)
    (hν_mean : vecMean P (fun ω ↦ ![u 1 ω, ξ 1 ω]) = 0)
    (hB_conv : TendstoInDistribution
      (fun n ω ↦ (cadlagPartialSum u n ω, cadlagPartialSum ξ n ω)) atTop B (fun _ ↦ P) P')
    (hB : IsBivariateBrownianD01 B P')
    (hV_pd : (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])).PosDef) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ (T : ℝ) ^ ((3 : ℝ) / 2) *
        (regressionEstimator (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
          (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T - α))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk
        (regressionAsymptoticVar b (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])))
        (regressionAsymptoticVar_pos hb hV_pd).le)) := by
  obtain ⟨hB_meas, _, _, _, hB_cont⟩ := (isBivariateBrownianD01_def B P').mp hB
  let V := vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])
  let z : ℕ → Ω → ℝ := driftEmissionLevel z₀ b ξ
  let y : ℕ → Ω → ℝ := fun t ω ↦ α * z t ω + u t ω
  let W : ℕ → Ω → ℝ := fun T ω ↦
    (T : ℝ) ^ ((3 : ℝ) / 2) * (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T - α)
  let D : ℕ → Ω → ℝ := fun T ω ↦ ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (z t ω) ^ 2
  let N₁ : ℕ → Ω → ℝ := fun T ω ↦ b * trendFunctionalSeq T (cadlagPartialSum u T ω)
  let N₀ : ℕ → Ω → ℝ := fun T ω ↦
    (T : ℝ) ^ (-(1 / 2 : ℝ)) * z₀ * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, u t ω)
  let N₂ : ℕ → Ω → ℝ := fun T ω ↦
    ((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω
  let N₃ : ℕ → Ω → ℝ := fun T ω ↦
    (T : ℝ) ^ (-(1 / 2 : ℝ)) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ξ t ω * u t ω)
  let N : ℕ → Ω → ℝ := fun T ω ↦ N₁ T ω + (N₀ T ω + N₂ T ω + N₃ T ω)
  have hu_int : Integrable (u 1) P := hu_L2.integrable one_le_two
  have hξ_int : Integrable (ξ 1) P := hξ_L2.integrable one_le_two
  have hu_mean : ∫ ω, u 1 ω ∂P = 0 := by simpa [vecMean_apply] using congr_fun hν_mean 0
  have hW_meas : ∀ T, AEMeasurable (W T) P := fun T ↦
    ((aemeasurable_regressionEstimator_drift hν_erg α z₀ b T).sub_const α).const_mul _
  have hD_meas : ∀ T, AEMeasurable (D T) P := fun T ↦
    (Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t _ ↦
      (aemeasurable_driftEmissionLevel hν_erg z₀ b t).pow_const 2).const_mul _
  have hN₁_meas : ∀ T, AEMeasurable (N₁ T) P := fun T ↦
    ((measurable_trendFunctionalSeq T).comp measurable_fst |>.comp_aemeasurable
      (hB_conv.forall_aemeasurable T)).const_mul b
  have hN₀_meas : ∀ T, AEMeasurable (N₀ T) P := fun T ↦
    ((Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t ht ↦ by
      simpa using aemeasurable_coord_of_pos hν_erg 0 (Finset.mem_Icc.mp ht).1).const_mul _
      |>.const_mul _)
  have hN₂_meas : ∀ T, AEMeasurable (N₂ T) P := fun T ↦
    (Finset.aemeasurable_fun_sum (Finset.range T) fun s _ ↦ by
      have hxs : AEMeasurable (fun ω ↦ randomWalkLevel ξ s ω) P := by
        simp_rw [randomWalkLevel_def]
        exact Finset.aemeasurable_fun_sum (Finset.Icc 1 s) fun τ hτ ↦ by
          simpa using aemeasurable_coord_of_pos hν_erg 1 (Finset.mem_Icc.mp hτ).1
      exact hxs.mul
        (by simpa using aemeasurable_coord_of_pos hν_erg 0 (Nat.succ_pos s))).const_mul _
  have hN₃_meas : ∀ T, AEMeasurable (N₃ T) P := fun T ↦
    (Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t ht ↦
      (by simpa using aemeasurable_coord_of_pos hν_erg 1 (Finset.mem_Icc.mp ht).1 :
        AEMeasurable (ξ t) P).mul
      (by simpa using aemeasurable_coord_of_pos hν_erg 0 (Finset.mem_Icc.mp ht).1 :
        AEMeasurable (u t) P)).const_mul _ |>.const_mul _
  have hN_meas : ∀ T, AEMeasurable (N T) P := fun T ↦
    (hN₁_meas T).add (((hN₀_meas T).add (hN₂_meas T)).add (hN₃_meas T))
  have hN₁_conv : TendstoInDistribution N₁ atTop (fun ω' ↦ b * trendFunctional (B ω').1)
      (fun _ ↦ P) P' := by
    let C : Set (SkorokhodD01 × SkorokhodD01) := {p | Continuous p.1}
    have hC_meas : MeasurableSet C :=
      (isClosed_continuous_skorokhodD01.preimage continuous_fst).measurableSet
    exact hB_conv.comp_seq_eval
      (fun n ↦ (measurable_trendFunctionalSeq n |>.comp measurable_fst).const_mul b)
      ((measurable_trendFunctional.comp measurable_fst).const_mul b)
      hC_meas (hB_cont.mono fun _ h ↦ h.1)
      fun p hp w hw ↦ (tendsto_trendFunctionalSeq_diag_of_continuous hp
        ((continuous_fst.tendsto p).comp hw)).const_mul b
  have hN₀_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun T ↦ P.real {ω | ε ≤ |N₀ T ω|}) atTop (𝓝 0) := by
    have hces := hν_erg.ae_tendsto_cesaro_integral (f := fun p : Fin 2 → ℝ ↦ p 0)
      (measurable_pi_apply 0) (by simpa using hu_int)
    have hae : ∀ᵐ ω ∂P, Tendsto (fun T ↦ N₀ T ω) atTop (𝓝 0) := by
      filter_upwards [hces] with ω hω
      have hlim : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, u t ω) atTop (𝓝 0) := by
        simpa [sum_Icc_one_eq_sum_range, hu_mean] using hω
      simpa [N₀] using (tendsto_rpow_neg_half_atTop.mul_const z₀).mul hlim
    simpa only [sub_zero] using tendsto_measureReal_abs_sub_of_ae hN₀_meas hae
  have hN₂_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun T ↦ P.real {ω | ε ≤ |N₂ T ω|}) atTop (𝓝 0) :=
    tendsto_measureReal_lagged_walk_mul hν_erg hu_int hB_conv hB_cont
  have hN₃_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun T ↦ P.real {ω | ε ≤ |N₃ T ω|}) atTop (𝓝 0) := by
    have hξu_int : Integrable (fun ω ↦ ξ 1 ω * u 1 ω) P := hξ_L2.integrable_mul hu_L2
    have hces := hν_erg.ae_tendsto_cesaro_integral (f := fun p : Fin 2 → ℝ ↦ p 1 * p 0)
      ((measurable_pi_apply 1).mul (measurable_pi_apply 0)) (by simpa using hξu_int)
    have hae : ∀ᵐ ω ∂P, Tendsto (fun T ↦ N₃ T ω) atTop (𝓝 0) := by
      filter_upwards [hces] with ω hω
      have hlim : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ξ t ω * u t ω) atTop
          (𝓝 (∫ ω', ξ 1 ω' * u 1 ω' ∂P)) := by
        simpa [sum_Icc_one_eq_sum_range] using hω
      simpa [N₃] using tendsto_rpow_neg_half_atTop.mul hlim
    simpa only [sub_zero] using tendsto_measureReal_abs_sub_of_ae hN₃_meas hae
  have hN_tail := tendsto_measureReal_add_three_zero hN₀_prob hN₂_prob hN₃_prob
  have hN_conv : TendstoInDistribution N atTop (fun ω' ↦ b * trendFunctional (B ω').1)
      (fun _ ↦ P) P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hN₁_conv hN_meas fun ε hε ↦ ?_
    refine (hN_tail ε hε).congr fun T ↦ ?_
    congr 1; ext ω; simp only [mem_ofPred_eq, Real.dist_eq, N, add_sub_cancel_left]
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |D T ω - b ^ 2 / 3|}) atTop (𝓝 0) :=
    tendsto_measureReal_abs_sub_of_ae hD_meas
      (ae_tendsto_denominator_driftEmissionLevel hν_erg hξ_int hν_mean)
  have hb2_ne : b ^ 2 / 3 ≠ 0 := div_ne_zero (pow_ne_zero 2 hb) (by norm_num)
  have hQ_conv : TendstoInDistribution (fun T ω ↦ N T ω / D T ω) atTop
      (fun ω' ↦ b * trendFunctional (B ω').1 / (b ^ 2 / 3)) (fun _ ↦ P) P' :=
    hN_conv.div_of_tendsto_measure_abs_sub_ge hb2_ne hD_meas hD_prob
  have hW_Q_conv : TendstoInDistribution W atTop
      (fun ω' ↦ b * trendFunctional (B ω').1 / (b ^ 2 / 3)) (fun _ ↦ P) P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ_conv hW_meas fun ε _ ↦ ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hD_prob (b ^ 2 / 6) (by positivity))
    filter_upwards [eventually_ge_atTop 1] with T hT
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq] at hω ⊢
    by_cases hD0 : D T ω = 0
    · rw [hD0, zero_sub, abs_neg, abs_of_pos (div_pos (sq_pos_of_ne_zero hb) (by norm_num))]
      linarith [sq_pos_of_ne_zero hb]
    · have hW_eq : W T ω = N T ω / D T ω := regressionEstimator_drift_sub_eq hT ω hD0
      rw [hW_eq, dist_self] at hω
      exact absurd hω (not_le_of_gt ‹0 < ε›)
  let σSq : ℝ≥0 := NNReal.mk (regressionAsymptoticVar b V)
    (regressionAsymptoticVar_pos hb hV_pd).le
  have hlaw_Q : HasLaw (fun ω' ↦ b * trendFunctional (B ω').1 / (b ^ 2 / 3))
      (gaussianReal 0 σSq) P' := by
    have hdiv := gaussianReal_div_const (hasLaw_mul_trendFunctional_brownian hB b) (b ^ 2 / 3)
    have hv_eq : (NNReal.mk (b ^ 2 * V 0 0 / 3)
          (div_nonneg (mul_nonneg (sq_nonneg b) (vecCov_diag_nonneg P' _ 0)) (by norm_num)) /
        NNReal.mk ((b ^ 2 / 3) ^ 2) (sq_nonneg _) : ℝ≥0) = σSq := by
      ext
      simp only [NNReal.coe_div, NNReal.coe_mk, σSq, regressionAsymptoticVar_def, V]
      field_simp [hb]
    rwa [zero_div, hv_eq] at hdiv
  refine ⟨hW_meas, aemeasurable_id, ?_⟩
  have hlim_meas : AEMeasurable (fun ω' ↦ b * trendFunctional (B ω').1 / (b ^ 2 / 3)) P' :=
    (((measurable_trendFunctional.comp measurable_fst).comp_aemeasurable
      hB_meas).const_mul b).div_const _
  have hpm : (⟨P'.map (fun ω' ↦ b * trendFunctional (B ω').1 / (b ^ 2 / 3)),
        (Measure.isProbabilityMeasure_map_iff hlim_meas).mpr inferInstance⟩ :
        ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 σSq).map (id : ℝ → ℝ),
        (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by
      change P'.map (fun ω' ↦ b * trendFunctional (B ω').1 / (b ^ 2 / 3)) =
        (gaussianReal 0 σSq).map id
      rw [Measure.map_id, hlaw_Q.map_eq])
  exact hpm ▸ hW_Q_conv.tendsto

/-- **Remark S1 (variance-estimator consistency)**: under the hypotheses of Proposition S1
(`tendstoInDistribution_regressionEstimator_sub`), the scaled least-squares variance estimator
converges in probability:
$T^3 \widehat{\mathrm{Var}}(\hat{\alpha}_2) \stackrel{p}{\to} 3 \mathrm{Var}(u_1) / b^2$. -/
theorem tendstoInMeasure_mul_pow_regressionVarianceEstimate
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {u ξ : ℕ → Ω → ℝ} {α z₀ b : ℝ} {B : Ω' → SkorokhodD01 × SkorokhodD01}
    (hb : b ≠ 0)
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (hu_L2 : MemLp (u 1) 2 P) (hξ_L2 : MemLp (ξ 1) 2 P)
    (hν_mean : vecMean P (fun ω ↦ ![u 1 ω, ξ 1 ω]) = 0)
    (hB_conv : TendstoInDistribution
      (fun n ω ↦ (cadlagPartialSum u n ω, cadlagPartialSum ξ n ω)) atTop B (fun _ ↦ P) P')
    (hB : IsBivariateBrownianD01 B P')
    (hV_pd : (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])).PosDef) :
    TendstoInMeasure P
      (fun (T : ℕ) ω ↦ (T : ℝ) ^ 3 *
        regressionVarianceEstimate (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
          (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T)
      atTop (fun _ ↦ 3 * Var[u 1; P] / b ^ 2) := by
  let z : ℕ → Ω → ℝ := driftEmissionLevel z₀ b ξ
  let y : ℕ → Ω → ℝ := fun t ω ↦ α * z t ω + u t ω
  let W : ℕ → Ω → ℝ := fun T ω ↦
    (T : ℝ) ^ ((3 : ℝ) / 2) * (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T - α)
  let D : ℕ → Ω → ℝ := fun T ω ↦ ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (z t ω) ^ 2
  let S : ℕ → Ω → ℝ := fun T ω ↦
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      (y t ω - regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T * z t ω) ^ 2
  let V_u : ℝ := Var[u 1; P]
  have hu_mean : ∫ ω, u 1 ω ∂P = 0 := by simpa [vecMean_apply] using congr_fun hν_mean 0
  have hVu_eq : V_u = ∫ ω, (u 1 ω) ^ 2 ∂P := by
    have hv := variance_eq_sub hu_L2
    simp only [V_u, hv, hu_mean, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
    rfl
  have hW_conv := tendstoInDistribution_regressionEstimator_sub (α := α) (z₀ := z₀) hb hν_erg
    hu_L2 hξ_L2 hν_mean hB_conv hB hV_pd
  have hD_meas : ∀ T, AEMeasurable (D T) P := fun T ↦
    (Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t _ ↦
      (aemeasurable_driftEmissionLevel hν_erg z₀ b t).pow_const 2).const_mul _
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |D T ω - b ^ 2 / 3|}) atTop (𝓝 0) :=
    tendsto_measureReal_abs_sub_of_ae hD_meas
      (ae_tendsto_denominator_driftEmissionLevel hν_erg (hξ_L2.integrable one_le_two) hν_mean)
  have hb2_ne : b ^ 2 / 3 ≠ 0 := div_ne_zero (pow_ne_zero 2 hb) (by norm_num)
  have hDinv_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |(D T ω)⁻¹ - (b ^ 2 / 3)⁻¹|}) atTop (𝓝 0) :=
    tendsto_measureReal_inv_sub_of_nonzero hb2_ne hD_prob
  have hW_half_prob := tendsto_measureReal_mul_zero_of_tendsto_zero
    (fun ε hε ↦ by
      have hmul := tendsto_measureReal_mul_zero_of_tendstoInDistribution hW_conv
        tendsto_rpow_neg_half_atTop (√ε) (Real.sqrt_pos.mpr hε)
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      congr 1; ext ω; simp only [mem_ofPred_eq]
      have hsq : |(T : ℝ)⁻¹ * (W T ω) ^ 2| = ((T : ℝ) ^ (-(1 / 2 : ℝ)) * W T ω) ^ 2 := by
        have hT0 : (T : ℝ) > 0 := Nat.cast_pos.mpr hT
        have hpow : ((T : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = (T : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
          norm_num; exact Real.rpow_neg_one _
        calc |(T : ℝ)⁻¹ * (W T ω) ^ 2|
            = (T : ℝ)⁻¹ * (W T ω) ^ 2 :=
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hT0.le) (sq_nonneg _))
          _ = ((T : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (W T ω) ^ 2 := by rw [hpow]
          _ = ((T : ℝ) ^ (-(1 / 2 : ℝ)) * W T ω) ^ 2 := by ring
      rw [hsq, ← Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_sq_eq_abs])
    hD_prob
  have hu2_int : Integrable (fun ω ↦ (u 1 ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hu_L2.aestronglyMeasurable).mp hu_L2
  have hu2_ae : ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2)
      atTop (𝓝 V_u) := by
    have hces := hν_erg.ae_tendsto_cesaro_integral (f := fun p : Fin 2 → ℝ ↦ (p 0) ^ 2)
      ((measurable_pi_apply 0).pow_const 2) (by simpa using hu2_int)
    simpa [sum_Icc_one_eq_sum_range, hVu_eq] using hces
  have hu2_meas : ∀ T : ℕ, AEMeasurable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2)
      P := fun T ↦
    (Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t ht ↦
      (by simpa using aemeasurable_coord_of_pos hν_erg 0 (Finset.mem_Icc.mp ht).1 :
        AEMeasurable (u t) P).pow_const 2).const_mul _
  have hu2_prob := tendsto_measureReal_abs_sub_of_ae hu2_meas hu2_ae
  have hS_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |S T ω - V_u|}) atTop (𝓝 0) := by
    intro ε hε
    have hlim_sum : Tendsto (fun T : ℕ ↦ P.real {ω | ε / 2 ≤
        |(T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 - V_u|} +
        P.real {ω | ε / 2 ≤ |(T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω|}) atTop (𝓝 0) := by
      simpa only [add_zero] using (hu2_prob (ε / 2) (half_pos hε)).add
        (hW_half_prob (ε / 2) (half_pos hε))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_sum
    filter_upwards [eventually_ge_atTop 1] with T hT
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    have hid : S T ω = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 -
        (T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω := by
      have horth := regressionObjective_eq_add (fun t ↦ y t ω) (fun t ↦ z t ω) T α
      have hyu : regressionObjective (fun t ↦ y t ω) (fun t ↦ z t ω) T α =
          ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 := by
        simp only [regressionObjective_def, y]; congr 1; ext t; ring
      have hW2D : (α - regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T) ^ 2 *
          ∑ t ∈ Finset.Icc 1 T, (z t ω) ^ 2 = (W T ω) ^ 2 * D T ω := by
        have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hT3_ne : (T : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hT0
        dsimp only [W, D]
        rw [show (α - regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T) ^ 2 =
            (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T - α) ^ 2 by ring,
          mul_pow, rpow_three_halves_sq]
        field_simp [hT3_ne]
      have hobj_eq : regressionObjective (fun t ↦ y t ω) (fun t ↦ z t ω) T
          (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T) =
          ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 - (W T ω) ^ 2 * D T ω := by
        linarith [horth, hyu, hW2D]
      have hsum_obj : ∑ t ∈ Finset.Icc 1 T,
          (y t ω - regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T * z t ω) ^ 2 =
          regressionObjective (fun t ↦ y t ω) (fun t ↦ z t ω) T
            (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T) := by
        simp only [regressionObjective_def]
      dsimp only [S]; rw [hsum_obj, hobj_eq]; ring
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    rw [mem_ofPred_eq, hid] at hω
    have htri := abs_sub_le ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 -
      (T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω) ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2) V_u
    have htri' : |((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 -
        (T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω) - V_u| ≤
        |(T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω| +
          |(T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 - V_u| := by
      have h1 : |((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 -
          (T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω) -
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2| =
          |(T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω| := by
        rw [show ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 -
            (T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω) -
            (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (u t ω) ^ 2 =
            -((T : ℝ)⁻¹ * (W T ω) ^ 2 * D T ω) by ring, abs_neg]
      linarith [htri, h1]
    linarith [hω, htri', hnot.1, hnot.2]
  have hprod_prob := tendsto_measureReal_mul_sub_const hDinv_prob hS_prob
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine (hprod_prob ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  congr 1; ext ω; simp only [mem_ofPred_eq, Real.norm_eq_abs]
  have hLHS : (T : ℝ) ^ 3 * regressionVarianceEstimate (fun t ↦ y t ω) (fun t ↦ z t ω) T =
      (D T ω)⁻¹ * S T ω := by
    dsimp only [D, S]
    rw [regressionVarianceEstimate_def, mul_inv, inv_inv]
    ring
  have hRHS : 3 * V_u / b ^ 2 = (b ^ 2 / 3)⁻¹ * V_u := by field_simp [hb]
  rw [hLHS, hRHS]

/-- **Remark S1 (Studentized limit under long-run variance equality)**: when
`Var(B_1)_{0, 0} = Var(u_1)` (which is positive since `Var(B_1)` is positive definite), the
Studentized regression estimator satisfies
$(\hat{\alpha}_2 - \alpha) / \sqrt{\widehat{\mathrm{Var}}(\hat{\alpha}_2)} \stackrel{d}{\to}
\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_studentized_regressionEstimator
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {u ξ : ℕ → Ω → ℝ} {α z₀ b : ℝ} {B : Ω' → SkorokhodD01 × SkorokhodD01}
    (hb : b ≠ 0)
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (hu_L2 : MemLp (u 1) 2 P) (hξ_L2 : MemLp (ξ 1) 2 P)
    (hν_mean : vecMean P (fun ω ↦ ![u 1 ω, ξ 1 ω]) = 0)
    (hB_conv : TendstoInDistribution
      (fun n ω ↦ (cadlagPartialSum u n ω, cadlagPartialSum ξ n ω)) atTop B (fun _ ↦ P) P')
    (hB : IsBivariateBrownianD01 B P')
    (hV_pd : (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])).PosDef)
    (hV00 : vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1]) 0 0 = Var[u 1; P]) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦
        (regressionEstimator (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
          (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T - α) /
        √(regressionVarianceEstimate (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
          (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let z : ℕ → Ω → ℝ := driftEmissionLevel z₀ b ξ
  let y : ℕ → Ω → ℝ := fun t ω ↦ α * z t ω + u t ω
  let W : ℕ → Ω → ℝ := fun T ω ↦
    (T : ℝ) ^ ((3 : ℝ) / 2) * (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T - α)
  let s : ℕ → Ω → ℝ := fun T ω ↦
    √((T : ℝ) ^ 3 * regressionVarianceEstimate (fun t ↦ y t ω) (fun t ↦ z t ω) T)
  let c : ℝ := √(regressionAsymptoticVar b (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])))
  have hc2_eq : c ^ 2 =
      regressionAsymptoticVar b (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])) :=
    Real.sq_sqrt (regressionAsymptoticVar_pos hb hV_pd).le
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (regressionAsymptoticVar_pos hb hV_pd)
  have hW_conv := tendstoInDistribution_regressionEstimator_sub (α := α) (z₀ := z₀) hb hν_erg
    hu_L2 hξ_L2 hν_mean hB_conv hB hV_pd
  have hs_meas : ∀ T : ℕ, AEMeasurable (s T) P := fun T ↦ by
    simp_rw [s, regressionVarianceEstimate_def]
    refine AEMeasurable.sqrt ?_
    have hreg := aemeasurable_regressionEstimator_drift hν_erg α z₀ b T
    have hy : ∀ t ∈ Finset.Icc 1 T, AEMeasurable (fun ω ↦ y t ω) P := fun t ht ↦
      ((aemeasurable_driftEmissionLevel hν_erg z₀ b t).const_mul α).add
        (by simpa using aemeasurable_coord_of_pos hν_erg 0 (Finset.mem_Icc.mp ht).1)
    have hden : AEMeasurable (fun ω ↦ (∑ t ∈ Finset.Icc 1 T, (z t ω) ^ 2)⁻¹) P :=
      (Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t _ ↦
        (aemeasurable_driftEmissionLevel hν_erg z₀ b t).pow_const 2).inv
    have hrss : AEMeasurable (fun ω ↦
        ∑ t ∈ Finset.Icc 1 T,
          (y t ω - regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T * z t ω) ^ 2) P :=
      Finset.aemeasurable_fun_sum (Finset.Icc 1 T) fun t ht ↦
        ((hy t ht).sub (hreg.mul (aemeasurable_driftEmissionLevel hν_erg z₀ b t))).pow_const 2
    exact (hden.mul (hrss.const_mul _)).const_mul _
  have hvar_lim := tendstoInMeasure_mul_pow_regressionVarianceEstimate (α := α) (z₀ := z₀) hb
    hν_erg hu_L2 hξ_L2 hν_mean hB_conv hB hV_pd
  have hvar_eq : 3 * Var[u 1; P] / b ^ 2 = c ^ 2 := by
    rw [hc2_eq, regressionAsymptoticVar_def, hV00]
  have hs_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun T ↦ P.real {ω | ε ≤ |s T ω - c|}) atTop (𝓝 0) := by
    intro ε hε
    have hlim := tendstoInMeasure_iff_measureReal_norm.mp hvar_lim (ε * c) (mul_pos hε hc_pos)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
      hlim
    simp only [mem_ofPred_eq, Real.norm_eq_abs, hvar_eq] at hω ⊢
    have hmul : |s T ω - c| * (s T ω + c) = |(s T ω) ^ 2 - c ^ 2| := by
      have hpos : 0 ≤ s T ω + c := add_nonneg (Real.sqrt_nonneg _) hc_pos.le
      rw [← abs_of_nonneg hpos, ← abs_mul]
      congr 1; ring
    have hs2 : (s T ω) ^ 2 = (T : ℝ) ^ 3 *
        regressionVarianceEstimate (fun t ↦ y t ω) (fun t ↦ z t ω) T :=
      Real.sq_sqrt (mul_nonneg (pow_nonneg (Nat.cast_nonneg T) 3)
        (regressionVarianceEstimate_nonneg _ _ _))
    rw [hs2] at hmul
    have hle : |s T ω - c| * c ≤ |s T ω - c| * (s T ω + c) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
    calc ε * c ≤ |s T ω - c| * c := mul_le_mul_of_nonneg_right hω hc_pos.le
      _ ≤ |(T : ℝ) ^ 3 * regressionVarianceEstimate (fun t ↦ y t ω) (fun t ↦ z t ω) T - c ^ 2| :=
          hle.trans_eq hmul
  have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c)))
      (gaussianReal 0 (NNReal.mk (regressionAsymptoticVar b
        (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])))
        (regressionAsymptoticVar_pos hb hV_pd).le)) := by
    have hnn : (NNReal.mk (regressionAsymptoticVar b
        (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])))
        (regressionAsymptoticVar_pos hb hV_pd).le) = NNReal.mk (c ^ 2) (sq_nonneg c) := by
      ext; exact hc2_eq.symm
    rw [hnn]; exact HasLaw.id
  have hstud := tendstoInDistribution_div_gaussianReal_std hc_pos hW_conv hZ_law HasLaw.id hs_meas
    hs_prob
  have heq : ∀ T : ℕ, 1 ≤ T → (fun ω ↦ W T ω / s T ω) = fun ω ↦
      (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T - α) /
        √(regressionVarianceEstimate (fun t ↦ y t ω) (fun t ↦ z t ω) T) := by
    intro T hT; ext ω
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hsqrt_T3 : √((T : ℝ) ^ 3) = (T : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    have hs_eq : s T ω = (T : ℝ) ^ ((3 : ℝ) / 2) *
        √(regressionVarianceEstimate (fun t ↦ y t ω) (fun t ↦ z t ω) T) := by
      dsimp only [s]; rw [Real.sqrt_mul (pow_nonneg hT_pos.le 3), hsqrt_T3]
    dsimp only [W]; rw [hs_eq, mul_div_mul_left _ _ (by positivity)]
  refine ⟨fun T ↦ ?_, aemeasurable_id, ?_⟩
  · rcases Nat.eq_zero_or_pos T with rfl | hT
    · have h0 : (fun ω ↦ (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) 0 - α) /
          √(regressionVarianceEstimate (fun t ↦ y t ω) (fun t ↦ z t ω) 0)) = fun _ ↦ 0 := by
        ext ω; simp [regressionEstimator_zero, regressionVarianceEstimate_def]
      change AEMeasurable (fun ω ↦ (regressionEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) 0 - α) /
        √(regressionVarianceEstimate (fun t ↦ y t ω) (fun t ↦ z t ω) 0)) P
      rw [h0]; exact aemeasurable_const
    · rw [← heq T hT]; exact hstud.forall_aemeasurable T
  · refine hstud.tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [heq T hT]

/-- **Remark S1 (i.i.d. disturbance Studentization)**: when $(u_t)_{t \ge 1}$ is independent and
identically distributed with positive-definite limiting covariance $\mathrm{Var}(B_1)$, Donsker
convergence implies $\mathrm{Var}(B_1)_{0, 0} = \mathrm{Var}(u_1) > 0$, so the Studentized
estimator satisfies $(\hat{\alpha}_2 - \alpha) / \sqrt{\widehat{\mathrm{Var}}(\hat{\alpha}_2)}
\stackrel{d}{\to} \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_studentized_regressionEstimator_of_iIndepFun
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {u ξ : ℕ → Ω → ℝ} {α z₀ b : ℝ} {B : Ω' → SkorokhodD01 × SkorokhodD01}
    (hb : b ≠ 0)
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (hu_indep : iIndepFun (fun k ω ↦ u (k + 1) ω) P)
    (hu_L2 : MemLp (u 1) 2 P) (hξ_L2 : MemLp (ξ 1) 2 P)
    (hν_mean : vecMean P (fun ω ↦ ![u 1 ω, ξ 1 ω]) = 0)
    (hB_conv : TendstoInDistribution
      (fun n ω ↦ (cadlagPartialSum u n ω, cadlagPartialSum ξ n ω)) atTop B (fun _ ↦ P) P')
    (hB : IsBivariateBrownianD01 B P')
    (hV_pd : (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])).PosDef) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦
        (regressionEstimator (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
          (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T - α) /
        √(regressionVarianceEstimate (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
          (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  obtain ⟨hB_meas, hB_gp, hB_mean, _, _⟩ := (isBivariateBrownianD01_def B P').mp hB
  let V := vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])
  let X : ℕ → Ω → ℝ := fun k ω ↦ u (k + 1) ω
  let v : ℝ≥0 := NNReal.mk Var[u 1; P] (variance_nonneg _ P)
  have hu_mean : P[X 0] = 0 := by simpa [X, vecMean_apply] using congr_fun hν_mean 0
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦ by
    simpa [X] using
      (hν_erg.isStationaryProcess.comp_measurable (measurable_pi_apply 0)).identDistrib_coord k
  have hdonsk := tendsto_donskerWalk_wienerMeasure hu_indep hident hu_L2 hu_mean (v := v) rfl
  have heval_cont : Continuous (fun γ : C(I, ℝ) ↦ γ 1) := continuous_eval_const 1
  have hdonsk_1 := (ProbabilityMeasure.continuous_map heval_cont).continuousAt.tendsto.comp hdonsk
  have hlim_eq : (wienerMeasure v).map (fun γ : C(I, ℝ) ↦ γ 1) =
      ⟨gaussianReal 0 v, inferInstance⟩ := ProbabilityMeasure.toMeasure_injective (by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk, map_eval_wienerMeasure]
    have h1 : (⟨(1 : I).1, (1 : I).2.1⟩ : ℝ≥0) = 1 := by simp
    exact congrArg (gaussianReal 0) ((congrArg (v * ·) h1).trans (mul_one v)))
  rw [hlim_eq] at hdonsk_1
  have hcad_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ cadlagPartialSum u n ω 1) P := fun n ↦
    (SkorokhodD01.measurable_eval 1).comp_aemeasurable
      (aemeasurable_cadlagPartialSum fun t ht ↦ by
        simpa using aemeasurable_coord_of_pos hν_erg 0 (Finset.mem_Icc.mp ht).1)
  let μn : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨P.map (fun ω ↦ cadlagPartialSum u n ω 1),
      (Measure.isProbabilityMeasure_map_iff (hcad_meas n)).mpr inferInstance⟩
  have h_cadlag_1 : Tendsto μn atTop
      (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    refine hdonsk_1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ProbabilityMeasure.toMeasure_injective ?_
    have heq : (fun ω ↦ cadlagPartialSum u n ω 1) = fun ω ↦ donskerWalk n X ω 1 := by
      ext ω
      rw [cadlagPartialSum_one_right, donskerWalk_apply_one, smul_eq_mul,
        sum_Icc_one_eq_sum_range (fun t ↦ u t ω), Real.sqrt_eq_rpow,
        Real.rpow_neg (Nat.cast_nonneg n)]
    change (P.map (donskerWalk n X)).map (fun γ : C(I, ℝ) ↦ γ 1) =
      P.map (fun ω ↦ cadlagPartialSum u n ω 1)
    rw [AEMeasurable.map_map_of_aemeasurable heval_cont.measurable.aemeasurable
      (aemeasurable_donskerWalk fun k ↦ (hident k).aemeasurable_fst)]
    change P.map (fun ω ↦ donskerWalk n X ω 1) = P.map (fun ω ↦ cadlagPartialSum u n ω 1)
    rw [← heq]
  have hB1_meas : AEMeasurable (fun ω' ↦ (B ω').1 1) P' :=
    ((SkorokhodD01.measurable_eval 1).comp measurable_fst).comp_aemeasurable hB_meas
  have hB1_conv : Tendsto μn atTop (𝓝 (⟨P'.map (fun ω' ↦ (B ω').1 1),
      (Measure.isProbabilityMeasure_map_iff hB1_meas).mpr inferInstance⟩ :
        ProbabilityMeasure ℝ)) :=
    ((hB_conv.continuous_comp (continuous_eval_one.comp continuous_fst)).tendsto).congr
      fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl
  have hB1_law : P'.map (fun ω' ↦ (B ω').1 1) =
      gaussianReal 0 (NNReal.mk (V 0 0) (vecCov_diag_nonneg P' _ 0)) := by
    let hB1_gp : IsGaussianProcess (fun (t : I) ω' ↦ (B ω').1 t) P' := by
      simpa using hB_gp.comp_left
        (fun _ ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
    have hmean1 : P'[fun ω' ↦ (B ω').1 1] = 0 := by
      simpa [vecMean_apply] using congr_fun (hB_mean 1) 0
    have hvar1 : Var[fun ω' ↦ (B ω').1 1; P'] = V 0 0 := by
      rw [← covariance_self (hB1_gp.hasGaussianLaw_eval 1).aemeasurable]; rfl
    rw [(hB1_gp.hasGaussianLaw_eval 1).map_eq_gaussianReal, hmean1, hvar1]
    congr 1; ext; exact Real.coe_toNNReal _ (vecCov_diag_nonneg P' _ 0)
  have hmeas_eq : gaussianReal 0 (NNReal.mk (V 0 0) (vecCov_diag_nonneg P' _ 0)) =
      gaussianReal 0 v := by
    simpa [hB1_law] using congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ))
      (tendsto_nhds_unique hB1_conv h_cadlag_1)
  have hV00 : V 0 0 = Var[u 1; P] := by
    have hcf := congrArg (fun μ : Measure ℝ ↦ charFun μ 1) hmeas_eq
    rw [charFun_gaussianReal, charFun_gaussianReal] at hcf
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, v, NNReal.coe_mk] at hcf
    have hexp : Complex.exp ((-((V 0 0) / 2) : ℝ) : ℂ) =
        Complex.exp ((-((Var[u 1; P]) / 2) : ℝ) : ℂ) := by simpa [neg_div] using hcf
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj, Real.exp_eq_exp] at hexp
    linarith
  exact tendstoInDistribution_studentized_regressionEstimator (α := α) (z₀ := z₀) hb hν_erg hu_L2
    hξ_L2 hν_mean hB_conv hB hV_pd hV00

end RegressionEstimatorCLT

end Papers.arxiv_2311_01053

end
