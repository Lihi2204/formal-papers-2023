module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Measure
public import PaperLib.Probability.EmpiricalProcess.EmpiricalL2Covering
public import PaperLib.Probability.EmpiricalProcess.GineGuillouTail
public import PaperLib.Probability.EmpiricalProcess.MaximalBernsteinBousquet
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_05627.ChungLil
public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses
public import Papers.arxiv_2303_05627.LowerBound
public import Papers.arxiv_2303_05627.RankAndBias
public import Papers.arxiv_2303_05627.UpperBound
public import Papers.arxiv_2303_05627.Witnesses

import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2303_05627.LowerBoundAux

/-!
# Headline Results for Multivariate Wavelet Copula Density Estimation

Exports Proposition 1 (`proposition1_rate`), uniform kernel `L²` and deviation bounds, repaired
interior Theorem 1 rates (`theorem1_interior_rate` and `theorem1_interior_rate_sharp`), optimal
resolution / Besov / rank-error remarks, Appendix A–B exports, and the joint non-vacuity witness
`main_results_nonvacuous`, under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2303_05627

/-! ### 1. Uniform Boundedness and Rate Algebra Helpers -/

private lemma abs_avg_tensorKernelZRescaled_le {d : ℕ} {φ : ℝ → ℝ} {M_K : ℝ} (hM : 0 ≤ M_K)
    (hbd : ∀ x y : ℝ, |waveletKernelZ φ x y| ≤ M_K) (j₀ n : ℕ) (Y : ℕ → Fin d → ℝ)
    (u : Fin d → ℝ) :
    |((n : ℝ)⁻¹) * ∑ i : Fin n, tensorKernelZRescaled d φ j₀ (Y i) u| ≤
      (2 : ℝ) ^ (d * j₀) * M_K ^ d := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul]; positivity
  · have hle : ∑ i : Fin n, |tensorKernelZRescaled d φ j₀ (Y i) u| ≤
        ∑ _i : Fin n, (2 : ℝ) ^ (d * j₀) * M_K ^ d := Finset.sum_le_sum fun i _ ↦ by
      rw [tensorKernelZRescaled_eq, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (tensorKernelZ_abs_le hbd _ _) (by positivity)
    have hsum : |∑ i : Fin n, tensorKernelZRescaled d φ j₀ (Y i) u| ≤
        (n : ℝ) * ((2 : ℝ) ^ (d * j₀) * M_K ^ d) := (Finset.abs_sum_le_sum_abs _ _).trans
      (hle.trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul])

private lemma bddAbove_abs_estDn {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (j₀ n : ℕ)
    (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ) (ω : Ω) (S : Set (Fin d → ℝ)) :
    BddAbove ((fun u ↦ |estDn μ d φ j₀ n F X ω u|) '' S) := by
  obtain ⟨M_K, hMK, hbd⟩ := exists_waveletKernelZ_bound h1
  have htilde (ω' : Ω) (u : Fin d → ℝ) :
      |tildeEstimatorZ d φ j₀ n F (fun i ↦ X i ω') u| ≤ (2 : ℝ) ^ (d * j₀) * M_K ^ d := by
    rw [tildeEstimatorZ_apply]
    exact abs_avg_tensorKernelZRescaled_le hMK.le hbd j₀ n (fun i m ↦ F m (X i ω' m)) u
  refine ⟨2 * ((2 : ℝ) ^ (d * j₀) * M_K ^ d), ?_⟩
  rintro _ ⟨u, _, rfl⟩; dsimp only; rw [estDn_apply]
  have hint : |∫ ω', tildeEstimatorZ d φ j₀ n F (fun i ↦ X i ω') u ∂μ| ≤
      (2 : ℝ) ^ (d * j₀) * M_K ^ d := by
    by_cases hi : Integrable (fun ω' ↦ tildeEstimatorZ d φ j₀ n F (fun i ↦ X i ω') u) μ
    · exact abs_integral_le_integral_abs.trans ((integral_mono hi.abs (integrable_const _)
        fun ω' ↦ htilde ω' u).trans_eq (by simp only [integral_const, smul_eq_mul, probReal_univ,
          one_mul]))
    · rw [integral_undef hi, abs_zero]; positivity
  exact (abs_sub _ _).trans ((add_le_add (htilde ω u) hint).trans_eq (by ring))

private lemma bddAbove_abs_estRn {Ω : Type*} {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (j₀ n : ℕ) (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ) (ω : Ω) (S : Set (Fin d → ℝ)) :
    BddAbove ((fun u ↦ |estRn d φ j₀ n F X ω u|) '' S) := by
  obtain ⟨M_K, hMK, hbd⟩ := exists_waveletKernelZ_bound h1
  refine ⟨2 * ((2 : ℝ) ^ (d * j₀) * M_K ^ d), ?_⟩
  rintro _ ⟨u, _, rfl⟩; dsimp only; rw [estRn_apply, hatEstimatorZ_apply, tildeEstimatorZ_apply]
  exact (abs_sub _ _).trans ((add_le_add
    (abs_avg_tensorKernelZRescaled_le hMK.le hbd j₀ n
      (fun i m ↦ marginalEmpCdf n (fun k ↦ X k ω) m (X i ω m)) u)
    (abs_avg_tensorKernelZRescaled_le hMK.le hbd j₀ n (fun i m ↦ F m (X i ω m)) u)).trans_eq
      (by ring))

private lemma rateSeq_inv_eq {d : ℕ} [NeZero d] {j : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j n) :
    0 < rateSeq d j n ∧ (rateSeq d j n)⁻¹ = Real.sqrt (2 * (d : ℝ) * Real.log 2) *
      Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) := by
  have : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d); have := Real.log_pos one_lt_two
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have : (0 : ℝ) < j n := Nat.cast_pos.mpr hj
  refine ⟨by rw [rateSeq_apply]; exact Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [rateSeq_apply, ← Real.sqrt_inv, inv_div, ← Real.sqrt_mul (by positivity)]; congr 1; ring

/-! ### 2. Proposition 1 and Kernel / Deviation Rate Remarks -/

/-- **Proposition 1**: almost sure limit `r_n * sup_{u ∈ (0, 1)ᵈ} (|D_n(u)| / √[K²](u)) → √‖c‖_∞`
under `(H.1)`, `(H.3)`, `(H.4)` and continuous bounded copula density `c`. -/
theorem proposition1_rate {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    (h3 : WaveletH3 φ) {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_cont : ContinuousOn c (unitOpenCube d))
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sSup ((fun u ↦ rateSeq d j n *
      (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
        unitOpenCube d)) atTop (𝓝 (Real.sqrt (copulaSupNorm d c))) := by
  filter_upwards [ae_le_liminf_rateSeq_sup_estDn_div_sqrt h1 h3 hj hc_dens hc_cont hc_bdd hX_meas
      hX_indep hF_meas hU_law, ae_limsup_rateSeq_sup_estDn_div_sqrt_le h1 h3 hj hc_dens hc_bdd
      hX_meas hX_indep hF_meas hU_law, ae_eventually_rateSeq_sup_estDn_div_sqrt_le h1 h3 hj hc_dens
      hc_bdd hX_meas hX_indep hF_meas hU_law] with ω hω_low hω_up hω_ev
  have hS_nn (n : ℕ) : 0 ≤ sSup ((fun u ↦ rateSeq d j n *
      (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
        unitOpenCube d) := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦
    h ▸ mul_nonneg (by rw [rateSeq_apply]; exact Real.sqrt_nonneg _) (by positivity)
  exact tendsto_of_le_liminf_of_limsup_le hω_low hω_up
    ⟨Real.sqrt (copulaSupNorm d c) + 1, hω_ev 1 zero_lt_one⟩
    ⟨(0 : ℝ), eventually_map.mpr (Eventually.of_forall hS_nn)⟩

/-- **Remark (uniform kernel `L²` bounds)**: `0 < D₁ ≤ kernelSqIntegral d φ j₀ u ≤ D₂`. -/
theorem remark_kernelSqIntegral_bounds {d B : ℕ} {φ : ℝ → ℝ}
    (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ) :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ D₁ ≤ D₂ ∧ ∀ (j₀ : ℕ) (u : Fin d → ℝ),
      D₁ ≤ kernelSqIntegral d φ j₀ u ∧ kernelSqIntegral d φ j₀ u ≤ D₂ := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2; exact kernelSqIntegral_bounds h2 h3

/-- **Remark (supremum deviation rate)**: almost surely eventually
`sup_{u ∈ (0, 1)ᵈ} |D_n(u)| ≤ C_dev * √(j_n 2^{d j_n} / n)`. -/
theorem remark_sup_estDn_rate {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (h3 : WaveletH3 φ) {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∃ C_dev : ℝ, 0 < C_dev ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      sSup ((fun u ↦ |estDn μ d φ (j n) n F X ω u|) '' unitOpenCube d) ≤
        C_dev * Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) := by
  obtain ⟨D₁, D₂, hD₁_pos, hD₁₂, hK_bd⟩ := remark_kernelSqIntegral_bounds (d := d) h1 h3
  have hD₂_pos := hD₁_pos.trans_le hD₁₂; have : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let M_norm : ℝ := Real.sqrt (copulaSupNorm d c) + 1
  let C_dev : ℝ := M_norm * Real.sqrt D₂ * Real.sqrt (2 * (d : ℝ) * Real.log 2)
  obtain ⟨_, hj_top, _, _⟩ := (ResolutionH4_def d j).mp hj
  refine ⟨C_dev, by dsimp [C_dev, M_norm]; positivity, ?_⟩
  filter_upwards [ae_eventually_rateSeq_sup_estDn_div_sqrt_le h1 h3 hj hc_dens hc_bdd hX_meas
    hX_indep hF_meas hU_law] with ω hω
  filter_upwards [hω 1 zero_lt_one, eventually_ge_atTop 1, hj_top.eventually_ge_atTop 1] with
    n hn_sup hn1 hj1
  refine csSup_le ⟨_, fun _ ↦ 1 / 2,
    mem_unitOpenCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hpt : rateSeq d j n *
      (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u)) ≤ M_norm :=
    (le_csSup (bddAbove_rateSeq_abs_estDn_div_sqrt h1 h3 j hX_meas hF_meas hU_law n ω)
      ⟨u, hu, rfl⟩).trans hn_sup
  obtain ⟨hr_pos, hr_inv⟩ := rateSeq_inv_eq (d := d) hn1 hj1
  have hK_lo := Real.sqrt_pos.mpr (hD₁_pos.trans_le (hK_bd (j n) u).1)
  calc |estDn μ d φ (j n) n F X ω u|
      = (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u)) *
          Real.sqrt (kernelSqIntegral d φ (j n) u) := by field_simp [hK_lo.ne']
    _ ≤ ((rateSeq d j n)⁻¹ * M_norm) * Real.sqrt D₂ := mul_le_mul ((le_inv_mul_iff₀ hr_pos).mpr
        hpt) (Real.sqrt_le_sqrt (hK_bd (j n) u).2) hK_lo.le (by positivity)
    _ = C_dev * Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) := by
        rw [hr_inv]; dsimp [C_dev]; ring

/-! ### 3. Theorem 1: Repaired Interior Uniform Convergence Rates -/

private lemma uniform_law_all_of_ident {d : ℕ} [NeZero d]
    {C : ProbabilityTheory.MultivariateCopula d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0))
    (hF_eq : ∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)))
    (hU_law : μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) :
    (∀ m, Measurable (F m)) ∧ ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure := by
  have hF_meas (m : Fin d) : Measurable (F m) := by
    rw [hF_eq m]; exact (ProbabilityTheory.cdf _).mono.measurable
  refine ⟨hF_meas, fun i ↦ ?_⟩
  let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun x m ↦ F m (x m)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp (measurable_pi_apply m)
  rw [show (fun ω m ↦ F m (X i ω m)) = Φ ∘ X i from rfl, ← Measure.map_map hΦ (hX_meas i),
    hX_ident i, Measure.map_map hΦ (hX_meas 0)]
  exact hU_law

private lemma interior_sup_hat_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B) (j₀ n : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (c : (Fin d → ℝ) → ℝ) (ω : Ω) {C_r C_d A_b s b A err : ℝ} (hs : 0 ≤ s) (hb₀ : 0 ≤ b)
    (hCA : C_r + C_d ≤ A) (hBA : A_b ≤ A)
    (hrn : sSup ((fun u ↦ |estRn d φ j₀ n F X ω u|) '' unitOpenCube d) ≤ C_r * s + err)
    (hdn : sSup ((fun u ↦ |estDn μ d φ j₀ n F X ω u|) '' unitOpenCube d) ≤ C_d * s)
    (hbn : ∀ u ∈ interiorCube d δ, |estBn μ d φ j₀ n F X c u| ≤ A_b * b) :
    sSup ((fun u ↦ |hatEstimatorZ d φ j₀ n (fun i ↦ X i ω) u - c u|) ''
      interiorCube d δ) ≤ A * (s + b) + err := by
  refine csSup_le ((interiorCube_nonempty hδ1).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu_cube := interiorCube_subset_unitOpenCube hδ0 hu
  dsimp only; rw [hatEstimatorZ_sub_eq μ d φ j₀ n F X c ω u]
  have hr := (le_csSup (bddAbove_abs_estRn h1 j₀ n F X ω (unitOpenCube d))
    ⟨u, hu_cube, rfl⟩).trans hrn
  have hd := (le_csSup (bddAbove_abs_estDn h1 μ j₀ n F X ω (unitOpenCube d))
    ⟨u, hu_cube, rfl⟩).trans hdn
  have htot := ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hr hd) (hbn u hu))
  rw [mul_add]; linarith [mul_le_mul_of_nonneg_right hCA hs, mul_le_mul_of_nonneg_right hBA hb₀]

/-- **Theorem 1 (interior uniform convergence rate, `d ≥ 1`)**: under `WaveletH1 φ B`,
`HasPolyReproduction φ N`, `ResolutionH4 d j`, `IsCopulaDensity d C c`, and
`c ∈ B^{N + α}_{∞,∞}((0, 1)ᵈ)`, almost surely on `interiorCube d δ` the rank-based estimator
satisfies `sup |ĉ_{j_n} - c| ≤ A * (√(j_n 2^{d j_n} / n) + 2^{-j_n (N + α)}) + err n`. -/
theorem theorem1_interior_rate {d B N : ℕ} [NeZero d] {φ : ℝ → ℝ} {j : ℕ → ℕ} {α δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (h1 : WaveletH1 φ B) (hpoly : HasPolyReproduction φ N)
    (hj : ResolutionH4 d j) {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_besov : InBesovInfInf d N α c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0))
    (hF_eq : ∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)))
    (hU_law : μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ ω ∂μ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, sSup ((fun u ↦
        |hatEstimatorZ d φ (j n) n (fun i ↦ X i ω) u - c u|) '' interiorCube d δ) ≤
          A * (Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) +
            (2 : ℝ) ^ (-((N : ℝ) + α) * (j n : ℝ))) + err n := by
  obtain ⟨hF_meas, hU_law_all⟩ := uniform_law_all_of_ident hX_meas hX_ident hF_eq hU_law
  obtain ⟨C_dev, hCdev_pos, h_dev_ae⟩ := remark_sup_estDn_rate h1 hpoly.waveletH3 hj hc_dens
    hc_besov.bounded hX_meas hX_indep hF_meas hU_law_all
  obtain ⟨A_bias, _, J₀, hbias⟩ := estBn_interior_bound hδ0 h1 hpoly hc_dens hc_besov
    hX_meas hF_meas hU_law_all
  obtain ⟨_, hj_top, _, _⟩ := (ResolutionH4_def d j).mp hj
  refine ⟨max C_dev A_bias, lt_of_lt_of_le hCdev_pos (le_max_left _ _), ?_⟩
  filter_upwards [h_dev_ae, ae_tendsto_sup_abs_estRn_zero h1 hj hc_dens hc_besov.bounded hX_meas
    hX_indep hX_ident hF_eq hU_law] with ω hω_dev hω_rn
  refine ⟨fun n ↦ sSup ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d), hω_rn, ?_⟩
  filter_upwards [hω_dev, eventually_ge_atTop 1, hj_top.eventually_ge_atTop J₀] with
    n hn_dev hn1 hjn_J₀
  exact interior_sup_hat_sub_le (C_r := 0) μ h1 (j n) n hδ0 hδ1 F X c ω (Real.sqrt_nonneg _)
    (Real.rpow_nonneg two_pos.le _) (by rw [zero_add]; exact le_max_left C_dev A_bias)
    (le_max_right C_dev A_bias) (by rw [zero_mul, zero_add]) hn_dev
    fun u hu ↦ hbias (j n) hjn_J₀ n hn1 u hu

/-- **Theorem 1 (sharp interior uniform convergence rate, `2 ≤ d`)**: absorbing the
rank-estimation error via `ae_tendsto_rateSeq_mul_sup_abs_estRn_zero` eliminates `err n`. -/
theorem theorem1_interior_rate_sharp {d B N : ℕ} [NeZero d] (hd2 : 2 ≤ d) {φ : ℝ → ℝ}
    {j : ℕ → ℕ} {α δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (h1 : WaveletH1 φ B)
    (hpoly : HasPolyReproduction φ N) (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_besov : InBesovInfInf d N α c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0))
    (hF_eq : ∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)))
    (hU_law : μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sSup ((fun u ↦
      |hatEstimatorZ d φ (j n) n (fun i ↦ X i ω) u - c u|) '' interiorCube d δ) ≤
        A * (Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) +
          (2 : ℝ) ^ (-((N : ℝ) + α) * (j n : ℝ))) := by
  obtain ⟨hF_meas, hU_law_all⟩ := uniform_law_all_of_ident hX_meas hX_ident hF_eq hU_law
  obtain ⟨C_dev, hCdev_pos, h_dev_ae⟩ := remark_sup_estDn_rate h1 hpoly.waveletH3 hj hc_dens
    hc_besov.bounded hX_meas hX_indep hF_meas hU_law_all
  obtain ⟨A_bias, _, J₀, hbias⟩ := estBn_interior_bound hδ0 h1 hpoly hc_dens hc_besov
    hX_meas hF_meas hU_law_all
  obtain ⟨_, hj_top, _, _⟩ := (ResolutionH4_def d j).mp hj
  let C_rn_rate : ℝ := Real.sqrt (2 * (d : ℝ) * Real.log 2)
  refine ⟨max (C_dev + C_rn_rate) A_bias, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  filter_upwards [h_dev_ae, ae_tendsto_rateSeq_mul_sup_abs_estRn_zero hd2 h1 hj hc_dens
    hc_besov.bounded hX_meas hX_indep hX_ident hF_eq hU_law] with ω hω_dev hω_rn
  filter_upwards [hω_dev, (hω_rn.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le,
    eventually_ge_atTop 1, hj_top.eventually_ge_atTop (max J₀ 1)] with n hn_dev hn_rn hn1 hjn
  obtain ⟨hr_pos, hr_inv⟩ := rateSeq_inv_eq (d := d) hn1 ((le_max_right J₀ 1).trans hjn)
  exact (interior_sup_hat_sub_le (C_r := C_rn_rate) (C_d := C_dev) (err := 0) μ h1 (j n) n hδ0
    hδ1 F X c ω (Real.sqrt_nonneg _) (Real.rpow_nonneg two_pos.le _)
    (by linarith [le_max_left (C_dev + C_rn_rate) A_bias])
    (le_max_right (C_dev + C_rn_rate) A_bias)
    (by rw [add_zero]
        exact ((le_inv_mul_iff₀ hr_pos).mpr hn_rn).trans_eq (by rw [mul_one, hr_inv]))
    hn_dev fun u hu ↦ hbias (j n) ((le_max_left J₀ 1).trans hjn) n hn1 u hu).trans_eq
      (add_zero _)

/-! ### 4. Optimal Resolution Choice, Shifted Besov Rates, and Rank-Error Negligibility -/

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_d9.trans (by linarith))

/-- **Remark (optimal minimax resolution choice)**: `2^{j_n} ≃ (n / log n)^{1 / (2t + d)}` yields
`√(j_n 2^{d j_n} / n) + 2^{-t j_n} = O((log n / n)^{t / (2t + d)})`. -/
theorem remark_optimal_resolution_rate {d : ℕ} {j : ℕ → ℕ} {t c₁ c₂ : ℝ} (ht : 0 < t)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hj_equiv : ∀ᶠ n : ℕ in atTop,
      c₁ * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (2 * t + (d : ℝ))) ≤ (2 : ℝ) ^ (j n) ∧
        (2 : ℝ) ^ (j n) ≤ c₂ * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (2 * t + (d : ℝ)))) :
    ∃ C_opt : ℝ, 0 < C_opt ∧ ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) + (2 : ℝ) ^ (-t * (j n : ℝ)) ≤
        C_opt * (Real.log (n : ℝ) / (n : ℝ)) ^ (t / (2 * t + (d : ℝ))) := by
  let p : ℝ := 2 * t + (d : ℝ); have hp_pos : 0 < p := by dsimp [p]; positivity
  have hc₂_pos := hc₁.trans_le hc₁₂; have hlog2_pos := Real.log_pos one_lt_two
  let K_j : ℝ := (1 + 1 / p) / Real.log 2; have : 0 < K_j := by dsimp [K_j]; positivity
  let C_opt : ℝ := Real.sqrt (K_j * c₂ ^ d) + c₁ ^ (-t)
  refine ⟨C_opt, by dsimp [C_opt]; positivity, ?_⟩
  filter_upwards [hj_equiv, eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c₂)] with n ⟨hlo, hhi⟩ hn3 hnc₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_gt1 := one_lt_log_of_three_le hn3
  have hq_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos (zero_lt_one.trans hlogn_gt1)
  have hqi_pos : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos (zero_lt_one.trans hlogn_gt1) hn_pos
  have hj_le_n := hhi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hq_pos.le (div_le_self hn_pos.le hlogn_gt1.le) (by positivity)) hc₂_pos.le)
  have hj_log : (j n : ℝ) ≤ K_j * Real.log (n : ℝ) := by
    have hlog_le := Real.log_le_log (pow_pos two_pos (j n)) hj_le_n
    rw [Real.log_pow, Real.log_mul hc₂_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos] at hlog_le
    dsimp only [K_j]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith [Real.log_le_log hc₂_pos hnc₂]
  have h2_dj_le : (2 : ℝ) ^ (d * j n) ≤ c₂ ^ d * ((n : ℝ) / Real.log (n : ℝ)) ^ ((d : ℝ) / p) := by
    rw [mul_comm d (j n), pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg two_pos.le _) hhi d).trans_eq
      (by rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / p)), ← Real.rpow_mul hq_pos.le,
        one_div_mul_eq_div])
  have hinv (e : ℝ) : ((n : ℝ) / Real.log (n : ℝ)) ^ e = (Real.log (n : ℝ) / (n : ℝ)) ^ (-e) :=
    by rw [Real.rpow_neg hqi_pos.le, ← Real.inv_rpow hqi_pos.le, inv_div]
  have hterm1 : Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) ≤
      Real.sqrt (K_j * c₂ ^ d) * (Real.log (n : ℝ) / (n : ℝ)) ^ (t / p) := by
    have h_in : (j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ) ≤
        (K_j * c₂ ^ d) * (Real.log (n : ℝ) / (n : ℝ)) ^ (2 * t / p) :=
      (by gcongr : (j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ) ≤ (K_j * Real.log (n : ℝ)) *
          (c₂ ^ d * ((n : ℝ) / Real.log (n : ℝ)) ^ ((d : ℝ) / p)) / (n : ℝ)).trans_eq (by
        rw [hinv, show K_j * Real.log (n : ℝ) * (c₂ ^ d * (Real.log (n : ℝ) / (n : ℝ)) ^
            (-((d : ℝ) / p))) / (n : ℝ) = (K_j * c₂ ^ d) *
            ((Real.log (n : ℝ) / (n : ℝ)) ^ (1 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^
            (-((d : ℝ) / p))) by rw [Real.rpow_one]; ring, ← Real.rpow_add hqi_pos]
        congr 2; dsimp [p]; field_simp [hp_pos.ne']; ring)
    exact (Real.sqrt_le_sqrt h_in).trans_eq (by
      rw [Real.sqrt_mul (by positivity)]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hqi_pos.le]; congr 1; ring)
  have hterm2 : (2 : ℝ) ^ (-t * (j n : ℝ)) ≤
      c₁ ^ (-t) * (Real.log (n : ℝ) / (n : ℝ)) ^ (t / p) := by
    rw [mul_comm (-t), Real.rpow_mul two_pos.le, Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ (Real.rpow_pos_of_pos hq_pos _)) hlo
      (by linarith)).trans_eq (by
      rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le, hinv]
      congr 2; ring)
  exact (add_le_add hterm1 hterm2).trans_eq (by dsimp [C_opt]; ring)

/-- **Remark (Besov shifted optimal rate)**: combining `theorem1_interior_rate_sharp` with
`remark_optimal_resolution_rate` at shifted regularity `t_eff = N + α` (`= t - 1 / p`). -/
theorem remark_besov_shifted_rate {d B N : ℕ} [NeZero d] (hd2 : 2 ≤ d) {φ : ℝ → ℝ}
    {j : ℕ → ℕ} {α δ c₁ c₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (h1 : WaveletH1 φ B)
    (hpoly : HasPolyReproduction φ N) (hj : ResolutionH4 d j) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hj_opt : ∀ᶠ n : ℕ in atTop,
      c₁ * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (2 * ((N : ℝ) + α) + (d : ℝ))) ≤ (2 : ℝ) ^ (j n) ∧
        (2 : ℝ) ^ (j n) ≤
          c₂ * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (2 * ((N : ℝ) + α) + (d : ℝ))))
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_besov : InBesovInfInf d N α c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0))
    (hF_eq : ∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)))
    (hU_law : μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) :
    ∃ C_rate : ℝ, 0 < C_rate ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sSup ((fun u ↦
      |hatEstimatorZ d φ (j n) n (fun i ↦ X i ω) u - c u|) '' interiorCube d δ) ≤
        C_rate * (Real.log (n : ℝ) / (n : ℝ)) ^
          (((N : ℝ) + α) / (2 * ((N : ℝ) + α) + (d : ℝ))) := by
  obtain ⟨A, hA_pos, hae⟩ := theorem1_interior_rate_sharp hd2 hδ0 hδ1 h1 hpoly hj hc_dens
    hc_besov hX_meas hX_indep hX_ident hF_eq hU_law
  obtain ⟨C_opt, hCopt_pos, hev⟩ := remark_optimal_resolution_rate (d := d)
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) hc_besov.alpha_pos) hc₁ hc₁₂ hj_opt
  refine ⟨A * C_opt, mul_pos hA_pos hCopt_pos, ?_⟩
  filter_upwards [hae] with ω hω; filter_upwards [hω, hev] with n hn_hat hn_opt
  exact hn_hat.trans ((mul_le_mul_of_nonneg_left hn_opt hA_pos.le).trans_eq (by ring))

/-- **Remark (negligibility of rank estimation error)**: `sup |R_n| → 0` a.s. for `d ≥ 1` and
`r_n * sup |R_n| → 0` a.s. for `2 ≤ d`. -/
theorem remark_rank_error_negligible {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} {j : ℕ → ℕ}
    (h1 : WaveletH1 φ B) (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0))
    (hF_eq : ∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)))
    (hU_law : μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦
      sSup ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d)) atTop (𝓝 0)) ∧
    (2 ≤ d → ∀ᵐ ω ∂μ, Tendsto (fun n ↦ rateSeq d j n *
      sSup ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d)) atTop (𝓝 0)) :=
  ⟨ae_tendsto_sup_abs_estRn_zero h1 hj hc_dens hc_bdd hX_meas hX_indep hX_ident hF_eq hU_law,
    fun hd2 ↦ ae_tendsto_rateSeq_mul_sup_abs_estRn_zero hd2 h1 hj hc_dens hc_bdd hX_meas hX_indep
      hX_ident hF_eq hU_law⟩

/-! ### 5. Appendix A and Appendix B Paper-Level Exports -/

/-- **Appendix A (maximal Bernstein inequality)** for bounded zero-mean i.i.d. RVs. -/
theorem appendixA_maximal_bernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {R : ℕ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ k < R, Measurable (X k))
    (hmean : ∀ k < R, ∫ ω, X k ω ∂μ = 0) {J V e : ℝ} (hJ0 : 0 ≤ J) (hV : 0 < V) (he : 0 ≤ e)
    (hJ : ∀ k < R, ∀ᵐ ω ∂μ, |X k ω| ≤ J) (hsumV : ∑ k ∈ Finset.range R, ∫ ω, X k ω ^ 2 ∂μ ≤ V) :
    μ.real {ω | ∃ k ≤ R, e < |∑ i ∈ Finset.range k, X i ω|} ≤
      2 * Real.exp (-e ^ 2 / (2 * (V + J * e / 3))) :=
  h_indep.measureReal_exists_le_abs_sum_range_gt_le_bernstein hX_meas hmean hJ0 hV he hJ hsumV

/-- **Appendix A (Lemma A.1, Einmahl–Mason product covering stability)**. -/
theorem appendixA_lemmaA1_product_covering {α κ : Type*} [Fintype κ] (x : κ → α)
    {ℱ 𝒢 : Set (α → ℝ)} {U₁ U₂ C₁ C₂ v₁ v₂ : ℝ} (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    (hF : ∀ f ∈ ℱ, ∀ a, |f a| ≤ U₁) (hG : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ U₂)
    (hcovF : ∀ ε : ℝ, 0 < ε → ε ≤ U₁ →
      ((Metric.coveringNumber (Real.toNNReal ε)
        (ProbabilityTheory.toEmpiricalL2 x '' ℱ)).toNat : ℝ) ≤ C₁ * (U₁ / ε) ^ v₁)
    (hcovG : ∀ ε : ℝ, 0 < ε → ε ≤ U₂ →
      ((Metric.coveringNumber (Real.toNNReal ε)
        (ProbabilityTheory.toEmpiricalL2 x '' 𝒢)).toNat : ℝ) ≤ C₂ * (U₂ / ε) ^ v₂)
    {ε : ℝ} (hε0 : 0 < ε) (hεU : ε ≤ U₁ * U₂) :
    ((Metric.coveringNumber (Real.toNNReal ε)
      (ProbabilityTheory.toEmpiricalL2 x '' Set.image2 (· * ·) ℱ 𝒢)).toNat : ℝ) ≤
      (C₁ * C₂ * (2 : ℝ) ^ (v₁ + v₂)) * ((U₁ * U₂) / ε) ^ (v₁ + v₂) :=
  ProbabilityTheory.coveringNumber_mul_le_of_bdd x hU₁ hU₂ hF hG hcovF hcovG hε0 hεU

/-- **Appendix A (Talagrand / Giné–Guillou VC maximal tail inequality)**. -/
theorem appendixA_talagrand_vc_maximal {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure S} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i))
    (h_indep : ProbabilityTheory.iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) [Countable ι]
    [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j)) {U σ C_cov v C₂ t : ℝ} (hU : 0 < U)
    (hσ : 0 < σ) (hσU : σ ≤ U / 2) (hC_cov : 1 ≤ C_cov) (hv : 1 ≤ v) (hbound : ∀ j a, |f j a| ≤ U)
    (hmean : ∀ j, ∫ a, f j a ∂P = 0) (hvar : ∀ j, ∫ a, (f j a) ^ 2 ∂P ≤ σ ^ 2)
    (hcov : ∀ x : Fin n → S, ∀ ε : ℝ, 0 < ε → ε ≤ U →
      ((Metric.coveringNumber (Real.toNNReal ε)
        (ProbabilityTheory.toEmpiricalL2 x '' Set.range f)).toNat : ℝ) ≤ C_cov * (U / ε) ^ v)
    (hn_cond : U ^ 2 * Real.log (U / σ) ≤ (n : ℝ) * σ ^ 2)
    (ht_lo : ProbabilityTheory.gineGuillouThresholdConst C_cov v *
      Real.sqrt ((n : ℝ) * σ ^ 2 * Real.log (U / σ)) ≤ t)
    (ht_hi : t ≤ C₂ * ((n : ℝ) * σ ^ 2) / U) :
    μ.real {ω | ∃ k ≤ n, t ≤ ⨆ j,
        |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), f j (X i ω)|} ≤
      2 * Real.exp (-(ProbabilityTheory.gineGuillouDecayConst C_cov v C₂ *
        t ^ 2 / ((n : ℝ) * σ ^ 2))) :=
  ProbabilityTheory.measureReal_exists_le_iSup_abs_sum_gt_le_of_polynomial_covering
    hX h_indep hlaw hf hU hσ hσU hC_cov hv hbound hmean hvar hcov hn_cond ht_lo ht_hi

/-- **Appendix B (Lemma 1 — asymptotic upper bound)**. -/
theorem lemma1_upper_bound {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    (h3 : WaveletH3 φ) {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun n : ℕ ↦
      sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d)) atTop ≤ Real.sqrt (copulaSupNorm d c) :=
  ae_limsup_rateSeq_sup_estDn_div_sqrt_le h1 h3 hj hc_dens hc_bdd hX_meas hX_indep hF_meas hU_law

/-- **Appendix B (Lemma 2 — asymptotic lower bound)**. -/
theorem lemma2_lower_bound {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    (h3 : WaveletH3 φ) {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_cont : ContinuousOn c (unitOpenCube d))
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, Real.sqrt (copulaSupNorm d c) ≤ Filter.liminf (fun n : ℕ ↦
      sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d)) atTop :=
  ae_le_liminf_rateSeq_sup_estDn_div_sqrt h1 h3 hj hc_dens hc_cont hc_bdd hX_meas hX_indep hF_meas
    hU_law

/-! ### 6. Non-Vacuity Joint Witness for All Headline Theorems -/

private lemma log_log_add_sixteen_gt_one (n : ℕ) : 1 < Real.log (Real.log ((n : ℝ) + 16)) := by
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    ProbabilityTheory.one_lt_log_log_of_sixteen_le (by omega : 16 ≤ n + 16)

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])

private lemma log_log_add_sixteen_le_two_mul_log_log {n : ℕ} (hn : 16 ≤ n) :
    Real.log (Real.log ((n : ℝ) + 16)) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
  have hlogn_gt1 := one_lt_log_of_three_le (by omega : 3 ≤ n)
  have hlog_add : Real.log ((n : ℝ) + 16) ≤ 2 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity)
      (by have : (16 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith : (n : ℝ) + 16 ≤ (n : ℝ) ^ 2)).trans_eq (by rw [Real.log_pow]; norm_num)
  have hpos : 0 < Real.log ((n : ℝ) + 16) := (zero_lt_one.trans hlogn_gt1).trans_le
    (Real.log_le_log (by positivity) (by linarith))
  exact (Real.log_le_log hpos hlog_add).trans ((Real.log_mul two_pos.ne'
    (zero_lt_one.trans hlogn_gt1).ne').trans_le (by
      linarith [log_two_lt_one, ProbabilityTheory.one_lt_log_log_of_sixteen_le hn]))

private lemma resolutionH4_log_log_sq :
    ResolutionH4 2 (fun n ↦ Nat.floor ((Real.log (Real.log ((n : ℝ) + 16))) ^ 2)) := by
  let j : ℕ → ℕ := fun n ↦ Nat.floor ((Real.log (Real.log ((n : ℝ) + 16))) ^ 2)
  have hj_mono : Monotone j := fun m n hmn ↦ Nat.floor_mono (by
    have hm1 := one_lt_log_of_three_le (by omega : 3 ≤ m + 16); push_cast at hm1
    exact pow_le_pow_left₀ (by linarith [log_log_add_sixteen_gt_one m])
      (Real.log_le_log (zero_lt_one.trans hm1) (Real.log_le_log (by positivity) (by gcongr))) 2)
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) + 16))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hj_top : Tendsto j atTop atTop := tendsto_atTop_atTop.mpr fun N ↦
    (tendsto_atTop_atTop.mp (by simpa only [sq] using hll_top.atTop_mul_atTop₀ hll_top)
      (N : ℝ)).imp fun _ hK _ hn ↦ Nat.le_floor (hK _ hn)
  have hj_log_top :
      Tendsto (fun n : ℕ ↦ (j n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hll_gt1 := ProbabilityTheory.one_lt_log_log_of_sixteen_le hn16
    have hj_gt := (sub_le_sub_right (pow_le_pow_left₀ (by linarith)
      (Real.log_le_log (zero_lt_one.trans (one_lt_log_of_three_le (by omega)))
        (Real.log_le_log hn_pos (by linarith : (n : ℝ) ≤ (n : ℝ) + 16))) 2) 1).trans
      (Nat.sub_one_lt_floor _).le
    rw [le_div_iff₀ (zero_lt_one.trans hll_gt1)]; dsimp only [Function.comp_def]
    linarith [show (Real.log (Real.log (n : ℝ)) + (-1 : ℝ)) * Real.log (Real.log (n : ℝ)) =
      (Real.log (Real.log (n : ℝ))) ^ 2 - Real.log (Real.log (n : ℝ)) by ring]
  have hj_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((2 + 1) * j n)))
      atTop atTop := by
    have h_log_div := (isLittleO_log_rpow_rpow_atTop 1
      (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h_ll_div := (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 16, hj_top.eventually_ge_atTop 1,
      h_log_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      h_ll_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48))] with
      n hn16 hj1 hlog_lt hll_lt
    dsimp only [Function.comp_def] at hlog_lt hll_lt ⊢
    rw [Real.rpow_one] at hlog_lt; rw [Real.rpow_two, Real.rpow_one] at hll_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hj_pos : (0 : ℝ) < j n := Nat.cast_pos.mpr hj1
    have hj_le_4 : (j n : ℝ) ≤ 4 * (Real.log (Real.log (n : ℝ))) ^ 2 := (Nat.floor_le
      (sq_nonneg _)).trans ((pow_le_pow_left₀ (by linarith [log_log_add_sixteen_gt_one n])
        (log_log_add_sixteen_le_two_mul_log_log hn16) 2).trans_eq (by ring))
    have hll_le := ((div_lt_iff₀ (zero_lt_one.trans (one_lt_log_of_three_le (by omega)))).mp
      hll_lt).le
    have hlog_le := ((div_lt_one (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))).mp hlog_lt).le
    have h3j := mul_le_mul_of_nonneg_left log_two_lt_one.le (by positivity : 0 ≤ (3 : ℝ) * j n)
    have hpe : (2 : ℝ) ^ ((2 + 1) * j n) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (2 + 1) * j n = 3 * j n from rfl, ← Real.rpow_natCast,
        Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hn_pos]; push_cast
      exact Real.exp_le_exp.mpr (by rw [mul_comm _ (1 / 4 : ℝ)]; linarith)
    have hden_le : (j n : ℝ) * (2 : ℝ) ^ ((2 + 1) * j n) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (mul_le_mul (by linarith : (j n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) hpe
        (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hn_pos]; norm_num)
    exact ((eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne').mpr
      (by rw [← Real.rpow_add hn_pos]; norm_num)).trans_le
        (div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_le)
  exact (ResolutionH4_def 2 j).mpr ⟨hj_mono, hj_top, hj_ratio, hj_log_top⟩

/-- **Joint non-vacuity witness** on `d = 2`, `φ = cubicBSpline`, `C = quadCopula` (`c ≠ 1`), and
`j n = ⌊(log (log (n + 16)))²⌋`, jointly proving every hypothesis and conclusion of
`proposition1_rate`, `theorem1_interior_rate`, and `theorem1_interior_rate_sharp`. -/
theorem main_results_nonvacuous :
    let d : ℕ := 2; let φ : ℝ → ℝ := cubicBSpline; let B : ℕ := 4; let N : ℕ := 1
    let α : ℝ := 1; let δ : ℝ := 1 / 4; let C : ProbabilityTheory.MultivariateCopula d := quadCopula
    let c : (Fin d → ℝ) → ℝ := quadCopulaDensity
    let j : ℕ → ℕ := fun n ↦ Nat.floor ((Real.log (Real.log ((n : ℝ) + 16))) ^ 2)
    let Ω : Type := ℕ → Fin d → ℝ; let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ C.measure
    let X : ℕ → Ω → Fin d → ℝ := fun i ω ↦ ω i
    let F : Fin d → ℝ → ℝ := fun m t ↦ ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)) t
    IsProbabilityMeasure μ ∧ (0 < δ ∧ δ ≤ 1 / 2) ∧ WaveletH1 φ B ∧ WaveletH3 φ ∧
      HasPolyReproduction φ N ∧ ResolutionH4 d j ∧ IsCopulaDensity d C c ∧
      ContinuousOn c (unitOpenCube d) ∧ (∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M) ∧
      InBesovInfInf d N α c ∧ c ≠ 1 ∧ (∀ i, Measurable (X i)) ∧
      ProbabilityTheory.iIndepFun X μ ∧ (∀ i, μ.map (X i) = μ.map (X 0)) ∧
      (∀ m, Measurable (F m)) ∧
      (∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m))) ∧
      (∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d)) atTop (𝓝 (Real.sqrt (copulaSupNorm d c)))) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ᵐ ω ∂μ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, sSup ((fun u ↦
          |hatEstimatorZ d φ (j n) n (fun i ↦ X i ω) u - c u|) '' interiorCube d δ) ≤
            A * (Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) +
              (2 : ℝ) ^ (-((N : ℝ) + α) * (j n : ℝ))) + err n) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sSup ((fun u ↦
        |hatEstimatorZ d φ (j n) n (fun i ↦ X i ω) u - c u|) '' interiorCube d δ) ≤
          A * (Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) +
            (2 : ℝ) ^ (-((N : ℝ) + α) * (j n : ℝ)))) := by
  intro d φ B N α δ C c j Ω μ X F
  have h1 := cubicBSpline_h1; have hpoly := cubicBSpline_poly1; have h3 := hpoly.waveletH3
  have hj := resolutionH4_log_log_sq; have hc_dens := isCopulaDensity_quadCopula
  have hc_besov := quadCopulaDensity_inBesovInfInf N (by norm_num) (le_refl 1)
  have hc_ne : c ≠ 1 := fun h ↦ quadCopulaDensity_ne_one.elim fun u ⟨_, hu⟩ ↦ hu (congrFun h u)
  have hX_meas : ∀ i, Measurable (X i) := measurable_pi_apply
  have hX_indep : ProbabilityTheory.iIndepFun X μ := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ C.measure) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hX_law (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ C.measure) i).map_eq
  have hX_ident (i : ℕ) : μ.map (X i) = μ.map (X 0) := (hX_law i).trans (hX_law 0).symm
  have hF_meas (m : Fin d) : Measurable (F m) := (ProbabilityTheory.cdf _).mono.measurable
  have hF_val (m : Fin d) (t : ℝ) : F m t = max 0 (min t 1) := by
    dsimp only [F]
    rw [show (fun ω' : Ω ↦ X 0 ω' m) = (fun x : Fin d → ℝ ↦ x m) ∘ X 0 from rfl,
      ← Measure.map_map (measurable_pi_apply m) (hX_meas 0), hX_law 0, C.map_eval_measure m,
      ProbabilityTheory.cdf_unitUniformMeasure]
  have hU_law_all (i : ℕ) : μ.map (fun ω m ↦ F m (X i ω m)) = C.measure := by
    let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun x m ↦ F m (x m)
    have hΦ_meas : Measurable Φ :=
      measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp (measurable_pi_apply m)
    have hΦ_ae : Φ =ᵐ[C.measure] id := by
      filter_upwards [C.ae_mem_Ioo_measure] with x hx; ext m; have hm := hx m
      dsimp only [Φ, id_eq]; rw [hF_val m (x m), min_eq_left hm.2.le, max_eq_right hm.1.le]
    rw [show (fun ω m ↦ F m (X i ω m)) = Φ ∘ X i from rfl,
      ← Measure.map_map hΦ_meas (hX_meas i), hX_law i, Measure.map_congr hΦ_ae, Measure.map_id]
  exact ⟨inferInstance, ⟨by norm_num, by norm_num⟩, h1, h3, hpoly, hj, hc_dens,
    hc_besov.contDiffOn.continuousOn, hc_besov.bounded, hc_besov, hc_ne, hX_meas, hX_indep,
    hX_ident, hF_meas, fun _ ↦ rfl, hU_law_all,
    proposition1_rate h1 h3 hj hc_dens hc_besov.contDiffOn.continuousOn hc_besov.bounded hX_meas
      hX_indep hF_meas hU_law_all,
    theorem1_interior_rate (by norm_num) (by norm_num) h1 hpoly hj hc_dens hc_besov hX_meas
      hX_indep hX_ident (fun _ ↦ rfl) (hU_law_all 0),
    theorem1_interior_rate_sharp (le_refl 2) (by norm_num) (by norm_num) h1 hpoly hj hc_dens
      hc_besov hX_meas hX_indep hX_ident (fun _ ↦ rfl) (hU_law_all 0)⟩

end Papers.arxiv_2303_05627
