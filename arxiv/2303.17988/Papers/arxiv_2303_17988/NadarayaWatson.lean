module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Nonparametric.Regression
public import PaperLib.Statistics.Resampling.Bootstrap
public import Papers.arxiv_2303_17988.KernelAnalysis

import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nadaraya--Watson Variance, Asymptotics, Hall--Kay--Titterington Estimator, and Bootstrap

This module formalizes the Nadaraya--Watson comparison and variance results from Sections 2 and 3
of Groeneboom and Jongbloed (`arXiv:2303.17988v1`): the bridge between the scaled-kernel ratio and
`ProbabilityTheory.nadarayaWatsonEstimator`, the exact fixed-design variance `σ₀^2 * nwBetaSq`,
convergence in probability of `n^{4/5} σ₀^2 nwBetaSq` to `asympVar K (σ₀^2) (g t) c`, the
Hall--Kay--Titterington (1990) second-order difference noise variance estimator `nwVarEst` and its
shift invariance and unbiasedness for constant regression, and the Nadaraya--Watson residual
bootstrap law and Studentized pivot.

## Main declarations

- **Nadaraya--Watson bridge and fixed-design/asymptotic variance**:
  `Papers.arxiv_2303_17988.nadarayaWatsonEstimator_eq_div_scaledKernel`,
  `Papers.arxiv_2303_17988.nwBetaSq`,
  `Papers.arxiv_2303_17988.nwBetaSq_nonneg`,
  `Papers.arxiv_2303_17988.sum_nadarayaWatsonWeight_sq_eq_nwBetaSq`,
  `Papers.arxiv_2303_17988.variance_nwEstimator_fixed_design`,
  `Papers.arxiv_2303_17988.tendsto_prob_inv_mul_sum_scaledKernel`,
  `Papers.arxiv_2303_17988.tendsto_prob_h_div_n_sum_scaledKernel_sq`,
  `Papers.arxiv_2303_17988.tendsto_prob_rpow_four_fifths_mul_nwVar`.
- **Hall--Kay--Titterington (1990) difference-based variance estimator**:
  `Papers.arxiv_2303_17988.hktWeights`,
  `Papers.arxiv_2303_17988.sum_hktWeights`,
  `Papers.arxiv_2303_17988.sum_sq_hktWeights`,
  `Papers.arxiv_2303_17988.nwVarEst`,
  `Papers.arxiv_2303_17988.nwVarEst_nonneg`,
  `Papers.arxiv_2303_17988.nwVarEst_add_const`,
  `Papers.arxiv_2303_17988.integral_nwVarEst_const_regression`.
- **Nadaraya--Watson residuals, bootstrap law, and Studentized pivot**:
  `Papers.arxiv_2303_17988.nwResidual`,
  `Papers.arxiv_2303_17988.nwCenteredResidual`,
  `Papers.arxiv_2303_17988.bootstrapNWLaw`,
  `Papers.arxiv_2303_17988.nwBootstrapStudentized`.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:smoot_est}`, eq. (4) `\label{Nadaraya-Watson}`:
  `nadarayaWatsonEstimator_eq_div_scaledKernel`.
- Section `\ref{section:smoot_boot}`, eq. (16) `\label{def_var_NW_Hall}` and
  eq. (17) `\label{beta_t_Hall}`: `nwBetaSq`, `sum_nadarayaWatsonWeight_sq_eq_nwBetaSq`,
  `variance_nwEstimator_fixed_design`.
- Section `\ref{section:smoot_boot}`, eq. (18) `\label{asymp_var_NW}`:
  `tendsto_prob_inv_mul_sum_scaledKernel`, `tendsto_prob_h_div_n_sum_scaledKernel_sq`,
  `tendsto_prob_rpow_four_fifths_mul_nwVar`.
- Section `\ref{section:smoot_boot}`, eq. (15) `\label{NW_intervals0}`,
  eq. (23) `\label{sigma_NW}`, and eq. (24) `\label{intervals_NW2}`:
  `nwResidual`, `nwCenteredResidual`, `bootstrapNWLaw`, `hktWeights`, `sum_hktWeights`,
  `sum_sq_hktWeights`, `nwVarEst`, `nwVarEst_add_const`, `integral_nwVarEst_const_regression`,
  `nwBootstrapStudentized`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

section Helpers

private lemma integral_density_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {g F : ℝ → ℝ}
    (hX : Measurable X) (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u)
    (hmap : P.map X =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hF_cont : Continuous F) :
    ∫ ω, F (X ω) ∂P = ∫ u in Set.Icc (0 : ℝ) 1, F u * g u := by
  classical
  let w : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) g
  have hw_pw : w = (Set.Icc (0 : ℝ) 1).piecewise g 0 := by
    ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;> simp [w, Set.piecewise, hu]
  have hw_meas : Measurable w :=
    hw_pw ▸ hg_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hw_nn : ∀ u, 0 ≤ w u := fun u ↦ by
    dsimp only [w]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]; exact hg_nonneg u hu
    · rw [Set.indicator_of_notMem hu]
  let wNN : ℝ → ℝ≥0 := fun u ↦ Real.toNNReal (w u)
  have hwNN_meas : Measurable wNN := hw_meas.real_toNNReal
  have hwNN_coe : ∀ u, (wNN u : ℝ) = w u := fun u ↦ Real.coe_toNNReal (w u) (hw_nn u)
  have hmap' : P.map X = volume.withDensity (fun u ↦ (wNN u : ℝ≥0∞)) := by
    rw [hmap]; rfl
  have hw_int : Integrable w volume :=
    hg_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    (continuous_abs.comp hF_cont).continuousOn
  let M : ℝ := |F x₀|
  have hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, |F u| ≤ M := fun u hu ↦ hx₀ hu
  have hFw_int : Integrable (fun u ↦ wNN u • F u) volume := by
    refine (hw_int.const_mul M).mono'
      ((hwNN_meas.coe_nnreal_real.mul hF_cont.measurable)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    change ‖(wNN u : ℝ) * F u‖ ≤ M * w u
    rw [Real.norm_eq_abs, abs_mul, hwNN_coe, abs_of_nonneg (hw_nn u), mul_comm (w u)]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · exact mul_le_mul_of_nonneg_right (hM u hu) (hw_nn u)
    · simp [w, hu]
  have hF_map_int : Integrable F (P.map X) := by
    rw [hmap', integrable_withDensity_iff_integrable_smul hwNN_meas]
    exact hFw_int
  rw [← integral_map hX.aemeasurable hF_map_int.aestronglyMeasurable, hmap',
    integral_withDensity_eq_integral_smul hwNN_meas F,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change (wNN u : ℝ) * F u = Set.indicator (Set.Icc (0 : ℝ) 1) (fun u ↦ F u * g u) u
  rw [hwNN_coe]
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp [w, hu, mul_comm]
  · simp [w, hu]

private lemma measureReal_abs_sub_integral_gt_le_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |Z ω - ∫ ω', Z ω' ∂P|} ≤ Var[Z; P] / ε ^ 2 := by
  let m : ℝ := ∫ ω', Z ω' ∂P
  have hm_lp : MemLp (fun ω ↦ Z ω - m) 2 P := hZ.sub (memLp_const m)
  have hsq_int : Integrable (fun ω ↦ (Z ω - m) ^ 2) P := hm_lp.integrable_sq
  have hS : NullMeasurableSet {ω | ε < |Z ω - m|} P :=
    nullMeasurableSet_lt aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable hm_lp.aemeasurable)
  have h1 : ε ^ 2 * P.real {ω | ε < |Z ω - m|} =
      ∫ _ω in {ω | ε < |Z ω - m|}, ε ^ 2 ∂P := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ _ω in {ω | ε < |Z ω - m|}, ε ^ 2 ∂P ≤
      ∫ ω in {ω | ε < |Z ω - m|}, (Z ω - m) ^ 2 ∂P :=
    setIntegral_mono_on₀ integrableOn_const hsq_int.integrableOn hS fun ω hω ↦ by
      rw [← sq_abs (Z ω - m)]
      exact pow_le_pow_left₀ hε.le (le_of_lt hω) 2
  have h3 : ∫ ω in {ω | ε < |Z ω - m|}, (Z ω - m) ^ 2 ∂P ≤ ∫ ω, (Z ω - m) ^ 2 ∂P :=
    setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hvar : ∫ ω, (Z ω - m) ^ 2 ∂P = Var[Z; P] := (variance_eq_integral hZ.aemeasurable).symm
  rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
  linarith

private lemma tendsto_prob_iid_avg_of_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_map : ∀ i, P.map (X i) = P.map (X 0))
    {f : ℕ → ℝ → ℝ} (hf_cont : ∀ n, Continuous (f n)) (hf_bdd : ∀ n, ∃ M, ∀ u, |f n u| ≤ M)
    {L : ℝ} (hmean : Tendsto (fun n ↦ ∫ ω, f n (X 0 ω) ∂P) atTop (𝓝 L))
    (hvar_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P {ω | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f n (X i.val ω) - L|})
        atTop (𝓝 0) := by
  intro ε hε
  rw [tendsto_measure_zero_iff_tendsto_measureReal_zero]
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hmean_ev : ∀ᶠ n : ℕ in atTop, |(∫ ω, f n (X 0 ω) ∂P) - L| < ε / 2 :=
    (Metric.tendsto_nhds.mp hmean (ε / 2) (half_pos hε)).mono fun _ hn ↦ by
      simpa [Real.dist_eq] using hn
  have hbound : ∀ᶠ n : ℕ in atTop,
      P.real {ω | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f n (X i.val ω) - L|} ≤
        ((n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P) / (ε / 2) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hmean_ev] with n hn hn_mean
    obtain ⟨M, hM⟩ := hf_bdd n
    let Y : Fin n → Ω → ℝ := fun i ω ↦ f n (X i.val ω)
    have hY_lp : ∀ i : Fin n, MemLp (Y i) 2 P := fun i ↦
      MemLp.of_bound ((hf_cont n).measurable.comp (hX_meas i.val)).aestronglyMeasurable M
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hM _)
    have hY_indep : Pairwise fun i j : Fin n ↦ Y i ⟂ᵢ[P] Y j := fun i j hij ↦
      (hX_indep.indepFun (Fin.val_injective.ne hij)).comp (hf_cont n).measurable
        (hf_cont n).measurable
    let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
    let Z : Ω → ℝ := fun ω ↦ linearSmoother w (fun i ↦ Y i ω)
    have hZ_lp : MemLp Z 2 P := memLp_linearSmoother w hY_lp
    have hZ_eq : ∀ ω, Z ω = (n : ℝ)⁻¹ * ∑ i : Fin n, f n (X i.val ω) := fun ω ↦ by
      simp [Z, linearSmoother_apply, w, Y, Finset.mul_sum]
    have hZ_mean : ∫ ω, Z ω ∂P = ∫ ω, f n (X 0 ω) ∂P := by
      have h0 : ∀ i : Fin n, ∫ ω, Y i ω ∂P = ∫ ω, f n (X 0 ω) ∂P := fun i ↦ by
        have hint : Integrable (f n) (P.map (X 0)) :=
          Integrable.of_bound (hf_cont n).aestronglyMeasurable M
            (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hM u)
        dsimp only [Y]
        rw [← integral_map (hX_meas i.val).aemeasurable
              ((hX_map i.val).symm ▸ hint.aestronglyMeasurable),
          hX_map i.val,
          integral_map (hX_meas 0).aemeasurable hint.aestronglyMeasurable]
      rw [show Z = fun ω ↦ linearSmoother w (fun i ↦ Y i ω) from rfl,
        integral_linearSmoother w (fun i ↦ (hY_lp i).integrable one_le_two)]
      simp_rw [h0, w, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hne]
    have hY_var : ∀ i : Fin n, Var[Y i; P] ≤ ∫ ω, f n (X 0 ω) ^ 2 ∂P := fun i ↦ by
      have h2 : ∫ ω, Y i ω ^ 2 ∂P = ∫ ω, f n (X 0 ω) ^ 2 ∂P := by
        have hsq_cont : Continuous (fun u ↦ f n u ^ 2) := (hf_cont n).pow 2
        have hsq_int : Integrable (fun u ↦ f n u ^ 2) (P.map (X 0)) :=
          Integrable.of_bound hsq_cont.aestronglyMeasurable (M ^ 2)
            (ae_of_all _ fun u ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hM u) 2)
        dsimp only [Y]
        calc ∫ ω, f n (X i.val ω) ^ 2 ∂P
            = ∫ u, f n u ^ 2 ∂(P.map (X i.val)) :=
              (integral_map (hX_meas i.val).aemeasurable
                ((hX_map i.val).symm ▸ hsq_int.aestronglyMeasurable)).symm
          _ = ∫ u, f n u ^ 2 ∂(P.map (X 0)) := by rw [hX_map i.val]
          _ = ∫ ω, f n (X 0 ω) ^ 2 ∂P :=
              integral_map (hX_meas 0).aemeasurable hsq_int.aestronglyMeasurable
      have hvs := variance_eq_sub (hY_lp i)
      simp only [Pi.pow_apply] at hvs
      linarith [sq_nonneg (∫ ω, Y i ω ∂P)]
    have hZ_var : Var[Z; P] ≤ (n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P := by
      rw [show Z = fun ω ↦ linearSmoother w (fun i ↦ Y i ω) from rfl,
        variance_linearSmoother w hY_indep hY_lp]
      calc ∑ i : Fin n, w i ^ 2 * Var[Y i; P]
          ≤ ∑ _i : Fin n, (n : ℝ)⁻¹ ^ 2 * ∫ ω, f n (X 0 ω) ^ 2 ∂P :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hY_var i) (sq_nonneg _)
        _ = (n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            field_simp [hne]
    have hsub : {ω | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f n (X i.val ω) - L|} ⊆
        {ω | ε / 2 < |Z ω - ∫ ω', Z ω' ∂P|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← hZ_eq ω] at hω
      have htri : |Z ω - L| ≤ |Z ω - ∫ ω', Z ω' ∂P| + |(∫ ω', Z ω' ∂P) - L| := by
        rw [show Z ω - L = (Z ω - ∫ ω', Z ω' ∂P) + ((∫ ω', Z ω' ∂P) - L) by ring]
        exact abs_add_le _ _
      rw [hZ_mean] at htri ⊢
      linarith
    exact ((measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_abs_sub_integral_gt_le_variance hZ_lp (half_pos hε))).trans
      (div_le_div_of_nonneg_right hZ_var (by positivity))
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P) / (ε / 2) ^ 2)
      atTop (𝓝 0) := by
    simpa using hvar_lim.div_const ((ε / 2) ^ 2)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim_rhs

end Helpers

/-! ### Nadaraya--Watson Bridge, Conditional and Asymptotic Variance, and HKT Estimator -/

section NadarayaWatsonAndHKT

variable {n : ℕ}

private lemma kernel_dist_div_eq {K : ℝ → ℝ} (hK_symm : ∀ u, K (-u) = K u) (h t u : ℝ) :
    K (dist t u / h) = K ((t - u) / h) := by
  rw [Real.dist_eq]
  rcases le_total 0 (t - u) with hnn | hnp
  · rw [abs_of_nonneg hnn]
  · rw [abs_of_nonpos hnp, neg_div, hK_symm]

private lemma sum_scaledKernel_eq_inv_mul_nwDenom {K : ℝ → ℝ} (hK_symm : ∀ u, K (-u) = K u)
    (h : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    ∑ i : Fin n, scaledKernel K h (t - x i) = h⁻¹ * nadarayaWatsonDenom K h x t := by
  rw [nadarayaWatsonDenom_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [scaledKernel_apply, kernel_dist_div_eq hK_symm]

/-- Bridge between the scaled-kernel ratio (`SLSE.tex` eq. (4) `\label{Nadaraya-Watson}`) and
`ProbabilityTheory.nadarayaWatsonEstimator` for any symmetric kernel $K$ and $h > 0$. -/
theorem nadarayaWatsonEstimator_eq_div_scaledKernel {K : ℝ → ℝ} (hK_symm : ∀ u, K (-u) = K u)
    {h : ℝ} (hh : 0 < h) {x : Fin n → ℝ} (y : Fin n → ℝ) {t : ℝ}
    (hne : ∑ i : Fin n, scaledKernel K h (t - x i) ≠ 0) :
    (∑ i : Fin n, y i * scaledKernel K h (t - x i)) /
        (∑ i : Fin n, scaledKernel K h (t - x i)) =
      nadarayaWatsonEstimator K h x y t := by
  have hden : nadarayaWatsonDenom K h x t ≠ 0 := fun h0 ↦ hne (by
    rw [sum_scaledKernel_eq_inv_mul_nwDenom hK_symm, h0, mul_zero])
  rw [nadarayaWatsonEstimator_of_denom_ne_zero y hden,
    sum_scaledKernel_eq_inv_mul_nwDenom hK_symm]
  have hnum : ∑ i : Fin n, y i * scaledKernel K h (t - x i) =
      h⁻¹ * ∑ i : Fin n, K (dist t (x i) / h) * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [scaledKernel_apply, kernel_dist_div_eq hK_symm]; ring
  rw [hnum, mul_div_mul_left _ _ (inv_ne_zero hh.ne')]

/-- Conditional variance weight factor $\beta_t^2 = \frac{\sum_{i=1}^n K_h(t - x_i)^2}
{(\sum_{i=1}^n K_h(t - x_i))^2}$ for the Nadaraya--Watson estimator (`SLSE.tex` eq. (17)
`\label{beta_t_Hall}`). -/
noncomputable def nwBetaSq (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin n, scaledKernel K h (t - x i) ^ 2) /
    (∑ i : Fin n, scaledKernel K h (t - x i)) ^ 2

/-- Unfolding lemma for `nwBetaSq`. -/
lemma nwBetaSq_def (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) :
    nwBetaSq K h x = fun t ↦ (∑ i : Fin n, scaledKernel K h (t - x i) ^ 2) /
      (∑ i : Fin n, scaledKernel K h (t - x i)) ^ 2 := rfl

/-- Pointwise evaluation of `nwBetaSq`. -/
@[simp, grind =]
lemma nwBetaSq_apply (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    nwBetaSq K h x t = (∑ i : Fin n, scaledKernel K h (t - x i) ^ 2) /
      (∑ i : Fin n, scaledKernel K h (t - x i)) ^ 2 := rfl

/-- Nonnegativity of `nwBetaSq`. -/
theorem nwBetaSq_nonneg (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ nwBetaSq K h x t :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Exact identity relating squared `nadarayaWatsonWeight`s to `nwBetaSq`. -/
theorem sum_nadarayaWatsonWeight_sq_eq_nwBetaSq {K : ℝ → ℝ} (hK_symm : ∀ u, K (-u) = K u)
    {h : ℝ} (hh : 0 < h) {x : Fin n → ℝ} {t : ℝ}
    (hne : ∑ i : Fin n, scaledKernel K h (t - x i) ≠ 0) :
    ∑ i : Fin n, nadarayaWatsonWeight K h x t i ^ 2 = nwBetaSq K h x t := by
  have hden : nadarayaWatsonDenom K h x t ≠ 0 := fun h0 ↦ hne (by
    rw [sum_scaledKernel_eq_inv_mul_nwDenom hK_symm, h0, mul_zero])
  rw [nwBetaSq_apply, sum_scaledKernel_eq_inv_mul_nwDenom hK_symm, mul_pow]
  have hnum : ∑ i : Fin n, scaledKernel K h (t - x i) ^ 2 =
      h⁻¹ ^ 2 * ∑ i : Fin n, K (dist t (x i) / h) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [scaledKernel_apply, mul_pow, kernel_dist_div_eq hK_symm]
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hh.ne')), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [nadarayaWatsonWeight_of_ne_zero hden, div_pow]

/-- Exact fixed-design variance of the Nadaraya--Watson estimator (`SLSE.tex` eq. (16)
`\label{def_var_NW_Hall}`): for pairwise independent $L^2(P)$ errors $\varepsilon_i$ with common
variance $\sigma_0^2$ and nonzero kernel denominator,
$\mathrm{Var}[\tilde{f}_{nh}^{NW}(t)] = \sigma_0^2 \beta_t^2$. -/
theorem variance_nwEstimator_fixed_design {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℝ → ℝ} (hK_symm : ∀ u, K (-u) = K u)
    {h σ₀ : ℝ} (hh : 0 < h) (f₀ : ℝ → ℝ) {x : Fin n → ℝ} {t : ℝ}
    (hne : ∑ i : Fin n, scaledKernel K h (t - x i) ≠ 0)
    {ε : Fin n → Ω → ℝ} (hindep : Pairwise fun i j ↦ ε i ⟂ᵢ[P] ε j)
    (hε_lp : ∀ i, MemLp (ε i) 2 P) (hε_var : ∀ i, Var[ε i; P] = σ₀ ^ 2) :
    Var[fun ω ↦ nadarayaWatsonEstimator K h x (fun i ↦ f₀ (x i) + ε i ω) t; P] =
      σ₀ ^ 2 * nwBetaSq K h x t := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ f₀ (x i) + ε i ω
  have hY_indep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j := fun i j hij ↦
    (hindep hij).comp (measurable_const.add measurable_id) (measurable_const.add measurable_id)
  have hY_lp : ∀ i, MemLp (Y i) 2 P := fun i ↦ (memLp_const (f₀ (x i))).add (hε_lp i)
  have hY_var : ∀ i, Var[Y i; P] = σ₀ ^ 2 := fun i ↦ by
    have hshift : Y i = fun ω ↦ ε i ω + f₀ (x i) := funext fun ω ↦ add_comm _ _
    rw [hshift, variance_add_const (hε_lp i).aestronglyMeasurable, hε_var i]
  change Var[fun ω ↦ linearSmoother (nadarayaWatsonWeight K h x t) (fun i ↦ Y i ω); P] = _
  rw [variance_linearSmoother (nadarayaWatsonWeight K h x t) hY_indep hY_lp]
  simp_rw [hY_var, ← Finset.sum_mul, sum_nadarayaWatsonWeight_sq_eq_nwBetaSq hK_symm hh hne]; ring

/-- Convergence in probability of the empirical kernel density estimator
$n^{-1} \sum_{i=1}^n K_{h_n}(t - X_i) \to_p g(t)$ (`SLSE.tex`, display before eq. (18)). -/
theorem tendsto_prob_inv_mul_sum_scaledKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦
        P {ω | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel K (h n) (t - X i.val ω) - g t|})
        atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound
  let f : ℕ → ℝ → ℝ := fun n u ↦ scaledKernel K (h n) (t - u)
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦
    continuous_const.mul (hK.continuous.comp ((continuous_const.sub continuous_id).div_const _))
  have hf_bdd : ∀ n, ∃ M, ∀ u, |f n u| ≤ M := fun n ↦ ⟨|(h n)⁻¹| * M₀, fun u ↦ by
    dsimp only [f]; rw [scaledKernel_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM₀ _) (abs_nonneg _)⟩
  have hmean : Tendsto (fun n ↦ ∫ ω, f n (X 0 ω) ∂P) atTop (𝓝 (g t)) := by
    refine (tendsto_integral_scaledKernel_mul_density hK ht hg_cont hh_pos hh_zero).congr fun n ↦ ?_
    exact (integral_density_Icc (hX_meas 0) hg_cont (fun u hu ↦ (hg_pos u hu).le) (hX_map 0)
      (hf_cont n)).symm
  have hsq_lim : Tendsto (fun n ↦ h n * ∫ ω, f n (X 0 ω) ^ 2 ∂P) atTop (𝓝 (g t * ∫ u, K u ^ 2)) :=
    (tendsto_mul_integral_scaledKernel_sq_mul_density hK ht hg_cont hh_pos hh_zero).congr
      fun n ↦ by
        have hf2_cont : Continuous (fun u ↦ f n u ^ 2) := (hf_cont n).pow 2
        have hint := integral_density_Icc (hX_meas 0) hg_cont (fun u hu ↦ (hg_pos u hu).le)
          (hX_map 0) hf2_cont
        dsimp only [f] at hint
        rw [← hint]
  have hvar_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    have hinv_nh : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnh_top
    have hprod := hinv_nh.mul hsq_lim
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hh_pos] with n hn0 hn_pos
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    field_simp [hn_ne, hn_pos.ne']
  exact tendsto_prob_iid_avg_of_second_moment hX_meas hX_indep
    (fun i ↦ (hX_map i).trans (hX_map 0).symm) hf_cont hf_bdd hmean hvar_lim

/-- Convergence in probability of the normalized squared-kernel average
$(h_n / n) \sum_{i=1}^n K_{h_n}(t - X_i)^2 \to_p g(t) \int K(u)^2\,\mathrm{d}u$ (`SLSE.tex`,
second display before eq. (18)). -/
theorem tendsto_prob_h_div_n_sum_scaledKernel_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P {ω | ε < |(n : ℝ)⁻¹ *
          ∑ i : Fin n, (h n * scaledKernel K (h n) (t - X i.val ω) ^ 2) -
          g t * ∫ u, K u ^ 2|}) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  let f : ℕ → ℝ → ℝ := fun n u ↦ h n * scaledKernel K (h n) (t - u) ^ 2
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦
    continuous_const.mul ((continuous_const.mul (hK.continuous.comp
      ((continuous_const.sub continuous_id).div_const _))).pow 2)
  have hf_bdd : ∀ n, ∃ M, ∀ u, |f n u| ≤ M := fun n ↦
    ⟨|h n| * ((h n)⁻¹ ^ 2 * M₀ ^ 2), fun u ↦ by
      dsimp only [f]; rw [abs_mul, scaledKernel_apply, mul_pow, abs_mul, abs_pow, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hM₀ _) 2) (sq_nonneg _)) (abs_nonneg _)⟩
  have hmean : Tendsto (fun n ↦ ∫ ω, f n (X 0 ω) ∂P) atTop (𝓝 (g t * ∫ u, K u ^ 2)) := by
    refine (tendsto_mul_integral_scaledKernel_sq_mul_density hK ht hg_cont hh_pos hh_zero).congr
      fun n ↦ ?_
    rw [integral_density_Icc (hX_meas 0) hg_cont (fun u hu ↦ (hg_pos u hu).le) (hX_map 0)
      (hf_cont n)]
    dsimp only [f]
    simp_rw [mul_assoc]
    rw [← integral_const_mul]
  have hvar_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    have hpt_bd : ∀ᶠ n : ℕ in atTop,
        0 ≤ (n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P ∧
        (n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P ≤
          (M₀ ^ 2 / ((n : ℝ) * h n)) * (h n * ∫ ω, scaledKernel K (h n) (t - X 0 ω) ^ 2 ∂P) := by
      filter_upwards [eventually_gt_atTop 0, hh_pos] with n hn0 hn_pos
      have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hK_cont : Continuous (fun u ↦ scaledKernel K (h n) (t - u) ^ 2) :=
        (continuous_const.mul (hK.continuous.comp
          ((continuous_const.sub continuous_id).div_const _))).pow 2
      have hsq_cont : Continuous (fun u ↦ f n u ^ 2) := (hf_cont n).pow 2
      have h_int_K : Integrable (fun u ↦ scaledKernel K (h n) (t - u) ^ 2) (P.map (X 0)) :=
        Integrable.of_bound hK_cont.aestronglyMeasurable ((h n)⁻¹ ^ 2 * M₀ ^ 2)
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), scaledKernel_apply, mul_pow,
              ← sq_abs ((h n)⁻¹), abs_of_pos (inv_pos.mpr hn_pos), ← sq_abs (K _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM₀ _) 2)
              (sq_nonneg _))
      have h_int_f2 : Integrable (fun u ↦ f n u ^ 2) (P.map (X 0)) :=
        Integrable.of_bound hsq_cont.aestronglyMeasurable ((h n * ((h n)⁻¹ ^ 2 * M₀ ^ 2)) ^ 2)
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            dsimp only [f]; rw [abs_mul, abs_of_pos hn_pos, scaledKernel_apply, mul_pow,
              abs_mul, abs_pow, abs_pow, abs_of_pos (inv_pos.mpr hn_pos)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hM₀ _) 2) (by positivity)) hn_pos.le)
      have h_mono : ∫ ω, f n (X 0 ω) ^ 2 ∂P ≤
          (M₀ ^ 2 / h n) * (h n * ∫ ω, scaledKernel K (h n) (t - X 0 ω) ^ 2 ∂P) := by
        calc ∫ ω, f n (X 0 ω) ^ 2 ∂P
            = ∫ u, f n u ^ 2 ∂(P.map (X 0)) :=
              (integral_map (hX_meas 0).aemeasurable h_int_f2.aestronglyMeasurable).symm
          _ ≤ ∫ u, (M₀ ^ 2 / h n) * (h n * scaledKernel K (h n) (t - u) ^ 2) ∂(P.map (X 0)) := by
              refine integral_mono h_int_f2 (((h_int_K.const_mul (h n)).const_mul (M₀ ^ 2 / h n)))
                fun u ↦ ?_
              dsimp only [f]
              have hbd : h n * scaledKernel K (h n) (t - u) ^ 2 ≤ M₀ ^ 2 / h n := by
                rw [scaledKernel_apply, mul_pow]
                have hsq : K ((t - u) / h n) ^ 2 ≤ M₀ ^ 2 := by
                  rw [← sq_abs (K _)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ _) 2
                calc h n * ((h n)⁻¹ ^ 2 * K ((t - u) / h n) ^ 2)
                    ≤ h n * ((h n)⁻¹ ^ 2 * M₀ ^ 2) := by gcongr
                  _ = M₀ ^ 2 / h n := by field_simp [hn_pos.ne']
              rw [sq]
              exact mul_le_mul_of_nonneg_right hbd (by positivity)
          _ = (M₀ ^ 2 / h n) * (h n * ∫ ω, scaledKernel K (h n) (t - X 0 ω) ^ 2 ∂P) := by
              rw [integral_const_mul, integral_const_mul,
                integral_map (hX_meas 0).aemeasurable h_int_K.aestronglyMeasurable]
      refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos_r.le) (integral_nonneg fun _ ↦ sq_nonneg _), ?_⟩
      calc (n : ℝ)⁻¹ * ∫ ω, f n (X 0 ω) ^ 2 ∂P
          ≤ (n : ℝ)⁻¹ * ((M₀ ^ 2 / h n) * (h n * ∫ ω, scaledKernel K (h n) (t - X 0 ω) ^ 2 ∂P)) :=
            mul_le_mul_of_nonneg_left h_mono (inv_nonneg.mpr hn_pos_r.le)
        _ = (M₀ ^ 2 / ((n : ℝ) * h n)) * (h n * ∫ ω, scaledKernel K (h n) (t - X 0 ω) ^ 2 ∂P) := by
            field_simp [hn_pos_r.ne', hn_pos.ne']
    have hmean2 : Tendsto (fun n ↦ h n * ∫ ω, scaledKernel K (h n) (t - X 0 ω) ^ 2 ∂P) atTop
        (𝓝 (g t * ∫ u, K u ^ 2)) := by
      refine (tendsto_mul_integral_scaledKernel_sq_mul_density hK ht hg_cont hh_pos hh_zero).congr
        fun n ↦ ?_
      have hk_cont : Continuous (fun u ↦ scaledKernel K (h n) (t - u) ^ 2) :=
        (continuous_const.mul (hK.continuous.comp
          ((continuous_const.sub continuous_id).div_const _))).pow 2
      rw [← integral_density_Icc (hX_meas 0) hg_cont (fun u hu ↦ (hg_pos u hu).le) (hX_map 0)
        hk_cont]
    have hrhs : Tendsto (fun n : ℕ ↦ (M₀ ^ 2 / ((n : ℝ) * h n)) *
        (h n * ∫ ω, scaledKernel K (h n) (t - X 0 ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ M₀ ^ 2 / ((n : ℝ) * h n)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop hnh_top
      simpa using hdiv0.mul hmean2
    exact squeeze_zero' (hpt_bd.mono fun _ h ↦ h.1) (hpt_bd.mono fun _ h ↦ h.2) hrhs
  exact tendsto_prob_iid_avg_of_second_moment hX_meas hX_indep
    (fun i ↦ (hX_map i).trans (hX_map 0).symm) hf_cont hf_bdd hmean hvar_lim

/-- Asymptotic Nadaraya--Watson variance limit (`SLSE.tex` eq. (18) `\label{asymp_var_NW}`):
for i.i.d. covariates with continuous strictly positive density $g$ on $[0, 1]$, interior point
$t \in (0, 1)$, and $h_n \sim c n^{-1/5}$ ($c > 0$),
$n^{4/5} \sigma_0^2 \beta_t^2(X_1, \dots, X_n) \to_p
\frac{\sigma_0^2}{c g(t)} \int_{\mathbb{R}} K(u)^2\,\mathrm{d}u =
\mathrm{asympVar}\;K\;(\sigma_0^2)\;g(t)\;c$. -/
theorem tendsto_prob_rpow_four_fifths_mul_nwVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    {t c σ₀ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {h : ℕ → ℝ}
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P {ω | ε < |(n : ℝ) ^ (4 / 5 : ℝ) *
          (σ₀ ^ 2 * nwBetaSq K (h n) (fun i : Fin n ↦ X i.val ω) t) -
          asympVar K (σ₀ ^ 2) (g t) c|}) atTop (𝓝 0) := by
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ ↦ (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) *
        (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 (1 * (c * 0))) :=
      hh_asymp.mul (tendsto_const_nhds.mul hrpow_zero)
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hden : c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact div_mul_cancel₀ _ hden
  have hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop := by
    have hpow45 : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (4 / 5 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc
    have hmul := hh_asymp.pos_mul_atTop zero_lt_one hpow45
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hrw : (n : ℝ) ^ (-(1 / 5 : ℝ)) = ((n : ℝ) ^ (4 / 5 : ℝ)) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
    rw [hrw]
    have h45 : (n : ℝ) ^ (4 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hc.ne', hn_pos.ne', h45]
  have hden := tendsto_prob_inv_mul_sum_scaledKernel hK hX_meas hX_indep hg_cont hg_pos hX_map ht
    hh_pos hh_zero hnh_top
  have hnum := tendsto_prob_h_div_n_sum_scaledKernel_sq hK hX_meas hX_indep hg_cont hg_pos hX_map
    ht hh_pos hh_zero hnh_top
  have hden_sq := tendsto_prob_mul hden hden
  have hgt_pos : 0 < g t := hg_pos t ⟨ht.1.le, ht.2.le⟩
  have hquot := tendsto_prob_div (mul_ne_zero hgt_pos.ne' hgt_pos.ne') hnum hden_sq
  have hnh_ratio : ∀ᶠ n : ℕ in atTop, ∀ ω : Ω,
      ((n : ℝ) * h n) * nwBetaSq K (h n) (fun i : Fin n ↦ X i.val ω) t =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, h n * scaledKernel K (h n) (t - X i.val ω) ^ 2) /
          (((n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel K (h n) (t - X i.val ω)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel K (h n) (t - X i.val ω))) := by
    filter_upwards [eventually_gt_atTop 0, hh_pos] with n hn0 hn_pos ω
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [nwBetaSq_apply, ← Finset.mul_sum]
    by_cases hs : ∑ i : Fin n, scaledKernel K (h n) (t - X i.val ω) = 0
    · simp only [hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, mul_zero]
    · field_simp [hn_ne, hn_pos.ne', hs]
  have hnh_prob : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P {ω | ε <
      |((n : ℝ) * h n) * nwBetaSq K (h n) (fun i : Fin n ↦ X i.val ω) t -
        (g t * ∫ u, K u ^ 2) / (g t * g t)|}) atTop (𝓝 0) := fun ε hε ↦
    (hquot ε hε).congr' (hnh_ratio.mono fun n hn ↦ by
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]; rw [hn ω])
  have hfac_lim : Tendsto (fun n : ℕ ↦ σ₀ ^ 2 / (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) / c)
      atTop (𝓝 (σ₀ ^ 2 / c)) := by
    simpa [div_one] using ((tendsto_const_nhds (x := σ₀ ^ 2)).div hh_asymp one_ne_zero).div_const c
  have hscale_prob : ∀ ε > 0, Tendsto (fun n ↦ P {ω : Ω | ε <
      |(σ₀ ^ 2 / (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) / c) - σ₀ ^ 2 / c|}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr' <|
      (Metric.tendsto_nhds.mp hfac_lim ε hε).mono fun n hn ↦ by
        have hlt : ¬ ε < |σ₀ ^ 2 / (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) / c - σ₀ ^ 2 / c| :=
          not_lt.mpr (by simpa [Real.dist_eq] using hn.le)
        have hemp : {ω : Ω | ε <
            |σ₀ ^ 2 / (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) / c - σ₀ ^ 2 / c|} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ ↦ hlt
        change (0 : ℝ≥0∞) = P {ω : Ω | ε <
            |σ₀ ^ 2 / (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) / c - σ₀ ^ 2 / c|}
        rw [hemp, measure_empty]
  have hprod := tendsto_prob_mul hscale_prob hnh_prob
  intro ε hε
  refine (hprod ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hh_pos] with n hn0 hn_pos
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have h45 : (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    calc (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + -(1 / 5 : ℝ)) := by norm_num
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_add hn_pos_r 1 _
      _ = (n : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [Real.rpow_one]
  have hnr : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos_r _).ne'
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, asympVar_eq]
  have hL : σ₀ ^ 2 / (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) / c *
      (((n : ℝ) * h n) * nwBetaSq K (h n) (fun i : Fin n ↦ X i.val ω) t) =
      (n : ℝ) ^ (4 / 5 : ℝ) * (σ₀ ^ 2 * nwBetaSq K (h n) (fun i : Fin n ↦ X i.val ω) t) := by
    rw [h45]; field_simp [hc.ne', hnr, hn_pos_r.ne', hn_pos.ne']
  have hR : σ₀ ^ 2 / c * ((g t * ∫ u, K u ^ 2) / (g t * g t)) =
      σ₀ ^ 2 / (c * g t) * ∫ u, K u ^ 2 := by
    field_simp [hc.ne', hgt_pos.ne']
  rw [hL, hR]

/-- Hall--Kay--Titterington (1990) second-order difference weights
$(d_0, d_1, d_2) = (\tfrac{1}{4}(\sqrt{5} + 1), -\tfrac{1}{2}, -\tfrac{1}{4}(\sqrt{5} - 1))$
(`SLSE.tex` eq. (23) `\label{sigma_NW}`). -/
noncomputable def hktWeights : Fin 3 → ℝ :=
  ![(Real.sqrt 5 + 1) / 4, -(1 / 2 : ℝ), -((Real.sqrt 5 - 1) / 4)]

/-- Unfolding lemma for `hktWeights`. -/
lemma hktWeights_def :
    hktWeights = ![(Real.sqrt 5 + 1) / 4, -(1 / 2 : ℝ), -((Real.sqrt 5 - 1) / 4)] := rfl

/-- First Hall--Kay--Titterington weight $d_0 = (\sqrt{5} + 1) / 4$. -/
@[simp, grind =] lemma hktWeights_zero : hktWeights 0 = (Real.sqrt 5 + 1) / 4 := rfl

/-- Second Hall--Kay--Titterington weight $d_1 = -1/2$. -/
@[simp, grind =] lemma hktWeights_one : hktWeights 1 = -(1 / 2 : ℝ) := rfl

/-- Third Hall--Kay--Titterington weight $d_2 = -(\sqrt{5} - 1) / 4$. -/
@[simp, grind =] lemma hktWeights_two : hktWeights 2 = -((Real.sqrt 5 - 1) / 4) := rfl

/-- The Hall--Kay--Titterington weights sum to $0$: $d_0 + d_1 + d_2 = 0$. -/
theorem sum_hktWeights : hktWeights 0 + hktWeights 1 + hktWeights 2 = 0 := by
  simp only [hktWeights_zero, hktWeights_one, hktWeights_two]; ring

/-- The Hall--Kay--Titterington weights have unit $\ell^2$ norm: $d_0^2 + d_1^2 + d_2^2 = 1$. -/
theorem sum_sq_hktWeights : hktWeights 0 ^ 2 + hktWeights 1 ^ 2 + hktWeights 2 ^ 2 = 1 := by
  simp only [hktWeights_zero, hktWeights_one, hktWeights_two]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith

/-- Hall--Kay--Titterington difference-based noise variance estimator
$(\hat{\sigma}_n^{NW})^2 = (n - 2)^{-1} \sum_{i = 0}^{n - 3}
(d_0 y_i + d_1 y_{i+1} + d_2 y_{i+2})^2$ (`SLSE.tex` eq. (23) `\label{sigma_NW}`). -/
noncomputable def nwVarEst (y : Fin n → ℝ) : ℝ :=
  ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 2),
    (hktWeights 0 * y ⟨i.val, by omega⟩ +
      hktWeights 1 * y ⟨i.val + 1, by omega⟩ +
      hktWeights 2 * y ⟨i.val + 2, by omega⟩) ^ 2

/-- Unfolding lemma for `nwVarEst`. -/
lemma nwVarEst_def :
    nwVarEst (n := n) = fun y ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 2),
      (hktWeights 0 * y ⟨i.val, by omega⟩ +
        hktWeights 1 * y ⟨i.val + 1, by omega⟩ +
        hktWeights 2 * y ⟨i.val + 2, by omega⟩) ^ 2 := rfl

/-- Pointwise evaluation of `nwVarEst`. -/
@[simp, grind =]
lemma nwVarEst_apply (y : Fin n → ℝ) :
    nwVarEst y = ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 2),
      (hktWeights 0 * y ⟨i.val, by omega⟩ +
        hktWeights 1 * y ⟨i.val + 1, by omega⟩ +
        hktWeights 2 * y ⟨i.val + 2, by omega⟩) ^ 2 := rfl

/-- Nonnegativity of `nwVarEst`. -/
theorem nwVarEst_nonneg (y : Fin n → ℝ) : 0 ≤ nwVarEst y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Shift invariance of `nwVarEst`: adding any constant $c$ to all observations leaves
`nwVarEst` unchanged. -/
theorem nwVarEst_add_const (y : Fin n → ℝ) (c : ℝ) :
    nwVarEst (fun i ↦ y i + c) = nwVarEst y := by
  simp only [nwVarEst_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : hktWeights 0 * (y ⟨i.val, by omega⟩ + c) +
      hktWeights 1 * (y ⟨i.val + 1, by omega⟩ + c) +
      hktWeights 2 * (y ⟨i.val + 2, by omega⟩ + c) =
      hktWeights 0 * y ⟨i.val, by omega⟩ + hktWeights 1 * y ⟨i.val + 1, by omega⟩ +
      hktWeights 2 * y ⟨i.val + 2, by omega⟩ +
      (hktWeights 0 + hktWeights 1 + hktWeights 2) * c := by ring
  rw [hlin, sum_hktWeights, zero_mul, add_zero]

/-- Exact unbiasedness of the Hall--Kay--Titterington estimator `nwVarEst` under constant
regression $f_0 \equiv c$ and pairwise independent mean-$0$ errors $\varepsilon_i$ with common
variance $\sigma_0^2$ when $n \ge 3$. -/
theorem integral_nwVarEst_const_regression {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hn : 3 ≤ n) (c σ₀ : ℝ) {ε : Fin n → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ ε i ⟂ᵢ[P] ε j) (hε_lp : ∀ i, MemLp (ε i) 2 P)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0) (hε_var : ∀ i, Var[ε i; P] = σ₀ ^ 2) :
    ∫ ω, nwVarEst (fun i ↦ c + ε i ω) ∂P = σ₀ ^ 2 := by
  have hshift : (fun ω ↦ nwVarEst (fun i ↦ c + ε i ω)) = fun ω ↦ nwVarEst (fun i ↦ ε i ω) := by
    funext ω; rw [show (fun i ↦ c + ε i ω) = fun i ↦ ε i ω + c from funext fun _ ↦ add_comm _ _,
      nwVarEst_add_const]
  rw [hshift]
  let idx : Fin (n - 2) → Fin 3 → Fin n := fun i j ↦ ⟨i.val + j.val, by omega⟩
  have hterm_eq : ∀ (i : Fin (n - 2)) (ω : Ω),
      (hktWeights 0 * ε ⟨i.val, by omega⟩ ω + hktWeights 1 * ε ⟨i.val + 1, by omega⟩ ω +
        hktWeights 2 * ε ⟨i.val + 2, by omega⟩ ω) ^ 2 =
      (linearSmoother hktWeights (fun j : Fin 3 ↦ ε (idx i j) ω) - 0) ^ 2 := fun i ω ↦ by
    simp only [linearSmoother_apply, Fin.sum_univ_three, sub_zero, idx]; rfl
  have hterm_int : ∀ i : Fin (n - 2),
      Integrable (fun ω ↦ (linearSmoother hktWeights (fun j : Fin 3 ↦ ε (idx i j) ω) - 0) ^ 2) P :=
    fun i ↦ integrable_linearSmoother_sub_sq hktWeights (fun j ↦ hε_lp (idx i j)) 0
  have hterm_val : ∀ i : Fin (n - 2),
      ∫ ω, (linearSmoother hktWeights (fun j : Fin 3 ↦ ε (idx i j) ω) - 0) ^ 2 ∂P = σ₀ ^ 2 := by
    intro i
    have hind3 : Pairwise fun j₁ j₂ : Fin 3 ↦ ε (idx i j₁) ⟂ᵢ[P] ε (idx i j₂) :=
      fun j₁ j₂ hne ↦ hindep fun heq ↦ hne (Fin.ext (by
        have hval := congrArg Fin.val heq; dsimp [idx] at hval; omega))
    rw [integral_linearSmoother_sub_sq (α := ℝ) (fun _ : Fin 3 ↦ (0 : ℝ)) hktWeights
      (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ) hind3 (fun j ↦ hε_lp (idx i j)) (fun j ↦ hε_mean (idx i j))]
    simp only [mul_zero, Finset.sum_const_zero, sub_self, zero_pow two_ne_zero, zero_add,
      Fin.sum_univ_three, hε_var]
    calc hktWeights 0 ^ 2 * σ₀ ^ 2 + hktWeights 1 ^ 2 * σ₀ ^ 2 + hktWeights 2 ^ 2 * σ₀ ^ 2
        = (hktWeights 0 ^ 2 + hktWeights 1 ^ 2 + hktWeights 2 ^ 2) * σ₀ ^ 2 := by ring
      _ = σ₀ ^ 2 := by rw [sum_sq_hktWeights, one_mul]
  have hrew : (fun ω ↦ nwVarEst (fun i ↦ ε i ω)) =
      fun ω ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 2),
        (linearSmoother hktWeights (fun j : Fin 3 ↦ ε (idx i j) ω) - 0) ^ 2 := by
    funext ω; rw [nwVarEst_apply]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hterm_eq i ω
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

/-- Nadaraya--Watson oversmoothed residual $E_i^{NW} = y_i - \tilde{f}_{nh_0}^{NW}(x_i)$
(`SLSE.tex` Section 3). -/
noncomputable def nwResidual (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  y i - nadarayaWatsonEstimator K h₀ x y (x i)

/-- Unfolding lemma for `nwResidual`. -/
lemma nwResidual_def (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) :
    nwResidual K h₀ x y = fun i ↦ y i - nadarayaWatsonEstimator K h₀ x y (x i) := rfl

/-- Pointwise evaluation of `nwResidual`. -/
@[simp, grind =]
lemma nwResidual_apply (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    nwResidual K h₀ x y i = y i - nadarayaWatsonEstimator K h₀ x y (x i) := rfl

/-- Centered Nadaraya--Watson residual $\tilde{E}_i^{NW} = E_i^{NW} - \bar{E}^{NW}$
(`SLSE.tex` Section 3). -/
noncomputable def nwCenteredResidual (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  nwResidual K h₀ x y i - (n : ℝ)⁻¹ * ∑ j : Fin n, nwResidual K h₀ x y j

/-- Unfolding lemma for `nwCenteredResidual`. -/
lemma nwCenteredResidual_def (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) :
    nwCenteredResidual K h₀ x y = fun i ↦
      nwResidual K h₀ x y i - (n : ℝ)⁻¹ * ∑ j : Fin n, nwResidual K h₀ x y j := rfl

/-- Pointwise evaluation of `nwCenteredResidual`. -/
@[simp, grind =]
lemma nwCenteredResidual_apply (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    nwCenteredResidual K h₀ x y i =
      nwResidual K h₀ x y i - (n : ℝ)⁻¹ * ∑ j : Fin n, nwResidual K h₀ x y j := rfl

/-- Conditional Nadaraya--Watson bootstrap law of
$(\tilde{f}_{nh}^{NW})^*(t) - \tilde{f}_{nh_0}^{NW}(t)$ (`SLSE.tex` eq. (15)
`\label{NW_intervals0}`). -/
noncomputable def bootstrapNWLaw (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ)
    [NeZero n] : Measure ℝ :=
  bootstrapLaw (Fin n)
    (fun eStar ↦ nadarayaWatsonEstimator K h x
        (fun i ↦ nadarayaWatsonEstimator K h₀ x y (x i) + eStar i) t -
      nadarayaWatsonEstimator K h₀ x y t)
    (nwCenteredResidual K h₀ x y)

/-- Unfolding lemma for `bootstrapNWLaw`. -/
lemma bootstrapNWLaw_def (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) [NeZero n] :
    bootstrapNWLaw K h h₀ x y t =
      bootstrapLaw (Fin n)
        (fun eStar ↦ nadarayaWatsonEstimator K h x
            (fun i ↦ nadarayaWatsonEstimator K h₀ x y (x i) + eStar i) t -
          nadarayaWatsonEstimator K h₀ x y t)
        (nwCenteredResidual K h₀ x y) := rfl

/-- Studentized Nadaraya--Watson bootstrap quantity
$((\tilde{f}_{nh}^{NW})^*(t) - \tilde{f}_{nh_0}^{NW}(t)) / \hat{\sigma}_n^{NW}(Y^*)$
(`SLSE.tex` eq. (24) `\label{intervals_NW2}`), guarded at zero variance estimate. -/
noncomputable def nwBootstrapStudentized (K : ℝ → ℝ) (h h₀ : ℝ) (x y eStar : Fin n → ℝ)
    (t : ℝ) : ℝ :=
  let yStar : Fin n → ℝ := fun i ↦ nadarayaWatsonEstimator K h₀ x y (x i) + eStar i
  let v : ℝ := nwVarEst yStar
  if 0 < v then
    (nadarayaWatsonEstimator K h x yStar t - nadarayaWatsonEstimator K h₀ x y t) / √v
  else 0

/-- Unfolding lemma for `nwBootstrapStudentized`. -/
lemma nwBootstrapStudentized_def (K : ℝ → ℝ) (h h₀ : ℝ) (x y eStar : Fin n → ℝ) (t : ℝ) :
    nwBootstrapStudentized K h h₀ x y eStar t =
      let yStar : Fin n → ℝ := fun i ↦ nadarayaWatsonEstimator K h₀ x y (x i) + eStar i
      let v : ℝ := nwVarEst yStar
      if 0 < v then
        (nadarayaWatsonEstimator K h x yStar t - nadarayaWatsonEstimator K h₀ x y t) / √v
      else 0 := rfl

end NadarayaWatsonAndHKT

end Papers.arxiv_2303_17988
