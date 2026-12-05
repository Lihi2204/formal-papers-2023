module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Resampling.Bootstrap
public import Papers.arxiv_2303_17988.SLSE

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SLSE Residuals, Bootstrap Law, MSE Decomposition, and Lake Mendota Transformation

This module formalizes the SLSE residual variance estimator and bootstrap law (Section 3 of
Groeneboom and Jongbloed, `arXiv:2303.17988v1`), the conditional SLSE MSE and Monte Carlo bootstrap
MSE/MISE (Section 4), the exact three-term finite-sample bootstrap MSE decomposition with a concrete
counterexample witness to the literal eq. (27) omission, and the Lake Mendota data transformation
(Section 5).

## Main declarations

- **SLSE residuals, variance estimator, and bootstrap law**:
  `Papers.arxiv_2303_17988.slseResidual`, `centeredResidual`, `slseResidualVar`,
  `sum_centeredResidual_eq_zero`, `slseResidualVar_nonneg`,
  `slseResidualVar_eq_sum_sq_sub_sq_mean`, `measurable_slseResidual`,
  `measurable_centeredResidual`, `measurable_slseResidualVar`, `bootstrapSLSELaw`,
  `isProbabilityMeasure_bootstrapSLSELaw`.
- **Conditional MSE, bootstrap MSE/MISE, and finite-sample decomposition**:
  `Papers.arxiv_2303_17988.condSLSEMSE`, `condSLSEMSE_nonneg`, `bootstrapMSE`,
  `bootstrapMSE_nonneg`, `bootstrapMSE_eq_integral_bootstrapSLSELaw`, `bootstrapMonteCarloMSE`,
  `bootstrapMonteCarloMSE_nonneg`, `bootstrapMonteCarloMSE_eq_slseInterior_of_mem_Icc`,
  `integral_bootstrapMonteCarloMSE_eq_bootstrapMSE`, `bootstrapMonteCarloMISE`,
  `bootstrapMonteCarloMISE_eq_sum_bootstrapMonteCarloMSE`, `bootstrapMonteCarloMISE_nonneg`,
  `bootstrapMSE_eq_decomp`, `bootstrapMSE_ne_variance_plus_bias_witness`.
- **Lake Mendota data transformation (Section 5)**:
  `Papers.arxiv_2303_17988.mendotaRescaleX`, `mendotaReverseY`,
  `mendotaRescaleX_mem_Ioo`, `monotone_mendotaReverseY_of_antitone`.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:smoot_boot}`, eq. (12)--(13) and eq. (20):
  `slseResidual`, `centeredResidual`, `slseResidualVar`, `bootstrapSLSELaw`.
- Section `\ref{section:bandwidth_choice}`, eq. (25) `\label{MSE1}`,
  eq. (26) `\label{MSE_bootstrap}`, eq. (27) `\label{variance_bias_decomp}`,
  eq. (28) `\label{bootstrap_L2-distance}`, eq. (29) `\label{bootstrap_L2-distance_global}`:
  `condSLSEMSE`, `bootstrapMSE`, `bootstrapMSE_eq_decomp`,
  `bootstrapMSE_ne_variance_plus_bias_witness`, `bootstrapMonteCarloMSE`, `bootstrapMonteCarloMISE`.
- Section `\ref{section:Mendota}`: `mendotaRescaleX`, `mendotaReverseY`,
  `mendotaRescaleX_mem_Ioo`, `monotone_mendotaReverseY_of_antitone`.

## Formalization Notes

In Section `\ref{section:bandwidth_choice}`, eq. (27) (`\label{variance_bias_decomp}`, lines
522--525), the second term prints $-f_0(t)$ conditioned on $(X_1, \dots, X_n)$ instead of the
deterministic conditional term $-\widetilde{f}_{nh_0}(t)$ matching eq. (26) and line 528, and omits
the finite-sample cross term
$2 \bigl(\int K_h(t - u)\,\widetilde{f}_{nh_0}(u)\,\mathrm{d}u - \widetilde{f}_{nh_0}(t)\bigr)
\mathbb{E}^*[\int K_h(t - u)(\hat{f}_n^*(u) - \widetilde{f}_{nh_0}(u))\,\mathrm{d}u]$.
We prove the exact three-term identity in `bootstrapMSE_eq_decomp` and witness both finite-sample
discrepancies on a concrete monotone sample in `bootstrapMSE_ne_variance_plus_bias_witness`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

section Helpers

variable {n : ℕ}

private lemma integrable_bootstrapSampleLaw_fin [NeZero n] (r : Fin n → ℝ)
    {F : (Fin n → ℝ) → ℝ} (hF : Measurable F) :
    Integrable F (bootstrapSampleLaw (Fin n) r) := by
  rw [bootstrapSampleLaw_eq_map_uniformOn]
  have hsel : Measurable (fun k : Fin n → Fin n ↦ fun i : Fin n ↦ r (k i)) :=
    measurable_of_finite _
  exact (integrable_map_measure hF.aestronglyMeasurable hsel.aemeasurable).mpr Integrable.of_finite

private lemma integral_scaledKernel_sub_one {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∫ u, scaledKernel K h (t - u) = 1 := by
  have hshift : ∫ u, scaledKernel K h (t - u) = ∫ u, scaledKernel K h u := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun u ↦ scaledKernel K h (t - u)) volume t).symm
  rw [hshift, integral_scaledKernel K hh, hK.integral_eq_one]

private lemma integrable_scaledKernel_mul_cont {K f : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (hf : Continuous f) (t : ℝ) :
    Integrable (fun u ↦ scaledKernel K h (t - u) * f u) volume := by
  have hK_cont : Continuous (fun u ↦ scaledKernel K h (t - u)) :=
    continuous_const.mul (hK.continuous.comp ((continuous_const.sub continuous_id).div_const h))
  have hind : (fun u ↦ scaledKernel K h (t - u) * f u) =
      (Set.Icc (t - h) (t + h)).indicator (fun u ↦ scaledKernel K h (t - u) * f u) := by
    ext u
    by_cases hu : u ∈ Set.Icc (t - h) (t + h)
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, scaledKernel_apply]
      have hgt : 1 < |(t - u) / h| := by
        rw [abs_div, abs_of_pos hh, one_lt_div hh]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with hu1 | hu2
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      rw [hK.support_subset _ hgt, mul_zero, zero_mul]
  rw [hind]; exact (hK_cont.mul hf).integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma integratedKernel_triweightKernel_zero :
    integratedKernel triweightKernel 0 = 1 / 2 := by
  have hK := isSmoothSymmKernel_triweightKernel
  have hsym : integratedKernel triweightKernel 0 +
      (∫ u in Set.Iic (0 : ℝ), triweightKernel (-u)) = 1 := by
    have hflip : ∫ u in Set.Iic (0 : ℝ), triweightKernel (-u) =
        ∫ v in Set.Ici (0 : ℝ), triweightKernel v := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_neg_eq_self]
      refine congrArg (integral volume) (funext fun u ↦ ?_)
      by_cases hu : u ≤ 0 <;> simp [Set.indicator]
    rw [integratedKernel_apply, hflip, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ici, ← integral_add
        (hK.integrable.indicator measurableSet_Iic)
        (hK.integrable.indicator measurableSet_Ici)]
    have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 :=
      ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
    have hadd : (fun u : ℝ ↦
        Set.indicator (Set.Iic 0) triweightKernel u +
          Set.indicator (Set.Ici 0) triweightKernel u) =ᵐ[volume] triweightKernel := by
      filter_upwards [hne0] with u hu
      rcases lt_trichotomy u 0 with hlt | rfl | hgt
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le),
          Set.indicator_of_notMem (Set.mem_Ici.not.mpr (not_le.mpr hlt)), add_zero]
      · exact (hu rfl).elim
      · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hgt)),
          Set.indicator_of_mem (Set.mem_Ici.mpr hgt.le), zero_add]
    rw [integral_congr_ae hadd, hK.integral_eq_one]
  have heven :
      ∫ u in Set.Iic (0 : ℝ), triweightKernel (-u) = integratedKernel triweightKernel 0 := by
    simp_rw [hK.symm, ← integratedKernel_apply]
  linarith

private lemma integratedKernel_zero_sub {z : ℝ} (hz : z ≤ 0) :
    integratedKernel triweightKernel 0 - integratedKernel triweightKernel z =
      ∫ u in z..(0 : ℝ), triweightKernel u := by
  have hK := isSmoothSymmKernel_triweightKernel
  rw [integratedKernel_apply, integratedKernel_apply, intervalIntegral.integral_of_le hz,
    ← Set.Iic_union_Ioc_eq_Iic hz,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hK.integrable.integrableOn hK.integrable.integrableOn]
  ring

private lemma integral_triweightKernel_to_zero {a : ℝ} (ha : -1 ≤ a) (ha0 : a ≤ 0) :
    ∫ u in a..(0 : ℝ), triweightKernel u =
      -(35 / 32 : ℝ) * (a - a ^ 3 + (3 / 5 : ℝ) * a ^ 5 - (1 / 7 : ℝ) * a ^ 7) := by
  have hF : ∀ z : ℝ, HasDerivAt
      (fun u : ℝ ↦ (35 / 32 : ℝ) * (u - u ^ 3 + (3 / 5 : ℝ) * u ^ 5 - (1 / 7 : ℝ) * u ^ 7))
      ((35 / 32 : ℝ) * (1 - z ^ 2) ^ 3) z := fun z ↦ by
    have hd := (((((hasDerivAt_id z).sub (hasDerivAt_pow 3 z)).add
      ((hasDerivAt_pow 5 z).const_mul (3 / 5 : ℝ))).sub
      ((hasDerivAt_pow 7 z).const_mul (1 / 7 : ℝ)))).const_mul (35 / 32 : ℝ)
    have heq : (35 / 32 : ℝ) * (1 - ↑3 * z ^ (3 - 1) + 3 / 5 * (↑5 * z ^ (5 - 1)) -
        1 / 7 * (↑7 * z ^ (7 - 1))) = (35 / 32 : ℝ) * (1 - z ^ 2) ^ 3 := by norm_num; ring
    exact heq ▸ hd
  have heq_i : ∫ u in a..(0 : ℝ), triweightKernel u =
      ∫ u in a..(0 : ℝ), (35 / 32 : ℝ) * (1 - u ^ 2) ^ 3 :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le ha0] at hu
      rw [triweightKernel_apply, ite_eq_left (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
  rw [heq_i, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hF z)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  ring

private lemma integratedKernel_triweightKernel_lt_half {z : ℝ} (hz : z < 0) :
    integratedKernel triweightKernel z < 1 / 2 := by
  have hK := isSmoothSymmKernel_triweightKernel
  have h0 := integratedKernel_triweightKernel_zero
  have hgap : 0 < ∫ u in z..(0 : ℝ), triweightKernel u := by
    let a : ℝ := max z (-1 / 2)
    have ha_lt : a < 0 := max_lt hz (by norm_num)
    have ha_ge : -1 / 2 ≤ a := le_max_right _ _
    have hsub : z ≤ a := le_max_left _ _
    have hsplit : (∫ u in z..a, triweightKernel u) + (∫ u in a..0, triweightKernel u) =
        ∫ u in z..0, triweightKernel u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hK.continuous.intervalIntegrable z a) (hK.continuous.intervalIntegrable a 0)
    have hnonneg1 : 0 ≤ ∫ u in z..a, triweightKernel u :=
      intervalIntegral.integral_nonneg hsub fun u _ ↦ hK.nonneg u
    have hpos2 : 0 < ∫ u in a..0, triweightKernel u := by
      have hmin : (35 / 32 : ℝ) * (3 / 4 : ℝ) ^ 3 * (0 - a) ≤ ∫ u in a..0, triweightKernel u := by
        calc (35 / 32 : ℝ) * (3 / 4 : ℝ) ^ 3 * (0 - a)
            = ∫ _u in a..0, (35 / 32 : ℝ) * (3 / 4 : ℝ) ^ 3 := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ u in a..0, triweightKernel u :=
              intervalIntegral.integral_mono_on ha_lt.le intervalIntegrable_const
                (hK.continuous.intervalIntegrable a 0) fun u hu ↦ by
                  have habs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
                  rw [triweightKernel_apply, ite_eq_left (by linarith : |u| ≤ 1)]
                  have hsq : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp habs]
                  have h1u : 3 / 4 ≤ 1 - u ^ 2 := by linarith
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1u 3)
                    (by norm_num)
      linarith [show 0 < (35 / 32 : ℝ) * (3 / 4 : ℝ) ^ 3 * (0 - a) by positivity]
    linarith
  linarith [integratedKernel_zero_sub hz.le]

private lemma integratedKernel_triweightKernel_pos {z : ℝ} (hz : -1 < z) :
    0 < integratedKernel triweightKernel z := by
  have hK := isSmoothSymmKernel_triweightKernel
  let b : ℝ := min z (1 / 2)
  have hb_gt : -1 < b := lt_min hz (by norm_num)
  have hb_half : b ≤ 1 / 2 := min_le_right _ _
  have hb_le : b ≤ z := min_le_left _ _
  let a : ℝ := (-1 + b) / 2
  have ha_def : a = (-1 + b) / 2 := rfl
  have hab : a < b := by linarith
  have ha_gt : -1 < a := by linarith
  have hsub : Set.Ioc a b ⊆ Set.Iic z := fun _ hu ↦ hu.2.trans hb_le
  have hIoc_pos : 0 < ∫ u in Set.Ioc a b, triweightKernel u := by
    have hmin_v : 0 < min (1 - a ^ 2) (1 - b ^ 2) :=
      lt_min (by nlinarith) (by nlinarith)
    let c : ℝ := (35 / 32 : ℝ) * (min (1 - a ^ 2) (1 - b ^ 2)) ^ 3
    have hc : 0 < c := by positivity
    rw [← intervalIntegral.integral_of_le hab.le]
    calc 0 < c * (b - a) := mul_pos hc (sub_pos.mpr hab)
      _ = ∫ _u in a..b, c := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in a..b, triweightKernel u :=
            intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
              (hK.continuous.intervalIntegrable a b) fun u hu ↦ by
                have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
                rw [triweightKernel_apply, ite_eq_left hu1]
                have hsq : u ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
                  rcases le_total 0 u with h0 | h0
                  · exact (pow_le_pow_left₀ h0 hu.2 2).trans (le_max_right _ _)
                  · have : u ^ 2 ≤ a ^ 2 := by nlinarith [hu.1, hu.2]
                    exact this.trans (le_max_left _ _)
                have h1u : min (1 - a ^ 2) (1 - b ^ 2) ≤ 1 - u ^ 2 := by
                  rcases le_max_iff.mp hsq with h | h
                  · exact (min_le_left _ _).trans (by linarith)
                  · exact (min_le_right _ _).trans (by linarith)
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_v.le h1u 3) (by norm_num)
  have hle : ∫ u in Set.Ioc a b, triweightKernel u ≤ integratedKernel triweightKernel z :=
    setIntegral_mono_set hK.integrable.integrableOn (ae_of_all _ hK.nonneg)
      (Eventually.of_forall hsub)
  linarith

end Helpers

/-! ### SLSE Residuals, Variance Estimator, Bootstrap Law, and Finite-Sample MSE/MISE -/

section ResidualsAndBootstrap

variable {n : ℕ}

/-- Oversmoothed SLSE residual $E_i = y_i - \tilde{f}_{nh_0}(x_i)$ (`SLSE.tex` Section 3). -/
noncomputable def slseResidual (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  y i - slse K h₀ h₀ x y (x i)

/-- Unfolding lemma for `slseResidual`. -/
lemma slseResidual_def (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) :
    slseResidual K h₀ x y = fun i ↦ y i - slse K h₀ h₀ x y (x i) := rfl

/-- Pointwise evaluation of `slseResidual`. -/
@[simp, grind =]
lemma slseResidual_apply (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    slseResidual K h₀ x y i = y i - slse K h₀ h₀ x y (x i) := rfl

/-- Centered SLSE residual $\tilde{E}_i = E_i - n^{-1} \sum_{j = 1}^n E_j$
(`SLSE.tex` Section 3). -/
noncomputable def centeredResidual (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  slseResidual K h₀ x y i - (n : ℝ)⁻¹ * ∑ j : Fin n, slseResidual K h₀ x y j

/-- Unfolding lemma for `centeredResidual`. -/
lemma centeredResidual_def (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) :
    centeredResidual K h₀ x y = fun i ↦
      slseResidual K h₀ x y i - (n : ℝ)⁻¹ * ∑ j : Fin n, slseResidual K h₀ x y j := rfl

/-- Pointwise evaluation of `centeredResidual`. -/
@[simp, grind =]
lemma centeredResidual_apply (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    centeredResidual K h₀ x y i =
      slseResidual K h₀ x y i - (n : ℝ)⁻¹ * ∑ j : Fin n, slseResidual K h₀ x y j := rfl

/-- Empirical residual variance estimator
$\hat{\sigma}_{n,0}^2 = n^{-1} \sum_{i = 1}^n \tilde{E}_i^2$
(`SLSE.tex` eq. (20) `\label{var_estimate}`). -/
noncomputable def slseResidualVar (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, centeredResidual K h₀ x y i ^ 2

/-- Unfolding lemma for `slseResidualVar`. -/
lemma slseResidualVar_def (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) :
    slseResidualVar K h₀ x y = (n : ℝ)⁻¹ * ∑ i : Fin n, centeredResidual K h₀ x y i ^ 2 := rfl

/-- Pointwise evaluation of `slseResidualVar`. -/
@[simp, grind =]
lemma slseResidualVar_apply (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) :
    slseResidualVar K h₀ x y = (n : ℝ)⁻¹ * ∑ i : Fin n, centeredResidual K h₀ x y i ^ 2 := rfl

/-- The centered residuals sum to $0$ whenever $n > 0$. -/
theorem sum_centeredResidual_eq_zero (K : ℝ → ℝ) (h₀ : ℝ) (hn : 0 < n) (x y : Fin n → ℝ) :
    ∑ i : Fin n, centeredResidual K h₀ x y i = 0 := by
  simp only [centeredResidual_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hne]; ring

/-- Nonnegativity of `slseResidualVar`. -/
theorem slseResidualVar_nonneg (K : ℝ → ℝ) (h₀ : ℝ) (x y : Fin n → ℝ) :
    0 ≤ slseResidualVar K h₀ x y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variance decomposition identity for `slseResidualVar`:
$\hat{\sigma}_{n,0}^2 = n^{-1} \sum_{i=1}^n E_i^2 - (n^{-1} \sum_{i=1}^n E_i)^2$ for $n > 0$. -/
theorem slseResidualVar_eq_sum_sq_sub_sq_mean (K : ℝ → ℝ) (h₀ : ℝ) (hn : 0 < n)
    (x y : Fin n → ℝ) :
    slseResidualVar K h₀ x y =
      (n : ℝ)⁻¹ * (∑ i : Fin n, slseResidual K h₀ x y i ^ 2) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, slseResidual K h₀ x y i) ^ 2 := by
  set E := slseResidual K h₀ x y; set m : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, E j
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ i : Fin n, E i = (n : ℝ) * m := by dsimp only [m]; field_simp [hne]
  rw [slseResidualVar_apply]
  have hexp : ∑ i : Fin n, (E i - m) ^ 2 = (∑ i : Fin n, E i ^ 2) - (n : ℝ) * m ^ 2 := by
    have hpt : ∀ i : Fin n, (E i - m) ^ 2 = E i ^ 2 - 2 * m * E i + m ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  change (n : ℝ)⁻¹ * ∑ i : Fin n, (E i - m) ^ 2 = _
  rw [hexp, mul_sub]; congr 1; field_simp [hne]

/-- Borel measurability of `(x, y) ↦ slseResidual K h₀ x y i`. -/
theorem measurable_slseResidual {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ slseResidual K h₀ p.1 p.2 i) :=
  ((continuous_apply i).comp continuous_snd).measurable.sub
    (measurable_slse_apply_coord hK hh₀ h₀ i)

/-- Borel measurability of `(x, y) ↦ centeredResidual K h₀ x y i`. -/
theorem measurable_centeredResidual {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ centeredResidual K h₀ p.1 p.2 i) :=
  (measurable_slseResidual hK hh₀ i).sub
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_slseResidual hK hh₀ j))

/-- Borel measurability of `(x, y) ↦ slseResidualVar K h₀ x y`. -/
theorem measurable_slseResidualVar {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ slseResidualVar K h₀ p.1 p.2) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_centeredResidual hK hh₀ i).pow_const 2)

/-- Conditional smoothed bootstrap law of $\tilde{f}_{nh}^*(t) - \tilde{f}_{nh_0}(t)$ given
$(x, y)$, defined via `ProbabilityTheory.bootstrapLaw` on the centered oversmoothed residuals
(`SLSE.tex` eq. (12)--(13)). -/
noncomputable def bootstrapSLSELaw (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ)
    [NeZero n] : Measure ℝ :=
  bootstrapLaw (Fin n)
    (fun eStar ↦ slseInterior K h x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar i) t -
      slse K h₀ h₀ x y t)
    (centeredResidual K h₀ x y)

/-- Unfolding lemma for `bootstrapSLSELaw`. -/
lemma bootstrapSLSELaw_def (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) [NeZero n] :
    bootstrapSLSELaw K h h₀ x y t =
      bootstrapLaw (Fin n)
        (fun eStar ↦ slseInterior K h x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar i) t -
          slse K h₀ h₀ x y t)
        (centeredResidual K h₀ x y) := rfl

private lemma measurable_bootstrapStat {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    Measurable (fun eStar : Fin n → ℝ ↦
      slseInterior K h x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar i) t - slse K h₀ h₀ x y t) := by
  have hshift : Measurable (fun eStar : Fin n → ℝ ↦ fun i : Fin n ↦
      slse K h₀ h₀ x y (x i) + eStar i) :=
    (continuous_pi fun i ↦ continuous_const.add (continuous_apply i)).measurable
  exact ((measurable_slseInterior_eval hK hh t).comp (measurable_const.prodMk hshift)).sub
    measurable_const

/-- For any smooth symmetric kernel $K$ and $h > 0$, `bootstrapSLSELaw` is a probability measure
on $\mathbb{R}$. -/
theorem isProbabilityMeasure_bootstrapSLSELaw {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) [NeZero n] :
    IsProbabilityMeasure (bootstrapSLSELaw K h h₀ x y t) :=
  isProbabilityMeasure_bootstrapLaw_of_measurable (measurable_bootstrapStat hK hh h₀ x y t) _

/-- Conditional SLSE mean squared error at fixed covariates $x$:
$\mathrm{MSE}_h(t) = \mathbb{E}[(\tilde{f}_{nh}(t) - f_0(t))^2 \mid X_1 = x_1, \dots, X_n = x_n]$
(`SLSE.tex` eq. (25) `\label{MSE1}`). -/
noncomputable def condSLSEMSE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ → ℝ) (h h₀ : ℝ) (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (ε : Fin n → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, (slse K h h₀ x (fun i ↦ f₀ (x i) + ε i ω) t - f₀ t) ^ 2 ∂P

/-- Unfolding lemma for `condSLSEMSE`. -/
lemma condSLSEMSE_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ → ℝ) (h h₀ : ℝ) (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (ε : Fin n → Ω → ℝ) (t : ℝ) :
    condSLSEMSE P K h h₀ f₀ x ε t =
      ∫ ω, (slse K h h₀ x (fun i ↦ f₀ (x i) + ε i ω) t - f₀ t) ^ 2 ∂P := rfl

/-- Nonnegativity of `condSLSEMSE`. -/
theorem condSLSEMSE_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ → ℝ) (h h₀ : ℝ) (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (ε : Fin n → Ω → ℝ) (t : ℝ) :
    0 ≤ condSLSEMSE P K h h₀ f₀ x ε t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Conditional bootstrap mean squared error
$\mathrm{MSE}_h^*(t) = \mathbb{E}^*[(\tilde{f}_{nh}^*(t) - \tilde{f}_{nh_0}(t))^2 \mid (x, y)]$
(`SLSE.tex` eq. (26) `\label{MSE_bootstrap}`). -/
noncomputable def bootstrapMSE (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ)
    [NeZero n] : ℝ :=
  ∫ eStar,
    (slseInterior K h x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar i) t - slse K h₀ h₀ x y t) ^ 2
    ∂bootstrapSampleLaw (Fin n) (centeredResidual K h₀ x y)

/-- Unfolding lemma for `bootstrapMSE`. -/
lemma bootstrapMSE_def (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) [NeZero n] :
    bootstrapMSE K h h₀ x y t =
      ∫ eStar,
        (slseInterior K h x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar i) t -
          slse K h₀ h₀ x y t) ^ 2
        ∂bootstrapSampleLaw (Fin n) (centeredResidual K h₀ x y) := rfl

/-- Nonnegativity of `bootstrapMSE`. -/
theorem bootstrapMSE_nonneg (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) [NeZero n] :
    0 ≤ bootstrapMSE K h h₀ x y t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `bootstrapMSE` equals the second moment of `bootstrapSLSELaw`. -/
theorem bootstrapMSE_eq_integral_bootstrapSLSELaw {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) [NeZero n] :
    bootstrapMSE K h h₀ x y t = ∫ z, z ^ 2 ∂bootstrapSLSELaw K h h₀ x y t := by
  rw [bootstrapSLSELaw_def, bootstrapLaw_def,
    integral_map (measurable_bootstrapStat hK hh h₀ x y t).aemeasurable
      (continuous_pow 2).aestronglyMeasurable, bootstrapMSE_def]

/-- Monte Carlo approximation of the pointwise bootstrap MSE from $B$ bootstrap residual draws
(`SLSE.tex` eq. (28) `\label{bootstrap_L2-distance}`). -/
noncomputable def bootstrapMonteCarloMSE {B : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) (t : ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ j : Fin B,
    (slse K h h₀ x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar j i) t - slse K h₀ h₀ x y t) ^ 2

/-- Unfolding lemma for `bootstrapMonteCarloMSE`. -/
lemma bootstrapMonteCarloMSE_def {B : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) :
    bootstrapMonteCarloMSE K h h₀ x y eStar = fun t ↦
      (B : ℝ)⁻¹ * ∑ j : Fin B,
        (slse K h h₀ x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar j i) t -
          slse K h₀ h₀ x y t) ^ 2 := rfl

/-- Pointwise evaluation of `bootstrapMonteCarloMSE`. -/
@[simp, grind =]
lemma bootstrapMonteCarloMSE_apply {B : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) (t : ℝ) :
    bootstrapMonteCarloMSE K h h₀ x y eStar t =
      (B : ℝ)⁻¹ * ∑ j : Fin B,
        (slse K h h₀ x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar j i) t -
          slse K h₀ h₀ x y t) ^ 2 := rfl

/-- Nonnegativity of `bootstrapMonteCarloMSE`. -/
theorem bootstrapMonteCarloMSE_nonneg {B : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) (t : ℝ) :
    0 ≤ bootstrapMonteCarloMSE K h h₀ x y eStar t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On the interior $[h, 1 - h]$, `bootstrapMonteCarloMSE` uses `slseInterior`. -/
theorem bootstrapMonteCarloMSE_eq_slseInterior_of_mem_Icc {B : ℕ} (K : ℝ → ℝ) {h h₀ t : ℝ}
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) (ht : t ∈ Set.Icc h (1 - h)) :
    bootstrapMonteCarloMSE K h h₀ x y eStar t =
      (B : ℝ)⁻¹ * ∑ j : Fin B,
        (slseInterior K h x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar j i) t -
          slse K h₀ h₀ x y t) ^ 2 := by
  rw [bootstrapMonteCarloMSE_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [slse_eq_slseInterior_of_mem_Icc K x _ ht]

/-- Under $B \ge 1$ i.i.d. draws from `bootstrapSampleLaw`, the conditional expectation of
`bootstrapMonteCarloMSE` at any interior point $t \in [h, 1 - h]$ equals `bootstrapMSE`. -/
theorem integral_bootstrapMonteCarloMSE_eq_bootstrapMSE {B : ℕ} (hB : 0 < B)
    {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h h₀ t : ℝ} (hh : 0 < h)
    (ht : t ∈ Set.Icc h (1 - h)) (x y : Fin n → ℝ) [NeZero n] :
    ∫ eStar : Fin B → Fin n → ℝ,
        bootstrapMonteCarloMSE K h h₀ x y eStar t
        ∂Measure.pi (fun _ : Fin B ↦ bootstrapSampleLaw (Fin n) (centeredResidual K h₀ x y)) =
      bootstrapMSE K h h₀ x y t := by
  let μStar : Measure (Fin n → ℝ) := bootstrapSampleLaw (Fin n) (centeredResidual K h₀ x y)
  let F : (Fin n → ℝ) → ℝ := fun e ↦
    (slseInterior K h x (fun i ↦ slse K h₀ h₀ x y (x i) + e i) t - slse K h₀ h₀ x y t) ^ 2
  have hF_meas : Measurable F := (measurable_bootstrapStat hK hh h₀ x y t).pow_const 2
  have hF_int : Integrable F μStar := integrable_bootstrapSampleLaw_fin _ hF_meas
  have heval_int : ∀ j : Fin B, Integrable (fun eStar : Fin B → Fin n → ℝ ↦ F (eStar j))
      (Measure.pi fun _ : Fin B ↦ μStar) := fun j ↦
    (measurePreserving_eval (fun _ : Fin B ↦ μStar) j).integrable_comp_of_integrable hF_int
  have heval_eq : ∀ j : Fin B, ∫ eStar : Fin B → Fin n → ℝ, F (eStar j)
      ∂Measure.pi (fun _ : Fin B ↦ μStar) = ∫ e, F e ∂μStar := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin B ↦ μStar) j
    calc ∫ eStar : Fin B → Fin n → ℝ, F (eStar j) ∂Measure.pi (fun _ : Fin B ↦ μStar)
        = ∫ e, F e ∂(Measure.pi fun _ : Fin B ↦ μStar).map (Function.eval j) :=
          (integral_map hmp.measurable.aemeasurable hF_meas.aestronglyMeasurable).symm
      _ = ∫ e, F e ∂μStar := by rw [hmp.map_eq]
  simp_rw [bootstrapMonteCarloMSE_eq_slseInterior_of_mem_Icc K x y _ ht]
  change ∫ eStar : Fin B → Fin n → ℝ, (B : ℝ)⁻¹ * ∑ j : Fin B, F (eStar j)
      ∂Measure.pi (fun _ : Fin B ↦ μStar) = ∫ e, F e ∂μStar
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ heval_int j]
  simp_rw [heval_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  field_simp [hBne]

/-- Monte Carlo approximation of the global bootstrap Mean Integrated Squared Error (MISE) over a
grid $t_0, t_1, \dots, t_m$ (`SLSE.tex` eq. (29) `\label{bootstrap_L2-distance_global}`). -/
noncomputable def bootstrapMonteCarloMISE {B m : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) (grid : Fin (m + 1) → ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ j : Fin B, ∑ k : Fin m,
    (slse K h h₀ x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar j i) (grid k.succ) -
      slse K h₀ h₀ x y (grid k.succ)) ^ 2 * (grid k.succ - grid k.castSucc)

/-- Unfolding lemma for `bootstrapMonteCarloMISE`. -/
lemma bootstrapMonteCarloMISE_def {B m : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) :
    bootstrapMonteCarloMISE K h h₀ x y eStar = fun grid ↦
      (B : ℝ)⁻¹ * ∑ j : Fin B, ∑ k : Fin m,
        (slse K h h₀ x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar j i) (grid k.succ) -
          slse K h₀ h₀ x y (grid k.succ)) ^ 2 * (grid k.succ - grid k.castSucc) := rfl

/-- Pointwise evaluation of `bootstrapMonteCarloMISE`. -/
@[simp, grind =]
lemma bootstrapMonteCarloMISE_apply {B m : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) (grid : Fin (m + 1) → ℝ) :
    bootstrapMonteCarloMISE K h h₀ x y eStar grid =
      (B : ℝ)⁻¹ * ∑ j : Fin B, ∑ k : Fin m,
        (slse K h h₀ x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar j i) (grid k.succ) -
          slse K h₀ h₀ x y (grid k.succ)) ^ 2 * (grid k.succ - grid k.castSucc) := rfl

/-- Exact Fubini identity expressing `bootstrapMonteCarloMISE` as the Riemann sum of
`bootstrapMonteCarloMSE` over the grid intervals. -/
theorem bootstrapMonteCarloMISE_eq_sum_bootstrapMonteCarloMSE {B m : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) (grid : Fin (m + 1) → ℝ) :
    bootstrapMonteCarloMISE K h h₀ x y eStar grid =
      ∑ k : Fin m, bootstrapMonteCarloMSE K h h₀ x y eStar (grid k.succ) *
        (grid k.succ - grid k.castSucc) := by
  rw [bootstrapMonteCarloMISE_apply, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bootstrapMonteCarloMSE_apply, ← Finset.sum_mul]; ring

/-- Nonnegativity of `bootstrapMonteCarloMISE` for any nondecreasing grid. -/
theorem bootstrapMonteCarloMISE_nonneg {B m : ℕ} (K : ℝ → ℝ) (h h₀ : ℝ)
    (x y : Fin n → ℝ) (eStar : Fin B → Fin n → ℝ) {grid : Fin (m + 1) → ℝ}
    (hgrid : Monotone grid) :
    0 ≤ bootstrapMonteCarloMISE K h h₀ x y eStar grid := by
  rw [bootstrapMonteCarloMISE_eq_sum_bootstrapMonteCarloMSE]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (bootstrapMonteCarloMSE_nonneg _ _ _ _ _ _ _)
    (sub_nonneg.mpr (hgrid (by change k.val ≤ k.val + 1; omega)))

private lemma slse_fluct_integral_eq {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ) (f₀Hat : ℝ → ℝ) (t : ℝ)
    (hconv : Integrable (fun u ↦ scaledKernel K h (t - u) * f₀Hat u) volume)
    (eStar : Fin n → ℝ) :
    (∫ u, scaledKernel K h (t - u) *
        (isotonicStepFun x (fun i ↦ f₀Hat (x i) + eStar i) u - f₀Hat u)) =
      slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t -
        ∫ u, scaledKernel K h (t - u) * f₀Hat u := by
  have hsub : (fun u ↦ scaledKernel K h (t - u) *
      (isotonicStepFun x (fun i ↦ f₀Hat (x i) + eStar i) u - f₀Hat u)) =
      fun u ↦ scaledKernel K h (t - u) * isotonicStepFun x (fun i ↦ f₀Hat (x i) + eStar i) u -
        scaledKernel K h (t - u) * f₀Hat u := funext fun u ↦ mul_sub _ _ _
  rw [hsub, integral_sub (integrable_scaledKernel_mul_isotonicStepFun hK hh x _ t) hconv,
    slseInterior_apply]

/-- Exact finite-sample three-term decomposition of `bootstrapMSE` into the bootstrap-fluctuation
second moment, the squared deterministic conditional smoothing bias, and the finite-sample cross
term. This makes explicit both the corrected centering `- slse K h₀ h₀ x y t` (replacing `- f₀ t`
on line 524 of `SLSE.tex`) and the finite-sample cross term omitted in `SLSE.tex` eq. (27). -/
theorem bootstrapMSE_eq_decomp {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h h₀ : ℝ} (hh : 0 < h) (hh₀ : 0 < h₀) (hh₀_half : h₀ ≤ 1 / 2)
    (x y : Fin n → ℝ) (t : ℝ) [NeZero n] :
    bootstrapMSE K h h₀ x y t =
      (∫ eStar,
          (∫ u, scaledKernel K h (t - u) *
            (isotonicStepFun x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar i) u -
              slse K h₀ h₀ x y u)) ^ 2
        ∂bootstrapSampleLaw (Fin n) (centeredResidual K h₀ x y)) +
      ((∫ u, scaledKernel K h (t - u) * slse K h₀ h₀ x y u) - slse K h₀ h₀ x y t) ^ 2 +
      2 * ((∫ u, scaledKernel K h (t - u) * slse K h₀ h₀ x y u) - slse K h₀ h₀ x y t) *
        (∫ eStar,
          (∫ u, scaledKernel K h (t - u) *
            (isotonicStepFun x (fun i ↦ slse K h₀ h₀ x y (x i) + eStar i) u -
              slse K h₀ h₀ x y u))
        ∂bootstrapSampleLaw (Fin n) (centeredResidual K h₀ x y)) := by
  let μStar : Measure (Fin n → ℝ) := bootstrapSampleLaw (Fin n) (centeredResidual K h₀ x y)
  let f₀Hat : ℝ → ℝ := slse K h₀ h₀ x y
  let convF₀ : ℝ := ∫ u, scaledKernel K h (t - u) * f₀Hat u
  let B : ℝ := convF₀ - f₀Hat t
  let A : (Fin n → ℝ) → ℝ := fun eStar ↦
    ∫ u, scaledKernel K h (t - u) *
      (isotonicStepFun x (fun i ↦ f₀Hat (x i) + eStar i) u - f₀Hat u)
  have hf₀_cont : Continuous f₀Hat := continuous_slse hK hh₀ hh₀_half x y
  have hconvF₀_int : Integrable (fun u ↦ scaledKernel K h (t - u) * f₀Hat u) volume :=
    integrable_scaledKernel_mul_cont hK hh hf₀_cont t
  have hA_eq : ∀ eStar : Fin n → ℝ,
      A eStar = slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t - convF₀ := fun eStar ↦
    slse_fluct_integral_eq hK hh x f₀Hat t hconvF₀_int eStar
  have hA_meas : Measurable A := by
    have heq : A = fun eStar ↦
        (slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t - f₀Hat t) - B := by
      funext eStar; rw [hA_eq eStar]; dsimp only [B]; ring
    rw [heq]; exact (measurable_bootstrapStat hK hh h₀ x y t).sub measurable_const
  have hA_int : Integrable A μStar := integrable_bootstrapSampleLaw_fin _ hA_meas
  have hA2_int : Integrable (fun eStar ↦ A eStar ^ 2) μStar :=
    integrable_bootstrapSampleLaw_fin _ (hA_meas.pow_const 2)
  have hsum_int : Integrable (fun eStar ↦ A eStar ^ 2 + B ^ 2) μStar :=
    hA2_int.add (integrable_const (B ^ 2))
  have hrew : (fun eStar : Fin n → ℝ ↦
      (slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t - f₀Hat t) ^ 2) =
      fun eStar ↦ (A eStar ^ 2 + B ^ 2) + (2 * B) * A eStar := by
    funext eStar
    have hsum : slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t - f₀Hat t = A eStar + B := by
      rw [hA_eq eStar]; dsimp only [B]; ring
    rw [hsum]; ring
  change ∫ eStar, (slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t - f₀Hat t) ^ 2 ∂μStar =
    (∫ eStar, A eStar ^ 2 ∂μStar) + B ^ 2 + 2 * B * (∫ eStar, A eStar ∂μStar)
  rw [hrew, integral_add hsum_int (hA_int.const_mul (2 * B)),
    integral_add hA2_int (integrable_const (B ^ 2)), integral_const, probReal_univ, one_smul,
    integral_const_mul]

private lemma isotonicOrdered_of_monotone {y : Fin n → ℝ} (hy : Monotone y) :
    isotonicOrdered y = y :=
  isotonicOrdered_eq_of_isMinimizer y hy fun _ _ ↦ by
    simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private noncomputable def witnessX : Fin 2 → ℝ := ![2 / 5, 3 / 5]
private noncomputable def witnessY : Fin 2 → ℝ := ![0, 1]

private lemma witness_sort_eq : Tuple.sort witnessX = 1 := by
  symm
  rw [Tuple.eq_sort_iff]
  refine ⟨fun i j hij ↦ ?_, fun _ _ hij _ ↦ hij⟩
  fin_cases i <;> fin_cases j <;> simp [witnessX] at hij ⊢
  norm_num

private lemma witness_f0Hat_int (u : ℝ) (hu : u ∈ Set.Icc (1 / 3 : ℝ) (1 - 1 / 3)) :
    slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY u =
      integratedKernel triweightKernel ((u - 3 / 5) / (1 / 3)) := by
  have hK := isSmoothSymmKernel_triweightKernel
  have hh₀ : (0 : ℝ) < 1 / 3 := by norm_num
  have hy_mono : Monotone witnessY := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [witnessY] at hij ⊢
  have hiso : isotonicOrdered (witnessY ∘ Tuple.sort witnessX) = witnessY := by
    rw [witness_sort_eq]; exact isotonicOrdered_of_monotone hy_mono
  rw [slse_eq_slseInterior_of_mem_Icc triweightKernel witnessX witnessY hu,
    slseInterior_eq_sum hK hh₀ (by omega) witnessX witnessY u, hiso, witness_sort_eq]
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add]
  have hx1 : witnessX ⟨1, by omega⟩ = 3 / 5 := rfl
  have hy0 : witnessY ⟨0, by omega⟩ = 0 := rfl
  have hy1 : witnessY ⟨1, by omega⟩ = 1 := rfl
  rw [hx1, hy0, hy1, scaledIntegratedKernel_eq_integratedKernel_div triweightKernel hh₀]
  ring_nf

private lemma witness_convF0_sub_pos :
    0 < (∫ u, scaledKernel triweightKernel (1 / 10) (9 / 20 - u) *
        slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY u) -
      slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (9 / 20) := by
  have hK := isSmoothSymmKernel_triweightKernel
  have hh : (0 : ℝ) < 1 / 10 := by norm_num
  have hh₀ : (0 : ℝ) < 1 / 3 := by norm_num
  have hh₀_half : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  let f₀Hat := slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY
  have hf₀_cont : Continuous f₀Hat := continuous_slse hK hh₀ hh₀_half witnessX witnessY
  have hconv_int : Integrable (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) *
      f₀Hat u) volume := integrable_scaledKernel_mul_cont hK hh hf₀_cont (9 / 20)
  have hK_int : Integrable (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) volume :=
    (integrable_scaledKernel hK.integrable hh).comp_sub_left (9 / 20)
  have hK_one : ∫ u, scaledKernel triweightKernel (1 / 10) (9 / 20 - u) = 1 :=
    integral_scaledKernel_sub_one hK hh (9 / 20)
  have h1_int : Integrable (fun u ↦
      ((9 / 20 - u) / (1 / 10)) * scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) volume := by
    have hcomp : Integrable (fun w ↦ (w / (1 / 10)) * scaledKernel triweightKernel (1 / 10) w)
        volume := by
      have := hK.isSecondOrderKernel.integrable_id_mul
      have hrew : (fun w ↦ (w / (1 / 10)) * scaledKernel triweightKernel (1 / 10) w) =
          fun w ↦ (1 / 10 : ℝ)⁻¹ * ((w / (1 / 10)) * triweightKernel (w / (1 / 10))) :=
        funext fun w ↦ by rw [scaledKernel_apply]; ring
      rw [hrew]; exact (this.comp_div hh.ne').const_mul _
    simpa only [Function.comp_def] using hcomp.comp_sub_left (9 / 20)
  let slope : ℝ := triweightKernel ((9 / 20 - 3 / 5) / (1 / 3))
  let lin : ℝ → ℝ := fun u ↦ f₀Hat (9 / 20) + ((u - 9 / 20) / (1 / 3)) * slope
  have hlin_int : Integrable (fun u ↦
      scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * lin u) volume := by
    have heq : (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * lin u) =
        fun u ↦ f₀Hat (9 / 20) * scaledKernel triweightKernel (1 / 10) (9 / 20 - u) +
          (-(1 / 10 : ℝ) * (slope / (1 / 3))) *
            (((9 / 20 - u) / (1 / 10)) *
              scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) := funext fun u ↦ by
      dsimp only [lin]; ring
    exact heq ▸ (hK_int.const_mul _).add (h1_int.const_mul _)
  have hlin_val : ∫ u, scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * lin u =
      f₀Hat (9 / 20) := by
    have heq : (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * lin u) =
        fun u ↦ f₀Hat (9 / 20) * scaledKernel triweightKernel (1 / 10) (9 / 20 - u) -
          ((1 / 10 : ℝ) * slope / (1 / 3)) *
            (((9 / 20 - u) / (1 / 10)) *
              scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) := funext fun u ↦ by
      dsimp only [lin]; ring
    have h1_zero : ∫ u, ((9 / 20 - u) / (1 / 10)) *
        scaledKernel triweightKernel (1 / 10) (9 / 20 - u) = 0 := by
      have hshift : ∫ u, ((9 / 20 - u) / (1 / 10)) *
            scaledKernel triweightKernel (1 / 10) (9 / 20 - u) =
          ∫ w, (w / (1 / 10)) * scaledKernel triweightKernel (1 / 10) w :=
        integral_sub_left_eq_self
          (fun w ↦ (w / (1 / 10)) * scaledKernel triweightKernel (1 / 10) w) volume (9 / 20)
      have hrew : (fun w ↦ (w / (1 / 10)) * scaledKernel triweightKernel (1 / 10) w) =
          fun w ↦ (1 / 10 : ℝ)⁻¹ * ((w / (1 / 10)) * triweightKernel (w / (1 / 10))) :=
        funext fun w ↦ by rw [scaledKernel_apply]; ring
      rw [hshift, hrew, integral_const_mul,
        Measure.integral_comp_div (fun v ↦ v * triweightKernel v) (1 / 10), abs_of_pos hh,
        smul_eq_mul, hK.isSecondOrderKernel.integral_id_mul_eq_zero, mul_zero, mul_zero]
    rw [heq, integral_sub (hK_int.const_mul _) (h1_int.const_mul _),
      integral_const_mul, hK_one, mul_one, integral_const_mul, h1_zero, mul_zero, sub_zero]
  let g_fn : ℝ → ℝ := fun u ↦ f₀Hat u - lin u
  have hg_fn_pos : ∀ u ∈ Set.Icc (9 / 20 - 1 / 10 : ℝ) (9 / 20 + 1 / 10), u ≠ 9 / 20 →
      0 < g_fn u := fun u hu hne ↦ by
    have hu_Icc : u ∈ Set.Icc (1 / 3 : ℝ) (1 - 1 / 3) := by
      constructor <;> linarith [hu.1, hu.2]
    have ht_Icc : (9 / 20 : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (1 - 1 / 3) := by norm_num
    dsimp only [g_fn, lin, f₀Hat]
    rw [witness_f0Hat_int u hu_Icc, witness_f0Hat_int (9 / 20) ht_Icc]
    set zu : ℝ := (u - 3 / 5) / (1 / 3)
    set zt : ℝ := (9 / 20 - 3 / 5) / (1 / 3)
    have hzu_neg : -1 < zu ∧ zu < 0 := by
      dsimp only [zu]; constructor <;> linarith [hu.1, hu.2]
    have hzt_eq : zt = -9 / 20 := by dsimp [zt]; norm_num
    have hK_strict : StrictMonoOn triweightKernel (Set.Icc (-1 : ℝ) 0) := by
      intro a ha b hb hab
      have ha1 : |a| ≤ 1 := abs_le.mpr ⟨ha.1, ha.2.trans zero_le_one⟩
      have hb1 : |b| ≤ 1 := abs_le.mpr ⟨hb.1, hb.2.trans zero_le_one⟩
      rw [triweightKernel_apply, ite_eq_left ha1, triweightKernel_apply, ite_eq_left hb1]
      have hlt : 1 - a ^ 2 < 1 - b ^ 2 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
      have hnn : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hnn (by norm_num)) (by norm_num)
    have hzt_ge : -1 ≤ zt := by rw [hzt_eq]; norm_num
    have hzt_le : zt ≤ 0 := by rw [hzt_eq]; norm_num
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz_lt : zu < zt := div_lt_div_of_pos_right (by linarith only [hlt]) hh₀
      have heq_int : integratedKernel triweightKernel zt - integratedKernel triweightKernel zu =
          ∫ w in zu..zt, triweightKernel w := by
        rw [integratedKernel_apply, integratedKernel_apply,
          intervalIntegral.integral_of_le hz_lt.le, ← Set.Iic_union_Ioc_eq_Iic hz_lt.le,
          setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hK.integrable.integrableOn hK.integrable.integrableOn]
        ring
      have hlt_int : ∫ w in zu..zt, triweightKernel w < (zt - zu) * triweightKernel zt := by
        let m : ℝ := (zu + zt) / 2
        have hm1 : zu < m := left_lt_add_div_two.mpr hz_lt
        have hm2 : m < zt := add_div_two_lt_right.mpr hz_lt
        have h1 : ∫ w in zu..m, triweightKernel w ≤ (m - zu) * triweightKernel m := by
          calc ∫ w in zu..m, triweightKernel w
              ≤ ∫ _w in zu..m, triweightKernel m :=
                intervalIntegral.integral_mono_on hm1.le (hK.continuous.intervalIntegrable _ _)
                  intervalIntegrable_const fun w hw ↦
                    hK_strict.monotoneOn ⟨hzu_neg.1.le.trans hw.1, hw.2.trans (hm2.le.trans hzt_le)⟩
                      ⟨hzu_neg.1.le.trans hm1.le, hm2.le.trans hzt_le⟩ hw.2
            _ = (m - zu) * triweightKernel m := by rw [intervalIntegral.integral_const, smul_eq_mul]
        have h2 : ∫ w in m..zt, triweightKernel w ≤ (zt - m) * triweightKernel zt := by
          calc ∫ w in m..zt, triweightKernel w
              ≤ ∫ _w in m..zt, triweightKernel zt :=
                intervalIntegral.integral_mono_on hm2.le (hK.continuous.intervalIntegrable _ _)
                  intervalIntegrable_const fun w hw ↦
                    hK_strict.monotoneOn ⟨hzu_neg.1.le.trans (hm1.le.trans hw.1),
                      hw.2.trans hzt_le⟩ ⟨hzt_ge, hzt_le⟩ hw.2
            _ = (zt - m) * triweightKernel zt := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
        have hm_lt_zt : triweightKernel m < triweightKernel zt :=
          hK_strict ⟨hzu_neg.1.le.trans hm1.le, hm2.le.trans hzt_le⟩ ⟨hzt_ge, hzt_le⟩ hm2
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hK.continuous.intervalIntegrable zu m) (hK.continuous.intervalIntegrable m zt)
        rw [← hsplit]
        have hlt1 : (m - zu) * triweightKernel m < (m - zu) * triweightKernel zt :=
          mul_lt_mul_of_pos_left hm_lt_zt (sub_pos.mpr hm1)
        calc (∫ w in zu..m, triweightKernel w) + (∫ w in m..zt, triweightKernel w)
            ≤ (m - zu) * triweightKernel m + (zt - m) * triweightKernel zt := add_le_add h1 h2
          _ < (m - zu) * triweightKernel zt + (zt - m) * triweightKernel zt := by
                linarith only [hlt1]
          _ = (zt - zu) * triweightKernel zt := by ring
      have hdiff_eq : zt - zu = -((u - 9 / 20) / (1 / 3)) := by dsimp only [zu, zt]; ring
      rw [hdiff_eq] at hlt_int
      dsimp only [slope]
      change 0 < integratedKernel triweightKernel zu -
        (integratedKernel triweightKernel zt + (u - 9 / 20) / (1 / 3) * triweightKernel zt)
      have hlt_sub : integratedKernel triweightKernel zt - integratedKernel triweightKernel zu <
          -((u - 9 / 20) / (1 / 3) * triweightKernel zt) := by
        rw [← neg_mul]; exact heq_int ▸ hlt_int
      calc (0 : ℝ) < -((u - 9 / 20) / (1 / 3) * triweightKernel zt) -
            (integratedKernel triweightKernel zt - integratedKernel triweightKernel zu) :=
            sub_pos.mpr hlt_sub
        _ = integratedKernel triweightKernel zu -
            (integratedKernel triweightKernel zt +
              (u - 9 / 20) / (1 / 3) * triweightKernel zt) := by ring
    · have hz_lt : zt < zu := div_lt_div_of_pos_right (by linarith only [hgt]) hh₀
      have heq_int : integratedKernel triweightKernel zu - integratedKernel triweightKernel zt =
          ∫ w in zt..zu, triweightKernel w := by
        rw [integratedKernel_apply, integratedKernel_apply,
          intervalIntegral.integral_of_le hz_lt.le, ← Set.Iic_union_Ioc_eq_Iic hz_lt.le,
          setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hK.integrable.integrableOn hK.integrable.integrableOn]
        ring
      have hgt_int : (zu - zt) * triweightKernel zt < ∫ w in zt..zu, triweightKernel w := by
        let m : ℝ := (zt + zu) / 2
        have hm1 : zt < m := left_lt_add_div_two.mpr hz_lt
        have hm2 : m < zu := add_div_two_lt_right.mpr hz_lt
        have h1 : (m - zt) * triweightKernel zt ≤ ∫ w in zt..m, triweightKernel w := by
          calc (m - zt) * triweightKernel zt
              = ∫ _w in zt..m, triweightKernel zt := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ ∫ w in zt..m, triweightKernel w :=
                intervalIntegral.integral_mono_on hm1.le intervalIntegrable_const
                  (hK.continuous.intervalIntegrable _ _) fun w hw ↦
                    hK_strict.monotoneOn ⟨hzt_ge, hzt_le⟩
                      ⟨hzt_ge.trans hw.1, hw.2.trans (hm2.le.trans hzu_neg.2.le)⟩ hw.1
        have h2 : (zu - m) * triweightKernel m ≤ ∫ w in m..zu, triweightKernel w := by
          calc (zu - m) * triweightKernel m
              = ∫ _w in m..zu, triweightKernel m := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ ∫ w in m..zu, triweightKernel w :=
                intervalIntegral.integral_mono_on hm2.le intervalIntegrable_const
                  (hK.continuous.intervalIntegrable _ _) fun w hw ↦
                    hK_strict.monotoneOn ⟨hzt_ge.trans hm1.le, hm2.le.trans hzu_neg.2.le⟩
                      ⟨hzt_ge.trans (hm1.le.trans hw.1), hw.2.trans hzu_neg.2.le⟩ hw.1
        have hzt_lt_m : triweightKernel zt < triweightKernel m :=
          hK_strict ⟨hzt_ge, hzt_le⟩
            ⟨hzt_ge.trans hm1.le, hm2.le.trans hzu_neg.2.le⟩ hm1
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hK.continuous.intervalIntegrable zt m) (hK.continuous.intervalIntegrable m zu)
        rw [← hsplit]
        have hlt2 : (zu - m) * triweightKernel zt < (zu - m) * triweightKernel m :=
          mul_lt_mul_of_pos_left hzt_lt_m (sub_pos.mpr hm2)
        calc (zu - zt) * triweightKernel zt
            = (m - zt) * triweightKernel zt + (zu - m) * triweightKernel zt := by ring
          _ < (m - zt) * triweightKernel zt + (zu - m) * triweightKernel m := by
                linarith only [hlt2]
          _ ≤ (∫ w in zt..m, triweightKernel w) + (∫ w in m..zu, triweightKernel w) :=
              add_le_add h1 h2
      have hdiff_eq : zu - zt = (u - 9 / 20) / (1 / 3) := by dsimp only [zu, zt]; ring
      rw [hdiff_eq] at hgt_int
      dsimp only [slope]
      change 0 < integratedKernel triweightKernel zu -
        (integratedKernel triweightKernel zt + (u - 9 / 20) / (1 / 3) * triweightKernel zt)
      calc (0 : ℝ) < (integratedKernel triweightKernel zu - integratedKernel triweightKernel zt) -
            (u - 9 / 20) / (1 / 3) * triweightKernel zt :=
            sub_pos.mpr (heq_int ▸ hgt_int)
        _ = integratedKernel triweightKernel zu -
            (integratedKernel triweightKernel zt +
              (u - 9 / 20) / (1 / 3) * triweightKernel zt) := by ring
  have hg_nonneg :
      ∀ u, 0 ≤ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (9 / 20 - 1 / 10 : ℝ) (9 / 20 + 1 / 10)
    · rcases eq_or_ne u (9 / 20) with rfl | hne
      · simp [g_fn, lin]
      · exact mul_nonneg (scaledKernel_nonneg hK.nonneg hh.le _) (hg_fn_pos u hu hne).le
    · have hgt : 1 < |(9 / 20 - u) / (1 / 10)| := by
        rw [abs_div, abs_of_pos hh, one_lt_div hh]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with hu1 | hu2
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      rw [scaledKernel_apply, hK.support_subset _ hgt, mul_zero, zero_mul]
  have hsub_int : (∫ u, scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * f₀Hat u) -
      f₀Hat (9 / 20) = ∫ u, scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u := by
    have hrew : (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u) =
        fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * f₀Hat u -
          scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * lin u :=
      funext fun u ↦ by dsimp only [g_fn]; ring
    rw [hrew, integral_sub hconv_int hlin_int, hlin_val]
  rw [hsub_int]
  let u₀ : ℝ := 9 / 20 + (1 / 10 : ℝ) / 2
  have hK_u₀ : 0 < scaledKernel triweightKernel (1 / 10) (9 / 20 - u₀) := by
    rw [scaledKernel_apply]
    refine mul_pos (inv_pos.mpr hh) ?_
    rw [triweightKernel_apply, ite_eq_left (by dsimp [u₀]; rw [abs_of_neg (by norm_num)]; norm_num)]
    have h1 : (1 - ((9 / 20 - u₀) / (1 / 10)) ^ 2) = 3 / 4 := by dsimp [u₀]; norm_num
    rw [h1]; norm_num
  have hu₀_pos : 0 < scaledKernel triweightKernel (1 / 10) (9 / 20 - u₀) * g_fn u₀ :=
    mul_pos hK_u₀ (hg_fn_pos u₀ ⟨by dsimp [u₀]; norm_num, by dsimp [u₀]; norm_num⟩
      (by dsimp [u₀]; norm_num))
  have hcont_prod :
      Continuous (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u) :=
    (continuous_const.mul (hK.continuous.comp
      ((continuous_const.sub continuous_id).div_const _))).mul (hf₀_cont.sub (by fun_prop))
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp (hcont_prod.continuousAt (x := u₀))
    ((scaledKernel triweightKernel (1 / 10) (9 / 20 - u₀) * g_fn u₀) / 2) (half_pos hu₀_pos)
  have hprod_int : Integrable (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u)
      volume := by
    have hrew : (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u) =
        fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * f₀Hat u -
          scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * lin u :=
      funext fun u ↦ by dsimp only [g_fn]; ring
    exact hrew ▸ hconv_int.sub hlin_int
  have hball_pos : 0 < ∫ u in Set.Ioc (u₀ - δ / 2) (u₀ + δ / 2),
      scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u := by
    let c := (scaledKernel triweightKernel (1 / 10) (9 / 20 - u₀) * g_fn u₀) / 2
    have hge : ∀ u ∈ Set.Icc (u₀ - δ / 2) (u₀ + δ / 2),
        c ≤ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u := fun u hu ↦ by
      have hd : dist u u₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hhalf : δ / 2 < δ := half_lt_self hδ
        have hlo : -(δ / 2) ≤ u - u₀ := by
          have := sub_le_sub_right hu.1 u₀; rwa [sub_sub_cancel_left] at this
        have hhi : u - u₀ ≤ δ / 2 := by
          have := sub_le_sub_right hu.2 u₀; rwa [add_sub_cancel_left] at this
        exact ⟨lt_of_lt_of_le (neg_lt_neg hhalf) hlo, lt_of_le_of_lt hhi hhalf⟩
      have hbd := hδ_bound hd
      rw [Real.dist_eq] at hbd
      dsimp only [c]
      linarith only [(abs_lt.mp hbd).1]
    rw [← intervalIntegral.integral_of_le (by linarith : u₀ - δ / 2 ≤ u₀ + δ / 2)]
    calc 0 < c * ((u₀ + δ / 2) - (u₀ - δ / 2)) := mul_pos (half_pos hu₀_pos) (by linarith)
      _ = ∫ _u in (u₀ - δ / 2)..(u₀ + δ / 2), c := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in (u₀ - δ / 2)..(u₀ + δ / 2),
            scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * g_fn u :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              hprod_int.intervalIntegrable fun u hu ↦ hge u hu
  exact hball_pos.trans_le (setIntegral_le_integral hprod_int (ae_of_all _ hg_nonneg))

private lemma witness_convF0_le_half_sum :
    (∫ u, scaledKernel triweightKernel (1 / 10) (9 / 20 - u) *
        slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY u) ≤
      (1 / 2 : ℝ) * slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (9 / 20) +
        (1 / 2 : ℝ) * slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (11 / 20) := by
  have hK := isSmoothSymmKernel_triweightKernel
  have hh : (0 : ℝ) < 1 / 10 := by norm_num
  have hh₀ : (0 : ℝ) < 1 / 3 := by norm_num
  have hh₀_half : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  let f₀Hat := slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY
  have hf₀_cont : Continuous f₀Hat := continuous_slse hK hh₀ hh₀_half witnessX witnessY
  have hconv_int : Integrable (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) *
      f₀Hat u) volume := integrable_scaledKernel_mul_cont hK hh hf₀_cont (9 / 20)
  have hK_int : Integrable (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) volume :=
    (integrable_scaledKernel hK.integrable hh).comp_sub_left (9 / 20)
  have hK_one : ∫ u, scaledKernel triweightKernel (1 / 10) (9 / 20 - u) = 1 :=
    integral_scaledKernel_sub_one hK hh (9 / 20)
  have hK_half_le : ∫ u in Set.Iic (9 / 20 : ℝ),
      scaledKernel triweightKernel (1 / 10) (9 / 20 - u) = 1 / 2 := by
    have hsub : ∫ u in Set.Iic (9 / 20 : ℝ),
          scaledKernel triweightKernel (1 / 10) (9 / 20 - u) =
        ∫ w in Set.Ici (0 : ℝ), scaledKernel triweightKernel (1 / 10) w := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_sub_left_eq_self _ volume (9 / 20)]
      refine congrArg (integral volume) (funext fun w ↦ ?_)
      by_cases hw : 0 ≤ w
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (by linarith : (9 / 20 : ℝ) - w ≤ 9 / 20)),
          Set.indicator_of_mem (Set.mem_Ici.mpr hw), sub_sub_cancel]
      · rw [Set.indicator_of_notMem
            (Set.mem_Iic.not.mpr (by linarith : ¬ (9 / 20 : ℝ) - w ≤ 9 / 20)),
          Set.indicator_of_notMem (Set.mem_Ici.not.mpr hw)]
    have heven : ∫ w in Set.Ici (0 : ℝ), scaledKernel triweightKernel (1 / 10) w =
        ∫ w in Set.Iic (0 : ℝ), scaledKernel triweightKernel (1 / 10) w := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
        ← integral_neg_eq_self]
      refine congrArg (integral volume) (funext fun w ↦ ?_)
      by_cases hw : w ≤ 0
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ -w)),
          Set.indicator_of_mem (Set.mem_Iic.mpr hw),
          scaledKernel_apply, scaledKernel_apply, neg_div, hK.symm]
      · rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr (by linarith : ¬ (0 : ℝ) ≤ -w)),
          Set.indicator_of_notMem (Set.mem_Iic.not.mpr hw)]
    have hK_int0 : Integrable (scaledKernel triweightKernel (1 / 10)) volume :=
      integrable_scaledKernel hK.integrable hh
    have hne0 : ∀ᵐ w : ℝ ∂volume, w ≠ 0 :=
      ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
    have hsum_one : (∫ w in Set.Iic (0 : ℝ), scaledKernel triweightKernel (1 / 10) w) +
        (∫ w in Set.Ici (0 : ℝ), scaledKernel triweightKernel (1 / 10) w) = 1 := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_add (hK_int0.indicator measurableSet_Iic)
          (hK_int0.indicator measurableSet_Ici)]
      have hae : (fun w : ℝ ↦ Set.indicator (Set.Iic 0) (scaledKernel triweightKernel (1 / 10)) w +
          Set.indicator (Set.Ici 0) (scaledKernel triweightKernel (1 / 10)) w) =ᵐ[volume]
          scaledKernel triweightKernel (1 / 10) := by
        filter_upwards [hne0] with w hw
        rcases lt_trichotomy w 0 with hlt | rfl | hgt
        · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le),
            Set.indicator_of_notMem (Set.mem_Ici.not.mpr (not_le.mpr hlt)), add_zero]
        · exact (hw rfl).elim
        · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hgt)),
            Set.indicator_of_mem (Set.mem_Ici.mpr hgt.le), zero_add]
      rw [integral_congr_ae hae, integral_scaledKernel triweightKernel hh, hK.integral_eq_one]
    linarith
  have hK_half_gt : ∫ u in Set.Ioi (9 / 20 : ℝ),
      scaledKernel triweightKernel (1 / 10) (9 / 20 - u) = 1 / 2 := by
    have hsum : (∫ u in Set.Iic (9 / 20 : ℝ), scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) +
        (∫ u in Set.Ioi (9 / 20 : ℝ), scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) = 1 := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hK_int.integrableOn hK_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ, hK_one]
    linarith
  let M : ℝ → ℝ := fun u ↦ if u ≤ 9 / 20 then f₀Hat (9 / 20) else f₀Hat (11 / 20)
  have hrew : (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * M u) =
      fun u ↦ Set.indicator (Set.Iic (9 / 20))
          (fun u ↦ f₀Hat (9 / 20) * scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) u +
        Set.indicator (Set.Ioi (9 / 20))
          (fun u ↦ f₀Hat (11 / 20) * scaledKernel triweightKernel (1 / 10) (9 / 20 - u)) u := by
    ext u
    by_cases hu : u ≤ 9 / 20
    · rw [Set.indicator_of_mem hu, Set.indicator_of_notMem (not_lt.mpr hu)]
      dsimp only [M]; rw [ite_eq_left hu]; ring
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_mem (lt_of_not_ge hu)]
      dsimp only [M]; rw [ite_eq_right hu]; ring
  have hM_int : Integrable (fun u ↦ scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * M u)
      volume := by
    rw [hrew]
    exact ((hK_int.const_mul _).indicator measurableSet_Iic).add
      ((hK_int.const_mul _).indicator measurableSet_Ioi)
  have hM_val : ∫ u, scaledKernel triweightKernel (1 / 10) (9 / 20 - u) * M u =
      (1 / 2 : ℝ) * f₀Hat (9 / 20) + (1 / 2 : ℝ) * f₀Hat (11 / 20) := by
    rw [hrew, integral_add ((hK_int.const_mul _).indicator measurableSet_Iic)
        ((hK_int.const_mul _).indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      integral_const_mul, integral_const_mul, hK_half_le, hK_half_gt]
    ring
  rw [← hM_val]
  refine integral_mono hconv_int hM_int fun u ↦ ?_
  by_cases hu : u ∈ Set.Icc (9 / 20 - 1 / 10 : ℝ) (9 / 20 + 1 / 10)
  · refine mul_le_mul_of_nonneg_left ?_ (scaledKernel_nonneg hK.nonneg hh.le _)
    have hu_mem : u ∈ Set.Icc (1 / 3 : ℝ) (1 - 1 / 3) := by constructor <;> linarith [hu.1, hu.2]
    have ht_mem : (9 / 20 : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (1 - 1 / 3) := by norm_num
    have h11_mem : (11 / 20 : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (1 - 1 / 3) := by norm_num
    dsimp only [M, f₀Hat]
    split_ifs with hut
    · rw [slse_eq_slseInterior_of_mem_Icc triweightKernel witnessX witnessY hu_mem,
        slse_eq_slseInterior_of_mem_Icc triweightKernel witnessX witnessY ht_mem]
      exact monotone_slseInterior hK hh₀ witnessX witnessY hut
    · rw [slse_eq_slseInterior_of_mem_Icc triweightKernel witnessX witnessY hu_mem,
        slse_eq_slseInterior_of_mem_Icc triweightKernel witnessX witnessY h11_mem]
      exact monotone_slseInterior hK hh₀ witnessX witnessY (by linarith [hu.2])
  · have hgt : 1 < |(9 / 20 - u) / (1 / 10)| := by
      rw [abs_div, abs_of_pos hh, one_lt_div hh]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu1 | hu2
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    rw [scaledKernel_apply, hK.support_subset _ hgt, mul_zero, zero_mul, zero_mul]

private lemma isotonicOrdered_two_anti {m₀ d : ℝ} (hm₀ : 0 ≤ m₀) (hd : d = (1 / 2 + m₀) / 2) :
    isotonicOrdered ![m₀ + d, 1 / 2 - d] = ![(m₀ + 1 / 2) / 2, (m₀ + 1 / 2) / 2] := by
  refine isotonicOrdered_eq_of_isMinimizer _ (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢) fun g hg ↦ ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h01 : g 0 ≤ g 1 := hg (by norm_num)
  have hg_sub : (m₀ + d - g 0) ^ 2 + (1 / 2 - d - g 1) ^ 2 -
      ((m₀ + d - (m₀ + 1 / 2) / 2) ^ 2 + (1 / 2 - d - (m₀ + 1 / 2) / 2) ^ 2) =
      (g 0 - (m₀ + 1 / 2) / 2) ^ 2 + (g 1 - (m₀ + 1 / 2) / 2) ^ 2 + 2 * m₀ * (g 1 - g 0) := by
    rw [hd]; ring
  have hpos : 0 ≤ (g 0 - (m₀ + 1 / 2) / 2) ^ 2 + (g 1 - (m₀ + 1 / 2) / 2) ^ 2 +
      2 * m₀ * (g 1 - g 0) := by
    have h1 := sq_nonneg (g 0 - (m₀ + 1 / 2) / 2)
    have h2 := sq_nonneg (g 1 - (m₀ + 1 / 2) / 2)
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm₀) (sub_nonneg.mpr h01)
    linarith only [h1, h2, h3]
  linarith only [hg_sub, hpos]

private lemma sum_fun_fin_two {α : Type*} [AddCommMonoid α] (F : (Fin 2 → Fin 2) → α) :
    ∑ k : Fin 2 → Fin 2, F k =
      F (![0, 0] : Fin 2 → Fin 2) + F (![0, 1] : Fin 2 → Fin 2) +
        F (![1, 0] : Fin 2 → Fin 2) + F (![1, 1] : Fin 2 → Fin 2) := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ (![p.1, p.2] : Fin 2 → Fin 2), fun k ↦ (k 0, k 1), fun ⟨_, _⟩ ↦ rfl,
     fun k ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  have hbij := (Fintype.sum_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl)).symm
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  have h00 : e (0, 0) = (![0, 0] : Fin 2 → Fin 2) := rfl
  have h01 : e (0, 1) = (![0, 1] : Fin 2 → Fin 2) := rfl
  have h10 : e (1, 0) = (![1, 0] : Fin 2 → Fin 2) := rfl
  have h11 : e (1, 1) = (![1, 1] : Fin 2 → Fin 2) := rfl
  rw [h00, h01, h10, h11, ← add_assoc]

private lemma sum_pi_fin_two_isotonic_witness {m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hm₀_lt : m₀ < 1 / 2) :
    (∑ k : Fin 2 → Fin 2,
      isotonicOrdered (fun i : Fin 2 ↦
        ![m₀, 1 / 2] i + ![-(1 / 2 + m₀) / 2, (1 / 2 + m₀) / 2] (k i)) 0) =
      3 * m₀ := by
  let d : ℝ := (1 / 2 + m₀) / 2
  have hd : d = (1 / 2 + m₀) / 2 := rfl
  have hneg : -(1 / 2 + m₀) / 2 = -d := by dsimp only [d]; ring
  rw [sum_fun_fin_two (fun k ↦ isotonicOrdered (fun i : Fin 2 ↦
    ![m₀, 1 / 2] i + ![-(1 / 2 + m₀) / 2, (1 / 2 + m₀) / 2] (k i)) 0)]
  have hf00 : (fun i : Fin 2 ↦ ![m₀, 1 / 2] i +
      ![-(1 / 2 + m₀) / 2, (1 / 2 + m₀) / 2] ((![0, 0] : Fin 2 → Fin 2) i)) =
      ![m₀ - d, 1 / 2 - d] := by
    ext i; fin_cases i <;> simp <;> dsimp only [d] <;> ring
  have hf01 : (fun i : Fin 2 ↦ ![m₀, 1 / 2] i +
      ![-(1 / 2 + m₀) / 2, (1 / 2 + m₀) / 2] ((![0, 1] : Fin 2 → Fin 2) i)) =
      ![m₀ - d, 1 / 2 + d] := by
    ext i; fin_cases i <;> simp <;> dsimp only [d] <;> ring
  have hf10 : (fun i : Fin 2 ↦ ![m₀, 1 / 2] i +
      ![-(1 / 2 + m₀) / 2, (1 / 2 + m₀) / 2] ((![1, 0] : Fin 2 → Fin 2) i)) =
      ![m₀ + d, 1 / 2 - d] := by
    ext i; fin_cases i <;> simp <;> dsimp only [d] <;> ring
  have hf11 : (fun i : Fin 2 ↦ ![m₀, 1 / 2] i +
      ![-(1 / 2 + m₀) / 2, (1 / 2 + m₀) / 2] ((![1, 1] : Fin 2 → Fin 2) i)) =
      ![m₀ + d, 1 / 2 + d] := by
    ext i; fin_cases i <;> simp <;> dsimp only [d] <;> ring
  rw [hf00, hf01, hf10, hf11]
  have hiso_mm : isotonicOrdered ![m₀ - d, 1 / 2 - d] = ![m₀ - d, 1 / 2 - d] :=
    isotonicOrdered_of_monotone fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith only [hm₀_lt]
  have hiso_pp : isotonicOrdered ![m₀ + d, 1 / 2 + d] = ![m₀ + d, 1 / 2 + d] :=
    isotonicOrdered_of_monotone fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith only [hm₀_lt]
  have hiso_mp : isotonicOrdered ![m₀ - d, 1 / 2 + d] = ![m₀ - d, 1 / 2 + d] :=
    isotonicOrdered_of_monotone fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; dsimp only [d]; linarith only [hm₀]
  have hiso_pm : isotonicOrdered ![m₀ + d, 1 / 2 - d] = ![(m₀ + 1 / 2) / 2, (m₀ + 1 / 2) / 2] :=
    isotonicOrdered_two_anti hm₀ hd
  rw [hiso_mm, hiso_pp, hiso_mp, hiso_pm]
  simp only [Matrix.cons_val_zero]
  dsimp only [d]; ring

private lemma witness_integral_slse_star :
    ∫ eStar, slseInterior triweightKernel (1 / 10) witnessX
        (fun i ↦ slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (witnessX i) + eStar i)
        (9 / 20)
      ∂bootstrapSampleLaw (Fin 2) (centeredResidual triweightKernel (1 / 3) witnessX witnessY) =
      (3 / 4 : ℝ) * integratedKernel triweightKernel (-3 / 5) := by
  have hK := isSmoothSymmKernel_triweightKernel
  have hh : (0 : ℝ) < 1 / 10 := by norm_num
  have hm₀_pos : 0 < integratedKernel triweightKernel (-3 / 5) :=
    integratedKernel_triweightKernel_pos (by norm_num)
  have hm₀_lt : integratedKernel triweightKernel (-3 / 5) < 1 / 2 :=
    integratedKernel_triweightKernel_lt_half (by norm_num)
  have hx0_val : slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (witnessX 0) =
      integratedKernel triweightKernel (-3 / 5) := by
    rw [witness_f0Hat_int (witnessX 0) (by simp [witnessX]; norm_num)]
    have harg : (witnessX 0 - 3 / 5) / (1 / 3) = -3 / 5 := by simp [witnessX]; norm_num
    rw [harg]
  have hIK0 := integratedKernel_triweightKernel_zero
  have hx1_val : slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (witnessX 1) = 1 / 2 := by
    rw [witness_f0Hat_int (witnessX 1) (by simp [witnessX]; norm_num)]
    have harg : (witnessX 1 - 3 / 5) / (1 / 3) = 0 := by simp [witnessX]
    rw [harg, hIK0]
  have hr0 : centeredResidual triweightKernel (1 / 3) witnessX witnessY 0 =
      -(1 / 2 + integratedKernel triweightKernel (-3 / 5)) / 2 := by
    simp only [centeredResidual_apply, slseResidual_apply, Fin.sum_univ_two, hx0_val, hx1_val]
    have hy0' : witnessY 0 = 0 := rfl
    have hy1' : witnessY 1 = 1 := rfl
    rw [hy0', hy1']; ring
  have hr1 : centeredResidual triweightKernel (1 / 3) witnessX witnessY 1 =
      (1 / 2 + integratedKernel triweightKernel (-3 / 5)) / 2 := by
    simp only [centeredResidual_apply, slseResidual_apply, Fin.sum_univ_two, hx0_val, hx1_val]
    have hy0' : witnessY 0 = 0 := rfl
    have hy1' : witnessY 1 = 1 := rfl
    rw [hy0', hy1']; ring
  have hslse_t : ∀ yStar : Fin 2 → ℝ,
      slseInterior triweightKernel (1 / 10) witnessX yStar (9 / 20) =
        isotonicOrdered yStar 0 := fun yStar ↦ by
    rw [slseInterior_eq_sum hK hh (by omega) witnessX yStar (9 / 20), witness_sort_eq]
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add]
    have hx1 : witnessX ⟨1, by omega⟩ = 3 / 5 := rfl
    rw [hx1, scaledIntegratedKernel_eq_integratedKernel_div triweightKernel hh,
      integratedKernel_eq_zero_of_le_neg_one hK (by norm_num), mul_zero, add_zero]
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [Function.comp_id, h0]
  have hs_meas : Measurable (fun eStar : Fin 2 → ℝ ↦
      slseInterior triweightKernel (1 / 10) witnessX
        (fun i ↦ slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (witnessX i) + eStar i)
        (9 / 20)) :=
    Measurable.comp
      (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        slseInterior triweightKernel (1 / 10) p.1 p.2 (9 / 20))
      (f := fun eStar : Fin 2 → ℝ ↦
        (witnessX,
          fun i ↦ slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (witnessX i) + eStar i))
      (measurable_slseInterior_eval hK hh (9 / 20))
      (measurable_const.prodMk
        (continuous_pi fun i ↦ continuous_const.add (continuous_apply i)).measurable)
  rw [integral_bootstrapSampleLaw hs_meas.stronglyMeasurable]
  simp only [Fintype.card_fin, smul_eq_mul]
  have hf_at : ∀ i : Fin 2,
      slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (witnessX i) =
        ![integratedKernel triweightKernel (-3 / 5), 1 / 2] i := fun i ↦ by
    fin_cases i <;> [exact hx0_val; exact hx1_val]
  have hr_at : ∀ j : Fin 2,
      centeredResidual triweightKernel (1 / 3) witnessX witnessY j =
        ![-(1 / 2 + integratedKernel triweightKernel (-3 / 5)) / 2,
          (1 / 2 + integratedKernel triweightKernel (-3 / 5)) / 2] j := fun j ↦ by
    fin_cases j <;> [exact hr0; exact hr1]
  have hk_eval : ∀ k : Fin 2 → Fin 2,
      slseInterior triweightKernel (1 / 10) witnessX
          (fun i ↦ slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (witnessX i) +
            centeredResidual triweightKernel (1 / 3) witnessX witnessY (k i)) (9 / 20) =
        isotonicOrdered (fun i : Fin 2 ↦
          ![integratedKernel triweightKernel (-3 / 5), 1 / 2] i +
            ![-(1 / 2 + integratedKernel triweightKernel (-3 / 5)) / 2,
              (1 / 2 + integratedKernel triweightKernel (-3 / 5)) / 2] (k i)) 0 := fun k ↦ by
    rw [hslse_t]
    refine congrArg (fun v ↦ isotonicOrdered v 0) (funext fun i ↦ ?_)
    rw [hf_at i, hr_at (k i)]
  have hsum_congr : (∑ k : Fin 2 → Fin 2,
      slseInterior triweightKernel (1 / 10) witnessX
        (fun i ↦ slse triweightKernel (1 / 3) (1 / 3) witnessX witnessY (witnessX i) +
          (fun i ↦ centeredResidual triweightKernel (1 / 3) witnessX witnessY (k i)) i)
        (9 / 20)) =
      ∑ k : Fin 2 → Fin 2, isotonicOrdered (fun i : Fin 2 ↦
        ![integratedKernel triweightKernel (-3 / 5), 1 / 2] i +
          ![-(1 / 2 + integratedKernel triweightKernel (-3 / 5)) / 2,
            (1 / 2 + integratedKernel triweightKernel (-3 / 5)) / 2] (k i)) 0 :=
    Finset.sum_congr rfl fun k _ ↦ hk_eval k
  rw [hsum_congr, sum_pi_fin_two_isotonic_witness hm₀_pos.le hm₀_lt]
  push_cast; ring

/-- Concrete finite-sample erratum witness for `SLSE.tex` eq. (27) (`\label{variance_bias_decomp}`,
lines 522--525): on the strictly increasing sample $x = (2/5, 3/5)$, $y = (0, 1)$ with the
triweight kernel, $h = 1/10$, $h_0 = 1/3$, $t = 9/20$, and target $f_0(u) = u$, the cross term
$2 (\int K_h(t - u)\,\tilde f_{nh_0}(u)\,\mathrm{d}u - \tilde f_{nh_0}(t)) \mathbb{E}^*[A]$ is
strictly negative (hence nonzero), so `bootstrapMSE` differs from the two-term variance-plus-bias
sum, and $\tilde f_{nh_0}(t) \ne f_0(t)$ so the second term also differs when centered at $f_0(t)$
instead of $\tilde f_{nh_0}(t)$. -/
theorem bootstrapMSE_ne_variance_plus_bias_witness :
    let x : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let y : Fin 2 → ℝ := ![0, 1]
    let f₀ : ℝ → ℝ := id
    let K := triweightKernel
    let h : ℝ := 1 / 10
    let h₀ : ℝ := 1 / 3
    let t : ℝ := 9 / 20
    let f₀Hat := slse K h₀ h₀ x y
    let varTerm := ∫ eStar,
      (∫ u, scaledKernel K h (t - u) *
        (isotonicStepFun x (fun i ↦ f₀Hat (x i) + eStar i) u - f₀Hat u)) ^ 2
      ∂bootstrapSampleLaw (Fin 2) (centeredResidual K h₀ x y)
    let biasTermHat := ((∫ u, scaledKernel K h (t - u) * f₀Hat u) - f₀Hat t) ^ 2
    let biasTermTrue := ((∫ u, scaledKernel K h (t - u) * f₀Hat u) - f₀ t) ^ 2
    bootstrapMSE K h h₀ x y t ≠ varTerm + biasTermHat ∧ f₀Hat t ≠ f₀ t ∧
      varTerm + biasTermHat ≠ varTerm + biasTermTrue := by
  intro x y f₀ K h h₀ t f₀Hat varTerm biasTermHat biasTermTrue
  have hK := isSmoothSymmKernel_triweightKernel
  have hh : (0 : ℝ) < h := by dsimp only [h]; norm_num
  have hh₀ : (0 : ℝ) < h₀ := by dsimp only [h₀]; norm_num
  have hh₀_half : h₀ ≤ 1 / 2 := by dsimp only [h₀]; norm_num
  have hx_eq : x = witnessX := rfl
  have hy_eq : y = witnessY := rfl
  have hdecomp := bootstrapMSE_eq_decomp hK hh hh₀ hh₀_half x y t
  have hf₀Hat_t : f₀Hat t = integratedKernel triweightKernel (-9 / 20) := by
    dsimp only [f₀Hat, K, h₀, t]
    rw [hx_eq, hy_eq, witness_f0Hat_int (9 / 20) (by norm_num)]; norm_num
  have hm₀_lt_f₀Hat_t : integratedKernel triweightKernel (-3 / 5) < f₀Hat t := by
    rw [hf₀Hat_t]
    have hgap : 0 < ∫ u in (-3 / 5 : ℝ)..(-9 / 20 : ℝ), triweightKernel u := by
      have hmin : (35 / 32 : ℝ) * (1 - (3 / 5 : ℝ) ^ 2) ^ 3 * ((-9 / 20 : ℝ) - (-3 / 5)) ≤
          ∫ u in (-3 / 5 : ℝ)..(-9 / 20 : ℝ), triweightKernel u := by
        calc (35 / 32 : ℝ) * (1 - (3 / 5 : ℝ) ^ 2) ^ 3 * ((-9 / 20 : ℝ) - (-3 / 5))
            = ∫ _u in (-3 / 5 : ℝ)..(-9 / 20 : ℝ),
                (35 / 32 : ℝ) * (1 - (3 / 5 : ℝ) ^ 2) ^ 3 := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ u in (-3 / 5 : ℝ)..(-9 / 20 : ℝ), triweightKernel u :=
              intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                (hK.continuous.intervalIntegrable _ _) fun u hu ↦ by
                  have habs : |u| ≤ 3 / 5 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
                  rw [triweightKernel_apply, ite_eq_left (by linarith)]
                  have hsq : u ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith [abs_le.mp habs]
                  have h1u : 1 - (3 / 5 : ℝ) ^ 2 ≤ 1 - u ^ 2 := by linarith
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1u 3)
                    (by norm_num)
      linarith only [hmin, show (0 : ℝ) <
        (35 / 32 : ℝ) * (1 - (3 / 5 : ℝ) ^ 2) ^ 3 * ((-9 / 20 : ℝ) - (-3 / 5)) by norm_num]
    have heq : integratedKernel triweightKernel (-9 / 20) -
        integratedKernel triweightKernel (-3 / 5) =
        ∫ u in (-3 / 5 : ℝ)..(-9 / 20 : ℝ), triweightKernel u := by
      rw [integratedKernel_apply, integratedKernel_apply,
        intervalIntegral.integral_of_le (by norm_num),
        ← Set.Iic_union_Ioc_eq_Iic (by norm_num : (-3 / 5 : ℝ) ≤ -9 / 20),
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hK.integrable.integrableOn hK.integrable.integrableOn]
      ring
    linarith only [hgap, heq]
  have hB_pos : 0 < (∫ u, scaledKernel K h (t - u) * f₀Hat u) - f₀Hat t := by
    dsimp only [K, h, h₀, t, f₀Hat]; rw [hx_eq, hy_eq]; exact witness_convF0_sub_pos
  have hf₀_cont : Continuous f₀Hat := continuous_slse hK hh₀ hh₀_half x y
  have hconvF₀_int : Integrable (fun u ↦ scaledKernel K h (t - u) * f₀Hat u) volume :=
    integrable_scaledKernel_mul_cont hK hh hf₀_cont t
  let A : (Fin 2 → ℝ) → ℝ := fun eStar ↦
    ∫ u, scaledKernel K h (t - u) * (isotonicStepFun x (fun i ↦ f₀Hat (x i) + eStar i) u - f₀Hat u)
  have hA_eq : ∀ eStar : Fin 2 → ℝ,
      A eStar = slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t -
        (∫ u, scaledKernel K h (t - u) * f₀Hat u) := fun eStar ↦
    slse_fluct_integral_eq hK hh x f₀Hat t hconvF₀_int eStar
  have hs_meas : Measurable (fun eStar : Fin 2 → ℝ ↦
      slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t) :=
    Measurable.comp
      (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ slseInterior K h p.1 p.2 t)
      (f := fun eStar : Fin 2 → ℝ ↦ (x, fun i ↦ f₀Hat (x i) + eStar i))
      (measurable_slseInterior_eval hK hh t)
      (measurable_const.prodMk
        (continuous_pi fun i ↦ continuous_const.add (continuous_apply i)).measurable)
  have hEA_eq : ∫ eStar, A eStar ∂bootstrapSampleLaw (Fin 2) (centeredResidual K h₀ x y) =
      (3 / 4 : ℝ) * integratedKernel triweightKernel (-3 / 5) -
        (∫ u, scaledKernel K h (t - u) * f₀Hat u) := by
    have heq_f : A = fun eStar ↦ slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t -
        (∫ u, scaledKernel K h (t - u) * f₀Hat u) := funext hA_eq
    have hs_int : Integrable (fun eStar ↦ slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t)
        (bootstrapSampleLaw (Fin 2) (centeredResidual K h₀ x y)) :=
      integrable_bootstrapSampleLaw_fin _ hs_meas
    rw [heq_f, integral_sub hs_int (integrable_const _)]
    have hstar : ∫ eStar, slseInterior K h x (fun i ↦ f₀Hat (x i) + eStar i) t
          ∂bootstrapSampleLaw (Fin 2) (centeredResidual K h₀ x y) =
        (3 / 4 : ℝ) * integratedKernel triweightKernel (-3 / 5) := by
      dsimp only [K, h, h₀, t, f₀Hat]; rw [hx_eq, hy_eq]; exact witness_integral_slse_star
    rw [hstar, integral_const, probReal_univ, one_smul]
  have hm₀_pos : 0 < integratedKernel triweightKernel (-3 / 5) :=
    integratedKernel_triweightKernel_pos (by norm_num)
  have hEA_neg : ∫ eStar, A eStar
      ∂bootstrapSampleLaw (Fin 2) (centeredResidual K h₀ x y) < 0 := by
    rw [hEA_eq]
    linarith only [hm₀_pos, hm₀_lt_f₀Hat_t, hB_pos]
  have hcross_neg : 2 * ((∫ u, scaledKernel K h (t - u) * f₀Hat u) - f₀Hat t) *
      (∫ eStar, A eStar ∂bootstrapSampleLaw (Fin 2) (centeredResidual K h₀ x y)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos zero_lt_two hB_pos) hEA_neg
  have hf₀Hat_lt : f₀Hat t < 9 / 20 := by
    rw [hf₀Hat_t]
    have hsub := integratedKernel_zero_sub (by norm_num : (-9 / 20 : ℝ) ≤ 0)
    have hlb : (2 : ℝ) / 5 < ∫ u in (-9 / 20 : ℝ)..0, triweightKernel u := by
      rw [integral_triweightKernel_to_zero (by norm_num) (by norm_num)]; norm_num
    have hIK0 := integratedKernel_triweightKernel_zero
    linarith only [hsub, hlb, hIK0]
  have hf₀Hat_ne : f₀Hat t ≠ f₀ t := by
    have hf₀_val : f₀ t = 9 / 20 := rfl
    rw [hf₀_val]
    exact hf₀Hat_lt.ne
  have hconv_ub : (∫ u, scaledKernel K h (t - u) * f₀Hat u) ≤
      (1 / 2 : ℝ) * f₀Hat t + (1 / 2 : ℝ) * f₀Hat (11 / 20) := by
    dsimp only [K, h, h₀, t, f₀Hat]; rw [hx_eq, hy_eq]; exact witness_convF0_le_half_sum
  have hf11_lt2 : f₀Hat (11 / 20) < 9 / 20 := by
    dsimp only [f₀Hat, K, h₀]
    rw [hx_eq, hy_eq, witness_f0Hat_int (11 / 20) (by norm_num)]
    have harg : ((11 / 20 : ℝ) - 3 / 5) / (1 / 3) = -3 / 20 := by norm_num
    rw [harg]
    have hsub := integratedKernel_zero_sub (by norm_num : (-3 / 20 : ℝ) ≤ 0)
    have hlb : (1 : ℝ) / 10 < ∫ u in (-3 / 20 : ℝ)..0, triweightKernel u := by
      rw [integral_triweightKernel_to_zero (by norm_num) (by norm_num)]; norm_num
    have hIK0 := integratedKernel_triweightKernel_zero
    linarith only [hsub, hlb, hIK0]
  refine ⟨?_, hf₀Hat_ne, fun heq ↦ ?_⟩
  · have hlt : bootstrapMSE K h h₀ x y t < varTerm + biasTermHat := by
      dsimp only [varTerm, biasTermHat, f₀Hat, K, A] at hcross_neg ⊢
      rw [hdecomp]
      linarith only [hcross_neg]
    exact hlt.ne
  · have hsq : ((∫ u, scaledKernel K h (t - u) * f₀Hat u) - f₀Hat t) ^ 2 =
        ((∫ u, scaledKernel K h (t - u) * f₀Hat u) - f₀ t) ^ 2 :=
      add_left_cancel heq
    have hf₀_val : f₀ t = 9 / 20 := rfl
    rw [hf₀_val] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
    · exact hf₀Hat_ne (by rw [hf₀_val]; linarith only [h1])
    · linarith only [h2, hconv_ub, hf₀Hat_lt, hf11_lt2]

end ResidualsAndBootstrap

/-! ### Lake Mendota Data Transformation (Section 5) -/

section LakeMendota

/-- Rescaling of Lake Mendota observation years (`1854` through `2010`, $n = 157$ consecutive years)
into $(0, 1)$ via $(t - 1853) / 158$ (`SLSE.tex` Section 5). -/
noncomputable def mendotaRescaleX (year : ℝ) : ℝ := (year - 1853) / 158

/-- Unfolding lemma for `mendotaRescaleX`. -/
lemma mendotaRescaleX_def (year : ℝ) : mendotaRescaleX year = (year - 1853) / 158 := rfl

/-- Pointwise evaluation of `mendotaRescaleX`. -/
@[simp, grind =]
lemma mendotaRescaleX_apply (year : ℝ) : mendotaRescaleX year = (year - 1853) / 158 := rfl

/-- Reversal of the response vector $Y_i := Y_{n - 1 - i}$ turning a downward trend into an upward
trend (`SLSE.tex` Section 5). -/
def mendotaReverseY {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ := y ⟨n - 1 - i.val, by omega⟩

/-- Unfolding lemma for `mendotaReverseY`. -/
lemma mendotaReverseY_def {n : ℕ} (y : Fin n → ℝ) :
    mendotaReverseY y = fun i ↦ y ⟨n - 1 - i.val, by omega⟩ := rfl

/-- Pointwise evaluation of `mendotaReverseY`. -/
@[simp, grind =]
lemma mendotaReverseY_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    mendotaReverseY y i = y ⟨n - 1 - i.val, by omega⟩ := rfl

/-- For the 157 Lake Mendota years $1854 + i$ ($i : \mathrm{Fin}\,157$), the rescaled covariates
equal $(i + 1) / 158 \in (0, 1)$ and are strictly increasing. -/
theorem mendotaRescaleX_mem_Ioo (i : Fin 157) :
    mendotaRescaleX (1854 + (i.val : ℝ)) = ((i.val : ℝ) + 1) / 158 ∧
      mendotaRescaleX (1854 + (i.val : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hi : mendotaRescaleX (1854 + (i.val : ℝ)) = ((i.val : ℝ) + 1) / 158 := by
    rw [mendotaRescaleX_apply]; ring
  have h157 : (i.val : ℝ) < 157 := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg i.val
  refine ⟨hi, ?_⟩
  rw [hi]
  exact ⟨by positivity, by linarith⟩

/-- Reversing a nonincreasing (antitone) sequence via `mendotaReverseY` produces a nondecreasing
(monotone) sequence suitable for isotonic regression. -/
theorem monotone_mendotaReverseY_of_antitone {n : ℕ} {y : Fin n → ℝ} (hy : Antitone y) :
    Monotone (mendotaReverseY y) := fun i j hij ↦ by
  simp only [mendotaReverseY_apply]
  exact hy (Fin.mk_le_mk.mpr (by omega))

end LakeMendota

end Papers.arxiv_2303_17988
