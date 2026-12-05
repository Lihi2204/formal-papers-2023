module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Bennedsen, Eric Hillebrand, Siem Jan
   Koopman, "A Regression-Based Approach to the CO2 Airborne Fraction: Enhancing Statistical
   Precision and Tackling Zero Emissions", arXiv:2311.01053 (v1),
   https://arxiv.org/abs/2311.01053v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
public import Papers.arxiv_2311_01053.Model

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Deterministic-Trend Moments, Failure of a General CLT, and Gaussian Law of the Ratio Estimator

This module formalizes under standard Lean axioms the deterministic-trend ($x_t = 0$,
$z_t = z_0 + b t$) behavior of the ratio-based airborne fraction estimator $\hat{\alpha}_1$ and
Proposition S4 in Section S1 of Bennedsen,
Hillebrand, and Koopman (`arXiv:2311.01053v1`).

## Main declarations

- **Deterministic-trend moments, $T^{-2}$ variance scaling, and summand degeneracy**:
  `integral_ratioEstimator_deterministicTrend`,
  `variance_ratioEstimator_deterministicTrend`,
  `summable_inv_linearTrend_sq`,
  `tendsto_mul_sq_variance_ratioEstimator_deterministicTrend`, and
  `tendstoInMeasure_div_linearTrend`.
- **Failure of a general central limit theorem and skewness analysis (Proposition S4(i))**:
  `exists_not_tendstoInDistribution_gaussianReal_of_nonzero_trend`,
  `tendsto_integral_cube_ratioSum_eq_mul_tsum`,
  `not_tendstoInDistribution_gaussianReal_of_integral_cube_ne_zero`,
  `exists_linearTrend_tsum_cube_eq_zero`, and
  `tsum_inv_linearTrend_cube_ne_zero`.
- **Exact and asymptotic normality under Gaussian disturbances (Proposition S4(ii))**:
  `hasLaw_ratioSum_gaussianReal`,
  `tendstoInDistribution_ratioSum_gaussianReal`,
  `hasLaw_mul_ratioEstimator_sub_gaussianReal`, and
  `tendstoInDistribution_mul_ratioEstimator_sub_gaussianReal`.

## Source correspondence

All references point to `AF_analysis_NCC_v50_joint_R2_arxiv.tex`
(`arXiv:2311.01053v1`, strictly before `\end{document}`):
- Section S1, deterministic-trend mean, variance, scaling, and summand convergence in probability
  (lines 772–785):
  `integral_ratioEstimator_deterministicTrend`,
  `variance_ratioEstimator_deterministicTrend`,
  `summable_inv_linearTrend_sq`,
  `tendsto_mul_sq_variance_ratioEstimator_deterministicTrend`,
  `tendstoInMeasure_div_linearTrend`.
- Section S1, Proposition S4(i)  and skewness calculation (lines 786–809):
  `exists_not_tendstoInDistribution_gaussianReal_of_nonzero_trend`,
  `tendsto_integral_cube_ratioSum_eq_mul_tsum`,
  `not_tendstoInDistribution_gaussianReal_of_integral_cube_ne_zero`,
  `exists_linearTrend_tsum_cube_eq_zero`,
  `tsum_inv_linearTrend_cube_ne_zero`.
- Section S1, Proposition S4(ii)  and centered estimator inference corollaries
  (lines 791–800, 810–825):
  `hasLaw_ratioSum_gaussianReal`,
  `tendstoInDistribution_ratioSum_gaussianReal`,
  `hasLaw_mul_ratioEstimator_sub_gaussianReal`,
  `tendstoInDistribution_mul_ratioEstimator_sub_gaussianReal`.

## Formalization Notes

- Section S1, line 808 in the proof of Proposition S4(i) (`arXiv:2311.01053v1`) states without
  qualification on $z_0$ that $c_3 = \sum_{t=1}^\infty (z_0 + b t)^{-3} \neq 0$ whenever $b \neq 0$.
  When $z_0 + b t$ changes sign across $t \ge 1$, the alternating odd powers can cancel exactly even
  with $z_0 + b t \neq 0$ for all $t \ge 1$: `exists_linearTrend_tsum_cube_eq_zero` constructs an
  explicit parameter pair $(z_0, b)$ with $b = 1$, $z_0 \in (-11/4, -9/4)$, and $c_3 = 0$.
  `tsum_inv_linearTrend_cube_ne_zero` establishes $c_3 \neq 0$ under the sharp uniform-sign
  condition $0 < 1 + z_0 / b$, while
  `exists_not_tendstoInDistribution_gaussianReal_of_nonzero_trend` proves Proposition S4(i)
  unconditionally for all $z_0 \in \mathbb{R}$ and $b \neq 0$ via Rademacher characteristic
  functions.
-/

public section

namespace Papers.arxiv_2311_01053

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Deterministic-Trend Mean, Variance, Scaling, and Summand Degeneracy -/

section DeterministicTrendMoments

private lemma ratioEstimator_deterministicTrend_sub_eq
    {Ω : Type*} {u : ℕ → Ω → ℝ} {z₀ b α : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hz : ∀ t ∈ Finset.Icc 1 T, z₀ + b * (t : ℝ) ≠ 0) (ω : Ω) :
    ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
      (fun t ↦ z₀ + b * (t : ℝ)) T - α =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (z₀ + b * (t : ℝ))⁻¹ * u t ω := by
  have hsub := ratioEstimator_sub_eq
    (G := fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω) (E := fun t ↦ z₀ + b * (t : ℝ)) hT hz α
  have hres : ∑ t ∈ Finset.Icc 1 T,
      regressionResidual (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
        (fun t ↦ z₀ + b * (t : ℝ)) α t / (z₀ + b * (t : ℝ)) =
      ∑ t ∈ Finset.Icc 1 T, (z₀ + b * (t : ℝ))⁻¹ * u t ω :=
    Finset.sum_congr rfl fun t _ ↦ by rw [regressionResidual_def]; ring
  rwa [hres] at hsub

/-- Exact unbiasedness $\mathbb{E}[\hat{\alpha}_1] = \alpha$ under a deterministic linear time
trend $z_t = z_0 + b t$ ($T \ge 1$, $z_0 + b t \neq 0$ for $1 \le t \le T$,
$\mathbb{E}[u_t] = 0$). -/
theorem integral_ratioEstimator_deterministicTrend
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b α : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hz : ∀ t ∈ Finset.Icc 1 T, z₀ + b * (t : ℝ) ≠ 0)
    (hu_int : ∀ t ∈ Finset.Icc 1 T, Integrable (u t) P)
    (hu_mean : ∀ t ∈ Finset.Icc 1 T, ∫ ω, u t ω ∂P = 0) :
    ∫ ω, ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
      (fun t ↦ z₀ + b * (t : ℝ)) T ∂P = α := by
  have heq : (fun ω ↦ ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
      (fun t ↦ z₀ + b * (t : ℝ)) T) =
      fun ω ↦ α + (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (z₀ + b * (t : ℝ))⁻¹ * u t ω :=
    funext fun ω ↦ eq_add_of_sub_eq' (ratioEstimator_deterministicTrend_sub_eq hT hz ω)
  rw [heq]
  have hint_sum : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, (z₀ + b * (t : ℝ))⁻¹ * u t ω) P :=
    integrable_finsetSum _ fun t ht ↦ (hu_int t ht).const_mul _
  rw [integral_add (integrable_const α) (hint_sum.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_finsetSum _
      fun t ht ↦ (hu_int t ht).const_mul _]
  have hzero : ∑ t ∈ Finset.Icc 1 T, ∫ ω, (z₀ + b * (t : ℝ))⁻¹ * u t ω ∂P = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by rw [integral_const_mul, hu_mean t ht, mul_zero]
  rw [hzero, mul_zero, add_zero]

/-- Exact finite-sample variance
$\mathrm{Var}(\hat{\alpha}_1) = T^{-2} \sigma_u^2 \sum_{t=1}^T (z_0 + b t)^{-2}$ under a
deterministic linear trend $z_t = z_0 + b t$ and independent disturbances $u_t$ with variance
$\sigma_u^2$. -/
theorem variance_ratioEstimator_deterministicTrend
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b α σSq : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hz : ∀ t ∈ Finset.Icc 1 T, z₀ + b * (t : ℝ) ≠ 0)
    (hu_indep : iIndepFun u P) (hu_L2 : ∀ t ∈ Finset.Icc 1 T, MemLp (u t) 2 P)
    (hu_var : ∀ t ∈ Finset.Icc 1 T, Var[u t; P] = σSq) :
    Var[fun ω ↦ ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
      (fun t ↦ z₀ + b * (t : ℝ)) T; P] =
      (T : ℝ)⁻¹ ^ 2 * σSq * ∑ t ∈ Finset.Icc 1 T, ((z₀ + b * (t : ℝ)) ^ 2)⁻¹ := by
  have heq : (fun ω ↦ ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
      (fun t ↦ z₀ + b * (t : ℝ)) T) =
      fun ω ↦ α + ∑ t ∈ Finset.Icc 1 T, ((T : ℝ)⁻¹ * (z₀ + b * (t : ℝ))⁻¹) * u t ω := by
    ext ω
    have hsub := ratioEstimator_deterministicTrend_sub_eq (u := u) (α := α) hT hz ω
    rw [Finset.mul_sum] at hsub
    have hsum_eq : ∑ t ∈ Finset.Icc 1 T, (T : ℝ)⁻¹ * ((z₀ + b * (t : ℝ))⁻¹ * u t ω) =
        ∑ t ∈ Finset.Icc 1 T, ((T : ℝ)⁻¹ * (z₀ + b * (t : ℝ))⁻¹) * u t ω :=
      Finset.sum_congr rfl fun t _ ↦ by ring
    linarith
  have hsum_aesm : AEStronglyMeasurable
      (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ((T : ℝ)⁻¹ * (z₀ + b * (t : ℝ))⁻¹) * u t ω) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun t ht ↦
      (hu_L2 t ht).aestronglyMeasurable.const_mul _
  rw [heq, variance_const_add hsum_aesm α, ← Finset.sum_fn,
    IndepFun.variance_sum (fun t ht ↦ (hu_L2 t ht).const_mul _)
      (fun i _ j _ hij ↦ (hu_indep.indepFun hij).comp
        (continuous_const_mul _).measurable (continuous_const_mul _).measurable)]
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      Var[fun ω ↦ ((T : ℝ)⁻¹ * (z₀ + b * (t : ℝ))⁻¹) * u t ω; P] =
        ((T : ℝ)⁻¹ ^ 2 * σSq) * ((z₀ + b * (t : ℝ)) ^ 2)⁻¹ := by
    intro t ht
    rw [variance_const_mul, hu_var t ht, mul_pow, inv_pow (z₀ + b * (t : ℝ)) 2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

private lemma summable_inv_nat_sq : Summable (fun t : ℕ ↦ ((t : ℝ)⁻¹) ^ 2) := by
  simpa only [one_div, inv_pow] using Real.summable_one_div_nat_pow.mpr one_lt_two

/-- Summability of $(z_0 + b t)^{-2}$ for $b \neq 0$ (Section S1, line 780). -/
theorem summable_inv_linearTrend_sq {z₀ b : ℝ} (hb : b ≠ 0) :
    Summable (fun t : ℕ ↦ ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2)⁻¹) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (|z₀| / |b|)
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hdom : Summable (fun t : ℕ ↦ (4 / b ^ 2) * ((t + 1 : ℝ)⁻¹) ^ 2) := by
    refine ((summable_inv_nat_sq.comp_injective Nat.succ_injective).mul_left (4 / b ^ 2)).congr
      fun t ↦ ?_
    simp [Nat.cast_succ]
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * K)] with t ht
  have ht1_pos : (0 : ℝ) < (t + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  have hz₀_le : |z₀| ≤ (|b| / 2) * ((t + 1 : ℕ) : ℝ) := by
    have h2K_le : 2 * (K : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast (show 2 * K ≤ t + 1 by omega)
    have hmul : |z₀| ≤ (K : ℝ) * |b| := (div_le_iff₀ hb_pos).mp hK
    nlinarith
  have hlow : (|b| / 2) * ((t + 1 : ℕ) : ℝ) ≤ |z₀ + b * ((t + 1 : ℕ) : ℝ)| := by
    have htri : |b| * ((t + 1 : ℕ) : ℝ) - |z₀| ≤ |b * ((t + 1 : ℕ) : ℝ) + z₀| := by
      simpa only [abs_mul, Nat.abs_cast, abs_neg, sub_neg_eq_add] using
        abs_sub_abs_le_abs_sub (b * ((t + 1 : ℕ) : ℝ)) (-z₀)
    rw [add_comm z₀]
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq_le : (b ^ 2 / 4) * ((t + 1 : ℕ) : ℝ) ^ 2 ≤ (z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2 := by
    have hsq : ((|b| / 2) * ((t + 1 : ℕ) : ℝ)) ^ 2 ≤ (z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity)])
    calc (b ^ 2 / 4) * ((t + 1 : ℕ) : ℝ) ^ 2
        = ((|b| / 2) * ((t + 1 : ℕ) : ℝ)) ^ 2 := by rw [mul_pow, div_pow, sq_abs]; norm_num
      _ ≤ (z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2 := hsq
  refine (inv_anti₀ (by positivity) hsq_le).trans_eq ?_
  rw [mul_inv, inv_div, ← inv_pow, Nat.cast_succ]

private lemma sum_Icc_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (g : ℕ → α) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, g t = ∑ t ∈ Finset.range T, g (t + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 T (c := 1)]
  simp only [Finset.Ico_add_one_right_eq_Icc]

/-- Asymptotic variance scaling $T^2 \mathrm{Var}(\hat{\alpha}_1) \to \sigma_u^2 c$ as
$T \to \infty$, where $c = \sum_{t=1}^\infty (z_0 + b t)^{-2}$ (Section S1, lines 778–780). -/
theorem tendsto_mul_sq_variance_ratioEstimator_deterministicTrend
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b α σSq : ℝ} (hb : b ≠ 0)
    (hz : ∀ t : ℕ, 1 ≤ t → z₀ + b * (t : ℝ) ≠ 0)
    (hu_indep : iIndepFun u P) (hu_L2 : ∀ t, MemLp (u t) 2 P)
    (hu_var : ∀ t, Var[u t; P] = σSq) :
    Tendsto
      (fun T : ℕ ↦
        (T : ℝ) ^ 2 * Var[fun ω ↦ ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
          (fun t ↦ z₀ + b * (t : ℝ)) T; P])
      atTop (𝓝 (σSq * ∑' t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2)⁻¹)) := by
  have h_tsum :
      Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, ((z₀ + b * (t : ℝ)) ^ 2)⁻¹)
        atTop (𝓝 (∑' t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2)⁻¹)) := by
    simp_rw [sum_Icc_eq_sum_range_succ (fun t ↦ ((z₀ + b * (t : ℝ)) ^ 2)⁻¹)]
    exact (summable_inv_linearTrend_sq hb).hasSum.tendsto_sum_nat
  refine (h_tsum.const_mul σSq).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  rw [variance_ratioEstimator_deterministicTrend hT (fun t ht ↦ hz t (Finset.mem_Icc.mp ht).1)
    hu_indep (fun t _ ↦ hu_L2 t) (fun t _ ↦ hu_var t)]
  field_simp [hT_ne]

/-- Summand degeneracy $\frac{u_t}{z_0 + b t} \stackrel{p}{\to} 0$ as $t \to \infty$ under a
nonzero deterministic trend $b \neq 0$ and identically distributed disturbances (Section S1,
line 784). -/
theorem tendstoInMeasure_div_linearTrend
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b : ℝ} (hb : b ≠ 0)
    (hu_ident : ∀ t, IdentDistrib (u (t + 1)) (u 1) P P) :
    TendstoInMeasure P
      (fun (t : ℕ) ω ↦ u (t + 1) ω / (z₀ + b * ((t + 1 : ℕ) : ℝ))) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let μ₁ : Measure ℝ := P.map (fun ω ↦ |u 1 ω|)
  have hu1_abs : AEMeasurable (fun ω ↦ |u 1 ω|) P :=
    continuous_abs.measurable.comp_aemeasurable (hu_ident 0).aemeasurable_snd
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hu1_abs).mpr inferInstance
  let A : ℕ → Set ℝ := fun k ↦ Set.Ici (k : ℝ)
  have hA_anti : Antitone A := fun _ _ hk _ hx ↦ (Nat.cast_le.mpr hk).trans hx
  have hA_inter : ⋂ k : ℕ, A k = ∅ := by
    ext x
    simp only [mem_iInter, A, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt x
  have hA_lim : Tendsto (fun k : ℕ ↦ μ₁ (A k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_Ici : MeasurableSet (A k)).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ₁ _⟩
    rwa [hA_inter, measure_empty] at h
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp hA_lim) δ hδ
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  obtain ⟨N, hN⟩ := exists_nat_gt (((K : ℝ) / ε + |z₀| + 1) / |b|)
  refine ⟨N, fun t ht ↦ ?_⟩
  have hbt : (K : ℝ) / ε + |z₀| + 1 < |b| * ((t + 1 : ℕ) : ℝ) := by
    have hlt := (div_lt_iff₀ hb_pos).mp hN
    have hN_le : (N : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith
  have hd_gt : (K : ℝ) / ε + 1 < |z₀ + b * ((t + 1 : ℕ) : ℝ)| := by
    have htri : |b| * ((t + 1 : ℕ) : ℝ) - |z₀| ≤ |b * ((t + 1 : ℕ) : ℝ) + z₀| := by
      simpa only [abs_mul, Nat.abs_cast, abs_neg, sub_neg_eq_add] using
        abs_sub_abs_le_abs_sub (b * ((t + 1 : ℕ) : ℝ)) (-z₀)
    rw [add_comm z₀]
    linarith
  have hd_pos : 0 < |z₀ + b * ((t + 1 : ℕ) : ℝ)| := by
    have hK_nonneg : 0 ≤ (K : ℝ) / ε := by positivity
    linarith
  have hK_lt : (K : ℝ) < ε * |z₀ + b * ((t + 1 : ℕ) : ℝ)| := by
    have hmul := mul_lt_mul_of_pos_left hd_gt hε
    rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one] at hmul
    linarith
  have hsub :
      {ω | ε ≤ ‖u (t + 1) ω / (z₀ + b * ((t + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖} ⊆
        (fun ω ↦ |u (t + 1) ω|) ⁻¹' A K := by
    intro ω hω
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_div,
      mem_preimage, A, mem_Ici] at hω ⊢
    have hmul : ε * |z₀ + b * ((t + 1 : ℕ) : ℝ)| ≤ |u (t + 1) ω| := (le_div_iff₀ hd_pos).mp hω
    exact hK_lt.le.trans hmul
  have hut_abs : AEMeasurable (fun ω ↦ |u (t + 1) ω|) P :=
    continuous_abs.measurable.comp_aemeasurable (hu_ident t).aemeasurable_fst
  have hmap_eq : P.map (fun ω ↦ |u (t + 1) ω|) = μ₁ := by
    simpa only [μ₁, Real.norm_eq_abs] using (hu_ident t).norm.map_eq
  calc P {ω | ε ≤ ‖u (t + 1) ω / (z₀ + b * ((t + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖}
      ≤ P ((fun ω ↦ |u (t + 1) ω|) ⁻¹' A K) := measure_mono hsub
    _ = (P.map (fun ω ↦ |u (t + 1) ω|)) (A K) :=
        (Measure.map_apply_of_aemeasurable hut_abs measurableSet_Ici).symm
    _ = μ₁ (A K) := by rw [hmap_eq]
    _ ≤ δ := hK K le_rfl

end DeterministicTrendMoments

/-! ### Failure of a General Central Limit Theorem (Proposition S4(i)) -/

section NoCLTAndSkewness

/-- **Proposition S4(i) ((i), unconditional non-CLT witness)**: for every
$b \neq 0$ and $z_0 \in \mathbb{R}$ with $z_0 + b t \neq 0$ ($t \ge 1$), there exists an i.i.d.
centered $L^2$ error sequence $u_t$ (symmetric Rademacher innovations) on a probability space
$(\Omega, P)$ whose weighted partial sum $C_T = \sum_{t=1}^T \frac{u_t}{z_0 + b t}$ has finite
limiting variance $\sum_{t=1}^\infty (z_0 + b t)^{-2}$ yet does not converge in distribution to
any Gaussian law $\mathcal{N}(m, v)$ as $T \to \infty$. -/
theorem exists_not_tendstoInDistribution_gaussianReal_of_nonzero_trend
    {z₀ b : ℝ} (hb : b ≠ 0) (hz : ∀ t : ℕ, 1 ≤ t → z₀ + b * (t : ℝ) ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (u : ℕ → Ω → ℝ),
      iIndepFun u P ∧ (∀ t, IdentDistrib (u t) (u 1) P P) ∧
      MemLp (u 1) 2 P ∧ (∫ ω, u 1 ω ∂P = 0) ∧ (Var[u 1; P] = 1) ∧
      Tendsto (fun T : ℕ ↦ Var[fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)); P])
        atTop (𝓝 (∑' t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2)⁻¹)) ∧
      ∀ (m : ℝ) (v : ℝ≥0),
        ¬ TendstoInDistribution
            (fun (T : ℕ) ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)))
            atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal m v) := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ μ
  let u : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ω t
  have hu_indep : iIndepFun u P :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hu_ident : ∀ t, IdentDistrib (u t) (u 1) P P := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 1).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have h_map_t : ∀ t, P.map (u t) = μ := fun t ↦ Measure.infinitePi_map_eval (μ := fun _ ↦ μ) t
  have hint_half : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ℝ → E) (a : ℝ), Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    fun f a ↦ (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have hintegral_mu : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ℝ → E), ∫ x, f x ∂μ = (2⁻¹ : ℝ) • f 1 + (2⁻¹ : ℝ) • f (-1) := fun f ↦ by
    dsimp only [μ]
    rw [integral_add_measure (hint_half f 1) (hint_half f (-1)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hu_mean : ∫ ω, u 1 ω ∂P = 0 := by
    have heq : ∫ ω, u 1 ω ∂P = ∫ x : ℝ, id x ∂μ := by
      rw [← h_map_t 1,
        integral_map (hu_ident 1).aemeasurable_fst aestronglyMeasurable_id]
      rfl
    rw [heq]
    change ∫ x : ℝ, x ∂μ = 0
    rw [hintegral_mu]
    norm_num
  have hu_L2 : MemLp (u 1) 2 P := by
    refine MemLp.of_bound (measurable_pi_apply 1).aestronglyMeasurable 1 ?_
    have hae_μ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 := by
      simp [μ, ae_add_measure_iff]
    exact ae_of_ae_map (measurable_pi_apply 1).aemeasurable (h_map_t 1 ▸ hae_μ)
  have hu_L2_all : ∀ t, MemLp (u t) 2 P := fun t ↦ (hu_ident t).memLp_iff.mpr hu_L2
  have hu_var : Var[u 1; P] = 1 := by
    rw [variance_eq_sub hu_L2, hu_mean, zero_pow two_ne_zero, sub_zero]
    simp_rw [Pi.pow_apply]
    have heq : ∫ ω, u 1 ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂μ := by
      rw [← h_map_t 1, integral_map (hu_ident 1).aemeasurable_fst (by fun_prop)]
    rw [heq, hintegral_mu]
    norm_num
  have hvar_tendsto :
      Tendsto (fun T : ℕ ↦ Var[fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)); P])
        atTop (𝓝 (∑' t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2)⁻¹)) := by
    have hvar_eq (T : ℕ) :
        Var[fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)); P] =
          ∑ t ∈ Finset.Icc 1 T, ((z₀ + b * (t : ℝ)) ^ 2)⁻¹ := by
      have hrewrite : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) =
          fun ω ↦ ∑ t ∈ Finset.Icc 1 T, (z₀ + b * (t : ℝ))⁻¹ * u t ω := by
        ext ω
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hzt := hz t (Finset.mem_Icc.mp ht).1
        exact (div_eq_iff hzt).mpr (by rw [mul_right_comm, inv_mul_cancel₀ hzt, one_mul])
      rw [hrewrite, ← Finset.sum_fn, IndepFun.variance_sum (fun t _ ↦ (hu_L2_all t).const_mul _)
        (fun i _ j _ hij ↦ (hu_indep.indepFun hij).comp
          (continuous_const_mul _).measurable (continuous_const_mul _).measurable)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [variance_const_mul, (hu_ident t).variance_eq, hu_var, mul_one, inv_pow]
    simp_rw [hvar_eq, sum_Icc_eq_sum_range_succ (fun t ↦ ((z₀ + b * (t : ℝ)) ^ 2)⁻¹)]
    exact (summable_inv_linearTrend_sq hb).hasSum.tendsto_sum_nat
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, u, hu_indep, hu_ident, hu_L2, hu_mean,
    hu_var, hvar_tendsto, fun m v htd ↦ ?_⟩
  have hz1 : z₀ + b * ((1 : ℕ) : ℝ) ≠ 0 := hz 1 le_rfl
  let θ₀ : ℝ := (Real.pi / 2) * (z₀ + b * ((1 : ℕ) : ℝ))
  have hchar_lim := htd.tendsto_charFun θ₀
  have hchar_zero : ∀ T ≥ 1,
      charFun (P.map (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)))) θ₀ = 0 := by
    intro T hT
    have hhindep : iIndepFun (fun (t : ℕ) ω ↦ (z₀ + b * (t : ℝ))⁻¹ * u t ω) P :=
      hu_indep.comp (fun (t : ℕ) x ↦ (z₀ + b * (t : ℝ))⁻¹ * x)
        fun _ ↦ (continuous_const_mul _).measurable
    have hprod := (hhindep.restrict (Finset.Icc 1 T)).charFun_map_fun_finsetSum_eq_prod
      (fun t _ ↦ (measurable_pi_apply t).aemeasurable.const_mul _)
    have hsum_eq : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) =
        fun ω ↦ ∑ t ∈ Finset.Icc 1 T, (z₀ + b * (t : ℝ))⁻¹ * u t ω := by
      ext ω
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hzt := hz t (Finset.mem_Icc.mp ht).1
      exact (div_eq_iff hzt).mpr (by rw [mul_right_comm, inv_mul_cancel₀ hzt, one_mul])
    rw [hsum_eq, congrFun hprod θ₀, Finset.prod_apply]
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩) ?_
    rw [charFun_apply_real]
    have hmap_mul :
        P.map (fun ω ↦ (z₀ + b * ((1 : ℕ) : ℝ))⁻¹ * u 1 ω) =
          μ.map (fun x : ℝ ↦ (z₀ + b * ((1 : ℕ) : ℝ))⁻¹ * x) := by
      change P.map ((fun x : ℝ ↦ (z₀ + b * ((1 : ℕ) : ℝ))⁻¹ * x) ∘ u 1) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (hu_ident 1).aemeasurable_fst, h_map_t 1]
    rw [hmap_mul, integral_map (by fun_prop) (by fun_prop), hintegral_mu]
    have harg1 :
        (θ₀ : ℂ) * (((z₀ + b * ((1 : ℕ) : ℝ))⁻¹ * (1 : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
      congr 1; dsimp only [θ₀]; field_simp [hz1]
    have harg2 :
        (θ₀ : ℂ) * (((z₀ + b * ((1 : ℕ) : ℝ))⁻¹ * (-1 : ℝ) : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 := by
      have hre : θ₀ * ((z₀ + b * ((1 : ℕ) : ℝ))⁻¹ * (-1 : ℝ)) = -(Real.pi / 2) := by
        dsimp only [θ₀]; field_simp [hz1]
      have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hre
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_ofNat, neg_div] using hc
    rw [harg1, harg2, Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I,
      smul_neg, add_neg_cancel]
  have hlim0 :
      Tendsto (fun T : ℕ ↦
        charFun (P.map (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)))) θ₀)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      exact (hchar_zero T hT).symm)
  rw [Measure.map_id, charFun_gaussianReal] at hchar_lim
  exact Complex.exp_ne_zero _ (tendsto_nhds_unique hchar_lim hlim0)

private lemma integrable_pow_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {k : ℕ} {p : ℝ≥0∞} (hk : k ≠ 0)
    (hkp : (k : ℝ≥0∞) ≤ p) (hX : MemLp X p P) : Integrable (fun ω ↦ X ω ^ k) P := by
  have hXk : MemLp X k P := hX.mono_exponent hkp
  refine (hXk.integrable_norm_pow hk).mono' (hXk.aestronglyMeasurable.pow k)
    (ae_of_all P fun ω ↦ ?_)
  simp [Real.norm_eq_abs]

private lemma indepFun_sum_Icc_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_meas : ∀ t, AEMeasurable (Y t) P) (T : ℕ) :
    IndepFun (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, Y t ω) (Y (T + 1)) P := by
  have hdisj : Disjoint (Finset.Icc 1 T) ({T + 1} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  have hfin := hY_indep.indepFun_finset₀ (Finset.Icc 1 T) {T + 1} hdisj hY_meas
  have hm1 : Measurable (fun f : Finset.Icc 1 T → ℝ ↦ ∑ i, f i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hm2 : Measurable (fun g : ({T + 1} : Finset ℕ) → ℝ ↦
      g ⟨T + 1, Finset.mem_singleton_self _⟩) :=
    measurable_pi_apply _
  have h1 : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, Y t ω) =
      (fun f : Finset.Icc 1 T → ℝ ↦ ∑ i, f i) ∘ (fun a (i : Finset.Icc 1 T) ↦ Y i a) :=
    funext fun ω ↦ (Finset.sum_coe_sort (Finset.Icc 1 T) fun t ↦ Y t ω).symm
  have h2 : Y (T + 1) =
      (fun g : ({T + 1} : Finset ℕ) → ℝ ↦ g ⟨T + 1, Finset.mem_singleton_self _⟩) ∘
        (fun a (i : ({T + 1} : Finset ℕ)) ↦ Y i a) := rfl
  rw [h1, h2]
  exact hfin.comp hm1 hm2

private lemma sum_Icc_succ {α : Type*} [AddCommMonoid α] (g : ℕ → α) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 (T + 1), g t = (∑ t ∈ Finset.Icc 1 T, g t) + g (T + 1) := by
  rw [sum_Icc_eq_sum_range_succ, Finset.sum_range_succ, ← sum_Icc_eq_sum_range_succ]

private lemma integral_sum_Icc_cube_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_L3 : ∀ t, MemLp (Y t) 3 P)
    (hY_mean : ∀ t, ∫ ω, Y t ω ∂P = 0) (T : ℕ) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T, Y t ω) ^ 3 ∂P =
      ∑ t ∈ Finset.Icc 1 T, ∫ ω, Y t ω ^ 3 ∂P := by
  have hY_meas : ∀ t, AEMeasurable (Y t) P := fun t ↦ (hY_L3 t).aestronglyMeasurable.aemeasurable
  induction T with
  | zero => simp
  | succ T ih =>
      simp_rw [sum_Icc_succ]
      let A : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, Y t ω
      let B : Ω → ℝ := Y (T + 1)
      have hA_L3 : MemLp A 3 P := by
        have hfn : A = ∑ t ∈ Finset.Icc 1 T, Y t := (Finset.sum_fn _ _).symm
        rw [hfn]
        exact memLp_finsetSum' _ fun t _ ↦ hY_L3 t
      have hB_L3 : MemLp B 3 P := hY_L3 (T + 1)
      have hA0 : ∫ ω, A ω ∂P = 0 := by
        dsimp only [A]
        rw [integral_finsetSum _ fun t _ ↦
          (integrable_pow_nat one_ne_zero (by norm_num) (hY_L3 t)).congr
            (ae_of_all _ fun _ ↦ pow_one _)]
        exact Finset.sum_eq_zero fun t _ ↦ hY_mean t
      have hB0 : ∫ ω, B ω ∂P = 0 := hY_mean (T + 1)
      have hAB : IndepFun A B P := indepFun_sum_Icc_succ hY_indep hY_meas T
      have hA1 : Integrable A P :=
        (integrable_pow_nat (k := 1) one_ne_zero (by norm_num) hA_L3).congr
          (ae_of_all _ fun _ ↦ pow_one _)
      have hB1 : Integrable B P :=
        (integrable_pow_nat (k := 1) one_ne_zero (by norm_num) hB_L3).congr
          (ae_of_all _ fun _ ↦ pow_one _)
      have hA2 := integrable_pow_nat (k := 2) (by norm_num) (by norm_num) hA_L3
      have hB2 := integrable_pow_nat (k := 2) (by norm_num) (by norm_num) hB_L3
      have hA3 := integrable_pow_nat (k := 3) (by norm_num) le_rfl hA_L3
      have hB3 := integrable_pow_nat (k := 3) (by norm_num) le_rfl hB_L3
      have hAB21 : IndepFun (fun ω ↦ A ω ^ 2) B P :=
        hAB.comp (measurable_id.pow_const 2) measurable_id
      have hAB12 : IndepFun A (fun ω ↦ B ω ^ 2) P :=
        hAB.comp measurable_id (measurable_id.pow_const 2)
      have hint21 : Integrable (fun ω ↦ A ω ^ 2 * B ω) P := hAB21.integrable_mul hA2 hB1
      have hint12 : Integrable (fun ω ↦ A ω * B ω ^ 2) P := hAB12.integrable_mul hA1 hB2
      have hadd3 : Integrable (fun ω ↦ A ω ^ 3 + B ω ^ 3) P := hA3.add hB3
      have hm21 : Integrable (fun ω ↦ 3 * (A ω ^ 2 * B ω)) P := hint21.const_mul 3
      have hm12 : Integrable (fun ω ↦ 3 * (A ω * B ω ^ 2)) P := hint12.const_mul 3
      have hadd21 : Integrable (fun ω ↦ 3 * (A ω ^ 2 * B ω) + 3 * (A ω * B ω ^ 2)) P :=
        hm21.add hm12
      have hexp : (fun ω ↦ (A ω + B ω) ^ 3) =
          fun ω ↦ (A ω ^ 3 + B ω ^ 3) + (3 * (A ω ^ 2 * B ω) + 3 * (A ω * B ω ^ 2)) := by
        ext ω; ring
      change ∫ ω, (A ω + B ω) ^ 3 ∂P = (∑ t ∈ Finset.Icc 1 T, ∫ ω, Y t ω ^ 3 ∂P) + ∫ ω, B ω ^ 3 ∂P
      rw [hexp, integral_add hadd3 hadd21, integral_add hA3 hB3, integral_add hm21 hm12,
        integral_const_mul, integral_const_mul]
      have hz21 : ∫ ω, A ω ^ 2 * B ω ∂P = 0 := by
        change ∫ ω, ((fun ω' ↦ A ω' ^ 2) * B) ω ∂P = 0
        rw [hAB21.integral_mul_eq_mul_integral hA2.aestronglyMeasurable hB1.aestronglyMeasurable,
          hB0, mul_zero]
      have hz12 : ∫ ω, A ω * B ω ^ 2 ∂P = 0 := by
        change ∫ ω, (A * fun ω' ↦ B ω' ^ 2) ω ∂P = 0
        rw [hAB12.integral_mul_eq_mul_integral hA1.aestronglyMeasurable hB2.aestronglyMeasurable,
          hA0, zero_mul]
      rw [hz21, hz12, ih]
      ring

private lemma summable_inv_linearTrend_cube {z₀ b : ℝ} (hb : b ≠ 0) :
    Summable (fun t : ℕ ↦ ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹) := by
  refine Summable.of_norm ?_
  obtain ⟨K, hK⟩ := exists_nat_ge (|z₀| / |b|)
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have h3 : Summable (fun t : ℕ ↦ ((t : ℝ)⁻¹) ^ 3) := by
    simpa only [one_div, inv_pow] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
  have hdom : Summable (fun t : ℕ ↦ (8 / |b| ^ 3) * ((t + 1 : ℝ)⁻¹) ^ 3) := by
    refine ((h3.comp_injective Nat.succ_injective).mul_left (8 / |b| ^ 3)).congr fun t ↦ ?_
    simp [Nat.cast_succ]
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * K)] with t ht
  have hz₀_le : |z₀| ≤ (|b| / 2) * ((t + 1 : ℕ) : ℝ) := by
    have h2K_le : 2 * (K : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast (show 2 * K ≤ t + 1 by omega)
    have hmul : |z₀| ≤ (K : ℝ) * |b| := (div_le_iff₀ hb_pos).mp hK
    nlinarith
  have hlow : (|b| / 2) * ((t + 1 : ℕ) : ℝ) ≤ |z₀ + b * ((t + 1 : ℕ) : ℝ)| := by
    have htri : |b| * ((t + 1 : ℕ) : ℝ) - |z₀| ≤ |b * ((t + 1 : ℕ) : ℝ) + z₀| := by
      simpa only [abs_mul, Nat.abs_cast, abs_neg, sub_neg_eq_add] using
        abs_sub_abs_le_abs_sub (b * ((t + 1 : ℕ) : ℝ)) (-z₀)
    rw [add_comm z₀]
    linarith
  have ht1_pos : (0 : ℝ) < (t + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  rw [norm_norm, Real.norm_eq_abs, abs_inv, abs_pow]
  have hpow_le : (|b| ^ 3 / 8) * ((t + 1 : ℕ) : ℝ) ^ 3 ≤ |z₀ + b * ((t + 1 : ℕ) : ℝ)| ^ 3 := by
    calc (|b| ^ 3 / 8) * ((t + 1 : ℕ) : ℝ) ^ 3
        = ((|b| / 2) * ((t + 1 : ℕ) : ℝ)) ^ 3 := by ring
      _ ≤ |z₀ + b * ((t + 1 : ℕ) : ℝ)| ^ 3 := pow_le_pow_left₀ (by positivity) hlow 3
  refine (inv_anti₀ (by positivity) hpow_le).trans_eq ?_
  rw [mul_inv, inv_div, ← inv_pow, Nat.cast_succ]

/-- Third-moment convergence in the proof of Proposition S4(i) (Section S1, lines 804–808):
when $\mathbb{E}[u_1^3] = s$ and $z_0 + b t \neq 0$ ($t \ge 1$),
$\mathbb{E}[C_T^3] \to s \sum_{t=1}^\infty (z_0 + b t)^{-3}$ as $T \to \infty$. -/
theorem tendsto_integral_cube_ratioSum_eq_mul_tsum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b s : ℝ} (hb : b ≠ 0)
    (hz : ∀ t : ℕ, 1 ≤ t → z₀ + b * (t : ℝ) ≠ 0)
    (hu_indep : iIndepFun u P) (hu_ident : ∀ t, IdentDistrib (u t) (u 1) P P)
    (hu_L3 : MemLp (u 1) 3 P) (hu_mean : ∫ ω, u 1 ω ∂P = 0)
    (hu_cube : ∫ ω, u 1 ω ^ 3 ∂P = s) :
    Tendsto
      (fun T : ℕ ↦ ∫ ω, (∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) ^ 3 ∂P)
      atTop (𝓝 (s * ∑' t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹)) := by
  have hu_L3_all : ∀ t, MemLp (u t) 3 P := fun t ↦ (hu_ident t).memLp_iff.mpr hu_L3
  have hu_mean_all : ∀ t, ∫ ω, u t ω ∂P = 0 := fun t ↦ (hu_ident t).integral_eq.trans hu_mean
  have hint_cube (T : ℕ) :
      ∫ ω, (∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) ^ 3 ∂P =
        s * ∑ t ∈ Finset.Icc 1 T, ((z₀ + b * (t : ℝ)) ^ 3)⁻¹ := by
    let g : ℕ → ℝ → ℝ := fun t x ↦ (z₀ + b * (t : ℝ))⁻¹ * x
    have hsum_eq : (fun ω ↦ (∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) ^ 3) =
        fun ω ↦ (∑ t ∈ Finset.Icc 1 T, (g t ∘ u t) ω) ^ 3 := by
      ext ω; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hzt := hz t (Finset.mem_Icc.mp ht).1
      dsimp only [Function.comp_apply, g]
      exact (div_eq_iff hzt).mpr (by rw [mul_right_comm, inv_mul_cancel₀ hzt, one_mul])
    have hmean_Y : ∀ t, ∫ ω, (g t ∘ u t) ω ∂P = 0 := fun t ↦ by
      change ∫ ω, (z₀ + b * (t : ℝ))⁻¹ * u t ω ∂P = 0
      rw [integral_const_mul, hu_mean_all t, mul_zero]
    rw [hsum_eq, integral_sum_Icc_cube_of_iIndepFun
      (hu_indep.comp g fun _ ↦ (continuous_const_mul _).measurable)
      (fun t ↦ (hu_L3_all t).const_mul _) hmean_Y]
    have hterm (t : ℕ) : ∫ ω, (g t ∘ u t) ω ^ 3 ∂P = s * ((z₀ + b * (t : ℝ)) ^ 3)⁻¹ := by
      have hpow : (fun ω ↦ (g t ∘ u t) ω ^ 3) =
          fun ω ↦ ((z₀ + b * (t : ℝ)) ^ 3)⁻¹ * u t ω ^ 3 := by
        ext ω; dsimp only [Function.comp_apply, g]; rw [mul_pow, inv_pow]
      have hcube_t : ∫ ω, u t ω ^ 3 ∂P = s := by
        simpa only [Function.comp_def] using
          ((hu_ident t).comp (u := fun x : ℝ ↦ x ^ 3) (by fun_prop)).integral_eq.trans hu_cube
      rw [hpow, integral_const_mul, hcube_t, mul_comm]
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.mul_sum]
  simp_rw [hint_cube, sum_Icc_eq_sum_range_succ (fun t ↦ ((z₀ + b * (t : ℝ)) ^ 3)⁻¹)]
  exact (summable_inv_linearTrend_cube hb).hasSum.tendsto_sum_nat.const_mul s

private lemma integral_sum_Icc_fourth_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} {z₀ b : ℝ} (hb : b ≠ 0)
    (hz : ∀ t : ℕ, 1 ≤ t → z₀ + b * (t : ℝ) ≠ 0)
    (hu_indep : iIndepFun u P) (hu_ident : ∀ t, IdentDistrib (u t) (u 1) P P)
    (hu_L4 : MemLp (u 1) 4 P) (hu_mean : ∫ ω, u 1 ω ∂P = 0) :
    ∃ C : ℝ, ∀ T : ℕ,
      Integrable (fun ω ↦ |∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))| ^ (4 : ℝ)) P ∧
      ∫ ω, |∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))| ^ (4 : ℝ) ∂P ≤ C := by
  let g : ℕ → ℝ → ℝ := fun t x ↦ (z₀ + b * (t : ℝ))⁻¹ * x
  let Y : ℕ → Ω → ℝ := fun t ω ↦ (g t ∘ u t) ω
  have hu_L4_all : ∀ t, MemLp (u t) 4 P := fun t ↦ (hu_ident t).memLp_iff.mpr hu_L4
  have hY_L4 : ∀ t, MemLp (Y t) 4 P := fun t ↦ (hu_L4_all t).const_mul _
  have hY_indep : iIndepFun Y P := hu_indep.comp g fun _ ↦ (continuous_const_mul _).measurable
  have hY_meas : ∀ t, AEMeasurable (Y t) P := fun t ↦ (hY_L4 t).aestronglyMeasurable.aemeasurable
  have hY_mean : ∀ t, ∫ ω, Y t ω ∂P = 0 := fun t ↦ by
    change ∫ ω, (z₀ + b * (t : ℝ))⁻¹ * u t ω ∂P = 0
    rw [integral_const_mul, (hu_ident t).integral_eq, hu_mean, mul_zero]
  let w : ℕ → ℝ := fun k ↦ ((z₀ + b * ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹
  have hw_sum : Summable w := summable_inv_linearTrend_sq hb
  let W : ℝ := ∑' k : ℕ, w k
  have hw_nonneg : ∀ k, 0 ≤ w k := fun _ ↦ by positivity
  have hW_nonneg : 0 ≤ W := tsum_nonneg hw_nonneg
  let m₂ : ℝ := ∫ ω, u 1 ω ^ 2 ∂P
  let m₄ : ℝ := ∫ ω, u 1 ω ^ 4 ∂P
  have hm₂_nonneg : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hm₄_nonneg : 0 ≤ m₄ := integral_nonneg fun _ ↦ by positivity
  let C₀ : ℝ := 6 * (m₂ * W) * m₂ + m₄ * W
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hY_sq (k : ℕ) : ∫ ω, Y (k + 1) ω ^ 2 ∂P = m₂ * w k := by
    have heq : (fun ω ↦ Y (k + 1) ω ^ 2) = fun ω ↦ w k * u (k + 1) ω ^ 2 := by
      ext ω; dsimp only [Y, g, w, Function.comp_apply]; rw [mul_pow, inv_pow]
    have hu2 : ∫ ω, u (k + 1) ω ^ 2 ∂P = m₂ := by
      simpa only [Function.comp_def, m₂] using
        ((hu_ident (k + 1)).comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq
    rw [heq, integral_const_mul, hu2, mul_comm]
  have hY_fourth (k : ℕ) : ∫ ω, Y (k + 1) ω ^ 4 ∂P ≤ m₄ * W * w k := by
    have heq : (fun ω ↦ Y (k + 1) ω ^ 4) = fun ω ↦ w k ^ 2 * u (k + 1) ω ^ 4 := by
      ext ω; dsimp only [Y, g, w, Function.comp_apply]
      rw [mul_pow, inv_pow, inv_pow, ← pow_mul]
    have hu4 : ∫ ω, u (k + 1) ω ^ 4 ∂P = m₄ := by
      simpa only [Function.comp_def, m₄] using
        ((hu_ident (k + 1)).comp (u := fun x : ℝ ↦ x ^ 4) (by fun_prop)).integral_eq
    rw [heq, integral_const_mul, hu4]
    have hwk_le : w k ≤ W := hw_sum.le_tsum k fun j _ ↦ hw_nonneg j
    calc w k ^ 2 * m₄ = w k * (w k * m₄) := by ring
      _ ≤ W * (w k * m₄) :=
          mul_le_mul_of_nonneg_right hwk_le (mul_nonneg (hw_nonneg k) hm₄_nonneg)
      _ = m₄ * W * w k := by ring
  have h_rec : ∀ T : ℕ,
      (∫ ω, (∑ t ∈ Finset.Icc 1 T, Y t ω) ^ 2 ∂P = m₂ * ∑ k ∈ Finset.range T, w k) ∧
      (∫ ω, (∑ t ∈ Finset.Icc 1 T, Y t ω) ^ 4 ∂P ≤ C₀ * ∑ k ∈ Finset.range T, w k) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
        simp_rw [sum_Icc_succ, Finset.sum_range_succ]
        let A : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, Y t ω
        let B : Ω → ℝ := Y (T + 1)
        have hA_L4 : MemLp A 4 P := by
          have hfn : A = ∑ t ∈ Finset.Icc 1 T, Y t := (Finset.sum_fn _ _).symm
          rw [hfn]
          exact memLp_finsetSum' _ fun t _ ↦ hY_L4 t
        have hB_L4 : MemLp B 4 P := hY_L4 (T + 1)
        have hA0 : ∫ ω, A ω ∂P = 0 := by
          dsimp only [A]
          rw [integral_finsetSum _ fun t _ ↦
            (integrable_pow_nat one_ne_zero (by norm_num) (hY_L4 t)).congr
              (ae_of_all _ fun _ ↦ pow_one _)]
          exact Finset.sum_eq_zero fun t _ ↦ hY_mean t
        have hB0 : ∫ ω, B ω ∂P = 0 := hY_mean (T + 1)
        have hAB : IndepFun A B P := indepFun_sum_Icc_succ hY_indep hY_meas T
        have hA1 : Integrable A P :=
          (integrable_pow_nat one_ne_zero (by norm_num) hA_L4).congr
            (ae_of_all _ fun _ ↦ pow_one _)
        have hB1 : Integrable B P :=
          (integrable_pow_nat one_ne_zero (by norm_num) hB_L4).congr
            (ae_of_all _ fun _ ↦ pow_one _)
        have hA2 := integrable_pow_nat (k := 2) (by norm_num) (by norm_num) hA_L4
        have hB2 := integrable_pow_nat (k := 2) (by norm_num) (by norm_num) hB_L4
        have hA3 := integrable_pow_nat (k := 3) (by norm_num) (by norm_num) hA_L4
        have hB3 := integrable_pow_nat (k := 3) (by norm_num) (by norm_num) hB_L4
        have hA4 := integrable_pow_nat (k := 4) (by norm_num) le_rfl hA_L4
        have hB4 := integrable_pow_nat (k := 4) (by norm_num) le_rfl hB_L4
        have hintAB : Integrable (fun ω ↦ A ω * B ω) P := hAB.integrable_mul hA1 hB1
        have hzAB : ∫ ω, A ω * B ω ∂P = 0 := by
          change ∫ ω, (A * B) ω ∂P = 0
          rw [hAB.integral_mul_eq_mul_integral hA1.aestronglyMeasurable hB1.aestronglyMeasurable,
            hB0, mul_zero]
        have hsq_step : ∫ ω, (A ω + B ω) ^ 2 ∂P = m₂ * (∑ k ∈ Finset.range T, w k + w T) := by
          have hAB2_add : Integrable (fun ω ↦ A ω ^ 2 + B ω ^ 2) P := hA2.add hB2
          have hm2AB : Integrable (fun ω ↦ 2 * (A ω * B ω)) P := hintAB.const_mul 2
          have hexp2 : (fun ω ↦ (A ω + B ω) ^ 2) =
              fun ω ↦ (A ω ^ 2 + B ω ^ 2) + 2 * (A ω * B ω) := by ext ω; ring
          rw [hexp2, integral_add hAB2_add hm2AB, integral_add hA2 hB2,
            integral_const_mul, hzAB, ih.1, hY_sq T]
          ring
        have hAB31 : IndepFun (fun ω ↦ A ω ^ 3) B P :=
          hAB.comp (measurable_id.pow_const 3) measurable_id
        have hAB13 : IndepFun A (fun ω ↦ B ω ^ 3) P :=
          hAB.comp measurable_id (measurable_id.pow_const 3)
        have hAB22 : IndepFun (fun ω ↦ A ω ^ 2) (fun ω ↦ B ω ^ 2) P :=
          hAB.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        have hint31 : Integrable (fun ω ↦ A ω ^ 3 * B ω) P := hAB31.integrable_mul hA3 hB1
        have hint13 : Integrable (fun ω ↦ A ω * B ω ^ 3) P := hAB13.integrable_mul hA1 hB3
        have hint22 : Integrable (fun ω ↦ A ω ^ 2 * B ω ^ 2) P := hAB22.integrable_mul hA2 hB2
        have hz31 : ∫ ω, A ω ^ 3 * B ω ∂P = 0 := by
          change ∫ ω, ((fun ω' ↦ A ω' ^ 3) * B) ω ∂P = 0
          rw [hAB31.integral_mul_eq_mul_integral hA3.aestronglyMeasurable hB1.aestronglyMeasurable,
            hB0, mul_zero]
        have hz13 : ∫ ω, A ω * B ω ^ 3 ∂P = 0 := by
          change ∫ ω, (A * fun ω' ↦ B ω' ^ 3) ω ∂P = 0
          rw [hAB13.integral_mul_eq_mul_integral hA1.aestronglyMeasurable hB3.aestronglyMeasurable,
            hA0, zero_mul]
        have hm22 : ∫ ω, A ω ^ 2 * B ω ^ 2 ∂P = (∫ ω, A ω ^ 2 ∂P) * ∫ ω, B ω ^ 2 ∂P := by
          change ∫ ω, ((fun ω' ↦ A ω' ^ 2) * fun ω' ↦ B ω' ^ 2) ω ∂P = _
          exact hAB22.integral_mul_eq_mul_integral hA2.aestronglyMeasurable hB2.aestronglyMeasurable
        have h4_eq : ∫ ω, (A ω + B ω) ^ 4 ∂P =
            ∫ ω, A ω ^ 4 ∂P + 6 * ((∫ ω, A ω ^ 2 ∂P) * ∫ ω, B ω ^ 2 ∂P) + ∫ ω, B ω ^ 4 ∂P := by
          have hm22_6 : Integrable (fun ω ↦ 6 * (A ω ^ 2 * B ω ^ 2)) P := hint22.const_mul 6
          have hm31_4 : Integrable (fun ω ↦ 4 * (A ω ^ 3 * B ω)) P := hint31.const_mul 4
          have hm13_4 : Integrable (fun ω ↦ 4 * (A ω * B ω ^ 3)) P := hint13.const_mul 4
          have hadd4_22 : Integrable (fun ω ↦ A ω ^ 4 + 6 * (A ω ^ 2 * B ω ^ 2)) P :=
            hA4.add hm22_6
          have hadd4_B4 :
              Integrable (fun ω ↦ A ω ^ 4 + 6 * (A ω ^ 2 * B ω ^ 2) + B ω ^ 4) P :=
            hadd4_22.add hB4
          have hadd_odd :
              Integrable (fun ω ↦ 4 * (A ω ^ 3 * B ω) + 4 * (A ω * B ω ^ 3)) P :=
            hm31_4.add hm13_4
          have hexp4 : (fun ω ↦ (A ω + B ω) ^ 4) =
              fun ω ↦ ((A ω ^ 4 + 6 * (A ω ^ 2 * B ω ^ 2)) + B ω ^ 4) +
                (4 * (A ω ^ 3 * B ω) + 4 * (A ω * B ω ^ 3)) := by ext ω; ring
          rw [hexp4, integral_add hadd4_B4 hadd_odd, integral_add hadd4_22 hB4,
            integral_add hA4 hm22_6, integral_add hm31_4 hm13_4,
            integral_const_mul, integral_const_mul, integral_const_mul, hm22, hz31, hz13]
          ring
        have hA2_le : ∫ ω, A ω ^ 2 ∂P ≤ m₂ * W := by
          rw [ih.1]
          exact mul_le_mul_of_nonneg_left (hw_sum.sum_le_tsum _ fun j _ ↦ hw_nonneg j) hm₂_nonneg
        refine ⟨hsq_step, ?_⟩
        change ∫ ω, (A ω + B ω) ^ 4 ∂P ≤ _
        rw [h4_eq, hY_sq T]
        have hmid : 6 * ((∫ ω, A ω ^ 2 ∂P) * (m₂ * w T)) ≤ 6 * (m₂ * W) * m₂ * w T := by
          have hwT := hw_nonneg T
          calc 6 * ((∫ ω, A ω ^ 2 ∂P) * (m₂ * w T))
              ≤ 6 * ((m₂ * W) * (m₂ * w T)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hA2_le (mul_nonneg hm₂_nonneg hwT))
                  (by norm_num)
            _ = 6 * (m₂ * W) * m₂ * w T := by ring
        linarith [ih.2, hY_fourth T]
  refine ⟨C₀ * W, fun T ↦ ?_⟩
  have hpow4_eq : (fun ω ↦ |∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))| ^ (4 : ℝ)) =
      fun ω ↦ (∑ t ∈ Finset.Icc 1 T, Y t ω) ^ 4 := by
    ext ω
    have hsum : ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)) =
        ∑ t ∈ Finset.Icc 1 T, Y t ω := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hzt := hz t (Finset.mem_Icc.mp ht).1
      dsimp only [Y, g, Function.comp_apply]
      exact (div_eq_iff hzt).mpr (by rw [mul_right_comm, inv_mul_cancel₀ hzt, one_mul])
    rw [hsum, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |∑ t ∈ Finset.Icc 1 T, Y t ω| ^ 4
        = (|∑ t ∈ Finset.Icc 1 T, Y t ω| ^ 2) ^ 2 := by ring
      _ = ((∑ t ∈ Finset.Icc 1 T, Y t ω) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (∑ t ∈ Finset.Icc 1 T, Y t ω) ^ 4 := by ring
  rw [hpow4_eq]
  have hS_L4 : MemLp (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, Y t ω) 4 P := by
    rw [← Finset.sum_fn]
    exact memLp_finsetSum' _ fun t _ ↦ hY_L4 t
  refine ⟨integrable_pow_nat (by norm_num) le_rfl hS_L4, (h_rec T).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hw_sum.sum_le_tsum _ fun j _ ↦ hw_nonneg j) hC₀_nonneg

/-- Skewness non-normality criterion in the proof of Proposition S4(i) (Section S1, lines 804–809):
for i.i.d. centered innovations $u_t \in L^4(P)$ with nonzero third moment
$\mathbb{E}[u_1^3] = s \neq 0$ and $z_0 + b t \neq 0$ ($t \ge 1$), whenever
$c_3 = \sum_{t=1}^\infty (z_0 + b t)^{-3} \neq 0$, the partial sum
$C_T = \sum_{t=1}^T \frac{u_t}{z_0 + b t}$ cannot converge in distribution to any Gaussian law
$\mathcal{N}(m, v)$. -/
theorem not_tendstoInDistribution_gaussianReal_of_integral_cube_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b s : ℝ} (hb : b ≠ 0)
    (hz : ∀ t : ℕ, 1 ≤ t → z₀ + b * (t : ℝ) ≠ 0)
    (hu_indep : iIndepFun u P) (hu_ident : ∀ t, IdentDistrib (u t) (u 1) P P)
    (hu_L4 : MemLp (u 1) 4 P) (hu_mean : ∫ ω, u 1 ω ∂P = 0)
    (hu_cube : ∫ ω, u 1 ω ^ 3 ∂P = s) (hs : s ≠ 0)
    (hc₃ : ∑' t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹ ≠ 0)
    (m : ℝ) (v : ℝ≥0) :
    ¬ TendstoInDistribution
        (fun (T : ℕ) ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal m v) := by
  intro htd
  obtain ⟨C, hC⟩ := integral_sum_Icc_fourth_bounded (z₀ := z₀) hb hz hu_indep hu_ident hu_L4
    hu_mean
  have hLq : ∃ C : ℝ, ∀ᶠ T in atTop,
      Integrable (fun ω ↦ |∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))| ^ (4 : ℝ)) P ∧
      ∫ ω, |∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))| ^ (4 : ℝ) ∂P ≤ C :=
    ⟨C, Eventually.of_forall hC⟩
  have hmom1 := tendsto_integral_pow_of_tendstoInDistribution
    (by norm_num : ((1 : ℕ) : ℝ) < 4) htd hLq
  have hCT_mean_zero : ∀ T : ℕ,
      ∫ ω, (∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) ^ 1 ∂P = 0 := by
    intro T
    simp only [pow_one]
    have hu_int : ∀ t, Integrable (u t) P := fun t ↦
      ((hu_ident t).memLp_iff.mpr hu_L4).integrable (by norm_num)
    rw [integral_finsetSum _ fun t _ ↦ (hu_int t).div_const _]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [integral_div, (hu_ident t).integral_eq, hu_mean, zero_div]
  have hm_eq_zero : m = 0 := by
    have hlim_m : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 m) := by
      have h := hmom1.2
      simp only [id_eq, pow_one, integral_id_gaussianReal] at h
      refine h.congr fun T ↦ ?_
      simpa only [pow_one] using hCT_mean_zero T
    exact (tendsto_nhds_unique tendsto_const_nhds hlim_m).symm
  subst hm_eq_zero
  have hmom3 := tendsto_integral_pow_of_tendstoInDistribution
    (by norm_num : ((3 : ℕ) : ℝ) < 4) htd hLq
  have hneg_map : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := v)
  have hcalc : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v = - ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v := by
    calc ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v
        = ∫ x : ℝ, x ^ 3 ∂((gaussianReal 0 v).map (fun y : ℝ ↦ -y)) := by rw [hneg_map]
      _ = ∫ y : ℝ, (-y) ^ 3 ∂gaussianReal 0 v :=
            integral_map (by fun_prop) (by fun_prop)
      _ = ∫ y : ℝ, -(y ^ 3) ∂gaussianReal 0 v := by
            refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_); ring
      _ = - ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 v := integral_neg _
  have hgauss_zero : ∫ x : ℝ, id x ^ 3 ∂gaussianReal 0 v = 0 := by
    change ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v = 0
    linarith
  have hlim_zero :
      Tendsto (fun T : ℕ ↦ ∫ ω, (∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) ^ 3 ∂P)
        atTop (𝓝 0) :=
    hgauss_zero ▸ hmom3.2
  have hlim_nonzero := tendsto_integral_cube_ratioSum_eq_mul_tsum (z₀ := z₀) hb hz hu_indep
    hu_ident (hu_L4.mono_exponent (by norm_num)) hu_mean hu_cube
  exact mul_ne_zero hs hc₃ (tendsto_nhds_unique hlim_nonzero hlim_zero)

/-- Explicit counterexample showing that $c_3 = \sum_{t=1}^\infty (z_0 + b t)^{-3}$ can vanish for
$b \neq 0$ even when $z_0 + b t \neq 0$ for all $t \ge 1$ (Section S1, line 808 of
`arXiv:2311.01053v1`): taking $b = 1$ and $z_0 = -2 - \varepsilon_*$ for a suitable
$\varepsilon_* \in [1/4, 3/4]$ makes $z_0 + t \neq 0$ for all $t \ge 1$ while $c_3 = 0$. -/
theorem exists_linearTrend_tsum_cube_eq_zero :
    ∃ z₀ b : ℝ, b ≠ 0 ∧ (∀ t : ℕ, 1 ≤ t → z₀ + b * (t : ℝ) ≠ 0) ∧
      ∑' t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹ = 0 := by
  let I : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4)
  let f : ℕ → ℝ → ℝ := fun t ε ↦ ((-2 - ε + ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹
  let F : ℝ → ℝ := fun ε ↦ ∑' t : ℕ, f t ε
  have hden_ne : ∀ (t : ℕ) {ε : ℝ}, ε ∈ I → -2 - ε + ((t + 1 : ℕ) : ℝ) ≠ 0 := by
    intro t ε hε
    rcases le_or_gt t 1 with ht | ht
    · have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
      have hlt : -2 - ε + ((t + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith [hε.1]
      exact hlt.ne
    · have ht' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hgt : 0 < -2 - ε + ((t + 1 : ℕ) : ℝ) := by push_cast; linarith [hε.2]
      exact hgt.ne'
  let M : ℕ → ℝ := fun t ↦ if t ≤ 2 then 64 else 64 * ((t + 1 : ℝ)⁻¹) ^ 3
  have hM_sum : Summable M := by
    rw [← summable_nat_add_iff 3]
    have h3 : Summable (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ 3) := by
      simpa only [one_div, inv_pow] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
    have htail : Summable (fun k : ℕ ↦ 64 * (((k + 3 : ℕ) + 1 : ℝ)⁻¹) ^ 3) := by
      refine ((h3.comp_injective (add_left_injective 4)).mul_left 64).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [show ((k + 4 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact htail.congr fun k ↦ by dsimp only [M]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hf_bound : ∀ (t : ℕ) (ε : ℝ), ε ∈ I → ‖f t ε‖ ≤ M t := by
    intro t ε hε
    rw [Real.norm_eq_abs, abs_inv, abs_pow]
    rcases le_or_gt t 2 with ht | ht
    · have hMt : M t = 64 := by dsimp only [M]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      rw [hMt]
      have h14 : (1 / 4 : ℝ) ≤ |-2 - ε + ((t + 1 : ℕ) : ℝ)| := by
        rcases le_or_gt t 1 with ht1 | ht1
        · have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
          have hle : -2 - ε + ((t + 1 : ℕ) : ℝ) ≤ -(1 / 4) := by push_cast; linarith [hε.1]
          rw [abs_of_neg (by linarith)]; linarith
        · obtain rfl : t = 2 := by omega
          have hge : (1 / 4 : ℝ) ≤ -2 - ε + ((2 + 1 : ℕ) : ℝ) := by push_cast; linarith [hε.2]
          rw [abs_of_nonneg (by push_cast; linarith [hε.2])]; exact hge
      have hpow : (1 / 64 : ℝ) ≤ |-2 - ε + ((t + 1 : ℕ) : ℝ)| ^ 3 := by
        calc (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ 3 := by norm_num
          _ ≤ |-2 - ε + ((t + 1 : ℕ) : ℝ)| ^ 3 := pow_le_pow_left₀ (by norm_num) h14 3
      exact (inv_anti₀ (by norm_num) hpow).trans_eq (by norm_num)
    · have hMt : M t = 64 * ((t + 1 : ℝ)⁻¹) ^ 3 := by
        dsimp only [M]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      rw [hMt]
      have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
      have h14 : (t + 1 : ℝ) / 4 ≤ |-2 - ε + ((t + 1 : ℕ) : ℝ)| := by
        have hpos : (0 : ℝ) < -2 - ε + ((t + 1 : ℕ) : ℝ) := by push_cast; linarith [hε.2]
        rw [abs_of_pos hpos]; push_cast; linarith [hε.2]
      have hpow : (1 / 64 : ℝ) * (t + 1 : ℝ) ^ 3 ≤ |-2 - ε + ((t + 1 : ℕ) : ℝ)| ^ 3 := by
        calc (1 / 64 : ℝ) * (t + 1 : ℝ) ^ 3 = ((t + 1 : ℝ) / 4) ^ 3 := by ring
          _ ≤ |-2 - ε + ((t + 1 : ℕ) : ℝ)| ^ 3 := pow_le_pow_left₀ (by positivity) h14 3
      refine (inv_anti₀ (by positivity) hpow).trans_eq ?_
      rw [mul_inv, inv_pow]; norm_num
  have hf_cont : ∀ t : ℕ, ContinuousOn (f t) I := fun t ↦
    ContinuousOn.inv₀ (((continuousOn_const.sub continuousOn_id).add continuousOn_const).pow 3)
      fun _ hε ↦ pow_ne_zero 3 (hden_ne t hε)
  have hF_cont : ContinuousOn F I := continuousOn_tsum hf_cont hM_sum hf_bound
  have hF_neg : F (1 / 4) < 0 := by
    have hsum14 : Summable (fun t : ℕ ↦ f t (1 / 4)) := by
      simpa [f] using summable_inv_linearTrend_cube (z₀ := -2 - (1 / 4 : ℝ)) (b := 1) one_ne_zero
    dsimp only [F]
    rw [← hsum14.sum_add_tsum_nat_add 3]
    have hhead : ∑ t ∈ Finset.range 3, f t (1 / 4) ≤ -62 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [f]
    have htail : ∑' k : ℕ, f (k + 3) (1 / 4) ≤ 1 := by
      let g : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹
      have hg_hasSum : HasSum g 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦
          sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))]
        have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k = 1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
          intro N
          have h := Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) N
          simp only [zero_add, Nat.cast_one, inv_one] at h
          rw [← h]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [g]; push_cast; ring
        have h_lim : Tendsto (fun N : ℕ ↦ 1 - ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
          have hsub : Tendsto (fun N : ℕ ↦ 1 - ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
          simpa only [sub_zero] using hsub
        exact h_lim.congr fun N ↦ (hsum_eq N).symm
      have hle_g : ∀ k : ℕ, f (k + 3) (1 / 4) ≤ g k := by
        intro k
        have hden_eq : -2 - (1 / 4 : ℝ) + ((k + 3 + 1 : ℕ) : ℝ) = (k : ℝ) + 7 / 4 := by
          push_cast; ring
        have hg_eq : g k = ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ := by
          dsimp only [g]
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity]
          ring
        dsimp only [f]; rw [hden_eq, hg_eq]
        refine inv_anti₀ (by positivity) ?_
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [sq_nonneg (k : ℝ)]
      have htail_sum : Summable (fun k : ℕ ↦ f (k + 3) (1 / 4)) :=
        (summable_nat_add_iff 3).mpr hsum14
      exact (htail_sum.tsum_le_tsum hle_g hg_hasSum.summable).trans_eq hg_hasSum.tsum_eq
    linarith
  have hF_pos : 0 < F (3 / 4) := by
    have hsum34 : Summable (fun t : ℕ ↦ f t (3 / 4)) := by
      simpa [f] using summable_inv_linearTrend_cube (z₀ := -2 - (3 / 4 : ℝ)) (b := 1) one_ne_zero
    dsimp only [F]
    rw [← hsum34.sum_add_tsum_nat_add 3]
    have hhead : 60 ≤ ∑ t ∈ Finset.range 3, f t (3 / 4) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [f]
    have htail : 0 ≤ ∑' k : ℕ, f (k + 3) (3 / 4) := by
      refine tsum_nonneg fun k ↦ ?_
      have hden_eq : -2 - (3 / 4 : ℝ) + ((k + 3 + 1 : ℕ) : ℝ) = (k : ℝ) + 5 / 4 := by
        push_cast; ring
      dsimp only [f]; rw [hden_eq]; positivity
    linarith
  obtain ⟨ε, hε_mem, hF_zero⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    hF_cont ⟨hF_neg.le, hF_pos.le⟩
  refine ⟨-2 - ε, 1, one_ne_zero, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simpa only [one_mul, add_comm 1 k] using hden_ne k hε_mem
  · simpa only [one_mul] using hF_zero

/-- Sharp nonvanishing repair for $c_3 = \sum_{t=1}^\infty (z_0 + b t)^{-3}$ (Section S1,
line 808): whenever $b \neq 0$ and $0 < 1 + z_0 / b$ (so all trend values $z_0 + b t$ for
$t \ge 1$ share the strict sign of $b$, including positive historical emissions $z_0 \ge 0$,
$b > 0$), $c_3 \neq 0$. -/
theorem tsum_inv_linearTrend_cube_ne_zero {z₀ b : ℝ} (hb : b ≠ 0) (hzb : 0 < 1 + z₀ / b) :
    ∑' t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹ ≠ 0 := by
  have hzb' : -1 < z₀ / b := by linarith
  have hsum := summable_inv_linearTrend_cube (z₀ := z₀) hb
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · have hz₀_lt : z₀ < -b := by
      have hlt : z₀ < (-1 : ℝ) * b := (lt_div_iff_of_neg hb_neg).mp hzb'
      linarith
    have hneg_all : ∀ t : ℕ, ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹ < 0 := by
      intro t
      have hmul_nonpos : b * (t : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hb_neg.le (Nat.cast_nonneg t)
      have hlin : z₀ + b * ((t + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith
      exact inv_neg''.mpr ((by decide : Odd 3).pow_neg_iff.mpr hlin)
    have hpos_neg : 0 < ∑' t : ℕ, -((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹ :=
      hsum.neg.tsum_pos (fun t ↦ neg_nonneg.mpr (hneg_all t).le) 0 (neg_pos.mpr (hneg_all 0))
    rw [tsum_neg] at hpos_neg
    linarith
  · have hz₀_gt : -b < z₀ := by
      have hlt : (-1 : ℝ) * b < z₀ := (lt_div_iff₀ hb_pos).mp hzb'
      linarith
    have hpos_all : ∀ t : ℕ, 0 < ((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 3)⁻¹ := by
      intro t
      have hmul_nonneg : 0 ≤ b * (t : ℝ) := mul_nonneg hb_pos.le (Nat.cast_nonneg t)
      have hlin : 0 < z₀ + b * ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact inv_pos.mpr (pow_pos hlin 3)
    exact (hsum.tsum_pos (fun t ↦ (hpos_all t).le) 0 (hpos_all 0)).ne'

end NoCLTAndSkewness

/-! ### Exact and Asymptotic Gaussian Law Under Normal Disturbances (Proposition S4(ii)) -/

section GaussianDisturbances

/-- **Proposition S4(ii) ((ii), finite-sample exact normality)**: when
$u_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_u^2)$ and $z_t = z_0 + b t \neq 0$ for
$1 \le t \le T$,
$C_T = \sum_{t=1}^T \frac{u_t}{z_0 + b t} \sim
\mathcal{N}\!\left(0, \sigma_u^2 \sum_{t=1}^T (z_0 + b t)^{-2}\right)$. -/
theorem hasLaw_ratioSum_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b : ℝ} {σSq : ℝ≥0}
    (hu_indep : iIndepFun u P)
    (hu_law : ∀ t, HasLaw (u t) (gaussianReal 0 σSq) P)
    (T : ℕ) (hz : ∀ t ∈ Finset.Icc 1 T, z₀ + b * (t : ℝ) ≠ 0) :
    HasLaw (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)))
      (gaussianReal 0 (σSq * ∑ t ∈ Finset.Icc 1 T,
        NNReal.mk (((z₀ + b * (t : ℝ)) ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg _)))) P := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) P :=
    Finset.aemeasurable_fun_sum _ fun t _ ↦ (hu_law t).aemeasurable.div_const _
  refine ⟨hsum_meas, Measure.ext_of_charFun (funext fun θ ↦ ?_)⟩
  have hsum_eq : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ))) =
      fun ω ↦ ∑ t ∈ Finset.Icc 1 T, (z₀ + b * (t : ℝ))⁻¹ * u t ω := by
    ext ω
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hzt := hz t ht
    exact (div_eq_iff hzt).mpr (by rw [mul_right_comm, inv_mul_cancel₀ hzt, one_mul])
  have hhindep : iIndepFun (fun (t : ℕ) ω ↦ (z₀ + b * (t : ℝ))⁻¹ * u t ω) P :=
    hu_indep.comp (fun (t : ℕ) x ↦ (z₀ + b * (t : ℝ))⁻¹ * x)
      fun _ ↦ (continuous_const_mul _).measurable
  have hprod := (hhindep.restrict (Finset.Icc 1 T)).charFun_map_fun_finsetSum_eq_prod
    (fun t _ ↦ (hu_law t).aemeasurable.const_mul _)
  rw [hsum_eq, congrFun hprod θ, Finset.prod_apply]
  have hterm (t : ℕ) :
      charFun (P.map (fun ω ↦ (z₀ + b * (t : ℝ))⁻¹ * u t ω)) θ =
        Complex.exp (-(σSq : ℂ) * (((z₀ + b * (t : ℝ)) ^ 2)⁻¹ : ℝ) * (θ : ℂ) ^ 2 / 2) := by
    let c : ℝ := (z₀ + b * (t : ℝ))⁻¹
    have hmap : P.map (fun ω ↦ c * u t ω) = (P.map (u t)).map (fun x : ℝ ↦ c * x) := by
      change P.map ((fun x : ℝ ↦ c * x) ∘ u t) = _
      exact (AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hu_law t).aemeasurable).symm
    rw [charFun_apply_real, hmap, integral_map (by fun_prop) (by fun_prop)]
    have hmul_eq :
        (∫ x : ℝ, Complex.exp ((θ : ℂ) * ((c * x : ℝ) : ℂ) * Complex.I) ∂(P.map (u t))) =
          charFun (P.map (u t)) (c * θ) := by
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
      push_cast; ring_nf
    rw [hmul_eq, (hu_law t).map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    have hre : -((σSq : ℝ) * (c * θ) ^ 2 / 2) =
        -(σSq : ℝ) * ((z₀ + b * (t : ℝ)) ^ 2)⁻¹ * θ ^ 2 / 2 := by
      dsimp only [c]; rw [mul_pow, inv_pow]; ring
    have hcomplex := congrArg (fun r : ℝ ↦ (r : ℂ)) hre
    simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using hcomplex
  simp_rw [hterm, ← Complex.exp_sum]
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mul, NNReal.coe_sum,
    NNReal.coe_mk, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  have hterm_eq : ∀ t : ℕ,
      -(σSq : ℂ) * (((z₀ + b * (t : ℝ)) ^ 2)⁻¹ : ℝ) * (θ : ℂ) ^ 2 / 2 =
        (-(σSq : ℂ) * (θ : ℂ) ^ 2 / 2) * (((z₀ + b * (t : ℝ)) ^ 2)⁻¹ : ℝ) := fun t ↦ by ring
  rw [Finset.sum_congr rfl fun t _ ↦ hterm_eq t, ← Finset.mul_sum]
  ring

/-- **Proposition S4(ii) ((ii), asymptotic normality of $C_T$)**: when
$u_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_u^2)$, $b \neq 0$, and
$z_0 + b t \neq 0$ for all $t \ge 1$,
$C_T = \sum_{t=1}^T \frac{u_t}{z_0 + b t} \stackrel{d}{\to}
\mathcal{N}\!\left(0, \sigma_u^2 \sum_{t=1}^\infty (z_0 + b t)^{-2}\right)$ as $T \to \infty$. -/
theorem tendstoInDistribution_ratioSum_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b : ℝ} (hb : b ≠ 0)
    (hz : ∀ t : ℕ, 1 ≤ t → z₀ + b * (t : ℝ) ≠ 0) {σSq : ℝ≥0}
    (hu_indep : iIndepFun u P)
    (hu_law : ∀ t, HasLaw (u t) (gaussianReal 0 σSq) P) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (σSq * ∑' t : ℕ,
        NNReal.mk (((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg _)))) := by
  let w : ℕ → ℝ≥0 := fun t ↦
    NNReal.mk (((z₀ + b * (t : ℝ)) ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg _))
  have hw_sum : Summable (fun t : ℕ ↦ w (t + 1)) := by
    rw [← NNReal.summable_coe]
    simpa [w] using summable_inv_linearTrend_sq (z₀ := z₀) hb
  refine TendstoInDistribution.of_tendsto_charFun
    (fun _ ↦ Finset.aemeasurable_fun_sum _ fun t _ ↦ (hu_law t).aemeasurable.div_const _)
    aemeasurable_id fun θ ↦ ?_
  have hchar_T (T : ℕ) :
      charFun (P.map (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)))) θ =
        Complex.exp (-((σSq * ∑ t ∈ Finset.Icc 1 T, w t : ℝ≥0) : ℝ) * (θ : ℂ) ^ 2 / 2) := by
    have hlaw := hasLaw_ratioSum_gaussianReal hu_indep hu_law T
      fun t ht ↦ hz t (Finset.mem_Icc.mp ht).1
    rw [hlaw.map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, w]
    congr 1; push_cast; ring
  have hlim_sum :
      Tendsto (fun T : ℕ ↦ ((σSq * ∑ t ∈ Finset.Icc 1 T, w t : ℝ≥0) : ℝ))
        atTop (𝓝 ((σSq * ∑' t : ℕ, w (t + 1) : ℝ≥0) : ℝ)) := by
    simp only [NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_tsum,
      sum_Icc_eq_sum_range_succ (fun t ↦ (w t : ℝ))]
    exact (NNReal.summable_coe.mpr hw_sum).hasSum.tendsto_sum_nat.const_mul (σSq : ℝ)
  have hlim :
      Tendsto
        (fun T : ℕ ↦
          Complex.exp (-(((σSq * ∑ t ∈ Finset.Icc 1 T, w t : ℝ≥0) : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2))
        atTop
        (𝓝 (charFun ((gaussianReal 0 (σSq * ∑' t : ℕ, w (t + 1))).map (id : ℝ → ℝ)) θ)) := by
    rw [Measure.map_id, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    have hc : Tendsto
        (fun T : ℕ ↦ -((((σSq * ∑ t ∈ Finset.Icc 1 T, w t : ℝ≥0) : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2))
        atTop (𝓝 (-((((σSq * ∑' t : ℕ, w (t + 1) : ℝ≥0) : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2))) :=
      ((((Complex.continuous_ofReal.tendsto _).comp hlim_sum).mul_const ((θ : ℂ) ^ 2)).div_const
        2).neg
    have hexp := (Complex.continuous_exp.continuousAt.tendsto.comp hc)
    refine hexp.congr fun T ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1; ring
  refine hlim.congr fun T ↦ ?_
  rw [hchar_T T]

/-- Centered-estimator inference corollary of Proposition S4(ii) (Section S1, line 819): when
$u_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_u^2)$, $z_t = z_0 + b t \neq 0$ for
$1 \le t \le T$, and $T \ge 1$,
$T(\hat{\alpha}_1 - \alpha) \sim
\mathcal{N}\!\left(0, \sigma_u^2 \sum_{t=1}^T (z_0 + b t)^{-2}\right)$. -/
theorem hasLaw_mul_ratioEstimator_sub_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b α : ℝ} {σSq : ℝ≥0} {T : ℕ} (hT : 1 ≤ T)
    (hz : ∀ t ∈ Finset.Icc 1 T, z₀ + b * (t : ℝ) ≠ 0)
    (hu_indep : iIndepFun u P)
    (hu_law : ∀ t, HasLaw (u t) (gaussianReal 0 σSq) P) :
    HasLaw
      (fun ω ↦ (T : ℝ) * (ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
        (fun t ↦ z₀ + b * (t : ℝ)) T - α))
      (gaussianReal 0 (σSq * ∑ t ∈ Finset.Icc 1 T,
        NNReal.mk (((z₀ + b * (t : ℝ)) ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg _)))) P := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have heq :
      (fun ω ↦ (T : ℝ) * (ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
        (fun t ↦ z₀ + b * (t : ℝ)) T - α)) =
        fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)) := by
    ext ω
    rw [ratioEstimator_deterministicTrend_sub_eq hT hz ω, ← mul_assoc,
      mul_inv_cancel₀ hT_pos.ne', one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (div_eq_inv_mul _ _).symm
  rw [heq]
  exact hasLaw_ratioSum_gaussianReal hu_indep hu_law T hz

/-- Centered-estimator asymptotic inference corollary of Proposition S4(ii) (Section S1, line 823):
when $u_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_u^2)$, $b \neq 0$, and
$z_0 + b t \neq 0$ for all $t \ge 1$,
$T(\hat{\alpha}_1 - \alpha) \stackrel{d}{\to}
\mathcal{N}\!\left(0, \sigma_u^2 \sum_{t=1}^\infty (z_0 + b t)^{-2}\right)$ as $T \to \infty$. -/
theorem tendstoInDistribution_mul_ratioEstimator_sub_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {z₀ b α : ℝ} (hb : b ≠ 0)
    (hz : ∀ t : ℕ, 1 ≤ t → z₀ + b * (t : ℝ) ≠ 0) {σSq : ℝ≥0}
    (hu_indep : iIndepFun u P)
    (hu_law : ∀ t, HasLaw (u t) (gaussianReal 0 σSq) P) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ (T : ℝ) * (ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
        (fun t ↦ z₀ + b * (t : ℝ)) T - α))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (σSq * ∑' t : ℕ,
        NNReal.mk (((z₀ + b * ((t + 1 : ℕ) : ℝ)) ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg _)))) := by
  have hbase := tendstoInDistribution_ratioSum_gaussianReal (z₀ := z₀) hb hz hu_indep hu_law
  have heq : ∀ T : ℕ, 1 ≤ T →
      (fun ω ↦ (T : ℝ) * (ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
        (fun t ↦ z₀ + b * (t : ℝ)) T - α)) =
        fun ω ↦ ∑ t ∈ Finset.Icc 1 T, u t ω / (z₀ + b * (t : ℝ)) := by
    intro T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    ext ω
    rw [ratioEstimator_deterministicTrend_sub_eq hT (fun t ht ↦ hz t (Finset.mem_Icc.mp ht).1) ω,
      ← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (div_eq_inv_mul _ _).symm
  have hmeas : ∀ T : ℕ,
      AEMeasurable (fun ω ↦ (T : ℝ) * (ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ)) + u t ω)
        (fun t ↦ z₀ + b * (t : ℝ)) T - α)) P := by
    intro T
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp only [CharP.cast_eq_zero, zero_mul]
      exact aemeasurable_const
    · rw [heq T hT]
      exact Finset.aemeasurable_fun_sum _ fun t _ ↦ (hu_law t).aemeasurable.div_const _
  refine TendstoInDistribution.of_tendsto_charFun hmeas aemeasurable_id fun θ ↦ ?_
  refine (hbase.tendsto_charFun θ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  rw [heq T hT]

end GaussianDisturbances

end Papers.arxiv_2311_01053

end
