module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Stochastic Differential
   Equation For Laser Propagation In Medias With Random Gaussian Absorption Coefficients: A
   Modified Beer's Law Solution Via A Van Kampen Cluster Expansion", arXiv:2301.12752 (v2),
   https://arxiv.org/abs/2301.12752. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2301_12752.CorrelationCalculus
public import Papers.arxiv_2301_12752.GaussianCorrelation

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stochastic Integration, Van Kampen Cumulant Series, and Moment Bounds

This module formalizes the stochastic integration theory of spatial Gaussian random fields and the
Van Kampen cumulant and moment expansions (`arXiv:2301.12752v2`, Section 2, Section 3,
Appendix A, and Appendix B), building on `Papers.«arxiv-2301.12752».CorrelationCalculus` and
`GaussianCorrelation`:

- **Riemann-sum, covariance, and Gaussian-field closure of stochastic integrals**
  (`Definition 2.1(3)`, `Lemma A.2`, `Propositions B.1 & B.2`): `fieldIntegral G Z` is the
  pointwise and `L²(P)` limit of `fieldRiemannSum G Z n`, has centered Gaussian law with variance
  `doubleCorrelationIntegral corr Z`, continuous paths, two-point covariance
  `∫ z₁ in 0..Z₁, ∫ z₂ in 0..Z₂, corr z₁ z₂`, and `IsCenteredGaussianField (fieldIntegral G)`;
  general-domain weighted sums and `L²` set integrals on finite-measure `D` are also Gaussian.
- **Van Kampen cumulant and moment series & stochastic exponential** (`Theorem 3.3` &
  `Lemma 3.4`): cumulants of order `m ≥ 3` vanish (including the `m ≥ 3` cumulant tail at
  `t = -α * sigmaA`), `cgf` equals the cumulant series starting at `m = 1`, `mgf` equals
  `exp (cgf ...)` and the all-orders moment series, and
  `E[exp(-α * sigmaA * ∫_0^Z G(z) dz)]` equals
  `exp((1/2) * α^2 * sigmaA^2 * doubleCorrelationIntegral corr Z)`.
- **Stochastic Fubini theorem and `L^ℓ` Gaussian moment inequalities** (`Theorem B.3` and
  general moment bounds): interchange of expectation and integration on `0..Z` and on an
  arbitrary measure-space domain `D`, linearity over finite sums, and general `L^ℓ` Gaussian
  moment inequalities `E[|∫_D F(x) dμ(x)|^ℓ] ≤ M * (μ.real D)^ℓ` for stochastic set and path
  integrals.

## Main declarations

- **Riemann sums & random-field closure**: `uniformRiemannSum`, `fieldRiemannSum`,
  `tendsto_fieldRiemannSum`, `hasGaussianLaw_fieldRiemannSum`, `tendsto_variance_fieldRiemannSum`,
  `law_fieldIntegral`, `hasGaussianLaw_fieldIntegral`, `integral_fieldIntegral_eq_zero`,
  `variance_fieldIntegral`, `continuous_fieldIntegral`, `integral_fieldIntegral_mul`,
  `isGaussianProcess_fieldIntegral`, `isCenteredGaussianField_fieldIntegral`.
- **General domains, Van Kampen, Fubini & moments**: `hasGaussianLaw_finset_weighted_sum`,
  `hasGaussianLaw_setIntegral`, `vanKampen_cumulant_expansion`, `vanKampen_moment_series`,
  `integral_exp_neg_mul_fieldIntegral`, `integral_fieldIntegral_swap`,
  `integral_setIntegral_swap_general`, `integral_abs_fieldIntegral_pow_le`.

## Source correspondence

- `LASERTEXNTNUPDATE.tex` (`arXiv:2301.12752v2`, Section 2,
  Section 3, Appendix A & Appendix B):
  - Definition 2.1(3) & Lemma A.2 (`LASERTEXNTNUPDATE.tex:210-214, 685`, Equation (2.6)):
    `continuous_fieldIntegral`, `integral_fieldIntegral_mul`, `isGaussianProcess_fieldIntegral`,
    `isCenteredGaussianField_fieldIntegral`.
  - Theorem 3.3 (`LASERTEXNTNUPDATE.tex:398-485`, Equations (3.8)–(3.24)):
    `cumulant_fieldIntegral_of_three_le`, `vanKampen_cumulant_expansion`,
    `cgf_fieldIntegral_eq_tsum_succ`, `vanKampen_moment_series`,
    `vanKampen_cumulant_expansion_beam`.
  - Lemma 3.4 (`LASERTEXNTNUPDATE.tex:486-517`, Equations (3.25)–(3.26)):
    `integral_exp_neg_mul_fieldIntegral`, `integral_exp_neg_mul_fieldIntegral_simplex`.
  - Propositions B.1 & B.2 (`LASERTEXNTNUPDATE.tex:738-789`, Equations (B.1)–(B.12)):
    `tendsto_fieldRiemannSum`, `hasGaussianLaw_fieldRiemannSum`, `hasGaussianLaw_fieldIntegral`,
    `integral_fieldIntegral_eq_zero`, `variance_fieldIntegral`,
    `hasGaussianLaw_finset_weighted_sum`, `law_of_tendsto_weighted_sum`,
    `hasGaussianLaw_of_tendsto_weighted_sum`, `law_setIntegral_of_tendsto_partitionSum`,
    `hasGaussianLaw_setIntegral_of_tendsto_partitionSum`, `hasGaussianLaw_setIntegral`,
    `integral_setIntegral_eq_zero_of_mean_zero`.
  - Theorem B.3 (`LASERTEXNTNUPDATE.tex:791-804`, Equations (B.13)–(B.14)):
    `integral_fieldIntegral_swap`, `integral_intervalIntegral_swap_general`,
    `integral_setIntegral_swap_general`, `integral_finset_sum_fields`.
- Supplementary general `L^ℓ` Gaussian moment inequalities:
  `integral_abs_setIntegral_pow_le_general`, `integral_abs_setIntegral_pow_le_gaussian`,
  `integral_abs_fieldIntegral_pow_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_12752

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology Nat NNReal ENNReal Interval Real

/-! ### 1. Riemann Sums and Gaussian Law of the Path Integral (Propositions B.1 & B.2) -/

/-- Uniform left-endpoint Riemann sum `(Z / (n + 1)) * ∑ k ∈ range (n + 1), f (k * Z / (n + 1))`
approximating `∫ z in 0..Z, f z`. -/
def uniformRiemannSum (f : ℝ → ℝ) (Z : ℝ) (n : ℕ) : ℝ :=
  (Z / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) * Z / (n + 1 : ℝ))

/-- Unfolding lemma for `uniformRiemannSum`. -/
theorem uniformRiemannSum_def (f : ℝ → ℝ) (Z : ℝ) (n : ℕ) :
    uniformRiemannSum f Z n =
      (Z / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) * Z / (n + 1 : ℝ)) := rfl

/-- Uniform left-endpoint Riemann sum of the random field `G` on `0..Z`. -/
def fieldRiemannSum {Ω : Type*} (G : ℝ → Ω → ℝ) (Z : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  uniformRiemannSum (fun z ↦ G z ω) Z n

/-- Unfolding lemma for `fieldRiemannSum`. -/
theorem fieldRiemannSum_def {Ω : Type*} (G : ℝ → Ω → ℝ) (Z : ℝ) (n : ℕ) (ω : Ω) :
    fieldRiemannSum G Z n ω = uniformRiemannSum (fun z ↦ G z ω) Z n := rfl

private lemma grid_point_mem_uIcc {Z : ℝ} {n k : ℕ} (hk : k ≤ n + 1) :
    (k : ℝ) * Z / (n + 1 : ℝ) ∈ [[(0 : ℝ), Z]] := by
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / (n + 1 : ℝ) := by positivity
  have hk1 : (k : ℝ) / (n + 1 : ℝ) ≤ 1 := by rw [div_le_one hn1]; exact_mod_cast hk
  rw [show (k : ℝ) * Z / (n + 1 : ℝ) = ((k : ℝ) / (n + 1 : ℝ)) * Z by ring, mem_uIcc]
  rcases le_total 0 Z with hZ | hZ
  · exact Or.inl ⟨mul_nonneg hk0 hZ, mul_le_of_le_one_left hZ hk1⟩
  · exact Or.inr ⟨by simpa using mul_le_mul_of_nonpos_right hk1 hZ,
      mul_nonpos_of_nonneg_of_nonpos hk0 hZ⟩

private lemma abs_left_sub_le_of_mem_uIoc {a b z : ℝ} (hz : z ∈ Ι a b) :
    |a - z| ≤ |b - a| := by
  rcases mem_uIcc.mp (uIoc_subset_uIcc hz) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith

private lemma grid_step_sub (Z : ℝ) (n k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * Z / (n + 1 : ℝ) - (k : ℝ) * Z / (n + 1 : ℝ) = Z / (n + 1 : ℝ) := by
  push_cast; ring

private lemma grid_step_lt {Z δ : ℝ} (hδ : 0 < δ) {N n : ℕ}
    (hN : |Z| / δ < (N : ℝ)) (hn : N ≤ n) : |Z| / (n + 1 : ℝ) < δ := by
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hN' : |Z| < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hn_le : (N : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : N ≤ n + 1)
  rw [div_lt_iff₀ hn1]; nlinarith

private lemma abs_uniformRiemannSum_sub_le {f : ℝ → ℝ} (hf : Continuous f) {Z η δ : ℝ}
    {m : ℕ} (hstep : |Z| / (m + 1 : ℝ) < δ)
    (huc : ∀ x ∈ [[(0 : ℝ), Z]], ∀ y ∈ [[(0 : ℝ), Z]], dist x y < δ → |f x - f y| ≤ η) :
    |uniformRiemannSum f Z m - ∫ z in (0 : ℝ)..Z, f z| ≤ η * |Z| := by
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) * Z / (m + 1 : ℝ)
  have hlen : ∀ k : ℕ, |pts (k + 1) - pts k| = |Z| / (m + 1 : ℝ) := fun k ↦ by
    rw [grid_step_sub, abs_div, abs_of_pos hm1]
  have hsum_int :
      ∑ k ∈ Finset.range (m + 1), ∫ z in pts k..pts (k + 1), f z = ∫ z in (0 : ℝ)..Z, f z := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hf.intervalIntegrable _ _),
      show pts 0 = 0 by simp [pts],
      show pts (m + 1) = Z by simp only [pts, Nat.cast_add, Nat.cast_one]; field_simp [hm1.ne'] ]
  have hsum_approx : uniformRiemannSum f Z m =
      ∑ k ∈ Finset.range (m + 1), ∫ _z in pts k..pts (k + 1), f (pts k) := by
    simp only [uniformRiemannSum, intervalIntegral.integral_const, smul_eq_mul, pts]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [grid_step_sub, mul_comm]
  rw [hsum_approx, ← hsum_int, ← Finset.sum_sub_distrib]
  simp_rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  have hsub : ∀ k ∈ Finset.range (m + 1),
      |∫ z in pts k..pts (k + 1), (f (pts k) - f z)| ≤ η * (|Z| / (m + 1 : ℝ)) := fun k hk ↦ by
    have hk_lt : k < m + 1 := Finset.mem_range.mp hk
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k) (b := pts (k + 1))
      (f := fun z ↦ f (pts k) - f z) (C := η) fun z hz ↦ by
      have hzK := uIcc_subset_uIcc (grid_point_mem_uIcc hk_lt.le)
        (grid_point_mem_uIcc hk_lt) (uIoc_subset_uIcc hz)
      have hdist : dist (pts k) z < δ := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt ((abs_left_sub_le_of_mem_uIoc hz).trans_eq (hlen k)) hstep
      simpa only [Real.norm_eq_abs] using huc (pts k) (grid_point_mem_uIcc hk_lt.le) z hzK hdist
    rwa [Real.norm_eq_abs, hlen k] at hle
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum hsub).trans_eq (by simp; field_simp [hm1.ne'])

/-- For any continuous function `f : ℝ → ℝ`, `uniformRiemannSum f Z n` converges to
`∫ z in 0..Z, f z` as `n → ∞`. -/
theorem tendsto_uniformRiemannSum {f : ℝ → ℝ} (hf : Continuous f) (Z : ℝ) :
    Tendsto (uniformRiemannSum f Z) atTop (𝓝 (∫ z in (0 : ℝ)..Z, f z)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (|Z| + 1)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_uIcc.uniformContinuousOn_of_continuous hf.continuousOn) η (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (|Z| / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_uniformRiemannSum_sub_le hf (grid_step_lt hδ hN hn) fun x hx y hy hxy ↦
    (Real.dist_eq (f x) (f y) ▸ hδ_spec x hx y hy hxy).le).trans_lt ?_
  simp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg Z]

/-- Pointwise convergence of the Riemann sums `fieldRiemannSum G Z n ω` to `fieldIntegral G Z ω`
for every sample-continuous Gaussian field `G`. -/
theorem tendsto_fieldRiemannSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (Z : ℝ) (ω : Ω) :
    Tendsto (fun n ↦ fieldRiemannSum G Z n ω) atTop (𝓝 (fieldIntegral G Z ω)) :=
  tendsto_uniformRiemannSum (hG.continuous_sample ω) Z

/-- Each Riemann sum `fieldRiemannSum G Z n` has a Gaussian law (`Proposition B.1`). -/
theorem hasGaussianLaw_fieldRiemannSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (Z : ℝ) (n : ℕ) :
    HasGaussianLaw (fieldRiemannSum G Z n) P := by
  have hY : IsGaussianProcess (fun (k : ℕ) ω ↦ G ((k : ℝ) * Z / (n + 1 : ℝ)) ω) P :=
    hG.isGaussianProcess.of_isGaussianProcess fun k ↦
      ⟨{((k : ℝ) * Z / (n + 1 : ℝ))},
        ContinuousLinearMap.proj ⟨_, Finset.mem_singleton_self _⟩, fun _ ↦ rfl⟩
  exact (hY.hasGaussianLaw_fun_sum (I := Finset.range (n + 1))).fun_smul (Z / (n + 1 : ℝ))

/-- The expectation of every Riemann sum `fieldRiemannSum G Z n` vanishes. -/
theorem integral_fieldRiemannSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (Z : ℝ) (n : ℕ) :
    ∫ ω, fieldRiemannSum G Z n ω ∂P = 0 := by
  simp only [fieldRiemannSum, uniformRiemannSum]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ ↦ hG.integrable_eval _)]
  simp [hG.mean_zero]

/-- Exact variance of the `n`-th Riemann sum `fieldRiemannSum G Z n` in terms of the two-point
correlation kernel `corr`. -/
theorem variance_fieldRiemannSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (Z : ℝ) (n : ℕ) :
    Var[fieldRiemannSum G Z n; P] =
      (Z / (n + 1 : ℝ)) ^ 2 *
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          corr ((j : ℝ) * Z / (n + 1 : ℝ)) ((k : ℝ) * Z / (n + 1 : ℝ)) := by
  have hmem : MemLp (fieldRiemannSum G Z n) 2 P := (hasGaussianLaw_fieldRiemannSum hG Z n).memLp_two
  rw [variance_eq_integral hmem.aemeasurable, integral_fieldRiemannSum hG Z n]
  simp only [sub_zero, fieldRiemannSum, uniformRiemannSum]
  have hrew :
      (fun ω ↦ ((Z / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), G ((k : ℝ) * Z / (n + 1 : ℝ)) ω) ^ 2) =
      fun ω ↦ (Z / (n + 1 : ℝ)) ^ 2 *
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          G ((j : ℝ) * Z / (n + 1 : ℝ)) ω * G ((k : ℝ) * Z / (n + 1 : ℝ)) ω := by
    ext ω; simp_rw [mul_pow, sq, Finset.sum_mul, Finset.mul_sum]
  rw [hrew, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hG.integrable_mul _ _]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hG.integrable_mul _ _]
  simp [hG.cov_eq]

/-- As `n → ∞`, the Riemann-sum variances `Var[fieldRiemannSum G Z n; P]` converge to the double
correlation integral `doubleCorrelationIntegral corr Z`. -/
theorem tendsto_variance_fieldRiemannSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    Tendsto (fun n ↦ Var[fieldRiemannSum G Z n; P]) atTop
      (𝓝 (doubleCorrelationIntegral corr Z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : Set ℝ := [[(0 : ℝ), Z]]
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ corr p.1 p.2) (K ×ˢ K) :=
    (isCompact_uIcc.prod isCompact_uIcc).uniformContinuousOn_of_continuous hcorr.continuousOn
  let η : ℝ := ε / ((|Z| + 1) ^ 2)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif η (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (|Z| / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hstep_lt : |Z| / (n + 1 : ℝ) < δ := grid_step_lt hδ hN hn
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) * Z / (n + 1 : ℝ)
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsN : pts (n + 1) = Z := by
    simp only [pts, Nat.cast_add, Nat.cast_one]; field_simp [hn1.ne']
  have hlen : ∀ k : ℕ, |pts (k + 1) - pts k| = |Z| / (n + 1 : ℝ) := fun k ↦ by
    rw [grid_step_sub, abs_div, abs_of_pos hn1]
  let cApp (j k : ℕ) : ℝ :=
    ∫ _z₁ in pts j..pts (j + 1), ∫ _z₂ in pts k..pts (k + 1), corr (pts j) (pts k)
  let cEx (j k : ℕ) : ℝ :=
    ∫ z₁ in pts j..pts (j + 1), ∫ z₂ in pts k..pts (k + 1), corr z₁ z₂
  have hdbl_split :
      doubleCorrelationIntegral corr Z =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), cEx j k := by
    have h0Z : doubleCorrelationIntegral corr Z =
        ∫ z₁ in pts 0..pts (n + 1), ∫ z₂ in (0 : ℝ)..Z, corr z₁ z₂ := by
      simp only [doubleCorrelationIntegral_def, hpts0, hptsN]
    rw [h0Z, ← intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ ↦ (continuous_parametric_intervalIntegral_corr hcorr 0 Z).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0Z2 : (∫ z₁ in pts j..pts (j + 1), ∫ z₂ in (0 : ℝ)..Z, corr z₁ z₂) =
        ∫ z₁ in pts j..pts (j + 1), ∫ z₂ in pts 0..pts (n + 1), corr z₁ z₂ := by
      simp only [hpts0, hptsN]
    rw [h0Z2]
    simp_rw [← intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ (continuous_slice_corr hcorr _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_finsetSum fun k _ ↦
      (continuous_parametric_intervalIntegral_corr hcorr (pts k) (pts (k + 1))).intervalIntegrable
        _ _
  have hvar_split :
      Var[fieldRiemannSum G Z n; P] =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), cApp j k := by
    rw [variance_fieldRiemannSum hG Z n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cApp, intervalIntegral.integral_const, smul_eq_mul, pts]
    rw [grid_step_sub, grid_step_sub]; ring
  have hcell_bound : ∀ j ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1),
      |cApp j k - cEx j k| ≤ η * (|Z| / (n + 1 : ℝ)) ^ 2 := fun j hj k hk ↦ by
    have hj_lt : j < n + 1 := Finset.mem_range.mp hj
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hck := continuous_parametric_intervalIntegral_corr hcorr (pts k) (pts (k + 1))
    simp only [cApp, cEx]
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hck.intervalIntegrable _ _)]
    have houter :
        ‖∫ z₁ in pts j..pts (j + 1),
          ((∫ _z₂ in pts k..pts (k + 1), corr (pts j) (pts k)) -
            ∫ z₂ in pts k..pts (k + 1), corr z₁ z₂)‖ ≤
          (η * (|Z| / (n + 1 : ℝ))) * |pts (j + 1) - pts j| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z₁ hz₁ ↦ ?_
      rw [Real.norm_eq_abs,
        ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((continuous_slice_corr hcorr z₁).intervalIntegrable _ _)]
      have hinner : ‖∫ z₂ in pts k..pts (k + 1), (corr (pts j) (pts k) - corr z₁ z₂)‖ ≤
          η * |pts (k + 1) - pts k| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun z₂ hz₂ ↦ ?_
        have hdist : dist (pts j, pts k) (z₁, z₂) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt
            (lt_of_le_of_lt ((abs_left_sub_le_of_mem_uIoc hz₁).trans_eq (hlen j)) hstep_lt)
            (lt_of_le_of_lt ((abs_left_sub_le_of_mem_uIoc hz₂).trans_eq (hlen k)) hstep_lt)
        have huc := hδ_spec (pts j, pts k) ⟨grid_point_mem_uIcc hj_lt.le,
          grid_point_mem_uIcc hk_lt.le⟩ (z₁, z₂) ⟨uIcc_subset_uIcc (grid_point_mem_uIcc hj_lt.le)
          (grid_point_mem_uIcc hj_lt) (uIoc_subset_uIcc hz₁), uIcc_subset_uIcc
          (grid_point_mem_uIcc hk_lt.le) (grid_point_mem_uIcc hk_lt) (uIoc_subset_uIcc hz₂)⟩ hdist
        simpa [Real.dist_eq, Real.norm_eq_abs] using huc.le
      rwa [Real.norm_eq_abs, hlen k] at hinner
    rw [Real.norm_eq_abs, hlen j] at houter
    linarith [houter, show η * (|Z| / (n + 1 : ℝ)) * (|Z| / (n + 1 : ℝ)) =
      η * (|Z| / (n + 1 : ℝ)) ^ 2 by ring]
  rw [Real.dist_eq, hvar_split, hdbl_split, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range (n + 1),
        ((∑ k ∈ Finset.range (n + 1), cApp j k) - ∑ k ∈ Finset.range (n + 1), cEx j k)| ≤
        ∑ j ∈ Finset.range (n + 1),
          |(∑ k ∈ Finset.range (n + 1), cApp j k) - ∑ k ∈ Finset.range (n + 1), cEx j k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (n + 1), ((n + 1 : ℝ) * (η * (|Z| / (n + 1 : ℝ)) ^ 2)) :=
      Finset.sum_le_sum fun j hj ↦ (by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum (hcell_bound j hj)).trans_eq (by simp))
    _ = η * |Z| ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hn1.ne']
    _ < ε := by
      simp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : |Z| ^ 2 < (|Z| + 1) ^ 2 := by nlinarith [abs_nonneg Z]
      nlinarith

/-- The double correlation integral `doubleCorrelationIntegral corr Z` of a centered Gaussian
field with continuous covariance is always nonnegative. -/
theorem doubleCorrelationIntegral_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    0 ≤ doubleCorrelationIntegral corr Z :=
  ge_of_tendsto (tendsto_variance_fieldRiemannSum hG hcorr Z)
    (Eventually.of_forall fun _ ↦ variance_nonneg _ _)

private def doubleCorrNNReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) : ℝ≥0 :=
  ⟨doubleCorrelationIntegral corr Z, doubleCorrelationIntegral_nonneg hG hcorr Z⟩

/-- The path integral `ω ↦ ∫ z in 0..Z, G z ω` of a sample-continuous centered Gaussian random
field is `AEMeasurable` with respect to `P`. -/
theorem aemeasurable_fieldIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (Z : ℝ) :
    AEMeasurable (fieldIntegral G Z) P :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n ↦ (hasGaussianLaw_fieldRiemannSum hG Z n).aemeasurable)
    (ae_of_all _ fun ω ↦ tendsto_fieldRiemannSum hG Z ω)

/-- The pushforward law of the path integral `ω ↦ ∫ z in 0..Z, G z ω` is the centered real
Gaussian distribution `gaussianReal 0 ⟨doubleCorrelationIntegral corr Z, _⟩`. -/
theorem law_fieldIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    P.map (fieldIntegral G Z) =
      gaussianReal 0 ⟨doubleCorrelationIntegral corr Z,
        doubleCorrelationIntegral_nonneg hG hcorr Z⟩ := by
  have := hG.isProbabilityMeasure
  have hae := aemeasurable_fieldIntegral hG Z
  let v : ℝ≥0 := doubleCorrNNReal hG hcorr Z
  change P.map (fieldIntegral G Z) = gaussianReal 0 v
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hae (by fun_prop)]
  have hlim_rhs :
      Tendsto (fun n ↦ Complex.exp (-(Var[fieldRiemannSum G Z n; P] : ℂ) * (t : ℂ) ^ 2 / 2))
        atTop (𝓝 (Complex.exp ((t : ℂ) * (0 : ℝ) * I - (v : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    have hvar := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_variance_fieldRiemannSum hG hcorr Z)
    have harg : Tendsto (fun n ↦ -(Var[fieldRiemannSum G Z n; P] : ℂ) * (t : ℂ) ^ 2 / 2)
        atTop (𝓝 ((t : ℂ) * (0 : ℝ) * I - (v : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      have hsub := ((hvar.neg.mul_const ((t : ℂ) ^ 2)).div_const (2 : ℂ))
      have heq_lim : (-↑(doubleCorrelationIntegral corr Z) * (t : ℂ) ^ 2 / 2) =
          ((t : ℂ) * (0 : ℝ) * I - ((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
        change (-↑(doubleCorrelationIntegral corr Z) * (t : ℂ) ^ 2 / 2) =
          ((t : ℂ) * (0 : ℝ) * I - (doubleCorrelationIntegral corr Z : ℂ) * (t : ℂ) ^ 2 / 2)
        simp only [ofReal_zero, mul_zero, zero_mul, zero_sub]; ring
      exact heq_lim ▸ hsub
    exact Complex.continuous_exp.continuousAt.tendsto.comp harg
  have hlim_lhs :
      Tendsto (fun n ↦ ∫ ω, Complex.exp ((t : ℂ) * (fieldRiemannSum G Z n ω : ℂ) * I) ∂P)
        atTop (𝓝 (∫ ω, Complex.exp ((t : ℂ) * (fieldIntegral G Z ω : ℂ) * I) ∂P)) := by
    have hcont_char : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * I)) := by fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ hcont_char.aestronglyMeasurable.comp_aemeasurable
        (hasGaussianLaw_fieldRiemannSum hG Z n).aemeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · rw [show ((t : ℂ) * (fieldRiemannSum G Z n ω : ℂ) * I) =
          ((t * fieldRiemannSum G Z n ω : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · exact Complex.continuous_exp.continuousAt.tendsto.comp
        ((((Complex.continuous_ofReal.tendsto _).comp
          (tendsto_fieldRiemannSum hG Z ω)).const_mul _).mul_const _)
  have heq_n : ∀ n : ℕ,
      (∫ ω, Complex.exp ((t : ℂ) * (fieldRiemannSum G Z n ω : ℂ) * I) ∂P) =
        Complex.exp (-(Var[fieldRiemannSum G Z n; P] : ℂ) * (t : ℂ) ^ 2 / 2) := fun n ↦ by
    have hgn := hasGaussianLaw_fieldRiemannSum hG Z n
    have hcf := hgn.charFun_map_eq t
    rw [charFun_apply_real, integral_map hgn.aemeasurable (by fun_prop)] at hcf
    have hmean0 : (∫ x : Ω, inner ℝ t (fieldRiemannSum G Z n x) ∂P) = 0 := by
      simp only [RCLike.inner_apply, conj_trivial]
      rw [integral_mul_const, integral_fieldRiemannSum hG Z n, zero_mul]
    have hvar_eq : Var[fun ω ↦ inner ℝ t (fieldRiemannSum G Z n ω); P] =
        t ^ 2 * Var[fieldRiemannSum G Z n; P] := by
      rw [show (fun ω ↦ inner ℝ t (fieldRiemannSum G Z n ω)) =
          fun ω ↦ t * fieldRiemannSum G Z n ω by ext ω; simp [RCLike.inner_apply, mul_comm],
        variance_const_mul]
    rw [hcf, hmean0, hvar_eq]; push_cast; ring_nf
  simp_rw [heq_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma law_fieldIntegral_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    P.map (fieldIntegral G Z) = gaussianReal 0 (doubleCorrNNReal hG hcorr Z) :=
  law_fieldIntegral hG hcorr Z

/-- The path integral `ω ↦ ∫ z in 0..Z, G z ω` has a Gaussian law (`Proposition B.1`). -/
theorem hasGaussianLaw_fieldIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    HasGaussianLaw (fieldIntegral G Z) P :=
  ⟨aemeasurable_fieldIntegral hG Z, by rw [law_fieldIntegral_nnreal hG hcorr Z]; infer_instance⟩

/-- The expectation of the path integral of a centered Gaussian random field vanishes
(`Proposition B.2`). -/
theorem integral_fieldIntegral_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    ∫ ω, fieldIntegral G Z ω ∂P = 0 := by
  calc
    ∫ ω, fieldIntegral G Z ω ∂P = ∫ x : ℝ, x ∂(P.map (fieldIntegral G Z)) := by
      rw [integral_map (aemeasurable_fieldIntegral hG Z) (by fun_prop)]
    _ = 0 := by rw [law_fieldIntegral_nnreal hG hcorr Z, integral_id_gaussianReal]

/-- The variance of the path integral `fieldIntegral G Z` equals the double correlation integral
`doubleCorrelationIntegral corr Z`. -/
theorem variance_fieldIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    Var[fieldIntegral G Z; P] = doubleCorrelationIntegral corr Z := by
  calc
    Var[fieldIntegral G Z; P] = Var[id; P.map (fieldIntegral G Z)] := by
      rw [variance_map (by fun_prop) (aemeasurable_fieldIntegral hG Z)]; rfl
    _ = doubleCorrelationIntegral corr Z := by
      rw [law_fieldIntegral_nnreal hG hcorr Z, variance_id_gaussianReal]; rfl

/-- Every path `Z ↦ ∫ z in 0..Z, G z ω` of a sample-continuous random field is continuous
(`Definition 2.1(3)`, Equation (2.6); `Lemma A.2`). -/
theorem continuous_fieldIntegral {Ω : Type*} {G : ℝ → Ω → ℝ}
    (hG_cont : ∀ ω : Ω, Continuous (fun z ↦ G z ω)) (ω : Ω) :
    Continuous (fun Z : ℝ ↦ fieldIntegral G Z ω) :=
  continuous_iff_continuousAt.mpr fun Z ↦
    ((hG_cont ω).integral_hasStrictDerivAt 0 Z).hasDerivAt.continuousAt

private lemma integral_fieldRiemannSum_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (Z₁ Z₂ : ℝ) (n m : ℕ) :
    ∫ ω, fieldRiemannSum G Z₁ n ω * fieldRiemannSum G Z₂ m ω ∂P =
      (Z₁ / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1),
        uniformRiemannSum (corr ((j : ℝ) * Z₁ / (n + 1 : ℝ))) Z₂ m := by
  simp only [fieldRiemannSum, uniformRiemannSum]
  have hrew : ∀ ω, ((Z₁ / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1),
        G ((j : ℝ) * Z₁ / (n + 1 : ℝ)) ω) * ((Z₂ / (m + 1 : ℝ)) *
        ∑ k ∈ Finset.range (m + 1), G ((k : ℝ) * Z₂ / (m + 1 : ℝ)) ω) =
      (Z₁ / (n + 1 : ℝ)) * (Z₂ / (m + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (m + 1),
          G ((j : ℝ) * Z₁ / (n + 1 : ℝ)) ω * G ((k : ℝ) * Z₂ / (m + 1 : ℝ)) ω := fun ω ↦ by
    rw [mul_mul_mul_comm, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _)
  simp_rw [hrew]; rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hG.integrable_mul _ _, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hG.integrable_mul _ _]; simp only [hG.cov_eq]

private lemma tendsto_integral_fieldRiemannSum_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z₁ Z₂ : ℝ) :
    Tendsto
      (fun p : ℕ × ℕ ↦ ∫ ω, fieldRiemannSum G Z₁ p.1 ω * fieldRiemannSum G Z₂ p.2 ω ∂P)
      (atTop ×ˢ atTop) (𝓝 (∫ z₁ in (0 : ℝ)..Z₁, ∫ z₂ in (0 : ℝ)..Z₂, corr z₁ z₂)) := by
  let g : ℝ → ℝ := fun z₁ ↦ ∫ z₂ in (0 : ℝ)..Z₂, corr z₁ z₂
  rw [Filter.prod_atTop_atTop_eq, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_uniformRiemannSum (continuous_parametric_intervalIntegral_corr hcorr 0 Z₂) Z₁)
    (ε / 2) (by positivity)
  let η : ℝ := (ε / 2) / ((|Z₁| + 1) * (|Z₂| + 1))
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_uIcc.prod isCompact_uIcc).uniformContinuousOn_of_continuous hcorr.continuousOn)
    η (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|Z₂| / δ)
  refine ⟨(N₁, N₂), fun ⟨n, m⟩ ⟨hn, hm⟩ ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hinner : ∀ z₁ ∈ [[(0 : ℝ), Z₁]],
      |uniformRiemannSum (corr z₁) Z₂ m - g z₁| ≤ η * |Z₂| := fun z₁ hz₁ ↦
    abs_uniformRiemannSum_sub_le (continuous_slice_corr hcorr z₁) (grid_step_lt hδ hN₂ hm)
      fun x hx y hy hxy ↦ by
        have hdist : dist (z₁, x) (z₁, y) < δ := by
          simpa [Prod.dist_eq, max_eq_right dist_nonneg] using hxy
        exact (Real.dist_eq _ _ ▸ hδ_spec (z₁, x) ⟨hz₁, hx⟩ (z₁, y) ⟨hz₁, hy⟩ hdist).le
  have hdiff1 : dist (∫ ω, fieldRiemannSum G Z₁ n ω * fieldRiemannSum G Z₂ m ω ∂P)
      (uniformRiemannSum g Z₁ n) < ε / 2 := by
    rw [Real.dist_eq, integral_fieldRiemannSum_mul hG Z₁ Z₂ n m, uniformRiemannSum_def,
      ← mul_sub, abs_mul, abs_div, abs_of_pos hn1, ← Finset.sum_sub_distrib]
    have hle : (|Z₁| / (n + 1 : ℝ)) * |∑ j ∈ Finset.range (n + 1),
          (uniformRiemannSum (corr ((j : ℝ) * Z₁ / (n + 1 : ℝ))) Z₂ m -
            g ((j : ℝ) * Z₁ / (n + 1 : ℝ)))| ≤ η * (|Z₁| * |Z₂|) := by
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun j hj ↦ hinner _
          (grid_point_mem_uIcc (Finset.mem_range.mp hj).le)) (by positivity)).trans_eq ?_
      simp; field_simp [hn1.ne']
    refine hle.trans_lt ?_
    simp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : |Z₁| * |Z₂| < (|Z₁| + 1) * (|Z₂| + 1) := by nlinarith [abs_nonneg Z₁, abs_nonneg Z₂]
    nlinarith
  exact (dist_triangle _ (uniformRiemannSum g Z₁ n) _).trans_lt
    ((add_lt_add hdiff1 (hN₁ n hn)).trans_eq (add_halves ε))

private lemma inner_toLp_eq_integral_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h₁ h₂
  simp only [RCLike.inner_apply, conj_trivial]; rw [h₁, h₂, mul_comm]

private lemma exists_seq_tendsto_ae_of_tendsto_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Lp ℝ 2 P} {y : Lp ℝ 2 P} (hlim : Tendsto f atTop (𝓝 y)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun i ↦ (f (ns i) : Ω → ℝ) ω) atTop (𝓝 ((y : Ω → ℝ) ω)) := by
  have heLp : Tendsto (fun n ↦ eLpNorm ((f n : Ω → ℝ) - (y : Ω → ℝ)) 2 P) atTop (𝓝 0) := by
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal ‖f n - y‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    refine hofReal.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (f n) y)
  exact (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    heLp).exists_seq_tendsto_ae

private lemma tendsto_toLp_fieldRiemannSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    Tendsto
      (fun n ↦ (hasGaussianLaw_fieldRiemannSum hG Z n).memLp_two.toLp (fieldRiemannSum G Z n))
      atTop (𝓝 ((hasGaussianLaw_fieldIntegral hG hcorr Z).memLp_two.toLp (fieldIntegral G Z))) := by
  let R : ℕ → Lp ℝ 2 P := fun n ↦
    (hasGaussianLaw_fieldRiemannSum hG Z n).memLp_two.toLp (fieldRiemannSum G Z n)
  have hcauchy : CauchySeq R := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have htend : Tendsto (fun p : ℕ × ℕ ↦ inner ℝ (R p.1) (R p.2)) (atTop ×ˢ atTop)
        (𝓝 (doubleCorrelationIntegral corr Z)) := by
      rw [doubleCorrelationIntegral_def]
      exact (tendsto_integral_fieldRiemannSum_mul hG hcorr Z Z).congr fun p ↦
        (inner_toLp_eq_integral_mul _ _).symm
    rw [Filter.prod_atTop_atTop_eq, Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (ε ^ 2 / 4) (by positivity)
    refine ⟨max N.1 N.2, fun m hm n hn ↦ ?_⟩
    have hbd (a b) (ha : max N.1 N.2 ≤ a) (hb : max N.1 N.2 ≤ b) :=
      Real.dist_eq _ _ ▸ hN (a, b) ⟨(le_max_left _ _).trans ha, (le_max_right _ _).trans hb⟩
    have hsq : dist (R m) (R n) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right]
      linarith [(abs_lt.mp (hbd m m hm hm)).2, (abs_lt.mp (hbd m n hm hn)).1,
        (abs_lt.mp (hbd n m hn hm)).1, (abs_lt.mp (hbd n n hn hn)).2]
    nlinarith [dist_nonneg (x := R m) (y := R n)]
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_seq_tendsto_ae_of_tendsto_L2 hf
  have hfeq : (f : Ω → ℝ) =ᵐ[P] fieldIntegral G Z := by
    filter_upwards [hns_ae, ae_all_iff.mpr fun i ↦
      (hasGaussianLaw_fieldRiemannSum hG Z (ns i)).memLp_two.coeFn_toLp] with ω hω_lim hω_eq
    exact tendsto_nhds_unique (hω_lim.congr fun i ↦ hω_eq i)
      ((tendsto_fieldRiemannSum hG Z ω).comp hns_mono.tendsto_atTop)
  have hf_eq :
      f = (hasGaussianLaw_fieldIntegral hG hcorr Z).memLp_two.toLp (fieldIntegral G Z) := by
    rw [← Lp.toLp_coeFn f (Lp.memLp f), MemLp.toLp_eq_toLp_iff]; exact hfeq
  exact hf_eq ▸ hf

/-- Two-point covariance of path integrals of a centered Gaussian random field
(`Definition 2.1(3)`, `Lemma A.2`):
`E[(∫_0^{Z₁} G) (∫_0^{Z₂} G)] = ∫_0^{Z₁} ∫_0^{Z₂} corr(z₁, z₂) dz₂ dz₁`. -/
theorem integral_fieldIntegral_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z₁ Z₂ : ℝ) :
    ∫ ω, fieldIntegral G Z₁ ω * fieldIntegral G Z₂ ω ∂P =
      ∫ z₁ in (0 : ℝ)..Z₁, ∫ z₂ in (0 : ℝ)..Z₂, corr z₁ z₂ := by
  have hlim1 : Tendsto (fun n ↦ inner ℝ
      ((hasGaussianLaw_fieldRiemannSum hG Z₁ n).memLp_two.toLp (fieldRiemannSum G Z₁ n))
      ((hasGaussianLaw_fieldRiemannSum hG Z₂ n).memLp_two.toLp (fieldRiemannSum G Z₂ n)))
      atTop (𝓝 (∫ ω, fieldIntegral G Z₁ ω * fieldIntegral G Z₂ ω ∂P)) := by
    rw [← inner_toLp_eq_integral_mul (hasGaussianLaw_fieldIntegral hG hcorr Z₁).memLp_two
      (hasGaussianLaw_fieldIntegral hG hcorr Z₂).memLp_two]
    exact (tendsto_toLp_fieldRiemannSum hG hcorr Z₁).inner
      (tendsto_toLp_fieldRiemannSum hG hcorr Z₂)
  have hlim2 := ((tendsto_integral_fieldRiemannSum_mul hG hcorr Z₁ Z₂).comp
    (tendsto_id.prodMk tendsto_id)).congr fun n ↦ (inner_toLp_eq_integral_mul
      (hasGaussianLaw_fieldRiemannSum hG Z₁ n).memLp_two
      (hasGaussianLaw_fieldRiemannSum hG Z₂ n).memLp_two).symm
  exact tendsto_nhds_unique hlim1 hlim2

private theorem law_of_tendsto_ae_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hZ : ∀ n, HasGaussianLaw (Z n) P)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Y ω)))
    {m v : ℝ} (hv : 0 ≤ v)
    (hmean : Tendsto (fun n ↦ ∫ ω, Z n ω ∂P) atTop (𝓝 m))
    (hvar : Tendsto (fun n ↦ Var[Z n; P]) atTop (𝓝 v)) :
    P.map Y = gaussianReal m ⟨v, hv⟩ := by
  have hae : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hZ n).aemeasurable) hY
  let vnn : ℝ≥0 := ⟨v, hv⟩
  change P.map Y = gaussianReal m vnn
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hae (by fun_prop)]
  have hlim_rhs :
      Tendsto (fun n ↦ Complex.exp ((t : ℂ) * ((∫ ω, Z n ω ∂P : ℝ) : ℂ) * I -
          (Var[Z n; P] : ℂ) * (t : ℂ) ^ 2 / 2))
        atTop (𝓝 (Complex.exp ((t : ℂ) * (m : ℂ) * I - (vnn : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    have hm' := (((Complex.continuous_ofReal.tendsto m).comp hmean).const_mul (t : ℂ)).mul_const I
    have hv' :=
      (((Complex.continuous_ofReal.tendsto v).comp hvar).mul_const ((t : ℂ) ^ 2)).div_const (2 : ℂ)
    exact Complex.continuous_exp.continuousAt.tendsto.comp (hm'.sub hv')
  have hlim_lhs :
      Tendsto (fun n ↦ ∫ ω, Complex.exp ((t : ℂ) * (Z n ω : ℂ) * I) ∂P)
        atTop (𝓝 (∫ ω, Complex.exp ((t : ℂ) * (Y ω : ℂ) * I) ∂P)) := by
    have hcont_char : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * I)) := by fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ hcont_char.aestronglyMeasurable.comp_aemeasurable (hZ n).aemeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · rw [show ((t : ℂ) * (Z n ω : ℂ) * I) = ((t * Z n ω : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hY] with ω hω
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        ((((Complex.continuous_ofReal.tendsto _).comp hω).const_mul _).mul_const _)
  have heq_n : ∀ n : ℕ,
      (∫ ω, Complex.exp ((t : ℂ) * (Z n ω : ℂ) * I) ∂P) =
        Complex.exp ((t : ℂ) * ((∫ ω, Z n ω ∂P : ℝ) : ℂ) * I -
          (Var[Z n; P] : ℂ) * (t : ℂ) ^ 2 / 2) := fun n ↦ by
    have hcf := (hZ n).charFun_map_eq t
    rw [charFun_apply_real, integral_map (hZ n).aemeasurable (by fun_prop)] at hcf
    have hmean_eq : (∫ ω, inner ℝ t (Z n ω) ∂P) = t * ∫ ω, Z n ω ∂P := by
      simp only [RCLike.inner_apply, conj_trivial]
      rw [integral_mul_const, mul_comm]
    have hvar_eq : Var[fun ω ↦ inner ℝ t (Z n ω); P] = t ^ 2 * Var[Z n; P] := by
      rw [show (fun ω ↦ inner ℝ t (Z n ω)) = fun ω ↦ t * Z n ω by
            ext ω; simp [RCLike.inner_apply, mul_comm],
        variance_const_mul]
    rw [hcf, hmean_eq, hvar_eq]; push_cast; ring_nf
  simp_rw [heq_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma hasGaussianLaw_of_tendsto_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Lp ℝ 2 P} {y : Lp ℝ 2 P}
    (hf : ∀ n, HasGaussianLaw (f n) P) (hlim : Tendsto f atTop (𝓝 y)) :
    HasGaussianLaw y P := by
  have hone : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  let oneLp : Lp ℝ 2 P := hone.toLp (fun _ ↦ (1 : ℝ))
  have hmean_eq : ∀ g : Lp ℝ 2 P, ∫ ω, g ω ∂P = inner ℝ oneLp g := fun g ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone.coeFn_toLp] with ω hω
    simp only [RCLike.inner_apply, conj_trivial, oneLp]
    rw [hω, mul_one]
  have hsq_eq : ∀ g : Lp ℝ 2 P, ∫ ω, g ω ^ 2 ∂P = ‖g‖ ^ 2 := fun g ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
  have hvar_eq : ∀ g : Lp ℝ 2 P, Var[g; P] = ‖g‖ ^ 2 - (inner ℝ oneLp g) ^ 2 := fun g ↦ by
    rw [variance_eq_sub (Lp.memLp g), hmean_eq g]
    simpa [Pi.pow_apply] using hsq_eq g
  have hmean : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, y ω ∂P)) := by
    simp_rw [hmean_eq]
    exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim
  have hvar : Tendsto (fun n ↦ Var[f n; P]) atTop (𝓝 Var[y; P]) := by
    simp_rw [hvar_eq]
    exact (((continuous_norm.pow 2).sub
      ((continuous_const.inner continuous_id).pow 2)).continuousAt.tendsto).comp hlim
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_seq_tendsto_ae_of_tendsto_L2 hlim
  let vnn : ℝ≥0 := ⟨Var[y; P], variance_nonneg (y : Ω → ℝ) P⟩
  have hlaw : P.map y = gaussianReal (∫ ω, y ω ∂P) vnn :=
    law_of_tendsto_ae_hasGaussianLaw (fun i ↦ hf (ns i)) hns_ae
      (variance_nonneg (y : Ω → ℝ) P) (hmean.comp hns_mono.tendsto_atTop)
      (hvar.comp hns_mono.tendsto_atTop)
  exact ⟨(Lp.aestronglyMeasurable y).aemeasurable, by rw [hlaw]; infer_instance⟩

private lemma lp_coeFn_finset_sum_smul {X Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (v : X → Lp ℝ 2 P) (s : Finset X) (c : X → ℝ) :
    ((∑ x ∈ s, c x • v x : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ x ∈ s, c x * v x ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    simpa using hω
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • v a) (∑ x ∈ s, c x • v x), Lp.coeFn_smul (c a) (v a),
      ih] with ω hadd hsmul hih
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
    rw [hadd, hsmul, hih, Finset.sum_insert ha]

/-- The spatial path integral `Z ↦ ∫ z in 0..Z, G z` of a sample-continuous centered Gaussian
random field with jointly continuous covariance `corr` is a Gaussian process
(`Definition 2.1(3)`, Equation (2.6); `Lemma A.2`). -/
theorem isGaussianProcess_fieldIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) :
    IsGaussianProcess (fieldIntegral G) P := by
  classical
  have := hG.isProbabilityMeasure
  refine ⟨fun J ↦ ?_⟩
  let X : Ω → J → ℝ := fun ω ↦ J.restrict (fun Z ↦ fieldIntegral G Z ω)
  have hX_meas : AEMeasurable X P :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_fieldIntegral hG i.1
  refine ⟨hX_meas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c : J → ℝ := fun i ↦ L (Pi.single i 1)
  have hLX : (⇑L ∘ X) = fun ω ↦ ∑ i : J, c i * fieldIntegral G i.1 ω := by
    ext ω; change L (X ω) = _; conv_lhs => rw [pi_eq_sum_univ' (X ω)]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  let R_lp (Z : ℝ) (n : ℕ) : Lp ℝ 2 P :=
    (hasGaussianLaw_fieldRiemannSum hG Z n).memLp_two.toLp (fieldRiemannSum G Z n)
  let I_lp (Z : ℝ) : Lp ℝ 2 P :=
    (hasGaussianLaw_fieldIntegral hG hcorr Z).memLp_two.toLp (fieldIntegral G Z)
  let f : ℕ → Lp ℝ 2 P := fun n ↦ ∑ i : J, c i • R_lp i.1 n
  let y : Lp ℝ 2 P := ∑ i : J, c i • I_lp i.1
  have hf_gauss : ∀ n : ℕ, HasGaussianLaw (f n) P := fun n ↦ by
    have hY : IsGaussianProcess (fun (p : J × ℕ) ω ↦
        (c p.1 * (p.1.1 / (n + 1 : ℝ))) * G ((p.2 : ℝ) * p.1.1 / (n + 1 : ℝ)) ω) P :=
      hG.isGaussianProcess.of_isGaussianProcess fun p ↦
        ⟨{((p.2 : ℝ) * p.1.1 / (n + 1 : ℝ))}, (c p.1 * (p.1.1 / (n + 1 : ℝ))) •
          ContinuousLinearMap.proj ⟨_, Finset.mem_singleton_self _⟩, fun _ ↦ rfl⟩
    refine (hY.hasGaussianLaw_fun_sum
      (I := (Finset.univ : Finset J) ×ˢ Finset.range (n + 1))).congr ?_
    filter_upwards [lp_coeFn_finset_sum_smul (fun i : J ↦ R_lp i.1 n) Finset.univ c,
      ae_all_iff.mpr fun i : J ↦ (hasGaussianLaw_fieldRiemannSum hG i.1 n).memLp_two.coeFn_toLp]
      with ω hsum hR
    rw [hsum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only; rw [hR i, fieldRiemannSum_def, uniformRiemannSum_def, ← Finset.mul_sum, mul_assoc]
  have hlim : Tendsto f atTop (𝓝 y) := by
    change Tendsto (fun n ↦ ∑ i ∈ (Finset.univ : Finset J), c i • R_lp i.1 n) atTop
      (𝓝 (∑ i ∈ (Finset.univ : Finset J), c i • I_lp i.1))
    induction (Finset.univ : Finset J) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((tendsto_toLp_fieldRiemannSum hG hcorr a.1).const_smul (c a)).add ih
  have hy_ae : (y : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i : J, c i * fieldIntegral G i.1 ω := by
    filter_upwards [lp_coeFn_finset_sum_smul (fun i : J ↦ I_lp i.1) Finset.univ c,
      ae_all_iff.mpr fun i : J ↦ (hasGaussianLaw_fieldIntegral hG hcorr i.1).memLp_two.coeFn_toLp]
      with ω hsum hI
    rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hI i]
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX_meas, hLX]
  exact ⟨_, _, ((hasGaussianLaw_of_tendsto_L2 hf_gauss hlim).congr hy_ae).map_eq_gaussianReal⟩

/-- The spatial path integral `Z ↦ ∫ z in 0..Z, G z` of a sample-continuous centered Gaussian
random field with jointly continuous covariance `corr` is itself a sample-continuous centered
Gaussian random field (`Definition 2.1(3)`, Equation (2.6); `Lemma A.2`). -/
theorem isCenteredGaussianField_fieldIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) :
    IsCenteredGaussianField (fieldIntegral G)
      (fun Z₁ Z₂ ↦ ∫ z₁ in (0 : ℝ)..Z₁, ∫ z₂ in (0 : ℝ)..Z₂, corr z₁ z₂) P :=
  ⟨isGaussianProcess_fieldIntegral hG hcorr,
    integral_fieldIntegral_eq_zero hG hcorr,
    integral_fieldIntegral_mul hG hcorr,
    continuous_fieldIntegral hG.continuous_sample⟩

/-! ### 1b. General-Domain Gaussianity of Weighted Sums and Set Integrals (Proposition B.1) -/

/-- Any finite weighted sum of evaluations of a real Gaussian random field on an arbitrary
domain `X` has a Gaussian law (`Proposition B.1`). -/
theorem hasGaussianLaw_finset_weighted_sum {X Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {G : X → Ω → ℝ} {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (s : Finset ι) (x : ι → X) (w : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ q ∈ s, w q * G (x q) ω) P := by
  have hY : IsGaussianProcess (fun (q : ι) ω ↦ w q * G (x q) ω) P :=
    hGp.of_isGaussianProcess fun q ↦
      ⟨{x q}, w q • ContinuousLinearMap.proj ⟨x q, Finset.mem_singleton_self (x q)⟩,
        fun _ ↦ rfl⟩
  exact hY.hasGaussianLaw_fun_sum (I := s)

/-- Pushforward Gaussian law for the `P`-a.e. limit of finite weighted sums of a Gaussian random
field on an arbitrary domain `X` (`Proposition B.1`). -/
theorem law_of_tendsto_weighted_sum {X Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {G : X → Ω → ℝ} {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (s : ℕ → Finset ι) (x : ℕ → ι → X) (w : ℕ → ι → ℝ) {Y : Ω → ℝ}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ q ∈ s n, w n q * G (x n q) ω) atTop (𝓝 (Y ω)))
    {m v : ℝ} (hv : 0 ≤ v)
    (hmean : Tendsto (fun n ↦ ∫ ω, (∑ q ∈ s n, w n q * G (x n q) ω) ∂P) atTop (𝓝 m))
    (hvar : Tendsto (fun n ↦ Var[fun ω ↦ ∑ q ∈ s n, w n q * G (x n q) ω; P]) atTop (𝓝 v)) :
    P.map Y = gaussianReal m ⟨v, hv⟩ := by
  have := hGp.isProbabilityMeasure
  exact law_of_tendsto_ae_hasGaussianLaw
    (fun n ↦ hasGaussianLaw_finset_weighted_sum hGp (s n) (x n) (w n)) hY hv hmean hvar

/-- Any `P`-a.e. limit of finite weighted sums of a Gaussian random field on an arbitrary domain
`X` with convergent means and variances has a Gaussian law (`Proposition B.1`). -/
theorem hasGaussianLaw_of_tendsto_weighted_sum {X Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {G : X → Ω → ℝ} {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (s : ℕ → Finset ι) (x : ℕ → ι → X) (w : ℕ → ι → ℝ) {Y : Ω → ℝ}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ q ∈ s n, w n q * G (x n q) ω) atTop (𝓝 (Y ω)))
    {m v : ℝ}
    (hmean : Tendsto (fun n ↦ ∫ ω, (∑ q ∈ s n, w n q * G (x n q) ω) ∂P) atTop (𝓝 m))
    (hvar : Tendsto (fun n ↦ Var[fun ω ↦ ∑ q ∈ s n, w n q * G (x n q) ω; P]) atTop (𝓝 v)) :
    HasGaussianLaw Y P := by
  have hv : 0 ≤ v := ge_of_tendsto hvar (Eventually.of_forall fun _ ↦ variance_nonneg _ _)
  let vnn : ℝ≥0 := ⟨v, hv⟩
  have hlaw : P.map Y = gaussianReal m vnn :=
    law_of_tendsto_weighted_sum hGp s x w hY hv hmean hvar
  have hae : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n ↦ (hasGaussianLaw_finset_weighted_sum hGp (s n) (x n) (w n)).aemeasurable) hY
  exact ⟨hae, by rw [hlaw]; infer_instance⟩

/-- Pushforward Gaussian law for a general-domain set integral `ω ↦ ∫ y in D, G y ω ∂μ`
(covering both volume integrals `∫_D G dμ_n` and surface integrals `∫_{∂D} G dμ_{n-1}`) obtained
as a `P`-a.e. limit of partition sums (`Proposition B.1`). -/
theorem law_setIntegral_of_tendsto_partitionSum {X Ω ι : Type*} {mX : MeasurableSpace X}
    {mΩ : MeasurableSpace Ω} {μ : Measure X} {D : Set X} {G : X → Ω → ℝ} {P : Measure Ω}
    (hGp : IsGaussianProcess G P) (s : ℕ → Finset ι) (x : ℕ → ι → X) (w : ℕ → ι → ℝ)
    (hlim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∑ q ∈ s n, w n q * G (x n q) ω) atTop (𝓝 (∫ y in D, G y ω ∂μ)))
    {m v : ℝ} (hv : 0 ≤ v)
    (hmean : Tendsto (fun n ↦ ∫ ω, (∑ q ∈ s n, w n q * G (x n q) ω) ∂P) atTop (𝓝 m))
    (hvar : Tendsto (fun n ↦ Var[fun ω ↦ ∑ q ∈ s n, w n q * G (x n q) ω; P]) atTop (𝓝 v)) :
    P.map (fun ω ↦ ∫ y in D, G y ω ∂μ) = gaussianReal m ⟨v, hv⟩ :=
  law_of_tendsto_weighted_sum hGp s x w hlim hv hmean hvar

/-- General-domain partition-sum Gaussianity (`Proposition B.1`):
any volume or surface set integral `ω ↦ ∫ y in D, G y ω ∂μ` arising as the `P`-a.e. limit of
finite weighted partition sums of a Gaussian random field with convergent means and variances
has a Gaussian law. -/
theorem hasGaussianLaw_setIntegral_of_tendsto_partitionSum {X Ω ι : Type*}
    {mX : MeasurableSpace X} {mΩ : MeasurableSpace Ω} {μ : Measure X} {D : Set X}
    {G : X → Ω → ℝ} {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (s : ℕ → Finset ι) (x : ℕ → ι → X) (w : ℕ → ι → ℝ)
    (hlim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∑ q ∈ s n, w n q * G (x n q) ω) atTop (𝓝 (∫ y in D, G y ω ∂μ)))
    {m v : ℝ}
    (hmean : Tendsto (fun n ↦ ∫ ω, (∑ q ∈ s n, w n q * G (x n q) ω) ∂P) atTop (𝓝 m))
    (hvar : Tendsto (fun n ↦ Var[fun ω ↦ ∑ q ∈ s n, w n q * G (x n q) ω; P]) atTop (𝓝 v)) :
    HasGaussianLaw (fun ω ↦ ∫ y in D, G y ω ∂μ) P :=
  hasGaussianLaw_of_tendsto_weighted_sum hGp s x w hlim hmean hvar

/-- Unconditional general-domain Gaussianity of set integrals (`Proposition B.1`):
for any `SigmaFinite` measure space `(X, mX, μ)` and finite-measure domain `D ⊆ X`
(`μ D ≠ ⊤`), the set integral `ω ↦ ∫ x in D, G x ω ∂μ` of a jointly measurable, `L²`-integrable
Gaussian random field `G` has a Gaussian law. -/
theorem hasGaussianLaw_setIntegral {X Ω : Type*} {mX : MeasurableSpace X}
    {mΩ : MeasurableSpace Ω} {μ : Measure X} {P : Measure Ω} [SigmaFinite μ]
    {D : Set X} (hD : μ D ≠ ⊤) {G : X → Ω → ℝ}
    (hGp : IsGaussianProcess G P)
    (hG_meas : AEStronglyMeasurable (Function.uncurry G) ((μ.restrict D).prod P))
    (hG_sq : IntegrableOn (fun p : X × Ω ↦ G p.1 p.2 ^ 2) (D ×ˢ univ) (μ.prod P)) :
    HasGaussianLaw (fun ω ↦ ∫ x in D, G x ω ∂μ) P := by
  have := hGp.isProbabilityMeasure
  by_cases hD0 : μ D = 0
  · have hzero : (fun ω ↦ ∫ x in D, G x ω ∂μ) = fun _ ↦ (0 : ℝ) := by
      ext ω; simp [Measure.restrict_eq_zero.mpr hD0]
    rw [hzero]
    have h0 := hasGaussianLaw_finset_weighted_sum hGp (∅ : Finset X) id (fun _ ↦ 0)
    simpa using h0
  have hDreal_pos : 0 < μ.real D := ENNReal.toReal_pos hD0 hD
  have hD_ne : (μ D).toReal ≠ 0 := hDreal_pos.ne'
  have hfinD : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hD.lt_top⟩
  let Y : Ω → ℝ := fun ω ↦ ∫ x in D, G x ω ∂μ
  have hG_sq' : Integrable (fun p : X × Ω ↦ G p.1 p.2 ^ 2) ((μ.restrict D).prod P) := by
    rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict]; exact hG_sq
  have hG_swap : AEStronglyMeasurable (fun p : Ω × X ↦ G p.2 p.1) (P.prod (μ.restrict D)) :=
    hG_meas.comp_measurePreserving Measure.measurePreserving_swap
  have hY_meas : AEStronglyMeasurable Y P := hG_swap.integral_prod_right'
  have hslice_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun x ↦ G x ω) (μ.restrict D) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hG_swap.ae_eq_mk] with ω hω
    exact ⟨fun x ↦ hG_swap.mk (fun p : Ω × X ↦ G p.2 p.1) (ω, x),
      hG_swap.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, hω⟩
  let ν : Measure X := (μ D)⁻¹ • μ.restrict D
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hD0 hD]⟩
  have hY_sq_le : ∀ᵐ ω ∂P, Y ω ^ 2 ≤ μ.real D * ∫ x in D, G x ω ^ 2 ∂μ := by
    filter_upwards [hG_sq'.prod_left_ae, hslice_meas] with ω hsq_ω hmeas_ω
    have habs_int : Integrable (fun x ↦ |G x ω|) (μ.restrict D) :=
      ((integrable_const (1 : ℝ)).add hsq_ω).mono'
        (continuous_abs.comp_aestronglyMeasurable hmeas_ω) <| ae_of_all _ fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
        nlinarith [sq_nonneg (|G x ω| - 1), sq_abs (G x ω)]
    have hsq_abs : Integrable (fun x ↦ |G x ω| ^ 2) (μ.restrict D) := by
      simpa [sq_abs] using hsq_ω
    have hjensen := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (μ := ν)
      (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun x ↦ abs_nonneg (G x ω))
      (habs_int.smul_measure (ENNReal.inv_ne_top.mpr hD0))
      (hsq_abs.smul_measure (ENNReal.inv_ne_top.mpr hD0))
    simp only [ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, sq_abs] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen (sq_nonneg (μ.real D))
    have hlhs : (μ.real D) ^ 2 * ((μ D).toReal⁻¹ * ∫ x in D, |G x ω| ∂μ) ^ 2 =
        (∫ x in D, |G x ω| ∂μ) ^ 2 := by
      rw [Measure.real, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hD_ne, one_pow, one_mul]
    have hrhs : (μ.real D) ^ 2 * ((μ D).toReal⁻¹ * ∫ x in D, G x ω ^ 2 ∂μ) =
        μ.real D * ∫ x in D, G x ω ^ 2 ∂μ := by
      rw [Measure.real,
        show (μ D).toReal ^ 2 * ((μ D).toReal⁻¹ * ∫ x in D, G x ω ^ 2 ∂μ) =
          (μ D).toReal * ((μ D).toReal * (μ D).toReal⁻¹) * ∫ x in D, G x ω ^ 2 ∂μ by ring,
        mul_inv_cancel₀ hD_ne, mul_one]
    rw [hlhs, hrhs] at hmul
    exact (sq_abs (Y ω)).symm.le.trans <|
      (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2).trans hmul
  have hY_mem : MemLp Y 2 P := by
    rw [memLp_two_iff_integrable_sq hY_meas]
    refine (hG_sq'.integral_prod_right.const_mul (μ.real D)).mono'
      (hY_meas.pow 2) ?_
    filter_upwards [hY_sq_le] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Y ω))] using hω
  have hGx : ∀ x : X, HasGaussianLaw (G x) P := fun x ↦ by
    have h1 := hasGaussianLaw_finset_weighted_sum hGp ({()} : Finset PUnit) (fun _ ↦ x) (fun _ ↦ 1)
    simpa using h1
  let v : X → Lp ℝ 2 P := fun x ↦ (hGx x).memLp_two.toLp (G x)
  let V : Submodule ℝ (Lp ℝ 2 P) := Submodule.span ℝ (Set.range v)
  let S : Submodule ℝ (Lp ℝ 2 P) := V.topologicalClosure
  have : IsClosed (S : Set (Lp ℝ 2 P)) := V.isClosed_topologicalClosure
  have : CompleteSpace S := IsClosed.completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let y : Lp ℝ 2 P := hY_mem.toLp Y
  have hyS : y ∈ S := by
    rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro h hh
    have h_orth : ∀ x : X, ∫ ω, G x ω * h ω ∂P = 0 := fun x ↦ by
      have hvS : v x ∈ S := V.le_topologicalClosure (Submodule.subset_span ⟨x, rfl⟩)
      have h0 : inner ℝ (v x) h = 0 := (Submodule.mem_orthogonal S h).mp hh (v x) hvS
      rw [L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [(hGx x).memLp_two.coeFn_toLp] with ω hω
      simp [v, hω, mul_comm]
    have hGh_int : Integrable (fun p : X × Ω ↦ G p.1 p.2 * h p.2) ((μ.restrict D).prod P) := by
      refine ((hG_sq'.add ((Lp.memLp h).integrable_sq.comp_snd (μ.restrict D))).div_const 2).mono'
        (hG_meas.mul (Lp.aestronglyMeasurable h).comp_snd) (ae_of_all _ fun p ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|G p.1 p.2| - |h p.2|), abs_mul (G p.1 p.2) (h p.2),
        sq_abs (G p.1 p.2), sq_abs (h p.2)]
    calc
      inner ℝ h y = ∫ ω, y ω * h ω ∂P := by rw [L2.inner_def]; simp [RCLike.inner_apply]
      _ = ∫ ω, Y ω * h ω ∂P := integral_congr_ae <| by
          filter_upwards [hY_mem.coeFn_toLp] with ω hω; rw [hω]
      _ = ∫ ω, (∫ x in D, G x ω * h ω ∂μ) ∂P := by
          congr 1 with ω; rw [integral_mul_const]
      _ = ∫ x in D, (∫ ω, G x ω * h ω ∂P) ∂μ := (MeasureTheory.integral_integral_swap hGh_int).symm
      _ = 0 := by simp [h_orth]
  obtain ⟨f, hfV, hf_lim⟩ := mem_closure_iff_seq_limit.mp hyS
  have hf_gauss : ∀ n : ℕ, HasGaussianLaw (f n) P := fun n ↦ by
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hfV n)
    have hae : (fun ω ↦ ∑ x ∈ c.support, c x * G x ω) =ᵐ[P] (f n : Ω → ℝ) := by
      have hsum : (∑ x ∈ c.support, c x • v x : Lp ℝ 2 P) = f n := by simpa [Finsupp.sum] using hc
      rw [← hsum]
      have hv_ae : ∀ᵐ ω ∂P, ∀ x ∈ c.support, v x ω = G x ω :=
        (ae_ball_iff (Finset.countable_toSet c.support)).mpr fun x _ ↦ (hGx x).memLp_two.coeFn_toLp
      filter_upwards [lp_coeFn_finset_sum_smul v c.support c, hv_ae] with ω hsum_ω hv_ω
      rw [hsum_ω]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hv_ω x hx]
    exact (hasGaussianLaw_finset_weighted_sum hGp c.support id c).congr hae
  exact (hasGaussianLaw_of_tendsto_L2 hf_gauss hf_lim).congr hY_mem.coeFn_toLp

/-! ### 2. Van Kampen Cumulant Expansion and Stochastic Exponential (Theorem 3.3 & Lemma 3.4) -/

/-- The first cumulant of the path integral `fieldIntegral G Z` vanishes. -/
theorem cumulant_fieldIntegral_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    cumulant (fieldIntegral G Z) 1 P = 0 :=
  cumulant_gaussianReal_one ⟨aemeasurable_fieldIntegral hG Z, law_fieldIntegral_nnreal hG hcorr Z⟩

/-- The second cumulant of the path integral `fieldIntegral G Z` equals the double correlation
integral `doubleCorrelationIntegral corr Z`. -/
theorem cumulant_fieldIntegral_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    cumulant (fieldIntegral G Z) 2 P = doubleCorrelationIntegral corr Z :=
  cumulant_gaussianReal_two ⟨aemeasurable_fieldIntegral hG Z, law_fieldIntegral_nnreal hG hcorr Z⟩

/-- Every cumulant of `fieldIntegral G Z` of order `m ≥ 3` vanishes identically
(Gaussian dominance). -/
theorem cumulant_fieldIntegral_of_three_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ)
    {m : ℕ} (hm : 3 ≤ m) :
    cumulant (fieldIntegral G Z) m P = 0 :=
  cumulant_gaussianReal_of_three_le
    ⟨aemeasurable_fieldIntegral hG Z, law_fieldIntegral_nnreal hG hcorr Z⟩ hm

/-- Van Kampen cumulant expansion (`Theorem 3.3`): the moment generating function of
`fieldIntegral G Z` at `t` equals `exp (cgf ...)`, and the cumulant generating function equals
the cumulant series `∑' m : ℕ, (t ^ m / m !) * cumulant (fieldIntegral G Z) m P`, which truncates
at second order `m = 2`. -/
theorem vanKampen_cumulant_expansion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z t : ℝ) :
    mgf (fieldIntegral G Z) P t = Real.exp (cgf (fieldIntegral G Z) P t) ∧
      cgf (fieldIntegral G Z) P t =
        ∑' m : ℕ, (t ^ m / (m ! : ℝ)) * cumulant (fieldIntegral G Z) m P ∧
      mgf (fieldIntegral G Z) P t =
        Real.exp ((1 / 2 : ℝ) * t ^ 2 * doubleCorrelationIntegral corr Z) := by
  let v : ℝ≥0 := doubleCorrNNReal hG hcorr Z
  have hv : (v : ℝ) = doubleCorrelationIntegral corr Z := rfl
  have hlaw : HasLaw (fieldIntegral G Z) (gaussianReal 0 v) P :=
    ⟨aemeasurable_fieldIntegral hG Z, law_fieldIntegral_nnreal hG hcorr Z⟩
  have hmgf : mgf (fieldIntegral G Z) P t =
      Real.exp ((1 / 2 : ℝ) * t ^ 2 * doubleCorrelationIntegral corr Z) := by
    rw [mgf_gaussianReal hlaw t]; simp only [zero_mul, zero_add, hv]; congr 1; ring
  have hcgf : cgf (fieldIntegral G Z) P t =
      (1 / 2 : ℝ) * t ^ 2 * doubleCorrelationIntegral corr Z := by
    rw [cgf_gaussianReal hlaw t]; simp only [zero_mul, zero_add, hv]; ring
  have := hG.isProbabilityMeasure
  have hcum0 : cumulant (fieldIntegral G Z) 0 P = 0 := by
    rw [cumulant_def, iteratedDeriv_zero, cgf_zero]
  have hseries :
      (∑' m : ℕ, (t ^ m / (m ! : ℝ)) * cumulant (fieldIntegral G Z) m P) =
        (1 / 2 : ℝ) * t ^ 2 * doubleCorrelationIntegral corr Z := by
    rw [tsum_eq_single 2]
    · rw [cumulant_fieldIntegral_two hG hcorr Z]; simp only [Nat.factorial_two,
      Nat.cast_ofNat]; ring
    · intro m hm
      rcases lt_trichotomy m 2 with hm_lt | rfl | hm_gt
      · interval_cases m
        · simp [hcum0]
        · simp [cumulant_fieldIntegral_one hG hcorr Z]
      · exact False.elim (hm rfl)
      · simp [cumulant_fieldIntegral_of_three_le hG hcorr Z hm_gt]
  exact ⟨by rw [hmgf, hcgf], by rw [hcgf, hseries], hmgf⟩

/-- Cumulant series expansion of `cgf (fieldIntegral G Z) P t` with summation beginning at `m = 1`
(`Theorem 3.3`, Equations (3.13), (3.15), (3.17)). -/
theorem cgf_fieldIntegral_eq_tsum_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z t : ℝ) :
    cgf (fieldIntegral G Z) P t =
      ∑' m : ℕ, (t ^ (m + 1) / (((m + 1) ! : ℕ) : ℝ)) *
        cumulant (fieldIntegral G Z) (m + 1) P := by
  let v : ℝ≥0 := doubleCorrNNReal hG hcorr Z
  have hv : (v : ℝ) = doubleCorrelationIntegral corr Z := rfl
  have hlaw : HasLaw (fieldIntegral G Z) (gaussianReal 0 v) P :=
    ⟨aemeasurable_fieldIntegral hG Z, law_fieldIntegral_nnreal hG hcorr Z⟩
  rw [cgf_gaussianReal hlaw t, tsum_eq_single 1]
  · rw [cumulant_fieldIntegral_two hG hcorr Z, hv]
    simp only [zero_mul, zero_add, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]; ring
  · intro m hm
    rcases lt_trichotomy m 1 with hm_lt | rfl | hm_gt
    · interval_cases m; simp [cumulant_fieldIntegral_one hG hcorr Z]
    · exact False.elim (hm rfl)
    · simp [cumulant_fieldIntegral_of_three_le hG hcorr Z (by omega : 3 ≤ m + 1)]

/-- Moment-series expansion of the moment generating function of `fieldIntegral G Z`
(`Theorem 3.3`, Equations (3.20)–(3.23)):
`mgf (fieldIntegral G Z) P t = ∑' m : ℕ, (t ^ m / (m ! : ℝ)) * moment (fieldIntegral G Z) m P`. -/
theorem vanKampen_moment_series {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z t : ℝ) :
    mgf (fieldIntegral G Z) P t =
      ∑' m : ℕ, (t ^ m / ((m ! : ℕ) : ℝ)) * moment (fieldIntegral G Z) m P := by
  let v : ℝ≥0 := doubleCorrNNReal hG hcorr Z
  have hv : (v : ℝ) = doubleCorrelationIntegral corr Z := rfl
  let f : ℕ → ℝ := fun m ↦ (t ^ m / ((m ! : ℕ) : ℝ)) * moment (fieldIntegral G Z) m P
  let g : ℕ → ℝ := fun k ↦ (t ^ 2 * (v : ℝ) / 2) ^ k / ((k ! : ℕ) : ℝ)
  have hmom_map : ∀ m : ℕ, moment (fieldIntegral G Z) m P =
      ∫ x : ℝ, (x - 0) ^ m ∂gaussianReal 0 v := fun m ↦ by
    rw [moment, ← law_fieldIntegral_nnreal hG hcorr Z,
      integral_map (aemeasurable_fieldIntegral hG Z) (by fun_prop)]
    simp
  have hodd : ∀ k : ℕ, f (2 * k + 1) = 0 := fun k ↦ by
    have hm : moment (fieldIntegral G Z) (2 * k + 1) P = 0 := by
      rw [hmom_map]
      simpa [centralMoment, integral_id_gaussianReal] using
        TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v k
    simp [f, hm]
  have heven : ∀ k : ℕ, f (2 * k) = g k := fun k ↦ by
    have hm : moment (fieldIntegral G Z) (2 * k) P =
        (v : ℝ) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ) := by
      rw [hmom_map]; exact TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v k
    have hfac : (2 * k)! = 2 ^ k * k ! * (2 * k - 1)‼ := by
      cases k with
      | zero => simp
      | succ n =>
        have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
        have h2 := Nat.doubleFactorial_two_mul (n + 1)
        rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
          show 2 * (n + 1) = 2 * n + 1 + 1 by omega, h1,
          ← show 2 * (n + 1) = 2 * n + 1 + 1 by omega, h2]
    have hfac_cast : (((2 * k)! : ℕ) : ℝ) =
        (2 : ℝ) ^ k * ((k ! : ℕ) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) := by exact_mod_cast hfac
    have hdf_ne : ((2 * k - 1 : ℕ)‼ : ℝ) ≠ 0 := by
      have hpos : 0 < (2 * k)! := Nat.factorial_pos (2 * k)
      have hne : (2 * k - 1)‼ ≠ 0 := fun h0 ↦ by rw [hfac, h0, mul_zero] at hpos; omega
      exact_mod_cast hne
    have hkf : ((k ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp only [f, g, hm, hfac_cast, pow_mul]
    rw [div_pow, mul_pow]
    field_simp [hdf_ne, hkf]
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f m := fun m ↦ by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [heven k]; positivity
    · rw [hodd k]
  have hpart : ∀ n : ℕ, ∑ m ∈ Finset.range n, f m = ∑ k ∈ Finset.range ((n + 1) / 2), g k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
          Finset.sum_range_succ, heven k]
      · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega,
          show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega, hodd k, add_zero]
  have hhas_g : HasSum g (Real.exp (t ^ 2 * (v : ℝ) / 2)) := by
    simpa [g, Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (t ^ 2 * (v : ℝ) / 2)
  have htend_div : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hhas_f : HasSum f (Real.exp (t ^ 2 * (v : ℝ) / 2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hf_nonneg]
    exact (hhas_g.tendsto_sum_nat.comp htend_div).congr fun n ↦ (hpart n).symm
  rw [hhas_f.tsum_eq, (vanKampen_cumulant_expansion hG hcorr Z t).2.2, hv]
  congr 1; ring

/-- Beam specialization of the Van Kampen cumulant expansion (`Theorem 3.3`, Equations (3.8) and
(3.24), `LASERTEXNTNUPDATE.tex:398-408, 481-485`) at `t = -α * sigmaA`: the stochastic exponential
expectation equals `exp` of the cumulant series starting at `m = 1`, the higher-order cumulant
tail (`m ≥ 3`) vanishes identically, and the expectation evaluates to
`exp((1/2) * α^2 * sigmaA^2 * doubleCorrelationIntegral corr Z)`. -/
theorem vanKampen_cumulant_expansion_beam {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (sigmaA α Z : ℝ) :
    (∫ ω, Real.exp (-α * sigmaA * fieldIntegral G Z ω) ∂P =
        Real.exp (∑' m : ℕ, ((-α * sigmaA) ^ (m + 1) / (((m + 1) ! : ℕ) : ℝ)) *
          cumulant (fieldIntegral G Z) (m + 1) P)) ∧
      (∑' m : ℕ, ((-α * sigmaA) ^ (m + 3) / (((m + 3) ! : ℕ) : ℝ)) *
        cumulant (fieldIntegral G Z) (m + 3) P = 0) ∧
      (∫ ω, Real.exp (-α * sigmaA * fieldIntegral G Z ω) ∂P =
        Real.exp ((1 / 2 : ℝ) * α ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z)) := by
  have h1 := (vanKampen_cumulant_expansion hG hcorr Z (-α * sigmaA)).1
  rw [mgf, cgf_fieldIntegral_eq_tsum_succ hG hcorr Z (-α * sigmaA)] at h1
  have hcum : ∀ m : ℕ, cumulant (fieldIntegral G Z) (m + 3) P = 0 := fun m ↦
    cumulant_fieldIntegral_of_three_le hG hcorr Z (by omega)
  have h2 :
      (∑' m : ℕ, ((-α * sigmaA) ^ (m + 3) / (((m + 3) ! : ℕ) : ℝ)) *
        cumulant (fieldIntegral G Z) (m + 3) P) = 0 := by
    simp [hcum]
  have h3 :
      ∫ ω, Real.exp (-α * sigmaA * fieldIntegral G Z ω) ∂P =
        Real.exp ((1 / 2 : ℝ) * α ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z) := by
    have h := (vanKampen_cumulant_expansion hG hcorr Z (-α * sigmaA)).2.2
    rw [mgf] at h
    convert h using 2; ring
  exact ⟨h1, h2, h3⟩

/-- Exact expectation of the stochastic exponential (`Lemma 3.4`):
`E[exp(-α * sigmaA * ∫_0^Z G(z) dz)] =
  exp((1/2) * α^2 * sigmaA^2 * doubleCorrelationIntegral corr Z)`. -/
theorem integral_exp_neg_mul_fieldIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (sigmaA α Z : ℝ) :
    ∫ ω, Real.exp (-α * sigmaA * fieldIntegral G Z ω) ∂P =
      Real.exp ((1 / 2 : ℝ) * α ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z) := by
  have h := (vanKampen_cumulant_expansion hG hcorr Z (-α * sigmaA)).2.2
  rw [mgf] at h
  convert h using 2; ring

/-- Ordered-simplex form of the stochastic exponential expectation (`Lemma 3.4`, Equation (3.25)):
when `corr` is symmetric,
`E[exp(-α * sigmaA * ∫_0^Z G(z) dz)] =
  exp(α^2 * sigmaA^2 * ∫_0^Z ∫_0^{z₁} corr(z₁, z₂) dz₂ dz₁)`. -/
theorem integral_exp_neg_mul_fieldIntegral_simplex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2))
    (hsymm : ∀ x y : ℝ, corr x y = corr y x) (sigmaA α Z : ℝ) :
    ∫ ω, Real.exp (-α * sigmaA * fieldIntegral G Z ω) ∂P =
      Real.exp (α ^ 2 * sigmaA ^ 2 *
        ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..z₁, corr z₁ z₂) := by
  rw [integral_exp_neg_mul_fieldIntegral hG hcorr sigmaA α Z,
    doubleCorrelationIntegral_eq_two_mul_simplex hcorr hsymm Z]
  congr 1; ring

/-! ### 3. Stochastic Fubini Theorem (Theorem B.3) -/

/-- Stochastic Fubini theorem for centered Gaussian fields (`Theorem B.3`): the expectation of the
spatial integral equals the spatial integral of the expectation (both `0`). -/
theorem integral_fieldIntegral_swap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (Z : ℝ) :
    ∫ ω, (∫ z in (0 : ℝ)..Z, G z ω) ∂P = ∫ z in (0 : ℝ)..Z, ∫ ω, G z ω ∂P := by
  rw [show (∫ ω, (∫ z in (0 : ℝ)..Z, G z ω) ∂P) = 0 from integral_fieldIntegral_eq_zero hG hcorr Z]
  simp [hG.mean_zero]

/-- General stochastic Fubini theorem (`Theorem B.3`) for any jointly integrable random field
`F : ℝ → Ω → ℝ` over `(0..Z) × Ω` on a `SigmaFinite` measure space. -/
theorem integral_intervalIntegral_swap_general {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SigmaFinite P] {F : ℝ → Ω → ℝ} {Z : ℝ}
    (hF : IntegrableOn (Function.uncurry F) (Ι (0 : ℝ) Z ×ˢ univ) (volume.prod P)) :
    ∫ ω, (∫ z in (0 : ℝ)..Z, F z ω) ∂P = ∫ z in (0 : ℝ)..Z, ∫ ω, F z ω ∂P := by
  have hF' : Integrable (Function.uncurry F) ((volume.restrict (Ι (0 : ℝ) Z)).prod P) := by
    rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict]; exact hF
  exact (intervalIntegral_integral_swap hF').symm

/-- General stochastic Fubini theorem on an arbitrary measure space (`Theorem B.3`): for any
jointly integrable random field `F : X → Ω → ℝ` over `D × Ω` on `SigmaFinite` measure spaces,
expectation commutes with integration over `D`. -/
theorem integral_setIntegral_swap_general {X Ω : Type*} {mX : MeasurableSpace X}
    {mΩ : MeasurableSpace Ω} {μ : Measure X} {P : Measure Ω} [SigmaFinite μ] [SigmaFinite P]
    {D : Set X} {F : X → Ω → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (D ×ˢ univ) (μ.prod P)) :
    ∫ ω, (∫ x in D, F x ω ∂μ) ∂P = ∫ x in D, (∫ ω, F x ω ∂P) ∂μ := by
  have hF' : Integrable (Function.uncurry F) ((μ.restrict D).prod P) := by
    rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict]; exact hF
  exact (MeasureTheory.integral_integral_swap hF').symm

/-- General-domain vanishing expectation of stochastic volume and surface integrals
(`Proposition B.2`): for any `SigmaFinite` measure spaces `(X, mX, μ)` and `(Ω, mΩ, P)` and any
domain `D ⊆ X`, if `G : X → Ω → ℝ` is jointly integrable on `D × Ω` with `∫ ω, G x ω ∂P = 0` for
all `x ∈ D`, then `∫ ω, (∫ x in D, G x ω ∂μ) ∂P = 0`. -/
theorem integral_setIntegral_eq_zero_of_mean_zero {X Ω : Type*} {mX : MeasurableSpace X}
    {mΩ : MeasurableSpace Ω} {μ : Measure X} {P : Measure Ω} [SigmaFinite μ] [SigmaFinite P]
    {D : Set X} {G : X → Ω → ℝ}
    (hG : IntegrableOn (Function.uncurry G) (D ×ˢ univ) (μ.prod P))
    (hmean : ∀ x ∈ D, ∫ ω, G x ω ∂P = 0) :
    ∫ ω, (∫ x in D, G x ω ∂μ) ∂P = 0 := by
  rw [integral_setIntegral_swap_general hG]
  exact setIntegral_eq_zero_of_forall_eq_zero hmean

/-- Linearity of stochastic expectation over finite sums of random fields on an arbitrary spatial
index set (`Theorem B.3`). -/
theorem integral_finset_sum_fields {X ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (s : Finset ι) (F : ι → X → Ω → ℝ) (x : X)
    (hint : ∀ q ∈ s, Integrable (F q x) P) :
    ∫ ω, (∑ q ∈ s, F q x ω) ∂P = ∑ q ∈ s, ∫ ω, F q x ω ∂P :=
  integral_finsetSum s hint

/-! ### 4. General L^ℓ Gaussian Moment Inequalities -/

/-- General `L^ℓ` moment inequality for stochastic set integrals on a finite-measure domain:
if `1 ≤ ℓ`, `D` is measurable with `μ D ≠ ⊤`, `F : X → Ω → ℝ` is jointly `AEStronglyMeasurable`
with `|F|^ℓ` jointly integrable on `D × Ω`, and `∫ ω, |F x ω|^ℓ ∂P ≤ M` for all `x ∈ D`, then
`∫ ω, |∫ x in D, F x ω ∂μ|^ℓ ∂P ≤ M * (μ.real D)^ℓ`. -/
theorem integral_abs_setIntegral_pow_le_general {X Ω : Type*} {mX : MeasurableSpace X}
    {mΩ : MeasurableSpace Ω} {μ : Measure X} {P : Measure Ω} [SigmaFinite μ] [SigmaFinite P]
    {D : Set X} (hDm : MeasurableSet D) (hD : μ D ≠ ⊤) {F : X → Ω → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {M : ℝ} (hF_meas : AEStronglyMeasurable (Function.uncurry F) ((μ.restrict D).prod P))
    (hF_pow : IntegrableOn (fun p : X × Ω ↦ |F p.1 p.2| ^ ℓ) (D ×ˢ univ) (μ.prod P))
    (hbound : ∀ x ∈ D, ∫ ω, |F x ω| ^ ℓ ∂P ≤ M) :
    ∫ ω, |∫ x in D, F x ω ∂μ| ^ ℓ ∂P ≤ M * (μ.real D) ^ ℓ := by
  have hℓ0 : ℓ ≠ 0 := by omega
  by_cases hD0 : μ D = 0
  · simp [Measure.restrict_eq_zero.mpr hD0, Measure.real, hD0, zero_pow hℓ0]
  have hDreal_pos : 0 < μ.real D := ENNReal.toReal_pos hD0 hD
  have hfinD : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hD.lt_top⟩
  let ν : Measure X := (μ D)⁻¹ • μ.restrict D
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hD0 hD]⟩
  have hF_pow' : Integrable (fun p : X × Ω ↦ |F p.1 p.2| ^ ℓ) ((μ.restrict D).prod P) := by
    rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict]; exact hF_pow
  have hF_swap : AEStronglyMeasurable (fun p : Ω × X ↦ F p.2 p.1) (P.prod (μ.restrict D)) :=
    hF_meas.comp_measurePreserving Measure.measurePreserving_swap
  have hslice_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun x ↦ F x ω) (μ.restrict D) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hF_swap.ae_eq_mk] with ω hω
    exact ⟨fun x ↦ hF_swap.mk (fun p : Ω × X ↦ F p.2 p.1) (ω, x),
      hF_swap.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, hω⟩
  have hpt : ∀ᵐ ω ∂P,
      |∫ x in D, F x ω ∂μ| ^ ℓ ≤ (μ.real D) ^ (ℓ - 1) * ∫ x in D, |F x ω| ^ ℓ ∂μ := by
    filter_upwards [hF_pow'.prod_left_ae, hslice_meas] with ω hpow_ω hmeas_ω
    have habs_int : Integrable (fun x ↦ |F x ω|) (μ.restrict D) :=
      ((integrable_const (1 : ℝ)).add hpow_ω).mono'
        (continuous_abs.comp_aestronglyMeasurable hmeas_ω) <| ae_of_all _ fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
        by_cases hx : |F x ω| ≤ 1
        · linarith [pow_nonneg (abs_nonneg (F x ω)) ℓ]
        · push Not at hx
          have h1 : |F x ω| ^ 1 ≤ |F x ω| ^ ℓ := pow_le_pow_right₀ hx.le hℓ
          linarith [pow_one |F x ω|]
    have hjensen := (convexOn_pow (𝕜 := ℝ) ℓ).map_integral_le (μ := ν)
      (continuous_pow ℓ).continuousOn isClosed_Ici
      (ae_of_all _ fun x ↦ abs_nonneg (F x ω))
      (habs_int.smul_measure (ENNReal.inv_ne_top.mpr hD0))
      (hpow_ω.smul_measure (ENNReal.inv_ne_top.mpr hD0))
    simp only [ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hjensen
    have hmul : (μ.real D) ^ ℓ * ((μ.real D)⁻¹ * ∫ x in D, |F x ω| ∂μ) ^ ℓ ≤
        (μ.real D) ^ ℓ * ((μ.real D)⁻¹ * ∫ x in D, |F x ω| ^ ℓ ∂μ) :=
      mul_le_mul_of_nonneg_left hjensen (pow_nonneg hDreal_pos.le ℓ)
    have hlhs : (μ.real D) ^ ℓ * ((μ.real D)⁻¹ * ∫ x in D, |F x ω| ∂μ) ^ ℓ =
        (∫ x in D, |F x ω| ∂μ) ^ ℓ := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hDreal_pos.ne', one_pow, one_mul]
    have hrhs : (μ.real D) ^ ℓ * ((μ.real D)⁻¹ * ∫ x in D, |F x ω| ^ ℓ ∂μ) =
        (μ.real D) ^ (ℓ - 1) * ∫ x in D, |F x ω| ^ ℓ ∂μ := by
      have hsplit : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hsplit, pow_succ]
      field_simp [hDreal_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs ℓ).trans hmul
  have hint_rhs : Integrable (fun ω ↦ (μ.real D) ^ (ℓ - 1) * ∫ x in D, |F x ω| ^ ℓ ∂μ) P :=
    hF_pow'.integral_prod_right.const_mul _
  have hint_lhs : Integrable (fun ω ↦ |∫ x in D, F x ω ∂μ| ^ ℓ) P := by
    refine hint_rhs.mono' ((continuous_abs.pow ℓ).comp_aestronglyMeasurable
      hF_swap.integral_prod_right') ?_
    filter_upwards [hpt] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) ℓ)]
    exact hω
  calc
    ∫ ω, |∫ x in D, F x ω ∂μ| ^ ℓ ∂P ≤
        ∫ ω, (μ.real D) ^ (ℓ - 1) * (∫ x in D, |F x ω| ^ ℓ ∂μ) ∂P :=
      integral_mono_ae hint_lhs hint_rhs hpt
    _ = (μ.real D) ^ (ℓ - 1) * ∫ ω, (∫ x in D, |F x ω| ^ ℓ ∂μ) ∂P := integral_const_mul _ _
    _ = (μ.real D) ^ (ℓ - 1) * ∫ x in D, (∫ ω, |F x ω| ^ ℓ ∂P) ∂μ := by
      rw [← MeasureTheory.integral_integral_swap hF_pow']
    _ ≤ (μ.real D) ^ (ℓ - 1) * ∫ _x in D, M ∂μ := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hDreal_pos.le _)
      refine integral_mono_ae hF_pow'.integral_prod_left (integrable_const M) ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      exact hbound x hx
    _ = M * (μ.real D) ^ ℓ := by
      rw [setIntegral_const, smul_eq_mul]
      have hsplit : ℓ = (ℓ - 1) + 1 := by omega
      conv_rhs => rw [hsplit, pow_succ]
      ring

/-- General `L^ℓ` Gaussian moment inequality for stochastic set integrals: if each marginal
`F x` (`x ∈ D`) has centered Gaussian law `gaussianReal 0 ⟨C, hC⟩`, then
`∫ ω, |∫ x in D, F x ω ∂μ|^ℓ ∂P ≤ ((2 * C)^(ℓ/2) * Γ((ℓ + 1)/2) / √π) * (μ.real D)^ℓ`. -/
theorem integral_abs_setIntegral_pow_le_gaussian {X Ω : Type*} {mX : MeasurableSpace X}
    {mΩ : MeasurableSpace Ω} {μ : Measure X} {P : Measure Ω} [SigmaFinite μ] [SigmaFinite P]
    {D : Set X} (hDm : MeasurableSet D) (hD : μ D ≠ ⊤) {F : X → Ω → ℝ}
    {C : ℝ} (hC : 0 ≤ C) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) ((μ.restrict D).prod P))
    (hlaw : ∀ x ∈ D, HasLaw (F x) (gaussianReal 0 ⟨C, hC⟩) P) :
    ∫ ω, |∫ x in D, F x ω ∂μ| ^ ℓ ∂P ≤
      ((2 * C) ^ ((ℓ : ℝ) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2) / √π) * (μ.real D) ^ ℓ := by
  let M : ℝ := (2 * C) ^ ((ℓ : ℝ) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2) / √π
  have hmom : ∀ x ∈ D, ∫ ω, |F x ω| ^ ℓ ∂P = M := fun x hx ↦ by
    calc
      ∫ ω, |F x ω| ^ ℓ ∂P = ∫ y : ℝ, |y| ^ ℓ ∂(P.map (F x)) := by
        rw [integral_map (hlaw x hx).aemeasurable (by fun_prop)]
      _ = ∫ y : ℝ, |y - 0| ^ ℓ ∂gaussianReal 0 (⟨C, hC⟩ : ℝ≥0) := by
        rw [(hlaw x hx).map_eq]; simp
      _ = M := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 (⟨C, hC⟩ : ℝ≥0) ℓ
  have hfinD : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hD.lt_top⟩
  have hF_pow : IntegrableOn (fun p : X × Ω ↦ |F p.1 p.2| ^ ℓ) (D ×ˢ univ) (μ.prod P) := by
    have hprod : (μ.prod P).restrict (D ×ˢ univ) = (μ.restrict D).prod P := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [IntegrableOn, hprod, MeasureTheory.integrable_prod_iff
      (f := fun p : X × Ω ↦ |F p.1 p.2| ^ ℓ)
      ((continuous_abs.pow ℓ).comp_aestronglyMeasurable hF_meas)]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hDm] with x hx
      have hmem := (hlaw x hx).memLp (memLp_id_gaussianReal' (ℓ : ℝ≥0∞) (ENNReal.natCast_ne_top ℓ))
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by omega)
    · refine (integrable_const M).congr ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      have hnn : ∀ y : ℝ, 0 ≤ |y| ^ ℓ := fun y ↦ pow_nonneg (abs_nonneg y) ℓ
      simp only [Real.norm_eq_abs, abs_of_nonneg (hnn _), hmom x hx]
  exact integral_abs_setIntegral_pow_le_general hDm hD hℓ hF_meas hF_pow
    fun x hx ↦ (hmom x hx).le

/-- General `L^ℓ` Gaussian moment inequality for the path integral of a centered Gaussian random
field with constant diagonal variance `corr z z = C` (`0 ≤ C`): for `0 ≤ Z` and `1 ≤ ℓ`,
`E[|∫_0^Z G(z) dz|^ℓ] ≤ ((2 * C)^(ℓ/2) * Γ((ℓ + 1)/2) / √π) * Z^ℓ`. -/
theorem integral_abs_fieldIntegral_pow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2))
    {C : ℝ} (hC : 0 ≤ C) (hdiag : ∀ z : ℝ, corr z z = C)
    {Z : ℝ} (hZ : 0 ≤ Z) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ ω, |fieldIntegral G Z ω| ^ ℓ ∂P ≤
      ((2 * C) ^ ((ℓ : ℝ) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2) / √π) * Z ^ ℓ := by
  have := hG.isProbabilityMeasure
  let v : ℝ≥0 := doubleCorrNNReal hG hcorr Z
  have hlaw : P.map (fieldIntegral G Z) = gaussianReal 0 v := law_fieldIntegral_nnreal hG hcorr Z
  have habs_mom : ∫ ω, |fieldIntegral G Z ω| ^ ℓ ∂P =
      (2 * doubleCorrelationIntegral corr Z) ^ ((ℓ : ℝ) / 2) *
        Real.Gamma (((ℓ : ℝ) + 1) / 2) / √π := by
    calc
      ∫ ω, |fieldIntegral G Z ω| ^ ℓ ∂P = ∫ x : ℝ, |x| ^ ℓ ∂(P.map (fieldIntegral G Z)) := by
        rw [integral_map (aemeasurable_fieldIntegral hG Z) (by fun_prop)]
      _ = ∫ x : ℝ, |x - 0| ^ ℓ ∂gaussianReal 0 v := by rw [hlaw]; simp
      _ = (2 * (v : ℝ)) ^ ((ℓ : ℝ) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2) / √π :=
        TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 v ℓ
  have hcov_bound : ∀ z₁ z₂ : ℝ, corr z₁ z₂ ≤ C := fun z₁ z₂ ↦ by
    have hsq : 0 ≤ ∫ ω, (G z₁ ω - G z₂ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun ω ↦ G z₁ ω ^ 2) P := by simpa [sq] using hG.integrable_mul z₁ z₁
    have h2 : Integrable (fun ω ↦ 2 * (G z₁ ω * G z₂ ω)) P := (hG.integrable_mul z₁ z₂).const_mul 2
    have h3 : Integrable (fun ω ↦ G z₂ ω ^ 2) P := by simpa [sq] using hG.integrable_mul z₂ z₂
    have hexp : ∫ ω, (G z₁ ω - G z₂ ω) ^ 2 ∂P =
        (∫ ω, G z₁ ω ^ 2 ∂P) - 2 * (∫ ω, G z₁ ω * G z₂ ω ∂P) + ∫ ω, G z₂ ω ^ 2 ∂P := by
      have hsub := integral_sub h1 h2
      have hadd := integral_add (h1.sub h2) h3
      simp only [Pi.sub_apply] at hsub hadd
      rw [show ∫ ω, (G z₁ ω - G z₂ ω) ^ 2 ∂P =
          ∫ ω, (G z₁ ω ^ 2 - 2 * (G z₁ ω * G z₂ ω)) + G z₂ ω ^ 2 ∂P by congr 1 with ω; ring,
        hadd, hsub, integral_const_mul]
    have hd1 : ∫ ω, G z₁ ω ^ 2 ∂P = C := by simpa [sq, hdiag z₁] using hG.cov_eq z₁ z₁
    have hd2 : ∫ ω, G z₂ ω ^ 2 ∂P = C := by simpa [sq, hdiag z₂] using hG.cov_eq z₂ z₂
    rw [hexp, hd1, hd2, hG.cov_eq z₁ z₂] at hsq
    linarith
  have hdbl_le : doubleCorrelationIntegral corr Z ≤ C * Z ^ 2 := by
    have hinner : ∀ z₁ : ℝ, (∫ z₂ in (0 : ℝ)..Z, corr z₁ z₂) ≤ C * Z := fun z₁ ↦
      (intervalIntegral.integral_mono_on hZ
        ((continuous_slice_corr hcorr z₁).intervalIntegrable 0 Z)
        (continuous_const.intervalIntegrable 0 Z) fun z₂ _ ↦ hcov_bound z₁ z₂).trans_eq
        (by simp [mul_comm])
    exact (intervalIntegral.integral_mono_on hZ
      ((continuous_parametric_intervalIntegral_corr hcorr 0 Z).intervalIntegrable 0 Z)
      (continuous_const.intervalIntegrable 0 Z) fun z₁ _ ↦ hinner z₁).trans_eq
      (by simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring)
  rw [habs_mom]
  have hgam_pos : 0 < Real.Gamma (((ℓ : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hrpow :
      (2 * doubleCorrelationIntegral corr Z) ^ ((ℓ : ℝ) / 2) ≤ (2 * C) ^ ((ℓ : ℝ) / 2) * Z ^ ℓ := by
    have h1 : (2 * doubleCorrelationIntegral corr Z) ^ ((ℓ : ℝ) / 2) ≤
        (2 * (C * Z ^ 2)) ^ ((ℓ : ℝ) / 2) :=
      Real.rpow_le_rpow (mul_nonneg two_pos.le (doubleCorrelationIntegral_nonneg hG hcorr Z))
        (mul_le_mul_of_nonneg_left hdbl_le two_pos.le) (by positivity)
    have h2 : (2 * (C * Z ^ 2)) ^ ((ℓ : ℝ) / 2) = (2 * C) ^ ((ℓ : ℝ) / 2) * Z ^ ℓ := by
      rw [show 2 * (C * Z ^ 2) = (2 * C) * Z ^ 2 by ring,
        Real.mul_rpow (by positivity) (sq_nonneg Z),
        ← Real.rpow_natCast Z 2, ← Real.rpow_mul hZ, ← Real.rpow_natCast Z ℓ]
      congr 2; push_cast; ring
    exact h1.trans_eq h2
  calc
    (2 * doubleCorrelationIntegral corr Z) ^ ((ℓ : ℝ) / 2) *
        Real.Gamma (((ℓ : ℝ) + 1) / 2) / √π ≤
      ((2 * C) ^ ((ℓ : ℝ) / 2) * Z ^ ℓ) * Real.Gamma (((ℓ : ℝ) + 1) / 2) / √π := by gcongr
    _ = ((2 * C) ^ ((ℓ : ℝ) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2) / √π) * Z ^ ℓ := by ring

end Papers.arxiv_2301_12752
