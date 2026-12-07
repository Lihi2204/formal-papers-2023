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

public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Papers.arxiv_2311_01053.Model

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.ConvergenceModes
import PaperLib.Probability.SkorokhodSpace.Compactness
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Cointegration, Bivariate Brownian Limit Carrier, and Lagged Walk-Innovation Limits

This module formalizes under standard Lean axioms the cointegration verification for the
random-walk-with-drift emissions system (Section 1), the bivariate Brownian limit carrier
`IsBivariateBrownianD01` on $\mathcal{D}[0, 1]^2$ and asymptotic variance `regressionAsymptoticVar`
(Proposition S1), the almost-sure cubic normalization limit for the emissions sum of squares, and
the convergence in probability $T^{-3/2} \sum_{s=0}^{T-1} x_s u_{s+1} \stackrel{p}{\to} 0$ needed
in Proposition S1 via Skorokhod small-oscillation blocking.

## Main declarations

- **Section 1 cointegration verification**: `isCointegratedWith_driftEmissionLevel`.
- **Bivariate Brownian limit and asymptotic variance**: `IsBivariateBrownianD01`,
  `isBivariateBrownianD01_def`, `regressionAsymptoticVar`, `regressionAsymptoticVar_def`, and
  `regressionAsymptoticVar_pos`.
- **Denominator SLLN and lagged-walk cross-product limit**:
  `ae_tendsto_denominator_driftEmissionLevel` and `tendsto_measureReal_lagged_walk_mul`.

## Source correspondence

All references point to `AF_analysis_NCC_v50_joint_R2_arxiv.tex`
(`arXiv:2311.01053v4`, strictly before `\end{document}`):
- Main text  (lines 252–255) and Section S1 (lines 638–643):
  `isCointegratedWith_driftEmissionLevel`.
- Section S1, Proposition S1  (lines 650–660): `IsBivariateBrownianD01`,
  `regressionAsymptoticVar`, `regressionAsymptoticVar_pos`,
  `ae_tendsto_denominator_driftEmissionLevel`, and `tendsto_measureReal_lagged_walk_mul`.
-/

public section

namespace Papers.arxiv_2311_01053

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology unitInterval

/-! ### Section 1: Cointegration Verification for the Drift-Emission System -/

section CointegrationVerification

private lemma eq_zero_of_isStationaryProcess_sub_eq_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} {c : ℝ} {d : Ω → ℝ}
    (hW : IsStationaryProcess W P) (hW0 : Integrable (W 0) P)
    (hd_int : Integrable d P) (hd_mean : ∫ ω, d ω ∂P = 0)
    (hsub : ∀ ω, W 1 ω - W 0 ω = c + d ω) : c = 0 := by
  have hW1 : Integrable (W 1) P := (hW.integrable_iff 1).mpr hW0
  have hdiff0 : ∫ ω, (W 1 ω - W 0 ω) ∂P = 0 := by
    rw [integral_sub hW1 hW0, hW.integral_eq 1, sub_self]
  have hdiffc : ∫ ω, (W 1 ω - W 0 ω) ∂P = c := by
    simp_rw [hsub]
    rw [integral_add (integrable_const c) hd_int, integral_const, probReal_univ, one_smul,
      hd_mean, add_zero]
  exact hdiffc.symm.trans hdiff0

/-- Cointegration of $y_t = \alpha z_t + u_t$ and $z_t = z_0 + b t + x_t$ (`driftEmissionLevel`)
whenever $\alpha \neq 0$, $b \neq 0$, $(u_t)_{t \ge 1}$ and $(\xi_t)_{t \ge 1}$ are strictly
stationary and integrable, and $\mathbb{E}[\xi_1] = 0$ (Section 1, lines 252–255, and Section S1,
lines 638–643). -/
theorem isCointegratedWith_driftEmissionLevel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u ξ : ℕ → Ω → ℝ} {α z₀ b : ℝ}
    (hα : α ≠ 0) (hb : b ≠ 0)
    (hu_stat : IsStationaryProcess (fun k ω ↦ u (k + 1) ω) P)
    (hξ_stat : IsStationaryProcess (fun k ω ↦ ξ (k + 1) ω) P)
    (hu_int : Integrable (u 1) P) (hξ_int : Integrable (ξ 1) P)
    (hξ_mean : ∫ ω, ξ 1 ω ∂P = 0) :
    IsCointegratedWith (fun t ω ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
      (driftEmissionLevel z₀ b ξ) α P := by
  have hξ2_int : Integrable (ξ 2) P := (hξ_stat.integrable_iff 1).mpr hξ_int
  have hξ2_mean : ∫ ω, ξ 2 ω ∂P = 0 := (hξ_stat.integral_eq 1).trans hξ_mean
  have hu2_int : Integrable (u 2) P := (hu_stat.integrable_iff 1).mpr hu_int
  have hz1_eq : ∀ ω, driftEmissionLevel z₀ b ξ 1 ω = (z₀ + b) + ξ 1 ω := fun ω ↦ by
    simp only [driftEmissionLevel_def, randomWalkLevel_succ, randomWalkLevel_zero, Nat.cast_one]
    ring
  have hz1_int : Integrable (driftEmissionLevel z₀ b ξ 1) P :=
    ((integrable_const (z₀ + b)).add hξ_int).congr (Eventually.of_forall fun ω ↦ (hz1_eq ω).symm)
  rw [isCointegratedWith_def]
  refine ⟨fun hy_stat ↦ mul_ne_zero hα hb ?_, fun hz_stat ↦ hb ?_, ?_⟩
  · have hd_int : Integrable (fun ω ↦ α * ξ 2 ω + (u 2 ω - u 1 ω)) P :=
      (hξ2_int.const_mul α).add (hu2_int.sub hu_int)
    refine eq_zero_of_isStationaryProcess_sub_eq_add hy_stat
      ((hz1_int.const_mul α).add hu_int) hd_int ?_ fun ω ↦ ?_
    · have hadd : ∫ ω, (α * ξ 2 ω + (u 2 ω - u 1 ω)) ∂P =
          (∫ ω, α * ξ 2 ω ∂P) + ∫ ω, (u 2 ω - u 1 ω) ∂P :=
        integral_add (hξ2_int.const_mul α) (hu2_int.sub hu_int)
      have hu_eq : ∫ ω, u 2 ω ∂P = ∫ ω, u 1 ω ∂P := hu_stat.integral_eq 1
      rw [hadd, integral_const_mul, hξ2_mean, mul_zero, zero_add,
        integral_sub hu2_int hu_int, hu_eq, sub_self]
    · have hdiff := driftEmissionLevel_succ_sub z₀ b ξ 1 ω
      change α * driftEmissionLevel z₀ b ξ 2 ω + u 2 ω -
          (α * driftEmissionLevel z₀ b ξ 1 ω + u 1 ω) =
        α * b + (α * ξ 2 ω + (u 2 ω - u 1 ω))
      change driftEmissionLevel z₀ b ξ 2 ω - driftEmissionLevel z₀ b ξ 1 ω = b + ξ 2 ω at hdiff
      rw [show α * driftEmissionLevel z₀ b ξ 2 ω + u 2 ω -
          (α * driftEmissionLevel z₀ b ξ 1 ω + u 1 ω) =
          α * (driftEmissionLevel z₀ b ξ 2 ω - driftEmissionLevel z₀ b ξ 1 ω) +
            (u 2 ω - u 1 ω) by ring, hdiff]
      ring
  · exact eq_zero_of_isStationaryProcess_sub_eq_add hz_stat hz1_int hξ2_int hξ2_mean
      fun ω ↦ driftEmissionLevel_succ_sub z₀ b ξ 1 ω
  · have hres : (fun k ω ↦ regressionResidual
        (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
        (fun t ↦ driftEmissionLevel z₀ b ξ t ω) α (k + 1)) = fun k ω ↦ u (k + 1) ω := by
      ext k ω; simp only [regressionResidual_def]; ring
    rwa [hres]

end CointegrationVerification

/-! ### Bivariate Brownian Motion on $\mathcal{D}[0, 1]^2$ and Asymptotic Variance -/

section BivariateBrownianAndVariance

/-- A random element $B : \Omega' \to \mathcal{D}[0, 1] \times \mathcal{D}[0, 1]$ is a centered
bivariate Brownian motion under `P'` if it is `P'`-almost everywhere measurable, its coordinate
evaluations form a centered joint Gaussian process with Brownian covariance
$\min(r, s) \mathrm{Cov}(B(1))$, and its sample paths are `P'`-almost surely continuous
(Proposition S1, , lines 650–656). -/
def IsBivariateBrownianD01 {Ω' : Type*} [MeasurableSpace Ω']
    (B : Ω' → SkorokhodD01 × SkorokhodD01) (P' : Measure Ω') : Prop :=
  AEMeasurable B P' ∧
    IsGaussianProcess (fun (r : I) ω' ↦ ![(B ω').1 r, (B ω').2 r]) P' ∧
    (∀ r : I, vecMean P' (fun ω' ↦ ![(B ω').1 r, (B ω').2 r]) = 0) ∧
    (∀ (r s : I) (i j : Fin 2),
      cov[fun ω' ↦ (![(B ω').1 r, (B ω').2 r] : Fin 2 → ℝ) i,
        fun ω' ↦ (![(B ω').1 s, (B ω').2 s] : Fin 2 → ℝ) j; P'] =
        min (r : ℝ) (s : ℝ) * vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1]) i j) ∧
    (∀ᵐ ω' ∂P', Continuous (B ω').1 ∧ Continuous (B ω').2)

/-- Definitional expansion of `IsBivariateBrownianD01`. -/
theorem isBivariateBrownianD01_def {Ω' : Type*} [MeasurableSpace Ω']
    (B : Ω' → SkorokhodD01 × SkorokhodD01) (P' : Measure Ω') :
    IsBivariateBrownianD01 B P' ↔
      AEMeasurable B P' ∧
        IsGaussianProcess (fun (r : I) ω' ↦ ![(B ω').1 r, (B ω').2 r]) P' ∧
        (∀ r : I, vecMean P' (fun ω' ↦ ![(B ω').1 r, (B ω').2 r]) = 0) ∧
        (∀ (r s : I) (i j : Fin 2),
          cov[fun ω' ↦ (![(B ω').1 r, (B ω').2 r] : Fin 2 → ℝ) i,
            fun ω' ↦ (![(B ω').1 s, (B ω').2 s] : Fin 2 → ℝ) j; P'] =
            min (r : ℝ) (s : ℝ) * vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1]) i j) ∧
        (∀ᵐ ω' ∂P', Continuous (B ω').1 ∧ Continuous (B ω').2) := by
  rfl

/-- Asymptotic variance $\sigma_2^2 = 3 V_{00} / b^2$ of $T^{3/2}(\hat{\alpha}_2 - \alpha)$
in Proposition S1 (, lines 650–656). -/
noncomputable def regressionAsymptoticVar (b : ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  3 * V 0 0 / b ^ 2

/-- Definitional expansion of `regressionAsymptoticVar`. -/
theorem regressionAsymptoticVar_def (b : ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ) :
    regressionAsymptoticVar b V = 3 * V 0 0 / b ^ 2 := by rfl

/-- Strict positivity $\sigma_2^2 > 0$ of `regressionAsymptoticVar b V` when $b \neq 0$ and $V$
is positive definite (, line 655). -/
theorem regressionAsymptoticVar_pos {b : ℝ} {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hb : b ≠ 0) (hV : V.PosDef) : 0 < regressionAsymptoticVar b V := by
  rw [regressionAsymptoticVar_def]
  exact div_pos (mul_pos zero_lt_three hV.diag_pos) (sq_pos_of_ne_zero hb)

end BivariateBrownianAndVariance

/-! ### Denominator Strong Law and Lagged Random-Walk Cross-Product Convergence -/

section DenominatorAndLaggedWalk

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) :
    ∀ T : ℕ, ∑ t ∈ Finset.Icc 1 T, f t = ∑ k ∈ Finset.range T, f (k + 1)
  | 0 => by simp
  | T + 1 => by
      have hset : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), sum_Icc_one_eq_sum_range f T, Finset.sum_range_succ,
        add_comm]

private lemma six_mul_sum_Icc_sq :
    ∀ T : ℕ, 6 * (∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2) =
      (T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1)
  | 0 => by simp
  | T + 1 => by
      rw [sum_Icc_one_eq_sum_range (fun t ↦ (t : ℝ) ^ 2) (T + 1), Finset.sum_range_succ,
        ← sum_Icc_one_eq_sum_range (fun t ↦ (t : ℝ) ^ 2) T, mul_add, six_mul_sum_Icc_sq T]
      push_cast; ring

private lemma tendsto_inv_natCast_atTop : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_inv_cube_mul_sum_sq :
    Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have h0 := tendsto_inv_natCast_atTop
  have hlim : Tendsto
      (fun T : ℕ ↦ (1 / 3 : ℝ) + (1 / 2 : ℝ) * (T : ℝ)⁻¹ + (1 / 6 : ℝ) * ((T : ℝ)⁻¹) ^ 2)
      atTop (𝓝 ((1 / 3 : ℝ) + (1 / 2 : ℝ) * 0 + (1 / 6 : ℝ) * 0 ^ 2)) :=
    ((tendsto_const_nhds.add (h0.const_mul (1 / 2))).add ((h0.pow 2).const_mul (1 / 6)))
  have hlim' : Tendsto
      (fun T : ℕ ↦ (1 / 3 : ℝ) + (1 / 2 : ℝ) * (T : ℝ)⁻¹ + (1 / 6 : ℝ) * ((T : ℝ)⁻¹) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    convert hlim using 2; ring
  refine hlim'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 =
      (T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6 := by linarith [six_mul_sum_Icc_sq T]
  rw [hsum]; field_simp; ring

private lemma sum_Icc_sq_le_cube (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 ≤ (T : ℝ) ^ 3 := by
  calc
    ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2
        ≤ ∑ _t ∈ Finset.Icc 1 T, (T : ℝ) ^ 2 := Finset.sum_le_sum fun t ht ↦ by
          have hle : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2
          nlinarith [Nat.cast_nonneg (α := ℝ) t]
    _ = (T : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

private lemma tendsto_inv_cube_sum_mul_sq_of_tendsto_zero {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, q t * (t : ℝ) ^ 2)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  let C : ℝ := ∑ t ∈ Finset.Icc 1 N, |q t| * (t : ℝ) ^ 2
  have hC_lim : Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ 3)⁻¹ * C) atTop (𝓝 0) := by
    simpa [inv_pow] using (tendsto_inv_natCast_atTop.pow 3).mul_const C
  filter_upwards [eventually_ge_atTop (max 1 N),
    hC_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with T hTN hTC
  have hT1 : 1 ≤ T := le_trans (le_max_left 1 N) hTN
  have hT_pos : (0 : ℝ) < (T : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hT1) 3
  have hsplit : |∑ t ∈ Finset.Icc 1 T, q t * (t : ℝ) ^ 2| ≤ C + (ε / 2) * (T : ℝ) ^ 3 := by
    calc
      |∑ t ∈ Finset.Icc 1 T, q t * (t : ℝ) ^ 2|
          ≤ ∑ t ∈ Finset.Icc 1 T, |q t| * (t : ℝ) ^ 2 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (sq_nonneg (t : ℝ))]
      _ ≤ C + ∑ t ∈ Finset.Icc 1 T, (ε / 2) * (t : ℝ) ^ 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) (· ≤ N)]
            refine add_le_add ?_ ?_
            · refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
                (fun _ _ _ ↦ by positivity)
              simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
              exact ⟨ht.1.1, ht.2⟩
            · refine (Finset.sum_le_sum fun t ht ↦ ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ (Finset.mem_filter.mp ht).1)
                  (fun _ _ _ ↦ by positivity))
              have htN : N ≤ t := by have := (Finset.mem_filter.mp ht).2; omega
              have hqt : |q t| ≤ ε / 2 := by simpa [Real.dist_eq] using (hN t htN).le
              exact mul_le_mul_of_nonneg_right hqt (sq_nonneg _)
      _ ≤ C + (ε / 2) * (T : ℝ) ^ 3 := by
            rw [← Finset.mul_sum]; gcongr; exact sum_Icc_sq_le_cube T
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  have hTC' : ((T : ℝ) ^ 3)⁻¹ * C < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hTC)
  calc
    ((T : ℝ) ^ 3)⁻¹ * |∑ t ∈ Finset.Icc 1 T, q t * (t : ℝ) ^ 2|
        ≤ ((T : ℝ) ^ 3)⁻¹ * (C + (ε / 2) * (T : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hsplit (inv_nonneg.mpr hT_pos.le)
    _ = ((T : ℝ) ^ 3)⁻¹ * C + ε / 2 := by field_simp [hT_pos.ne']
    _ < ε := by linarith

private lemma tendsto_inv_cube_sum_sq_of_drift {z : ℕ → ℝ} {b : ℝ}
    (hz : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * (z t - b * (t : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (z t) ^ 2)
      atTop (𝓝 (b ^ 2 / 3)) := by
  let e : ℕ → ℝ := fun t ↦ (t : ℝ)⁻¹ * (z t - b * (t : ℝ))
  let q : ℕ → ℝ := fun t ↦ 2 * b * e t + (e t) ^ 2
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa [q] using (hz.const_mul (2 * b)).add (hz.pow 2)
  have hmain : Tendsto
      (fun T : ℕ ↦ b ^ 2 * (((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2) +
        ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, q t * (t : ℝ) ^ 2)
      atTop (𝓝 (b ^ 2 / 3)) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_cube_mul_sum_sq.const_mul (b ^ 2)).add
        (tendsto_inv_cube_sum_mul_sq_of_tendsto_zero hq)
  refine hmain.congr fun T ↦ ?_
  rw [← mul_assoc, mul_comm (b ^ 2), mul_assoc, ← mul_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ht).1; omega)
  have hzt : z t = (b + e t) * (t : ℝ) := by dsimp only [e]; field_simp [ht0]; ring
  rw [hzt]; dsimp only [q]; ring

/-- Almost-sure cubic convergence $T^{-3} \sum_{t=1}^T z_t^2 \stackrel{\mathrm{a.s.}}{\to} b^2 / 3$
for `driftEmissionLevel z₀ b ξ` when $(u_{k+1}, \xi_{k+1})$ is stationary ergodic with
$\xi_1 \in L^1(P)$ and $\mathbb{E}[\xi_1] = 0$. -/
theorem ae_tendsto_denominator_driftEmissionLevel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u ξ : ℕ → Ω → ℝ} {z₀ b : ℝ}
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (hξ_int : Integrable (ξ 1) P)
    (hν_mean : vecMean P (fun ω ↦ ![u 1 ω, ξ 1 ω]) = 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun T : ℕ ↦ ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (driftEmissionLevel z₀ b ξ t ω) ^ 2)
      atTop (𝓝 (b ^ 2 / 3)) := by
  have hξ_mean : ∫ ω, ξ 1 ω ∂P = 0 := by
    simpa [vecMean_apply] using congr_fun hν_mean 1
  have hcesaro := hν_erg.ae_tendsto_cesaro_integral (f := fun p : Fin 2 → ℝ ↦ p 1)
    (measurable_pi_apply 1) (by simpa using hξ_int)
  filter_upwards [hcesaro] with ω hω
  refine tendsto_inv_cube_sum_sq_of_drift ?_
  have hwalk : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * randomWalkLevel ξ t ω) atTop (𝓝 0) := by
    simpa only [randomWalkLevel_def, sum_Icc_one_eq_sum_range, Matrix.cons_val_one,
      Matrix.cons_val_zero, zero_add, hξ_mean] using hω
  have hz0 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * z₀) atTop (𝓝 0) := by
    simpa using tendsto_inv_natCast_atTop.mul_const z₀
  have hsum0 := hz0.add hwalk
  rw [add_zero] at hsum0
  refine hsum0.congr fun t ↦ ?_
  simp only [driftEmissionLevel_def]; ring

private lemma inv_rpow_three_halves_eq {T : ℕ} (hT : 1 ≤ T) :
    ((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ = (T : ℝ)⁻¹ * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsplit : (T : ℝ) ^ ((3 : ℝ) / 2) = (T : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hT_pos, Real.rpow_one]
  rw [hsplit, mul_inv, Real.rpow_neg hT_pos.le]

private lemma tendsto_rpow_neg_half_atTop :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_measureReal_abs_sub_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℝ}
    (hX : ∀ n, AEMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0) := by
  have him : TendstoInMeasure P X atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX n).aestronglyMeasurable) hae
  intro ε hε
  simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_measureReal_norm.mp him ε hε

private lemma tendsto_measureReal_mul_zero_of_tendstoInDistribution {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {a : ℕ → ℝ}
    (hW : TendstoInDistribution W atTop Z (fun _ ↦ P) P')
    (ha : Tendsto a atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |a n * W n ω|}) atTop (𝓝 0) := by
  have hprod : TendstoInDistribution (fun n ω ↦ a n * W n ω) atTop (fun _ : Ω' ↦ (0 : ℝ))
      (fun _ ↦ P) P' := by
    simpa only [zero_mul] using
      hW.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (0 : ℝ))
        (W := fun n _ ↦ a n) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
        (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const)
        (fun ε hε ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ha.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
          have h_emp : {ω : Ω | ε ≤ dist (a n) 0} = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hn
          rw [h_emp, measureReal_empty])
  have him : TendstoInMeasure P (fun n ω ↦ a n * W n ω) atTop (fun _ ↦ 0) := by
    have hself : TendstoInDistribution (fun n ω ↦ a n * W n ω) atTop (fun _ : Ω ↦ (0 : ℝ))
        (fun _ ↦ P) P := by
      refine ⟨hprod.forall_aemeasurable, aemeasurable_const, ?_⟩
      have hpm : (⟨P'.map (fun _ : Ω' ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨P.map (fun _ : Ω ↦ (0 : ℝ)), inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (by
          change P'.map (fun _ : Ω' ↦ (0 : ℝ)) = P.map (fun _ : Ω ↦ (0 : ℝ))
          rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ])
      exact hpm ▸ hprod.tendsto
    exact (tendstoInMeasure_iff_tendstoInDistribution_of_ae_const hself.forall_aemeasurable
      ⟨0, Eventually.of_forall fun _ ↦ rfl⟩).mpr hself
  intro ε hε
  simpa only [Real.norm_eq_abs, sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp him ε hε

private noncomputable def smallOscOpenSet (M : ℕ) (η : ℝ) : Set SkorokhodD01 :=
  ⋃ (g : {h : SkorokhodD01 // Continuous h ∧
      ∀ r s : I, |(r : ℝ) - (s : ℝ)| ≤ 3 / (M : ℝ) → |h r - h s| < η / 3}),
    Metric.ball g.1 (min (η / 3) (1 / (M : ℝ)))

private lemma isOpen_smallOscOpenSet (M : ℕ) (η : ℝ) : IsOpen (smallOscOpenSet M η) :=
  isOpen_iUnion fun _ ↦ Metric.isOpen_ball

private lemma abs_sub_lt_of_mem_smallOscOpenSet {M : ℕ} {η : ℝ} {f : SkorokhodD01}
    (hf : f ∈ smallOscOpenSet M η) {r s : I} (hrs : |(r : ℝ) - (s : ℝ)| ≤ 1 / (M : ℝ)) :
    |f r - f s| < η := by
  obtain ⟨g, hfg⟩ := mem_iUnion.mp hf
  have hdist : skorokhodJ1Dist g.1 f < min (η / 3) (1 / (M : ℝ)) := by
    simpa [Metric.mem_ball, SkorokhodD01.dist_eq, skorokhodJ1Dist_comm] using hfg
  obtain ⟨lam, hlam⟩ := exists_timeChange01_skorokhodJ1Cost_lt hdist
  have htr : |(lam r : ℝ) - (r : ℝ)| < 1 / (M : ℝ) :=
    (abs_timeChange_sub_le_skorokhodJ1Cost g.1 f lam r).trans_lt (hlam.trans_le (min_le_right _ _))
  have hts : |(lam s : ℝ) - (s : ℝ)| < 1 / (M : ℝ) :=
    (abs_timeChange_sub_le_skorokhodJ1Cost g.1 f lam s).trans_lt (hlam.trans_le (min_le_right _ _))
  have hlam_rs : |(lam r : ℝ) - (lam s : ℝ)| ≤ 3 / (M : ℝ) := by
    have htri1 := abs_sub_le (lam r : ℝ) (r : ℝ) (lam s : ℝ)
    have htri2 := abs_sub_le (r : ℝ) (s : ℝ) (lam s : ℝ)
    rw [abs_sub_comm (s : ℝ) (lam s : ℝ)] at htri2
    have h3 : (1 : ℝ) / (M : ℝ) + 1 / (M : ℝ) + 1 / (M : ℝ) = 3 / (M : ℝ) := by ring
    linarith
  have hg_rs : |g.1 (lam r) - g.1 (lam s)| < η / 3 := g.2.2 (lam r) (lam s) hlam_rs
  have hvr : |g.1 (lam r) - f r| < η / 3 :=
    (abs_apply_sub_le_skorokhodJ1Cost g.1 f lam r).trans_lt (hlam.trans_le (min_le_left _ _))
  have hvs : |g.1 (lam s) - f s| < η / 3 :=
    (abs_apply_sub_le_skorokhodJ1Cost g.1 f lam s).trans_lt (hlam.trans_le (min_le_left _ _))
  linarith [abs_sub_le (f r) (g.1 (lam r)) (f s), abs_sub_le (g.1 (lam r)) (g.1 (lam s)) (f s),
    abs_sub_comm (g.1 (lam r)) (f r)]

private lemma exists_nat_eventually_measureReal_notMem_smallOscOpenSet_lt
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : ℕ → Ω → SkorokhodD01} {W : Ω' → SkorokhodD01}
    (hV : TendstoInDistribution V atTop W (fun _ ↦ P) P')
    (hW_cont : ∀ᵐ ω' ∂P', Continuous (W ω'))
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ᶠ T in atTop, P.real {ω | V T ω ∉ smallOscOpenSet M η} < δ := by
  let ind : ℕ → Ω' → ℝ := fun M ω' ↦
    (smallOscOpenSet M η)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (W ω')
  have hind_meas : ∀ M, AEStronglyMeasurable (ind M) P' := fun M ↦
    ((measurable_const.indicator
      (isOpen_smallOscOpenSet M η).isClosed_compl.measurableSet).comp_aemeasurable
      hV.aemeasurable_limit).aestronglyMeasurable
  have hind_ae : ∀ᵐ ω' ∂P', Tendsto (fun M ↦ ind M ω') atTop (𝓝 0) := by
    filter_upwards [hW_cont] with ω' hcont
    obtain ⟨r, hr, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hcont) (η / 3) (by positivity)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (3 / r)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 M₀)] with M hM
    have hM1 : 1 ≤ M := le_trans (le_max_left 1 M₀) hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have h3M : 3 / (M : ℝ) < r := by
      rw [div_lt_iff₀ hM_pos]
      have hlt : 3 / r < (M : ℝ) := hM₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_right 1 M₀) hM))
      rw [mul_comm]
      exact (div_lt_iff₀ hr).mp hlt
    have hmem : W ω' ∈ smallOscOpenSet M η := by
      refine mem_iUnion.mpr ⟨⟨W ω', hcont, fun a b hab ↦ ?_⟩, ?_⟩
      · simpa [Real.dist_eq] using huc (hab.trans_lt h3M)
      · exact Metric.mem_ball_self (lt_min (by positivity) (by positivity))
    simp [ind, hmem]
  have hind_int : Tendsto (fun M ↦ ∫ ω', ind M ω' ∂P') atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hind_meas
      (integrable_const 1)
      (fun M ↦ Eventually.of_forall fun ω' ↦ by
        dsimp only [ind]
        by_cases h : W ω' ∈ (smallOscOpenSet M η)ᶜ <;> simp [h])
      hind_ae
  obtain ⟨M, hM⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and
    (hind_int.eventually (Metric.ball_mem_nhds 0 (half_pos hδ)))
  obtain ⟨hM_ge, hM_lt⟩ := hM M le_rfl
  have hP'_lt : P' (W ⁻¹' (smallOscOpenSet M η)ᶜ) < ENNReal.ofReal (δ / 2) := by
    have hint_eq : ∫ ω', ind M ω' ∂P' = P'.real (W ⁻¹' (smallOscOpenSet M η)ᶜ) := by
      change ∫ ω', ((smallOscOpenSet M η)ᶜ.indicator (fun _ : SkorokhodD01 ↦ (1 : ℝ))) (W ω')
          ∂P' = P'.real (W ⁻¹' (smallOscOpenSet M η)ᶜ)
      rw [← integral_map hV.aemeasurable_limit
        (measurable_const.indicator
          (isOpen_smallOscOpenSet M η).isClosed_compl.measurableSet).aestronglyMeasurable,
        integral_indicator (isOpen_smallOscOpenSet M η).isClosed_compl.measurableSet,
        integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
        mul_one, Measure.real,
        Measure.map_apply_of_aemeasurable hV.aemeasurable_limit
          (isOpen_smallOscOpenSet M η).isClosed_compl.measurableSet]
      rfl
    have hreal_lt : P'.real (W ⁻¹' (smallOscOpenSet M η)ᶜ) < δ / 2 := by
      rw [← hint_eq]
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hM_lt)
    rw [Measure.real] at hreal_lt
    exact (ENNReal.ofReal_toReal (measure_ne_top P' _)) ▸
      ENNReal.ofReal_lt_ofReal_iff (half_pos hδ) |>.mpr hreal_lt
  refine ⟨M, hM_ge, ?_⟩
  have hclosed := (isOpen_smallOscOpenSet M η).isClosed_compl
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hV.tendsto hclosed
  have hport' : limsup (fun T ↦ P (V T ⁻¹' (smallOscOpenSet M η)ᶜ)) atTop ≤
      P' (W ⁻¹' (smallOscOpenSet M η)ᶜ) := by
    simpa only [ProbabilityMeasure.coe_mk,
      Measure.map_apply_of_aemeasurable (hV.forall_aemeasurable _) hclosed.measurableSet,
      Measure.map_apply_of_aemeasurable hV.aemeasurable_limit hclosed.measurableSet] using hport
  filter_upwards [eventually_lt_of_limsup_lt (hport'.trans_lt hP'_lt)] with T hT_lt
  rw [Measure.real]
  have hlt_real : (P (V T ⁻¹' (smallOscOpenSet M η)ᶜ)).toReal < δ / 2 :=
    ((ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr hT_lt).trans_eq
      (ENNReal.toReal_ofReal (half_pos hδ).le)
  exact hlt_real.trans (by linarith)

private def blockLeft (M T j : ℕ) : ℕ := (j * T + M - 1) / M

private lemma blockLeft_mono (M T : ℕ) : Monotone (blockLeft M T) :=
  fun _ _ hij ↦ Nat.div_le_div_right <|
    Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right T hij) M) 1

private lemma blockLeft_zero {M : ℕ} (hM : 1 ≤ M) (T : ℕ) : blockLeft M T 0 = 0 := by
  dsimp only [blockLeft]
  exact Nat.div_eq_of_lt (by omega)

private lemma blockLeft_self {M : ℕ} (hM : 1 ≤ M) (T : ℕ) : blockLeft M T M = T := by
  dsimp only [blockLeft]
  have hrew : M * T + M - 1 = T * M + (M - 1) := by rw [Nat.add_sub_assoc hM, mul_comm M T]
  rw [hrew, mul_comm T M, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

private lemma sum_Ico_chain (f : ℕ → ℝ) (L : ℕ → ℕ) (hmono : Monotone L) :
    ∀ m : ℕ, ∑ s ∈ Finset.Ico (L 0) (L m), f s =
      ∑ j ∈ Finset.range m, ∑ s ∈ Finset.Ico (L j) (L (j + 1)), f s
  | 0 => by simp
  | m + 1 => by
      rw [← Finset.sum_Ico_consecutive f (hmono (Nat.zero_le m)) (hmono (Nat.le_succ m)),
        sum_Ico_chain f L hmono m, Finset.sum_range_succ]

private noncomputable def gridPt (n k : ℕ) : I :=
  ⟨min 1 ((k : ℝ) / (n : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩

private lemma gridPt_coe {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (gridPt n k : ℝ) = (k : ℝ) / (n : ℝ) := by
  dsimp only [gridPt]
  exact min_eq_right ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hk))

private lemma cadlagPartialSum_gridPt {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (ω : Ω) :
    cadlagPartialSum X n ω (gridPt n k) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 k, X i ω := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cadlagPartialSum_apply, gridPt_coe hn hk, mul_div_cancel₀ _ hn0, Nat.floor_natCast]

/-- Convergence in probability $T^{-3/2} \sum_{s=0}^{T-1} x_s u_{s+1} \stackrel{p}{\to} 0$
under weak convergence of `(cadlagPartialSum u n, cadlagPartialSum ξ n)` to an a.s. continuous
limit `B` and stationary-ergodic integrable `u`. -/
theorem tendsto_measureReal_lagged_walk_mul {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {u ξ : ℕ → Ω → ℝ} {B : Ω' → SkorokhodD01 × SkorokhodD01}
    (hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P)
    (hu_int : Integrable (u 1) P)
    (hB_conv : TendstoInDistribution
      (fun n ω ↦ (cadlagPartialSum u n ω, cadlagPartialSum ξ n ω)) atTop B (fun _ ↦ P) P')
    (hB_cont : ∀ᵐ ω' ∂P', Continuous (B ω').1 ∧ Continuous (B ω').2) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ P.real {ω | ε ≤
      |((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
        ∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω|}) atTop (𝓝 0) := by
  classical
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let μu : ℝ := ∫ ω, |u 1 ω| ∂P
  let A : ℝ := 1 + |μu|
  have hA_pos : 0 < A := by positivity
  have hC_ae : ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, |u (s + 1) ω|) atTop (𝓝 μu) := by
    have h := hν_erg.ae_tendsto_cesaro_integral (f := fun p : Fin 2 → ℝ ↦ |p 0|)
      (continuous_abs.measurable.comp (measurable_pi_apply 0)) (by simpa using hu_int.norm)
    simpa [μu] using h
  have hC_prob := tendsto_measureReal_abs_sub_of_ae
    (fun T ↦ (Finset.aemeasurable_fun_sum _ fun s _ ↦
      (hν_erg.aemeasurable s).eval 0 |>.norm).const_mul _) hC_ae (1 / 2) (by norm_num)
  let η : ℝ := ε / (2 * A)
  have hV_conv : TendstoInDistribution (cadlagPartialSum ξ) atTop (fun ω' ↦ (B ω').2)
      (fun _ ↦ P) P' := hB_conv.continuous_comp continuous_snd
  obtain ⟨M, hM1, hM_osc⟩ := exists_nat_eventually_measureReal_notMem_smallOscOpenSet_lt
    hV_conv (hB_cont.mono fun _ h ↦ h.2) (by positivity : 0 < η) (by positivity : 0 < δ / 3)
  have hsup_conv : TendstoInDistribution
      (fun T ω ↦ supAbsFunctional (cadlagPartialSum ξ T ω) *
        supAbsFunctional (cadlagPartialSum u T ω))
      atTop (fun ω' ↦ supAbsFunctional (B ω').2 * supAbsFunctional (B ω').1) (fun _ ↦ P) P' :=
    hB_conv.continuous_comp
      ((continuous_supAbsFunctional.comp continuous_snd).mul
        (continuous_supAbsFunctional.comp continuous_fst))
  have hblk_prob := tendsto_measureReal_mul_zero_of_tendstoInDistribution hsup_conv
    (by simpa using tendsto_rpow_neg_half_atTop.const_mul (2 * (M : ℝ)))
    (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop 1, hM_osc,
    hC_prob.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 3)),
    hblk_prob.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 3))]
    with T hT1 hT_osc hT_C hT_blk
  let E₁ : Set Ω := {ω | cadlagPartialSum ξ T ω ∉ smallOscOpenSet M η}
  let E₂ : Set Ω := {ω | (1 / 2 : ℝ) ≤
    |(T : ℝ)⁻¹ * (∑ s ∈ Finset.range T, |u (s + 1) ω|) - μu|}
  let E₃ : Set Ω := {ω | ε / 2 ≤
    |2 * (M : ℝ) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
      (supAbsFunctional (cadlagPartialSum ξ T ω) *
        supAbsFunctional (cadlagPartialSum u T ω))|}
  have hsub : {ω | ε ≤ |((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
      ∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω|} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    have hV_mem : cadlagPartialSum ξ T ω ∈ smallOscOpenSet M η := Decidable.not_not.mp h1
    have hCu_lt : (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, |u (s + 1) ω| < A := by
      have habs : |(T : ℝ)⁻¹ * (∑ s ∈ Finset.range T, |u (s + 1) ω|) - μu| < 1 / 2 := by
        simpa only [E₂, mem_ofPred_eq, not_le] using h2
      linarith [(abs_lt.mp habs).2, le_abs_self μu]
    have hblk_lt : 2 * (M : ℝ) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
        (supAbsFunctional (cadlagPartialSum ξ T ω) *
          supAbsFunctional (cadlagPartialSum u T ω)) < ε / 2 := by
      have habs : |2 * (M : ℝ) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
          (supAbsFunctional (cadlagPartialSum ξ T ω) *
            supAbsFunctional (cadlagPartialSum u T ω))| < ε / 2 := by
        simpa only [E₃, mem_ofPred_eq, not_le] using h3
      exact (le_abs_self _).trans_lt habs
    let L : ℕ → ℕ := blockLeft M T
    have hrange_eq : Finset.range T = Finset.Ico (L 0) (L M) := by
      dsimp only [L]
      rw [blockLeft_zero hM1 T, blockLeft_self hM1 T, Nat.Ico_zero_eq_range]
    have hdecomp : ∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω =
        (∑ j ∈ Finset.range M, randomWalkLevel ξ (L j) ω *
          ∑ s ∈ Finset.Ico (L j) (L (j + 1)), u (s + 1) ω) +
        (∑ j ∈ Finset.range M, ∑ s ∈ Finset.Ico (L j) (L (j + 1)),
          (randomWalkLevel ξ s ω - randomWalkLevel ξ (L j) ω) * u (s + 1) ω) := by
      rw [hrange_eq, sum_Ico_chain _ L (blockLeft_mono M T) M, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hT_half_pos : (0 : ℝ) < (T : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr hT1) _
    have hLj_le : ∀ j ≤ M, L j ≤ T := fun j hj ↦
      (blockLeft_mono M T hj).trans_eq (blockLeft_self hM1 T)
    have hx_eq : ∀ k ≤ T, (T : ℝ) ^ (-(1 / 2 : ℝ)) * randomWalkLevel ξ k ω =
        cadlagPartialSum ξ T ω (gridPt T k) := fun k hk ↦ by
      rw [cadlagPartialSum_gridPt ξ hT1 hk ω, randomWalkLevel_def]
    have hterm1 : |((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
        ∑ j ∈ Finset.range M, randomWalkLevel ξ (L j) ω *
          ∑ s ∈ Finset.Ico (L j) (L (j + 1)), u (s + 1) ω| ≤
        2 * (M : ℝ) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
          (supAbsFunctional (cadlagPartialSum ξ T ω) *
            supAbsFunctional (cadlagPartialSum u T ω)) := by
      rw [inv_rpow_three_halves_eq hT1]
      have hid : (T : ℝ)⁻¹ * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ j ∈ Finset.range M, randomWalkLevel ξ (L j) ω *
            ∑ s ∈ Finset.Ico (L j) (L (j + 1)), u (s + 1) ω) =
          (T : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.range M,
            cadlagPartialSum ξ T ω (gridPt T (L j)) *
              (cadlagPartialSum u T ω (gridPt T (L (j + 1))) -
                cadlagPartialSum u T ω (gridPt T (L j))) := by
        have hT_id : (T : ℝ)⁻¹ = (T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hT1), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
            Real.rpow_neg_one]
        rw [hT_id, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
        have hj_le : L j ≤ L (j + 1) := blockLeft_mono M T (Nat.le_succ j)
        have hu_block : ∑ s ∈ Finset.Ico (L j) (L (j + 1)), u (s + 1) ω =
            (∑ i ∈ Finset.Icc 1 (L (j + 1)), u i ω) - ∑ i ∈ Finset.Icc 1 (L j), u i ω := by
          rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, ← Nat.Ico_zero_eq_range,
            ← Nat.Ico_zero_eq_range]
          have hu_un : Finset.Ico 0 (L (j + 1)) =
              Finset.Ico 0 (L j) ∪ Finset.Ico (L j) (L (j + 1)) := by
            ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hu_dj : Disjoint (Finset.Ico 0 (L j)) (Finset.Ico (L j) (L (j + 1))) := by
            rw [Finset.disjoint_left]; intro s h1' h2'
            simp only [Finset.mem_Ico] at h1' h2'; omega
          rw [hu_un, Finset.sum_union hu_dj, add_sub_cancel_left]
        rw [hu_block, cadlagPartialSum_gridPt ξ hT1 (hLj_le j (by omega)) ω,
          cadlagPartialSum_gridPt u hT1 (hLj_le (j + 1) hjM) ω,
          cadlagPartialSum_gridPt u hT1 (hLj_le j (by omega)) ω, randomWalkLevel_def]
        ring
      rw [hid, abs_mul, abs_of_pos hT_half_pos]
      have hsum_le : |∑ j ∈ Finset.range M, cadlagPartialSum ξ T ω (gridPt T (L j)) *
          (cadlagPartialSum u T ω (gridPt T (L (j + 1))) -
            cadlagPartialSum u T ω (gridPt T (L j)))| ≤
          (M : ℝ) * (supAbsFunctional (cadlagPartialSum ξ T ω) *
            (2 * supAbsFunctional (cadlagPartialSum u T ω))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        rw [abs_mul]
        refine mul_le_mul (abs_apply_le_supAbsFunctional _ _) ?_ (abs_nonneg _)
          (supAbsFunctional_nonneg _)
        linarith [abs_sub (cadlagPartialSum u T ω (gridPt T (L (j + 1))))
            (cadlagPartialSum u T ω (gridPt T (L j))),
          abs_apply_le_supAbsFunctional (cadlagPartialSum u T ω) (gridPt T (L (j + 1))),
          abs_apply_le_supAbsFunctional (cadlagPartialSum u T ω) (gridPt T (L j))]
      nlinarith
    have hterm2 : |((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
        ∑ j ∈ Finset.range M, ∑ s ∈ Finset.Ico (L j) (L (j + 1)),
          (randomWalkLevel ξ s ω - randomWalkLevel ξ (L j) ω) * u (s + 1) ω| ≤
        η * ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, |u (s + 1) ω|) := by
      rw [inv_rpow_three_halves_eq hT1, mul_assoc, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)), mul_left_comm η]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg T))
      rw [Finset.mul_sum, hrange_eq, sum_Ico_chain (fun s ↦ |u (s + 1) ω|) L (blockLeft_mono M T) M,
        Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
      have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
      have hs_lu : L j ≤ s ∧ s < L (j + 1) := Finset.mem_Ico.mp hs
      have hsT : s ≤ T := le_of_lt (hs_lu.2.trans_le (hLj_le (j + 1) hjM))
      have hLjT : L j ≤ T := hLj_le j (by omega)
      have hgrid_diff : |(gridPt T s : ℝ) - (gridPt T (L j) : ℝ)| ≤ 1 / (M : ℝ) := by
        rw [gridPt_coe hT1 hsT, gridPt_coe hT1 hLjT, ← sub_div,
          abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs_lu.1)) (Nat.cast_nonneg T))]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hT1) (Nat.cast_pos.mpr hM1), one_mul]
        have h1' : j * T ≤ M * L j := by
          dsimp only [L, blockLeft]
          have hdiv := Nat.div_add_mod (j * T + M - 1) M
          have hmod := Nat.mod_lt (j * T + M - 1) (by omega : 0 < M)
          omega
        have h2' : M * s < (j + 1) * T := by
          by_contra hge
          have hge' : (j + 1) * T ≤ M * s := not_lt.mp hge
          have hle_div : L (j + 1) ≤ s := by
            dsimp only [L, blockLeft]
            exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
          omega
        rw [Nat.add_mul, one_mul] at h2'
        have hdiff_nat : (s - L j) * M ≤ T := by
          have hmul : M * s = M * (s - L j) + M * L j := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hs_lu.1]
          rw [mul_comm (s - L j) M]
          omega
        rw [← Nat.cast_sub hs_lu.1]
        exact_mod_cast hdiff_nat
      have hosc_le : |(T : ℝ) ^ (-(1 / 2 : ℝ)) *
          (randomWalkLevel ξ s ω - randomWalkLevel ξ (L j) ω)| ≤ η := by
        rw [mul_sub, hx_eq s hsT, hx_eq (L j) hLjT]
        exact (abs_sub_lt_of_mem_smallOscOpenSet hV_mem hgrid_diff).le
      rw [← mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right hosc_le (abs_nonneg _)
    have htot : |((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
        ∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω| < ε := by
      rw [hdecomp, mul_add]
      have htri := abs_add_le
        (((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ∑ j ∈ Finset.range M, randomWalkLevel ξ (L j) ω *
          ∑ s ∈ Finset.Ico (L j) (L (j + 1)), u (s + 1) ω)
        (((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ∑ j ∈ Finset.range M, ∑ s ∈ Finset.Ico (L j) (L (j + 1)),
          (randomWalkLevel ξ s ω - randomWalkLevel ξ (L j) ω) * u (s + 1) ω)
      have hηA : η * ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, |u (s + 1) ω|) < ε / 2 := by
        have : η * ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, |u (s + 1) ω|) < η * A :=
          mul_lt_mul_of_pos_left hCu_lt (by positivity)
        exact this.trans_eq (by dsimp only [η]; field_simp [hA_pos.ne'])
      linarith
    exact not_le_of_gt htot hω
  have hmeas_union : P.real {ω | ε ≤ |((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
      ∑ s ∈ Finset.range T, randomWalkLevel ξ s ω * u (s + 1) ω|} ≤
      P.real E₁ + P.real E₂ + P.real E₃ :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have hE₂ : P.real E₂ < δ / 3 := by
    have hset : E₂ = {ω | (1 / 2 : ℝ) ≤
        |(T : ℝ)⁻¹ * (∑ i ∈ Finset.range T, ‖![u (i + 1) ω, ξ (i + 1) ω] 0‖) - μu|} := by
      ext ω; simp [E₂]
    rw [hset]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hT_C
    exact hT_C
  have hE₃ : P.real E₃ < δ / 3 := by
    have hset : E₃ = {ω | ε / 2 ≤
        |2 * (M : ℝ) * (T : ℝ) ^ (-2⁻¹ : ℝ) *
          (supAbsFunctional (cadlagPartialSum ξ T ω) *
            supAbsFunctional (cadlagPartialSum u T ω))|} := by
      ext ω; norm_num [E₃]
    rw [hset]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hT_blk
    exact hT_blk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

end DenominatorAndLaggedWalk

end Papers.arxiv_2311_01053

end
