module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03506.CauchyIsoperimetry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Papers.arxiv_2311_03506.GammaBounds

/-!
# Large Deviations and Convexity for Multidimensional Cauchy Measures

This module formalizes Sections 10 and 11 (including Corollary 2.5) of Bobkov and Volzone
(`arXiv:2311.03506`):

* `cauchyPoincareConst_le_batir` and `cauchyProdMeasure_lip_moment_le` (**Corollary 10.1**,
  Eqs. `\eqref{boundbysubunitLipnorm}`–`\eqref{boundbysubunitLipnorm2}`): polynomial moment
  bounds `∬ |f(x) - f(y)|ᵖ d𝔪_{2n,α}(x, y) ≤ 2 (2p / (α - n))^{p/2}` for `1`-Lipschitz
  functions `f : ℝⁿ → ℝ`;
* `cauchyProdMeasure_large_deviation` and `cauchyMeasure_prod_large_deviation`
  (**Corollary 2.5**, Eqs. `\eqref{subgausineq}`–`\eqref{subgausineq2}`): subgaussian
  concentration inequalities under `𝔪_{2n,α}` and `𝔪_{n,α} ⊗ 𝔪_{n,α}`;
* `convexOn_sqrt_one_add_norm_sq` and `cauchyDensity_eq_rpow_convex` (**Section 11**):
  convexity of `V(x) = √(1 + ‖x‖²)` exhibiting `𝔪_{n,α}` as a `κ`-concave measure with
  parameter `κ = -1 / (2α - n)`.

## Main declarations

* `Papers.arxiv_2311_03506.cauchyPoincareConst_le_batir`
* `Papers.arxiv_2311_03506.cauchyProdMeasure_lip_moment_le`
* `Papers.arxiv_2311_03506.cauchyProdMeasure_large_deviation`
* `Papers.arxiv_2311_03506.cauchyMeasure_prod_large_deviation`
* `Papers.arxiv_2311_03506.convexOn_sqrt_one_add_norm_sq`
* `Papers.arxiv_2311_03506.cauchyDensity_eq_rpow_convex`
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2311_03506

/-! ### Moment bounds for `1`-Lipschitz functions via Batir's inequality (Corollary 10.1) -/

/-- **Section 10 (Eq. `\eqref{boundbysubunitLipnorm2}`)**: Upper bound
`C(n, p, α) (π / 2)ᵖ ≤ 2 (2 p / (α - n))^{p/2}` for `α ≥ n + 3 / 2` and `1 ≤ p ≤ 2 (α - n - 1)`
obtained from Batir's two-sided Gamma inequality. -/
theorem cauchyPoincareConst_le_batir {n : ℕ} {α p : ℝ}
    (hα : (n : ℝ) + 3 / 2 ≤ α) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * (α - (n : ℝ) - 1)) :
    cauchyPoincareConst n α p * (Real.pi / 2) ^ p ≤ 2 * (2 * p / (α - (n : ℝ))) ^ (p / 2) := by
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have hαn_pos : 0 < α - (n : ℝ) := by linarith
  have hαn_half_pos : 0 < α - (n : ℝ) - 1 / 2 := by linarith
  have hgam_half := batir_gamma_le (x := p / 2) hp2_pos
  have hhalf_eq : p / 2 + 1 / 2 = (p + 1) / 2 := by ring
  rw [hhalf_eq] at hgam_half
  have hgam_ratio := batir_gamma_ratio_le (x := α - (n : ℝ) - 1 / 2) (h := p / 2)
    hp2_pos.le (by linarith)
  have hrat_x1 : α - (n : ℝ) - 1 / 2 - p / 2 + 1 / 2 = α - (n : ℝ) - p / 2 := by ring
  have hrat_x2 : α - (n : ℝ) - 1 / 2 + 1 / 2 = α - (n : ℝ) := by ring
  rw [hrat_x1, hrat_x2] at hgam_ratio
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hgam_ratio_nonneg : 0 ≤ Real.Gamma (α - (n : ℝ) - p / 2) / Real.Gamma (α - (n : ℝ)) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos hαn_pos).le
  have hgam_half_nonneg : 0 ≤ Real.Gamma ((p + 1) / 2) :=
    (Real.Gamma_pos_of_pos (by linarith)).le
  have hprod_gam : Real.Gamma ((p + 1) / 2) *
      (Real.Gamma (α - (n : ℝ) - p / 2) / Real.Gamma (α - (n : ℝ))) ≤
      (Real.sqrt (2 * Real.pi) * ((p / 2) / Real.exp 1) ^ (p / 2)) *
        (Real.sqrt (Real.pi / Real.exp 1) *
          (Real.exp 1 / (α - (n : ℝ) - 1 / 2)) ^ (p / 2)) :=
    mul_le_mul hgam_half hgam_ratio hgam_ratio_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
  have hpi_pow : (Real.pi / 2) ^ p = ((Real.pi / 2) ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast (Real.pi / 2) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]
    congr 1; ring
  have hpow_combine :
      ((Real.pi / 2) ^ 2) ^ (p / 2) *
        (((p / 2) / Real.exp 1) ^ (p / 2) *
          (Real.exp 1 / (α - (n : ℝ) - 1 / 2)) ^ (p / 2)) =
      ((Real.pi ^ 2 / 8) * p / (α - (n : ℝ) - 1 / 2)) ^ (p / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [he_pos.ne', hαn_half_pos.ne']
    ring
  have hsqrt_pref :
      1 / Real.sqrt Real.pi * Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / Real.exp 1) ≤ 2 := by
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi_pos
    have hsq1 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    have hsq2 : Real.sqrt (Real.pi / Real.exp 1) = Real.sqrt Real.pi / Real.sqrt (Real.exp 1) :=
      Real.sqrt_div Real.pi_pos.le (Real.exp 1)
    have hsp_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    rw [hsq1, hsq2]
    have hrew : 1 / Real.sqrt Real.pi * (Real.sqrt 2 * Real.sqrt Real.pi) *
        (Real.sqrt Real.pi / Real.sqrt (Real.exp 1)) =
        Real.sqrt (2 * Real.pi / Real.exp 1) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two Real.pi]
      field_simp [hsp_ne, (Real.sqrt_ne_zero'.mpr he_pos)]
    rw [hrew]
    have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hquot_lt : 2 * Real.pi / Real.exp 1 ≤ 4 := by
      rw [div_le_iff₀ he_pos]
      nlinarith
    calc
      Real.sqrt (2 * Real.pi / Real.exp 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hquot_lt
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hbase_le :
      (Real.pi ^ 2 / 8) * p / (α - (n : ℝ) - 1 / 2) ≤ 2 * p / (α - (n : ℝ)) := by
    have hden : (2 / 3 : ℝ) * (α - (n : ℝ)) ≤ α - (n : ℝ) - 1 / 2 := by linarith
    have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hpi_sq : Real.pi ^ 2 < (315 / 100) ^ 2 := by nlinarith [Real.pi_pos]
    have hnum : (Real.pi ^ 2 / 8) * p ≤ (2 * p) * (2 / 3) := by
      nlinarith
    rw [div_le_div_iff₀ hαn_half_pos hαn_pos]
    nlinarith
  have hpow_le :
      ((Real.pi ^ 2 / 8) * p / (α - (n : ℝ) - 1 / 2)) ^ (p / 2) ≤
        (2 * p / (α - (n : ℝ))) ^ (p / 2) :=
    Real.rpow_le_rpow (by positivity) hbase_le hp2_pos.le
  rw [cauchyPoincareConst_def]
  calc
    1 / Real.sqrt Real.pi *
        (Real.Gamma ((p + 1) / 2) * Real.Gamma (α - (n : ℝ) - p / 2) /
          Real.Gamma (α - (n : ℝ))) *
        (Real.pi / 2) ^ p
      = 1 / Real.sqrt Real.pi *
          (Real.Gamma ((p + 1) / 2) *
            (Real.Gamma (α - (n : ℝ) - p / 2) / Real.Gamma (α - (n : ℝ)))) *
          (Real.pi / 2) ^ p := by ring
    _ ≤ 1 / Real.sqrt Real.pi *
          ((Real.sqrt (2 * Real.pi) * ((p / 2) / Real.exp 1) ^ (p / 2)) *
            (Real.sqrt (Real.pi / Real.exp 1) *
              (Real.exp 1 / (α - (n : ℝ) - 1 / 2)) ^ (p / 2))) *
          (Real.pi / 2) ^ p := by gcongr
    _ = (1 / Real.sqrt Real.pi * Real.sqrt (2 * Real.pi) *
          Real.sqrt (Real.pi / Real.exp 1)) *
          (((Real.pi / 2) ^ 2) ^ (p / 2) *
            (((p / 2) / Real.exp 1) ^ (p / 2) *
              (Real.exp 1 / (α - (n : ℝ) - 1 / 2)) ^ (p / 2))) := by
          rw [hpi_pow]; ring
    _ = (1 / Real.sqrt Real.pi * Real.sqrt (2 * Real.pi) *
          Real.sqrt (Real.pi / Real.exp 1)) *
          ((Real.pi ^ 2 / 8) * p / (α - (n : ℝ) - 1 / 2)) ^ (p / 2) := by
          rw [hpow_combine]
    _ ≤ 2 * (2 * p / (α - (n : ℝ))) ^ (p / 2) :=
          mul_le_mul hsqrt_pref hpow_le (Real.rpow_nonneg (by positivity) _) zero_le_two

private lemma cauchyProdMeasure_isProb {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) < α) :
    IsProbabilityMeasure (cauchyProdMeasure n α) := by
  have h2n : 1 ≤ 2 * n := by omega
  have hα2 : ((2 * n : ℕ) : ℝ) / 2 < α := by push_cast; linarith
  have hprob2n : IsProbabilityMeasure (cauchyMeasure (2 * n) α) :=
    isProbabilityMeasure_cauchyMeasure h2n hα2
  rw [cauchyProdMeasure_eq_map_cauchyMeasure]
  refine ⟨?_⟩
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
      (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp ((finCongr (two_mul n)).symm (Fin.castAdd n i))),
       WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp ((finCongr (two_mul n)).symm (Fin.natAdd n i))))) := by
    fun_prop
  rw [Measure.map_apply hmeas MeasurableSet.univ]
  exact measure_univ

private lemma mollify_tendsto_of_lipschitzWith {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_lip : LipschitzWith 1 h)
    {M : ℝ} (hh_bound : ∀ x, |h x| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ gaussianMollify h (1 / ((k : ℝ) + 1)) x)
      atTop (𝓝 (h x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  have hδ_lim : Tendsto δseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hint_norm : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
    integrable_norm_stdGaussian n
  have hdiff_le : ∀ k : ℕ, |gaussianMollify h (δseq k) x - h x| ≤
      (∫ z : E, ‖z‖ ∂(stdGaussian E)) * δseq k := by
    intro k
    have hint_g : Integrable (fun z : E ↦ h (x + δseq k • z)) (stdGaussian E) :=
      Integrable.of_bound (hh_lip.continuous.comp
        (continuous_const.add (continuous_const_smul (δseq k)))).aestronglyMeasurable
        M (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hh_bound _)
    have hsub : gaussianMollify h (δseq k) x - h x =
        ∫ z : E, (h (x + δseq k • z) - h x) ∂(stdGaussian E) := by
      rw [gaussianMollify_def, integral_sub hint_g (integrable_const _),
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hsub]
    calc
      |∫ z : E, (h (x + δseq k • z) - h x) ∂(stdGaussian E)|
        ≤ ∫ z : E, |h (x + δseq k • z) - h x| ∂(stdGaussian E) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : E, δseq k * ‖z‖ ∂(stdGaussian E) := by
          refine integral_mono_ae (hint_g.sub (integrable_const _)).abs
            (hint_norm.const_mul _) (Eventually.of_forall fun z ↦ ?_)
          have hdist : dist (x + δseq k • z) x = δseq k * ‖z‖ := by
            rw [dist_eq_norm, show x + δseq k • z - x = δseq k • z by abel,
              norm_smul, Real.norm_of_nonneg (hδ_pos k).le]
          dsimp only
          rw [← Real.dist_eq]
          refine (hh_lip.dist_le_mul _ _).trans ?_
          rw [NNReal.coe_one, one_mul, hdist]
      _ = (∫ z : E, ‖z‖ ∂(stdGaussian E)) * δseq k := by
          rw [integral_const_mul]; ring
  rw [← tendsto_sub_nhds_zero_iff]
  change Tendsto (fun k : ℕ ↦ gaussianMollify h (δseq k) x - h x) atTop (𝓝 0)
  refine squeeze_zero_norm'
    (a := fun k : ℕ ↦ (∫ z : E, ‖z‖ ∂(stdGaussian E)) * δseq k)
    (Eventually.of_forall fun k ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using hdiff_le k
  · have hlim := (tendsto_const_nhds (x := ∫ z : E, ‖z‖ ∂(stdGaussian E))).mul hδ_lim
    simpa only [mul_zero] using hlim

private lemma bounded_lip_cauchy_moment_le {n : ℕ} (hn : 1 ≤ n)
    {α p : ℝ} (hα : (n : ℝ) + 1 / 2 < α) (hp1 : 1 ≤ p) (hp2 : p < 2 * (α - (n : ℝ)))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_lip : LipschitzWith 1 h)
    {M : ℝ} (hh_bound : ∀ x, |h x| ≤ M) :
    ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      |h q.1 - h q.2| ^ p ∂(cauchyProdMeasure n α) ≤
      cauchyPoincareConst n α p * (Real.pi / 2) ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  let β : ℝ := α - ((n : ℝ) + p) / 2
  have hβ : (n : ℝ) / 2 < β := by dsimp [β]; linarith
  have hprob_β : IsProbabilityMeasure (cauchyMeasure n β) :=
    isProbabilityMeasure_cauchyMeasure hn hβ
  have hprob_2n : IsProbabilityMeasure (cauchyProdMeasure n α) :=
    cauchyProdMeasure_isProb hn (by linarith)
  have hp_pos : 0 < p := by linarith
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  let hm : ℕ → E → ℝ := fun k ↦ gaussianMollify h (δseq k)
  have hint_shift : ∀ (y : E) (δ : ℝ),
      Integrable (fun z : E ↦ h (y + δ • z)) (stdGaussian E) := fun y δ ↦
    Integrable.of_bound (hh_lip.continuous.comp
      (continuous_const.add (continuous_const_smul δ))).aestronglyMeasurable
      M (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hh_bound _)
  have hm_bound : ∀ k : ℕ, ∀ x : E, |hm k x| ≤ M := by
    intro k x
    calc
      |hm k x| ≤ ∫ z : E, |h (x + δseq k • z)| ∂(stdGaussian E) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : E, M ∂(stdGaussian E) :=
          integral_mono_ae (hint_shift x (δseq k)).abs (integrable_const M)
            (Eventually.of_forall fun z ↦ hh_bound _)
      _ = M := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hm_lip : ∀ k : ℕ, LipschitzWith 1 (hm k) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    dsimp [hm]
    rw [gaussianMollify_def, gaussianMollify_def,
      ← integral_sub (hint_shift x (δseq k)) (hint_shift y (δseq k))]
    calc
      |∫ z : E, (h (x + δseq k • z) - h (y + δseq k • z)) ∂(stdGaussian E)|
        ≤ ∫ z : E, |h (x + δseq k • z) - h (y + δseq k • z)| ∂(stdGaussian E) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : E, dist x y ∂(stdGaussian E) := by
          refine integral_mono_ae ((hint_shift x (δseq k)).sub (hint_shift y (δseq k))).abs
            (integrable_const _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [← Real.dist_eq]
          refine (hh_lip.dist_le_mul _ _).trans ?_
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
          have hsub : (x + δseq k • z) - (y + δseq k • z) = x - y := by abel
          rw [hsub]
      _ = dist x y := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have h_step_k : ∀ k : ℕ,
      ∫ q : E × E, |hm k q.1 - hm k q.2| ^ p ∂(cauchyProdMeasure n α) ≤
        cauchyPoincareConst n α p * (Real.pi / 2) ^ p := by
    intro k
    have hm_cd : ContDiff ℝ 1 (hm k) :=
      contDiff_one_gaussianMollify hh_lip.continuous.measurable hh_bound (hδ_pos k)
    have hgrad_le1 : ∀ x : E, ‖gradient (hm k) x‖ ≤ 1 := by
      intro x
      have hline_le : ∀ (y v : E), ‖v‖ = 1 →
          DifferentiableAt ℝ (fun s : ℝ ↦ h (y + s • v)) 0 →
          |deriv (fun s : ℝ ↦ h (y + s • v)) 0| ≤
            ((1 : NNReal) : ℝ) * Set.univ.indicator (fun _ : E ↦ (1 : ℝ)) y := by
        intro y v hv hdiff
        simp only [NNReal.coe_one, Set.indicator_univ, mul_one]
        have hsl : Tendsto (fun s : ℝ ↦ s⁻¹ • (h (y + s • v) - h y)) (𝓝[≠] (0 : ℝ))
            (𝓝 (deriv (fun s : ℝ ↦ h (y + s • v)) 0)) := by
          simpa [slope_def_field] using hdiff.hasDerivAt.tendsto_slope_zero
        have hsl_norm : Tendsto (fun s : ℝ ↦ |s⁻¹ * (h (y + s • v) - h y)|) (𝓝[≠] (0 : ℝ))
            (𝓝 |deriv (fun s : ℝ ↦ h (y + s • v)) 0|) := by
          simpa [smul_eq_mul, Real.norm_eq_abs] using hsl.norm
        refine le_of_tendsto' hsl_norm fun s ↦ ?_
        rw [abs_mul, abs_inv]
        have hdiff_le : |h (y + s • v) - h y| ≤ |s| := by
          rw [← Real.dist_eq]
          refine (hh_lip.dist_le_mul _ _).trans ?_
          rw [NNReal.coe_one, one_mul, dist_eq_norm, show (y + s • v) - y = s • v by abel,
            norm_smul, Real.norm_eq_abs, hv, mul_one]
        calc
          |s|⁻¹ * |h (y + s • v) - h y| ≤ |s|⁻¹ * |s| :=
            mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr (abs_nonneg s))
          _ ≤ 1 := by
            by_cases hs0 : s = 0
            · simp [hs0]
            · rw [inv_mul_cancel₀ (abs_ne_zero.mpr hs0)]
      have hg := norm_gradient_gaussianMollify_le hh_lip hh_bound (hδ_pos k)
        MeasurableSet.univ hline_le x
      simpa [hm, Measure.real] using hg
    have hint_rhs : Integrable (fun x : E ↦ ‖gradient (hm k) x‖ ^ p)
        (cauchyMeasure n β) := by
      refine Integrable.of_bound
        (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          (hm_cd.continuous_fderiv one_ne_zero)).norm.rpow_const
          (fun _ ↦ Or.inr hp_pos.le)).aestronglyMeasurable
        1 (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_one (norm_nonneg _) (hgrad_le1 x) hp_pos.le
    have hpoinc := (poincare_cauchy hn hα hp1 hp2 hm_cd hint_rhs).2
    refine hpoinc.trans ?_
    have hc_nonneg : 0 ≤ cauchyPoincareConst n α p * (Real.pi / 2) ^ p := by
      rw [cauchyPoincareConst_def]
      exact mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le)
          (Real.Gamma_pos_of_pos (by linarith)).le))
        (Real.rpow_nonneg (by positivity) _)
    calc
      cauchyPoincareConst n α p * (Real.pi / 2) ^ p *
          ∫ x : E, ‖gradient (hm k) x‖ ^ p ∂(cauchyMeasure n β)
        ≤ cauchyPoincareConst n α p * (Real.pi / 2) ^ p *
            ∫ _ : E, (1 : ℝ) ∂(cauchyMeasure n β) := by
            refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
            refine integral_mono_ae hint_rhs (integrable_const (1 : ℝ))
              (Eventually.of_forall fun x ↦
                Real.rpow_le_one (norm_nonneg _) (hgrad_le1 x) hp_pos.le)
      _ = cauchyPoincareConst n α p * (Real.pi / 2) ^ p := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
  have h_lim_k :
      Tendsto (fun k : ℕ ↦ ∫ q : E × E, |hm k q.1 - hm k q.2| ^ p ∂(cauchyProdMeasure n α))
        atTop (𝓝 (∫ q : E × E, |h q.1 - h q.2| ^ p ∂(cauchyProdMeasure n α))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ p)
      (fun k ↦ ?_) (integrable_const _)
      (fun k ↦ Eventually.of_forall fun q ↦ ?_)
      (Eventually.of_forall fun q ↦
        (((mollify_tendsto_of_lipschitzWith hh_lip hh_bound q.1).sub
          (mollify_tendsto_of_lipschitzWith hh_lip hh_bound q.2)).abs.rpow_const
          (Or.inr hp_pos.le)))
    · exact (((contDiff_one_gaussianMollify hh_lip.continuous.measurable hh_bound
        (hδ_pos k)).continuous.comp continuous_fst).sub
        ((contDiff_one_gaussianMollify hh_lip.continuous.measurable hh_bound
          (hδ_pos k)).continuous.comp continuous_snd)).abs.rpow_const
        (fun _ ↦ Or.inr hp_pos.le) |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
      have h1 := abs_le.mp (hm_bound k q.1)
      have h2 := abs_le.mp (hm_bound k q.2)
      rw [abs_le]
      constructor <;> linarith
  exact le_of_tendsto' h_lim_k h_step_k

/-- **Corollary 10.1 (`\label{corboundbysubunitLipnorm}`, Eq. `\eqref{boundbysubunitLipnorm2}`)**:
For `n ≥ 1`, `α ≥ n + 3 / 2`, `1 ≤ p ≤ 2 (α - n - 1)`, and any `1`-Lipschitz function
`f : ℝⁿ → ℝ`, `|f(x) - f(y)|ᵖ` is `𝔪_{2n,α}`-integrable and
`∬ |f(x) - f(y)|ᵖ d𝔪_{2n,α}(x, y) ≤ 2 (2 p / (α - n))^{p/2}`. -/
theorem cauchyProdMeasure_lip_moment_le {n : ℕ} (hn : 1 ≤ n)
    {α p : ℝ} (hα : (n : ℝ) + 3 / 2 ≤ α) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * (α - (n : ℝ) - 1))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LipschitzWith 1 f) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |f q.1 - f q.2| ^ p) (cauchyProdMeasure n α) ∧
    ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      |f q.1 - f q.2| ^ p ∂(cauchyProdMeasure n α) ≤
      2 * (2 * p / (α - (n : ℝ))) ^ (p / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hprob_2n : IsProbabilityMeasure (cauchyProdMeasure n α) :=
    cauchyProdMeasure_isProb hn (by linarith)
  have hp_pos : 0 < p := by linarith
  let trunc : ℝ → ℝ → ℝ := fun M t ↦ max (-M) (min M t)
  have htrunc_lip : ∀ M : ℝ, LipschitzWith 1 (trunc M) := fun M ↦
    (LipschitzWith.id.const_min M).const_max (-M)
  have htrunc_mono : ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → M₁ ≤ M₂ → ∀ a b : ℝ,
      |trunc M₁ a - trunc M₁ b| ≤ |trunc M₂ a - trunc M₂ b| := by
    intro M₁ M₂ hM₁ hM12 a b
    have hid : trunc M₁ = trunc M₁ ∘ trunc M₂ := by
      ext t
      dsimp [trunc, Function.comp]
      by_cases h1 : t ≤ -M₂
      · have h1' : min M₂ t = t := min_eq_right (by linarith)
        have h2' : max (-M₂) t = -M₂ := max_eq_left h1
        have h3' : min M₁ (-M₂) = -M₂ := min_eq_right (by linarith)
        have h4' : max (-M₁) (-M₂) = -M₁ := max_eq_left (by linarith)
        have h5' : min M₁ t = t := min_eq_right (by linarith)
        have h6' : max (-M₁) t = -M₁ := max_eq_left (by linarith)
        rw [h1', h2', h3', h4', h5', h6']
      · push Not at h1
        by_cases h2 : M₂ ≤ t
        · have h1' : min M₂ t = M₂ := min_eq_left h2
          have h2' : max (-M₂) M₂ = M₂ := max_eq_right (by linarith)
          have h3' : min M₁ M₂ = M₁ := min_eq_left hM12
          have h4' : max (-M₁) M₁ = M₁ := max_eq_right (by linarith)
          have h5' : min M₁ t = M₁ := min_eq_left (by linarith)
          have h6' : max (-M₁) M₁ = M₁ := max_eq_right (by linarith)
          rw [h1', h2', h3', h4', h5', h6']
        · push Not at h2
          have h1' : min M₂ t = t := min_eq_right h2.le
          have h2' : max (-M₂) t = t := max_eq_right h1.le
          rw [h1', h2']
    rw [hid]
    simpa [Real.dist_eq] using (htrunc_lip M₁).dist_le_mul (trunc M₂ a) (trunc M₂ b)
  let fk : ℕ → E → ℝ := fun k x ↦ trunc ((k : ℝ) + 1) (f x)
  have hfk_bound : ∀ k : ℕ, ∀ x : E, |fk k x| ≤ (k : ℝ) + 1 := by
    intro k x
    dsimp [fk, trunc]
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (min_le_left _ _)⟩
  have hfk_lip : ∀ k : ℕ, LipschitzWith 1 (fk k) := fun k ↦
    show LipschitzWith 1 (trunc ((k : ℝ) + 1) ∘ f) by
      simpa only [one_mul] using (htrunc_lip ((k : ℝ) + 1)).comp hf_lip
  have hfk_step : ∀ k : ℕ,
      ∫ q : E × E, |fk k q.1 - fk k q.2| ^ p ∂(cauchyProdMeasure n α) ≤
        cauchyPoincareConst n α p * (Real.pi / 2) ^ p :=
    fun k ↦ bounded_lip_cauchy_moment_le hn (by linarith) hp1 (by linarith)
      (hfk_lip k) (hfk_bound k)
  let gk : ℕ → E × E → ℝ≥0∞ := fun k q ↦ ENNReal.ofReal (|fk k q.1 - fk k q.2| ^ p)
  have hgk_meas : ∀ k : ℕ, Measurable (gk k) := fun k ↦
    (((hfk_lip k).continuous.comp continuous_fst).sub
      ((hfk_lip k).continuous.comp continuous_snd)).abs.rpow_const
      (fun _ ↦ Or.inr hp_pos.le) |>.measurable.ennreal_ofReal
  have hgk_mono : Monotone gk := by
    intro i j hij q
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le)
    exact htrunc_mono (by positivity) (by gcongr) (f q.1) (f q.2)
  have hgk_sup : (⨆ k : ℕ, gk k) =
      fun q : E × E ↦ ENNReal.ofReal (|f q.1 - f q.2| ^ p) := by
    ext q
    rw [iSup_apply]
    obtain ⟨K, hK⟩ := exists_nat_ge (max |f q.1| |f q.2|)
    have hconst : ∀ k ≥ K, gk k q = ENNReal.ofReal (|f q.1 - f q.2| ^ p) := by
      intro k hk
      have hk1 : max |f q.1| |f q.2| ≤ (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
        linarith
      have hq1 : fk k q.1 = f q.1 := by
        have ha := abs_le.mp ((le_max_left _ _).trans hk1)
        dsimp [fk, trunc]
        rw [min_eq_right ha.2, max_eq_right ha.1]
      have hq2 : fk k q.2 = f q.2 := by
        have ha := abs_le.mp ((le_max_right _ _).trans hk1)
        dsimp [fk, trunc]
        rw [min_eq_right ha.2, max_eq_right ha.1]
      simp [gk, hq1, hq2]
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le)
      have hlip_k := (htrunc_lip ((k : ℝ) + 1)).dist_le_mul (f q.1) (f q.2)
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip_k
    · rw [← hconst K le_rfl]
      exact le_iSup (fun k ↦ gk k q) K
  have hc_nonneg : 0 ≤ cauchyPoincareConst n α p * (Real.pi / 2) ^ p := by
    rw [cauchyPoincareConst_def]
    exact mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le)
        (Real.Gamma_pos_of_pos (by linarith)).le))
      (Real.rpow_nonneg (by positivity) _)
  have hlint_le : ∫⁻ q : E × E, ENNReal.ofReal (|f q.1 - f q.2| ^ p) ∂(cauchyProdMeasure n α) ≤
      ENNReal.ofReal (cauchyPoincareConst n α p * (Real.pi / 2) ^ p) := by
    have h_eq : lintegral (cauchyProdMeasure n α) (⨆ k, gk k) =
        ∫⁻ q, ⨆ k, gk k q ∂(cauchyProdMeasure n α) :=
      lintegral_congr fun q ↦ iSup_apply
    rw [← hgk_sup, h_eq, lintegral_iSup hgk_meas hgk_mono]
    refine iSup_le fun k ↦ ?_
    have hint_k : Integrable (fun q : E × E ↦ |fk k q.1 - fk k q.2| ^ p)
        (cauchyProdMeasure n α) := by
      refine Integrable.of_bound
        ((((hfk_lip k).continuous.comp continuous_fst).sub
          ((hfk_lip k).continuous.comp continuous_snd)).abs.rpow_const
          (fun _ ↦ Or.inr hp_pos.le)).aestronglyMeasurable
        ((2 * ((k : ℝ) + 1)) ^ p) (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
      have h1 := abs_le.mp (hfk_bound k q.1)
      have h2 := abs_le.mp (hfk_bound k q.2)
      rw [abs_le]
      constructor <;> linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (hfk_step k)
  have hint_f : Integrable (fun q : E × E ↦ |f q.1 - f q.2| ^ p) (cauchyProdMeasure n α) := by
    refine ⟨(((hf_lip.continuous.comp continuous_fst).sub
      (hf_lip.continuous.comp continuous_snd)).abs.rpow_const
      (fun _ ↦ Or.inr hp_pos.le)).aestronglyMeasurable, ?_⟩
    have hnorm_eq : (fun q : E × E ↦ (‖|f q.1 - f q.2| ^ p‖ₑ : ℝ≥0∞)) =
        fun q ↦ ENNReal.ofReal (|f q.1 - f q.2| ^ p) := by
      ext q
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [HasFiniteIntegral, hnorm_eq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_f, ?_⟩
  have hint_le_c : ∫ q : E × E, |f q.1 - f q.2| ^ p ∂(cauchyProdMeasure n α) ≤
      cauchyPoincareConst n α p * (Real.pi / 2) ^ p := by
    rw [← ENNReal.ofReal_le_ofReal_iff hc_nonneg,
      ofReal_integral_eq_lintegral_ofReal hint_f
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact hlint_le
  exact hint_le_c.trans (cauchyPoincareConst_le_batir hα hp1 hp2)

/-! ### Subgaussian concentration for `1`-Lipschitz functions (Corollary 2.5) -/

/-- **Corollary 2.5 (`\label{corlargedev}`, Eq. `\eqref{subgausineq}`)**:
For `n ≥ 1`, `α ≥ n + 3 / 2`, any `1`-Lipschitz function `f : ℝⁿ → ℝ`, and
`0 ≤ t ≤ √(α - n)`,
`𝔪_{2n,α}{(x, y) ∈ ℝⁿ × ℝⁿ : √(α - n) |f(x) - f(y)| ≥ t} ≤ 2 exp(-t² / 12)`. -/
theorem cauchyProdMeasure_large_deviation {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 3 / 2 ≤ α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LipschitzWith 1 f)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.sqrt (α - (n : ℝ))) :
    (cauchyProdMeasure n α).real
        {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          t ≤ Real.sqrt (α - (n : ℝ)) * |f q.1 - f q.2|} ≤
      2 * Real.exp (-t ^ 2 / 12) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := {q | t ≤ Real.sqrt (α - (n : ℝ)) * |f q.1 - f q.2|}
  have hprob_2n : IsProbabilityMeasure (cauchyProdMeasure n α) :=
    cauchyProdMeasure_isProb hn (by linarith)
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const (measurable_const.mul ?_)
    exact ((hf_lip.continuous.comp continuous_fst).sub
      (hf_lip.continuous.comp continuous_snd)).abs.measurable
  have hαn_pos : 0 < α - (n : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (α - (n : ℝ)) := Real.sqrt_pos.mpr hαn_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_cases hsmall : t ^ 2 < 2 * Real.exp 1
  · have ht_sq_lt : t ^ 2 < 6 := by nlinarith
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-t ^ 2 / 12) := by
      have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        by_contra hgt
        push Not at hgt
        have : (2 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hgt zero_le_two (by norm_num)
        linarith
      have hinv : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) he2
      calc
        (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
        _ = Real.exp (-(1 / 2 : ℝ)) := (Real.exp_neg _).symm
        _ ≤ Real.exp (-t ^ 2 / 12) := Real.exp_le_exp.mpr (by linarith)
    have hprob_le1 : (cauchyProdMeasure n α).real S ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ S)).trans measure_univ.le)
    linarith
  · push Not at hsmall
    let p : ℝ := t ^ 2 / (2 * Real.exp 1)
    have hp1 : 1 ≤ p := (one_le_div (by positivity)).mpr hsmall
    have ht_sq_le : t ^ 2 ≤ α - (n : ℝ) := by
      calc
        t ^ 2 ≤ Real.sqrt (α - (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ ht0 ht1 2
        _ = α - (n : ℝ) := Real.sq_sqrt hαn_pos.le
    have hp2 : p ≤ 2 * (α - (n : ℝ) - 1) := by
      dsimp [p]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨hint_f, hmom⟩ := cauchyProdMeasure_lip_moment_le hn hα hp1 hp2 hf_lip
    let ε : ℝ := (t / Real.sqrt (α - (n : ℝ))) ^ p
    have ht_pos : 0 < t := by
      by_contra hle
      push Not at hle
      have ht0' : t = 0 := le_antisymm hle ht0
      rw [ht0'] at hsmall
      linarith
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos ht_pos hsqrt_pos) _
    have hsub_set : S ⊆ {q : E × E | ε ≤ |f q.1 - f q.2| ^ p} := by
      intro q hq
      dsimp [S, ε] at hq ⊢
      have hdiv : t / Real.sqrt (α - (n : ℝ)) ≤ |f q.1 - f q.2| :=
        (div_le_iff₀' hsqrt_pos).mpr hq
      exact Real.rpow_le_rpow (div_nonneg ht0 hsqrt_pos.le) hdiv (by linarith)
    have hmarkov : ε * (cauchyProdMeasure n α).real {q : E × E | ε ≤ |f q.1 - f q.2| ^ p} ≤
        ∫ q : E × E, |f q.1 - f q.2| ^ p ∂(cauchyProdMeasure n α) :=
      mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_f ε
    have hmeas_mono : (cauchyProdMeasure n α).real S ≤
        (cauchyProdMeasure n α).real {q : E × E | ε ≤ |f q.1 - f q.2| ^ p} :=
      measureReal_mono hsub_set
    have hquot_id : (2 * p / (α - (n : ℝ))) ^ (p / 2) / ε = Real.exp (-p / 2) := by
      have hbase_eq : 2 * p / (α - (n : ℝ)) =
          (t / Real.sqrt (α - (n : ℝ))) ^ 2 * (Real.exp 1)⁻¹ := by
        dsimp [p]
        rw [div_pow, Real.sq_sqrt hαn_pos.le]
        field_simp [he_pos.ne', hαn_pos.ne']
      have hε_rew : ε = ((t / Real.sqrt (α - (n : ℝ))) ^ 2) ^ (p / 2) := by
        dsimp [ε]
        rw [← Real.rpow_natCast (t / Real.sqrt (α - (n : ℝ))) 2,
          ← Real.rpow_mul (div_nonneg ht0 hsqrt_pos.le), Nat.cast_ofNat]
        congr 1; ring
      rw [hbase_eq, hε_rew,
        Real.mul_rpow (sq_nonneg _) (inv_nonneg.mpr he_pos.le),
        mul_div_cancel_left₀ _
          (Real.rpow_pos_of_pos (sq_pos_of_pos (div_pos ht_pos hsqrt_pos)) _).ne',
        ← Real.exp_neg, ← Real.exp_mul]
      congr 1; ring
    have hexp_le : Real.exp (-p / 2) ≤ Real.exp (-t ^ 2 / 12) := by
      refine Real.exp_le_exp.mpr ?_
      have hp_eq : p * (2 * Real.exp 1) = t ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [sq_nonneg t]
    calc
      (cauchyProdMeasure n α).real S
        ≤ (cauchyProdMeasure n α).real {q : E × E | ε ≤ |f q.1 - f q.2| ^ p} := hmeas_mono
      _ ≤ (∫ q : E × E, |f q.1 - f q.2| ^ p ∂(cauchyProdMeasure n α)) / ε :=
          (le_div_iff₀' hε_pos).mpr hmarkov
      _ ≤ (2 * (2 * p / (α - (n : ℝ))) ^ (p / 2)) / ε :=
          div_le_div_of_nonneg_right hmom hε_pos.le
      _ = 2 * ((2 * p / (α - (n : ℝ))) ^ (p / 2) / ε) := by ring
      _ = 2 * Real.exp (-p / 2) := by rw [hquot_id]
      _ ≤ 2 * Real.exp (-t ^ 2 / 12) := mul_le_mul_of_nonneg_left hexp_le zero_le_two

/-- **Corollary 2.5 (`\label{corlargedev}`, Eq. `\eqref{subgausineq2}`)**:
For `n ≥ 1`, `α ≥ max (n + 3 / 2) n²`, any `1`-Lipschitz function `f : ℝⁿ → ℝ`, and
`0 ≤ t ≤ √(α - n)`,
`(𝔪_{n,α} ⊗ 𝔪_{n,α}){(x, y) ∈ ℝⁿ × ℝⁿ : √(α - n) |f(x) - f(y)| ≥ t} ≤ 4 exp(-t² / 12)`. -/
theorem cauchyMeasure_prod_large_deviation {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : max ((n : ℝ) + 3 / 2) ((n : ℝ) ^ 2) ≤ α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LipschitzWith 1 f)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.sqrt (α - (n : ℝ))) :
    ((cauchyMeasure n α).prod (cauchyMeasure n α)).real
        {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          t ≤ Real.sqrt (α - (n : ℝ)) * |f q.1 - f q.2|} ≤
      4 * Real.exp (-t ^ 2 / 12) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := {q | t ≤ Real.sqrt (α - (n : ℝ)) * |f q.1 - f q.2|}
  have hα1 : (n : ℝ) + 3 / 2 ≤ α := (le_max_left _ _).trans hα
  have hα2 : (n : ℝ) ^ 2 ≤ α := (le_max_right _ _).trans hα
  have hprob_2n : IsProbabilityMeasure (cauchyProdMeasure n α) :=
    cauchyProdMeasure_isProb hn (by linarith)
  have hprob_n : IsProbabilityMeasure (cauchyMeasure n α) :=
    isProbabilityMeasure_cauchyMeasure hn (by linarith)
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const (measurable_const.mul ?_)
    exact ((hf_lip.continuous.comp continuous_fst).sub
      (hf_lip.continuous.comp continuous_snd)).abs.measurable
  have hd : (1 / 2 : ℝ) ≤ cauchyComparisonConst n α :=
    cauchyComparisonConst_ge_half (max_le (by linarith) hα2)
  have hcomp := cauchyProdMeasure_ge_mul_prod hn (α := α) (by linarith) hS_meas
  have hcomp_real : (1 / 2 : ℝ) * ((cauchyMeasure n α).prod (cauchyMeasure n α)).real S ≤
      (cauchyProdMeasure n α).real S := by
    have h1 : ENNReal.ofReal (1 / 2 : ℝ) *
        ((cauchyMeasure n α).prod (cauchyMeasure n α) S) ≤
        cauchyProdMeasure n α S :=
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hd) zero_le).trans hcomp
    have h2 := ENNReal.toReal_mono (measure_ne_top (cauchyProdMeasure n α) S) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h2
    exact h2
  have hdev := cauchyProdMeasure_large_deviation hn hα1 hf_lip ht0 ht1
  linarith

/-! ### Convexity of `√(1 + ‖x‖²)` and `κ`-concavity representation (Section 11) -/

/-- **Section 11**: The function `V(x) = √(1 + ‖x‖²)` is convex on `ℝⁿ`.
In Borell's characterization (`w(x) = V(x)^{-p}` with `p = 2α`), this exhibits the
`n`-dimensional Cauchy measure `𝔪_{n,α}` (`α > n / 2`) as a `κ`-concave probability measure
with optimal parameter `κ = -1 / (2α - n)`. -/
theorem convexOn_sqrt_one_add_norm_sq (n : ℕ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (1 + ‖x‖ ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let H := WithLp 2 (ℝ × E)
  have hnorm_eq : ∀ x : E, Real.sqrt (1 + ‖x‖ ^ 2) = ‖(WithLp.toLp 2 ((1 : ℝ), x) : H)‖ := by
    intro x
    rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp [Real.sqrt_eq_rpow]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [hnorm_eq (a • x + b • y), hnorm_eq x, hnorm_eq y]
  have hlin : (WithLp.toLp 2 ((1 : ℝ), a • x + b • y) : H) =
      a • (WithLp.toLp 2 ((1 : ℝ), x) : H) + b • (WithLp.toLp 2 ((1 : ℝ), y) : H) := by
    congr 1
    refine Prod.ext ?_ rfl
    simp [hab]
  rw [hlin]
  calc
    ‖a • (WithLp.toLp 2 ((1 : ℝ), x) : H) + b • (WithLp.toLp 2 ((1 : ℝ), y) : H)‖
      ≤ ‖a • (WithLp.toLp 2 ((1 : ℝ), x) : H)‖ +
          ‖b • (WithLp.toLp 2 ((1 : ℝ), y) : H)‖ := norm_add_le _ _
    _ = a * ‖(WithLp.toLp 2 ((1 : ℝ), x) : H)‖ +
          b * ‖(WithLp.toLp 2 ((1 : ℝ), y) : H)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- **Section 11**: Representation `w_{n,α}(x) = V(x)^{-2α}` of the Cauchy density in terms of
the convex potential `V(x) = c_{n,α}^{1/(2α)} √(1 + ‖x‖²)` for `α > n / 2`. -/
theorem cauchyDensity_eq_rpow_convex {n : ℕ} {α : ℝ} (hα : (n : ℝ) / 2 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    cauchyDensity n α x =
      ((cauchyNormalizingConst n α) ^ (1 / (2 * α)) * Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-2 * α) := by
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  have hc_pos : 0 < cauchyNormalizingConst n α := cauchyNormalizingConst_pos hα
  have h1x_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (Real.sqrt_nonneg _),
    ← Real.rpow_mul hc_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h1x_pos.le]
  have h1 : 1 / (2 * α) * (-2 * α) = -1 := by field_simp [hα_pos.ne']
  have h2 : (1 / 2 : ℝ) * (-2 * α) = -α := by ring
  rw [h1, h2, Real.rpow_neg_one]
  rfl

end Papers.arxiv_2311_03506
