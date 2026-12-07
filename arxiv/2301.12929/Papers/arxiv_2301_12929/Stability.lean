module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anson Bastos, Kuldeep Singh, Abhishek
   Nadgeri, Johannes Hoffart, Toyotaro Suzumura, Manish Singh, "Can Persistent Homology provide
   an efficient alternative for Evaluation of Knowledge Graph Completion Methods?",
   arXiv:2301.12929 (v2), https://arxiv.org/abs/2301.12929. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12929.PermCalculus

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import PaperLib.MeasureTheory.OptimalTransport.WeightedSobolevComparison.Linearization
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stability of Knowledge Persistence under Gaussian Score Perturbations

Formalizes Theorem 4.3 (`thm_stability_kp_ranking_main`) and Theorem 7.3
(`thm_stability_kp_ranking_apndx`) of Bastos et al., `arXiv:2301.12929v2`: additive Gaussian score
noise, sharp `1/2` and stated `3/2` / `(d/2 + 1)` isotropic-noise contraction bounds,
unconditional heterogeneous `W_2`/`SW` triangle-inequality bounds, unequal-noise `W_2`/`W_1`
counterexamples, proof-sketch differential breakdown, and a joint intended-domain witness.

## Main declarations

- **Additive Gaussian noise model**: `corruptedGaussian`, `corruptedGaussian_eq_conv`,
  `map_add_eq_corruptedGaussian_of_indepFun`, `hasLaw_add_corruptedGaussian_of_indepFun`,
  `multivariateGaussianKP`, `multivariateGaussianKP_diagonal_sq`,
  `multivariateGaussianKP_diagonal`, `multivariateGaussianKP_fin_one_eq_knowledgePersistence`.
- **Isotropic-noise stability (`n = 1` and `d ≥ 1`)**: `stability_kp_univariate_isotropic_sqrt`,
  `thm_stability_kp_univariate_isotropic`, `thm_stability_kp_univariate_isotropic_of_mean_lt`,
  `stability_kp_multivariate_diagonal_isotropic_sqrt`,
  `thm_stability_kp_multivariate_diagonal_isotropic`, `thm_stability_kp_fin_diagonal_isotropic`.
- **General heterogeneous perturbation bounds**: `knowledgePersistence_sub_abs_le_wassersteinEDist`,
  `knowledgePersistence_gaussianReal_heterogeneous_noise_le`,
  `knowledgePersistenceSW_sub_abs_le_sw`, `knowledgePersistenceSW_sub_abs_le_wassersteinEDist`.
- **Counterexamples and non-vacuity witness**: `counterexample_stability_unequal_noise_w2`,
  `counterexample_stability_unequal_noise_w1`, `proof_sketch_diag_grad_ne_gaussianPDFReal`,
  `stability_nonvacuity_witness`.

## Source correspondence

- `main.tex` (`arXiv:2301.12929v2`):
  - `\label{thm_stability_kp_ranking_main}` (lines 466–470): relative change bound under random
    noise.
  - `\label{thm_stability_kp_ranking_apndx}` (lines 1073–1113, 1171): multivariate determinant
    bound and univariate `n = 1` reduction.

## Formalization Notes

See `README.md#formalization-notes` (Item 2): the relative determinant contraction bound holds
for isotropic additive Gaussian noise on positive diagonal covariances (even with sharp exponent
`1/2`), whereas unequal noise variances `ε_μ ≠ ε_ν` violate the bound for both `W_2` and `W_1`;
line 1104 also equates the density with its coordinate gradient
(`proof_sketch_diag_grad_ne_gaussianPDFReal`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12929

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MatrixOrder

/-! ### 1. Additive Zero-Mean Gaussian Noise Score Model -/

section AdditiveNoiseModel

/-- Corrupted univariate KGE score distribution obtained by adding independent zero-mean Gaussian
noise of variance `ε` to `gaussianReal m v`. -/
def corruptedGaussian (m : ℝ) (v ε : ℝ≥0) : Measure ℝ :=
  gaussianReal m (v + ε)

theorem corruptedGaussian_def (m : ℝ) (v ε : ℝ≥0) :
    corruptedGaussian m v ε = gaussianReal m (v + ε) := by rfl

@[simp]
theorem corruptedGaussian_zero (m : ℝ) (v : ℝ≥0) :
    corruptedGaussian m v 0 = gaussianReal m v := by
  rw [corruptedGaussian_def, add_zero]

instance isProbabilityMeasure_corruptedGaussian (m : ℝ) (v ε : ℝ≥0) :
    IsProbabilityMeasure (corruptedGaussian m v ε) := by
  rw [corruptedGaussian_def]; infer_instance

/-- Adding zero-mean Gaussian noise of variance `ε` corresponds to measure convolution with
`gaussianReal 0 ε`. -/
theorem corruptedGaussian_eq_conv (m : ℝ) (v ε : ℝ≥0) :
    corruptedGaussian m v ε = (gaussianReal m v) ∗ (gaussianReal 0 ε) := by
  rw [corruptedGaussian_def, gaussianReal_conv_gaussianReal, add_zero]

/-- For independent random variables `S ~ N(m, v)` and `ξ ~ N(0, ε)`, the law of `S + ξ` equals
`corruptedGaussian m v ε`. -/
theorem map_add_eq_corruptedGaussian_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {v ε : ℝ≥0} {S ξ : Ω → ℝ} (hSξ : IndepFun S ξ P)
    (hS : HasLaw S (gaussianReal m v) P) (hξ : HasLaw ξ (gaussianReal 0 ε) P) :
    P.map (S + ξ) = corruptedGaussian m v ε := by
  rw [corruptedGaussian_def]
  simpa only [add_zero] using gaussianReal_add_gaussianReal_of_indepFun hSξ hS hξ

/-- Random-variable `HasLaw` form of `map_add_eq_corruptedGaussian_of_indepFun`. -/
theorem hasLaw_add_corruptedGaussian_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {v ε : ℝ≥0} {S ξ : Ω → ℝ} (hSξ : IndepFun S ξ P)
    (hS : HasLaw S (gaussianReal m v) P) (hξ : HasLaw ξ (gaussianReal 0 ε) P) :
    HasLaw (fun ω ↦ S ω + ξ ω) (corruptedGaussian m v ε) P :=
  ⟨hS.aemeasurable.add hξ.aemeasurable, map_add_eq_corruptedGaussian_of_indepFun hSξ hS hξ⟩

/-- Multivariate Gaussian `W_2` Knowledge Persistence (`KP`) on `EuclideanSpace ℝ ι`. -/
def multivariateGaussianKP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal

theorem multivariateGaussianKP_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    multivariateGaussianKP m₁ m₂ S₁ S₂ =
      (TauCeti.wassersteinEDist 2
        (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal := by rfl

/-- `multivariateGaussianKP` is nonnegative. -/
theorem multivariateGaussianKP_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    0 ≤ multivariateGaussianKP m₁ m₂ S₁ S₂ := by
  rw [multivariateGaussianKP_def]; exact ENNReal.toReal_nonneg

/-- Symmetry of `multivariateGaussianKP`. -/
theorem multivariateGaussianKP_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    multivariateGaussianKP m₁ m₂ S₁ S₂ = multivariateGaussianKP m₂ m₁ S₂ S₁ := by
  rw [multivariateGaussianKP_def, multivariateGaussianKP_def,
    TauCeti.wassersteinEDist_comm measurable_edist]

/-- `multivariateGaussianKP` vanishes on identical Gaussian parameters. -/
@[simp]
theorem multivariateGaussianKP_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussianKP m m S S = 0 := by
  simp [multivariateGaussianKP_def]

/-- Squared closed-form `W_2²` for diagonal multivariate Gaussian score distributions. -/
theorem multivariateGaussianKP_diagonal_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 ≤ σ₁ i) (hσ₂ : ∀ i, 0 ≤ σ₂ i) :
    multivariateGaussianKP m₁ m₂ (Matrix.diagonal σ₁) (Matrix.diagonal σ₂) ^ 2 =
      ‖m₁ - m₂‖ ^ 2 + ∑ i, (√(σ₁ i) - √(σ₂ i)) ^ 2 := by
  rw [multivariateGaussianKP_def,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
      (Matrix.PosSemidef.diagonal hσ₁) (Matrix.PosSemidef.diagonal hσ₂),
    MeasureTheory.gaussianWassersteinSq_diagonal m₁ m₂ hσ₁ hσ₂]

/-- Closed-form `W_2` for diagonal multivariate Gaussian score distributions. -/
theorem multivariateGaussianKP_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 ≤ σ₁ i) (hσ₂ : ∀ i, 0 ≤ σ₂ i) :
    multivariateGaussianKP m₁ m₂ (Matrix.diagonal σ₁) (Matrix.diagonal σ₂) =
      √(‖m₁ - m₂‖ ^ 2 + ∑ i, (√(σ₁ i) - √(σ₂ i)) ^ 2) := by
  rw [← multivariateGaussianKP_diagonal_sq m₁ m₂ hσ₁ hσ₂,
    Real.sqrt_sq (multivariateGaussianKP_nonneg _ _ _ _)]

/-- On `Fin 1`, `multivariateGaussianKP` with diagonal covariances agrees identically with
univariate `knowledgePersistence`. -/
theorem multivariateGaussianKP_fin_one_eq_knowledgePersistence
    (m₁ m₂ : EuclideanSpace ℝ (Fin 1)) (v₁ v₂ : ℝ≥0) :
    multivariateGaussianKP m₁ m₂
        (Matrix.diagonal fun _ : Fin 1 ↦ (v₁ : ℝ))
        (Matrix.diagonal fun _ : Fin 1 ↦ (v₂ : ℝ)) =
      knowledgePersistence (gaussianReal (m₁ 0) v₁) (gaussianReal (m₂ 0) v₂) := by
  rw [multivariateGaussianKP_diagonal _ _ (fun _ ↦ NNReal.coe_nonneg v₁)
    (fun _ ↦ NNReal.coe_nonneg v₂), knowledgePersistence_gaussianReal,
    show ‖m₁ - m₂‖ ^ 2 = (m₁ 0 - m₂ 0) ^ 2 by rw [norm_euclideanFinOne, PiLp.sub_apply, sq_abs],
    Fin.sum_univ_one]

end AdditiveNoiseModel

/-! ### 2. Univariate Isotropic-Noise Relative Stability (Theorem 4.3 / 7.3, `n = 1`) -/

section UnivariateStability

/-- Exact 1D contraction of standard-deviation differences under isotropic variance shift
`a ↦ a + ε`, `b ↦ b + ε`:
`min (√(a / (a + ε))) (√(b / (b + ε))) * |√a - √b| ≤ |√(a + ε) - √(b + ε)| ≤ |√a - √b|`. -/
theorem abs_sqrt_add_sub_sqrt_add_le {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε) :
    min (√(a / (a + ε))) (√(b / (b + ε))) * |√a - √b| ≤ |√(a + ε) - √(b + ε)| ∧
      |√(a + ε) - √(b + ε)| ≤ |√a - √b| := by
  set x := √a; set y := √b; set x' := √(a + ε); set y' := √(b + ε)
  have hx' : 0 < x' := Real.sqrt_pos.mpr (by linarith)
  have hy' : 0 < y' := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < x' + y' := by positivity
  have hdiff_sq : (x' - y') * (x' + y') = (x - y) * (x + y) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ a + ε), Real.sq_sqrt (by linarith : 0 ≤ b + ε),
      Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hfac : x' - y' = ((x + y) / (x' + y')) * (x - y) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden.ne']; nlinarith [hdiff_sq]
  have habs : |x' - y'| = ((x + y) / (x' + y')) * |x - y| := by
    have hx : 0 < x := Real.sqrt_pos.mpr ha; have hy : 0 < y := Real.sqrt_pos.mpr hb
    rw [hfac, abs_mul, abs_of_pos (div_pos (by positivity) hden)]
  have hle_one : (x + y) / (x' + y') ≤ 1 :=
    (div_le_one hden).mpr (add_le_add (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_le_sqrt (by linarith)))
  have hmin_le : min (√(a / (a + ε))) (√(b / (b + ε))) ≤ (x + y) / (x' + y') := by
    rw [Real.sqrt_div ha.le, Real.sqrt_div hb.le, le_div_iff₀ hden]
    have hm1 := (mul_le_mul_of_nonneg_right (min_le_left (x / x') (y / y')) hx'.le).trans_eq
      (div_mul_cancel₀ x hx'.ne')
    have hm2 := (mul_le_mul_of_nonneg_right (min_le_right (x / x') (y / y')) hy'.le).trans_eq
      (div_mul_cancel₀ y hy'.ne')
    linarith
  rw [habs]
  exact ⟨mul_le_mul_of_nonneg_right hmin_le (abs_nonneg _),
    (mul_le_mul_of_nonneg_right hle_one (abs_nonneg _)).trans_eq (one_mul _)⟩

/-- Distinct univariate Gaussian laws have strictly positive `knowledgePersistence`. -/
theorem knowledgePersistence_gaussianReal_pos {mμ mν : ℝ} {vμ vν : ℝ≥0}
    (hne : (mμ, vμ) ≠ (mν, vν)) :
    0 < knowledgePersistence (gaussianReal mμ vμ) (gaussianReal mν vν) := by
  rw [knowledgePersistence_gaussianReal, Real.sqrt_pos]
  by_contra hle; push Not at hle
  have hm : (mμ - mν) ^ 2 = 0 := by nlinarith [sq_nonneg (√(vμ : ℝ) - √(vν : ℝ))]
  have hv : (√(vμ : ℝ) - √(vν : ℝ)) ^ 2 = 0 := by nlinarith [sq_nonneg (mμ - mν)]
  have hsq := congrArg (· ^ 2) (sub_eq_zero.mp (sq_eq_zero_iff.mp hv))
  rw [Real.sq_sqrt (NNReal.coe_nonneg vμ), Real.sq_sqrt (NNReal.coe_nonneg vν)] at hsq
  exact hne (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hm)) (NNReal.coe_injective hsq))

/-- **Sharp exponent `1 / 2` univariate isotropic-noise relative stability**: under equal
additive zero-mean Gaussian noise `ε ≥ 0`, `KP` contracts (`kp₂ ≤ kp₁`) and
`(kp₁ - kp₂) / kp₁ = |kp₁ - kp₂| / kp₁ ≤ max (1 - (v_μ / (v_μ + ε))^{1/2}) ...`. -/
theorem stability_kp_univariate_isotropic_sqrt (mμ mν : ℝ) {vμ vν : ℝ≥0}
    (hvμ : 0 < vμ) (hvν : 0 < vν) (hne : (mμ, vμ) ≠ (mν, vν)) (ε : ℝ≥0) :
    let kp₁ := knowledgePersistence (gaussianReal mμ vμ) (gaussianReal mν vν)
    let kp₂ := knowledgePersistence (corruptedGaussian mμ vμ ε) (corruptedGaussian mν vν ε)
    0 < kp₁ ∧ kp₂ ≤ kp₁ ∧ (kp₁ - kp₂) / kp₁ = |kp₁ - kp₂| / kp₁ ∧
      (kp₁ - kp₂) / kp₁ ≤
        max (1 - ((vμ : ℝ) / ((vμ : ℝ) + ε)) ^ (1 / 2 : ℝ))
          (1 - ((vν : ℝ) / ((vν : ℝ) + ε)) ^ (1 / 2 : ℝ)) := by
  dsimp only
  set kp₁ := knowledgePersistence (gaussianReal mμ vμ) (gaussianReal mν vν)
  set kp₂ := knowledgePersistence (corruptedGaussian mμ vμ ε) (corruptedGaussian mν vν ε)
  have hkp₁_pos : 0 < kp₁ := knowledgePersistence_gaussianReal_pos hne
  have ha : 0 < (vμ : ℝ) := NNReal.coe_pos.mpr hvμ
  have hb : 0 < (vν : ℝ) := NNReal.coe_pos.mpr hvν
  have hε : 0 ≤ (ε : ℝ) := NNReal.coe_nonneg ε
  obtain ⟨hlow, hupp⟩ := abs_sqrt_add_sub_sqrt_add_le ha hb hε
  set r := min (√((vμ : ℝ) / ((vμ : ℝ) + ε))) (√((vν : ℝ) / ((vν : ℝ) + ε)))
  have hr_pos : 0 < r := lt_min (Real.sqrt_pos.mpr (div_pos ha (by linarith)))
    (Real.sqrt_pos.mpr (div_pos hb (by linarith)))
  have hr_le_one : r ≤ 1 :=
    (min_le_left _ _).trans (Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (by linarith)))
  have hr_sq_le_one : r ^ 2 ≤ 1 := by nlinarith
  have hkp₂_def : kp₂ = √((mμ - mν) ^ 2 + (√((vμ : ℝ) + ε) - √((vν : ℝ) + ε)) ^ 2) := by
    simp only [kp₂, corruptedGaussian_def]
    exact knowledgePersistence_gaussianReal mμ mν (vμ + ε) (vν + ε)
  have hkp₁_def : kp₁ = √((mμ - mν) ^ 2 + (√(vμ : ℝ) - √(vν : ℝ)) ^ 2) :=
    knowledgePersistence_gaussianReal mμ mν vμ vν
  have hkp₂_le : kp₂ ≤ kp₁ := by
    have hsq : (√((vμ : ℝ) + ε) - √((vν : ℝ) + ε)) ^ 2 ≤ (√(vμ : ℝ) - √(vν : ℝ)) ^ 2 := by
      rw [← sq_abs (√((vμ : ℝ) + ε) - √((vν : ℝ) + ε)), ← sq_abs (√(vμ : ℝ) - √(vν : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hupp 2
    rw [hkp₂_def, hkp₁_def]; exact Real.sqrt_le_sqrt (by linarith)
  have hr_mul_le : r * kp₁ ≤ kp₂ := by
    have hsq_low :
        r ^ 2 * (√(vμ : ℝ) - √(vν : ℝ)) ^ 2 ≤ (√((vμ : ℝ) + ε) - √((vν : ℝ) + ε)) ^ 2 := by
      rw [← sq_abs (√((vμ : ℝ) + ε) - √((vν : ℝ) + ε)),
        ← sq_abs (√(vμ : ℝ) - √(vν : ℝ)), ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hr_pos.le (abs_nonneg _)) hlow 2
    have hsq : (r * kp₁) ^ 2 ≤ kp₂ ^ 2 := by
      rw [mul_pow, hkp₁_def, hkp₂_def, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (mμ - mν)]
    exact le_of_sq_le_sq hsq (knowledgePersistence_nonneg _ _)
  have hrel_le : (kp₁ - kp₂) / kp₁ ≤ 1 - r := by rw [div_le_iff₀ hkp₁_pos]; linarith
  have hmax_eq :
      1 - r =
        max (1 - ((vμ : ℝ) / ((vμ : ℝ) + ε)) ^ (1 / 2 : ℝ))
          (1 - ((vν : ℝ) / ((vν : ℝ) + ε)) ^ (1 / 2 : ℝ)) := by
    simp only [r, Real.sqrt_eq_rpow]
    rcases le_total (((vμ : ℝ) / ((vμ : ℝ) + ε)) ^ (1 / 2 : ℝ))
        (((vν : ℝ) / ((vν : ℝ) + ε)) ^ (1 / 2 : ℝ)) with h | h
    · rw [min_eq_left h, max_eq_left (sub_le_sub_left h 1)]
    · rw [min_eq_right h, max_eq_right (sub_le_sub_left h 1)]
  exact ⟨hkp₁_pos, hkp₂_le, by rw [abs_of_nonneg (sub_nonneg.mpr hkp₂_le)],
    hrel_le.trans_eq hmax_eq⟩

private lemma one_sub_rpow_half_le_one_sub_rpow_of_le {x p : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : 1 / 2 ≤ p) : 1 - x ^ (1 / 2 : ℝ) ≤ 1 - x ^ p := by
  linarith [Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hp]

/-- **Theorem 4.3 / Theorem 7.3 (`thm_stability_kp_ranking_main` /
`thm_stability_kp_ranking_apndx`, univariate `n = 1`)**: under equal additive zero-mean Gaussian
noise `ε ≥ 0`, the relative change in `KP` satisfies
`(kp₁ - kp₂) / kp₁ ≤ max (1 - (v_μ (v_μ + ε)⁻¹)^{3/2}) (1 - (v_ν (v_ν + ε)⁻¹)^{3/2})`
(and likewise for `|kp₁ - kp₂| / kp₁`). -/
theorem thm_stability_kp_univariate_isotropic (mμ mν : ℝ) {vμ vν : ℝ≥0}
    (hvμ : 0 < vμ) (hvν : 0 < vν) (hne : (mμ, vμ) ≠ (mν, vν)) (ε : ℝ≥0) :
    let kp₁ := knowledgePersistence (gaussianReal mμ vμ) (gaussianReal mν vν)
    let kp₂ := knowledgePersistence (corruptedGaussian mμ vμ ε) (corruptedGaussian mν vν ε)
    let rhs :=
      max (1 - ((vμ : ℝ) * ((vμ : ℝ) + ε)⁻¹) ^ (3 / 2 : ℝ))
        (1 - ((vν : ℝ) * ((vν : ℝ) + ε)⁻¹) ^ (3 / 2 : ℝ))
    0 < kp₁ ∧ kp₂ ≤ kp₁ ∧ (kp₁ - kp₂) / kp₁ ≤ rhs ∧ |kp₁ - kp₂| / kp₁ ≤ rhs := by
  obtain ⟨hpos, hle, habs_eq, hsqrt⟩ :=
    stability_kp_univariate_isotropic_sqrt mμ mν hvμ hvν hne ε
  have ha : 0 < (vμ : ℝ) := NNReal.coe_pos.mpr hvμ
  have hb : 0 < (vν : ℝ) := NNReal.coe_pos.mpr hvν
  have hε : 0 ≤ (ε : ℝ) := NNReal.coe_nonneg ε
  have hmax_le :
      max (1 - ((vμ : ℝ) / ((vμ : ℝ) + ε)) ^ (1 / 2 : ℝ))
          (1 - ((vν : ℝ) / ((vν : ℝ) + ε)) ^ (1 / 2 : ℝ)) ≤
        max (1 - ((vμ : ℝ) * ((vμ : ℝ) + ε)⁻¹) ^ (3 / 2 : ℝ))
          (1 - ((vν : ℝ) * ((vν : ℝ) + ε)⁻¹) ^ (3 / 2 : ℝ)) := by
    simp only [← div_eq_mul_inv]
    exact max_le_max
      (one_sub_rpow_half_le_one_sub_rpow_of_le (div_pos ha (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num))
      (one_sub_rpow_half_le_one_sub_rpow_of_le (div_pos hb (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num))
  have hbound := hsqrt.trans hmax_le
  exact ⟨hpos, hle, hbound, by rwa [← habs_eq]⟩

/-- Specialization of `thm_stability_kp_univariate_isotropic` to the strict KGE positive-over-
negative separation regime `m_ν < m_μ`. -/
theorem thm_stability_kp_univariate_isotropic_of_mean_lt {mμ mν : ℝ} (hm : mν < mμ) {vμ vν : ℝ≥0}
    (hvμ : 0 < vμ) (hvν : 0 < vν) (ε : ℝ≥0) :
    let kp₁ := knowledgePersistence (gaussianReal mμ vμ) (gaussianReal mν vν)
    let kp₂ := knowledgePersistence (corruptedGaussian mμ vμ ε) (corruptedGaussian mν vν ε)
    let rhs :=
      max (1 - ((vμ : ℝ) * ((vμ : ℝ) + ε)⁻¹) ^ (3 / 2 : ℝ))
        (1 - ((vν : ℝ) * ((vν : ℝ) + ε)⁻¹) ^ (3 / 2 : ℝ))
    0 < kp₁ ∧ kp₂ ≤ kp₁ ∧ (kp₁ - kp₂) / kp₁ ≤ rhs ∧ |kp₁ - kp₂| / kp₁ ≤ rhs :=
  thm_stability_kp_univariate_isotropic mμ mν hvμ hvν (fun h ↦ hm.ne' (congrArg Prod.fst h)) ε

end UnivariateStability

/-! ### 3. Multivariate `d`-Dimensional Diagonal Isotropic-Noise Relative Stability -/

section MultivariateStability

/-- Determinant formula `(Σ * (Σ + ε I)⁻¹).det = ∏ i, v i / (v i + ε)` for positive diagonal
covariances `Σ = diagonal v`. -/
theorem det_diagonal_mul_inv_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ε : ℝ} (hε : 0 ≤ ε) :
    (Matrix.diagonal v * (Matrix.diagonal fun i ↦ v i + ε)⁻¹).det = ∏ i, v i / (v i + ε) := by
  have hne : ∀ i, v i + ε ≠ 0 := fun i ↦ (add_pos_of_pos_of_nonneg (hv i) hε).ne'
  have hinv : (Matrix.diagonal fun i ↦ v i + ε)⁻¹ = Matrix.diagonal fun i ↦ (v i + ε)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact mul_inv_cancel₀ (hne i)
    · rfl
  rw [hinv, Matrix.diagonal_mul_diagonal, Matrix.det_diagonal]
  simp_rw [div_eq_mul_inv]

/-- For positive diagonal `v` and `0 ≤ ε`, `(Σ * (Σ + ε I)⁻¹).det ∈ (0, 1]`. -/
theorem det_diagonal_mul_inv_add_const_pos_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < (Matrix.diagonal v * (Matrix.diagonal fun i ↦ v i + ε)⁻¹).det ∧
      (Matrix.diagonal v * (Matrix.diagonal fun i ↦ v i + ε)⁻¹).det ≤ 1 := by
  rw [det_diagonal_mul_inv_add_const hv hε]
  exact ⟨Finset.prod_pos fun i _ ↦ div_pos (hv i) (add_pos_of_pos_of_nonneg (hv i) hε),
    Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (hv i).le (add_nonneg (hv i).le hε))
      (fun i _ ↦ (div_le_one (add_pos_of_pos_of_nonneg (hv i) hε)).mpr (le_add_of_nonneg_right hε))⟩

/-- The determinant ratio `(Σ * (Σ + ε I)⁻¹).det` dominates from below every individual
coordinate contraction ratio `v i / (v i + ε)`. -/
theorem det_diagonal_mul_inv_add_const_le_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ε : ℝ} (hε : 0 ≤ ε) (i : ι) :
    (Matrix.diagonal v * (Matrix.diagonal fun j ↦ v j + ε)⁻¹).det ≤ v i / (v i + ε) := by
  rw [det_diagonal_mul_inv_add_const hv hε,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ v j / (v j + ε)) (Finset.mem_univ i)]
  have hle : ∏ j ∈ Finset.univ.erase i, v j / (v j + ε) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ div_nonneg (hv j).le (add_nonneg (hv j).le hε))
      (fun j _ ↦ (div_le_one (add_pos_of_pos_of_nonneg (hv j) hε)).mpr (le_add_of_nonneg_right hε))
  exact mul_le_of_le_one_right (div_nonneg (hv i).le (add_nonneg (hv i).le hε)) hle

/-- Distinct diagonal multivariate Gaussian laws have strictly positive
`multivariateGaussianKP`. -/
theorem multivariateGaussianKP_diagonal_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {v₁ v₂ : ι → ℝ}
    (hv₁ : ∀ i, 0 ≤ v₁ i) (hv₂ : ∀ i, 0 ≤ v₂ i) (hne : m₁ ≠ m₂ ∨ v₁ ≠ v₂) :
    0 < multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) := by
  rw [multivariateGaussianKP_diagonal m₁ m₂ hv₁ hv₂, Real.sqrt_pos]
  by_contra hle; push Not at hle
  have hsum_nn : 0 ≤ ∑ i, (√(v₁ i) - √(v₂ i)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm0 : ‖m₁ - m₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖m₁ - m₂‖]
  have hs0 : ∑ i, (√(v₁ i) - √(v₂ i)) ^ 2 = 0 := by nlinarith [sq_nonneg ‖m₁ - m₂‖]
  rcases hne with hm | hv
  · exact hm (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hm0)))
  · rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hs0
    apply hv; ext i
    have hsq := congrArg (· ^ 2)
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (hs0 i (Finset.mem_univ i))))
    rwa [Real.sq_sqrt (hv₁ i), Real.sq_sqrt (hv₂ i)] at hsq

/-- **Sharp exponent `1 / 2` `d`-dimensional diagonal isotropic-noise relative stability**:
for positive diagonal covariances `diag v₁`, `diag v₂` and isotropic shift `ε ≥ 0`,
`|kp₁ - kp₂| / kp₁ ≤ max (1 - det(Σ₁ Σ₁'⁻¹)^{1/2}) (1 - det(Σ₂ Σ₂'⁻¹)^{1/2})`. -/
theorem stability_kp_multivariate_diagonal_isotropic_sqrt {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m₁ m₂ : EuclideanSpace ℝ ι) {v₁ v₂ : ι → ℝ}
    (hv₁ : ∀ i, 0 < v₁ i) (hv₂ : ∀ i, 0 < v₂ i) (hne : m₁ ≠ m₂ ∨ v₁ ≠ v₂)
    {ε : ℝ} (hε : 0 ≤ ε) :
    0 < multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ∧
      multivariateGaussianKP m₁ m₂
          (Matrix.diagonal fun i ↦ v₁ i + ε) (Matrix.diagonal fun i ↦ v₂ i + ε) ≤
        multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ∧
      |multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) -
          multivariateGaussianKP m₁ m₂
            (Matrix.diagonal fun i ↦ v₁ i + ε) (Matrix.diagonal fun i ↦ v₂ i + ε)| /
        multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ≤
        max (1 - (Matrix.diagonal v₁ * (Matrix.diagonal fun i ↦ v₁ i + ε)⁻¹).det ^ (1 / 2 : ℝ))
          (1 - (Matrix.diagonal v₂ * (Matrix.diagonal fun i ↦ v₂ i + ε)⁻¹).det ^ (1 / 2 : ℝ)) := by
  set S₁ := Matrix.diagonal v₁; set S₁' := Matrix.diagonal fun i ↦ v₁ i + ε
  set S₂ := Matrix.diagonal v₂; set S₂' := Matrix.diagonal fun i ↦ v₂ i + ε
  set kp₁ := multivariateGaussianKP m₁ m₂ S₁ S₂; set kp₂ := multivariateGaussianKP m₁ m₂ S₁' S₂'
  have hv₁_nn : ∀ i, 0 ≤ v₁ i := fun i ↦ (hv₁ i).le
  have hv₂_nn : ∀ i, 0 ≤ v₂ i := fun i ↦ (hv₂ i).le
  have hkp₁_pos : 0 < kp₁ := multivariateGaussianKP_diagonal_pos m₁ m₂ hv₁_nn hv₂_nn hne
  obtain ⟨hd₁_pos, hd₁_le⟩ := det_diagonal_mul_inv_add_const_pos_le_one hv₁ hε
  obtain ⟨hd₂_pos, hd₂_le⟩ := det_diagonal_mul_inv_add_const_pos_le_one hv₂ hε
  set r₁ := (S₁ * S₁'⁻¹).det ^ (1 / 2 : ℝ); set r₂ := (S₂ * S₂'⁻¹).det ^ (1 / 2 : ℝ)
  set r := min r₁ r₂
  have hr_nn : 0 ≤ r := le_min (Real.rpow_nonneg hd₁_pos.le _) (Real.rpow_nonneg hd₂_pos.le _)
  have hr_le_one : r ≤ 1 :=
    (min_le_left _ _).trans (Real.rpow_le_one hd₁_pos.le hd₁_le (by norm_num))
  have hr_sq_le_one : r ^ 2 ≤ 1 := by nlinarith
  have hcoord (i : ι) :
      r ^ 2 * (√(v₁ i) - √(v₂ i)) ^ 2 ≤ (√(v₁ i + ε) - √(v₂ i + ε)) ^ 2 ∧
        (√(v₁ i + ε) - √(v₂ i + ε)) ^ 2 ≤ (√(v₁ i) - √(v₂ i)) ^ 2 := by
    obtain ⟨hlow_i, hupp_i⟩ := abs_sqrt_add_sub_sqrt_add_le (hv₁ i) (hv₂ i) hε
    have hr_le_min : r ≤ min (√(v₁ i / (v₁ i + ε))) (√(v₂ i / (v₂ i + ε))) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      exact le_min ((min_le_left _ _).trans (Real.rpow_le_rpow hd₁_pos.le
          (det_diagonal_mul_inv_add_const_le_factor hv₁ hε i) (by norm_num)))
        ((min_le_right _ _).trans (Real.rpow_le_rpow hd₂_pos.le
          (det_diagonal_mul_inv_add_const_le_factor hv₂ hε i) (by norm_num)))
    have hlow_r := (mul_le_mul_of_nonneg_right hr_le_min (abs_nonneg _)).trans hlow_i
    refine ⟨?_, ?_⟩
    · rw [← sq_abs (√(v₁ i + ε) - √(v₂ i + ε)), ← sq_abs (√(v₁ i) - √(v₂ i)), ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hr_nn (abs_nonneg _)) hlow_r 2
    · rw [← sq_abs (√(v₁ i + ε) - √(v₂ i + ε)), ← sq_abs (√(v₁ i) - √(v₂ i))]
      exact pow_le_pow_left₀ (abs_nonneg _) hupp_i 2
  have hkp₁_sq := multivariateGaussianKP_diagonal_sq m₁ m₂ hv₁_nn hv₂_nn
  have hkp₂_sq := multivariateGaussianKP_diagonal_sq m₁ m₂
    (fun i ↦ add_nonneg (hv₁_nn i) hε) (fun i ↦ add_nonneg (hv₂_nn i) hε)
  have hkp₂_le : kp₂ ≤ kp₁ := by
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hcoord i).2
    exact le_of_sq_le_sq (by linarith) hkp₁_pos.le
  have hr_mul_le : r * kp₁ ≤ kp₂ := by
    have hsum_low : r ^ 2 * ∑ i, (√(v₁ i) - √(v₂ i)) ^ 2 ≤ ∑ i, (√(v₁ i + ε) - √(v₂ i + ε)) ^ 2 :=
      by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hcoord i).1
    have hmean_low : r ^ 2 * ‖m₁ - m₂‖ ^ 2 ≤ ‖m₁ - m₂‖ ^ 2 := by nlinarith [sq_nonneg ‖m₁ - m₂‖]
    have hsq_low : (r * kp₁) ^ 2 ≤ kp₂ ^ 2 := by rw [mul_pow, hkp₁_sq, hkp₂_sq]; linarith
    exact le_of_sq_le_sq hsq_low (multivariateGaussianKP_nonneg _ _ _ _)
  have hrel_le : |kp₁ - kp₂| / kp₁ ≤ 1 - r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hkp₂_le), div_le_iff₀ hkp₁_pos]; linarith
  have hmax_eq : 1 - r = max (1 - r₁) (1 - r₂) := by
    rcases le_total r₁ r₂ with h | h
    · rw [show r = r₁ from min_eq_left h, max_eq_left (sub_le_sub_left h 1)]
    · rw [show r = r₂ from min_eq_right h, max_eq_right (sub_le_sub_left h 1)]
  exact ⟨hkp₁_pos, hkp₂_le, hrel_le.trans_eq hmax_eq⟩

/-- **Theorem 4.3 / Theorem 7.3 (`thm_stability_kp_ranking_main` /
`thm_stability_kp_ranking_apndx`, `d`-dimensional diagonal case, `main.tex` lines 1109–1112)**:
for any finite nonempty index type `ι`, positive diagonal covariances, and isotropic noise `ε ≥ 0`,
`|kp₁ - kp₂| / kp₁ ≤ max (1 - det(Σ₁ Σ₁'⁻¹)^{|ι|/2 + 1}) (1 - det(Σ₂ Σ₂'⁻¹)^{|ι|/2 + 1})`. -/
theorem thm_stability_kp_multivariate_diagonal_isotropic {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (m₁ m₂ : EuclideanSpace ℝ ι) {v₁ v₂ : ι → ℝ}
    (hv₁ : ∀ i, 0 < v₁ i) (hv₂ : ∀ i, 0 < v₂ i) (hne : m₁ ≠ m₂ ∨ v₁ ≠ v₂)
    {ε : ℝ} (hε : 0 ≤ ε) :
    0 < multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ∧
      multivariateGaussianKP m₁ m₂
          (Matrix.diagonal fun i ↦ v₁ i + ε) (Matrix.diagonal fun i ↦ v₂ i + ε) ≤
        multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ∧
      |multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) -
          multivariateGaussianKP m₁ m₂
            (Matrix.diagonal fun i ↦ v₁ i + ε) (Matrix.diagonal fun i ↦ v₂ i + ε)| /
        multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ≤
        max (1 - (Matrix.diagonal v₁ * (Matrix.diagonal fun i ↦ v₁ i + ε)⁻¹).det ^
            ((Fintype.card ι : ℝ) / 2 + 1))
          (1 - (Matrix.diagonal v₂ * (Matrix.diagonal fun i ↦ v₂ i + ε)⁻¹).det ^
            ((Fintype.card ι : ℝ) / 2 + 1)) := by
  obtain ⟨hpos, hle, hsqrt⟩ :=
    stability_kp_multivariate_diagonal_isotropic_sqrt m₁ m₂ hv₁ hv₂ hne hε
  obtain ⟨hd₁_pos, hd₁_le⟩ := det_diagonal_mul_inv_add_const_pos_le_one hv₁ hε
  obtain ⟨hd₂_pos, hd₂_le⟩ := det_diagonal_mul_inv_add_const_pos_le_one hv₂ hε
  have hcard : (1 / 2 : ℝ) ≤ (Fintype.card ι : ℝ) / 2 + 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    linarith
  exact ⟨hpos, hle, hsqrt.trans (max_le_max
    (one_sub_rpow_half_le_one_sub_rpow_of_le hd₁_pos hd₁_le hcard)
    (one_sub_rpow_half_le_one_sub_rpow_of_le hd₂_pos hd₂_le hcard))⟩

/-- Concrete `Fin d` (`d ≠ 0`) specialization of
`thm_stability_kp_multivariate_diagonal_isotropic` with exponent `(d : ℝ) / 2 + 1`. -/
theorem thm_stability_kp_fin_diagonal_isotropic {d : ℕ} (hd : d ≠ 0)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {v₁ v₂ : Fin d → ℝ}
    (hv₁ : ∀ i, 0 < v₁ i) (hv₂ : ∀ i, 0 < v₂ i) (hne : m₁ ≠ m₂ ∨ v₁ ≠ v₂)
    {ε : ℝ} (hε : 0 ≤ ε) :
    0 < multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ∧
      multivariateGaussianKP m₁ m₂
          (Matrix.diagonal fun i ↦ v₁ i + ε) (Matrix.diagonal fun i ↦ v₂ i + ε) ≤
        multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ∧
      |multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) -
          multivariateGaussianKP m₁ m₂
            (Matrix.diagonal fun i ↦ v₁ i + ε) (Matrix.diagonal fun i ↦ v₂ i + ε)| /
        multivariateGaussianKP m₁ m₂ (Matrix.diagonal v₁) (Matrix.diagonal v₂) ≤
        max (1 - (Matrix.diagonal v₁ * (Matrix.diagonal fun i ↦ v₁ i + ε)⁻¹).det ^
            ((d : ℝ) / 2 + 1))
          (1 - (Matrix.diagonal v₂ * (Matrix.diagonal fun i ↦ v₂ i + ε)⁻¹).det ^
            ((d : ℝ) / 2 + 1)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  simpa only [Fintype.card_fin] using
    thm_stability_kp_multivariate_diagonal_isotropic m₁ m₂ hv₁ hv₂ hne hε

end MultivariateStability

/-! ### 4. General Heterogeneous-Noise Triangle-Inequality Bounds -/

section HeterogeneousTriangleBounds

private lemma abs_toReal_sub_toReal_le_of_quad {a b c d : ℝ≥0∞}
    (hc : c ≠ ⊤) (hd : d ≠ ⊤) (hab : a ≤ c + b + d) (hba : b ≤ c + a + d) :
    |a.toReal - b.toReal| ≤ c.toReal + d.toReal := by
  by_cases ha : a = ⊤
  · have hb : b = ⊤ := by
      by_contra hbn
      exact (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hc, hbn⟩, hd⟩)
        (top_unique (ha ▸ hab))
    simp only [ha, hb, ENNReal.toReal_top, sub_self, abs_zero]; positivity
  · by_cases hb : b = ⊤
    · exact absurd (top_unique (hb ▸ hba))
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hc, ha⟩, hd⟩)
    · have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hc, hb⟩, hd⟩) hab
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hc, hb⟩) hd, ENNReal.toReal_add hc hb] at h1
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hc, ha⟩, hd⟩) hba
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hc, ha⟩) hd, ENNReal.toReal_add hc ha] at h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **General `W_2` triangle-inequality stability**: for any finite measures with finite pairwise
perturbation distances `W_2(μ₁, μ₂) < ∞` and `W_2(ν₁, ν₂) < ∞`,
`|KP(μ₁, ν₁) - KP(μ₂, ν₂)| ≤ W_2(μ₁, μ₂) + W_2(ν₁, ν₂)`. -/
theorem knowledgePersistence_sub_abs_le_wassersteinEDist
    (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hμ : TauCeti.wassersteinEDist 2 μ₁ μ₂ ≠ ⊤)
    (hν : TauCeti.wassersteinEDist 2 ν₁ ν₂ ≠ ⊤) :
    |knowledgePersistence μ₁ ν₁ - knowledgePersistence μ₂ ν₂| ≤
      (TauCeti.wassersteinEDist 2 μ₁ μ₂).toReal + (TauCeti.wassersteinEDist 2 ν₁ ν₂).toReal := by
  rw [knowledgePersistence_def, knowledgePersistence_def]
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hquad (α₁ α₂ β₁ β₂ : Measure ℝ) [IsFiniteMeasure α₂] [IsFiniteMeasure β₁] :
      TauCeti.wassersteinEDist 2 α₁ β₂ ≤
        TauCeti.wassersteinEDist 2 α₁ α₂ + TauCeti.wassersteinEDist 2 α₂ β₁ +
          TauCeti.wassersteinEDist 2 β₁ β₂ :=
    (TauCeti.wassersteinEDist_triangle measurable_edist hp α₁ α₂ β₂).trans
      ((add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist hp α₂ β₁ β₂)).trans_eq
        (add_assoc _ _ _).symm)
  exact abs_toReal_sub_toReal_le_of_quad hμ hν
    ((hquad μ₁ μ₂ ν₂ ν₁).trans_eq (by rw [TauCeti.wassersteinEDist_comm measurable_edist 2 ν₂ ν₁]))
    ((hquad μ₂ μ₁ ν₁ ν₂).trans_eq (by rw [TauCeti.wassersteinEDist_comm measurable_edist 2 μ₂ μ₁]))

/-- Subadditivity of square root on `[0, ∞)` in difference form: `√(v + ε) - √v ≤ √ε`. -/
theorem sqrt_add_sub_sqrt_le {v ε : ℝ} (hv : 0 ≤ v) (hε : 0 ≤ ε) :
    √(v + ε) - √v ≤ √ε := by
  have hsq : √(v + ε) ≤ √v + √ε := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hv, Real.sq_sqrt hε]
    nlinarith [mul_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg ε)]
  linarith

/-- **Additive heterogeneous Gaussian-noise stability bound**: for arbitrary non-negative noise
variances `ε_μ, ε_ν : ℝ≥0`,
`|KP(N(m_μ, v_μ + ε_μ), N(m_ν, v_ν + ε_ν)) - KP(N(m_μ, v_μ), N(m_ν, v_ν))| ≤
  (√(v_μ + ε_μ) - √v_μ) + (√(v_ν + ε_ν) - √v_ν) ≤ √ε_μ + √ε_ν`. -/
theorem knowledgePersistence_gaussianReal_heterogeneous_noise_le (mμ mν : ℝ)
    (vμ vν εμ εν : ℝ≥0) :
    |knowledgePersistence (gaussianReal mμ (vμ + εμ)) (gaussianReal mν (vν + εν)) -
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal mν vν)| ≤
      (√((vμ : ℝ) + εμ) - √(vμ : ℝ)) + (√((vν : ℝ) + εν) - √(vν : ℝ)) ∧
      (√((vμ : ℝ) + εμ) - √(vμ : ℝ)) + (√((vν : ℝ) + εν) - √(vν : ℝ)) ≤
        √(εμ : ℝ) + √(εν : ℝ) := by
  have hw (m : ℝ) (v ε : ℝ≥0) :
      TauCeti.wassersteinEDist 2 (gaussianReal m (v + ε)) (gaussianReal m v) =
        ENNReal.ofReal (√((v : ℝ) + ε) - √(v : ℝ)) := by
    rw [wassersteinEDist_two_gaussianReal, sub_self, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by simp)))]
    simp only [NNReal.coe_add]
  have hμ_eq := hw mμ vμ εμ; have hν_eq := hw mν vν εν
  have htri := knowledgePersistence_sub_abs_le_wassersteinEDist
    (gaussianReal mμ (vμ + εμ)) (gaussianReal mμ vμ)
    (gaussianReal mν (vν + εν)) (gaussianReal mν vν)
    (hμ_eq ▸ ENNReal.ofReal_ne_top) (hν_eq ▸ ENNReal.ofReal_ne_top)
  rw [hμ_eq, hν_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.sqrt_le_sqrt (by simp))),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.sqrt_le_sqrt (by simp)))] at htri
  refine ⟨by simpa only [NNReal.coe_add] using htri, ?_⟩
  exact add_le_add (sqrt_add_sub_sqrt_le (NNReal.coe_nonneg vμ) (NNReal.coe_nonneg εμ))
    (sqrt_add_sub_sqrt_le (NNReal.coe_nonneg vν) (NNReal.coe_nonneg εν))

/-- **Sliced Wasserstein triangle-inequality stability** for `knowledgePersistenceSW p` (`1 ≤ p`)
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem knowledgePersistenceSW_sub_abs_le_sw {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ₁ μ₂ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ : MeasureTheory.sphericalSlicedWassersteinEDist p μ₁ μ₂ ≠ ⊤)
    (hν : MeasureTheory.sphericalSlicedWassersteinEDist p ν₁ ν₂ ≠ ⊤) :
    |knowledgePersistenceSW p μ₁ ν₁ - knowledgePersistenceSW p μ₂ ν₂| ≤
      (MeasureTheory.sphericalSlicedWassersteinEDist p μ₁ μ₂).toReal +
        (MeasureTheory.sphericalSlicedWassersteinEDist p ν₁ ν₂).toReal := by
  rw [knowledgePersistenceSW_def, knowledgePersistenceSW_def]
  have hquad (α₁ α₂ β₁ β₂ : Measure (EuclideanSpace ℝ (Fin 2)))
      [IsProbabilityMeasure α₁] [IsProbabilityMeasure α₂]
      [IsProbabilityMeasure β₁] [IsProbabilityMeasure β₂] :
      MeasureTheory.sphericalSlicedWassersteinEDist p α₁ β₂ ≤
        MeasureTheory.sphericalSlicedWassersteinEDist p α₁ α₂ +
          MeasureTheory.sphericalSlicedWassersteinEDist p α₂ β₁ +
          MeasureTheory.sphericalSlicedWassersteinEDist p β₁ β₂ :=
    (MeasureTheory.sphericalSlicedWassersteinEDist_triangle hp α₁ α₂ β₂).trans
      ((add_le_add le_rfl
        (MeasureTheory.sphericalSlicedWassersteinEDist_triangle hp α₂ β₁ β₂)).trans_eq
        (add_assoc _ _ _).symm)
  exact abs_toReal_sub_toReal_le_of_quad hμ hν
    ((hquad μ₁ μ₂ ν₂ ν₁).trans_eq
      (by rw [MeasureTheory.sphericalSlicedWassersteinEDist_comm p ν₂ ν₁]))
    ((hquad μ₂ μ₁ ν₁ ν₂).trans_eq
      (by rw [MeasureTheory.sphericalSlicedWassersteinEDist_comm p μ₂ μ₁]))

/-- **Planar Sliced Wasserstein stability via ambient `W_p`**: for `1 ≤ p` and finite ambient
perturbation distances `W_p(μ₁, μ₂) < ∞`, `W_p(ν₁, ν₂) < ∞`,
`|KP_{SW}(μ₁, ν₁) - KP_{SW}(μ₂, ν₂)| ≤ W_p(μ₁, μ₂) + W_p(ν₁, ν₂)`. -/
theorem knowledgePersistenceSW_sub_abs_le_wassersteinEDist {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ₁ μ₂ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ : TauCeti.wassersteinEDist p μ₁ μ₂ ≠ ⊤)
    (hν : TauCeti.wassersteinEDist p ν₁ ν₂ ≠ ⊤) :
    |knowledgePersistenceSW p μ₁ ν₁ - knowledgePersistenceSW p μ₂ ν₂| ≤
      (TauCeti.wassersteinEDist p μ₁ μ₂).toReal + (TauCeti.wassersteinEDist p ν₁ ν₂).toReal := by
  have hμ_le := MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist p μ₁ μ₂
  have hν_le := MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist p ν₁ ν₂
  have hsw := knowledgePersistenceSW_sub_abs_le_sw hp μ₁ μ₂ ν₁ ν₂
    (ne_top_of_le_ne_top hμ hμ_le) (ne_top_of_le_ne_top hν hν_le)
  exact hsw.trans (add_le_add (ENNReal.toReal_mono hμ hμ_le) (ENNReal.toReal_mono hν hν_le))

end HeterogeneousTriangleBounds

/-! ### 5. Genuine Gaussian Counterexamples for Unequal Noise Variances
(`README.md#formalization-notes` Item 2) -/

section Counterexamples

private lemma counterexample_bound_eq_seven_eighths :
    max (1 - ((1 : ℝ) / (1 + 3)) ^ (3 / 2 : ℝ)) (1 - ((4 : ℝ) / (4 + 0)) ^ (3 / 2 : ℝ)) =
      7 / 8 := by
  have h14 : (1 : ℝ) / (1 + 3) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hpow : ((1 : ℝ) / (1 + 3)) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [h14, ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (1 : ℝ) - ((4 : ℝ) / (4 + 0)) ^ (3 / 2 : ℝ) = 0 := by norm_num
  rw [hpow, h2]; norm_num

/-- **Counterexample (`README.md#formalization-notes` Item 2, `W_2`)**: for `N(0, 1)` and
`N(1/100, 4)` perturbed by
unequal additive zero-mean Gaussian noise (`ε_μ = 3`, `ε_ν = 0`), `KP` drops from `> 1` to
`1/100`, so both `(kp₁ - kp₂) / kp₁` and `|kp₂ - kp₁| / kp₁` exceed `0.99`, strictly violating
Theorem 4.3's claimed bound `max (1 - (1/4)^{3/2}) (1 - (4/4)^{3/2}) = 7/8 = 0.875`. -/
theorem counterexample_stability_unequal_noise_w2 :
    let μ₁ := gaussianReal 0 1; let ν₁ := gaussianReal (1 / 100) 4
    let μ₂ := corruptedGaussian 0 1 3; let ν₂ := corruptedGaussian (1 / 100) 4 0
    let kp₁ := knowledgePersistence μ₁ ν₁; let kp₂ := knowledgePersistence μ₂ ν₂
    let bound :=
      max (1 - ((1 : ℝ) / (1 + 3)) ^ (3 / 2 : ℝ)) (1 - ((4 : ℝ) / (4 + 0)) ^ (3 / 2 : ℝ))
    bound = 7 / 8 ∧ 99 / 100 < (kp₁ - kp₂) / kp₁ ∧
      bound < (kp₁ - kp₂) / kp₁ ∧ bound < |kp₂ - kp₁| / kp₁ := by
  dsimp only
  set μ₁ := gaussianReal 0 1; set ν₁ := gaussianReal (1 / 100) 4
  set μ₂ := corruptedGaussian 0 1 3; set ν₂ := corruptedGaussian (1 / 100) 4 0
  set kp₁ := knowledgePersistence μ₁ ν₁; set kp₂ := knowledgePersistence μ₂ ν₂
  have hbound : max (1 - ((1 : ℝ) / (1 + 3)) ^ (3 / 2 : ℝ))
      (1 - ((4 : ℝ) / (4 + 0)) ^ (3 / 2 : ℝ)) = 7 / 8 := counterexample_bound_eq_seven_eighths
  have hkp₁_gt : 1 < kp₁ := by
    have heq : kp₁ = √((0 - 1 / 100 : ℝ) ^ 2 + (√(1 : ℝ) - √(4 : ℝ)) ^ 2) :=
      knowledgePersistence_gaussianReal 0 (1 / 100) 1 4
    rw [heq, Real.sqrt_one, show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.lt_sqrt (by norm_num)]
    norm_num
  have hkp₂_eq : kp₂ = 1 / 100 := by
    have hcor : μ₂ = gaussianReal 0 4 ∧ ν₂ = gaussianReal (1 / 100) 4 := by
      simp only [μ₂, ν₂, corruptedGaussian_def]; norm_num
    have heq : kp₂ = √((0 - 1 / 100 : ℝ) ^ 2 + (√(4 : ℝ) - √(4 : ℝ)) ^ 2) := by
      rw [show kp₂ = knowledgePersistence μ₂ ν₂ from rfl, hcor.1, hcor.2]
      simpa using knowledgePersistence_gaussianReal 0 (1 / 100) 4 4
    rw [heq, sub_self, zero_pow two_ne_zero, add_zero,
      show (0 - 1 / 100 : ℝ) ^ 2 = (1 / 100 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hgt_99 : 99 / 100 < (kp₁ - kp₂) / kp₁ := by
    rw [hkp₂_eq, lt_div_iff₀ (by linarith)]; linarith
  have hgt_bound : max (1 - ((1 : ℝ) / (1 + 3)) ^ (3 / 2 : ℝ))
      (1 - ((4 : ℝ) / (4 + 0)) ^ (3 / 2 : ℝ)) < (kp₁ - kp₂) / kp₁ := by linarith
  have habs : |kp₂ - kp₁| = kp₁ - kp₂ := by rw [abs_of_neg (by linarith)]; ring
  exact ⟨hbound, hgt_99, hgt_bound, by rwa [habs]⟩

/-- **Counterexample (`README.md#formalization-notes` Item 2, `W_1`)**: even under the
`1`-Wasserstein metric
(referenced via Kantorovich duality in `main.tex`, lines 1091–1099), adding unequal zero-mean
Gaussian noise (`ε_μ = 3`, `ε_ν = 0`) to `N(0, 1)` and `N(1/1000, 4)` produces a relative `W_1`
drop strictly exceeding `7 / 8 = 0.875`. -/
theorem counterexample_stability_unequal_noise_w1 :
    let μ₁ := gaussianReal 0 1; let ν₁ := gaussianReal (1 / 1000) 4
    let μ₂ := corruptedGaussian 0 1 3; let ν₂ := corruptedGaussian (1 / 1000) 4 0
    let w1₁ := (TauCeti.wassersteinEDist 1 μ₁ ν₁).toReal
    let w1₂ := (TauCeti.wassersteinEDist 1 μ₂ ν₂).toReal
    let bound :=
      max (1 - ((1 : ℝ) / (1 + 3)) ^ (3 / 2 : ℝ)) (1 - ((4 : ℝ) / (4 + 0)) ^ (3 / 2 : ℝ))
    bound = 7 / 8 ∧ bound < (w1₁ - w1₂) / w1₁ ∧ bound < |w1₁ - w1₂| / w1₁ := by
  dsimp only
  set μ₁ := gaussianReal 0 1; set ν₁ := gaussianReal (1 / 1000) 4
  set μ₂ := corruptedGaussian 0 1 3; set ν₂ := corruptedGaussian (1 / 1000) 4 0
  set w1₁ := (TauCeti.wassersteinEDist 1 μ₁ ν₁).toReal
  set w1₂ := (TauCeti.wassersteinEDist 1 μ₂ ν₂).toReal
  have hbound : max (1 - ((1 : ℝ) / (1 + 3)) ^ (3 / 2 : ℝ))
      (1 - ((4 : ℝ) / (4 + 0)) ^ (3 / 2 : ℝ)) = 7 / 8 := counterexample_bound_eq_seven_eighths
  have hw1₂_eq : w1₂ = 1 / 1000 := by
    have hμ₂ : μ₂ = gaussianReal 0 4 := by simp [μ₂, corruptedGaussian_def]; norm_num
    have hν₂ : ν₂ = (gaussianReal 0 4).map (· + (1 / 1000 : ℝ)) := by
      simp [ν₂, corruptedGaussian_def, gaussianReal_map_add_const]
    rw [show w1₂ = (TauCeti.wassersteinEDist 1 μ₂ ν₂).toReal from rfl, hμ₂, hν₂,
      MeasureTheory.wassersteinEDist_map_add_const le_rfl (gaussianReal 0 4) (1 / 1000 : ℝ),
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num
  have hw1₁_ne_top : TauCeti.wassersteinEDist 1 μ₁ ν₁ ≠ ⊤ := by
    let π := μ₁.prod ν₁
    have hπ : TauCeti.IsCoupling π μ₁ ν₁ := ⟨Measure.fst_prod, Measure.snd_prod⟩
    have hfst := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).comp_measurePreserving
      hπ.measurePreserving_fst
    have hsnd := (memLp_id_gaussianReal (μ := 1 / 1000) (v := 4) 1).comp_measurePreserving
      hπ.measurePreserving_snd
    have hle : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π ≤
        eLpNorm (fun z : ℝ × ℝ ↦ z.1 - z.2) 1 π :=
      eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun z ↦ by
        rw [eNorm_eq_self, edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs]
    exact ne_top_of_le_ne_top (hle.trans_lt (hfst.sub hsnd).eLpNorm_lt_top).ne
      (TauCeti.wassersteinEDist_le hπ 1)
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ |x|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  have hkr : ENNReal.ofReal (∫ x, |x| ∂ν₁ - ∫ x, |x| ∂μ₁) ≤ TauCeti.wassersteinEDist 1 μ₁ ν₁ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 μ₁ ν₁]
    exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
      (TauCeti.Probability.integrable_abs_gaussianReal _ _)
      (TauCeti.Probability.integrable_abs_gaussianReal _ _)
  have h_diff_le : ∫ x, |x| ∂ν₁ - ∫ x, |x| ∂μ₁ ≤ w1₁ := by
    by_cases hnn : 0 ≤ ∫ x, |x| ∂ν₁ - ∫ x, |x| ∂μ₁
    · simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hw1₁_ne_top hkr
    · exact (not_le.mp hnn).le.trans ENNReal.toReal_nonneg
  have hint_μ₁_eval : ∫ x, |x| ∂μ₁ = √(2 / Real.pi) := by
    simpa [μ₁] using TauCeti.Probability.integral_abs_gaussianReal 1
  have hint_ν₁_low : 2 * √(2 / Real.pi) - 1 / 1000 ≤ ∫ x, |x| ∂ν₁ := by
    have hmap : ν₁ = (gaussianReal 0 4).map (· + (1 / 1000 : ℝ)) := by
      simp [ν₁, gaussianReal_map_add_const]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hint_shift : Integrable (fun x : ℝ ↦ |x| - 1 / 1000) (gaussianReal 0 4) :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 4).sub (integrable_const _)
    have hint_orig : Integrable (fun x : ℝ ↦ |x + 1 / 1000|) (gaussianReal 0 4) := by
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 4).add
        (integrable_const (1 / 1000 : ℝ))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_add_le x (1 / 1000)).trans (by simp [abs_of_nonneg])
    have hmono :
        ∫ x, (|x| - 1 / 1000) ∂gaussianReal 0 4 ≤ ∫ x, |x + 1 / 1000| ∂gaussianReal 0 4 := by
      refine integral_mono hint_shift hint_orig fun x ↦ ?_
      have htri : |x| ≤ |x + 1 / 1000| + |-(1 / 1000 : ℝ)| := by
        simpa [add_assoc] using abs_add_le (x + 1 / 1000) (-(1 / 1000))
      rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000)] at htri; linarith
    rw [integral_sub (TauCeti.Probability.integrable_abs_gaussianReal 0 4) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      TauCeti.Probability.integral_abs_gaussianReal 4] at hmono
    have hsqrt8 : √(2 * ((4 : ℝ≥0) : ℝ) / Real.pi) = 2 * √(2 / Real.pi) := by
      rw [show (2 * ((4 : ℝ≥0) : ℝ) / Real.pi) = (2 : ℝ) ^ 2 * (2 / Real.pi) by norm_num; ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith [hsqrt8]
  have hsqrt_pi : 7 / 10 < √(2 / Real.pi) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have hw1₁_low : 699 / 1000 < w1₁ := by linarith
  have hfrac : 7 / 8 < (w1₁ - w1₂) / w1₁ := by
    rw [hw1₂_eq, lt_div_iff₀ (by linarith)]; linarith
  have habs_eq : |w1₁ - w1₂| = w1₁ - w1₂ := abs_of_nonneg (by linarith)
  exact ⟨hbound, hbound ▸ hfrac, by rwa [habs_eq, hbound]⟩

end Counterexamples

/-! ### 6. Proof-Sketch Breakdown and Joint Intended-Domain Non-Vacuity Witness -/

section ProofSketchAndNonVacuity

/-- **Proof-sketch differential breakdown (`main.tex`, line 1104)**: the compiled sketch writes
`dμ₁(x) = det(diag(-μ₁ Σ_{μ₁}⁻¹ (x - m_{μ₁}))) dx`. In 1D, that determinant factor is in fact
the *derivative* `(gaussianPDFReal m v)'(x)` (not the probability density `gaussianPDFReal m v x`),
so it vanishes at `x = m` (`= 0 ≠ gaussianPDFReal m v m`) and is strictly negative for all `x > m`
(`< 0 < gaussianPDFReal m v x`). -/
theorem proof_sketch_diag_grad_ne_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    let sketchFactor : ℝ → ℝ := fun x ↦
      (Matrix.diagonal fun _ : Fin 1 ↦ -gaussianPDFReal m v x * (v : ℝ)⁻¹ * (x - m)).det
    (∀ x, HasDerivAt (gaussianPDFReal m v) (sketchFactor x) x) ∧
      sketchFactor m = 0 ∧ 0 < gaussianPDFReal m v m ∧ sketchFactor m ≠ gaussianPDFReal m v m ∧
      (∀ x, m < x → sketchFactor x < 0 ∧ 0 < gaussianPDFReal m v x ∧
        sketchFactor x ≠ gaussianPDFReal m v x) := by
  dsimp only
  set sketchFactor : ℝ → ℝ := fun x ↦
    (Matrix.diagonal fun _ : Fin 1 ↦ -gaussianPDFReal m v x * (v : ℝ)⁻¹ * (x - m)).det
  have hdet (x : ℝ) : sketchFactor x = -(x - m) / (v : ℝ) * gaussianPDFReal m v x := by
    simp only [sketchFactor, Matrix.det_diagonal, Fin.prod_univ_one]; ring
  have hderiv (x : ℝ) : HasDerivAt (gaussianPDFReal m v) (sketchFactor x) x := by
    rw [hdet x]; exact TauCeti.Probability.hasDerivAt_gaussianPDFReal m v x
  have hm_zero : sketchFactor m = 0 := by simp [hdet m]
  have hpdf_pos (x : ℝ) : 0 < gaussianPDFReal m v x := gaussianPDFReal_pos m v x hv
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine ⟨hderiv, hm_zero, hpdf_pos m, ?_, fun x hx ↦ ?_⟩
  · change sketchFactor m ≠ gaussianPDFReal m v m; rw [hm_zero]; exact (hpdf_pos m).ne
  · have hneg : sketchFactor x < 0 := by
      rw [hdet x]; exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hv_pos)
        (hpdf_pos x)
    exact ⟨hneg, hpdf_pos x, (hneg.trans (hpdf_pos x)).ne⟩

/-- **Joint intended-domain non-vacuity witness**: for `m_μ = 3 > m_ν = 1 > m_ν' = 0`,
`v_μ = 1 > 0`, `v_ν = 4 > 0`, and isotropic noise `ε = 1`, all stability hypotheses, strict
relative contraction (`< rhsSqrt < rhs < 1`), and Lemma 4.1 (`lm_corr_kp_perm_lower`) hold
simultaneously on a genuine KGE score separation instance. -/
theorem stability_nonvacuity_witness :
    let μ := gaussianReal 3 1; let ν := gaussianReal 1 4; let ν' := gaussianReal 0 4
    let μCorr := corruptedGaussian 3 1 1; let νCorr := corruptedGaussian 1 4 1
    let kp₁ := knowledgePersistence μ ν; let kp₂ := knowledgePersistence μCorr νCorr
    let rhsSqrt :=
      max (1 - ((1 : ℝ) / (1 + 1)) ^ (1 / 2 : ℝ)) (1 - ((4 : ℝ) / (4 + 1)) ^ (1 / 2 : ℝ))
    let rhs :=
      max (1 - ((1 : ℝ) * (1 + 1 : ℝ)⁻¹) ^ (3 / 2 : ℝ))
        (1 - ((4 : ℝ) * (4 + 1 : ℝ)⁻¹) ^ (3 / 2 : ℝ))
    (1 : ℝ) < 3 ∧ (0 : ℝ≥0) < 1 ∧ (0 : ℝ≥0) < 4 ∧ 0 < kp₁ ∧ kp₂ < kp₁ ∧
      (kp₁ - kp₂) / kp₁ < rhsSqrt ∧ rhsSqrt < rhs ∧ rhs < 1 ∧
      knowledgePersistence μ ν < knowledgePersistence μ ν' ∧ perm μ ν' < perm μ ν := by
  dsimp only
  set μ := gaussianReal 3 1; set ν := gaussianReal 1 4; set ν' := gaussianReal 0 4
  set μCorr := corruptedGaussian 3 1 1; set νCorr := corruptedGaussian 1 4 1
  set kp₁ := knowledgePersistence μ ν; set kp₂ := knowledgePersistence μCorr νCorr
  set rhsSqrt :=
    max (1 - ((1 : ℝ) / (1 + 1)) ^ (1 / 2 : ℝ)) (1 - ((4 : ℝ) / (4 + 1)) ^ (1 / 2 : ℝ))
  have hkp₁_eq : kp₁ = √5 := by
    have heq : kp₁ = √((3 - 1 : ℝ) ^ 2 + (√((1 : ℝ≥0) : ℝ) - √((4 : ℝ≥0) : ℝ)) ^ 2) :=
      knowledgePersistence_gaussianReal 3 1 1 4
    rw [heq, NNReal.coe_one, Real.sqrt_one, show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hkp₂_eq : kp₂ = √(4 + (√2 - √5) ^ 2) := by
    have heq :
        kp₂ = √((3 - 1 : ℝ) ^ 2 + (√(((1 + 1 : ℝ≥0) : ℝ)) - √(((4 + 1 : ℝ≥0) : ℝ))) ^ 2) :=
      knowledgePersistence_gaussianReal 3 1 (1 + 1) (4 + 1)
    rw [heq]; norm_num
  have hkp₁_pos : 0 < kp₁ := by rw [hkp₁_eq]; positivity
  have hs2_lt_hs5 : √2 < √5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiff_lt_one : (√2 - √5) ^ 2 < 1 := by
    have hs10 : (3 : ℝ) < √10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hprod : √2 * √5 = √10 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hkp₂_lt_kp₁ : kp₂ < kp₁ := by
    rw [hkp₂_eq, hkp₁_eq]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hkp₂_gt_two : 2 < kp₂ := by
    rw [hkp₂_eq, Real.lt_sqrt (by norm_num)]
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs2_lt_hs5.ne)]
  have hrhsSqrt_eq : rhsSqrt = 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    have h45 : ((1 : ℝ) / 2) ^ (1 / 2 : ℝ) ≤ ((4 : ℝ) / (4 + 1)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    simp only [rhsSqrt, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num]
    exact max_eq_left (sub_le_sub_left h45 1)
  have hhalf_lt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < kp₂ / kp₁ := by
    rw [← Real.sqrt_eq_rpow]
    have hdiv : √(1 / 2 : ℝ) < 2 / kp₁ := by
      rw [hkp₁_eq]; refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact hdiv.trans (div_lt_div_of_pos_right hkp₂_gt_two hkp₁_pos)
  have hstrict_sqrt : (kp₁ - kp₂) / kp₁ < rhsSqrt := by
    rw [hrhsSqrt_eq, sub_div, div_self hkp₁_pos.ne']; linarith
  have hrhsSqrt_lt_rhs : rhsSqrt < max (1 - ((1 : ℝ) * (1 + 1 : ℝ)⁻¹) ^ (3 / 2 : ℝ))
      (1 - ((4 : ℝ) * (4 + 1 : ℝ)⁻¹) ^ (3 / 2 : ℝ)) := by
    have hpow := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 3 / 2)
    have h1 : 1 - ((1 : ℝ) / 2) ^ (1 / 2 : ℝ) < 1 - ((1 : ℝ) * (1 + 1 : ℝ)⁻¹) ^ (3 / 2 : ℝ) := by
      rw [show (1 : ℝ) * (1 + 1 : ℝ)⁻¹ = 1 / 2 by norm_num]; linarith
    exact (hrhsSqrt_eq ▸ h1).trans_le (le_max_left _ _)
  have hrhs_lt_one : max (1 - ((1 : ℝ) * (1 + 1 : ℝ)⁻¹) ^ (3 / 2 : ℝ))
      (1 - ((4 : ℝ) * (4 + 1 : ℝ)⁻¹) ^ (3 / 2 : ℝ)) < 1 := max_lt
    (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 * (1 + 1)⁻¹) (3 / 2 : ℝ)])
    (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4 * (4 + 1)⁻¹) (3 / 2 : ℝ)])
  have hcorr := (lm_corr_kp_perm_lower 3 (vμ := 1) (vν := 4) (by norm_num)
    (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 3)).1
  have hperm_lt : perm μ ν' < perm μ ν :=
    strictMono_perm_mean_neg 3 (vμ := 1) (vν := 4) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  exact ⟨by norm_num, by norm_num, by norm_num, hkp₁_pos, hkp₂_lt_kp₁, hstrict_sqrt,
    hrhsSqrt_lt_rhs, hrhs_lt_one, hcorr.mpr hperm_lt, hperm_lt⟩

end ProofSketchAndNonVacuity

end Papers.arxiv_2301_12929
