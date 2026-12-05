module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, "Enhanced Fractional Fourier
   Transform (FRFT) scheme based on closed Newton-Cotes rules", arXiv:2311.16379,
   https://arxiv.org/abs/2311.16379. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.Distributions.MultivariateAsymmetricLaplace
public import PaperLib.Probability.LevyProcess.TemperedStable
public import Papers.arxiv_2311_16379.VarianceGammaBessel
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Variance-Gamma Carrier, Densities (`eq:l01`–`eq:l051`), and Fourier Inversion (`eq:l02`)

Section 4.1 of `Enhanced_FRFT.tex` (lines 544–610):
1. Five-parameter `VG(μ, δ, σ, α, θ)` carrier (`VGParams`, canonical 1D GAL measure on
   `EuclideanSpace ℝ (Fin 1)`), Table 2 parameter admissibility (`table2VG`, `table2VGStar`).
2. Density representations `eq:l01`, exponent completion (`L554`), `eq:l03`, Bessel-`K` formula
   `eq:l05` (with Basset-integral bridge to `VarianceGammaBessel`), and 1D GAL PDF bridge.
3. Closed form `eq:l051` for `f(μ)` when `1 / 2 < α`.
4. Characteristic function `eq:l02`, MCC Lévy–Khintchine bridge (`TemperedStable`), and Bochner
   Fourier inversion (`charFunDensity_vgMeasure_eq_vgDensityBessel`).

## Main declarations

* `Papers.arxiv_2311_16379.VGParams`, `Papers.arxiv_2311_16379.vgMeasure`,
  `Papers.arxiv_2311_16379.vgGALCov_posDef`, `Papers.arxiv_2311_16379.table2VG`,
  `Papers.arxiv_2311_16379.table2VGStar`.
* `Papers.arxiv_2311_16379.vg_exponent_completion`,
  `Papers.arxiv_2311_16379.vg_integral_eq_l03`,
  `Papers.arxiv_2311_16379.vg_integral_eq_besselK_formula`,
  `Papers.arxiv_2311_16379.vg_besselK_eq_bassetIntegral`,
  `Papers.arxiv_2311_16379.vg_pdf_eq_gal_pdf`,
  `Papers.arxiv_2311_16379.vgMeasure_eq_withDensity`.
* `Papers.arxiv_2311_16379.vgDensityAtMu`, `Papers.arxiv_2311_16379.vg_pdf_at_mu`.
* `Papers.arxiv_2311_16379.vg_charFun_eq`,
  `Papers.arxiv_2311_16379.vg_charFun_eq_pureJumpCharFun_vgLevyMeasure_mcc`,
  `Papers.arxiv_2311_16379.integrable_charFun_vgMeasure`,
  `Papers.arxiv_2311_16379.vgMeasure_eq_withDensity_charFunDensity`,
  `Papers.arxiv_2311_16379.charFunDensity_vgMeasure_eq_inversion`,
  `Papers.arxiv_2311_16379.charFunDensity_vgMeasure_eq_vgDensityBessel`.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2311_16379

/-! ### 1. VG Parameters and Canonical 1D GAL Carrier (`L545–548`) -/

/-- Five-parameter Variance-Gamma specification `(μ, δ, σ, α, θ)` (`Enhanced_FRFT.tex:547`). -/
@[ext]
structure VGParams where
  /-- Location parameter `μ`. -/
  μ : ℝ
  /-- Drift/symmetry parameter `δ`. -/
  δ : ℝ
  /-- Volatility parameter `σ`. -/
  σ : ℝ
  /-- Gamma subordinator shape parameter `α`. -/
  α : ℝ
  /-- Gamma subordinator scale parameter `θ`. -/
  θ : ℝ

/-- Admissibility predicate for `VGParams`: `0 < σ`, `0 < α`, and `0 < θ`. -/
def VGParams.IsValid (p : VGParams) : Prop := 0 < p.σ ∧ 0 < p.α ∧ 0 < p.θ

/-- Unfolding formula for `VGParams.IsValid`. -/
@[simp, grind =]
theorem VGParams.isValid_iff (p : VGParams) : p.IsValid ↔ 0 < p.σ ∧ 0 < p.α ∧ 0 < p.θ := by rfl

/-- Canonical 1D GAL mean vector `WithLp.toLp 2 ![p.δ * p.θ]` on `EuclideanSpace ℝ (Fin 1)`. -/
def vgGALMean (p : VGParams) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![p.δ * p.θ]

/-- Unfolding formula for `vgGALMean`. -/
theorem vgGALMean_def (p : VGParams) : vgGALMean p = WithLp.toLp 2 ![p.δ * p.θ] := by rfl

/-- Canonical 1D GAL covariance matrix `Matrix.of ![![p.θ * p.σ ^ 2]]`. -/
def vgGALCov (p : VGParams) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![p.θ * p.σ ^ 2]]

/-- Unfolding formula for `vgGALCov`. -/
theorem vgGALCov_def (p : VGParams) : vgGALCov p = Matrix.of ![![p.θ * p.σ ^ 2]] := by rfl

/-- Canonical Variance-Gamma measure on `ℝ`: pushforward of 1D `GAL` by `x ↦ p.μ + x 0`. -/
def vgMeasure (p : VGParams) : Measure ℝ :=
  (multivariateGenAsymmetricLaplaceMeasure (vgGALMean p) (vgGALCov p) p.α).map
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ p.μ + x 0)

/-- Unfolding formula for `vgMeasure`. -/
theorem vgMeasure_def (p : VGParams) :
    vgMeasure p = (multivariateGenAsymmetricLaplaceMeasure (vgGALMean p) (vgGALCov p) p.α).map
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ p.μ + x 0) := by
  rfl

/-- The 1×1 GAL covariance matrix `vgGALCov p` is positive definite when `p.IsValid`. -/
theorem vgGALCov_posDef {p : VGParams} (hp : p.IsValid) : (vgGALCov p).PosDef := by
  have hσ := hp.1; have hθ := hp.2.2
  have hd : vgGALCov p = Matrix.diagonal (fun _ : Fin 1 ↦ p.θ * p.σ ^ 2) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hd, Matrix.posDef_diagonal_iff]
  intro _; positivity

/-- `vgMeasure p` is a probability measure whenever `p.IsValid`. -/
theorem isProbabilityMeasure_vgMeasure {p : VGParams} (hp : p.IsValid) :
    IsProbabilityMeasure (vgMeasure p) := by
  have := isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure
    (vgGALMean p) (vgGALCov_posDef hp).posSemidef hp.2.1
  rw [vgMeasure_def]
  infer_instance

/-- Estimated `VG` parameters from row 1 of Table 2 (`Enhanced_FRFT.tex:594`). -/
def table2VG : VGParams :=
  ⟨0.08476896, -0.0577418, 1.02948292, 0.88450029, 0.93779517⟩

/-- Unfolding formula for `table2VG`. -/
theorem table2VG_def :
    table2VG = ⟨0.08476896, -0.0577418, 1.02948292, 0.88450029, 0.93779517⟩ := by rfl

/-- Estimated `VG*` risk-neutral parameters from row 2 of Table 2 (`Enhanced_FRFT.tex:595`). -/
def table2VGStar : VGParams :=
  ⟨0.11998901, -0.0343164, 0.10294829, 2.54736083, 0.98780338⟩

/-- Unfolding formula for `table2VGStar`. -/
theorem table2VGStar_def :
    table2VGStar = ⟨0.11998901, -0.0343164, 0.10294829, 2.54736083, 0.98780338⟩ := by rfl

/-- Non-vacuity: `table2VG` is admissible and `vgMeasure table2VG` is a probability measure. -/
theorem table2VG_isValid : table2VG.IsValid := by norm_num [table2VG]

/-- Non-vacuity: `table2VGStar` is admissible. -/
theorem table2VGStar_isValid : table2VGStar.IsValid := by norm_num [table2VGStar]

/-- `vgMeasure table2VG` is a probability measure. -/
theorem table2VG_isProbabilityMeasure : IsProbabilityMeasure (vgMeasure table2VG) :=
  isProbabilityMeasure_vgMeasure table2VG_isValid

/-- `vgMeasure table2VGStar` is a probability measure. -/
theorem table2VGStar_isProbabilityMeasure : IsProbabilityMeasure (vgMeasure table2VGStar) :=
  isProbabilityMeasure_vgMeasure table2VGStar_isValid

/-! ### 2. VG Density `eq:l01`, `eq:l03`, `eq:l05`, and 1D GAL Bridge (`L549–576`) -/

/-- Gamma-normal mixing integrand in `eq:l01` (`Enhanced_FRFT.tex:549`). -/
def vgMixingIntegrand (p : VGParams) (y ν : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * ν))⁻¹ *
    Real.exp (-((y - p.μ - p.δ * ν) ^ 2) / (2 * ν * p.σ ^ 2)) *
    ν ^ (p.α - 1) * Real.exp (-(ν / p.θ))

/-- Unfolding formula for `vgMixingIntegrand`. -/
theorem vgMixingIntegrand_def (p : VGParams) (y ν : ℝ) :
    vgMixingIntegrand p y ν =
      (Real.sqrt (2 * Real.pi * ν))⁻¹ *
        Real.exp (-((y - p.μ - p.δ * ν) ^ 2) / (2 * ν * p.σ ^ 2)) *
        ν ^ (p.α - 1) * Real.exp (-(ν / p.θ)) := by rfl

/-- Integral representation `eq:l01` of the Variance-Gamma PDF (`Enhanced_FRFT.tex:549`). -/
def vgDensityIntegral (p : VGParams) (y : ℝ) : ℝ :=
  (p.σ * Real.Gamma p.α * p.θ ^ p.α)⁻¹ * ∫ ν in Ioi (0 : ℝ), vgMixingIntegrand p y ν

/-- Unfolding formula for `vgDensityIntegral`. -/
theorem vgDensityIntegral_def (p : VGParams) (y : ℝ) :
    vgDensityIntegral p y =
      (p.σ * Real.Gamma p.α * p.θ ^ p.α)⁻¹ * ∫ ν in Ioi (0 : ℝ), vgMixingIntegrand p y ν := by
  rfl

/-- Bessel-`K` closed form `eq:l05` of the Variance-Gamma PDF (`Enhanced_FRFT.tex:574`). -/
def vgDensityBessel (p : VGParams) (y : ℝ) : ℝ :=
  2 * Real.exp (p.δ * ((y - p.μ) / p.σ ^ 2)) /
      (Real.sqrt (2 * Real.pi) * p.σ * Real.Gamma p.α * p.θ ^ p.α) *
    (|y - p.μ| / Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)) ^ (p.α - 1 / 2) *
    Real.besselK (-p.α + 1 / 2)
      (Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2)

/-- Unfolding formula for `vgDensityBessel`. -/
theorem vgDensityBessel_def (p : VGParams) (y : ℝ) :
    vgDensityBessel p y =
      2 * Real.exp (p.δ * ((y - p.μ) / p.σ ^ 2)) /
          (Real.sqrt (2 * Real.pi) * p.σ * Real.Gamma p.α * p.θ ^ p.α) *
        (|y - p.μ| / Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)) ^ (p.α - 1 / 2) *
        Real.besselK (-p.α + 1 / 2)
          (Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2) := by
  rfl

/-- **Exponent completion identity (`Enhanced_FRFT.tex:554`)**. -/
theorem vg_exponent_completion (y μ δ σ θ ν : ℝ) (hσ : σ ≠ 0) (hθ : θ ≠ 0) (hν : ν ≠ 0) :
    -((y - μ - δ * ν) ^ 2) / (2 * ν * σ ^ 2) - ν / θ =
      δ * ((y - μ) / σ ^ 2) - 1 / (2 * σ ^ 2) * (δ ^ 2 + 2 * σ ^ 2 / θ) * ν -
        ((y - μ) / σ) ^ 2 * (1 / (2 * ν)) := by
  field_simp; ring

/-- **Equation `eq:l03` (`Enhanced_FRFT.tex:559`)**: completed-exponent integral representation. -/
theorem vg_integral_eq_l03 (p : VGParams) (hp : p.IsValid) (y : ℝ) :
    vgDensityIntegral p y =
      Real.exp (p.δ * ((y - p.μ) / p.σ ^ 2)) /
          (Real.sqrt (2 * Real.pi) * p.σ * Real.Gamma p.α * p.θ ^ p.α) *
        ∫ ν in Ioi (0 : ℝ),
          Real.exp (-(1 / (2 * p.σ ^ 2) * (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * ν) -
              ((y - p.μ) / p.σ) ^ 2 * (1 / (2 * ν))) *
            ν ^ (p.α - 3 / 2) := by
  have hσ := hp.1; have hθ := hp.2.2
  rw [vgDensityIntegral_def]
  have hcongr : ∫ ν in Ioi (0 : ℝ), vgMixingIntegrand p y ν =
      (Real.exp (p.δ * ((y - p.μ) / p.σ ^ 2)) / Real.sqrt (2 * Real.pi)) *
        ∫ ν in Ioi (0 : ℝ),
          Real.exp (-(1 / (2 * p.σ ^ 2) * (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * ν) -
              ((y - p.μ) / p.σ) ^ 2 * (1 / (2 * ν))) *
            ν ^ (p.α - 3 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ν (hν : 0 < ν) ↦ ?_
    rw [vgMixingIntegrand_def, Real.sqrt_mul (by positivity), mul_inv,
      show (Real.sqrt ν)⁻¹ = ν ^ (-(1 / 2 : ℝ)) by rw [Real.sqrt_eq_rpow, Real.rpow_neg hν.le]]
    have hpow : ν ^ (-(1 / 2 : ℝ)) * ν ^ (p.α - 1) = ν ^ (p.α - 3 / 2) := by
      rw [← Real.rpow_add hν]; congr 1; ring
    have hexp : Real.exp (-((y - p.μ - p.δ * ν) ^ 2) / (2 * ν * p.σ ^ 2)) *
        Real.exp (-(ν / p.θ)) =
        Real.exp (p.δ * ((y - p.μ) / p.σ ^ 2)) *
          Real.exp (-(1 / (2 * p.σ ^ 2) * (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * ν) -
            ((y - p.μ) / p.σ) ^ 2 * (1 / (2 * ν))) := by
      rw [← Real.exp_add, ← Real.exp_add,
        show -((y - p.μ - p.δ * ν) ^ 2) / (2 * ν * p.σ ^ 2) + -(ν / p.θ) =
          -((y - p.μ - p.δ * ν) ^ 2) / (2 * ν * p.σ ^ 2) - ν / p.θ by ring,
        vg_exponent_completion y p.μ p.δ p.σ p.θ ν hσ.ne' hθ.ne' hν.ne']
      congr 1; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * ν ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((y - p.μ - p.δ * ν) ^ 2) / (2 * ν * p.σ ^ 2)) *
          ν ^ (p.α - 1) * Real.exp (-(ν / p.θ))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((y - p.μ - p.δ * ν) ^ 2) / (2 * ν * p.σ ^ 2)) * Real.exp (-(ν / p.θ))) *
            (ν ^ (-(1 / 2 : ℝ)) * ν ^ (p.α - 1)) := by ring
      _ = _ := by rw [hexp, hpow]; ring
  rw [hcongr]; ring

/-- **Bessel-`K` formula (`eq:l01` = `eq:l03` = `eq:l05`, `Enhanced_FRFT.tex:574`)** for
`y ≠ p.μ`. -/
theorem vg_integral_eq_besselK_formula {p : VGParams} (hp : p.IsValid) {y : ℝ} (hy : y ≠ p.μ) :
    vgDensityIntegral p y = vgDensityBessel p y := by
  have hσ := hp.1; have hθ := hp.2.2
  set w : ℝ := Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)
  have hw2 : w ^ 2 = p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ := Real.sq_sqrt (by positivity)
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hy0 : 0 < |y - p.μ| := abs_pos.mpr (sub_ne_zero.mpr hy)
  set c : ℝ := |y - p.μ| / w
  have hc : 0 < c := div_pos hy0 hw
  set z : ℝ := w * |y - p.μ| / p.σ ^ 2
  have hz : 0 < z := by positivity
  have hsub := integral_comp_mul_left_Ioi' (fun ν : ℝ ↦
    Real.exp (-(1 / (2 * p.σ ^ 2) * (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * ν) -
      ((y - p.μ) / p.σ) ^ 2 * (1 / (2 * ν))) * ν ^ (p.α - 3 / 2)) 0 hc
  rw [mul_zero, smul_eq_mul] at hsub
  have hint_eq : ∫ ν in Ioi (0 : ℝ),
      Real.exp (-(1 / (2 * p.σ ^ 2) * (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * ν) -
        ((y - p.μ) / p.σ) ^ 2 * (1 / (2 * ν))) * ν ^ (p.α - 3 / 2) =
      c ^ (p.α - 1 / 2) * (2 * Real.besselK (-p.α + 1 / 2) z) := by
    rw [show -p.α + 1 / 2 = -(p.α - 1 / 2) by ring, Real.besselK_neg_left,
      Real.besselK_eq_basset_integral (p.α - 1 / 2) hz]
    rw [show c ^ (p.α - 1 / 2) * (2 * ((1 / 2) *
        ∫ u in Ioi (0 : ℝ), u ^ (p.α - 1 / 2 - 1) * Real.exp (-(z / 2) * (u + u⁻¹)))) =
        c ^ (p.α - 1 / 2) *
          ∫ u in Ioi (0 : ℝ), u ^ (p.α - 1 / 2 - 1) * Real.exp (-(z / 2) * (u + u⁻¹)) by ring,
      ← hsub, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hexp : -(1 / (2 * p.σ ^ 2) * (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * (c * u)) -
        ((y - p.μ) / p.σ) ^ 2 * (1 / (2 * (c * u))) = -(z / 2) * (u + u⁻¹) := by
      have hy2 : (y - p.μ) ^ 2 = |y - p.μ| ^ 2 := (sq_abs (y - p.μ)).symm
      rw [← hw2, div_pow, hy2]; dsimp only [c, z]
      field_simp [hw.ne', hy0.ne', hσ.ne', hu.ne']; ring
    have hpow : (c * u) ^ (p.α - 3 / 2) = c ^ (p.α - 3 / 2) * u ^ (p.α - 1 / 2 - 1) := by
      rw [Real.mul_rpow hc.le hu.le, show p.α - 3 / 2 = p.α - 1 / 2 - 1 by ring]
    have hc_pow : c * c ^ (p.α - 3 / 2) = c ^ (p.α - 1 / 2) := by
      nth_rw 1 [← Real.rpow_one c]; rw [← Real.rpow_add hc]; congr 1; ring
    rw [hexp, hpow]
    linear_combination (u ^ (p.α - 1 / 2 - 1) * Real.exp (-(z / 2) * (u + u⁻¹))) * hc_pow
  rw [vg_integral_eq_l03 p hp y, hint_eq, vgDensityBessel_def]; dsimp only [c, z, w]; ring

/-- **Basset integral bridge (`eq:l04`–`eq:l05`)**: at `y ≠ p.μ`, the Bessel factor in `eq:l05`
equals `bassetIntegral (-p.α + 1 / 2)` evaluated at its positive real argument. -/
theorem vg_besselK_eq_bassetIntegral {p : VGParams} (hp : p.IsValid) {y : ℝ} (hy : y ≠ p.μ) :
    (Real.besselK (-p.α + 1 / 2)
        (Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2) : ℂ) =
      bassetIntegral (-p.α + 1 / 2)
        ((Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2 : ℝ) : ℂ) := by
  have hσ := hp.1; have hθ := hp.2.2
  have hpos : 0 < Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2 := by
    positivity [abs_pos.mpr (sub_ne_zero.mpr hy)]
  have hne : ((Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  have harg : |((Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2 : ℝ) : ℂ).arg| <
      Real.pi / 4 := by
    rw [Complex.arg_ofReal_of_nonneg hpos.le, abs_zero]; positivity [Real.pi_pos]
  rw [bassetIntegral_def, complex_besselK_eq_basset_integral_of_abs_arg_lt hne harg,
    Complex.besselK_ofReal]

/-- **1D GAL PDF bridge**: `vgDensityBessel p y` coincides with the canonical 1D
`multivariateGenAsymmetricLaplacePDFReal` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem vg_pdf_eq_gal_pdf {p : VGParams} (hp : p.IsValid) (y : ℝ) :
    vgDensityBessel p y =
      multivariateGenAsymmetricLaplacePDFReal (vgGALMean p) (vgGALCov p) p.α
        (WithLp.toLp 2 ![y - p.μ]) := by
  have hS := vgGALCov_posDef hp
  have hσ := hp.1; have hα := hp.2.1; have hθ := hp.2.2
  rw [multivariateGenAsymmetricLaplacePDFReal_of_posDef (vgGALMean p) hS hα]
  have hS_inv : (vgGALCov p)⁻¹ = Matrix.of ![![ (p.θ * p.σ ^ 2)⁻¹ ]] := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    simp [vgGALCov_def, Matrix.mul_apply]; field_simp [hθ.ne', hσ.ne']
  have hS_det : (vgGALCov p).det = p.θ * p.σ ^ 2 := by
    rw [Matrix.det_fin_one]; simp [vgGALCov_def]
  have hlin : (WithLp.toLp 2 ![y - p.μ] : EuclideanSpace ℝ (Fin 1)).ofLp ⬝ᵥ
      (vgGALCov p)⁻¹ *ᵥ (vgGALMean p).ofLp = p.δ * ((y - p.μ) / p.σ ^ 2) := by
    rw [hS_inv]; simp [vgGALMean_def, dotProduct, Matrix.mulVec]
    field_simp [hθ.ne', hσ.ne']
  have hqx : (WithLp.toLp 2 ![y - p.μ] : EuclideanSpace ℝ (Fin 1)).ofLp ⬝ᵥ
      (vgGALCov p)⁻¹ *ᵥ (WithLp.toLp 2 ![y - p.μ]).ofLp = (y - p.μ) ^ 2 / (p.θ * p.σ ^ 2) := by
    rw [hS_inv]; simp [dotProduct, Matrix.mulVec]; ring
  have hqμ : (vgGALMean p).ofLp ⬝ᵥ (vgGALCov p)⁻¹ *ᵥ (vgGALMean p).ofLp =
      p.δ ^ 2 * p.θ / p.σ ^ 2 := by
    rw [hS_inv]; simp [vgGALMean_def, dotProduct, Matrix.mulVec]
    field_simp [hθ.ne', hσ.ne']
  set w : ℝ := Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)
  have hw2 : w ^ 2 = p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ := Real.sq_sqrt (by positivity)
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have h2qμ : 2 + p.δ ^ 2 * p.θ / p.σ ^ 2 = p.θ * w ^ 2 / p.σ ^ 2 := by
    rw [hw2]; field_simp [hθ.ne', hσ.ne']; ring
  have hquot : ((y - p.μ) ^ 2 / (p.θ * p.σ ^ 2) / (p.θ * w ^ 2 / p.σ ^ 2)) ^ (p.α / 2 - 1 / 4) =
      p.θ ^ (-(p.α - 1 / 2)) * (|y - p.μ| / w) ^ (p.α - 1 / 2) := by
    have hbase : (y - p.μ) ^ 2 / (p.θ * p.σ ^ 2) / (p.θ * w ^ 2 / p.σ ^ 2) =
        (|y - p.μ| / (p.θ * w)) ^ 2 := by
      rw [div_pow, sq_abs]; field_simp [hθ.ne', hσ.ne', hw.ne']
    rw [hbase, show p.α / 2 - 1 / 4 = (p.α - 1 / 2) / 2 by ring, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity),
      show (2 : ℕ) * ((p.α - 1 / 2) / 2) = p.α - 1 / 2 by push_cast; ring,
      show |y - p.μ| / (p.θ * w) = p.θ⁻¹ * (|y - p.μ| / w) by ring,
      Real.mul_rpow (inv_nonneg.mpr hθ.le) (by positivity), Real.inv_rpow hθ.le,
      ← Real.rpow_neg hθ.le]
  have harg_bessel : Real.sqrt ((p.θ * w ^ 2 / p.σ ^ 2) * ((y - p.μ) ^ 2 / (p.θ * p.σ ^ 2))) =
      w * |y - p.μ| / p.σ ^ 2 := by
    have hprod : (p.θ * w ^ 2 / p.σ ^ 2) * ((y - p.μ) ^ 2 / (p.θ * p.σ ^ 2)) =
        (w * |y - p.μ| / p.σ ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]; field_simp [hθ.ne', hσ.ne']
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hθ_inv : (Real.sqrt p.θ)⁻¹ * p.θ ^ (-(p.α - 1 / 2)) = (p.θ ^ p.α)⁻¹ := by
    have hθ_pow : Real.sqrt p.θ * p.θ ^ (p.α - 1 / 2) = p.θ ^ p.α := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hθ]; congr 1; ring
    rw [← hθ_pow, Real.rpow_neg hθ.le, mul_inv]
  have hdet_rpow : (p.θ * p.σ ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt p.θ * p.σ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hθ.le, Real.sqrt_sq hσ.le]
  dsimp only
  rw [show (Fintype.card (Fin 1) : ℝ) = 1 by simp, hlin, hqx, hqμ, hS_det, hdet_rpow, h2qμ,
    hquot, harg_bessel,
    show (2 * Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (2 * Real.pi) by simp [Real.sqrt_eq_rpow],
    show p.α - 1 / 2 = -(-p.α + 1 / 2) by ring, Real.besselK_neg_left,
    show -(-p.α + 1 / 2) = p.α - 1 / 2 by ring, vgDensityBessel_def]
  rw [show -p.α + 1 / 2 = -(p.α - 1 / 2) by ring, Real.besselK_neg_left]
  dsimp only [w]
  linear_combination (2 * Real.exp (p.δ * ((y - p.μ) / p.σ ^ 2)) /
      (Real.sqrt (2 * Real.pi) * Real.Gamma p.α * p.σ) *
      (|y - p.μ| / Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)) ^ (p.α - 1 / 2) *
      Real.besselK (p.α - 1 / 2)
        (Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2)) * hθ_inv.symm

private lemma measurableEquiv_map_withDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (hmp : MeasurePreserving e μ ν) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun y ↦ f (e.symm y)) := by
  ext s hs
  let g : β → ℝ≥0∞ := fun y ↦ f (e.symm y)
  have hg : Measurable g := hf.comp e.symm.measurable
  change (μ.withDensity f).map e s = (ν.withDensity g) s
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    ← hmp.map_eq, lintegral_map (hg.indicator hs) e.measurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : e x ∈ s <;> simp [g, hx, Set.mem_preimage]

/-- `vgMeasure p` has Lebesgue density `vgDensityBessel p` whenever `p.IsValid`. -/
theorem vgMeasure_eq_withDensity {p : VGParams} (hp : p.IsValid) :
    vgMeasure p = volume.withDensity fun y ↦ ENNReal.ofReal (vgDensityBessel p y) := by
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ := e1.trans (MeasurableEquiv.addLeft p.μ)
  have he_symm : ∀ y : ℝ, e.symm y = WithLp.toLp 2 ![y - p.μ] := fun y ↦ by
    ext i; fin_cases i; simp [e, e1, sub_eq_add_neg, add_comm]
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume p.μ).comp
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)))
  have hmeas_gal :
      Measurable (multivariateGenAsymmetricLaplacePDF (vgGALMean p) (vgGALCov p) p.α) :=
    measurable_multivariateGenAsymmetricLaplacePDF _ _ _
  rw [vgMeasure_def, show (fun x : EuclideanSpace ℝ (Fin 1) ↦ p.μ + x 0) = (e : _ → ℝ) from rfl,
    multivariateGenAsymmetricLaplaceMeasure_eq_withDensity (vgGALMean p) (vgGALCov_posDef hp)
      hp.2.1,
    measurableEquiv_map_withDensity e hmp _ hmeas_gal]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [he_symm, multivariateGenAsymmetricLaplacePDF_eq_ofReal, vg_pdf_eq_gal_pdf hp y]

/-! ### 3. Special Value `eq:l051` (`f(μ)`, `L577–582`) -/

/-- Closed form `eq:l051` for the VG density at `y = p.μ` when `α > 1 / 2` (`L580`). -/
def vgDensityAtMu (p : VGParams) : ℝ :=
  Real.Gamma (p.α - 1 / 2) /
    (Real.sqrt (2 * Real.pi * p.θ) * p.σ * Real.Gamma p.α *
      (1 + p.θ * p.δ ^ 2 / (2 * p.σ ^ 2)) ^ (p.α - 1 / 2))

/-- Unfolding formula for `vgDensityAtMu`. -/
theorem vgDensityAtMu_def (p : VGParams) :
    vgDensityAtMu p = Real.Gamma (p.α - 1 / 2) /
      (Real.sqrt (2 * Real.pi * p.θ) * p.σ * Real.Gamma p.α *
        (1 + p.θ * p.δ ^ 2 / (2 * p.σ ^ 2)) ^ (p.α - 1 / 2)) := by
  rfl

/-- **Equation `eq:l051` (`Enhanced_FRFT.tex:580`)**: at `y = p.μ` and `1 / 2 < p.α`,
`vgDensityIntegral p p.μ = vgDensityAtMu p`. -/
theorem vg_pdf_at_mu {p : VGParams} (hp : p.IsValid) (hα : 1 / 2 < p.α) :
    vgDensityIntegral p p.μ = vgDensityAtMu p := by
  have hσ := hp.1; have hθ := hp.2.2; have ha : 0 < p.α - 1 / 2 := sub_pos.mpr hα
  set r : ℝ := 1 / (2 * p.σ ^ 2) * (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)
  have hr : 0 < r := by positivity
  have hr_eq : r = (1 + p.θ * p.δ ^ 2 / (2 * p.σ ^ 2)) / p.θ := by
    dsimp only [r]; field_simp [hθ.ne', hσ.ne']; ring
  have hgam_int :
      ∫ ν in Ioi (0 : ℝ), Real.exp (-(r * ν)) * ν ^ (p.α - 3 / 2) =
        Real.Gamma (p.α - 1 / 2) / r ^ (p.α - 1 / 2) := by
    have hcongr : ∫ ν in Ioi (0 : ℝ), Real.exp (-(r * ν)) * ν ^ (p.α - 3 / 2) =
        ∫ ν in Ioi (0 : ℝ), ν ^ ((p.α - 1 / 2) - 1) * Real.exp (-(r * ν)) :=
      setIntegral_congr_fun measurableSet_Ioi fun ν _ ↦ by
        rw [mul_comm, show p.α - 3 / 2 = (p.α - 1 / 2) - 1 by ring]
    rw [hcongr, integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le]; ring
  rw [vg_integral_eq_l03 p hp p.μ]
  simp only [sub_self, zero_div, mul_zero, zero_mul, zero_pow two_ne_zero, sub_zero, Real.exp_zero]
  change (1 / (Real.sqrt (2 * Real.pi) * p.σ * Real.Gamma p.α * p.θ ^ p.α)) *
      ∫ ν in Ioi (0 : ℝ), Real.exp (-(r * ν)) * ν ^ (p.α - 3 / 2) = vgDensityAtMu p
  rw [hgam_int, hr_eq, Real.div_rpow (by positivity) hθ.le, vgDensityAtMu_def,
    Real.sqrt_mul (by positivity) p.θ]
  have hθ_pow : Real.sqrt p.θ * p.θ ^ (p.α - 1 / 2) = p.θ ^ p.α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hθ]; congr 1; ring
  rw [← hθ_pow]
  field_simp [hσ.ne', (Real.Gamma_pos_of_pos hp.2.1).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr hθ).ne', (Real.rpow_pos_of_pos hθ _).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < 1 + p.θ * p.δ ^ 2 / (2 * p.σ ^ 2)) _).ne']

/-! ### 4. VG Characteristic Function, MCC Bridge, and Fourier Inversion (`eq:l02`, L607–609) -/

/-- **Equation `eq:l02` (`Enhanced_FRFT.tex:608`)**: explicit characteristic function of
`vgMeasure p`. -/
theorem vg_charFun_eq {p : VGParams} (hp : p.IsValid) (x : ℝ) :
    charFun (vgMeasure p) (-x) =
      Complex.exp (-Complex.I * (p.μ : ℂ) * (x : ℂ)) /
        (1 + (1 / 2 : ℂ) * (p.θ : ℂ) * (p.σ : ℂ) ^ 2 * (x : ℂ) ^ 2 +
          Complex.I * (p.δ : ℂ) * (p.θ : ℂ) * (x : ℂ)) ^ (p.α : ℂ) := by
  have hS := (vgGALCov_posDef hp).posSemidef
  rw [charFun_apply_real, vgMeasure_def, integral_map (by fun_prop : Measurable _).aemeasurable
    (by fun_prop)]
  have hcongr : ∫ v : EuclideanSpace ℝ (Fin 1),
      Complex.exp (((-x : ℝ) : ℂ) * ((p.μ + v 0 : ℝ) : ℂ) * Complex.I)
        ∂(multivariateGenAsymmetricLaplaceMeasure (vgGALMean p) (vgGALCov p) p.α) =
      Complex.exp (-Complex.I * (p.μ : ℂ) * (x : ℂ)) *
        charFun (multivariateGenAsymmetricLaplaceMeasure (vgGALMean p) (vgGALCov p) p.α)
          (WithLp.toLp 2 ![-x]) := by
    rw [charFun_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [← Complex.exp_add]; congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero]
    push_cast; ring
  rw [hcongr, charFun_multivariateGenAsymmetricLaplaceMeasure_eq_one_div (vgGALMean p) hS hp.2.1
    (WithLp.toLp 2 ![-x])]
  set z : ℂ := 1 + (1 / 2 : ℂ) * (p.θ : ℂ) * (p.σ : ℂ) ^ 2 * (x : ℂ) ^ 2 +
    Complex.I * (p.δ : ℂ) * (p.θ : ℂ) * (x : ℂ)
  have hz_eq : 1 + (1 / 2 : ℂ) *
      ((WithLp.toLp 2 ![-x] : EuclideanSpace ℝ (Fin 1)).ofLp ⬝ᵥ
        (vgGALCov p) *ᵥ (WithLp.toLp 2 ![-x]).ofLp : ℝ) -
      Complex.I * (⟪vgGALMean p, WithLp.toLp 2 ![-x]⟫ : ℝ) = z := by
    simp only [vgGALCov_def, vgGALMean_def, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    dsimp only [z]; push_cast; ring
  have hσ := hp.1; have hθ := hp.2.2
  have hz_re : 0 < z.re := by
    have hre : z.re = 1 + (1 / 2) * p.θ * p.σ ^ 2 * x ^ 2 := by
      dsimp only [z]; simp [Complex.add_re, Complex.mul_re, sq]
    linarith [show (0 : ℝ) ≤ (1 / 2) * p.θ * p.σ ^ 2 * x ^ 2 by positivity]
  rw [hz_eq, one_div, Complex.inv_cpow z (p.α : ℂ) (by simp [Complex.arg_eq_pi_iff, hz_re.le]),
    div_eq_mul_inv]

/-- **MCC Lévy–Khintchine bridge (`TemperedStable.lean`)**: when `p.μ = 0`, `charFun (vgMeasure p)`
matches `pureJumpCharFun_vgLevyMeasure_mcc` with `σ = p.σ`, `ν = p.θ`, `θ = p.δ`,
`t = p.α * p.θ`. -/
theorem vg_charFun_eq_pureJumpCharFun_vgLevyMeasure_mcc {p : VGParams} (hp : p.IsValid)
    (hμ : p.μ = 0) (x : ℝ) :
    charFun (vgMeasure p) (-x) =
      pureJumpCharFun
        (vgLevyMeasure p.θ⁻¹
          (Real.sqrt (p.δ ^ 2 * p.θ ^ 2 / 4 + p.σ ^ 2 * p.θ / 2) - p.δ * p.θ / 2)⁻¹
          (Real.sqrt (p.δ ^ 2 * p.θ ^ 2 / 4 + p.σ ^ 2 * p.θ / 2) + p.δ * p.θ / 2)⁻¹)
        0 (p.α * p.θ) (-x) := by
  rw [vg_charFun_eq hp x, hμ, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    pureJumpCharFun_vgLevyMeasure_mcc hp.1 hp.2.2 p.δ (p.α * p.θ) (-x),
    mul_div_cancel_right₀ _ hp.2.2.ne']
  rw [show 1 - Complex.I * ((-x : ℝ) : ℂ) * (p.δ : ℂ) * (p.θ : ℂ) +
      (p.σ : ℂ) ^ 2 * (p.θ : ℂ) * ((-x : ℝ) : ℂ) ^ 2 / 2 =
      1 + (1 / 2 : ℂ) * (p.θ : ℂ) * (p.σ : ℂ) ^ 2 * (x : ℂ) ^ 2 +
        Complex.I * (p.δ : ℂ) * (p.θ : ℂ) * (x : ℂ) by push_cast; ring,
    Complex.cpow_neg, one_div]

/-- For `1 / 2 < p.α` and `p.IsValid`, `charFun (vgMeasure p)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_charFun_vgMeasure {p : VGParams} (hp : p.IsValid) (hα : 1 / 2 < p.α) :
    Integrable (charFun (vgMeasure p)) := by
  have := isProbabilityMeasure_vgMeasure hp
  have hσ := hp.1; have hθ := hp.2.2
  refine (TauCeti.integrable_one_add_sq_div_rpow (by positivity : 0 < 2 / (p.θ * p.σ ^ 2)) hα).mono'
    (continuous_charFun (μ := vgMeasure p)).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  have hcf := vg_charFun_eq hp (-t); rw [neg_neg] at hcf; rw [hcf, norm_div]
  set w : ℂ := 1 + (1 / 2 : ℂ) * (p.θ : ℂ) * (p.σ : ℂ) ^ 2 * ((-t : ℝ) : ℂ) ^ 2 +
    Complex.I * (p.δ : ℂ) * (p.θ : ℂ) * ((-t : ℝ) : ℂ)
  have hw_re : w.re = 1 + t ^ 2 / (2 / (p.θ * p.σ ^ 2)) := by
    dsimp only [w]; simp [Complex.add_re, Complex.mul_re, sq]; field_simp [hθ.ne', hσ.ne']
  have hw_pos : 0 < w.re := by rw [hw_re]; positivity
  have hnum : ‖Complex.exp (-Complex.I * (p.μ : ℂ) * ((-t : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * (p.μ : ℂ) * ((-t : ℝ) : ℂ) = ((p.μ * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hnum, Complex.norm_cpow_real, one_div, ← Real.rpow_neg (norm_nonneg w)]
  exact Real.rpow_le_rpow_of_nonpos (hw_re ▸ hw_pos) (hw_re ▸ Complex.re_le_norm w) (by linarith)

/-- **Fourier inversion for `vgMeasure p`**: when `1 / 2 < p.α` and `p.IsValid`, `vgMeasure p` has
density `ENNReal.ofReal ∘ (vgMeasure p).charFunDensity`. -/
theorem vgMeasure_eq_withDensity_charFunDensity {p : VGParams} (hp : p.IsValid)
    (hα : 1 / 2 < p.α) :
    vgMeasure p = volume.withDensity fun y ↦ ENNReal.ofReal ((vgMeasure p).charFunDensity y) :=
  have := isProbabilityMeasure_vgMeasure hp
  Measure.eq_withDensity_charFunDensity (integrable_charFun_vgMeasure hp hα)

/-- `charFunDensity` matches the `eq:l02` Fourier inversion integral. -/
theorem charFunDensity_vgMeasure_eq_inversion (p : VGParams) (y : ℝ) :
    (vgMeasure p).charFunDensity y =
      (2 * Real.pi)⁻¹ *
        (∫ x : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * charFun (vgMeasure p) (-x)).re := by
  rw [Measure.charFunDensity_def, ← integral_neg_eq_self]
  have hint :
      (∫ x : ℝ, Complex.exp (-(((-x : ℝ) : ℂ) * (y : ℂ) * Complex.I)) *
          charFun (vgMeasure p) (-x)) =
        ∫ x : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * charFun (vgMeasure p) (-x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [show -(((-x : ℝ) : ℂ) * (y : ℂ) * Complex.I) = Complex.I * (y : ℂ) * (x : ℂ) by
        push_cast; ring])
  rw [hint]

/-- At every `y ≠ p.μ`, when `1 / 2 < p.α` and `p.IsValid`, the Fourier inversion density
`(vgMeasure p).charFunDensity y` equals the Bessel-`K` density `vgDensityBessel p y`. -/
theorem charFunDensity_vgMeasure_eq_vgDensityBessel {p : VGParams} (hp : p.IsValid)
    (hα : 1 / 2 < p.α) {y : ℝ} (hy : y ≠ p.μ) :
    (vgMeasure p).charFunDensity y = vgDensityBessel p y := by
  have := isProbabilityMeasure_vgMeasure hp
  have hm_b : Measurable (vgDensityBessel p) := by
    rw [show vgDensityBessel p = fun y ↦ 2 * Real.exp (p.δ * ((y - p.μ) / p.σ ^ 2)) /
        (Real.sqrt (2 * Real.pi) * p.σ * Real.Gamma p.α * p.θ ^ p.α) *
        (|y - p.μ| / Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)) ^ (p.α - 1 / 2) *
        Real.besselK (-p.α + 1 / 2)
          (Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |y - p.μ| / p.σ ^ 2) from
      funext (vgDensityBessel_def p)]
    have hbk : Measurable (Real.besselK (-p.α + 1 / 2)) := by
      rw [show Real.besselK (-p.α + 1 / 2) = fun x ↦
          ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh ((-p.α + 1 / 2) * t) from
        funext (Real.besselK_def _)]
      exact (show Continuous fun q : ℝ × ℝ ↦
          Real.exp (-q.1 * Real.cosh q.2) * Real.cosh ((-p.α + 1 / 2) * q.2) by fun_prop)
        |>.stronglyMeasurable.integral_prod_right.measurable
    fun_prop
  have hwd_eq : volume.withDensity (fun y ↦ ENNReal.ofReal (vgDensityBessel p y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal ((vgMeasure p).charFunDensity y)) :=
    (vgMeasure_eq_withDensity hp).symm.trans (vgMeasure_eq_withDensity_charFunDensity hp hα)
  have hrn_eq := congrArg (fun μ : Measure ℝ ↦ μ.rnDeriv volume) hwd_eq
  have hrn1 := Measure.rnDeriv_withDensity volume hm_b.ennreal_ofReal
  have hrn2 := Measure.rnDeriv_withDensity volume
    (Measure.continuous_charFunDensity (μ := vgMeasure p)).measurable.ennreal_ofReal
  rw [hrn_eq] at hrn1
  have hae_real : ∀ᵐ z ∂(volume : Measure ℝ),
      (vgMeasure p).charFunDensity z = vgDensityBessel p z := by
    have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ p.μ := by rw [ae_iff]; simp
    filter_upwards [hrn2.symm.trans hrn1, hne] with z hz_enn hz_ne
    have hσ := hp.1; have hθ := hp.2.2; have hG := Real.Gamma_pos_of_pos hp.2.1
    have hny : 0 < |z - p.μ| := abs_pos.mpr (sub_ne_zero.mpr hz_ne)
    have hsq : 0 < Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) := Real.sqrt_pos.mpr (by positivity)
    have hbk := Real.besselK_pos (-p.α + 1 / 2)
      (by positivity : 0 < Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |z - p.μ| / p.σ ^ 2)
    have hnn : 0 ≤ vgDensityBessel p z := by
      rw [vgDensityBessel_def]
      exact mul_nonneg (mul_nonneg (div_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hσ.le) hG.le)
          (Real.rpow_nonneg hθ.le _))) (Real.rpow_nonneg (div_nonneg hny.le hsq.le) _)) hbk.le
    exact (ENNReal.ofReal_eq_ofReal_iff (Measure.charFunDensity_nonneg z) hnn).mp hz_enn
  have hcont_b : ContinuousOn (vgDensityBessel p) {z : ℝ | z ≠ p.μ} := by
    intro z (hz : z ≠ p.μ)
    refine ContinuousAt.continuousWithinAt ?_
    have hz0 : 0 < |z - p.μ| := abs_pos.mpr (sub_ne_zero.mpr hz)
    have hσ := hp.1; have hθ := hp.2.2
    have hsq : 0 < Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) := Real.sqrt_pos.mpr (by positivity)
    have hpow : ContinuousAt (fun t : ℝ ↦
        (|t - p.μ| / Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)) ^ (p.α - 1 / 2)) z :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const _).continuousAt.rpow
        continuousAt_const (Or.inl (div_ne_zero hz0.ne' hsq.ne'))
    have hbk : ContinuousAt (fun t : ℝ ↦ Real.besselK (-p.α + 1 / 2)
        (Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |t - p.μ| / p.σ ^ 2)) z :=
      ((Real.contDiffOn_besselK_Ioi (-p.α + 1 / 2)).continuousOn.continuousAt
        (Ioi_mem_nhds (by positivity))).comp (by fun_prop : Continuous _).continuousAt
    have hfun : vgDensityBessel p = fun t ↦
        2 * Real.exp (p.δ * ((t - p.μ) / p.σ ^ 2)) /
          (Real.sqrt (2 * Real.pi) * p.σ * Real.Gamma p.α * p.θ ^ p.α) *
          (|t - p.μ| / Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ)) ^ (p.α - 1 / 2) *
          Real.besselK (-p.α + 1 / 2)
            (Real.sqrt (p.δ ^ 2 + 2 * p.σ ^ 2 / p.θ) * |t - p.μ| / p.σ ^ 2) :=
      funext (vgDensityBessel_def p)
    rw [hfun]
    exact (((continuousAt_const.mul (by fun_prop)).div_const _).mul hpow).mul hbk
  have hcont_at : ContinuousAt (fun z ↦ (vgMeasure p).charFunDensity z - vgDensityBessel p z) y :=
    Measure.continuous_charFunDensity.continuousAt.sub
      ((hcont_b y hy).continuousAt (isOpen_ne.mem_nhds hy))
  by_contra hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcont_at.eventually_ne (sub_ne_zero.mpr hne))
  have hpos : 0 < volume (Metric.ball y r) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)
  exact hpos.ne' (measure_mono_null (fun z hz ↦ sub_ne_zero.mp (hball hz)) (ae_iff.mp hae_real))

end Papers.arxiv_2311_16379
