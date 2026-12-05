module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "Probabilistic Overview
   of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche",
   arXiv:2303.06148 (v1), https://arxiv.org/abs/2303.06148v1, DOI:
   https://doi.org/10.17721/1812-5409.2023/2.7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06148/README.md.
-/

public import PaperLib.Probability.Distributions.UnifiedSkewNormal
public import Papers.arxiv_2303_06148.Distributions
public import Papers.arxiv_2303_06148.Equicorrelation

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Gaussian Copula and Vasicek Mixture Moments

Formalizes Corollary 1 (`\label{corollary}`, `\eqref{c_first}`, `\eqref{c_second}`) and the
post-corollary Vasicek moments and moment-generating / probability-generating function identities
(`\eqref{dist_bin_s1}`) from Section 3 and Section 4 of Andrius Grigutis, *Probabilistic Overview
of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche*
(`arXiv:2303.06148v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_06148.vasicekBinomialCDF_zero_k_eq_integral`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_zero_k_eq_expectation`:
  integral and expectation representations at $k = 0$ (`\eqref{c_first}`).
- `Papers.arxiv_2303_06148.equicorrelationFactor_mean_zero`,
  `Papers.arxiv_2303_06148.equicorrelationFactor_cov`,
  `Papers.arxiv_2303_06148.equicorrelationFactor_variance_eq_one`,
  `Papers.arxiv_2303_06148.equicorrelationFactor_covariance_eq`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_zero_k_eq_copula`:
  equicorrelated Gaussian factor mean, variance, covariance, and Gaussian copula identity
  (`\eqref{c_second}`).
- `Papers.arxiv_2303_06148.vasicekBinomialCDF_zero_k_symm`,
  `Papers.arxiv_2303_06148.vasicekBinomialMGF`,
  `Papers.arxiv_2303_06148.vasicekBinomialMGF_eq`,
  `Papers.arxiv_2303_06148.vasicekBinomialMGF_eq_expectation`,
  `Papers.arxiv_2303_06148.vasicekBinomialPGF_eq`:
  complement symmetry and moment-generating / probability-generating functions of the
  Vasicek–binomial distribution (`\eqref{dist_bin_s1}`).

## Source correspondence

`elsarticle-template-harv.tex` (`arXiv:2303.06148v1`):
- Section 3 (`\label{sec:statements}`, Corollary 1 `\label{corollary}`, `\eqref{c_first}`,
  `\eqref{c_second}`, lines 478–495, `\eqref{dist_bin_s1}`) and Section 4
  (`\label{sec:proofs}`, lines 555–617).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2303_06148

/-! ### Integral and Expectation Identities at `k = 0` -/

/-- Integral representation of the Vasicek–binomial mixture probability at `k = 0`
(`\eqref{c_first}`). -/
theorem vasicekBinomialCDF_zero_k_eq_integral (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (p : ℝ) :
    vasicekBinomialCDF n 0 p ρ =
      ∫ x, stdNormPDF x *
        (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ))) ^ n := by
  rw [vasicekBinomialCDF_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [vasicekBinomialCondCDF_apply, binomCDF_zero, one_sub_vasicekTransform hρ0 hρ1 p x]

/-- Expectation representation of the Vasicek–binomial mixture probability at `k = 0` for any
standard normal random variable `X` (`\eqref{c_first}`). -/
theorem vasicekBinomialCDF_zero_k_eq_expectation (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (p : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) :
    vasicekBinomialCDF n 0 p ρ =
      ∫ ω, (stdNormCDF (√(ρ / (1 - ρ)) * X ω - stdNormInvCDF p / √(1 - ρ))) ^ n ∂P := by
  have hf : StronglyMeasurable
      (fun x : ℝ ↦ (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ))) ^ n) :=
    ((continuous_stdNormCDF.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).pow n).stronglyMeasurable
  have hcomp := hX.integral_comp hf.aestronglyMeasurable
  simp only [Function.comp_apply] at hcomp
  rw [vasicekBinomialCDF_zero_k_eq_integral n hρ0 hρ1 p, hcomp,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [stdNormPDF_apply, smul_eq_mul]

/-! ### Gaussian Factor Model and Copula Identity (`\eqref{c_second}`) -/

/-- Each equicorrelated Gaussian factor `Z_i = √(1 - ρ) Y_i - √ρ X` has mean zero (Section 4). -/
theorem equicorrelationFactor_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (ρ : ℝ) :
    ∫ ω, (√(1 - ρ) * Y ω - √ρ * X ω) ∂P = 0 := by
  have hIntStd : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have hIntX : Integrable X P := hX.integrable_comp hIntStd
  have hIntY : Integrable Y P := hY.integrable_comp hIntStd
  rw [integral_sub (hIntY.const_mul _) (hIntX.const_mul _), integral_const_mul,
    integral_const_mul, hY.integral_eq, hX.integral_eq, integral_id_gaussianReal]
  ring

/-- Second mixed moment of the Gaussian factors `Z_i = √(1 - ρ) Y_i - √ρ X` equals
`equicorrelationMatrix n ρ i j` (Section 4). -/
theorem equicorrelationFactor_cov {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {Y : Fin n → Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (Option.elim' X Y) P) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i j : Fin n) :
    ∫ ω, (√(1 - ρ) * Y i ω - √ρ * X ω) * (√(1 - ρ) * Y j ω - √ρ * X ω) ∂P =
      equicorrelationMatrix n ρ i j := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hMemX : MemLp X 2 P := hX.memLp_comp (memLp_id_gaussianReal 2)
  have hMemY : ∀ k, MemLp (Y k) 2 P := fun k ↦ (hY k).memLp_comp (memLp_id_gaussianReal 2)
  have hIntX : Integrable X P := hMemX.integrable one_le_two
  have hIntY : ∀ k, Integrable (Y k) P := fun k ↦ (hMemY k).integrable one_le_two
  have hSqStd : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
    rw [variance_id_gaussianReal] at hv
    simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal, NNReal.coe_one] at hv; linarith
  have hSqX : ∫ ω, X ω * X ω ∂P = 1 := by
    have heq : (fun ω ↦ X ω * X ω) = fun ω ↦ X ω ^ 2 := funext fun ω ↦ (sq (X ω)).symm
    have hcomp := hX.integral_comp (stronglyMeasurable_id.pow 2).aestronglyMeasurable
    simp only [Function.comp_apply, Pi.pow_apply, id_eq] at hcomp
    rw [heq, hcomp, hSqStd]
  have hCross : ∀ k, ∫ ω, Y k ω * X ω ∂P = 0 := by
    intro k
    have hInd := hIndep.indepFun (by simp : (some k : Option (Fin n)) ≠ none)
    simp only [Option.elim'_some, Option.elim'_none] at hInd
    rw [hInd.integral_fun_mul_eq_mul_integral (hIntY k).aestronglyMeasurable
      hIntX.aestronglyMeasurable, (hY k).integral_eq, hX.integral_eq,
      integral_id_gaussianReal]; ring
  have hCross' : ∀ k, ∫ ω, X ω * Y k ω ∂P = 0 := by
    intro k
    have heq : (fun ω ↦ X ω * Y k ω) = fun ω ↦ Y k ω * X ω := funext fun ω ↦ mul_comm _ _
    rw [heq, hCross k]
  have hYY : ∫ ω, Y i ω * Y j ω ∂P = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have heq : (fun ω ↦ Y i ω * Y i ω) = fun ω ↦ Y i ω ^ 2 := funext fun ω ↦ (sq (Y i ω)).symm
      have hcomp := (hY i).integral_comp (stronglyMeasurable_id.pow 2).aestronglyMeasurable
      simp only [Function.comp_apply, Pi.pow_apply, id_eq] at hcomp
      rw [heq, hcomp, hSqStd]
    · simp only [hij, ↓reduceIte]
      have hInd := hIndep.indepFun ((Option.some_injective (Fin n)).ne hij)
      simp only [Option.elim'_some] at hInd
      rw [hInd.integral_fun_mul_eq_mul_integral (hIntY i).aestronglyMeasurable
        (hIntY j).aestronglyMeasurable, (hY i).integral_eq, (hY j).integral_eq,
        integral_id_gaussianReal]; ring
  set f₁ : Ω → ℝ := fun ω ↦ (1 - ρ) * (Y i ω * Y j ω)
  set f₂ : Ω → ℝ := fun ω ↦ √(1 - ρ) * √ρ * (Y i ω * X ω)
  set f₃ : Ω → ℝ := fun ω ↦ √ρ * √(1 - ρ) * (X ω * Y j ω)
  set f₄ : Ω → ℝ := fun ω ↦ ρ * (X ω * X ω)
  have hexp :
      (fun ω ↦ (√(1 - ρ) * Y i ω - √ρ * X ω) * (√(1 - ρ) * Y j ω - √ρ * X ω)) =
        fun ω ↦ ((f₁ ω - f₂ ω) - f₃ ω) + f₄ ω := by
    ext ω
    simp only [f₁, f₂, f₃, f₄]
    calc
      (√(1 - ρ) * Y i ω - √ρ * X ω) * (√(1 - ρ) * Y j ω - √ρ * X ω)
        = (√(1 - ρ)) ^ 2 * (Y i ω * Y j ω) - √(1 - ρ) * √ρ * (Y i ω * X ω) -
            √ρ * √(1 - ρ) * (X ω * Y j ω) + (√ρ) ^ 2 * (X ω * X ω) := by ring
      _ = _ := by rw [Real.sq_sqrt (sub_nonneg.mpr hρ1), Real.sq_sqrt hρ0]
  have hI1 : Integrable f₁ P := ((hMemY i).integrable_mul (hMemY j)).const_mul _
  have hI2 : Integrable f₂ P := ((hMemY i).integrable_mul hMemX).const_mul _
  have hI3 : Integrable f₃ P := (hMemX.integrable_mul (hMemY j)).const_mul _
  have hI4 : Integrable f₄ P := (hMemX.integrable_mul hMemX).const_mul _
  rw [hexp, integral_add, integral_sub, integral_sub]
  · simp only [f₁, f₂, f₃, f₄, integral_const_mul, hYY, hCross i, hCross' j, hSqX,
      equicorrelationMatrix_apply]
    split_ifs <;> ring
  · exact hI1
  · exact hI2
  · exact hI1.sub hI2
  · exact hI3
  · exact (hI1.sub hI2).sub hI3
  · exact hI4

/-- Covariance of any two equicorrelated Gaussian factors `Z_i = √(1 - ρ) Y_i - √ρ X` and
`Z_j = √(1 - ρ) Y_j - √ρ X` equals `equicorrelationMatrix n ρ i j` (Section 4, line 585). -/
theorem equicorrelationFactor_covariance_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (Option.elim' X Y) P) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i j : Fin n) :
    cov[fun ω ↦ √(1 - ρ) * Y i ω - √ρ * X ω,
        fun ω ↦ √(1 - ρ) * Y j ω - √ρ * X ω; P] =
      equicorrelationMatrix n ρ i j := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hMemX : MemLp X 2 P := hX.memLp_comp (memLp_id_gaussianReal 2)
  have hMemZ : ∀ k, MemLp (fun ω ↦ √(1 - ρ) * Y k ω - √ρ * X ω) 2 P := fun k ↦
    (((hY k).memLp_comp (memLp_id_gaussianReal 2)).const_mul _).sub (hMemX.const_mul _)
  rw [covariance_eq_sub (hMemZ i) (hMemZ j),
    equicorrelationFactor_mean_zero hX (hY i) ρ,
    equicorrelationFactor_mean_zero hX (hY j) ρ]
  simp only [Pi.mul_apply, zero_mul, sub_zero]
  exact equicorrelationFactor_cov hX hY hIndep hρ0 hρ1 i j

/-- Each equicorrelated Gaussian factor `Z_i = √(1 - ρ) Y_i - √ρ X` has unit variance
(Section 4, line 585). -/
theorem equicorrelationFactor_variance_eq_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (Option.elim' X Y) P) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i : Fin n) :
    Var[fun ω ↦ √(1 - ρ) * Y i ω - √ρ * X ω; P] = 1 := by
  have hMemX : MemLp X 2 P := hX.memLp_comp (memLp_id_gaussianReal 2)
  have hMemZ : MemLp (fun ω ↦ √(1 - ρ) * Y i ω - √ρ * X ω) 2 P :=
    (((hY i).memLp_comp (memLp_id_gaussianReal 2)).const_mul _).sub (hMemX.const_mul _)
  rw [← covariance_self hMemZ.aestronglyMeasurable.aemeasurable,
    equicorrelationFactor_covariance_eq hX hY hIndep hρ0 hρ1 i i,
    equicorrelationMatrix_apply]
  simp only [↓reduceIte]

private noncomputable def factorLoadingMatrix (n : ℕ) (ρ : ℝ) :
    Matrix (Fin n) (Option (Fin n)) ℝ :=
  Matrix.of fun i u ↦ Option.elim' (-√ρ) (fun j ↦ if i = j then √(1 - ρ) else 0) u

private lemma factorLoadingMatrix_mul_transpose (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    factorLoadingMatrix n ρ * (factorLoadingMatrix n ρ).transpose =
      equicorrelationMatrix n ρ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, factorLoadingMatrix, Matrix.of_apply,
    Fintype.sum_option, Option.elim'_none, Option.elim'_some, equicorrelationMatrix_apply]
  have hsum : ∑ k : Fin n,
      (if i = k then √(1 - ρ) else 0) * (if j = k then √(1 - ρ) else 0) =
      if i = j then 1 - ρ else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq, ite_pow, zero_pow two_ne_zero]
      rw [Finset.sum_ite_eq]
      simp [Real.sq_sqrt (sub_nonneg.mpr hρ1)]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ← sq, neg_sq]; rw [Real.sq_sqrt hρ0]; ring
  · simp only [hij, ↓reduceIte, add_zero, ← sq, neg_sq]; rw [Real.sq_sqrt hρ0]

private lemma multivariateGaussian_equicorrelation_Iio_and_cdf {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (c : ℝ) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrelationMatrix n ρ)).real
        {y | ∀ i : Fin n, y i < c} =
      ProbabilityTheory.multivariateGaussianCDF (0 : EuclideanSpace ℝ (Fin n))
        (equicorrelationMatrix n ρ) (WithLp.toLp 2 fun _ ↦ c)) ∧
    (ProbabilityTheory.multivariateGaussianCDF (0 : EuclideanSpace ℝ (Fin n))
        (equicorrelationMatrix n ρ) (WithLp.toLp 2 fun _ ↦ c) =
      ∫ z in Set.pi Set.univ (fun _ : Fin n ↦ Set.Iio c), equicorrelationGaussianPDF n ρ z) := by
  have hR_posdef : (equicorrelationMatrix n ρ).PosDef := equicorrelationMatrix_posDef hn hρ0 hρ1
  have hρ2 : 0 < 1 + ((n : ℝ) - 1) * ρ := by
    linarith [mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hn)) hρ0]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).map (WithLp.ofLp) =
      Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ) := by
    rw [← volume_pi]; exact (PiLp.volume_preserving_ofLp (Fin n)).map_eq
  have hmeas_A : ∀ {A : Set (Fin n → ℝ)}, MeasurableSet A →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrelationMatrix n ρ))
          (WithLp.ofLp ⁻¹' A) =
        ∫⁻ z in A, ENNReal.ofReal (equicorrelationGaussianPDF n ρ z)
          ∂(Measure.pi fun _ ↦ volume) := by
    intro A hA
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hR_posdef 0,
      ← MeasurableEquiv.coe_toLp_symm 2 (Fin n → ℝ),
      ← Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable hA,
      MeasurableEquiv.map_withDensity, MeasurableEquiv.coe_toLp_symm,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, hvol,
      TauCeti.Probability.multivariateGaussianPDF_def, withDensity_apply _ hA]
    refine setLIntegral_congr_fun hA fun z _ ↦ congrArg ENNReal.ofReal ?_
    exact (equicorrelationGaussianPDF_eq_multivariateGaussianPDFReal hn hρ1 hρ2 z).symm
  set S_lt : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Iio c)
  set S_le : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Iic c)
  have hS_lt : MeasurableSet S_lt := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
  have hS_le : MeasurableSet S_le := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hS_ae : S_lt =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)] S_le :=
    Measure.ae_eq_set_pi fun _ _ ↦ Iio_ae_eq_Iic
  have hlt_eq_le :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrelationMatrix n ρ))
          (WithLp.ofLp ⁻¹' S_lt) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrelationMatrix n ρ))
          (WithLp.ofLp ⁻¹' S_le) := by
    rw [hmeas_A hS_lt, hmeas_A hS_le]
    exact setLIntegral_congr hS_ae
  have hpre_lt : {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y i < c} = WithLp.ofLp ⁻¹' S_lt := by
    ext y; simp [S_lt]
  have hpre_le : {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y i ≤ c} = WithLp.ofLp ⁻¹' S_le := by
    ext y; simp [S_le, Pi.le_def]
  have hcdf_eq :
      ProbabilityTheory.multivariateGaussianCDF (0 : EuclideanSpace ℝ (Fin n))
          (equicorrelationMatrix n ρ) (WithLp.toLp 2 fun _ ↦ c) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrelationMatrix n ρ)).real
          (WithLp.ofLp ⁻¹' S_le) := by
    rw [ProbabilityTheory.multivariateGaussianCDF_apply, ← hpre_le]
  have hmeas_pdf : Measurable (equicorrelationGaussianPDF n ρ) := by
    have heq : equicorrelationGaussianPDF n ρ =
        TauCeti.Probability.multivariateGaussianPDFReal 0 (equicorrelationMatrix n ρ) ∘
          WithLp.toLp 2 :=
      funext fun z ↦ equicorrelationGaussianPDF_eq_multivariateGaussianPDFReal hn hρ1 hρ2 z
    rw [heq]
    exact (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0
      (equicorrelationMatrix n ρ)).comp (WithLp.measurable_toLp 2 _)
  refine ⟨?_, ?_⟩
  · rw [hcdf_eq, hpre_lt, Measure.real, Measure.real, hlt_eq_le]
  · rw [hcdf_eq, Measure.real, hmeas_A hS_le, ← setLIntegral_congr hS_ae, ← volume_pi,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (equicorrelationMatrix n ρ) _)
          |>.trans_eq (equicorrelationGaussianPDF_eq_multivariateGaussianPDFReal hn hρ1 hρ2 z).symm)
        hmeas_pdf.aestronglyMeasurable]

private def optionProdEquiv (n : ℕ) : (Option (Fin n) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) where
  toFun f := (f none, fun i ↦ f (some i))
  invFun p := Option.elim' p.1 p.2
  left_inv f := by ext u; cases u <;> rfl
  right_inv p := by cases p; rfl
  measurable_toFun := (measurable_pi_apply none).prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply (some i))
  measurable_invFun := Measurable.of_eval fun u ↦ by
    cases u with
    | none => exact measurable_fst
    | some i => exact (measurable_pi_apply i).comp measurable_snd

private lemma map_optionProdEquiv_symm_pi (n : ℕ) :
    ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).map
        (optionProdEquiv n).symm =
      Measure.pi fun _ : Option (Fin n) ↦ gaussianReal 0 1 := by
  refine (Measure.pi_eq fun u hu ↦ ?_).symm
  have hm : Measurable (optionProdEquiv n).symm := (optionProdEquiv n).symm.measurable
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hu)]
  have hpre : (optionProdEquiv n).symm ⁻¹' Set.pi Set.univ u =
      u none ×ˢ Set.pi Set.univ (fun i ↦ u (some i)) := by
    ext q; simp [optionProdEquiv, Option.forall]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fintype.prod_option]

/-- Gaussian copula identity for the Vasicek–binomial probability at `k = 0` (`\eqref{c_second}`,
Corollary 1). -/
theorem vasicekBinomialCDF_zero_k_eq_copula {n : ℕ} (hn : 1 ≤ n) (p : ℝ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (Option.elim' X Y) P) :
    (vasicekBinomialCDF n 0 p ρ =
        P.real {ω | ∀ i : Fin n, √(1 - ρ) * Y i ω - √ρ * X ω < -stdNormInvCDF p}) ∧
      (P.real {ω | ∀ i : Fin n, √(1 - ρ) * Y i ω - √ρ * X ω < -stdNormInvCDF p} =
        ProbabilityTheory.multivariateGaussianCDF (0 : EuclideanSpace ℝ (Fin n))
          (equicorrelationMatrix n ρ) (WithLp.toLp 2 fun _ ↦ -stdNormInvCDF p)) ∧
      (ProbabilityTheory.multivariateGaussianCDF (0 : EuclideanSpace ℝ (Fin n))
          (equicorrelationMatrix n ρ) (WithLp.toLp 2 fun _ ↦ -stdNormInvCDF p) =
        ∫ z in Set.pi Set.univ (fun _ : Fin n ↦ Set.Iio (-stdNormInvCDF p)),
          equicorrelationGaussianPDF n ρ z) := by
  set Z : Ω → Fin n → ℝ := fun ω i ↦ √(1 - ρ) * Y i ω - √ρ * X ω
  set W : Option (Fin n) → Ω → ℝ := Option.elim' X Y
  have hW_law : ∀ u : Option (Fin n), HasLaw (W u) (gaussianReal 0 1) P := by
    intro u; cases u with | none => exact hX | some i => exact hY i
  have hW_pi : P.map (fun ω u ↦ W u ω) = Measure.pi fun _ : Option (Fin n) ↦ gaussianReal 0 1 := by
    rw [hIndep.map_fun_eq_pi_map fun u ↦ (hW_law u).aemeasurable]
    refine Measure.pi_eq fun s _ ↦ ?_
    simp [fun u ↦ (hW_law u).map_eq]
  have hW_aem : AEMeasurable (fun ω u ↦ W u ω) P :=
    AEMeasurable.of_eval fun u ↦ (hW_law u).aemeasurable
  have hW_gauss : HasLaw (fun ω ↦ WithLp.toLp 2 fun u ↦ W u ω)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin n))) 1) P := by
    refine ⟨(WithLp.measurable_toLp 2 _).comp_aemeasurable hW_aem, ?_⟩
    have hcomp : (fun ω ↦ WithLp.toLp 2 fun u ↦ W u ω) =
        WithLp.toLp 2 ∘ (fun ω u ↦ W u ω) := rfl
    rw [hcomp, ← (WithLp.measurable_toLp 2 _).aemeasurable.map_map_of_aemeasurable hW_aem, hW_pi,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
  set L := factorLoadingMatrix n ρ
  have hLZ : ∀ x : EuclideanSpace ℝ (Option (Fin n)),
      (L.toEuclideanLin x + 0).ofLp = fun i ↦ √(1 - ρ) * x (some i) - √ρ * x none := by
    intro x; ext i
    simp only [add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_option, L, factorLoadingMatrix, Matrix.of_apply, Option.elim'_none,
      Option.elim'_some, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hZ_gauss : HasLaw (fun ω ↦ WithLp.toLp 2 (Z ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrelationMatrix n ρ)) P := by
    have hL_cont : Continuous
        (fun x : EuclideanSpace ℝ (Option (Fin n)) ↦ L.toEuclideanLin x + 0) := by
      fun_prop
    have h1 := HasLaw.fun_comp ⟨hL_cont.aemeasurable, rfl⟩ hW_gauss
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Option (Fin n))) Matrix.PosSemidef.one L 0
    simp only [map_zero, zero_add, Matrix.mul_one] at hmap
    rw [hmap, factorLoadingMatrix_mul_transpose n hρ0 hρ1.le] at h1
    have heq : (fun ω ↦ L.toEuclideanLin (WithLp.toLp 2 fun u ↦ W u ω) + 0) =
        fun ω ↦ WithLp.toLp 2 (Z ω) := by
      ext ω i
      have hi := congrFun (hLZ (WithLp.toLp 2 fun u ↦ W u ω)) i
      simpa only [Z, W, Option.elim'_some, Option.elim'_none] using hi
    rwa [heq] at h1
  have hprob_eq_mg :
      P.real {ω | ∀ i : Fin n, Z ω i < -stdNormInvCDF p} =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrelationMatrix n ρ)).real
          {y | ∀ i : Fin n, y i < -stdNormInvCDF p} := by
    set U : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i : Fin n, y i < -stdNormInvCDF p}
    have hU_meas : MeasurableSet U := by
      have hEq : U = WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin n ↦ Set.Iio (-stdNormInvCDF p)) :=
        by ext y; simp [U]
      rw [hEq]
      exact (WithLp.measurable_ofLp 2 _) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio)
    have hpre : {ω | ∀ i : Fin n, Z ω i < -stdNormInvCDF p} =
        (fun ω ↦ WithLp.toLp 2 (Z ω)) ⁻¹' U := by
      ext ω; simp [U]
    rw [hpre, Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hZ_gauss.aemeasurable hU_meas, hZ_gauss.map_eq]
  have hprod_law : P.map (fun ω ↦ (X ω, fun i ↦ Y i ω)) =
      (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    let e := optionProdEquiv n
    have hmap_e : P.map (fun ω ↦ (X ω, fun i ↦ Y i ω)) = (P.map (fun ω u ↦ W u ω)).map e := by
      have hcomp : (fun ω ↦ (X ω, fun i ↦ Y i ω)) = e ∘ (fun ω u ↦ W u ω) := rfl
      rw [hcomp, ← e.measurable.aemeasurable.map_map_of_aemeasurable hW_aem]
    have hpi_e : (Measure.pi fun _ : Option (Fin n) ↦ gaussianReal 0 1).map e =
        (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
      rw [← map_optionProdEquiv_symm_pi n, Measure.map_map e.measurable e.symm.measurable,
        e.self_comp_symm, Measure.map_id]
    rw [hmap_e, hW_pi, hpi_e]
  have hcdf_eq_prob : vasicekBinomialCDF n 0 p ρ =
      P.real {ω | ∀ i : Fin n, Z ω i < -stdNormInvCDF p} := by
    set g : ℝ → ℝ := fun x ↦ √(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)
    set E : Set (ℝ × (Fin n → ℝ)) := {q | ∀ i : Fin n, q.2 i < g q.1}
    have hE_meas : MeasurableSet E := by
      have hEq : E = ⋂ i : Fin n, {q : ℝ × (Fin n → ℝ) | q.2 i < g q.1} := by ext q; simp [E]
      rw [hEq]
      refine MeasurableSet.iInter fun i ↦ measurableSet_lt ?_ ?_
      · exact (measurable_pi_apply i).comp measurable_snd
      · fun_prop
    have h1m : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ1)
    have hpre : {ω | ∀ i : Fin n, Z ω i < -stdNormInvCDF p} =
        (fun ω ↦ (X ω, fun i ↦ Y i ω)) ⁻¹' E := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, Z, E]
      refine forall_congr' fun i ↦ ?_
      dsimp only [g]
      rw [sub_lt_iff_lt_add', ← lt_div_iff₀' h1m, Real.sqrt_div hρ0]
      constructor <;> intro h <;> linarith [show (√ρ * X ω + -stdNormInvCDF p) / √(1 - ρ) =
        √ρ / √(1 - ρ) * X ω - stdNormInvCDF p / √(1 - ρ) by ring]
    have hXY_meas : AEMeasurable (fun ω ↦ (X ω, fun i ↦ Y i ω)) P :=
      hX.aemeasurable.prodMk (AEMeasurable.of_eval fun i ↦ (hY i).aemeasurable)
    have hsec : ∀ x : ℝ, (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (Prod.mk x ⁻¹' E) =
        ENNReal.ofReal ((stdNormCDF (g x)) ^ n) := by
      intro x
      have hsec_eq : Prod.mk x ⁻¹' E = Set.pi Set.univ (fun _ : Fin n ↦ Set.Iio (g x)) := by
        ext y; simp [E]
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [hsec_eq, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
        measure_congr Iio_ae_eq_Iic, ← ofReal_measureReal, ← cdf_eq_real, ← stdNormCDF_apply,
        ← ENNReal.ofReal_pow (stdNormCDF_pos _).le]
    have hmeas_g : Measurable (fun x ↦ (stdNormCDF (g x)) ^ n) :=
      ((continuous_stdNormCDF.comp (by fun_prop)).pow n).measurable
    rw [vasicekBinomialCDF_zero_k_eq_integral n hρ0 hρ1 p]
    simp_rw [stdNormPDF_apply]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦
        mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (pow_nonneg (stdNormCDF_pos _).le n))
        ((measurable_gaussianPDFReal 0 1).mul hmeas_g).aestronglyMeasurable,
      hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hXY_meas hE_meas,
      hprod_law, Measure.prod_apply hE_meas]
    simp_rw [hsec]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDFReal 0 1).ennreal_ofReal
        hmeas_g.ennreal_ofReal]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    rfl
  have hbridge := multivariateGaussian_equicorrelation_Iio_and_cdf hn hρ0 hρ1 (-stdNormInvCDF p)
  exact ⟨hcdf_eq_prob, hprob_eq_mg.trans hbridge.1, hbridge.2⟩

/-! ### Symmetry and Moment-Generating / Probability-Generating Functions -/

/-- Complement symmetry of the Vasicek moment and equicorrelation copula at `k = 0`
(Section 3, line 480). -/
theorem vasicekBinomialCDF_zero_k_symm {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    (∫ ω, (stdNormCDF (-√(ρ / (1 - ρ)) * X ω + stdNormInvCDF p / √(1 - ρ))) ^ n ∂P =
        ProbabilityTheory.multivariateGaussianCDF (0 : EuclideanSpace ℝ (Fin n))
          (equicorrelationMatrix n ρ) (WithLp.toLp 2 fun _ ↦ stdNormInvCDF p)) ∧
      (ProbabilityTheory.multivariateGaussianCDF (0 : EuclideanSpace ℝ (Fin n))
          (equicorrelationMatrix n ρ) (WithLp.toLp 2 fun _ ↦ stdNormInvCDF p) =
        ∫ z in Set.pi Set.univ (fun _ : Fin n ↦ Set.Iio (stdNormInvCDF p)),
          equicorrelationGaussianPDF n ρ z) := by
  have hnegX : HasLaw (fun ω ↦ -X ω) (gaussianReal 0 1) P := by
    refine ⟨measurable_neg.comp_aemeasurable hX.aemeasurable, ?_⟩
    have hcomp : (fun ω ↦ -X ω) = Neg.neg ∘ X := rfl
    rw [hcomp, ← measurable_neg.aemeasurable.map_map_of_aemeasurable hX.aemeasurable, hX.map_eq]
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hq : -stdNormInvCDF (1 - p) = stdNormInvCDF p := by
    rw [stdNormInvCDF_one_sub hp0 hp1, neg_neg]
  have h1 :
      (∫ ω, (stdNormCDF (-√(ρ / (1 - ρ)) * X ω + stdNormInvCDF p / √(1 - ρ))) ^ n ∂P) =
        vasicekBinomialCDF n 0 (1 - p) ρ := by
    rw [vasicekBinomialCDF_zero_k_eq_expectation n hρ0 hρ1 (1 - p) hnegX]
    congr 1 with ω; congr 2
    rw [stdNormInvCDF_one_sub hp0 hp1]; ring
  let Ω₀ := ℝ × (Fin n → ℝ)
  let P₀ : Measure Ω₀ :=
    (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  have hX₀ : HasLaw (Prod.fst : Ω₀ → ℝ) (gaussianReal 0 1) P₀ :=
    ⟨measurable_fst.aemeasurable, by simp [P₀, Measure.map_fst_prod]⟩
  have hY₀ : ∀ i : Fin n, HasLaw (fun ω : Ω₀ ↦ ω.2 i) (gaussianReal 0 1) P₀ := by
    intro i
    refine ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, ?_⟩
    have hcomp : (fun ω : Ω₀ ↦ ω.2 i) = Function.eval i ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq]
  have hIndep₀ : iIndepFun (Option.elim' (Prod.fst : Ω₀ → ℝ) (fun i (ω : Ω₀) ↦ ω.2 i)) P₀ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun u ↦ by
      cases u <;> [exact hX₀.aemeasurable; exact (hY₀ _).aemeasurable]).mpr ?_
    have hpi_id : (Measure.pi fun u : Option (Fin n) ↦
        P₀.map (Option.elim' (Prod.fst : Ω₀ → ℝ) (fun i (ω : Ω₀) ↦ ω.2 i) u)) =
        Measure.pi fun _ : Option (Fin n) ↦ gaussianReal 0 1 := by
      refine Measure.pi_eq fun s _ ↦ ?_
      simp [hX₀.map_eq, fun i ↦ (hY₀ i).map_eq]
    have hcomp :
        (fun ω u ↦ Option.elim' (Prod.fst : Ω₀ → ℝ) (fun i (ω : Ω₀) ↦ ω.2 i) u ω) =
          (optionProdEquiv n).symm := by
      ext ω u; cases u <;> rfl
    rw [hpi_id, hcomp]; exact map_optionProdEquiv_symm_pi n
  have hcop := vasicekBinomialCDF_zero_k_eq_copula hn (1 - p) hρ0 hρ1 hX₀ hY₀ hIndep₀
  exact ⟨by rw [h1, hcop.1, hcop.2.1, hq], by rw [← hq, hcop.2.2]⟩

/-- Moment-generating function `M(t) = ∑_{i=0}^n \mathbb{P}(\mathcal{D} = i) e^{ti}` of the
Vasicek–binomial distribution `\eqref{dist_bin_s1}` (Section 3, line 490). -/
noncomputable def vasicekBinomialMGF (n : ℕ) (p ρ t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), vasicekBinomialPMF n i p ρ * Real.exp (t * (i : ℝ))

/-- Definitional unfolding of `vasicekBinomialMGF`. -/
theorem vasicekBinomialMGF_def (n : ℕ) (p ρ t : ℝ) :
    vasicekBinomialMGF n p ρ t =
      ∑ i ∈ Finset.range (n + 1), vasicekBinomialPMF n i p ρ * Real.exp (t * (i : ℝ)) := by rfl

private lemma integrable_stdNormPDF_mul_binomPMF (n i : ℕ) (p ρ : ℝ) :
    Integrable (fun x ↦ stdNormPDF x * binomPMF n i (vasicekTransform p ρ x)) := by
  have hmeas : Measurable (fun x ↦ binomPMF n i (vasicekTransform p ρ x)) := by
    have htr : Measurable (vasicekTransform p ρ) := by
      change Measurable (fun x ↦ vasicekTransform p ρ x)
      simp_rw [vasicekTransform_apply]
      exact continuous_stdNormCDF.measurable.comp (by fun_prop)
    simp only [binomPMF_def]
    exact ((htr.pow_const i).const_mul _).mul ((measurable_const.sub htr).pow_const (n - i))
  have hbound : ∀ x : ℝ, ‖binomPMF n i (vasicekTransform p ρ x)‖ ≤ (n.choose i : ℝ) := by
    intro x
    have h0 : 0 ≤ vasicekTransform p ρ x := by
      rw [vasicekTransform_apply]; exact (stdNormCDF_pos _).le
    have h1 : vasicekTransform p ρ x ≤ 1 := by
      rw [vasicekTransform_apply]; exact (stdNormCDF_lt_one _).le
    have hnonneg : 0 ≤ binomPMF n i (vasicekTransform p ρ x) := by
      rw [binomPMF_apply]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 i))
        (pow_nonneg (sub_nonneg.mpr h1) (n - i))
    rw [Real.norm_of_nonneg hnonneg, binomPMF_apply]
    calc
      (n.choose i : ℝ) * (vasicekTransform p ρ x) ^ i * (1 - vasicekTransform p ρ x) ^ (n - i)
        ≤ (n.choose i : ℝ) * 1 ^ i * 1 ^ (n - i) := by gcongr; linarith
      _ = (n.choose i : ℝ) := by simp
  have hstd : Integrable stdNormPDF := by
    simpa only [stdNormPDF_def] using integrable_gaussianPDFReal 0 1
  exact (hstd.bdd_mul hmeas.aestronglyMeasurable (ae_of_all _ hbound)).congr
    (ae_of_all _ fun x ↦ mul_comm _ _)

private lemma sum_integral_eq_integral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∑ i ∈ s, ∫ x, f i x) = ∫ x, ∑ i ∈ s, f i x := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i)) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        have h1 : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
          funext fun x ↦ Finset.sum_insert ha
        rw [h1]
        exact (ht a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hs : ∀ i ∈ s, Integrable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, ih hs,
        ← integral_add (hf a (Finset.mem_insert_self a s)) (hint s hs)]
      simp_rw [Finset.sum_insert ha]

/-- Closed-form integral representation of the moment-generating function `M(t)` of the
Vasicek–binomial distribution `\eqref{dist_bin_s1}` (Section 3, lines 490–493). -/
theorem vasicekBinomialMGF_eq (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p t : ℝ) :
    vasicekBinomialMGF n p ρ t =
      ∫ x, stdNormPDF x *
        (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)) +
          stdNormCDF (-√(ρ / (1 - ρ)) * x + stdNormInvCDF p / √(1 - ρ)) *
            Real.exp t) ^ n := by
  rw [vasicekBinomialMGF_def]
  simp_rw [vasicekBinomialPMF_def, ← integral_mul_const]
  rw [sum_integral_eq_integral_sum _ _
    fun i _ ↦ (integrable_stdNormPDF_mul_binomPMF n i p ρ).mul_const _]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  set q := vasicekTransform p ρ x
  have h1q : 1 - q = stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)) :=
    one_sub_vasicekTransform hρ0 hρ1 p x
  have hq : q = stdNormCDF (-√(ρ / (1 - ρ)) * x + stdNormInvCDF p / √(1 - ρ)) := by
    dsimp only [q]
    rw [vasicekTransform_apply]
    congr 1
    rw [Real.sqrt_div hρ0]; ring
  rw [← h1q, ← hq]
  have hsum :
      (∑ i ∈ Finset.range (n + 1), binomPMF n i q * Real.exp (t * (i : ℝ))) =
        ∑ i ∈ Finset.range (n + 1),
          (q * Real.exp t) ^ i * (1 - q) ^ (n - i) * (n.choose i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [binomPMF_apply, mul_pow, ← Real.exp_nat_mul]; ring
  rw [hsum, ← add_pow (q * Real.exp t) (1 - q) n, add_comm]

/-- Expectation representation of the moment-generating function `M(t)` of `\eqref{dist_bin_s1}`
(Section 3, lines 491–494). -/
theorem vasicekBinomialMGF_eq_expectation (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (p t : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) :
    vasicekBinomialMGF n p ρ t =
      ∫ ω,
        (stdNormCDF (√(ρ / (1 - ρ)) * X ω - stdNormInvCDF p / √(1 - ρ)) +
          stdNormCDF (-√(ρ / (1 - ρ)) * X ω + stdNormInvCDF p / √(1 - ρ)) *
            Real.exp t) ^ n ∂P := by
  have hf : StronglyMeasurable
      (fun x : ℝ ↦
        (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)) +
          stdNormCDF (-√(ρ / (1 - ρ)) * x + stdNormInvCDF p / √(1 - ρ)) *
            Real.exp t) ^ n) :=
    (((continuous_stdNormCDF.comp (by fun_prop)).add
      ((continuous_stdNormCDF.comp (by fun_prop)).mul continuous_const)).pow n).stronglyMeasurable
  have hcomp := hX.integral_comp hf.aestronglyMeasurable
  simp only [Function.comp_apply] at hcomp
  rw [vasicekBinomialMGF_eq n hρ0 hρ1 p t, hcomp,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [stdNormPDF_apply, smul_eq_mul]

/-- Probability-generating function `M(\log s)` for `s > 0` (Section 3, line 494). -/
theorem vasicekBinomialPGF_eq (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (p : ℝ) {s : ℝ} (hs : 0 < s) :
    vasicekBinomialMGF n p ρ (Real.log s) =
      ∫ x, stdNormPDF x *
        (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)) +
          stdNormCDF (-√(ρ / (1 - ρ)) * x + stdNormInvCDF p / √(1 - ρ)) * s) ^ n := by
  rw [vasicekBinomialMGF_eq n hρ0 hρ1 p (Real.log s), Real.exp_log hs]

end Papers.arxiv_2303_06148
