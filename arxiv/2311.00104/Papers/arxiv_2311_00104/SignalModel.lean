module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Sundar Aditya, Bruno Clerckx,
   "Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power
   Transfer", arXiv:2311.00104 (v1), https://arxiv.org/abs/2311.00104. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeightedRKHS
public import PaperLib.Probability.Moments.GaussianQuadraticForm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# System and Signal Model for Multi-functional OFDM ISCAP

This module formalizes the complex Gaussian input definitions, realification and covariance/power
matrices, CP-OFDM time-domain synthesis, baseband/RF signals, and Nyquist and half-sample
multipath channel sampling identities from `RadComPow_double_column.tex` (§I-E and §II-A–II-B).

## Main declarations

* `Papers.arxiv_2311_00104.IsComplexGaussian`, `IsSymmComplexGaussian`, `IsCSCG`,
  `IsAsymmComplexGaussian`, `isSymmComplexGaussian_iff_not_asymm`, and non-vacuity witnesses.
* `Papers.arxiv_2311_00104.complexToRealVec`, `realToComplexVec`, `ofdmMeanVec`,
  `ofdmVarVec`, `ofdmPowerVec`, `ofdmUMat`, `ofdmPMat`, and PSD/symmetry/diagonal lemmas.
* `Papers.arxiv_2311_00104.IsOfdmInput`, `eq_Gaussian_power_define`, `exists_isOfdmInput`.
* `Papers.arxiv_2311_00104.sincPi`, `sincPi_def`, `sincPi_intCast`, `fRow`, `idftVec`, `dftVec`,
  `xTime`, `xCP`, `xCPLinear`, `xBaseband`, `xRF`, `yRF`, `yBaseband`, `eq_CP_discrete2`,
  `eq_transmit_signal_linear`, `eq_samples01`, `aTilde`, `eq_samples`, `eq_samples_split`.

## Source correspondence

From `RadComPow_double_column.tex`:
* `def:complex_gaussian`, `def:complex_gaussian_symmetric`: `IsComplexGaussian`,
  `IsSymmComplexGaussian`, `IsCSCG`, `IsAsymmComplexGaussian`,
  `isSymmComplexGaussian_iff_not_asymm`.
* `eq_transmit_scaler`–`eq_define_P`: `complexToRealVec`, `realToComplexVec`, `ofdmMeanVec`,
  `ofdmVarVec`, `ofdmPowerVec`, `ofdmUMat`, `ofdmPMat`, `IsOfdmInput`, `eq_Gaussian_power_define`.
* `eq_CP_discrete2`–`eq_samples1_non2`: `fRow`, `idftVec`, `dftVec`, `xTime`, `xCP`,
  `eq_CP_discrete2`, `xBaseband`, `eq_transmit_signal_linear`, `xRF`, `yRF`, `yBaseband`,
  `eq_samples01`, `aTilde`, `eq_samples`, `eq_samples_split`.
-/

public section
noncomputable section

namespace Papers.arxiv_2311_00104

open MeasureTheory Matrix Finset ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory ComplexConjugate

/-! ### 1. Complex Gaussian Distributions -/

/-- A complex random variable `X` is complex Gaussian with means `(μR, μI)` and variances
`(vR, vI)` if its real and imaginary parts are independent real Gaussians with those parameters. -/
structure IsComplexGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℂ) (μR μI : ℝ) (vR vI : ℝ≥0) : Prop where
  hasLaw_re : HasLaw (fun ω ↦ (X ω).re) (gaussianReal μR vR) P
  hasLaw_im : HasLaw (fun ω ↦ (X ω).im) (gaussianReal μI vI) P
  indep : IndepFun (fun ω ↦ (X ω).re) (fun ω ↦ (X ω).im) P

section ComplexGaussianProps
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℂ} {μR μI : ℝ} {vR vI : ℝ≥0}

/-- A measure witnessing `IsComplexGaussian` is automatically a probability measure. -/
theorem IsComplexGaussian.isProbabilityMeasure (h : IsComplexGaussian P X μR μI vR vI) :
    IsProbabilityMeasure P :=
  h.hasLaw_re.isProbabilityMeasure

/-- A complex Gaussian random variable is `P`-a.e. measurable. -/
theorem IsComplexGaussian.aemeasurable (h : IsComplexGaussian P X μR μI vR vI) :
    AEMeasurable X P := by
  have hX : X = fun ω ↦ ((X ω).re : ℂ) + ((X ω).im : ℂ) * Complex.I :=
    funext fun ω ↦ (Complex.re_add_im (X ω)).symm
  rw [hX]
  exact (Complex.continuous_ofReal.measurable.comp_aemeasurable h.hasLaw_re.aemeasurable).add
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable
      h.hasLaw_im.aemeasurable).mul_const Complex.I)

/-- A complex Gaussian random variable belongs to `L^p(P)` for every finite `p`. -/
theorem IsComplexGaussian.memLp (h : IsComplexGaussian P X μR μI vR vI) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp X p P := by
  have hX : X = fun ω ↦ ((X ω).re : ℂ) + ((X ω).im : ℂ) * Complex.I :=
    funext fun ω ↦ (Complex.re_add_im (X ω)).symm
  have hre := Complex.ofRealCLM.comp_memLp' (h.hasLaw_re.memLp (memLp_id_gaussianReal' p hp))
  have him := (Complex.ofRealCLM.comp_memLp'
    (h.hasLaw_im.memLp (memLp_id_gaussianReal' p hp))).mul_const Complex.I
  rw [hX]; exact hre.add him

end ComplexGaussianProps

/-- Symmetric complex Gaussian distribution with shared mean `μ` and component variances `v / 2`. -/
def IsSymmComplexGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℂ) (μ : ℝ) (v : ℝ≥0) : Prop :=
  IsComplexGaussian P X μ μ (v / 2) (v / 2)

theorem isSymmComplexGaussian_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℂ) (μ : ℝ) (v : ℝ≥0) :
    IsSymmComplexGaussian P X μ v = IsComplexGaussian P X μ μ (v / 2) (v / 2) := by rfl

/-- Circularly symmetric complex Gaussian (CSCG) distribution with zero mean and variance `v`. -/
def IsCSCG {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℂ) (v : ℝ≥0) : Prop :=
  IsSymmComplexGaussian P X 0 v

theorem isCSCG_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℂ) (v : ℝ≥0) :
    IsCSCG P X v = IsSymmComplexGaussian P X 0 v := by rfl

/-- Every CSCG random variable is symmetric complex Gaussian with mean zero. -/
theorem isCSCG_isSymmComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ≥0} (h : IsCSCG P X v) : IsSymmComplexGaussian P X 0 v := h

/-- Asymmetric complex Gaussian distribution: real and imaginary means or variances differ. -/
def IsAsymmComplexGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℂ) (μR μI : ℝ) (vR vI : ℝ≥0) : Prop :=
  IsComplexGaussian P X μR μI vR vI ∧ (μR ≠ μI ∨ vR ≠ vI)

theorem isAsymmComplexGaussian_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℂ) (μR μI : ℝ) (vR vI : ℝ≥0) :
    IsAsymmComplexGaussian P X μR μI vR vI =
      (IsComplexGaussian P X μR μI vR vI ∧ (μR ≠ μI ∨ vR ≠ vI)) := by rfl

section ComplexGaussianEquiv
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℂ} {μR μI : ℝ} {vR vI : ℝ≥0}

/-- Given a complex Gaussian `X`, `X` is asymmetric iff its mean/variance parameters differ. -/
theorem isAsymmComplexGaussian_iff_ne (h : IsComplexGaussian P X μR μI vR vI) :
    IsAsymmComplexGaussian P X μR μI vR vI ↔ μR ≠ μI ∨ vR ≠ vI :=
  ⟨fun hA ↦ hA.2, fun hne ↦ ⟨h, hne⟩⟩

/-- Given a complex Gaussian `X`, `X` is asymmetric iff no symmetric `(μ, v)` matches. -/
theorem isAsymmComplexGaussian_iff_not_exists_symm (h : IsComplexGaussian P X μR μI vR vI) :
    IsAsymmComplexGaussian P X μR μI vR vI ↔
      ¬ ∃ μ v, μR = μ ∧ μI = μ ∧ vR = v / 2 ∧ vI = v / 2 := by
  rw [isAsymmComplexGaussian_iff_ne h]
  constructor
  · rintro (hne | hne) ⟨μ, v, h1, h2, h3, h4⟩
    · exact hne (h1.trans h2.symm)
    · exact hne (h3.trans h4.symm)
  · intro hnot
    by_contra! hboth
    exact hnot ⟨μR, 2 * vR, rfl, hboth.1.symm, (mul_div_cancel_left₀ vR two_ne_zero).symm,
      hboth.2.symm.trans (mul_div_cancel_left₀ vR two_ne_zero).symm⟩

/-- Given a complex Gaussian `X`, `X` is symmetric for some `(μ, v)` iff `X` is not asymmetric. -/
theorem isSymmComplexGaussian_iff_not_asymm (h : IsComplexGaussian P X μR μI vR vI) :
    (∃ μ v, μR = μ ∧ μI = μ ∧ vR = v / 2 ∧ vI = v / 2 ∧ IsSymmComplexGaussian P X μ v) ↔
      ¬ IsAsymmComplexGaussian P X μR μI vR vI := by
  rw [isAsymmComplexGaussian_iff_not_exists_symm h, not_not]
  constructor
  · rintro ⟨μ, v, h1, h2, h3, h4, _⟩; exact ⟨μ, v, h1, h2, h3, h4⟩
  · rintro ⟨μ, v, h1, h2, h3, h4⟩
    refine ⟨μ, v, h1, h2, h3, h4, ?_⟩
    rw [isSymmComplexGaussian_def]; rw [h1, h2, h3, h4] at h; exact h

end ComplexGaussianEquiv

/-- Non-vacuity: existence of a complex Gaussian random variable for any `(μR, μI, vR, vI)`. -/
theorem exists_isComplexGaussian (μR μI : ℝ) (vR vI : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → ℂ),
      IsProbabilityMeasure P ∧ IsComplexGaussian P X μR μI vR vI := by
  let P : Measure (ℝ × ℝ) := (gaussianReal μR vR).prod (gaussianReal μI vI)
  refine ⟨ℝ × ℝ, inferInstance, P, fun p ↦ ⟨p.1, p.2⟩, inferInstance, ?_⟩
  have hre : HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal μR vR) P :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have him : HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal μI vI) P :=
    MeasureTheory.measurePreserving_snd.hasLaw
  exact ⟨hre, him, (indepFun_iff_hasLaw_prodMk_prod hre him).mpr HasLaw.id⟩

/-- Non-vacuity: existence of a symmetric complex Gaussian random variable for any `(μ, v)`. -/
theorem exists_isSymmComplexGaussian (μ : ℝ) (v : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → ℂ),
      IsProbabilityMeasure P ∧ IsSymmComplexGaussian P X μ v :=
  exists_isComplexGaussian μ μ (v / 2) (v / 2)

/-- Non-vacuity: existence of a CSCG random variable for any `v`. -/
theorem exists_isCSCG (v : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → ℂ),
      IsProbabilityMeasure P ∧ IsCSCG P X v :=
  exists_isSymmComplexGaussian 0 v

/-- Non-vacuity: existence of an asymmetric complex Gaussian for `μR ≠ μI ∨ vR ≠ vI`. -/
theorem exists_isAsymmComplexGaussian (μR μI : ℝ) (vR vI : ℝ≥0) (h : μR ≠ μI ∨ vR ≠ vI) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → ℂ),
      IsProbabilityMeasure P ∧ IsAsymmComplexGaussian P X μR μI vR vI := by
  obtain ⟨Ω, mΩ, P, X, hP, hCG⟩ := exists_isComplexGaussian μR μI vR vI
  exact ⟨Ω, mΩ, P, X, hP, hCG, h⟩

/-! ### 2. Realification and OFDM Input Model -/

/-- Stacked real vector `[Re(x)ᵀ, Im(x)ᵀ]ᵀ` indexed by `Fin 2 × Fin K`. -/
def complexToRealVec {K : ℕ} (x : Fin K → ℂ) : Fin 2 × Fin K → ℝ :=
  fun i ↦ if i.1 = 0 then (x i.2).re else (x i.2).im
theorem complexToRealVec_def {K : ℕ} (x : Fin K → ℂ) :
    complexToRealVec x = fun i ↦ if i.1 = 0 then (x i.2).re else (x i.2).im := by rfl
@[simp] theorem complexToRealVec_apply {K : ℕ} (x : Fin K → ℂ) (i : Fin 2 × Fin K) :
    complexToRealVec x i = if i.1 = 0 then (x i.2).re else (x i.2).im := by rfl
theorem complexToRealVec_zero {K : ℕ} (x : Fin K → ℂ) (k : Fin K) :
    complexToRealVec x (0, k) = (x k).re := by rfl
theorem complexToRealVec_one {K : ℕ} (x : Fin K → ℂ) (k : Fin K) :
    complexToRealVec x (1, k) = (x k).im := by simp

/-- Inverse realification mapping a `Fin 2 × Fin K` real vector back to `Fin K → ℂ`. -/
def realToComplexVec {K : ℕ} (v : Fin 2 × Fin K → ℝ) : Fin K → ℂ :=
  fun k ↦ (v (0, k) : ℂ) + Complex.I * (v (1, k) : ℂ)
theorem realToComplexVec_def {K : ℕ} (v : Fin 2 × Fin K → ℝ) :
    realToComplexVec v = fun k ↦ (v (0, k) : ℂ) + Complex.I * (v (1, k) : ℂ) := by rfl
@[simp] theorem realToComplexVec_apply {K : ℕ} (v : Fin 2 × Fin K → ℝ) (k : Fin K) :
    realToComplexVec v k = (v (0, k) : ℂ) + Complex.I * (v (1, k) : ℂ) := by rfl
@[simp] theorem realToComplexVec_complexToRealVec {K : ℕ} (x : Fin K → ℂ) :
    realToComplexVec (complexToRealVec x) = x := by
  ext k; apply Complex.ext <;> simp
@[simp] theorem complexToRealVec_realToComplexVec {K : ℕ} (v : Fin 2 × Fin K → ℝ) :
    complexToRealVec (realToComplexVec v) = v := by
  ext ⟨j, k⟩; fin_cases j <;> simp

/-- Stacked OFDM symbol mean vector `[μRᵀ, μIᵀ]ᵀ`. -/
def ofdmMeanVec {K : ℕ} (μR μI : Fin K → ℝ) : Fin 2 × Fin K → ℝ :=
  fun i ↦ if i.1 = 0 then μR i.2 else μI i.2
theorem ofdmMeanVec_def {K : ℕ} (μR μI : Fin K → ℝ) :
    ofdmMeanVec μR μI = fun i ↦ if i.1 = 0 then μR i.2 else μI i.2 := by rfl
@[simp] theorem ofdmMeanVec_apply {K : ℕ} (μR μI : Fin K → ℝ) (i : Fin 2 × Fin K) :
    ofdmMeanVec μR μI i = if i.1 = 0 then μR i.2 else μI i.2 := by rfl
theorem ofdmMeanVec_zero {K : ℕ} (μR μI : Fin K → ℝ) (k : Fin K) :
    ofdmMeanVec μR μI (0, k) = μR k := by rfl
theorem ofdmMeanVec_one {K : ℕ} (μR μI : Fin K → ℝ) (k : Fin K) :
    ofdmMeanVec μR μI (1, k) = μI k := by simp

/-- Stacked OFDM symbol variance vector `[vRᵀ, vIᵀ]ᵀ` in `ℝ≥0`. -/
def ofdmVarVec {K : ℕ} (vR vI : Fin K → ℝ≥0) : Fin 2 × Fin K → ℝ≥0 :=
  fun i ↦ if i.1 = 0 then vR i.2 else vI i.2
theorem ofdmVarVec_def {K : ℕ} (vR vI : Fin K → ℝ≥0) :
    ofdmVarVec vR vI = fun i ↦ if i.1 = 0 then vR i.2 else vI i.2 := by rfl
@[simp] theorem ofdmVarVec_apply {K : ℕ} (vR vI : Fin K → ℝ≥0) (i : Fin 2 × Fin K) :
    ofdmVarVec vR vI i = if i.1 = 0 then vR i.2 else vI i.2 := by rfl
theorem ofdmVarVec_zero {K : ℕ} (vR vI : Fin K → ℝ≥0) (k : Fin K) :
    ofdmVarVec vR vI (0, k) = vR k := by rfl
theorem ofdmVarVec_one {K : ℕ} (vR vI : Fin K → ℝ≥0) (k : Fin K) :
    ofdmVarVec vR vI (1, k) = vI k := by simp

/-- Real-valued stacked OFDM symbol variance vector. -/
def ofdmVarRealVec {K : ℕ} (vR vI : Fin K → ℝ≥0) : Fin 2 × Fin K → ℝ :=
  fun i ↦ (ofdmVarVec vR vI i : ℝ)
theorem ofdmVarRealVec_def {K : ℕ} (vR vI : Fin K → ℝ≥0) :
    ofdmVarRealVec vR vI = fun i ↦ (ofdmVarVec vR vI i : ℝ) := by rfl
@[simp] theorem ofdmVarRealVec_apply {K : ℕ} (vR vI : Fin K → ℝ≥0) (i : Fin 2 × Fin K) :
    ofdmVarRealVec vR vI i = (ofdmVarVec vR vI i : ℝ) := by rfl

/-- Stacked OFDM subcarrier power vector `μ_i ^ 2 + v_i`. -/
def ofdmPowerVec {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) : Fin 2 × Fin K → ℝ :=
  fun i ↦ ofdmMeanVec μR μI i ^ 2 + (ofdmVarVec vR vI i : ℝ)
theorem ofdmPowerVec_def {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    ofdmPowerVec μR μI vR vI =
      fun i ↦ ofdmMeanVec μR μI i ^ 2 + (ofdmVarVec vR vI i : ℝ) := by rfl
@[simp] theorem ofdmPowerVec_apply {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0)
    (i : Fin 2 × Fin K) :
    ofdmPowerVec μR μI vR vI i = ofdmMeanVec μR μI i ^ 2 + (ofdmVarVec vR vI i : ℝ) := by rfl

/-- Rank-one symbol mean matrix `U = μ μᵀ`. -/
def ofdmUMat {K : ℕ} (μR μI : Fin K → ℝ) : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.vecMulVec (ofdmMeanVec μR μI) (ofdmMeanVec μR μI)
theorem ofdmUMat_def {K : ℕ} (μR μI : Fin K → ℝ) :
    ofdmUMat μR μI = Matrix.vecMulVec (ofdmMeanVec μR μI) (ofdmMeanVec μR μI) := by rfl
@[simp] theorem ofdmUMat_apply {K : ℕ} (μR μI : Fin K → ℝ) (i j : Fin 2 × Fin K) :
    ofdmUMat μR μI i j = ofdmMeanVec μR μI i * ofdmMeanVec μR μI j := by rfl

/-- Power allocation matrix `P = μ μᵀ + diag(σ)`. -/
def ofdmPMat {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  ofdmUMat μR μI + Matrix.diagonal (ofdmVarRealVec vR vI)
theorem ofdmPMat_def {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    ofdmPMat μR μI vR vI = ofdmUMat μR μI + Matrix.diagonal (ofdmVarRealVec vR vI) := by rfl
@[simp] theorem ofdmPMat_apply {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0)
    (i j : Fin 2 × Fin K) :
    ofdmPMat μR μI vR vI i j =
      ofdmUMat μR μI i j + if i = j then ofdmVarRealVec vR vI i else 0 := by
  simp [ofdmPMat, Matrix.diagonal_apply]

/-- `ofdmUMat` is positive semidefinite. -/
theorem ofdmUMat_posSemidef {K : ℕ} (μR μI : Fin K → ℝ) : (ofdmUMat μR μI).PosSemidef := by
  simpa [ofdmUMat] using Matrix.posSemidef_vecMulVec_self_star (ofdmMeanVec μR μI)

/-- `ofdmUMat` is symmetric. -/
theorem ofdmUMat_isSymm {K : ℕ} (μR μI : Fin K → ℝ) : (ofdmUMat μR μI).IsSymm :=
  (ofdmUMat_posSemidef μR μI).isHermitian.isSymm

/-- `ofdmPMat` is positive semidefinite. -/
theorem ofdmPMat_posSemidef {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    (ofdmPMat μR μI vR vI).PosSemidef :=
  (ofdmUMat_posSemidef μR μI).add (Matrix.PosSemidef.diagonal fun _ ↦ NNReal.coe_nonneg _)

/-- `ofdmPMat` is symmetric. -/
theorem ofdmPMat_isSymm {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    (ofdmPMat μR μI vR vI).IsSymm :=
  (ofdmPMat_posSemidef μR μI vR vI).isHermitian.isSymm

/-- Diagonal entries of `ofdmUMat` equal squared symbol means. -/
theorem ofdmUMat_diag {K : ℕ} (μR μI : Fin K → ℝ) :
    (ofdmUMat μR μI).diag = fun i ↦ ofdmMeanVec μR μI i ^ 2 := by
  ext i; simp only [Matrix.diag_apply, ofdmUMat_apply, sq]

/-- Diagonal entries of `ofdmPMat` equal the OFDM subcarrier power vector. -/
theorem ofdmPMat_diag {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    (ofdmPMat μR μI vR vI).diag = ofdmPowerVec μR μI vR vI := by
  ext i
  simp only [Matrix.diag_apply, ofdmPMat_apply, ofdmUMat_apply, ofdmVarRealVec_apply,
    ofdmPowerVec_apply, ↓reduceIte, sq]

/-- An OFDM input array `X : Ω → Fin M → Fin K → ℂ` has independent complex Gaussian real and
imaginary parts across all `(m, k)` with stationary spectrum `(μR, μI, vR, vI)` across symbols. -/
structure IsOfdmInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M K : ℕ} (X : Ω → Fin M → Fin K → ℂ)
    (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) : Prop where
  isComplexGaussian : ∀ m k, IsComplexGaussian P (fun ω ↦ X ω m k) (μR k) (μI k) (vR k) (vI k)
  iIndep : iIndepFun (fun (p : Fin M × Fin 2 × Fin K) ω ↦ complexToRealVec (X ω p.1) p.2) P

section OfdmInputProps
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
  {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ} {vR vI : Fin K → ℝ≥0}

/-- `P` is a probability measure whenever `IsOfdmInput` holds. -/
theorem IsOfdmInput.isProbabilityMeasure (h : IsOfdmInput P X μR μI vR vI) :
    IsProbabilityMeasure P :=
  h.iIndep.isProbabilityMeasure

/-- Mutual independence of the real/imaginary coordinates of a single OFDM symbol `m`. -/
theorem IsOfdmInput.iIndep_symbol (h : IsOfdmInput P X μR μI vR vI) (m : Fin M) :
    iIndepFun (fun i ω ↦ complexToRealVec (X ω m) i) P :=
  h.iIndep.precomp (g := fun i : Fin 2 × Fin K ↦ (m, i)) fun _ _ hij ↦ (Prod.mk.inj hij).2

/-- Marginal Gaussian law of each stacked real/imaginary coordinate of symbol `m`. -/
theorem IsOfdmInput.hasLaw_realCoord (h : IsOfdmInput P X μR μI vR vI)
    (m : Fin M) (i : Fin 2 × Fin K) :
    HasLaw (fun ω ↦ complexToRealVec (X ω m) i)
      (gaussianReal (ofdmMeanVec μR μI i) (ofdmVarVec vR vI i)) P := by
  rcases i with ⟨j, k⟩
  fin_cases j
  · exact (h.isComplexGaussian m k).hasLaw_re
  · simpa using (h.isComplexGaussian m k).hasLaw_im

/-- `P`-a.e. measurability of each real/imaginary coordinate of symbol `m`. -/
theorem IsOfdmInput.aemeasurable_realCoord (h : IsOfdmInput P X μR μI vR vI)
    (m : Fin M) (i : Fin 2 × Fin K) :
    AEMeasurable (fun ω ↦ complexToRealVec (X ω m) i) P :=
  (h.hasLaw_realCoord m i).aemeasurable

/-- Every real/imaginary coordinate of symbol `m` lies in `L^p(P)` for finite `p`. -/
theorem IsOfdmInput.memLp_realCoord (h : IsOfdmInput P X μR μI vR vI)
    (m : Fin M) (i : Fin 2 × Fin K) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ complexToRealVec (X ω m) i) p P :=
  (h.hasLaw_realCoord m i).memLp (memLp_id_gaussianReal' p hp)

/-- Joint mutual independence across all real coordinates of two distinct symbols `m₁ ≠ m₂`. -/
theorem IsOfdmInput.iIndep_pair (h : IsOfdmInput P X μR μI vR vI) {m₁ m₂ : Fin M}
    (hm : m₁ ≠ m₂) :
    iIndepFun (fun (s : (Fin 2 × Fin K) ⊕ (Fin 2 × Fin K)) ω ↦
      Sum.elim (complexToRealVec (X ω m₁)) (complexToRealVec (X ω m₂)) s) P := by
  let g : (Fin 2 × Fin K) ⊕ (Fin 2 × Fin K) → Fin M × Fin 2 × Fin K :=
    Sum.elim (fun i ↦ (m₁, i)) (fun i ↦ (m₂, i))
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) hij <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hij
    · exact congrArg Sum.inl hij.2
    · exact absurd hij.1 hm
    · exact absurd hij.1.symm hm
    · exact congrArg Sum.inr hij.2
  exact (h.iIndep.precomp hg).congr fun s ↦ by cases s <;> exact .of_forall fun _ ↦ rfl

/-- Pairwise independence between distinct OFDM symbol vectors `complexToRealVec (X ω m₁)` and
`complexToRealVec (X ω m₂)`. -/
theorem IsOfdmInput.indepFun_symbol (h : IsOfdmInput P X μR μI vR vI) {m₁ m₂ : Fin M}
    (hm : m₁ ≠ m₂) :
    IndepFun (fun ω ↦ complexToRealVec (X ω m₁)) (fun ω ↦ complexToRealVec (X ω m₂)) P := by
  let S : Finset (Fin M × Fin 2 × Fin K) := Finset.univ.image (fun i ↦ (m₁, i))
  let T : Finset (Fin M × Fin 2 × Fin K) := Finset.univ.image (fun i ↦ (m₂, i))
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun p hpS hpT ↦ by
    rcases Finset.mem_image.mp hpS with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hpT with ⟨j, _, hj⟩
    exact hm (Prod.mk.inj (hi.trans hj.symm)).1
  have hset := h.iIndep.indepFun_finset₀ S T hdisj fun p ↦ h.aemeasurable_realCoord p.1 p.2
  let φ₁ : (S → ℝ) → (Fin 2 × Fin K → ℝ) :=
    fun f i ↦ f ⟨(m₁, i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let φ₂ : (T → ℝ) → (Fin 2 × Fin K → ℝ) :=
    fun f i ↦ f ⟨(m₂, i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact hset.comp hφ₁ hφ₂

/-- Second moment of each real/imaginary coordinate of symbol `m`. -/
theorem IsOfdmInput.integral_realCoord_sq (h : IsOfdmInput P X μR μI vR vI)
    (m : Fin M) (i : Fin 2 × Fin K) :
    ∫ ω, complexToRealVec (X ω m) i ^ 2 ∂P = ofdmPowerVec μR μI vR vI i := by
  have hcomp : ∫ ω, complexToRealVec (X ω m) i ^ 2 ∂P =
      ∫ x : ℝ, x ^ 2 ∂gaussianReal (ofdmMeanVec μR μI i) (ofdmVarVec vR vI i) :=
    (h.hasLaw_realCoord m i).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal, ofdmPowerVec_apply, add_comm]

/-- Average power on the real part of subcarrier `k`. -/
theorem IsOfdmInput.integral_re_sq (h : IsOfdmInput P X μR μI vR vI) (m : Fin M) (k : Fin K) :
    ∫ ω, (X ω m k).re ^ 2 ∂P = (μR k) ^ 2 + (vR k : ℝ) := by
  simpa using h.integral_realCoord_sq m (0, k)

/-- Average power on the imaginary part of subcarrier `k`. -/
theorem IsOfdmInput.integral_im_sq (h : IsOfdmInput P X μR μI vR vI) (m : Fin M) (k : Fin K) :
    ∫ ω, (X ω m k).im ^ 2 ∂P = (μI k) ^ 2 + (vI k : ℝ) := by
  simpa using h.integral_realCoord_sq m (1, k)

/-- Real and imaginary subcarrier second-moment power equations for `IsOfdmInput`. -/
theorem eq_Gaussian_power_define (h : IsOfdmInput P X μR μI vR vI) (m : Fin M) (k : Fin K) :
    ∫ ω, (X ω m k).re ^ 2 ∂P = (μR k) ^ 2 + (vR k : ℝ) ∧
      ∫ ω, (X ω m k).im ^ 2 ∂P = (μI k) ^ 2 + (vI k : ℝ) :=
  ⟨h.integral_re_sq m k, h.integral_im_sq m k⟩

end OfdmInputProps

/-- Non-vacuity: existence of a probability space supporting an OFDM input array `X`. -/
theorem exists_isOfdmInput (M K : ℕ) (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → Fin M → Fin K → ℂ),
      IsProbabilityMeasure P ∧ IsOfdmInput P X μR μI vR vI := by
  let μ : Fin M × Fin 2 × Fin K → Measure ℝ :=
    fun p ↦ gaussianReal (ofdmMeanVec μR μI p.2) (ofdmVarVec vR vI p.2)
  let P : Measure (Fin M × Fin 2 × Fin K → ℝ) := Measure.pi μ
  let X : (Fin M × Fin 2 × Fin K → ℝ) → Fin M → Fin K → ℂ :=
    fun ω m k ↦ ⟨ω (m, (0, k)), ω (m, (1, k))⟩
  have hcoord : (fun (p : Fin M × Fin 2 × Fin K) ω ↦ complexToRealVec (X ω p.1) p.2) =
      fun p ω ↦ ω p := by
    ext ⟨m, j, k⟩ ω; fin_cases j <;> rfl
  have hind : iIndepFun (fun (p : Fin M × Fin 2 × Fin K) ω ↦ complexToRealVec (X ω p.1) p.2) P :=
    hcoord ▸ iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  refine ⟨Fin M × Fin 2 × Fin K → ℝ, inferInstance, P, X, inferInstance, fun m k ↦ ?_, hind⟩
  have hre : HasLaw (fun ω : Fin M × Fin 2 × Fin K → ℝ ↦ (X ω m k).re) (gaussianReal (μR k) (vR k))
      P := (measurePreserving_eval μ (m, (0, k))).hasLaw
  have him : HasLaw (fun ω : Fin M × Fin 2 × Fin K → ℝ ↦ (X ω m k).im) (gaussianReal (μI k) (vI k))
      P := (measurePreserving_eval μ (m, (1, k))).hasLaw
  have hne : (m, ((0 : Fin 2), k)) ≠ (m, ((1 : Fin 2), k)) := by simp
  exact ⟨hre, him, by simpa [complexToRealVec_zero, complexToRealVec_one] using hind.indepFun hne⟩

/-! ### 3. Time-Domain Synthesis, Cyclic Prefix, Baseband/RF Signals, and Sampling -/

/-- The `n`-th IDFT exponential row entry `exp(2π i n k / K)` for integer time index `n`. -/
def fRow (K : ℕ) (n : ℤ) (k : Fin K) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (K : ℂ))
theorem fRow_def (K : ℕ) (n : ℤ) (k : Fin K) :
    fRow K n k = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (K : ℂ)) := by rfl

/-- For `n < K`, `fRow K n` coincides with the `n`-th row of `Matrix.unnormalizedDftMatrix K`. -/
theorem fRow_nat_eq_unnormalizedDftMatrix {K n : ℕ} (hn : n < K) (k : Fin K) :
    fRow K (n : ℤ) k = Matrix.unnormalizedDftMatrix K ⟨n, hn⟩ k := by
  simp [fRow, Matrix.unnormalizedDftMatrix_apply]

/-- Periodicity of `fRow` under integer multiples of `K`. -/
theorem fRow_add_mul_nat {K : ℕ} (hK : 0 < K) (n q : ℤ) (k : Fin K) :
    fRow K (n + q * K) k = fRow K n k := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hexp :
      2 * Real.pi * Complex.I * ((n + q * K : ℤ) : ℂ) * (k : ℂ) / (K : ℂ) =
        2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (K : ℂ) +
          ((q * (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hK0]
  rw [fRow_def, fRow_def, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity of `fRow` under adding `K`. -/
theorem fRow_add_nat {K : ℕ} (hK : 0 < K) (n : ℤ) (k : Fin K) :
    fRow K (n + K) k = fRow K n k := by simpa using fRow_add_mul_nat hK n 1 k

/-- Modulo invariance of `fRow` for `0 < K`. -/
theorem fRow_emod {K : ℕ} (hK : 0 < K) (n : ℤ) (k : Fin K) :
    fRow K (n.emod K) k = fRow K n k := by
  conv_rhs => rw [← Int.emod_add_mul_ediv n K, mul_comm (K : ℤ) (n / K)]
  exact (fRow_add_mul_nat hK (n % (K : ℤ)) (n / K) k).symm

/-- Unnormalized IDFT vector `unnormalizedDftMatrix K *ᵥ u`. -/
def idftVec {K : ℕ} (u : Fin K → ℂ) : Fin K → ℂ := Matrix.unnormalizedDftMatrix K *ᵥ u
theorem idftVec_def {K : ℕ} (u : Fin K → ℂ) :
    idftVec u = Matrix.unnormalizedDftMatrix K *ᵥ u := by rfl
@[simp] theorem idftVec_apply {K : ℕ} (u : Fin K → ℂ) (n : Fin K) :
    idftVec u n = ∑ k : Fin K, Matrix.unnormalizedDftMatrix K n k * u k := by rfl

/-- Unnormalized DFT vector `(unnormalizedDftMatrix K)ᴴ *ᵥ u`. -/
def dftVec {K : ℕ} (u : Fin K → ℂ) : Fin K → ℂ := (Matrix.unnormalizedDftMatrix K)ᴴ *ᵥ u
theorem dftVec_def {K : ℕ} (u : Fin K → ℂ) :
    dftVec u = (Matrix.unnormalizedDftMatrix K)ᴴ *ᵥ u := by rfl
@[simp] theorem dftVec_apply {K : ℕ} (u : Fin K → ℂ) (n : Fin K) :
    dftVec u n = ∑ k : Fin K, (Matrix.unnormalizedDftMatrix K)ᴴ n k * u k := by rfl

/-- Discrete time-domain OFDM symbol sample at integer index `n`. -/
def xTime {K : ℕ} (xSym : Fin K → ℂ) (n : ℤ) : ℂ := ∑ k : Fin K, xSym k * fRow K n k
theorem xTime_def {K : ℕ} (xSym : Fin K → ℂ) (n : ℤ) :
    xTime xSym n = ∑ k : Fin K, xSym k * fRow K n k := by rfl

/-- Periodicity of `xTime` under shifts by `K`. -/
theorem xTime_add_nat {K : ℕ} (hK : 0 < K) (xSym : Fin K → ℂ) (n : ℤ) :
    xTime xSym (n + K) = xTime xSym n := by
  simp only [xTime_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [fRow_add_nat hK]

/-- Modulo invariance of `xTime` for `0 < K`. -/
theorem xTime_emod {K : ℕ} (hK : 0 < K) (xSym : Fin K → ℂ) (n : ℤ) :
    xTime xSym (n.emod K) = xTime xSym n := by
  simp only [xTime_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [fRow_emod hK]

/-- On `n < K`, `xTime xSym n` equals `idftVec xSym ⟨n, hn⟩`. -/
theorem xTime_nat_eq_idftVec {K n : ℕ} (hn : n < K) (xSym : Fin K → ℂ) :
    xTime xSym (n : ℤ) = idftVec xSym ⟨n, hn⟩ := by
  simp only [xTime_def, idftVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fRow_nat_eq_unnormalizedDftMatrix hn, mul_comm]

/-- Cyclic-prefix (CP) discrete OFDM sample `x_CP[n, m] = x[n - K_G, m]`. -/
def xCP (K K_G : ℕ) (xSym : Fin K → ℂ) (n : ℕ) : ℂ := xTime xSym ((n : ℤ) - (K_G : ℤ))
theorem xCP_def (K K_G : ℕ) (xSym : Fin K → ℂ) (n : ℕ) :
    xCP K K_G xSym n = xTime xSym ((n : ℤ) - (K_G : ℤ)) := by rfl

/-- Cyclic-prefix modulo formula `x_CP[n] = x[<n - K_G>_K]` for `0 < K`. -/
theorem eq_CP_discrete2 {K K_G : ℕ} (hK : 0 < K) (xSym : Fin K → ℂ) (n : ℕ) :
    xCP K K_G xSym n = xTime xSym (((n : ℤ) - (K_G : ℤ)).emod K) := by
  rw [xCP_def, xTime_emod hK]

/-- Linearly indexed CP-OFDM frame sample `x_CP[q]` for `q = m K' + n`. -/
def xCPLinear (K K_G M : ℕ) (X : Fin M → Fin K → ℂ) (q : Fin ((K + K_G) * M)) : ℂ :=
  if _hK' : K + K_G = 0 then 0
  else xCP K K_G
    (X ⟨(q : ℕ) / (K + K_G), Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using q.isLt)⟩)
    ((q : ℕ) % (K + K_G))
theorem xCPLinear_def (K K_G M : ℕ) (X : Fin M → Fin K → ℂ) (q : Fin ((K + K_G) * M)) :
    xCPLinear K K_G M X q =
      if _hK' : K + K_G = 0 then 0
      else xCP K K_G
        (X ⟨(q : ℕ) / (K + K_G), Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using q.isLt)⟩)
        ((q : ℕ) % (K + K_G)) := by rfl

/-- Value of `xCPLinear` at `q = m * (K + K_G) + n`. -/
theorem xCPLinear_eq {K K_G M : ℕ} (X : Fin M → Fin K → ℂ) (m : Fin M) (n : Fin (K + K_G))
    (hq : (m : ℕ) * (K + K_G) + (n : ℕ) < (K + K_G) * M) :
    xCPLinear K K_G M X ⟨(m : ℕ) * (K + K_G) + (n : ℕ), hq⟩ = xCP K K_G (X m) n := by
  have hK' : K + K_G ≠ 0 := Nat.ne_zero_of_lt n.isLt
  have hdiv : ((m : ℕ) * (K + K_G) + (n : ℕ)) / (K + K_G) = (m : ℕ) := by
    rw [Nat.mul_comm (m : ℕ) (K + K_G), Nat.mul_add_div (Nat.pos_of_ne_zero hK'),
      Nat.div_eq_of_lt n.isLt, add_zero]
  have hmod : ((m : ℕ) * (K + K_G) + (n : ℕ)) % (K + K_G) = (n : ℕ) := by
    rw [Nat.mul_comm (m : ℕ) (K + K_G), Nat.mul_add_mod, Nat.mod_eq_of_lt n.isLt]
  rw [xCPLinear_def, dite_eq_right_iff.mpr fun h ↦ absurd h hK']
  simp only [Fin.eta, hdiv, hmod]

/-- Normalized cardinal sine function `sincPi x = Real.sinc (π * x)`. -/
def sincPi (x : ℝ) : ℝ := Real.sinc (Real.pi * x)
theorem sincPi_def (x : ℝ) : sincPi x = Real.sinc (Real.pi * x) := by rfl

/-- Evaluation of `sincPi` at integer arguments: `sincPi n = 1` if `n = 0`, else `0`. -/
theorem sincPi_intCast (n : ℤ) : sincPi (n : ℝ) = if n = 0 then 1 else 0 := by
  rw [sincPi_def]
  by_cases hn : n = 0
  · subst hn; simp [Real.sinc_zero]
  · have hne : Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
    rw [ite_eq_right hn, Real.sinc_of_ne_zero hne, mul_comm Real.pi (n : ℝ),
      Real.sin_int_mul_pi, zero_div]

/-- Continuous-time complex baseband transmit signal `x(t)` with bandwidth `B`. -/
def xBaseband (K K_G M : ℕ) (X : Fin M → Fin K → ℂ) (B t : ℝ) : ℂ :=
  ∑ m : Fin M, ∑ n : Fin (K + K_G),
    xCP K K_G (X m) n *
      (sincPi (B * t - ((n : ℝ) + (m : ℝ) * ((K + K_G : ℕ) : ℝ))) : ℂ)
theorem xBaseband_def (K K_G M : ℕ) (X : Fin M → Fin K → ℂ) (B t : ℝ) :
    xBaseband K K_G M X B t =
      ∑ m : Fin M, ∑ n : Fin (K + K_G),
        xCP K K_G (X m) n *
          (sincPi (B * t - ((n : ℝ) + (m : ℝ) * ((K + K_G : ℕ) : ℝ))) : ℂ) := by rfl

/-- Single-sum representation of `xBaseband` over `q : Fin ((K + K_G) * M)`. -/
theorem eq_transmit_signal_linear (K K_G M : ℕ) (X : Fin M → Fin K → ℂ) (B t : ℝ) :
    xBaseband K K_G M X B t =
      ∑ q : Fin ((K + K_G) * M), xCPLinear K K_G M X q * (sincPi (B * t - (q : ℝ)) : ℂ) := by
  by_cases hK' : K + K_G = 0
  · rw [xBaseband_def]; simp [hK']
  · rw [xBaseband_def, ← Fintype.sum_prod_type']
    let e : Fin M × Fin (K + K_G) ≃ Fin ((K + K_G) * M) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm M (K + K_G)))
    refine Fintype.sum_equiv e _ _ fun ⟨m, n⟩ ↦ ?_
    have hval : (e (m, n) : ℕ) = (m : ℕ) * (K + K_G) + (n : ℕ) := by
      simp [e, finProdFinEquiv]; ring
    have hlt : (m : ℕ) * (K + K_G) + (n : ℕ) < (K + K_G) * M := hval ▸ (e (m, n)).isLt
    have heq : e (m, n) = ⟨(m : ℕ) * (K + K_G) + (n : ℕ), hlt⟩ := Fin.ext hval
    rw [heq, xCPLinear_eq X m n hlt]; congr 2; push_cast; ring

/-- Up-converted RF transmit signal `x_RF(t) = x(t) exp(2π i f_c t)`. -/
def xRF (K K_G M : ℕ) (X : Fin M → Fin K → ℂ) (B fc t : ℝ) : ℂ :=
  xBaseband K K_G M X B t * Complex.exp (2 * Real.pi * Complex.I * (fc : ℂ) * (t : ℂ))
theorem xRF_def (K K_G M : ℕ) (X : Fin M → Fin K → ℂ) (B fc t : ℝ) :
    xRF K K_G M X B fc t =
      xBaseband K K_G M X B t * Complex.exp (2 * Real.pi * Complex.I * (fc : ℂ) * (t : ℂ)) := by
  rfl

/-- Real received RF signal `y_RF(t)` at the energy harvester across `L` multipath taps. -/
def yRF (K K_G M : ℕ) {L : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) (B fc t : ℝ) (wVal : ℂ) : ℝ :=
  Real.sqrt 2 * (∑ l : Fin L, a l * xRF K K_G M X B fc (t - τ l) + wVal).re
theorem yRF_def (K K_G M : ℕ) {L : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) (B fc t : ℝ) (wVal : ℂ) :
    yRF K K_G M X a τ B fc t wVal =
      Real.sqrt 2 * (∑ l : Fin L, a l * xRF K K_G M X B fc (t - τ l) + wVal).re := by rfl

/-- Complex baseband received signal `y(t)` at the energy harvester across `L` multipath taps. -/
def yBaseband (K K_G M : ℕ) {L : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) (B t : ℝ) (wVal : ℂ) : ℂ :=
  ∑ l : Fin L, a l * xBaseband K K_G M X B (t - τ l) + wVal
theorem yBaseband_def (K K_G M : ℕ) {L : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) (B t : ℝ) (wVal : ℂ) :
    yBaseband K K_G M X a τ B t wVal =
      ∑ l : Fin L, a l * xBaseband K K_G M X B (t - τ l) + wVal := by rfl

private lemma linIdx_inj {M K' : ℕ} {m₁ m₂ : Fin M} {n₁ n₂ : Fin K'}
    (h : K' * (m₁ : ℕ) + (n₁ : ℕ) = K' * (m₂ : ℕ) + (n₂ : ℕ)) : m₁ = m₂ ∧ n₁ = n₂ := by
  have hm : (m₁ : ℕ) = (m₂ : ℕ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle := Nat.mul_le_mul_left K' hlt; rw [Nat.mul_succ] at hle; omega
    · have hle := Nat.mul_le_mul_left K' hlt; rw [Nat.mul_succ] at hle; omega
  have hn : (n₁ : ℕ) = (n₂ : ℕ) := by rw [hm] at h; omega
  exact ⟨Fin.ext hm, Fin.ext hn⟩

private lemma sum_linIdx_eq {M K' : ℕ} (f : Fin M → Fin K' → ℂ) (m₀ : Fin M) (n₀ : Fin K') :
    (∑ m' : Fin M, ∑ n' : Fin K', f m' n' *
      ((if K' * (m' : ℕ) + (n' : ℕ) = K' * (m₀ : ℕ) + (n₀ : ℕ) then (1 : ℝ) else 0 : ℝ) : ℂ)) =
      f m₀ n₀ := by
  rw [Finset.sum_eq_single m₀]
  · rw [Finset.sum_eq_single n₀]
    · simp
    · intro n' _ hn'; simp [Fin.val_inj, hn']
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun n' _ ↦ ?_
    have hne : K' * (m' : ℕ) + (n' : ℕ) ≠ K' * (m₀ : ℕ) + (n₀ : ℕ) :=
      fun h ↦ hm' (linIdx_inj h).1
    simp [hne]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Nyquist sampling theorem: sampling `yBaseband` at `t = (K' * m + n) / B` recovers the exact
convolution of `a` with `x_CP` (wrapping into symbol `m - 1` when `n < l`). -/
theorem eq_samples01 {K K_G M L m n : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} (wVal : ℂ)
    (hB : 0 < B) (hm1 : 1 ≤ m) (hm : m < M) (hn : n < K + K_G) (hL : L ≤ K_G)
    (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    yBaseband K K_G M X a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) wVal =
      (∑ l : Fin L, a l *
        if _h : (l : ℕ) ≤ n then xCP K K_G (X ⟨m, hm⟩) (n - l)
        else xCP K K_G (X ⟨m - 1, by omega⟩) (K + K_G + n - l)) + wVal := by
  rw [yBaseband_def]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
  rw [xBaseband_def]
  have hB0 : B ≠ 0 := hB.ne'
  have hl_lt : (l : ℕ) < K + K_G := by have := l.isLt; omega
  have hle : (l : ℕ) ≤ (K + K_G) * m + n := by
    calc (l : ℕ) ≤ K + K_G := hl_lt.le
      _ = (K + K_G) * 1 := (mul_one _).symm
      _ ≤ (K + K_G) * m := Nat.mul_le_mul_left _ hm1
      _ ≤ (K + K_G) * m + n := Nat.le_add_right _ _
  have h_sinc : ∀ (m' : Fin M) (n' : Fin (K + K_G)),
      sincPi (B * (((((K + K_G) * m + n : ℕ) : ℝ)) / B - τ l) -
        ((n' : ℝ) + (m' : ℝ) * ((K + K_G : ℕ) : ℝ))) =
        if (K + K_G) * (m' : ℕ) + (n' : ℕ) = (K + K_G) * m + n - (l : ℕ) then 1 else 0 := by
    intro m' n'
    have harg : B * (((((K + K_G) * m + n : ℕ) : ℝ)) / B - τ l) -
        ((n' : ℝ) + (m' : ℝ) * ((K + K_G : ℕ) : ℝ)) =
        ((((K + K_G) * m + n : ℤ) - (l : ℤ) -
          ((K + K_G) * (m' : ℕ) + (n' : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [mul_sub, mul_div_cancel₀ _ hB0, hτ l]; push_cast; ring
    rw [harg, sincPi_intCast]
    have hiff : ((K + K_G) * m + n : ℤ) - (l : ℤ) -
        ((K + K_G) * (m' : ℕ) + (n' : ℕ) : ℤ) = 0 ↔
        (K + K_G) * (m' : ℕ) + (n' : ℕ) = (K + K_G) * m + n - (l : ℕ) := by
      zify [hle]; omega
    simp only [hiff]
  simp_rw [h_sinc]
  split_ifs with hln
  · have htarget : (K + K_G) * m + n - (l : ℕ) = (K + K_G) * m + (n - l) := by omega
    simp_rw [htarget]
    exact sum_linIdx_eq (fun m' n' ↦ xCP K K_G (X m') n') ⟨m, hm⟩ ⟨n - l, by omega⟩
  · have htarget : (K + K_G) * m + n - (l : ℕ) =
        (K + K_G) * (m - 1) + (K + K_G + n - l) := by
      have hm_eq : (K + K_G) * m = (K + K_G) * (m - 1) + (K + K_G) := by
        calc (K + K_G) * m = (K + K_G) * ((m - 1) + 1) := by congr 1; omega
          _ = (K + K_G) * (m - 1) + (K + K_G) := by ring
      omega
    simp_rw [htarget]
    exact sum_linIdx_eq (fun m' n' ↦ xCP K K_G (X m') n')
      ⟨m - 1, by omega⟩ ⟨K + K_G + n - l, by omega⟩

/-- Half-sample effective channel tap coefficient `aTilde[j]` for `j : ℕ`. -/
def aTilde {L : ℕ} (a : Fin L → ℂ) (j : ℕ) : ℂ :=
  ∑ l : Fin L, a l * (sincPi ((j : ℝ) + 1 / 2 - (l : ℝ)) : ℂ)
theorem aTilde_def {L : ℕ} (a : Fin L → ℂ) (j : ℕ) :
    aTilde a j = ∑ l : Fin L, a l * (sincPi ((j : ℝ) + 1 / 2 - (l : ℝ)) : ℂ) := by rfl

/-- Integer-indexed half-sample effective channel coefficient `aTildeInt[j]` for `j : ℤ`. -/
def aTildeInt {L : ℕ} (a : Fin L → ℂ) (j : ℤ) : ℂ :=
  ∑ l : Fin L, a l * (sincPi ((j : ℝ) + 1 / 2 - (l : ℝ)) : ℂ)
theorem aTildeInt_def {L : ℕ} (a : Fin L → ℂ) (j : ℤ) :
    aTildeInt a j = ∑ l : Fin L, a l * (sincPi ((j : ℝ) + 1 / 2 - (l : ℝ)) : ℂ) := by rfl

@[simp] theorem aTildeInt_ofNat {L : ℕ} (a : Fin L → ℂ) (j : ℕ) :
    aTildeInt a (j : ℤ) = aTilde a j := by simp [aTildeInt_def, aTilde_def]

/-- For `0 ≤ j`, `aTildeInt a j` equals `aTilde a j.toNat`. -/
theorem aTildeInt_of_nonneg {L : ℕ} (a : Fin L → ℂ) {j : ℤ} (hj : 0 ≤ j) :
    aTildeInt a j = aTilde a j.toNat := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj; simp

/-- Exact half-sample theorem: sampling `yBaseband` at `t = (2 K' m + 2 n + 1) / (2 B)` equals the
reindexed sum over all `(m', n')` with coefficients `aTildeInt`. -/
theorem eq_samples {K K_G M L : ℕ} (m n : ℕ) (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} (wVal : ℂ)
    (hB : 0 < B) (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    yBaseband K K_G M X a τ B
      ((((2 * (K + K_G) * m + 2 * n + 1 : ℕ) : ℝ)) / (2 * B)) wVal =
      (∑ m' : Fin M, ∑ n' : Fin (K + K_G),
        xCP K K_G (X m') n' *
          aTildeInt a
            (((K + K_G) * m + n : ℤ) - ((K + K_G) * (m' : ℕ) + (n' : ℕ) : ℤ))) +
        wVal := by
  rw [yBaseband_def]; congr 1
  have hB0 : B ≠ 0 := hB.ne'
  have h2B0 : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB0
  have hterm : ∀ l : Fin L, a l * xBaseband K K_G M X B
      ((((2 * (K + K_G) * m + 2 * n + 1 : ℕ) : ℝ)) / (2 * B) - τ l) =
      ∑ m' : Fin M, ∑ n' : Fin (K + K_G),
        xCP K K_G (X m') n' * (a l *
          (sincPi (((((K + K_G) * m + n : ℤ) -
            ((K + K_G) * (m' : ℕ) + (n' : ℕ) : ℤ) : ℤ) : ℝ) +
            1 / 2 - (l : ℝ)) : ℂ)) := by
    intro l
    rw [xBaseband_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    have harg : B * ((((2 * (K + K_G) * m + 2 * n + 1 : ℕ) : ℝ)) / (2 * B) - τ l) -
        ((n' : ℝ) + (m' : ℝ) * ((K + K_G : ℕ) : ℝ)) =
        ((((K + K_G) * m + n : ℤ) - ((K + K_G) * (m' : ℕ) + (n' : ℕ) : ℤ) : ℤ) : ℝ) +
          1 / 2 - (l : ℝ) := by
      have hmul : B * ((((2 * (K + K_G) * m + 2 * n + 1 : ℕ) : ℝ)) / (2 * B)) =
          (((2 * (K + K_G) * m + 2 * n + 1 : ℕ) : ℝ)) / 2 := by
        field_simp [hB0, h2B0]
      rw [mul_sub, hmul, hτ l]; push_cast; ring
    rw [harg]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [aTildeInt_def, Finset.mul_sum]

/-- Splitting `eq_samples` into the main causal window `0 ≤ j < L` with exact `aTilde a j`
coefficients and the off-window sinc tail. -/
theorem eq_samples_split {K K_G M L m n : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} (wVal : ℂ)
    (hB : 0 < B) (hm1 : 1 ≤ m) (hm : m < M) (hn : n < K + K_G) (hL : L ≤ K_G)
    (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    let K' := K + K_G
    let idx : Fin L → Fin M × Fin K' := fun j ↦
      if _h : (j : ℕ) ≤ n then (⟨m, hm⟩, ⟨n - j, by omega⟩)
      else (⟨m - 1, by omega⟩, ⟨K' + n - j, by have := j.isLt; omega⟩)
    yBaseband K K_G M X a τ B (((2 * K' * m + 2 * n + 1 : ℕ) : ℝ) / (2 * B)) wVal =
      (∑ j : Fin L, aTilde a j *
        if _h : (j : ℕ) ≤ n then xCP K K_G (X ⟨m, hm⟩) (n - j)
        else xCP K K_G (X ⟨m - 1, by omega⟩) (K' + n - j)) +
      (∑ p ∈ (Finset.univ.image idx)ᶜ,
        xCP K K_G (X p.1) p.2 *
          aTildeInt a ((K' * m + n : ℤ) - (K' * (p.1 : ℕ) + (p.2 : ℕ) : ℤ))) +
      wVal := by
  intro K' idx
  rw [eq_samples m n X a τ wVal hB hτ, ← Fintype.sum_prod_type']
  have hK'cast : (K' : ℤ) = (K : ℤ) + (K_G : ℤ) := Int.natCast_add K K_G
  simp_rw [← hK'cast]
  have hval : ∀ j : Fin L, K' * ((idx j).1 : ℕ) + ((idx j).2 : ℕ) = K' * m + n - (j : ℕ) := by
    intro j
    have hj_lt : (j : ℕ) < K' := by have := j.isLt; omega
    have hm_eq : K' * m = K' * (m - 1) + K' := by
      calc K' * m = K' * ((m - 1) + 1) := by congr 1; omega
        _ = K' * (m - 1) + K' := by ring
    dsimp only [idx]; split_ifs <;> simp only <;> omega
  have hle : ∀ j : Fin L, (j : ℕ) ≤ K' * m + n := fun j ↦ by
    have hj_lt : (j : ℕ) < K' := by have := j.isLt; omega
    calc (j : ℕ) ≤ K' := hj_lt.le
      _ = K' * 1 := (mul_one _).symm
      _ ≤ K' * m := Nat.mul_le_mul_left _ hm1
      _ ≤ K' * m + n := Nat.le_add_right _ _
  have hinj : Function.Injective idx := fun j₁ j₂ hij ↦ by
    have hlin : K' * ((idx j₁).1 : ℕ) + ((idx j₁).2 : ℕ) =
        K' * ((idx j₂).1 : ℕ) + ((idx j₂).2 : ℕ) := by rw [hij]
    rw [hval j₁, hval j₂] at hlin
    exact Fin.ext (by have := hle j₁; have := hle j₂; omega)
  have hsplit := Finset.sum_add_sum_compl (Finset.univ.image idx)
    (fun p : Fin M × Fin K' ↦ xCP K K_G (X p.1) p.2 *
      aTildeInt a ((K' * m + n : ℤ) - (K' * (p.1 : ℕ) + (p.2 : ℕ) : ℤ)))
  rw [← hsplit, Finset.sum_image fun j₁ _ j₂ _ h ↦ hinj h]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : (K' * m + n : ℤ) - (K' * ((idx j).1 : ℕ) + ((idx j).2 : ℕ) : ℤ) = (j : ℤ) := by
    have h1 : ((K' * ((idx j).1 : ℕ) + ((idx j).2 : ℕ) : ℕ) : ℤ) =
        ((K' * m + n - (j : ℕ) : ℕ) : ℤ) := congrArg Nat.cast (hval j)
    rw [Nat.cast_sub (hle j)] at h1; push_cast at h1; linarith
  rw [hj_eq, aTildeInt_ofNat, mul_comm]
  dsimp only [idx]; split_ifs <;> rfl

end Papers.arxiv_2311_00104
