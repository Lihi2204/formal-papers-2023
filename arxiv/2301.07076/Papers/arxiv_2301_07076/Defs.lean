module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Mikhail V. Inyakin,
   "Properties of moments of density for nonlocal mean field game equations with a quadratic cost
   function", arXiv:2301.07076, https://arxiv.org/abs/2301.07076. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2301.07076/README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared Definitions for Nonlocal Mean Field Games with Quadratic Cost

Shared definitions, classical PDE and ODE solution predicates, Fourier/characteristic
transforms, characteristic-flow solutions, moment formulas, and Gaussian fundamental solutions
for Olga S. Rozanova and Mikhail V. Inyakin, *Properties of moments of density for nonlocal mean
field game equations with a quadratic cost function* (`arXiv:2301.07076`,
`main.tex`).

In addition to the dimension-consistent and initial-scaling-consistent formulations used for the
paper's theorems (`IsQuadDriftKFFPSolOn`, `IsQuadAnsatzODERepairedOn`, `fundVar`, `solMean`,
`solVar`, `jumpRemainder`), this module exposes the literal text formulas from the preprint
(`IsOneDimDriftKFFPSolOn`, `IsQuadAnsatzODELiteralOn`, `literalMean`, `literalVar`,
`literalJumpRemainder`) for exact statement comparisons and counterexamples.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Jump densities and moments**: `IsJumpDensity`, `isJumpDensity_def`, `isJumpDensity_iff`,
  `IsJumpDensity.nonneg`, `IsJumpDensity.integrable`, `IsJumpDensity.integral_eq_one`,
  `IsJumpDensity.integrable_norm_sq_mul`, `IsJumpDensity.integrable_smul`, `jumpMeasure`,
  `jumpMeasure_def`, `jumpMeasure_apply`, `isProbabilityMeasure_jumpMeasure`,
  `jumpFirstMoment`, `jumpFirstMoment_def`, `jumpFirstMoment_eq_integral`, `jumpSecondMoment`,
  `jumpSecondMoment_def`, `jumpSecondMoment_eq_integral`, `jumpSecondMoment_nonneg`,
  `IsJumpDensity.jumpSecondMoment_nonneg`, `isJumpDensity_heatKernel_half`,
  `jumpFirstMoment_heatKernel_half`, `jumpSecondMoment_heatKernel_half_pos`.
- **Fourier and characteristic transforms**: `mfgFourier`, `mfgFourier_def`, `mfgFourier_apply`,
  `measureMfgFourier`, `measureMfgFourier_def`, `measureMfgFourier_apply`,
  `measureMfgFourier_zero`, `measureMfgFourier_dirac`, `mfgFourier_eq_measureMfgFourier`,
  `mfgFourier_eq_measureMfgFourier_jumpMeasure`, `mfgFourier_eq_fourierIntegral`,
  `mfgFourier_zero_of_isJumpDensity`.
- **Quadratic cost, terminal cost, and value ansatz**: `quadCost`, `quadCost_def`,
  `quadCost_apply`, `quadTerminalCost`, `quadTerminalCost_def`, `quadTerminalCost_apply`,
  `quadValueFun`, `quadValueFun_def`, `quadValueFun_apply`, `hasGradientAt_quadValueFun`,
  `gradient_quadValueFun`, `contDiff_quadValueFun`.
- **Classical PDE and ODE predicates**: `IsClassicalHJBSolOn`, `isClassicalHJBSolOn_def`,
  `isClassicalHJBSolOn_iff`, `IsClassicalHJBSolOn.mono`, `IsClassicalKFFPSolOn`,
  `isClassicalKFFPSolOn_def`, `isClassicalKFFPSolOn_iff`, `IsClassicalKFFPSolOn.mono`,
  `IsQuadDriftKFFPSolOn`, `isQuadDriftKFFPSolOn_def`, `isQuadDriftKFFPSolOn_iff`,
  `IsQuadDriftKFFPSolOn.mono`, `IsOneDimDriftKFFPSolOn`, `isOneDimDriftKFFPSolOn_def`,
  `isOneDimDriftKFFPSolOn_iff`, `IsOneDimDriftKFFPSolOn.mono`,
  `isOneDimDriftKFFPSolOn_iff_isQuadDriftKFFPSolOn_one`, `IsCharFunPDESolOn`,
  `isCharFunPDESolOn_def`, `isCharFunPDESolOn_iff`, `IsCharFunPDESolOn.mono`,
  `IsQuadAnsatzODERepairedOn`, `isQuadAnsatzODERepairedOn_def`, `isQuadAnsatzODERepairedOn_iff`,
  `IsQuadAnsatzODERepairedOn.mono`, `IsQuadAnsatzODELiteralOn`, `isQuadAnsatzODELiteralOn_def`,
  `isQuadAnsatzODELiteralOn_iff`, `IsQuadAnsatzODELiteralOn.mono`,
  `isQuadAnsatzODELiteralOn_iff_isQuadAnsatzODERepairedOn_one_zero`.
- **Characteristic-flow solution, moments, and Gaussian fundamental solution**:
  `riccatiExponent`, `riccatiExponent_def`, `riccatiExponent_apply`, `riccatiExponent_self`,
  `charFlow`, `charFlow_def`, `charFlow_apply`, `charFlow_self`, `mfgSymbol`, `mfgSymbol_def`,
  `mfgSymbol_apply`, `mfgSymbol_zero_of_isJumpDensity`, `fundCharFun`, `fundCharFun_def`,
  `fundCharFun_apply`, `fundCharFun_zero`, `fundCharFun_zero_right`, `solCharFun`,
  `solCharFun_def`, `solCharFun_apply`, `solCharFun_zero`, `solCharFun_dirac_zero`,
  `fundMean`, `fundMean_def`, `fundMean_apply`, `fundMean_zero`, `fundVar`, `fundVar_def`,
  `fundVar_apply`, `fundVar_zero`, `solMean`, `solMean_def`, `solMean_apply`, `solMean_zero`,
  `solVar`, `solVar_def`, `solVar_apply`, `solVar_zero`, `literalMean`, `literalMean_def`,
  `literalMean_apply`, `literalMean_zero`, `literalVar`, `literalVar_def`, `literalVar_apply`,
  `literalVar_zero`, `jumpRemainder`, `jumpRemainder_def`, `jumpRemainder_apply`,
  `jumpRemainder_zero`, `literalJumpRemainder`, `literalJumpRemainder_def`,
  `literalJumpRemainder_apply`, `literalJumpRemainder_zero`, `gaussianFundSol`,
  `gaussianFundSol_def`, `gaussianFundSol_apply`, `gaussianFundSol_pos`,
  `gaussianFundSol_eq_heatKernel`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open MeasureTheory
open scoped InnerProductSpace Gradient Laplacian FourierTransform

/-! ### 1. Jump densities and moments -/

section JumpDensity

/-- A jump probability density $p : \mathbb{R}^n \to \mathbb{R}$ is nonnegative everywhere,
integrable with total mass $1$, and has finite second moment $\int \|z\|^2 p(z)\,dz < \infty$. -/
def IsJumpDensity {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ z, 0 ≤ p z) ∧ Integrable p ∧ (∫ z, p z = 1) ∧ Integrable (fun z ↦ ‖z‖ ^ 2 * p z)

/-- Definitional unfolding of `IsJumpDensity`. -/
theorem isJumpDensity_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsJumpDensity p =
      ((∀ z, 0 ≤ p z) ∧ Integrable p ∧ (∫ z, p z = 1) ∧
        Integrable (fun z ↦ ‖z‖ ^ 2 * p z)) :=
  rfl

/-- Characterization of `IsJumpDensity` via nonnegativity, integrability, unit mass, and finite
second moment. -/
@[simp, grind =]
theorem isJumpDensity_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsJumpDensity p ↔
      (∀ z, 0 ≤ p z) ∧ Integrable p ∧ (∫ z, p z = 1) ∧
        Integrable (fun z ↦ ‖z‖ ^ 2 * p z) :=
  Iff.rfl

/-- A jump density is pointwise nonnegative. -/
theorem IsJumpDensity.nonneg {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ p z :=
  hp.1 z

/-- A jump density is Lebesgue integrable. -/
theorem IsJumpDensity.integrable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : Integrable p :=
  hp.2.1

/-- A jump density integrates to `1`. -/
theorem IsJumpDensity.integral_eq_one {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : ∫ z, p z = 1 :=
  hp.2.2.1

/-- The weighted second-moment integrand `z ↦ ‖z‖ ^ 2 * p z` of a jump density is integrable. -/
theorem IsJumpDensity.integrable_norm_sq_mul {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : Integrable (fun z ↦ ‖z‖ ^ 2 * p z) :=
  hp.2.2.2

/-- A jump density has an integrable first moment `z ↦ p z • z`, dominated by
`p z + ‖z‖ ^ 2 * p z`. -/
theorem IsJumpDensity.integrable_smul {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : Integrable (fun z ↦ p z • z) := by
  refine (hp.integrable.add hp.integrable_norm_sq_mul).mono ?_ ?_
  · exact hp.integrable.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    have hpz : 0 ≤ p z := hp.nonneg z
    have hnorm : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by
      rcases le_total ‖z‖ 1 with hz | hz
      · linarith [sq_nonneg ‖z‖]
      · nlinarith
    rw [norm_smul, Real.norm_of_nonneg hpz, Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg hpz (mul_nonneg (sq_nonneg _) hpz))]
    nlinarith

/-- The probability measure associated with a density `p : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def jumpMeasure {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (p z))

/-- Definitional unfolding of `jumpMeasure`. -/
theorem jumpMeasure_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    jumpMeasure p = volume.withDensity (fun z ↦ ENNReal.ofReal (p z)) :=
  rfl

/-- Measure of a measurable set under `jumpMeasure p`. -/
theorem jumpMeasure_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    jumpMeasure p s = ∫⁻ z in s, ENNReal.ofReal (p z) :=
  withDensity_apply _ hs

/-- The measure `jumpMeasure p` induced by a jump density `p` is a probability measure. -/
theorem isProbabilityMeasure_jumpMeasure {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : IsProbabilityMeasure (jumpMeasure p) := by
  refine ⟨?_⟩
  rw [jumpMeasure_apply p MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable (Filter.Eventually.of_forall hp.nonneg),
    hp.integral_eq_one, ENNReal.ofReal_one]

/-- First moment vector $\mathcal{M}_1 = \int_{\mathbb{R}^n} z p(z)\,dz$ of a jump density. -/
def jumpFirstMoment {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ z, p z • z

/-- Definitional unfolding of `jumpFirstMoment`. -/
theorem jumpFirstMoment_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    jumpFirstMoment p = ∫ z, p z • z :=
  rfl

/-- Integral representation of `jumpFirstMoment`. -/
theorem jumpFirstMoment_eq_integral {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    jumpFirstMoment p = ∫ z, p z • z :=
  rfl

/-- Second scalar moment $\mathcal{M}_2 = \int_{\mathbb{R}^n} \|z\|^2 p(z)\,dz$ of a jump
density. -/
def jumpSecondMoment {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ z, ‖z‖ ^ 2 * p z

/-- Definitional unfolding of `jumpSecondMoment`. -/
theorem jumpSecondMoment_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    jumpSecondMoment p = ∫ z, ‖z‖ ^ 2 * p z :=
  rfl

/-- Integral representation of `jumpSecondMoment`. -/
theorem jumpSecondMoment_eq_integral {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    jumpSecondMoment p = ∫ z, ‖z‖ ^ 2 * p z :=
  rfl

/-- The second moment `jumpSecondMoment p` is nonnegative whenever `p` is pointwise nonnegative. -/
theorem jumpSecondMoment_nonneg {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : ∀ z, 0 ≤ p z) : 0 ≤ jumpSecondMoment p := by
  rw [jumpSecondMoment_eq_integral]
  exact integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hp z)

/-- The second moment `jumpSecondMoment p` of a jump density is nonnegative. -/
theorem IsJumpDensity.jumpSecondMoment_nonneg {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : 0 ≤ jumpSecondMoment p :=
  Papers.arxiv_2301_07076.jumpSecondMoment_nonneg hp.nonneg

/-- The standard Gaussian `TauCeti.heatKernel (1 / 2)` on `EuclideanSpace ℝ (Fin n)` is a genuine
jump probability density for every dimension `n : ℕ`. -/
theorem isJumpDensity_heatKernel_half (n : ℕ) :
    IsJumpDensity (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine ⟨fun z ↦ (TauCeti.heatKernel_pos (by norm_num) z).le,
    TauCeti.integrable_heatKernel (by norm_num),
    TauCeti.integral_heatKernel (by norm_num), ?_⟩
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le
    (E := EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1 / 2) 2
  refine ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n))
    (by norm_num : (0 : ℝ) < 2 * (1 / 2))).const_mul C).mono ?_ ?_
  · exact ((continuous_norm.pow 2).mul
      (TauCeti.contDiff_heatKernel (k := ⊤) (1 / 2 : ℝ)).continuous).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    have hK0 : 0 ≤ TauCeti.heatKernel (1 / 2 : ℝ) z :=
      (TauCeti.heatKernel_pos (by norm_num) z).le
    have hK1 : 0 ≤ TauCeti.heatKernel (2 * (1 / 2 : ℝ)) z :=
      (TauCeti.heatKernel_pos (by norm_num) z).le
    have hz : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
      have : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hK0),
      Real.norm_of_nonneg (mul_nonneg hC0.le hK1)]
    exact (mul_le_mul_of_nonneg_right hz hK0).trans (hC z)

/-- By oddness of `z ↦ TauCeti.heatKernel (1 / 2) z • z`, the first moment of the standard
Gaussian jump density vanishes. -/
theorem jumpFirstMoment_heatKernel_half (n : ℕ) :
    jumpFirstMoment (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  rw [jumpFirstMoment_eq_integral]
  have hneg :
      ∫ z : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel (1 / 2 : ℝ) (-z) • (-z) =
        ∫ z : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel (1 / 2 : ℝ) z • z :=
    MeasureTheory.integral_neg_eq_self
      (fun z : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel (1 / 2 : ℝ) z • z) volume
  have hodd :
      (fun z : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel (1 / 2 : ℝ) (-z) • (-z)) =
        fun z ↦ -(TauCeti.heatKernel (1 / 2 : ℝ) z • z) := by
    ext z
    simp [smul_neg]
  rw [hodd, integral_neg] at hneg
  have hsum :
      (2 : ℝ) • ∫ z : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel (1 / 2 : ℝ) z • z = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg.symm
  exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero

/-- For positive dimension `0 < n`, the second moment of `TauCeti.heatKernel (1 / 2)` is strictly
positive. -/
theorem jumpSecondMoment_heatKernel_half_pos {n : ℕ} (hn : 0 < n) :
    0 < jumpSecondMoment (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [jumpSecondMoment_eq_integral]
  set f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ ‖z‖ ^ 2 * TauCeti.heatKernel (1 / 2 : ℝ) z
  have hcont : Continuous f :=
    (continuous_norm.pow 2).mul (TauCeti.contDiff_heatKernel (k := ⊤) (1 / 2 : ℝ)).continuous
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦
    mul_nonneg (sq_nonneg _) (TauCeti.heatKernel_pos (by norm_num) z).le
  have hf_int : Integrable f := (isJumpDensity_heatKernel_half n).integrable_norm_sq_mul
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
    hf_int]
  have hopen : IsOpen (Function.support f) := isOpen_compl_singleton.preimage hcont
  let z₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hz₀ : z₀ ∈ Function.support f := by
    have hnorm : ‖z₀‖ = 1 := by simp [z₀]
    have hpos : 0 < f z₀ := by
      simp only [f, hnorm, one_pow, one_mul]
      exact TauCeti.heatKernel_pos (by norm_num) z₀
    exact hpos.ne'
  exact hopen.measure_pos volume ⟨z₀, hz₀⟩

end JumpDensity

/-! ### 2. Fourier and characteristic transforms -/

section FourierTransforms

/-- Fourier transform $\hat{f}(\omega) = \int_E e^{-i \langle x, \omega \rangle} f(x)\,dx$
with negative-exponent convention for a real-valued function `f : E → ℝ`. -/
def mfgFourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
    (f : E → ℝ) (ω : E) : ℂ :=
  ∫ x, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ)

/-- Definitional unfolding of `mfgFourier`. -/
theorem mfgFourier_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (f : E → ℝ) (ω : E) :
    mfgFourier f ω = ∫ x, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ) :=
  rfl

/-- Evaluation formula for `mfgFourier`. -/
@[simp, grind =]
theorem mfgFourier_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (f : E → ℝ) (ω : E) :
    mfgFourier f ω = ∫ x, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ) :=
  rfl

/-- Characteristic function $\hat{\mu}(\omega) = \int_E e^{-i\langle x, \omega \rangle}\,d\mu(x)$
with negative-exponent convention for a measure `μ`, realized as `MeasureTheory.charFun μ (-ω)`. -/
def measureMfgFourier {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (ω : E) : ℂ :=
  MeasureTheory.charFun μ (-ω)

/-- Definitional unfolding of `measureMfgFourier`. -/
theorem measureMfgFourier_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (ω : E) :
    measureMfgFourier μ ω = MeasureTheory.charFun μ (-ω) :=
  rfl

/-- Evaluation formula for `measureMfgFourier`. -/
@[simp, grind =]
theorem measureMfgFourier_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (ω : E) :
    measureMfgFourier μ ω = MeasureTheory.charFun μ (-ω) :=
  rfl

/-- The characteristic function `measureMfgFourier` of any probability measure evaluates to `1` at
`0`. -/
theorem measureMfgFourier_zero {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    measureMfgFourier μ 0 = 1 := by
  simp [measureMfgFourier_apply]

/-- Evaluation of `measureMfgFourier` on a Dirac point mass `Measure.dirac x`. -/
theorem measureMfgFourier_dirac {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (x ω : E) :
    measureMfgFourier (Measure.dirac x) ω = Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) := by
  rw [measureMfgFourier_apply, MeasureTheory.charFun_dirac]
  simp

/-- For a nonnegative integrable density `f`, `mfgFourier f` coincides with `measureMfgFourier`
of the density measure `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem mfgFourier_eq_measureMfgFourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasureSpace E] {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f) (ω : E) :
    mfgFourier f ω =
      measureMfgFourier (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ω := by
  rw [mfgFourier_def, measureMfgFourier_def, MeasureTheory.charFun_apply]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas htop]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hf0 x), Complex.real_smul, mul_comm]

/-- For a jump density `p`, `mfgFourier p` equals `measureMfgFourier (jumpMeasure p)`. -/
theorem mfgFourier_eq_measureMfgFourier_jumpMeasure {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) (ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier p ω = measureMfgFourier (jumpMeasure p) ω :=
  mfgFourier_eq_measureMfgFourier hp.nonneg hp.integrable ω

/-- Relation between `mfgFourier` and Mathlib's `𝓕` (`Real.instFourierTransform`):
`mfgFourier f ω = 𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • ω)`. -/
theorem mfgFourier_eq_fourierIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (ω : E) :
    mfgFourier f ω = 𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • ω) := by
  rw [mfgFourier_def, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  simp only [smul_eq_mul, real_inner_smul_right]
  push_cast
  congr 2
  field_simp [hpi]

/-- For any jump density `p`, `mfgFourier p 0 = 1`. -/
theorem mfgFourier_zero_of_isJumpDensity {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : mfgFourier p 0 = 1 := by
  rw [mfgFourier_def]
  simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    integral_complex_ofReal, hp.integral_eq_one, Complex.ofReal_one]

end FourierTransforms

/-! ### 3. Quadratic cost, terminal condition, and ansatz -/

section QuadraticAnsatz

/-- Running quadratic cost $g(t, x) = a(t) \|x\|^2 + \langle b(t), x \rangle + c(t)$. -/
def quadCost {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n)) (c : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  a t * ‖x‖ ^ 2 + ⟪b t, x⟫_ℝ + c t

/-- Definitional unfolding of `quadCost`. -/
theorem quadCost_def {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n)) (c : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadCost a b c t x = a t * ‖x‖ ^ 2 + ⟪b t, x⟫_ℝ + c t :=
  rfl

/-- Evaluation formula for `quadCost`. -/
@[simp, grind =]
theorem quadCost_apply {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n)) (c : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadCost a b c t x = a t * ‖x‖ ^ 2 + ⟪b t, x⟫_ℝ + c t :=
  rfl

/-- Terminal quadratic cost $K(x) = A_T \|x\|^2 + \langle B_T, x \rangle + C_T$. -/
def quadTerminalCost {n : ℕ} (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  AT * ‖x‖ ^ 2 + ⟪BT, x⟫_ℝ + CT

/-- Definitional unfolding of `quadTerminalCost`. -/
theorem quadTerminalCost_def {n : ℕ} (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadTerminalCost AT BT CT x = AT * ‖x‖ ^ 2 + ⟪BT, x⟫_ℝ + CT :=
  rfl

/-- Evaluation formula for `quadTerminalCost`. -/
@[simp, grind =]
theorem quadTerminalCost_apply {n : ℕ} (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadTerminalCost AT BT CT x = AT * ‖x‖ ^ 2 + ⟪BT, x⟫_ℝ + CT :=
  rfl

/-- Quadratic value-function ansatz $\Phi(t, x) = A(t) \|x\|^2 + \langle B(t), x \rangle +
C(t)$. -/
def quadValueFun {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  A t * ‖x‖ ^ 2 + ⟪B t, x⟫_ℝ + C t

/-- Definitional unfolding of `quadValueFun`. -/
theorem quadValueFun_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadValueFun A B C t x = A t * ‖x‖ ^ 2 + ⟪B t, x⟫_ℝ + C t :=
  rfl

/-- Evaluation formula for `quadValueFun`. -/
@[simp, grind =]
theorem quadValueFun_apply {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadValueFun A B C t x = A t * ‖x‖ ^ 2 + ⟪B t, x⟫_ℝ + C t :=
  rfl

/-- The quadratic ansatz `quadValueFun A B C t` has Fréchet gradient `(2 * A t) • x + B t` at
every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_quadValueFun {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (C : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadValueFun A B C t) ((2 * A t) • x + B t) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfn : quadValueFun A B C t =
      fun y ↦ A t * ‖y‖ ^ 2 + ⟪B t, y⟫_ℝ + C t := funext (quadValueFun_apply A B C t)
  rw [hfn]
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ A t * ‖y‖ ^ 2 + ⟪B t, y⟫_ℝ + C t)
      ((A t • (2 • innerSL ℝ x)) + innerSL ℝ (B t)) x :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (A t)).add
      (innerSL ℝ (B t)).hasFDerivAt).add_const (C t)
  refine hd.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
  ring

/-- The gradient of `quadValueFun A B C t` at `x` is `(2 * A t) • x + B t`. -/
@[simp, grind =]
theorem gradient_quadValueFun {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (C : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (quadValueFun A B C t) x = (2 * A t) • x + B t :=
  (hasGradientAt_quadValueFun A B C t x).gradient

/-- For every regularity order `k : WithTop ℕ∞`, `quadValueFun A B C t` is `ContDiff ℝ k`. -/
theorem contDiff_quadValueFun {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (C : ℝ → ℝ) (t : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (quadValueFun A B C t) := by
  have hfn : quadValueFun A B C t =
      fun y ↦ A t * ‖y‖ ^ 2 + ⟪B t, y⟫_ℝ + C t := funext (quadValueFun_apply A B C t)
  rw [hfn]
  exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).add
    (innerSL ℝ (B t)).contDiff).add contDiff_const

end QuadraticAnsatz

/-! ### 4. Classical PDE and ODE solution predicates -/

section PDEPredicates

/-- Classical solution predicate for the nonlocal Hamilton–Jacobi–Bellman equation with terminal
condition $\Phi(T, \cdot) = K$ on a time set `I`. -/
def IsClassicalHJBSolOn {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n)) (c : ℝ → ℝ)
    (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam T : ℝ) (I : Set ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ I, ContDiff ℝ 2 (Φ t) ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun z ↦ Φ t (x + z) * p z) ∧
      HasDerivWithinAt (fun s ↦ Φ s x)
        (-(1 / 2 * ‖∇ (Φ t) x‖ ^ 2 + δ ^ 2 / 2 * Δ (Φ t) x +
          lam * ((∫ z, Φ t (x + z) * p z) - Φ t x) + quadCost a b c t x))
        I t) ∧
  (T ∈ I → ∀ x, Φ T x = quadTerminalCost AT BT CT x)

/-- Definitional unfolding of `IsClassicalHJBSolOn`. -/
theorem isClassicalHJBSolOn_def {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n))
    (c : ℝ → ℝ) (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam T : ℝ) (I : Set ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalHJBSolOn a b c AT BT CT p δ lam T I Φ =
      ((∀ t ∈ I, ContDiff ℝ 2 (Φ t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          Integrable (fun z ↦ Φ t (x + z) * p z) ∧
          HasDerivWithinAt (fun s ↦ Φ s x)
            (-(1 / 2 * ‖∇ (Φ t) x‖ ^ 2 + δ ^ 2 / 2 * Δ (Φ t) x +
              lam * ((∫ z, Φ t (x + z) * p z) - Φ t x) + quadCost a b c t x))
            I t) ∧
      (T ∈ I → ∀ x, Φ T x = quadTerminalCost AT BT CT x)) :=
  rfl

/-- Characterization of `IsClassicalHJBSolOn`. -/
@[simp, grind =]
theorem isClassicalHJBSolOn_iff {n : ℕ} {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)}
    {c : ℝ → ℝ} {AT : ℝ} {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ} {I : Set ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsClassicalHJBSolOn a b c AT BT CT p δ lam T I Φ ↔
      (∀ t ∈ I, ContDiff ℝ 2 (Φ t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          Integrable (fun z ↦ Φ t (x + z) * p z) ∧
          HasDerivWithinAt (fun s ↦ Φ s x)
            (-(1 / 2 * ‖∇ (Φ t) x‖ ^ 2 + δ ^ 2 / 2 * Δ (Φ t) x +
              lam * ((∫ z, Φ t (x + z) * p z) - Φ t x) + quadCost a b c t x))
            I t) ∧
      (T ∈ I → ∀ x, Φ T x = quadTerminalCost AT BT CT x) :=
  Iff.rfl

/-- Subset monotonicity for `IsClassicalHJBSolOn`. -/
theorem IsClassicalHJBSolOn.mono {n : ℕ} {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)}
    {c : ℝ → ℝ} {AT : ℝ} {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ} {I J : Set ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : IsClassicalHJBSolOn a b c AT BT CT p δ lam T J Φ) (hsub : I ⊆ J) :
    IsClassicalHJBSolOn a b c AT BT CT p δ lam T I Φ :=
  ⟨fun t ht ↦
    let ⟨hc, hpt⟩ := hΦ.1 t (hsub ht)
    ⟨hc, fun x ↦ ⟨(hpt x).1, (hpt x).2.mono hsub⟩⟩,
    fun hT ↦ hΦ.2 (hsub hT)⟩

/-- Classical solution predicate for the nonlocal Kolmogorov–Feller–Fokker–Planck equation on
`I`. -/
def IsClassicalKFFPSolOn {n : ℕ} (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) (I : Set ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ t ∈ I, ContDiff ℝ 2 (m t) ∧ ContDiff ℝ 2 (Φ t) ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun z ↦ m t (x - z) * p z) ∧
      HasDerivWithinAt (fun s ↦ m s x)
        (-TauCeti.PDE.pointwiseDiv (fun y ↦ m t y • ∇ (Φ t) y) x +
          δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
        I t

/-- Definitional unfolding of `IsClassicalKFFPSolOn`. -/
theorem isClassicalKFFPSolOn_def {n : ℕ} (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) (I : Set ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalKFFPSolOn Φ p δ lam I m =
      (∀ t ∈ I, ContDiff ℝ 2 (m t) ∧ ContDiff ℝ 2 (Φ t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          Integrable (fun z ↦ m t (x - z) * p z) ∧
          HasDerivWithinAt (fun s ↦ m s x)
            (-TauCeti.PDE.pointwiseDiv (fun y ↦ m t y • ∇ (Φ t) y) x +
              δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
            I t) :=
  rfl

/-- Characterization of `IsClassicalKFFPSolOn`. -/
@[simp, grind =]
theorem isClassicalKFFPSolOn_iff {n : ℕ} {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam : ℝ} {I : Set ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsClassicalKFFPSolOn Φ p δ lam I m ↔
      ∀ t ∈ I, ContDiff ℝ 2 (m t) ∧ ContDiff ℝ 2 (Φ t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          Integrable (fun z ↦ m t (x - z) * p z) ∧
          HasDerivWithinAt (fun s ↦ m s x)
            (-TauCeti.PDE.pointwiseDiv (fun y ↦ m t y • ∇ (Φ t) y) x +
              δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
            I t :=
  Iff.rfl

/-- Subset monotonicity for `IsClassicalKFFPSolOn`. -/
theorem IsClassicalKFFPSolOn.mono {n : ℕ} {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam : ℝ} {I J : Set ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsClassicalKFFPSolOn Φ p δ lam J m) (hsub : I ⊆ J) :
    IsClassicalKFFPSolOn Φ p δ lam I m :=
  fun t ht ↦
    let ⟨hcm, hcΦ, hpt⟩ := hm t (hsub ht)
    ⟨hcm, hcΦ, fun x ↦ ⟨(hpt x).1, (hpt x).2.mono hsub⟩⟩

/-- Dimension-consistent quadratic-drift KFFP equation on `I` for drift `(2 * A t) • x + B t`
and zero-order divergence reaction `- 2 * n * A t * m t x`. -/
def IsQuadDriftKFFPSolOn {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) (I : Set ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ t ∈ I, ContDiff ℝ 2 (m t) ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun z ↦ m t (x - z) * p z) ∧
      HasDerivWithinAt (fun s ↦ m s x)
        (-⟪(2 * A t) • x + B t, ∇ (m t) x⟫_ℝ - 2 * (n : ℝ) * A t * m t x +
          δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
        I t

/-- Definitional unfolding of `IsQuadDriftKFFPSolOn`. -/
theorem isQuadDriftKFFPSolOn_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) (I : Set ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsQuadDriftKFFPSolOn A B p δ lam I m =
      (∀ t ∈ I, ContDiff ℝ 2 (m t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          Integrable (fun z ↦ m t (x - z) * p z) ∧
          HasDerivWithinAt (fun s ↦ m s x)
            (-⟪(2 * A t) • x + B t, ∇ (m t) x⟫_ℝ - 2 * (n : ℝ) * A t * m t x +
              δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
            I t) :=
  rfl

/-- Characterization of `IsQuadDriftKFFPSolOn`. -/
@[simp, grind =]
theorem isQuadDriftKFFPSolOn_iff {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam : ℝ} {I : Set ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsQuadDriftKFFPSolOn A B p δ lam I m ↔
      ∀ t ∈ I, ContDiff ℝ 2 (m t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          Integrable (fun z ↦ m t (x - z) * p z) ∧
          HasDerivWithinAt (fun s ↦ m s x)
            (-⟪(2 * A t) • x + B t, ∇ (m t) x⟫_ℝ - 2 * (n : ℝ) * A t * m t x +
              δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
            I t :=
  Iff.rfl

/-- Subset monotonicity for `IsQuadDriftKFFPSolOn`. -/
theorem IsQuadDriftKFFPSolOn.mono {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam : ℝ} {I J : Set ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsQuadDriftKFFPSolOn A B p δ lam J m) (hsub : I ⊆ J) :
    IsQuadDriftKFFPSolOn A B p δ lam I m :=
  fun t ht ↦
    let ⟨hcm, hpt⟩ := hm t (hsub ht)
    ⟨hcm, fun x ↦ ⟨(hpt x).1, (hpt x).2.mono hsub⟩⟩

/-- Scalar-reaction form of the quadratic-drift KFFP equation with zero-order reaction
coefficient `- 2 * A t * m t x` (matching `IsQuadDriftKFFPSolOn` in dimension `n = 1`). -/
def IsOneDimDriftKFFPSolOn {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) (I : Set ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ t ∈ I, ContDiff ℝ 2 (m t) ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun z ↦ m t (x - z) * p z) ∧
      HasDerivWithinAt (fun s ↦ m s x)
        (-⟪(2 * A t) • x + B t, ∇ (m t) x⟫_ℝ - 2 * A t * m t x +
          δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
        I t

/-- Definitional unfolding of `IsOneDimDriftKFFPSolOn`. -/
theorem isOneDimDriftKFFPSolOn_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) (I : Set ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsOneDimDriftKFFPSolOn A B p δ lam I m =
      (∀ t ∈ I, ContDiff ℝ 2 (m t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          Integrable (fun z ↦ m t (x - z) * p z) ∧
          HasDerivWithinAt (fun s ↦ m s x)
            (-⟪(2 * A t) • x + B t, ∇ (m t) x⟫_ℝ - 2 * A t * m t x +
              δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
            I t) :=
  rfl

/-- Characterization of `IsOneDimDriftKFFPSolOn`. -/
@[simp, grind =]
theorem isOneDimDriftKFFPSolOn_iff {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam : ℝ} {I : Set ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsOneDimDriftKFFPSolOn A B p δ lam I m ↔
      ∀ t ∈ I, ContDiff ℝ 2 (m t) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          Integrable (fun z ↦ m t (x - z) * p z) ∧
          HasDerivWithinAt (fun s ↦ m s x)
            (-⟪(2 * A t) • x + B t, ∇ (m t) x⟫_ℝ - 2 * A t * m t x +
              δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x))
            I t :=
  Iff.rfl

/-- Subset monotonicity for `IsOneDimDriftKFFPSolOn`. -/
theorem IsOneDimDriftKFFPSolOn.mono {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam : ℝ} {I J : Set ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsOneDimDriftKFFPSolOn A B p δ lam J m) (hsub : I ⊆ J) :
    IsOneDimDriftKFFPSolOn A B p δ lam I m :=
  fun t ht ↦
    let ⟨hcm, hpt⟩ := hm t (hsub ht)
    ⟨hcm, fun x ↦ ⟨(hpt x).1, (hpt x).2.mono hsub⟩⟩

/-- In dimension `n = 1`, `IsOneDimDriftKFFPSolOn` coincides with `IsQuadDriftKFFPSolOn`. -/
theorem isOneDimDriftKFFPSolOn_iff_isQuadDriftKFFPSolOn_one {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin 1)} {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    {δ lam : ℝ} {I : Set ℝ} {m : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} :
    IsOneDimDriftKFFPSolOn A B p δ lam I m ↔ IsQuadDriftKFFPSolOn A B p δ lam I m := by
  simp [isOneDimDriftKFFPSolOn_iff, isQuadDriftKFFPSolOn_iff]

/-- Classical solution predicate for the characteristic-function transport PDE on a time set `I`
with initial datum `u₀`. -/
def IsCharFunPDESolOn {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (I : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  (∀ t ∈ I, Differentiable ℝ (u t) ∧
    ∀ ω : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt (fun s ↦ u s ω)
        (2 * (A t : ℂ) * fderiv ℝ (u t) ω ω -
          ((δ ^ 2 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) + Complex.I * (⟪B t, ω⟫_ℝ : ℂ) -
            (mfgFourier p ω - 1) * (lam : ℂ)) * u t ω)
        I t) ∧
  (0 ∈ I → ∀ ω, u 0 ω = u₀ ω)

/-- Definitional unfolding of `IsCharFunPDESolOn`. -/
theorem isCharFunPDESolOn_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (I : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsCharFunPDESolOn A B p δ lam u₀ I u =
      ((∀ t ∈ I, Differentiable ℝ (u t) ∧
        ∀ ω : EuclideanSpace ℝ (Fin n),
          HasDerivWithinAt (fun s ↦ u s ω)
            (2 * (A t : ℂ) * fderiv ℝ (u t) ω ω -
              ((δ ^ 2 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) + Complex.I * (⟪B t, ω⟫_ℝ : ℂ) -
                (mfgFourier p ω - 1) * (lam : ℂ)) * u t ω)
            I t) ∧
      (0 ∈ I → ∀ ω, u 0 ω = u₀ ω)) :=
  rfl

/-- Characterization of `IsCharFunPDESolOn`. -/
@[simp, grind =]
theorem isCharFunPDESolOn_iff {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℂ} {I : Set ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ} :
    IsCharFunPDESolOn A B p δ lam u₀ I u ↔
      (∀ t ∈ I, Differentiable ℝ (u t) ∧
        ∀ ω : EuclideanSpace ℝ (Fin n),
          HasDerivWithinAt (fun s ↦ u s ω)
            (2 * (A t : ℂ) * fderiv ℝ (u t) ω ω -
              ((δ ^ 2 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) + Complex.I * (⟪B t, ω⟫_ℝ : ℂ) -
                (mfgFourier p ω - 1) * (lam : ℂ)) * u t ω)
            I t) ∧
      (0 ∈ I → ∀ ω, u 0 ω = u₀ ω) :=
  Iff.rfl

/-- Subset monotonicity for `IsCharFunPDESolOn`. -/
theorem IsCharFunPDESolOn.mono {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℂ} {I J : Set ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : IsCharFunPDESolOn A B p δ lam u₀ J u) (hsub : I ⊆ J) :
    IsCharFunPDESolOn A B p δ lam u₀ I u :=
  ⟨fun t ht ↦
    let ⟨hd, hpt⟩ := hu.1 t (hsub ht)
    ⟨hd, fun ω ↦ (hpt ω).mono hsub⟩,
    fun h0 ↦ hu.2 (hsub h0)⟩

/-- Dimension-consistent quadratic-ansatz ODE system for `(A, B, C)` on `I`, including the
dimensional Laplacian factor `n` on `δ ^ 2 * A t` and the running cost term `- c t`. -/
def IsQuadAnsatzODERepairedOn {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n))
    (c : ℝ → ℝ) (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam T : ℝ) (I : Set ℝ)
    (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ) : Prop :=
  ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A I ∧
    (∀ t ∈ I, HasDerivWithinAt B
      ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt C
      (-1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * δ ^ 2 * A t -
        lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t)
      I t) ∧
    (T ∈ I → A T = AT ∧ B T = BT ∧ C T = CT)

/-- Definitional unfolding of `IsQuadAnsatzODERepairedOn`. -/
theorem isQuadAnsatzODERepairedOn_def {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n))
    (c : ℝ → ℝ) (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam T : ℝ) (I : Set ℝ)
    (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ) :
    IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T I A B C =
      (ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A I ∧
        (∀ t ∈ I, HasDerivWithinAt B
          ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt C
          (-1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * δ ^ 2 * A t -
            lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t)
          I t) ∧
        (T ∈ I → A T = AT ∧ B T = BT ∧ C T = CT)) :=
  rfl

/-- Characterization of `IsQuadAnsatzODERepairedOn`. -/
@[simp, grind =]
theorem isQuadAnsatzODERepairedOn_iff {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {I : Set ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ} :
    IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T I A B C ↔
      ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A I ∧
        (∀ t ∈ I, HasDerivWithinAt B
          ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt C
          (-1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * δ ^ 2 * A t -
            lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t)
          I t) ∧
        (T ∈ I → A T = AT ∧ B T = BT ∧ C T = CT) :=
  Iff.rfl

/-- Subset monotonicity for `IsQuadAnsatzODERepairedOn`. -/
theorem IsQuadAnsatzODERepairedOn.mono {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {I J : Set ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (h : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T J A B C) (hsub : I ⊆ J) :
    IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T I A B C :=
  ⟨h.1.mono hsub, fun t ht ↦ (h.2.1 t (hsub ht)).mono hsub,
    fun t ht ↦ (h.2.2.1 t (hsub ht)).mono hsub, fun hT ↦ h.2.2.2 (hsub hT)⟩

/-- Scalar-normalized quadratic-ansatz ODE system using `-δ ^ 2 * A t` without the dimension
factor `n` and omitting `-c t` (matching `IsQuadAnsatzODERepairedOn` when `n = 1` and `c = 0`). -/
def IsQuadAnsatzODELiteralOn {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n))
    (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam T : ℝ) (I : Set ℝ)
    (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ) : Prop :=
  ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A I ∧
    (∀ t ∈ I, HasDerivWithinAt B
      ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt C
      (-1 / 2 * ‖B t‖ ^ 2 - δ ^ 2 * A t -
        lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ))
      I t) ∧
    (T ∈ I → A T = AT ∧ B T = BT ∧ C T = CT)

/-- Definitional unfolding of `IsQuadAnsatzODELiteralOn`. -/
theorem isQuadAnsatzODELiteralOn_def {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n))
    (AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam T : ℝ) (I : Set ℝ)
    (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ) :
    IsQuadAnsatzODELiteralOn a b AT BT CT p δ lam T I A B C =
      (ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A I ∧
        (∀ t ∈ I, HasDerivWithinAt B
          ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt C
          (-1 / 2 * ‖B t‖ ^ 2 - δ ^ 2 * A t -
            lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ))
          I t) ∧
        (T ∈ I → A T = AT ∧ B T = BT ∧ C T = CT)) :=
  rfl

/-- Characterization of `IsQuadAnsatzODELiteralOn`. -/
@[simp, grind =]
theorem isQuadAnsatzODELiteralOn_iff {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {I : Set ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ} :
    IsQuadAnsatzODELiteralOn a b AT BT CT p δ lam T I A B C ↔
      ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A I ∧
        (∀ t ∈ I, HasDerivWithinAt B
          ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt C
          (-1 / 2 * ‖B t‖ ^ 2 - δ ^ 2 * A t -
            lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ))
          I t) ∧
        (T ∈ I → A T = AT ∧ B T = BT ∧ C T = CT) :=
  Iff.rfl

/-- Subset monotonicity for `IsQuadAnsatzODELiteralOn`. -/
theorem IsQuadAnsatzODELiteralOn.mono {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {I J : Set ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (h : IsQuadAnsatzODELiteralOn a b AT BT CT p δ lam T J A B C) (hsub : I ⊆ J) :
    IsQuadAnsatzODELiteralOn a b AT BT CT p δ lam T I A B C :=
  ⟨h.1.mono hsub, fun t ht ↦ (h.2.1 t (hsub ht)).mono hsub,
    fun t ht ↦ (h.2.2.1 t (hsub ht)).mono hsub, fun hT ↦ h.2.2.2 (hsub hT)⟩

/-- When `n = 1` and `c = 0`, `IsQuadAnsatzODELiteralOn` coincides with
`IsQuadAnsatzODERepairedOn`. -/
theorem isQuadAnsatzODELiteralOn_iff_isQuadAnsatzODERepairedOn_one_zero {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin 1)} {AT : ℝ} {BT : EuclideanSpace ℝ (Fin 1)} {CT : ℝ}
    {p : EuclideanSpace ℝ (Fin 1) → ℝ} {δ lam T : ℝ} {I : Set ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin 1)} {C : ℝ → ℝ} :
    IsQuadAnsatzODELiteralOn a b AT BT CT p δ lam T I A B C ↔
      IsQuadAnsatzODERepairedOn a b 0 AT BT CT p δ lam T I A B C := by
  simp [isQuadAnsatzODELiteralOn_iff, isQuadAnsatzODERepairedOn_iff]

end PDEPredicates

/-! ### 5. Characteristic flow, moment formulas, and Gaussian fundamental solution -/

section CharacteristicFlowAndMoments

/-- Integral exponent $R(t, \eta) = \int_\eta^t A(\tau)\,d\tau$ along the characteristic flow. -/
def riccatiExponent (A : ℝ → ℝ) (t η : ℝ) : ℝ :=
  ∫ τ in η..t, A τ

/-- Definitional unfolding of `riccatiExponent`. -/
theorem riccatiExponent_def (A : ℝ → ℝ) (t η : ℝ) :
    riccatiExponent A t η = ∫ τ in η..t, A τ :=
  rfl

/-- Evaluation formula for `riccatiExponent`. -/
@[simp, grind =]
theorem riccatiExponent_apply (A : ℝ → ℝ) (t η : ℝ) :
    riccatiExponent A t η = ∫ τ in η..t, A τ :=
  rfl

/-- At equal endpoints, `riccatiExponent A t t = 0`. -/
theorem riccatiExponent_self (A : ℝ → ℝ) (t : ℝ) : riccatiExponent A t t = 0 := by
  simp [riccatiExponent_apply]

/-- Characteristic flow map $\mathcal{R}(t, \eta, \omega) = e^{2 R(t, \eta)} \omega$. -/
def charFlow {n : ℕ} (A : ℝ → ℝ) (t η : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Real.exp (2 * riccatiExponent A t η) • ω

/-- Definitional unfolding of `charFlow`. -/
theorem charFlow_def {n : ℕ} (A : ℝ → ℝ) (t η : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    charFlow A t η ω = Real.exp (2 * riccatiExponent A t η) • ω :=
  rfl

/-- Evaluation formula for `charFlow`. -/
@[simp, grind =]
theorem charFlow_apply {n : ℕ} (A : ℝ → ℝ) (t η : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    charFlow A t η ω = Real.exp (2 * riccatiExponent A t η) • ω :=
  rfl

/-- At `η = t`, `charFlow A t t ω = ω`. -/
theorem charFlow_self {n : ℕ} (A : ℝ → ℝ) (t : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    charFlow A t t ω = ω := by
  simp [charFlow_apply]

/-- Spatial Fourier symbol of the KFFP equation at time `η` and frequency `r`:
$\frac{\delta^2}{2}\|r\|^2 + i \langle B(\eta), r \rangle - (\hat{p}(r) - 1)\lambda$. -/
def mfgSymbol {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ lam η : ℝ) (r : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (δ ^ 2 / 2 : ℂ) * (‖r‖ ^ 2 : ℂ) + Complex.I * (⟪B η, r⟫_ℝ : ℂ) -
    (mfgFourier p r - 1) * (lam : ℂ)

/-- Definitional unfolding of `mfgSymbol`. -/
theorem mfgSymbol_def {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam η : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    mfgSymbol B p δ lam η r =
      (δ ^ 2 / 2 : ℂ) * (‖r‖ ^ 2 : ℂ) + Complex.I * (⟪B η, r⟫_ℝ : ℂ) -
        (mfgFourier p r - 1) * (lam : ℂ) :=
  rfl

/-- Evaluation formula for `mfgSymbol`. -/
@[simp, grind =]
theorem mfgSymbol_apply {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam η : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    mfgSymbol B p δ lam η r =
      (δ ^ 2 / 2 : ℂ) * (‖r‖ ^ 2 : ℂ) + Complex.I * (⟪B η, r⟫_ℝ : ℂ) -
        (mfgFourier p r - 1) * (lam : ℂ) :=
  rfl

/-- For any jump density `p`, `mfgSymbol` vanishes at `r = 0`. -/
theorem mfgSymbol_zero_of_isJumpDensity {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p) (δ lam η : ℝ) :
    mfgSymbol B p δ lam η 0 = 0 := by
  rw [mfgSymbol_apply, mfgFourier_zero_of_isJumpDensity hp]
  simp

/-- Characteristic function $\hat{G}(t, \omega)$ of the fundamental solution along `charFlow`. -/
def fundCharFun {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-∫ η in (0 : ℝ)..t, mfgSymbol B p δ lam η (charFlow A t η ω))

/-- Definitional unfolding of `fundCharFun`. -/
theorem fundCharFun_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    fundCharFun A B p δ lam t ω =
      Complex.exp (-∫ η in (0 : ℝ)..t, mfgSymbol B p δ lam η (charFlow A t η ω)) :=
  rfl

/-- Evaluation formula for `fundCharFun`. -/
@[simp, grind =]
theorem fundCharFun_apply {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    fundCharFun A B p δ lam t ω =
      Complex.exp (-∫ η in (0 : ℝ)..t, mfgSymbol B p δ lam η (charFlow A t η ω)) :=
  rfl

/-- At `t = 0`, `fundCharFun A B p δ lam 0 ω = 1`. -/
theorem fundCharFun_zero {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    fundCharFun A B p δ lam 0 ω = 1 := by
  simp [fundCharFun_apply]

/-- For any jump density `p`, `fundCharFun` equals `1` at `ω = 0`. -/
theorem fundCharFun_zero_right {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p) (δ lam t : ℝ) :
    fundCharFun A B p δ lam t 0 = 1 := by
  rw [fundCharFun_apply]
  simp_rw [charFlow_apply, smul_zero, mfgSymbol_zero_of_isJumpDensity B hp]
  simp

/-- Characteristic function $\hat{m}(t, \omega) = \hat{G}(t, \omega) \,
\hat{\mu}_0(\mathcal{R}(t, 0, \omega))$ of the solution with initial measure `μ₀`. -/
def solCharFun {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : ℂ :=
  fundCharFun A B p δ lam t ω * measureMfgFourier μ₀ (charFlow A t 0 ω)

/-- Definitional unfolding of `solCharFun`. -/
theorem solCharFun_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    solCharFun A B p δ lam μ₀ t ω =
      fundCharFun A B p δ lam t ω * measureMfgFourier μ₀ (charFlow A t 0 ω) :=
  rfl

/-- Evaluation formula for `solCharFun`. -/
@[simp, grind =]
theorem solCharFun_apply {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    solCharFun A B p δ lam μ₀ t ω =
      fundCharFun A B p δ lam t ω * measureMfgFourier μ₀ (charFlow A t 0 ω) :=
  rfl

/-- At `t = 0`, `solCharFun A B p δ lam μ₀ 0 ω = measureMfgFourier μ₀ ω`. -/
theorem solCharFun_zero {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (ω : EuclideanSpace ℝ (Fin n)) :
    solCharFun A B p δ lam μ₀ 0 ω = measureMfgFourier μ₀ ω := by
  simp [solCharFun_apply]

/-- For a point-mass initial measure `Measure.dirac 0`, `solCharFun` reduces to
`fundCharFun`. -/
theorem solCharFun_dirac_zero {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam t : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    solCharFun A B p δ lam (Measure.dirac 0) t ω = fundCharFun A B p δ lam t ω := by
  rw [solCharFun_apply, measureMfgFourier_dirac]
  simp

/-- Mean $\mathbb{E}(X_t^0) = \int_0^t e^{2 R(t,\eta)} (B(\eta) + \lambda \mathcal{M}_1)\,d\eta$
of the fundamental solution. -/
def fundMean {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) • (B η + lam • jumpFirstMoment p)

/-- Definitional unfolding of `fundMean`. -/
theorem fundMean_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam t : ℝ) :
    fundMean A B p lam t =
      ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) • (B η + lam • jumpFirstMoment p) :=
  rfl

/-- Evaluation formula for `fundMean`. -/
@[simp, grind =]
theorem fundMean_apply {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam t : ℝ) :
    fundMean A B p lam t =
      ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) • (B η + lam • jumpFirstMoment p) :=
  rfl

/-- At `t = 0`, `fundMean A B p lam 0 = 0`. -/
theorem fundMean_zero {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) : fundMean A B p lam 0 = 0 := by
  simp [fundMean_apply]

/-- Total scalar variance $\mathbb{V}(X_t^0) = (n \delta^2 + \lambda \mathcal{M}_2)
\int_0^t e^{4 R(t,\eta)}\,d\eta$ of the fundamental solution in `ℝⁿ`. -/
def fundVar {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam t : ℝ) : ℝ :=
  ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) *
    ∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η)

/-- Definitional unfolding of `fundVar`. -/
theorem fundVar_def {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam t : ℝ) :
    fundVar A p δ lam t =
      ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) *
        ∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η) :=
  rfl

/-- Evaluation formula for `fundVar`. -/
@[simp, grind =]
theorem fundVar_apply {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam t : ℝ) :
    fundVar A p δ lam t =
      ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) *
        ∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η) :=
  rfl

/-- At `t = 0`, `fundVar A p δ lam 0 = 0`. -/
theorem fundVar_zero {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) :
    fundVar A p δ lam 0 = 0 := by
  simp [fundVar_apply]

/-- Expectation $\mathbb{E}(t) = \mathbb{E}(X_t^0) + e^{2 R(t,0)} E_0$ along the characteristic
flow for initial expectation `E₀`. -/
def solMean {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (E₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  fundMean A B p lam t + Real.exp (2 * riccatiExponent A t 0) • E₀

/-- Definitional unfolding of `solMean`. -/
theorem solMean_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (E₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    solMean A B p lam E₀ t =
      fundMean A B p lam t + Real.exp (2 * riccatiExponent A t 0) • E₀ :=
  rfl

/-- Evaluation formula for `solMean`. -/
@[simp, grind =]
theorem solMean_apply {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (E₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    solMean A B p lam E₀ t =
      fundMean A B p lam t + Real.exp (2 * riccatiExponent A t 0) • E₀ :=
  rfl

/-- At `t = 0`, `solMean A B p lam E₀ 0 = E₀`. -/
theorem solMean_zero {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (E₀ : EuclideanSpace ℝ (Fin n)) :
    solMean A B p lam E₀ 0 = E₀ := by
  simp [solMean_apply]

/-- Total scalar variance $\mathbb{V}(t) = \mathbb{V}(X_t^0) + e^{4 R(t,0)} V_0$ along the
characteristic flow for initial variance `V₀`. -/
def solVar {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam V₀ t : ℝ) : ℝ :=
  fundVar A p δ lam t + Real.exp (4 * riccatiExponent A t 0) * V₀

/-- Definitional unfolding of `solVar`. -/
theorem solVar_def {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam V₀ t : ℝ) :
    solVar A p δ lam V₀ t =
      fundVar A p δ lam t + Real.exp (4 * riccatiExponent A t 0) * V₀ :=
  rfl

/-- Evaluation formula for `solVar`. -/
@[simp, grind =]
theorem solVar_apply {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam V₀ t : ℝ) :
    solVar A p δ lam V₀ t =
      fundVar A p δ lam t + Real.exp (4 * riccatiExponent A t 0) * V₀ :=
  rfl

/-- At `t = 0`, `solVar A p δ lam V₀ 0 = V₀`. -/
theorem solVar_zero {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam V₀ : ℝ) :
    solVar A p δ lam V₀ 0 = V₀ := by
  simp [solVar_apply]

/-- Unscaled expectation formula $\mathbb{E}(X_t^0) + E_0$ without the characteristic scaling
factor $e^{2 R(t,0)}$ on $E_0$. -/
def literalMean {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (E₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  fundMean A B p lam t + E₀

/-- Definitional unfolding of `literalMean`. -/
theorem literalMean_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (E₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    literalMean A B p lam E₀ t = fundMean A B p lam t + E₀ :=
  rfl

/-- Evaluation formula for `literalMean`. -/
@[simp, grind =]
theorem literalMean_apply {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (E₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    literalMean A B p lam E₀ t = fundMean A B p lam t + E₀ :=
  rfl

/-- At `t = 0`, `literalMean A B p lam E₀ 0 = E₀`. -/
theorem literalMean_zero {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (E₀ : EuclideanSpace ℝ (Fin n)) :
    literalMean A B p lam E₀ 0 = E₀ := by
  simp [literalMean_apply]

/-- Unscaled one-dimensional variance formula $(\delta^2 + \lambda \mathcal{M}_2)
\int_0^t e^{4 R(t,\eta)}\,d\eta + V_0$ without the dimension factor $n$ on $\delta^2$ or the
characteristic scaling factor $e^{4 R(t,0)}$ on $V_0$. -/
def literalVar {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam V₀ t : ℝ) : ℝ :=
  (δ ^ 2 + lam * jumpSecondMoment p) *
    (∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η)) + V₀

/-- Definitional unfolding of `literalVar`. -/
theorem literalVar_def {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ lam V₀ t : ℝ) :
    literalVar A p δ lam V₀ t =
      (δ ^ 2 + lam * jumpSecondMoment p) *
        (∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η)) + V₀ :=
  rfl

/-- Evaluation formula for `literalVar`. -/
@[simp, grind =]
theorem literalVar_apply {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ lam V₀ t : ℝ) :
    literalVar A p δ lam V₀ t =
      (δ ^ 2 + lam * jumpSecondMoment p) *
        (∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η)) + V₀ :=
  rfl

/-- At `t = 0`, `literalVar A p δ lam V₀ 0 = V₀`. -/
theorem literalVar_zero {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ lam V₀ : ℝ) : literalVar A p δ lam V₀ 0 = V₀ := by
  simp [literalVar_apply]

/-- Dimension-normalized nonlocal jump remainder $\mathcal{Q}(t, w) = \int_0^t
(\hat{p}(\mathcal{R}) - 1 + i \langle \mathcal{M}_1, \mathcal{R} \rangle +
\frac{\mathcal{M}_2}{2n} \|\mathcal{R}\|^2)\,d\eta$. -/
def jumpRemainder {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ η in (0 : ℝ)..t,
    mfgFourier p (charFlow A t η w) - 1 +
      Complex.I * (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ) +
      (jumpSecondMoment p / (2 * n) : ℂ) * (‖charFlow A t η w‖ ^ 2 : ℂ)

/-- Definitional unfolding of `jumpRemainder`. -/
theorem jumpRemainder_def {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    jumpRemainder A p t w =
      ∫ η in (0 : ℝ)..t,
        mfgFourier p (charFlow A t η w) - 1 +
          Complex.I * (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ) +
          (jumpSecondMoment p / (2 * n) : ℂ) * (‖charFlow A t η w‖ ^ 2 : ℂ) :=
  rfl

/-- Evaluation formula for `jumpRemainder`. -/
@[simp, grind =]
theorem jumpRemainder_apply {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    jumpRemainder A p t w =
      ∫ η in (0 : ℝ)..t,
        mfgFourier p (charFlow A t η w) - 1 +
          Complex.I * (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ) +
          (jumpSecondMoment p / (2 * n) : ℂ) * (‖charFlow A t η w‖ ^ 2 : ℂ) :=
  rfl

/-- At `t = 0`, `jumpRemainder A p 0 w = 0`. -/
theorem jumpRemainder_zero {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : jumpRemainder A p 0 w = 0 := by
  simp [jumpRemainder_apply]

/-- Unshifted nonlocal jump remainder $\int_0^t (\hat{p}(\mathcal{R}) - 1 + i \langle
\mathcal{M}_1, \mathcal{R} \rangle)\,d\eta$ without the quadratic variance shift. -/
def literalJumpRemainder {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ η in (0 : ℝ)..t,
    mfgFourier p (charFlow A t η w) - 1 +
      Complex.I * (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ)

/-- Definitional unfolding of `literalJumpRemainder`. -/
theorem literalJumpRemainder_def {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    literalJumpRemainder A p t w =
      ∫ η in (0 : ℝ)..t,
        mfgFourier p (charFlow A t η w) - 1 +
          Complex.I * (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ) :=
  rfl

/-- Evaluation formula for `literalJumpRemainder`. -/
@[simp, grind =]
theorem literalJumpRemainder_apply {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    literalJumpRemainder A p t w =
      ∫ η in (0 : ℝ)..t,
        mfgFourier p (charFlow A t η w) - 1 +
          Complex.I * (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ) :=
  rfl

/-- At `t = 0`, `literalJumpRemainder A p 0 w = 0`. -/
theorem literalJumpRemainder_zero {n : ℕ} (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : literalJumpRemainder A p 0 w = 0 := by
  simp [literalJumpRemainder_apply]

/-- Isotropic Gaussian fundamental solution density on $\mathbb{R}^n$ with mean $\mu$ and
per-coordinate variance $v$:
$\mathcal{G}(x) = (\sqrt{2\pi v})^{-n} \exp(-\|x - \mu\|^2 / (2v))$. -/
def gaussianFundSol (n : ℕ) (v : ℝ) (μ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ ^ n * Real.exp (-‖x - μ‖ ^ 2 / (2 * v))

/-- Definitional unfolding of `gaussianFundSol`. -/
theorem gaussianFundSol_def (n : ℕ) (v : ℝ) (μ x : EuclideanSpace ℝ (Fin n)) :
    gaussianFundSol n v μ x =
      (Real.sqrt (2 * Real.pi * v))⁻¹ ^ n * Real.exp (-‖x - μ‖ ^ 2 / (2 * v)) :=
  rfl

/-- Evaluation formula for `gaussianFundSol`. -/
@[simp, grind =]
theorem gaussianFundSol_apply (n : ℕ) (v : ℝ) (μ x : EuclideanSpace ℝ (Fin n)) :
    gaussianFundSol n v μ x =
      (Real.sqrt (2 * Real.pi * v))⁻¹ ^ n * Real.exp (-‖x - μ‖ ^ 2 / (2 * v)) :=
  rfl

/-- For `0 < v`, `gaussianFundSol n v μ x` is strictly positive everywhere. -/
theorem gaussianFundSol_pos {n : ℕ} {v : ℝ} (hv : 0 < v) (μ x : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianFundSol n v μ x := by
  rw [gaussianFundSol_apply]
  positivity

/-- Identification of the isotropic Gaussian fundamental solution `gaussianFundSol n v μ x` with
the translated heat kernel `TauCeti.heatKernel (v / 2) (x - μ)` for `0 < v`. -/
theorem gaussianFundSol_eq_heatKernel {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ x : EuclideanSpace ℝ (Fin n)) :
    gaussianFundSol n v μ x = TauCeti.heatKernel (v / 2) (x - μ) := by
  rw [gaussianFundSol_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    Real.inv_sqrt_pow_eq_rpow (by positivity)]
  have h1 : 4 * Real.pi * (v / 2) = 2 * Real.pi * v := by ring
  have h2 : 4 * (v / 2) = 2 * v := by ring
  rw [h1, h2]

end CharacteristicFlowAndMoments

end Papers.arxiv_2301_07076

end
