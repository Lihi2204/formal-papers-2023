module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import TauCeti.Analysis.Convolution.Young
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.One

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Convolution Operators, Fourier Multipliers, and Fractional Powers of $-\Delta$

This module formalizes the Fourier-analytic and convolution-operator background from
Section 2, Section 3, and Appendix A of Christoph Fischbacher, Fritz Gesztesy, and
Roger Nichols, *"A Bessel Analog of the Riesz Composition Formula"* (`arXiv:2311.05095v1`,
`main.tex`).

## Main declarations

* Ball-truncated $L^2$ Fourier and inverse Fourier limit representations:
  `integrable_indicator_closedBall`, `memLp_indicator_closedBall`,
  `memLp_bochnerFourier_indicator_closedBall`,
  `memLp_bochnerFourierInv_indicator_closedBall`,
  `bochnerFourier_indicator_closedBall`,
  `tendsto_bochnerFourier_indicator_closedBall_lp`,
  `tendsto_bochnerFourierInv_indicator_closedBall_lp`.
* Bounded multiplication operators on $L^2(\mathbb{R}^n)$:
  `boundedMultOp`, `norm_boundedMultOp`, `boundedMultOpOfMemLp`,
  `norm_boundedMultOpOfMemLp`.
* Bounded Fourier multipliers $g(-i\nabla)$ and kernel representations:
  `fourierMultiplierOp`, `norm_fourierMultiplierOp`,
  `fourierMultiplierOp_eq_conj_bochnerPlancherelEquiv`,
  `integrable_fourierMultiplierOp_kernel_of_memLp_two`,
  `fourierMultiplierOp_ae_eq_integral_of_memLp_two`,
  `ae_integrable_fourierMultiplierOp_kernel_of_integrable`,
  `fourierMultiplierOp_ae_eq_integral_of_integrable`,
  `fourierMultiplierOp_ae_eq_convolution_of_bochnerFourier`.
* Young's inequality, $L^p$ convolution operators $A_g f = f * g$ for $1 \le p \le \infty$,
  and exact operator norms for nonnegative kernels:
  `eLpNorm_complex_convolution_le_of_inv_add_inv_eq`,
  `convOpLp`, `convOpLp_apply_ae`, `convOpLp_apply_ae_swap`, `ae_integrable_convOpLp`,
  `norm_convOpLp_le`, `norm_convOpLp_eq_of_ae_nonneg`,
  `norm_convOpLp_eq_integral_re_of_ae_nonneg`.
* Unbounded negative fractional powers $H_0^{-\alpha}$ of the free Laplacian:
  `laplacianNegPowSymbol`, `freeLaplacianNegPow`, `mem_freeLaplacianNegPow_domain_iff`,
  `mem_freeLaplacianNegPow_ofReal_domain_iff`, `isClosed_freeLaplacianNegPow`,
  `dense_freeLaplacianNegPow_domain`, `isSelfAdjoint_freeLaplacianNegPow_ofReal`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):
* Appendix A, eq. `(A.1)` (lines 1278–1284):
  `tendsto_bochnerFourier_indicator_closedBall_lp`,
  `tendsto_bochnerFourierInv_indicator_closedBall_lp`.
* Section 2, Lemma 2.3 (eq. `(2.33)`, lines 708–738):
  `boundedMultOp`, `norm_boundedMultOp`.
* Section 2, eq. `(2.39)` (lines 741–745):
  `fourierMultiplierOp_eq_conj_bochnerPlancherelEquiv`.
* Appendix A, Theorem A.1 (eq. `(A.2)`, lines 1289–1301):
  `integrable_fourierMultiplierOp_kernel_of_memLp_two`,
  `fourierMultiplierOp_ae_eq_integral_of_memLp_two`,
  `ae_integrable_fourierMultiplierOp_kernel_of_integrable`,
  `fourierMultiplierOp_ae_eq_integral_of_integrable`,
  `fourierMultiplierOp_ae_eq_convolution_of_bochnerFourier`.
* Appendix A, eqs. `(A.3)`–`(A.6)` (lines 1304–1325):
  `eLpNorm_complex_convolution_le_of_inv_add_inv_eq`, `convOpLp`, `norm_convOpLp_le`.
* Appendix A, Theorem A.2 (eq. `(A.8)`, lines 1329–1422):
  `norm_convOpLp_eq_of_ae_nonneg`, `norm_convOpLp_eq_integral_re_of_ae_nonneg`.
* Section 3, eq. `(3.8)` (lines 920–925):
  `laplacianNegPowSymbol`, `freeLaplacianNegPow`, `mem_freeLaplacianNegPow_ofReal_domain_iff`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Convolution ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2311_05095

/-! ### 1. Ball-Truncated $L^2$ Fourier Limit Representations -/

section BallTruncation

variable (n : ℕ)

/-- Cutting off an `L²(ℝⁿ)` element to a closed ball produces a square-integrable function. -/
theorem memLp_indicator_closedBall
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R : ℝ) :
    MemLp ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f) 2 volume :=
  (Lp.memLp f).indicator measurableSet_closedBall.nullMeasurableSet

/-- Cutting off an `L²(ℝⁿ)` element to a closed ball produces an integrable function. -/
theorem integrable_indicator_closedBall
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R : ℝ) :
    Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f) volume := by
  have hfin : IsFiniteMeasure
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hon : IntegrableOn (f : EuclideanSpace ℝ (Fin n) → ℂ)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) volume :=
    ((Lp.memLp f).restrict (Metric.closedBall 0 R)).integrable (by norm_num)
  exact hon.integrable_indicator measurableSet_closedBall

/-- The angular-frequency Bochner–Fourier integral of a ball-truncated `L²(ℝⁿ)` function lies in
`L²(ℝⁿ)`. -/
theorem memLp_bochnerFourier_indicator_closedBall
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R : ℝ) :
    MemLp (MeasureTheory.bochnerFourier
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f)) 2 volume :=
  (integrable_indicator_closedBall n f R).memLp_bochnerFourier_two
    (memLp_indicator_closedBall n f R)

/-- The inverse angular-frequency Bochner–Fourier integral of a ball-truncated `L²(ℝⁿ)` function
lies in `L²(ℝⁿ)`. -/
theorem memLp_bochnerFourierInv_indicator_closedBall
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R : ℝ) :
    MemLp (MeasureTheory.bochnerFourierInv
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f)) 2 volume := by
  have hint := integrable_indicator_closedBall n f R
  have hmem := memLp_indicator_closedBall n f R
  exact (Lp.memLp ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
    (hmem.toLp _))).ae_eq (hint.coeFn_bochnerPlancherelEquiv_symm_toLp hmem)

/-- Pointwise integral formula for the Bochner–Fourier transform of a ball-truncated `L²(ℝⁿ)`
function. -/
theorem bochnerFourier_indicator_closedBall
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.bochnerFourier
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f) ξ =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x := by
  rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin]
  congr 1
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R <;> simp [hx]

/-- Pointwise integral formula for the inverse Bochner–Fourier transform of a ball-truncated
`L²(ℝⁿ)` function. -/
theorem bochnerFourierInv_indicator_closedBall
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.bochnerFourierInv
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f) x =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) • f ξ := by
  rw [MeasureTheory.bochnerFourierInv_def, finrank_euclideanSpace_fin]
  congr 1
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R <;> simp [hξ]

private theorem tendsto_indicator_closedBall_lp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Tendsto
      (fun R : ℝ ↦ (memLp_indicator_closedBall n f R).toLp
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f))
      atTop (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hlim : Tendsto (fun R : ℝ ↦
      eLpNorm ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f - (f : _ → ℂ))
        2 volume) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
      (Eventually.of_forall fun R ↦ (Lp.aestronglyMeasurable f).indicator measurableSet_closedBall)
      (Lp.memLp f) (C := 1) ?_ ?_
    · refine Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ ?_
      simp only [ENNReal.coe_one, one_mul]
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖x‖] with R hR
      have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR
      exact (indicator_of_mem hx (f : EuclideanSpace ℝ (Fin n) → ℂ)).symm
  refine hlim.congr fun R ↦ eLpNorm_congr_ae ?_
  exact ((memLp_indicator_closedBall n f R).coeFn_toLp.sub EventuallyEq.rfl).symm

/-- **$L^2$ ball-limit representation of the Bochner–Plancherel transform**: as `R → ∞`, the
`L²` classes of the ball-truncated Bochner–Fourier integrals converge in `L²(ℝⁿ)` to
`bochnerPlancherelEquiv`. -/
theorem tendsto_bochnerFourier_indicator_closedBall_lp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Tendsto
      (fun R : ℝ ↦ (memLp_bochnerFourier_indicator_closedBall n f R).toLp
        (MeasureTheory.bochnerFourier
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f)))
      atTop
      (𝓝 (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f)) := by
  have heq : ∀ R : ℝ,
      (memLp_bochnerFourier_indicator_closedBall n f R).toLp
        (MeasureTheory.bochnerFourier
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f)) =
      MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        ((memLp_indicator_closedBall n f R).toLp
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator f)) := fun R ↦ Lp.ext <|
    (memLp_bochnerFourier_indicator_closedBall n f R).coeFn_toLp.trans
      ((integrable_indicator_closedBall n f R).coeFn_bochnerPlancherelEquiv_toLp
        (memLp_indicator_closedBall n f R)).symm
  simp_rw [heq]
  exact ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).continuous.tendsto
    f).comp (tendsto_indicator_closedBall_lp n f)

/-- **$L^2$ ball-limit representation of the inverse Bochner–Plancherel transform**: as `R → ∞`,
the `L²` classes of the ball-truncated inverse Bochner–Fourier integrals converge in `L²(ℝⁿ)` to
`(bochnerPlancherelEquiv).symm`. -/
theorem tendsto_bochnerFourierInv_indicator_closedBall_lp
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Tendsto
      (fun R : ℝ ↦ (memLp_bochnerFourierInv_indicator_closedBall n g R).toLp
        (MeasureTheory.bochnerFourierInv
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator g)))
      atTop
      (𝓝 ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm g)) := by
  have heq : ∀ R : ℝ,
      (memLp_bochnerFourierInv_indicator_closedBall n g R).toLp
        (MeasureTheory.bochnerFourierInv
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator g)) =
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        ((memLp_indicator_closedBall n g R).toLp
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator g)) := fun R ↦ Lp.ext <|
    (memLp_bochnerFourierInv_indicator_closedBall n g R).coeFn_toLp.trans
      ((integrable_indicator_closedBall n g R).coeFn_bochnerPlancherelEquiv_symm_toLp
        (memLp_indicator_closedBall n g R)).symm
  simp_rw [heq]
  exact ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
    ).symm.continuous.tendsto g).comp (tendsto_indicator_closedBall_lp n g)

end BallTruncation

/-! ### 2. Bounded Multiplication Operators on $L^2(\mathbb{R}^n)$ -/

section BoundedMultiplication

/-- Multiplication by an `L^∞(ℝⁿ)` symbol `h` as a bounded linear operator on `L²(ℝⁿ)`. -/
def boundedMultOp (n : ℕ) (h : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  MeasureTheory.Lp.multiplicationOperator h

/-- Definitional unfolding of `boundedMultOp`. -/
theorem boundedMultOp_def (n : ℕ) (h : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    boundedMultOp n h = MeasureTheory.Lp.multiplicationOperator h :=
  rfl

/-- Almost-everywhere action of `boundedMultOp`. -/
theorem boundedMultOp_apply_ae (n : ℕ) (h : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (boundedMultOp n h f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x ↦ h x * f x := by
  simpa only [boundedMultOp_def, smul_eq_mul] using MeasureTheory.Lp.multiplicationOperator_ae h f

/-- Multiplying by `1 ∈ L^∞(ℝⁿ)` gives the identity operator on `L²(ℝⁿ)`. -/
@[simp]
theorem boundedMultOp_one (n : ℕ) :
    boundedMultOp n (1 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      ContinuousLinearMap.id ℂ _ := by
  have h1 : (1 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      algebraMap ℂ (Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) 1 :=
    (map_one _).symm
  rw [boundedMultOp_def, h1, MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]

/-- Composition of bounded multiplication operators multiplies their `L^∞` symbols. -/
theorem boundedMultOp_mul (n : ℕ) (h₁ h₂ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    boundedMultOp n (h₁ * h₂) = (boundedMultOp n h₁).comp (boundedMultOp n h₂) :=
  (MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator h₁ h₂).symm

/-- Additivity of `boundedMultOp` in the `L^∞` symbol. -/
theorem boundedMultOp_add (n : ℕ) (h₁ h₂ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    boundedMultOp n (h₁ + h₂) = boundedMultOp n h₁ + boundedMultOp n h₂ :=
  MeasureTheory.Lp.multiplicationOperator_add h₁ h₂

/-- Complex scalar homogeneity of `boundedMultOp` in the `L^∞` symbol. -/
theorem boundedMultOp_smul (n : ℕ) (c : ℂ)
    (h : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    boundedMultOp n (c • h) = c • boundedMultOp n h :=
  MeasureTheory.Lp.multiplicationOperator_smul c h

/-- **Exact operator norm of a bounded multiplication operator**: the operator norm on `L²(ℝⁿ)`
equals the `L^∞(ℝⁿ)` norm of the symbol. -/
theorem norm_boundedMultOp (n : ℕ) (h : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖boundedMultOp n h‖ = ‖h‖ :=
  MeasureTheory.Lp.norm_multiplicationOperator h

/-- Bounded multiplication operator on `L²(ℝⁿ)` induced by a function `g ∈ L^∞(ℝⁿ)`. -/
def boundedMultOpOfMemLp (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : MemLp g ∞ volume) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  boundedMultOp n (hg.toLp g)

/-- Definitional unfolding of `boundedMultOpOfMemLp`. -/
theorem boundedMultOpOfMemLp_def (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : MemLp g ∞ volume) :
    boundedMultOpOfMemLp n g hg = boundedMultOp n (hg.toLp g) :=
  rfl

/-- Almost-everywhere action of `boundedMultOpOfMemLp`. -/
theorem boundedMultOpOfMemLp_apply_ae (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : MemLp g ∞ volume) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (boundedMultOpOfMemLp n g hg f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ g x * f x := by
  filter_upwards [boundedMultOp_apply_ae n (hg.toLp g) f, hg.coeFn_toLp] with x h1 h2
  rw [boundedMultOpOfMemLp_def, h1, h2]

/-- Exact operator norm of `boundedMultOpOfMemLp` as the essential supremum norm of `g`. -/
theorem norm_boundedMultOpOfMemLp (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : MemLp g ∞ volume) :
    ‖boundedMultOpOfMemLp n g hg‖ = (eLpNorm g ∞ volume).toReal := by
  rw [boundedMultOpOfMemLp_def, norm_boundedMultOp, Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]

/-- Almost everywhere equal `L^∞` symbols define the same bounded multiplication operator. -/
theorem boundedMultOpOfMemLp_congr_ae {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₁ : MemLp g₁ ∞ volume) (hg₂ : MemLp g₂ ∞ volume) (h : g₁ =ᵐ[volume] g₂) :
    boundedMultOpOfMemLp n g₁ hg₁ = boundedMultOpOfMemLp n g₂ hg₂ := by
  have hto : hg₁.toLp g₁ = hg₂.toLp g₂ :=
    Lp.ext (hg₁.coeFn_toLp.trans (h.trans hg₂.coeFn_toLp.symm))
  rw [boundedMultOpOfMemLp_def, boundedMultOpOfMemLp_def, hto]

/-- Multiplying two `L^∞` functions preserves `MemLp _ ∞`. -/
theorem memLp_top_mul {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₁ : MemLp g₁ ∞ volume) (hg₂ : MemLp g₂ ∞ volume) :
    MemLp (g₁ * g₂) ∞ volume :=
  (Lp.memLp ((hg₁.toLp g₁) * (hg₂.toLp g₂))).ae_eq <| by
    filter_upwards [MeasureTheory.Lp.coeFn_mul (hg₁.toLp g₁) (hg₂.toLp g₂),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x hm h1 h2
    simp only [Pi.mul_apply] at hm ⊢
    rw [hm, h1, h2]

/-- Composition of `boundedMultOpOfMemLp` operators corresponds to pointwise multiplication of
symbols. -/
theorem boundedMultOpOfMemLp_mul {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₁ : MemLp g₁ ∞ volume) (hg₂ : MemLp g₂ ∞ volume) (hg₁₂ : MemLp (g₁ * g₂) ∞ volume) :
    boundedMultOpOfMemLp n (g₁ * g₂) hg₁₂ =
      (boundedMultOpOfMemLp n g₁ hg₁).comp (boundedMultOpOfMemLp n g₂ hg₂) := by
  have hto : hg₁₂.toLp (g₁ * g₂) = hg₁.toLp g₁ * hg₂.toLp g₂ := by
    apply Lp.ext
    filter_upwards [hg₁₂.coeFn_toLp, MeasureTheory.Lp.coeFn_mul (hg₁.toLp g₁) (hg₂.toLp g₂),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x h12 hm h1 h2
    simp only [Pi.mul_apply] at h12 hm ⊢
    rw [h12, hm, h1, h2]
  rw [boundedMultOpOfMemLp_def, hto, boundedMultOp_mul]
  rfl

end BoundedMultiplication

/-! ### 3. Bounded Fourier Multipliers $g(-i\nabla)$ and $L^2$ Kernel Representation -/

section FourierMultiplier

/-- Bounded Fourier multiplier operator `g(-i∇) = ℱ⁻¹ ∘ M_g ∘ ℱ` on `L²(ℝⁿ)` associated with an
essentially bounded symbol `g ∈ L^∞(ℝⁿ)`. -/
def fourierMultiplierOp (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : MemLp g ∞ volume) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
    ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedMultOpOfMemLp n g hg).comp
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        ).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `fourierMultiplierOp`. -/
theorem fourierMultiplierOp_def (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : MemLp g ∞ volume) :
    fourierMultiplierOp n g hg =
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((boundedMultOpOfMemLp n g hg).comp
          (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
            ).toContinuousLinearEquiv.toContinuousLinearMap) :=
  rfl

/-- Application formula for `fourierMultiplierOp`. -/
@[simp, grind =]
theorem fourierMultiplierOp_apply (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : MemLp g ∞ volume) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fourierMultiplierOp n g hg f =
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (boundedMultOpOfMemLp n g hg
          (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f)) :=
  rfl

/-- Applying `bochnerPlancherelEquiv` to `fourierMultiplierOp` recovers multiplication by the symbol
on the Fourier side. -/
theorem bochnerPlancherelEquiv_fourierMultiplierOp (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : MemLp g ∞ volume) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (fourierMultiplierOp n g hg f) =
      boundedMultOpOfMemLp n g hg
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f) := by
  rw [fourierMultiplierOp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Almost-everywhere Fourier-side action of `fourierMultiplierOp`. -/
theorem bochnerPlancherelEquiv_fourierMultiplierOp_apply_ae (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : MemLp g ∞ volume)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (fourierMultiplierOp n g hg f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ g ξ * (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f) ξ := by
  rw [bochnerPlancherelEquiv_fourierMultiplierOp]
  exact boundedMultOpOfMemLp_apply_ae n g hg _

/-- Exact operator norm of a bounded Fourier multiplier on `L²(ℝⁿ)`. -/
theorem norm_fourierMultiplierOp (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : MemLp g ∞ volume) :
    ‖fourierMultiplierOp n g hg‖ = (eLpNorm g ∞ volume).toReal := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  have hle : ‖fourierMultiplierOp n g hg‖ ≤ ‖boundedMultOpOfMemLp n g hg‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [fourierMultiplierOp_apply, LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [F.norm_map])
  have hge : ‖boundedMultOpOfMemLp n g hg‖ ≤ ‖fourierMultiplierOp n g hg‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    have hnorm : ‖boundedMultOpOfMemLp n g hg u‖ = ‖fourierMultiplierOp n g hg (F.symm u)‖ := by
      rw [fourierMultiplierOp_apply, F.apply_symm_apply, LinearIsometryEquiv.norm_map]
    rw [hnorm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [F.symm.norm_map])
  exact (le_antisymm hle hge).trans (norm_boundedMultOpOfMemLp n g hg)

/-- The Fourier multiplier with constant symbol `1` is the identity operator on `L²(ℝⁿ)`. -/
@[simp]
theorem fourierMultiplierOp_one (n : ℕ) (h1 : MemLp (1 : EuclideanSpace ℝ (Fin n) → ℂ) ∞ volume) :
    fourierMultiplierOp n 1 h1 = ContinuousLinearMap.id ℂ _ := by
  ext1 f
  have hto : h1.toLp (1 : EuclideanSpace ℝ (Fin n) → ℂ) = 1 :=
    Lp.ext (h1.coeFn_toLp.trans (MeasureTheory.Lp.coeFn_one (E := ℂ) (μ := volume)).symm)
  rw [fourierMultiplierOp_apply, boundedMultOpOfMemLp_def, hto, boundedMultOp_one]
  simp

/-- Composition of Fourier multipliers multiplies their symbols pointwise. -/
theorem fourierMultiplierOp_mul {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₁ : MemLp g₁ ∞ volume) (hg₂ : MemLp g₂ ∞ volume) (hg₁₂ : MemLp (g₁ * g₂) ∞ volume) :
    fourierMultiplierOp n (g₁ * g₂) hg₁₂ =
      (fourierMultiplierOp n g₁ hg₁).comp (fourierMultiplierOp n g₂ hg₂) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, fourierMultiplierOp_apply,
    LinearIsometryEquiv.apply_symm_apply]
  congr 1
  rw [boundedMultOpOfMemLp_mul hg₁ hg₂ hg₁₂, ContinuousLinearMap.comp_apply]

/-- Almost everywhere equal symbols yield the same Fourier multiplier operator. -/
theorem fourierMultiplierOp_congr_ae {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₁ : MemLp g₁ ∞ volume) (hg₂ : MemLp g₂ ∞ volume) (h : g₁ =ᵐ[volume] g₂) :
    fourierMultiplierOp n g₁ hg₁ = fourierMultiplierOp n g₂ hg₂ := by
  ext1 f
  simp only [fourierMultiplierOp_apply, boundedMultOpOfMemLp_congr_ae hg₁ hg₂ h]

/-- For an almost-everywhere even symbol `g (-ξ) = g ξ`, conjugating `M_g` by `ℱ` and `ℱ⁻¹` in
either order yields the same operator: `ℱ ∘ M_g ∘ ℱ⁻¹ = ℱ⁻¹ ∘ M_g ∘ ℱ`. -/
theorem fourierMultiplierOp_eq_conj_bochnerPlancherelEquiv {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g ∞ volume)
    (heven : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, g (-ξ) = g ξ) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((boundedMultOpOfMemLp n g hg).comp
          (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
            ).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      fourierMultiplierOp n g hg := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  let R := MeasureTheory.Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin n)) ℂ
    (-1) (by norm_num)
  have hF_symm : F.symm = F.trans R := MeasureTheory.Lp.bochnerPlancherelEquiv_symm_eq
  have hR_symm : R.symm = R := by
    rw [MeasureTheory.Lp.dilateLinearIsometryEquiv_symm]; congr 1; norm_num
  have hF_eq : F = R.trans F.symm := by
    simpa [LinearIsometryEquiv.symm_trans, hR_symm] using
      congrArg LinearIsometryEquiv.symm hF_symm
  have hRR : R.trans R = LinearIsometryEquiv.refl ℂ _ := by
    rw [MeasureTheory.Lp.dilateLinearIsometryEquiv_trans]; simp
  have hR_comm : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      R (boundedMultOpOfMemLp n g hg u) = boundedMultOpOfMemLp n g hg (R u) := by
    intro u
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (-1 : ℝ) • ξ)
        volume volume := Measure.quasiMeasurePreserving_smul volume (by norm_num)
    filter_upwards [MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
        (boundedMultOpOfMemLp n g hg u),
      hqmp.ae_eq_comp (boundedMultOpOfMemLp_apply_ae n g hg u),
      boundedMultOpOfMemLp_apply_ae n g hg (R u),
      MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) u,
      heven] with ξ hξ1 hξ2 hξ3 hξ4 hξe
    dsimp only [Function.comp_apply] at hξ2
    have hpow : (|(-1 : ℝ)| ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) : ℝ) = 1 := by
      norm_num
    rw [hξ1, hξ2, hξ3, hξ4, hpow, one_smul, one_smul, neg_one_smul, hξe]
  ext1 f
  change F (boundedMultOpOfMemLp n g hg (F.symm f)) = F.symm (boundedMultOpOfMemLp n g hg (F f))
  have hFs : F.symm f = R (F f) := by rw [hF_symm]; rfl
  have hFa : ∀ w, F w = F.symm (R w) := fun w ↦ by
    conv_lhs => rw [hF_eq]
    rfl
  rw [hFs, hFa, hR_comm]
  have hRRf : R (R (F f)) = F f := by change (R.trans R) (F f) = F f; rw [hRR]; rfl
  rw [hRRf]

/-- Specialization of `fourierMultiplierOp_eq_conj_bochnerPlancherelEquiv` to radial symbols of the
form `ξ ↦ φ (‖ξ‖ ^ 2)`. -/
theorem fourierMultiplierOp_eq_conj_bochnerPlancherelEquiv_normSq {n : ℕ}
    (φ : ℝ → ℂ) (hg : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ φ (‖ξ‖ ^ 2)) ∞ volume) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((boundedMultOpOfMemLp n (fun ξ ↦ φ (‖ξ‖ ^ 2)) hg).comp
          (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
            ).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      fourierMultiplierOp n (fun ξ ↦ φ (‖ξ‖ ^ 2)) hg :=
  fourierMultiplierOp_eq_conj_bochnerPlancherelEquiv hg (.of_forall fun _ ↦ by simp [norm_neg])

/-- Pointwise integrability of the convolution kernel integral in the `L^∞ ∩ L²` case of the
Fourier multiplier representation theorem. -/
theorem integrable_fourierMultiplierOp_kernel_of_memLp_two {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_two : MemLp g 2 volume)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦
      ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (hg_two.toLp g)) (x - y) * f y) volume :=
  ((Lp.memLp ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
    (hg_two.toLp g))).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp f)

private theorem bochnerPlancherelEquiv_star_sub_left {n : ℕ}
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n))
    (hux : MemLp (fun y ↦ star (h (x - y))) 2 volume) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      (hux.toLp (fun y ↦ star (h (x - y)))) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
        star ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ h) ξ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ
  have hmem_T1 : ∀ u : Lp ℂ 2 (volume : Measure E),
      MemLp (fun y ↦ star (u (x - y))) 2 volume := fun u ↦
    ((Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).star
  let T1 : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) :=
    fun u ↦ (hmem_T1 u).toLp (fun y ↦ star (u (x - y)))
  have hmem_T2 : ∀ u : Lp ℂ 2 (volume : Measure E),
      MemLp (fun ξ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * star ((F u) ξ)) 2 volume := by
    intro u
    refine (Lp.memLp (F u)).of_le_mul (c := 1) ?_ (.of_forall fun ξ ↦ ?_)
    · have hexp : Measurable (fun ξ : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)).neg.mul continuous_const)).measurable
      exact hexp.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (F u)))
    · have hre : (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [norm_mul, Complex.norm_exp, norm_star, hre, Real.exp_zero, one_mul]
  let T2 : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) :=
    fun u ↦ (hmem_T2 u).toLp (fun ξ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * star ((F u) ξ))
  have h_eq_lp : ∀ u : Lp ℂ 2 (volume : Measure E), F (T1 u) = T2 u := by
    intro u
    have hT1_cont : Continuous (fun v : Lp ℂ 2 (volume : Measure E) ↦ F (T1 v)) := by
      refine F.continuous.comp (Isometry.continuous fun u₁ u₂ ↦ ?_)
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
      congr 2
      have hdiff : (⇑(T1 u₁ - T1 u₂) : E → ℂ) =ᵐ[volume]
          fun y ↦ star ((u₁ - u₂ : Lp ℂ 2 (volume : Measure E)) (x - y)) := by
        have hsub := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_sub u₁ u₂)
        filter_upwards [Lp.coeFn_sub (T1 u₁) (T1 u₂), (hmem_T1 u₁).coeFn_toLp,
          (hmem_T1 u₂).coeFn_toLp, hsub] with y hy h1 h2 hxy
        dsimp only [Function.comp_apply] at hxy
        rw [hy, Pi.sub_apply, h1, h2, ← star_sub, ← Pi.sub_apply, ← hxy]
      rw [eLpNorm_congr_ae hdiff]
      have hnorm_eq : (fun y ↦ ‖star ((u₁ - u₂ : Lp ℂ 2 (volume : Measure E)) (x - y))‖ₑ) =
          fun y ↦ ‖(u₁ - u₂ : Lp ℂ 2 (volume : Measure E)) (x - y)‖ₑ := by ext y; simp
      have hmeas_sub : AEStronglyMeasurable
          (fun y ↦ (u₁ - u₂ : Lp ℂ 2 (volume : Measure E)) (x - y)) volume :=
        (Lp.aestronglyMeasurable _).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)
      rw [← eLpNorm_eNorm _ (continuous_star.comp_aestronglyMeasurable hmeas_sub), hnorm_eq,
        eLpNorm_eNorm _ hmeas_sub]
      exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _)
        (Measure.measurePreserving_sub_left volume x)
    have hT2_cont : Continuous T2 := by
      refine Isometry.continuous fun u₁ u₂ ↦ ?_
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      congr 1
      rw [Lp.norm_def, Lp.norm_def]
      have hdiff : (⇑(T2 u₁ - T2 u₂) : E → ℂ) =ᵐ[volume]
          fun ξ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
            star ((F (u₁ - u₂) : Lp ℂ 2 (volume : Measure E)) ξ) := by
        filter_upwards [Lp.coeFn_sub (T2 u₁) (T2 u₂), (hmem_T2 u₁).coeFn_toLp,
          (hmem_T2 u₂).coeFn_toLp, Lp.coeFn_sub (F u₁) (F u₂)] with ξ hξ h1 h2 hFsub
        rw [hξ, Pi.sub_apply, h1, h2, ← mul_sub, ← star_sub,
          ← Pi.sub_apply (⇑(F u₁)) (⇑(F u₂)) ξ, ← hFsub, map_sub F u₁ u₂]
      have hnorm_eq : (fun ξ ↦ ‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
            star ((F (u₁ - u₂) : Lp ℂ 2 (volume : Measure E)) ξ)‖ₑ) =
          fun ξ ↦ ‖(F (u₁ - u₂) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ := by
        ext ξ
        have hre : (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I).re = 0 := by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_exp, hre, Real.exp_zero, ENNReal.ofReal_one,
          one_mul, ← ofReal_norm, norm_star, ofReal_norm]
      congr 1
      rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable (T2 u₁ - T2 u₂)),
        eLpNorm_congr_ae (hdiff.mono fun _ h ↦ congrArg (‖·‖ₑ) h),
        hnorm_eq, eLpNorm_eNorm _ (Lp.aestronglyMeasurable (F (u₁ - u₂))),
        ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
        ← Lp.norm_def, ← Lp.norm_def, F.norm_map]
    refine DenseRange.induction_on (p := fun v ↦ F (T1 v) = T2 v)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
      (isClosed_eq hT1_cont hT2_cont) fun φ ↦ ?_
    change F (T1 (φ.toLp 2 volume)) = T2 (φ.toLp 2 volume)
    have hφ_int0 : Integrable (φ : E → ℂ) volume := φ.integrable
    have hφ_int : Integrable (fun y ↦ star (φ (x - y))) volume :=
      memLp_one_iff_integrable.mp
        (((memLp_one_iff_integrable.mpr hφ_int0).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)).star)
    have hφ_mem : MemLp (fun y ↦ star (φ (x - y))) 2 volume :=
      ((φ.memLp 2 volume).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).star
    have hT1_eq : T1 (φ.toLp 2 volume) = hφ_mem.toLp (fun y ↦ star (φ (x - y))) := by
      apply Lp.ext
      have hsub := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp 2 volume)
      filter_upwards [(hmem_T1 (φ.toLp 2 volume)).coeFn_toLp, hφ_mem.coeFn_toLp,
        hsub] with y h1 h2 h3
      dsimp only [Function.comp_apply] at h3
      rw [h1, h2, h3]
    have hφ_lp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : E → ℂ) :=
      Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
    rw [hT1_eq]
    apply Lp.ext
    filter_upwards [hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ_mem,
      (hmem_T2 (φ.toLp 2 volume)).coeFn_toLp,
      hφ_int0.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume)] with ξ h1 h2 h3
    rw [h1, h2, hφ_lp, h3, MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def,
      Complex.real_smul, Complex.real_smul]
    have hchg : ∫ y : E, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • star (φ (x - y)) =
        ∫ z : E, Complex.exp (-(⟪x - z, ξ⟫_ℝ : ℂ) * Complex.I) * star (φ z) := by
      simpa only [sub_sub_cancel, smul_eq_mul] using
        integral_sub_left_eq_self
          (fun z : E ↦ Complex.exp (-(⟪x - z, ξ⟫_ℝ : ℂ) * Complex.I) * star (φ z)) volume x
    have hexp_split : (fun z : E ↦ Complex.exp (-(⟪x - z, ξ⟫_ℝ : ℂ) * Complex.I) * star (φ z)) =
        fun z : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          star (Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * φ z) := by
      ext z
      rw [star_mul', Complex.star_def, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) = (⟪z, ξ⟫_ℝ : ℂ) * Complex.I := by
        simp [map_mul, Complex.conj_ofReal]
      rw [hconj, ← mul_assoc, ← Complex.exp_add, inner_sub_left]
      congr 2; push_cast; ring
    rw [hchg, hexp_split, integral_const_mul]
    simp_rw [Complex.star_def]
    rw [integral_conj]
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  exact (Lp.ext_iff.mp (h_eq_lp h)).trans (hmem_T2 h).coeFn_toLp

/-- Integral kernel representation of `fourierMultiplierOp n g` when the symbol `g` lies in
`L^∞(ℝⁿ) ∩ L²(ℝⁿ)`. -/
theorem fourierMultiplierOp_ae_eq_integral_of_memLp_two {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_inf : MemLp g ∞ volume) (hg_two : MemLp g 2 volume)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (fourierMultiplierOp n g hg_inf f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
        ∫ y : EuclideanSpace ℝ (Fin n),
          ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
            (hg_two.toLp g)) (x - y) * f y := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ
  let g_check := F.symm (hg_two.toLp g)
  let ψ : E → ℂ := fun ξ ↦ g ξ * (F f) ξ
  have hψ_int : Integrable ψ volume := hg_two.integrable_mul (Lp.memLp (F f))
  have hψ_mem : MemLp ψ 2 volume :=
    (Lp.memLp (boundedMultOpOfMemLp n g hg_inf (F f))).ae_eq
      (boundedMultOpOfMemLp_apply_ae n g hg_inf (F f))
  have hbm : boundedMultOpOfMemLp n g hg_inf (F f) = hψ_mem.toLp ψ :=
    Lp.ext ((boundedMultOpOfMemLp_apply_ae n g hg_inf (F f)).trans hψ_mem.coeFn_toLp.symm)
  have hL : (fourierMultiplierOp n g hg_inf f : E → ℂ) =ᵐ[volume]
      MeasureTheory.bochnerFourierInv ψ := by
    rw [fourierMultiplierOp_apply, hbm]
    exact hψ_int.coeFn_bochnerPlancherelEquiv_symm_toLp hψ_mem
  refine hL.trans (.of_forall fun x ↦ ?_)
  have hux : MemLp (fun y ↦ star (g_check (x - y))) 2 volume :=
    ((Lp.memLp g_check).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).star
  let u_x : Lp ℂ 2 (volume : Measure E) := hux.toLp (fun y ↦ star (g_check (x - y)))
  have hinner1 : ⟪u_x, f⟫_ℂ = ∫ y : E, g_check (x - y) * f y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hux.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]
  have hFg : (F g_check : E → ℂ) =ᵐ[volume] g := by
    rw [show F g_check = hg_two.toLp g from F.apply_symm_apply (hg_two.toLp g)]
    exact hg_two.coeFn_toLp
  have hinner2 : ⟪F u_x, F f⟫_ℂ =
      ∫ ξ : E, Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * ψ ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [bochnerPlancherelEquiv_star_sub_left g_check x hux, hFg] with ξ hξ1 hξ2
    have hconj : starRingEnd ℂ (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) = (⟪ξ, x⟫_ℝ : ℂ) * Complex.I := by
      simp [map_mul, Complex.conj_ofReal, real_inner_comm]
    rw [hξ1, RCLike.inner_apply, starRingEnd_apply, star_mul', star_star, hξ2,
      Complex.star_def, ← Complex.exp_conj, hconj]
    dsimp only [ψ]
    ring
  have h_eq := (F.inner_map_map u_x f).symm.trans hinner2
  rw [hinner1] at h_eq
  rw [MeasureTheory.bochnerFourierInv_def, finrank_euclideanSpace_fin]
  congr 1
  simpa only [smul_eq_mul] using h_eq.symm

end FourierMultiplier

/-! ### 4. Young's Inequality and Convolution Operators on $L^p(\mathbb{R}^n)$ -/

section ConvolutionOperator

/-- **Young's convolution inequality** on `ℝⁿ` for complex-valued functions: for `1 ≤ p, q ≤ ∞`
with `p⁻¹ + q⁻¹ = 1 + r⁻¹`, `‖g * h‖_r ≤ ‖g‖_p ‖h‖_q`. -/
theorem eLpNorm_complex_convolution_le_of_inv_add_inv_eq {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → ℂ} {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹)
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    eLpNorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) r volume ≤
      eLpNorm g p volume * eLpNorm h q volume := by
  have hmul_norm : ‖(ContinuousLinearMap.mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
        rw [one_mul]; exact norm_mul_le a b
  have hmul : ‖(ContinuousLinearMap.mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hmul_norm
  calc eLpNorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) r volume
      ≤ ‖(ContinuousLinearMap.mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ *
          eLpNorm g p volume * eLpNorm h q volume :=
        MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
          (ContinuousLinearMap.mul ℂ ℂ) hp hq hpqr hg hh
    _ ≤ 1 * eLpNorm g p volume * eLpNorm h q volume := by gcongr
    _ = eLpNorm g p volume * eLpNorm h q volume := by rw [one_mul]

private theorem ae_lt_top_of_eLpNorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hlt : eLpNorm u p μ < ⊤) : ∀ᵐ x ∂μ, u x < ⊤ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hu.aestronglyMeasurable] at hlt
    exact ae_le_eLpNormEssSup.mono fun x hx ↦ hx.trans_lt hlt
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hint : ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ ≠ ∞ :=
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hlt).ne
    refine (ae_lt_top' (hu.eNorm.pow_const p.toReal) hint).mono fun x hx ↦ ?_
    simpa only [eNorm_eq_self, ENNReal.rpow_lt_top_iff_of_pos hpos] using hx

/-- Almost everywhere integrability of `y ↦ g (x - y) * f y` for `g ∈ L¹(ℝⁿ)` and `f ∈ Lᵖ(ℝⁿ)`,
for all `1 ≤ p ≤ ∞`. -/
theorem ae_integrable_convolution_of_integrable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g volume)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, Integrable (fun y ↦ g (x - y) * f y) volume := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hyoung := MeasureTheory.eLpNorm_lconvolution_le (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) (p := 1) (q := p) (r := p) le_rfl hp (by simp)
    hg.aestronglyMeasurable.eNorm (Lp.aestronglyMeasurable f).eNorm
  have hlt : eLpNorm ((fun t ↦ ‖g t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖f t‖ₑ) p volume < ⊤ := by
    refine hyoung.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · rw [eLpNorm_eNorm _ hg.aestronglyMeasurable]
      exact (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top
    · rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable f)]
      exact Lp.eLpNorm_lt_top f
  have hae := ae_lt_top_of_eLpNorm_lt_top hp0
    (aemeasurable_lconvolution hg.aestronglyMeasurable.eNorm (Lp.aestronglyMeasurable f).eNorm) hlt
  refine hae.mono fun x hx ↦ ?_
  have hmeas : AEStronglyMeasurable (fun y ↦ g (x - y) * f y) volume :=
    (hg.aestronglyMeasurable.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)).mul (Lp.aestronglyMeasurable f)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlint : (∫⁻ y, ‖g (x - y) * f y‖ₑ ∂volume) =
      ((fun t ↦ ‖g t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖f t‖ₑ) x := by
    rw [lconvolution_def]
    simp_rw [neg_add_eq_sub, eNorm_mul]
    rw [← lintegral_sub_left_eq_self (fun y ↦ ‖g y‖ₑ * ‖f (x - y)‖ₑ) x]
    exact lintegral_congr fun y ↦ by rw [sub_sub_cancel]
  rwa [hlint]

private theorem ae_integrable_convolution_of_integrable_swap {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g volume)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, Integrable (fun y ↦ f (x - y) * g y) volume := by
  refine (ae_integrable_convolution_of_integrable hg f).mono fun x hx ↦ ?_
  rw [show (fun y ↦ f (x - y) * g y) = fun y ↦ g (x - (x - y)) * f (x - y) from
    funext fun y ↦ by rw [sub_sub_cancel, mul_comm]]
  exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hx).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume x))

/-- Membership in `Lᵖ(ℝⁿ)` for the convolution `x ↦ ∫ y, f (x - y) * g y` of `g ∈ L¹(ℝⁿ)` and
`f ∈ Lᵖ(ℝⁿ)` (`1 ≤ p ≤ ∞`). -/
theorem memLp_convolution_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g volume)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), f (x - y) * g y) p volume := by
  have heq : (fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), f (x - y) * g y) =
      g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
    ext x; rw [convolution_def]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [mul_comm])
  rw [heq]
  have hyoung := eLpNorm_complex_convolution_le_of_inv_add_inv_eq (n := n) (p := 1) (q := p)
    (r := p) le_rfl Fact.out (by simp) hg.aestronglyMeasurable (Lp.aestronglyMeasurable f)
  exact hyoung.trans_lt (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top
    (Lp.eLpNorm_lt_top f))

/-- Bounded convolution operator `A_g f = f * g` on `Lᵖ(ℝⁿ)` for an integrable kernel `g ∈ L¹(ℝⁿ)`
and any exponent `1 ≤ p ≤ ∞`. -/
def convOpLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : Integrable g volume) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_convolution_right hg f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_convolution_right hg (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_convolution_right hg f₁).toLp _)
            ((memLp_convolution_right hg f₂).toLp _),
          (memLp_convolution_right hg f₁).coeFn_toLp,
          (memLp_convolution_right hg f₂).coeFn_toLp,
          ae_integrable_convolution_of_integrable_swap hg f₁,
          ae_integrable_convolution_of_integrable_swap hg f₂] with x h12 hadd h1 h2 hi1 hi2
        rw [h12, hadd, Pi.add_apply, h1, h2, ← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        have hsub := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_add f₁ f₂)
        filter_upwards [hsub] with y hy
        dsimp only [Function.comp_apply] at hy
        rw [hy, Pi.add_apply, add_mul]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_convolution_right hg (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_convolution_right hg f).toLp _),
          (memLp_convolution_right hg f).coeFn_toLp] with x hcf hsmul hf
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hsub := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c f)
        filter_upwards [hsub] with y hy
        dsimp only [Function.comp_apply] at hy
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (∫ x, ‖g x‖) fun f ↦ by
      rw [Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (memLp_convolution_right hg f).coeFn_toLp]
      have heq : (fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), f (x - y) * g y) =
          g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
        ext x; rw [convolution_def]
        exact integral_congr_ae (.of_forall fun y ↦ by simp [mul_comm])
      rw [heq]
      have hyoung := eLpNorm_complex_convolution_le_of_inv_add_inv_eq (n := n) (p := 1) (q := p)
        (r := p) le_rfl Fact.out (by simp) hg.aestronglyMeasurable (Lp.aestronglyMeasurable f)
      have htop : eLpNorm g 1 volume * eLpNorm f p volume ≠ ⊤ :=
        (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top
          (Lp.eLpNorm_lt_top f)).ne
      refine (ENNReal.toReal_mono htop hyoung).trans_eq ?_
      rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable, ← Lp.norm_def]

/-- Definitional unfolding of `convOpLp` on an element `f ∈ Lᵖ(ℝⁿ)`. -/
theorem convOpLp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : Integrable g volume) (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    convOpLp n p g hg f = (memLp_convolution_right hg f).toLp _ :=
  rfl

/-- Almost-everywhere action of `convOpLp` as `x ↦ ∫ y, f (x - y) * g y`. -/
theorem convOpLp_apply_ae (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : Integrable g volume) (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (convOpLp n p g hg f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), f (x - y) * g y :=
  (memLp_convolution_right hg f).coeFn_toLp

/-- Almost-everywhere action of `convOpLp` with swapped variables `x ↦ ∫ y, g (x - y) * f y`. -/
theorem convOpLp_apply_ae_swap (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : Integrable g volume)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (convOpLp n p g hg f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), g (x - y) * f y := by
  refine (convOpLp_apply_ae n p g hg f).trans (.of_forall fun x ↦ ?_)
  have heq := integral_sub_left_eq_self (fun z ↦ g (x - z) * f z) volume x
  simpa only [sub_sub_cancel, mul_comm] using heq

/-- For almost every `x ∈ ℝⁿ`, the convolution integrand `y ↦ g (x - y) * f y` is integrable. -/
theorem ae_integrable_convOpLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : Integrable g volume)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, Integrable (fun y ↦ g (x - y) * f y) volume :=
  ae_integrable_convolution_of_integrable hg f

/-- Operator norm bound for `convOpLp`: `‖convOpLp n p g hg‖ ≤ ∫ x, ‖g x‖`. -/
theorem norm_convOpLp_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : Integrable g volume) :
    ‖convOpLp n p g hg‖ ≤ ∫ x, ‖g x‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

end ConvolutionOperator

/-! ### 5. $L^1$ Kernel Representation for Bounded Fourier Multipliers -/

section L1KernelMultiplier

/-- If `K ∈ L¹(ℝⁿ)` satisfies `bochnerFourier K = (2π)^{-n/2} g` a.e., then `g` is essentially
bounded (`MemLp g ∞ volume`). -/
theorem memLp_top_of_bochnerFourier_eq_smul {n : ℕ}
    {K g : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Integrable K volume)
    (hKg : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume,
      MeasureTheory.bochnerFourier K ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • g ξ) :
    MemLp g ∞ volume := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : Continuous (MeasureTheory.bochnerFourier K) := by
    have heq : MeasureTheory.bochnerFourier K = fun ξ ↦
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
          (𝓕 K ((2 * Real.pi)⁻¹ • ξ)) := by
      ext ξ
      rw [MeasureTheory.bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin]
    rw [heq]
    exact (hK.continuous_fourier.comp
      (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))).const_smul
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ)
  have hbd : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) • MeasureTheory.bochnerFourier K ξ‖ ≤
        ∫ x : EuclideanSpace ℝ (Fin n), ‖K x‖ := by
    intro ξ
    rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin, smul_smul,
      ← Real.rpow_add hpi_pos]
    have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_smul]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    have hre : (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only
    rw [norm_smul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
  have hae : (fun ξ ↦ ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) •
      MeasureTheory.bochnerFourier K ξ) =ᵐ[volume] g := by
    refine hKg.mono fun ξ hξ ↦ ?_
    dsimp only
    rw [hξ, smul_smul, ← Real.rpow_add hpi_pos]
    have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_smul]
  have hcont' : Continuous (fun ξ ↦ ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) •
      MeasureTheory.bochnerFourier K ξ) := hcont.const_smul ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ)
  exact (memLp_top_of_bound hcont'.aestronglyMeasurable (∫ x, ‖K x‖) (.of_forall hbd)).ae_eq hae

/-- Almost-everywhere integrability of the convolution kernel integral for `k = g^∨ ∈ L¹(ℝⁿ)`. -/
theorem ae_integrable_fourierMultiplierOp_kernel_of_integrable {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) → ℂ} (hk : Integrable k volume)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, Integrable (fun y ↦ k (x - y) * f y) volume :=
  ae_integrable_convOpLp n 2 k hk f

/-- Integral kernel representation of `fourierMultiplierOp n g` when `g = bochnerFourier k` a.e.
with `k ∈ L¹(ℝⁿ)`. -/
theorem fourierMultiplierOp_ae_eq_integral_of_integrable {n : ℕ}
    {g k : EuclideanSpace ℝ (Fin n) → ℂ} (hg_inf : MemLp g ∞ volume) (hk : Integrable k volume)
    (hgk : g =ᵐ[volume] MeasureTheory.bochnerFourier k)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (fourierMultiplierOp n g hg_inf f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
        ∫ y : EuclideanSpace ℝ (Fin n), k (x - y) * f y := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ
  let T1 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    fourierMultiplierOp n g hg_inf
  let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  let T2 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    c • convOpLp n 2 k hk
  have hT_eq : T1 = T2 := by
    ext1 u
    refine DenseRange.induction_on (p := fun v ↦ T1 v = T2 v)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
      (isClosed_eq T1.continuous T2.continuous) fun φ ↦ ?_
    change T1 (φ.toLp 2 volume) = T2 (φ.toLp 2 volume)
    apply F.injective
    have hφ_int : Integrable (φ : E → ℂ) volume := φ.integrable
    have hφ_lp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : E → ℂ) :=
      Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
    have hconv_int : Integrable
        (fun x ↦ c • (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : E → ℂ)) x) volume :=
      (hk.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hφ_int).smul c
    have hT2_ae : (T2 (φ.toLp 2 volume) : E → ℂ) =ᵐ[volume]
        fun x ↦ c • (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : E → ℂ)) x := by
      filter_upwards [Lp.coeFn_smul c (convOpLp n 2 k hk (φ.toLp 2 volume)),
        convOpLp_apply_ae_swap n 2 k hk (φ.toLp 2 volume)] with x hx1 hx2
      dsimp only [T2]
      rw [smul_apply, hx1, Pi.smul_apply, hx2]
      congr 1
      have h1 : ∫ y : E, k (x - y) * (φ.toLp 2 volume) y = ∫ y : E, k (x - y) * φ y := by
        refine integral_congr_ae ?_
        filter_upwards [φ.coeFn_toLp 2 volume] with y hy
        rw [hy]
      rw [h1, convolution_def]
      have hsub := integral_sub_left_eq_self (fun t ↦ k t * φ (x - t)) volume x
      simp only [sub_sub_cancel] at hsub
      simpa only [ContinuousLinearMap.mul_apply'] using hsub
    have hconv_mem : MemLp (fun x ↦ c • (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : E → ℂ)) x) 2
        volume := (Lp.memLp (T2 (φ.toLp 2 volume))).ae_eq hT2_ae
    have hT2_eq : T2 (φ.toLp 2 volume) = hconv_mem.toLp _ :=
      Lp.ext (hT2_ae.trans hconv_mem.coeFn_toLp.symm)
    apply Lp.ext
    filter_upwards
      [bochnerPlancherelEquiv_fourierMultiplierOp_apply_ae n g hg_inf (φ.toLp 2 volume),
        hgk, hφ_int.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume),
        hconv_int.coeFn_bochnerPlancherelEquiv_toLp hconv_mem] with ξ h1 hgkξ hφF h2
    dsimp only [T1] at h1 ⊢
    rw [h1, hgkξ, hT2_eq, h2, hφ_lp, hφF, MeasureTheory.bochnerFourier_eq_smul_fourier,
      MeasureTheory.bochnerFourier_eq_smul_fourier, MeasureTheory.bochnerFourier_eq_smul_fourier,
      finrank_euclideanSpace_fin]
    have hscale : (fun x : E ↦ c • (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : E → ℂ)) x) =
        (c : ℂ) • (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : E → ℂ)) := by
      ext x; simp [Complex.real_smul]
    have hF_scale : 𝓕 ((c : ℂ) • (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : E → ℂ)))
        ((2 * Real.pi)⁻¹ • ξ) = (c : ℂ) •
        𝓕 (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : E → ℂ)) ((2 * Real.pi)⁻¹ • ξ) :=
      congrFun (VectorFourier.fourierIntegral_const_smul 𝐞 volume (innerₗ E) _ (c : ℂ)) _
    rw [hscale, hF_scale, Real.fourier_mul_convolution_eq hk hφ_int ((2 * Real.pi)⁻¹ • ξ)]
    simp only [c, Complex.real_smul, smul_eq_mul]; ring
  have hTf : T1 f = T2 f := congrArg (· f) hT_eq
  change (T1 f : E → ℂ) =ᵐ[volume] _
  rw [hTf]
  filter_upwards [Lp.coeFn_smul c (convOpLp n 2 k hk f), convOpLp_apply_ae_swap n 2 k hk f]
    with x hx1 hx2
  dsimp only [T2]
  rw [smul_apply, hx1, Pi.smul_apply, hx2]

/-- Rescaled kernel representation for `fourierMultiplierOp`: if `K ∈ L¹(ℝⁿ)` satisfies
`bochnerFourier K = (2π)^{-n/2} g` a.e., then `fourierMultiplierOp n g hg_inf f` equals a.e.
the unnormalized convolution `x ↦ ∫ y, K (x - y) * f y`. -/
theorem fourierMultiplierOp_ae_eq_convolution_of_bochnerFourier {n : ℕ}
    {K g : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Integrable K volume)
    (hKg : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume,
      MeasureTheory.bochnerFourier K ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • g ξ)
    (hg_inf : MemLp g ∞ volume := memLp_top_of_bochnerFourier_eq_smul hK hKg)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (fourierMultiplierOp n g hg_inf f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), K (x - y) * f y := by
  let c_pos : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2)
  let c_neg : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcc : c_neg * c_pos = 1 := by
    dsimp only [c_neg, c_pos]
    rw [← Real.rpow_add hpi_pos, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  let k : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ c_pos • K x
  have hk : Integrable k volume := hK.smul c_pos
  have hgk : g =ᵐ[volume] MeasureTheory.bochnerFourier k := by
    refine hKg.mono fun ξ hξ ↦ ?_
    have hk_eq : MeasureTheory.bochnerFourier k ξ = c_pos • MeasureTheory.bochnerFourier K ξ := by
      rw [MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def]
      have hint_eq : ∫ x, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • k x =
          c_pos • ∫ x, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • K x := by
        rw [← integral_smul]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [k]; rw [smul_comm])
      rw [hint_eq, smul_comm]
    rw [hk_eq, hξ, smul_smul, show c_pos * c_neg = 1 by linarith [mul_comm c_pos c_neg], one_smul]
  filter_upwards [fourierMultiplierOp_ae_eq_integral_of_integrable hg_inf hk hgk f] with x hx
  rw [hx]
  have hint_eq : ∫ y, k (x - y) * f y = c_pos • ∫ y, K (x - y) * f y := by
    rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only [k]; simp [Complex.real_smul, mul_assoc])
  rw [hint_eq, smul_smul, show ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) * c_pos = 1 from hcc, one_smul]

end L1KernelMultiplier

/-! ### 6. Exact Operator Norm for Nonnegative Convolution Kernels -/

section NonnegConvolutionNorm

private def hypercubeSet (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-r) r}

private theorem measurableSet_hypercubeSet (n : ℕ) (r : ℝ) : MeasurableSet (hypercubeSet n r) := by
  have heq : hypercubeSet n r =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Icc (-r) r := by
    ext x; simp [hypercubeSet]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable

private theorem volume_hypercubeSet (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (hypercubeSet n r) =
      ENNReal.ofReal ((2 * r) ^ n) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : hypercubeSet n r = e ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-r) r) := by
    ext x; simp [hypercubeSet, e, Pi.le_def, forall_and]
  rw [hpre, he.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith)]
  congr 2; ring

private theorem volumeReal_hypercubeSet (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (hypercubeSet n r) = (2 * r) ^ n := by
  rw [Measure.real_def, volume_hypercubeSet n hr, ENNReal.toReal_ofReal (by positivity)]

private theorem hypercubeSet_sub_mem {n : ℕ} {a b : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ hypercubeSet n a) (hy : y ∈ hypercubeSet n b) :
    x - y ∈ hypercubeSet n (a + b) := by
  intro i
  have hxi := Set.mem_Icc.mp (hx i)
  have hyi := Set.mem_Icc.mp (hy i)
  rw [Set.mem_Icc]; simp only [PiLp.sub_apply]; constructor <;> linarith

/-- Equivalence between `∫ ‖g‖` and `∫ (g ·).re` for an integrable a.e. nonnegative real-valued
function. -/
theorem integral_norm_eq_integral_re_of_ae_nonneg {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hpos : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, 0 ≤ (g x).re ∧ (g x).im = 0) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖g x‖ = ∫ x : EuclideanSpace ℝ (Fin n), (g x).re := by
  refine integral_congr_ae (hpos.mono fun x hx ↦ ?_)
  have hre : g x = ((g x).re : ℂ) := Complex.ext rfl hx.2
  dsimp only
  rw [hre, Complex.norm_real, Real.norm_of_nonneg hx.1, Complex.ofReal_re]

/-- **Exact operator norm of `convOpLp` for a.e. nonnegative kernels**: for any `1 ≤ p ≤ ∞` and
any `g ∈ L¹(ℝⁿ)` with `g ≥ 0` a.e., `‖convOpLp n p g hg‖ = ∫ x, ‖g x‖`. -/
theorem norm_convOpLp_eq_of_ae_nonneg (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g volume)
    (hpos : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, 0 ≤ (g x).re ∧ (g x).im = 0) :
    ‖convOpLp n p g hg‖ = ∫ x : EuclideanSpace ℝ (Fin n), ‖g x‖ := by
  refine le_antisymm (norm_convOpLp_le n p g hg) ?_
  have hμ_ne : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    intro h0
    have hne : (volume : Measure (EuclideanSpace ℝ (Fin n))) Set.univ ≠ 0 :=
      isOpen_univ.measure_ne_zero volume Set.univ_nonempty
    simp [h0] at hne
  rcases eq_or_ne p ∞ with rfl | hp_top
  · let f1 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) := 1
    have hf1_norm : ‖f1‖ = 1 := by simp [f1, MeasureTheory.Lp.norm_one_of_ne_zero hμ_ne]
    have hconv_ae : (convOpLp n ∞ g hg f1 : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        fun _ ↦ ∫ y : EuclideanSpace ℝ (Fin n), g y := by
      refine (convOpLp_apply_ae n ∞ g hg f1).trans (.of_forall fun x ↦ integral_congr_ae ?_)
      have hsub := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
        (MeasureTheory.Lp.coeFn_one (E := ℂ) (μ := volume))
      filter_upwards [hsub] with y hy
      dsimp only [Function.comp_apply] at hy
      rw [show f1 (x - y) = 1 from hy, one_mul]
    have hnorm_const : ‖convOpLp n ∞ g hg f1‖ = ‖∫ y : EuclideanSpace ℝ (Fin n), g y‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hconv_ae, eLpNorm_exponent_top aestronglyMeasurable_const,
        eLpNormEssSup_const _ hμ_ne, toReal_eNorm]
    have hg_re : ∫ y : EuclideanSpace ℝ (Fin n), g y =
        ((∫ y : EuclideanSpace ℝ (Fin n), (g y).re : ℝ) : ℂ) := by
      rw [integral_congr_ae (hpos.mono fun y hy ↦ (Complex.ext rfl hy.2 : g y = ((g y).re : ℂ)))]
      exact integral_complex_ofReal
    have hre_nonneg : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), (g y).re :=
      integral_nonneg_of_ae (hpos.mono fun _ hy ↦ hy.1)
    have hnorm_eq : ‖∫ y : EuclideanSpace ℝ (Fin n), g y‖ =
        ∫ y : EuclideanSpace ℝ (Fin n), ‖g y‖ := by
      rw [hg_re, Complex.norm_real, Real.norm_of_nonneg hre_nonneg,
        integral_norm_eq_integral_re_of_ae_nonneg hpos]
    calc ∫ y : EuclideanSpace ℝ (Fin n), ‖g y‖
        = ‖convOpLp n ∞ g hg f1‖ := by rw [hnorm_const, hnorm_eq]
      _ ≤ ‖convOpLp n ∞ g hg‖ * ‖f1‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖convOpLp n ∞ g hg‖ := by rw [hf1_norm, mul_one]
  · have hp : 1 ≤ p := Fact.out
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have h_step : ∀ j₀ : ℕ, ∫ y in hypercubeSet n (j₀ : ℝ), (g y).re ≤ ‖convOpLp n p g hg‖ := by
      intro j₀
      set M₀ : ℝ := ∫ y in hypercubeSet n (j₀ : ℝ), (g y).re
      have hM₀_nonneg : 0 ≤ M₀ :=
        integral_nonneg_of_ae (ae_restrict_of_ae (hpos.mono fun _ hy ↦ hy.1))
      have hQ_top : ∀ r : ℝ, 0 ≤ r →
          (volume : Measure (EuclideanSpace ℝ (Fin n))) (hypercubeSet n r) ≠ ⊤ := fun r hr ↦ by
        rw [volume_hypercubeSet n hr]; exact ENNReal.ofReal_ne_top
      have h_lower : ∀ j : ℕ, j₀ < j →
          ((((j - j₀ : ℕ) : ℝ) / (j : ℝ)) ^ ((n : ℝ) / p.toReal)) * M₀ ≤
            ‖convOpLp n p g hg‖ := by
        intro j hj
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hj)
        have hj_sub_pos : (0 : ℝ) < ((j - j₀ : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj)
        let cj : ℝ := (2 * (j : ℝ)) ^ (-(n : ℝ) / p.toReal)
        have hcj_nonneg : 0 ≤ cj := by positivity
        let fj : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
          indicatorConstLp p (measurableSet_hypercubeSet n j) (hQ_top j (by positivity))
            (cj : ℂ)
        have hfj_norm : ‖fj‖ = 1 := by
          rw [norm_indicatorConstLp hp0 hp_top, Complex.norm_real, Real.norm_of_nonneg hcj_nonneg,
            volumeReal_hypercubeSet n (by positivity)]
          dsimp only [cj]
          have h2j : (0 : ℝ) < 2 * (j : ℝ) := by positivity
          rw [← Real.rpow_natCast (2 * (j : ℝ)) n, ← Real.rpow_mul h2j.le, ← Real.rpow_add h2j,
            show -(n : ℝ) / p.toReal + (n : ℝ) * (1 / p.toReal) = 0 by ring, Real.rpow_zero]
        let S := hypercubeSet n ((j - j₀ : ℕ) : ℝ)
        let w : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
          indicatorConstLp p (measurableSet_hypercubeSet n ((j - j₀ : ℕ) : ℝ))
            (hQ_top _ (by positivity)) ((cj * M₀ : ℝ) : ℂ)
        have h_ae_le : ∀ᵐ x ∂volume, ‖w x‖ ≤ ‖convOpLp n p g hg fj x‖ := by
          filter_upwards [indicatorConstLp_coeFn (p := p)
              (hs := measurableSet_hypercubeSet n ((j - j₀ : ℕ) : ℝ))
              (hμs := hQ_top _ (by positivity)) (c := ((cj * M₀ : ℝ) : ℂ)),
            convOpLp_apply_ae n p g hg fj,
            ae_integrable_convolution_of_integrable_swap hg fj] with x hwx hcx hix
          by_cases hxS : x ∈ S
          · have hsub_fj : ∀ᵐ y ∂volume,
                fj (x - y) = (hypercubeSet n j).indicator (fun _ ↦ (cj : ℂ)) (x - y) :=
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
                (indicatorConstLp_coeFn (p := p) (hs := measurableSet_hypercubeSet n j)
                  (hμs := hQ_top j (by positivity)) (c := (cj : ℂ)))
            have hg_re_int : Integrable (fun y ↦ (fj (x - y) * g y).re) volume :=
              Complex.reCLM.integrable_comp hix
            have h_re_ae : (fun y ↦ (fj (x - y) * g y).re) =ᵐ[volume]
                fun y ↦ (hypercubeSet n j).indicator (fun _ ↦ cj) (x - y) * (g y).re := by
              filter_upwards [hsub_fj, hpos] with y hyf hyg
              rw [hyf, show g y = ((g y).re : ℂ) from Complex.ext rfl hyg.2]
              by_cases hxy : x - y ∈ hypercubeSet n j <;> simp [hxy]
            have h_nn : 0 ≤ᵐ[volume] fun y ↦
                (hypercubeSet n j).indicator (fun _ ↦ cj) (x - y) * (g y).re :=
              hpos.mono fun _ hyg ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ hcj_nonneg) _) hyg.1
            have h_set_le := setIntegral_le_integral (s := hypercubeSet n (j₀ : ℝ))
              (hg_re_int.congr h_re_ae) h_nn
            have h_on_Q : ∫ y in hypercubeSet n (j₀ : ℝ),
                  (hypercubeSet n j).indicator (fun _ ↦ cj) (x - y) * (g y).re = cj * M₀ := by
              have hcongr : Set.EqOn
                  (fun y ↦ (hypercubeSet n j).indicator (fun _ ↦ cj) (x - y) * (g y).re)
                  (fun y ↦ cj * (g y).re) (hypercubeSet n (j₀ : ℝ)) := fun y hyQ ↦ by
                have hxy : x - y ∈ hypercubeSet n (j : ℝ) := by
                  have hsub := hypercubeSet_sub_mem hxS hyQ
                  have heq_r : (((j - j₀ : ℕ) : ℝ) + (j₀ : ℝ)) = (j : ℝ) := by
                    norm_cast; exact Nat.sub_add_cancel hj.le
                  rwa [heq_r] at hsub
                dsimp only; rw [indicator_of_mem hxy]
              rw [setIntegral_congr_fun (measurableSet_hypercubeSet n _) hcongr,
                integral_const_mul]
            rw [hwx, indicator_of_mem hxS, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg hcj_nonneg hM₀_nonneg), hcx]
            refine le_trans ?_ (Complex.re_le_norm _)
            rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hix]
            simp only [Complex.reCLM_apply]
            rw [integral_congr_ae h_re_ae]
            linarith [h_on_Q, h_set_le]
          · rw [hwx, indicator_of_notMem hxS, norm_zero]; exact norm_nonneg _
        have hw_le : ‖w‖ ≤ ‖convOpLp n p g hg‖ :=
          (Lp.norm_le_norm_of_ae_le h_ae_le).trans
            ((ContinuousLinearMap.le_opNorm _ fj).trans_eq (by rw [hfj_norm, mul_one]))
        have hw_eq : ‖w‖ =
            ((((j - j₀ : ℕ) : ℝ) / (j : ℝ)) ^ ((n : ℝ) / p.toReal)) * M₀ := by
          rw [norm_indicatorConstLp hp0 hp_top, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg hcj_nonneg hM₀_nonneg),
            volumeReal_hypercubeSet n (by positivity)]
          dsimp only [cj]
          have h2j : (0 : ℝ) < 2 * (j : ℝ) := by positivity
          have h2sub : (0 : ℝ) < 2 * ((j - j₀ : ℕ) : ℝ) := by positivity
          rw [← Real.rpow_natCast (2 * ((j - j₀ : ℕ) : ℝ)) n, ← Real.rpow_mul h2sub.le,
            show (n : ℝ) * (1 / p.toReal) = (n : ℝ) / p.toReal by ring,
            show -(n : ℝ) / p.toReal = -((n : ℝ) / p.toReal) by ring, Real.rpow_neg h2j.le]
          calc ((2 * (j : ℝ)) ^ ((n : ℝ) / p.toReal))⁻¹ * M₀ *
                (2 * ((j - j₀ : ℕ) : ℝ)) ^ ((n : ℝ) / p.toReal)
              = ((2 * ((j - j₀ : ℕ) : ℝ)) / (2 * (j : ℝ))) ^ ((n : ℝ) / p.toReal) * M₀ := by
                  rw [Real.div_rpow h2sub.le h2j.le, div_eq_mul_inv]; ring
            _ = ((((j - j₀ : ℕ) : ℝ) / (j : ℝ)) ^ ((n : ℝ) / p.toReal)) * M₀ := by
                  rw [mul_div_mul_left _ _ two_ne_zero]
        rw [← hw_eq]; exact hw_le
      have h_tendsto : Tendsto
          (fun j : ℕ ↦ ((((j - j₀ : ℕ) : ℝ) / (j : ℝ)) ^ ((n : ℝ) / p.toReal)) * M₀)
          atTop (𝓝 M₀) := by
        have hratio : Tendsto (fun j : ℕ ↦ ((j - j₀ : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
          have h1 : ∀ᶠ j : ℕ in atTop,
              ((j - j₀ : ℕ) : ℝ) / (j : ℝ) = 1 - (j₀ : ℝ) / (j : ℝ) := by
            filter_upwards [eventually_ge_atTop (j₀ + 1)] with j hj
            have hj_pos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_sub (by omega)]; field_simp [hj_pos]
          refine Tendsto.congr' (h1.mono fun _ h ↦ h.symm) ?_
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (j₀ : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        have hpow := (ContinuousAt.rpow_const (f := fun t : ℝ ↦ t) (x := (1 : ℝ))
          (p := (n : ℝ) / p.toReal) continuousAt_id (Or.inl one_ne_zero)).tendsto.comp hratio
        simpa using (hpow.mul_const M₀)
      exact le_of_tendsto h_tendsto (Filter.eventually_atTop.mpr ⟨j₀ + 1, fun j hj ↦ h_lower j hj⟩)
    have h_dom : Tendsto (fun j₀ : ℕ ↦ ∫ y in hypercubeSet n (j₀ : ℝ), (g y).re) atTop
        (𝓝 (∫ y : EuclideanSpace ℝ (Fin n), (g y).re)) := by
      refine Tendsto.congr
        (fun j₀ : ℕ ↦ integral_indicator (measurableSet_hypercubeSet n (j₀ : ℝ))) ?_
      have hgre : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (g y).re) volume :=
        Complex.reCLM.integrable_comp hg
      refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖(g y).re‖)
        (fun j₀ ↦ hgre.aestronglyMeasurable.indicator (measurableSet_hypercubeSet n _))
        hgre.norm (fun j₀ ↦ .of_forall fun y ↦ by
          by_cases hy : y ∈ hypercubeSet n (j₀ : ℝ)
          · rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy, norm_zero]; exact norm_nonneg _)
        (.of_forall fun y ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with j₀ hj₀
      have hy : y ∈ hypercubeSet n (j₀ : ℝ) := fun i ↦
        abs_le.mp ((PiLp.norm_apply_le y i).trans (hN.trans (Nat.cast_le.mpr hj₀)))
      exact (indicator_of_mem hy (fun y ↦ (g y).re)).symm
    rw [integral_norm_eq_integral_re_of_ae_nonneg hpos]
    exact le_of_tendsto h_dom (Eventually.of_forall h_step)

/-- Equivalent real-integral formulation of `norm_convOpLp_eq_of_ae_nonneg`. -/
theorem norm_convOpLp_eq_integral_re_of_ae_nonneg (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g volume)
    (hpos : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, 0 ≤ (g x).re ∧ (g x).im = 0) :
    ‖convOpLp n p g hg‖ = ∫ x : EuclideanSpace ℝ (Fin n), (g x).re :=
  (norm_convOpLp_eq_of_ae_nonneg n p hg hpos).trans (integral_norm_eq_integral_re_of_ae_nonneg hpos)

end NonnegConvolutionNorm

/-! ### 7. Unbounded Negative Fractional Powers $H_0^{-\alpha}$ -/

section FreeLaplacianNegPow

/-- Fourier symbol `ξ ↦ (‖ξ‖ ^ 2) ^ (-α)` of the negative fractional power `H₀^{-α}` of the free
Laplacian `H₀ = -Δ` on `ℝⁿ`. -/
def laplacianNegPowSymbol (n : ℕ) (α : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (-α)

/-- Definitional unfolding of `laplacianNegPowSymbol`. -/
theorem laplacianNegPowSymbol_def (n : ℕ) (α : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianNegPowSymbol n α ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (-α) :=
  rfl

/-- Evaluation formula for `laplacianNegPowSymbol`. -/
@[simp, grind =]
theorem laplacianNegPowSymbol_apply (n : ℕ) (α : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianNegPowSymbol n α ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (-α) :=
  rfl

/-- At `α = -1`, `laplacianNegPowSymbol` reduces to the Laplacian symbol `‖ξ‖²`. -/
theorem laplacianNegPowSymbol_neg_one (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianNegPowSymbol n (-1) ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  simp [laplacianNegPowSymbol_apply]

/-- For every real exponent `α : ℝ` and all frequencies `ξ`, `laplacianNegPowSymbol n (α : ℂ) ξ`
equals `((‖ξ‖ ^ (-2 * α) : ℝ) : ℂ)`. -/
theorem laplacianNegPowSymbol_ofReal (n : ℕ) (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianNegPowSymbol n (α : ℂ) ξ = ((‖ξ‖ ^ (-2 * α) : ℝ) : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    by_cases hα : α = 0
    · subst hα; simp [laplacianNegPowSymbol_apply]
    · have h1 : -(α : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα)
      have h2 : -(2 * α) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hα)
      simp [laplacianNegPowSymbol_apply, Complex.zero_cpow h1, Real.zero_rpow h2]
  · rw [laplacianNegPowSymbol_apply, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (sq_nonneg ‖ξ‖)]
    congr 1
    rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
    congr 1; ring

/-- Almost-everywhere agreement of `laplacianNegPowSymbol n (α : ℂ)` with `ξ ↦ ‖ξ‖ ^ (-2 * α)` for
real `α`. -/
theorem laplacianNegPowSymbol_ofReal_ae (n : ℕ) (α : ℝ) :
    laplacianNegPowSymbol n (α : ℂ) =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ (-2 * α) : ℝ) : ℂ) :=
  .of_forall (laplacianNegPowSymbol_ofReal n α)

/-- Modulus of `laplacianNegPowSymbol` away from the origin. -/
theorem norm_laplacianNegPowSymbol (n : ℕ) (α : ℂ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ‖laplacianNegPowSymbol n α ξ‖ = ‖ξ‖ ^ (-2 * α.re) := by
  have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  rw [laplacianNegPowSymbol_apply, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re,
    ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
  congr 1; ring

/-- Measurability of `laplacianNegPowSymbol n α`. -/
theorem measurable_laplacianNegPowSymbol (n : ℕ) (α : ℂ) :
    Measurable (laplacianNegPowSymbol n α) := by
  have hbase : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  have hcpow : Measurable (fun z : ℂ ↦ z ^ (-α)) := by
    simp_rw [Complex.cpow_def]
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
    exact (measurable_id.clog.mul_const (-α)).cexp
  exact hcpow.comp hbase

/-- The maximal Fourier-multiplier realization of the negative fractional power `H₀^{-α}` of the
free Laplacian on `L²(ℝⁿ)`. -/
def freeLaplacianNegPow (n : ℕ) (α : ℂ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearPMap.unitaryConj
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
    (MeasureTheory.l2MultOp volume (laplacianNegPowSymbol n α))

/-- Definitional unfolding of `freeLaplacianNegPow`. -/
theorem freeLaplacianNegPow_def (n : ℕ) (α : ℂ) :
    freeLaplacianNegPow n α =
      LinearPMap.unitaryConj
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (MeasureTheory.l2MultOp volume (laplacianNegPowSymbol n α)) :=
  rfl

/-- Domain characterization of `freeLaplacianNegPow`: `f ∈ D(H₀^{-α})` if and only if
`ξ ↦ (‖ξ‖²)^{-α} (ℱ f)(ξ)` belongs to `L²(ℝⁿ)`. -/
theorem mem_freeLaplacianNegPow_domain_iff (n : ℕ) (α : ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    f ∈ (freeLaplacianNegPow n α).domain ↔
      MemLp (fun ξ ↦ laplacianNegPowSymbol n α ξ *
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f) ξ) 2 volume := by
  rw [freeLaplacianNegPow_def, LinearPMap.mem_unitaryConj_domain_iff,
    MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  rfl

/-- Real-exponent domain characterization of `freeLaplacianNegPow`: for `α : ℝ`, `f ∈ D(H₀^{-α})`
if and only if `ξ ↦ ‖ξ‖^{-2α} (ℱ f)(ξ)` belongs to `L²(ℝⁿ)`. -/
theorem mem_freeLaplacianNegPow_ofReal_domain_iff (n : ℕ) (α : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    f ∈ (freeLaplacianNegPow n (α : ℂ)).domain ↔
      MemLp (fun ξ ↦ ((‖ξ‖ ^ (-2 * α) : ℝ) : ℂ) *
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f) ξ) 2 volume := by
  rw [mem_freeLaplacianNegPow_domain_iff]
  refine memLp_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [laplacianNegPowSymbol_ofReal]

/-- Almost-everywhere Fourier-side action of `freeLaplacianNegPow`. -/
theorem bochnerPlancherelEquiv_freeLaplacianNegPow_apply_ae (n : ℕ) (α : ℂ)
    (f : (freeLaplacianNegPow n α).domain) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      (freeLaplacianNegPow n α f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ laplacianNegPowSymbol n α ξ *
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
          (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) ξ := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  have hf_dom : F (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ∈
      (MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (laplacianNegPowSymbol n α)).domain := by
    simpa [freeLaplacianNegPow_def, LinearPMap.mem_unitaryConj_domain_iff] using f.2
  have happly : F (freeLaplacianNegPow n α f) =
      MeasureTheory.l2MultOp volume (laplacianNegPowSymbol n α) ⟨F f, hf_dom⟩ := by
    change F (LinearPMap.unitaryConj F.symm
      (MeasureTheory.l2MultOp volume (laplacianNegPowSymbol n α)) ⟨f, f.2⟩) = _
    rw [LinearPMap.unitaryConj_apply, F.apply_symm_apply]
    rfl
  rw [happly]
  exact MeasureTheory.l2MultOp_apply_ae volume (laplacianNegPowSymbol n α) ⟨F f, hf_dom⟩

/-- Closedness of `freeLaplacianNegPow n α` on `L²(ℝⁿ)`. -/
theorem isClosed_freeLaplacianNegPow (n : ℕ) (α : ℂ) :
    (freeLaplacianNegPow n α).IsClosed := by
  rw [freeLaplacianNegPow_def, LinearPMap.isClosed_unitaryConj_iff]
  exact MeasureTheory.l2MultOp_isClosed (measurable_laplacianNegPowSymbol n α).aemeasurable

/-- Density of the domain of `freeLaplacianNegPow n α` in `L²(ℝⁿ)`. -/
theorem dense_freeLaplacianNegPow_domain (n : ℕ) (α : ℂ) :
    Dense ((freeLaplacianNegPow n α).domain :
      Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) := by
  rw [freeLaplacianNegPow_def, LinearPMap.dense_unitaryConj_domain_iff]
  exact MeasureTheory.l2MultOp_denseDomain (measurable_laplacianNegPowSymbol n α).aemeasurable

/-- Self-adjointness of `freeLaplacianNegPow n (α : ℂ)` for every real exponent `α : ℝ`. -/
theorem isSelfAdjoint_freeLaplacianNegPow_ofReal (n : ℕ) (α : ℝ) :
    IsSelfAdjoint (freeLaplacianNegPow n (α : ℂ)) := by
  rw [freeLaplacianNegPow_def]
  refine LinearPMap.isSelfAdjoint_unitaryConj ?_
  refine MeasureTheory.isSelfAdjoint_l2MultOp_of_ae_im_eq_zero
    (measurable_laplacianNegPowSymbol n (α : ℂ)).aemeasurable ?_
  filter_upwards [laplacianNegPowSymbol_ofReal_ae n α] with ξ hξ
  rw [hξ, Complex.ofReal_im]

end FreeLaplacianNegPow

end Papers.arxiv_2311_05095

end
