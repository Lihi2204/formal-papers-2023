module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yifeng Xiong, Fan Liu, and Marco Lops, "Generalized Deterministic-Random Tradeoff in Integrated
Sensing and Communications: The Sensing-Optimal Operating Point", arXiv:2308.14336 (v1),
https://arxiv.org/abs/2308.14336. Original paper copyright (c) 2023 Yifeng Xiong, Fan Liu, and
Marco Lops, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# General Deterministic-Random Tradeoff and Pareto Front (`arXiv:2308.14336v1`)

This module formalizes Sections 1 and 2 and KKT duality (Appendix A) of Yifeng Xiong, Fan Liu,
and Marco Lops, *Generalized Deterministic-Random Tradeoff in Integrated Sensing and Communications:
The Sensing-Optimal Operating Point* (`arXiv:2308.14336v1`):

1. **Generic ISAC Tradeoff, Sensing Distortion Reduction, and Measure-Level Jensen DRT**
   (Section 1, Eq. (1), lines 56--71): domain-parameterized feasibility
   `IsISACFeasible S e c E C μ`, `IsSensingCostFeasible S e c C μ`, and
   `IsSensingOptimalDist S e c C μ`; conditional Markov-kernel distortion reduction
   `expectedDistortion_eq_expectedSensingMetric` via `Measure.integral_compProd` (`μ ⊗ₘ κ`) and
   estimator specialization; and measure-level Jensen DRT (`convex_metric_jensen_drt_measure`) on
   canonical `Matrix.sampleCovariance` with deterministic PSD waveform realization
   (`exists_waveform_sampleCovariance_eq_of_posSemidef`) for $0 < T$ and $M \le T$.
2. **Deterministic, Multi-Objective Pareto, Scalarized, and Equality Problems**
   (Section 2 and Figure 1, Eqs. (3)--(6),
   lines 76--118): `IsDetSensingOpt`, canonical `Multiobjective.IsEfficient` /
   `Multiobjective.IsWeaklyEfficient` equivalence (`isEfficient_iff_isDetSensingOpt_and_minCost`),
   convex-hull achievable region characterization (`expectedCostMetric_mem_closure_convexHull`,
   `exists_finiteMixture_realizing_convexHull`), `scalarizedDomain` ($\widetilde{\mathcal{G}}$),
   `paretoFrontFn` ($\tilde{g}$), antitonicity (`antitoneOn_paretoFrontFn`), and cumulative
   minimum (`paretoFrontFn_eq_sInf_le`).
3. **Lagrangian KKT Duality** (Appendix A, Eqs. (36a)--(40),
   lines 416--470): KKT sufficiency (`isSensingOptimalDist_of_kkt`) and a.e. scalarized optimality.

## Main declarations

* `Papers.«arxiv-2308.14336».conditionalSensingMetric`
* `Papers.«arxiv-2308.14336».expectedSensingMetric`
* `Papers.«arxiv-2308.14336».expectedResourceCost`
* `Papers.«arxiv-2308.14336».IsISACFeasible`
* `Papers.«arxiv-2308.14336».IsSensingCostFeasible`
* `Papers.«arxiv-2308.14336».IsSensingOptimalDist`
* `Papers.«arxiv-2308.14336».expectedDistortion_eq_expectedSensingMetric`
* `Papers.«arxiv-2308.14336».expectedDistortion_le_iff_expectedSensingMetric_le`
* `Papers.«arxiv-2308.14336».meanSampleCovariance`
* `Papers.«arxiv-2308.14336».convex_metric_jensen_drt_measure`
* `Papers.«arxiv-2308.14336».exists_waveform_sampleCovariance_eq_of_posSemidef`
* `Papers.«arxiv-2308.14336».exists_dirac_dominating_convex_metric_drt`
* `Papers.«arxiv-2308.14336».IsDetSensingOpt`
* `Papers.«arxiv-2308.14336».isDetSensingOpt_self_of_isEfficient`
* `Papers.«arxiv-2308.14336».isWeaklyEfficient_of_isDetSensingOpt`
* `Papers.«arxiv-2308.14336».isEfficient_iff_isDetSensingOpt_and_minCost`
* `Papers.«arxiv-2308.14336».expectedCostMetric_mem_closure_convexHull`
* `Papers.«arxiv-2308.14336».exists_finiteMixture_realizing_convexHull`
* `Papers.«arxiv-2308.14336».scalarizedObj`
* `Papers.«arxiv-2308.14336».IsScalarizedOpt`
* `Papers.«arxiv-2308.14336».optSliceSet`
* `Papers.«arxiv-2308.14336».scalarizedDomain`
* `Papers.«arxiv-2308.14336».paretoFrontFn`
* `Papers.«arxiv-2308.14336».isEfficient_of_isScalarizedOpt_pos`
* `Papers.«arxiv-2308.14336».antitoneOn_paretoFrontFn`
* `Papers.«arxiv-2308.14336».paretoFrontFn_eq_sInf_le`
* `Papers.«arxiv-2308.14336».KKTConditions`
* `Papers.«arxiv-2308.14336».isSensingOptimalDist_of_kkt`

## Source correspondence

* Generic ISAC problem Eq. (1) and expected sensing cost
  Eq. (2): `IsISACFeasible`, `IsSensingCostFeasible`,
  `IsSensingOptimalDist`
* Distortion constraint equivalence (Section 1, lines 64--67):
  `conditionalSensingMetric`, `expectedDistortion_eq_expectedSensingMetric`,
  `expectedDistortion_le_iff_expectedSensingMetric_le`,
  `expectedEstimatorDistortion_le_iff_expectedSensingMetric_le`
* Sample covariance and Jensen DRT (Section 1, lines 69--71):
  `Matrix.sampleCovariance`, `meanSampleCovariance`, `convex_metric_jensen_drt_measure`,
  `exists_waveform_sampleCovariance_eq_of_posSemidef`,
  `exists_dirac_dominating_convex_metric_drt`
* Deterministic, Pareto, scalarized, and equality problems & Figure 1
  (Eqs. (3)--(6), lines 76--118):
  `IsDetSensingOpt`, `Multiobjective.IsEfficient`, `isEfficient_iff_isDetSensingOpt_and_minCost`,
  `expectedCostMetric_mem_closure_convexHull`, `exists_finiteMixture_realizing_convexHull`,
  `scalarizedObj`, `IsScalarizedOpt`, `optSliceSet`, `scalarizedDomain`, `paretoFrontFn`
* KKT conditions (Eqs. (36a)--(40)):
  `KKTConditions`, `isSensingOptimalDist_of_kkt`

## Formalization notes

Supporting tangents, Lemma 1, and Proposition 1 are continued in `SupportingTangents.lean`
and `SensingOptimalDist.lean`; see `Papers/arxiv-2308.14336/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_14336

open MeasureTheory Matrix Complex ProbabilityTheory
open scoped ENNReal NNReal ComplexOrder Matrix

/-! ### 1. Section 1: Generic ISAC Tradeoff, Distortion Reduction, and Jensen DRT -/

section GenericISAC

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The conditional sensing metric $e(x) = \int d(x, y)\, \mathrm{d}\kappa(x)(y)$ induced by
integrating a joint sensing distortion function $d \colon X \times Y \to \mathbb{R}$ over a
conditional observation kernel $\kappa \colon X \leadsto Y$. -/
noncomputable def conditionalSensingMetric (d : X → Y → ℝ) (κ : Kernel X Y) (x : X) : ℝ :=
  ∫ y, d x y ∂(κ x)

theorem conditionalSensingMetric_def (d : X → Y → ℝ) (κ : Kernel X Y) (x : X) :
    conditionalSensingMetric d κ x = ∫ y, d x y ∂(κ x) := by
  rfl

/-- The expected sensing performance metric
$\mathbb{E}\{e(\mathbf{X})\} = \int e(x)\, \mathrm{d}\mu(x)$ of a waveform distribution $\mu$ on a
measurable signal space $X$. -/
noncomputable def expectedSensingMetric (e : X → ℝ) (μ : Measure X) : ℝ :=
  ∫ x, e x ∂μ

theorem expectedSensingMetric_def (e : X → ℝ) (μ : Measure X) :
    expectedSensingMetric e μ = ∫ x, e x ∂μ := by
  rfl

@[simp]
theorem expectedSensingMetric_dirac [MeasurableSingletonClass X] (e : X → ℝ) (x : X) :
    expectedSensingMetric e (Measure.dirac x) = e x := by
  rw [expectedSensingMetric_def, integral_dirac]

/-- The expected resource cost $\mathbb{E}\{c(\mathbf{X})\} = \int c(x)\, \mathrm{d}\mu(x)$
of a waveform distribution $\mu$ on a measurable signal space $X$. -/
noncomputable def expectedResourceCost (c : X → ℝ) (μ : Measure X) : ℝ :=
  ∫ x, c x ∂μ

theorem expectedResourceCost_def (c : X → ℝ) (μ : Measure X) :
    expectedResourceCost c μ = ∫ x, c x ∂μ := by
  rfl

@[simp]
theorem expectedResourceCost_dirac [MeasurableSingletonClass X] (c : X → ℝ) (x : X) :
    expectedResourceCost c (Measure.dirac x) = c x := by
  rw [expectedResourceCost_def, integral_dirac]

/-- Feasibility of a signal distribution $\mu$ supported almost everywhere on domain
$S \subseteq X$ for the generic ISAC tradeoff optimization problem (Eq. (1)). -/
def IsISACFeasible (S : Set X) (e c : X → ℝ) (E C : ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ Integrable e μ ∧ Integrable c μ ∧
    expectedSensingMetric e μ ≤ E ∧ expectedResourceCost c μ ≤ C

theorem isISACFeasible_def (S : Set X) (e c : X → ℝ) (E C : ℝ) (μ : Measure X) :
    IsISACFeasible S e c E C μ =
      (IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ Integrable e μ ∧ Integrable c μ ∧
        expectedSensingMetric e μ ≤ E ∧ expectedResourceCost c μ ≤ C) := by
  rfl

@[simp, grind =]
theorem isISACFeasible_iff (S : Set X) (e c : X → ℝ) (E C : ℝ) (μ : Measure X) :
    IsISACFeasible S e c E C μ ↔
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ Integrable e μ ∧ Integrable c μ ∧
        expectedSensingMetric e μ ≤ E ∧ expectedResourceCost c μ ≤ C := by
  rfl

/-- Feasibility of a signal distribution $\mu$ supported $\mu$-a.e. on $S \subseteq X$ for the
expected sensing cost minimization problem (Eq. (2)) at budget $C$. -/
def IsSensingCostFeasible (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ Integrable e μ ∧ Integrable c μ ∧
    expectedResourceCost c μ ≤ C

theorem isSensingCostFeasible_def (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) :
    IsSensingCostFeasible S e c C μ =
      (IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ Integrable e μ ∧ Integrable c μ ∧
        expectedResourceCost c μ ≤ C) := by
  rfl

@[simp, grind =]
theorem isSensingCostFeasible_iff (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) :
    IsSensingCostFeasible S e c C μ ↔
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ Integrable e μ ∧ Integrable c μ ∧
        expectedResourceCost c μ ≤ C := by
  rfl

/-- A deterministic (Dirac) waveform distribution $\delta_x$ is feasible for the expected sensing
cost problem on $S$ whenever $x \in S$ and $c(x) \le C$. -/
theorem isSensingCostFeasible_dirac [MeasurableSingletonClass X] (S : Set X) (e c : X → ℝ)
    {C : ℝ} {x : X} (hx : x ∈ S) (hc : c x ≤ C) :
    IsSensingCostFeasible S e c C (Measure.dirac x) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_, integrable_dirac eNorm_lt_top,
    integrable_dirac eNorm_lt_top, ?_⟩
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr hx
  · simpa only [expectedResourceCost_dirac] using hc

/-- A signal distribution $\mu$ is sensing-optimal on $S$ under resource budget $C$ if it is
feasible on $S$ and minimizes $\mathbb{E}\{e(\mathbf{X})\}$ among all $S$-feasible probability
measures $\mu'$. -/
def IsSensingOptimalDist (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) : Prop :=
  IsSensingCostFeasible S e c C μ ∧
    ∀ μ' : Measure X, IsSensingCostFeasible S e c C μ' →
      expectedSensingMetric e μ ≤ expectedSensingMetric e μ'

theorem isSensingOptimalDist_def (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) :
    IsSensingOptimalDist S e c C μ =
      (IsSensingCostFeasible S e c C μ ∧
        ∀ μ' : Measure X, IsSensingCostFeasible S e c C μ' →
          expectedSensingMetric e μ ≤ expectedSensingMetric e μ') := by
  rfl

@[simp, grind =]
theorem isSensingOptimalDist_iff (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) :
    IsSensingOptimalDist S e c C μ ↔
      IsSensingCostFeasible S e c C μ ∧
        ∀ μ' : Measure X, IsSensingCostFeasible S e c C μ' →
          expectedSensingMetric e μ ≤ expectedSensingMetric e μ' := by
  rfl

/-- **Sensing distortion reduction under conditional kernels (Section 1, lines 64--67)**:
for any waveform distribution $\mu$ and sensing channel kernel $\kappa \colon X \leadsto Y$,
the joint expected distortion under $\mu \otimes_m \kappa$ equals the expected conditional
sensing metric $\mathbb{E}\{e(\mathbf{X})\}$ where $e(x) = \int d(x, y)\,\mathrm{d}\kappa(x)(y)$. -/
theorem expectedDistortion_eq_expectedSensingMetric (d : X → Y → ℝ) (μ : Measure X)
    (κ : Kernel X Y) [SFinite μ] [IsSFiniteKernel κ]
    (hd : Integrable (fun p : X × Y ↦ d p.1 p.2) (μ ⊗ₘ κ)) :
    (∫ p, d p.1 p.2 ∂(μ ⊗ₘ κ)) = expectedSensingMetric (conditionalSensingMetric d κ) μ := by
  simpa only [expectedSensingMetric_def, conditionalSensingMetric_def] using
    Measure.integral_compProd hd

/-- Any expected sensing distortion constraint $\mathbb{E}\{d(\mathbf{X}, \mathbf{Y})\} \le D$
under $\mu \otimes_m \kappa$ is equivalent to $\mathbb{E}\{e(\mathbf{X})\} \le D$ for
$e(x) = \int d(x, y)\,\mathrm{d}\kappa(x)(y)$. -/
theorem expectedDistortion_le_iff_expectedSensingMetric_le (d : X → Y → ℝ) (μ : Measure X)
    (κ : Kernel X Y) [SFinite μ] [IsSFiniteKernel κ]
    (hd : Integrable (fun p : X × Y ↦ d p.1 p.2) (μ ⊗ₘ κ)) (D : ℝ) :
    (∫ p, d p.1 p.2 ∂(μ ⊗ₘ κ)) ≤ D ↔
      expectedSensingMetric (conditionalSensingMetric d κ) μ ≤ D := by
  rw [expectedDistortion_eq_expectedSensingMetric d μ κ hd]

/-- Estimator distortion reduction (lines 64--67): for sensing parameter $\boldsymbol{\eta} \in
\Theta$, received signal $\mathbf{Y}_{\mathrm{s}} \in Y$, conditional law
$\kappa \colon X \leadsto \Theta \times Y$, and estimator
$\hat{\boldsymbol{\eta}}(x, y_{\mathrm{s}})$, the distortion constraint
$\mathbb{E}\{d(\boldsymbol{\eta}, \hat{\boldsymbol{\eta}}(\mathbf{X}, \mathbf{Y}_{\mathrm{s}}))\}
\le D$ is equivalent to $\mathbb{E}\{e(\mathbf{X})\} \le D$ for
$e(x) = \int d(\eta, \hat{\eta}(x, y_{\mathrm{s}}))\,\mathrm{d}\kappa(x)(\eta, y_{\mathrm{s}})$. -/
theorem expectedEstimatorDistortion_le_iff_expectedSensingMetric_le {Θ Z : Type*}
    [MeasurableSpace Θ] (d : Θ → Z → ℝ) (etaHat : X → Y → Z) (μ : Measure X)
    (κ : Kernel X (Θ × Y)) [SFinite μ] [IsSFiniteKernel κ]
    (hd : Integrable (fun p : X × (Θ × Y) ↦ d p.2.1 (etaHat p.1 p.2.2)) (μ ⊗ₘ κ)) (D : ℝ) :
    (∫ p, d p.2.1 (etaHat p.1 p.2.2) ∂(μ ⊗ₘ κ)) ≤ D ↔
      expectedSensingMetric
        (conditionalSensingMetric (fun x (q : Θ × Y) ↦ d q.1 (etaHat x q.2)) κ) μ ≤ D :=
  expectedDistortion_le_iff_expectedSensingMetric_le
    (fun x (q : Θ × Y) ↦ d q.1 (etaHat x q.2)) μ κ hd D

/-- Product-measure specialization of sensing distortion reduction when the noise law $\nu$ is
independent of $\mathbf{X}$ ($\kappa = \mathrm{Kernel.const}\, X\, \nu$). -/
theorem expectedDistortion_prod_eq_expectedSensingMetric (d : X → Y → ℝ) (μ : Measure X)
    (ν : Measure Y) [SFinite μ] [IsFiniteMeasure ν]
    (hd : Integrable (fun p : X × Y ↦ d p.1 p.2) (μ.prod ν)) :
    (∫ p, d p.1 p.2 ∂(μ.prod ν)) =
      expectedSensingMetric (conditionalSensingMetric d (Kernel.const X ν)) μ := by
  have hcomp : μ ⊗ₘ Kernel.const X ν = μ.prod ν := Measure.compProd_const
  rw [← hcomp] at hd ⊢
  exact expectedDistortion_eq_expectedSensingMetric d μ (Kernel.const X ν) hd

end GenericISAC

section SampleCovarianceAndJensenDRT

/-- The mean sample covariance matrix
$\bar{\mathbf{R}} = \mathbb{E}\{\mathbf{R}_{\mathbf{X}}\}$ of a waveform distribution $\mu$
on $\mathbb{C}^{M \times T}$, computed entrywise via canonical `Matrix.sampleCovariance`. -/
noncomputable def meanSampleCovariance {M T : ℕ} (μ : Measure (Matrix (Fin M) (Fin T) ℂ)) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ∫ X, Matrix.sampleCovariance X i j ∂μ

theorem meanSampleCovariance_def {M T : ℕ} (μ : Measure (Matrix (Fin M) (Fin T) ℂ)) :
    meanSampleCovariance μ = Matrix.of fun i j ↦ ∫ X, Matrix.sampleCovariance X i j ∂μ := by
  rfl

@[simp, grind =]
theorem meanSampleCovariance_apply {M T : ℕ} (μ : Measure (Matrix (Fin M) (Fin T) ℂ))
    (i j : Fin M) :
    meanSampleCovariance μ i j = ∫ X, Matrix.sampleCovariance X i j ∂μ := by
  rfl

/-- The set of positive semidefinite matrices $\{R \in \mathbb{C}^{M \times M} \mid R \succeq 0\}$
is convex over $\mathbb{R}$. -/
theorem convex_posSemidef (M : ℕ) :
    Convex ℝ {R : Matrix (Fin M) (Fin M) ℂ | R.PosSemidef} := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb _
  exact (hR₁.smul ha).add (hR₂.smul hb)

/-- The set of positive semidefinite matrices $\{R \in \mathbb{C}^{M \times M} \mid R \succeq 0\}$
is closed in the matrix topology. -/
theorem isClosed_posSemidef (M : ℕ) :
    IsClosed {R : Matrix (Fin M) (Fin M) ℂ | R.PosSemidef} := by
  have heq : {R : Matrix (Fin M) (Fin M) ℂ | R.PosSemidef} =
      {R : Matrix (Fin M) (Fin M) ℂ | Rᴴ = R} ∩
        ⋂ x : Fin M → ℂ, {R : Matrix (Fin M) (Fin M) ℂ | 0 ≤ (star x ⬝ᵥ (R *ᵥ x)).re} := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hR
      refine ⟨hR.isHermitian, fun x ↦ (Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg x)).1⟩
    · rintro ⟨hH, hre⟩
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ ?_⟩
      have him : (star x ⬝ᵥ (R *ᵥ x)).im = 0 := by
        have hconj : star (star x ⬝ᵥ (R *ᵥ x)) = star x ⬝ᵥ (R *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : star (R i j) = R j i := congr_fun (congr_fun hH j) i
          simp only [Pi.star_apply] at *
          rw [hij, star_star]
          ring
        exact Complex.conj_eq_iff_im.mp hconj
      exact Complex.nonneg_iff.mpr ⟨hre x, him.symm⟩
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun x ↦ ?_)
  · have hcont : Continuous (fun R : Matrix (Fin M) (Fin M) ℂ ↦ Rᴴ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq hcont continuous_id
  · have hcont : Continuous (fun R : Matrix (Fin M) (Fin M) ℂ ↦ (star x ⬝ᵥ (R *ᵥ x)).re) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    exact isClosed_le continuous_const hcont

/-- **Finite-mixture Jensen DRT on canonical `Matrix.sampleCovariance`**: for any convex sensing
metric $\phi$ on $S \subseteq \mathbb{C}^{M \times M}$ and finite probability mixture
$(w_i, \mathbf{X}_i)_{i \in s}$ whose sample covariances lie in $S$, the deterministic mean
covariance matrix $\bar{\mathbf{R}} = \sum_{i \in s} w_i \mathbf{R}_{\mathbf{X}_i}$ lies in $S$,
is positive semidefinite, preserves expected trace, and satisfies
$\phi(\bar{\mathbf{R}}) \le \sum_{i \in s} w_i \phi(\mathbf{R}_{\mathbf{X}_i})$. -/
theorem convex_metric_jensen_drt {ι : Type*} {M T : ℕ} {S : Set (Matrix (Fin M) (Fin M) ℂ)}
    {ϕ : Matrix (Fin M) (Fin M) ℂ → ℝ} (hconv : ConvexOn ℝ S ϕ)
    {s : Finset ι} {w : ι → ℝ} {X : ι → Matrix (Fin M) (Fin T) ℂ}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hX : ∀ i ∈ s, Matrix.sampleCovariance (X i) ∈ S) :
    let R_bar := ∑ i ∈ s, w i • Matrix.sampleCovariance (X i)
    R_bar ∈ S ∧ R_bar.PosSemidef ∧
      trace R_bar = ∑ i ∈ s, (w i : ℂ) * trace (Matrix.sampleCovariance (X i)) ∧
      ϕ R_bar ≤ ∑ i ∈ s, w i * ϕ (Matrix.sampleCovariance (X i)) := by
  intro R_bar
  refine ⟨hconv.1.sum_mem hw₀ hw₁ hX, ?_, ?_, ?_⟩
  · exact (convex_posSemidef M).sum_mem hw₀ hw₁ fun i _ ↦ Matrix.posSemidef_sampleCovariance (X i)
  · rw [trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [trace_smul, Complex.real_smul]
  · simpa only [smul_eq_mul] using hconv.map_sum_le hw₀ hw₁ hX

private lemma convex_metric_jensen_drt_measure_aux {M T : ℕ} {S : Set (Matrix (Fin M) (Fin M) ℂ)}
    {ϕ : Matrix (Fin M) (Fin M) ℂ → ℝ} (hconv : ConvexOn ℝ S ϕ) (hcont : ContinuousOn ϕ S)
    (hS : IsClosed S) {μ : Measure (Matrix (Fin M) (Fin T) ℂ)} [IsProbabilityMeasure μ]
    (hmem : ∀ᵐ X ∂μ, Matrix.sampleCovariance X ∈ S)
    (hR_int : ∀ i j : Fin M, Integrable (fun X ↦ Matrix.sampleCovariance X i j) μ)
    (hϕ_int : Integrable (fun X ↦ ϕ (Matrix.sampleCovariance X)) μ) :
    meanSampleCovariance μ ∈ S ∧
      (meanSampleCovariance μ).PosSemidef ∧
      (trace (meanSampleCovariance μ)).re =
        ∫ X, (trace (Matrix.sampleCovariance X)).re ∂μ ∧
      ϕ (meanSampleCovariance μ) ≤ ∫ X, ϕ (Matrix.sampleCovariance X) ∂μ := by
  let L : (Fin M → Fin M → ℂ) →ₗ[ℝ] Matrix (Fin M) (Fin M) ℂ :=
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL_cont : Continuous L :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  let S' : Set (Fin M → Fin M → ℂ) := L ⁻¹' S
  let S_psd' : Set (Fin M → Fin M → ℂ) := L ⁻¹' {R : Matrix (Fin M) (Fin M) ℂ | R.PosSemidef}
  let ϕ' : (Fin M → Fin M → ℂ) → ℝ := ϕ ∘ L
  have hconv_S' : Convex ℝ S' := hconv.1.linear_preimage L
  have hS' : IsClosed S' := hS.preimage hL_cont
  have hconv_ϕ' : ConvexOn ℝ S' ϕ' := hconv.comp_linearMap L
  have hcont_ϕ' : ContinuousOn ϕ' S' :=
    hcont.comp hL_cont.continuousOn (Set.mapsTo_preimage L S)
  have hconv_psd' : Convex ℝ S_psd' := (convex_posSemidef M).linear_preimage L
  have hpsd' : IsClosed S_psd' := (isClosed_posSemidef M).preimage hL_cont
  let f : Matrix (Fin M) (Fin T) ℂ → (Fin M → Fin M → ℂ) :=
    fun X i j ↦ Matrix.sampleCovariance X i j
  have hf_int : Integrable f μ :=
    integrable_pi_iff.mpr fun i ↦ integrable_pi_iff.mpr fun j ↦ hR_int i j
  have hLf_eq : ∀ X, L (f X) = Matrix.sampleCovariance X := fun X ↦ rfl
  have hint_eq : L (∫ X, f X ∂μ) = meanSampleCovariance μ := by
    ext i j
    have hi : (∫ X, f X ∂μ) i = ∫ X, f X i ∂μ :=
      eval_integral (fun i' ↦ integrable_pi_iff.mpr fun j' ↦ hR_int i' j') i
    have hij : (∫ X, f X i ∂μ) j = ∫ X, f X i j ∂μ :=
      eval_integral (fun j' ↦ hR_int i j') j
    change (∫ X, f X ∂μ) i j = meanSampleCovariance μ i j
    rw [hi, hij, meanSampleCovariance_apply]
  have hmem' : ∀ᵐ X ∂μ, f X ∈ S' := by
    filter_upwards [hmem] with X hX
    simpa only [S', Set.mem_preimage, hLf_eq] using hX
  have hmem_psd' : ∀ᵐ X ∂μ, f X ∈ S_psd' :=
    Filter.Eventually.of_forall fun X ↦ by
      simpa only [S_psd', Set.mem_preimage, hLf_eq, Set.mem_ofPred_eq] using
        Matrix.posSemidef_sampleCovariance X
  have hmemS : meanSampleCovariance μ ∈ S := by
    rw [← hint_eq]
    exact hconv_S'.integral_mem hS' hmem' hf_int
  have hpsd : (meanSampleCovariance μ).PosSemidef := by
    rw [← hint_eq]
    exact hconv_psd'.integral_mem hpsd' hmem_psd' hf_int
  have htr : (trace (meanSampleCovariance μ)).re =
      ∫ X, (trace (Matrix.sampleCovariance X)).re ∂μ := by
    simp only [trace, diag_apply, meanSampleCovariance_apply, Complex.re_sum]
    have hre_int : ∀ i : Fin M, Integrable (fun X ↦ (Matrix.sampleCovariance X i i).re) μ :=
      fun i ↦ Complex.reCLM.integrable_comp (hR_int i i)
    have hswap : ∀ i : Fin M, (∫ X, Matrix.sampleCovariance X i i ∂μ).re =
        ∫ X, (Matrix.sampleCovariance X i i).re ∂μ := fun i ↦
      (Complex.reCLM.integral_comp_comm (hR_int i i)).symm
    simp_rw [hswap]
    exact (integral_finsetSum Finset.univ fun i _ ↦ hre_int i).symm
  have hjensen : ϕ (meanSampleCovariance μ) ≤ ∫ X, ϕ (Matrix.sampleCovariance X) ∂μ := by
    rw [← hint_eq]
    exact hconv_ϕ'.map_integral_le hcont_ϕ' hS' hmem' hf_int hϕ_int
  exact ⟨hmemS, hpsd, htr, hjensen⟩

/-- **Measure-level Jensen DRT on canonical `Matrix.sampleCovariance` (Section 1, lines 69--71)**:
for any probability measure $\mu$ over transmit waveforms $\mathbf{X} \in \mathbb{C}^{M \times T}$
with sample covariances $\mu$-a.e. in a closed convex set $S \subseteq \mathbb{C}^{M \times M}$
and any continuous convex sensing metric $\phi$ on $S$, the mean sample covariance
$\bar{\mathbf{R}} = \mathbb{E}\{\mathbf{R}_{\mathbf{X}}\}$ satisfies $\bar{\mathbf{R}} \in S$,
$\bar{\mathbf{R}} \succeq 0$, trace conservation
$\mathrm{Re}\,\mathrm{Tr}(\bar{\mathbf{R}}) =
\mathbb{E}\{\mathrm{Re}\,\mathrm{Tr}(\mathbf{R}_{\mathbf{X}})\}$, and
$\phi(\bar{\mathbf{R}}) \le \mathbb{E}\{\phi(\mathbf{R}_{\mathbf{X}})\}$. -/
theorem convex_metric_jensen_drt_measure {M T : ℕ} {S : Set (Matrix (Fin M) (Fin M) ℂ)}
    {ϕ : Matrix (Fin M) (Fin M) ℂ → ℝ} (hconv : ConvexOn ℝ S ϕ) (hcont : ContinuousOn ϕ S)
    (hS : IsClosed S) {μ : Measure (Matrix (Fin M) (Fin T) ℂ)} [IsProbabilityMeasure μ]
    (hmem : ∀ᵐ X ∂μ, Matrix.sampleCovariance X ∈ S)
    (hR_int : ∀ i j : Fin M, Integrable (fun X ↦ Matrix.sampleCovariance X i j) μ)
    (hϕ_int : Integrable (fun X ↦ ϕ (Matrix.sampleCovariance X)) μ) :
    meanSampleCovariance μ ∈ S ∧
      (meanSampleCovariance μ).PosSemidef ∧
      (trace (meanSampleCovariance μ)).re =
        ∫ X, (trace (Matrix.sampleCovariance X)).re ∂μ ∧
      ϕ (meanSampleCovariance μ) ≤ ∫ X, ϕ (Matrix.sampleCovariance X) ∂μ :=
  convex_metric_jensen_drt_measure_aux hconv hcont hS hmem hR_int hϕ_int

/-- **Deterministic PSD waveform realization (Section 1, line 69)**: for $T > 0$ and $M \le T$,
every positive semidefinite covariance matrix $\mathbf{R} \succeq 0$ in $\mathbb{C}^{M \times M}$
is the sample covariance matrix `Matrix.sampleCovariance X` of a deterministic waveform matrix
$\mathbf{X} \in \mathbb{C}^{M \times T}$. -/
theorem exists_waveform_sampleCovariance_eq_of_posSemidef {M T : ℕ} (hT : 0 < T) (hMT : M ≤ T)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) :
    ∃ X : Matrix (Fin M) (Fin T) ℂ, Matrix.sampleCovariance X = R := by
  have hH : R.IsHermitian := hR.isHermitian
  set U : Matrix (Fin M) (Fin M) ℂ := (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  let σ : Fin M → ℂ := fun k ↦ ((Real.sqrt (T : ℝ) * Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)
  let X : Matrix (Fin M) (Fin T) ℂ :=
    fun i t ↦ if h : (t : ℕ) < M then U i ⟨t, h⟩ * σ ⟨t, h⟩ else 0
  refine ⟨X, ?_⟩
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hspec : R = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using
      hH.spectral_theorem
  have hXX : X * Xᴴ = (T : ℂ) • R := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum_cast : (∑ t : Fin T, X i t * star (X j t)) =
        ∑ k : Fin M, (U i k * σ k) * star (U j k * σ k) := by
      refine (Finset.sum_bij_ne_zero (fun k _ _ ↦ Fin.castLE hMT k)
        (fun k _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ _ k₂ _ _ h ↦ by simpa [Fin.ext_iff] using h)
        (fun t _ ht ↦ ?_)
        (fun k _ _ ↦ ?_)).symm
      · by_cases hlt : (t : ℕ) < M
        · refine ⟨⟨t, hlt⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
          intro h0
          apply ht
          dsimp only [X]
          split_ifs
          exact h0
        · exfalso
          apply ht
          dsimp only [X]
          split_ifs
          simp
      · have hlt : ((Fin.castLE hMT k : Fin T) : ℕ) < M := k.2
        dsimp only [X]
        split_ifs
        rfl
    rw [hsum_cast, hspec]
    conv_rhs => rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : Real.sqrt (T : ℝ) * Real.sqrt (hH.eigenvalues k) *
        (Real.sqrt (T : ℝ) * Real.sqrt (hH.eigenvalues k)) = (T : ℝ) * hH.eigenvalues k := by
      have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg T)
      have hsqE : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) =
          hH.eigenvalues k :=
        Real.mul_self_sqrt (hR.eigenvalues_nonneg k)
      calc
        Real.sqrt (T : ℝ) * Real.sqrt (hH.eigenvalues k) *
            (Real.sqrt (T : ℝ) * Real.sqrt (hH.eigenvalues k))
          = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) *
              (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) := by ring
        _ = (T : ℝ) * hH.eigenvalues k := by rw [hsqT, hsqE]
    have hσ_mul : σ k * star (σ k) = (T : ℂ) * (hH.eigenvalues k : ℂ) := by
      dsimp only [σ]
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hsq, Complex.ofReal_mul,
        Complex.ofReal_natCast]
    calc
      U i k * σ k * star (U j k * σ k) = U i k * star (U j k) * (σ k * star (σ k)) := by
        rw [star_mul]; ring
      _ = U i k * star (U j k) * ((T : ℂ) * (hH.eigenvalues k : ℂ)) := by rw [hσ_mul]
      _ = (T : ℂ) * (U i k * (hH.eigenvalues k : ℂ) * star (U j k)) := by ring
  rw [Matrix.sampleCovariance_def, hXX]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Fintype.card_fin]
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_ne
  push_cast
  field_simp [hTc]

/-- **Deterministic-strategy dominance under convex sensing metrics (Section 1, lines 69--71)**:
for $T > 0$, $M \le T$, any closed convex set $S \subseteq \mathbb{C}^{M \times M}$, and any
continuous convex metric $\phi$ on $S$, every waveform distribution $\mu$ with sample covariances
a.e. in $S$ is dominated by a deterministic Dirac distribution $\delta_{\mathbf{X}_{\mathrm{det}}}$
satisfying $\mathbf{R}_{\mathbf{X}_{\mathrm{det}}} = \mathbb{E}\{\mathbf{R}_{\mathbf{X}}\} \in S$,
equal expected trace, and $\phi(\mathbf{R}_{\mathbf{X}_{\mathrm{det}}}) \le
\mathbb{E}\{\phi(\mathbf{R}_{\mathbf{X}})\}$. -/
theorem exists_dirac_dominating_convex_metric_drt {M T : ℕ} (hT : 0 < T) (hMT : M ≤ T)
    {S : Set (Matrix (Fin M) (Fin M) ℂ)} {ϕ : Matrix (Fin M) (Fin M) ℂ → ℝ}
    (hconv : ConvexOn ℝ S ϕ) (hcont : ContinuousOn ϕ S) (hS : IsClosed S)
    {μ : Measure (Matrix (Fin M) (Fin T) ℂ)} [IsProbabilityMeasure μ]
    (hmem : ∀ᵐ X ∂μ, Matrix.sampleCovariance X ∈ S)
    (hR_int : ∀ i j : Fin M, Integrable (fun X ↦ Matrix.sampleCovariance X i j) μ)
    (hϕ_int : Integrable (fun X ↦ ϕ (Matrix.sampleCovariance X)) μ) :
    ∃ X_det : Matrix (Fin M) (Fin T) ℂ,
      Matrix.sampleCovariance X_det = meanSampleCovariance μ ∧
        Matrix.sampleCovariance X_det ∈ S ∧
        (trace (Matrix.sampleCovariance X_det)).re =
          ∫ X, (trace (Matrix.sampleCovariance X)).re ∂μ ∧
        ϕ (Matrix.sampleCovariance X_det) ≤ ∫ X, ϕ (Matrix.sampleCovariance X) ∂μ := by
  obtain ⟨hmemS, hpsd, htr, hjensen⟩ :=
    convex_metric_jensen_drt_measure hconv hcont hS hmem hR_int hϕ_int
  obtain ⟨X_det, hX_det⟩ := exists_waveform_sampleCovariance_eq_of_posSemidef hT hMT hpsd
  exact ⟨X_det, hX_det, hX_det ▸ hmemS, hX_det ▸ htr, hX_det ▸ hjensen⟩

end SampleCovarianceAndJensenDRT

/-! ### 2. Section 2: Deterministic vs. Multi-Objective Pareto & Scalarized Front -/

section ParetoFront

variable {X : Type*}

/-- Deterministic constrained sensing optimality on domain $S \subseteq X$
(Eq. (3)): $x \in S$ solves $\min_{x' \in S} e(x')$ subject to
$c(x') \le C$. -/
def IsDetSensingOpt (S : Set X) (e c : X → ℝ) (C : ℝ) (x : X) : Prop :=
  x ∈ S ∧ c x ≤ C ∧ ∀ x' ∈ S, c x' ≤ C → e x ≤ e x'

theorem isDetSensingOpt_def (S : Set X) (e c : X → ℝ) (C : ℝ) (x : X) :
    IsDetSensingOpt S e c C x = (x ∈ S ∧ c x ≤ C ∧ ∀ x' ∈ S, c x' ≤ C → e x ≤ e x') := by
  rfl

@[simp, grind =]
theorem isDetSensingOpt_iff (S : Set X) (e c : X → ℝ) (C : ℝ) (x : X) :
    IsDetSensingOpt S e c C x ↔ x ∈ S ∧ c x ≤ C ∧ ∀ x' ∈ S, c x' ≤ C → e x ≤ e x' := by
  rfl

/-- Every Pareto-efficient strategy on $S$ for $\min_{x \in S} (e(x), c(x))$
(Eq. (4), modeled via canonical
`Multiobjective.IsEfficient S (fun y ↦ ![e y, c y]) x`) solves the deterministic budget-constrained
problem Eq. (3) at budget $C = c(x)$. -/
theorem isDetSensingOpt_self_of_isEfficient {S : Set X} {e c : X → ℝ} {x : X}
    (heff : Multiobjective.IsEfficient S (fun y ↦ ![e y, c y]) x) :
    IsDetSensingOpt S e c (c x) x := by
  refine ⟨heff.mem, le_rfl, fun x' hx' hcx' ↦ ?_⟩
  by_contra hlt
  have hlt' : e x' < e x := not_le.mp hlt
  have hdom : (fun y ↦ ![e y, c y]) x' < (fun y ↦ ![e y, c y]) x := by
    refine Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, hlt'⟩
    fin_cases i
    · exact hlt'.le
    · exact hcx'
  exact heff.not_lt hx' hdom

/-- Every solution of the deterministic budget-constrained problem
Eq. (3) at budget $C = c(x)$ is weakly Pareto efficient for
$\min_{x' \in S} (e(x'), c(x'))$. -/
theorem isWeaklyEfficient_of_isDetSensingOpt {S : Set X} {e c : X → ℝ} {x : X}
    (hdet : IsDetSensingOpt S e c (c x) x) :
    Multiobjective.IsWeaklyEfficient S (fun y ↦ ![e y, c y]) x := by
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hdet.1, fun x' hx' hdom ↦ ?_⟩
  have h0 : e x' < e x := hdom 0
  have h1 : c x' < c x := hdom 1
  exact not_lt_of_ge (hdet.2.2 x' hx' h1.le) h0

/-- **Equivalence between Eq. (3) and Eq. (4) (Section 2, line 101)**: a pure strategy $x \in S$ is
strictly Pareto-efficient (`Multiobjective.IsEfficient S (fun y ↦ ![e y, c y]) x`) if and only if
it minimizes $e$ on $\{x' \in S \mid c(x') \le c(x)\}$ and has minimal resource cost among all
strategies achieving $\le e(x)$. -/
theorem isEfficient_iff_isDetSensingOpt_and_minCost (S : Set X) (e c : X → ℝ) (x : X) :
    Multiobjective.IsEfficient S (fun y ↦ ![e y, c y]) x ↔
      IsDetSensingOpt S e c (c x) x ∧ ∀ x' ∈ S, e x' ≤ e x → c x ≤ c x' := by
  constructor
  · intro heff
    refine ⟨isDetSensingOpt_self_of_isEfficient heff, fun x' hx' hex' ↦ ?_⟩
    by_contra hlt
    have hlt' : c x' < c x := not_le.mp hlt
    have hdom : (fun y ↦ ![e y, c y]) x' < (fun y ↦ ![e y, c y]) x := by
      refine Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, hlt'⟩
      fin_cases i
      · exact hex'
      · exact hlt'.le
    exact heff.not_lt hx' hdom
  · rintro ⟨hdet, hminc⟩
    refine Multiobjective.isEfficient_iff.mpr ⟨hdet.1, fun x' hx' hdom ↦ ?_⟩
    obtain ⟨hle, i, hlt⟩ := Pi.lt_def.mp hdom
    have he_le : e x' ≤ e x := hle 0
    have hc_le : c x' ≤ c x := hle 1
    fin_cases i
    · exact not_lt_of_ge (hdet.2.2 x' hx' hc_le) hlt
    · exact not_lt_of_ge (hminc x' hx' he_le) hlt

/-- **Convex hull achievable region of mixed strategies (Figure 1, lines 116--118)**: for any
probability measure $\mu$ supported $\mu$-a.e. in $S$ with integrable $(c, e)$, the expected
cost-performance pair $(\mathbb{E}\{c(\mathbf{X})\}, \mathbb{E}\{e(\mathbf{X})\})$ lies in
$\overline{\mathrm{conv}}(\{(c(x), e(x)) \mid x \in S\})$. -/
theorem expectedCostMetric_mem_closure_convexHull [MeasurableSpace X] {S : Set X}
    {e c : X → ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    (hS : ∀ᵐ x ∂μ, x ∈ S) (he : Integrable e μ) (hc : Integrable c μ) :
    (expectedResourceCost c μ, expectedSensingMetric e μ) ∈
      closure (convexHull ℝ ((fun x ↦ (c x, e x)) '' S)) := by
  have hint_pair : Integrable (fun x ↦ (c x, e x)) μ := hc.prodMk he
  have hmem_pair : ∀ᵐ x ∂μ, (c x, e x) ∈ closure (convexHull ℝ ((fun x ↦ (c x, e x)) '' S)) := by
    filter_upwards [hS] with x hx
    exact subset_closure (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
  have hmem := (convex_convexHull ℝ ((fun x ↦ (c x, e x)) '' S)).closure.integral_mem
    isClosed_closure hmem_pair hint_pair
  have hfst : (∫ x, (c x, e x) ∂μ).1 = expectedResourceCost c μ := by
    rw [expectedResourceCost_def]
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint_pair).symm
  have hsnd : (∫ x, (c x, e x) ∂μ).2 = expectedSensingMetric e μ := by
    rw [expectedSensingMetric_def]
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_pair).symm
  rwa [← hfst, ← hsnd]

/-- Every point $(C, E)$ in the convex hull of pure cost-metric pairs
$\mathrm{conv}(\{(c(x), e(x)) \mid x \in S\})$ is realized by a finite convex combination of
pure strategies on $S$. -/
theorem exists_finiteMixture_realizing_convexHull [MeasurableSpace X]
    [MeasurableSingletonClass X] {S : Set X} {e c : X → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ ((fun x ↦ (c x, e x)) '' S)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (x : ι → X),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, x i ∈ S) ∧
        expectedResourceCost c (∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) = p.1 ∧
        expectedSensingMetric e (∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) = p.2 := by
  rw [mem_convexHull_iff_exists_fintype] at hp
  rcases hp with ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩
  choose x hxS hzx using hz
  refine ⟨ι, inferInstance, w, x, hw₀, hw₁, hxS, ?_, ?_⟩
  · have hsum_c : ∑ i, w i * c (x i) = p.1 := by
      have h1 := congrArg Prod.fst hsum
      simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at h1
      simpa only [show ∀ i, c (x i) = (z i).1 from fun i ↦ congrArg Prod.fst (hzx i)] using h1
    rw [expectedResourceCost_def, integral_finsetSum_measure
      (fun i _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw₀ _)]
    exact hsum_c
  · have hsum_e : ∑ i, w i * e (x i) = p.2 := by
      have h2 := congrArg Prod.snd hsum
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h2
      simpa only [show ∀ i, e (x i) = (z i).2 from fun i ↦ congrArg Prod.snd (hzx i)] using h2
    rw [expectedSensingMetric_def, integral_finsetSum_measure
      (fun i _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw₀ _)]
    exact hsum_e

/-- The Lagrangian scalarized sensing-cost objective $e(x) + \lambda c(x)$ (Eq. (5)). -/
def scalarizedObj (e c : X → ℝ) (lam : ℝ) (x : X) : ℝ :=
  e x + lam * c x

theorem scalarizedObj_def (e c : X → ℝ) (lam : ℝ) (x : X) :
    scalarizedObj e c lam x = e x + lam * c x := by
  rfl

/-- Optimality of a pure strategy $x \in S$ for the scalarized problem
$\min_{x' \in S} [e(x') + \lambda c(x')]$ (Eq. (5)). -/
def IsScalarizedOpt (S : Set X) (e c : X → ℝ) (lam : ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ x' ∈ S, scalarizedObj e c lam x ≤ scalarizedObj e c lam x'

theorem isScalarizedOpt_def (S : Set X) (e c : X → ℝ) (lam : ℝ) (x : X) :
    IsScalarizedOpt S e c lam x =
      (x ∈ S ∧ ∀ x' ∈ S, scalarizedObj e c lam x ≤ scalarizedObj e c lam x') := by
  rfl

@[simp, grind =]
theorem isScalarizedOpt_iff (S : Set X) (e c : X → ℝ) (lam : ℝ) (x : X) :
    IsScalarizedOpt S e c lam x ↔
      x ∈ S ∧ ∀ x' ∈ S, scalarizedObj e c lam x ≤ scalarizedObj e c lam x' := by
  rfl

/-- The optimal slice set $\mathcal{S}_{\mathrm{opt}}(\xi)$ of pure strategies in $S$ achieving
the minimum of $e(x)$ subject to the equality constraint $c(x) = \xi$ (Eq. (8)). -/
def optSliceSet (S : Set X) (e c : X → ℝ) (ξ : ℝ) : Set X :=
  {x ∈ S | c x = ξ ∧ ∀ x' ∈ S, c x' = ξ → e x ≤ e x'}

theorem optSliceSet_def (S : Set X) (e c : X → ℝ) (ξ : ℝ) :
    optSliceSet S e c ξ = {x ∈ S | c x = ξ ∧ ∀ x' ∈ S, c x' = ξ → e x ≤ e x'} := by
  rfl

@[simp, grind =]
theorem mem_optSliceSet_iff (S : Set X) (e c : X → ℝ) (ξ : ℝ) (x : X) :
    x ∈ optSliceSet S e c ξ ↔ x ∈ S ∧ c x = ξ ∧ ∀ x' ∈ S, c x' = ξ → e x ≤ e x' := by
  rfl

/-- The scalarized Pareto domain $\widetilde{\mathcal{G}}$ (Eq. (13)) consisting of all
resource costs $\xi = c(x)$ achieved by solutions of $\min_{x' \in S} [e(x') + \lambda c(x')]$
for some multiplier $\lambda \ge 0$. -/
def scalarizedDomain (S : Set X) (e c : X → ℝ) : Set ℝ :=
  {ξ : ℝ | ∃ x ∈ S, c x = ξ ∧ ∃ lam : ℝ, 0 ≤ lam ∧ IsScalarizedOpt S e c lam x}

theorem scalarizedDomain_def (S : Set X) (e c : X → ℝ) :
    scalarizedDomain S e c =
      {ξ : ℝ | ∃ x ∈ S, c x = ξ ∧ ∃ lam : ℝ, 0 ≤ lam ∧ IsScalarizedOpt S e c lam x} := by
  rfl

@[simp, grind =]
theorem mem_scalarizedDomain_iff (S : Set X) (e c : X → ℝ) (ξ : ℝ) :
    ξ ∈ scalarizedDomain S e c ↔
      ∃ x ∈ S, c x = ξ ∧ ∃ lam : ℝ, 0 ≤ lam ∧ IsScalarizedOpt S e c lam x := by
  rfl

/-- The Pareto front function $\tilde{g}(\xi) = \inf \{e(x) \mid x \in S,\, c(x) = \xi\}$
(line 161). On $\widetilde{\mathcal{G}}$, $\tilde{g}(c(x)) = e(x)$ for every
$x \in \mathcal{S}_{\mathrm{opt}}(c(x))$. -/
noncomputable def paretoFrontFn (S : Set X) (e c : X → ℝ) (ξ : ℝ) : ℝ :=
  sInf (e '' {x ∈ S | c x = ξ})

theorem paretoFrontFn_def (S : Set X) (e c : X → ℝ) (ξ : ℝ) :
    paretoFrontFn S e c ξ = sInf (e '' {x ∈ S | c x = ξ}) := by
  rfl

/-- Every solution of the scalarized problem on $S$ with cost $c(x) = \xi$ belongs to the
equality-constrained optimal slice set $\mathcal{S}_{\mathrm{opt}}(\xi)$. -/
theorem mem_optSliceSet_of_isScalarizedOpt {S : Set X} {e c : X → ℝ} {lam ξ : ℝ} {x : X}
    (hopt : IsScalarizedOpt S e c lam x) (hcx : c x = ξ) :
    x ∈ optSliceSet S e c ξ := by
  refine ⟨hopt.1, hcx, fun x' hx'S hx' ↦ ?_⟩
  have hle := hopt.2 x' hx'S
  simp only [scalarizedObj, hcx, hx'] at hle
  linarith

/-- Any two pure strategies in the same optimal slice set $\mathcal{S}_{\mathrm{opt}}(\xi)$ achieve
identical sensing performance $e(x_1) = e(x_2)$. -/
theorem eq_of_mem_optSliceSet {S : Set X} {e c : X → ℝ} {ξ : ℝ} {x₁ x₂ : X}
    (h₁ : x₁ ∈ optSliceSet S e c ξ) (h₂ : x₂ ∈ optSliceSet S e c ξ) :
    e x₁ = e x₂ :=
  le_antisymm (h₁.2.2 x₂ h₂.1 h₂.2.1) (h₂.2.2 x₁ h₁.1 h₁.2.1)

/-- For every pure strategy $x \in \mathcal{S}_{\mathrm{opt}}(\xi)$, the Pareto front function
$\tilde{g}(\xi)$ equals $e(x)$. -/
theorem paretoFrontFn_eq_of_mem_optSliceSet {S : Set X} {e c : X → ℝ} {ξ : ℝ} {x : X}
    (hx : x ∈ optSliceSet S e c ξ) :
    paretoFrontFn S e c ξ = e x := by
  have hleast : IsLeast (e '' {x' ∈ S | c x' = ξ}) (e x) := by
    refine ⟨⟨x, ⟨hx.1, hx.2.1⟩, rfl⟩, ?_⟩
    rintro _ ⟨x', ⟨hx'S, hx'c⟩, rfl⟩
    exact hx.2.2 x' hx'S hx'c
  exact hleast.csInf_eq

/-- For every solution $x$ of the scalarized problem on $S$, $\tilde{g}(c(x)) = e(x)$. -/
theorem paretoFrontFn_eq_of_isScalarizedOpt {S : Set X} {e c : X → ℝ} {lam : ℝ} {x : X}
    (hopt : IsScalarizedOpt S e c lam x) :
    paretoFrontFn S e c (c x) = e x :=
  paretoFrontFn_eq_of_mem_optSliceSet (mem_optSliceSet_of_isScalarizedOpt hopt rfl)

/-- Every solution $x \in S$ of the scalarized problem with $\lambda \ge 0$ is optimal for the
deterministic budget-constrained problem at budget $C = c(x)$. -/
theorem isDetSensingOpt_of_isScalarizedOpt {S : Set X} {e c : X → ℝ} {lam : ℝ} {x : X}
    (hlam : 0 ≤ lam) (hopt : IsScalarizedOpt S e c lam x) :
    IsDetSensingOpt S e c (c x) x := by
  refine ⟨hopt.1, le_rfl, fun x' hx'S hc' ↦ ?_⟩
  have hle := hopt.2 x' hx'S
  simp only [scalarizedObj] at hle
  have hmul : lam * c x' ≤ lam * c x := mul_le_mul_of_nonneg_left hc' hlam
  linarith

/-- Every solution $x \in S$ of the scalarized problem with strictly positive multiplier
$\lambda > 0$ is Pareto-efficient (`Multiobjective.IsEfficient S (fun y ↦ ![e y, c y]) x`),
bridging to `PaperLib.Optimization.Multiobjective.Basic`. -/
theorem isEfficient_of_isScalarizedOpt_pos {S : Set X} {e c : X → ℝ} {lam : ℝ} {x : X}
    (hlam : 0 < lam) (hopt : IsScalarizedOpt S e c lam x) :
    Multiobjective.IsEfficient S (fun y ↦ ![e y, c y]) x := by
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![1, lam]) hopt.1
    (fun i ↦ by fin_cases i <;> [exact zero_lt_one; exact hlam]) ?_
  intro x' hx'S
  rw [Set.mem_ofPred_eq]
  simp_rw [Multiobjective.weightedObj_fin_two]
  simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← scalarizedObj_def, ← scalarizedObj_def]
  exact hopt.2 x' hx'S

/-- The Pareto front function $\tilde{g}$ is monotonically decreasing (antitone) on
$\widetilde{\mathcal{G}}$ (line 479). -/
theorem antitoneOn_paretoFrontFn (S : Set X) (e c : X → ℝ) :
    AntitoneOn (paretoFrontFn S e c) (scalarizedDomain S e c) := by
  rintro ξ₁ ⟨x₁, _, hcx₁, _, _, hopt₁⟩ ξ₂ ⟨x₂, hx₂S, hcx₂, lam₂, hlam₂, hopt₂⟩ hle
  rw [← hcx₁, ← hcx₂, paretoFrontFn_eq_of_isScalarizedOpt hopt₁,
    paretoFrontFn_eq_of_isScalarizedOpt hopt₂]
  have hcx : c x₁ ≤ c x₂ := by linarith
  exact (isDetSensingOpt_of_isScalarizedOpt hlam₂ hopt₂).2.2 x₁ hopt₁.1 hcx

/-- At any cost $\xi_0 \in \widetilde{\mathcal{G}}$, $\tilde{g}(\xi_0)$ is the least element of
$\{\tilde{g}(\xi) \mid \xi \in \widetilde{\mathcal{G}},\, \xi \le \xi_0\}$. -/
theorem isLeast_paretoFrontFn_le {S : Set X} {e c : X → ℝ} {ξ₀ : ℝ}
    (hξ₀ : ξ₀ ∈ scalarizedDomain S e c) :
    IsLeast (paretoFrontFn S e c '' {ξ ∈ scalarizedDomain S e c | ξ ≤ ξ₀})
      (paretoFrontFn S e c ξ₀) := by
  refine ⟨⟨ξ₀, ⟨hξ₀, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨ξ, ⟨hξ, hle⟩, rfl⟩
  exact antitoneOn_paretoFrontFn S e c hξ hξ₀ hle

/-- Cumulative minimum identity Eq. (41) (line 473): for any
$\xi_0 \in \widetilde{\mathcal{G}}$, $\tilde{g}(\xi_0) =
\inf \{\tilde{g}(\xi) \mid \xi \in \widetilde{\mathcal{G}},\, \xi \le \xi_0\}$. -/
theorem paretoFrontFn_eq_sInf_le {S : Set X} {e c : X → ℝ} {ξ₀ : ℝ}
    (hξ₀ : ξ₀ ∈ scalarizedDomain S e c) :
    paretoFrontFn S e c ξ₀ =
      sInf (paretoFrontFn S e c '' {ξ ∈ scalarizedDomain S e c | ξ ≤ ξ₀}) :=
  (isLeast_paretoFrontFn_le hξ₀).csInf_eq.symm

end ParetoFront

/-! ### 3. Appendix A: KKT Duality -/

section KKTDuality

variable {X : Type*} [MeasurableSpace X]

/-- Karush-Kuhn-Tucker (KKT) optimality conditions (Eqs. (36a)--(36f), lines 435--444) for
the expected sensing cost linear functional program over a probability measure $\mu$ on $S \subseteq
X$, with normalization multiplier $\lambda_1 \in \mathbb{R}$, resource budget multiplier
$\lambda_2 \ge 0$, and nonnegativity multiplier function $\nu \colon X \to \mathbb{R}$. -/
def KKTConditions (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) (lam₁ lam₂ : ℝ)
    (ν : X → ℝ) : Prop :=
  IsSensingCostFeasible S e c C μ ∧ (∀ x ∈ S, e x - ν x + lam₁ + lam₂ * c x = 0) ∧
    (∀ x ∈ S, 0 ≤ ν x) ∧ 0 ≤ lam₂ ∧ (∀ᵐ x ∂μ, ν x = 0) ∧
    lam₂ * (expectedResourceCost c μ - C) = 0

theorem kktConditions_def (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) (lam₁ lam₂ : ℝ)
    (ν : X → ℝ) :
    KKTConditions S e c C μ lam₁ lam₂ ν =
      (IsSensingCostFeasible S e c C μ ∧ (∀ x ∈ S, e x - ν x + lam₁ + lam₂ * c x = 0) ∧
        (∀ x ∈ S, 0 ≤ ν x) ∧ 0 ≤ lam₂ ∧ (∀ᵐ x ∂μ, ν x = 0) ∧
        lam₂ * (expectedResourceCost c μ - C) = 0) := by
  rfl

@[simp, grind =]
theorem kktConditions_iff (S : Set X) (e c : X → ℝ) (C : ℝ) (μ : Measure X) (lam₁ lam₂ : ℝ)
    (ν : X → ℝ) :
    KKTConditions S e c C μ lam₁ lam₂ ν ↔
      IsSensingCostFeasible S e c C μ ∧ (∀ x ∈ S, e x - ν x + lam₁ + lam₂ * c x = 0) ∧
        (∀ x ∈ S, 0 ≤ ν x) ∧ 0 ≤ lam₂ ∧ (∀ᵐ x ∂μ, ν x = 0) ∧
        lam₂ * (expectedResourceCost c μ - C) = 0 := by
  rfl

/-- Under the KKT stationarity and dual feasibility conditions (Eq. (37a)),
$-e(x) \le \lambda_1 + \lambda_2 c(x)$ for every $x \in S$. -/
theorem neg_sensing_le_of_kkt {S : Set X} {e c : X → ℝ} {C : ℝ} {μ : Measure X}
    {lam₁ lam₂ : ℝ} {ν : X → ℝ} (hkkt : KKTConditions S e c C μ lam₁ lam₂ ν)
    {x : X} (hx : x ∈ S) :
    -e x ≤ lam₁ + lam₂ * c x := by
  have hstat := hkkt.2.1 x hx
  have hν := hkkt.2.2.1 x hx
  linarith

/-- Any $x \in S$ where complementary slackness holds ($\nu(x) = 0$) achieves
Eqs. (38) and (40): $-e(x) = \lambda_1 + \lambda_2 c(x)$,
$x$ minimizes $e + \lambda_2 c$ on $S$, $c(x) \in \widetilde{\mathcal{G}}$,
$x \in \mathcal{S}_{\mathrm{opt}}(c(x))$, and $e(x) = \tilde{g}(c(x))$. -/
theorem isScalarizedOpt_of_kkt {S : Set X} {e c : X → ℝ} {C : ℝ} {μ : Measure X}
    {lam₁ lam₂ : ℝ} {ν : X → ℝ} (hkkt : KKTConditions S e c C μ lam₁ lam₂ ν)
    {x : X} (hx : x ∈ S) (hνx : ν x = 0) :
    -e x = lam₁ + lam₂ * c x ∧
      scalarizedObj e c lam₂ x = -lam₁ ∧
      IsScalarizedOpt S e c lam₂ x ∧
      c x ∈ scalarizedDomain S e c ∧
      x ∈ optSliceSet S e c (c x) ∧
      e x = paretoFrontFn S e c (c x) := by
  have hstat := hkkt.2.1 x hx
  have hneg : -e x = lam₁ + lam₂ * c x := by linarith
  have hobj : scalarizedObj e c lam₂ x = -lam₁ := by
    simp only [scalarizedObj]
    linarith
  have hopt : IsScalarizedOpt S e c lam₂ x := by
    refine ⟨hx, fun x' hx'S ↦ ?_⟩
    have hle := neg_sensing_le_of_kkt hkkt hx'S
    simp only [scalarizedObj]
    linarith
  have hdom : c x ∈ scalarizedDomain S e c := ⟨x, hx, rfl, lam₂, hkkt.2.2.2.1, hopt⟩
  have hslice : x ∈ optSliceSet S e c (c x) := mem_optSliceSet_of_isScalarizedOpt hopt rfl
  have hpf : e x = paretoFrontFn S e c (c x) := (paretoFrontFn_eq_of_isScalarizedOpt hopt).symm
  exact ⟨hneg, hobj, hopt, hdom, hslice, hpf⟩

/-- Under the KKT conditions, $\mu$-almost every waveform $x$ belongs to $S$, solves the scalarized
problem on $S$, lies in $\mathcal{S}_{\mathrm{opt}}(c(x))$ with $c(x) \in \widetilde{\mathcal{G}}$,
and satisfies $e(x) = \tilde{g}(c(x))$ (Eq. (40)). -/
theorem ae_isScalarizedOpt_of_kkt {S : Set X} {e c : X → ℝ} {C : ℝ} {μ : Measure X}
    {lam₁ lam₂ : ℝ} {ν : X → ℝ} (hkkt : KKTConditions S e c C μ lam₁ lam₂ ν) :
    ∀ᵐ x ∂μ,
      x ∈ S ∧
      -e x = lam₁ + lam₂ * c x ∧
        IsScalarizedOpt S e c lam₂ x ∧
        c x ∈ scalarizedDomain S e c ∧
        x ∈ optSliceSet S e c (c x) ∧
        e x = paretoFrontFn S e c (c x) := by
  filter_upwards [hkkt.1.2.1, hkkt.2.2.2.2.1] with x hxS hνx
  obtain ⟨hneg, _, hopt, hdom, hslice, hpf⟩ := isScalarizedOpt_of_kkt hkkt hxS hνx
  exact ⟨hxS, hneg, hopt, hdom, hslice, hpf⟩

/-- Under the KKT conditions, the expected sensing metric of $\mu$ equals
$-(\lambda_1 + \lambda_2 C)$. -/
theorem expectedSensingMetric_eq_of_kkt {S : Set X} {e c : X → ℝ} {C : ℝ} {μ : Measure X}
    {lam₁ lam₂ : ℝ} {ν : X → ℝ} (hkkt : KKTConditions S e c C μ lam₁ lam₂ ν) :
    expectedSensingMetric e μ = -(lam₁ + lam₂ * C) := by
  have hprob : IsProbabilityMeasure μ := hkkt.1.1
  have hc : Integrable c μ := hkkt.1.2.2.2.1
  have hae : e =ᵐ[μ] fun x ↦ -lam₁ - lam₂ * c x := by
    filter_upwards [hkkt.1.2.1, hkkt.2.2.2.2.1] with x hxS hνx
    have hstat := hkkt.2.1 x hxS
    linarith
  rw [expectedSensingMetric, integral_congr_ae hae]
  have hint_const : Integrable (fun _ : X ↦ -lam₁) μ := integrable_const (-lam₁)
  have hint_mul : Integrable (fun x : X ↦ lam₂ * c x) μ := hc.const_mul lam₂
  change (∫ x, (-lam₁ - (fun x' ↦ lam₂ * c x') x) ∂μ) = -(lam₁ + lam₂ * C)
  rw [integral_sub hint_const hint_mul, integral_const, probReal_univ, one_smul,
    integral_const_mul]
  have hcomp := hkkt.2.2.2.2.2
  rw [expectedResourceCost] at hcomp
  linarith

/-- Any probability distribution $\mu$ satisfying the KKT conditions on $S$ is globally
sensing-optimal on $S$ under resource budget $C$. -/
theorem isSensingOptimalDist_of_kkt {S : Set X} {e c : X → ℝ} {C : ℝ} {μ : Measure X}
    {lam₁ lam₂ : ℝ} {ν : X → ℝ} (hkkt : KKTConditions S e c C μ lam₁ lam₂ ν) :
    IsSensingOptimalDist S e c C μ := by
  refine ⟨hkkt.1, fun μ' hμ' ↦ ?_⟩
  rw [expectedSensingMetric_eq_of_kkt hkkt]
  have hprob' : IsProbabilityMeasure μ' := hμ'.1
  have hS' : ∀ᵐ x ∂μ', x ∈ S := hμ'.2.1
  have he' : Integrable e μ' := hμ'.2.2.1
  have hc' : Integrable c μ' := hμ'.2.2.2.1
  have hcost' : expectedResourceCost c μ' ≤ C := hμ'.2.2.2.2
  have hae_pt : (fun x : X ↦ -lam₁ - lam₂ * c x) ≤ᵐ[μ'] e := by
    filter_upwards [hS'] with x hxS
    linarith [neg_sensing_le_of_kkt hkkt hxS]
  have hint_lhs : Integrable (fun x : X ↦ -lam₁ - lam₂ * c x) μ' :=
    (integrable_const (-lam₁)).sub (hc'.const_mul lam₂)
  have hint_le : (∫ x, (-lam₁ - lam₂ * c x) ∂μ') ≤ expectedSensingMetric e μ' :=
    integral_mono_ae hint_lhs he' hae_pt
  have hint_eval :
      (∫ x, (-lam₁ - lam₂ * c x) ∂μ') = -lam₁ - lam₂ * expectedResourceCost c μ' := by
    change (∫ x, (-lam₁ - (fun x' ↦ lam₂ * c x') x) ∂μ') =
      -lam₁ - lam₂ * expectedResourceCost c μ'
    rw [integral_sub (integrable_const (-lam₁)) (hc'.const_mul lam₂), integral_const,
      probReal_univ, one_smul, integral_const_mul, expectedResourceCost]
  have hmul : lam₂ * expectedResourceCost c μ' ≤ lam₂ * C :=
    mul_le_mul_of_nonneg_left hcost' hkkt.2.2.2.1
  linarith

end KKTDuality

end Papers.arxiv_2308_14336
