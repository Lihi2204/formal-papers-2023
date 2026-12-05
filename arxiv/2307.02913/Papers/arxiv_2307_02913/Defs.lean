module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Phillips, Charles Matthews,
   Benedict Leimkuhler, "Numerical Methods with Coordinate Transforms for Efficient Brownian
   Dynamics Simulations", arXiv:2307.02913, https://arxiv.org/abs/2307.02913. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Probability.Diffusion.LampertiTransform
public import PaperLib.Probability.StochasticDifferentialEquation.Milstein

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Brownian Dynamics Coordinate and Time-Rescaling Transforms

Defines, under standard Lean axioms, the fundamental one-dimensional and multivariate Brownian
dynamics drift, volatility, and generator operators, Stratonovich drift corrections, Lamperti and
time-rescaling effective potentials and diffusions, canonical Gibbs invariant densities, and
discrete-time numerical integrator steps on top of the shared `PaperLib` diffusion, Gibbs
measure, Euler–Maruyama, and Milstein infrastructure.

## Main declarations

* `Papers.arxiv_2307_02913.bdDrift1D`, `Papers.arxiv_2307_02913.bdVol1D`,
  `Papers.arxiv_2307_02913.bdStratonovichDrift1D`,
  `Papers.arxiv_2307_02913.bdGenerator1D`,
  `Papers.arxiv_2307_02913.bdGibbsMeasure1D`: one-dimensional Brownian dynamics drift
  $-D V' + kT\, D'$, volatility $\sqrt{2 kT\, D}$, Stratonovich drift, Itô generator, and
  canonical Gibbs measure.
* `Papers.arxiv_2307_02913.coordTransformPotential1D`,
  `Papers.arxiv_2307_02913.coordTransformDiffusion1D`,
  `Papers.arxiv_2307_02913.bdLampertiMap1D`,
  `Papers.arxiv_2307_02913.bdLampertiPotential1D`,
  `Papers.arxiv_2307_02913.timeRescaledPotential1D`,
  `Papers.arxiv_2307_02913.timeRescaledDiffusion1D`: one-dimensional coordinate and
  time-rescaling effective potentials and diffusions.
* `Papers.arxiv_2307_02913.rowMatrixDiv`, `Papers.arxiv_2307_02913.mvDiffusionTensor`,
  `Papers.arxiv_2307_02913.mvBdDrift`, `Papers.arxiv_2307_02913.mvBdVol`,
  `Papers.arxiv_2307_02913.mvBdGenerator`,
  `Papers.arxiv_2307_02913.mvGibbsMeasure`,
  `Papers.arxiv_2307_02913.mvDiagLeftMatrix`, `Papers.arxiv_2307_02913.mvLampertiMap`,
  `Papers.arxiv_2307_02913.mvLampertiPotential`,
  `Papers.arxiv_2307_02913.mvTimeRescaledPotential`,
  `Papers.arxiv_2307_02913.mvCombinedPotential`: multivariate Brownian dynamics operators and
  effective potentials.
* `Papers.arxiv_2307_02913.emStep1D`, `Papers.arxiv_2307_02913.mmStep1D`,
  `Papers.arxiv_2307_02913.lmStep1D`, `Papers.arxiv_2307_02913.hlmStep1D`,
  `Papers.arxiv_2307_02913.shStep1D`, `Papers.arxiv_2307_02913.lmvdMomentumHat1D`: discrete
  numerical integrator steps from Appendix B.

## Source correspondence

Corresponds to Sections 2–4 and Appendix B of Dominic Phillips, Charles Matthews, and Benedict
Leimkuhler, *Numerics with Coordinate Transforms for Efficient Brownian Dynamics Simulations*
(`arXiv:2307.02913`, 2023):
* Equation `1Dvariable2` (L90–93), Equation `multivariateBrownianDiffusion` (L97–100), and
  Gibbs ensemble `eqn:theErgodicTheorem` (L102–106).
* Section `lampertiTransformTheory` (L111–140), Section `timeRescalingTheory` (L144–170).
* Equations `eqn:lamperti1DPotentialAndD`, `eqn:Lamperti1DIntegral`,
  `eqn:effectivePotentialTimeRescaling`, `eqn:LampertiMultivariateEffectivePotential`,
  `eqn:NDEffectivePotentialTimeRescaling`, `eqn:Dforms`, and Section `sec:combiningTransforms`.
* Appendix `appdx:Integrators` (L925–968).

## Formalization Notes

None in definitions themselves; sign, coefficient, and domain discrepancies in the source theorem
statements are proved and documented in the downstream modules.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2307_02913

/-! ### 1. One-Dimensional Brownian Dynamics and Transform Operators -/

section OneDimBrownianDefs

/-- One-dimensional Brownian dynamics Itô drift
$a(x) = -D(x)\,V'(x) + kT\,D'(x)$. -/
noncomputable def bdDrift1D (D V : ℝ → ℝ) (kT x : ℝ) : ℝ :=
  -(D x * deriv V x) + kT * deriv D x

/-- Function-level definitional equation for `bdDrift1D`. -/
lemma bdDrift1D_def (D V : ℝ → ℝ) (kT : ℝ) :
    bdDrift1D D V kT = fun x ↦ -(D x * deriv V x) + kT * deriv D x := rfl

/-- Pointwise evaluation of `bdDrift1D`. -/
@[simp, grind =]
lemma bdDrift1D_apply (D V : ℝ → ℝ) (kT x : ℝ) :
    bdDrift1D D V kT x = -(D x * deriv V x) + kT * deriv D x := rfl

/-- Constant-diffusion reduction of `bdDrift1D`. -/
lemma bdDrift1D_const (d₀ : ℝ) (V : ℝ → ℝ) (kT x : ℝ) :
    bdDrift1D (fun _ ↦ d₀) V kT x = -(d₀ * deriv V x) := by
  simp [bdDrift1D_apply]

/-- One-dimensional Brownian dynamics volatility $\sigma(x) = \sqrt{2\,kT\,D(x)}$. -/
noncomputable def bdVol1D (D : ℝ → ℝ) (kT x : ℝ) : ℝ :=
  Real.sqrt (2 * kT * D x)

/-- Function-level definitional equation for `bdVol1D`. -/
lemma bdVol1D_def (D : ℝ → ℝ) (kT : ℝ) :
    bdVol1D D kT = fun x ↦ Real.sqrt (2 * kT * D x) := rfl

/-- Pointwise evaluation of `bdVol1D`. -/
@[simp, grind =]
lemma bdVol1D_apply (D : ℝ → ℝ) (kT x : ℝ) :
    bdVol1D D kT x = Real.sqrt (2 * kT * D x) := rfl

/-- Squared volatility identity $\sigma(x)^2 = 2\,kT\,D(x)$ when $kT\,D(x) \ge 0$. -/
lemma bdVol1D_sq {D : ℝ → ℝ} {kT x : ℝ} (hkT : 0 ≤ kT) (hD : 0 ≤ D x) :
    bdVol1D D kT x ^ 2 = 2 * kT * D x :=
  Real.sq_sqrt (by positivity)

/-- One-dimensional Brownian dynamics Stratonovich-corrected drift
$\tilde{a}(x) = -D(x)\,V'(x) + \frac{1}{2}\,kT\,D'(x)$. -/
noncomputable def bdStratonovichDrift1D (D V : ℝ → ℝ) (kT x : ℝ) : ℝ :=
  -(D x * deriv V x) + (1 / 2 : ℝ) * kT * deriv D x

/-- Function-level definitional equation for `bdStratonovichDrift1D`. -/
lemma bdStratonovichDrift1D_def (D V : ℝ → ℝ) (kT : ℝ) :
    bdStratonovichDrift1D D V kT = fun x ↦ -(D x * deriv V x) + (1 / 2 : ℝ) * kT * deriv D x := rfl

/-- Pointwise evaluation of `bdStratonovichDrift1D`. -/
@[simp, grind =]
lemma bdStratonovichDrift1D_apply (D V : ℝ → ℝ) (kT x : ℝ) :
    bdStratonovichDrift1D D V kT x = -(D x * deriv V x) + (1 / 2 : ℝ) * kT * deriv D x := rfl

/-- Constant-diffusion equality between Itô and Stratonovich Brownian drifts. -/
lemma bdStratonovichDrift1D_const (d₀ : ℝ) (V : ℝ → ℝ) (kT x : ℝ) :
    bdStratonovichDrift1D (fun _ ↦ d₀) V kT x = bdDrift1D (fun _ ↦ d₀) V kT x := by
  simp [bdStratonovichDrift1D_apply, bdDrift1D_apply]

/-- Bridge to `ProbabilityTheory.itoToStratonovichDrift` for $C^1$, positive $D$ and $kT > 0$. -/
lemma bdStratonovichDrift1D_eq_itoToStratonovichDrift {D : ℝ → ℝ} (V : ℝ → ℝ) {kT x : ℝ}
    (hkT : 0 < kT) (hD_diff : DifferentiableAt ℝ D x) (hD_pos : 0 < D x) :
    bdStratonovichDrift1D D V kT x =
      ProbabilityTheory.itoToStratonovichDrift (bdDrift1D D V kT) (bdVol1D D kT) x := by
  have hpos : 0 < 2 * kT * D x := by positivity
  have hinner : HasDerivAt (fun z ↦ 2 * kT * D z) (2 * kT * deriv D x) x :=
    hD_diff.hasDerivAt.const_mul (2 * kT)
  have hsqrt : HasDerivAt (bdVol1D D kT)
      ((1 / (2 * Real.sqrt (2 * kT * D x))) * (2 * kT * deriv D x)) x := by
    change HasDerivAt ((fun z ↦ Real.sqrt z) ∘ (fun z ↦ 2 * kT * D z)) _ x
    exact (Real.hasDerivAt_sqrt hpos.ne').comp x hinner
  rw [ProbabilityTheory.itoToStratonovichDrift_apply, bdDrift1D_apply, bdStratonovichDrift1D_apply,
    hsqrt.deriv, bdVol1D_apply]
  have hrt : Real.sqrt (2 * kT * D x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hrt]
  ring

/-- Bridge from `bdDrift1D` to `ProbabilityTheory.stratonovichToItoDrift`. -/
lemma bdDrift1D_eq_stratonovichToItoDrift {D : ℝ → ℝ} (V : ℝ → ℝ) {kT x : ℝ}
    (hkT : 0 < kT) (hD_diff : DifferentiableAt ℝ D x) (hD_pos : 0 < D x) :
    bdDrift1D D V kT x =
      ProbabilityTheory.stratonovichToItoDrift (bdStratonovichDrift1D D V kT) (bdVol1D D kT) x := by
  have h := bdStratonovichDrift1D_eq_itoToStratonovichDrift V hkT hD_diff hD_pos
  rw [ProbabilityTheory.itoToStratonovichDrift_apply] at h
  rw [ProbabilityTheory.stratonovichToItoDrift_apply]
  linarith

/-- One-dimensional Brownian dynamics Itô generator built on `ProbabilityTheory.itoGenerator`. -/
noncomputable def bdGenerator1D (D V : ℝ → ℝ) (kT : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  ProbabilityTheory.itoGenerator (bdDrift1D D V kT) (bdVol1D D kT)

/-- Function-level definitional equation for `bdGenerator1D`. -/
lemma bdGenerator1D_def (D V : ℝ → ℝ) (kT : ℝ) (f : ℝ → ℝ) :
    bdGenerator1D D V kT f =
      ProbabilityTheory.itoGenerator (bdDrift1D D V kT) (bdVol1D D kT) f := rfl

/-- Pointwise evaluation of `bdGenerator1D`. -/
@[simp, grind =]
lemma bdGenerator1D_apply (D V : ℝ → ℝ) (kT : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bdGenerator1D D V kT f x =
      bdDrift1D D V kT x * deriv f x + (1 / 2 : ℝ) * bdVol1D D kT x ^ 2 * deriv (deriv f) x := rfl

/-- One-dimensional canonical Gibbs measure $\rho(x) \propto \exp(-V(x)/kT)$ built on
`MeasureTheory.gibbsMeasure`. -/
noncomputable def bdGibbsMeasure1D (V : ℝ → ℝ) (kT : ℝ) : Measure ℝ :=
  MeasureTheory.gibbsMeasure volume (1 / kT) V

/-- Function-level definitional equation for `bdGibbsMeasure1D`. -/
lemma bdGibbsMeasure1D_def (V : ℝ → ℝ) (kT : ℝ) :
    bdGibbsMeasure1D V kT = MeasureTheory.gibbsMeasure volume (1 / kT) V := rfl

/-- Normalized one-dimensional Gibbs density $\rho(x) = Z^{-1} \exp(-V(x)/kT)$. -/
noncomputable def bdGibbsDensity1D (V : ℝ → ℝ) (kT x : ℝ) : ℝ :=
  Real.exp (-(V x / kT)) / MeasureTheory.gibbsPartition volume (1 / kT) V

/-- Function-level definitional equation for `bdGibbsDensity1D`. -/
lemma bdGibbsDensity1D_def (V : ℝ → ℝ) (kT : ℝ) :
    bdGibbsDensity1D V kT =
      fun x ↦ Real.exp (-(V x / kT)) / MeasureTheory.gibbsPartition volume (1 / kT) V := rfl

/-- Pointwise evaluation of `bdGibbsDensity1D`. -/
@[simp, grind =]
lemma bdGibbsDensity1D_apply (V : ℝ → ℝ) (kT x : ℝ) :
    bdGibbsDensity1D V kT x =
      Real.exp (-(V x / kT)) / MeasureTheory.gibbsPartition volume (1 / kT) V := rfl

/-- Transformed 1D potential $\hat{V}(y) = V(x(y)) + kT \ln \lvert y'(x(y))\rvert$ under
coordinate inverse $x$. -/
noncomputable def coordTransformPotential1D (V y x : ℝ → ℝ) (kT u : ℝ) : ℝ :=
  V (x u) + kT * Real.log |deriv y (x u)|

/-- Function-level definitional equation for `coordTransformPotential1D`. -/
lemma coordTransformPotential1D_def (V y x : ℝ → ℝ) (kT : ℝ) :
    coordTransformPotential1D V y x kT =
      fun u ↦ V (x u) + kT * Real.log |deriv y (x u)| := rfl

/-- Pointwise evaluation of `coordTransformPotential1D`. -/
@[simp, grind =]
lemma coordTransformPotential1D_apply (V y x : ℝ → ℝ) (kT u : ℝ) :
    coordTransformPotential1D V y x kT u = V (x u) + kT * Real.log |deriv y (x u)| := rfl

/-- Transformed 1D diffusion $\hat{D}(y) = D(x(y))\,(y'(x(y)))^2$ under coordinate inverse $x$. -/
noncomputable def coordTransformDiffusion1D (D y x : ℝ → ℝ) (u : ℝ) : ℝ :=
  D (x u) * (deriv y (x u)) ^ 2

/-- Function-level definitional equation for `coordTransformDiffusion1D`. -/
lemma coordTransformDiffusion1D_def (D y x : ℝ → ℝ) :
    coordTransformDiffusion1D D y x = fun u ↦ D (x u) * (deriv y (x u)) ^ 2 := rfl

/-- Pointwise evaluation of `coordTransformDiffusion1D`. -/
@[simp, grind =]
lemma coordTransformDiffusion1D_apply (D y x : ℝ → ℝ) (u : ℝ) :
    coordTransformDiffusion1D D y x u = D (x u) * (deriv y (x u)) ^ 2 := rfl

/-- One-dimensional Brownian-dynamics Lamperti transform $y(x) = \int_{x_0}^x D(z)^{-1/2}\,dz$,
defined directly via `ProbabilityTheory.lampertiTransform`. -/
noncomputable def bdLampertiMap1D (D : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ProbabilityTheory.lampertiTransform (fun z ↦ Real.sqrt (D z)) x₀ x

/-- Function-level definitional equation for `bdLampertiMap1D`. -/
lemma bdLampertiMap1D_def (D : ℝ → ℝ) (x₀ : ℝ) :
    bdLampertiMap1D D x₀ = ProbabilityTheory.lampertiTransform (fun z ↦ Real.sqrt (D z)) x₀ := rfl

/-- Pointwise evaluation of `bdLampertiMap1D`. -/
@[simp, grind =]
lemma bdLampertiMap1D_apply (D : ℝ → ℝ) (x₀ x : ℝ) :
    bdLampertiMap1D D x₀ x =
      ProbabilityTheory.lampertiTransform (fun z ↦ Real.sqrt (D z)) x₀ x := rfl

/-- Inverse of the one-dimensional Brownian-dynamics Lamperti transform anchored at $x_0$,
defined directly via `ProbabilityTheory.lampertiInv`. -/
noncomputable def bdLampertiInv1D (D : ℝ → ℝ) (x₀ u : ℝ) : ℝ :=
  ProbabilityTheory.lampertiInv (fun z ↦ Real.sqrt (D z)) x₀ u

/-- Function-level definitional equation for `bdLampertiInv1D`. -/
lemma bdLampertiInv1D_def (D : ℝ → ℝ) (x₀ : ℝ) :
    bdLampertiInv1D D x₀ = ProbabilityTheory.lampertiInv (fun z ↦ Real.sqrt (D z)) x₀ := rfl

/-- Pointwise evaluation of `bdLampertiInv1D`. -/
@[simp, grind =]
lemma bdLampertiInv1D_apply (D : ℝ → ℝ) (x₀ u : ℝ) :
    bdLampertiInv1D D x₀ u = ProbabilityTheory.lampertiInv (fun z ↦ Real.sqrt (D z)) x₀ u := rfl

/-- Effective potential $\hat{V}(y) = V(x(y)) - \frac{kT}{2} \ln D(x(y))$ for the 1D Lamperti
transform. -/
noncomputable def bdLampertiPotential1D (D V : ℝ → ℝ) (kT x₀ u : ℝ) : ℝ :=
  V (bdLampertiInv1D D x₀ u) - (kT / 2) * Real.log (D (bdLampertiInv1D D x₀ u))

/-- Function-level definitional equation for `bdLampertiPotential1D`. -/
lemma bdLampertiPotential1D_def (D V : ℝ → ℝ) (kT x₀ : ℝ) :
    bdLampertiPotential1D D V kT x₀ =
      fun u ↦ V (bdLampertiInv1D D x₀ u) - (kT / 2) * Real.log (D (bdLampertiInv1D D x₀ u)) := rfl

/-- Pointwise evaluation of `bdLampertiPotential1D`. -/
@[simp, grind =]
lemma bdLampertiPotential1D_apply (D V : ℝ → ℝ) (kT x₀ u : ℝ) :
    bdLampertiPotential1D D V kT x₀ u =
      V (bdLampertiInv1D D x₀ u) - (kT / 2) * Real.log (D (bdLampertiInv1D D x₀ u)) := rfl

/-- Time-rescaled effective 1D potential $\hat{V}(x) = V(x) + kT \ln g(x)$. -/
noncomputable def timeRescaledPotential1D (V g : ℝ → ℝ) (kT x : ℝ) : ℝ :=
  V x + kT * Real.log (g x)

/-- Function-level definitional equation for `timeRescaledPotential1D`. -/
lemma timeRescaledPotential1D_def (V g : ℝ → ℝ) (kT : ℝ) :
    timeRescaledPotential1D V g kT = fun x ↦ V x + kT * Real.log (g x) := rfl

/-- Pointwise evaluation of `timeRescaledPotential1D`. -/
@[simp, grind =]
lemma timeRescaledPotential1D_apply (V g : ℝ → ℝ) (kT x : ℝ) :
    timeRescaledPotential1D V g kT x = V x + kT * Real.log (g x) := rfl

/-- Time-rescaled 1D diffusion coefficient $\hat{D}(x) = g(x)\,D(x)$. -/
def timeRescaledDiffusion1D (D g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x * D x

/-- Function-level definitional equation for `timeRescaledDiffusion1D`. -/
lemma timeRescaledDiffusion1D_def (D g : ℝ → ℝ) :
    timeRescaledDiffusion1D D g = fun x ↦ g x * D x := rfl

/-- Pointwise evaluation of `timeRescaledDiffusion1D`. -/
@[simp, grind =]
lemma timeRescaledDiffusion1D_apply (D g : ℝ → ℝ) (x : ℝ) :
    timeRescaledDiffusion1D D g x = g x * D x := rfl

end OneDimBrownianDefs

/-! ### 2. Multivariate Brownian Dynamics and Transform Operators -/

section MultiDimBrownianDefs

section BasicMatrices
variable {ι : Type*}

/-- Diffusion covariance tensor field $x \mapsto D(x) D(x)^T$. -/
def mvDiffusionTensor [Fintype ι] (D : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  D x * (D x)ᵀ

/-- Function-level definitional equation for `mvDiffusionTensor`. -/
lemma mvDiffusionTensor_def [Fintype ι] (D : (ι → ℝ) → Matrix ι ι ℝ) :
    mvDiffusionTensor D = fun x ↦ D x * (D x)ᵀ := rfl

/-- Pointwise evaluation of `mvDiffusionTensor`. -/
@[simp, grind =]
lemma mvDiffusionTensor_apply [Fintype ι] (D : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    mvDiffusionTensor D x = D x * (D x)ᵀ := rfl

/-- Symmetry of `mvDiffusionTensor D x`. -/
lemma mvDiffusionTensor_isSymm [Fintype ι] (D : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    (mvDiffusionTensor D x).IsSymm := by
  ext i j
  simp [mvDiffusionTensor_apply, Matrix.mul_apply, mul_comm]

/-- Positive semidefiniteness of `mvDiffusionTensor D x`. -/
lemma mvDiffusionTensor_posSemidef [Fintype ι] (D : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    (mvDiffusionTensor D x).PosSemidef := by
  simpa only [mvDiffusionTensor_apply, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (D x)

/-- Multivariate Brownian dynamics volatility matrix $\sqrt{2\,kT}\,D(x)$. -/
noncomputable def mvBdVol (D : (ι → ℝ) → Matrix ι ι ℝ) (kT : ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Real.sqrt (2 * kT) • D x

/-- Pointwise evaluation of `mvBdVol`. -/
@[simp, grind =]
lemma mvBdVol_apply (D : (ι → ℝ) → Matrix ι ι ℝ) (kT : ℝ) (x : ι → ℝ) :
    mvBdVol D kT x = Real.sqrt (2 * kT) • D x := rfl

/-- Covariance matrix $(2\,kT)\,D(x) D(x)^T$ for multivariate Brownian dynamics. -/
noncomputable def mvBdCov [Fintype ι] (D : (ι → ℝ) → Matrix ι ι ℝ) (kT : ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  (2 * kT) • mvDiffusionTensor D x

/-- Pointwise evaluation of `mvBdCov`. -/
@[simp, grind =]
lemma mvBdCov_apply [Fintype ι] (D : (ι → ℝ) → Matrix ι ι ℝ) (kT : ℝ) (x : ι → ℝ) :
    mvBdCov D kT x = (2 * kT) • mvDiffusionTensor D x := rfl

/-- Equality $\sigma(x)\sigma(x)^T = (2\,kT) D(x) D(x)^T$ when $0 \le kT$. -/
lemma mvBdVol_mul_transpose [Fintype ι] {D : (ι → ℝ) → Matrix ι ι ℝ} {kT : ℝ}
    (hkT : 0 ≤ kT) (x : ι → ℝ) :
    mvBdVol D kT x * (mvBdVol D kT x)ᵀ = mvBdCov D kT x := by
  rw [mvBdVol_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, Real.sq_sqrt (by positivity), mvBdCov_apply, mvDiffusionTensor_apply]

/-- Multivariate canonical Gibbs measure $\rho(X) \propto \exp(-V(X)/kT)$ built on
`MeasureTheory.gibbsMeasure`. -/
noncomputable def mvGibbsMeasure [Fintype ι] (V : (ι → ℝ) → ℝ) (kT : ℝ) : Measure (ι → ℝ) :=
  MeasureTheory.gibbsMeasure volume (1 / kT) V

/-- Definitional equation for `mvGibbsMeasure`. -/
lemma mvGibbsMeasure_def [Fintype ι] (V : (ι → ℝ) → ℝ) (kT : ℝ) :
    mvGibbsMeasure V kT = MeasureTheory.gibbsMeasure volume (1 / kT) V := rfl

/-- Normalized multivariate Gibbs density $\rho(X) = Z^{-1}\exp(-V(X)/kT)$. -/
noncomputable def mvGibbsDensity [Fintype ι] (V : (ι → ℝ) → ℝ) (kT : ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(V x / kT)) / MeasureTheory.gibbsPartition volume (1 / kT) V

/-- Pointwise evaluation of `mvGibbsDensity`. -/
@[simp, grind =]
lemma mvGibbsDensity_apply [Fintype ι] (V : (ι → ℝ) → ℝ) (kT : ℝ) (x : ι → ℝ) :
    mvGibbsDensity V kT x =
      Real.exp (-(V x / kT)) / MeasureTheory.gibbsPartition volume (1 / kT) V := rfl

/-- Structured diffusion matrix $D(X)_{ij} = D_i(X_i) R_{ij}$ with coordinate-wise left scaling. -/
def mvDiagLeftMatrix (d : ι → ℝ → ℝ) (R : Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ d i (x i) * R i j

/-- Pointwise entry of `mvDiagLeftMatrix`. -/
@[simp, grind =]
lemma mvDiagLeftMatrix_apply (d : ι → ℝ → ℝ) (R : Matrix ι ι ℝ) (x : ι → ℝ) (i j : ι) :
    mvDiagLeftMatrix d R x i j = d i (x i) * R i j := rfl

/-- Combined diffusion matrix $D(X)_{ij} = D(X)\,(R\,\mathrm{diag}(D_1(X_1),\dots,D_n(X_n)))_{ij}
= D(X)\,R_{ij}\,D_j(X_j)$. -/
def mvCombinedMatrix (Dscalar : (ι → ℝ) → ℝ) (R : Matrix ι ι ℝ) (d : ι → ℝ → ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ Dscalar x * R i j * d j (x j)

/-- Pointwise entry of `mvCombinedMatrix`. -/
@[simp, grind =]
lemma mvCombinedMatrix_apply (Dscalar : (ι → ℝ) → ℝ) (R : Matrix ι ι ℝ) (d : ι → ℝ → ℝ)
    (x : ι → ℝ) (i j : ι) :
    mvCombinedMatrix Dscalar R d x i j = Dscalar x * R i j * d j (x j) := rfl

/-- Componentwise Lamperti map $\phi(x)_i = \int_{x_{0,i}}^{x_i} D_i(z)^{-1}\,dz$. -/
noncomputable def mvComponentLamperti (d : ι → ℝ → ℝ) (x₀ x : ι → ℝ) (i : ι) : ℝ :=
  ProbabilityTheory.lampertiTransform (d i) (x₀ i) (x i)

/-- Pointwise evaluation of `mvComponentLamperti`. -/
@[simp, grind =]
lemma mvComponentLamperti_apply (d : ι → ℝ → ℝ) (x₀ x : ι → ℝ) (i : ι) :
    mvComponentLamperti d x₀ x i = ProbabilityTheory.lampertiTransform (d i) (x₀ i) (x i) := rfl

/-- Inverse componentwise Lamperti map $\phi^{-1}(z)_i = \phi_i^{-1}(z_i)$. -/
noncomputable def mvComponentLampertiInv (d : ι → ℝ → ℝ) (x₀ z : ι → ℝ) (i : ι) : ℝ :=
  ProbabilityTheory.lampertiInv (d i) (x₀ i) (z i)

/-- Pointwise evaluation of `mvComponentLampertiInv`. -/
@[simp, grind =]
lemma mvComponentLampertiInv_apply (d : ι → ℝ → ℝ) (x₀ z : ι → ℝ) (i : ι) :
    mvComponentLampertiInv d x₀ z i = ProbabilityTheory.lampertiInv (d i) (x₀ i) (z i) := rfl

/-- Inverse of `mvLampertiMap`: $X = \phi^{-1}(R Y)$. -/
noncomputable def mvLampertiInvMap [Fintype ι] (d : ι → ℝ → ℝ) (R : Matrix ι ι ℝ)
    (x₀ y : ι → ℝ) : ι → ℝ :=
  mvComponentLampertiInv d x₀ (R.mulVec y)

/-- Pointwise evaluation of `mvLampertiInvMap`. -/
@[simp, grind =]
lemma mvLampertiInvMap_apply [Fintype ι] (d : ι → ℝ → ℝ) (R : Matrix ι ι ℝ)
    (x₀ y : ι → ℝ) (i : ι) :
    mvLampertiInvMap d R x₀ y i =
      mvComponentLampertiInv d x₀ (R.mulVec y) i := rfl

/-- Effective potential for the multivariate Lamperti transform:
$\hat{V}(Y) = V(\phi^{-1}(R Y)) - kT \sum_{i} \ln D_i(\phi_i^{-1}((R Y)_i))$. -/
noncomputable def mvLampertiPotential [Fintype ι] (V : (ι → ℝ) → ℝ) (d : ι → ℝ → ℝ)
    (R : Matrix ι ι ℝ) (kT : ℝ) (x₀ y : ι → ℝ) : ℝ :=
  let x := mvLampertiInvMap d R x₀ y
  V x - kT * ∑ i : ι, Real.log (d i (x i))

/-- Pointwise evaluation of `mvLampertiPotential`. -/
@[simp, grind =]
lemma mvLampertiPotential_apply [Fintype ι] (V : (ι → ℝ) → ℝ) (d : ι → ℝ → ℝ)
    (R : Matrix ι ι ℝ) (kT : ℝ) (x₀ y : ι → ℝ) :
    mvLampertiPotential V d R kT x₀ y =
      V (mvLampertiInvMap d R x₀ y) -
        kT * ∑ i : ι, Real.log (d i (mvLampertiInvMap d R x₀ y i)) := rfl

/-- Effective potential for the multivariate time-rescaling transform:
$\hat{V}(Y) = V(R Y) - 2\,kT \ln D(R Y)$. -/
noncomputable def mvTimeRescaledPotential [Fintype ι] (V Dscalar : (ι → ℝ) → ℝ)
    (R : Matrix ι ι ℝ) (kT : ℝ) (y : ι → ℝ) : ℝ :=
  V (R.mulVec y) - 2 * kT * Real.log (Dscalar (R.mulVec y))

/-- Pointwise evaluation of `mvTimeRescaledPotential`. -/
@[simp, grind =]
lemma mvTimeRescaledPotential_apply [Fintype ι] (V Dscalar : (ι → ℝ) → ℝ) (R : Matrix ι ι ℝ)
    (kT : ℝ) (y : ι → ℝ) :
    mvTimeRescaledPotential V Dscalar R kT y =
      V (R.mulVec y) - 2 * kT * Real.log (Dscalar (R.mulVec y)) := rfl

/-- Effective potential for the combined time-rescaling and Lamperti transform ($R = I$):
$\hat{V}(Y) = V(\phi^{-1}(Y)) - 2\,kT \ln D(\phi^{-1}(Y)) -
kT \sum_i \ln D_i(\phi_i^{-1}(Y_i))$. -/
noncomputable def mvCombinedPotential [Fintype ι] (V Dscalar : (ι → ℝ) → ℝ) (d : ι → ℝ → ℝ)
    (kT : ℝ) (x₀ y : ι → ℝ) : ℝ :=
  let x := mvComponentLampertiInv d x₀ y
  V x - 2 * kT * Real.log (Dscalar x) - kT * ∑ i : ι, Real.log (d i (x i))

/-- Pointwise evaluation of `mvCombinedPotential`. -/
@[simp, grind =]
lemma mvCombinedPotential_apply [Fintype ι] (V Dscalar : (ι → ℝ) → ℝ) (d : ι → ℝ → ℝ)
    (kT : ℝ) (x₀ y : ι → ℝ) :
    mvCombinedPotential V Dscalar d kT x₀ y =
      V (mvComponentLampertiInv d x₀ y) -
        2 * kT * Real.log (Dscalar (mvComponentLampertiInv d x₀ y)) -
        kT * ∑ i : ι, Real.log (d i (mvComponentLampertiInv d x₀ y i)) := rfl

end BasicMatrices

section WithDecidableAndFintype
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row-wise matrix divergence $(\mathrm{div}\,M)_i(x) = \sum_j \partial_j M_{ij}(x)$. -/
noncomputable def rowMatrixDiv (M : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, ProbabilityTheory.coordPartial j (fun z ↦ M z i j) x

/-- Function-level definitional equation for `rowMatrixDiv`. -/
lemma rowMatrixDiv_def (M : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    rowMatrixDiv M x = fun i ↦ ∑ j : ι, ProbabilityTheory.coordPartial j (fun z ↦ M z i j) x := rfl

/-- Pointwise evaluation of `rowMatrixDiv`. -/
@[simp, grind =]
lemma rowMatrixDiv_apply (M : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    rowMatrixDiv M x i = ∑ j : ι, ProbabilityTheory.coordPartial j (fun z ↦ M z i j) x := rfl

/-- Multivariate Brownian dynamics drift
$b_i(x) = -\sum_j (D D^T)_{ij}(x)\,\partial_j V(x) + kT\,\mathrm{div}(D D^T)_i(x)$. -/
noncomputable def mvBdDrift (D : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  -∑ j : ι, mvDiffusionTensor D x i j * ProbabilityTheory.coordPartial j V x +
    kT * rowMatrixDiv (mvDiffusionTensor D) x i

/-- Function-level definitional equation for `mvBdDrift`. -/
lemma mvBdDrift_def (D : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT : ℝ) (x : ι → ℝ) :
    mvBdDrift D V kT x = fun i ↦
      -∑ j : ι, mvDiffusionTensor D x i j * ProbabilityTheory.coordPartial j V x +
        kT * rowMatrixDiv (mvDiffusionTensor D) x i := rfl

/-- Pointwise evaluation of `mvBdDrift`. -/
@[simp, grind =]
lemma mvBdDrift_apply (D : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT : ℝ) (x : ι → ℝ) (i : ι) :
    mvBdDrift D V kT x i =
      -∑ j : ι, mvDiffusionTensor D x i j * ProbabilityTheory.coordPartial j V x +
        kT * rowMatrixDiv (mvDiffusionTensor D) x i := rfl

end WithDecidableAndFintype

section WithDecidableOnly
variable {ι : Type*} [DecidableEq ι]

/-- Unit-diffusion multivariate Brownian dynamics drift $-\partial_i \hat{V}(Y)$. -/
noncomputable def mvUnitBdDrift (Vhat : (ι → ℝ) → ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  -ProbabilityTheory.coordPartial i Vhat y

/-- Pointwise evaluation of `mvUnitBdDrift`. -/
@[simp, grind =]
lemma mvUnitBdDrift_apply (Vhat : (ι → ℝ) → ℝ) (y : ι → ℝ) (i : ι) :
    mvUnitBdDrift Vhat y i = -ProbabilityTheory.coordPartial i Vhat y := rfl

end WithDecidableOnly

section WithDecidableAndFintype2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Agreement of `mvBdDrift` with `mvUnitBdDrift` when $D \equiv 1$. -/
lemma mvBdDrift_one (V : (ι → ℝ) → ℝ) (kT : ℝ) (x : ι → ℝ) (i : ι) :
    mvBdDrift (fun _ ↦ (1 : Matrix ι ι ℝ)) V kT x i = mvUnitBdDrift V x i := by
  simp [mvBdDrift_apply, mvUnitBdDrift_apply, mvDiffusionTensor_apply, Matrix.one_apply]

/-- Multivariate Brownian dynamics generator built on
`ProbabilityTheory.multivariateDiffusionGenerator`. -/
noncomputable def mvBdGenerator (D : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT : ℝ) : ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ :=
  ProbabilityTheory.multivariateDiffusionGenerator (mvBdDrift D V kT) (mvBdCov D kT)

/-- Pointwise evaluation of `mvBdGenerator`. -/
@[simp, grind =]
lemma mvBdGenerator_apply (D : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    mvBdGenerator D V kT f x =
      ProbabilityTheory.multivariateDiffusionGenerator (mvBdDrift D V kT) (mvBdCov D kT) f x := rfl

/-- Multivariate Lamperti map $Y = R^{-1} \phi(X)$ (without extraneous $\sqrt{2kT}$ scaling). -/
noncomputable def mvLampertiMap (d : ι → ℝ → ℝ) (R : Matrix ι ι ℝ) (x₀ x : ι → ℝ) : ι → ℝ :=
  R⁻¹.mulVec (mvComponentLamperti d x₀ x)

/-- Pointwise evaluation of `mvLampertiMap`. -/
@[simp, grind =]
lemma mvLampertiMap_apply (d : ι → ℝ → ℝ) (R : Matrix ι ι ℝ) (x₀ x : ι → ℝ) (i : ι) :
    mvLampertiMap d R x₀ x i = ∑ j : ι, R⁻¹ i j * mvComponentLamperti d x₀ x j := rfl

end WithDecidableAndFintype2

end MultiDimBrownianDefs

/-! ### 3. Numerical Integrator Step Operators (Appendix B) -/

section IntegratorDefs

/-- Euler–Maruyama step for 1D Brownian dynamics expressed via
`ProbabilityTheory.eulerMaruyamaStep`. -/
noncomputable def emStep1D (D V : ℝ → ℝ) (kT x h w : ℝ) : ℝ :=
  ProbabilityTheory.eulerMaruyamaStep (bdDrift1D D V kT) (bdVol1D D kT) x h (Real.sqrt h * w)

/-- Pointwise evaluation of `emStep1D`. -/
@[simp, grind =]
lemma emStep1D_apply (D V : ℝ → ℝ) (kT x h w : ℝ) :
    emStep1D D V kT x h w =
      x + bdDrift1D D V kT x * h + bdVol1D D kT x * (Real.sqrt h * w) := rfl

/-- Milstein step for 1D Brownian dynamics expressed via `ProbabilityTheory.milsteinStep`
and `doubleItoIncrement`. -/
noncomputable def mmStep1D (D V : ℝ → ℝ) (kT x h w : ℝ) : ℝ :=
  x + bdDrift1D D V kT x * h + bdVol1D D kT x * (Real.sqrt h * w) +
    (1 / 2 : ℝ) * kT * deriv D x * (w ^ 2 - 1) * h

/-- Pointwise evaluation of `mmStep1D`. -/
@[simp, grind =]
lemma mmStep1D_apply (D V : ℝ → ℝ) (kT x h w : ℝ) :
    mmStep1D D V kT x h w =
      x + bdDrift1D D V kT x * h + bdVol1D D kT x * (Real.sqrt h * w) +
        (1 / 2 : ℝ) * kT * deriv D x * (w ^ 2 - 1) * h := rfl

/-- Leimkuhler–Matthews (LM) step for 1D Brownian dynamics using two Gaussian increments
$w_n, w_{n+1}$. -/
noncomputable def lmStep1D (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) : ℝ :=
  x + bdDrift1D D V kT x * h + bdVol1D D kT x * Real.sqrt h * ((w₀ + w₁) / 2)

/-- Pointwise evaluation of `lmStep1D`. -/
@[simp, grind =]
lemma lmStep1D_apply (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) :
    lmStep1D D V kT x h w₀ w₁ =
      x + bdDrift1D D V kT x * h + bdVol1D D kT x * Real.sqrt h * ((w₀ + w₁) / 2) := rfl

/-- Hummer–Leimkuhler–Matthews (HLM) step with drift adjustment $+\frac{1}{4}\,kT\,D'(x)\,h$. -/
noncomputable def hlmStep1D (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) : ℝ :=
  x + (bdDrift1D D V kT x + (1 / 4 : ℝ) * kT * deriv D x) * h +
    bdVol1D D kT x * Real.sqrt h * ((w₀ + w₁) / 2)

/-- Pointwise evaluation of `hlmStep1D`. -/
@[simp, grind =]
lemma hlmStep1D_apply (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) :
    hlmStep1D D V kT x h w₀ w₁ =
      x + (bdDrift1D D V kT x + (1 / 4 : ℝ) * kT * deriv D x) * h +
        bdVol1D D kT x * Real.sqrt h * ((w₀ + w₁) / 2) := rfl

/-- Sign-corrected Hummer–Leimkuhler–Matthews step with drift correction `- (1/4) kT D'(x) h`
that cancels the `+ (1/4) kT D'(x) h` correlation drift on locally linear diffusion. -/
noncomputable def hlmCorrectedStep1D (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) : ℝ :=
  x + (bdDrift1D D V kT x - (1 / 4 : ℝ) * kT * deriv D x) * h +
    bdVol1D D kT x * Real.sqrt h * ((w₀ + w₁) / 2)

/-- Pointwise evaluation of `hlmCorrectedStep1D`. -/
@[simp, grind =]
lemma hlmCorrectedStep1D_apply (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) :
    hlmCorrectedStep1D D V kT x h w₀ w₁ =
      x + (bdDrift1D D V kT x - (1 / 4 : ℝ) * kT * deriv D x) * h +
        bdVol1D D kT x * Real.sqrt h * ((w₀ + w₁) / 2) := rfl

/-- Predictor state $x^*_{n+1}$ of the Stochastic Heun (SH) integrator. -/
noncomputable def shPredictor1D (D V : ℝ → ℝ) (kT x h w : ℝ) : ℝ :=
  x + bdStratonovichDrift1D D V kT x * h + bdVol1D D kT x * Real.sqrt h * w

/-- Pointwise evaluation of `shPredictor1D`. -/
@[simp, grind =]
lemma shPredictor1D_apply (D V : ℝ → ℝ) (kT x h w : ℝ) :
    shPredictor1D D V kT x h w =
      x + bdStratonovichDrift1D D V kT x * h + bdVol1D D kT x * Real.sqrt h * w := rfl

/-- Stochastic Heun (SH) step for 1D Brownian dynamics. -/
noncomputable def shStep1D (D V : ℝ → ℝ) (kT x h w : ℝ) : ℝ :=
  let xstar := shPredictor1D D V kT x h w
  x + (1 / 2 : ℝ) * (bdStratonovichDrift1D D V kT x + bdStratonovichDrift1D D V kT xstar) * h +
    (1 / 2 : ℝ) * (bdVol1D D kT x + bdVol1D D kT xstar) * Real.sqrt h * w

/-- Pointwise evaluation of `shStep1D`. -/
@[simp, grind =]
lemma shStep1D_apply (D V : ℝ → ℝ) (kT x h w : ℝ) :
    shStep1D D V kT x h w =
      x + (1 / 2 : ℝ) *
        (bdStratonovichDrift1D D V kT x +
          bdStratonovichDrift1D D V kT (shPredictor1D D V kT x h w)) * h +
      (1 / 2 : ℝ) * (bdVol1D D kT x + bdVol1D D kT (shPredictor1D D V kT x h w)) *
        Real.sqrt h * w := rfl

/-- Impulse variable $\hat{x}_{n+1}$ in the one-dimensional Limit Method with Variable Diffusion. -/
noncomputable def lmvdMomentumHat1D (D V : ℝ → ℝ) (kT x h w₀ : ℝ) : ℝ :=
  Real.sqrt kT * w₀ - Real.sqrt (2 * h * D x) * deriv V x +
    kT * Real.sqrt (h / (2 * D x)) * deriv D x

/-- Pointwise evaluation of `lmvdMomentumHat1D`. -/
@[simp, grind =]
lemma lmvdMomentumHat1D_apply (D V : ℝ → ℝ) (kT x h w₀ : ℝ) :
    lmvdMomentumHat1D D V kT x h w₀ =
      Real.sqrt kT * w₀ - Real.sqrt (2 * h * D x) * deriv V x +
        kT * Real.sqrt (h / (2 * D x)) * deriv D x := rfl

end IntegratorDefs

end Papers.arxiv_2307_02913
