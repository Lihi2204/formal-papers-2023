module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaohe Luo, Warren B. Powell, "Entropy Minimization for Optimization of Expensive, Unimodal
Functions", arXiv:2302.11386, https://arxiv.org/abs/2302.11386. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.Benford.DensityFourier
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Core Definitions for Sampled Belief Entropy Search (SBES)

Foundational definitions for the Sampled Belief Entropy Search (SBES) framework of Xiaohe Luo and
Warren B. Powell (`arXiv:2302.11386v1`), covering strict unimodality, the noise ratio, region
assignment probabilities, sampled-belief Bayesian weight updates, piecewise posterior density
updates, base-2 differential entropy and relative entropy on densities, the analytical one-step
SBES surrogate objective, and the sequential decision state `SBESState`.

## Main declarations

* **Unimodality and noise ratio**: `IsStrictUnimodalOn`, `isStrictUnimodalOn_def`,
  `isStrictUnimodalOn_iff`, `noiseRatio`, `noiseRatio_def`.
* **Region assignment probabilities**: `regionCorrectProb`, `regionCorrectProb_def`,
  `middleRegionProb`, `middleRegionProb_def`, `regionLikelihoodOne`, `regionLikelihoodOne_def`,
  `regionLikelihoodZero`, `regionLikelihoodZero_def`.
* **Sampled belief model and Bayesian updates**: `sampledBeliefApprox`,
  `sampledBeliefApprox_def`, `uniformBelief`, `uniformBelief_def`, `uniformBelief_apply`,
  `bayesUpdateDenom`, `bayesUpdateDenom_def`, `bayesUpdateWeights`, `bayesUpdateWeights_def`,
  `curveCorrectProb`, `curveCorrectProb_def`, `updatedCorrectProb`, `updatedCorrectProb_def`,
  `condThetaProb`, `condThetaProb_def`, `updatedMiddleProb`, `updatedMiddleProb_def`.
* **Posterior update and analytical surrogate**: `sbesNormOne`, `sbesNormOne_def`, `sbesNormZero`,
  `sbesNormZero_def`, `sbesPosteriorDensityOne`, `sbesPosteriorDensityOne_def`,
  `sbesPosteriorDensityZero`, `sbesPosteriorDensityZero_def`, `sbesPosteriorMeasureOne`,
  `sbesPosteriorMeasureOne_def`, `sbesPosteriorMeasureZero`, `sbesPosteriorMeasureZero_def`,
  `diffEntropyBase2`, `diffEntropyBase2_def`, `klDivDensityBase2`, `klDivDensityBase2_def`,
  `sbesSurrogateObj`, `sbesSurrogateObj_def`.
* **Sequential SBES state**: `SBESState`, `SBESState.measure`, `SBESState.measure_def`,
  `SBESState.cdfFn`, `SBESState.cdfFn_def`, `SBESState.beliefPMF`, `SBESState.beliefPMF_def`,
  `SBESState.beliefPMF_apply`, `SBESState.toReal_beliefPMF_apply`.

## Source correspondence

Formalizes the definitions from `main.tex` (`arXiv:2302.11386v1`):
* Section 2.1 and Eq. (5.1) (Section 5.1).
* Section 2.2.1 (Eqs. (2.3)–(2.4)).
* Section 2.2.2 (Eqs. (2.5), (2.6), truth tables).
* Section 3.2 (state tuple `S^n` and update Eqs. (3.1)–(3.4), plus `g_k`, `g^{n+1}`,
  `\bar{g}^{n+1}`).
* Section 3.3.1 (base-2 entropy, KL divergence, and Eq. (3.9)).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_11386

/-! ### Section A: Strict Unimodality and Noise Ratio -/

/-- A function `f : ℝ → ℝ` is strictly unimodal on `X` at `xStar` when `xStar ∈ X`, `f` is
strictly increasing on `X ∩ (-∞, xStar]`, and `f` is strictly decreasing on `X ∩ [xStar, ∞)`. -/
def IsStrictUnimodalOn (f : ℝ → ℝ) (X : Set ℝ) (xStar : ℝ) : Prop :=
  xStar ∈ X ∧ StrictMonoOn f (X ∩ Set.Iic xStar) ∧ StrictAntiOn f (X ∩ Set.Ici xStar)

/-- Definitional equality for `IsStrictUnimodalOn`. -/
theorem isStrictUnimodalOn_def (f : ℝ → ℝ) (X : Set ℝ) (xStar : ℝ) :
    IsStrictUnimodalOn f X xStar =
      (xStar ∈ X ∧ StrictMonoOn f (X ∩ Set.Iic xStar) ∧ StrictAntiOn f (X ∩ Set.Ici xStar)) := by
  rfl

/-- Unfolding equivalence for `IsStrictUnimodalOn`. -/
@[simp, grind =]
theorem isStrictUnimodalOn_iff (f : ℝ → ℝ) (X : Set ℝ) (xStar : ℝ) :
    IsStrictUnimodalOn f X xStar ↔
      xStar ∈ X ∧ StrictMonoOn f (X ∩ Set.Iic xStar) ∧ StrictAntiOn f (X ∩ Set.Ici xStar) := by
  rfl

/-- Noise ratio `γ = σ / |fMax - fMin|` normalizing observation noise standard deviation `σ` by
the objective range `|fMax - fMin|`. -/
noncomputable def noiseRatio (σ fMax fMin : ℝ) : ℝ :=
  σ / |fMax - fMin|

/-- Definitional equality for `noiseRatio`. -/
theorem noiseRatio_def (σ fMax fMin : ℝ) :
    noiseRatio σ fMax fMin = σ / |fMax - fMin| := by
  rfl

/-! ### Section B: Region Assignment Probabilities and Truth-Table Likelihoods -/

/-- Probability `g(x, y)` of observing the true comparative ordering between `f(x)` and `f(y)`. -/
noncomputable def regionCorrectProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℝ → ℝ) (fHat : ℝ → Ω → ℝ) (x y : ℝ) : ℝ :=
  if f x > f y then P.real {ω | fHat x ω > fHat y ω}
  else P.real {ω | fHat x ω ≤ fHat y ω}

/-- Definitional equality for `regionCorrectProb`. -/
theorem regionCorrectProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℝ → ℝ) (fHat : ℝ → Ω → ℝ) (x y : ℝ) :
    regionCorrectProb P f fHat x y =
      if f x > f y then P.real {ω | fHat x ω > fHat y ω}
      else P.real {ω | fHat x ω ≤ fHat y ω} := by
  rfl

/-- Middle-region probability `\bar{g}(x, y)`: `P(fHat x_l > fHat x_r)` if `x_l < xStar < x_r`
and `1 / 2` otherwise, where `x_l = min x y` and `x_r = max x y`. -/
noncomputable def middleRegionProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fHat : ℝ → Ω → ℝ) (xStar x y : ℝ) : ℝ :=
  if min x y < xStar ∧ xStar < max x y then
    P.real {ω | fHat (min x y) ω > fHat (max x y) ω}
  else 1 / 2

/-- Definitional equality for `middleRegionProb`. -/
theorem middleRegionProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fHat : ℝ → Ω → ℝ) (xStar x y : ℝ) :
    middleRegionProb P fHat xStar x y =
      if min x y < xStar ∧ xStar < max x y then
        P.real {ω | fHat (min x y) ω > fHat (max x y) ω}
      else 1 / 2 := by
  rfl

/-- Piecewise observation likelihood assigned to event `\hat{y}^{n+1} = 1` (`\hat{f}(x_L) ≤
\hat{f}(x_R)`) across the three maximizer regions `x ≤ xL`, `xL < x < xR`, and `xR ≤ x`. -/
noncomputable def regionLikelihoodOne (g gBar xL xR x : ℝ) : ℝ :=
  if x ≤ xL then 1 - g
  else if xL < x ∧ x < xR then 1 - gBar
  else g

/-- Definitional equality for `regionLikelihoodOne`. -/
theorem regionLikelihoodOne_def (g gBar xL xR x : ℝ) :
    regionLikelihoodOne g gBar xL xR x =
      if x ≤ xL then 1 - g
      else if xL < x ∧ x < xR then 1 - gBar
      else g := by
  rfl

/-- Piecewise observation likelihood assigned to event `\hat{y}^{n+1} = 0` (`\hat{f}(x_L) >
\hat{f}(x_R)`) across the three maximizer regions `x ≤ xL`, `xL < x < xR`, and `xR ≤ x`. -/
noncomputable def regionLikelihoodZero (g gBar xL xR x : ℝ) : ℝ :=
  if x ≤ xL then g
  else if xL < x ∧ x < xR then gBar
  else 1 - g

/-- Definitional equality for `regionLikelihoodZero`. -/
theorem regionLikelihoodZero_def (g gBar xL xR x : ℝ) :
    regionLikelihoodZero g gBar xL xR x =
      if x ≤ xL then g
      else if xL < x ∧ x < xR then gBar
      else 1 - g := by
  rfl

/-! ### Section C: Sampled Belief Model and Bayesian Updates -/

/-- Weighted sampled-belief surrogate approximation `\bar{f}^n(x) = ∑ k, p k * f k x`. -/
def sampledBeliefApprox {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : ι, p k * f k x

/-- Definitional equality for `sampledBeliefApprox`. -/
theorem sampledBeliefApprox_def {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℝ → ℝ) (x : ℝ) :
    sampledBeliefApprox p f x = ∑ k : ι, p k * f k x := by
  rfl

/-- Initial uniform prior belief `p_k^0 = 1 / |ι|` over a finite family of candidate curves. -/
noncomputable def uniformBelief (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ ↦ 1 / (Fintype.card ι : ℝ)

/-- Definitional equality for `uniformBelief`. -/
theorem uniformBelief_def (ι : Type*) [Fintype ι] :
    uniformBelief ι = fun _ ↦ 1 / (Fintype.card ι : ℝ) := by
  rfl

/-- Coordinate evaluation of `uniformBelief`. -/
@[simp, grind =]
theorem uniformBelief_apply (ι : Type*) [Fintype ι] (k : ι) :
    uniformBelief ι k = 1 / (Fintype.card ι : ℝ) := by
  rfl

/-- Marginal likelihood normalizing denominator `∑ k, φ(y; f k z, σ²) * p k` in the Bayesian
update of sampled belief weights. -/
noncomputable def bayesUpdateDenom {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℝ → ℝ) (σ z y : ℝ) : ℝ :=
  ∑ k : ι, gaussianPDFReal (f k z) ⟨σ ^ 2, sq_nonneg σ⟩ y * p k

/-- Definitional equality for `bayesUpdateDenom`. -/
theorem bayesUpdateDenom_def {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℝ → ℝ) (σ z y : ℝ) :
    bayesUpdateDenom p f σ z y =
      ∑ k : ι, gaussianPDFReal (f k z) ⟨σ ^ 2, sq_nonneg σ⟩ y * p k := by
  rfl

/-- Bayesian posterior weight update `p_k^{n+1}` after observing `y` at query point `z` under
Gaussian noise variance `σ²`. -/
noncomputable def bayesUpdateWeights {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℝ → ℝ) (σ z y : ℝ) (k : ι) : ℝ :=
  gaussianPDFReal (f k z) ⟨σ ^ 2, sq_nonneg σ⟩ y * p k / bayesUpdateDenom p f σ z y

/-- Definitional equality for `bayesUpdateWeights`. -/
theorem bayesUpdateWeights_def {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℝ → ℝ) (σ z y : ℝ) (k : ι) :
    bayesUpdateWeights p f σ z y k =
      gaussianPDFReal (f k z) ⟨σ ^ 2, sq_nonneg σ⟩ y * p k / bayesUpdateDenom p f σ z y := by
  rfl

/-- Single-curve probability `g_k(x, y)` of observing the true comparison on curve `f` under
Gaussian noise standard deviation `σ`. -/
noncomputable def curveCorrectProb (f : ℝ → ℝ) (σ x y : ℝ) : ℝ :=
  if f x ≥ f y then
    1 - cdf (gaussianReal 0 1) (-(f x - f y) / (√2 * σ))
  else
    cdf (gaussianReal 0 1) (-(f x - f y) / (√2 * σ))

/-- Definitional equality for `curveCorrectProb`. -/
theorem curveCorrectProb_def (f : ℝ → ℝ) (σ x y : ℝ) :
    curveCorrectProb f σ x y =
      if f x ≥ f y then
        1 - cdf (gaussianReal 0 1) (-(f x - f y) / (√2 * σ))
      else
        cdf (gaussianReal 0 1) (-(f x - f y) / (√2 * σ)) := by
  rfl

/-- Updated probability of correct region assignment `g^{n+1}(x, y) = ∑ k, p k * g_k(x, y)`. -/
noncomputable def updatedCorrectProb {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℝ → ℝ) (σ x y : ℝ) : ℝ :=
  ∑ k : ι, p k * curveCorrectProb (f k) σ x y

/-- Definitional equality for `updatedCorrectProb`. -/
theorem updatedCorrectProb_def {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (f : ι → ℝ → ℝ) (σ x y : ℝ) :
    updatedCorrectProb p f σ x y = ∑ k : ι, p k * curveCorrectProb (f k) σ x y := by
  rfl

/-- Conditional parameter weight `\mathbb{P}(\theta_k \mid x < x^* < y)` restricted to curves
whose maximizers `xStar k` lie in `(x, y)`. -/
noncomputable def condThetaProb {ι : Type*} [Fintype ι]
    (p xStar : ι → ℝ) (x y : ℝ) (k : ι) : ℝ :=
  if x < xStar k ∧ xStar k < y then
    p k / ∑ j : ι, if x < xStar j ∧ xStar j < y then p j else 0
  else 0

/-- Definitional equality for `condThetaProb`. -/
theorem condThetaProb_def {ι : Type*} [Fintype ι]
    (p xStar : ι → ℝ) (x y : ℝ) (k : ι) :
    condThetaProb p xStar x y k =
      if x < xStar k ∧ xStar k < y then
        p k / ∑ j : ι, if x < xStar j ∧ xStar j < y then p j else 0
      else 0 := by
  rfl

/-- Updated middle-region probability `\bar{g}^{n+1}(x, y)` averaged over candidate curves whose
maximizers lie in `(x, y)`. -/
noncomputable def updatedMiddleProb {ι : Type*} [Fintype ι]
    (p xStar : ι → ℝ) (f : ι → ℝ → ℝ) (σ x y : ℝ) : ℝ :=
  ∑ k : ι, condThetaProb p xStar x y k *
    (1 - cdf (gaussianReal 0 1) (-(f k x - f k y) / (√2 * σ)))

/-- Definitional equality for `updatedMiddleProb`. -/
theorem updatedMiddleProb_def {ι : Type*} [Fintype ι]
    (p xStar : ι → ℝ) (f : ι → ℝ → ℝ) (σ x y : ℝ) :
    updatedMiddleProb p xStar f σ x y =
      ∑ k : ι, condThetaProb p xStar x y k *
        (1 - cdf (gaussianReal 0 1) (-(f k x - f k y) / (√2 * σ))) := by
  rfl

/-! ### Section D: Posterior Updates, Entropy, Surrogate, and SBES State -/

/-- Normalizing constant `U_1(x_L, x_R)` for the posterior belief update when the comparative
observation satisfies `\hat{y}^{n+1} = 1`. -/
def sbesNormOne (g gBar : ℝ) (F : ℝ → ℝ) (xL xR : ℝ) : ℝ :=
  (1 - g) * F xL + (1 - gBar) * (F xR - F xL) + g * (1 - F xR)

/-- Definitional equality for `sbesNormOne`. -/
theorem sbesNormOne_def (g gBar : ℝ) (F : ℝ → ℝ) (xL xR : ℝ) :
    sbesNormOne g gBar F xL xR =
      (1 - g) * F xL + (1 - gBar) * (F xR - F xL) + g * (1 - F xR) := by
  rfl

/-- Normalizing constant `U_0(x_L, x_R)` for the posterior belief update when the comparative
observation satisfies `\hat{y}^{n+1} = 0`. -/
def sbesNormZero (g gBar : ℝ) (F : ℝ → ℝ) (xL xR : ℝ) : ℝ :=
  g * F xL + gBar * (F xR - F xL) + (1 - g) * (1 - F xR)

/-- Definitional equality for `sbesNormZero`. -/
theorem sbesNormZero_def (g gBar : ℝ) (F : ℝ → ℝ) (xL xR : ℝ) :
    sbesNormZero g gBar F xL xR =
      g * F xL + gBar * (F xR - F xL) + (1 - g) * (1 - F xR) := by
  rfl

/-- Piecewise posterior density `P^{n+1}(x)` given comparative outcome `\hat{y}^{n+1} = 1` over
the three regions `x ≤ xL`, `xL < x < xR`, and `xR ≤ x`. -/
noncomputable def sbesPosteriorDensityOne (p F : ℝ → ℝ) (g gBar xL xR x : ℝ) : ℝ :=
  regionLikelihoodOne g gBar xL xR x / sbesNormOne g gBar F xL xR * p x

/-- Definitional equality for `sbesPosteriorDensityOne`. -/
theorem sbesPosteriorDensityOne_def (p F : ℝ → ℝ) (g gBar xL xR x : ℝ) :
    sbesPosteriorDensityOne p F g gBar xL xR x =
      if x ≤ xL then (1 - g) / sbesNormOne g gBar F xL xR * p x
      else if xL < x ∧ x < xR then (1 - gBar) / sbesNormOne g gBar F xL xR * p x
      else g / sbesNormOne g gBar F xL xR * p x := by
  dsimp only [sbesPosteriorDensityOne, regionLikelihoodOne]
  split_ifs <;> rfl

/-- Piecewise posterior density `P^{n+1}(x)` given comparative outcome `\hat{y}^{n+1} = 0` over
the three regions `x ≤ xL`, `xL < x < xR`, and `xR ≤ x`. -/
noncomputable def sbesPosteriorDensityZero (p F : ℝ → ℝ) (g gBar xL xR x : ℝ) : ℝ :=
  regionLikelihoodZero g gBar xL xR x / sbesNormZero g gBar F xL xR * p x

/-- Definitional equality for `sbesPosteriorDensityZero`. -/
theorem sbesPosteriorDensityZero_def (p F : ℝ → ℝ) (g gBar xL xR x : ℝ) :
    sbesPosteriorDensityZero p F g gBar xL xR x =
      if x ≤ xL then g / sbesNormZero g gBar F xL xR * p x
      else if xL < x ∧ x < xR then gBar / sbesNormZero g gBar F xL xR * p x
      else (1 - g) / sbesNormZero g gBar F xL xR * p x := by
  dsimp only [sbesPosteriorDensityZero, regionLikelihoodZero]
  split_ifs <;> rfl

/-- Posterior measure on `ℝ` restricted to `X` with density `sbesPosteriorDensityOne`. -/
noncomputable def sbesPosteriorMeasureOne (X : Set ℝ) (p F : ℝ → ℝ)
    (g gBar xL xR : ℝ) : Measure ℝ :=
  (volume.restrict X).withDensity
    (fun x ↦ ENNReal.ofReal (sbesPosteriorDensityOne p F g gBar xL xR x))

/-- Definitional equality for `sbesPosteriorMeasureOne`. -/
theorem sbesPosteriorMeasureOne_def (X : Set ℝ) (p F : ℝ → ℝ) (g gBar xL xR : ℝ) :
    sbesPosteriorMeasureOne X p F g gBar xL xR =
      (volume.restrict X).withDensity
        (fun x ↦ ENNReal.ofReal (sbesPosteriorDensityOne p F g gBar xL xR x)) := by
  rfl

/-- Posterior measure on `ℝ` restricted to `X` with density `sbesPosteriorDensityZero`. -/
noncomputable def sbesPosteriorMeasureZero (X : Set ℝ) (p F : ℝ → ℝ)
    (g gBar xL xR : ℝ) : Measure ℝ :=
  (volume.restrict X).withDensity
    (fun x ↦ ENNReal.ofReal (sbesPosteriorDensityZero p F g gBar xL xR x))

/-- Definitional equality for `sbesPosteriorMeasureZero`. -/
theorem sbesPosteriorMeasureZero_def (X : Set ℝ) (p F : ℝ → ℝ) (g gBar xL xR : ℝ) :
    sbesPosteriorMeasureZero X p F g gBar xL xR =
      (volume.restrict X).withDensity
        (fun x ↦ ENNReal.ofReal (sbesPosteriorDensityZero p F g gBar xL xR x)) := by
  rfl

/-- Base-2 Shannon differential entropy `H(p) = -∫ x in X, p x * log_2 (p x)` on `X`. -/
noncomputable def diffEntropyBase2 (X : Set ℝ) (p : ℝ → ℝ) : ℝ :=
  -∫ x in X, p x * Real.logb 2 (p x)

/-- Definitional equality for `diffEntropyBase2`. -/
theorem diffEntropyBase2_def (X : Set ℝ) (p : ℝ → ℝ) :
    diffEntropyBase2 X p = -∫ x in X, p x * Real.logb 2 (p x) := by
  rfl

/-- Base-2 Kullback–Leibler divergence `D_{KL}(p ‖ q) = ∫ x in X, p x * log_2 (p x / q x)` between
densities `p` and `q` on `X`. -/
noncomputable def klDivDensityBase2 (X : Set ℝ) (p q : ℝ → ℝ) : ℝ :=
  ∫ x in X, p x * Real.logb 2 (p x / q x)

/-- Definitional equality for `klDivDensityBase2`. -/
theorem klDivDensityBase2_def (X : Set ℝ) (p q : ℝ → ℝ) :
    klDivDensityBase2 X p q = ∫ x in X, p x * Real.logb 2 (p x / q x) := by
  rfl

/-- Analytical single-step SBES surrogate objective `\nu^n(h, z)` giving the closed-form expected
change in base-2 differential entropy for query pair `(h, z)` with `xL = min h z` and
`xR = max h z`. -/
noncomputable def sbesSurrogateObj (g gBar : ℝ) (F : ℝ → ℝ) (h z : ℝ) : ℝ :=
  let xL := min h z
  let xR := max h z
  let u₁ := sbesNormOne g gBar F xL xR
  let u₀ := sbesNormZero g gBar F xL xR
  (g * Real.logb 2 g + (1 - g) * Real.logb 2 (1 - g)) * (F xR - F xL - 1) -
    (gBar * Real.logb 2 gBar + (1 - gBar) * Real.logb 2 (1 - gBar)) * (F xR - F xL) +
    (u₁ * Real.logb 2 u₁ + u₀ * Real.logb 2 u₀)

/-- Definitional equality for `sbesSurrogateObj`. -/
theorem sbesSurrogateObj_def (g gBar : ℝ) (F : ℝ → ℝ) (h z : ℝ) :
    sbesSurrogateObj g gBar F h z =
      let xL := min h z
      let xR := max h z
      let u₁ := sbesNormOne g gBar F xL xR
      let u₀ := sbesNormZero g gBar F xL xR
      (g * Real.logb 2 g + (1 - g) * Real.logb 2 (1 - g)) * (F xR - F xL - 1) -
        (gBar * Real.logb 2 gBar + (1 - gBar) * Real.logb 2 (1 - gBar)) * (F xR - F xL) +
        (u₁ * Real.logb 2 u₁ + u₀ * Real.logb 2 u₀) := by
  rfl

/-- Sequential decision state `S^n = (P^n, H^n, \hat{f}^n, g^n, \bar{g}^n, p^n)` of the Sampled
Belief Entropy Search (SBES) algorithm over search domain `X` and candidate family `ι`. -/
@[ext]
structure SBESState (ι : Type*) [Fintype ι] (X : Set ℝ) where
  /-- Current belief density `P^n` for the maximizer location on `X`. -/
  density : ℝ → ℝ
  /-- Nonnegativity of `density` on `X`. -/
  density_nonneg : ∀ x ∈ X, 0 ≤ density x
  /-- Lebesgue integrability of `density` on `X`. -/
  density_integrable : IntegrableOn density X volume
  /-- Normalization `∫ x in X, density x = 1`. -/
  density_integral_one : ∫ x in X, density x = 1
  /-- Finite set `H^n` of historically evaluated points up to iteration `n`. -/
  history : Finset ℝ
  /-- Nonemptiness of the historical query set `H^n`. -/
  history_nonempty : history.Nonempty
  /-- Inclusion `(history : Set ℝ) ⊆ X` of historical query points in the search domain. -/
  history_subset : (history : Set ℝ) ⊆ X
  /-- Recorded noisy observation map `\hat{f}^n`. -/
  obs : ℝ → ℝ
  /-- Current belief `g^n(x, y)` for the probability of correct region assignment. -/
  corrProb : ℝ → ℝ → ℝ
  /-- Current belief `\bar{g}^n(x, y)` for the middle-region comparison probability. -/
  midProb : ℝ → ℝ → ℝ
  /-- Posterior probability weights `p_k^n` over the sampled candidate curves `k : ι`. -/
  beliefWeights : ι → ℝ
  /-- Nonnegativity of the candidate belief weights `p_k^n`. -/
  beliefWeights_nonneg : ∀ k, 0 ≤ beliefWeights k
  /-- Normalization `∑ k, p_k^n = 1` of the candidate belief weights. -/
  beliefWeights_sum : ∑ k : ι, beliefWeights k = 1

/-- Posterior probability measure `(volume.restrict X).withDensity (ENNReal.ofReal ∘ S.density)`
induced by `S : SBESState ι X`. -/
noncomputable def SBESState.measure {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) : Measure ℝ :=
  (volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (S.density x))

/-- Definitional equality for `SBESState.measure`. -/
theorem SBESState.measure_def {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) :
    S.measure = (volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (S.density x)) := by
  rfl

/-- Cumulative distribution function `F^n : ℝ → ℝ` of `S.measure`. -/
noncomputable def SBESState.cdfFn {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) : ℝ → ℝ :=
  cdf S.measure

/-- Definitional equality for `SBESState.cdfFn`. -/
theorem SBESState.cdfFn_def {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) :
    S.cdfFn = cdf S.measure := by
  rfl

/-- Discrete probability mass function `PMF ι` over candidate curves induced by the weights
`S.beliefWeights`. -/
noncomputable def SBESState.beliefPMF {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) : PMF ι :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (S.beliefWeights k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ S.beliefWeights_nonneg k,
      S.beliefWeights_sum, ENNReal.ofReal_one])

/-- Definitional equality for `SBESState.beliefPMF`. -/
theorem SBESState.beliefPMF_def {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) :
    S.beliefPMF = PMF.ofFintype (fun k ↦ ENNReal.ofReal (S.beliefWeights k)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ S.beliefWeights_nonneg k,
        S.beliefWeights_sum, ENNReal.ofReal_one]) := by
  rfl

/-- Coordinate evaluation of `S.beliefPMF`. -/
@[simp, grind =]
theorem SBESState.beliefPMF_apply {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (k : ι) :
    S.beliefPMF k = ENNReal.ofReal (S.beliefWeights k) := by
  rw [SBESState.beliefPMF_def, PMF.ofFintype_apply]

/-- Real-valued probability `(S.beliefPMF k).toReal` equals `S.beliefWeights k`. -/
theorem SBESState.toReal_beliefPMF_apply {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (k : ι) :
    (S.beliefPMF k).toReal = S.beliefWeights k := by
  rw [SBESState.beliefPMF_apply, ENNReal.toReal_ofReal (S.beliefWeights_nonneg k)]

end Papers.arxiv_2302_11386
