module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaëlle Candel, "The theoretical limits of
   biometry", arXiv:2312.00019 (v1), https://arxiv.org/abs/2312.00019. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Quantile

/-!
# Definitions for Biometric Distinguishability and Error Bounds

This module defines the shared mathematical objects, probability distributions, recognition
probabilities, open-world identification error rates, Gaussian tail thresholds, and parameter
search specifications studied in Gaëlle Candel's analysis of biometric template capacity
(`arXiv:2312.00019v1`).

## Main declarations

* `Papers.arxiv_2312_00019.Template`: Binary biometric template or probe of length `k`,
  represented as `Fin k → Bool` equipped with `hammingDist`.
* `Papers.arxiv_2312_00019.halfProb`: The fair Bernoulli parameter `1 / 2` in `unitInterval`.
* `Papers.arxiv_2312_00019.templateMeasure`: Uniform Bernoulli product law on `Fin k → Bool`.
* `Papers.arxiv_2312_00019.noisyProbe`: Binary symmetric channel action applying coordinatewise
  XOR noise `e` to a template `t`.
* `Papers.arxiv_2312_00019.birthdayNoCollisionProb`,
  `Papers.arxiv_2312_00019.birthdayCollisionProb`: Exact no-collision and collision
  probabilities for `N` uniform samples from `D` patterns.
* `Papers.arxiv_2312_00019.fLow`, `Papers.arxiv_2312_00019.fUp`,
  `Papers.arxiv_2312_00019.logProbLow`, `Papers.arxiv_2312_00019.logProbUp`,
  `Papers.arxiv_2312_00019.logBoundGap`, `Papers.arxiv_2312_00019.scaledLogProbLow`:
  Integral lower and upper bounds on the log no-collision probability and their gap.
* `Papers.arxiv_2312_00019.binomEqProb`, `Papers.arxiv_2312_00019.binomGtProb`,
  `Papers.arxiv_2312_00019.binomLeProb`: Point and tail probabilities of the canonical binomial
  measure `Bin(k, p)`.
* `Papers.arxiv_2312_00019.userRecogProb`, `Papers.arxiv_2312_00019.acceptAllProb`,
  `Papers.arxiv_2312_00019.intraWeight`, `Papers.arxiv_2312_00019.interGtProb`,
  `Papers.arxiv_2312_00019.stepFactor`: Single-user and group nearest-neighbor recognition
  probabilities under bit-flip noise `p`.
* `Papers.arxiv_2312_00019.fnirNone`, `Papers.arxiv_2312_00019.fnirConfusion`,
  `Papers.arxiv_2312_00019.fnirConfusionInf`, `Papers.arxiv_2312_00019.fpir`,
  `Papers.arxiv_2312_00019.unenrolledBatchErrorProb`: Open-world false negative and false
  positive identification rates at Hamming threshold `thr`.
* `Papers.arxiv_2312_00019.stdNormalUpperInv`,
  `Papers.arxiv_2312_00019.fpirNormalThresholdBound`,
  `Papers.arxiv_2312_00019.fnirOptThreshold`, `Papers.arxiv_2312_00019.searchFrom`:
  Standard normal upper-tail inverse, Gaussian FPIR threshold bound, minimal FNIR threshold,
  and the parameter search loop.
* `Papers.arxiv_2312_00019.slopePolyA`, `Papers.arxiv_2312_00019.interceptPolyB`:
  Empirical cubic regression polynomials for template length scaling as a function of noise.

## Source correspondence

* `template.tex`, Eq. `\label{eq:birthday}` and Section
  `\label{sec:nonoise}` (lines 322–677).
* `template.tex`, Eqs. `\label{eq:noise_proba}`,
  `\label{eq:noise_proba_all}`, `\label{eq:proba_zero}`, `\label{eq:product}`, and
  `\label{eq:approx_product}` in Section `\label{sec:noise}` (lines 682–968).
* `template.tex`, Eqs. `\label{eq:fnir_n}`,
  `\label{eq:FPIR_approx}`, and Algorithm `\label{alg:search}` in Section `\label{open-world}`
  (lines 972–1182), and Section `\label{numerical-results}` (lines 1290–1353).
* See `README.md#formalization-notes` for documented statement discrepancies and analytical
  refinements.
-/

public section

namespace Papers.arxiv_2312_00019

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal NNReal unitInterval

/-! ### Binary Templates, Uniform Enrollment, and Binary Symmetric Noise -/

/-- A binary biometric template or probe of `k` bits, modeled as `Fin k → Bool`. -/
abbrev Template (k : ℕ) : Type := Fin k → Bool

/-- The fair coin parameter `1 / 2` in the unit interval `[0, 1]`. -/
noncomputable def halfProb : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

@[simp]
theorem coe_halfProb : (halfProb : ℝ) = 1 / 2 := by
  rfl

@[simp]
theorem symm_halfProb : σ halfProb = halfProb := by
  ext
  simp [halfProb]
  norm_num

/-- Uniform i.i.d. `Bernoulli(1/2)` product measure on `k`-bit templates `Fin k → Bool`. -/
noncomputable def templateMeasure (k : ℕ) : Measure (Template k) :=
  bernoulliHomMeasure (Fin k) halfProb

theorem templateMeasure_def (k : ℕ) :
    templateMeasure k = bernoulliHomMeasure (Fin k) halfProb := by
  rfl

instance instIsProbabilityMeasureTemplateMeasure (k : ℕ) :
    IsProbabilityMeasure (templateMeasure k) := by
  rw [templateMeasure_def]
  infer_instance

/-- Coordinatewise binary symmetric channel action applying bit-flip mask `e` to template `t`. -/
def noisyProbe {k : ℕ} (t e : Template k) : Template k :=
  fun i ↦ Bool.xor (t i) (e i)

theorem noisyProbe_def {k : ℕ} (t e : Template k) :
    noisyProbe t e = fun i ↦ Bool.xor (t i) (e i) := by
  rfl

@[simp]
theorem noisyProbe_apply {k : ℕ} (t e : Template k) (i : Fin k) :
    noisyProbe t e i = Bool.xor (t i) (e i) := by
  rfl

@[simp]
theorem noisyProbe_false {k : ℕ} (t : Template k) :
    noisyProbe t (fun _ ↦ false) = t := by
  ext i
  simp [noisyProbe]

@[simp]
theorem noisyProbe_self_cancel {k : ℕ} (t e : Template k) :
    noisyProbe (noisyProbe t e) e = t := by
  ext i
  simp only [noisyProbe_apply]
  cases t i <;> cases e i <;> rfl

/-! ### Section 3: Birthday Paradox and Integral Bounds -/

/-- Exact probability `(D.descFactorial N : ℝ) / D ^ N` that `N` independent uniform draws from `D`
patterns have pairwise distinct values. -/
noncomputable def birthdayNoCollisionProb (D N : ℕ) : ℝ :=
  (D.descFactorial N : ℝ) / (D : ℝ) ^ N

theorem birthdayNoCollisionProb_def (D N : ℕ) :
    birthdayNoCollisionProb D N = (D.descFactorial N : ℝ) / (D : ℝ) ^ N := by
  rfl

/-- Exact collision probability `1 - (D.descFactorial N : ℝ) / D ^ N` that at least two among `N`
independent uniform draws from `D` patterns coincide (`\label{eq:birthday}`). -/
noncomputable def birthdayCollisionProb (D N : ℕ) : ℝ :=
  1 - birthdayNoCollisionProb D N

theorem birthdayCollisionProb_def (D N : ℕ) :
    birthdayCollisionProb D N = 1 - (D.descFactorial N : ℝ) / (D : ℝ) ^ N := by
  rfl

/-- Integral lower bound `f_low(T, N) = T * log T - (T - N) * log (T - N) - N` for
`log (T! / (T - N)!)` (`\label{lower-bound-f_lowt-n}`). -/
noncomputable def fLow (T N : ℝ) : ℝ :=
  T * Real.log T - (T - N) * Real.log (T - N) - N

theorem fLow_def (T N : ℝ) :
    fLow T N = T * Real.log T - (T - N) * Real.log (T - N) - N := by
  rfl

/-- Integral upper bound `f_up(T, N) = (T + 1) * log (T + 1) - (T - N + 1) * log (T - N + 1) - N`
for `log (T! / (T - N)!)` (`\label{upper-bound-f_upt-n}`). -/
noncomputable def fUp (T N : ℝ) : ℝ :=
  (T + 1) * Real.log (T + 1) - (T - N + 1) * Real.log (T - N + 1) - N

theorem fUp_def (T N : ℝ) :
    fUp T N = (T + 1) * Real.log (T + 1) - (T - N + 1) * Real.log (T - N + 1) - N := by
  rfl

/-- Lower-bound approximation `f_low(T, N) - N * log T` to the log no-collision probability
(`\label{lower-bound-f_lowt-n}`). -/
noncomputable def logProbLow (T N : ℝ) : ℝ :=
  fLow T N - N * Real.log T

theorem logProbLow_def (T N : ℝ) :
    logProbLow T N = fLow T N - N * Real.log T := by
  rfl

/-- Upper-bound approximation `f_up(T, N) - N * log T` to the log no-collision probability
(`\label{upper-bound-f_upt-n}`). -/
noncomputable def logProbUp (T N : ℝ) : ℝ :=
  fUp T N - N * Real.log T

theorem logProbUp_def (T N : ℝ) :
    logProbUp T N = fUp T N - N * Real.log T := by
  rfl

/-- Approximation gap `Δ(T, N) = f_up(T, N) - f_low(T, N)` between the upper and lower integral
bounds (`\label{error-analysis}`). -/
noncomputable def logBoundGap (T N : ℝ) : ℝ :=
  fUp T N - fLow T N

theorem logBoundGap_def (T N : ℝ) :
    logBoundGap T N = fUp T N - fLow T N := by
  rfl

/-- Scaled log no-collision lower bound `N * ((x - 1) * log (x / (x - 1)) - 1)` obtained by setting
`T = x * N` (`\label{preventing-collision}`). -/
noncomputable def scaledLogProbLow (N x : ℝ) : ℝ :=
  N * ((x - 1) * Real.log (x / (x - 1)) - 1)

theorem scaledLogProbLow_def (N x : ℝ) :
    scaledLogProbLow N x = N * ((x - 1) * Real.log (x / (x - 1)) - 1) := by
  rfl

/-! ### Section 4: Binomial Hamming-Distance Laws and Noisy Group Recognition -/

/-- Point probability `P(D = d; p)` under the canonical `Bin(k, p)` distribution. -/
noncomputable def binomEqProb (k : ℕ) (p : unitInterval) (d : ℕ) : ℝ :=
  (Bin(k, p)).real {d}

theorem binomEqProb_def (k : ℕ) (p : unitInterval) (d : ℕ) :
    binomEqProb k p d = (Bin(k, p)).real {d} := by
  rfl

@[simp]
theorem binomEqProb_apply (k : ℕ) (p : unitInterval) (d : ℕ) :
    binomEqProb k p d = (k.choose d : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (k - d) := by
  rw [binomEqProb_def, binomial_real_singleton]

/-- Upper-tail probability `P(D > thr; p)` under the canonical `Bin(k, p)` distribution. -/
noncomputable def binomGtProb (k : ℕ) (p : unitInterval) (thr : ℕ) : ℝ :=
  (Bin(k, p)).real (Ioi thr)

theorem binomGtProb_def (k : ℕ) (p : unitInterval) (thr : ℕ) :
    binomGtProb k p thr = (Bin(k, p)).real (Ioi thr) := by
  rfl

/-- Lower-tail probability `P(D ≤ thr; p)` under the canonical `Bin(k, p)` distribution. -/
noncomputable def binomLeProb (k : ℕ) (p : unitInterval) (thr : ℕ) : ℝ :=
  (Bin(k, p)).real (Iic thr)

theorem binomLeProb_def (k : ℕ) (p : unitInterval) (thr : ℕ) :
    binomLeProb k p thr = (Bin(k, p)).real (Iic thr) := by
  rfl

/-- Intra-user Hamming weight `w_d = P(D = d; p)` for bit length `k` and flip probability `p`
(`\label{eq:product}`). -/
noncomputable def intraWeight (k : ℕ) (p : unitInterval) (d : ℕ) : ℝ :=
  binomEqProb k p d

theorem intraWeight_def (k : ℕ) (p : unitInterval) (d : ℕ) :
    intraWeight k p d = binomEqProb k p d := by
  rfl

/-- Inter-user strict tail probability `a_d = P(D ≥ d + 1; 1/2) = P(D > d; 1/2)` for bit length `k`
(`\label{eq:noise_proba}`, `\label{eq:product}`). -/
noncomputable def interGtProb (k d : ℕ) : ℝ :=
  binomGtProb k halfProb d

theorem interGtProb_def (k d : ℕ) :
    interGtProb k d = binomGtProb k halfProb d := by
  rfl

/-- Probability `P(u; p, n)` that a single user's noisy probe is strictly closer to their enrolled
template than to all `n - 1` independent impostor templates (`\label{eq:noise_proba}`). -/
noncomputable def userRecogProb (k : ℕ) (p : unitInterval) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range k, intraWeight k p d * interGtProb k d ^ (n - 1)

theorem userRecogProb_def (k : ℕ) (p : unitInterval) (n : ℕ) :
    userRecogProb k p n =
      ∑ d ∈ Finset.range k, intraWeight k p d * interGtProb k d ^ (n - 1) := by
  rfl

/-- The `i`-th factor `f(i) = ∑_{d=0}^{k-1} w_d * a_d^{i-1}` in the group recognition product
(`\label{how-to-compute-for-p-0}`). -/
noncomputable def stepFactor (k : ℕ) (p : unitInterval) (i : ℕ) : ℝ :=
  userRecogProb k p i

theorem stepFactor_def (k : ℕ) (p : unitInterval) (i : ℕ) :
    stepFactor k p i = userRecogProb k p i := by
  rfl

/-- Group recognition probability `P(Accept all; p, N) = ∏_{i=1}^N P(u; p, i)` across `N` users
(`\label{eq:noise_proba_all}`, `\label{eq:product}`). -/
noncomputable def acceptAllProb (k : ℕ) (p : unitInterval) (N : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 N, userRecogProb k p i

theorem acceptAllProb_def (k : ℕ) (p : unitInterval) (N : ℕ) :
    acceptAllProb k p N = ∏ i ∈ Finset.Icc 1 N, userRecogProb k p i := by
  rfl

/-! ### Section 5: Open-World Error Rates, Gaussian Quantiles, and Parameter Search -/

/-- Open-world false negative non-return rate `FNIR_n = P(D > thr; p) * P(D > thr; 1/2)^{N-1}`,
the probability that an enrolled user's probe exceeds `thr` against both their true template and
all `N - 1` other templates (`\label{fnir}`). -/
noncomputable def fnirNone (k : ℕ) (p : unitInterval) (N thr : ℕ) : ℝ :=
  binomGtProb k p thr * binomGtProb k halfProb thr ^ (N - 1)

theorem fnirNone_def (k : ℕ) (p : unitInterval) (N thr : ℕ) :
    fnirNone k p N thr = binomGtProb k p thr * binomGtProb k halfProb thr ^ (N - 1) := by
  rfl

/-- Open-world false negative confusion formula
`FNIR_i = ∑_{d=1}^{thr} P(D = d; p) * (1 - P(D > d; 1/2)^{N-1})` (`\label{fnir}`). -/
noncomputable def fnirConfusion (k : ℕ) (p : unitInterval) (N thr : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 thr, binomEqProb k p d * (1 - binomGtProb k halfProb d ^ (N - 1))

theorem fnirConfusion_def (k : ℕ) (p : unitInterval) (N thr : ℕ) :
    fnirConfusion k p N thr =
      ∑ d ∈ Finset.Icc 1 thr, binomEqProb k p d * (1 - binomGtProb k halfProb d ^ (N - 1)) := by
  rfl

/-- Threshold-free upper bound `FNIR_i^∞ = FNIR_i(thr = k)` (`\label{fnir_i}`). -/
noncomputable def fnirConfusionInf (k : ℕ) (p : unitInterval) (N : ℕ) : ℝ :=
  fnirConfusion k p N k

theorem fnirConfusionInf_def (k : ℕ) (p : unitInterval) (N : ℕ) :
    fnirConfusionInf k p N = fnirConfusion k p N k := by
  rfl

/-- Open-world false positive identification rate `FPIR = 1 - P(D > thr; 1/2)^N` for an unenrolled
probe against `N` enrolled templates (`\label{fpir}`). -/
noncomputable def fpir (k N thr : ℕ) : ℝ :=
  1 - binomGtProb k halfProb thr ^ N

theorem fpir_def (k N thr : ℕ) :
    fpir k N thr = 1 - binomGtProb k halfProb thr ^ N := by
  rfl

/-- Probability `1 - (1 - FPIR)^{N⁻}` of at least one false positive identification across `N⁻`
independent unenrolled transactions (`\label{fpir_i}`). -/
noncomputable def unenrolledBatchErrorProb (k N Nminus thr : ℕ) : ℝ :=
  1 - (1 - fpir k N thr) ^ Nminus

theorem unenrolledBatchErrorProb_def (k N Nminus thr : ℕ) :
    unenrolledBatchErrorProb k N Nminus thr = 1 - (1 - fpir k N thr) ^ Nminus := by
  rfl

/-- Standard normal upper-tail inverse `f⁻¹(γ)` satisfying `P(Y > f⁻¹(γ)) = γ` for `Y ~ N(0, 1)`
and `0 < γ < 1`, defined via the canonical quantile of `gaussianReal 0 1` (`\label{fpir_i}`). -/
noncomputable def stdNormalUpperInv (γ : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - γ)

theorem stdNormalUpperInv_def (γ : ℝ) :
    stdNormalUpperInv γ = (gaussianReal 0 1).quantile (1 - γ) := by
  rfl

/-- Gaussian upper-bound threshold `(k : ℝ) / 2 - f⁻¹(γ / (N * N⁻)) * √((k : ℝ) / 4)` from
Eq. `\label{eq:FPIR_approx}`. -/
noncomputable def fpirNormalThresholdBound (γ : ℝ) (N Nminus k : ℕ) : ℝ :=
  (k : ℝ) / 2 - stdNormalUpperInv (γ / ((N : ℝ) * (Nminus : ℝ))) * Real.sqrt ((k : ℝ) / 4)

theorem fpirNormalThresholdBound_def (γ : ℝ) (N Nminus k : ℕ) :
    fpirNormalThresholdBound γ N Nminus k =
      (k : ℝ) / 2 -
        stdNormalUpperInv (γ / ((N : ℝ) * (Nminus : ℝ))) * Real.sqrt ((k : ℝ) / 4) := by
  rfl

/-- Minimal Hamming threshold `thr ∈ {0, ..., k}` satisfying `P(D > thr; p) ≤ β` in Eq.
`\label{eq:fnir_n}`, defaulting to `k` (where `P(D > k; p) = 0 ≤ β` for `0 ≤ β`). -/
noncomputable def fnirOptThreshold (β : ℝ) (p : unitInterval) (k : ℕ) : ℕ :=
  sInf {thr : ℕ | thr ≤ k ∧ binomGtProb k p thr ≤ β}

theorem fnirOptThreshold_def (β : ℝ) (p : unitInterval) (k : ℕ) :
    fnirOptThreshold β p k = sInf {thr : ℕ | thr ≤ k ∧ binomGtProb k p thr ≤ β} := by
  rfl

/-- Bounded search step corresponding to the `while` loop in Algorithm `\label{alg:search}`,
incrementing `k` up to `fuel` steps until `(fnirOptThreshold β p k : ℝ) < thr₁(k)`. -/
noncomputable def searchFrom (β γ : ℝ) (N Nminus : ℕ) (p : unitInterval) : ℕ → ℕ → ℕ × ℕ
  | 0, k => (k, fnirOptThreshold β p k)
  | fuel + 1, k =>
      let thr₀ := fnirOptThreshold β p k
      let thr₁ := fpirNormalThresholdBound γ N Nminus k
      if (thr₀ : ℝ) < thr₁ then (k, thr₀) else searchFrom β γ N Nminus p fuel (k + 1)

@[simp]
theorem searchFrom_zero (β γ : ℝ) (N Nminus : ℕ) (p : unitInterval) (k : ℕ) :
    searchFrom β γ N Nminus p 0 k = (k, fnirOptThreshold β p k) := by
  rfl

theorem searchFrom_succ (β γ : ℝ) (N Nminus : ℕ) (p : unitInterval) (fuel k : ℕ) :
    searchFrom β γ N Nminus p (fuel + 1) k =
      if (fnirOptThreshold β p k : ℝ) < fpirNormalThresholdBound γ N Nminus k then
        (k, fnirOptThreshold β p k)
      else
        searchFrom β γ N Nminus p fuel (k + 1) := by
  rfl

/-! ### Section 6: Empirical Cubic Regression Polynomials for Noise Scaling -/

/-- Empirical cubic fit `A(p) = 128 p³ - 40.2 p² + 22.4 p + 2.17` for the slope of `k` against
`log₂ N` at tolerance `α = 10⁻⁴` (`\label{getting-slope-coefficients-as-a-function-of-noise}`). -/
def slopePolyA (p : ℝ) : ℝ :=
  128 * p ^ 3 - (40.2 : ℝ) * p ^ 2 + (22.4 : ℝ) * p + (2.17 : ℝ)

theorem slopePolyA_def (p : ℝ) :
    slopePolyA p = 128 * p ^ 3 - (40.2 : ℝ) * p ^ 2 + (22.4 : ℝ) * p + (2.17 : ℝ) := by
  rfl

/-- Empirical cubic fit `B(p) = 580 p³ - 1.75 p² + 99.8 p + 12.1` for the intercept of `k` against
`log₂ N` at tolerance `α = 10⁻⁴` (`\label{getting-slope-coefficients-as-a-function-of-noise}`). -/
def interceptPolyB (p : ℝ) : ℝ :=
  580 * p ^ 3 - (1.75 : ℝ) * p ^ 2 + (99.8 : ℝ) * p + (12.1 : ℝ)

theorem interceptPolyB_def (p : ℝ) :
    interceptPolyB p = 580 * p ^ 3 - (1.75 : ℝ) * p ^ 2 + (99.8 : ℝ) * p + (12.1 : ℝ) := by
  rfl

end Papers.arxiv_2312_00019
