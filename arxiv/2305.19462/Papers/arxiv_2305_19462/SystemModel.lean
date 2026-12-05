module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Sardellitti, Glen Takahara, Fady
   Alajaji, "Optimized Constellation Design for Two User Binary Sensor Networks Using NOMA",
   arXiv:2305.19462 (v1), https://arxiv.org/abs/2305.19462. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# System Model, Constellations, and ML Decoding Regions

This module formalizes Section II and Section III-A
of Sardellitti, Takahara, and Alajaji, *Optimized Constellation Design for Two User Binary Sensor
Networks Using NOMA* (`arXiv:2305.19462v1`).

## Main declarations

* `qFunction`: the Gaussian tail function $Q(x) = \Pr(Z > x)$ for $Z \sim \mathcal{N}(0, 1)$,
  bridged to `TauCeti.Real.erfc` and `ProbabilityTheory.cdf`.
* `sensor1Symbol`, `sensor2Symbol`, `combinedSymbol`: BPSK and rotated-BPSK constellation
  points $c_{l,1} = \pm\sqrt{P_1}$, $c_{m,2}(\theta) = \pm\sqrt{P_2}e^{j\theta}$, and
  $a_{lm}(\theta) = c_{l,1} + c_{m,2}(\theta)$.
* `condSymbolProb`: conditional probabilities
  $p_{lm \mid i} = \Pr(X_1 = l, X_2 = m \mid X = i)$ for independent binary symmetric sensor
  channels with crossover probabilities $\epsilon_1, \epsilon_2$.
* `complexGaussianNoise`: bivariate circularly symmetric Gaussian noise $\mathcal{CN}(0, N_0)$
  on $\mathbb{C}$ with independent real and imaginary components of variance $N_0 / 2$.
* `condReceivedDensity`, `mlDecode`, `decisionRegion0`, `decisionRegion1`: maximum-likelihood
  decoding rule and partition $\mathbb{C} = \mathcal{D}_0(\theta) \sqcup \mathcal{D}_1(\theta)$.
* `mem_decisionRegion1_iff_tanh`: exact hyperbolic-tangent boundary characterization of
  $\mathcal{D}_1(\theta)$.

## Source correspondence

* `arXiv:2305.19462v1`, Section II, Eqs. (1)–(2).
* `arXiv:2305.19462v1`, Section III-A, Eq. (3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19462

open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Gaussian Q-Function -/

/-- The standard Gaussian tail function $Q(x) = \Pr(Z > x)$ for $Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def qFunction (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Ioi x)

/-- Definitional unfolding of `qFunction`. -/
theorem qFunction_def (x : ℝ) : qFunction x = (gaussianReal 0 1).real (Ioi x) := by
  unfold qFunction; rfl

/-- `qFunction` expressed via the complementary error function `TauCeti.Real.erfc`. -/
theorem qFunction_eq_erfc (x : ℝ) :
    qFunction x = TauCeti.Real.erfc (x / Real.sqrt 2) / 2 := by
  unfold qFunction
  simpa using TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero x

/-- `qFunction` expressed via the standard normal cumulative distribution function at `-x`. -/
theorem qFunction_eq_cdf_neg (x : ℝ) :
    qFunction x = cdf (gaussianReal 0 1) (-x) := by
  unfold qFunction
  simpa using TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero x

/-- `qFunction` expressed as `1 - Φ(x)`. -/
theorem qFunction_eq_one_sub_cdf (x : ℝ) :
    qFunction x = 1 - cdf (gaussianReal 0 1) x := by
  rw [qFunction_eq_cdf_neg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- `qFunction` as the improper upper-tail integral of the standard normal density. -/
theorem qFunction_eq_integral (x : ℝ) :
    qFunction x = ∫ t in Ioi x, gaussianPDFReal 0 1 t := by
  rw [qFunction_eq_cdf_neg]
  simpa using (TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero x).symm

/-- Symmetry identity $Q(-x) = 1 - Q(x)$. -/
theorem qFunction_neg (x : ℝ) : qFunction (-x) = 1 - qFunction x := by
  rw [qFunction_eq_cdf_neg, neg_neg, qFunction_eq_one_sub_cdf, sub_sub_cancel]

/-- Value at zero: $Q(0) = 1/2$. -/
@[simp]
theorem qFunction_zero : qFunction 0 = 1 / 2 := by
  rw [qFunction_eq_cdf_neg, neg_zero, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

/-- Derivative of $Q(x)$: $Q'(x) = -f_{\mathcal{N}}(x)$. -/
theorem hasDerivAt_qFunction (x : ℝ) :
    HasDerivAt qFunction (-gaussianPDFReal 0 1 x) x := by
  have hfun : qFunction = fun t ↦ 1 - cdf (gaussianReal 0 1) t := funext qFunction_eq_one_sub_cdf
  rw [hfun]
  convert (hasDerivAt_const x (1 : ℝ)).sub
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x) using 1
  simp

/-- $Q$ is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_qFunction : StrictAnti qFunction := by
  intro a b hab
  rw [qFunction_eq_one_sub_cdf, qFunction_eq_one_sub_cdf]
  linarith [TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab]

/-- Asymptotic limit $\lim_{x \to +\infty} Q(x) = 0$. -/
theorem tendsto_qFunction_atTop :
    Filter.Tendsto qFunction Filter.atTop (nhds 0) := by
  have hfun : qFunction = fun x ↦ TauCeti.Real.erfc (x / Real.sqrt 2) / 2 :=
    funext qFunction_eq_erfc
  rw [hfun]
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ x / Real.sqrt 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two) Filter.tendsto_id
  simpa using (TauCeti.Real.tendsto_erfc_atTop.comp hdiv).div_const 2

/-! ### Sensor Constellations and Channel Model -/

/-- Constellation point $c_{l,1} \in \{-\sqrt{P_1}, \sqrt{P_1}\}$ for sensor 1
($l \in \{0, 1\}$). -/
noncomputable def sensor1Symbol (P₁ : ℝ) (l : Bool) : ℂ :=
  if l then (Real.sqrt P₁ : ℂ) else -(Real.sqrt P₁ : ℂ)

/-- Definitional unfolding of `sensor1Symbol`. -/
theorem sensor1Symbol_def (P₁ : ℝ) (l : Bool) :
    sensor1Symbol P₁ l = if l then (Real.sqrt P₁ : ℂ) else -(Real.sqrt P₁ : ℂ) := by
  unfold sensor1Symbol; rfl

/-- Constellation point $c_{m,2}(\theta) \in \{-\sqrt{P_2}e^{j\theta}, \sqrt{P_2}e^{j\theta}\}$
for sensor 2 ($m \in \{0, 1\}$). -/
noncomputable def sensor2Symbol (P₂ θ : ℝ) (m : Bool) : ℂ :=
  if m then (Real.sqrt P₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  else -((Real.sqrt P₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `sensor2Symbol`. -/
theorem sensor2Symbol_def (P₂ θ : ℝ) (m : Bool) :
    sensor2Symbol P₂ θ m =
      if m then (Real.sqrt P₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      else -((Real.sqrt P₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold sensor2Symbol; rfl

/-- Superimposed combined constellation symbol $a_{lm}(\theta) = c_{l,1} + c_{m,2}(\theta)$. -/
noncomputable def combinedSymbol (P₁ P₂ θ : ℝ) (l m : Bool) : ℂ :=
  sensor1Symbol P₁ l + sensor2Symbol P₂ θ m

/-- Definitional unfolding of `combinedSymbol`. -/
theorem combinedSymbol_def (P₁ P₂ θ : ℝ) (l m : Bool) :
    combinedSymbol P₁ P₂ θ l m = sensor1Symbol P₁ l + sensor2Symbol P₂ θ m := by
  unfold combinedSymbol; rfl

@[simp]
theorem sensor1Symbol_false (P₁ : ℝ) : sensor1Symbol P₁ false = -(Real.sqrt P₁ : ℂ) := by
  unfold sensor1Symbol; rfl

@[simp]
theorem sensor1Symbol_true (P₁ : ℝ) : sensor1Symbol P₁ true = (Real.sqrt P₁ : ℂ) := by
  unfold sensor1Symbol; rfl

@[simp]
theorem sensor2Symbol_false (P₂ θ : ℝ) :
    sensor2Symbol P₂ θ false = -((Real.sqrt P₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold sensor2Symbol; rfl

@[simp]
theorem sensor2Symbol_true (P₂ θ : ℝ) :
    sensor2Symbol P₂ θ true = (Real.sqrt P₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  unfold sensor2Symbol; rfl

/-- Symmetry $a_{00}(\theta) = -a_{11}(\theta)$. -/
theorem combinedSymbol_false_false (P₁ P₂ θ : ℝ) :
    combinedSymbol P₁ P₂ θ false false = -combinedSymbol P₁ P₂ θ true true := by
  simp only [combinedSymbol, sensor1Symbol_false, sensor1Symbol_true,
    sensor2Symbol_false, sensor2Symbol_true]
  ring

/-- Symmetry $a_{10}(\theta) = -a_{01}(\theta)$. -/
theorem combinedSymbol_true_false (P₁ P₂ θ : ℝ) :
    combinedSymbol P₁ P₂ θ true false = -combinedSymbol P₁ P₂ θ false true := by
  simp only [combinedSymbol, sensor1Symbol_false, sensor1Symbol_true,
    sensor2Symbol_false, sensor2Symbol_true]
  ring

/-- Real part of $a_{11}(\theta)$ is $\sqrt{P_1} + \sqrt{P_2}\cos\theta$. -/
@[simp]
theorem combinedSymbol_true_true_re (P₁ P₂ θ : ℝ) :
    (combinedSymbol P₁ P₂ θ true true).re = Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ := by
  simp [combinedSymbol, Complex.exp_mul_I, ← Complex.ofReal_cos]

/-- Real part of $a_{01}(\theta)$ is $-\sqrt{P_1} + \sqrt{P_2}\cos\theta$. -/
@[simp]
theorem combinedSymbol_false_true_re (P₁ P₂ θ : ℝ) :
    (combinedSymbol P₁ P₂ θ false true).re = -Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ := by
  simp [combinedSymbol, Complex.exp_mul_I, ← Complex.ofReal_cos]

/-- Real part of $a_{10}(\theta)$ is $\sqrt{P_1} - \sqrt{P_2}\cos\theta$. -/
@[simp]
theorem combinedSymbol_true_false_re (P₁ P₂ θ : ℝ) :
    (combinedSymbol P₁ P₂ θ true false).re = Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ := by
  simp [combinedSymbol, Complex.exp_mul_I, ← Complex.ofReal_cos, sub_eq_add_neg]

/-- Real part of $a_{00}(\theta)$ is $-\sqrt{P_1} - \sqrt{P_2}\cos\theta$. -/
@[simp]
theorem combinedSymbol_false_false_re (P₁ P₂ θ : ℝ) :
    (combinedSymbol P₁ P₂ θ false false).re = -Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ := by
  simp [combinedSymbol, Complex.exp_mul_I, ← Complex.ofReal_cos, sub_eq_add_neg]

/-- Imaginary part of $a_{11}(\theta)$ is $\sqrt{P_2}\sin\theta$. -/
@[simp]
theorem combinedSymbol_true_true_im (P₁ P₂ θ : ℝ) :
    (combinedSymbol P₁ P₂ θ true true).im = Real.sqrt P₂ * Real.sin θ := by
  simp [combinedSymbol, Complex.exp_mul_I, ← Complex.ofReal_sin]

/-- Imaginary part of $a_{01}(\theta)$ is $\sqrt{P_2}\sin\theta$. -/
@[simp]
theorem combinedSymbol_false_true_im (P₁ P₂ θ : ℝ) :
    (combinedSymbol P₁ P₂ θ false true).im = Real.sqrt P₂ * Real.sin θ := by
  simp [combinedSymbol, Complex.exp_mul_I, ← Complex.ofReal_sin]

/-- Imaginary part of $a_{10}(\theta)$ is $-\sqrt{P_2}\sin\theta$. -/
@[simp]
theorem combinedSymbol_true_false_im (P₁ P₂ θ : ℝ) :
    (combinedSymbol P₁ P₂ θ true false).im = -(Real.sqrt P₂ * Real.sin θ) := by
  simp [combinedSymbol, Complex.exp_mul_I, ← Complex.ofReal_sin]

/-- Imaginary part of $a_{00}(\theta)$ is $-\sqrt{P_2}\sin\theta$. -/
@[simp]
theorem combinedSymbol_false_false_im (P₁ P₂ θ : ℝ) :
    (combinedSymbol P₁ P₂ θ false false).im = -(Real.sqrt P₂ * Real.sin θ) := by
  simp [combinedSymbol, Complex.exp_mul_I, ← Complex.ofReal_sin]

/-- Norm squared of $a_{11}(\theta)$ is $P_1 + P_2 + 2\sqrt{P_1 P_2}\cos\theta$. -/
theorem normSq_combinedSymbol_true_true {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (θ : ℝ) :
    Complex.normSq (combinedSymbol P₁ P₂ θ true true) =
      P₁ + P₂ + 2 * Real.sqrt (P₁ * P₂) * Real.cos θ := by
  have hre : (combinedSymbol P₁ P₂ θ true true).re = Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ :=
    combinedSymbol_true_true_re P₁ P₂ θ
  have him : (combinedSymbol P₁ P₂ θ true true).im = Real.sqrt P₂ * Real.sin θ :=
    combinedSymbol_true_true_im P₁ P₂ θ
  rw [Complex.normSq_apply, hre, him]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) * (Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) +
        (Real.sqrt P₂ * Real.sin θ) * (Real.sqrt P₂ * Real.sin θ)
      = Real.sqrt P₁ ^ 2 + Real.sqrt P₂ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          2 * (Real.sqrt P₁ * Real.sqrt P₂) * Real.cos θ := by ring
    _ = P₁ + P₂ + 2 * Real.sqrt (P₁ * P₂) * Real.cos θ := by
          rw [hsc, mul_one, Real.sq_sqrt hP₁, Real.sq_sqrt hP₂, ← Real.sqrt_mul hP₁]

/-- Norm squared of $a_{01}(\theta)$ is $P_1 + P_2 - 2\sqrt{P_1 P_2}\cos\theta$. -/
theorem normSq_combinedSymbol_false_true {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (θ : ℝ) :
    Complex.normSq (combinedSymbol P₁ P₂ θ false true) =
      P₁ + P₂ - 2 * Real.sqrt (P₁ * P₂) * Real.cos θ := by
  have hre : (combinedSymbol P₁ P₂ θ false true).re = -Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ :=
    combinedSymbol_false_true_re P₁ P₂ θ
  have him : (combinedSymbol P₁ P₂ θ false true).im = Real.sqrt P₂ * Real.sin θ :=
    combinedSymbol_false_true_im P₁ P₂ θ
  rw [Complex.normSq_apply, hre, him]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (-Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) * (-Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) +
        (Real.sqrt P₂ * Real.sin θ) * (Real.sqrt P₂ * Real.sin θ)
      = Real.sqrt P₁ ^ 2 + Real.sqrt P₂ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          2 * (Real.sqrt P₁ * Real.sqrt P₂) * Real.cos θ := by ring
    _ = P₁ + P₂ - 2 * Real.sqrt (P₁ * P₂) * Real.cos θ := by
          rw [hsc, mul_one, Real.sq_sqrt hP₁, Real.sq_sqrt hP₂, ← Real.sqrt_mul hP₁]

/-- Conditional probability $p_{lm \mid i} = \Pr(X_1 = l, X_2 = m \mid X = i)$ for independent
memoryless BSC sensors with crossover probabilities $\epsilon_1, \epsilon_2$. -/
def condSymbolProb (ε₁ ε₂ : ℝ) (l m i : Bool) : ℝ :=
  (if l == i then 1 - ε₁ else ε₁) * (if m == i then 1 - ε₂ else ε₂)

/-- Definitional unfolding of `condSymbolProb`. -/
theorem condSymbolProb_def (ε₁ ε₂ : ℝ) (l m i : Bool) :
    condSymbolProb ε₁ ε₂ l m i =
      (if l == i then 1 - ε₁ else ε₁) * (if m == i then 1 - ε₂ else ε₂) := by
  unfold condSymbolProb; rfl

@[simp]
theorem condSymbolProb_true_true_true (ε₁ ε₂ : ℝ) :
    condSymbolProb ε₁ ε₂ true true true = (1 - ε₁) * (1 - ε₂) := by
  unfold condSymbolProb; rfl

@[simp]
theorem condSymbolProb_false_false_true (ε₁ ε₂ : ℝ) :
    condSymbolProb ε₁ ε₂ false false true = ε₁ * ε₂ := by
  unfold condSymbolProb; rfl

@[simp]
theorem condSymbolProb_true_false_true (ε₁ ε₂ : ℝ) :
    condSymbolProb ε₁ ε₂ true false true = (1 - ε₁) * ε₂ := by
  unfold condSymbolProb; rfl

@[simp]
theorem condSymbolProb_false_true_true (ε₁ ε₂ : ℝ) :
    condSymbolProb ε₁ ε₂ false true true = ε₁ * (1 - ε₂) := by
  unfold condSymbolProb; rfl

/-- Bit-flip symmetry $p_{(!l)(!m) \mid (!i)} = p_{lm \mid i}$. -/
theorem condSymbolProb_not (ε₁ ε₂ : ℝ) (l m i : Bool) :
    condSymbolProb ε₁ ε₂ (!l) (!m) (!i) = condSymbolProb ε₁ ε₂ l m i := by
  cases l <;> cases m <;> cases i <;> simp [condSymbolProb]

/-- Sum of $p_{lm \mid i}$ over $(l, m) \in \{0, 1\}^2$ equals $1$. -/
theorem sum_condSymbolProb (ε₁ ε₂ : ℝ) (i : Bool) :
    ∑ l : Bool, ∑ m : Bool, condSymbolProb ε₁ ε₂ l m i = 1 := by
  cases i <;> simp [condSymbolProb] <;> ring

/-- Difference $p_{11 \mid 1} - p_{11 \mid 0} = 1 - \epsilon_1 - \epsilon_2$. -/
theorem condSymbolProb_true_true_sub (ε₁ ε₂ : ℝ) :
    condSymbolProb ε₁ ε₂ true true true - condSymbolProb ε₁ ε₂ true true false =
      1 - ε₁ - ε₂ := by
  simp [condSymbolProb]; ring

/-- Difference $p_{10 \mid 1} - p_{10 \mid 0} = \epsilon_2 - \epsilon_1$. -/
theorem condSymbolProb_true_false_sub (ε₁ ε₂ : ℝ) :
    condSymbolProb ε₁ ε₂ true false true - condSymbolProb ε₁ ε₂ true false false =
      ε₂ - ε₁ := by
  simp [condSymbolProb]; ring

/-! ### Complex Gaussian Noise and ML Decoding Regions -/

/-- Half-noise variance $N_0 / 2$ coerced to `ℝ≥0`. -/
noncomputable def halfNoiseVar (N₀ : ℝ) : ℝ≥0 :=
  Real.toNNReal (N₀ / 2)

/-- Definitional unfolding of `halfNoiseVar`. -/
theorem halfNoiseVar_def (N₀ : ℝ) : halfNoiseVar N₀ = Real.toNNReal (N₀ / 2) := by
  unfold halfNoiseVar; rfl

theorem coe_halfNoiseVar {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    (halfNoiseVar N₀ : ℝ) = N₀ / 2 :=
  Real.coe_toNNReal _ (div_nonneg hN₀ zero_le_two)

theorem halfNoiseVar_ne_zero {N₀ : ℝ} (hN₀ : 0 < N₀) :
    halfNoiseVar N₀ ≠ 0 := by
  intro h
  have hcoe : (halfNoiseVar N₀ : ℝ) = 0 := by simp [h]
  rw [coe_halfNoiseVar hN₀.le] at hcoe
  linarith

/-- Circularly symmetric complex Gaussian noise $\mathcal{CN}(0, N_0)$ on $\mathbb{C}$ with
independent zero-mean real and imaginary components of variance $N_0 / 2$. -/
noncomputable def complexGaussianNoise (N₀ : ℝ) : Measure ℂ :=
  ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀))).map
    (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ))

/-- Definitional unfolding of `complexGaussianNoise`. -/
theorem complexGaussianNoise_def (N₀ : ℝ) :
    complexGaussianNoise N₀ =
      ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀))).map
        (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
  unfold complexGaussianNoise; rfl

/-- Conditional probability density $f(R = r \mid X = i)$ for received signal $r \in \mathbb{C}$. -/
noncomputable def condReceivedDensity (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (i : Bool) (r : ℂ) : ℝ :=
  (Real.pi * N₀)⁻¹ *
    ∑ l : Bool, ∑ m : Bool,
      condSymbolProb ε₁ ε₂ l m i *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ l m) / N₀)

/-- Definitional unfolding of `condReceivedDensity`. -/
theorem condReceivedDensity_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (i : Bool) (r : ℂ) :
    condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i r =
      (Real.pi * N₀)⁻¹ *
        ∑ l : Bool, ∑ m : Bool,
          condSymbolProb ε₁ ε₂ l m i *
            Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ l m) / N₀) := by
  unfold condReceivedDensity; rfl

/-- Maximum-likelihood (ML) decision rule
$\hat{x}(r) = \arg\max_{i \in \{0, 1\}} f(R = r \mid X = i)$, breaking ties in favor of `false`. -/
noncomputable def mlDecode (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (r : ℂ) : Bool :=
  decide (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r <
    condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r)

/-- Definitional unfolding of `mlDecode`. -/
theorem mlDecode_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (r : ℂ) :
    mlDecode ε₁ ε₂ P₁ P₂ N₀ θ r =
      decide (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r <
        condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r) := by
  unfold mlDecode; rfl

/-- ML decoding region $\mathcal{D}_0(\theta) = \{r \in \mathbb{C} \mid \hat{x}(r) = 0\}$. -/
def decisionRegion0 (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) : Set ℂ :=
  {r : ℂ | mlDecode ε₁ ε₂ P₁ P₂ N₀ θ r = false}

/-- Definitional unfolding of `decisionRegion0`. -/
theorem decisionRegion0_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    decisionRegion0 ε₁ ε₂ P₁ P₂ N₀ θ =
      {r : ℂ | mlDecode ε₁ ε₂ P₁ P₂ N₀ θ r = false} := by
  unfold decisionRegion0; rfl

/-- ML decoding region $\mathcal{D}_1(\theta) = \{r \in \mathbb{C} \mid \hat{x}(r) = 1\}$. -/
def decisionRegion1 (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) : Set ℂ :=
  {r : ℂ | mlDecode ε₁ ε₂ P₁ P₂ N₀ θ r = true}

/-- Definitional unfolding of `decisionRegion1`. -/
theorem decisionRegion1_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ =
      {r : ℂ | mlDecode ε₁ ε₂ P₁ P₂ N₀ θ r = true} := by
  unfold decisionRegion1; rfl

theorem compl_decisionRegion1 (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    (decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ)ᶜ = decisionRegion0 ε₁ ε₂ P₁ P₂ N₀ θ := by
  ext r
  simp [decisionRegion0, decisionRegion1]

/-- Normalized projection $A(r) = \frac{2\mathrm{Re}(r c_{1,1}^*)}{N_0}$. -/
noncomputable def projA (P₁ N₀ : ℝ) (r : ℂ) : ℝ :=
  2 * (r * starRingEnd ℂ (sensor1Symbol P₁ true)).re / N₀

/-- Definitional unfolding of `projA`. -/
theorem projA_def (P₁ N₀ : ℝ) (r : ℂ) :
    projA P₁ N₀ r = 2 * (r * starRingEnd ℂ (sensor1Symbol P₁ true)).re / N₀ := by
  unfold projA; rfl

/-- Normalized projection $B(r, \theta) = \frac{2\mathrm{Re}(r c_{1,2}(\theta)^*)}{N_0}$. -/
noncomputable def projB (P₂ N₀ θ : ℝ) (r : ℂ) : ℝ :=
  2 * (r * starRingEnd ℂ (sensor2Symbol P₂ θ true)).re / N₀

/-- Definitional unfolding of `projB`. -/
theorem projB_def (P₂ N₀ θ : ℝ) (r : ℂ) :
    projB P₂ N₀ θ r = 2 * (r * starRingEnd ℂ (sensor2Symbol P₂ θ true)).re / N₀ := by
  unfold projB; rfl

/-- Weight $K_0(\theta) = (\epsilon_2 - \epsilon_1)\exp(-|a_{01}(\theta)|^2 / N_0)$. -/
noncomputable def weightK0 (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) : ℝ :=
  (ε₂ - ε₁) * Real.exp (-Complex.normSq (combinedSymbol P₁ P₂ θ false true) / N₀)

/-- Definitional unfolding of `weightK0`. -/
theorem weightK0_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    weightK0 ε₁ ε₂ P₁ P₂ N₀ θ =
      (ε₂ - ε₁) * Real.exp (-Complex.normSq (combinedSymbol P₁ P₂ θ false true) / N₀) := by
  unfold weightK0; rfl

/-- Weight $K_1(\theta) = (1 - \epsilon_1 - \epsilon_2)\exp(-|a_{11}(\theta)|^2 / N_0)$. -/
noncomputable def weightK1 (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) : ℝ :=
  (1 - ε₁ - ε₂) * Real.exp (-Complex.normSq (combinedSymbol P₁ P₂ θ true true) / N₀)

/-- Definitional unfolding of `weightK1`. -/
theorem weightK1_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    weightK1 ε₁ ε₂ P₁ P₂ N₀ θ =
      (1 - ε₁ - ε₂) * Real.exp (-Complex.normSq (combinedSymbol P₁ P₂ θ true true) / N₀) := by
  unfold weightK1; rfl

theorem weightK0_pos {ε₁ ε₂ P₁ P₂ N₀ : ℝ} (hε₁₂ : ε₁ < ε₂) (θ : ℝ) :
    0 < weightK0 ε₁ ε₂ P₁ P₂ N₀ θ :=
  mul_pos (sub_pos.mpr hε₁₂) (Real.exp_pos _)

theorem weightK1_pos {ε₁ ε₂ P₁ P₂ N₀ : ℝ} (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (θ : ℝ) :
    0 < weightK1 ε₁ ε₂ P₁ P₂ N₀ θ := by
  have h1 : 0 < 1 - ε₁ - ε₂ := by linarith
  exact mul_pos h1 (Real.exp_pos _)

private lemma normSq_sub_diff (r a : ℂ) (N₀ : ℝ) :
    Real.exp (-Complex.normSq (r - a) / N₀) - Real.exp (-Complex.normSq (r + a) / N₀) =
      Real.exp (-Complex.normSq r / N₀) * Real.exp (-Complex.normSq a / N₀) *
        (2 * Real.sinh (2 * (r * starRingEnd ℂ a).re / N₀)) := by
  have hsub : Complex.normSq (r - a) =
      Complex.normSq r + Complex.normSq a - 2 * (r * starRingEnd ℂ a).re := by
    rw [sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg, map_neg, mul_neg, Complex.neg_re]
    ring
  have hadd : Complex.normSq (r + a) =
      Complex.normSq r + Complex.normSq a + 2 * (r * starRingEnd ℂ a).re := by
    rw [Complex.normSq_add]
  set x := 2 * (r * starRingEnd ℂ a).re / N₀
  have he1 : -Complex.normSq (r - a) / N₀ =
      (-Complex.normSq r / N₀) + (-Complex.normSq a / N₀) + x := by
    rw [hsub]; simp only [x]; ring
  have he2 : -Complex.normSq (r + a) / N₀ =
      (-Complex.normSq r / N₀) + (-Complex.normSq a / N₀) + (-x) := by
    rw [hadd]; simp only [x]; ring
  rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

/-- Equation (3) of `arXiv:2305.19462v1`: exact hyperbolic-tangent characterization of the
ML decoding region $\mathcal{D}_1(\theta)$. -/
theorem mem_decisionRegion1_iff_tanh {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hN₀ : 0 < N₀)
    (θ : ℝ) (r : ℂ) :
    r ∈ decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ ↔
      Real.tanh (projA P₁ N₀ r) >
        Real.tanh (projB P₂ N₀ θ r) *
          ((weightK0 ε₁ ε₂ P₁ P₂ N₀ θ - weightK1 ε₁ ε₂ P₁ P₂ N₀ θ) /
            (weightK0 ε₁ ε₂ P₁ P₂ N₀ θ + weightK1 ε₁ ε₂ P₁ P₂ N₀ θ)) := by
  rw [decisionRegion1, Set.mem_ofPred_eq, mlDecode, decide_eq_true_iff]
  simp only [condReceivedDensity]
  have hpiN : 0 < (Real.pi * N₀)⁻¹ := inv_pos.mpr (mul_pos Real.pi_pos hN₀)
  rw [mul_lt_mul_iff_right₀ hpiN, ← sub_pos]
  set a₁₁ := combinedSymbol P₁ P₂ θ true true
  set a₀₁ := combinedSymbol P₁ P₂ θ false true
  have ha₀₀ : combinedSymbol P₁ P₂ θ false false = -a₁₁ := combinedSymbol_false_false P₁ P₂ θ
  have ha₁₀ : combinedSymbol P₁ P₂ θ true false = -a₀₁ := combinedSymbol_true_false P₁ P₂ θ
  have hdiff :
      (∑ l : Bool, ∑ m : Bool,
        condSymbolProb ε₁ ε₂ l m true *
          Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ l m) / N₀)) -
      (∑ l : Bool, ∑ m : Bool,
        condSymbolProb ε₁ ε₂ l m false *
          Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ l m) / N₀)) =
      2 * Real.exp (-Complex.normSq r / N₀) *
        (weightK1 ε₁ ε₂ P₁ P₂ N₀ θ * Real.sinh (projA P₁ N₀ r + projB P₂ N₀ θ r) -
          weightK0 ε₁ ε₂ P₁ P₂ N₀ θ * Real.sinh (-projA P₁ N₀ r + projB P₂ N₀ θ r)) := by
    simp only [Fintype.sum_bool, ha₀₀, ha₁₀, sub_neg_eq_add]
    have hp11 := condSymbolProb_true_true_sub ε₁ ε₂
    have hp10 := condSymbolProb_true_false_sub ε₁ ε₂
    have hp00 : condSymbolProb ε₁ ε₂ false false true - condSymbolProb ε₁ ε₂ false false false =
        -(1 - ε₁ - ε₂) := by simp [condSymbolProb]; ring
    have hp01 : condSymbolProb ε₁ ε₂ false true true - condSymbolProb ε₁ ε₂ false true false =
        -(ε₂ - ε₁) := by simp [condSymbolProb]; ring
    have h11 := normSq_sub_diff r a₁₁ N₀
    have h01 := normSq_sub_diff r a₀₁ N₀
    have harg11 : 2 * (r * starRingEnd ℂ a₁₁).re / N₀ = projA P₁ N₀ r + projB P₂ N₀ θ r := by
      simp only [a₁₁, combinedSymbol, projA, projB, map_add, mul_add, Complex.add_re]
      ring
    have harg01 : 2 * (r * starRingEnd ℂ a₀₁).re / N₀ = -projA P₁ N₀ r + projB P₂ N₀ θ r := by
      have hc : combinedSymbol P₁ P₂ θ false true =
          -sensor1Symbol P₁ true + sensor2Symbol P₂ θ true := by
        simp [combinedSymbol]
      simp only [a₀₁, hc, projA, projB, map_add, map_neg, mul_add, mul_neg,
        Complex.add_re, Complex.neg_re]
      ring
    rw [harg11] at h11
    rw [harg01] at h01
    calc
      (condSymbolProb ε₁ ε₂ true true true * Real.exp (-Complex.normSq (r - a₁₁) / N₀) +
        condSymbolProb ε₁ ε₂ true false true * Real.exp (-Complex.normSq (r + a₀₁) / N₀) +
        (condSymbolProb ε₁ ε₂ false true true * Real.exp (-Complex.normSq (r - a₀₁) / N₀) +
          condSymbolProb ε₁ ε₂ false false true * Real.exp (-Complex.normSq (r + a₁₁) / N₀))) -
      (condSymbolProb ε₁ ε₂ true true false * Real.exp (-Complex.normSq (r - a₁₁) / N₀) +
        condSymbolProb ε₁ ε₂ true false false * Real.exp (-Complex.normSq (r + a₀₁) / N₀) +
        (condSymbolProb ε₁ ε₂ false true false * Real.exp (-Complex.normSq (r - a₀₁) / N₀) +
          condSymbolProb ε₁ ε₂ false false false * Real.exp (-Complex.normSq (r + a₁₁) / N₀)))
        = (condSymbolProb ε₁ ε₂ true true true - condSymbolProb ε₁ ε₂ true true false) *
            (Real.exp (-Complex.normSq (r - a₁₁) / N₀) -
              Real.exp (-Complex.normSq (r + a₁₁) / N₀)) -
          (condSymbolProb ε₁ ε₂ true false true - condSymbolProb ε₁ ε₂ true false false) *
            (Real.exp (-Complex.normSq (r - a₀₁) / N₀) -
              Real.exp (-Complex.normSq (r + a₀₁) / N₀)) := by
            calc
              _ = (condSymbolProb ε₁ ε₂ true true true - condSymbolProb ε₁ ε₂ true true false) *
                    Real.exp (-Complex.normSq (r - a₁₁) / N₀) +
                  (condSymbolProb ε₁ ε₂ false false true -
                    condSymbolProb ε₁ ε₂ false false false) *
                    Real.exp (-Complex.normSq (r + a₁₁) / N₀) +
                  (condSymbolProb ε₁ ε₂ true false true -
                    condSymbolProb ε₁ ε₂ true false false) *
                    Real.exp (-Complex.normSq (r + a₀₁) / N₀) +
                  (condSymbolProb ε₁ ε₂ false true true -
                    condSymbolProb ε₁ ε₂ false true false) *
                    Real.exp (-Complex.normSq (r - a₀₁) / N₀) := by ring
              _ = _ := by rw [hp11, hp00, hp10, hp01]; ring
      _ = (1 - ε₁ - ε₂) * (Real.exp (-Complex.normSq r / N₀) * Real.exp (-Complex.normSq a₁₁ / N₀) *
            (2 * Real.sinh (projA P₁ N₀ r + projB P₂ N₀ θ r))) -
          (ε₂ - ε₁) * (Real.exp (-Complex.normSq r / N₀) * Real.exp (-Complex.normSq a₀₁ / N₀) *
            (2 * Real.sinh (-projA P₁ N₀ r + projB P₂ N₀ θ r))) := by
            rw [hp11, hp10, h11, h01]
      _ = 2 * Real.exp (-Complex.normSq r / N₀) *
            (weightK1 ε₁ ε₂ P₁ P₂ N₀ θ * Real.sinh (projA P₁ N₀ r + projB P₂ N₀ θ r) -
              weightK0 ε₁ ε₂ P₁ P₂ N₀ θ * Real.sinh (-projA P₁ N₀ r + projB P₂ N₀ θ r)) := by
            simp only [weightK0, weightK1, a₀₁, a₁₁]
            ring
  rw [hdiff]
  have hpos_pre : 0 < 2 * Real.exp (-Complex.normSq r / N₀) :=
    mul_pos two_pos (Real.exp_pos _)
  rw [mul_pos_iff_of_pos_left hpos_pre]
  set A := projA P₁ N₀ r
  set B := projB P₂ N₀ θ r
  set K₀ := weightK0 ε₁ ε₂ P₁ P₂ N₀ θ
  set K₁ := weightK1 ε₁ ε₂ P₁ P₂ N₀ θ
  have hK₀ : 0 < K₀ := weightK0_pos hε₁₂ θ
  have hK₁ : 0 < K₁ := weightK1_pos hε₁₂ hε₂ θ
  have hKsum : 0 < K₀ + K₁ := add_pos hK₀ hK₁
  have hcA : 0 < Real.cosh A := Real.cosh_pos A
  have hcB : 0 < Real.cosh B := Real.cosh_pos B
  have hsinh_expand :
      K₁ * Real.sinh (A + B) - K₀ * Real.sinh (-A + B) =
        Real.cosh A * Real.cosh B * (K₀ + K₁) *
          (Real.tanh A - Real.tanh B * ((K₀ - K₁) / (K₀ + K₁))) := by
    rw [Real.sinh_add, Real.sinh_add, Real.sinh_neg, Real.cosh_neg,
      Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp [hcA.ne', hcB.ne', hKsum.ne']
    ring
  rw [hsinh_expand, gt_iff_lt,
    mul_pos_iff_of_pos_left (mul_pos (mul_pos hcA hcB) hKsum), sub_pos]

end Papers.arxiv_2305_19462
