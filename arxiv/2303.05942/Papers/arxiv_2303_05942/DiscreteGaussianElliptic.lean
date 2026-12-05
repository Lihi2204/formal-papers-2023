module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_05942.InfiniteProducts
public import Papers.arxiv_2303_05942.ModularIdentities
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
import TauCeti.Probability.Distributions.DiscreteGaussian.Moments
import TauCeti.Probability.Distributions.DiscreteGaussian.Transforms
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Discrete Gaussian Theta Distributions, Elliptic Integral Parametrization, and Singular Moduli

Formalization of the discrete Gaussian $\theta_2$- and $\theta_3$-distributions on $\mathbb{Z}$,
their means, the strictly decreasing bijection $k \mapsto K(\sqrt{1 - k^2}) / K(k)$ from $(0, 1)$
onto $(0, \infty)$, Jacobi's elliptic-integral normalizations of $\theta_2(0, e^{-\pi c})$ and
$\theta_3(0, e^{-\pi c})$, the elliptic-integral and Lambert-series variance formulas, and closed
forms at the singular values $r = 1, 2, 4$ via $\alpha(r)$, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.05942».discreteGaussianTheta2Measure`, `discreteGaussianTheta3Measure`,
  `integral_discreteGaussianTheta2Measure`, `integral_discreteGaussianTheta3Measure`.
* `Papers.«arxiv-2303.05942».ellipticRatio`, `strictAntiOn_ellipticRatio`,
  `existsUnique_ellipticRatio_eq`, `ellipticModulusOfLattice`.
* `Papers.«arxiv-2303.05942».theta3Real_pow_four_eq`, `theta3Real_ellipticRatio`,
  `theta2Real_ellipticRatio`, `discreteGaussianTheta3Measure_singleton_elliptic`,
  `discreteGaussianTheta2Measure_singleton_elliptic`.
* `Papers.«arxiv-2303.05942».variance_discreteGaussianTheta2Measure_elliptic`,
  `variance_discreteGaussianTheta3Measure_elliptic`,
  `variance_discreteGaussianTheta2Measure_lambert`,
  `variance_discreteGaussianTheta3Measure_lambert`.
* `Papers.«arxiv-2303.05942».singularModulus`, `ellipticAlpha`, `ellipticAlpha_one`,
  `ellipticAlpha_two`, `ellipticAlpha_four`, `variance_discreteGaussianTheta3Measure_one`,
  `variance_discreteGaussianTheta2Measure_one`, `variance_discreteGaussianTheta2Measure_two`,
  `variance_discreteGaussianTheta3Measure_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 7.1,
lines 887–1055 and 1100–1159, and Appendix Tables 1–3, lines 1726–1909, rows $r = 1, 2, 4$).
-/

public section
noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set
open scoped Real NNReal

namespace Papers.arxiv_2303_05942

/-! ### 1. Discrete Gaussian Theta Distributions and Means -/

/-- Discrete Gaussian $\theta_2$-distribution on $\mathbb{Z}$ with lattice parameter $\tau = i c$,
realized via `TauCeti.Probability.discreteGaussianMeasure` with center $-1/2$. -/
def discreteGaussianTheta2Measure (c : ℝ) : Measure ℤ :=
  TauCeti.Probability.discreteGaussianMeasure (-1 / 2) (1 / Real.sqrt (2 * Real.pi * c))
/-- Unapplied definitional unfolding of `discreteGaussianTheta2Measure`. -/
theorem discreteGaussianTheta2Measure_def : discreteGaussianTheta2Measure = fun c : ℝ ↦
    TauCeti.Probability.discreteGaussianMeasure (-1 / 2) (1 / Real.sqrt (2 * Real.pi * c)) := by
  rfl
/-- Evaluation of `discreteGaussianTheta2Measure c`. -/
@[simp] theorem discreteGaussianTheta2Measure_apply (c : ℝ) : discreteGaussianTheta2Measure c =
    TauCeti.Probability.discreteGaussianMeasure (-1 / 2) (1 / Real.sqrt (2 * Real.pi * c)) := by
  rfl

/-- Discrete Gaussian $\theta_3$-distribution on $\mathbb{Z}$ with lattice parameter $\tau = i c$,
realized via `TauCeti.Probability.discreteGaussianMeasure` with center $0$. -/
def discreteGaussianTheta3Measure (c : ℝ) : Measure ℤ :=
  TauCeti.Probability.discreteGaussianMeasure 0 (1 / Real.sqrt (2 * Real.pi * c))
/-- Unapplied definitional unfolding of `discreteGaussianTheta3Measure`. -/
theorem discreteGaussianTheta3Measure_def : discreteGaussianTheta3Measure = fun c : ℝ ↦
    TauCeti.Probability.discreteGaussianMeasure 0 (1 / Real.sqrt (2 * Real.pi * c)) := by rfl
/-- Evaluation of `discreteGaussianTheta3Measure c`. -/
@[simp] theorem discreteGaussianTheta3Measure_apply (c : ℝ) : discreteGaussianTheta3Measure c =
    TauCeti.Probability.discreteGaussianMeasure 0 (1 / Real.sqrt (2 * Real.pi * c)) := by rfl

private lemma thetaWidth_pos {c : ℝ} (hc : 0 < c) :
    0 < 1 / Real.sqrt (2 * Real.pi * c) := by positivity

/-- For $c > 0$, `discreteGaussianTheta2Measure c` is a probability measure on $\mathbb{Z}$. -/
theorem isProbabilityMeasure_discreteGaussianTheta2Measure {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (discreteGaussianTheta2Measure c) :=
  discreteGaussianTheta2Measure_apply c ▸
    TauCeti.Probability.isProbabilityMeasure_discreteGaussianMeasure _ (thetaWidth_pos hc)

/-- For $c > 0$, `discreteGaussianTheta3Measure c` is a probability measure on $\mathbb{Z}$. -/
theorem isProbabilityMeasure_discreteGaussianTheta3Measure {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (discreteGaussianTheta3Measure c) :=
  discreteGaussianTheta3Measure_apply c ▸
    TauCeti.Probability.isProbabilityMeasure_discreteGaussianMeasure _ (thetaWidth_pos hc)

/-- Point mass of `discreteGaussianTheta2Measure c` for $c > 0$. -/
theorem discreteGaussianTheta2Measure_singleton {c : ℝ} (hc : 0 < c) (n : ℤ) :
    (discreteGaussianTheta2Measure c).real {n} =
      Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2) / theta2Real c := by
  rw [discreteGaussianTheta2Measure_apply,
    TauCeti.Probability.discreteGaussianMeasure_real_singleton _ (thetaWidth_pos hc) n,
    TauCeti.Probability.discreteGaussianWeightReal_def, ← theta2Real_eq_gaussianLatticeSum hc]
  congr 2; rw [div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * c)]
  field_simp [Real.pi_ne_zero, hc.ne']; ring

/-- Point mass of `discreteGaussianTheta3Measure c` for $c > 0$. -/
theorem discreteGaussianTheta3Measure_singleton {c : ℝ} (hc : 0 < c) (n : ℤ) :
    (discreteGaussianTheta3Measure c).real {n} =
      Real.exp (-c * Real.pi * (n : ℝ) ^ 2) / theta3Real c := by
  rw [discreteGaussianTheta3Measure_apply,
    TauCeti.Probability.discreteGaussianMeasure_real_singleton _ (thetaWidth_pos hc) n,
    TauCeti.Probability.discreteGaussianWeightReal_def, ← theta3Real_eq_gaussianLatticeSum hc]
  congr 2; rw [div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * c)]
  field_simp [Real.pi_ne_zero, hc.ne']; ring

/-- For $c > 0$, the expectation of `discreteGaussianTheta2Measure c` is $-1/2$. -/
theorem integral_discreteGaussianTheta2Measure {c : ℝ} (hc : 0 < c) :
    ∫ n : ℤ, (n : ℝ) ∂discreteGaussianTheta2Measure c = -1 / 2 := by
  rw [discreteGaussianTheta2Measure_apply]
  exact TauCeti.Probability.integral_intCast_discreteGaussianMeasure_of_two_mul_eq_intCast
    (-1 / 2) (thetaWidth_pos hc) (m := -1) (by norm_num)

/-- For $c > 0$, the expectation of `discreteGaussianTheta3Measure c` is $0$. -/
theorem integral_discreteGaussianTheta3Measure {c : ℝ} (hc : 0 < c) :
    ∫ n : ℤ, (n : ℝ) ∂discreteGaussianTheta3Measure c = 0 := by
  rw [discreteGaussianTheta3Measure_apply]
  exact TauCeti.Probability.integral_intCast_discreteGaussianMeasure_of_two_mul_eq_intCast
    0 (thetaWidth_pos hc) (m := 0) (by norm_num)

/-! ### 2. Elliptic Modulus Ratio Bijection -/

/-- Complementary-to-direct complete elliptic integral ratio $f(k) = K(\sqrt{1 - k^2}) / K(k)$. -/
def ellipticRatio (k : ℝ) : ℝ :=
  TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) / TauCeti.Real.legendreK k
/-- Unapplied definitional unfolding of `ellipticRatio`. -/
theorem ellipticRatio_def : ellipticRatio = fun k : ℝ ↦
    TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) / TauCeti.Real.legendreK k := by rfl
/-- Evaluation of `ellipticRatio k`. -/
@[simp] theorem ellipticRatio_apply (k : ℝ) : ellipticRatio k =
    TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) / TauCeti.Real.legendreK k := by rfl

/-- For $k \in (0, 1)$, `ellipticRatio k > 0`. -/
theorem ellipticRatio_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : 0 < ellipticRatio k := by
  have hk'_sq : Real.sqrt (1 - k ^ 2) ^ 2 < 1 := by rw [Real.sq_sqrt (by nlinarith)]; nlinarith
  rw [ellipticRatio_apply]
  exact div_pos (TauCeti.Real.legendreK_pos hk'_sq) (TauCeti.Real.legendreK_pos (by nlinarith))

/-- Derivative of $k \mapsto K(\sqrt{1 - k^2}) / K(k)$ on $(0, 1)$ via Legendre's relation. -/
theorem hasDerivAt_ellipticRatio {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt ellipticRatio
      (-Real.pi / (2 * k * (1 - k ^ 2) * TauCeti.Real.legendreK k ^ 2)) k := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have h1mk2 : 0 < 1 - k ^ 2 := by linarith
  set k' : ℝ := Real.sqrt (1 - k ^ 2); have hk'_pos : 0 < k' := Real.sqrt_pos.mpr h1mk2
  have hk'_sq_eq : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1mk2.le
  have hk'_sq : k' ^ 2 < 1 := by rw [hk'_sq_eq]; nlinarith
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk_sq
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-(2 * k) / (2 * k')) k :=
    ((hasDerivAt_pow 2 k).const_sub 1 |>.congr_deriv (by ring)).sqrt h1mk2.ne'
  have hd_num : HasDerivAt (fun x : ℝ ↦ TauCeti.Real.legendreK (Real.sqrt (1 - x ^ 2)))
      (((TauCeti.Real.legendreEc k' - (1 - k' ^ 2) * TauCeti.Real.legendreK k') /
        (k' * (1 - k' ^ 2))) * (-(2 * k) / (2 * k'))) k :=
    (TauCeti.Real.hasDerivAt_legendreK hk'_sq).comp k hd_sqrt
  rw [ellipticRatio_def]
  refine (hd_num.div (TauCeti.Real.hasDerivAt_legendreK hk_sq) hK_pos.ne').congr_deriv ?_
  have hnum_simp :
      ((TauCeti.Real.legendreEc k' - (1 - k' ^ 2) * TauCeti.Real.legendreK k') /
        (k' * (1 - k' ^ 2))) * (-(2 * k) / (2 * k')) =
      -(TauCeti.Real.legendreEc k' - k ^ 2 * TauCeti.Real.legendreK k') / (k * (1 - k ^ 2)) := by
    rw [show 1 - k' ^ 2 = k ^ 2 by linarith [hk'_sq_eq]]
    field_simp [hk0.ne', hk'_pos.ne']; rw [hk'_sq_eq]
  rw [hnum_simp]; field_simp [hk0.ne', h1mk2.ne', hK_pos.ne']
  dsimp only [k']; linear_combination -2 * TauCeti.Real.legendre_relation hk0 hk1

private lemma continuousOn_ellipticRatio : ContinuousOn ellipticRatio (Set.Ioo 0 1) :=
  fun _ hx ↦ (hasDerivAt_ellipticRatio hx.1 hx.2).continuousAt.continuousWithinAt

/-- `ellipticRatio` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_ellipticRatio : StrictAntiOn ellipticRatio (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) continuousOn_ellipticRatio fun k hk ↦ ?_
  rw [interior_Ioo] at hk; rw [(hasDerivAt_ellipticRatio hk.1 hk.2).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
    (mul_pos (mul_pos (mul_pos zero_lt_two hk.1) (by nlinarith [hk.1, hk.2]))
      (pow_pos (TauCeti.Real.legendreK_pos (by nlinarith [hk.1, hk.2])) 2))

private lemma continuousAt_legendreK_zero : ContinuousAt TauCeti.Real.legendreK 0 :=
  TauCeti.Real.continuousOn_legendreK.continuousAt
    (IsOpen.mem_nhds (isOpen_lt (continuous_pow 2) continuous_const) (by norm_num))

/-- Right-hand limit $\lim_{k \to 0^+} K(\sqrt{1 - k^2}) / K(k) = +\infty$. -/
theorem tendsto_ellipticRatio_nhdsGT_zero : Tendsto ellipticRatio (𝓝[>] 0) atTop := by
  have hcomp : Tendsto (fun k : ℝ ↦ Real.sqrt (1 - k ^ 2)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun k : ℝ ↦ Real.sqrt (1 - k ^ 2) := by fun_prop
      simpa using hc.continuousAt (x := 0).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with k hk
      exact (Real.sqrt_lt_sqrt (by nlinarith [hk.1, hk.2]) (by nlinarith [hk.1])).trans_eq
        Real.sqrt_one
  have hpos : 0 < (TauCeti.Real.legendreK 0)⁻¹ := by rw [TauCeti.Real.legendreK_zero]; positivity
  have hden : Tendsto (fun k : ℝ ↦ (TauCeti.Real.legendreK k)⁻¹) (𝓝[>] 0)
      (𝓝 (TauCeti.Real.legendreK 0)⁻¹) :=
    (continuousAt_legendreK_zero.tendsto.mono_left nhdsWithin_le_nhds).inv₀
      (by rw [TauCeti.Real.legendreK_zero]; positivity)
  simpa [ellipticRatio_def, div_eq_mul_inv] using
    (TauCeti.Real.tendsto_legendreK_nhdsLT_one.comp hcomp).atTop_mul_pos hpos hden

/-- Left-hand limit $\lim_{k \to 1^-} K(\sqrt{1 - k^2}) / K(k) = 0$. -/
theorem tendsto_ellipticRatio_nhdsLT_one : Tendsto ellipticRatio (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous fun k : ℝ ↦ Real.sqrt (1 - k ^ 2) := by fun_prop
  have hsqrt : Tendsto (fun k : ℝ ↦ Real.sqrt (1 - k ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.continuousAt (x := 1).tendsto.mono_left nhdsWithin_le_nhds
  simpa [ellipticRatio_def, div_eq_mul_inv] using (continuousAt_legendreK_zero.tendsto.comp
    hsqrt).mul (tendsto_inv_atTop_zero.comp TauCeti.Real.tendsto_legendreK_nhdsLT_one)

/-- Unique solvability of $K(\sqrt{1 - k^2}) / K(k) = c$ on $(0, 1)$ for $c > 0$. -/
theorem existsUnique_ellipticRatio_eq {c : ℝ} (hc : 0 < c) :
    ∃! k, k ∈ Set.Ioo (0 : ℝ) 1 ∧ ellipticRatio k = c := by
  have ha_ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ c < ellipticRatio a :=
    Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      (tendsto_ellipticRatio_nhdsGT_zero.eventually_gt_atTop c)
  have hb_ev : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ ellipticRatio b < c :=
    Filter.inter_mem (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
      (tendsto_ellipticRatio_nhdsLT_one.eventually (gt_mem_nhds hc))
  rcases ha_ev.exists with ⟨a, ha, hca⟩; rcases hb_ev.exists with ⟨b, hb, hbc⟩
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun x hx ↦
    ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
  rcases intermediate_value_Icc' (by linarith [ha.2, hb.1]) (continuousOn_ellipticRatio.mono hsub)
    ⟨hbc.le, hca.le⟩ with ⟨k, hk_ab, hfk⟩
  exact ⟨k, ⟨hsub hk_ab, hfk⟩, fun y hy ↦
    strictAntiOn_ellipticRatio.injOn hy.1 (hsub hk_ab) (hy.2.trans hfk.symm)⟩

/-- Unique elliptic modulus $k(c) \in (0, 1)$ solving $K(\sqrt{1 - k^2}) / K(k) = c$ ($c > 0$). -/
def ellipticModulusOfLattice (c : ℝ) : ℝ :=
  if hc : 0 < c then (existsUnique_ellipticRatio_eq hc).choose else 0
/-- Unapplied definitional unfolding of `ellipticModulusOfLattice`. -/
theorem ellipticModulusOfLattice_def : ellipticModulusOfLattice = fun c : ℝ ↦
    if hc : 0 < c then (existsUnique_ellipticRatio_eq hc).choose else 0 := by rfl
/-- Evaluation of `ellipticModulusOfLattice c`. -/
@[simp] theorem ellipticModulusOfLattice_apply (c : ℝ) : ellipticModulusOfLattice c =
    if hc : 0 < c then (existsUnique_ellipticRatio_eq hc).choose else 0 := by rfl

/-- For $c > 0$, `ellipticModulusOfLattice c ∈ (0, 1)`. -/
theorem ellipticModulusOfLattice_mem_Ioo {c : ℝ} (hc : 0 < c) :
    ellipticModulusOfLattice c ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [ellipticModulusOfLattice_apply, hc, ↓reduceDIte]
  exact (existsUnique_ellipticRatio_eq hc).choose_spec.1.1

/-- Right-inverse property `ellipticRatio (ellipticModulusOfLattice c) = c` for $c > 0$. -/
theorem ellipticRatio_ellipticModulusOfLattice {c : ℝ} (hc : 0 < c) :
    ellipticRatio (ellipticModulusOfLattice c) = c := by
  simp only [ellipticModulusOfLattice_apply, hc, ↓reduceDIte]
  exact (existsUnique_ellipticRatio_eq hc).choose_spec.1.2

/-! ### 3. Jacobi Elliptic-Theta Normalizations -/

/-- Jacobi's quartic identity on the positive imaginary axis: for $c > 0$,
$\theta_3(0, e^{-\pi c})^4 = \theta_2(0, e^{-\pi c})^4 + \theta_4(0, e^{-\pi c})^4$. -/
theorem theta3Real_pow_four_eq {c : ℝ} (hc : 0 < c) :
    theta3Real c ^ 4 = theta2Real c ^ 4 + theta4Real c ^ 4 := by
  have h2c : 0 < 2 * c := by positivity
  have h34 : (theta3Real c ^ 2 + theta4Real c ^ 2) / 2 = theta3Real (2 * c) ^ 2 := by
    simpa only [theta3Real_apply, theta4Real_apply] using
      Real.jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two hc
  have hsum : theta3Real (2 * c) ^ 2 + theta2Real (2 * c) ^ 2 = theta3Real c ^ 2 := by
    have h := Real.jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two (one_div_pos.mpr h2c)
    rw [← theta3Real_apply, ← theta4Real_apply, show 2 * (1 / (2 * c)) = 1 / c by ring,
      ← theta3Real_apply, ← theta3_zero_modular_real h2c, ← theta2_zero_modular_real h2c,
      ← theta3_zero_modular_real hc, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2c.le,
      Real.sq_sqrt hc.le] at h
    exact mul_left_cancel₀ hc.ne' (by linarith)
  have hprod : 2 * theta3Real (2 * c) * theta2Real (2 * c) = theta2Real c ^ 2 := by
    have h := Real.jacobiTheta₃_mul_jacobiTheta₄ (one_div_pos.mpr h2c)
    rw [← theta3Real_apply, ← theta4Real_apply, show 2 * (1 / (2 * c)) = 1 / c by ring,
      ← theta4Real_apply, ← theta3_zero_modular_real h2c, ← theta2_zero_modular_real h2c,
      ← theta2_zero_modular_real hc, mul_pow, Real.sq_sqrt hc.le] at h
    have hsq : Real.sqrt (2 * c) * theta3Real (2 * c) * (Real.sqrt (2 * c) * theta2Real (2 * c)) =
        2 * c * theta3Real (2 * c) * theta2Real (2 * c) :=
      (by ring : _ = Real.sqrt (2 * c) ^ 2 * theta3Real (2 * c) * theta2Real (2 * c)).trans
        (by rw [Real.sq_sqrt h2c.le])
    exact mul_left_cancel₀ hc.ne' (by linarith [h, hsq])
  have h2_2c : theta2Real (2 * c) ^ 2 = (theta3Real c ^ 2 - theta4Real c ^ 2) / 2 := by linarith
  have h4 : theta2Real c ^ 4 = 4 * theta2Real (2 * c) ^ 2 * theta3Real (2 * c) ^ 2 :=
    (by ring : theta2Real c ^ 4 = (theta2Real c ^ 2) ^ 2).trans (by rw [← hprod]; ring)
  rw [h4, h2_2c, ← h34]; ring

private lemma theta3Real_sq_mul_agm_div {c : ℝ} (hc : 0 < c) :
    theta3Real c ^ 2 * (NNReal.agm 1 (theta4Real c ^ 2 / theta3Real c ^ 2).toNNReal : ℝ) = 1 := by
  have h3_pos : 0 < theta3Real c ^ 2 := pow_pos (theta3Real_pos hc) 2
  have hagm := Real.agm_jacobiTheta₃_sq_jacobiTheta₄_sq hc
  rw [← theta3Real_apply, ← theta4Real_apply, show (theta4Real c ^ 2).toNNReal =
    (theta3Real c ^ 2).toNNReal * (theta4Real c ^ 2 / theta3Real c ^ 2).toNNReal by
    rw [← Real.toNNReal_mul h3_pos.le, mul_div_cancel₀ _ h3_pos.ne']] at hagm
  nth_rw 1 [show (theta3Real c ^ 2).toNNReal = (theta3Real c ^ 2).toNNReal * 1 from
    (mul_one _).symm] at hagm; rw [NNReal.agm_mul_distrib] at hagm
  have hcoe := congrArg NNReal.toReal hagm
  rwa [NNReal.coe_mul, Real.coe_toNNReal _ h3_pos.le, NNReal.coe_one] at hcoe
private lemma theta_sq_div_elliptic_props {c : ℝ} (hc : 0 < c) :
    (theta2Real c ^ 2 / theta3Real c ^ 2) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ellipticRatio (theta2Real c ^ 2 / theta3Real c ^ 2) = c ∧
      TauCeti.Real.legendreK (theta2Real c ^ 2 / theta3Real c ^ 2) =
        Real.pi / 2 * theta3Real c ^ 2 := by
  have h2_pos := theta2Real_pos hc; have h3_pos := theta3Real_pos hc
  have h4_pos := theta4Real_pos hc; have hquartic := theta3Real_pow_four_eq hc
  set u : ℝ := theta4Real c ^ 2 / theta3Real c ^ 2
  set v : ℝ := theta2Real c ^ 2 / theta3Real c ^ 2
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by dsimp only [u, v]; field_simp [h3_pos.ne']; linarith
  have hv_lt : v < 1 := by nlinarith [sq_nonneg u]
  have hu_lt : u < 1 := by nlinarith [sq_nonneg v]
  have hu_eq : Real.sqrt (1 - v ^ 2) = u := by
    rw [show 1 - v ^ 2 = u ^ 2 by linarith, Real.sqrt_sq hu_pos.le]
  have hv_eq : Real.sqrt (1 - u ^ 2) = v := by
    rw [show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq hv_pos.le]
  have hagm_u := theta3Real_sq_mul_agm_div hc
  have hagm_v : c * theta3Real c ^ 2 * (NNReal.agm 1 v.toNNReal : ℝ) = 1 := by
    have hinv := theta3Real_sq_mul_agm_div (one_div_pos.mpr hc)
    rwa [← theta2_zero_modular_real hc, ← theta3_zero_modular_real hc,
      mul_pow, mul_pow, Real.sq_sqrt hc.le, mul_div_mul_left _ _ hc.ne'] at hinv
  have hKv : TauCeti.Real.legendreK v = Real.pi / 2 * theta3Real c ^ 2 := by
    rw [TauCeti.Real.legendreK_eq_pi_div_two_mul_agm (by nlinarith), hu_eq,
      div_eq_iff (mul_ne_zero two_ne_zero (right_ne_zero_of_mul (hagm_u.symm ▸ one_ne_zero)))]
    linear_combination -Real.pi * hagm_u
  have hKu : TauCeti.Real.legendreK u = Real.pi / 2 * (c * theta3Real c ^ 2) := by
    rw [TauCeti.Real.legendreK_eq_pi_div_two_mul_agm (by nlinarith), hv_eq,
      div_eq_iff (mul_ne_zero two_ne_zero (right_ne_zero_of_mul (hagm_v.symm ▸ one_ne_zero)))]
    linear_combination -Real.pi * hagm_v
  refine ⟨⟨hv_pos, hv_lt⟩, ?_, hKv⟩
  rw [ellipticRatio_apply, hu_eq, hKu, hKv]; field_simp [Real.pi_ne_zero, h3_pos.ne']

/-- Jacobi's identity $\theta_3(0, e^{-\pi K(k') / K(k)}) = \sqrt{\frac{2}{\pi} K(k)}$
for $0 < k < 1$. -/
theorem theta3Real_ellipticRatio {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    theta3Real (ellipticRatio k) = Real.sqrt (2 / Real.pi * TauCeti.Real.legendreK k) := by
  have hc := ellipticRatio_pos hk0 hk1
  rcases theta_sq_div_elliptic_props hc with ⟨hv_mem, hratio, hKv⟩
  rw [strictAntiOn_ellipticRatio.injOn hv_mem ⟨hk0, hk1⟩ hratio] at hKv
  rw [← Real.sqrt_sq (theta3Real_pos hc).le, show theta3Real (ellipticRatio k) ^ 2 =
    2 / Real.pi * TauCeti.Real.legendreK k by rw [hKv]; field_simp [Real.pi_ne_zero]]

/-- Jacobi's identity $\theta_2(0, e^{-\pi K(k') / K(k)}) = \sqrt{\frac{2}{\pi} k K(k)}$
for $0 < k < 1$. -/
theorem theta2Real_ellipticRatio {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    theta2Real (ellipticRatio k) = Real.sqrt (2 / Real.pi * k * TauCeti.Real.legendreK k) := by
  have hc := ellipticRatio_pos hk0 hk1; have h3_pos := theta3Real_pos hc
  rcases theta_sq_div_elliptic_props hc with ⟨hv_mem, hratio, _⟩
  have hvk := strictAntiOn_ellipticRatio.injOn hv_mem ⟨hk0, hk1⟩ hratio
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  rw [← Real.sqrt_sq (theta2Real_pos hc).le, (div_eq_iff (pow_ne_zero 2 h3_pos.ne')).mp hvk,
    theta3Real_ellipticRatio hk0 hk1, Real.sq_sqrt (by positivity)]
  exact congrArg Real.sqrt (by ring)
private lemma theta4Real_sq_ellipticRatio {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    theta4Real (ellipticRatio k) ^ 4 =
      4 / Real.pi ^ 2 * (1 - k ^ 2) * TauCeti.Real.legendreK k ^ 2 := by
  have hc := ellipticRatio_pos hk0 hk1
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have h4 : theta4Real (ellipticRatio k) ^ 4 =
      (theta3Real (ellipticRatio k) ^ 2) ^ 2 - (theta2Real (ellipticRatio k) ^ 2) ^ 2 := by
    linarith [theta3Real_pow_four_eq hc]
  rw [h4, theta3Real_ellipticRatio hk0 hk1, Real.sq_sqrt (by positivity),
    theta2Real_ellipticRatio hk0 hk1, Real.sq_sqrt (by positivity)]; ring

/-- Elliptic-modulus parametrization of `discreteGaussianTheta3Measure` for $k \in (0, 1)$. -/
theorem discreteGaussianTheta3Measure_singleton_elliptic {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (n : ℤ) : (discreteGaussianTheta3Measure (ellipticRatio k)).real {n} =
      1 / Real.sqrt (2 / Real.pi * TauCeti.Real.legendreK k) * Real.exp (-Real.pi *
        (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) / TauCeti.Real.legendreK k) *
        (n : ℝ) ^ 2) := by
  rw [discreteGaussianTheta3Measure_singleton (ellipticRatio_pos hk0 hk1) n,
    theta3Real_ellipticRatio hk0 hk1, ellipticRatio_apply]; ring_nf

/-- Elliptic-modulus parametrization of `discreteGaussianTheta2Measure` for $k \in (0, 1)$. -/
theorem discreteGaussianTheta2Measure_singleton_elliptic {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (n : ℤ) : (discreteGaussianTheta2Measure (ellipticRatio k)).real {n} =
      1 / Real.sqrt (2 / Real.pi * k * TauCeti.Real.legendreK k) * Real.exp (-Real.pi *
        (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) / TauCeti.Real.legendreK k) *
        ((n : ℝ) + 1 / 2) ^ 2) := by
  rw [discreteGaussianTheta2Measure_singleton (ellipticRatio_pos hk0 hk1) n,
    theta2Real_ellipticRatio hk0 hk1, ellipticRatio_apply]; ring_nf

/-! ### 4. Variances in Elliptic Integral and Lambert Series Forms -/

private lemma variance_theta3_eq_tsum_div {c : ℝ} (hc : 0 < c) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) =
      (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-c * Real.pi * (n : ℝ) ^ 2)) / theta3Real c := by
  rw [variance_of_integral_eq_zero (by fun_prop) (integral_discreteGaussianTheta3Measure hc),
    discreteGaussianTheta3Measure_apply,
    TauCeti.Probability.integral_pow_intCast_discreteGaussianMeasure 0 (thetaWidth_pos hc) 2,
    ← theta3Real_eq_gaussianLatticeSum hc]
  congr 1; refine tsum_congr fun n ↦ ?_
  congr 2; rw [div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * c)]
  field_simp [Real.pi_ne_zero, hc.ne']; ring
private lemma variance_theta2_eq_tsum_div {c : ℝ} (hc : 0 < c) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) =
      (∑' n : ℤ, ((n : ℝ) + 1 / 2) ^ 2 * Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) /
        theta2Real c := by
  have hP := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  rw [variance_eq_integral (by fun_prop), integral_discreteGaussianTheta2Measure hc]
  have hint : Integrable (fun n : ℤ ↦ ((n : ℝ) - (-1 / 2)) ^ 2)
      (discreteGaussianTheta2Measure c) := by
    rw [discreteGaussianTheta2Measure_apply] at hP ⊢
    exact (((TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure (-1 / 2)
        (1 / Real.sqrt (2 * Real.pi * c)) 2).add
      (TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure (-1 / 2)
        (1 / Real.sqrt (2 * Real.pi * c)) 1)).add
      (integrable_const (1 / 4 : ℝ))).congr
      (Filter.Eventually.of_forall fun n ↦
        show (n : ℝ) ^ 2 + (n : ℝ) ^ 1 + 1 / 4 = ((n : ℝ) - (-1 / 2)) ^ 2 by ring)
  rw [integral_countable hint, ← tsum_div_const]
  exact tsum_congr fun n ↦ by
    rw [discreteGaussianTheta2Measure_singleton hc n, smul_eq_mul]; ring_nf
private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
private lemma hasDerivAt_theta3Real {c : ℝ} (hc : 0 < c) :
    HasDerivAt theta3Real
      (-Real.pi * ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-c * Real.pi * (n : ℝ) ^ 2)) c := by
  have hev : theta3Real =ᶠ[𝓝 c] fun x : ℝ ↦ 1 + 2 * Real.riemannPsi x := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    rw [theta3Real_apply, Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx]
  refine (((Real.hasDerivAt_riemannPsi hc).const_mul 2).const_add 1
    |>.congr_of_eventuallyEq hev).congr_deriv ?_
  let f : ℤ → ℝ := fun n ↦ (n : ℝ) ^ 2 * Real.exp (-c * Real.pi * (n : ℝ) ^ 2)
  have hf_even : f.Even := fun n ↦ by simp only [f, Int.cast_neg, neg_sq]
  have hsum : Summable f :=
    (Real.summable_sq_mul_exp_neg_pi_mul_sq_int hc).congr fun _ ↦ by dsimp only [f]; congr 2; ring
  have hpnat : (∑' n : ℕ+, f (n : ℤ)) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * c) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq fun n : ℕ+ ↦ f (n : ℤ)]
    exact tsum_congr fun n ↦ by
      simp only [f, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Int.cast_natCast]
      congr 2; ring
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hsum
  simp only [f, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add, nsmul_eq_mul, Nat.cast_ofNat, hpnat] at hsplit; rw [hsplit]; ring
private lemma theta3Real_quarter_eq_add {c : ℝ} (hc : 0 < c) :
    theta3Real (c / 4) = theta3Real c + theta2Real c := by
  have hadd := Real.jacobiTheta₃_add_jacobiTheta₄ (one_div_pos.mpr hc)
  rw [← theta3Real_apply, ← theta4Real_apply, ← theta3Real_apply, ← theta3_zero_modular_real hc,
    ← theta2_zero_modular_real hc, show (4 : ℝ) * (1 / c) = 1 / (c / 4) by ring,
    ← theta3_zero_modular_real (by positivity : 0 < c / 4), Real.sqrt_div hc.le,
    sqrt_four_eq_two] at hadd
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hc).ne' (by linear_combination -hadd)
private lemma hasDerivAt_theta2Real {c : ℝ} (hc : 0 < c) :
    HasDerivAt theta2Real (-Real.pi * ∑' n : ℤ, ((n : ℝ) + 1 / 2) ^ 2 *
      Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) c := by
  have hev : theta2Real =ᶠ[𝓝 c] fun x : ℝ ↦ theta3Real (x / 4) - theta3Real x := by
    filter_upwards [Ioi_mem_nhds hc] with x hx; linarith [theta3Real_quarter_eq_add hx]
  have hd_q := (hasDerivAt_theta3Real (by positivity : 0 < c / 4)).comp c
    ((hasDerivAt_id c).div_const 4)
  refine ((hd_q.sub (hasDerivAt_theta3Real hc)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hsum_q : Summable fun m : ℤ ↦ (m : ℝ) ^ 2 * Real.exp (-(c / 4) * Real.pi * (m : ℝ) ^ 2) :=
    (Real.summable_sq_mul_exp_neg_pi_mul_sq_int (by positivity : 0 < c / 4)).congr fun _ ↦ by
      congr 2; ring
  have hsplit := TauCeti.tsum_int_eq_sum_fin_tsum hsum_q 2; rw [Fin.sum_univ_two] at hsplit
  have heven : (∑' q : ℤ, ((q * (2 : ℕ) + (0 : Fin 2) : ℤ) : ℝ) ^ 2 *
      Real.exp (-(c / 4) * Real.pi * ((q * (2 : ℕ) + (0 : Fin 2) : ℤ) : ℝ) ^ 2)) =
      4 * ∑' q : ℤ, (q : ℝ) ^ 2 * Real.exp (-c * Real.pi * (q : ℝ) ^ 2) := by
    rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_; simp only [Fin.val_zero]; push_cast
    rw [show -(c / 4) * Real.pi * ((q : ℝ) * 2 + 0) ^ 2 = -c * Real.pi * (q : ℝ) ^ 2 by ring]
    ring
  have hodd : (∑' q : ℤ, ((q * (2 : ℕ) + (1 : Fin 2) : ℤ) : ℝ) ^ 2 *
      Real.exp (-(c / 4) * Real.pi * ((q * (2 : ℕ) + (1 : Fin 2) : ℤ) : ℝ) ^ 2)) =
      4 * ∑' q : ℤ, ((q : ℝ) + 1 / 2) ^ 2 *
        Real.exp (-c * Real.pi * ((q : ℝ) + 1 / 2) ^ 2) := by
    rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_; simp only [Fin.val_one]; push_cast
    rw [show -(c / 4) * Real.pi * ((q : ℝ) * 2 + 1) ^ 2 =
      -c * Real.pi * ((q : ℝ) + 1 / 2) ^ 2 by ring]; ring
  rw [hsplit, heven, hodd]; ring
private lemma hasDerivAt_log_theta2Real {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ Real.log (theta2Real x))
      (-Real.pi * variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c)) c :=
  ((hasDerivAt_theta2Real hc).log (theta2Real_pos hc).ne').congr_deriv
    (by rw [variance_theta2_eq_tsum_div hc]; ring)
private lemma hasDerivAt_log_theta3Real {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ Real.log (theta3Real x))
      (-Real.pi * variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c)) c :=
  ((hasDerivAt_theta3Real hc).log (theta3Real_pos hc).ne').congr_deriv
    (by rw [variance_theta3_eq_tsum_div hc]; ring)

/-- Complete elliptic integral formula for the variance of `discreteGaussianTheta2Measure`:
$\sigma^2(\theta_2) = \frac{1}{\pi^2} E(k) K(k)$ for $k \in (0, 1)$. -/
theorem variance_discreteGaussianTheta2Measure_elliptic {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure (ellipticRatio k)) =
      1 / Real.pi ^ 2 * TauCeti.Real.legendreEc k * TauCeti.Real.legendreK k := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk_sq
  have hd_lhs := (hasDerivAt_log_theta2Real (ellipticRatio_pos hk0 hk1)).comp k
    (hasDerivAt_ellipticRatio hk0 hk1)
  have hev : (fun x : ℝ ↦ (1 / 2 : ℝ) *
        (Real.log (2 / Real.pi) + Real.log x + Real.log (TauCeti.Real.legendreK x))) =ᶠ[𝓝 k]
      fun x : ℝ ↦ Real.log (theta2Real (ellipticRatio x)) := by
    filter_upwards [Ioo_mem_nhds hk0 hk1] with x ⟨hx0, hx1⟩
    have hKx : 0 < TauCeti.Real.legendreK x := TauCeti.Real.legendreK_pos (by nlinarith)
    rw [theta2Real_ellipticRatio hx0 hx1, Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) hKx.ne', Real.log_mul (by positivity) hx0.ne']; ring
  have hd_rhs := (((hasDerivAt_const k (Real.log (2 / Real.pi))).add
    (Real.hasDerivAt_log hk0.ne')).add
    ((TauCeti.Real.hasDerivAt_legendreK hk_sq).log hK_pos.ne')).const_mul (1 / 2 : ℝ)
  have heq := (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs
  field_simp [hk0.ne', (by linarith : 1 - k ^ 2 ≠ 0), hK_pos.ne', Real.pi_ne_zero] at heq ⊢
  linarith

/-- Complete elliptic integral formula for the variance of `discreteGaussianTheta3Measure`:
$\sigma^2(\theta_3) = \frac{K(k)^2}{\pi^2}\left(\frac{E(k)}{K(k)} - (1 - k^2)\right)$. -/
theorem variance_discreteGaussianTheta3Measure_elliptic {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (ellipticRatio k)) =
      TauCeti.Real.legendreK k ^ 2 / Real.pi ^ 2 *
        (TauCeti.Real.legendreEc k / TauCeti.Real.legendreK k - (1 - k ^ 2)) := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk_sq
  have hd_lhs := (hasDerivAt_log_theta3Real (ellipticRatio_pos hk0 hk1)).comp k
    (hasDerivAt_ellipticRatio hk0 hk1)
  have hev : (fun x : ℝ ↦ (1 / 2 : ℝ) *
        (Real.log (2 / Real.pi) + Real.log (TauCeti.Real.legendreK x))) =ᶠ[𝓝 k]
      fun x : ℝ ↦ Real.log (theta3Real (ellipticRatio x)) := by
    filter_upwards [Ioo_mem_nhds hk0 hk1] with x ⟨hx0, hx1⟩
    have hKx : 0 < TauCeti.Real.legendreK x := TauCeti.Real.legendreK_pos (by nlinarith)
    rw [theta3Real_ellipticRatio hx0 hx1, Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) hKx.ne']; ring
  have hd_rhs := ((hasDerivAt_const k (Real.log (2 / Real.pi))).add
    ((TauCeti.Real.hasDerivAt_legendreK hk_sq).log hK_pos.ne')).const_mul (1 / 2 : ℝ)
  have heq := (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs
  field_simp [hk0.ne', (by linarith : 1 - k ^ 2 ≠ 0), hK_pos.ne', Real.pi_ne_zero] at heq ⊢
  linarith

/-- Theta-constant form of the variance of `discreteGaussianTheta3Measure` for $k \in (0, 1)$. -/
theorem variance_discreteGaussianTheta3Measure_elliptic_theta4 {k : ℝ} (hk0 : 0 < k)
    (hk1 : k < 1) : variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (ellipticRatio k)) =
      1 / Real.pi ^ 2 * TauCeti.Real.legendreEc k * TauCeti.Real.legendreK k -
        1 / 4 * theta4Real (ellipticRatio k) ^ 4 := by
  rw [variance_discreteGaussianTheta3Measure_elliptic hk0 hk1, theta4Real_sq_ellipticRatio hk0 hk1]
  field_simp [Real.pi_ne_zero, (TauCeti.Real.legendreK_pos (k := k) (by nlinarith)).ne']

private lemma cosh_add_mul_cosh_sub_div_sq (a b : ℝ) :
    (Real.cosh (a + b) * Real.cosh (a - b)) / Real.cosh a ^ 2 =
      1 + Real.sinh b ^ 2 / Real.cosh a ^ 2 := by
  rw [Real.cosh_add, Real.cosh_sub]; field_simp [(Real.cosh_pos a).ne']
  linear_combination Real.sinh b ^ 2 * Real.cosh_sq_sub_sinh_sq a +
    Real.cosh a ^ 2 * Real.cosh_sq_sub_sinh_sq b
private lemma one_div_two_mul_cosh_sq (a : ℝ) :
    1 / (2 * Real.cosh a ^ 2) = 2 * Real.exp (-2 * a) / (1 + Real.exp (-2 * a)) ^ 2 := by
  have h1 : 2 * Real.cosh a * Real.exp (-a) = 1 + Real.exp (-2 * a) := by
    rw [Real.cosh_eq, show 2 * ((Real.exp a + Real.exp (-a)) / 2) * Real.exp (-a) =
      Real.exp a * Real.exp (-a) + Real.exp (-a) * Real.exp (-a) by ring, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ← Real.exp_add, show -a + -a = -2 * a by ring]
  have hsq : 4 * Real.cosh a ^ 2 * Real.exp (-2 * a) = (1 + Real.exp (-2 * a)) ^ 2 := by
    rw [← h1, mul_pow, mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * -a = -2 * a by push_cast; ring]; ring
  rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination -hsq
private lemma tprod_cosh_eq_ofReal_exp_tsum_log {a : ℕ → ℝ}
    (hu : Summable fun n : ℕ ↦ 1 / Real.cosh (a n) ^ 2) (t : ℝ) :
    (∏' n : ℕ, (Complex.cosh ((a n : ℂ) + (t : ℂ) / 2) *
        Complex.cosh ((a n : ℂ) - (t : ℂ) / 2)) / Complex.cosh (a n : ℂ) ^ 2) =
      (Real.exp (∑' n : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a n) ^ 2)) : ℂ) := by
  have hs : Summable fun n : ℕ ↦ Real.sinh (t / 2) ^ 2 / Real.cosh (a n) ^ 2 := by
    simpa [div_eq_mul_inv] using hu.mul_left (Real.sinh (t / 2) ^ 2)
  have hp := Real.hasProd_of_hasSum_log (fun _ ↦ by positivity)
    (Real.summable_log_one_add_of_summable hs).hasSum
  refine Eq.trans (tprod_congr fun n ↦ ?_)
    ((hp.map (Complex.ofRealHom : ℝ →+* ℂ) Complex.continuous_ofReal).tprod_eq)
  simpa [Complex.ofReal_cosh] using
    congrArg Complex.ofReal (cosh_add_mul_cosh_sub_div_sq (a n) (t / 2))
private lemma hasDerivAt_mul_of_eq_zero {φ ψ : ℝ → ℝ} {L : ℝ} (hφ : ContinuousAt φ 0)
    (hψ0 : ψ 0 = 0) (hψ : HasDerivAt ψ L 0) : HasDerivAt (fun t ↦ φ t * ψ t) (φ 0 * L) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((hφ.tendsto.mono_left nhdsWithin_le_nhds).mul
    (hasDerivAt_iff_tendsto_slope_zero.mp hψ)).congr fun t ↦ ?_
  simp only [zero_add, hψ0, mul_zero, sub_zero, smul_eq_mul]; ring
private lemma hasDerivAt_tsum_log_cosh {a : ℕ → ℝ}
    (hu : Summable fun n : ℕ ↦ 1 / Real.cosh (a n) ^ 2) :
    (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ
      (fun z : ℝ ↦ ∑' n : ℕ, Real.log (1 + Real.sinh (z / 2) ^ 2 / Real.cosh (a n) ^ 2)) t) ∧
    HasDerivAt (deriv fun z : ℝ ↦
        ∑' n : ℕ, Real.log (1 + Real.sinh (z / 2) ^ 2 / Real.cosh (a n) ^ 2))
      (∑' n : ℕ, 1 / (2 * Real.cosh (a n) ^ 2)) 0 := by
  set H : ℝ → ℝ := fun u ↦ ∑' n : ℕ, Real.log (1 + u / Real.cosh (a n) ^ 2)
  set K : ℝ → ℝ := fun u ↦ ∑' n : ℕ, 1 / (Real.cosh (a n) ^ 2 + u)
  have hS_nhds : Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hbd : ∀ n : ℕ, ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      ‖1 / (Real.cosh (a n) ^ 2 + u)‖ ≤ 2 * (1 / Real.cosh (a n) ^ 2) := by
    intro n u ⟨hu1, _⟩
    have hc1 : 1 ≤ Real.cosh (a n) ^ 2 := by nlinarith [Real.one_le_cosh (a n)]
    have hden_pos : 0 < Real.cosh (a n) ^ 2 + u := by linarith
    have hhalf_pos : 0 < Real.cosh (a n) ^ 2 / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hden_pos)]
    exact (one_div_le_one_div_of_le hhalf_pos (by linarith)).trans_eq (by ring)
  have hH_deriv : ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt H (K u) u := by
    refine fun u huS ↦ hasDerivAt_tsum_of_isPreconnected (hu.mul_left 2) isOpen_Ioo
      isPreconnected_Ioo (fun n y ⟨hy1, _⟩ ↦ ?_) hbd
      (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2)) (by simp) huS
    have hc1 : 1 ≤ Real.cosh (a n) ^ 2 := by nlinarith [Real.one_le_cosh (a n)]
    have hc_pos : 0 < Real.cosh (a n) ^ 2 := by positivity
    have hpos : 0 < 1 + y / Real.cosh (a n) ^ 2 := by
      rw [one_add_div hc_pos.ne']; exact div_pos (by linarith) hc_pos
    refine (((hasDerivAt_id y).div_const (Real.cosh (a n) ^ 2)).const_add 1).log hpos.ne'
      |>.congr_deriv ?_
    dsimp only [id]; field_simp [hc_pos.ne', (by linarith : Real.cosh (a n) ^ 2 + y ≠ 0)]
  have hK_on : ContinuousOn K (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    continuousOn_tsum (fun n ↦ ContinuousOn.div continuousOn_const (by fun_prop) fun _ hu' ↦
      by have := Real.one_le_cosh (a n); nlinarith [hu'.1]) (hu.mul_left 2) hbd
  have hK_cont : ContinuousAt K 0 := hK_on.continuousAt hS_nhds
  have hsh : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sinh (x / 2) ^ 2)
      ((1 / 2 : ℝ) * Real.sinh t) t := fun t ↦ by
    have h1 := (Real.hasDerivAt_sinh (t / 2)).comp (h₂ := Real.sinh) (h := fun x : ℝ ↦ x / 2) t
      ((hasDerivAt_id' t).div_const 2)
    refine (h1.pow 2).congr_deriv ?_
    dsimp only [Function.comp_def]
    have h2 := Real.sinh_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h2; rw [h2]; ring
  have hsq_cont : Continuous fun t : ℝ ↦ Real.sinh (t / 2) ^ 2 := by fun_prop
  have hU : ∀ᶠ t : ℝ in 𝓝 0, Real.sinh (t / 2) ^ 2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
    hsq_cont.continuousAt.preimage_mem_nhds (by simpa using hS_nhds)
  have hcomp := hU.mono fun t ht ↦
    HasDerivAt.comp (h₂ := H) (h := fun x : ℝ ↦ Real.sinh (x / 2) ^ 2)
      t (hH_deriv (Real.sinh (t / 2) ^ 2) ht) (hsh t)
  refine ⟨hcomp.mono fun _ ht ↦ ht.differentiableAt, ?_⟩
  have hφ : ContinuousAt (fun t : ℝ ↦ K (Real.sinh (t / 2) ^ 2)) 0 :=
    ContinuousAt.comp (g := K) (f := fun t : ℝ ↦ Real.sinh (t / 2) ^ 2) (x := 0)
      (by simpa using hK_cont) hsq_cont.continuousAt
  have hψ : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sinh t) (1 / 2) 0 := by
    simpa using (Real.hasDerivAt_sinh 0).const_mul (1 / 2 : ℝ)
  refine ((hasDerivAt_mul_of_eq_zero hφ (by simp) hψ).congr_of_eventuallyEq
    (hcomp.mono fun t ht ↦ ht.deriv)).congr_deriv ?_
  simp only [zero_div, Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, K,
    add_zero, ← tsum_mul_right]
  exact tsum_congr fun _ ↦ by ring
private lemma variance_eq_deriv_two_cgf_zero (μ₀ s : ℝ) (hs : 0 < s) :
    variance (Int.cast : ℤ → ℝ) (TauCeti.Probability.discreteGaussianMeasure μ₀ s) =
      deriv (deriv (cgf (Int.cast : ℤ → ℝ)
        (TauCeti.Probability.discreteGaussianMeasure μ₀ s))) 0 := by
  have := TauCeti.Probability.isProbabilityMeasure_discreteGaussianMeasure μ₀ hs
  have hzero : 0 ∈ interior (integrableExpSet (Int.cast : ℤ → ℝ)
      (TauCeti.Probability.discreteGaussianMeasure μ₀ s)) := by simp
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure μ₀ s 2))]
  simpa [iteratedDeriv_succ, deriv_cgf_zero hzero] using (iteratedDeriv_two_cgf hzero).symm
private lemma tsum_div_one_add_sq_eq_lambert {w r : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    (Summable fun n : ℕ ↦ w * r ^ n / (1 + w * r ^ n) ^ 2) ∧
      (∑' n : ℕ, w * r ^ n / (1 + w * r ^ n) ^ 2) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * ((n + 1 : ℝ) * w ^ (n + 1) / (1 - r ^ (n + 1))) := by
  have h_row : ∀ k : ℕ, w * r ^ k / (1 + w * r ^ k) ^ 2 =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (m + 1 : ℝ) * (w * r ^ k) ^ (m + 1) := fun k ↦ by
    set x : ℝ := w * r ^ k; have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := (mul_le_of_le_one_right hw0.le (pow_le_one₀ hr0.le hr1.le)).trans_lt hw1
    have hnx : ‖-x‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg hx0.le]; exact hx1
    have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * (-x) ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnx
    have ht := tsum_coe_mul_geometric_of_norm_lt_one hnx
    rw [← hs1.sum_add_tsum_nat_add 1, Finset.sum_range_one] at ht
    simp only [Nat.cast_zero, zero_mul, zero_add, sub_neg_eq_add] at ht
    have hneg := congrArg Neg.neg ht; rw [neg_div, neg_neg, ← tsum_neg] at hneg; rw [← hneg]
    exact tsum_congr fun m ↦ by rw [neg_pow, pow_succ, mul_neg]; push_cast; ring
  have hw_norm : ‖w‖ < 1 := by rw [Real.norm_of_nonneg hw0.le]; exact hw1
  have hsum_w : Summable fun m : ℕ ↦ (m + 1 : ℝ) * w ^ (m + 1) :=
    (((summable_pow_mul_geometric_of_norm_lt_one 1 hw_norm).mul_right w).add
      ((summable_geometric_of_lt_one hw0.le hw1).mul_right w)).congr fun _ ↦ by rw [pow_succ]; ring
  have hsum_r : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr0.le hr1
  have hdom : Summable fun p : ℕ × ℕ ↦ ((p.2 + 1 : ℝ) * w ^ (p.2 + 1)) * r ^ p.1 :=
    (summable_mul_of_summable_norm (f := fun k : ℕ ↦ r ^ k)
      (g := fun m : ℕ ↦ (m + 1 : ℝ) * w ^ (m + 1))
      (by simpa [Real.norm_of_nonneg (pow_nonneg hr0.le _)] using hsum_r)
      (hsum_w.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)).congr fun _ ↦ mul_comm _ _
  have hprod_sum : Summable (Function.uncurry fun k m : ℕ ↦
      (-1 : ℝ) ^ m * (m + 1 : ℝ) * (w * r ^ k) ^ (m + 1)) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hdom)
    rcases p with ⟨k, m⟩; dsimp only [Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_pow, abs_of_pos (by positivity), mul_pow, ← pow_mul,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      (by positivity)
  have hsq_sum : Summable fun k : ℕ ↦ w * r ^ k / (1 + w * r ^ k) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ div_le_self (by positivity) (by nlinarith [mul_pos hw0 (pow_pos hr0 k)]))
      (hsum_r.mul_left w)
  refine ⟨hsq_sum, ?_⟩; simp_rw [h_row]; rw [← hprod_sum.tsum_comm]; refine tsum_congr fun m ↦ ?_
  have hcol : (∑' k : ℕ, (-1 : ℝ) ^ m * (m + 1 : ℝ) * (w * r ^ k) ^ (m + 1)) =
      (-1 : ℝ) ^ m * (m + 1 : ℝ) * w ^ (m + 1) * ∑' k : ℕ, (r ^ (m + 1)) ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [mul_pow, ← pow_mul, mul_comm k (m + 1), pow_mul]; ring
  rw [hcol, tsum_geometric_of_lt_one (pow_nonneg hr0.le _)
    (pow_lt_one₀ hr0.le hr1 (by positivity : m + 1 ≠ 0))]; ring
private lemma summable_lambert_theta3_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-Real.pi * c) ^ (2 * n + 1) /
      (1 + Real.exp (-Real.pi * c) ^ (2 * n + 1)) ^ 2 := by
  have hq1 : Real.exp (-Real.pi * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  exact (tsum_div_one_add_sq_eq_lambert (Real.exp_pos _) hq1 (pow_pos (Real.exp_pos _) 2)
    (pow_lt_one₀ (Real.exp_pos _).le hq1 two_ne_zero)).1.congr fun n ↦ by
    rw [← pow_mul, ← pow_succ']
private lemma summable_lambert_theta2_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-Real.pi * c) ^ (2 * (n + 1)) /
      (1 + Real.exp (-Real.pi * c) ^ (2 * (n + 1))) ^ 2 := by
  have hq2 : Real.exp (-Real.pi * c) ^ 2 < 1 := pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])) two_ne_zero
  exact (tsum_div_one_add_sq_eq_lambert (by positivity) hq2 (by positivity) hq2).1.congr
    fun n ↦ by rw [← pow_succ', ← pow_mul]

/-- Squared-denominator Lambert series for the variance of `discreteGaussianTheta3Measure c`:
$\sigma^2(\theta_3(c)) = 2 \sum_{n=0}^\infty \frac{q^{2n+1}}{(1 + q^{2n+1})^2}$. -/
theorem variance_discreteGaussianTheta3Measure_lambert_sq {c : ℝ} (hc : 0 < c) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) =
      2 * ∑' n : ℕ, Real.exp (-Real.pi * c) ^ (2 * n + 1) /
        (1 + Real.exp (-Real.pi * c) ^ (2 * n + 1)) ^ 2 := by
  set a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2) * Real.pi * c
  have hexp_a : ∀ n : ℕ, Real.exp (-2 * a n) = Real.exp (-Real.pi * c) ^ (2 * n + 1) :=
    fun n ↦ by dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hu : Summable fun n : ℕ ↦ 1 / Real.cosh (a n) ^ 2 :=
    ((summable_lambert_theta3_sq hc).mul_left 4).congr fun n ↦ by
      have hc2 := one_div_two_mul_cosh_sq (a n); rw [hexp_a] at hc2; linear_combination -2 * hc2
  have hcgf : ∀ t : ℝ, cgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) t =
      ∑' n : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a n) ^ 2) := fun t ↦ by
    have hint : Integrable (fun k : ℤ ↦ Real.exp (t * (k : ℝ)))
        (discreteGaussianTheta3Measure c) := discreteGaussianTheta3Measure_apply c ▸
      TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure 0 _ t
    have hmgf : (mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) t : ℂ) =
        theta3 ((t : ℂ) / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
          theta3 0 (Real.exp (-Real.pi * c)) := by
      rw [mgf, integral_countable hint, show (∑' k : ℤ,
          (discreteGaussianTheta3Measure c).real {k} • Real.exp (t * k)) =
          (∑' k : ℤ, Real.exp (-c * Real.pi * (k : ℝ) ^ 2 + t * (k : ℝ))) / theta3Real c by
        rw [← tsum_div_const]; exact tsum_congr fun k ↦ by
          rw [discreteGaussianTheta3Measure_singleton hc k, smul_eq_mul, div_mul_eq_mul_div,
            ← Real.exp_add],
        Complex.ofReal_div, ofReal_theta3Real c, Complex.ofReal_tsum]
      congr 1; rw [theta3_apply]; refine tsum_congr fun k ↦ ?_
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have hsq : (((k ^ 2).natAbs : ℕ) : ℂ) = (k : ℂ) ^ 2 := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (sq_nonneg k), Int.cast_pow]
      congr 1; rw [hsq]; field_simp [Complex.I_ne_zero]; push_cast; ring
    have heq_c : (mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) t : ℂ) =
        (Real.exp (∑' n : ℕ,
          Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a n) ^ 2)) : ℂ) := by
      rw [hmgf, theta3_div_theta3_zero_eq_tprod_cosh (t : ℂ) hc,
        ← tprod_cosh_eq_ofReal_exp_tsum_log hu t]
      exact tprod_congr fun _ ↦ by dsimp only [a]; push_cast; rfl
    rw [cgf, Complex.ofReal_injective heq_c, Real.log_exp]
  rw [discreteGaussianTheta3Measure_apply,
    variance_eq_deriv_two_cgf_zero 0 _ (thetaWidth_pos hc),
    ← discreteGaussianTheta3Measure_apply, funext hcgf, (hasDerivAt_tsum_log_cosh hu).2.deriv,
    ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [one_div_two_mul_cosh_sq, hexp_a]; ring

/-- Alternating Lambert series for the variance of `discreteGaussianTheta3Measure c`:
$\sigma^2(\theta_3(c)) = 2 \sum_{n=0}^\infty \frac{(-1)^n (n + 1) q^{n+1}}{1 - q^{2(n+1)}}$. -/
theorem variance_discreteGaussianTheta3Measure_lambert {c : ℝ} (hc : 0 < c) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) =
      2 * ∑' n : ℕ, (-1 : ℝ) ^ n *
        ((n + 1 : ℝ) * Real.exp (-Real.pi * c) ^ (n + 1) /
          (1 - Real.exp (-Real.pi * c) ^ (2 * (n + 1)))) := by
  have hq1 : Real.exp (-Real.pi * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hlam := (tsum_div_one_add_sq_eq_lambert (Real.exp_pos _) hq1 (pow_pos (Real.exp_pos _) 2)
    (pow_lt_one₀ (Real.exp_pos _).le hq1 two_ne_zero)).2
  rw [variance_discreteGaussianTheta3Measure_lambert_sq hc]; congr 1
  exact (tsum_congr fun n ↦ by rw [← pow_mul, ← pow_succ']).trans
    (hlam.trans (tsum_congr fun n ↦ by rw [← pow_mul]))

/-- Squared-denominator Lambert series for the variance of `discreteGaussianTheta2Measure c`:
$\sigma^2(\theta_2(c)) = \frac{1}{4} + 2 \sum_{n=0}^\infty \frac{q^{2(n+1)}}{(1 + q^{2(n+1)})^2}$.
-/
theorem variance_discreteGaussianTheta2Measure_lambert_sq {c : ℝ} (hc : 0 < c) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) =
      1 / 4 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * c) ^ (2 * (n + 1)) /
        (1 + Real.exp (-Real.pi * c) ^ (2 * (n + 1))) ^ 2 := by
  set a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * Real.pi * c
  have hexp_a : ∀ n : ℕ, Real.exp (-2 * a n) = Real.exp (-Real.pi * c) ^ (2 * (n + 1)) :=
    fun n ↦ by dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hu : Summable fun n : ℕ ↦ 1 / Real.cosh (a n) ^ 2 :=
    ((summable_lambert_theta2_sq hc).mul_left 4).congr fun n ↦ by
      have hc2 := one_div_two_mul_cosh_sq (a n); rw [hexp_a] at hc2; linear_combination -2 * hc2
  set F : ℝ → ℝ := fun t ↦ ∑' n : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a n) ^ 2)
  have hcgf : ∀ t : ℝ, cgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) t =
      (-t / 2 + Real.log (Real.cosh (t / 2))) + F t := fun t ↦ by
    have hint : Integrable (fun k : ℤ ↦ Real.exp (t * (k : ℝ)))
        (discreteGaussianTheta2Measure c) := discreteGaussianTheta2Measure_apply c ▸
      TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure (-1 / 2) _ t
    have hsum : (∑' k : ℤ, (discreteGaussianTheta2Measure c).real {k} • Real.exp (t * k)) =
        Real.exp (-t / 2) * ((∑' k : ℤ, Real.exp (-c * Real.pi * ((k : ℝ) + 1 / 2) ^ 2 +
          t * ((k : ℝ) + 1 / 2))) / theta2Real c) := by
      rw [← mul_div_assoc, ← tsum_mul_left, div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun k ↦ ?_
      rw [discreteGaussianTheta2Measure_singleton hc k, smul_eq_mul, div_eq_mul_inv,
        mul_right_comm _ _ (Real.exp (t * k)), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hmgf : (mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) t : ℂ) =
        Complex.exp (-(t : ℂ) / 2) *
          (theta2 ((t : ℂ) / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
            theta2 0 (Real.exp (-Real.pi * c))) := by
      rw [mgf, integral_countable hint, hsum, Complex.ofReal_mul, Complex.ofReal_div,
        ofReal_theta2Real hc, Complex.ofReal_tsum, Complex.ofReal_exp]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; rw [theta2_apply]; refine tsum_congr fun k ↦ ?_
        have hpos : 0 < Real.exp (-Real.pi * c) := Real.exp_pos _
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
          ← Complex.ofReal_log hpos.le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; field_simp [Complex.I_ne_zero]; push_cast; ring
    have htprod : (∏' n : ℕ, (Complex.cosh ((((n + 1 : ℕ) : ℂ) * Real.pi * c + (t : ℂ) / 2)) *
        Complex.cosh ((((n + 1 : ℕ) : ℂ) * Real.pi * c - (t : ℂ) / 2))) /
        Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c) ^ 2) = (Real.exp (F t) : ℂ) :=
      (tprod_congr fun _ ↦ by dsimp only [a]; push_cast; rfl).trans
        (tprod_cosh_eq_ofReal_exp_tsum_log hu t)
    have heq_c : (mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) t : ℂ) =
        ((Real.exp (-t / 2) * Real.cosh (t / 2) * Real.exp (F t)) : ℝ) := by
      rw [hmgf, theta2_div_theta2_zero_eq_tprod_cosh (t : ℂ) hc, htprod]
      push_cast [Complex.ofReal_exp, Complex.ofReal_cosh]; ring_nf
    rw [cgf, Complex.ofReal_injective heq_c, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (Real.exp_ne_zero _) (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]
  have hd_head1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -x / 2 + Real.log (Real.cosh (x / 2)))
      (-1 / 2 + (1 / 2 : ℝ) * (Real.sinh (t / 2) / Real.cosh (t / 2))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x / 2) (-1 / 2) t := by
      simpa [neg_div] using ((hasDerivAt_id' t).neg).div_const 2
    have h2 := (Real.hasDerivAt_cosh (t / 2)).comp (h₂ := Real.cosh) (h := fun x : ℝ ↦ x / 2) t
      ((hasDerivAt_id' t).div_const 2)
    exact (h1.add (h2.log (Real.cosh_pos _).ne')).congr_deriv
      (by dsimp only [Function.comp_def]; ring)
  have hd_head2 : HasDerivAt (deriv fun x : ℝ ↦ -x / 2 + Real.log (Real.cosh (x / 2)))
      (1 / 4 : ℝ) 0 := by
    rw [show (deriv fun x : ℝ ↦ -x / 2 + Real.log (Real.cosh (x / 2))) =
      fun t ↦ -1 / 2 + (1 / 2 : ℝ) * (Real.sinh (t / 2) / Real.cosh (t / 2)) from
      funext fun t ↦ (hd_head1 t).deriv]
    have hsh := (Real.hasDerivAt_sinh ((0 : ℝ) / 2)).comp (h₂ := Real.sinh)
      (h := fun x : ℝ ↦ x / 2) 0 ((hasDerivAt_id' (0 : ℝ)).div_const 2)
    have hch := (Real.hasDerivAt_cosh ((0 : ℝ) / 2)).comp (h₂ := Real.cosh)
      (h := fun x : ℝ ↦ x / 2) 0 ((hasDerivAt_id' (0 : ℝ)).div_const 2)
    exact (((hsh.div hch (Real.cosh_pos _).ne').const_mul (1 / 2 : ℝ)).const_add (-1 / 2))
      |>.congr_deriv (by simp [Real.cosh_zero, Real.sinh_zero]; norm_num)
  rcases hasDerivAt_tsum_log_cosh hu with ⟨hF_diff, hF_d2⟩
  have hev_sum : (deriv fun t : ℝ ↦ (-t / 2 + Real.log (Real.cosh (t / 2))) + F t) =ᶠ[𝓝 0]
      fun t : ℝ ↦ deriv (fun x ↦ -x / 2 + Real.log (Real.cosh (x / 2))) t + deriv F t :=
    hF_diff.mono fun t ht ↦ deriv_add (hd_head1 t).differentiableAt ht
  rw [discreteGaussianTheta2Measure_apply,
    variance_eq_deriv_two_cgf_zero (-1 / 2) _ (thetaWidth_pos hc),
    ← discreteGaussianTheta2Measure_apply, funext hcgf,
    ((hd_head2.add hF_d2).congr_of_eventuallyEq hev_sum).deriv]
  congr 1; rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [one_div_two_mul_cosh_sq, hexp_a]; ring

/-- Alternating Lambert series for the variance of `discreteGaussianTheta2Measure c`:
$\sigma^2(\theta_2(c)) = \frac{1}{4} + 2 \sum_{n=0}^\infty
\frac{(-1)^n (n + 1) q^{2(n+1)}}{1 - q^{2(n+1)}}$. -/
theorem variance_discreteGaussianTheta2Measure_lambert {c : ℝ} (hc : 0 < c) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) =
      1 / 4 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ n *
        ((n + 1 : ℝ) * Real.exp (-Real.pi * c) ^ (2 * (n + 1)) /
          (1 - Real.exp (-Real.pi * c) ^ (2 * (n + 1)))) := by
  set q2 : ℝ := Real.exp (-Real.pi * c) ^ 2
  have hq2 : q2 < 1 := pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])) two_ne_zero
  have hlam := (tsum_div_one_add_sq_eq_lambert (by positivity) hq2 (by positivity) hq2).2
  rw [variance_discreteGaussianTheta2Measure_lambert_sq hc]; congr 2
  exact (tsum_congr fun n ↦ by dsimp only [q2]; rw [← pow_succ', ← pow_mul]).trans
    (hlam.trans (tsum_congr fun n ↦ by dsimp only [q2]; rw [← pow_mul]))

/-! ### 5. Singular Moduli, Elliptic Alpha Function, and Evaluations at $r = 1, 2, 4$ -/

/-- Singular modulus $k_r \in (0, 1)$ solving $K(\sqrt{1 - k_r^2}) / K(k_r) = \sqrt{r}$. -/
def singularModulus (r : ℝ) : ℝ := ellipticModulusOfLattice (Real.sqrt r)
/-- Unapplied definitional unfolding of `singularModulus`. -/
theorem singularModulus_def : singularModulus = fun r : ℝ ↦
    ellipticModulusOfLattice (Real.sqrt r) := by rfl
/-- Evaluation of `singularModulus r`. -/
@[simp] theorem singularModulus_apply (r : ℝ) :
    singularModulus r = ellipticModulusOfLattice (Real.sqrt r) := by rfl

/-- For $r > 0$, `singularModulus r ∈ (0, 1)`. -/
theorem singularModulus_mem_Ioo {r : ℝ} (hr : 0 < r) : singularModulus r ∈ Set.Ioo (0 : ℝ) 1 :=
  ellipticModulusOfLattice_mem_Ioo (Real.sqrt_pos.mpr hr)

/-- Defining ratio equation $K(\sqrt{1 - k_r^2}) / K(k_r) = \sqrt{r}$ for $r > 0$. -/
theorem ellipticRatio_singularModulus {r : ℝ} (hr : 0 < r) :
    ellipticRatio (singularModulus r) = Real.sqrt r :=
  ellipticRatio_ellipticModulusOfLattice (Real.sqrt_pos.mpr hr)

private lemma singularModulus_eq_of_ellipticRatio_eq {r k : ℝ} (hr : 0 < r) (hk0 : 0 < k)
    (hk1 : k < 1) (h : ellipticRatio k = Real.sqrt r) : singularModulus r = k :=
  strictAntiOn_ellipticRatio.injOn (singularModulus_mem_Ioo hr) ⟨hk0, hk1⟩
    ((ellipticRatio_singularModulus hr).trans h.symm)

/-- Elliptic alpha function $\alpha(r, k) = \frac{\pi}{4 K(k)^2} + \sqrt{r} -
\sqrt{r} \frac{E(k)}{K(k)}$. -/
def ellipticAlpha (r k : ℝ) : ℝ :=
  Real.pi / (4 * TauCeti.Real.legendreK k ^ 2) + Real.sqrt r -
    Real.sqrt r * (TauCeti.Real.legendreEc k / TauCeti.Real.legendreK k)
/-- Unapplied definitional unfolding of `ellipticAlpha`. -/
theorem ellipticAlpha_def : ellipticAlpha = fun r k : ℝ ↦
    Real.pi / (4 * TauCeti.Real.legendreK k ^ 2) + Real.sqrt r -
      Real.sqrt r * (TauCeti.Real.legendreEc k / TauCeti.Real.legendreK k) := by rfl
/-- Evaluation of `ellipticAlpha r k`. -/
@[simp] theorem ellipticAlpha_apply (r k : ℝ) : ellipticAlpha r k =
    Real.pi / (4 * TauCeti.Real.legendreK k ^ 2) + Real.sqrt r -
      Real.sqrt r * (TauCeti.Real.legendreEc k / TauCeti.Real.legendreK k) := by rfl

/-- Variance of `discreteGaussianTheta3Measure √r` via `singularModulus r` and `ellipticAlpha`. -/
theorem variance_discreteGaussianTheta3Measure_eq_ellipticAlpha {r : ℝ} (hr : 0 < r) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (Real.sqrt r)) =
      1 / (4 * Real.pi * Real.sqrt r) +
        TauCeti.Real.legendreK (singularModulus r) ^ 2 / Real.pi ^ 2 *
          (singularModulus r ^ 2 - ellipticAlpha r (singularModulus r) / Real.sqrt r) := by
  rcases singularModulus_mem_Ioo hr with ⟨hk0, hk1⟩
  have hK := TauCeti.Real.legendreK_pos (k := singularModulus r) (by nlinarith)
  conv_lhs => rw [← ellipticRatio_singularModulus hr]
  rw [variance_discreteGaussianTheta3Measure_elliptic hk0 hk1, ellipticAlpha_apply]
  field_simp [Real.pi_ne_zero, hK.ne', (Real.sqrt_pos.mpr hr).ne']; ring

/-- Variance of `discreteGaussianTheta2Measure √r` via `singularModulus r` and `ellipticAlpha`. -/
theorem variance_discreteGaussianTheta2Measure_eq_ellipticAlpha {r : ℝ} (hr : 0 < r) :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure (Real.sqrt r)) =
      1 / (4 * Real.pi * Real.sqrt r) +
        TauCeti.Real.legendreK (singularModulus r) ^ 2 / Real.pi ^ 2 *
          (1 - ellipticAlpha r (singularModulus r) / Real.sqrt r) := by
  rcases singularModulus_mem_Ioo hr with ⟨hk0, hk1⟩
  have hK := TauCeti.Real.legendreK_pos (k := singularModulus r) (by nlinarith)
  conv_lhs => rw [← ellipticRatio_singularModulus hr]
  rw [variance_discreteGaussianTheta2Measure_elliptic hk0 hk1, ellipticAlpha_apply]
  field_simp [Real.pi_ne_zero, hK.ne', (Real.sqrt_pos.mpr hr).ne']; ring

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two,
    (Real.sqrt_lt_sqrt zero_le_two (by norm_num : (2 : ℝ) < 4)).trans_eq sqrt_four_eq_two⟩
private lemma sqrt_two_pow :
    Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 ∧ Real.sqrt 2 ^ 4 = 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  exact ⟨h2, by rw [pow_succ, h2, mul_comm],
    (by ring : Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2).trans (by rw [h2]; norm_num)⟩

/-- First singular modulus $k_1 = 1 / \sqrt{2}$. -/
theorem singularModulus_one : singularModulus 1 = 1 / Real.sqrt 2 := by
  have hk0 : 0 < 1 / Real.sqrt 2 := by positivity
  have hk1 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr sqrt_two_bounds.1
  refine singularModulus_eq_of_ellipticRatio_eq zero_lt_one hk0 hk1 ?_
  have hcomp : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    rw [show 1 - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num, Real.sqrt_sq hk0.le]
  rw [ellipticRatio_apply, hcomp, Real.sqrt_one,
    div_self (TauCeti.Real.legendreK_pos (by nlinarith)).ne']

/-- Complete elliptic integral $K(k_1) = \Gamma(1/4)^2 / (4 \sqrt{\pi})$ at $r = 1$. -/
theorem legendreK_singularModulus_one : TauCeti.Real.legendreK (singularModulus 1) =
    Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi) := by
  rw [singularModulus_one, TauCeti.Real.legendreK_one_div_sqrt_two]

/-- Elliptic alpha value at $r = 1$: $\alpha(1) = 1 / 2$. -/
theorem ellipticAlpha_one : ellipticAlpha 1 (1 / Real.sqrt 2) = 1 / 2 := by
  have hK := TauCeti.Real.legendreK_pos (k := 1 / Real.sqrt 2)
    (by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num)
  rw [ellipticAlpha_apply, Real.sqrt_one, TauCeti.Real.legendreEc_one_div_sqrt_two]
  field_simp [hK.ne']; ring

/-- Witness that $\alpha(1) = 1/2 \ne 1$. -/
theorem ellipticAlpha_one_ne_one : ellipticAlpha 1 (1 / Real.sqrt 2) ≠ 1 := by
  rw [ellipticAlpha_one]; norm_num

/-- Exact variance of `discreteGaussianTheta3Measure 1`: $\sigma^2(\theta_3(1)) = 1 / (4\pi)$. -/
theorem variance_discreteGaussianTheta3Measure_one :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure 1) = 1 / (4 * Real.pi) := by
  have h := variance_discreteGaussianTheta3Measure_eq_ellipticAlpha zero_lt_one
  rw [Real.sqrt_one, singularModulus_one, ellipticAlpha_one, div_pow, one_pow,
    Real.sq_sqrt zero_le_two] at h; simpa using h

/-- Exact variance $\sigma^2(\theta_2(1)) = (8\pi^2 + \Gamma(1/4)^4) / (32\pi^3)$ ($r = 1$). -/
theorem variance_discreteGaussianTheta2Measure_one :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure 1) =
      (8 * Real.pi ^ 2 + Real.Gamma (1 / 4) ^ 4) / (32 * Real.pi ^ 3) := by
  have h := variance_discreteGaussianTheta2Measure_eq_ellipticAlpha zero_lt_one
  rw [Real.sqrt_one, legendreK_singularModulus_one, singularModulus_one, ellipticAlpha_one] at h
  rw [h, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp [Real.pi_ne_zero]; ring

private lemma landen_two :
    0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 ∧
      TauCeti.Real.legendreK (Real.sqrt (1 - (Real.sqrt 2 - 1) ^ 2)) =
        Real.sqrt 2 * TauCeti.Real.legendreK (Real.sqrt 2 - 1) ∧
      TauCeti.Real.legendreEc (Real.sqrt (1 - (Real.sqrt 2 - 1) ^ 2)) =
        (2 * TauCeti.Real.legendreEc (Real.sqrt 2 - 1) -
          2 * (Real.sqrt 2 - 1) * TauCeti.Real.legendreK (Real.sqrt 2 - 1)) / Real.sqrt 2 := by
  rcases sqrt_two_bounds with ⟨hs1, hs2⟩; rcases sqrt_two_pow with ⟨hp2, _, _⟩
  set k₂ : ℝ := Real.sqrt 2 - 1
  have hk0 : 0 < k₂ := by dsimp only [k₂]; linarith
  have hk1 : k₂ < 1 := by dsimp only [k₂]; linarith
  have h1k : 1 + k₂ = Real.sqrt 2 := by dsimp only [k₂]; ring
  have h1mk2 : 1 - k₂ ^ 2 = 2 * k₂ := by dsimp only [k₂]; ring_nf; rw [hp2]; ring
  have harg : 2 * Real.sqrt k₂ / (1 + k₂) = Real.sqrt (1 - k₂ ^ 2) := by
    rw [h1k, h1mk2, Real.sqrt_mul zero_le_two, div_eq_iff (by positivity)]; ring_nf; rw [hp2]
  have hK := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hk0.le hk1
  have hE := TauCeti.Real.legendreEc_two_mul_sqrt_div_one_add hk0.le hk1
  rw [harg, h1k] at hK hE; nth_rw 2 [h1mk2] at hE; exact ⟨hk0, hk1, hK, hE⟩

/-- Second singular modulus $k_2 = \sqrt{2} - 1$. -/
theorem singularModulus_two : singularModulus 2 = Real.sqrt 2 - 1 := by
  rcases landen_two with ⟨hk0, hk1, hK, _⟩
  refine singularModulus_eq_of_ellipticRatio_eq zero_lt_two hk0 hk1 ?_
  rw [ellipticRatio_apply, hK,
    mul_div_cancel_right₀ _ (TauCeti.Real.legendreK_pos (by nlinarith)).ne']

/-- Elliptic alpha value at $r = 2$: $\alpha(2) = \sqrt{2} - 1$. -/
theorem ellipticAlpha_two : ellipticAlpha 2 (Real.sqrt 2 - 1) = Real.sqrt 2 - 1 := by
  rcases landen_two with ⟨hk0, hk1, hK, hE⟩; rcases sqrt_two_pow with ⟨hp2, hp3, _⟩
  have hK_pos := TauCeti.Real.legendreK_pos (k := Real.sqrt 2 - 1) (by nlinarith)
  have hleg := TauCeti.Real.legendre_relation hk0 hk1; rw [hK, hE] at hleg
  field_simp [(by positivity : Real.sqrt 2 ≠ 0)] at hleg
  have hleg2 := congrArg (Real.sqrt 2 * ·) hleg
  have hpi : Real.pi = 4 * Real.sqrt 2 * TauCeti.Real.legendreEc (Real.sqrt 2 - 1) *
      TauCeti.Real.legendreK (Real.sqrt 2 - 1) -
      4 * TauCeti.Real.legendreK (Real.sqrt 2 - 1) ^ 2 := by
    ring_nf at hleg2 ⊢; simp only [hp2, hp3] at hleg2 ⊢; linarith
  rw [ellipticAlpha_apply, hpi]; field_simp [hK_pos.ne']; ring

private lemma landen_four :
    0 < 3 - 2 * Real.sqrt 2 ∧ 3 - 2 * Real.sqrt 2 < 1 ∧
      2 * Real.sqrt (3 - 2 * Real.sqrt 2) / (1 + (3 - 2 * Real.sqrt 2)) = 1 / Real.sqrt 2 := by
  rcases sqrt_two_bounds with ⟨hs1, hs2⟩; rcases sqrt_two_pow with ⟨hp2, _, _⟩
  set k₄ : ℝ := 3 - 2 * Real.sqrt 2
  have hk4_sq : k₄ = (Real.sqrt 2 - 1) ^ 2 := by dsimp only [k₄]; ring_nf; rw [hp2]; ring
  refine ⟨by rw [hk4_sq]; positivity, by rw [hk4_sq]; nlinarith, ?_⟩
  rw [hk4_sq, Real.sqrt_sq (by linarith), ← hk4_sq]; dsimp only [k₄]
  field_simp [(by linarith : 1 + (3 - 2 * Real.sqrt 2) ≠ 0)]; ring_nf; rw [hp2]; ring

/-- Fourth singular modulus $k_4 = 3 - 2\sqrt{2}$. -/
theorem singularModulus_four : singularModulus 4 = 3 - 2 * Real.sqrt 2 := by
  rcases landen_four with ⟨hk4_0, hk4_1, harg4⟩
  rcases sqrt_two_bounds with ⟨hs1, _⟩; rcases sqrt_two_pow with ⟨hp2, hp3, hp4⟩
  set k₁ : ℝ := 1 / Real.sqrt 2; set k₄ : ℝ := 3 - 2 * Real.sqrt 2
  have hk1_0 : 0 < k₁ := by positivity
  have hk1_1 : k₁ < 1 := (div_lt_one (by positivity)).mpr hs1
  have harg1 : 2 * Real.sqrt k₁ / (1 + k₁) = Real.sqrt (1 - k₄ ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt k₁ / (1 + k₁))]
    congr 1; rw [div_pow, mul_pow, Real.sq_sqrt hk1_0.le]; dsimp only [k₁, k₄]
    field_simp [(by positivity : Real.sqrt 2 ≠ 0), (by positivity : Real.sqrt 2 + 1 ≠ 0)]
    ring_nf; simp only [hp2, hp3, hp4]; ring
  have hK14 := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hk4_0.le hk4_1; rw [harg4] at hK14
  have hK4' := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hk1_0.le hk1_1; rw [harg1] at hK4'
  refine singularModulus_eq_of_ellipticRatio_eq (by norm_num) hk4_0 hk4_1 ?_
  rw [ellipticRatio_apply, hK4', hK14, ← mul_assoc,
    mul_div_cancel_right₀ _ (TauCeti.Real.legendreK_pos (by nlinarith)).ne', sqrt_four_eq_two]
  dsimp only [k₁, k₄]; field_simp [(by positivity : Real.sqrt 2 ≠ 0)]; ring_nf; rw [hp2]; ring

/-- Complete elliptic integral $K(k_4) = \frac{\sqrt{2}+1}{8\sqrt{2}\sqrt{\pi}}\Gamma(1/4)^2$. -/
theorem legendreK_singularModulus_four : TauCeti.Real.legendreK (singularModulus 4) =
    (Real.sqrt 2 + 1) / (8 * Real.sqrt 2 * Real.sqrt Real.pi) * Real.Gamma (1 / 4) ^ 2 := by
  rcases landen_four with ⟨hk4_0, hk4_1, harg4⟩; rcases sqrt_two_pow with ⟨hp2, _, _⟩
  set k₄ : ℝ := 3 - 2 * Real.sqrt 2
  have hK14 := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hk4_0.le hk4_1
  rw [harg4, TauCeti.Real.legendreK_one_div_sqrt_two] at hK14; rw [singularModulus_four]
  have hmul : (1 + k₄) * ((Real.sqrt 2 + 1) / (8 * Real.sqrt 2 * Real.sqrt Real.pi) *
      Real.Gamma (1 / 4) ^ 2) = Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi) := by
    dsimp only [k₄]; field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring_nf; simp only [hp2]; ring
  exact mul_left_cancel₀ (by linarith : 1 + k₄ ≠ 0) (hK14.symm.trans hmul.symm)

/-- Elliptic alpha value at $r = 4$: $\alpha(4) = 2 (\sqrt{2} - 1)^2$. -/
theorem ellipticAlpha_four : ellipticAlpha 4 (3 - 2 * Real.sqrt 2) = 2 * (Real.sqrt 2 - 1) ^ 2 := by
  rcases landen_four with ⟨hk4_0, hk4_1, harg4⟩; rcases sqrt_two_pow with ⟨hp2, _, _⟩
  set k₄ : ℝ := 3 - 2 * Real.sqrt 2
  have hK4 := TauCeti.Real.legendreK_pos (k := k₄) (by nlinarith)
  have hK14 := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hk4_0.le hk4_1
  have hE14 := TauCeti.Real.legendreEc_two_mul_sqrt_div_one_add hk4_0.le hk4_1
  rw [harg4] at hK14 hE14; rw [TauCeti.Real.legendreEc_one_div_sqrt_two, hK14] at hE14
  rw [ellipticAlpha_apply, sqrt_four_eq_two]
  field_simp [hK4.ne', (by linarith : 1 + k₄ ≠ 0)] at hE14 ⊢
  have hrel : Real.pi + TauCeti.Real.legendreK k₄ ^ 2 * 2 * 4 -
      TauCeti.Real.legendreK k₄ * 2 * 4 * TauCeti.Real.legendreEc k₄ =
      2 * (1 - k₄) ^ 2 * TauCeti.Real.legendreK k₄ ^ 2 := by linear_combination (1 / 2) * hE14
  rw [hrel]; dsimp only [k₄]; ring

/-- Exact variance $\sigma^2(\theta_2(2)) = (8\pi^2 + (\sqrt{2}+1)\Gamma(1/4)^4)/(64\pi^3)$. -/
theorem variance_discreteGaussianTheta2Measure_two :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure 2) =
      (8 * Real.pi ^ 2 + (Real.sqrt 2 + 1) * Real.Gamma (1 / 4) ^ 4) / (64 * Real.pi ^ 3) := by
  rcases sqrt_two_pow with ⟨hp2, _, hp4⟩
  have h := variance_discreteGaussianTheta2Measure_eq_ellipticAlpha (by norm_num : (0 : ℝ) < 4)
  rw [sqrt_four_eq_two, legendreK_singularModulus_four, singularModulus_four,
    ellipticAlpha_four] at h
  rw [h, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, hp2]
  field_simp [Real.pi_ne_zero]; ring_nf; simp only [hp2, hp4]; ring

/-- Exact variance $\sigma^2(\theta_3(2)) = \frac{1}{8\pi} -
\frac{4(\sqrt{2} - 1)\Gamma(5/4)^4}{\pi^3}$ ($r = 4$). -/
theorem variance_discreteGaussianTheta3Measure_two :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure 2) =
      1 / (8 * Real.pi) - 4 * (Real.sqrt 2 - 1) * Real.Gamma (5 / 4) ^ 4 / Real.pi ^ 3 := by
  rcases sqrt_two_pow with ⟨hp2, hp3, hp4⟩
  have hG : Real.Gamma (5 / 4) = 1 / 4 * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h := variance_discreteGaussianTheta3Measure_eq_ellipticAlpha (by norm_num : (0 : ℝ) < 4)
  rw [sqrt_four_eq_two, legendreK_singularModulus_four, singularModulus_four,
    ellipticAlpha_four] at h
  rw [h, hG, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, hp2]
  field_simp [Real.pi_ne_zero]; ring_nf; simp only [hp2, hp3, hp4]; ring

end Papers.arxiv_2303_05942
