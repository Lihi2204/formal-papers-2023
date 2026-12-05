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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.BrownianMotion.BridgeSupremum
public import Papers.arxiv_2303_05942.BesselExitHitting
public import Papers.arxiv_2303_05942.DiscreteGaussianDuality

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
import TauCeti.Probability.Distributions.DiscreteGaussian.Moments

/-!
# Shannon Entropy Duality and Kolmogorov Distribution via Discrete Gaussian Theta Laws

Second part of Section 7.3 (`main.tex:1381-1457`) of Salminen and Vignat (`arXiv:2303.05942v1`):

1. **Discrete Shannon entropy and lemniscatic minimum**
   (`shannonEntropy_discreteGaussianTheta3Measure_elliptic`, `shannonEntropy_add_complementary`,
   `strictConvexOn_theta3DualEntropySum`, `theta3DualEntropySum_one_div_sqrt_two`,
   `theta3DualEntropySum_min_iff`): closed form of `InformationTheory.shannonEntropy` for
   $\theta_3(k)$, complementary duality sum $h(X_k) + h(X_{k'}) = \frac{1}{2} + \frac{1}{2}\log
   \left(\frac{4}{\pi^2} K(k) K(k')\right)$, strict convexity on $(0, 1)$, and unique global
   minimum at $k = 1/\sqrt{2}$ equal to $\frac{1}{2} + \frac{1}{2}\log\left(\frac{\pi}{
   \Gamma(3/4)^4}\right)$.
2. **Kolmogorov distribution and density** (`brownianBridge_sup_Ico_lt_eq_kolmogorovSmirnovCdf`,
   `kolmogorovSmirnovCdf_elliptic`, `hasDerivAt_kolmogorovSmirnovCdf`,
   `deriv_kolmogorovSmirnovCdf_eq_moment_theta3`, `repaired_kolmogorov_density`,
   `erratum_kolmogorov_density_counterexample`): open-horizon strict supremum formula `(Br2)` for
   the Brownian bridge, elliptic representation of $F(h)$, alternating second-moment formula for
   $F'(h)$, counterexample refuting the printed elliptic density formula (`main.tex:1422`) at
   $k = 1/\sqrt{2}$, and sharp repaired elliptic closed forms via `theorem_prop52_CDF`.
-/

public section

noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set Finset
open scoped Real ENNReal NNReal

namespace Papers.arxiv_2303_05942

/-! ### 3. Discrete Shannon Entropy, Duality Sum, Strict Convexity, and Lemniscatic Minimum -/

/-- Closed form for the real-valued discrete Shannon entropy of `discreteGaussianTheta3Measure c`
($c > 0$):
$H(\theta_3(c)) = \log\theta_3(0, e^{-\pi c}) + c\pi\,\sigma^2(\theta_3(c))$. -/
theorem shannonEntropy_discreteGaussianTheta3Measure_toReal {c : ℝ} (hc : 0 < c) :
    (InformationTheory.shannonEntropy (discreteGaussianTheta3Measure c)).toReal =
      Real.log (theta3Real c) +
        c * Real.pi * variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) := by
  have hP := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  let g : ℤ → ℝ := fun n ↦
    Real.negMulLog ((discreteGaussianTheta3Measure c).real {n})
  have hp_pos : ∀ n : ℤ, 0 < (discreteGaussianTheta3Measure c).real {n} := fun n ↦ by
    rw [discreteGaussianTheta3Measure_singleton hc n]
    exact div_pos (Real.exp_pos _) (theta3Real_pos hc)
  have hp_le1 : ∀ n : ℤ, (discreteGaussianTheta3Measure c).real {n} ≤ 1 :=
    fun n ↦ measureReal_le_one
  have hg_nn : ∀ n : ℤ, 0 ≤ g n := fun n ↦
    Real.negMulLog_nonneg (hp_pos n).le (hp_le1 n)
  have hg_eq : ∀ n : ℤ, g n =
      (discreteGaussianTheta3Measure c).real {n} *
        (Real.log (theta3Real c) + c * Real.pi * (n : ℝ) ^ 2) := fun n ↦ by
    dsimp only [g]
    rw [Real.negMulLog, discreteGaussianTheta3Measure_singleton hc n,
      Real.log_div (Real.exp_ne_zero _) (theta3Real_pos hc).ne', Real.log_exp]
    ring
  have hint_sq : Integrable (fun n : ℤ ↦ (n : ℝ) ^ 2) (discreteGaussianTheta3Measure c) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure 0 _ 2
  have hint_lin : Integrable (fun n : ℤ ↦ Real.log (theta3Real c) + c * Real.pi * (n : ℝ) ^ 2)
      (discreteGaussianTheta3Measure c) :=
    (integrable_const _).add (hint_sq.const_mul _)
  have hg_sum : Summable g :=
    (summable_measureReal_mul_of_integrable hint_lin).congr fun n ↦ (hg_eq n).symm
  rw [InformationTheory.shannonEntropy_def,
    ← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum,
    ENNReal.toReal_ofReal (tsum_nonneg hg_nn)]
  have htsum_int : (∑' n : ℤ, g n) =
      ∫ n : ℤ, (Real.log (theta3Real c) + c * Real.pi * (n : ℝ) ^ 2)
        ∂discreteGaussianTheta3Measure c := by
    rw [integral_countable hint_lin]
    exact tsum_congr fun n ↦ by rw [smul_eq_mul, hg_eq n]
  rw [htsum_int, integral_add (integrable_const _) (hint_sq.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    variance_of_integral_eq_zero (by fun_prop) (integral_discreteGaussianTheta3Measure hc)]

/-- Elliptic-modulus formula for the discrete Shannon entropy of
`discreteGaussianTheta3Measure (ellipticRatio k)` ($k \in (0, 1)$, $k' = \sqrt{1 - k^2}$):
$$h(X_k) = \frac{1}{2}\log\left(\frac{2}{\pi} K(k)\right) +
\pi K(k) K(k') \frac{\sigma^2(X_k)}{K(k)^2}.$$ -/
theorem shannonEntropy_discreteGaussianTheta3Measure_elliptic {k : ℝ} (hk0 : 0 < k)
    (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    (InformationTheory.shannonEntropy (discreteGaussianTheta3Measure (ellipticRatio k))).toReal =
      (1 / 2) * Real.log (2 / Real.pi * TauCeti.Real.legendreK k) +
        Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK k' *
          (variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (ellipticRatio k)) /
            TauCeti.Real.legendreK k ^ 2) := by
  intro k'
  have hc := ellipticRatio_pos hk0 hk1
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  rw [shannonEntropy_discreteGaussianTheta3Measure_toReal hc, theta3Real_ellipticRatio hk0 hk1,
    Real.log_sqrt (by positivity)]
  have h2 : ellipticRatio k * Real.pi *
        variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (ellipticRatio k)) =
      Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK k' *
        (variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (ellipticRatio k)) /
          TauCeti.Real.legendreK k ^ 2) := by
    rw [ellipticRatio_apply]
    dsimp only [k']
    field_simp [hK.ne']
  linarith

/-- Sum of Shannon entropies of two $\theta_3$-distributed random variables with complementary
moduli $k \in (0, 1)$ and $k' = \sqrt{1 - k^2}$, as a function of $k$:
$$h(X_k) + h(X_{k'}) = \frac{1}{2} + \frac{1}{2}\log\left(\frac{4}{\pi^2} K(k) K(k')\right).$$ -/
def theta3DualEntropySum (k : ℝ) : ℝ :=
  1 / 2 + (1 / 2) * Real.log
    (4 / Real.pi ^ 2 * TauCeti.Real.legendreK k * TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)))

/-- Definitional unfolding of `theta3DualEntropySum`. -/
theorem theta3DualEntropySum_def : theta3DualEntropySum = fun k : ℝ ↦
    1 / 2 + (1 / 2) * Real.log
      (4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
        TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2))) := by rfl

/-- Pointwise evaluation of `theta3DualEntropySum`. -/
@[simp] theorem theta3DualEntropySum_apply (k : ℝ) : theta3DualEntropySum k =
    1 / 2 + (1 / 2) * Real.log
      (4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
        TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2))) := by rfl

/-- Complementary Shannon-entropy duality identity for $k \in (0, 1)$ and $k' = \sqrt{1 - k^2}$:
$h(X_k) + h(X_{k'}) = \mathrm{theta3DualEntropySum}(k)$. -/
theorem shannonEntropy_add_complementary {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    (InformationTheory.shannonEntropy (discreteGaussianTheta3Measure (ellipticRatio k))).toReal +
      (InformationTheory.shannonEntropy
        (discreteGaussianTheta3Measure (ellipticRatio k'))).toReal =
      theta3DualEntropySum k := by
  intro k'
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, hcomp, _⟩
  have h1 := shannonEntropy_discreteGaussianTheta3Measure_elliptic hk0 hk1
  have h2 := shannonEntropy_discreteGaussianTheta3Measure_elliptic hk'0 hk'1
  dsimp only at h1 h2
  rw [hcomp] at h2
  have hrec := corollary_DU2_REC1 hk0 hk1
  dsimp only at hrec
  rw [centralMoment_two_eq_variance (by fun_prop),
    centralMoment_two_eq_variance (by fun_prop)] at hrec
  dsimp only [k'] at *
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK' : 0 < TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) :=
    TauCeti.Real.legendreK_pos (by rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
  have hvar_sum :
      Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) *
          (variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (ellipticRatio k)) /
            TauCeti.Real.legendreK k ^ 2) +
        Real.pi * TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) * TauCeti.Real.legendreK k *
          (variance (Int.cast : ℤ → ℝ)
              (discreteGaussianTheta3Measure (ellipticRatio (Real.sqrt (1 - k ^ 2)))) /
            TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) ^ 2) = 1 / 2 := by
    calc Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) *
            (variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (ellipticRatio k)) /
              TauCeti.Real.legendreK k ^ 2) +
          Real.pi * TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) * TauCeti.Real.legendreK k *
            (variance (Int.cast : ℤ → ℝ)
                (discreteGaussianTheta3Measure (ellipticRatio (Real.sqrt (1 - k ^ 2)))) /
              TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) ^ 2)
        = Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) *
            (variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (ellipticRatio k)) /
              TauCeti.Real.legendreK k ^ 2 +
            variance (Int.cast : ℤ → ℝ)
                (discreteGaussianTheta3Measure (ellipticRatio (Real.sqrt (1 - k ^ 2)))) /
              TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) ^ 2) := by ring
      _ = Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) *
            (1 / (2 * Real.pi * TauCeti.Real.legendreK k *
              TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)))) := by
            rw [hrec]
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero, hK.ne', hK'.ne']
  have hlog_sum :
      (1 / 2) * Real.log (2 / Real.pi * TauCeti.Real.legendreK k) +
        (1 / 2) * Real.log (2 / Real.pi * TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2))) =
      (1 / 2) * Real.log (4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
        TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2))) := by
    rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
    congr 2; ring
  rw [h1, h2, theta3DualEntropySum_apply]
  linarith

private lemma legendreEc_le_one_sub_half_sq_mul_legendreK {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    TauCeti.Real.legendreEc u ≤ (1 - u ^ 2 / 2) * TauCeti.Real.legendreK u := by
  let φ : ℝ → ℝ := fun x ↦
    (1 - x ^ 2 / 2) * TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x
  have hφ_deriv_pos : ∀ x ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt φ
        (x / (2 * (1 - x ^ 2)) *
          (TauCeti.Real.legendreEc x - (1 - x ^ 2) * TauCeti.Real.legendreK x)) x :=
    fun x ⟨hx0, hxu⟩ ↦ by
      have hx1 : x < 1 := hxu.trans hu1
      have hx_sq : x ^ 2 < 1 := by nlinarith
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / 2) (-x) x := by
        refine (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).congr_deriv ?_; ring
      refine ((hd1.mul (TauCeti.Real.hasDerivAt_legendreK hx_sq)).sub
        (TauCeti.Real.hasDerivAt_legendreEc hx_sq)).congr_deriv ?_
      have h1mx : 1 - x ^ 2 ≠ 0 := by linarith
      field_simp [hx0.ne', h1mx]; ring
  have hφ_deriv0 : HasDerivAt φ 0 0 := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / 2) 0 0 := by
      refine (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).const_sub 1).congr_deriv ?_; norm_num
    exact ((hd1.mul TauCeti.Real.hasDerivAt_legendreK_zero).sub
      TauCeti.Real.hasDerivAt_legendreEc_zero).congr_deriv (by norm_num)
  have hcont : ContinuousOn φ (Set.Icc 0 u) := fun x ⟨hx0, hxu⟩ ↦ by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · exact hφ_deriv0.continuousAt.continuousWithinAt
    · rcases eq_or_lt_of_le hxu with rfl | hx_lt
      · have hx_sq : x ^ 2 < 1 := by nlinarith
        have hd1 : ContinuousAt (fun y : ℝ ↦ 1 - y ^ 2 / 2) x := by fun_prop
        exact ((hd1.mul (TauCeti.Real.hasDerivAt_legendreK hx_sq).continuousAt).sub
          (TauCeti.Real.hasDerivAt_legendreEc hx_sq).continuousAt).continuousWithinAt
      · exact (hφ_deriv_pos x ⟨hx_pos, hx_lt⟩).continuousAt.continuousWithinAt
  have hmono : MonotoneOn φ (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (hφ_deriv_pos x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      rintro x ⟨hx0, hxu⟩
      rw [(hφ_deriv_pos x ⟨hx0, hxu⟩).deriv]
      have hx1 : x < 1 := hxu.trans hu1
      have hx_sq : x ^ 2 < 1 := by nlinarith
      have h1mx : 0 < 1 - x ^ 2 := by linarith
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (TauCeti.Real.one_sub_sq_mul_legendreK_le_legendreEc hx_sq))
  have h0u : φ 0 ≤ φ u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
  have hφ0 : φ 0 = 0 := by
    simp [φ, TauCeti.Real.legendreK_zero, TauCeti.Real.legendreEc_zero]
  rw [hφ0] at h0u
  dsimp only [φ] at h0u
  linarith

private lemma hasDerivAt_theta3DualEntropySum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    HasDerivAt theta3DualEntropySum
      ((1 / 2) *
        ((TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) /
            (k * (1 - k ^ 2) * TauCeti.Real.legendreK k) -
          (TauCeti.Real.legendreEc k' - k ^ 2 * TauCeti.Real.legendreK k') /
            (k * (1 - k ^ 2) * TauCeti.Real.legendreK k'))) k := by
  intro k'
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, _⟩
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have h1mk2 : 0 < 1 - k ^ 2 := by linarith
  have hk'_sq_eq : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1mk2.le
  have hk'_sq : k' ^ 2 < 1 := by rw [hk'_sq_eq]; nlinarith
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk_sq
  have hK' : 0 < TauCeti.Real.legendreK k' := TauCeti.Real.legendreK_pos hk'_sq
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-k / k') k :=
    (HasDerivAt.sqrt ((hasDerivAt_pow 2 k).const_sub 1) h1mk2.ne').congr_deriv
      (by dsimp only [k']; field_simp [hk'0.ne']; ring)
  have hd_log1 : HasDerivAt (fun x : ℝ ↦ Real.log (TauCeti.Real.legendreK x))
      ((TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) /
        (k * (1 - k ^ 2) * TauCeti.Real.legendreK k)) k :=
    ((TauCeti.Real.hasDerivAt_legendreK hk_sq).log hK.ne').congr_deriv
      (by field_simp [hk0.ne', h1mk2.ne', hK.ne'])
  have hd_log2 : HasDerivAt (fun x : ℝ ↦ Real.log (TauCeti.Real.legendreK (Real.sqrt (1 - x ^ 2))))
      (-(TauCeti.Real.legendreEc k' - k ^ 2 * TauCeti.Real.legendreK k') /
        (k * (1 - k ^ 2) * TauCeti.Real.legendreK k')) k := by
    refine (((TauCeti.Real.hasDerivAt_legendreK hk'_sq).comp k hd_sqrt).log hK'.ne').congr_deriv ?_
    simp only [Function.comp_def, show Real.sqrt (1 - k ^ 2) = k' from rfl]
    rw [show 1 - k' ^ 2 = k ^ 2 by linarith [hk'_sq_eq], ← hk'_sq_eq]
    field_simp [hk0.ne', hk'0.ne', hK'.ne']
  have hev : theta3DualEntropySum =ᶠ[𝓝 k] fun x : ℝ ↦
      1 / 2 + (1 / 2) * (Real.log (4 / Real.pi ^ 2) + Real.log (TauCeti.Real.legendreK x) +
        Real.log (TauCeti.Real.legendreK (Real.sqrt (1 - x ^ 2)))) := by
    filter_upwards [Ioo_mem_nhds hk0 hk1] with x ⟨hx0, hx1⟩
    have hKx : 0 < TauCeti.Real.legendreK x := TauCeti.Real.legendreK_pos (by nlinarith)
    have hKx' : 0 < TauCeti.Real.legendreK (Real.sqrt (1 - x ^ 2)) :=
      TauCeti.Real.legendreK_pos (by rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
    rw [theta3DualEntropySum_apply, Real.log_mul (by positivity) hKx'.ne',
      Real.log_mul (by positivity) hKx.ne']
  refine ((((hasDerivAt_const k (Real.log (4 / Real.pi ^ 2))).add hd_log1).add hd_log2).const_mul
    (1 / 2) |>.const_add (1 / 2) |>.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

private lemma pos_of_nonneg_of_add_pos {A B c₁ c₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hc1 : 0 < c₁) (hc2 : 0 < c₂) : 0 < c₁ * A + c₂ * B := by
  rcases lt_or_eq_of_le hA with hA' | rfl
  · have : 0 ≤ c₂ * B := mul_nonneg hc2.le hB
    have : 0 < c₁ * A := mul_pos hc1 hA'
    linarith
  · rw [zero_add] at hAB
    have : 0 < c₂ * B := mul_pos hc2 hAB
    linarith

private lemma deriv2_theta3DualEntropySum_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < deriv^[2] theta3DualEntropySum k := by
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, _⟩
  set k' : ℝ := Real.sqrt (1 - k ^ 2)
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have h1mk2 : 0 < 1 - k ^ 2 := by linarith
  have hk'_sq_eq : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1mk2.le
  have hk'_sq : k' ^ 2 < 1 := by rw [hk'_sq_eq]; nlinarith
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk_sq
  have hK' : 0 < TauCeti.Real.legendreK k' := TauCeti.Real.legendreK_pos hk'_sq
  let q₁ : ℝ → ℝ := fun x ↦
    (TauCeti.Real.legendreEc x - (1 - x ^ 2) * TauCeti.Real.legendreK x) /
      (x * (1 - x ^ 2) * TauCeti.Real.legendreK x)
  let q₂ : ℝ → ℝ := fun x ↦
    (TauCeti.Real.legendreEc (Real.sqrt (1 - x ^ 2)) -
      x ^ 2 * TauCeti.Real.legendreK (Real.sqrt (1 - x ^ 2))) /
      (x * (1 - x ^ 2) * TauCeti.Real.legendreK (Real.sqrt (1 - x ^ 2)))
  have hq1_d : HasDerivAt q₁
      (((1 + k ^ 2) * TauCeti.Real.legendreEc k * TauCeti.Real.legendreK k -
          TauCeti.Real.legendreEc k ^ 2 - k ^ 2 * (1 - k ^ 2) * TauCeti.Real.legendreK k ^ 2) /
        (k ^ 2 * (1 - k ^ 2) ^ 2 * TauCeti.Real.legendreK k ^ 2)) k := by
    have hd_num : HasDerivAt
        (fun x : ℝ ↦ TauCeti.Real.legendreEc x - (1 - x ^ 2) * TauCeti.Real.legendreK x)
        (k * TauCeti.Real.legendreK k) k := by
      refine ((TauCeti.Real.hasDerivAt_legendreEc hk_sq).sub
        (((hasDerivAt_pow 2 k).const_sub 1).mul
          (TauCeti.Real.hasDerivAt_legendreK hk_sq))).congr_deriv ?_
      field_simp [hk0.ne', h1mk2.ne']; ring
    have hd_den : HasDerivAt
        (fun x : ℝ ↦ x * (1 - x ^ 2) * TauCeti.Real.legendreK x)
        (TauCeti.Real.legendreEc k - 2 * k ^ 2 * TauCeti.Real.legendreK k) k := by
      refine (((hasDerivAt_id k).mul ((hasDerivAt_pow 2 k).const_sub 1)).mul
        (TauCeti.Real.hasDerivAt_legendreK hk_sq)).congr_deriv ?_
      simp only [Pi.mul_apply, id_eq]; field_simp [hk0.ne', h1mk2.ne']; ring
    refine (hd_num.div hd_den (by positivity)).congr_deriv ?_
    field_simp [hk0.ne', h1mk2.ne', hK.ne']; ring
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-k / k') k :=
    (HasDerivAt.sqrt ((hasDerivAt_pow 2 k).const_sub 1) h1mk2.ne').congr_deriv
      (by dsimp only [k']; field_simp [hk'0.ne']; ring)
  have hq2_d : HasDerivAt q₂
      (-(((1 - k ^ 2) * TauCeti.Real.legendreEc k' * TauCeti.Real.legendreK k' -
          TauCeti.Real.legendreEc k' ^ 2 + k ^ 4 * TauCeti.Real.legendreK k' ^ 2) /
        (k ^ 2 * (1 - k ^ 2) ^ 2 * TauCeti.Real.legendreK k' ^ 2))) k := by
    have hd_num : HasDerivAt
        (fun x : ℝ ↦ TauCeti.Real.legendreEc (Real.sqrt (1 - x ^ 2)) -
          x ^ 2 * TauCeti.Real.legendreK (Real.sqrt (1 - x ^ 2)))
        (-k * TauCeti.Real.legendreK k') k := by
      refine (((TauCeti.Real.hasDerivAt_legendreEc hk'_sq).comp k hd_sqrt).sub
        ((hasDerivAt_pow 2 k).mul
          ((TauCeti.Real.hasDerivAt_legendreK hk'_sq).comp k hd_sqrt))).congr_deriv ?_
      simp only [Function.comp_def, show Real.sqrt (1 - k ^ 2) = k' from rfl]
      rw [show 1 - k' ^ 2 = k ^ 2 by linarith [hk'_sq_eq]]
      field_simp [hk0.ne', hk'0.ne']
      rw [hk'_sq_eq]; ring
    have hd_den : HasDerivAt
        (fun x : ℝ ↦ x * (1 - x ^ 2) * TauCeti.Real.legendreK (Real.sqrt (1 - x ^ 2)))
        ((1 - 2 * k ^ 2) * TauCeti.Real.legendreK k' - TauCeti.Real.legendreEc k') k := by
      refine (((hasDerivAt_id k).mul ((hasDerivAt_pow 2 k).const_sub 1)).mul
        ((TauCeti.Real.hasDerivAt_legendreK hk'_sq).comp k hd_sqrt)).congr_deriv ?_
      simp only [Pi.mul_apply, id_eq, Function.comp_def, show Real.sqrt (1 - k ^ 2) = k' from rfl]
      rw [show 1 - k' ^ 2 = k ^ 2 by linarith [hk'_sq_eq]]
      field_simp [hk0.ne', hk'0.ne']
      rw [hk'_sq_eq]; ring
    refine (hd_num.div hd_den (by rw [show Real.sqrt (1 - k ^ 2) = k' from rfl]; positivity)
      |>.congr_deriv ?_)
    rw [show Real.sqrt (1 - k ^ 2) = k' from rfl]
    field_simp [hk0.ne', h1mk2.ne', hK'.ne']; ring
  have hev : deriv theta3DualEntropySum =ᶠ[𝓝 k] fun x : ℝ ↦ (1 / 2) * (q₁ x - q₂ x) := by
    filter_upwards [Ioo_mem_nhds hk0 hk1] with x ⟨hx0, hx1⟩
    exact (hasDerivAt_theta3DualEntropySum hx0 hx1).deriv
  have hd2 := (((hq1_d.sub hq2_d).const_mul (1 / 2)).congr_of_eventuallyEq hev).deriv
  change 0 < deriv (deriv theta3DualEntropySum) k
  rw [hd2]
  have hnum1_pos : 0 < (1 + k ^ 2) * TauCeti.Real.legendreEc k * TauCeti.Real.legendreK k -
      TauCeti.Real.legendreEc k ^ 2 - k ^ 2 * (1 - k ^ 2) * TauCeti.Real.legendreK k ^ 2 := by
    set E := TauCeti.Real.legendreEc k
    set K := TauCeti.Real.legendreK k
    have hlo : 0 ≤ E - (1 - k ^ 2) * K :=
      sub_nonneg.mpr (TauCeti.Real.one_sub_sq_mul_legendreK_le_legendreEc hk_sq)
    have hhi : 0 ≤ K - E :=
      sub_nonneg.mpr ((TauCeti.Real.legendreEc_le_pi_div_two k).trans
        (TauCeti.Real.pi_div_two_le_legendreK hk_sq))
    have hlin_pos : 0 < k ^ 2 * (1 - k ^ 2) * K * (K - E) +
        k ^ 4 * K * (E - (1 - k ^ 2) * K) :=
      pos_of_nonneg_of_add_pos hhi hlo
        (by rw [show (K - E) + (E - (1 - k ^ 2) * K) = k ^ 2 * K by ring]; positivity)
        (by positivity) (by positivity)
    have hquad_nn : 0 ≤ k ^ 2 * (K - E) * (E - (1 - k ^ 2) * K) :=
      mul_nonneg (mul_nonneg (sq_nonneg k) hhi) hlo
    have hid : k ^ 2 * ((1 + k ^ 2) * E * K - E ^ 2 - k ^ 2 * (1 - k ^ 2) * K ^ 2) =
        k ^ 2 * (K - E) * (E - (1 - k ^ 2) * K) +
          (k ^ 2 * (1 - k ^ 2) * K * (K - E) + k ^ 4 * K * (E - (1 - k ^ 2) * K)) := by ring
    have hmul_pos : 0 < k ^ 2 * ((1 + k ^ 2) * E * K - E ^ 2 - k ^ 2 * (1 - k ^ 2) * K ^ 2) := by
      linarith
    exact pos_of_mul_pos_right hmul_pos (sq_nonneg k)
  have hnum2_pos : 0 < (1 - k ^ 2) * TauCeti.Real.legendreEc k' * TauCeti.Real.legendreK k' -
      TauCeti.Real.legendreEc k' ^ 2 + k ^ 4 * TauCeti.Real.legendreK k' ^ 2 := by
    set E' := TauCeti.Real.legendreEc k'
    set K' := TauCeti.Real.legendreK k'
    have hlo : 0 ≤ E' - (1 - k' ^ 2) * K' :=
      sub_nonneg.mpr (TauCeti.Real.one_sub_sq_mul_legendreK_le_legendreEc hk'_sq)
    have hhi : 0 ≤ (1 - k' ^ 2 / 2) * K' - E' :=
      sub_nonneg.mpr (legendreEc_le_one_sub_half_sq_mul_legendreK hk'0 hk'1)
    have hlin_pos : 0 < k' ^ 2 * (1 - k' ^ 2) * K' * ((1 - k' ^ 2 / 2) * K' - E') +
        (k' ^ 4 / 4) * K' * (E' - (1 - k' ^ 2) * K') :=
      pos_of_nonneg_of_add_pos hhi hlo
        (by rw [show ((1 - k' ^ 2 / 2) * K' - E') + (E' - (1 - k' ^ 2) * K') =
          (k' ^ 2 / 2) * K' by ring]; positivity)
        (by positivity) (by positivity)
    have hquad_nn : 0 ≤ (k' ^ 2 / 2) * ((1 - k' ^ 2 / 2) * K' - E') *
        (E' - (1 - k' ^ 2) * K') :=
      mul_nonneg (mul_nonneg (by positivity) hhi) hlo
    have hid : (k' ^ 2 / 2) *
          ((1 - k ^ 2) * E' * K' - E' ^ 2 + k ^ 4 * K' ^ 2) =
        (k' ^ 2 / 2) * ((1 - k' ^ 2 / 2) * K' - E') * (E' - (1 - k' ^ 2) * K') +
          (k' ^ 2 * (1 - k' ^ 2) * K' * ((1 - k' ^ 2 / 2) * K' - E') +
            (k' ^ 4 / 4) * K' * (E' - (1 - k' ^ 2) * K')) := by
      have hk4 : k ^ 4 = (1 - k' ^ 2) ^ 2 := by
        rw [show 1 - k' ^ 2 = k ^ 2 by linarith [hk'_sq_eq]]; ring
      rw [← hk'_sq_eq, hk4]; ring
    have hmul_pos : 0 < (k' ^ 2 / 2) *
        ((1 - k ^ 2) * E' * K' - E' ^ 2 + k ^ 4 * K' ^ 2) := by linarith
    exact pos_of_mul_pos_right hmul_pos (by positivity)
  rw [sub_neg_eq_add]
  positivity

/-- Strict convexity of `theta3DualEntropySum` on $(0, 1)$. -/
theorem strictConvexOn_theta3DualEntropySum :
    StrictConvexOn ℝ (Set.Ioo 0 1) theta3DualEntropySum :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo 0 1)
    (fun _ hx ↦ (hasDerivAt_theta3DualEntropySum hx.1 hx.2).continuousAt.continuousWithinAt)
    fun _ hx ↦ deriv2_theta3DualEntropySum_pos hx.1 hx.2

/-- Exact value of `theta3DualEntropySum` at the self-dual lemniscatic modulus $k = 1/\sqrt{2}$:
$$\mathrm{theta3DualEntropySum}(1/\sqrt{2}) =
\frac{1}{2} + \frac{1}{2}\log\left(\frac{\pi}{\Gamma(3/4)^4}\right).$$ -/
theorem theta3DualEntropySum_one_div_sqrt_two :
    theta3DualEntropySum (1 / Real.sqrt 2) =
      1 / 2 + (1 / 2) * Real.log (Real.pi / Real.Gamma (3 / 4) ^ 4) := by
  have hk0 : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hk' : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two,
      show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num,
      Real.sqrt_sq hk0.le]
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
    rw [h]; field_simp; rw [Real.sq_sqrt zero_le_two]
  have hΓ14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  rw [theta3DualEntropySum_apply, hk', TauCeti.Real.legendreK_one_div_sqrt_two]
  congr 3
  have hg4 : Real.Gamma (1 / 4) ^ 4 * Real.Gamma (3 / 4) ^ 4 = Real.pi ^ 4 * 4 := by
    rw [← mul_pow, hrefl, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul (Real.sqrt 2) 2 2,
      Real.sq_sqrt zero_le_two]
    norm_num
  field_simp [Real.pi_ne_zero, hΓ34.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt Real.pi_pos.le, hg4]; ring

/-- Unique global minimum of $h(X_k) + h(X_{k'})$ on $(0, 1)$ at the lemniscatic modulus
$k = 1/\sqrt{2}$: for every $k \in (0, 1)$,
$$\frac{1}{2} + \frac{1}{2}\log\left(\frac{\pi}{\Gamma(3/4)^4}\right) \le
\mathrm{theta3DualEntropySum}(k),$$
with equality if and only if $k = 1/\sqrt{2}$. -/
theorem theta3DualEntropySum_min_iff {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    1 / 2 + (1 / 2) * Real.log (Real.pi / Real.Gamma (3 / 4) ^ 4) ≤ theta3DualEntropySum k ∧
      (theta3DualEntropySum k =
        1 / 2 + (1 / 2) * Real.log (Real.pi / Real.Gamma (3 / 4) ^ 4) ↔
        k = 1 / Real.sqrt 2) := by
  set k₀ : ℝ := 1 / Real.sqrt 2
  have hk₀0 : 0 < k₀ := by dsimp [k₀]; positivity
  have hk₀1 : k₀ < 1 := by
    dsimp [k₀]
    have hgt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact (div_lt_one (by positivity)).mpr hgt1
  have hk₀_comp : Real.sqrt (1 - k₀ ^ 2) = k₀ := by
    dsimp [k₀]
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two,
      show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num,
      Real.sqrt_sq hk₀0.le]
  have hd_zero : deriv theta3DualEntropySum k₀ = 0 := by
    rw [(hasDerivAt_theta3DualEntropySum hk₀0 hk₀1).deriv, hk₀_comp]
    have hsq : 1 - k₀ ^ 2 = k₀ ^ 2 := by
      dsimp [k₀]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [hsq]; ring
  have hderiv_mono : StrictMonoOn (deriv theta3DualEntropySum) (Set.Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ fun x hx ↦ ?_
    · intro x hx
      have hne : deriv (deriv theta3DualEntropySum) x ≠ 0 :=
        (deriv2_theta3DualEntropySum_pos hx.1 hx.2).ne'
      exact (differentiableAt_of_deriv_ne_zero hne).continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hx
      exact deriv2_theta3DualEntropySum_pos hx.1 hx.2
  have hstrict_lt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ k₀ →
      theta3DualEntropySum k₀ < theta3DualEntropySum x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Set.Icc x k₀ ⊆ Set.Ioo 0 1 := fun y hy ↦ ⟨hx.1.trans_le hy.1, hy.2.trans_lt hk₀1⟩
      have hanti : StrictAntiOn theta3DualEntropySum (Set.Icc x k₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc x k₀)
          (fun y hy ↦ (hasDerivAt_theta3DualEntropySum (hsub hy).1
            (hsub hy).2).continuousAt.continuousWithinAt) fun y hy ↦ ?_
        rw [interior_Icc] at hy
        rw [← hd_zero]
        exact hderiv_mono ⟨hx.1.trans hy.1, hy.2.trans hk₀1⟩ ⟨hk₀0, hk₀1⟩ hy.2
      exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hsub : Set.Icc k₀ x ⊆ Set.Ioo 0 1 := fun y hy ↦ ⟨hk₀0.trans_le hy.1, hy.2.trans_lt hx.2⟩
      have hmono : StrictMonoOn theta3DualEntropySum (Set.Icc k₀ x) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc k₀ x)
          (fun y hy ↦ (hasDerivAt_theta3DualEntropySum (hsub hy).1
            (hsub hy).2).continuousAt.continuousWithinAt) fun y hy ↦ ?_
        rw [interior_Icc] at hy
        rw [← hd_zero]
        exact hderiv_mono ⟨hk₀0, hk₀1⟩ ⟨hk₀0.trans hy.1, hy.2.trans hx.2⟩ hy.1
      exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  rw [← theta3DualEntropySum_one_div_sqrt_two]
  change theta3DualEntropySum k₀ ≤ theta3DualEntropySum k ∧
    (theta3DualEntropySum k = theta3DualEntropySum k₀ ↔ k = k₀)
  by_cases hkeq : k = k₀
  · subst hkeq; exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hlt := hstrict_lt k ⟨hk0, hk1⟩ hkeq
    exact ⟨hlt.le, ⟨fun h ↦ absurd h hlt.ne', fun h ↦ absurd h hkeq⟩⟩

/-! ### 4. Kolmogorov Distribution `(Br2)` and Theorem `KOL` (with Density Repair) -/

private lemma iSup_Ico_abs_brownianBridge_eq_unitInterval {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (⨆ s : Set.Ico (0 : ℝ) 1, |brownianBridge 1 W ⟨s.1, s.2.1⟩ ω|) =
      ⨆ t : unitInterval, |brownianBridge 1 W ⟨t.1, t.2.1⟩ ω| := by
  let A : Set ℝ := Set.range fun s : Set.Ico (0 : ℝ) 1 ↦ |brownianBridge 1 W ⟨s.1, s.2.1⟩ ω|
  let B : Set ℝ := Set.range fun t : unitInterval ↦ |brownianBridge 1 W ⟨t.1, t.2.1⟩ ω|
  rw [iSup, iSup]
  change sSup A = sSup B
  have hBA : B = insert 0 A := by
    ext y
    simp only [B, A, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rcases lt_or_eq_of_le t.2.2 with ht1 | ht1
      · exact Or.inr ⟨⟨t.1, ⟨t.2.1, ht1⟩⟩, rfl⟩
      · left
        have hge : (1 : ℝ≥0) ≤ ⟨t.1, t.2.1⟩ := by exact_mod_cast ht1.symm.le
        rw [brownianBridge_of_ge hge, abs_zero]
    · rintro (rfl | ⟨s, rfl⟩)
      · refine ⟨1, ?_⟩
        have hge : (1 : ℝ≥0) ≤ ⟨(1 : unitInterval).1, (1 : unitInterval).2.1⟩ := by
          exact_mod_cast le_rfl
        rw [brownianBridge_of_ge hge, abs_zero]
      · exact ⟨⟨s.1, ⟨s.2.1, s.2.2.le⟩⟩, rfl⟩
  rw [hBA]
  let s₀ : Set.Ico (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_lt_one⟩⟩
  have ha0_mem : |brownianBridge 1 W ⟨s₀.1, s₀.2.1⟩ ω| ∈ A := ⟨s₀, rfl⟩
  have hAne : A.Nonempty := ⟨_, ha0_mem⟩
  by_cases hbdd : BddAbove A
  · rw [csSup_insert hbdd hAne]
    exact (max_eq_right ((abs_nonneg _).trans (le_csSup hbdd ha0_mem))).symm
  · have hnbdd_ins : ¬ BddAbove (insert (0 : ℝ) A) := fun h ↦
      hbdd (h.mono (Set.subset_insert 0 A))
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnbdd_ins]

/-- Open-horizon strict-inequality Brownian bridge supremum formula `(Br2)`: for any continuous
real Brownian motion `IsBrownianReal W P` and every threshold $h > 0$,
$$\mathbb{P}\left\{\sup_{s \in [0, 1)} |W^{0,1,0}_s| < h\right\}
= \mathrm{kolmogorovSmirnovCdf}(h) = \sum_{n=-\infty}^\infty (-1)^n e^{-2 n^2 h^2}.$$ -/
theorem brownianBridge_sup_Ico_lt_eq_kolmogorovSmirnovCdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {h : ℝ} (hh : 0 < h) :
    P.real {ω | (⨆ s : Set.Ico (0 : ℝ) 1, |brownianBridge 1 W ⟨s.1, s.2.1⟩ ω|) < h} =
        kolmogorovSmirnovCdf h ∧
      P.real {ω | (⨆ s : Set.Ico (0 : ℝ) 1, |brownianBridge 1 W ⟨s.1, s.2.1⟩ ω|) < h} =
        ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-2 * (n : ℝ) ^ 2 * h ^ 2) := by
  let S : Ω → ℝ := fun ω ↦ ⨆ t : unitInterval, |brownianBridge 1 W ⟨t.1, t.2.1⟩ ω|
  have hlaw : HasLaw S ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map norm) P := by
    simpa only [S, iSup, Set.image_univ] using hW.hasLaw_sSup_abs_brownianBridge
  have hset_eq : {ω | (⨆ s : Set.Ico (0 : ℝ) 1, |brownianBridge 1 W ⟨s.1, s.2.1⟩ ω|) < h} =
      S ⁻¹' Set.Iio h := by
    ext ω
    change (⨆ s : Set.Ico (0 : ℝ) 1, |brownianBridge 1 W ⟨s.1, s.2.1⟩ ω|) < h ↔ S ω < h
    rw [iSup_Ico_abs_brownianBridge_eq_unitInterval]
  have := nullSingletonClass_map_norm_stdBrownianBridgeMeasure
  have hlt_eq_le :
      P.real (S ⁻¹' Set.Iio h) = P.real (S ⁻¹' Set.Iic h) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic,
      hlaw.map_eq, ← Iio_union_right,
      measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl h)) (measurableSet_singleton h),
      measure_singleton h, add_zero]
  have hcdf : P.real {ω | (⨆ s : Set.Ico (0 : ℝ) 1, |brownianBridge 1 W ⟨s.1, s.2.1⟩ ω|) < h} =
      kolmogorovSmirnovCdf h := by
    rw [hset_eq, hlt_eq_le]
    exact hW.measureReal_iSup_abs_brownianBridge_le h
  exact ⟨hcdf, hcdf.trans (kolmogorovSmirnovCdf_of_pos hh)⟩

/-- Elliptic-integral representation of the Kolmogorov distribution function $F(h)$ for
$k \in (0, 1)$, $k' = \sqrt{1 - k^2}$, $c = K(k') / K(k)$, and $h = \sqrt{\pi c / 2}$:
$$F(h) = \sqrt{\frac{2}{\pi} K(k)}\,\mathbb{E}\big[(-1)^{X_{\theta_3(c)}}\big]
= \sqrt{\frac{2}{\pi} k' K(k)}.$$ -/
theorem kolmogorovSmirnovCdf_elliptic {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    let c : ℝ := ellipticRatio k
    let h : ℝ := Real.sqrt (Real.pi * c / 2)
    kolmogorovSmirnovCdf h =
        Real.sqrt (2 / Real.pi * TauCeti.Real.legendreK k) *
          (∫ n : ℤ, (-1 : ℝ) ^ n ∂discreteGaussianTheta3Measure c) ∧
      kolmogorovSmirnovCdf h =
        Real.sqrt (2 / Real.pi * k' * TauCeti.Real.legendreK k) := by
  intro k' c h
  have hc : 0 < c := ellipticRatio_pos hk0 hk1
  have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hh_sq : 2 * h ^ 2 = c * Real.pi := by
    dsimp [h]; rw [Real.sq_sqrt (by positivity)]; ring
  have := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  have hint : Integrable (fun n : ℤ ↦ (-1 : ℝ) ^ n) (discreteGaussianTheta3Measure c) := by
    simpa only [mul_one] using integrable_neg_one_zpow_mul_pow _ (integrable_const (1 : ℝ))
  have h1 : kolmogorovSmirnovCdf h =
      Real.sqrt (2 / Real.pi * TauCeti.Real.legendreK k) *
        (∫ n : ℤ, (-1 : ℝ) ^ n ∂discreteGaussianTheta3Measure c) := by
    rw [kolmogorovSmirnovCdf_of_pos hh, ← theta3Real_ellipticRatio hk0 hk1,
      integral_countable hint, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [discreteGaussianTheta3Measure_singleton hc n, smul_eq_mul,
      show -2 * (n : ℝ) ^ 2 * h ^ 2 = -(2 * h ^ 2) * (n : ℝ) ^ 2 by ring, hh_sq]
    have h3 : theta3Real c ≠ 0 := (theta3Real_pos hc).ne'
    field_simp [h3]; ring
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hk'0 : 0 ≤ k' := Real.sqrt_nonneg _
  refine ⟨h1, ?_⟩
  rw [h1, (theorem_PR0_ODD hk0 hk1).2, ← Real.sqrt_mul (by positivity)]
  congr 1; ring

/-- Term-by-term derivative of `kolmogorovSmirnovCdf` at $h > 0$:
$$F'(h) = -4 h \sum_{n \in \mathbb{Z}} (-1)^n n^2 e^{-2 n^2 h^2}.$$ -/
theorem hasDerivAt_kolmogorovSmirnovCdf {h : ℝ} (hh : 0 < h) :
    HasDerivAt kolmogorovSmirnovCdf
      (-4 * h * ∑' n : ℤ, (-1 : ℝ) ^ n * (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) ^ 2 * h ^ 2)) h := by
  have heq : kolmogorovSmirnovCdf =ᶠ[𝓝 h]
      fun x : ℝ ↦ besselExitCDFSpectral (4 * x ^ 2 / Real.pi ^ 2) := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    rw [kolmogorovSmirnovCdf_eq_one_add_two_tsum hx, besselExitCDFSpectral_apply]
    congr 2
    refine tsum_congr fun m ↦ ?_
    push_cast
    congr 2
    field_simp [Real.pi_ne_zero]; ring
  have ht : 0 < 4 * h ^ 2 / Real.pi ^ 2 := by positivity
  have hd_inner : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 / Real.pi ^ 2) (8 * h / Real.pi ^ 2) h := by
    refine (((hasDerivAt_pow 2 h).const_mul 4).div_const (Real.pi ^ 2)).congr_deriv ?_
    ring
  refine (((hasDerivAt_besselExitCDFSpectral ht).comp h hd_inner).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [besselExitDensitySpectral_eq_tsum_int ht]
  have hpull : besselExitDensitySpectral (4 * h ^ 2 / Real.pi ^ 2) * (8 * h / Real.pi ^ 2) =
      (8 * h / Real.pi ^ 2) * besselExitDensitySpectral (4 * h ^ 2 / Real.pi ^ 2) := mul_comm _ _
  rw [← besselExitDensitySpectral_eq_tsum_int ht, hpull,
    besselExitDensitySpectral_eq_tsum_int ht, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hzpow : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  rw [hzpow]
  have hexp : -((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (4 * h ^ 2 / Real.pi ^ 2) =
      -2 * (n : ℝ) ^ 2 * h ^ 2 := by field_simp [Real.pi_ne_zero]; ring
  rw [hexp]; field_simp [Real.pi_ne_zero]; ring

/-- Alternating second-moment representation of the Kolmogorov density $F'(h)$ at
$h = \sqrt{\pi c / 2}$ ($c = K(k') / K(k)$, $k \in (0, 1)$, $k' = \sqrt{1 - k^2}$):
$$F'(h) = -4\sqrt{K(k')}\,\mathbb{E}\big[(-1)^{X_{\theta_3(c)}} X_{\theta_3(c)}^2\big].$$ -/
theorem deriv_kolmogorovSmirnovCdf_eq_moment_theta3 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    let c : ℝ := ellipticRatio k
    let h : ℝ := Real.sqrt (Real.pi * c / 2)
    deriv kolmogorovSmirnovCdf h =
      -4 * Real.sqrt (TauCeti.Real.legendreK k') *
        (∫ n : ℤ, (-1 : ℝ) ^ n * (n : ℝ) ^ 2 ∂discreteGaussianTheta3Measure c) := by
  intro k' c h
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, _⟩
  have hc : 0 < c := ellipticRatio_pos hk0 hk1
  have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hh_sq : 2 * h ^ 2 = c * Real.pi := by
    dsimp [h]; rw [Real.sq_sqrt (by positivity)]; ring
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK' : 0 < TauCeti.Real.legendreK k' :=
    TauCeti.Real.legendreK_pos (by dsimp [k']; rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
  have := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  have hint_sq : Integrable (fun n : ℤ ↦ (n : ℝ) ^ 2) (discreteGaussianTheta3Measure c) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure 0 _ 2
  have hint := integrable_neg_one_zpow_mul_pow _ hint_sq
  rw [(hasDerivAt_kolmogorovSmirnovCdf hh).deriv, integral_countable hint, ← tsum_mul_left,
    ← tsum_mul_left]
  have hpref : h * theta3Real c = Real.sqrt (TauCeti.Real.legendreK k') := by
    have hc_eq : c = TauCeti.Real.legendreK k' / TauCeti.Real.legendreK k := ellipticRatio_apply k
    rw [show theta3Real c = Real.sqrt (2 / Real.pi * TauCeti.Real.legendreK k) from
      theta3Real_ellipticRatio hk0 hk1]
    dsimp only [h]
    rw [← Real.sqrt_mul (by positivity), hc_eq]
    congr 1
    field_simp [Real.pi_ne_zero, hK.ne']
  rw [← hpref]
  refine tsum_congr fun n ↦ ?_
  rw [discreteGaussianTheta3Measure_singleton hc n, smul_eq_mul,
    show -2 * (n : ℝ) ^ 2 * h ^ 2 = -(2 * h ^ 2) * (n : ℝ) ^ 2 by ring, hh_sq]
  have h3 : theta3Real c ≠ 0 := (theta3Real_pos hc).ne'
  field_simp [h3]

/-- Sharp repaired elliptic-integral closed forms for the Kolmogorov density $F'(h)$ at
$h = \sqrt{\pi c / 2}$ ($c = K(k') / K(k)$, $k \in (0, 1)$, $k' = \sqrt{1 - k^2}$):
$$F'(h) = \frac{4}{\pi^2} K(k)\sqrt{\frac{k'}{K(k')}}\left(E(k') K(k) - \frac{\pi}{2}\right)
= \frac{4}{\pi^2} K(k)\sqrt{k' K(k')}\,\big(K(k) - E(k)\big).$$ -/
theorem repaired_kolmogorov_density {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    let c : ℝ := ellipticRatio k
    let h : ℝ := Real.sqrt (Real.pi * c / 2)
    deriv kolmogorovSmirnovCdf h =
        4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
          Real.sqrt (k' / TauCeti.Real.legendreK k') *
          (TauCeti.Real.legendreEc k' * TauCeti.Real.legendreK k - Real.pi / 2) ∧
      deriv kolmogorovSmirnovCdf h =
        4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
          Real.sqrt (k' * TauCeti.Real.legendreK k') *
          (TauCeti.Real.legendreK k - TauCeti.Real.legendreEc k) := by
  intro k' c h
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, hratio_k'⟩
  have hc : 0 < c := ellipticRatio_pos hk0 hk1
  have hinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK' : 0 < TauCeti.Real.legendreK k' :=
    TauCeti.Real.legendreK_pos (by dsimp [k']; rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
  set t : ℝ := 4 * h ^ 2 / Real.pi ^ 2
  have ht_eq : t = 2 * c / Real.pi := by
    dsimp [t, h]; rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]; ring
  have ht : 0 < t := by rw [ht_eq]; positivity
  have hd_bessel : deriv kolmogorovSmirnovCdf h =
      (8 * h / Real.pi ^ 2) * besselExitDensitySpectral t := by
    rw [(hasDerivAt_kolmogorovSmirnovCdf hh).deriv, besselExitDensitySpectral_eq_tsum_int ht,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hzpow : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    rw [hzpow]
    have hexp : -((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t = -2 * (n : ℝ) ^ 2 * h ^ 2 := by
      dsimp [t]; field_simp [Real.pi_ne_zero]; ring
    rw [hexp]; field_simp [Real.pi_ne_zero]; ring
  rw [theorem_prop52_CDF ht, besselExitDensityImage_apply] at hd_bessel
  have htsum_theta2 :
      2 * (∑' m : ℕ, ((2 * (m : ℝ) + 1) ^ 2 - t) *
          Real.exp (-(2 * (m : ℝ) + 1) ^ 2 / (2 * t))) =
        theta2Real c⁻¹ *
          (4 * variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c⁻¹) - t) := by
    let g : ℤ → ℝ := fun n ↦
      (4 * ((n : ℝ) + 1 / 2) ^ 2 - t) *
        Real.exp (-c⁻¹ * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)
    have hP2 := isProbabilityMeasure_discreteGaussianTheta2Measure hinv
    have hint_p : ∀ p : ℕ, Integrable (fun n : ℤ ↦ (n : ℝ) ^ p)
        (discreteGaussianTheta2Measure c⁻¹) := fun p ↦ by
      rw [discreteGaussianTheta2Measure_apply]
      exact TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure (-1 / 2) _ p
    have hint_sq : Integrable (fun n : ℤ ↦ ((n : ℝ) + 1 / 2) ^ 2)
        (discreteGaussianTheta2Measure c⁻¹) :=
      (((hint_p 2).add (hint_p 1)).add (integrable_const (1 / 4 : ℝ))).congr
        (Eventually.of_forall fun n ↦
          show (n : ℝ) ^ 2 + (n : ℝ) ^ 1 + 1 / 4 = ((n : ℝ) + 1 / 2) ^ 2 by ring)
    have hint_g : Integrable (fun n : ℤ ↦ 4 * ((n : ℝ) + 1 / 2) ^ 2 - t)
        (discreteGaussianTheta2Measure c⁻¹) :=
      (hint_sq.const_mul 4).sub (integrable_const t)
    have hg_sum : Summable g := by
      refine ((summable_measureReal_mul_of_integrable hint_g).mul_left
        (theta2Real c⁻¹)).congr fun n ↦ ?_
      dsimp only [g]
      rw [discreteGaussianTheta2Measure_singleton hinv n]
      set Z : ℝ := theta2Real c⁻¹
      have hZ : Z ≠ 0 := (theta2Real_pos hinv).ne'
      field_simp [hZ]
    have hg_nat : Summable fun m : ℕ ↦ g (m : ℤ) := hg_sum.comp_injective Nat.cast_injective
    have hg_symm : ∀ m : ℕ, g (-(m + 1 : ℤ)) = g (m : ℤ) := fun m ↦ by
      dsimp only [g]; congr 2 <;> (push_cast; ring)
    have hg_neg : Summable fun m : ℕ ↦ g (-(m + 1 : ℤ)) :=
      hg_nat.congr fun m ↦ (hg_symm m).symm
    have hnat_eq : ∀ m : ℕ,
        ((2 * (m : ℝ) + 1) ^ 2 - t) * Real.exp (-(2 * (m : ℝ) + 1) ^ 2 / (2 * t)) =
          g (m : ℤ) := fun m ↦ by
      dsimp only [g]
      rw [Int.cast_natCast, ht_eq]
      congr 1
      · ring
      · congr 1; field_simp [Real.pi_ne_zero, hc.ne']
    simp_rw [hnat_eq]
    have hfold : 2 * (∑' m : ℕ, g (m : ℤ)) = ∑' n : ℤ, g n := by
      rw [tsum_of_nat_of_neg_add_one hg_nat hg_neg, tsum_congr hg_symm]; ring
    rw [hfold]
    have hint_eval : (∑' n : ℤ, g n) =
        theta2Real c⁻¹ *
          ∫ n : ℤ, (4 * ((n : ℝ) + 1 / 2) ^ 2 - t) ∂discreteGaussianTheta2Measure c⁻¹ := by
      rw [integral_countable hint_g, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [g]
      rw [discreteGaussianTheta2Measure_singleton hinv n, smul_eq_mul]
      set Z : ℝ := theta2Real c⁻¹
      have hZ : Z ≠ 0 := (theta2Real_pos hinv).ne'
      field_simp [hZ]
    rw [hint_eval, integral_sub (hint_sq.const_mul 4) (integrable_const t),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      variance_eq_integral (by fun_prop), integral_discreteGaussianTheta2Measure hinv]
    congr 1; congr 1; congr 1
    refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
    ring
  have hpull_img :
      (2 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
          (∑' m : ℕ, ((2 * (m : ℝ) + 1) ^ 2 - t) *
            Real.exp (-(2 * (m : ℝ) + 1) ^ 2 / (2 * t))) =
        (1 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
          (2 * ∑' m : ℕ, ((2 * (m : ℝ) + 1) ^ 2 - t) *
            Real.exp (-(2 * (m : ℝ) + 1) ^ 2 / (2 * t))) := by ring
  have hratio_inv : ellipticRatio k' = c⁻¹ := by
    dsimp only [k', c]; rw [hratio_k', one_div]
  rw [hpull_img, htsum_theta2, ← hratio_inv, theta2Real_ellipticRatio hk'0 hk'1,
    variance_discreteGaussianTheta2Measure_elliptic hk'0 hk'1,
    show Real.sqrt (1 - k ^ 2) = k' from rfl] at hd_bessel
  have hrt_2pit : Real.sqrt (2 * Real.pi * t) = 2 * Real.sqrt c := by
    rw [ht_eq, show 2 * Real.pi * (2 * c / Real.pi) = 2 ^ 2 * c by field_simp [Real.pi_ne_zero],
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hpref_prod :
      (8 * h / Real.pi ^ 2) * (1 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
          Real.sqrt (2 / Real.pi * k' * TauCeti.Real.legendreK k') =
        TauCeti.Real.legendreK k ^ 2 / TauCeti.Real.legendreK k' ^ 2 *
          Real.sqrt (k' * TauCeti.Real.legendreK k') := by
    rw [hrt_2pit, ht_eq]
    dsimp only [h]
    have h1 : Real.sqrt (Real.pi * c / 2) *
          Real.sqrt (2 / Real.pi * k' * TauCeti.Real.legendreK k') =
        Real.sqrt c * Real.sqrt (k' * TauCeti.Real.legendreK k') := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hc.le]
      congr 1; field_simp [Real.pi_ne_zero]
    have hc_def : c = TauCeti.Real.legendreK k' / TauCeti.Real.legendreK k := ellipticRatio_apply k
    calc (8 * Real.sqrt (Real.pi * c / 2) / Real.pi ^ 2) *
            (1 / ((2 * c / Real.pi) ^ 2 * (2 * Real.sqrt c))) *
            Real.sqrt (2 / Real.pi * k' * TauCeti.Real.legendreK k')
        = (8 / Real.pi ^ 2) * (1 / ((2 * c / Real.pi) ^ 2 * (2 * Real.sqrt c))) *
            (Real.sqrt (Real.pi * c / 2) *
              Real.sqrt (2 / Real.pi * k' * TauCeti.Real.legendreK k')) := by ring
      _ = TauCeti.Real.legendreK k ^ 2 / TauCeti.Real.legendreK k' ^ 2 *
            Real.sqrt (k' * TauCeti.Real.legendreK k') := by
          rw [h1]
          have hrtc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
          field_simp [Real.pi_ne_zero, hc.ne', hrtc]
          rw [hc_def]; field_simp [hK.ne', hK'.ne']; ring
  have hd1 : deriv kolmogorovSmirnovCdf h =
      4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
        Real.sqrt (k' / TauCeti.Real.legendreK k') *
        (TauCeti.Real.legendreEc k' * TauCeti.Real.legendreK k - Real.pi / 2) := by
    have hmul_assoc :
        (8 * h / Real.pi ^ 2) *
            ((1 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
              (Real.sqrt (2 / Real.pi * k' * TauCeti.Real.legendreK k') *
                (4 * (1 / Real.pi ^ 2 * TauCeti.Real.legendreEc k' *
                  TauCeti.Real.legendreK k') - t))) =
          ((8 * h / Real.pi ^ 2) * (1 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
            Real.sqrt (2 / Real.pi * k' * TauCeti.Real.legendreK k')) *
            (4 * (1 / Real.pi ^ 2 * TauCeti.Real.legendreEc k' *
              TauCeti.Real.legendreK k') - t) := by ring
    have hc_def : c = TauCeti.Real.legendreK k' / TauCeti.Real.legendreK k := ellipticRatio_apply k
    rw [hmul_assoc, hpref_prod, ht_eq, hc_def] at hd_bessel
    have hsqrt_rel : Real.sqrt (k' * TauCeti.Real.legendreK k') =
        TauCeti.Real.legendreK k' * Real.sqrt (k' / TauCeti.Real.legendreK k') := by
      rw [Real.sqrt_mul hk'0.le, Real.sqrt_div hk'0.le]
      have hrK' : Real.sqrt (TauCeti.Real.legendreK k') ≠ 0 := (Real.sqrt_pos.mpr hK').ne'
      field_simp [hrK']
      exact Real.sq_sqrt hK'.le
    rw [hd_bessel, hsqrt_rel]
    field_simp [Real.pi_ne_zero, hK.ne', hK'.ne']; ring
  refine ⟨hd1, ?_⟩
  rw [hd1]
  have hleg : TauCeti.Real.legendreEc k' * TauCeti.Real.legendreK k - Real.pi / 2 =
      TauCeti.Real.legendreK k' * (TauCeti.Real.legendreK k - TauCeti.Real.legendreEc k) := by
    have hl := TauCeti.Real.legendre_relation hk0 hk1
    dsimp only [k']
    linarith
  have hsqrt_prod :
      Real.sqrt (k' / TauCeti.Real.legendreK k') * TauCeti.Real.legendreK k' =
        Real.sqrt (k' * TauCeti.Real.legendreK k') := by
    rw [Real.sqrt_div hk'0.le, Real.sqrt_mul hk'0.le]
    have hrK' : Real.sqrt (TauCeti.Real.legendreK k') ≠ 0 := (Real.sqrt_pos.mpr hK').ne'
    field_simp [hrK']
    exact (Real.sq_sqrt hK'.le).symm
  calc 4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
          Real.sqrt (k' / TauCeti.Real.legendreK k') *
          (TauCeti.Real.legendreEc k' * TauCeti.Real.legendreK k - Real.pi / 2)
      = 4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
          (Real.sqrt (k' / TauCeti.Real.legendreK k') * TauCeti.Real.legendreK k') *
          (TauCeti.Real.legendreK k - TauCeti.Real.legendreEc k) := by rw [hleg]; ring
    _ = 4 / Real.pi ^ 2 * TauCeti.Real.legendreK k *
          Real.sqrt (k' * TauCeti.Real.legendreK k') *
          (TauCeti.Real.legendreK k - TauCeti.Real.legendreEc k) := by rw [hsqrt_prod]

/-- Counterexample at the lemniscatic modulus $k = 1/\sqrt{2}$ refuting the unverified closed form
for the Kolmogorov density $F'(h)$: at $k = k' = 1/\sqrt{2}$ and $h = \sqrt{\pi / 2}$,
`deriv kolmogorovSmirnovCdf h > 0`, whereas
$$\frac{1}{\pi^2}\frac{K(k)}{K(k')}\frac{1}{\sqrt{K(k')}}
\left(\frac{1}{2}\sqrt{k' K(k')} - \frac{1}{\sqrt{2\pi}} E(k') K(k)\right) < 0.$$ -/
theorem erratum_kolmogorov_density_counterexample :
    let k : ℝ := 1 / Real.sqrt 2
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    let c : ℝ := ellipticRatio k
    let h : ℝ := Real.sqrt (Real.pi * c / 2)
    0 < deriv kolmogorovSmirnovCdf h ∧
      (1 / Real.pi ^ 2) * (TauCeti.Real.legendreK k / TauCeti.Real.legendreK k') *
          (1 / Real.sqrt (TauCeti.Real.legendreK k')) *
          ((1 / 2) * Real.sqrt (k' * TauCeti.Real.legendreK k') -
            (1 / Real.sqrt (2 * Real.pi)) * TauCeti.Real.legendreEc k' *
              TauCeti.Real.legendreK k) < 0 ∧
      deriv kolmogorovSmirnovCdf h ≠
        (1 / Real.pi ^ 2) * (TauCeti.Real.legendreK k / TauCeti.Real.legendreK k') *
          (1 / Real.sqrt (TauCeti.Real.legendreK k')) *
          ((1 / 2) * Real.sqrt (k' * TauCeti.Real.legendreK k') -
            (1 / Real.sqrt (2 * Real.pi)) * TauCeti.Real.legendreEc k' *
              TauCeti.Real.legendreK k) := by
  intro k k' c h
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hgt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hk1 : k < 1 := (div_lt_one (by positivity)).mpr hgt1
  have hk'_eq : k' = k := by
    dsimp [k', k]
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two,
      show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hrep := (repaired_kolmogorov_density hk0 hk1).2
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk_sq
  have hK_gt_E : TauCeti.Real.legendreEc k < TauCeti.Real.legendreK k := by
    have h1 : TauCeti.Real.legendreEc k < Real.pi / 2 := by
      simpa [TauCeti.Real.legendreEc_zero] using
        TauCeti.Real.legendreEc_lt_of_sq_lt (k := 0) (l := k) (by simpa using sq_pos_of_pos hk0)
    exact h1.trans_le (TauCeti.Real.pi_div_two_le_legendreK hk_sq)
  have hpos_deriv : 0 < deriv kolmogorovSmirnovCdf h := by
    change 0 < deriv kolmogorovSmirnovCdf (Real.sqrt (Real.pi * ellipticRatio k / 2))
    rw [hrep]
    have hk'0 : 0 < k' := hk'_eq ▸ hk0
    have hK' : 0 < TauCeti.Real.legendreK k' := hk'_eq ▸ hK
    exact mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hk'0 hK')))
      (sub_pos.mpr hK_gt_E)
  have hneg_printed :
      (1 / Real.pi ^ 2) * (TauCeti.Real.legendreK k / TauCeti.Real.legendreK k') *
          (1 / Real.sqrt (TauCeti.Real.legendreK k')) *
          ((1 / 2) * Real.sqrt (k' * TauCeti.Real.legendreK k') -
            (1 / Real.sqrt (2 * Real.pi)) * TauCeti.Real.legendreEc k' *
              TauCeti.Real.legendreK k) < 0 := by
    rw [hk'_eq]
    have hEK : TauCeti.Real.legendreEc k * TauCeti.Real.legendreK k =
        TauCeti.Real.legendreK k ^ 2 / 2 + Real.pi / 4 := by
      dsimp only [k]
      rw [TauCeti.Real.legendreEc_one_div_sqrt_two]
      have hKnz : TauCeti.Real.legendreK (1 / Real.sqrt 2) ≠ 0 := hK.ne'
      field_simp [hKnz]
    have hamgm : TauCeti.Real.legendreK k * Real.sqrt (Real.pi / 2) ≤
        TauCeti.Real.legendreEc k * TauCeti.Real.legendreK k := by
      rw [hEK]
      have hsq : 0 ≤ (TauCeti.Real.legendreK k - Real.sqrt (Real.pi / 2)) ^ 2 := sq_nonneg _
      have hpi2 : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have h2 : TauCeti.Real.legendreK k / 2 ≤
        (1 / Real.sqrt (2 * Real.pi)) * TauCeti.Real.legendreEc k * TauCeti.Real.legendreK k := by
      have hprod := mul_le_mul_of_nonneg_left hamgm
        (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi))
      have hlhs : (1 / Real.sqrt (2 * Real.pi)) *
            (TauCeti.Real.legendreK k * Real.sqrt (Real.pi / 2)) =
           TauCeti.Real.legendreK k / 2 := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
        have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hrpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hr2, hrpi]
        rw [Real.sq_sqrt zero_le_two]
      linarith
    have hK_gt1 : 1 < TauCeti.Real.legendreK k := by
      have hpi := Real.pi_gt_three
      have hle := TauCeti.Real.pi_div_two_le_legendreK hk_sq
      linarith
    have hsqrt_lt : Real.sqrt (k * TauCeti.Real.legendreK k) < TauCeti.Real.legendreK k := by
      conv_rhs => rw [← Real.sqrt_sq hK.le]
      exact Real.sqrt_lt_sqrt (mul_nonneg hk0.le hK.le) (by nlinarith [hk1, hK])
    have hsub_neg : (1 / 2) * Real.sqrt (k * TauCeti.Real.legendreK k) -
        (1 / Real.sqrt (2 * Real.pi)) * TauCeti.Real.legendreEc k *
          TauCeti.Real.legendreK k < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by positivity) hsub_neg
  exact ⟨hpos_deriv, hneg_printed, fun heq ↦ by linarith⟩

end Papers.arxiv_2303_05942

end

end
